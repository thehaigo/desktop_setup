import Foundation

@main
struct AppArchiveCacheTests {
    private enum FixtureError: Error {
        case unzipFailed
    }

    static func main() throws {
        try testFailedInitialExtractionCanRetry()
        try testArchiveUpdateReplacesOnlyExtractedApp()
        try testMatchingMarkerUsesCache()
        try testMissingAndCorruptMarkersFallBackToExtraction()
        try testFailedArchiveUpdateIsRetryableAndKeepsUserData()
        try testCacheMarkerLimitationsAreVisible()
        print("AppArchiveCache: 6 scenarios passed")
    }

    private static func testFailedInitialExtractionCanRetry() throws {
        let build = "build-2026-10-07"
        for writesInfoFile in [false, true] {
            var infoFileExists = false
            var partialFilesExist = false
            var storedBuild: String? = nil
            var unzipAttempts = 0
            var preparations = 0
            let initial = AppArchiveCache.decision(
                infoFileExists: infoFileExists,
                storedBuild: storedBuild,
                currentBuild: build
            )
            precondition(initial == .cacheMiss)

            do {
                try AppArchiveCache.extractIfNeeded(
                    decision: initial,
                    currentBuild: build,
                    prepareExtraction: {
                        if partialFilesExist {
                            preparations += 1
                            partialFilesExist = false
                            infoFileExists = false
                        }
                    },
                    unzip: {
                        unzipAttempts += 1
                        partialFilesExist = true
                        infoFileExists = writesInfoFile
                        throw FixtureError.unzipFailed
                    },
                    saveBuild: { storedBuild = $0 }
                )
                preconditionFailure("the injected unzip failure must propagate")
            } catch FixtureError.unzipFailed {
                // Keep partial output to verify that the next attempt cleans it.
            }

            precondition(storedBuild == nil, "failed extraction must not persist a build marker")
            let retry = AppArchiveCache.decision(
                infoFileExists: infoFileExists,
                storedBuild: storedBuild,
                currentBuild: build
            )
            precondition(
                retry == (writesInfoFile ? .versionMismatch : .cacheMiss),
                "retry must reject an incomplete extraction regardless of start_erl.data"
            )

            try AppArchiveCache.extractIfNeeded(
                decision: retry,
                currentBuild: build,
                prepareExtraction: {
                    preparations += 1
                    partialFilesExist = false
                    infoFileExists = false
                },
                unzip: {
                    precondition(!partialFilesExist, "retry must start with an empty extraction")
                    unzipAttempts += 1
                    partialFilesExist = true
                    infoFileExists = true
                },
                saveBuild: { storedBuild = $0 }
            )

            precondition(unzipAttempts == 2)
            precondition(preparations == 1)
            precondition(storedBuild == build, "only the successful retry may persist the marker")
        }
    }

    private static func testArchiveUpdateReplacesOnlyExtractedApp() throws {
        let oldBuild = "build-before-update"
        let newBuild = "build-after-update"
        let root = FileManager.default.temporaryDirectory
            .appendingPathComponent("app-archive-cache-\(UUID().uuidString)", isDirectory: true)
        let appDirectory = root.appendingPathComponent("app", isDirectory: true)
        let userData = root.appendingPathComponent("user-data.sqlite")
        defer { try? FileManager.default.removeItem(at: root) }

        try FileManager.default.createDirectory(at: appDirectory, withIntermediateDirectories: true)
        try Data("old archive".utf8).write(to: appDirectory.appendingPathComponent("old.txt"))
        try Data("keep".utf8).write(to: userData)

        let decision = AppArchiveCache.decision(
            infoFileExists: true,
            storedBuild: oldBuild,
            currentBuild: newBuild
        )
        precondition(decision == .versionMismatch)

        var storedBuild = oldBuild
        try AppArchiveCache.extractIfNeeded(
            decision: decision,
            currentBuild: newBuild,
            prepareExtraction: {
                try FileManager.default.removeItem(at: appDirectory)
            },
            unzip: {
                try FileManager.default.createDirectory(
                    at: appDirectory,
                    withIntermediateDirectories: true
                )
                try Data("new archive".utf8).write(to: appDirectory.appendingPathComponent("new.txt"))
            },
            saveBuild: { storedBuild = $0 }
        )

        precondition(storedBuild == newBuild)
        precondition(!FileManager.default.fileExists(atPath: appDirectory.appendingPathComponent("old.txt").path))
        precondition(FileManager.default.fileExists(atPath: appDirectory.appendingPathComponent("new.txt").path))
        let retainedUserData = try Data(contentsOf: userData)
        precondition(retainedUserData == Data("keep".utf8))
    }

    private static func testMatchingMarkerUsesCache() throws {
        let build = "same-build"
        let decision = AppArchiveCache.decision(
            infoFileExists: true,
            storedBuild: build,
            currentBuild: build
        )
        precondition(decision == .cacheHit)

        var touched = false
        try AppArchiveCache.extractIfNeeded(
            decision: decision,
            currentBuild: build,
            prepareExtraction: { touched = true },
            unzip: { touched = true },
            saveBuild: { _ in touched = true }
        )
        precondition(!touched, "a matching marker must leave the extracted app and marker alone")
    }

    private static func testMissingAndCorruptMarkersFallBackToExtraction() throws {
        let build = "current-build"
        for marker in [nil, "not-a-build-date"] as [String?] {
            let decision = AppArchiveCache.decision(
                infoFileExists: true,
                storedBuild: marker,
                currentBuild: build
            )
            precondition(decision == .versionMismatch)

            var removed = false
            var extracted = false
            var saved: String? = marker
            try AppArchiveCache.extractIfNeeded(
                decision: decision,
                currentBuild: build,
                prepareExtraction: { removed = true },
                unzip: { extracted = true },
                saveBuild: { saved = $0 }
            )
            precondition(removed && extracted)
            precondition(saved == build)
        }

        let absentArchive = AppArchiveCache.decision(
            infoFileExists: false,
            storedBuild: build,
            currentBuild: build
        )
        precondition(absentArchive == .cacheMiss, "missing archive metadata must force extraction")
    }

    private static func testFailedArchiveUpdateIsRetryableAndKeepsUserData() throws {
        let oldBuild = "old-build"
        let newBuild = "new-build"
        let root = FileManager.default.temporaryDirectory
            .appendingPathComponent("app-archive-update-retry-\(UUID().uuidString)", isDirectory: true)
        let appDirectory = root.appendingPathComponent("app", isDirectory: true)
        let userData = root.appendingPathComponent("user-data.sqlite")
        defer { try? FileManager.default.removeItem(at: root) }

        try FileManager.default.createDirectory(at: appDirectory, withIntermediateDirectories: true)
        try Data("old code".utf8).write(to: appDirectory.appendingPathComponent("old.txt"))
        try Data("keep".utf8).write(to: userData)

        let update = AppArchiveCache.decision(
            infoFileExists: true,
            storedBuild: oldBuild,
            currentBuild: newBuild
        )
        var storedBuild = oldBuild
        do {
            try AppArchiveCache.extractIfNeeded(
                decision: update,
                currentBuild: newBuild,
                prepareExtraction: { try FileManager.default.removeItem(at: appDirectory) },
                unzip: { throw FixtureError.unzipFailed },
                saveBuild: { storedBuild = $0 }
            )
            preconditionFailure("the injected update failure must propagate")
        } catch FixtureError.unzipFailed {
            // The existing update path removes old extracted code before unzipping.
        }

        precondition(!FileManager.default.fileExists(atPath: appDirectory.path))
        precondition(storedBuild == oldBuild, "a failed update must not mark the new build as installed")
        let retainedData = try Data(contentsOf: userData)
        precondition(retainedData == Data("keep".utf8), "app data outside app/ must remain intact")

        let retry = AppArchiveCache.decision(
            infoFileExists: false,
            storedBuild: storedBuild,
            currentBuild: newBuild
        )
        precondition(retry == .cacheMiss)
        try AppArchiveCache.extractIfNeeded(
            decision: retry,
            currentBuild: newBuild,
            prepareExtraction: {
                if FileManager.default.fileExists(atPath: appDirectory.path) {
                    try FileManager.default.removeItem(at: appDirectory)
                }
            },
            unzip: {
                try FileManager.default.createDirectory(at: appDirectory, withIntermediateDirectories: true)
                try Data("new code".utf8).write(to: appDirectory.appendingPathComponent("new.txt"))
            },
            saveBuild: { storedBuild = $0 }
        )
        precondition(storedBuild == newBuild)
        precondition(FileManager.default.fileExists(atPath: appDirectory.appendingPathComponent("new.txt").path))
        let retainedDataAfterRetry = try Data(contentsOf: userData)
        precondition(retainedDataAfterRetry == Data("keep".utf8))
    }

    private static func testCacheMarkerLimitationsAreVisible() throws {
        let buildDate = "same-zip-creation-date"
        let zipBytesBefore = Data("archive-v1".utf8)
        let zipBytesAfter = Data("archive-v2".utf8)
        precondition(zipBytesBefore != zipBytesAfter)

        let sameTimestampUpdate = AppArchiveCache.decision(
            infoFileExists: true,
            storedBuild: buildDate,
            currentBuild: buildDate
        )
        precondition(
            sameTimestampUpdate == .cacheHit,
            "timestamp-only identity cannot detect changed ZIP contents with the same creation date"
        )

        let root = FileManager.default.temporaryDirectory
            .appendingPathComponent("app-archive-cache-corruption-\(UUID().uuidString)", isDirectory: true)
        let appDirectory = root.appendingPathComponent("app", isDirectory: true)
        let releases = appDirectory.appendingPathComponent("releases", isDirectory: true)
        defer { try? FileManager.default.removeItem(at: root) }
        try FileManager.default.createDirectory(at: releases, withIntermediateDirectories: true)
        try Data("partial start data".utf8).write(to: releases.appendingPathComponent("start_erl.data"))

        let partialArchiveWithMatchingMarker = AppArchiveCache.decision(
            infoFileExists: FileManager.default.fileExists(
                atPath: releases.appendingPathComponent("start_erl.data").path
            ),
            storedBuild: buildDate,
            currentBuild: buildDate
        )
        var attemptedRepair = false
        try AppArchiveCache.extractIfNeeded(
            decision: partialArchiveWithMatchingMarker,
            currentBuild: buildDate,
            prepareExtraction: { attemptedRepair = true },
            unzip: { attemptedRepair = true },
            saveBuild: { _ in attemptedRepair = true }
        )
        precondition(
            partialArchiveWithMatchingMarker == .cacheHit,
            "the current metadata check cannot detect partial/corrupt extracted contents"
        )
        precondition(!FileManager.default.fileExists(atPath: appDirectory.appendingPathComponent("lib/app.beam").path))
        precondition(!attemptedRepair, "cache hit does not verify or repair extracted tree contents")
    }
}
