import Foundation

enum AppArchiveCacheDecision: Equatable {
    case cacheMiss
    case versionMismatch
    case cacheHit
}

enum AppArchiveCache {
    static func decision(
        infoFileExists: Bool,
        storedBuild: String?,
        currentBuild: String
    ) -> AppArchiveCacheDecision {
        guard infoFileExists else { return .cacheMiss }
        guard storedBuild == currentBuild else { return .versionMismatch }
        return .cacheHit
    }

    static func extractIfNeeded(
        decision: AppArchiveCacheDecision,
        currentBuild: String,
        prepareExtraction: () throws -> Void,
        unzip: () throws -> Void,
        saveBuild: (String) -> Void
    ) throws {
        switch decision {
        case .cacheHit:
            return
        case .cacheMiss, .versionMismatch:
            try prepareExtraction()
        }

        try unzip()
        saveBuild(currentBuild)
    }
}
