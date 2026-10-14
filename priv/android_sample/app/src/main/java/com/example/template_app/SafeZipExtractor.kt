package com.example.template_app

import java.io.BufferedInputStream
import java.io.File
import java.io.FileInputStream
import java.io.FileOutputStream
import java.io.IOException
import java.io.InputStream
import java.nio.file.Files
import java.nio.file.LinkOption
import java.nio.file.Path
import java.nio.file.attribute.BasicFileAttributes
import java.util.zip.ZipInputStream

/** Extracts ZIP entries beneath an owned root without traversing or overwriting files. */
internal object SafeZipExtractor {
    private const val MAX_ENTRY_BYTES = 64L * 1024 * 1024
    private const val MAX_TOTAL_BYTES = 128L * 1024 * 1024

    private data class OwnedPath(val path: Path, val fileKey: Any?)

    fun extract(destinationRoot: File, input: InputStream): Boolean {
        val createdFiles = mutableListOf<OwnedPath>()
        val createdDirectories = mutableListOf<OwnedPath>()
        val seenEntries = mutableSetOf<Path>()
        var createdRoot: OwnedPath? = null
        var succeeded = false

        try {
            if (Files.isSymbolicLink(destinationRoot.toPath())) return false
            if (!destinationRoot.exists()) {
                if (!destinationRoot.mkdir()) return false
                createdRoot = ownedPath(destinationRoot.toPath())
            }
            if (!destinationRoot.isDirectory) return false

            val root = destinationRoot.canonicalFile.toPath()
            val total = longArrayOf(0L)

            ZipInputStream(BufferedInputStream(input)).use { zip ->
                while (true) {
                    val entry = zip.nextEntry ?: break
                    val target = resolveEntry(root, entry.name) ?: return false
                    if (!seenEntries.add(target)) return false

                    if (entry.isDirectory) {
                        if (!ensureDirectory(root, target, createdDirectories)) return false
                    } else {
                        val parent = target.parent ?: return false
                        if (!ensureDirectory(root, parent, createdDirectories)) return false

                        if (Files.isSymbolicLink(target)) return false
                        val destination = target.toFile()

                        when {
                            Files.exists(target, LinkOption.NOFOLLOW_LINKS) -> {
                                if (!Files.isRegularFile(target, LinkOption.NOFOLLOW_LINKS) ||
                                    !entryMatchesExistingFile(zip, destination, total)
                                ) return false
                            }

                            !destination.createNewFile() -> return false
                            else -> {
                                createdFiles += ownedPath(target)
                                FileOutputStream(destination).use { output ->
                                    copyEntry(zip, output, total)
                                }
                            }
                        }
                    }

                    zip.closeEntry()
                }
            }

            succeeded = true
            return true
        } catch (_: Exception) {
            return false
        } finally {
            if (!succeeded) {
                rollback(createdFiles, createdDirectories, createdRoot)
            }
        }
    }

    private fun resolveEntry(root: Path, rawName: String): Path? {
        if (rawName.isEmpty() || rawName.startsWith('/') || rawName.contains('\\') ||
            rawName.contains(':') || rawName.contains('\u0000')
        ) return null

        val name = if (rawName.endsWith('/')) rawName.dropLast(1) else rawName
        val segments = name.split('/')
        if (segments.isEmpty() || segments.any { it.isEmpty() || it == "." || it == ".." }) return null

        val candidate = root.resolve(name).normalize()
        if (!candidate.startsWith(root) || candidate == root) return null

        val canonical = candidate.toFile().canonicalFile.toPath()
        if (!canonical.startsWith(root) || hasSymlinkComponent(root, candidate)) return null
        return candidate
    }

    private fun ensureDirectory(root: Path, directory: Path, created: MutableList<OwnedPath>): Boolean {
        if (!directory.startsWith(root)) return false

        var current = root
        for (segment in root.relativize(directory)) {
            current = current.resolve(segment)
            if (Files.isSymbolicLink(current)) return false

            if (Files.exists(current, LinkOption.NOFOLLOW_LINKS)) {
                if (!Files.isDirectory(current, LinkOption.NOFOLLOW_LINKS)) return false
            } else if (!current.toFile().mkdir()) {
                return false
            } else {
                created += ownedPath(current)
            }

            if (!current.toFile().canonicalFile.toPath().startsWith(root)) return false
        }

        return true
    }

    private fun rollback(files: List<OwnedPath>, directories: List<OwnedPath>, createdRoot: OwnedPath?) {
        files.asReversed().forEach { owned ->
            val path = owned.path
            if (stillOwned(owned) && !Files.isSymbolicLink(path) &&
                Files.isRegularFile(path, LinkOption.NOFOLLOW_LINKS)
            ) {
                runCatching { Files.deleteIfExists(path) }
            }
        }

        directories.asReversed().forEach { owned ->
            val path = owned.path
            if (stillOwned(owned) && !Files.isSymbolicLink(path) &&
                Files.isDirectory(path, LinkOption.NOFOLLOW_LINKS)
            ) {
                runCatching { Files.deleteIfExists(path) }
            }
        }

        createdRoot?.let { owned ->
            val path = owned.path
            if (stillOwned(owned) && !Files.isSymbolicLink(path) &&
                Files.isDirectory(path, LinkOption.NOFOLLOW_LINKS)
            ) {
                runCatching { Files.deleteIfExists(path) }
            }
        }
    }

    private fun ownedPath(path: Path): OwnedPath =
        OwnedPath(path, runCatching {
            Files.readAttributes(path, BasicFileAttributes::class.java, LinkOption.NOFOLLOW_LINKS).fileKey()
        }.getOrNull())

    private fun stillOwned(owned: OwnedPath): Boolean {
        val expected = owned.fileKey ?: return false
        val current = runCatching {
            Files.readAttributes(owned.path, BasicFileAttributes::class.java, LinkOption.NOFOLLOW_LINKS).fileKey()
        }.getOrNull()
        return current != null && current == expected
    }

    private fun hasSymlinkComponent(root: Path, candidate: Path): Boolean {
        var current = root
        for (segment in root.relativize(candidate)) {
            current = current.resolve(segment)
            if (Files.isSymbolicLink(current)) return true
        }
        return false
    }

    private fun entryMatchesExistingFile(zip: ZipInputStream, existing: File, total: LongArray): Boolean {
        BufferedInputStream(FileInputStream(existing)).use { disk ->
            val zipBuffer = ByteArray(8192)
            val diskBuffer = ByteArray(8192)
            var entryBytes = 0L
            var zipCount = 0
            var diskCount = 0
            var zipIndex = 0
            var diskIndex = 0

            while (true) {
                if (zipIndex >= zipCount) {
                    zipCount = zip.read(zipBuffer)
                    zipIndex = 0
                }
                if (diskIndex >= diskCount) {
                    diskCount = disk.read(diskBuffer)
                    diskIndex = 0
                }
                if (zipCount < 0 || diskCount < 0) return zipCount == diskCount
                if (zipBuffer[zipIndex] != diskBuffer[diskIndex]) return false

                zipIndex++
                diskIndex++
                entryBytes++
                total[0]++
                if (entryBytes > MAX_ENTRY_BYTES || total[0] > MAX_TOTAL_BYTES) return false
            }
        }
    }

    private fun copyEntry(zip: ZipInputStream, output: FileOutputStream, total: LongArray) {
        val buffer = ByteArray(8192)
        var entryBytes = 0L

        while (true) {
            val count = zip.read(buffer)
            if (count < 0) return

            entryBytes += count
            total[0] += count
            if (entryBytes > MAX_ENTRY_BYTES || total[0] > MAX_TOTAL_BYTES) {
                throw IOException("ZIP payload exceeds configured size bounds")
            }
            output.write(buffer, 0, count)
        }
    }
}
