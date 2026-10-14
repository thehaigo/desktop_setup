package com.example.template_app

import java.io.ByteArrayInputStream
import java.io.ByteArrayOutputStream
import java.nio.file.Files
import java.util.zip.CRC32
import java.util.zip.ZipEntry
import java.util.zip.ZipOutputStream
import org.junit.Assert.assertEquals
import org.junit.Assert.assertFalse
import org.junit.Assert.assertTrue
import org.junit.Test

class SafeZipExtractorTest {
    @Test
    fun rejectsTraversalAndAbsoluteEntries() {
        val root = Files.createTempDirectory("safe-zip-root").toFile()
        val outside = requireNotNull(root.parentFile).resolve("escape-${System.nanoTime()}.txt")
        try {
            assertFalse(extract(root, zip("../${outside.name}" to "escape")))
            assertFalse(outside.exists())
            assertFalse(extract(root, zip("${outside.absolutePath}" to "escape")))
            assertFalse(outside.exists())
        } finally {
            root.deleteRecursively()
            outside.delete()
        }
    }

    @Test
    fun rejectsSymlinkTraversal() {
        val root = Files.createTempDirectory("safe-zip-root").toFile()
        val outside = Files.createTempDirectory("safe-zip-outside").toFile()
        try {
            Files.createSymbolicLink(root.toPath().resolve("linked"), outside.toPath())
            assertFalse(extract(root, zip("linked/escape.txt" to "escape")))
            assertFalse(outside.resolve("escape.txt").exists())
        } finally {
            root.deleteRecursively()
            outside.deleteRecursively()
        }
    }

    @Test
    fun preservesDifferentExistingFileAndReusesByteIdenticalAsset() {
        val root = Files.createTempDirectory("safe-zip-root").toFile()
        try {
            val existing = root.resolve("config/runtime.config")
            requireNotNull(existing.parentFile).mkdirs()
            existing.writeText("user-owned")

            assertFalse(extract(root, zip("config/runtime.config" to "replacement")))
            assertEquals("user-owned", existing.readText())

            assertTrue(extract(root, zip("config/runtime.config" to "user-owned")))
            assertEquals("user-owned", existing.readText())
        } finally {
            root.deleteRecursively()
        }
    }

    @Test
    fun rejectsDuplicateArchivePathsEvenWhenPayloadsAreIdentical() {
        val root = Files.createTempDirectory("safe-zip-root").toFile()
        val archive = rawZip(
            listOf(
                "same.txt" to "same bytes".toByteArray(),
                "same.txt" to "same bytes".toByteArray()
            )
        )
        try {
            assertFalse(extract(root, archive))
            assertFalse(root.resolve("same.txt").exists())
        } finally {
            root.deleteRecursively()
        }
    }

    @Test
    fun rollsBackOnlyFilesAndDirectoriesCreatedByThisArchive() {
        val root = Files.createTempDirectory("safe-zip-root").toFile()
        val existing = root.resolve("owned.txt")
        existing.writeText("keep existing bytes")
        try {
            assertFalse(
                extract(
                    root,
                    zip(
                        "new/nested/first.txt" to "created first",
                        "../escape.txt" to "must reject"
                    )
                )
            )

            assertEquals("keep existing bytes", existing.readText())
            assertFalse(root.resolve("new").exists())
        } finally {
            root.deleteRecursively()
        }
    }

    @Test
    fun extractsNewNestedAssetsWithoutChangingTheirBytes() {
        val root = Files.createTempDirectory("safe-zip-root").toFile()
        val payload = "runtime payload".toByteArray()
        try {
            assertTrue(extract(root, zipBytes("erts-16.2/bin/erlexec" to payload)))
            assertTrue(root.resolve("erts-16.2/bin/erlexec").readBytes().contentEquals(payload))
        } finally {
            root.deleteRecursively()
        }
    }

    private fun extract(root: java.io.File, bytes: ByteArray): Boolean =
        SafeZipExtractor.extract(root, ByteArrayInputStream(bytes))

    private fun zip(vararg entries: Pair<String, String>): ByteArray =
        zipBytes(*entries.map { (name, value) -> name to value.toByteArray() }.toTypedArray())

    private fun zipBytes(vararg entries: Pair<String, ByteArray>): ByteArray {
        val output = ByteArrayOutputStream()
        ZipOutputStream(output).use { zip ->
            entries.forEach { (name, value) ->
                zip.putNextEntry(ZipEntry(name))
                zip.write(value)
                zip.closeEntry()
            }
        }
        return output.toByteArray()
    }

    private fun rawZip(entries: List<Pair<String, ByteArray>>): ByteArray {
        val output = ByteArrayOutputStream()
        val central = ByteArrayOutputStream()

        entries.forEach { (name, value) ->
            val nameBytes = name.toByteArray(Charsets.UTF_8)
            val crc = CRC32().apply { update(value) }.value
            val offset = output.size()
            output.writeLe32(0x04034b50)
            output.writeLe16(20)
            output.writeLe16(0)
            output.writeLe16(0)
            output.writeLe16(0)
            output.writeLe16(0)
            output.writeLe32(crc)
            output.writeLe32(value.size.toLong())
            output.writeLe32(value.size.toLong())
            output.writeLe16(nameBytes.size)
            output.writeLe16(0)
            output.write(nameBytes)
            output.write(value)

            central.writeLe32(0x02014b50)
            central.writeLe16(20)
            central.writeLe16(20)
            central.writeLe16(0)
            central.writeLe16(0)
            central.writeLe16(0)
            central.writeLe16(0)
            central.writeLe32(crc)
            central.writeLe32(value.size.toLong())
            central.writeLe32(value.size.toLong())
            central.writeLe16(nameBytes.size)
            central.writeLe16(0)
            central.writeLe16(0)
            central.writeLe16(0)
            central.writeLe16(0)
            central.writeLe32(0)
            central.writeLe32(offset.toLong())
            central.write(nameBytes)
        }

        val centralOffset = output.size()
        val centralBytes = central.toByteArray()
        output.write(centralBytes)
        output.writeLe32(0x06054b50)
        output.writeLe16(0)
        output.writeLe16(0)
        output.writeLe16(entries.size)
        output.writeLe16(entries.size)
        output.writeLe32(centralBytes.size.toLong())
        output.writeLe32(centralOffset.toLong())
        output.writeLe16(0)
        return output.toByteArray()
    }

    private fun ByteArrayOutputStream.writeLe16(value: Int) {
        write(value and 0xff)
        write((value ushr 8) and 0xff)
    }

    private fun ByteArrayOutputStream.writeLe32(value: Long) {
        write((value and 0xff).toInt())
        write(((value ushr 8) and 0xff).toInt())
        write(((value ushr 16) and 0xff).toInt())
        write(((value ushr 24) and 0xff).toInt())
    }

    private fun ByteArrayOutputStream.writeLe32(value: Int) = writeLe32(value.toLong())
}
