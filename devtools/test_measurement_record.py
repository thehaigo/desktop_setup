import json
import tempfile
import unittest
from pathlib import Path

from devtools.measurement_record import ExistingExperimentError, create_record


class MeasurementRecordTests(unittest.TestCase):
    def test_new_experiment_writes_a_private_record(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            record = create_record(root, "ios-cache-ab-20261007", {"result": "pass"})

            self.assertEqual(
                json.loads(record.read_text(encoding="utf-8")), {"result": "pass"}
            )
            self.assertEqual(record.stat().st_mode & 0o777, 0o600)
            self.assertEqual(record.parent.stat().st_mode & 0o777, 0o700)

    def test_existing_experiment_is_rejected_without_changing_record(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            original = {"result": "original", "revision": 1}
            record = create_record(root, "ios-cache-ab-20261007", original)
            original_bytes = record.read_bytes()

            with self.assertRaises(ExistingExperimentError):
                create_record(root, "ios-cache-ab-20261007", {"result": "replacement"})

            self.assertEqual(record.read_bytes(), original_bytes)
            self.assertEqual(json.loads(record.read_text(encoding="utf-8")), original)

    def test_existing_experiment_directory_is_not_reused(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            existing = root / "ios-cache-ab-20261007"
            existing.mkdir()
            marker = existing / "unrelated.txt"
            marker.write_text("preserve", encoding="utf-8")

            with self.assertRaises(ExistingExperimentError):
                create_record(root, "ios-cache-ab-20261007", {"result": "new"})

            self.assertEqual(marker.read_text(encoding="utf-8"), "preserve")
            self.assertFalse((existing / "measurement-record.json").exists())

    def test_invalid_id_and_missing_root_fail_before_creating_output(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            with self.assertRaises(ValueError):
                create_record(root, "../overwrite", {"result": "new"})
            with self.assertRaises(FileNotFoundError):
                create_record(root / "missing", "ios-cache-ab-20261007", {"result": "new"})
            self.assertEqual(list(root.iterdir()), [])


if __name__ == "__main__":
    unittest.main()
