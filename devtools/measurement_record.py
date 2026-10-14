#!/usr/bin/env python3
"""Create immutable, experiment-scoped measurement records."""

from __future__ import annotations

import argparse
import json
import os
import re
import tempfile
from pathlib import Path
from typing import Any


_EXPERIMENT_ID = re.compile(r"\A[a-z0-9][a-z0-9-]{0,63}\Z")


class ExistingExperimentError(FileExistsError):
    """Raised when an experiment ID already has an output directory."""


def create_record(record_root: Path, experiment_id: str, payload: dict[str, Any]) -> Path:
    """Write a mode-0600 JSON record under a new experiment ID without overwriting."""
    if not _EXPERIMENT_ID.fullmatch(experiment_id):
        raise ValueError("experiment ID must be 1-64 lowercase letters, digits, or hyphens")
    if not isinstance(payload, dict):
        raise ValueError("record payload must be a JSON object")
    if not record_root.is_dir():
        raise FileNotFoundError("record root must already exist")

    encoded = (json.dumps(payload, indent=2, sort_keys=True) + "\n").encode("utf-8")
    experiment_dir = record_root / experiment_id
    try:
        experiment_dir.mkdir(mode=0o700)
    except FileExistsError as error:
        raise ExistingExperimentError(
            f"experiment record already exists: {experiment_id}"
        ) from error

    record_path = experiment_dir / "measurement-record.json"
    temporary_path: str | None = None
    try:
        descriptor, temporary_path = tempfile.mkstemp(
            prefix=".measurement-record-", suffix=".tmp", dir=experiment_dir
        )
        with os.fdopen(descriptor, "wb") as output:
            output.write(encoded)
            output.flush()
            os.fsync(output.fileno())

        # Hard-link creation fails if the destination already exists. Unlike replace,
        # this preserves an earlier record if a writer races this one.
        os.link(temporary_path, record_path)
        os.unlink(temporary_path)
        temporary_path = None
        directory_fd = os.open(experiment_dir, os.O_RDONLY)
        try:
            os.fsync(directory_fd)
        finally:
            os.close(directory_fd)
        return record_path
    except BaseException:
        if temporary_path is not None:
            try:
                os.unlink(temporary_path)
            except FileNotFoundError:
                pass
        if not record_path.exists():
            try:
                experiment_dir.rmdir()
            except OSError:
                pass
        raise


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("record_root", type=Path)
    parser.add_argument("experiment_id")
    parser.add_argument("payload_json", type=Path)
    args = parser.parse_args()

    try:
        payload = json.loads(args.payload_json.read_text(encoding="utf-8"))
        path = create_record(args.record_root, args.experiment_id, payload)
    except (OSError, ValueError, json.JSONDecodeError) as error:
        parser.error(str(error))

    print(path)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
