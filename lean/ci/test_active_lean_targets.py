#!/usr/bin/env python3
"""No-compiler regression tests for the active Lean inventory."""
import json
from pathlib import Path
import tempfile
import unittest

from active_lean_targets import MANIFEST, blob_id, inventory, imports


class ActiveTargets(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.source = "lean/Brent/Retired.lean"
        self.archive = "docs/legacy-certificates/packed-elimination/" + self.source + ".txt"
        data = b"import Init\ndef old := 1\n"
        self.write(self.archive, data)
        manifest = {"entries": [{"source": self.source, "archive": self.archive,
                                 "blob": blob_id(data), "bytes": len(data),
                                 "replacement": False}]}
        self.write(MANIFEST, json.dumps(manifest).encode())
        self.active = "lean/Brent/Active.lean"
        self.write(self.active, b"import Init\ndef current := 1\n")

    def write(self, path, data):
        target = self.root / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)

    def test_only_active_source(self):
        self.assertEqual(inventory(self.root), ([self.active], 1))

    def test_stale_source_fails(self):
        self.write(self.source, b"def stale := 1\n")
        with self.assertRaisesRegex(ValueError, "Retired source restored"):
            inventory(self.root)

    def test_live_import_fails(self):
        self.write(self.active, b"/- nested /- import Ignore -/ -/\npublic import\n Brent.Retired\n")
        with self.assertRaisesRegex(ValueError, "Active import of retired module"):
            inventory(self.root)

    def test_archive_tampering_fails(self):
        self.write(self.archive, b"changed")
        with self.assertRaisesRegex(ValueError, "Archived blob changed"):
            inventory(self.root)

    def test_comments_and_cache_ignored(self):
        self.write(self.active, b"-- import Brent.Retired\nimport Init\n/- import Brent.Retired -/\ndef x := 0\n")
        self.write("lean/.lake/build/Brent/Retired.lean", b"import Brent.Retired\n")
        self.assertEqual(inventory(self.root), ([self.active], 1))


if __name__ == "__main__":
    unittest.main()
