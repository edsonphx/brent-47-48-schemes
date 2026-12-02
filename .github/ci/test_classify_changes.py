import hashlib
from pathlib import Path
import subprocess
import tempfile
import unittest
from classify_changes import classify


class ScopeTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.repo = Path(self.tmp.name)
        self.git("init", "-q")
        self.git("config", "user.name", "Scope Test")
        self.git("config", "user.email", "scope@example.invalid")
        self.write("README.md", "original\n")
        self.write("paper.tex", "original manuscript\n")
        self.write("paper.pdf", "original PDF\n")
        self.write("lean/Brent.lean", "def value := 1\n")
        self.update_manifest()
        self.base = self.commit()

    def git(self, *args):
        return subprocess.check_output(["git", *args], cwd=self.repo).decode().strip()

    def write(self, name, data):
        path = self.repo / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(data)

    def update_manifest(self):
        names = ["README.md", "paper.pdf", "paper.tex", "lean/Brent.lean"]
        self.write("SHA256SUMS.txt", "".join(hashlib.sha256((self.repo / p).read_bytes()).hexdigest() + "  " + p + "\n" for p in names))

    def commit(self):
        self.git("add", "-A")
        self.git("commit", "-qm", "fixture")
        return self.git("rev-parse", "HEAD")

    def mode(self, event="pull_request", base=None, head=None):
        return classify(self.repo, event, base or self.base, head or self.git("rev-parse", "HEAD"))["mode"]

    def docs(self):
        self.write("README.md", "revised\n")
        self.update_manifest()

    def test_document_only_pr_and_push(self):
        self.docs()
        self.commit()
        self.assertEqual(self.mode(), "docs-only")
        self.assertEqual(self.mode("push"), "docs-only")

    def test_lean_change(self):
        self.docs()
        self.write("lean/Brent.lean", "def value := 2\n")
        self.update_manifest()
        self.commit()
        self.assertEqual(self.mode(), "full")

    def test_workflow_change(self):
        self.docs()
        self.write(".github/workflows/verify.yml", "changed\n")
        self.commit()
        self.assertEqual(self.mode(), "full")

    def test_unknown_dependency(self):
        self.docs()
        self.write("toolchain.lock", "changed\n")
        self.commit()
        self.assertEqual(self.mode(), "full")

    def test_manifest_unrelated_change(self):
        self.docs()
        path = self.repo / "SHA256SUMS.txt"
        lines = path.read_text().splitlines()
        lines[-1] = "0" * 64 + "  lean/Brent.lean"
        path.write_text("\n".join(lines) + "\n")
        self.commit()
        self.assertEqual(self.mode(), "full")

    def test_invalid_document_checksum(self):
        self.write("README.md", "revised\n")
        self.commit()
        self.assertEqual(self.mode(), "full")

    def test_removed_document(self):
        (self.repo / "README.md").unlink()
        self.commit()
        self.assertEqual(self.mode(), "full")

    def test_manual_and_missing_base(self):
        self.docs()
        self.commit()
        self.assertEqual(self.mode("workflow_dispatch"), "full")
        self.assertEqual(self.mode(base="0" * 40), "full")
        self.assertEqual(self.mode(head="0" * 40), "full")

    def test_multiple_push_commits_and_wrong_pr_base(self):
        self.docs()
        self.commit()
        self.write("paper.tex", "revised manuscript\n")
        self.update_manifest()
        self.commit()
        self.assertEqual(self.mode("push"), "docs-only")
        self.assertEqual(self.mode(), "full")


if __name__ == "__main__":
    unittest.main()
