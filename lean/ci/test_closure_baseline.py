import io
import json
import pathlib
import subprocess
import tempfile
import unittest

from closure_baseline import BRANCH, POLICY_FILES, select_ancestor, verified_baseline


class VerifiedBaselineTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = pathlib.Path(self.temp.name)
        self.git("init", "-q", "-b", BRANCH)
        self.git("config", "user.name", "Test")
        self.git("config", "user.email", "test@example.invalid")
        self.legacy = self.commit("legacy", "lean/Brent/Left.lean", "old left")
        for path in POLICY_FILES:
            self.write(path, "new coverage policy")
        self.base = self.commit("coverage baseline", "lean/Brent/Right.lean", "old right")
        self.first = self.commit("first skipped push", "lean/Brent/Left.lean", "new left")
        self.head = self.commit("second skipped push", "lean/Brent/Right.lean", "new right")
        self.repo = "test/brent"
        self.env = {"GITHUB_EVENT_NAME": "push", "GITHUB_REF": "refs/heads/" + BRANCH,
                    "GITHUB_RUN_ATTEMPT": "1", "GITHUB_REPOSITORY": self.repo,
                    "GITHUB_SHA": self.head, "GITHUB_RUN_ID": "99", "GH_TOKEN": "fixture"}

    def git(self, *args):
        return subprocess.check_output(["git", *args], cwd=self.root, text=True).strip()

    def write(self, path, text):
        p = self.root / path
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text)

    def commit(self, message, path, text):
        self.write(path, text)
        self.git("add", ".")
        self.git("commit", "-qm", message)
        return self.git("rev-parse", "HEAD")

    def run_record(self, sha, **overrides):
        record = {"id": 10, "head_sha": sha, "status": "completed", "conclusion": "success",
                  "event": "push", "head_branch": BRANCH, "head_repository": {"full_name": self.repo}}
        record.update(overrides)
        return record

    def test_only_verified_ancestor_covers_skipped_pushes(self):
        runs = [self.run_record(self.first, conclusion="cancelled"), self.run_record(self.base)]
        base = select_ancestor(self.root, self.head, runs, self.repo, 99)
        self.assertEqual(base, self.base)
        changed = set(self.git("diff", "--name-only", base, self.head).splitlines())
        self.assertEqual(changed, {"lean/Brent/Left.lean", "lean/Brent/Right.lean"})

    def test_legacy_success_is_not_coverage(self):
        self.assertIsNone(select_ancestor(self.root, self.head, [self.run_record(self.legacy)], self.repo, 99))

    def test_failed_cancelled_queued_other_branch_repo_or_event_rejected(self):
        overrides = [{"conclusion": "failure"}, {"conclusion": "cancelled"}, {"status": "in_progress"},
                     {"head_branch": "other"}, {"head_repository": {"full_name": "other/repo"}},
                     {"event": "pull_request"}, {"id": 99}, {"head_sha": self.head}]
        for override in overrides:
            with self.subTest(override=override):
                self.assertIsNone(select_ancestor(self.root, self.head, [self.run_record(self.base, **override)], self.repo, 99))

    def test_nonancestor_rejected(self):
        self.git("checkout", "-qb", "side", self.base)
        side = self.commit("side", "lean/Brent/Side.lean", "unrelated")
        self.git("checkout", "-q", BRANCH)
        self.assertIsNone(select_ancestor(self.root, self.head, [self.run_record(side)], self.repo, 99))

    def test_policy_change_forces_full_selection(self):
        head = self.commit("new selector", "lean/ci/closure_matrix.py", "different policy")
        self.assertIsNone(select_ancestor(self.root, head, [self.run_record(self.base)], self.repo, 99))

    def test_api_lookup_and_manual_replay(self):
        def opener(request, timeout):
            self.assertEqual(timeout, 15)
            self.assertIn("lean-closure-foundations.yml/runs?", request.full_url)
            self.assertIn("status=success", request.full_url)
            return io.BytesIO(json.dumps({"workflow_runs": [self.run_record(self.base)]}).encode())
        self.assertEqual(verified_baseline(self.root, self.env, opener), self.base)
        self.assertIsNone(verified_baseline(self.root, dict(self.env, GITHUB_EVENT_NAME="workflow_dispatch"), opener))
        self.assertIsNone(verified_baseline(self.root, dict(self.env, GITHUB_RUN_ATTEMPT="2"), opener))
        self.assertIsNone(verified_baseline(self.root, dict(self.env, GH_TOKEN=""), opener))
        self.assertIsNone(verified_baseline(self.root, dict(self.env, GITHUB_SHA=self.first), opener))

    def test_api_errors_and_empty_history_fall_back(self):
        def unavailable(*args, **kwargs):
            raise OSError("offline")
        self.assertIsNone(verified_baseline(self.root, self.env, unavailable))
        self.assertIsNone(verified_baseline(self.root, self.env, lambda *a, **k: io.BytesIO(b'{"workflow_runs":[]}')))
        self.assertIsNone(verified_baseline(self.root, self.env, lambda *a, **k: io.BytesIO(b'invalid json')))


if __name__ == "__main__":
    unittest.main()
