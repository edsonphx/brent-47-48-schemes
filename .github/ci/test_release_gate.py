import unittest
from release_gate import CONTEXT, REPO, SUCCESS, cloud_state, select_route

BASE, HEAD, MERGE = "a" * 40, "b" * 40, "c" * 40


class ReleaseGateTests(unittest.TestCase):
    def pr(self, branch="release/test", repo=REPO, draft=False):
        return {"pull_request": {"head": {"ref": branch, "repo": {"full_name": repo}, "sha": HEAD},
                                 "base": {"ref": "main", "sha": BASE}, "draft": draft}}

    def route(self, event, payload, ref="refs/pull/6/merge", tree="same", status="success", parents=None):
        return select_route(event, payload, ref, MERGE, [BASE, HEAD] if parents is None else parents,
                            tree, lambda _: "same", lambda _: status)

    def test_release_uses_cloud(self):
        self.assertEqual(self.route("pull_request", self.pr()), ("cloud-pr", HEAD))

    def test_coordinator_unchanged(self):
        self.assertEqual(self.route("pull_request", self.pr("lean/to-compile")), ("local", MERGE))

    def test_release_tree_mismatch_blocks(self):
        with self.assertRaises(RuntimeError):
            self.route("pull_request", self.pr(), tree="different")

    def test_wrong_parent_blocks(self):
        with self.assertRaises(RuntimeError):
            self.route("pull_request", self.pr(), parents=[HEAD, BASE])

    def test_draft_and_fork_never_build_locally(self):
        for pr in (self.pr(draft=True), self.pr(repo="other/repo")):
            with self.assertRaises(RuntimeError):
                self.route("pull_request", pr)

    def test_verified_release_merge_not_recompiled(self):
        self.assertEqual(self.route("push", {"before": BASE}, "refs/heads/main"), ("cloud-verified", HEAD))

    def test_other_merge_keeps_local_verification(self):
        self.assertEqual(self.route("push", {"before": BASE}, "refs/heads/main", status="missing"), ("local", MERGE))

    def test_unverified_or_different_release_merge_blocks(self):
        for state, tree in (("pending", "same"), ("failure", "same"), ("success", "different")):
            with self.assertRaises(RuntimeError):
                self.route("push", {"before": BASE}, "refs/heads/main", tree=tree, status=state)

    def test_manual_release_never_compiles_locally(self):
        with self.assertRaises(RuntimeError):
            self.route("workflow_dispatch", {}, "refs/heads/release/test")

    def test_cloud_receipt_validation(self):
        valid = {"context": CONTEXT, "state": "success", "description": SUCCESS,
                 "target_url": "https://github.com/edsonphx/brent-lean-ci/actions/runs/123",
                 "creator": {"login": "github-actions[bot]"}}
        self.assertEqual(cloud_state([]), "missing")
        self.assertEqual(cloud_state([valid]), "success")
        self.assertEqual(cloud_state([{**valid, "state": "pending"}]), "pending")
        for invalid in ({**valid, "creator": {"login": "someone"}},
                        {**valid, "description": "Submitted"},
                        {**valid, "target_url": "https://example.com/run/123"}):
            with self.assertRaises(RuntimeError):
                cloud_state([invalid])


if __name__ == "__main__":
    unittest.main()
