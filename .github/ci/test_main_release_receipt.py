import copy
import json
import os
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from main_release_receipt import REPO, CONTEXT, main, verified_merge

MERGE, HEAD, BASE, TREE, OTHER = (c * 40 for c in "abcde")


class MainReleaseReceiptTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.event_path = Path(temporary.name) / 'event.json'
        self.event = {"after": MERGE, "ref": "refs/heads/main"}
        self.event_path.write_text(json.dumps(self.event))
        self.env = {"GITHUB_EVENT_NAME": "push", "GITHUB_REF": "refs/heads/main",
                    "GITHUB_REPOSITORY": REPO, "GITHUB_SHA": MERGE,
                    "GITHUB_EVENT_PATH": str(self.event_path)}
        self.checkout = "\n".join([MERGE, TREE, BASE + " " + HEAD])
        self.head_tree = TREE
        self.dirty = False
        self.associated = [{"number": 116, "merge_commit_sha": MERGE}]
        self.pr = {"number": 116, "merged": True, "state": "closed", "draft": False,
                   "merge_commit_sha": MERGE,
                   "head": {"sha": HEAD, "ref": "release/dps48", "repo": {"full_name": REPO}},
                   "base": {"sha": BASE, "ref": "main", "repo": {"full_name": REPO}}}
        self.status = {"context": CONTEXT, "creator": {"login": "github-actions[bot]"},
                       "description": "Verified release | base " + BASE, "state": "success",
                       "target_url": "https://github.com/" + REPO + "/actions/runs/42"}
        self.statuses = [self.status]
        self.run = {"path": ".github/workflows/release-cloud.yml", "event": "workflow_run",
                    "head_branch": "main", "head_sha": BASE,
                    "status": "completed", "conclusion": "success"}
        self.jobs = [{"name": "Verified release " + HEAD + " on " + BASE,
                      "conclusion": "success"}]
        self.requests = []

    def git(self, *args):
        if args == ("show", "-s", "--format=%H%n%T%n%P", "HEAD"):
            return self.checkout
        if len(args) == 4 and args[:3] == ("show", "-s", "--format=%T"):
            return self.head_tree
        if args == ("diff", "--quiet", "HEAD", "--"):
            if self.dirty:
                raise subprocess.CalledProcessError(1, ["git", *args])
            return ""
        raise AssertionError(args)

    def api(self, path):
        self.requests.append(path)
        if path == "commits/" + MERGE + "/pulls?per_page=100": return self.associated
        if path == "pulls/116": return self.pr
        if path == "commits/" + HEAD + "/statuses?per_page=100": return self.statuses
        if path == "actions/runs/42": return self.run
        if path == "actions/runs/42/jobs?per_page=100": return {"jobs": self.jobs}
        raise AssertionError(path)

    def check(self):
        return verified_merge(self.env, self.git, self.api)

    def test_exact_verified_merge(self):
        self.assertEqual(self.check(), {"reused": True, "main": MERGE, "head": HEAD,
            "base": BASE, "tree": TREE, "pr": 116, "receipt_url": self.status["target_url"]})
        self.assertEqual(self.requests, ["commits/" + MERGE + "/pulls?per_page=100",
            "pulls/116", "commits/" + HEAD + "/statuses?per_page=100",
            "actions/runs/42", "actions/runs/42/jobs?per_page=100"])

    def test_non_main_push_contexts(self):
        for key, value in [("GITHUB_EVENT_NAME", "pull_request"),
                           ("GITHUB_EVENT_NAME", "workflow_dispatch"),
                           ("GITHUB_REF", "refs/heads/lean/to-compile"),
                           ("GITHUB_REPOSITORY", "other/repository"),
                           ("GITHUB_SHA", OTHER), ("GITHUB_SHA", "invalid")]:
            with self.subTest(key=key, value=value):
                env = dict(self.env, **{key: value})
                with self.assertRaises(ValueError): verified_merge(env, self.git, self.api)
        self.assertEqual(self.requests, [])

    def test_wrong_push_payload(self):
        for event in [{}, dict(self.event, after=OTHER),
                      dict(self.event, ref='refs/heads/develop')]:
            with self.subTest(event=event):
                self.event_path.write_text(json.dumps(event))
                with self.assertRaises(ValueError): self.check()
        self.assertEqual(self.requests, [])

    def test_wrong_local_checkout(self):
        self.checkout = "\n".join([OTHER, TREE, BASE + " " + HEAD])
        with self.assertRaisesRegex(ValueError, 'Checkout differs'): self.check()
        self.assertEqual(self.requests, [])

    def test_wrong_merge_parents(self):
        for parents in [BASE, BASE + " " + HEAD + " " + OTHER,
                        BASE + " " + BASE, HEAD + " " + BASE,
                        OTHER + " " + HEAD, BASE + " " + OTHER]:
            with self.subTest(parents=parents):
                self.checkout = "\n".join([MERGE, TREE, parents])
                with self.assertRaises(ValueError): self.check()

    def test_tree_change_or_dirty_checkout(self):
        self.head_tree = OTHER
        with self.assertRaisesRegex(ValueError, "Complete merge tree"): self.check()
        self.head_tree = TREE
        self.dirty = True
        with self.assertRaises(subprocess.CalledProcessError): self.check()
        self.assertEqual(self.requests, [])

    def test_missing_or_ambiguous_pr_association(self):
        for associated in [[], self.associated * 2, {},
                           [{"number": 116, "merge_commit_sha": OTHER}],
                           [{"number": "116", "merge_commit_sha": MERGE}]]:
            with self.subTest(associated=associated):
                self.associated = associated
                with self.assertRaises(ValueError): self.check()

    def test_wrong_merged_pr_identity(self):
        original = copy.deepcopy(self.pr)
        for path, value in [(('number',), 117), (('merged',), False),
            (('state',), 'open'), (('draft',), True), (('merge_commit_sha',), OTHER),
            (('head', 'sha'), OTHER), (('base', 'sha'), OTHER),
            (('head', 'ref'), 'feature/test'), (('base', 'ref'), 'develop'),
            (('head', 'repo', 'full_name'), 'fork/repo'),
            (('base', 'repo', 'full_name'), 'fork/repo')]:
            with self.subTest(path=path):
                self.pr = copy.deepcopy(original)
                node = self.pr
                for key in path[:-1]: node = node[key]
                node[path[-1]] = value
                with self.assertRaises(ValueError): self.check()

    def test_pending_failed_or_untrusted_receipt(self):
        original_status, original_run = copy.deepcopy(self.status), dict(self.run)
        cases = [('author', 'other'), ('base', OTHER), ('context', 'checkpoint'),
                 ('status', 'pending'), ('status', 'failure'),
                 ('run_status', 'in_progress'), ('run_conclusion', 'failure'),
                 ('run_conclusion', 'skipped'), ('workflow', '.github/workflows/other.yml'),
                 ('run_base', OTHER), ('run_branch', 'release/dps48'), ('run_event', 'push')]
        for kind, value in cases:
            with self.subTest(kind=kind, value=value):
                self.status = copy.deepcopy(original_status)
                self.statuses = [self.status]
                self.run = dict(original_run)
                if kind == 'author': self.status['creator']['login'] = value
                elif kind == 'base': self.status['description'] = 'Verified release | base ' + value
                elif kind == 'context': self.status['context'] = value
                elif kind == 'status': self.status['state'] = value
                elif kind == 'run_status': self.run['status'] = value
                elif kind == 'run_conclusion': self.run['conclusion'] = value
                elif kind == 'workflow': self.run['path'] = value
                elif kind == 'run_base': self.run['head_sha'] = value
                elif kind == 'run_branch': self.run['head_branch'] = value
                elif kind == 'run_event': self.run['event'] = value
                with self.assertRaises(ValueError): self.check()

    def test_missing_ambiguous_or_wrong_verification_job(self):
        correct = copy.deepcopy(self.jobs)
        for jobs in [[], correct * 2,
                     [dict(correct[0], conclusion='skipped')],
                     [dict(correct[0], name='Verified release ' + OTHER + ' on ' + BASE)],
                     [dict(correct[0], name='Verified release ' + HEAD + ' on ' + OTHER)]]:
            with self.subTest(jobs=jobs):
                self.jobs = jobs
                with self.assertRaises(ValueError): self.check()

    def test_latest_context_is_checked_before_authentication(self):
        self.statuses = [dict(self.status, context='other check'), self.status]
        self.assertTrue(self.check()['reused'])
        self.statuses.insert(0, dict(self.status, creator={'login': 'other'}))
        with self.assertRaises(ValueError): self.check()

    def test_newer_pending_or_failed_status_cannot_reuse_older_success(self):
        for state in ['pending', 'failure']:
            with self.subTest(state=state):
                self.statuses = [dict(self.status, state=state), self.status]
                with self.assertRaises(ValueError): self.check()
        self.statuses = []
        with self.assertRaises(ValueError): self.check()

    def test_api_error_selects_normal_verification(self):
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / 'output'
            receipt = Path(directory) / 'receipt.json'
            with patch.dict(os.environ, dict(self.env, GITHUB_OUTPUT=str(output)), clear=True), \
                    patch('main_release_receipt.git', side_effect=self.git), \
                    patch('main_release_receipt.get', side_effect=OSError('API unavailable')), \
                    patch('main_release_receipt.RECEIPT', receipt), patch('builtins.print'):
                main()
            self.assertEqual(output.read_text(), 'verified=false\n')
            self.assertIs(json.loads(receipt.read_text())['reused'], False)

    def test_success_writes_exact_receipt_and_only_then_enables_reuse(self):
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / 'output'
            receipt = Path(directory) / 'receipt.json'
            with patch.dict(os.environ, dict(self.env, GITHUB_OUTPUT=str(output)), clear=True), \
                    patch('main_release_receipt.git', side_effect=self.git), \
                    patch('main_release_receipt.get', side_effect=self.api), \
                    patch('main_release_receipt.RECEIPT', receipt), patch('builtins.print'):
                main()
            self.assertEqual(output.read_text(), 'verified=true\n')
            record = json.loads(receipt.read_text())
            self.assertEqual((record['main'], record['head'], record['base'], record['tree']),
                             (MERGE, HEAD, BASE, TREE))


if __name__ == '__main__':
    unittest.main()
