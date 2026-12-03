import os
import unittest
from unittest.mock import call, patch
from release_routing import REPO, CONTEXT, eligible, resolve, receipt_state, wait

HEAD, BASE, OTHER = "a"*40, "b"*40, "c"*40
def pr():
    return {"number":116, "state":"open", "draft":False,
            "head":{"sha":HEAD, "ref":"release/test", "repo":{"full_name":REPO}},
            "base":{"sha":BASE, "ref":"main"}}

class RoutingTests(unittest.TestCase):
    def setUp(self):
        self.p = pr()
        self.payload = {"workflow_run":{
            "head_branch":"release/test", "head_sha":HEAD,
            "head_repository":{"full_name":REPO}, "event":"pull_request",
            "conclusion":"success", "path":".github/workflows/release-request.yml",
            "pull_requests":[{"number":116,"head":{"sha":HEAD},"base":{"sha":BASE}}]}}
        self.run = {"path":".github/workflows/release-cloud.yml","event":"workflow_run",
                    "head_branch":"main","head_sha":BASE,
                    "status":"completed","conclusion":"success"}
        self.status = {"context":CONTEXT, "description":"Verified release | base "+BASE,
                       "creator":{"login":"github-actions[bot]"}, "state":"success",
                       "target_url":"https://github.com/"+REPO+"/actions/runs/42",
                       "url":"https://api.github.com/repos/"+REPO+"/statuses/"+HEAD,
                       "avatar_url":"https://github.com/images/bot.png",
                       "id":2, "node_id":"MDY6U3RhdHVzMg==",
                       "created_at":"2026-01-01T00:00:02Z",
                       "updated_at":"2026-01-01T00:00:02Z"}
        self.jobs = [{"name":"Verified release "+HEAD+" on "+BASE,"conclusion":"success"}]
    def api(self, path):
        if path.startswith("pulls?"): return [self.p]
        if path == "pulls/116": return self.p
        if path == "branches/main": return {"commit":{"sha":BASE}}
        if path == "actions/runs/42": return self.run
        if path == "actions/runs/42/jobs?per_page=100": return {"jobs":self.jobs}
        raise AssertionError(path)
    def test_exact_request(self):
        self.assertEqual(resolve("workflow_run",self.payload,BASE,self.api),
                         {"pr":"116","head":HEAD,"base":BASE})
    def test_manual_exact(self):
        self.assertEqual(resolve("workflow_dispatch",{"inputs":{"pr_number":"116",
                         "expected_head":HEAD,"expected_base":BASE}},BASE,self.api)["head"],HEAD)
    def test_draft_or_fork(self):
        self.p["draft"]=True
        self.assertFalse(eligible(self.p,HEAD,BASE))
        self.p["draft"]=False
        self.p["head"]["repo"]["full_name"]="fork/repo"
        self.assertFalse(eligible(self.p,HEAD,BASE))
    def test_changed_head(self):
        self.p["head"]["sha"]=OTHER
        with self.assertRaises(ValueError):
            resolve("workflow_run",self.payload,BASE,self.api)
    def test_changed_base(self):
        self.p["base"]["sha"]=OTHER
        with self.assertRaises(ValueError):
            resolve("workflow_run",self.payload,BASE,self.api)
    def test_untrusted_event(self):
        self.payload["workflow_run"]["head_repository"]["full_name"]="fork/repo"
        with self.assertRaises(ValueError):
            resolve("workflow_run",self.payload,BASE,self.api)
    def test_success(self):
        self.assertEqual(receipt_state(self.status,HEAD,BASE,self.api),"success")
    def test_stale_base(self):
        self.assertEqual(receipt_state(self.status,HEAD,OTHER,self.api),"missing")
    def test_wrong_workflow(self):
        self.run["path"]=".github/workflows/other.yml"
        self.assertEqual(receipt_state(self.status,HEAD,BASE,self.api),"missing")
    def test_wrong_creator(self):
        self.status["creator"]["login"]="other"
        self.assertEqual(receipt_state(self.status,HEAD,BASE,self.api),"missing")
    def test_wrong_release_job(self):
        self.jobs[0]["name"]="Verified release "+OTHER+" on "+BASE
        self.assertEqual(receipt_state(self.status,HEAD,BASE,self.api),"failure")
    def test_skipped_result(self):
        self.jobs[0]["conclusion"]="skipped"
        self.assertEqual(receipt_state(self.status,HEAD,BASE,self.api),"failure")
    def test_pending(self):
        self.run["status"]="in_progress"
        self.assertEqual(receipt_state(self.status,HEAD,BASE,self.api),"pending")
    def test_failed_run(self):
        self.run["conclusion"]="failure"
        self.assertEqual(receipt_state(self.status,HEAD,BASE,self.api),"failure")
    def test_missing_status(self):
        self.assertEqual(receipt_state({},HEAD,BASE,self.api),"missing")

    def status_api(self, statuses):
        def api(path):
            if path == "commits/"+HEAD+"/statuses?per_page=100":
                return statuses
            if path == "commits/"+HEAD+"/status":
                # The combined response has abbreviated entries without creator.
                return {"statuses":[{k:v for k,v in self.status.items()
                                     if k != "creator"}]}
            return self.api(path)
        return api

    def test_combined_entry_omits_creator_but_full_pending_status_is_trusted(self):
        self.run.update(status="in_progress", conclusion=None)
        self.status.update(state="pending", description="Verifying release | base "+BASE)
        combined = self.status_api([self.status])("commits/"+HEAD+"/status")
        abbreviated = combined["statuses"][0]
        self.assertEqual(set(abbreviated), {
            "url", "avatar_url", "id", "node_id", "state", "description",
            "target_url", "context", "created_at", "updated_at"})
        self.assertEqual(receipt_state(abbreviated,HEAD,BASE,self.api),"missing")
        self.assertEqual(receipt_state(self.status,HEAD,BASE,self.api),"pending")

    def test_wait_reads_full_statuses_and_keeps_latest_pending_receipt(self):
        older = dict(self.status, id=1, target_url="https://github.com/"+REPO+"/actions/runs/41")
        self.run.update(status="in_progress", conclusion=None)
        self.status.update(state="pending", description="Verifying release | base "+BASE)
        statuses = [dict(self.status, id=3, context="another check"), self.status, older]
        with patch.dict(os.environ, {"PR_HEAD":HEAD, "PR_BASE":BASE,
                                    "PR_NUMBER":"116", "WINDOW":"1"}, clear=True), \
                patch("release_routing.get", side_effect=self.status_api(statuses)) as api, \
                patch("release_routing.time.monotonic", side_effect=[0,901,901]), \
                patch("release_routing.time.sleep", side_effect=RuntimeError("next poll")) as sleep, \
                patch("release_routing.output") as output, patch("builtins.print") as printed:
            with self.assertRaisesRegex(RuntimeError, "next poll"):
                wait()
        self.assertEqual(api.call_args_list, [call("pulls/116"),
            call("commits/"+HEAD+"/statuses?per_page=100"), call("actions/runs/42")])
        printed.assert_called_once_with("Cloud receipt:", "pending", flush=True)
        sleep.assert_called_once_with(30)
        output.assert_not_called()

    def test_wait_full_success_requires_exact_verified_job(self):
        with patch.dict(os.environ, {"PR_HEAD":HEAD, "PR_BASE":BASE,
                                    "PR_NUMBER":"116"}, clear=True), \
                patch("release_routing.get", side_effect=self.status_api([self.status])) as api, \
                patch("release_routing.time.monotonic", return_value=0), \
                patch("release_routing.time.sleep") as sleep, \
                patch("release_routing.output") as output, patch("builtins.print"):
            wait()
        self.assertEqual(api.call_args_list, [call("pulls/116"),
            call("commits/"+HEAD+"/statuses?per_page=100"), call("actions/runs/42"),
            call("actions/runs/42/jobs?per_page=100")])
        output.assert_called_once_with(state="success")
        sleep.assert_not_called()

    def test_wait_rejects_newest_untrusted_status_instead_of_older_success(self):
        latest = dict(self.status, id=3, creator={"login":"other"})
        with patch.dict(os.environ, {"PR_HEAD":HEAD, "PR_BASE":BASE,
                                    "PR_NUMBER":"116"}, clear=True), \
                patch("release_routing.get", side_effect=self.status_api([latest,self.status])) as api, \
                patch("release_routing.time.monotonic", return_value=0), \
                patch("release_routing.output") as output, patch("builtins.print"):
            with self.assertRaisesRegex(SystemExit, "Exact cloud verification failed or disappeared"):
                wait()
        self.assertEqual(api.call_args_list, [call("pulls/116"),
            call("commits/"+HEAD+"/statuses?per_page=100")])
        output.assert_not_called()

if __name__ == "__main__":
    unittest.main()
