import unittest
from release_routing import REPO, CONTEXT, eligible, resolve, receipt_state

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
                       "target_url":"https://github.com/"+REPO+"/actions/runs/42"}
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

if __name__ == "__main__":
    unittest.main()
