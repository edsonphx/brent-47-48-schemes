#!/usr/bin/env python3
"""Trusted request resolution and fail-closed verification of cloud receipts."""
import json
import os
import re
import sys
import time
import urllib.parse
import urllib.request
from pathlib import Path

REPO = "edsonphx/brent-47-48-schemes"
CONTEXT = "Google Cloud Batch / Lean Build"
SHA = re.compile(r"[0-9a-f]{40}")
BRANCH = re.compile(r"release/[A-Za-z0-9._/-]+")

def get(path):
    req = urllib.request.Request(
        "https://api.github.com/repos/" + REPO + "/" + path,
        headers={"Authorization": "Bearer " + os.environ["GH_TOKEN"],
                 "Accept": "application/vnd.github+json",
                 "User-Agent": "brent-release-routing"})
    with urllib.request.urlopen(req, timeout=30) as response:
        return json.load(response)

def eligible(p, head, base):
    return (bool(SHA.fullmatch(head)) and bool(SHA.fullmatch(base))
            and p.get("state") == "open" and not p.get("draft", True)
            and p["head"]["sha"] == head
            and (p["head"].get("repo") or {}).get("full_name") == REPO
            and bool(BRANCH.fullmatch(p["head"]["ref"]))
            and p["base"]["ref"] == "main" and p["base"]["sha"] == base)

def resolve(event, payload, trusted_sha, api):
    if not SHA.fullmatch(trusted_sha):
        raise ValueError("Invalid trusted checkout revision")
    if event == "workflow_dispatch":
        inputs = payload["inputs"]
        number, head, base = (str(inputs[k]) for k in
                              ("pr_number", "expected_head", "expected_base"))
        if not number.isdecimal() or not SHA.fullmatch(head) or not SHA.fullmatch(base):
            raise ValueError("Invalid manual dispatch identity")
        p = api("pulls/" + number)
    elif event == "workflow_run":
        run = payload["workflow_run"]
        branch = run.get("head_branch", "")
        head = run.get("head_sha", "")
        if (run.get("event") != "pull_request" or run.get("conclusion") != "success"
                or run.get("path", "").split("@", 1)[0] != ".github/workflows/release-request.yml"
                or (run.get("head_repository") or {}).get("full_name") != REPO
                or not BRANCH.fullmatch(branch) or not SHA.fullmatch(head)):
            raise ValueError("Untrusted or ineligible release request")
        query = urllib.parse.urlencode({"state": "open", "base": "main",
                                        "head": REPO.split("/")[0] + ":" + branch,
                                        "per_page": 100})
        candidates = [p for p in api("pulls?" + query)
                      if eligible(p, head, trusted_sha) and p["head"]["ref"] == branch]
        if len(candidates) != 1:
            raise ValueError("Release request is stale, ambiguous, or not eligible")
        p = candidates[0]
        number, base = str(p["number"]), trusted_sha
        # Where GitHub supplies PR metadata, require the original event base too.
        matching = [q for q in run.get("pull_requests", [])
                    if str(q.get("number")) == number]
        if matching and any(q["base"]["sha"] != base or q["head"]["sha"] != head
                            for q in matching):
            raise ValueError("Request head or base changed")
    else:
        raise ValueError("Unsupported dispatch event")
    if base != trusted_sha or not eligible(p, head, base):
        raise ValueError("Release head or base changed")
    if api("branches/main")["commit"]["sha"] != base:
        raise ValueError("Main advanced before dispatch")
    return {"pr": number, "head": head, "base": base}

def receipt_state(status, head, base, api):
    """Only an exact, successful trusted public cloud run can satisfy the gate."""
    if status.get("context") != CONTEXT:
        return "missing"
    if not status.get("description", "").endswith(" | base " + base):
        return "missing"
    if (status.get("creator") or {}).get("login") != "github-actions[bot]":
        return "missing"
    match = re.fullmatch(
        r"https://github\.com/" + re.escape(REPO) + r"/actions/runs/([0-9]+)",
        status.get("target_url") or "")
    if not match:
        return "missing"
    run_id = match[1]
    run = api("actions/runs/" + run_id)
    if (run.get("path", "").split("@", 1)[0] != ".github/workflows/release-cloud.yml"
            or run.get("event") not in {"workflow_run", "workflow_dispatch"}
            or run.get("head_branch") != "main" or run.get("head_sha") != base):
        return "missing"
    if run.get("status") != "completed":
        return "pending"
    if run.get("conclusion") != "success":
        return "failure"
    if status.get("state") != "success" or status.get("description") != "Verified release | base " + base:
        return "failure"
    jobs = api("actions/runs/" + run_id + "/jobs?per_page=100")["jobs"]
    name = "Verified release " + head + " on " + base
    verified = [j for j in jobs if j.get("name") == name]
    return ("success" if len(verified) == 1
            and verified[0].get("conclusion") == "success" else "failure")

def output(**values):
    with open(os.environ["GITHUB_OUTPUT"], "a") as f:
        for k, v in values.items():
            f.write(f"{k}={v}\n")

def wait():
    head, base, pr = (os.environ[k] for k in ("PR_HEAD", "PR_BASE", "PR_NUMBER"))
    if not pr.isdecimal() or not SHA.fullmatch(head) or not SHA.fullmatch(base):
        raise SystemExit("Invalid gate identity")
    start = time.monotonic()
    deadline = start + 5 * 3600 + 15 * 60
    while True:
        if not eligible(get("pulls/" + pr), head, base):
            raise SystemExit("PR head or main base changed; exact verification required")
        # Full status entries include creator and are returned newest first.
        statuses = get("commits/" + head + "/statuses?per_page=100")
        status = next((s for s in statuses if s.get("context") == CONTEXT), {})
        state = receipt_state(status, head, base, get)
        print("Cloud receipt:", state, flush=True)
        if state == "success":
            output(state="success")
            return
        # Allow the new request (or a manual retry) time to supersede a stale failure.
        if os.environ.get("WINDOW") == "1" and time.monotonic() - start >= 900:
            if state in {"missing", "failure"}:
                raise SystemExit("No successful or active exact cloud request; inspect release-cloud")
        elif os.environ.get("WINDOW") != "1" and state in {"missing", "failure"}:
            raise SystemExit("Exact cloud verification failed or disappeared")
        if time.monotonic() >= deadline:
            output(state="continuing")
            return
        time.sleep(30)

if __name__ == "__main__":
    if sys.argv[1] == "resolve":
        event = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_text())
        output(**resolve(os.environ["GITHUB_EVENT_NAME"], event, os.environ["GITHUB_SHA"], get))
    elif sys.argv[1] == "wait":
        wait()
    else:
        raise SystemExit("Unknown command")
