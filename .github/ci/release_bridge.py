#!/usr/bin/env python3
"""Trusted release bridge; executes no PR code and prints no private logs."""
import json
import os
import re
import sys
import time
import urllib.error
import urllib.request

PUBLIC = "edsonphx/brent-47-48-schemes"
PRIVATE = "edsonphx/brent-lean-ci"
CONTEXT = "Google Cloud Batch / Lean Build"
PUBLIC_TOKEN = os.environ.get("PUBLIC_TOKEN", "")
PRIVATE_TOKEN = os.environ.get("PRIVATE_TOKEN", "")
HEAD = os.environ["PR_HEAD"]
BASE = os.environ["PR_BASE"]
PR = os.environ["PR_NUMBER"]
REQUEST = os.environ["REQUEST_ID"]
RUN = os.getenv("PRIVATE_RUN_ID", "")
PUBLIC_URL = f"https://github.com/{PUBLIC}/actions/runs/{os.environ['GITHUB_RUN_ID']}"
for value in (HEAD, BASE):
    if not re.fullmatch(r"[0-9a-f]{40}", value):
        raise SystemExit("Invalid revision")
if not PR.isdecimal() or not re.fullmatch(r"[0-9]+-[0-9]+", REQUEST):
    raise SystemExit("Invalid request identity")

def api(repo, path, token, body=None):
    if not token:
        raise RuntimeError("Missing required GitHub credential")
    req = urllib.request.Request(
        f"https://api.github.com/repos/{repo}/{path}",
        data=None if body is None else json.dumps(body).encode(),
        headers={
            "Authorization": "Bearer " + token,
            "Accept": "application/vnd.github+json",
            "Content-Type": "application/json",
            "X-GitHub-Api-Version": "2022-11-28",
            "User-Agent": "brent-release-bridge",
        },
    )
    try:
        with urllib.request.urlopen(req, timeout=30) as response:
            raw = response.read()
            return json.loads(raw) if raw else None
    except urllib.error.HTTPError as err:
        raise RuntimeError(f"GitHub API {err.code} for {repo}/{path}") from None

def out(**values):
    with open(os.environ["GITHUB_OUTPUT"], "a") as f:
        for k, v in values.items():
            f.write(f"{k}={v}\n")

def private_url(run):
    return f"https://github.com/{PRIVATE}/actions/runs/{run}" if run.isdecimal() else PUBLIC_URL

def status(state, description, run=""):
    api(PUBLIC, "statuses/" + HEAD, PUBLIC_TOKEN, {
        "state": state,
        "context": CONTEXT,
        "description": (description + " | base " + BASE)[:140],
        "target_url": PUBLIC_URL,
    })

def current():
    p = api(PUBLIC, "pulls/" + PR, PUBLIC_TOKEN)
    return (p["state"] == "open" and not p["draft"]
            and p["head"]["sha"] == HEAD and p["head"]["repo"]["full_name"] == PUBLIC
            and p["base"]["sha"] == BASE
            and p["head"]["ref"].startswith("release/") and p["base"]["ref"] == "main")

def dispatch():
    status("pending", "Requesting exact-revision Google Cloud Batch build")
    if not PRIVATE_TOKEN:
        raise SystemExit("Set BRENT_CI_TOKEN in repository Actions secrets (private CI Actions read/write).")
    if not current():
        raise SystemExit("Release PR head or eligibility changed before dispatch")
    api(PRIVATE, "actions/workflows/batch-lean.yml/dispatches", PRIVATE_TOKEN, {
        "ref": "main",
        "inputs": {"pr_number": PR, "request_id": REQUEST,
                   "expected_head": HEAD, "expected_base": BASE, "retry": "false"},
    })
    title = f"Release PR #{PR} / {REQUEST}"
    deadline = time.monotonic() + 180
    while time.monotonic() < deadline:
        runs = api(PRIVATE, "actions/workflows/batch-lean.yml/runs?event=workflow_dispatch&per_page=100", PRIVATE_TOKEN)["workflow_runs"]
        hits = [r for r in runs if r.get("display_title") == title and r.get("head_branch") == "main"]
        if len(hits) > 1:
            raise RuntimeError("Duplicate private dispatch identity")
        if hits:
            run = str(hits[0]["id"])
            if not run.isdecimal():
                raise RuntimeError("Invalid private run identity")
            out(run_id=run)
            status("pending", "Google Cloud Batch build requested; open Details for live logs", run)
            print("Private CI run:", private_url(run), flush=True)
            return
        time.sleep(5)
    raise RuntimeError("Private workflow did not appear after dispatch")

def follow():
    if not current():
        raise RuntimeError("Release head or production base changed")
    if not RUN.isdecimal():
        raise RuntimeError("Missing exact private run ID")
    title = f"Release PR #{PR} / {REQUEST}"
    deadline = time.monotonic() + 5 * 3600 + 15 * 60
    while True:
        if not current():
            raise RuntimeError("Release head or production base changed")
        run = api(PRIVATE, "actions/runs/" + RUN, PRIVATE_TOKEN)
        if run.get("display_title") != title or run.get("event") != "workflow_dispatch":
            raise RuntimeError("Private run identity mismatch")
        print(f"Cloud CI run {RUN}: {run['status']} / {run.get('conclusion')}", flush=True)
        if run["status"] == "completed":
            jobs = api(PRIVATE, f"actions/runs/{RUN}/jobs?per_page=100", PRIVATE_TOKEN)["jobs"]
            result = [j for j in jobs if j["name"] == "Exact release build result"]
            ok = run.get("conclusion") == "success" and len(result) == 1 and result[0].get("conclusion") == "success"
            out(state="success" if ok else "failure")
            if not ok:
                raise SystemExit("Cloud release workflow did not verify the release")
            return
        if time.monotonic() >= deadline:
            out(state="continuing")
            return
        time.sleep(20)

def finish():
    states = [os.getenv(f"WINDOW{i}", "") for i in range(1, 4)]
    results = [os.getenv(f"RESULT{i}", "") for i in range(1, 4)]
    ok = os.getenv("DISPATCH_RESULT") == "success" and any(
        a == "success" and b == "success" for a, b in zip(states, results)
    )
    if ok and current():
        status("success", "Verified release", RUN)
        print("Verified Google Cloud Batch result:", private_url(RUN))
    else:
        status("failure", "Cloud build not verified, cancelled, or release head changed", RUN)
        raise SystemExit("Google Cloud Batch release not verified; see Details")

if __name__ == "__main__":
    {"dispatch": dispatch, "follow": follow, "finish": finish}[sys.argv[1]]()
