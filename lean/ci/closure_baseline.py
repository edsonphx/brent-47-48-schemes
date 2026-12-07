#!/usr/bin/env python3
"""Find an ancestor with successful cumulative closure coverage, or use all groups."""
import json
import os
import re
import subprocess
import sys
import urllib.parse
import urllib.request

WORKFLOW = ".github/workflows/lean-closure-foundations.yml"
BRANCH = "lean/to-compile"
POLICY_FILES = (
    WORKFLOW,
    "lean/ci/closure_baseline.py",
    "lean/ci/closure_matrix.py",
    "lean/ci/test_closure_baseline.py",
    "lean/ci/test_closure_matrix.py",
    "lean/ci/check_axioms.py",
    "lean/ci/test_check_axioms.py",
)


def git_ok(root, *args):
    return subprocess.run(["git", *args], cwd=root, stdout=subprocess.DEVNULL,
                          stderr=subprocess.DEVNULL).returncode == 0


def select_ancestor(root, head, runs, repository, run_id):
    """The API response is only evidence for a successful run of this policy."""
    for run in runs:
        if not isinstance(run, dict):
            continue
        candidate = run.get("head_sha")
        source = run.get("head_repository") or {}
        if (not isinstance(candidate, str) or not re.fullmatch(r"[0-9a-f]{40}", candidate)
                or candidate == head or not isinstance(run.get("id"), int)
                or str(run["id"]) == str(run_id)
                or run.get("status") != "completed" or run.get("conclusion") != "success"
                or run.get("event") != "push" or run.get("head_branch") != BRANCH
                or not isinstance(source, dict)
                or source.get("full_name", "").lower() != repository.lower()):
            continue
        if not git_ok(root, "merge-base", "--is-ancestor", candidate, head):
            continue
        # Reject legacy runs, or runs under a different selector/checker policy.
        # A successful run of this exact workflow has passed the coverage gate.
        if not git_ok(root, "diff", "--quiet", candidate, head, "--", *POLICY_FILES):
            continue
        print(f"Cumulative closure baseline: {candidate} (successful run {run['id']})",
              file=sys.stderr)
        return candidate
    return None


def verified_baseline(root, env=None, opener=None):
    env = os.environ if env is None else env
    opener = urllib.request.urlopen if opener is None else opener
    # Explicit manual dispatches and reruns remain full diagnostic replays.
    if (env.get("GITHUB_EVENT_NAME") != "push"
            or env.get("GITHUB_REF") != "refs/heads/" + BRANCH
            or env.get("GITHUB_RUN_ATTEMPT") != "1"):
        return None
    repository = env.get("GITHUB_REPOSITORY", "")
    token = env.get("GH_TOKEN", "")
    head = env.get("GITHUB_SHA", "")
    run_id = env.get("GITHUB_RUN_ID", "")
    if (not token or not re.fullmatch(r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+", repository)
            or not re.fullmatch(r"[0-9a-f]{40}", head) or not run_id.isdigit()):
        return None
    try:
        if subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root,
                                   text=True).strip() != head:
            return None
        api = env.get("GITHUB_API_URL", "https://api.github.com").rstrip("/")
        query = urllib.parse.urlencode({"branch": BRANCH, "event": "push",
                                       "status": "success", "per_page": 100})
        endpoint = api + "/repos/" + repository + "/actions/workflows/" + WORKFLOW.split("/")[-1] + "/runs?" + query
        request = urllib.request.Request(endpoint, headers={
            "Authorization": "Bearer " + token,
            "Accept": "application/vnd.github+json",
            "X-GitHub-Api-Version": "2022-11-28",
            "User-Agent": "brent-closure-coverage",
        })
        with opener(request, timeout=15) as response:
            payload = json.load(response)
        runs = payload.get("workflow_runs") if isinstance(payload, dict) else None
        if not isinstance(runs, list):
            return None
        return select_ancestor(root, head, runs, repository, run_id)
    except (OSError, ValueError, TypeError, AttributeError, subprocess.SubprocessError):
        # API/auth/rate-limit/history failures must increase work, never skip it.
        print("Unable to establish a verified closure baseline; selecting all groups.", file=sys.stderr)
        return None
