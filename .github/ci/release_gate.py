#!/usr/bin/env python3
"""Route release builds to Batch and require the exact trusted cloud receipt."""
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time
import urllib.request

REPO = "edsonphx/brent-47-48-schemes"
CONTEXT = "Google Cloud Batch / Lean Build"
SUCCESS = "Release snapshot compiled and audited on Google Cloud Batch"
SHA = re.compile(r"[0-9a-f]{40}")
PRIVATE_RUN = re.compile(r"https://github\.com/edsonphx/brent-lean-ci/actions/runs/[0-9]+")
ACTIONS_AVATAR = re.compile(r"https://avatars\.githubusercontent\.com/in/15368(?:\?.*)?")


def git(*args):
    return subprocess.check_output(["git", *args], text=True).strip()


def cloud_state(statuses):
    matches = [s for s in statuses if s.get("context") == CONTEXT]
    if not matches:
        return "missing"
    if len(matches) != 1:
        raise RuntimeError("Ambiguous cloud status")
    status = matches[0]
    creator = (status.get("creator") or {}).get("login")
    if creator != "github-actions[bot]" and not ACTIONS_AVATAR.fullmatch(status.get("avatar_url") or ""):
        raise RuntimeError("Cloud status is not from the GitHub Actions integration")
    state = status.get("state")
    if state == "success":
        if status.get("description") != SUCCESS or not PRIVATE_RUN.fullmatch(status.get("target_url") or ""):
            raise RuntimeError("Cloud success is not an exact release receipt")
    elif state not in {"pending", "failure", "error"}:
        raise RuntimeError("Unknown cloud status")
    return state


def get_cloud_state(head):
    if not SHA.fullmatch(head):
        raise RuntimeError("Invalid release SHA")
    req = urllib.request.Request(
        f"https://api.github.com/repos/{REPO}/commits/{head}/status",
        headers={"Authorization": "Bearer " + os.environ["GITHUB_TOKEN"],
                 "Accept": "application/vnd.github+json",
                 "X-GitHub-Api-Version": "2022-11-28",
                 "User-Agent": "brent-release-gate"})
    with urllib.request.urlopen(req, timeout=30) as response:
        data = json.load(response)
    if data.get("sha") != head:
        raise RuntimeError("Cloud status revision mismatch")
    return cloud_state(data["statuses"])


def select_route(event, payload, ref, head, parents, tree, tree_of, status_of):
    """All decisions refer to immutable commits and the exact checked-out tree."""
    if not SHA.fullmatch(head):
        raise RuntimeError("Invalid checked-out revision")
    if event == "pull_request":
        pr = payload["pull_request"]
        source = pr["head"]
        if source["ref"].startswith("release/"):
            if source["repo"]["full_name"] != REPO or pr["base"]["ref"] != "main" or pr["draft"]:
                raise RuntimeError("Not an eligible release PR; local compilation is forbidden")
            release_head = source["sha"]
            if not SHA.fullmatch(release_head):
                raise RuntimeError("Invalid release revision")
            if parents != [pr["base"]["sha"], release_head] or tree != tree_of(release_head):
                raise RuntimeError("PR merge tree differs from cloud release head; update the release branch")
            return "cloud-pr", release_head
    elif event == "push" and ref == "refs/heads/main":
        if len(parents) == 2 and parents[0] == payload.get("before"):
            release_head = parents[1]
            state = status_of(release_head)
            if state != "missing":
                if state != "success" or tree != tree_of(release_head):
                    raise RuntimeError("Merged release does not have an exact successful cloud receipt")
                return "cloud-verified", release_head
    elif event == "workflow_dispatch" and ref.startswith("refs/heads/release/"):
        raise RuntimeError("Release builds must be requested through the Google Cloud Batch PR workflow")
    return "local", head


def out(**values):
    with open(os.environ["GITHUB_OUTPUT"], "a") as f:
        for key, value in values.items():
            f.write(f"{key}={value}\n")


def route():
    head = git("rev-parse", "HEAD")
    if head != os.environ["GITHUB_SHA"]:
        raise RuntimeError("Checkout does not match workflow revision")
    parents = git("show", "-s", "--format=%P", head).split()
    payload = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_text())
    mode, verified_head = select_route(
        os.environ["GITHUB_EVENT_NAME"], payload, os.environ["GITHUB_REF"],
        head, parents, git("rev-parse", "HEAD^{tree}"),
        lambda rev: git("rev-parse", rev + "^{tree}"), get_cloud_state)
    print(f"Verification route: {mode}; exact revision: {verified_head}")
    out(mode=mode, head=verified_head)


def wait():
    head = os.environ["RELEASE_HEAD"]
    deadline = time.monotonic() + 325 * 60
    while True:
        state = get_cloud_state(head)
        print(f"Cloud receipt for {head}: {state}", flush=True)
        if state == "success":
            out(state="verified")
            return
        if state in {"failure", "error"}:
            raise SystemExit("Google Cloud Batch did not verify the exact release revision")
        if time.monotonic() >= deadline:
            out(state="continuing")
            return
        time.sleep(30)


if __name__ == "__main__":
    {"route": route, "wait": wait}[sys.argv[1]]()
