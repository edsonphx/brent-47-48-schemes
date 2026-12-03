#!/usr/bin/env python3
"""Reuse a completed release receipt only for its identical-tree main merge."""
import json
import os
import subprocess
from pathlib import Path

from release_routing import BRANCH, CONTEXT, REPO, SHA, get, receipt_state

RECEIPT = Path("receipts/main-release-receipt.json")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def git(*args):
    return subprocess.check_output(["git", *args], text=True).strip()


def verified_merge(env, git_read, api):
    require(env.get("GITHUB_EVENT_NAME") == "push"
            and env.get("GITHUB_REF") == "refs/heads/main"
            and env.get("GITHUB_REPOSITORY") == REPO,
            "Not an exact main push")
    sha = env.get("GITHUB_SHA", "")
    require(bool(SHA.fullmatch(sha)), "Invalid main revision")
    event = json.loads(Path(env["GITHUB_EVENT_PATH"]).read_text())
    require(event.get("after") == sha and event.get("ref") == "refs/heads/main",
            "Push payload differs from the exact main revision")
    checkout = git_read("show", "-s", "--format=%H%n%T%n%P", "HEAD").splitlines()
    require(len(checkout) == 3 and checkout[0] == sha,
            "Checkout differs from the main push revision")
    tree, parents = checkout[1], checkout[2].split()
    require(len(parents) == 2 and len(set(parents)) == 2
            and all(SHA.fullmatch(p) for p in parents),
            "Main revision is not a two-parent merge")
    base, head = parents
    require(bool(SHA.fullmatch(tree))
            and git_read("show", "-s", "--format=%T", head) == tree,
            "Complete merge tree differs from the release head")
    git_read("diff", "--quiet", "HEAD", "--")

    associated = api("commits/" + sha + "/pulls?per_page=100")
    require(isinstance(associated, list) and len(associated) == 1,
            "Missing or ambiguous merged PR association")
    number = associated[0].get("number")
    require(type(number) is int and number > 0
            and associated[0].get("merge_commit_sha") == sha,
            "Associated PR does not identify this merge")
    p = api("pulls/" + str(number))
    require(p.get("number") == number and p.get("merged") is True
            and p.get("state") == "closed" and p.get("draft") is False
            and p.get("merge_commit_sha") == sha,
            "PR is not the completed merge being checked")
    require(p["head"]["sha"] == head and p["base"]["sha"] == base
            and (p["head"].get("repo") or {}).get("full_name") == REPO
            and (p["base"].get("repo") or {}).get("full_name") == REPO
            and bool(BRANCH.fullmatch(p["head"]["ref"]))
            and p["base"]["ref"] == "main",
            "Release PR repository, branch, head, or parent base differs")

    # Select the latest context before authentication; never fall back to an
    # older trusted success behind a newer pending, failed, or untrusted status.
    statuses = api("commits/" + head + "/statuses?per_page=100")
    status = next((s for s in statuses if s.get("context") == CONTEXT), {})
    require(receipt_state(status, head, base, api) == "success",
            "No completed successful trusted exact-release receipt")
    return {"reused": True, "main": sha, "head": head, "base": base,
            "tree": tree, "pr": number, "receipt_url": status["target_url"]}


def main():
    try:
        record = verified_merge(os.environ, git, get)
    except Exception as error:
        # This is an optimization. Unavailable or malformed evidence selects
        # the existing full verification path, rather than accepting a receipt.
        record = {"reused": False, "reason": str(error)}
    RECEIPT.parent.mkdir(parents=True, exist_ok=True)
    RECEIPT.write_text(json.dumps(record, indent=2) + "\n")
    with open(os.environ["GITHUB_OUTPUT"], "a") as stream:
        stream.write("verified=" + str(record["reused"]).lower() + "\n")
    print(json.dumps(record, sort_keys=True))


if __name__ == "__main__":
    main()
