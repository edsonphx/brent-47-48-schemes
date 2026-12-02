#!/usr/bin/env python3
"""Fail closed: skip costly replay only for verified, explicitly allowed documents."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

DOCUMENTS = {"README.md", "paper.tex", "paper.pdf"}
MANIFEST = "SHA256SUMS.txt"
SHA = re.compile(r"[0-9a-f]{40}")
ENTRY = re.compile(r"([0-9a-f]{64})  ([^\r\n]+)")


def git(repo, *args):
    return subprocess.check_output(["git", *args], cwd=repo, stderr=subprocess.DEVNULL)


def blob(repo, rev, name):
    entry = git(repo, "ls-tree", "-z", rev, "--", name)
    if not entry.startswith(b"100644 blob ") or not entry.endswith(b"\t" + name.encode() + b"\0"):
        raise ValueError(f"Not a regular tracked file: {name}")
    return git(repo, "show", f"{rev}:{name}")


def manifest(repo, rev):
    result = {}
    for line in blob(repo, rev, MANIFEST).decode("utf-8").splitlines():
        match = ENTRY.fullmatch(line)
        if not match or match[2] in result:
            raise ValueError("Invalid or duplicate checksum entry")
        result[match[2]] = match[1]
    return result


def classify(repo, event, base, expected_head):
    changed = []
    def full(reason):
        return {"mode": "full", "reason": reason, "base": base,
                "head": expected_head, "changed": changed}
    if event not in {"pull_request", "push"}:
        return full("Manual or unfamiliar event requires full verification")
    if not SHA.fullmatch(base or "") or not SHA.fullmatch(expected_head or ""):
        return full("Missing exact revision")
    try:
        head = git(repo, "rev-parse", "HEAD").decode().strip()
        if head != expected_head:
            return full("Checkout does not match event revision")
        if git(repo, "rev-parse", "--verify", base + "^{commit}").decode().strip() != base:
            return full("Baseline unavailable")
        if event == "pull_request" and git(repo, "rev-parse", "HEAD^1").decode().strip() != base:
            return full("PR merge checkout does not match the event base")
        if event == "push":
            git(repo, "merge-base", "--is-ancestor", base, head)
        raw = git(repo, "diff", "--name-only", "-z", "--no-renames", base, head, "--")
        changed = [p.decode("utf-8") for p in raw.split(b"\0") if p]
        docs = set(changed) & DOCUMENTS
        if not docs or set(changed) - DOCUMENTS - {MANIFEST}:
            return full("Non-document, infrastructure, or unknown change")
        old, new = manifest(repo, base), manifest(repo, head)
        if list(old) != list(new) or any(old[p] != new[p] for p in old if p not in docs):
            return full("Integrity manifest changes outside the modified documents")
        for name in docs:
            blob(repo, base, name)
            data = blob(repo, head, name)
            if not data or new.get(name) != hashlib.sha256(data).hexdigest():
                return full("Document is empty or its SHA-256 receipt is invalid")
        return {"mode": "docs-only", "reason": "Only allowlisted documents and their checksum entries changed",
                "base": base, "head": head, "changed": changed}
    except (OSError, ValueError, subprocess.CalledProcessError):
        return full("Cannot establish an exact document-only change")


def main():
    event = os.environ.get("GITHUB_EVENT_NAME", "")
    payload = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_text())
    base = (payload.get("pull_request", {}).get("base", {}).get("sha", "")
            if event == "pull_request" else payload.get("before", ""))
    result = classify(Path.cwd(), event, base, os.environ.get("GITHUB_SHA", ""))
    print(json.dumps(result, indent=2))
    receipt = Path("receipts/change-scope.json")
    receipt.parent.mkdir(parents=True, exist_ok=True)
    receipt.write_text(json.dumps(result, indent=2) + "\n")
    with open(os.environ["GITHUB_OUTPUT"], "a") as out:
        out.write("mode=" + result["mode"] + "\n")


if __name__ == "__main__":
    main()
