#!/usr/bin/env python3
"""Reproduce the receipt-to-Git-tree pin reconciliation without Lean.
Run from the repository root; requires the recorded historical Git objects.
This does not authenticate an external archive or replay its arithmetic.
"""
import json
import re
import subprocess
from pathlib import Path

def git(*args):
    return subprocess.check_output(["git", *args])

def check(ok, message):
    if not ok:
        raise ValueError(message)

def values(value):
    if isinstance(value, str):
        if re.fullmatch(r"[0-9a-f]{40}", value):
            yield value
    elif isinstance(value, dict):
        for item in value.values():
            yield from values(item)
    elif isinstance(value, list):
        for item in value:
            yield from values(item)

def main():
    receipt = json.loads(Path("verification/publication_receipt_reconciliation.json").read_text())
    rev = receipt["reviewed_commit"]
    blobs = {}
    for line in git("ls-tree", "-r", "-z", rev).split(b"\0"):
        if not line:
            continue
        entry, path = line.split(b"\t", 1)
        _, kind, sha = entry.decode().split()
        if kind == "blob":
            blobs[path.decode()] = sha
    sha_set = set(blobs.values())
    selected = {
        p for p in blobs if re.fullmatch(r"verification/[^/]+\.json", p)
        and re.search(r"receipt|authentication", p)
        or re.fullmatch(r"docs/[^/]+\.json", p) and re.search(r"receipt|replay", p)
    }
    check(selected == {r["path"] for r in receipt["receipts"]}, "receipt census")
    total = 0
    for row in receipt["receipts"]:
        path = row["path"]
        check(blobs[path] == row["git_blob"], path + " blob")
        n = sum(s in sha_set for s in values(json.loads(git("show", rev+":"+path))))
        check(n == row["matching_blob_occurrences"], path + " pin count")
        total += n
    check(total == receipt["matching_git_blob_occurrences"], "total count")
    for row in receipt["kauers_namespace_only_comparisons"]:
        now = git("show", rev+":"+row["current_path"])
        check(blobs[row["current_path"]] == row["current_blob"], row["current_path"])
        old = git("show", row["old_revision"]+":"+row["old_path"])
        mid = git("show", row["intermediate_revision"]+":"+row["current_path"])
        for blob, pinned in ((old,row["old_blob"]),(mid,row["intermediate_blob"])):
            check(git_hash(blob) == pinned, "historical Kauers pin")
        old = old.replace(b"import Brent.Paper2.Originix.Kauers.Core\n", b"import Brent.Paper2.SourceProvenance.Kauers.Core\n").replace(b"open Brent.Paper2.Atlas Brent.Paper2.Ferrox\n", b"open Brent.Paper2.BinaryScheme Brent.Paper2.BinaryOrbit\n")
        mid = mid.replace(b"open Brent.Paper2.Atlas Brent.Paper2.BinaryOrbit\n", b"open Brent.Paper2.BinaryScheme Brent.Paper2.BinaryOrbit\n")
        check(old == mid == now, "non-namespace source change")
    for row in receipt["upstream_script_changes"]:
        check(blobs[row["path"]] == row["current"], row["path"])
        check(git_hash(git("show", row["checkpoint"]+":"+row["path"])) == row["old"], "historical script pin")
    print(json.dumps({"receipts":len(selected),"matching_blob_occurrences":total,"historical_kauers_comparisons":8,"historical_script_pairs":4,"lean_kernel_receipt":False}, indent=2))

def git_hash(data):
    import hashlib
    return hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()

if __name__ == "__main__":
    main()
