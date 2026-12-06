#!/usr/bin/env python3
"""Verify the preserved twenty-stage historical receipt, not the arithmetic.
Run from the checkout root or pass its path. Standard library only.
"""
import hashlib
import json
import re
import sys
from pathlib import Path
from zipfile import ZipFile

def ck(ok, message):
    if not ok:
        raise ValueError(message)

def sha(b):
    return hashlib.sha256(b).hexdigest()

def manifest(data):
    rows = []
    for line in data.decode().splitlines():
        m = re.fullmatch(r"([0-9a-f]{64})  (.+)", line)
        ck(m is not None, "manifest record")
        rows.append((m[2], m[1]))
    ck(len(dict(rows)) == len(rows), "duplicate manifest record")
    return dict(rows)

def verify(root):
    root = root / "verification/certificates/dps48"
    external = (root / "AUDIT_RECEIPT.sha256").read_bytes()
    archives = (root / "ARCHIVES.sha256").read_bytes()
    runner = (root / "verify_full_chain.sh").read_bytes()
    pinned = manifest(external)
    source = manifest(archives)
    ck(len(pinned) == 63 and len(source) == 12, "manifest counts")
    with ZipFile(root / "audit-receipts.zip") as z:
        names = z.namelist()
        ck(len(names) == len(set(names)), "duplicate ZIP member")
        manifests = [n for n in names if n == "AUDIT_RECEIPT.sha256" or n.endswith("/AUDIT_RECEIPT.sha256")]
        ck(len(manifests) == 1, "manifest member")
        prefix = manifests[0][:-len("AUDIT_RECEIPT.sha256")]
        def get(n):
            return z.read(prefix + n)
        ck(get("AUDIT_RECEIPT.sha256") == external, "manifest mismatch")
        ck({n for n in names if not n.endswith("/")} ==
           {prefix + n for n in pinned} | {prefix + "AUDIT_RECEIPT.sha256"}, "member coverage")
        for n, h in pinned.items():
            ck(sha(get(n)) == h, n)
        ck(get("ARCHIVES.sha256") == archives and get("verify_full_chain.sh") == runner, "checkout mismatch")
        status = json.loads(get("status.json"))
        ck(len(status) == 20 and all(type(v) is int and v == 0 for v in status.values()), "status")
        rows = []
        for stage in sorted(status):
            p = "logs/" + stage
            r = json.loads(get(p + ".checkpoint.json"))
            ck(r["stage"] == stage and r["exit"] == 0 and get(p + ".exit").strip() == b"0", stage)
            ck(source[r["archive"]] == r["archive_sha256"] and r["runner_sha256"] == sha(runner)
               and r["log_sha256"] == pinned[p + ".log"], "checkpoint " + stage)
            ck(get(p + ".log").startswith(("STAGE " + stage + "\nCOMMAND " + r["command"] + "\n").encode()), "command " + stage)
            rows.append(r)
        ck(len({r["archive"] for r in rows}) == 12, "archive coverage")
    return {"manifest_entries":len(pinned),"stage_checkpoints":len(rows),"zero_exits":20,
            "archive_pins":len(source),"stage_arithmetic_rerun":False,"lean_kernel_receipt":False}

if __name__ == "__main__":
    print(json.dumps(verify(Path(sys.argv[1] if len(sys.argv)>1 else ".")),indent=2))
