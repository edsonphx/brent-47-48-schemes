#!/usr/bin/env python3
"""Install the audited original-order catalogue into a clean PR #233 checkout.

No Lean invocation, no workflow dispatch, no cache deletion. Requires a local
copy of the already generated proof bundle. --push creates a commit and uses
an ordinary fast-forward push; concurrent remote changes are never overwritten.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import zipfile

BRANCH = "audit/prometheus-integral-publication"
BUNDLE_SHA = "24d11e20aef1034fb6ed44e670390f4995cb48245dd9715c235ac212ad16ca16"
BASE = "lean/Brent/Paper2/SourceProvenance/Kauers/"
EVIDENCE = "verification/kauers-snapshot/"
FILES = {
    BASE + "X47Snapshot.lean",
    BASE + "X47SnapshotData.lean",
    "lean/KauersOriginalSnapshotAudit.lean",
    *[EVIDENCE + x for x in (
        "README.md", "build_snapshot.py", "files.jsonl.gz", "listings.sha256.json",
        "manifest.json.gz", "original47-bindings.json", "recovered-lean-masks.hex",
        "register.py", "replay-summary.json", "replay_archive.py", "tables.json")],
}
REGISTRY = "lean/ci/closure_groups.json"
RECEIPT = "verification/kauers-catalogue-snapshot-receipt.json"
DOC = "docs/kauers-catalogue-coverage.md"
SOURCE = BASE + "CatalogueSnapshot.lean"
SOURCE_BLOB = "756d0a0571fc5baed80e81f36de7943a78309176"

def require(ok, message):
    if not ok:
        raise SystemExit(message)

def git(*args, capture=False):
    r = subprocess.run(["git", *args], check=True, text=True,
                       stdout=subprocess.PIPE if capture else None)
    return r.stdout.strip() if capture else None

def sha(b):
    return hashlib.sha256(b).hexdigest()

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bundle", type=Path)
    parser.add_argument("--push", action="store_true")
    args = parser.parse_args()
    bundle = args.bundle.expanduser().resolve()
    require(bundle.is_file() and sha(bundle.read_bytes()) == BUNDLE_SHA,
            "Proof bundle missing or SHA-256 differs; no files changed.")
    root = Path(git("rev-parse", "--show-toplevel", capture=True))
    import os
    os.chdir(root)
    require(git("branch", "--show-current", capture=True) == BRANCH,
            "Run only in a checkout of PR #233's branch.")
    require(not git("status", "--porcelain", "--untracked-files=no", capture=True),
            "Tracked changes present; use a clean checkout.")
    remote = git("remote", "get-url", "origin", capture=True)
    require(remote.rstrip("/").removesuffix(".git").endswith(
        "github.com/edsonphx/brent-47-48-schemes") or
        remote.rstrip("/").removesuffix(".git").endswith(
        "github.com:edsonphx/brent-47-48-schemes"),
        "Unexpected origin; no files changed.")
    if args.push:
        git("fetch", "origin", BRANCH)
        git("merge", "--ff-only", "FETCH_HEAD")
    require(git("hash-object", SOURCE, capture=True) == SOURCE_BLOB,
            "Canonical source changed; review before installing.")
    receipt = json.loads(Path(RECEIPT).read_text())
    require(receipt["proof_bundle_sha256"] == BUNDLE_SHA,
            "Current receipt differs.")
    with zipfile.ZipFile(bundle) as z:
        names = z.namelist()
        require(len(names) == len(FILES) and set(names) == FILES,
                "Unexpected bundle members.")
        require(z.testzip() is None, "Corrupted bundle.")
        payload = {name: z.read(name) for name in names}
    for name, data in payload.items():
        p = Path(name)
        require(not p.is_symlink(), "Symlink destination: " + name)
        require(all(not q.is_symlink() for q in p.parents),
                "Symlink parent: " + name)
        require(not p.exists() or p.read_bytes() == data,
                "Existing different file; refusing overwrite: " + name)
    saved = {name: Path(name).read_bytes() if Path(name).exists() else None
             for name in {*FILES, REGISTRY, RECEIPT, DOC}}
    try:
        for name, data in payload.items():
            p = Path(name)
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_bytes(data)
        # The pinned bundle's register script checks all 99,101 decoded
        # permutations, actual Lean tables, all relevant source hashes,
        # and the live closure registry. No external process invokes Lean.
        subprocess.run([sys.executable, EVIDENCE + "register.py"], check=True)
        receipt["ordered_large_payload_in_this_commit"] = True
        receipt["original_order_payload_published_to_repository"] = True
        receipt["lean_kernel_verified"] = False
        receipt["scope"] = (
            "Complete original-order source payload and exhaustive receipt "
            "installed in this repository tree. External exact replay binds "
            "the captured source bytes to the Lean term-order data. "
            "Independent publisher/TLS authentication and kernel acceptance "
            "are not claimed.")
        Path(RECEIPT).write_text(json.dumps(receipt, indent=2) + "\n")
        marker = "## Original-order payload installed"
        doc = Path(DOC).read_text()
        if marker not in doc:
            Path(DOC).write_text(doc + "\n" + marker + "\n\n"
                "The pinned complete bundle is installed under "
                "verification/kauers-snapshot/ and the two X47Snapshot modules. "
                "All 99,101 original term orders and the 19 small source tables "
                "are checked by register.py. The original archive can be "
                "replayed independently with replay_archive.py. The new "
                "audit entrypoint is registered without starting Lean or CI. "
                "Kernel acceptance and independent publisher authentication "
                "remain open.\n")
    except BaseException:
        for name, old in saved.items():
            p = Path(name)
            if old is None:
                if p.exists():
                    p.unlink()
            else:
                p.write_bytes(old)
        raise
    paths = sorted({*FILES, REGISTRY, RECEIPT, DOC})
    if args.push:
        git("add", "--", *paths)
        if git("diff", "--cached", "--name-only", capture=True):
            git("commit", "-m", "Install complete original-order Kauers catalogue certificates")
        # Deliberately no force push; a race leaves the local commit intact.
        git("push", "origin", "HEAD:refs/heads/" + BRANCH)
        print("Published:", git("rev-parse", "HEAD", capture=True))
    else:
        print("Installed and verified. Review git status; no commit/push performed.")

if __name__ == "__main__":
    main()
