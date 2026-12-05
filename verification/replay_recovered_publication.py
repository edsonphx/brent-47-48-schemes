#!/usr/bin/env python3
"""Opt-in, isolated Cloud replay of recovered publication sources.

No jobs, network, Lean, Lake, cache or CI operations. Default is plan-only.
Each execution uses a new output directory and an exact git archive.
A selected subset never counts as the complete plan. Failures are retained.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import shutil
import stat
import subprocess
import sys
from zipfile import ZipFile

BUNDLE = "ae3efdd034d3ead6f5f632f2a5f6ced05bc2a12670dba865385fac7b91a41992"
JET_SEED = "c4e148dea61dfa413cc89cb5061189a7ec21768d942307539572c6b94e8625ef"
REPO = Path(__file__).resolve().parents[1]
PY = sys.executable

def require(ok, message):
    if not ok:
        raise RuntimeError(message)

def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()

def git(*args):
    return subprocess.check_output(["git", "-C", str(REPO), *args]).decode().strip()

def json_write(path, obj):
    tmp = path.with_suffix(path.suffix + ".tmp")
    tmp.write_text(json.dumps(obj, indent=2, sort_keys=True) + "\n")
    tmp.replace(path)

def extract(bundle, dest):
    with ZipFile(bundle) as z:
        seen = set()
        for info in z.infolist():
            p = PurePosixPath(info.filename)
            mode = info.external_attr >> 16
            require(not p.is_absolute() and bool(p.parts) and ".." not in p.parts
                    and "\\" not in info.filename and not stat.S_ISLNK(mode)
                    and str(p) not in seen, "unsafe/duplicate ZIP member: " + info.filename)
            seen.add(str(p))
        z.extractall(dest)

def unpack_git(rev, dest):
    # Export only tracked inputs, never .git, .lake, or a live worktree.
    dest.mkdir()
    archive = dest.parent / "source.tar"
    with archive.open("xb") as out:
        subprocess.run(["git", "-C", str(REPO), "archive", "--format=tar", rev,
                        "verification", "lean"], stdout=out, check=True)
    subprocess.run(["tar", "-xf", str(archive), "-C", str(dest)], check=True)
    archive.unlink()

def plan(bundle, out, jobs):
    source = out / "source"
    original = out / "original"
    archive = original / "characteristic-zero/archives"
    v = source / "verification"
    stages = []
    def add(name, group, cmd, cwd=source, omp=1):
        stages.append({"name": name, "group": group, "argv": list(map(str, cmd)),
                       "cwd": str(cwd), "omp_threads": omp})
    def py(name, group, script, *args):
        add(name, group, [PY, v / script, *args])
    def node(name, script, *args):
        add(name, "independent", ["node", v / script, *args])
    add("authenticate-original", "authentication",
        ["bash", original / "verify_definitive.sh", "--check"], original)
    py("original-tables", "binding", "verify_recovered_input_tables.py", bundle, "--root", source)
    py("incidence", "binding", "verify_incidence_archive.py", bundle, source)
    py("ambient", "binding", "verify_ambient_source.py", bundle, source)
    py("transport", "binding", "verify_transport_archive.py", bundle)
    py("eta-literals", "binding", "four_slot_correction_source_binding.py", bundle)
    py("eta-archive-copies", "binding", "verify_eta_archive_chain.py", bundle)
    py("nonlinear-literals", "binding", "verify_nonlinear_source_coefficients.py",
       "--root", source, "--four-slot", archive / "DPS48_four_slot_provenance_audit.zip",
       "--nonlinear", archive / "DPS48_nonlinear_compatibility_certificate.zip")
    py("weighted-literals", "binding", "verify_weighted_source_coefficients.py", archive, "--root", source)
    py("jet-archive", "binding", "verify_jet_archive_binding.py", "--root", source)
    py("graph", "independent", "verify_upstream_graph_coefficients.py", bundle)
    py("cofactors", "independent", "verify_source_adjugates.py", bundle, "cofactors")
    for m in range(2):
        for h in range(4):
            py("products-%d-%d" % (m, h), "independent", "verify_source_adjugates.py",
               bundle, "products", m, h, h+1)
    py("weights", "independent", "verify_inverse_weights.py", bundle)
    for i in range(0, 64, 8):
        py("resolvent-%02d-%02d" % (i, i+7), "independent",
           "verify_resolvent_numerators.py", bundle, i, i+8)
    py("trace", "independent", "verify_trace_selector.py", bundle)
    for r in range(2):
        py("correction-%d" % r, "independent", "verify_four_slot_correction.py", bundle, r)
    py("eta", "independent", "verify_eta_coefficients.py", bundle)
    py("catalogue-gauges", "independent", "verify_catalogue_gauges.py", bundle)
    node("binary-commutants", "replay_binary_commutant_equivalence.mjs", source)
    node("restricted-charts", "replay_restricted_chart_certificates.mjs", source)
    node("stationary-support", "regenerate_stationary_support.mjs", source)
    node("source-witnesses", "verify_publication_source_witnesses.mjs")
    add("finite-jet-seed", "independent", [PY, v / "prepare_finite_jet_seed.py"])
    add("finite-jet-compile", "independent",
        ["g++", "-O3", "-std=c++17", "-fopenmp", v / "regenerate_finite_jets.cpp",
         "-o", out / "regenerate-finite-jets"])
    add("finite-jet-regenerate", "independent",
        [out / "regenerate-finite-jets", v / "seed.bin", out / "degree-", "6"], omp=jobs)
    add("finite-jet-compare", "independent", [PY, "-c", JET_COMPARE, v, out])
    # Original driver executes all twenty arithmetic stages, then original
    # upstream provenance, integral minor and six independent binary checks.
    add("historical-full-replay", "historical",
        ["bash", original / "verify_definitive.sh", out / "historical", jobs], original)
    return stages

JET_COMPARE = r"""
import hashlib, json, sys
from pathlib import Path
import numpy as np
v, out = map(Path, sys.argv[1:])
seed = v / 'seed.bin'
if hashlib.sha256(seed.read_bytes()).hexdigest() != 'c4e148dea61dfa413cc89cb5061189a7ec21768d942307539572c6b94e8625ef':
    raise ValueError('seed mismatch')
records = []
with np.load(v/'rational-DPS48.npz', allow_pickle=False) as q, np.load(v/'dps48-jets-Q.npz', allow_pickle=False) as j:
    for degree, count, key in [(2,55,None),(3,220,'cubic'),(4,715,'quartic'),(5,2002,'quintic'),(6,5005,'sextic')]:
        expected = -q['preimages'] if key is None else j[key]
        if expected.shape != (count,2304):
            raise ValueError('original shape: '+str(degree))
        raw = np.fromfile(out/('degree-'+str(degree)+'.bin'), dtype='<i4')
        if raw.size != count*2304 or not np.array_equal(raw.reshape(count,2304), expected):
            raise ValueError('regenerated coefficient mismatch: '+str(degree))
        records.append({'degree':degree,'rows':count,'coefficients':int(raw.size),
                        'sha256':hashlib.sha256(raw.tobytes()).hexdigest()})
print(json.dumps({'degrees':records,'coefficients':sum(r['coefficients'] for r in records),'mismatches':0}))
"""

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--bundle", required=True, type=Path)
    p.add_argument("--out", required=True, type=Path)
    p.add_argument("--revision", required=True, help="exact commit object ID")
    p.add_argument("--jobs", required=True, type=int, help="operator-allocated CPU concurrency")
    p.add_argument("--profile", choices=("all", "binding", "independent", "historical"), default="all")
    p.add_argument("--execute", action="store_true", help="explicitly permit local computation")
    a = p.parse_args()
    import re
    require(re.fullmatch(r"[0-9a-f]{40}", a.revision), "use an exact 40-hex Git commit")
    require(git("rev-parse", a.revision + "^{commit}") == a.revision, "revision is not a commit")
    require(1 <= a.jobs <= 30, "jobs must be 1..30")
    bundle, out = a.bundle.resolve(), a.out.resolve()
    require(out != REPO and REPO not in out.parents, "output must be outside live checkout")
    require(out not in bundle.parents, "input cannot be under output")
    all_stages = plan(bundle, out, a.jobs)
    stages = [s for s in all_stages if s["group"] == "authentication" or
              a.profile == "all" or s["group"] == a.profile]
    spec = {"revision": a.revision, "bundle": str(bundle), "bundle_sha256": BUNDLE,
            "jobs": a.jobs, "profile": a.profile, "stages": stages,
            "runner_sha256": sha(Path(__file__).resolve())}
    if not a.execute:
        print(json.dumps(spec, indent=2))
        return 0
    require(sys.flags.optimize == 0, "assertions must remain enabled")
    require(bundle.is_file() and sha(bundle) == BUNDLE, "original bundle hash mismatch")
    require(not out.exists(), "use a new output directory, never a cached replay")
    for program in ("git", "tar", "bash", "sha256sum", "unzip"):
        require(shutil.which(program), "missing executable: " + program)
    if a.profile in ("all", "independent"):
        for program in ("g++", "node"):
            require(shutil.which(program), "missing executable: " + program)
    out.mkdir(parents=True)
    json_write(out / "plan.json", spec)
    extract(bundle, out / "original")
    unpack_git(a.revision, out / "source")
    # The run must use exactly the committed driver, not a modified live copy.
    require(sha(out / "source/verification/replay_recovered_publication.py") ==
            spec["runner_sha256"], "runner differs from selected commit")
    logs = out / "logs"
    logs.mkdir()
    env = dict(os.environ, OPENBLAS_NUM_THREADS="1", MKL_NUM_THREADS="1",
               NUMEXPR_NUM_THREADS="1", PYTHONDONTWRITEBYTECODE="1")
    env.pop("PYTHONOPTIMIZE", None)
    env.pop("PYTHONPATH", None)
    results = {}
    auth_pass = False
    failed_jet = False
    for s in stages:
        name = s["name"]
        if (name != "authenticate-original" and not auth_pass) or (
                name in ("finite-jet-compile", "finite-jet-regenerate", "finite-jet-compare") and failed_jet):
            results[name] = {"status": "blocked"}
        else:
            log = logs / (name + ".log")
            print("RUN", name, flush=True)
            with log.open("xb") as f:
                try:
                    status = subprocess.run(s["argv"], cwd=s["cwd"], stdout=f,
                                            stderr=subprocess.STDOUT,
                                            env=dict(env, OMP_NUM_THREADS=str(s["omp_threads"]))).returncode
                except OSError as exc:
                    f.write((repr(exc) + "\n").encode())
                    status = 127
            results[name] = {"status": "pass" if status == 0 else "failed", "exit": status,
                             "log_sha256": sha(log), "log": str(log.relative_to(out))}
            if name == "authenticate-original":
                auth_pass = status == 0
            if name.startswith("finite-jet-") and status != 0:
                failed_jet = True
        json_write(out / "status.json", results)
    passed = all(row["status"] == "pass" for row in results.values())
    receipt = {"revision": a.revision, "bundle_sha256": BUNDLE, "plan_sha256": sha(out/"plan.json"),
               "status_sha256": sha(out/"status.json"), "stages": results,
               "selected_profile_pass": passed, "complete_runner_plan_pass": passed and a.profile == "all",
               "universal_manuscript_coverage_claimed": False, "lean_kernel_receipt": False}
    json_write(out / "receipt.json", receipt)
    print(json.dumps(receipt, indent=2))
    return 0 if passed else 1

if __name__ == "__main__":
    sys.exit(main())
