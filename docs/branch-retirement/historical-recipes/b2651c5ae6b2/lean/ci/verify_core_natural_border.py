#!/usr/bin/env python3
"""Verify the complete natural witness border family in an isolated artifact root.

This runner is a candidate until its exact Git revision has passed CI.  Its
manifest records data and sources, not trusted mathematical conclusions.
"""
import argparse
import hashlib
import io
import json
import os
import pathlib
import platform
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import time
import traceback

TOOLCHAIN = "leanprover/lean4:v4.29.1"
COMPILER_SHA256 = "3e0d0d3d801675359f2d4cf9815bfdb417b20b92fdd9d48b3b14c95bbae28bbf"
INPUT_PINS = {
    "lean/lean-toolchain": "7dc000621e0046d1aada809e2b7177e64454645cf4c741e9daaf79c99ec2e7a2",
    "lean/ci/check_axioms.py": "6cf9f56f8432a03721e6836341df2f8b91bd7333c499742a1149745b34de41b6",
    "lean/ci/test_check_axioms.py": "76c4660db47f95737b4d4bc5bd1e8aeea32152b28ecada28d0bbc79b51585c29",
    "lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitness.lean": "a680e39ba72db172ba2f8fbdb04e367232f957b6d44a6269befd80d69488f5d5",
    "lean/Brent/Paper2/Residual/ActualAnchorNaturalMinorProduct.lean": "298980e1c0d6212d8ba2767b2bc095f0749b09036211188e0fd209a7f4fd0b89",
}
FAMILY_ID = "natural-witness-border"
RUNNER_PATH = "lean/ci/verify_core_natural_border.py"
WORKFLOW_PATH = ".github/workflows/natural-witness-border-verification.yml"
MANIFEST_PATH = "lean/ci/natural_witness_border_manifest.json"
PARTS = (".olean", ".olean.private", ".olean.server", ".ir")
NAME = r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*"
NAME_RE = re.compile(NAME)
SHA_RE = re.compile(r"[0-9a-f]{64}")
IMPORT_RE = re.compile(r"(?:(?:public|private|meta)\s+)*import[ \t]+(.+)")
QUERY_RE = re.compile(r"^#print axioms[ \t]+(" + NAME + r")[ \t]*$", re.M)
FORBIDDEN = re.compile(
    r"\b(?:sorry|sorryAx|admit|axiom|unsafe|native_decide|ofReduceBool|ofReduceNat|"
    r"trustCompiler|implemented_by|extern|run_cmd|run_elab|run_meta|run_tac|"
    r"elab|macro|syntax|declare_syntax_cat|initialize|builtin_initialize)\b"
)
PREFIX = "lean/Brent/Paper2/Residual/"
PROVIDERS = (
    PREFIX + "ActualAnchorPhysicalWitness.lean",
    PREFIX + "ActualAnchorNaturalMinorProduct.lean",
)
MATHEMATICS = (
    "lean/Brent/Arithmetic/RangeSumSupport.lean",
    PREFIX + "ActualAnchorNaturalWitnessBorder.lean",
    PREFIX + "ActualAnchorNaturalWitnessBorderSum.lean",
)
AUDIT_QUERIES = {
    "lean/RangeSumSupportAudit.lean": (
        "Brent.Arithmetic.RangeSumSupport.sum_range_eq_zero",
        "Brent.Arithmetic.RangeSumSupport.sum_range_eq_tail",
    ),
    "lean/ActualAnchorNaturalWitnessBorderAudit.lean": (
        "Brent.Paper2.Residual.ActualAnchor.PhysicalWitness.NaturalBorder.column_support",
        "Brent.Paper2.Residual.ActualAnchor.PhysicalWitness.NaturalBorder.solution_residue",
        "Brent.Paper2.Residual.ActualAnchor.PhysicalWitness.NaturalBorder.row_support",
        "Brent.Paper2.Residual.ActualAnchor.PhysicalWitness.NaturalBorder.row_product_residue",
        "Brent.Paper2.Residual.ActualAnchor.PhysicalWitness.NaturalBorder.corner_zero",
    ),
    "lean/ActualAnchorNaturalWitnessBorderSumAudit.lean": (
        "Brent.Paper2.Residual.ActualAnchor.PhysicalWitness.NaturalBorder.column_product_eq_sparse",
        "Brent.Paper2.Residual.ActualAnchor.PhysicalWitness.NaturalBorder.column_product_residue",
    ),
}
AUDIT_COUNTS = {path: len(queries) for path, queries in AUDIT_QUERIES.items()}
FAMILY = set(PROVIDERS + MATHEMATICS) | set(AUDIT_COUNTS)


class VerificationFailure(Exception):
    pass


def require(condition, message):
    if not condition:
        raise VerificationFailure(message)


def digest_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def canonical_json(value):
    return (json.dumps(value, sort_keys=True, indent=2) + "\n").encode()


def digest_json(value):
    return hashlib.sha256(canonical_json(value)).hexdigest()


def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name(path.name + ".tmp")
    temporary.write_bytes(canonical_json(value))
    temporary.replace(path)


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON key: " + key)
        result[key] = value
    return result


def relative_name(value):
    require(isinstance(value, str) and value, "Expected a nonempty relative path")
    path = pathlib.PurePosixPath(value)
    require(not path.is_absolute() and "\\" not in value and ":" not in value,
            "Nonportable or absolute path: " + value)
    require(bool(path.parts) and str(path) == value and all(part not in ("", ".", "..") for part in path.parts),
            "Noncanonical relative path: " + value)
    return path


def source_path(root, value):
    relative = relative_name(value)
    path = root.joinpath(*relative.parts)
    cursor = root
    for part in relative.parts:
        cursor = cursor / part
        require(not cursor.is_symlink(), "Source symlink is not allowed: " + value)
    require(path.is_file(), "Missing source: " + value)
    require(path.resolve().is_relative_to(root), "Source escapes checkout: " + value)
    return path


def module_name(value):
    relative_name(value)
    require(value.startswith("lean/") and value.endswith(".lean"),
            "A compilation unit must be a Lean source under lean/: " + value)
    name = value[5:-5].replace("/", ".")
    require(NAME_RE.fullmatch(name) is not None, "Invalid module name: " + name)
    return name


def mask_project_comments(text):
    """Mask nested Lean comments while retaining newlines and token boundaries.

    This numerical family has no string or quoted-identifier syntax. Reject it
    instead of pretending to parse interpolated metaprograms or escaped commands.
    """
    result = []
    depth = 0
    i = 0
    while i < len(text):
        if depth:
            if text.startswith("/-", i):
                depth += 1
                result.extend("  ")
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                result.extend("  ")
                i += 2
            else:
                result.append("\n" if text[i] == "\n" else " ")
                i += 1
        elif text.startswith("/-", i):
            depth = 1
            result.extend("  ")
            i += 2
        elif text.startswith("--", i):
            end = text.find("\n", i)
            if end == -1:
                result.extend(" " * (len(text) - i))
                i = len(text)
            else:
                result.extend(" " * (end - i))
                i = end
        else:
            require(text[i] not in ('"', "\u00ab", "\u00bb"),
                    "String or escaped-identifier syntax is outside this core witness contract")
            result.append(text[i])
            i += 1
    require(depth == 0, "Unterminated Lean block comment")
    return "".join(result)


def project_metadata(text):
    code = mask_project_comments(text)
    require(FORBIDDEN.search(code) is None, "Forbidden proof or metaprogramming construct")
    require(re.search(r"\b(?:prelude|module)\b", code) is None,
            "Use legacy modules with their full proof bodies and implicit Init")
    require(re.search(r"\bdecide\s*\+\s*native\b", code) is None,
            "Native decision is forbidden")
    require(re.search(r"\bset_option\s+(?:debug\.|compiler\.)", code) is None,
            "A project source may not override trust or compiler controls")
    for line in code.splitlines():
        if re.match(r"\s*set_option\s+Elab\.async\b", line):
            require(line.strip() == "set_option Elab.async false",
                    "Only synchronous elaboration is permitted")
    imports = []
    body = False
    import_lines = 0
    for line in code.splitlines():
        stripped = line.strip()
        if not stripped:
            continue
        match = IMPORT_RE.fullmatch(stripped)
        if match:
            require(not body, "Import after a module body")
            names = match[1].split()
            require(names and all(NAME_RE.fullmatch(name) for name in names),
                    "Unsupported import syntax")
            require(len(set(names)) == len(names), "Duplicate import on one line")
            imports.extend(names)
            import_lines += 1
        else:
            body = True
            if re.search(r"#[A-Za-z_]", stripped):
                require(QUERY_RE.fullmatch(line) is not None,
                        "Only unindented #print axioms commands are allowed")
    require(len(re.findall(r"\bimport\b", code)) == import_lines,
            "Unparsed import token")
    require(len(set(imports)) == len(imports), "Duplicate project import")
    queries = QUERY_RE.findall(code)
    require(len(set(queries)) == len(queries), "Duplicate axiom query")
    return {"imports": imports, "queries": queries}


def core_imports(text):
    """Read only a standard Init source header; do not parse its metaprogram body."""
    imports = []
    depth = 0
    for line in text.splitlines():
        clean = []
        i = 0
        while i < len(line):
            if depth:
                if line.startswith("/-", i):
                    depth += 1
                    i += 2
                elif line.startswith("-/", i):
                    depth -= 1
                    i += 2
                else:
                    i += 1
            elif line.startswith("/-", i):
                depth = 1
                clean.append(" ")
                i += 2
            elif line.startswith("--", i):
                break
            else:
                clean.append(line[i])
                i += 1
        code = "".join(clean).strip()
        if not code:
            continue
        if code in ("prelude", "module"):
            continue
        match = IMPORT_RE.fullmatch(code)
        if not match:
            break
        names = match[1].split()
        if names and names[0] == "all":
            names = names[1:]
        require(names and all(NAME_RE.fullmatch(name) for name in names),
                "Unrecognized Init import header")
        imports.extend(names)
    return imports


def file_record(path, label, boundary=None):
    require(not path.is_symlink(), "Artifact symlink is not allowed: " + str(path))
    if not path.exists():
        return {"path": label, "present": False, "bytes": None, "sha256": None}
    require(path.is_file(), "Expected regular artifact: " + str(path))
    if boundary is not None:
        require(path.resolve().is_relative_to(boundary.resolve()),
                "Artifact escapes its declared root: " + str(path))
    return {"path": label, "present": True, "bytes": path.stat().st_size,
            "sha256": digest_file(path)}


def bundle(root, module, require_olean=True):
    stem = module.replace(".", "/")
    result = {suffix: file_record(root / (stem + suffix), stem + suffix, root)
              for suffix in PARTS}
    if require_olean:
        require(result[".olean"]["present"], "Missing output .olean for " + module)
    return result


def init_snapshot(prefix):
    source_root = prefix / "src/lean"
    artifact_root = prefix / "lib/lean"
    require(source_root.is_dir() and artifact_root.is_dir(), "Incomplete pinned toolchain")
    require(not (artifact_root / "Brent").exists(), "Unexpected fallback Brent artifacts in toolchain")
    todo = ["Init"]
    records = {}
    while todo:
        name = todo.pop()
        if name in records:
            continue
        require(name == "Init" or name.startswith("Init."),
                "Implicit core closure escaped Init: " + name)
        relative = name.replace(".", "/") + ".lean"
        path = source_root / relative
        require(path.is_file() and not path.is_symlink(), "Missing regular Init source: " + relative)
        dependencies = core_imports(path.read_text(encoding="utf-8"))
        require(all(dep == "Init" or dep.startswith("Init.") for dep in dependencies),
                "Init source has a non-Init dependency: " + relative)
        records[name] = {
            "source": file_record(path, relative, source_root),
            "imports": dependencies,
            "artifacts": bundle(artifact_root, name),
        }
        todo.extend(dependencies)
    ordered = {name: records[name] for name in sorted(records)}
    return {"root": "Init", "module_count": len(ordered), "modules": ordered,
            "closure_sha256": digest_json(ordered)}


def validate_manifest(root, manifest):
    require(isinstance(manifest, dict), "Manifest must be a JSON object")
    require(manifest.get("family") == FAMILY_ID, "Unexpected fixed mathematical family")
    require(type(manifest.get("version")) is int and manifest["version"] == 1,
            "Unsupported manifest version")
    require(manifest.get("toolchain") == TOOLCHAIN, "Unexpected toolchain")
    require(manifest.get("compiler_sha256") == COMPILER_SHA256, "Unexpected compiler hash")
    inputs = manifest.get("inputs")
    units = manifest.get("units")
    require(isinstance(inputs, dict) and inputs, "Missing source input map")
    require(isinstance(units, list) and len(units) == 8,
            "The complete natural-border family has exactly 8 compilation units")
    for path, expected in inputs.items():
        relative_name(path)
        require(isinstance(expected, str) and SHA_RE.fullmatch(expected) is not None,
                "Invalid input SHA256 for " + path)
        source_path(root, path)
    require(MANIFEST_PATH not in inputs, "Record the manifest separately; it cannot hash itself")
    for path, pin in INPUT_PINS.items():
        require(inputs.get(path) == pin, "Mandatory unchanged input pin missing: " + path)
    for path in (RUNNER_PATH, WORKFLOW_PATH):
        require(path in inputs, "Missing verifier source pin: " + path)
    paths = [unit.get("path") if isinstance(unit, dict) else None for unit in units]
    require(all(isinstance(path, str) for path in paths), "Invalid unit path")
    require(len(set(paths)) == len(paths) and set(paths) == FAMILY,
            "Missing, duplicate, or unexpected natural-border compilation unit")
    seen = set()
    all_queries = []
    checked = []
    for unit in units:
        path = unit["path"]
        name = module_name(path)
        expected = unit.get("sha256")
        require(isinstance(expected, str) and SHA_RE.fullmatch(expected) is not None,
                "Invalid unit hash: " + path)
        require(inputs.get(path) == expected, "Unit/input hash disagreement: " + path)
        memory = unit.get("memory_mb")
        timeout = unit.get("timeout_s")
        require(type(memory) is int and 1 <= memory <= 2000, "Invalid memory cap: " + path)
        limit = 120 if path in AUDIT_COUNTS else 240
        require(type(timeout) is int and 1 <= timeout <= limit, "Invalid time cap: " + path)
        metadata = project_metadata(source_path(root, path).read_text(encoding="utf-8"))
        require(all(dependency in seen for dependency in metadata["imports"]),
                "Missing, external, or out-of-order project import in " + path)
        if path in AUDIT_COUNTS:
            queries = unit.get("audit_queries")
            require(isinstance(queries, list) and len(queries) == AUDIT_COUNTS[path],
                    "Wrong complete audit query count: " + path)
            require(all(isinstance(query, str) and NAME_RE.fullmatch(query) for query in queries),
                    "Invalid axiom query name: " + path)
            require(queries == list(AUDIT_QUERIES[path]),
                    "Unexpected fixed natural-border query inventory: " + path)
            require(queries == metadata["queries"], "Manifest/source query disagreement: " + path)
        else:
            require("audit_queries" not in unit and not metadata["queries"],
                    "Unexpected audit queries in a mathematical module: " + path)
            queries = []
        all_queries.extend(queries)
        checked.append(dict(unit, module=name, imports=metadata["imports"]))
        seen.add(name)
    require(len(all_queries) == 9 and len(set(all_queries)) == 9,
            "The complete family requires 9 distinct axiom queries")
    return checked


def input_guard(root, inputs, manifest_path, manifest_digest):
    require(digest_file(manifest_path) == manifest_digest, "Manifest drift")
    for path, expected in inputs.items():
        require(digest_file(source_path(root, path)) == expected, "Source drift: " + path)


def artifact_guard(build_root, accepted, permitted):
    for name, expected in accepted.items():
        require(bundle(build_root, name) == expected, "Imported artifact drift: " + name)
    for path in build_root.rglob("*"):
        require(not path.is_symlink(), "Symlink in isolated output tree")
        if path.is_file():
            relative = path.relative_to(build_root).as_posix()
            require(relative in permitted, "Unexpected isolated artifact: " + relative)


def stop_process_group(process):
    """A separate session puts time, Lean, and any descendants in one killable group."""
    try:
        os.killpg(process.pid, signal.SIGTERM)
    except ProcessLookupError:
        pass
    try:
        process.wait(timeout=5)
    except subprocess.TimeoutExpired:
        pass
    try:
        os.killpg(process.pid, signal.SIGKILL)
    except ProcessLookupError:
        pass
    process.wait(timeout=15)


def execute(command, cwd, env, directory, timeout_s):
    directory.mkdir(parents=True, exist_ok=False)
    log = directory / "output.log"
    resources = directory / "resources.txt"
    record = {"command": [str(part) for part in command], "cwd": str(cwd),
              "timeout_s": timeout_s, "timed_out": False, "accepted": False}
    started = time.monotonic()
    process = None
    try:
        with log.open("wb") as stream:
            process = subprocess.Popen(
                ["/usr/bin/time", "-v", "-o", str(resources)] + record["command"],
                cwd=cwd, env=env, stdout=stream, stderr=subprocess.STDOUT,
                start_new_session=True,
            )
            record["process_group"] = process.pid
            try:
                record["exit_code"] = process.wait(timeout=timeout_s)
            except subprocess.TimeoutExpired:
                record["timed_out"] = True
                stop_process_group(process)
                record["exit_code"] = process.returncode
    except BaseException as error:
        record["interrupted"] = type(error).__name__ + ": " + str(error)
        raise
    finally:
        if process is not None:
            # Also kill descendants if their leader returned without waiting for them.
            try:
                stop_process_group(process)
            except BaseException as error:
                record["cleanup_error"] = type(error).__name__ + ": " + str(error)
            record.setdefault("exit_code", process.returncode)
        record["completed_successfully"] = (record.get("exit_code") == 0 and not record["timed_out"]
                                             and "interrupted" not in record and "cleanup_error" not in record)
        record["elapsed_seconds"] = time.monotonic() - started
        record["output"] = file_record(log, "output.log", directory)
        record["resources"] = file_record(resources, "resources.txt", directory)
        write_json(directory / "process.json", record)
    require("cleanup_error" not in record, "Process-group cleanup failed")
    require(not record["timed_out"], "Command timeout: " + " ".join(record["command"]))
    require(record["exit_code"] == 0, "Nonzero command exit: " + " ".join(record["command"]))
    return record


def clean_environment(build_root=None, prefix=None):
    env = os.environ.copy()
    for name in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "PYTHONPATH", "PYTHONHOME"):
        env.pop(name, None)
    env["ELAN_TOOLCHAIN"] = TOOLCHAIN
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    if build_root is not None:
        env["LEAN_PATH"] = str(build_root)
    if prefix is not None:
        env["LEAN_SYSROOT"] = str(prefix)
    return env


def transitive_imports(name, graph):
    seen = set()
    todo = list(graph[name])
    while todo:
        dependency = todo.pop()
        if dependency not in seen:
            seen.add(dependency)
            todo.extend(graph[dependency])
    return sorted(seen)


def compiler_log_tail(log_path, byte_limit=8192, line_limit=40):
    """Read a bounded diagnostic tail without changing its original receipt."""
    try:
        with log_path.open("rb") as stream:
            stream.seek(0, os.SEEK_END)
            size = stream.tell()
            stream.seek(max(0, size - byte_limit))
            raw = stream.read(byte_limit)
    except OSError as error:
        return "<compiler output log unavailable: " + type(error).__name__ + ">"
    text = "\n".join(raw.decode("utf-8", errors="replace").splitlines()[-line_limit:])
    # A partial UTF-8 sequence may expand when decoded with replacement. Rebound
    # encoded output as well as the read, keeping the diagnostic strictly small.
    text = text.encode("utf-8")[-byte_limit:].decode("utf-8", errors="ignore").strip()
    return text or "<compiler output log is empty>"


def emit_compiler_failure_tail(log_path, stream=None):
    if stream is None:
        stream = sys.stderr
    print("----- compiler output tail (at most 8192 bytes / 40 lines) -----",
          file=stream, flush=True)
    print(compiler_log_tail(log_path), file=stream, flush=True)
    print("----- complete compiler log remains in the receipt artifact -----",
          file=stream, flush=True)


def self_test():
    require(len(FAMILY) == 8 and len(MATHEMATICS) == 3 and len(AUDIT_COUNTS) == 3
            and sum(AUDIT_COUNTS.values()) == 9, "Family inventory self-test")
    sample = "/- outer /- import Bad -/ -/\nimport Brent.A\nnamespace X\nend X\n"
    require(project_metadata(sample)["imports"] == ["Brent.A"], "Nested-comment self-test")
    require(core_imports("module\nprelude\npublic import Init.A\npublic import Init.B\nnamespace X\n") ==
            ["Init.A", "Init.B"], "Core header self-test")
    require(core_imports("module\nprelude\nimport all Init.A\npublic import Init.B\nnamespace X\n") ==
            ["Init.A", "Init.B"], "Core private-payload header self-test")
    require(project_metadata("def a : Array Nat := #[1, 2]\n")["imports"] == [],
            "Array-literal self-test")
    require(project_metadata("set_option Elab.async false\nnamespace X\nend X\n")["imports"] == [],
            "Synchronous-option self-test")
    for text in ("theorem t : True := by sorry\n", "axiom bad : False\n",
                 "import Mathlib\n#print axioms A\n#print axioms A\n",
                 'def s := "hidden"\n', "namespace X\nimport Brent.A\n"):
        rejected = False
        try:
            project_metadata(text)
        except VerificationFailure:
            rejected = True
        require(rejected, "Forbidden-source self-test did not reject a fixture")
    rejected = False
    try:
        json.loads('{"a":1,"a":2}', object_pairs_hook=unique_object)
    except VerificationFailure:
        rejected = True
    require(rejected, "Duplicate-JSON-key self-test")
    for path in (".", "../bad", "/bad", "a//b", "a/./b", "a\\b"):
        rejected = False
        try:
            relative_name(path)
        except VerificationFailure:
            rejected = True
        require(rejected, "Path self-test did not reject " + path)
    with tempfile.TemporaryDirectory(prefix="core-witness-timeout-") as temporary:
        directory = pathlib.Path(temporary)
        failure_directory = directory / "compiler-failure-fixture"
        payload = ("COMPILER_START_MARKER\n"
                   + ("stale diagnostic " + "\u03bb" * 100 + "\n") * 100
                   + "COMPILER_ERROR_TAIL\n")
        command = [sys.executable, "-c",
                   "import sys; sys.stdout.buffer.write(" + repr(payload.encode("utf-8"))
                   + "); sys.exit(7)"]
        rejected = False
        try:
            execute(command, directory, clean_environment(), failure_directory, 5)
        except VerificationFailure:
            rejected = True
        require(rejected, "Compiler-failure fixture did not fail closed")
        failure = json.loads((failure_directory / "process.json").read_text())
        require(failure["exit_code"] == 7 and not failure["timed_out"]
                and not failure["completed_successfully"], "Compiler-failure receipt self-test")
        failure_log = failure_directory / "output.log"
        original_log_digest = digest_file(failure_log)
        capture = io.StringIO()
        emit_compiler_failure_tail(failure_log, capture)
        diagnostic = capture.getvalue()
        require("COMPILER_ERROR_TAIL" in diagnostic and "COMPILER_START_MARKER" not in diagnostic,
                "Failure diagnostic must retain the tail and omit old output")
        require(0 < len(diagnostic.encode("utf-8")) <= 8704
                and len(diagnostic.splitlines()) <= 42, "Failure diagnostic exceeds its bound")
        require(digest_file(failure_log) == original_log_digest,
                "Failure diagnostic changed the captured compiler log")
        empty_log = directory / "empty-compiler.log"
        empty_log.write_text("")
        capture = io.StringIO()
        emit_compiler_failure_tail(empty_log, capture)
        require("compiler output log is empty" in capture.getvalue(),
                "Empty compiler log must have a nonempty diagnostic")
        capture = io.StringIO()
        emit_compiler_failure_tail(directory / "missing-compiler.log", capture)
        require("compiler output log unavailable" in capture.getvalue(),
                "Missing compiler log must have a nonempty diagnostic")
        child_path = directory / "child-pid.txt"
        child_code = "import time; time.sleep(60)"
        parent_code = (
            "import pathlib,subprocess,sys,time; "
            "p=subprocess.Popen([sys.executable,'-c'," + repr(child_code) + "]); "
            "pathlib.Path(sys.argv[1]).write_text(str(p.pid)); time.sleep(60)"
        )
        rejected = False
        try:
            execute([sys.executable, "-c", parent_code, str(child_path)], directory,
                    clean_environment(), directory / "timeout", 2)
        except VerificationFailure:
            rejected = True
        require(rejected, "Timeout self-test did not fail closed")
        result = json.loads((directory / "timeout/process.json").read_text())
        require(result["timed_out"] and not result["accepted"], "Timeout receipt self-test")
        require(child_path.is_file(), "Timeout self-test child did not start")
        status_path = pathlib.Path("/proc") / child_path.read_text().strip() / "status"
        deadline = time.monotonic() + 5
        while True:
            try:
                status = status_path.read_text()
            except FileNotFoundError:
                break
            if re.search(r"^State:\s+Z\b", status, re.M) is not None:
                break
            require(time.monotonic() < deadline, "Timeout left a live descendant process")
            time.sleep(0.05)
    print("Natural witness border verifier self-tests passed.", flush=True)


def verify(args):
    root = pathlib.Path(__file__).resolve().parents[2]
    require(relative_name(args.manifest).as_posix() == MANIFEST_PATH, "Unexpected manifest path")
    output_relative = relative_name(args.output)
    require(output_relative.parts[0] not in ("lean", ".github", ".git"),
            "Output may not overlap repository sources")
    output = root.joinpath(*output_relative.parts)
    require(not output.exists(), "Output root must be fresh: " + str(output))
    output.mkdir(parents=True)
    receipts = output / "receipts"
    build_root = output / "build"
    receipts.mkdir()
    build_root.mkdir()
    result = {
        "status": "unaccepted", "accepted": False, "units": [], "family": FAMILY_ID,
        "runner_sha256": digest_file(pathlib.Path(__file__)),
        "output_root": str(output), "manifest": args.manifest,
        "limitations": ["Natural border sums and residues do not establish a field or physical determinant theorem."],
    }
    compiler = None
    prefix = None
    initial_core = None
    manifest_path = None
    manifest_digest = None
    manifest = None
    accepted_bundles = {}
    provisional = []
    try:
        manifest_path = source_path(root, args.manifest)
        manifest_digest = digest_file(manifest_path)
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"), object_pairs_hook=unique_object)
        units = validate_manifest(root, manifest)
        input_guard(root, manifest["inputs"], manifest_path, manifest_digest)
        require(source_path(root, "lean/lean-toolchain").read_text().strip() == TOOLCHAIN,
                "Toolchain source disagrees with manifest")
        for relative in list(manifest["inputs"]) + [args.manifest]:
            destination = output / "sources" / relative
            destination.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source_path(root, relative), destination)
        result["manifest_sha256"] = manifest_digest
        result["input_sources"] = manifest["inputs"]
        result["environment"] = {
            "platform": platform.platform(), "cpu_count": os.cpu_count(),
            "physical_memory_bytes": os.sysconf("SC_PAGE_SIZE") * os.sysconf("SC_PHYS_PAGES"),
            "disk": shutil.disk_usage(root)._asdict(),
        }
        git_record = execute(["git", "rev-parse", "HEAD", "HEAD^{tree}"], root,
                             clean_environment(), receipts / "git-identity", 30)
        identity = (receipts / "git-identity/output.log").read_text().splitlines()
        require(len(identity) == 2 and all(re.fullmatch(r"[0-9a-f]{40}", value) for value in identity),
                "Invalid Git identity")
        require(os.environ.get("GITHUB_SHA", identity[0]) == identity[0], "Checkout is not exact event SHA")
        result["commit"], result["tree"] = identity
        result["git_command"] = git_record
        tests = execute(
            [sys.executable, "-m", "unittest", "discover", "-s", "ci", "-p", "test_check_axioms.py"],
            root / "lean", clean_environment(), receipts / "checker-tests", 120)
        result["checker_tests"] = tests
        print("Mandatory axiom-checker regression tests passed; proof verification is pending.", flush=True)
        input_guard(root, manifest["inputs"], manifest_path, manifest_digest)
        execute(["elan", "which", "lean"], root / "lean", clean_environment(),
                receipts / "compiler-location", 30)
        location = (receipts / "compiler-location/output.log").read_text().strip()
        compiler = pathlib.Path(location).resolve()
        require(compiler.is_file() and digest_file(compiler) == COMPILER_SHA256,
                "Installed compiler bytes do not match the recorded pinned compiler")
        prefix = compiler.parent.parent
        result["compiler"] = {"path": str(compiler), "sha256": COMPILER_SHA256}
        env = clean_environment(build_root, prefix)
        execute([str(compiler), "--version"], root / "lean", env, receipts / "compiler-version", 30)
        version = (receipts / "compiler-version/output.log").read_text()
        require(re.search(r"version 4\.29\.1(?:[ ,]|$)", version) is not None, "Wrong Lean version")
        initial_core = init_snapshot(prefix)
        write_json(receipts / "init-inputs-before.json", initial_core)
        result["initial_init_closure_sha256"] = initial_core["closure_sha256"]
        print(f"Pinned Init closure recorded: {initial_core['module_count']} modules; "
              "starting 8 sequential units.", flush=True)
        graph = {unit["module"]: unit["imports"] for unit in units}
        permitted = {
            unit["module"].replace(".", "/") + suffix
            for unit in units for suffix in PARTS
        }
        for index, unit in enumerate(units, 1):
            name = unit["module"]
            tag = f"{index:02d}-" + name
            receipt_path = receipts / (tag + ".json")
            unit_result = {
                "path": unit["path"], "module": name, "source_sha256": unit["sha256"],
                "accepted": False, "status": "unaccepted", "memory_mb": unit["memory_mb"],
                "timeout_s": unit["timeout_s"], "audit_queries": unit.get("audit_queries", []),
            }
            result["units"].append(unit_result)
            print(f"[{index:02d}/8] START {name} "
                  f"(memory {unit['memory_mb']} MB, timeout {unit['timeout_s']} s); "
                  "unaccepted until final cohort guards.", flush=True)
            try:
                input_guard(root, manifest["inputs"], manifest_path, manifest_digest)
                artifact_guard(build_root, accepted_bundles, permitted)
                before_output = bundle(build_root, name, require_olean=False)
                require(not any(part["present"] for part in before_output.values()),
                        "Unit has a preexisting output bundle: " + name)
                dependencies = transitive_imports(name, graph)
                before = {dep: bundle(build_root, dep) for dep in dependencies}
                unit_result["imports_before"] = before
                unit_result["output_before"] = before_output
                target = build_root / (name.replace(".", "/") + ".olean")
                target.parent.mkdir(parents=True, exist_ok=True)
                command = [
                    str(compiler), "-j1", "-s65536", "-DElab.async=false",
                    "-M" + str(unit["memory_mb"]), "-o", str(target), unit["path"][5:],
                ]
                unit_result["compile_receipt_directory"] = tag + "-compile"
                unit_result["compile"] = execute(
                    command, root / "lean", env, receipts / (tag + "-compile"), unit["timeout_s"])
                input_guard(root, manifest["inputs"], manifest_path, manifest_digest)
                artifact_guard(build_root, accepted_bundles, permitted)
                after = {dep: bundle(build_root, dep) for dep in dependencies}
                unit_result["imports_after"] = after
                require(before == after, "Unit changed an imported project bundle: " + name)
                output_bundle = bundle(build_root, name)
                unit_result["output_after"] = output_bundle
                print(f"[{index:02d}/8] Lean exit 0 and current source/project guards passed "
                      f"({unit_result['compile']['elapsed_seconds']:.3f} s); "
                      "final cohort guards pending.", flush=True)
                if unit.get("audit_queries") is not None:
                    log = receipts / (tag + "-compile/output.log")
                    unit_result["audit_check"] = execute(
                        [sys.executable, "ci/check_axioms.py", unit["path"][5:], str(log)],
                        root / "lean", env, receipts / (tag + "-axiom-check"), 30)
                    input_guard(root, manifest["inputs"], manifest_path, manifest_digest)
                    require(bundle(build_root, name) == output_bundle,
                            "Audit checker changed the output bundle")
                    artifact_guard(build_root, accepted_bundles, permitted)
                    print(f"[{index:02d}/8] Mandatory axiom checker passed "
                          f"{len(unit['audit_queries'])} queries; final cohort guards pending.", flush=True)
                accepted_bundles[name] = output_bundle
                unit_result["status"] = "passed_pending_final_guard"
                provisional.append((receipt_path, unit_result))
            except BaseException as error:
                unit_result["error"] = type(error).__name__ + ": " + str(error)
                try:
                    emit_compiler_failure_tail(receipts / (tag + "-compile/output.log"))
                except BaseException:
                    # A diagnostic failure must never replace the original unit failure.
                    pass
                raise
            finally:
                unit_result.setdefault("output_after", bundle(build_root, name, require_olean=False))
                write_json(receipt_path, unit_result)
                write_json(receipts / "result.json", result)
        require(len(provisional) == 8, "Incomplete compilation family")
        print("All 8 units and 9 queries passed provisionally; checking final source, "
              "project-artifact, compiler and Init guards.", flush=True)
        input_guard(root, manifest["inputs"], manifest_path, manifest_digest)
        artifact_guard(build_root, accepted_bundles, permitted)
        require(digest_file(compiler) == COMPILER_SHA256, "Compiler drift")
        final_core = init_snapshot(prefix)
        write_json(receipts / "init-inputs-after.json", final_core)
        require(final_core == initial_core, "Implicit Init source/artifact drift")
        input_guard(root, manifest["inputs"], manifest_path, manifest_digest)
        artifact_guard(build_root, accepted_bundles, permitted)
        result["final_init_closure_sha256"] = final_core["closure_sha256"]
        result["project_bundles"] = accepted_bundles
        result["query_count"] = 9
        result["accepted"] = True
        result["status"] = "accepted"
        for receipt_path, unit_result in provisional:
            unit_result["accepted"] = True
            unit_result["status"] = "accepted"
            write_json(receipt_path, unit_result)
    except BaseException as error:
        result["status"] = "unaccepted"
        result["accepted"] = False
        result["error"] = type(error).__name__ + ": " + str(error)
        (receipts / "failure.txt").write_text(traceback.format_exc())
        # Retain every partial output but never present a failed cohort as accepted.
        for receipt_path, unit_result in provisional:
            unit_result["accepted"] = False
            unit_result["status"] = "unaccepted_partial_cohort"
            write_json(receipt_path, unit_result)
        if initial_core is not None and prefix is not None:
            try:
                final_core = init_snapshot(prefix)
                write_json(receipts / "init-inputs-after-failure.json", final_core)
                result["final_init_closure_sha256"] = final_core["closure_sha256"]
                result["init_unchanged_after_failure"] = final_core == initial_core
            except BaseException as guard_error:
                result["final_core_guard_error"] = type(guard_error).__name__ + ": " + str(guard_error)
        print("UNACCEPTED natural witness border cohort: " + result["error"], file=sys.stderr, flush=True)
    finally:
        try:
            result["retained_outputs"] = {
                path.relative_to(build_root).as_posix(): file_record(
                    path, path.relative_to(build_root).as_posix(), build_root)
                for path in sorted(build_root.rglob("*")) if path.is_file()
            }
            write_json(receipts / "result.json", result)
            inventory = {
                path.relative_to(output).as_posix(): {
                    "bytes": path.stat().st_size, "sha256": digest_file(path)
                }
                for path in sorted(output.rglob("*")) if path.is_file()
                and path.name != "artifact-inventory.json"
            }
            write_json(output / "artifact-inventory.json", {
                "accepted": result["accepted"], "commit": result.get("commit"),
                "manifest_sha256": manifest_digest, "files": inventory,
            })
            if result["accepted"]:
                # This final atomic seal is deliberately outside its own inventory.
                # Acceptance requires the seal AND an overall zero runner exit.
                write_json(receipts / "acceptance.json", {
                    "accepted": True, "commit": result["commit"], "tree": result["tree"],
                    "family": FAMILY_ID,
                    "manifest_sha256": manifest_digest, "unit_count": 8, "query_count": 9,
                    "init_closure_sha256": result["final_init_closure_sha256"],
                    "artifact_inventory_sha256": digest_file(output / "artifact-inventory.json"),
                })
        except BaseException as error:
            result["accepted"] = False
            result["status"] = "unaccepted"
            result["retention_error"] = type(error).__name__ + ": " + str(error)
            (receipts / "acceptance.json").unlink(missing_ok=True)
            for receipt_path, unit_result in provisional:
                unit_result["accepted"] = False
                unit_result["status"] = "unaccepted_partial_cohort"
                write_json(receipt_path, unit_result)
            write_json(receipts / "result.json", result)
            print("UNACCEPTED artifact retention: " + result["retention_error"], file=sys.stderr, flush=True)
    if result["accepted"]:
        print("Accepted exact natural witness border family: 8 units, 9 mandatory axiom queries.", flush=True)
    return 0 if result["accepted"] else 1


def interrupt(signum, _frame):
    raise InterruptedError("Runner received signal " + str(signum))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--manifest", default=MANIFEST_PATH)
    parser.add_argument("--output", default="natural-border-verification")
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    signal.signal(signal.SIGTERM, interrupt)
    signal.signal(signal.SIGINT, interrupt)
    if args.self_test:
        self_test()
        return 0
    return verify(args)


if __name__ == "__main__":
    sys.exit(main())
