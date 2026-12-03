#!/usr/bin/env python3
"""Verify the fixed partitioned physical witness with isolated pinned dependencies.

This runner is a candidate until its exact Git revision has passed CI.  Its
manifest records data and sources, not trusted mathematical conclusions.
"""
import argparse
import hashlib
import io
import json
import math
import os
import pathlib
import platform
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import tarfile
import time
import traceback

TOOLCHAIN = "leanprover/lean4:v4.29.1"
COMPILER_SHA256 = "3e0d0d3d801675359f2d4cf9815bfdb417b20b92fdd9d48b3b14c95bbae28bbf"
INPUT_PINS = {
    "lean/lean-toolchain": "7dc000621e0046d1aada809e2b7177e64454645cf4c741e9daaf79c99ec2e7a2",
    "lean/ci/check_axioms.py": "6cf9f56f8432a03721e6836341df2f8b91bd7333c499742a1149745b34de41b6",
    "lean/ci/test_check_axioms.py": "76c4660db47f95737b4d4bc5bd1e8aeea32152b28ecada28d0bbc79b51585c29",
    "lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitness.lean": "7094444218f1f6d6a879a51e4822dc77be36a91fc3538f000dbfd4e567583394",
    "lean/Brent/Paper2/Residual/ActualAnchorNaturalMinorProduct.lean": "298980e1c0d6212d8ba2767b2bc095f0749b09036211188e0fd209a7f4fd0b89",
    "lean/Brent/Paper2/Residual/ActualAnchorPackedMinorData.lean": "dbf45ec19c78cd5cbbdb6cd465bc94993eb06d8a0b0cefa9cf466d6325cdbb2c",
    "lean/ci/physical_witness.py": "e3619dc4ce9cdd9b2599b42c6a4772352c7af389c612a4d9da63878a7f7c9a09",
    "lean/Brent/Paper2/Residual/ActualAnchorInputData.lean": "ce0303c5f80b55fc0542edf9f46f1009eb66da08c6860ed169659f119d5a4dcc",
    "lean/Brent/Paper2/Residual/ActualAnchorPhysical.lean": "77fe3b58a8a55949f23e1c7c8adf812ded3d3e8d8f0ea4a240de081991ee5b76",
    "lean/Brent/Paper2/Residual/ActualAnchorPhysicalData.lean": "42f4265256c29d03c15a18f60b99c59e3ce1e721723f7983e045fd6a27ecb564",
}
GENERATOR_INPUTS = (
    "lean/ci/physical_witness.py",
    "lean/Brent/Paper2/Residual/ActualAnchorInputData.lean",
    "lean/Brent/Paper2/Residual/ActualAnchorPhysical.lean",
    "lean/Brent/Paper2/Residual/ActualAnchorPhysicalData.lean",
)
GENERATOR_PATH = "lean/ci/physical_witness.py"
GENERATOR_TIMEOUT_S = 240
FAMILY_ID = "partitioned-physical-witness-field"
RUNNER_PATH = "lean/ci/verify_partitioned_physical_witness.py"
WORKFLOW_PATH = ".github/workflows/partitioned-physical-witness-verification.yml"
MANIFEST_PATH = "lean/ci/partitioned_physical_witness_manifest.json"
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
WITNESS_FACADE = PREFIX + "ActualAnchorPhysicalWitness.lean"
PARTITION_LEAVES = (
    "lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessColumns/Columns000To007.lean",
    "lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessColumns/Columns008To015.lean",
    "lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessColumns/Columns016To023.lean",
    "lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessColumns/Columns024To031.lean",
    "lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessColumns/Columns032To039.lean",
    "lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessColumns/Columns040To047.lean",
    "lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessColumns/Columns048To055.lean",
    "lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessColumns/Columns056To063.lean",
    "lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessColumns/Columns064To071.lean",
    "lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessColumns/Columns072To079.lean",
    "lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessColumns/Columns080To087.lean",
    "lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessColumns/Columns088To095.lean",
    "lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessColumns/Columns096To103.lean",
    "lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessColumns/Columns104To111.lean",
    "lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessColumns/Columns112To119.lean",
    "lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessColumns/Columns120To127.lean",
    "lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessColumns/Columns128To135.lean",
    "lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessColumns/Columns136To143.lean",
    "lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessColumns/Columns144To151.lean",
    "lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessColumns/Columns152To159.lean",
    "lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessColumns/Columns160To167.lean",
    "lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessColumns/Columns168To172.lean",
    "lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessInverseRows/Rows000To007.lean",
    "lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessInverseRows/Rows008To015.lean",
    "lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessInverseRows/Rows016To023.lean",
    "lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessInverseRows/Rows024To031.lean",
    "lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessInverseRows/Rows032To039.lean",
    "lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessInverseRows/Rows040To047.lean",
    "lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessInverseRows/Rows048To055.lean",
    "lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessInverseRows/Rows056To063.lean",
    "lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessInverseRows/Rows064To071.lean",
    "lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessInverseRows/Rows072To079.lean",
    "lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessInverseRows/Rows080To087.lean",
    "lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessInverseRows/Rows088To095.lean",
    "lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessInverseRows/Rows096To103.lean",
    "lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessInverseRows/Rows104To111.lean",
    "lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessInverseRows/Rows112To119.lean",
    "lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessInverseRows/Rows120To127.lean",
    "lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessInverseRows/Rows128To135.lean",
    "lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessInverseRows/Rows136To143.lean",
    "lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessInverseRows/Rows144To151.lean",
    "lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessInverseRows/Rows152To159.lean",
    "lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessInverseRows/Rows160To167.lean",
    "lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitnessInverseRows/Rows168To171.lean",
)
PROVIDERS = PARTITION_LEAVES + (
    PREFIX + "ActualAnchorPhysicalWitness.lean",
    PREFIX + "ActualAnchorNaturalMinorProduct.lean",
    PREFIX + "ActualAnchorPackedMinorData.lean",
)
MATHEMATICS = (
    "lean/Brent/Arithmetic/RangeSumSupport.lean",
    PREFIX + "ActualAnchorNaturalWitnessBorder.lean",
    PREFIX + "ActualAnchorNaturalWitnessBorderSum.lean",
    PREFIX + "ActualAnchorNaturalWitnessBorderCast.lean",
    PREFIX + "ActualAnchorNaturalWitnessSchur.lean",
)
AUDIT_QUERIES = json.loads(r'''{
  "lean/RangeSumSupportAudit.lean": [
    "Brent.Arithmetic.RangeSumSupport.sum_range_eq_zero",
    "Brent.Arithmetic.RangeSumSupport.sum_range_eq_tail"
  ],
  "lean/ActualAnchorNaturalWitnessBorderAudit.lean": [
    "Brent.Paper2.Residual.ActualAnchor.PhysicalWitness.NaturalBorder.column_support",
    "Brent.Paper2.Residual.ActualAnchor.PhysicalWitness.NaturalBorder.solution_residue",
    "Brent.Paper2.Residual.ActualAnchor.PhysicalWitness.NaturalBorder.row_support",
    "Brent.Paper2.Residual.ActualAnchor.PhysicalWitness.NaturalBorder.row_product_residue",
    "Brent.Paper2.Residual.ActualAnchor.PhysicalWitness.NaturalBorder.corner_zero"
  ],
  "lean/ActualAnchorNaturalWitnessBorderSumAudit.lean": [
    "Brent.Paper2.Residual.ActualAnchor.PhysicalWitness.NaturalBorder.column_product_eq_sparse",
    "Brent.Paper2.Residual.ActualAnchor.PhysicalWitness.NaturalBorder.column_product_residue"
  ],
  "lean/ActualAnchorNaturalWitnessBorderCastAudit.lean": [
    "Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.natural_border_column_sum",
    "Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.border_column_product_eq_cast",
    "Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.border_column_solution",
    "Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.packed_border_solution"
  ],
  "lean/ActualAnchorNaturalWitnessSchurAudit.lean": [
    "Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.natural_border_row_sum",
    "Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.border_row_pairing_eq_cast",
    "Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.border_row_pairing_residue",
    "Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.border_corner_zero",
    "Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.border_schur_value",
    "Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.packed_border_schur_value",
    "Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.packed_border_schur_ne_zero"
  ]
}''')
AUDIT_COUNTS = {path: len(queries) for path, queries in AUDIT_QUERIES.items()}
FAMILY = set(PROVIDERS + MATHEMATICS) | set(AUDIT_COUNTS)
CORE_FAMILY = set(json.loads(r'''[
  "lean/Brent/Paper2/Residual/ActualAnchorPhysicalWitness.lean",
  "lean/Brent/Paper2/Residual/ActualAnchorNaturalMinorProduct.lean",
  "lean/Brent/Arithmetic/RangeSumSupport.lean",
  "lean/RangeSumSupportAudit.lean",
  "lean/Brent/Paper2/Residual/ActualAnchorNaturalWitnessBorder.lean",
  "lean/ActualAnchorNaturalWitnessBorderAudit.lean",
  "lean/Brent/Paper2/Residual/ActualAnchorNaturalWitnessBorderSum.lean",
  "lean/ActualAnchorNaturalWitnessBorderSumAudit.lean"
]''')) | set(PARTITION_LEAVES)
EXTERNAL_PIN = json.loads(r'''{
  "mathlib_revision": "5e932f97dd25535344f80f9dd8da3aab83df0fe6",
  "mathlib_manifest_sha256": "60cd1d888fafd19c2c540a15172501079680fbe89da977818b549e5473e9fed4",
  "packages": [
    {
      "name": "mathlib",
      "url": "https://github.com/leanprover-community/mathlib4",
      "rev": "5e932f97dd25535344f80f9dd8da3aab83df0fe6",
      "directory": "mathlib",
      "module_roots": [
        "Mathlib",
        "Cache"
      ],
      "configFile": "lakefile.lean",
      "config_sha256": "7acb933343be79d747829395b618b24eb99fc80dd8f2d0677c042841e2231119"
    },
    {
      "name": "plausible",
      "url": "https://github.com/leanprover-community/plausible",
      "rev": "83e90935a17ca19ebe4b7893c7f7066e266f50d3",
      "directory": "mathlib/.lake/packages/plausible",
      "module_roots": [
        "Plausible"
      ],
      "configFile": "lakefile.toml",
      "config_sha256": "7d7ea4683f70f5a5473a887e5a06df1cd3dbc25e4d351e35c2583edd9d5e2e57"
    },
    {
      "name": "LeanSearchClient",
      "url": "https://github.com/leanprover-community/LeanSearchClient",
      "rev": "c5d5b8fe6e5158def25cd28eb94e4141ad97c843",
      "directory": "mathlib/.lake/packages/LeanSearchClient",
      "module_roots": [
        "LeanSearchClient"
      ],
      "configFile": "lakefile.toml",
      "config_sha256": "cb5d6c80c4ffd4b3be99294a911ebf2f6a2fee4eb9f840d96f0f813bd484c05d"
    },
    {
      "name": "importGraph",
      "url": "https://github.com/leanprover-community/import-graph",
      "rev": "48d5698bc464786347c1b0d859b18f938420f060",
      "directory": "mathlib/.lake/packages/importGraph",
      "module_roots": [
        "ImportGraph"
      ],
      "configFile": "lakefile.toml",
      "config_sha256": "a8f20d6026dad5882d8beb4ca739edabde9d43c9529224c90f712a6f2d5e89a2"
    },
    {
      "name": "proofwidgets",
      "url": "https://github.com/leanprover-community/ProofWidgets4",
      "rev": "4dd0959c44d1af0462bd604d0f87c5781307d709",
      "directory": "mathlib/.lake/packages/proofwidgets",
      "module_roots": [
        "ProofWidgets"
      ],
      "configFile": "lakefile.lean",
      "config_sha256": "001fa1dd08298e91883e99c5bd4742d4c7450aaf7c890eb0d21a3f2070bcb4ec"
    },
    {
      "name": "aesop",
      "url": "https://github.com/leanprover-community/aesop",
      "rev": "7152850e7b216a0d409701617721b6e469d34bf6",
      "directory": "mathlib/.lake/packages/aesop",
      "module_roots": [
        "Aesop"
      ],
      "configFile": "lakefile.toml",
      "config_sha256": "34ec67c692c14a663520fff8b3dfbcf116b0307bb20d039bca6373765c3f45c4"
    },
    {
      "name": "Qq",
      "url": "https://github.com/leanprover-community/quote4",
      "rev": "707efb56d0696634e9e965523a1bbe9ac6ce141d",
      "directory": "mathlib/.lake/packages/Qq",
      "module_roots": [
        "Qq"
      ],
      "configFile": "lakefile.toml",
      "config_sha256": "42826e4e06221f41fcd863e19d937a0a68be7d54df90abd7800a3c09f4557a15"
    },
    {
      "name": "batteries",
      "url": "https://github.com/leanprover-community/batteries",
      "rev": "756e3321fd3b02a85ffda19fef789916223e578c",
      "directory": "mathlib/.lake/packages/batteries",
      "module_roots": [
        "Batteries"
      ],
      "configFile": "lakefile.toml",
      "config_sha256": "fb3b985a0fd025a75f96372f983e9614af482bf27ac8e869fcc84b64a28a488f"
    },
    {
      "name": "Cli",
      "url": "https://github.com/leanprover/lean4-cli",
      "rev": "7802da01beb530bf051ab657443f9cd9bc3e1a29",
      "directory": "mathlib/.lake/packages/Cli",
      "module_roots": [
        "Cli"
      ],
      "configFile": "lakefile.toml",
      "config_sha256": "188aaec6ddb57f411c11b95c3ece85ff26ab9ae8085371fee47e1dc855c4e186"
    }
  ],
  "entry_imports": [
    "Mathlib.Data.ZMod.Basic",
    "Mathlib.Data.Matrix.Mul",
    "Mathlib.Algebra.BigOperators.Fin"
  ],
  "cache": {
    "source_sha256": {
      "Cache/Main.lean": "ce319d52efdf43bb7d71c42d22cbbd96f211dee6946eab10e20bb00466e7c26e",
      "Cache/IO.lean": "dc2d1b8e0d2555c5cd31ec8c7165d059107c59be35cd604ba13dbb959a5282c1",
      "Cache/Hashing.lean": "ff055315fdd39801121892aea6eb1b52e44c47aebbaadbc3a668e9ea4da8006e",
      "Cache/Requests.lean": "691e37f7da33000af35c0ecc1389197a4d3100179c0791747f55a9c27f73941e",
      "Cache/Lean.lean": "c89aa848e695a7cad04ae66f517f5c1ccc6f1035062efa376115ce1b8eb46e8d",
      "Cache/Init.lean": "9514d72513c02aca9667e89bd8fe6310bb9efd19cd11dc685db47a543cd06314"
    },
    "repository": "leanprover-community/mathlib4",
    "download_url": "https://lakecache.blob.core.windows.net/mathlib4",
    "leantar": {
      "version": "0.1.17",
      "asset_id": 343278048,
      "url": "https://github.com/digama0/leangz/releases/download/v0.1.17/leantar-v0.1.17-x86_64-unknown-linux-musl.tar.gz",
      "sha256": "46564c5a15b0a5919dee06b246ac1297399968c828269f675212104d7d1ac445"
    }
  },
  "trust_boundary": "Every project unit is freshly kernel-compiled and every explicit audit is rerun. Mathlib and package artifacts come from the pinned official dependency cache, as in production CI; they are not freshly compiled Mathlib proofs or independently attested cache production. Exact package source identities, import ownership and SHA256 source/artifact snapshots are verified and retained.",
  "setup_timeout_s": 1200
}''')
SETUP_DEADLINE = None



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
    validate_dependency_pins(manifest.get("external"))
    inputs, units = manifest.get("inputs"), manifest.get("units")
    require(isinstance(inputs, dict) and inputs, "Missing source input map")
    require(isinstance(units, list) and len(units) == 57,
            "The complete partitioned field family has exactly 57 compilation units")
    for path, expected in inputs.items():
        relative_name(path)
        require(isinstance(expected, str) and SHA_RE.fullmatch(expected) is not None,
                "Invalid input SHA256 for " + path)
        source_path(root, path)
    require(set(inputs) == FAMILY | set(INPUT_PINS) | {RUNNER_PATH, WORKFLOW_PATH},
            "Missing or undeclared fixed-family input")
    for path, pin in INPUT_PINS.items():
        require(inputs.get(path) == pin, "Mandatory unchanged input pin missing: " + path)
    paths = [unit.get("path") if isinstance(unit, dict) else None for unit in units]
    require(all(isinstance(path, str) for path in paths), "Invalid unit path")
    require(len(set(paths)) == len(paths) and set(paths) == FAMILY,
            "Missing, duplicate, or unexpected natural-field compilation unit")
    require(paths[:44] == list(PARTITION_LEAVES), "Partition leaf order differs from the fixed profile")
    seen, external_seen = set(), set()
    all_queries, checked = [], []
    for unit in units:
        path = unit["path"]
        name = module_name(path)
        expected = unit.get("sha256")
        require(isinstance(expected, str) and SHA_RE.fullmatch(expected) is not None,
                "Invalid unit hash: " + path)
        require(inputs.get(path) == expected, "Unit/input hash disagreement: " + path)
        memory, timeout = unit.get("memory_mb"), unit.get("timeout_s")
        memory_limit = 2000 if path in CORE_FAMILY else 4000
        require(type(memory) is int and 1 <= memory <= memory_limit, "Invalid memory cap: " + path)
        time_limit = 120 if path in AUDIT_COUNTS else 240
        require(type(timeout) is int and 1 <= timeout <= time_limit, "Invalid time cap: " + path)
        metadata = project_metadata(source_path(root, path).read_text(encoding="utf-8"))
        for dependency in metadata["imports"]:
            if dependency in EXTERNAL_PIN["entry_imports"]:
                external_seen.add(dependency)
            else:
                require(dependency in seen, "Missing or out-of-order project import in " + path)
        if path in AUDIT_COUNTS:
            queries = unit.get("audit_queries")
            require(isinstance(queries, list) and len(queries) == AUDIT_COUNTS[path],
                    "Wrong complete audit query count: " + path)
            require(queries == list(AUDIT_QUERIES[path])
                    and queries == metadata["queries"], "Unexpected fixed audit query inventory: " + path)
        else:
            require("audit_queries" not in unit and not metadata["queries"],
                    "Unexpected audit queries in a mathematical module: " + path)
            queries = []
        all_queries.extend(queries)
        checked.append(dict(unit, module=name, imports=metadata["imports"]))
        seen.add(name)
    require(external_seen == set(EXTERNAL_PIN["entry_imports"]),
            "External root import inventory differs from the fixed field closure")
    require(len(all_queries) == 20 and len(set(all_queries)) == 20,
            "The complete family requires 20 distinct axiom queries")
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



def checked_command(command, cwd, env, directory, timeout_s):
    """Retain the full original failure and print its bounded captured diagnostic."""
    if SETUP_DEADLINE is not None:
        timeout_s = min(timeout_s, SETUP_DEADLINE - time.monotonic())
        require(timeout_s > 0, "Dependency setup exceeded its overall 1200-second deadline")
    try:
        return execute(command, cwd, env, directory, timeout_s)
    except BaseException:
        try:
            emit_compiler_failure_tail(directory / "output.log")
        except BaseException:
            pass
        raise


def dependency_environment(prefix, lean_paths=(), source_roots=()):
    env = clean_environment(prefix=prefix)
    for key in list(env):
        if key.startswith(("MATHLIB_", "GIT_")) or key in (
                "LAKE", "LAKE_HOME", "LAKE_PACKAGES_DIR", "LAKE_CACHE_DIR",
                "LD_PRELOAD", "LD_LIBRARY_PATH", "DYLD_LIBRARY_PATH"):
            env.pop(key, None)
    env.update({
        "PATH": str(prefix / "bin") + os.pathsep + "/usr/bin:/bin",
        "LEAN_PATH": os.pathsep.join(str(path) for path in lean_paths),
        "LEAN_SRC_PATH": os.pathsep.join(str(path) for path in source_roots),
        "LEAN_NUM_THREADS": "1", "RAYON_NUM_THREADS": "1",
        "GIT_CONFIG_NOSYSTEM": "1", "GIT_CONFIG_GLOBAL": "/dev/null",
        "GIT_NO_REPLACE_OBJECTS": "1", "GIT_TERMINAL_PROMPT": "0",
        "MATHLIB_NO_CACHE_ON_UPDATE": "1",
    })
    return env


def validate_dependency_pins(external):
    require(external == EXTERNAL_PIN,
            "External dependency identity, entry imports, cache tool or trust boundary changed")
    require(len(external["packages"]) == 9, "Expected Mathlib and its eight locked dependencies")
    prefixes = [name for package in external["packages"] for name in package["module_roots"]]
    require(len(prefixes) == len(set(prefixes)), "Duplicate external module owner")
    require(not set(prefixes).intersection({"Brent", "Init", "Lean", "Std", "Lake"}),
            "External package shadows project or toolchain modules")


def git_blob_sha1(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode("ascii") + b"\0" + data).hexdigest()


def parse_git_tree(data):
    result = {}
    require(data.endswith(b"\0") and data, "Missing complete Git tree inventory")
    for entry in data[:-1].split(b"\0"):
        header, name = entry.split(b"\t", 1)
        mode, kind, blob = header.decode("ascii").split(" ")
        name = name.decode("utf-8")
        relative_name(name)
        require(name not in result, "Duplicate Git tree path: " + name)
        require(re.fullmatch(r"[0-9a-f]{40}", blob) is not None, "Invalid Git object identity")
        result[name] = {"mode": mode, "type": kind, "blob": blob}
    return result


def tracked_source(owner, relative):
    path = source_path(owner["source_root"], relative)
    entry = owner["tree"].get(relative)
    require(entry is not None and entry["type"] == "blob"
            and entry["mode"] in ("100644", "100755"),
            "Source is absent, untracked, or a nonregular Git object: " + relative)
    data = path.read_bytes()
    require(git_blob_sha1(data) == entry["blob"], "Source differs from its pinned Git blob: " + relative)
    return path, {"path": relative, "present": True, "bytes": len(data),
                  "sha256": hashlib.sha256(data).hexdigest(), "git_blob": entry["blob"]}


def clone_dependencies(work, prefix, receipts):
    require(not work.exists(), "Dependency working directory must be fresh")
    work.mkdir()
    env = dependency_environment(prefix)
    owners = {}
    for index, package in enumerate(EXTERNAL_PIN["packages"], 1):
        name = package["name"]
        directory = work.joinpath(*relative_name(package["directory"]).parts)
        require(not directory.exists(), "Preexisting dependency checkout: " + name)
        directory.parent.mkdir(parents=True, exist_ok=True)
        tag = receipts / (f"dependency-{index:02d}-" + name)
        print(f"[dependency {index}/9] Fetching exact {name} {package['rev']}.", flush=True)
        checked_command(["git", "-c", "core.hooksPath=/dev/null", "init", str(directory)],
                        work, env, tag / "init", 30)
        checked_command(["git", "-c", "core.hooksPath=/dev/null", "remote", "add",
                         "origin", package["url"]], directory, env, tag / "remote", 30)
        checked_command(["git", "-c", "core.hooksPath=/dev/null", "-c", "protocol.file.allow=never",
                         "fetch", "--no-tags", "--depth=1", "origin", package["rev"]],
                        directory, env, tag / "fetch", 180)
        checked_command(["git", "-c", "core.hooksPath=/dev/null", "-c", "core.autocrlf=false",
                         "checkout", "--detach", "FETCH_HEAD"], directory, env, tag / "checkout", 60)
        checked_command(["git", "rev-parse", "HEAD", "HEAD^{tree}"],
                        directory, env, tag / "identity", 30)
        identity = (tag / "identity/output.log").read_text().splitlines()
        require(len(identity) == 2 and identity[0] == package["rev"]
                and re.fullmatch(r"[0-9a-f]{40}", identity[1]),
                "Dependency checkout identity mismatch: " + name)
        checked_command(["git", "ls-tree", "-r", "-z", "HEAD"],
                        directory, env, tag / "tree", 30)
        owner = {
            "name": name, "kind": "package", "source_root": directory,
            "artifact_root": directory / ".lake/build/lib/lean",
            "revision": package["rev"], "tree_sha": identity[1],
            "tree": parse_git_tree((tag / "tree/output.log").read_bytes()),
            "module_roots": package["module_roots"],
        }
        config, record = tracked_source(owner, package["configFile"])
        require(record["sha256"] == package["config_sha256"],
                "Pinned dependency config changed: " + name)
        owners[name] = owner
    mathlib = owners["mathlib"]
    lock_path, lock_record = tracked_source(mathlib, "lake-manifest.json")
    require(lock_record["sha256"] == EXTERNAL_PIN["mathlib_manifest_sha256"],
            "Mathlib lockfile differs from the frozen official lock")
    lock = json.loads(lock_path.read_text(), object_pairs_hook=unique_object)
    resolved = {p["name"]: p for p in lock["packages"]}
    require(len(resolved) == 8 and set(resolved) == set(owners) - {"mathlib"},
            "Incomplete or undeclared resolved package")
    for name, package in [(p["name"], p) for p in EXTERNAL_PIN["packages"][1:]]:
        entry = resolved[name]
        require(entry.get("type") == "git" and entry.get("subDir") is None
                and entry["url"] == package["url"] and entry["rev"] == package["rev"]
                and entry["configFile"] == package["configFile"],
                "Resolved dependency does not match its explicit identity: " + name)
    toolchain_path, _ = tracked_source(mathlib, "lean-toolchain")
    require(toolchain_path.read_text().strip() == TOOLCHAIN, "Mathlib toolchain mismatch")
    for relative, expected in EXTERNAL_PIN["cache"]["source_sha256"].items():
        _, record = tracked_source(mathlib, relative)
        require(record["sha256"] == expected, "Official Cache CLI source pin mismatch: " + relative)
    return owners


def package_source_snapshot(owners):
    packages = {}
    for name, owner in sorted(owners.items()):
        records = {}
        for relative in sorted(owner["tree"]):
            if relative.endswith(".lean") or pathlib.PurePosixPath(relative).name in (
                    "lakefile.toml", "lake-manifest.json", "lean-toolchain"):
                _, records[relative] = tracked_source(owner, relative)
        packages[name] = {"revision": owner["revision"], "tree": owner["tree_sha"],
                          "sources": records}
    return {"packages": packages, "sha256": digest_json(packages)}


def module_owners(packages, prefix):
    owners = dict(packages)
    owners["toolchain"] = {
        "name": "toolchain", "kind": "toolchain", "source_root": prefix / "src/lean",
        "artifact_root": prefix / "lib/lean", "module_roots": ["Init", "Lean", "Std"],
    }
    owners["lake-toolchain"] = {
        "name": "lake-toolchain", "kind": "toolchain", "source_root": prefix / "src/lean/lake",
        "artifact_root": prefix / "lib/lean", "module_roots": ["Lake"],
    }
    return owners


def resolve_external_module(name, owners):
    require(isinstance(name, str) and NAME_RE.fullmatch(name) is not None,
            "Unsupported external module name")
    require(name != "Brent" and not name.startswith("Brent."),
            "A project module cannot be supplied by an external package")
    root_name = name.split(".", 1)[0]
    candidates = [owner for owner in owners.values() if root_name in owner["module_roots"]]
    require(len(candidates) == 1, "Missing or duplicate declared owner for " + name)
    owner = candidates[0]
    relative = name.replace(".", "/") + ".lean"
    for other in owners.values():
        if other["name"] != owner["name"]:
            require(not (other["source_root"] / relative).exists(),
                    "A second source root shadows " + name)
    if owner["kind"] == "package":
        path, record = tracked_source(owner, relative)
    else:
        path = source_path(owner["source_root"], relative)
        record = file_record(path, relative, owner["source_root"])
    return owner, path, record


def decode_dependency_json(text, count):
    data = json.loads(text, object_pairs_hook=unique_object)
    require(isinstance(data, dict) and set(data) == {"imports"},
            "Unexpected pinned compiler dependency JSON")
    entries = data["imports"]
    require(isinstance(entries, list) and len(entries) == count, "Incomplete dependency JSON")
    headers = []
    for index, entry in enumerate(entries):
        require(isinstance(entry, dict), f"Malformed compiler import-header result {index}")
        diagnostic = json.dumps(entry.get("errors"), ensure_ascii=False).encode("utf-8")[:4096]
        diagnostic = diagnostic.decode("utf-8", errors="replace")
        require(entry.get("errors") == [] and "result" in entry,
                f"Compiler import-header result {index} failed: " + diagnostic)
        header = entry["result"]
        require(isinstance(header, dict) and set(header) == {"imports", "isModule"}
                and type(header["isModule"]) is bool and isinstance(header["imports"], list),
                "Malformed pinned ModuleHeader")
        for item in header["imports"]:
            require(isinstance(item, dict)
                    and set(item) == {"module", "importAll", "isExported", "isMeta"}
                    and isinstance(item["module"], str)
                    and NAME_RE.fullmatch(item["module"]) is not None
                    and all(type(item[key]) is bool for key in ("importAll", "isExported", "isMeta")),
                    "Malformed pinned import entry")
        headers.append(header)
    return headers


def compiler_headers(compiler, prefix, paths, receipts, label):
    headers = []
    for offset in range(0, len(paths), 128):
        batch = paths[offset:offset + 128]
        directory = receipts / (label + "-" + f"{offset // 128:04d}")
        checked_command([str(compiler), "-j1", "-M2000", "--deps-json"]
                        + [str(path) for path in batch],
                        prefix, dependency_environment(prefix), directory, 120)
        headers.extend(decode_dependency_json((directory / "output.log").read_text(), len(batch)))
    return headers


def external_graph(roots, owners, compiler, prefix, receipts, label):
    pending = list(dict.fromkeys(roots))
    records = {}
    round_number = 0
    while pending:
        pending = sorted(set(pending) - set(records))
        if not pending:
            break
        resolved = [resolve_external_module(name, owners) for name in pending]
        headers = compiler_headers(compiler, prefix, [item[1] for item in resolved],
                                   receipts, label + f"-round-{round_number:03d}")
        following = []
        for name, (owner, path, source), header in zip(pending, resolved, headers):
            records[name] = {
                "owner": owner["name"], "source": source, "header": header,
                "imports": [item["module"] for item in header["imports"]],
            }
            following.extend(records[name]["imports"])
        pending = following
        round_number += 1
        require(round_number <= 200 and len(records) <= 15000,
                "Unexpected external import graph size or depth")
    order = []
    visiting, visited = set(), set()

    def visit(name):
        require(name not in visiting, "External import cycle: " + name)
        if name in visited:
            return
        visiting.add(name)
        for dependency in records[name]["imports"]:
            require(dependency in records, "Missing transitive external import: " + dependency)
            visit(dependency)
        visiting.remove(name)
        visited.add(name)
        order.append(name)

    for name in sorted(records):
        visit(name)
    return {"roots": roots, "order": order, "modules": records,
            "source_closure_sha256": digest_json(records)}


def module_artifact_snapshot(graph, owners, staged=None):
    modules = {}
    for name, item in sorted(graph["modules"].items()):
        owner, path, source = resolve_external_module(name, owners)
        require(source == item["source"], "External source changed: " + name)
        artifact_root = staged if staged is not None and owner["kind"] == "package" else owner["artifact_root"]
        artifacts = bundle(artifact_root, name)
        if item["header"]["isModule"]:
            require(artifacts[".olean.private"]["present"] and artifacts[".olean.server"]["present"],
                    "Module-mode dependency is missing full proof payloads: " + name)
        modules[name] = {"owner": owner["name"], "source": source,
                         "header": item["header"], "artifacts": artifacts}
    return {"module_count": len(modules), "modules": modules,
            "closure_sha256": digest_json(modules)}


def toolchain_runtime_snapshot(prefix):
    records = {}
    for path in sorted((prefix / "lib").rglob("*")):
        if not (path.is_file() or path.is_symlink()) or ".so" not in path.name:
            continue
        relative = path.relative_to(prefix).as_posix()
        resolved = path.resolve()
        require(resolved.is_relative_to(prefix) and resolved.is_file(),
                "Toolchain shared-library path escapes its pinned installation")
        record = {"path": relative, "bytes": resolved.stat().st_size,
                  "sha256": digest_file(resolved)}
        if path.is_symlink():
            record["symlink"] = os.readlink(path)
        records[relative] = record
    require(records, "No pinned toolchain shared libraries found")
    return {"files": records, "sha256": digest_json(records)}


def safe_leantar_extract(archive, destination, expected_digest):
    require(digest_file(archive) == expected_digest, "leantar release archive digest mismatch")
    require(not destination.exists(), "leantar output must be fresh")
    with tarfile.open(archive, "r:gz") as stream:
        names, binaries = set(), []
        for member in stream.getmembers():
            relative = relative_name(member.name.rstrip("/"))
            require(member.name not in names and (member.isfile() or member.isdir()),
                    "Unexpected duplicate, symlink, or special leantar archive member")
            names.add(member.name)
            if relative.name == "leantar" and member.isfile():
                binaries.append(member)
        require(len(binaries) == 1, "Expected exactly one leantar binary")
        member = binaries[0]
        require(0 < member.size < 20 * 1024 * 1024, "Unexpected leantar binary size")
        source = stream.extractfile(member)
        require(source is not None, "Missing leantar payload")
        destination.parent.mkdir(parents=True, exist_ok=True)
        with source, destination.open("xb") as target:
            shutil.copyfileobj(source, target)
        destination.chmod(0o755)
    return file_record(destination, destination.name, destination.parent)


def retain_external_sources(graph, owners, destination):
    for name, item in sorted(graph["modules"].items()):
        owner, path, source = resolve_external_module(name, owners)
        require(source == item["source"], "External source changed before retention: " + name)
        target = destination / owner["name"] / source["path"]
        target.parent.mkdir(parents=True, exist_ok=True)
        if target.exists():
            require(digest_file(target) == source["sha256"], "Conflicting retained source")
        else:
            shutil.copyfile(path, target)

def filtered_graph(graph, names, roots=None):
    names = set(names)
    modules = {name: graph["modules"][name] for name in sorted(names)}
    require(all(dependency in names for item in modules.values() for dependency in item["imports"]),
            "Filtered dependency graph is not closed")
    return {"roots": sorted(names) if roots is None else roots,
            "order": [name for name in graph["order"] if name in names],
            "modules": modules, "source_closure_sha256": digest_json(modules)}


def reachable_names(graph, roots):
    found = set()

    def visit(name):
        if name in found:
            return
        require(name in graph["modules"], "Missing graph root or dependency: " + name)
        found.add(name)
        for dependency in graph["modules"][name]["imports"]:
            visit(dependency)

    for name in roots:
        visit(name)
    return found


def stage_dependency_artifacts(graph, owners, destination):
    require(not destination.exists(), "Selected external artifact root must be fresh")
    destination.mkdir()
    records = {}
    for name, item in sorted(graph["modules"].items()):
        owner = owners[item["owner"]]
        if owner["kind"] != "package":
            continue
        before = bundle(owner["artifact_root"], name)
        if item["header"]["isModule"]:
            require(before[".olean.private"]["present"] and before[".olean.server"]["present"],
                    "Cached module lacks its full proof-body payloads: " + name)
        stem = name.replace(".", "/")
        for suffix, part in before.items():
            if not part["present"]:
                continue
            source = owner["artifact_root"] / (stem + suffix)
            target = destination / (stem + suffix)
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source, target)
        after = bundle(destination, name)
        require(before == after, "External artifact copy changed bytes or presence: " + name)
        records[name] = before
    permitted = {name.replace(".", "/") + suffix for name in records for suffix in PARTS}
    artifact_guard(destination, records, permitted)
    return records, permitted


def validate_project_headers(units, compiler, prefix, root, receipts):
    headers = compiler_headers(compiler, prefix, [source_path(root, u["path"]) for u in units],
                               receipts, "project-actual-headers")
    for unit, header in zip(units, headers):
        require(not header["isModule"], "Project proof module unexpectedly uses exported stubs")
        actual = [item["module"] for item in header["imports"]]
        require(actual == ["Init"] + unit["imports"],
                "Strict project parser disagrees with the pinned compiler: " + unit["module"])


def prepare_dependencies(root, output, receipts, compiler, prefix, units):
    global SETUP_DEADLINE
    SETUP_DEADLINE = time.monotonic() + EXTERNAL_PIN["setup_timeout_s"]
    try:
        require(platform.system() == "Linux" and platform.machine() == "x86_64",
                "The pinned compiler and leantar binary require Linux x86_64")
        work = root / "natural-field-dependency-work"
        packages = clone_dependencies(work, prefix, receipts)
        owners = module_owners(packages, prefix)
        initial_sources = package_source_snapshot(packages)
        write_json(receipts / "package-sources-before.json", initial_sources)
        initial_runtime = toolchain_runtime_snapshot(prefix)
        write_json(receipts / "toolchain-runtime-before.json", initial_runtime)
        validate_project_headers(units, compiler, prefix, root, receipts)
        print("Deriving actual external import closure with the pinned compiler's --deps-json.", flush=True)
        roots = ["Init", "Cache.Main"] + EXTERNAL_PIN["entry_imports"]
        graph = external_graph(roots, owners, compiler, prefix, receipts, "external-headers")
        write_json(receipts / "external-source-graph.json", graph)
        core_names = [name for name, item in graph["modules"].items()
                      if owners[item["owner"]]["kind"] == "toolchain"]
        core_graph = filtered_graph(graph, core_names)
        initial_core = module_artifact_snapshot(core_graph, owners)
        write_json(receipts / "external-toolchain-before.json", initial_core)
        retain_external_sources(graph, owners, output / "sources/external")
        bootstrap_names = reachable_names(graph, ["Cache.Main"])
        bootstrap_order = [name for name in graph["order"] if name in bootstrap_names
                           and owners[graph["modules"][name]["owner"]]["kind"] == "package"
                           and name != "Cache.Main"]
        require(set(bootstrap_order) == {
            "Batteries.Data.Array.Match", "Batteries.Data.String.Basic", "Batteries.Data.String.Matcher",
            "Cache.Lean", "Cache.IO", "Cache.Hashing", "Cache.Init", "Cache.Requests",
        } and len(bootstrap_order) == 8, "Unexpected official Cache bootstrap cone")
        bootstrap_root = output / "cache-bootstrap"
        bootstrap_root.mkdir()
        source_roots = [owner["source_root"] for owner in owners.values()]
        bootstrap_env = dependency_environment(prefix, [bootstrap_root], source_roots)
        bootstrap_bundles = {}
        bootstrap_permitted = {name.replace(".", "/") + suffix
                               for name in bootstrap_order for suffix in PARTS}
        for index, name in enumerate(bootstrap_order, 1):
            item = graph["modules"][name]
            owner, path, source = resolve_external_module(name, owners)
            require(source == item["source"], "Bootstrap source changed: " + name)
            target = bootstrap_root / (name.replace(".", "/") + ".olean")
            target.parent.mkdir(parents=True, exist_ok=True)
            print(f"[Cache bootstrap {index}/8] {name}; tooling only, no project acceptance.", flush=True)
            checked_command([str(compiler), "-j1", "-s65536", "-DElab.async=false",
                             "-M2000", "-o", str(target), str(path.relative_to(owner["source_root"]))],
                            owner["source_root"], bootstrap_env,
                            receipts / (f"cache-bootstrap-{index:02d}-" + name), 180)
            artifact_guard(bootstrap_root, bootstrap_bundles, bootstrap_permitted)
            bootstrap_bundles[name] = bundle(bootstrap_root, name)
        artifact_guard(bootstrap_root, bootstrap_bundles, bootstrap_permitted)
        write_json(receipts / "cache-bootstrap-bundles.json", bootstrap_bundles)
        cache_directory = work / "official-cache"
        cache_directory.mkdir()
        leantar = EXTERNAL_PIN["cache"]["leantar"]
        curl_path = pathlib.Path("/usr/bin/curl").resolve()
        curl_record = file_record(curl_path, "curl")
        checked_command([str(curl_path), "--version"], work, dependency_environment(prefix),
                        receipts / "curl-version", 30)
        curl_version = (receipts / "curl-version/output.log").read_text()
        match = re.match(r"curl (\d+)\.(\d+)\.", curl_version)
        require(match is not None and (int(match[1]), int(match[2])) >= (7, 81),
                "System curl is too old; an unpinned static-curl fallback is forbidden")
        write_json(receipts / "curl-provenance.json", curl_record)
        archive = output / "dependency-tools/leantar.tar.gz"
        archive.parent.mkdir()
        checked_command(["/usr/bin/curl", "--fail", "--location", "--proto", "=https",
                         "--retry", "3", leantar["url"], "--output", str(archive)],
                        work, dependency_environment(prefix), receipts / "leantar-download", 120)
        leantar_path = cache_directory / ("leantar-" + leantar["version"])
        leantar_record = safe_leantar_extract(archive, leantar_path, leantar["sha256"])
        shutil.copyfile(leantar_path, output / "dependency-tools/leantar")
        write_json(receipts / "leantar-provenance.json", {
            "release": leantar, "archive": file_record(archive, "leantar.tar.gz", archive.parent),
            "binary": leantar_record,
        })
        cache_env = dict(bootstrap_env)
        cache_env["PATH"] = "/usr/bin:/bin"
        require(pathlib.Path(shutil.which("curl", path=cache_env["PATH"])).resolve() == curl_path,
                "Cache CLI would resolve a different curl executable")
        cache_env.update({
            "MATHLIB_CACHE_DIR": str(cache_directory),
            "MATHLIB_CACHE_GET_URL": EXTERNAL_PIN["cache"]["download_url"],
            "MATHLIB_CACHE_USE_CLOUDFLARE": "0",
        })
        mathlib_root = packages["mathlib"]["source_root"]
        print("Retrieving only the three declared import cones from the pinned official Mathlib cache.",
              flush=True)
        cache_command = [
            str(compiler), "-j1", "-s65536", "-DElab.async=false", "-M2000",
            "--run", "Cache/Main.lean",
            "--repo=" + EXTERNAL_PIN["cache"]["repository"], "--skip-proofwidgets",
            "get",
        ] + EXTERNAL_PIN["entry_imports"]
        cache_receipt = checked_command(cache_command, mathlib_root, cache_env,
                                        receipts / "official-targeted-cache", 600)
        require(package_source_snapshot(packages) == initial_sources,
                "Official cache setup changed a pinned package source")
        artifact_guard(bootstrap_root, bootstrap_bundles, bootstrap_permitted)
        require(module_artifact_snapshot(core_graph, owners) == initial_core,
                "Cache setup changed a consumed toolchain artifact or source")
        require(toolchain_runtime_snapshot(prefix) == initial_runtime,
                "Cache setup changed a toolchain shared library")
        require(not (cache_directory / "curl-7.88.1").exists()
                and file_record(curl_path, "curl") == curl_record,
                "Cache CLI downloaded or changed its curl executable")
        require(file_record(leantar_path, leantar_path.name, cache_directory) == leantar_record,
                "leantar changed during cache retrieval")
        field_roots = ["Init"] + EXTERNAL_PIN["entry_imports"]
        field_graph = filtered_graph(graph, reachable_names(graph, field_roots), field_roots)
        require(all(not name.startswith("Cache.") for name in field_graph["modules"]),
                "Tooling modules entered the mathematical dependency closure")
        write_json(receipts / "field-external-source-graph.json", field_graph)
        cached_before = module_artifact_snapshot(field_graph, owners)
        write_json(receipts / "official-cache-inputs-before.json", cached_before)
        staged_root = output / "external-artifacts"
        staged_bundles, staged_permitted = stage_dependency_artifacts(field_graph, owners, staged_root)
        initial_staged = module_artifact_snapshot(field_graph, owners, staged_root)
        write_json(receipts / "field-external-inputs-before.json", initial_staged)
        downloaded = {
            path.name: file_record(path, path.name, cache_directory)
            for path in sorted(cache_directory.glob("*.ltar"))
        }
        require(downloaded, "Targeted cache retrieval produced no official cache archives")
        write_json(receipts / "official-cache-archives.json", {
            "repository": EXTERNAL_PIN["cache"]["repository"],
            "download_url": EXTERNAL_PIN["cache"]["download_url"],
            "files": downloaded, "sha256": digest_json(downloaded),
        })
        require(time.monotonic() <= SETUP_DEADLINE,
                "Dependency setup exceeded its overall 1200-second deadline")
        print(f"External closure frozen: {initial_staged['module_count']} modules; "
              f"{len(staged_bundles)} selected package bundles. Fresh project compilation follows.",
              flush=True)
        return {
            "work": work, "packages": packages, "owners": owners,
            "field_graph": field_graph, "core_graph": core_graph,
            "initial_sources": initial_sources, "initial_runtime": initial_runtime,
            "initial_core": initial_core, "cached_before": cached_before,
            "staged_root": staged_root, "staged_bundles": staged_bundles,
            "staged_permitted": staged_permitted, "initial_staged": initial_staged,
            "bootstrap_root": bootstrap_root, "bootstrap_bundles": bootstrap_bundles,
            "bootstrap_permitted": bootstrap_permitted,
            "cache_directory": cache_directory, "leantar_path": leantar_path,
            "leantar_record": leantar_record, "cache_receipt": cache_receipt,
            "downloaded_archives": downloaded, "curl_path": curl_path, "curl_record": curl_record,
        }
    finally:
        SETUP_DEADLINE = None


def final_dependency_guard(state, prefix, receipts, failure=False):
    suffix = "-after-failure" if failure else "-after"
    final_sources = package_source_snapshot(state["packages"])
    write_json(receipts / ("package-sources" + suffix + ".json"), final_sources)
    require(final_sources == state["initial_sources"], "Pinned package source drift")
    final_runtime = toolchain_runtime_snapshot(prefix)
    write_json(receipts / ("toolchain-runtime" + suffix + ".json"), final_runtime)
    require(final_runtime == state["initial_runtime"], "Toolchain shared-library drift")
    final_core = module_artifact_snapshot(state["core_graph"], state["owners"])
    write_json(receipts / ("external-toolchain" + suffix + ".json"), final_core)
    require(final_core == state["initial_core"], "Consumed toolchain closure drift")
    final_cache = module_artifact_snapshot(state["field_graph"], state["owners"])
    write_json(receipts / ("official-cache-inputs" + suffix + ".json"), final_cache)
    require(final_cache == state["cached_before"], "Original official cache artifact drift")
    final_staged = module_artifact_snapshot(state["field_graph"], state["owners"], state["staged_root"])
    write_json(receipts / ("field-external-inputs" + suffix + ".json"), final_staged)
    require(final_staged == state["initial_staged"], "Consumed external dependency closure drift")
    artifact_guard(state["staged_root"], state["staged_bundles"], state["staged_permitted"])
    artifact_guard(state["bootstrap_root"], state["bootstrap_bundles"], state["bootstrap_permitted"])
    require(file_record(state["leantar_path"], state["leantar_path"].name,
                        state["cache_directory"]) == state["leantar_record"],
            "Pinned leantar binary drift")
    require(file_record(state["curl_path"], "curl") == state["curl_record"],
            "Recorded curl executable drift")
    return {
        "external_closure_sha256": final_staged["closure_sha256"],
        "toolchain_closure_sha256": final_core["closure_sha256"],
        "package_sources_sha256": final_sources["sha256"],
        "toolchain_runtime_sha256": final_runtime["sha256"],
    }


def emit_resource_summary(resources_path, label, stream=None):
    """Read a bounded GNU time excerpt; never alter its complete resource receipt."""
    stream = sys.stdout if stream is None else stream
    label = str(label).encode("utf-8")[:200].decode("utf-8", errors="replace")
    summary = None
    try:
        with resources_path.open("rb") as source:
            source.seek(0, os.SEEK_END)
            source.seek(max(0, source.tell() - 16384))
            text = source.read(16384).decode("utf-8", errors="replace")
        patterns = (
            r"^\s*Maximum resident set size \(kbytes\):\s*(\d+)\s*$",
            r"^\s*User time \(seconds\):\s*(\d+(?:\.\d+)?)\s*$",
            r"^\s*System time \(seconds\):\s*(\d+(?:\.\d+)?)\s*$",
        )
        matches = [re.search(pattern, text, re.M) for pattern in patterns]
        if all(match is not None and len(match[1]) <= 40 for match in matches):
            rss, user, system = [match[1] for match in matches]
            summary = f"peak RSS {rss} KiB; user {user} s; system {system} s"
    except (OSError, UnicodeError):
        pass
    if summary is None:
        summary = "resource summary unavailable; complete receipt retained when present"
    print(f"[resources] {label}: {summary}.", file=stream, flush=True)


def dependency_self_tests():
    def rejects(call, message):
        rejected = False
        try:
            call()
        except (VerificationFailure, ValueError):
            rejected = True
        require(rejected, message)

    validate_dependency_pins(json.loads(json.dumps(EXTERNAL_PIN)))
    altered = json.loads(json.dumps(EXTERNAL_PIN))
    altered["packages"][1]["rev"] = "0" * 40
    rejects(lambda: validate_dependency_pins(altered), "Changed package pin was accepted")
    altered = json.loads(json.dumps(EXTERNAL_PIN))
    altered["packages"].append(dict(altered["packages"][1]))
    rejects(lambda: validate_dependency_pins(altered), "Undeclared duplicate package was accepted")
    altered = json.loads(json.dumps(EXTERNAL_PIN))
    altered["cache"]["leantar"]["sha256"] = "0" * 64
    rejects(lambda: validate_dependency_pins(altered), "Changed cache-tool pin was accepted")
    header = {"imports": [{"module": "Init", "importAll": False,
                           "isExported": True, "isMeta": False}], "isModule": False}
    valid = json.dumps({"imports": [{"result": header, "errors": []}]})
    require(decode_dependency_json(valid, 1) == [header], "Pinned --deps-json shape self-test")
    rejects(lambda: decode_dependency_json(
        '{"imports":[{"errors":["parse error"]}]}', 1),
        "Zero-exit compiler JSON error was accepted")
    large_error = {"imports": [{"errors": ["PARSE_ERROR_DETAIL " + "\u03bb" * 10000]}]}
    try:
        decode_dependency_json(json.dumps(large_error), 1)
    except VerificationFailure as error:
        message = str(error)
        require("result 0" in message and "PARSE_ERROR_DETAIL" in message
                and 0 < len(message.encode("utf-8")) < 4608,
                "Per-entry compiler error diagnostic lost its index/detail or exceeded its bound")
    else:
        raise VerificationFailure("Bounded compiler JSON diagnostic fixture was accepted")
    rejects(lambda: decode_dependency_json('{"imports":[{"errors":[]}]}', 1),
            "Missing compiler result was accepted")
    rejects(lambda: decode_dependency_json(valid, 2), "Truncated header array was accepted")
    require(git_blob_sha1(b"hello\n") == "ce013625030ba8dba906f756967f9e9ca394464a",
            "Git blob identity self-test")
    with tempfile.TemporaryDirectory(prefix="field-dependency-guards-") as temporary:
        directory = pathlib.Path(temporary)
        source_root = directory / "package"
        other_root = directory / "other"
        source_root.mkdir()
        other_root.mkdir()
        (source_root / "Mathlib").mkdir()
        source = source_root / "Mathlib/A.lean"
        source.write_text("theorem a : True := by trivial\n")
        original = source.read_bytes()
        owner = {"name": "mathlib", "kind": "package", "source_root": source_root,
                 "artifact_root": directory / "artifacts", "module_roots": ["Mathlib"],
                 "tree": {"Mathlib/A.lean": {"mode": "100644", "type": "blob",
                          "blob": git_blob_sha1(original)}}}
        owners = {"mathlib": owner}
        require(resolve_external_module("Mathlib.A", owners)[1] == source,
                "Declared module ownership self-test")
        rejects(lambda: resolve_external_module("Unknown.A", owners), "Undeclared owner was accepted")
        rejects(lambda: resolve_external_module("Brent.A", owners), "External Brent owner was accepted")
        source.write_text("theorem a : True := by exact True.intro\n")
        rejects(lambda: resolve_external_module("Mathlib.A", owners), "Changed Git source was accepted")
        source.write_bytes(original)
        (other_root / "Mathlib").mkdir()
        (other_root / "Mathlib/A.lean").write_bytes(original)
        shadow = {"name": "other", "kind": "toolchain", "source_root": other_root,
                  "artifact_root": directory / "other-artifacts", "module_roots": ["Other"]}
        rejects(lambda: resolve_external_module("Mathlib.A", dict(owners, other=shadow)),
                "Shadowed external module was accepted")
        (other_root / "Mathlib/A.lean").unlink()
        source.unlink()
        source.symlink_to(other_root / "Mathlib/A.lean")
        rejects(lambda: resolve_external_module("Mathlib.A", owners), "Source symlink was accepted")
        source.unlink()
        source.write_bytes(original)
        owner["artifact_root"].mkdir()
        (owner["artifact_root"] / "Mathlib").mkdir()
        (owner["artifact_root"] / "Mathlib/A.olean").write_bytes(b"fixture")
        _, _, source_record = resolve_external_module("Mathlib.A", owners)
        graph = {"modules": {"Mathlib.A": {"owner": "mathlib", "source": source_record,
                  "header": {"imports": [], "isModule": True}, "imports": []}}}
        rejects(lambda: module_artifact_snapshot(graph, owners),
                "Public-only cached theorem stub was accepted")
        for suffix in (".olean.private", ".olean.server"):
            (owner["artifact_root"] / ("Mathlib/A" + suffix)).write_bytes(b"proof fixture")
        first = module_artifact_snapshot(graph, owners)
        (owner["artifact_root"] / "Mathlib/A.olean.private").write_bytes(b"drift")
        require(module_artifact_snapshot(graph, owners) != first,
                "External private proof-payload drift was invisible")
        archive = directory / "leantar-fixture.tar.gz"
        with tarfile.open(archive, "w:gz") as stream:
            member = tarfile.TarInfo("release/leantar")
            payload = b"test-only executable bytes"
            member.size = len(payload)
            stream.addfile(member, io.BytesIO(payload))
        rejects(lambda: safe_leantar_extract(archive, directory / "wrong", "0" * 64),
                "Incorrect leantar archive digest was accepted")
        safe_leantar_extract(archive, directory / "valid-leantar", digest_file(archive))
        require((directory / "valid-leantar").read_bytes() == payload,
                "Pinned leantar extraction changed bytes")
        bad_archive = directory / "traversal.tar.gz"
        with tarfile.open(bad_archive, "w:gz") as stream:
            member = tarfile.TarInfo("../leantar")
            member.size = len(payload)
            stream.addfile(member, io.BytesIO(payload))
        rejects(lambda: safe_leantar_extract(bad_archive, directory / "escape",
                                            digest_file(bad_archive)),
                "Archive path traversal was accepted")
    prior = {key: os.environ.get(key) for key in
             ("LEAN_PATH", "LEAN_SRC_PATH", "MATHLIB_CACHE_GET_URL", "LD_PRELOAD")}
    try:
        for key in prior:
            os.environ[key] = "/unapproved"
        env = dependency_environment(pathlib.Path("/pinned"), [pathlib.Path("/isolated")])
        require(env["LEAN_PATH"] == "/isolated" and env["LEAN_SRC_PATH"] == ""
                and "MATHLIB_CACHE_GET_URL" not in env and "LD_PRELOAD" not in env,
                "Ambient dependency environment was not isolated")
    finally:
        for key, value in prior.items():
            if value is None:
                os.environ.pop(key, None)
            else:
                os.environ[key] = value

def process_metrics(directory, record):
    """Read exact process receipts; incomplete metrics cannot support acceptance."""
    require(record.get("completed_successfully") is True and record.get("exit_code") == 0
            and record.get("timed_out") is False, "Metrics require a successful process")
    process_path = directory / "process.json"
    process_record = file_record(process_path, "process.json", directory)
    require(process_record["present"], "Missing process receipt for metrics")
    require(json.loads(process_path.read_text(), object_pairs_hook=unique_object) == record,
            "Process receipt changed before metrics")
    resources_path = directory / "resources.txt"
    require(file_record(resources_path, "resources.txt", directory) == record.get("resources"),
            "Resource receipt changed before metrics")
    require(record["resources"]["present"], "Missing resource receipt for metrics")
    with resources_path.open("rb") as source:
        source.seek(0, os.SEEK_END)
        source.seek(max(0, source.tell() - 16384))
        text = source.read(16384).decode("utf-8", errors="strict")
    values = {}
    for key, pattern, convert in (
        ("max_rss_kib", r"^\s*Maximum resident set size \(kbytes\):\s*(\d+)\s*$", int),
        ("user_seconds", r"^\s*User time \(seconds\):\s*(\d+(?:\.\d+)?)\s*$", float),
        ("system_seconds", r"^\s*System time \(seconds\):\s*(\d+(?:\.\d+)?)\s*$", float),
    ):
        matches = re.findall(pattern, text, re.M)
        require(len(matches) == 1 and len(matches[0]) <= 40,
                "Missing, duplicate, or invalid process metric: " + key)
        values[key] = convert(matches[0])
    elapsed = record.get("elapsed_seconds")
    require(type(elapsed) in (int, float) and math.isfinite(elapsed) and elapsed >= 0,
            "Invalid process wall-time metric")
    values["wall_seconds"] = elapsed
    values["process_receipt_sha256"] = process_record["sha256"]
    values["resource_receipt_sha256"] = record["resources"]["sha256"]
    return values


def metric_totals(records):
    """Sum serial process times; maximum RSS is a maximum, never a sum."""
    require(bool(records), "Empty resource aggregation")
    return {
        "process_count": len(records),
        "wall_seconds_sum": sum(item["wall_seconds"] for item in records),
        "user_seconds_sum": sum(item["user_seconds"] for item in records),
        "system_seconds_sum": sum(item["system_seconds"] for item in records),
        "max_rss_kib": max(item["max_rss_kib"] for item in records),
    }


def phase_process_metrics(receipts, paths):
    require(bool(paths) and len(paths) == len(set(paths)), "Invalid phase process inventory")
    records = {}
    for relative in sorted(paths):
        path = source_path(receipts, relative)
        require(path.name == "process.json", "Unexpected phase receipt filename")
        record = json.loads(path.read_text(), object_pairs_hook=unique_object)
        records[relative] = process_metrics(path.parent, record)
    return {"processes": records, "totals": metric_totals(list(records.values()))}


def partition_measurements(receipts, units, generator_record, setup_paths,
                           initial_setup_metrics, setup_elapsed, verification_elapsed):
    require(len(units) == 57 and {unit["path"] for unit in units} == FAMILY,
            "Incomplete partition metrics inventory")
    groups = {"provider_leaves": [], "provider_facade": [],
              "shared_mathematics": [], "downstream_audits": []}
    records = {}
    for unit in units:
        path = unit["path"]
        relative = relative_name(unit["compile_receipt_directory"]).as_posix()
        metric = process_metrics(receipts / relative, unit["compile"])
        records[path] = metric
        group = ("provider_leaves" if path in PARTITION_LEAVES else
                 "provider_facade" if path == WITNESS_FACADE else
                 "downstream_audits" if path in AUDIT_COUNTS else "shared_mathematics")
        groups[group].append(metric)
    require([len(groups[name]) for name in groups] == [44, 1, 7, 5],
            "Partition metric group coverage changed")
    setup = phase_process_metrics(receipts, setup_paths)
    require(setup == initial_setup_metrics, "Setup process receipts changed")
    return {
        "status": "complete_pending_acceptance_seal",
        "compile_units": records,
        "compile_totals": metric_totals(list(records.values())),
        "compile_groups": {name: metric_totals(items) for name, items in groups.items()},
        "generator": process_metrics(receipts / "generator-check", generator_record),
        "dependency_setup": dict(setup, phase_wall_seconds=setup_elapsed),
        "verification_through_final_guards_wall_seconds": verification_elapsed,
        "interpretation": [
            "All 57 project compiles are sequential and use fresh project artifacts.",
            "Compile totals include every leaf, facade, mathematical consumer and audit module.",
            "Setup and generator costs are separate from project compile totals.",
            "Setup CPU totals cover recorded subprocesses, excluding Python orchestration CPU.",
            "A maximum of serial per-process peak RSS values is not a process-tree memory sample.",
            "A comparison with another workflow run is a cross-run observation, not a controlled speedup.",
            "The existing 90-minute workflow ceiling is an exploratory bound; unit cap maxima need not fit.",
        ],
    }


def partition_self_tests():
    root = pathlib.Path(__file__).resolve().parents[2]
    manifest_path = source_path(root, MANIFEST_PATH)
    manifest_digest = digest_file(manifest_path)
    manifest = json.loads(manifest_path.read_text(), object_pairs_hook=unique_object)
    units = validate_manifest(root, manifest)
    input_guard(root, manifest["inputs"], manifest_path, manifest_digest)
    require(len(manifest["inputs"]) == 66 and len(PARTITION_LEAVES) == 44,
            "Partition pin inventory self-test")
    require([unit["path"] for unit in units[:44]] == list(PARTITION_LEAVES),
            "Partition leaf order self-test")

    def rejects(call, message):
        try:
            call()
        except (VerificationFailure, ValueError):
            return
        raise VerificationFailure(message)

    for relative in GENERATOR_INPUTS:
        altered = json.loads(json.dumps(manifest))
        del altered["inputs"][relative]
        rejects(lambda: validate_manifest(root, altered), "Missing generator pin was accepted")
    altered = json.loads(json.dumps(manifest))
    altered["units"][0]["memory_mb"] = 2001
    rejects(lambda: validate_manifest(root, altered), "Raised leaf memory cap was accepted")
    altered = json.loads(json.dumps(manifest))
    altered["units"][0]["timeout_s"] = 241
    rejects(lambda: validate_manifest(root, altered), "Raised leaf timeout was accepted")
    altered = json.loads(json.dumps(manifest))
    altered["units"][0], altered["units"][44] = altered["units"][44], altered["units"][0]
    rejects(lambda: validate_manifest(root, altered), "Facade before its leaves was accepted")
    altered = json.loads(json.dumps(manifest))
    next(unit for unit in altered["units"] if "audit_queries" in unit)["audit_queries"].pop()
    rejects(lambda: validate_manifest(root, altered), "Missing original audit query was accepted")
    with tempfile.TemporaryDirectory(prefix="partition-metric-guards-") as temporary:
        directory = pathlib.Path(temporary)
        text = ("Maximum resident set size (kbytes): 200\n"
                "User time (seconds): 1.25\nSystem time (seconds): 0.50\n")
        resource_path = directory / "resources.txt"
        resource_path.write_text(text)
        record = {"completed_successfully": True, "exit_code": 0, "timed_out": False,
                  "elapsed_seconds": 2.0,
                  "resources": file_record(resource_path, "resources.txt", directory)}
        write_json(directory / "process.json", record)
        metric = process_metrics(directory, record)
        require(metric["max_rss_kib"] == 200 and metric["user_seconds"] == 1.25
                and metric["system_seconds"] == 0.5 and metric["wall_seconds"] == 2.0,
                "Exact metric parsing self-test")
        totals = metric_totals([metric, dict(metric, max_rss_kib=300)])
        require(totals["process_count"] == 2 and totals["wall_seconds_sum"] == 4.0
                and totals["user_seconds_sum"] == 2.5 and totals["system_seconds_sum"] == 1.0
                and totals["max_rss_kib"] == 300, "Serial resource aggregation self-test")
        resource_path.write_text(text + "Maximum resident set size (kbytes): 300\n")
        rejects(lambda: process_metrics(directory, record), "Resource drift was accepted")
        record["resources"] = file_record(resource_path, "resources.txt", directory)
        write_json(directory / "process.json", record)
        rejects(lambda: process_metrics(directory, record), "Duplicate metric was accepted")
        resource_path.write_text(text.replace("User time (seconds): 1.25\n", ""))
        record["resources"] = file_record(resource_path, "resources.txt", directory)
        write_json(directory / "process.json", record)
        rejects(lambda: process_metrics(directory, record), "Incomplete metrics were accepted")
        resource_path.write_text(text)
        record["resources"] = file_record(resource_path, "resources.txt", directory)
        for elapsed in (-1, float("nan"), float("inf"), True):
            record["elapsed_seconds"] = elapsed
            write_json(directory / "process.json", record)
            rejects(lambda: process_metrics(directory, record), "Invalid wall time was accepted")
        record["elapsed_seconds"] = 2.0
        record["completed_successfully"] = False
        write_json(directory / "process.json", record)
        rejects(lambda: process_metrics(directory, record), "Unsuccessful process supported metrics")


def self_test():
    require(len(FAMILY) == 57 and len(MATHEMATICS) == 5 and len(AUDIT_COUNTS) == 5
            and sum(AUDIT_COUNTS.values()) == 20, "Family inventory self-test")
    dependency_self_tests()
    partition_self_tests()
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
        original_failure = None
        resource_capture = io.StringIO()
        diagnostic_input_hashes = {}
        resource_diagnostic_error = None
        try:
            try:
                execute(command, directory, clean_environment(), failure_directory, 5)
            finally:
                for relative in ("output.log", "resources.txt"):
                    diagnostic_input_hashes[relative] = digest_file(failure_directory / relative)
                try:
                    emit_resource_summary(failure_directory / "resources.txt",
                                          "exit7-fixture", resource_capture)
                except BaseException as error:
                    resource_diagnostic_error = error
        except VerificationFailure as error:
            rejected = True
            original_failure = error
        require(rejected, "Compiler-failure fixture did not fail closed")
        require(str(original_failure) == "Nonzero command exit: " + " ".join(command),
                "Resource diagnostic replaced the original compiler failure")
        require(resource_diagnostic_error is None, "Resource diagnostic unexpectedly raised")
        resource_text = resource_capture.getvalue()
        require(re.search(r"peak RSS \d+ KiB; user \d+(?:\.\d+)? s; system \d+(?:\.\d+)? s",
                          resource_text) is not None
                and 0 < len(resource_text.encode("utf-8")) <= 768
                and len(resource_text.splitlines()) == 1,
                "Actual exit7 resource diagnostic is absent or unbounded")
        for relative, digest in diagnostic_input_hashes.items():
            require(digest_file(failure_directory / relative) == digest,
                    "Resource diagnostic changed the original compiler/resource log")
        unavailable_capture = io.StringIO()
        emit_resource_summary(directory / "missing-resources.txt",
                              "missing-fixture", unavailable_capture)
        require("resource summary unavailable" in unavailable_capture.getvalue(),
                "Unavailable resource diagnostic did not remain nonfatal")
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
    print("Partitioned physical witness verifier self-tests passed.", flush=True)


def verify(args):
    verification_started = time.monotonic()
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
        "limitations": [EXTERNAL_PIN["trust_boundary"],
                       "The accepted conclusion is the packed border solution and Schur scalar, not a full physical determinant or inverse theorem."],
    }
    compiler = None
    prefix = None
    initial_core = None
    manifest_path = None
    manifest_digest = None
    manifest = None
    dependency_state = None
    setup_paths = None
    initial_setup_metrics = None
    setup_elapsed = None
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
        result["generator_check"] = execute(
            [sys.executable, "-I", "-B", GENERATOR_PATH[5:], "--check"],
            root / "lean", clean_environment(), receipts / "generator-check", GENERATOR_TIMEOUT_S)
        input_guard(root, manifest["inputs"], manifest_path, manifest_digest)
        print("Exact numerical generator --check passed for all 45 witness files; "
              "kernel verification is pending.", flush=True)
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
              "preparing the isolated external dependency closure.", flush=True)
        before_setup = {path.relative_to(receipts).as_posix()
                        for path in receipts.rglob("process.json")}
        setup_started = time.monotonic()
        dependency_state = prepare_dependencies(root, output, receipts, compiler, prefix, units)
        setup_elapsed = time.monotonic() - setup_started
        setup_paths = sorted({path.relative_to(receipts).as_posix()
                              for path in receipts.rglob("process.json")} - before_setup)
        initial_setup_metrics = phase_process_metrics(receipts, setup_paths)
        result["dependency_setup_metrics"] = dict(initial_setup_metrics, phase_wall_seconds=setup_elapsed)
        result["external_dependencies"] = {
            "trust_boundary": EXTERNAL_PIN["trust_boundary"], "pins": EXTERNAL_PIN,
            "initial_closure_sha256": dependency_state["initial_staged"]["closure_sha256"],
            "module_count": dependency_state["initial_staged"]["module_count"],
            "selected_package_bundles": len(dependency_state["staged_bundles"]),
            "targeted_cache": dependency_state["cache_receipt"],
        }
        env = dependency_environment(prefix, [build_root, dependency_state["staged_root"]],
                                     [owner["source_root"] for owner in dependency_state["owners"].values()])
        result["proof_environment"] = {
            key: env[key] for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LEAN_NUM_THREADS")
        }
        project_names = {unit["module"] for unit in units}
        graph = {unit["module"]: [name for name in unit["imports"] if name in project_names]
                 for unit in units}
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
                "external_closure_sha256": dependency_state["initial_staged"]["closure_sha256"],
            }
            result["units"].append(unit_result)
            print(f"[{index:02d}/57] START {name} "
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
                print(f"[{index:02d}/57] Lean exit 0 and current source/project guards passed "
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
                    print(f"[{index:02d}/57] Mandatory axiom checker passed "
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
                try:
                    emit_resource_summary(receipts / (tag + "-compile/resources.txt"), name)
                except BaseException:
                    # Diagnostics must never replace a mathematical failure or acceptance guard.
                    pass
                unit_result.setdefault("output_after", bundle(build_root, name, require_olean=False))
                write_json(receipt_path, unit_result)
                write_json(receipts / "result.json", result)
        require(len(provisional) == 57, "Incomplete compilation family")
        print("All 57 units and 20 queries passed provisionally; checking final source, "
              "project/external-artifact, compiler, complete toolchain and Init guards.", flush=True)
        input_guard(root, manifest["inputs"], manifest_path, manifest_digest)
        artifact_guard(build_root, accepted_bundles, permitted)
        require(digest_file(compiler) == COMPILER_SHA256, "Compiler drift")
        final_core = init_snapshot(prefix)
        write_json(receipts / "init-inputs-after.json", final_core)
        require(final_core == initial_core, "Implicit Init source/artifact drift")
        result["final_dependency_guards"] = final_dependency_guard(dependency_state, prefix, receipts)
        input_guard(root, manifest["inputs"], manifest_path, manifest_digest)
        artifact_guard(build_root, accepted_bundles, permitted)
        result["final_init_closure_sha256"] = final_core["closure_sha256"]
        result["project_bundles"] = accepted_bundles
        result["measurements"] = partition_measurements(
            receipts, result["units"], result["generator_check"], setup_paths,
            initial_setup_metrics, setup_elapsed, time.monotonic() - verification_started)
        write_json(receipts / "measurements.json", result["measurements"])
        measured = result["measurements"]["compile_totals"]
        print(f"[57-unit totals] compile wall {measured['wall_seconds_sum']:.3f} s; "
              f"user {measured['user_seconds_sum']:.3f} s; "
              f"system {measured['system_seconds_sum']:.3f} s; "
              f"maximum unit RSS {measured['max_rss_kib']} KiB.", flush=True)
        result["query_count"] = 20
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
        if dependency_state is not None and prefix is not None:
            try:
                result["dependency_guards_after_failure"] = final_dependency_guard(
                    dependency_state, prefix, receipts, failure=True)
            except BaseException as guard_error:
                result["dependency_guard_error"] = type(guard_error).__name__ + ": " + str(guard_error)
        print("UNACCEPTED partitioned physical witness cohort: " + result["error"], file=sys.stderr, flush=True)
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
                    "manifest_sha256": manifest_digest, "unit_count": 57, "query_count": 20,
                    "external_dependencies": result["final_dependency_guards"],
                    "dependency_trust_boundary": EXTERNAL_PIN["trust_boundary"],
                    "init_closure_sha256": result["final_init_closure_sha256"],
                    "artifact_inventory_sha256": digest_file(output / "artifact-inventory.json"),
                    "measurements_sha256": digest_file(receipts / "measurements.json"),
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
        print("Accepted exact partitioned physical witness family: 57 units, 20 mandatory axiom queries.", flush=True)
    return 0 if result["accepted"] else 1


def interrupt(signum, _frame):
    raise InterruptedError("Runner received signal " + str(signum))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--manifest", default=MANIFEST_PATH)
    parser.add_argument("--output", default="partitioned-physical-witness-verification")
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
