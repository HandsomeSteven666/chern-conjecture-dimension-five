#!/usr/bin/env python3
"""Verify and replay the selected Chern5 Lean source dependency closure."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import zipfile

HERE = Path(__file__).resolve().parent
manifest = json.loads((HERE / "ORIGINAL_DATA_PROVENANCE.json").read_text())
sha = lambda data: hashlib.sha256(data).hexdigest()
p = argparse.ArgumentParser(description=__doc__)
p.add_argument("baseline_directory", type=Path, help="Directory containing the nine preceding public source ZIPs")
p.add_argument("--prepare-only", action="store_true", help="Validate all input hashes and prepare a temporary source tree, without running Lean")
args = p.parse_args()
archives = [(args.baseline_directory / n, h) for n, h in manifest["baseline_archives"].items()]
archives += [(HERE / v["file"], v["sha256"]) for v in manifest["volumes"]]
assert sha((HERE / "original-catalog.json.gz").read_bytes()) == manifest["original_catalog_sha256"]
sources = {}
expected = manifest["source_sha256"]
for archive, digest in archives:
    assert sha(archive.read_bytes()) == digest, f"Archive checksum mismatch: {archive.name}"
    with zipfile.ZipFile(archive) as z:
        assert z.testzip() is None, f"Archive CRC mismatch: {archive.name}"
        for name in z.namelist():
            mod = Path(name).stem
            if not name.endswith(".lean") or mod not in expected:
                continue
            data = z.read(name)
            assert sha(data) == expected[mod], f"Source checksum mismatch: {mod}"
            assert mod not in sources or sources[mod] == data, f"Conflicting module: {mod}"
            sources[mod] = data
assert set(sources) == set(expected), f"Missing modules: {set(expected)-set(sources)}"
work = Path(tempfile.mkdtemp(prefix="chern5-lean-replay-"))
for mod, data in sources.items():
    (work / (mod + ".lean")).write_bytes(data)
(work / "lean-toolchain").write_text("leanprover/lean4:v4.19.0\n")
(work / "lakefile.lean").write_text(
    'import Lake\nopen Lake DSL\npackage Chern5Replay where\n'
    'require mathlib from git "https://github.com/leanprover-community/mathlib4.git" @ "'
    + manifest["mathlib_commit"] + '"\n'
)
(work / "replay-order.txt").write_text("\n".join(manifest["replay_order"]) + "\n")
print(f"Verified {len(sources)} source modules. Temporary replay directory: {work}", flush=True)
if args.prepare_only:
    raise SystemExit(0)
subprocess.run(["lake", "update"], cwd=work, check=True)
subprocess.run(["lake", "exe", "cache", "get"], cwd=work, check=True)
(work / ".replay-objects").mkdir()
subprocess.run(["lake", "env", "bash", "-eu", "-c", '''
export LEAN_PATH="$PWD/.replay-objects:${LEAN_PATH:-}"
while IFS= read -r module; do
    lean --trust=0 --root="$PWD" -j1 -o "$PWD/.replay-objects/$module.olean" "$module.lean"
done < replay-order.txt
'''], cwd=work, check=True)
print("Completed source replay; inspect the emitted axiom reports.")
