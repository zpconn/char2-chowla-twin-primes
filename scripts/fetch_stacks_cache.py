#!/usr/bin/env python3
"""Fetch Stacks revision mappings and selectively restore imported Stacks .olean artifacts."""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
import resource
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
SCRIPTS = Path(__file__).resolve().parent
STACKS_ENDPOINT = "https://stacks-cache.axiommath.workers.dev/lake"
STACKS_ROOTS = ("Stacks", "StacksCore", "StacksFrontier")
IMPORT_RE = re.compile(r"^\s*(?:public\s+|private\s+)?import\s+([A-Za-z0-9_.']+)", re.MULTILINE)


def stacks_rev() -> str:
    manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    for pkg in manifest["packages"]:
        if pkg["name"].strip("«»") == "Stacks":
            return pkg["rev"]
    raise RuntimeError("Stacks package not found in lake-manifest.json")


def ensure_lake_config() -> Path:
    cfg = ROOT / ".lake" / "stacks-cache.toml"
    cfg.parent.mkdir(parents=True, exist_ok=True)
    cfg.write_text(
        '[[cache.service]]\n'
        'name = "stacks-public"\n'
        'kind = "s3"\n'
        f'artifactEndpoint = {json.dumps(STACKS_ENDPOINT + "/artifacts")}\n'
        f'revisionEndpoint = {json.dumps(STACKS_ENDPOINT + "/revisions")}\n',
        encoding="utf-8",
    )
    return cfg


def imported_stacks_modules() -> list[str]:
    mods: set[str] = set()
    for p in list(ROOT.glob("*.lean")) + list((ROOT / "lean").rglob("*.lean")):
        text = p.read_text(encoding="utf-8", errors="ignore")
        for m in IMPORT_RE.finditer(text):
            mod = m.group(1)
            head = mod.split(".", 1)[0]
            if head in STACKS_ROOTS:
                mods.add(mod)
    return sorted(mods)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--restore", action="store_true", help="Restore imported Stacks modules via lake --no-build")
    parser.add_argument("modules", nargs="*", help="Explicit Stacks module names to restore")
    args = parser.parse_args()

    curl_helper = SCRIPTS / "lake_cache_curl.py"
    curl_helper.chmod(0o755)
    cfg = ensure_lake_config()
    env = dict(
        os.environ,
        LAKE_CONFIG=str(cfg),
        LAKE_ARTIFACT_CACHE="true",
        LAKE_RESTORE_ARTIFACTS="true",
        CURL=str(curl_helper),
    )

    rev = stacks_rev()
    print(f"Fetching Stacks cache mappings for {rev}...")
    subprocess.run(
        [
            "lake", "-v", "cache", "get",
            "--service", "stacks-public",
            "--repo", "AxiomMath/Stacks",
            "--package", "Stacks",
            "--rev", rev,
            "--mappings-only",
        ],
        cwd=ROOT,
        env=env,
        check=True,
    )

    targets = sorted(set(args.modules) | (set(imported_stacks_modules()) if args.restore else set()))
    if not targets:
        print("Mappings fetched. No Stacks modules requested for restoration.")
        return 0

    soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
    stack = 64 * 1024 * 1024
    if hard != resource.RLIM_INFINITY:
        stack = min(stack, hard)
    if soft != resource.RLIM_INFINITY and soft < stack:
        resource.setrlimit(resource.RLIMIT_STACK, (stack, hard))

    print(f"Restoring {len(targets)} Stacks module target(s) (and their transitive deps) via --no-build...")
    res = subprocess.run(
        ["lake", "-v", "--no-build", "build", *("+" + m for m in targets)],
        cwd=ROOT,
        env=env,
        check=False,
    )
    return res.returncode


if __name__ == "__main__":
    sys.exit(main())
