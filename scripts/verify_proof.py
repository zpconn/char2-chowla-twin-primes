#!/usr/bin/env python3
"""Standalone verification harness for char2-chowla-twin-primes.

Supports three composable stages:
  --static           Trust-boundary, manifest, import, and forbidden-token audit.
  --statement-check  Control check + strict structural kernel Expr equality against
                     a standalone 5-Mathlib-import specification + transitive axiom audit.
  --leanchecker      Run `leanchecker -v` across all production repo modules.
"""
from __future__ import annotations

import argparse
import concurrent.futures
import glob
import json
import os
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

EXPECTED_MATHLIB_REV = "56a005855ea17e0b0958f73ec801ae140b0a1679"
EXPECTED_STACKS_REV = "c496df0d9beea9deaeabcea8492605f9a0a2313b"
EXPECTED_STATEMENTS_IMPORTS = [
    "Mathlib.Analysis.Normed.Unbundled.RingSeminorm",
    "Mathlib.Analysis.SpecialFunctions.Log.Base",
    "Mathlib.FieldTheory.Finite.GaloisField",
    "Mathlib.RingTheory.Ideal.Norm.AbsNorm",
    "Mathlib.RingTheory.UniqueFactorizationDomain.Moebius",
]
PERMITTED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
TARGET_THEOREMS = [
    "ChowlaAndTwinPrimeOverFqT.chowla_char_two",
    "ChowlaAndTwinPrimeOverFqT.singularSeries_pos_char_two",
    "ChowlaAndTwinPrimeOverFqT.twin_primes_char_two",
    "ChowlaAndTwinPrimeOverFqT.twin_primes_count_char_two",
    "ChowlaAndTwinPrimeOverFqT.twin_primes_infinite_char_two",
    "ChowlaAndTwinPrimeOverFqT.𝔖_q_multipliable",
]
STATEMENT_CHECKS = [
    "ChowlaAndTwinPrimeOverFqT.𝔖_q_eq",
    "ChowlaAndTwinPrimeOverFqT.moebius_prod_primes",
    "ChowlaAndTwinPrimeOverFqT.moebius_eq_zero_of_not_prod_primes",
    "ChowlaAndTwinPrimeOverFqT.vonMangoldt_prime_pow",
    "ChowlaAndTwinPrimeOverFqT.vonMangoldt_eq_zero",
    "ChowlaAndTwinPrimeOverFqT.monicOfDegree_finite",
    "ChowlaAndTwinPrimeOverFqT.eulerFactor_of_dvd",
    "ChowlaAndTwinPrimeOverFqT.eulerFactor_of_not_dvd",
]

FORBIDDEN_RE = re.compile(
    r"\b(?:sorry|admit|axiom|sorryAx|native_decide|unsafe|implemented_by|extern)\b"
)

CHALLENGE_SPEC_SRC = """import Statements

set_option autoImplicit false

namespace ChowlaAndTwinPrimeOverFqT

open Submonoid UniqueFactorizationMonoid
open scoped Asymptotics Polynomial

@[inherit_doc] local notation "Λ" => vonMangoldt

section Statements

variable {a : ℕ}
local notation "q" => (2 : ℕ) ^ a
local notation "𝔽_q" => GaloisField 2 a

theorem chowla_char_two (k : ℕ) (hk : k ≥ 1) (hq : (q : ℝ) > chowlaThreshold k) :
    ∃ δ > (0 : ℝ),
      ∀ h : Fin k → 𝔽_q[X], Function.Injective h →
        ∃ C > (0 : ℝ),
          ∀ n : ℕ, (∀ i, (h i).degree < n) →
            |((∑' f : monicOfDegree 𝔽_q n, ∏ i, moebius (f + h i) : ℤ) : ℝ)| ≤
              C * (q : ℝ) ^ ((1 - δ) * n) :=
  sorry

theorem singularSeries_pos_char_two (hq : q ≥ 2 ^ 19) (h : 𝔽_q[X]) (hh : h ≠ 0) : 𝔖_q h > 0 :=
  sorry

theorem twin_primes_char_two (hq : q ≥ 2 ^ 19) :
    ∃ δ > (0 : ℝ),
      ∀ h : 𝔽_q[X], h ≠ 0 →
        ∃ C > (0 : ℝ),
          ∀ n : ℕ, h.degree < n →
            |(∑' f : monicOfDegree 𝔽_q n, (Λ (f : 𝔽_q[X]) : ℝ) * (Λ (f + h : 𝔽_q[X]) : ℝ)) -
                𝔖_q h * (q : ℝ) ^ n| ≤
              C * (q : ℝ) ^ ((1 - δ) * n) :=
  sorry

theorem twin_primes_count_char_two (hq : q ≥ 2 ^ 19) :
    ∃ ε > (0 : ℝ),
      ∀ h ≠ 0, (fun X : powers q ↦ Set.ncard {f | ‖f‖ = X ∧ f ∈ primes 𝔽_q ∧ f + h ∈ primes 𝔽_q} -
        𝔖_q h * X / (Real.logb q X) ^ 2) =O[Filter.atTop] (fun X : powers q ↦ (X : ℝ) ^ (1 - ε)) :=
  sorry

theorem twin_primes_infinite_char_two (hq : q ≥ 2 ^ 19) (h : 𝔽_q[X]) (hh : h ≠ 0) :
    {P : 𝔽_q[X] | P ∈ primes 𝔽_q ∧ P + h ∈ primes 𝔽_q}.Infinite ∧
      ∃ N : ℕ, ∀ n ≥ N, ∃ P : 𝔽_q[X], P.natDegree = n ∧ P ∈ primes 𝔽_q ∧ P + h ∈ primes 𝔽_q :=
  sorry

end Statements

section Checks

variable {F : Type*} [Field F] [Finite F]

theorem 𝔖_q_multipliable {h : F[X]} (hh : h ≠ 0) :
    Multipliable fun P : primes F ↦
      (1 - ‖P‖⁻¹ - ‖P‖⁻¹ * indicator (¬ (P : F[X]) ∣ h)) / (1 - ‖P‖⁻¹) ^ 2 :=
  sorry

end Checks

end ChowlaAndTwinPrimeOverFqT
"""


def strip_lean_comments(text: str) -> str:
    """Strip nested Lean block comments `/- ... -/` and line comments `-- ...`."""
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    in_str = False
    while i < n:
        if depth == 0 and not in_str and text[i : i + 2] == "--":
            while i < n and text[i] != "\n":
                i += 1
            continue
        if not in_str and text[i : i + 2] == "/-":
            depth += 1
            i += 2
            continue
        if depth > 0 and text[i : i + 2] == "-/":
            depth -= 1
            i += 2
            continue
        if depth == 0:
            ch = text[i]
            if ch == '"' and (i == 0 or text[i - 1] != "\\"):
                in_str = not in_str
            out.append(ch)
        i += 1
    return "".join(out)


def discover_production_files() -> list[Path]:
    files = [
        ROOT / "external.lean",
        ROOT / "main.lean",
        ROOT / "lean" / "Statements.lean",
    ]
    for sub in ("Lib", "New"):
        files.extend(sorted((ROOT / "lean" / sub).rglob("*.lean")))
    return files


def discover_production_modules() -> list[str]:
    mods = ["external", "Statements", "main"]
    for sub in ("Lib", "New"):
        for p in sorted((ROOT / "lean" / sub).rglob("*.lean")):
            rel = p.relative_to(ROOT / "lean").with_suffix("")
            mods.append(".".join(rel.parts))
    return sorted(set(mods))


def run_static_audit() -> None:
    print("=== [1/3] Static trust-boundary & forbidden-token audit ===", flush=True)

    # 1. Verify pinned upstream dependencies in lake-manifest.json
    manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    pkgs = {p["name"].strip("«»"): p for p in manifest["packages"]}
    assert pkgs["mathlib"]["url"] == "https://github.com/leanprover-community/mathlib4.git", pkgs["mathlib"]
    assert pkgs["mathlib"]["rev"] == EXPECTED_MATHLIB_REV, pkgs["mathlib"]
    assert pkgs["Stacks"]["url"] == "https://github.com/AxiomMath/Stacks.git", pkgs["Stacks"]
    assert pkgs["Stacks"]["rev"] == EXPECTED_STACKS_REV, pkgs["Stacks"]
    print(f"  OK: lake-manifest.json pins upstream mathlib ({EXPECTED_MATHLIB_REV[:8]}) and Stacks ({EXPECTED_STACKS_REV[:8]})")

    # 2. Verify lean/Statements.lean imports only the 5 minimal Mathlib modules
    st_text = strip_lean_comments((ROOT / "lean" / "Statements.lean").read_text(encoding="utf-8"))
    st_imports = re.findall(r"(?m)^\s*import\s+([\w.]+)", st_text)
    assert st_imports == EXPECTED_STATEMENTS_IMPORTS, (
        f"Unexpected imports in lean/Statements.lean: {st_imports}"
    )
    print(f"  OK: lean/Statements.lean imports strictly the 5 minimal Mathlib modules")

    # 3. Verify external.lean is empty of declarations
    ext_code = strip_lean_comments((ROOT / "external.lean").read_text(encoding="utf-8"))
    for kw in ("axiom", "constant", "opaque", "def", "theorem", "lemma"):
        assert not re.search(rf"\b{kw}\b", ext_code), f"Unexpected `{kw}` in external.lean"
    print("  OK: external.lean declares zero axioms/definitions")

    # 4. Forbidden-token scan across all production Lean files
    prod_files = discover_production_files()
    hits = []
    total_lines = 0
    for p in prod_files:
        raw = p.read_text(encoding="utf-8")
        total_lines += len(raw.splitlines())
        clean = strip_lean_comments(raw)
        found = sorted(set(FORBIDDEN_RE.findall(clean)))
        if found:
            hits.append((str(p.relative_to(ROOT)), found))
    assert not hits, f"Forbidden tokens found in production Lean code: {hits}"
    print(f"  OK: {len(prod_files)} production Lean files ({total_lines:,} lines) contain zero forbidden tokens")


def run_statement_and_axiom_check() -> None:
    print("=== [2/3] Control check, strict kernel Expr equality, & transitive axiom audit ===", flush=True)

    # 1. Run `lake build Control` and verify LeanEval theorem_1_1 syntactic equality
    res_ctrl = subprocess.run(
        ["lake", "build", "Control"],
        cwd=ROOT,
        capture_output=True,
        text=True,
    )
    ctrl_out = res_ctrl.stdout + "\n" + res_ctrl.stderr
    if res_ctrl.returncode != 0:
        print(ctrl_out, file=sys.stderr)
        raise RuntimeError(f"`lake build Control` failed with exit code {res_ctrl.returncode}")
    if "CONTROL: types are syntactically equal" not in ctrl_out:
        # If Control was already cached and not replayed, run `lake env lean lean/Control.lean` directly.
        res_ctrl2 = subprocess.run(
            ["lake", "env", "lean", "lean/Control.lean"],
            cwd=ROOT,
            capture_output=True,
            text=True,
        )
        ctrl_out = res_ctrl2.stdout + "\n" + res_ctrl2.stderr
        if res_ctrl2.returncode != 0 or "CONTROL: types are syntactically equal" not in ctrl_out:
            print(ctrl_out, file=sys.stderr)
            raise RuntimeError("Control syntactic equality check did not report match")
    print("  OK: Control confirms syntactic Expr equality of twin_primes_count_char_two with LeanEval theorem_1_1")

    # 2. Compile isolated 5-Mathlib-import ChallengeSpec into a temp olean and compare
    #    kernel Expr equality + universe params + transitive CollectAxioms inside Lean.
    with tempfile.TemporaryDirectory(prefix="char2-stmt-check-") as tmp:
        tmp_dir = Path(tmp)
        chal_lean = tmp_dir / "ChallengeSpec.lean"
        chal_olean = tmp_dir / "ChallengeSpec.olean"
        chal_lean.write_text(CHALLENGE_SPEC_SRC, encoding="utf-8")

        res_compile = subprocess.run(
            ["lake", "env", "lean", "-R", str(tmp_dir), str(chal_lean), "-o", str(chal_olean)],
            cwd=ROOT,
            capture_output=True,
            text=True,
        )
        if res_compile.returncode != 0:
            print(res_compile.stdout + res_compile.stderr, file=sys.stderr)
            raise RuntimeError("Failed to compile standalone ChallengeSpec.lean")

        # Extend LEAN_PATH with tmp_dir so Lean can import both ChallengeSpec and main cleanly
        lean_path_res = subprocess.run(
            ["lake", "env", "printenv", "LEAN_PATH"],
            cwd=ROOT,
            capture_output=True,
            text=True,
            check=True,
        )
        env = dict(os.environ)
        env["LEAN_PATH"] = f"{tmp_dir}:{lean_path_res.stdout.strip()}"

        target_list = ", ".join(f"`{t}" for t in TARGET_THEOREMS)
        check_list = ", ".join(f"`{t}" for t in STATEMENT_CHECKS)
        allowed_list = ", ".join(f"`{a}" for a in sorted(PERMITTED_AXIOMS))

        audit_lean = f"""import Lean
import Lean.Util.CollectAxioms

open Lean

partial def walkDirect (env : Kernel.Environment) (c : Name)
    (visited : NameSet) (axioms : NameSet) : NameSet × NameSet :=
  if visited.contains c then (visited, axioms)
  else
    let visited := visited.insert c
    let visitExpr (e : Expr) (st : NameSet × NameSet) : NameSet × NameSet :=
      e.getUsedConstants.foldl (fun (v, a) n => walkDirect env n v a) st
    match env.find? c with
    | some (.axiomInfo v) =>
        visitExpr v.type (visited, axioms.insert c)
    | some (.defnInfo v) =>
        visitExpr v.value (visitExpr v.type (visited, axioms))
    | some (.thmInfo v) =>
        visitExpr v.value (visitExpr v.type (visited, axioms))
    | some (.opaqueInfo v) =>
        visitExpr v.value (visitExpr v.type (visited, axioms))
    | some (.quotInfo _) => (visited, axioms)
    | some (.ctorInfo v) => visitExpr v.type (visited, axioms)
    | some (.recInfo v) => visitExpr v.type (visited, axioms)
    | some (.inductInfo v) =>
        let st := visitExpr v.type (visited, axioms)
        v.ctors.foldl (fun (v', a') n => walkDirect env n v' a') st
    | none => (visited, axioms)

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let chalEnv ← importModules #[{{ module := `ChallengeSpec }}] {{}}
  let solEnv  ← importModules #[{{ module := `main }}] {{}}
  let privEnv := solEnv.setExporting false
  let kernEnv := privEnv.checked.get

  let targets : List Name := [{target_list}]
  let extraChecks : List Name := [{check_list}]
  let permitted : List Name := [{allowed_list}]

  -- 1. Strict kernel Expr & universe-parameter equality against 5-Mathlib-import ChallengeSpec
  for nm in targets do
    let some cInfo := chalEnv.find? nm
      | throw <| IO.userError s!"Missing in ChallengeSpec: {{nm}}"
    let some sInfo := solEnv.find? nm
      | throw <| IO.userError s!"Missing in main: {{nm}}"
    match sInfo with
    | .thmInfo _ => pure ()
    | _ => throw <| IO.userError s!"Expected theorem in main, got non-theorem: {{nm}}"
    if sInfo.isUnsafe then
      throw <| IO.userError s!"Unsafe declaration in main: {{nm}}"
    if cInfo.levelParams != sInfo.levelParams then
      throw <| IO.userError s!"Universe parameter mismatch on {{nm}}: {{cInfo.levelParams}} vs {{sInfo.levelParams}}"
    if cInfo.type != sInfo.type then
      throw <| IO.userError s!"Kernel Expr mismatch on {{nm}}"
    IO.println s!"  EXPR MATCH: {{nm}}"

  -- 2. Transitive axiom audit via both Lean.collectAxioms and direct uncached body traversal
  let mut visited : NameSet := {{}}
  let mut directAxioms : NameSet := {{}}
  for nm in targets ++ extraChecks do
    let some sInfo := kernEnv.find? nm
      | throw <| IO.userError s!"Missing declaration in main: {{nm}}"
    match sInfo with
    | .thmInfo _ => pure ()
    | _ => throw <| IO.userError s!"Expected theorem for {{nm}}"
    let (axs, _) ← ((Lean.collectAxioms nm : CoreM (Array Name))).toIO
      {{ fileName := "<audit>", fileMap := FileMap.ofString "" }}
      {{ env := solEnv }}
    let bad := axs.filter fun ax => !permitted.contains ax
    if !bad.isEmpty then
      throw <| IO.userError s!"Unpermitted axioms in {{nm}}: {{bad.toList}}"
    let (v', a') := walkDirect kernEnv nm visited directAxioms
    visited := v'
    directAxioms := a'
    IO.println s!"  AXIOMS OK:  {{nm}} -> {{axs.toList}}"

  let directList := directAxioms.toArray.qsort Name.lt |>.toList
  let directBad := directList.filter fun ax => !permitted.contains ax
  if !directBad.isEmpty then
    throw <| IO.userError s!"Unpermitted axioms in direct body walk: {{directBad}}"
  if visited.size < 1000 then
    throw <| IO.userError s!"Direct walk visited suspiciously few constants ({{visited.size}})"
  IO.println s!"  DIRECT WALK OK: {{visited.size}} constants traversed, axioms = {{directList}}"
"""
        audit_file = tmp_dir / "Audit.lean"
        audit_file.write_text(audit_lean, encoding="utf-8")
        res_audit = subprocess.run(
            ["lake", "env", "lean", "--run", str(audit_file)],
            cwd=ROOT,
            env=env,
            capture_output=True,
            text=True,
        )
        print(res_audit.stdout, end="", flush=True)
        if res_audit.returncode != 0:
            print(res_audit.stderr, file=sys.stderr)
            raise RuntimeError(f"Kernel statement/axiom audit failed (rc={res_audit.returncode})")


def _check_one_module(mod: str, env: dict[str, str]) -> tuple[str, int, float, str]:
    t0 = time.monotonic()
    res = subprocess.run(
        ["leanchecker", "-v", mod],
        cwd=ROOT,
        env=env,
        capture_output=True,
        text=True,
    )
    dt = time.monotonic() - t0
    out = (res.stdout + res.stderr).strip()
    return mod, res.returncode, dt, out


def run_leanchecker(workers: int) -> None:
    print(f"=== [3/3] Targeted leanchecker replay across all production modules (workers={workers}) ===", flush=True)
    mods = discover_production_modules()
    env_res = subprocess.run(
        ["lake", "env", "env"],
        cwd=ROOT,
        capture_output=True,
        text=True,
        check=True,
    )
    env = dict(os.environ)
    for line in env_res.stdout.splitlines():
        if "=" in line:
            k, v = line.split("=", 1)
            env[k] = v

    failures = []
    t_all = time.monotonic()
    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as ex:
        for mod, rc, dt, out in ex.map(lambda m: _check_one_module(m, env), mods):
            status = "PASS" if rc == 0 else f"FAIL(rc={rc})"
            tail = out.splitlines()[-1] if out else ""
            print(f"  [{status}] {mod:42s} ({dt:6.2f}s) {tail}", flush=True)
            if rc != 0:
                failures.append((mod, rc, out))
    total_dt = time.monotonic() - t_all
    print(f"  Summary: {len(mods) - len(failures)}/{len(mods)} passed in {total_dt:.2f}s.", flush=True)
    if failures:
        for mod, rc, out in failures:
            print(f"\n--- FAILURE: {mod} (rc={rc}) ---\n{out}", file=sys.stderr, flush=True)
        raise RuntimeError(f"leanchecker failed on {len(failures)} module(s)")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--static", action="store_true", help="Run static trust-boundary & forbidden-token audit")
    parser.add_argument("--statement-check", action="store_true", help="Run Control + strict kernel Expr & axiom audit")
    parser.add_argument("--leanchecker", action="store_true", help="Run targeted leanchecker across all repo modules")
    parser.add_argument("--workers", type=int, default=1, help="Parallel workers for --leanchecker (default: 1)")
    args = parser.parse_args()

    run_all = not (args.static or args.statement_check or args.leanchecker)
    if run_all or args.static:
        run_static_audit()
    if run_all or args.statement_check:
        run_statement_and_axiom_check()
    if run_all or args.leanchecker:
        run_leanchecker(args.workers)
    print("ALL REQUESTED VERIFICATION CHECKS PASSED.", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
