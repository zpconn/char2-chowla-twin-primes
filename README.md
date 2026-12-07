# Fixed-`q` Chowla and quantitative twin primes over `𝔽_q[T]` in characteristic 2

[![Fresh-runner verification](https://github.com/zpconn/char2-chowla-twin-primes/actions/workflows/verify.yml/badge.svg)](https://github.com/zpconn/char2-chowla-twin-primes/actions/runs/47886490534)

A Lean 4 proof of the fixed-`q` `k`-point Chowla conjecture and quantitative twin primes
conjecture over `𝔽_q[T]` for `q = 2^a` above explicit bounds (`q ≥ 2^19` for twin primes; see
[Main results](#main-results)), built on top of
[Mathlib](https://github.com/leanprover-community/mathlib4) and
[AxiomMath/Stacks](https://github.com/AxiomMath/Stacks).

## Background

Will Sawin and Mark Shusterman (*On the Chowla and twin primes conjectures over `𝔽_q[T]`*,
*Annals of Mathematics* **196** (2022), 457–506;
[arXiv:1808.04001](https://arxiv.org/abs/1808.04001)) proved fixed-`q` Chowla and quantitative
twin primes over `𝔽_q[T]` for `q = p^a` a sufficiently large power of an **odd** prime `p`, and
explicitly noted the characteristic-2 case (`p = 2`) as open in their Remark 1.10. The overarching
proof strategy is theirs.

Sawin and Shusterman use Pellet's formula, `μ(f) = (−1)^{deg f} χ(disc f)`, on fibers `r + s^p`:
adding a `p`-th power leaves `f′` unchanged, so `μ` becomes a quadratic character of a polynomial
in `s`. In characteristic 2 every element of `𝔽_q` is a square, so there is no quadratic
character. Instead we use Berlekamp's characteristic-2 analogue of Pellet's formula,
`μ(f) = (−1)^{deg f} ψ(β(f))` for squarefree `f`, with `β` Berlekamp's discriminant (Berlekamp
1976; used in the large-`q` characteristic-2 setting by Carmon 2015) and `ψ = (−1)^{Tr}`. Since
`β` depends only on `f` and its first three Hasse derivatives, on the four-power fibers
`r + w(T⁴)`, `μ` becomes an additive character of a rational function of `w`. This reduces Chowla
(and, after a Vaughan decomposition, twin primes) to character sums associated to wildly ramified
Artin–Schreier sheaves on complements of Vandermonde hyperplane arrangements, which we bound using
cohomology vanishing outside degrees `D` and `D + 1` (where `D` is the dimension), Swan-conductor
(Grothendieck–Ogg–Shafarevich) Betti bounds, and Deligne's Weil II.

The odd-`p` case was previously formalized in Lean by Axiom Math
([`AxiomMath/LeanEval-solutions`](https://github.com/AxiomMath/LeanEval-solutions)) against
`LeanEval`'s `theorem_1_1` and `theorem_1_3`. This repository proves the characteristic-2 case
(`p = 2`, `q = 2^a`) in Lean 4, reusing `LeanEval`'s §0 definitions (`‖f‖`, `primes`, `𝔖_q`) and
adapting characteristic-agnostic étale-cohomology bridge utilities from Axiom Math under
`lean/Lib/Etale/`.

## Main results

The public theorem statements are in [main.lean](main.lean), built on the shared definitions in
[lean/Statements.lean](lean/Statements.lean) (namespace `ChowlaAndTwinPrimeOverFqT`).

Notation: `q = 2^a`, `𝔽_q = GaloisField 2 a`, `ℳ_n = monicOfDegree 𝔽_q n` (monic polynomials of
degree `n`), `‖f‖ = |𝔽_q[T]/(f)| = q^(deg f)`, `primes 𝔽_q` (monic irreducibles), `μ`
(`UniqueFactorizationMonoid.moebius`), `Λ` (`vonMangoldt`), `𝔖_q(h)` (the Hardy–Littlewood
singular series), `X = q^n` (ranging over `Submonoid.powers q`), and

`π₂(q, n; h) = Set.ncard {f | ‖f‖ = X ∧ f ∈ primes 𝔽_q ∧ f + h ∈ primes 𝔽_q}`.

| Lean theorem | Exact statement |
|---|---|
| `chowla_char_two` | For `k ≥ 1` and `q = 2^a > 4 (2k)^(4k) / (2k - 1)^(4k - 2)`, there exists `δ = δ(k, q) > 0` (fixed **before** the shifts are chosen) such that for any pairwise distinct `h₁, …, h_k ∈ 𝔽_q[T]`, there exists `C = C(q, h₁, …, h_k) > 0` with `\|∑_{f ∈ ℳ_n} ∏_{i=1}^k μ(f + h_i)\| ≤ C q^((1 - δ) n)` for all `n > max deg h_i`. |
| `singularSeries_pos_char_two` | For `q = 2^a ≥ 2^19` and `h ≠ 0`, `𝔖_q(h) > 0`. |
| `twin_primes_char_two` | For `q = 2^a ≥ 2^19`, there exists `δ = δ(q) > 0` (fixed **before** `h`) such that for every `h ≠ 0`, there exists `C = C(q, h) > 0` with `\|∑_{f ∈ ℳ_n} Λ(f) Λ(f + h) - 𝔖_q(h) q^n\| ≤ C q^((1 - δ) n)` for all `n > deg h`. |
| `twin_primes_count_char_two` | For `q = 2^a ≥ 2^19`, there exists `ε = ε(q) > 0` (fixed **before** `h`) such that for every `h ≠ 0`, `π₂(q, n; h) - 𝔖_q(h) X / (log_q X)^2 = O_{q,h}(X^(1 - ε))` as `X = q^n → ∞`. **Only the conclusion** syntactically matches LeanEval's `theorem_1_1` specialized to `p = 2` (checked by [lean/Control.lean](lean/Control.lean)); LeanEval's `theorem_1_1` itself assumes odd `p`. |
| `twin_primes_infinite_char_two` | For `q = 2^a ≥ 2^19` and `h ≠ 0`, there are infinitely many monic irreducible pairs `(P, P + h)`, and such a pair exists of every sufficiently large degree `n ≥ N`. |
| `𝔖_q_multipliable` | For any finite field `F` and nonzero `h ∈ F[T]`, the Euler product defining `𝔖_q(h)` is `Multipliable` (proving the infinite product genuinely converges rather than falling back to Lean's default `tprod` value `1` for divergent products). |

## Axioms, `sorry` status, and verification

* All **36 production proof modules** (`external.lean`, `main.lean`, `lean/Statements.lean`,
  `lean/Lib/**`, `lean/New/**`) contain **zero `sorry`**, **zero `admit`**, and **zero custom
  axioms**, depending solely on Lean's three standard axioms (`propext`, `Classical.choice`,
  `Quot.sound`).
* **Intentional `sorry` placeholders outside the proof:** Two non-proof verification files contain
  `sorry` on purpose for statement comparison: [lean/Control.lean](lean/Control.lean) (a
  non-default target containing LeanEval's `theorem_1_1` signature to check syntactic equality of
  the conclusion) and the isolated 5-Mathlib-import reference specification embedded inside
  [scripts/verify_proof.py](scripts/verify_proof.py).
* **Automated checks:**
  * [scripts/verify_proof.py](scripts/verify_proof.py) is a standalone verification script written
    for this repository that checks (1) pinned `lake-manifest.json` commits, 5-import isolation of
    `lean/Statements.lean`, emptiness of `external.lean`, and absence of forbidden tokens across
    all 36 proof modules; (2) `lean/Control.lean`, strict kernel `Expr` & universe-parameter
    equality of all 6 public theorems against the isolated 5-Mathlib-import reference spec, and
    transitive axiom auditing via both `Lean.collectAxioms` and a direct uncached kernel-environment
    body walk (`347,624` reachable constants); and (3) per-module `leanchecker -v` replay across
    all 36 proof modules.
  * [.github/workflows/verify.yml](.github/workflows/verify.yml) runs these checks on a fresh
    GitHub Actions `ubuntu-latest` runner (downloading prebuilt Mathlib and `AxiomMath/Stacks`
    `.olean` caches rather than recompiling upstream dependencies from scratch).
  * Locally, the full transitive `lean4export` proof cone of all 6 public theorems (down to
    `Init`, 3 axioms) also passed external Rust kernel replay via `nanoda_bin`.

## Repository layout

* [lean/Statements.lean](lean/Statements.lean): §0 LeanEval verbatim definitions (`‖f‖`, `primes`, `𝔖_q`; imports strictly 5 Mathlib modules), §1 definitions (`monicOfDegree`, `vonMangoldt`, `chowlaThreshold`), and §3 checked lemmas.
* [external.lean](external.lean): empty sentinel (declares zero axioms or definitions).
* [main.lean](main.lean): public theorems in `ChowlaAndTwinPrimeOverFqT`.
* [lean/Control.lean](lean/Control.lean): non-default syntactic conclusion check against LeanEval's `theorem_1_1` (at `p = 2`) and `#print axioms` audit.
* `lean/Lib/Etale/`: characteristic-agnostic `Stacks` étale-cohomology bridge utilities adapted from `AxiomMath/LeanEval-solutions`.
* `lean/New/`: new characteristic-2 proof modules (`Algebra/`, `Chowla/`, `Cohomology/`, `TwinPrimes/`).
* `scripts/`: selective `Stacks` Lake artifact cache helper ([scripts/fetch_stacks_cache.py](scripts/fetch_stacks_cache.py)) and standalone verification script ([scripts/verify_proof.py](scripts/verify_proof.py)).
* [formalization.yaml](formalization.yaml): machine-readable provenance, axiom, and review metadata (following the `AxiomMath/Stacks` convention).

## Authorship and provenance

* **Author:** Zach Conn (`zpconn`, `zpconn@gmail.com`).
* **How the proof was produced:** Based on research artifacts produced across months of
  brainstorming with the help of Claude, Astra, and Neon, with the final Lean proof written
  entirely by Neon.

## Building and verifying

With [elan](https://github.com/leanprover/elan) installed (Lean `v4.35.0`, Mathlib `56a0058`,
`AxiomMath/Stacks` `c496df0`), **see [.github/workflows/verify.yml](.github/workflows/verify.yml)
for the exact working build recipe**.

A plain `lake build` on a typical laptop can run out of memory or hit the default stack limit:
the three heaviest modules (`New.Cohomology.CurveLefschetz`, `New.Cohomology.CurveGOS`,
`New.Cohomology.MDSVanishing`) peak high in memory and should be built one at a time after their
prerequisites, the stack limit should be raised (`ulimit -s 65536`), and running `leanchecker` on
`New.Cohomology.MDSVanishing` peaks near ~20 GiB RSS (so CI adds swap on top of the public
runner's 15 GiB RAM to reach ~30 GiB total virtual memory and allows up to ~6 hours).

Staged commands (matching [.github/workflows/verify.yml](.github/workflows/verify.yml)):

```bash
lake exe cache get
python3 scripts/fetch_stacks_cache.py --restore
ulimit -s 65536
lake build New.Cohomology.ArtinSchreierBridge New.Cohomology.DirichletAP New.Cohomology.SwanAlgebra New.Cohomology.BrauerLift New.Cohomology.DerivedTruncation New.Cohomology.HyperplaneArrangement New.Chowla.Assembly New.TwinPrimes.LargePrimeMeasure
lake build New.Cohomology.CurveLefschetz
lake build New.Cohomology.CurveGOS
lake build New.Cohomology.MDSVanishing
lake build
lake build Control
python3 scripts/verify_proof.py --static --statement-check --leanchecker --workers 1
```

Observed timings on the public GitHub Actions `ubuntu-latest` runner (**4 vCPUs, 15 GiB RAM,
145 GB disk, ~30 GiB virtual memory with swap**; verified tag `v1.0.0`,
[run `47886490534`](https://github.com/zpconn/char2-chowla-twin-primes/actions/runs/47886490534),
**1h 53m 33s** end-to-end):
* Static trust-boundary & forbidden-token audit: `7 s`
* Runner disk cleanup, checkout, & `elan` (`v4.35.0`): `2m 10s`
* Mathlib `.olean` cache fetch: `1m 38s`
* `AxiomMath/Stacks` selective `.olean` cache restore (`30,544` jobs): `31m 40s`
* Staged `lake build` (all 36 proof modules + `Control`): `37m 57s`
* `scripts/verify_proof.py --statement-check` (`Control`, 6/6 kernel `Expr` matches, 14/14 axiom checks, 347,624-constant walk): `6m 29s`
* `scripts/verify_proof.py --leanchecker --workers 1` (`36/36` proof modules sequentially): `33m 37s` (~13 min locally in parallel)

## References

* E. R. Berlekamp, *An analog to the discriminant over fields of characteristic two*, *Journal of Algebra* **38** (1976), 315–317; [doi:10.1016/0021-8693(76)90222-2](https://doi.org/10.1016/0021-8693(76)90222-2).
* D. Carmon, *The autocorrelation of the Möbius function and Chowla's conjecture for the rational function field in characteristic 2*, *Phil. Trans. R. Soc. A* **373** (2015); [arXiv:1409.3694](https://arxiv.org/abs/1409.3694).
* W. Sawin and M. Shusterman, *On the Chowla and twin primes conjectures over `𝔽_q[T]`*, *Annals of Mathematics* **196** (2022), 457–506; [arXiv:1808.04001](https://arxiv.org/abs/1808.04001).

## License

Apache 2.0. See [LICENSE](LICENSE) and [NOTICE](NOTICE).
