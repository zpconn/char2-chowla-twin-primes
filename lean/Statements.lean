import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.UniqueFactorizationDomain.Moebius

/-!
# Fixed-`q` Chowla and quantitative twin primes over `𝔽_q[T]` in characteristic 2

Shared definitions (§0–§1) and definition checks (§3). The public theorem declarations
of §2 live in `main.lean`, and the syntactic comparison against LeanEval's `theorem_1_1`
lives in `lean/Control.lean`.
-/

set_option autoImplicit false

namespace ChowlaAndTwinPrimeOverFqT

open Submonoid UniqueFactorizationMonoid

open scoped Asymptotics Polynomial

/-! ## §0. Definitions from LeanEval (verbatim)

From here to the definition of `𝔖_q`, the text is lines 29–105 of
`LeanEval/NumberTheory/ChowlaAndTwinPrimeOverFqT.lean` (leanprover/lean-eval, 063acb7), unchanged.
That file is `AnnalsChallenge/AnnalsOfMathematics/2022-196-2-ChowlaAndTwinPrimeOverFqT.lean`
(ImperialCollegeLondon/AnnalsChallenge, v1.0.0, e32eb14):
Copyright (c) 2026 Thomas Browning. Released under Apache 2.0 license. Authors: Thomas Browning. -/

variable {F : Type*} [Field F]

/-- `|F[T]/(f)| = |F| ^ deg(f)`; see Equation (1.1) in the paper. -/
theorem cardQuot_span_eq_pow_natDegree {f : F[X]} (hf : f ≠ 0) :
    (Ideal.span {f}).cardQuot = Nat.card F ^ f.natDegree := by
  have : FiniteDimensional F (F[X] ⧸ Ideal.span {f}) := (AdjoinRoot.powerBasis hf).finite
  rw [Submodule.cardQuot_apply, ← finrank_quotient_span_eq_natDegree]
  exact Module.natCard_eq_pow_finrank

variable [Finite F]

/-- `|F[T]/(f)|` defines a norm on `F[T]`; see Equation (1.1) in the paper. -/
noncomputable def ringNorm : RingNorm (F[X]) where
  toFun f := (Ideal.span {f}).cardQuot
  map_zero' := by simp
  add_le' f g := by
    norm_cast
    by_cases hf : f = 0
    · simp [hf]
    by_cases hg : g = 0
    · simp [hg]
    by_cases hfg : f + g = 0
    · simp [hfg]
    grw [cardQuot_span_eq_pow_natDegree hf, cardQuot_span_eq_pow_natDegree hg,
      cardQuot_span_eq_pow_natDegree hfg, Polynomial.natDegree_add_le f g, max_def]
    · split_ifs
      · apply self_le_add_left
      · apply self_le_add_right
    · exact Nat.card_pos
  neg' := by simp
  mul_le' f g := by
    norm_cast
    by_cases hf : f = 0
    · simp [hf]
    by_cases hg : g = 0
    · simp [hg]
    have hfg : f * g ≠ 0 := mul_ne_zero hf hg
    rw [cardQuot_span_eq_pow_natDegree hf, cardQuot_span_eq_pow_natDegree hg,
      cardQuot_span_eq_pow_natDegree hfg, Polynomial.natDegree_mul hf hg, pow_add]
  eq_zero_of_map_eq_zero' f hf := by
    contrapose! hf
    rw [cardQuot_span_eq_pow_natDegree hf, Nat.cast_ne_zero]
    exact pow_ne_zero _ Nat.card_pos.ne'

/-- The norm of `f ∈ F[T]` is defined to be `|F[T]/(f)|`; see Equation (1.1) in the paper. -/
noncomputable instance : NormedCommRing (F[X]) where
  __ := ringNorm.toNormedRing
  mul_comm := mul_comm

/-- The norm of `f ∈ F[T]` is defined to be `|F[T]/(f)|`; see Equation (1.1) in the paper. -/
theorem norm_eq_cardQuot (f : F[X]) : ‖f‖ = (Ideal.span {f}).cardQuot := by
  rfl

/-- The norm of a nonzero `f ∈ F[T]` is `|F| ^ deg(f)`; see Equation (1.1) in the paper. -/
theorem norm_eq_pow_natDegree {f : F[X]} (hf : f ≠ 0) : ‖f‖ = Nat.card F ^ f.natDegree := by
  rw [norm_eq_cardQuot, cardQuot_span_eq_pow_natDegree hf, Nat.cast_pow]

variable (F) in
/-- The primes of a polynomial ring are the monic irreducibles;
see the sentence after Equation (1.4) in the paper. -/
def primes : Set F[X] :=
  {P : F[X] | P.Monic ∧ Irreducible P}

/-- The norm on `F[T]` can be applied to the primes of `F[T]`. -/
noncomputable instance : Norm (primes F) where
  norm := fun ⟨P, _, _⟩ ↦ ‖P‖

open Classical in
/-- The real-valued indicator function associated to a predicate;
see Equation (1.4) in the paper. -/
noncomputable def indicator (pred : Prop) : ℝ := if pred then 1 else 0

open Classical in
/-- The Hardy-Littlewood constant associated to prime tuples of the form `{f, f + h}`;
see Equation (1.4) in the paper. -/
noncomputable def 𝔖_q (h : F[X]) : ℝ :=
  ∏' P : primes F, (1 - ‖P‖⁻¹ - ‖P‖⁻¹ * indicator (¬ (P : F[X]) ∣ h)) / (1 - ‖P‖⁻¹) ^ 2

/-! ## §1. The three new definitions -/

variable (F) in
/-- The set `ℳ_n` of monic polynomials of degree `n` in `F[T]`.
This is the predicate Mathlib uses for the same set in `Polynomial.monicEquivDegreeLT`. -/
def monicOfDegree (n : ℕ) : Set F[X] :=
  {f : F[X] | f.Monic ∧ f.natDegree = n}

open Classical in
/-- The polynomial von Mangoldt function: `Λ(f) = deg P` if `f = P ^ m` for a monic irreducible
`P` and an integer `m ≥ 1`, and `Λ(f) = 0` otherwise.
Such a `P` is unique when it exists; see `vonMangoldt_prime_pow`. -/
noncomputable def vonMangoldt (f : F[X]) : ℕ :=
  if hf : ∃ P ∈ primes F, ∃ m : ℕ, 1 ≤ m ∧ f = P ^ m then hf.choose.natDegree else 0

@[inherit_doc] local notation "Λ" => vonMangoldt

/-- The lower bound `4 (2k)^(4k) / (2k - 1)^(4k - 2)` on `q` in Part 1.
The exponent `4 * k - 2` is a subtraction of natural numbers, which is exact for `k ≥ 1`. -/
noncomputable def chowlaThreshold (k : ℕ) : ℝ :=
  4 * (2 * (k : ℝ)) ^ (4 * k) / (2 * (k : ℝ) - 1) ^ (4 * k - 2)

/-! ## §3. Checks on the definitions

Each declaration is a fact that has to hold if the definitions mean what the statement says. -/

section Checks

/-- `ℳ_n` is finite, so each `∑' f : monicOfDegree F n, _` in §2 is a finite sum. -/
theorem monicOfDegree_finite (n : ℕ) : (monicOfDegree F n).Finite := by
  have h₁ : Finite (Polynomial.degreeLT F n) :=
    Finite.of_equiv _ (Polynomial.degreeLTEquiv F n).symm.toEquiv
  have h₂ : Finite {p : F[X] // p.Monic ∧ p.natDegree = n} :=
    Finite.of_equiv _ (Polynomial.monicEquivDegreeLT n).symm
  exact Set.finite_coe_iff.mp h₂

omit [Finite F] in
/-- `Λ(P ^ m) = deg P` for a monic irreducible `P` and an integer `m ≥ 1`. -/
theorem vonMangoldt_prime_pow {P : F[X]} (hP : P ∈ primes F) {m : ℕ} (hm : 1 ≤ m) :
    Λ (P ^ m) = P.natDegree := by
  have h : ∃ Q ∈ primes F, ∃ l : ℕ, 1 ≤ l ∧ P ^ m = Q ^ l := ⟨P, hP, m, hm, rfl⟩
  obtain ⟨hQ, l, hl, hPQ⟩ := h.choose_spec
  have hdvd : h.choose ∣ P ^ m :=
    (dvd_pow_self h.choose (by omega)).trans (dvd_of_eq hPQ.symm)
  have hQP : h.choose = P :=
    Polynomial.eq_of_monic_of_associated hQ.1 hP.1
      (hQ.2.associated_of_dvd hP.2 (hQ.2.prime.dvd_of_dvd_pow hdvd))
  simp only [vonMangoldt, h, ↓reduceDIte]
  exact congrArg Polynomial.natDegree hQP

omit [Finite F] in
/-- `Λ(f) = 0` unless `f = P ^ m` for a monic irreducible `P` and an integer `m ≥ 1`. -/
theorem vonMangoldt_eq_zero {f : F[X]}
    (hf : ¬ ∃ P ∈ primes F, ∃ m : ℕ, 1 ≤ m ∧ f = P ^ m) : Λ f = 0 := by
  simp only [vonMangoldt, hf, ↓reduceDIte]

omit [Finite F] in
/-- `μ(f) = (-1) ^ r` if `f` is a product of `r` distinct monic irreducible polynomials. -/
theorem moebius_prod_primes (s : Finset (primes F)) :
    moebius (∏ P ∈ s, (P : F[X])) = (-1) ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert Q s hQ ih =>
    have hrel : IsRelPrime (Q : F[X]) (∏ P ∈ s, (P : F[X])) := by
      refine Q.2.2.isRelPrime_iff_not_dvd.mpr fun hdvd ↦ hQ ?_
      obtain ⟨P, hPs, hQP⟩ := Q.2.2.prime.exists_mem_finset_dvd hdvd
      have hEq : (Q : F[X]) = P :=
        Polynomial.eq_of_monic_of_associated Q.2.1 P.2.1 (Q.2.2.associated_of_dvd P.2.2 hQP)
      rwa [Subtype.ext hEq]
    rw [Finset.prod_insert hQ, Finset.card_insert_of_notMem hQ, pow_succ', hrel.moebius_mul, ih,
      Q.2.2.moebius_eq]

omit [Finite F] in
/-- `μ(f) = 0` if the monic polynomial `f` is not a product of distinct monic irreducible
polynomials. -/
theorem moebius_eq_zero_of_not_prod_primes {f : F[X]} (hf : f.Monic)
    (h : ¬ ∃ s : Finset (primes F), f = ∏ P ∈ s, (P : F[X])) : moebius f = 0 := by
  classical
  refine moebius_of_not_squarefree fun hsq ↦ h ?_
  have hnd : (normalizedFactors f).Nodup :=
    (squarefree_iff_nodup_normalizedFactors hf.ne_zero).mp hsq
  have hmem : ∀ x ∈ (normalizedFactors f).toFinset, x ∈ primes F := fun x hx ↦ by
    rw [Multiset.mem_toFinset] at hx
    refine ⟨?_, irreducible_of_normalized_factor x hx⟩
    rw [← normalize_normalized_factor x hx]
    exact Polynomial.monic_normalize (irreducible_of_normalized_factor x hx).ne_zero
  refine ⟨(normalizedFactors f).toFinset.subtype (· ∈ primes F), ?_⟩
  rw [Finset.prod_subtype_eq_prod_filter (fun x ↦ x), Finset.filter_true_of_mem hmem,
    Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnd,
    Multiset.map_id', prod_normalizedFactors_eq hf.ne_zero, hf.normalize_eq_self]

/-- The Euler factor of `𝔖_q` at a prime `P ∣ h` of norm `x = |P| > 1` is `|P| / (|P| - 1)`. -/
theorem eulerFactor_of_dvd {x : ℝ} (hx : 1 < x) {pred : Prop} (h : ¬ pred) :
    (1 - x⁻¹ - x⁻¹ * indicator pred) / (1 - x⁻¹) ^ 2 = x / (x - 1) := by
  have h0 : x ≠ 0 := (zero_lt_one.trans hx).ne'
  have hxy : x * x⁻¹ = 1 := mul_inv_cancel₀ h0
  have h1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx.ne'
  have hy : 1 - x⁻¹ ≠ 0 := by
    intro hy
    have hinv : x⁻¹ = 1 := by linarith
    rw [hinv, mul_one] at hxy
    linarith
  simp only [indicator, h, ↓reduceIte]
  rw [div_eq_div_iff (pow_ne_zero 2 hy) h1]
  linear_combination (1 - x⁻¹) * hxy

/-- The Euler factor of `𝔖_q` at a prime `P ∤ h` of norm `x = |P| > 1` is
`1 - 1 / (|P| - 1) ^ 2`. -/
theorem eulerFactor_of_not_dvd {x : ℝ} (hx : 1 < x) {pred : Prop} (h : pred) :
    (1 - x⁻¹ - x⁻¹ * indicator pred) / (1 - x⁻¹) ^ 2 = 1 - 1 / (x - 1) ^ 2 := by
  have h0 : x ≠ 0 := (zero_lt_one.trans hx).ne'
  have hxy : x * x⁻¹ = 1 := mul_inv_cancel₀ h0
  have h1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx.ne'
  have hw : (x - 1) * (x - 1)⁻¹ = 1 := mul_inv_cancel₀ h1
  have hy : 1 - x⁻¹ ≠ 0 := by
    intro hy
    have hinv : x⁻¹ = 1 := by linarith
    rw [hinv, mul_one] at hxy
    linarith
  simp only [indicator, h, ↓reduceIte]
  rw [one_div, ← inv_pow, div_eq_iff (pow_ne_zero 2 hy)]
  linear_combination
    ((x - 1)⁻¹ * (1 - x⁻¹) + x⁻¹) * (x⁻¹ * hw - (x - 1)⁻¹ * hxy)

/-- A prime `P` of `F[T]` has norm `|P| > 1`. -/
theorem one_lt_norm_primes (P : primes F) : 1 < ‖P‖ := by
  obtain ⟨P, hmonic, hirr⟩ := P
  change 1 < ‖P‖
  rw [norm_eq_pow_natDegree hmonic.ne_zero]
  have hcard : (1 : ℝ) < Nat.card F := by exact_mod_cast Finite.one_lt_card
  exact one_lt_pow₀ hcard hirr.natDegree_pos.ne'

open Classical in
/-- `𝔖_q(h)` in the form written in Part 2: the factor at `P` is `|P| / (|P| - 1)` if `P ∣ h` and
`1 - 1 / (|P| - 1) ^ 2` if `P ∤ h`. For `h ≠ 0` only finitely many `P` divide `h`, so this is
`∏_{P ∣ h} |P| / (|P| - 1) * ∏_{P ∤ h} (1 - 1 / (|P| - 1) ^ 2)`. -/
theorem 𝔖_q_eq (h : F[X]) :
    𝔖_q h =
      ∏' P : primes F, if (P : F[X]) ∣ h then ‖P‖ / (‖P‖ - 1) else 1 - 1 / (‖P‖ - 1) ^ 2 := by
  unfold 𝔖_q
  refine tprod_congr fun P ↦ ?_
  have hP : 1 < ‖P‖ := one_lt_norm_primes P
  split_ifs with hdvd
  · exact eulerFactor_of_dvd hP (not_not.mpr hdvd)
  · exact eulerFactor_of_not_dvd hP hdvd

-- For `k = 1, 2, 3, 4` the condition `q > chowlaThreshold k` on `q = 2 ^ a` is `q ≥ 2 ^ 7`,
-- `q ≥ 2 ^ 9`, `q ≥ 2 ^ 10`, `q ≥ 2 ^ 11` respectively.
example : chowlaThreshold 1 = 2 ^ 6 := by norm_num [chowlaThreshold]
example : 2 ^ 8 < chowlaThreshold 2 ∧ chowlaThreshold 2 < 2 ^ 9 := by norm_num [chowlaThreshold]
example : 2 ^ 9 < chowlaThreshold 3 ∧ chowlaThreshold 3 < 2 ^ 10 := by norm_num [chowlaThreshold]
example : 2 ^ 10 < chowlaThreshold 4 ∧ chowlaThreshold 4 < 2 ^ 11 := by norm_num [chowlaThreshold]

end Checks

end ChowlaAndTwinPrimeOverFqT
