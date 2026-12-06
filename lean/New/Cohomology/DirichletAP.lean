import Mathlib
import Statements
import Lib.Etale.AffineCompactification
import Lib.Etale.AffineInstances
import Lib.Etale.AffinePoints
import Lib.Etale.PadicComplexEmbedding
import Lib.Etale.SumBound
import StacksFrontier.AlgebraicGeometry.Curves.AffineLineBasicOpenCurve
import StacksFrontier.AlgebraicGeometry.Topologies.Etale.Existence
import StacksFrontier.AlgebraicGeometry.Topologies.SmallEtaleEssentiallySmall
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LAdicTraceFormulaFinal
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.WeilIIWeightBound
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricLAdicTraceFormulaPow
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationSheafFrobenius
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationSheafTracePow
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.DeligneConjectureConclusions
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CurveTopCohomologyCoinvariants
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CurveTraceCoreProof
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.FrobeniusElementDegree
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.SmoothAffineCurveCompactSupportZero
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleModuleDerivedFunctors
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.TorsorCharacter

/-!
# Dirichlet-AP Weil bound for squarefree polynomial moduli over `𝔽_q[T]`

This file proves the Riemann Hypothesis / Weil bound for nonprincipal multiplicative characters
modulo a squarefree monic polynomial `C ∈ F[T]` over any finite field `F`, together with its
orthogonality corollary for primes in arithmetic progressions `f ≡ h (mod a)` (both for
`IsCoprime a h` and for `¬ IsCoprime a h`).

## Main results

* `ChowlaAndTwinPrimeOverFqT.norm_sum_vonMangoldt_mulChar_le`:
  for squarefree monic `C ∈ F[T]` of degree `≥ 1` and nonprincipal `χ : MulChar (F[T]/(C)) ℂ`,
  `‖∑_{f ∈ ℳ_n} Λ(f) χ(f)‖ ≤ (deg C - 1) * |F|^(n/2)` for all `n ≥ 1`.
* `ChowlaAndTwinPrimeOverFqT.abs_sum_vonMangoldt_ap_sub_le`:
  for squarefree monic `a ∈ F[T]` with `IsCoprime a h` and `n ≥ 1`,
  `|∑_{f ∈ ℳ_n, a ∣ (f - h)} Λ(f) - |F|^n / φ(a)| ≤ (deg a) * |F|^(n/2)`.
* `ChowlaAndTwinPrimeOverFqT.sum_vonMangoldt_ap_of_not_isCoprime_le`:
  for monic `a ∈ F[T]` with `¬ IsCoprime a h` and `n ≥ 1`,
  `∑_{f ∈ ℳ_n, a ∣ (f - h)} Λ(f) ≤ min (deg a) n`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial UniqueFactorizationMonoid
open scoped BigOperators Classical Polynomial

/-! ## §1. Elementary Dirichlet `L`-polynomial, power sums, and root norm extraction -/

section ElementaryLPoly

variable {F : Type*} [Field F] [Fintype F]

/-- Abbreviation for the finite set `ℳ_n` of monic polynomials of degree `n` over `F`. -/
private noncomputable abbrev monicFinset (F : Type*) [Field F] [Finite F] (n : ℕ) :
    Finset F[X] :=
  (monicOfDegree_finite (F := F) n).toFinset

private lemma mem_monicFinset {n : ℕ} {f : F[X]} :
    f ∈ monicFinset F n ↔ f.Monic ∧ f.natDegree = n := by
  simp [monicFinset, monicOfDegree]

private lemma monicFinset_zero : monicFinset F 0 = {1} := by
  ext f
  rw [mem_monicFinset, Finset.mem_singleton]
  constructor
  · rintro ⟨hm, hd⟩
    exact Polynomial.eq_one_of_monic_natDegree_zero hm hd
  · rintro rfl
    exact ⟨Polynomial.monic_one, Polynomial.natDegree_one⟩

private lemma card_monicFinset (n : ℕ) : (monicFinset F n).card = Fintype.card F ^ n := by
  have h1 : (monicFinset F n).card = Nat.card {p : F[X] // p.Monic ∧ p.natDegree = n} := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ← Nat.card_coe_set_eq]
    rfl
  rw [h1, Nat.card_congr (Polynomial.monicEquivDegreeLT n),
    Nat.card_congr (Polynomial.degreeLTEquiv F n).toEquiv, Nat.card_fun, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Sum of a nonprincipal multiplicative character over a finite commutative ring vanishes. -/
private lemma sum_mulChar_eq_zero {R : Type*} [CommRing R] [Fintype R]
    {χ : MulChar R ℂ} (hχ : χ ≠ 1) : ∑ r : R, χ r = 0 := by
  have hne : ∃ u : Rˣ, χ u ≠ 1 := by
    by_contra hall
    push Not at hall
    apply hχ
    ext u
    simpa using hall u
  obtain ⟨u₀, hu₀⟩ := hne
  have hsum_u : ∑ r : R, χ r = ∑ u : Rˣ, χ u := by
    rw [← Finset.sum_filter_of_ne (p := fun r : R => IsUnit r) (fun r _ hr => by
      by_contra hnu; exact hr (χ.map_nonunit hnu))]
    symm
    refine Finset.sum_bij (fun u _ => (u : R))
      (fun u _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩)
      (fun _ _ _ _ h => Units.ext h)
      (fun r hr => by
        obtain ⟨u, rfl⟩ := (Finset.mem_filter.mp hr).2
        exact ⟨u, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  rw [hsum_u]
  have hshift : χ u₀ * ∑ u : Rˣ, χ u = ∑ u : Rˣ, χ u := by
    rw [Finset.mul_sum]
    refine Finset.sum_equiv (Equiv.mulLeft u₀) (fun _ => by simp) (fun u _ => ?_)
    simp [← map_mul]
  have h0 : (χ u₀ - 1) * ∑ u : Rˣ, χ u = 0 := by
    linear_combination hshift
  exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hu₀)

/-- For `d ≥ deg C` and nonprincipal `χ` mod monic `C`, `∑_{f ∈ ℳ_d} χ(f) = 0`. -/
private lemma sum_monicFinset_mulChar_eq_zero_of_ge {C : F[X]} (hC : C.Monic)
    {χ : MulChar (F[X] ⧸ Ideal.span {C}) ℂ} (hχ : χ ≠ 1) {d : ℕ} (hd : C.natDegree ≤ d) :
    ∑ f ∈ monicFinset F d, χ (Ideal.Quotient.mk (Ideal.span {C}) f) = 0 := by
  let m := C.natDegree
  let hquot_equiv : Polynomial.degreeLT F m ≃ (F[X] ⧸ Ideal.span {C}) := by
    refine Equiv.ofBijective
      (fun r : Polynomial.degreeLT F m => Ideal.Quotient.mk (Ideal.span {C}) r.1) ⟨?_, ?_⟩
    · intro r₁ r₂ heq
      apply Subtype.ext
      have hsub : r₁.1 - r₂.1 ∈ Ideal.span {C} := Ideal.Quotient.eq.mp heq
      rw [Ideal.mem_span_singleton] at hsub
      obtain ⟨q, hq⟩ := hsub
      by_contra hne
      have hne0 : r₁.1 - r₂.1 ≠ 0 := sub_ne_zero.mpr hne
      have hq0 : q ≠ 0 := fun h0 => hne0 (by simp [hq, h0])
      have hdeg_lt : (r₁.1 - r₂.1).degree < m :=
        lt_of_le_of_lt (Polynomial.degree_sub_le _ _)
          (max_lt (Polynomial.mem_degreeLT.mp r₁.2) (Polynomial.mem_degreeLT.mp r₂.2))
      have hdeg_ge : (m : WithBot ℕ) ≤ (r₁.1 - r₂.1).degree := by
        rw [hq, Polynomial.degree_mul, Polynomial.degree_eq_natDegree hC.ne_zero]
        have hqdeg : (0 : WithBot ℕ) ≤ q.degree := Polynomial.zero_le_degree_iff.mpr hq0
        calc (m : WithBot ℕ) = (m : WithBot ℕ) + 0 := (add_zero _).symm
          _ ≤ (m : WithBot ℕ) + q.degree := add_le_add_right hqdeg _
      exact not_lt_of_ge hdeg_ge hdeg_lt
    · intro x
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
      refine ⟨⟨f %ₘ C, Polynomial.mem_degreeLT.mpr ?_⟩, ?_⟩
      · calc (f %ₘ C).degree < C.degree := Polynomial.degree_modByMonic_lt f hC
          _ = m := Polynomial.degree_eq_natDegree hC.ne_zero
      · symm
        rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
        exact ⟨f /ₘ C, by
          have := Polynomial.modByMonic_add_div f C
          linear_combination -this⟩
  let e : monicFinset F (d - m) × Polynomial.degreeLT F m → F[X] :=
    fun p => C * p.1.1 + p.2.1
  have he_mem : ∀ p : monicFinset F (d - m) × Polynomial.degreeLT F m,
      e p ∈ monicFinset F d := by
    rintro ⟨⟨q, hq⟩, ⟨r, hr⟩⟩
    rw [mem_monicFinset] at hq ⊢
    have hCq_monic : (C * q).Monic := hC.mul hq.1
    have hCq_deg : (C * q).natDegree = d := by
      rw [Polynomial.natDegree_mul hC.ne_zero hq.1.ne_zero, hq.2]
      omega
    have hr_lt : r.degree < (C * q).degree := by
      rw [Polynomial.degree_eq_natDegree hCq_monic.ne_zero, hCq_deg]
      exact lt_of_lt_of_le (Polynomial.mem_degreeLT.mp hr) (WithBot.coe_le_coe.mpr hd)
    refine ⟨?_, ?_⟩
    · rw [show e (⟨q, mem_monicFinset.mpr hq⟩, ⟨r, hr⟩) = C * q + r from rfl]
      exact hCq_monic.add_of_left hr_lt
    · rw [show e (⟨q, mem_monicFinset.mpr hq⟩, ⟨r, hr⟩) = C * q + r from rfl,
        Polynomial.natDegree_add_eq_left_of_degree_lt hr_lt, hCq_deg]
  let : Fintype (Polynomial.degreeLT F m) :=
    Fintype.ofEquiv _ (Polynomial.degreeLTEquiv F m).symm.toEquiv
  let : Fintype (F[X] ⧸ Ideal.span {C}) := Fintype.ofEquiv _ hquot_equiv
  have hsum : ∑ f ∈ monicFinset F d, χ (Ideal.Quotient.mk (Ideal.span {C}) f) =
      ∑ p : monicFinset F (d - m) × Polynomial.degreeLT F m,
        χ (Ideal.Quotient.mk (Ideal.span {C}) (e p)) := by
    symm
    refine Finset.sum_bij (fun p _ => e p) (fun p _ => he_mem p) ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨⟨q₁, hq₁⟩, ⟨r₁, hr₁⟩⟩ _ ⟨⟨q₂, hq₂⟩, ⟨r₂, hr₂⟩⟩ _ heq
      have hheq : C * q₁ + r₁ = C * q₂ + r₂ := heq
      have hmod : (C * q₁ + r₁) %ₘ C = r₁ := by
        rw [Polynomial.add_modByMonic,
          (Polynomial.modByMonic_eq_zero_iff_dvd hC).mpr (dvd_mul_right C q₁), zero_add,
          Polynomial.modByMonic_eq_self_iff hC]
        rw [Polynomial.degree_eq_natDegree hC.ne_zero]
        exact Polynomial.mem_degreeLT.mp hr₁
      have hmod₂ : (C * q₂ + r₂) %ₘ C = r₂ := by
        rw [Polynomial.add_modByMonic,
          (Polynomial.modByMonic_eq_zero_iff_dvd hC).mpr (dvd_mul_right C q₂), zero_add,
          Polynomial.modByMonic_eq_self_iff hC]
        rw [Polynomial.degree_eq_natDegree hC.ne_zero]
        exact Polynomial.mem_degreeLT.mp hr₂
      have hr : r₁ = r₂ := by rw [← hmod, ← hmod₂, hheq]
      have hq : q₁ = q₂ := by
        have hCq : C * q₁ = C * q₂ := by linear_combination hheq - hr
        exact mul_left_cancel₀ hC.ne_zero hCq
      exact Prod.ext (Subtype.ext hq) (Subtype.ext hr)
    · intro f hf
      rw [mem_monicFinset] at hf
      let q := f /ₘ C
      let r := f %ₘ C
      have hfr : r + C * q = f := Polynomial.modByMonic_add_div f C
      have hr_deg : r.degree < m := by
        calc r.degree < C.degree := Polynomial.degree_modByMonic_lt f hC
          _ = m := Polynomial.degree_eq_natDegree hC.ne_zero
      have hCq_ne : C * q ≠ 0 := by
        intro h0
        rw [h0, add_zero] at hfr
        have : f.degree < d := by
          rw [← hfr]
          exact lt_of_lt_of_le hr_deg (WithBot.coe_le_coe.mpr hd)
        rw [Polynomial.degree_eq_natDegree hf.1.ne_zero, hf.2] at this
        exact lt_irrefl _ this
      have hq_ne : q ≠ 0 := right_ne_zero_of_mul hCq_ne
      have hCq_deg_eq : (C * q).degree = f.degree := by
        have hlt : r.degree < (C * q).degree := by
          rw [Polynomial.degree_mul, Polynomial.degree_eq_natDegree hC.ne_zero]
          have hq0 : (0 : WithBot ℕ) ≤ q.degree := Polynomial.zero_le_degree_iff.mpr hq_ne
          calc r.degree < (m : WithBot ℕ) := hr_deg
            _ = (m : WithBot ℕ) + 0 := (add_zero _).symm
            _ ≤ (m : WithBot ℕ) + q.degree := add_le_add_right hq0 _
        rw [← hfr, add_comm, Polynomial.degree_add_eq_left_of_degree_lt hlt]
      have hq_natDeg : q.natDegree = d - m := by
        have h1 : (C * q).natDegree = f.natDegree := by
          exact_mod_cast (by
            rw [← Polynomial.degree_eq_natDegree hCq_ne, ← Polynomial.degree_eq_natDegree hf.1.ne_zero,
              hCq_deg_eq] : ((C * q).natDegree : WithBot ℕ) = f.natDegree)
        rw [Polynomial.natDegree_mul hC.ne_zero hq_ne, hf.2] at h1
        omega
      have hq_monic : q.Monic := by
        have hlt : r.degree < (C * q).degree := by
          rw [hCq_deg_eq, Polynomial.degree_eq_natDegree hf.1.ne_zero, hf.2]
          exact lt_of_lt_of_le hr_deg (WithBot.coe_le_coe.mpr hd)
        have hCq_lc : (C * q).leadingCoeff = 1 := by
          have := Polynomial.leadingCoeff_add_of_degree_lt hlt
          rw [hfr, hf.1.leadingCoeff] at this
          exact this.symm
        rw [Polynomial.leadingCoeff_mul, hC.leadingCoeff, one_mul] at hCq_lc
        exact hCq_lc
      refine ⟨(⟨q, mem_monicFinset.mpr ⟨hq_monic, hq_natDeg⟩⟩,
        ⟨r, Polynomial.mem_degreeLT.mpr hr_deg⟩), Finset.mem_univ _, ?_⟩
      change C * q + r = f
      rw [add_comm, hfr]
  rw [hsum, Fintype.sum_prod_type]
  have hinner : ∀ q : monicFinset F (d - m),
      ∑ r : Polynomial.degreeLT F m, χ (Ideal.Quotient.mk (Ideal.span {C}) (e (q, r))) = 0 := by
    intro q
    have hmk : ∀ r : Polynomial.degreeLT F m,
        Ideal.Quotient.mk (Ideal.span {C}) (e (q, r)) = hquot_equiv r := by
      intro r
      have hqe : hquot_equiv r = Ideal.Quotient.mk (Ideal.span {C}) r.1 :=
        Equiv.ofBijective_apply _ _ r
      rw [hqe]
      change Ideal.Quotient.mk (Ideal.span {C}) (C * q.1 + r.1) =
        Ideal.Quotient.mk (Ideal.span {C}) r.1
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact ⟨q.1, by ring⟩
    simp_rw [hmk]
    rw [Fintype.sum_equiv hquot_equiv _ (fun x => χ x) (fun _ => rfl)]
    exact sum_mulChar_eq_zero hχ
  simp [hinner]

/-- Monic divisor sum of `vonMangoldt`: `∑_{d ∣ f, d monic} Λ(d) = deg f` for monic `f`. -/
private lemma sum_vonMangoldt_monicDivisors {f : F[X]} (hf : f.Monic) :
    ∑ d ∈ (Finset.range (f.natDegree + 1)).biUnion (fun k =>
        (monicFinset F k).filter (· ∣ f)), vonMangoldt d = f.natDegree := by
  -- Prove by strong induction on `f.natDegree` using unique factorization into monic irreducibles.
  let S := (Finset.range (f.natDegree + 1)).biUnion (fun k => (monicFinset F k).filter (· ∣ f))
  have hS_mem : ∀ d : F[X], d ∈ S ↔ d.Monic ∧ d ∣ f := by
    intro d
    simp only [S, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, mem_monicFinset]
    constructor
    · rintro ⟨_, _, ⟨hdm, _⟩, hdvd⟩
      exact ⟨hdm, hdvd⟩
    · rintro ⟨hdm, hdvd⟩
      refine ⟨d.natDegree, Nat.lt_succ_of_le (Polynomial.natDegree_le_of_dvd hdvd hf.ne_zero),
        ⟨hdm, rfl⟩, hdvd⟩
  -- Only prime powers `P ^ j` (`1 ≤ j ≤ multiplicity`) contribute nonzero `vonMangoldt`.
  let Pset := (normalizedFactors f).toFinset
  have hPset_primes : ∀ P ∈ Pset, P ∈ primes F := by
    intro P hP
    rw [Multiset.mem_toFinset] at hP
    refine ⟨?_, irreducible_of_normalized_factor P hP⟩
    rw [← normalize_normalized_factor P hP]
    exact Polynomial.monic_normalize (irreducible_of_normalized_factor P hP).ne_zero
  -- Rewrite the LHS by filtering to `vonMangoldt d ≠ 0`.
  have hLHS : ∑ d ∈ S, vonMangoldt d =
      ∑ P ∈ Pset, ∑ j ∈ Finset.Icc 1 ((normalizedFactors f).count P), P.natDegree := by
    rw [← Finset.sum_filter_of_ne (p := fun d => vonMangoldt d ≠ 0) (fun _ _ h => h)]
    symm
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ => x.1 ^ x.2) ?_ ?_ ?_ ?_
    · rintro ⟨P, j⟩ hx
      rw [Finset.mem_sigma, Finset.mem_Icc] at hx
      have hP := hPset_primes P hx.1
      rw [Finset.mem_filter, hS_mem]
      refine ⟨⟨hP.1.pow j, ?_⟩, ?_⟩
      · have hcnt : Multiset.replicate j P ≤ normalizedFactors f :=
          Multiset.le_iff_count.mpr fun Q => by
            by_cases hQP : Q = P
            · subst hQP; simp [hx.2.2]
            · simp [Multiset.count_replicate, Ne.symm hQP]
        have hdvd1 : P ^ j ∣ (normalizedFactors f).prod := by
          rw [← Multiset.prod_replicate]
          exact Multiset.prod_dvd_prod_of_le hcnt
        have hprod : (normalizedFactors f).prod = f := by
          rw [prod_normalizedFactors_eq hf.ne_zero, hf.normalize_eq_self]
        rwa [← hprod]
      · rw [vonMangoldt_prime_pow hP hx.2.1]
        exact hP.2.natDegree_pos.ne'
    · rintro ⟨P₁, j₁⟩ hx₁ ⟨P₂, j₂⟩ hx₂ heq
      rw [Finset.mem_sigma, Finset.mem_Icc] at hx₁ hx₂
      have hP₁ := hPset_primes P₁ hx₁.1
      have hP₂ := hPset_primes P₂ hx₂.1
      have hPeq : P₁ = P₂ := by
        have hd : P₁ ∣ P₂ ^ j₂ :=
          (dvd_pow_self P₁ (by omega)).trans (dvd_of_eq heq)
        exact Polynomial.eq_of_monic_of_associated hP₁.1 hP₂.1
          (hP₁.2.associated_of_dvd hP₂.2 (hP₁.2.prime.dvd_of_dvd_pow hd))
      subst hPeq
      have hjeq : j₁ = j₂ := by
        have hdeg := congrArg Polynomial.natDegree heq
        simp only [Polynomial.natDegree_pow] at hdeg
        exact Nat.eq_of_mul_eq_mul_right hP₁.2.natDegree_pos hdeg
      exact Sigma.ext rfl (heq_of_eq hjeq)
    · intro d hd
      rw [Finset.mem_filter, hS_mem] at hd
      have hex : ∃ P ∈ primes F, ∃ m : ℕ, 1 ≤ m ∧ d = P ^ m := by
        by_contra hno
        exact hd.2 (vonMangoldt_eq_zero hno)
      obtain ⟨P, hP, m, hm, rfl⟩ := hex
      have hP_dvd_f : P ∣ f := (dvd_pow_self P (by omega)).trans hd.1.2
      have hP_mem : P ∈ Pset := by
        rw [Multiset.mem_toFinset]
        obtain ⟨Q, hQ, hass⟩ := exists_mem_normalizedFactors_of_dvd hf.ne_zero hP.2 hP_dvd_f
        have hQ_monic : Q.Monic := by
          rw [← normalize_normalized_factor Q hQ]
          exact Polynomial.monic_normalize (irreducible_of_normalized_factor Q hQ).ne_zero
        have hQP : Q = P := Polynomial.eq_of_monic_of_associated hQ_monic hP.1 hass.symm
        rwa [← hQP]
      have hm_le : m ≤ (normalizedFactors f).count P := by
        have hle : normalizedFactors (P ^ m) ≤ normalizedFactors f :=
          (dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero m hP.1.ne_zero)
            hf.ne_zero).mp hd.1.2
        have hnf_pow : normalizedFactors (P ^ m) = Multiset.replicate m P := by
          rw [normalizedFactors_pow, normalizedFactors_irreducible hP.2, hP.1.normalize_eq_self,
            Multiset.nsmul_singleton]
        have := Multiset.le_iff_count.mp hle P
        rwa [hnf_pow, Multiset.count_replicate_self] at this
      exact ⟨⟨P, m⟩, Finset.mem_sigma.mpr ⟨hP_mem, Finset.mem_Icc.mpr ⟨hm, hm_le⟩⟩, rfl⟩
    · rintro ⟨P, j⟩ hx
      rw [Finset.mem_sigma, Finset.mem_Icc] at hx
      exact (vonMangoldt_prime_pow (hPset_primes P hx.1) hx.2.1).symm
  rw [hLHS]
  have hprod : (normalizedFactors f).prod = f := by
    rw [prod_normalizedFactors_eq hf.ne_zero, hf.normalize_eq_self]
  have hsum_multiset : ∀ s : Multiset F[X],
      ∑ P ∈ s.toFinset, s.count P * P.natDegree = (s.map Polynomial.natDegree).sum := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      by_cases ha : a ∈ s
      · have hto : (a ::ₘ s).toFinset = s.toFinset := by
          ext x; simp only [Multiset.mem_toFinset, Multiset.mem_cons]
          exact ⟨fun h => h.elim (fun hx => hx ▸ ha) id, Or.inr⟩
        rw [hto, Multiset.map_cons, Multiset.sum_cons, ← ih]
        rw [← Finset.add_sum_erase _ _ (Multiset.mem_toFinset.mpr ha),
          ← Finset.add_sum_erase s.toFinset (fun P => s.count P * P.natDegree)
            (Multiset.mem_toFinset.mpr ha)]
        have hrest : ∑ P ∈ s.toFinset.erase a, (a ::ₘ s).count P * P.natDegree =
            ∑ P ∈ s.toFinset.erase a, s.count P * P.natDegree := by
          refine Finset.sum_congr rfl fun P hP => ?_
          rw [Multiset.count_cons_of_ne (Finset.mem_erase.mp hP).1]
        rw [hrest, Multiset.count_cons_self]
        ring
      · have hto : (a ::ₘ s).toFinset = insert a s.toFinset := Multiset.toFinset_cons a s
        rw [hto, Finset.sum_insert (by rwa [Multiset.mem_toFinset]), Multiset.map_cons,
          Multiset.sum_cons, ← ih, Multiset.count_cons_self, Multiset.count_eq_zero.mpr ha,
          zero_add, one_mul]
        congr 1
        refine Finset.sum_congr rfl fun P hP => ?_
        have hne : P ≠ a := fun h => ha (h ▸ Multiset.mem_toFinset.mp hP)
        rw [Multiset.count_cons_of_ne hne]
  calc ∑ P ∈ Pset, ∑ _j ∈ Finset.Icc 1 ((normalizedFactors f).count P), P.natDegree
      = ∑ P ∈ Pset, (normalizedFactors f).count P * P.natDegree := by
        refine Finset.sum_congr rfl fun P _ => ?_
        simp
    _ = ((normalizedFactors f).map Polynomial.natDegree).sum := hsum_multiset (normalizedFactors f)
    _ = (normalizedFactors f).prod.natDegree := by
        rw [Polynomial.natDegree_multiset_prod]
        intro h0
        exact (irreducible_of_normalized_factor 0 h0).ne_zero rfl
    _ = f.natDegree := by rw [hprod]

/-- Convolution identity for any completely multiplicative function `g : F[X] → ℂ` with `g 1 = 1`:
`n * ∑_{ℳ_n} g = ∑_{k=1}^n (∑_{ℳ_k} Λ · g) * (∑_{ℳ_{n-k}} g)`. -/
private lemma nat_mul_sum_monicFinset_eq_conv (g : F[X] → ℂ)
    (hgmul : ∀ p q, g (p * q) = g p * g q) (n : ℕ) :
    (n : ℂ) * ∑ f ∈ monicFinset F n, g f =
      ∑ k ∈ Finset.Icc 1 n,
        (∑ d ∈ monicFinset F k, (vonMangoldt d : ℂ) * g d) *
          (∑ q ∈ monicFinset F (n - k), g q) := by
  have h1 : (n : ℂ) * ∑ f ∈ monicFinset F n, g f =
      ∑ f ∈ monicFinset F n,
        (∑ d ∈ (Finset.range (n + 1)).biUnion (fun k => (monicFinset F k).filter (· ∣ f)),
          (vonMangoldt d : ℂ)) * g f := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f hf => ?_
    rw [mem_monicFinset] at hf
    have hdiv := sum_vonMangoldt_monicDivisors hf.1
    rw [hf.2] at hdiv
    congr 1
    conv_lhs => rw [← hdiv, Nat.cast_sum]
  rw [h1]
  -- Expand RHS as sum over `(k, d, q)` with `1 ≤ k ≤ n`, `d ∈ ℳ_k`, `q ∈ ℳ_{n-k}`, matching `f = d * q`.
  have hRHS :
      ∑ k ∈ Finset.Icc 1 n,
        (∑ d ∈ monicFinset F k, (vonMangoldt d : ℂ) * g d) *
          (∑ q ∈ monicFinset F (n - k), g q) =
      ∑ k ∈ Finset.range (n + 1),
        ∑ d ∈ monicFinset F k, ∑ q ∈ monicFinset F (n - k),
          (vonMangoldt d : ℂ) * g (d * q) := by
    have h0 : ∑ d ∈ monicFinset F 0, ∑ q ∈ monicFinset F (n - 0),
        (vonMangoldt d : ℂ) * g (d * q) = 0 := by
      rw [monicFinset_zero, Finset.sum_singleton]
      have hv1 : vonMangoldt (1 : F[X]) = 0 := by
        apply vonMangoldt_eq_zero
        rintro ⟨P, hP, m, hm, h1P⟩
        have hdeg := congrArg Polynomial.natDegree h1P
        rw [Polynomial.natDegree_one, Polynomial.natDegree_pow] at hdeg
        have := hP.2.natDegree_pos
        nlinarith
      simp [hv1]
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n)]
    have hIco : Finset.Ico 1 (n + 1) = Finset.Icc 1 n := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [h0, zero_add, hIco]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hgmul, mul_assoc]
  rw [hRHS]
  -- Swap sums on LHS and match each `(f, d)` (`d ∣ f`, `d` monic) with `(d.natDegree, d, f /ₘ d)`.
  have hLHS2 :
      ∑ f ∈ monicFinset F n,
        (∑ d ∈ (Finset.range (n + 1)).biUnion (fun k => (monicFinset F k).filter (· ∣ f)),
          (vonMangoldt d : ℂ)) * g f =
      ∑ f ∈ monicFinset F n,
        ∑ k ∈ Finset.range (n + 1),
          ∑ d ∈ (monicFinset F k).filter (· ∣ f), (vonMangoldt d : ℂ) * g f := by
    refine Finset.sum_congr rfl fun f _ => ?_
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range (n + 1)) : Set ℕ)
        (fun k => (monicFinset F k).filter (· ∣ f)) := by
      intro k₁ _ k₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro d hd₁ hd₂
      rw [Finset.mem_filter, mem_monicFinset] at hd₁ hd₂
      exact hne (hd₁.1.2.symm.trans hd₂.1.2)
    rw [Finset.sum_biUnion hdisj, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
  rw [hLHS2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ => ⟨x.2, x.1 /ₘ x.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨f, d⟩ hx
    rw [Finset.mem_sigma, mem_monicFinset, Finset.mem_filter, mem_monicFinset] at hx
    dsimp only at hx
    rw [Finset.mem_sigma, mem_monicFinset, mem_monicFinset]
    dsimp only
    obtain ⟨q, hq⟩ := hx.2.2
    have hq_eq : f /ₘ d = q := by
      rw [hq, Polynomial.mul_divByMonic_cancel_left q hx.2.1.1]
    rw [hq_eq]
    have hq0 : q ≠ 0 := right_ne_zero_of_mul (hq ▸ hx.1.1.ne_zero)
    have hqm : q.Monic := by
      have hlc := congrArg Polynomial.leadingCoeff hq
      rw [hx.1.1.leadingCoeff, Polynomial.leadingCoeff_mul, hx.2.1.1.leadingCoeff, one_mul] at hlc
      exact hlc.symm
    have hqdeg : q.natDegree = n - k := by
      have hd := congrArg Polynomial.natDegree hq
      rw [hx.1.2, Polynomial.natDegree_mul hx.2.1.1.ne_zero hq0, hx.2.1.2] at hd
      omega
    exact ⟨hx.2.1, hqm, hqdeg⟩
  · rintro ⟨f₁, d₁⟩ hx₁ ⟨f₂, d₂⟩ hx₂ heq
    rw [Finset.mem_sigma, Finset.mem_filter, mem_monicFinset, mem_monicFinset] at hx₁ hx₂
    dsimp only at hx₁ hx₂
    have hd : d₁ = d₂ := congrArg Sigma.fst heq
    subst hd
    have hq : f₁ /ₘ d₁ = f₂ /ₘ d₁ := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
    have hf₁ : d₁ * (f₁ /ₘ d₁) = f₁ := by
      obtain ⟨q, hq1⟩ := hx₁.2.2
      rw [hq1, Polynomial.mul_divByMonic_cancel_left q hx₁.2.1.1]
    have hf₂ : d₁ * (f₂ /ₘ d₁) = f₂ := by
      obtain ⟨q, hq2⟩ := hx₂.2.2
      rw [hq2, Polynomial.mul_divByMonic_cancel_left q hx₂.2.1.1]
    exact Sigma.ext (by rw [← hf₁, ← hf₂, hq]) HEq.rfl
  · rintro ⟨d, q⟩ hx
    rw [Finset.mem_sigma, mem_monicFinset, mem_monicFinset] at hx
    dsimp only at hx
    refine ⟨⟨d * q, d⟩, ?_, ?_⟩
    · rw [Finset.mem_sigma, mem_monicFinset, Finset.mem_filter, mem_monicFinset]
      refine ⟨⟨hx.1.1.mul hx.2.1, ?_⟩, hx.1, dvd_mul_right d q⟩
      rw [Polynomial.natDegree_mul hx.1.1.ne_zero hx.2.1.ne_zero, hx.1.2, hx.2.2]
      omega
    · refine Sigma.ext rfl (heq_of_eq ?_)
      exact Polynomial.mul_divByMonic_cancel_left q hx.1.1
  · rintro ⟨f, d⟩ hx
    rw [Finset.mem_sigma, Finset.mem_filter, mem_monicFinset, mem_monicFinset] at hx
    dsimp only at hx
    obtain ⟨q, hq1⟩ := hx.2.2
    change (vonMangoldt d : ℂ) * g f = (vonMangoldt d : ℂ) * g (d * (f /ₘ d))
    rw [hq1, Polynomial.mul_divByMonic_cancel_left q hx.2.1.1]

/-- Elementary sum of `vonMangoldt` over all monic polynomials of degree `n ≥ 1`:
`∑_{f ∈ ℳ_n} Λ(f) = |F| ^ n`. -/
private lemma sum_monicFinset_vonMangoldt (n : ℕ) (hn : 1 ≤ n) :
    ∑ f ∈ monicFinset F n, (vonMangoldt f : ℝ) = (Fintype.card F : ℝ) ^ n := by
  have hC : ∀ m : ℕ, 1 ≤ m →
      ∑ f ∈ monicFinset F m, (vonMangoldt f : ℂ) = (Fintype.card F : ℂ) ^ m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      have hconv := nat_mul_sum_monicFinset_eq_conv (F := F) (fun _ => 1) (fun _ _ => by simp) m
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, card_monicFinset, Nat.cast_pow] at hconv
      have hsplit : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : m ∉ Finset.Icc 1 (m - 1) := by simp; omega
      rw [hsplit, Finset.sum_insert hnotmem, Nat.sub_self, pow_zero, mul_one] at hconv
      have htail : ∑ k ∈ Finset.Icc 1 (m - 1),
          (∑ d ∈ monicFinset F k, (vonMangoldt d : ℂ)) * (Fintype.card F : ℂ) ^ (m - k) =
          ((m - 1 : ℕ) : ℂ) * (Fintype.card F : ℂ) ^ m := by
        calc ∑ k ∈ Finset.Icc 1 (m - 1),
              (∑ d ∈ monicFinset F k, (vonMangoldt d : ℂ)) * (Fintype.card F : ℂ) ^ (m - k)
            = ∑ k ∈ Finset.Icc 1 (m - 1), (Fintype.card F : ℂ) ^ m := by
              refine Finset.sum_congr rfl fun k hk => ?_
              rw [Finset.mem_Icc] at hk
              rw [ih k (by omega) hk.1, ← pow_add, Nat.add_sub_cancel' (by omega)]
          _ = ((m - 1 : ℕ) : ℂ) * (Fintype.card F : ℂ) ^ m := by
              simp [Nat.card_Icc]
      rw [htail] at hconv
      have hm1 : ((m - 1 : ℕ) : ℂ) + 1 = (m : ℂ) := by
        exact_mod_cast Nat.sub_add_cancel hm
      linear_combination -hconv - hm1 * (Fintype.card F : ℂ) ^ m
  have h := congrArg Complex.re (hC n hn)
  rw [Complex.re_sum] at h
  have hRHS : ((Fintype.card F : ℂ) ^ n).re = (Fintype.card F : ℝ) ^ n := by
    rw [show (Fintype.card F : ℂ) ^ n = (((Fintype.card F : ℝ) ^ n : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]
  simpa [hRHS] using h

/-- Newton's recurrence for a polynomial `P(X) = ∏_{α ∈ S} (1 - α X)`:
`n * coeff_n(P) = ∑_{k=1}^n (-∑_{α ∈ S} α^k) * coeff_{n-k}(P)` for all `n : ℕ`. -/
private lemma newton_recurrence_prod_one_sub (S : Multiset ℂ) :
    ∀ n : ℕ,
      (n : ℂ) * ((S.map (fun α => 1 - Polynomial.C α * Polynomial.X)).prod).coeff n =
        ∑ k ∈ Finset.Icc 1 n,
          (-(S.map (fun α => α ^ k)).sum) *
            ((S.map (fun α => 1 - Polynomial.C α * Polynomial.X)).prod).coeff (n - k) := by
  induction S using Multiset.induction_on with
  | empty =>
    intro n
    rcases n with _ | n
    · simp
    · simp [Polynomial.coeff_one]
  | cons α S ih =>
    intro n
    set P := (S.map (fun β => 1 - Polynomial.C β * Polynomial.X)).prod with hP_def
    have hP' : ((α ::ₘ S).map (fun β => 1 - Polynomial.C β * Polynomial.X)).prod =
        (1 - Polynomial.C α * Polynomial.X) * P := by
      simp [hP_def]
    rw [hP']
    have hcoeff0 : ((1 - Polynomial.C α * Polynomial.X) * P).coeff 0 = P.coeff 0 := by
      simp
    have hcoeff_succ : ∀ m : ℕ,
        ((1 - Polynomial.C α * Polynomial.X) * P).coeff (m + 1) =
          P.coeff (m + 1) - α * P.coeff m := by
      intro m
      rw [sub_mul, one_mul, Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_mul]
    rcases n with _ | n
    · simp
    · have hmap_sum : ∀ k : ℕ,
          -((α ::ₘ S).map (fun β => β ^ k)).sum = -(α ^ k) + -(S.map (fun β => β ^ k)).sum := by
        intro k
        simp only [Multiset.map_cons, Multiset.sum_cons]
        ring
      simp_rw [hmap_sum, add_mul, Finset.sum_add_distrib]
      -- First sum telescopes to `-α * P.coeff n`.
      have hfirst :
          ∑ k ∈ Finset.Icc 1 (n + 1),
            -(α ^ k) * ((1 - Polynomial.C α * Polynomial.X) * P).coeff (n + 1 - k) =
          -(α * P.coeff n) := by
        have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp), Nat.sub_self, hcoeff0]
        have htele :
            ∑ k ∈ Finset.Icc 1 n,
              -(α ^ k) * ((1 - Polynomial.C α * Polynomial.X) * P).coeff (n + 1 - k) =
            -(α * P.coeff n) + α ^ (n + 1) * P.coeff 0 := by
          rcases n with _ | m
          · simp
          · have hrew : ∀ k ∈ Finset.Icc 1 (m + 1),
                -(α ^ k) * ((1 - Polynomial.C α * Polynomial.X) * P).coeff (m + 1 + 1 - k) =
                α ^ (k + 1) * P.coeff (m + 1 - k) - α ^ k * P.coeff (m + 1 + 1 - k) := by
              intro k hk
              rw [Finset.mem_Icc] at hk
              have hsub : m + 1 + 1 - k = (m + 1 - k) + 1 := by omega
              rw [hsub, hcoeff_succ]
              ring
            rw [Finset.sum_congr rfl hrew]
            have hrange : ∑ k ∈ Finset.Icc 1 (m + 1),
                (α ^ (k + 1) * P.coeff (m + 1 - k) - α ^ k * P.coeff (m + 1 + 1 - k)) =
                ∑ j ∈ Finset.range (m + 1),
                  (α ^ (j + 2) * P.coeff (m - j) - α ^ (j + 1) * P.coeff (m + 1 - j)) := by
              refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
              · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
              · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Icc] at hk₁ hk₂; omega
              · intro j hj; rw [Finset.mem_range] at hj
                exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
              · intro k hk; rw [Finset.mem_Icc] at hk
                have h1 : k - 1 + 2 = k + 1 := by omega
                have h2 : k - 1 + 1 = k := by omega
                have h3 : m - (k - 1) = m + 1 - k := by omega
                have h4 : m + 1 - (k - 1) = m + 1 + 1 - k := by omega
                rw [h1, h2, h3, h4]
            rw [hrange]
            have htel := Finset.sum_range_sub (fun j => α ^ (j + 1) * P.coeff (m + 1 - j)) (m + 1)
            simp only [Nat.sub_self, Nat.sub_zero, zero_add, pow_one] at htel
            have hcongr : ∑ j ∈ Finset.range (m + 1),
                (α ^ (j + 2) * P.coeff (m - j) - α ^ (j + 1) * P.coeff (m + 1 - j)) =
                ∑ j ∈ Finset.range (m + 1),
                  (α ^ (j + 1 + 1) * P.coeff (m + 1 - (j + 1)) - α ^ (j + 1) * P.coeff (m + 1 - j)) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              have : m + 1 - (j + 1) = m - j := by omega
              rw [this]
            rw [hcongr, htel]
            ring
        rw [htele]
        ring
      -- Second sum uses IH at `n + 1` and `n`.
      have hsecond :
          ∑ k ∈ Finset.Icc 1 (n + 1),
            (-(S.map (fun β => β ^ k)).sum) *
              ((1 - Polynomial.C α * Polynomial.X) * P).coeff (n + 1 - k) =
          ((n + 1 : ℕ) : ℂ) * P.coeff (n + 1) - α * ((n : ℂ) * P.coeff n) := by
        have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp), Nat.sub_self, hcoeff0]
        have hinner : ∑ k ∈ Finset.Icc 1 n,
            (-(S.map (fun β => β ^ k)).sum) *
              ((1 - Polynomial.C α * Polynomial.X) * P).coeff (n + 1 - k) =
            (∑ k ∈ Finset.Icc 1 n, (-(S.map (fun β => β ^ k)).sum) * P.coeff (n + 1 - k)) -
            α * (∑ k ∈ Finset.Icc 1 n, (-(S.map (fun β => β ^ k)).sum) * P.coeff (n - k)) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [Finset.mem_Icc] at hk
          have hsub : n + 1 - k = (n - k) + 1 := by omega
          rw [hsub, hcoeff_succ]
          ring
        rw [hinner, ← ih n]
        have hih1 := ih (n + 1)
        rw [hsplit, Finset.sum_insert (by simp), Nat.sub_self] at hih1
        linear_combination -hih1
      rw [hfirst, hsecond, hcoeff_succ]
      push_cast
      ring

/-- The Dirichlet `L`-polynomial `L(X, χ) = ∑_{d < deg C} (∑_{f ∈ ℳ_d} χ(f)) X^d ∈ ℂ[X]`. -/
private noncomputable def dirichletLPoly {C : F[X]}
    (χ : MulChar (F[X] ⧸ Ideal.span {C}) ℂ) : Polynomial ℂ :=
  ∑ d ∈ Finset.range C.natDegree,
    Polynomial.C (∑ f ∈ monicFinset F d, χ (Ideal.Quotient.mk (Ideal.span {C}) f)) *
      Polynomial.X ^ d

private lemma coeff_dirichletLPoly {C : F[X]} (hC : C.Monic)
    {χ : MulChar (F[X] ⧸ Ideal.span {C}) ℂ} (hχ : χ ≠ 1) (d : ℕ) :
    (dirichletLPoly χ).coeff d =
      ∑ f ∈ monicFinset F d, χ (Ideal.Quotient.mk (Ideal.span {C}) f) := by
  classical
  simp only [dirichletLPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hd : d < C.natDegree
  · rw [Finset.sum_eq_single d]
    · simp
    · intro b _ hbd; simp [Ne.symm hbd]
    · intro hnot; exact absurd (Finset.mem_range.mpr hd) hnot
  · rw [Finset.sum_eq_zero]
    · exact (sum_monicFinset_mulChar_eq_zero_of_ge hC hχ (Nat.le_of_not_lt hd)).symm
    · intro b hb
      rw [Finset.mem_range] at hb
      have : d ≠ b := by omega
      simp [this]

private lemma dirichletLPoly_coeff_zero {C : F[X]} (hC : C.Monic)
    {χ : MulChar (F[X] ⧸ Ideal.span {C}) ℂ} (hχ : χ ≠ 1) :
    (dirichletLPoly χ).coeff 0 = 1 := by
  rw [coeff_dirichletLPoly hC hχ 0, monicFinset_zero, Finset.sum_singleton, map_one, map_one]

private lemma dirichletLPoly_natDegree_le {C : F[X]}
    (χ : MulChar (F[X] ⧸ Ideal.span {C}) ℂ) :
    (dirichletLPoly χ).natDegree ≤ C.natDegree - 1 := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  rw [Finset.mem_range] at hd
  exact (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X_pow]; omega)

private lemma dirichletLPoly_eq_prod_one_sub {C : F[X]} (hC : C.Monic)
    {χ : MulChar (F[X] ⧸ Ideal.span {C}) ℂ} (hχ : χ ≠ 1) :
    dirichletLPoly χ =
      ((dirichletLPoly χ).roots.map (fun z => 1 - Polynomial.C z⁻¹ * Polynomial.X)).prod := by
  set L := dirichletLPoly χ
  have hL0 : L.coeff 0 = 1 := dirichletLPoly_coeff_zero hC hχ
  have hLne : L ≠ 0 := by
    intro h0; rw [h0, Polynomial.coeff_zero] at hL0; exact zero_ne_one hL0
  have hsplit : L.Splits := IsAlgClosed.splits L
  have hfac : L = Polynomial.C L.leadingCoeff * (L.roots.map (fun z => Polynomial.X - Polynomial.C z)).prod :=
    hsplit.eq_prod_roots
  have hroot_ne : ∀ z ∈ L.roots, z ≠ 0 := by
    intro z hz h0
    subst h0
    have hrt : L.eval 0 = 0 := (Polynomial.mem_roots hLne).mp hz
    rw [← Polynomial.coeff_zero_eq_eval_zero, hL0] at hrt
    exact one_ne_zero hrt
  have heval0 : L.leadingCoeff * (L.roots.map (fun z => -z)).prod = 1 := by
    have h := congrArg (Polynomial.eval 0) hfac
    rw [← Polynomial.coeff_zero_eq_eval_zero, hL0, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_multiset_prod, Multiset.map_map] at h
    simpa [Function.comp_def] using h.symm
  have hprod_ne : (L.roots.map (fun z => -z)).prod ≠ 0 := by
    intro h0
    rw [Multiset.prod_eq_zero_iff] at h0
    obtain ⟨z, hz, hneg⟩ := Multiset.mem_map.mp h0
    exact neg_ne_zero.mpr (hroot_ne z hz) hneg
  have hlc : L.leadingCoeff = (L.roots.map (fun z => (-z)⁻¹)).prod := by
    have h1 : (L.roots.map (fun z => (-z)⁻¹)).prod * (L.roots.map (fun z => -z)).prod = 1 := by
      have : ∀ S : Multiset ℂ, (∀ z ∈ S, z ≠ 0) →
          (S.map (fun z => (-z)⁻¹)).prod * (S.map (fun z => -z)).prod = 1 := by
        intro S
        induction S using Multiset.induction_on with
        | empty => intro _; simp
        | cons z S ih =>
          intro hz
          have hz0 : -z ≠ 0 := neg_ne_zero.mpr (hz z (Multiset.mem_cons_self _ _))
          have hS := ih (fun w hw => hz w (Multiset.mem_cons_of_mem hw))
          simp only [Multiset.map_cons, Multiset.prod_cons]
          calc (-z)⁻¹ * (S.map (fun z => (-z)⁻¹)).prod * (-z * (S.map (fun z => -z)).prod)
              = ((-z)⁻¹ * -z) * ((S.map (fun z => (-z)⁻¹)).prod * (S.map (fun z => -z)).prod) := by ring
            _ = 1 := by rw [inv_mul_cancel₀ hz0, hS, mul_one]
      exact this L.roots hroot_ne
    exact mul_right_cancel₀ hprod_ne (heval0.trans h1.symm)
  have hcombine : ∀ S : Multiset ℂ, (∀ z ∈ S, z ≠ 0) →
      (S.map (fun z => Polynomial.C (-z)⁻¹)).prod * (S.map (fun z => Polynomial.X - Polynomial.C z)).prod =
        (S.map (fun z => 1 - Polynomial.C z⁻¹ * Polynomial.X)).prod := by
    intro S
    induction S using Multiset.induction_on with
    | empty => intro _; simp
    | cons z S ih =>
      intro hz
      have hz0 : z ≠ 0 := hz z (Multiset.mem_cons_self _ _)
      have hS := ih (fun w hw => hz w (Multiset.mem_cons_of_mem hw))
      simp only [Multiset.map_cons, Multiset.prod_cons]
      have h1 : Polynomial.C (-z)⁻¹ * (Polynomial.X - Polynomial.C z) =
          1 - Polynomial.C z⁻¹ * Polynomial.X := by
        rw [inv_neg, map_neg, mul_sub, neg_mul, neg_mul, ← map_mul, inv_mul_cancel₀ hz0, map_one]
        ring
      calc Polynomial.C (-z)⁻¹ * (S.map (fun z => Polynomial.C (-z)⁻¹)).prod *
            ((Polynomial.X - Polynomial.C z) * (S.map (fun z => Polynomial.X - Polynomial.C z)).prod)
          = (Polynomial.C (-z)⁻¹ * (Polynomial.X - Polynomial.C z)) *
              ((S.map (fun z => Polynomial.C (-z)⁻¹)).prod *
                (S.map (fun z => Polynomial.X - Polynomial.C z)).prod) := by ring
        _ = (1 - Polynomial.C z⁻¹ * Polynomial.X) *
              (S.map (fun z => 1 - Polynomial.C z⁻¹ * Polynomial.X)).prod := by rw [h1, hS]
  calc L = Polynomial.C L.leadingCoeff * (L.roots.map (fun z => Polynomial.X - Polynomial.C z)).prod := hfac
    _ = (L.roots.map (fun z => Polynomial.C (-z)⁻¹)).prod *
          (L.roots.map (fun z => Polynomial.X - Polynomial.C z)).prod := by
        rw [hlc, Polynomial.C_eq_algebraMap, map_multiset_prod, Multiset.map_map]
        rfl
    _ = (L.roots.map (fun z => 1 - Polynomial.C z⁻¹ * Polynomial.X)).prod :=
        hcombine L.roots hroot_ne

/-- Exact power-sum identity: for all `n ≥ 1`,
`∑_{z ∈ L(χ).roots} (z⁻¹)^n = - ∑_{f ∈ ℳ_n} Λ(f) χ(f)`. -/
private lemma sum_roots_inv_pow_dirichletLPoly {C : F[X]} (hC : C.Monic)
    {χ : MulChar (F[X] ⧸ Ideal.span {C}) ℂ} (hχ : χ ≠ 1) (n : ℕ) (hn : 1 ≤ n) :
    ((dirichletLPoly χ).roots.map (fun z => z⁻¹ ^ n)).sum =
      -∑ f ∈ monicFinset F n, (vonMangoldt f : ℂ) * χ (Ideal.Quotient.mk (Ideal.span {C}) f) := by
  let S : Multiset ℂ := (dirichletLPoly χ).roots.map (fun z => z⁻¹)
  have hprod : (S.map (fun α => 1 - Polynomial.C α * Polynomial.X)).prod = dirichletLPoly χ := by
    rw [dirichletLPoly_eq_prod_one_sub hC hχ]
    simp [S, Multiset.map_map]
  have hcoeff : ∀ d : ℕ, ((S.map (fun α => 1 - Polynomial.C α * Polynomial.X)).prod).coeff d =
      ∑ f ∈ monicFinset F d, χ (Ideal.Quotient.mk (Ideal.span {C}) f) := by
    intro d
    rw [hprod, coeff_dirichletLPoly hC hχ d]
  have hgoal : ∀ m : ℕ, 1 ≤ m →
      (S.map (fun α => α ^ m)).sum =
        -∑ f ∈ monicFinset F m, (vonMangoldt f : ℂ) * χ (Ideal.Quotient.mk (Ideal.span {C}) f) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      have h1 := nat_mul_sum_monicFinset_eq_conv (F := F)
        (fun f => χ (Ideal.Quotient.mk (Ideal.span {C}) f))
        (fun p q => by rw [map_mul, map_mul]) m
      have h2 := newton_recurrence_prod_one_sub S m
      simp_rw [hcoeff] at h2
      have hEq : ∑ k ∈ Finset.Icc 1 m,
          (∑ d ∈ monicFinset F k, (vonMangoldt d : ℂ) * χ (Ideal.Quotient.mk (Ideal.span {C}) d)) *
            (∑ q ∈ monicFinset F (m - k), χ (Ideal.Quotient.mk (Ideal.span {C}) q)) =
          ∑ k ∈ Finset.Icc 1 m,
            (-(S.map (fun α => α ^ k)).sum) *
              (∑ q ∈ monicFinset F (m - k), χ (Ideal.Quotient.mk (Ideal.span {C}) q)) :=
        h1.symm.trans h2
      have hsplit : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : m ∉ Finset.Icc 1 (m - 1) := by simp; omega
      rw [hsplit, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem, Nat.sub_self,
        monicFinset_zero, Finset.sum_singleton, map_one, map_one, mul_one, mul_one] at hEq
      have htail :
          ∑ k ∈ Finset.Icc 1 (m - 1),
            (∑ d ∈ monicFinset F k, (vonMangoldt d : ℂ) * χ (Ideal.Quotient.mk (Ideal.span {C}) d)) *
              (∑ q ∈ monicFinset F (m - k), χ (Ideal.Quotient.mk (Ideal.span {C}) q)) =
          ∑ k ∈ Finset.Icc 1 (m - 1),
            (-(S.map (fun α => α ^ k)).sum) *
              (∑ q ∈ monicFinset F (m - k), χ (Ideal.Quotient.mk (Ideal.span {C}) q)) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_Icc] at hk
        rw [ih k (by omega) hk.1, neg_neg]
      rw [htail] at hEq
      linear_combination hEq
  have := hgoal n hn
  simpa [S, Multiset.map_map] using this

/-- Elementary real-part lower bound: for `w : ℂ` with `‖w‖ < 1`, `-1 / 2 ≤ (w / (1 - w)).re`. -/
private lemma neg_half_le_re_div_one_sub {w : ℂ} (hw : ‖w‖ < 1) :
    -(1 : ℝ) / 2 ≤ (w / (1 - w)).re := by
  have h1w : 1 - w ≠ 0 := by
    intro h
    have hw1 : w = 1 := (sub_eq_zero.mp h).symm
    rw [hw1, norm_one] at hw
    exact lt_irrefl 1 hw
  have hpos : 0 < Complex.normSq (1 - w) := Complex.normSq_pos.mpr h1w
  rw [Complex.div_re, Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
  have hnsq : Complex.normSq (1 - w) = (1 - w.re) ^ 2 + w.im ^ 2 := by
    rw [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
    ring
  have hw2 : w.re ^ 2 + w.im ^ 2 < 1 := by
    have h := Complex.normSq_eq_norm_sq w
    rw [Complex.normSq_apply] at h
    have : ‖w‖ ^ 2 < 1 := by nlinarith [norm_nonneg w]
    nlinarith
  have hnum : -(1 : ℝ) / 2 * Complex.normSq (1 - w) ≤ w.re * (1 - w.re) + w.im * -w.im := by
    rw [hnsq]; nlinarith
  have hdiv : (w.re * (1 - w.re) + w.im * -w.im) / Complex.normSq (1 - w) =
      w.re * (1 - w.re) / Complex.normSq (1 - w) + w.im * -w.im / Complex.normSq (1 - w) :=
    add_div _ _ _
  rw [← hdiv]
  exact (le_div_iff₀ hpos).mpr hnum

/-- If `‖∑ i, α i ^ n‖ ≤ B * R ^ n` for all `n ≥ 1`, then `‖α i‖ ≤ R` for every `i`. -/
private lemma norm_le_of_power_sum_bound_pos {ι : Type*} [Fintype ι]
    (α : ι → ℂ) {B R : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hpower : ∀ n : ℕ, 1 ≤ n → ‖∑ i, α i ^ n‖ ≤ B * R ^ n) :
    ∀ i, ‖α i‖ ≤ R := by
  by_contra hnot
  push Not at hnot
  obtain ⟨i₁, hi₁⟩ := hnot
  have hne : (Finset.univ : Finset ι).Nonempty := ⟨i₁, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ (fun i => ‖α i‖) hne
  set M := ‖α i₀‖ with hM_def
  have hRM : R < M := lt_of_lt_of_le hi₁ (hi₀_max i₁ (Finset.mem_univ _))
  have hMpos : 0 < M := lt_of_le_of_lt hR hRM
  have hα₀ : α i₀ ≠ 0 := norm_ne_zero_iff.mp hMpos.ne'
  set r := R / M with hr_def
  have hr0 : 0 ≤ r := div_nonneg hR hMpos.le
  have hr1 : r < 1 := (div_lt_one hMpos).mpr hRM
  set C₀ : ℝ := B * r * (1 - r)⁻¹
  have hC₀ : 0 ≤ C₀ := mul_nonneg (mul_nonneg hB hr0) (inv_nonneg.mpr (by linarith))
  -- Choose `t ∈ (0, 1)` so close to `1` that `t / (1 - t) > C₀ + card ι / 2`.
  set D : ℝ := C₀ + (Fintype.card ι : ℝ) + 2
  have hDpos : 0 < D := by positivity
  have hDgt1 : 1 < D := by linarith [show (0 : ℝ) ≤ (Fintype.card ι : ℝ) by positivity]
  set t : ℝ := 1 - D⁻¹
  have ht0 : 0 < t := by
    have : D⁻¹ < 1 := inv_lt_one_of_one_lt₀ hDgt1
    linarith
  have ht1 : t < 1 := by
    have : 0 < D⁻¹ := inv_pos.mpr hDpos
    linarith
  set z : ℂ := (t : ℂ) * (α i₀)⁻¹
  have hz_norm : ‖z‖ = t / M := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le, norm_inv, div_eq_mul_inv]
  have hαz_lt : ∀ i : ι, ‖α i * z‖ < 1 := by
    intro i
    rw [norm_mul, hz_norm]
    have hiM : ‖α i‖ ≤ M := hi₀_max i (Finset.mem_univ _)
    calc ‖α i‖ * (t / M) ≤ M * (t / M) := mul_le_mul_of_nonneg_right hiM (div_nonneg ht0.le hMpos.le)
      _ = t := mul_div_cancel₀ t hMpos.ne'
      _ < 1 := ht1
  -- Evaluate the geometric series `∑_{n=0}^∞ (∑_i α_i^(n+1)) * z^(n+1) = ∑_i α_i z / (1 - α_i z)`.
  have hsum_i : ∀ i : ι,
      HasSum (fun n : ℕ => α i ^ (n + 1) * z ^ (n + 1)) (α i * z / (1 - α i * z)) := by
    intro i
    have hg := hasSum_geometric_of_norm_lt_one (hαz_lt i)
    have hmul := hg.mul_left (α i * z)
    convert hmul using 1
    · ext n; ring
    · rw [div_eq_mul_inv]
  have hsum_all :
      HasSum (fun n : ℕ => (∑ i : ι, α i ^ (n + 1)) * z ^ (n + 1))
        (∑ i : ι, α i * z / (1 - α i * z)) := by
    have := hasSum_sum (s := Finset.univ) (fun i _ => hsum_i i)
    convert this using 1
    ext n
    rw [Finset.sum_mul]
  -- Upper bound on `‖∑_i α_i z / (1 - α_i z)‖` by `C₀`.
  have hmaj : ∀ n : ℕ, ‖(∑ i : ι, α i ^ (n + 1)) * z ^ (n + 1)‖ ≤ B * r * r ^ n := by
    intro n
    rw [norm_mul, norm_pow, hz_norm]
    have hp := hpower (n + 1) (Nat.succ_pos n)
    calc ‖∑ i : ι, α i ^ (n + 1)‖ * (t / M) ^ (n + 1)
        ≤ (B * R ^ (n + 1)) * (1 / M) ^ (n + 1) := by
          refine mul_le_mul hp (pow_le_pow_left₀ (div_nonneg ht0.le hMpos.le)
            (div_le_div_of_nonneg_right ht1.le hMpos.le) _) (by positivity) (by positivity)
      _ = B * (R / M) ^ (n + 1) := by
          rw [mul_assoc, ← mul_pow, mul_one_div]
      _ = B * r * r ^ n := by rw [pow_succ']; ring
  have hmaj_sum : HasSum (fun n : ℕ => B * r * r ^ n) C₀ := by
    have := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (B * r)
    simpa [C₀] using this
  have hnorm_summable : Summable (fun n : ℕ => ‖(∑ i : ι, α i ^ (n + 1)) * z ^ (n + 1)‖) :=
    hmaj_sum.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hmaj
  have hupper : ‖∑ i : ι, α i * z / (1 - α i * z)‖ ≤ C₀ := by
    rw [← hsum_all.tsum_eq, ← hmaj_sum.tsum_eq]
    exact (norm_tsum_le_tsum_norm hnorm_summable).trans
      (hnorm_summable.tsum_le_tsum hmaj hmaj_sum.summable)
  -- Lower bound on `(∑_i α_i z / (1 - α_i z)).re`.
  have hre_le : (∑ i : ι, α i * z / (1 - α i * z)).re ≤ C₀ :=
    (Complex.re_le_norm _).trans hupper
  have hre_ge : t / (1 - t) - (Fintype.card ι : ℝ) / 2 ≤ (∑ i : ι, α i * z / (1 - α i * z)).re := by
    rw [Complex.re_sum]
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun i => (α i * z / (1 - α i * z)).re) (Finset.mem_univ i₀)
    rw [← hsplit]
    have hi₀_term : (α i₀ * z / (1 - α i₀ * z)).re = t / (1 - t) := by
      have hαz : α i₀ * z = (t : ℂ) := by
        simp only [z]
        rw [← mul_assoc, mul_comm (α i₀) (t : ℂ), mul_assoc, mul_inv_cancel₀ hα₀, mul_one]
      rw [hαz, show (t : ℂ) / (1 - (t : ℂ)) = ((t / (1 - t) : ℝ) : ℂ) by push_cast; rfl,
        Complex.ofReal_re]
    have hrest : -(((Finset.univ.erase i₀).card : ℝ) / 2) ≤
        ∑ i ∈ Finset.univ.erase i₀, (α i * z / (1 - α i * z)).re := by
      calc -(((Finset.univ.erase i₀).card : ℝ) / 2)
          = ∑ _i ∈ Finset.univ.erase i₀, (-(1 : ℝ) / 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ i ∈ Finset.univ.erase i₀, (α i * z / (1 - α i * z)).re :=
          Finset.sum_le_sum fun i _ => neg_half_le_re_div_one_sub (hαz_lt i)
    have hcard_le : ((Finset.univ.erase i₀).card : ℝ) ≤ (Fintype.card ι : ℝ) := by
      exact_mod_cast (Finset.card_erase_le.trans (le_of_eq Finset.card_univ))
    linarith
  -- Compute `t / (1 - t) = D - 1 = C₀ + card ι + 1`.
  have ht_val : t / (1 - t) = D - 1 := by
    have h1t : 1 - t = D⁻¹ := by simp [t]
    rw [h1t, div_inv_eq_mul]
    simp only [t]
    rw [sub_mul, one_mul, inv_mul_cancel₀ hDpos.ne']
  linarith [show (0 : ℝ) ≤ (Fintype.card ι : ℝ) by positivity]

/-- A fixed positive subsequence of multiples `k * n` suffices to bound all norms `‖α i‖ ≤ R`. -/
private lemma norm_le_of_power_sum_multiples_bound {ι : Type*} [Fintype ι]
    (α : ι → ℂ) {k : ℕ} (hk : 1 ≤ k) {B R : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hpower : ∀ n : ℕ, 1 ≤ n → ‖∑ i, α i ^ (k * n)‖ ≤ B * R ^ (k * n)) :
    ∀ i, ‖α i‖ ≤ R := by
  have h := norm_le_of_power_sum_bound_pos (fun i => α i ^ k) hB (pow_nonneg hR k) (fun n hn => by
    simpa only [← pow_mul] using hpower n hn)
  intro i
  have hi := h i
  rw [norm_pow] at hi
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hR (by omega)).mp hi

/-- If there exist `k ≥ 1` and `B ≥ 0` such that the von Mangoldt character sums at all multiples
`k * n` (`n ≥ 1`) are bounded by `B * (|F|^(1/2))^(k * n)`, then the sharp Weil bound
`≤ (deg C - 1) * |F|^(n/2)` holds for EVERY `n ≥ 1`. -/
private lemma norm_sum_vonMangoldt_mulChar_le_of_multiples_bound
    {C : F[X]} (hC : C.Monic) (hC1 : 1 ≤ C.natDegree)
    {χ : MulChar (F[X] ⧸ Ideal.span {C}) ℂ} (hχ : χ ≠ 1)
    {k : ℕ} (hk : 1 ≤ k) {B : ℝ} (hB : 0 ≤ B)
    (htrace : ∀ n : ℕ, 1 ≤ n →
      ‖∑ f ∈ monicFinset F (k * n),
          (vonMangoldt f : ℂ) * χ (Ideal.Quotient.mk (Ideal.span {C}) f)‖ ≤
        B * ((Fintype.card F : ℝ) ^ ((1 : ℝ) / 2)) ^ (k * n))
    (n : ℕ) (hn : 1 ≤ n) :
    ‖∑ f ∈ monicFinset F n,
        (vonMangoldt f : ℂ) * χ (Ideal.Quotient.mk (Ideal.span {C}) f)‖ ≤
      (C.natDegree - 1 : ℝ) * (Fintype.card F : ℝ) ^ ((n : ℝ) / 2) := by
  set R : ℝ := (Fintype.card F : ℝ) ^ ((1 : ℝ) / 2)
  have hR : 0 ≤ R := Real.rpow_nonneg (Nat.cast_nonneg _) _
  let L := dirichletLPoly χ
  let t := L.roots.toList
  have hpow : ∀ m : ℕ, 1 ≤ m →
      ∑ i : Fin t.length, ((t.get i)⁻¹) ^ m =
        -∑ f ∈ monicFinset F m,
          (vonMangoldt f : ℂ) * χ (Ideal.Quotient.mk (Ideal.span {C}) f) := by
    intro m hm
    have hsum := sum_roots_inv_pow_dirichletLPoly hC hχ m hm
    rw [← hsum]
    have hlist : ∑ i : Fin t.length, ((t.get i)⁻¹) ^ m =
        (t.map (fun z => z⁻¹ ^ m)).sum := by
      rw [← List.sum_ofFn]
      congr 1
      change List.ofFn ((fun z : ℂ => z⁻¹ ^ m) ∘ t.get) = _
      rw [← List.map_ofFn, List.ofFn_get]
    rw [hlist]
    change ((t : Multiset ℂ).map (fun z => z⁻¹ ^ m)).sum = _
    simp [t, L]
  have hnorm_i : ∀ i : Fin t.length, ‖(t.get i)⁻¹‖ ≤ R :=
    norm_le_of_power_sum_multiples_bound (fun i : Fin t.length => (t.get i)⁻¹) hk hB hR
      (fun m hm => by
        rw [hpow (k * m) (Nat.mul_pos hk hm), norm_neg]
        exact htrace m hm)
  have hlen : t.length ≤ C.natDegree - 1 := by
    calc t.length = L.roots.card := Multiset.length_toList _
      _ ≤ L.natDegree := Polynomial.card_roots' L
      _ ≤ C.natDegree - 1 := dirichletLPoly_natDegree_le χ
  have hRn : R ^ n = (Fintype.card F : ℝ) ^ ((n : ℝ) / 2) := by
    rw [← Real.rpow_natCast R n, ← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1
    ring
  calc ‖∑ f ∈ monicFinset F n,
          (vonMangoldt f : ℂ) * χ (Ideal.Quotient.mk (Ideal.span {C}) f)‖
      = ‖∑ i : Fin t.length, ((t.get i)⁻¹) ^ n‖ := by
        rw [hpow n hn, norm_neg]
    _ ≤ ∑ i : Fin t.length, ‖((t.get i)⁻¹) ^ n‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin t.length, R ^ n := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hnorm_i i) n
    _ = (t.length : ℝ) * R ^ n := by simp
    _ ≤ ((C.natDegree - 1 : ℕ) : ℝ) * R ^ n :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlen) (pow_nonneg hR n)
    _ = (C.natDegree - 1 : ℝ) * (Fintype.card F : ℝ) ^ ((n : ℝ) / 2) := by
        rw [Nat.cast_sub hC1, Nat.cast_one, hRn]

end ElementaryLPoly

/-! ## §2. Base change to a splitting field: Frobenius polynomial norm and trace identity -/

section BaseChange

variable (F E : Type*) [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]

/-- The `F`-Frobenius automorphism `x ↦ x ^ |F|` of a finite field extension `E / F`. -/
private noncomputable abbrev frobAut : E ≃ₐ[F] E :=
  FiniteField.frobeniusAlgEquivOfAlgebraic F E

private lemma frobAut_apply (x : E) : frobAut F E x = x ^ Fintype.card F :=
  congrFun (FiniteField.coe_frobeniusAlgEquivOfAlgebraic F E) x

/-- The ring homomorphism underlying `(frobAut F E) ^ i`. -/
private noncomputable abbrev frobRingHom (i : ℕ) : E →+* E :=
  (frobAut F E ^ i).toRingHom

private lemma frobRingHom_apply (i : ℕ) (x : E) : frobRingHom F E i x = (frobAut F E ^ i) x :=
  rfl

private lemma frobRingHom_zero : frobRingHom F E 0 = RingHom.id E := by
  ext x; simp [frobRingHom]

private lemma frobRingHom_finrank : frobRingHom F E (Module.finrank F E) = RingHom.id E := by
  ext x
  change (frobAut F E ^ Module.finrank F E) x = x
  rw [show frobAut F E ^ Module.finrank F E = 1 from by
    ext y
    rw [show (frobAut F E ^ Module.finrank F E) y = y ^ (Fintype.card F ^ Module.finrank F E) from by
      induction (Module.finrank F E) with
      | zero => simp
      | succ j ih =>
        rw [pow_succ', AlgEquiv.mul_apply, frobAut_apply, ih, ← pow_mul, mul_comm, ← pow_succ']]
    rw [AlgEquiv.one_apply, ← Module.card_eq_pow_finrank (K := F) (V := E)]
    exact FiniteField.pow_card y]
  rfl

private lemma frobRingHom_comp (i j : ℕ) :
    (frobRingHom F E i).comp (frobRingHom F E j) = frobRingHom F E (i + j) := by
  ext x
  change (frobAut F E ^ i) ((frobAut F E ^ j) x) = (frobAut F E ^ (i + j)) x
  rw [← AlgEquiv.mul_apply, ← pow_add]

private lemma frobRingHom_injective (i : ℕ) : Function.Injective (frobRingHom F E i) :=
  (frobAut F E ^ i).injective

private lemma frobAut_pow_apply (i : ℕ) (x : E) :
    (frobAut F E ^ i) x = x ^ (Fintype.card F ^ i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', AlgEquiv.mul_apply, frobAut_apply, ih, ← pow_mul, mul_comm, ← pow_succ']

private lemma frobAut_pow_finrank : frobAut F E ^ Module.finrank F E = 1 := by
  ext x
  rw [frobAut_pow_apply, AlgEquiv.one_apply, ← Module.card_eq_pow_finrank (K := F) (V := E)]
  exact FiniteField.pow_card x

private lemma frobAut_pow_mod (i : ℕ) :
    frobAut F E ^ (i % Module.finrank F E) = frobAut F E ^ i := by
  have hdiv : Module.finrank F E * (i / Module.finrank F E) + i % Module.finrank F E = i :=
    Nat.div_add_mod i (Module.finrank F E)
  conv_rhs => rw [← hdiv, pow_add, pow_mul, frobAut_pow_finrank, one_pow, one_mul]

private lemma frobAut_fixed_iff (x : E) :
    frobAut F E x = x ↔ ∃ a : F, algebraMap F E a = x := by
  constructor
  · intro hx
    rw [frobAut_apply] at hx
    exact Stacks.ArtinSchreier.exists_algebraMap_eq_of_pow_card_eq F hx
  · rintro ⟨a, rfl⟩
    exact (frobAut F E).commutes a

private lemma exists_preimage_map_of_frobAut_fixed (P : E[X])
    (hP : P.map (frobAut F E).toRingHom = P) :
    ∃ h : F[X], h.map (algebraMap F E) = P := by
  have hcoeff : ∀ n : ℕ, ∃ a : F, algebraMap F E a = P.coeff n := by
    intro n
    rw [← frobAut_fixed_iff F E]
    have h := congrArg (fun q : E[X] => q.coeff n) hP
    simpa [Polynomial.coeff_map] using h
  choose c hc using hcoeff
  refine ⟨∑ n ∈ P.support, Polynomial.C (c n) * Polynomial.X ^ n, ?_⟩
  ext n
  rw [Polynomial.coeff_map, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hn : n ∈ P.support
  · rw [Finset.sum_eq_single n]
    · simp [hc n]
    · intro b _ hbn; simp [Ne.symm hbn]
    · intro h; exact absurd hn h
  · rw [Finset.sum_eq_zero]
    · rw [map_zero]
      exact (Polynomial.notMem_support_iff.mp hn).symm
    · intro b hb
      have hnb : n ≠ b := fun h => hn (h ▸ hb)
      simp [hnb]

private lemma prod_frobAut_fixed (g : E[X]) :
    (∏ i : Fin (Module.finrank F E), g.map ((frobAut F E ^ (i : ℕ)).toRingHom)).map
        (frobAut F E).toRingHom =
      ∏ i : Fin (Module.finrank F E), g.map ((frobAut F E ^ (i : ℕ)).toRingHom) := by
  set k := Module.finrank F E
  have hk : 0 < k := Module.finrank_pos
  rw [Polynomial.map_prod]
  let e : Fin k ≃ Fin k :=
    { toFun := fun i => ⟨(i.1 + 1) % k, Nat.mod_lt _ hk⟩
      invFun := fun i => ⟨(i.1 + (k - 1)) % k, Nat.mod_lt _ hk⟩
      left_inv := fun i => by
        ext
        dsimp only
        rw [Nat.mod_add_mod]
        have : i.1 + 1 + (k - 1) = i.1 + k := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
      right_inv := fun i => by
        ext
        dsimp only
        rw [Nat.mod_add_mod]
        have : i.1 + (k - 1) + 1 = i.1 + k := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.2] }
  refine Fintype.prod_equiv e _ _ fun i => ?_
  rw [Polynomial.map_map]
  congr 1
  ext x
  change frobAut F E ((frobAut F E ^ (i : ℕ)) x) = (frobAut F E ^ ((i.1 + 1) % k)) x
  rw [frobAut_pow_mod, pow_succ', AlgEquiv.mul_apply]

/-- The polynomial norm `N_{E[X]/F[X]}(g)` defined by `∏_{i < [E:F]} g^{σ^i}` descending to `F[X]`. -/
private noncomputable def normPolyFun (g : E[X]) : F[X] :=
  (exists_preimage_map_of_frobAut_fixed F E _ (prod_frobAut_fixed F E g)).choose

private lemma normPolyFun_map (g : E[X]) :
    (normPolyFun F E g).map (algebraMap F E) =
      ∏ i : Fin (Module.finrank F E), g.map ((frobAut F E ^ (i : ℕ)).toRingHom) :=
  (exists_preimage_map_of_frobAut_fixed F E _ (prod_frobAut_fixed F E g)).choose_spec

/-- The polynomial norm as a monoid homomorphism `E[X] →* F[X]`. -/
private noncomputable def normPoly : E[X] →* F[X] where
  toFun := normPolyFun F E
  map_one' := by
    apply Polynomial.map_injective (algebraMap F E) (algebraMap F E).injective
    rw [normPolyFun_map, Polynomial.map_one]
    simp
  map_mul' g₁ g₂ := by
    apply Polynomial.map_injective (algebraMap F E) (algebraMap F E).injective
    rw [normPolyFun_map, Polynomial.map_mul, normPolyFun_map, normPolyFun_map, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Polynomial.map_mul]

private lemma normPoly_map (g : E[X]) :
    (normPoly F E g).map (algebraMap F E) =
      ∏ i : Fin (Module.finrank F E), g.map ((frobAut F E ^ (i : ℕ)).toRingHom) :=
  normPolyFun_map F E g

private lemma normPoly_monic {g : E[X]} (hg : g.Monic) : (normPoly F E g).Monic := by
  have hm : ((normPoly F E g).map (algebraMap F E)).Monic := by
    rw [normPoly_map]
    exact Polynomial.monic_prod_of_monic _ _ fun i _ => hg.map _
  have hlc : (algebraMap F E) (normPoly F E g).leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_map_of_injective (algebraMap F E).injective, hm.leadingCoeff]
  exact (algebraMap F E).injective (hlc.trans (map_one _).symm)

private lemma normPoly_natDegree {g : E[X]} (hg : g.Monic) :
    (normPoly F E g).natDegree = Module.finrank F E * g.natDegree := by
  rw [← Polynomial.natDegree_map_eq_of_injective (algebraMap F E).injective, normPoly_map,
    Polynomial.natDegree_prod_of_monic _ _ (fun i _ => hg.map _)]
  simp

private lemma normPoly_map_frobAut (g : E[X]) :
    normPoly F E (g.map (frobAut F E).toRingHom) = normPoly F E g := by
  apply Polynomial.map_injective (algebraMap F E) (algebraMap F E).injective
  rw [normPoly_map, normPoly_map, ← prod_frobAut_fixed F E g, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Polynomial.map_map, Polynomial.map_map]
  congr 1
  ext x
  change (frobAut F E ^ (i : ℕ)) (frobAut F E x) = frobAut F E ((frobAut F E ^ (i : ℕ)) x)
  rw [← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, ← pow_succ, ← pow_succ']

private lemma normPoly_map_algebraMap (f : F[X]) :
    normPoly F E (f.map (algebraMap F E)) = f ^ Module.finrank F E := by
  apply Polynomial.map_injective (algebraMap F E) (algebraMap F E).injective
  rw [normPoly_map, Polynomial.map_pow]
  have hfix : ∀ i : Fin (Module.finrank F E),
      (f.map (algebraMap F E)).map ((frobAut F E ^ (i : ℕ)).toRingHom) =
        f.map (algebraMap F E) := by
    intro i
    rw [Polynomial.map_map]
    congr 1
    ext a
    exact (frobAut F E ^ (i : ℕ)).commutes a
  calc ∏ i : Fin (Module.finrank F E),
        (f.map (algebraMap F E)).map ((frobAut F E ^ (i : ℕ)).toRingHom)
      = ∏ _i : Fin (Module.finrank F E), f.map (algebraMap F E) :=
        Finset.prod_congr rfl fun i _ => hfix i
    _ = f.map (algebraMap F E) ^ Module.finrank F E := by simp

omit [Fintype F] [Fintype E] in
private lemma dvd_of_map_dvd_map {C h : F[X]} (hC : C.Monic)
    (hdvd : C.map (algebraMap F E) ∣ h.map (algebraMap F E)) : C ∣ h := by
  rw [← Polynomial.modByMonic_eq_zero_iff_dvd hC]
  apply Polynomial.map_injective (algebraMap F E) (algebraMap F E).injective
  rw [Polynomial.map_zero, Polynomial.map_modByMonic (algebraMap F E) hC,
    Polynomial.modByMonic_eq_zero_iff_dvd (hC.map _)]
  exact hdvd

private lemma normPoly_sub_dvd_of_dvd {C g₁ g₂ : E[X]} {C₀ : F[X]} (hC₀ : C₀.Monic)
    (hC : C = C₀.map (algebraMap F E)) (hd : C ∣ g₁ - g₂) :
    C₀ ∣ normPoly F E g₁ - normPoly F E g₂ := by
  apply dvd_of_map_dvd_map F E hC₀
  rw [Polynomial.map_sub, normPoly_map, normPoly_map, ← hC]
  have hcong : ∀ i : Fin (Module.finrank F E),
      Ideal.Quotient.mk (Ideal.span {C}) (g₁.map ((frobAut F E ^ (i : ℕ)).toRingHom)) =
        Ideal.Quotient.mk (Ideal.span {C}) (g₂.map ((frobAut F E ^ (i : ℕ)).toRingHom)) := by
    intro i
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, ← Polynomial.map_sub]
    obtain ⟨q, hq⟩ := hd
    refine ⟨q.map ((frobAut F E ^ (i : ℕ)).toRingHom), ?_⟩
    rw [hq, Polynomial.map_mul, hC, Polynomial.map_map]
    congr 1
    congr 1
    ext a
    exact (frobAut F E ^ (i : ℕ)).commutes a
  have hprod_eq : Ideal.Quotient.mk (Ideal.span {C})
      (∏ i : Fin (Module.finrank F E), g₁.map ((frobAut F E ^ (i : ℕ)).toRingHom)) =
      Ideal.Quotient.mk (Ideal.span {C})
        (∏ i : Fin (Module.finrank F E), g₂.map ((frobAut F E ^ (i : ℕ)).toRingHom)) := by
    rw [map_prod, map_prod]
    exact Finset.prod_congr rfl fun i _ => hcong i
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hprod_eq)

/-- The descended norm homomorphism `(E[X] / (C_E)) →* (F[X] / (C))`. -/
private noncomputable def normQuot {C : F[X]} (hC : C.Monic) :
    (E[X] ⧸ Ideal.span {C.map (algebraMap F E)}) →* (F[X] ⧸ Ideal.span {C}) where
  toFun x := Quotient.liftOn x
    (fun g => Ideal.Quotient.mk (Ideal.span {C}) (normPoly F E g))
    (fun g₁ g₂ hrel => by
      have hd : C.map (algebraMap F E) ∣ g₁ - g₂ := by
        have hmk : Ideal.Quotient.mk (Ideal.span {C.map (algebraMap F E)}) g₁ =
            Ideal.Quotient.mk (Ideal.span {C.map (algebraMap F E)}) g₂ :=
          Quotient.sound hrel
        exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hmk)
      exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr
        (normPoly_sub_dvd_of_dvd F E hC rfl hd)))
  map_one' := by
    change Ideal.Quotient.mk (Ideal.span {C}) (normPoly F E 1) = 1
    rw [map_one, map_one]
  map_mul' x y := by
    obtain ⟨g₁, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨g₂, rfl⟩ := Ideal.Quotient.mk_surjective y
    change Ideal.Quotient.mk (Ideal.span {C}) (normPoly F E (g₁ * g₂)) =
      Ideal.Quotient.mk (Ideal.span {C}) (normPoly F E g₁) *
        Ideal.Quotient.mk (Ideal.span {C}) (normPoly F E g₂)
    rw [map_mul, map_mul]

private lemma normQuot_mk {C : F[X]} (hC : C.Monic) (g : E[X]) :
    normQuot F E hC (Ideal.Quotient.mk (Ideal.span {C.map (algebraMap F E)}) g) =
      Ideal.Quotient.mk (Ideal.span {C}) (normPoly F E g) :=
  rfl

private lemma isUnit_normQuot_iff {C : F[X]} (hC : C.Monic)
    (x : E[X] ⧸ Ideal.span {C.map (algebraMap F E)}) :
    IsUnit (normQuot F E hC x) ↔ IsUnit x := by
  constructor
  · intro hu
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [normQuot_mk] at hu
    obtain ⟨y, hy⟩ := hu.exists_right_inv
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hd : C ∣ normPoly F E g * b - 1 := by
      have : Ideal.Quotient.mk (Ideal.span {C}) (normPoly F E g * b) =
          Ideal.Quotient.mk (Ideal.span {C}) 1 := by
        simpa [map_mul, map_one] using hy
      exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp this)
    obtain ⟨c, hc⟩ := hd
    have hmap : (normPoly F E g).map (algebraMap F E) * b.map (algebraMap F E) - 1 =
        C.map (algebraMap F E) * c.map (algebraMap F E) := by
      have := congrArg (Polynomial.map (algebraMap F E)) hc
      simpa [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_one] using this
    have hg_dvd : g ∣ (normPoly F E g).map (algebraMap F E) := by
      rw [normPoly_map]
      have hk : 0 < Module.finrank F E := Module.finrank_pos
      have h0 : g = g.map (frobRingHom F E (⟨0, hk⟩ : Fin (Module.finrank F E))) := by
        change g = g.map (frobRingHom F E 0)
        rw [frobRingHom_zero, Polynomial.map_id]
      conv_lhs => rw [h0]
      exact Finset.dvd_prod_of_mem
        (fun i : Fin (Module.finrank F E) => g.map (frobRingHom F E i))
        (Finset.mem_univ (⟨0, hk⟩ : Fin (Module.finrank F E)))
    obtain ⟨r, hr⟩ := hg_dvd
    have hinv : Ideal.Quotient.mk (Ideal.span {C.map (algebraMap F E)}) g *
        Ideal.Quotient.mk (Ideal.span {C.map (algebraMap F E)}) (r * b.map (algebraMap F E)) = 1 := by
      rw [← map_mul, ← map_one (Ideal.Quotient.mk (Ideal.span {C.map (algebraMap F E)})),
        Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact ⟨c.map (algebraMap F E), by rw [← hmap, hr]; ring⟩
    exact isUnit_iff_exists_inv.mpr ⟨_, hinv⟩
  · intro hu
    exact hu.map (normQuot F E hC)

/-- Lift a multiplicative character `χ` mod `C` over `F` to `χ_E := χ ∘ N` mod `C_E` over `E`. -/
private noncomputable def liftMulChar {C : F[X]} (hC : C.Monic)
    (χ : MulChar (F[X] ⧸ Ideal.span {C}) ℂ) :
    MulChar (E[X] ⧸ Ideal.span {C.map (algebraMap F E)}) ℂ where
  toFun x := χ (normQuot F E hC x)
  map_one' := by rw [map_one, map_one]
  map_mul' x y := by rw [map_mul, map_mul]
  map_nonunit' x hx := χ.map_nonunit (by rwa [isUnit_normQuot_iff F E hC])

private lemma liftMulChar_mk {C : F[X]} (hC : C.Monic)
    (χ : MulChar (F[X] ⧸ Ideal.span {C}) ℂ) (g : E[X]) :
    liftMulChar F E hC χ (Ideal.Quotient.mk (Ideal.span {C.map (algebraMap F E)}) g) =
      χ (Ideal.Quotient.mk (Ideal.span {C}) (normPoly F E g)) :=
  rfl

/-- Over a finite field `F`, any squarefree monic polynomial `C` is separable. -/
private lemma separable_of_squarefree {C : F[X]} (hC : C.Monic) (hsq : Squarefree C) :
    C.Separable := by
  have hnd : (normalizedFactors C).Nodup :=
    (squarefree_iff_nodup_normalizedFactors hC.ne_zero).mp hsq
  have hfac : C = ∏ P ∈ (normalizedFactors C).toFinset, P := by
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnd,
      Multiset.map_id', prod_normalizedFactors_eq hC.ne_zero, hC.normalize_eq_self]
  rw [hfac]
  have hirr : ∀ P ∈ (normalizedFactors C).toFinset, P.Monic ∧ Irreducible P := by
    intro P hP
    rw [Multiset.mem_toFinset] at hP
    refine ⟨?_, irreducible_of_normalized_factor P hP⟩
    rw [← normalize_normalized_factor P hP]
    exact Polynomial.monic_normalize (irreducible_of_normalized_factor P hP).ne_zero
  generalize hs : (normalizedFactors C).toFinset = s at hirr ⊢
  clear hs hfac hnd hsq hC C
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.separable_one]
  | insert P s hP ih =>
    rw [Finset.prod_insert hP]
    have hP_irr := hirr P (Finset.mem_insert_self _ _)
    have hs_irr : ∀ Q ∈ s, Q.Monic ∧ Irreducible Q :=
      fun Q hQ => hirr Q (Finset.mem_insert_of_mem hQ)
    have hP_sep : P.Separable := PerfectField.separable_of_irreducible hP_irr.2
    have hs_sep : (∏ Q ∈ s, Q).Separable := ih hs_irr
    have hcop : IsCoprime P (∏ Q ∈ s, Q) := by
      refine IsCoprime.prod_right fun Q hQ => ?_
      have hQ_irr := hs_irr Q hQ
      have hne : P ≠ Q := fun h => hP (h ▸ hQ)
      exact hP_irr.2.prime.coprime_iff_not_dvd.mpr fun hd =>
        hne (Polynomial.eq_of_monic_of_associated hP_irr.1 hQ_irr.1
          (hP_irr.2.associated_of_dvd hQ_irr.2 hd))
    exact hP_sep.mul hs_sep hcop

/-- If `C` is monic squarefree and splits over `E`, then `normQuot : (E[X]/(C_E)) → (F[X]/(C))`
is surjective on units, so `liftMulChar χ ≠ 1` whenever `χ ≠ 1`. -/
private lemma liftMulChar_ne_one {C : F[X]} (hC : C.Monic) (hsq : Squarefree C)
    (hsplit : (C.map (algebraMap F E)).Splits)
    {χ : MulChar (F[X] ⧸ Ideal.span {C}) ℂ} (hχ : χ ≠ 1) :
    liftMulChar F E hC χ ≠ 1 := by
  set CE := C.map (algebraMap F E) with hCE_def
  have hCE_monic : CE.Monic := hC.map _
  have hCE_sep : CE.Separable := (separable_of_squarefree F hC hsq).map
  have hCE_nodup : CE.roots.Nodup := Polynomial.nodup_roots hCE_sep
  have hCE_prod : CE = (CE.roots.map (fun a => Polynomial.X - Polynomial.C a)).prod :=
    hsplit.eq_prod_roots_of_monic hCE_monic
  set Rset : Finset E := CE.roots.toFinset
  set k := Module.finrank F E
  have hk : 0 < k := Module.finrank_pos
  set q := Fintype.card F
  have hq1 : 1 < q := Fintype.one_lt_card
  -- `frobAut` permutes `Rset`.
  have hfrob_mem : ∀ a ∈ Rset, frobAut F E a ∈ Rset := by
    intro a ha
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hCE_monic.ne_zero, Polynomial.IsRoot] at ha ⊢
    have hfix : CE.map (frobAut F E).toRingHom = CE := by
      rw [hCE_def, Polynomial.map_map]
      congr 1; ext c; exact (frobAut F E).commutes c
    have hev := Polynomial.eval_map_apply (f := (frobAut F E).toRingHom) (p := CE) (x := a)
    rw [hfix] at hev
    change CE.eval ((frobAut F E).toRingHom a) = 0
    rw [hev, ha, map_zero]
  have hfrob_pow_mem : ∀ (i : ℕ) (a : E), a ∈ Rset → (frobAut F E ^ i) a ∈ Rset := by
    intro i
    induction i with
    | zero => intro a ha; simpa using ha
    | succ i ih =>
      intro a ha
      rw [pow_succ', AlgEquiv.mul_apply]
      exact hfrob_mem _ (ih a ha)
  -- Pick `u ∈ (F[X]/(C))ˣ` with `χ u ≠ 1`.
  have hne : ∃ u : (F[X] ⧸ Ideal.span {C})ˣ, χ u ≠ 1 := by
    by_contra hall
    push Not at hall
    apply hχ
    ext u
    simpa using hall u
  obtain ⟨u, hu⟩ := hne
  obtain ⟨h, hh⟩ := Ideal.Quotient.mk_surjective (u : F[X] ⧸ Ideal.span {C})
  -- `h.map ι` is nonzero at every root of `CE`.
  have hh_ne : ∀ a ∈ Rset, (h.map (algebraMap F E)).eval a ≠ 0 := by
    intro a ha h0
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hCE_monic.ne_zero] at ha
    obtain ⟨y, hy⟩ := u.isUnit.exists_right_inv
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective y
    have h1 : Ideal.Quotient.mk (Ideal.span {C}) (h * b) = 1 := by
      rw [map_mul, hh, hb, hy]
    have hd : C ∣ h * b - 1 :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h1)
    obtain ⟨c, hc⟩ := hd
    have hmap := congrArg (fun p => (p.map (algebraMap F E)).eval a) hc
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_one, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_one] at hmap
    rw [h0, zero_mul, zero_sub, ← hCE_def, ha.eq_zero, zero_mul] at hmap
    exact neg_ne_zero.mpr one_ne_zero hmap
  -- For each `a : E`, let `orbit a` be its `frobAut`-orbit.
  let orbit : E → Finset E := fun a => (Finset.range k).image (fun i => (frobAut F E ^ i) a)
  have horbit_self : ∀ a : E, a ∈ orbit a := fun a =>
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hk, by simp⟩
  have horbit_pow : ∀ (a : E) (i : ℕ), (frobAut F E ^ i) a ∈ orbit a := fun a i =>
    Finset.mem_image.mpr ⟨i % k, Finset.mem_range.mpr (Nat.mod_lt i hk),
      congrArg (fun φ : E ≃ₐ[F] E => φ a) (frobAut_pow_mod F E i)⟩
  have horbit_eq : ∀ {a b : E}, b ∈ orbit a → orbit b = orbit a := by
    intro a b hb
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hb
    ext x
    simp only [orbit, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨i, _, rfl⟩
      refine ⟨(i + r) % k, Nat.mod_lt _ hk, ?_⟩
      rw [frobAut_pow_mod, pow_add, AlgEquiv.mul_apply]
    · rintro ⟨j, _, rfl⟩
      refine ⟨(j + (k - r % k)) % k, Nat.mod_lt _ hk, ?_⟩
      rw [frobAut_pow_mod, ← AlgEquiv.mul_apply, ← pow_add]
      have hmod : (j + (k - r % k) + r) % k = j % k := by
        have hr : r % k < k := Nat.mod_lt r hk
        have h1 : j + (k - r % k) + r = j + k * (r / k + 1) := by
          rw [mul_add, mul_one]
          have := Nat.div_add_mod r k
          omega
        rw [h1, Nat.add_mul_mod_self_left]
      rw [← frobAut_pow_mod F E (j + (k - r % k) + r), hmod, frobAut_pow_mod]
  -- Minimal period of `a` under `frobAut`.
  have hperiod : ∀ a : E, ∃ d : ℕ, 1 ≤ d ∧ d ∣ k ∧ (orbit a).card = d ∧
      (∀ i : ℕ, (frobAut F E ^ i) a = a ↔ d ∣ i) := by
    intro a
    have hex : ∃ n : ℕ, 1 ≤ n ∧ (frobAut F E ^ n) a = a :=
      ⟨k, hk, by rw [frobAut_pow_finrank]; rfl⟩
    let d := Nat.find hex
    have hd_spec : 1 ≤ d ∧ (frobAut F E ^ d) a = a := Nat.find_spec hex
    have hd_min : ∀ m : ℕ, 1 ≤ m → m < d → (frobAut F E ^ m) a ≠ a :=
      fun m hm hlt hEq => Nat.find_min hex hlt ⟨hm, hEq⟩
    have hiff : ∀ i : ℕ, (frobAut F E ^ i) a = a ↔ d ∣ i := by
      intro i
      constructor
      · intro hi
        by_contra hndvd
        have hrem_pos : 1 ≤ i % d := by
          have := Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero hndvd)
          omega
        have hrem_lt : i % d < d := Nat.mod_lt i (by omega)
        have hrem_eq : (frobAut F E ^ (i % d)) a = a := by
          have hdiv : d * (i / d) + i % d = i := Nat.div_add_mod i d
          have hfix_mul : ∀ t : ℕ, (frobAut F E ^ (d * t)) a = a := by
            intro t
            induction t with
            | zero => simp
            | succ t iht =>
              rw [Nat.mul_succ, pow_add, AlgEquiv.mul_apply, hd_spec.2, iht]
          have hstep : (frobAut F E ^ (i % d)) ((frobAut F E ^ (d * (i / d))) a) = a := by
            rw [← AlgEquiv.mul_apply, ← pow_add, add_comm, hdiv, hi]
          rwa [hfix_mul (i / d)] at hstep
        exact hd_min (i % d) hrem_pos hrem_lt hrem_eq
      · rintro ⟨t, rfl⟩
        induction t with
        | zero => simp
        | succ t iht => rw [Nat.mul_succ, pow_add, AlgEquiv.mul_apply, hd_spec.2, iht]
    have hdk : d ∣ k := (hiff k).mp (by rw [frobAut_pow_finrank]; rfl)
    have hcard : (orbit a).card = d := by
      have himg : orbit a = (Finset.range d).image (fun i => (frobAut F E ^ i) a) := by
        ext x
        simp only [orbit, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨i, _, rfl⟩
          refine ⟨i % d, Nat.mod_lt i (by omega), ?_⟩
          have hdiv : d * (i / d) + i % d = i := Nat.div_add_mod i d
          have hmul : (frobAut F E ^ (d * (i / d))) a = a := (hiff _).mpr (dvd_mul_right d _)
          conv_rhs => rw [← hdiv, add_comm, pow_add, AlgEquiv.mul_apply, hmul]
        · rintro ⟨i, hi, rfl⟩
          have hik : i < k := lt_of_lt_of_le hi (Nat.le_of_dvd hk hdk)
          exact ⟨i, hik, rfl⟩
      rw [himg, Finset.card_image_of_injOn, Finset.card_range]
      intro i hi j hj hij
      rw [Finset.mem_coe, Finset.mem_range] at hi hj
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hdiff : (frobAut F E ^ (j - i)) a = a := by
          apply (frobAut F E ^ i).injective
          rw [← AlgEquiv.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le]
          exact hij.symm
        exact hd_min (j - i) (by omega) (by omega) hdiff
      · have hdiff : (frobAut F E ^ (i - j)) a = a := by
          apply (frobAut F E ^ j).injective
          rw [← AlgEquiv.mul_apply, ← pow_add, Nat.add_sub_cancel' hgt.le]
          exact hij
        exact hd_min (i - j) (by omega) (by omega) hdiff
    exact ⟨d, hd_spec.1, hdk, hcard, hiff⟩
  -- For each `a ∈ Rset`, pick `y a : Eˣ` whose relative norm equals `(h.map ι).eval a`.
  have hy_exists : ∀ a ∈ Rset, ∃ y : E,
      ∏ m ∈ Finset.range (k / (orbit a).card),
        (frobAut F E ^ (m * (orbit a).card)) y = (h.map (algebraMap F E)).eval a := by
    intro a ha
    obtain ⟨d, hd1, hdk, hcard, hiff⟩ := hperiod a
    rw [hcard]
    set w := (h.map (algebraMap F E)).eval a
    have hw_ne : w ≠ 0 := hh_ne a ha
    have hw_fix : w ^ (q ^ d) = w := by
      have hfix : (frobAut F E ^ d) w = w := by
        have hmap_fix : (h.map (algebraMap F E)).map (frobAut F E ^ d).toRingHom =
            h.map (algebraMap F E) := by
          rw [Polynomial.map_map]; congr 1; ext c; exact (frobAut F E ^ d).commutes c
        have hev := Polynomial.eval_map_apply (f := frobRingHom F E d)
          (p := h.map (algebraMap F E)) (x := a)
        rw [hmap_fix, frobRingHom_apply, (hiff d).mpr dvd_rfl] at hev
        exact hev.symm
      rwa [frobAut_pow_apply] at hfix
    have hqd_pos : 1 < q ^ d := one_lt_pow₀ hq1 (by omega)
    have hqk_pos : 1 < q ^ k := one_lt_pow₀ hq1 hk.ne'
    have hpow_dvd : (q ^ d - 1) ∣ (q ^ k - 1) := by
      obtain ⟨t, ht⟩ := hdk
      rw [ht, pow_mul]
      exact Nat.sub_one_dvd_pow_sub_one (q ^ d) t
    have hcard_E : Fintype.card Eˣ = q ^ k - 1 := by
      rw [Fintype.card_units, Module.card_eq_pow_finrank (K := F) (V := E)]
    obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := Eˣ)
    have hζ_ord : orderOf ζ = q ^ k - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hζ, Nat.card_eq_fintype_card, hcard_E]
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hζ (Units.mk0 w hw_ne))
    have hn_nat : ∃ r : ℕ, ζ ^ r = Units.mk0 w hw_ne := by
      have hpos : 0 < orderOf ζ := by rw [hζ_ord]; omega
      refine ⟨(n % (orderOf ζ : ℤ)).toNat, ?_⟩
      have hnonneg : 0 ≤ n % (orderOf ζ : ℤ) := Int.emod_nonneg n (by omega)
      rw [← zpow_natCast, Int.toNat_of_nonneg hnonneg, zpow_mod_orderOf, hn]
    obtain ⟨r, hr⟩ := hn_nat
    have hw_pow : (Units.mk0 w hw_ne) ^ (q ^ d - 1) = 1 := by
      ext
      simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
      apply mul_right_cancel₀ hw_ne
      rw [one_mul, ← pow_succ, Nat.sub_add_cancel (by omega), hw_fix]
    have hord_dvd : (q ^ k - 1) ∣ r * (q ^ d - 1) := by
      rw [← hζ_ord, orderOf_dvd_iff_pow_eq_one, pow_mul, hr, hw_pow]
    obtain ⟨t, ht⟩ := hpow_dvd
    have hM_dvd_r : t ∣ r := by
      have h1 : t * (q ^ d - 1) ∣ r * (q ^ d - 1) := by rwa [mul_comm, ← ht]
      exact (mul_dvd_mul_iff_right (by omega : q ^ d - 1 ≠ 0)).mp h1
    obtain ⟨s, hs⟩ := hM_dvd_r
    refine ⟨((ζ ^ s : Eˣ) : E), ?_⟩
    have hsum_geom : ∑ m ∈ Finset.range (k / d), q ^ (m * d) = t := by
      have hgs := Nat.geomSum_eq hqd_pos (k / d)
      have hpow_kd : (q ^ d) ^ (k / d) = q ^ k := by
        rw [← pow_mul, Nat.mul_div_cancel' hdk]
      rw [hpow_kd] at hgs
      have hrew : ∑ m ∈ Finset.range (k / d), q ^ (m * d) =
          ∑ m ∈ Finset.range (k / d), (q ^ d) ^ m := by
        refine Finset.sum_congr rfl fun m _ => by rw [mul_comm, pow_mul]
      rw [hrew, hgs, ht, Nat.mul_div_cancel_left _ (by omega : 0 < q ^ d - 1)]
    have hprod_eq : ∏ m ∈ Finset.range (k / d), (frobAut F E ^ (m * d)) ((ζ ^ s : Eˣ) : E) =
        ((ζ ^ (s * t) : Eˣ) : E) := by
      simp_rw [frobAut_pow_apply]
      rw [Finset.prod_pow_eq_pow_sum, hsum_geom]
      simp [← pow_mul]
    rw [hprod_eq, mul_comm, ← hs, hr, Units.val_mk0]
  -- Define target values on `Rset`: `y a` at the canonical representative of `orbit a`, `1` elsewhere.
  let rep : Finset E → E := fun s => if hs : s.Nonempty then hs.choose else 0
  have hrep_mem : ∀ a : E, rep (orbit a) ∈ orbit a := fun a => by
    simp only [rep, show (orbit a).Nonempty from ⟨a, horbit_self a⟩, ↓reduceDIte]
    exact (⟨a, horbit_self a⟩ : (orbit a).Nonempty).choose_spec
  let v' : E → E := fun a =>
    if ha : a ∈ Rset then
      if a = rep (orbit a) then (hy_exists a ha).choose else 1
    else 1
  let g : E[X] := Lagrange.interpolate Rset id v'
  have hg_eval : ∀ a ∈ Rset, g.eval a = v' a := fun a ha =>
    Lagrange.eval_interpolate_at_node v' (Function.injective_id.injOn) ha
  -- Show `((normPoly F E g).map ι).eval a = (h.map ι).eval a` for every `a ∈ Rset`.
  have heval_rep : ∀ a ∈ Rset, a = rep (orbit a) →
      ((normPoly F E g).map (algebraMap F E)).eval a = (h.map (algebraMap F E)).eval a := by
    intro a ha harep
    obtain ⟨d, hd1, hdk, hcard, hiff⟩ := hperiod a
    rw [normPoly_map, Polynomial.eval_prod]
    have hterm : ∀ i : Fin k,
        (g.map (frobRingHom F E i)).eval a =
          (frobAut F E ^ (i : ℕ)) (g.eval ((frobAut F E ^ (k - (i : ℕ))) a)) := by
      intro i
      have ha_eq : frobRingHom F E i ((frobAut F E ^ (k - (i : ℕ))) a) = a := by
        rw [frobRingHom_apply, ← AlgEquiv.mul_apply, ← pow_add, Nat.add_sub_cancel' i.2.le,
          frobAut_pow_finrank]
        rfl
      conv_lhs => rw [← ha_eq]
      exact Polynomial.eval_map_apply (f := frobRingHom F E i) (p := g) _
    simp_rw [hterm]
    -- Factor `i : Fin k` into `d ∣ i` vs `¬ (d ∣ i)`.
    have hnot_dvd : ∀ i : Fin k, ¬ (d ∣ (i : ℕ)) →
        (frobAut F E ^ (i : ℕ)) (g.eval ((frobAut F E ^ (k - (i : ℕ))) a)) = 1 := by
      intro i hi
      set b := (frobAut F E ^ (k - (i : ℕ))) a
      have hb_R : b ∈ Rset := hfrob_pow_mem _ a ha
      have hb_orb : b ∈ orbit a := horbit_pow a _
      have hb_ne : b ≠ rep (orbit b) := by
        rw [horbit_eq hb_orb, ← harep]
        intro hba
        have hki : d ∣ k - (i : ℕ) := (hiff _).mp hba
        have hdi : d ∣ (i : ℕ) := by
          have hdk' : d ∣ (k - (i : ℕ)) + (i : ℕ) := by rwa [Nat.sub_add_cancel i.2.le]
          exact (Nat.dvd_add_right hki).mp hdk'
        exact hi hdi
      rw [hg_eval b hb_R]
      simp only [v', hb_R, hb_ne, ↓reduceDIte, ↓reduceIte, map_one]
    rw [← Finset.prod_filter_of_ne (p := fun i : Fin k => d ∣ (i : ℕ)) (fun i _ hne => by
      by_contra hnd; exact hne (hnot_dvd i hnd))]
    have hbij : ∏ i ∈ Finset.univ.filter (fun i : Fin k => d ∣ (i : ℕ)),
          (frobAut F E ^ (i : ℕ)) (g.eval ((frobAut F E ^ (k - (i : ℕ))) a)) =
        ∏ m ∈ Finset.range (k / d),
          (frobAut F E ^ (m * d)) ((hy_exists a ha).choose) := by
      symm
      refine Finset.prod_bij (fun m hm => ⟨m * d, by
        rw [Finset.mem_range] at hm
        calc m * d < (k / d) * d := Nat.mul_lt_mul_of_pos_right hm (by omega)
          _ = k := Nat.div_mul_cancel hdk⟩) ?_ ?_ ?_ ?_
      · intro m hm
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, dvd_mul_left d m⟩
      · intro m₁ _ m₂ _ heq
        have hval : m₁ * d = m₂ * d := congrArg Fin.val heq
        exact Nat.eq_of_mul_eq_mul_right (by omega) hval
      · intro i hi
        rw [Finset.mem_filter] at hi
        obtain ⟨m, hm⟩ := hi.2
        have hmlt : m < k / d := by
          have : d * m < d * (k / d) := by rw [← hm, Nat.mul_div_cancel' hdk]; exact i.2
          exact Nat.lt_of_mul_lt_mul_left this
        refine ⟨m, Finset.mem_range.mpr hmlt, ?_⟩
        ext; dsimp only; exact (mul_comm m d).trans hm.symm
      · intro m hm
        dsimp only
        have hki_eq : (frobAut F E ^ (k - m * d)) a = a := by
          rw [hiff]
          exact Nat.dvd_sub hdk (dvd_mul_left d m)
        rw [hki_eq, hg_eval a ha]
        dsimp only [v']
        split_ifs
        rfl
    rw [hbij, ← hcard]
    exact (hy_exists a ha).choose_spec
  have heval_all : ∀ a ∈ Rset,
      ((normPoly F E g).map (algebraMap F E)).eval a = (h.map (algebraMap F E)).eval a := by
    intro a ha
    set a₀ := rep (orbit a)
    have ha₀_orb : a₀ ∈ orbit a := hrep_mem a
    have ha_orb : a ∈ orbit a₀ := by rw [horbit_eq ha₀_orb]; exact horbit_self a
    obtain ⟨r, _, hr⟩ := Finset.mem_image.mp ha_orb
    have ha₀_R : a₀ ∈ Rset := by
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp ha₀_orb
      rw [← hj]
      exact hfrob_pow_mem j a ha
    have ha₀_rep : a₀ = rep (orbit a₀) := by rw [horbit_eq ha₀_orb]
    have hbase := heval_rep a₀ ha₀_R ha₀_rep
    have hfix_map : ∀ p : F[X],
        (p.map (algebraMap F E)).eval ((frobAut F E ^ r) a₀) =
          (frobAut F E ^ r) ((p.map (algebraMap F E)).eval a₀) := by
      intro p
      have hpm : (p.map (algebraMap F E)).map (frobRingHom F E r) =
          p.map (algebraMap F E) := by
        rw [Polynomial.map_map]; congr 1; ext c; exact (frobAut F E ^ r).commutes c
      have hev := Polynomial.eval_map_apply (f := frobRingHom F E r)
        (p := p.map (algebraMap F E)) (x := a₀)
      rw [hpm] at hev
      simpa [frobRingHom_apply] using hev
    rw [← hr, hfix_map (normPoly F E g), hfix_map h, hbase]
  -- Hence `CE ∣ (normPoly g - h).map ι`, so `C ∣ normPoly g - h`, so `normQuot (mk g) = u`.
  have hdvd_CE : CE ∣ (normPoly F E g - h).map (algebraMap F E) := by
    rw [hCE_prod]
    have hprod_fin : (CE.roots.map (fun a => Polynomial.X - Polynomial.C a)).prod =
        ∏ a ∈ Rset, (Polynomial.X - Polynomial.C a) := by
      rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hCE_nodup]
    rw [hprod_fin]
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro a _ b _ hab
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab))
    · intro a ha
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.map_sub, Polynomial.eval_sub,
        heval_all a ha, sub_self]
  have hdvd_C : C ∣ normPoly F E g - h := dvd_of_map_dvd_map F E hC hdvd_CE
  have hnq : normQuot F E hC (Ideal.Quotient.mk (Ideal.span {CE}) g) = u := by
    rw [normQuot_mk, ← hh, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    exact hdvd_C
  have hg_unit : IsUnit (Ideal.Quotient.mk (Ideal.span {CE}) g) :=
    (isUnit_normQuot_iff F E hC _).mp (hnq ▸ u.isUnit)
  intro h1
  have hv := congrArg (fun ψ : MulChar (E[X] ⧸ Ideal.span {CE}) ℂ =>
      ψ (Ideal.Quotient.mk (Ideal.span {CE}) g)) h1
  change χ (normQuot F E hC (Ideal.Quotient.mk (Ideal.span {CE}) g)) =
      (1 : MulChar (E[X] ⧸ Ideal.span {CE}) ℂ) (Ideal.Quotient.mk (Ideal.span {CE}) g) at hv
  rw [hnq, MulChar.one_apply hg_unit] at hv
  exact hu hv

/-! ### Orbit splitting of irreducible polynomials and the exact base-change trace identity -/

/-- Exact base-change trace identity: for any finite extension `E / F` of degree `k = [E : F]`
and any `n ≥ 1`,
`∑_{g ∈ ℳ_n(E)} Λ_E(g) χ_E(g) = ∑_{f ∈ ℳ_{k*n}(F)} Λ_F(f) χ(f)`. -/
private lemma sum_vonMangoldt_liftMulChar {C : F[X]} (hC : C.Monic)
    (χ : MulChar (F[X] ⧸ Ideal.span {C}) ℂ) (n : ℕ) (hn : 1 ≤ n) :
    ∑ g ∈ monicFinset E n,
        (vonMangoldt g : ℂ) *
          liftMulChar F E hC χ (Ideal.Quotient.mk (Ideal.span {C.map (algebraMap F E)}) g) =
      ∑ f ∈ monicFinset F (Module.finrank F E * n),
        (vonMangoldt f : ℂ) * χ (Ideal.Quotient.mk (Ideal.span {C}) f) := by
  set k := Module.finrank F E
  have hk : 0 < k := Module.finrank_pos
  set q := Fintype.card F
  have hq1 : 1 < q := Fintype.one_lt_card
  -- Orbit of a monic irreducible `Q ∈ primes E` under `frobAut F E`.
  let orb : E[X] → Finset E[X] :=
    fun Q => (Finset.range k).image (fun i => Q.map (frobRingHom F E i))
  have horb_self : ∀ Q : E[X], Q ∈ orb Q := fun Q =>
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hk, by rw [frobRingHom_zero, Polynomial.map_id]⟩
  have horb_primes : ∀ {Q : E[X]}, Q ∈ primes E → ∀ Q' ∈ orb Q, Q' ∈ primes E ∧ Q'.natDegree = Q.natDegree := by
    intro Q hQ Q' hQ'
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hQ'
    refine ⟨⟨hQ.1.map _, ?_⟩, Polynomial.natDegree_map_eq_of_injective (frobRingHom_injective F E i) Q⟩
    exact (MulEquiv.irreducible_iff (Polynomial.mapEquiv (frobAut F E ^ i).toRingEquiv).toMulEquiv).mpr hQ.2
  have horb_frob_fixed : ∀ Q : E[X],
      (∏ Q' ∈ orb Q, Q').map (frobAut F E).toRingHom = ∏ Q' ∈ orb Q, Q' := by
    intro Q
    rw [Polynomial.map_prod]
    refine Finset.prod_bij (fun Q' _ => Q'.map (frobAut F E).toRingHom) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro Q' hQ'
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hQ'
      refine Finset.mem_image.mpr ⟨(i + 1) % k, Finset.mem_range.mpr (Nat.mod_lt _ hk), ?_⟩
      rw [Polynomial.map_map]
      congr 1; ext x
      change (frobAut F E ^ ((i + 1) % k)) x = frobAut F E ((frobAut F E ^ i) x)
      rw [frobAut_pow_mod, pow_succ', AlgEquiv.mul_apply]
    · intro Q₁ _ Q₂ _ h
      exact Polynomial.map_injective _ (frobAut F E).injective h
    · intro Q' hQ'
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hQ'
      refine ⟨Q.map (frobRingHom F E ((i + (k - 1)) % k)),
        Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr (Nat.mod_lt _ hk), rfl⟩, ?_⟩
      rw [Polynomial.map_map]
      congr 1; ext x
      change frobAut F E ((frobAut F E ^ ((i + (k - 1)) % k)) x) = (frobAut F E ^ i) x
      rw [frobAut_pow_mod, ← AlgEquiv.mul_apply, ← pow_succ',
        show (i + (k - 1)) + 1 = i + k by omega, pow_add, frobAut_pow_finrank, mul_one]
  -- Minimal polynomial over `F` attached to `Q ∈ primes E`: `basePrime Q` has `(basePrime Q).map ι = ∏_{Q' ∈ orb Q} Q'`.
  let basePrime : E[X] → F[X] := fun Q =>
    (exists_preimage_map_of_frobAut_fixed F E _ (horb_frob_fixed Q)).choose
  have hbasePrime_map : ∀ Q : E[X], (basePrime Q).map (algebraMap F E) = ∏ Q' ∈ orb Q, Q' :=
    fun Q => (exists_preimage_map_of_frobAut_fixed F E _ (horb_frob_fixed Q)).choose_spec
  have hbasePrime_prime : ∀ {Q : E[X]}, Q ∈ primes E → basePrime Q ∈ primes F := by
    intro Q hQ
    have hm_map : ((basePrime Q).map (algebraMap F E)).Monic := by
      rw [hbasePrime_map]
      exact Polynomial.monic_prod_of_monic _ _ fun Q' hQ' => (horb_primes hQ Q' hQ').1.1
    have hm : (basePrime Q).Monic := by
      have hlc : (algebraMap F E) (basePrime Q).leadingCoeff = 1 := by
        rw [← Polynomial.leadingCoeff_map_of_injective (algebraMap F E).injective, hm_map.leadingCoeff]
      exact (algebraMap F E).injective (hlc.trans (map_one _).symm)
    refine ⟨hm, ?_⟩
    have hdeg_pos : 0 < (basePrime Q).natDegree := by
      rw [← Polynomial.natDegree_map_eq_of_injective (algebraMap F E).injective, hbasePrime_map,
        Polynomial.natDegree_prod_of_monic _ _ (fun Q' hQ' => (horb_primes hQ Q' hQ').1.1)]
      calc 0 < Q.natDegree := hQ.2.natDegree_pos
        _ ≤ ∑ Q' ∈ orb Q, Q'.natDegree :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (horb_self Q)
    refine ⟨fun hu => by
      have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
    intro A B hAB
    have hQ_dvd : Q ∣ A.map (algebraMap F E) * B.map (algebraMap F E) := by
      rw [← Polynomial.map_mul, ← hAB, hbasePrime_map]
      exact Finset.dvd_prod_of_mem _ (horb_self Q)
    have hdiv_all : ∀ R : F[X], Q ∣ R.map (algebraMap F E) → basePrime Q ∣ R := by
      intro R hQR
      apply dvd_of_map_dvd_map F E hm
      rw [hbasePrime_map]
      refine Finset.prod_dvd_of_coprime ?_ ?_
      · intro Q₁ hQ₁ Q₂ hQ₂ hne
        have h1 := (horb_primes hQ Q₁ hQ₁).1
        have h2 := (horb_primes hQ Q₂ hQ₂).1
        exact h1.2.prime.coprime_iff_not_dvd.mpr fun hd =>
          hne (Polynomial.eq_of_monic_of_associated h1.1 h2.1 (h1.2.associated_of_dvd h2.2 hd))
      · intro Q' hQ'
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hQ'
        obtain ⟨W, hW⟩ := hQR
        refine ⟨W.map (frobRingHom F E i), ?_⟩
        have hfix : (R.map (algebraMap F E)).map (frobRingHom F E i) =
            R.map (algebraMap F E) := by
          rw [Polynomial.map_map]; congr 1; ext c; exact (frobAut F E ^ i).commutes c
        rw [← hfix, hW, Polynomial.map_mul]
    rcases hQ.2.prime.dvd_or_dvd hQ_dvd with hQA | hQB
    · right
      have hPA := hdiv_all A hQA
      have hA0 : A ≠ 0 := by intro h0; rw [h0, zero_mul] at hAB; exact hm.ne_zero hAB
      have hB0 : B ≠ 0 := by intro h0; rw [h0, mul_zero] at hAB; exact hm.ne_zero hAB
      have hle := Polynomial.natDegree_le_of_dvd hPA hA0
      have hdeg := congrArg Polynomial.natDegree hAB
      rw [Polynomial.natDegree_mul hA0 hB0] at hdeg
      have hBdeg : B.natDegree = 0 := by omega
      exact Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hB0, hBdeg]; rfl)
    · left
      have hPB := hdiv_all B hQB
      have hA0 : A ≠ 0 := by intro h0; rw [h0, zero_mul] at hAB; exact hm.ne_zero hAB
      have hB0 : B ≠ 0 := by intro h0; rw [h0, mul_zero] at hAB; exact hm.ne_zero hAB
      have hle := Polynomial.natDegree_le_of_dvd hPB hB0
      have hdeg := congrArg Polynomial.natDegree hAB
      rw [Polynomial.natDegree_mul hA0 hB0] at hdeg
      have hAdeg : A.natDegree = 0 := by omega
      exact Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hA0, hAdeg]; rfl)
  -- For `Q ∈ primes E` with `P = basePrime Q`: orbit size `s = gcd (deg P) k`, `deg Q = deg P / s`,
  -- and `normPoly Q = P ^ (k / s)`.
  have hQ_info : ∀ {Q : E[X]}, Q ∈ primes E →
      (orb Q).card ∣ k ∧
      (basePrime Q).natDegree = (orb Q).card * Q.natDegree ∧
      (orb Q).card = Nat.gcd (basePrime Q).natDegree k ∧
      Q.natDegree = (basePrime Q).natDegree / Nat.gcd (basePrime Q).natDegree k ∧
      normPoly F E Q = basePrime Q ^ (k / (orb Q).card) := by
    intro Q hQ
    set P := basePrime Q with hP_def
    have hP : P ∈ primes F := hbasePrime_prime hQ
    -- Step 1: Minimal period `s` of `Q` under `frobAut` satisfies `s ∣ k`, `(orb Q).card = s`,
    -- and `normPoly F E Q = P ^ (k / s)`.
    have hex : ∃ s : ℕ, 1 ≤ s ∧ Q.map (frobRingHom F E s) = Q :=
      ⟨k, hk, by rw [frobRingHom_finrank, Polynomial.map_id]⟩
    let s := Nat.find hex
    have hs_spec : 1 ≤ s ∧ Q.map (frobRingHom F E s) = Q := Nat.find_spec hex
    have hs_min : ∀ m : ℕ, 1 ≤ m → m < s → Q.map (frobRingHom F E m) ≠ Q :=
      fun m hm hlt hEq => Nat.find_min hex hlt ⟨hm, hEq⟩
    have hs_iff : ∀ i : ℕ, Q.map (frobRingHom F E i) = Q ↔ s ∣ i := by
      intro i
      constructor
      · intro hi
        by_contra hndvd
        have hrem_pos : 1 ≤ i % s := by
          have := Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero hndvd); omega
        have hrem_lt : i % s < s := Nat.mod_lt i (by omega)
        have hfix_mul : ∀ t : ℕ, Q.map (frobRingHom F E (s * t)) = Q := by
          intro t
          induction t with
          | zero => rw [mul_zero, frobRingHom_zero, Polynomial.map_id]
          | succ t iht =>
            rw [Nat.mul_succ, ← frobRingHom_comp, ← Polynomial.map_map, hs_spec.2, iht]
        have hrem_eq : Q.map (frobRingHom F E (i % s)) = Q := by
          have hdiv : s * (i / s) + i % s = i := Nat.div_add_mod i s
          rw [← hdiv, add_comm, ← frobRingHom_comp, ← Polynomial.map_map, hfix_mul (i / s)] at hi
          exact hi
        exact hs_min (i % s) hrem_pos hrem_lt hrem_eq
      · rintro ⟨t, rfl⟩
        induction t with
        | zero => rw [mul_zero, frobRingHom_zero, Polynomial.map_id]
        | succ t iht =>
          rw [Nat.mul_succ, ← frobRingHom_comp, ← Polynomial.map_map, hs_spec.2, iht]
    have hsk : s ∣ k := (hs_iff k).mp (by rw [frobRingHom_finrank, Polynomial.map_id])
    have hmod_Q : ∀ i : ℕ, Q.map (frobRingHom F E (i % s)) = Q.map (frobRingHom F E i) := by
      intro i
      have hdiv : s * (i / s) + i % s = i := Nat.div_add_mod i s
      conv_rhs => rw [← hdiv, add_comm, ← frobRingHom_comp, ← Polynomial.map_map,
        (hs_iff _).mpr (dvd_mul_right s _)]
    have horb_eq_range : orb Q = (Finset.range s).image (fun i => Q.map (frobRingHom F E i)) := by
      ext x
      simp only [orb, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨i, _, rfl⟩
        exact ⟨i % s, Nat.mod_lt i (by omega), hmod_Q i⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨i, lt_of_lt_of_le hi (Nat.le_of_dvd hk hsk), rfl⟩
    have hcard_s : (orb Q).card = s := by
      rw [horb_eq_range, Finset.card_image_of_injOn, Finset.card_range]
      intro i hi j hj hij
      rw [Finset.mem_coe, Finset.mem_range] at hi hj
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hdiff : Q.map (frobRingHom F E (j - i)) = Q := by
          apply Polynomial.map_injective (frobRingHom F E i) (frobRingHom_injective F E i)
          rw [Polynomial.map_map, frobRingHom_comp, Nat.add_sub_cancel' hlt.le]
          exact hij.symm
        exact hs_min (j - i) (by omega) (by omega) hdiff
      · have hdiff : Q.map (frobRingHom F E (i - j)) = Q := by
          apply Polynomial.map_injective (frobRingHom F E j) (frobRingHom_injective F E j)
          rw [Polynomial.map_map, frobRingHom_comp, Nat.add_sub_cancel' hgt.le]
          exact hij
        exact hs_min (i - j) (by omega) (by omega) hdiff
    have hdeg_P : P.natDegree = s * Q.natDegree := by
      rw [← Polynomial.natDegree_map_eq_of_injective (algebraMap F E).injective, hbasePrime_map,
        Polynomial.natDegree_prod_of_monic _ _ (fun Q' hQ' => (horb_primes hQ Q' hQ').1.1)]
      calc ∑ Q' ∈ orb Q, Q'.natDegree = ∑ _Q' ∈ orb Q, Q.natDegree :=
            Finset.sum_congr rfl fun Q' hQ' => (horb_primes hQ Q' hQ').2
        _ = (orb Q).card * Q.natDegree := by simp
        _ = s * Q.natDegree := by rw [hcard_s]
    have hnorm_Q : normPoly F E Q = P ^ (k / s) := by
      apply Polynomial.map_injective (algebraMap F E) (algebraMap F E).injective
      rw [normPoly_map, Polynomial.map_pow, hbasePrime_map, horb_eq_range]
      have hfin_range : ∏ i : Fin k, Q.map (frobRingHom F E i) =
          ∏ i ∈ Finset.range k, Q.map (frobRingHom F E i) :=
        Fin.prod_univ_eq_prod_range (fun i => Q.map (frobRingHom F E i)) k
      rw [hfin_range]
      have hsplit : ∏ i ∈ Finset.range k, Q.map (frobRingHom F E i) =
          ∏ t ∈ Finset.range (k / s), ∏ r ∈ Finset.range s,
            Q.map (frobRingHom F E (t * s + r)) := by
        rw [Finset.prod_sigma']
        symm
        refine Finset.prod_bij (fun x _ => x.1 * s + x.2) ?_ ?_ ?_ (fun _ _ => rfl)
        · rintro ⟨t, r⟩ hx
          rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hx
          dsimp only at hx
          rw [Finset.mem_range]
          calc t * s + r < t * s + s := by omega
            _ = (t + 1) * s := by ring
            _ ≤ (k / s) * s := Nat.mul_le_mul_right s hx.1
            _ = k := Nat.div_mul_cancel hsk
        · rintro ⟨t₁, r₁⟩ hx₁ ⟨t₂, r₂⟩ hx₂ heq
          rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hx₁ hx₂
          dsimp only at hx₁ hx₂ heq
          have ht : t₁ = t₂ := by
            have := congrArg (· / s) heq
            rw [mul_comm t₁ s, mul_comm t₂ s, Nat.mul_add_div (by omega : 0 < s),
              Nat.mul_add_div (by omega : 0 < s),
              Nat.div_eq_of_lt hx₁.2, Nat.div_eq_of_lt hx₂.2, add_zero, add_zero] at this
            exact this
          subst ht
          have hr : r₁ = r₂ := by omega
          exact Sigma.ext rfl (heq_of_eq hr)
        · intro i hi
          rw [Finset.mem_range] at hi
          refine ⟨⟨i / s, i % s⟩, ?_, ?_⟩
          · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range]
            exact ⟨(Nat.div_lt_iff_lt_mul (by omega)).mpr (by rwa [Nat.div_mul_cancel hsk]),
              Nat.mod_lt i (by omega)⟩
          · dsimp only; rw [mul_comm, Nat.div_add_mod]
      rw [hsplit]
      have hinner : ∀ t : ℕ, ∏ r ∈ Finset.range s, Q.map (frobRingHom F E (t * s + r)) =
          ∏ Q' ∈ (Finset.range s).image (fun i => Q.map (frobRingHom F E i)), Q' := by
        intro t
        rw [Finset.prod_image]
        · refine Finset.prod_congr rfl fun r hr => ?_
          rw [Finset.mem_range] at hr
          rw [← hmod_Q (t * s + r), Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
        · intro i hi j hj hij
          rw [Finset.mem_coe, Finset.mem_range] at hi hj
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hdiff : Q.map (frobRingHom F E (j - i)) = Q := by
              apply Polynomial.map_injective (frobRingHom F E i) (frobRingHom_injective F E i)
              rw [Polynomial.map_map, frobRingHom_comp, Nat.add_sub_cancel' hlt.le]
              exact hij.symm
            exact hs_min (j - i) (by omega) (by omega) hdiff
          · have hdiff : Q.map (frobRingHom F E (i - j)) = Q := by
              apply Polynomial.map_injective (frobRingHom F E j) (frobRingHom_injective F E j)
              rw [Polynomial.map_map, frobRingHom_comp, Nat.add_sub_cancel' hgt.le]
              exact hij
            exact hs_min (i - j) (by omega) (by omega) hdiff
      simp_rw [hinner]
      simp
    -- Step 2: `Q.natDegree = P.natDegree / gcd P.natDegree k` (via `AdjoinRoot Q` and `AdjoinRoot P`).
    have hdeg_gcd : Q.natDegree = P.natDegree / Nat.gcd P.natDegree k := by
      set dP := P.natDegree
      set dQ := Q.natDegree
      set r := dP / Nat.gcd dP k
      let : Fact (Irreducible Q) := ⟨hQ.2⟩
      let : Fact (Irreducible P) := ⟨hP.2⟩
      let L := AdjoinRoot Q
      let K := AdjoinRoot P
      have : FiniteDimensional E L := (AdjoinRoot.powerBasis hQ.1.ne_zero).finite
      have : FiniteDimensional F K := (AdjoinRoot.powerBasis hP.1.ne_zero).finite
      have hfin_EL : Module.finrank E L = dQ := by
        rw [(AdjoinRoot.powerBasis hQ.1.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
      have hfin_FK : Module.finrank F K = dP := by
        rw [(AdjoinRoot.powerBasis hP.1.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
      have hfin_FL : Module.finrank F L = k * dQ := by
        rw [← Module.finrank_mul_finrank F E L, hfin_EL]
      -- Embed `K = AdjoinRoot P` into `L = AdjoinRoot Q` via `AdjoinRoot.root Q`.
      have hP_eval_root : Polynomial.aeval (AdjoinRoot.root Q) P = 0 := by
        rw [Polynomial.aeval_def]
        have hQP : Q ∣ P.map (algebraMap F E) := by
          rw [hbasePrime_map]; exact Finset.dvd_prod_of_mem _ (horb_self Q)
        obtain ⟨W, hW⟩ := hQP
        have hQ0 : Polynomial.eval₂ (algebraMap E L) (AdjoinRoot.root Q) Q = 0 :=
          AdjoinRoot.eval₂_root Q
        have h1 : Polynomial.eval₂ (algebraMap E L) (AdjoinRoot.root Q) (P.map (algebraMap F E)) = 0 := by
          rw [hW, Polynomial.eval₂_mul, hQ0, zero_mul]
        have hcomp : Polynomial.eval₂ (algebraMap F L) (AdjoinRoot.root Q) P =
            Polynomial.eval₂ (algebraMap E L) (AdjoinRoot.root Q) (P.map (algebraMap F E)) := by
          rw [Polynomial.eval₂_map, ← IsScalarTower.algebraMap_eq]
        exact hcomp.trans h1
      let emb : K →ₐ[F] L := AdjoinRoot.liftAlgHom P (Algebra.ofId F L) (AdjoinRoot.root Q) hP_eval_root
      let : Algebra K L := emb.toRingHom.toAlgebra
      have : IsScalarTower F K L := IsScalarTower.of_algebraMap_eq fun c => (emb.commutes c).symm
      have : FiniteDimensional F L := Module.Finite.trans E L
      have : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite F K L
      have hdP_dvd : dP ∣ k * dQ := by
        rw [← hfin_FK, ← hfin_FL]
        exact ⟨Module.finrank K L, (Module.finrank_mul_finrank F K L).symm⟩
      -- Hence `r ∣ dQ`, so `r ≤ dQ`.
      have hr_dvd : r ∣ dQ := by
        have hg_pos : 0 < Nat.gcd dP k := Nat.gcd_pos_of_pos_right dP hk
        have hcop : Nat.Coprime r (k / Nat.gcd dP k) :=
          Nat.coprime_div_gcd_div_gcd hg_pos
        have hd1 : r ∣ (k / Nat.gcd dP k) * dQ := by
          have h1 : Nat.gcd dP k * r ∣ Nat.gcd dP k * ((k / Nat.gcd dP k) * dQ) := by
            rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left dP k), ← mul_assoc,
              Nat.mul_div_cancel' (Nat.gcd_dvd_right dP k)]
            exact hdP_dvd
          exact (mul_dvd_mul_iff_left hg_pos.ne').mp h1
        exact hcop.dvd_of_dvd_mul_left hd1
      have hr_le : r ≤ dQ := Nat.le_of_dvd hQ.2.natDegree_pos hr_dvd
      -- Conversely, every element of `L` satisfies `x ^ (q ^ (k * r)) = x`, so `|L| ≤ q ^ (k * r)`.
      have : Finite L := Module.finite_of_finite F
      have : Finite K := Module.finite_of_finite F
      let : Fintype L := Fintype.ofFinite L
      let : Fintype K := Fintype.ofFinite K
      have hcard_K : Fintype.card K = q ^ dP := by
        rw [Module.card_eq_pow_finrank (K := F) (V := K), hfin_FK]
      have hcard_L : Fintype.card L = q ^ (k * dQ) := by
        rw [Module.card_eq_pow_finrank (K := F) (V := L), hfin_FL]
      have hdP_dvd_kr : dP ∣ k * r := by
        refine ⟨k / Nat.gcd dP k, ?_⟩
        calc k * r = (k / Nat.gcd dP k) * (Nat.gcd dP k * r) := by
              rw [← mul_assoc, Nat.div_mul_cancel (Nat.gcd_dvd_right dP k)]
          _ = (k / Nat.gcd dP k) * dP := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left dP k)]
          _ = dP * (k / Nat.gcd dP k) := mul_comm _ _
      have hroot_fix : (AdjoinRoot.root Q) ^ (q ^ (k * r)) = AdjoinRoot.root Q := by
        have h1 : (AdjoinRoot.root Q) ^ (q ^ dP) = AdjoinRoot.root Q := by
          have : emb (AdjoinRoot.root P) = AdjoinRoot.root Q := AdjoinRoot.liftAlgHom_root _ _ _ _
          rw [← this, ← map_pow, ← hcard_K, FiniteField.pow_card]
        obtain ⟨t, ht⟩ := hdP_dvd_kr
        rw [ht, pow_mul]
        clear ht
        induction t with
        | zero => simp
        | succ t iht => rw [pow_succ, pow_mul, iht, h1]
      have hE_fix : ∀ e : E, (algebraMap E L e) ^ (q ^ (k * r)) = algebraMap E L e := by
        intro e
        have h1 : (algebraMap E L e) ^ (q ^ k) = algebraMap E L e := by
          rw [← map_pow, ← Module.card_eq_pow_finrank (K := F) (V := E), FiniteField.pow_card]
        rw [pow_mul]
        clear hroot_fix
        induction r with
        | zero => simp
        | succ t iht => rw [pow_succ, pow_mul, iht, h1]
      have hL_fix : ∀ x : L, x ^ (q ^ (k * r)) = x := by
        have hpow_ring : ∀ a b : L, (a + b) ^ (q ^ (k * r)) = a ^ (q ^ (k * r)) + b ^ (q ^ (k * r)) := by
          obtain ⟨a_exp, hp, hq_eq⟩ := FiniteField.card F (ringChar F)
          have : Fact (ringChar F).Prime := ⟨hp⟩
          have : CharP L (ringChar F) :=
            charP_of_injective_algebraMap (algebraMap F L).injective (ringChar F)
          intro a b
          rw [show q = ringChar F ^ (a_exp : ℕ) from hq_eq, ← pow_mul]
          exact add_pow_char_pow a b (ringChar F) ((a_exp : ℕ) * (k * r))
        intro x
        induction x using AdjoinRoot.induction_on with
        | ih p =>
          induction p using Polynomial.induction_on' with
          | add p₁ p₂ ih₁ ih₂ =>
            rw [map_add, hpow_ring, ih₁, ih₂]
          | monomial m c =>
            rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C,
              AdjoinRoot.mk_X]
            change (algebraMap E L c * AdjoinRoot.root Q ^ m) ^ (q ^ (k * r)) =
              algebraMap E L c * AdjoinRoot.root Q ^ m
            rw [mul_pow, hE_fix c, ← pow_mul, mul_comm m, pow_mul, hroot_fix]
      have hcard_le : Fintype.card L ≤ q ^ (k * r) := by
        have hqr_gt : 1 < q ^ (k * r) := by
          have hr_pos : 0 < r := Nat.div_pos (Nat.le_of_dvd hP.2.natDegree_pos (Nat.gcd_dvd_left dP k))
            (Nat.gcd_pos_of_pos_right dP hk)
          exact one_lt_pow₀ hq1 (Nat.mul_pos hk hr_pos).ne'
        set polyL : L[X] := Polynomial.X ^ (q ^ (k * r)) - Polynomial.X
        have hdegL : polyL.natDegree = q ^ (k * r) :=
          FiniteField.X_pow_card_sub_X_natDegree_eq L hqr_gt
        have hpoly_ne : polyL ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hdegL; omega
        have hsub : (Finset.univ : Finset L) ⊆ polyL.roots.toFinset := by
          intro x _
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot]
          simp [polyL, hL_fix x]
        calc Fintype.card L = (Finset.univ : Finset L).card := Finset.card_univ.symm
          _ ≤ polyL.roots.toFinset.card := Finset.card_le_card hsub
          _ ≤ polyL.roots.card := Multiset.toFinset_card_le _
          _ ≤ polyL.natDegree := Polynomial.card_roots' _
          _ = q ^ (k * r) := hdegL
      rw [hcard_L] at hcard_le
      have hmul_le : k * dQ ≤ k * r := (Nat.pow_le_pow_iff_right hq1).mp hcard_le
      have hdQ_le : dQ ≤ r := Nat.le_of_mul_le_mul_left hmul_le hk
      exact le_antisymm hdQ_le hr_le
    have hs_eq_gcd : s = Nat.gcd P.natDegree k := by
      have hg := Nat.gcd_dvd_left P.natDegree k
      have h1 : s * Q.natDegree = Nat.gcd P.natDegree k * Q.natDegree := by
        rw [← hdeg_P, hdeg_gcd, Nat.mul_div_cancel' hg]
      exact Nat.eq_of_mul_eq_mul_right hQ.2.natDegree_pos h1
    rw [hcard_s]
    exact ⟨hsk, hdeg_P, hs_eq_gcd, hdeg_gcd, hnorm_Q⟩
  -- Uniqueness of `P ∈ primes F` with `Q ∣ P.map ι`: `P = basePrime Q`.
  have hbasePrime_unique : ∀ {Q : E[X]} (_ : Q ∈ primes E) {P : F[X]} (_ : P ∈ primes F),
      Q ∣ P.map (algebraMap F E) → P = basePrime Q := by
    intro Q hQ P hP hd
    have hP0 : basePrime Q ∈ primes F := hbasePrime_prime hQ
    have hdiv : basePrime Q ∣ P := by
      apply dvd_of_map_dvd_map F E hP0.1
      rw [hbasePrime_map]
      refine Finset.prod_dvd_of_coprime ?_ ?_
      · intro Q₁ hQ₁ Q₂ hQ₂ hne
        have h1 := (horb_primes hQ Q₁ hQ₁).1
        have h2 := (horb_primes hQ Q₂ hQ₂).1
        exact h1.2.prime.coprime_iff_not_dvd.mpr fun hd' =>
          hne (Polynomial.eq_of_monic_of_associated h1.1 h2.1 (h1.2.associated_of_dvd h2.2 hd'))
      · intro Q' hQ'
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hQ'
        obtain ⟨W, hW⟩ := hd
        refine ⟨W.map (frobRingHom F E i), ?_⟩
        have hfix : (P.map (algebraMap F E)).map (frobRingHom F E i) =
            P.map (algebraMap F E) := by
          rw [Polynomial.map_map]; congr 1; ext c; exact (frobAut F E ^ i).commutes c
        rw [← hfix, hW, Polynomial.map_mul]
    exact (Polynomial.eq_of_monic_of_associated hP0.1 hP.1 (hP0.2.associated_of_dvd hP.2 hdiv)).symm
  -- Rewrite LHS and RHS as sums over primes `Q ∈ primes E` and `P ∈ primes F` of appropriate degree.
  let EPrimes : Finset E[X] :=
    (Finset.Icc 1 n).biUnion (fun d => (monicFinset E d).filter (fun Q => Irreducible Q ∧ d ∣ n))
  let FPrimes : Finset F[X] :=
    (Finset.Icc 1 (k * n)).biUnion
      (fun d => (monicFinset F d).filter (fun P => Irreducible P ∧ d ∣ k * n))
  have hEPrimes_mem : ∀ Q : E[X], Q ∈ EPrimes ↔ Q ∈ primes E ∧ Q.natDegree ∣ n := by
    intro Q
    simp only [EPrimes, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, mem_monicFinset]
    constructor
    · rintro ⟨d, _, ⟨hQm, rfl⟩, hQi, hd⟩
      exact ⟨⟨hQm, hQi⟩, hd⟩
    · rintro ⟨⟨hQm, hQi⟩, hd⟩
      exact ⟨Q.natDegree, ⟨hQi.natDegree_pos, Nat.le_of_dvd (by omega) hd⟩, ⟨hQm, rfl⟩, hQi, hd⟩
  have hFPrimes_mem : ∀ P : F[X], P ∈ FPrimes ↔ P ∈ primes F ∧ P.natDegree ∣ k * n := by
    intro P
    simp only [FPrimes, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, mem_monicFinset]
    constructor
    · rintro ⟨d, _, ⟨hPm, rfl⟩, hPi, hd⟩
      exact ⟨⟨hPm, hPi⟩, hd⟩
    · rintro ⟨⟨hPm, hPi⟩, hd⟩
      exact ⟨P.natDegree, ⟨hPi.natDegree_pos, Nat.le_of_dvd (Nat.mul_pos hk (by omega)) hd⟩,
        ⟨hPm, rfl⟩, hPi, hd⟩
  have hLHS_primes :
      ∑ g ∈ monicFinset E n,
        (vonMangoldt g : ℂ) *
          liftMulChar F E hC χ (Ideal.Quotient.mk (Ideal.span {C.map (algebraMap F E)}) g) =
      ∑ Q ∈ EPrimes,
        (Q.natDegree : ℂ) *
          liftMulChar F E hC χ
            (Ideal.Quotient.mk (Ideal.span {C.map (algebraMap F E)}) (Q ^ (n / Q.natDegree))) := by
    rw [← Finset.sum_filter_of_ne (p := fun g => vonMangoldt g ≠ 0)
      (fun g _ hne => fun h0 => hne (by simp [h0]))]
    symm
    refine Finset.sum_bij (fun Q _ => Q ^ (n / Q.natDegree)) ?_ ?_ ?_ ?_
    · intro Q hQ
      rw [hEPrimes_mem] at hQ
      have hm_pos : 1 ≤ n / Q.natDegree :=
        Nat.div_pos (Nat.le_of_dvd (by omega) hQ.2) hQ.1.2.natDegree_pos
      rw [Finset.mem_filter, mem_monicFinset]
      refine ⟨⟨hQ.1.1.pow _, ?_⟩, ?_⟩
      · rw [Polynomial.natDegree_pow, Nat.div_mul_cancel hQ.2]
      · rw [vonMangoldt_prime_pow hQ.1 hm_pos]; exact hQ.1.2.natDegree_pos.ne'
    · intro Q₁ hQ₁ Q₂ hQ₂ heq
      rw [hEPrimes_mem] at hQ₁ hQ₂
      have hm₁ : 1 ≤ n / Q₁.natDegree :=
        Nat.div_pos (Nat.le_of_dvd (by omega) hQ₁.2) hQ₁.1.2.natDegree_pos
      have hd : Q₁ ∣ Q₂ ^ (n / Q₂.natDegree) :=
        (dvd_pow_self Q₁ (by omega)).trans (dvd_of_eq heq)
      exact Polynomial.eq_of_monic_of_associated hQ₁.1.1 hQ₂.1.1
        (hQ₁.1.2.associated_of_dvd hQ₂.1.2 (hQ₁.1.2.prime.dvd_of_dvd_pow hd))
    · intro g hg
      rw [Finset.mem_filter, mem_monicFinset] at hg
      have hex : ∃ Q ∈ primes E, ∃ m : ℕ, 1 ≤ m ∧ g = Q ^ m := by
        by_contra hno; exact hg.2 (vonMangoldt_eq_zero hno)
      obtain ⟨Q, hQ, m, hm, rfl⟩ := hex
      have hdeg : m * Q.natDegree = n := by
        rw [← Polynomial.natDegree_pow]; exact hg.1.2
      have hQ_dvd : Q.natDegree ∣ n := ⟨m, by rw [← hdeg, mul_comm]⟩
      have hm_eq : n / Q.natDegree = m := by
        rw [← hdeg, Nat.mul_div_cancel _ hQ.2.natDegree_pos]
      exact ⟨Q, (hEPrimes_mem Q).mpr ⟨hQ, hQ_dvd⟩, by rw [hm_eq]⟩
    · intro Q hQ
      rw [hEPrimes_mem] at hQ
      have hm_pos : 1 ≤ n / Q.natDegree :=
        Nat.div_pos (Nat.le_of_dvd (by omega) hQ.2) hQ.1.2.natDegree_pos
      rw [vonMangoldt_prime_pow hQ.1 hm_pos]
  have hRHS_primes :
      ∑ f ∈ monicFinset F (k * n),
        (vonMangoldt f : ℂ) * χ (Ideal.Quotient.mk (Ideal.span {C}) f) =
      ∑ P ∈ FPrimes,
        (P.natDegree : ℂ) * χ (Ideal.Quotient.mk (Ideal.span {C}) (P ^ (k * n / P.natDegree))) := by
    rw [← Finset.sum_filter_of_ne (p := fun f => vonMangoldt f ≠ 0)
      (fun f _ hne => fun h0 => hne (by simp [h0]))]
    symm
    refine Finset.sum_bij (fun P _ => P ^ (k * n / P.natDegree)) ?_ ?_ ?_ ?_
    · intro P hP
      rw [hFPrimes_mem] at hP
      have hm_pos : 1 ≤ k * n / P.natDegree :=
        Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos hk (by omega)) hP.2) hP.1.2.natDegree_pos
      rw [Finset.mem_filter, mem_monicFinset]
      refine ⟨⟨hP.1.1.pow _, ?_⟩, ?_⟩
      · rw [Polynomial.natDegree_pow, Nat.div_mul_cancel hP.2]
      · rw [vonMangoldt_prime_pow hP.1 hm_pos]; exact hP.1.2.natDegree_pos.ne'
    · intro P₁ hP₁ P₂ hP₂ heq
      rw [hFPrimes_mem] at hP₁ hP₂
      have hm₁ : 1 ≤ k * n / P₁.natDegree :=
        Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos hk (by omega)) hP₁.2) hP₁.1.2.natDegree_pos
      have hd : P₁ ∣ P₂ ^ (k * n / P₂.natDegree) :=
        (dvd_pow_self P₁ (by omega)).trans (dvd_of_eq heq)
      exact Polynomial.eq_of_monic_of_associated hP₁.1.1 hP₂.1.1
        (hP₁.1.2.associated_of_dvd hP₂.1.2 (hP₁.1.2.prime.dvd_of_dvd_pow hd))
    · intro f hf
      rw [Finset.mem_filter, mem_monicFinset] at hf
      have hex : ∃ P ∈ primes F, ∃ m : ℕ, 1 ≤ m ∧ f = P ^ m := by
        by_contra hno; exact hf.2 (vonMangoldt_eq_zero hno)
      obtain ⟨P, hP, m, hm, rfl⟩ := hex
      have hdeg : m * P.natDegree = k * n := by
        rw [← Polynomial.natDegree_pow]; exact hf.1.2
      have hP_dvd : P.natDegree ∣ k * n := ⟨m, by rw [← hdeg, mul_comm]⟩
      have hm_eq : k * n / P.natDegree = m := by
        rw [← hdeg, Nat.mul_div_cancel _ hP.2.natDegree_pos]
      exact ⟨P, (hFPrimes_mem P).mpr ⟨hP, hP_dvd⟩, by rw [hm_eq]⟩
    · intro P hP
      rw [hFPrimes_mem] at hP
      have hm_pos : 1 ≤ k * n / P.natDegree :=
        Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos hk (by omega)) hP.2) hP.1.2.natDegree_pos
      rw [vonMangoldt_prime_pow hP.1 hm_pos]
  rw [hLHS_primes, hRHS_primes]
  -- Group `EPrimes` by `basePrime : EPrimes → FPrimes`.
  have hmaps : ∀ Q ∈ EPrimes, basePrime Q ∈ FPrimes := by
    intro Q hQ
    rw [hEPrimes_mem] at hQ
    rw [hFPrimes_mem]
    obtain ⟨hsk, hdeg_P, _, _, _⟩ := hQ_info hQ.1
    refine ⟨hbasePrime_prime hQ.1, ?_⟩
    rw [hdeg_P]
    exact mul_dvd_mul hsk hQ.2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun P hP => ?_
  rw [hFPrimes_mem] at hP
  -- Pick one irreducible factor `Q₀ ∈ primes E` of `P.map ι`.
  have hex_Q : ∃ Q₀ ∈ primes E, Q₀ ∣ P.map (algebraMap F E) := by
    have hPm : (P.map (algebraMap F E)).Monic := hP.1.1.map _
    have hPnu : ¬ IsUnit (P.map (algebraMap F E)) := by
      intro hu
      have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap F E).injective] at h0
      exact hP.1.2.natDegree_pos.ne' h0
    obtain ⟨Q₁, hQ₁_irr, hQ₁_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hPnu hPm.ne_zero
    let Q₀ := normalize Q₁
    have hQ₀_monic : Q₀.Monic := Polynomial.monic_normalize hQ₁_irr.ne_zero
    have hQ₀_irr : Irreducible Q₀ := (normalize_associated Q₁).symm.irreducible hQ₁_irr
    have hQ₀_dvd : Q₀ ∣ P.map (algebraMap F E) :=
      ((normalize_associated Q₁).dvd_iff_dvd_left).mpr hQ₁_dvd
    exact ⟨Q₀, ⟨hQ₀_monic, hQ₀_irr⟩, hQ₀_dvd⟩
  obtain ⟨Q₀, hQ₀, hQ₀_dvd⟩ := hex_Q
  have hP_eq : P = basePrime Q₀ := hbasePrime_unique hQ₀ hP.1 hQ₀_dvd
  obtain ⟨hsk, hdeg_P, hs_gcd, hdeg_Q₀, hnorm_Q₀⟩ := hQ_info hQ₀
  rw [← hP_eq] at hdeg_P hs_gcd hdeg_Q₀ hnorm_Q₀
  -- The fiber `{Q ∈ EPrimes | basePrime Q = P}` is EXACTLY `orb Q₀`!
  have hfiber : EPrimes.filter (fun Q => basePrime Q = P) = orb Q₀ := by
    ext Q
    rw [Finset.mem_filter, hEPrimes_mem]
    constructor
    · rintro ⟨⟨hQ, _⟩, rfl⟩
      have hQ_dvd_prod : Q ∣ ∏ Q' ∈ orb Q₀, Q' := by
        rw [← hbasePrime_map Q₀, ← hP_eq, hbasePrime_map Q]
        exact Finset.dvd_prod_of_mem _ (horb_self Q)
      obtain ⟨Q', hQ'_mem, hQQ'⟩ := hQ.2.prime.exists_mem_finset_dvd hQ_dvd_prod
      have hQ'_pr := (horb_primes hQ₀ Q' hQ'_mem).1
      have hEq : Q = Q' := Polynomial.eq_of_monic_of_associated hQ.1 hQ'_pr.1
        (hQ.2.associated_of_dvd hQ'_pr.2 hQQ')
      rwa [hEq]
    · intro hQ_orb
      have hQ_pr := horb_primes hQ₀ Q hQ_orb
      have hQ_dvd_P : Q ∣ P.map (algebraMap F E) := by
        rw [hP_eq, hbasePrime_map Q₀]
        exact Finset.dvd_prod_of_mem _ hQ_orb
      have hbase_Q : basePrime Q = P := (hbasePrime_unique hQ_pr.1 hP.1 hQ_dvd_P).symm
      have hQ_dvd_n : Q.natDegree ∣ n := by
        rw [hQ_pr.2, hdeg_Q₀]
        have hg_pos : 0 < Nat.gcd P.natDegree k := Nat.gcd_pos_of_pos_right P.natDegree hk
        have hcop : Nat.Coprime (P.natDegree / Nat.gcd P.natDegree k) (k / Nat.gcd P.natDegree k) :=
          Nat.coprime_div_gcd_div_gcd hg_pos
        have hd1 : P.natDegree / Nat.gcd P.natDegree k ∣ (k / Nat.gcd P.natDegree k) * n := by
          have h1 : Nat.gcd P.natDegree k * (P.natDegree / Nat.gcd P.natDegree k) ∣
              Nat.gcd P.natDegree k * ((k / Nat.gcd P.natDegree k) * n) := by
            rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left P.natDegree k), ← mul_assoc,
              Nat.mul_div_cancel' (Nat.gcd_dvd_right P.natDegree k)]
            exact hP.2
          exact (mul_dvd_mul_iff_left hg_pos.ne').mp h1
        exact hcop.dvd_of_dvd_mul_left hd1
      exact ⟨⟨hQ_pr.1, hQ_dvd_n⟩, hbase_Q⟩
  rw [hfiber]
  -- Every `Q ∈ orb Q₀` has the SAME norm and degree!
  have hterm_eq : ∀ Q ∈ orb Q₀,
      (Q.natDegree : ℂ) *
        liftMulChar F E hC χ
          (Ideal.Quotient.mk (Ideal.span {C.map (algebraMap F E)}) (Q ^ (n / Q.natDegree))) =
      (Q₀.natDegree : ℂ) *
        χ (Ideal.Quotient.mk (Ideal.span {C}) (P ^ (k * n / P.natDegree))) := by
    intro Q hQ_orb
    have hQ_deg : Q.natDegree = Q₀.natDegree := (horb_primes hQ₀ Q hQ_orb).2
    have hQ_norm : normPoly F E Q = normPoly F E Q₀ := by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hQ_orb
      clear hi hQ_orb hQ_deg
      induction i with
      | zero => rw [frobRingHom_zero, Polynomial.map_id]
      | succ i ih =>
        rw [show i + 1 = 1 + i by omega, ← frobRingHom_comp, ← Polynomial.map_map]
        have h1 : frobRingHom F E 1 = (frobAut F E).toRingHom := by
          ext x; simp [frobRingHom]
        rw [h1, normPoly_map_frobAut, ih]
    rw [liftMulChar_mk, map_pow, hQ_norm, hnorm_Q₀, ← pow_mul, hQ_deg]
    have hexp : k / (orb Q₀).card * (n / Q₀.natDegree) = k * n / P.natDegree := by
      have hQ₀_dvd_n : Q₀.natDegree ∣ n := by
        have := (Finset.mem_filter.mp (hfiber.symm ▸ horb_self Q₀)).1
        exact (hEPrimes_mem Q₀).mp this |>.2
      have h1 : P.natDegree * (k / (orb Q₀).card * (n / Q₀.natDegree)) = k * n := by
        rw [hdeg_P]
        calc (orb Q₀).card * Q₀.natDegree * (k / (orb Q₀).card * (n / Q₀.natDegree))
            = ((orb Q₀).card * (k / (orb Q₀).card)) * (Q₀.natDegree * (n / Q₀.natDegree)) := by ring
          _ = k * n := by rw [Nat.mul_div_cancel' hsk, Nat.mul_div_cancel' hQ₀_dvd_n]
      rw [← h1, Nat.mul_div_cancel_left _ hP.1.2.natDegree_pos]
    rw [hexp]
  rw [Finset.sum_congr rfl hterm_eq, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  congr 1
  exact_mod_cast hdeg_P.symm

end BaseChange

/-! ## §3. Prime `ℓ ≡ 1 [MOD d]`, Hensel root, character decomposition, and closed points of `Spec E[X][1/C]` -/

section PadicRootAndClosedPoints

/-- Given `p` and `d ≥ 1`, there exists a prime `ℓ ≠ p` and a primitive `d`-th root of unity
`ζ ∈ ℤ_[ℓ]`. -/
private lemma exists_prime_ne_and_primitiveRoot_padicInt (p d : ℕ) (hd : 1 ≤ d) :
    ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime), ℓ ≠ p ∧ ∃ ζ : ℤ_[ℓ], IsPrimitiveRoot ζ d := by
  obtain ⟨ℓ, hℓ_prime, hℓ_gt, hℓ_mod⟩ := Nat.exists_prime_gt_modEq_one (k := d) p (by omega)
  have : Fact ℓ.Prime := ⟨hℓ_prime⟩
  have hℓ_ne : ℓ ≠ p := hℓ_gt.ne'
  have hd_dvd : d ∣ ℓ - 1 := (Nat.modEq_iff_dvd' hℓ_prime.one_lt.le).mp hℓ_mod.symm
  have hℓ_ndvd_d : ¬ ℓ ∣ d := by
    intro hdvd
    have hle : ℓ ≤ d := Nat.le_of_dvd (by omega) hdvd
    have hle2 : d ≤ ℓ - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hℓ_prime.one_lt) hd_dvd
    omega
  -- Find a primitive `d`-th root of unity `a₀ ∈ ZMod ℓ`.
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod ℓ)ˣ)
  have hg_ord : orderOf g = ℓ - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  obtain ⟨m, hm⟩ := hd_dvd
  let u₀ : (ZMod ℓ)ˣ := g ^ m
  have hu₀_ord : orderOf u₀ = d := by
    rw [orderOf_pow, hg_ord, hm, mul_comm d m, Nat.gcd_eq_right (dvd_mul_right m d),
      Nat.mul_div_cancel_left d (Nat.pos_of_ne_zero (by intro h0; rw [h0, mul_zero] at hm; have := hℓ_prime.one_lt; omega))]
  let a₀ : ZMod ℓ := (u₀ : ZMod ℓ)
  have ha₀_prim : IsPrimitiveRoot a₀ d := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨?_, fun k hk => ?_⟩
    · change ((u₀ ^ d : (ZMod ℓ)ˣ) : ZMod ℓ) = 1
      rw [← hu₀_ord, pow_orderOf_eq_one, Units.val_one]
    · have hu_pow : u₀ ^ k = 1 := Units.ext (by simpa [a₀] using hk)
      rw [← hu₀_ord]
      exact orderOf_dvd_of_pow_eq_one hu_pow
  -- Lift `a₀` to `a ∈ ℤ_[ℓ]` and refine via Hensel's lemma for `X^d - 1`.
  let a : ℤ_[ℓ] := (a₀.val : ℤ_[ℓ])
  have ha_mod : PadicInt.toZMod a = a₀ := by
    simp [a]
  let P : ℤ_[ℓ][X] := Polynomial.X ^ d - 1
  have hP_eval : PadicInt.toZMod (P.aeval a) = 0 := by
    simp only [P, map_sub, map_pow, map_one, Polynomial.aeval_X, ha_mod, ha₀_prim.pow_eq_one,
      sub_self]
  have hP_norm : ‖P.aeval a‖ < 1 := by
    rwa [← PadicInt.mem_nonunits, ← IsLocalRing.mem_maximalIdeal, ← PadicInt.ker_toZMod,
      RingHom.mem_ker]
  have hP'_eval : PadicInt.toZMod (P.derivative.aeval a) ≠ 0 := by
    have hder : P.derivative = Polynomial.C (d : ℤ_[ℓ]) * Polynomial.X ^ (d - 1) := by
      simp [P, Polynomial.derivative_sub, Polynomial.derivative_X_pow]
    rw [hder, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, map_mul, map_pow, ha_mod]
    have hd_ne : (d : ZMod ℓ) ≠ 0 := by
      rwa [Ne, ZMod.natCast_eq_zero_iff]
    have ha₀_ne : a₀ ≠ 0 := u₀.ne_zero
    have hcast : PadicInt.toZMod (algebraMap ℤ_[ℓ] ℤ_[ℓ] (d : ℤ_[ℓ])) = (d : ZMod ℓ) := by
      simp
    rw [hcast]
    exact mul_ne_zero hd_ne (pow_ne_zero _ ha₀_ne)
  have hP'_norm : ‖P.derivative.aeval a‖ = 1 := by
    have hle : ‖P.derivative.aeval a‖ ≤ 1 := PadicInt.norm_le_one _
    have hnotlt : ¬ ‖P.derivative.aeval a‖ < 1 := by
      rwa [← PadicInt.mem_nonunits, ← IsLocalRing.mem_maximalIdeal, ← PadicInt.ker_toZMod,
        RingHom.mem_ker]
    linarith
  have hhensel : ‖P.aeval a‖ < ‖P.derivative.aeval a‖ ^ 2 := by
    rw [hP'_norm, one_pow]
    exact hP_norm
  obtain ⟨ζ, hζ_root, hζ_dist, -, -⟩ := hensels_lemma (F := P) (a := a) hhensel
  have hζ_pow : ζ ^ d = 1 := by
    have : ζ ^ d - 1 = 0 := by simpa [P] using hζ_root
    exact sub_eq_zero.mp this
  have hζ_mod : PadicInt.toZMod ζ = a₀ := by
    rw [hP'_norm] at hζ_dist
    have hker : PadicInt.toZMod (ζ - a) = 0 := by
      rwa [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal,
        PadicInt.mem_nonunits]
    rw [map_sub, ha_mod, sub_eq_zero] at hker
    exact hker
  have hζ_prim : IsPrimitiveRoot ζ d := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨hζ_pow, fun k hk => ?_⟩
    have hmod : a₀ ^ k = 1 := by
      have := congrArg PadicInt.toZMod hk
      simpa [hζ_mod] using this
    exact ha₀_prim.dvd_of_pow_eq_one k hmod
  exact ⟨ℓ, ⟨hℓ_prime⟩, hℓ_ne, ζ, hζ_prim⟩

/-- Character decomposition over a finite field `E` for a separable splitting monic polynomial `CE`:
there exist a prime `ℓ ≠ ringChar E`, a primitive `(card E - 1)`-th root of unity `ζ ∈ ℤ_[ℓ]`,
a ring embedding `ι : ℚ_[ℓ] →+* ℂ`, a multiplicative homomorphism `θ_ℓ : Eˣ →* ℚ_[ℓ]ˣ` taking values
in powers of `ζ`, and exponents `e : Fin m → ℕ` for the distinct roots `α : Fin m → E` of `CE`,
such that for every polynomial `g : E[X]` coprime to `CE`,
`χ (mk g) = ι (θ_ℓ (∏ j, (g.eval (α j)) ^ (e j)))`. -/
private lemma exists_kummer_data_of_split
    {E : Type} [Field E] [Fintype E] {CE : E[X]} (hCE : CE.Monic) (hCE_sep : CE.Separable)
    (hCE_split : CE.Splits) (χ : MulChar (E[X] ⧸ Ideal.span {CE}) ℂ) :
    ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime) (_ : ℓ ≠ ringChar E) (ζ : ℤ_[ℓ])
      (_ : IsPrimitiveRoot ζ (Fintype.card E - 1)) (ι : ℚ_[ℓ] →+* ℂ)
      (θ_ℓ : Eˣ →* ℚ_[ℓ]ˣ) (m : ℕ) (α : Fin m → E) (e : Fin m → ℕ),
      Function.Injective α ∧
      CE = ∏ j : Fin m, (Polynomial.X - Polynomial.C (α j)) ∧
      (∀ u : Eˣ, ∃ t : ℕ, (θ_ℓ u : ℚ_[ℓ]) = (ζ : ℚ_[ℓ]) ^ t) ∧
      (∀ g : E[X], IsCoprime g CE →
        ∃ u : Eˣ, (u : E) = ∏ j : Fin m, (g.eval (α j)) ^ e j ∧
          χ (Ideal.Quotient.mk (Ideal.span {CE}) g) = ι (θ_ℓ u)) := by
  set d := Fintype.card E - 1 with hd_def
  have hd1 : 1 ≤ d := by have := Fintype.one_lt_card (α := E); omega
  obtain ⟨ℓ, hℓ_inst, hℓ_ne, ζ, hζ⟩ :=
    exists_prime_ne_and_primitiveRoot_padicInt (ringChar E) d hd1
  obtain ⟨ι⟩ := ChowlaDraft.nonempty_padic_ringHom_complex ℓ
  -- Map `ζ` to `ℚ_[ℓ]ˣ` and `ℂ`.
  have hζ_ne0 : (ζ : ℚ_[ℓ]) ≠ 0 := by
    intro h0
    have h1 := congrArg (· ^ d) h0
    rw [zero_pow (by omega), ← PadicInt.coe_pow, hζ.pow_eq_one, PadicInt.coe_one] at h1
    exact one_ne_zero h1
  let ζ_u : ℚ_[ℓ]ˣ := Units.mk0 (ζ : ℚ_[ℓ]) hζ_ne0
  have hζ_u_pow : ζ_u ^ d = 1 := Units.ext (by
    simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one, ζ_u]
    rw [← PadicInt.coe_pow, hζ.pow_eq_one, PadicInt.coe_one])
  have hζQ_prim : IsPrimitiveRoot (ζ : ℚ_[ℓ]) d := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨by rw [← PadicInt.coe_pow, hζ.pow_eq_one, PadicInt.coe_one], fun k hk => ?_⟩
    apply hζ.dvd_of_pow_eq_one k
    exact PadicInt.coe_inj.mp (by rw [PadicInt.coe_pow, PadicInt.coe_one, hk])
  have hω_prim : IsPrimitiveRoot (ι (ζ : ℚ_[ℓ])) d :=
    hζQ_prim.map_of_injective ι.injective
  -- Choose a generator `ζ_E` of `Eˣ` of order `d`, and define `θ_ℓ : Eˣ →* ℚ_[ℓ]ˣ` sending `ζ_E^t ↦ ζ_u^t`.
  obtain ⟨ζ_E, hζ_E⟩ := IsCyclic.exists_generator (α := Eˣ)
  have hcard_Eu : Fintype.card Eˣ = d := Fintype.card_units E
  have hζ_E_ord : orderOf ζ_E = d := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hζ_E, Nat.card_eq_fintype_card, hcard_Eu]
  have hlog : ∀ u : Eˣ, ∃ t : ℕ, ζ_E ^ t = u := fun u => by
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hζ_E u)
    have hpos : 0 < orderOf ζ_E := by rw [hζ_E_ord]; omega
    refine ⟨(n % (orderOf ζ_E : ℤ)).toNat, ?_⟩
    rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg n (by omega)), zpow_mod_orderOf, hn]
  have hpow_eq_of_eq : ∀ {t₁ t₂ : ℕ}, ζ_E ^ t₁ = ζ_E ^ t₂ → ζ_u ^ t₁ = ζ_u ^ t₂ := by
    intro t₁ t₂ hEq
    have hmod : t₁ ≡ t₂ [MOD d] := by
      rw [← hζ_E_ord]
      exact pow_eq_pow_iff_modEq.mp hEq
    have h1 : ∀ a b : ℕ, a ≡ b [MOD d] → ζ_u ^ a = ζ_u ^ b := by
      intro a b hab
      rw [← Nat.div_add_mod a d, ← Nat.div_add_mod b d, pow_add, pow_add, pow_mul, pow_mul,
        hζ_u_pow, one_pow, one_pow, one_mul, one_mul, hab]
    exact h1 t₁ t₂ hmod
  let θ_ℓ : Eˣ →* ℚ_[ℓ]ˣ :=
    { toFun := fun u => ζ_u ^ (hlog u).choose
      map_one' := by
        have h1 : ζ_E ^ (hlog 1).choose = ζ_E ^ 0 := by rw [(hlog 1).choose_spec, pow_zero]
        rw [hpow_eq_of_eq h1, pow_zero]
      map_mul' := fun u v => by
        have hm : ζ_E ^ (hlog (u * v)).choose = ζ_E ^ ((hlog u).choose + (hlog v).choose) := by
          rw [(hlog (u * v)).choose_spec, pow_add, (hlog u).choose_spec, (hlog v).choose_spec]
        rw [hpow_eq_of_eq hm, pow_add] }
  have hθ_ℓ_pow : ∀ u : Eˣ, ∃ t : ℕ, (θ_ℓ u : ℚ_[ℓ]) = (ζ : ℚ_[ℓ]) ^ t := fun u =>
    ⟨(hlog u).choose, by simp [θ_ℓ, ζ_u]⟩
  have hθ_ℓ_gen : ∀ t : ℕ, θ_ℓ (ζ_E ^ t) = ζ_u ^ t := fun t =>
    hpow_eq_of_eq (hlog (ζ_E ^ t)).choose_spec
  -- Enumerate the distinct roots of `CE` as `α : Fin m → E`.
  let rootsList := CE.roots.toList
  let m := rootsList.length
  let α : Fin m → E := fun j => rootsList.get j
  have hCE_nodup : CE.roots.Nodup := Polynomial.nodup_roots hCE_sep
  have hα_inj : Function.Injective α := by
    have hnodup_list : rootsList.Nodup :=
      Multiset.coe_nodup.mp (by simpa [rootsList] using hCE_nodup)
    intro j₁ j₂ hEq
    exact (List.Nodup.get_inj_iff hnodup_list).mp hEq
  have hCE_prod : CE = ∏ j : Fin m, (Polynomial.X - Polynomial.C (α j)) := by
    rw [hCE_split.eq_prod_roots_of_monic hCE]
    have hlist : ∏ j : Fin m, (Polynomial.X - Polynomial.C (α j)) =
        (rootsList.map (fun a => Polynomial.X - Polynomial.C a)).prod := by
      rw [← List.prod_ofFn]
      congr 1
      change List.ofFn ((fun a => Polynomial.X - Polynomial.C a) ∘ rootsList.get) = _
      rw [← List.map_ofFn, List.ofFn_get]
    rw [hlist]
    change (Multiset.map (fun a => Polynomial.X - Polynomial.C a) CE.roots).prod =
      (Multiset.map (fun a => Polynomial.X - Polynomial.C a) (rootsList : Multiset E)).prod
    simp [rootsList]
  -- CRT ring equivalence `eCRT : (E[X] ⧸ Ideal.span {CE}) ≃+* (Fin m → E)`.
  let evalHom : E[X] →+* (Fin m → E) :=
    RingHom.pi fun j => Polynomial.evalRingHom (α j)
  have hker : RingHom.ker evalHom = Ideal.span {CE} := by
    ext g
    rw [RingHom.mem_ker, Ideal.mem_span_singleton, funext_iff]
    change (∀ j, g.eval (α j) = 0) ↔ CE ∣ g
    constructor
    · intro hg
      rw [hCE_prod]
      refine Finset.prod_dvd_of_coprime ?_ ?_
      · intro j₁ _ j₂ _ hne
        exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
          (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun h => hne (hα_inj h)))
      · intro j _
        exact Polynomial.dvd_iff_isRoot.mpr (hg j)
    · rintro ⟨q, rfl⟩ j
      rw [hCE_prod, Polynomial.eval_mul, Polynomial.eval_prod]
      have h0 : (Polynomial.X - Polynomial.C (α j)).eval (α j) = 0 := by simp
      rw [Finset.prod_eq_zero (Finset.mem_univ j) h0, zero_mul]
  let quotToPi : (E[X] ⧸ Ideal.span {CE}) →+* (Fin m → E) :=
    Ideal.Quotient.lift (Ideal.span {CE}) evalHom fun g hg => by
      rwa [← hker, RingHom.mem_ker] at hg
  have hquotToPi_inj : Function.Injective quotToPi := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
    change evalHom g = 0 at hx
    rw [Ideal.Quotient.eq_zero_iff_mem, ← hker]
    exact hx
  have hquotToPi_surj : Function.Surjective quotToPi := by
    intro v
    let g : E[X] := Lagrange.interpolate Finset.univ α v
    refine ⟨Ideal.Quotient.mk (Ideal.span {CE}) g, ?_⟩
    ext j
    change g.eval (α j) = v j
    exact Lagrange.eval_interpolate_at_node v (hα_inj.injOn) (Finset.mem_univ j)
  let eCRT : (E[X] ⧸ Ideal.span {CE}) ≃+* (Fin m → E) :=
    RingEquiv.ofBijective quotToPi ⟨hquotToPi_inj, hquotToPi_surj⟩
  have heCRT_mk : ∀ (g : E[X]) (j : Fin m),
      eCRT (Ideal.Quotient.mk (Ideal.span {CE}) g) j = g.eval (α j) := fun g j => rfl
  -- Coordinate embeddings `coordEmb j : Eˣ →* (Fin m → E)ˣ`.
  let coordEmb : Fin m → Eˣ →* (Fin m → E)ˣ := fun j =>
    { toFun := fun u =>
        { val := fun i => if i = j then (u : E) else 1
          inv := fun i => if i = j then (u⁻¹ : Eˣ) else 1
          val_inv := by ext i; dsimp only [Pi.mul_apply, Pi.one_apply]; split_ifs <;> simp
          inv_val := by ext i; dsimp only [Pi.mul_apply, Pi.one_apply]; split_ifs <;> simp }
      map_one' := by ext i; dsimp only [Units.val_one, Pi.one_apply]; split_ifs <;> rfl
      map_mul' := fun u v => by
        ext i; dsimp only [Units.val_mul, Pi.mul_apply]; split_ifs <;> simp }
  have hcoord_prod : ∀ v : (Fin m → E)ˣ,
      v = ∏ j : Fin m, coordEmb j (Units.map (Pi.evalRingHom (fun _ => E) j).toMonoidHom v) := by
    intro v
    ext i
    change (v : Fin m → E) i = (Units.coeHom (Fin m → E) _) i
    rw [map_prod, Finset.prod_apply]
    rw [Finset.prod_eq_single i]
    · simp [coordEmb]
    · intro j _ hji; simp [coordEmb, Ne.symm hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  -- Extract exponents `e j : ℕ` so that `χ (eCRT.symm (coordEmb j ζ_E)) = (ι ζ) ^ (e j)`.
  have he_exists : ∀ j : Fin m, ∃ e : ℕ,
      χ (eCRT.symm (coordEmb j ζ_E)) = (ι (ζ : ℚ_[ℓ])) ^ e := by
    intro j
    have hpow1 : (χ (eCRT.symm (coordEmb j ζ_E))) ^ d = 1 := by
      rw [← map_pow, ← map_pow, ← Units.val_pow_eq_pow_val, ← map_pow]
      have hzd : ζ_E ^ d = 1 := by rw [← hζ_E_ord, pow_orderOf_eq_one]
      rw [hzd, map_one, Units.val_one, map_one, map_one]
    have : NeZero d := ⟨by omega⟩
    obtain ⟨k, _, hk⟩ := hω_prim.eq_pow_of_pow_eq_one hpow1
    exact ⟨k, hk.symm⟩
  choose e he using he_exists
  refine ⟨ℓ, hℓ_inst, hℓ_ne, ζ, hζ, ι, θ_ℓ, m, α, e, hα_inj, hCE_prod, hθ_ℓ_pow, ?_⟩
  intro g hcop
  have hg_unit : IsUnit (Ideal.Quotient.mk (Ideal.span {CE}) g) := by
    obtain ⟨a, b, hab⟩ := hcop
    have h1 : Ideal.Quotient.mk (Ideal.span {CE}) g * Ideal.Quotient.mk (Ideal.span {CE}) a = 1 := by
      rw [← map_mul, ← map_one (Ideal.Quotient.mk (Ideal.span {CE})), Ideal.Quotient.eq,
        Ideal.mem_span_singleton]
      exact ⟨-b, by linear_combination hab⟩
    exact isUnit_iff_exists_inv.mpr ⟨_, h1⟩
  let u_mk : (E[X] ⧸ Ideal.span {CE})ˣ := hg_unit.unit
  let v : (Fin m → E)ˣ := Units.map eCRT.toRingHom.toMonoidHom u_mk
  have hv_val : ∀ j : Fin m, (v : Fin m → E) j = g.eval (α j) := fun j => by
    change eCRT (Ideal.Quotient.mk (Ideal.span {CE}) g) j = g.eval (α j)
    exact heCRT_mk g j
  let u_j : Fin m → Eˣ := fun j => Units.map (Pi.evalRingHom (fun _ => E) j).toMonoidHom v
  have hu_j_val : ∀ j : Fin m, (u_j j : E) = g.eval (α j) := fun j => hv_val j
  refine ⟨∏ j : Fin m, (u_j j) ^ e j, ?_, ?_⟩
  · change Units.coeHom E (∏ j : Fin m, (u_j j) ^ e j) = _
    rw [map_prod]
    simp [hu_j_val]
  · have hu_mk_eq : Ideal.Quotient.mk (Ideal.span {CE}) g = (u_mk : E[X] ⧸ Ideal.span {CE}) := rfl
    have heCRT_v : (u_mk : E[X] ⧸ Ideal.span {CE}) = eCRT.symm (v : Fin m → E) := by
      change (u_mk : E[X] ⧸ Ideal.span {CE}) = eCRT.symm (eCRT (u_mk : E[X] ⧸ Ideal.span {CE}))
      exact (eCRT.symm_apply_apply _).symm
    rw [hu_mk_eq, heCRT_v, hcoord_prod v]
    change χ (eCRT.symm (Units.coeHom (Fin m → E) _)) = ι (Units.coeHom ℚ_[ℓ] (θ_ℓ _))
    rw [map_prod (Units.coeHom (Fin m → E)), map_prod eCRT.symm, map_prod χ,
      map_prod θ_ℓ, map_prod (Units.coeHom ℚ_[ℓ]), map_prod ι]
    refine Finset.prod_congr rfl fun j _ => ?_
    obtain ⟨t, ht⟩ := hlog (u_j j)
    change χ (eCRT.symm ((coordEmb j (u_j j) : Fin m → E))) = ι ((θ_ℓ (u_j j ^ e j) : ℚ_[ℓ]))
    rw [← ht, map_pow, Units.val_pow_eq_pow_val, map_pow, map_pow, he j, ← pow_mul, ← pow_mul,
      hθ_ℓ_gen (t * e j), mul_comm (e j) t]
    simp [ζ_u]

/-! ### Norm of `C a - X` in `AdjoinRoot Q` and closed points of `Spec E[X][1/CE]` -/

/-- For a monic irreducible `Q ∈ E[X]` and `a ∈ E`,
`Algebra.norm E (algebraMap E (AdjoinRoot Q) a - AdjoinRoot.root Q) = Q.eval a`. -/
private lemma algebra_norm_sub_root_adjoinRoot {E : Type*} [Field E] {Q : E[X]}
    (hQ : Q.Monic) (hQ_irr : Irreducible Q) (a : E) :
    Algebra.norm E (algebraMap E (AdjoinRoot Q) a - AdjoinRoot.root Q) = Q.eval a := by
  have : Fact (Irreducible Q) := ⟨hQ_irr⟩
  let pb := AdjoinRoot.powerBasis hQ.ne_zero
  have hmin : minpoly E pb.gen = Q := by
    have haev : Polynomial.aeval pb.gen Q = 0 := by
      change Polynomial.aeval (AdjoinRoot.root Q) Q = 0
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    exact (minpoly.eq_of_irreducible_of_monic hQ_irr haev hQ).symm
  have hcp : (Algebra.leftMulMatrix pb.basis pb.gen).charpoly = Q := by
    rw [charpoly_leftMulMatrix pb, hmin]
  calc Algebra.norm E (algebraMap E (AdjoinRoot Q) a - AdjoinRoot.root Q)
      = (Algebra.leftMulMatrix pb.basis (algebraMap E (AdjoinRoot Q) a - AdjoinRoot.root Q)).det :=
          Algebra.norm_eq_matrix_det pb.basis _
    _ = (Matrix.scalar (Fin pb.dim) a - Algebra.leftMulMatrix pb.basis pb.gen).det := by
          rw [map_sub, Algebra.algebraMap_eq_smul_one, map_smul, map_one]
          congr 2
          ext i j
          simp [Matrix.scalar_apply, Matrix.one_apply, Matrix.diagonal_apply]
    _ = (Algebra.leftMulMatrix pb.basis pb.gen).charpoly.eval a := (Matrix.eval_charpoly _ a).symm
    _ = Q.eval a := by rw [hcp]

section SpecAwayClosedPoints

open AlgebraicGeometry CategoryTheory

variable {E : Type} [Field E] {CE : E[X]}

/-- `Localization.Away CE` is a Noetherian domain for nonzero `CE`. -/
private lemma isDomain_away_monic (hCE : CE.Monic) : IsDomain (Localization.Away CE) :=
  Stacks.GenericFiniteEtale.isDomain_away E hCE.ne_zero

private instance isNoetherianRing_away : IsNoetherianRing (Localization.Away CE) :=
  IsLocalization.isNoetherianRing (Submonoid.powers CE) _ inferInstance

private instance finiteType_away : Algebra.FiniteType E (Localization.Away CE) :=
  Algebra.FiniteType.trans (S := E[X]) inferInstance
    (IsLocalization.finiteType_of_monoid_fg (Submonoid.powers CE) _)

/-- The `E`-algebra map `E[X][1/CE] →ₐ[E] AdjoinRoot Q` for a monic irreducible `Q ∤ CE`. -/
private noncomputable def evalAtPrime {Q : E[X]} (hQ_irr : Irreducible Q) (hndvd : ¬ Q ∣ CE) :
    Localization.Away CE →ₐ[E] AdjoinRoot Q :=
  letI : Fact (Irreducible Q) := ⟨hQ_irr⟩
  let hunit : IsUnit (AdjoinRoot.mk Q CE) := by
    apply isUnit_iff_ne_zero.mpr
    intro h0
    exact hndvd ((AdjoinRoot.mk_eq_zero).mp h0)
  { IsLocalization.Away.lift (S := Localization.Away CE) CE hunit with
    commutes' := fun c => by
      change IsLocalization.Away.lift (S := Localization.Away CE) CE hunit
        (algebraMap E[X] (Localization.Away CE) (Polynomial.C c)) = _
      rw [IsLocalization.Away.lift_eq CE hunit]
      rfl }

private lemma evalAtPrime_algebraMap {Q : E[X]} (hQ_irr : Irreducible Q) (hndvd : ¬ Q ∣ CE)
    (p : E[X]) :
    evalAtPrime hQ_irr hndvd (algebraMap E[X] (Localization.Away CE) p) = AdjoinRoot.mk Q p := by
  let : Fact (Irreducible Q) := ⟨hQ_irr⟩
  unfold evalAtPrime
  exact IsLocalization.Away.lift_eq CE
    (isUnit_iff_ne_zero.mpr fun h0 => hndvd (AdjoinRoot.mk_eq_zero.mp h0)) p

private lemma evalAtPrime_surjective {Q : E[X]} (hQ_irr : Irreducible Q) (hndvd : ¬ Q ∣ CE) :
    Function.Surjective (evalAtPrime hQ_irr hndvd) := by
  intro x
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  exact ⟨algebraMap E[X] (Localization.Away CE) p, evalAtPrime_algebraMap hQ_irr hndvd p⟩

/-- The closed point of `Spec E[X][1/CE]` attached to a monic irreducible `Q ∈ primes E` with `Q ∤ CE`. -/
private noncomputable def closedPointOfPrime {Q : E[X]} (hQ_irr : Irreducible Q)
    (hndvd : ¬ Q ∣ CE) :
    closedPoints (Spec (.of (Localization.Away CE))) :=
  letI : Fact (Irreducible Q) := ⟨hQ_irr⟩
  let φ := evalAtPrime hQ_irr hndvd
  let pt : Spec (.of (Localization.Away CE)) :=
    (Scheme.SpecToEquivOfField (AdjoinRoot Q) (Spec (.of (Localization.Away CE)))
      (Spec.map (CommRingCat.ofHom φ.toRingHom))).1
  ⟨pt, by
    let pt' : PrimeSpectrum (Localization.Away CE) := pt
    change IsClosed ({pt'} : Set (PrimeSpectrum (Localization.Away CE)))
    rw [PrimeSpectrum.isClosed_singleton_iff_isMaximal]
    have hker : pt'.asIdeal = RingHom.ker φ.toRingHom := by
      ext a
      change a ∈ Ideal.comap φ.toRingHom (IsLocalRing.closedPoint (AdjoinRoot Q)).asIdeal ↔ _
      simp [IsLocalRing.closedPoint]
    rw [hker]
    exact RingHom.ker_isMaximal_of_surjective φ.toRingHom (evalAtPrime_surjective hQ_irr hndvd)⟩

private lemma asIdeal_closedPointOfPrime {Q : E[X]} (hQ_irr : Irreducible Q) (hndvd : ¬ Q ∣ CE) :
    (closedPointOfPrime hQ_irr hndvd).1.asIdeal = RingHom.ker (evalAtPrime hQ_irr hndvd).toRingHom := by
  let : Fact (Irreducible Q) := ⟨hQ_irr⟩
  ext a
  change a ∈ Ideal.comap (evalAtPrime hQ_irr hndvd).toRingHom
    (IsLocalRing.closedPoint (AdjoinRoot Q)).asIdeal ↔ _
  simp [IsLocalRing.closedPoint]

/-- Compatibility of `fieldToResidue` and `Stacks.ArtinSchreier.residueRingHom` on `Spec A`. -/
private lemma fieldToResidue_specStruct_eq {A : Type} [CommRing A] [Algebra E A]
    (y : Spec (.of A)) :
    (AlgebraicGeometry.fieldToResidue (ChowlaDraft.specStruct E A) y).hom =
      (Stacks.ArtinSchreier.residueRingHom A y).comp (algebraMap E A) := by
  have h1 : AlgebraicGeometry.fieldToResidue (ChowlaDraft.specStruct E A) y =
      CommRingCat.ofHom (algebraMap E A) ≫
        Spec.preimage ((Spec (.of A)).fromSpecResidueField y) := by
    unfold AlgebraicGeometry.fieldToResidue AlgebraicGeometry.fieldToStalk ChowlaDraft.specStruct
    rw [← Category.assoc (Scheme.ΓSpecIso _).inv, ← Scheme.ΓSpecIso_inv_naturality,
      Category.assoc, Category.assoc]
    congr 1
    apply Spec.map_injective
    rw [Spec.map_preimage, ← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField,
      ← Spec.map_comp, ← Scheme.Spec.algebraMap_residueFieldIso_inv]
  exact congrArg CommRingCat.Hom.hom h1

/-- Residue field `E`-algebra equivalence `κ(closedPointOfPrime Q) ≃ₐ[E] AdjoinRoot Q`. -/
private noncomputable def residueEquivOfPrime {Q : E[X]} (hQ_irr : Irreducible Q)
    (hndvd : ¬ Q ∣ CE) :
    letI : Fact (Irreducible Q) := ⟨hQ_irr⟩
    letI := Stacks.ArtinSchreier.residueAlgebra E (Localization.Away CE)
      (closedPointOfPrime hQ_irr hndvd).1
    (Spec (.of (Localization.Away CE))).residueField (closedPointOfPrime hQ_irr hndvd).1 ≃ₐ[E]
      AdjoinRoot Q :=
  letI : Fact (Irreducible Q) := ⟨hQ_irr⟩
  letI := Stacks.ArtinSchreier.residueAlgebra E (Localization.Away CE)
    (closedPointOfPrime hQ_irr hndvd).1
  let φ := evalAtPrime hQ_irr hndvd
  let emb := (Scheme.SpecToEquivOfField (AdjoinRoot Q) (Spec (.of (Localization.Away CE)))
    (Spec.map (CommRingCat.ofHom φ.toRingHom))).2
  have hemb_comp : ∀ a : Localization.Away CE,
      emb.hom (Stacks.ArtinSchreier.residueRingHom (Localization.Away CE)
        (closedPointOfPrime hQ_irr hndvd).1 a) = φ a := fun a => by
    have h := (Scheme.SpecToEquivOfField (AdjoinRoot Q) (Spec (.of (Localization.Away CE)))).symm_apply_apply
      (Spec.map (CommRingCat.ofHom φ.toRingHom))
    simp only [Scheme.SpecToEquivOfField_symm_apply] at h
    rw [← Spec.map_preimage ((Spec (.of (Localization.Away CE))).fromSpecResidueField _),
      ← Spec.map_comp] at h
    exact congrArg (fun ψ => ψ.hom a) (Spec.map_injective h)
  AlgEquiv.ofBijective
    { emb.hom with
      commutes' := fun c => (hemb_comp (algebraMap E _ c)).trans (φ.commutes c) }
    ⟨emb.hom.injective, fun x => by
      obtain ⟨a, ha⟩ := evalAtPrime_surjective hQ_irr hndvd x
      exact ⟨Stacks.ArtinSchreier.residueRingHom _ _ a, (hemb_comp a).trans ha⟩⟩

private lemma residueEquivOfPrime_residueRingHom {Q : E[X]} (hQ_irr : Irreducible Q)
    (hndvd : ¬ Q ∣ CE) (a : Localization.Away CE) :
    residueEquivOfPrime hQ_irr hndvd
      (Stacks.ArtinSchreier.residueRingHom (Localization.Away CE)
        (closedPointOfPrime hQ_irr hndvd).1 a) =
      evalAtPrime hQ_irr hndvd a := by
  let : Fact (Irreducible Q) := ⟨hQ_irr⟩
  have h := (Scheme.SpecToEquivOfField (AdjoinRoot Q) (Spec (.of (Localization.Away CE)))).symm_apply_apply
    (Spec.map (CommRingCat.ofHom (evalAtPrime hQ_irr hndvd).toRingHom))
  simp only [Scheme.SpecToEquivOfField_symm_apply] at h
  rw [← Spec.map_preimage ((Spec (.of (Localization.Away CE))).fromSpecResidueField _),
    ← Spec.map_comp] at h
  exact congrArg (fun ψ => ψ.hom a) (Spec.map_injective h)

private lemma residueDegree_closedPointOfPrime {Q : E[X]} (hQ_monic : Q.Monic)
    (hQ_irr : Irreducible Q) (hndvd : ¬ Q ∣ CE) :
    Stacks.EtaleCohomology.residueDegree (ChowlaDraft.specStruct E (Localization.Away CE))
      (closedPointOfPrime hQ_irr hndvd).1 = Q.natDegree := by
  let : Fact (Irreducible Q) := ⟨hQ_irr⟩
  unfold Stacks.EtaleCohomology.residueDegree
  have halg : (AlgebraicGeometry.fieldToResidue (ChowlaDraft.specStruct E (Localization.Away CE))
      (closedPointOfPrime hQ_irr hndvd).1).hom.toAlgebra =
      Stacks.ArtinSchreier.residueAlgebra E (Localization.Away CE)
        (closedPointOfPrime hQ_irr hndvd).1 := by
    apply Algebra.algebra_ext
    intro c
    exact congrArg (fun f : E →+* _ => f c) (fieldToResidue_specStruct_eq _)
  rw [halg]
  let := Stacks.ArtinSchreier.residueAlgebra E (Localization.Away CE)
    (closedPointOfPrime hQ_irr hndvd).1
  rw [(residueEquivOfPrime hQ_irr hndvd).toLinearEquiv.finrank_eq,
    (AdjoinRoot.powerBasis hQ_monic.ne_zero).finrank, AdjoinRoot.powerBasis_dim]

/-- Bijection `{Q ∈ primes E | ¬ Q ∣ CE} ≃ closedPoints (Spec E[X][1/CE])`. -/
private lemma closedPointOfPrime_bijective (hCE : CE.Monic) (hCE1 : 1 ≤ CE.natDegree) :
    Function.Bijective (fun Q : {Q : E[X] // Q ∈ primes E ∧ ¬ Q ∣ CE} =>
      closedPointOfPrime Q.2.1.2 Q.2.2) := by
  constructor
  · rintro ⟨Q₁, hQ₁, hnd₁⟩ ⟨Q₂, hQ₂, hnd₂⟩ hEq
    apply Subtype.ext
    have hId : (closedPointOfPrime hQ₁.2 hnd₁).1.asIdeal =
        (closedPointOfPrime hQ₂.2 hnd₂).1.asIdeal :=
      congrArg (fun y => y.1.asIdeal) hEq
    rw [asIdeal_closedPointOfPrime, asIdeal_closedPointOfPrime] at hId
    have hcomap : ∀ {Q : E[X]} (hQi : Irreducible Q) (hnd : ¬ Q ∣ CE),
        Ideal.comap (algebraMap E[X] (Localization.Away CE))
          (RingHom.ker (evalAtPrime hQi hnd).toRingHom) = Ideal.span {Q} := by
      intro Q hQi hnd
      ext p
      simp only [Ideal.mem_comap, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        evalAtPrime_algebraMap, AdjoinRoot.mk_eq_zero, Ideal.mem_span_singleton]
    have hsp : Ideal.span ({Q₁} : Set E[X]) = Ideal.span ({Q₂} : Set E[X]) := by
      rw [← hcomap hQ₁.2 hnd₁, ← hcomap hQ₂.2 hnd₂, hId]
    have hass : Associated Q₁ Q₂ := Ideal.span_singleton_eq_span_singleton.mp hsp
    exact Polynomial.eq_of_monic_of_associated hQ₁.1 hQ₂.1 hass
  · intro y
    let y' : PrimeSpectrum (Localization.Away CE) := y.1
    have hmax : y'.asIdeal.IsMaximal :=
      (PrimeSpectrum.isClosed_singleton_iff_isMaximal y').mp y.2
    let 𝔭 := Ideal.under E[X] y'.asIdeal
    have h𝔭_prime : 𝔭.IsPrime := Ideal.IsPrime.comap _
    have hCE_not_mem : CE ∉ 𝔭 := by
      intro hmem
      have hu : IsUnit (algebraMap E[X] (Localization.Away CE) CE) :=
        IsLocalization.Away.algebraMap_isUnit CE
      exact hmax.ne_top (Ideal.eq_top_of_isUnit_mem y'.asIdeal hmem hu)
    -- Show `𝔭 ≠ ⊥`: otherwise `y'.asIdeal = ⊥`, contradicting that `CE + 1` has an irreducible factor `Q ∤ CE`.
    have h𝔭_ne_bot : 𝔭 ≠ ⊥ := by
      intro hbot
      have hy_bot : y'.asIdeal = ⊥ := by
        rw [← IsLocalization.map_under (Submonoid.powers CE) (Localization.Away CE) y'.asIdeal]
        change Ideal.map (algebraMap E[X] (Localization.Away CE)) 𝔭 = ⊥
        rw [hbot, Ideal.map_bot]
      have hlt : (1 : E[X]).degree < CE.degree := by
        rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree hCE.ne_zero]
        exact_mod_cast (by omega : 0 < CE.natDegree)
      have hCE1_monic : (CE + 1).Monic := hCE.add_of_left hlt
      have hCE1_deg : (CE + 1).natDegree = CE.natDegree :=
        Polynomial.natDegree_add_eq_left_of_degree_lt hlt
      have hCE1_nu : ¬ IsUnit (CE + 1) := by
        intro hu
        have := Polynomial.natDegree_eq_zero_of_isUnit hu
        omega
      obtain ⟨Q, hQ_irr, hQ_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hCE1_nu hCE1_monic.ne_zero
      have hQ_ndvd : ¬ Q ∣ CE := by
        intro hQCE
        have hQ1 : Q ∣ (1 : E[X]) := by
          have := dvd_sub hQ_dvd hQCE
          simpa using this
        exact hQ_irr.not_isUnit (isUnit_of_dvd_one hQ1)
      let yQ := closedPointOfPrime hQ_irr hQ_ndvd
      have hyQ_ne_bot : yQ.1.asIdeal ≠ ⊥ := by
        intro h0
        have hQmem : algebraMap E[X] (Localization.Away CE) Q ∈ yQ.1.asIdeal := by
          rw [asIdeal_closedPointOfPrime, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            evalAtPrime_algebraMap, AdjoinRoot.mk_eq_zero]
        rw [h0, Ideal.mem_bot] at hQmem
        have hQ0 : Q = 0 :=
          IsLocalization.injective (Localization.Away CE)
            (powers_le_nonZeroDivisors_of_noZeroDivisors hCE.ne_zero)
            (hQmem.trans (map_zero _).symm)
        exact hQ_irr.ne_zero hQ0
      have hbot_le : y'.asIdeal < yQ.1.asIdeal := by
        rw [hy_bot]; exact bot_lt_iff_ne_bot.mpr hyQ_ne_bot
      exact yQ.1.isPrime.ne_top (hmax.eq_of_le yQ.1.isPrime.ne_top hbot_le.le ▸
        (ne_of_lt hbot_le).symm |> fun h => absurd rfl h)
    -- Since `E[X]` is a PID, `𝔭 = Ideal.span {Q}` for a monic irreducible `Q`.
    obtain ⟨Q₀, hQ₀⟩ := IsPrincipalIdealRing.principal 𝔭
    have hQ₀' : 𝔭 = Ideal.span {Q₀} := hQ₀
    have hQ₀_ne : Q₀ ≠ 0 := by
      intro h0; apply h𝔭_ne_bot; rw [hQ₀', h0, Ideal.span_singleton_eq_bot]
    have hQ₀_prime : Prime Q₀ := by
      rw [← Ideal.span_singleton_prime hQ₀_ne, ← hQ₀']
      exact h𝔭_prime
    let Q := normalize Q₀
    have hQ_monic : Q.Monic := Polynomial.monic_normalize hQ₀_ne
    have hQ_irr : Irreducible Q := (normalize_associated Q₀).symm.irreducible hQ₀_prime.irreducible
    have h𝔭_eq : 𝔭 = Ideal.span {Q} := by
      rw [hQ₀']
      exact Ideal.span_singleton_eq_span_singleton.mpr (normalize_associated Q₀).symm
    have hQ_ndvd : ¬ Q ∣ CE := by
      intro hd
      apply hCE_not_mem
      rw [h𝔭_eq, Ideal.mem_span_singleton]
      exact hd
    refine ⟨⟨Q, ⟨hQ_monic, hQ_irr⟩, hQ_ndvd⟩, ?_⟩
    apply Subtype.ext
    apply PrimeSpectrum.ext
    change (closedPointOfPrime hQ_irr hQ_ndvd).1.asIdeal = y'.asIdeal
    rw [asIdeal_closedPointOfPrime]
    have hcomap_eq : Ideal.under E[X] (RingHom.ker (evalAtPrime hQ_irr hQ_ndvd).toRingHom) = 𝔭 := by
      rw [h𝔭_eq]
      ext p
      simp only [Ideal.mem_under, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        evalAtPrime_algebraMap, AdjoinRoot.mk_eq_zero, Ideal.mem_span_singleton]
    rw [← IsLocalization.map_under (Submonoid.powers CE) (Localization.Away CE)
        (RingHom.ker (evalAtPrime hQ_irr hQ_ndvd).toRingHom),
      ← IsLocalization.map_under (Submonoid.powers CE) (Localization.Away CE) y'.asIdeal,
      hcomap_eq]

end SpecAwayClosedPoints

end PadicRootAndClosedPoints

/-! ## §4. The Kummer `Eˣ`-torsor cover, Frobenius norm formula, and Deligne conclusions -/

section KummerCover

open CategoryTheory AlgebraicGeometry Polynomial Stacks.Frobenius Stacks.EtaleCohomology

section KummerAlgebra

variable (E : Type*) [Field E] [Fintype E] {A : Type*} [CommRing A] [Algebra E A] (u : Aˣ)

/-- The Kummer polynomial `X ^ (|E| - 1) - u` over an `E`-algebra `A`. -/
private noncomputable def kummerPoly : A[X] :=
  Polynomial.X ^ (Fintype.card E - 1) - Polynomial.C (u : A)

omit [Algebra E A] in
private lemma monic_kummerPoly : (kummerPoly E u).Monic :=
  monic_X_pow_sub_C (u : A) (by have := Fintype.one_lt_card (α := E); omega)

private lemma card_sub_one_cast_eq_neg_one :
    ((Fintype.card E - 1 : ℕ) : A) = -1 := by
  have h1 : 1 ≤ Fintype.card E := Fintype.card_pos
  have h0 : (Fintype.card E : A) = 0 := by
    rw [← map_natCast (algebraMap E A), FiniteField.cast_card_eq_zero, map_zero]
  have hadd : ((Fintype.card E - 1 : ℕ) : A) + 1 = (Fintype.card E : A) := by
    rw [← Nat.cast_one (R := A), ← Nat.cast_add, Nat.sub_add_cancel h1]
  linear_combination hadd + h0

private lemma derivative_kummerPoly :
    derivative (kummerPoly E u) = -Polynomial.X ^ (Fintype.card E - 1 - 1) := by
  rw [kummerPoly, derivative_sub, derivative_X_pow, derivative_C, sub_zero,
    card_sub_one_cast_eq_neg_one E, map_neg, map_one, neg_one_mul]

/-- The Kummer polynomial `X ^ (|E| - 1) - u` with unit `1` forms a standard étale pair. -/
private noncomputable def kummerStandardEtalePair : StandardEtalePair A where
  f := kummerPoly E u
  monic_f := monic_kummerPoly E u
  g := 1
  cond := ⟨-Polynomial.C ((u⁻¹ : Aˣ) : A) * Polynomial.X, -Polynomial.C ((u⁻¹ : Aˣ) : A), 0, by
    have hd1 : 1 ≤ Fintype.card E - 1 := by have := Fintype.one_lt_card (α := E); omega
    have hxpow : Polynomial.X ^ (Fintype.card E - 1 - 1) * Polynomial.X =
        (Polynomial.X : A[X]) ^ (Fintype.card E - 1) := by
      rw [← pow_succ, Nat.sub_add_cancel hd1]
    rw [derivative_kummerPoly, kummerPoly, pow_zero]
    calc (-Polynomial.X ^ (Fintype.card E - 1 - 1)) * (-Polynomial.C ((u⁻¹ : Aˣ) : A) * Polynomial.X) +
          (Polynomial.X ^ (Fintype.card E - 1) - Polynomial.C (u : A)) *
            (-Polynomial.C ((u⁻¹ : Aˣ) : A))
        = Polynomial.C ((u⁻¹ : Aˣ) : A) * (Polynomial.X ^ (Fintype.card E - 1 - 1) * Polynomial.X) -
            Polynomial.C ((u⁻¹ : Aˣ) : A) * Polynomial.X ^ (Fintype.card E - 1) +
            Polynomial.C (u : A) * Polynomial.C ((u⁻¹ : Aˣ) : A) := by ring
      _ = Polynomial.C ((u : A) * ((u⁻¹ : Aˣ) : A)) := by rw [hxpow, ← map_mul]; ring
      _ = 1 := by simp⟩

/-- The Kummer algebra `A[X] / (X ^ (|E| - 1) - u)`. -/
private abbrev KummerRing := AdjoinRoot (kummerPoly E u)

private noncomputable def kummerRingEquiv :
    (kummerStandardEtalePair E u).Ring ≃ₐ[A] KummerRing E u :=
  (kummerStandardEtalePair E u).equivAwayAdjoinRoot.trans
    ((IsLocalization.atUnits (KummerRing E u)
      (Submonoid.powers (AdjoinRoot.mk (kummerPoly E u) (1 : A[X])))
      (S := Localization.Away (AdjoinRoot.mk (kummerPoly E u) (1 : A[X]))) (by
        rintro _ ⟨n, rfl⟩
        change IsUnit ((AdjoinRoot.mk (kummerPoly E u) (1 : A[X])) ^ n)
        rw [map_one, one_pow]
        exact isUnit_one)).symm.restrictScalars A)

private instance etale_kummerRing : Algebra.Etale A (KummerRing E u) :=
  letI := Algebra.IsStandardEtale.of_equiv (kummerRingEquiv E u)
  inferInstance

private instance finite_kummerRing : Module.Finite A (KummerRing E u) :=
  (AdjoinRoot.powerBasis' (monic_kummerPoly E u)).finite

omit [Field E] [Algebra E A] in
private lemma kummerRoot_pow :
    (AdjoinRoot.root (kummerPoly E u)) ^ (Fintype.card E - 1) =
      algebraMap A (KummerRing E u) (u : A) := by
  have h := AdjoinRoot.eval₂_root (kummerPoly E u)
  rw [kummerPoly, eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at h
  exact h

/-- Multiplication `T ↦ a * T` by `a ∈ Eˣ` (packaged in `Additive Eˣ`) on `KummerRing E u`. -/
private noncomputable def kummerMul (a : Additive Eˣ) :
    KummerRing E u →ₐ[A] KummerRing E u :=
  AdjoinRoot.liftAlgHom (kummerPoly E u) (Algebra.ofId A (KummerRing E u))
    (algebraMap E (KummerRing E u) (Additive.toMul a).val * AdjoinRoot.root (kummerPoly E u)) (by
      change eval₂ _ _ (Polynomial.X ^ (Fintype.card E - 1) - Polynomial.C (u : A)) = 0
      rw [eval₂_sub, eval₂_X_pow, eval₂_C, mul_pow, ← map_pow,
        FiniteField.pow_card_sub_one_eq_one _ (Additive.toMul a).ne_zero, map_one, one_mul,
        kummerRoot_pow]
      exact sub_self _)

@[simp]
private lemma kummerMul_root (a : Additive Eˣ) :
    kummerMul E u a (AdjoinRoot.root (kummerPoly E u)) =
      algebraMap E (KummerRing E u) (Additive.toMul a).val * AdjoinRoot.root (kummerPoly E u) :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

private lemma kummerMul_zero : kummerMul E u 0 = AlgHom.id A (KummerRing E u) := by
  apply AdjoinRoot.algHom_ext
  simp

private lemma kummerMul_add (a b : Additive Eˣ) :
    kummerMul E u (a + b) = (kummerMul E u a).comp (kummerMul E u b) := by
  apply AdjoinRoot.algHom_ext
  rw [kummerMul_root, AlgHom.comp_apply, kummerMul_root, map_mul (kummerMul E u a),
    kummerMul_root,
    show kummerMul E u a (algebraMap E (KummerRing E u) (Additive.toMul b).val) =
        algebraMap E (KummerRing E u) (Additive.toMul b).val from by
      rw [IsScalarTower.algebraMap_apply E A (KummerRing E u), AlgHom.commutes]]
  change algebraMap E (KummerRing E u) ((Additive.toMul a).val * (Additive.toMul b).val) * _ = _
  rw [map_mul]
  ring

end KummerAlgebra

section KummerSchemeCover

variable (E : Type) [Field E] [Fintype E] (A : Type) [CommRing A] [Algebra E A] (u : Aˣ)

private noncomputable abbrev kummerCoverHom : Spec (.of (KummerRing E u)) ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A (KummerRing E u)))

private instance isFinite_kummerCoverHom : IsFinite (kummerCoverHom E A u) := by
  rw [IsFinite.SpecMap_iff]
  exact RingHom.finite_algebraMap.2 inferInstance

private instance etale_kummerCoverHom : Etale (kummerCoverHom E A u) := by
  rw [HasRingHomProperty.Spec_iff (P := @Etale)]
  exact RingHom.etale_algebraMap.2 inferInstance

/-- The Kummer finite étale cover `Spec A[T]/(T^{|E|-1} - u) → Spec A`. -/
private noncomputable def kummerCover : FiniteEtaleOver (Spec (.of A)) :=
  MorphismProperty.Over.mk ⊤ (kummerCoverHom E A u) ⟨inferInstance, inferInstance⟩

/-- Automorphism of the Kummer cover induced by `a ∈ Additive Eˣ`. -/
private noncomputable def kummerCoverMul (a : Additive Eˣ) :
    kummerCover E A u ⟶ kummerCover E A u :=
  MorphismProperty.Over.homMk (Spec.map (CommRingCat.ofHom (kummerMul E u a).toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    ext x
    exact (kummerMul E u a).commutes x)

private lemma kummerCoverMul_zero : kummerCoverMul E A u 0 = 𝟙 _ := by
  ext : 1
  change Spec.map _ = 𝟙 _
  rw [kummerMul_zero]
  exact Spec.map_id _

private lemma kummerCoverMul_add (a b : Additive Eˣ) :
    kummerCoverMul E A u (a + b) = kummerCoverMul E A u a ≫ kummerCoverMul E A u b := by
  ext : 1
  change Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp, kummerMul_add]
  rfl

variable {E A u}

private noncomputable def kummerFiberRingHom {s : GeometricPoint (Spec (.of A))}
    (p : (finiteEtaleFiberFunctor s).obj (kummerCover E A u)) :
    CommRingCat.of (KummerRing E u) ⟶ .of s.residueField :=
  Spec.preimage p.1

private lemma spec_map_kummerFiberRingHom {s : GeometricPoint (Spec (.of A))}
    (p : (finiteEtaleFiberFunctor s).obj (kummerCover E A u)) :
    Spec.map (kummerFiberRingHom p) = p.1 :=
  Spec.map_preimage _

private lemma kummerFiber_ext {s : GeometricPoint (Spec (.of A))}
    {p q : (finiteEtaleFiberFunctor s).obj (kummerCover E A u)}
    (h : kummerFiberRingHom p = kummerFiberRingHom q) : p = q := by
  apply Subtype.ext
  rw [← spec_map_kummerFiberRingHom p, ← spec_map_kummerFiberRingHom q, h]

private lemma kummerFiberRingHom_algebraMap {s : GeometricPoint (Spec (.of A))}
    (p q : (finiteEtaleFiberFunctor s).obj (kummerCover E A u)) (x : A) :
    (kummerFiberRingHom p).hom (algebraMap A (KummerRing E u) x) =
      (kummerFiberRingHom q).hom (algebraMap A (KummerRing E u) x) := by
  have h : CommRingCat.ofHom (algebraMap A (KummerRing E u)) ≫ kummerFiberRingHom p =
      CommRingCat.ofHom (algebraMap A (KummerRing E u)) ≫ kummerFiberRingHom q := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, spec_map_kummerFiberRingHom, spec_map_kummerFiberRingHom]
    exact p.2.trans q.2.symm
  exact congrArg (fun f => f.hom x) h

private lemma kummerFiberRingHom_map_kummerCoverMul {s : GeometricPoint (Spec (.of A))}
    (a : Additive Eˣ) (p : (finiteEtaleFiberFunctor s).obj (kummerCover E A u)) :
    kummerFiberRingHom ((finiteEtaleFiberFunctor s).map (kummerCoverMul E A u a) p) =
      CommRingCat.ofHom (kummerMul E u a).toRingHom ≫ kummerFiberRingHom p := by
  apply Spec.map_injective
  rw [spec_map_kummerFiberRingHom, Spec.map_comp, spec_map_kummerFiberRingHom]
  rfl

private noncomputable abbrev kummerFiberRoot {s : GeometricPoint (Spec (.of A))}
    (p : (finiteEtaleFiberFunctor s).obj (kummerCover E A u)) : s.residueField :=
  (kummerFiberRingHom p).hom (AdjoinRoot.root (kummerPoly E u))

private lemma kummerFiberRoot_pow {s : GeometricPoint (Spec (.of A))}
    (p : (finiteEtaleFiberFunctor s).obj (kummerCover E A u)) :
    kummerFiberRoot p ^ (Fintype.card E - 1) =
      (kummerFiberRingHom p).hom (algebraMap A (KummerRing E u) (u : A)) := by
  rw [kummerFiberRoot, ← map_pow, kummerRoot_pow]

private lemma kummerFiberRoot_ne_zero {s : GeometricPoint (Spec (.of A))}
    (p : (finiteEtaleFiberFunctor s).obj (kummerCover E A u)) :
    kummerFiberRoot p ≠ 0 := by
  intro h0
  have hd : Fintype.card E - 1 ≠ 0 := by have := Fintype.one_lt_card (α := E); omega
  have hpow := kummerFiberRoot_pow p
  rw [h0, zero_pow hd] at hpow
  have hu : IsUnit ((kummerFiberRingHom p).hom (algebraMap A (KummerRing E u) (u : A))) :=
    ((u.isUnit.map (algebraMap A (KummerRing E u))).map (kummerFiberRingHom p).hom)
  exact hu.ne_zero hpow.symm

/-- Every geometric fiber of the Kummer cover is nonempty. -/
private lemma nonempty_kummerFiber (E : Type) [Field E] [Fintype E] (A : Type) [CommRing A]
    [Algebra E A] (u : Aˣ) (s : GeometricPoint (Spec (.of A))) :
    Nonempty ((finiteEtaleFiberFunctor s).obj (kummerCover E A u)) := by
  let fA : A →+* s.residueField := (Spec.preimage s.hom).hom
  let P : s.residueField[X] := (kummerPoly E u).map fA
  have hP_monic : P.Monic := (monic_kummerPoly E u).map fA
  have hP_deg : P.degree ≠ 0 := by
    have hP_eq : P = Polynomial.X ^ (Fintype.card E - 1) - Polynomial.C (fA (u : A)) := by
      simp [P, kummerPoly]
    rw [Polynomial.degree_eq_natDegree hP_monic.ne_zero, hP_eq, Polynomial.natDegree_X_pow_sub_C]
    have h1 : 1 ≤ Fintype.card E - 1 := by have := Fintype.one_lt_card (α := E); omega
    intro h0
    have : Fintype.card E - 1 = 0 := by exact_mod_cast h0
    omega
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P hP_deg
  have hr_eval₂ : (kummerPoly E u).eval₂ fA r = 0 := by
    rwa [Polynomial.IsRoot, Polynomial.eval_map] at hr
  let φ : KummerRing E u →+* s.residueField := AdjoinRoot.lift fA r hr_eval₂
  refine ⟨⟨Spec.map (CommRingCat.ofHom φ), ?_⟩⟩
  change Spec.map (CommRingCat.ofHom φ) ≫ Spec.map (CommRingCat.ofHom (algebraMap A (KummerRing E u))) = s.hom
  rw [← Spec.map_comp, ← Spec.map_preimage s.hom]
  congr 1
  ext x
  exact AdjoinRoot.lift_of hr_eval₂

/-- `Additive Eˣ` acts simply transitively on every geometric fiber of the Kummer cover. -/
private lemma existsUnique_map_kummerCoverMul (s : GeometricPoint (Spec (.of A)))
    (p q : (finiteEtaleFiberFunctor s).obj (kummerCover E A u)) :
    ∃! a : Additive Eˣ, (finiteEtaleFiberFunctor s).map (kummerCoverMul E A u a) p = q := by
  let : Algebra E s.residueField :=
    ((kummerFiberRingHom p).hom.comp (algebraMap E (KummerRing E u))).toAlgebra
  have hE : ∀ c : E,
      (kummerFiberRingHom p).hom (algebraMap E (KummerRing E u) c) =
        algebraMap E s.residueField c := fun _ => rfl
  have hval : ∀ a : Additive Eˣ,
      kummerFiberRoot ((finiteEtaleFiberFunctor s).map (kummerCoverMul E A u a) p) =
        algebraMap E s.residueField (Additive.toMul a).val * kummerFiberRoot p := fun a => by
    rw [kummerFiberRoot, kummerFiberRingHom_map_kummerCoverMul]
    change (kummerFiberRingHom p).hom (kummerMul E u a (AdjoinRoot.root (kummerPoly E u))) = _
    rw [kummerMul_root, map_mul, hE]
  let r : s.residueField := kummerFiberRoot q / kummerFiberRoot p
  have hp0 : kummerFiberRoot p ≠ 0 := kummerFiberRoot_ne_zero p
  have hq0 : kummerFiberRoot q ≠ 0 := kummerFiberRoot_ne_zero q
  have hr0 : r ≠ 0 := div_ne_zero hq0 hp0
  have hr_pow_sub : r ^ (Fintype.card E - 1) = 1 := by
    rw [div_pow, kummerFiberRoot_pow q, kummerFiberRoot_pow p,
      kummerFiberRingHom_algebraMap q p, div_self]
    intro h0
    rw [← kummerFiberRoot_pow p] at h0
    exact pow_ne_zero _ hp0 h0
  have hr_pow : r ^ Fintype.card E = r := by
    have h1 : 1 ≤ Fintype.card E := Fintype.card_pos
    rw [← Nat.sub_add_cancel h1, pow_succ, hr_pow_sub, one_mul]
  obtain ⟨c, hc⟩ := Stacks.ArtinSchreier.exists_algebraMap_eq_of_pow_card_eq E hr_pow
  have hc0 : c ≠ 0 := by
    intro h0; rw [h0, map_zero] at hc; exact hr0 hc.symm
  let a : Additive Eˣ := Additive.ofMul (Units.mk0 c hc0)
  refine ⟨a, ?_, fun b hb => ?_⟩
  · apply kummerFiber_ext
    apply CommRingCat.hom_ext
    refine AdjoinRoot.ringHom_ext ?_ ?_
    · ext x
      rw [RingHom.comp_apply, RingHom.comp_apply, kummerFiberRingHom_map_kummerCoverMul]
      change (kummerFiberRingHom p).hom (kummerMul E u a (algebraMap A (KummerRing E u) x)) = _
      rw [AlgHom.commutes, kummerFiberRingHom_algebraMap p q]
      rfl
    · change kummerFiberRoot ((finiteEtaleFiberFunctor s).map (kummerCoverMul E A u a) p) =
        kummerFiberRoot q
      rw [hval a]
      change algebraMap E s.residueField c * kummerFiberRoot p = kummerFiberRoot q
      rw [hc]
      exact div_mul_cancel₀ _ hp0
  · have h := congrArg kummerFiberRoot hb
    rw [hval b] at h
    have hmul : algebraMap E s.residueField (Additive.toMul b).val =
        algebraMap E s.residueField c := by
      rw [hc]
      exact eq_div_of_mul_eq hp0 h
    have hEq : (Additive.toMul b).val = c := (algebraMap E s.residueField).injective hmul
    apply Additive.toMul.injective
    apply Units.ext
    exact hEq

/-- The Kummer cover packaged as an `Additive Eˣ`-torsor cover. -/
private noncomputable def kummerTorsorCover (E : Type) [Field E] [Fintype E] (A : Type) [CommRing A]
    [Algebra E A] (u : Aˣ) [ConnectedSpace (Spec (.of A))] :
    TorsorCover (Spec (.of A)) (Additive Eˣ) where
  cover := kummerCover E A u
  τ := kummerCoverMul E A u
  τ_zero := kummerCoverMul_zero E A u
  τ_add := kummerCoverMul_add E A u
  existsUnique := existsUnique_map_kummerCoverMul

/-! ### Frobenius action on the Kummer cover -/

private lemma kummerFiberRingHom_algebraMap_geometricPointAt (y : Spec (.of A))
    (p : (finiteEtaleFiberFunctor (geometricPointAt _ y)).obj (kummerCover E A u)) (x : A) :
    (kummerFiberRingHom p).hom (algebraMap A (KummerRing E u) x) =
      algebraMap ((Spec (.of A)).residueField y)
        (AlgebraicClosure ((Spec (.of A)).residueField y))
        (Stacks.ArtinSchreier.residueRingHom A y x) := by
  have h : CommRingCat.ofHom (algebraMap A (KummerRing E u)) ≫ kummerFiberRingHom p =
      Spec.preimage ((Spec (.of A)).fromSpecResidueField y) ≫
        CommRingCat.ofHom (algebraMap ((Spec (.of A)).residueField y)
          (AlgebraicClosure ((Spec (.of A)).residueField y))) := by
    apply Spec.map_injective
    refine (Spec.map_comp _ _).trans (Eq.trans ?_ (Spec.map_comp _ _).symm)
    rw [spec_map_kummerFiberRingHom, Spec.map_preimage]
    exact p.2
  exact congrArg (fun f => f.hom x) h

private lemma norm_residueRingHom_unit_ne_zero (E : Type) [Field E] [Fintype E] (A : Type)
    [CommRing A] [Algebra E A] (u : Aˣ) (y : Spec (.of A))
    [Finite ((Spec (.of A)).residueField y)] :
    letI := Stacks.ArtinSchreier.residueAlgebra E A y
    Algebra.norm E (Stacks.ArtinSchreier.residueRingHom A y (u : A)) ≠ 0 := by
  let := Stacks.ArtinSchreier.residueAlgebra E A y
  have hfin : Module.Finite E ((Spec (.of A)).residueField y) := Module.Finite.of_finite
  have hu_ne : Stacks.ArtinSchreier.residueRingHom A y (u : A) ≠ 0 :=
    (u.isUnit.map (Stacks.ArtinSchreier.residueRingHom A y)).ne_zero
  intro h0
  have hpow := FiniteField.algebraMap_norm_eq_pow (K := E)
    (x := Stacks.ArtinSchreier.residueRingHom A y (u : A))
  rw [h0, map_zero] at hpow
  exact pow_ne_zero _ hu_ne hpow.symm

/-- Arithmetic Frobenius at a closed point `y` acts on the Kummer fiber by multiplication by
`N_{κ(y)/E}(u(y))`. -/
private lemma kummer_smul_eq_of_arithmeticFrobenius [ConnectedSpace (Spec (.of A))]
    (y : Spec (.of A)) [Finite ((Spec (.of A)).residueField y)]
    (σ : EtaleFundamentalGroup (Spec (.of A)) (geometricPointAt _ y))
    (hσ : ∀ (V : FiniteEtaleOver (Spec (.of A))) (q : finiteEtaleFiber (geometricPointAt _ y) V),
      ((σ.asIso.app V).hom q).1 =
        Spec.map (CommRingCat.ofHom (residueGeometricFrobenius _ y).symm.toAlgHom.toRingHom) ≫ q.1)
    (p : (finiteEtaleFiberFunctor (geometricPointAt _ y)).obj (kummerCover E A u)) :
    σ • p = (finiteEtaleFiberFunctor _).map (kummerCoverMul E A u
        (Additive.ofMul (Units.mk0
          (letI := Stacks.ArtinSchreier.residueAlgebra E A y
           Algebra.norm E (Stacks.ArtinSchreier.residueRingHom A y (u : A)))
          (norm_residueRingHom_unit_ne_zero E A u y)))) p := by
  let := Stacks.ArtinSchreier.residueAlgebra E A y
  let : Algebra E (AlgebraicClosure ((Spec (.of A)).residueField y)) :=
    ((kummerFiberRingHom p).hom.comp (algebraMap E (KummerRing E u))).toAlgebra
  have hk : ∀ a : E, algebraMap E (AlgebraicClosure ((Spec (.of A)).residueField y)) a =
      algebraMap ((Spec (.of A)).residueField y) (AlgebraicClosure ((Spec (.of A)).residueField y))
        (algebraMap E ((Spec (.of A)).residueField y) a) := fun a => by
    change (kummerFiberRingHom p).hom (algebraMap E (KummerRing E u) a) = _
    rw [IsScalarTower.algebraMap_apply E A (KummerRing E u),
      kummerFiberRingHom_algebraMap_geometricPointAt]
    rfl
  have hσp : kummerFiberRingHom (σ • p) = kummerFiberRingHom p ≫
      CommRingCat.ofHom (residueGeometricFrobenius _ y).symm.toAlgHom.toRingHom := by
    apply Spec.map_injective
    refine (spec_map_kummerFiberRingHom _).trans (Eq.trans ?_ (Spec.map_comp _ _).symm)
    refine (hσ (kummerCover E A u) p).trans ?_
    rw [spec_map_kummerFiberRingHom]
    rfl
  apply kummerFiber_ext
  apply CommRingCat.hom_ext
  refine AdjoinRoot.ringHom_ext ?_ ?_
  · ext x
    exact (kummerFiberRingHom_algebraMap _ p x).trans (kummerFiberRingHom_algebraMap p _ x)
  · change kummerFiberRoot _ = kummerFiberRoot _
    rw [kummerFiberRoot, hσp, kummerFiberRoot, kummerFiberRingHom_map_kummerCoverMul]
    let nu : Additive Eˣ := Additive.ofMul (Units.mk0
      (Algebra.norm E (Stacks.ArtinSchreier.residueRingHom A y (u : A)))
      (norm_residueRingHom_unit_ne_zero E A u y))
    change (residueGeometricFrobenius _ y).symm (kummerFiberRoot p) =
      (kummerFiberRingHom p).hom (kummerMul E u nu (AdjoinRoot.root (kummerPoly E u)))
    rw [residueGeometricFrobenius_symm_apply, kummerMul_root, map_mul]
    change kummerFiberRoot p ^ Nat.card ((Spec (.of A)).residueField y) =
      algebraMap E (AlgebraicClosure ((Spec (.of A)).residueField y)) _ * kummerFiberRoot p
    have hfin : Module.Finite E ((Spec (.of A)).residueField y) := Module.Finite.of_finite
    have hcard_y : Nat.card ((Spec (.of A)).residueField y) =
        (Fintype.card E) ^ Module.finrank E ((Spec (.of A)).residueField y) := by
      rw [Module.natCard_eq_pow_finrank (K := E), Nat.card_eq_fintype_card]
    have hdvd : (Fintype.card E - 1) ∣ (Nat.card ((Spec (.of A)).residueField y) - 1) := by
      rw [hcard_y]
      exact Nat.sub_one_dvd_pow_sub_one _ _
    have hcard_pos : 1 ≤ Nat.card ((Spec (.of A)).residueField y) := by
      rw [hcard_y]
      exact Nat.one_le_pow _ _ Fintype.card_pos
    have hexp : Nat.card ((Spec (.of A)).residueField y) =
        (Fintype.card E - 1) *
          ((Nat.card ((Spec (.of A)).residueField y) - 1) / (Fintype.card E - 1)) + 1 := by
      rw [Nat.mul_div_cancel' hdvd, Nat.sub_add_cancel hcard_pos]
    rw [hexp, pow_succ, pow_mul, kummerFiberRoot_pow p,
      kummerFiberRingHom_algebraMap_geometricPointAt, ← map_pow, hk]
    congr 2
    rw [← Nat.card_eq_fintype_card (α := E)]
    exact (FiniteField.algebraMap_norm_eq_pow (K := E)
      (x := Stacks.ArtinSchreier.residueRingHom A y (u : A))).symm

/-- The Kummer character `π₁(Spec A, x) →* Eˣ`, inverted so that geometric Frobenius maps to
`+ N_{κ(y)/E}(u(y))`. -/
private noncomputable def kummerChar (E : Type) [Field E] [Fintype E] (A : Type) [CommRing A]
    [Algebra E A] (u : Aˣ) [ConnectedSpace (Spec (.of A))]
    (x : GeometricPoint (Spec (.of A))) : EtaleFundamentalGroup (Spec (.of A)) x →* Eˣ where
  toFun σ := (Additive.toMul (Multiplicative.toAdd
    ((kummerTorsorCover E A u).character x (nonempty_kummerFiber E A u x).some σ)))⁻¹
  map_one' := by simp
  map_mul' σ₁ σ₂ := by
    rw [map_mul, toAdd_mul, toMul_add, mul_inv, mul_comm]

private lemma continuous_kummerChar (E : Type) [Field E] [Fintype E] (A : Type) [CommRing A]
    [Algebra E A] (u : Aˣ) [ConnectedSpace (Spec (.of A))]
    (x : GeometricPoint (Spec (.of A))) [TopologicalSpace Eˣ] [DiscreteTopology Eˣ] :
    Continuous (kummerChar E A u x) := by
  let : TopologicalSpace (Multiplicative (Additive Eˣ)) := ⊥
  have : DiscreteTopology (Multiplicative (Additive Eˣ)) := ⟨rfl⟩
  have hchar : Continuous ((kummerTorsorCover E A u).character x
      (nonempty_kummerFiber E A u x).some) :=
    (kummerTorsorCover E A u).continuous_character x _
  exact (continuous_of_discreteTopology (f := fun z : Multiplicative (Additive Eˣ) =>
    (Additive.toMul (Multiplicative.toAdd z))⁻¹)).comp hchar

/-- On the geometric Frobenius element at a closed point `y`, `kummerChar` evaluates to
`N_{κ(y)/E}(u(y))`. -/
private lemma kummerChar_geometricFrobeniusFamily (E : Type) [Field E] [Fintype E] (A : Type)
    [CommRing A] [Algebra E A] (u : Aˣ) [ConnectedSpace (Spec (.of A))]
    [Algebra.FiniteType E A]
    (x : GeometricPoint (Spec (.of A))) (y : closedPoints (Spec (.of A))) :
    (kummerChar E A u x
      (geometricFrobeniusFamily (ChowlaDraft.specStruct E A) x y) : E) =
      (letI := Stacks.ArtinSchreier.residueAlgebra E A y.1
       Algebra.norm E (Stacks.ArtinSchreier.residueRingHom A y.1 (u : A))) := by
  have : Finite ((Spec (.of A)).residueField y.1) :=
    finite_residueField (ChowlaDraft.specStruct E A) y.1 y.2
  let t := (nonempty_finiteEtaleFiberFunctorIso (Spec (.of A))
    (geometricPointAt (Spec (.of A)) y.1) x).some
  let p₀ : (finiteEtaleFiberFunctor (geometricPointAt (Spec (.of A)) y.1)).obj
      (kummerTorsorCover E A u).cover :=
    (nonempty_kummerFiber E A u (geometricPointAt (Spec (.of A)) y.1)).some
  let q₀ : (finiteEtaleFiberFunctor x).obj (kummerTorsorCover E A u).cover :=
    (nonempty_kummerFiber E A u x).some
  have hgf : geometricFrobeniusFamily (ChowlaDraft.specStruct E A) x y =
      (etaleFundamentalGroupMulEquiv t (frobeniusDataOfPath x y t).localElement)⁻¹ := rfl
  have hloc : Multiplicative.toAdd ((kummerTorsorCover E A u).character
      (geometricPointAt _ y.1) p₀ (frobeniusDataOfPath x y t).localElement) =
      Additive.ofMul (Units.mk0
        (letI := Stacks.ArtinSchreier.residueAlgebra E A y.1
         Algebra.norm E (Stacks.ArtinSchreier.residueRingHom A y.1 (u : A)))
        (norm_residueRingHom_unit_ne_zero E A u y.1)) :=
    (kummerTorsorCover E A u).character_eq_of_smul _ p₀ _ p₀
      (kummer_smul_eq_of_arithmeticFrobenius y.1 _ (localElement_app_coe x y t) p₀)
  have hchar : (kummerTorsorCover E A u).character x q₀
      (geometricFrobeniusFamily (ChowlaDraft.specStruct E A) x y) =
      ((kummerTorsorCover E A u).character (geometricPointAt _ y.1) p₀
        (frobeniusDataOfPath x y t).localElement)⁻¹ := by
    rw [hgf, map_inv]
    exact congrArg Inv.inv ((kummerTorsorCover E A u).character_etaleFundamentalGroupMulEquiv
      t p₀ q₀ (frobeniusDataOfPath x y t).localElement)
  change (((Additive.toMul (Multiplicative.toAdd
    ((kummerTorsorCover E A u).character x q₀
      (geometricFrobeniusFamily (ChowlaDraft.specStruct E A) x y))))⁻¹ : Eˣ) : E) = _
  rw [hchar, toAdd_inv, toMul_neg, inv_inv, hloc]
  rfl

end KummerSchemeCover

/-! ### Rank-one `GL₁` representations and Deligne's conclusions -/

section RankOneDeligne

open IsDedekindDomain NumberField
open scoped NumberField

/-- Canonical homomorphism `Kˣ →* GL (Fin 1) K`. -/
private def gl1OfUnit {K : Type*} [Field K] : Kˣ →* GL (Fin 1) K where
  toFun u :=
    { val := Matrix.diagonal (fun _ => (u : K))
      inv := Matrix.diagonal (fun _ => (u⁻¹ : K))
      val_inv := by ext i j; fin_cases i; fin_cases j; simp
      inv_val := by ext i j; fin_cases i; fin_cases j; simp }
  map_one' := by ext i j; fin_cases i; fin_cases j; simp
  map_mul' u v := by ext i j; fin_cases i; fin_cases j; simp

@[simp]
private lemma gl1OfUnit_val_zero {K : Type*} [Field K] (u : Kˣ) :
    ((gl1OfUnit u : GL (Fin 1) K) : Matrix (Fin 1) (Fin 1) K) 0 0 = (u : K) := by
  simp [gl1OfUnit]

private lemma charpoly_gl1OfUnit {K : Type*} [Field K] (u : Kˣ) :
    ((gl1OfUnit u : GL (Fin 1) K) : Matrix (Fin 1) (Fin 1) K).charpoly =
      Polynomial.X - Polynomial.C (u : K) := by
  change (Matrix.diagonal (fun _ : Fin 1 => (u : K))).charpoly = Polynomial.X - Polynomial.C (u : K)
  rw [Matrix.charpoly_diagonal]
  simp

/-- Any rank-one `ℚ_ℓ`-representation factoring continuously through a finite discrete group `H`
via a character taking values in powers of a root of unity `ζ ∈ ℤ_ℓ` satisfies Deligne's
conclusions along every embedding `ι : ℚ_ℓ →+* ℂ`. -/
private lemma hasDeligneConclusions_of_factors_through_finite
    {G H : Type*} [Group G] [TopologicalSpace G] [Group H]
    {P : Type*} {ℓ : ℕ} [Fact ℓ.Prime] {d : ℕ} (hd : 1 ≤ d)
    (ζ : ℤ_[ℓ]) (hζ : ζ ^ d = 1)
    (φ : G →* H) (hφ : letI : TopologicalSpace H := ⊥; Continuous φ)
    (θ_ℓ : H →* ℚ_[ℓ]ˣ) (hθ : ∀ h : H, ∃ t : ℕ, (θ_ℓ h : ℚ_[ℓ]) = (ζ : ℚ_[ℓ]) ^ t)
    (Fr : P → G) (p : ℕ) (ι : ℚ_[ℓ] →+* ℂ) :
    HasDeligneConclusions Fr p ι (gl1OfUnit.comp (θ_ℓ.comp φ)) := by
  let K_cyc : IntermediateField ℚ ℚ_[ℓ] :=
    IntermediateField.adjoin ℚ ({(ζ : ℚ_[ℓ])} : Set ℚ_[ℓ])
  have hζ_int : IsIntegral ℚ (ζ : ℚ_[ℓ]) := by
    refine ⟨Polynomial.X ^ d - 1, Polynomial.monic_X_pow_sub_C 1 (by omega), ?_⟩
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_one, ← PadicInt.coe_pow,
      hζ, PadicInt.coe_one, sub_self]
  have hK_fin : FiniteDimensional ℚ K_cyc :=
    IntermediateField.adjoin.finiteDimensional hζ_int
  have : NumberField K_cyc := ⟨⟩
  have hmem : ∀ h : H, (θ_ℓ h : ℚ_[ℓ]) ∈ K_cyc := by
    intro h
    obtain ⟨t, ht⟩ := hθ h
    rw [ht]
    exact pow_mem (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)) t
  let θ_K : H →* K_cycˣ :=
    { toFun := fun h => Units.mk0 ⟨(θ_ℓ h : ℚ_[ℓ]), hmem h⟩ (by
        intro h0
        exact (θ_ℓ h).ne_zero (congrArg Subtype.val h0))
      map_one' := by apply Units.ext; apply Subtype.ext; simp
      map_mul' := fun h₁ h₂ => by apply Units.ext; apply Subtype.ext; simp }
  have hθ_K_val : ∀ h : H, algebraMap K_cyc ℚ_[ℓ] (θ_K h : K_cyc) = (θ_ℓ h : ℚ_[ℓ]) :=
    fun _ => rfl
  let Q : P → K_cyc[X] := fun x => Polynomial.X - Polynomial.C (θ_K (φ (Fr x)) : K_cyc)
  have hQ_map : ∀ x : P, (Q x).map (algebraMap K_cyc ℚ_[ℓ]) =
      ((gl1OfUnit (θ_ℓ (φ (Fr x))) : GL (Fin 1) ℚ_[ℓ]) :
        Matrix (Fin 1) (Fin 1) ℚ_[ℓ]).charpoly := fun x => by
    rw [charpoly_gl1OfUnit]
    simp [Q, hθ_K_val]
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨K_cyc, hK_fin, fun x n => ?_⟩
    change ((gl1OfUnit (θ_ℓ (φ (Fr x))) : GL (Fin 1) ℚ_[ℓ]) :
      Matrix (Fin 1) (Fin 1) ℚ_[ℓ]).charpoly.coeff n ∈ K_cyc
    rw [← hQ_map x, Polynomial.coeff_map]
    exact ((Q x).coeff n).2
  · intro x z hz
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, charpoly_gl1OfUnit, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C, Polynomial.IsRoot, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hz
    obtain ⟨t, ht⟩ := hθ (φ (Fr x))
    have hzd : z ^ d = 1 := by
      rw [hz, ht, map_pow, ← pow_mul, mul_comm, pow_mul, ← map_pow, ← PadicInt.coe_pow, hζ,
        PadicInt.coe_one, map_one, one_pow]
    have hnorm_pow : ‖z‖ ^ d = 1 := by rw [← norm_pow, hzd, norm_one]
    have hnn : 0 ≤ ‖z‖ := norm_nonneg z
    have hpos : 0 < d := by omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : ‖z‖ ^ d < 1 ^ d := pow_lt_pow_left₀ hlt hnn hpos.ne'
      rw [one_pow] at this
      linarith
    · have : 1 ^ d < ‖z‖ ^ d := pow_lt_pow_left₀ hgt zero_le_one hpos.ne'
      rw [one_pow] at this
      linarith
  · refine ⟨K_cyc, inferInstance, Q, hQ_map, fun v _ => ?_⟩
    let ρv : G →* GL (Fin 1) (v.adicCompletion K_cyc) :=
      gl1OfUnit.comp ((Units.map (algebraMap K_cyc (v.adicCompletion K_cyc)).toMonoidHom).comp
        (θ_K.comp φ))
    refine ⟨ρv, ?_, fun x => ?_⟩
    · let : TopologicalSpace H := ⊥
      have : DiscreteTopology H := ⟨rfl⟩
      exact (continuous_of_discreteTopology (f := fun h : H =>
        gl1OfUnit (Units.map (algebraMap K_cyc (v.adicCompletion K_cyc)).toMonoidHom
          (θ_K h)))).comp hφ
    · change ((gl1OfUnit _ : GL (Fin 1) (v.adicCompletion K_cyc)) :
        Matrix (Fin 1) (Fin 1) (v.adicCompletion K_cyc)).charpoly = _
      rw [charpoly_gl1OfUnit]
      simp [Q]

end RankOneDeligne

end KummerCover

/-! ## §5. Cohomological Weil II bound over a splitting field -/

section CohomologicalBound

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Frobenius Stacks.EtaleCohomology

attribute [local instance] HasDerivedCategory.standard Stacks.EtaleCohomology.moduleCat_hasLimitsOfSize

/-- Small-étale sheafification for `ZMod m`-modules on a `BigEtaleSite.{0}` scheme. -/
private instance smallEtale_hasSheafify_zmod (B : BigEtaleSite.{0}) (T : B.Scheme) (m : ℕ) :
    HasSheafify (SmallEtale.topology B T.1 T.property) (ModuleCat.{1} (ZMod m)) :=
  letI : EssentiallySmall.{1} (SmallEtale B T.1 T.property) := inferInstance
  let J' := (equivSmallModel.{1} (SmallEtale B T.1 T.property)).inverse.inducedTopology
    (SmallEtale.topology B T.1 T.property)
  letI := Stacks.EtaleCohomology.moduleCat_hasSheafify.{0, 1} (ZMod m) J'
  (equivSmallModel.{1} (SmallEtale B T.1 T.property)).hasSheafify
    (SmallEtale.topology B T.1 T.property) J' (ModuleCat.{1} (ZMod m))

/-- Small-étale slice sheafification for `ZMod m`-modules. -/
private instance smallEtale_over_hasSheafify_zmod (B : BigEtaleSite.{0}) (T : B.Scheme)
    (V : SmallEtale B T.1 T.property) (m : ℕ) :
    HasSheafify ((SmallEtale.topology B T.1 T.property).over V) (ModuleCat.{1} (ZMod m)) :=
  letI : EssentiallySmall.{0} (Over V) := essentiallySmall_over V
  letI : EssentiallySmall.{1} (Over V) := inferInstance
  let J' := (equivSmallModel.{1} (Over V)).inverse.inducedTopology
    ((SmallEtale.topology B T.1 T.property).over V)
  letI := Stacks.EtaleCohomology.moduleCat_hasSheafify.{0, 1} (ZMod m) J'
  (equivSmallModel.{1} (Over V)).hasSheafify
    ((SmallEtale.topology B T.1 T.property).over V) J' (ModuleCat.{1} (ZMod m))

/-- Direct image along small-étale base change is right adjoint for `ZMod m`-modules. -/
private instance smallEtale_pushforward_isRightAdjoint_zmod (B : BigEtaleSite.{0})
    (S T : B.Scheme) (g : T ⟶ S) (m : ℕ) :
    ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous
      (ModuleCat.{1} (ZMod m))
      (SmallEtale.topology B S.1 S.property)
      (SmallEtale.topology B T.1 T.property)).IsRightAdjoint :=
  (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous
    (AlgebraicGeometry.smallEtaleBaseChange B g) (ModuleCat.{1} (ZMod m))
    (SmallEtale.topology B S.1 S.property)
    (SmallEtale.topology B T.1 T.property)).isRightAdjoint

/-- Bound on `‖ι (Tr (f ^ N))‖` in terms of `finrank V` and a uniform bound `R` on complex
eigenvalues of `f`. -/
private lemma norm_map_trace_pow_le {K : Type*} [Field K] (ι : K →+* ℂ) {V : Type*}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (f : Module.End K V) {R : ℝ}
    (hB : ∀ z : ℂ, (f.charpoly.map ι).IsRoot z → ‖z‖ ≤ R) (N : ℕ) :
    ‖ι (LinearMap.trace K V (f ^ N))‖ ≤ (Module.finrank K V : ℝ) * R ^ N := by
  rw [Stacks.EtaleCohomology.map_trace_pow_eq_sum_roots_map_pow ι f N]
  have hsplit : (f.charpoly.map ι).Splits := IsAlgClosed.splits _
  have hcard : Multiset.card (f.charpoly.map ι).roots = Module.finrank K V := by
    rw [Polynomial.splits_iff_card_roots.1 hsplit, (LinearMap.charpoly_monic f).natDegree_map ι]
    let b := Module.finBasis K V
    rw [← LinearMap.charpoly_toMatrix f b, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  calc ‖((f.charpoly.map ι).roots.map (· ^ N)).sum‖
      ≤ (((f.charpoly.map ι).roots.map (· ^ N)).map (‖·‖)).sum := norm_multiset_sum_le _
    _ ≤ Multiset.card (((f.charpoly.map ι).roots.map (· ^ N)).map (‖·‖)) • (R ^ N) := by
        apply Multiset.sum_le_card_nsmul
        intro r hr
        obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hr
        obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hy
        rw [norm_pow]
        have hz_root : (f.charpoly.map ι).IsRoot z := (Polynomial.mem_roots'.1 hz).2
        exact pow_le_pow_left₀ (norm_nonneg z) (hB z hz_root) N
    _ = (Module.finrank K V : ℝ) * R ^ N := by
        rw [Multiset.card_map, Multiset.card_map, hcard, nsmul_eq_mul]

/-- If a rank-one representation `ρ : Γ →* GL₁(K)` is nontrivial on a subgroup `H ≤ Γ`, then the
`H`-coinvariants of `matrixRepresentation ρ` vanish. -/
private lemma subsingleton_coinvariants_of_exists_ne_one {Γ K : Type*} [Group Γ] [Field K]
    (H : Subgroup Γ) (ρ : Γ →* GL (Fin 1) K)
    (hne : ∃ g ∈ H, ((ρ g : GL (Fin 1) K) : Matrix (Fin 1) (Fin 1) K) 0 0 ≠ 1) :
    Subsingleton (Representation.Coinvariants
      ((Stacks.EtaleCohomology.matrixRepresentation ρ).comp H.subtype)) := by
  obtain ⟨g, hg, hcne⟩ := hne
  set c : K := ((ρ g : GL (Fin 1) K) : Matrix (Fin 1) (Fin 1) K) 0 0
  refine subsingleton_of_forall_eq 0 fun w => ?_
  obtain ⟨v, rfl⟩ := Representation.Coinvariants.mk_surjective _ w
  have hmul : Stacks.EtaleCohomology.matrixRepresentation ρ g v = c • v := by
    ext i
    fin_cases i
    simp [Stacks.EtaleCohomology.matrixRepresentation_apply, Matrix.mulVec, dotProduct, c]
  have hmk : Representation.Coinvariants.mk
      ((Stacks.EtaleCohomology.matrixRepresentation ρ).comp H.subtype) (c • v) =
      Representation.Coinvariants.mk _ v := by
    rw [← hmul]
    exact Representation.Coinvariants.mk_self_apply
      ((Stacks.EtaleCohomology.matrixRepresentation ρ).comp H.subtype) ⟨g, hg⟩ v
  have hsub : (c - 1) • Representation.Coinvariants.mk
      ((Stacks.EtaleCohomology.matrixRepresentation ρ).comp H.subtype) v = 0 := by
    rw [sub_smul, one_smul, ← map_smul, hmk, sub_self]
  exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hcne)

/-- **Cohomological Weil II bound over a splitting field**: if `CE ∈ E[X]` is monic, separable,
splits over the finite field `E`, has `deg CE ≥ 1`, and `χ : MulChar (E[X]/(CE)) ℂ` is
nonprincipal, then there exists a constant `B ≥ 0` independent of `N` such that for all `N ≥ 1`,
`‖∑_{g ∈ ℳ_N(E)} Λ(g) χ(g)‖ ≤ B * (|E|^(1/2)) ^ N`. -/
private lemma exists_bound_sum_vonMangoldt_split_mulChar
    {E : Type} [Field E] [Fintype E] {CE : E[X]} (hCE : CE.Monic) (hCE_sep : CE.Separable)
    (hCE_split : CE.Splits) (hCE1 : 1 ≤ CE.natDegree)
    (χ : MulChar (E[X] ⧸ Ideal.span {CE}) ℂ) (hχ : χ ≠ 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ N : ℕ, 1 ≤ N →
      ‖∑ g ∈ monicFinset E N,
          (vonMangoldt g : ℂ) * χ (Ideal.Quotient.mk (Ideal.span {CE}) g)‖ ≤
        B * ((Fintype.card E : ℝ) ^ ((1 : ℝ) / 2)) ^ N := by
  -- Step 1: Decompose `χ` into Kummer data `(ℓ, ζ, ι, θ_ℓ, m, α, e)`.
  obtain ⟨ℓ, hℓ_inst, hℓ_ne, ζ, hζ, ι, θ_ℓ, m, α, e, _hα_inj, hCE_prod, hθ_ℓ_pow, hχ_eq⟩ :=
    exists_kummer_data_of_split hCE hCE_sep hCE_split χ
  let A := Localization.Away CE
  -- Step 2: Construct the unit `u_G ∈ Aˣ` corresponding to `∏ j, (C (α j) - X) ^ e j`.
  let G_poly : E[X] := ∏ j : Fin m, (Polynomial.C (α j) - Polynomial.X) ^ e j
  have hG_unit : IsUnit (algebraMap E[X] A G_poly) := by
    rw [map_prod]
    refine Finset.prod_induction _ IsUnit (fun _ _ ha hb => ha.mul hb) isUnit_one fun j _ => ?_
    rw [map_pow]
    refine IsUnit.pow (e j) ?_
    have hdvd_CE : Polynomial.C (α j) - Polynomial.X ∣ CE := by
      rw [hCE_prod]
      have hfactor : Polynomial.X - Polynomial.C (α j) ∣
          ∏ i : Fin m, (Polynomial.X - Polynomial.C (α i)) :=
        Finset.dvd_prod_of_mem (fun i => Polynomial.X - Polynomial.C (α i)) (Finset.mem_univ j)
      have hneg : Polynomial.C (α j) - Polynomial.X ∣ Polynomial.X - Polynomial.C (α j) :=
        ⟨-1, by ring⟩
      exact hneg.trans hfactor
    exact isUnit_of_dvd_unit (map_dvd (algebraMap E[X] A) hdvd_CE)
      (IsLocalization.Away.algebraMap_isUnit CE)
  let u_G : Aˣ := hG_unit.unit
  have hu_G_val : (u_G : A) = algebraMap E[X] A G_poly := rfl
  -- Step 3: Set up the smooth geometrically connected affine curve `U = Spec A` over `E`.
  have hA_dom : IsDomain A := isDomain_away_monic hCE
  have : IrreducibleSpace (Spec (.of A)) := inferInstanceAs (IrreducibleSpace (PrimeSpectrum A))
  have : ConnectedSpace (Spec (.of A)) := inferInstance
  have : IsNoetherian (Spec (.of A)) := inferInstance
  let B : BigEtaleSite.{0} := BigEtaleSite.containing (Spec (.of A))
  let U : B.Scheme := B.obj (Spec (.of A)) (BigEtaleSite.contains_containing _)
  let f : U.1 ⟶ Spec (.of E) := ChowlaDraft.specStruct E A
  have : SmoothOfRelativeDimension 1 f :=
    Stacks.GenericFiniteEtale.smoothOfRelativeDimension_specMap_away E CE
  have : IsAffine U.1 := inferInstance
  let j : CompactificationOf (Over.mk f) := ChowlaDraft.specCompactification E A
  let kbar := AlgebraicClosure E
  have : ConnectedSpace ↥(Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap E kbar)))) :=
    Stacks.GenericFiniteEtale.connectedSpace_pullback_specMap_away E hCE.ne_zero kbar
  obtain ⟨r_E, hp_prime, hcard⟩ := FiniteField.card E (ringChar E)
  have : Fact (ringChar E).Prime := ⟨hp_prime⟩
  have : CharP E (ringChar E) := ringChar.charP E
  have hne_U : Nonempty U.1 := ConnectedSpace.toNonempty
  let x : GeometricPoint U.1 := Stacks.Frobenius.geometricPointAt U.1 hne_U.some
  -- Step 4: Define the rank-one continuous `ℓ`-adic representation `ρ` satisfying Deligne.
  let ρ : EtaleFundamentalGroup U.1 x →* GL (Fin 1) ℚ_[ℓ] :=
    gl1OfUnit.comp (θ_ℓ.comp (kummerChar E A u_G x))
  have hρ : Continuous ρ := by
    let : TopologicalSpace Eˣ := ⊥
    have : DiscreteTopology Eˣ := ⟨rfl⟩
    exact (continuous_of_discreteTopology (f := fun u : Eˣ => gl1OfUnit (θ_ℓ u))).comp
      (continuous_kummerChar E A u_G x)
  have hD : ∀ ι' : ℚ_[ℓ] →+* ℂ,
      HasDeligneConclusions (geometricFrobeniusFamily f x) (ringChar E) ι' ρ := fun ι' =>
    hasDeligneConclusions_of_factors_through_finite
      (by have := Fintype.one_lt_card (α := E); omega)
      ζ hζ.pow_eq_one (kummerChar E A u_G x)
      (by
        let : TopologicalSpace Eˣ := ⊥
        have : DiscreteTopology Eˣ := ⟨rfl⟩
        exact continuous_kummerChar E A u_G x)
      θ_ℓ hθ_ℓ_pow (geometricFrobeniusFamily f x) (ringChar E) ι'
  -- Step 5: Match `ι (ρ(F_y)_{0,0})` with `χ(mk Q)` at every closed point `y = closedPointOfPrime Q`.
  have hFrob_match : ∀ {Q : E[X]} (hQ_monic : Q.Monic) (hQ_irr : Irreducible Q)
      (hndvd : ¬ Q ∣ CE),
      ι (((ρ (geometricFrobeniusFamily f x (closedPointOfPrime hQ_irr hndvd))).val) 0 0) =
        χ (Ideal.Quotient.mk (Ideal.span {CE}) Q) := by
    intro Q hQ_monic hQ_irr hndvd
    let : Fact (Irreducible Q) := ⟨hQ_irr⟩
    let y := closedPointOfPrime hQ_irr hndvd
    have hnorm : (kummerChar E A u_G x (geometricFrobeniusFamily f x y) : E) =
        ∏ i : Fin m, (Q.eval (α i)) ^ e i := by
      rw [kummerChar_geometricFrobeniusFamily E A u_G x y]
      let := Stacks.ArtinSchreier.residueAlgebra E A y.1
      let eQ := residueEquivOfPrime hQ_irr hndvd
      rw [← Algebra.norm_eq_of_algEquiv eQ, hu_G_val, residueEquivOfPrime_residueRingHom,
        evalAtPrime_algebraMap]
      change Algebra.norm E (AdjoinRoot.mk Q (∏ i : Fin m, (Polynomial.C (α i) - Polynomial.X) ^ e i)) = _
      rw [map_prod, map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_pow, map_pow, map_sub]
      change (Algebra.norm E (algebraMap E (AdjoinRoot Q) (α i) - AdjoinRoot.root Q)) ^ e i = _
      rw [algebra_norm_sub_root_adjoinRoot hQ_monic hQ_irr (α i)]
    have hcop : IsCoprime Q CE := hQ_irr.prime.coprime_iff_not_dvd.mpr hndvd
    obtain ⟨u, hu_val, hu_χ⟩ := hχ_eq Q hcop
    have hu_eq : kummerChar E A u_G x (geometricFrobeniusFamily f x y) = u :=
      Units.ext (hnorm.trans hu_val.symm)
    rw [hu_χ]
    change ι ((gl1OfUnit (θ_ℓ (kummerChar E A u_G x (geometricFrobeniusFamily f x y)))).val 0 0) = _
    rw [gl1OfUnit_val_zero, hu_eq]
  -- Step 6: Prove `H⁰_c = 0` and `H²_c = 0`.
  let F_sh := LAdicSheaf.representationSheaf B U x ρ hρ
  have hH0 : Subsingleton (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B U ℓ f j kbar
      F_sh 0) :=
    LAdicSheaf.subsingleton_rationalGeometricCompactlySupportedCohomology_zero_representationSheaf
      B U ℓ f j kbar x ρ hρ
  have hH2 : Subsingleton (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B U ℓ f j kbar
      F_sh 2) := by
    obtain ⟨φ, hφ⟩ := AlgebraicGeometry.exists_etaleFundamentalGroupMap_eq_finiteFieldFrobenius_inv
      (ringChar E) r_E hcard f x kbar
    obtain ⟨e₂, _⟩ := Stacks.EtaleCohomology.curveCoinvariantsInput B U ℓ E f j kbar
      (ringChar E) r_E hcard hℓ_ne x ρ hρ φ hφ
    have hker_nontriv : ∃ g ∈ (etaleFundamentalGroupMap f x).toMonoidHom.ker,
        ((ρ g : GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0 ≠ 1 := by
      by_contra hall
      push Not at hall
      let lam : ℂ := ι (((ρ φ).val) 0 0)
      -- Every monic irreducible `Q ∤ CE` satisfies `χ (mk Q) = lam ^ Q.natDegree`.
      have hχ_prime : ∀ {Q : E[X]}, Q ∈ primes E → ¬ Q ∣ CE →
          χ (Ideal.Quotient.mk (Ideal.span {CE}) Q) = lam ^ Q.natDegree := by
        intro Q hQ hndvd
        let y : closedPoints U.1 := closedPointOfPrime hQ.2 hndvd
        have : Finite (U.1.residueField y.1) := finite_residueField f y.1 y.2
        have hmem := AlgebraicGeometry.inv_pow_mul_geometricFrobeniusFamily_mem_ker
          (ringChar E) r_E hcard f x y φ hφ
        have h1 := hall _ hmem
        have hρ_entry : ∀ a : EtaleFundamentalGroup U.1 x,
            ((ρ a).val) 0 0 = (θ_ℓ (kummerChar E A u_G x a) : ℚ_[ℓ]) := fun a =>
          gl1OfUnit_val_zero _
        rw [hρ_entry, map_mul, map_inv, map_pow, map_mul, map_inv, map_pow,
          Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
          inv_mul_eq_one₀ (pow_ne_zero _ (θ_ℓ _).ne_zero)] at h1
        have h1' : (θ_ℓ (kummerChar E A u_G x (geometricFrobeniusFamily f x y)) : ℚ_[ℓ]) =
            (θ_ℓ (kummerChar E A u_G x φ) : ℚ_[ℓ]) ^ residueDegree f y.1 := h1.symm
        rw [← hFrob_match hQ.1 hQ.2 hndvd]
        change ι (((ρ (geometricFrobeniusFamily f x y)).val) 0 0) = lam ^ Q.natDegree
        rw [hρ_entry, h1', map_pow, residueDegree_closedPointOfPrime hQ.1 hQ.2 hndvd]
        simp [lam, hρ_entry]
      -- By induction on degree, every monic `g` coprime to `CE` satisfies `χ (mk g) = lam ^ g.natDegree`.
      have hχ_monic : ∀ d : ℕ, ∀ g : E[X], g.Monic → g.natDegree = d → IsCoprime g CE →
          χ (Ideal.Quotient.mk (Ideal.span {CE}) g) = lam ^ d := by
        intro d
        induction d using Nat.strongRecOn with
        | ind d ih =>
          intro g hg hdeg hcop
          by_cases hd0 : d = 0
          · subst hd0
            have hg1 : g = 1 := Polynomial.eq_one_of_monic_natDegree_zero hg hdeg
            rw [hg1, map_one, map_one, pow_zero]
          · have hnu : ¬ IsUnit g := fun hu => hd0 (hdeg ▸ Polynomial.natDegree_eq_zero_of_isUnit hu)
            obtain ⟨Q₀, hQ₀_irr, hQ₀_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hg.ne_zero
            let Q := normalize Q₀
            have hQ_monic : Q.Monic := Polynomial.monic_normalize hQ₀_irr.ne_zero
            have hQ_irr : Irreducible Q := (normalize_associated Q₀).symm.irreducible hQ₀_irr
            have hQ_dvd : Q ∣ g := (normalize_associated Q₀).dvd.trans hQ₀_dvd
            obtain ⟨g₁, rfl⟩ := hQ_dvd
            have hg₁_monic : g₁.Monic := hQ_monic.of_mul_monic_left hg
            have hQ_deg_pos : 0 < Q.natDegree := by
              by_contra h0
              have h0' : Q.natDegree = 0 := by omega
              have hQ1 : Q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hQ_monic h0'
              exact hQ_irr.not_isUnit (hQ1 ▸ isUnit_one)
            have hdeg_add : Q.natDegree + g₁.natDegree = d := by
              rw [← Polynomial.natDegree_mul hQ_monic.ne_zero hg₁_monic.ne_zero, hdeg]
            have hQ_cop : IsCoprime Q CE := hcop.of_mul_left_left
            have hg₁_cop : IsCoprime g₁ CE := hcop.of_mul_left_right
            have hQ_ndvd : ¬ Q ∣ CE := fun hd =>
              hQ_irr.not_isUnit (hQ_cop.isUnit_of_dvd' dvd_rfl hd)
            rw [map_mul, map_mul, hχ_prime ⟨hQ_monic, hQ_irr⟩ hQ_ndvd,
              ih g₁.natDegree (by omega) g₁ hg₁_monic rfl hg₁_cop, ← pow_add, hdeg_add]
      -- Contradict `χ ≠ 1` by comparing `CE * X^M + h` and `CE * X^M + 1` of the same degree.
      have hex_ne : ∃ u : (E[X] ⧸ Ideal.span {CE})ˣ, χ u ≠ 1 := by
        by_contra h1
        push Not at h1
        apply hχ
        ext u
        simpa using h1 u
      obtain ⟨u, hu⟩ := hex_ne
      obtain ⟨h, hh⟩ := Ideal.Quotient.mk_surjective (u : E[X] ⧸ Ideal.span {CE})
      let M := max h.natDegree CE.natDegree + 1
      let g₁ : E[X] := CE * Polynomial.X ^ M + h
      let g₂ : E[X] := CE * Polynomial.X ^ M + 1
      have hXM_monic : (CE * Polynomial.X ^ M).Monic := hCE.mul (Polynomial.monic_X_pow M)
      have hXM_deg : (CE * Polynomial.X ^ M).natDegree = CE.natDegree + M := by
        rw [Polynomial.natDegree_mul hCE.ne_zero (Polynomial.monic_X_pow M).ne_zero,
          Polynomial.natDegree_X_pow]
      have hlt₁ : h.degree < (CE * Polynomial.X ^ M).degree := by
        by_cases hh0 : h = 0
        · rw [hh0, Polynomial.degree_zero, Polynomial.degree_eq_natDegree hXM_monic.ne_zero]
          exact WithBot.bot_lt_coe _
        · rw [Polynomial.degree_eq_natDegree hh0, Polynomial.degree_eq_natDegree hXM_monic.ne_zero,
            hXM_deg]
          exact_mod_cast (by omega : h.natDegree < CE.natDegree + M)
      have hlt₂ : (1 : E[X]).degree < (CE * Polynomial.X ^ M).degree := by
        rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree hXM_monic.ne_zero, hXM_deg]
        exact_mod_cast (by omega : 0 < CE.natDegree + M)
      have hg₁_monic : g₁.Monic := hXM_monic.add_of_left hlt₁
      have hg₂_monic : g₂.Monic := hXM_monic.add_of_left hlt₂
      have hg₁_deg : g₁.natDegree = CE.natDegree + M :=
        (Polynomial.natDegree_add_eq_left_of_degree_lt hlt₁).trans hXM_deg
      have hg₂_deg : g₂.natDegree = CE.natDegree + M :=
        (Polynomial.natDegree_add_eq_left_of_degree_lt hlt₂).trans hXM_deg
      have hg₁_mk : Ideal.Quotient.mk (Ideal.span {CE}) g₁ = u := by
        rw [← hh]
        simp only [g₁, map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.subset_span (Set.mem_singleton CE)), zero_mul, zero_add]
      have hg₂_mk : Ideal.Quotient.mk (Ideal.span {CE}) g₂ = 1 := by
        simp only [g₂, map_add, map_mul, map_one, Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.subset_span (Set.mem_singleton CE)), zero_mul, zero_add]
      have hcop_of_unit : ∀ p : E[X], IsUnit (Ideal.Quotient.mk (Ideal.span {CE}) p) →
          IsCoprime p CE := by
        intro p hp
        obtain ⟨v, hv⟩ := hp
        obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (v⁻¹ : (E[X] ⧸ Ideal.span {CE})ˣ).val
        have h1 : Ideal.Quotient.mk (Ideal.span {CE}) (q * p - 1) = 0 := by
          rw [map_sub, map_mul, map_one, hq, ← hv]
          exact sub_eq_zero.mpr v.inv_val
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h1
        obtain ⟨b, hb⟩ := h1
        exact ⟨q, -b, by linear_combination hb⟩
      have h1_eq := hχ_monic (CE.natDegree + M) g₁ hg₁_monic hg₁_deg
        (hcop_of_unit g₁ (hg₁_mk ▸ u.isUnit))
      have h2_eq := hχ_monic (CE.natDegree + M) g₂ hg₂_monic hg₂_deg
        (hcop_of_unit g₂ (hg₂_mk ▸ isUnit_one))
      rw [hg₁_mk] at h1_eq
      rw [hg₂_mk, map_one] at h2_eq
      exact hu (h1_eq.trans h2_eq.symm)
    have hcoinv_sub : Subsingleton (Representation.Coinvariants
        ((Stacks.EtaleCohomology.matrixRepresentation ρ).comp
          (etaleFundamentalGroupMap f x).toMonoidHom.ker.subtype)) :=
      subsingleton_coinvariants_of_exists_ne_one _ ρ hker_nontriv
    exact e₂.toEquiv.subsingleton
  -- Step 7: Apply trace formula + Weil II on `H¹_c` for every `N ≥ 1`.
  let V₁ := LAdicSheaf.rationalGeometricCompactlySupportedCohomology B U ℓ f j kbar F_sh 1
  let Frob₁ : Module.End ℚ_[ℓ] V₁ :=
    (LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B U ℓ f j kbar
      (ringChar E) r_E hcard F_sh 1).hom
  have hFD₁ : FiniteDimensional ℚ_[ℓ] V₁ :=
    (LAdicSheaf.traceFormula B U ℓ f j kbar (ringChar E) r_E hcard hℓ_ne F_sh).1 1
  have hW := (LAdicSheaf.weightBound B ℓ kbar (ringChar E) r_E hcard hℓ_ne U f j x ρ hρ hD).1 1 ι
  have hroots : ∀ z : ℂ, (Frob₁.charpoly.map ι).IsRoot z →
      ‖z‖ ≤ (Fintype.card E : ℝ) ^ ((1 : ℝ) / 2) := by
    intro z hz
    obtain ⟨w, hw, hwz⟩ := hW z hz
    rw [hwz.norm_eq, ← hcard]
    have hq1 : (1 : ℝ) ≤ (Fintype.card E : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := E)
    exact Real.rpow_le_rpow_of_exponent_le hq1
      (by linarith [show (w : ℝ) ≤ 1 by exact_mod_cast hw])
  refine ⟨(Module.finrank ℚ_[ℓ] V₁ : ℝ), Nat.cast_nonneg _, fun N hN => ?_⟩
  have hTF := Stacks.EtaleCohomology.curveTraceFormulaInput B U ℓ E f j kbar (ringChar E) r_E
    hcard hℓ_ne x ρ hρ N (by omega)
  -- Simplify RHS of trace formula using `H⁰_c = 0` and `H²_c = 0`.
  have hRHS : ∑ i ∈ Finset.range 3, (-1 : ℚ_[ℓ]) ^ i * LinearMap.trace ℚ_[ℓ] _
      ((LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B U ℓ f j kbar
        (ringChar E) r_E hcard F_sh (i : ℤ)).hom ^ N) =
      -LinearMap.trace ℚ_[ℓ] V₁ (Frob₁ ^ N) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have htr0 : LinearMap.trace ℚ_[ℓ] _
        ((LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B U ℓ f j kbar
          (ringChar E) r_E hcard F_sh (0 : ℤ)).hom ^ N) = 0 := by
      have := hH0
      rw [Subsingleton.elim ((LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B U ℓ f j
        kbar (ringChar E) r_E hcard F_sh (0 : ℤ)).hom ^ N) 0, map_zero]
    have htr2 : LinearMap.trace ℚ_[ℓ] _
        ((LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B U ℓ f j kbar
          (ringChar E) r_E hcard F_sh (2 : ℤ)).hom ^ N) = 0 := by
      have := hH2
      rw [Subsingleton.elim ((LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B U ℓ f j
        kbar (ringChar E) r_E hcard F_sh (2 : ℤ)).hom ^ N) 0, map_zero]
    change _ * LinearMap.trace ℚ_[ℓ] _
        ((LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B U ℓ f j kbar
          (ringChar E) r_E hcard F_sh (0 : ℤ)).hom ^ N) +
      (-1 : ℚ_[ℓ]) ^ 1 * LinearMap.trace ℚ_[ℓ] V₁ (Frob₁ ^ N) +
      _ * LinearMap.trace ℚ_[ℓ] _
        ((LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B U ℓ f j kbar
          (ringChar E) r_E hcard F_sh (2 : ℤ)).hom ^ N) = _
    rw [htr0, htr2]
    ring
  -- Match LHS of trace formula (mapped along `ι`) with `∑_{g ∈ ℳ_N(E)} Λ(g) χ(g)`.
  have hLHS : ι (∑ᶠ (y : closedPoints U.1) (_ : residueDegree f y.1 ∣ N),
      (residueDegree f y.1 : ℚ_[ℓ]) *
        (((ρ (geometricFrobeniusFamily f x y)).val) ^ (N / residueDegree f y.1)).trace) =
      ∑ g ∈ monicFinset E N,
        (vonMangoldt g : ℂ) * χ (Ideal.Quotient.mk (Ideal.span {CE}) g) := by
    let ebij : {Q : E[X] // Q ∈ primes E ∧ ¬ Q ∣ CE} ≃ closedPoints U.1 :=
      Equiv.ofBijective (fun Q => closedPointOfPrime Q.2.1.2 Q.2.2)
        (closedPointOfPrime_bijective hCE hCE1)
    let P_N : Finset E[X] :=
      (Finset.Icc 1 N).biUnion fun d =>
        (monicFinset E d).filter fun Q => Irreducible Q ∧ ¬ Q ∣ CE ∧ d ∣ N
    let S_N : Finset (closedPoints U.1) :=
      P_N.attach.image fun Q : {p : E[X] // p ∈ P_N} =>
        have hQ : Q.1 ∈ primes E ∧ ¬ Q.1 ∣ CE := by
          obtain ⟨d, _, hmem⟩ := Finset.mem_biUnion.mp Q.2
          rw [Finset.mem_filter, mem_monicFinset] at hmem
          exact ⟨⟨hmem.1.1, hmem.2.1⟩, hmem.2.2.1⟩
        closedPointOfPrime hQ.1.2 hQ.2
    have hsupp : Function.support (fun y : closedPoints U.1 =>
        ∑ᶠ (_ : residueDegree f y.1 ∣ N), (residueDegree f y.1 : ℚ_[ℓ]) *
          (((ρ (geometricFrobeniusFamily f x y)).val) ^ (N / residueDegree f y.1)).trace) ⊆
        (S_N : Set (closedPoints U.1)) := by
      intro y hy
      rw [Function.mem_support] at hy
      have hdvdN : residueDegree f y.1 ∣ N := by
        by_contra hnd
        exact hy (by simp [hnd])
      obtain ⟨⟨Q, hQp, hQnd⟩, rfl⟩ := ebij.surjective y
      change residueDegree f (closedPointOfPrime hQp.2 hQnd).1 ∣ N at hdvdN
      have hdeg_eq : residueDegree f (closedPointOfPrime hQp.2 hQnd).1 = Q.natDegree :=
        residueDegree_closedPointOfPrime hQp.1 hQp.2 hQnd
      rw [hdeg_eq] at hdvdN
      have hQdeg_pos : 1 ≤ Q.natDegree := by
        by_contra h0
        have h0' : Q.natDegree = 0 := by omega
        exact hQp.2.not_isUnit (Polynomial.eq_one_of_monic_natDegree_zero hQp.1 h0' ▸ isUnit_one)
      have hQdeg_le : Q.natDegree ≤ N := Nat.le_of_dvd (by omega) hdvdN
      have hQmem : Q ∈ P_N := by
        refine Finset.mem_biUnion.mpr ⟨Q.natDegree, Finset.mem_Icc.mpr ⟨hQdeg_pos, hQdeg_le⟩, ?_⟩
        rw [Finset.mem_filter, mem_monicFinset]
        exact ⟨⟨hQp.1, rfl⟩, hQp.2, hQnd, hdvdN⟩
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨Q, hQmem⟩, Finset.mem_attach _ _, rfl⟩)
    rw [finsum_eq_sum_of_support_subset _ hsupp, map_sum]
    -- Rewrite the sum over `S_N` as a sum over `P_N`.
    have hS_sum : ∑ y ∈ S_N, ι (∑ᶠ (_ : residueDegree f y.1 ∣ N),
        (residueDegree f y.1 : ℚ_[ℓ]) *
          (((ρ (geometricFrobeniusFamily f x y)).val) ^ (N / residueDegree f y.1)).trace) =
        ∑ Q ∈ P_N, (Q.natDegree : ℂ) *
          (χ (Ideal.Quotient.mk (Ideal.span {CE}) Q)) ^ (N / Q.natDegree) := by
      rw [Finset.sum_image]
      · rw [← Finset.sum_attach (s := P_N)]
        refine Finset.sum_congr rfl fun Q _ => ?_
        obtain ⟨d, _, hmem⟩ := Finset.mem_biUnion.mp Q.2
        rw [Finset.mem_filter, mem_monicFinset] at hmem
        have hQ_monic : Q.1.Monic := hmem.1.1
        have hQ_deg : Q.1.natDegree = d := hmem.1.2
        have hQ_irr : Irreducible Q.1 := hmem.2.1
        have hQ_ndvd : ¬ Q.1 ∣ CE := hmem.2.2.1
        have hQ_dvdN : Q.1.natDegree ∣ N := hQ_deg ▸ hmem.2.2.2
        have hres : residueDegree f (closedPointOfPrime hQ_irr hQ_ndvd).1 = Q.1.natDegree :=
          residueDegree_closedPointOfPrime hQ_monic hQ_irr hQ_ndvd
        have hfin_eq : (∑ᶠ (_ : residueDegree f (closedPointOfPrime hQ_irr hQ_ndvd).1 ∣ N),
            (residueDegree f (closedPointOfPrime hQ_irr hQ_ndvd).1 : ℚ_[ℓ]) *
              (((ρ (geometricFrobeniusFamily f x (closedPointOfPrime hQ_irr hQ_ndvd))).val) ^
                (N / residueDegree f (closedPointOfPrime hQ_irr hQ_ndvd).1)).trace) =
            (Q.1.natDegree : ℚ_[ℓ]) *
              (((ρ (geometricFrobeniusFamily f x (closedPointOfPrime hQ_irr hQ_ndvd))).val) ^
                (N / Q.1.natDegree)).trace := by
          rw [hres]
          simp [hQ_dvdN]
        rw [hfin_eq, map_mul, map_natCast]
        congr 1
        have htr_pow : (((ρ (geometricFrobeniusFamily f x (closedPointOfPrime hQ_irr hQ_ndvd))).val) ^
            (N / Q.1.natDegree)).trace =
            (((ρ (geometricFrobeniusFamily f x (closedPointOfPrime hQ_irr hQ_ndvd))).val) 0 0) ^
              (N / Q.1.natDegree) := by
          rw [Matrix.trace_fin_one]
          change (((gl1OfUnit _ : GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) ^ _) 0 0 =
            (((gl1OfUnit _ : GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0) ^ _
          rw [← Units.val_pow_eq_pow_val, ← map_pow, gl1OfUnit_val_zero, gl1OfUnit_val_zero,
            Units.val_pow_eq_pow_val]
        rw [htr_pow, map_pow, hFrob_match hQ_monic hQ_irr hQ_ndvd]
      · intro Q₁ _ Q₂ _ hEq
        have hQ₁ : Q₁.1 ∈ primes E ∧ ¬ Q₁.1 ∣ CE := by
          obtain ⟨d, _, hmem⟩ := Finset.mem_biUnion.mp Q₁.2
          rw [Finset.mem_filter, mem_monicFinset] at hmem
          exact ⟨⟨hmem.1.1, hmem.2.1⟩, hmem.2.2.1⟩
        have hQ₂ : Q₂.1 ∈ primes E ∧ ¬ Q₂.1 ∣ CE := by
          obtain ⟨d, _, hmem⟩ := Finset.mem_biUnion.mp Q₂.2
          rw [Finset.mem_filter, mem_monicFinset] at hmem
          exact ⟨⟨hmem.1.1, hmem.2.1⟩, hmem.2.2.1⟩
        have hsub : (⟨Q₁.1, hQ₁⟩ : {Q : E[X] // Q ∈ primes E ∧ ¬ Q ∣ CE}) = ⟨Q₂.1, hQ₂⟩ :=
          ebij.injective hEq
        exact Subtype.ext (congrArg (fun z : {Q : E[X] // Q ∈ primes E ∧ ¬ Q ∣ CE} => z.1) hsub)
    rw [hS_sum]
    -- Match `∑ Q ∈ P_N` with `∑ g ∈ monicFinset E N` via `Q ↦ Q ^ (N / Q.natDegree)`.
    symm
    let M_pp : Finset E[X] :=
      (monicFinset E N).filter fun g =>
        ∃ Q ∈ primes E, ¬ Q ∣ CE ∧ ∃ r : ℕ, 1 ≤ r ∧ g = Q ^ r
    have hfilt : ∑ g ∈ monicFinset E N,
        (vonMangoldt g : ℂ) * χ (Ideal.Quotient.mk (Ideal.span {CE}) g) =
        ∑ g ∈ M_pp, (vonMangoldt g : ℂ) * χ (Ideal.Quotient.mk (Ideal.span {CE}) g) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun g _ => ?_
      split_ifs with hpp
      · rfl
      · by_cases hvm : ∃ Q ∈ primes E, ∃ r : ℕ, 1 ≤ r ∧ g = Q ^ r
        · obtain ⟨Q, hQ, r, hr, rfl⟩ := hvm
          have hQ_dvd_CE : Q ∣ CE := by
            by_contra hnd; exact hpp ⟨Q, hQ, hnd, r, hr, rfl⟩
          have hnu : ¬ IsUnit (Ideal.Quotient.mk (Ideal.span {CE}) (Q ^ r)) := by
            intro hu
            obtain ⟨v, hv⟩ := hu
            obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (v⁻¹ : (E[X] ⧸ Ideal.span {CE})ˣ).val
            have h1 : Ideal.Quotient.mk (Ideal.span {CE}) (a * Q ^ r - 1) = 0 := by
              rw [map_sub, map_mul, map_one, ha, ← hv]
              exact sub_eq_zero.mpr v.inv_val
            rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h1
            obtain ⟨b, hb⟩ := h1
            have hQ1 : Q ∣ (1 : E[X]) := by
              have hQr : Q ∣ a * Q ^ r := dvd_mul_of_dvd_right (dvd_pow_self Q (by omega)) a
              have hCEb : Q ∣ CE * b := dvd_mul_of_dvd_left hQ_dvd_CE b
              have hsub : Q ∣ a * Q ^ r - CE * b := dvd_sub hQr hCEb
              rwa [show a * Q ^ r - CE * b = 1 by linear_combination hb] at hsub
            exact hQ.2.not_isUnit (isUnit_of_dvd_one hQ1)
          rw [χ.map_nonunit hnu, mul_zero]
        · rw [vonMangoldt_eq_zero hvm, Nat.cast_zero, zero_mul]
    rw [hfilt]
    symm
    refine Finset.sum_bij (fun Q _ => Q ^ (N / Q.natDegree)) ?_ ?_ ?_ ?_
    · intro Q hQ
      obtain ⟨d, hd, hmem⟩ := Finset.mem_biUnion.mp hQ
      rw [Finset.mem_Icc] at hd
      rw [Finset.mem_filter, mem_monicFinset] at hmem
      have hQ_deg : Q.natDegree = d := hmem.1.2
      have hQ_dvd : Q.natDegree ∣ N := hQ_deg ▸ hmem.2.2.2
      have hr_pos : 1 ≤ N / Q.natDegree := Nat.div_pos (by omega) (by omega)
      rw [Finset.mem_filter, mem_monicFinset]
      refine ⟨⟨hmem.1.1.pow _, ?_⟩, Q, ⟨hmem.1.1, hmem.2.1⟩, hmem.2.2.1, N / Q.natDegree,
        hr_pos, rfl⟩
      rw [Polynomial.natDegree_pow, Nat.div_mul_cancel hQ_dvd]
    · intro Q₁ hQ₁ Q₂ hQ₂ hEq
      obtain ⟨d₁, hd₁, hmem₁⟩ := Finset.mem_biUnion.mp hQ₁
      obtain ⟨d₂, hd₂, hmem₂⟩ := Finset.mem_biUnion.mp hQ₂
      rw [Finset.mem_Icc] at hd₁ hd₂
      rw [Finset.mem_filter, mem_monicFinset] at hmem₁ hmem₂
      have hr₁ : 1 ≤ N / Q₁.natDegree := Nat.div_pos (by omega) (by omega)
      have hdvd : Q₁ ∣ Q₂ ^ (N / Q₂.natDegree) := by
        rw [← hEq]; exact dvd_pow_self Q₁ (by omega)
      have hQ12 : Q₁ ∣ Q₂ := hmem₁.2.1.prime.dvd_of_dvd_pow hdvd
      exact Polynomial.eq_of_monic_of_associated hmem₁.1.1 hmem₂.1.1
        (hmem₁.2.1.associated_of_dvd hmem₂.2.1 hQ12)
    · intro g hg
      rw [Finset.mem_filter, mem_monicFinset] at hg
      obtain ⟨⟨_, hg_deg⟩, Q, hQ, hQ_ndvd, r, hr, rfl⟩ := hg
      have hdeg_eq : r * Q.natDegree = N := by rwa [Polynomial.natDegree_pow] at hg_deg
      have hQ_deg_pos : 1 ≤ Q.natDegree := by
        by_contra h0
        have h0' : Q.natDegree = 0 := by omega
        exact hQ.2.not_isUnit (Polynomial.eq_one_of_monic_natDegree_zero hQ.1 h0' ▸ isUnit_one)
      have hQ_dvdN : Q.natDegree ∣ N := ⟨r, by linarith⟩
      have hr_eq : N / Q.natDegree = r := by
        rw [← hdeg_eq, Nat.mul_div_cancel r hQ_deg_pos]
      refine ⟨Q, ?_, by rw [hr_eq]⟩
      refine Finset.mem_biUnion.mpr ⟨Q.natDegree,
        Finset.mem_Icc.mpr ⟨hQ_deg_pos, Nat.le_of_dvd (by omega) hQ_dvdN⟩, ?_⟩
      rw [Finset.mem_filter, mem_monicFinset]
      exact ⟨⟨hQ.1, rfl⟩, hQ.2, hQ_ndvd, hQ_dvdN⟩
    · intro Q hQ
      obtain ⟨d, hd, hmem⟩ := Finset.mem_biUnion.mp hQ
      rw [Finset.mem_Icc] at hd
      rw [Finset.mem_filter, mem_monicFinset] at hmem
      have hr_pos : 1 ≤ N / Q.natDegree := Nat.div_pos (by omega) (by omega)
      rw [vonMangoldt_prime_pow ⟨hmem.1.1, hmem.2.1⟩ hr_pos, map_pow, map_pow]
  -- Step 8: Conclude the norm bound from Weil II.
  have hsum_eq : ∑ g ∈ monicFinset E N,
      (vonMangoldt g : ℂ) * χ (Ideal.Quotient.mk (Ideal.span {CE}) g) =
      -ι (LinearMap.trace ℚ_[ℓ] V₁ (Frob₁ ^ N)) := by
    rw [← hLHS, hTF, hRHS, map_neg]
  rw [hsum_eq, norm_neg]
  exact norm_map_trace_pow_le ι Frob₁ hroots N

end CohomologicalBound

/-! ## §6. Main Theorems: Squarefree Dirichlet-AP Weil Bounds over `𝔽_q[T]` -/

section MainTheorems

/-- **Squarefree Polynomial Dirichlet Character Weil Bound**: for any finite field `F`, any
squarefree monic polynomial `C ∈ F[X]` of degree `≥ 1`, any nonprincipal multiplicative character
`χ : MulChar (F[X] ⧸ Ideal.span {C}) ℂ`, and any `n ≥ 1`,
`‖∑_{f ∈ ℳ_n} Λ(f) χ(f)‖ ≤ (deg C - 1) * |F|^(n/2)`. -/
theorem norm_sum_vonMangoldt_mulChar_le
    {F : Type} [Field F] [Fintype F]
    {C : F[X]} (hC : C.Monic) (hsq : Squarefree C) (hC1 : 1 ≤ C.natDegree)
    (χ : MulChar (F[X] ⧸ Ideal.span {C}) ℂ) (hχ : χ ≠ 1) (n : ℕ) (hn : 1 ≤ n) :
    ‖∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
        (vonMangoldt f : ℂ) * χ (Ideal.Quotient.mk (Ideal.span {C}) f)‖ ≤
      (C.natDegree - 1 : ℝ) * (Fintype.card F : ℝ) ^ ((n : ℝ) / 2) := by
  let E := C.SplittingField
  let : Fintype E := Fintype.ofFinite E
  let k := Module.finrank F E
  have hk : 1 ≤ k := Module.finrank_pos
  let CE : E[X] := C.map (algebraMap F E)
  have hCE : CE.Monic := hC.map _
  have hCE_sep : CE.Separable := (separable_of_squarefree F hC hsq).map
  have hCE_split : CE.Splits := Polynomial.SplittingField.splits C
  have hCE1 : 1 ≤ CE.natDegree := by rw [hC.natDegree_map]; exact hC1
  let χ_E := liftMulChar F E hC χ
  have hχ_E : χ_E ≠ 1 := liftMulChar_ne_one F E hC hsq hCE_split hχ
  obtain ⟨B, hB0, hB⟩ :=
    exists_bound_sum_vonMangoldt_split_mulChar hCE hCE_sep hCE_split hCE1 χ_E hχ_E
  refine norm_sum_vonMangoldt_mulChar_le_of_multiples_bound hC hC1 hχ hk hB0 (fun N hN => ?_) n hn
  rw [← sum_vonMangoldt_liftMulChar F E hC χ N hN]
  have hcard_E : ((Fintype.card E : ℝ) ^ ((1 : ℝ) / 2)) ^ N =
      ((Fintype.card F : ℝ) ^ ((1 : ℝ) / 2)) ^ (k * N) := by
    rw [Module.card_eq_pow_finrank (K := F) (V := E), Nat.cast_pow,
      ← Real.rpow_natCast (Fintype.card F : ℝ) k,
      ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_natCast _ N,
      ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_natCast _ (k * N),
      ← Real.rpow_mul (Nat.cast_nonneg _), Nat.cast_mul]
    congr 1
    ring
  rw [← hcard_E]
  exact hB N hN

/-- Character orthogonality for a finite commutative ring `R` and a unit `u : Rˣ`:
`∑ χ : MulChar R ℂ, (χ u)⁻¹ * χ r = if r = u then Nat.card Rˣ else 0`. -/
private lemma sum_mulChar_inv_mul_eq {R : Type*} [CommRing R] [Finite R]
    (u : Rˣ) (r : R) :
    letI : Fintype (MulChar R ℂ) := .ofFinite _
    ∑ χ : MulChar R ℂ, (χ u)⁻¹ * χ r = if r = (u : R) then (Nat.card Rˣ : ℂ) else 0 := by
  let : Fintype (MulChar R ℂ) := .ofFinite _
  have hcard : Fintype.card (MulChar R ℂ) = Nat.card Rˣ := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (MulChar.mulEquiv_units R ℂ).some.toEquiv
  have hsum_one : ∀ a : R, ∑ χ : MulChar R ℂ, χ a = if a = 1 then (Nat.card Rˣ : ℂ) else 0 := by
    intro a
    split_ifs with ha
    · simp only [ha, map_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard]
    · obtain ⟨χ₀, hχ₀⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity R ℂ ha
      refine eq_zero_of_mul_eq_self_left hχ₀ ?_
      simp only [Finset.mul_sum, ← MulChar.mul_apply]
      exact Fintype.sum_bijective _ (Group.mulLeft_bijective χ₀) _ _ fun _ => rfl
  have hinv : ∀ χ : MulChar R ℂ, (χ u)⁻¹ = χ (u⁻¹ : Rˣ) := fun χ =>
    (eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])).symm
  simp_rw [hinv, ← map_mul]
  rw [hsum_one ((u⁻¹ : Rˣ) * r)]
  have hiff : (u⁻¹ : Rˣ) * r = 1 ↔ r = (u : R) := by
    constructor
    · intro h
      have := congrArg (fun x => (u : R) * x) h
      simpa [← mul_assoc] using this
    · rintro rfl
      exact u.inv_mul
  simp [hiff]

/-- **Squarefree Polynomial Arithmetic Progression Weil Bound (coprime case)**:
for any finite field `F`, any squarefree monic polynomial `a ∈ F[X]` with `IsCoprime a h`, and
any `n ≥ 1`,
`|∑_{f ∈ ℳ_n, a ∣ (f - h)} Λ(f) - |F|^n / φ(a)| ≤ (deg a) * |F|^(n/2)`. -/
theorem abs_sum_vonMangoldt_ap_sub_le
    {F : Type} [Field F] [Fintype F]
    {a h : F[X]} (ha : a.Monic) (hsq : Squarefree a) (hcop : IsCoprime a h)
    (n : ℕ) (hn : 1 ≤ n) :
    |(∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset.filter (fun f ↦ a ∣ (f - h)),
        (vonMangoldt f : ℝ)) -
      (Fintype.card F : ℝ) ^ n / (Nat.card (F[X] ⧸ Ideal.span {a})ˣ : ℝ)| ≤
      (a.natDegree : ℝ) * (Fintype.card F : ℝ) ^ ((n : ℝ) / 2) := by
  by_cases ha0 : a.natDegree = 0
  · have ha1 : a = 1 := Polynomial.eq_one_of_monic_natDegree_zero ha ha0
    subst ha1
    have hsub : Subsingleton (F[X] ⧸ Ideal.span {(1 : F[X])}) := by
      rw [Ideal.span_singleton_one]
      infer_instance
    have hsub_u : Subsingleton (F[X] ⧸ Ideal.span {(1 : F[X])})ˣ := inferInstance
    have hcard_u : Nat.card (F[X] ⧸ Ideal.span {(1 : F[X])})ˣ = 1 := Nat.card_unique
    have hfilt : (monicOfDegree_finite (F := F) n).toFinset.filter (fun f => (1 : F[X]) ∣ f - h) =
        monicFinset F n := by
      ext f
      simp [monicFinset]
    rw [hfilt, hcard_u, Nat.cast_one, div_one, Polynomial.natDegree_one, Nat.cast_zero, zero_mul]
    have hsum := sum_monicFinset_vonMangoldt (F := F) n hn
    have hsumR : ∑ f ∈ monicFinset F n, (vonMangoldt f : ℝ) = (Fintype.card F : ℝ) ^ n := by
      exact_mod_cast hsum
    rw [hsumR, sub_self, abs_zero]
  · have ha1 : 1 ≤ a.natDegree := by omega
    let R := F[X] ⧸ Ideal.span {a}
    have hR_fin : Finite R := by
      have : FiniteDimensional F R := (AdjoinRoot.powerBasis ha.ne_zero).finite
      exact Module.finite_of_finite F
    let : Fintype (MulChar R ℂ) := .ofFinite _
    have hcard_char : Fintype.card (MulChar R ℂ) = Nat.card Rˣ := by
      rw [← Nat.card_eq_fintype_card]
      exact Nat.card_congr (MulChar.mulEquiv_units R ℂ).some.toEquiv
    have hφ_pos : 0 < Nat.card Rˣ := Nat.card_pos
    have hφ_posR : (0 : ℝ) < (Nat.card Rˣ : ℝ) := by exact_mod_cast hφ_pos
    have hφ_neC : (Nat.card Rˣ : ℂ) ≠ 0 := by exact_mod_cast hφ_pos.ne'
    -- Lift `h` to a unit `u_h : Rˣ`.
    have hh_unit : IsUnit (Ideal.Quotient.mk (Ideal.span {a}) h) := by
      obtain ⟨s, t, hst⟩ := hcop
      refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk (Ideal.span {a}) t, ?_⟩
      rw [← map_mul, ← map_one (Ideal.Quotient.mk (Ideal.span {a})), Ideal.Quotient.eq,
        Ideal.mem_span_singleton]
      exact ⟨-s, by linear_combination hst⟩
    let u_h : Rˣ := hh_unit.unit
    have hdvd_iff : ∀ f : F[X], a ∣ (f - h) ↔ Ideal.Quotient.mk (Ideal.span {a}) f = (u_h : R) := by
      intro f
      change a ∣ (f - h) ↔ Ideal.Quotient.mk (Ideal.span {a}) f = Ideal.Quotient.mk (Ideal.span {a}) h
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
    -- Character orthogonality identity in `ℂ`.
    have horth : (Nat.card Rˣ : ℂ) *
        (∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset.filter (fun f => a ∣ (f - h)),
          (vonMangoldt f : ℂ)) =
        ∑ χ : MulChar R ℂ, (χ u_h)⁻¹ *
          ∑ f ∈ monicFinset F n,
            (vonMangoldt f : ℂ) * χ (Ideal.Quotient.mk (Ideal.span {a}) f) := by
      have h1 : (Nat.card Rˣ : ℂ) *
          (∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset.filter (fun f => a ∣ (f - h)),
            (vonMangoldt f : ℂ)) =
          ∑ f ∈ monicFinset F n,
            (vonMangoldt f : ℂ) *
              (if Ideal.Quotient.mk (Ideal.span {a}) f = (u_h : R) then (Nat.card Rˣ : ℂ) else 0) := by
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun f _ => ?_
        simp only [hdvd_iff f]
        split_ifs <;> ring
      rw [h1]
      simp_rw [← sum_mulChar_inv_mul_eq u_h, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun χ _ => ?_
      refine Finset.sum_congr rfl fun f _ => by ring
    -- Split off the principal character `χ = 1`.
    have hsplit_sum : ∑ χ : MulChar R ℂ, (χ u_h)⁻¹ *
        ∑ f ∈ monicFinset F n,
          (vonMangoldt f : ℂ) * χ (Ideal.Quotient.mk (Ideal.span {a}) f) =
        (∑ f ∈ monicFinset F n,
          (vonMangoldt f : ℂ) * (1 : MulChar R ℂ) (Ideal.Quotient.mk (Ideal.span {a}) f)) +
        ∑ χ ∈ Finset.univ.erase (1 : MulChar R ℂ), (χ u_h)⁻¹ *
          ∑ f ∈ monicFinset F n,
            (vonMangoldt f : ℂ) * χ (Ideal.Quotient.mk (Ideal.span {a}) f) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : MulChar R ℂ))]
      simp
    -- Evaluate the principal character sum as `|F|^n - E₀`.
    let E₀ : Finset F[X] :=
      (monicFinset F n).filter fun f => ¬ IsUnit (Ideal.Quotient.mk (Ideal.span {a}) f)
    have hprinc : ∑ f ∈ monicFinset F n,
        (vonMangoldt f : ℂ) * (1 : MulChar R ℂ) (Ideal.Quotient.mk (Ideal.span {a}) f) =
        (Fintype.card F : ℂ) ^ n - ∑ f ∈ E₀, (vonMangoldt f : ℂ) := by
      have htot : ∑ f ∈ monicFinset F n, (vonMangoldt f : ℂ) = (Fintype.card F : ℂ) ^ n := by
        exact_mod_cast sum_monicFinset_vonMangoldt (F := F) n hn
      rw [← htot, eq_sub_iff_add_eq]
      rw [Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun f _ => ?_
      by_cases hu : IsUnit (Ideal.Quotient.mk (Ideal.span {a}) f)
      · simp [hu, MulChar.one_apply hu]
      · simp [hu, MulChar.map_nonunit _ hu]
    -- Bound the non-unit error `∑ f ∈ E₀, vonMangoldt f ≤ a.natDegree`.
    have hE0_le : (∑ f ∈ E₀, vonMangoldt f) ≤ a.natDegree := by
      let P_a : Finset F[X] := (normalizedFactors a).toFinset
      have hP_a_deg : ∑ P ∈ P_a, P.natDegree ≤ a.natDegree := by
        have hnd : (normalizedFactors a).Nodup :=
          (squarefree_iff_nodup_normalizedFactors ha.ne_zero).mp hsq
        have hprod : ∏ P ∈ P_a, P = a := by
          rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
            Multiset.dedup_eq_self.mpr hnd, Multiset.map_id',
            prod_normalizedFactors_eq ha.ne_zero, ha.normalize_eq_self]
        have hnz : ∀ P ∈ P_a, P ≠ 0 := fun P hP =>
          (irreducible_of_normalized_factor P (Multiset.mem_toFinset.mp hP)).ne_zero
        rw [← hprod, Polynomial.natDegree_prod P_a _ hnz]
      -- Each `f ∈ E₀` with `vonMangoldt f ≠ 0` is `P ^ (n / P.natDegree)` for a unique `P ∈ P_a`.
      let E₀' : Finset F[X] := E₀.filter fun f => vonMangoldt f ≠ 0
      have hE0_eq : ∑ f ∈ E₀, vonMangoldt f = ∑ f ∈ E₀', vonMangoldt f := by
        symm
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun f _ => ?_
        split_ifs with h
        · rfl
        · push Not at h; exact h.symm
      rw [hE0_eq]
      have hle_P : ∑ f ∈ E₀', vonMangoldt f ≤ ∑ P ∈ P_a, P.natDegree := by
        -- Inject `E₀'` into `P_a` via the unique prime base of `f = P^r`.
        have hbase : ∀ f ∈ E₀', ∃ P ∈ P_a, vonMangoldt f = P.natDegree ∧
            ∃ r : ℕ, 1 ≤ r ∧ f = P ^ r := by
          intro f hf
          rw [Finset.mem_filter, Finset.mem_filter, mem_monicFinset] at hf
          have hpp : ∃ P ∈ primes F, ∃ r : ℕ, 1 ≤ r ∧ f = P ^ r := by
            by_contra hno
            exact hf.2 (vonMangoldt_eq_zero hno)
          obtain ⟨P, hP, r, hr, rfl⟩ := hpp
          have hP_dvd_a : P ∣ a := by
            by_contra hnd
            have hcop_P : IsCoprime P a := hP.2.prime.coprime_iff_not_dvd.mpr hnd
            have hcop_Pr : IsCoprime (P ^ r) a := hcop_P.pow_left
            obtain ⟨s, t, hst⟩ := hcop_Pr
            apply hf.1.2
            refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk (Ideal.span {a}) s, ?_⟩
            rw [← map_mul, ← map_one (Ideal.Quotient.mk (Ideal.span {a})), Ideal.Quotient.eq,
              Ideal.mem_span_singleton]
            exact ⟨-t, by linear_combination hst⟩
          have hP_mem : P ∈ P_a := by
            rw [Multiset.mem_toFinset]
            have hdvd_prod : P ∣ (normalizedFactors a).prod := by
              rwa [prod_normalizedFactors_eq ha.ne_zero, ha.normalize_eq_self]
            obtain ⟨q, hq_mem, hPq⟩ := hP.2.prime.exists_mem_multiset_dvd hdvd_prod
            have hq_irr : Irreducible q := irreducible_of_normalized_factor q hq_mem
            have hq_monic : q.Monic := by
              rw [← normalize_normalized_factor q hq_mem]
              exact Polynomial.monic_normalize hq_irr.ne_zero
            have hq_eq : q = P :=
              Polynomial.eq_of_monic_of_associated hq_monic hP.1
                (hP.2.associated_of_dvd hq_irr hPq).symm
            exact hq_eq ▸ hq_mem
          exact ⟨P, hP_mem, vonMangoldt_prime_pow hP hr, r, hr, rfl⟩
        choose base hbase_mem hbase_vm hbase_pow using fun f (hf : f ∈ E₀') => hbase f hf
        have hinj : ∀ f₁ (hf₁ : f₁ ∈ E₀') f₂ (hf₂ : f₂ ∈ E₀'),
            base f₁ hf₁ = base f₂ hf₂ → f₁ = f₂ := by
          intro f₁ hf₁ f₂ hf₂ hEq
          obtain ⟨r₁, hr₁, h₁⟩ := hbase_pow f₁ hf₁
          obtain ⟨r₂, hr₂, h₂⟩ := hbase_pow f₂ hf₂
          have hdeg₁ : f₁.natDegree = n := (mem_monicFinset.mp (Finset.mem_filter.mp
            (Finset.mem_filter.mp hf₁).1).1).2
          have hdeg₂ : f₂.natDegree = n := (mem_monicFinset.mp (Finset.mem_filter.mp
            (Finset.mem_filter.mp hf₂).1).1).2
          have hP_irr : Irreducible (base f₁ hf₁) :=
            irreducible_of_normalized_factor _ (Multiset.mem_toFinset.mp (hbase_mem f₁ hf₁))
          have hP_deg_pos : 0 < (base f₁ hf₁).natDegree := by
            by_contra h0
            have h0' : (base f₁ hf₁).natDegree = 0 := by omega
            have hP_monic : (base f₁ hf₁).Monic := by
              rw [← normalize_normalized_factor _ (Multiset.mem_toFinset.mp (hbase_mem f₁ hf₁))]
              exact Polynomial.monic_normalize hP_irr.ne_zero
            exact hP_irr.not_isUnit (Polynomial.eq_one_of_monic_natDegree_zero hP_monic h0' ▸ isUnit_one)
          rw [h₁, Polynomial.natDegree_pow] at hdeg₁
          rw [h₂, ← hEq, Polynomial.natDegree_pow] at hdeg₂
          have hr_eq : r₁ = r₂ := Nat.eq_of_mul_eq_mul_right hP_deg_pos (hdeg₁.trans hdeg₂.symm)
          rw [h₁, h₂, hEq, hr_eq]
        calc ∑ f ∈ E₀', vonMangoldt f
            = ∑ f ∈ E₀'.attach, (base f.1 f.2).natDegree := by
                rw [← Finset.sum_attach (s := E₀')]
                exact Finset.sum_congr rfl fun f _ => hbase_vm f.1 f.2
          _ = ∑ P ∈ E₀'.attach.image (fun f => base f.1 f.2), P.natDegree := by
                rw [Finset.sum_image]
                intro f₁ _ f₂ _ hEq
                exact Subtype.ext (hinj f₁.1 f₁.2 f₂.1 f₂.2 hEq)
          _ ≤ ∑ P ∈ P_a, P.natDegree := by
                refine Finset.sum_le_sum_of_subset fun P hP => ?_
                obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hP
                exact hbase_mem f.1 f.2
      exact hle_P.trans hP_a_deg
    -- Combine all bounds in `ℂ` and pass to `|·|` in `ℝ`.
    have hdiffC : Complex.ofReal
        ((∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset.filter (fun f => a ∣ (f - h)),
          (vonMangoldt f : ℝ)) - (Fintype.card F : ℝ) ^ n / (Nat.card Rˣ : ℝ)) =
        ((-(∑ f ∈ E₀, (vonMangoldt f : ℂ)) +
          ∑ χ ∈ Finset.univ.erase (1 : MulChar R ℂ), (χ u_h)⁻¹ *
            ∑ f ∈ monicFinset F n,
              (vonMangoldt f : ℂ) * χ (Ideal.Quotient.mk (Ideal.span {a}) f))) /
          (Nat.card Rˣ : ℂ) := by
      rw [eq_div_iff hφ_neC, Complex.ofReal_sub, sub_mul, Complex.ofReal_sum]
      simp only [Complex.ofReal_natCast, Complex.ofReal_div, Complex.ofReal_pow]
      rw [mul_comm _ (Nat.card Rˣ : ℂ), horth, hsplit_sum, hprinc,
        div_mul_cancel₀ _ hφ_neC]
      ring
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiffC, norm_div, Complex.norm_natCast]
    rw [div_le_iff₀ hφ_posR]
    have hq_rpow_ge1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ ((n : ℝ) / 2) :=
      Real.one_le_rpow (by exact_mod_cast Fintype.card_pos (α := F)) (by positivity)
    have hE0_norm : ‖-(∑ f ∈ E₀, (vonMangoldt f : ℂ))‖ ≤
        (a.natDegree : ℝ) * (Fintype.card F : ℝ) ^ ((n : ℝ) / 2) := by
      rw [norm_neg]
      have hcast : ∑ f ∈ E₀, (vonMangoldt f : ℂ) = ((∑ f ∈ E₀, vonMangoldt f : ℕ) : ℂ) := by
        push_cast; rfl
      rw [hcast, Complex.norm_natCast]
      calc ((∑ f ∈ E₀, vonMangoldt f : ℕ) : ℝ)
          ≤ (a.natDegree : ℝ) := by exact_mod_cast hE0_le
        _ = (a.natDegree : ℝ) * 1 := (mul_one _).symm
        _ ≤ (a.natDegree : ℝ) * (Fintype.card F : ℝ) ^ ((n : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left hq_rpow_ge1 (Nat.cast_nonneg _)
    have hnonprinc_norm : ‖∑ χ ∈ Finset.univ.erase (1 : MulChar R ℂ), (χ u_h)⁻¹ *
          ∑ f ∈ monicFinset F n,
            (vonMangoldt f : ℂ) * χ (Ideal.Quotient.mk (Ideal.span {a}) f)‖ ≤
        ((Nat.card Rˣ - 1 : ℕ) : ℝ) *
          ((a.natDegree : ℝ) * (Fintype.card F : ℝ) ^ ((n : ℝ) / 2)) := by
      calc ‖∑ χ ∈ Finset.univ.erase (1 : MulChar R ℂ), (χ u_h)⁻¹ *
              ∑ f ∈ monicFinset F n,
                (vonMangoldt f : ℂ) * χ (Ideal.Quotient.mk (Ideal.span {a}) f)‖
          ≤ ∑ χ ∈ Finset.univ.erase (1 : MulChar R ℂ),
              ‖(χ u_h)⁻¹ * ∑ f ∈ monicFinset F n,
                (vonMangoldt f : ℂ) * χ (Ideal.Quotient.mk (Ideal.span {a}) f)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _χ ∈ Finset.univ.erase (1 : MulChar R ℂ),
              ((a.natDegree : ℝ) * (Fintype.card F : ℝ) ^ ((n : ℝ) / 2)) := by
            refine Finset.sum_le_sum fun χ hχ => ?_
            have hχ_ne : χ ≠ 1 := (Finset.mem_erase.mp hχ).1
            have hnorm_u : ‖(χ u_h)⁻¹‖ = 1 := by
              rw [norm_inv, inv_eq_one]
              have hord : (χ u_h) ^ Nat.card Rˣ = 1 := by
                rw [← map_pow]
                have hu_pow : (u_h : R) ^ Nat.card Rˣ = 1 := by
                  let : Fintype Rˣ := .ofFinite _
                  rw [Nat.card_eq_fintype_card, ← Units.val_pow_eq_pow_val,
                    pow_card_eq_one (x := u_h), Units.val_one]
                rw [hu_pow, map_one]
              have hnp : ‖χ u_h‖ ^ Nat.card Rˣ = 1 := by rw [← norm_pow, hord, norm_one]
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · have := pow_lt_pow_left₀ hlt (norm_nonneg _) hφ_pos.ne'
                rw [one_pow] at this; linarith
              · have := pow_lt_pow_left₀ hgt zero_le_one hφ_pos.ne'
                rw [one_pow] at this; linarith
            rw [norm_mul, hnorm_u, one_mul]
            refine (norm_sum_vonMangoldt_mulChar_le ha hsq ha1 χ hχ_ne n hn).trans ?_
            exact mul_le_mul_of_nonneg_right (by linarith)
              (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        _ = ((Finset.univ.erase (1 : MulChar R ℂ)).card : ℝ) *
              ((a.natDegree : ℝ) * (Fintype.card F : ℝ) ^ ((n : ℝ) / 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((Nat.card Rˣ - 1 : ℕ) : ℝ) *
              ((a.natDegree : ℝ) * (Fintype.card F : ℝ) ^ ((n : ℝ) / 2)) := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard_char]
    calc ‖-(∑ f ∈ E₀, (vonMangoldt f : ℂ)) +
            ∑ χ ∈ Finset.univ.erase (1 : MulChar R ℂ), (χ u_h)⁻¹ *
              ∑ f ∈ monicFinset F n,
                (vonMangoldt f : ℂ) * χ (Ideal.Quotient.mk (Ideal.span {a}) f)‖
        ≤ ‖-(∑ f ∈ E₀, (vonMangoldt f : ℂ))‖ +
          ‖∑ χ ∈ Finset.univ.erase (1 : MulChar R ℂ), (χ u_h)⁻¹ *
            ∑ f ∈ monicFinset F n,
              (vonMangoldt f : ℂ) * χ (Ideal.Quotient.mk (Ideal.span {a}) f)‖ :=
          norm_add_le _ _
      _ ≤ (a.natDegree : ℝ) * (Fintype.card F : ℝ) ^ ((n : ℝ) / 2) +
          ((Nat.card Rˣ - 1 : ℕ) : ℝ) *
            ((a.natDegree : ℝ) * (Fintype.card F : ℝ) ^ ((n : ℝ) / 2)) :=
          add_le_add hE0_norm hnonprinc_norm
      _ = (a.natDegree : ℝ) * (Fintype.card F : ℝ) ^ ((n : ℝ) / 2) * (Nat.card Rˣ : ℝ) := by
          have hsub1 : (1 : ℝ) + ((Nat.card Rˣ - 1 : ℕ) : ℝ) = (Nat.card Rˣ : ℝ) := by
            exact_mod_cast (by omega : 1 + (Nat.card Rˣ - 1) = Nat.card Rˣ)
          calc (a.natDegree : ℝ) * (Fintype.card F : ℝ) ^ ((n : ℝ) / 2) +
                ((Nat.card Rˣ - 1 : ℕ) : ℝ) *
                  ((a.natDegree : ℝ) * (Fintype.card F : ℝ) ^ ((n : ℝ) / 2))
              = (1 + ((Nat.card Rˣ - 1 : ℕ) : ℝ)) *
                  ((a.natDegree : ℝ) * (Fintype.card F : ℝ) ^ ((n : ℝ) / 2)) := by ring
            _ = (Nat.card Rˣ : ℝ) * ((a.natDegree : ℝ) * (Fintype.card F : ℝ) ^ ((n : ℝ) / 2)) := by
                  rw [hsub1]
            _ = _ := by ring

/-- **Non-coprime arithmetic progression bound**: when `a` is monic and `¬ IsCoprime a h`, at most
one prime power `P^m` of degree `n` can satisfy `a ∣ (f - h)`, so
`∑_{f ∈ ℳ_n, a ∣ (f - h)} Λ(f) ≤ min (deg a) n`. -/
theorem sum_vonMangoldt_ap_of_not_isCoprime_le
    {F : Type} [Field F] [Fintype F]
    {a h : F[X]} (ha : a.Monic) (hncop : ¬ IsCoprime a h)
    (n : ℕ) (hn : 1 ≤ n) :
    (∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset.filter (fun f ↦ a ∣ (f - h)),
        (vonMangoldt f : ℝ)) ≤
      min (a.natDegree : ℝ) (n : ℝ) := by
  let g := EuclideanDomain.gcd a h
  have hg_dvd_a : g ∣ a := EuclideanDomain.gcd_dvd_left a h
  have hg_dvd_h : g ∣ h := EuclideanDomain.gcd_dvd_right a h
  have hg_ne0 : g ≠ 0 := fun h0 => ha.ne_zero (zero_dvd_iff.mp (h0 ▸ hg_dvd_a))
  have hg_nu : ¬ IsUnit g := by
    intro hu
    apply hncop
    have hbez : g = a * EuclideanDomain.gcdA a h + h * EuclideanDomain.gcdB a h :=
      EuclideanDomain.gcd_eq_gcd_ab a h
    obtain ⟨u, hu⟩ := hu
    refine ⟨EuclideanDomain.gcdA a h * (u⁻¹ : F[X]ˣ), EuclideanDomain.gcdB a h * (u⁻¹ : F[X]ˣ), ?_⟩
    have hmul : (a * EuclideanDomain.gcdA a h + h * EuclideanDomain.gcdB a h) * (u⁻¹ : F[X]ˣ) = 1 := by
      rw [← hbez, ← hu, u.mul_inv]
    linear_combination hmul
  obtain ⟨P₀, hP₀_irr, hP₀_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hg_nu hg_ne0
  let P := normalize P₀
  have hP_monic : P.Monic := Polynomial.monic_normalize hP₀_irr.ne_zero
  have hP_irr : Irreducible P := (normalize_associated P₀).symm.irreducible hP₀_irr
  have hP_dvd_g : P ∣ g := (normalize_associated P₀).dvd.trans hP₀_dvd
  have hP_dvd_a : P ∣ a := hP_dvd_g.trans hg_dvd_a
  have hP_dvd_h : P ∣ h := hP_dvd_g.trans hg_dvd_h
  have hP_deg_pos : 0 < P.natDegree := by
    by_contra h0
    have h0' : P.natDegree = 0 := by omega
    exact hP_irr.not_isUnit (Polynomial.eq_one_of_monic_natDegree_zero hP_monic h0' ▸ isUnit_one)
  have hP_le_a : P.natDegree ≤ a.natDegree := Polynomial.natDegree_le_of_dvd hP_dvd_a ha.ne_zero
  -- Every term `f` in the filtered sum with `vonMangoldt f ≠ 0` must equal `P ^ (n / P.natDegree)`.
  let f₀ : F[X] := P ^ (n / P.natDegree)
  have hsingle : ∀ f ∈ (monicOfDegree_finite (F := F) n).toFinset.filter (fun f => a ∣ (f - h)),
      f ≠ f₀ → (vonMangoldt f : ℝ) = 0 := by
    intro f hf hne
    rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hf
    by_cases hvm : ∃ Q ∈ primes F, ∃ r : ℕ, 1 ≤ r ∧ f = Q ^ r
    · obtain ⟨Q, hQ, r, hr, rfl⟩ := hvm
      have hP_dvd_Qr : P ∣ Q ^ r := by
        have h1 : P ∣ Q ^ r - h := hP_dvd_a.trans hf.2
        have h2 := dvd_add h1 hP_dvd_h
        simpa using h2
      have hP_eq_Q : P = Q :=
        Polynomial.eq_of_monic_of_associated hP_monic hQ.1
          (hP_irr.associated_of_dvd hQ.2 (hP_irr.prime.dvd_of_dvd_pow hP_dvd_Qr))
      have hdeg : r * P.natDegree = n := by
        have := hf.1.2
        rwa [← hP_eq_Q, Polynomial.natDegree_pow] at this
      have hr_eq : r = n / P.natDegree := by
        rw [← hdeg, Nat.mul_div_cancel r hP_deg_pos]
      exact absurd (by rw [← hP_eq_Q, hr_eq]) hne
    · rw [vonMangoldt_eq_zero hvm, Nat.cast_zero]
  by_cases hf₀ : f₀ ∈ (monicOfDegree_finite (F := F) n).toFinset.filter (fun f => a ∣ (f - h))
  · rw [Finset.sum_eq_single_of_mem f₀ hf₀ hsingle]
    rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hf₀
    have hdeg_f₀ : (n / P.natDegree) * P.natDegree = n := by
      have := hf₀.1.2
      rwa [Polynomial.natDegree_pow] at this
    have hr_pos : 1 ≤ n / P.natDegree :=
      Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hdeg_f₀; omega
    rw [vonMangoldt_prime_pow ⟨hP_monic, hP_irr⟩ hr_pos]
    have hP_le_n : P.natDegree ≤ n := by
      rw [← hdeg_f₀]
      exact Nat.le_mul_of_pos_left P.natDegree (by omega)
    exact le_min (by exact_mod_cast hP_le_a) (by exact_mod_cast hP_le_n)
  · have hzero : ∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset.filter (fun f => a ∣ (f - h)),
        (vonMangoldt f : ℝ) = 0 :=
      Finset.sum_eq_zero fun f hf => hsingle f hf (fun hEq => hf₀ (hEq ▸ hf))
    rw [hzero]
    exact le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Immediate product-form corollary of `sum_vonMangoldt_ap_of_not_isCoprime_le`:
`∑_{f ∈ ℳ_n, a ∣ (f - h)} Λ(f) ≤ (deg a) * n`. -/
theorem sum_vonMangoldt_ap_of_not_isCoprime_le_mul
    {F : Type} [Field F] [Fintype F]
    {a h : F[X]} (ha : a.Monic) (hncop : ¬ IsCoprime a h)
    (n : ℕ) (hn : 1 ≤ n) :
    (∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset.filter (fun f ↦ a ∣ (f - h)),
        (vonMangoldt f : ℝ)) ≤
      (a.natDegree : ℝ) * (n : ℝ) := by
  refine (sum_vonMangoldt_ap_of_not_isCoprime_le ha hncop n hn).trans ?_
  calc min (a.natDegree : ℝ) (n : ℝ)
      ≤ (a.natDegree : ℝ) := min_le_left _ _
    _ = (a.natDegree : ℝ) * 1 := (mul_one _).symm
    _ ≤ (a.natDegree : ℝ) * (n : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (Nat.cast_nonneg _)

end MainTheorems

end ChowlaAndTwinPrimeOverFqT
