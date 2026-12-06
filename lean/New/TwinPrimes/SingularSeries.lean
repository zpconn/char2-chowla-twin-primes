import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecificLimits.Basic
import Statements

/-!
# Convergence and positivity of the Hardy–Littlewood singular series `𝔖_q(h)`

Proves unconditionally (for any finite field `F` and nonzero `h : F[X]`):
* `𝔖_q_multipliable`: the Euler product defining `𝔖_q h` converges (`Multipliable`);
* `singularSeries_pos_of_three_le_card`: `𝔖_q h > 0` whenever `3 ≤ Nat.card F`;
* `singularSeries_pos_char_two_proof`: `𝔖_q h > 0` for `𝔽_{2^a}[T]` with `2 ^ a ≥ 2 ^ 19`.
-/

set_option autoImplicit false

namespace ChowlaAndTwinPrimeOverFqT

open Filter Submonoid UniqueFactorizationMonoid
open scoped Polynomial

section SingularSeries

variable {F : Type*} [Field F] [Finite F]

omit [Finite F] in
/-- Every prime `P ∈ primes F` is nonzero and has `natDegree ≥ 1`. -/
lemma primes_ne_zero (P : primes F) : (P : F[X]) ≠ 0 :=
  P.2.1.ne_zero

omit [Finite F] in
lemma primes_natDegree_pos (P : primes F) : 0 < (P : F[X]).natDegree :=
  P.2.2.natDegree_pos

/-- The set of primes of degree `d` is finite and has cardinality at most `(Nat.card F) ^ d`. -/
lemma primes_of_natDegree_finite (d : ℕ) :
    ({P : primes F | (P : F[X]).natDegree = d}).Finite := by
  have hsub : Subtype.val '' {P : primes F | (P : F[X]).natDegree = d} ⊆ monicOfDegree F d := by
    rintro _ ⟨P, hP, rfl⟩
    exact ⟨P.2.1, hP⟩
  exact ((monicOfDegree_finite d).subset hsub).of_finite_image Subtype.val_injective.injOn

omit [Finite F] in
lemma card_monicOfDegree_eq (d : ℕ) :
    Nat.card (monicOfDegree F d) = Nat.card F ^ d := by
  have e₁ : monicOfDegree F d ≃ Polynomial.degreeLT F d := Polynomial.monicEquivDegreeLT d
  have e₂ : Polynomial.degreeLT F d ≃ (Fin d → F) := (Polynomial.degreeLTEquiv F d).toEquiv
  rw [Nat.card_congr (e₁.trans e₂), Nat.card_pi]
  simp

lemma ncard_primes_of_natDegree_le (d : ℕ) :
    Set.ncard {P : primes F | (P : F[X]).natDegree = d} ≤ Nat.card F ^ d := by
  have hfin : (monicOfDegree F d).Finite := monicOfDegree_finite d
  have hsub : Subtype.val '' {P : primes F | (P : F[X]).natDegree = d} ⊆ monicOfDegree F d := by
    rintro _ ⟨P, hP, rfl⟩
    exact ⟨P.2.1, hP⟩
  calc Set.ncard {P : primes F | (P : F[X]).natDegree = d}
      = Set.ncard (Subtype.val '' {P : primes F | (P : F[X]).natDegree = d}) :=
        (Set.ncard_image_of_injective _ Subtype.val_injective).symm
    _ ≤ Set.ncard (monicOfDegree F d) := Set.ncard_le_ncard hsub hfin
    _ = Nat.card (monicOfDegree F d) := Set.ncard_def _
    _ = Nat.card F ^ d := card_monicOfDegree_eq d

omit [Finite F] in
/-- Only finitely many primes `P : primes F` divide a nonzero polynomial `h`. -/
lemma finite_primes_dvd {h : F[X]} (hh : h ≠ 0) :
    ({P : primes F | (P : F[X]) ∣ h}).Finite := by
  classical
  have hsub : Subtype.val '' {P : primes F | (P : F[X]) ∣ h} ⊆
      ↑(normalizedFactors h).toFinset := by
    rintro _ ⟨P, hP, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset]
    obtain ⟨Q, hQmem, hPQ⟩ := exists_mem_normalizedFactors_of_dvd hh P.2.2 hP
    have hQmonic : Q.Monic := by
      rw [← normalize_normalized_factor Q hQmem]
      exact Polynomial.monic_normalize (irreducible_of_normalized_factor Q hQmem).ne_zero
    have hEq : (P : F[X]) = Q := Polynomial.eq_of_monic_of_associated P.2.1 hQmonic hPQ
    rwa [hEq]
  exact ((normalizedFactors h).toFinset.finite_toSet.subset hsub).of_finite_image
    Subtype.val_injective.injOn

/-- For any `P : primes F`, `2 ≤ ‖P‖` and `1 / (‖P‖ - 1)^2 ≤ 4 / ‖P‖^2`. -/
lemma two_le_norm_primes (P : primes F) : (2 : ℝ) ≤ ‖P‖ := by
  have hcard : 2 ≤ Nat.card F := Finite.one_lt_card
  have hdeg : 1 ≤ (P : F[X]).natDegree := primes_natDegree_pos P
  change (2 : ℝ) ≤ ‖(P : F[X])‖
  rw [norm_eq_pow_natDegree (primes_ne_zero P)]
  have h1 : (2 : ℝ) ≤ (Nat.card F : ℝ) := by exact_mod_cast hcard
  have h2 : (Nat.card F : ℝ) ^ 1 ≤ (Nat.card F : ℝ) ^ (P : F[X]).natDegree :=
    pow_le_pow_right₀ (by linarith) hdeg
  rw [pow_one] at h2
  exact h1.trans h2

lemma inv_norm_sub_one_sq_le (P : primes F) :
    (1 : ℝ) / (‖P‖ - 1) ^ 2 ≤ 4 / ‖P‖ ^ 2 := by
  have h2 : (2 : ℝ) ≤ ‖P‖ := two_le_norm_primes P
  have hpos1 : 0 < ‖P‖ - 1 := by linarith
  have hpos2 : 0 < ‖P‖ := by linarith
  have hhalf : ‖P‖ / 2 ≤ ‖P‖ - 1 := by linarith
  have hsq : (‖P‖ / 2) ^ 2 ≤ (‖P‖ - 1) ^ 2 := by nlinarith
  rw [div_le_div_iff₀ (sq_pos_of_pos hpos1) (sq_pos_of_pos hpos2)]
  nlinarith

/-- Summability of `1 / ‖P‖^2` over all primes `P : primes F`. -/
lemma summable_inv_norm_sq_primes :
    Summable fun P : primes F ↦ (1 : ℝ) / ‖P‖ ^ 2 := by
  set q : ℝ := (Nat.card F : ℝ)
  have hq2 : (2 : ℝ) ≤ q := by
    simp only [q]
    exact_mod_cast (Nat.succ_le_of_lt (Finite.one_lt_card : 1 < Nat.card F))
  have hqpos : 0 < q := by linarith
  have hqinv_lt : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hgeom : Summable fun d : ℕ ↦ (q⁻¹) ^ d :=
    summable_geometric_of_lt_one (by positivity) hqinv_lt
  refine summable_of_sum_le (c := ∑' d : ℕ, (q⁻¹) ^ d) (fun P ↦ by positivity) fun s ↦ ?_
  classical
  set N := s.sup (fun P : primes F ↦ (P : F[X]).natDegree) + 1
  have hdecomp : ∑ P ∈ s, (1 : ℝ) / ‖P‖ ^ 2 =
      ∑ d ∈ Finset.range N, ∑ P ∈ s.filter (fun P : primes F ↦ (P : F[X]).natDegree = d),
        (1 : ℝ) / ‖P‖ ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun P : primes F ↦ (P : F[X]).natDegree)
      (t := Finset.range N)]
    intro P hP
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Finset.le_sup (f := fun P : primes F ↦ (P : F[X]).natDegree) hP)
  rw [hdecomp]
  have hstep : ∀ d ∈ Finset.range N,
      ∑ P ∈ s.filter (fun P : primes F ↦ (P : F[X]).natDegree = d), (1 : ℝ) / ‖P‖ ^ 2 ≤
        (q⁻¹) ^ d := by
    intro d _
    have hconst : ∀ P ∈ s.filter (fun P : primes F ↦ (P : F[X]).natDegree = d),
        (1 : ℝ) / ‖P‖ ^ 2 = 1 / (q ^ d) ^ 2 := by
      intro P hP
      have hdeg : (P : F[X]).natDegree = d := (Finset.mem_filter.mp hP).2
      change (1 : ℝ) / ‖(P : F[X])‖ ^ 2 = 1 / (q ^ d) ^ 2
      rw [norm_eq_pow_natDegree (primes_ne_zero P), hdeg]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hcard_le : (s.filter (fun P : primes F ↦ (P : F[X]).natDegree = d)).card ≤
        Nat.card F ^ d := by
      have hsub : (↑(s.filter (fun P : primes F ↦ (P : F[X]).natDegree = d)) : Set (primes F)) ⊆
          {P : primes F | (P : F[X]).natDegree = d} := by
        intro P hP
        exact (Finset.mem_filter.mp (Finset.mem_coe.mp hP)).2
      calc (s.filter (fun P : primes F ↦ (P : F[X]).natDegree = d)).card
          = Set.ncard (↑(s.filter (fun P : primes F ↦ (P : F[X]).natDegree = d)) : Set (primes F)) :=
            (Set.ncard_coe_finset _).symm
        _ ≤ Set.ncard {P : primes F | (P : F[X]).natDegree = d} :=
            Set.ncard_le_ncard hsub (primes_of_natDegree_finite d)
        _ ≤ Nat.card F ^ d := ncard_primes_of_natDegree_le d
    have hcard_real : ((s.filter (fun P : primes F ↦ (P : F[X]).natDegree = d)).card : ℝ) ≤ q ^ d := by
      simp only [q]
      exact_mod_cast hcard_le
    calc ((s.filter (fun P : primes F ↦ (P : F[X]).natDegree = d)).card : ℝ) * (1 / (q ^ d) ^ 2)
        ≤ q ^ d * (1 / (q ^ d) ^ 2) :=
          mul_le_mul_of_nonneg_right hcard_real (by positivity)
      _ = (q⁻¹) ^ d := by
          rw [inv_pow]
          field_simp [pow_ne_zero d hqpos.ne']
  calc ∑ d ∈ Finset.range N,
        ∑ P ∈ s.filter (fun P : primes F ↦ (P : F[X]).natDegree = d), (1 : ℝ) / ‖P‖ ^ 2
      ≤ ∑ d ∈ Finset.range N, (q⁻¹) ^ d := Finset.sum_le_sum hstep
    _ ≤ ∑' d : ℕ, (q⁻¹) ^ d := hgeom.sum_le_tsum _ (fun _ _ ↦ by positivity)

/-- Summability of `1 / (‖P‖ - 1)^2` over all primes `P : primes F`. -/
lemma summable_inv_norm_sub_one_sq_primes :
    Summable fun P : primes F ↦ (1 : ℝ) / (‖P‖ - 1) ^ 2 := by
  refine (summable_inv_norm_sq_primes.mul_left 4).of_nonneg_of_le (fun P ↦ by positivity) fun P ↦ ?_
  calc (1 : ℝ) / (‖P‖ - 1) ^ 2 ≤ 4 / ‖P‖ ^ 2 := inv_norm_sub_one_sq_le P
    _ = 4 * ((1 : ℝ) / ‖P‖ ^ 2) := by ring

open Classical in
/-- The Euler factor function appearing in `𝔖_q h`. -/
noncomputable def singularFactor (h : F[X]) (P : primes F) : ℝ :=
  (1 - ‖P‖⁻¹ - ‖P‖⁻¹ * indicator (¬ (P : F[X]) ∣ h)) / (1 - ‖P‖⁻¹) ^ 2

open Classical in
lemma singularFactor_eq_ite (h : F[X]) (P : primes F) :
    singularFactor h P =
      if (P : F[X]) ∣ h then ‖P‖ / (‖P‖ - 1) else 1 - 1 / (‖P‖ - 1) ^ 2 := by
  unfold singularFactor
  have hP : 1 < ‖P‖ := one_lt_norm_primes P
  split_ifs with hdvd
  · exact eulerFactor_of_dvd hP (not_not.mpr hdvd)
  · exact eulerFactor_of_not_dvd hP hdvd

lemma summable_log_singularFactor {h : F[X]} (hh : h ≠ 0) :
    Summable fun P : primes F ↦ Real.log (singularFactor h P) := by
  have hsum_neg : Summable fun P : primes F ↦ -((1 : ℝ) / (‖P‖ - 1) ^ 2) :=
    summable_inv_norm_sub_one_sq_primes.neg
  have hlog : Summable fun P : primes F ↦ Real.log (1 + -((1 : ℝ) / (‖P‖ - 1) ^ 2)) :=
    Real.summable_log_one_add_of_summable hsum_neg
  refine hlog.congr_cofinite ?_
  have hfin : ({P : primes F | (P : F[X]) ∣ h}).Finite := finite_primes_dvd hh
  filter_upwards [hfin.compl_mem_cofinite] with P hP
  have hndvd : ¬ (P : F[X]) ∣ h := hP
  rw [singularFactor_eq_ite]
  simp [hndvd, sub_eq_add_neg]

lemma singularFactor_pos_of_two_lt_norm (h : F[X]) (P : primes F) (hnorm : 2 < ‖P‖) :
    0 < singularFactor h P := by
  rw [singularFactor_eq_ite]
  split_ifs
  · exact div_pos (by linarith) (by linarith)
  · have h1 : (1 : ℝ) < (‖P‖ - 1) ^ 2 := by nlinarith
    have h2 : (1 : ℝ) / (‖P‖ - 1) ^ 2 < 1 := (div_lt_one (by linarith)).mpr h1
    linarith

lemma eventually_singularFactor_pos (h : F[X]) :
    ∀ᶠ P : primes F in cofinite, 0 < singularFactor h P := by
  have hfin : ({P : primes F | (P : F[X]).natDegree = 1}).Finite := primes_of_natDegree_finite 1
  filter_upwards [hfin.compl_mem_cofinite] with P hP
  apply singularFactor_pos_of_two_lt_norm
  have hdeg_pos : 0 < (P : F[X]).natDegree := primes_natDegree_pos P
  have hdeg_ge : 2 ≤ (P : F[X]).natDegree := by
    have hne : (P : F[X]).natDegree ≠ 1 := hP
    omega
  have hcard : (2 : ℝ) ≤ Nat.card F := by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card F)
  change (2 : ℝ) < ‖(P : F[X])‖
  rw [norm_eq_pow_natDegree (primes_ne_zero P)]
  have hpow : (Nat.card F : ℝ) ^ 2 ≤ (Nat.card F : ℝ) ^ (P : F[X]).natDegree :=
    pow_le_pow_right₀ (by linarith) hdeg_ge
  nlinarith

open Classical in
/-- The product defining `𝔖_q(h)` converges for every nonzero `h ∈ F[T]`. -/
theorem 𝔖_q_multipliable_proof {h : F[X]} (hh : h ≠ 0) :
    Multipliable fun P : primes F ↦
      (1 - ‖P‖⁻¹ - ‖P‖⁻¹ * indicator (¬ (P : F[X]) ∣ h)) / (1 - ‖P‖⁻¹) ^ 2 :=
  Real.multipliable_of_summable_log' (eventually_singularFactor_pos h)
    (summable_log_singularFactor hh)

/-- Whenever `3 ≤ |F|`, every prime has `‖P‖ ≥ 3 > 2`, hence `𝔖_q h > 0` for all `h ≠ 0`. -/
theorem singularSeries_pos_of_three_le_card (hF : 3 ≤ Nat.card F) {h : F[X]} (hh : h ≠ 0) :
    0 < 𝔖_q h := by
  have hpos : ∀ P : primes F, 0 < singularFactor h P := by
    intro P
    apply singularFactor_pos_of_two_lt_norm
    have hcard : (3 : ℝ) ≤ Nat.card F := by exact_mod_cast hF
    have hdeg : 1 ≤ (P : F[X]).natDegree := primes_natDegree_pos P
    change (2 : ℝ) < ‖(P : F[X])‖
    rw [norm_eq_pow_natDegree (primes_ne_zero P)]
    have hpow : (Nat.card F : ℝ) ^ 1 ≤ (Nat.card F : ℝ) ^ (P : F[X]).natDegree :=
      pow_le_pow_right₀ (by linarith) hdeg
    linarith
  have heq : 𝔖_q h = Real.exp (∑' P : primes F, Real.log (singularFactor h P)) :=
    (Real.rexp_tsum_eq_tprod hpos (summable_log_singularFactor hh)).symm
  rw [heq]
  exact Real.exp_pos _

/-- **Part 2, positivity of the singular series** for `𝔽_{2^a}[T]` (`2 ^ a ≥ 2 ^ 19`). -/
theorem singularSeries_pos_char_two_proof {a : ℕ} (hq : (2 : ℕ) ^ a ≥ 2 ^ 19)
    (h : (GaloisField 2 a)[X]) (hh : h ≠ 0) : 𝔖_q h > 0 := by
  have ha : a ≠ 0 := by
    intro h0
    subst h0
    norm_num at hq
  have hcard : Nat.card (GaloisField 2 a) = 2 ^ a := GaloisField.card 2 a ha
  apply singularSeries_pos_of_three_le_card _ hh
  rw [hcard]
  omega

end SingularSeries

end ChowlaAndTwinPrimeOverFqT
