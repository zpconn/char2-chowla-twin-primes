import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.SplittingField.Construction
import Statements
import New.Algebra.BerlekampSwan
import New.Chowla.InactivePoleMDS
import New.Chowla.PowerfulDecay
import New.TwinPrimes.FrobeniusKernel
import New.TwinPrimes.ThresholdArithmetic

/-!
# Large-prime and powerful-part exceptional measure bounds (Lemma 1)

This file implements and proves unconditionally (with Bound VII cleanly parameterized by the
Artin–Schreier Vandermonde character-sum bound `ASVandermondeBound` / `ASSimplePoleBound`):

1. **Sum 2 exact `r`-summation powerful-part measure (`η₂ = 0`):**
   * `ncard_sum2_odd_powPart_eq_le`
   * `ncard_sum2_even_routeA_powPart_eq_le` and `ncard_sum2_even_routeA_pairs_powPart_eq_le`

2. **Sum 3 quadruples and base counting estimates:**
   * `sum3Quads`, `N_P2`, `N_P2_coprime`, `N_P2_coprime_ne_zero`, `sumN_P2`, `sumN_P2_ne_zero`
   * `ncard_sum3_powPart_d_ge_le`, `ncard_sum3_P_dvd_b_le`, `ncard_sum3_small_primes_powPart_ge_le`

3. **The 5 unconditional large-prime `P ^ 2 ∣ Q₁` counting bounds:**
   * **Bound I** (`boundI_count_le`)
   * **Bound II*** (`boundIIStar_count_le`)
   * **Bound IV** (`boundIV_count_le`)
   * **Bound VI** (`boundVI_count_le`, via `FrobeniusKernel.card_fiber_linear_add_frobInv_semilinear_le`)
   * **Bound VII** (`boundVII_count_le_of_as_bound`, plus the splitting-field simple-pole bridge
     `asVandermondeBound_of_simplePole`)

4. **Combined Lemma 1 Master Corollary (`sum3_large_prime_exceptional_le`):**
   combining Bounds I, II*, IV, VI, VII, `ThresholdArithmetic.lemma1_five_bound_cases`, and
   `PowerfulDecay` at `q = 2 ^ a ≥ 2 ^ 19`.
-/

set_option autoImplicit false

namespace ChowlaAndTwinPrimeOverFqT

open Submonoid UniqueFactorizationMonoid
open scoped Classical Polynomial

/-! ## §0. Shared polynomial, divisibility, and Ensemble-A counting helpers -/

section Helpers

variable {F : Type*} [Field F]

/-- Finite-union upper bound for `Set.ncard` indexed by a `Finset`. -/
private lemma ncard_biUnion_finset_le' {ι α : Type*} (s : Finset ι) (f : ι → Set α)
    (hfin : ∀ i ∈ s, (f i).Finite) :
    Set.ncard (⋃ i ∈ (s : Set ι), f i) ≤ ∑ i ∈ s, Set.ncard (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfin_s : ∀ i ∈ s, (f i).Finite := fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi)
    have hEq : (⋃ i ∈ ((insert a s : Finset ι) : Set ι), f i) =
        f a ∪ (⋃ i ∈ (s : Set ι), f i) := by
      ext x
      simp
    rw [hEq, Finset.sum_insert ha]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left (ih hfin_s) _)

/-- Every element of `normalizedFactors B` lies in `primes F`. -/
private lemma mem_primes_of_mem_nf {B Q : F[X]} (hQ : Q ∈ normalizedFactors B) :
    Q ∈ primes F := by
  refine ⟨?_, irreducible_of_normalized_factor Q hQ⟩
  rw [← normalize_normalized_factor Q hQ]
  exact Polynomial.monic_normalize (irreducible_of_normalized_factor Q hQ).ne_zero

/-- For a monic irreducible `Q ∈ primes F`, `normalizedFactors Q = {Q}`. -/
private lemma nf_of_mem_primes {Q : F[X]} (hQ : Q ∈ primes F) :
    normalizedFactors Q = {Q} := by
  rw [normalizedFactors_irreducible hQ.2, hQ.1.normalize_eq_self]

/-- For `Q ∈ primes F` and nonzero `B`, `Q ^ m ∣ B` iff `m ≤ (normalizedFactors B).count Q`. -/
private lemma pow_dvd_iff_le_count_nf {Q B : F[X]} (hQ : Q ∈ primes F) (hB : B ≠ 0) (m : ℕ) :
    Q ^ m ∣ B ↔ m ≤ (normalizedFactors B).count Q := by
  have hQpow : Q ^ m ≠ 0 := pow_ne_zero m hQ.1.ne_zero
  rw [dvd_iff_normalizedFactors_le_normalizedFactors hQpow hB,
    normalizedFactors_pow, nf_of_mem_primes hQ, Multiset.nsmul_singleton, Multiset.le_iff_count]
  constructor
  · intro h
    simpa [Multiset.count_replicate_self] using h Q
  · intro hm R
    by_cases hRQ : R = Q
    · subst hRQ
      simpa [Multiset.count_replicate_self] using hm
    · simp [Multiset.count_replicate, Ne.symm hRQ]

/-- For `Q ∈ primes F` and nonzero `B`, `Q ∣ B` iff `Q ∈ normalizedFactors B`. -/
private lemma dvd_iff_mem_nf_of_mem_primes {Q B : F[X]} (hQ : Q ∈ primes F) (hB : B ≠ 0) :
    Q ∣ B ↔ Q ∈ normalizedFactors B := by
  have h := pow_dvd_iff_le_count_nf hQ hB 1
  rw [pow_one, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, Multiset.count_pos] at h
  exact h

/-- `normalizedFactors` of a product of prime powers over `s ⊆ primes F`. -/
private lemma nf_prod_pow_primes {s : Finset F[X]} (hs : ∀ Q ∈ s, Q ∈ primes F) (e : F[X] → ℕ) :
    normalizedFactors (∏ Q ∈ s, Q ^ e Q) = ∑ Q ∈ s, Multiset.replicate (e Q) Q := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert Q s hQs ih =>
    have hQ : Q ∈ primes F := hs Q (Finset.mem_insert_self Q s)
    have hs' : ∀ R ∈ s, R ∈ primes F := fun R hR ↦ hs R (Finset.mem_insert_of_mem hR)
    have h1 : Q ^ e Q ≠ 0 := pow_ne_zero _ hQ.1.ne_zero
    have h2 : (∏ R ∈ s, R ^ e R) ≠ 0 :=
      (Polynomial.monic_prod_of_monic s _ fun R hR ↦ (hs' R hR).1.pow _).ne_zero
    rw [Finset.prod_insert hQs, Finset.sum_insert hQs, normalizedFactors_mul h1 h2,
      normalizedFactors_pow, nf_of_mem_primes hQ, Multiset.nsmul_singleton, ih hs']

/-- Multiplicity of `R` in `∏ Q ∈ s, Q ^ e Q` for `s ⊆ primes F`. -/
private lemma count_nf_prod_pow_primes {s : Finset F[X]} (hs : ∀ Q ∈ s, Q ∈ primes F)
    (e : F[X] → ℕ) (R : F[X]) :
    (normalizedFactors (∏ Q ∈ s, Q ^ e Q)).count R = if R ∈ s then e R else 0 := by
  rw [nf_prod_pow_primes hs e]
  induction s using Finset.induction_on with
  | empty => simp
  | insert Q s hQs ih =>
    rw [Finset.sum_insert hQs, Multiset.count_add, ih (fun P hP ↦ hs P (Finset.mem_insert_of_mem hP))]
    by_cases hRQ : R = Q
    · subst hRQ
      simp [hQs, Multiset.count_replicate_self]
    · simp [hRQ, Ne.symm hRQ, Multiset.count_replicate]

/-- Every monic polynomial `M ∈ F[X]` factors as `M = g ^ 2 * M_til` with `g, M_til` monic,
`M_til` squarefree, and `g ^ 2 ∣ powPart M` (so `2 * g.natDegree ≤ (powPart M).natDegree`). -/
theorem exists_sq_mul_squarefree {M : F[X]} (hM : M.Monic) :
    ∃ g M_til : F[X], g.Monic ∧ M_til.Monic ∧ Squarefree M_til ∧
      M = g ^ 2 * M_til ∧ g ^ 2 ∣ powPart M ∧
      2 * g.natDegree + M_til.natDegree = M.natDegree ∧
      2 * g.natDegree ≤ (powPart M).natDegree := by
  let s := (normalizedFactors M).toFinset
  let e : F[X] → ℕ := fun Q ↦ (normalizedFactors M).count Q
  let g : F[X] := ∏ Q ∈ s, Q ^ (e Q / 2)
  let M_til : F[X] := ∏ Q ∈ s, Q ^ (e Q % 2)
  have hs_pr : ∀ Q ∈ s, Q ∈ primes F := fun Q hQ ↦
    mem_primes_of_mem_nf (Multiset.mem_toFinset.mp hQ)
  have hg : g.Monic := Polynomial.monic_prod_of_monic s _ fun Q hQ ↦ (hs_pr Q hQ).1.pow _
  have hMtil : M_til.Monic := Polynomial.monic_prod_of_monic s _ fun Q hQ ↦ (hs_pr Q hQ).1.pow _
  have hMtil_sqf : Squarefree M_til := by
    rw [squarefree_iff_nodup_normalizedFactors hMtil.ne_zero, Multiset.nodup_iff_count_le_one]
    intro R
    rw [count_nf_prod_pow_primes hs_pr (fun Q ↦ e Q % 2) R]
    split_ifs <;> omega
  have hMeq : M = g ^ 2 * M_til := by
    have hprod : M = ∏ Q ∈ s, Q ^ e Q := by
      rw [← Finset.prod_multiset_count, prod_normalizedFactors_eq hM.ne_zero, hM.normalize_eq_self]
    rw [hprod]
    simp only [g, M_til, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun Q _ ↦ ?_
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  have hg2_dvd : g ^ 2 ∣ powPart M := by
    have hpow : powPart M = ∏ Q ∈ s.filter (fun Q ↦ 2 ≤ e Q), Q ^ e Q := rfl
    have hg2 : g ^ 2 = ∏ Q ∈ s.filter (fun Q ↦ 2 ≤ e Q), Q ^ (2 * (e Q / 2)) := by
      have hpow_g : g ^ 2 = ∏ Q ∈ s, Q ^ (2 * (e Q / 2)) := by
        simp only [g, ← Finset.prod_pow]
        refine Finset.prod_congr rfl fun Q _ ↦ ?_
        rw [← pow_mul, mul_comm]
      rw [hpow_g]
      symm
      refine Finset.prod_subset (Finset.filter_subset (fun Q ↦ 2 ≤ e Q) s) fun Q hQs hnot ↦ ?_
      have hlt : e Q < 2 := by
        by_contra hge
        exact hnot (Finset.mem_filter.mpr ⟨hQs, Nat.le_of_not_lt hge⟩)
      have hdiv0 : e Q / 2 = 0 := by omega
      simp [hdiv0]
    rw [hpow, hg2]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun Q _ ↦ ?_
    exact pow_dvd_pow Q (by omega)
  have hdeg_sum : 2 * g.natDegree + M_til.natDegree = M.natDegree := by
    have h1 : M.natDegree = (g ^ 2 * M_til).natDegree := congrArg Polynomial.natDegree hMeq
    rw [h1, Polynomial.natDegree_mul (hg.pow 2).ne_zero hMtil.ne_zero, Polynomial.natDegree_pow]
  have hdeg_le : 2 * g.natDegree ≤ (powPart M).natDegree := by
    have h1 := Polynomial.natDegree_le_of_dvd hg2_dvd (powPart_monic M).ne_zero
    rwa [Polynomial.natDegree_pow] at h1
  exact ⟨g, M_til, hg, hMtil, hMtil_sqf, hMeq, hg2_dvd, hdeg_sum, hdeg_le⟩

/-- In a Euclidean domain, if `g ∣ b * v` with `g, b` nonzero, then `g` splits as `g = g₁ * g₂`
with `g₁, g₂` monic, `g₁ ∣ b`, and `g₂ ∣ v`. -/
lemma exists_monic_mul_dvd_of_dvd_mul {g b v : F[X]} (hg : g.Monic)
    (hdvd : g ∣ b * v) :
    ∃ g₁ g₂ : F[X], g₁.Monic ∧ g₂.Monic ∧ g = g₁ * g₂ ∧ g₁ ∣ b ∧ g₂ ∣ v := by
  set d := EuclideanDomain.gcd g b
  have hd_ne : d ≠ 0 := fun h0 ↦ hg.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
  set g₁ := normalize d
  have hg₁_mon : g₁.Monic := Polynomial.monic_normalize hd_ne
  have hg₁_assoc : Associated g₁ d := normalize_associated d
  have hg₁_dvd_g : g₁ ∣ g := hg₁_assoc.dvd.trans (EuclideanDomain.gcd_dvd_left g b)
  have hg₁_dvd_b : g₁ ∣ b := hg₁_assoc.dvd.trans (EuclideanDomain.gcd_dvd_right g b)
  set g₂ := g / g₁
  set b' := b / g₁
  have hg_eq : g = g₁ * g₂ := (EuclideanDomain.mul_div_cancel' hg₁_mon.ne_zero hg₁_dvd_g).symm
  have hb_eq : b = g₁ * b' := (EuclideanDomain.mul_div_cancel' hg₁_mon.ne_zero hg₁_dvd_b).symm
  have hg₂_mon : g₂.Monic := by
    have hlc : g₁.leadingCoeff * g₂.leadingCoeff = g.leadingCoeff := by
      rw [← Polynomial.leadingCoeff_mul, ← hg_eq]
    rw [hg₁_mon.leadingCoeff, one_mul, hg.leadingCoeff] at hlc
    exact hlc
  obtain ⟨u, hu⟩ := hg₁_assoc.symm
  have hcop : IsCoprime g₂ b' := by
    refine ⟨EuclideanDomain.gcdA g b * (u : F[X]), EuclideanDomain.gcdB g b * (u : F[X]),
      mul_left_cancel₀ hg₁_mon.ne_zero ?_⟩
    have hab : d = g * EuclideanDomain.gcdA g b + b * EuclideanDomain.gcdB g b :=
      EuclideanDomain.gcd_eq_gcd_ab g b
    calc g₁ * (EuclideanDomain.gcdA g b * (u : F[X]) * g₂ +
          EuclideanDomain.gcdB g b * (u : F[X]) * b')
        = (g₁ * g₂ * EuclideanDomain.gcdA g b + g₁ * b' * EuclideanDomain.gcdB g b) *
            (u : F[X]) := by ring
      _ = (g * EuclideanDomain.gcdA g b + b * EuclideanDomain.gcdB g b) * (u : F[X]) := by
          rw [← hg_eq, ← hb_eq]
      _ = d * (u : F[X]) := by rw [← hab]
      _ = g₁ := hu
      _ = g₁ * 1 := (mul_one g₁).symm
  have hdvd' : g₁ * g₂ ∣ g₁ * (b' * v) := by
    rw [← hg_eq, ← mul_assoc, ← hb_eq]
    exact hdvd
  have hg₂_dvd_bv : g₂ ∣ b' * v := (mul_dvd_mul_iff_left hg₁_mon.ne_zero).mp hdvd'
  have hg₂_dvd_v : g₂ ∣ v := hcop.dvd_of_dvd_mul_left hg₂_dvd_bv
  exact ⟨g₁, g₂, hg₁_mon, hg₂_mon, hg_eq, hg₁_dvd_b, hg₂_dvd_v⟩

/-- Two coprime polynomials `A, B` obtained by dividing by `gcd`. -/
lemma isCoprime_div_gcd {A B : F[X]} (hA : A ≠ 0) :
    IsCoprime (A / EuclideanDomain.gcd A B) (B / EuclideanDomain.gcd A B) := by
  set g := EuclideanDomain.gcd A B
  have hg : g ≠ 0 := fun h0 ↦ hA (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
  have hAeq : A = g * (A / g) :=
    (EuclideanDomain.mul_div_cancel' hg (EuclideanDomain.gcd_dvd_left A B)).symm
  have hBeq : B = g * (B / g) :=
    (EuclideanDomain.mul_div_cancel' hg (EuclideanDomain.gcd_dvd_right A B)).symm
  refine ⟨EuclideanDomain.gcdA A B, EuclideanDomain.gcdB A B, mul_left_cancel₀ hg ?_⟩
  calc g * (EuclideanDomain.gcdA A B * (A / g) + EuclideanDomain.gcdB A B * (B / g))
      = g * (A / g) * EuclideanDomain.gcdA A B + g * (B / g) * EuclideanDomain.gcdB A B := by ring
    _ = A * EuclideanDomain.gcdA A B + B * EuclideanDomain.gcdB A B := by rw [← hAeq, ← hBeq]
    _ = g := (EuclideanDomain.gcd_eq_gcd_ab A B).symm
    _ = g * 1 := (mul_one g).symm

/-- For `P ∈ primes F` and any polynomial `A`, either `P ∣ A` or `IsCoprime P A`. -/
lemma dvd_or_isCoprime_of_mem_primes {P : F[X]} (hP : P ∈ primes F) (A : F[X]) :
    P ∣ A ∨ IsCoprime P A := by
  by_cases hd : P ∣ A
  · exact Or.inl hd
  · right
    set g := EuclideanDomain.gcd P A
    have hgP : g ∣ P := EuclideanDomain.gcd_dvd_left P A
    have hgA : g ∣ A := EuclideanDomain.gcd_dvd_right P A
    obtain ⟨c, hc⟩ := hgP
    rcases hP.2.isUnit_or_isUnit hc with hgu | hcu
    · obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp hgu
      refine ⟨EuclideanDomain.gcdA P A * u, EuclideanDomain.gcdB P A * u, ?_⟩
      have hab : g = P * EuclideanDomain.gcdA P A + A * EuclideanDomain.gcdB P A :=
        EuclideanDomain.gcd_eq_gcd_ab P A
      linear_combination u * hab.symm + hu
    · exfalso
      obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hcu
      have hPg : P ∣ g := ⟨v, by rw [hc, mul_assoc, hv, mul_one]⟩
      exact hd (hPg.trans hgA)

/-- If `P ∈ primes F` and `P.natDegree > h.natDegree` (`h ≠ 0`), then `IsCoprime P h`. -/
lemma isCoprime_of_mem_primes_natDegree_gt {P h : F[X]} (hP : P ∈ primes F) (hh : h ≠ 0)
    (hgt : h.natDegree < P.natDegree) : IsCoprime P h := by
  rcases dvd_or_isCoprime_of_mem_primes hP h with hd | hcop
  · exfalso
    have hle := Polynomial.natDegree_le_of_dvd hd hh
    omega
  · exact hcop

/-- **Greedy powerful sub-divisor lemma:** if `B` is powerful with `T ≤ B.natDegree` and every
monic irreducible divisor `P ∣ B` has `P.natDegree ≤ L`, then there exists a powerful divisor
`M ∣ B` with `T ≤ M.natDegree ≤ T + 3 * L`. -/
lemma exists_powerful_dvd_of_prime_deg_le {B : F[X]} (hB : IsPowerful B)
    (T L : ℕ) (hTB : T ≤ B.natDegree)
    (hL : ∀ P ∈ primes F, P ∣ B → P.natDegree ≤ L) :
    ∃ M : F[X], IsPowerful M ∧ M ∣ B ∧ T ≤ M.natDegree ∧ M.natDegree ≤ T + 3 * L := by
  -- Every integer `e ≥ 2` is a sum of `2`s and `3`s, so `B` is a product of `P ^ 2` and `P ^ 3`
  -- factors, each powerful of degree `≤ 3 * L`.
  have hlist_pow : ∀ l : List F[X], (∀ f ∈ l, IsPowerful f) → IsPowerful l.prod := by
    intro l
    induction l with
    | nil =>
      intro _
      exact ⟨Polynomial.monic_one, fun Q hQ hd ↦ False.elim (hQ.2.not_isUnit (isUnit_of_dvd_one hd))⟩
    | cons a tl iht =>
      intro hl
      have ha : IsPowerful a := hl a (List.mem_cons_self ..)
      have htl : IsPowerful tl.prod := iht fun g hg ↦ hl g (List.mem_cons_of_mem a hg)
      rw [List.prod_cons]
      refine ⟨ha.1.mul htl.1, fun Q hQ hd ↦ ?_⟩
      rcases hQ.2.prime.dvd_or_dvd hd with h1 | h2
      · exact (ha.2 Q hQ h1).trans (dvd_mul_right _ _)
      · exact (htl.2 Q hQ h2).trans (dvd_mul_left _ _)
  have hstep : ∀ (l : List F[X]),
      (∀ f ∈ l, IsPowerful f ∧ f.natDegree ≤ 3 * L) →
      T ≤ l.prod.natDegree →
      ∃ M : F[X], IsPowerful M ∧ M ∣ l.prod ∧ T ≤ M.natDegree ∧ M.natDegree ≤ T + 3 * L := by
    intro l
    induction l with
    | nil =>
      intro _ hT0
      simp only [List.prod_nil, Polynomial.natDegree_one] at hT0
      refine ⟨1, ⟨Polynomial.monic_one, fun Q hQ hd ↦ False.elim (hQ.2.not_isUnit (isUnit_of_dvd_one hd))⟩,
        dvd_refl 1, by simpa using hT0, by simp⟩
    | cons f rest ih =>
      intro hl hTprod
      have hf : IsPowerful f ∧ f.natDegree ≤ 3 * L := hl f (List.mem_cons_self ..)
      have hrest : ∀ g ∈ rest, IsPowerful g ∧ g.natDegree ≤ 3 * L :=
        fun g hg ↦ hl g (List.mem_cons_of_mem f hg)
      have hrest_pow : IsPowerful rest.prod := hlist_pow rest fun g hg ↦ (hrest g hg).1
      by_cases hTr : T ≤ rest.prod.natDegree
      · obtain ⟨M, hMp, hMd, hMT, hMhi⟩ := ih hrest hTr
        exact ⟨M, hMp, hMd.trans (dvd_mul_left rest.prod f), hMT, hMhi⟩
      · have hdeg_mul : (f * rest.prod).natDegree = f.natDegree + rest.prod.natDegree :=
          Polynomial.natDegree_mul hf.1.1.ne_zero hrest_pow.1.ne_zero
        have hcons_pow : IsPowerful (f * rest.prod) := by
          refine ⟨hf.1.1.mul hrest_pow.1, fun Q hQ hd ↦ ?_⟩
          rcases hQ.2.prime.dvd_or_dvd hd with h1 | h2
          · exact (hf.1.2 Q hQ h1).trans (dvd_mul_right _ _)
          · exact (hrest_pow.2 Q hQ h2).trans (dvd_mul_left _ _)
        refine ⟨f * rest.prod, hcons_pow, dvd_refl _, by simpa using hTprod, ?_⟩
        omega
  -- Express `B` as a list product of `P ^ 2` and `P ^ 3` factors.
  have hpow_list : ∀ (P : F[X]) (e : ℕ), P ∈ primes F → P.natDegree ≤ L → 2 ≤ e →
      ∃ l : List F[X], l.prod = P ^ e ∧ ∀ f ∈ l, IsPowerful f ∧ f.natDegree ≤ 3 * L := by
    intro P e hP hPL he
    have hPpow : ∀ k : ℕ, 2 ≤ k → IsPowerful (P ^ k) := fun k hk ↦ by
      refine ⟨hP.1.pow k, fun Q hQ hd ↦ ?_⟩
      have hQP : Q = P := Polynomial.eq_of_monic_of_associated hQ.1 hP.1
        (hQ.2.associated_of_dvd hP.2 (hQ.2.prime.dvd_of_dvd_pow hd))
      subst hQP
      exact pow_dvd_pow Q hk
    rcases Nat.even_or_odd e with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · refine ⟨List.replicate k (P ^ 2), ?_, ?_⟩
      · rw [List.prod_replicate, ← pow_mul]
        congr 1; omega
      · intro f hf
        rcases List.mem_replicate.mp hf with ⟨_, rfl⟩
        exact ⟨hPpow 2 le_rfl, by rw [Polynomial.natDegree_pow]; omega⟩
    · have hk1 : 1 ≤ k := by omega
      refine ⟨(P ^ 3) :: List.replicate (k - 1) (P ^ 2), ?_, ?_⟩
      · rw [List.prod_cons, List.prod_replicate, ← pow_mul, ← pow_add]
        congr 1; omega
      · intro f hf
        rw [List.mem_cons] at hf
        rcases hf with rfl | hrep
        · exact ⟨hPpow 3 (by omega), by rw [Polynomial.natDegree_pow]; omega⟩
        · rcases List.mem_replicate.mp hrep with ⟨_, rfl⟩
          exact ⟨hPpow 2 le_rfl, by rw [Polynomial.natDegree_pow]; omega⟩
  -- Assemble the full list over `s = (normalizedFactors B).toFinset`.
  let s := (normalizedFactors B).toFinset
  have hBeq : B = ∏ P ∈ s, P ^ (normalizedFactors B).count P := by
    rw [← Finset.prod_multiset_count, prod_normalizedFactors_eq hB.1.ne_zero, hB.1.normalize_eq_self]
  have hs_all : ∀ P ∈ s, P ∈ primes F ∧ P.natDegree ≤ L ∧ 2 ≤ (normalizedFactors B).count P := by
    intro P hP
    have hPmem : P ∈ normalizedFactors B := Multiset.mem_toFinset.mp hP
    have hPpr : P ∈ primes F := mem_primes_of_mem_nf hPmem
    have hPdvd : P ∣ B := (dvd_iff_mem_nf_of_mem_primes hPpr hB.1.ne_zero).mpr hPmem
    exact ⟨hPpr, hL P hPpr hPdvd,
      (pow_dvd_iff_le_count_nf hPpr hB.1.ne_zero 2).mp (hB.2 P hPpr hPdvd)⟩
  have hex_list : ∀ t : Finset F[X],
      (∀ P ∈ t, P ∈ primes F ∧ P.natDegree ≤ L ∧ 2 ≤ (normalizedFactors B).count P) →
      ∃ l : List F[X], l.prod = ∏ P ∈ t, P ^ (normalizedFactors B).count P ∧
        ∀ f ∈ l, IsPowerful f ∧ f.natDegree ≤ 3 * L := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨[], by simp, by simp⟩
    | insert P t hPt ih =>
      intro ht
      obtain ⟨hPpr, hPL, he⟩ := ht P (Finset.mem_insert_self P t)
      obtain ⟨l₁, hl₁_prod, hl₁⟩ := hpow_list P _ hPpr hPL he
      obtain ⟨l₂, hl₂_prod, hl₂⟩ := ih fun Q hQ ↦ ht Q (Finset.mem_insert_of_mem hQ)
      refine ⟨l₁ ++ l₂, ?_, ?_⟩
      · rw [List.prod_append, hl₁_prod, hl₂_prod, Finset.prod_insert hPt]
      · intro f hf
        rcases List.mem_append.mp hf with h1 | h2
        · exact hl₁ f h1
        · exact hl₂ f h2
  obtain ⟨l, hl_prod, hl_all⟩ := hex_list s hs_all
  rw [← hBeq] at hl_prod
  rw [← hl_prod] at hTB ⊢
  exact hstep l hl_all hTB

section FiniteHelpers

variable [Finite F]

/-- Over a finite field of characteristic 2, every irreducible polynomial has nonzero derivative. -/
lemma derivative_ne_zero_of_mem_primes [CharP F 2] {P : F[X]} (hP : P ∈ primes F) :
    Polynomial.derivative P ≠ 0 := by
  intro h0
  have hsq : P = (polySqrt P) ^ 2 := eq_sq_of_derivative_eq_zero h0
  rw [pow_two] at hsq
  rcases hP.2.isUnit_or_isUnit hsq with hu | hu
  · have hdeg0 : (polySqrt P).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    have hP0 : P.natDegree = 0 := by
      rw [hsq, Polynomial.natDegree_mul hu.ne_zero hu.ne_zero, hdeg0]
    exact hP.2.natDegree_pos.ne' hP0
  · have hdeg0 : (polySqrt P).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    have hP0 : P.natDegree = 0 := by
      rw [hsq, Polynomial.natDegree_mul hu.ne_zero hu.ne_zero, hdeg0]
    exact hP.2.natDegree_pos.ne' hP0

/-- Over a finite field of characteristic 2, a squarefree polynomial is coprime to its derivative. -/
lemma isCoprime_derivative_of_squarefree [CharP F 2] {M : F[X]} (hM : Squarefree M) :
    IsCoprime M (Polynomial.derivative M) := by
  by_contra hnot
  set g := EuclideanDomain.gcd M (Polynomial.derivative M)
  have hg_dvd_M : g ∣ M := EuclideanDomain.gcd_dvd_left M (Polynomial.derivative M)
  have hg_dvd_dM : g ∣ Polynomial.derivative M := EuclideanDomain.gcd_dvd_right M (Polynomial.derivative M)
  have hg_not_unit : ¬ IsUnit g := by
    intro hgu
    apply hnot
    obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp hgu
    refine ⟨EuclideanDomain.gcdA M (Polynomial.derivative M) * u,
      EuclideanDomain.gcdB M (Polynomial.derivative M) * u, ?_⟩
    have hab := EuclideanDomain.gcd_eq_gcd_ab M (Polynomial.derivative M)
    linear_combination u * hab.symm + hu
  have hg_ne : g ≠ 0 := fun h0 ↦ hM.ne_zero (zero_dvd_iff.mp (h0 ▸ hg_dvd_M))
  obtain ⟨P, hP_irr, hP_dvd_g⟩ := WfDvdMonoid.exists_irreducible_factor hg_not_unit hg_ne
  set Pn := normalize P
  have hPn : Pn ∈ primes F :=
    ⟨Polynomial.monic_normalize hP_irr.ne_zero, (normalize_associated P).symm.irreducible hP_irr⟩
  have hPn_dvd_M : Pn ∣ M := (normalize_associated P).dvd.trans (hP_dvd_g.trans hg_dvd_M)
  have hPn_dvd_dM : Pn ∣ Polynomial.derivative M :=
    (normalize_associated P).dvd.trans (hP_dvd_g.trans hg_dvd_dM)
  obtain ⟨Q, rfl⟩ := hPn_dvd_M
  rw [Polynomial.derivative_mul] at hPn_dvd_dM
  have hPn_dvd_dPnQ : Pn ∣ Polynomial.derivative Pn * Q := by
    have hsub : Polynomial.derivative Pn * Q =
        (Polynomial.derivative Pn * Q + Pn * Polynomial.derivative Q) - Pn * Polynomial.derivative Q := by
      ring
    rw [hsub]
    exact dvd_sub hPn_dvd_dM (dvd_mul_right Pn _)
  rcases hPn.2.prime.dvd_or_dvd hPn_dvd_dPnQ with h1 | h2
  · have hdne := derivative_ne_zero_of_mem_primes hPn
    have hle := Polynomial.natDegree_le_of_dvd h1 hdne
    have hlt := Polynomial.natDegree_derivative_lt hPn.2.natDegree_pos.ne'
    omega
  · have hsq : Pn * Pn ∣ Pn * Q := mul_dvd_mul_left Pn h2
    exact hPn.2.not_isUnit (hM Pn hsq)

/-- If `a * b + h = c * d`, `P ∈ primes F`, `P ∣ d`, and `P ∣ wronskianSqrt d a`, then
either `P ∣ h` or `P ^ 2 ∣ d`. -/
lemma dvd_h_or_sq_dvd_d_of_dvd_d_and_dvd_wronskianSqrt [CharP F 2]
    {a b c d h P : F[X]} (heq : a * b + h = c * d) (hP : P ∈ primes F)
    (hPd : P ∣ d) (hPQ : P ∣ wronskianSqrt d a) : P ∣ h ∨ P ^ 2 ∣ d := by
  by_cases hP2 : P ^ 2 ∣ d
  · exact Or.inr hP2
  · left
    obtain ⟨d₁, rfl⟩ := hPd
    have hPd₁ : ¬ P ∣ d₁ := fun hd₁ ↦ hP2 (by rw [pow_two]; exact mul_dvd_mul_left P hd₁)
    have hPw : P ∣ wronskian (P * d₁) a := by
      have h1 : P ^ 2 ∣ (wronskianSqrt (P * d₁) a) ^ 2 := pow_dvd_pow_of_dvd hPQ 2
      rw [wronskianSqrt_sq] at h1
      exact (dvd_pow_self P (by decide : 2 ≠ 0)).trans h1
    have hmod : P ∣ Polynomial.derivative P * d₁ * a := by
      have hrew : Polynomial.derivative P * d₁ * a =
          wronskian (P * d₁) a - P * (d₁ * Polynomial.derivative a + Polynomial.derivative d₁ * a) := by
        unfold wronskian
        rw [Polynomial.derivative_mul]
        ring
      rw [hrew]
      exact dvd_sub hPw (dvd_mul_right P _)
    have hP_ndvd_dP : ¬ P ∣ Polynomial.derivative P := by
      intro hdP
      have hle := Polynomial.natDegree_le_of_dvd hdP (derivative_ne_zero_of_mem_primes hP)
      have hlt := Polynomial.natDegree_derivative_lt hP.2.natDegree_pos.ne'
      omega
    have hPa : P ∣ a := by
      rcases hP.2.prime.dvd_or_dvd hmod with h1 | h2
      · rcases hP.2.prime.dvd_or_dvd h1 with h1a | h1b
        · exact False.elim (hP_ndvd_dP h1a)
        · exact False.elim (hPd₁ h1b)
      · exact h2
    have hh : h = c * (P * d₁) - a * b := eq_sub_of_add_eq' heq
    rw [hh]
    exact dvd_sub (dvd_mul_of_dvd_right (dvd_mul_right P d₁) c) (dvd_mul_of_dvd_left hPa b)

/-- For any `(a, b, c, d)` with `a * b + h = c * d` (`h ≠ 0`, `d.Monic`) and any nonzero
divisor `M ∣ wronskianSqrt d a`, we have `EuclideanDomain.gcd M d ∣ h * powPart d`. -/
lemma gcd_dvd_h_mul_powPart_d [CharP F 2]
    {a b c d h M : F[X]} (hh : h ≠ 0) (hd : d.Monic) (heq : a * b + h = c * d)
    (hMdvd : M ∣ wronskianSqrt d a) :
    EuclideanDomain.gcd M d ∣ h * powPart d := by
  set g := EuclideanDomain.gcd M d
  have hg_ne : g ≠ 0 := fun h0 ↦ hd.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
  have hhp_ne : h * powPart d ≠ 0 := mul_ne_zero hh (powPart_monic d).ne_zero
  rw [dvd_iff_normalizedFactors_le_normalizedFactors hg_ne hhp_ne, Multiset.le_iff_count]
  intro P
  by_cases hPg : (normalizedFactors g).count P = 0
  · rw [hPg]; exact Nat.zero_le _
  · have hPmem : P ∈ normalizedFactors g := Multiset.count_pos.mp (Nat.pos_of_ne_zero hPg)
    have hPpr : P ∈ primes F := mem_primes_of_mem_nf hPmem
    have hPdvd_g : P ∣ g := (dvd_iff_mem_nf_of_mem_primes hPpr hg_ne).mpr hPmem
    have hg_le_d : (normalizedFactors g).count P ≤ (normalizedFactors d).count P := by
      have hgd : g ∣ d := EuclideanDomain.gcd_dvd_right M d
      exact (Multiset.le_iff_count.mp
        ((dvd_iff_normalizedFactors_le_normalizedFactors hg_ne hd.ne_zero).mp hgd)) P
    rw [normalizedFactors_mul hh (powPart_monic d).ne_zero, Multiset.count_add]
    by_cases h2 : 2 ≤ (normalizedFactors d).count P
    · have hcnt_pow : (normalizedFactors (powPart d)).count P = (normalizedFactors d).count P := by
        let s2 := (normalizedFactors d).toFinset.filter (fun R ↦ 2 ≤ (normalizedFactors d).count R)
        have hs2 : ∀ R ∈ s2, R ∈ primes F := fun R hR ↦
          mem_primes_of_mem_nf (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hR).1)
        have hmem_s2 : P ∈ s2 := Finset.mem_filter.mpr
          ⟨Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (by omega)), h2⟩
        change (normalizedFactors (∏ R ∈ s2, R ^ (normalizedFactors d).count R)).count P = _
        rw [count_nf_prod_pow_primes hs2 (fun R ↦ (normalizedFactors d).count R) P]
        simp [hmem_s2]
      omega
    · have hPd : P ∣ d := hPdvd_g.trans (EuclideanDomain.gcd_dvd_right M d)
      have hPQ : P ∣ wronskianSqrt d a :=
        hPdvd_g.trans ((EuclideanDomain.gcd_dvd_left M d).trans hMdvd)
      have hP2_not : ¬ P ^ 2 ∣ d := by
        rw [pow_dvd_iff_le_count_nf hPpr hd.ne_zero 2]
        exact h2
      have hPh : P ∣ h :=
        (dvd_h_or_sq_dvd_d_of_dvd_d_and_dvd_wronskianSqrt heq hPpr hPd hPQ).resolve_right hP2_not
      have h1h : 1 ≤ (normalizedFactors h).count P :=
        Multiset.count_pos.mpr ((dvd_iff_mem_nf_of_mem_primes hPpr hh).mp hPh)
      omega

omit [Finite F] in
/-- Cardinality of `{p : F[X] | p.degree < K ∧ D_mod ∣ p}` for nonzero `D_mod` is
`(Nat.card F) ^ (K - D_mod.natDegree)`. -/
lemma ncard_degreeLT_dvd {K : ℕ} {D_mod : F[X]} (hD : D_mod ≠ 0) :
    Set.ncard {p : F[X] | p.degree < (K : ℕ) ∧ D_mod ∣ p} =
      Nat.card F ^ (K - D_mod.natDegree) := by
  set S : Set F[X] := {p : F[X] | p.degree < (K : ℕ) ∧ D_mod ∣ p}
  set T : Set F[X] := {t : F[X] | t.degree < ((K - D_mod.natDegree : ℕ) : WithBot ℕ)}
  have hbij : (fun t : F[X] ↦ D_mod * t) '' T = S := by
    ext p
    simp only [Set.mem_image, T, S, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨?_, dvd_mul_right D_mod t⟩
      by_cases ht0 : t = 0
      · simp [ht0]
      · rw [Polynomial.degree_eq_natDegree ht0, Nat.cast_lt] at ht
        rw [Polynomial.degree_eq_natDegree (mul_ne_zero hD ht0),
          Polynomial.natDegree_mul hD ht0, Nat.cast_lt]
        omega
    · rintro ⟨hp_deg, ⟨t, rfl⟩⟩
      refine ⟨t, ?_, rfl⟩
      by_cases ht0 : t = 0
      · simp [ht0]
      · rw [Polynomial.degree_eq_natDegree (mul_ne_zero hD ht0),
          Polynomial.natDegree_mul hD ht0, Nat.cast_lt] at hp_deg
        rw [Polynomial.degree_eq_natDegree ht0, Nat.cast_lt]
        omega
  rw [← hbij, Set.ncard_image_of_injective T (mul_right_injective₀ hD)]
  exact ncard_degree_lt (F := F) (K - D_mod.natDegree)

/-- Cardinality of `{p : F[X] | p.degree < K ∧ D_mod ∣ p - R₀}` is at most
`(Nat.card F) ^ (K - D_mod.natDegree)`. -/
lemma ncard_degreeLT_dvd_sub_le {K : ℕ} {D_mod : F[X]} (hD : D_mod ≠ 0) (R₀ : F[X]) :
    Set.ncard {p : F[X] | p.degree < (K : ℕ) ∧ D_mod ∣ p - R₀} ≤
      Nat.card F ^ (K - D_mod.natDegree) := by
  set A : Set F[X] := {p : F[X] | p.degree < (K : ℕ) ∧ D_mod ∣ p - R₀}
  by_cases hA : A.Nonempty
  · obtain ⟨p₀, hp₀_deg, hp₀_dvd⟩ := hA
    set B : Set F[X] := {q : F[X] | q.degree < (K : ℕ) ∧ D_mod ∣ q}
    have hBfin : B.Finite := (finite_degree_lt (F := F) K).subset fun _ h ↦ h.1
    have hmaps : Set.MapsTo (fun p ↦ p - p₀) A B := by
      intro p ⟨hp_deg, hp_dvd⟩
      refine ⟨lt_of_le_of_lt (Polynomial.degree_sub_le p p₀) (max_lt hp_deg hp₀_deg), ?_⟩
      change D_mod ∣ p - p₀
      have heq : p - p₀ = (p - R₀) - (p₀ - R₀) := by ring
      rw [heq]
      exact dvd_sub hp_dvd hp₀_dvd
    have hinj : Set.InjOn (fun p ↦ p - p₀) A := fun p₁ _ p₂ _ h ↦ sub_left_inj.mp h
    exact (Set.ncard_le_ncard_of_injOn _ hmaps hinj hBfin).trans (le_of_eq (ncard_degreeLT_dvd hD))
  · rw [Set.not_nonempty_iff_eq_empty.mp hA, Set.ncard_empty]
    exact Nat.zero_le _

/-- Cardinality of `{p ∈ monicOfDegree F K | D_mod ∣ p - R₀}` is at most
`(Nat.card F) ^ (K - D_mod.natDegree)`. -/
lemma ncard_monic_dvd_sub_le {K : ℕ} {D_mod : F[X]} (hD : D_mod ≠ 0) (R₀ : F[X]) :
    Set.ncard {p ∈ monicOfDegree F K | D_mod ∣ p - R₀} ≤
      Nat.card F ^ (K - D_mod.natDegree) := by
  let A : Set F[X] := {p ∈ monicOfDegree F K | D_mod ∣ p - R₀}
  let B : Set F[X] := {q : F[X] | q.degree < (K : ℕ) ∧ D_mod ∣ q - (R₀ - Polynomial.X ^ K)}
  have hBfin : B.Finite := (finite_degree_lt (F := F) K).subset fun _ h ↦ h.1
  have hmaps : Set.MapsTo (fun p ↦ p - Polynomial.X ^ K) A B := by
    intro p ⟨hp, hdvd⟩
    refine ⟨?_, ?_⟩
    · have hdeg_p : p.degree = (K : ℕ) := by
        rw [Polynomial.degree_eq_natDegree hp.1.ne_zero, hp.2]
      have hdeg_X : (Polynomial.X ^ K : F[X]).degree = (K : ℕ) := Polynomial.degree_X_pow K
      rw [← hdeg_p]
      exact Polynomial.degree_sub_lt_left (hdeg_p.trans hdeg_X.symm) hp.1.ne_zero
        (by rw [hp.1.leadingCoeff, (Polynomial.monic_X_pow K).leadingCoeff])
    · have heq : (p - Polynomial.X ^ K) - (R₀ - Polynomial.X ^ K) = p - R₀ := by ring
      rw [heq]
      exact hdvd
  have hinj : Set.InjOn (fun p ↦ p - Polynomial.X ^ K) A := fun p₁ _ p₂ _ h ↦ sub_left_inj.mp h
  exact (Set.ncard_le_ncard_of_injOn _ hmaps hinj hBfin).trans
    (ncard_degreeLT_dvd_sub_le hD (R₀ - Polynomial.X ^ K))

omit [Finite F] in
/-- Cardinality of `{p ∈ monicOfDegree F K | D_mod ∣ p}` is `0` when `K < D_mod.natDegree`,
and at most `(Nat.card F) ^ (K - D_mod.natDegree)` always. -/
lemma ncard_monic_dvd_eq_zero_of_lt {K : ℕ} {D_mod : F[X]} (hK : K < D_mod.natDegree) :
    Set.ncard {p ∈ monicOfDegree F K | D_mod ∣ p} = 0 := by
  have hempty : {p ∈ monicOfDegree F K | D_mod ∣ p} = ∅ := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hp hdvd
    have hle := Polynomial.natDegree_le_of_dvd hdvd hp.1.ne_zero
    rw [hp.2] at hle
    omega
  rw [hempty, Set.ncard_empty]

lemma ncard_monic_dvd_le {K : ℕ} {D_mod : F[X]} (hD : D_mod ≠ 0) :
    Set.ncard {p ∈ monicOfDegree F K | D_mod ∣ p} ≤ Nat.card F ^ (K - D_mod.natDegree) := by
  have h := ncard_monic_dvd_sub_le (F := F) (K := K) hD 0
  simpa using h

/-- The number of monic primes of degree `ℓ` is at most `(Nat.card F) ^ ℓ`. -/
lemma ncard_primes_of_degree_le (ℓ : ℕ) :
    Set.ncard {P : F[X] | P ∈ primes F ∧ P.natDegree = ℓ} ≤ Nat.card F ^ ℓ := by
  have hsub : {P : F[X] | P ∈ primes F ∧ P.natDegree = ℓ} ⊆ monicOfDegree F ℓ :=
    fun _ hP ↦ ⟨hP.1.1, hP.2⟩
  exact (Set.ncard_le_ncard hsub (monicOfDegree_finite ℓ)).trans
    (le_of_eq (ncard_monicOfDegree (F := F) ℓ))

/-- **Universal Ensemble-A residue-class bound:** for squarefree monic `M ∈ monicOfDegree F dM`
with `dM ≤ N`, nonzero modulus `D_mod`, and any target `R₀ : F[X]`,
`Set.ncard {f ∈ monicOfDegree F N | D_mod ∣ wronskianSqrt M f - R₀} ≤ |F| ^ (N - min D_mod.natDegree ((N + dM) / 2))`. -/
theorem ncard_monic_wronskianSqrt_dvd_sub_le [CharP F 2]
    {dM N : ℕ} {M : F[X]} (hM : M ∈ monicOfDegree F dM) (hM_sqf : Squarefree M)
    (hN : dM ≤ N) {D_mod : F[X]} (hD : D_mod ≠ 0) (R₀ : F[X]) :
    Set.ncard {f ∈ monicOfDegree F N | D_mod ∣ wronskianSqrt M f - R₀} ≤
      Nat.card F ^ (N - min D_mod.natDegree ((N + dM) / 2)) := by
  set K : ℕ := (N + dM) / 2
  have hKN : K ≤ N := by omega
  let S : Set F[X] := {f ∈ monicOfDegree F N | D_mod ∣ wronskianSqrt M f - R₀}
  rcases Nat.even_or_odd (N - dM) with heven | hodd
  · -- Even parity: image lies in `degreeLT F K`, uniform fiber size `|F| ^ (N - K)`.
    let Qset : Set F[X] := {Q : F[X] | Q.degree < (K : ℕ) ∧ D_mod ∣ Q - R₀}
    have hQfin : Qset.Finite := (finite_degree_lt (F := F) K).subset fun _ h ↦ h.1
    let Qfin : Finset F[X] := hQfin.toFinset
    have hcover : S ⊆ ⋃ Q ∈ (Qfin : Set F[X]), {f ∈ monicOfDegree F N | wronskianSqrt M f = Q} := by
      intro f ⟨hf, hdvd⟩
      have hQdeg := wronskianSqrt_degree_lt_of_even hM hf hN heven
      have hQmem : wronskianSqrt M f ∈ Qfin := hQfin.mem_toFinset.mpr ⟨hQdeg, hdvd⟩
      exact Set.mem_iUnion₂.mpr ⟨wronskianSqrt M f, hQmem, hf, rfl⟩
    have hfib_fin : ∀ Q ∈ Qfin, ({f ∈ monicOfDegree F N | wronskianSqrt M f = Q}).Finite :=
      fun _ _ ↦ (monicOfDegree_finite N).subset fun _ h ↦ h.1
    have hUfin : (⋃ Q ∈ (Qfin : Set F[X]), {f ∈ monicOfDegree F N | wronskianSqrt M f = Q}).Finite :=
      Qfin.finite_toSet.biUnion hfib_fin
    have hdiv_eq : (N - dM) / 2 = N - K := by
      obtain ⟨r, hr⟩ := heven
      omega
    calc Set.ncard S
        ≤ Set.ncard (⋃ Q ∈ (Qfin : Set F[X]), {f ∈ monicOfDegree F N | wronskianSqrt M f = Q}) :=
          Set.ncard_le_ncard hcover hUfin
      _ ≤ ∑ Q ∈ Qfin, Set.ncard {f ∈ monicOfDegree F N | wronskianSqrt M f = Q} :=
          ncard_biUnion_finset_le' Qfin _ hfib_fin
      _ = ∑ Q ∈ Qfin, Nat.card F ^ (N - K) := by
          refine Finset.sum_congr rfl fun Q hQ ↦ ?_
          have hQdeg : Q.degree < (K : ℕ) := (hQfin.mem_toFinset.mp hQ).1
          rw [ncard_fiber_wronskianSqrt_even hM hM_sqf hN heven hQdeg, hdiv_eq]
      _ = Qfin.card * Nat.card F ^ (N - K) := by simp
      _ = Set.ncard Qset * Nat.card F ^ (N - K) := by rw [← Set.ncard_coe_finset, hQfin.coe_toFinset]
      _ ≤ Nat.card F ^ (K - D_mod.natDegree) * Nat.card F ^ (N - K) :=
          Nat.mul_le_mul_right _ (ncard_degreeLT_dvd_sub_le hD R₀)
      _ = Nat.card F ^ ((K - D_mod.natDegree) + (N - K)) := (pow_add _ _ _).symm
      _ = Nat.card F ^ (N - min D_mod.natDegree K) := by congr 1; omega
  · -- Odd parity: image lies in `monicOfDegree F K`, uniform fiber size `|F| ^ (N - K)`.
    have hKeq : (N + dM - 1) / 2 = K := by
      obtain ⟨r, hr⟩ := hodd
      omega
    have hdiv_eq : (N - dM + 1) / 2 = N - K := by
      obtain ⟨r, hr⟩ := hodd
      omega
    let Qset : Set F[X] := {Q ∈ monicOfDegree F K | D_mod ∣ Q - R₀}
    have hQfin : Qset.Finite := (monicOfDegree_finite K).subset fun _ h ↦ h.1
    let Qfin : Finset F[X] := hQfin.toFinset
    have hcover : S ⊆ ⋃ Q ∈ (Qfin : Set F[X]), {f ∈ monicOfDegree F N | wronskianSqrt M f = Q} := by
      intro f ⟨hf, hdvd⟩
      have hQmon := wronskianSqrt_mem_monicOfDegree_of_odd hM hf hN hodd
      rw [hKeq] at hQmon
      have hQmem : wronskianSqrt M f ∈ Qfin := hQfin.mem_toFinset.mpr ⟨hQmon, hdvd⟩
      exact Set.mem_iUnion₂.mpr ⟨wronskianSqrt M f, hQmem, hf, rfl⟩
    have hfib_fin : ∀ Q ∈ Qfin, ({f ∈ monicOfDegree F N | wronskianSqrt M f = Q}).Finite :=
      fun _ _ ↦ (monicOfDegree_finite N).subset fun _ h ↦ h.1
    have hUfin : (⋃ Q ∈ (Qfin : Set F[X]), {f ∈ monicOfDegree F N | wronskianSqrt M f = Q}).Finite :=
      Qfin.finite_toSet.biUnion hfib_fin
    calc Set.ncard S
        ≤ Set.ncard (⋃ Q ∈ (Qfin : Set F[X]), {f ∈ monicOfDegree F N | wronskianSqrt M f = Q}) :=
          Set.ncard_le_ncard hcover hUfin
      _ ≤ ∑ Q ∈ Qfin, Set.ncard {f ∈ monicOfDegree F N | wronskianSqrt M f = Q} :=
          ncard_biUnion_finset_le' Qfin _ hfib_fin
      _ = ∑ Q ∈ Qfin, Nat.card F ^ (N - K) := by
          refine Finset.sum_congr rfl fun Q hQ ↦ ?_
          have hQmon : Q ∈ monicOfDegree F ((N + dM - 1) / 2) := by
            rw [hKeq]
            exact (hQfin.mem_toFinset.mp hQ).1
          rw [ncard_fiber_wronskianSqrt_odd hM hM_sqf hN hodd hQmon, hdiv_eq]
      _ = Qfin.card * Nat.card F ^ (N - K) := by simp
      _ = Set.ncard Qset * Nat.card F ^ (N - K) := by rw [← Set.ncard_coe_finset, hQfin.coe_toFinset]
      _ ≤ Nat.card F ^ (K - D_mod.natDegree) * Nat.card F ^ (N - K) :=
          Nat.mul_le_mul_right _ (ncard_monic_dvd_sub_le hD R₀)
      _ = Nat.card F ^ ((K - D_mod.natDegree) + (N - K)) := (pow_add _ _ _).symm
      _ = Nat.card F ^ (N - min D_mod.natDegree K) := by congr 1; omega

/-- Nonzero-`Q` divisibility corollary of `ncard_monic_wronskianSqrt_dvd_sub_le`:
for squarefree monic `M ∈ monicOfDegree F dM` (`dM ≤ N`) and nonzero `D_mod`,
if `wronskianSqrt M f ≠ 0` and `D_mod ∣ wronskianSqrt M f`, then `D_mod.natDegree ≤ (N + dM) / 2`,
and the number of such `f ∈ monicOfDegree F N` is at most `(Nat.card F) ^ (N - D_mod.natDegree)`
(and `0` when `(N + dM) / 2 < D_mod.natDegree`). -/
theorem ncard_monic_wronskianSqrt_dvd_ne_zero_le [CharP F 2]
    {dM N : ℕ} {M : F[X]} (hM : M ∈ monicOfDegree F dM) (hM_sqf : Squarefree M)
    (hN : dM ≤ N) {D_mod : F[X]} (hD : D_mod ≠ 0) :
    Set.ncard {f ∈ monicOfDegree F N | wronskianSqrt M f ≠ 0 ∧ D_mod ∣ wronskianSqrt M f} ≤
      if (N + dM) / 2 < D_mod.natDegree then 0 else Nat.card F ^ (N - D_mod.natDegree) := by
  split_ifs with hgt
  · have hempty : {f ∈ monicOfDegree F N | wronskianSqrt M f ≠ 0 ∧ D_mod ∣ wronskianSqrt M f} = ∅ := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hf hne hdvd
      have hle_deg : (wronskianSqrt M f).natDegree ≤ (N + dM) / 2 := by
        rcases Nat.even_or_odd (N - dM) with heven | hodd
        · have hlt := wronskianSqrt_degree_lt_of_even hM hf hN heven
          rw [Polynomial.degree_eq_natDegree hne, Nat.cast_lt] at hlt
          omega
        · have hmon := wronskianSqrt_mem_monicOfDegree_of_odd hM hf hN hodd
          rw [hmon.2]
          omega
      have hle_D := Polynomial.natDegree_le_of_dvd hdvd hne
      omega
    rw [hempty, Set.ncard_empty]
  · have hle : D_mod.natDegree ≤ (N + dM) / 2 := Nat.le_of_not_lt hgt
    have hsub : {f ∈ monicOfDegree F N | wronskianSqrt M f ≠ 0 ∧ D_mod ∣ wronskianSqrt M f} ⊆
        {f ∈ monicOfDegree F N | D_mod ∣ wronskianSqrt M f - 0} :=
      fun _ hf ↦ ⟨hf.1, by simpa using hf.2.2⟩
    have hfin : ({f ∈ monicOfDegree F N | D_mod ∣ wronskianSqrt M f - 0}).Finite :=
      (monicOfDegree_finite N).subset fun _ h ↦ h.1
    have hbound := ncard_monic_wronskianSqrt_dvd_sub_le hM hM_sqf hN hD 0
    rw [min_eq_left hle] at hbound
    exact (Set.ncard_le_ncard hsub hfin).trans hbound

end FiniteHelpers

end Helpers

/-! ## §1. Sum 2 exact `r`-summation powerful-part measure (`η₂ = 0`) -/

section Sum2Measure

variable {F : Type*} [Field F] [Fintype F]

/-- **Sum 2 odd `d_c` powerful-part measure:**
for `4 ≤ |F|` and any `K_c, r : ℕ`,
`#{Q ∈ monicOfDegree F K_c | (powPart Q).natDegree = r} ≤ 4 * |F| ^ (K_c - r / 2)`. -/
theorem ncard_sum2_odd_powPart_eq_le (hq : 4 ≤ Fintype.card F) (K_c r : ℕ) :
    (Set.ncard {Q ∈ monicOfDegree F K_c | (powPart Q).natDegree = r} : ℝ) ≤
      4 * (Fintype.card F : ℝ) ^ ((K_c : ℝ) - (r : ℝ) / 2) := by
  have hq' : 4 ≤ Nat.card F := by rwa [Nat.card_eq_fintype_card]
  have hsub : {Q ∈ monicOfDegree F K_c | (powPart Q).natDegree = r} ⊆
      {Q : F[X] | Q ∈ monicOfDegree F K_c ∧ r ≤ (powPart Q).natDegree} :=
    fun _ hQ ↦ ⟨hQ.1, hQ.2.ge⟩
  have hfin : ({Q : F[X] | Q ∈ monicOfDegree F K_c ∧ r ≤ (powPart Q).natDegree}).Finite :=
    (monicOfDegree_finite K_c).subset fun _ h ↦ h.1
  have hle : (Set.ncard {Q ∈ monicOfDegree F K_c | (powPart Q).natDegree = r} : ℝ) ≤
      (Set.ncard {Q : F[X] | Q ∈ monicOfDegree F K_c ∧ r ≤ (powPart Q).natDegree} : ℝ) := by
    exact_mod_cast Set.ncard_le_ncard hsub hfin
  have hbound := ncard_monic_powPart_ge_le (F := F) hq' K_c r
  rw [Nat.card_eq_fintype_card] at hbound
  exact hle.trans hbound

/-- **Sum 2 even `d_c` Route (a) powerful-part measure:**
for `4 ≤ |F|` and any `K_c, r : ℕ`,
`#{Q ∈ monicOfDegree F K_c | Q.eval 0 ≠ 0 ∧ (powPart Q).natDegree = r} ≤ 4 * |F| ^ (K_c - r / 2)`. -/
theorem ncard_sum2_even_routeA_powPart_eq_le (hq : 4 ≤ Fintype.card F) (K_c r : ℕ) :
    (Set.ncard {Q ∈ monicOfDegree F K_c | Q.eval 0 ≠ 0 ∧ (powPart Q).natDegree = r} : ℝ) ≤
      4 * (Fintype.card F : ℝ) ^ ((K_c : ℝ) - (r : ℝ) / 2) := by
  have hsub : {Q ∈ monicOfDegree F K_c | Q.eval 0 ≠ 0 ∧ (powPart Q).natDegree = r} ⊆
      {Q ∈ monicOfDegree F K_c | (powPart Q).natDegree = r} :=
    fun _ hQ ↦ ⟨hQ.1, hQ.2.2⟩
  have hfin : ({Q ∈ monicOfDegree F K_c | (powPart Q).natDegree = r}).Finite :=
    (monicOfDegree_finite K_c).subset fun _ h ↦ h.1
  have hle : (Set.ncard {Q ∈ monicOfDegree F K_c | Q.eval 0 ≠ 0 ∧ (powPart Q).natDegree = r} : ℝ) ≤
      (Set.ncard {Q ∈ monicOfDegree F K_c | (powPart Q).natDegree = r} : ℝ) := by
    exact_mod_cast Set.ncard_le_ncard hsub hfin
  exact hle.trans (ncard_sum2_odd_powPart_eq_le hq K_c r)

/-- Explicit `(c₀ : Fˣ, Q₁ ∈ monicOfDegree F (K_c - 1))` parametrization of Route (a):
for `K_c ≥ 1`, `(c₀, Q₁) ↦ C c₀ + X * Q₁` embeds into `{Q ∈ monicOfDegree F K_c | Q.eval 0 ≠ 0}`,
yielding the exact same powerful-part bound. -/
theorem ncard_sum2_even_routeA_pairs_powPart_eq_le (hq : 4 ≤ Fintype.card F)
    {K_c : ℕ} (hK : 1 ≤ K_c) (r : ℕ) :
    (Set.ncard {p : Fˣ × F[X] | p.2 ∈ monicOfDegree F (K_c - 1) ∧
        (powPart (Polynomial.C (p.1 : F) + Polynomial.X * p.2)).natDegree = r} : ℝ) ≤
      4 * (Fintype.card F : ℝ) ^ ((K_c : ℝ) - (r : ℝ) / 2) := by
  let A : Set (Fˣ × F[X]) :=
    {p | p.2 ∈ monicOfDegree F (K_c - 1) ∧
      (powPart (Polynomial.C (p.1 : F) + Polynomial.X * p.2)).natDegree = r}
  let B : Set F[X] := {Q ∈ monicOfDegree F K_c | Q.eval 0 ≠ 0 ∧ (powPart Q).natDegree = r}
  let φ : Fˣ × F[X] → F[X] := fun p ↦ Polynomial.C (p.1 : F) + Polynomial.X * p.2
  have hBfin : B.Finite := (monicOfDegree_finite K_c).subset fun _ h ↦ h.1
  have hmaps : Set.MapsTo φ A B := by
    rintro ⟨c₀, Q₁⟩ ⟨hQ₁, hr⟩
    have hXQ_mon : (Polynomial.X * Q₁).Monic := Polynomial.monic_X.mul hQ₁.1
    have hXQ_deg : (Polynomial.X * Q₁).natDegree = K_c := by
      rw [Polynomial.natDegree_X_mul hQ₁.1.ne_zero, hQ₁.2]
      omega
    have hC_lt : (Polynomial.C (c₀ : F)).degree < (Polynomial.X * Q₁).degree := by
      rw [Polynomial.degree_eq_natDegree hXQ_mon.ne_zero, hXQ_deg,
        Polynomial.degree_C c₀.ne_zero]
      exact WithBot.coe_lt_coe.mpr (show 0 < K_c by omega)
    have hmon : (Polynomial.C (c₀ : F) + Polynomial.X * Q₁).Monic := by
      rw [add_comm]
      exact hXQ_mon.add_of_left hC_lt
    have hdeg : (Polynomial.C (c₀ : F) + Polynomial.X * Q₁).natDegree = K_c := by
      have h1 : (Polynomial.C (c₀ : F) + Polynomial.X * Q₁).degree = (K_c : WithBot ℕ) := by
        rw [add_comm, Polynomial.degree_add_eq_left_of_degree_lt hC_lt,
          Polynomial.degree_eq_natDegree hXQ_mon.ne_zero, hXQ_deg]
      have h2 : ((Polynomial.C (c₀ : F) + Polynomial.X * Q₁).natDegree : WithBot ℕ) = K_c := by
        rwa [← Polynomial.degree_eq_natDegree hmon.ne_zero]
      exact WithBot.coe_injective h2
    refine ⟨⟨hmon, hdeg⟩, ?_, hr⟩
    simp [φ]
  have hinj : Set.InjOn φ A := by
    rintro ⟨c₁, Q₁⟩ _ ⟨c₂, Q₂⟩ _ h
    have hc : (c₁ : F) = (c₂ : F) := by
      have hev := congrArg (Polynomial.eval 0) h
      simpa [φ] using hev
    have hc_eq : c₁ = c₂ := Units.ext hc
    subst hc_eq
    have hmul : Polynomial.X * Q₁ = Polynomial.X * Q₂ := add_left_cancel h
    have hQ : Q₁ = Q₂ := mul_left_cancel₀ Polynomial.X_ne_zero hmul
    subst hQ
    rfl
  have hle : (Set.ncard A : ℝ) ≤ (Set.ncard B : ℝ) := by
    exact_mod_cast Set.ncard_le_ncard_of_injOn φ hmaps hinj hBfin
  exact hle.trans (ncard_sum2_even_routeA_powPart_eq_le hq K_c r)

end Sum2Measure

/-! ## §2. Sum 3 quadruples, core counting definitions, and base estimates -/

section Sum3Base

/-- The set of coprime Sum 3 quadruples `(a, b, c, d)` with `a * b + h = c * d`, `IsCoprime b d`,
`a ∈ M_{n - d_b}`, `b ∈ M_{d_b}`, `c ∈ M_{n - d_d}`, `d ∈ M_{d_d}`. -/
def sum3Quads (F : Type*) [Field F] (h : F[X]) (n d_b d_d : ℕ) :
    Set (F[X] × F[X] × F[X] × F[X]) :=
  {q | q.1 ∈ monicOfDegree F (n - d_b) ∧ q.2.1 ∈ monicOfDegree F d_b ∧
       q.2.2.1 ∈ monicOfDegree F (n - d_d) ∧ q.2.2.2 ∈ monicOfDegree F d_d ∧
       q.1 * q.2.1 + h = q.2.2.1 * q.2.2.2 ∧ IsCoprime q.2.1 q.2.2.2}

variable {F : Type*} [Field F] [Fintype F]

lemma sum3Quads_finite (h : F[X]) (n d_b d_d : ℕ) : (sum3Quads F h n d_b d_d).Finite := by
  have hsub : sum3Quads F h n d_b d_d ⊆
      monicOfDegree F (n - d_b) ×ˢ monicOfDegree F d_b ×ˢ
        monicOfDegree F (n - d_d) ×ˢ monicOfDegree F d_d := by
    rintro ⟨a, b, c, d⟩ ⟨ha, hb, hc, hd, _, _⟩
    exact ⟨ha, hb, hc, hd⟩
  exact ((monicOfDegree_finite _).prod ((monicOfDegree_finite _).prod
    ((monicOfDegree_finite _).prod (monicOfDegree_finite _)))).subset hsub

/-- Count of Sum 3 quadruples with `P ^ 2 ∣ wronskianSqrt d a`. -/
noncomputable def N_P2 [CharP F 2] (h : F[X]) (n d_b d_d : ℕ) (P : F[X]) : ℕ :=
  Set.ncard {q ∈ sum3Quads F h n d_b d_d | P ^ 2 ∣ wronskianSqrt q.2.2.2 q.1}

/-- Core coprime count of Sum 3 quadruples with `IsCoprime P (b * d)` and `P ^ 2 ∣ wronskianSqrt d a`. -/
noncomputable def N_P2_coprime [CharP F 2] (h : F[X]) (n d_b d_d : ℕ) (P : F[X]) : ℕ :=
  Set.ncard {q ∈ sum3Quads F h n d_b d_d |
    IsCoprime P (q.2.1 * q.2.2.2) ∧ P ^ 2 ∣ wronskianSqrt q.2.2.2 q.1}

/-- Nonzero-`Q₁` core coprime count of Sum 3 quadruples with `IsCoprime P (b * d)`,
`wronskianSqrt d a ≠ 0`, and `P ^ 2 ∣ wronskianSqrt d a`. -/
noncomputable def N_P2_coprime_ne_zero [CharP F 2] (h : F[X]) (n d_b d_d : ℕ) (P : F[X]) : ℕ :=
  Set.ncard {q ∈ sum3Quads F h n d_b d_d |
    IsCoprime P (q.2.1 * q.2.2.2) ∧ wronskianSqrt q.2.2.2 q.1 ≠ 0 ∧
      P ^ 2 ∣ wronskianSqrt q.2.2.2 q.1}

/-- Finite set of monic primes `P ∈ primes F` of degree `ℓ` coprime to `h`. -/
noncomputable def primesOfDegCoprime (F : Type*) [Field F] [Fintype F] (h : F[X]) (ℓ : ℕ) :
    Finset F[X] :=
  ((monicOfDegree_finite (F := F) ℓ).subset fun _ hP ↦ ⟨hP.1.1, hP.2.1⟩ :
    ({P : F[X] | P ∈ primes F ∧ P.natDegree = ℓ ∧ IsCoprime P h}).Finite).toFinset

lemma mem_primesOfDegCoprime {h : F[X]} {ℓ : ℕ} {P : F[X]} :
    P ∈ primesOfDegCoprime F h ℓ ↔ P ∈ primes F ∧ P.natDegree = ℓ ∧ IsCoprime P h := by
  simp only [primesOfDegCoprime, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

lemma card_primesOfDegCoprime_le (h : F[X]) (ℓ : ℕ) :
    (primesOfDegCoprime F h ℓ).card ≤ Fintype.card F ^ ℓ := by
  have hsub : (primesOfDegCoprime F h ℓ : Set F[X]) ⊆ monicOfDegree F ℓ := by
    intro P hP
    rw [Finset.mem_coe, mem_primesOfDegCoprime] at hP
    exact ⟨hP.1.1, hP.2.1⟩
  have h1 := Set.ncard_le_ncard hsub (monicOfDegree_finite ℓ)
  rw [Set.ncard_coe_finset, ncard_monicOfDegree, Nat.card_eq_fintype_card] at h1
  exact h1

/-- Sum of `N_P2_coprime P` over all monic primes `P` of degree `ℓ` coprime to `h`. -/
noncomputable def sumN_P2 [CharP F 2] (h : F[X]) (n d_b d_d ℓ : ℕ) : ℝ :=
  ∑ P ∈ primesOfDegCoprime F h ℓ, (N_P2_coprime h n d_b d_d P : ℝ)

/-- Sum of `N_P2_coprime_ne_zero P` over all monic primes `P` of degree `ℓ` coprime to `h`. -/
noncomputable def sumN_P2_ne_zero [CharP F 2] (h : F[X]) (n d_b d_d ℓ : ℕ) : ℝ :=
  ∑ P ∈ primesOfDegCoprime F h ℓ, (N_P2_coprime_ne_zero h n d_b d_d P : ℝ)

/-- For fixed `(b, d)` with `b ∈ M_{d_b}`, `d ∈ M_{d_d}`, `IsCoprime b d`, and `d_b + d_d < n`,
there are at most `|F| ^ (n - d_b - d_d)` pairs `(a, c)` with `(a, b, c, d) ∈ sum3Quads`. -/
lemma ncard_sum3_fixed_bd_le {h : F[X]} {n d_b d_d : ℕ}
    {b d : F[X]} (hd : d ∈ monicOfDegree F d_d)
    (hcop : IsCoprime b d) :
    Set.ncard {ac : F[X] × F[X] | (ac.1, b, ac.2, d) ∈ sum3Quads F h n d_b d_d} ≤
      Fintype.card F ^ (n - d_b - d_d) := by
  set S : Set (F[X] × F[X]) := {ac | (ac.1, b, ac.2, d) ∈ sum3Quads F h n d_b d_d}
  by_cases hS : S.Nonempty
  · obtain ⟨⟨a₀, c₀⟩, ha₀, _, hc₀, _, heq₀, _⟩ := hS
    let T : Set F[X] := {u : F[X] | u.degree < ((n - d_b - d_d : ℕ) : WithBot ℕ)}
    let φ : F[X] × F[X] → F[X] := fun ac ↦ (ac.1 - a₀) / d
    have hd_dvd : ∀ ac ∈ S, d ∣ ac.1 - a₀ := by
      rintro ⟨a, c⟩ ⟨_, _, _, _, heq, _⟩
      have hmul : (a - a₀) * b = (c - c₀) * d := by linear_combination heq - heq₀
      have hdb : d ∣ (a - a₀) * b := ⟨c - c₀, by rw [hmul, mul_comm]⟩
      exact hcop.symm.dvd_of_dvd_mul_right hdb
    have hmaps : Set.MapsTo φ S T := by
      rintro ⟨a, c⟩ hac
      have hmul : d * φ (a, c) = a - a₀ :=
        EuclideanDomain.mul_div_cancel' hd.1.ne_zero (hd_dvd (a, c) hac)
      by_cases hu0 : φ (a, c) = 0
      · simp [T, hu0]
      · have hdeg_sub : (a - a₀).degree < ((n - d_b : ℕ) : WithBot ℕ) := by
          have ha := hac.1
          have hdeg_a : a.degree = ((n - d_b : ℕ) : WithBot ℕ) := by
            rw [Polynomial.degree_eq_natDegree ha.1.ne_zero, ha.2]
          have hdeg_a0 : a₀.degree = ((n - d_b : ℕ) : WithBot ℕ) := by
            rw [Polynomial.degree_eq_natDegree ha₀.1.ne_zero, ha₀.2]
          rw [← hdeg_a]
          exact Polynomial.degree_sub_lt_left (hdeg_a.trans hdeg_a0.symm) ha.1.ne_zero
            (by rw [ha.1.leadingCoeff, ha₀.1.leadingCoeff])
        have hne_sub : a - a₀ ≠ 0 := by
          rw [← hmul]; exact mul_ne_zero hd.1.ne_zero hu0
        rw [Polynomial.degree_eq_natDegree hne_sub, Nat.cast_lt, ← hmul,
          Polynomial.natDegree_mul hd.1.ne_zero hu0, hd.2] at hdeg_sub
        rw [Set.mem_ofPred_eq, Polynomial.degree_eq_natDegree hu0, Nat.cast_lt]
        omega
    have hinj : Set.InjOn φ S := by
      rintro ⟨a₁, c₁⟩ h₁ ⟨a₂, c₂⟩ h₂ hφ
      have ha1 : a₁ - a₀ = d * φ (a₁, c₁) :=
        (EuclideanDomain.mul_div_cancel' hd.1.ne_zero (hd_dvd _ h₁)).symm
      have ha2 : a₂ - a₀ = d * φ (a₂, c₂) :=
        (EuclideanDomain.mul_div_cancel' hd.1.ne_zero (hd_dvd _ h₂)).symm
      have haeq : a₁ = a₂ := sub_left_inj.mp (by rw [ha1, ha2, hφ])
      subst haeq
      have hceq : c₁ = c₂ := mul_right_cancel₀ hd.1.ne_zero (by
        have e1 := h₁.2.2.2.2.1
        have e2 := h₂.2.2.2.2.1
        rw [← e1, ← e2])
      subst hceq
      rfl
    have hTfin : T.Finite := finite_degree_lt (F := F) (n - d_b - d_d)
    calc Set.ncard S
        ≤ Set.ncard T := Set.ncard_le_ncard_of_injOn φ hmaps hinj hTfin
      _ = Nat.card F ^ (n - d_b - d_d) := ncard_degree_lt (F := F) (n - d_b - d_d)
      _ = Fintype.card F ^ (n - d_b - d_d) := by rw [Nat.card_eq_fintype_card]
  · rw [Set.not_nonempty_iff_eq_empty.mp hS, Set.ncard_empty]
    exact Nat.zero_le _

/-- Total size of `sum3Quads F h n d_b d_d` is at most `|F| ^ n` whenever `d_b + d_d ≤ n`. -/
lemma ncard_sum3Quads_le {h : F[X]} {n d_b d_d : ℕ} (hsum : d_b + d_d ≤ n) :
    Set.ncard (sum3Quads F h n d_b d_d) ≤ Fintype.card F ^ n := by
  let Bfin : Finset F[X] := (monicOfDegree_finite (F := F) d_b).toFinset
  let Dfin : Finset F[X] := (monicOfDegree_finite (F := F) d_d).toFinset
  let BD : Finset (F[X] × F[X]) := Bfin ×ˢ Dfin
  let fiber : F[X] × F[X] → Set (F[X] × F[X] × F[X] × F[X]) := fun bd ↦
    {q ∈ sum3Quads F h n d_b d_d | q.2.1 = bd.1 ∧ q.2.2.2 = bd.2}
  have hcover : sum3Quads F h n d_b d_d ⊆ ⋃ bd ∈ (BD : Set (F[X] × F[X])), fiber bd := by
    rintro ⟨a, b, c, d⟩ hq
    refine Set.mem_iUnion₂.mpr ⟨(b, d), ?_, hq, rfl, rfl⟩
    simp [BD, Bfin, Dfin, hq.2.1, hq.2.2.2.1]
  have hff : ∀ bd ∈ BD, (fiber bd).Finite :=
    fun _ _ ↦ (sum3Quads_finite h n d_b d_d).subset fun _ h ↦ h.1
  have hUfin : (⋃ bd ∈ (BD : Set (F[X] × F[X])), fiber bd).Finite :=
    BD.finite_toSet.biUnion hff
  calc Set.ncard (sum3Quads F h n d_b d_d)
      ≤ Set.ncard (⋃ bd ∈ (BD : Set (F[X] × F[X])), fiber bd) := Set.ncard_le_ncard hcover hUfin
    _ ≤ ∑ bd ∈ BD, Set.ncard (fiber bd) := ncard_biUnion_finset_le' BD fiber hff
    _ ≤ ∑ _bd ∈ BD, Fintype.card F ^ (n - d_b - d_d) := by
        refine Finset.sum_le_sum fun ⟨b, d⟩ hbd ↦ ?_
        by_cases hcop : IsCoprime b d
        · have hb : b ∈ monicOfDegree F d_b := by
            simpa [BD, Bfin, Dfin] using (Finset.mem_product.mp hbd).1
          have hd : d ∈ monicOfDegree F d_d := by
            simpa [BD, Bfin, Dfin] using (Finset.mem_product.mp hbd).2
          let S' : Set (F[X] × F[X]) := {ac | (ac.1, b, ac.2, d) ∈ sum3Quads F h n d_b d_d}
          have hS'fin : S'.Finite :=
            ((monicOfDegree_finite _).prod (monicOfDegree_finite _)).subset
              fun ac hac ↦ ⟨hac.1, hac.2.2.1⟩
          have hmaps : Set.MapsTo (fun q : F[X] × F[X] × F[X] × F[X] ↦ (q.1, q.2.2.1))
              (fiber (b, d)) S' := by
            rintro ⟨a, b', c, d'⟩ ⟨hq, rfl, rfl⟩
            exact hq
          have hinj : Set.InjOn (fun q : F[X] × F[X] × F[X] × F[X] ↦ (q.1, q.2.2.1))
              (fiber (b, d)) := by
            rintro ⟨a₁, b₁, c₁, d₁⟩ ⟨_, rfl, rfl⟩ ⟨a₂, b₂, c₂, d₂⟩ ⟨_, rfl, rfl⟩ h
            cases h
            rfl
          exact (Set.ncard_le_ncard_of_injOn _ hmaps hinj hS'fin).trans
            (ncard_sum3_fixed_bd_le hd hcop)
        · have hempty : fiber (b, d) = ∅ := by
            ext ⟨a, b', c, d'⟩
            simp only [fiber, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
            rintro hq rfl rfl
            exact hcop hq.2.2.2.2.2
          rw [hempty, Set.ncard_empty]
          exact Nat.zero_le _
    _ = BD.card * Fintype.card F ^ (n - d_b - d_d) := by simp
    _ = Fintype.card F ^ d_b * Fintype.card F ^ d_d * Fintype.card F ^ (n - d_b - d_d) := by
        rw [Finset.card_product]
        have hB : Bfin.card = Fintype.card F ^ d_b := by
          rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_monicOfDegree,
            Nat.card_eq_fintype_card]
        have hD : Dfin.card = Fintype.card F ^ d_d := by
          rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_monicOfDegree,
            Nat.card_eq_fintype_card]
        rw [hB, hD]
    _ = Fintype.card F ^ n := by
        rw [← pow_add, ← pow_add]
        congr 1; omega

/-- **Powerful-part decay on `d` in `sum3Quads`:**
for `4 ≤ |F|` and `d_b + d_d ≤ n`, the number of quadruples `q ∈ sum3Quads F h n d_b d_d`
with `(powPart q.2.2.2).natDegree ≥ r₀` is at most `4 * |F| ^ (n - r₀ / 2)`. -/
theorem ncard_sum3_powPart_d_ge_le (hq : 4 ≤ Fintype.card F)
    {h : F[X]} {n d_b d_d : ℕ} (hsum : d_b + d_d ≤ n) (r₀ : ℕ) :
    (Set.ncard {q ∈ sum3Quads F h n d_b d_d | r₀ ≤ (powPart q.2.2.2).natDegree} : ℝ) ≤
      4 * (Fintype.card F : ℝ) ^ ((n : ℝ) - (r₀ : ℝ) / 2) := by
  have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    have : (4 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq
    linarith
  let Bfin : Finset F[X] := (monicOfDegree_finite (F := F) d_b).toFinset
  let Dset : Set F[X] := {d : F[X] | d ∈ monicOfDegree F d_d ∧ r₀ ≤ (powPart d).natDegree}
  have hDfin : Dset.Finite := (monicOfDegree_finite d_d).subset fun _ h ↦ h.1
  let Dfin : Finset F[X] := hDfin.toFinset
  let BD : Finset (F[X] × F[X]) := Bfin ×ˢ Dfin
  let S := {q ∈ sum3Quads F h n d_b d_d | r₀ ≤ (powPart q.2.2.2).natDegree}
  let fiber : F[X] × F[X] → Set (F[X] × F[X] × F[X] × F[X]) := fun bd ↦
    {q ∈ S | q.2.1 = bd.1 ∧ q.2.2.2 = bd.2}
  have hcover : S ⊆ ⋃ bd ∈ (BD : Set (F[X] × F[X])), fiber bd := by
    rintro ⟨a, b, c, d⟩ ⟨hqm, hr₀⟩
    refine Set.mem_iUnion₂.mpr ⟨(b, d), ?_, ⟨hqm, hr₀⟩, rfl, rfl⟩
    simp [BD, Bfin, Dfin, Dset, hqm.2.1, hqm.2.2.2.1, hr₀]
  have hff : ∀ bd ∈ BD, (fiber bd).Finite :=
    fun _ _ ↦ (sum3Quads_finite h n d_b d_d).subset fun _ h ↦ h.1.1
  have hUfin : (⋃ bd ∈ (BD : Set (F[X] × F[X])), fiber bd).Finite :=
    BD.finite_toSet.biUnion hff
  have hnat : Set.ncard S ≤ Fintype.card F ^ d_b * Set.ncard Dset * Fintype.card F ^ (n - d_b - d_d) := by
    calc Set.ncard S
        ≤ Set.ncard (⋃ bd ∈ (BD : Set (F[X] × F[X])), fiber bd) := Set.ncard_le_ncard hcover hUfin
      _ ≤ ∑ bd ∈ BD, Set.ncard (fiber bd) := ncard_biUnion_finset_le' BD fiber hff
      _ ≤ ∑ _bd ∈ BD, Fintype.card F ^ (n - d_b - d_d) := by
          refine Finset.sum_le_sum fun ⟨b, d⟩ hbd ↦ ?_
          by_cases hcop : IsCoprime b d
          · have hb : b ∈ monicOfDegree F d_b := by
              simpa [BD, Bfin, Dfin] using (Finset.mem_product.mp hbd).1
            have hd : d ∈ monicOfDegree F d_d := by
              have := (Finset.mem_product.mp hbd).2
              exact (hDfin.mem_toFinset.mp this).1
            let S' : Set (F[X] × F[X]) := {ac | (ac.1, b, ac.2, d) ∈ sum3Quads F h n d_b d_d}
            have hS'fin : S'.Finite :=
              ((monicOfDegree_finite _).prod (monicOfDegree_finite _)).subset
                fun ac hac ↦ ⟨hac.1, hac.2.2.1⟩
            have hmaps : Set.MapsTo (fun q : F[X] × F[X] × F[X] × F[X] ↦ (q.1, q.2.2.1))
                (fiber (b, d)) S' := by
              rintro ⟨a, b', c, d'⟩ ⟨⟨hqm, _⟩, rfl, rfl⟩
              exact hqm
            have hinj : Set.InjOn (fun q : F[X] × F[X] × F[X] × F[X] ↦ (q.1, q.2.2.1))
                (fiber (b, d)) := by
              rintro ⟨a₁, b₁, c₁, d₁⟩ ⟨_, rfl, rfl⟩ ⟨a₂, b₂, c₂, d₂⟩ ⟨_, rfl, rfl⟩ h
              cases h; rfl
            exact (Set.ncard_le_ncard_of_injOn _ hmaps hinj hS'fin).trans
              (ncard_sum3_fixed_bd_le hd hcop)
          · have hempty : fiber (b, d) = ∅ := by
              ext ⟨a, b', c, d'⟩
              simp only [fiber, S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
              rintro ⟨hqm, _⟩ rfl rfl
              exact hcop hqm.2.2.2.2.2
            rw [hempty, Set.ncard_empty]
            exact Nat.zero_le _
      _ = BD.card * Fintype.card F ^ (n - d_b - d_d) := by simp
      _ = Fintype.card F ^ d_b * Set.ncard Dset * Fintype.card F ^ (n - d_b - d_d) := by
          rw [Finset.card_product]
          have hB : Bfin.card = Fintype.card F ^ d_b := by
            rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_monicOfDegree,
              Nat.card_eq_fintype_card]
          have hD : Dfin.card = Set.ncard Dset := by
            rw [← Set.ncard_coe_finset, hDfin.coe_toFinset]
          rw [hB, hD]
  have hreal : (Set.ncard S : ℝ) ≤
      (Fintype.card F : ℝ) ^ d_b * (Set.ncard Dset : ℝ) *
        (Fintype.card F : ℝ) ^ (n - d_b - d_d) := by
    exact_mod_cast hnat
  have hDbound : (Set.ncard Dset : ℝ) ≤
      4 * (Fintype.card F : ℝ) ^ ((d_d : ℝ) - (r₀ : ℝ) / 2) := by
    have hq' : 4 ≤ Nat.card F := by rwa [Nat.card_eq_fintype_card]
    have hb := ncard_monic_powPart_ge_le (F := F) hq' d_d r₀
    rwa [Nat.card_eq_fintype_card] at hb
  set q : ℝ := (Fintype.card F : ℝ)
  calc (Set.ncard S : ℝ)
      ≤ q ^ d_b * (Set.ncard Dset : ℝ) * q ^ (n - d_b - d_d) := hreal
    _ ≤ q ^ d_b * (4 * q ^ ((d_d : ℝ) - (r₀ : ℝ) / 2)) * q ^ (n - d_b - d_d) := by
        gcongr
    _ = 4 * (q ^ (d_b : ℝ) * q ^ ((d_d : ℝ) - (r₀ : ℝ) / 2) * q ^ ((n - d_b - d_d : ℕ) : ℝ)) := by
        rw [Real.rpow_natCast, Real.rpow_natCast]; ring
    _ = 4 * q ^ ((d_b : ℝ) + ((d_d : ℝ) - (r₀ : ℝ) / 2) + ((n - d_b - d_d : ℕ) : ℝ)) := by
        rw [← Real.rpow_add hqpos, ← Real.rpow_add hqpos]
    _ = 4 * q ^ ((n : ℝ) - (r₀ : ℝ) / 2) := by
        congr 2
        have hcast : ((n - d_b - d_d : ℕ) : ℝ) = (n : ℝ) - (d_b : ℝ) - (d_d : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        rw [hcast]
        ring

/-- **Unified Bound I fixed-`(b, d)` core lemma:**
in characteristic 2, for fixed `(b, d)` with `b ∈ M_{d_b}`, `d ∈ M_{d_d}`, `IsCoprime b d`, and
any nonzero modulus `M : F[X]`, letting `M' := M / EuclideanDomain.gcd M d` and `m := n - d_b - d_d`,
the number of `(a, c)` with `(a, b, c, d) ∈ sum3Quads F h n d_b d_d` and `M ∣ wronskianSqrt d a`
is at most `|F| ^ (m - min M'.natDegree (m / 2))`. -/
lemma ncard_sum3_dvd_Q1_fixed_bd_le [CharP F 2]
    {h : F[X]} {n d_b d_d : ℕ}
    {b d M : F[X]} (hd : d ∈ monicOfDegree F d_d)
    (hcop : IsCoprime b d) (hM : M ≠ 0) :
    Set.ncard {ac : F[X] × F[X] |
        (ac.1, b, ac.2, d) ∈ sum3Quads F h n d_b d_d ∧ M ∣ wronskianSqrt d ac.1} ≤
      Fintype.card F ^ ((n - d_b - d_d) -
        min (M / EuclideanDomain.gcd M d).natDegree ((n - d_b - d_d) / 2)) := by
  set m : ℕ := n - d_b - d_d
  set g : F[X] := EuclideanDomain.gcd M d
  set M' : F[X] := M / g
  set d' : F[X] := d / g
  have hg_ne : g ≠ 0 := fun h0 ↦ hM (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
  have hM_eq : M = g * M' := (EuclideanDomain.mul_div_cancel' hg_ne (EuclideanDomain.gcd_dvd_left M d)).symm
  have hd_eq : d = g * d' := (EuclideanDomain.mul_div_cancel' hg_ne (EuclideanDomain.gcd_dvd_right M d)).symm
  have hM'_ne : M' ≠ 0 := fun h0 ↦ hM (by rw [hM_eq, h0, mul_zero])
  have hcop' : IsCoprime M' d' := isCoprime_div_gcd hM
  set S : Set (F[X] × F[X]) :=
    {ac | (ac.1, b, ac.2, d) ∈ sum3Quads F h n d_b d_d ∧ M ∣ wronskianSqrt d ac.1}
  by_cases hS : S.Nonempty
  · obtain ⟨⟨a₀, c₀⟩, ⟨ha₀, _, hc₀, _, heq₀, _⟩, hM₀⟩ := hS
    let Eset : Set F[X] := {p : F[X] | p.degree < (((m + 1) / 2 : ℕ) : WithBot ℕ)}
    let Oset : Set F[X] := {w : F[X] | w.degree < ((m / 2 : ℕ) : WithBot ℕ) ∧ M' ∣ w}
    let φ : F[X] × F[X] → F[X] × F[X] := fun ac ↦
      (evenPart ((ac.1 - a₀) / d), polySqrt (Polynomial.derivative ((ac.1 - a₀) / d)))
    have hd_dvd : ∀ ac ∈ S, d ∣ ac.1 - a₀ := by
      rintro ⟨a, c⟩ ⟨⟨_, _, _, _, heq, _⟩, _⟩
      have hmul : (a - a₀) * b = (c - c₀) * d := by linear_combination heq - heq₀
      exact hcop.symm.dvd_of_dvd_mul_right ⟨c - c₀, by rw [hmul, mul_comm]⟩
    have hpolySqrt_deriv : ∀ u : F[X],
        polySqrt (Polynomial.derivative u) =
          (oddPart u).map (frobeniusEquiv F 2).symm.toRingHom := by
      intro u
      ext j
      rw [coeff_polySqrt, Polynomial.coeff_derivative, Polynomial.coeff_map, coeff_oddPart]
      have hcast : (((2 * j : ℕ) : F) + 1) = 1 := by
        push_cast
        rw [CharTwo.two_eq_zero, zero_mul, zero_add]
      rw [hcast, mul_one]
      rfl
    have hmaps : Set.MapsTo φ S (Eset ×ˢ Oset) := by
      rintro ⟨a, c⟩ hac
      set u : F[X] := (a - a₀) / d
      have hu_mul : a - a₀ = d * u :=
        (EuclideanDomain.mul_div_cancel' hd.1.ne_zero (hd_dvd (a, c) hac)).symm
      have hu_deg : u.degree < (m : WithBot ℕ) := by
        by_cases hu0 : u = 0
        · simp [hu0]
        · have ha := hac.1.1
          have hdeg_a : a.degree = ((n - d_b : ℕ) : WithBot ℕ) := by
            rw [Polynomial.degree_eq_natDegree ha.1.ne_zero, ha.2]
          have hdeg_a0 : a₀.degree = ((n - d_b : ℕ) : WithBot ℕ) := by
            rw [Polynomial.degree_eq_natDegree ha₀.1.ne_zero, ha₀.2]
          have hdeg_sub : (a - a₀).degree < ((n - d_b : ℕ) : WithBot ℕ) := by
            rw [← hdeg_a]
            exact Polynomial.degree_sub_lt_left (hdeg_a.trans hdeg_a0.symm) ha.1.ne_zero
              (by rw [ha.1.leadingCoeff, ha₀.1.leadingCoeff])
          have hne_sub : a - a₀ ≠ 0 := by rw [hu_mul]; exact mul_ne_zero hd.1.ne_zero hu0
          rw [Polynomial.degree_eq_natDegree hne_sub, Nat.cast_lt, hu_mul,
            Polynomial.natDegree_mul hd.1.ne_zero hu0, hd.2] at hdeg_sub
          rw [Polynomial.degree_eq_natDegree hu0, Nat.cast_lt]
          omega
      have hu_coeff : ∀ k : ℕ, m ≤ k → u.coeff k = 0 := by
        intro k hk
        exact Polynomial.coeff_eq_zero_of_degree_lt
          (lt_of_lt_of_le hu_deg (WithBot.coe_le_coe.mpr hk))
      refine ⟨?_, ?_, ?_⟩
      · change (evenPart u).degree < (((m + 1) / 2 : ℕ) : WithBot ℕ)
        rw [Polynomial.degree_lt_iff_coeff_zero]
        intro j hj
        rw [coeff_evenPart]
        exact hu_coeff (2 * j) (by omega)
      · change (polySqrt (Polynomial.derivative u)).degree < ((m / 2 : ℕ) : WithBot ℕ)
        rw [Polynomial.degree_lt_iff_coeff_zero]
        intro j hj
        rw [hpolySqrt_deriv, Polynomial.coeff_map, coeff_oddPart, hu_coeff (2 * j + 1) (by omega),
          map_zero]
      · -- Show `M' ∣ polySqrt (derivative u)`.
        have hw_sub : wronskianSqrt d (a - a₀) = d * polySqrt (Polynomial.derivative u) := by
          refine poly_sq_injective ?_
          rw [wronskianSqrt_sq, mul_pow, polySqrt_derivative_sq, wronskian_eq_derivative_mul,
            hu_mul, ← mul_assoc, ← pow_two, Polynomial.derivative_mul, derivative_sq_eq_zero,
            zero_mul, zero_add]
        have hM_dvd : M ∣ d * polySqrt (Polynomial.derivative u) := by
          rw [← hw_sub, CharTwo.sub_eq_add, wronskianSqrt_add]
          exact dvd_add hac.2 hM₀
        have hM'_dvd : M' ∣ d' * polySqrt (Polynomial.derivative u) := by
          rw [hM_eq, hd_eq, mul_assoc] at hM_dvd
          exact (mul_dvd_mul_iff_left hg_ne).mp hM_dvd
        exact hcop'.dvd_of_dvd_mul_left hM'_dvd
    have hinj : Set.InjOn φ S := by
      rintro ⟨a₁, c₁⟩ h₁ ⟨a₂, c₂⟩ h₂ hφ
      have hev : evenPart ((a₁ - a₀) / d) = evenPart ((a₂ - a₀) / d) := congrArg Prod.fst hφ
      have hsq : polySqrt (Polynomial.derivative ((a₁ - a₀) / d)) =
          polySqrt (Polynomial.derivative ((a₂ - a₀) / d)) := congrArg Prod.snd hφ
      rw [hpolySqrt_deriv, hpolySqrt_deriv] at hsq
      have hodd : oddPart ((a₁ - a₀) / d) = oddPart ((a₂ - a₀) / d) :=
        Polynomial.map_injective _ (frobeniusEquiv F 2).symm.injective hsq
      have hu_eq : (a₁ - a₀) / d = (a₂ - a₀) / d :=
        evenPart_oddPart_injective (Prod.ext hev hodd)
      have ha1 : a₁ - a₀ = d * ((a₁ - a₀) / d) :=
        (EuclideanDomain.mul_div_cancel' hd.1.ne_zero (hd_dvd _ h₁)).symm
      have ha2 : a₂ - a₀ = d * ((a₂ - a₀) / d) :=
        (EuclideanDomain.mul_div_cancel' hd.1.ne_zero (hd_dvd _ h₂)).symm
      have haeq : a₁ = a₂ := sub_left_inj.mp (by rw [ha1, ha2, hu_eq])
      subst haeq
      have hceq : c₁ = c₂ := mul_right_cancel₀ hd.1.ne_zero (by
        rw [← h₁.1.2.2.2.2.1, ← h₂.1.2.2.2.2.1])
      subst hceq
      rfl
    have hO_fin : Oset.Finite := (finite_degree_lt (F := F) (m / 2)).subset fun _ h ↦ h.1
    have hEO_fin : (Eset ×ˢ Oset).Finite := (finite_degree_lt (F := F) ((m + 1) / 2)).prod hO_fin
    calc Set.ncard S
        ≤ Set.ncard (Eset ×ˢ Oset) := Set.ncard_le_ncard_of_injOn φ hmaps hinj hEO_fin
      _ = Set.ncard Eset * Set.ncard Oset := Set.ncard_prod
      _ = Nat.card F ^ ((m + 1) / 2) * Nat.card F ^ (m / 2 - M'.natDegree) := by
          rw [ncard_degree_lt (F := F) ((m + 1) / 2), ncard_degreeLT_dvd hM'_ne]
      _ = Fintype.card F ^ (((m + 1) / 2) + (m / 2 - M'.natDegree)) := by
          rw [Nat.card_eq_fintype_card, ← pow_add]
      _ = Fintype.card F ^ (m - min M'.natDegree (m / 2)) := by
          congr 1; omega
  · rw [Set.not_nonempty_iff_eq_empty.mp hS, Set.ncard_empty]
    exact Nat.zero_le _

/-- **Large-prime `P ∣ b` bound:**
summing over monic primes `P` of degree `ℓ` (`IsCoprime P h`) and `q ∈ sum3Quads` with
`P ∣ b`, `IsCoprime P d`, and `P ^ 2 ∣ wronskianSqrt d a`, the total count is at most
`|F| ^ (n - min (2 * ℓ) ((n - d_b - d_d) / 2))` (or `0` when `d_b < ℓ`). -/
theorem ncard_sum3_P_dvd_b_le [CharP F 2]
    {h : F[X]} {n d_b d_d ℓ : ℕ} (hsum : d_b + d_d ≤ n) :
    ∑ P ∈ primesOfDegCoprime F h ℓ,
      Set.ncard {q ∈ sum3Quads F h n d_b d_d |
        P ∣ q.2.1 ∧ IsCoprime P q.2.2.2 ∧ P ^ 2 ∣ wronskianSqrt q.2.2.2 q.1} ≤
      Fintype.card F ^ (n - min (2 * ℓ) ((n - d_b - d_d) / 2)) := by
  by_cases hlb : d_b < ℓ
  · have hzero : ∀ P ∈ primesOfDegCoprime F h ℓ,
        Set.ncard {q ∈ sum3Quads F h n d_b d_d |
          P ∣ q.2.1 ∧ IsCoprime P q.2.2.2 ∧ P ^ 2 ∣ wronskianSqrt q.2.2.2 q.1} = 0 := by
      intro P hP
      have hdegP : P.natDegree = ℓ := (mem_primesOfDegCoprime.mp hP).2.1
      have hempty : {q ∈ sum3Quads F h n d_b d_d |
          P ∣ q.2.1 ∧ IsCoprime P q.2.2.2 ∧ P ^ 2 ∣ wronskianSqrt q.2.2.2 q.1} = ∅ := by
        ext ⟨a, b, c, d⟩
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hq hPb _ _
        have hle := Polynomial.natDegree_le_of_dvd hPb hq.2.1.1.ne_zero
        rw [hdegP, hq.2.1.2] at hle
        omega
      rw [hempty, Set.ncard_empty]
    rw [Finset.sum_eq_zero hzero]
    exact Nat.zero_le _
  · push Not at hlb
    have hperP : ∀ P ∈ primesOfDegCoprime F h ℓ,
        Set.ncard {q ∈ sum3Quads F h n d_b d_d |
          P ∣ q.2.1 ∧ IsCoprime P q.2.2.2 ∧ P ^ 2 ∣ wronskianSqrt q.2.2.2 q.1} ≤
          Fintype.card F ^ (n - ℓ - min (2 * ℓ) ((n - d_b - d_d) / 2)) := by
      intro P hP
      obtain ⟨hPpr, hPdeg, _⟩ := mem_primesOfDegCoprime.mp hP
      let Bset : Set F[X] := {b ∈ monicOfDegree F d_b | P ∣ b}
      have hBfin : Bset.Finite := (monicOfDegree_finite d_b).subset fun _ h ↦ h.1
      let Bfin : Finset F[X] := hBfin.toFinset
      let Dfin : Finset F[X] := (monicOfDegree_finite (F := F) d_d).toFinset
      let BD : Finset (F[X] × F[X]) := Bfin ×ˢ Dfin
      let S := {q ∈ sum3Quads F h n d_b d_d |
        P ∣ q.2.1 ∧ IsCoprime P q.2.2.2 ∧ P ^ 2 ∣ wronskianSqrt q.2.2.2 q.1}
      let fiber : F[X] × F[X] → Set (F[X] × F[X] × F[X] × F[X]) := fun bd ↦
        {q ∈ S | q.2.1 = bd.1 ∧ q.2.2.2 = bd.2}
      have hcover : S ⊆ ⋃ bd ∈ (BD : Set (F[X] × F[X])), fiber bd := by
        rintro ⟨a, b, c, d⟩ ⟨hq, hPb, hPd, hP2⟩
        refine Set.mem_iUnion₂.mpr ⟨(b, d), ?_, ⟨hq, hPb, hPd, hP2⟩, rfl, rfl⟩
        exact Finset.mem_product.mpr ⟨hBfin.mem_toFinset.mpr ⟨hq.2.1, hPb⟩,
          (monicOfDegree_finite d_d).mem_toFinset.mpr hq.2.2.2.1⟩
      have hff : ∀ bd ∈ BD, (fiber bd).Finite :=
        fun _ _ ↦ (sum3Quads_finite h n d_b d_d).subset fun _ h ↦ h.1.1
      have hUfin : (⋃ bd ∈ (BD : Set (F[X] × F[X])), fiber bd).Finite :=
        BD.finite_toSet.biUnion hff
      calc Set.ncard S
          ≤ Set.ncard (⋃ bd ∈ (BD : Set (F[X] × F[X])), fiber bd) := Set.ncard_le_ncard hcover hUfin
        _ ≤ ∑ bd ∈ BD, Set.ncard (fiber bd) := ncard_biUnion_finset_le' BD fiber hff
        _ ≤ ∑ _bd ∈ BD, Fintype.card F ^ ((n - d_b - d_d) - min (2 * ℓ) ((n - d_b - d_d) / 2)) := by
            refine Finset.sum_le_sum fun ⟨b, d⟩ hbd ↦ ?_
            by_cases hcond : IsCoprime b d ∧ IsCoprime P d
            · have hb : b ∈ monicOfDegree F d_b :=
                (hBfin.mem_toFinset.mp (Finset.mem_product.mp hbd).1).1
              have hd : d ∈ monicOfDegree F d_d :=
                (monicOfDegree_finite d_d).mem_toFinset.mp (Finset.mem_product.mp hbd).2
              let S' : Set (F[X] × F[X]) :=
                {ac | (ac.1, b, ac.2, d) ∈ sum3Quads F h n d_b d_d ∧ P ^ 2 ∣ wronskianSqrt d ac.1}
              have hS'fin : S'.Finite :=
                ((monicOfDegree_finite _).prod (monicOfDegree_finite _)).subset
                  fun ac hac ↦ ⟨hac.1.1, hac.1.2.2.1⟩
              have hmaps : Set.MapsTo (fun q : F[X] × F[X] × F[X] × F[X] ↦ (q.1, q.2.2.1))
                  (fiber (b, d)) S' := by
                rintro ⟨a, b', c, d'⟩ ⟨⟨hq, _, _, hP2⟩, rfl, rfl⟩
                exact ⟨hq, hP2⟩
              have hinj : Set.InjOn (fun q : F[X] × F[X] × F[X] × F[X] ↦ (q.1, q.2.2.1))
                  (fiber (b, d)) := by
                rintro ⟨a₁, b₁, c₁, d₁⟩ ⟨_, rfl, rfl⟩ ⟨a₂, b₂, c₂, d₂⟩ ⟨_, rfl, rfl⟩ h
                cases h; rfl
              have hcopP2 : IsCoprime (P ^ 2) d := hcond.2.pow_left
              have hg_unit : IsUnit (EuclideanDomain.gcd (P ^ 2) d) :=
                hcopP2.isUnit_of_dvd' (EuclideanDomain.gcd_dvd_left _ _)
                  (EuclideanDomain.gcd_dvd_right _ _)
              have hdeg_div : (P ^ 2 / EuclideanDomain.gcd (P ^ 2) d).natDegree = 2 * ℓ := by
                have hP2_ne : P ^ 2 ≠ 0 := (hPpr.1.pow 2).ne_zero
                have hmul := EuclideanDomain.mul_div_cancel' hg_unit.ne_zero
                  (EuclideanDomain.gcd_dvd_left (P ^ 2) d)
                have hq_ne : P ^ 2 / EuclideanDomain.gcd (P ^ 2) d ≠ 0 := fun h0 ↦
                  hP2_ne (by rw [← hmul, h0, mul_zero])
                have hdeg_mul := Polynomial.natDegree_mul hg_unit.ne_zero hq_ne
                rw [hmul, Polynomial.natDegree_eq_zero_of_isUnit hg_unit, zero_add,
                  Polynomial.natDegree_pow, hPdeg] at hdeg_mul
                exact hdeg_mul.symm
              have hbound := ncard_sum3_dvd_Q1_fixed_bd_le (h := h) (n := n) (d_b := d_b) hd hcond.1 (hPpr.1.pow 2).ne_zero
              rw [hdeg_div] at hbound
              exact (Set.ncard_le_ncard_of_injOn _ hmaps hinj hS'fin).trans hbound
            · have hempty : fiber (b, d) = ∅ := by
                ext ⟨a, b', c, d'⟩
                simp only [fiber, S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
                rintro ⟨hq, _, hPd, _⟩ rfl rfl
                exact hcond ⟨hq.2.2.2.2.2, hPd⟩
              rw [hempty, Set.ncard_empty]
              exact Nat.zero_le _
        _ = BD.card * Fintype.card F ^ ((n - d_b - d_d) - min (2 * ℓ) ((n - d_b - d_d) / 2)) := by
            simp
        _ ≤ Fintype.card F ^ (d_b - ℓ) * Fintype.card F ^ d_d *
              Fintype.card F ^ ((n - d_b - d_d) - min (2 * ℓ) ((n - d_b - d_d) / 2)) := by
            rw [Finset.card_product]
            have hB : Bfin.card ≤ Fintype.card F ^ (d_b - ℓ) := by
              rw [← Set.ncard_coe_finset, hBfin.coe_toFinset, ← Nat.card_eq_fintype_card, ← hPdeg]
              exact ncard_monic_dvd_le hPpr.1.ne_zero
            have hD : Dfin.card = Fintype.card F ^ d_d := by
              rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_monicOfDegree,
                Nat.card_eq_fintype_card]
            rw [hD]
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hB)
        _ = Fintype.card F ^ (n - ℓ - min (2 * ℓ) ((n - d_b - d_d) / 2)) := by
            rw [← pow_add, ← pow_add]
            congr 1; omega
    calc ∑ P ∈ primesOfDegCoprime F h ℓ,
            Set.ncard {q ∈ sum3Quads F h n d_b d_d |
              P ∣ q.2.1 ∧ IsCoprime P q.2.2.2 ∧ P ^ 2 ∣ wronskianSqrt q.2.2.2 q.1}
        ≤ ∑ _P ∈ primesOfDegCoprime F h ℓ,
            Fintype.card F ^ (n - ℓ - min (2 * ℓ) ((n - d_b - d_d) / 2)) :=
          Finset.sum_le_sum hperP
      _ = (primesOfDegCoprime F h ℓ).card *
            Fintype.card F ^ (n - ℓ - min (2 * ℓ) ((n - d_b - d_d) / 2)) := by simp
      _ ≤ Fintype.card F ^ ℓ *
            Fintype.card F ^ (n - ℓ - min (2 * ℓ) ((n - d_b - d_d) / 2)) :=
          Nat.mul_le_mul_right _ (card_primesOfDegCoprime_le h ℓ)
      _ = Fintype.card F ^ (n - min (2 * ℓ) ((n - d_b - d_d) / 2)) := by
          rw [← pow_add]
          congr 1; omega

/-- **Small-prime powerful-part bound:**
for `4 ≤ |F|`, `h ≠ 0`, `d_b + d_d ≤ n`, `r_d_cut`, `T_pow`, and `L_cut` satisfying
`T_pow + 3 * L_cut ≤ (n - d_b - d_d) / 2`, the number of `q ∈ sum3Quads F h n d_b d_d` such that
`(powPart d).natDegree < r_d_cut`, `T_pow ≤ (powPart Q₁).natDegree`, and every prime `P` with
`P ^ 2 ∣ Q₁` has `P.natDegree ≤ L_cut` is at most
`4 * |F| ^ (h.natDegree + r_d_cut) * |F| ^ (n - T_pow / 2)`. -/
theorem ncard_sum3_small_primes_powPart_ge_le [CharP F 2]
    (hq : 4 ≤ Fintype.card F) {h : F[X]} (hh : h ≠ 0)
    {n d_b d_d : ℕ} (hsum : d_b + d_d ≤ n)
    {r_d_cut T_pow L_cut : ℕ} (hT_pos : 1 ≤ T_pow)
    (hTL : T_pow + 3 * L_cut ≤ (n - d_b - d_d) / 2) :
    (Set.ncard {q ∈ sum3Quads F h n d_b d_d |
        (powPart q.2.2.2).natDegree < r_d_cut ∧
        T_pow ≤ (powPart (wronskianSqrt q.2.2.2 q.1)).natDegree ∧
        ∀ P ∈ primes F, P ^ 2 ∣ wronskianSqrt q.2.2.2 q.1 → P.natDegree ≤ L_cut} : ℝ) ≤
      4 * (Fintype.card F : ℝ) ^ ((h.natDegree + r_d_cut : ℕ) : ℝ) *
        (Fintype.card F : ℝ) ^ ((n : ℝ) - (T_pow : ℝ) / 2) := by
  set m : ℕ := n - d_b - d_d
  set q : ℝ := (Fintype.card F : ℝ)
  have hq4 : (4 : ℝ) ≤ q := by simp only [q]; exact_mod_cast hq
  have hqpos : (0 : ℝ) < q := by linarith
  have hq1 : (1 : ℝ) ≤ q := by linarith
  let S := {q ∈ sum3Quads F h n d_b d_d |
    (powPart q.2.2.2).natDegree < r_d_cut ∧
    T_pow ≤ (powPart (wronskianSqrt q.2.2.2 q.1)).natDegree ∧
    ∀ P ∈ primes F, P ^ 2 ∣ wronskianSqrt q.2.2.2 q.1 → P.natDegree ≤ L_cut}
  let Pow : ℕ → Set F[X] := fun r ↦ {M : F[X] | M ∈ monicOfDegree F r ∧ IsPowerful M}
  have hPow_fin : ∀ r, (Pow r).Finite := fun r ↦ (monicOfDegree_finite r).subset fun _ h ↦ h.1
  let Rrange : Finset ℕ := Finset.Icc T_pow (m / 2)
  let Piece : ℕ → Set (F[X] × F[X] × F[X] × F[X]) := fun r ↦
    {x ∈ sum3Quads F h n d_b d_d |
      (powPart x.2.2.2).natDegree < r_d_cut ∧
      ∃ M ∈ Pow r, M ∣ wronskianSqrt x.2.2.2 x.1}
  have hcover : S ⊆ ⋃ r ∈ (Rrange : Set ℕ), Piece r := by
    rintro x ⟨hx, hrd, hT, hL⟩
    set Q₁ := wronskianSqrt x.2.2.2 x.1
    have hQ₁_ne : Q₁ ≠ 0 := by
      intro h0
      rw [h0, powPart_zero, Polynomial.natDegree_one] at hT
      omega
    have hpow_dvd_Q₁ : powPart Q₁ ∣ Q₁ := by
      have hM_mon : (Polynomial.C Q₁.leadingCoeff⁻¹ * Q₁).Monic := by
        rw [mul_comm]; exact Polynomial.monic_mul_leadingCoeff_inv hQ₁_ne
      have hnf : normalizedFactors (Polynomial.C Q₁.leadingCoeff⁻¹ * Q₁) = normalizedFactors Q₁ := by
        have hunit : IsUnit (Polynomial.C Q₁.leadingCoeff⁻¹ : F[X]) :=
          Polynomial.isUnit_C.mpr (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hQ₁_ne)).isUnit
        rw [normalizedFactors_mul hunit.ne_zero hQ₁_ne, normalizedFactors_of_isUnit hunit, zero_add]
      have hpeq : powPart (Polynomial.C Q₁.leadingCoeff⁻¹ * Q₁) = powPart Q₁ := by
        simp [powPart, hnf]
      have hd1 : powPart Q₁ ∣ Polynomial.C Q₁.leadingCoeff⁻¹ * Q₁ := by
        refine ⟨sqfPart (Polynomial.C Q₁.leadingCoeff⁻¹ * Q₁), ?_⟩
        rw [← hpeq]
        exact (sqfPart_mul_powPart hM_mon).symm.trans (mul_comm _ _)
      have hd2 : Polynomial.C Q₁.leadingCoeff⁻¹ * Q₁ ∣ Q₁ := by
        refine ⟨Polynomial.C Q₁.leadingCoeff, ?_⟩
        calc Q₁ = Polynomial.C 1 * Q₁ := by simp
          _ = Polynomial.C (Q₁.leadingCoeff⁻¹ * Q₁.leadingCoeff) * Q₁ := by
              rw [inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hQ₁_ne)]
          _ = Polynomial.C Q₁.leadingCoeff⁻¹ * Q₁ * Polynomial.C Q₁.leadingCoeff := by
              rw [map_mul]; ring
      exact hd1.trans hd2
    have hL_pow : ∀ P ∈ primes F, P ∣ powPart Q₁ → P.natDegree ≤ L_cut := fun P hP hPdvd ↦
      hL P hP (((powPart_isPowerful Q₁).2 P hP hPdvd).trans hpow_dvd_Q₁)
    obtain ⟨M, hMpow, hMdvd_pow, hMT, hMhi⟩ :=
      exists_powerful_dvd_of_prime_deg_le (powPart_isPowerful Q₁) T_pow L_cut hT hL_pow
    have hr_mem : M.natDegree ∈ Rrange := Finset.mem_Icc.mpr ⟨hMT, hMhi.trans hTL⟩
    exact Set.mem_iUnion₂.mpr ⟨M.natDegree, hr_mem, hx, hrd, M, ⟨⟨hMpow.1, rfl⟩, hMpow⟩,
      hMdvd_pow.trans hpow_dvd_Q₁⟩
  -- Bound each `Piece r` for `r ∈ Icc T_pow (m / 2)`.
  have hpiece : ∀ r ∈ Rrange,
      (Set.ncard (Piece r) : ℝ) ≤
        2 * q ^ ((h.natDegree + r_d_cut : ℕ) : ℝ) * q ^ ((n : ℝ) - (r : ℝ) / 2) := by
    intro r hr
    have hr_le : r ≤ m / 2 := (Finset.mem_Icc.mp hr).2
    let Bfin : Finset F[X] := (monicOfDegree_finite (F := F) d_b).toFinset
    let Dfin : Finset F[X] := (monicOfDegree_finite (F := F) d_d).toFinset
    let Mfin : Finset F[X] := (hPow_fin r).toFinset
    let BDM : Finset ((F[X] × F[X]) × F[X]) := (Bfin ×ˢ Dfin) ×ˢ Mfin
    let fiber : (F[X] × F[X]) × F[X] → Set (F[X] × F[X] × F[X] × F[X]) := fun bdm ↦
      {x ∈ sum3Quads F h n d_b d_d |
        (powPart x.2.2.2).natDegree < r_d_cut ∧
        x.2.1 = bdm.1.1 ∧ x.2.2.2 = bdm.1.2 ∧ bdm.2 ∣ wronskianSqrt x.2.2.2 x.1}
    have hcov_r : Piece r ⊆ ⋃ bdm ∈ (BDM : Set _), fiber bdm := by
      rintro x ⟨hx, hrd, M, hMr, hMdvd⟩
      refine Set.mem_iUnion₂.mpr ⟨((x.2.1, x.2.2.2), M), ?_, hx, hrd, rfl, rfl, hMdvd⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨(monicOfDegree_finite d_b).mem_toFinset.mpr hx.2.1,
         (monicOfDegree_finite d_d).mem_toFinset.mpr hx.2.2.2.1⟩,
        (hPow_fin r).mem_toFinset.mpr hMr⟩
    have hff : ∀ bdm ∈ BDM, (fiber bdm).Finite :=
      fun _ _ ↦ (sum3Quads_finite h n d_b d_d).subset fun _ hx ↦ hx.1
    have hUfin : (⋃ bdm ∈ (BDM : Set _), fiber bdm).Finite := BDM.finite_toSet.biUnion hff
    have hnat_r : Set.ncard (Piece r) ≤
        Fintype.card F ^ d_b * Fintype.card F ^ d_d * Set.ncard (Pow r) *
          Fintype.card F ^ (m - (r - (h.natDegree + r_d_cut))) := by
      calc Set.ncard (Piece r)
          ≤ Set.ncard (⋃ bdm ∈ (BDM : Set _), fiber bdm) := Set.ncard_le_ncard hcov_r hUfin
        _ ≤ ∑ bdm ∈ BDM, Set.ncard (fiber bdm) := ncard_biUnion_finset_le' BDM fiber hff
        _ ≤ ∑ _bdm ∈ BDM, Fintype.card F ^ (m - (r - (h.natDegree + r_d_cut))) := by
            refine Finset.sum_le_sum fun ⟨⟨b, d⟩, M⟩ hbdm ↦ ?_
            by_cases hne : (fiber ((b, d), M)).Nonempty
            · obtain ⟨x₀, hx₀, hrd₀, rfl, rfl, hM₀⟩ := hne
              have hM_mem : M ∈ Pow r := (hPow_fin r).mem_toFinset.mp (Finset.mem_product.mp hbdm).2
              have hM_ne : M ≠ 0 := hM_mem.1.1.ne_zero
              have hgcd_dvd : EuclideanDomain.gcd M x₀.2.2.2 ∣ h * powPart x₀.2.2.2 :=
                gcd_dvd_h_mul_powPart_d hh hx₀.2.2.2.1.1 hx₀.2.2.2.2.1 hM₀
              have hgcd_deg : (EuclideanDomain.gcd M x₀.2.2.2).natDegree ≤ h.natDegree + r_d_cut := by
                have h1 := Polynomial.natDegree_le_of_dvd hgcd_dvd
                  (mul_ne_zero hh (powPart_monic _).ne_zero)
                rw [Polynomial.natDegree_mul hh (powPart_monic _).ne_zero] at h1
                omega
              have hM'_deg : r - (h.natDegree + r_d_cut) ≤
                  (M / EuclideanDomain.gcd M x₀.2.2.2).natDegree := by
                have hg_ne : EuclideanDomain.gcd M x₀.2.2.2 ≠ 0 :=
                  fun h0 ↦ hM_ne (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
                have hmul := EuclideanDomain.mul_div_cancel' hg_ne
                  (EuclideanDomain.gcd_dvd_left M x₀.2.2.2)
                have hq_ne : M / EuclideanDomain.gcd M x₀.2.2.2 ≠ 0 :=
                  fun h0 ↦ hM_ne (by rw [← hmul, h0, mul_zero])
                have hdeg_mul := Polynomial.natDegree_mul hg_ne hq_ne
                rw [hmul, hM_mem.1.2] at hdeg_mul
                omega
              let S' : Set (F[X] × F[X]) :=
                {ac | (ac.1, x₀.2.1, ac.2, x₀.2.2.2) ∈ sum3Quads F h n d_b d_d ∧
                  M ∣ wronskianSqrt x₀.2.2.2 ac.1}
              have hS'fin : S'.Finite :=
                ((monicOfDegree_finite _).prod (monicOfDegree_finite _)).subset
                  fun ac hac ↦ ⟨hac.1.1, hac.1.2.2.1⟩
              have hmaps : Set.MapsTo (fun x : F[X] × F[X] × F[X] × F[X] ↦ (x.1, x.2.2.1))
                  (fiber ((x₀.2.1, x₀.2.2.2), M)) S' := by
                rintro ⟨a, b', c, d'⟩ ⟨hx, _, rfl, rfl, hMd⟩
                exact ⟨hx, hMd⟩
              have hinj : Set.InjOn (fun x : F[X] × F[X] × F[X] × F[X] ↦ (x.1, x.2.2.1))
                  (fiber ((x₀.2.1, x₀.2.2.2), M)) := by
                rintro ⟨a₁, b₁, c₁, d₁⟩ ⟨_, _, rfl, rfl, _⟩ ⟨a₂, b₂, c₂, d₂⟩ ⟨_, _, rfl, rfl, _⟩ he
                cases he; rfl
              have hbound := ncard_sum3_dvd_Q1_fixed_bd_le (h := h) (n := n) (d_b := d_b) hx₀.2.2.2.1
                hx₀.2.2.2.2.2 hM_ne
              have hexp : m - min (M / EuclideanDomain.gcd M x₀.2.2.2).natDegree (m / 2) ≤
                  m - (r - (h.natDegree + r_d_cut)) := by omega
              exact ((Set.ncard_le_ncard_of_injOn _ hmaps hinj hS'fin).trans hbound).trans
                (Nat.pow_le_pow_right Fintype.card_pos hexp)
            · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]
              exact Nat.zero_le _
        _ = BDM.card * Fintype.card F ^ (m - (r - (h.natDegree + r_d_cut))) := by simp
        _ = Fintype.card F ^ d_b * Fintype.card F ^ d_d * Set.ncard (Pow r) *
              Fintype.card F ^ (m - (r - (h.natDegree + r_d_cut))) := by
            rw [Finset.card_product, Finset.card_product]
            have hB : Bfin.card = Fintype.card F ^ d_b := by
              rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_monicOfDegree,
                Nat.card_eq_fintype_card]
            have hD : Dfin.card = Fintype.card F ^ d_d := by
              rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_monicOfDegree,
                Nat.card_eq_fintype_card]
            have hM : Mfin.card = Set.ncard (Pow r) := by
              rw [← Set.ncard_coe_finset, (hPow_fin r).coe_toFinset]
            rw [hB, hD, hM]
    have hreal_r : (Set.ncard (Piece r) : ℝ) ≤
        q ^ d_b * q ^ d_d * (Set.ncard (Pow r) : ℝ) *
          q ^ (m - (r - (h.natDegree + r_d_cut))) := by
      simp only [q]
      exact_mod_cast hnat_r
    have hPow_bound : (Set.ncard (Pow r) : ℝ) ≤ 2 * q ^ ((r : ℝ) / 2) := by
      have hq' : 4 ≤ Nat.card F := by rwa [Nat.card_eq_fintype_card]
      have hb := ncard_powerful_of_degree_le (F := F) hq' r
      rwa [Nat.card_eq_fintype_card] at hb
    have hexp_le : (d_b : ℝ) + (d_d : ℝ) + (r : ℝ) / 2 +
        ((m - (r - (h.natDegree + r_d_cut)) : ℕ) : ℝ) ≤
        ((h.natDegree + r_d_cut : ℕ) : ℝ) + ((n : ℝ) - (r : ℝ) / 2) := by
      have h1 : r - (h.natDegree + r_d_cut) ≤ m := by omega
      rw [Nat.cast_sub h1]
      have h2 : (r : ℝ) - ((h.natDegree + r_d_cut : ℕ) : ℝ) ≤
          ((r - (h.natDegree + r_d_cut) : ℕ) : ℝ) := by
        by_cases hle : h.natDegree + r_d_cut ≤ r
        · rw [Nat.cast_sub hle]
        · have : r - (h.natDegree + r_d_cut) = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_le hle)
          rw [this, Nat.cast_zero]
          have hlt : (r : ℝ) < ((h.natDegree + r_d_cut : ℕ) : ℝ) := by exact_mod_cast Nat.lt_of_not_le hle
          linarith
      have hm_eq : (m : ℝ) = (n : ℝ) - (d_b : ℝ) - (d_d : ℝ) := by
        simp only [m]
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      linarith
    calc (Set.ncard (Piece r) : ℝ)
        ≤ q ^ d_b * q ^ d_d * (Set.ncard (Pow r) : ℝ) *
            q ^ (m - (r - (h.natDegree + r_d_cut))) := hreal_r
      _ ≤ q ^ d_b * q ^ d_d * (2 * q ^ ((r : ℝ) / 2)) *
            q ^ (m - (r - (h.natDegree + r_d_cut))) := by gcongr
      _ = 2 * (q ^ (d_b : ℝ) * q ^ (d_d : ℝ) * q ^ ((r : ℝ) / 2) *
            q ^ ((m - (r - (h.natDegree + r_d_cut)) : ℕ) : ℝ)) := by
          rw [Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast]; ring
      _ = 2 * q ^ ((d_b : ℝ) + (d_d : ℝ) + (r : ℝ) / 2 +
            ((m - (r - (h.natDegree + r_d_cut)) : ℕ) : ℝ)) := by
          rw [← Real.rpow_add hqpos, ← Real.rpow_add hqpos, ← Real.rpow_add hqpos]
      _ ≤ 2 * q ^ (((h.natDegree + r_d_cut : ℕ) : ℝ) + ((n : ℝ) - (r : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 hexp_le) (by norm_num)
      _ = 2 * q ^ ((h.natDegree + r_d_cut : ℕ) : ℝ) * q ^ ((n : ℝ) - (r : ℝ) / 2) := by
          rw [Real.rpow_add hqpos]; ring
  have hPfin : ∀ r ∈ Rrange, (Piece r).Finite :=
    fun _ _ ↦ (sum3Quads_finite h n d_b d_d).subset fun _ hx ↦ hx.1
  have hUfin : (⋃ r ∈ (Rrange : Set ℕ), Piece r).Finite := Rrange.finite_toSet.biUnion hPfin
  have hsum_nat : Set.ncard S ≤ ∑ r ∈ Rrange, Set.ncard (Piece r) :=
    (Set.ncard_le_ncard hcover hUfin).trans (ncard_biUnion_finset_le' Rrange Piece hPfin)
  have hsum_real : (Set.ncard S : ℝ) ≤ ∑ r ∈ Rrange, (Set.ncard (Piece r) : ℝ) := by
    exact_mod_cast hsum_nat
  -- Geometric series bound `∑_{r ∈ Icc T_pow (m/2)} q^(-r/2) ≤ 2 * q^(-T_pow/2)`.
  have hgeom : ∑ r ∈ Rrange, q ^ (-(r : ℝ) / 2) ≤ 2 * q ^ (-(T_pow : ℝ) / 2) := by
    have hq_inv : q ^ (-(1 / 2 : ℝ)) ≤ 1 / 2 := by
      have hsq : (2 : ℝ) ≤ q ^ (1 / 2 : ℝ) := by
        have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
        calc (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := h4.symm
          _ ≤ q ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) hq4 (by norm_num)
      rw [Real.rpow_neg hqpos.le, one_div]
      exact inv_anti₀ (by norm_num) (by simpa only [one_div] using hsq)
    have hstep_sum : ∀ N : ℕ, ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ j ≤ 2 := by
      intro N
      have hsum_half : ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ j = 2 - 2 * (1 / 2 : ℝ) ^ N := by
        induction N with
        | zero => simp
        | succ N ih => rw [Finset.sum_range_succ, ih]; ring
      rw [hsum_half]
      have : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ N := by positivity
      linarith
    have hTm : T_pow ≤ m / 2 := by omega
    have hshift : ∑ r ∈ Rrange, q ^ (-(r : ℝ) / 2) =
        q ^ (-(T_pow : ℝ) / 2) * ∑ j ∈ Finset.range (m / 2 + 1 - T_pow), (q ^ (-(1 / 2 : ℝ))) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun r _ ↦ r - T_pow) ?_ ?_ ?_ ?_
      · intro r hr; rw [Finset.mem_Icc] at hr; rw [Finset.mem_range]; omega
      · intro r₁ hr₁ r₂ hr₂ heq; rw [Finset.mem_Icc] at hr₁ hr₂; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨T_pow + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro r hr
        have hTr : T_pow ≤ r := (Finset.mem_Icc.mp hr).1
        rw [← Real.rpow_natCast (q ^ (-(1 / 2 : ℝ))), ← Real.rpow_mul hqpos.le,
          ← Real.rpow_add hqpos]
        congr 1
        rw [Nat.cast_sub hTr]
        ring
    rw [hshift]
    calc q ^ (-(T_pow : ℝ) / 2) * ∑ j ∈ Finset.range (m / 2 + 1 - T_pow), (q ^ (-(1 / 2 : ℝ))) ^ j
        ≤ q ^ (-(T_pow : ℝ) / 2) * ∑ j ∈ Finset.range (m / 2 + 1 - T_pow), (1 / 2 : ℝ) ^ j := by
          gcongr
      _ ≤ q ^ (-(T_pow : ℝ) / 2) * 2 :=
          mul_le_mul_of_nonneg_left (hstep_sum _) (Real.rpow_nonneg hqpos.le _)
      _ = 2 * q ^ (-(T_pow : ℝ) / 2) := mul_comm _ _
  calc (Set.ncard S : ℝ)
      ≤ ∑ r ∈ Rrange, (Set.ncard (Piece r) : ℝ) := hsum_real
    _ ≤ ∑ r ∈ Rrange, 2 * q ^ ((h.natDegree + r_d_cut : ℕ) : ℝ) * q ^ ((n : ℝ) - (r : ℝ) / 2) :=
        Finset.sum_le_sum hpiece
    _ = 2 * q ^ ((h.natDegree + r_d_cut : ℕ) : ℝ) * q ^ (n : ℝ) *
          ∑ r ∈ Rrange, q ^ (-(r : ℝ) / 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [show (n : ℝ) - (r : ℝ) / 2 = (n : ℝ) + (-(r : ℝ) / 2) by ring, Real.rpow_add hqpos]
        ring
    _ ≤ 2 * q ^ ((h.natDegree + r_d_cut : ℕ) : ℝ) * q ^ (n : ℝ) *
          (2 * q ^ (-(T_pow : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = 4 * q ^ ((h.natDegree + r_d_cut : ℕ) : ℝ) * q ^ ((n : ℝ) - (T_pow : ℝ) / 2) := by
        rw [show (n : ℝ) - (T_pow : ℝ) / 2 = (n : ℝ) + (-(T_pow : ℝ) / 2) by ring,
          Real.rpow_add hqpos]
        ring

end Sum3Base

/-! ## §3. The 5 Unconditional Large-Prime `P ^ 2 ∣ Q₁` Counting Bounds -/

section BoundsI_and_IV

variable {F : Type*} [Field F] [Fintype F] [CharP F 2]

/-- **Bound I (`boundI_count_le`):**
for `d_b + d_d ≤ n` and any `ℓ : ℕ`,
`sumN_P2 h n d_b d_d ℓ ≤ |F| ^ (n + ℓ - min (2 * ℓ) ((n - d_b - d_d) / 2))`.
(In particular, `≤ |F| * |F| ^ (n + ℓ - min (2 * ℓ) ((n - d_b - d_d) / 2))`.) -/
theorem boundI_count_le {h : F[X]} {n d_b d_d ℓ : ℕ} (hsum : d_b + d_d ≤ n) :
    sumN_P2 (F := F) h n d_b d_d ℓ ≤
      (Fintype.card F : ℝ) ^ ((n + ℓ - min (2 * ℓ) ((n - d_b - d_d) / 2) : ℕ) : ℝ) := by
  set m : ℕ := n - d_b - d_d
  have hperP : ∀ P ∈ primesOfDegCoprime F h ℓ,
      N_P2_coprime (F := F) h n d_b d_d P ≤ Fintype.card F ^ (n - min (2 * ℓ) (m / 2)) := by
    intro P hP
    obtain ⟨hPpr, hPdeg, _⟩ := mem_primesOfDegCoprime.mp hP
    let Bfin : Finset F[X] := (monicOfDegree_finite (F := F) d_b).toFinset
    let Dfin : Finset F[X] := (monicOfDegree_finite (F := F) d_d).toFinset
    let BD : Finset (F[X] × F[X]) := Bfin ×ˢ Dfin
    let S := {q ∈ sum3Quads F h n d_b d_d |
      IsCoprime P (q.2.1 * q.2.2.2) ∧ P ^ 2 ∣ wronskianSqrt q.2.2.2 q.1}
    let fiber : F[X] × F[X] → Set (F[X] × F[X] × F[X] × F[X]) := fun bd ↦
      {q ∈ S | q.2.1 = bd.1 ∧ q.2.2.2 = bd.2}
    have hcover : S ⊆ ⋃ bd ∈ (BD : Set (F[X] × F[X])), fiber bd := by
      rintro ⟨a, b, c, d⟩ ⟨hq, hcopP, hP2⟩
      refine Set.mem_iUnion₂.mpr ⟨(b, d), ?_, ⟨hq, hcopP, hP2⟩, rfl, rfl⟩
      exact Finset.mem_product.mpr
        ⟨(monicOfDegree_finite d_b).mem_toFinset.mpr hq.2.1,
         (monicOfDegree_finite d_d).mem_toFinset.mpr hq.2.2.2.1⟩
    have hff : ∀ bd ∈ BD, (fiber bd).Finite :=
      fun _ _ ↦ (sum3Quads_finite h n d_b d_d).subset fun _ hx ↦ hx.1.1
    have hUfin : (⋃ bd ∈ (BD : Set (F[X] × F[X])), fiber bd).Finite :=
      BD.finite_toSet.biUnion hff
    calc Set.ncard S
        ≤ Set.ncard (⋃ bd ∈ (BD : Set (F[X] × F[X])), fiber bd) := Set.ncard_le_ncard hcover hUfin
      _ ≤ ∑ bd ∈ BD, Set.ncard (fiber bd) := ncard_biUnion_finset_le' BD fiber hff
      _ ≤ ∑ _bd ∈ BD, Fintype.card F ^ (m - min (2 * ℓ) (m / 2)) := by
          refine Finset.sum_le_sum fun ⟨b, d⟩ hbd ↦ ?_
          by_cases hcond : IsCoprime b d ∧ IsCoprime P d
          · have hb : b ∈ monicOfDegree F d_b :=
              (monicOfDegree_finite d_b).mem_toFinset.mp (Finset.mem_product.mp hbd).1
            have hd : d ∈ monicOfDegree F d_d :=
              (monicOfDegree_finite d_d).mem_toFinset.mp (Finset.mem_product.mp hbd).2
            let S' : Set (F[X] × F[X]) :=
              {ac | (ac.1, b, ac.2, d) ∈ sum3Quads F h n d_b d_d ∧ P ^ 2 ∣ wronskianSqrt d ac.1}
            have hS'fin : S'.Finite :=
              ((monicOfDegree_finite _).prod (monicOfDegree_finite _)).subset
                fun ac hac ↦ ⟨hac.1.1, hac.1.2.2.1⟩
            have hmaps : Set.MapsTo (fun q : F[X] × F[X] × F[X] × F[X] ↦ (q.1, q.2.2.1))
                (fiber (b, d)) S' := by
              rintro ⟨a, b', c, d'⟩ ⟨⟨hq, _, hP2⟩, rfl, rfl⟩
              exact ⟨hq, hP2⟩
            have hinj : Set.InjOn (fun q : F[X] × F[X] × F[X] × F[X] ↦ (q.1, q.2.2.1))
                (fiber (b, d)) := by
              rintro ⟨a₁, b₁, c₁, d₁⟩ ⟨_, rfl, rfl⟩ ⟨a₂, b₂, c₂, d₂⟩ ⟨_, rfl, rfl⟩ h
              cases h; rfl
            have hcopP2 : IsCoprime (P ^ 2) d := hcond.2.pow_left
            have hg_unit : IsUnit (EuclideanDomain.gcd (P ^ 2) d) :=
              hcopP2.isUnit_of_dvd' (EuclideanDomain.gcd_dvd_left _ _)
                (EuclideanDomain.gcd_dvd_right _ _)
            have hdeg_div : (P ^ 2 / EuclideanDomain.gcd (P ^ 2) d).natDegree = 2 * ℓ := by
              have hP2_ne : P ^ 2 ≠ 0 := (hPpr.1.pow 2).ne_zero
              have hmul := EuclideanDomain.mul_div_cancel' hg_unit.ne_zero
                (EuclideanDomain.gcd_dvd_left (P ^ 2) d)
              have hq_ne : P ^ 2 / EuclideanDomain.gcd (P ^ 2) d ≠ 0 :=
                fun h0 ↦ hP2_ne (by rw [← hmul, h0, mul_zero])
              have hdeg_mul := Polynomial.natDegree_mul hg_unit.ne_zero hq_ne
              rw [hmul, Polynomial.natDegree_eq_zero_of_isUnit hg_unit, zero_add,
                Polynomial.natDegree_pow, hPdeg] at hdeg_mul
              exact hdeg_mul.symm
            have hbound := ncard_sum3_dvd_Q1_fixed_bd_le (h := h) (n := n) (d_b := d_b) hd hcond.1 (hPpr.1.pow 2).ne_zero
            rw [hdeg_div] at hbound
            exact (Set.ncard_le_ncard_of_injOn _ hmaps hinj hS'fin).trans hbound
          · have hempty : fiber (b, d) = ∅ := by
              ext ⟨a, b', c, d'⟩
              simp only [fiber, S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
              rintro ⟨hq, hcopP, _⟩ rfl rfl
              exact hcond ⟨hq.2.2.2.2.2, IsCoprime.of_mul_right_right hcopP⟩
            rw [hempty, Set.ncard_empty]
            exact Nat.zero_le _
      _ = BD.card * Fintype.card F ^ (m - min (2 * ℓ) (m / 2)) := by simp
      _ = Fintype.card F ^ d_b * Fintype.card F ^ d_d *
            Fintype.card F ^ (m - min (2 * ℓ) (m / 2)) := by
          rw [Finset.card_product]
          have hB : Bfin.card = Fintype.card F ^ d_b := by
            rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_monicOfDegree,
              Nat.card_eq_fintype_card]
          have hD : Dfin.card = Fintype.card F ^ d_d := by
            rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_monicOfDegree,
              Nat.card_eq_fintype_card]
          rw [hB, hD]
      _ = Fintype.card F ^ (n - min (2 * ℓ) (m / 2)) := by
          rw [← pow_add, ← pow_add]
          congr 1; omega
  have hnat : ∑ P ∈ primesOfDegCoprime F h ℓ, N_P2_coprime (F := F) h n d_b d_d P ≤
      Fintype.card F ^ (n + ℓ - min (2 * ℓ) (m / 2)) := by
    calc ∑ P ∈ primesOfDegCoprime F h ℓ, N_P2_coprime (F := F) h n d_b d_d P
        ≤ ∑ _P ∈ primesOfDegCoprime F h ℓ, Fintype.card F ^ (n - min (2 * ℓ) (m / 2)) :=
          Finset.sum_le_sum hperP
      _ = (primesOfDegCoprime F h ℓ).card * Fintype.card F ^ (n - min (2 * ℓ) (m / 2)) := by simp
      _ ≤ Fintype.card F ^ ℓ * Fintype.card F ^ (n - min (2 * ℓ) (m / 2)) :=
          Nat.mul_le_mul_right _ (card_primesOfDegCoprime_le h ℓ)
      _ = Fintype.card F ^ (n + ℓ - min (2 * ℓ) (m / 2)) := by
          rw [← pow_add]
          congr 1; omega
  rw [Real.rpow_natCast]
  unfold sumN_P2
  exact_mod_cast hnat

omit [CharP F 2] in
/-- For fixed `(a, d)` with `a ∈ M_{n - d_b}`, `d ∈ M_{d_d}`, `d_b ≤ d_d`, and `h ≠ 0`,
there are at most `|F| ^ h.natDegree` pairs `(b, c)` with `(a, b, c, d) ∈ sum3Quads F h n d_b d_d`. -/
lemma ncard_sum3_fixed_ad_le {h : F[X]} (hh : h ≠ 0) {n d_b d_d : ℕ} (hbd : d_b ≤ d_d)
    {a d : F[X]} (hd : d ∈ monicOfDegree F d_d) :
    Set.ncard {bc : F[X] × F[X] | (a, bc.1, bc.2, d) ∈ sum3Quads F h n d_b d_d} ≤
      Fintype.card F ^ h.natDegree := by
  set S : Set (F[X] × F[X]) := {bc | (a, bc.1, bc.2, d) ∈ sum3Quads F h n d_b d_d}
  by_cases hS : S.Nonempty
  · obtain ⟨⟨b₀, c₀⟩, ha₀, hb₀, hc₀, _, heq₀, _⟩ := hS
    set g := EuclideanDomain.gcd a d
    have hg_ne : g ≠ 0 := fun h0 ↦ hd.1.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
    have hg_dvd_h : g ∣ h := by
      have hh_eq : h = c₀ * d - a * b₀ := eq_sub_of_add_eq' heq₀
      rw [hh_eq]
      exact dvd_sub (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right a d) c₀)
        (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_left a d) b₀)
    have hg_deg : g.natDegree ≤ h.natDegree := Polynomial.natDegree_le_of_dvd hg_dvd_h hh
    set d' := d / g
    have hd_eq : d = g * d' :=
      (EuclideanDomain.mul_div_cancel' hg_ne (EuclideanDomain.gcd_dvd_right a d)).symm
    have hd'_ne : d' ≠ 0 := fun h0 ↦ hd.1.ne_zero (by rw [hd_eq, h0, mul_zero])
    have hd'_deg : d'.natDegree = d_d - g.natDegree := by
      have h1 := Polynomial.natDegree_mul hg_ne hd'_ne
      rw [← hd_eq, hd.2] at h1
      omega
    have hcop_ad' : IsCoprime (a / g) d' := isCoprime_div_gcd ha₀.1.ne_zero
    let T : Set F[X] := {b ∈ monicOfDegree F d_b | d' ∣ b - b₀}
    have hTfin : T.Finite := (monicOfDegree_finite d_b).subset fun _ hb ↦ hb.1
    have hmaps : Set.MapsTo Prod.fst S T := by
      rintro ⟨b, c⟩ ⟨_, hb, _, _, heq, _⟩
      refine ⟨hb, ?_⟩
      have hmul : a * (b - b₀) = (c - c₀) * d := by linear_combination heq - heq₀
      have ha_eq : a = g * (a / g) :=
        (EuclideanDomain.mul_div_cancel' hg_ne (EuclideanDomain.gcd_dvd_left a d)).symm
      have hdvd : g * d' ∣ g * ((a / g) * (b - b₀)) := by
        rw [← hd_eq, ← mul_assoc, ← ha_eq, hmul]
        exact dvd_mul_left d (c - c₀)
      exact hcop_ad'.symm.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left hg_ne).mp hdvd)
    have hinj : Set.InjOn Prod.fst S := by
      rintro ⟨b₁, c₁⟩ h₁ ⟨b₂, c₂⟩ h₂ hb_eq
      dsimp only at hb_eq
      subst hb_eq
      have hceq : c₁ = c₂ := mul_right_cancel₀ hd.1.ne_zero (by
        rw [← h₁.2.2.2.2.1, ← h₂.2.2.2.2.1])
      subst hceq
      rfl
    calc Set.ncard S
        ≤ Set.ncard T := Set.ncard_le_ncard_of_injOn Prod.fst hmaps hinj hTfin
      _ ≤ Nat.card F ^ (d_b - d'.natDegree) := ncard_monic_dvd_sub_le hd'_ne b₀
      _ = Fintype.card F ^ (d_b - d'.natDegree) := by rw [Nat.card_eq_fintype_card]
      _ ≤ Fintype.card F ^ h.natDegree := Nat.pow_le_pow_right Fintype.card_pos (by omega)
  · rw [Set.not_nonempty_iff_eq_empty.mp hS, Set.ncard_empty]
    exact Nat.zero_le _

/-- **Bound IV (`boundIV_count_le`):**
for `4 ≤ |F|`, `h ≠ 0`, `d_b ≤ d_d`, `d_b + d_d ≤ n`, and any `ℓ : ℕ`,
`sumN_P2_ne_zero h n d_b d_d ℓ ≤ 2 * |F| ^ h.natDegree * |F| ^ ((n + d_d - d_b : ℝ) - ℓ)`.
(Handles arbitrary non-squarefree `d` unconditionally with no extra exponential loss!) -/
theorem boundIV_count_le (hq : 4 ≤ Fintype.card F)
    {h : F[X]} (hh : h ≠ 0) {n d_b d_d ℓ : ℕ}
    (hbd : d_b ≤ d_d) (hsum : d_b + d_d ≤ n) :
    sumN_P2_ne_zero (F := F) h n d_b d_d ℓ ≤
      2 * (Fintype.card F : ℝ) ^ h.natDegree *
        (Fintype.card F : ℝ) ^ (((n + d_d - d_b : ℕ) : ℝ) - (ℓ : ℝ)) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq4 : (4 : ℝ) ≤ q := by simp only [q]; exact_mod_cast hq
  have hqpos : (0 : ℝ) < q := by linarith
  -- If `2 * ℓ > (n - d_b + d_d) / 2`, then `sumN_P2_ne_zero = 0`.
  by_cases h2l_big : (n - d_b + d_d) / 2 < 2 * ℓ
  · have hzero : ∀ P ∈ primesOfDegCoprime F h ℓ, N_P2_coprime_ne_zero (F := F) h n d_b d_d P = 0 := by
      intro P hP
      obtain ⟨hPpr, hPdeg, _⟩ := mem_primesOfDegCoprime.mp hP
      have hempty : {q ∈ sum3Quads F h n d_b d_d |
          IsCoprime P (q.2.1 * q.2.2.2) ∧ wronskianSqrt q.2.2.2 q.1 ≠ 0 ∧
            P ^ 2 ∣ wronskianSqrt q.2.2.2 q.1} = ∅ := by
        ext ⟨a, b, c, d⟩
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hqm _ hQne hP2
        have hle_Q : (wronskianSqrt d a).natDegree ≤ (n - d_b + d_d) / 2 := by
          rcases Nat.even_or_odd ((n - d_b) - d_d) with heven | hodd
          · have hlt := wronskianSqrt_degree_lt_of_even hqm.2.2.2.1 hqm.1 (by omega) heven
            rw [Polynomial.degree_eq_natDegree hQne, Nat.cast_lt] at hlt
            omega
          · have hmon := wronskianSqrt_mem_monicOfDegree_of_odd hqm.2.2.2.1 hqm.1 (by omega) hodd
            rw [hmon.2]
            omega
        have hle_P2 := Polynomial.natDegree_le_of_dvd hP2 hQne
        rw [Polynomial.natDegree_pow, hPdeg] at hle_P2
        omega
      unfold N_P2_coprime_ne_zero
      rw [hempty, Set.ncard_empty]
    unfold sumN_P2_ne_zero
    rw [Finset.sum_eq_zero fun P hP ↦ by simp [hzero P hP]]
    positivity
  · push Not at h2l_big
    -- Note `2 * ℓ ≤ n - d_b` since `d_d ≤ n - d_b`.
    have h2l_le_na : 2 * ℓ ≤ n - d_b := by omega
    have hperP : ∀ P ∈ primesOfDegCoprime F h ℓ,
        (N_P2_coprime_ne_zero (F := F) h n d_b d_d P : ℝ) ≤
          2 * q ^ h.natDegree * q ^ (d_d + (n - d_b - 2 * ℓ)) := by
      intro P hP
      obtain ⟨hPpr, hPdeg, _⟩ := mem_primesOfDegCoprime.mp hP
      let S := {x ∈ sum3Quads F h n d_b d_d |
        IsCoprime P (x.2.1 * x.2.2.2) ∧ wronskianSqrt x.2.2.2 x.1 ≠ 0 ∧
          P ^ 2 ∣ wronskianSqrt x.2.2.2 x.1}
      -- Stratify by `s_d = g_d.natDegree` in `d = g_d ^ 2 * d_til` (`d_til` squarefree).
      let Piece : ℕ → Set (F[X] × F[X] × F[X] × F[X]) := fun s_d ↦
        {x ∈ S | ∃ g_d d_til : F[X], g_d ∈ monicOfDegree F s_d ∧
          d_til ∈ monicOfDegree F (d_d - 2 * s_d) ∧ Squarefree d_til ∧
          x.2.2.2 = g_d ^ 2 * d_til}
      have hcover : S ⊆ ⋃ s_d ∈ (Finset.range (d_d / 2 + 1) : Set ℕ), Piece s_d := by
        intro x hx
        obtain ⟨g_d, d_til, hg_m, hdt_m, hdt_sqf, hd_eq, _, hdeg_sum, _⟩ :=
          exists_sq_mul_squarefree hx.1.2.2.2.1.1
        rw [hx.1.2.2.2.1.2] at hdeg_sum
        have hs_mem : g_d.natDegree ∈ Finset.range (d_d / 2 + 1) := by
          rw [Finset.mem_range]; omega
        exact Set.mem_iUnion₂.mpr ⟨g_d.natDegree, hs_mem, hx, g_d, d_til,
          ⟨hg_m, rfl⟩, ⟨hdt_m, by omega⟩, hdt_sqf, hd_eq⟩
      have hPfin : ∀ s_d ∈ Finset.range (d_d / 2 + 1), (Piece s_d).Finite :=
        fun _ _ ↦ (sum3Quads_finite h n d_b d_d).subset fun _ hx ↦ hx.1.1
      have hUfin : (⋃ s_d ∈ (Finset.range (d_d / 2 + 1) : Set ℕ), Piece s_d).Finite :=
        (Finset.range (d_d / 2 + 1)).finite_toSet.biUnion hPfin
      have hpiece_nat : ∀ s_d ∈ Finset.range (d_d / 2 + 1),
          Set.ncard (Piece s_d) ≤
            Fintype.card F ^ h.natDegree * Fintype.card F ^ (d_d - s_d) *
              Fintype.card F ^ (n - d_b - 2 * ℓ) := by
        intro s_d hs_d
        have hs_le : 2 * s_d ≤ d_d := by rw [Finset.mem_range] at hs_d; omega
        let Gfin : Finset F[X] := (monicOfDegree_finite (F := F) s_d).toFinset
        let Dtfin : Finset F[X] := (monicOfDegree_finite (F := F) (d_d - 2 * s_d)).toFinset
        let GD : Finset (F[X] × F[X]) := Gfin ×ˢ Dtfin
        let fib : F[X] × F[X] → Set (F[X] × F[X] × F[X] × F[X]) := fun gd ↦
          {x ∈ S | Squarefree gd.2 ∧ x.2.2.2 = gd.1 ^ 2 * gd.2}
        have hcov_s : Piece s_d ⊆ ⋃ gd ∈ (GD : Set _), fib gd := by
          rintro x ⟨hx, g_d, d_til, hg_d, hdt, hdt_sqf, hd_eq⟩
          refine Set.mem_iUnion₂.mpr ⟨(g_d, d_til), ?_, hx, hdt_sqf, hd_eq⟩
          exact Finset.mem_product.mpr
            ⟨(monicOfDegree_finite s_d).mem_toFinset.mpr hg_d,
             (monicOfDegree_finite (d_d - 2 * s_d)).mem_toFinset.mpr hdt⟩
        have hff : ∀ gd ∈ GD, (fib gd).Finite :=
          fun _ _ ↦ (sum3Quads_finite h n d_b d_d).subset fun _ hx ↦ hx.1.1
        have hUfin_s : (⋃ gd ∈ (GD : Set _), fib gd).Finite := GD.finite_toSet.biUnion hff
        calc Set.ncard (Piece s_d)
            ≤ Set.ncard (⋃ gd ∈ (GD : Set _), fib gd) := Set.ncard_le_ncard hcov_s hUfin_s
          _ ≤ ∑ gd ∈ GD, Set.ncard (fib gd) := ncard_biUnion_finset_le' GD fib hff
          _ ≤ ∑ _gd ∈ GD, Fintype.card F ^ (n - d_b - 2 * ℓ) * Fintype.card F ^ h.natDegree := by
              refine Finset.sum_le_sum fun ⟨g_d, d_til⟩ hgd ↦ ?_
              have hg_d : g_d ∈ monicOfDegree F s_d :=
                (monicOfDegree_finite s_d).mem_toFinset.mp (Finset.mem_product.mp hgd).1
              have hdt : d_til ∈ monicOfDegree F (d_d - 2 * s_d) :=
                (monicOfDegree_finite (d_d - 2 * s_d)).mem_toFinset.mp (Finset.mem_product.mp hgd).2
              by_cases hcond : Squarefree d_til ∧ IsCoprime P (g_d ^ 2 * d_til)
              · set d : F[X] := g_d ^ 2 * d_til
                have hd : d ∈ monicOfDegree F d_d := by
                  refine ⟨(hg_d.1.pow 2).mul hdt.1, ?_⟩
                  rw [Polynomial.natDegree_mul (hg_d.1.pow 2).ne_zero hdt.1.ne_zero,
                    Polynomial.natDegree_pow, hg_d.2, hdt.2]
                  omega
                -- Split `fib (g_d, d_til)` by `a ∈ Aset`.
                let Aset : Set F[X] :=
                  {a ∈ monicOfDegree F (n - d_b) |
                    wronskianSqrt d_til a ≠ 0 ∧ P ^ 2 ∣ wronskianSqrt d_til a}
                have hAfin : Aset.Finite := (monicOfDegree_finite (n - d_b)).subset fun _ h ↦ h.1
                let Afin : Finset F[X] := hAfin.toFinset
                let fibA : F[X] → Set (F[X] × F[X] × F[X] × F[X]) := fun a ↦
                  {x ∈ fib (g_d, d_til) | x.1 = a}
                have hcovA : fib (g_d, d_til) ⊆ ⋃ a ∈ (Afin : Set F[X]), fibA a := by
                  rintro x ⟨⟨hx, hcopP, hQne, hP2⟩, _, hd_eq⟩
                  have hfac : wronskianSqrt x.2.2.2 x.1 = g_d * wronskianSqrt d_til x.1 :=
                    wronskian_factor_sq hd_eq
                  rw [hfac] at hQne hP2
                  have hQtne : wronskianSqrt d_til x.1 ≠ 0 := right_ne_zero_of_mul hQne
                  have hP_cop_g : IsCoprime (P ^ 2) g_d := by
                    have h1 : IsCoprime P (g_d ^ 2) := IsCoprime.of_mul_right_left hcond.2
                    rw [pow_two] at h1
                    exact (IsCoprime.of_mul_right_left h1).pow_left
                  have hP2_dt : P ^ 2 ∣ wronskianSqrt d_til x.1 :=
                    hP_cop_g.dvd_of_dvd_mul_left hP2
                  exact Set.mem_iUnion₂.mpr ⟨x.1, hAfin.mem_toFinset.mpr ⟨hx.1, hQtne, hP2_dt⟩,
                    ⟨⟨hx, hcopP, hfac ▸ hQne, hfac ▸ hP2⟩, hcond.1, hd_eq⟩, rfl⟩
                have hffA : ∀ a ∈ Afin, (fibA a).Finite :=
                  fun _ _ ↦ (sum3Quads_finite h n d_b d_d).subset fun _ hx ↦ hx.1.1.1
                have hUfinA : (⋃ a ∈ (Afin : Set F[X]), fibA a).Finite :=
                  Afin.finite_toSet.biUnion hffA
                have hA_card : Afin.card ≤ Fintype.card F ^ (n - d_b - 2 * ℓ) := by
                  rw [← Set.ncard_coe_finset, hAfin.coe_toFinset]
                  have hb := ncard_monic_wronskianSqrt_dvd_ne_zero_le (F := F) hdt hcond.1
                    (N := n - d_b) (by omega) (hPpr.1.pow 2).ne_zero
                  rw [Polynomial.natDegree_pow, hPdeg, Nat.card_eq_fintype_card] at hb
                  exact hb.trans (by split_ifs <;> [exact Nat.zero_le _; exact le_rfl])
                calc Set.ncard (fib (g_d, d_til))
                    ≤ Set.ncard (⋃ a ∈ (Afin : Set F[X]), fibA a) := Set.ncard_le_ncard hcovA hUfinA
                  _ ≤ ∑ a ∈ Afin, Set.ncard (fibA a) := ncard_biUnion_finset_le' Afin fibA hffA
                  _ ≤ ∑ _a ∈ Afin, Fintype.card F ^ h.natDegree := by
                      refine Finset.sum_le_sum fun a _ ↦ ?_
                      let Sbc : Set (F[X] × F[X]) :=
                        {bc | (a, bc.1, bc.2, d) ∈ sum3Quads F h n d_b d_d}
                      have hSbc_fin : Sbc.Finite :=
                        ((monicOfDegree_finite _).prod (monicOfDegree_finite _)).subset
                          fun bc hbc ↦ ⟨hbc.2.1, hbc.2.2.1⟩
                      have hmaps : Set.MapsTo (fun x : F[X] × F[X] × F[X] × F[X] ↦ (x.2.1, x.2.2.1))
                          (fibA a) Sbc := by
                        rintro ⟨a', b, c, d'⟩ ⟨⟨⟨hx, _, _, _⟩, _, hd_eq⟩, ha_eq⟩
                        change (a, b, c, d) ∈ sum3Quads F h n d_b d_d
                        have ha' : a' = a := ha_eq
                        have hd' : d' = d := hd_eq
                        rwa [← ha', ← hd']
                      have hinj : Set.InjOn (fun x : F[X] × F[X] × F[X] × F[X] ↦ (x.2.1, x.2.2.1))
                          (fibA a) := by
                        rintro ⟨a₁, b₁, c₁, d₁⟩ ⟨⟨_, _, hd₁⟩, ha₁⟩ ⟨a₂, b₂, c₂, d₂⟩ ⟨⟨_, _, hd₂⟩, ha₂⟩ he
                        have hb_eq : b₁ = b₂ := congrArg Prod.fst he
                        have hc_eq : c₁ = c₂ := congrArg Prod.snd he
                        have ha_eq : a₁ = a₂ := ha₁.trans ha₂.symm
                        have hd_eq : d₁ = d₂ := hd₁.trans hd₂.symm
                        subst ha_eq; subst hb_eq; subst hc_eq; subst hd_eq
                        rfl
                      exact (Set.ncard_le_ncard_of_injOn _ hmaps hinj hSbc_fin).trans
                        (ncard_sum3_fixed_ad_le hh hbd hd)
                  _ = Afin.card * Fintype.card F ^ h.natDegree := by simp
                  _ ≤ Fintype.card F ^ (n - d_b - 2 * ℓ) * Fintype.card F ^ h.natDegree :=
                      Nat.mul_le_mul_right _ hA_card
              · have hempty : fib (g_d, d_til) = ∅ := by
                  ext x
                  simp only [fib, S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
                  rintro ⟨_, hcopP, _, _⟩ hsqf hd_eq
                  exact hcond ⟨hsqf, hd_eq ▸ IsCoprime.of_mul_right_right hcopP⟩
                rw [hempty, Set.ncard_empty]
                exact Nat.zero_le _
          _ = GD.card * (Fintype.card F ^ (n - d_b - 2 * ℓ) * Fintype.card F ^ h.natDegree) := by
              simp
          _ = Fintype.card F ^ h.natDegree * Fintype.card F ^ (d_d - s_d) *
                Fintype.card F ^ (n - d_b - 2 * ℓ) := by
              rw [Finset.card_product]
              have hG : Gfin.card = Fintype.card F ^ s_d := by
                rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_monicOfDegree,
                  Nat.card_eq_fintype_card]
              have hDt : Dtfin.card = Fintype.card F ^ (d_d - 2 * s_d) := by
                rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_monicOfDegree,
                  Nat.card_eq_fintype_card]
              rw [hG, hDt, ← pow_add, show s_d + (d_d - 2 * s_d) = d_d - s_d by omega]
              ring
      have hsum_nat : Set.ncard S ≤ ∑ s_d ∈ Finset.range (d_d / 2 + 1), Set.ncard (Piece s_d) :=
        (Set.ncard_le_ncard hcover hUfin).trans (ncard_biUnion_finset_le' _ Piece hPfin)
      have hsum_real : (Set.ncard S : ℝ) ≤
          ∑ s_d ∈ Finset.range (d_d / 2 + 1), (Set.ncard (Piece s_d) : ℝ) := by
        exact_mod_cast hsum_nat
      have hgeom : ∑ s_d ∈ Finset.range (d_d / 2 + 1), q⁻¹ ^ s_d ≤ 2 := by
        have hqinv_le : q⁻¹ ≤ 1 / 2 := by
          rw [one_div]
          exact inv_anti₀ (by norm_num) (by linarith)
        have hsum_half : ∀ N : ℕ, ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ j ≤ 2 := by
          intro N
          have heq : ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ j = 2 - 2 * (1 / 2 : ℝ) ^ N := by
            induction N with
            | zero => simp
            | succ N ih => rw [Finset.sum_range_succ, ih]; ring
          rw [heq]
          have : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ N := by positivity
          linarith
        exact (Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (by positivity) hqinv_le j).trans
          (hsum_half _)
      calc (N_P2_coprime_ne_zero (F := F) h n d_b d_d P : ℝ)
          ≤ ∑ s_d ∈ Finset.range (d_d / 2 + 1), (Set.ncard (Piece s_d) : ℝ) := hsum_real
        _ ≤ ∑ s_d ∈ Finset.range (d_d / 2 + 1),
              q ^ h.natDegree * q ^ (d_d - s_d) * q ^ (n - d_b - 2 * ℓ) := by
            refine Finset.sum_le_sum fun s_d hs_d ↦ ?_
            simp only [q]
            exact_mod_cast hpiece_nat s_d hs_d
        _ = q ^ h.natDegree * q ^ (d_d + (n - d_b - 2 * ℓ)) *
              ∑ s_d ∈ Finset.range (d_d / 2 + 1), q⁻¹ ^ s_d := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s_d hs_d ↦ ?_
            have hs_le : s_d ≤ d_d := by rw [Finset.mem_range] at hs_d; omega
            have hpow_sub : q ^ (d_d - s_d) = q ^ d_d * q⁻¹ ^ s_d := by
              rw [inv_pow, eq_mul_inv_iff_mul_eq₀ (pow_ne_zero s_d hqpos.ne'), ← pow_add,
                Nat.sub_add_cancel hs_le]
            rw [hpow_sub, pow_add]
            ring
        _ ≤ q ^ h.natDegree * q ^ (d_d + (n - d_b - 2 * ℓ)) * 2 :=
            mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ = 2 * q ^ h.natDegree * q ^ (d_d + (n - d_b - 2 * ℓ)) := by ring
    calc sumN_P2_ne_zero (F := F) h n d_b d_d ℓ
        ≤ ∑ _P ∈ primesOfDegCoprime F h ℓ,
            2 * q ^ h.natDegree * q ^ (d_d + (n - d_b - 2 * ℓ)) := Finset.sum_le_sum hperP
      _ = ((primesOfDegCoprime F h ℓ).card : ℝ) *
            (2 * q ^ h.natDegree * q ^ (d_d + (n - d_b - 2 * ℓ))) := by simp
      _ ≤ q ^ ℓ * (2 * q ^ h.natDegree * q ^ (d_d + (n - d_b - 2 * ℓ))) := by
          have hcard : ((primesOfDegCoprime F h ℓ).card : ℝ) ≤ q ^ ℓ := by
            simp only [q]
            exact_mod_cast card_primesOfDegCoprime_le (F := F) h ℓ
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 2 * q ^ h.natDegree * q ^ (((n + d_d - d_b : ℕ) : ℝ) - (ℓ : ℝ)) := by
          have hpow_eq : q ^ ℓ * q ^ (d_d + (n - d_b - 2 * ℓ)) =
              q ^ (((n + d_d - d_b : ℕ) : ℝ) - (ℓ : ℝ)) := by
            rw [← pow_add, ← Real.rpow_natCast]
            congr 1
            have hsub : ℓ ≤ n + d_d - d_b := by omega
            have hnat_eq : ℓ + (d_d + (n - d_b - 2 * ℓ)) = (n + d_d - d_b) - ℓ := by omega
            rw [hnat_eq, Nat.cast_sub hsub]
          calc q ^ ℓ * (2 * q ^ h.natDegree * q ^ (d_d + (n - d_b - 2 * ℓ)))
              = 2 * q ^ h.natDegree * (q ^ ℓ * q ^ (d_d + (n - d_b - 2 * ℓ))) := by ring
            _ = 2 * q ^ h.natDegree * q ^ (((n + d_d - d_b : ℕ) : ℝ) - (ℓ : ℝ)) := by rw [hpow_eq]

end BoundsI_and_IV

/-! ### Bound II* (`boundIIStar_count_le`) -/

section BoundIIStar

variable {F : Type*} [Field F] [Fintype F]

/-- Finite set of monic divisors of a nonzero polynomial `h`. -/
private noncomputable def monicDivisorsFinset (h : F[X]) : Finset F[X] :=
  if h = 0 then ∅ else ((normalizedFactors h).powerset.map Multiset.prod).toFinset

omit [Fintype F] in
private lemma mem_monicDivisorsFinset {h : F[X]} (hh : h ≠ 0) {g : F[X]} :
    g ∈ monicDivisorsFinset h ↔ g.Monic ∧ g ∣ h := by
  simp only [monicDivisorsFinset, hh, ↓reduceIte, Multiset.mem_toFinset, Multiset.mem_map,
    Multiset.mem_powerset]
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨?_, ?_⟩
    · simpa using Polynomial.monic_multiset_prod_of_monic s id fun P hP ↦
        (mem_primes_of_mem_nf (Multiset.mem_of_le hs hP)).1
    · have hdvd : s.prod ∣ (normalizedFactors h).prod := Multiset.prod_dvd_prod_of_le hs
      rw [prod_normalizedFactors_eq hh] at hdvd
      exact hdvd.trans (normalize_associated h).dvd
  · rintro ⟨hg_mon, hg_dvd⟩
    refine ⟨normalizedFactors g, ?_, ?_⟩
    · exact (dvd_iff_normalizedFactors_le_normalizedFactors hg_mon.ne_zero hh).mp hg_dvd
    · rw [prod_normalizedFactors_eq hg_mon.ne_zero, hg_mon.normalize_eq_self]

omit [Fintype F] in
private lemma card_monicDivisorsFinset_le {h : F[X]} (hh : h ≠ 0) :
    (monicDivisorsFinset h).card ≤ 2 ^ h.natDegree := by
  simp only [monicDivisorsFinset, hh, ↓reduceIte]
  have h1 : ((normalizedFactors h).powerset.map Multiset.prod).toFinset.card ≤
      ((normalizedFactors h).powerset.map Multiset.prod).card := Multiset.toFinset_card_le _
  have h2 : ((normalizedFactors h).powerset.map Multiset.prod).card =
      2 ^ (normalizedFactors h).card := by
    rw [Multiset.card_map, Multiset.card_powerset]
  have h3 : (normalizedFactors h).card ≤ h.natDegree := by
    have hprod : (normalizedFactors h).prod = normalize h := prod_normalizedFactors_eq hh
    have hdeg_norm : (normalize h).natDegree = h.natDegree := by
      have hassoc := normalize_associated h
      exact le_antisymm (Polynomial.natDegree_le_of_dvd hassoc.dvd hh)
        (Polynomial.natDegree_le_of_dvd hassoc.symm.dvd (fun h0 ↦ hh (normalize_eq_zero.mp h0)))
    rw [← hdeg_norm, ← hprod]
    have hdeg_ge : ∀ s : Multiset F[X], (∀ P ∈ s, P ∈ primes F) → s.card ≤ s.prod.natDegree := by
      intro s
      induction s using Multiset.induction_on with
      | empty => intro _; simp
      | cons P s ih =>
        intro hs
        have hP : P ∈ primes F := hs P (Multiset.mem_cons_self P s)
        have hs' : ∀ Q ∈ s, Q ∈ primes F := fun Q hQ ↦ hs Q (Multiset.mem_cons_of_mem hQ)
        have hs_mon : s.prod.Monic := by
          simpa using Polynomial.monic_multiset_prod_of_monic s id fun Q hQ ↦ (hs' Q hQ).1
        rw [Multiset.card_cons, Multiset.prod_cons,
          Polynomial.natDegree_mul hP.1.ne_zero hs_mon.ne_zero]
        have hPpos : 1 ≤ P.natDegree := hP.2.natDegree_pos
        have := ih hs'
        omega
    exact hdeg_ge (normalizedFactors h) fun P hP ↦ mem_primes_of_mem_nf hP
  exact (h1.trans_eq h2).trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) h3)

omit [Fintype F] in
/-- Divisibility by a coprime factor on the left of a residue congruence. -/
private lemma exists_shift_of_isCoprime_dvd {D_mod u R : F[X]} (hcop : IsCoprime D_mod u) :
    ∃ R₀ : F[X], ∀ q : F[X], D_mod ∣ u * q + R → D_mod ∣ q - R₀ := by
  obtain ⟨x, y, hxy⟩ := hcop
  refine ⟨-(y * R), fun q hdvd ↦ ?_⟩
  have h1 : D_mod ∣ y * (u * q + R) := dvd_mul_of_dvd_right hdvd y
  have h2 : q - -(y * R) = y * (u * q + R) + D_mod * (x * q) := by
    linear_combination q * hxy.symm
  rw [h2]
  exact dvd_add h1 (dvd_mul_right D_mod _)

private lemma sum_union_le_nat {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℕ) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  omega

private lemma sum_biUnion_le_nat {ι α : Type*} [DecidableEq α] (s : Finset ι) (t : ι → Finset α)
    (f : α → ℕ) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert his]
    exact (sum_union_le_nat _ _ _).trans (Nat.add_le_add_left ih _)

/-- **Bound II*** (`boundIIStar_count_le`):
for `h ≠ 0`, `d_b ≤ d_d`, `d_b + d_d ≤ n`, and any `ℓ : ℕ`,
`sumN_P2 h n d_b d_d ℓ ≤ |F| ^ (n + ℓ - (d_d - d_b)) + 3 * 2 ^ h.natDegree * (d_b + 1) * |F| ^ h.natDegree * |F| ^ (n + ℓ - min (2 * ℓ) ((n - d_d + d_b) / 2))`.
(Handles arbitrary non-squarefree `b` and non-coprime `(b, c)` unconditionally!) -/
theorem boundIIStar_count_le [CharP F 2]
    {h : F[X]} (hh : h ≠ 0) {n d_b d_d ℓ : ℕ}
    (hbd : d_b ≤ d_d) (hsum : d_b + d_d ≤ n) :
    sumN_P2 (F := F) h n d_b d_d ℓ ≤
      (Fintype.card F : ℝ) ^ ((n + ℓ - (d_d - d_b) : ℕ) : ℝ) +
      3 * (2 : ℝ) ^ h.natDegree * ((d_b : ℝ) + 1) * (Fintype.card F : ℝ) ^ h.natDegree *
        (Fintype.card F : ℝ) ^ ((n + ℓ - min (2 * ℓ) ((n - d_d + d_b) / 2) : ℕ) : ℝ) := by
  set du : ℕ := d_d - d_b
  set K₂ : ℕ := (n - d_d + d_b) / 2
  let Cfin : Finset F[X] := (monicOfDegree_finite (F := F) (n - d_d)).toFinset
  let Gdiv : Finset F[X] := monicDivisorsFinset h
  -- For fixed `P ∈ primesOfDegCoprime F h ℓ` and `(b, c)`, bound the `d`-fiber size.
  let Sbc (P b c : F[X]) : Set F[X] :=
    {d ∈ monicOfDegree F d_d |
      ∃ a : F[X], (a, b, c, d) ∈ sum3Quads F h n d_b d_d ∧
        IsCoprime P (b * d) ∧ P ^ 2 ∣ wronskianSqrt d a}
  let Kset (P b c g : F[X]) : Set F[X] :=
    {u₁ : F[X] | u₁ ≠ 0 ∧ u₁.degree < ((du + g.natDegree : ℕ) : WithBot ℕ) ∧
      P ^ 2 ∣ u₁ * wronskianSqrt b c + polySqrt (Polynomial.derivative (g * h * u₁))}
  have hKfin : ∀ P b c g, (Kset P b c g).Finite := fun P b c g ↦
    (finite_degree_lt (F := F) (du + g.natDegree)).subset fun _ hu ↦ hu.2.1
  have hSbc_le : ∀ P ∈ primesOfDegCoprime F h ℓ, ∀ b ∈ monicOfDegree F d_b,
      ∀ c ∈ monicOfDegree F (n - d_d),
      Set.ncard (Sbc P b c) ≤ 1 + ∑ g ∈ Gdiv, Set.ncard (Kset P b c g) := by
    intro P hP b hb c _
    by_cases hne : (Sbc P b c).Nonempty
    · obtain ⟨d₀, hd₀, a₀, hq₀, hcopP₀, hP2₀⟩ := hne
      set g₀ := normalize (EuclideanDomain.gcd b c)
      have hgc_ne : EuclideanDomain.gcd b c ≠ 0 :=
        fun h0 ↦ hb.1.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
      have hg₀_mon : g₀.Monic := Polynomial.monic_normalize hgc_ne
      have hg₀_dvd_b : g₀ ∣ b := (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_left b c)
      have hg₀_dvd_c : g₀ ∣ c := (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_right b c)
      have hg₀_dvd_h : g₀ ∣ h := by
        have hh_eq : h = c * d₀ - a₀ * b := eq_sub_of_add_eq' hq₀.2.2.2.2.1
        rw [hh_eq]
        exact dvd_sub (dvd_mul_of_dvd_left hg₀_dvd_c d₀) (dvd_mul_of_dvd_right hg₀_dvd_b a₀)
      have hg₀_mem : g₀ ∈ Gdiv := (mem_monicDivisorsFinset hh).mpr ⟨hg₀_mon, hg₀_dvd_h⟩
      set b' := b / g₀
      set c' := c / g₀
      have hb_eq : b = g₀ * b' := (EuclideanDomain.mul_div_cancel' hg₀_mon.ne_zero hg₀_dvd_b).symm
      have hc_eq : c = g₀ * c' := (EuclideanDomain.mul_div_cancel' hg₀_mon.ne_zero hg₀_dvd_c).symm
      have hb'_ne : b' ≠ 0 := fun h0 ↦ hb.1.ne_zero (by rw [hb_eq, h0, mul_zero])
      have hb'_deg : b'.natDegree = d_b - g₀.natDegree := by
        have h1 := Polynomial.natDegree_mul hg₀_mon.ne_zero hb'_ne
        rw [← hb_eq, hb.2] at h1
        omega
      have hcop_bc' : IsCoprime b' c' := by
        obtain ⟨u, hu⟩ := (normalize_associated (EuclideanDomain.gcd b c)).symm
        refine ⟨EuclideanDomain.gcdA b c * (u : F[X]), EuclideanDomain.gcdB b c * (u : F[X]),
          mul_left_cancel₀ hg₀_mon.ne_zero ?_⟩
        have hab := EuclideanDomain.gcd_eq_gcd_ab b c
        calc g₀ * (EuclideanDomain.gcdA b c * (u : F[X]) * b' +
              EuclideanDomain.gcdB b c * (u : F[X]) * c')
            = (g₀ * b' * EuclideanDomain.gcdA b c + g₀ * c' * EuclideanDomain.gcdB b c) *
                (u : F[X]) := by ring
          _ = (b * EuclideanDomain.gcdA b c + c * EuclideanDomain.gcdB b c) * (u : F[X]) := by
              rw [← hb_eq, ← hc_eq]
          _ = EuclideanDomain.gcd b c * (u : F[X]) := by rw [← hab]
          _ = g₀ := hu
          _ = g₀ * 1 := (mul_one g₀).symm
      -- Map `d ∈ Sbc P b c \ {d₀}` to `u₁ = (d - d₀) / b' ∈ Kset P b c g₀`.
      let Sdiff : Set F[X] := Sbc P b c \ {d₀}
      have hb'_dvd : ∀ d ∈ Sdiff, b' ∣ d - d₀ := by
        rintro d ⟨⟨_, a, hq, _, _⟩, _⟩
        have hmul : (a - a₀) * b = c * (d - d₀) := by
          linear_combination hq.2.2.2.2.1 - hq₀.2.2.2.2.1
        have hdvd : g₀ * b' ∣ g₀ * (c' * (d - d₀)) := by
          rw [← hb_eq, ← mul_assoc, ← hc_eq, ← hmul]
          exact dvd_mul_left b (a - a₀)
        exact hcop_bc'.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left hg₀_mon.ne_zero).mp hdvd)
      have hmaps : Set.MapsTo (fun d ↦ (d - d₀) / b') Sdiff (Kset P b c g₀) := by
        rintro d hdS
        obtain ⟨⟨hd, a, hq, hcopP, hP2⟩, hd_ne⟩ := hdS
        set u₁ := (d - d₀) / b'
        have hu_mul : d - d₀ = b' * u₁ :=
          (EuclideanDomain.mul_div_cancel' hb'_ne (hb'_dvd d ⟨⟨hd, a, hq, hcopP, hP2⟩, hd_ne⟩)).symm
        have hu₁_ne : u₁ ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at hu_mul
          exact hd_ne (sub_eq_zero.mp hu_mul)
        have hu₁_deg : u₁.degree < ((du + g₀.natDegree : ℕ) : WithBot ℕ) := by
          have hdeg_d : d.degree = (d_d : WithBot ℕ) := by
            rw [Polynomial.degree_eq_natDegree hd.1.ne_zero, hd.2]
          have hdeg_d0 : d₀.degree = (d_d : WithBot ℕ) := by
            rw [Polynomial.degree_eq_natDegree hd₀.1.ne_zero, hd₀.2]
          have hdeg_sub : (d - d₀).degree < (d_d : WithBot ℕ) := by
            rw [← hdeg_d]
            exact Polynomial.degree_sub_lt_left (hdeg_d.trans hdeg_d0.symm) hd.1.ne_zero
              (by rw [hd.1.leadingCoeff, hd₀.1.leadingCoeff])
          have hsub_ne : d - d₀ ≠ 0 := sub_ne_zero.mpr hd_ne
          rw [Polynomial.degree_eq_natDegree hsub_ne, Nat.cast_lt, hu_mul,
            Polynomial.natDegree_mul hb'_ne hu₁_ne, hb'_deg] at hdeg_sub
          have hg₀_le_db : g₀.natDegree ≤ d_b := by
            rw [← hb.2]; exact Polynomial.natDegree_le_of_dvd hg₀_dvd_b hb.1.ne_zero
          rw [Polynomial.degree_eq_natDegree hu₁_ne, Nat.cast_lt]
          omega
        -- Cross-identity deduction: `P ^ 2 ∣ u₁ * Q₂ + polySqrt ((g₀ * h * u₁)')`.
        have hcross := wronskianSqrt_cross_identity hq.2.2.2.2.1
        have hcross₀ := wronskianSqrt_cross_identity hq₀.2.2.2.2.1
        have hadd : b * (wronskianSqrt d a + wronskianSqrt d₀ a₀) +
            (d - d₀) * wronskianSqrt b c =
            polySqrt (Polynomial.derivative (b * (d - d₀) * h)) := by
          have h1 : b * (wronskianSqrt d a + wronskianSqrt d₀ a₀) +
              (d - d₀) * wronskianSqrt b c =
              (b * wronskianSqrt d a + d * wronskianSqrt b c) +
              (b * wronskianSqrt d₀ a₀ + d₀ * wronskianSqrt b c) := by
            rw [CharTwo.sub_eq_add]; ring
          rw [h1, hcross, hcross₀, ← polySqrt_add, ← map_add, CharTwo.sub_eq_add]
          congr 2; ring
        have hsqrt_fac : polySqrt (Polynomial.derivative (b * (d - d₀) * h)) =
            b' * polySqrt (Polynomial.derivative (g₀ * h * u₁)) := by
          refine poly_sq_injective ?_
          rw [polySqrt_derivative_sq, mul_pow, polySqrt_derivative_sq]
          have hprod : b * (d - d₀) * h = b' ^ 2 * (g₀ * h * u₁) := by
            rw [hb_eq, hu_mul]; ring
          rw [hprod, Polynomial.derivative_mul, derivative_sq_eq_zero, zero_mul, zero_add]
        have hb'_mul : b * (wronskianSqrt d a + wronskianSqrt d₀ a₀) =
            b' * (u₁ * wronskianSqrt b c + polySqrt (Polynomial.derivative (g₀ * h * u₁))) := by
          have h2 : b * (wronskianSqrt d a + wronskianSqrt d₀ a₀) =
              (d - d₀) * wronskianSqrt b c + polySqrt (Polynomial.derivative (b * (d - d₀) * h)) := by
            calc b * (wronskianSqrt d a + wronskianSqrt d₀ a₀)
                = (b * (wronskianSqrt d a + wronskianSqrt d₀ a₀) +
                    (d - d₀) * wronskianSqrt b c) + (d - d₀) * wronskianSqrt b c := by
                  rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
              _ = polySqrt (Polynomial.derivative (b * (d - d₀) * h)) +
                    (d - d₀) * wronskianSqrt b c := by rw [hadd]
              _ = (d - d₀) * wronskianSqrt b c +
                    polySqrt (Polynomial.derivative (b * (d - d₀) * h)) := add_comm _ _
          rw [h2, hsqrt_fac, hu_mul]
          ring
        have hP2_lhs : P ^ 2 ∣ b' * (u₁ * wronskianSqrt b c +
            polySqrt (Polynomial.derivative (g₀ * h * u₁))) := by
          rw [← hb'_mul]
          exact dvd_mul_of_dvd_right (dvd_add hP2 hP2₀) b
        have hP_cop_b' : IsCoprime (P ^ 2) b' := by
          have hPb : IsCoprime P b := IsCoprime.of_mul_right_left hcopP₀
          rw [hb_eq] at hPb
          exact (IsCoprime.of_mul_right_right hPb).pow_left
        exact ⟨hu₁_ne, hu₁_deg, hP_cop_b'.dvd_of_dvd_mul_left hP2_lhs⟩
      have hinj : Set.InjOn (fun d ↦ (d - d₀) / b') Sdiff := by
        intro d₁ hd₁ d₂ hd₂ heq
        dsimp only at heq
        have h1 : d₁ - d₀ = b' * ((d₁ - d₀) / b') :=
          (EuclideanDomain.mul_div_cancel' hb'_ne (hb'_dvd d₁ hd₁)).symm
        have h2 : d₂ - d₀ = b' * ((d₂ - d₀) / b') :=
          (EuclideanDomain.mul_div_cancel' hb'_ne (hb'_dvd d₂ hd₂)).symm
        exact sub_left_inj.mp (by rw [h1, h2, heq])
      have hSfin : (Sbc P b c).Finite := (monicOfDegree_finite d_d).subset fun _ h ↦ h.1
      have hsplit : Set.ncard (Sbc P b c) ≤ 1 + Set.ncard Sdiff := by
        have hunion : Sbc P b c ⊆ {d₀} ∪ Sdiff := by
          intro d hd
          by_cases he : d = d₀
          · exact Or.inl he
          · exact Or.inr ⟨hd, he⟩
        calc Set.ncard (Sbc P b c)
            ≤ Set.ncard ({d₀} ∪ Sdiff) :=
              Set.ncard_le_ncard hunion ((Set.finite_singleton d₀).union (hSfin.subset Set.sdiff_subset))
          _ ≤ Set.ncard ({d₀} : Set F[X]) + Set.ncard Sdiff := Set.ncard_union_le _ _
          _ = 1 + Set.ncard Sdiff := by rw [Set.ncard_singleton]
      have hK_le : Set.ncard Sdiff ≤ Set.ncard (Kset P b c g₀) :=
        Set.ncard_le_ncard_of_injOn _ hmaps hinj (hKfin P b c g₀)
      have hsingle : Set.ncard (Kset P b c g₀) ≤ ∑ g ∈ Gdiv, Set.ncard (Kset P b c g) :=
        Finset.single_le_sum (f := fun g ↦ Set.ncard (Kset P b c g))
          (fun _ _ ↦ Nat.zero_le _) hg₀_mem
      omega
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]
      exact Nat.zero_le _
  -- For fixed `P, b, g`, sum `Set.ncard (Kset P b c g)` over `c ∈ Cfin` by swapping with `u₁`.
  have hsum_c_K : ∀ P ∈ primesOfDegCoprime F h ℓ, ∀ s_b : ℕ, 2 * s_b ≤ d_b →
      ∀ g_b ∈ monicOfDegree F s_b, ∀ b_til ∈ monicOfDegree F (d_b - 2 * s_b),
      Squarefree b_til → IsCoprime P (g_b ^ 2 * b_til) →
      ∀ g ∈ Gdiv,
      ∑ c ∈ Cfin, Set.ncard (Kset P (g_b ^ 2 * b_til) c g) ≤
        3 * Fintype.card F ^ h.natDegree *
          Fintype.card F ^ ((n - d_b) + s_b - min (2 * ℓ) K₂) := by
    intro P hP s_b hs_b g_b hg_b b_til hb_til hbt_sqf hPcop g hg
    obtain ⟨hPpr, hPdeg, _⟩ := mem_primesOfDegCoprime.mp hP
    have hg_deg : g.natDegree ≤ h.natDegree :=
      Polynomial.natDegree_le_of_dvd ((mem_monicDivisorsFinset hh).mp hg).2 hh
    set b : F[X] := g_b ^ 2 * b_til
    have hP_cop_gb : IsCoprime P g_b := by
      have h1 : IsCoprime P (g_b ^ 2) := IsCoprime.of_mul_right_left hPcop
      rw [pow_two] at h1
      exact IsCoprime.of_mul_right_left h1
    let Uset : Set F[X] :=
      {u₁ : F[X] | u₁ ≠ 0 ∧ u₁.degree < ((du + g.natDegree : ℕ) : WithBot ℕ)}
    have hUfin_set : Uset.Finite :=
      (finite_degree_lt (F := F) (du + g.natDegree)).subset fun _ hu ↦ hu.2
    let Ufin : Finset F[X] := hUfin_set.toFinset
    -- Swap the double sum over `(c, u₁)`.
    have hswap : ∑ c ∈ Cfin, Set.ncard (Kset P b c g) =
        ∑ u₁ ∈ Ufin, Set.ncard {c ∈ monicOfDegree F (n - d_d) |
          P ^ 2 ∣ u₁ * wronskianSqrt b c + polySqrt (Polynomial.derivative (g * h * u₁))} := by
      have h1 : ∀ c ∈ Cfin, Set.ncard (Kset P b c g) =
          ∑ u₁ ∈ Ufin, if P ^ 2 ∣ u₁ * wronskianSqrt b c +
              polySqrt (Polynomial.derivative (g * h * u₁)) then 1 else 0 := by
        intro c _
        rw [← Finset.card_filter, ← Set.ncard_coe_finset]
        congr 1
        ext u₁
        simp only [Finset.coe_filter, Set.mem_ofPred_eq, Ufin,
          Set.Finite.mem_toFinset, Uset, Kset]
        tauto
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
      rw [← Finset.card_filter, ← Set.ncard_coe_finset]
      congr 1
      ext c
      simp [Cfin]
    rw [hswap]
    -- Split `Ufin` into `U₀` (`¬ P ∣ u₁`), `U₁` (`P ∣ u₁ ∧ ¬ P ^ 2 ∣ u₁`), `U₂` (`P ^ 2 ∣ u₁`).
    let U₀ := Ufin.filter (fun u₁ ↦ ¬ P ∣ u₁)
    let U₁ := Ufin.filter (fun u₁ ↦ P ∣ u₁ ∧ ¬ P ^ 2 ∣ u₁)
    let U₂ := Ufin.filter (fun u₁ ↦ P ^ 2 ∣ u₁)
    have hpart : ∀ f : F[X] → ℕ,
        ∑ u₁ ∈ Ufin, f u₁ ≤ (∑ u₁ ∈ U₀, f u₁) + (∑ u₁ ∈ U₁, f u₁) + (∑ u₁ ∈ U₂, f u₁) := by
      intro f
      have hsub : Ufin ⊆ (U₀ ∪ U₁) ∪ U₂ := by
        intro u₁ hu₁
        simp only [U₀, U₁, U₂, Finset.mem_union, Finset.mem_filter]
        by_cases h1 : P ∣ u₁
        · by_cases h2 : P ^ 2 ∣ u₁
          · exact Or.inr ⟨hu₁, h2⟩
          · exact Or.inl (Or.inr ⟨hu₁, h1, h2⟩)
        · exact Or.inl (Or.inl ⟨hu₁, h1⟩)
      calc ∑ u₁ ∈ Ufin, f u₁
          ≤ ∑ u₁ ∈ (U₀ ∪ U₁) ∪ U₂, f u₁ := Finset.sum_le_sum_of_subset hsub
        _ ≤ (∑ u₁ ∈ U₀ ∪ U₁, f u₁) + ∑ u₁ ∈ U₂, f u₁ := sum_union_le_nat (U₀ ∪ U₁) U₂ f
        _ ≤ (∑ u₁ ∈ U₀, f u₁) + (∑ u₁ ∈ U₁, f u₁) + ∑ u₁ ∈ U₂, f u₁ :=
            Nat.add_le_add_right (sum_union_le_nat U₀ U₁ f) _
    set K₂_til : ℕ := ((n - d_d) + (d_b - 2 * s_b)) / 2
    have hK₂_til_eq : K₂_til = K₂ - s_b := by omega
    have hmin_ge : min (2 * ℓ) K₂ - s_b ≤ min (2 * ℓ) K₂_til := by omega
    -- Bound on `U₀`:
    have hU₀_le : ∑ u₁ ∈ U₀, Set.ncard {c ∈ monicOfDegree F (n - d_d) |
          P ^ 2 ∣ u₁ * wronskianSqrt b c + polySqrt (Polynomial.derivative (g * h * u₁))} ≤
        Fintype.card F ^ h.natDegree * Fintype.card F ^ ((n - d_b) + s_b - min (2 * ℓ) K₂) := by
      have hterm : ∀ u₁ ∈ U₀, Set.ncard {c ∈ monicOfDegree F (n - d_d) |
            P ^ 2 ∣ u₁ * wronskianSqrt b c + polySqrt (Polynomial.derivative (g * h * u₁))} ≤
          Fintype.card F ^ ((n - d_d) - min (2 * ℓ) K₂_til) := by
        intro u₁ hu₁
        have hnotP : ¬ P ∣ u₁ := (Finset.mem_filter.mp hu₁).2
        have hP_cop_u : IsCoprime P u₁ := (dvd_or_isCoprime_of_mem_primes hPpr u₁).resolve_left hnotP
        have hcop_P2 : IsCoprime (P ^ 2) (u₁ * g_b) := (hP_cop_u.mul_right hP_cop_gb).pow_left
        obtain ⟨R₀, hR₀⟩ := exists_shift_of_isCoprime_dvd (R := polySqrt (Polynomial.derivative (g * h * u₁))) hcop_P2
        have hsub : {c ∈ monicOfDegree F (n - d_d) |
              P ^ 2 ∣ u₁ * wronskianSqrt b c + polySqrt (Polynomial.derivative (g * h * u₁))} ⊆
            {c ∈ monicOfDegree F (n - d_d) | P ^ 2 ∣ wronskianSqrt b_til c - R₀} := by
          intro c ⟨hc, hdvd⟩
          refine ⟨hc, hR₀ (wronskianSqrt b_til c) ?_⟩
          have hfac : wronskianSqrt b c = g_b * wronskianSqrt b_til c := wronskian_factor_sq rfl
          rw [hfac, ← mul_assoc] at hdvd
          exact hdvd
        have hfin : ({c ∈ monicOfDegree F (n - d_d) | P ^ 2 ∣ wronskianSqrt b_til c - R₀}).Finite :=
          (monicOfDegree_finite _).subset fun _ hc ↦ hc.1
        have hbound := ncard_monic_wronskianSqrt_dvd_sub_le (F := F) hb_til hbt_sqf
          (N := n - d_d) (by omega) (hPpr.1.pow 2).ne_zero R₀
        rw [Polynomial.natDegree_pow, hPdeg, Nat.card_eq_fintype_card] at hbound
        exact (Set.ncard_le_ncard hsub hfin).trans hbound
      have hU₀_card : U₀.card ≤ Fintype.card F ^ (du + g.natDegree) := by
        have hsub : (U₀ : Set F[X]) ⊆ {p : F[X] | p.degree < ((du + g.natDegree : ℕ) : WithBot ℕ)} := by
          intro u₁ hu₁
          have h1 := (Finset.mem_filter.mp hu₁).1
          exact (hUfin_set.mem_toFinset.mp h1).2
        have h1 := Set.ncard_le_ncard hsub (finite_degree_lt (F := F) (du + g.natDegree))
        rwa [Set.ncard_coe_finset, ncard_degree_lt, Nat.card_eq_fintype_card] at h1
      calc ∑ u₁ ∈ U₀, Set.ncard {c ∈ monicOfDegree F (n - d_d) |
              P ^ 2 ∣ u₁ * wronskianSqrt b c + polySqrt (Polynomial.derivative (g * h * u₁))}
          ≤ ∑ _u₁ ∈ U₀, Fintype.card F ^ ((n - d_d) - min (2 * ℓ) K₂_til) := Finset.sum_le_sum hterm
        _ = U₀.card * Fintype.card F ^ ((n - d_d) - min (2 * ℓ) K₂_til) := by simp
        _ ≤ Fintype.card F ^ (du + g.natDegree) *
              Fintype.card F ^ ((n - d_d) - min (2 * ℓ) K₂_til) := Nat.mul_le_mul_right _ hU₀_card
        _ = Fintype.card F ^ (du + g.natDegree + ((n - d_d) - min (2 * ℓ) K₂_til)) :=
            (pow_add _ _ _).symm
        _ ≤ Fintype.card F ^ (h.natDegree + ((n - d_b) + s_b - min (2 * ℓ) K₂)) :=
            Nat.pow_le_pow_right Fintype.card_pos (by omega)
        _ = Fintype.card F ^ h.natDegree *
              Fintype.card F ^ ((n - d_b) + s_b - min (2 * ℓ) K₂) := pow_add _ _ _
    -- Bound on `U₁`:
    have hU₁_le : ∑ u₁ ∈ U₁, Set.ncard {c ∈ monicOfDegree F (n - d_d) |
          P ^ 2 ∣ u₁ * wronskianSqrt b c + polySqrt (Polynomial.derivative (g * h * u₁))} ≤
        Fintype.card F ^ h.natDegree * Fintype.card F ^ ((n - d_b) + s_b - min (2 * ℓ) K₂) := by
      by_cases hl_gt : du + g.natDegree ≤ ℓ
      · have hU₁_emp : U₁ = ∅ := by
          ext u₁
          simp only [U₁, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hu₁ hPd _
          have hu_mem := hUfin_set.mem_toFinset.mp hu₁
          have hle := Polynomial.natDegree_le_of_dvd hPd hu_mem.1
          have hlt : u₁.natDegree < du + g.natDegree := by
            have := hu_mem.2
            rwa [Polynomial.degree_eq_natDegree hu_mem.1, Nat.cast_lt] at this
          omega
        rw [hU₁_emp, Finset.sum_empty]
        exact Nat.zero_le _
      · push Not at hl_gt
        have hterm : ∀ u₁ ∈ U₁, Set.ncard {c ∈ monicOfDegree F (n - d_d) |
              P ^ 2 ∣ u₁ * wronskianSqrt b c + polySqrt (Polynomial.derivative (g * h * u₁))} ≤
            Fintype.card F ^ ((n - d_d) - min ℓ K₂_til) := by
          intro u₁ hu₁
          obtain ⟨hPd, hP2_not⟩ := (Finset.mem_filter.mp hu₁).2
          obtain ⟨u₂, rfl⟩ := hPd
          have hnotP_u2 : ¬ P ∣ u₂ := fun h2 ↦ hP2_not (by rw [pow_two]; exact mul_dvd_mul_left P h2)
          have hcop_P : IsCoprime P (u₂ * g_b) :=
            ((dvd_or_isCoprime_of_mem_primes hPpr u₂).resolve_left hnotP_u2).mul_right hP_cop_gb
          by_cases hPR : P ∣ polySqrt (Polynomial.derivative (g * h * (P * u₂)))
          · obtain ⟨R', hR'⟩ := hPR
            obtain ⟨R₀, hR₀⟩ := exists_shift_of_isCoprime_dvd (R := R') hcop_P
            have hsub : {c ∈ monicOfDegree F (n - d_d) |
                  P ^ 2 ∣ P * u₂ * wronskianSqrt b c +
                    polySqrt (Polynomial.derivative (g * h * (P * u₂)))} ⊆
                {c ∈ monicOfDegree F (n - d_d) | P ∣ wronskianSqrt b_til c - R₀} := by
              intro c ⟨hc, hdvd⟩
              refine ⟨hc, hR₀ (wronskianSqrt b_til c) ?_⟩
              have hfac : wronskianSqrt b c = g_b * wronskianSqrt b_til c := wronskian_factor_sq rfl
              rw [hfac, hR', pow_two] at hdvd
              have hrew : P * u₂ * (g_b * wronskianSqrt b_til c) + P * R' =
                  P * (u₂ * g_b * wronskianSqrt b_til c + R') := by ring
              rw [hrew] at hdvd
              exact (mul_dvd_mul_iff_left hPpr.1.ne_zero).mp hdvd
            have hfin : ({c ∈ monicOfDegree F (n - d_d) | P ∣ wronskianSqrt b_til c - R₀}).Finite :=
              (monicOfDegree_finite _).subset fun _ hc ↦ hc.1
            have hbound := ncard_monic_wronskianSqrt_dvd_sub_le (F := F) hb_til hbt_sqf
              (N := n - d_d) (by omega) hPpr.1.ne_zero R₀
            rw [hPdeg, Nat.card_eq_fintype_card] at hbound
            exact (Set.ncard_le_ncard hsub hfin).trans hbound
          · have hempty : {c ∈ monicOfDegree F (n - d_d) |
                P ^ 2 ∣ P * u₂ * wronskianSqrt b c +
                  polySqrt (Polynomial.derivative (g * h * (P * u₂)))} = ∅ := by
              ext c
              simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
              intro _ hdvd
              have hP_sum : P ∣ P * u₂ * wronskianSqrt b c +
                  polySqrt (Polynomial.derivative (g * h * (P * u₂))) :=
                (dvd_pow_self P (by decide : 2 ≠ 0)).trans hdvd
              have hP_left : P ∣ P * u₂ * wronskianSqrt b c := by
                rw [mul_assoc]; exact dvd_mul_right P _
              exact hPR ((dvd_add_right hP_left).mp hP_sum)
            rw [hempty, Set.ncard_empty]
            exact Nat.zero_le _
        have hU₁_card : U₁.card ≤ Fintype.card F ^ (du + g.natDegree - ℓ) := by
          have hsub : (U₁ : Set F[X]) ⊆
              {p : F[X] | p.degree < ((du + g.natDegree : ℕ) : WithBot ℕ) ∧ P ∣ p} := by
            intro u₁ hu₁
            have h1 := Finset.mem_filter.mp hu₁
            exact ⟨(hUfin_set.mem_toFinset.mp h1.1).2, h1.2.1⟩
          have hfin : ({p : F[X] | p.degree < ((du + g.natDegree : ℕ) : WithBot ℕ) ∧ P ∣ p}).Finite :=
            (finite_degree_lt (F := F) (du + g.natDegree)).subset fun _ h ↦ h.1
          have h1 := Set.ncard_le_ncard hsub hfin
          rwa [Set.ncard_coe_finset, ncard_degreeLT_dvd hPpr.1.ne_zero, hPdeg,
            Nat.card_eq_fintype_card] at h1
        calc ∑ u₁ ∈ U₁, Set.ncard {c ∈ monicOfDegree F (n - d_d) |
                P ^ 2 ∣ u₁ * wronskianSqrt b c + polySqrt (Polynomial.derivative (g * h * u₁))}
            ≤ ∑ _u₁ ∈ U₁, Fintype.card F ^ ((n - d_d) - min ℓ K₂_til) := Finset.sum_le_sum hterm
          _ = U₁.card * Fintype.card F ^ ((n - d_d) - min ℓ K₂_til) := by simp
          _ ≤ Fintype.card F ^ (du + g.natDegree - ℓ) *
                Fintype.card F ^ ((n - d_d) - min ℓ K₂_til) := Nat.mul_le_mul_right _ hU₁_card
          _ = Fintype.card F ^ ((du + g.natDegree - ℓ) + ((n - d_d) - min ℓ K₂_til)) :=
              (pow_add _ _ _).symm
          _ ≤ Fintype.card F ^ (h.natDegree + ((n - d_b) + s_b - min (2 * ℓ) K₂)) :=
              Nat.pow_le_pow_right Fintype.card_pos (by omega)
          _ = Fintype.card F ^ h.natDegree *
                Fintype.card F ^ ((n - d_b) + s_b - min (2 * ℓ) K₂) := pow_add _ _ _
    -- Bound on `U₂`:
    have hU₂_le : ∑ u₁ ∈ U₂, Set.ncard {c ∈ monicOfDegree F (n - d_d) |
          P ^ 2 ∣ u₁ * wronskianSqrt b c + polySqrt (Polynomial.derivative (g * h * u₁))} ≤
        Fintype.card F ^ h.natDegree * Fintype.card F ^ ((n - d_b) + s_b - min (2 * ℓ) K₂) := by
      by_cases h2l_gt : du + g.natDegree ≤ 2 * ℓ
      · have hU₂_emp : U₂ = ∅ := by
          ext u₁
          simp only [U₂, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hu₁ hP2d
          have hu_mem := hUfin_set.mem_toFinset.mp hu₁
          have hle := Polynomial.natDegree_le_of_dvd hP2d hu_mem.1
          rw [Polynomial.natDegree_pow, hPdeg] at hle
          have hlt : u₁.natDegree < du + g.natDegree := by
            have := hu_mem.2
            rwa [Polynomial.degree_eq_natDegree hu_mem.1, Nat.cast_lt] at this
          omega
        rw [hU₂_emp, Finset.sum_empty]
        exact Nat.zero_le _
      · push Not at h2l_gt
        have hU₂_card : U₂.card ≤ Fintype.card F ^ (du + g.natDegree - 2 * ℓ) := by
          have hsub : (U₂ : Set F[X]) ⊆
              {p : F[X] | p.degree < ((du + g.natDegree : ℕ) : WithBot ℕ) ∧ P ^ 2 ∣ p} := by
            intro u₁ hu₁
            have h1 := Finset.mem_filter.mp hu₁
            exact ⟨(hUfin_set.mem_toFinset.mp h1.1).2, h1.2⟩
          have hfin : ({p : F[X] | p.degree < ((du + g.natDegree : ℕ) : WithBot ℕ) ∧ P ^ 2 ∣ p}).Finite :=
            (finite_degree_lt (F := F) (du + g.natDegree)).subset fun _ h ↦ h.1
          have h1 := Set.ncard_le_ncard hsub hfin
          rwa [Set.ncard_coe_finset, ncard_degreeLT_dvd (hPpr.1.pow 2).ne_zero,
            Polynomial.natDegree_pow, hPdeg, Nat.card_eq_fintype_card] at h1
        have hterm : ∀ u₁ ∈ U₂, Set.ncard {c ∈ monicOfDegree F (n - d_d) |
              P ^ 2 ∣ u₁ * wronskianSqrt b c + polySqrt (Polynomial.derivative (g * h * u₁))} ≤
            Fintype.card F ^ (n - d_d) := by
          intro u₁ _
          have hsub : {c ∈ monicOfDegree F (n - d_d) |
              P ^ 2 ∣ u₁ * wronskianSqrt b c + polySqrt (Polynomial.derivative (g * h * u₁))} ⊆
              monicOfDegree F (n - d_d) := fun _ hc ↦ hc.1
          exact (Set.ncard_le_ncard hsub (monicOfDegree_finite _)).trans
            (le_of_eq (by rw [ncard_monicOfDegree, Nat.card_eq_fintype_card]))
        calc ∑ u₁ ∈ U₂, Set.ncard {c ∈ monicOfDegree F (n - d_d) |
                P ^ 2 ∣ u₁ * wronskianSqrt b c + polySqrt (Polynomial.derivative (g * h * u₁))}
            ≤ ∑ _u₁ ∈ U₂, Fintype.card F ^ (n - d_d) := Finset.sum_le_sum hterm
          _ = U₂.card * Fintype.card F ^ (n - d_d) := by simp
          _ ≤ Fintype.card F ^ (du + g.natDegree - 2 * ℓ) * Fintype.card F ^ (n - d_d) :=
              Nat.mul_le_mul_right _ hU₂_card
          _ = Fintype.card F ^ ((du + g.natDegree - 2 * ℓ) + (n - d_d)) := (pow_add _ _ _).symm
          _ ≤ Fintype.card F ^ (h.natDegree + ((n - d_b) + s_b - min (2 * ℓ) K₂)) :=
              Nat.pow_le_pow_right Fintype.card_pos (by omega)
          _ = Fintype.card F ^ h.natDegree *
                Fintype.card F ^ ((n - d_b) + s_b - min (2 * ℓ) K₂) := pow_add _ _ _
    have htot := hpart (fun u₁ ↦ Set.ncard {c ∈ monicOfDegree F (n - d_d) |
      P ^ 2 ∣ u₁ * wronskianSqrt b c + polySqrt (Polynomial.derivative (g * h * u₁))})
    have h3mul :
        Fintype.card F ^ h.natDegree * Fintype.card F ^ ((n - d_b) + s_b - min (2 * ℓ) K₂) +
        Fintype.card F ^ h.natDegree * Fintype.card F ^ ((n - d_b) + s_b - min (2 * ℓ) K₂) +
        Fintype.card F ^ h.natDegree * Fintype.card F ^ ((n - d_b) + s_b - min (2 * ℓ) K₂) =
        3 * Fintype.card F ^ h.natDegree * Fintype.card F ^ ((n - d_b) + s_b - min (2 * ℓ) K₂) := by
      ring
    omega
  -- Now bound `N_P2_coprime P` for each `P ∈ primesOfDegCoprime F h ℓ`.
  have hperP : ∀ P ∈ primesOfDegCoprime F h ℓ,
      N_P2_coprime (F := F) h n d_b d_d P ≤
        Fintype.card F ^ (n - du) +
        3 * 2 ^ h.natDegree * (d_b + 1) * Fintype.card F ^ h.natDegree *
          Fintype.card F ^ (n - min (2 * ℓ) K₂) := by
    intro P hP
    let S := {x ∈ sum3Quads F h n d_b d_d |
      IsCoprime P (x.2.1 * x.2.2.2) ∧ P ^ 2 ∣ wronskianSqrt x.2.2.2 x.1}
    let Bfin : Finset F[X] := (monicOfDegree_finite (F := F) d_b).toFinset
    let BC : Finset (F[X] × F[X]) := Bfin ×ˢ Cfin
    let fib : F[X] × F[X] → Set (F[X] × F[X] × F[X] × F[X]) := fun bc ↦
      {x ∈ S | x.2.1 = bc.1 ∧ x.2.2.1 = bc.2}
    have hcov : S ⊆ ⋃ bc ∈ (BC : Set _), fib bc := by
      rintro ⟨a, b, c, d⟩ hx
      refine Set.mem_iUnion₂.mpr ⟨(b, c), ?_, hx, rfl, rfl⟩
      exact Finset.mem_product.mpr
        ⟨(monicOfDegree_finite d_b).mem_toFinset.mpr hx.1.2.1,
         (monicOfDegree_finite (n - d_d)).mem_toFinset.mpr hx.1.2.2.1⟩
    have hff : ∀ bc ∈ BC, (fib bc).Finite :=
      fun _ _ ↦ (sum3Quads_finite h n d_b d_d).subset fun _ hx ↦ hx.1.1
    have hUfin : (⋃ bc ∈ (BC : Set _), fib bc).Finite := BC.finite_toSet.biUnion hff
    have hfib_le : ∀ bc ∈ BC, Set.ncard (fib bc) ≤ Set.ncard (Sbc P bc.1 bc.2) := by
      rintro ⟨b, c⟩ hbc
      have hSbc_fin : (Sbc P b c).Finite := (monicOfDegree_finite d_d).subset fun _ h ↦ h.1
      have hmaps : Set.MapsTo (fun x : F[X] × F[X] × F[X] × F[X] ↦ x.2.2.2)
          (fib (b, c)) (Sbc P b c) := by
        rintro ⟨a, b', c', d⟩ ⟨⟨hq, hcopP, hP2⟩, rfl, rfl⟩
        exact ⟨hq.2.2.2.1, a, hq, hcopP, hP2⟩
      have hinj : Set.InjOn (fun x : F[X] × F[X] × F[X] × F[X] ↦ x.2.2.2) (fib (b, c)) := by
        rintro ⟨a₁, b₁, c₁, d₁⟩ ⟨⟨hq₁, _, _⟩, hb₁, hc₁⟩ ⟨a₂, b₂, c₂, d₂⟩ ⟨⟨hq₂, _, _⟩, hb₂, hc₂⟩ hd_eq
        dsimp only at hd_eq hb₁ hc₁ hb₂ hc₂
        have hbe : b₁ = b₂ := hb₁.trans hb₂.symm
        have hce : c₁ = c₂ := hc₁.trans hc₂.symm
        subst hbe; subst hce; subst hd_eq
        have hae : a₁ = a₂ := mul_right_cancel₀ hq₁.2.1.1.ne_zero (by
          have e1 := hq₁.2.2.2.2.1
          have e2 := hq₂.2.2.2.2.1
          linear_combination e1 - e2)
        subst hae; rfl
      exact Set.ncard_le_ncard_of_injOn _ hmaps hinj hSbc_fin
    -- First sum over `c ∈ Cfin`, then bound the `Kset` sum over `b` by stratifying `b = g_b^2 * b_til`.
    have hstep1 : Set.ncard S ≤
        ∑ b ∈ Bfin, ∑ c ∈ Cfin, Set.ncard (Sbc P b c) := by
      calc Set.ncard S
          ≤ Set.ncard (⋃ bc ∈ (BC : Set _), fib bc) := Set.ncard_le_ncard hcov hUfin
        _ ≤ ∑ bc ∈ BC, Set.ncard (fib bc) := ncard_biUnion_finset_le' BC fib hff
        _ ≤ ∑ bc ∈ BC, Set.ncard (Sbc P bc.1 bc.2) := Finset.sum_le_sum hfib_le
        _ = ∑ b ∈ Bfin, ∑ c ∈ Cfin, Set.ncard (Sbc P b c) := Finset.sum_product ..
    -- Split each `b ∈ Bfin`: if `¬ IsCoprime P b`, `Sbc P b c = ∅`; else apply `hSbc_le`.
    have hstep2 : ∑ b ∈ Bfin, ∑ c ∈ Cfin, Set.ncard (Sbc P b c) ≤
        Fintype.card F ^ (n - du) +
        ∑ b ∈ Bfin.filter (fun b ↦ IsCoprime P b),
          ∑ g ∈ Gdiv, ∑ c ∈ Cfin, Set.ncard (Kset P b c g) := by
      have hB_card : Bfin.card = Fintype.card F ^ d_b := by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_monicOfDegree,
          Nat.card_eq_fintype_card]
      have hC_card : Cfin.card = Fintype.card F ^ (n - d_d) := by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_monicOfDegree,
          Nat.card_eq_fintype_card]
      have hterm_b : ∀ b ∈ Bfin, ∑ c ∈ Cfin, Set.ncard (Sbc P b c) ≤
          Cfin.card + if IsCoprime P b then
            ∑ g ∈ Gdiv, ∑ c ∈ Cfin, Set.ncard (Kset P b c g) else 0 := by
        intro b hb_mem
        have hb : b ∈ monicOfDegree F d_b := (monicOfDegree_finite d_b).mem_toFinset.mp hb_mem
        by_cases hPb : IsCoprime P b
        · simp only [hPb, ↓reduceIte]
          calc ∑ c ∈ Cfin, Set.ncard (Sbc P b c)
              ≤ ∑ c ∈ Cfin, (1 + ∑ g ∈ Gdiv, Set.ncard (Kset P b c g)) :=
                Finset.sum_le_sum fun c hc ↦
                  hSbc_le P hP b hb c ((monicOfDegree_finite (n - d_d)).mem_toFinset.mp hc)
            _ = Cfin.card + ∑ c ∈ Cfin, ∑ g ∈ Gdiv, Set.ncard (Kset P b c g) := by
                rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
            _ = Cfin.card + ∑ g ∈ Gdiv, ∑ c ∈ Cfin, Set.ncard (Kset P b c g) := by
                rw [Finset.sum_comm]
        · have hzero : ∀ c ∈ Cfin, Set.ncard (Sbc P b c) = 0 := by
            intro c _
            have hempty : Sbc P b c = ∅ := by
              ext d
              simp only [Sbc, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
              rintro _ ⟨_, _, hcopP, _⟩
              exact hPb (IsCoprime.of_mul_right_left hcopP)
            rw [hempty, Set.ncard_empty]
          rw [Finset.sum_eq_zero hzero]
          exact Nat.zero_le _
      calc ∑ b ∈ Bfin, ∑ c ∈ Cfin, Set.ncard (Sbc P b c)
          ≤ ∑ b ∈ Bfin, (Cfin.card + if IsCoprime P b then
              ∑ g ∈ Gdiv, ∑ c ∈ Cfin, Set.ncard (Kset P b c g) else 0) :=
            Finset.sum_le_sum hterm_b
        _ = Bfin.card * Cfin.card +
              ∑ b ∈ Bfin.filter (fun b ↦ IsCoprime P b),
                ∑ g ∈ Gdiv, ∑ c ∈ Cfin, Set.ncard (Kset P b c g) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.sum_filter]
        _ = Fintype.card F ^ (n - du) +
              ∑ b ∈ Bfin.filter (fun b ↦ IsCoprime P b),
                ∑ g ∈ Gdiv, ∑ c ∈ Cfin, Set.ncard (Kset P b c g) := by
            rw [hB_card, hC_card, ← pow_add, show d_b + (n - d_d) = n - du by omega]
    -- Bound the second sum by stratifying `b = g_b ^ 2 * b_til` over `s_b ∈ range (d_b / 2 + 1)`.
    let fB : F[X] → ℕ := fun b ↦ ∑ g ∈ Gdiv, ∑ c ∈ Cfin, Set.ncard (Kset P b c g)
    let Strat : ℕ → Finset F[X] := fun s_b ↦
      ((monicOfDegree_finite (F := F) s_b).toFinset ×ˢ
        (monicOfDegree_finite (F := F) (d_b - 2 * s_b)).toFinset).filter
        (fun p ↦ Squarefree p.2 ∧ IsCoprime P (p.1 ^ 2 * p.2))
        |>.image (fun p ↦ p.1 ^ 2 * p.2)
    have hcovB : Bfin.filter (fun b ↦ IsCoprime P b) ⊆
        (Finset.range (d_b / 2 + 1)).biUnion Strat := by
      intro b hb_mem
      have hb_m : b ∈ monicOfDegree F d_b :=
        (monicOfDegree_finite d_b).mem_toFinset.mp (Finset.mem_filter.mp hb_mem).1
      have hPb : IsCoprime P b := (Finset.mem_filter.mp hb_mem).2
      obtain ⟨g_b, b_til, hgb_m, hbt_m, hbt_sqf, hb_eq, _, hdeg_sum, _⟩ :=
        exists_sq_mul_squarefree hb_m.1
      rw [hb_m.2] at hdeg_sum
      refine Finset.mem_biUnion.mpr ⟨g_b.natDegree, Finset.mem_range.mpr (by omega), ?_⟩
      refine Finset.mem_image.mpr ⟨(g_b, b_til), Finset.mem_filter.mpr ⟨?_, hbt_sqf, hb_eq ▸ hPb⟩,
        hb_eq.symm⟩
      have hbt_deg : b_til.natDegree = d_b - 2 * g_b.natDegree := by omega
      exact Finset.mem_product.mpr
        ⟨(monicOfDegree_finite g_b.natDegree).mem_toFinset.mpr ⟨hgb_m, rfl⟩,
         (monicOfDegree_finite (d_b - 2 * g_b.natDegree)).mem_toFinset.mpr ⟨hbt_m, hbt_deg⟩⟩
    have hsumB_le : ∑ b ∈ Bfin.filter (fun b ↦ IsCoprime P b), fB b ≤
        3 * 2 ^ h.natDegree * (d_b + 1) * Fintype.card F ^ h.natDegree *
          Fintype.card F ^ (n - min (2 * ℓ) K₂) := by
      calc ∑ b ∈ Bfin.filter (fun b ↦ IsCoprime P b), fB b
          ≤ ∑ b ∈ (Finset.range (d_b / 2 + 1)).biUnion Strat, fB b :=
            Finset.sum_le_sum_of_subset hcovB
        _ ≤ ∑ s_b ∈ Finset.range (d_b / 2 + 1), ∑ b ∈ Strat s_b, fB b := sum_biUnion_le_nat ..
        _ ≤ ∑ _s_b ∈ Finset.range (d_b / 2 + 1),
              3 * 2 ^ h.natDegree * Fintype.card F ^ h.natDegree *
                Fintype.card F ^ (n - min (2 * ℓ) K₂) := by
            refine Finset.sum_le_sum fun s_b hs_b ↦ ?_
            have hs_le : 2 * s_b ≤ d_b := by rw [Finset.mem_range] at hs_b; omega
            let Pfin := ((monicOfDegree_finite (F := F) s_b).toFinset ×ˢ
              (monicOfDegree_finite (F := F) (d_b - 2 * s_b)).toFinset).filter
              (fun p ↦ Squarefree p.2 ∧ IsCoprime P (p.1 ^ 2 * p.2))
            have hPfin_card : Pfin.card ≤ Fintype.card F ^ (d_b - s_b) := by
              have h1 : Pfin.card ≤ ((monicOfDegree_finite (F := F) s_b).toFinset ×ˢ
                  (monicOfDegree_finite (F := F) (d_b - 2 * s_b)).toFinset).card :=
                Finset.card_filter_le ..
              rw [Finset.card_product] at h1
              have hA : (monicOfDegree_finite (F := F) s_b).toFinset.card =
                  Fintype.card F ^ s_b := by
                rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_monicOfDegree,
                  Nat.card_eq_fintype_card]
              have hB : (monicOfDegree_finite (F := F) (d_b - 2 * s_b)).toFinset.card =
                  Fintype.card F ^ (d_b - 2 * s_b) := by
                rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_monicOfDegree,
                  Nat.card_eq_fintype_card]
              rw [hA, hB, ← pow_add, show s_b + (d_b - 2 * s_b) = d_b - s_b by omega] at h1
              exact h1
            have hStrat_term : ∀ b ∈ Strat s_b,
                fB b ≤ 2 ^ h.natDegree * (3 * Fintype.card F ^ h.natDegree *
                  Fintype.card F ^ ((n - d_b) + s_b - min (2 * ℓ) K₂)) := by
              intro b hb_s
              obtain ⟨⟨g_b, b_til⟩, hmem, rfl⟩ := Finset.mem_image.mp hb_s
              obtain ⟨hprod, hsqf, hcopP⟩ := Finset.mem_filter.mp hmem
              have hgb : g_b ∈ monicOfDegree F s_b :=
                (monicOfDegree_finite s_b).mem_toFinset.mp (Finset.mem_product.mp hprod).1
              have hbt : b_til ∈ monicOfDegree F (d_b - 2 * s_b) :=
                (monicOfDegree_finite (d_b - 2 * s_b)).mem_toFinset.mp (Finset.mem_product.mp hprod).2
              calc fB (g_b ^ 2 * b_til)
                  ≤ ∑ _g ∈ Gdiv, 3 * Fintype.card F ^ h.natDegree *
                      Fintype.card F ^ ((n - d_b) + s_b - min (2 * ℓ) K₂) :=
                    Finset.sum_le_sum fun g hg ↦
                      hsum_c_K P hP s_b hs_le g_b hgb b_til hbt hsqf hcopP g hg
                _ = Gdiv.card * (3 * Fintype.card F ^ h.natDegree *
                      Fintype.card F ^ ((n - d_b) + s_b - min (2 * ℓ) K₂)) := by simp
                _ ≤ 2 ^ h.natDegree * (3 * Fintype.card F ^ h.natDegree *
                      Fintype.card F ^ ((n - d_b) + s_b - min (2 * ℓ) K₂)) :=
                    Nat.mul_le_mul_right _ (card_monicDivisorsFinset_le hh)
            have hStrat_card : (Strat s_b).card ≤ Fintype.card F ^ (d_b - s_b) :=
              Finset.card_image_le.trans hPfin_card
            calc ∑ b ∈ Strat s_b, fB b
                ≤ (Strat s_b).card * (2 ^ h.natDegree * (3 * Fintype.card F ^ h.natDegree *
                    Fintype.card F ^ ((n - d_b) + s_b - min (2 * ℓ) K₂))) := by
                  calc ∑ b ∈ Strat s_b, fB b
                      ≤ ∑ _b ∈ Strat s_b, 2 ^ h.natDegree * (3 * Fintype.card F ^ h.natDegree *
                          Fintype.card F ^ ((n - d_b) + s_b - min (2 * ℓ) K₂)) :=
                        Finset.sum_le_sum hStrat_term
                    _ = _ := by simp
              _ ≤ Fintype.card F ^ (d_b - s_b) * (2 ^ h.natDegree * (3 * Fintype.card F ^ h.natDegree *
                    Fintype.card F ^ ((n - d_b) + s_b - min (2 * ℓ) K₂))) :=
                  Nat.mul_le_mul_right _ hStrat_card
              _ = 3 * 2 ^ h.natDegree * Fintype.card F ^ h.natDegree *
                    (Fintype.card F ^ (d_b - s_b) *
                      Fintype.card F ^ ((n - d_b) + s_b - min (2 * ℓ) K₂)) := by ring
              _ = 3 * 2 ^ h.natDegree * Fintype.card F ^ h.natDegree *
                    Fintype.card F ^ (n - min (2 * ℓ) K₂) := by
                  rw [← pow_add, show (d_b - s_b) + ((n - d_b) + s_b - min (2 * ℓ) K₂) =
                    n - min (2 * ℓ) K₂ by omega]
        _ = (d_b / 2 + 1) * (3 * 2 ^ h.natDegree * Fintype.card F ^ h.natDegree *
              Fintype.card F ^ (n - min (2 * ℓ) K₂)) := by simp
        _ ≤ (d_b + 1) * (3 * 2 ^ h.natDegree * Fintype.card F ^ h.natDegree *
              Fintype.card F ^ (n - min (2 * ℓ) K₂)) :=
            Nat.mul_le_mul_right _ (by omega)
        _ = 3 * 2 ^ h.natDegree * (d_b + 1) * Fintype.card F ^ h.natDegree *
              Fintype.card F ^ (n - min (2 * ℓ) K₂) := by ring
    exact (hstep1.trans hstep2).trans (Nat.add_le_add_left hsumB_le _)
  -- Sum over `P ∈ primesOfDegCoprime F h ℓ`.
  have hnat : ∑ P ∈ primesOfDegCoprime F h ℓ, N_P2_coprime (F := F) h n d_b d_d P ≤
      Fintype.card F ^ (n + ℓ - du) +
      3 * 2 ^ h.natDegree * (d_b + 1) * Fintype.card F ^ h.natDegree *
        Fintype.card F ^ (n + ℓ - min (2 * ℓ) K₂) := by
    calc ∑ P ∈ primesOfDegCoprime F h ℓ, N_P2_coprime (F := F) h n d_b d_d P
        ≤ ∑ _P ∈ primesOfDegCoprime F h ℓ,
            (Fintype.card F ^ (n - du) +
              3 * 2 ^ h.natDegree * (d_b + 1) * Fintype.card F ^ h.natDegree *
                Fintype.card F ^ (n - min (2 * ℓ) K₂)) := Finset.sum_le_sum hperP
      _ = (primesOfDegCoprime F h ℓ).card *
            (Fintype.card F ^ (n - du) +
              3 * 2 ^ h.natDegree * (d_b + 1) * Fintype.card F ^ h.natDegree *
                Fintype.card F ^ (n - min (2 * ℓ) K₂)) := by simp
      _ ≤ Fintype.card F ^ ℓ *
            (Fintype.card F ^ (n - du) +
              3 * 2 ^ h.natDegree * (d_b + 1) * Fintype.card F ^ h.natDegree *
                Fintype.card F ^ (n - min (2 * ℓ) K₂)) :=
          Nat.mul_le_mul_right _ (card_primesOfDegCoprime_le h ℓ)
      _ = Fintype.card F ^ (ℓ + (n - du)) +
            3 * 2 ^ h.natDegree * (d_b + 1) * Fintype.card F ^ h.natDegree *
              Fintype.card F ^ (ℓ + (n - min (2 * ℓ) K₂)) := by
          rw [mul_add, ← pow_add]
          congr 1
          calc Fintype.card F ^ ℓ * (3 * 2 ^ h.natDegree * (d_b + 1) *
                Fintype.card F ^ h.natDegree * Fintype.card F ^ (n - min (2 * ℓ) K₂))
              = 3 * 2 ^ h.natDegree * (d_b + 1) * Fintype.card F ^ h.natDegree *
                  (Fintype.card F ^ ℓ * Fintype.card F ^ (n - min (2 * ℓ) K₂)) := by ring
            _ = _ := by rw [← pow_add]
      _ = Fintype.card F ^ (n + ℓ - du) +
            3 * 2 ^ h.natDegree * (d_b + 1) * Fintype.card F ^ h.natDegree *
              Fintype.card F ^ (n + ℓ - min (2 * ℓ) K₂) := by
          rw [show ℓ + (n - du) = n + ℓ - du by omega,
            show ℓ + (n - min (2 * ℓ) K₂) = n + ℓ - min (2 * ℓ) K₂ by omega]
  rw [Real.rpow_natCast, Real.rpow_natCast]
  unfold sumN_P2
  exact_mod_cast hnat

end BoundIIStar

/-! ### Bound VI (`boundVI_count_le`) -/

section BoundVI

variable {F : Type*} [Field F] [Fintype F] [CharP F 2]

/-- Elementary `ℕ` trade-off inequality powering Bound VI across arbitrary degree deficits of `Q₂`:
for `2 ≤ q` and `M ≤ k₂ ≤ K₂`,
`q ^ max M ℓ * 2 ^ (min ℓ M + (D_rem - k₂)) ≤ q ^ max K₂ ℓ * 2 ^ (min ℓ K₂ + (D_rem - K₂))`. -/
private lemma boundVI_tradeoff_nat {q M k₂ K₂ ℓ D_rem : ℕ}
    (hq : 2 ≤ q) (hMk : M ≤ k₂) (hkK : k₂ ≤ K₂) :
    q ^ max M ℓ * 2 ^ (min ℓ M + (D_rem - k₂)) ≤
      q ^ max K₂ ℓ * 2 ^ (min ℓ K₂ + (D_rem - K₂)) := by
  have hMK : M ≤ K₂ := hMk.trans hkK
  have hmax : max M ℓ ≤ max K₂ ℓ := max_le_max_right ℓ hMK
  set Δ : ℕ := max K₂ ℓ - max M ℓ
  have hΔ_add : max M ℓ + Δ = max K₂ ℓ := Nat.add_sub_cancel' hmax
  have h2_exp : min ℓ M + (D_rem - k₂) ≤ Δ + (min ℓ K₂ + (D_rem - K₂)) := by
    have h1 : max K₂ ℓ + min ℓ K₂ = K₂ + ℓ := by omega
    have h2 : max M ℓ + min ℓ M = M + ℓ := by omega
    omega
  calc q ^ max M ℓ * 2 ^ (min ℓ M + (D_rem - k₂))
      ≤ q ^ max M ℓ * 2 ^ (Δ + (min ℓ K₂ + (D_rem - K₂))) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 1 ≤ 2) h2_exp)
    _ = q ^ max M ℓ * 2 ^ Δ * 2 ^ (min ℓ K₂ + (D_rem - K₂)) := by
        rw [pow_add, mul_assoc]
    _ ≤ q ^ max M ℓ * q ^ Δ * 2 ^ (min ℓ K₂ + (D_rem - K₂)) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq Δ))
    _ = q ^ max K₂ ℓ * 2 ^ (min ℓ K₂ + (D_rem - K₂)) := by
        rw [← pow_add, hΔ_add]

/-- For fixed `(b, d, Q₁)` with `b ∈ M_{d_b}`, `d ∈ M_{d_d}`, `IsCoprime b d`, the number of
pairs `(a, c)` with `(a, b, c, d) ∈ sum3Quads F h n d_b d_d` and `wronskianSqrt d a = Q₁` is
at most `|F| ^ ((n - d_b - d_d + 1) / 2)`. -/
private lemma boundVI_fixed_bdQ1_ac_le {h : F[X]} {n d_b d_d : ℕ}
    {b d Q₁ : F[X]} (hd : d ∈ monicOfDegree F d_d) (hcop : IsCoprime b d) :
    Set.ncard {ac : F[X] × F[X] |
        (ac.1, b, ac.2, d) ∈ sum3Quads F h n d_b d_d ∧ wronskianSqrt d ac.1 = Q₁} ≤
      Fintype.card F ^ ((n - d_b - d_d + 1) / 2) := by
  set m : ℕ := n - d_b - d_d
  set S : Set (F[X] × F[X]) :=
    {ac | (ac.1, b, ac.2, d) ∈ sum3Quads F h n d_b d_d ∧ wronskianSqrt d ac.1 = Q₁}
  by_cases hS : S.Nonempty
  · obtain ⟨⟨a₀, c₀⟩, ⟨ha₀, _, _, _, heq₀, _⟩, hQ₀⟩ := hS
    let T : Set F[X] := {s : F[X] | s.degree < (((m + 1) / 2 : ℕ) : WithBot ℕ)}
    let φ : F[X] × F[X] → F[X] := fun ac ↦ polySqrt ((ac.1 - a₀) / d)
    have hd_dvd : ∀ ac ∈ S, d ∣ ac.1 - a₀ := by
      rintro ⟨a, c⟩ ⟨⟨_, _, _, _, heq, _⟩, _⟩
      have hmul : (a - a₀) * b = (c - c₀) * d := by linear_combination heq - heq₀
      exact hcop.symm.dvd_of_dvd_mul_right ⟨c - c₀, by rw [hmul, mul_comm]⟩
    have hu_sq : ∀ ac ∈ S, (ac.1 - a₀) / d = (φ ac) ^ 2 := by
      rintro ⟨a, c⟩ hac
      set u := (a - a₀) / d
      have hu_mul : a - a₀ = d * u :=
        (EuclideanDomain.mul_div_cancel' hd.1.ne_zero (hd_dvd (a, c) hac)).symm
      have hw0 : wronskianSqrt d (a - a₀) = 0 := by
        rw [CharTwo.sub_eq_add, wronskianSqrt_add, hac.2, hQ₀, CharTwo.add_self_eq_zero]
      have hdu' : d ^ 2 * Polynomial.derivative u = 0 := by
        have h1 : (wronskianSqrt d (a - a₀)) ^ 2 = 0 := by rw [hw0]; simp
        rw [wronskianSqrt_sq, wronskian_eq_derivative_mul, hu_mul, ← mul_assoc, ← pow_two,
          Polynomial.derivative_mul, derivative_sq_eq_zero, zero_mul, zero_add] at h1
        exact h1
      have hu' : Polynomial.derivative u = 0 :=
        (mul_eq_zero.mp hdu').resolve_left (pow_ne_zero 2 hd.1.ne_zero)
      exact eq_sq_of_derivative_eq_zero hu'
    have hmaps : Set.MapsTo φ S T := by
      rintro ⟨a, c⟩ hac
      set u := (a - a₀) / d
      have hu_mul : a - a₀ = d * u :=
        (EuclideanDomain.mul_div_cancel' hd.1.ne_zero (hd_dvd (a, c) hac)).symm
      have hsq : u = (φ (a, c)) ^ 2 := hu_sq (a, c) hac
      by_cases hs0 : φ (a, c) = 0
      · simp [T, hs0]
      · have hu0 : u ≠ 0 := by rw [hsq]; exact pow_ne_zero 2 hs0
        have ha := hac.1.1
        have hdeg_a : a.degree = ((n - d_b : ℕ) : WithBot ℕ) := by
          rw [Polynomial.degree_eq_natDegree ha.1.ne_zero, ha.2]
        have hdeg_a0 : a₀.degree = ((n - d_b : ℕ) : WithBot ℕ) := by
          rw [Polynomial.degree_eq_natDegree ha₀.1.ne_zero, ha₀.2]
        have hdeg_sub : (a - a₀).degree < ((n - d_b : ℕ) : WithBot ℕ) := by
          rw [← hdeg_a]
          exact Polynomial.degree_sub_lt_left (hdeg_a.trans hdeg_a0.symm) ha.1.ne_zero
            (by rw [ha.1.leadingCoeff, ha₀.1.leadingCoeff])
        have hne_sub : a - a₀ ≠ 0 := by rw [hu_mul]; exact mul_ne_zero hd.1.ne_zero hu0
        rw [Polynomial.degree_eq_natDegree hne_sub, Nat.cast_lt, hu_mul,
          Polynomial.natDegree_mul hd.1.ne_zero hu0, hd.2, hsq, Polynomial.natDegree_pow] at hdeg_sub
        rw [Set.mem_ofPred_eq, Polynomial.degree_eq_natDegree hs0, Nat.cast_lt]
        omega
    have hinj : Set.InjOn φ S := by
      rintro ⟨a₁, c₁⟩ h₁ ⟨a₂, c₂⟩ h₂ hφ
      have hu1 : (a₁ - a₀) / d = (φ (a₁, c₁)) ^ 2 := hu_sq (a₁, c₁) h₁
      have hu2 : (a₂ - a₀) / d = (φ (a₂, c₂)) ^ 2 := hu_sq (a₂, c₂) h₂
      have hu_eq : (a₁ - a₀) / d = (a₂ - a₀) / d := by rw [hu1, hu2, hφ]
      have ha1 : a₁ - a₀ = d * ((a₁ - a₀) / d) :=
        (EuclideanDomain.mul_div_cancel' hd.1.ne_zero (hd_dvd (a₁, c₁) h₁)).symm
      have ha2 : a₂ - a₀ = d * ((a₂ - a₀) / d) :=
        (EuclideanDomain.mul_div_cancel' hd.1.ne_zero (hd_dvd (a₂, c₂) h₂)).symm
      have hae : a₁ = a₂ := sub_left_inj.mp (by rw [ha1, ha2, hu_eq])
      subst hae
      have hce : c₁ = c₂ := mul_right_cancel₀ hd.1.ne_zero (by
        have e1 := h₁.1.2.2.2.2.1
        have e2 := h₂.1.2.2.2.2.1
        rw [← e1, ← e2])
      subst hce; rfl
    calc Set.ncard S
        ≤ Set.ncard T := Set.ncard_le_ncard_of_injOn φ hmaps hinj (finite_degree_lt (F := F) ((m + 1) / 2))
      _ = Nat.card F ^ ((m + 1) / 2) := ncard_degree_lt (F := F) ((m + 1) / 2)
      _ = Fintype.card F ^ ((m + 1) / 2) := by rw [Nat.card_eq_fintype_card]
  · rw [Set.not_nonempty_iff_eq_empty.mp hS, Set.ncard_empty]
    exact Nat.zero_le _

/-- **`Q₂ = 0` bound in Sum 3:**
the number of `q ∈ sum3Quads F h n d_b d_d` with `wronskianSqrt q.2.1 q.2.2.1 = 0` is at most
`(d_b + 1) * |F| ^ h.natDegree * |F| ^ (n - (n - d_d + d_b) / 2)`. -/
theorem boundVI_Q2_zero_le {h : F[X]} (hh : h ≠ 0) {n d_b d_d : ℕ}
    (hbd : d_b ≤ d_d) (hsum : d_b + d_d ≤ n) :
    Set.ncard {q ∈ sum3Quads F h n d_b d_d | wronskianSqrt q.2.1 q.2.2.1 = 0} ≤
      (d_b + 1) * Fintype.card F ^ h.natDegree * Fintype.card F ^ (n - (n - d_d + d_b) / 2) := by
  set K₂ : ℕ := (n - d_d + d_b) / 2
  set S := {q ∈ sum3Quads F h n d_b d_d | wronskianSqrt q.2.1 q.2.2.1 = 0}
  -- For fixed `(b, c)`, at most `|F| ^ (d_d - d_b + h.natDegree)` pairs `(a, d)`.
  have hfixed_bc : ∀ b ∈ monicOfDegree F d_b, ∀ c ∈ monicOfDegree F (n - d_d),
      Set.ncard {ad : F[X] × F[X] | (ad.1, b, c, ad.2) ∈ sum3Quads F h n d_b d_d} ≤
        Fintype.card F ^ (d_d - d_b + h.natDegree) := by
    intro b hb c _
    set Sbc : Set (F[X] × F[X]) := {ad | (ad.1, b, c, ad.2) ∈ sum3Quads F h n d_b d_d}
    by_cases hne : Sbc.Nonempty
    · obtain ⟨⟨a₀, d₀⟩, _, _, _, hd₀, heq₀, _⟩ := hne
      set g := EuclideanDomain.gcd b c
      have hg_ne : g ≠ 0 := fun h0 ↦ hb.1.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
      have hg_dvd_h : g ∣ h := by
        have hh_eq : h = c * d₀ - a₀ * b := eq_sub_of_add_eq' heq₀
        rw [hh_eq]
        exact dvd_sub (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_right b c) d₀)
          (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left b c) a₀)
      have hg_deg : g.natDegree ≤ h.natDegree := Polynomial.natDegree_le_of_dvd hg_dvd_h hh
      set b' := b / g
      have hb_eq : b = g * b' := (EuclideanDomain.mul_div_cancel' hg_ne (EuclideanDomain.gcd_dvd_left b c)).symm
      have hc_eq : c = g * (c / g) :=
        (EuclideanDomain.mul_div_cancel' hg_ne (EuclideanDomain.gcd_dvd_right b c)).symm
      have hb'_ne : b' ≠ 0 := fun h0 ↦ hb.1.ne_zero (by rw [hb_eq, h0, mul_zero])
      have hb'_deg : b'.natDegree = d_b - g.natDegree := by
        have h1 := Polynomial.natDegree_mul hg_ne hb'_ne
        rw [← hb_eq, hb.2] at h1; omega
      have hcop' : IsCoprime b' (c / g) := isCoprime_div_gcd hb.1.ne_zero
      let T : Set F[X] := {d ∈ monicOfDegree F d_d | b' ∣ d - d₀}
      have hTfin : T.Finite := (monicOfDegree_finite d_d).subset fun _ h ↦ h.1
      have hmaps : Set.MapsTo Prod.snd Sbc T := by
        rintro ⟨a, d⟩ ⟨_, _, _, hd, heq, _⟩
        refine ⟨hd, ?_⟩
        have hmul : (a - a₀) * b = c * (d - d₀) := by linear_combination heq - heq₀
        have hdvd : g * b' ∣ g * ((c / g) * (d - d₀)) := by
          rw [← hb_eq, ← mul_assoc, ← hc_eq, ← hmul]; exact dvd_mul_left b (a - a₀)
        exact hcop'.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left hg_ne).mp hdvd)
      have hinj : Set.InjOn Prod.snd Sbc := by
        rintro ⟨a₁, d₁⟩ h₁ ⟨a₂, d₂⟩ h₂ hd_eq
        dsimp only at hd_eq; subst hd_eq
        have hae : a₁ = a₂ := mul_right_cancel₀ hb.1.ne_zero (by
          linear_combination h₁.2.2.2.2.1 - h₂.2.2.2.2.1)
        subst hae; rfl
      calc Set.ncard Sbc
          ≤ Set.ncard T := Set.ncard_le_ncard_of_injOn Prod.snd hmaps hinj hTfin
        _ ≤ Nat.card F ^ (d_d - b'.natDegree) := ncard_monic_dvd_sub_le hb'_ne d₀
        _ = Fintype.card F ^ (d_d - b'.natDegree) := by rw [Nat.card_eq_fintype_card]
        _ ≤ Fintype.card F ^ (d_d - d_b + h.natDegree) :=
            Nat.pow_le_pow_right Fintype.card_pos (by omega)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]
      exact Nat.zero_le _
  -- Stratify `b = g_b ^ 2 * b_til`.
  let Piece : ℕ → Set (F[X] × F[X] × F[X] × F[X]) := fun s_b ↦
    {x ∈ S | ∃ g_b b_til : F[X], g_b ∈ monicOfDegree F s_b ∧
      b_til ∈ monicOfDegree F (d_b - 2 * s_b) ∧ Squarefree b_til ∧ x.2.1 = g_b ^ 2 * b_til}
  have hcov : S ⊆ ⋃ s_b ∈ (Finset.range (d_b / 2 + 1) : Set ℕ), Piece s_b := by
    intro x hx
    obtain ⟨g_b, b_til, hgb, hbt, hsqf, hbeq, _, hdeg, _⟩ := exists_sq_mul_squarefree hx.1.2.1.1
    rw [hx.1.2.1.2] at hdeg
    exact Set.mem_iUnion₂.mpr ⟨g_b.natDegree, Finset.mem_range.mpr (by omega), hx, g_b, b_til,
      ⟨hgb, rfl⟩, ⟨hbt, by omega⟩, hsqf, hbeq⟩
  have hPfin : ∀ s_b ∈ Finset.range (d_b / 2 + 1), (Piece s_b).Finite :=
    fun _ _ ↦ (sum3Quads_finite h n d_b d_d).subset fun _ hx ↦ hx.1.1
  have hUfin : (⋃ s_b ∈ (Finset.range (d_b / 2 + 1) : Set ℕ), Piece s_b).Finite :=
    (Finset.range (d_b / 2 + 1)).finite_toSet.biUnion hPfin
  have hpiece : ∀ s_b ∈ Finset.range (d_b / 2 + 1),
      Set.ncard (Piece s_b) ≤ Fintype.card F ^ h.natDegree * Fintype.card F ^ (n - K₂) := by
    intro s_b hs_b
    have hs_le : 2 * s_b ≤ d_b := by rw [Finset.mem_range] at hs_b; omega
    -- If `Odd (n - d_b - d_d)`, then `Piece s_b = ∅`.
    rcases Nat.even_or_odd (n - d_b - d_d) with heven | hodd
    · let Gfin := (monicOfDegree_finite (F := F) s_b).toFinset
      let Btfin := (monicOfDegree_finite (F := F) (d_b - 2 * s_b)).toFinset
      let GB := Gfin ×ˢ Btfin
      let fib : F[X] × F[X] → Set (F[X] × F[X] × F[X] × F[X]) := fun p ↦
        {x ∈ S | Squarefree p.2 ∧ x.2.1 = p.1 ^ 2 * p.2}
      have hcov_s : Piece s_b ⊆ ⋃ p ∈ (GB : Set _), fib p := by
        rintro x ⟨hx, g_b, b_til, hgb, hbt, hsqf, hbeq⟩
        exact Set.mem_iUnion₂.mpr ⟨(g_b, b_til),
          Finset.mem_product.mpr ⟨(monicOfDegree_finite _).mem_toFinset.mpr hgb,
            (monicOfDegree_finite _).mem_toFinset.mpr hbt⟩, hx, hsqf, hbeq⟩
      have hff : ∀ p ∈ GB, (fib p).Finite :=
        fun _ _ ↦ (sum3Quads_finite h n d_b d_d).subset fun _ hx ↦ hx.1.1
      have hUfin_s : (⋃ p ∈ (GB : Set _), fib p).Finite := GB.finite_toSet.biUnion hff
      calc Set.ncard (Piece s_b)
          ≤ Set.ncard (⋃ p ∈ (GB : Set _), fib p) := Set.ncard_le_ncard hcov_s hUfin_s
        _ ≤ ∑ p ∈ GB, Set.ncard (fib p) := ncard_biUnion_finset_le' GB fib hff
        _ ≤ ∑ _p ∈ GB, Fintype.card F ^ ((n - d_b - d_d) / 2 + s_b) *
              Fintype.card F ^ (d_d - d_b + h.natDegree) := by
            refine Finset.sum_le_sum fun ⟨g_b, b_til⟩ hp ↦ ?_
            have hgb : g_b ∈ monicOfDegree F s_b :=
              (monicOfDegree_finite _).mem_toFinset.mp (Finset.mem_product.mp hp).1
            have hbt : b_til ∈ monicOfDegree F (d_b - 2 * s_b) :=
              (monicOfDegree_finite _).mem_toFinset.mp (Finset.mem_product.mp hp).2
            by_cases hsqf : Squarefree b_til
            · set b : F[X] := g_b ^ 2 * b_til
              have hb : b ∈ monicOfDegree F d_b := by
                refine ⟨(hgb.1.pow 2).mul hbt.1, ?_⟩
                rw [Polynomial.natDegree_mul (hgb.1.pow 2).ne_zero hbt.1.ne_zero,
                  Polynomial.natDegree_pow, hgb.2, hbt.2]; omega
              -- Count `c ∈ monicOfDegree F (n - d_d)` with `wronskianSqrt b_til c = 0`.
              let Cset : Set F[X] :=
                {c ∈ monicOfDegree F (n - d_d) | wronskianSqrt b_til c = 0}
              have hCfin : Cset.Finite := (monicOfDegree_finite _).subset fun _ h ↦ h.1
              let Cfin' : Finset F[X] := hCfin.toFinset
              have hC_card : Cfin'.card = Fintype.card F ^ ((n - d_b - d_d) / 2 + s_b) := by
                rw [← Set.ncard_coe_finset, hCfin.coe_toFinset]
                have hev' : Even ((n - d_d) - (d_b - 2 * s_b)) := by
                  obtain ⟨r, hr⟩ := heven; exact ⟨r + s_b, by omega⟩
                have h0deg : (0 : F[X]).degree < ((((n - d_d) + (d_b - 2 * s_b)) / 2 : ℕ) : WithBot ℕ) := by
                  simp
                have hfib0 := ncard_fiber_wronskianSqrt_even (F := F) hbt hsqf (by omega) hev' h0deg
                rw [Nat.card_eq_fintype_card] at hfib0
                convert hfib0 using 2
                omega
              let fibC : F[X] → Set (F[X] × F[X] × F[X] × F[X]) := fun c ↦
                {x ∈ fib (g_b, b_til) | x.2.2.1 = c}
              have hcovC : fib (g_b, b_til) ⊆ ⋃ c ∈ (Cfin' : Set F[X]), fibC c := by
                rintro x ⟨⟨hx, hQ₂0⟩, _, hbeq⟩
                have hfac : wronskianSqrt x.2.1 x.2.2.1 = g_b * wronskianSqrt b_til x.2.2.1 :=
                  wronskian_factor_sq hbeq
                rw [hfac] at hQ₂0
                have hQt0 : wronskianSqrt b_til x.2.2.1 = 0 :=
                  (mul_eq_zero.mp hQ₂0).resolve_left hgb.1.ne_zero
                exact Set.mem_iUnion₂.mpr ⟨x.2.2.1, hCfin.mem_toFinset.mpr ⟨hx.2.2.1, hQt0⟩,
                  ⟨⟨hx, hfac.symm ▸ hQ₂0⟩, hsqf, hbeq⟩, rfl⟩
              have hffC : ∀ c ∈ Cfin', (fibC c).Finite :=
                fun _ _ ↦ (sum3Quads_finite h n d_b d_d).subset fun _ hx ↦ hx.1.1.1
              have hUfinC : (⋃ c ∈ (Cfin' : Set F[X]), fibC c).Finite := Cfin'.finite_toSet.biUnion hffC
              calc Set.ncard (fib (g_b, b_til))
                  ≤ Set.ncard (⋃ c ∈ (Cfin' : Set F[X]), fibC c) := Set.ncard_le_ncard hcovC hUfinC
                _ ≤ ∑ c ∈ Cfin', Set.ncard (fibC c) := ncard_biUnion_finset_le' Cfin' fibC hffC
                _ ≤ ∑ _c ∈ Cfin', Fintype.card F ^ (d_d - d_b + h.natDegree) := by
                    refine Finset.sum_le_sum fun c hc ↦ ?_
                    have hc_m : c ∈ monicOfDegree F (n - d_d) := (hCfin.mem_toFinset.mp hc).1
                    let Sad : Set (F[X] × F[X]) :=
                      {ad | (ad.1, b, c, ad.2) ∈ sum3Quads F h n d_b d_d}
                    have hSad_fin : Sad.Finite :=
                      ((monicOfDegree_finite _).prod (monicOfDegree_finite _)).subset
                        fun ad had ↦ ⟨had.1, had.2.2.2.1⟩
                    have hmaps : Set.MapsTo (fun x : F[X] × F[X] × F[X] × F[X] ↦ (x.1, x.2.2.2))
                        (fibC c) Sad := by
                      rintro ⟨a, b', c', d⟩ ⟨⟨⟨hx, _⟩, _, hbeq⟩, hc_eq⟩
                      have hb' : b' = b := hbeq
                      have hc' : c' = c := hc_eq
                      change (a, b, c, d) ∈ sum3Quads F h n d_b d_d
                      rwa [← hb', ← hc']
                    have hinj : Set.InjOn (fun x : F[X] × F[X] × F[X] × F[X] ↦ (x.1, x.2.2.2))
                        (fibC c) := by
                      rintro ⟨a₁, b₁, c₁, d₁⟩ ⟨⟨_, _, hb₁⟩, hc₁⟩ ⟨a₂, b₂, c₂, d₂⟩ ⟨⟨_, _, hb₂⟩, hc₂⟩ he
                      have hae : a₁ = a₂ := congrArg Prod.fst he
                      have hde : d₁ = d₂ := congrArg Prod.snd he
                      have hbe : b₁ = b₂ := hb₁.trans hb₂.symm
                      have hce : c₁ = c₂ := hc₁.trans hc₂.symm
                      subst hae; subst hbe; subst hce; subst hde; rfl
                    exact (Set.ncard_le_ncard_of_injOn _ hmaps hinj hSad_fin).trans
                      (hfixed_bc b hb c hc_m)
                _ = Cfin'.card * Fintype.card F ^ (d_d - d_b + h.natDegree) := by simp
                _ = Fintype.card F ^ ((n - d_b - d_d) / 2 + s_b) *
                      Fintype.card F ^ (d_d - d_b + h.natDegree) := by rw [hC_card]
            · have hempty : fib (g_b, b_til) = ∅ := by
                ext x
                simp only [fib, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
                intro _ h1 _; exact hsqf h1
              rw [hempty, Set.ncard_empty]; exact Nat.zero_le _
        _ = GB.card * (Fintype.card F ^ ((n - d_b - d_d) / 2 + s_b) *
              Fintype.card F ^ (d_d - d_b + h.natDegree)) := by simp
        _ = Fintype.card F ^ h.natDegree * Fintype.card F ^ (n - K₂) := by
            rw [Finset.card_product]
            have hG : Gfin.card = Fintype.card F ^ s_b := by
              rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_monicOfDegree,
                Nat.card_eq_fintype_card]
            have hBt : Btfin.card = Fintype.card F ^ (d_b - 2 * s_b) := by
              rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_monicOfDegree,
                Nat.card_eq_fintype_card]
            rw [hG, hBt, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
            congr 1
            obtain ⟨r, hr⟩ := heven
            omega
    · have hempty : Piece s_b = ∅ := by
        ext x
        simp only [Piece, S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        rintro ⟨hx, hQ₂0⟩ ⟨g_b, b_til, hgb, hbt, _, hbeq⟩
        have hfac : wronskianSqrt x.2.1 x.2.2.1 = g_b * wronskianSqrt b_til x.2.2.1 :=
          wronskian_factor_sq hbeq
        rw [hfac] at hQ₂0
        have hQt0 : wronskianSqrt b_til x.2.2.1 = 0 :=
          (mul_eq_zero.mp hQ₂0).resolve_left hgb.1.ne_zero
        have hodd' : Odd ((n - d_d) - (d_b - 2 * s_b)) := by
          obtain ⟨r, hr⟩ := hodd; exact ⟨r + s_b, by omega⟩
        have hmon := wronskianSqrt_mem_monicOfDegree_of_odd hbt hx.2.2.1 (by omega) hodd'
        exact hmon.1.ne_zero hQt0
      rw [hempty, Set.ncard_empty]; exact Nat.zero_le _
  calc Set.ncard S
      ≤ Set.ncard (⋃ s_b ∈ (Finset.range (d_b / 2 + 1) : Set ℕ), Piece s_b) :=
        Set.ncard_le_ncard hcov hUfin
    _ ≤ ∑ s_b ∈ Finset.range (d_b / 2 + 1), Set.ncard (Piece s_b) :=
        ncard_biUnion_finset_le' _ Piece hPfin
    _ ≤ ∑ _s_b ∈ Finset.range (d_b / 2 + 1),
          Fintype.card F ^ h.natDegree * Fintype.card F ^ (n - K₂) := Finset.sum_le_sum hpiece
    _ = (d_b / 2 + 1) * (Fintype.card F ^ h.natDegree * Fintype.card F ^ (n - K₂)) := by simp
    _ ≤ (d_b + 1) * Fintype.card F ^ h.natDegree * Fintype.card F ^ (n - K₂) := by
        rw [mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)

/-- **Frobenius–semilinear kernel bound for fixed `(b, Q₂, V₁)` in Bound VI:**
for fixed `b ∈ M_{d_b}`, `Q₂ ≠ 0` of degree `k₂`, `V₁ ≠ 0`, and `M = A_M.natDegree + S_M.natDegree`
where `Q₂_mon / gcd(b * V₁, Q₂_mon) = A_M ^ 2 * S_M` (`S_M` squarefree), the number of pairs
`(P, d) ∈ monicOfDegree F ℓ × monicOfDegree F d_d` satisfying the cross-identity
`b * V₁ * P ^ 2 + d * Q₂ = polySqrt (Polynomial.derivative (b * d * h))` is at most
`|F| ^ (ℓ - M) * 2 ^ (min ℓ M + (D_rem - k₂))`, where `D_rem = (d_b + d_d + h.natDegree + 1) / 2`. -/
private lemma boundVI_kernel_le {h : F[X]} {d_b d_d ℓ : ℕ}
    {b Q₂ V₁ A_M S_M : F[X]}
    (hb : b ∈ monicOfDegree F d_b) (hQ₂ : Q₂ ≠ 0) (hV₁ : V₁ ≠ 0)
    (hAM : A_M.Monic) (hSM : S_M.Monic) (hSM_sqf : Squarefree S_M)
    (hQ₂_eq : (Polynomial.C Q₂.leadingCoeff⁻¹ * Q₂) /
        normalize (EuclideanDomain.gcd (b * V₁) (Polynomial.C Q₂.leadingCoeff⁻¹ * Q₂)) =
        A_M ^ 2 * S_M) :
    Set.ncard {pd : F[X] × F[X] |
        pd.1 ∈ monicOfDegree F ℓ ∧ pd.2 ∈ monicOfDegree F d_d ∧
        b * V₁ * pd.1 ^ 2 + pd.2 * Q₂ = polySqrt (Polynomial.derivative (b * pd.2 * h))} ≤
      Fintype.card F ^ (ℓ - (A_M.natDegree + S_M.natDegree)) *
        2 ^ (min ℓ (A_M.natDegree + S_M.natDegree) +
          ((d_b + d_d + h.natDegree + 1) / 2 - Q₂.natDegree)) := by
  set k₂ : ℕ := Q₂.natDegree
  set D_rem : ℕ := (d_b + d_d + h.natDegree + 1) / 2
  set D_w : ℕ := D_rem - k₂
  set M : ℕ := A_M.natDegree + S_M.natDegree
  set c₂ : F := Q₂.leadingCoeff
  have hc₂ : c₂ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ₂
  set Q₂_mon : F[X] := Polynomial.C c₂⁻¹ * Q₂
  have hQ₂_mon : Q₂_mon.Monic := by
    dsimp only [Q₂_mon, c₂]; rw [mul_comm]; exact Polynomial.monic_mul_leadingCoeff_inv hQ₂
  have hQ₂_mon_deg : Q₂_mon.natDegree = k₂ := by
    dsimp only [Q₂_mon, k₂]; exact Polynomial.natDegree_C_mul (inv_ne_zero hc₂)
  have hQ₂_eq_C : Q₂ = Polynomial.C c₂ * Q₂_mon := by
    dsimp only [Q₂_mon]
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc₂, map_one, one_mul]
  -- Pick a finite-dimensional codomain `W = degreeLT F D_out` containing all outputs of `S₁` and `S₂`.
  set D_out : ℕ := k₂ + D_w + d_b + h.natDegree + V₁.natDegree + 2 * ℓ + 4
  let V := Polynomial.degreeLT F ℓ × Polynomial.degreeLT F D_w
  let W := Polynomial.degreeLT F D_out
  -- Helper: `deg(u.comp (X ^ 2)) < 2 * ℓ` for `u ∈ degreeLT F ℓ`.
  have hcomp_deg : ∀ u : Polynomial.degreeLT F ℓ,
      ((u : F[X]).comp (Polynomial.X ^ 2)).degree < ((2 * ℓ : ℕ) : WithBot ℕ) := by
    intro u
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro k hk
    rw [coeff_comp_X_sq]
    split_ifs with he
    · have hu_lt : (u : F[X]).degree < (ℓ : WithBot ℕ) := Polynomial.mem_degreeLT.mp u.2
      exact Polynomial.coeff_eq_zero_of_degree_lt
        (lt_of_lt_of_le hu_lt (Nat.cast_le.mpr (by omega)))
    · rfl
  -- Helper: `divByMonic` and `modByMonic` by `Q₂_mon` are `F`-linear.
  have hdiv_add : ∀ p q : F[X], (p + q) /ₘ Q₂_mon = p /ₘ Q₂_mon + q /ₘ Q₂_mon :=
    fun p q ↦ Polynomial.add_divByMonic p q
  have hmod_add : ∀ p q : F[X], (p + q) %ₘ Q₂_mon = p %ₘ Q₂_mon + q %ₘ Q₂_mon :=
    fun p q ↦ Polynomial.add_modByMonic p q
  have hdivmod_uniq : ∀ (p q₁ r₁ q₂ r₂ : F[X]),
      r₁ + Q₂_mon * q₁ = p → r₁.degree < Q₂_mon.degree →
      r₂ + Q₂_mon * q₂ = p → r₂.degree < Q₂_mon.degree →
      q₁ = q₂ ∧ r₁ = r₂ := by
    intro p q₁ r₁ q₂ r₂ h1 hr₁ h2 hr₂
    have hq_eq : q₁ = q₂ := by
      by_contra hne
      have hsub_ne : q₁ - q₂ ≠ 0 := sub_ne_zero.mpr hne
      have heq : Q₂_mon * (q₁ - q₂) = r₂ - r₁ := by linear_combination h1 - h2
      have hlt : (Q₂_mon * (q₁ - q₂)).degree < Q₂_mon.degree := by
        rw [heq]; exact lt_of_le_of_lt (Polynomial.degree_sub_le r₂ r₁) (max_lt hr₂ hr₁)
      have hge : Q₂_mon.degree ≤ (Q₂_mon * (q₁ - q₂)).degree := by
        rw [Polynomial.degree_eq_natDegree hQ₂_mon.ne_zero,
          Polynomial.degree_eq_natDegree (mul_ne_zero hQ₂_mon.ne_zero hsub_ne),
          Polynomial.natDegree_mul hQ₂_mon.ne_zero hsub_ne, Nat.cast_le]
        omega
      exact not_lt_of_ge hge hlt
    subst hq_eq
    exact ⟨rfl, by linear_combination h1 - h2⟩
  have hdiv_smul : ∀ (c : F) (p : F[X]), (c • p) /ₘ Q₂_mon = c • (p /ₘ Q₂_mon) := by
    intro c p
    have h1 : c • (p %ₘ Q₂_mon) + Q₂_mon * (c • (p /ₘ Q₂_mon)) = c • p := by
      rw [mul_smul_comm, ← smul_add, Polynomial.modByMonic_add_div p Q₂_mon]
    have h2 : (c • (p %ₘ Q₂_mon)).degree < Q₂_mon.degree :=
      lt_of_le_of_lt (Polynomial.degree_smul_le c _) (Polynomial.degree_modByMonic_lt p hQ₂_mon)
    exact (hdivmod_uniq (c • p) ((c • p) /ₘ Q₂_mon) ((c • p) %ₘ Q₂_mon)
      (c • (p /ₘ Q₂_mon)) (c • (p %ₘ Q₂_mon)) (Polynomial.modByMonic_add_div (c • p) Q₂_mon)
      (Polynomial.degree_modByMonic_lt (c • p) hQ₂_mon) h1 h2).1
  have hmod_smul : ∀ (c : F) (p : F[X]), (c • p) %ₘ Q₂_mon = c • (p %ₘ Q₂_mon) := by
    intro c p
    have h1 : c • (p %ₘ Q₂_mon) + Q₂_mon * (c • (p /ₘ Q₂_mon)) = c • p := by
      rw [mul_smul_comm, ← smul_add, Polynomial.modByMonic_add_div p Q₂_mon]
    have h2 : (c • (p %ₘ Q₂_mon)).degree < Q₂_mon.degree :=
      lt_of_le_of_lt (Polynomial.degree_smul_le c _) (Polynomial.degree_modByMonic_lt p hQ₂_mon)
    exact (hdivmod_uniq (c • p) ((c • p) /ₘ Q₂_mon) ((c • p) %ₘ Q₂_mon)
      (c • (p /ₘ Q₂_mon)) (c • (p %ₘ Q₂_mon)) (Polynomial.modByMonic_add_div (c • p) Q₂_mon)
      (Polynomial.degree_modByMonic_lt (c • p) hQ₂_mon) h1 h2).2
  -- Degree membership in `W = degreeLT F D_out`.
  have hS₁_mem : ∀ v : V,
      (b * V₁ * (v.1 : F[X]).comp (Polynomial.X ^ 2)) %ₘ Q₂_mon + (v.2 : F[X]) * Q₂_mon ∈ W := by
    intro ⟨u, w₀⟩
    rw [Polynomial.mem_degreeLT]
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · have h1 := Polynomial.degree_modByMonic_lt (b * V₁ * (u : F[X]).comp (Polynomial.X ^ 2)) hQ₂_mon
      rw [Polynomial.degree_eq_natDegree hQ₂_mon.ne_zero, hQ₂_mon_deg] at h1
      exact lt_of_lt_of_le h1 (Nat.cast_le.mpr (by omega))
    · by_cases hw0 : (w₀ : F[X]) = 0
      · simp [hw0]
      · have hw_lt : (w₀ : F[X]).natDegree < D_w := by
          have h := Polynomial.mem_degreeLT.mp w₀.2
          rwa [Polynomial.degree_eq_natDegree hw0, Nat.cast_lt] at h
        rw [Polynomial.degree_eq_natDegree (mul_ne_zero hw0 hQ₂_mon.ne_zero),
          Polynomial.natDegree_mul hw0 hQ₂_mon.ne_zero, hQ₂_mon_deg, Nat.cast_lt]
        omega
  have hS₂_mem : ∀ v : V,
      polySqrt (Polynomial.derivative (b * h * (c₂⁻¹ •
        ((b * V₁ * (v.1 : F[X]).comp (Polynomial.X ^ 2)) /ₘ Q₂_mon + (v.2 : F[X]))))) ∈ W := by
    intro ⟨u, w₀⟩
    rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
    intro j hj
    rw [coeff_polySqrt, Polynomial.coeff_derivative]
    have hcoeff0 : (b * h * (c₂⁻¹ •
        ((b * V₁ * (u : F[X]).comp (Polynomial.X ^ 2)) /ₘ Q₂_mon + (w₀ : F[X])))).coeff (2 * j + 1) = 0 := by
      have hdiv_deg : ((b * V₁ * (u : F[X]).comp (Polynomial.X ^ 2)) /ₘ Q₂_mon).degree <
          ((d_b + V₁.natDegree + 2 * ℓ + 1 : ℕ) : WithBot ℕ) := by
        have h1 := Polynomial.degree_divByMonic_le (b * V₁ * (u : F[X]).comp (Polynomial.X ^ 2)) Q₂_mon
        refine lt_of_le_of_lt h1 ?_
        by_cases h0 : (u : F[X]).comp (Polynomial.X ^ 2) = 0
        · rw [h0, mul_zero, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
        · have hlt := hcomp_deg u
          rw [Polynomial.degree_eq_natDegree h0, Nat.cast_lt] at hlt
          have hne : b * V₁ * (u : F[X]).comp (Polynomial.X ^ 2) ≠ 0 :=
            mul_ne_zero (mul_ne_zero hb.1.ne_zero hV₁) h0
          rw [Polynomial.degree_eq_natDegree hne,
            Polynomial.natDegree_mul (mul_ne_zero hb.1.ne_zero hV₁) h0,
            Polynomial.natDegree_mul hb.1.ne_zero hV₁, hb.2, Nat.cast_lt]
          omega
      have hsum_deg : (c₂⁻¹ • ((b * V₁ * (u : F[X]).comp (Polynomial.X ^ 2)) /ₘ Q₂_mon + (w₀ : F[X]))).degree <
          ((D_w + d_b + V₁.natDegree + 2 * ℓ + 1 : ℕ) : WithBot ℕ) := by
        refine lt_of_le_of_lt (Polynomial.degree_smul_le _ _) ?_
        refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
        · exact lt_of_lt_of_le hdiv_deg (Nat.cast_le.mpr (by omega))
        · exact lt_of_lt_of_le (Polynomial.mem_degreeLT.mp w₀.2) (Nat.cast_le.mpr (by omega))
      have hbh_deg : (b * h).degree ≤ ((d_b + h.natDegree : ℕ) : WithBot ℕ) := by
        by_cases hh0 : h = 0
        · simp [hh0]
        · rw [Polynomial.degree_eq_natDegree (mul_ne_zero hb.1.ne_zero hh0),
            Polynomial.natDegree_mul hb.1.ne_zero hh0, hb.2]
      have htot : (b * h * (c₂⁻¹ •
          ((b * V₁ * (u : F[X]).comp (Polynomial.X ^ 2)) /ₘ Q₂_mon + (w₀ : F[X])))).degree <
          ((2 * j + 1 : ℕ) : WithBot ℕ) := by
        by_cases hh0 : h = 0
        · rw [hh0, mul_zero, zero_mul, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
        · refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
          have hbh_ne : (b * h).degree ≠ ⊥ := by
            rw [Polynomial.degree_eq_natDegree (mul_ne_zero hb.1.ne_zero hh0)]
            exact WithBot.coe_ne_bot
          have hlt2 : ((d_b + h.natDegree : ℕ) : WithBot ℕ) +
              ((D_w + d_b + V₁.natDegree + 2 * ℓ + 1 : ℕ) : WithBot ℕ) ≤
              ((2 * j + 1 : ℕ) : WithBot ℕ) := by
            rw [← Nat.cast_add, Nat.cast_le]
            omega
          exact lt_of_lt_of_le (WithBot.add_lt_add_of_le_of_lt hbh_ne hbh_deg hsum_deg) hlt2
      exact Polynomial.coeff_eq_zero_of_degree_lt htot
    rw [hcoeff0, zero_mul, map_zero]
  -- Define the `F`-linear map `S₁ : V →ₗ[F] W` and `frobInv`-semilinear map `S₂ : V →ₛₗ[σ] W`.
  let S₁ : V →ₗ[F] W :=
    { toFun := fun v ↦ ⟨(b * V₁ * (v.1 : F[X]).comp (Polynomial.X ^ 2)) %ₘ Q₂_mon +
          (v.2 : F[X]) * Q₂_mon, hS₁_mem v⟩
      map_add' := fun v₁ v₂ ↦ Subtype.ext <| by
        change (b * V₁ * ((v₁.1 : F[X]) + (v₂.1 : F[X])).comp (Polynomial.X ^ 2)) %ₘ Q₂_mon +
            ((v₁.2 : F[X]) + (v₂.2 : F[X])) * Q₂_mon =
          ((b * V₁ * (v₁.1 : F[X]).comp (Polynomial.X ^ 2)) %ₘ Q₂_mon + (v₁.2 : F[X]) * Q₂_mon) +
          ((b * V₁ * (v₂.1 : F[X]).comp (Polynomial.X ^ 2)) %ₘ Q₂_mon + (v₂.2 : F[X]) * Q₂_mon)
        rw [Polynomial.add_comp, mul_add, hmod_add, add_mul]
        abel
      map_smul' := fun c v ↦ Subtype.ext <| by
        change (b * V₁ * (c • (v.1 : F[X])).comp (Polynomial.X ^ 2)) %ₘ Q₂_mon +
            (c • (v.2 : F[X])) * Q₂_mon =
          c • ((b * V₁ * (v.1 : F[X]).comp (Polynomial.X ^ 2)) %ₘ Q₂_mon + (v.2 : F[X]) * Q₂_mon)
        rw [Polynomial.smul_comp, mul_smul_comm, hmod_smul, smul_mul_assoc, smul_add] }
  let S₂ : V →ₛₗ[(frobeniusEquiv F 2).symm.toRingHom] W :=
    { toFun := fun v ↦ ⟨polySqrt (Polynomial.derivative (b * h * (c₂⁻¹ •
          ((b * V₁ * (v.1 : F[X]).comp (Polynomial.X ^ 2)) /ₘ Q₂_mon + (v.2 : F[X]))))), hS₂_mem v⟩
      map_add' := fun v₁ v₂ ↦ Subtype.ext <| by
        change polySqrt (Polynomial.derivative (b * h * (c₂⁻¹ •
          ((b * V₁ * ((v₁.1 : F[X]) + (v₂.1 : F[X])).comp (Polynomial.X ^ 2)) /ₘ Q₂_mon +
            ((v₁.2 : F[X]) + (v₂.2 : F[X])))))) =
          polySqrt (Polynomial.derivative (b * h * (c₂⁻¹ •
            ((b * V₁ * (v₁.1 : F[X]).comp (Polynomial.X ^ 2)) /ₘ Q₂_mon + (v₁.2 : F[X]))))) +
          polySqrt (Polynomial.derivative (b * h * (c₂⁻¹ •
            ((b * V₁ * (v₂.1 : F[X]).comp (Polynomial.X ^ 2)) /ₘ Q₂_mon + (v₂.2 : F[X])))))
        rw [Polynomial.add_comp, mul_add, hdiv_add]
        have hrew : (b * V₁ * (v₁.1 : F[X]).comp (Polynomial.X ^ 2)) /ₘ Q₂_mon +
            (b * V₁ * (v₂.1 : F[X]).comp (Polynomial.X ^ 2)) /ₘ Q₂_mon +
            ((v₁.2 : F[X]) + (v₂.2 : F[X])) =
            ((b * V₁ * (v₁.1 : F[X]).comp (Polynomial.X ^ 2)) /ₘ Q₂_mon + (v₁.2 : F[X])) +
            ((b * V₁ * (v₂.1 : F[X]).comp (Polynomial.X ^ 2)) /ₘ Q₂_mon + (v₂.2 : F[X])) := by abel
        rw [hrew, smul_add, mul_add, map_add, polySqrt_add]
      map_smul' := fun c v ↦ Subtype.ext <| by
        change polySqrt (Polynomial.derivative (b * h * (c₂⁻¹ •
          ((b * V₁ * (c • (v.1 : F[X])).comp (Polynomial.X ^ 2)) /ₘ Q₂_mon +
            (c • (v.2 : F[X])))))) =
          (frobeniusEquiv F 2).symm c • polySqrt (Polynomial.derivative (b * h * (c₂⁻¹ •
            ((b * V₁ * (v.1 : F[X]).comp (Polynomial.X ^ 2)) /ₘ Q₂_mon + (v.2 : F[X])))))
        rw [Polynomial.smul_comp, mul_smul_comm c (b * V₁), hdiv_smul, ← smul_add,
          smul_comm c₂⁻¹ c, mul_smul_comm c (b * h), map_smul, polySqrt_smul] }
  -- Compute `finrank (ker S₁) = ℓ - M` and `finrank (range S₁) = min ℓ M + D_w`.
  have : FiniteDimensional F (Polynomial.degreeLT F ℓ) :=
    (Polynomial.degreeLTEquiv F ℓ).symm.finiteDimensional
  have : FiniteDimensional F (Polynomial.degreeLT F D_w) :=
    (Polynomial.degreeLTEquiv F D_w).symm.finiteDimensional
  have : FiniteDimensional F W :=
    (Polynomial.degreeLTEquiv F D_out).symm.finiteDimensional
  have hker_iff : ∀ v : V, v ∈ LinearMap.ker S₁ ↔
      v.2 = 0 ∧ A_M * S_M ∣ (v.1 : F[X]).map (frobeniusEquiv F 2).symm.toRingHom := by
    intro ⟨u, w₀⟩
    rw [LinearMap.mem_ker, Subtype.ext_iff]
    change (b * V₁ * (u : F[X]).comp (Polynomial.X ^ 2)) %ₘ Q₂_mon + (w₀ : F[X]) * Q₂_mon = 0 ↔ _
    have hsplit : (b * V₁ * (u : F[X]).comp (Polynomial.X ^ 2)) %ₘ Q₂_mon + (w₀ : F[X]) * Q₂_mon = 0 ↔
        (w₀ : F[X]) = 0 ∧ Q₂_mon ∣ b * V₁ * (u : F[X]).comp (Polynomial.X ^ 2) := by
      constructor
      · intro h0
        have hw0 : (w₀ : F[X]) = 0 := by
          by_contra hne
          have h1 : (b * V₁ * (u : F[X]).comp (Polynomial.X ^ 2)) %ₘ Q₂_mon =
              -((w₀ : F[X]) * Q₂_mon) := eq_neg_of_add_eq_zero_left h0
          have hlt := Polynomial.degree_modByMonic_lt (b * V₁ * (u : F[X]).comp (Polynomial.X ^ 2)) hQ₂_mon
          rw [h1, Polynomial.degree_neg] at hlt
          have hle : Q₂_mon.degree ≤ ((w₀ : F[X]) * Q₂_mon).degree := by
            rw [Polynomial.degree_eq_natDegree hQ₂_mon.ne_zero,
              Polynomial.degree_eq_natDegree (mul_ne_zero hne hQ₂_mon.ne_zero),
              Polynomial.natDegree_mul hne hQ₂_mon.ne_zero, Nat.cast_le]
            omega
          exact not_lt_of_ge hle hlt
        rw [hw0, zero_mul, add_zero] at h0
        exact ⟨hw0, (Polynomial.modByMonic_eq_zero_iff_dvd hQ₂_mon).mp h0⟩
      · rintro ⟨hw0, hdvd⟩
        rw [hw0, zero_mul, add_zero, (Polynomial.modByMonic_eq_zero_iff_dvd hQ₂_mon).mpr hdvd]
    rw [hsplit]
    dsimp only
    refine and_congr ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩ ?_
    -- `Q₂_mon ∣ b * V₁ * u.comp (X ^ 2) ↔ A_M * S_M ∣ u.map frobInv`.
    set g := normalize (EuclideanDomain.gcd (b * V₁) Q₂_mon)
    have hgc_ne : EuclideanDomain.gcd (b * V₁) Q₂_mon ≠ 0 :=
      fun h0 ↦ hQ₂_mon.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
    have hg_mon : g.Monic := Polynomial.monic_normalize hgc_ne
    have hg_dvd_bV : g ∣ b * V₁ :=
      (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_left _ _)
    have hg_dvd_Q : g ∣ Q₂_mon :=
      (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_right _ _)
    have hQ_eq : Q₂_mon = g * (A_M ^ 2 * S_M) := by
      rw [← hQ₂_eq]
      exact (EuclideanDomain.mul_div_cancel' hg_mon.ne_zero hg_dvd_Q).symm
    have hbV_eq : b * V₁ = g * ((b * V₁) / g) :=
      (EuclideanDomain.mul_div_cancel' hg_mon.ne_zero hg_dvd_bV).symm
    have hcop_div : IsCoprime ((b * V₁) / g) (A_M ^ 2 * S_M) := by
      obtain ⟨u', hu'⟩ := (normalize_associated (EuclideanDomain.gcd (b * V₁) Q₂_mon)).symm
      refine ⟨EuclideanDomain.gcdA (b * V₁) Q₂_mon * (u' : F[X]),
        EuclideanDomain.gcdB (b * V₁) Q₂_mon * (u' : F[X]), mul_left_cancel₀ hg_mon.ne_zero ?_⟩
      have hab := EuclideanDomain.gcd_eq_gcd_ab (b * V₁) Q₂_mon
      calc g * (EuclideanDomain.gcdA (b * V₁) Q₂_mon * (u' : F[X]) * ((b * V₁) / g) +
            EuclideanDomain.gcdB (b * V₁) Q₂_mon * (u' : F[X]) * (A_M ^ 2 * S_M))
          = (g * ((b * V₁) / g) * EuclideanDomain.gcdA (b * V₁) Q₂_mon +
             g * (A_M ^ 2 * S_M) * EuclideanDomain.gcdB (b * V₁) Q₂_mon) * (u' : F[X]) := by ring
        _ = (b * V₁ * EuclideanDomain.gcdA (b * V₁) Q₂_mon +
             Q₂_mon * EuclideanDomain.gcdB (b * V₁) Q₂_mon) * (u' : F[X]) := by
            rw [← hbV_eq, ← hQ_eq]
        _ = EuclideanDomain.gcd (b * V₁) Q₂_mon * (u' : F[X]) := by rw [← hab]
        _ = g := hu'
        _ = g * 1 := (mul_one g).symm
    have hcomp_sq : (u : F[X]).comp (Polynomial.X ^ 2) =
        ((u : F[X]).map (frobeniusEquiv F 2).symm.toRingHom) ^ 2 := by
      ext k
      rw [coeff_comp_X_sq]
      rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · have he : Even (j + j) := ⟨j, rfl⟩
        have hdiv : (j + j) / 2 = j := by omega
        simp only [he, ↓reduceIte, hdiv]
        rw [← two_mul, coeff_sq_even, Polynomial.coeff_map]
        change (u : F[X]).coeff j =
          (frobeniusEquiv F 2) ((frobeniusEquiv F 2).symm ((u : F[X]).coeff j))
        exact ((frobeniusEquiv F 2).apply_symm_apply _).symm
      · have ho : ¬ Even (2 * j + 1) := by rintro ⟨m, hm⟩; omega
        simp only [ho, ↓reduceIte, coeff_sq_odd]
    set p := (u : F[X]).map (frobeniusEquiv F 2).symm.toRingHom
    rw [hcomp_sq]
    constructor
    · intro hdvd
      rw [hQ_eq, hbV_eq, mul_assoc] at hdvd
      have hd1 : A_M ^ 2 * S_M ∣ (b * V₁) / g * p ^ 2 := (mul_dvd_mul_iff_left hg_mon.ne_zero).mp hdvd
      have hd2 : A_M ^ 2 * S_M ∣ p ^ 2 := hcop_div.symm.dvd_of_dvd_mul_left hd1
      have hAM_dvd_p : A_M ∣ p := by
        have h1 : A_M ^ 2 ∣ p ^ 2 := (dvd_mul_right (A_M ^ 2) S_M).trans hd2
        obtain ⟨q, hq⟩ := h1
        have hq_sq : q = (polySqrt q) ^ 2 := by
          refine eq_sq_of_derivative_eq_zero ?_
          have hd0 : Polynomial.derivative (A_M ^ 2 * q) = 0 := by
            rw [← hq]; exact derivative_sq_eq_zero p
          rw [Polynomial.derivative_mul, derivative_sq_eq_zero, zero_mul, zero_add] at hd0
          exact (mul_eq_zero.mp hd0).resolve_left (pow_ne_zero 2 hAM.ne_zero)
        have hp_eq : p = A_M * polySqrt q := poly_sq_injective (by rw [mul_pow, ← hq_sq, hq])
        exact ⟨polySqrt q, hp_eq⟩
      obtain ⟨p', hp'⟩ := hAM_dvd_p
      rw [hp', mul_pow] at hd2
      have hSM_dvd : S_M ∣ p' ^ 2 := (mul_dvd_mul_iff_left (pow_ne_zero 2 hAM.ne_zero)).mp hd2
      obtain ⟨r, hr⟩ := dvd_of_squarefree_dvd_sq hSM_sqf hSM_dvd
      exact ⟨r, by rw [hp', hr, mul_assoc]⟩
    · rintro ⟨r, hr⟩
      rw [hQ_eq, hbV_eq, mul_assoc, hr]
      have hrew : (b * V₁) / g * (A_M * S_M * r) ^ 2 =
          (A_M ^ 2 * S_M) * ((b * V₁) / g * S_M * r ^ 2) := by ring
      rw [hrew]
      exact mul_dvd_mul_left g (dvd_mul_right _ _)
  -- Compute `Nat.card (ker S₁)` and deduce `finrank (ker S₁)` and `finrank (range S₁)`.
  have hcard_ker : Nat.card (LinearMap.ker S₁) = Fintype.card F ^ (ℓ - M) := by
    let Ktarget : Set F[X] := {p : F[X] | p.degree < (ℓ : ℕ) ∧ A_M * S_M ∣ p}
    let ψ : LinearMap.ker S₁ ≃ Ktarget :=
      { toFun := fun v ↦ ⟨(v.1.1 : F[X]).map (frobeniusEquiv F 2).symm.toRingHom, by
          refine ⟨?_, ((hker_iff v.1).mp v.2).2⟩
          rw [Polynomial.degree_lt_iff_coeff_zero]
          intro j hj
          rw [Polynomial.coeff_map,
            Polynomial.coeff_eq_zero_of_degree_lt
              (lt_of_lt_of_le (Polynomial.mem_degreeLT.mp v.1.1.2) (WithBot.coe_le_coe.mpr hj)),
            map_zero]⟩
        invFun := fun p ↦ ⟨(⟨p.1.map (frobeniusEquiv F 2).toRingHom, by
          rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
          intro j hj
          rw [Polynomial.coeff_map,
            Polynomial.coeff_eq_zero_of_degree_lt
              (lt_of_lt_of_le p.2.1 (WithBot.coe_le_coe.mpr hj)),
            map_zero]⟩, 0), (hker_iff _).mpr ⟨rfl, by
          have hcomp : (p.1.map (frobeniusEquiv F 2).toRingHom).map
              (frobeniusEquiv F 2).symm.toRingHom = p.1 := by
            ext j
            rw [Polynomial.coeff_map, Polynomial.coeff_map]
            exact (frobeniusEquiv F 2).symm_apply_apply _
          change A_M * S_M ∣ (p.1.map (frobeniusEquiv F 2).toRingHom).map
              (frobeniusEquiv F 2).symm.toRingHom
          rw [hcomp]
          exact p.2.2⟩⟩
        left_inv := fun v ↦ Subtype.ext <| Prod.ext (Subtype.ext <| by
          ext j
          dsimp only
          rw [Polynomial.coeff_map, Polynomial.coeff_map]
          exact (frobeniusEquiv F 2).apply_symm_apply _) (((hker_iff v.1).mp v.2).1.symm)
        right_inv := fun p ↦ Subtype.ext <| by
          ext j
          dsimp only
          rw [Polynomial.coeff_map, Polynomial.coeff_map]
          exact (frobeniusEquiv F 2).symm_apply_apply _ }
    rw [Nat.card_congr ψ, Nat.card_coe_set_eq,
      ncard_degreeLT_dvd (hAM.mul hSM).ne_zero, Polynomial.natDegree_mul hAM.ne_zero hSM.ne_zero,
      Nat.card_eq_fintype_card]
  have hfinrank_ker : Module.finrank F (LinearMap.ker S₁) = ℓ - M := by
    have hpow : Fintype.card F ^ Module.finrank F (LinearMap.ker S₁) = Fintype.card F ^ (ℓ - M) := by
      rw [← hcard_ker, Module.natCard_eq_pow_finrank (K := F) (V := LinearMap.ker S₁),
        Nat.card_eq_fintype_card]
    exact Nat.pow_right_injective (Fintype.one_lt_card : 1 < Fintype.card F) hpow
  have hfinrank_V : Module.finrank F V = ℓ + D_w := by
    rw [Module.finrank_prod, (Polynomial.degreeLTEquiv F ℓ).finrank_eq,
      (Polynomial.degreeLTEquiv F D_w).finrank_eq, Module.finrank_fin_fun, Module.finrank_fin_fun]
  have hfinrank_range : Module.finrank F (LinearMap.range S₁) = min ℓ M + D_w := by
    have hrn := LinearMap.finrank_range_add_finrank_ker S₁
    rw [hfinrank_V, hfinrank_ker] at hrn
    omega
  -- Construct the constant RHS `w_const ∈ W` and inject our `(P, d)` set into `{v : V // S₁ v + S₂ v = w_const}`.
  set q₀ : F[X] := (b * V₁ * Polynomial.X ^ (2 * ℓ)) /ₘ Q₂_mon
  set r₀ : F[X] := (b * V₁ * Polynomial.X ^ (2 * ℓ)) %ₘ Q₂_mon
  set w_poly : F[X] := r₀ + polySqrt (Polynomial.derivative (b * h * (c₂⁻¹ • q₀)))
  have hw_mem : w_poly ∈ W := by
    rw [Polynomial.mem_degreeLT]
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · have h1 := Polynomial.degree_modByMonic_lt (b * V₁ * Polynomial.X ^ (2 * ℓ)) hQ₂_mon
      rw [Polynomial.degree_eq_natDegree hQ₂_mon.ne_zero, hQ₂_mon_deg] at h1
      exact lt_of_lt_of_le h1 (Nat.cast_le.mpr (by omega))
    · rw [Polynomial.degree_lt_iff_coeff_zero]
      intro j hj
      rw [coeff_polySqrt, Polynomial.coeff_derivative]
      have hq0_deg : q₀.degree ≤ ((d_b + V₁.natDegree + 2 * ℓ : ℕ) : WithBot ℕ) := by
        refine (Polynomial.degree_divByMonic_le _ Q₂_mon).trans ?_
        have hne : b * V₁ * (Polynomial.X : F[X]) ^ (2 * ℓ) ≠ 0 :=
          mul_ne_zero (mul_ne_zero hb.1.ne_zero hV₁) (pow_ne_zero _ Polynomial.X_ne_zero)
        rw [Polynomial.degree_eq_natDegree hne,
          Polynomial.natDegree_mul (mul_ne_zero hb.1.ne_zero hV₁) (pow_ne_zero _ Polynomial.X_ne_zero),
          Polynomial.natDegree_mul hb.1.ne_zero hV₁, hb.2, Polynomial.natDegree_X_pow]
      have hbh_deg : (b * h).degree ≤ ((d_b + h.natDegree : ℕ) : WithBot ℕ) := by
        by_cases hh0 : h = 0
        · simp [hh0]
        · rw [Polynomial.degree_eq_natDegree (mul_ne_zero hb.1.ne_zero hh0),
            Polynomial.natDegree_mul hb.1.ne_zero hh0, hb.2]
      have htot : (b * h * (c₂⁻¹ • q₀)).degree < ((2 * j + 1 : ℕ) : WithBot ℕ) := by
        refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
        have h1 : (c₂⁻¹ • q₀).degree ≤ ((d_b + V₁.natDegree + 2 * ℓ : ℕ) : WithBot ℕ) :=
          (Polynomial.degree_smul_le _ _).trans hq0_deg
        have h2 : (b * h).degree + (c₂⁻¹ • q₀).degree ≤
            ((d_b + h.natDegree + (d_b + V₁.natDegree + 2 * ℓ) : ℕ) : WithBot ℕ) := by
          rw [Nat.cast_add]; exact add_le_add hbh_deg h1
        exact lt_of_le_of_lt h2 (Nat.cast_lt.mpr (by omega))
      rw [Polynomial.coeff_eq_zero_of_degree_lt htot, zero_mul, map_zero]
  let w_const : W := ⟨w_poly, hw_mem⟩
  set Sol : Set (F[X] × F[X]) :=
    {pd | pd.1 ∈ monicOfDegree F ℓ ∧ pd.2 ∈ monicOfDegree F d_d ∧
      b * V₁ * pd.1 ^ 2 + pd.2 * Q₂ = polySqrt (Polynomial.derivative (b * pd.2 * h))}
  have hSol_fin : Sol.Finite :=
    ((monicOfDegree_finite ℓ).prod (monicOfDegree_finite d_d)).subset fun _ h ↦ ⟨h.1, h.2.1⟩
  have hV_fin : Finite V := by
    have : Finite (Polynomial.degreeLT F ℓ) :=
      Finite.of_equiv _ (Polynomial.degreeLTEquiv F ℓ).symm.toEquiv
    have : Finite (Polynomial.degreeLT F D_w) :=
      Finite.of_equiv _ (Polynomial.degreeLTEquiv F D_w).symm.toEquiv
    infer_instance
  -- Build the injection `Sol → {v : V // S₁ v + S₂ v = w_const}`.
  let emb : Sol → {v : V // S₁ v + S₂ v = w_const} := fun ⟨⟨P, d⟩, hP, hd, hcross⟩ ↦
    let p₀ : F[X] := P - Polynomial.X ^ ℓ
    let u₀ : F[X] := p₀.map (frobeniusEquiv F 2).toRingHom
    have hp₀_deg : p₀.degree < (ℓ : WithBot ℕ) := by
      have hdeg_P : P.degree = (ℓ : WithBot ℕ) := by
        rw [Polynomial.degree_eq_natDegree hP.1.ne_zero, hP.2]
      have hdeg_X : (Polynomial.X ^ ℓ : F[X]).degree = (ℓ : WithBot ℕ) := Polynomial.degree_X_pow ℓ
      rw [← hdeg_P]
      exact Polynomial.degree_sub_lt_left (hdeg_P.trans hdeg_X.symm) hP.1.ne_zero
        (by rw [hP.1.leadingCoeff, (Polynomial.monic_X_pow ℓ).leadingCoeff])
    have hu₀_mem : u₀ ∈ Polynomial.degreeLT F ℓ := by
      rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
      intro j hj
      rw [Polynomial.coeff_map,
        Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hp₀_deg (WithBot.coe_le_coe.mpr hj)),
        map_zero]
    have hP2_eq : P ^ 2 = Polynomial.X ^ (2 * ℓ) + u₀.comp (Polynomial.X ^ 2) := by
      have hP_eq : P = Polynomial.X ^ ℓ + p₀ := by dsimp only [p₀]; rw [add_sub_cancel]
      rw [hP_eq, add_pow_char _ _ 2, ← pow_mul, mul_comm ℓ 2]
      congr 1
      ext k
      rw [coeff_comp_X_sq]
      rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · have he : Even (j + j) := ⟨j, rfl⟩
        have hdiv : (j + j) / 2 = j := by omega
        simp only [he, ↓reduceIte, hdiv]
        rw [← two_mul, coeff_sq_even, Polynomial.coeff_map]
        rfl
      · have ho : ¬ Even (2 * j + 1) := by rintro ⟨m, hm⟩; omega
        simp only [ho, ↓reduceIte, coeff_sq_odd]
    let q_U : F[X] := (b * V₁ * P ^ 2) /ₘ Q₂_mon
    let r_U : F[X] := (b * V₁ * P ^ 2) %ₘ Q₂_mon
    let w₀ : F[X] := c₂ • d - q_U
    have hqU_eq : q_U = q₀ + (b * V₁ * u₀.comp (Polynomial.X ^ 2)) /ₘ Q₂_mon := by
      dsimp only [q_U, q₀]
      rw [hP2_eq, mul_add, hdiv_add]
    have hrU_eq : r_U = r₀ + (b * V₁ * u₀.comp (Polynomial.X ^ 2)) %ₘ Q₂_mon := by
      dsimp only [r_U, r₀]
      rw [hP2_eq, mul_add, hmod_add]
    have hd_eq : d = c₂⁻¹ • (q_U + w₀) := by
      dsimp only [w₀]
      rw [add_sub_cancel, ← mul_smul, inv_mul_cancel₀ hc₂, one_smul]
    have hw₀_mul : w₀ * Q₂_mon = r_U + polySqrt (Polynomial.derivative (b * d * h)) := by
      have hdiv_id : r_U + Q₂_mon * q_U = b * V₁ * P ^ 2 :=
        Polynomial.modByMonic_add_div (b * V₁ * P ^ 2) Q₂_mon
      have hdQ : d * Q₂ = (c₂ • d) * Q₂_mon := by
        rw [hQ₂_eq_C, Polynomial.smul_eq_C_mul]; ring
      have h2 : q_U * Q₂_mon = b * V₁ * P ^ 2 + r_U := by
        have h3 := congrArg (· + r_U) hdiv_id
        rw [mul_comm Q₂_mon q_U, add_comm r_U (q_U * Q₂_mon), add_assoc,
          CharTwo.add_self_eq_zero, add_zero] at h3
        exact h3
      dsimp only [w₀]
      rw [sub_mul, ← hdQ, CharTwo.sub_eq_add, h2, ← add_assoc, add_comm (d * Q₂), hcross, add_comm]
    have hw₀_mem : w₀ ∈ Polynomial.degreeLT F D_w := by
      rw [Polynomial.mem_degreeLT]
      by_cases hw0 : w₀ = 0
      · simp [hw0]
      · have hsqrt_deg : (polySqrt (Polynomial.derivative (b * d * h))).degree <
            (D_rem : WithBot ℕ) := by
          rw [Polynomial.degree_lt_iff_coeff_zero]
          intro j hj
          rw [coeff_polySqrt, Polynomial.coeff_derivative]
          have hbdh_deg : (b * d * h).degree < ((2 * j + 1 : ℕ) : WithBot ℕ) := by
            by_cases hh0 : h = 0
            · rw [hh0, mul_zero, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
            · rw [Polynomial.degree_eq_natDegree (mul_ne_zero (mul_ne_zero hb.1.ne_zero hd.1.ne_zero) hh0),
                Polynomial.natDegree_mul (mul_ne_zero hb.1.ne_zero hd.1.ne_zero) hh0,
                Polynomial.natDegree_mul hb.1.ne_zero hd.1.ne_zero, hb.2, hd.2, Nat.cast_lt]
              omega
          rw [Polynomial.coeff_eq_zero_of_degree_lt hbdh_deg, zero_mul, map_zero]
        have hrU_deg : r_U.degree < (k₂ : WithBot ℕ) := by
          have h1 := Polynomial.degree_modByMonic_lt (b * V₁ * P ^ 2) hQ₂_mon
          rwa [Polynomial.degree_eq_natDegree hQ₂_mon.ne_zero, hQ₂_mon_deg] at h1
        have hmul_lt : (w₀ * Q₂_mon).degree < ((max k₂ D_rem : ℕ) : WithBot ℕ) := by
          rw [hw₀_mul]
          refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
          · exact lt_of_lt_of_le hrU_deg (WithBot.coe_le_coe.mpr (le_max_left _ _))
          · exact lt_of_lt_of_le hsqrt_deg (WithBot.coe_le_coe.mpr (le_max_right _ _))
        rw [Polynomial.degree_eq_natDegree (mul_ne_zero hw0 hQ₂_mon.ne_zero),
          Polynomial.natDegree_mul hw0 hQ₂_mon.ne_zero, hQ₂_mon_deg, Nat.cast_lt] at hmul_lt
        rw [Polynomial.degree_eq_natDegree hw0, Nat.cast_lt]
        omega
    ⟨(⟨u₀, hu₀_mem⟩, ⟨w₀, hw₀_mem⟩), Subtype.ext <| by
      change (b * V₁ * u₀.comp (Polynomial.X ^ 2)) %ₘ Q₂_mon + w₀ * Q₂_mon +
        polySqrt (Polynomial.derivative (b * h * (c₂⁻¹ •
          ((b * V₁ * u₀.comp (Polynomial.X ^ 2)) /ₘ Q₂_mon + w₀)))) = w_poly
      have hsqrt_split : polySqrt (Polynomial.derivative (b * d * h)) =
          polySqrt (Polynomial.derivative (b * h * (c₂⁻¹ • q₀))) +
          polySqrt (Polynomial.derivative (b * h * (c₂⁻¹ •
            ((b * V₁ * u₀.comp (Polynomial.X ^ 2)) /ₘ Q₂_mon + w₀)))) := by
        have hbdh : b * d * h = b * h * (c₂⁻¹ • q₀) +
            b * h * (c₂⁻¹ • ((b * V₁ * u₀.comp (Polynomial.X ^ 2)) /ₘ Q₂_mon + w₀)) := by
          rw [hd_eq, hqU_eq, add_assoc, smul_add]
          ring
        rw [hbdh, map_add, polySqrt_add]
      rw [hw₀_mul, hrU_eq, hsqrt_split]
      dsimp only [w_poly]
      have hcancel1 : (b * V₁ * u₀.comp (Polynomial.X ^ 2)) %ₘ Q₂_mon +
          (r₀ + (b * V₁ * u₀.comp (Polynomial.X ^ 2)) %ₘ Q₂_mon) = r₀ := by
        rw [add_comm r₀, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
      have hcancel2 : polySqrt (Polynomial.derivative (b * h * (c₂⁻¹ •
            ((b * V₁ * u₀.comp (Polynomial.X ^ 2)) /ₘ Q₂_mon + w₀)))) +
          polySqrt (Polynomial.derivative (b * h * (c₂⁻¹ •
            ((b * V₁ * u₀.comp (Polynomial.X ^ 2)) /ₘ Q₂_mon + w₀)))) = 0 :=
        CharTwo.add_self_eq_zero _
      calc (b * V₁ * u₀.comp (Polynomial.X ^ 2)) %ₘ Q₂_mon +
            (r₀ + (b * V₁ * u₀.comp (Polynomial.X ^ 2)) %ₘ Q₂_mon +
              (polySqrt (Polynomial.derivative (b * h * (c₂⁻¹ • q₀))) +
                polySqrt (Polynomial.derivative (b * h * (c₂⁻¹ •
                  ((b * V₁ * u₀.comp (Polynomial.X ^ 2)) /ₘ Q₂_mon + w₀)))))) +
            polySqrt (Polynomial.derivative (b * h * (c₂⁻¹ •
              ((b * V₁ * u₀.comp (Polynomial.X ^ 2)) /ₘ Q₂_mon + w₀))))
          = ((b * V₁ * u₀.comp (Polynomial.X ^ 2)) %ₘ Q₂_mon +
              (r₀ + (b * V₁ * u₀.comp (Polynomial.X ^ 2)) %ₘ Q₂_mon)) +
            polySqrt (Polynomial.derivative (b * h * (c₂⁻¹ • q₀))) +
            (polySqrt (Polynomial.derivative (b * h * (c₂⁻¹ •
                ((b * V₁ * u₀.comp (Polynomial.X ^ 2)) /ₘ Q₂_mon + w₀)))) +
              polySqrt (Polynomial.derivative (b * h * (c₂⁻¹ •
                ((b * V₁ * u₀.comp (Polynomial.X ^ 2)) /ₘ Q₂_mon + w₀))))) := by abel
        _ = r₀ + polySqrt (Polynomial.derivative (b * h * (c₂⁻¹ • q₀))) := by
            rw [hcancel1, hcancel2, add_zero]⟩
  have hemb_inj : Function.Injective emb := by
    rintro ⟨⟨P₁, d₁⟩, hP₁, hd₁, hcr₁⟩ ⟨⟨P₂, d₂⟩, hP₂, hd₂, hcr₂⟩ heq
    have hv : (emb ⟨(P₁, d₁), hP₁, hd₁, hcr₁⟩).1 = (emb ⟨(P₂, d₂), hP₂, hd₂, hcr₂⟩).1 :=
      congrArg Subtype.val heq
    have hu_eq : (P₁ - Polynomial.X ^ ℓ).map (frobeniusEquiv F 2).toRingHom =
        (P₂ - Polynomial.X ^ ℓ).map (frobeniusEquiv F 2).toRingHom :=
      congrArg (fun x : V ↦ (x.1 : F[X])) hv
    have hP_eq : P₁ = P₂ := sub_left_inj.mp
      (Polynomial.map_injective _ (frobeniusEquiv F 2).injective hu_eq)
    subst hP_eq
    have hw_eq : c₂ • d₁ - (b * V₁ * P₁ ^ 2) /ₘ Q₂_mon = c₂ • d₂ - (b * V₁ * P₁ ^ 2) /ₘ Q₂_mon :=
      congrArg (fun x : V ↦ (x.2 : F[X])) hv
    have hd_eq : d₁ = d₂ := smul_right_injective F[X] hc₂ (sub_left_inj.mp hw_eq)
    subst hd_eq
    rfl
  have hcard_le : Nat.card Sol ≤ Nat.card {v : V // S₁ v + S₂ v = w_const} :=
    Nat.card_le_card_of_injective emb hemb_inj
  have hker_bound := card_fiber_linear_add_frobInv_semilinear_le S₁ S₂ w_const
  rw [hfinrank_ker, hfinrank_range] at hker_bound
  rw [← Nat.card_coe_set_eq]
  exact hcard_le.trans hker_bound

/-- **Bound VI (`boundVI_count_le`):**
for `h ≠ 0`, `d_b ≤ d_d`, `d_b + d_d ≤ n`, `1 ≤ ℓ`, and letting `K₂ = (n - d_d + d_b) / 2`,
`sumN_P2_ne_zero h n d_b d_d ℓ ≤ (n : ℝ) * (d_b + 1) * q ^ h.natDegree * q ^ (n - K₂) + ((n : ℝ) + 1) ^ 4 * q * 2 ^ (h.natDegree / 2 + 2) * q ^ (n + max K₂ ℓ - 2 * ℓ) * 2 ^ (min ℓ K₂ + (d_d - n / 2))`.
(Handles arbitrary non-squarefree `b, d` and arbitrary degree deficits of `Q₂` unconditionally!) -/
theorem boundVI_count_le {h : F[X]} (hh : h ≠ 0) {n d_b d_d ℓ : ℕ}
    (hbd : d_b ≤ d_d) (hsum : d_b + d_d ≤ n) (hℓ : 1 ≤ ℓ) :
    sumN_P2_ne_zero (F := F) h n d_b d_d ℓ ≤
      (n : ℝ) * ((d_b : ℝ) + 1) * (Fintype.card F : ℝ) ^ h.natDegree *
        (Fintype.card F : ℝ) ^ (n - (n - d_d + d_b) / 2) +
      ((n : ℝ) + 1) ^ 4 * (Fintype.card F : ℝ) * (2 : ℝ) ^ (h.natDegree / 2 + 2) *
        (Fintype.card F : ℝ) ^ ((n : ℝ) + max (((n - d_d + d_b) / 2 : ℕ) : ℝ) (ℓ : ℝ) - 2 * (ℓ : ℝ)) *
        (2 : ℝ) ^ (min ℓ ((n - d_d + d_b) / 2) + (d_d - n / 2)) := by
  set K₁ : ℕ := (n - d_b + d_d) / 2
  set K₂ : ℕ := (n - d_d + d_b) / 2
  set m : ℕ := n - d_b - d_d
  set q : ℝ := (Fintype.card F : ℝ)
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hqpos : (0 : ℝ) < q := by
    have : (2 : ℝ) ≤ q := by simp only [q]; exact_mod_cast hq2
    linarith
  -- If `K₁ < 2 * ℓ`, then `sumN_P2_ne_zero = 0`.
  by_cases h2l_big : K₁ < 2 * ℓ
  · have hzero : ∀ P ∈ primesOfDegCoprime F h ℓ, N_P2_coprime_ne_zero (F := F) h n d_b d_d P = 0 := by
      intro P hP
      obtain ⟨_, hPdeg, _⟩ := mem_primesOfDegCoprime.mp hP
      have hempty : {x ∈ sum3Quads F h n d_b d_d |
          IsCoprime P (x.2.1 * x.2.2.2) ∧ wronskianSqrt x.2.2.2 x.1 ≠ 0 ∧
            P ^ 2 ∣ wronskianSqrt x.2.2.2 x.1} = ∅ := by
        ext ⟨a, b, c, d⟩
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hqm _ hQne hP2
        have hle_Q : (wronskianSqrt d a).natDegree ≤ K₁ := by
          rcases Nat.even_or_odd ((n - d_b) - d_d) with heven | hodd
          · have hlt := wronskianSqrt_degree_lt_of_even hqm.2.2.2.1 hqm.1 (by omega) heven
            rw [Polynomial.degree_eq_natDegree hQne, Nat.cast_lt] at hlt; omega
          · have hmon := wronskianSqrt_mem_monicOfDegree_of_odd hqm.2.2.2.1 hqm.1 (by omega) hodd
            rw [hmon.2]; omega
        have hle_P2 := Polynomial.natDegree_le_of_dvd hP2 hQne
        rw [Polynomial.natDegree_pow, hPdeg] at hle_P2; omega
      unfold N_P2_coprime_ne_zero; rw [hempty, Set.ncard_empty]
    unfold sumN_P2_ne_zero
    rw [Finset.sum_eq_zero fun P hP ↦ by simp [hzero P hP]]
    positivity
  · push Not at h2l_big
    -- Split each `N_P2_coprime_ne_zero P` into `Q₂ = 0` and `Q₂ ≠ 0`.
    let S0 (P : F[X]) := {x ∈ sum3Quads F h n d_b d_d |
      IsCoprime P (x.2.1 * x.2.2.2) ∧ wronskianSqrt x.2.2.2 x.1 ≠ 0 ∧
      P ^ 2 ∣ wronskianSqrt x.2.2.2 x.1 ∧ wronskianSqrt x.2.1 x.2.2.1 = 0}
    let S1 (P : F[X]) := {x ∈ sum3Quads F h n d_b d_d |
      IsCoprime P (x.2.1 * x.2.2.2) ∧ wronskianSqrt x.2.2.2 x.1 ≠ 0 ∧
      P ^ 2 ∣ wronskianSqrt x.2.2.2 x.1 ∧ wronskianSqrt x.2.1 x.2.2.1 ≠ 0}
    have hsplit_P : ∀ P ∈ primesOfDegCoprime F h ℓ,
        N_P2_coprime_ne_zero (F := F) h n d_b d_d P ≤ Set.ncard (S0 P) + Set.ncard (S1 P) := by
      intro P _
      have hsub : {x ∈ sum3Quads F h n d_b d_d |
          IsCoprime P (x.2.1 * x.2.2.2) ∧ wronskianSqrt x.2.2.2 x.1 ≠ 0 ∧
            P ^ 2 ∣ wronskianSqrt x.2.2.2 x.1} ⊆ S0 P ∪ S1 P := by
        intro x ⟨hx, h1, h2, h3⟩
        by_cases hQ₂ : wronskianSqrt x.2.1 x.2.2.1 = 0
        · exact Or.inl ⟨hx, h1, h2, h3, hQ₂⟩
        · exact Or.inr ⟨hx, h1, h2, h3, hQ₂⟩
      have hfin0 : (S0 P).Finite := (sum3Quads_finite h n d_b d_d).subset fun _ h ↦ h.1
      have hfin1 : (S1 P).Finite := (sum3Quads_finite h n d_b d_d).subset fun _ h ↦ h.1
      exact (Set.ncard_le_ncard hsub (hfin0.union hfin1)).trans (Set.ncard_union_le _ _)
    -- Part 1: Bound `∑ P, Set.ncard (S0 P)` via `boundVI_Q2_zero_le`.
    have hpart0 : ∑ P ∈ primesOfDegCoprime F h ℓ, Set.ncard (S0 P) ≤
        n * (d_b + 1) * Fintype.card F ^ h.natDegree * Fintype.card F ^ (n - K₂) := by
      let Q0set := {x ∈ sum3Quads F h n d_b d_d | wronskianSqrt x.2.1 x.2.2.1 = 0}
      have hQ0fin : Q0set.Finite := (sum3Quads_finite h n d_b d_d).subset fun _ h ↦ h.1
      let Q0 : Finset (F[X] × F[X] × F[X] × F[X]) := hQ0fin.toFinset
      have hswap0 : ∑ P ∈ primesOfDegCoprime F h ℓ, Set.ncard (S0 P) ≤
          ∑ x ∈ Q0, (primesOfDegCoprime F h ℓ |>.filter
            (fun P ↦ wronskianSqrt x.2.2.2 x.1 ≠ 0 ∧ P ^ 2 ∣ wronskianSqrt x.2.2.2 x.1)).card := by
        have h1 : ∀ P ∈ primesOfDegCoprime F h ℓ,
            Set.ncard (S0 P) ≤ ∑ x ∈ Q0, if wronskianSqrt x.2.2.2 x.1 ≠ 0 ∧
              P ^ 2 ∣ wronskianSqrt x.2.2.2 x.1 then 1 else 0 := by
          intro P _
          rw [← Finset.card_filter, ← Set.ncard_coe_finset]
          refine Set.ncard_le_ncard ?_ (Finset.finite_toSet _)
          intro x ⟨hx, _, hQne, hP2, hQ₂0⟩
          simp only [Finset.coe_filter, Set.mem_ofPred_eq, Q0,
            Set.Finite.mem_toFinset, Q0set]
          exact ⟨⟨hx, hQ₂0⟩, hQne, hP2⟩
        calc ∑ P ∈ primesOfDegCoprime F h ℓ, Set.ncard (S0 P)
            ≤ ∑ P ∈ primesOfDegCoprime F h ℓ, ∑ x ∈ Q0,
                if wronskianSqrt x.2.2.2 x.1 ≠ 0 ∧ P ^ 2 ∣ wronskianSqrt x.2.2.2 x.1 then 1 else 0 :=
              Finset.sum_le_sum h1
          _ = ∑ x ∈ Q0, ∑ P ∈ primesOfDegCoprime F h ℓ,
                if wronskianSqrt x.2.2.2 x.1 ≠ 0 ∧ P ^ 2 ∣ wronskianSqrt x.2.2.2 x.1 then 1 else 0 :=
              Finset.sum_comm
          _ = _ := by refine Finset.sum_congr rfl fun x _ ↦ by rw [← Finset.card_filter]
      have hperx : ∀ x ∈ Q0, (primesOfDegCoprime F h ℓ |>.filter
            (fun P ↦ wronskianSqrt x.2.2.2 x.1 ≠ 0 ∧ P ^ 2 ∣ wronskianSqrt x.2.2.2 x.1)).card ≤ n := by
        intro x hx
        by_cases hQne : wronskianSqrt x.2.2.2 x.1 = 0
        · simp [hQne]
        · have hsub : (primesOfDegCoprime F h ℓ |>.filter
              (fun P ↦ wronskianSqrt x.2.2.2 x.1 ≠ 0 ∧ P ^ 2 ∣ wronskianSqrt x.2.2.2 x.1)) ⊆
              (normalizedFactors (wronskianSqrt x.2.2.2 x.1)).toFinset := by
            intro P hP
            obtain ⟨hPm, _, hP2⟩ := Finset.mem_filter.mp hP
            have hPpr := (mem_primesOfDegCoprime.mp hPm).1
            exact Multiset.mem_toFinset.mpr
              ((dvd_iff_mem_nf_of_mem_primes hPpr hQne).mp
                ((dvd_pow_self P (by decide : 2 ≠ 0)).trans hP2))
          have hcard_nf : (normalizedFactors (wronskianSqrt x.2.2.2 x.1)).toFinset.card ≤
              (wronskianSqrt x.2.2.2 x.1).natDegree := by
            have h1 := Multiset.toFinset_card_le (normalizedFactors (wronskianSqrt x.2.2.2 x.1))
            have hdeg_ge : ∀ s : Multiset F[X], (∀ P ∈ s, P ∈ primes F) → s.card ≤ s.prod.natDegree := by
              intro s
              induction s using Multiset.induction_on with
              | empty => intro _; simp
              | cons P s ih =>
                intro hs
                have hP := hs P (Multiset.mem_cons_self P s)
                have hs' : ∀ Q ∈ s, Q ∈ primes F := fun Q hQ ↦ hs Q (Multiset.mem_cons_of_mem hQ)
                have hs_mon : s.prod.Monic := by
                  simpa using Polynomial.monic_multiset_prod_of_monic s id fun Q hQ ↦ (hs' Q hQ).1
                rw [Multiset.card_cons, Multiset.prod_cons,
                  Polynomial.natDegree_mul hP.1.ne_zero hs_mon.ne_zero]
                have := hP.2.natDegree_pos; have := ih hs'; omega
            have h2 := hdeg_ge (normalizedFactors (wronskianSqrt x.2.2.2 x.1))
              (fun P hP ↦ mem_primes_of_mem_nf hP)
            rw [prod_normalizedFactors_eq hQne] at h2
            have hassoc := normalize_associated (wronskianSqrt x.2.2.2 x.1)
            have h3 := Polynomial.natDegree_le_of_dvd hassoc.dvd hQne
            exact (h1.trans h2).trans h3
          have hQ_deg : (wronskianSqrt x.2.2.2 x.1).natDegree ≤ n := by
            have hxm := (hQ0fin.mem_toFinset.mp hx).1
            rcases Nat.even_or_odd ((n - d_b) - d_d) with heven | hodd
            · have hlt := wronskianSqrt_degree_lt_of_even hxm.2.2.2.1 hxm.1 (by omega) heven
              rw [Polynomial.degree_eq_natDegree hQne, Nat.cast_lt] at hlt; omega
            · have hmon := wronskianSqrt_mem_monicOfDegree_of_odd hxm.2.2.2.1 hxm.1 (by omega) hodd
              rw [hmon.2]; omega
          exact ((Finset.card_le_card hsub).trans hcard_nf).trans hQ_deg
      calc ∑ P ∈ primesOfDegCoprime F h ℓ, Set.ncard (S0 P)
          ≤ ∑ x ∈ Q0, (primesOfDegCoprime F h ℓ |>.filter _).card := hswap0
        _ ≤ ∑ _x ∈ Q0, n := Finset.sum_le_sum hperx
        _ = Q0.card * n := by simp
        _ = n * Set.ncard Q0set := by rw [mul_comm, ← Set.ncard_coe_finset, hQ0fin.coe_toFinset]
        _ ≤ n * ((d_b + 1) * Fintype.card F ^ h.natDegree * Fintype.card F ^ (n - K₂)) :=
            Nat.mul_le_mul_left n (boundVI_Q2_zero_le hh hbd hsum)
        _ = n * (d_b + 1) * Fintype.card F ^ h.natDegree * Fintype.card F ^ (n - K₂) := by ring
    -- Part 2: Bound `∑ P, Set.ncard (S1 P)` via `boundVI_kernel_le` and `boundVI_tradeoff_nat`!
    set D_rem : ℕ := (d_b + d_d + h.natDegree + 1) / 2
    -- Total set of pairs `(P, x)` with `P ∈ primesOfDegCoprime F h ℓ` and `x ∈ S1 P`.
    let PairSet : Set (F[X] × (F[X] × F[X] × F[X] × F[X])) :=
      {px | px.1 ∈ primesOfDegCoprime F h ℓ ∧ px.2 ∈ S1 px.1}
    have hPair_eq : ∑ P ∈ primesOfDegCoprime F h ℓ, Set.ncard (S1 P) = Set.ncard PairSet := by
      have hdisj : PairSet = ⋃ P ∈ (primesOfDegCoprime F h ℓ : Set F[X]),
          (fun x ↦ (P, x)) '' S1 P := by
        ext ⟨P, x⟩
        simp only [PairSet, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image, Finset.mem_coe]
        constructor
        · rintro ⟨hP, hx⟩; exact ⟨P, hP, x, hx, rfl⟩
        · rintro ⟨P', hP', x', hx', heq⟩
          cases heq; exact ⟨hP', hx'⟩
      rw [hdisj]
      clear hdisj
      induction (primesOfDegCoprime F h ℓ) using Finset.induction_on with
      | empty => simp
      | insert P s hPs ih =>
        have hdisj' : Disjoint ((fun x ↦ (P, x)) '' S1 P)
            (⋃ Q ∈ (s : Set F[X]), (fun x ↦ (Q, x)) '' S1 Q) := by
          rw [Set.disjoint_left]
          rintro ⟨P₁, x₁⟩ h1 h2
          rcases h1 with ⟨_, _, h1e⟩
          rcases Set.mem_iUnion₂.mp h2 with ⟨P₂, hP₂, _, _, h2e⟩
          have hP12 : P = P₂ := (Prod.mk.inj h1e).1.trans (Prod.mk.inj h2e).1.symm
          exact hPs (hP12 ▸ hP₂)
        have hfin1 : ((fun x ↦ (P, x)) '' S1 P).Finite :=
          ((sum3Quads_finite h n d_b d_d).subset fun _ h ↦ h.1).image _
        have hfin2 : (⋃ Q ∈ (s : Set F[X]), (fun x ↦ (Q, x)) '' S1 Q).Finite :=
          s.finite_toSet.biUnion fun Q _ ↦
            ((sum3Quads_finite h n d_b d_d).subset fun _ h ↦ h.1).image _
        rw [Finset.sum_insert hPs, Finset.coe_insert, Set.biUnion_insert,
          Set.ncard_union_eq hdisj' hfin1 hfin2,
          Set.ncard_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), ih]
    -- Stratify `PairSet` by `(t₁, t₂, a_M, s_M) ∈ (range (n + 1))^4`!
    -- For each `(P, (a, b, c, d)) ∈ PairSet`:
    --   `Q₁ = V₁ * P ^ 2`, `Q₂ = C c₂ * g₁ * g₂ * A_M ^ 2 * S_M` where `g₁ ∣ b`, `g₂ ∣ V₁`,
    --   `g₁.natDegree = t₁`, `g₂.natDegree = t₂`, `A_M.natDegree = a_M`, `S_M.natDegree = s_M`,
    --   `Q₂.natDegree = t₁ + t₂ + 2 * a_M + s_M ≤ K₂`.
    let Idx : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
      ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))) ×ˢ
      ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1)))
    have hIdx_card : Idx.card = (n + 1) ^ 4 := by
      simp only [Idx, Finset.card_product, Finset.card_range]; ring
    let Strat4 : (ℕ × ℕ) × (ℕ × ℕ) → Set (F[X] × (F[X] × F[X] × F[X] × F[X])) :=
      fun ⟨⟨t₁, t₂⟩, ⟨a_M, s_M⟩⟩ ↦
        {px ∈ PairSet |
          t₁ ≤ d_b ∧ t₂ ≤ K₁ - 2 * ℓ ∧ t₁ + t₂ + 2 * a_M + s_M ≤ K₂ ∧
          let Q₁ := wronskianSqrt px.2.2.2.2 px.2.1
          let Q₂ := wronskianSqrt px.2.2.1 px.2.2.2.1
          let V₁ := Q₁ / px.1 ^ 2
          let Q₂_mon := Polynomial.C Q₂.leadingCoeff⁻¹ * Q₂
          let g := normalize (EuclideanDomain.gcd (px.2.2.1 * V₁) Q₂_mon)
          ∃ g₁ g₂ A_M S_M : F[X],
            g₁ ∈ monicOfDegree F t₁ ∧ g₂ ∈ monicOfDegree F t₂ ∧
            A_M ∈ monicOfDegree F a_M ∧ S_M ∈ monicOfDegree F s_M ∧
            Squarefree S_M ∧ g = g₁ * g₂ ∧ g₁ ∣ px.2.2.1 ∧ g₂ ∣ V₁ ∧
            Q₂_mon / g = A_M ^ 2 * S_M}
    have hcov4 : PairSet ⊆ ⋃ idx ∈ (Idx : Set _), Strat4 idx := by
      rintro ⟨P, ⟨a, b, c, d⟩⟩ ⟨hP, hq, hcopP, hQ₁ne, hP2, hQ₂ne⟩
      obtain ⟨hPpr, hPdeg, _⟩ := mem_primesOfDegCoprime.mp hP
      set Q₁ := wronskianSqrt d a
      set Q₂ := wronskianSqrt b c
      set V₁ := Q₁ / P ^ 2
      have hQ₁_eq : Q₁ = P ^ 2 * V₁ :=
        (EuclideanDomain.mul_div_cancel' (hPpr.1.pow 2).ne_zero hP2).symm
      have hV₁_ne : V₁ ≠ 0 := fun h0 ↦ hQ₁ne (by rw [hQ₁_eq, h0, mul_zero])
      have hQ₁_deg : Q₁.natDegree ≤ K₁ := by
        rcases Nat.even_or_odd ((n - d_b) - d_d) with heven | hodd
        · have hlt := wronskianSqrt_degree_lt_of_even hq.2.2.2.1 hq.1 (by omega) heven
          rw [Polynomial.degree_eq_natDegree hQ₁ne, Nat.cast_lt] at hlt; omega
        · have hmon := wronskianSqrt_mem_monicOfDegree_of_odd hq.2.2.2.1 hq.1 (by omega) hodd
          rw [hmon.2]; omega
      have hV₁_deg : V₁.natDegree ≤ K₁ - 2 * ℓ := by
        have h1 := Polynomial.natDegree_mul (hPpr.1.pow 2).ne_zero hV₁_ne
        rw [← hQ₁_eq, Polynomial.natDegree_pow, hPdeg] at h1; omega
      have hQ₂_deg : Q₂.natDegree ≤ K₂ := by
        rcases Nat.even_or_odd ((n - d_d) - d_b) with heven | hodd
        · have hlt := wronskianSqrt_degree_lt_of_even hq.2.1 hq.2.2.1 (by omega) heven
          rw [Polynomial.degree_eq_natDegree hQ₂ne, Nat.cast_lt] at hlt; omega
        · have hmon := wronskianSqrt_mem_monicOfDegree_of_odd hq.2.1 hq.2.2.1 (by omega) hodd
          rw [hmon.2]; omega
      set Q₂_mon := Polynomial.C Q₂.leadingCoeff⁻¹ * Q₂
      have hQ₂_mon : Q₂_mon.Monic := by
        dsimp only [Q₂_mon]; rw [mul_comm]; exact Polynomial.monic_mul_leadingCoeff_inv hQ₂ne
      have hQ₂_mon_deg : Q₂_mon.natDegree = Q₂.natDegree :=
        Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hQ₂ne))
      set g := normalize (EuclideanDomain.gcd (b * V₁) Q₂_mon)
      have hg_ne : EuclideanDomain.gcd (b * V₁) Q₂_mon ≠ 0 :=
        fun h0 ↦ hQ₂_mon.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
      have hg_mon : g.Monic := Polynomial.monic_normalize hg_ne
      have hg_dvd_bV : g ∣ b * V₁ :=
        (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_left _ _)
      have hg_dvd_Q : g ∣ Q₂_mon :=
        (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_right _ _)
      obtain ⟨g₁, g₂, hg₁, hg₂, hg_eq, hg₁_dvd, hg₂_dvd⟩ :=
        exists_monic_mul_dvd_of_dvd_mul hg_mon hg_dvd_bV
      set M₂ := Q₂_mon / g
      have hQ₂_fac : Q₂_mon = g * M₂ := (EuclideanDomain.mul_div_cancel' hg_mon.ne_zero hg_dvd_Q).symm
      have hM₂_mon : M₂.Monic := by
        have hlc : g.leadingCoeff * M₂.leadingCoeff = Q₂_mon.leadingCoeff := by
          rw [← Polynomial.leadingCoeff_mul, ← hQ₂_fac]
        rw [hg_mon.leadingCoeff, one_mul, hQ₂_mon.leadingCoeff] at hlc; exact hlc
      obtain ⟨A_M, S_M, hAM, hSM, hSM_sqf, hM₂_eq, _, hdeg_M₂, _⟩ := exists_sq_mul_squarefree hM₂_mon
      have hdeg_tot : g₁.natDegree + g₂.natDegree + 2 * A_M.natDegree + S_M.natDegree = Q₂.natDegree := by
        have h1 := Polynomial.natDegree_mul hg_mon.ne_zero hM₂_mon.ne_zero
        have h2 := Polynomial.natDegree_mul hg₁.ne_zero hg₂.ne_zero
        rw [← hQ₂_fac, hQ₂_mon_deg] at h1
        rw [← hg_eq] at h2
        omega
      have ht₁_le : g₁.natDegree ≤ d_b := by
        rw [← hq.2.1.2]; exact Polynomial.natDegree_le_of_dvd hg₁_dvd hq.2.1.1.ne_zero
      have ht₂_le : g₂.natDegree ≤ K₁ - 2 * ℓ :=
        (Polynomial.natDegree_le_of_dvd hg₂_dvd hV₁_ne).trans hV₁_deg
      refine Set.mem_iUnion₂.mpr ⟨((g₁.natDegree, g₂.natDegree), (A_M.natDegree, S_M.natDegree)), ?_,
        ⟨hP, hq, hcopP, hQ₁ne, hP2, hQ₂ne⟩, ht₁_le, ht₂_le, by omega,
        g₁, g₂, A_M, S_M, ⟨hg₁, rfl⟩, ⟨hg₂, rfl⟩, ⟨hAM, rfl⟩, ⟨hSM, rfl⟩, hSM_sqf,
        hg_eq, hg₁_dvd, hg₂_dvd, hM₂_eq⟩
      simp only [Idx, Finset.mem_coe, Finset.mem_product, Finset.mem_range]
      refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    -- Bound each `Strat4 ((t₁, t₂), (a_M, s_M))`!
    have hstrat_le : ∀ idx ∈ Idx,
        Set.ncard (Strat4 idx) ≤
          Fintype.card F *
            Fintype.card F ^ (n + max K₂ ℓ - 2 * ℓ) *
            2 ^ (min ℓ K₂ + (D_rem - K₂)) := by
      rintro ⟨⟨t₁, t₂⟩, ⟨a_M, s_M⟩⟩ _
      by_cases hvalid : t₁ ≤ d_b ∧ t₂ ≤ K₁ - 2 * ℓ ∧ t₁ + t₂ + 2 * a_M + s_M ≤ K₂
      · obtain ⟨ht₁, ht₂, hk₂_le⟩ := hvalid
        set k₂ : ℕ := t₁ + t₂ + 2 * a_M + s_M
        set M : ℕ := a_M + s_M
        -- Parameter tuple: `(c₂ : Fˣ, g₁, g₂, A_M, S_M, b_quot, V₁_quot)` uniquely determines `(b, Q₂, V₁)`!
        -- Wait: `V₁` is either monic of degree `K₁ - 2*ℓ` (odd parity) or `degreeLT (K₁ - 2*ℓ)` (even parity)!
        -- In BOTH parities, `#{V₁ | V₁ ≠ 0 ∧ deg V₁ ≤ K₁ - 2*ℓ ∧ g₂ ∣ V₁}`:
        --   odd parity: `V₁ ∈ monicOfDegree (K₁ - 2*ℓ)` → `q ^ (K₁ - 2*ℓ - t₂)` choices;
        --   even parity: `V₁ ∈ degreeLT (K₁ - 2*ℓ)` → `q ^ (K₁ - 2*ℓ - t₂)` choices!
        let BqFin := (monicOfDegree_finite (F := F) (d_b - t₁)).toFinset
        let V1Set : F[X] → Set F[X] := fun g₂ ↦
          if Odd ((n - d_b) - d_d) then {V₁ ∈ monicOfDegree F (K₁ - 2 * ℓ) | g₂ ∣ V₁}
          else {V₁ : F[X] | V₁.degree < ((K₁ - 2 * ℓ : ℕ) : WithBot ℕ) ∧ g₂ ∣ V₁}
        have hV1fin : ∀ g₂, (V1Set g₂).Finite := fun g₂ ↦ by
          dsimp only [V1Set]
          split_ifs
          · exact (monicOfDegree_finite _).subset fun _ h ↦ h.1
          · exact (finite_degree_lt (F := F) _).subset fun _ h ↦ h.1
        have hV1card : ∀ g₂ ∈ monicOfDegree F t₂, Set.ncard (V1Set g₂) ≤
            Fintype.card F ^ (K₁ - 2 * ℓ - t₂) := by
          intro g₂ hg₂
          dsimp only [V1Set]
          split_ifs
          · have h1 := ncard_monic_dvd_le (F := F) (K := K₁ - 2 * ℓ) hg₂.1.ne_zero
            rwa [hg₂.2, Nat.card_eq_fintype_card] at h1
          · have h1 := ncard_degreeLT_dvd (F := F) (K := K₁ - 2 * ℓ) hg₂.1.ne_zero
            rw [hg₂.2, Nat.card_eq_fintype_card] at h1
            exact le_of_eq h1
        -- Build the finite index set of tuples `((c₂, g₁, g₂), (A_M, S_M), (b, V₁))`.
        let P1 := (Finset.univ : Finset Fˣ) ×ˢ
          ((monicOfDegree_finite (F := F) t₁).toFinset ×ˢ
           (monicOfDegree_finite (F := F) t₂).toFinset)
        let P2 := (monicOfDegree_finite (F := F) a_M).toFinset ×ˢ
          (monicOfDegree_finite (F := F) s_M).toFinset
        let Params : Finset (((Fˣ × (F[X] × F[X])) × (F[X] × F[X])) × (F[X] × F[X])) :=
          (P1 ×ˢ P2).biUnion fun p ↦
            let g₁ := p.1.2.1; let g₂ := p.1.2.2
            let Bset := ((monicOfDegree_finite (F := F) d_b).toFinset.filter (fun b ↦ g₁ ∣ b))
            let Vfin := (hV1fin g₂).toFinset
            (Bset ×ˢ Vfin).map ⟨fun bv ↦ (p, bv), fun _ _ h ↦ (Prod.mk.inj h).2⟩
        have hParams_card : Params.card ≤
            Fintype.card F * Fintype.card F ^ d_b * Fintype.card F ^ (K₁ - 2 * ℓ) *
              Fintype.card F ^ M := by
          calc Params.card
              ≤ ∑ p ∈ P1 ×ˢ P2,
                  (((monicOfDegree_finite (F := F) d_b).toFinset.filter (fun b ↦ p.1.2.1 ∣ b)) ×ˢ
                    (hV1fin p.1.2.2).toFinset).card := by
                refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun p _ ↦ ?_)
                rw [Finset.card_map]
            _ ≤ ∑ _p ∈ P1 ×ˢ P2, Fintype.card F ^ (d_b - t₁) * Fintype.card F ^ (K₁ - 2 * ℓ - t₂) := by
                refine Finset.sum_le_sum fun ⟨⟨c₂, g₁, g₂⟩, ⟨A_M, S_M⟩⟩ hp ↦ ?_
                have hg₁ : g₁ ∈ monicOfDegree F t₁ :=
                  (monicOfDegree_finite t₁).mem_toFinset.mp (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hp).1).2).1
                have hg₂ : g₂ ∈ monicOfDegree F t₂ :=
                  (monicOfDegree_finite t₂).mem_toFinset.mp (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hp).1).2).2
                rw [Finset.card_product]
                have hB_le : ((monicOfDegree_finite (F := F) d_b).toFinset.filter (fun b ↦ g₁ ∣ b)).card ≤
                    Fintype.card F ^ (d_b - t₁) := by
                  rw [← Set.ncard_coe_finset]
                  have hEq : ↑((monicOfDegree_finite (F := F) d_b).toFinset.filter (fun b ↦ g₁ ∣ b)) =
                      {b ∈ monicOfDegree F d_b | g₁ ∣ b} := by
                    ext b; simp
                  rw [hEq, ← Nat.card_eq_fintype_card, ← hg₁.2]
                  exact ncard_monic_dvd_le hg₁.1.ne_zero
                have hV_le : (hV1fin g₂).toFinset.card ≤ Fintype.card F ^ (K₁ - 2 * ℓ - t₂) := by
                  rw [← Set.ncard_coe_finset, (hV1fin g₂).coe_toFinset]
                  exact hV1card g₂ hg₂
                exact Nat.mul_le_mul hB_le hV_le
            _ = (P1 ×ˢ P2).card * (Fintype.card F ^ (d_b - t₁) * Fintype.card F ^ (K₁ - 2 * ℓ - t₂)) := by
                simp
            _ ≤ (Fintype.card F * (Fintype.card F ^ t₁ * Fintype.card F ^ t₂) *
                  (Fintype.card F ^ a_M * Fintype.card F ^ s_M)) *
                  (Fintype.card F ^ (d_b - t₁) * Fintype.card F ^ (K₁ - 2 * ℓ - t₂)) := by
                refine Nat.mul_le_mul_right _ ?_
                rw [Finset.card_product, Finset.card_product, Finset.card_product, Finset.card_product]
                have hcard_m : ∀ k, (monicOfDegree_finite (F := F) k).toFinset.card =
                    Fintype.card F ^ k := fun k ↦ by
                  rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_monicOfDegree,
                    Nat.card_eq_fintype_card]
                rw [hcard_m, hcard_m, hcard_m, hcard_m, Finset.card_univ]
                have hU_le : Fintype.card Fˣ ≤ Fintype.card F :=
                  Fintype.card_le_of_injective Units.val Units.val_injective
                exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hU_le)
            _ = Fintype.card F * Fintype.card F ^ d_b * Fintype.card F ^ (K₁ - 2 * ℓ) *
                  Fintype.card F ^ M := by
                have h1 : Fintype.card F ^ t₁ * Fintype.card F ^ (d_b - t₁) = Fintype.card F ^ d_b := by
                  rw [← pow_add, Nat.add_sub_cancel' ht₁]
                have h2 : Fintype.card F ^ t₂ * Fintype.card F ^ (K₁ - 2 * ℓ - t₂) =
                    Fintype.card F ^ (K₁ - 2 * ℓ) := by
                  rw [← pow_add, Nat.add_sub_cancel' ht₂]
                have h3 : Fintype.card F ^ a_M * Fintype.card F ^ s_M = Fintype.card F ^ M :=
                  (pow_add _ _ _).symm
                calc Fintype.card F * (Fintype.card F ^ t₁ * Fintype.card F ^ t₂) *
                      (Fintype.card F ^ a_M * Fintype.card F ^ s_M) *
                      (Fintype.card F ^ (d_b - t₁) * Fintype.card F ^ (K₁ - 2 * ℓ - t₂))
                    = Fintype.card F * (Fintype.card F ^ t₁ * Fintype.card F ^ (d_b - t₁)) *
                        (Fintype.card F ^ t₂ * Fintype.card F ^ (K₁ - 2 * ℓ - t₂)) *
                        (Fintype.card F ^ a_M * Fintype.card F ^ s_M) := by ring
                  _ = _ := by rw [h1, h2, h3]
        -- Fiber over each parameter tuple `param = (((c₂, g₁, g₂), (A_M, S_M)), (b, V₁))`.
        let fibP : (((Fˣ × (F[X] × F[X])) × (F[X] × F[X])) × (F[X] × F[X])) →
            Set (F[X] × (F[X] × F[X] × F[X] × F[X])) := fun param ↦
          let c₂ := param.1.1.1; let g₁ := param.1.1.2.1; let g₂ := param.1.1.2.2
          let A_M := param.1.2.1; let S_M := param.1.2.2
          let b := param.2.1; let V₁ := param.2.2
          let Q₂ := Polynomial.C (c₂ : F) * (g₁ * g₂ * (A_M ^ 2 * S_M))
          {px ∈ Strat4 ((t₁, t₂), (a_M, s_M)) |
            px.2.2.1 = b ∧ wronskianSqrt px.2.2.1 px.2.2.2.1 = Q₂ ∧
            wronskianSqrt px.2.2.2.2 px.2.1 = px.1 ^ 2 * V₁ ∧
            Squarefree S_M ∧
            (Polynomial.C Q₂.leadingCoeff⁻¹ * Q₂) /
              normalize (EuclideanDomain.gcd (b * V₁) (Polynomial.C Q₂.leadingCoeff⁻¹ * Q₂)) =
              A_M ^ 2 * S_M}
        have hcovP : Strat4 ((t₁, t₂), (a_M, s_M)) ⊆ ⋃ param ∈ (Params : Set _), fibP param := by
          rintro ⟨P, ⟨a, b, c, d⟩⟩ hpx
          have hpx_save := hpx
          obtain ⟨⟨hP, hq, hcopP, hQ₁ne, hP2, hQ₂ne⟩, _, _, _, g₁, g₂, A_M, S_M,
            hg₁, hg₂, hAM, hSM, hSM_sqf, hg_eq, hg₁_dvd, hg₂_dvd, hM₂_eq⟩ := hpx
          obtain ⟨hPpr, hPdeg, _⟩ := mem_primesOfDegCoprime.mp hP
          set Q₁ := wronskianSqrt d a
          set Q₂ := wronskianSqrt b c
          set V₁ := Q₁ / P ^ 2
          have hQ₁_eq : Q₁ = P ^ 2 * V₁ :=
            (EuclideanDomain.mul_div_cancel' (hPpr.1.pow 2).ne_zero hP2).symm
          have hV₁_mem : V₁ ∈ V1Set g₂ := by
            dsimp only [V1Set]
            split_ifs with hodd
            · have hQ₁_mon := wronskianSqrt_mem_monicOfDegree_of_odd hq.2.2.2.1 hq.1 (by omega) hodd
              have hK₁_eq : (n - d_b + d_d - 1) / 2 = K₁ := by obtain ⟨r, hr⟩ := hodd; omega
              rw [hK₁_eq] at hQ₁_mon
              have hV₁_ne : V₁ ≠ 0 := fun h0 ↦ hQ₁ne (by rw [hQ₁_eq, h0, mul_zero])
              have hV₁_mon : V₁.Monic := by
                have hlc : (P ^ 2).leadingCoeff * V₁.leadingCoeff = Q₁.leadingCoeff := by
                  rw [← Polynomial.leadingCoeff_mul, ← hQ₁_eq]
                rw [(hPpr.1.pow 2).leadingCoeff, one_mul, hQ₁_mon.1.leadingCoeff] at hlc; exact hlc
              have hV₁_deg : V₁.natDegree = K₁ - 2 * ℓ := by
                have h1 := Polynomial.natDegree_mul (hPpr.1.pow 2).ne_zero hV₁_ne
                rw [← hQ₁_eq, hQ₁_mon.2, Polynomial.natDegree_pow, hPdeg] at h1; omega
              exact ⟨⟨hV₁_mon, hV₁_deg⟩, hg₂_dvd⟩
            · have heven : Even ((n - d_b) - d_d) := Nat.not_odd_iff_even.mp hodd
              have hQ₁_lt := wronskianSqrt_degree_lt_of_even hq.2.2.2.1 hq.1 (by omega) heven
              have hV₁_ne : V₁ ≠ 0 := fun h0 ↦ hQ₁ne (by rw [hQ₁_eq, h0, mul_zero])
              rw [Polynomial.degree_eq_natDegree hQ₁ne, Nat.cast_lt] at hQ₁_lt
              have h1 := Polynomial.natDegree_mul (hPpr.1.pow 2).ne_zero hV₁_ne
              rw [← hQ₁_eq, Polynomial.natDegree_pow, hPdeg] at h1
              exact ⟨by rw [Polynomial.degree_eq_natDegree hV₁_ne, Nat.cast_lt]; omega, hg₂_dvd⟩
          set c₂ : Fˣ := Units.mk0 Q₂.leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr hQ₂ne)
          have hQ₂_eq : Q₂ = Polynomial.C (c₂ : F) * (g₁ * g₂ * (A_M ^ 2 * S_M)) := by
            set Q₂_mon := Polynomial.C Q₂.leadingCoeff⁻¹ * Q₂
            have hg_mon : normalize (EuclideanDomain.gcd (b * V₁) Q₂_mon) = g₁ * g₂ := hg_eq
            have hQ₂_mon_eq : Q₂_mon = g₁ * g₂ * (A_M ^ 2 * S_M) := by
              rw [← hM₂_eq, ← hg_mon]
              have hQ₂_m : Q₂_mon.Monic := by
                dsimp only [Q₂_mon]; rw [mul_comm]; exact Polynomial.monic_mul_leadingCoeff_inv hQ₂ne
              have hgc_ne : EuclideanDomain.gcd (b * V₁) Q₂_mon ≠ 0 :=
                fun h0 ↦ hQ₂_m.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
              exact (EuclideanDomain.mul_div_cancel' (Polynomial.monic_normalize hgc_ne).ne_zero
                ((normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_right _ _))).symm
            rw [← hQ₂_mon_eq]
            dsimp only [Q₂_mon, c₂]
            rw [← mul_assoc, ← map_mul, Units.val_mk0,
              mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hQ₂ne), map_one, one_mul]
          refine Set.mem_iUnion₂.mpr ⟨(((c₂, g₁, g₂), (A_M, S_M)), (b, V₁)), ?_, ?_⟩
          · refine Finset.mem_biUnion.mpr ⟨((c₂, g₁, g₂), (A_M, S_M)), ?_, ?_⟩
            · exact Finset.mem_product.mpr
                ⟨Finset.mem_product.mpr ⟨Finset.mem_univ c₂, Finset.mem_product.mpr
                  ⟨(monicOfDegree_finite _).mem_toFinset.mpr hg₁,
                   (monicOfDegree_finite _).mem_toFinset.mpr hg₂⟩⟩,
                 Finset.mem_product.mpr ⟨(monicOfDegree_finite _).mem_toFinset.mpr hAM,
                   (monicOfDegree_finite _).mem_toFinset.mpr hSM⟩⟩
            · refine Finset.mem_map.mpr ⟨(b, V₁), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩
              · exact Finset.mem_filter.mpr
                  ⟨(monicOfDegree_finite _).mem_toFinset.mpr hq.2.1, hg₁_dvd⟩
              · exact (hV1fin g₂).mem_toFinset.mpr hV₁_mem
          · refine ⟨hpx_save, rfl, hQ₂_eq, hQ₁_eq, hSM_sqf, ?_⟩
            rw [← hQ₂_eq]
            exact hM₂_eq
        -- Bound each fiber `fibP param` by `boundVI_kernel_le * boundVI_fixed_bdQ1_ac_le`.
        have hfibP_le : ∀ param ∈ Params,
            Set.ncard (fibP param) ≤
              Fintype.card F ^ (ℓ - M) * 2 ^ (min ℓ M + (D_rem - k₂)) *
                Fintype.card F ^ ((m + 1) / 2) := by
          rintro ⟨⟨⟨c₂, g₁, g₂⟩, ⟨A_M, S_M⟩⟩, ⟨b, V₁⟩⟩ hparam
          obtain ⟨p, hp, hmap_eq⟩ := Finset.mem_biUnion.mp hparam
          obtain ⟨bv, hbv, hpair_eq⟩ := Finset.mem_map.mp hmap_eq
          have hp_eq : p = ((c₂, g₁, g₂), (A_M, S_M)) := (Prod.mk.inj hpair_eq).1
          have hbv_eq : bv = (b, V₁) := (Prod.mk.inj hpair_eq).2
          subst hp_eq; subst hbv_eq
          have hg₁ : g₁ ∈ monicOfDegree F t₁ :=
            (monicOfDegree_finite _).mem_toFinset.mp (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hp).1).2).1
          have hg₂ : g₂ ∈ monicOfDegree F t₂ :=
            (monicOfDegree_finite _).mem_toFinset.mp (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hp).1).2).2
          have hAM : A_M ∈ monicOfDegree F a_M :=
            (monicOfDegree_finite _).mem_toFinset.mp (Finset.mem_product.mp (Finset.mem_product.mp hp).2).1
          have hSM : S_M ∈ monicOfDegree F s_M :=
            (monicOfDegree_finite _).mem_toFinset.mp (Finset.mem_product.mp (Finset.mem_product.mp hp).2).2
          have hb : b ∈ monicOfDegree F d_b :=
            (monicOfDegree_finite _).mem_toFinset.mp (Finset.mem_filter.mp (Finset.mem_product.mp hbv).1).1
          by_cases hne : (fibP (((c₂, g₁, g₂), (A_M, S_M)), (b, V₁))).Nonempty
          · obtain ⟨px₀, hpx₀, hb₀, hQ₂₀, hQ₁₀, hSM_sqf, hM₂_eq⟩ := hne
            have hV₁_ne : V₁ ≠ 0 := by
              intro h0; rw [h0, mul_zero] at hQ₁₀; exact hpx₀.1.2.2.2.1 hQ₁₀
            set Q₂ := Polynomial.C (c₂ : F) * (g₁ * g₂ * (A_M ^ 2 * S_M))
            have hQ₂_ne : Q₂ ≠ 0 := by rw [← hQ₂₀]; exact hpx₀.1.2.2.2.2.2
            have hQ₂_deg : Q₂.natDegree = k₂ := by
              dsimp only [Q₂]
              rw [Polynomial.natDegree_C_mul c₂.ne_zero,
                Polynomial.natDegree_mul (hg₁.1.mul hg₂.1).ne_zero ((hAM.1.pow 2).mul hSM.1).ne_zero,
                Polynomial.natDegree_mul hg₁.1.ne_zero hg₂.1.ne_zero,
                Polynomial.natDegree_mul (hAM.1.pow 2).ne_zero hSM.1.ne_zero,
                Polynomial.natDegree_pow, hg₁.2, hg₂.2, hAM.2, hSM.2]
              omega
            -- Split `fibP` over `(P, d) ∈ SolPD`.
            let SolPD : Set (F[X] × F[X]) :=
              {pd | pd.1 ∈ monicOfDegree F ℓ ∧ pd.2 ∈ monicOfDegree F d_d ∧
                b * V₁ * pd.1 ^ 2 + pd.2 * Q₂ = polySqrt (Polynomial.derivative (b * pd.2 * h))}
            have hSolPD_fin : SolPD.Finite :=
              ((monicOfDegree_finite ℓ).prod (monicOfDegree_finite d_d)).subset fun _ h ↦ ⟨h.1, h.2.1⟩
            let PDfin := hSolPD_fin.toFinset
            let fibPD : F[X] × F[X] → Set (F[X] × (F[X] × F[X] × F[X] × F[X])) := fun pd ↦
              {px ∈ fibP (((c₂, g₁, g₂), (A_M, S_M)), (b, V₁)) | px.1 = pd.1 ∧ px.2.2.2.2 = pd.2}
            have hcovPD : fibP (((c₂, g₁, g₂), (A_M, S_M)), (b, V₁)) ⊆
                ⋃ pd ∈ (PDfin : Set _), fibPD pd := by
              rintro ⟨P, ⟨a, b', c, d⟩⟩ hmem
              have hmem_save := hmem
              obtain ⟨⟨⟨hPm, hq, _, _, _, _⟩, _, _, _, _⟩, hb', hQ₂e, hQ₁e, _, _⟩ := hmem
              dsimp only at hb' hQ₂e hQ₁e
              subst hb'
              obtain ⟨hPpr, hPdeg, _⟩ := mem_primesOfDegCoprime.mp hPm
              have hcr := wronskianSqrt_cross_identity hq.2.2.2.2.1
              dsimp only at hcr
              have hcr' : b' * V₁ * P ^ 2 + d * Q₂ = polySqrt (Polynomial.derivative (b' * d * h)) := by
                rw [← hcr, hQ₁e, hQ₂e]; dsimp only [Q₂]; ring
              exact Set.mem_iUnion₂.mpr ⟨(P, d),
                hSolPD_fin.mem_toFinset.mpr ⟨⟨hPpr.1, hPdeg⟩, hq.2.2.2.1, hcr'⟩, hmem_save, rfl, rfl⟩
            have hffPD : ∀ pd ∈ PDfin, (fibPD pd).Finite := fun _ _ ↦
              ((primesOfDegCoprime F h ℓ).finite_toSet.prod (sum3Quads_finite h n d_b d_d)).subset
                fun _ hx ↦ ⟨hx.1.1.1.1, hx.1.1.1.2.1⟩
            have hUfinPD : (⋃ pd ∈ (PDfin : Set _), fibPD pd).Finite := PDfin.finite_toSet.biUnion hffPD
            have hPD_bound : PDfin.card ≤ Fintype.card F ^ (ℓ - M) * 2 ^ (min ℓ M + (D_rem - k₂)) := by
              rw [← Set.ncard_coe_finset, hSolPD_fin.coe_toFinset]
              have hk := boundVI_kernel_le (h := h) (d_d := d_d) (ℓ := ℓ) hb hQ₂_ne hV₁_ne hAM.1 hSM.1 hSM_sqf hM₂_eq
              rwa [hAM.2, hSM.2, hQ₂_deg] at hk
            calc Set.ncard (fibP (((c₂, g₁, g₂), (A_M, S_M)), (b, V₁)))
                ≤ Set.ncard (⋃ pd ∈ (PDfin : Set _), fibPD pd) := Set.ncard_le_ncard hcovPD hUfinPD
              _ ≤ ∑ pd ∈ PDfin, Set.ncard (fibPD pd) := ncard_biUnion_finset_le' PDfin fibPD hffPD
              _ ≤ ∑ _pd ∈ PDfin, Fintype.card F ^ ((m + 1) / 2) := by
                  refine Finset.sum_le_sum fun ⟨P, d⟩ hpd ↦ ?_
                  have hd : d ∈ monicOfDegree F d_d := (hSolPD_fin.mem_toFinset.mp hpd).2.1
                  by_cases hcop_bd : IsCoprime b d
                  · let Sac : Set (F[X] × F[X]) :=
                      {ac | (ac.1, b, ac.2, d) ∈ sum3Quads F h n d_b d_d ∧
                        wronskianSqrt d ac.1 = P ^ 2 * V₁}
                    have hSac_fin : Sac.Finite :=
                      ((monicOfDegree_finite _).prod (monicOfDegree_finite _)).subset
                        fun ac hac ↦ ⟨hac.1.1, hac.1.2.2.1⟩
                    have hmaps : Set.MapsTo (fun px : F[X] × (F[X] × F[X] × F[X] × F[X]) ↦
                        (px.2.1, px.2.2.2.1)) (fibPD (P, d)) Sac := by
                      rintro ⟨P', ⟨a, b', c, d'⟩⟩ ⟨⟨⟨⟨_, hq, _, _, _, _⟩, _⟩, hb', _, hQ₁', _, _⟩, hP', hd'⟩
                      dsimp only at hb' hQ₁' hP' hd'
                      subst hb'; subst hP'; subst hd'
                      exact ⟨hq, hQ₁'⟩
                    have hinj : Set.InjOn (fun px : F[X] × (F[X] × F[X] × F[X] × F[X]) ↦
                        (px.2.1, px.2.2.2.1)) (fibPD (P, d)) := by
                      rintro ⟨P₁, ⟨a₁, b₁, c₁, d₁⟩⟩ ⟨⟨_, hb₁, _, _, _, _⟩, hP₁, hd₁⟩
                             ⟨P₂, ⟨a₂, b₂, c₂, d₂⟩⟩ ⟨⟨_, hb₂, _, _, _, _⟩, hP₂, hd₂⟩ he
                      have hae : a₁ = a₂ := congrArg Prod.fst he
                      have hce : c₁ = c₂ := congrArg Prod.snd he
                      have hPe : P₁ = P₂ := hP₁.trans hP₂.symm
                      have hbe : b₁ = b₂ := hb₁.trans hb₂.symm
                      have hde : d₁ = d₂ := hd₁.trans hd₂.symm
                      subst hPe; subst hae; subst hbe; subst hce; subst hde; rfl
                    exact (Set.ncard_le_ncard_of_injOn _ hmaps hinj hSac_fin).trans
                      (boundVI_fixed_bdQ1_ac_le hd hcop_bd)
                  · have hempty : fibPD (P, d) = ∅ := by
                      ext ⟨P', ⟨a, b', c, d'⟩⟩
                      simp only [fibPD, fibP, Strat4, PairSet, S1, Set.mem_ofPred_eq,
                        Set.mem_empty_iff_false, iff_false, not_and]
                      rintro ⟨⟨⟨_, hq, _, _, _, _⟩, _⟩, hb', _, _, _, _⟩ _ hd'
                      subst hb'; subst hd'
                      exact hcop_bd hq.2.2.2.2.2
                    rw [hempty, Set.ncard_empty]; exact Nat.zero_le _
              _ = PDfin.card * Fintype.card F ^ ((m + 1) / 2) := by simp
              _ ≤ Fintype.card F ^ (ℓ - M) * 2 ^ (min ℓ M + (D_rem - k₂)) *
                    Fintype.card F ^ ((m + 1) / 2) := Nat.mul_le_mul_right _ hPD_bound
          · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]; exact Nat.zero_le _
        have hffP : ∀ param ∈ Params, (fibP param).Finite := fun _ _ ↦
          ((primesOfDegCoprime F h ℓ).finite_toSet.prod (sum3Quads_finite h n d_b d_d)).subset
            fun _ hx ↦ ⟨hx.1.1.1, hx.1.1.2.1⟩
        have hUfinP : (⋃ param ∈ (Params : Set _), fibP param).Finite := Params.finite_toSet.biUnion hffP
        -- Exact exponent identity: `d_b + K₁ + (m + 1) / 2 = n`!
        have hexp_n : d_b + K₁ + (m + 1) / 2 = n := by omega
        -- Combine with `boundVI_tradeoff_nat`!
        have htrade := boundVI_tradeoff_nat (D_rem := D_rem) (ℓ := ℓ) hq2 (show M ≤ k₂ by omega) hk₂_le
        calc Set.ncard (Strat4 ((t₁, t₂), (a_M, s_M)))
            ≤ Set.ncard (⋃ param ∈ (Params : Set _), fibP param) := Set.ncard_le_ncard hcovP hUfinP
          _ ≤ ∑ param ∈ Params, Set.ncard (fibP param) := ncard_biUnion_finset_le' Params fibP hffP
          _ ≤ ∑ _param ∈ Params,
                Fintype.card F ^ (ℓ - M) * 2 ^ (min ℓ M + (D_rem - k₂)) *
                  Fintype.card F ^ ((m + 1) / 2) := Finset.sum_le_sum hfibP_le
          _ = Params.card * (Fintype.card F ^ (ℓ - M) * 2 ^ (min ℓ M + (D_rem - k₂)) *
                Fintype.card F ^ ((m + 1) / 2)) := by simp
          _ ≤ (Fintype.card F * Fintype.card F ^ d_b * Fintype.card F ^ (K₁ - 2 * ℓ) *
                Fintype.card F ^ M) *
                (Fintype.card F ^ (ℓ - M) * 2 ^ (min ℓ M + (D_rem - k₂)) *
                  Fintype.card F ^ ((m + 1) / 2)) := Nat.mul_le_mul_right _ hParams_card
          _ = Fintype.card F * Fintype.card F ^ (d_b + (K₁ - 2 * ℓ) + (m + 1) / 2) *
                (Fintype.card F ^ max M ℓ * 2 ^ (min ℓ M + (D_rem - k₂))) := by
              have hM_max : Fintype.card F ^ M * Fintype.card F ^ (ℓ - M) =
                  Fintype.card F ^ max M ℓ := by
                rw [← pow_add]; congr 1; omega
              have h1 : Fintype.card F ^ d_b * Fintype.card F ^ (K₁ - 2 * ℓ) *
                  Fintype.card F ^ ((m + 1) / 2) =
                  Fintype.card F ^ (d_b + (K₁ - 2 * ℓ) + (m + 1) / 2) := by
                rw [← pow_add, ← pow_add]
              calc Fintype.card F * Fintype.card F ^ d_b * Fintype.card F ^ (K₁ - 2 * ℓ) *
                    Fintype.card F ^ M *
                    (Fintype.card F ^ (ℓ - M) * 2 ^ (min ℓ M + (D_rem - k₂)) *
                      Fintype.card F ^ ((m + 1) / 2))
                  = Fintype.card F * (Fintype.card F ^ d_b * Fintype.card F ^ (K₁ - 2 * ℓ) *
                      Fintype.card F ^ ((m + 1) / 2)) *
                      (Fintype.card F ^ M * Fintype.card F ^ (ℓ - M) *
                        2 ^ (min ℓ M + (D_rem - k₂))) := by ring
                _ = _ := by rw [h1, hM_max]
          _ ≤ Fintype.card F * Fintype.card F ^ (d_b + (K₁ - 2 * ℓ) + (m + 1) / 2) *
                (Fintype.card F ^ max K₂ ℓ * 2 ^ (min ℓ K₂ + (D_rem - K₂))) :=
              Nat.mul_le_mul_left _ htrade
          _ = Fintype.card F * Fintype.card F ^ (n + max K₂ ℓ - 2 * ℓ) *
                2 ^ (min ℓ K₂ + (D_rem - K₂)) := by
              rw [← mul_assoc, mul_assoc (Fintype.card F), ← pow_add,
                show d_b + (K₁ - 2 * ℓ) + (m + 1) / 2 + max K₂ ℓ = n + max K₂ ℓ - 2 * ℓ by omega]
      · have hempty : Strat4 ((t₁, t₂), (a_M, s_M)) = ∅ := by
          ext px
          simp only [Strat4, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
          intro _ h1 h2 h3 _; exact hvalid ⟨h1, h2, h3⟩
        rw [hempty, Set.ncard_empty]; exact Nat.zero_le _
    have hS4fin : ∀ idx ∈ Idx, (Strat4 idx).Finite := fun _ _ ↦
      ((primesOfDegCoprime F h ℓ).finite_toSet.prod (sum3Quads_finite h n d_b d_d)).subset
        fun _ hx ↦ ⟨hx.1.1, hx.1.2.1⟩
    have hUfin4 : (⋃ idx ∈ (Idx : Set _), Strat4 idx).Finite := Idx.finite_toSet.biUnion hS4fin
    have hpart1 : ∑ P ∈ primesOfDegCoprime F h ℓ, Set.ncard (S1 P) ≤
        (n + 1) ^ 4 * Fintype.card F * 2 ^ (h.natDegree / 2 + 2) *
          Fintype.card F ^ (n + max K₂ ℓ - 2 * ℓ) *
          2 ^ (min ℓ K₂ + (d_d - n / 2)) := by
      have hDrem_le : D_rem - K₂ ≤ (d_d - n / 2) + (h.natDegree / 2 + 2) := by omega
      calc ∑ P ∈ primesOfDegCoprime F h ℓ, Set.ncard (S1 P)
          = Set.ncard PairSet := hPair_eq
        _ ≤ Set.ncard (⋃ idx ∈ (Idx : Set _), Strat4 idx) := Set.ncard_le_ncard hcov4 hUfin4
        _ ≤ ∑ idx ∈ Idx, Set.ncard (Strat4 idx) := ncard_biUnion_finset_le' Idx Strat4 hS4fin
        _ ≤ ∑ _idx ∈ Idx, Fintype.card F * Fintype.card F ^ (n + max K₂ ℓ - 2 * ℓ) *
              2 ^ (min ℓ K₂ + (D_rem - K₂)) := Finset.sum_le_sum hstrat_le
        _ = (n + 1) ^ 4 * (Fintype.card F * Fintype.card F ^ (n + max K₂ ℓ - 2 * ℓ) *
              2 ^ (min ℓ K₂ + (D_rem - K₂))) := by rw [Finset.sum_const, smul_eq_mul, hIdx_card]
        _ ≤ (n + 1) ^ 4 * (Fintype.card F * Fintype.card F ^ (n + max K₂ ℓ - 2 * ℓ) *
              2 ^ (min ℓ K₂ + ((d_d - n / 2) + (h.natDegree / 2 + 2)))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
              (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)))
        _ = (n + 1) ^ 4 * Fintype.card F * 2 ^ (h.natDegree / 2 + 2) *
              Fintype.card F ^ (n + max K₂ ℓ - 2 * ℓ) *
              2 ^ (min ℓ K₂ + (d_d - n / 2)) := by
            rw [show min ℓ K₂ + ((d_d - n / 2) + (h.natDegree / 2 + 2)) =
              (min ℓ K₂ + (d_d - n / 2)) + (h.natDegree / 2 + 2) by omega, pow_add]
            ring
    have hnat_tot : ∑ P ∈ primesOfDegCoprime F h ℓ, N_P2_coprime_ne_zero (F := F) h n d_b d_d P ≤
        n * (d_b + 1) * Fintype.card F ^ h.natDegree * Fintype.card F ^ (n - K₂) +
        (n + 1) ^ 4 * Fintype.card F * 2 ^ (h.natDegree / 2 + 2) *
          Fintype.card F ^ (n + max K₂ ℓ - 2 * ℓ) *
          2 ^ (min ℓ K₂ + (d_d - n / 2)) := by
      calc ∑ P ∈ primesOfDegCoprime F h ℓ, N_P2_coprime_ne_zero (F := F) h n d_b d_d P
          ≤ ∑ P ∈ primesOfDegCoprime F h ℓ, (Set.ncard (S0 P) + Set.ncard (S1 P)) :=
            Finset.sum_le_sum hsplit_P
        _ = (∑ P ∈ primesOfDegCoprime F h ℓ, Set.ncard (S0 P)) +
            (∑ P ∈ primesOfDegCoprime F h ℓ, Set.ncard (S1 P)) := Finset.sum_add_distrib
        _ ≤ _ := Nat.add_le_add hpart0 hpart1
    have hreal_tot : sumN_P2_ne_zero (F := F) h n d_b d_d ℓ ≤
        (n : ℝ) * ((d_b : ℝ) + 1) * q ^ h.natDegree * q ^ (n - K₂) +
        ((n : ℝ) + 1) ^ 4 * q * (2 : ℝ) ^ (h.natDegree / 2 + 2) *
          q ^ (n + max K₂ ℓ - 2 * ℓ) * (2 : ℝ) ^ (min ℓ K₂ + (d_d - n / 2)) := by
      unfold sumN_P2_ne_zero
      simp only [q]
      exact_mod_cast hnat_tot
    have hpow_eq : q ^ (n + max K₂ ℓ - 2 * ℓ) =
        q ^ ((n : ℝ) + max (K₂ : ℝ) (ℓ : ℝ) - 2 * (ℓ : ℝ)) := by
      rw [← Real.rpow_natCast]
      congr 1
      have h2l_le : 2 * ℓ ≤ n + max K₂ ℓ := by omega
      rw [Nat.cast_sub h2l_le, Nat.cast_add, Nat.cast_max, Nat.cast_mul, Nat.cast_ofNat]
    simpa only [q, hpow_eq] using hreal_tot

end BoundVI

/-! ### Bound VII (`boundVII_count_le_of_as_bound` and Artin–Schreier simple-pole bridge) -/

section BoundVII

variable {F : Type*} [Field F]

/-- Algebraic residue at infinity modulo a monic polynomial `d₀`: the `(deg d₀ - 1)`-th
coefficient of `A %ₘ d₀`. -/
noncomputable def resMod (d₀ A : F[X]) : F :=
  (A %ₘ d₀).coeff (d₀.natDegree - 1)

/-- Modular inverse of `u` modulo `d₀` (returns `0` if not coprime). -/
noncomputable def polyInvMod (d₀ u : F[X]) : F[X] :=
  if h : IsCoprime d₀ u then h.choose_spec.choose else 0

lemma polyInvMod_spec {d₀ u : F[X]} (h : IsCoprime d₀ u) :
    d₀ ∣ u * polyInvMod d₀ u - 1 := by
  simp only [polyInvMod, h, ↓reduceDIte]
  have hxy : h.choose * d₀ + h.choose_spec.choose * u = 1 := h.choose_spec.choose_spec
  refine ⟨-h.choose, ?_⟩
  linear_combination hxy

lemma resMod_zero (d₀ : F[X]) : resMod d₀ 0 = 0 := by
  simp [resMod]

lemma resMod_add (d₀ A B : F[X]) : resMod d₀ (A + B) = resMod d₀ A + resMod d₀ B := by
  simp [resMod, Polynomial.add_modByMonic]

lemma modByMonic_smul {d₀ : F[X]} (hd₀ : d₀.Monic) (c : F) (A : F[X]) :
    (c • A) %ₘ d₀ = c • (A %ₘ d₀) := by
  have h1 : c • (A %ₘ d₀) + d₀ * (c • (A /ₘ d₀)) = c • A := by
    rw [mul_smul_comm, ← smul_add, Polynomial.modByMonic_add_div A d₀]
  have h2 : (c • (A %ₘ d₀)).degree < d₀.degree :=
    lt_of_le_of_lt (Polynomial.degree_smul_le c _) (Polynomial.degree_modByMonic_lt A hd₀)
  have hq : (c • A) /ₘ d₀ = c • (A /ₘ d₀) := by
    by_contra hne
    have hsub : (c • A) /ₘ d₀ - c • (A /ₘ d₀) ≠ 0 := sub_ne_zero.mpr hne
    have hdiv := Polynomial.modByMonic_add_div (c • A) d₀
    have heq : d₀ * ((c • A) /ₘ d₀ - c • (A /ₘ d₀)) = c • (A %ₘ d₀) - (c • A) %ₘ d₀ := by
      linear_combination hdiv - h1
    have hlt : (d₀ * ((c • A) /ₘ d₀ - c • (A /ₘ d₀))).degree < d₀.degree := by
      rw [heq]
      exact lt_of_le_of_lt (Polynomial.degree_sub_le _ _)
        (max_lt h2 (Polynomial.degree_modByMonic_lt (c • A) hd₀))
    have hge : d₀.degree ≤ (d₀ * ((c • A) /ₘ d₀ - c • (A /ₘ d₀))).degree := by
      rw [Polynomial.degree_eq_natDegree hd₀.ne_zero,
        Polynomial.degree_eq_natDegree (mul_ne_zero hd₀.ne_zero hsub),
        Polynomial.natDegree_mul hd₀.ne_zero hsub, Nat.cast_le]
      omega
    exact not_lt_of_ge hge hlt
  have hdiv := Polynomial.modByMonic_add_div (c • A) d₀
  rw [hq] at hdiv
  linear_combination hdiv - h1

lemma resMod_smul {d₀ : F[X]} (hd₀ : d₀.Monic) (c : F) (A : F[X]) :
    resMod d₀ (c • A) = c * resMod d₀ A := by
  simp [resMod, modByMonic_smul hd₀]

lemma resMod_congr {d₀ A B : F[X]} (hd₀ : d₀.Monic) (hdvd : d₀ ∣ A - B) :
    resMod d₀ A = resMod d₀ B := by
  unfold resMod
  have hsub : (A - B) %ₘ d₀ = 0 := (Polynomial.modByMonic_eq_zero_iff_dvd hd₀).mpr hdvd
  have h1 : A %ₘ d₀ - B %ₘ d₀ = 0 := by rwa [Polynomial.sub_modByMonic] at hsub
  rw [sub_eq_zero.mp h1]

section TraceOrthogonality

variable [Fintype F] [CharP F 2]

omit [CharP F 2] in
/-- On a finite field `F` of cardinality `2 ^ a` (`1 ≤ a`), `trace2 a` is not identically zero. -/
private lemma exists_trace2_ne_zero {a : ℕ} (hcard : Fintype.card F = 2 ^ a) :
    ∃ x₀ : F, trace2 a x₀ ≠ 0 := by
  have h1lt : 1 < 2 ^ a := by rw [← hcard]; exact Fintype.one_lt_card
  have ha1 : 1 ≤ a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    subst ha0; simp at h1lt
  let p : F[X] := ∑ r ∈ Finset.range a, Polynomial.X ^ (2 ^ r)
  have hp_eval : ∀ x : F, p.eval x = trace2 a x := fun x ↦ by
    simp [p, trace2, Polynomial.eval_finsetSum]
  have hp_deg : p.natDegree = 2 ^ (a - 1) := by
    have hsplit : Finset.range a = insert (a - 1) (Finset.range (a - 1)) := by
      ext r; simp only [Finset.mem_range, Finset.mem_insert]; omega
    have hnot : a - 1 ∉ Finset.range (a - 1) := by simp
    have hlt_rest : (∑ r ∈ Finset.range (a - 1), (Polynomial.X : F[X]) ^ (2 ^ r)).degree <
        ((Polynomial.X : F[X]) ^ (2 ^ (a - 1))).degree := by
      rw [Polynomial.degree_X_pow]
      refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
      rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
      intro r hr
      rw [Finset.mem_range] at hr
      rw [Polynomial.degree_X_pow, Nat.cast_lt]
      exact Nat.pow_lt_pow_right (by decide : 1 < 2) hr
    have hpeq : p = Polynomial.X ^ (2 ^ (a - 1)) +
        ∑ r ∈ Finset.range (a - 1), Polynomial.X ^ (2 ^ r) := by
      dsimp only [p]; rw [hsplit, Finset.sum_insert hnot]
    have hdeg_p : p.degree = ((2 ^ (a - 1) : ℕ) : WithBot ℕ) := by
      rw [hpeq, Polynomial.degree_add_eq_left_of_degree_lt hlt_rest, Polynomial.degree_X_pow]
    have hp_ne : p ≠ 0 := by
      intro h0; rw [h0, Polynomial.degree_zero] at hdeg_p; exact WithBot.bot_ne_coe hdeg_p
    rw [Polynomial.degree_eq_natDegree hp_ne] at hdeg_p
    exact WithBot.coe_injective hdeg_p
  have hp_ne : p ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hp_deg
    exact (Nat.pos_of_ne_zero (pow_ne_zero (a - 1) (by decide : 2 ≠ 0))).ne hp_deg
  by_contra hall
  push Not at hall
  have hsub : (Finset.univ : Finset F) ⊆ p.roots.toFinset := by
    intro x _
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne, Polynomial.IsRoot.def, hp_eval]
    exact hall x
  have h1 : Fintype.card F ≤ p.roots.toFinset.card := Finset.card_le_card hsub
  have h2 : p.roots.toFinset.card ≤ p.roots.card := Multiset.toFinset_card_le p.roots
  have h3 : p.roots.card ≤ p.natDegree := Polynomial.card_roots' p
  have h4 : 2 ^ (a - 1) < 2 ^ a := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
  omega

/-- Additive character orthogonality for any `F`-linear functional `L : V →ₗ[F] F`. -/
lemma sum_psi2_linear_eq {a : ℕ} (hcard : Fintype.card F = 2 ^ a)
    {V : Type*} [AddCommGroup V] [Module F V] [Fintype V] (L : V →ₗ[F] F) :
    ∑ v : V, psi2 a (L v) = if L = 0 then (Fintype.card V : ℤ) else 0 := by
  have hcard_nat : Nat.card F = 2 ^ a := by rwa [Nat.card_eq_fintype_card]
  split_ifs with hL0
  · subst hL0
    simp
  · have hex_v : ∃ v₀ : V, L v₀ ≠ 0 := by
      by_contra hall; push Not at hall
      exact hL0 (LinearMap.ext hall)
    obtain ⟨v₀, hv₀⟩ := hex_v
    obtain ⟨x₀, hx₀⟩ := exists_trace2_ne_zero (F := F) hcard
    set w : V := (x₀ * (L v₀)⁻¹) • v₀
    have hLw : L w = x₀ := by
      dsimp only [w]
      rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hv₀, mul_one]
    have hpsi_w : psi2 a (L w) = -1 := by
      rw [hLw]; unfold psi2; simp [hx₀]
    set S : ℤ := ∑ v : V, psi2 a (L v)
    have hshift : S = -S := by
      calc S = ∑ v : V, psi2 a (L (v + w)) := by
            symm
            exact Fintype.sum_equiv (Equiv.addRight w) _ _ fun _ ↦ rfl
        _ = ∑ v : V, psi2 a (L v) * psi2 a (L w) := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [map_add, psi2_add a (L v) (L w)
              (pow_two_pow_eq_self_of_card hcard_nat _)
              (pow_two_pow_eq_self_of_card hcard_nat _)]
        _ = ∑ v : V, -(psi2 a (L v)) := by
            refine Finset.sum_congr rfl fun v _ ↦ by rw [hpsi_w]; ring
        _ = -S := by rw [Finset.sum_neg_distrib]
    omega

/-- **Exact additive character indicator of `R.degree < d_b`** on `R` of degree `< d'` (`d_b < d'`):
`∑ r ∈ degreeLT F (d' - d_b), psi2 a (resMod d₀ (r * R))` equals `|F| ^ (d' - d_b)` if
`R.degree < d_b` and `0` otherwise. -/
theorem sum_psi2_resMod_degreeLT {a d' d_b : ℕ} (hcard : Fintype.card F = 2 ^ a)
    {d₀ R : F[X]} (hd₀ : d₀ ∈ monicOfDegree F d') (hdb : d_b < d')
    (hR : R.degree < (d' : WithBot ℕ)) :
    ∑ r ∈ (finite_degree_lt (F := F) (d' - d_b)).toFinset, psi2 a (resMod d₀ (r * R)) =
      if R.degree < (d_b : WithBot ℕ) then ((Fintype.card F ^ (d' - d_b) : ℕ) : ℤ) else 0 := by
  let V := Polynomial.degreeLT F (d' - d_b)
  have : Fintype V := Fintype.ofEquiv _ (Polynomial.degreeLTEquiv F (d' - d_b)).symm.toEquiv
  let L : V →ₗ[F] F :=
    { toFun := fun r ↦ resMod d₀ ((r : F[X]) * R)
      map_add' := fun r₁ r₂ ↦ by
        change resMod d₀ (((r₁ : F[X]) + (r₂ : F[X])) * R) = _
        rw [add_mul, resMod_add]
      map_smul' := fun c r ↦ by
        change resMod d₀ ((c • (r : F[X])) * R) = c * _
        rw [smul_mul_assoc, resMod_smul hd₀.1] }
  have hsum_eq : ∑ r ∈ (finite_degree_lt (F := F) (d' - d_b)).toFinset,
      psi2 a (resMod d₀ (r * R)) = ∑ r : V, psi2 a (L r) := by
    symm
    refine Finset.sum_bij (fun r _ ↦ (r : F[X])) ?_ ?_ ?_ ?_
    · intro r _
      exact (finite_degree_lt (F := F) (d' - d_b)).mem_toFinset.mpr (Polynomial.mem_degreeLT.mp r.2)
    · intro r₁ _ r₂ _ h; exact Subtype.ext h
    · intro r hr
      exact ⟨⟨r, Polynomial.mem_degreeLT.mpr ((finite_degree_lt (F := F) _).mem_toFinset.mp hr)⟩,
        Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  have hcardV : Fintype.card V = Fintype.card F ^ (d' - d_b) := by
    rw [Fintype.card_congr (Polynomial.degreeLTEquiv F (d' - d_b)).toEquiv,
      Fintype.card_fun, Fintype.card_fin]
  have hL_iff : L = 0 ↔ R.degree < (d_b : WithBot ℕ) := by
    constructor
    · intro hL0
      by_contra hnot
      have hR_ne : R ≠ 0 := by intro h0; apply hnot; rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
      have hR_lt : R.natDegree < d' := by
        rwa [Polynomial.degree_eq_natDegree hR_ne, Nat.cast_lt] at hR
      have hR_ge : d_b ≤ R.natDegree := by
        rw [Polynomial.degree_eq_natDegree hR_ne, Nat.cast_lt] at hnot
        omega
      let k : ℕ := d' - 1 - R.natDegree
      have hr_mem : (Polynomial.X : F[X]) ^ k ∈ V := by
        rw [Polynomial.mem_degreeLT, Polynomial.degree_X_pow, Nat.cast_lt]
        omega
      have h0 : resMod d₀ ((Polynomial.X : F[X]) ^ k * R) = 0 := by
        have := congrArg (fun f : V →ₗ[F] F ↦ f ⟨Polynomial.X ^ k, hr_mem⟩) hL0
        simpa [L] using this
      have hdeg_mul : ((Polynomial.X : F[X]) ^ k * R).degree < d₀.degree := by
        rw [Polynomial.degree_eq_natDegree hd₀.1.ne_zero, hd₀.2,
          Polynomial.degree_eq_natDegree (mul_ne_zero (pow_ne_zero k Polynomial.X_ne_zero) hR_ne),
          Polynomial.natDegree_mul (pow_ne_zero k Polynomial.X_ne_zero) hR_ne,
          Polynomial.natDegree_X_pow, Nat.cast_lt]
        omega
      have hmod : ((Polynomial.X : F[X]) ^ k * R) %ₘ d₀ = Polynomial.X ^ k * R :=
        Polynomial.modByMonic_eq_self_iff hd₀.1 |>.mpr hdeg_mul
      unfold resMod at h0
      rw [hmod, hd₀.2, Polynomial.coeff_X_pow_mul'] at h0
      have hle_k : k ≤ d' - 1 := by omega
      have hsub_eq : d' - 1 - k = R.natDegree := by omega
      simp only [hle_k, ↓reduceIte, hsub_eq, Polynomial.coeff_natDegree] at h0
      exact Polynomial.leadingCoeff_ne_zero.mpr hR_ne h0
    · intro hR_lt
      ext r
      change resMod d₀ ((r : F[X]) * R) = 0
      by_cases hR0 : R = 0
      · simp [hR0, resMod]
      · by_cases hr0 : (r : F[X]) = 0
        · simp [hr0, resMod]
        · have hR_nat : R.natDegree < d_b := by
            rwa [Polynomial.degree_eq_natDegree hR0, Nat.cast_lt] at hR_lt
          have hr_nat : (r : F[X]).natDegree < d' - d_b := by
            have h := Polynomial.mem_degreeLT.mp r.2
            rwa [Polynomial.degree_eq_natDegree hr0, Nat.cast_lt] at h
          have hmul_ne : (r : F[X]) * R ≠ 0 := mul_ne_zero hr0 hR0
          have hmul_deg : ((r : F[X]) * R).natDegree < d' - 1 := by
            rw [Polynomial.natDegree_mul hr0 hR0]; omega
          have hlt_d₀ : ((r : F[X]) * R).degree < d₀.degree := by
            rw [Polynomial.degree_eq_natDegree hmul_ne, Polynomial.degree_eq_natDegree hd₀.1.ne_zero,
              hd₀.2, Nat.cast_lt]; omega
          unfold resMod
          rw [Polynomial.modByMonic_eq_self_iff hd₀.1 |>.mpr hlt_d₀, hd₀.2]
          exact Polynomial.coeff_eq_zero_of_natDegree_lt hmul_deg
  rw [hsum_eq, sum_psi2_linear_eq hcard L, hcardV]
  by_cases h : R.degree < (d_b : WithBot ℕ)
  · simp [h, hL_iff.mpr h]
  · simp [h, mt hL_iff.mp h]

end TraceOrthogonality

section SplittingFieldBridge

variable {F : Type*} [Field F] [Fintype F] [CharP F 2]

omit [Fintype F] [CharP F 2] in
/-- **Lagrange partial-fractions formula for `resMod d₀ A`** in any splitting field `L / F`
where monic `d₀` splits into distinct linear factors `∏ β ∈ S, (X - C β)`. -/
lemma algebraMap_resMod_eq_sum_roots {L : Type*} [Field L] [Algebra F L]
    {d' : ℕ} {d₀ : F[X]} (hd₀ : d₀ ∈ monicOfDegree F d') (hd'_pos : 1 ≤ d')
    {S : Finset L} (hScard : S.card = d')
    (hsplit : d₀.map (algebraMap F L) = ∏ β ∈ S, (Polynomial.X - Polynomial.C β))
    (A : F[X]) :
    algebraMap F L (resMod d₀ A) =
      ∑ β ∈ S, A.eval₂ (algebraMap F L) β /
        (Polynomial.derivative d₀).eval₂ (algebraMap F L) β := by
  let ι := algebraMap F L
  -- First compute `d₀'(β) = ∏ γ ∈ S.erase β, (β - γ) ≠ 0` for every `β ∈ S`.
  have hderiv_eval : ∀ β ∈ S,
      (Polynomial.derivative d₀).eval₂ ι β = ∏ γ ∈ S.erase β, (β - γ) := by
    intro β hβ
    have h1 : (Polynomial.derivative d₀).map ι = Polynomial.derivative (d₀.map ι) :=
      (Polynomial.derivative_map d₀ ι).symm
    rw [← Polynomial.eval_map, h1, hsplit]
    have hprod_eq : ∏ γ ∈ S, (Polynomial.X - Polynomial.C γ) =
        (Polynomial.X - Polynomial.C β) * ∏ γ ∈ S.erase β, (Polynomial.X - Polynomial.C γ) :=
      (Finset.mul_prod_erase S _ hβ).symm
    rw [hprod_eq, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero,
      Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun γ _ ↦ by simp
  have hderiv_ne : ∀ β ∈ S, (Polynomial.derivative d₀).eval₂ ι β ≠ 0 := by
    intro β hβ
    rw [hderiv_eval β hβ]
    refine Finset.prod_ne_zero_iff.mpr fun γ hγ ↦ ?_
    exact sub_ne_zero.mpr (Ne.symm (Finset.mem_erase.mp hγ).1)
  -- Let `rem = A %ₘ d₀` (`rem.degree < d'`).
  set rem : F[X] := A %ₘ d₀
  have hrem_eval : ∀ β ∈ S, rem.eval₂ ι β = A.eval₂ ι β := by
    intro β hβ
    have hdiv := Polynomial.modByMonic_add_div A d₀
    have hd₀_root : d₀.eval₂ ι β = 0 := by
      rw [← Polynomial.eval_map, hsplit, Polynomial.eval_prod]
      exact Finset.prod_eq_zero hβ (by simp)
    have hev := congrArg (Polynomial.eval₂ ι β) hdiv
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hd₀_root, zero_mul, add_zero] at hev
    exact hev
  -- Construct the Lagrange interpolant `P_L ∈ L[X]` of degree `< d'` agreeing with `rem.map ι` on `S`.
  let P_L : L[X] := ∑ β ∈ S,
    Polynomial.C (rem.eval₂ ι β / (Polynomial.derivative d₀).eval₂ ι β) *
      ∏ γ ∈ S.erase β, (Polynomial.X - Polynomial.C γ)
  have hprod_mon : ∀ β ∈ S, (∏ γ ∈ S.erase β, (Polynomial.X - Polynomial.C γ)).Monic :=
    fun _ _ ↦ Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hprod_deg : ∀ β ∈ S, (∏ γ ∈ S.erase β, (Polynomial.X - Polynomial.C γ)).natDegree = d' - 1 := by
    intro β hβ
    have hcard_er : (S.erase β).card = d' - 1 := by rw [Finset.card_erase_of_mem hβ, hScard]
    have hdeg_gen : ∀ t : Finset L, (∏ γ ∈ t, (Polynomial.X - Polynomial.C γ)).natDegree = t.card := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t hat ih =>
        rw [Finset.prod_insert hat, Finset.card_insert_of_notMem hat,
          Polynomial.natDegree_mul (Polynomial.monic_X_sub_C a).ne_zero
            (Polynomial.monic_prod_of_monic t _ fun _ _ ↦ Polynomial.monic_X_sub_C _).ne_zero,
          Polynomial.natDegree_X_sub_C, ih]
        omega
    rw [hdeg_gen, hcard_er]
  have hPL_eq : P_L = rem.map ι := by
    have hdeg_PL : P_L.degree < (d' : WithBot ℕ) := by
      refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
      rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
      intro β hβ
      refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
      have h1 : (Polynomial.C (rem.eval₂ ι β / (Polynomial.derivative d₀).eval₂ ι β)).degree ≤
          ((0 : ℕ) : WithBot ℕ) := Polynomial.degree_C_le
      have h2 : (∏ γ ∈ S.erase β, (Polynomial.X - Polynomial.C γ)).degree =
          ((d' - 1 : ℕ) : WithBot ℕ) := by
        rw [Polynomial.degree_eq_natDegree (hprod_mon β hβ).ne_zero, hprod_deg β hβ]
      rw [h2]
      have h3 : (Polynomial.C (rem.eval₂ ι β / (Polynomial.derivative d₀).eval₂ ι β)).degree +
          ((d' - 1 : ℕ) : WithBot ℕ) ≤ ((0 : ℕ) : WithBot ℕ) + ((d' - 1 : ℕ) : WithBot ℕ) :=
        add_le_add h1 le_rfl
      refine lt_of_le_of_lt h3 ?_
      rw [← Nat.cast_add, Nat.cast_lt]
      omega
    have hdeg_rem : (rem.map ι).degree < (d' : WithBot ℕ) := by
      refine lt_of_le_of_lt Polynomial.degree_map_le ?_
      have h1 := Polynomial.degree_modByMonic_lt A hd₀.1
      rwa [Polynomial.degree_eq_natDegree hd₀.1.ne_zero, hd₀.2] at h1
    have heval_eq : ∀ β ∈ S, P_L.eval β = (rem.map ι).eval β := by
      intro β hβ
      rw [Polynomial.eval_map]
      dsimp only [P_L]
      rw [Polynomial.eval_finsetSum, Finset.sum_eq_single β]
      · rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
        have hpr : ∏ γ ∈ S.erase β, (Polynomial.X - Polynomial.C γ).eval β =
            (Polynomial.derivative d₀).eval₂ ι β := by
          rw [hderiv_eval β hβ]
          refine Finset.prod_congr rfl fun γ _ ↦ by simp
        rw [hpr, div_mul_cancel₀ _ (hderiv_ne β hβ)]
      · intro γ hγ hγβ
        rw [Polynomial.eval_mul, Polynomial.eval_prod,
          Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hγβ, hβ⟩) (by simp), mul_zero]
      · intro hnot; exact False.elim (hnot hβ)
    by_contra hne
    have hsub_ne : P_L - rem.map ι ≠ 0 := sub_ne_zero.mpr hne
    have hsub_deg : (P_L - rem.map ι).natDegree < d' := by
      have h := lt_of_le_of_lt (Polynomial.degree_sub_le P_L (rem.map ι)) (max_lt hdeg_PL hdeg_rem)
      rwa [Polynomial.degree_eq_natDegree hsub_ne, Nat.cast_lt] at h
    have hsub_roots : S ⊆ (P_L - rem.map ι).roots.toFinset := by
      intro β hβ
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne, Polynomial.IsRoot.def,
        Polynomial.eval_sub, heval_eq β hβ, sub_self]
    have h1 := Finset.card_le_card hsub_roots
    have h2 := Multiset.toFinset_card_le (P_L - rem.map ι).roots
    have h3 := Polynomial.card_roots' (P_L - rem.map ι)
    omega
  -- Extract coefficient `d' - 1` of both sides of `rem.map ι = P_L`.
  have hcoeff := congrArg (fun p : L[X] ↦ p.coeff (d' - 1)) hPL_eq.symm
  rw [Polynomial.coeff_map] at hcoeff
  change ι (resMod d₀ A) = _
  unfold resMod
  rw [hd₀.2, hcoeff]
  dsimp only [P_L]
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun β hβ ↦ ?_
  rw [Polynomial.coeff_C_mul, ← hprod_deg β hβ, Polynomial.coeff_natDegree,
    (hprod_mon β hβ).leadingCoeff, mul_one, hrem_eval β hβ]

/-- **Simple-pole Artin–Schreier Vandermonde bound** (the geometric Deligne–Betti interface
proved by Track 2 `ArtinSchreierBridge + MDSVanishing + LerayGOSBetti`):
for any monic squarefree `d₀ ∈ M_{d'}`, `1 ≤ D < d'`, shift `V_hi`, and `F`-valued function `g`
whose base change to a finite splitting field `L / F` of `d₀` is a simple-pole rational sum
`∑_{β ∈ S} γ β / (V_hi(β) + V_lo(β))` with at least `D + 1` active poles (`γ β ≠ 0`),
`|∑_{V_lo} ψ₂(g(V_lo))| ≤ (D + 1) * betaTwo (d' / D) ^ D * |F| ^ ((D + 1) / 2)`. -/
def ASSimplePoleBound.{u} (F : Type u) [Field F] [Fintype F] [CharP F 2] (a : ℕ) : Prop :=
  ∀ (D d' : ℕ), 1 ≤ D → D < d' →
  ∀ (d₀ : F[X]), d₀ ∈ monicOfDegree F d' → Squarefree d₀ →
  ∀ (V_hi : F[X]) (g : F[X] → F),
  ∀ (L : Type u) [Field L] [Finite L] [Algebra F L] (S : Finset L) (γ : L → L),
    S.card = d' →
    d₀.map (algebraMap F L) = ∏ β ∈ S, (Polynomial.X - Polynomial.C β) →
    D + 1 ≤ (S.filter fun β ↦ γ β ≠ 0).card →
    (∀ V_lo ∈ Polynomial.degreeLT F D, IsCoprime (V_hi + V_lo) d₀ →
      algebraMap F L (g V_lo) =
        ∑ β ∈ S, γ β / ((V_hi + V_lo).eval₂ (algebraMap F L) β)) →
    |((∑ V_lo ∈ (finite_degree_lt (F := F) D).toFinset.filter
          (fun V_lo ↦ IsCoprime (V_hi + V_lo) d₀),
        psi2 a (g V_lo) : ℤ) : ℝ)| ≤
      ((D : ℝ) + 1) * (betaTwo ((d' : ℝ) / (D : ℝ))) ^ D *
        (Fintype.card F : ℝ) ^ (((D : ℝ) + 1) / 2)

/-- **Polynomial Artin–Schreier Vandermonde bound** directly consumed by Bound VII:
the `resMod` double-pole character sum (automatically reduced to simple poles via `psi2_sq`). -/
def ASVandermondeBound (F : Type*) [Field F] [Fintype F] [CharP F 2] (a : ℕ) : Prop :=
  ∀ (D d' : ℕ), 1 ≤ D → D < d' →
  ∀ (d₀ r num den₀ V_hi : F[X]),
    d₀ ∈ monicOfDegree F d' → Squarefree d₀ →
    IsCoprime d₀ num → IsCoprime d₀ den₀ →
    r ≠ 0 → (EuclideanDomain.gcd d₀ r).natDegree < d' - D →
    |((∑ V_lo ∈ (finite_degree_lt (F := F) D).toFinset.filter
          (fun V_lo ↦ IsCoprime (V_hi + V_lo) d₀),
        psi2 a (resMod d₀ (r * num * polyInvMod d₀ (den₀ * (V_hi + V_lo) ^ 2))) : ℤ) : ℝ)| ≤
      ((D : ℝ) + 1) * (betaTwo ((d' : ℝ) / (D : ℝ))) ^ D *
        (Fintype.card F : ℝ) ^ (((D : ℝ) + 1) / 2)

/-- **Char-2 `psi2_sq` + Lagrange reduction bridge (`asVandermondeBound_of_simplePole`):**
`ASSimplePoleBound F a` implies `ASVandermondeBound F a` unconditionally via
`d₀.SplittingField`, Lagrange partial fractions, and `psi2_sq`. -/
theorem asVandermondeBound_of_simplePole {a : ℕ} (hcard : Fintype.card F = 2 ^ a)
    (hSP : ASSimplePoleBound F a) : ASVandermondeBound F a := by
  have hcard_nat : Nat.card F = 2 ^ a := by rwa [Nat.card_eq_fintype_card]
  intro D d' hD hDd' d₀ r num den₀ V_hi hd₀ hd₀_sqf hcop_num hcop_den hr_ne hgcd_lt
  let L := d₀.SplittingField
  let ι := algebraMap F L
  have : FiniteDimensional F L := inferInstance
  have : Finite L := by
    refine Nat.finite_of_card_ne_zero ?_
    rw [Module.natCard_eq_pow_finrank (K := F) (V := L)]
    exact pow_ne_zero _ Nat.card_pos.ne'
  have : CharP L 2 := (RingHom.charP_iff_charP ι 2).mp inferInstance
  -- `d₀.map ι` splits into `d'` distinct linear factors in `L[X]`.
  have hsplits : (d₀.map ι).Splits := Polynomial.SplittingField.splits d₀
  have hd₀_map_mon : (d₀.map ι).Monic := hd₀.1.map ι
  have hd₀_map_deg : (d₀.map ι).natDegree = d' := by
    rw [Polynomial.natDegree_map_eq_of_injective ι.injective, hd₀.2]
  have hd₀_sep : (d₀.map ι).Separable := by
    have hcop_d := isCoprime_derivative_of_squarefree hd₀_sqf
    rw [Polynomial.Separable, Polynomial.derivative_map]
    exact hcop_d.map (Polynomial.mapRingHom ι)
  have hnodup : (d₀.map ι).roots.Nodup := Polynomial.nodup_roots hd₀_sep
  set S : Finset L := (d₀.map ι).roots.toFinset
  have hScard : S.card = d' := by
    rw [Multiset.toFinset_card_of_nodup hnodup, hsplits.natDegree_eq_card_roots.symm, hd₀_map_deg]
  have hsplit_prod : d₀.map ι = ∏ β ∈ S, (Polynomial.X - Polynomial.C β) := by
    have h1 := hsplits.eq_prod_roots
    rw [hd₀_map_mon.leadingCoeff, map_one, one_mul] at h1
    rw [h1, Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]
  -- Define `g V_lo := frobInv (resMod d₀ (r * num * polyInvMod d₀ (den₀ * (V_hi + V_lo) ^ 2)))`
  -- and `γ β := frobInv ((r(β) * num(β)) / (d₀'(β) * den₀(β)))`.
  let g : F[X] → F := fun V_lo ↦
    (frobeniusEquiv F 2).symm
      (resMod d₀ (r * num * polyInvMod d₀ (den₀ * (V_hi + V_lo) ^ 2)))
  let γ : L → L := fun β ↦
    (frobeniusEquiv L 2).symm
      ((r.eval₂ ι β * num.eval₂ ι β) /
        ((Polynomial.derivative d₀).eval₂ ι β * den₀.eval₂ ι β))
  -- Check `psi2 a (resMod ...) = psi2 a (g V_lo)` via `psi2_sq`.
  have hpsi_eq : ∀ V_lo : F[X],
      psi2 a (resMod d₀ (r * num * polyInvMod d₀ (den₀ * (V_hi + V_lo) ^ 2))) = psi2 a (g V_lo) := by
    intro V_lo
    have hsq : (g V_lo) ^ 2 = resMod d₀ (r * num * polyInvMod d₀ (den₀ * (V_hi + V_lo) ^ 2)) := by
      change (frobeniusEquiv F 2) ((frobeniusEquiv F 2).symm _) = _
      exact (frobeniusEquiv F 2).apply_symm_apply _
    rw [← hsq]
    exact psi2_sq a (g V_lo) (pow_two_pow_eq_self_of_card hcard_nat _)
  -- Check `ι (g V_lo) = ∑ β ∈ S, γ β / (V_hi + V_lo)(β)`.
  have hroot_d₀ : ∀ β ∈ S, d₀.eval₂ ι β = 0 := fun β hβ ↦ by
    rw [← Polynomial.eval_map, hsplit_prod, Polynomial.eval_prod]
    exact Finset.prod_eq_zero hβ (by simp)
  have hcop_eval_ne : ∀ {p : F[X]}, IsCoprime d₀ p → ∀ β ∈ S, p.eval₂ ι β ≠ 0 := by
    intro p hcop β hβ h0
    obtain ⟨x, y, hxy⟩ := hcop
    have hev := congrArg (Polynomial.eval₂ ι β) hxy
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul,
      hroot_d₀ β hβ, h0, mul_zero, mul_zero, add_zero, Polynomial.eval₂_one] at hev
    exact zero_ne_one hev
  have hg_eval : ∀ V_lo ∈ Polynomial.degreeLT F D, IsCoprime (V_hi + V_lo) d₀ →
      ι (g V_lo) = ∑ β ∈ S, γ β / ((V_hi + V_lo).eval₂ ι β) := by
    intro V_lo _ hcopV
    have hcop_denV : IsCoprime d₀ (den₀ * (V_hi + V_lo) ^ 2) :=
      hcop_den.mul_right (hcopV.symm.pow_right)
    have hinv_eval : ∀ β ∈ S,
        (polyInvMod d₀ (den₀ * (V_hi + V_lo) ^ 2)).eval₂ ι β =
          (den₀.eval₂ ι β * ((V_hi + V_lo).eval₂ ι β) ^ 2)⁻¹ := by
      intro β hβ
      obtain ⟨q, hq⟩ := polyInvMod_spec hcop_denV
      have hev := congrArg (Polynomial.eval₂ ι β) hq
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
        Polynomial.eval₂_one, Polynomial.eval₂_mul, hroot_d₀ β hβ, zero_mul] at hev
      have hmul1 : den₀.eval₂ ι β * (V_hi + V_lo).eval₂ ι β ^ 2 *
          (polyInvMod d₀ (den₀ * (V_hi + V_lo) ^ 2)).eval₂ ι β = 1 := sub_eq_zero.mp hev
      have hne : den₀.eval₂ ι β * (V_hi + V_lo).eval₂ ι β ^ 2 ≠ 0 :=
        mul_ne_zero (hcop_eval_ne hcop_den β hβ) (pow_ne_zero 2 (hcop_eval_ne hcopV.symm β hβ))
      exact mul_left_cancel₀ hne (hmul1.trans (mul_inv_cancel₀ hne).symm)
    -- Square both sides in char-2 field `L`!
    have hsq_eq : (ι (g V_lo)) ^ 2 = (∑ β ∈ S, γ β / ((V_hi + V_lo).eval₂ ι β)) ^ 2 := by
      have h1 : (ι (g V_lo)) ^ 2 = ι (resMod d₀ (r * num * polyInvMod d₀ (den₀ * (V_hi + V_lo) ^ 2))) := by
        rw [← map_pow]
        congr 1
        change (frobeniusEquiv F 2) ((frobeniusEquiv F 2).symm _) = _
        exact (frobeniusEquiv F 2).apply_symm_apply _
      rw [h1, algebraMap_resMod_eq_sum_roots hd₀ (by omega) hScard hsplit_prod, CharTwo.sum_sq]
      refine Finset.sum_congr rfl fun β hβ ↦ ?_
      rw [div_pow, Polynomial.eval₂_mul, Polynomial.eval₂_mul, hinv_eval β hβ]
      have hγ_sq : (γ β) ^ 2 = (r.eval₂ ι β * num.eval₂ ι β) /
          ((Polynomial.derivative d₀).eval₂ ι β * den₀.eval₂ ι β) := by
        change (frobeniusEquiv L 2) ((frobeniusEquiv L 2).symm _) = _
        exact (frobeniusEquiv L 2).apply_symm_apply _
      rw [hγ_sq]
      ring
    have hdiff : (ι (g V_lo) - ∑ β ∈ S, γ β / ((V_hi + V_lo).eval₂ ι β)) ^ 2 = 0 := by
      rw [CharTwo.sub_eq_add, add_pow_char _ _ 2, hsq_eq, CharTwo.add_self_eq_zero]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hdiff)
  -- Active pole count: `D + 1 ≤ (S.filter (fun β ↦ γ β ≠ 0)).card`.
  have hact : D + 1 ≤ (S.filter fun β ↦ γ β ≠ 0).card := by
    set T := S.filter (fun β ↦ r.eval₂ ι β = 0)
    have hT_le : T.card ≤ (EuclideanDomain.gcd d₀ r).natDegree := by
      set g_dr := EuclideanDomain.gcd d₀ r
      have hg_ne : g_dr ≠ 0 := fun h0 ↦ hr_ne (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
      have hg_map_ne : g_dr.map ι ≠ 0 := fun h0 ↦
        hg_ne (Polynomial.map_injective ι ι.injective (by simpa using h0))
      have hsub : T ⊆ (g_dr.map ι).roots.toFinset := by
        intro β hβ
        obtain ⟨hβS, hβr⟩ := Finset.mem_filter.mp hβ
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hg_map_ne, Polynomial.IsRoot.def,
          Polynomial.eval_map]
        have hab := EuclideanDomain.gcd_eq_gcd_ab d₀ r
        have hev := congrArg (Polynomial.eval₂ ι β) hab
        rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul,
          hroot_d₀ β hβS, hβr, zero_mul, zero_mul, add_zero] at hev
        exact hev
      have h1 := Finset.card_le_card hsub
      have h2 := Multiset.toFinset_card_le (g_dr.map ι).roots
      have h3 := Polynomial.card_roots' (g_dr.map ι)
      rw [Polynomial.natDegree_map_eq_of_injective ι.injective] at h3
      exact (h1.trans h2).trans h3
    have hcomp : S.filter (fun β ↦ r.eval₂ ι β ≠ 0) ⊆ S.filter (fun β ↦ γ β ≠ 0) := by
      intro β hβ
      obtain ⟨hβS, hβr⟩ := Finset.mem_filter.mp hβ
      refine Finset.mem_filter.mpr ⟨hβS, ?_⟩
      dsimp only [γ]
      rw [map_ne_zero_iff _ (frobeniusEquiv L 2).symm.injective]
      have hnum_ne := hcop_eval_ne hcop_num β hβS
      have hden_ne := hcop_eval_ne hcop_den β hβS
      have hder_ne := hcop_eval_ne (isCoprime_derivative_of_squarefree hd₀_sqf) β hβS
      exact div_ne_zero (mul_ne_zero hβr hnum_ne) (mul_ne_zero hder_ne hden_ne)
    have hpart : T.card + (S.filter (fun β ↦ r.eval₂ ι β ≠ 0)).card = S.card := by
      simpa only [T, ne_eq] using Finset.card_filter_add_card_filter_not (s := S) (fun β ↦ r.eval₂ ι β = 0)
    have hle := Finset.card_le_card hcomp
    omega
  -- Conclude directly from `hSP`!
  have hsum_congr : ∑ V_lo ∈ (finite_degree_lt (F := F) D).toFinset.filter
        (fun V_lo ↦ IsCoprime (V_hi + V_lo) d₀),
      psi2 a (resMod d₀ (r * num * polyInvMod d₀ (den₀ * (V_hi + V_lo) ^ 2))) =
      ∑ V_lo ∈ (finite_degree_lt (F := F) D).toFinset.filter
        (fun V_lo ↦ IsCoprime (V_hi + V_lo) d₀), psi2 a (g V_lo) :=
    Finset.sum_congr rfl fun V_lo _ ↦ hpsi_eq V_lo
  rw [hsum_congr]
  exact hSP D d' hD hDd' d₀ hd₀ hd₀_sqf V_hi g L S γ hScard hsplit_prod hact hg_eval

end SplittingFieldBridge

section BoundVIICount

variable {F : Type*} [Field F] [Fintype F] [CharP F 2]

/-- Core Sum 3 prime-square count restricted to `(powPart d).natDegree < r_d_cut`. -/
noncomputable def sumN_P2_small_pow_d (F : Type*) [Field F] [Fintype F] [CharP F 2]
    (h : F[X]) (n d_b d_d ℓ r_d_cut : ℕ) : ℝ :=
  ∑ P ∈ primesOfDegCoprime F h ℓ,
    (Set.ncard {q ∈ sum3Quads F h n d_b d_d |
      (powPart q.2.2.2).natDegree < r_d_cut ∧
      IsCoprime P (q.2.1 * q.2.2.2) ∧
      wronskianSqrt q.2.2.2 q.1 ≠ 0 ∧
      P ^ 2 ∣ wronskianSqrt q.2.2.2 q.1} : ℝ)

omit [Fintype F] [CharP F 2] in
/-- If `d_til` is squarefree and `g_h = normalize (gcd d_til h)`, then `d₀ = d_til / g_h`
is monic, squarefree, and coprime to `h`. -/
private lemma squarefree_div_gcd_coprime {d_til h : F[X]} (hd_mon : d_til.Monic)
    (hd_sqf : Squarefree d_til) :
    let g_h := normalize (EuclideanDomain.gcd d_til h)
    let d₀ := d_til / g_h
    g_h.Monic ∧ d₀.Monic ∧ Squarefree d₀ ∧ d_til = g_h * d₀ ∧ IsCoprime d₀ h := by
  set g_h := normalize (EuclideanDomain.gcd d_til h)
  set d₀ := d_til / g_h
  have hgc_ne : EuclideanDomain.gcd d_til h ≠ 0 :=
    fun h0 ↦ hd_mon.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
  have hg_mon : g_h.Monic := Polynomial.monic_normalize hgc_ne
  have hg_dvd_d : g_h ∣ d_til := (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_left _ _)
  have hg_dvd_h : g_h ∣ h := (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_right _ _)
  have hd_eq : d_til = g_h * d₀ := (EuclideanDomain.mul_div_cancel' hg_mon.ne_zero hg_dvd_d).symm
  have hd₀_mon : d₀.Monic := by
    have hlc : g_h.leadingCoeff * d₀.leadingCoeff = d_til.leadingCoeff := by
      rw [← Polynomial.leadingCoeff_mul, ← hd_eq]
    rw [hg_mon.leadingCoeff, one_mul, hd_mon.leadingCoeff] at hlc; exact hlc
  have hd₀_sqf : Squarefree d₀ := hd_sqf.squarefree_of_dvd ⟨g_h, by rw [hd_eq, mul_comm]⟩
  have hcop : IsCoprime d₀ h := by
    set w := EuclideanDomain.gcd d₀ h
    have hw_dvd_d₀ : w ∣ d₀ := EuclideanDomain.gcd_dvd_left d₀ h
    have hw_dvd_h : w ∣ h := EuclideanDomain.gcd_dvd_right d₀ h
    have hw_dvd_dtil : w ∣ d_til := hw_dvd_d₀.trans ⟨g_h, by rw [hd_eq, mul_comm]⟩
    have hw_dvd_gh : w ∣ g_h :=
      (EuclideanDomain.dvd_gcd hw_dvd_dtil hw_dvd_h).trans (normalize_associated _).symm.dvd
    have hw2_dvd : w * w ∣ d_til := by
      rw [hd_eq]; exact mul_dvd_mul hw_dvd_gh hw_dvd_d₀
    have hw_unit : IsUnit w := hd_sqf w hw2_dvd
    obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp hw_unit
    refine ⟨EuclideanDomain.gcdA d₀ h * u, EuclideanDomain.gcdB d₀ h * u, ?_⟩
    have hab := EuclideanDomain.gcd_eq_gcd_ab d₀ h
    linear_combination u * hab.symm + hu
  exact ⟨hg_mon, hd₀_mon, hd₀_sqf, hd_eq, hcop⟩

omit [CharP F 2] in
/-- Counting degenerate pairs `(d₀, r) ∈ M_{d'} × (degreeLT (d' - d_b) \ {0})` with
`(gcd d₀ r).natDegree ≥ d' - D`. -/
private lemma card_degenerate_d0_r_le {d' d_b D : ℕ} (hdb : d_b < d') (hD : D < d') :
    Set.ncard {p : F[X] × F[X] |
        p.1 ∈ monicOfDegree F d' ∧ p.2 ≠ 0 ∧
        p.2.degree < ((d' - d_b : ℕ) : WithBot ℕ) ∧
        d' - D ≤ (EuclideanDomain.gcd p.1 p.2).natDegree} ≤
      (d' + 1) * Fintype.card F ^ (d' - d_b + D) := by
  let S := {p : F[X] × F[X] |
    p.1 ∈ monicOfDegree F d' ∧ p.2 ≠ 0 ∧
    p.2.degree < ((d' - d_b : ℕ) : WithBot ℕ) ∧
    d' - D ≤ (EuclideanDomain.gcd p.1 p.2).natDegree}
  let Piece (t : ℕ) : Set (F[X] × F[X]) :=
    {p ∈ S | (EuclideanDomain.gcd p.1 p.2).natDegree = t}
  have hcov : S ⊆ ⋃ t ∈ (Finset.Icc (d' - D) d' : Set ℕ), Piece t := by
    intro p hp
    have hle : (EuclideanDomain.gcd p.1 p.2).natDegree ≤ d' := by
      rw [← hp.1.2]
      exact Polynomial.natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left p.1 p.2) hp.1.1.ne_zero
    exact Set.mem_iUnion₂.mpr ⟨_, Finset.mem_Icc.mpr ⟨hp.2.2.2, hle⟩, hp, rfl⟩
  have hPfin : ∀ t ∈ Finset.Icc (d' - D) d', (Piece t).Finite := fun _ _ ↦
    ((monicOfDegree_finite d').prod (finite_degree_lt (F := F) (d' - d_b))).subset
      fun _ hp ↦ ⟨hp.1.1, hp.1.2.2.1⟩
  have hUfin : (⋃ t ∈ (Finset.Icc (d' - D) d' : Set ℕ), Piece t).Finite :=
    (Finset.Icc (d' - D) d').finite_toSet.biUnion hPfin
  have hpiece_le : ∀ t ∈ Finset.Icc (d' - D) d',
      Set.ncard (Piece t) ≤ Fintype.card F ^ (d' - d_b + D) := by
    intro t ht
    obtain ⟨ht_lo, ht_hi⟩ := Finset.mem_Icc.mp ht
    by_cases ht_lt : t < d' - d_b
    · let Dom : Set (F[X] × F[X] × F[X]) :=
        monicOfDegree F t ×ˢ monicOfDegree F (d' - t) ×ˢ
          {r₀ : F[X] | r₀.degree < ((d' - d_b - t : ℕ) : WithBot ℕ)}
      let φ : F[X] × F[X] × F[X] → F[X] × F[X] := fun x ↦ (x.1 * x.2.1, x.1 * x.2.2)
      have hsub : Piece t ⊆ φ '' Dom := by
        rintro ⟨d₀, r⟩ ⟨⟨hd₀, hr_ne, hr_deg, _⟩, ht_eq⟩
        have hr_ne' : r ≠ 0 := hr_ne
        have hr_deg' : r.degree < ((d' - d_b : ℕ) : WithBot ℕ) := hr_deg
        have ht_eq' : (EuclideanDomain.gcd d₀ r).natDegree = t := ht_eq
        set g := normalize (EuclideanDomain.gcd d₀ r)
        have hgc_ne : EuclideanDomain.gcd d₀ r ≠ 0 :=
          fun h0 ↦ hd₀.1.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
        have hg_mon : g.Monic := Polynomial.monic_normalize hgc_ne
        have hg_deg : g.natDegree = t := by
          have hassoc : Associated g (EuclideanDomain.gcd d₀ r) :=
            normalize_associated (EuclideanDomain.gcd d₀ r)
          have h1 := Polynomial.natDegree_le_of_dvd hassoc.dvd hgc_ne
          have h2 := Polynomial.natDegree_le_of_dvd hassoc.symm.dvd hg_mon.ne_zero
          omega
        have hg_dvd_d₀ : g ∣ d₀ := (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_left _ _)
        have hg_dvd_r : g ∣ r := (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_right _ _)
        set e := d₀ / g
        set r₀ := r / g
        have hd₀_eq : g * e = d₀ := EuclideanDomain.mul_div_cancel' hg_mon.ne_zero hg_dvd_d₀
        have hr_eq : g * r₀ = r := EuclideanDomain.mul_div_cancel' hg_mon.ne_zero hg_dvd_r
        have he_mon : e.Monic := by
          have hlc : g.leadingCoeff * e.leadingCoeff = d₀.leadingCoeff := by
            rw [← Polynomial.leadingCoeff_mul, hd₀_eq]
          rw [hg_mon.leadingCoeff, one_mul, hd₀.1.leadingCoeff] at hlc; exact hlc
        have he_deg : e.natDegree = d' - t := by
          have h1 := Polynomial.natDegree_mul hg_mon.ne_zero he_mon.ne_zero
          rw [hd₀_eq, hd₀.2, hg_deg] at h1; omega
        have hr₀_ne : r₀ ≠ 0 := fun h0 ↦ hr_ne' (by rw [← hr_eq, h0, mul_zero])
        have hr₀_deg : r₀.degree < ((d' - d_b - t : ℕ) : WithBot ℕ) := by
          rw [Polynomial.degree_eq_natDegree hr_ne', Nat.cast_lt] at hr_deg'
          have h1 := Polynomial.natDegree_mul hg_mon.ne_zero hr₀_ne
          rw [hr_eq, hg_deg] at h1
          rw [Polynomial.degree_eq_natDegree hr₀_ne, Nat.cast_lt]; omega
        exact ⟨(g, e, r₀), ⟨⟨hg_mon, hg_deg⟩, ⟨he_mon, he_deg⟩, hr₀_deg⟩, Prod.ext hd₀_eq hr_eq⟩
      have hDom_fin : Dom.Finite :=
        (monicOfDegree_finite t).prod
          ((monicOfDegree_finite (d' - t)).prod (finite_degree_lt (F := F) (d' - d_b - t)))
      calc Set.ncard (Piece t)
          ≤ Set.ncard (φ '' Dom) := Set.ncard_le_ncard hsub (hDom_fin.image φ)
        _ ≤ Set.ncard Dom := Set.ncard_image_le hDom_fin
        _ = Fintype.card F ^ t * (Fintype.card F ^ (d' - t) * Fintype.card F ^ (d' - d_b - t)) := by
            rw [Set.ncard_prod, Set.ncard_prod, ncard_monicOfDegree, ncard_monicOfDegree,
              ncard_degree_lt, Nat.card_eq_fintype_card]
        _ = Fintype.card F ^ (t + (d' - t) + (d' - d_b - t)) := by rw [← pow_add, ← pow_add, add_assoc]
        _ ≤ Fintype.card F ^ (d' - d_b + D) := Nat.pow_le_pow_right Fintype.card_pos (by omega)
    · have hempty : Piece t = ∅ := by
        ext ⟨d₀, r⟩
        simp only [Piece, S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        rintro ⟨_, hr_ne, hr_deg, _⟩ ht_eq
        have hle := Polynomial.natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_right d₀ r) hr_ne
        rw [Polynomial.degree_eq_natDegree hr_ne, Nat.cast_lt] at hr_deg
        omega
      rw [hempty, Set.ncard_empty]; exact Nat.zero_le _
  calc Set.ncard S
      ≤ Set.ncard (⋃ t ∈ (Finset.Icc (d' - D) d' : Set ℕ), Piece t) := Set.ncard_le_ncard hcov hUfin
    _ ≤ ∑ t ∈ Finset.Icc (d' - D) d', Set.ncard (Piece t) := ncard_biUnion_finset_le' _ Piece hPfin
    _ ≤ ∑ _t ∈ Finset.Icc (d' - D) d', Fintype.card F ^ (d' - d_b + D) := Finset.sum_le_sum hpiece_le
    _ = (Finset.Icc (d' - D) d').card * Fintype.card F ^ (d' - d_b + D) := by simp
    _ ≤ (d' + 1) * Fintype.card F ^ (d' - d_b + D) := by
        refine Nat.mul_le_mul_right _ ?_
        rw [Nat.card_Icc]; omega

/-- Step 1 of Bound VII for a fixed `(P, s_d, g_h)`: fiber reduction to the `V_lo` count
over `(d₀, V_hi)`. -/
private lemma boundVII_per_Psg_step1
    {h : F[X]} (hh : h ≠ 0) {n d_b d_d ℓ r_d_cut D_star : ℕ}
    (hbd : d_b ≤ d_d) (hsum : d_b + d_d ≤ n)
    (hD_pos : 1 ≤ D_star)
    (hD_hi : D_star + r_d_cut / 2 + 2 * ℓ ≤ (n - d_b + d_d) / 2)
    (hD_lt_d : D_star + r_d_cut + h.natDegree < d_d)
    (hdb_lt_d : d_b + r_d_cut + h.natDegree < d_d)
    {P : F[X]} (hP : P ∈ primesOfDegCoprime F h ℓ)
    {s_d : ℕ} (hs_d : 2 * s_d < r_d_cut)
    {g_h : F[X]} (hg_h : g_h ∈ monicDivisorsFinset h) :
    let d' : ℕ := d_d - 2 * s_d - g_h.natDegree
    let d_sqf : ℕ := d_d - 2 * s_d
    let K₁_til : ℕ := ((n - d_b) + d_sqf) / 2
    let D0Fin : Finset F[X] :=
      (monicOfDegree_finite (F := F) d').toFinset.filter
        (fun d₀ ↦ Squarefree (g_h * d₀) ∧ IsCoprime d₀ h ∧ IsCoprime P d₀)
    let VloFin : Finset F[X] := (finite_degree_lt (F := F) D_star).toFinset
    let goodVlo (d₀ V_hi : F[X]) : Finset F[X] :=
      VloFin.filter fun V_lo ↦
        IsCoprime (V_hi + V_lo) d₀ ∧
        ((h * Polynomial.derivative (g_h * d₀) *
            polyInvMod d₀ (P ^ 4 * (V_hi + V_lo) ^ 2) + Polynomial.X ^ d_b) %ₘ d₀).degree <
          (d_b : WithBot ℕ)
    ∃ VhiFin : Finset F[X],
      VhiFin.card = Fintype.card F ^ (K₁_til - 2 * ℓ - D_star) ∧
      Set.ncard {x ∈ sum3Quads F h n d_b d_d |
        IsCoprime P (x.2.1 * x.2.2.2) ∧ wronskianSqrt x.2.2.2 x.1 ≠ 0 ∧
        P ^ 2 ∣ wronskianSqrt x.2.2.2 x.1 ∧
        ∃ g_d d₀ : F[X], g_d ∈ monicOfDegree F s_d ∧
          d₀ ∈ monicOfDegree F d' ∧ Squarefree (g_h * d₀) ∧ IsCoprime d₀ h ∧
          x.2.2.2 = g_d ^ 2 * (g_h * d₀)} ≤
        Fintype.card F ^ (h.natDegree + s_d + ((n - d_b) - K₁_til)) *
          ∑ d₀ ∈ D0Fin, ∑ V_hi ∈ VhiFin, (goodVlo d₀ V_hi).card := by
  intro d' d_sqf K₁_til D0Fin VloFin goodVlo
  obtain ⟨hPpr, hPdeg, _⟩ := mem_primesOfDegCoprime.mp hP
  obtain ⟨hgh_mon, hgh_dvd⟩ := (mem_monicDivisorsFinset hh).mp hg_h
  have hgh_deg : g_h.natDegree ≤ h.natDegree := Polynomial.natDegree_le_of_dvd hgh_dvd hh
  set K₁ : ℕ := (n - d_b + d_d) / 2
  have hd'_gt_D : D_star < d' := by omega
  have hd'_gt_db : d_b < d' := by omega
  have hK₁_til_eq : K₁_til = K₁ - s_d := by omega
  have hD_le_rem : D_star ≤ K₁_til - 2 * ℓ := by omega
  let VhiSet : Set F[X] :=
    if Odd ((n - d_b) - d_sqf) then
      (fun p ↦ p * Polynomial.X ^ D_star) '' monicOfDegree F (K₁_til - 2 * ℓ - D_star)
    else
      (fun p ↦ p * Polynomial.X ^ D_star) ''
        {p : F[X] | p.degree < ((K₁_til - 2 * ℓ - D_star : ℕ) : WithBot ℕ)}
  have hVhi_fin : VhiSet.Finite := by
    dsimp only [VhiSet]
    split_ifs
    · exact (monicOfDegree_finite _).image _
    · exact (finite_degree_lt (F := F) _).image _
  let VhiFin : Finset F[X] := hVhi_fin.toFinset
  have hVhi_card : VhiFin.card = Fintype.card F ^ (K₁_til - 2 * ℓ - D_star) := by
    rw [← Set.ncard_coe_finset, hVhi_fin.coe_toFinset]
    dsimp only [VhiSet]
    have hinjX : Function.Injective (fun p : F[X] ↦ p * Polynomial.X ^ D_star) :=
      mul_left_injective₀ (pow_ne_zero D_star Polynomial.X_ne_zero)
    split_ifs
    · rw [Set.ncard_image_of_injective _ hinjX, ncard_monicOfDegree, Nat.card_eq_fintype_card]
    · rw [Set.ncard_image_of_injective _ hinjX, ncard_degree_lt, Nat.card_eq_fintype_card]
  refine ⟨VhiFin, hVhi_card, ?_⟩
  let GdFin : Finset F[X] := (monicOfDegree_finite (F := F) s_d).toFinset
  let Target := {x ∈ sum3Quads F h n d_b d_d |
    IsCoprime P (x.2.1 * x.2.2.2) ∧ wronskianSqrt x.2.2.2 x.1 ≠ 0 ∧
    P ^ 2 ∣ wronskianSqrt x.2.2.2 x.1 ∧
    ∃ g_d d₀ : F[X], g_d ∈ monicOfDegree F s_d ∧
      d₀ ∈ monicOfDegree F d' ∧ Squarefree (g_h * d₀) ∧ IsCoprime d₀ h ∧
      x.2.2.2 = g_d ^ 2 * (g_h * d₀)}
  let IdxTuple : Finset ((F[X] × F[X]) × (F[X] × F[X])) :=
    ((GdFin ×ˢ D0Fin) ×ˢ VhiFin).biUnion fun p ↦
      (goodVlo p.1.2 p.2).map ⟨fun V_lo ↦ (p.1, (p.2, V_lo)),
        fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).2⟩
  let fibT : ((F[X] × F[X]) × (F[X] × F[X])) → Set (F[X] × F[X] × F[X] × F[X]) :=
    fun ⟨⟨g_d, d₀⟩, ⟨V_hi, V_lo⟩⟩ ↦
      {x ∈ Target | x.2.2.2 = g_d ^ 2 * (g_h * d₀) ∧
        wronskianSqrt (g_h * d₀) x.1 = P ^ 2 * (V_hi + V_lo)}
  have hcovT : Target ⊆ ⋃ t ∈ (IdxTuple : Set _), fibT t := by
      rintro ⟨a, b, c, d⟩ hx
      obtain ⟨hq, hcopP, hQne, hP2, g_d, d₀, hgd, hd₀, hdt_sqf, hd₀_h, hd_eq⟩ := hx
      dsimp only at hcopP hd_eq
      set d_til : F[X] := g_h * d₀
      have hdt_mon : d_til ∈ monicOfDegree F d_sqf := by
        refine ⟨hgh_mon.mul hd₀.1, ?_⟩
        rw [Polynomial.natDegree_mul hgh_mon.ne_zero hd₀.1.ne_zero, hd₀.2]; omega
      have hfac : wronskianSqrt d a = g_d * wronskianSqrt d_til a := wronskian_factor_sq hd_eq
      rw [hfac] at hQne hP2
      have hQtne : wronskianSqrt d_til a ≠ 0 := right_ne_zero_of_mul hQne
      have hP_cop_d : IsCoprime P d := IsCoprime.of_mul_right_right hcopP
      rw [hd_eq] at hP_cop_d
      have hP_cop_gd : IsCoprime P g_d := by
        have h1 := IsCoprime.of_mul_right_left hP_cop_d
        rw [pow_two] at h1; exact IsCoprime.of_mul_right_left h1
      have hP_cop_d₀ : IsCoprime P d₀ :=
        IsCoprime.of_mul_right_right (IsCoprime.of_mul_right_right hP_cop_d)
      have hP2_Qt : P ^ 2 ∣ wronskianSqrt d_til a := (hP_cop_gd.pow_left).dvd_of_dvd_mul_left hP2
      set V₁ : F[X] := wronskianSqrt d_til a / P ^ 2
      have hQt_eq : wronskianSqrt d_til a = P ^ 2 * V₁ :=
        (EuclideanDomain.mul_div_cancel' (hPpr.1.pow 2).ne_zero hP2_Qt).symm
      have hV₁_ne : V₁ ≠ 0 := fun h0 ↦ hQtne (by rw [hQt_eq, h0, mul_zero])
      -- Split `V₁ = V_hi + V_lo` using `divByMonic` and `modByMonic` by `X ^ D_star`.
      have hXD_mon : ((Polynomial.X : F[X]) ^ D_star).Monic := Polynomial.monic_X_pow D_star
      set V_hi : F[X] := (V₁ /ₘ Polynomial.X ^ D_star) * Polynomial.X ^ D_star
      set V_lo : F[X] := V₁ %ₘ Polynomial.X ^ D_star
      have hV₁_split : V_hi + V_lo = V₁ := by
        dsimp only [V_hi, V_lo]
        rw [add_comm, mul_comm _ (Polynomial.X ^ D_star), Polynomial.modByMonic_add_div]
      have hVlo_mem : V_lo ∈ VloFin := by
        refine (finite_degree_lt (F := F) D_star).mem_toFinset.mpr ?_
        have h1 := Polynomial.degree_modByMonic_lt V₁ hXD_mon
        rwa [Polynomial.degree_X_pow] at h1
      have hVhi_mem : V_hi ∈ VhiFin := by
        refine hVhi_fin.mem_toFinset.mpr ?_
        dsimp only [VhiSet]
        split_ifs with hodd
        · have hQt_mon := wronskianSqrt_mem_monicOfDegree_of_odd hdt_mon hq.1 (by omega) hodd
          have hK_eq : (n - d_b + d_sqf - 1) / 2 = K₁_til := by obtain ⟨r, hr⟩ := hodd; omega
          rw [hK_eq] at hQt_mon
          have hV₁_mon : V₁.Monic := by
            have hlc : (P ^ 2).leadingCoeff * V₁.leadingCoeff = (wronskianSqrt d_til a).leadingCoeff := by
              rw [← Polynomial.leadingCoeff_mul, ← hQt_eq]
            rw [(hPpr.1.pow 2).leadingCoeff, one_mul, hQt_mon.1.leadingCoeff] at hlc; exact hlc
          have hV₁_deg : V₁.natDegree = K₁_til - 2 * ℓ := by
            have h1 := Polynomial.natDegree_mul (hPpr.1.pow 2).ne_zero hV₁_ne
            rw [← hQt_eq, hQt_mon.2, Polynomial.natDegree_pow, hPdeg] at h1; omega
          refine ⟨V₁ /ₘ Polynomial.X ^ D_star, ?_, rfl⟩
          have hq_ne : V₁ /ₘ Polynomial.X ^ D_star ≠ 0 := by
            intro h0
            have h1 : V_hi = 0 := by simp [V_hi, h0]
            rw [h1, zero_add] at hV₁_split
            have hlt : V_lo.degree < (Polynomial.X ^ D_star).degree :=
              Polynomial.degree_modByMonic_lt V₁ hXD_mon
            rw [hV₁_split, Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hV₁_ne,
              hV₁_deg, Nat.cast_lt] at hlt
            omega
          have hq_deg : (V₁ /ₘ Polynomial.X ^ D_star).natDegree = K₁_til - 2 * ℓ - D_star := by
            have h1 := Polynomial.natDegree_divByMonic V₁ hXD_mon
            rw [hV₁_deg, Polynomial.natDegree_X_pow] at h1; exact h1
          have hq_mon : (V₁ /ₘ Polynomial.X ^ D_star).Monic := by
            have hVlo_lt : V_lo.degree < V_hi.degree := by
              have h1 := Polynomial.degree_modByMonic_lt V₁ hXD_mon
              rw [Polynomial.degree_X_pow] at h1
              have h2 : V_hi.degree = ((K₁_til - 2 * ℓ : ℕ) : WithBot ℕ) := by
                dsimp only [V_hi]
                rw [Polynomial.degree_eq_natDegree (mul_ne_zero hq_ne hXD_mon.ne_zero),
                  Polynomial.natDegree_mul hq_ne hXD_mon.ne_zero, hq_deg,
                  Polynomial.natDegree_X_pow, Nat.sub_add_cancel hD_le_rem]
              rw [h2]; exact lt_of_lt_of_le h1 (Nat.cast_le.mpr hD_le_rem)
            have hlc_hi : V_hi.leadingCoeff = V₁.leadingCoeff := by
              rw [← hV₁_split]
              exact (Polynomial.leadingCoeff_add_of_degree_lt' hVlo_lt).symm
            have hlc_mul : (V₁ /ₘ Polynomial.X ^ D_star).leadingCoeff *
                ((Polynomial.X : F[X]) ^ D_star).leadingCoeff = V_hi.leadingCoeff :=
              (Polynomial.leadingCoeff_mul _ _).symm
            rw [hXD_mon.leadingCoeff, mul_one, hlc_hi, hV₁_mon.leadingCoeff] at hlc_mul
            exact hlc_mul
          exact ⟨hq_mon, hq_deg⟩
        · have heven : Even ((n - d_b) - d_sqf) := Nat.not_odd_iff_even.mp hodd
          have hQt_lt := wronskianSqrt_degree_lt_of_even hdt_mon hq.1 (by omega) heven
          rw [Polynomial.degree_eq_natDegree hQtne, Nat.cast_lt] at hQt_lt
          have hV₁_lt : V₁.natDegree < K₁_til - 2 * ℓ := by
            have h1 := Polynomial.natDegree_mul (hPpr.1.pow 2).ne_zero hV₁_ne
            rw [← hQt_eq, Polynomial.natDegree_pow, hPdeg] at h1; omega
          refine ⟨V₁ /ₘ Polynomial.X ^ D_star, ?_, rfl⟩
          by_cases hq0 : V₁ /ₘ Polynomial.X ^ D_star = 0
          · simp [hq0]
          · have hD_le_V1 : D_star ≤ V₁.natDegree := by
              by_contra hlt
              have hdeg_lt : V₁.degree < ((Polynomial.X : F[X]) ^ D_star).degree := by
                rw [Polynomial.degree_eq_natDegree hV₁_ne, Polynomial.degree_X_pow, Nat.cast_lt]
                omega
              exact hq0 ((Polynomial.divByMonic_eq_zero_iff hXD_mon).mpr hdeg_lt)
            rw [Set.mem_ofPred_eq, Polynomial.degree_eq_natDegree hq0,
              Polynomial.natDegree_divByMonic V₁ hXD_mon, Polynomial.natDegree_X_pow, Nat.cast_lt]
            omega
      -- Congruence `(P ^ 4 * V₁ ^ 2) * b ≡ h * d_til' [MOD d₀]` ⇒ `V_lo ∈ goodVlo d₀ V_hi`!
      have hd₀_dvd_dt : d₀ ∣ d_til := dvd_mul_left d₀ g_h
      have hcong1 : d₀ ∣ Polynomial.derivative d_til * a - P ^ 4 * V₁ ^ 2 := by
        have h1 := hd₀_dvd_dt.trans (derivative_mul_mod_eq_sq d_til a)
        rw [hQt_eq, mul_pow, ← pow_mul] at h1
        exact h1
      have hcong2 : d₀ ∣ a * b + h := by
        have hd₀_dvd_d : d₀ ∣ d := by
          rw [hd_eq]; exact dvd_mul_of_dvd_right hd₀_dvd_dt _
        exact hd₀_dvd_d.trans ⟨c, by rw [hq.2.2.2.2.1, mul_comm]⟩
      have hcong3 : d₀ ∣ (P ^ 4 * V₁ ^ 2) * b + h * Polynomial.derivative d_til := by
        have hrew : (P ^ 4 * V₁ ^ 2) * b + h * Polynomial.derivative d_til =
            Polynomial.derivative d_til * (a * b + h) -
            (Polynomial.derivative d_til * a - P ^ 4 * V₁ ^ 2) * b := by
          ring
        rw [hrew]
        exact dvd_sub (dvd_mul_of_dvd_right hcong2 _) (dvd_mul_of_dvd_left hcong1 _)
      have hcop_d₀_hdt : IsCoprime d₀ (h * Polynomial.derivative d_til) := by
        have hcop_dt := isCoprime_derivative_of_squarefree hdt_sqf
        have hcop_d₀_dt' : IsCoprime d₀ (Polynomial.derivative d_til) := by
          rw [show d_til = g_h * d₀ from rfl] at hcop_dt
          exact IsCoprime.of_mul_left_right hcop_dt
        exact hd₀_h.mul_right hcop_d₀_dt'
      have hcop_V₁ : IsCoprime (V_hi + V_lo) d₀ := by
        rw [hV₁_split]
        set w := EuclideanDomain.gcd V₁ d₀
        have hw_V₁ : w ∣ V₁ := EuclideanDomain.gcd_dvd_left V₁ d₀
        have hw_d₀ : w ∣ d₀ := EuclideanDomain.gcd_dvd_right V₁ d₀
        have hw_hdt : w ∣ h * Polynomial.derivative d_til := by
          have h1 : w ∣ (P ^ 4 * V₁ ^ 2) * b := by
            have hV2 : w ∣ V₁ ^ 2 := hw_V₁.trans (dvd_pow_self V₁ (by decide : 2 ≠ 0))
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hV2 _) _
          exact (dvd_add_right h1).mp (hw_d₀.trans hcong3)
        have hw_unit : IsUnit w := hcop_d₀_hdt.isUnit_of_dvd' hw_d₀ hw_hdt
        obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp hw_unit
        refine ⟨EuclideanDomain.gcdA V₁ d₀ * u, EuclideanDomain.gcdB V₁ d₀ * u, ?_⟩
        have hab := EuclideanDomain.gcd_eq_gcd_ab V₁ d₀
        linear_combination u * hab.symm + hu
      have hcop_P4V2 : IsCoprime d₀ (P ^ 4 * (V_hi + V_lo) ^ 2) :=
        (hP_cop_d₀.symm.pow_right).mul_right (hcop_V₁.symm.pow_right)
      have hb_mod : d₀ ∣ b - h * Polynomial.derivative d_til *
          polyInvMod d₀ (P ^ 4 * (V_hi + V_lo) ^ 2) := by
        set U : F[X] := P ^ 4 * (V_hi + V_lo) ^ 2
        set invU : F[X] := polyInvMod d₀ U
        set H : F[X] := h * Polynomial.derivative d_til
        have hinv : d₀ ∣ U * invU - 1 := polyInvMod_spec hcop_P4V2
        have h1 : d₀ ∣ U * b + H := by
          dsimp only [U, H]
          rw [hV₁_split]
          exact hcong3
        have hrew : b + H * invU = (U * b + H) * invU - (U * invU - 1) * b := by ring
        rw [CharTwo.sub_eq_add]
        change d₀ ∣ b + H * invU
        rw [hrew]
        exact dvd_sub (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left hinv _)
      have hR_deg : ((h * Polynomial.derivative d_til *
          polyInvMod d₀ (P ^ 4 * (V_hi + V_lo) ^ 2) + Polynomial.X ^ d_b) %ₘ d₀).degree <
          (d_b : WithBot ℕ) := by
        have hdiff_dvd : d₀ ∣ (h * Polynomial.derivative d_til *
            polyInvMod d₀ (P ^ 4 * (V_hi + V_lo) ^ 2) + Polynomial.X ^ d_b) -
            (b + Polynomial.X ^ d_b) := by
          have hrew : (h * Polynomial.derivative d_til *
              polyInvMod d₀ (P ^ 4 * (V_hi + V_lo) ^ 2) + Polynomial.X ^ d_b) -
              (b + Polynomial.X ^ d_b) =
              -(b - h * Polynomial.derivative d_til *
                polyInvMod d₀ (P ^ 4 * (V_hi + V_lo) ^ 2)) := by ring
          rw [hrew]; exact dvd_neg.mpr hb_mod
        have hmod_eq : (h * Polynomial.derivative d_til *
            polyInvMod d₀ (P ^ 4 * (V_hi + V_lo) ^ 2) + Polynomial.X ^ d_b) %ₘ d₀ =
            (b + Polynomial.X ^ d_b) %ₘ d₀ := by
          have h0 := (Polynomial.modByMonic_eq_zero_iff_dvd hd₀.1).mpr hdiff_dvd
          rw [Polynomial.sub_modByMonic] at h0
          exact sub_eq_zero.mp h0
        have hbX_deg : (b + Polynomial.X ^ d_b).degree < (d_b : WithBot ℕ) := by
          rw [← CharTwo.sub_eq_add]
          have hdeg_b : b.degree = (d_b : WithBot ℕ) := by
            rw [Polynomial.degree_eq_natDegree hq.2.1.1.ne_zero, hq.2.1.2]
          have hdeg_X : (Polynomial.X ^ d_b : F[X]).degree = (d_b : WithBot ℕ) :=
            Polynomial.degree_X_pow d_b
          rw [← hdeg_b]
          exact Polynomial.degree_sub_lt_left (hdeg_b.trans hdeg_X.symm) hq.2.1.1.ne_zero
            (by rw [hq.2.1.1.leadingCoeff, (Polynomial.monic_X_pow d_b).leadingCoeff])
        have hbX_lt_d₀ : (b + Polynomial.X ^ d_b).degree < d₀.degree := by
          rw [Polynomial.degree_eq_natDegree hd₀.1.ne_zero, hd₀.2]
          exact lt_of_lt_of_le hbX_deg (Nat.cast_le.mpr (le_of_lt hd'_gt_db))
        rw [hmod_eq, (Polynomial.modByMonic_eq_self_iff hd₀.1).mpr hbX_lt_d₀]
        exact hbX_deg
      refine Set.mem_iUnion₂.mpr ⟨((g_d, d₀), (V_hi, V_lo)), ?_, ?_⟩
      · refine Finset.mem_biUnion.mpr ⟨((g_d, d₀), V_hi), ?_, ?_⟩
        · exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr
            ⟨(monicOfDegree_finite _).mem_toFinset.mpr hgd,
             Finset.mem_filter.mpr ⟨(monicOfDegree_finite _).mem_toFinset.mpr hd₀,
               hdt_sqf, hd₀_h, hP_cop_d₀⟩⟩, hVhi_mem⟩
        · exact Finset.mem_map.mpr ⟨V_lo, Finset.mem_filter.mpr ⟨hVlo_mem, hcop_V₁, hR_deg⟩, rfl⟩
      · refine ⟨⟨hq, hcopP, hfac.symm ▸ hQne, hfac.symm ▸ hP2, g_d, d₀, hgd, hd₀,
          hdt_sqf, hd₀_h, hd_eq⟩, hd_eq, ?_⟩
        rw [hV₁_split]; exact hQt_eq
  -- Bound each fiber `fibT ((g_d, d₀), (V_hi, V_lo))` by `|F| ^ ((n - d_b) - K₁_til) * |F| ^ h.natDegree`.
  have hfibT_le : ∀ t ∈ IdxTuple,
      Set.ncard (fibT t) ≤ Fintype.card F ^ ((n - d_b) - K₁_til) * Fintype.card F ^ h.natDegree := by
    rintro ⟨⟨g_d, d₀⟩, ⟨V_hi, V_lo⟩⟩ ht
    obtain ⟨p, hp, hmap⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨vl, _, hpeq⟩ := Finset.mem_map.mp hmap
    have hp1 : p.1 = (g_d, d₀) := (Prod.mk.inj hpeq).1
    have hp2 : p.2 = V_hi := (Prod.mk.inj (Prod.mk.inj hpeq).2).1
    have hgd : g_d ∈ monicOfDegree F s_d := by
      have h1 := (Finset.mem_product.mp (Finset.mem_product.mp hp).1).1
      rw [hp1] at h1; exact (monicOfDegree_finite _).mem_toFinset.mp h1
    have hd₀_flt : d₀ ∈ D0Fin := by
      have h1 := (Finset.mem_product.mp (Finset.mem_product.mp hp).1).2
      rw [hp1] at h1; exact h1
    obtain ⟨hd₀_m, hdt_sqf, _, _⟩ := Finset.mem_filter.mp hd₀_flt
    have hd₀ : d₀ ∈ monicOfDegree F d' := (monicOfDegree_finite _).mem_toFinset.mp hd₀_m
    set d_til : F[X] := g_h * d₀
    have hdt_mon : d_til ∈ monicOfDegree F d_sqf := by
      refine ⟨hgh_mon.mul hd₀.1, ?_⟩
      rw [Polynomial.natDegree_mul hgh_mon.ne_zero hd₀.1.ne_zero, hd₀.2]; omega
    set d : F[X] := g_d ^ 2 * d_til
    have hd : d ∈ monicOfDegree F d_d := by
      refine ⟨(hgd.1.pow 2).mul hdt_mon.1, ?_⟩
      rw [Polynomial.natDegree_mul (hgd.1.pow 2).ne_zero hdt_mon.1.ne_zero,
        Polynomial.natDegree_pow, hgd.2, hdt_mon.2]; omega
    let Aset : Set F[X] := {a ∈ monicOfDegree F (n - d_b) |
      wronskianSqrt d_til a = P ^ 2 * (V_hi + V_lo)}
    have hAfin : Aset.Finite := (monicOfDegree_finite _).subset fun _ h ↦ h.1
    let Afin := hAfin.toFinset
    have hA_card : Afin.card ≤ Fintype.card F ^ ((n - d_b) - K₁_til) := by
      rw [← Set.ncard_coe_finset, hAfin.coe_toFinset]
      by_cases hAne : Aset.Nonempty
      · obtain ⟨a₀, ha₀, hQ₀⟩ := hAne
        rcases Nat.even_or_odd ((n - d_b) - d_sqf) with heven | hodd
        · have hQdeg := wronskianSqrt_degree_lt_of_even hdt_mon ha₀ (by omega) heven
          rw [hQ₀] at hQdeg
          have hf := ncard_fiber_wronskianSqrt_even (F := F) hdt_mon hdt_sqf (by omega) heven hQdeg
          rw [Nat.card_eq_fintype_card] at hf
          have hexp : (n - d_b - d_sqf) / 2 = (n - d_b) - K₁_til := by
            obtain ⟨r, hr⟩ := heven; omega
          rw [hf, hexp]
        · have hQmon := wronskianSqrt_mem_monicOfDegree_of_odd hdt_mon ha₀ (by omega) hodd
          rw [hQ₀] at hQmon
          have hf := ncard_fiber_wronskianSqrt_odd (F := F) hdt_mon hdt_sqf (by omega) hodd hQmon
          rw [Nat.card_eq_fintype_card] at hf
          have hexp : (n - d_b - d_sqf + 1) / 2 = (n - d_b) - K₁_til := by
            obtain ⟨r, hr⟩ := hodd; omega
          rw [hf, hexp]
      · rw [Set.not_nonempty_iff_eq_empty.mp hAne, Set.ncard_empty]; exact Nat.zero_le _
    let fibA (a : F[X]) : Set (F[X] × F[X] × F[X] × F[X]) :=
      {x ∈ fibT ((g_d, d₀), (V_hi, V_lo)) | x.1 = a}
    have hcovA : fibT ((g_d, d₀), (V_hi, V_lo)) ⊆ ⋃ a ∈ (Afin : Set F[X]), fibA a := by
      rintro x ⟨hx, hd_eq, hQt⟩
      exact Set.mem_iUnion₂.mpr ⟨x.1, hAfin.mem_toFinset.mpr ⟨hx.1.1, hQt⟩, ⟨hx, hd_eq, hQt⟩, rfl⟩
    have hffA : ∀ a ∈ Afin, (fibA a).Finite :=
      fun _ _ ↦ (sum3Quads_finite h n d_b d_d).subset fun _ hx ↦ hx.1.1.1
    have hUfinA : (⋃ a ∈ (Afin : Set F[X]), fibA a).Finite := Afin.finite_toSet.biUnion hffA
    calc Set.ncard (fibT ((g_d, d₀), (V_hi, V_lo)))
        ≤ Set.ncard (⋃ a ∈ (Afin : Set F[X]), fibA a) := Set.ncard_le_ncard hcovA hUfinA
      _ ≤ ∑ a ∈ Afin, Set.ncard (fibA a) := ncard_biUnion_finset_le' Afin fibA hffA
      _ ≤ ∑ _a ∈ Afin, Fintype.card F ^ h.natDegree := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          let Sbc : Set (F[X] × F[X]) := {bc | (a, bc.1, bc.2, d) ∈ sum3Quads F h n d_b d_d}
          have hSbc_fin : Sbc.Finite :=
            ((monicOfDegree_finite _).prod (monicOfDegree_finite _)).subset
              fun bc hbc ↦ ⟨hbc.2.1, hbc.2.2.1⟩
          have hmaps : Set.MapsTo (fun x : F[X] × F[X] × F[X] × F[X] ↦ (x.2.1, x.2.2.1))
              (fibA a) Sbc := by
            rintro ⟨a', b, c, d'⟩ ⟨⟨hx, hd', _⟩, ha'⟩
            have hae : a' = a := ha'; have hde : d' = d := hd'
            change (a, b, c, d) ∈ sum3Quads F h n d_b d_d
            rw [← hae, ← hde]
            exact hx.1
          have hinj : Set.InjOn (fun x : F[X] × F[X] × F[X] × F[X] ↦ (x.2.1, x.2.2.1))
              (fibA a) := by
            rintro ⟨a₁, b₁, c₁, d₁⟩ ⟨⟨_, hd₁, _⟩, ha₁⟩ ⟨a₂, b₂, c₂, d₂⟩ ⟨⟨_, hd₂, _⟩, ha₂⟩ he
            have hbe := congrArg Prod.fst he; have hce := congrArg Prod.snd he
            have hae := ha₁.trans ha₂.symm; have hde := hd₁.trans hd₂.symm
            subst hae; subst hbe; subst hce; subst hde; rfl
          exact (Set.ncard_le_ncard_of_injOn _ hmaps hinj hSbc_fin).trans
            (ncard_sum3_fixed_ad_le hh hbd hd)
      _ = Afin.card * Fintype.card F ^ h.natDegree := by simp
      _ ≤ Fintype.card F ^ ((n - d_b) - K₁_til) * Fintype.card F ^ h.natDegree :=
          Nat.mul_le_mul_right _ hA_card
  have hffT : ∀ t ∈ IdxTuple, (fibT t).Finite :=
    fun _ _ ↦ (sum3Quads_finite h n d_b d_d).subset fun _ hx ↦ hx.1.1
  have hUfinT : (⋃ t ∈ (IdxTuple : Set _), fibT t).Finite := IdxTuple.finite_toSet.biUnion hffT
  have hIdx_card : IdxTuple.card ≤ Fintype.card F ^ s_d *
      ∑ d₀ ∈ D0Fin, ∑ V_hi ∈ VhiFin, (goodVlo d₀ V_hi).card := by
    have hGd : GdFin.card = Fintype.card F ^ s_d := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_monicOfDegree,
        Nat.card_eq_fintype_card]
    calc IdxTuple.card
        ≤ ∑ p ∈ (GdFin ×ˢ D0Fin) ×ˢ VhiFin,
            ((goodVlo p.1.2 p.2).map _).card := Finset.card_biUnion_le
      _ = ∑ p ∈ (GdFin ×ˢ D0Fin) ×ˢ VhiFin, (goodVlo p.1.2 p.2).card := by
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.card_map _
      _ = ∑ gd ∈ GdFin ×ˢ D0Fin, ∑ V_hi ∈ VhiFin, (goodVlo gd.2 V_hi).card := Finset.sum_product ..
      _ = ∑ _g_d ∈ GdFin, ∑ d₀ ∈ D0Fin, ∑ V_hi ∈ VhiFin, (goodVlo d₀ V_hi).card :=
          Finset.sum_product ..
      _ = Fintype.card F ^ s_d * ∑ d₀ ∈ D0Fin, ∑ V_hi ∈ VhiFin, (goodVlo d₀ V_hi).card := by
          rw [Finset.sum_const, smul_eq_mul, hGd]
  calc Set.ncard Target
      ≤ Set.ncard (⋃ t ∈ (IdxTuple : Set _), fibT t) := Set.ncard_le_ncard hcovT hUfinT
    _ ≤ ∑ t ∈ IdxTuple, Set.ncard (fibT t) := ncard_biUnion_finset_le' IdxTuple fibT hffT
    _ ≤ ∑ _t ∈ IdxTuple,
          Fintype.card F ^ ((n - d_b) - K₁_til) * Fintype.card F ^ h.natDegree :=
        Finset.sum_le_sum hfibT_le
    _ = IdxTuple.card * (Fintype.card F ^ ((n - d_b) - K₁_til) * Fintype.card F ^ h.natDegree) := by
        simp
    _ ≤ (Fintype.card F ^ s_d * ∑ d₀ ∈ D0Fin, ∑ V_hi ∈ VhiFin, (goodVlo d₀ V_hi).card) *
          (Fintype.card F ^ ((n - d_b) - K₁_til) * Fintype.card F ^ h.natDegree) :=
        Nat.mul_le_mul_right _ hIdx_card
    _ = Fintype.card F ^ (h.natDegree + s_d + ((n - d_b) - K₁_til)) *
          ∑ d₀ ∈ D0Fin, ∑ V_hi ∈ VhiFin, (goodVlo d₀ V_hi).card := by
        rw [pow_add, pow_add]; ring

/-- Steps 2–4 of Bound VII for a fixed `(P, s_d, g_h)`: additive-character completion,
3-regime split via `hAS`, and exponent assembly. -/
private lemma boundVII_per_Psg_le {a : ℕ} (hcard : Fintype.card F = 2 ^ a)
    (hAS : ASVandermondeBound F a)
    {h : F[X]} (hh : h ≠ 0) {n d_b d_d ℓ r_d_cut D_star : ℕ}
    (hbd : d_b ≤ d_d) (hsum : d_b + d_d ≤ n)
    (hD_pos : 1 ≤ D_star)
    (hD_hi : D_star + r_d_cut / 2 + 2 * ℓ ≤ (n - d_b + d_d) / 2)
    (hD_lt_d : D_star + r_d_cut + h.natDegree < d_d)
    (hdb_lt_d : d_b + r_d_cut + h.natDegree < d_d)
    {P : F[X]} (hP : P ∈ primesOfDegCoprime F h ℓ)
    {s_d : ℕ} (hs_d : 2 * s_d < r_d_cut)
    {g_h : F[X]} (hg_h : g_h ∈ monicDivisorsFinset h) :
    (Set.ncard {x ∈ sum3Quads F h n d_b d_d |
      IsCoprime P (x.2.1 * x.2.2.2) ∧ wronskianSqrt x.2.2.2 x.1 ≠ 0 ∧
      P ^ 2 ∣ wronskianSqrt x.2.2.2 x.1 ∧
      ∃ g_d d₀ : F[X], g_d ∈ monicOfDegree F s_d ∧
        d₀ ∈ monicOfDegree F (d_d - 2 * s_d - g_h.natDegree) ∧
        Squarefree (g_h * d₀) ∧ IsCoprime d₀ h ∧
        x.2.2.2 = g_d ^ 2 * (g_h * d₀)} : ℝ) ≤
      (Fintype.card F : ℝ) ^ h.natDegree *
        ((Fintype.card F : ℝ) ^ (n + s_d - 2 * ℓ) +
         ((d_d : ℝ) + 1) * (Fintype.card F : ℝ) ^ (n + D_star + s_d - d_b - 2 * ℓ) +
         ((D_star : ℝ) + 1) * (betaTwo ((d_d : ℝ) / (D_star : ℝ))) ^ D_star *
           (Fintype.card F : ℝ) ^ ((((n + d_d - d_b : ℕ) : ℝ) - 2 * (ℓ : ℝ) -
             (D_star : ℝ) / 2 + 1 / 2))) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hqpos : (0 : ℝ) < q := by simp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  have hq1 : (1 : ℝ) ≤ q := by simp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  obtain ⟨_, hgh_dvd⟩ := (mem_monicDivisorsFinset hh).mp hg_h
  have hgh_deg : g_h.natDegree ≤ h.natDegree := Polynomial.natDegree_le_of_dvd hgh_dvd hh
  set K₁ : ℕ := (n - d_b + d_d) / 2
  set d' : ℕ := d_d - 2 * s_d - g_h.natDegree
  have hd'_gt_D : D_star < d' := by omega
  have hd'_gt_db : d_b < d' := by omega
  have hd'_le_dd : d' ≤ d_d := by omega
  set d_sqf : ℕ := d_d - 2 * s_d
  set K₁_til : ℕ := ((n - d_b) + d_sqf) / 2
  have hK₁_til_eq : K₁_til = K₁ - s_d := by omega
  have hD_le_rem : D_star ≤ K₁_til - 2 * ℓ := by omega
  let D0Fin : Finset F[X] :=
    (monicOfDegree_finite (F := F) d').toFinset.filter
      (fun d₀ ↦ Squarefree (g_h * d₀) ∧ IsCoprime d₀ h ∧ IsCoprime P d₀)
  let VloFin : Finset F[X] := (finite_degree_lt (F := F) D_star).toFinset
  let Rfin : Finset F[X] := (finite_degree_lt (F := F) (d' - d_b)).toFinset
  let goodVlo (d₀ V_hi : F[X]) : Finset F[X] :=
    VloFin.filter fun V_lo ↦
      IsCoprime (V_hi + V_lo) d₀ ∧
      ((h * Polynomial.derivative (g_h * d₀) *
          polyInvMod d₀ (P ^ 4 * (V_hi + V_lo) ^ 2) + Polynomial.X ^ d_b) %ₘ d₀).degree <
        (d_b : WithBot ℕ)
  let Target := {x ∈ sum3Quads F h n d_b d_d |
    IsCoprime P (x.2.1 * x.2.2.2) ∧ wronskianSqrt x.2.2.2 x.1 ≠ 0 ∧
    P ^ 2 ∣ wronskianSqrt x.2.2.2 x.1 ∧
    ∃ g_d d₀ : F[X], g_d ∈ monicOfDegree F s_d ∧
      d₀ ∈ monicOfDegree F d' ∧ Squarefree (g_h * d₀) ∧ IsCoprime d₀ h ∧
      x.2.2.2 = g_d ^ 2 * (g_h * d₀)}
  obtain ⟨VhiFin, hVhi_card, hnat_step1⟩ :=
    boundVII_per_Psg_step1 hh hbd hsum hD_pos hD_hi hD_lt_d hdb_lt_d hP hs_d hg_h
  have hTarget_step1 : (Set.ncard Target : ℝ) ≤
      q ^ (h.natDegree + s_d + ((n - d_b) - K₁_til)) *
        ∑ d₀ ∈ D0Fin, ∑ V_hi ∈ VhiFin, ((goodVlo d₀ V_hi).card : ℝ) := by
    simp only [q]
    exact_mod_cast hnat_step1
  -- Step 2: Express `(goodVlo d₀ V_hi).card` via additive-character completion (`sum_psi2_resMod_degreeLT`)!
  have hgoodVlo_le : ∀ d₀ ∈ D0Fin, ∀ V_hi ∈ VhiFin,
        ((goodVlo d₀ V_hi).card : ℝ) ≤
          (q ^ (d' - d_b))⁻¹ *
            ∑ r ∈ Rfin,
              |((∑ V_lo ∈ VloFin.filter (fun V_lo ↦ IsCoprime (V_hi + V_lo) d₀),
                  psi2 a (resMod d₀ (r * (h * Polynomial.derivative (g_h * d₀)) *
                    polyInvMod d₀ (P ^ 4 * (V_hi + V_lo) ^ 2))) : ℤ) : ℝ)| := by
      intro d₀ hd₀_flt V_hi _
      have hd₀ : d₀ ∈ monicOfDegree F d' :=
        (monicOfDegree_finite _).mem_toFinset.mp (Finset.mem_filter.mp hd₀_flt).1
      have hcard_nat : Nat.card F = 2 ^ a := by rwa [Nat.card_eq_fintype_card]
      let Vcop := VloFin.filter (fun V_lo ↦ IsCoprime (V_hi + V_lo) d₀)
      let Rfn (V_lo : F[X]) : F[X] :=
        (h * Polynomial.derivative (g_h * d₀) *
          polyInvMod d₀ (P ^ 4 * (V_hi + V_lo) ^ 2) + Polynomial.X ^ d_b) %ₘ d₀
      -- Exact character sum equality in `ℤ`!
      have hint_eq : ((goodVlo d₀ V_hi).card : ℤ) * ((Fintype.card F ^ (d' - d_b) : ℕ) : ℤ) =
          ∑ r ∈ Rfin, psi2 a (resMod d₀ (r * Polynomial.X ^ d_b)) *
            ∑ V_lo ∈ Vcop, psi2 a (resMod d₀ (r * (h * Polynomial.derivative (g_h * d₀)) *
              polyInvMod d₀ (P ^ 4 * (V_hi + V_lo) ^ 2))) := by
        have hlhs : ((goodVlo d₀ V_hi).card : ℤ) * ((Fintype.card F ^ (d' - d_b) : ℕ) : ℤ) =
            ∑ V_lo ∈ Vcop,
              if (Rfn V_lo).degree < (d_b : WithBot ℕ) then
                ((Fintype.card F ^ (d' - d_b) : ℕ) : ℤ) else 0 := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          congr 2
          apply congrArg Finset.card
          ext V_lo
          simp only [goodVlo, Vcop, Rfn, Finset.mem_filter]
          tauto
        rw [hlhs]
        have hinner : ∀ V_lo ∈ Vcop,
            (if (Rfn V_lo).degree < (d_b : WithBot ℕ) then
              ((Fintype.card F ^ (d' - d_b) : ℕ) : ℤ) else 0) =
            ∑ r ∈ Rfin, psi2 a (resMod d₀ (r * Polynomial.X ^ d_b)) *
              psi2 a (resMod d₀ (r * (h * Polynomial.derivative (g_h * d₀)) *
                polyInvMod d₀ (P ^ 4 * (V_hi + V_lo) ^ 2))) := by
          intro V_lo _
          have hRlt : (Rfn V_lo).degree < (d' : WithBot ℕ) := by
            have h1 := Polynomial.degree_modByMonic_lt
              (h * Polynomial.derivative (g_h * d₀) *
                polyInvMod d₀ (P ^ 4 * (V_hi + V_lo) ^ 2) + Polynomial.X ^ d_b) hd₀.1
            rw [Polynomial.degree_eq_natDegree hd₀.1.ne_zero, hd₀.2] at h1
            exact h1
          rw [← sum_psi2_resMod_degreeLT hcard hd₀ hd'_gt_db hRlt]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hcongr : resMod d₀ (r * Rfn V_lo) =
              resMod d₀ (r * Polynomial.X ^ d_b) +
              resMod d₀ (r * (h * Polynomial.derivative (g_h * d₀)) *
                polyInvMod d₀ (P ^ 4 * (V_hi + V_lo) ^ 2)) := by
            rw [← resMod_add]
            refine resMod_congr hd₀.1 ?_
            have hmod_dvd : d₀ ∣ Rfn V_lo - (h * Polynomial.derivative (g_h * d₀) *
                polyInvMod d₀ (P ^ 4 * (V_hi + V_lo) ^ 2) + Polynomial.X ^ d_b) := by
              set A_pol := h * Polynomial.derivative (g_h * d₀) *
                polyInvMod d₀ (P ^ 4 * (V_hi + V_lo) ^ 2) + Polynomial.X ^ d_b
              have hdiv := Polynomial.modByMonic_add_div A_pol d₀
              refine ⟨-(A_pol /ₘ d₀), ?_⟩
              dsimp only [Rfn]
              linear_combination hdiv
            have hrew : r * Rfn V_lo - (r * Polynomial.X ^ d_b +
                r * (h * Polynomial.derivative (g_h * d₀)) *
                  polyInvMod d₀ (P ^ 4 * (V_hi + V_lo) ^ 2)) =
                r * (Rfn V_lo - (h * Polynomial.derivative (g_h * d₀) *
                  polyInvMod d₀ (P ^ 4 * (V_hi + V_lo) ^ 2) + Polynomial.X ^ d_b)) := by ring
            rw [hrew]; exact dvd_mul_of_dvd_right hmod_dvd r
          rw [hcongr, psi2_add a _ _ (pow_two_pow_eq_self_of_card hcard_nat _)
            (pow_two_pow_eq_self_of_card hcard_nat _)]
        rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ (Finset.mul_sum ..).symm
      -- Cast to `ℝ`, take triangle inequality, and divide by `q ^ (d' - d_b)`.
      have hreal_eq : ((goodVlo d₀ V_hi).card : ℝ) * q ^ (d' - d_b) =
          ∑ r ∈ Rfin, (psi2 a (resMod d₀ (r * Polynomial.X ^ d_b)) : ℝ) *
            ((∑ V_lo ∈ Vcop, psi2 a (resMod d₀ (r * (h * Polynomial.derivative (g_h * d₀)) *
              polyInvMod d₀ (P ^ 4 * (V_hi + V_lo) ^ 2))) : ℤ) : ℝ) := by
        have h1 : (((goodVlo d₀ V_hi).card : ℤ) * ((Fintype.card F ^ (d' - d_b) : ℕ) : ℤ) : ℝ) =
            ((∑ r ∈ Rfin, psi2 a (resMod d₀ (r * Polynomial.X ^ d_b)) *
              ∑ V_lo ∈ Vcop, psi2 a (resMod d₀ (r * (h * Polynomial.derivative (g_h * d₀)) *
                polyInvMod d₀ (P ^ 4 * (V_hi + V_lo) ^ 2))) : ℤ) : ℝ) := by
          exact_mod_cast hint_eq
        simpa [q] using h1
      have htri : ((goodVlo d₀ V_hi).card : ℝ) * q ^ (d' - d_b) ≤
          ∑ r ∈ Rfin,
            |((∑ V_lo ∈ Vcop, psi2 a (resMod d₀ (r * (h * Polynomial.derivative (g_h * d₀)) *
              polyInvMod d₀ (P ^ 4 * (V_hi + V_lo) ^ 2))) : ℤ) : ℝ)| := by
        calc ((goodVlo d₀ V_hi).card : ℝ) * q ^ (d' - d_b)
            ≤ |((goodVlo d₀ V_hi).card : ℝ) * q ^ (d' - d_b)| := le_abs_self _
          _ = |∑ r ∈ Rfin, (psi2 a (resMod d₀ (r * Polynomial.X ^ d_b)) : ℝ) *
                ((∑ V_lo ∈ Vcop, psi2 a (resMod d₀ (r * (h * Polynomial.derivative (g_h * d₀)) *
                  polyInvMod d₀ (P ^ 4 * (V_hi + V_lo) ^ 2))) : ℤ) : ℝ)| := by rw [hreal_eq]
          _ ≤ ∑ r ∈ Rfin, |(psi2 a (resMod d₀ (r * Polynomial.X ^ d_b)) : ℝ) *
                ((∑ V_lo ∈ Vcop, psi2 a (resMod d₀ (r * (h * Polynomial.derivative (g_h * d₀)) *
                  polyInvMod d₀ (P ^ 4 * (V_hi + V_lo) ^ 2))) : ℤ) : ℝ)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ r ∈ Rfin, |((∑ V_lo ∈ Vcop, psi2 a (resMod d₀ (r * (h * Polynomial.derivative (g_h * d₀)) *
                polyInvMod d₀ (P ^ 4 * (V_hi + V_lo) ^ 2))) : ℤ) : ℝ)| := by
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [abs_mul]
              have habs1 : |(psi2 a (resMod d₀ (r * Polynomial.X ^ d_b)) : ℝ)| = 1 := by
                unfold psi2; split_ifs <;> norm_num
              rw [habs1, one_mul]
      have hqpow_pos : (0 : ℝ) < q ^ (d' - d_b) := pow_pos hqpos _
      rw [inv_mul_eq_div, le_div_iff₀' hqpow_pos, mul_comm]
      exact htri
  -- Step 3: Sum Step 2 over `d₀ ∈ D0Fin`, `V_hi ∈ VhiFin`, and `r ∈ Rfin`, splitting `r` into 3 regimes!
  let innerAbs (d₀ V_hi r : F[X]) : ℝ :=
    |((∑ V_lo ∈ VloFin.filter (fun V_lo ↦ IsCoprime (V_hi + V_lo) d₀),
        psi2 a (resMod d₀ (r * (h * Polynomial.derivative (g_h * d₀)) *
          polyInvMod d₀ (P ^ 4 * (V_hi + V_lo) ^ 2))) : ℤ) : ℝ)|
  have htriv_inner : ∀ d₀ V_hi r, innerAbs d₀ V_hi r ≤ q ^ D_star := by
    intro d₀ V_hi r
    dsimp only [innerAbs]
    rw [Int.cast_sum]
    calc |∑ V_lo ∈ VloFin.filter (fun V_lo ↦ IsCoprime (V_hi + V_lo) d₀),
            (psi2 a (resMod d₀ (r * (h * Polynomial.derivative (g_h * d₀)) *
              polyInvMod d₀ (P ^ 4 * (V_hi + V_lo) ^ 2))) : ℝ)|
        ≤ ∑ V_lo ∈ VloFin.filter (fun V_lo ↦ IsCoprime (V_hi + V_lo) d₀),
            |(psi2 a (resMod d₀ (r * (h * Polynomial.derivative (g_h * d₀)) *
              polyInvMod d₀ (P ^ 4 * (V_hi + V_lo) ^ 2))) : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ((VloFin.filter (fun V_lo ↦ IsCoprime (V_hi + V_lo) d₀)).card : ℝ) := by
          have h1 : ∀ V_lo ∈ VloFin.filter (fun V_lo ↦ IsCoprime (V_hi + V_lo) d₀),
              |(psi2 a (resMod d₀ (r * (h * Polynomial.derivative (g_h * d₀)) *
                polyInvMod d₀ (P ^ 4 * (V_hi + V_lo) ^ 2))) : ℝ)| = 1 := fun _ _ ↦ by
            unfold psi2; split_ifs <;> norm_num
          rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ (VloFin.card : ℝ) := by exact_mod_cast Finset.card_filter_le ..
      _ = q ^ D_star := by
          simp only [q]
          have hc : VloFin.card = Fintype.card F ^ D_star := by
            rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_degree_lt,
              Nat.card_eq_fintype_card]
          exact_mod_cast hc
  -- Split `∑ d₀ ∈ D0Fin, ∑ V_hi ∈ VhiFin, ∑ r ∈ Rfin, innerAbs d₀ V_hi r` into:
  --   (1) `r = 0`
  --   (2) `r ≠ 0 ∧ d' - D_star ≤ (gcd d₀ r).natDegree`
  --   (3) `r ≠ 0 ∧ (gcd d₀ r).natDegree < d' - D_star` (bounded by `hAS`!)
  have hD0_card : (D0Fin.card : ℝ) ≤ q ^ d' := by
    simp only [q]
    have h1 : D0Fin.card ≤ Fintype.card F ^ d' := by
      calc D0Fin.card ≤ (monicOfDegree_finite (F := F) d').toFinset.card := Finset.card_filter_le ..
        _ = Fintype.card F ^ d' := by
            rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_monicOfDegree,
              Nat.card_eq_fintype_card]
    exact_mod_cast h1
  have hRfin_card : (Rfin.card : ℝ) = q ^ (d' - d_b) := by
    simp only [q]
    have h1 : Rfin.card = Fintype.card F ^ (d' - d_b) := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_degree_lt,
        Nat.card_eq_fintype_card]
    exact_mod_cast h1
  have hVhi_cardR : (VhiFin.card : ℝ) = q ^ (K₁_til - 2 * ℓ - D_star) := by
    simp only [q]; exact_mod_cast hVhi_card
  -- Bound the triple sum `∑ d₀ ∈ D0Fin, ∑ V_hi ∈ VhiFin, ∑ r ∈ Rfin, innerAbs d₀ V_hi r`.
  have htriple :
      ∑ d₀ ∈ D0Fin, ∑ V_hi ∈ VhiFin, ∑ r ∈ Rfin, innerAbs d₀ V_hi r ≤
        (VhiFin.card : ℝ) *
          (q ^ d' * q ^ D_star +
           ((d_d : ℝ) + 1) * q ^ (d' - d_b + D_star) * q ^ D_star +
           q ^ d' * q ^ (d' - d_b) *
             (((D_star : ℝ) + 1) * (betaTwo ((d_d : ℝ) / (D_star : ℝ))) ^ D_star *
               q ^ (((D_star : ℝ) + 1) / 2))) := by
    -- For each fixed `V_hi ∈ VhiFin`, bound `∑ d₀ ∈ D0Fin, ∑ r ∈ Rfin, innerAbs d₀ V_hi r`.
    have hperVhi : ∀ V_hi ∈ VhiFin,
        ∑ d₀ ∈ D0Fin, ∑ r ∈ Rfin, innerAbs d₀ V_hi r ≤
          q ^ d' * q ^ D_star +
          ((d_d : ℝ) + 1) * q ^ (d' - d_b + D_star) * q ^ D_star +
          q ^ d' * q ^ (d' - d_b) *
            (((D_star : ℝ) + 1) * (betaTwo ((d_d : ℝ) / (D_star : ℝ))) ^ D_star *
              q ^ (((D_star : ℝ) + 1) / 2)) := by
      intro V_hi _
      let DR := D0Fin ×ˢ Rfin
      let DR0 := DR.filter (fun p ↦ p.2 = 0)
      let DRdeg := DR.filter (fun p ↦ p.2 ≠ 0 ∧ d' - D_star ≤ (EuclideanDomain.gcd p.1 p.2).natDegree)
      let DRgood := DR.filter (fun p ↦ p.2 ≠ 0 ∧ (EuclideanDomain.gcd p.1 p.2).natDegree < d' - D_star)
      have hpartR : ∑ p ∈ DR, innerAbs p.1 V_hi p.2 ≤
          (∑ p ∈ DR0, innerAbs p.1 V_hi p.2) +
          (∑ p ∈ DRdeg, innerAbs p.1 V_hi p.2) +
          (∑ p ∈ DRgood, innerAbs p.1 V_hi p.2) := by
        have hsub : DR ⊆ (DR0 ∪ DRdeg) ∪ DRgood := by
          intro p hp
          simp only [DR0, DRdeg, DRgood, Finset.mem_union, Finset.mem_filter]
          by_cases hr0 : p.2 = 0
          · exact Or.inl (Or.inl ⟨hp, hr0⟩)
          · by_cases hdeg : d' - D_star ≤ (EuclideanDomain.gcd p.1 p.2).natDegree
            · exact Or.inl (Or.inr ⟨hp, hr0, hdeg⟩)
            · exact Or.inr ⟨hp, hr0, Nat.lt_of_not_le hdeg⟩
        have hnonneg : ∀ p : F[X] × F[X], 0 ≤ innerAbs p.1 V_hi p.2 := fun _ ↦ abs_nonneg _
        have hunion_le : ∀ s t : Finset (F[X] × F[X]),
            ∑ p ∈ s ∪ t, innerAbs p.1 V_hi p.2 ≤
              (∑ p ∈ s, innerAbs p.1 V_hi p.2) + ∑ p ∈ t, innerAbs p.1 V_hi p.2 := fun s t ↦ by
          have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := fun p ↦ innerAbs p.1 V_hi p.2)
          have hi : 0 ≤ ∑ p ∈ s ∩ t, innerAbs p.1 V_hi p.2 :=
            Finset.sum_nonneg fun p _ ↦ hnonneg p
          linarith
        calc ∑ p ∈ DR, innerAbs p.1 V_hi p.2
            ≤ ∑ p ∈ (DR0 ∪ DRdeg) ∪ DRgood, innerAbs p.1 V_hi p.2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ hnonneg p
          _ ≤ (∑ p ∈ DR0 ∪ DRdeg, innerAbs p.1 V_hi p.2) + ∑ p ∈ DRgood, innerAbs p.1 V_hi p.2 :=
              hunion_le _ _
          _ ≤ (∑ p ∈ DR0, innerAbs p.1 V_hi p.2) + (∑ p ∈ DRdeg, innerAbs p.1 V_hi p.2) +
                ∑ p ∈ DRgood, innerAbs p.1 V_hi p.2 :=
              add_le_add (hunion_le _ _) le_rfl
      -- Bound `DR0`:
      have hDR0 : ∑ p ∈ DR0, innerAbs p.1 V_hi p.2 ≤ q ^ d' * q ^ D_star := by
        have hcard0 : (DR0.card : ℝ) ≤ q ^ d' := by
          have hle : DR0.card ≤ D0Fin.card := by
            have hmaps : ∀ p ∈ DR0, p.1 ∈ D0Fin :=
              fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
            have hinj : ∀ p₁ ∈ DR0, ∀ p₂ ∈ DR0, p₁.1 = p₂.1 → p₁ = p₂ := by
              intro p₁ h1 p₂ h2 he
              exact Prod.ext he ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
            exact Finset.card_le_card_of_injOn Prod.fst hmaps hinj
          exact (by exact_mod_cast hle : (DR0.card : ℝ) ≤ (D0Fin.card : ℝ)).trans hD0_card
        calc ∑ p ∈ DR0, innerAbs p.1 V_hi p.2
            ≤ ∑ _p ∈ DR0, q ^ D_star := Finset.sum_le_sum fun p _ ↦ htriv_inner p.1 V_hi p.2
          _ = (DR0.card : ℝ) * q ^ D_star := by simp
          _ ≤ q ^ d' * q ^ D_star := mul_le_mul_of_nonneg_right hcard0 (by positivity)
      -- Bound `DRdeg`:
      have hDRdeg : ∑ p ∈ DRdeg, innerAbs p.1 V_hi p.2 ≤
          ((d_d : ℝ) + 1) * q ^ (d' - d_b + D_star) * q ^ D_star := by
        have hcard_deg : (DRdeg.card : ℝ) ≤ ((d_d : ℝ) + 1) * q ^ (d' - d_b + D_star) := by
          have hsub_deg : (DRdeg : Set (F[X] × F[X])) ⊆
              {p | p.1 ∈ monicOfDegree F d' ∧ p.2 ≠ 0 ∧
                p.2.degree < ((d' - d_b : ℕ) : WithBot ℕ) ∧
                d' - D_star ≤ (EuclideanDomain.gcd p.1 p.2).natDegree} := by
            rintro ⟨d₀, r⟩ hmem
            obtain ⟨hprod, hrne, hgcd⟩ := Finset.mem_filter.mp hmem
            obtain ⟨hd₀m, hrm⟩ := Finset.mem_product.mp hprod
            exact ⟨(monicOfDegree_finite _).mem_toFinset.mp (Finset.mem_filter.mp hd₀m).1,
              hrne, (finite_degree_lt (F := F) _).mem_toFinset.mp hrm, hgcd⟩
          have hfin_deg : ({p : F[X] × F[X] | p.1 ∈ monicOfDegree F d' ∧ p.2 ≠ 0 ∧
              p.2.degree < ((d' - d_b : ℕ) : WithBot ℕ) ∧
              d' - D_star ≤ (EuclideanDomain.gcd p.1 p.2).natDegree}).Finite :=
            ((monicOfDegree_finite d').prod (finite_degree_lt (F := F) (d' - d_b))).subset
              fun _ hp ↦ ⟨hp.1, hp.2.2.1⟩
          have hnat := (Set.ncard_le_ncard hsub_deg hfin_deg).trans
            (card_degenerate_d0_r_le (F := F) hd'_gt_db hd'_gt_D)
          rw [Set.ncard_coe_finset] at hnat
          have hnat2 : DRdeg.card ≤ (d_d + 1) * Fintype.card F ^ (d' - d_b + D_star) :=
            hnat.trans (Nat.mul_le_mul_right _ (by omega))
          simp only [q]; exact_mod_cast hnat2
        calc ∑ p ∈ DRdeg, innerAbs p.1 V_hi p.2
            ≤ ∑ _p ∈ DRdeg, q ^ D_star := Finset.sum_le_sum fun p _ ↦ htriv_inner p.1 V_hi p.2
          _ = (DRdeg.card : ℝ) * q ^ D_star := by simp
          _ ≤ ((d_d : ℝ) + 1) * q ^ (d' - d_b + D_star) * q ^ D_star :=
              mul_le_mul_of_nonneg_right hcard_deg (by positivity)
      -- Bound `DRgood` via `hAS`!
      have hDRgood : ∑ p ∈ DRgood, innerAbs p.1 V_hi p.2 ≤
          q ^ d' * q ^ (d' - d_b) *
            (((D_star : ℝ) + 1) * (betaTwo ((d_d : ℝ) / (D_star : ℝ))) ^ D_star *
              q ^ (((D_star : ℝ) + 1) / 2)) := by
        have hterm : ∀ p ∈ DRgood, innerAbs p.1 V_hi p.2 ≤
            ((D_star : ℝ) + 1) * (betaTwo ((d_d : ℝ) / (D_star : ℝ))) ^ D_star *
              q ^ (((D_star : ℝ) + 1) / 2) := by
          rintro ⟨d₀, r⟩ hmem
          obtain ⟨hprod, hrne, hgcd⟩ := Finset.mem_filter.mp hmem
          obtain ⟨hd₀_flt, _⟩ := Finset.mem_product.mp hprod
          obtain ⟨hd₀_m, hdt_sqf, hd₀_h, hP_d₀⟩ := Finset.mem_filter.mp hd₀_flt
          have hd₀ : d₀ ∈ monicOfDegree F d' := (monicOfDegree_finite _).mem_toFinset.mp hd₀_m
          have hd₀_sqf : Squarefree d₀ := hdt_sqf.squarefree_of_dvd (dvd_mul_left d₀ g_h)
          have hcop_dt' : IsCoprime d₀ (Polynomial.derivative (g_h * d₀)) :=
            IsCoprime.of_mul_left_right (isCoprime_derivative_of_squarefree hdt_sqf)
          have hcop_num : IsCoprime d₀ (h * Polynomial.derivative (g_h * d₀)) :=
            hd₀_h.mul_right hcop_dt'
          have hcop_den : IsCoprime d₀ (P ^ 4) := hP_d₀.symm.pow_right
          have hAS_app := hAS D_star d' hD_pos hd'_gt_D d₀ r
            (h * Polynomial.derivative (g_h * d₀)) (P ^ 4) V_hi hd₀ hd₀_sqf
            hcop_num hcop_den hrne hgcd
          have hDposR : (0 : ℝ) < (D_star : ℝ) := by exact_mod_cast hD_pos
          have hr1 : (1 : ℝ) < (d' : ℝ) / (D_star : ℝ) :=
            (one_lt_div hDposR).mpr (by exact_mod_cast hd'_gt_D)
          have hr2 : (1 : ℝ) < (d_d : ℝ) / (D_star : ℝ) :=
            (one_lt_div hDposR).mpr (by exact_mod_cast (lt_of_lt_of_le hd'_gt_D hd'_le_dd))
          have hbeta_le : betaTwo ((d' : ℝ) / (D_star : ℝ)) ≤ betaTwo ((d_d : ℝ) / (D_star : ℝ)) :=
            betaTwo_mono hr1 hr2 (div_le_div_of_nonneg_right (by exact_mod_cast hd'_le_dd) hDposR.le)
          have hpow_le : (betaTwo ((d' : ℝ) / (D_star : ℝ))) ^ D_star ≤
              (betaTwo ((d_d : ℝ) / (D_star : ℝ))) ^ D_star :=
            pow_le_pow_left₀ (betaTwo_pos hr1).le hbeta_le D_star
          exact hAS_app.trans (by
            have hqpow_nn : (0 : ℝ) ≤ q ^ (((D_star : ℝ) + 1) / 2) := Real.rpow_nonneg hqpos.le _
            have hD1_nn : (0 : ℝ) ≤ (D_star : ℝ) + 1 := by positivity
            simpa only [q] using mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow_le hD1_nn) hqpow_nn)
        have hDRgood_card : (DRgood.card : ℝ) ≤ q ^ d' * q ^ (d' - d_b) := by
          have h1 : (DRgood.card : ℝ) ≤ (DR.card : ℝ) := by exact_mod_cast Finset.card_filter_le ..
          have h2 : (DR.card : ℝ) = (D0Fin.card : ℝ) * (Rfin.card : ℝ) := by
            rw [Finset.card_product, Nat.cast_mul]
          rw [h2, hRfin_card] at h1
          exact h1.trans (mul_le_mul_of_nonneg_right hD0_card (by positivity))
        calc ∑ p ∈ DRgood, innerAbs p.1 V_hi p.2
            ≤ ∑ _p ∈ DRgood, ((D_star : ℝ) + 1) * (betaTwo ((d_d : ℝ) / (D_star : ℝ))) ^ D_star *
                q ^ (((D_star : ℝ) + 1) / 2) := Finset.sum_le_sum hterm
          _ = (DRgood.card : ℝ) * (((D_star : ℝ) + 1) * (betaTwo ((d_d : ℝ) / (D_star : ℝ))) ^ D_star *
                q ^ (((D_star : ℝ) + 1) / 2)) := by simp
          _ ≤ q ^ d' * q ^ (d' - d_b) * (((D_star : ℝ) + 1) *
                (betaTwo ((d_d : ℝ) / (D_star : ℝ))) ^ D_star * q ^ (((D_star : ℝ) + 1) / 2)) :=
              mul_le_mul_of_nonneg_right hDRgood_card (by
                have hr2 : (1 : ℝ) < (d_d : ℝ) / (D_star : ℝ) :=
                  (one_lt_div (by exact_mod_cast hD_pos)).mpr
                    (by exact_mod_cast (lt_of_lt_of_le hd'_gt_D hd'_le_dd))
                have := betaTwo_pos hr2
                positivity)
      rw [← Finset.sum_product']
      exact hpartR.trans (add_le_add (add_le_add hDR0 hDRdeg) hDRgood)
    calc ∑ d₀ ∈ D0Fin, ∑ V_hi ∈ VhiFin, ∑ r ∈ Rfin, innerAbs d₀ V_hi r
        = ∑ V_hi ∈ VhiFin, ∑ d₀ ∈ D0Fin, ∑ r ∈ Rfin, innerAbs d₀ V_hi r := Finset.sum_comm
      _ ≤ ∑ _V_hi ∈ VhiFin,
            (q ^ d' * q ^ D_star +
             ((d_d : ℝ) + 1) * q ^ (d' - d_b + D_star) * q ^ D_star +
             q ^ d' * q ^ (d' - d_b) *
               (((D_star : ℝ) + 1) * (betaTwo ((d_d : ℝ) / (D_star : ℝ))) ^ D_star *
                 q ^ (((D_star : ℝ) + 1) / 2))) := Finset.sum_le_sum hperVhi
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  -- Step 4: Assemble Step 1 + Step 2 + Step 3 and simplify all 3 exponents!
  have hsum_good : ∑ d₀ ∈ D0Fin, ∑ V_hi ∈ VhiFin, ((goodVlo d₀ V_hi).card : ℝ) ≤
      (q ^ (d' - d_b))⁻¹ * ∑ d₀ ∈ D0Fin, ∑ V_hi ∈ VhiFin, ∑ r ∈ Rfin, innerAbs d₀ V_hi r := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d₀ hd₀ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun V_hi hVhi ↦ hgoodVlo_le d₀ hd₀ V_hi hVhi
  set Pref : ℝ := q ^ (h.natDegree + s_d + ((n - d_b) - K₁_til)) *
    (q ^ (d' - d_b))⁻¹ * (VhiFin.card : ℝ)
  have hPref_eq : Pref = q ^ h.natDegree *
      q ^ (((s_d + (n - d_b) - 2 * ℓ - D_star : ℕ) : ℝ) - ((d' - d_b : ℕ) : ℝ)) := by
    dsimp only [Pref]
    rw [hVhi_cardR, ← Real.rpow_natCast q (d' - d_b),
      ← Real.rpow_neg hqpos.le, ← Real.rpow_natCast q (h.natDegree + s_d + ((n - d_b) - K₁_til)),
      ← Real.rpow_natCast q (K₁_til - 2 * ℓ - D_star), ← Real.rpow_natCast q h.natDegree]
    rw [mul_assoc, mul_comm (q ^ (-((d' - d_b : ℕ) : ℝ))), ← mul_assoc,
      ← Real.rpow_add hqpos, ← Real.rpow_add hqpos, ← Real.rpow_add hqpos]
    congr 1
    have h1 : (h.natDegree + s_d + ((n - d_b) - K₁_til) + (K₁_til - 2 * ℓ - D_star) : ℕ) =
        h.natDegree + (s_d + (n - d_b) - 2 * ℓ - D_star) := by omega
    have h2 : ((h.natDegree + s_d + ((n - d_b) - K₁_til) : ℕ) : ℝ) +
        ((K₁_til - 2 * ℓ - D_star : ℕ) : ℝ) =
        (h.natDegree : ℝ) + ((s_d + (n - d_b) - 2 * ℓ - D_star : ℕ) : ℝ) := by
      exact_mod_cast h1
    linarith
  have hc_ndb : ((n - d_b : ℕ) : ℝ) = (n : ℝ) - (d_b : ℝ) := by
    rw [Nat.cast_sub (by omega)]
  have hc_d'db : ((d' - d_b : ℕ) : ℝ) = (d' : ℝ) - (d_b : ℝ) := by
    rw [Nat.cast_sub (by omega)]
  have hc_pref : ((s_d + (n - d_b) - 2 * ℓ - D_star : ℕ) : ℝ) =
      (s_d : ℝ) + (n : ℝ) - (d_b : ℝ) - 2 * (ℓ : ℝ) - (D_star : ℝ) := by
    have h0 : 2 * ℓ + D_star ≤ s_d + (n - d_b) := by omega
    have h1 : ((s_d + (n - d_b) - 2 * ℓ - D_star : ℕ) : ℝ) + 2 * (ℓ : ℝ) + (D_star : ℝ) =
        (s_d : ℝ) + ((n - d_b : ℕ) : ℝ) := by
      exact_mod_cast (show (s_d + (n - d_b) - 2 * ℓ - D_star) + 2 * ℓ + D_star = s_d + (n - d_b) by omega)
    linarith
  have hterm1 : Pref * (q ^ d' * q ^ D_star) ≤ q ^ h.natDegree * q ^ (n + s_d - 2 * ℓ) := by
    rw [hPref_eq, mul_assoc, ← Real.rpow_natCast q d', ← Real.rpow_natCast q D_star,
      ← Real.rpow_add hqpos, ← Real.rpow_add hqpos, ← Real.rpow_natCast q (n + s_d - 2 * ℓ)]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 ?_) (by positivity)
    have hc_rhs : ((n + s_d - 2 * ℓ : ℕ) : ℝ) = (n : ℝ) + (s_d : ℝ) - 2 * (ℓ : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    linarith
  have hterm2 : Pref * (((d_d : ℝ) + 1) * q ^ (d' - d_b + D_star) * q ^ D_star) ≤
      q ^ h.natDegree * (((d_d : ℝ) + 1) * q ^ (n + D_star + s_d - d_b - 2 * ℓ)) := by
    rw [hPref_eq]
    have hlhs : q ^ h.natDegree *
          q ^ (((s_d + (n - d_b) - 2 * ℓ - D_star : ℕ) : ℝ) - ((d' - d_b : ℕ) : ℝ)) *
          (((d_d : ℝ) + 1) * q ^ (d' - d_b + D_star) * q ^ D_star) =
        q ^ h.natDegree * (((d_d : ℝ) + 1) *
          (q ^ (((s_d + (n - d_b) - 2 * ℓ - D_star : ℕ) : ℝ) - ((d' - d_b : ℕ) : ℝ)) *
            q ^ ((d' - d_b + D_star : ℕ) : ℝ) * q ^ (D_star : ℝ))) := by
      rw [Real.rpow_natCast, Real.rpow_natCast]; ring
    rw [hlhs, ← Real.rpow_add hqpos, ← Real.rpow_add hqpos,
      ← Real.rpow_natCast q (n + D_star + s_d - d_b - 2 * ℓ)]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hq1 ?_) (by positivity)) (by positivity)
    have hc_mid : ((d' - d_b + D_star : ℕ) : ℝ) = (d' : ℝ) - (d_b : ℝ) + (D_star : ℝ) := by
      rw [Nat.cast_add, hc_d'db]
    have hc_rhs : ((n + D_star + s_d - d_b - 2 * ℓ : ℕ) : ℝ) =
        (n : ℝ) + (D_star : ℝ) + (s_d : ℝ) - (d_b : ℝ) - 2 * (ℓ : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    linarith
  have hterm3 : Pref * (q ^ d' * q ^ (d' - d_b) *
        (((D_star : ℝ) + 1) * (betaTwo ((d_d : ℝ) / (D_star : ℝ))) ^ D_star *
          q ^ (((D_star : ℝ) + 1) / 2))) ≤
      q ^ h.natDegree * (((D_star : ℝ) + 1) * (betaTwo ((d_d : ℝ) / (D_star : ℝ))) ^ D_star *
        q ^ ((((n + d_d - d_b : ℕ) : ℝ) - 2 * (ℓ : ℝ) - (D_star : ℝ) / 2 + 1 / 2))) := by
    rw [hPref_eq]
    have hr2 : (1 : ℝ) < (d_d : ℝ) / (D_star : ℝ) :=
      (one_lt_div (by exact_mod_cast hD_pos)).mpr
        (by exact_mod_cast (lt_of_lt_of_le hd'_gt_D hd'_le_dd))
    have hbeta_nn : 0 ≤ ((D_star : ℝ) + 1) * (betaTwo ((d_d : ℝ) / (D_star : ℝ))) ^ D_star := by
      have := betaTwo_pos hr2; positivity
    have hlhs : q ^ h.natDegree *
          q ^ (((s_d + (n - d_b) - 2 * ℓ - D_star : ℕ) : ℝ) - ((d' - d_b : ℕ) : ℝ)) *
          (q ^ d' * q ^ (d' - d_b) *
            (((D_star : ℝ) + 1) * (betaTwo ((d_d : ℝ) / (D_star : ℝ))) ^ D_star *
              q ^ (((D_star : ℝ) + 1) / 2))) =
        q ^ h.natDegree * (((D_star : ℝ) + 1) * (betaTwo ((d_d : ℝ) / (D_star : ℝ))) ^ D_star *
          (q ^ (((s_d + (n - d_b) - 2 * ℓ - D_star : ℕ) : ℝ) - ((d' - d_b : ℕ) : ℝ)) *
            q ^ (d' : ℝ) * q ^ ((d' - d_b : ℕ) : ℝ) * q ^ (((D_star : ℝ) + 1) / 2))) := by
      rw [Real.rpow_natCast, Real.rpow_natCast]; ring
    rw [hlhs, ← Real.rpow_add hqpos, ← Real.rpow_add hqpos, ← Real.rpow_add hqpos]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hq1 ?_) hbeta_nn) (by positivity)
    have hd'_le : (d' : ℝ) + 2 * (s_d : ℝ) ≤ (d_d : ℝ) := by
      exact_mod_cast (show d' + 2 * s_d ≤ d_d by omega)
    have hc_rhs : ((n + d_d - d_b : ℕ) : ℝ) = (n : ℝ) + (d_d : ℝ) - (d_b : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    linarith
  calc (Set.ncard Target : ℝ)
      ≤ q ^ (h.natDegree + s_d + ((n - d_b) - K₁_til)) *
          ∑ d₀ ∈ D0Fin, ∑ V_hi ∈ VhiFin, ((goodVlo d₀ V_hi).card : ℝ) := hTarget_step1
    _ ≤ q ^ (h.natDegree + s_d + ((n - d_b) - K₁_til)) *
          ((q ^ (d' - d_b))⁻¹ * ∑ d₀ ∈ D0Fin, ∑ V_hi ∈ VhiFin, ∑ r ∈ Rfin, innerAbs d₀ V_hi r) :=
        mul_le_mul_of_nonneg_left hsum_good (by positivity)
    _ ≤ Pref * (q ^ d' * q ^ D_star +
          ((d_d : ℝ) + 1) * q ^ (d' - d_b + D_star) * q ^ D_star +
          q ^ d' * q ^ (d' - d_b) *
            (((D_star : ℝ) + 1) * (betaTwo ((d_d : ℝ) / (D_star : ℝ))) ^ D_star *
              q ^ (((D_star : ℝ) + 1) / 2))) := by
        have h1 := mul_le_mul_of_nonneg_left htriple (by positivity :
          0 ≤ q ^ (h.natDegree + s_d + ((n - d_b) - K₁_til)) * (q ^ (d' - d_b))⁻¹)
        simpa only [Pref, mul_assoc] using h1
    _ = Pref * (q ^ d' * q ^ D_star) +
        Pref * (((d_d : ℝ) + 1) * q ^ (d' - d_b + D_star) * q ^ D_star) +
        Pref * (q ^ d' * q ^ (d' - d_b) *
          (((D_star : ℝ) + 1) * (betaTwo ((d_d : ℝ) / (D_star : ℝ))) ^ D_star *
            q ^ (((D_star : ℝ) + 1) / 2))) := by ring
    _ ≤ q ^ h.natDegree * q ^ (n + s_d - 2 * ℓ) +
        q ^ h.natDegree * (((d_d : ℝ) + 1) * q ^ (n + D_star + s_d - d_b - 2 * ℓ)) +
        q ^ h.natDegree * (((D_star : ℝ) + 1) * (betaTwo ((d_d : ℝ) / (D_star : ℝ))) ^ D_star *
          q ^ ((((n + d_d - d_b : ℕ) : ℝ) - 2 * (ℓ : ℝ) - (D_star : ℝ) / 2 + 1 / 2))) :=
        add_le_add (add_le_add hterm1 hterm2) hterm3
    _ = _ := by ring

/-- **Bound VII (`boundVII_count_le_of_as_bound`):**
given `hAS : ASVandermondeBound F a` (`|F| = 2 ^ a`), `h ≠ 0`, `d_b ≤ d_d`, `d_b + d_d ≤ n`,
and free dimension `D_*` satisfying `1 ≤ D_*`, `D_* ≤ (n - d_b + d_d) / 2 - r_d_cut / 2 - 2 * ℓ`,
`D_* + r_d_cut + h.natDegree < d_d`, and `d_b + r_d_cut + h.natDegree < d_d`:
`sumN_P2_small_pow_d F h n d_b d_d ℓ r_d_cut` is bounded by the exact 3-term Deligne bound matching
`ThresholdArithmetic.boundVII`. -/
theorem boundVII_count_le_of_as_bound {a : ℕ} (hcard : Fintype.card F = 2 ^ a)
    (hAS : ASVandermondeBound F a)
    {h : F[X]} (hh : h ≠ 0) {n d_b d_d ℓ r_d_cut D_star : ℕ}
    (hbd : d_b ≤ d_d) (hsum : d_b + d_d ≤ n)
    (hD_pos : 1 ≤ D_star)
    (hD_hi : D_star + r_d_cut / 2 + 2 * ℓ ≤ (n - d_b + d_d) / 2)
    (hD_lt_d : D_star + r_d_cut + h.natDegree < d_d)
    (hdb_lt_d : d_b + r_d_cut + h.natDegree < d_d) :
    sumN_P2_small_pow_d F h n d_b d_d ℓ r_d_cut ≤
      ((r_d_cut : ℝ) + 1) * (2 : ℝ) ^ h.natDegree * (Fintype.card F : ℝ) ^ h.natDegree *
        ((Fintype.card F : ℝ) ^ ((n + r_d_cut / 2 - ℓ : ℕ) : ℝ) +
         ((d_d : ℝ) + 1) * (Fintype.card F : ℝ) ^ ((n + D_star + r_d_cut / 2 - d_b - ℓ : ℕ) : ℝ) +
         ((D_star : ℝ) + 1) * (betaTwo ((d_d : ℝ) / (D_star : ℝ))) ^ D_star *
           (Fintype.card F : ℝ) ^ ((((n + d_d - d_b : ℕ) : ℝ) - (ℓ : ℝ) -
             (D_star : ℝ) / 2 + 1 / 2))) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hqpos : (0 : ℝ) < q := by simp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  have hq1 : (1 : ℝ) ≤ q := by simp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  -- Sum `boundVII_per_Psg_le` over `s_d ∈ range (r_d_cut / 2 + 1)`, `g_h ∈ monicDivisorsFinset h`, and `P`!
  have hperP : ∀ P ∈ primesOfDegCoprime F h ℓ,
      (Set.ncard {x ∈ sum3Quads F h n d_b d_d |
        (powPart x.2.2.2).natDegree < r_d_cut ∧
        IsCoprime P (x.2.1 * x.2.2.2) ∧
        wronskianSqrt x.2.2.2 x.1 ≠ 0 ∧
        P ^ 2 ∣ wronskianSqrt x.2.2.2 x.1} : ℝ) ≤
        ((r_d_cut : ℝ) + 1) * (2 : ℝ) ^ h.natDegree * q ^ h.natDegree *
          (q ^ (n + r_d_cut / 2 - 2 * ℓ) +
           ((d_d : ℝ) + 1) * q ^ (n + D_star + r_d_cut / 2 - d_b - 2 * ℓ) +
           ((D_star : ℝ) + 1) * (betaTwo ((d_d : ℝ) / (D_star : ℝ))) ^ D_star *
             q ^ ((((n + d_d - d_b : ℕ) : ℝ) - 2 * (ℓ : ℝ) - (D_star : ℝ) / 2 + 1 / 2))) := by
    intro P hP
    let S := {x ∈ sum3Quads F h n d_b d_d |
      (powPart x.2.2.2).natDegree < r_d_cut ∧
      IsCoprime P (x.2.1 * x.2.2.2) ∧
      wronskianSqrt x.2.2.2 x.1 ≠ 0 ∧
      P ^ 2 ∣ wronskianSqrt x.2.2.2 x.1}
    let SG := (Finset.range (r_d_cut / 2 + 1)).filter (fun s_d ↦ 2 * s_d < r_d_cut) ×ˢ
      monicDivisorsFinset h
    let Piece (p : ℕ × F[X]) : Set (F[X] × F[X] × F[X] × F[X]) :=
      {x ∈ sum3Quads F h n d_b d_d |
        IsCoprime P (x.2.1 * x.2.2.2) ∧ wronskianSqrt x.2.2.2 x.1 ≠ 0 ∧
        P ^ 2 ∣ wronskianSqrt x.2.2.2 x.1 ∧
        ∃ g_d d₀ : F[X], g_d ∈ monicOfDegree F p.1 ∧
          d₀ ∈ monicOfDegree F (d_d - 2 * p.1 - p.2.natDegree) ∧
          Squarefree (p.2 * d₀) ∧ IsCoprime d₀ h ∧
          x.2.2.2 = g_d ^ 2 * (p.2 * d₀)}
    have hcov : S ⊆ ⋃ p ∈ (SG : Set _), Piece p := by
      rintro x ⟨hx, hrd, hcopP, hQne, hP2⟩
      obtain ⟨g_d, d_til, hgd_m, hdt_m, hdt_sqf, hd_eq, _, hdeg_sum, h2gd_le⟩ :=
        exists_sq_mul_squarefree hx.2.2.2.1.1
      rw [hx.2.2.2.1.2] at hdeg_sum
      obtain ⟨hgh_mon, hd₀_mon, _, hdt_eq, hd₀_h⟩ := squarefree_div_gcd_coprime (h := h) hdt_m hdt_sqf
      set g_h := normalize (EuclideanDomain.gcd d_til h)
      set d₀ := d_til / g_h
      have hgh_dvd_h : g_h ∣ h :=
        (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_right d_til h)
      have hd₀_deg : d₀.natDegree = d_d - 2 * g_d.natDegree - g_h.natDegree := by
        have h1 := Polynomial.natDegree_mul hgh_mon.ne_zero hd₀_mon.ne_zero
        rw [← hdt_eq] at h1; omega
      refine Set.mem_iUnion₂.mpr ⟨(g_d.natDegree, g_h), ?_, hx, hcopP, hQne, hP2, g_d, d₀,
        ⟨hgd_m, rfl⟩, ⟨hd₀_mon, hd₀_deg⟩, hdt_eq ▸ hdt_sqf, hd₀_h, hdt_eq ▸ hd_eq⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), by omega⟩,
        (mem_monicDivisorsFinset hh).mpr ⟨hgh_mon, hgh_dvd_h⟩⟩
    have hPfin : ∀ p ∈ SG, (Piece p).Finite :=
      fun _ _ ↦ (sum3Quads_finite h n d_b d_d).subset fun _ hx ↦ hx.1
    have hUfin : (⋃ p ∈ (SG : Set _), Piece p).Finite := SG.finite_toSet.biUnion hPfin
    have hsum_nat : Set.ncard S ≤ ∑ p ∈ SG, Set.ncard (Piece p) :=
      (Set.ncard_le_ncard hcov hUfin).trans (ncard_biUnion_finset_le' SG Piece hPfin)
    have hsum_real : (Set.ncard S : ℝ) ≤ ∑ p ∈ SG, (Set.ncard (Piece p) : ℝ) := by
      exact_mod_cast hsum_nat
    have hSG_card : (SG.card : ℝ) ≤ ((r_d_cut : ℝ) + 1) * (2 : ℝ) ^ h.natDegree := by
      have h1 : SG.card ≤ (r_d_cut + 1) * 2 ^ h.natDegree := by
        rw [Finset.card_product]
        have ha : ((Finset.range (r_d_cut / 2 + 1)).filter (fun s_d ↦ 2 * s_d < r_d_cut)).card ≤
            r_d_cut + 1 :=
          (Finset.card_filter_le ..).trans (by rw [Finset.card_range]; omega)
        exact Nat.mul_le_mul ha (card_monicDivisorsFinset_le hh)
      exact_mod_cast h1
    have hterm_SG : ∀ p ∈ SG, (Set.ncard (Piece p) : ℝ) ≤
        q ^ h.natDegree *
          (q ^ (n + r_d_cut / 2 - 2 * ℓ) +
           ((d_d : ℝ) + 1) * q ^ (n + D_star + r_d_cut / 2 - d_b - 2 * ℓ) +
           ((D_star : ℝ) + 1) * (betaTwo ((d_d : ℝ) / (D_star : ℝ))) ^ D_star *
             q ^ ((((n + d_d - d_b : ℕ) : ℝ) - 2 * (ℓ : ℝ) - (D_star : ℝ) / 2 + 1 / 2))) := by
      rintro ⟨s_d, g_h⟩ hp
      obtain ⟨hs_flt, hgh_m⟩ := Finset.mem_product.mp hp
      have hs_lt : 2 * s_d < r_d_cut := (Finset.mem_filter.mp hs_flt).2
      have h1 := boundVII_per_Psg_le hcard hAS hh hbd hsum hD_pos hD_hi hD_lt_d hdb_lt_d
        hP hs_lt hgh_m
      have hp1 : q ^ (n + s_d - 2 * ℓ) ≤ q ^ (n + r_d_cut / 2 - 2 * ℓ) :=
        pow_le_pow_right₀ hq1 (by omega)
      have hp2 : q ^ (n + D_star + s_d - d_b - 2 * ℓ) ≤ q ^ (n + D_star + r_d_cut / 2 - d_b - 2 * ℓ) :=
        pow_le_pow_right₀ hq1 (by omega)
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      gcongr
    calc (Set.ncard S : ℝ)
        ≤ ∑ p ∈ SG, (Set.ncard (Piece p) : ℝ) := hsum_real
      _ ≤ ∑ _p ∈ SG, q ^ h.natDegree *
            (q ^ (n + r_d_cut / 2 - 2 * ℓ) +
             ((d_d : ℝ) + 1) * q ^ (n + D_star + r_d_cut / 2 - d_b - 2 * ℓ) +
             ((D_star : ℝ) + 1) * (betaTwo ((d_d : ℝ) / (D_star : ℝ))) ^ D_star *
               q ^ ((((n + d_d - d_b : ℕ) : ℝ) - 2 * (ℓ : ℝ) - (D_star : ℝ) / 2 + 1 / 2))) :=
          Finset.sum_le_sum hterm_SG
      _ = (SG.card : ℝ) * (q ^ h.natDegree *
            (q ^ (n + r_d_cut / 2 - 2 * ℓ) +
             ((d_d : ℝ) + 1) * q ^ (n + D_star + r_d_cut / 2 - d_b - 2 * ℓ) +
             ((D_star : ℝ) + 1) * (betaTwo ((d_d : ℝ) / (D_star : ℝ))) ^ D_star *
               q ^ ((((n + d_d - d_b : ℕ) : ℝ) - 2 * (ℓ : ℝ) - (D_star : ℝ) / 2 + 1 / 2)))) := by
          simp
      _ ≤ (((r_d_cut : ℝ) + 1) * (2 : ℝ) ^ h.natDegree) * (q ^ h.natDegree *
            (q ^ (n + r_d_cut / 2 - 2 * ℓ) +
             ((d_d : ℝ) + 1) * q ^ (n + D_star + r_d_cut / 2 - d_b - 2 * ℓ) +
             ((D_star : ℝ) + 1) * (betaTwo ((d_d : ℝ) / (D_star : ℝ))) ^ D_star *
               q ^ ((((n + d_d - d_b : ℕ) : ℝ) - 2 * (ℓ : ℝ) - (D_star : ℝ) / 2 + 1 / 2)))) := by
          refine mul_le_mul_of_nonneg_right hSG_card ?_
          have hr2 : (1 : ℝ) < (d_d : ℝ) / (D_star : ℝ) :=
            (one_lt_div (by exact_mod_cast hD_pos)).mpr (by exact_mod_cast (by omega : D_star < d_d))
          have := betaTwo_pos hr2
          positivity
      _ = _ := by ring
  -- Sum over `P ∈ primesOfDegCoprime F h ℓ` (`card ≤ q ^ ℓ`).
  have hPcard : ((primesOfDegCoprime F h ℓ).card : ℝ) ≤ q ^ ℓ := by
    simp only [q]; exact_mod_cast card_primesOfDegCoprime_le (F := F) h ℓ
  have h2l_le_n : 2 * ℓ ≤ n := by omega
  have h2l_le_nD : d_b + 2 * ℓ ≤ n + D_star + r_d_cut / 2 := by omega
  have hr2 : (1 : ℝ) < (d_d : ℝ) / (D_star : ℝ) :=
    (one_lt_div (by exact_mod_cast hD_pos)).mpr (by exact_mod_cast (by omega : D_star < d_d))
  have hbeta_pos := betaTwo_pos hr2
  calc sumN_P2_small_pow_d F h n d_b d_d ℓ r_d_cut
      ≤ ∑ _P ∈ primesOfDegCoprime F h ℓ,
          ((r_d_cut : ℝ) + 1) * (2 : ℝ) ^ h.natDegree * q ^ h.natDegree *
            (q ^ (n + r_d_cut / 2 - 2 * ℓ) +
             ((d_d : ℝ) + 1) * q ^ (n + D_star + r_d_cut / 2 - d_b - 2 * ℓ) +
             ((D_star : ℝ) + 1) * (betaTwo ((d_d : ℝ) / (D_star : ℝ))) ^ D_star *
               q ^ ((((n + d_d - d_b : ℕ) : ℝ) - 2 * (ℓ : ℝ) - (D_star : ℝ) / 2 + 1 / 2))) :=
        Finset.sum_le_sum hperP
    _ = ((primesOfDegCoprime F h ℓ).card : ℝ) *
          (((r_d_cut : ℝ) + 1) * (2 : ℝ) ^ h.natDegree * q ^ h.natDegree *
            (q ^ (n + r_d_cut / 2 - 2 * ℓ) +
             ((d_d : ℝ) + 1) * q ^ (n + D_star + r_d_cut / 2 - d_b - 2 * ℓ) +
             ((D_star : ℝ) + 1) * (betaTwo ((d_d : ℝ) / (D_star : ℝ))) ^ D_star *
               q ^ ((((n + d_d - d_b : ℕ) : ℝ) - 2 * (ℓ : ℝ) - (D_star : ℝ) / 2 + 1 / 2)))) := by
        simp
    _ ≤ q ^ ℓ *
          (((r_d_cut : ℝ) + 1) * (2 : ℝ) ^ h.natDegree * q ^ h.natDegree *
            (q ^ (n + r_d_cut / 2 - 2 * ℓ) +
             ((d_d : ℝ) + 1) * q ^ (n + D_star + r_d_cut / 2 - d_b - 2 * ℓ) +
             ((D_star : ℝ) + 1) * (betaTwo ((d_d : ℝ) / (D_star : ℝ))) ^ D_star *
               q ^ ((((n + d_d - d_b : ℕ) : ℝ) - 2 * (ℓ : ℝ) - (D_star : ℝ) / 2 + 1 / 2)))) :=
        mul_le_mul_of_nonneg_right hPcard (by positivity)
    _ = ((r_d_cut : ℝ) + 1) * (2 : ℝ) ^ h.natDegree * q ^ h.natDegree *
          (q ^ ((n + r_d_cut / 2 - ℓ : ℕ) : ℝ) +
           ((d_d : ℝ) + 1) * q ^ ((n + D_star + r_d_cut / 2 - d_b - ℓ : ℕ) : ℝ) +
           ((D_star : ℝ) + 1) * (betaTwo ((d_d : ℝ) / (D_star : ℝ))) ^ D_star *
             q ^ ((((n + d_d - d_b : ℕ) : ℝ) - (ℓ : ℝ) - (D_star : ℝ) / 2 + 1 / 2))) := by
        have hp1 : q ^ ℓ * q ^ (n + r_d_cut / 2 - 2 * ℓ) =
            q ^ ((n + r_d_cut / 2 - ℓ : ℕ) : ℝ) := by
          rw [← pow_add, Real.rpow_natCast]; congr 1; omega
        have hp2 : q ^ ℓ * q ^ (n + D_star + r_d_cut / 2 - d_b - 2 * ℓ) =
            q ^ ((n + D_star + r_d_cut / 2 - d_b - ℓ : ℕ) : ℝ) := by
          rw [← pow_add, Real.rpow_natCast]; congr 1; omega
        have hp3 : q ^ ℓ * q ^ ((((n + d_d - d_b : ℕ) : ℝ) - 2 * (ℓ : ℝ) - (D_star : ℝ) / 2 + 1 / 2)) =
            q ^ ((((n + d_d - d_b : ℕ) : ℝ) - (ℓ : ℝ) - (D_star : ℝ) / 2 + 1 / 2)) := by
          rw [← Real.rpow_natCast q ℓ, ← Real.rpow_add hqpos]; congr 1; ring
        calc q ^ ℓ * (((r_d_cut : ℝ) + 1) * (2 : ℝ) ^ h.natDegree * q ^ h.natDegree *
              (q ^ (n + r_d_cut / 2 - 2 * ℓ) +
               ((d_d : ℝ) + 1) * q ^ (n + D_star + r_d_cut / 2 - d_b - 2 * ℓ) +
               ((D_star : ℝ) + 1) * (betaTwo ((d_d : ℝ) / (D_star : ℝ))) ^ D_star *
                 q ^ ((((n + d_d - d_b : ℕ) : ℝ) - 2 * (ℓ : ℝ) - (D_star : ℝ) / 2 + 1 / 2))))
            = ((r_d_cut : ℝ) + 1) * (2 : ℝ) ^ h.natDegree * q ^ h.natDegree *
                (q ^ ℓ * q ^ (n + r_d_cut / 2 - 2 * ℓ) +
                 ((d_d : ℝ) + 1) * (q ^ ℓ * q ^ (n + D_star + r_d_cut / 2 - d_b - 2 * ℓ)) +
                 ((D_star : ℝ) + 1) * (betaTwo ((d_d : ℝ) / (D_star : ℝ))) ^ D_star *
                   (q ^ ℓ * q ^ ((((n + d_d - d_b : ℕ) : ℝ) - 2 * (ℓ : ℝ) - (D_star : ℝ) / 2 + 1 / 2)))) := by
                ring
          _ = _ := by rw [hp1, hp2, hp3]

end BoundVIICount

end BoundVII

/-! ## §4. Combined Lemma 1 Master Corollary (`sum3_large_prime_exceptional_le`) -/

section Lemma1Combined

variable {F : Type*} [Field F] [Fintype F] [CharP F 2]

omit [Fintype F] [CharP F 2] in
/-- If a monic prime `P ∈ primes F` satisfies `P ^ 2 ∣ d` for monic `d`, then `P ^ 2 ∣ powPart d`
and hence `2 * P.natDegree ≤ (powPart d).natDegree`. -/
private lemma two_mul_natDegree_le_powPart_of_sq_dvd {P d : F[X]}
    (hP : P ∈ primes F) (hd : d.Monic) (hP2 : P ^ 2 ∣ d) :
    2 * P.natDegree ≤ (powPart d).natDegree := by
  have hnot_sqf : ¬ P ∣ sqfPart d := by
    intro hP_sqf
    obtain ⟨c, hc⟩ := hP_sqf
    have hcop_P_pow : IsCoprime P (powPart d) := by
      have hcop := isCoprime_sqfPart_powPart d
      rw [hc] at hcop
      exact IsCoprime.of_mul_left_left hcop
    have hP2_sqf : P ^ 2 ∣ sqfPart d := by
      rw [← sqfPart_mul_powPart hd] at hP2
      exact (hcop_P_pow.pow_left).dvd_of_dvd_mul_right hP2
    have hunit : IsUnit P := (sqfPart_squarefree d) P (by simpa [pow_two] using hP2_sqf)
    exact hP.2.not_isUnit hunit
  have hcop_P_sqf : IsCoprime P (sqfPart d) :=
    (dvd_or_isCoprime_of_mem_primes hP (sqfPart d)).resolve_left hnot_sqf
  have hP2_pow : P ^ 2 ∣ powPart d := by
    rw [← sqfPart_mul_powPart hd] at hP2
    exact (hcop_P_sqf.pow_left).dvd_of_dvd_mul_left hP2
  have hle := Polynomial.natDegree_le_of_dvd hP2_pow (powPart_monic d).ne_zero
  rwa [Polynomial.natDegree_pow] at hle

/-- Monotonicity `sumN_P2_small_pow_d ≤ sumN_P2_ne_zero`. -/
private lemma sumN_P2_small_pow_d_le_ne_zero (h : F[X]) (n d_b d_d ℓ r_d_cut : ℕ) :
    sumN_P2_small_pow_d F h n d_b d_d ℓ r_d_cut ≤ sumN_P2_ne_zero (F := F) h n d_b d_d ℓ := by
  unfold sumN_P2_small_pow_d sumN_P2_ne_zero N_P2_coprime_ne_zero
  refine Finset.sum_le_sum fun P _ ↦ ?_
  have hsub : {q ∈ sum3Quads F h n d_b d_d |
      (powPart q.2.2.2).natDegree < r_d_cut ∧ IsCoprime P (q.2.1 * q.2.2.2) ∧
      wronskianSqrt q.2.2.2 q.1 ≠ 0 ∧ P ^ 2 ∣ wronskianSqrt q.2.2.2 q.1} ⊆
      {q ∈ sum3Quads F h n d_b d_d |
        IsCoprime P (q.2.1 * q.2.2.2) ∧ wronskianSqrt q.2.2.2 q.1 ≠ 0 ∧
        P ^ 2 ∣ wronskianSqrt q.2.2.2 q.1} :=
    fun _ hq ↦ ⟨hq.1, hq.2.2⟩
  exact_mod_cast Set.ncard_le_ncard hsub
    ((sum3Quads_finite h n d_b d_d).subset fun _ hq ↦ hq.1)

/-- Monotonicity `sumN_P2_ne_zero ≤ sumN_P2`. -/
private lemma sumN_P2_ne_zero_le_sumN_P2 (h : F[X]) (n d_b d_d ℓ : ℕ) :
    sumN_P2_ne_zero (F := F) h n d_b d_d ℓ ≤ sumN_P2 (F := F) h n d_b d_d ℓ := by
  unfold sumN_P2_ne_zero sumN_P2 N_P2_coprime_ne_zero N_P2_coprime
  refine Finset.sum_le_sum fun P _ ↦ ?_
  have hsub : {q ∈ sum3Quads F h n d_b d_d |
      IsCoprime P (q.2.1 * q.2.2.2) ∧ wronskianSqrt q.2.2.2 q.1 ≠ 0 ∧
      P ^ 2 ∣ wronskianSqrt q.2.2.2 q.1} ⊆
      {q ∈ sum3Quads F h n d_b d_d |
        IsCoprime P (q.2.1 * q.2.2.2) ∧ P ^ 2 ∣ wronskianSqrt q.2.2.2 q.1} :=
    fun _ hq ↦ ⟨hq.1, hq.2.1, hq.2.2.2⟩
  exact_mod_cast Set.ncard_le_ncard hsub
    ((sum3Quads_finite h n d_b d_d).subset fun _ hq ↦ hq.1)

omit [Field F] [CharP F 2] in
/-- Base conversion `(2 : ℝ) ^ E = (|F| : ℝ) ^ (E / a)` when `|F| = 2 ^ a` (`1 ≤ a`). -/
private lemma two_rpow_eq_card_rpow {a : ℕ} (hcard : Fintype.card F = 2 ^ a)
    (ha : 1 ≤ a) (E : ℝ) :
    (2 : ℝ) ^ E = (Fintype.card F : ℝ) ^ (E / (a : ℝ)) := by
  have ha_ne : (a : ℝ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  have hq_eq : (Fintype.card F : ℝ) = (2 : ℝ) ^ (a : ℝ) := by
    rw [hcard, Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
  rw [hq_eq, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_div_cancel₀ _ ha_ne]

omit [Field F] [CharP F 2] in
/-- Base conversion `B ^ D = (|F| : ℝ) ^ (D * log₂ B / a)` for `0 < B`, `|F| = 2 ^ a` (`1 ≤ a`). -/
private lemma rpow_eq_card_rpow_logb {a : ℕ} (hcard : Fintype.card F = 2 ^ a)
    (ha : 1 ≤ a) {B : ℝ} (hB : 0 < B) (D : ℕ) :
    B ^ D = (Fintype.card F : ℝ) ^ ((D : ℝ) * Real.logb 2 B / (a : ℝ)) := by
  have hB_eq : B = (2 : ℝ) ^ Real.logb 2 B :=
    (Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hB).symm
  calc B ^ D
      = ((2 : ℝ) ^ Real.logb 2 B) ^ (D : ℝ) := by rw [← Real.rpow_natCast, ← hB_eq]
    _ = (2 : ℝ) ^ (Real.logb 2 B * (D : ℝ)) := (Real.rpow_mul (by norm_num) _ _).symm
    _ = (2 : ℝ) ^ ((D : ℝ) * Real.logb 2 B) := by rw [mul_comm]
    _ = (Fintype.card F : ℝ) ^ ((D : ℝ) * Real.logb 2 B / (a : ℝ)) :=
        two_rpow_eq_card_rpow (F := F) hcard ha _

/-- Degree upper bound `(wronskianSqrt d a).natDegree ≤ n` for any `(a, b, c, d) ∈ sum3Quads`. -/
private lemma natDegree_wronskianSqrt_le_n {h : F[X]} {n d_b d_d : ℕ}
    (hbd : d_b ≤ d_d) (hsum : d_b + d_d ≤ n)
    {a b c d : F[X]} (hq : (a, b, c, d) ∈ sum3Quads F h n d_b d_d) :
    (wronskianSqrt d a).natDegree ≤ n := by
  by_cases hQ0 : wronskianSqrt d a = 0
  · simp [hQ0]
  · have hsq := wronskianSqrt_sq d a
    have hdeg_sq : ((wronskianSqrt d a) ^ 2).natDegree = 2 * (wronskianSqrt d a).natDegree := by
      rw [Polynomial.natDegree_pow]
    have h1 : (Polynomial.derivative d * a).natDegree ≤ 2 * n := by
      have ha_deg : a.natDegree = n - d_b := hq.1.2
      have hd_deg : d.natDegree = d_d := hq.2.2.2.1.2
      have hder := Polynomial.natDegree_derivative_le d
      exact (Polynomial.natDegree_mul_le).trans (by omega)
    have h2 : (d * Polynomial.derivative a).natDegree ≤ 2 * n := by
      have ha_deg : a.natDegree = n - d_b := hq.1.2
      have hd_deg : d.natDegree = d_d := hq.2.2.2.1.2
      have hder := Polynomial.natDegree_derivative_le a
      exact (Polynomial.natDegree_mul_le).trans (by omega)
    have hw : (wronskian d a).natDegree ≤ 2 * n := by
      unfold wronskian
      exact (Polynomial.natDegree_add_le _ _).trans (max_le h2 h1)
    rw [← hsq, hdeg_sq] at hw
    omega

/-- **Branch 5 (Bound VII + Bound IV fallback) for Lemma 1 (`sum3_large_prime_branch5_le`):**
handles the middle-window regime where `73 / 1000 < dStar ab ad x`, `21 / 2000 < ad - dStar ab ad x`,
and `boundVII aBits ab ad x ≤ -(3 / 1000)`. -/
private lemma sum3_large_prime_branch5_le {a : ℕ} (hcard : Fintype.card F = 2 ^ a)
    (ha : 19 ≤ a) (hAS : ASVandermondeBound F a) {h : F[X]} (hh : h ≠ 0)
    {n d_b d_d ℓ : ℕ}
    (hn : max 1000000 (2000 * h.natDegree + 10000) ≤ n)
    (hbd : d_b ≤ d_d)
    (hdd : (d_d : ℝ) ≤ (55 / 100 : ℝ) * (n : ℝ))
    (hsumR : (d_b : ℝ) + (d_d : ℝ) ≤ (969 / 1000 : ℝ) * (n : ℝ))
    (hℓ_lo : Nat.ceil ((3 / 1000 : ℝ) * (n : ℝ)) < ℓ)
    (hD_lo : 73 / 1000 < dStar ((d_b : ℝ) / (n : ℝ)) ((d_d : ℝ) / (n : ℝ)) ((ℓ : ℝ) / (n : ℝ)))
    (had_sub_D : 21 / 2000 < (d_d : ℝ) / (n : ℝ) -
      dStar ((d_b : ℝ) / (n : ℝ)) ((d_d : ℝ) / (n : ℝ)) ((ℓ : ℝ) / (n : ℝ)))
    (hbVII : boundVII (a : ℝ) ((d_b : ℝ) / (n : ℝ)) ((d_d : ℝ) / (n : ℝ)) ((ℓ : ℝ) / (n : ℝ)) ≤
      -(3 / 1000)) :
    let m := n - d_b - d_d
    let T_pow := Nat.ceil ((1 / 500 : ℝ) * ((m : ℝ) / 4))
    let r_d_cut := T_pow / 4
    sumN_P2_small_pow_d F h n d_b d_d ℓ r_d_cut ≤
      12 * (2 : ℝ) ^ h.natDegree * (Fintype.card F : ℝ) ^ (h.natDegree + 1) *
        ((n : ℝ) + 1) ^ 4 * (Fintype.card F : ℝ) ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ)) := by
  intro m T_pow r_d_cut
  set q : ℝ := (Fintype.card F : ℝ)
  have hq4 : 4 ≤ Fintype.card F := by
    rw [hcard]
    exact le_trans (by decide : 4 ≤ 2 ^ 19) (Nat.pow_le_pow_right (by decide) ha)
  have hqpos : (0 : ℝ) < q := by simp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  have hq1 : (1 : ℝ) ≤ q := by simp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  have hn_big : 1000000 ≤ n := le_trans (le_max_left _ _) hn
  have hn_h : 2000 * h.natDegree + 10000 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hnR : (1000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_big
  have hsum_nat : 1000 * (d_b + d_d) ≤ 969 * n := by
    have : (1000 * (d_b + d_d) : ℝ) ≤ (969 * n : ℝ) := by linarith
    exact_mod_cast this
  have hsum : d_b + d_d ≤ n := by omega
  set aBits : ℝ := (a : ℝ)
  set ab : ℝ := (d_b : ℝ) / (n : ℝ)
  set ad : ℝ := (d_d : ℝ) / (n : ℝ)
  set x : ℝ := (ℓ : ℝ) / (n : ℝ)
  have haBits : (19 : ℝ) ≤ aBits := by simp only [aBits]; exact_mod_cast ha
  have had : ad ≤ 55 / 100 := (div_le_iff₀ hn_pos).mpr hdd
  have hℓ_R : (3 / 1000 : ℝ) * (n : ℝ) ≤ (ℓ : ℝ) := by
    have h1 : (3 / 1000 : ℝ) * (n : ℝ) ≤ (Nat.ceil ((3 / 1000 : ℝ) * (n : ℝ)) : ℝ) :=
      Nat.le_ceil _
    have h2 : (Nat.ceil ((3 / 1000 : ℝ) * (n : ℝ)) : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ_lo
    linarith
  have hT_lt : (T_pow : ℝ) < (m : ℝ) / 2000 + 1 := by
    have h1 : (T_pow : ℝ) < (1 / 500 : ℝ) * ((m : ℝ) / 4) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    linarith
  have hrd_R : (r_d_cut : ℝ) ≤ (n : ℝ) / 8000 + 1 := by
    have h1 : (4 * r_d_cut : ℕ) ≤ T_pow := Nat.mul_div_le T_pow 4
    have h1R : 4 * (r_d_cut : ℝ) ≤ (T_pow : ℝ) := by exact_mod_cast h1
    have hm_le : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show m ≤ n by omega)
    linarith
  have hrd_half_R : ((r_d_cut / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 16000 + 1 := by
    have h1 : 2 * (r_d_cut / 2) ≤ r_d_cut := Nat.mul_div_le r_d_cut 2
    have h1R : 2 * ((r_d_cut / 2 : ℕ) : ℝ) ≤ (r_d_cut : ℝ) := by exact_mod_cast h1
    linarith
  have hrd_le_n : r_d_cut ≤ n := by
    have : (r_d_cut : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast this
  have hhn_R : (h.natDegree : ℝ) ≤ (n : ℝ) / 2000 := by
    have : (2000 * h.natDegree : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (show 2000 * h.natDegree ≤ n by omega)
    linarith
  set PrefU : ℝ := 12 * (2 : ℝ) ^ h.natDegree * q ^ (h.natDegree + 1) * ((n : ℝ) + 1) ^ 4
  have hqh_le_U : q ^ h.natDegree ≤ (2 : ℝ) ^ h.natDegree * q ^ (h.natDegree + 1) * ((n : ℝ) + 1) ^ 4 := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ h.natDegree := one_le_pow₀ (by norm_num)
    have h2 : q ^ h.natDegree ≤ q ^ (h.natDegree + 1) := pow_le_pow_right₀ hq1 (Nat.le_succ _)
    have h3 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 4 := one_le_pow₀ (by linarith)
    calc q ^ h.natDegree = 1 * q ^ h.natDegree * 1 := by ring
      _ ≤ (2 : ℝ) ^ h.natDegree * q ^ (h.natDegree + 1) * ((n : ℝ) + 1) ^ 4 :=
          mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3
            (by positivity) (by positivity)
  have hdb_eq : (d_b : ℝ) = (n : ℝ) * ab := by simp only [ab]; field_simp [hn_pos.ne']
  have hdd_eq : (d_d : ℝ) = (n : ℝ) * ad := by simp only [ad]; field_simp [hn_pos.ne']
  have hℓ_eq : (ℓ : ℝ) = (n : ℝ) * x := by simp only [x]; field_simp [hn_pos.ne']
  by_cases hdb_lt_d : d_b + r_d_cut + h.natDegree < d_d
  · -- Main Bound VII case: choose `D_star := Nat.ceil (n * dStar ab ad x)`!
    set D_R : ℝ := (n : ℝ) * dStar ab ad x
    set D_star : ℕ := Nat.ceil D_R
    have hDR_pos : (0 : ℝ) < D_R := mul_pos hn_pos (by linarith)
    have hDR_le_D : D_R ≤ (D_star : ℝ) := Nat.le_ceil D_R
    have hD_lt_DR : (D_star : ℝ) < D_R + 1 := Nat.ceil_lt_add_one hDR_pos.le
    have hD_pos : 1 ≤ D_star := by
      have : (1 : ℝ) ≤ (D_star : ℝ) := by nlinarith only [hD_lo, hnR, hDR_le_D]
      exact_mod_cast this
    have hD_hi : D_star + r_d_cut / 2 + 2 * ℓ ≤ (n - d_b + d_d) / 2 := by
      have hK1_ge : ((n - d_b + d_d : ℕ) : ℝ) / 2 - 1 / 2 ≤ (((n - d_b + d_d) / 2 : ℕ) : ℝ) := by
        have hdiv : n - d_b + d_d ≤ 2 * ((n - d_b + d_d) / 2) + 1 := by omega
        have hdivR : ((n - d_b + d_d : ℕ) : ℝ) ≤ 2 * (((n - d_b + d_d) / 2 : ℕ) : ℝ) + 1 := by
          exact_mod_cast hdiv
        linarith
      have hK1_eq : ((n - d_b + d_d : ℕ) : ℝ) = (n : ℝ) * (1 + (ad - ab)) := by
        rw [Nat.cast_add, Nat.cast_sub (by omega), hdb_eq, hdd_eq]; ring
      have hDR_eq : D_R = (n : ℝ) * (1 + (ad - ab)) / 2 - 2 * (ℓ : ℝ) - (n : ℝ) / 1000 := by
        dsimp only [D_R]; unfold dStar; rw [hℓ_eq]; ring
      have hR : ((D_star + r_d_cut / 2 + 2 * ℓ : ℕ) : ℝ) ≤ (((n - d_b + d_d) / 2 : ℕ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast hR
    have hD_lt_d : D_star + r_d_cut + h.natDegree < d_d := by
      have hR : ((D_star + r_d_cut + h.natDegree : ℕ) : ℝ) < (d_d : ℝ) := by
        push_cast
        have hsub : (21 / 2000 : ℝ) * (n : ℝ) < (d_d : ℝ) - D_R := by
          have heq : (d_d : ℝ) - D_R = (n : ℝ) * (ad - dStar ab ad x) := by
            dsimp only [D_R]; rw [hdd_eq]; ring
          nlinarith only [heq, had_sub_D, hn_pos]
        linarith
      exact_mod_cast hR
    have h7 := boundVII_count_le_of_as_bound hcard hAS hh hbd hsum hD_pos hD_hi hD_lt_d hdb_lt_d
    unfold boundVII at hbVII
    dsimp only at hbVII
    set saveDel : ℝ := dStar ab ad x * (1 / 2 - Real.logb 2 (betaTwo (ad / dStar ab ad x)) / aBits)
    have hb1 : -x ≤ -(3 / 1000 : ℝ) := (le_max_left _ _).trans hbVII
    have hb2 : dStar ab ad x - ab - x ≤ -(3 / 1000 : ℝ) :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hbVII
    have hb3 : (ad - ab) - x - saveDel ≤ -(3 / 1000 : ℝ) :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hbVII
    have hexp1 : ((n + r_d_cut / 2 - ℓ : ℕ) : ℝ) ≤ (1 - 1 / 1000 : ℝ) * (n : ℝ) := by
      by_cases hle : ℓ ≤ n + r_d_cut / 2
      · rw [Nat.cast_sub hle, Nat.cast_add]
        nlinarith only [hb1, hℓ_eq, hrd_half_R, hnR]
      · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero]; linarith
    have hexp2 : ((n + D_star + r_d_cut / 2 - d_b - ℓ : ℕ) : ℝ) ≤
        (1 - 1 / 1000 : ℝ) * (n : ℝ) := by
      by_cases hle : d_b + ℓ ≤ n + D_star + r_d_cut / 2
      · rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_add]
        nlinarith only [hb2, hdb_eq, hℓ_eq, hD_lt_DR, hrd_half_R, hnR]
      · rw [show n + D_star + r_d_cut / 2 - d_b - ℓ = 0 by omega, Nat.cast_zero]; linarith
    have hD_posR : (0 : ℝ) < (D_star : ℝ) := by exact_mod_cast hD_pos
    have hD_lt_dd : D_star < d_d := by omega
    have hratio_gt1 : (1 : ℝ) < (d_d : ℝ) / (D_star : ℝ) :=
      (one_lt_div hD_posR).mpr (by exact_mod_cast hD_lt_dd)
    have hratio_cont_gt1 : (1 : ℝ) < ad / dStar ab ad x :=
      (one_lt_div (by linarith : (0 : ℝ) < dStar ab ad x)).mpr (by linarith)
    have hratio_le : (d_d : ℝ) / (D_star : ℝ) ≤ ad / dStar ab ad x := by
      have heq : ad / dStar ab ad x = (d_d : ℝ) / D_R := by
        dsimp only [D_R, ad]
        field_simp [hn_pos.ne', (show dStar ab ad x ≠ 0 by linarith)]
      rw [heq]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hDR_pos hDR_le_D
    have hbeta_le : betaTwo ((d_d : ℝ) / (D_star : ℝ)) ≤ betaTwo (ad / dStar ab ad x) :=
      betaTwo_mono hratio_gt1 hratio_cont_gt1 hratio_le
    have hlogb_le : Real.logb 2 (betaTwo ((d_d : ℝ) / (D_star : ℝ))) ≤
        Real.logb 2 (betaTwo (ad / dStar ab ad x)) :=
      Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (betaTwo_pos hratio_gt1) hbeta_le
    have hlogb_cont_lt6 : Real.logb 2 (betaTwo (ad / dStar ab ad x)) < 6 := by
      have hlt8 : ad / dStar ab ad x < 8 := by
        rw [div_lt_iff₀ (by linarith : (0 : ℝ) < dStar ab ad x)]
        linarith
      have hblt : betaTwo (ad / dStar ab ad x) < betaTwo 8 :=
        betaTwo_strictMono hratio_cont_gt1 (by norm_num : (1 : ℝ) < 8) hlt8
      exact (Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2)
        (betaTwo_pos hratio_cont_gt1) hblt).trans logb_two_betaTwo_eight_lt_six
    have hrate_nonneg : (0 : ℝ) ≤ 1 / 2 - Real.logb 2 (betaTwo (ad / dStar ab ad x)) / aBits := by
      have hdiv_lt : Real.logb 2 (betaTwo (ad / dStar ab ad x)) / aBits < 6 / 19 := by
        have ha_pos : (0 : ℝ) < aBits := by linarith
        rw [div_lt_iff₀ ha_pos]
        linarith
      linarith
    have hsave_ge : (n : ℝ) * saveDel ≤
        (D_star : ℝ) * (1 / 2 - Real.logb 2 (betaTwo ((d_d : ℝ) / (D_star : ℝ))) / aBits) := by
      have h1 : (n : ℝ) * saveDel =
          D_R * (1 / 2 - Real.logb 2 (betaTwo (ad / dStar ab ad x)) / aBits) := by
        dsimp only [D_R, saveDel]; ring
      have h2 : D_R * (1 / 2 - Real.logb 2 (betaTwo (ad / dStar ab ad x)) / aBits) ≤
          (D_star : ℝ) * (1 / 2 - Real.logb 2 (betaTwo (ad / dStar ab ad x)) / aBits) :=
        mul_le_mul_of_nonneg_right hDR_le_D hrate_nonneg
      have h3 : 1 / 2 - Real.logb 2 (betaTwo (ad / dStar ab ad x)) / aBits ≤
          1 / 2 - Real.logb 2 (betaTwo ((d_d : ℝ) / (D_star : ℝ))) / aBits := by
        have ha_pos : (0 : ℝ) < aBits := by linarith
        have := div_le_div_of_nonneg_right hlogb_le ha_pos.le
        linarith
      exact (h1 ▸ h2).trans (mul_le_mul_of_nonneg_left h3 hD_posR.le)
    have hbeta_pow : (betaTwo ((d_d : ℝ) / (D_star : ℝ))) ^ D_star =
        q ^ ((D_star : ℝ) * Real.logb 2 (betaTwo ((d_d : ℝ) / (D_star : ℝ))) / aBits) :=
      rpow_eq_card_rpow_logb (F := F) hcard (by omega) (betaTwo_pos hratio_gt1) D_star
    have hexp3 : (((n + d_d - d_b : ℕ) : ℝ) - (ℓ : ℝ) - (D_star : ℝ) / 2 + 1 / 2) +
        (D_star : ℝ) * Real.logb 2 (betaTwo ((d_d : ℝ) / (D_star : ℝ))) / aBits ≤
        (1 - 1 / 1000 : ℝ) * (n : ℝ) := by
      have hc : ((n + d_d - d_b : ℕ) : ℝ) = (n : ℝ) + (d_d : ℝ) - (d_b : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add]
      have hrew : (D_star : ℝ) * (1 / 2 - Real.logb 2 (betaTwo ((d_d : ℝ) / (D_star : ℝ))) / aBits) =
          (D_star : ℝ) / 2 -
            (D_star : ℝ) * Real.logb 2 (betaTwo ((d_d : ℝ) / (D_star : ℝ))) / aBits := by ring
      rw [hc]
      nlinarith only [hb3, hdb_eq, hdd_eq, hℓ_eq, hsave_ge, hrew, hnR]
    have ht3_le : ((D_star : ℝ) + 1) * (betaTwo ((d_d : ℝ) / (D_star : ℝ))) ^ D_star *
          q ^ ((((n + d_d - d_b : ℕ) : ℝ) - (ℓ : ℝ) - (D_star : ℝ) / 2 + 1 / 2)) ≤
        ((D_star : ℝ) + 1) * q ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ)) := by
      rw [hbeta_pow, mul_assoc, ← Real.rpow_add hqpos]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 ?_) (by positivity)
      linarith only [hexp3]
    have hcoeff : ((r_d_cut : ℝ) + 1) * (2 : ℝ) ^ h.natDegree * q ^ h.natDegree *
        (1 + ((d_d : ℝ) + 1) + ((D_star : ℝ) + 1)) ≤ PrefU := by
      have h1 : (r_d_cut : ℝ) + 1 ≤ (n : ℝ) + 1 := by
        have hle : (r_d_cut : ℝ) ≤ (n : ℝ) := by exact_mod_cast hrd_le_n
        linarith only [hle]
      have h2 : 1 + ((d_d : ℝ) + 1) + ((D_star : ℝ) + 1) ≤ 3 * ((n : ℝ) + 1) := by
        have hd_n : (d_d : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show d_d ≤ n by omega)
        have hD_n : (D_star : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show D_star ≤ n by omega)
        linarith only [hd_n, hD_n]
      have hpoly : ((r_d_cut : ℝ) + 1) * (1 + ((d_d : ℝ) + 1) + ((D_star : ℝ) + 1)) ≤
          3 * ((n : ℝ) + 1) ^ 4 := by
        have hsq : ((r_d_cut : ℝ) + 1) * (1 + ((d_d : ℝ) + 1) + ((D_star : ℝ) + 1)) ≤
            3 * ((n : ℝ) + 1) ^ 2 := by
          have hm := mul_le_mul h1 h2 (by positivity) (by positivity)
          have hr : ((n : ℝ) + 1) * (3 * ((n : ℝ) + 1)) = 3 * ((n : ℝ) + 1) ^ 2 := by ring
          linarith only [hm, hr]
        have h24 : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 4 :=
          pow_le_pow_right₀ (by linarith only [hnR]) (by decide : 2 ≤ 4)
        linarith only [hsq, h24]
      have hqpow : q ^ h.natDegree ≤ q ^ (h.natDegree + 1) := pow_le_pow_right₀ hq1 (Nat.le_succ _)
      have hmul := mul_le_mul hqpow hpoly (by positivity) (by positivity)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ h.natDegree)
      have hlhs : ((r_d_cut : ℝ) + 1) * (2 : ℝ) ^ h.natDegree * q ^ h.natDegree *
          (1 + ((d_d : ℝ) + 1) + ((D_star : ℝ) + 1)) =
          (2 : ℝ) ^ h.natDegree * (q ^ h.natDegree *
            (((r_d_cut : ℝ) + 1) * (1 + ((d_d : ℝ) + 1) + ((D_star : ℝ) + 1)))) := by ring
      have hrhs : (2 : ℝ) ^ h.natDegree * (q ^ (h.natDegree + 1) * (3 * ((n : ℝ) + 1) ^ 4)) =
          3 * ((2 : ℝ) ^ h.natDegree * q ^ (h.natDegree + 1) * ((n : ℝ) + 1) ^ 4) := by ring
      have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ h.natDegree * q ^ (h.natDegree + 1) * ((n : ℝ) + 1) ^ 4 := by
        positivity
      dsimp only [PrefU]
      linarith only [hlhs, hrhs, hmul2, hnn]
    calc sumN_P2_small_pow_d F h n d_b d_d ℓ r_d_cut
        ≤ ((r_d_cut : ℝ) + 1) * (2 : ℝ) ^ h.natDegree * q ^ h.natDegree *
            (q ^ ((n + r_d_cut / 2 - ℓ : ℕ) : ℝ) +
             ((d_d : ℝ) + 1) * q ^ ((n + D_star + r_d_cut / 2 - d_b - ℓ : ℕ) : ℝ) +
             ((D_star : ℝ) + 1) * (betaTwo ((d_d : ℝ) / (D_star : ℝ))) ^ D_star *
               q ^ ((((n + d_d - d_b : ℕ) : ℝ) - (ℓ : ℝ) - (D_star : ℝ) / 2 + 1 / 2))) := h7
      _ ≤ ((r_d_cut : ℝ) + 1) * (2 : ℝ) ^ h.natDegree * q ^ h.natDegree *
            (q ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ)) +
             ((d_d : ℝ) + 1) * q ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ)) +
             ((D_star : ℝ) + 1) * q ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left (add_le_add
            (add_le_add (Real.rpow_le_rpow_of_exponent_le hq1 hexp1)
              (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 hexp2) (by positivity)))
            ht3_le) (by positivity)
      _ = ((r_d_cut : ℝ) + 1) * (2 : ℝ) ^ h.natDegree * q ^ h.natDegree *
            (1 + ((d_d : ℝ) + 1) + ((D_star : ℝ) + 1)) *
            q ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ)) := by ring
      _ ≤ PrefU * q ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hqpos.le _)
  · -- Fallback when `d_d ≤ d_b + r_d_cut + h.natDegree`: Bound IV closes immediately!
    have h1 := (sumN_P2_small_pow_d_le_ne_zero h n d_b d_d ℓ r_d_cut).trans
      (boundIV_count_le hq4 hh hbd hsum)
    have hexp : ((n + d_d - d_b : ℕ) : ℝ) - (ℓ : ℝ) ≤ (1 - 1 / 1000 : ℝ) * (n : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add]
      have hdd_le : (d_d : ℝ) ≤ (d_b : ℝ) + (r_d_cut : ℝ) + (h.natDegree : ℝ) := by
        exact_mod_cast (show d_d ≤ d_b + r_d_cut + h.natDegree by omega)
      linarith
    have hcoeff : 2 * q ^ h.natDegree ≤ PrefU := by
      have hnn : (0 : ℝ) ≤ q ^ h.natDegree := by positivity
      have hr : PrefU = 12 * ((2 : ℝ) ^ h.natDegree * q ^ (h.natDegree + 1) * ((n : ℝ) + 1) ^ 4) := by
        dsimp only [PrefU]; ring
      linarith only [hqh_le_U, hnn, hr]
    calc sumN_P2_small_pow_d F h n d_b d_d ℓ r_d_cut
        ≤ 2 * q ^ h.natDegree * q ^ (((n + d_d - d_b : ℕ) : ℝ) - (ℓ : ℝ)) := h1
      _ ≤ 2 * q ^ h.natDegree * q ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 hexp) (by positivity)
      _ ≤ PrefU * q ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hqpos.le _)

/-- **Per-degree 5-bound dispatch for Lemma 1 (`sum3_large_prime_per_ell_le`):**
for `|F| = 2 ^ a ≥ 2 ^ 19`, `h ≠ 0`, `n ≥ max 1000000 (2000 * h.natDegree + 10000)`,
`(d_b, d_d)` in the Sum 3 domain (`d_b ≤ d_d`, `d_d ≤ 0.55 n`, `d_b + d_d ≤ 0.969 n`),
and any prime degree `ℓ > ⌈0.003 n⌉`, the 5-bound covering of `ThresholdArithmetic.lemma1_five_bound_cases`
bounds `sumN_P2_small_pow_d` by `12 * 2 ^ deg(h) * q ^ (deg(h) + 1) * (n + 1) ^ 4 * q ^ ((1 - 1/1000) * n)`. -/
private lemma sum3_large_prime_per_ell_le {a : ℕ} (hcard : Fintype.card F = 2 ^ a)
    (ha : 19 ≤ a) (hAS : ASVandermondeBound F a) {h : F[X]} (hh : h ≠ 0)
    {n d_b d_d ℓ : ℕ}
    (hn : max 1000000 (2000 * h.natDegree + 10000) ≤ n)
    (hbd : d_b ≤ d_d)
    (hdd : (d_d : ℝ) ≤ (55 / 100 : ℝ) * (n : ℝ))
    (hsumR : (d_b : ℝ) + (d_d : ℝ) ≤ (969 / 1000 : ℝ) * (n : ℝ))
    (hℓ_lo : Nat.ceil ((3 / 1000 : ℝ) * (n : ℝ)) < ℓ) :
    let m := n - d_b - d_d
    let T_pow := Nat.ceil ((1 / 500 : ℝ) * ((m : ℝ) / 4))
    let r_d_cut := T_pow / 4
    sumN_P2_small_pow_d F h n d_b d_d ℓ r_d_cut ≤
      12 * (2 : ℝ) ^ h.natDegree * (Fintype.card F : ℝ) ^ (h.natDegree + 1) *
        ((n : ℝ) + 1) ^ 4 * (Fintype.card F : ℝ) ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ)) := by
  intro m T_pow r_d_cut
  set q : ℝ := (Fintype.card F : ℝ)
  have hq4 : 4 ≤ Fintype.card F := by
    rw [hcard]
    exact le_trans (by decide : 4 ≤ 2 ^ 19) (Nat.pow_le_pow_right (by decide) ha)
  have hqpos : (0 : ℝ) < q := by simp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  have hq1 : (1 : ℝ) ≤ q := by simp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  have hq_ge4 : (4 : ℝ) ≤ q := by simp only [q]; exact_mod_cast hq4
  have hn_big : 1000000 ≤ n := le_trans (le_max_left _ _) hn
  have hn_h : 2000 * h.natDegree + 10000 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hnR : (1000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_big
  have hdd_nat : 100 * d_d ≤ 55 * n := by
    have : (100 * d_d : ℝ) ≤ (55 * n : ℝ) := by linarith
    exact_mod_cast this
  have hsum_nat : 1000 * (d_b + d_d) ≤ 969 * n := by
    have : (1000 * (d_b + d_d) : ℝ) ≤ (969 * n : ℝ) := by linarith
    exact_mod_cast this
  have hsum : d_b + d_d ≤ n := by omega
  have hm_nat : 31 * n ≤ 1000 * m := by omega
  -- Normalized ratios `(ab, ad, x)` and `aBits = a ≥ 19`.
  set aBits : ℝ := (a : ℝ)
  set ab : ℝ := (d_b : ℝ) / (n : ℝ)
  set ad : ℝ := (d_d : ℝ) / (n : ℝ)
  set x : ℝ := (ℓ : ℝ) / (n : ℝ)
  have haBits : (19 : ℝ) ≤ aBits := by simp only [aBits]; exact_mod_cast ha
  have hab0 : (0 : ℝ) ≤ ab := div_nonneg (Nat.cast_nonneg _) hn_pos.le
  have habd : ab ≤ ad := div_le_div_of_nonneg_right (by exact_mod_cast hbd) hn_pos.le
  have had : ad ≤ 55 / 100 := (div_le_iff₀ hn_pos).mpr hdd
  have hsum_ab : ab + ad ≤ 969 / 1000 := by
    rw [show ab + ad = ((d_b : ℝ) + (d_d : ℝ)) / (n : ℝ) by ring, div_le_iff₀ hn_pos]
    exact hsumR
  have hℓ_R : (3 / 1000 : ℝ) * (n : ℝ) ≤ (ℓ : ℝ) := by
    have h1 : (3 / 1000 : ℝ) * (n : ℝ) ≤ (Nat.ceil ((3 / 1000 : ℝ) * (n : ℝ)) : ℝ) :=
      Nat.le_ceil _
    have h2 : (Nat.ceil ((3 / 1000 : ℝ) * (n : ℝ)) : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ_lo
    linarith
  have hx : 3 / 1000 ≤ x := (le_div_iff₀ hn_pos).mpr hℓ_R
  have hℓ_pos : 1 ≤ ℓ := by
    have h1 : (1 : ℝ) ≤ (ℓ : ℝ) := by linarith
    exact_mod_cast h1
  -- Useful `r_d_cut` upper bound: `r_d_cut ≤ n / 8000 + 1`.
  have hT_lt : (T_pow : ℝ) < (m : ℝ) / 2000 + 1 := by
    have h1 : (T_pow : ℝ) < (1 / 500 : ℝ) * ((m : ℝ) / 4) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    linarith
  have hrd_R : (r_d_cut : ℝ) ≤ (n : ℝ) / 8000 + 1 := by
    have h1 : (4 * r_d_cut : ℕ) ≤ T_pow := Nat.mul_div_le T_pow 4
    have h1R : 4 * (r_d_cut : ℝ) ≤ (T_pow : ℝ) := by exact_mod_cast h1
    have hm_le : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show m ≤ n by omega)
    linarith
  have hrd_half_R : ((r_d_cut / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 16000 + 1 := by
    have h1 : 2 * (r_d_cut / 2) ≤ r_d_cut := Nat.mul_div_le r_d_cut 2
    have h1R : 2 * ((r_d_cut / 2 : ℕ) : ℝ) ≤ (r_d_cut : ℝ) := by exact_mod_cast h1
    linarith
  have hrd_le_n : r_d_cut ≤ n := by
    have : (r_d_cut : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast this
  have hhn_R : (h.natDegree : ℝ) ≤ (n : ℝ) / 2000 := by
    have : (2000 * h.natDegree : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2000 * h.natDegree ≤ n by omega)
    linarith
  -- Useful shorthand for the uniform prefactor `PrefU`.
  set PrefU : ℝ := 12 * (2 : ℝ) ^ h.natDegree * q ^ (h.natDegree + 1) * ((n : ℝ) + 1) ^ 4
  have hbase1_U : (1 : ℝ) ≤ (2 : ℝ) ^ h.natDegree * q ^ (h.natDegree + 1) * ((n : ℝ) + 1) ^ 4 :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hq1))
      (one_le_pow₀ (by linarith))
  have hPrefU_ge1 : (1 : ℝ) ≤ PrefU := by dsimp only [PrefU]; linarith
  have hqh_le_U : q ^ h.natDegree ≤ (2 : ℝ) ^ h.natDegree * q ^ (h.natDegree + 1) * ((n : ℝ) + 1) ^ 4 := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ h.natDegree := one_le_pow₀ (by norm_num)
    have h2 : q ^ h.natDegree ≤ q ^ (h.natDegree + 1) := pow_le_pow_right₀ hq1 (Nat.le_succ _)
    have h3 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 4 := one_le_pow₀ (by linarith)
    calc q ^ h.natDegree = 1 * q ^ h.natDegree * 1 := by ring
      _ ≤ (2 : ℝ) ^ h.natDegree * q ^ (h.natDegree + 1) * ((n : ℝ) + 1) ^ 4 :=
          mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3
            (by positivity) (by positivity)
  have hdb_eq : (d_b : ℝ) = (n : ℝ) * ab := by simp only [ab]; field_simp [hn_pos.ne']
  have hdd_eq : (d_d : ℝ) = (n : ℝ) * ad := by simp only [ad]; field_simp [hn_pos.ne']
  have hℓ_eq : (ℓ : ℝ) = (n : ℝ) * x := by simp only [x]; field_simp [hn_pos.ne']
  -- Apply the 5-bound covering theorem from `ThresholdArithmetic`!
  rcases lemma1_five_bound_cases haBits hab0 habd had hsum_ab hx with
    ⟨_, hbI⟩ | ⟨hx_du, _, hbII⟩ | ⟨_, hbIV⟩ | ⟨_, _, hbVI⟩ | ⟨hD_lo, had_sub_D, hbVII⟩
  · -- **Branch 1: Bound I**
    have h1 : sumN_P2_small_pow_d F h n d_b d_d ℓ r_d_cut ≤
        q ^ ((n + ℓ - min (2 * ℓ) (m / 2) : ℕ) : ℝ) :=
      (sumN_P2_small_pow_d_le_ne_zero h n d_b d_d ℓ r_d_cut).trans
        ((sumN_P2_ne_zero_le_sumN_P2 h n d_b d_d ℓ).trans (boundI_count_le hsum))
    have hexp : ((n + ℓ - min (2 * ℓ) (m / 2) : ℕ) : ℝ) ≤ (1 - 1 / 1000 : ℝ) * (n : ℝ) := by
      have hle_sub : min (2 * ℓ) (m / 2) ≤ n + ℓ := le_trans (min_le_right _ _) (by omega)
      rw [Nat.cast_sub hle_sub, Nat.cast_add, Nat.cast_min, Nat.cast_mul, Nat.cast_ofNat]
      have hm_cast : (m : ℝ) = (n : ℝ) * (1 - ab - ad) := by
        have : (m : ℝ) = (n : ℝ) - (d_b : ℝ) - (d_d : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        rw [this, hdb_eq, hdd_eq]; ring
      have hm2 : (n : ℝ) * (1 - ab - ad) / 2 - 1 / 2 ≤ ((m / 2 : ℕ) : ℝ) := by
        have hdiv : m ≤ 2 * (m / 2) + 1 := by omega
        have hdivR : (m : ℝ) ≤ 2 * ((m / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hdiv
        linarith
      unfold boundI at hbI
      have hb1 : -x ≤ -(3 / 1000 : ℝ) := (le_max_left _ _).trans hbI
      have hb2 : x - (1 - ab - ad) / 2 ≤ -(3 / 1000 : ℝ) := (le_max_right _ _).trans hbI
      rcases le_total (2 * (ℓ : ℝ)) ((m / 2 : ℕ) : ℝ) with hmin | hmin
      · rw [min_eq_left hmin]
        nlinarith only [hb1, hℓ_eq, hnR]
      · rw [min_eq_right hmin]
        nlinarith only [hb2, hm2, hℓ_eq, hnR]
    calc sumN_P2_small_pow_d F h n d_b d_d ℓ r_d_cut
        ≤ q ^ ((n + ℓ - min (2 * ℓ) (m / 2) : ℕ) : ℝ) := h1
      _ ≤ q ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ)) := Real.rpow_le_rpow_of_exponent_le hq1 hexp
      _ = 1 * q ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ)) := (one_mul _).symm
      _ ≤ PrefU * q ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hPrefU_ge1 (Real.rpow_nonneg hqpos.le _)
  · -- **Branch 2: Bound II***
    have h1 := (sumN_P2_small_pow_d_le_ne_zero h n d_b d_d ℓ r_d_cut).trans
      ((sumN_P2_ne_zero_le_sumN_P2 h n d_b d_d ℓ).trans (boundIIStar_count_le hh hbd hsum))
    unfold boundIIStar at hbII
    have hb1 : x - (ad - ab) ≤ -(3 / 1000 : ℝ) := (le_max_left _ _).trans hbII
    have hb2 : -x ≤ -(3 / 1000 : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hbII
    have hb3 : x - (1 - (ad - ab)) / 2 ≤ -(3 / 1000 : ℝ) :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hbII
    have hexp1 : ((n + ℓ - (d_d - d_b) : ℕ) : ℝ) ≤ (1 - 1 / 1000 : ℝ) * (n : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_sub hbd]
      nlinarith only [hb1, hdb_eq, hdd_eq, hℓ_eq, hnR]
    have hexp2 : ((n + ℓ - min (2 * ℓ) ((n - d_d + d_b) / 2) : ℕ) : ℝ) ≤
        (1 - 1 / 1000 : ℝ) * (n : ℝ) := by
      have hle_sub : min (2 * ℓ) ((n - d_d + d_b) / 2) ≤ n + ℓ :=
        le_trans (min_le_right _ _) (by omega)
      rw [Nat.cast_sub hle_sub, Nat.cast_add, Nat.cast_min, Nat.cast_mul, Nat.cast_ofNat]
      have hK2 : (n : ℝ) * (1 - (ad - ab)) / 2 - 1 / 2 ≤ (((n - d_d + d_b) / 2 : ℕ) : ℝ) := by
        have hdiv : n - d_d + d_b ≤ 2 * ((n - d_d + d_b) / 2) + 1 := by omega
        have hdivR : ((n - d_d + d_b : ℕ) : ℝ) ≤ 2 * (((n - d_d + d_b) / 2 : ℕ) : ℝ) + 1 := by
          exact_mod_cast hdiv
        have hc : ((n - d_d + d_b : ℕ) : ℝ) = (n : ℝ) - (d_d : ℝ) + (d_b : ℝ) := by
          rw [Nat.cast_add, Nat.cast_sub (by omega)]
        have hlin : (n : ℝ) - (d_d : ℝ) + (d_b : ℝ) = (n : ℝ) * (1 - (ad - ab)) := by
          rw [hdb_eq, hdd_eq]; ring
        linarith
      rcases le_total (2 * (ℓ : ℝ)) (((n - d_d + d_b) / 2 : ℕ) : ℝ) with hmin | hmin
      · rw [min_eq_left hmin]; nlinarith only [hb2, hℓ_eq, hnR]
      · rw [min_eq_right hmin]; nlinarith only [hb3, hK2, hℓ_eq, hnR]
    have hcoeff : (1 : ℝ) + 3 * (2 : ℝ) ^ h.natDegree * ((d_b : ℝ) + 1) * q ^ h.natDegree ≤ PrefU := by
      have hdb_le : (d_b : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 4 := by
        have h0 : (d_b : ℝ) + 1 ≤ (n : ℝ) + 1 := by
          have : (d_b : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show d_b ≤ n by omega)
          linarith
        have h1 : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 4 := by
          simpa [pow_one] using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1) (by decide : 1 ≤ 4)
        linarith
      have hqpow : q ^ h.natDegree ≤ q ^ (h.natDegree + 1) := pow_le_pow_right₀ hq1 (Nat.le_succ _)
      have hterm_le : (2 : ℝ) ^ h.natDegree * ((d_b : ℝ) + 1) * q ^ h.natDegree ≤
          (2 : ℝ) ^ h.natDegree * q ^ (h.natDegree + 1) * ((n : ℝ) + 1) ^ 4 := by
        have h1 : ((d_b : ℝ) + 1) * q ^ h.natDegree ≤ ((n : ℝ) + 1) ^ 4 * q ^ (h.natDegree + 1) :=
          mul_le_mul hdb_le hqpow (by positivity) (by positivity)
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ h.natDegree)
        linarith
      dsimp only [PrefU]
      linarith
    calc sumN_P2_small_pow_d F h n d_b d_d ℓ r_d_cut
        ≤ q ^ ((n + ℓ - (d_d - d_b) : ℕ) : ℝ) +
          3 * (2 : ℝ) ^ h.natDegree * ((d_b : ℝ) + 1) * q ^ h.natDegree *
            q ^ ((n + ℓ - min (2 * ℓ) ((n - d_d + d_b) / 2) : ℕ) : ℝ) := h1
      _ ≤ q ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ)) +
          3 * (2 : ℝ) ^ h.natDegree * ((d_b : ℝ) + 1) * q ^ h.natDegree *
            q ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ)) :=
          add_le_add (Real.rpow_le_rpow_of_exponent_le hq1 hexp1)
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 hexp2) (by positivity))
      _ = (1 + 3 * (2 : ℝ) ^ h.natDegree * ((d_b : ℝ) + 1) * q ^ h.natDegree) *
            q ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ)) := by ring
      _ ≤ PrefU * q ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hqpos.le _)
  · -- **Branch 3: Bound IV**
    have h1 := (sumN_P2_small_pow_d_le_ne_zero h n d_b d_d ℓ r_d_cut).trans
      (boundIV_count_le hq4 hh hbd hsum)
    unfold boundIV at hbIV
    have hexp : ((n + d_d - d_b : ℕ) : ℝ) - (ℓ : ℝ) ≤ (1 - 1 / 1000 : ℝ) * (n : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add]
      nlinarith only [hbIV, hdb_eq, hdd_eq, hℓ_eq, hnR]
    have hcoeff : 2 * q ^ h.natDegree ≤ PrefU := by
      have hnn : (0 : ℝ) ≤ q ^ h.natDegree := by positivity
      have hr : PrefU = 12 * ((2 : ℝ) ^ h.natDegree * q ^ (h.natDegree + 1) * ((n : ℝ) + 1) ^ 4) := by
        dsimp only [PrefU]; ring
      linarith only [hqh_le_U, hnn, hr]
    calc sumN_P2_small_pow_d F h n d_b d_d ℓ r_d_cut
        ≤ 2 * q ^ h.natDegree * q ^ (((n + d_d - d_b : ℕ) : ℝ) - (ℓ : ℝ)) := h1
      _ ≤ 2 * q ^ h.natDegree * q ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 hexp) (by positivity)
      _ ≤ PrefU * q ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hqpos.le _)
  · -- **Branch 4: Bound VI**
    have h1 := (sumN_P2_small_pow_d_le_ne_zero h n d_b d_d ℓ r_d_cut).trans
      (boundVI_count_le hh hbd hsum hℓ_pos)
    -- Term 1 exponent: `n - (n - d_d + d_b) / 2 ≤ (1 - 1/1000) * n`.
    have hexp1 : ((n - (n - d_d + d_b) / 2 : ℕ) : ℝ) ≤ (1 - 1 / 1000 : ℝ) * (n : ℝ) := by
      have hle : (n - d_d + d_b) / 2 ≤ n := by omega
      rw [Nat.cast_sub hle]
      have hdiv : n - d_d + d_b ≤ 2 * ((n - d_d + d_b) / 2) + 1 := by omega
      have hdivR : ((n - d_d + d_b : ℕ) : ℝ) ≤ 2 * (((n - d_d + d_b) / 2 : ℕ) : ℝ) + 1 := by
        exact_mod_cast hdiv
      have hc : ((n - d_d + d_b : ℕ) : ℝ) = (n : ℝ) - (d_d : ℝ) + (d_b : ℝ) := by
        rw [Nat.cast_add, Nat.cast_sub (by omega)]
      have hdb0 : (0 : ℝ) ≤ (d_b : ℝ) := Nat.cast_nonneg _
      linarith
    -- Term 2: convert `(2 : ℝ) ^ (...)` to `q ^ (... / aBits)` and bound the total exponent by `(1 - 1/1000) * n`.
    set E2 : ℕ := min ℓ ((n - d_d + d_b) / 2) + (d_d - n / 2)
    have hpow2 : (2 : ℝ) ^ E2 = q ^ ((E2 : ℝ) / aBits) := by
      rw [← Real.rpow_natCast (2 : ℝ) E2]
      exact two_rpow_eq_card_rpow (F := F) hcard (by omega) (E2 : ℝ)
    have hexp2 : (n : ℝ) + max (((n - d_d + d_b) / 2 : ℕ) : ℝ) (ℓ : ℝ) - 2 * (ℓ : ℝ) +
        (E2 : ℝ) / aBits ≤ (1 - 1 / 1000 : ℝ) * (n : ℝ) := by
      set K2 : ℝ := (1 - (ad - ab)) / 2
      have hK2_le : (((n - d_d + d_b) / 2 : ℕ) : ℝ) ≤ (n : ℝ) * K2 := by
        have hdiv : 2 * ((n - d_d + d_b) / 2) ≤ n - d_d + d_b := Nat.mul_div_le _ 2
        have hdivR : 2 * (((n - d_d + d_b) / 2 : ℕ) : ℝ) ≤ ((n - d_d + d_b : ℕ) : ℝ) := by
          exact_mod_cast hdiv
        have hc : ((n - d_d + d_b : ℕ) : ℝ) = (n : ℝ) - (d_d : ℝ) + (d_b : ℝ) := by
          rw [Nat.cast_add, Nat.cast_sub (by omega)]
        have : (n : ℝ) * K2 = ((n : ℝ) - (d_d : ℝ) + (d_b : ℝ)) / 2 := by
          simp only [K2]; rw [hdb_eq, hdd_eq]; ring
        linarith
      have hmax_le : max (((n - d_d + d_b) / 2 : ℕ) : ℝ) (ℓ : ℝ) - 2 * (ℓ : ℝ) ≤
          (n : ℝ) * max (K2 - 2 * x) (-x) := by
        rw [sub_le_iff_le_add]
        refine max_le ?_ ?_
        · have h := le_max_left (K2 - 2 * x) (-x)
          nlinarith only [h, hK2_le, hℓ_eq, hn_pos]
        · have h := le_max_right (K2 - 2 * x) (-x)
          nlinarith only [h, hℓ_eq, hn_pos]
      have hmin_le : ((min ℓ ((n - d_d + d_b) / 2) : ℕ) : ℝ) ≤ (n : ℝ) * min x K2 := by
        rw [Nat.cast_min, mul_min_of_nonneg _ _ hn_pos.le]
        exact min_le_min (le_of_eq hℓ_eq) hK2_le
      have hdelta_le : ((d_d - n / 2 : ℕ) : ℝ) ≤ (n : ℝ) * max 0 (ad - 1 / 2) + 1 / 2 := by
        by_cases hd_le : d_d ≤ n / 2
        · have h0 : d_d - n / 2 = 0 := Nat.sub_eq_zero_of_le hd_le
          rw [h0, Nat.cast_zero]
          have hnn : 0 ≤ (n : ℝ) * max (0 : ℝ) (ad - 1 / 2) :=
            mul_nonneg hn_pos.le (le_max_left _ _)
          linarith
        · have hlt : n / 2 ≤ d_d := by omega
          rw [Nat.cast_sub hlt]
          have hdiv : n ≤ 2 * (n / 2) + 1 := by omega
          have hdivR : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hdiv
          have hm : ad - 1 / 2 ≤ max (0 : ℝ) (ad - 1 / 2) := le_max_right _ _
          nlinarith only [hdivR, hm, hdd_eq, hn_pos]
      have hE2_le : (E2 : ℝ) ≤ (n : ℝ) * (min x K2 + max 0 (ad - 1 / 2)) + 1 / 2 := by
        dsimp only [E2]
        rw [Nat.cast_add]
        linarith
      have hdiv_le : (E2 : ℝ) / aBits ≤
          (n : ℝ) * ((min x K2 + max 0 (ad - 1 / 2)) / aBits) + 1 / 2 := by
        have ha_pos : (0 : ℝ) < aBits := by linarith
        rw [div_le_iff₀ ha_pos]
        have hmul : (n : ℝ) * ((min x K2 + max 0 (ad - 1 / 2)) / aBits) * aBits =
            (n : ℝ) * (min x K2 + max 0 (ad - 1 / 2)) := by
          field_simp [ha_pos.ne']
        nlinarith only [hE2_le, hmul, haBits]
      unfold boundVI at hbVI
      dsimp only at hbVI
      change max (K2 - 2 * x) (-x) + (min x K2 + max 0 (ad - 1 / 2)) / aBits ≤ -(3 / 1000) at hbVI
      nlinarith only [hmax_le, hdiv_le, hbVI, hnR]
    have hcoeff : (n : ℝ) * ((d_b : ℝ) + 1) * q ^ h.natDegree +
        ((n : ℝ) + 1) ^ 4 * q * (2 : ℝ) ^ (h.natDegree / 2 + 2) ≤ PrefU := by
      have h1 : (n : ℝ) * ((d_b : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ 4 := by
        have hdb_n : (d_b : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show d_b ≤ n by omega)
        have hsq : (n : ℝ) * ((d_b : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ 2 := by
          have : (n : ℝ) * ((d_b : ℝ) + 1) ≤ ((n : ℝ) + 1) * ((n : ℝ) + 1) :=
            mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
          simpa [sq] using this
        have h24 : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 4 :=
          pow_le_pow_right₀ (by linarith) (by decide : 2 ≤ 4)
        linarith
      have h2 : q ^ h.natDegree ≤ (2 : ℝ) ^ h.natDegree * q ^ (h.natDegree + 1) := by
        have ha1 : (1 : ℝ) ≤ (2 : ℝ) ^ h.natDegree := one_le_pow₀ (by norm_num)
        have ha2 : q ^ h.natDegree ≤ q ^ (h.natDegree + 1) := pow_le_pow_right₀ hq1 (Nat.le_succ _)
        calc q ^ h.natDegree = 1 * q ^ h.natDegree := (one_mul _).symm
          _ ≤ (2 : ℝ) ^ h.natDegree * q ^ (h.natDegree + 1) :=
              mul_le_mul ha1 ha2 (by positivity) (by positivity)
      have ht1 : (n : ℝ) * ((d_b : ℝ) + 1) * q ^ h.natDegree ≤
          (2 : ℝ) ^ h.natDegree * q ^ (h.natDegree + 1) * ((n : ℝ) + 1) ^ 4 := by
        have := mul_le_mul h1 h2 (by positivity) (by positivity)
        linarith
      have h3 : (2 : ℝ) ^ (h.natDegree / 2 + 2) ≤ 4 * (2 : ℝ) ^ h.natDegree := by
        rw [pow_add]
        have hle : (2 : ℝ) ^ (h.natDegree / 2) ≤ (2 : ℝ) ^ h.natDegree :=
          pow_le_pow_right₀ (by norm_num) (Nat.div_le_self _ _)
        linarith
      have h4 : q ≤ q ^ (h.natDegree + 1) := by
        simpa [pow_one] using pow_le_pow_right₀ hq1 (show 1 ≤ h.natDegree + 1 by omega)
      have ht2 : ((n : ℝ) + 1) ^ 4 * q * (2 : ℝ) ^ (h.natDegree / 2 + 2) ≤
          4 * (2 : ℝ) ^ h.natDegree * q ^ (h.natDegree + 1) * ((n : ℝ) + 1) ^ 4 := by
        have hmul := mul_le_mul h4 h3 (by positivity) (by positivity)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ 4)
        linarith
      dsimp only [PrefU]
      linarith
    have hterm2_eq : ((n : ℝ) + 1) ^ 4 * q * (2 : ℝ) ^ (h.natDegree / 2 + 2) *
          q ^ ((n : ℝ) + max (((n - d_d + d_b) / 2 : ℕ) : ℝ) (ℓ : ℝ) - 2 * (ℓ : ℝ)) *
          (2 : ℝ) ^ E2 =
        ((n : ℝ) + 1) ^ 4 * q * (2 : ℝ) ^ (h.natDegree / 2 + 2) *
          q ^ ((n : ℝ) + max (((n - d_d + d_b) / 2 : ℕ) : ℝ) (ℓ : ℝ) - 2 * (ℓ : ℝ) +
            (E2 : ℝ) / aBits) := by
      rw [hpow2, mul_assoc, ← Real.rpow_add hqpos]
    calc sumN_P2_small_pow_d F h n d_b d_d ℓ r_d_cut
        ≤ (n : ℝ) * ((d_b : ℝ) + 1) * q ^ h.natDegree * q ^ (n - (n - d_d + d_b) / 2) +
          ((n : ℝ) + 1) ^ 4 * q * (2 : ℝ) ^ (h.natDegree / 2 + 2) *
            q ^ ((n : ℝ) + max (((n - d_d + d_b) / 2 : ℕ) : ℝ) (ℓ : ℝ) - 2 * (ℓ : ℝ)) *
            (2 : ℝ) ^ E2 := h1
      _ = (n : ℝ) * ((d_b : ℝ) + 1) * q ^ h.natDegree * q ^ ((n - (n - d_d + d_b) / 2 : ℕ) : ℝ) +
          ((n : ℝ) + 1) ^ 4 * q * (2 : ℝ) ^ (h.natDegree / 2 + 2) *
            q ^ ((n : ℝ) + max (((n - d_d + d_b) / 2 : ℕ) : ℝ) (ℓ : ℝ) - 2 * (ℓ : ℝ) +
              (E2 : ℝ) / aBits) := by
          rw [Real.rpow_natCast, hterm2_eq]
      _ ≤ (n : ℝ) * ((d_b : ℝ) + 1) * q ^ h.natDegree * q ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ)) +
          ((n : ℝ) + 1) ^ 4 * q * (2 : ℝ) ^ (h.natDegree / 2 + 2) *
            q ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ)) :=
          add_le_add
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 hexp1) (by positivity))
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 hexp2) (by positivity))
      _ = ((n : ℝ) * ((d_b : ℝ) + 1) * q ^ h.natDegree +
            ((n : ℝ) + 1) ^ 4 * q * (2 : ℝ) ^ (h.natDegree / 2 + 2)) *
            q ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ)) := by ring
      _ ≤ PrefU * q ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hqpos.le _)
  · -- **Branch 5: Bound VII (with Bound IV fallback)**
    exact sum3_large_prime_branch5_le hcard ha hAS hh hn hbd hdd hsumR hℓ_lo hD_lo had_sub_D hbVII

/-- **Combined Lemma 1 Master Corollary (`sum3_large_prime_exceptional_le`):**
over any characteristic-2 finite field `F` with `|F| = 2 ^ a ≥ 2 ^ 19` satisfying the
Artin–Schreier Vandermonde bound `ASVandermondeBound F a`, for any nonzero `h : F[X]` there
exist `δ_L1 > 0` (explicitly `1 / 1000000`) and `C_h > 0` such that for all `(n, d_b, d_d)` in the
Sum 3 domain (`d_b ≤ d_d`, `d_d ≤ 0.55 n`, `d_b + d_d ≤ 0.969 n`), the number of Sum 3 quadruples
with `(powPart (wronskianSqrt d a)).natDegree ≥ (1 / 500) * ((n - d_b - d_d) / 4)` is at most
`C_h * (n + 1) ^ 5 * |F| ^ ((1 - δ_L1) * n)`. -/
theorem sum3_large_prime_exceptional_le {a : ℕ} (hcard : Fintype.card F = 2 ^ a)
    (ha : 19 ≤ a) (hAS : ASVandermondeBound F a) {h : F[X]} (hh : h ≠ 0) :
    ∃ (δ_L1 : ℝ) (C_h : ℝ), 0 < δ_L1 ∧ 0 < C_h ∧
      ∀ (n d_b d_d : ℕ),
        d_b ≤ d_d →
        (d_d : ℝ) ≤ (55 / 100 : ℝ) * (n : ℝ) →
        (d_b : ℝ) + (d_d : ℝ) ≤ (969 / 1000 : ℝ) * (n : ℝ) →
        (Set.ncard {q ∈ sum3Quads F h n d_b d_d |
          (1 / 500 : ℝ) * (((n - d_b - d_d : ℕ) : ℝ) / 4) ≤
            ((powPart (wronskianSqrt q.2.2.2 q.1)).natDegree : ℝ)} : ℝ) ≤
          C_h * ((n : ℝ) + 1) ^ 5 * (Fintype.card F : ℝ) ^ ((1 - δ_L1) * (n : ℝ)) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq4 : 4 ≤ Fintype.card F := by
    rw [hcard]
    exact le_trans (by decide : 4 ≤ 2 ^ 19) (Nat.pow_le_pow_right (by decide) ha)
  have hqpos : (0 : ℝ) < q := by simp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  have hq1 : (1 : ℝ) ≤ q := by simp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  set N₀ : ℕ := max 1000000 (2000 * h.natDegree + 10000)
  set δ_L1 : ℝ := 1 / 1000000
  set C_h : ℝ := max (q ^ N₀) (24 * (2 : ℝ) ^ h.natDegree * q ^ (h.natDegree + 1))
  have hCh_pos : 0 < C_h := lt_of_lt_of_le (pow_pos hqpos N₀) (le_max_left _ _)
  refine ⟨δ_L1, C_h, by positivity, hCh_pos, fun n d_b d_d hbd hdd hsumR ↦ ?_⟩
  have hsum : d_b + d_d ≤ n := by
    have : (1000 * (d_b + d_d) : ℝ) ≤ (969 * n : ℝ) := by linarith
    have hnat : 1000 * (d_b + d_d) ≤ 969 * n := by exact_mod_cast this
    omega
  set E := {q ∈ sum3Quads F h n d_b d_d |
    (1 / 500 : ℝ) * (((n - d_b - d_d : ℕ) : ℝ) / 4) ≤
      ((powPart (wronskianSqrt q.2.2.2 q.1)).natDegree : ℝ)}
  by_cases hn_lt : n < N₀
  · -- Small `n < N₀`: trivial `q ^ n ≤ q ^ N₀ * q ^ ((1 - δ_L1) * n)`.
    have hsub : E ⊆ sum3Quads F h n d_b d_d := fun _ hq ↦ hq.1
    have hnat : Set.ncard E ≤ Fintype.card F ^ n :=
      (Set.ncard_le_ncard hsub (sum3Quads_finite h n d_b d_d)).trans (ncard_sum3Quads_le hsum)
    have hreal : (Set.ncard E : ℝ) ≤ q ^ (n : ℝ) := by
      rw [Real.rpow_natCast]; simp only [q]; exact_mod_cast hnat
    have hpoly1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 5 := one_le_pow₀ (by linarith)
    have hqN : q ^ (δ_L1 * (n : ℝ)) ≤ C_h := by
      calc q ^ (δ_L1 * (n : ℝ))
          ≤ q ^ (N₀ : ℝ) := Real.rpow_le_rpow_of_exponent_le hq1 (by
              have : (n : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast (le_of_lt hn_lt)
              dsimp only [δ_L1]; linarith)
        _ = q ^ N₀ := Real.rpow_natCast q N₀
        _ ≤ C_h := le_max_left _ _
    calc (Set.ncard E : ℝ)
        ≤ q ^ (n : ℝ) := hreal
      _ = q ^ (δ_L1 * (n : ℝ)) * q ^ ((1 - δ_L1) * (n : ℝ)) := by
          rw [← Real.rpow_add hqpos]; congr 1; ring
      _ = q ^ (δ_L1 * (n : ℝ)) * 1 * q ^ ((1 - δ_L1) * (n : ℝ)) := by ring
      _ ≤ C_h * ((n : ℝ) + 1) ^ 5 * q ^ ((1 - δ_L1) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hqN hpoly1 (by norm_num) hCh_pos.le) (Real.rpow_nonneg hqpos.le _)
  · -- Large `N₀ ≤ n`: 4-piece decomposition into `powPart d`, small primes, `P ∣ b`, and 5-bound coprime!
    have hn : N₀ ≤ n := Nat.le_of_not_lt hn_lt
    have hn_big : 1000000 ≤ n := le_trans (le_max_left _ _) hn
    have hn_h : 2000 * h.natDegree + 10000 ≤ n := le_trans (le_max_right _ _) hn
    have hnR : (1000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_big
    set m : ℕ := n - d_b - d_d
    have hm_nat : 31 * n ≤ 1000 * m := by
      have : (1000 * (d_b + d_d) : ℝ) ≤ (969 * n : ℝ) := by linarith
      have hnat : 1000 * (d_b + d_d) ≤ 969 * n := by exact_mod_cast this
      omega
    set T_pow : ℕ := Nat.ceil ((1 / 500 : ℝ) * ((m : ℝ) / 4))
    set r_d_cut : ℕ := T_pow / 4
    set L_cut : ℕ := Nat.ceil ((3 / 1000 : ℝ) * (n : ℝ))
    have hT_ge : (m : ℝ) / 2000 ≤ (T_pow : ℝ) := by
      have := Nat.le_ceil ((1 / 500 : ℝ) * ((m : ℝ) / 4)); linarith
    have hT_lt : (T_pow : ℝ) < (m : ℝ) / 2000 + 1 := by
      have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (1 / 500 : ℝ) * ((m : ℝ) / 4)); linarith
    have hT_16 : 16 ≤ T_pow := by
      have hmR : (31000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 31000 ≤ m by omega)
      have h1 : (15 : ℝ) < (T_pow : ℝ) := by linarith
      have h2 : 15 < T_pow := by exact_mod_cast h1
      omega
    have hL_ge : (3 / 1000 : ℝ) * (n : ℝ) ≤ (L_cut : ℝ) := Nat.le_ceil _
    have hL_lt : (L_cut : ℝ) < (3 / 1000 : ℝ) * (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hh_lt_L : h.natDegree < L_cut := by
      have h1 : (h.natDegree : ℝ) < (L_cut : ℝ) := by
        have h2 : (2000 * h.natDegree + 10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_h
        linarith
      exact_mod_cast h1
    have hrd_le_2L : r_d_cut ≤ 2 * L_cut := by
      have h1 : (4 * r_d_cut : ℕ) ≤ T_pow := Nat.mul_div_le T_pow 4
      have h1R : 4 * (r_d_cut : ℝ) ≤ (T_pow : ℝ) := by exact_mod_cast h1
      have hm_le : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show m ≤ n by omega)
      have h2 : (r_d_cut : ℝ) ≤ 2 * (L_cut : ℝ) := by linarith
      exact_mod_cast h2
    have hTL : T_pow + 3 * L_cut ≤ m / 2 := by
      have hm2 : (m : ℝ) / 2 - 1 / 2 ≤ ((m / 2 : ℕ) : ℝ) := by
        have hdiv : m ≤ 2 * (m / 2) + 1 := by omega
        have hdivR : (m : ℝ) ≤ 2 * ((m / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hdiv
        linarith
      have hm_n : (31 / 1000 : ℝ) * (n : ℝ) ≤ (m : ℝ) := by
        have : (31 * n : ℝ) ≤ (1000 * m : ℝ) := by exact_mod_cast hm_nat
        linarith
      have hm_le : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show m ≤ n by omega)
      have hR : ((T_pow + 3 * L_cut : ℕ) : ℝ) ≤ ((m / 2 : ℕ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast hR
    -- Define the 4 covering pieces of `E`:
    let E₁ := {q ∈ sum3Quads F h n d_b d_d | r_d_cut ≤ (powPart q.2.2.2).natDegree}
    let E₂ := {q ∈ sum3Quads F h n d_b d_d |
      (powPart q.2.2.2).natDegree < r_d_cut ∧
      T_pow ≤ (powPart (wronskianSqrt q.2.2.2 q.1)).natDegree ∧
      ∀ P ∈ primes F, P ^ 2 ∣ wronskianSqrt q.2.2.2 q.1 → P.natDegree ≤ L_cut}
    let E₃ₐ := ⋃ ℓ ∈ (Finset.Icc (L_cut + 1) n : Set ℕ),
      ⋃ P ∈ (primesOfDegCoprime F h ℓ : Set F[X]),
        {q ∈ sum3Quads F h n d_b d_d |
          P ∣ q.2.1 ∧ IsCoprime P q.2.2.2 ∧ P ^ 2 ∣ wronskianSqrt q.2.2.2 q.1}
    let E₃b := ⋃ ℓ ∈ (Finset.Icc (L_cut + 1) n : Set ℕ),
      ⋃ P ∈ (primesOfDegCoprime F h ℓ : Set F[X]),
        {q ∈ sum3Quads F h n d_b d_d |
          (powPart q.2.2.2).natDegree < r_d_cut ∧ IsCoprime P (q.2.1 * q.2.2.2) ∧
          wronskianSqrt q.2.2.2 q.1 ≠ 0 ∧ P ^ 2 ∣ wronskianSqrt q.2.2.2 q.1}
    have hcov : E ⊆ ((E₁ ∪ E₂) ∪ E₃ₐ) ∪ E₃b := by
      rintro ⟨a', b', c', d'⟩ ⟨hq, hpowR⟩
      have hT_le : T_pow ≤ (powPart (wronskianSqrt d' a')).natDegree :=
        Nat.ceil_le.mpr hpowR
      by_cases hrd_ge : r_d_cut ≤ (powPart d').natDegree
      · exact Or.inl (Or.inl (Or.inl ⟨hq, hrd_ge⟩))
      · have hrd_lt : (powPart d').natDegree < r_d_cut := Nat.lt_of_not_ge hrd_ge
        by_cases hsmall : ∀ P ∈ primes F, P ^ 2 ∣ wronskianSqrt d' a' → P.natDegree ≤ L_cut
        · exact Or.inl (Or.inl (Or.inr ⟨hq, hrd_lt, hT_le, hsmall⟩))
        · push Not at hsmall
          obtain ⟨P, hPpr, hP2, hPdeg_gt⟩ := hsmall
          have hQne : wronskianSqrt d' a' ≠ 0 := by
            intro h0
            rw [h0, powPart_zero, Polynomial.natDegree_one] at hT_le
            omega
          have hPdeg_le_n : P.natDegree ≤ n := by
            have h1 := Polynomial.natDegree_le_of_dvd hP2 hQne
            rw [Polynomial.natDegree_pow] at h1
            have h2 := natDegree_wronskianSqrt_le_n hbd hsum hq
            omega
          have hP_cop_h : IsCoprime P h :=
            isCoprime_of_mem_primes_natDegree_gt hPpr hh (lt_trans hh_lt_L hPdeg_gt)
          have hP_mem : P ∈ primesOfDegCoprime F h P.natDegree :=
            mem_primesOfDegCoprime.mpr ⟨hPpr, rfl, hP_cop_h⟩
          have hℓ_mem : P.natDegree ∈ Finset.Icc (L_cut + 1) n :=
            Finset.mem_Icc.mpr ⟨hPdeg_gt, hPdeg_le_n⟩
          have hP_cop_d : IsCoprime P d' := by
            rcases dvd_or_isCoprime_of_mem_primes hPpr d' with hPd | hcop
            · exfalso
              have hP_dvd_Q : P ∣ wronskianSqrt d' a' := (dvd_pow_self P (by decide : 2 ≠ 0)).trans hP2
              rcases dvd_h_or_sq_dvd_d_of_dvd_d_and_dvd_wronskianSqrt hq.2.2.2.2.1 hPpr hPd hP_dvd_Q with
                hPh | hP2d
              · exact hPpr.2.not_isUnit (hP_cop_h.isUnit_of_dvd' dvd_rfl hPh)
              · have hle : 2 * P.natDegree ≤ (powPart d').natDegree :=
                  two_mul_natDegree_le_powPart_of_sq_dvd hPpr hq.2.2.2.1.1 hP2d
                omega
            · exact hcop
          rcases dvd_or_isCoprime_of_mem_primes hPpr b' with hPb | hP_cop_b
          · refine Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨P.natDegree, hℓ_mem,
              Set.mem_iUnion₂.mpr ⟨P, hP_mem, hq, hPb, hP_cop_d, hP2⟩⟩))
          · refine Or.inr (Set.mem_iUnion₂.mpr ⟨P.natDegree, hℓ_mem,
              Set.mem_iUnion₂.mpr ⟨P, hP_mem, hq, hrd_lt, hP_cop_b.mul_right hP_cop_d, hQne, hP2⟩⟩)
    -- Finiteness of all 4 pieces (all subsets of `sum3Quads`).
    have hE₁_fin : E₁.Finite := (sum3Quads_finite h n d_b d_d).subset fun _ hx ↦ hx.1
    have hE₂_fin : E₂.Finite := (sum3Quads_finite h n d_b d_d).subset fun _ hx ↦ hx.1
    have hE₃ₐ_fin : E₃ₐ.Finite :=
      (Finset.Icc (L_cut + 1) n).finite_toSet.biUnion fun ℓ _ ↦
        (primesOfDegCoprime F h ℓ).finite_toSet.biUnion fun _ _ ↦
          (sum3Quads_finite h n d_b d_d).subset fun _ hx ↦ hx.1
    have hE₃b_fin : E₃b.Finite :=
      (Finset.Icc (L_cut + 1) n).finite_toSet.biUnion fun ℓ _ ↦
        (primesOfDegCoprime F h ℓ).finite_toSet.biUnion fun _ _ ↦
          (sum3Quads_finite h n d_b d_d).subset fun _ hx ↦ hx.1
    have hsplit_nat : Set.ncard E ≤ Set.ncard E₁ + Set.ncard E₂ + Set.ncard E₃ₐ + Set.ncard E₃b := by
      have h1 := Set.ncard_le_ncard hcov (((hE₁_fin.union hE₂_fin).union hE₃ₐ_fin).union hE₃b_fin)
      have h2 := Set.ncard_union_le ((E₁ ∪ E₂) ∪ E₃ₐ) E₃b
      have h3 := Set.ncard_union_le (E₁ ∪ E₂) E₃ₐ
      have h4 := Set.ncard_union_le E₁ E₂
      omega
    have hsplitR : (Set.ncard E : ℝ) ≤
        (Set.ncard E₁ : ℝ) + (Set.ncard E₂ : ℝ) + (Set.ncard E₃ₐ : ℝ) + (Set.ncard E₃b : ℝ) := by
      exact_mod_cast hsplit_nat
    -- Bound Piece 1: `E₁` (`powPart d ≥ r_d_cut`).
    have hB₁ : (Set.ncard E₁ : ℝ) ≤ 4 * q ^ ((1 - δ_L1) * (n : ℝ)) := by
      have h1 := ncard_sum3_powPart_d_ge_le hq4 hsum r_d_cut (h := h)
      have hexp : (n : ℝ) - (r_d_cut : ℝ) / 2 ≤ (1 - δ_L1) * (n : ℝ) := by
        have h4r : T_pow < 4 * r_d_cut + 4 := by omega
        have h4rR : (T_pow : ℝ) < 4 * (r_d_cut : ℝ) + 4 := by exact_mod_cast h4r
        have hm_n : (31 / 1000 : ℝ) * (n : ℝ) ≤ (m : ℝ) := by
          have : (31 * n : ℝ) ≤ (1000 * m : ℝ) := by exact_mod_cast hm_nat
          linarith
        dsimp only [δ_L1]
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 hexp) (by norm_num))
    -- Bound Piece 2: `E₂` (all prime-square factors of `Q₁` have deg `≤ L_cut`).
    have hB₂ : (Set.ncard E₂ : ℝ) ≤ 4 * q ^ h.natDegree * q ^ ((1 - δ_L1) * (n : ℝ)) := by
      have h1 := ncard_sum3_small_primes_powPart_ge_le hq4 hh hsum (r_d_cut := r_d_cut)
        (T_pow := T_pow) (L_cut := L_cut) (by omega) hTL
      have hexp : (r_d_cut : ℝ) + ((n : ℝ) - (T_pow : ℝ) / 2) ≤ (1 - δ_L1) * (n : ℝ) := by
        have h4r : 4 * r_d_cut ≤ T_pow := Nat.mul_div_le T_pow 4
        have h4rR : 4 * (r_d_cut : ℝ) ≤ (T_pow : ℝ) := by exact_mod_cast h4r
        have hm_n : (31 / 1000 : ℝ) * (n : ℝ) ≤ (m : ℝ) := by
          have : (31 * n : ℝ) ≤ (1000 * m : ℝ) := by exact_mod_cast hm_nat
          linarith
        dsimp only [δ_L1]
        linarith
      calc (Set.ncard E₂ : ℝ)
          ≤ 4 * q ^ ((h.natDegree + r_d_cut : ℕ) : ℝ) * q ^ ((n : ℝ) - (T_pow : ℝ) / 2) := h1
        _ = 4 * q ^ h.natDegree * (q ^ (r_d_cut : ℝ) * q ^ ((n : ℝ) - (T_pow : ℝ) / 2)) := by
            rw [Nat.cast_add, Real.rpow_add hqpos, Real.rpow_natCast]; ring
        _ = 4 * q ^ h.natDegree * q ^ ((r_d_cut : ℝ) + ((n : ℝ) - (T_pow : ℝ) / 2)) := by
            rw [← Real.rpow_add hqpos]
        _ ≤ 4 * q ^ h.natDegree * q ^ ((1 - δ_L1) * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 hexp) (by positivity)
    -- Bound Piece 3a: `E₃ₐ` (`P ∣ b`, `IsCoprime P d`).
    have hB₃ₐ : (Set.ncard E₃ₐ : ℝ) ≤ ((n : ℝ) + 1) * q ^ ((1 - δ_L1) * (n : ℝ)) := by
      have hff_l : ∀ ℓ ∈ Finset.Icc (L_cut + 1) n,
          (⋃ P ∈ (primesOfDegCoprime F h ℓ : Set F[X]),
            {q ∈ sum3Quads F h n d_b d_d |
              P ∣ q.2.1 ∧ IsCoprime P q.2.2.2 ∧ P ^ 2 ∣ wronskianSqrt q.2.2.2 q.1}).Finite :=
        fun ℓ _ ↦ (primesOfDegCoprime F h ℓ).finite_toSet.biUnion fun _ _ ↦
          (sum3Quads_finite h n d_b d_d).subset fun _ hx ↦ hx.1
      have hnat : Set.ncard E₃ₐ ≤ ∑ ℓ ∈ Finset.Icc (L_cut + 1) n,
          Fintype.card F ^ (n - min (2 * ℓ) (m / 2)) := by
        calc Set.ncard E₃ₐ
            ≤ ∑ ℓ ∈ Finset.Icc (L_cut + 1) n,
                Set.ncard (⋃ P ∈ (primesOfDegCoprime F h ℓ : Set F[X]),
                  {q ∈ sum3Quads F h n d_b d_d |
                    P ∣ q.2.1 ∧ IsCoprime P q.2.2.2 ∧ P ^ 2 ∣ wronskianSqrt q.2.2.2 q.1}) :=
              ncard_biUnion_finset_le' _ _ hff_l
          _ ≤ ∑ ℓ ∈ Finset.Icc (L_cut + 1) n,
                ∑ P ∈ primesOfDegCoprime F h ℓ,
                  Set.ncard {q ∈ sum3Quads F h n d_b d_d |
                    P ∣ q.2.1 ∧ IsCoprime P q.2.2.2 ∧ P ^ 2 ∣ wronskianSqrt q.2.2.2 q.1} :=
              Finset.sum_le_sum fun ℓ _ ↦ ncard_biUnion_finset_le' _ _ fun _ _ ↦
                (sum3Quads_finite h n d_b d_d).subset fun _ hx ↦ hx.1
          _ ≤ ∑ ℓ ∈ Finset.Icc (L_cut + 1) n, Fintype.card F ^ (n - min (2 * ℓ) (m / 2)) :=
              Finset.sum_le_sum fun ℓ _ ↦ ncard_sum3_P_dvd_b_le hsum
      have hreal : (Set.ncard E₃ₐ : ℝ) ≤
          ∑ ℓ ∈ Finset.Icc (L_cut + 1) n, q ^ ((n - min (2 * ℓ) (m / 2) : ℕ) : ℝ) := by
        simp only [Real.rpow_natCast, q]; exact_mod_cast hnat
      have hterm : ∀ ℓ ∈ Finset.Icc (L_cut + 1) n,
          q ^ ((n - min (2 * ℓ) (m / 2) : ℕ) : ℝ) ≤ q ^ ((1 - δ_L1) * (n : ℝ)) := by
        intro ℓ hℓ
        have hℓ_gt : L_cut < ℓ := (Finset.mem_Icc.mp hℓ).1
        refine Real.rpow_le_rpow_of_exponent_le hq1 ?_
        have hle : min (2 * ℓ) (m / 2) ≤ n := le_trans (min_le_right _ _) (by omega)
        rw [Nat.cast_sub hle, Nat.cast_min, Nat.cast_mul, Nat.cast_ofNat]
        have h2ℓ : (6 / 1000 : ℝ) * (n : ℝ) ≤ 2 * (ℓ : ℝ) := by
          have : (L_cut : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ_gt
          linarith
        have hm2 : (6 / 1000 : ℝ) * (n : ℝ) ≤ ((m / 2 : ℕ) : ℝ) := by
          have hdiv : m ≤ 2 * (m / 2) + 1 := by omega
          have hdivR : (m : ℝ) ≤ 2 * ((m / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hdiv
          have hm_n : (31 / 1000 : ℝ) * (n : ℝ) ≤ (m : ℝ) := by
            have : (31 * n : ℝ) ≤ (1000 * m : ℝ) := by exact_mod_cast hm_nat
            linarith
          linarith
        have hmin_ge : (6 / 1000 : ℝ) * (n : ℝ) ≤ min (2 * (ℓ : ℝ)) ((m / 2 : ℕ) : ℝ) :=
          le_min h2ℓ hm2
        dsimp only [δ_L1]
        linarith
      have hcard_Icc : ((Finset.Icc (L_cut + 1) n).card : ℝ) ≤ (n : ℝ) + 1 := by
        have h1 : (Finset.Icc (L_cut + 1) n).card ≤ n + 1 := by rw [Nat.card_Icc]; omega
        exact_mod_cast h1
      calc (Set.ncard E₃ₐ : ℝ)
          ≤ ∑ ℓ ∈ Finset.Icc (L_cut + 1) n, q ^ ((n - min (2 * ℓ) (m / 2) : ℕ) : ℝ) := hreal
        _ ≤ ∑ _ℓ ∈ Finset.Icc (L_cut + 1) n, q ^ ((1 - δ_L1) * (n : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = ((Finset.Icc (L_cut + 1) n).card : ℝ) * q ^ ((1 - δ_L1) * (n : ℝ)) := by simp
        _ ≤ ((n : ℝ) + 1) * q ^ ((1 - δ_L1) * (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard_Icc (Real.rpow_nonneg hqpos.le _)
    -- Bound Piece 3b: `E₃b` (5-bound coprime dispatch via `sum3_large_prime_per_ell_le`!).
    have hB₃b : (Set.ncard E₃b : ℝ) ≤
        12 * (2 : ℝ) ^ h.natDegree * q ^ (h.natDegree + 1) * ((n : ℝ) + 1) ^ 5 *
          q ^ ((1 - δ_L1) * (n : ℝ)) := by
      have hff_l : ∀ ℓ ∈ Finset.Icc (L_cut + 1) n,
          (⋃ P ∈ (primesOfDegCoprime F h ℓ : Set F[X]),
            {q ∈ sum3Quads F h n d_b d_d |
              (powPart q.2.2.2).natDegree < r_d_cut ∧ IsCoprime P (q.2.1 * q.2.2.2) ∧
              wronskianSqrt q.2.2.2 q.1 ≠ 0 ∧ P ^ 2 ∣ wronskianSqrt q.2.2.2 q.1}).Finite :=
        fun ℓ _ ↦ (primesOfDegCoprime F h ℓ).finite_toSet.biUnion fun _ _ ↦
          (sum3Quads_finite h n d_b d_d).subset fun _ hx ↦ hx.1
      have hnat : Set.ncard E₃b ≤ ∑ ℓ ∈ Finset.Icc (L_cut + 1) n,
          ∑ P ∈ primesOfDegCoprime F h ℓ,
            Set.ncard {q ∈ sum3Quads F h n d_b d_d |
              (powPart q.2.2.2).natDegree < r_d_cut ∧ IsCoprime P (q.2.1 * q.2.2.2) ∧
              wronskianSqrt q.2.2.2 q.1 ≠ 0 ∧ P ^ 2 ∣ wronskianSqrt q.2.2.2 q.1} := by
        calc Set.ncard E₃b
            ≤ ∑ ℓ ∈ Finset.Icc (L_cut + 1) n,
                Set.ncard (⋃ P ∈ (primesOfDegCoprime F h ℓ : Set F[X]),
                  {q ∈ sum3Quads F h n d_b d_d |
                    (powPart q.2.2.2).natDegree < r_d_cut ∧ IsCoprime P (q.2.1 * q.2.2.2) ∧
                    wronskianSqrt q.2.2.2 q.1 ≠ 0 ∧ P ^ 2 ∣ wronskianSqrt q.2.2.2 q.1}) :=
              ncard_biUnion_finset_le' _ _ hff_l
          _ ≤ _ := Finset.sum_le_sum fun ℓ _ ↦ ncard_biUnion_finset_le' _ _ fun _ _ ↦
              (sum3Quads_finite h n d_b d_d).subset fun _ hx ↦ hx.1
      have hreal : (Set.ncard E₃b : ℝ) ≤
          ∑ ℓ ∈ Finset.Icc (L_cut + 1) n, sumN_P2_small_pow_d F h n d_b d_d ℓ r_d_cut := by
        unfold sumN_P2_small_pow_d
        exact_mod_cast hnat
      have hcard_Icc : ((Finset.Icc (L_cut + 1) n).card : ℝ) ≤ (n : ℝ) + 1 := by
        have h1 : (Finset.Icc (L_cut + 1) n).card ≤ n + 1 := by rw [Nat.card_Icc]; omega
        exact_mod_cast h1
      have hqexp_le : q ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ)) ≤ q ^ ((1 - δ_L1) * (n : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hq1 (by dsimp only [δ_L1]; linarith)
      calc (Set.ncard E₃b : ℝ)
          ≤ ∑ ℓ ∈ Finset.Icc (L_cut + 1) n, sumN_P2_small_pow_d F h n d_b d_d ℓ r_d_cut := hreal
        _ ≤ ∑ _ℓ ∈ Finset.Icc (L_cut + 1) n,
              12 * (2 : ℝ) ^ h.natDegree * q ^ (h.natDegree + 1) * ((n : ℝ) + 1) ^ 4 *
                q ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ)) :=
            Finset.sum_le_sum fun ℓ hℓ ↦
              sum3_large_prime_per_ell_le hcard ha hAS hh hn hbd hdd hsumR (Finset.mem_Icc.mp hℓ).1
        _ = ((Finset.Icc (L_cut + 1) n).card : ℝ) *
              (12 * (2 : ℝ) ^ h.natDegree * q ^ (h.natDegree + 1) * ((n : ℝ) + 1) ^ 4 *
                q ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ))) := by simp
        _ ≤ ((n : ℝ) + 1) *
              (12 * (2 : ℝ) ^ h.natDegree * q ^ (h.natDegree + 1) * ((n : ℝ) + 1) ^ 4 *
                q ^ ((1 - δ_L1) * (n : ℝ))) :=
            mul_le_mul hcard_Icc
              (mul_le_mul_of_nonneg_left hqexp_le (by positivity))
              (by positivity) (by positivity)
        _ = 12 * (2 : ℝ) ^ h.natDegree * q ^ (h.natDegree + 1) * ((n : ℝ) + 1) ^ 5 *
              q ^ ((1 - δ_L1) * (n : ℝ)) := by ring
    -- Combine all 4 pieces!
    have hcoeff_sum : (4 : ℝ) + 4 * q ^ h.natDegree + ((n : ℝ) + 1) +
        12 * (2 : ℝ) ^ h.natDegree * q ^ (h.natDegree + 1) * ((n : ℝ) + 1) ^ 5 ≤
        C_h * ((n : ℝ) + 1) ^ 5 := by
      have hbase_le : (1 : ℝ) ≤ (2 : ℝ) ^ h.natDegree * q ^ (h.natDegree + 1) :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hq1)
      have hqh_le : q ^ h.natDegree ≤ (2 : ℝ) ^ h.natDegree * q ^ (h.natDegree + 1) := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ h.natDegree := one_le_pow₀ (by norm_num)
        have h2 : q ^ h.natDegree ≤ q ^ (h.natDegree + 1) := pow_le_pow_right₀ hq1 (Nat.le_succ _)
        calc q ^ h.natDegree = 1 * q ^ h.natDegree := (one_mul _).symm
          _ ≤ (2 : ℝ) ^ h.natDegree * q ^ (h.natDegree + 1) :=
              mul_le_mul h1 h2 (by positivity) (by positivity)
      have hpoly1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 5 := one_le_pow₀ (by linarith)
      have hpolyn : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 5 := by
        simpa [pow_one] using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1) (by decide : 1 ≤ 5)
      have hC_ge : 24 * (2 : ℝ) ^ h.natDegree * q ^ (h.natDegree + 1) ≤ C_h := le_max_right _ _
      have hterm_n : (n : ℝ) + 1 ≤ (2 : ℝ) ^ h.natDegree * q ^ (h.natDegree + 1) * ((n : ℝ) + 1) ^ 5 := by
        calc (n : ℝ) + 1 = 1 * ((n : ℝ) + 1) := (one_mul _).symm
          _ ≤ ((2 : ℝ) ^ h.natDegree * q ^ (h.natDegree + 1)) * ((n : ℝ) + 1) ^ 5 :=
              mul_le_mul hbase_le hpolyn (by positivity) (by positivity)
      have hterm_q : q ^ h.natDegree ≤ (2 : ℝ) ^ h.natDegree * q ^ (h.natDegree + 1) * ((n : ℝ) + 1) ^ 5 := by
        calc q ^ h.natDegree = q ^ h.natDegree * 1 := (mul_one _).symm
          _ ≤ ((2 : ℝ) ^ h.natDegree * q ^ (h.natDegree + 1)) * ((n : ℝ) + 1) ^ 5 :=
              mul_le_mul hqh_le hpoly1 (by positivity) (by positivity)
      have hterm_1 : (1 : ℝ) ≤ (2 : ℝ) ^ h.natDegree * q ^ (h.natDegree + 1) * ((n : ℝ) + 1) ^ 5 := by
        calc (1 : ℝ) = 1 * 1 := (mul_one _).symm
          _ ≤ ((2 : ℝ) ^ h.natDegree * q ^ (h.natDegree + 1)) * ((n : ℝ) + 1) ^ 5 :=
              mul_le_mul hbase_le hpoly1 (by positivity) (by positivity)
      have h24 : 24 * (2 : ℝ) ^ h.natDegree * q ^ (h.natDegree + 1) * ((n : ℝ) + 1) ^ 5 ≤
          C_h * ((n : ℝ) + 1) ^ 5 := mul_le_mul_of_nonneg_right hC_ge (by positivity)
      linarith
    calc (Set.ncard E : ℝ)
        ≤ (Set.ncard E₁ : ℝ) + (Set.ncard E₂ : ℝ) + (Set.ncard E₃ₐ : ℝ) + (Set.ncard E₃b : ℝ) := hsplitR
      _ ≤ 4 * q ^ ((1 - δ_L1) * (n : ℝ)) +
          4 * q ^ h.natDegree * q ^ ((1 - δ_L1) * (n : ℝ)) +
          ((n : ℝ) + 1) * q ^ ((1 - δ_L1) * (n : ℝ)) +
          12 * (2 : ℝ) ^ h.natDegree * q ^ (h.natDegree + 1) * ((n : ℝ) + 1) ^ 5 *
            q ^ ((1 - δ_L1) * (n : ℝ)) := add_le_add (add_le_add (add_le_add hB₁ hB₂) hB₃ₐ) hB₃b
      _ = (4 + 4 * q ^ h.natDegree + ((n : ℝ) + 1) +
            12 * (2 : ℝ) ^ h.natDegree * q ^ (h.natDegree + 1) * ((n : ℝ) + 1) ^ 5) *
            q ^ ((1 - δ_L1) * (n : ℝ)) := by ring
      _ ≤ C_h * ((n : ℝ) + 1) ^ 5 * q ^ ((1 - δ_L1) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hcoeff_sum (Real.rpow_nonneg hqpos.le _)

/-- **Combined Lemma 1 Master Corollary from Simple-Pole Bridge (`sum3_large_prime_exceptional_le_of_simplePole`):**
directly consumes the geometric `ASSimplePoleBound F a` interface proved by Track 2. -/
theorem sum3_large_prime_exceptional_le_of_simplePole {a : ℕ} (hcard : Fintype.card F = 2 ^ a)
    (ha : 19 ≤ a) (hSP : ASSimplePoleBound F a) {h : F[X]} (hh : h ≠ 0) :
    ∃ (δ_L1 : ℝ) (C_h : ℝ), 0 < δ_L1 ∧ 0 < C_h ∧
      ∀ (n d_b d_d : ℕ),
        d_b ≤ d_d →
        (d_d : ℝ) ≤ (55 / 100 : ℝ) * (n : ℝ) →
        (d_b : ℝ) + (d_d : ℝ) ≤ (969 / 1000 : ℝ) * (n : ℝ) →
        (Set.ncard {q ∈ sum3Quads F h n d_b d_d |
          (1 / 500 : ℝ) * (((n - d_b - d_d : ℕ) : ℝ) / 4) ≤
            ((powPart (wronskianSqrt q.2.2.2 q.1)).natDegree : ℝ)} : ℝ) ≤
          C_h * ((n : ℝ) + 1) ^ 5 * (Fintype.card F : ℝ) ^ ((1 - δ_L1) * (n : ℝ)) :=
  sum3_large_prime_exceptional_le hcard ha (asVandermondeBound_of_simplePole hcard hSP) hh

/-- **Pure-exponential Lemma 1 Master Corollary (`sum3_large_prime_exceptional_exp_le`):**
absorbs `((n : ℝ) + 1) ^ 5` into the exponential saving, yielding `C_h * |F| ^ ((1 - δ) * n)`. -/
theorem sum3_large_prime_exceptional_exp_le {a : ℕ} (hcard : Fintype.card F = 2 ^ a)
    (ha : 19 ≤ a) (hAS : ASVandermondeBound F a) {h : F[X]} (hh : h ≠ 0) :
    ∃ (δ_L1 : ℝ) (C_h : ℝ), 0 < δ_L1 ∧ 0 < C_h ∧
      ∀ (n d_b d_d : ℕ),
        d_b ≤ d_d →
        (d_d : ℝ) ≤ (55 / 100 : ℝ) * (n : ℝ) →
        (d_b : ℝ) + (d_d : ℝ) ≤ (969 / 1000 : ℝ) * (n : ℝ) →
        (Set.ncard {q ∈ sum3Quads F h n d_b d_d |
          (1 / 500 : ℝ) * (((n - d_b - d_d : ℕ) : ℝ) / 4) ≤
            ((powPart (wronskianSqrt q.2.2.2 q.1)).natDegree : ℝ)} : ℝ) ≤
          C_h * (Fintype.card F : ℝ) ^ ((1 - δ_L1) * (n : ℝ)) := by
  obtain ⟨δ, C, hδ, hC, hmain⟩ := sum3_large_prime_exceptional_le hcard ha hAS hh
  set q : ℝ := (Fintype.card F : ℝ)
  have hqpos : (0 : ℝ) < q := by simp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  have hlog_ge : (1 : ℝ) ≤ Real.log q := by
    have hq_ge : (4 : ℝ) ≤ q := by
      have : 4 ≤ Fintype.card F := by
        rw [hcard]; exact le_trans (by decide : 4 ≤ 2 ^ 19) (Nat.pow_le_pow_right (by decide) ha)
      simp only [q]; exact_mod_cast this
    have hexp_lt : Real.exp 1 < q := lt_of_lt_of_le (Real.exp_one_lt_d9.trans (by norm_num)) hq_ge
    have h1 := Real.log_lt_log (Real.exp_pos 1) hexp_lt
    rw [Real.log_exp] at h1
    exact h1.le
  set ε : ℝ := min 1 (δ / 10)
  have hε_pos : 0 < ε := lt_min zero_lt_one (by positivity)
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hε_le : 5 * ε ≤ δ / 2 := by
    have : ε ≤ δ / 10 := min_le_right _ _
    linarith
  refine ⟨δ / 2, C * (1 / ε) ^ 5, by positivity, by positivity, fun n d_b d_d hbd hdd hsumR ↦ ?_⟩
  have hpoly : ((n : ℝ) + 1) ^ 5 ≤ (1 / ε) ^ 5 * q ^ ((δ / 2) * (n : ℝ)) := by
    have hlin : (n : ℝ) + 1 ≤ (1 / ε) * q ^ (ε * (n : ℝ)) := by
      have h1 : 1 + ε * (n : ℝ) ≤ Real.exp (ε * (n : ℝ)) := by
        linarith [Real.add_one_le_exp (ε * (n : ℝ))]
      have h2 : Real.exp (ε * (n : ℝ)) ≤ q ^ (ε * (n : ℝ)) := by
        rw [Real.rpow_def_of_pos hqpos]
        have hεn : 0 ≤ ε * (n : ℝ) := by positivity
        exact Real.exp_le_exp.mpr (by nlinarith only [hlog_ge, hεn])
      have h3 : ε * ((n : ℝ) + 1) ≤ 1 + ε * (n : ℝ) := by
        have : ε ≤ 1 := hε_le1
        linarith
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀' hε_pos]
      linarith
    calc ((n : ℝ) + 1) ^ 5
        ≤ ((1 / ε) * q ^ (ε * (n : ℝ))) ^ 5 := pow_le_pow_left₀ (by positivity) hlin 5
      _ = (1 / ε) ^ 5 * (q ^ (ε * (n : ℝ))) ^ ((5 : ℕ) : ℝ) := by
          rw [mul_pow, ← Real.rpow_natCast (q ^ (ε * (n : ℝ))) 5]
      _ = (1 / ε) ^ 5 * q ^ (5 * ε * (n : ℝ)) := by
          rw [← Real.rpow_mul hqpos.le]; congr 2; push_cast; ring
      _ ≤ (1 / ε) ^ 5 * q ^ ((δ / 2) * (n : ℝ)) := by
          have hq1 : (1 : ℝ) ≤ q := by simp only [q]; exact_mod_cast Fintype.card_pos (α := F)
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 ?_) (by positivity)
          nlinarith [Nat.cast_nonneg (α := ℝ) n]
  calc (Set.ncard {q ∈ sum3Quads F h n d_b d_d |
          (1 / 500 : ℝ) * (((n - d_b - d_d : ℕ) : ℝ) / 4) ≤
            ((powPart (wronskianSqrt q.2.2.2 q.1)).natDegree : ℝ)} : ℝ)
      ≤ C * ((n : ℝ) + 1) ^ 5 * q ^ ((1 - δ) * (n : ℝ)) := hmain n d_b d_d hbd hdd hsumR
    _ ≤ C * ((1 / ε) ^ 5 * q ^ ((δ / 2) * (n : ℝ))) * q ^ ((1 - δ) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly hC.le) (Real.rpow_nonneg hqpos.le _)
    _ = C * (1 / ε) ^ 5 * (q ^ ((δ / 2) * (n : ℝ)) * q ^ ((1 - δ) * (n : ℝ))) := by ring
    _ = C * (1 / ε) ^ 5 * q ^ ((1 - δ / 2) * (n : ℝ)) := by
        rw [← Real.rpow_add hqpos]; congr 2; ring

/-- **Pure-exponential Lemma 1 Master Corollary from Simple-Pole Bridge.** -/
theorem sum3_large_prime_exceptional_exp_le_of_simplePole {a : ℕ} (hcard : Fintype.card F = 2 ^ a)
    (ha : 19 ≤ a) (hSP : ASSimplePoleBound F a) {h : F[X]} (hh : h ≠ 0) :
    ∃ (δ_L1 : ℝ) (C_h : ℝ), 0 < δ_L1 ∧ 0 < C_h ∧
      ∀ (n d_b d_d : ℕ),
        d_b ≤ d_d →
        (d_d : ℝ) ≤ (55 / 100 : ℝ) * (n : ℝ) →
        (d_b : ℝ) + (d_d : ℝ) ≤ (969 / 1000 : ℝ) * (n : ℝ) →
        (Set.ncard {q ∈ sum3Quads F h n d_b d_d |
          (1 / 500 : ℝ) * (((n - d_b - d_d : ℕ) : ℝ) / 4) ≤
            ((powPart (wronskianSqrt q.2.2.2 q.1)).natDegree : ℝ)} : ℝ) ≤
          C_h * (Fintype.card F : ℝ) ^ ((1 - δ_L1) * (n : ℝ)) :=
  sum3_large_prime_exceptional_exp_le hcard ha (asVandermondeBound_of_simplePole hcard hSP) hh

end Lemma1Combined

end ChowlaAndTwinPrimeOverFqT
