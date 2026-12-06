import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Statements
import New.Algebra.BerlekampSwan
import New.Algebra.FourPowerFibre
import New.Chowla.PowerfulDecay
import New.Chowla.InactivePoleMDS
import New.Chowla.Assembly
import New.TwinPrimes.FrobeniusKernel
import New.TwinPrimes.ThresholdArithmetic
import New.TwinPrimes.SymmetricVaughan
import New.TwinPrimes.VaughanT1T2
import New.TwinPrimes.LargePrimeMeasure

/-!
# Assembly of the Quantitative Twin Primes Theorem in Characteristic 2

Proves `twin_primes_char_two_of_vandermonde_bound`: the complete quantitative twin primes theorem
over `𝔽_{2^a}[T]` for `2 ^ a ≥ 2 ^ 19`, cleanly parameterized ONLY by the single Vandermonde
Artin–Schreier character-sum bound `VandermondeASBound a` (from `New.Chowla.Assembly`).

## Proof Architecture
1. **§0. Elementary Helpers & Four-Power Fibre / Coset Decomposition**:
   canonical char-2 square root `sqrtL`, `psi2` / `moebius` helpers, `powPart` divisibility and
   Frobenius invariance, polynomial-vs-exponential absorption, `degreeLTEquiv` evaluation, and the
   exact four-power fibre and coset decompositions.
2. **§1. Vandermonde Bridge & Uniform Lemma 1 (`sum3_large_prime_exceptional_uniform`)**:
   bridges `VandermondeASBound a` to the max-2 Artin–Schreier Vandermonde bound
   `ASVandermondeBoundMax2`, proves Bound VII under `ASVandermondeBoundMax2`, and assembles the
   uniform-exponent (`δ_L1 = 1 / 1000000`, independent of `h`) Lemma 1 exceptional-measure bound
   combining `boundI_count_le`, `boundIIStar_count_le`, `boundIV_count_le`, `boundVI_count_le`,
   and Bound VII.
3. **§2. Untwisted & `M`-Twisted Equivariant Sub-Fibre Freezing**:
   Frobenius-equivariant untwisted freezing (for Sum 2, exposing the cubic residue formula) and
   Frobenius-equivariant odd/even-`m` `M`-twisted freezing (for Sum 3).
4. **§3. Region 4B — Sum 2 Bound (`sum2_rawQuads_bound`)**:
   exact `r`-summation (`η₂ = 0`), cubic multi-hit MDS inactive-pole bound (`b = 3`),
   exact `deficitPow` stratification via `PowerfulDecay`, and `ThresholdArithmetic.sum2_rate_of_le_slack`.
5. **§4. Region 4C — Sum 3 Bound (`sum3_quads_bound`)**:
   4-piece exceptional measure (`E_Q1, E_d, E_b, E_Q2, E_even_B`), fixed-`(b, d)` simultaneous
   `M`-twisted four-power fibres with zero-residue coprimality poles, sharp binomial MDS inactive
   bound, and `ThresholdArithmetic.sum3_rate_of_le_slack`.
6. **§5. Master Assembly (`twin_primes_char_two_of_vandermonde_bound`)**:
   splits `region4BTerm (9 * n / 20) n h` at `s* = 969 / 1000` into Region 4B (Sum 2) and Region 4C
   (Sum 3 after factoring out `gcd(b, d) ∣ h`), absorbs polynomial factors, handles small `n`, and
   invokes `VaughanT1T2.twin_primes_of_region4B_bound`.
-/

set_option autoImplicit false

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial UniqueFactorizationMonoid
open scoped Classical Polynomial

/-! ## §0. Elementary Helpers, Four-Power Fibres, and Coset Decompositions -/

section Helpers

/-- Canonical square root in an algebraically closed field `L`. -/
private noncomputable def sqrtL {L : Type*} [Field L] [IsAlgClosed L] (x : L) : L :=
  (IsAlgClosed.exists_pow_nat_eq x (by decide : 0 < 2)).choose

private lemma sqrtL_sq {L : Type*} [Field L] [IsAlgClosed L] (x : L) : (sqrtL x) ^ 2 = x :=
  (IsAlgClosed.exists_pow_nat_eq x (by decide : 0 < 2)).choose_spec

private lemma sqrtL_sq_cancel {L : Type*} [Field L] [CharP L 2] [IsAlgClosed L] (x : L) :
    sqrtL (x ^ 2) = x :=
  sq_injective_char2 (sqrtL_sq (x ^ 2))

private lemma sqrtL_pow_two_pow {L : Type*} [Field L] [CharP L 2] [IsAlgClosed L]
    (a : ℕ) (x : L) : (sqrtL x) ^ (2 ^ a) = sqrtL (x ^ (2 ^ a)) := by
  apply sq_injective_char2
  rw [← pow_mul, mul_comm (2 ^ a) 2, pow_mul, sqrtL_sq, sqrtL_sq]

private lemma sqrtL_injective {L : Type*} [Field L] [IsAlgClosed L] :
    Function.Injective (sqrtL (L := L)) := fun x y hxy ↦ by
  calc x = (sqrtL x) ^ 2 := (sqrtL_sq x).symm
    _ = (sqrtL y) ^ 2 := by rw [hxy]
    _ = y := sqrtL_sq y

private lemma sqrtL_eq_zero_iff {L : Type*} [Field L] [IsAlgClosed L] (x : L) :
    sqrtL x = 0 ↔ x = 0 := by
  constructor
  · intro h
    rw [← sqrtL_sq x, h, zero_pow (by decide : 2 ≠ 0)]
  · rintro rfl
    have h := sqrtL_sq (0 : L)
    exact eq_zero_of_pow_eq_zero h

private lemma psi2_eq_one_or_neg_one {F : Type*} [Field F] (a : ℕ) (x : F) :
    psi2 a x = 1 ∨ psi2 a x = -1 := by
  unfold psi2
  split_ifs <;> simp

private lemma abs_psi2_eq_one {F : Type*} [Field F] (a : ℕ) (x : F) :
    |(psi2 a x : ℝ)| = 1 := by
  rcases psi2_eq_one_or_neg_one a x with h | h <;> simp [h]

private lemma abs_moebius_le_one {F : Type*} [Field F] (f : F[X]) :
    |(moebius f : ℝ)| ≤ 1 := by
  classical
  unfold UniqueFactorizationMonoid.moebius
  split_ifs
  · push_cast
    rw [abs_pow, abs_neg, abs_one, one_pow]
  · simp

private lemma moebius_eq_zero_of_not_separable {F : Type*} [Field F] [Finite F] {f : F[X]}
    (h : ¬ f.Separable) : moebius f = 0 := by
  have hnsq : ¬ Squarefree f := fun hsq ↦ h (PerfectField.separable_iff_squarefree.mpr hsq)
  exact moebius_of_not_squarefree hnsq

private lemma isCoprime_of_dvd_right' {R : Type*} [CommSemiring R] {a b c : R}
    (h : IsCoprime a b) (hd : c ∣ b) : IsCoprime a c := by
  rcases hd with ⟨k, rfl⟩
  exact h.of_mul_right_left

private lemma isCoprime_X_sub_C_iff_eval_ne_zero' {K : Type*} [Field K] {p : K[X]} {r : K} :
    IsCoprime p (Polynomial.X - C r) ↔ p.eval r ≠ 0 := by
  constructor
  · intro hcop h0
    have hdvd : Polynomial.X - C r ∣ p := Polynomial.dvd_iff_isRoot.mpr h0
    have hunit : IsUnit (Polynomial.X - C r) := hcop.symm.isUnit_of_dvd' dvd_rfl hdvd
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hunit
    rw [Polynomial.natDegree_X_sub_C] at hdeg
    exact Nat.one_ne_zero hdeg
  · intro hne
    have hsub : Polynomial.X - C r ∣ p - C (p.eval r) := by
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_C, sub_self]
    obtain ⟨q, hq⟩ := hsub
    refine ⟨C (p.eval r)⁻¹, -(C (p.eval r)⁻¹ * q), ?_⟩
    have h1 : C (p.eval r)⁻¹ * C (p.eval r) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hne, map_one]
    linear_combination C (p.eval r)⁻¹ * hq + h1

private lemma ncard_biUnion_finset_le' {ι α : Type*} (s : Finset ι) (f : ι → Set α)
    (hfin : ∀ i ∈ s, (f i).Finite) :
    Set.ncard (⋃ i ∈ (s : Set ι), f i) ≤ ∑ i ∈ s, Set.ncard (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfin_s : ∀ i ∈ s, (f i).Finite := fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi)
    have hEq : (⋃ i ∈ ((insert a s : Finset ι) : Set ι), f i) =
        f a ∪ (⋃ i ∈ (s : Set ι), f i) := by
      ext x; simp
    rw [hEq, Finset.sum_insert ha]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left (ih hfin_s) _)

private lemma card_monicDivisors_le {F : Type*} [Field F] {h : F[X]} (hh : h ≠ 0) :
    (monicDivisors h).card ≤ 2 ^ h.natDegree := by
  classical
  simp only [monicDivisors, hh, ↓reduceIte]
  have h1 : ((normalizedFactors h).powerset.map Multiset.prod).toFinset.card ≤
      ((normalizedFactors h).powerset.map Multiset.prod).card := Multiset.toFinset_card_le _
  have h2 : ((normalizedFactors h).powerset.map Multiset.prod).card =
      2 ^ (normalizedFactors h).card := by
    rw [Multiset.card_map, Multiset.card_powerset]
  have h3 : (normalizedFactors h).card ≤ h.natDegree := by
    have hprod : ((normalizedFactors h).map Polynomial.natDegree).sum = h.natDegree := by
      have hne : (0 : F[X]) ∉ normalizedFactors h :=
        fun h0 ↦ (irreducible_of_normalized_factor 0 h0).ne_zero rfl
      have hdeg := Polynomial.natDegree_multiset_prod (normalizedFactors h) hne
      rw [prod_normalizedFactors_eq hh, Polynomial.natDegree_normalize] at hdeg
      exact hdeg.symm
    have hge1 : ∀ p ∈ normalizedFactors h, 1 ≤ p.natDegree :=
      fun p hp ↦ (irreducible_of_normalized_factor p hp).natDegree_pos
    have hsum_ge : (normalizedFactors h).card ≤ ((normalizedFactors h).map Polynomial.natDegree).sum := by
      have hcard : (normalizedFactors h).card = ((normalizedFactors h).map (fun _ ↦ 1)).sum := by
        simp
      rw [hcard]
      exact Multiset.sum_map_le_sum_map _ _ hge1
    omega
  exact h1.trans (h2.le.trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) h3))

private lemma two_mul_natDegree_le_powPart_of_sq_dvd {F : Type*} [Field F] {P d : F[X]}
    (hP : P ∈ primes F) (hd : d.Monic) (hP2 : P ^ 2 ∣ d) :
    2 * P.natDegree ≤ (powPart d).natDegree := by
  classical
  have hP2_ne : P ^ 2 ≠ 0 := (hP.1.pow 2).ne_zero
  have hle_nf : normalizedFactors (P ^ 2) ≤ normalizedFactors d :=
    (dvd_iff_normalizedFactors_le_normalizedFactors hP2_ne hd.ne_zero).mp hP2
  have hnf_P2 : normalizedFactors (P ^ 2) = Multiset.replicate 2 P := by
    rw [normalizedFactors_pow, normalizedFactors_irreducible hP.2, hP.1.normalize_eq_self]
    simp [Multiset.nsmul_singleton]
  have hcnt : 2 ≤ (normalizedFactors d).count P := by
    have h := (Multiset.le_iff_count.mp hle_nf) P
    rwa [hnf_P2, Multiset.count_replicate_self] at h
  have hmem : P ∈ (normalizedFactors d).toFinset.filter (fun Q ↦ 2 ≤ (normalizedFactors d).count Q) :=
    Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (by omega)), hcnt⟩
  have hP2_dvd_pow : P ^ 2 ∣ powPart d :=
    (pow_dvd_pow P hcnt).trans
      (show P ^ (normalizedFactors d).count P ∣ powPart d from
        Finset.dvd_prod_of_mem (fun Q ↦ Q ^ (normalizedFactors d).count Q) hmem)
  have hdeg := Polynomial.natDegree_le_of_dvd hP2_dvd_pow (powPart_monic d).ne_zero
  rwa [Polynomial.natDegree_pow] at hdeg

/-- Elementary polynomial-vs-exponential absorption: for `q > 1` and `c > 0`,
`(D + 1) * q ^ (-c * D)` is uniformly bounded over all `D : ℕ`. -/
private lemma exists_poly_exp_bound {q c : ℝ} (hq : 1 < q) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : ℕ, (D + 1 : ℝ) * q ^ (-c * (D : ℝ)) ≤ C := by
  have hq0 : 0 < q := by linarith
  have hlog : 0 < Real.log q := Real.log_pos hq
  set α : ℝ := c * Real.log q
  have hα : 0 < α := mul_pos hc hlog
  refine ⟨1 + 1 / α, by positivity, fun D ↦ ?_⟩
  have hpow : q ^ (-c * (D : ℝ)) = (Real.exp (α * (D : ℝ)))⁻¹ := by
    rw [Real.rpow_def_of_pos hq0, ← Real.exp_neg]
    congr 1; dsimp [α]; ring
  have hexp_pos : 0 < Real.exp (α * (D : ℝ)) := Real.exp_pos _
  have hlin : α * (D : ℝ) + 1 ≤ Real.exp (α * (D : ℝ)) := Real.add_one_le_exp (α * (D : ℝ))
  have hnum : (D : ℝ) + 1 ≤ (1 + 1 / α) * (α * (D : ℝ) + 1) := by
    have hmul : (1 + 1 / α) * (α * (D : ℝ) + 1) = α * (D : ℝ) + 1 + (D : ℝ) + 1 / α := by
      field_simp [hα.ne']; ring
    have hnn1 : 0 ≤ α * (D : ℝ) := by positivity
    have hnn2 : 0 ≤ 1 / α := by positivity
    linarith
  have hle : (D : ℝ) + 1 ≤ (1 + 1 / α) * Real.exp (α * (D : ℝ)) :=
    hnum.trans (mul_le_mul_of_nonneg_left hlin (by positivity))
  rw [hpow]
  calc ((D : ℝ) + 1) * (Real.exp (α * (D : ℝ)))⁻¹
      ≤ ((1 + 1 / α) * Real.exp (α * (D : ℝ))) * (Real.exp (α * (D : ℝ)))⁻¹ :=
        mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr hexp_pos.le)
    _ = 1 + 1 / α := by rw [mul_assoc, mul_inv_cancel₀ hexp_pos.ne', mul_one]

/-- Absorption of `((n : ℝ) + 1) ^ k * q ^ (-c * n)` into a constant for `q > 1`, `c > 0`. -/
private lemma exists_poly_pow_exp_bound {q c : ℝ} (hq : 1 < q) (hc : 0 < c) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ((n : ℝ) + 1) ^ k * q ^ (-c * (n : ℝ)) ≤ C := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨1, zero_lt_one, fun n ↦ ?_⟩
    rw [pow_zero, one_mul]
    have hle : -c * (n : ℝ) ≤ 0 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    calc q ^ (-c * (n : ℝ)) ≤ q ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hq.le hle
      _ = 1 := Real.rpow_zero q
  · have hck : 0 < c / (k : ℝ) := div_pos hc (by exact_mod_cast hk)
    obtain ⟨C₀, hC₀, hB⟩ := exists_poly_exp_bound hq hck
    refine ⟨C₀ ^ k, pow_pos hC₀ k, fun n ↦ ?_⟩
    have hq0 : 0 < q := by linarith
    have hpow_eq : (q ^ (-(c / (k : ℝ)) * (n : ℝ))) ^ k = q ^ (-c * (n : ℝ)) := by
      rw [← Real.rpow_natCast (q ^ (-(c / (k : ℝ)) * (n : ℝ))) k, ← Real.rpow_mul hq0.le]
      congr 1
      have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
      field_simp [hk0]
    calc ((n : ℝ) + 1) ^ k * q ^ (-c * (n : ℝ))
        = (((n : ℝ) + 1) * q ^ (-(c / (k : ℝ)) * (n : ℝ))) ^ k := by rw [mul_pow, hpow_eq]
      _ ≤ C₀ ^ k := pow_le_pow_left₀ (by positivity) (hB n) k

/-- Evaluating `(Polynomial.degreeLTEquiv F D).symm v` at `b` in an extension `L`. -/
private lemma eval₂_degreeLTEquiv_symm {F L : Type*} [Field F] [Field L] (ι : F →+* L)
    {D : ℕ} (v : Fin D → F) (b : L) :
    ((Polynomial.degreeLTEquiv F D).symm v : F[X]).eval₂ ι b =
      ∑ i : Fin D, ι (v i) * b ^ (i : ℕ) := by
  set p : F[X] := ((Polynomial.degreeLTEquiv F D).symm v : F[X])
  have hp_deg : p.degree < (D : ℕ) :=
    Polynomial.mem_degreeLT.mp ((Polynomial.degreeLTEquiv F D).symm v).2
  rcases Nat.eq_zero_or_pos D with rfl | hDpos
  · have hp0 : p = 0 := by
      by_contra hne
      rw [Polynomial.degree_eq_natDegree hne] at hp_deg
      exact absurd (WithBot.coe_lt_coe.mp hp_deg) (Nat.not_lt_zero _)
    simp [hp0]
  have hp_coeff : ∀ i : Fin D, p.coeff (i : ℕ) = v i := fun i ↦ by
    have h := congrFun ((Polynomial.degreeLTEquiv F D).apply_symm_apply v) i
    simpa [p, Polynomial.degreeLTEquiv] using h
  rw [Polynomial.eval₂_eq_sum_range' (n := D)]
  · rw [← Fin.sum_univ_eq_sum_range (fun k ↦ ι (p.coeff k) * b ^ k) D]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hp_coeff i]
  · by_cases hp0 : p = 0
    · rw [hp0, Polynomial.natDegree_zero]; exact hDpos
    · rw [Polynomial.degree_eq_natDegree hp0] at hp_deg
      exact WithBot.coe_lt_coe.mp hp_deg

private lemma two_rpow_eq_card_rpow {F : Type*} [Field F] [Fintype F] {a : ℕ}
    (hcard : Fintype.card F = 2 ^ a) (ha : 1 ≤ a) (x : ℝ) :
    (2 : ℝ) ^ x = (Fintype.card F : ℝ) ^ (x / (a : ℝ)) := by
  have ha_ne : (a : ℝ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  have hcardR : (Fintype.card F : ℝ) = (2 : ℝ) ^ (a : ℝ) := by
    rw [hcard, Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
  rw [hcardR, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  field_simp [ha_ne]

private lemma rpow_eq_card_rpow_logb {F : Type*} [Field F] [Fintype F] {a : ℕ}
    (hcard : Fintype.card F = 2 ^ a) (ha : 1 ≤ a) {y : ℝ} (hy : 0 < y) (D : ℕ) :
    y ^ D = (Fintype.card F : ℝ) ^ ((D : ℝ) * Real.logb 2 y / (a : ℝ)) := by
  have h1 : y = (2 : ℝ) ^ (Real.logb 2 y) :=
    (Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hy).symm
  calc y ^ D
      = ((2 : ℝ) ^ (Real.logb 2 y)) ^ ((D : ℕ) : ℝ) := by rw [Real.rpow_natCast, ← h1]
    _ = (2 : ℝ) ^ ((D : ℝ) * Real.logb 2 y) := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
    _ = (Fintype.card F : ℝ) ^ ((D : ℝ) * Real.logb 2 y / (a : ℝ)) :=
        two_rpow_eq_card_rpow hcard ha _

end Helpers

/-! ## §1. Vandermonde Bridge & Uniform Lemma 1 Exceptional-Measure Bound -/

section VandermondeBridgeAndLemma1

/-- Max-2 variant of `ASVandermondeBound`, cleanly implied by `VandermondeASBound a` for ALL
`1 ≤ D < d'` (using `sum_two_pow_mul_choose_le_betaTwo_of_le` with `α = max 2 (d' / D)`). -/
private def ASVandermondeBoundMax2 (F : Type*) [Field F] [Fintype F] [CharP F 2] (a : ℕ) : Prop :=
  ∀ (D d' : ℕ), 1 ≤ D → D < d' →
  ∀ (d₀ r num den₀ V_hi : F[X]),
    d₀ ∈ monicOfDegree F d' → Squarefree d₀ →
    IsCoprime d₀ num → IsCoprime d₀ den₀ →
    r ≠ 0 → (EuclideanDomain.gcd d₀ r).natDegree < d' - D →
    |((∑ V_lo ∈ (finite_degree_lt (F := F) D).toFinset.filter
          (fun V_lo ↦ IsCoprime (V_hi + V_lo) d₀),
        psi2 a (resMod d₀ (r * num * polyInvMod d₀ (den₀ * (V_hi + V_lo) ^ 2))) : ℤ) : ℝ)| ≤
      ((D : ℝ) + 1) * (betaTwo (max 2 ((d' : ℝ) / (D : ℝ)))) ^ D *
        (Fintype.card F : ℝ) ^ (((D : ℝ) + 1) / 2)

private lemma asVandermondeBoundMax2_of_vandermondeASBound {a : ℕ} (ha : a ≠ 0)
    [instF : Fintype (GaloisField 2 a)]
    (hAS : VandermondeASBound a) :
    ASVandermondeBoundMax2 (GaloisField 2 a) a := by
  cases Subsingleton.elim instF (Fintype.ofFinite (GaloisField 2 a))
  let : Fintype (GaloisField 2 a) := Fintype.ofFinite (GaloisField 2 a)
  let F := GaloisField 2 a
  let L := AlgebraicClosure F
  let ι : F →+* L := algebraMap F L
  have : CharP L 2 := charP_two_of_algebra' F
  have hcard_nat : Nat.card F = 2 ^ a := GaloisField.card 2 a ha
  have hcard : Fintype.card F = 2 ^ a := by rwa [← Nat.card_eq_fintype_card]
  intro D d' hD hDd' d₀ r num den₀ V_hi hd₀ hd₀_sqf hcop_num hcop_den hr_ne hgcd_lt
  set S : Finset L := (d₀.map ι).roots.toFinset
  have hsplit_card := monic_squarefree_splits_finset (L := L) hd₀.1 hd₀_sqf
  have hsplitS : d₀.map ι = ∏ β ∈ S, (Polynomial.X - C β) := hsplit_card.1
  have hScard : S.card = d' := by rw [hsplit_card.2, hd₀.2]
  have hScard_coe : Fintype.card {β : L // β ∈ S} = d' := by rw [Fintype.card_coe, hScard]
  let eS : Fin d' ≃ {β : L // β ∈ S} :=
    (finCongr hScard_coe.symm).trans (Fintype.equivFin {β : L // β ∈ S}).symm
  have hroot_d₀ : ∀ β ∈ S, d₀.eval₂ ι β = 0 := fun β hβ ↦ by
    rw [← Polynomial.eval_map, hsplitS, Polynomial.eval_prod]
    exact Finset.prod_eq_zero hβ (by simp)
  have hcop_eval_ne : ∀ {p : F[X]}, IsCoprime d₀ p → ∀ β ∈ S, p.eval₂ ι β ≠ 0 := by
    intro p hcop β hβ h0
    obtain ⟨x, y, hxy⟩ := hcop
    have hev := congrArg (Polynomial.eval₂ ι β) hxy
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul,
      hroot_d₀ β hβ, h0, mul_zero, mul_zero, add_zero, Polynomial.eval₂_one] at hev
    exact zero_ne_one hev
  let β_fn : Fin d' → L := fun j ↦ (eS j).1
  let u_fn : Fin d' → L := fun j ↦ V_hi.eval₂ ι (β_fn j)
  let γ_fn : Fin d' → L := fun j ↦
    sqrtL ((r.eval₂ ι (β_fn j) * num.eval₂ ι (β_fn j)) /
      ((Polynomial.derivative d₀).eval₂ ι (β_fn j) * den₀.eval₂ ι (β_fn j)))
  have hβ_inj : Function.Injective β_fn := fun j₁ j₂ heq ↦
    eS.injective (Subtype.ext heq)
  -- Hypothesis 1: Frobenius equivariance.
  have hFrob : ∃ σ : Equiv.Perm (Fin d'), ∀ j : Fin d',
      β_fn (σ j) = (β_fn j) ^ (2 ^ a) ∧
      u_fn (σ j) = (u_fn j) ^ (2 ^ a) ∧
      γ_fn (σ j) = (γ_fn j) ^ (2 ^ a) := by
    let frobSub : {β : L // β ∈ S} → {β : L // β ∈ S} := fun x ↦
      ⟨x.1 ^ (2 ^ a), frob_mem_roots_toFinset hcard_nat hd₀.1.ne_zero x.2⟩
    have hfrob_inj : Function.Injective frobSub := fun x y hxy ↦
      Subtype.ext (pow_two_pow_injective_of_charTwo (F := F) (L := L) a (congrArg Subtype.val hxy))
    have hfrob_bij : Function.Bijective frobSub := Finite.injective_iff_bijective.mp hfrob_inj
    let σ_sub : Equiv.Perm {β : L // β ∈ S} := Equiv.ofBijective frobSub hfrob_bij
    let σ : Equiv.Perm (Fin d') := (eS.trans σ_sub).trans eS.symm
    refine ⟨σ, fun j ↦ ?_⟩
    have hσ_app : eS (σ j) = frobSub (eS j) := by simp [σ, σ_sub]
    refine ⟨?_, ?_, ?_⟩
    · simp only [β_fn, hσ_app, frobSub]
    · simp only [u_fn, β_fn, hσ_app, frobSub]
      exact eval₂_pow_two_pow hcard_nat V_hi (eS j).1
    · simp only [γ_fn, β_fn, hσ_app, frobSub]
      rw [sqrtL_pow_two_pow, div_pow, mul_pow, mul_pow,
        eval₂_pow_two_pow hcard_nat, eval₂_pow_two_pow hcard_nat,
        eval₂_pow_two_pow hcard_nat, eval₂_pow_two_pow hcard_nat]
  -- Hypothesis 2: Active clusters ≥ `D + 1 ≥ D - 1`.
  have hAct : D - 1 ≤ ((Finset.univ.image β_fn).filter (fun b ↦
      ∃ c : L, (∑ j ∈ Finset.univ.filter (fun j ↦ β_fn j = b ∧ u_fn j = c), γ_fn j) ≠ 0)).card := by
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
    set S_act := S.filter (fun β ↦ r.eval₂ ι β ≠ 0)
    have hpart : T.card + S_act.card = S.card := by
      simpa only [T, S_act, ne_eq] using
        Finset.card_filter_add_card_filter_not (s := S) (fun β ↦ r.eval₂ ι β = 0)
    have hSact_ge : D - 1 ≤ S_act.card := by omega
    have hsub_act : S_act ⊆ (Finset.univ.image β_fn).filter (fun b ↦
        ∃ c : L, (∑ j ∈ Finset.univ.filter (fun j ↦ β_fn j = b ∧ u_fn j = c), γ_fn j) ≠ 0) := by
      intro b hb
      obtain ⟨hbS, hbr⟩ := Finset.mem_filter.mp hb
      let j0 : Fin d' := eS.symm ⟨b, hbS⟩
      have hj0_eq : eS j0 = ⟨b, hbS⟩ := eS.apply_symm_apply _
      have hj0_β : β_fn j0 = b := by simp [β_fn, hj0_eq]
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j0, Finset.mem_univ j0, hj0_β⟩, u_fn j0, ?_⟩
      have hfilt : Finset.univ.filter (fun j : Fin d' ↦ β_fn j = b ∧ u_fn j = u_fn j0) = {j0} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hβj, _⟩; exact hβ_inj (hβj.trans hj0_β.symm)
        · rintro rfl; exact ⟨hj0_β, rfl⟩
      rw [hfilt, Finset.sum_singleton]
      dsimp only [γ_fn]
      rw [hj0_β, ne_eq, sqrtL_eq_zero_iff]
      have hnum_ne := hcop_eval_ne hcop_num b hbS
      have hden_ne := hcop_eval_ne hcop_den b hbS
      have hder_ne := hcop_eval_ne (isCoprime_derivative_of_squarefree hd₀_sqf) b hbS
      exact div_ne_zero (mul_ne_zero hbr hnum_ne) (mul_ne_zero hder_ne hden_ne)
    exact hSact_ge.trans (Finset.card_le_card hsub_act)
  -- Phase function `phaseF : (Fin D → F) → F`.
  let polyOf : (Fin D → F) → F[X] := fun v ↦ ((Polynomial.degreeLTEquiv F D).symm v : F[X])
  have hpolyOf_deg : ∀ v : Fin D → F, (polyOf v).degree < (D : ℕ) := fun v ↦
    Polynomial.mem_degreeLT.mp ((Polynomial.degreeLTEquiv F D).symm v).2
  have hpolyOf_eval : ∀ (v : Fin D → F) (b : L),
      (polyOf v).eval₂ ι b = ∑ i : Fin D, ι (v i) * b ^ (i : ℕ) := fun v b ↦
    eval₂_degreeLTEquiv_symm ι v b
  let phaseF : (Fin D → F) → F := fun v ↦
    (frobeniusEquiv F 2).symm
      (resMod d₀ (r * num * polyInvMod d₀ (den₀ * (V_hi + polyOf v) ^ 2)))
  have hcop_iff : ∀ v : Fin D → F,
      IsCoprime (V_hi + polyOf v) d₀ ↔
        ∀ j : Fin d', (∑ i : Fin D, ι (v i) * β_fn j ^ (i : ℕ)) + u_fn j ≠ 0 := fun v ↦ by
    rw [isCoprime_iff_map (L := L), hsplitS, IsCoprime.prod_right_iff]
    constructor
    · intro h j
      have hne := isCoprime_X_sub_C_iff_eval_ne_zero'.mp (h (β_fn j) (eS j).2)
      rw [Polynomial.eval_map, Polynomial.eval₂_add, hpolyOf_eval, add_comm] at hne
      exact hne
    · intro h β hβ
      let j : Fin d' := eS.symm ⟨β, hβ⟩
      have hjβ : β_fn j = β := by simp [β_fn, j]
      rw [isCoprime_X_sub_C_iff_eval_ne_zero', Polynomial.eval_map, Polynomial.eval₂_add,
        hpolyOf_eval, add_comm]
      simpa only [hjβ, u_fn] using h j
  have hphase_eq : ∀ v : Fin D → F,
      (∀ j : Fin d', (∑ i : Fin D, ι (v i) * β_fn j ^ (i : ℕ)) + u_fn j ≠ 0) →
      ι (phaseF v) = ∑ j : Fin d', γ_fn j / ((∑ i : Fin D, ι (v i) * β_fn j ^ (i : ℕ)) + u_fn j) := by
    intro v hv
    have hcopV : IsCoprime (V_hi + polyOf v) d₀ := (hcop_iff v).mpr hv
    have hcop_denV : IsCoprime d₀ (den₀ * (V_hi + polyOf v) ^ 2) :=
      hcop_den.mul_right hcopV.symm.pow_right
    have hinv_eval : ∀ β ∈ S,
        (polyInvMod d₀ (den₀ * (V_hi + polyOf v) ^ 2)).eval₂ ι β =
          (den₀.eval₂ ι β * ((V_hi + polyOf v).eval₂ ι β) ^ 2)⁻¹ := by
      intro β hβ
      obtain ⟨q, hq⟩ := polyInvMod_spec hcop_denV
      have hev := congrArg (Polynomial.eval₂ ι β) hq
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
        Polynomial.eval₂_one, Polynomial.eval₂_mul, hroot_d₀ β hβ, zero_mul] at hev
      have hmul1 : den₀.eval₂ ι β * (V_hi + polyOf v).eval₂ ι β ^ 2 *
          (polyInvMod d₀ (den₀ * (V_hi + polyOf v) ^ 2)).eval₂ ι β = 1 := sub_eq_zero.mp hev
      have hne : den₀.eval₂ ι β * (V_hi + polyOf v).eval₂ ι β ^ 2 ≠ 0 :=
        mul_ne_zero (hcop_eval_ne hcop_den β hβ) (pow_ne_zero 2 (hcop_eval_ne hcopV.symm β hβ))
      exact mul_left_cancel₀ hne (hmul1.trans (mul_inv_cancel₀ hne).symm)
    apply sq_injective_char2
    have h1 : (ι (phaseF v)) ^ 2 =
        ι (resMod d₀ (r * num * polyInvMod d₀ (den₀ * (V_hi + polyOf v) ^ 2))) := by
      rw [← map_pow]
      congr 1
      change (frobeniusEquiv F 2) ((frobeniusEquiv F 2).symm _) = _
      exact (frobeniusEquiv F 2).apply_symm_apply _
    rw [h1, algebraMap_resMod_eq_sum_roots hd₀ (by omega) hScard hsplitS, CharTwo.sum_sq]
    rw [← Finset.sum_coe_sort S]
    refine (Fintype.sum_equiv eS _ _ fun j ↦ ?_).symm
    have hβS : β_fn j ∈ S := (eS j).2
    rw [div_pow, sqrtL_sq, Polynomial.eval₂_mul, Polynomial.eval₂_mul, hinv_eval (β_fn j) hβS]
    have hden_eq : (∑ i : Fin D, ι (v i) * β_fn j ^ (i : ℕ)) + u_fn j =
        (V_hi + polyOf v).eval₂ ι (β_fn j) := by
      rw [Polynomial.eval₂_add, hpolyOf_eval, add_comm]
    rw [hden_eq]
    ring
  -- Match the `V_lo`-sum to the `Fin D → F` sum!
  have hsum_match :
      ((∑ V_lo ∈ (finite_degree_lt (F := F) D).toFinset.filter
          (fun V_lo ↦ IsCoprime (V_hi + V_lo) d₀),
        psi2 a (resMod d₀ (r * num * polyInvMod d₀ (den₀ * (V_hi + V_lo) ^ 2))) : ℤ) : ℝ) =
      ∑ v ∈ Finset.univ.filter (fun v : Fin D → F ↦
          ∀ j : Fin d', (∑ i : Fin D, ι (v i) * β_fn j ^ (i : ℕ)) + u_fn j ≠ 0),
        (psi2 a (phaseF v) : ℝ) := by
    rw [Int.cast_sum]
    symm
    refine Finset.sum_bij (fun v _ ↦ polyOf v) ?_ ?_ ?_ ?_
    · intro v hv
      have hgood := (Finset.mem_filter.mp hv).2
      exact Finset.mem_filter.mpr
        ⟨(finite_degree_lt (F := F) D).mem_toFinset.mpr (hpolyOf_deg v), (hcop_iff v).mpr hgood⟩
    · intro v₁ _ v₂ _ heq
      exact (Polynomial.degreeLTEquiv F D).symm.injective (Subtype.ext heq)
    · intro V_lo hV
      obtain ⟨hVdeg, hVcop⟩ := Finset.mem_filter.mp hV
      have hVmem : V_lo ∈ Polynomial.degreeLT F D :=
        Polynomial.mem_degreeLT.mpr ((finite_degree_lt (F := F) D).mem_toFinset.mp hVdeg)
      let v : Fin D → F := Polynomial.degreeLTEquiv F D ⟨V_lo, hVmem⟩
      have hpolyv : polyOf v = V_lo := by
        change ((Polynomial.degreeLTEquiv F D).symm (Polynomial.degreeLTEquiv F D ⟨V_lo, hVmem⟩) : F[X]) = V_lo
        rw [(Polynomial.degreeLTEquiv F D).symm_apply_apply]
      refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, (hcop_iff v).mp (by rwa [hpolyv])⟩, hpolyv⟩
    · intro v _
      have hsq : (phaseF v) ^ 2 =
          resMod d₀ (r * num * polyInvMod d₀ (den₀ * (V_hi + polyOf v) ^ 2)) := by
        change (frobeniusEquiv F 2) ((frobeniusEquiv F 2).symm _) = _
        exact (frobeniusEquiv F 2).apply_symm_apply _
      rw [← hsq, psi2_sq a (phaseF v) (pow_two_pow_eq_self_of_card hcard_nat _)]
  rw [hsum_match]
  have hbound := hAS D d' hD β_fn u_fn γ_fn hFrob hAct phaseF hphase_eq
  have hbinom := sum_two_pow_mul_choose_le_betaTwo_of_le (D := D) (K := d')
    (α := max 2 ((d' : ℝ) / (D : ℝ))) hD (le_max_left _ _) (le_max_right _ _)
  have hcard_eq : ((2 ^ a : ℕ) : ℝ) = (Fintype.card F : ℝ) := by rw [hcard]
  rw [hcard_eq] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_right hbinom (Real.rpow_nonneg (Nat.cast_nonneg _) _))

section BoundVIIMax2

variable {F : Type*} [Field F] [Fintype F] [CharP F 2]

omit [Fintype F] [CharP F 2] in
/-- If `d_til` is squarefree and `g_h = normalize (gcd d_til h)`, then `d₀ = d_til / g_h`
is monic, squarefree, and coprime to `h`. -/
private lemma squarefree_div_gcd_coprime' {d_til h : F[X]} (hd_mon : d_til.Monic)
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
  have hd_eq : d_til = g_h * d₀ := (EuclideanDomain.mul_div_cancel' hg_mon.ne_zero hg_dvd_d).symm
  have hd₀_mon : d₀.Monic := by
    have hlc : g_h.leadingCoeff * d₀.leadingCoeff = d_til.leadingCoeff := by
      rw [← Polynomial.leadingCoeff_mul, ← hd_eq]
    rw [hg_mon.leadingCoeff, one_mul, hd_mon.leadingCoeff] at hlc; exact hlc
  have hd₀_sqf : Squarefree d₀ := hd_sqf.squarefree_of_dvd ⟨g_h, by rw [mul_comm, ← hd_eq]⟩
  have hd₀_cop_h : IsCoprime d₀ h := by
    set w := EuclideanDomain.gcd d₀ h
    have hw_d₀ : w ∣ d₀ := EuclideanDomain.gcd_dvd_left d₀ h
    have hw_h : w ∣ h := EuclideanDomain.gcd_dvd_right d₀ h
    have hw_gh : g_h * w ∣ g_h * d₀ := mul_dvd_mul_left g_h hw_d₀
    have hg_dvd_h : g_h ∣ h := (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_right _ _)
    have hcop_gd₀ : IsCoprime g_h d₀ := by
      have h1 : Squarefree (g_h * d₀) := hd_eq ▸ hd_sqf
      set u := EuclideanDomain.gcd g_h d₀
      have hu_unit : IsUnit u :=
        h1 u (mul_dvd_mul (EuclideanDomain.gcd_dvd_left g_h d₀) (EuclideanDomain.gcd_dvd_right g_h d₀))
      obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu_unit
      refine ⟨EuclideanDomain.gcdA g_h d₀ * v, EuclideanDomain.gcdB g_h d₀ * v, ?_⟩
      have hab := EuclideanDomain.gcd_eq_gcd_ab g_h d₀
      linear_combination v * hab.symm + hv
    have hw_cop_gh : IsCoprime g_h w := isCoprime_of_dvd_right' hcop_gd₀ hw_d₀
    have hgw_dvd_h : g_h * w ∣ h := hw_cop_gh.mul_dvd hg_dvd_h hw_h
    have hgw_dvd_gcd : g_h * w ∣ EuclideanDomain.gcd d_til h :=
      EuclideanDomain.dvd_gcd (hd_eq.symm ▸ hw_gh) hgw_dvd_h
    have hgw_dvd_gh : g_h * w ∣ g_h := hgw_dvd_gcd.trans (normalize_associated _).symm.dvd
    obtain ⟨z, hz⟩ := hgw_dvd_gh
    have hwz : w * z = 1 := mul_left_cancel₀ hg_mon.ne_zero (by rw [mul_one, ← mul_assoc, ← hz])
    refine ⟨EuclideanDomain.gcdA d₀ h * z, EuclideanDomain.gcdB d₀ h * z, ?_⟩
    have hab := EuclideanDomain.gcd_eq_gcd_ab d₀ h
    linear_combination z * hab.symm + hwz
  exact ⟨hg_mon, hd₀_mon, hd₀_sqf, hd_eq, hd₀_cop_h⟩

omit [CharP F 2] in
/-- Degenerate `(d₀, r)` pairs count: `d₀ ∈ M_{d'}`, `r ≠ 0`, `deg r < d' - d_b`,
`(gcd d₀ r).natDegree ≥ d' - D` has count `≤ (d' + 1) * q^(d' - d_b + D)`. -/
private lemma card_degenerate_d0_r_le' {d' d_b D : ℕ} (hdb : d_b < d') (hD : D < d') :
    Set.ncard {p : F[X] × F[X] | p.1 ∈ monicOfDegree F d' ∧ p.2 ≠ 0 ∧
      p.2.degree < ((d' - d_b : ℕ) : WithBot ℕ) ∧
      d' - D ≤ (EuclideanDomain.gcd p.1 p.2).natDegree} ≤
      (d' + 1) * Fintype.card F ^ (d' - d_b + D) := by
  classical
  let S := {p : F[X] × F[X] | p.1 ∈ monicOfDegree F d' ∧ p.2 ≠ 0 ∧
    p.2.degree < ((d' - d_b : ℕ) : WithBot ℕ) ∧
    d' - D ≤ (EuclideanDomain.gcd p.1 p.2).natDegree}
  let Piece (t : ℕ) : Set (F[X] × F[X]) :=
    {p ∈ S | (EuclideanDomain.gcd p.1 p.2).natDegree = t}
  have hcov : S ⊆ ⋃ t ∈ (Finset.Icc (d' - D) d' : Set ℕ), Piece t := by
    rintro ⟨d₀, r⟩ hp
    have hle : (EuclideanDomain.gcd d₀ r).natDegree ≤ d' := by
      have h := Polynomial.natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left d₀ r) hp.1.1.ne_zero
      rwa [hp.1.2] at h
    exact Set.mem_iUnion₂.mpr ⟨(EuclideanDomain.gcd d₀ r).natDegree,
      Finset.mem_Icc.mpr ⟨hp.2.2.2, hle⟩, hp, rfl⟩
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
        set g := normalize (EuclideanDomain.gcd d₀ r)
        have hgc_ne : EuclideanDomain.gcd d₀ r ≠ 0 :=
          fun h0 ↦ hd₀.1.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
        have hg_mon : g.Monic := Polynomial.monic_normalize hgc_ne
        have hg_deg : g.natDegree = t := by
          dsimp only at ht_eq
          dsimp only [g]
          rw [Polynomial.natDegree_normalize]
          exact ht_eq
        have hg_dvd_d₀ : g ∣ d₀ := (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_left _ _)
        have hg_dvd_r : g ∣ r := (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_right _ _)
        set e := d₀ / g; set r₀ := r / g
        have hd₀_eq : g * e = d₀ := EuclideanDomain.mul_div_cancel' hg_mon.ne_zero hg_dvd_d₀
        have hr_eq : g * r₀ = r := EuclideanDomain.mul_div_cancel' hg_mon.ne_zero hg_dvd_r
        have he_mon : e.Monic := monic_div_of_dvd hd₀.1 hg_mon hg_dvd_d₀
        have he_deg : e.natDegree = d' - t := by
          rw [natDegree_div_of_dvd hd₀.1.ne_zero hg_mon.ne_zero hg_dvd_d₀, hd₀.2, hg_deg]
        have hr₀_ne : r₀ ≠ 0 := fun h0 ↦ hr_ne (by rw [← hr_eq, h0, mul_zero])
        have hr₀_deg : r₀.degree < ((d' - d_b - t : ℕ) : WithBot ℕ) := by
          have h1 : r.natDegree < d' - d_b := by
            rwa [Polynomial.degree_eq_natDegree hr_ne, Nat.cast_lt] at hr_deg
          have h2 := Polynomial.natDegree_mul hg_mon.ne_zero hr₀_ne
          rw [hr_eq, hg_deg] at h2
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
        refine Nat.mul_le_mul_right _ ?_; rw [Nat.card_Icc]; omega

/-- Step 1 of Bound VII (identical to `LargePrimeMeasure`, using public `monicDivisors`). -/
private lemma boundVII_max2_step1
    {h : F[X]} (hh : h ≠ 0) {n d_b d_d ℓ r_d_cut D_star : ℕ}
    (hbd : d_b ≤ d_d) (hsum : d_b + d_d ≤ n)
    (hD_pos : 1 ≤ D_star)
    (hD_hi : D_star + r_d_cut / 2 + 2 * ℓ ≤ (n - d_b + d_d) / 2)
    (hD_lt_d : D_star + r_d_cut + h.natDegree < d_d)
    (hdb_lt_d : d_b + r_d_cut + h.natDegree < d_d)
    {P : F[X]} (hP : P ∈ primesOfDegCoprime F h ℓ)
    {s_d : ℕ} (hs_d : 2 * s_d < r_d_cut)
    {g_h : F[X]} (hg_h : g_h ∈ monicDivisors h) :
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
  classical
  intro d' d_sqf K₁_til D0Fin VloFin goodVlo
  obtain ⟨hPpr, hPdeg, _⟩ := mem_primesOfDegCoprime.mp hP
  obtain ⟨hgh_mon, hgh_dvd⟩ := (mem_monicDivisors hh).mp hg_h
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
    dsimp only [VhiSet]; split_ifs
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
          have hlt := Polynomial.degree_modByMonic_lt V₁ hXD_mon
          rw [show V₁ %ₘ Polynomial.X ^ D_star = V_lo from rfl, hV₁_split,
            Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hV₁_ne,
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
            rw [← hV₁_split]; exact (Polynomial.leadingCoeff_add_of_degree_lt' hVlo_lt).symm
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
              rw [Polynomial.degree_eq_natDegree hV₁_ne, Polynomial.degree_X_pow, Nat.cast_lt]; omega
            exact hq0 ((Polynomial.divByMonic_eq_zero_iff hXD_mon).mpr hdeg_lt)
          rw [Set.mem_ofPred_eq, Polynomial.degree_eq_natDegree hq0,
            Polynomial.natDegree_divByMonic V₁ hXD_mon, Polynomial.natDegree_X_pow, Nat.cast_lt]
          omega
    have hd₀_dvd_dt : d₀ ∣ d_til := dvd_mul_left d₀ g_h
    have hcong1 : d₀ ∣ Polynomial.derivative d_til * a - P ^ 4 * V₁ ^ 2 := by
      have h1 := hd₀_dvd_dt.trans (derivative_mul_mod_eq_sq d_til a)
      rw [hQt_eq, mul_pow, ← pow_mul] at h1; exact h1
    have hcong2 : d₀ ∣ a * b + h := by
      have hd₀_dvd_d : d₀ ∣ d := by rw [hd_eq]; exact dvd_mul_of_dvd_right hd₀_dvd_dt _
      exact hd₀_dvd_d.trans ⟨c, by rw [hq.2.2.2.2.1, mul_comm]⟩
    have hcong3 : d₀ ∣ (P ^ 4 * V₁ ^ 2) * b + h * Polynomial.derivative d_til := by
      have hrew : (P ^ 4 * V₁ ^ 2) * b + h * Polynomial.derivative d_til =
          Polynomial.derivative d_til * (a * b + h) -
          (Polynomial.derivative d_til * a - P ^ 4 * V₁ ^ 2) * b := by ring
      rw [hrew]; exact dvd_sub (dvd_mul_of_dvd_right hcong2 _) (dvd_mul_of_dvd_left hcong1 _)
    have hcop_d₀_hdt : IsCoprime d₀ (h * Polynomial.derivative d_til) := by
      have hcop_dt := isCoprime_derivative_of_squarefree hdt_sqf
      have hcop_d₀_dt' : IsCoprime d₀ (Polynomial.derivative d_til) := by
        rw [show d_til = g_h * d₀ from rfl] at hcop_dt; exact IsCoprime.of_mul_left_right hcop_dt
      exact hd₀_h.mul_right hcop_d₀_dt'
    have hcop_V₁ : IsCoprime (V_hi + V_lo) d₀ := by
      rw [hV₁_split]
      set w := EuclideanDomain.gcd V₁ d₀
      have hw_V₁ : w ∣ V₁ := EuclideanDomain.gcd_dvd_left V₁ d₀
      have hw_d₀ : w ∣ d₀ := EuclideanDomain.gcd_dvd_right V₁ d₀
      have hw_hdt : w ∣ h * Polynomial.derivative d_til := by
        have h1 : w ∣ (P ^ 4 * V₁ ^ 2) * b :=
          dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hw_V₁.trans (dvd_pow_self V₁ (by decide))) _) _
        exact (dvd_add_right h1).mp (hw_d₀.trans hcong3)
      obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp (hcop_d₀_hdt.isUnit_of_dvd' hw_d₀ hw_hdt)
      refine ⟨EuclideanDomain.gcdA V₁ d₀ * u, EuclideanDomain.gcdB V₁ d₀ * u, ?_⟩
      have hab := EuclideanDomain.gcd_eq_gcd_ab V₁ d₀; linear_combination u * hab.symm + hu
    have hcop_P4V2 : IsCoprime d₀ (P ^ 4 * (V_hi + V_lo) ^ 2) :=
      (hP_cop_d₀.symm.pow_right).mul_right (hcop_V₁.symm.pow_right)
    have hb_mod : d₀ ∣ b - h * Polynomial.derivative d_til *
        polyInvMod d₀ (P ^ 4 * (V_hi + V_lo) ^ 2) := by
      set U : F[X] := P ^ 4 * (V_hi + V_lo) ^ 2
      set invU : F[X] := polyInvMod d₀ U
      set H : F[X] := h * Polynomial.derivative d_til
      have hinv : d₀ ∣ U * invU - 1 := polyInvMod_spec hcop_P4V2
      have h1 : d₀ ∣ U * b + H := by dsimp only [U, H]; rw [hV₁_split]; exact hcong3
      have hrew : b + H * invU = (U * b + H) * invU - (U * invU - 1) * b := by ring
      rw [CharTwo.sub_eq_add]; change d₀ ∣ b + H * invU; rw [hrew]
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
        rw [Polynomial.sub_modByMonic] at h0; exact sub_eq_zero.mp h0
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
      rw [hmod_eq, (Polynomial.modByMonic_eq_self_iff hd₀.1).mpr hbX_lt_d₀]; exact hbX_deg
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
  have hfibT_le : ∀ t ∈ IdxTuple,
      Set.ncard (fibT t) ≤ Fintype.card F ^ ((n - d_b) - K₁_til) * Fintype.card F ^ h.natDegree := by
    rintro ⟨⟨g_d, d₀⟩, ⟨V_hi, V_lo⟩⟩ ht
    obtain ⟨p, hp, hmap⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨_, _, hpeq⟩ := Finset.mem_map.mp hmap
    have hp1 : p.1 = (g_d, d₀) := (Prod.mk.inj hpeq).1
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
          have hexp : (n - d_b - d_sqf) / 2 = (n - d_b) - K₁_til := by obtain ⟨r, hr⟩ := heven; omega
          rw [hf, hexp]
        · have hQmon := wronskianSqrt_mem_monicOfDegree_of_odd hdt_mon ha₀ (by omega) hodd
          rw [hQ₀] at hQmon
          have hf := ncard_fiber_wronskianSqrt_odd (F := F) hdt_mon hdt_sqf (by omega) hodd hQmon
          rw [Nat.card_eq_fintype_card] at hf
          have hexp : (n - d_b - d_sqf + 1) / 2 = (n - d_b) - K₁_til := by obtain ⟨r, hr⟩ := hodd; omega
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
            rw [← hae, ← hde]; exact hx.1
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
        ≤ ∑ p ∈ (GdFin ×ˢ D0Fin) ×ˢ VhiFin, ((goodVlo p.1.2 p.2).map _).card := Finset.card_biUnion_le
      _ = ∑ p ∈ (GdFin ×ˢ D0Fin) ×ˢ VhiFin, (goodVlo p.1.2 p.2).card :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.card_map _
      _ = ∑ gd ∈ GdFin ×ˢ D0Fin, ∑ V_hi ∈ VhiFin, (goodVlo gd.2 V_hi).card := Finset.sum_product ..
      _ = ∑ _g_d ∈ GdFin, ∑ d₀ ∈ D0Fin, ∑ V_hi ∈ VhiFin, (goodVlo d₀ V_hi).card := Finset.sum_product ..
      _ = Fintype.card F ^ s_d * ∑ d₀ ∈ D0Fin, ∑ V_hi ∈ VhiFin, (goodVlo d₀ V_hi).card := by
          rw [Finset.sum_const, smul_eq_mul, hGd]
  calc Set.ncard Target
      ≤ Set.ncard (⋃ t ∈ (IdxTuple : Set _), fibT t) := Set.ncard_le_ncard hcovT hUfinT
    _ ≤ ∑ t ∈ IdxTuple, Set.ncard (fibT t) := ncard_biUnion_finset_le' IdxTuple fibT hffT
    _ ≤ ∑ _t ∈ IdxTuple, Fintype.card F ^ ((n - d_b) - K₁_til) * Fintype.card F ^ h.natDegree :=
        Finset.sum_le_sum hfibT_le
    _ = IdxTuple.card * (Fintype.card F ^ ((n - d_b) - K₁_til) * Fintype.card F ^ h.natDegree) := by simp
    _ ≤ (Fintype.card F ^ s_d * ∑ d₀ ∈ D0Fin, ∑ V_hi ∈ VhiFin, (goodVlo d₀ V_hi).card) *
          (Fintype.card F ^ ((n - d_b) - K₁_til) * Fintype.card F ^ h.natDegree) :=
        Nat.mul_le_mul_right _ hIdx_card
    _ = Fintype.card F ^ (h.natDegree + s_d + ((n - d_b) - K₁_til)) *
          ∑ d₀ ∈ D0Fin, ∑ V_hi ∈ VhiFin, (goodVlo d₀ V_hi).card := by rw [pow_add, pow_add]; ring

/-- Bound VII using `ASVandermondeBoundMax2` (gives `betaTwo (max 2 (d_d / D_star)) ^ D_star`). -/
private lemma boundVII_count_le_of_as_bound_max2 {a : ℕ} (hcard : Fintype.card F = 2 ^ a)
    (hAS : ASVandermondeBoundMax2 F a)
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
         ((D_star : ℝ) + 1) * (betaTwo (max 2 ((d_d : ℝ) / (D_star : ℝ)))) ^ D_star *
           (Fintype.card F : ℝ) ^ ((((n + d_d - d_b : ℕ) : ℝ) - (ℓ : ℝ) -
             (D_star : ℝ) / 2 + 1 / 2))) := by
  classical
  set q : ℝ := (Fintype.card F : ℝ)
  have hqpos : (0 : ℝ) < q := by simp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  have hq1 : (1 : ℝ) ≤ q := by simp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  have hcard_nat : Nat.card F = 2 ^ a := by rwa [Nat.card_eq_fintype_card]
  have hmax2_gt1 : (1 : ℝ) < max 2 ((d_d : ℝ) / (D_star : ℝ)) :=
    lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_left _ _)
  have hbeta_pos : 0 < betaTwo (max 2 ((d_d : ℝ) / (D_star : ℝ))) := betaTwo_pos hmax2_gt1
  have hperPsg : ∀ P ∈ primesOfDegCoprime F h ℓ, ∀ s_d : ℕ, 2 * s_d < r_d_cut →
      ∀ g_h ∈ monicDivisors h,
      (Set.ncard {x ∈ sum3Quads F h n d_b d_d |
        IsCoprime P (x.2.1 * x.2.2.2) ∧ wronskianSqrt x.2.2.2 x.1 ≠ 0 ∧
        P ^ 2 ∣ wronskianSqrt x.2.2.2 x.1 ∧
        ∃ g_d d₀ : F[X], g_d ∈ monicOfDegree F s_d ∧
          d₀ ∈ monicOfDegree F (d_d - 2 * s_d - g_h.natDegree) ∧
          Squarefree (g_h * d₀) ∧ IsCoprime d₀ h ∧
          x.2.2.2 = g_d ^ 2 * (g_h * d₀)} : ℝ) ≤
        q ^ h.natDegree *
          (q ^ (n + s_d - 2 * ℓ) +
           ((d_d : ℝ) + 1) * q ^ (n + D_star + s_d - d_b - 2 * ℓ) +
           ((D_star : ℝ) + 1) * (betaTwo (max 2 ((d_d : ℝ) / (D_star : ℝ)))) ^ D_star *
             q ^ ((((n + d_d - d_b : ℕ) : ℝ) - 2 * (ℓ : ℝ) - (D_star : ℝ) / 2 + 1 / 2))) := by
    intro P hP s_d hs_d g_h hg_h
    obtain ⟨_, hgh_dvd⟩ := (mem_monicDivisors hh).mp hg_h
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
      boundVII_max2_step1 hh hbd hsum hD_pos hD_hi hD_lt_d hdb_lt_d hP hs_d hg_h
    have hTarget_step1 : (Set.ncard Target : ℝ) ≤
        q ^ (h.natDegree + s_d + ((n - d_b) - K₁_til)) *
          ∑ d₀ ∈ D0Fin, ∑ V_hi ∈ VhiFin, ((goodVlo d₀ V_hi).card : ℝ) := by
      simp only [q]; exact_mod_cast hnat_step1
    let innerAbs (d₀ V_hi r : F[X]) : ℝ :=
      |((∑ V_lo ∈ VloFin.filter (fun V_lo ↦ IsCoprime (V_hi + V_lo) d₀),
          psi2 a (resMod d₀ (r * (h * Polynomial.derivative (g_h * d₀)) *
            polyInvMod d₀ (P ^ 4 * (V_hi + V_lo) ^ 2))) : ℤ) : ℝ)|
    have hgoodVlo_le : ∀ d₀ ∈ D0Fin, ∀ V_hi ∈ VhiFin,
        ((goodVlo d₀ V_hi).card : ℝ) ≤ (q ^ (d' - d_b))⁻¹ * ∑ r ∈ Rfin, innerAbs d₀ V_hi r := by
      intro d₀ hd₀_flt V_hi _
      have hd₀ : d₀ ∈ monicOfDegree F d' :=
        (monicOfDegree_finite _).mem_toFinset.mp (Finset.mem_filter.mp hd₀_flt).1
      let Vcop := VloFin.filter (fun V_lo ↦ IsCoprime (V_hi + V_lo) d₀)
      let Rfn (V_lo : F[X]) : F[X] :=
        (h * Polynomial.derivative (g_h * d₀) *
          polyInvMod d₀ (P ^ 4 * (V_hi + V_lo) ^ 2) + Polynomial.X ^ d_b) %ₘ d₀
      have hint_eq : ((goodVlo d₀ V_hi).card : ℤ) * ((Fintype.card F ^ (d' - d_b) : ℕ) : ℤ) =
          ∑ r ∈ Rfin, psi2 a (resMod d₀ (r * Polynomial.X ^ d_b)) *
            ∑ V_lo ∈ Vcop, psi2 a (resMod d₀ (r * (h * Polynomial.derivative (g_h * d₀)) *
              polyInvMod d₀ (P ^ 4 * (V_hi + V_lo) ^ 2))) := by
        have hlhs : ((goodVlo d₀ V_hi).card : ℤ) * ((Fintype.card F ^ (d' - d_b) : ℕ) : ℤ) =
            ∑ V_lo ∈ Vcop,
              if (Rfn V_lo).degree < (d_b : WithBot ℕ) then
                ((Fintype.card F ^ (d' - d_b) : ℕ) : ℤ) else 0 := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          congr 2; apply congrArg Finset.card; ext V_lo
          simp only [goodVlo, Vcop, Rfn, Finset.mem_filter]; tauto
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
            rwa [Polynomial.degree_eq_natDegree hd₀.1.ne_zero, hd₀.2] at h1
          rw [← sum_psi2_resMod_degreeLT hcard hd₀ hd'_gt_db hRlt]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hcongr : resMod d₀ (r * Rfn V_lo) =
              resMod d₀ (r * Polynomial.X ^ d_b) +
              resMod d₀ (r * (h * Polynomial.derivative (g_h * d₀)) *
                polyInvMod d₀ (P ^ 4 * (V_hi + V_lo) ^ 2)) := by
            rw [← resMod_add]
            refine resMod_congr hd₀.1 ?_
            set A_pol := h * Polynomial.derivative (g_h * d₀) *
              polyInvMod d₀ (P ^ 4 * (V_hi + V_lo) ^ 2) + Polynomial.X ^ d_b
            have hdiv := Polynomial.modByMonic_add_div A_pol d₀
            have hmod_dvd : d₀ ∣ Rfn V_lo - A_pol := ⟨-(A_pol /ₘ d₀), by dsimp only [Rfn]; linear_combination hdiv⟩
            have hrew : r * Rfn V_lo - (r * Polynomial.X ^ d_b +
                r * (h * Polynomial.derivative (g_h * d₀)) *
                  polyInvMod d₀ (P ^ 4 * (V_hi + V_lo) ^ 2)) = r * (Rfn V_lo - A_pol) := by
              dsimp only [A_pol]; ring
            rw [hrew]; exact dvd_mul_of_dvd_right hmod_dvd r
          rw [hcongr, psi2_add a _ _ (pow_two_pow_eq_self_of_card hcard_nat _)
            (pow_two_pow_eq_self_of_card hcard_nat _)]
        rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
        exact Finset.sum_congr rfl fun r _ ↦ (Finset.mul_sum ..).symm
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
      have htri : ((goodVlo d₀ V_hi).card : ℝ) * q ^ (d' - d_b) ≤ ∑ r ∈ Rfin, innerAbs d₀ V_hi r := by
        calc ((goodVlo d₀ V_hi).card : ℝ) * q ^ (d' - d_b)
            ≤ |((goodVlo d₀ V_hi).card : ℝ) * q ^ (d' - d_b)| := le_abs_self _
          _ = |∑ r ∈ Rfin, (psi2 a (resMod d₀ (r * Polynomial.X ^ d_b)) : ℝ) *
                ((∑ V_lo ∈ Vcop, psi2 a (resMod d₀ (r * (h * Polynomial.derivative (g_h * d₀)) *
                  polyInvMod d₀ (P ^ 4 * (V_hi + V_lo) ^ 2))) : ℤ) : ℝ)| := by rw [hreal_eq]
          _ ≤ ∑ r ∈ Rfin, |(psi2 a (resMod d₀ (r * Polynomial.X ^ d_b)) : ℝ) *
                ((∑ V_lo ∈ Vcop, psi2 a (resMod d₀ (r * (h * Polynomial.derivative (g_h * d₀)) *
                  polyInvMod d₀ (P ^ 4 * (V_hi + V_lo) ^ 2))) : ℤ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ r ∈ Rfin, innerAbs d₀ V_hi r := by
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [abs_mul, abs_psi2_eq_one, one_mul]
      rw [inv_mul_eq_div, le_div_iff₀' (pow_pos hqpos _), mul_comm]; exact htri
    have htriv_inner : ∀ d₀ V_hi r, innerAbs d₀ V_hi r ≤ q ^ D_star := by
      intro d₀ V_hi r
      dsimp only [innerAbs]; rw [Int.cast_sum]
      calc |∑ V_lo ∈ VloFin.filter (fun V_lo ↦ IsCoprime (V_hi + V_lo) d₀), _|
          ≤ ∑ V_lo ∈ VloFin.filter (fun V_lo ↦ IsCoprime (V_hi + V_lo) d₀),
              |(psi2 a (resMod d₀ (r * (h * Polynomial.derivative (g_h * d₀)) *
                polyInvMod d₀ (P ^ 4 * (V_hi + V_lo) ^ 2))) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ = ((VloFin.filter (fun V_lo ↦ IsCoprime (V_hi + V_lo) d₀)).card : ℝ) := by
            rw [Finset.sum_congr rfl (fun _ _ ↦ abs_psi2_eq_one _ _), Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ (VloFin.card : ℝ) := by exact_mod_cast Finset.card_filter_le ..
        _ = q ^ D_star := by
            simp only [q]
            have hc : VloFin.card = Fintype.card F ^ D_star := by
              rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_degree_lt, Nat.card_eq_fintype_card]
            exact_mod_cast hc
    have hD0_card : (D0Fin.card : ℝ) ≤ q ^ d' := by
      simp only [q]
      have h1 : D0Fin.card ≤ Fintype.card F ^ d' :=
        (Finset.card_filter_le ..).trans (by
          rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_monicOfDegree, Nat.card_eq_fintype_card])
      exact_mod_cast h1
    have hRfin_card : (Rfin.card : ℝ) = q ^ (d' - d_b) := by
      simp only [q]
      have h1 : Rfin.card = Fintype.card F ^ (d' - d_b) := by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_degree_lt, Nat.card_eq_fintype_card]
      exact_mod_cast h1
    have hVhi_cardR : (VhiFin.card : ℝ) = q ^ (K₁_til - 2 * ℓ - D_star) := by
      simp only [q]; exact_mod_cast hVhi_card
    have hperVhi : ∀ V_hi ∈ VhiFin,
        ∑ d₀ ∈ D0Fin, ∑ r ∈ Rfin, innerAbs d₀ V_hi r ≤
          q ^ d' * q ^ D_star +
          ((d_d : ℝ) + 1) * q ^ (d' - d_b + D_star) * q ^ D_star +
          q ^ d' * q ^ (d' - d_b) *
            (((D_star : ℝ) + 1) * (betaTwo (max 2 ((d_d : ℝ) / (D_star : ℝ)))) ^ D_star *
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
          intro p hp; simp only [DR0, DRdeg, DRgood, Finset.mem_union, Finset.mem_filter]
          by_cases hr0 : p.2 = 0
          · exact Or.inl (Or.inl ⟨hp, hr0⟩)
          · by_cases hdeg : d' - D_star ≤ (EuclideanDomain.gcd p.1 p.2).natDegree
            · exact Or.inl (Or.inr ⟨hp, hr0, hdeg⟩)
            · exact Or.inr ⟨hp, hr0, Nat.lt_of_not_le hdeg⟩
        have hunion : ∀ s t : Finset (F[X] × F[X]),
            ∑ p ∈ s ∪ t, innerAbs p.1 V_hi p.2 ≤
              (∑ p ∈ s, innerAbs p.1 V_hi p.2) + ∑ p ∈ t, innerAbs p.1 V_hi p.2 := fun s t ↦ by
          have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := fun p ↦ innerAbs p.1 V_hi p.2)
          have hi : 0 ≤ ∑ p ∈ s ∩ t, innerAbs p.1 V_hi p.2 := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
          linarith
        calc ∑ p ∈ DR, innerAbs p.1 V_hi p.2
            ≤ ∑ p ∈ (DR0 ∪ DRdeg) ∪ DRgood, innerAbs p.1 V_hi p.2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _
          _ ≤ (∑ p ∈ DR0 ∪ DRdeg, innerAbs p.1 V_hi p.2) + ∑ p ∈ DRgood, innerAbs p.1 V_hi p.2 := hunion _ _
          _ ≤ _ := add_le_add (hunion _ _) le_rfl
      have hDR0 : ∑ p ∈ DR0, innerAbs p.1 V_hi p.2 ≤ q ^ d' * q ^ D_star := by
        have hcard0 : (DR0.card : ℝ) ≤ q ^ d' := by
          have hle : DR0.card ≤ D0Fin.card :=
            Finset.card_le_card_of_injOn Prod.fst
              (fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
              (fun p₁ h1 p₂ h2 he ↦ Prod.ext he ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm))
          exact (by exact_mod_cast hle : (DR0.card : ℝ) ≤ (D0Fin.card : ℝ)).trans hD0_card
        calc ∑ p ∈ DR0, innerAbs p.1 V_hi p.2
            ≤ ∑ _p ∈ DR0, q ^ D_star := Finset.sum_le_sum fun p _ ↦ htriv_inner p.1 V_hi p.2
          _ = (DR0.card : ℝ) * q ^ D_star := by simp
          _ ≤ q ^ d' * q ^ D_star := mul_le_mul_of_nonneg_right hcard0 (by positivity)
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
            (card_degenerate_d0_r_le' (F := F) hd'_gt_db hd'_gt_D)
          rw [Set.ncard_coe_finset] at hnat
          have hnat2 : DRdeg.card ≤ (d_d + 1) * Fintype.card F ^ (d' - d_b + D_star) :=
            hnat.trans (Nat.mul_le_mul_right _ (by omega))
          simp only [q]; exact_mod_cast hnat2
        calc ∑ p ∈ DRdeg, innerAbs p.1 V_hi p.2
            ≤ ∑ _p ∈ DRdeg, q ^ D_star := Finset.sum_le_sum fun p _ ↦ htriv_inner p.1 V_hi p.2
          _ = (DRdeg.card : ℝ) * q ^ D_star := by simp
          _ ≤ ((d_d : ℝ) + 1) * q ^ (d' - d_b + D_star) * q ^ D_star :=
              mul_le_mul_of_nonneg_right hcard_deg (by positivity)
      have hDRgood : ∑ p ∈ DRgood, innerAbs p.1 V_hi p.2 ≤
          q ^ d' * q ^ (d' - d_b) *
            (((D_star : ℝ) + 1) * (betaTwo (max 2 ((d_d : ℝ) / (D_star : ℝ)))) ^ D_star *
              q ^ (((D_star : ℝ) + 1) / 2)) := by
        have hterm : ∀ p ∈ DRgood, innerAbs p.1 V_hi p.2 ≤
            ((D_star : ℝ) + 1) * (betaTwo (max 2 ((d_d : ℝ) / (D_star : ℝ)))) ^ D_star *
              q ^ (((D_star : ℝ) + 1) / 2) := by
          rintro ⟨d₀, r⟩ hmem
          obtain ⟨hprod, hrne, hgcd⟩ := Finset.mem_filter.mp hmem
          obtain ⟨hd₀_flt, _⟩ := Finset.mem_product.mp hprod
          obtain ⟨hd₀_m, hdt_sqf, hd₀_h, hP_d₀⟩ := Finset.mem_filter.mp hd₀_flt
          have hd₀ : d₀ ∈ monicOfDegree F d' := (monicOfDegree_finite _).mem_toFinset.mp hd₀_m
          have hd₀_sqf : Squarefree d₀ := hdt_sqf.squarefree_of_dvd (dvd_mul_left d₀ g_h)
          have hcop_dt' : IsCoprime d₀ (Polynomial.derivative (g_h * d₀)) :=
            IsCoprime.of_mul_left_right (isCoprime_derivative_of_squarefree hdt_sqf)
          have hcop_num : IsCoprime d₀ (h * Polynomial.derivative (g_h * d₀)) := hd₀_h.mul_right hcop_dt'
          have hcop_den : IsCoprime d₀ (P ^ 4) := hP_d₀.symm.pow_right
          have hAS_app := hAS D_star d' hD_pos hd'_gt_D d₀ r
            (h * Polynomial.derivative (g_h * d₀)) (P ^ 4) V_hi hd₀ hd₀_sqf
            hcop_num hcop_den hrne hgcd
          have hDposR : (0 : ℝ) < (D_star : ℝ) := by exact_mod_cast hD_pos
          have hr1 : (1 : ℝ) < max 2 ((d' : ℝ) / (D_star : ℝ)) :=
            lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_left _ _)
          have hmax_le : max 2 ((d' : ℝ) / (D_star : ℝ)) ≤ max 2 ((d_d : ℝ) / (D_star : ℝ)) :=
            max_le_max_left 2 (div_le_div_of_nonneg_right (by exact_mod_cast hd'_le_dd) hDposR.le)
          have hbeta_le : betaTwo (max 2 ((d' : ℝ) / (D_star : ℝ))) ≤
              betaTwo (max 2 ((d_d : ℝ) / (D_star : ℝ))) :=
            betaTwo_mono hr1 hmax2_gt1 hmax_le
          have hpow_le : (betaTwo (max 2 ((d' : ℝ) / (D_star : ℝ)))) ^ D_star ≤
              (betaTwo (max 2 ((d_d : ℝ) / (D_star : ℝ)))) ^ D_star :=
            pow_le_pow_left₀ (betaTwo_pos hr1).le hbeta_le D_star
          exact hAS_app.trans (by
            simpa only [q] using mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow_le (by positivity : (0 : ℝ) ≤ (D_star : ℝ) + 1))
              (Real.rpow_nonneg hqpos.le _))
        have hDRgood_card : (DRgood.card : ℝ) ≤ q ^ d' * q ^ (d' - d_b) := by
          have h1 : (DRgood.card : ℝ) ≤ (DR.card : ℝ) := by exact_mod_cast Finset.card_filter_le ..
          rw [Finset.card_product, Nat.cast_mul, hRfin_card] at h1
          exact h1.trans (mul_le_mul_of_nonneg_right hD0_card (by positivity))
        calc ∑ p ∈ DRgood, innerAbs p.1 V_hi p.2
            ≤ ∑ _p ∈ DRgood, ((D_star : ℝ) + 1) * (betaTwo (max 2 ((d_d : ℝ) / (D_star : ℝ)))) ^ D_star *
                q ^ (((D_star : ℝ) + 1) / 2) := Finset.sum_le_sum hterm
          _ = (DRgood.card : ℝ) * (((D_star : ℝ) + 1) *
                (betaTwo (max 2 ((d_d : ℝ) / (D_star : ℝ)))) ^ D_star *
                q ^ (((D_star : ℝ) + 1) / 2)) := by simp
          _ ≤ q ^ d' * q ^ (d' - d_b) * (((D_star : ℝ) + 1) *
                (betaTwo (max 2 ((d_d : ℝ) / (D_star : ℝ)))) ^ D_star *
                q ^ (((D_star : ℝ) + 1) / 2)) :=
              mul_le_mul_of_nonneg_right hDRgood_card (by positivity)
      rw [← Finset.sum_product']
      exact hpartR.trans (add_le_add (add_le_add hDR0 hDRdeg) hDRgood)
    set InnerBound : ℝ :=
      q ^ d' * q ^ D_star +
      ((d_d : ℝ) + 1) * q ^ (d' - d_b + D_star) * q ^ D_star +
      q ^ d' * q ^ (d' - d_b) *
        (((D_star : ℝ) + 1) * (betaTwo (max 2 ((d_d : ℝ) / (D_star : ℝ)))) ^ D_star *
          q ^ (((D_star : ℝ) + 1) / 2))
    have htriple :
        ∑ d₀ ∈ D0Fin, ∑ V_hi ∈ VhiFin, ∑ r ∈ Rfin, innerAbs d₀ V_hi r ≤
          (VhiFin.card : ℝ) * InnerBound := by
      calc ∑ d₀ ∈ D0Fin, ∑ V_hi ∈ VhiFin, ∑ r ∈ Rfin, innerAbs d₀ V_hi r
          = ∑ V_hi ∈ VhiFin, ∑ d₀ ∈ D0Fin, ∑ r ∈ Rfin, innerAbs d₀ V_hi r := Finset.sum_comm
        _ ≤ ∑ _V_hi ∈ VhiFin, InnerBound := Finset.sum_le_sum hperVhi
        _ = (VhiFin.card : ℝ) * InnerBound := by rw [Finset.sum_const, nsmul_eq_mul]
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
      rw [hVhi_cardR, ← Real.rpow_natCast q (d' - d_b), ← Real.rpow_neg hqpos.le,
        ← Real.rpow_natCast q (h.natDegree + s_d + ((n - d_b) - K₁_til)),
        ← Real.rpow_natCast q (K₁_til - 2 * ℓ - D_star), ← Real.rpow_natCast q h.natDegree,
        mul_assoc, mul_comm (q ^ (-((d' - d_b : ℕ) : ℝ))), ← mul_assoc,
        ← Real.rpow_add hqpos, ← Real.rpow_add hqpos, ← Real.rpow_add hqpos]
      congr 1
      have hK_le : K₁_til ≤ n - d_b := by omega
      have h1 : (h.natDegree + s_d + ((n - d_b) - K₁_til) + (K₁_til - 2 * ℓ - D_star) : ℕ) =
          h.natDegree + (s_d + (n - d_b) - 2 * ℓ - D_star) := by omega
      have h2 : ((h.natDegree + s_d + ((n - d_b) - K₁_til) : ℕ) : ℝ) +
          ((K₁_til - 2 * ℓ - D_star : ℕ) : ℝ) =
          (h.natDegree : ℝ) + ((s_d + (n - d_b) - 2 * ℓ - D_star : ℕ) : ℝ) := by
        rw [← Nat.cast_add, h1, Nat.cast_add]
      linarith
    have hcombine : (Set.ncard Target : ℝ) ≤ Pref * InnerBound := by
      calc (Set.ncard Target : ℝ)
          ≤ q ^ (h.natDegree + s_d + ((n - d_b) - K₁_til)) *
              ((q ^ (d' - d_b))⁻¹ * ∑ d₀ ∈ D0Fin, ∑ V_hi ∈ VhiFin, ∑ r ∈ Rfin, innerAbs d₀ V_hi r) :=
            hTarget_step1.trans (mul_le_mul_of_nonneg_left hsum_good (by positivity))
        _ ≤ q ^ (h.natDegree + s_d + ((n - d_b) - K₁_til)) *
              ((q ^ (d' - d_b))⁻¹ * ((VhiFin.card : ℝ) * InnerBound)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htriple (by positivity)) (by positivity)
        _ = Pref * InnerBound := by dsimp only [Pref]; ring
    -- Simplify the 3 product terms!
    have h2l_le_base : 2 * ℓ + D_star ≤ s_d + (n - d_b) := by omega
    have hsub1 : ((s_d + (n - d_b) - 2 * ℓ - D_star : ℕ) : ℝ) =
        (s_d : ℝ) + (n : ℝ) - (d_b : ℝ) - 2 * (ℓ : ℝ) - (D_star : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_sub (by omega),
        Nat.cast_mul, Nat.cast_ofNat]; ring
    have hsub2 : ((d' - d_b : ℕ) : ℝ) = (d' : ℝ) - (d_b : ℝ) := Nat.cast_sub (by omega)
    have hT1 : q ^ (((s_d + (n - d_b) - 2 * ℓ - D_star : ℕ) : ℝ) - ((d' - d_b : ℕ) : ℝ)) *
        (q ^ d' * q ^ D_star) = q ^ (n + s_d - 2 * ℓ) := by
      rw [← Real.rpow_natCast q d', ← Real.rpow_natCast q D_star, ← Real.rpow_add hqpos,
        ← Real.rpow_add hqpos, ← Real.rpow_natCast q (n + s_d - 2 * ℓ)]
      congr 1
      have hsub3 : ((n + s_d - 2 * ℓ : ℕ) : ℝ) = (n : ℝ) + (s_d : ℝ) - 2 * (ℓ : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      linarith only [hsub1, hsub2, hsub3]
    have hT2 : q ^ (((s_d + (n - d_b) - 2 * ℓ - D_star : ℕ) : ℝ) - ((d' - d_b : ℕ) : ℝ)) *
        (q ^ (d' - d_b + D_star) * q ^ D_star) = q ^ (n + D_star + s_d - d_b - 2 * ℓ) := by
      rw [← Real.rpow_natCast q (d' - d_b + D_star), ← Real.rpow_natCast q D_star,
        ← Real.rpow_add hqpos, ← Real.rpow_add hqpos,
        ← Real.rpow_natCast q (n + D_star + s_d - d_b - 2 * ℓ)]
      congr 1
      have hsub3 : ((d' - d_b + D_star : ℕ) : ℝ) = (d' : ℝ) - (d_b : ℝ) + (D_star : ℝ) := by
        rw [Nat.cast_add, hsub2]
      have hsub4 : ((n + D_star + s_d - d_b - 2 * ℓ : ℕ) : ℝ) =
          (n : ℝ) + (D_star : ℝ) + (s_d : ℝ) - (d_b : ℝ) - 2 * (ℓ : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_add,
          Nat.cast_mul, Nat.cast_ofNat]
      linarith only [hsub1, hsub2, hsub3, hsub4]
    have hT3 : q ^ (((s_d + (n - d_b) - 2 * ℓ - D_star : ℕ) : ℝ) - ((d' - d_b : ℕ) : ℝ)) *
        (q ^ d' * q ^ (d' - d_b) * q ^ (((D_star : ℝ) + 1) / 2)) ≤
        q ^ ((((n + d_d - d_b : ℕ) : ℝ) - 2 * (ℓ : ℝ) - (D_star : ℝ) / 2 + 1 / 2)) := by
      rw [← Real.rpow_natCast q d', ← Real.rpow_natCast q (d' - d_b), ← Real.rpow_add hqpos,
        ← Real.rpow_add hqpos, ← Real.rpow_add hqpos]
      refine Real.rpow_le_rpow_of_exponent_le hq1 ?_
      have hsub3 : ((n + d_d - d_b : ℕ) : ℝ) = (n : ℝ) + (d_d : ℝ) - (d_b : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add]
      have hd'_le : (d' : ℝ) + (s_d : ℝ) ≤ (d_d : ℝ) := by exact_mod_cast (show d' + s_d ≤ d_d by omega)
      linarith only [hsub1, hsub2, hsub3, hd'_le]
    refine hcombine.trans ?_
    rw [hPref_eq]
    dsimp only [InnerBound]
    have hexp_dist :
        q ^ h.natDegree *
          q ^ (((s_d + (n - d_b) - 2 * ℓ - D_star : ℕ) : ℝ) - ((d' - d_b : ℕ) : ℝ)) *
          (q ^ d' * q ^ D_star +
           ((d_d : ℝ) + 1) * q ^ (d' - d_b + D_star) * q ^ D_star +
           q ^ d' * q ^ (d' - d_b) *
             (((D_star : ℝ) + 1) * (betaTwo (max 2 ((d_d : ℝ) / (D_star : ℝ)))) ^ D_star *
               q ^ (((D_star : ℝ) + 1) / 2))) =
        q ^ h.natDegree *
          (q ^ (((s_d + (n - d_b) - 2 * ℓ - D_star : ℕ) : ℝ) - ((d' - d_b : ℕ) : ℝ)) * (q ^ d' * q ^ D_star) +
           ((d_d : ℝ) + 1) * (q ^ (((s_d + (n - d_b) - 2 * ℓ - D_star : ℕ) : ℝ) - ((d' - d_b : ℕ) : ℝ)) *
             (q ^ (d' - d_b + D_star) * q ^ D_star)) +
           ((D_star : ℝ) + 1) * (betaTwo (max 2 ((d_d : ℝ) / (D_star : ℝ)))) ^ D_star *
             (q ^ (((s_d + (n - d_b) - 2 * ℓ - D_star : ℕ) : ℝ) - ((d' - d_b : ℕ) : ℝ)) *
               (q ^ d' * q ^ (d' - d_b) * q ^ (((D_star : ℝ) + 1) / 2)))) := by ring
    rw [hexp_dist, hT1, hT2]
    gcongr
  -- Sum over `s_d, g_h, P`!
  have hperP : ∀ P ∈ primesOfDegCoprime F h ℓ,
      (Set.ncard {x ∈ sum3Quads F h n d_b d_d |
        (powPart x.2.2.2).natDegree < r_d_cut ∧
        IsCoprime P (x.2.1 * x.2.2.2) ∧
        wronskianSqrt x.2.2.2 x.1 ≠ 0 ∧
        P ^ 2 ∣ wronskianSqrt x.2.2.2 x.1} : ℝ) ≤
        ((r_d_cut : ℝ) + 1) * (2 : ℝ) ^ h.natDegree * q ^ h.natDegree *
          (q ^ (n + r_d_cut / 2 - 2 * ℓ) +
           ((d_d : ℝ) + 1) * q ^ (n + D_star + r_d_cut / 2 - d_b - 2 * ℓ) +
           ((D_star : ℝ) + 1) * (betaTwo (max 2 ((d_d : ℝ) / (D_star : ℝ)))) ^ D_star *
             q ^ ((((n + d_d - d_b : ℕ) : ℝ) - 2 * (ℓ : ℝ) - (D_star : ℝ) / 2 + 1 / 2))) := by
    intro P hP
    let S := {x ∈ sum3Quads F h n d_b d_d |
      (powPart x.2.2.2).natDegree < r_d_cut ∧
      IsCoprime P (x.2.1 * x.2.2.2) ∧
      wronskianSqrt x.2.2.2 x.1 ≠ 0 ∧
      P ^ 2 ∣ wronskianSqrt x.2.2.2 x.1}
    let SG := (Finset.range (r_d_cut / 2 + 1)).filter (fun s_d ↦ 2 * s_d < r_d_cut) ×ˢ
      monicDivisors h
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
      obtain ⟨hgh_mon, hd₀_mon, _, hdt_eq, hd₀_h⟩ := squarefree_div_gcd_coprime' (h := h) hdt_m hdt_sqf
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
        ⟨Finset.mem_range.mpr (by omega), by omega⟩, (mem_monicDivisors hh).mpr ⟨hgh_mon, hgh_dvd_h⟩⟩
    have hPfin : ∀ p ∈ SG, (Piece p).Finite :=
      fun _ _ ↦ (sum3Quads_finite h n d_b d_d).subset fun _ hx ↦ hx.1
    have hUfin : (⋃ p ∈ (SG : Set _), Piece p).Finite := SG.finite_toSet.biUnion hPfin
    have hsum_real : (Set.ncard S : ℝ) ≤ ∑ p ∈ SG, (Set.ncard (Piece p) : ℝ) := by
      exact_mod_cast (Set.ncard_le_ncard hcov hUfin).trans (ncard_biUnion_finset_le' SG Piece hPfin)
    have hSG_card : (SG.card : ℝ) ≤ ((r_d_cut : ℝ) + 1) * (2 : ℝ) ^ h.natDegree := by
      have h1 : SG.card ≤ (r_d_cut + 1) * 2 ^ h.natDegree := by
        rw [Finset.card_product]
        have ha : ((Finset.range (r_d_cut / 2 + 1)).filter (fun s_d ↦ 2 * s_d < r_d_cut)).card ≤
            r_d_cut + 1 := (Finset.card_filter_le ..).trans (by rw [Finset.card_range]; omega)
        exact Nat.mul_le_mul ha (card_monicDivisors_le hh)
      exact_mod_cast h1
    set B_SG : ℝ :=
      q ^ h.natDegree *
        (q ^ (n + r_d_cut / 2 - 2 * ℓ) +
         ((d_d : ℝ) + 1) * q ^ (n + D_star + r_d_cut / 2 - d_b - 2 * ℓ) +
         ((D_star : ℝ) + 1) * (betaTwo (max 2 ((d_d : ℝ) / (D_star : ℝ)))) ^ D_star *
           q ^ ((((n + d_d - d_b : ℕ) : ℝ) - 2 * (ℓ : ℝ) - (D_star : ℝ) / 2 + 1 / 2)))
    have hterm_SG : ∀ p ∈ SG, (Set.ncard (Piece p) : ℝ) ≤ B_SG := by
      rintro ⟨s_d, g_h⟩ hp
      obtain ⟨hs_flt, hgh_m⟩ := Finset.mem_product.mp hp
      have hs_lt : 2 * s_d < r_d_cut := (Finset.mem_filter.mp hs_flt).2
      have h1 := hperPsg P hP s_d hs_lt g_h hgh_m
      have hp1 : q ^ (n + s_d - 2 * ℓ) ≤ q ^ (n + r_d_cut / 2 - 2 * ℓ) :=
        pow_le_pow_right₀ hq1 (by omega)
      have hp2 : q ^ (n + D_star + s_d - d_b - 2 * ℓ) ≤ q ^ (n + D_star + r_d_cut / 2 - d_b - 2 * ℓ) :=
        pow_le_pow_right₀ hq1 (by omega)
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      gcongr
    calc (Set.ncard S : ℝ)
        ≤ ∑ p ∈ SG, (Set.ncard (Piece p) : ℝ) := hsum_real
      _ ≤ ∑ _p ∈ SG, B_SG := Finset.sum_le_sum hterm_SG
      _ = (SG.card : ℝ) * B_SG := by simp
      _ ≤ (((r_d_cut : ℝ) + 1) * (2 : ℝ) ^ h.natDegree) * B_SG :=
          mul_le_mul_of_nonneg_right hSG_card (by positivity)
      _ = ((r_d_cut : ℝ) + 1) * (2 : ℝ) ^ h.natDegree * q ^ h.natDegree *
            (q ^ (n + r_d_cut / 2 - 2 * ℓ) +
             ((d_d : ℝ) + 1) * q ^ (n + D_star + r_d_cut / 2 - d_b - 2 * ℓ) +
             ((D_star : ℝ) + 1) * (betaTwo (max 2 ((d_d : ℝ) / (D_star : ℝ)))) ^ D_star *
               q ^ ((((n + d_d - d_b : ℕ) : ℝ) - 2 * (ℓ : ℝ) - (D_star : ℝ) / 2 + 1 / 2))) := by
          dsimp only [B_SG]; ring
  have hPcard : ((primesOfDegCoprime F h ℓ).card : ℝ) ≤ q ^ ℓ := by
    simp only [q]; exact_mod_cast card_primesOfDegCoprime_le (F := F) h ℓ
  have h2l_le_n : 2 * ℓ ≤ n := by omega
  have h2l_le_nD : d_b + 2 * ℓ ≤ n + D_star + r_d_cut / 2 := by omega
  set B_P : ℝ :=
    ((r_d_cut : ℝ) + 1) * (2 : ℝ) ^ h.natDegree * q ^ h.natDegree *
      (q ^ (n + r_d_cut / 2 - 2 * ℓ) +
       ((d_d : ℝ) + 1) * q ^ (n + D_star + r_d_cut / 2 - d_b - 2 * ℓ) +
       ((D_star : ℝ) + 1) * (betaTwo (max 2 ((d_d : ℝ) / (D_star : ℝ)))) ^ D_star *
         q ^ ((((n + d_d - d_b : ℕ) : ℝ) - 2 * (ℓ : ℝ) - (D_star : ℝ) / 2 + 1 / 2)))
  calc sumN_P2_small_pow_d F h n d_b d_d ℓ r_d_cut
      ≤ ∑ _P ∈ primesOfDegCoprime F h ℓ, B_P := Finset.sum_le_sum hperP
    _ = ((primesOfDegCoprime F h ℓ).card : ℝ) * B_P := by simp
    _ ≤ q ^ ℓ * B_P := mul_le_mul_of_nonneg_right hPcard (by positivity)
    _ = ((r_d_cut : ℝ) + 1) * (2 : ℝ) ^ h.natDegree * q ^ h.natDegree *
          (q ^ ((n + r_d_cut / 2 - ℓ : ℕ) : ℝ) +
           ((d_d : ℝ) + 1) * q ^ ((n + D_star + r_d_cut / 2 - d_b - ℓ : ℕ) : ℝ) +
           ((D_star : ℝ) + 1) * (betaTwo (max 2 ((d_d : ℝ) / (D_star : ℝ)))) ^ D_star *
             q ^ ((((n + d_d - d_b : ℕ) : ℝ) - (ℓ : ℝ) - (D_star : ℝ) / 2 + 1 / 2))) := by
        dsimp only [B_P]
        have hp1 : q ^ ℓ * q ^ (n + r_d_cut / 2 - 2 * ℓ) = q ^ ((n + r_d_cut / 2 - ℓ : ℕ) : ℝ) := by
          rw [← pow_add, Real.rpow_natCast]; congr 1; omega
        have hp2 : q ^ ℓ * q ^ (n + D_star + r_d_cut / 2 - d_b - 2 * ℓ) =
            q ^ ((n + D_star + r_d_cut / 2 - d_b - ℓ : ℕ) : ℝ) := by
          rw [← pow_add, Real.rpow_natCast]; congr 1; omega
        have hp3 : q ^ ℓ * q ^ ((((n + d_d - d_b : ℕ) : ℝ) - 2 * (ℓ : ℝ) - (D_star : ℝ) / 2 + 1 / 2)) =
            q ^ ((((n + d_d - d_b : ℕ) : ℝ) - (ℓ : ℝ) - (D_star : ℝ) / 2 + 1 / 2)) := by
          rw [← Real.rpow_natCast q ℓ, ← Real.rpow_add hqpos]; congr 1; ring
        have hrew : q ^ ℓ * (((r_d_cut : ℝ) + 1) * (2 : ℝ) ^ h.natDegree * q ^ h.natDegree *
              (q ^ (n + r_d_cut / 2 - 2 * ℓ) +
               ((d_d : ℝ) + 1) * q ^ (n + D_star + r_d_cut / 2 - d_b - 2 * ℓ) +
               ((D_star : ℝ) + 1) * (betaTwo (max 2 ((d_d : ℝ) / (D_star : ℝ)))) ^ D_star *
                 q ^ ((((n + d_d - d_b : ℕ) : ℝ) - 2 * (ℓ : ℝ) - (D_star : ℝ) / 2 + 1 / 2)))) =
            ((r_d_cut : ℝ) + 1) * (2 : ℝ) ^ h.natDegree * q ^ h.natDegree *
              (q ^ ℓ * q ^ (n + r_d_cut / 2 - 2 * ℓ) +
               ((d_d : ℝ) + 1) * (q ^ ℓ * q ^ (n + D_star + r_d_cut / 2 - d_b - 2 * ℓ)) +
               ((D_star : ℝ) + 1) * (betaTwo (max 2 ((d_d : ℝ) / (D_star : ℝ)))) ^ D_star *
                 (q ^ ℓ * q ^ ((((n + d_d - d_b : ℕ) : ℝ) - 2 * (ℓ : ℝ) - (D_star : ℝ) / 2 + 1 / 2)))) := by
          ring
        rw [hrew, hp1, hp2, hp3]

private lemma sumN_P2_small_pow_d_le_ne_zero' (h : F[X]) (n d_b d_d ℓ r_d_cut : ℕ) :
    sumN_P2_small_pow_d F h n d_b d_d ℓ r_d_cut ≤ sumN_P2_ne_zero (F := F) h n d_b d_d ℓ := by
  unfold sumN_P2_small_pow_d sumN_P2_ne_zero N_P2_coprime_ne_zero
  refine Finset.sum_le_sum fun P _ ↦ ?_
  have hsub : {q ∈ sum3Quads F h n d_b d_d |
      (powPart q.2.2.2).natDegree < r_d_cut ∧ IsCoprime P (q.2.1 * q.2.2.2) ∧
      wronskianSqrt q.2.2.2 q.1 ≠ 0 ∧ P ^ 2 ∣ wronskianSqrt q.2.2.2 q.1} ⊆
      {q ∈ sum3Quads F h n d_b d_d |
      IsCoprime P (q.2.1 * q.2.2.2) ∧ wronskianSqrt q.2.2.2 q.1 ≠ 0 ∧
      P ^ 2 ∣ wronskianSqrt q.2.2.2 q.1} := fun _ hq ↦ ⟨hq.1, hq.2.2⟩
  exact_mod_cast Set.ncard_le_ncard hsub ((sum3Quads_finite h n d_b d_d).subset fun _ hq ↦ hq.1)

private lemma sumN_P2_ne_zero_le_sumN_P2' (h : F[X]) (n d_b d_d ℓ : ℕ) :
    sumN_P2_ne_zero (F := F) h n d_b d_d ℓ ≤ sumN_P2 (F := F) h n d_b d_d ℓ := by
  unfold sumN_P2_ne_zero sumN_P2 N_P2_coprime_ne_zero N_P2_coprime
  refine Finset.sum_le_sum fun P _ ↦ ?_
  have hsub : {q ∈ sum3Quads F h n d_b d_d |
      IsCoprime P (q.2.1 * q.2.2.2) ∧ wronskianSqrt q.2.2.2 q.1 ≠ 0 ∧
      P ^ 2 ∣ wronskianSqrt q.2.2.2 q.1} ⊆
      {q ∈ sum3Quads F h n d_b d_d |
      IsCoprime P (q.2.1 * q.2.2.2) ∧ P ^ 2 ∣ wronskianSqrt q.2.2.2 q.1} :=
    fun _ hq ↦ ⟨hq.1, hq.2.1, hq.2.2.2⟩
  exact_mod_cast Set.ncard_le_ncard hsub ((sum3Quads_finite h n d_b d_d).subset fun _ hq ↦ hq.1)

private lemma natDegree_wronskianSqrt_le_n' {h : F[X]} {n d_b d_d : ℕ}
    (hsum : d_b + d_d ≤ n)
    {q : F[X] × F[X] × F[X] × F[X]} (hq : q ∈ sum3Quads F h n d_b d_d) :
    (wronskianSqrt q.2.2.2 q.1).natDegree ≤ n := by
  by_cases h0 : wronskianSqrt q.2.2.2 q.1 = 0
  · simp [h0]
  · have hsq := wronskianSqrt_sq q.2.2.2 q.1
    have hdeg_sq : ((wronskianSqrt q.2.2.2 q.1) ^ 2).natDegree = 2 * (wronskianSqrt q.2.2.2 q.1).natDegree :=
      Polynomial.natDegree_pow _ 2
    have hw : (wronskian q.2.2.2 q.1).natDegree ≤ n - d_b + d_d := by
      have h1 : (Polynomial.derivative q.2.2.2 * q.1).natDegree ≤ n - d_b + d_d := by
        calc (Polynomial.derivative q.2.2.2 * q.1).natDegree
            ≤ (Polynomial.derivative q.2.2.2).natDegree + q.1.natDegree := Polynomial.natDegree_mul_le
          _ ≤ q.2.2.2.natDegree + q.1.natDegree :=
              Nat.add_le_add_right ((Polynomial.natDegree_derivative_le _).trans (Nat.sub_le _ 1)) _
          _ = d_d + (n - d_b) := by rw [hq.2.2.2.1.2, hq.1.2]
          _ = n - d_b + d_d := by omega
      have h2 : (q.2.2.2 * Polynomial.derivative q.1).natDegree ≤ n - d_b + d_d := by
        calc (q.2.2.2 * Polynomial.derivative q.1).natDegree
            ≤ q.2.2.2.natDegree + (Polynomial.derivative q.1).natDegree := Polynomial.natDegree_mul_le
          _ ≤ q.2.2.2.natDegree + q.1.natDegree :=
              Nat.add_le_add_left ((Polynomial.natDegree_derivative_le _).trans (Nat.sub_le _ 1)) _
          _ = d_d + (n - d_b) := by rw [hq.2.2.2.1.2, hq.1.2]
          _ = n - d_b + d_d := by omega
      unfold wronskian
      exact (Polynomial.natDegree_add_le _ _).trans (max_le h2 h1)
    rw [← hsq, hdeg_sq] at hw; omega

/-- Helper: `betaTwo 2 = 8` and `Real.logb 2 (betaTwo 2) = 3`. -/
private lemma logb_two_betaTwo_two : Real.logb 2 (betaTwo 2) = 3 := by
  have hb2 : betaTwo 2 = (2 : ℝ) ^ (3 : ℕ) := by
    unfold betaTwo
    have h1 : (2 : ℝ) - 1 = 1 := by norm_num
    rw [h1, Real.one_rpow, div_one]
    have h2 : (2 : ℝ) ^ (2 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by simp
    rw [h2]; norm_num
  rw [hb2, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  norm_num

/-- Helper: Bound II* closure for `sumN_P2_small_pow_d`. -/
private lemma sum3_closeII_max2 {h : F[X]} (hh : h ≠ 0) {n d_b d_d ℓ r_d_cut : ℕ}
    (hn_big : 1000000 ≤ n) (hbd : d_b ≤ d_d) (hsum : d_b + d_d ≤ n)
    (hbII : boundIIStar ((d_b : ℝ) / (n : ℝ)) ((d_d : ℝ) / (n : ℝ)) ((ℓ : ℝ) / (n : ℝ)) ≤ -(3 / 1000)) :
    sumN_P2_small_pow_d F h n d_b d_d ℓ r_d_cut ≤
      12 * (2 : ℝ) ^ h.natDegree * (Fintype.card F : ℝ) ^ (h.natDegree + 1) *
        ((n : ℝ) + 1) ^ 4 * (Fintype.card F : ℝ) ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ)) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hqpos : (0 : ℝ) < q := by simp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  have hq1 : (1 : ℝ) ≤ q := by simp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hnR : (1000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_big
  set ab : ℝ := (d_b : ℝ) / (n : ℝ)
  set ad : ℝ := (d_d : ℝ) / (n : ℝ)
  set x : ℝ := (ℓ : ℝ) / (n : ℝ)
  have hdb_eq : (d_b : ℝ) = (n : ℝ) * ab := by simp only [ab]; field_simp [hn_pos.ne']
  have hdd_eq : (d_d : ℝ) = (n : ℝ) * ad := by simp only [ad]; field_simp [hn_pos.ne']
  have hℓ_eq : (ℓ : ℝ) = (n : ℝ) * x := by simp only [x]; field_simp [hn_pos.ne']
  set PrefU : ℝ := 12 * (2 : ℝ) ^ h.natDegree * q ^ (h.natDegree + 1) * ((n : ℝ) + 1) ^ 4
  have hbase1_U : (1 : ℝ) ≤ (2 : ℝ) ^ h.natDegree * q ^ (h.natDegree + 1) * ((n : ℝ) + 1) ^ 4 :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hq1))
      (one_le_pow₀ (by linarith))
  have h1 := (sumN_P2_small_pow_d_le_ne_zero' h n d_b d_d ℓ r_d_cut).trans
    ((sumN_P2_ne_zero_le_sumN_P2' h n d_b d_d ℓ).trans (boundIIStar_count_le hh hbd hsum))
  unfold boundIIStar at hbII
  have hb1 : x - (ad - ab) ≤ -(3 / 1000 : ℝ) := (le_max_left _ _).trans hbII
  have hb2 : -x ≤ -(3 / 1000 : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hbII
  have hb3 : x - (1 - (ad - ab)) / 2 ≤ -(3 / 1000 : ℝ) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hbII
  have hx_le_du : ℓ ≤ d_d - d_b := by
    have : (ℓ : ℝ) ≤ (d_d : ℝ) - (d_b : ℝ) := by nlinarith only [hb1, hdb_eq, hdd_eq, hℓ_eq, hn_pos]
    have : (ℓ + d_b : ℝ) ≤ (d_d : ℝ) := by linarith
    have : ℓ + d_b ≤ d_d := by exact_mod_cast this
    omega
  have hexp1 : ((n + ℓ - (d_d - d_b) : ℕ) : ℝ) ≤ (1 - 1 / 1000 : ℝ) * (n : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_sub hbd]
    nlinarith only [hb1, hdb_eq, hdd_eq, hℓ_eq, hnR]
  have hexp2 : ((n + ℓ - min (2 * ℓ) ((n - d_d + d_b) / 2) : ℕ) : ℝ) ≤ (1 - 1 / 1000 : ℝ) * (n : ℝ) := by
    have hle_sub : min (2 * ℓ) ((n - d_d + d_b) / 2) ≤ n + ℓ := le_trans (min_le_right _ _) (by omega)
    rw [Nat.cast_sub hle_sub, Nat.cast_add, Nat.cast_min, Nat.cast_mul, Nat.cast_ofNat]
    have hK2 : (n : ℝ) * (1 - (ad - ab)) / 2 - 1 / 2 ≤ (((n - d_d + d_b) / 2 : ℕ) : ℝ) := by
      have hdivR : ((n - d_d + d_b : ℕ) : ℝ) ≤ 2 * (((n - d_d + d_b) / 2 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show n - d_d + d_b ≤ 2 * ((n - d_d + d_b) / 2) + 1 by omega)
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
      have h1 := mul_le_mul hdb_le hqpow (by positivity) (by positivity)
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ h.natDegree)
      linarith
    dsimp only [PrefU]; linarith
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

/-- Helper: Bound VI closure for `sumN_P2_small_pow_d`. -/
private lemma sum3_closeVI_max2 {a : ℕ} (hcard : Fintype.card F = 2 ^ a) (ha : 19 ≤ a)
    {h : F[X]} (hh : h ≠ 0) {n d_b d_d ℓ r_d_cut : ℕ}
    (hn_big : 1000000 ≤ n) (hbd : d_b ≤ d_d) (hsum : d_b + d_d ≤ n)
    (hdd : (d_d : ℝ) ≤ (55 / 100 : ℝ) * (n : ℝ)) (hℓ_pos : 1 ≤ ℓ)
    (hbVI : boundVI (a : ℝ) ((d_b : ℝ) / (n : ℝ)) ((d_d : ℝ) / (n : ℝ)) ((ℓ : ℝ) / (n : ℝ)) ≤ -(3 / 1000)) :
    sumN_P2_small_pow_d F h n d_b d_d ℓ r_d_cut ≤
      12 * (2 : ℝ) ^ h.natDegree * (Fintype.card F : ℝ) ^ (h.natDegree + 1) *
        ((n : ℝ) + 1) ^ 4 * (Fintype.card F : ℝ) ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ)) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hqpos : (0 : ℝ) < q := by simp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  have hq1 : (1 : ℝ) ≤ q := by simp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hnR : (1000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_big
  set aBits : ℝ := (a : ℝ)
  have haBits : (19 : ℝ) ≤ aBits := by simp only [aBits]; exact_mod_cast ha
  set ab : ℝ := (d_b : ℝ) / (n : ℝ)
  set ad : ℝ := (d_d : ℝ) / (n : ℝ)
  set x : ℝ := (ℓ : ℝ) / (n : ℝ)
  have hdb_eq : (d_b : ℝ) = (n : ℝ) * ab := by simp only [ab]; field_simp [hn_pos.ne']
  have hdd_eq : (d_d : ℝ) = (n : ℝ) * ad := by simp only [ad]; field_simp [hn_pos.ne']
  have hℓ_eq : (ℓ : ℝ) = (n : ℝ) * x := by simp only [x]; field_simp [hn_pos.ne']
  set PrefU : ℝ := 12 * (2 : ℝ) ^ h.natDegree * q ^ (h.natDegree + 1) * ((n : ℝ) + 1) ^ 4
  have h1 := (sumN_P2_small_pow_d_le_ne_zero' h n d_b d_d ℓ r_d_cut).trans
    (boundVI_count_le hh hbd hsum hℓ_pos)
  have hexp1 : ((n - (n - d_d + d_b) / 2 : ℕ) : ℝ) ≤ (1 - 1 / 1000 : ℝ) * (n : ℝ) := by
    have hle : (n - d_d + d_b) / 2 ≤ n := by omega
    rw [Nat.cast_sub hle]
    have hdivR : ((n - d_d + d_b : ℕ) : ℝ) ≤ 2 * (((n - d_d + d_b) / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show n - d_d + d_b ≤ 2 * ((n - d_d + d_b) / 2) + 1 by omega)
    have hc : ((n - d_d + d_b : ℕ) : ℝ) = (n : ℝ) - (d_d : ℝ) + (d_b : ℝ) := by
      rw [Nat.cast_add, Nat.cast_sub (by omega)]
    have hdb0 : (0 : ℝ) ≤ (d_b : ℝ) := Nat.cast_nonneg _
    linarith
  set E2 : ℕ := min ℓ ((n - d_d + d_b) / 2) + (d_d - n / 2)
  have hpow2 : (2 : ℝ) ^ E2 = q ^ ((E2 : ℝ) / aBits) := by
    rw [← Real.rpow_natCast (2 : ℝ) E2]
    exact two_rpow_eq_card_rpow (F := F) hcard (by omega) (E2 : ℝ)
  have hexp2 : (n : ℝ) + max (((n - d_d + d_b) / 2 : ℕ) : ℝ) (ℓ : ℝ) - 2 * (ℓ : ℝ) +
      (E2 : ℝ) / aBits ≤ (1 - 1 / 1000 : ℝ) * (n : ℝ) := by
    set K2 : ℝ := (1 - (ad - ab)) / 2
    have hK2_le : (((n - d_d + d_b) / 2 : ℕ) : ℝ) ≤ (n : ℝ) * K2 := by
      have hdivR : 2 * (((n - d_d + d_b) / 2 : ℕ) : ℝ) ≤ ((n - d_d + d_b : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_div_le (n - d_d + d_b) 2
      have hc : ((n - d_d + d_b : ℕ) : ℝ) = (n : ℝ) - (d_d : ℝ) + (d_b : ℝ) := by
        rw [Nat.cast_add, Nat.cast_sub (by omega)]
      have : (n : ℝ) * K2 = ((n : ℝ) - (d_d : ℝ) + (d_b : ℝ)) / 2 := by
        simp only [K2]; rw [hdb_eq, hdd_eq]; ring
      linarith
    have hmax_le : max (((n - d_d + d_b) / 2 : ℕ) : ℝ) (ℓ : ℝ) - 2 * (ℓ : ℝ) ≤
        (n : ℝ) * max (K2 - 2 * x) (-x) := by
      rw [sub_le_iff_le_add]
      refine max_le ?_ ?_
      · have h := le_max_left (K2 - 2 * x) (-x); nlinarith only [h, hK2_le, hℓ_eq, hn_pos]
      · have h := le_max_right (K2 - 2 * x) (-x); nlinarith only [h, hℓ_eq, hn_pos]
    have hmin_le : ((min ℓ ((n - d_d + d_b) / 2) : ℕ) : ℝ) ≤ (n : ℝ) * min x K2 := by
      rw [Nat.cast_min, mul_min_of_nonneg _ _ hn_pos.le]
      exact min_le_min (le_of_eq hℓ_eq) hK2_le
    have hdelta_le : ((d_d - n / 2 : ℕ) : ℝ) ≤ (n : ℝ) * max 0 (ad - 1 / 2) + 1 / 2 := by
      by_cases hd_le : d_d ≤ n / 2
      · rw [Nat.sub_eq_zero_of_le hd_le, Nat.cast_zero]
        have hnn : 0 ≤ (n : ℝ) * max (0 : ℝ) (ad - 1 / 2) := mul_nonneg hn_pos.le (le_max_left _ _)
        linarith
      · rw [Nat.cast_sub (by omega : n / 2 ≤ d_d)]
        have hdivR : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (show n ≤ 2 * (n / 2) + 1 by omega)
        have hm : ad - 1 / 2 ≤ max (0 : ℝ) (ad - 1 / 2) := le_max_right _ _
        nlinarith only [hdivR, hm, hdd_eq, hn_pos]
    have hE2_le : (E2 : ℝ) ≤ (n : ℝ) * (min x K2 + max 0 (ad - 1 / 2)) + 1 / 2 := by
      dsimp only [E2]; rw [Nat.cast_add]; linarith
    have hdiv_le : (E2 : ℝ) / aBits ≤ (n : ℝ) * ((min x K2 + max 0 (ad - 1 / 2)) / aBits) + 1 / 2 := by
      have ha_pos : (0 : ℝ) < aBits := by linarith
      rw [div_le_iff₀ ha_pos]
      have hmul : (n : ℝ) * ((min x K2 + max 0 (ad - 1 / 2)) / aBits) * aBits =
          (n : ℝ) * (min x K2 + max 0 (ad - 1 / 2)) := by field_simp [ha_pos.ne']
      nlinarith only [hE2_le, hmul, haBits]
    unfold boundVI at hbVI; dsimp only at hbVI
    change max (K2 - 2 * x) (-x) + (min x K2 + max 0 (ad - 1 / 2)) / aBits ≤ -(3 / 1000) at hbVI
    nlinarith only [hmax_le, hdiv_le, hbVI, hnR]
  have hcoeff : (n : ℝ) * ((d_b : ℝ) + 1) * q ^ h.natDegree +
      ((n : ℝ) + 1) ^ 4 * q * (2 : ℝ) ^ (h.natDegree / 2 + 2) ≤ PrefU := by
    have h1 : (n : ℝ) * ((d_b : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ 4 := by
      have hdb_n : (d_b : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show d_b ≤ n by omega)
      have hsq : (n : ℝ) * ((d_b : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ 2 := by
        simpa [sq] using mul_le_mul (by linarith : (n : ℝ) ≤ (n : ℝ) + 1) (by linarith : (d_b : ℝ) + 1 ≤ (n : ℝ) + 1)
          (by positivity) (by positivity)
      have h24 : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 4 :=
        pow_le_pow_right₀ (by linarith) (by decide : 2 ≤ 4)
      linarith
    have h2 : q ^ h.natDegree ≤ (2 : ℝ) ^ h.natDegree * q ^ (h.natDegree + 1) := by
      have ha1 : (1 : ℝ) ≤ (2 : ℝ) ^ h.natDegree := one_le_pow₀ (by norm_num)
      have ha2 : q ^ h.natDegree ≤ q ^ (h.natDegree + 1) := pow_le_pow_right₀ hq1 (Nat.le_succ _)
      calc q ^ h.natDegree = 1 * q ^ h.natDegree := (one_mul _).symm
        _ ≤ _ := mul_le_mul ha1 ha2 (by positivity) (by positivity)
    have ht1 : (n : ℝ) * ((d_b : ℝ) + 1) * q ^ h.natDegree ≤
        (2 : ℝ) ^ h.natDegree * q ^ (h.natDegree + 1) * ((n : ℝ) + 1) ^ 4 := by
      have := mul_le_mul h1 h2 (by positivity) (by positivity); linarith
    have h3 : (2 : ℝ) ^ (h.natDegree / 2 + 2) ≤ 4 * (2 : ℝ) ^ h.natDegree := by
      rw [pow_add]
      have hle : (2 : ℝ) ^ (h.natDegree / 2) ≤ (2 : ℝ) ^ h.natDegree :=
        pow_le_pow_right₀ (by norm_num) (Nat.div_le_self _ _)
      linarith
    have h4 : q ≤ q ^ (h.natDegree + 1) := by
      simpa [pow_one] using pow_le_pow_right₀ hq1 (show 1 ≤ h.natDegree + 1 by omega)
    have ht2 : ((n : ℝ) + 1) ^ 4 * q * (2 : ℝ) ^ (h.natDegree / 2 + 2) ≤
        4 * (2 : ℝ) ^ h.natDegree * q ^ (h.natDegree + 1) * ((n : ℝ) + 1) ^ 4 := by
      have hmul := mul_le_mul_of_nonneg_left (mul_le_mul h4 h3 (by positivity) (by positivity))
        (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ 4)
      linarith
    have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ h.natDegree * q ^ (h.natDegree + 1) * ((n : ℝ) + 1) ^ 4 := by positivity
    dsimp only [PrefU]; linarith only [ht1, ht2, hnn]
  have hterm2_eq : ((n : ℝ) + 1) ^ 4 * q * (2 : ℝ) ^ (h.natDegree / 2 + 2) *
        q ^ ((n : ℝ) + max (((n - d_d + d_b) / 2 : ℕ) : ℝ) (ℓ : ℝ) - 2 * (ℓ : ℝ)) * (2 : ℝ) ^ E2 =
      ((n : ℝ) + 1) ^ 4 * q * (2 : ℝ) ^ (h.natDegree / 2 + 2) *
        q ^ ((n : ℝ) + max (((n - d_d + d_b) / 2 : ℕ) : ℝ) (ℓ : ℝ) - 2 * (ℓ : ℝ) + (E2 : ℝ) / aBits) := by
    rw [hpow2, mul_assoc, ← Real.rpow_add hqpos]
  calc sumN_P2_small_pow_d F h n d_b d_d ℓ r_d_cut
      ≤ _ := h1
    _ = (n : ℝ) * ((d_b : ℝ) + 1) * q ^ h.natDegree * q ^ ((n - (n - d_d + d_b) / 2 : ℕ) : ℝ) +
        ((n : ℝ) + 1) ^ 4 * q * (2 : ℝ) ^ (h.natDegree / 2 + 2) *
          q ^ ((n : ℝ) + max (((n - d_d + d_b) / 2 : ℕ) : ℝ) (ℓ : ℝ) - 2 * (ℓ : ℝ) + (E2 : ℝ) / aBits) := by
        rw [Real.rpow_natCast, hterm2_eq]
    _ ≤ (n : ℝ) * ((d_b : ℝ) + 1) * q ^ h.natDegree * q ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ)) +
        ((n : ℝ) + 1) ^ 4 * q * (2 : ℝ) ^ (h.natDegree / 2 + 2) * q ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ)) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 hexp1) (by positivity))
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 hexp2) (by positivity))
    _ = ((n : ℝ) * ((d_b : ℝ) + 1) * q ^ h.natDegree +
          ((n : ℝ) + 1) ^ 4 * q * (2 : ℝ) ^ (h.natDegree / 2 + 2)) *
          q ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ)) := by ring
    _ ≤ PrefU * q ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hqpos.le _)

/-- Helper: Branch 5 (Bound VII with max-2 guard) for `sum3_large_prime_per_ell_max2_le`. -/
private lemma sum3_large_prime_branch5_max2_le {a : ℕ} (hcard : Fintype.card F = 2 ^ a)
    (ha : 19 ≤ a) (hAS : ASVandermondeBoundMax2 F a) {h : F[X]} (hh : h ≠ 0)
    {n d_b d_d ℓ : ℕ}
    (hn : max 1000000 (2000 * h.natDegree + 10000) ≤ n)
    (hbd : d_b ≤ d_d)
    (hdd : (d_d : ℝ) ≤ (55 / 100 : ℝ) * (n : ℝ))
    (hsumR : (d_b : ℝ) + (d_d : ℝ) ≤ (969 / 1000 : ℝ) * (n : ℝ))
    (hℓ_lo : Nat.ceil ((3 / 1000 : ℝ) * (n : ℝ)) < ℓ)
    (hD_lo : 73 / 1000 < dStar ((d_b : ℝ) / (n : ℝ)) ((d_d : ℝ) / (n : ℝ)) ((ℓ : ℝ) / (n : ℝ)))
    (had_sub_D : 21 / 2000 < (d_d : ℝ) / (n : ℝ) - dStar ((d_b : ℝ) / (n : ℝ)) ((d_d : ℝ) / (n : ℝ)) ((ℓ : ℝ) / (n : ℝ)))
    (hbVII : boundVII (a : ℝ) ((d_b : ℝ) / (n : ℝ)) ((d_d : ℝ) / (n : ℝ)) ((ℓ : ℝ) / (n : ℝ)) ≤ -(3 / 1000)) :
    let m := n - d_b - d_d
    let T_pow := Nat.ceil ((1 / 500 : ℝ) * ((m : ℝ) / 4))
    let r_d_cut := T_pow / 4
    sumN_P2_small_pow_d F h n d_b d_d ℓ r_d_cut ≤
      12 * (2 : ℝ) ^ h.natDegree * (Fintype.card F : ℝ) ^ (h.natDegree + 1) *
        ((n : ℝ) + 1) ^ 4 * (Fintype.card F : ℝ) ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ)) := by
  intro m T_pow r_d_cut
  set q : ℝ := (Fintype.card F : ℝ)
  have hq4 : 4 ≤ Fintype.card F := by
    rw [hcard]; exact le_trans (by decide : 4 ≤ 2 ^ 19) (Nat.pow_le_pow_right (by decide) ha)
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
  have hab0 : (0 : ℝ) ≤ ab := div_nonneg (Nat.cast_nonneg _) hn_pos.le
  have had : ad ≤ 55 / 100 := (div_le_iff₀ hn_pos).mpr hdd
  have hℓ_R : (3 / 1000 : ℝ) * (n : ℝ) ≤ (ℓ : ℝ) := by
    have h1 := Nat.le_ceil ((3 / 1000 : ℝ) * (n : ℝ))
    have h2 : (Nat.ceil ((3 / 1000 : ℝ) * (n : ℝ)) : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ_lo
    linarith
  have hx : 3 / 1000 ≤ x := (le_div_iff₀ hn_pos).mpr hℓ_R
  have hℓ_pos : 1 ≤ ℓ := by
    have h1 : (1 : ℝ) ≤ (ℓ : ℝ) := by linarith
    exact_mod_cast h1
  have hT_lt : (T_pow : ℝ) < (m : ℝ) / 2000 + 1 := by
    have h1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (1 / 500 : ℝ) * ((m : ℝ) / 4)); linarith
  have hrd_R : (r_d_cut : ℝ) ≤ (n : ℝ) / 8000 + 1 := by
    have h1R : 4 * (r_d_cut : ℝ) ≤ (T_pow : ℝ) := by exact_mod_cast Nat.mul_div_le T_pow 4
    have hm_le : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show m ≤ n by omega)
    linarith
  have hrd_half_R : ((r_d_cut / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 16000 + 1 := by
    have h1R : 2 * ((r_d_cut / 2 : ℕ) : ℝ) ≤ (r_d_cut : ℝ) := by exact_mod_cast Nat.mul_div_le r_d_cut 2
    linarith
  have hrd_le_n : r_d_cut ≤ n := by
    have : (r_d_cut : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast this
  have hhn_R : (h.natDegree : ℝ) ≤ (n : ℝ) / 2000 := by
    have : (2000 * h.natDegree : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2000 * h.natDegree ≤ n by omega)
    linarith
  set PrefU : ℝ := 12 * (2 : ℝ) ^ h.natDegree * q ^ (h.natDegree + 1) * ((n : ℝ) + 1) ^ 4
  have hqh_le_U : q ^ h.natDegree ≤ (2 : ℝ) ^ h.natDegree * q ^ (h.natDegree + 1) * ((n : ℝ) + 1) ^ 4 := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ h.natDegree := one_le_pow₀ (by norm_num)
    have h2 : q ^ h.natDegree ≤ q ^ (h.natDegree + 1) := pow_le_pow_right₀ hq1 (Nat.le_succ _)
    have h3 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 4 := one_le_pow₀ (by linarith)
    calc q ^ h.natDegree = 1 * q ^ h.natDegree * 1 := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (by positivity) (by positivity)
  have hdb_eq : (d_b : ℝ) = (n : ℝ) * ab := by simp only [ab]; field_simp [hn_pos.ne']
  have hdd_eq : (d_d : ℝ) = (n : ℝ) * ad := by simp only [ad]; field_simp [hn_pos.ne']
  have hℓ_eq : (ℓ : ℝ) = (n : ℝ) * x := by simp only [x]; field_simp [hn_pos.ne']
  by_cases hRegA : 28 / 100 ≤ ad - ab
  · by_cases hx21 : x ≤ 21 / 100
    · refine sum3_closeII_max2 hh hn_big hbd hsum ?_
      change boundIIStar ab ad x ≤ -(3 / 1000)
      unfold boundIIStar
      exact max_le (by linarith only [hRegA, hx21])
        (max_le (by linarith only [hx]) (by linarith only [hab0, had, hx21]))
    · push Not at hx21
      refine sum3_closeVI_max2 hcard ha hh hn_big hbd hsum hdd hℓ_pos ?_
      change boundVI aBits ab ad x ≤ -(3 / 1000)
      unfold boundVI; dsimp only
      set K2 : ℝ := (1 - (ad - ab)) / 2
      have hK2_le : K2 ≤ 36 / 100 := by dsimp only [K2]; linarith only [hRegA]
      have hK2_nn : 0 ≤ K2 := by dsimp only [K2]; linarith only [hab0, had]
      have hmin_le : min x K2 ≤ 36 / 100 := (min_le_right x K2).trans hK2_le
      have hmin_nn : 0 ≤ min x K2 := le_min (by linarith only [hx]) hK2_nn
      have hdel_le : max 0 (ad - 1 / 2) ≤ 5 / 100 := max_le (by norm_num) (by linarith only [had])
      have hdel_nn : 0 ≤ max 0 (ad - 1 / 2) := le_max_left 0 _
      have hdiv : (min x K2 + max 0 (ad - 1 / 2)) / aBits ≤ (41 / 100) / 19 :=
        (div_le_div_of_nonneg_left (by linarith only [hmin_nn, hdel_nn]) (by norm_num) haBits).trans
          (div_le_div_of_nonneg_right (by linarith only [hmin_le, hdel_le]) (by norm_num))
      have hmax : max (K2 - 2 * x) (-x) ≤ -(6 / 100) :=
        max_le (by linarith only [hK2_le, hx21]) (by linarith only [hx21])
      linarith only [hmax, hdiv]
  · push Not at hRegA
    by_cases hx_du : x ≤ ad - ab - 3 / 1000
    · refine sum3_closeII_max2 hh hn_big hbd hsum ?_
      change boundIIStar ab ad x ≤ -(3 / 1000)
      unfold boundIIStar
      exact max_le (by linarith only [hx_du])
        (max_le (by linarith only [hx]) (by linarith only [hRegA, hx_du]))
    · push Not at hx_du
      by_cases hdb_lt_d : d_b + r_d_cut + h.natDegree < d_d
      · set D_R : ℝ := (n : ℝ) * dStar ab ad x
        set D_star : ℕ := Nat.ceil D_R
        have hDR_pos : (0 : ℝ) < D_R := mul_pos hn_pos (by linarith)
        have hDR_le_D : D_R ≤ (D_star : ℝ) := Nat.le_ceil D_R
        have hD_lt_DR : (D_star : ℝ) < D_R + 1 := Nat.ceil_lt_add_one hDR_pos.le
        have hD_pos : 1 ≤ D_star := by
          have : (1 : ℝ) ≤ (D_star : ℝ) := by nlinarith only [hD_lo, hnR, hDR_le_D]
          exact_mod_cast this
        have hD_hi : D_star + r_d_cut / 2 + 2 * ℓ ≤ (n - d_b + d_d) / 2 := by
          have hK1_ge : ((n - d_b + d_d : ℕ) : ℝ) / 2 - 1 / 2 ≤ (((n - d_b + d_d) / 2 : ℕ) : ℝ) := by
            have hdivR : ((n - d_b + d_d : ℕ) : ℝ) ≤ 2 * (((n - d_b + d_d) / 2 : ℕ) : ℝ) + 1 := by
              exact_mod_cast (show n - d_b + d_d ≤ 2 * ((n - d_b + d_d) / 2) + 1 by omega)
            linarith
          have hK1_eq : ((n - d_b + d_d : ℕ) : ℝ) = (n : ℝ) * (1 + (ad - ab)) := by
            rw [Nat.cast_add, Nat.cast_sub (by omega), hdb_eq, hdd_eq]; ring
          have hDR_eq : D_R = (n : ℝ) * (1 + (ad - ab)) / 2 - 2 * (ℓ : ℝ) - (n : ℝ) / 1000 := by
            dsimp only [D_R]; unfold dStar; rw [hℓ_eq]; ring
          have hR : ((D_star + r_d_cut / 2 + 2 * ℓ : ℕ) : ℝ) ≤ (((n - d_b + d_d) / 2 : ℕ) : ℝ) := by
            push_cast; linarith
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
        have h7 := boundVII_count_le_of_as_bound_max2 hcard hAS hh hbd hsum hD_pos hD_hi hD_lt_d hdb_lt_d
        unfold boundVII at hbVII; dsimp only at hbVII
        have hb1 : -x ≤ -(3 / 1000 : ℝ) := (le_max_left _ _).trans hbVII
        have hb2 : dStar ab ad x - ab - x ≤ -(3 / 1000 : ℝ) :=
          ((le_max_left _ _).trans (le_max_right _ _)).trans hbVII
        have hb3_orig : (ad - ab) - x -
            dStar ab ad x * (1 / 2 - Real.logb 2 (betaTwo (ad / dStar ab ad x)) / aBits) ≤ -(3 / 1000 : ℝ) :=
          ((le_max_right _ _).trans (le_max_right _ _)).trans hbVII
        set α_max : ℝ := max 2 (ad / dStar ab ad x)
        set saveMax : ℝ := dStar ab ad x * (1 / 2 - Real.logb 2 (betaTwo α_max) / aBits)
        have hb3 : (ad - ab) - x - saveMax ≤ -(3 / 1000 : ℝ) := by
          by_cases h2le : 2 ≤ ad / dStar ab ad x
          · have hEq : α_max = ad / dStar ab ad x := max_eq_right h2le
            simpa only [saveMax, hEq] using hb3_orig
          · have hEq : α_max = 2 := max_eq_left (le_of_not_ge h2le)
            have hlog3 : Real.logb 2 (betaTwo α_max) = 3 := by rw [hEq]; exact logb_two_betaTwo_two
            have hdiv_le : 3 / aBits ≤ 3 / 19 :=
              div_le_div_of_nonneg_left (by norm_num) (by norm_num) haBits
            dsimp only [saveMax]; rw [hlog3]
            nlinarith only [hx_du, hD_lo, hdiv_le]
        have hexp1 : ((n + r_d_cut / 2 - ℓ : ℕ) : ℝ) ≤ (1 - 1 / 1000 : ℝ) * (n : ℝ) := by
          by_cases hle : ℓ ≤ n + r_d_cut / 2
          · rw [Nat.cast_sub hle, Nat.cast_add]; nlinarith only [hb1, hℓ_eq, hrd_half_R, hnR]
          · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero]; linarith
        have hexp2 : ((n + D_star + r_d_cut / 2 - d_b - ℓ : ℕ) : ℝ) ≤ (1 - 1 / 1000 : ℝ) * (n : ℝ) := by
          by_cases hle : d_b + ℓ ≤ n + D_star + r_d_cut / 2
          · rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_add]
            nlinarith only [hb2, hdb_eq, hℓ_eq, hD_lt_DR, hrd_half_R, hnR]
          · rw [show n + D_star + r_d_cut / 2 - d_b - ℓ = 0 by omega, Nat.cast_zero]; linarith
        have hD_posR : (0 : ℝ) < (D_star : ℝ) := by exact_mod_cast hD_pos
        have hr_disc_gt1 : (1 : ℝ) < max 2 ((d_d : ℝ) / (D_star : ℝ)) :=
          lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_left _ _)
        have hr_cont_gt1 : (1 : ℝ) < α_max :=
          lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_left _ _)
        have hratio_le : max 2 ((d_d : ℝ) / (D_star : ℝ)) ≤ α_max := by
          refine max_le_max_left 2 ?_
          have heq : ad / dStar ab ad x = (d_d : ℝ) / D_R := by
            dsimp only [D_R, ad]; field_simp [hn_pos.ne', (show dStar ab ad x ≠ 0 by linarith)]
          rw [heq]; exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hDR_pos hDR_le_D
        have hbeta_le : betaTwo (max 2 ((d_d : ℝ) / (D_star : ℝ))) ≤ betaTwo α_max :=
          betaTwo_mono hr_disc_gt1 hr_cont_gt1 hratio_le
        have hlogb_le : Real.logb 2 (betaTwo (max 2 ((d_d : ℝ) / (D_star : ℝ)))) ≤
            Real.logb 2 (betaTwo α_max) :=
          Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (betaTwo_pos hr_disc_gt1) hbeta_le
        have hlogb_lt6 : Real.logb 2 (betaTwo α_max) < 6 := by
          have hlt8 : α_max < 8 := max_lt (by norm_num)
            ((div_lt_iff₀ (by linarith only [hD_lo])).mpr (by linarith only [had, hD_lo]))
          exact (Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (betaTwo_pos hr_cont_gt1)
            (betaTwo_strictMono hr_cont_gt1 (by norm_num : (1 : ℝ) < 8) hlt8)).trans
            logb_two_betaTwo_eight_lt_six
        have hrate_nn : (0 : ℝ) ≤ 1 / 2 - Real.logb 2 (betaTwo α_max) / aBits := by
          have hdiv_lt : Real.logb 2 (betaTwo α_max) / aBits < 6 / 19 := by
            rw [div_lt_iff₀ (by linarith only [haBits] : (0 : ℝ) < aBits)]
            linarith only [hlogb_lt6, haBits]
          linarith only [hdiv_lt]
        have hsave_ge : (n : ℝ) * saveMax ≤
            (D_star : ℝ) * (1 / 2 - Real.logb 2 (betaTwo (max 2 ((d_d : ℝ) / (D_star : ℝ)))) / aBits) := by
          have h1 : (n : ℝ) * saveMax = D_R * (1 / 2 - Real.logb 2 (betaTwo α_max) / aBits) := by
            dsimp only [D_R, saveMax]; ring
          have h2 := mul_le_mul_of_nonneg_right hDR_le_D hrate_nn
          have h3 : 1 / 2 - Real.logb 2 (betaTwo α_max) / aBits ≤
              1 / 2 - Real.logb 2 (betaTwo (max 2 ((d_d : ℝ) / (D_star : ℝ)))) / aBits := by
            have h4 := div_le_div_of_nonneg_right hlogb_le (by linarith only [haBits] : (0 : ℝ) ≤ aBits)
            linarith only [h4]
          exact (h1 ▸ h2).trans (mul_le_mul_of_nonneg_left h3 hD_posR.le)
        have hbeta_pow : (betaTwo (max 2 ((d_d : ℝ) / (D_star : ℝ)))) ^ D_star =
            q ^ ((D_star : ℝ) * Real.logb 2 (betaTwo (max 2 ((d_d : ℝ) / (D_star : ℝ)))) / aBits) :=
          rpow_eq_card_rpow_logb (F := F) hcard (by omega) (betaTwo_pos hr_disc_gt1) D_star
        have hexp3 : (((n + d_d - d_b : ℕ) : ℝ) - (ℓ : ℝ) - (D_star : ℝ) / 2 + 1 / 2) +
            (D_star : ℝ) * Real.logb 2 (betaTwo (max 2 ((d_d : ℝ) / (D_star : ℝ)))) / aBits ≤
            (1 - 1 / 1000 : ℝ) * (n : ℝ) := by
          have hc : ((n + d_d - d_b : ℕ) : ℝ) = (n : ℝ) + (d_d : ℝ) - (d_b : ℝ) := by
            rw [Nat.cast_sub (by omega), Nat.cast_add]
          have hrew : (D_star : ℝ) * (1 / 2 - Real.logb 2 (betaTwo (max 2 ((d_d : ℝ) / (D_star : ℝ)))) / aBits) =
              (D_star : ℝ) / 2 - (D_star : ℝ) * Real.logb 2 (betaTwo (max 2 ((d_d : ℝ) / (D_star : ℝ)))) / aBits := by
            ring
          rw [hc]; nlinarith only [hb3, hdb_eq, hdd_eq, hℓ_eq, hsave_ge, hrew, hnR]
        have ht3_le : ((D_star : ℝ) + 1) * (betaTwo (max 2 ((d_d : ℝ) / (D_star : ℝ)))) ^ D_star *
              q ^ ((((n + d_d - d_b : ℕ) : ℝ) - (ℓ : ℝ) - (D_star : ℝ) / 2 + 1 / 2)) ≤
            ((D_star : ℝ) + 1) * q ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ)) := by
          rw [hbeta_pow, mul_assoc, ← Real.rpow_add hqpos]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 (by linarith only [hexp3]))
            (by positivity)
        have hcoeff : ((r_d_cut : ℝ) + 1) * (2 : ℝ) ^ h.natDegree * q ^ h.natDegree *
            (1 + ((d_d : ℝ) + 1) + ((D_star : ℝ) + 1)) ≤ PrefU := by
          have h1 : (r_d_cut : ℝ) + 1 ≤ (n : ℝ) + 1 := by
            have : (r_d_cut : ℝ) ≤ (n : ℝ) := by exact_mod_cast hrd_le_n
            linarith only [this]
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
          have hmul2 := mul_le_mul_of_nonneg_left (mul_le_mul hqpow hpoly (by positivity) (by positivity))
            (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ h.natDegree)
          have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ h.natDegree * q ^ (h.natDegree + 1) * ((n : ℝ) + 1) ^ 4 := by positivity
          dsimp only [PrefU]
          have hr1 : ((r_d_cut : ℝ) + 1) * (2 : ℝ) ^ h.natDegree * q ^ h.natDegree *
                (1 + ((d_d : ℝ) + 1) + ((D_star : ℝ) + 1)) =
              (2 : ℝ) ^ h.natDegree * (q ^ h.natDegree * (((r_d_cut : ℝ) + 1) *
                (1 + ((d_d : ℝ) + 1) + ((D_star : ℝ) + 1)))) := by ring
          have hr2 : (2 : ℝ) ^ h.natDegree * (q ^ (h.natDegree + 1) * (3 * ((n : ℝ) + 1) ^ 4)) =
              3 * ((2 : ℝ) ^ h.natDegree * q ^ (h.natDegree + 1) * ((n : ℝ) + 1) ^ 4) := by ring
          linarith only [hmul2, hnn, hr1, hr2]
        calc sumN_P2_small_pow_d F h n d_b d_d ℓ r_d_cut
            ≤ _ := h7
          _ ≤ ((r_d_cut : ℝ) + 1) * (2 : ℝ) ^ h.natDegree * q ^ h.natDegree *
                (q ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ)) +
                 ((d_d : ℝ) + 1) * q ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ)) +
                 ((D_star : ℝ) + 1) * q ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ))) :=
              mul_le_mul_of_nonneg_left (add_le_add
                (add_le_add (Real.rpow_le_rpow_of_exponent_le hq1 hexp1)
                  (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 hexp2) (by positivity)))
                ht3_le) (by positivity)
          _ = ((r_d_cut : ℝ) + 1) * (2 : ℝ) ^ h.natDegree * q ^ h.natDegree *
                (1 + ((d_d : ℝ) + 1) + ((D_star : ℝ) + 1)) * q ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ)) := by ring
          _ ≤ PrefU * q ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ)) :=
              mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hqpos.le _)
      · have h1 := (sumN_P2_small_pow_d_le_ne_zero' h n d_b d_d ℓ r_d_cut).trans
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

/-- **Per-degree 5-bound dispatch using `ASVandermondeBoundMax2`** (exact mirror of
`LargePrimeMeasure.sum3_large_prime_per_ell_le`, handling the `ad / dStar < 2` subcase cleanly). -/
private lemma sum3_large_prime_per_ell_max2_le {a : ℕ} (hcard : Fintype.card F = 2 ^ a)
    (ha : 19 ≤ a) (hAS : ASVandermondeBoundMax2 F a) {h : F[X]} (hh : h ≠ 0)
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
    rw [hcard]; exact le_trans (by decide : 4 ≤ 2 ^ 19) (Nat.pow_le_pow_right (by decide) ha)
  have hqpos : (0 : ℝ) < q := by simp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  have hq1 : (1 : ℝ) ≤ q := by simp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  have hn_big : 1000000 ≤ n := le_trans (le_max_left _ _) hn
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
  have hab0 : (0 : ℝ) ≤ ab := div_nonneg (Nat.cast_nonneg _) hn_pos.le
  have habd : ab ≤ ad := div_le_div_of_nonneg_right (by exact_mod_cast hbd) hn_pos.le
  have had : ad ≤ 55 / 100 := (div_le_iff₀ hn_pos).mpr hdd
  have hsum_ab : ab + ad ≤ 969 / 1000 := by
    rw [show ab + ad = ((d_b : ℝ) + (d_d : ℝ)) / (n : ℝ) by ring, div_le_iff₀ hn_pos]; exact hsumR
  have hℓ_R : (3 / 1000 : ℝ) * (n : ℝ) ≤ (ℓ : ℝ) := by
    have h1 := Nat.le_ceil ((3 / 1000 : ℝ) * (n : ℝ))
    have h2 : (Nat.ceil ((3 / 1000 : ℝ) * (n : ℝ)) : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ_lo
    linarith
  have hx : 3 / 1000 ≤ x := (le_div_iff₀ hn_pos).mpr hℓ_R
  have hℓ_pos : 1 ≤ ℓ := by
    have h1 : (1 : ℝ) ≤ (ℓ : ℝ) := by linarith
    exact_mod_cast h1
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
      _ ≤ _ := mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (by positivity) (by positivity)
  have hdb_eq : (d_b : ℝ) = (n : ℝ) * ab := by simp only [ab]; field_simp [hn_pos.ne']
  have hdd_eq : (d_d : ℝ) = (n : ℝ) * ad := by simp only [ad]; field_simp [hn_pos.ne']
  have hℓ_eq : (ℓ : ℝ) = (n : ℝ) * x := by simp only [x]; field_simp [hn_pos.ne']
  rcases lemma1_five_bound_cases haBits hab0 habd had hsum_ab hx with
    ⟨_, hbI⟩ | ⟨_, _, hbII⟩ | ⟨_, hbIV⟩ | ⟨_, _, hbVI⟩ | ⟨hD_lo, had_sub_D, hbVII⟩
  · -- Branch 1: Bound I
    have h1 := (sumN_P2_small_pow_d_le_ne_zero' h n d_b d_d ℓ r_d_cut).trans
      ((sumN_P2_ne_zero_le_sumN_P2' h n d_b d_d ℓ).trans (boundI_count_le hsum))
    have hexp : ((n + ℓ - min (2 * ℓ) (m / 2) : ℕ) : ℝ) ≤ (1 - 1 / 1000 : ℝ) * (n : ℝ) := by
      have hle_sub : min (2 * ℓ) (m / 2) ≤ n + ℓ := le_trans (min_le_right _ _) (by omega)
      rw [Nat.cast_sub hle_sub, Nat.cast_add, Nat.cast_min, Nat.cast_mul, Nat.cast_ofNat]
      have hm_cast : (m : ℝ) = (n : ℝ) * (1 - ab - ad) := by
        rw [show (m : ℝ) = (n : ℝ) - (d_b : ℝ) - (d_d : ℝ) by rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)],
          hdb_eq, hdd_eq]; ring
      have hm2 : (n : ℝ) * (1 - ab - ad) / 2 - 1 / 2 ≤ ((m / 2 : ℕ) : ℝ) := by
        have hdivR : (m : ℝ) ≤ 2 * ((m / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (show m ≤ 2 * (m / 2) + 1 by omega)
        linarith
      unfold boundI at hbI
      have hb1 : -x ≤ -(3 / 1000 : ℝ) := (le_max_left _ _).trans hbI
      have hb2 : x - (1 - ab - ad) / 2 ≤ -(3 / 1000 : ℝ) := (le_max_right _ _).trans hbI
      rcases le_total (2 * (ℓ : ℝ)) ((m / 2 : ℕ) : ℝ) with hmin | hmin
      · rw [min_eq_left hmin]; nlinarith only [hb1, hℓ_eq, hnR]
      · rw [min_eq_right hmin]; nlinarith only [hb2, hm2, hℓ_eq, hnR]
    calc sumN_P2_small_pow_d F h n d_b d_d ℓ r_d_cut
        ≤ q ^ ((n + ℓ - min (2 * ℓ) (m / 2) : ℕ) : ℝ) := h1
      _ ≤ q ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ)) := Real.rpow_le_rpow_of_exponent_le hq1 hexp
      _ = 1 * q ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ)) := (one_mul _).symm
      _ ≤ PrefU * q ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hPrefU_ge1 (Real.rpow_nonneg hqpos.le _)
  · exact sum3_closeII_max2 hh hn_big hbd hsum hbII
  · -- Branch 3: Bound IV
    have h1 := (sumN_P2_small_pow_d_le_ne_zero' h n d_b d_d ℓ r_d_cut).trans
      (boundIV_count_le hq4 hh hbd hsum)
    unfold boundIV at hbIV
    have hexp : ((n + d_d - d_b : ℕ) : ℝ) - (ℓ : ℝ) ≤ (1 - 1 / 1000 : ℝ) * (n : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add]; nlinarith only [hbIV, hdb_eq, hdd_eq, hℓ_eq, hnR]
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
  · exact sum3_closeVI_max2 hcard ha hh hn_big hbd hsum hdd hℓ_pos hbVI
  · exact sum3_large_prime_branch5_max2_le hcard ha hAS hh hn hbd hdd hsumR hℓ_lo hD_lo had_sub_D hbVII

/-- **Uniform-Exponent Lemma 1 Master Corollary:**
with explicit uniform `δ_L1 = 1 / 1000000` (completely independent of `h` and `a`!) from
`ASVandermondeBoundMax2 F a`. -/
private lemma sum3_large_prime_exceptional_uniform {a : ℕ} (hcard : Fintype.card F = 2 ^ a)
    (ha : 19 ≤ a) (hAS : ASVandermondeBoundMax2 F a) {h : F[X]} (hh : h ≠ 0) :
    ∃ C_h : ℝ, 0 < C_h ∧
      ∀ (n d_b d_d : ℕ),
        d_b ≤ d_d →
        (d_d : ℝ) ≤ (55 / 100 : ℝ) * (n : ℝ) →
        (d_b : ℝ) + (d_d : ℝ) ≤ (969 / 1000 : ℝ) * (n : ℝ) →
        (Set.ncard {q ∈ sum3Quads F h n d_b d_d |
          (1 / 500 : ℝ) * (((n - d_b - d_d : ℕ) : ℝ) / 4) ≤
            ((powPart (wronskianSqrt q.2.2.2 q.1)).natDegree : ℝ)} : ℝ) ≤
          C_h * ((n : ℝ) + 1) ^ 5 * (Fintype.card F : ℝ) ^ ((1 - (1 / 1000000 : ℝ)) * (n : ℝ)) := by
  classical
  set q : ℝ := (Fintype.card F : ℝ)
  have hq4 : 4 ≤ Fintype.card F := by
    rw [hcard]; exact le_trans (by decide : 4 ≤ 2 ^ 19) (Nat.pow_le_pow_right (by decide) ha)
  have hqpos : (0 : ℝ) < q := by simp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  have hq1 : (1 : ℝ) ≤ q := by simp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  set N₀ : ℕ := max 1000000 (2000 * h.natDegree + 10000)
  set δ_L1 : ℝ := 1 / 1000000
  set C_h : ℝ := max (q ^ N₀) (24 * (2 : ℝ) ^ h.natDegree * q ^ (h.natDegree + 1))
  have hCh_pos : 0 < C_h := lt_of_lt_of_le (pow_pos hqpos N₀) (le_max_left _ _)
  refine ⟨C_h, hCh_pos, fun n d_b d_d hbd hdd hsumR ↦ ?_⟩
  have hsum : d_b + d_d ≤ n := by
    have : (1000 * (d_b + d_d) : ℝ) ≤ (969 * n : ℝ) := by linarith
    have hnat : 1000 * (d_b + d_d) ≤ 969 * n := by exact_mod_cast this
    omega
  set E := {q ∈ sum3Quads F h n d_b d_d |
    (1 / 500 : ℝ) * (((n - d_b - d_d : ℕ) : ℝ) / 4) ≤
      ((powPart (wronskianSqrt q.2.2.2 q.1)).natDegree : ℝ)}
  by_cases hn_lt : n < N₀
  · have hnat : Set.ncard E ≤ Fintype.card F ^ n :=
      (Set.ncard_le_ncard (fun _ hq ↦ hq.1) (sum3Quads_finite h n d_b d_d)).trans (ncard_sum3Quads_le hsum)
    have hreal : (Set.ncard E : ℝ) ≤ q ^ (n : ℝ) := by
      rw [Real.rpow_natCast]; simp only [q]; exact_mod_cast hnat
    have hpoly1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 5 := one_le_pow₀ (by linarith)
    have hqN : q ^ (δ_L1 * (n : ℝ)) ≤ C_h := by
      calc q ^ (δ_L1 * (n : ℝ))
          ≤ q ^ (N₀ : ℝ) := Real.rpow_le_rpow_of_exponent_le hq1 (by
              have : (n : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast le_of_lt hn_lt
              dsimp only [δ_L1]; linarith)
        _ = q ^ N₀ := Real.rpow_natCast q N₀
        _ ≤ C_h := le_max_left _ _
    calc (Set.ncard E : ℝ)
        ≤ q ^ (n : ℝ) := hreal
      _ = q ^ (δ_L1 * (n : ℝ)) * q ^ ((1 - δ_L1) * (n : ℝ)) := by rw [← Real.rpow_add hqpos]; congr 1; ring
      _ = q ^ (δ_L1 * (n : ℝ)) * 1 * q ^ ((1 - δ_L1) * (n : ℝ)) := by ring
      _ ≤ C_h * ((n : ℝ) + 1) ^ 5 * q ^ ((1 - δ_L1) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hqN hpoly1 (by norm_num) hCh_pos.le)
            (Real.rpow_nonneg hqpos.le _)
  · have hn : N₀ ≤ n := Nat.le_of_not_lt hn_lt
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
      have h2 : (2000 * h.natDegree + 10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_h
      have h1 : (h.natDegree : ℝ) < (L_cut : ℝ) := by linarith
      exact_mod_cast h1
    have hrd_le_2L : r_d_cut ≤ 2 * L_cut := by
      have h1R : 4 * (r_d_cut : ℝ) ≤ (T_pow : ℝ) := by exact_mod_cast Nat.mul_div_le T_pow 4
      have hm_le : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show m ≤ n by omega)
      have h2 : (r_d_cut : ℝ) ≤ 2 * (L_cut : ℝ) := by linarith
      exact_mod_cast h2
    have hTL : T_pow + 3 * L_cut ≤ m / 2 := by
      have hm2 : (m : ℝ) / 2 - 1 / 2 ≤ ((m / 2 : ℕ) : ℝ) := by
        have hdivR : (m : ℝ) ≤ 2 * ((m / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (show m ≤ 2 * (m / 2) + 1 by omega)
        linarith
      have hm_n : (31 / 1000 : ℝ) * (n : ℝ) ≤ (m : ℝ) := by
        have : (31 * n : ℝ) ≤ (1000 * m : ℝ) := by exact_mod_cast hm_nat
        linarith
      have hm_le : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show m ≤ n by omega)
      have hR : ((T_pow + 3 * L_cut : ℕ) : ℝ) ≤ ((m / 2 : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast hR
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
      have hT_le : T_pow ≤ (powPart (wronskianSqrt d' a')).natDegree := Nat.ceil_le.mpr hpowR
      by_cases hrd_ge : r_d_cut ≤ (powPart d').natDegree
      · exact Or.inl (Or.inl (Or.inl ⟨hq, hrd_ge⟩))
      · have hrd_lt : (powPart d').natDegree < r_d_cut := Nat.lt_of_not_ge hrd_ge
        by_cases hsmall : ∀ P ∈ primes F, P ^ 2 ∣ wronskianSqrt d' a' → P.natDegree ≤ L_cut
        · exact Or.inl (Or.inl (Or.inr ⟨hq, hrd_lt, hT_le, hsmall⟩))
        · push Not at hsmall
          obtain ⟨P, hPpr, hP2, hPdeg_gt⟩ := hsmall
          have hQne : wronskianSqrt d' a' ≠ 0 := by
            intro h0; rw [h0, powPart_zero, Polynomial.natDegree_one] at hT_le; omega
          have hPdeg_le_n : P.natDegree ≤ n := by
            have h1 := Polynomial.natDegree_le_of_dvd hP2 hQne
            rw [Polynomial.natDegree_pow] at h1
            have h2 := natDegree_wronskianSqrt_le_n' hsum hq
            dsimp only at h2
            omega
          have hP_cop_h : IsCoprime P h :=
            isCoprime_of_mem_primes_natDegree_gt hPpr hh (lt_trans hh_lt_L hPdeg_gt)
          have hP_mem : P ∈ primesOfDegCoprime F h P.natDegree :=
            mem_primesOfDegCoprime.mpr ⟨hPpr, rfl, hP_cop_h⟩
          have hℓ_mem : P.natDegree ∈ Finset.Icc (L_cut + 1) n := Finset.mem_Icc.mpr ⟨hPdeg_gt, hPdeg_le_n⟩
          have hP_cop_d : IsCoprime P d' := by
            rcases dvd_or_isCoprime_of_mem_primes hPpr d' with hPd | hcop
            · exfalso
              have hP_dvd_Q : P ∣ wronskianSqrt d' a' := (dvd_pow_self P (by decide : 2 ≠ 0)).trans hP2
              rcases dvd_h_or_sq_dvd_d_of_dvd_d_and_dvd_wronskianSqrt hq.2.2.2.2.1 hPpr hPd hP_dvd_Q with
                hPh | hP2d
              · exact hPpr.2.not_isUnit (hP_cop_h.isUnit_of_dvd' dvd_rfl hPh)
              · have hle := two_mul_natDegree_le_powPart_of_sq_dvd hPpr hq.2.2.2.1.1 hP2d
                dsimp only at hle
                omega
            · exact hcop
          rcases dvd_or_isCoprime_of_mem_primes hPpr b' with hPb | hP_cop_b
          · exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨P.natDegree, hℓ_mem,
              Set.mem_iUnion₂.mpr ⟨P, hP_mem, hq, hPb, hP_cop_d, hP2⟩⟩))
          · exact Or.inr (Set.mem_iUnion₂.mpr ⟨P.natDegree, hℓ_mem,
              Set.mem_iUnion₂.mpr ⟨P, hP_mem, hq, hrd_lt, hP_cop_b.mul_right hP_cop_d, hQne, hP2⟩⟩)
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
    have hsplitR : (Set.ncard E : ℝ) ≤
        (Set.ncard E₁ : ℝ) + (Set.ncard E₂ : ℝ) + (Set.ncard E₃ₐ : ℝ) + (Set.ncard E₃b : ℝ) := by
      have h1 := Set.ncard_le_ncard hcov (((hE₁_fin.union hE₂_fin).union hE₃ₐ_fin).union hE₃b_fin)
      have h2 := Set.ncard_union_le ((E₁ ∪ E₂) ∪ E₃ₐ) E₃b
      have h3 := Set.ncard_union_le (E₁ ∪ E₂) E₃ₐ
      have h4 := Set.ncard_union_le E₁ E₂
      exact_mod_cast (show Set.ncard E ≤ Set.ncard E₁ + Set.ncard E₂ + Set.ncard E₃ₐ + Set.ncard E₃b by omega)
    have hB₁ : (Set.ncard E₁ : ℝ) ≤ 4 * q ^ ((1 - δ_L1) * (n : ℝ)) := by
      have h1 := ncard_sum3_powPart_d_ge_le hq4 hsum r_d_cut (h := h)
      have hexp : (n : ℝ) - (r_d_cut : ℝ) / 2 ≤ (1 - δ_L1) * (n : ℝ) := by
        have h4rR : (T_pow : ℝ) < 4 * (r_d_cut : ℝ) + 4 := by exact_mod_cast (show T_pow < 4 * r_d_cut + 4 by omega)
        have hm_n : (31 / 1000 : ℝ) * (n : ℝ) ≤ (m : ℝ) := by
          have : (31 * n : ℝ) ≤ (1000 * m : ℝ) := by exact_mod_cast hm_nat
          linarith
        dsimp only [δ_L1]; linarith
      exact h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 hexp) (by norm_num))
    have hB₂ : (Set.ncard E₂ : ℝ) ≤ 4 * q ^ h.natDegree * q ^ ((1 - δ_L1) * (n : ℝ)) := by
      have h1 := ncard_sum3_small_primes_powPart_ge_le hq4 hh hsum (r_d_cut := r_d_cut)
        (T_pow := T_pow) (L_cut := L_cut) (by omega) hTL
      have hexp : (r_d_cut : ℝ) + ((n : ℝ) - (T_pow : ℝ) / 2) ≤ (1 - δ_L1) * (n : ℝ) := by
        have h4rR : 4 * (r_d_cut : ℝ) ≤ (T_pow : ℝ) := by exact_mod_cast Nat.mul_div_le T_pow 4
        have hm_n : (31 / 1000 : ℝ) * (n : ℝ) ≤ (m : ℝ) := by
          have : (31 * n : ℝ) ≤ (1000 * m : ℝ) := by exact_mod_cast hm_nat
          linarith
        dsimp only [δ_L1]; linarith
      calc (Set.ncard E₂ : ℝ)
          ≤ 4 * q ^ ((h.natDegree + r_d_cut : ℕ) : ℝ) * q ^ ((n : ℝ) - (T_pow : ℝ) / 2) := h1
        _ = 4 * q ^ h.natDegree * (q ^ (r_d_cut : ℝ) * q ^ ((n : ℝ) - (T_pow : ℝ) / 2)) := by
            rw [Nat.cast_add, Real.rpow_add hqpos, Real.rpow_natCast]; ring
        _ = 4 * q ^ h.natDegree * q ^ ((r_d_cut : ℝ) + ((n : ℝ) - (T_pow : ℝ) / 2)) := by
            rw [← Real.rpow_add hqpos]
        _ ≤ 4 * q ^ h.natDegree * q ^ ((1 - δ_L1) * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 hexp) (by positivity)
    have hB₃ₐ : (Set.ncard E₃ₐ : ℝ) ≤ ((n : ℝ) + 1) * q ^ ((1 - δ_L1) * (n : ℝ)) := by
      have hnat : Set.ncard E₃ₐ ≤ ∑ ℓ ∈ Finset.Icc (L_cut + 1) n, Fintype.card F ^ (n - min (2 * ℓ) (m / 2)) := by
        calc Set.ncard E₃ₐ
            ≤ ∑ ℓ ∈ Finset.Icc (L_cut + 1) n, Set.ncard _ := ncard_biUnion_finset_le' _ _ fun ℓ _ ↦
                (primesOfDegCoprime F h ℓ).finite_toSet.biUnion fun _ _ ↦
                  (sum3Quads_finite h n d_b d_d).subset fun _ hx ↦ hx.1
          _ ≤ ∑ ℓ ∈ Finset.Icc (L_cut + 1) n, ∑ P ∈ primesOfDegCoprime F h ℓ, Set.ncard _ :=
              Finset.sum_le_sum fun ℓ _ ↦ ncard_biUnion_finset_le' _ _ fun _ _ ↦
                (sum3Quads_finite h n d_b d_d).subset fun _ hx ↦ hx.1
          _ ≤ _ := Finset.sum_le_sum fun ℓ _ ↦ ncard_sum3_P_dvd_b_le hsum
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
          have hdivR : (m : ℝ) ≤ 2 * ((m / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (show m ≤ 2 * (m / 2) + 1 by omega)
          have hm_n : (31 / 1000 : ℝ) * (n : ℝ) ≤ (m : ℝ) := by
            have : (31 * n : ℝ) ≤ (1000 * m : ℝ) := by exact_mod_cast hm_nat
            linarith
          linarith
        have hmin_ge := le_min h2ℓ hm2
        dsimp only [δ_L1]; linarith
      have hcard_Icc : ((Finset.Icc (L_cut + 1) n).card : ℝ) ≤ (n : ℝ) + 1 := by
        exact_mod_cast (show (Finset.Icc (L_cut + 1) n).card ≤ n + 1 by rw [Nat.card_Icc]; omega)
      calc (Set.ncard E₃ₐ : ℝ)
          ≤ ∑ ℓ ∈ Finset.Icc (L_cut + 1) n, q ^ ((n - min (2 * ℓ) (m / 2) : ℕ) : ℝ) := hreal
        _ ≤ ∑ _ℓ ∈ Finset.Icc (L_cut + 1) n, q ^ ((1 - δ_L1) * (n : ℝ)) := Finset.sum_le_sum hterm
        _ = ((Finset.Icc (L_cut + 1) n).card : ℝ) * q ^ ((1 - δ_L1) * (n : ℝ)) := by simp
        _ ≤ ((n : ℝ) + 1) * q ^ ((1 - δ_L1) * (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard_Icc (Real.rpow_nonneg hqpos.le _)
    have hB₃b : (Set.ncard E₃b : ℝ) ≤
        12 * (2 : ℝ) ^ h.natDegree * q ^ (h.natDegree + 1) * ((n : ℝ) + 1) ^ 5 *
          q ^ ((1 - δ_L1) * (n : ℝ)) := by
      have hnat : Set.ncard E₃b ≤ ∑ ℓ ∈ Finset.Icc (L_cut + 1) n, ∑ P ∈ primesOfDegCoprime F h ℓ,
          Set.ncard {q ∈ sum3Quads F h n d_b d_d |
            (powPart q.2.2.2).natDegree < r_d_cut ∧ IsCoprime P (q.2.1 * q.2.2.2) ∧
            wronskianSqrt q.2.2.2 q.1 ≠ 0 ∧ P ^ 2 ∣ wronskianSqrt q.2.2.2 q.1} := by
        calc Set.ncard E₃b
            ≤ ∑ ℓ ∈ Finset.Icc (L_cut + 1) n, Set.ncard _ := ncard_biUnion_finset_le' _ _ fun ℓ _ ↦
                (primesOfDegCoprime F h ℓ).finite_toSet.biUnion fun _ _ ↦
                  (sum3Quads_finite h n d_b d_d).subset fun _ hx ↦ hx.1
          _ ≤ _ := Finset.sum_le_sum fun ℓ _ ↦ ncard_biUnion_finset_le' _ _ fun _ _ ↦
              (sum3Quads_finite h n d_b d_d).subset fun _ hx ↦ hx.1
      have hreal : (Set.ncard E₃b : ℝ) ≤
          ∑ ℓ ∈ Finset.Icc (L_cut + 1) n, sumN_P2_small_pow_d F h n d_b d_d ℓ r_d_cut := by
        unfold sumN_P2_small_pow_d; exact_mod_cast hnat
      have hcard_Icc : ((Finset.Icc (L_cut + 1) n).card : ℝ) ≤ (n : ℝ) + 1 := by
        exact_mod_cast (show (Finset.Icc (L_cut + 1) n).card ≤ n + 1 by rw [Nat.card_Icc]; omega)
      have hqexp_le : q ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ)) ≤ q ^ ((1 - δ_L1) * (n : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hq1 (by dsimp only [δ_L1]; linarith)
      calc (Set.ncard E₃b : ℝ)
          ≤ ∑ ℓ ∈ Finset.Icc (L_cut + 1) n, sumN_P2_small_pow_d F h n d_b d_d ℓ r_d_cut := hreal
        _ ≤ ∑ _ℓ ∈ Finset.Icc (L_cut + 1) n,
              12 * (2 : ℝ) ^ h.natDegree * q ^ (h.natDegree + 1) * ((n : ℝ) + 1) ^ 4 *
                q ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ)) :=
            Finset.sum_le_sum fun ℓ hℓ ↦
              sum3_large_prime_per_ell_max2_le hcard ha hAS hh hn hbd hdd hsumR (Finset.mem_Icc.mp hℓ).1
        _ = ((Finset.Icc (L_cut + 1) n).card : ℝ) *
              (12 * (2 : ℝ) ^ h.natDegree * q ^ (h.natDegree + 1) * ((n : ℝ) + 1) ^ 4 *
                q ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ))) := by simp
        _ ≤ ((n : ℝ) + 1) * (12 * (2 : ℝ) ^ h.natDegree * q ^ (h.natDegree + 1) * ((n : ℝ) + 1) ^ 4 *
              q ^ ((1 - δ_L1) * (n : ℝ))) :=
            mul_le_mul hcard_Icc (mul_le_mul_of_nonneg_left hqexp_le (by positivity))
              (by positivity) (by positivity)
        _ = 12 * (2 : ℝ) ^ h.natDegree * q ^ (h.natDegree + 1) * ((n : ℝ) + 1) ^ 5 *
              q ^ ((1 - δ_L1) * (n : ℝ)) := by ring
    have hcoeff_sum : (4 : ℝ) + 4 * q ^ h.natDegree + ((n : ℝ) + 1) +
        12 * (2 : ℝ) ^ h.natDegree * q ^ (h.natDegree + 1) * ((n : ℝ) + 1) ^ 5 ≤
        C_h * ((n : ℝ) + 1) ^ 5 := by
      have hbase_le : (1 : ℝ) ≤ (2 : ℝ) ^ h.natDegree * q ^ (h.natDegree + 1) :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hq1)
      have hqh_le : q ^ h.natDegree ≤ (2 : ℝ) ^ h.natDegree * q ^ (h.natDegree + 1) := by
        calc q ^ h.natDegree = 1 * q ^ h.natDegree := (one_mul _).symm
          _ ≤ (2 : ℝ) ^ h.natDegree * q ^ (h.natDegree + 1) :=
              mul_le_mul (one_le_pow₀ (by norm_num)) (pow_le_pow_right₀ hq1 (Nat.le_succ _))
                (by positivity) (by positivity)
      have hpoly1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 5 := one_le_pow₀ (by linarith)
      have hpolyn : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 5 := by
        simpa [pow_one] using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1) (by decide : 1 ≤ 5)
      have hC_ge : 24 * (2 : ℝ) ^ h.natDegree * q ^ (h.natDegree + 1) ≤ C_h := le_max_right _ _
      have hterm_n : (n : ℝ) + 1 ≤ (2 : ℝ) ^ h.natDegree * q ^ (h.natDegree + 1) * ((n : ℝ) + 1) ^ 5 := by
        calc (n : ℝ) + 1 = 1 * ((n : ℝ) + 1) := (one_mul _).symm
          _ ≤ _ := mul_le_mul hbase_le hpolyn (by positivity) (by positivity)
      have hterm_q : q ^ h.natDegree ≤ (2 : ℝ) ^ h.natDegree * q ^ (h.natDegree + 1) * ((n : ℝ) + 1) ^ 5 := by
        calc q ^ h.natDegree = q ^ h.natDegree * 1 := (mul_one _).symm
          _ ≤ _ := mul_le_mul hqh_le hpoly1 (by positivity) (by positivity)
      have hterm_1 : (1 : ℝ) ≤ (2 : ℝ) ^ h.natDegree * q ^ (h.natDegree + 1) * ((n : ℝ) + 1) ^ 5 := by
        calc (1 : ℝ) = 1 * 1 := (mul_one _).symm
          _ ≤ _ := mul_le_mul hbase_le hpoly1 (by positivity) (by positivity)
      have h24 : 24 * (2 : ℝ) ^ h.natDegree * q ^ (h.natDegree + 1) * ((n : ℝ) + 1) ^ 5 ≤
          C_h * ((n : ℝ) + 1) ^ 5 := mul_le_mul_of_nonneg_right hC_ge (by positivity)
      linarith
    calc (Set.ncard E : ℝ)
        ≤ (Set.ncard E₁ : ℝ) + (Set.ncard E₂ : ℝ) + (Set.ncard E₃ₐ : ℝ) + (Set.ncard E₃b : ℝ) := hsplitR
      _ ≤ _ := add_le_add (add_le_add (add_le_add hB₁ hB₂) hB₃ₐ) hB₃b
      _ = (4 + 4 * q ^ h.natDegree + ((n : ℝ) + 1) +
            12 * (2 : ℝ) ^ h.natDegree * q ^ (h.natDegree + 1) * ((n : ℝ) + 1) ^ 5) *
            q ^ ((1 - δ_L1) * (n : ℝ)) := by ring
      _ ≤ C_h * ((n : ℝ) + 1) ^ 5 * q ^ ((1 - δ_L1) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hcoeff_sum (Real.rpow_nonneg hqpos.le _)

end BoundVIIMax2

end VandermondeBridgeAndLemma1

/-! ## §2. Four-Power Fibres, Coset Partitions, and Equivariant Untwisted & `M`-Twisted Freezing -/

section FourPowerAndCosets

variable {F : Type*} [Field F]

private lemma coeff_comp_X_pow_four' (p : F[X]) (k : ℕ) :
    (p.comp (Polynomial.X ^ 4)).coeff k = if 4 ∣ k then p.coeff (k / 4) else 0 := by
  have hcomp : p.comp (Polynomial.X ^ 4) = (p.comp (Polynomial.X ^ 2)).comp (Polynomial.X ^ 2) := by
    rw [Polynomial.comp_assoc]; congr 1; rw [Polynomial.pow_comp, Polynomial.X_comp]; ring
  rw [hcomp, coeff_comp_X_sq]
  by_cases h4 : 4 ∣ k
  · rcases h4 with ⟨j, rfl⟩
    have he1 : Even (4 * j) := ⟨2 * j, by omega⟩
    have he2 : Even (4 * j / 2) := ⟨j, by omega⟩
    have hdiv1 : 4 * j / 2 / 2 = j := by omega
    have hdiv4 : 4 * j / 4 = j := by omega
    have hdvd : 4 ∣ 4 * j := ⟨j, rfl⟩
    simp [he1, he2, coeff_comp_X_sq, hdiv1, hdiv4, hdvd]
  · simp only [h4, ↓reduceIte]
    split_ifs with he
    · rw [coeff_comp_X_sq]
      have hne2 : ¬ Even (k / 2) := by
        rintro ⟨m, hm⟩; rcases he with ⟨j, rfl⟩; exact h4 ⟨m, by omega⟩
      simp [hne2]
    · rfl

private lemma coeff_X_sq_mul_comp_X_pow_four' (p : F[X]) (k : ℕ) :
    (Polynomial.X ^ 2 * p.comp (Polynomial.X ^ 4)).coeff k =
      if 2 ≤ k ∧ 4 ∣ (k - 2) then p.coeff ((k - 2) / 4) else 0 := by
  rw [Polynomial.coeff_X_pow_mul']
  by_cases h2 : 2 ≤ k
  · simp only [h2, ↓reduceIte, true_and, coeff_comp_X_pow_four']
  · simp only [h2, ↓reduceIte, false_and]

private lemma coeff_X_mul_comp_X_sq' (B : F[X]) (k : ℕ) :
    (Polynomial.X * B.comp (Polynomial.X ^ 2)).coeff k =
      if Odd k then B.coeff ((k - 1) / 2) else 0 := by
  rcases k with _ | k
  · simp
  · rw [Polynomial.coeff_X_mul, coeff_comp_X_sq]
    have hodd : Odd (k + 1) ↔ Even k := ⟨fun ⟨m, hm⟩ ↦ ⟨m, by omega⟩, fun ⟨m, hm⟩ ↦ ⟨m, by omega⟩⟩
    simp only [hodd, Nat.add_sub_cancel]

private lemma hasseDeriv_two_X_sq_mul_comp_X_pow_four' [CharP F 2] (a₁ : F[X]) :
    Polynomial.hasseDeriv 2 (Polynomial.X ^ 2 * a₁.comp (Polynomial.X ^ 4)) =
      a₁.comp (Polynomial.X ^ 4) := by
  rw [hasseDeriv_mul_two]
  have h1 : Polynomial.hasseDeriv 1 (Polynomial.X ^ 2 : F[X]) = 0 := by
    rw [Polynomial.hasseDeriv_one, Polynomial.derivative_X_pow]; simp [CharTwo.two_eq_zero]
  have h2 : Polynomial.hasseDeriv 2 (Polynomial.X ^ 2 : F[X]) = 1 := by
    ext m; rw [Polynomial.hasseDeriv_coeff, Polynomial.coeff_X_pow, Polynomial.coeff_one]
    rcases m with _ | m <;> simp
  have hp2 : Polynomial.hasseDeriv 2 (a₁.comp (Polynomial.X ^ 4)) = 0 := by
    apply hasseDeriv_eq_zero_of_four_dvd_support _ (Or.inr (Or.inl rfl))
    intro m hm; rw [coeff_comp_X_pow_four']; simp [hm]
  rw [h1, h2, hp2]; simp

/-- Canonical representative of a four-power fibre in `monicOfDegree F n`. -/
private noncomputable def fibreRep' (n : ℕ) (B a₁ : F[X]) : F[X] :=
  (if Even n then Polynomial.X ^ n else 0) + Polynomial.X ^ 2 * a₁.comp (Polynomial.X ^ 4) +
    Polynomial.X * B.comp (Polynomial.X ^ 2)

/-- Domain of `B = oddPart f` for `f ∈ monicOfDegree F n`. -/
private def Bset' (F : Type*) [Field F] (n : ℕ) : Set F[X] :=
  if Even n then {B : F[X] | B.degree < ((n / 2 : ℕ) : WithBot ℕ)}
  else monicOfDegree F ((n - 1) / 2)

/-- Domain of `a₁` for `f ∈ monicOfDegree F n`. -/
private def A1set' (F : Type*) [Field F] (n : ℕ) : Set F[X] :=
  {a₁ : F[X] | a₁.degree < (((n + 1) / 4 : ℕ) : WithBot ℕ)}

/-- Domain of `w` for `f ∈ monicOfDegree F n`. -/
private def Wset' (F : Type*) [Field F] (n : ℕ) : Set F[X] :=
  {w : F[X] | w.degree < (((n + 3) / 4 : ℕ) : WithBot ℕ)}

private lemma Bset'_finite [Finite F] (n : ℕ) : (Bset' F n).Finite := by
  unfold Bset'; split_ifs
  · exact finite_degree_lt (n / 2)
  · exact monicOfDegree_finite ((n - 1) / 2)

private lemma A1set'_finite [Finite F] (n : ℕ) : (A1set' F n).Finite :=
  finite_degree_lt ((n + 1) / 4)

private lemma Wset'_finite [Finite F] (n : ℕ) : (Wset' F n).Finite :=
  finite_degree_lt ((n + 3) / 4)

private lemma ncard_Bset' (n : ℕ) :
    Set.ncard (Bset' F n) = Nat.card F ^ (if Even n then n / 2 else (n - 1) / 2) := by
  unfold Bset'; split_ifs
  · exact ncard_degree_lt (n / 2)
  · exact ncard_monicOfDegree ((n - 1) / 2)

private lemma ncard_A1set' (n : ℕ) : Set.ncard (A1set' F n) = Nat.card F ^ ((n + 1) / 4) :=
  ncard_degree_lt ((n + 1) / 4)

private lemma ncard_Wset' (n : ℕ) : Set.ncard (Wset' F n) = Nat.card F ^ ((n + 3) / 4) :=
  ncard_degree_lt ((n + 3) / 4)

private lemma ncard_Bset'_mul_A1set'_mul_Wset' {n : ℕ} (hn : 1 ≤ n) :
    Set.ncard (Bset' F n) * Set.ncard (A1set' F n) * Set.ncard (Wset' F n) = Nat.card F ^ n := by
  rw [ncard_Bset', ncard_A1set', ncard_Wset', ← pow_add, ← pow_add]; congr 1
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have he : Even (2 * m) := ⟨m, by omega⟩; simp only [he, ↓reduceIte]; omega
  · have ho : ¬ Even (2 * m + 1) := by rintro ⟨k, hk⟩; omega
    simp only [ho, ↓reduceIte]; omega

private lemma oddPart_fibreRep' (n : ℕ) (B a₁ : F[X]) : oddPart (fibreRep' n B a₁) = B := by
  ext j
  rw [coeff_oddPart, fibreRep', Polynomial.coeff_add, Polynomial.coeff_add,
    coeff_X_sq_mul_comp_X_pow_four', coeff_X_mul_comp_X_sq']
  have hodd : Odd (2 * j + 1) := ⟨j, rfl⟩
  have hnot4 : ¬ (2 ≤ 2 * j + 1 ∧ 4 ∣ (2 * j + 1 - 2)) := by rintro ⟨_, ⟨m, hm⟩⟩; omega
  have hXn : (if Even n then (Polynomial.X ^ n : F[X]) else 0).coeff (2 * j + 1) = 0 := by
    split_ifs with he
    · rw [Polynomial.coeff_X_pow]; rcases he with ⟨m, hm⟩; simp [show 2 * j + 1 ≠ n by omega]
    · simp
  have hdiv : (2 * j + 1 - 1) / 2 = j := by omega
  rw [hXn, ite_eq_right hnot4, ite_eq_left hodd, hdiv, zero_add, zero_add]

private lemma fibreRep'_eq_zero_add (n : ℕ) (B a₁ : F[X]) :
    fibreRep' n B a₁ = fibreRep' n B 0 + Polynomial.X ^ 2 * a₁.comp (Polynomial.X ^ 4) := by
  simp only [fibreRep', Polynomial.zero_comp, mul_zero, add_zero]; ring

private lemma hasseDeriv_two_fibreRep' [CharP F 2] (n : ℕ) (B a₁ : F[X]) :
    Polynomial.hasseDeriv 2 (fibreRep' n B a₁) =
      Polynomial.hasseDeriv 2 (fibreRep' n B 0) + a₁.comp (Polynomial.X ^ 4) := by
  rw [fibreRep'_eq_zero_add, map_add, hasseDeriv_two_X_sq_mul_comp_X_pow_four']

private lemma hasseDeriv_three_fibreRep' [CharP F 2] (n : ℕ) (B a₁ : F[X]) :
    Polynomial.hasseDeriv 3 (fibreRep' n B a₁) = (Polynomial.derivative B).comp (Polynomial.X ^ 2) := by
  rw [hasseDeriv_three_eq_derivative_oddPart_comp_sq, oddPart_fibreRep']

private lemma fibreRep'_add_fourPowComp_mem_monicOfDegree [CharP F 2] {n : ℕ} (hn : 1 ≤ n)
    {B a₁ w : F[X]} (hB : B ∈ Bset' F n) (ha₁ : a₁ ∈ A1set' F n) (hw : w ∈ Wset' F n) :
    fibreRep' n B a₁ + fourPowComp w ∈ monicOfDegree F n := by
  have ha₁_zero : ∀ j, (n + 1) / 4 ≤ j → a₁.coeff j = 0 := fun j hj ↦
    Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le ha₁ (Nat.cast_le.mpr hj))
  have hw_zero : ∀ j, (n + 3) / 4 ≤ j → w.coeff j = 0 := fun j hj ↦
    Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hw (Nat.cast_le.mpr hj))
  set f : F[X] := fibreRep' n B a₁ + fourPowComp w
  have hf_coeff : ∀ k, f.coeff k =
      (if Even n then (Polynomial.X ^ n : F[X]) else 0).coeff k +
        (if 2 ≤ k ∧ 4 ∣ (k - 2) then a₁.coeff ((k - 2) / 4) else 0) +
        (if Odd k then B.coeff ((k - 1) / 2) else 0) +
        (if 4 ∣ k then (w.coeff (k / 4)) ^ 2 else 0) := fun k ↦ by
    simp only [f, fibreRep', Polynomial.coeff_add, coeff_X_sq_mul_comp_X_pow_four',
      coeff_X_mul_comp_X_sq', coeff_fourPowComp]
  have hf_n : f.coeff n = 1 := by
    rw [hf_coeff n]
    by_cases he : Even n
    · have hnotOdd : ¬ Odd n := Nat.not_odd_iff_even.mpr he
      have h1 : (if Even n then (Polynomial.X ^ n : F[X]) else 0).coeff n = 1 := by simp [he]
      have h2 : (if 2 ≤ n ∧ 4 ∣ (n - 2) then a₁.coeff ((n - 2) / 4) else 0) = 0 := by
        split_ifs with h
        · exact ha₁_zero _ (by omega)
        · rfl
      have h4 : (if 4 ∣ n then (w.coeff (n / 4)) ^ 2 else 0) = 0 := by
        split_ifs with h
        · rw [hw_zero _ (by omega)]; simp
        · rfl
      simp [h1, h2, hnotOdd, h4]
    · have ho : Odd n := Nat.not_even_iff_odd.mp he
      have hB_mon : B ∈ monicOfDegree F ((n - 1) / 2) := by simpa [Bset', he] using hB
      have h1 : (if Even n then (Polynomial.X ^ n : F[X]) else 0).coeff n = 0 := by simp [he]
      have h2 : ¬ (2 ≤ n ∧ 4 ∣ (n - 2)) := by rintro ⟨_, ⟨m, hm⟩⟩; rcases ho with ⟨r, hr⟩; omega
      have h4 : ¬ 4 ∣ n := by rintro ⟨m, hm⟩; rcases ho with ⟨r, hr⟩; omega
      have h3 : B.coeff ((n - 1) / 2) = 1 := by rw [← hB_mon.2]; exact hB_mon.1.leadingCoeff
      simp [h1, h2, ho, h3, h4]
  have hf_gt : ∀ k, n < k → f.coeff k = 0 := fun k hk ↦ by
    rw [hf_coeff k]
    have h1 : (if Even n then (Polynomial.X ^ n : F[X]) else 0).coeff k = 0 := by
      split_ifs with he
      · rw [Polynomial.coeff_X_pow]; simp [show k ≠ n by omega]
      · simp
    have h2 : (if 2 ≤ k ∧ 4 ∣ (k - 2) then a₁.coeff ((k - 2) / 4) else 0) = 0 := by
      split_ifs with h
      · exact ha₁_zero _ (by omega)
      · rfl
    have h3 : (if Odd k then B.coeff ((k - 1) / 2) else 0) = 0 := by
      split_ifs with ho
      · by_cases he : Even n
        · have hBdeg : B.degree < ((n / 2 : ℕ) : WithBot ℕ) := by simpa [Bset', he] using hB
          exact Polynomial.coeff_eq_zero_of_degree_lt
            (lt_of_lt_of_le hBdeg (Nat.cast_le.mpr (by rcases he with ⟨m, hm⟩; rcases ho with ⟨r, hr⟩; omega)))
        · have hBmon : B ∈ monicOfDegree F ((n - 1) / 2) := by simpa [Bset', he] using hB
          exact Polynomial.coeff_eq_zero_of_natDegree_lt
            (by rw [hBmon.2]; rcases Nat.not_even_iff_odd.mp he with ⟨m, hm⟩; rcases ho with ⟨r, hr⟩; omega)
      · rfl
    have h4 : (if 4 ∣ k then (w.coeff (k / 4)) ^ 2 else 0) = 0 := by
      split_ifs with h
      · rw [hw_zero _ (by omega)]; simp
      · rfl
    simp [h1, h2, h3, h4]
  have hle : f.natDegree ≤ n := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hf_gt
  have hge : n ≤ f.natDegree := Polynomial.le_natDegree_of_ne_zero (by rw [hf_n]; exact one_ne_zero)
  have hdeg : f.natDegree = n := le_antisymm hle hge
  exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hf_n], hdeg⟩

private lemma fibreRep'_mem_monicOfDegree [CharP F 2] {n : ℕ} (hn : 1 ≤ n)
    {B a₁ : F[X]} (hB : B ∈ Bset' F n) (ha₁ : a₁ ∈ A1set' F n) :
    fibreRep' n B a₁ ∈ monicOfDegree F n := by
  have h0 : (0 : F[X]) ∈ Wset' F n := by
    change (0 : F[X]).degree < (((n + 3) / 4 : ℕ) : WithBot ℕ)
    rw [Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
  simpa using fibreRep'_add_fourPowComp_mem_monicOfDegree hn hB ha₁ h0

private lemma fibreRep'_add_fourPowComp_injective [CharP F 2] (n : ℕ) :
    Function.Injective (fun p : F[X] × F[X] × F[X] ↦ fibreRep' n p.1 p.2.1 + fourPowComp p.2.2) := by
  rintro ⟨B₁, a₁, w₁⟩ ⟨B₂, a₂, w₂⟩ heq
  dsimp only at heq
  have hB : B₁ = B₂ := by
    have hodd := congrArg oddPart heq
    simpa only [oddPart_add_fourPowComp, oddPart_fibreRep'] using hodd
  subst hB
  have hcancel : Polynomial.X ^ 2 * a₁.comp (Polynomial.X ^ 4) + fourPowComp w₁ =
      Polynomial.X ^ 2 * a₂.comp (Polynomial.X ^ 4) + fourPowComp w₂ := by
    simp only [fibreRep'] at heq; linear_combination heq
  have ha : a₁ = a₂ := by
    ext j
    have hc := congrArg (fun p : F[X] ↦ p.coeff (4 * j + 2)) hcancel
    simp only [Polynomial.coeff_add, coeff_X_sq_mul_comp_X_pow_four', coeff_fourPowComp] at hc
    have h2 : 2 ≤ 4 * j + 2 ∧ 4 ∣ (4 * j + 2 - 2) := ⟨by omega, ⟨j, by omega⟩⟩
    have hn4 : ¬ 4 ∣ (4 * j + 2) := by rintro ⟨m, hm⟩; omega
    have hdiv : (4 * j + 2 - 2) / 4 = j := by omega
    simpa [h2, hn4, hdiv] using hc
  subst ha
  have hw : w₁ = w₂ := by
    ext j
    have hc := congrArg (fun p : F[X] ↦ p.coeff (4 * j)) hcancel
    simp only [Polynomial.coeff_add, coeff_X_sq_mul_comp_X_pow_four',
      coeff_fourPowComp_four_mul] at hc
    exact sq_injective_char2 (add_left_cancel hc)
  subst hw; rfl

/-- Exact triple-sum decomposition of `monicOfDegree F n` into `(B, a₁, w)`. -/
private lemma sum_monicOfDegree_eq_triple_sum' [Finite F] [CharP F 2] {n : ℕ} (hn : 1 ≤ n)
    {M : Type*} [AddCommMonoid M] (g : F[X] → M) :
    ∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset, g f =
      ∑ B ∈ (Bset'_finite (F := F) n).toFinset,
        ∑ a₁ ∈ (A1set'_finite (F := F) n).toFinset,
          ∑ w ∈ (Wset'_finite (F := F) n).toFinset,
            g (fibreRep' n B a₁ + fourPowComp w) := by
  set Bfin := (Bset'_finite (F := F) n).toFinset
  set Afin := (A1set'_finite (F := F) n).toFinset
  set Wfin := (Wset'_finite (F := F) n).toFinset
  set Mfin := (monicOfDegree_finite (F := F) n).toFinset
  let Φ : F[X] × F[X] × F[X] → F[X] := fun p ↦ fibreRep' n p.1 p.2.1 + fourPowComp p.2.2
  have himg_eq : (Bfin ×ˢ (Afin ×ˢ Wfin)).image Φ = Mfin := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro f hf
      obtain ⟨⟨B, a₁, w⟩, hp, rfl⟩ := Finset.mem_image.mp hf
      simp only [Finset.mem_product, Bfin, Afin, Wfin, Set.Finite.mem_toFinset] at hp
      exact (Set.Finite.mem_toFinset _).mpr
        (fibreRep'_add_fourPowComp_mem_monicOfDegree hn hp.1 hp.2.1 hp.2.2)
    · rw [Finset.card_image_of_injective _ (fibreRep'_add_fourPowComp_injective n),
        Finset.card_product, Finset.card_product]
      have hcardM : Mfin.card = Nat.card F ^ n := by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_monicOfDegree]
      have hcardB : Bfin.card = Set.ncard (Bset' F n) := by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
      have hcardA : Afin.card = Set.ncard (A1set' F n) := by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
      have hcardW : Wfin.card = Set.ncard (Wset' F n) := by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
      rw [hcardM, hcardB, hcardA, hcardW, ← mul_assoc, ncard_Bset'_mul_A1set'_mul_Wset' hn]
  rw [← himg_eq, Finset.sum_image (fun p₁ _ p₂ _ h ↦ fibreRep'_add_fourPowComp_injective n h),
    Finset.sum_product]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  rw [Finset.sum_product]

/-- Base representative `w0 = w_rem + Q_fr * (X ^ D' * q_top)` of a `Q_fr`-coset. -/
private noncomputable def cosetBase' (Q_fr : F[X]) (D' : ℕ) (p : F[X] × F[X]) : F[X] :=
  p.1 + Q_fr * (Polynomial.X ^ D' * p.2)

private lemma degree_cosetBase'_lt {Q_fr : F[X]} (hQ : Q_fr.Monic)
    {e_inf_max D' D : ℕ} (hsum : Q_fr.natDegree + e_inf_max + D' = D)
    {p : F[X] × F[X]} (hp1 : p.1.degree < (Q_fr.natDegree : ℕ))
    (hp2 : p.2.degree < (e_inf_max : ℕ)) :
    (cosetBase' Q_fr D' p).degree < (D : ℕ) := by
  unfold cosetBase'
  have h1 : p.1.degree < ((D : ℕ) : WithBot ℕ) := lt_of_lt_of_le hp1 (Nat.cast_le.mpr (by omega))
  have h2 : (Q_fr * (Polynomial.X ^ D' * p.2)).degree < ((D : ℕ) : WithBot ℕ) := by
    by_cases hp20 : p.2 = 0
    · simp only [hp20, mul_zero, Polynomial.degree_zero]; exact WithBot.bot_lt_coe D
    · have hne : Q_fr * (Polynomial.X ^ D' * p.2) ≠ 0 :=
        mul_ne_zero hQ.ne_zero (mul_ne_zero (pow_ne_zero D' Polynomial.X_ne_zero) hp20)
      rw [Polynomial.degree_eq_natDegree hne]
      rw [Polynomial.degree_eq_natDegree hp20] at hp2
      have hp2_nat : p.2.natDegree < e_inf_max := WithBot.coe_lt_coe.mp hp2
      have hdeg : (Q_fr * (Polynomial.X ^ D' * p.2)).natDegree = Q_fr.natDegree + D' + p.2.natDegree := by
        rw [Polynomial.natDegree_mul hQ.ne_zero (mul_ne_zero (pow_ne_zero D' Polynomial.X_ne_zero) hp20),
          Polynomial.natDegree_mul (pow_ne_zero D' Polynomial.X_ne_zero) hp20, Polynomial.natDegree_X_pow]
        omega
      rw [hdeg]; exact_mod_cast (show Q_fr.natDegree + D' + p.2.natDegree < D by omega)
  exact (Polynomial.degree_add_le _ _).trans_lt (max_lt h1 h2)

private lemma degree_mul_lt_of_monic' {Q_fr v : F[X]} (hQ : Q_fr.Monic) {D' : ℕ}
    (hv : v.degree < (D' : ℕ)) :
    (Q_fr * v).degree < ((Q_fr.natDegree + D' : ℕ) : WithBot ℕ) := by
  by_cases hv0 : v = 0
  · simp only [hv0, mul_zero, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
  · have hne : Q_fr * v ≠ 0 := mul_ne_zero hQ.ne_zero hv0
    rw [Polynomial.degree_eq_natDegree hne, Polynomial.natDegree_mul hQ.ne_zero hv0]
    rw [Polynomial.degree_eq_natDegree hv0] at hv
    have hv_nat : v.natDegree < D' := WithBot.coe_lt_coe.mp hv
    exact_mod_cast (show Q_fr.natDegree + v.natDegree < Q_fr.natDegree + D' by omega)

/-- Exact partition of `{w | w.degree < D}` into `Q_fr`-cosets `cosetBase' Q_fr D' p + Q_fr * v`. -/
private lemma sum_degree_lt_eq_coset_sum' [Finite F] {Q_fr : F[X]} (hQ : Q_fr.Monic)
    {e_inf_max D' D : ℕ} (hsum : Q_fr.natDegree + e_inf_max + D' = D)
    {M : Type*} [AddCommMonoid M] (g : F[X] → M) :
    ∑ w ∈ (finite_degree_lt (F := F) D).toFinset, g w =
      ∑ p ∈ (finite_degree_lt (F := F) Q_fr.natDegree).toFinset ×ˢ
            (finite_degree_lt (F := F) e_inf_max).toFinset,
        ∑ v ∈ (finite_degree_lt (F := F) D').toFinset,
          g (cosetBase' Q_fr D' p + Q_fr * v) := by
  set Wrem := (finite_degree_lt (F := F) Q_fr.natDegree).toFinset
  set Qtop := (finite_degree_lt (F := F) e_inf_max).toFinset
  set W0 := Wrem ×ˢ Qtop
  set Vfin := (finite_degree_lt (F := F) D').toFinset
  set Wfin := (finite_degree_lt (F := F) D).toFinset
  let Ψ : (F[X] × F[X]) × F[X] → F[X] := fun x ↦ cosetBase' Q_fr D' x.1 + Q_fr * x.2
  have hinj : Set.InjOn Ψ (W0 ×ˢ Vfin : Finset _) := by
    rintro ⟨⟨r₁, q₁⟩, v₁⟩ h₁ ⟨⟨r₂, q₂⟩, v₂⟩ h₂ heq
    simp only [Finset.mem_coe, Finset.mem_product, W0, Wrem, Qtop, Vfin,
      Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h₁ h₂
    dsimp only [Ψ, cosetBase'] at heq
    have hrem_eq : r₁ - r₂ = Q_fr * (Polynomial.X ^ D' * q₂ + v₂ - (Polynomial.X ^ D' * q₁ + v₁)) := by
      linear_combination heq
    have hr_zero : r₁ - r₂ = 0 := by
      by_contra hne
      have hlt : (r₁ - r₂).degree < Q_fr.degree := by
        rw [Polynomial.degree_eq_natDegree hQ.ne_zero]
        exact (Polynomial.degree_sub_le r₁ r₂).trans_lt (max_lt h₁.1.1 h₂.1.1)
      exact not_le_of_gt hlt (Polynomial.degree_le_of_dvd ⟨_, hrem_eq⟩ hne)
    have hr : r₁ = r₂ := sub_eq_zero.mp hr_zero; subst hr
    have hmul_eq : Q_fr * (Polynomial.X ^ D' * q₁ + v₁) = Q_fr * (Polynomial.X ^ D' * q₂ + v₂) := by
      linear_combination heq
    have hq_add : Polynomial.X ^ D' * q₁ + v₁ = Polynomial.X ^ D' * q₂ + v₂ :=
      mul_left_cancel₀ hQ.ne_zero hmul_eq
    have hv_eq : v₁ - v₂ = Polynomial.X ^ D' * (q₂ - q₁) := by linear_combination hq_add
    have hv_zero : v₁ - v₂ = 0 := by
      by_contra hne
      have hlt : (v₁ - v₂).degree < (Polynomial.X ^ D' : F[X]).degree := by
        rw [Polynomial.degree_X_pow]
        exact (Polynomial.degree_sub_le v₁ v₂).trans_lt (max_lt h₁.2 h₂.2)
      exact not_le_of_gt hlt (Polynomial.degree_le_of_dvd ⟨_, hv_eq⟩ hne)
    have hv : v₁ = v₂ := sub_eq_zero.mp hv_zero; subst hv
    have hq_mul : Polynomial.X ^ D' * q₁ = Polynomial.X ^ D' * q₂ := by linear_combination hq_add
    have hq : q₁ = q₂ := mul_left_cancel₀ (pow_ne_zero D' Polynomial.X_ne_zero) hq_mul; subst hq
    rfl
  have himg_eq : (W0 ×ˢ Vfin).image Ψ = Wfin := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro w hw
      obtain ⟨⟨p, v⟩, hpv, rfl⟩ := Finset.mem_image.mp hw
      simp only [Finset.mem_product, W0, Wrem, Qtop, Vfin,
        Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hpv
      rw [Set.Finite.mem_toFinset]
      change (cosetBase' Q_fr D' p + Q_fr * v).degree < (D : ℕ)
      have h1 : (cosetBase' Q_fr D' p).degree < (D : ℕ) := degree_cosetBase'_lt hQ hsum hpv.1.1 hpv.1.2
      have h2 : (Q_fr * v).degree < (D : ℕ) :=
        lt_of_lt_of_le (degree_mul_lt_of_monic' hQ hpv.2) (Nat.cast_le.mpr (by omega))
      exact (Polynomial.degree_add_le _ _).trans_lt (max_lt h1 h2)
    · rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_product]
      have hcW : Wfin.card = Nat.card F ^ D := by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_degree_lt]
      have hcR : Wrem.card = Nat.card F ^ Q_fr.natDegree := by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_degree_lt]
      have hcQ : Qtop.card = Nat.card F ^ e_inf_max := by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_degree_lt]
      have hcV : Vfin.card = Nat.card F ^ D' := by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_degree_lt]
      rw [hcW, hcR, hcQ, hcV, ← pow_add, ← pow_add, hsum]
  rw [← himg_eq, Finset.sum_image (fun x hx y hy h ↦ hinj hx hy h), Finset.sum_product]

end FourPowerAndCosets

section EquivariantUntwistedFreezing

private lemma moebius_eq_zero_of_not_isCoprime_powPart' {F : Type*} [Field F] [Finite F] [CharP F 2]
    {r Q_fr w0 v : F[X]} (hB : oddPart r ≠ 0)
    (hR_dvd : powPart (C (oddPart r).leadingCoeff⁻¹ * oddPart r) ∣ Q_fr)
    (hnotcop : ¬ IsCoprime (r + fourPowComp w0)
      ((powPart (C (oddPart r).leadingCoeff⁻¹ * oddPart r)).comp (Polynomial.X ^ 2))) :
    moebius (r + fourPowComp (w0 + Q_fr * v)) = 0 := by
  set B := oddPart r
  set c : F := B.leadingCoeff
  have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hB
  set B_mon := C c⁻¹ * B
  have hB_mon : B_mon.Monic := by
    rw [show B_mon = C c⁻¹ * B from rfl, mul_comm]; exact Polynomial.monic_mul_leadingCoeff_inv hB
  set S := sqfPart B_mon
  set R := powPart B_mon
  set f0 := r + fourPowComp w0
  set f_w := r + fourPowComp (w0 + Q_fr * v)
  have hR_dvd_diff : R.comp (Polynomial.X ^ 2) ∣ f_w - f0 := by
    have hdiff : f_w - f0 = fourPowComp (w0 + Q_fr * v) - fourPowComp w0 := by
      simp only [f_w, f0, add_sub_add_left_eq_sub]
    rw [hdiff]
    exact (dvd_pow_self _ (by decide : 2 ≠ 0)).trans (comp_X_sq_sq_dvd_fourPowComp_sub hR_dvd)
  have hnotcop_w : ¬ IsCoprime f_w (R.comp (Polynomial.X ^ 2)) := by
    intro hcop_w
    exact hnotcop (isCoprime_of_dvd_sub hcop_w (by
      obtain ⟨q, hq⟩ := hR_dvd_diff; exact ⟨-q, by linear_combination -hq⟩))
  apply moebius_eq_zero_of_not_separable
  intro hsep
  have hderiv : Polynomial.derivative f_w =
      C c * S.comp (Polynomial.X ^ 2) * R.comp (Polynomial.X ^ 2) := by
    have hB_eq : B = C c * S * R := by
      rw [mul_assoc, sqfPart_mul_powPart hB_mon, show B_mon = C c⁻¹ * B from rfl,
        ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
    rw [← Polynomial.hasseDeriv_one, hasseDeriv_one_add_fourPowComp, Polynomial.hasseDeriv_one,
      derivative_eq_oddPart_comp_sq, show oddPart r = B from rfl, hB_eq,
      Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.C_comp]
  rw [Polynomial.Separable, hderiv, IsCoprime.mul_right_iff] at hsep
  exact hnotcop_w hsep.2

/-- Frobenius-equivariant untwisted four-power sub-fibre freezing exposing the exact formula
for `(γ_val β) ^ 2` and non-vanishing of `(hasseDeriv 3 r)(sqrtL β)` (needed for Sum 2's
cubic collision bound!). -/
private theorem moebius_fourPower_subfibre_eq_psi2_equivariant'
    {F L : Type*} [Field F] [Finite F] [CharP F 2]
    {a : ℕ} (hcard : Nat.card F = 2 ^ a) [Field L] [Algebra F L] [IsAlgClosed L]
    {r Q_fr w0 : F[X]} (hr : r.Monic) (hB : oddPart r ≠ 0)
    (hR_dvd : powPart (C (oddPart r).leadingCoeff⁻¹ * oddPart r) ∣ Q_fr)
    (hw0 : w0.degree < (((r.natDegree + 3) / 4 : ℕ) : WithBot ℕ))
    (hcop0 : IsCoprime (r + fourPowComp w0)
      ((powPart (C (oddPart r).leadingCoeff⁻¹ * oddPart r)).comp (Polynomial.X ^ 2))) :
    let B := oddPart r
    let B_mon := C B.leadingCoeff⁻¹ * B
    let S := sqfPart B_mon
    let D := (r.natDegree + 3) / 4
    let e_inf := if Even r.natDegree then r.natDegree / 2 - 1 - B.natDegree + 1 else 0
    let rootsS := (S.map (algebraMap F L)).roots.toFinset
    ∃ (ε : ℤ) (γ_val u_val : L → L),
      (ε = 1 ∨ ε = -1) ∧
      (S.map (algebraMap F L) = ∏ β ∈ rootsS, (Polynomial.X - C β) ∧ rootsS.card = S.natDegree) ∧
      (∀ β ∈ rootsS, (u_val β) ^ 2 = r.eval₂ (algebraMap F L) (sqrtL β)) ∧
      (∀ β ∈ rootsS, (Polynomial.hasseDeriv 3 r).eval₂ (algebraMap F L) (sqrtL β) ≠ 0) ∧
      (∀ β ∈ rootsS, (γ_val β) ^ 2 =
        ((Polynomial.hasseDeriv 2 r).eval₂ (algebraMap F L) (sqrtL β)) ^ 3 /
          ((Polynomial.hasseDeriv 3 r).eval₂ (algebraMap F L) (sqrtL β)) ^ 2) ∧
      (∀ β ∈ rootsS, (u_val β) ^ (2 ^ a) = u_val (β ^ (2 ^ a))) ∧
      (∀ β ∈ rootsS, (γ_val β) ^ (2 ^ a) = γ_val (β ^ (2 ^ a))) ∧
      ∀ v : F[X], (Q_fr * v).degree < (((D - e_inf : ℕ) : WithBot ℕ)) →
        let w := w0 + Q_fr * v
        let f_w := r + fourPowComp w
        (f_w.Monic ∧ f_w.natDegree = r.natDegree) ∧
        (f_w.Separable ↔ ∀ β ∈ rootsS, w.eval₂ (algebraMap F L) β + u_val β ≠ 0) ∧
        (f_w.Separable → ∃ sum_F : F,
          algebraMap F L sum_F = ∑ β ∈ rootsS, γ_val β / (w.eval₂ (algebraMap F L) β + u_val β) ∧
          moebius f_w = ε * psi2 a sum_F) := by
  have : CharP L 2 := charP_two_of_algebra' F
  let ι : F →+* L := algebraMap F L
  set B := oddPart r
  set c : F := B.leadingCoeff
  have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hB
  set B_mon := C c⁻¹ * B
  have hB_mon : B_mon.Monic := by
    rw [show B_mon = C c⁻¹ * B from rfl, mul_comm]; exact Polynomial.monic_mul_leadingCoeff_inv hB
  set S := sqfPart B_mon
  set R := powPart B_mon
  have hS_mon : S.Monic := sqfPart_monic B_mon
  have hS_sqf : Squarefree S := sqfPart_squarefree B_mon
  have hcopSR : IsCoprime S R := isCoprime_sqfPart_powPart B_mon
  have hB_eq : B = C c * S * R := by
    rw [mul_assoc, sqfPart_mul_powPart hB_mon, show B_mon = C c⁻¹ * B from rfl,
      ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
  set D := (r.natDegree + 3) / 4
  set e_inf := if Even r.natDegree then r.natDegree / 2 - 1 - B.natDegree + 1 else 0
  set rootsS := (S.map ι).roots.toFinset
  have hsplit_card := monic_squarefree_splits_finset (L := L) hS_mon hS_sqf
  have hsplitS : S.map ι = ∏ β ∈ rootsS, (Polynomial.X - C β) := hsplit_card.1
  let u_val : L → L := fun β ↦ sqrtL (r.eval₂ ι (sqrtL β))
  have hu : ∀ β, (u_val β) ^ 2 = r.eval₂ ι (sqrtL β) := fun β ↦ sqrtL_sq (L := L) _
  let γ_val : L → L := fun β ↦
    sqrtL (((Polynomial.hasseDeriv 2 r).eval₂ ι (sqrtL β)) ^ 3 /
      ((Polynomial.hasseDeriv 3 r).eval₂ ι (sqrtL β)) ^ 2)
  have hγ : ∀ β, (γ_val β) ^ 2 =
      ((Polynomial.hasseDeriv 2 r).eval₂ ι (sqrtL β)) ^ 3 /
        ((Polynomial.hasseDeriv 3 r).eval₂ ι (sqrtL β)) ^ 2 := fun β ↦ sqrtL_sq (L := L) _
  have ht₀_frob : ∀ β : L, (sqrtL β) ^ (2 ^ a) = sqrtL (β ^ (2 ^ a)) := fun β ↦
    sqrtL_pow_two_pow a β
  have hu_frob : ∀ β, (u_val β) ^ (2 ^ a) = u_val (β ^ (2 ^ a)) := fun β ↦ by
    apply sq_injective_char2
    rw [← pow_mul, mul_comm (2 ^ a) 2, pow_mul, hu β, hu (β ^ (2 ^ a)),
      ← eval₂_pow_two_pow hcard, ht₀_frob β]
  have hpow_comm : ∀ (x : L) (k : ℕ), (x ^ k) ^ (2 ^ a) = (x ^ (2 ^ a)) ^ k := fun x k ↦ by
    rw [← pow_mul, mul_comm, pow_mul]
  have hγ_frob : ∀ β, (γ_val β) ^ (2 ^ a) = γ_val (β ^ (2 ^ a)) := fun β ↦ by
    apply sq_injective_char2
    rw [← pow_mul, mul_comm (2 ^ a) 2, pow_mul, hγ β, hγ (β ^ (2 ^ a)),
      div_pow, hpow_comm _ 3, hpow_comm _ 2,
      ← eval₂_pow_two_pow hcard, ← eval₂_pow_two_pow hcard, ht₀_frob β]
  have hf3_ne : ∀ β ∈ rootsS, (Polynomial.hasseDeriv 3 r).eval₂ ι (sqrtL β) ≠ 0 := by
    intro β hβ
    have hS_deriv_ne : (Polynomial.derivative (S.map ι)).eval β ≠ 0 := by
      rw [hsplitS, Polynomial.derivative_prod_finset, Polynomial.eval_finsetSum,
        Finset.sum_eq_single β]
      · simp only [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
          sub_zero, mul_one, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C]
        rw [Finset.prod_ne_zero_iff]
        intro γ hγm; exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hγm).symm
      · intro γ _ hγβ
        rw [Polynomial.eval_mul, Polynomial.eval_prod]
        rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hγβ.symm, hβ⟩) (by simp), zero_mul]
      · intro hnot; exact absurd hβ hnot
    have hR_eval_ne : R.eval₂ ι β ≠ 0 := by
      obtain ⟨x, y, hxy⟩ := hcopSR
      have hev := congrArg (Polynomial.eval₂ ι β) hxy
      have hS0 : S.eval₂ ι β = 0 := by
        rw [← Polynomial.eval_map, hsplitS, Polynomial.eval_prod]
        exact Finset.prod_eq_zero hβ (by simp)
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_one, hS0,
        mul_zero, zero_add] at hev
      intro hR0; rw [hR0, mul_zero] at hev; exact zero_ne_one hev
    have hS0 : (S.map ι).eval β = 0 := by
      rw [hsplitS, Polynomial.eval_prod]; exact Finset.prod_eq_zero hβ (by simp)
    rw [hasseDeriv_three_eq_derivative_oddPart_comp_sq, Polynomial.eval₂_comp]
    simp only [Polynomial.eval₂_pow, Polynomial.eval₂_X, sqrtL_sq β]
    rw [← Polynomial.eval_map, ← Polynomial.derivative_map, show oddPart r = B from rfl,
      hB_eq, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hS0, mul_zero, add_zero,
      Polynomial.eval_map]
    exact mul_ne_zero (mul_ne_zero ((map_ne_zero ι).mpr hc) hS_deriv_ne) hR_eval_ne
  set f0 := r + fourPowComp w0
  set f1 := Polynomial.hasseDeriv 1 r
  set N12 := Polynomial.X ^ 3 * (Polynomial.hasseDeriv 2 r ^ 3 +
    f1 * Polynomial.hasseDeriv 2 r * Polynomial.hasseDeriv 3 r)
  set A_S := (S.comp (Polynomial.X ^ 2)) ^ 2
  set A_R := (C c * R.comp (Polynomial.X ^ 2)) ^ 2
  have hcop_AS_AR : IsCoprime A_S A_R :=
    IsCoprime.pow_left (IsCoprime.pow_right
      (IsCoprime.mul_right (isCoprime_C_right hc _) (isCoprime_comp_X_sq hcopSR)))
  have hcop_f0_AR : IsCoprime f0 A_R :=
    IsCoprime.pow_right (IsCoprime.mul_right (isCoprime_C_right hc f0) hcop0)
  have hVR0_ex : ∃ V_R0 : F[X], A_R ∣ f0 * A_S * V_R0 - N12 := by
    obtain ⟨x, y, hxy⟩ := (hcop_f0_AR.mul_left hcop_AS_AR).symm
    refine ⟨y * N12, -(x * N12), ?_⟩
    have hmul := congrArg (· * N12) hxy; linear_combination hmul
  obtain ⟨V_R0, hVR0⟩ := hVR0_ex
  set const_F : F :=
    ((Nat.choose r.natDegree 2 + Nat.choose r.natDegree 4 : ℕ) : F) +
      resInfty N12 (f0 * f1 ^ 2) + resInfty V_R0 A_R
  let ε : ℤ := (-1 : ℤ) ^ r.natDegree * psi2 a const_F
  refine ⟨ε, γ_val, u_val, ?_, hsplit_card, fun β _ ↦ hu β, hf3_ne, fun β _ ↦ hγ β,
    fun β _ ↦ hu_frob β, fun β _ ↦ hγ_frob β, ?_⟩
  · have h1 : (-1 : ℤ) ^ r.natDegree = 1 ∨ (-1 : ℤ) ^ r.natDegree = -1 := neg_one_pow_eq_or ℤ _
    have h2 : psi2 a const_F = 1 ∨ psi2 a const_F = -1 := psi2_eq_one_or_neg_one a const_F
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [ε, h1, h2]
  · intro v hv
    set w := w0 + Q_fr * v
    set f_w := r + fourPowComp w
    have hw_deg : w.degree < (D : WithBot ℕ) := by
      have hle : ((D - e_inf : ℕ) : WithBot ℕ) ≤ (D : WithBot ℕ) := by exact_mod_cast Nat.sub_le D e_inf
      exact (Polynomial.degree_add_le _ _).trans_lt (max_lt hw0 (hv.trans_le hle))
    have hfw_mon_deg : f_w.Monic ∧ f_w.natDegree = r.natDegree := monic_add_fourPowComp hr hw_deg
    have hf1_eq : f1 = C c * S.comp (Polynomial.X ^ 2) * R.comp (Polynomial.X ^ 2) := by
      rw [show f1 = Polynomial.hasseDeriv 1 r from rfl, Polynomial.hasseDeriv_one,
        derivative_eq_oddPart_comp_sq, show oddPart r = B from rfl, hB_eq,
        Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.C_comp]
    have hfw_deriv : Polynomial.derivative f_w = f1 := by
      rw [← Polynomial.hasseDeriv_one, hasseDeriv_one_add_fourPowComp]
    have hcop_fw_R : IsCoprime f_w (R.comp (Polynomial.X ^ 2)) := by
      have hR2 : (R.comp (Polynomial.X ^ 2)) ^ 2 ∣ f_w - f0 := by
        have hdiff : f_w - f0 = fourPowComp w - fourPowComp w0 := by
          simp only [f_w, f0, add_sub_add_left_eq_sub]
        rw [hdiff]; exact comp_X_sq_sq_dvd_fourPowComp_sub hR_dvd
      exact isCoprime_of_dvd_sub hcop0 ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hR2)
    have hsep_iff : f_w.Separable ↔ ∀ β ∈ rootsS, w.eval₂ ι β + u_val β ≠ 0 := by
      rw [Polynomial.Separable, hfw_deriv, hf1_eq]
      have h1 : IsCoprime f_w (C c * S.comp (Polynomial.X ^ 2) * R.comp (Polynomial.X ^ 2)) ↔
          IsCoprime f_w (S.comp (Polynomial.X ^ 2)) := by
        rw [IsCoprime.mul_right_iff, IsCoprime.mul_right_iff]
        have hc_cop : IsCoprime f_w (C c) := isCoprime_C_right hc f_w
        simp [hc_cop, hcop_fw_R]
      rw [h1, isCoprime_iff_map (L := L)]
      have hS_comp_map : (S.comp (Polynomial.X ^ 2)).map ι =
          ∏ β ∈ rootsS, (Polynomial.X - C (sqrtL β)) ^ 2 := by
        rw [Polynomial.map_comp, hsplitS, Polynomial.map_pow, Polynomial.map_X, Polynomial.prod_comp]
        refine Finset.prod_congr rfl fun β _ ↦ ?_
        rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, CharTwo.sub_eq_add,
          CharTwo.sub_eq_add, CharTwo.add_sq, ← map_pow, sqrtL_sq β]
      rw [hS_comp_map, IsCoprime.prod_right_iff]
      refine forall₂_congr fun β _ ↦ ?_
      rw [IsCoprime.pow_right_iff (by decide : 0 < 2), isCoprime_X_sub_C_iff_eval_ne_zero',
        Polynomial.eval_map, Polynomial.eval₂_add, eval₂_fourPowComp,
        sqrtL_sq β, ← hu β, ← CharTwo.add_sq, add_comm, ne_eq, sq, mul_eq_zero, or_self]
    refine ⟨hfw_mon_deg, hsep_iff, ?_⟩
    intro hsep
    have hw_ne : ∀ β ∈ rootsS, w.eval₂ ι β + u_val β ≠ 0 := hsep_iff.mp hsep
    have hcop_fw_AS : IsCoprime f_w A_S := by
      have hS_cop : IsCoprime f_w (S.comp (Polynomial.X ^ 2)) := by
        have h1 : IsCoprime f_w (C c * S.comp (Polynomial.X ^ 2) * R.comp (Polynomial.X ^ 2)) := by
          rw [← hf1_eq, ← hfw_deriv]; exact hsep
        rw [IsCoprime.mul_right_iff, IsCoprime.mul_right_iff] at h1; exact h1.1.2
      exact hS_cop.pow_right
    have hcop_fw_AR : IsCoprime f_w A_R :=
      IsCoprime.pow_right (IsCoprime.mul_right (isCoprime_C_right hc f_w) hcop_fw_R)
    have hf1sq_eq : f1 ^ 2 = A_S * A_R := by simp only [A_S, A_R, hf1_eq]; ring
    obtain ⟨V, hV⟩ := exists_hasse_bezout_lift hsep
    have hV' : f1 ^ 2 ∣ f_w * V - N12 := by
      simpa only [hasseDeriv_one_add_fourPowComp, hasseDeriv_two_add_fourPowComp,
        hasseDeriv_three_add_fourPowComp] using hV
    obtain ⟨V_S, hVS⟩ : ∃ V_S : F[X], A_S ∣ f_w * A_R * V_S - N12 := by
      obtain ⟨x, y, hxy⟩ := (hcop_fw_AS.mul_left hcop_AS_AR.symm).symm
      exact ⟨y * N12, -(x * N12), by have hmul := congrArg (· * N12) hxy; linear_combination hmul⟩
    obtain ⟨V_R, hVR⟩ : ∃ V_R : F[X], A_R ∣ f_w * A_S * V_R - N12 := by
      obtain ⟨x, y, hxy⟩ := (hcop_fw_AR.mul_left hcop_AS_AR).symm
      exact ⟨y * N12, -(x * N12), by have hmul := congrArg (· * N12) hxy; linear_combination hmul⟩
    have hpf_V : resInfty V (f1 ^ 2) = resInfty V_S A_S + resInfty V_R A_R := by
      rw [hf1sq_eq]
      have hAS_ne : A_S ≠ 0 := ((monic_comp_X_sq hS_mon).pow 2).ne_zero
      have hAR_ne : A_R ≠ 0 :=
        pow_ne_zero 2 (mul_ne_zero (Polynomial.C_ne_zero.mpr hc)
          (monic_comp_X_sq (powPart_monic B_mon)).ne_zero)
      have hAS_V : A_S ∣ A_R * V_S - V := by
        have h1 : A_S ∣ f_w * V - N12 := (dvd_mul_right A_S A_R).trans (hf1sq_eq ▸ hV')
        have h2 : A_S ∣ f_w * (A_R * V_S - V) := by
          rw [show f_w * (A_R * V_S - V) = (f_w * A_R * V_S - N12) - (f_w * V - N12) by ring]
          exact dvd_sub hVS h1
        exact hcop_fw_AS.symm.dvd_of_dvd_mul_left h2
      have hAR_V : A_R ∣ A_S * V_R - V := by
        have h1 : A_R ∣ f_w * V - N12 := (dvd_mul_left A_R A_S).trans (hf1sq_eq ▸ hV')
        have h2 : A_R ∣ f_w * (A_S * V_R - V) := by
          rw [show f_w * (A_S * V_R - V) = (f_w * A_S * V_R - N12) - (f_w * V - N12) by ring]
          exact dvd_sub hVR h1
        exact hcop_fw_AR.symm.dvd_of_dvd_mul_left h2
      exact resInfty_partial_fraction hcop_AS_AR hAS_ne hAR_ne hAS_V hAR_V
    have hVR_const : resInfty V_R A_R = resInfty V_R0 A_R :=
      resInfty_R_const_on_subfibre hc hcopSR hR_dvd hcop0 hVR0 hVR
    have hN12_const : resInfty N12 (f_w * f1 ^ 2) = resInfty N12 (f0 * f1 ^ 2) := by
      by_cases heven : Even r.natDegree
      · rcases heven with ⟨d, hd⟩
        have hdeg2d : r.natDegree = 2 * d := by omega
        have hB_le : B.natDegree ≤ d - 1 := by
          have hd_pos : 1 ≤ d := by
            by_contra hd0
            have hr1 : r = 1 := Polynomial.eq_one_of_monic_natDegree_zero hr (by omega)
            apply hB; ext j; simp [B, hr1, coeff_oddPart, Polynomial.coeff_one]
          rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
          intro j hj; rw [coeff_oddPart]; exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        set g := d - 1 - B.natDegree
        have hg : B.natDegree = d - 1 - g := by omega
        have he_inf_eq : e_inf = g + 1 := by
          have hdiv2 : r.natDegree / 2 = d := by omega
          simp [e_inf, show Even r.natDegree from ⟨d, hd⟩, hdiv2, g]
        have hdiff_deg : (w - w0).degree < (((D - (g + 1) : ℕ) : WithBot ℕ)) := by
          rw [show w - w0 = Q_fr * v by simp [w], ← he_inf_eq]; exact hv
        exact resInfty_N12_const_even hr hdeg2d hB hg hw_deg hw0 hdiff_deg
      · have hodd : Odd r.natDegree := Nat.not_even_iff_odd.mp heven
        have hD_odd : (r.natDegree - 1) / 4 + 1 = D := by rcases hodd with ⟨d, hd⟩; omega
        rw [resInfty_N12_const_odd hr hodd (hD_odd.symm ▸ hw_deg),
          resInfty_N12_const_odd hr hodd (hD_odd.symm ▸ hw0)]
    have hlocal := resInfty_S_eq_sum_simple_poles hc hB_eq hcopSR hsplitS
      (fun β _ ↦ sqrtL_sq β) (fun β _ ↦ hu β) (fun β _ ↦ hγ β) hw_ne hVS
    set sum_L : L := ∑ β ∈ rootsS, γ_val β / (w.eval₂ ι β + u_val β)
    set y_L : L := ∑ β ∈ rootsS,
      sqrtL β * ((Polynomial.hasseDeriv 2 r).eval₂ ι (sqrtL β)) ^ 2 /
        ((Polynomial.hasseDeriv 3 r).eval₂ ι (sqrtL β) * f_w.eval₂ ι (sqrtL β))
    have hroots_frob : ∀ β ∈ rootsS, β ^ (2 ^ a) ∈ rootsS := fun β hβ ↦
      frob_mem_roots_toFinset hcard hS_mon.ne_zero hβ
    have hsum_fixed : sum_L ^ (2 ^ a) = sum_L := by
      refine sum_pow_two_pow_eq_self_of_equivariant a hroots_frob _ fun β _ ↦ ?_
      rw [div_pow, add_pow_two_pow, hγ_frob β, ← eval₂_pow_two_pow hcard, hu_frob β]
    have hy_fixed : y_L ^ (2 ^ a) = y_L := by
      refine sum_pow_two_pow_eq_self_of_equivariant a hroots_frob _ fun β _ ↦ ?_
      rw [div_pow, mul_pow, mul_pow, ← pow_mul, mul_comm 2 (2 ^ a), pow_mul,
        ht₀_frob β, ← eval₂_pow_two_pow hcard, ← eval₂_pow_two_pow hcard,
        ← eval₂_pow_two_pow hcard, ht₀_frob β]
    obtain ⟨sum_F, hsum_F⟩ := exists_algebraMap_of_pow_two_pow_eq' hcard hsum_fixed
    obtain ⟨y_F, hy_F⟩ := exists_algebraMap_of_pow_two_pow_eq' hcard hy_fixed
    have hVS_eq_F : resInfty V_S A_S = sum_F ^ 2 + (y_F ^ 2 + y_F) := by
      apply ι.injective; change ι (resInfty V_S A_S) = ι (sum_F ^ 2 + (y_F ^ 2 + y_F))
      rw [map_add, map_add, map_pow, map_pow, hsum_F, hy_F]; exact hlocal
    refine ⟨sum_F, hsum_F, ?_⟩
    have hmoeb := moebius_eq_resInfty_formula hcard hfw_mon_deg.1 hsep hV
    have hmoeb' : moebius f_w = (-1 : ℤ) ^ r.natDegree *
        psi2 a (((Nat.choose r.natDegree 2 + Nat.choose r.natDegree 4 : ℕ) : F) +
          resInfty N12 (f_w * f1 ^ 2) + resInfty V (f1 ^ 2)) := by
      simpa only [f_w, f1, N12, hfw_mon_deg.2, hasseDeriv_one_add_fourPowComp,
        hasseDeriv_two_add_fourPowComp, hasseDeriv_three_add_fourPowComp] using hmoeb
    rw [hmoeb', hN12_const, hpf_V, hVR_const, hVS_eq_F]
    have harg : ((Nat.choose r.natDegree 2 + Nat.choose r.natDegree 4 : ℕ) : F) +
        resInfty N12 (f0 * f1 ^ 2) + (sum_F ^ 2 + (y_F ^ 2 + y_F) + resInfty V_R0 A_R) =
        const_F + (sum_F ^ 2 + (y_F ^ 2 + y_F)) := by simp only [const_F]; ring
    rw [harg,
      psi2_add a const_F _ (pow_two_pow_eq_self_of_card hcard _) (pow_two_pow_eq_self_of_card hcard _),
      psi2_add a (sum_F ^ 2) _ (pow_two_pow_eq_self_of_card hcard _) (pow_two_pow_eq_self_of_card hcard _),
      psi2_sq a sum_F (pow_two_pow_eq_self_of_card hcard _),
      psi2_artin_schreier a y_F (pow_two_pow_eq_self_of_card hcard _), mul_one, ← mul_assoc]

end EquivariantUntwistedFreezing

section EquivariantMTwistedFreezing

/-- Degree bound for `evenPart (M * r' + M' * r)` when `r.natDegree - M.natDegree` is even. -/
private lemma natDegree_evenPart_QT2_le_of_even {F : Type*} [Field F] [CharP F 2] {r M : F[X]}
    (hr : r.Monic) (hM : M.Monic) (hlt : M.natDegree < r.natDegree)
    (heven : Even (r.natDegree - M.natDegree)) :
    (evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r)).natDegree ≤
      (r.natDegree + M.natDegree) / 2 - 1 := by
  set Q_T2 := M * Polynomial.derivative r + Polynomial.derivative M * r
  set Q_u := evenPart Q_T2
  by_cases hQu0 : Q_u = 0
  · simp [hQu0]
  have hQ_eq : Q_T2 = Q_u.comp (Polynomial.X ^ 2) := Q_T2_eq_evenPart_comp_X_sq r M
  have hQ_deg : Q_T2.natDegree = 2 * Q_u.natDegree := by rw [hQ_eq, natDegree_comp_X_sq]
  have hQ_le : Q_T2.natDegree ≤ r.natDegree + M.natDegree - 2 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rcases eq_or_lt_of_le (show r.natDegree + M.natDegree - 1 ≤ j by omega) with rfl | hgt
    · -- Top potential coefficient `r.natDegree + M.natDegree - 1` cancels in char 2!
      have h1 : (M * Polynomial.derivative r).coeff (r.natDegree + M.natDegree - 1) =
          (r.natDegree : F) := by
        have hM_deg : M.natDegree + (r.natDegree - 1) = r.natDegree + M.natDegree - 1 := by omega
        rw [← hM_deg, Polynomial.coeff_mul]
        rw [Finset.sum_eq_single (M.natDegree, r.natDegree - 1)]
        · dsimp only
          rw [Polynomial.coeff_natDegree, hM.leadingCoeff, one_mul, Polynomial.coeff_derivative,
            Nat.sub_add_cancel (by omega : 1 ≤ r.natDegree), Polynomial.coeff_natDegree,
            hr.leadingCoeff, one_mul, ← Nat.cast_add_one, Nat.sub_add_cancel (by omega : 1 ≤ r.natDegree)]
        · rintro ⟨a, b⟩ hab hne
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
          dsimp only
          by_cases ha : M.natDegree < a
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ha, zero_mul]
          · have hb : r.natDegree - 1 < b := by
              by_contra hble; apply hne; exact Prod.ext (by omega) (by omega)
            rw [Polynomial.coeff_derivative,
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : r.natDegree < b + 1),
              zero_mul, mul_zero]
        · intro hmem; exfalso; apply hmem; rw [Finset.HasAntidiagonal.mem_antidiagonal]
      have h2 : (Polynomial.derivative M * r).coeff (r.natDegree + M.natDegree - 1) =
          (M.natDegree : F) := by
        by_cases hM0 : M.natDegree = 0
        · have hM1 : M = 1 := Polynomial.eq_one_of_monic_natDegree_zero hM hM0
          simp [hM1]
        · have hM_deg : (M.natDegree - 1) + r.natDegree = r.natDegree + M.natDegree - 1 := by omega
          rw [← hM_deg, Polynomial.coeff_mul]
          rw [Finset.sum_eq_single (M.natDegree - 1, r.natDegree)]
          · dsimp only
            rw [Polynomial.coeff_natDegree, hr.leadingCoeff, mul_one, Polynomial.coeff_derivative,
              Nat.sub_add_cancel (by omega : 1 ≤ M.natDegree), Polynomial.coeff_natDegree,
              hM.leadingCoeff, one_mul, ← Nat.cast_add_one, Nat.sub_add_cancel (by omega : 1 ≤ M.natDegree)]
          · rintro ⟨a, b⟩ hab hne
            rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
            dsimp only
            by_cases hb : r.natDegree < b
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hb, mul_zero]
            · have ha : M.natDegree - 1 < a := by
                by_contra hale; apply hne; exact Prod.ext (by omega) (by omega)
              rw [Polynomial.coeff_derivative,
                Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : M.natDegree < a + 1),
                zero_mul, zero_mul]
          · intro hmem; exfalso; apply hmem; rw [Finset.HasAntidiagonal.mem_antidiagonal]
      dsimp only [Q_T2]
      rw [Polynomial.coeff_add, h1, h2, ← Nat.cast_add]
      rcases heven with ⟨k, hk⟩
      have hev_sum : r.natDegree + M.natDegree = 2 * (k + M.natDegree) := by omega
      rw [hev_sum, Nat.cast_mul, Nat.cast_ofNat, CharTwo.two_eq_zero, zero_mul]
    · have h1 : (M * Polynomial.derivative r).natDegree < j := by
        have := Polynomial.natDegree_mul_le (p := M) (q := Polynomial.derivative r)
        have := Polynomial.natDegree_derivative_le r
        omega
      have h2 : (Polynomial.derivative M * r).natDegree < j := by
        by_cases hM0 : M.natDegree = 0
        · have hM1 : M = 1 := Polynomial.eq_one_of_monic_natDegree_zero hM hM0
          simp only [hM1, Polynomial.derivative_one, zero_mul, Polynomial.natDegree_zero]
          omega
        · have := Polynomial.natDegree_mul_le (p := Polynomial.derivative M) (q := r)
          have := Polynomial.natDegree_derivative_le M
          omega
      dsimp only [Q_T2]
      rw [Polynomial.coeff_add, Polynomial.coeff_eq_zero_of_natDegree_lt h1,
        Polynomial.coeff_eq_zero_of_natDegree_lt h2, add_zero]
  rcases heven with ⟨k, hk⟩
  omega

/-- **Even-`m` Infinity Residue Constancy for `M`-Twisted Four-Power Fibres**:
generalizes `resInfty_twisted_const` to even `m = r.natDegree - M.natDegree` with infinity
freezing `e_inf = ((r.natDegree + M.natDegree) / 2 - 1 - Q_u.natDegree) + 1`. -/
private lemma resInfty_twisted_const_even {F : Type*} [Field F] [CharP F 2] {r M w0 w : F[X]}
    (hr : r.Monic) (hM : M.Monic) (hlt : M.natDegree < r.natDegree)
    (heven : Even (r.natDegree - M.natDegree))
    (hQu_ne : evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r) ≠ 0)
    (hw0 : w0.degree < (((r.natDegree - M.natDegree + 3) / 4 : ℕ) : WithBot ℕ))
    (hw : w.degree < (((r.natDegree - M.natDegree + 3) / 4 : ℕ) : WithBot ℕ))
    (hdiff : (w - w0).degree <
      ((((r.natDegree - M.natDegree + 3) / 4) -
        (((r.natDegree + M.natDegree) / 2 - 1 -
          (evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r)).natDegree) + 1) : ℕ) :
        WithBot ℕ)) :
    let f_w := r + M * fourPowComp w
    let f0 := r + M * fourPowComp w0
    let Ft_w := f_w * M ^ 3
    let Ft_0 := f0 * M ^ 3
    let Ft_r := r * M ^ 3
    let N1 := Polynomial.hasseDeriv 1 Ft_r
    let N2 := Polynomial.hasseDeriv 2 Ft_r
    let N3 := Polynomial.hasseDeriv 3 Ft_r
    let N4_w := Polynomial.hasseDeriv 4 Ft_w
    resInfty (Polynomial.X ^ 3 * (N2 ^ 3 + N1 * N2 * N3 + N1 ^ 2 * N4_w)) (Ft_w * N1 ^ 2) =
      ((Nat.choose (r.natDegree + 3 * M.natDegree) 4 : ℕ) : F) +
        resInfty (Polynomial.X ^ 3 * (N2 ^ 3 + N1 * N2 * N3)) (Ft_0 * N1 ^ 2) := by
  intro f_w f0 Ft_w Ft_0 Ft_r N1 N2 N3 N4_w
  set Q_T2 := M * Polynomial.derivative r + Polynomial.derivative M * r
  set Q_u := evenPart Q_T2
  obtain ⟨hfw_mon, hfw_deg⟩ := monic_add_M_mul_fourPowComp hr hM hlt hw
  obtain ⟨hf0_mon, hf0_deg⟩ := monic_add_M_mul_fourPowComp hr hM hlt hw0
  have hFtw_mon : Ft_w.Monic := hfw_mon.mul (hM.pow 3)
  have hFt0_mon : Ft_0.Monic := hf0_mon.mul (hM.pow 3)
  have hFtr_mon : Ft_r.Monic := hr.mul (hM.pow 3)
  have hFtw_deg : Ft_w.natDegree = r.natDegree + 3 * M.natDegree := by
    rw [show Ft_w = f_w * M ^ 3 from rfl, Polynomial.natDegree_mul hfw_mon.ne_zero (hM.pow 3).ne_zero,
      Polynomial.natDegree_pow, hfw_deg]
  have hFt0_deg : Ft_0.natDegree = r.natDegree + 3 * M.natDegree := by
    rw [show Ft_0 = f0 * M ^ 3 from rfl, Polynomial.natDegree_mul hf0_mon.ne_zero (hM.pow 3).ne_zero,
      Polynomial.natDegree_pow, hf0_deg]
  have hFtr_deg : Ft_r.natDegree = r.natDegree + 3 * M.natDegree := by
    rw [show Ft_r = r * M ^ 3 from rfl, Polynomial.natDegree_mul hr.ne_zero (hM.pow 3).ne_zero,
      Polynomial.natDegree_pow]
  have hQT2_eq : Q_T2 = Q_u.comp (Polynomial.X ^ 2) := Q_T2_eq_evenPart_comp_X_sq r M
  have hQT2_ne : Q_T2 ≠ 0 := by
    intro h0; apply hQu_ne
    exact comp_X_sq_injective (by dsimp only; rw [← hQT2_eq, h0, Polynomial.zero_comp])
  have hN1_eq : N1 = M ^ 2 * Q_T2 := hasseDeriv_one_mul_cube r M
  have hN1_ne : N1 ≠ 0 := by rw [hN1_eq]; exact mul_ne_zero (hM.pow 2).ne_zero hQT2_ne
  have hN1_deg : N1.natDegree = 2 * M.natDegree + 2 * Q_u.natDegree := by
    rw [hN1_eq, Polynomial.natDegree_mul (hM.pow 2).ne_zero hQT2_ne, Polynomial.natDegree_pow,
      hQT2_eq, natDegree_comp_X_sq]
  have hsplit : Polynomial.X ^ 3 * (N2 ^ 3 + N1 * N2 * N3 + N1 ^ 2 * N4_w) =
      Polynomial.X ^ 3 * N4_w * N1 ^ 2 + Polynomial.X ^ 3 * (N2 ^ 3 + N1 * N2 * N3) := by ring
  rw [hsplit, resInfty_add_left, resInfty_mul_right_cancel (pow_ne_zero 2 hN1_ne),
    resInfty_X_cube_hasseDeriv_four hFtw_mon, hFtw_deg]
  congr 1
  have hQ1_ne : Ft_w * N1 ^ 2 ≠ 0 := mul_ne_zero hFtw_mon.ne_zero (pow_ne_zero 2 hN1_ne)
  have hQ2_ne : Ft_0 * N1 ^ 2 ≠ 0 := mul_ne_zero hFt0_mon.ne_zero (pow_ne_zero 2 hN1_ne)
  apply resInfty_sub_eq_zero_of_degree hQ1_ne hQ2_ne
  by_cases hww0 : w - w0 = 0
  · have hweq : w = w0 := sub_eq_zero.mp hww0
    exact Or.inr (Or.inl (by simp [Ft_w, Ft_0, f_w, f0, hweq]))
  refine Or.inr (Or.inr ?_)
  rcases heven with ⟨k, hk⟩
  have hNdeg2 : 2 ≤ Ft_r.natDegree := by omega
  have hN_deg : (Polynomial.X ^ 3 * (N2 ^ 3 + N1 * N2 * N3)).natDegree ≤ 3 * Ft_r.natDegree - 3 :=
    natDegree_N12_le hNdeg2
  have hQ1_deg : (Ft_w * N1 ^ 2).natDegree = Ft_r.natDegree + 2 * N1.natDegree := by
    rw [Polynomial.natDegree_mul hFtw_mon.ne_zero (pow_ne_zero 2 hN1_ne),
      Polynomial.natDegree_pow, hFtw_deg, ← hFtr_deg]
  have hQ2_deg : (Ft_0 * N1 ^ 2).natDegree = Ft_r.natDegree + 2 * N1.natDegree := by
    rw [Polynomial.natDegree_mul hFt0_mon.ne_zero (pow_ne_zero 2 hN1_ne),
      Polynomial.natDegree_pow, hFt0_deg, ← hFtr_deg]
  have hdiff_eq : Ft_w * N1 ^ 2 - Ft_0 * N1 ^ 2 = M ^ 4 * fourPowComp (w - w0) * N1 ^ 2 := by
    have h4sub : fourPowComp w - fourPowComp w0 = fourPowComp (w - w0) :=
      (fourPowComp_sub w w0).symm
    simp only [Ft_w, Ft_0, f_w, f0]
    linear_combination M ^ 4 * N1 ^ 2 * h4sub
  have hQu_le := natDegree_evenPart_QT2_le_of_even hr hM hlt ⟨k, hk⟩
  rw [Polynomial.degree_eq_natDegree hww0, Nat.cast_lt] at hdiff
  have hdiff_deg : (Ft_w * N1 ^ 2 - Ft_0 * N1 ^ 2).natDegree ≤
      4 * M.natDegree + 4 * (w - w0).natDegree + 2 * N1.natDegree := by
    rw [hdiff_eq]
    calc (M ^ 4 * fourPowComp (w - w0) * N1 ^ 2).natDegree
        ≤ (M ^ 4 * fourPowComp (w - w0)).natDegree + (N1 ^ 2).natDegree := Polynomial.natDegree_mul_le
      _ ≤ (M ^ 4).natDegree + (fourPowComp (w - w0)).natDegree + (N1 ^ 2).natDegree :=
          Nat.add_le_add_right Polynomial.natDegree_mul_le _
      _ = 4 * M.natDegree + 4 * (w - w0).natDegree + 2 * N1.natDegree := by
          rw [Polynomial.natDegree_pow, natDegree_fourPowComp, Polynomial.natDegree_pow]
  omega

/-- Local copy of `resInfty_A4_const` (private in `FourPowerFibre`), needed for our unified
odd/even-`m` Frobenius-equivariant `M`-twisted freezing theorem. -/
private lemma resInfty_A4_const' {F : Type*} [Field F] [CharP F 2]
    {r M Q_bad Q_good Q_fr w0 v U4 U4_0 : F[X]} {c : F}
    (hM : M.Monic) (hc : c ≠ 0) (hcop_rM : IsCoprime r M)
    (hQT2_eq : M * Polynomial.derivative r + Polynomial.derivative M * r =
      C c * Q_good.comp (Polynomial.X ^ 2) * Q_bad.comp (Polynomial.X ^ 2))
    (hcop_gb : IsCoprime Q_good Q_bad)
    (hcop_gM : IsCoprime (Q_good.comp (Polynomial.X ^ 2)) M)
    (hcop_sqfM_b : IsCoprime (sqfPart M) (Q_bad.comp (Polynomial.X ^ 2)))
    (hP2_dvd : ∀ P ∈ primes F, P ∣ powPart M → P ^ 2 ∣ Q_bad.comp (Polynomial.X ^ 2))
    (hQ_dvd : Q_bad ∣ Q_fr)
    (hcop0_b : IsCoprime (r + M * fourPowComp w0) (Q_bad.comp (Polynomial.X ^ 2)))
    (hU4_0 : C (c ^ 2) * powPart M ^ 7 * (Q_bad.comp (Polynomial.X ^ 2)) ^ 2 ∣
      (r + M * fourPowComp w0) * sqfPart M ^ 7 * (Q_good.comp (Polynomial.X ^ 2)) ^ 2 * U4_0 -
        Polynomial.X ^ 3 * (Polynomial.hasseDeriv 2 ((r + M * fourPowComp w0) * M ^ 3) ^ 3 +
          Polynomial.hasseDeriv 1 ((r + M * fourPowComp w0) * M ^ 3) *
            Polynomial.hasseDeriv 2 ((r + M * fourPowComp w0) * M ^ 3) *
            Polynomial.hasseDeriv 3 ((r + M * fourPowComp w0) * M ^ 3) +
          Polynomial.hasseDeriv 1 ((r + M * fourPowComp w0) * M ^ 3) ^ 2 *
            Polynomial.hasseDeriv 4 ((r + M * fourPowComp w0) * M ^ 3)))
    (hU4 : C (c ^ 2) * powPart M ^ 7 * (Q_bad.comp (Polynomial.X ^ 2)) ^ 2 ∣
      (r + M * fourPowComp (w0 + Q_fr * v)) * sqfPart M ^ 7 * (Q_good.comp (Polynomial.X ^ 2)) ^ 2 * U4 -
        Polynomial.X ^ 3 * (Polynomial.hasseDeriv 2 ((r + M * fourPowComp (w0 + Q_fr * v)) * M ^ 3) ^ 3 +
          Polynomial.hasseDeriv 1 ((r + M * fourPowComp (w0 + Q_fr * v)) * M ^ 3) *
            Polynomial.hasseDeriv 2 ((r + M * fourPowComp (w0 + Q_fr * v)) * M ^ 3) *
            Polynomial.hasseDeriv 3 ((r + M * fourPowComp (w0 + Q_fr * v)) * M ^ 3) +
          Polynomial.hasseDeriv 1 ((r + M * fourPowComp (w0 + Q_fr * v)) * M ^ 3) ^ 2 *
            Polynomial.hasseDeriv 4 ((r + M * fourPowComp (w0 + Q_fr * v)) * M ^ 3))) :
    resInfty U4 (C (c ^ 2) * powPart M ^ 7 * (Q_bad.comp (Polynomial.X ^ 2)) ^ 2) =
      resInfty U4_0 (C (c ^ 2) * powPart M ^ 7 * (Q_bad.comp (Polynomial.X ^ 2)) ^ 2) := by
  set M_sqf := sqfPart M
  set M_pow := powPart M
  set QgT := Q_good.comp (Polynomial.X ^ 2)
  set QbT := Q_bad.comp (Polynomial.X ^ 2)
  set A4 := C (c ^ 2) * M_pow ^ 7 * QbT ^ 2
  set f0 := r + M * fourPowComp w0
  set f_w := r + M * fourPowComp (w0 + Q_fr * v)
  set Ft0 := f0 * M ^ 3
  set Ftw := f_w * M ^ 3
  set N1 := Polynomial.hasseDeriv 1 (r * M ^ 3)
  set N2 := Polynomial.hasseDeriv 2 (r * M ^ 3)
  set N3 := Polynomial.hasseDeriv 3 (r * M ^ 3)
  set N0 := Polynomial.X ^ 3 * (N2 ^ 3 + N1 * N2 * N3 + N1 ^ 2 * Polynomial.hasseDeriv 4 Ft0)
  set Nw := Polynomial.X ^ 3 * (N2 ^ 3 + N1 * N2 * N3 + N1 ^ 2 * Polynomial.hasseDeriv 4 Ftw)
  have hU4_0' : A4 ∣ f0 * M_sqf ^ 7 * QgT ^ 2 * U4_0 - N0 := by
    simpa only [A4, f0, Ft0, N0, N1, N2, N3, M_sqf, M_pow, QgT, QbT,
      hasseDeriv_mul_cube_add_fourPowComp r M w0 (Or.inl rfl),
      hasseDeriv_mul_cube_add_fourPowComp r M w0 (Or.inr (Or.inl rfl)),
      hasseDeriv_mul_cube_add_fourPowComp r M w0 (Or.inr (Or.inr rfl))] using hU4_0
  have hU4' : A4 ∣ f_w * M_sqf ^ 7 * QgT ^ 2 * U4 - Nw := by
    simpa only [A4, f_w, Ftw, Nw, N1, N2, N3, M_sqf, M_pow, QgT, QbT,
      hasseDeriv_mul_cube_add_fourPowComp r M (w0 + Q_fr * v) (Or.inl rfl),
      hasseDeriv_mul_cube_add_fourPowComp r M (w0 + Q_fr * v) (Or.inr (Or.inl rfl)),
      hasseDeriv_mul_cube_add_fourPowComp r M (w0 + Q_fr * v) (Or.inr (Or.inr rfl))] using hU4
  set s2 := (normalizedFactors M).toFinset.filter (fun P ↦ 2 ≤ (normalizedFactors M).count P)
  have hs2_pr : ∀ P ∈ s2, P ∈ primes F := fun P hP ↦ by
    have hm := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hP).1
    refine ⟨?_, irreducible_of_normalized_factor P hm⟩
    rw [← normalize_normalized_factor P hm]
    exact Polynomial.monic_normalize (irreducible_of_normalized_factor P hm).ne_zero
  have hMpow_pow_dvd : ∀ (k : ℕ) (G : F[X]),
      (∀ P ∈ s2, P ^ (k * (normalizedFactors M).count P) ∣ G) → M_pow ^ k ∣ G := by
    intro k G hG
    have hpow_eq : M_pow ^ k = ∏ P ∈ s2, P ^ (k * (normalizedFactors M).count P) := by
      change (∏ P ∈ s2, P ^ (normalizedFactors M).count P) ^ k = _
      rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun P _ ↦ by rw [← pow_mul, mul_comm]
    rw [hpow_eq]
    refine Finset.prod_dvd_of_coprime (fun P hP Q hQ hne ↦
      (isCoprime_of_mem_primes_ne (hs2_pr P hP) (hs2_pr Q hQ) hne).pow_left.pow_right) hG
  have hP_dvd_Mpow : ∀ P ∈ s2, P ∣ M_pow := fun P hP ↦
    (dvd_pow_self P (by have := (Finset.mem_filter.mp hP).2; omega)).trans
      (show P ^ (normalizedFactors M).count P ∣ M_pow from
        Finset.dvd_prod_of_mem (fun Q ↦ Q ^ (normalizedFactors M).count Q) hP)
  have hMpow_dvd_M : M_pow ∣ M := ⟨M_sqf, by rw [mul_comm, sqfPart_mul_powPart hM]⟩
  have hPe_dvd_M : ∀ P ∈ s2, P ^ (normalizedFactors M).count P ∣ M := fun P hP ↦
    (show P ^ (normalizedFactors M).count P ∣ M_pow from
      Finset.dvd_prod_of_mem (fun Q ↦ Q ^ (normalizedFactors M).count Q) hP).trans hMpow_dvd_M
  have hMpow6_dvd_N0 : M_pow ^ 6 ∣ N0 := by
    apply hMpow_pow_dvd 6 N0
    intro P hP
    set e := (normalizedFactors M).count P
    have he2 : 2 ≤ e := (Finset.mem_filter.mp hP).2
    have hPe_M : P ^ e ∣ M := hPe_dvd_M P hP
    have hP2_QT2 : P ^ 2 ∣ M * Polynomial.derivative r + Polynomial.derivative M * r := by
      rw [hQT2_eq]; exact (hP2_dvd P (hs2_pr P hP) (hP_dvd_Mpow P hP)).trans (dvd_mul_left _ _)
    have hP2e_N2 : P ^ (2 * e) ∣ N2 := by
      rw [show N2 = M ^ 2 * W2 r M + M * Polynomial.derivative M *
          (M * Polynomial.derivative r + Polynomial.derivative M * r) from hasseDeriv_two_mul_cube r M]
      refine dvd_add ?_ ?_
      · exact (show P ^ (2 * e) ∣ M ^ 2 from by
            rw [mul_comm 2 e, pow_mul]; exact pow_dvd_pow_of_dvd hPe_M 2).trans (dvd_mul_right _ _)
      · have hMd : P ^ (e - 1) ∣ Polynomial.derivative M := by
          rw [← Polynomial.hasseDeriv_one]; exact pow_sub_dvd_hasseDeriv_of_pow_dvd hPe_M 1
        have hmul : P ^ (e + (e - 1) + 2) ∣
            M * Polynomial.derivative M * (M * Polynomial.derivative r + Polynomial.derivative M * r) := by
          rw [pow_add, pow_add]; exact mul_dvd_mul (mul_dvd_mul hPe_M hMd) hP2_QT2
        exact (pow_dvd_pow P (by omega : 2 * e ≤ e + (e - 1) + 2)).trans hmul
    have hN1_dvd : P ^ (2 * e + 2) ∣ N1 := by
      rw [show N1 = M ^ 2 * (M * Polynomial.derivative r + Polynomial.derivative M * r) from
        hasseDeriv_one_mul_cube r M, pow_add]
      exact mul_dvd_mul (show P ^ (2 * e) ∣ M ^ 2 from by
        rw [mul_comm 2 e, pow_mul]; exact pow_dvd_pow_of_dvd hPe_M 2) hP2_QT2
    have hN3_dvd : P ^ (3 * e - 3) ∣ N3 :=
      pow_sub_dvd_hasseDeriv_of_pow_dvd
        (by rw [mul_comm 3 e, pow_mul]; exact (pow_dvd_pow_of_dvd hPe_M 3).trans (dvd_mul_left _ _)) 3
    have hN4_dvd : P ^ (3 * e - 4) ∣ Polynomial.hasseDeriv 4 Ft0 :=
      pow_sub_dvd_hasseDeriv_of_pow_dvd
        (by rw [mul_comm 3 e, pow_mul]; exact (pow_dvd_pow_of_dvd hPe_M 3).trans (dvd_mul_left _ _)) 4
    refine dvd_mul_of_dvd_right (dvd_add (dvd_add ?_ ?_) ?_) (Polynomial.X ^ 3)
    · rw [show 6 * e = (2 * e) * 3 by ring, pow_mul]; exact pow_dvd_pow_of_dvd hP2e_N2 3
    · have hmul : P ^ ((2 * e + 2) + 2 * e + (3 * e - 3)) ∣ N1 * N2 * N3 := by
        rw [pow_add, pow_add]; exact mul_dvd_mul (mul_dvd_mul hN1_dvd hP2e_N2) hN3_dvd
      exact (pow_dvd_pow P (by omega : 6 * e ≤ (2 * e + 2) + 2 * e + (3 * e - 3))).trans hmul
    · have hmul : P ^ (2 * (2 * e + 2) + (3 * e - 4)) ∣ N1 ^ 2 * Polynomial.hasseDeriv 4 Ft0 := by
        rw [pow_add, mul_comm 2 (2 * e + 2), pow_mul]
        exact mul_dvd_mul (pow_dvd_pow_of_dvd hN1_dvd 2) hN4_dvd
      exact (pow_dvd_pow P (by omega : 6 * e ≤ 2 * (2 * e + 2) + (3 * e - 4))).trans hmul
  have hcop_f0_M : IsCoprime f0 M := isCoprime_of_dvd_sub hcop_rM ⟨fourPowComp w0, by simp [f0]⟩
  have hcop_Mpow_f0 : IsCoprime M_pow f0 := (isCoprime_of_dvd_right' hcop_f0_M hMpow_dvd_M).symm
  have hcop_Mpow_Msqf : IsCoprime M_pow M_sqf := (isCoprime_sqfPart_powPart M).symm
  have hcop_Mpow_QgT : IsCoprime M_pow QgT := (isCoprime_of_dvd_right' hcop_gM hMpow_dvd_M).symm
  have hMpow6_dvd_U40 : M_pow ^ 6 ∣ U4_0 := by
    have h6_A4 : M_pow ^ 6 ∣ A4 :=
      ((pow_dvd_pow M_pow (by decide : 6 ≤ 7)).trans (dvd_mul_left _ _)).trans (dvd_mul_right _ _)
    have h6_prod : M_pow ^ 6 ∣ f0 * M_sqf ^ 7 * QgT ^ 2 * U4_0 := by
      simpa [sub_add_cancel] using dvd_add (h6_A4.trans hU4_0') hMpow6_dvd_N0
    have hcop6 : IsCoprime (M_pow ^ 6) (f0 * M_sqf ^ 7 * QgT ^ 2) :=
      ((hcop_Mpow_f0.mul_right hcop_Mpow_Msqf.pow_right).mul_right hcop_Mpow_QgT.pow_right).pow_left
    exact hcop6.dvd_of_dvd_mul_left h6_prod
  have hQb2_dvd_wdiff : QbT ^ 2 ∣ fourPowComp (w0 + Q_fr * v) - fourPowComp w0 :=
    comp_X_sq_sq_dvd_fourPowComp_sub hQ_dvd
  have hA4_dvd_fdiff_U40 : A4 ∣ (f_w - f0) * U4_0 := by
    have hfdiff : f_w - f0 = M * (fourPowComp (w0 + Q_fr * v) - fourPowComp w0) := by
      simp only [f_w, f0]; ring
    have hMpow_Qb2 : M_pow * QbT ^ 2 ∣ f_w - f0 := by
      rw [hfdiff]; exact mul_dvd_mul hMpow_dvd_M hQb2_dvd_wdiff
    have h7 : M_pow ^ 7 * QbT ^ 2 ∣ (f_w - f0) * U4_0 := by
      have hmul := mul_dvd_mul hMpow_Qb2 hMpow6_dvd_U40
      rwa [show M_pow * QbT ^ 2 * M_pow ^ 6 = M_pow ^ 7 * QbT ^ 2 by ring] at hmul
    obtain ⟨q, hq⟩ := h7
    refine ⟨C ((c ^ 2)⁻¹) * q, ?_⟩
    rw [hq, show A4 = C (c ^ 2) * M_pow ^ 7 * QbT ^ 2 from rfl]
    have hc2 : C (c ^ 2) * C ((c ^ 2)⁻¹) = 1 := by
      rw [← map_mul, mul_inv_cancel₀ (pow_ne_zero 2 hc), map_one]
    linear_combination (M_pow ^ 7 * QbT ^ 2 * q) * hc2.symm
  have hMpow3_dvd_N4diff : M_pow ^ 3 ∣ Polynomial.hasseDeriv 4 Ftw - Polynomial.hasseDeriv 4 Ft0 := by
    have hFdiff : Ftw - Ft0 = M ^ 4 * (fourPowComp (w0 + Q_fr * v) - fourPowComp w0) := by
      simp only [Ftw, Ft0, f_w, f0]; ring
    rw [← map_sub, hFdiff, Polynomial.hasseDeriv_mul]
    apply hMpow_pow_dvd 3
    intro P hP
    set e := (normalizedFactors M).count P
    have he2 : 2 ≤ e := (Finset.mem_filter.mp hP).2
    have hPe_M : P ^ e ∣ M := hPe_dvd_M P hP
    have hP4e_M4 : P ^ (4 * e) ∣ M ^ 4 := by
      rw [mul_comm 4 e, pow_mul]; exact pow_dvd_pow_of_dvd hPe_M 4
    have hP4_wdiff : P ^ 4 ∣ fourPowComp (w0 + Q_fr * v) - fourPowComp w0 :=
      (show P ^ 4 ∣ QbT ^ 2 by
        rw [show 4 = 2 * 2 by decide, pow_mul]
        exact pow_dvd_pow_of_dvd (hP2_dvd P (hs2_pr P hP) (hP_dvd_Mpow P hP)) 2).trans hQb2_dvd_wdiff
    refine Finset.dvd_sum fun p hp ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have hmul : P ^ ((4 * e - p.1) + (4 - p.2)) ∣
        Polynomial.hasseDeriv p.1 (M ^ 4) *
          Polynomial.hasseDeriv p.2 (fourPowComp (w0 + Q_fr * v) - fourPowComp w0) := by
      rw [pow_add]
      exact mul_dvd_mul (pow_sub_dvd_hasseDeriv_of_pow_dvd hP4e_M4 p.1)
        (pow_sub_dvd_hasseDeriv_of_pow_dvd hP4_wdiff p.2)
    exact (pow_dvd_pow P (by omega : 3 * e ≤ (4 * e - p.1) + (4 - p.2))).trans hmul
  have hA4_dvd_Ndiff : A4 ∣ Nw - N0 := by
    have hNdiff : Nw - N0 = Polynomial.X ^ 3 * N1 ^ 2 *
        (Polynomial.hasseDeriv 4 Ftw - Polynomial.hasseDeriv 4 Ft0) := by simp only [Nw, N0]; ring
    rw [hNdiff]
    have hN1sq : C (c ^ 2) * M_pow ^ 4 * QbT ^ 2 ∣ N1 ^ 2 := by
      rw [show N1 = M ^ 2 * (C c * QgT * QbT) from by
        rw [show N1 = Polynomial.hasseDeriv 1 (r * M ^ 3) from rfl, hasseDeriv_one_mul_cube, hQT2_eq]]
      refine ⟨M_sqf ^ 4 * QgT ^ 2, ?_⟩
      rw [(sqfPart_mul_powPart hM).symm, map_pow]; ring
    have hmul := mul_dvd_mul hN1sq hMpow3_dvd_N4diff
    rw [show C (c ^ 2) * M_pow ^ 4 * QbT ^ 2 * M_pow ^ 3 = A4 by simp only [A4]; ring] at hmul
    exact hmul.trans (by rw [mul_assoc]; exact dvd_mul_left _ _)
  have hcop_fw_M : IsCoprime f_w M :=
    isCoprime_of_dvd_sub hcop_rM ⟨fourPowComp (w0 + Q_fr * v), by simp [f_w]⟩
  have hcop_fw_QbT : IsCoprime f_w QbT := by
    have hQb1 : QbT ∣ f_w - f0 := by
      rw [show f_w - f0 = M * (fourPowComp (w0 + Q_fr * v) - fourPowComp w0) by simp only [f_w, f0]; ring]
      exact ((dvd_pow_self QbT (by decide : 2 ≠ 0)).trans hQb2_dvd_wdiff).trans (dvd_mul_left _ _)
    exact isCoprime_of_dvd_sub hcop0_b hQb1
  have hcop_A4_rhs : IsCoprime A4 (f_w * M_sqf ^ 7 * QgT ^ 2) := by
    have hcop_c : IsCoprime (C (c ^ 2)) (f_w * M_sqf ^ 7 * QgT ^ 2) :=
      (isCoprime_C_right (pow_ne_zero 2 hc) _).symm
    have hcop_Mpow : IsCoprime (M_pow ^ 7) (f_w * M_sqf ^ 7 * QgT ^ 2) :=
      (((isCoprime_of_dvd_right' hcop_fw_M hMpow_dvd_M).symm.mul_right
        hcop_Mpow_Msqf.pow_right).mul_right hcop_Mpow_QgT.pow_right).pow_left
    have hcop_QbT : IsCoprime (QbT ^ 2) (f_w * M_sqf ^ 7 * QgT ^ 2) :=
      ((hcop_fw_QbT.symm.mul_right hcop_sqfM_b.symm.pow_right).mul_right
        (isCoprime_comp_X_sq hcop_gb).symm.pow_right).pow_left
    exact (hcop_c.mul_left hcop_Mpow).mul_left hcop_QbT
  have hA4_dvd_mul : A4 ∣ f_w * M_sqf ^ 7 * QgT ^ 2 * (U4 - U4_0) := by
    have hident : f_w * M_sqf ^ 7 * QgT ^ 2 * (U4 - U4_0) =
        (f_w * M_sqf ^ 7 * QgT ^ 2 * U4 - Nw) - (f0 * M_sqf ^ 7 * QgT ^ 2 * U4_0 - N0) -
          (f_w - f0) * U4_0 * (M_sqf ^ 7 * QgT ^ 2) + (Nw - N0) := by ring
    rw [hident]
    exact dvd_add (dvd_sub (dvd_sub hU4' hU4_0') (dvd_mul_of_dvd_left hA4_dvd_fdiff_U40 _)) hA4_dvd_Ndiff
  exact resInfty_mod_eq U4 U4_0 A4 (hcop_A4_rhs.dvd_of_dvd_mul_left hA4_dvd_mul)

/-- Local copy of `resInfty_Q_good_twisted` (private in `FourPowerFibre`). -/
private lemma resInfty_Q_good_twisted' {F L : Type*} [Field F] [CharP F 2] [Field L] [Algebra F L]
    {r M Q_good Q_bad w U3 : F[X]} {c : F}
    (hc : c ≠ 0)
    (hQT2_eq : M * Polynomial.derivative r + Polynomial.derivative M * r =
      C c * Q_good.comp (Polynomial.X ^ 2) * Q_bad.comp (Polynomial.X ^ 2))
    (hcop_gb : IsCoprime Q_good Q_bad)
    (hcop_gM : IsCoprime (Q_good.comp (Polynomial.X ^ 2)) M)
    {rootsG : Finset L}
    (hsplitG : Q_good.map (algebraMap F L) = ∏ β ∈ rootsG, (Polynomial.X - C β))
    {t₀ u_val γ_val : L → L}
    (ht₀ : ∀ β ∈ rootsG, (t₀ β) ^ 2 = β)
    (hu : ∀ β ∈ rootsG, (u_val β) ^ 2 =
      r.eval₂ (algebraMap F L) (t₀ β) / M.eval₂ (algebraMap F L) (t₀ β))
    (hγ : ∀ β ∈ rootsG, (γ_val β) ^ 2 =
      ((Polynomial.hasseDeriv 2 (r * M ^ 3)).eval₂ (algebraMap F L) (t₀ β)) ^ 3 /
        (((Polynomial.hasseDeriv 3 (r * M ^ 3)).eval₂ (algebraMap F L) (t₀ β)) ^ 2 *
          (M.eval₂ (algebraMap F L) (t₀ β)) ^ 4))
    (hw_ne : ∀ β ∈ rootsG, w.eval₂ (algebraMap F L) β + u_val β ≠ 0)
    (hU3 : (Q_good.comp (Polynomial.X ^ 2)) ^ 2 ∣
      (r + M * fourPowComp w) * M ^ 7 * (C c * Q_bad.comp (Polynomial.X ^ 2)) ^ 2 * U3 -
        Polynomial.X ^ 3 * (Polynomial.hasseDeriv 2 ((r + M * fourPowComp w) * M ^ 3) ^ 3 +
          Polynomial.hasseDeriv 1 ((r + M * fourPowComp w) * M ^ 3) *
            Polynomial.hasseDeriv 2 ((r + M * fourPowComp w) * M ^ 3) *
            Polynomial.hasseDeriv 3 ((r + M * fourPowComp w) * M ^ 3) +
          Polynomial.hasseDeriv 1 ((r + M * fourPowComp w) * M ^ 3) ^ 2 *
            Polynomial.hasseDeriv 4 ((r + M * fourPowComp w) * M ^ 3))) :
    let y_S : L :=
      ∑ β ∈ rootsG,
        t₀ β * ((Polynomial.hasseDeriv 2 (r * M ^ 3)).eval₂ (algebraMap F L) (t₀ β)) ^ 2 /
          ((Polynomial.hasseDeriv 3 (r * M ^ 3)).eval₂ (algebraMap F L) (t₀ β) *
            ((r + M * fourPowComp w) * M ^ 3).eval₂ (algebraMap F L) (t₀ β))
    algebraMap F L (resInfty U3 ((Q_good.comp (Polynomial.X ^ 2)) ^ 2)) =
      (∑ β ∈ rootsG, γ_val β / (w.eval₂ (algebraMap F L) β + u_val β)) ^ 2 + (y_S ^ 2 + y_S) := by
  have : CharP L 2 := charP_two_of_algebra' F
  let ι : F →+* L := algebraMap F L
  set f_w := r + M * fourPowComp w
  set Ftw := f_w * M ^ 3
  set N1 := Polynomial.hasseDeriv 1 (r * M ^ 3)
  set N2 := Polynomial.hasseDeriv 2 (r * M ^ 3)
  set N3 := Polynomial.hasseDeriv 3 (r * M ^ 3)
  set N12 := Polynomial.X ^ 3 * (N2 ^ 3 + N1 * N2 * N3)
  have hN1_eq : N1 = M ^ 2 * (C c * Q_good.comp (Polynomial.X ^ 2) * Q_bad.comp (Polynomial.X ^ 2)) := by
    rw [show N1 = Polynomial.hasseDeriv 1 (r * M ^ 3) from rfl, hasseDeriv_one_mul_cube, hQT2_eq]
  have hU3_main : (Q_good.comp (Polynomial.X ^ 2)) ^ 2 ∣
      f_w * M ^ 7 * (C c * Q_bad.comp (Polynomial.X ^ 2)) ^ 2 * U3 - N12 := by
    have hU3' : (Q_good.comp (Polynomial.X ^ 2)) ^ 2 ∣
        f_w * M ^ 7 * (C c * Q_bad.comp (Polynomial.X ^ 2)) ^ 2 * U3 -
          (N12 + Polynomial.X ^ 3 * N1 ^ 2 * Polynomial.hasseDeriv 4 Ftw) := by
      have heq : Polynomial.X ^ 3 * (N2 ^ 3 + N1 * N2 * N3 + N1 ^ 2 * Polynomial.hasseDeriv 4 Ftw) =
          N12 + Polynomial.X ^ 3 * N1 ^ 2 * Polynomial.hasseDeriv 4 Ftw := by simp only [N12]; ring
      rw [← heq]
      simpa only [f_w, Ftw, N1, N2, N3,
        hasseDeriv_mul_cube_add_fourPowComp r M w (Or.inl rfl),
        hasseDeriv_mul_cube_add_fourPowComp r M w (Or.inr (Or.inl rfl)),
        hasseDeriv_mul_cube_add_fourPowComp r M w (Or.inr (Or.inr rfl))] using hU3
    have hQg2_N12 : (Q_good.comp (Polynomial.X ^ 2)) ^ 2 ∣
        Polynomial.X ^ 3 * N1 ^ 2 * Polynomial.hasseDeriv 4 Ftw := by
      have hd1 : Q_good.comp (Polynomial.X ^ 2) ∣ N1 := by
        rw [hN1_eq]; exact ⟨M ^ 2 * C c * Q_bad.comp (Polynomial.X ^ 2), by ring⟩
      exact ((pow_dvd_pow_of_dvd hd1 2).trans (dvd_mul_left _ _)).trans (dvd_mul_right _ _)
    have hsum := dvd_add hU3' hQg2_N12
    rwa [show f_w * M ^ 7 * (C c * Q_bad.comp (Polynomial.X ^ 2)) ^ 2 * U3 -
        (N12 + Polynomial.X ^ 3 * N1 ^ 2 * Polynomial.hasseDeriv 4 Ftw) +
        Polynomial.X ^ 3 * N1 ^ 2 * Polynomial.hasseDeriv 4 Ftw =
        f_w * M ^ 7 * (C c * Q_bad.comp (Polynomial.X ^ 2)) ^ 2 * U3 - N12 by ring] at hsum
  have hQg_comp_map : (Q_good.comp (Polynomial.X ^ 2)).map ι =
      ∏ β ∈ rootsG, (Polynomial.X - C (t₀ β)) ^ 2 := by
    rw [Polynomial.map_comp, hsplitG, Polynomial.map_pow, Polynomial.map_X, Polynomial.prod_comp]
    refine Finset.prod_congr rfl fun β hβ ↦ ?_
    rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, CharTwo.sub_eq_add,
      CharTwo.sub_eq_add, CharTwo.add_sq, ← map_pow, ht₀ β hβ]
  have hQg2_map : ((Q_good.comp (Polynomial.X ^ 2)) ^ 2).map ι =
      ∏ β ∈ rootsG, (Polynomial.X - C (t₀ β)) ^ 4 := by
    rw [Polynomial.map_pow, hQg_comp_map, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun β _ ↦ by ring
  have ht₀_inj : Set.InjOn t₀ rootsG := fun β₁ hβ₁ β₂ hβ₂ heq ↦ by
    calc β₁ = (t₀ β₁) ^ 2 := (ht₀ β₁ hβ₁).symm
      _ = (t₀ β₂) ^ 2 := by rw [heq]
      _ = β₂ := ht₀ β₂ hβ₂
  have hcop4 : (rootsG : Set L).Pairwise (fun β₁ β₂ ↦
      IsCoprime ((Polynomial.X - C (t₀ β₁)) ^ 4) ((Polynomial.X - C (t₀ β₂)) ^ 4)) :=
    fun β₁ hβ₁ β₂ hβ₂ hne ↦
      (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun h ↦ hne (ht₀_inj hβ₁ hβ₂ h)))).pow_left.pow_right
  have hU_exists : ∀ β ∈ rootsG, ∃ U : L[X],
      (Polynomial.X - C (t₀ β)) ^ 4 ∣
        (∏ γ ∈ rootsG.erase β, (Polynomial.X - C (t₀ γ)) ^ 4) * U - U3.map ι := by
    intro β hβ
    have hcop_β : IsCoprime ((Polynomial.X - C (t₀ β)) ^ 4)
        (∏ γ ∈ rootsG.erase β, (Polynomial.X - C (t₀ γ)) ^ 4) :=
      IsCoprime.prod_right fun γ hγ ↦
        hcop4 hβ (Finset.mem_of_mem_erase hγ) (Finset.ne_of_mem_erase hγ).symm
    obtain ⟨a, b, hab⟩ := hcop_β
    exact ⟨b * U3.map ι, -(a * U3.map ι), by have hmul := congrArg (· * U3.map ι) hab; linear_combination hmul⟩
  let U : L → L[X] := fun β ↦ if hβ : β ∈ rootsG then (hU_exists β hβ).choose else 0
  have hU_spec : ∀ β ∈ rootsG,
      (Polynomial.X - C (t₀ β)) ^ 4 ∣
        (∏ γ ∈ rootsG.erase β, (Polynomial.X - C (t₀ γ)) ^ 4) * U β - U3.map ι :=
    fun β hβ ↦ by simpa only [U, hβ, ↓reduceDIte] using (hU_exists β hβ).choose_spec
  have hpf : algebraMap F L (resInfty U3 ((Q_good.comp (Polynomial.X ^ 2)) ^ 2)) =
      ∑ β ∈ rootsG, resInfty (U β) ((Polynomial.X - C (t₀ β)) ^ 4) := by
    rw [← resInfty_map ι, hQg2_map]
    exact resInfty_partial_fraction_finset rootsG (fun β ↦ (Polynomial.X - C (t₀ β)) ^ 4) U (U3.map ι)
      (fun β _ ↦ ((Polynomial.monic_X_sub_C (t₀ β)).pow 4).ne_zero) hcop4 hU_spec
  have hterm : ∀ β ∈ rootsG,
      resInfty (U β) ((Polynomial.X - C (t₀ β)) ^ 4) =
        (γ_val β / (w.eval₂ ι β + u_val β)) ^ 2 +
          ((t₀ β * (N2.eval₂ ι (t₀ β)) ^ 2 / (N3.eval₂ ι (t₀ β) * Ftw.eval₂ ι (t₀ β))) ^ 2 +
            t₀ β * (N2.eval₂ ι (t₀ β)) ^ 2 / (N3.eval₂ ι (t₀ β) * Ftw.eval₂ ι (t₀ β))) := by
    intro β hβ
    set P : L[X] := Ftw.map ι
    set S_er : L[X] := ∏ γ ∈ rootsG.erase β, (Polynomial.X - C (t₀ γ)) ^ 2
    set Q : L[X] := (M ^ 2 * C c * Q_bad.comp (Polynomial.X ^ 2)).map ι * S_er
    have hP1 : Polynomial.hasseDeriv 1 P = (Polynomial.X - C (t₀ β)) ^ 2 * Q := by
      have h1 : Polynomial.hasseDeriv 1 Ftw =
          M ^ 2 * C c * Q_bad.comp (Polynomial.X ^ 2) * Q_good.comp (Polynomial.X ^ 2) := by
        rw [hasseDeriv_mul_cube_add_fourPowComp r M w (Or.inl rfl),
          show Polynomial.hasseDeriv 1 (r * M ^ 3) = N1 from rfl, hN1_eq]; ring
      rw [show P = Ftw.map ι from rfl, Polynomial.hasseDeriv_map, h1, Polynomial.map_mul,
        hQg_comp_map, ← Finset.mul_prod_erase rootsG (fun γ ↦ (Polynomial.X - C (t₀ γ)) ^ 2) hβ]
      simp only [Q]; ring
    have hM_ne : M.eval₂ ι (t₀ β) ≠ 0 := by
      obtain ⟨a, b, hab⟩ := hcop_gM
      have hQg0 : (Q_good.comp (Polynomial.X ^ 2)).eval₂ ι (t₀ β) = 0 := by
        rw [← Polynomial.eval_map, hQg_comp_map, Polynomial.eval_prod]
        exact Finset.prod_eq_zero hβ (by simp)
      have hev := congrArg (Polynomial.eval₂ ι (t₀ β)) hab
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_one, hQg0,
        mul_zero, zero_add] at hev
      intro hM0; rw [hM0, mul_zero] at hev; exact zero_ne_one hev
    have hP_eval : P.eval (t₀ β) = (M.eval₂ ι (t₀ β)) ^ 4 * (w.eval₂ ι β + u_val β) ^ 2 := by
      rw [show P = Ftw.map ι from rfl, Polynomial.eval_map, show Ftw = f_w * M ^ 3 from rfl,
        Polynomial.eval₂_mul, Polynomial.eval₂_pow, show f_w = r + M * fourPowComp w from rfl,
        Polynomial.eval₂_add, Polynomial.eval₂_mul, eval₂_fourPowComp, ht₀ β hβ, CharTwo.add_sq,
        hu β hβ]
      dsimp only [ι] at hM_ne ⊢; field_simp [hM_ne]; ring
    have hP0 : P.eval (t₀ β) ≠ 0 := by
      rw [hP_eval]; exact mul_ne_zero (pow_ne_zero 4 hM_ne) (pow_ne_zero 2 (hw_ne β hβ))
    have hP3 : (Polynomial.hasseDeriv 3 P).eval (t₀ β) ≠ 0 := by
      rw [show Polynomial.hasseDeriv 3 P = N3.map ι from by
        rw [show P = Ftw.map ι from rfl, Polynomial.hasseDeriv_map,
          hasseDeriv_mul_cube_add_fourPowComp r M w (Or.inr (Or.inr rfl))], Polynomial.eval_map]
      have hQT2_comp : M * Polynomial.derivative r + Polynomial.derivative M * r =
          (C c * Q_good * Q_bad).comp (Polynomial.X ^ 2) := by
        rw [hQT2_eq, Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.C_comp]
      have hQg0 : (Q_good.map ι).eval β = 0 := by
        rw [hsplitG, Polynomial.eval_prod]; exact Finset.prod_eq_zero hβ (by simp)
      have hQT2_0 : (M * Polynomial.derivative r + Polynomial.derivative M * r).eval₂ ι (t₀ β) = 0 := by
        have hQg0' : Q_good.eval₂ ι β = 0 := by rwa [← Polynomial.eval_map]
        rw [hQT2_comp, Polynomial.eval₂_comp, Polynomial.eval₂_pow, Polynomial.eval₂_X, ht₀ β hβ,
          Polynomial.eval₂_mul, Polynomial.eval₂_mul, hQg0', mul_zero, zero_mul]
      have hN3_ev : N3.eval₂ ι (t₀ β) =
          (M.eval₂ ι (t₀ β)) ^ 2 * (ι c * (Polynomial.derivative (Q_good.map ι)).eval β * Q_bad.eval₂ ι β) := by
        rw [show N3 = Polynomial.hasseDeriv 3 (r * M ^ 3) from rfl, hasseDeriv_three_mul_cube r M,
          Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
          hQT2_0, mul_zero, add_zero, hQT2_comp, hasseDeriv_two_comp_X_sq, Polynomial.eval₂_comp]
        simp only [Polynomial.eval₂_pow, Polynomial.eval₂_X, ht₀ β hβ]
        congr 1
        rw [← Polynomial.eval_map, ← Polynomial.derivative_map, Polynomial.map_mul,
          Polynomial.map_mul, Polynomial.map_C]
        simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hQg0, mul_zero, add_zero,
          Polynomial.eval_map]
      have hG_deriv_ne : (Polynomial.derivative (Q_good.map ι)).eval β ≠ 0 := by
        rw [hsplitG, Polynomial.derivative_prod_finset, Polynomial.eval_finsetSum, Finset.sum_eq_single β]
        · simp only [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
            sub_zero, mul_one, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C]
          rw [Finset.prod_ne_zero_iff]
          intro γ hγ; exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hγ).symm
        · intro γ _ hγβ
          rw [Polynomial.eval_mul, Polynomial.eval_prod,
            Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hγβ.symm, hβ⟩) (by simp), zero_mul]
        · intro hnot; exact absurd hβ hnot
      have hQb_ne : Q_bad.eval₂ ι β ≠ 0 := by
        obtain ⟨a, b, hab⟩ := hcop_gb
        have hev := congrArg (Polynomial.eval₂ ι β) hab
        have hQg0' : Q_good.eval₂ ι β = 0 := by rwa [← Polynomial.eval_map]
        simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_one, hQg0',
          mul_zero, zero_add] at hev
        intro h0; rw [h0, mul_zero] at hev; exact zero_ne_one hev
      rw [hN3_ev]
      exact mul_ne_zero (pow_ne_zero 2 hM_ne)
        (mul_ne_zero (mul_ne_zero ((map_ne_zero ι).mpr hc) hG_deriv_ne) hQb_ne)
    have hU_local : (Polynomial.X - C (t₀ β)) ^ 4 ∣
        P * Q ^ 2 * U β - Polynomial.X ^ 3 * (Polynomial.hasseDeriv 2 P ^ 3 +
          Polynomial.hasseDeriv 1 P * Polynomial.hasseDeriv 2 P * Polynomial.hasseDeriv 3 P) := by
      have hN12_eq : Polynomial.X ^ 3 * (Polynomial.hasseDeriv 2 P ^ 3 +
          Polynomial.hasseDeriv 1 P * Polynomial.hasseDeriv 2 P * Polynomial.hasseDeriv 3 P) =
          N12.map ι := by
        simp only [P, Polynomial.hasseDeriv_map]
        rw [show Ftw = (r + M * fourPowComp w) * M ^ 3 from rfl,
          hasseDeriv_mul_cube_add_fourPowComp r M w (Or.inl rfl),
          hasseDeriv_mul_cube_add_fourPowComp r M w (Or.inr (Or.inl rfl)),
          hasseDeriv_mul_cube_add_fourPowComp r M w (Or.inr (Or.inr rfl))]
        simp only [N12, N1, N2, N3, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow,
          Polynomial.map_X]
      rw [hN12_eq]
      have hU3_map : ((Q_good.comp (Polynomial.X ^ 2)) ^ 2).map ι ∣
          (f_w * M ^ 7 * (C c * Q_bad.comp (Polynomial.X ^ 2)) ^ 2).map ι * U3.map ι - N12.map ι := by
        simpa only [Polynomial.map_sub, Polynomial.map_mul] using Polynomial.map_dvd ι hU3_main
      have h1 : (Polynomial.X - C (t₀ β)) ^ 4 ∣
          (f_w * M ^ 7 * (C c * Q_bad.comp (Polynomial.X ^ 2)) ^ 2).map ι * U3.map ι - N12.map ι :=
        (hQg2_map ▸ Finset.dvd_prod_of_mem _ hβ).trans hU3_map
      have hPQ2_eq : P * Q ^ 2 =
          (f_w * M ^ 7 * (C c * Q_bad.comp (Polynomial.X ^ 2)) ^ 2).map ι *
            ∏ γ ∈ rootsG.erase β, (Polynomial.X - C (t₀ γ)) ^ 4 := by
        have hS_er2 : S_er ^ 2 = ∏ γ ∈ rootsG.erase β, (Polynomial.X - C (t₀ γ)) ^ 4 := by
          rw [show S_er = ∏ γ ∈ rootsG.erase β, (Polynomial.X - C (t₀ γ)) ^ 2 from rfl, ← Finset.prod_pow]
          exact Finset.prod_congr rfl fun γ _ ↦ by ring
        simp only [P, Ftw, Q, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C]
        rw [mul_pow, hS_er2]; ring
      have h2 : (Polynomial.X - C (t₀ β)) ^ 4 ∣
          (f_w * M ^ 7 * (C c * Q_bad.comp (Polynomial.X ^ 2)) ^ 2).map ι *
            ((∏ γ ∈ rootsG.erase β, (Polynomial.X - C (t₀ γ)) ^ 4) * U β - U3.map ι) :=
        dvd_mul_of_dvd_right (hU_spec β hβ) _
      rw [show P * Q ^ 2 * U β - N12.map ι =
          (f_w * M ^ 7 * (C c * Q_bad.comp (Polynomial.X ^ 2)) ^ 2).map ι *
            ((∏ γ ∈ rootsG.erase β, (Polynomial.X - C (t₀ γ)) ^ 4) * U β - U3.map ι) +
            ((f_w * M ^ 7 * (C c * Q_bad.comp (Polynomial.X ^ 2)) ^ 2).map ι * U3.map ι - N12.map ι)
          by rw [hPQ2_eq]; ring]
      exact dvd_add h2 h1
    rw [resInfty_local_pole_order_4 hP1 hP0 hP3 hU_local]
    have hP2_ev : (Polynomial.hasseDeriv 2 P).eval (t₀ β) = N2.eval₂ ι (t₀ β) := by
      rw [show P = Ftw.map ι from rfl, Polynomial.hasseDeriv_map,
        hasseDeriv_mul_cube_add_fourPowComp r M w (Or.inr (Or.inl rfl)), Polynomial.eval_map]
    have hP3_ev : (Polynomial.hasseDeriv 3 P).eval (t₀ β) = N3.eval₂ ι (t₀ β) := by
      rw [show P = Ftw.map ι from rfl, Polynomial.hasseDeriv_map,
        hasseDeriv_mul_cube_add_fourPowComp r M w (Or.inr (Or.inr rfl)), Polynomial.eval_map]
    have hP0_ev : P.eval (t₀ β) = Ftw.eval₂ ι (t₀ β) := by rw [show P = Ftw.map ι from rfl, Polynomial.eval_map]
    rw [hP2_ev, hP3_ev, hP0_ev]
    congr 1; rw [← hP0_ev, hP_eval, div_pow, hγ β hβ, div_div, mul_assoc]
  rw [hpf, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← CharTwo.sum_sq, ← CharTwo.sum_sq]

/-- Local copy of `resInfty_f_add_Msqf_twisted` (private in `FourPowerFibre`). -/
private lemma resInfty_f_add_Msqf_twisted' {F L : Type*} [Field F] [PerfectField F] [CharP F 2]
    [Field L] [Algebra F L] [IsAlgClosed L]
    {r M Q_bad Q_fr w0 v U1 U2 : F[X]}
    (hM : M.Monic) (hcop_rM : IsCoprime r M)
    (hP2_dvd : ∀ P ∈ primes F, P ∣ powPart M → P ^ 2 ∣ Q_bad.comp (Polynomial.X ^ 2))
    (hQ_dvd : Q_bad ∣ Q_fr)
    {f_w : F[X]} (hf_eq : f_w = r + M * fourPowComp (w0 + Q_fr * v))
    (hfw_mon : f_w.Monic) (hfw_sep : f_w.Separable)
    {α : Fin f_w.natDegree → L}
    (hsplit_f : f_w.map (algebraMap F L) = ∏ i : Fin f_w.natDegree, (Polynomial.X - C (α i)))
    {γ_odd : Fin (oddMultPart M).natDegree → L}
    (hsplit_Modd : (oddMultPart M).map (algebraMap F L) =
      ∏ j : Fin (oddMultPart M).natDegree, (Polynomial.X - C (γ_odd j)))
    (hU1 : f_w ∣ M ^ 3 * (Polynomial.hasseDeriv 1 (f_w * M ^ 3)) ^ 2 * U1 -
      Polynomial.X ^ 3 * (Polynomial.hasseDeriv 2 (f_w * M ^ 3) ^ 3 +
        Polynomial.hasseDeriv 1 (f_w * M ^ 3) * Polynomial.hasseDeriv 2 (f_w * M ^ 3) *
          Polynomial.hasseDeriv 3 (f_w * M ^ 3) +
        Polynomial.hasseDeriv 1 (f_w * M ^ 3) ^ 2 * Polynomial.hasseDeriv 4 (f_w * M ^ 3)))
    (hU2 : (sqfPart M) ^ 7 ∣
      f_w * (powPart M) ^ 7 *
        (M * Polynomial.derivative f_w + Polynomial.derivative M * f_w) ^ 2 * U2 -
      Polynomial.X ^ 3 * (Polynomial.hasseDeriv 2 (f_w * M ^ 3) ^ 3 +
        Polynomial.hasseDeriv 1 (f_w * M ^ 3) * Polynomial.hasseDeriv 2 (f_w * M ^ 3) *
          Polynomial.hasseDeriv 3 (f_w * M ^ 3) +
        Polynomial.hasseDeriv 1 (f_w * M ^ 3) ^ 2 * Polynomial.hasseDeriv 4 (f_w * M ^ 3))) :
    let ι := algebraMap F L
    let rootsMsqf := ((sqfPart M).map ι).roots.toFinset
    let rootsModd := ((oddMultPart M).map ι).roots.toFinset
    let rootsMpowOdd := ((powOddMultPart M).map ι).roots.toFinset
    let f0 := r + M * fourPowComp w0
    let C_1 : L :=
      ((Nat.choose f_w.natDegree 2 + f_w.natDegree * rootsModd.card : ℕ) : L) +
        delta2Roots γ_odd +
        (∑ γ ∈ rootsMsqf, ∑ γ' ∈ rootsModd.erase γ, γ ^ 3 / (γ + γ') ^ 3) +
        (∑ γ ∈ rootsMpowOdd, γ ^ 3 * hasseP3 (f0.map ι) γ)
    let y_M : L :=
      ∑ γ ∈ rootsMsqf,
        γ * ((Polynomial.hasseDeriv 1 f_w).eval₂ ι γ / f_w.eval₂ ι γ +
          (Polynomial.hasseDeriv 2 M).eval₂ ι γ / (Polynomial.hasseDeriv 1 M).eval₂ ι γ)
    algebraMap F L (resInfty U1 f_w + resInfty U2 ((sqfPart M) ^ 7)) =
      delta2Roots (Fin.append α γ_odd) + C_1 + (y_M ^ 2 + y_M) := by
  have : CharP L 2 := charP_two_of_algebra' F
  have h2L : (2 : L) = 0 := CharTwo.two_eq_zero
  let ι : F →+* L := algebraMap F L
  let M_sqf := sqfPart M
  let M_pow := powPart M
  let M_odd := oddMultPart M
  let M_half := halfPowPart M
  let M_powOdd := powOddMultPart M
  set Ftw := f_w * M ^ 3
  set N1 := Polynomial.hasseDeriv 1 Ftw
  set N2 := Polynomial.hasseDeriv 2 Ftw
  set N3 := Polynomial.hasseDeriv 3 Ftw
  set N4 := Polynomial.hasseDeriv 4 Ftw
  set N := Polynomial.X ^ 3 * (N2 ^ 3 + N1 * N2 * N3 + N1 ^ 2 * N4)
  obtain ⟨hModd_mon, hModd_sqf, _, hM_odd_half, hMpowOdd_mon, hMpowOdd_sqf, hM_split_odd,
    hcop_sqf_powOdd, hMpowOdd_dvd⟩ := oddMultPart_props hM
  set rootsMsqf := (M_sqf.map ι).roots.toFinset
  set rootsModd := (M_odd.map ι).roots.toFinset
  set rootsMpowOdd := (M_powOdd.map ι).roots.toFinset
  have hsplit_Msqf := monic_squarefree_splits_finset (L := L) (sqfPart_monic M) (sqfPart_squarefree M)
  have hsplit_Modd_fs := monic_squarefree_splits_finset (L := L) hModd_mon hModd_sqf
  have hsplit_MpowOdd_fs := monic_squarefree_splits_finset (L := L) hMpowOdd_mon hMpowOdd_sqf
  have hinj_α : Function.Injective α := injective_roots_of_separable hfw_sep hsplit_f
  have hModd_sep : M_odd.Separable := PerfectField.separable_iff_squarefree.mpr hModd_sqf
  have hinj_γ : Function.Injective γ_odd := injective_roots_of_separable hModd_sep hsplit_Modd
  have hroots_disj : Disjoint rootsMsqf rootsMpowOdd := by
    rw [Finset.disjoint_left]; intro γ h1 h2
    have hev1 : M_sqf.eval₂ ι γ = 0 := by
      rw [← Polynomial.eval_map, hsplit_Msqf.1, Polynomial.eval_prod]; exact Finset.prod_eq_zero h1 (by simp)
    have hev2 : M_powOdd.eval₂ ι γ = 0 := by
      rw [← Polynomial.eval_map, hsplit_MpowOdd_fs.1, Polynomial.eval_prod]; exact Finset.prod_eq_zero h2 (by simp)
    obtain ⟨a, b, hab⟩ := hcop_sqf_powOdd
    have hev := congrArg (Polynomial.eval₂ ι γ) hab
    dsimp only [M_sqf, M_powOdd] at hev1 hev2; simp [hev1, hev2] at hev
  have hroots_union : rootsModd = rootsMsqf ∪ rootsMpowOdd := by
    ext γ
    simp only [rootsModd, rootsMsqf, rootsMpowOdd, M_odd, M_sqf, M_powOdd, Finset.mem_union,
      Multiset.mem_toFinset, Polynomial.mem_roots (hModd_mon.map ι).ne_zero,
      Polynomial.mem_roots ((sqfPart_monic M).map ι).ne_zero,
      Polynomial.mem_roots (hMpowOdd_mon.map ι).ne_zero, Polynomial.IsRoot, Polynomial.eval_map]
    rw [← hM_split_odd, Polynomial.eval₂_mul, mul_eq_zero]
  have hroots_img : rootsModd = Finset.univ.image γ_odd := by
    ext γ
    change γ ∈ (M_odd.map ι).roots.toFinset ↔ γ ∈ Finset.univ.image γ_odd
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (hModd_mon.map ι).ne_zero, Polynomial.IsRoot,
      hsplit_Modd, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
    simp only [Finset.mem_univ, true_and, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero, Finset.mem_image]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, hj.symm⟩, fun ⟨j, hj⟩ ↦ ⟨j, hj.symm⟩⟩
  have hcop_fw_M : IsCoprime f_w M :=
    isCoprime_of_dvd_sub hcop_rM ⟨fourPowComp (w0 + Q_fr * v), by simp [hf_eq]⟩
  have hα_ne_γ : ∀ (i : Fin f_w.natDegree), ∀ γ ∈ rootsModd, α i ≠ γ := by
    intro i γ hγ heq; subst heq
    have hf0 : f_w.eval₂ ι (α i) = 0 := by
      rw [← Polynomial.eval_map, hsplit_f, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    have hM0 : M.eval₂ ι (α i) = 0 := by
      have hModd0 : M_odd.eval₂ ι (α i) = 0 := by
        rw [← Polynomial.eval_map, hsplit_Modd_fs.1, Polynomial.eval_prod]
        exact Finset.prod_eq_zero hγ (by simp)
      rw [← hM_odd_half, Polynomial.eval₂_mul, hModd0, zero_mul]
    obtain ⟨a, b, hab⟩ := hcop_fw_M
    have hev := congrArg (Polynomial.eval₂ ι (α i)) hab; simp [hf0, hM0] at hev
  -- Part A: `ι (resInfty U1 f_w)`.
  have hPartA : ι (resInfty U1 f_w) =
      ((Nat.choose f_w.natDegree 2 : ℕ) : L) + delta2Roots α +
        ∑ i : Fin f_w.natDegree, ∑ γ ∈ rootsModd, (α i) ^ 3 / (α i + γ) ^ 3 := by
    rw [resInfty_eq_sum_roots hfw_mon hfw_sep hsplit_f U1]
    have htermA : ∀ i : Fin f_w.natDegree,
        U1.eval₂ ι (α i) / (Polynomial.derivative f_w).eval₂ ι (α i) =
          (α i) ^ 3 * (∑ j ∈ Finset.univ.erase i, (α i + α j)⁻¹ ^ 3) +
            ∑ γ ∈ rootsModd, (α i) ^ 3 / (α i + γ) ^ 3 := by
      intro i
      have hf_root : f_w.eval₂ ι (α i) = 0 := by
        rw [← Polynomial.eval_map, hsplit_f, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
      have hM_ne : M.eval₂ ι (α i) ≠ 0 := by
        obtain ⟨a, b, hab⟩ := hcop_fw_M
        have hev := congrArg (Polynomial.eval₂ ι (α i)) hab
        simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_one, hf_root,
          mul_zero, zero_add] at hev
        intro h0; rw [h0, mul_zero] at hev; exact zero_ne_one hev
      have hfd_ne : (Polynomial.derivative f_w).eval₂ ι (α i) ≠ 0 := by
        obtain ⟨a, b, hab⟩ := hfw_sep
        have hev := congrArg (Polynomial.eval₂ ι (α i)) hab
        simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_one, hf_root,
          mul_zero, zero_add] at hev
        intro h0; rw [h0, mul_zero] at hev; exact zero_ne_one hev
      have hN1_ev : N1.eval₂ ι (α i) = (Polynomial.derivative f_w).eval₂ ι (α i) * (M.eval₂ ι (α i)) ^ 3 := by
        rw [show N1 = Polynomial.hasseDeriv 1 (f_w * M ^ 3) from rfl, Polynomial.hasseDeriv_one,
          Polynomial.derivative_mul]; simp [hf_root, Polynomial.eval₂_pow]
      have hU1_ev : (M.eval₂ ι (α i)) ^ 3 * (N1.eval₂ ι (α i)) ^ 2 * U1.eval₂ ι (α i) = N.eval₂ ι (α i) := by
        obtain ⟨k, hk⟩ := hU1
        have hev := congrArg (Polynomial.eval₂ ι (α i)) hk
        simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow, hf_root, zero_mul] at hev
        exact sub_eq_zero.mp hev
      have hratio : U1.eval₂ ι (α i) / (Polynomial.derivative f_w).eval₂ ι (α i) =
          N.eval₂ ι (α i) / (N1.eval₂ ι (α i)) ^ 3 := by
        have hN1_ne : N1.eval₂ ι (α i) ≠ 0 := by rw [hN1_ev]; exact mul_ne_zero hfd_ne (pow_ne_zero 3 hM_ne)
        rw [← hU1_ev]; field_simp [hfd_ne, hN1_ne, hM_ne]; rw [hN1_ev]; ring
      rw [hratio]
      set H_i : L[X] := (∏ j ∈ Finset.univ.erase i, (Polynomial.X - C (α j))) * (M.map ι) ^ 3
      have hFt_eq : Ftw.map ι = (Polynomial.X - C (α i)) * H_i := by
        rw [show Ftw = f_w * M ^ 3 from rfl, Polynomial.map_mul, Polynomial.map_pow, hsplit_f,
          ← Finset.mul_prod_erase Finset.univ (fun j ↦ Polynomial.X - C (α j)) (Finset.mem_univ i)]
        simp only [H_i]; ring
      have hHi_ne : H_i.eval (α i) ≠ 0 := by
        rw [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_map]
        refine mul_ne_zero ?_ (pow_ne_zero 3 hM_ne)
        rw [Finset.prod_ne_zero_iff]; intro j hj
        simp [sub_ne_zero.mpr (fun h ↦ (Finset.ne_of_mem_erase hj).symm (hinj_α h))]
      have hNev : N.eval₂ ι (α i) / (N1.eval₂ ι (α i)) ^ 3 = (α i) ^ 3 * hasseP3 H_i (α i) := by
        have h := eval_N_div_N1_cube_at_simple_root hHi_ne; rw [← hFt_eq] at h
        simpa only [N, N1, N2, N3, N4, ← Polynomial.eval_map, Polynomial.map_mul, Polynomial.map_add,
          Polynomial.map_pow, Polynomial.map_X, ← Polynomial.hasseDeriv_map] using h
      rw [hNev]
      have hprod_ne : (∏ j ∈ Finset.univ.erase i, (Polynomial.X - C (α j))).eval (α i) ≠ 0 := by
        rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]; intro j hj
        simp [sub_ne_zero.mpr (fun h ↦ (Finset.ne_of_mem_erase hj).symm (hinj_α h))]
      have hM_map_ne : (M.map ι).eval (α i) ≠ 0 := by rwa [Polynomial.eval_map]
      have hM3_ne : ((M.map ι) ^ 3).eval (α i) ≠ 0 := by
        simpa [Polynomial.eval_pow] using pow_ne_zero 3 hM_map_ne
      have hModd_ne : (M_odd.map ι).eval (α i) ≠ 0 := fun h0 ↦ hM_map_ne (by
        rw [← hM_odd_half, Polynomial.map_mul, Polynomial.eval_mul, h0, zero_mul])
      have hMhalf_ne : (M_half.map ι).eval (α i) ≠ 0 := fun h0 ↦ hM_map_ne (by
        rw [← hM_odd_half, Polynomial.map_mul, Polynomial.map_pow, Polynomial.eval_mul,
          Polynomial.eval_pow, h0, zero_pow (by decide : 2 ≠ 0), mul_zero])
      have hP3_M : hasseP3 (M.map ι) (α i) = ∑ γ ∈ rootsModd, (α i + γ)⁻¹ ^ 3 := by
        rw [← hM_odd_half, Polynomial.map_mul, Polynomial.map_pow,
          hasseP3_mul hModd_ne (by simpa [Polynomial.eval_pow] using pow_ne_zero 2 hMhalf_ne),
          hasseP3_sq hMhalf_ne, add_zero, hsplit_Modd_fs.1]
        exact hasseP3_prod_X_sub_C rootsModd (fun γ ↦ γ) (fun γ hγ ↦ hα_ne_γ i γ hγ)
      rw [show H_i = (∏ j ∈ Finset.univ.erase i, (Polynomial.X - C (α j))) * (M.map ι) ^ 3 from rfl,
        hasseP3_mul hprod_ne hM3_ne, hasseP3_cube hM_map_ne, hP3_M,
        hasseP3_prod_X_sub_C (Finset.univ.erase i) α
          (fun j hj h ↦ (Finset.ne_of_mem_erase hj).symm (hinj_α h)), mul_add]
      congr 1; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun γ _ ↦ by rw [inv_pow, div_eq_mul_inv]
    rw [Finset.sum_congr rfl (fun i _ ↦ htermA i), Finset.sum_add_distrib]; congr 1
    let n := f_w.natDegree
    have h1 : (∑ i : Fin n, (α i) ^ 3 * ∑ j ∈ Finset.univ.erase i, ((α i + α j)⁻¹) ^ 3) =
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2),
          (α p.1) ^ 3 / (α p.1 + α p.2) ^ 3 := by
      calc (∑ i : Fin n, (α i) ^ 3 * ∑ j ∈ Finset.univ.erase i, ((α i + α j)⁻¹) ^ 3)
          = ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (α i) ^ 3 / (α i + α j) ^ 3 :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [inv_pow, div_eq_mul_inv]
        _ = ∑ p ∈ Finset.univ.sigma (fun i : Fin n ↦ Finset.univ.erase i),
              (α p.1) ^ 3 / (α p.1 + α p.2) ^ 3 := by rw [Finset.sum_sigma]
        _ = ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2),
              (α p.1) ^ 3 / (α p.1 + α p.2) ^ 3 := by
            refine Finset.sum_bij (fun p _ ↦ (p.1, p.2)) ?_ ?_ ?_ ?_
            · intro p hp; simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and] at hp
              simp [hp.1.symm]
            · rintro ⟨_, _⟩ _ ⟨_, _⟩ _ h; cases h; rfl
            · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
              exact ⟨⟨p.1, p.2⟩, by simp [hp.symm], rfl⟩
            · intro _ _; rfl
    set pairsLT := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)
    have hsplit_ne : Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2) =
        pairsLT ∪ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 < p.1) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, pairsLT]
      exact ne_iff_lt_or_gt
    have hdisj_ne : Disjoint pairsLT (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 < p.1)) := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      exact lt_asymm (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2
    have hswap : (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 < p.1),
          (α p.1) ^ 3 / (α p.1 + α p.2) ^ 3) =
        ∑ p ∈ pairsLT, (α p.2) ^ 3 / (α p.1 + α p.2) ^ 3 := by
      refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) (fun p hp ↦ by simpa [pairsLT] using hp)
        (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl) (fun p hp ↦ ⟨(p.2, p.1), by simpa [pairsLT] using hp, rfl⟩)
        (fun p _ ↦ by rw [add_comm (α p.1)])
    have hcard_pairs : pairsLT.card = Nat.choose n 2 := by
      have hfin : (Finset.univ : Finset (Fin n)).card = n := by simp
      conv_rhs => rw [← hfin, ← Finset.card_powersetCard 2 (Finset.univ : Finset (Fin n))]
      refine Finset.card_bij (fun p _ ↦ ({p.1, p.2} : Finset (Fin n))) ?_ ?_ ?_
      · intro p hp
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair (Finset.mem_filter.mp hp).2.ne⟩
      · intro p hp q hq heq
        have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
        have hq_lt : q.1 < q.2 := (Finset.mem_filter.mp hq).2
        have h1 : p.1 ∈ ({q.1, q.2} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self _ _
        have h2 : p.2 ∈ ({q.1, q.2} : Finset (Fin n)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact absurd (h1.trans h2.symm) hp_lt.ne
        · exact Prod.ext h1 h2
        · exact absurd (h1 ▸ h2 ▸ hp_lt) (not_lt_of_gt hq_lt)
        · exact absurd (h1.trans h2.symm) hp_lt.ne
      · intro t ht
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp ht).2
        rcases lt_or_gt_of_ne hab with h | h
        · exact ⟨(a, b), by simp [pairsLT, h], rfl⟩
        · exact ⟨(b, a), by simp [pairsLT, h], by rw [Finset.pair_comm]⟩
    rw [h1, hsplit_ne, Finset.sum_union hdisj_ne, hswap, ← Finset.sum_add_distrib]
    have hpair_id : ∀ p ∈ pairsLT,
        (α p.1) ^ 3 / (α p.1 + α p.2) ^ 3 + (α p.2) ^ 3 / (α p.1 + α p.2) ^ 3 =
          1 + (α p.1 * α p.2) / (α p.1 + α p.2) ^ 2 := by
      intro p hp
      have hne : α p.1 + α p.2 ≠ 0 :=
        fun h0 ↦ (Finset.mem_filter.mp hp).2.ne (hinj_α (CharTwo.add_eq_zero.mp h0))
      field_simp [hne]; linear_combination -(2 * α p.1 ^ 2 * α p.2 + 2 * α p.1 * α p.2 ^ 2) * h2L
    rw [Finset.sum_congr rfl hpair_id, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_one, hcard_pairs]; rfl
  -- Part B: `ι (resInfty U2 (M_sqf ^ 7))`.
  have hPartB : ι (resInfty U2 (M_sqf ^ 7)) =
      (∑ γ ∈ rootsMsqf, ∑ i : Fin f_w.natDegree, γ ^ 3 / (γ + α i) ^ 3) +
        (∑ γ ∈ rootsMsqf, ∑ γ' ∈ rootsModd.erase γ, γ ^ 3 / (γ + γ') ^ 3) +
        ((∑ γ ∈ rootsMsqf, γ * ((Polynomial.hasseDeriv 1 f_w).eval₂ ι γ / f_w.eval₂ ι γ +
          (Polynomial.hasseDeriv 2 M).eval₂ ι γ / (Polynomial.hasseDeriv 1 M).eval₂ ι γ)) ^ 2 +
          ∑ γ ∈ rootsMsqf, γ * ((Polynomial.hasseDeriv 1 f_w).eval₂ ι γ / f_w.eval₂ ι γ +
            (Polynomial.hasseDeriv 2 M).eval₂ ι γ / (Polynomial.hasseDeriv 1 M).eval₂ ι γ)) := by
    have hMsqf7_map : (M_sqf ^ 7).map ι = ∏ γ ∈ rootsMsqf, (Polynomial.X - C γ) ^ 7 := by
      rw [Polynomial.map_pow, hsplit_Msqf.1, ← Finset.prod_pow]
    have hcop7 : (rootsMsqf : Set L).Pairwise (fun γ₁ γ₂ ↦
        IsCoprime ((Polynomial.X - C γ₁) ^ 7) ((Polynomial.X - C γ₂) ^ 7)) := fun γ₁ _ γ₂ _ hne ↦
      (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne))).pow_left.pow_right
    have hW_exists : ∀ γ ∈ rootsMsqf, ∃ W : L[X],
        (Polynomial.X - C γ) ^ 7 ∣
          (∏ γ' ∈ rootsMsqf.erase γ, (Polynomial.X - C γ') ^ 7) * W - U2.map ι := by
      intro γ hγ
      have hcop_γ : IsCoprime ((Polynomial.X - C γ) ^ 7)
          (∏ γ' ∈ rootsMsqf.erase γ, (Polynomial.X - C γ') ^ 7) :=
        IsCoprime.prod_right fun γ' hγ' ↦
          hcop7 hγ (Finset.mem_of_mem_erase hγ') (Finset.ne_of_mem_erase hγ').symm
      obtain ⟨a, b, hab⟩ := hcop_γ
      exact ⟨b * U2.map ι, -(a * U2.map ι), by have hmul := congrArg (· * U2.map ι) hab; linear_combination hmul⟩
    let W : L → L[X] := fun γ ↦ if hγ : γ ∈ rootsMsqf then (hW_exists γ hγ).choose else 0
    have hW_spec : ∀ γ ∈ rootsMsqf,
        (Polynomial.X - C γ) ^ 7 ∣
          (∏ γ' ∈ rootsMsqf.erase γ, (Polynomial.X - C γ') ^ 7) * W γ - U2.map ι :=
      fun γ hγ ↦ by simpa only [W, hγ, ↓reduceDIte] using (hW_exists γ hγ).choose_spec
    have hpf2 : ι (resInfty U2 (M_sqf ^ 7)) = ∑ γ ∈ rootsMsqf, resInfty (W γ) ((Polynomial.X - C γ) ^ 7) := by
      rw [← resInfty_map ι, hMsqf7_map]
      exact resInfty_partial_fraction_finset rootsMsqf (fun γ ↦ (Polynomial.X - C γ) ^ 7) W (U2.map ι)
        (fun γ _ ↦ ((Polynomial.monic_X_sub_C γ).pow 7).ne_zero) hcop7 hW_spec
    have htermB : ∀ γ ∈ rootsMsqf,
        resInfty (W γ) ((Polynomial.X - C γ) ^ 7) =
          (∑ i : Fin f_w.natDegree, γ ^ 3 / (γ + α i) ^ 3) +
            (∑ γ' ∈ rootsModd.erase γ, γ ^ 3 / (γ + γ') ^ 3) +
            ((γ * ((Polynomial.hasseDeriv 1 f_w).eval₂ ι γ / f_w.eval₂ ι γ +
              (Polynomial.hasseDeriv 2 M).eval₂ ι γ / (Polynomial.hasseDeriv 1 M).eval₂ ι γ)) ^ 2 +
              γ * ((Polynomial.hasseDeriv 1 f_w).eval₂ ι γ / f_w.eval₂ ι γ +
                (Polynomial.hasseDeriv 2 M).eval₂ ι γ / (Polynomial.hasseDeriv 1 M).eval₂ ι γ)) := by
      intro γ hγ
      have hγ_odd : γ ∈ rootsModd := hroots_union ▸ Finset.mem_union_left _ hγ
      set M_er : L[X] := (∏ γ' ∈ rootsMsqf.erase γ, (Polynomial.X - C γ')) * M_pow.map ι
      have hM_fac : M.map ι = (Polynomial.X - C γ) * M_er := by
        rw [← sqfPart_mul_powPart hM, Polynomial.map_mul, hsplit_Msqf.1,
          ← Finset.mul_prod_erase rootsMsqf (fun γ' ↦ Polynomial.X - C γ') hγ]
        simp only [M_er]; ring
      set H_γ : L[X] := f_w.map ι * M_er ^ 3
      set K_γ : L[X] := M_er ^ 2 *
        (M * Polynomial.derivative f_w + Polynomial.derivative M * f_w).map ι
      have hFt_fac : Ftw.map ι = (Polynomial.X - C γ) ^ 3 * H_γ := by
        rw [show Ftw = f_w * M ^ 3 from rfl, Polynomial.map_mul, Polynomial.map_pow, hM_fac]
        simp only [H_γ]; ring
      have hK_eq : Polynomial.hasseDeriv 1 ((Polynomial.X - C γ) ^ 3 * H_γ) =
          (Polynomial.X - C γ) ^ 2 * K_γ := by
        rw [← hFt_fac, Polynomial.hasseDeriv_map, show Ftw = f_w * M ^ 3 from rfl,
          hasseDeriv_one_mul_cube, Polynomial.map_mul, Polynomial.map_pow, hM_fac]
        simp only [K_γ]; ring
      have hMsqf_0 : M_sqf.eval₂ ι γ = 0 := by
        rw [← Polynomial.eval_map, hsplit_Msqf.1, Polynomial.eval_prod]; exact Finset.prod_eq_zero hγ (by simp)
      have hM_0 : M.eval₂ ι γ = 0 := by
        rw [← sqfPart_mul_powPart hM, Polynomial.eval₂_mul, hMsqf_0, zero_mul]
      have hf_ne : f_w.eval₂ ι γ ≠ 0 := by
        obtain ⟨a, b, hab⟩ := hcop_fw_M
        have hev := congrArg (Polynomial.eval₂ ι γ) hab
        simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_one, hM_0,
          mul_zero, add_zero] at hev
        intro h0; rw [h0, mul_zero] at hev; exact zero_ne_one hev
      have hMpow_ne : M_pow.eval₂ ι γ ≠ 0 := by
        obtain ⟨a, b, hab⟩ := isCoprime_sqfPart_powPart M
        have hev := congrArg (Polynomial.eval₂ ι γ) hab
        dsimp only [M_sqf] at hMsqf_0; dsimp only [M_pow]
        simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_one, hMsqf_0,
          mul_zero, zero_add] at hev
        intro h0; rw [h0, mul_zero] at hev; exact zero_ne_one hev
      have hMer_ne : M_er.eval γ ≠ 0 := by
        rw [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_map]
        refine mul_ne_zero ?_ hMpow_ne
        rw [Finset.prod_ne_zero_iff]; intro γ' hγ'
        simp [sub_ne_zero.mpr (Finset.ne_of_mem_erase hγ').symm]
      have hH_ne : H_γ.eval γ ≠ 0 := by
        rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_map]
        exact mul_ne_zero hf_ne (pow_ne_zero 3 hMer_ne)
      have hW_local : (Polynomial.X - C γ) ^ 7 ∣
          H_γ * K_γ ^ 2 * W γ - Polynomial.X ^ 3 *
            (Polynomial.hasseDeriv 2 ((Polynomial.X - C γ) ^ 3 * H_γ) ^ 3 +
              Polynomial.hasseDeriv 1 ((Polynomial.X - C γ) ^ 3 * H_γ) *
                Polynomial.hasseDeriv 2 ((Polynomial.X - C γ) ^ 3 * H_γ) *
                Polynomial.hasseDeriv 3 ((Polynomial.X - C γ) ^ 3 * H_γ) +
              Polynomial.hasseDeriv 1 ((Polynomial.X - C γ) ^ 3 * H_γ) ^ 2 *
                Polynomial.hasseDeriv 4 ((Polynomial.X - C γ) ^ 3 * H_γ)) := by
        have hN_eq : Polynomial.X ^ 3 *
            (Polynomial.hasseDeriv 2 ((Polynomial.X - C γ) ^ 3 * H_γ) ^ 3 +
              Polynomial.hasseDeriv 1 ((Polynomial.X - C γ) ^ 3 * H_γ) *
                Polynomial.hasseDeriv 2 ((Polynomial.X - C γ) ^ 3 * H_γ) *
                Polynomial.hasseDeriv 3 ((Polynomial.X - C γ) ^ 3 * H_γ) +
              Polynomial.hasseDeriv 1 ((Polynomial.X - C γ) ^ 3 * H_γ) ^ 2 *
                Polynomial.hasseDeriv 4 ((Polynomial.X - C γ) ^ 3 * H_γ)) = N.map ι := by
          rw [← hFt_fac]
          simp only [N, N1, N2, N3, N4, Polynomial.hasseDeriv_map, Polynomial.map_mul,
            Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X]
        rw [hN_eq]
        have hU2_map : (M_sqf ^ 7).map ι ∣
            (f_w * M_pow ^ 7 *
              (M * Polynomial.derivative f_w + Polynomial.derivative M * f_w) ^ 2).map ι *
              U2.map ι - N.map ι := by
          simpa only [Polynomial.map_sub, Polynomial.map_mul] using Polynomial.map_dvd ι hU2
        have h1 : (Polynomial.X - C γ) ^ 7 ∣
            (f_w * M_pow ^ 7 *
              (M * Polynomial.derivative f_w + Polynomial.derivative M * f_w) ^ 2).map ι *
              U2.map ι - N.map ι :=
          (hMsqf7_map ▸ Finset.dvd_prod_of_mem _ hγ).trans hU2_map
        have hHK2_eq : H_γ * K_γ ^ 2 =
            (f_w * M_pow ^ 7 *
              (M * Polynomial.derivative f_w + Polynomial.derivative M * f_w) ^ 2).map ι *
              ∏ γ' ∈ rootsMsqf.erase γ, (Polynomial.X - C γ') ^ 7 := by
          have hpow7 : (∏ γ' ∈ rootsMsqf.erase γ, (Polynomial.X - C γ')) ^ 7 =
              ∏ γ' ∈ rootsMsqf.erase γ, (Polynomial.X - C γ') ^ 7 := (Finset.prod_pow _ _ _).symm
          simp only [H_γ, K_γ, M_er, Polynomial.map_mul, Polynomial.map_pow]
          rw [← hpow7]; ring
        have h2 : (Polynomial.X - C γ) ^ 7 ∣
            (f_w * M_pow ^ 7 *
              (M * Polynomial.derivative f_w + Polynomial.derivative M * f_w) ^ 2).map ι *
              ((∏ γ' ∈ rootsMsqf.erase γ, (Polynomial.X - C γ') ^ 7) * W γ - U2.map ι) :=
          dvd_mul_of_dvd_right (hW_spec γ hγ) _
        rw [show H_γ * K_γ ^ 2 * W γ - N.map ι =
            (f_w * M_pow ^ 7 *
              (M * Polynomial.derivative f_w + Polynomial.derivative M * f_w) ^ 2).map ι *
              ((∏ γ' ∈ rootsMsqf.erase γ, (Polynomial.X - C γ') ^ 7) * W γ - U2.map ι) +
              ((f_w * M_pow ^ 7 *
                (M * Polynomial.derivative f_w + Polynomial.derivative M * f_w) ^ 2).map ι *
                U2.map ι - N.map ι) by rw [hHK2_eq]; ring]
        exact dvd_add h2 h1
      rw [resInfty_local_pole_order_7 hH_ne hK_eq hW_local]
      have hP3_H : hasseP3 H_γ γ =
          (∑ i : Fin f_w.natDegree, (γ + α i)⁻¹ ^ 3) +
            ∑ γ' ∈ rootsModd.erase γ, (γ + γ')⁻¹ ^ 3 := by
        have hMer_alt : M_er = (∏ γ' ∈ rootsModd.erase γ, (Polynomial.X - C γ')) * (M_half.map ι) ^ 2 := by
          apply mul_left_cancel₀ (Polynomial.monic_X_sub_C γ).ne_zero
          rw [← hM_fac, ← hM_odd_half, Polynomial.map_mul, Polynomial.map_pow, hsplit_Modd_fs.1,
            ← Finset.mul_prod_erase rootsModd (fun γ' ↦ Polynomial.X - C γ') hγ_odd]; ring
        have hMhalf_ne : (M_half.map ι).eval γ ≠ 0 := by
          intro h0; obtain ⟨q, hq⟩ := halfPowPart_dvd_powPart M; apply hMpow_ne; dsimp only [M_pow]
          rw [← Polynomial.eval_map, hq, Polynomial.map_mul, Polynomial.eval_mul, h0, zero_mul]
        have hprod_Modd_ne : (∏ γ' ∈ rootsModd.erase γ, (Polynomial.X - C γ')).eval γ ≠ 0 := by
          rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]; intro γ' hγ'
          simp [sub_ne_zero.mpr (Finset.ne_of_mem_erase hγ').symm]
        have hf_map_ne : (f_w.map ι).eval γ ≠ 0 := by rwa [Polynomial.eval_map]
        have hMer3_ne : (M_er ^ 3).eval γ ≠ 0 := by
          simpa [Polynomial.eval_pow] using pow_ne_zero 3 hMer_ne
        rw [show H_γ = f_w.map ι * M_er ^ 3 from rfl, hasseP3_mul hf_map_ne hMer3_ne,
          hasseP3_cube hMer_ne, hsplit_f,
          hasseP3_prod_X_sub_C Finset.univ α (fun i _ h ↦ hα_ne_γ i γ hγ_odd h.symm), hMer_alt,
          hasseP3_mul hprod_Modd_ne (by simpa [Polynomial.eval_pow] using pow_ne_zero 2 hMhalf_ne),
          hasseP3_sq hMhalf_ne, add_zero]
        congr 1
        exact hasseP3_prod_X_sub_C (rootsModd.erase γ) (fun γ' ↦ γ')
          (fun γ' hγ' h ↦ (Finset.ne_of_mem_erase hγ').symm h)
      have he1_eq : (Polynomial.hasseDeriv 1 H_γ).eval γ / H_γ.eval γ =
          (Polynomial.hasseDeriv 1 f_w).eval₂ ι γ / f_w.eval₂ ι γ +
            (Polynomial.hasseDeriv 2 M).eval₂ ι γ / (Polynomial.hasseDeriv 1 M).eval₂ ι γ := by
        have hM1_eq : (Polynomial.hasseDeriv 1 M).eval₂ ι γ = M_er.eval γ := by
          rw [← Polynomial.eval_map, ← Polynomial.hasseDeriv_map, hM_fac, ← Polynomial.taylor_coeff,
            Polynomial.taylor_mul, taylor_X_sub_C, Polynomial.coeff_X_mul, Polynomial.taylor_coeff,
            Polynomial.hasseDeriv_zero]; rfl
        have hM2_eq : (Polynomial.hasseDeriv 2 M).eval₂ ι γ = (Polynomial.hasseDeriv 1 M_er).eval γ := by
          rw [← Polynomial.eval_map, ← Polynomial.hasseDeriv_map, hM_fac, ← Polynomial.taylor_coeff,
            Polynomial.taylor_mul, taylor_X_sub_C, Polynomial.coeff_X_mul, Polynomial.taylor_coeff]
        have hH1 : Polynomial.hasseDeriv 1 H_γ =
            Polynomial.hasseDeriv 1 (f_w.map ι) * M_er ^ 3 +
              f_w.map ι * (M_er ^ 2 * Polynomial.hasseDeriv 1 M_er) := by
          have hC3 : (C (3 : L) : L[X]) = 1 := by
            rw [show (3 : L) = 1 by linear_combination h2L, map_one]
          rw [show H_γ = f_w.map ι * M_er ^ 3 from rfl, Polynomial.hasseDeriv_one,
            Polynomial.derivative_mul, Polynomial.derivative_pow]
          simp only [Nat.cast_ofNat, Nat.add_one_sub_one, hC3, one_mul]
        rw [hM1_eq, hM2_eq, hH1]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.hasseDeriv_map, Polynomial.eval_map, show H_γ = f_w.map ι * M_er ^ 3 from rfl]
        field_simp [hf_ne, hMer_ne]
      rw [hP3_H, he1_eq, mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1; congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ by rw [inv_pow, div_eq_mul_inv]
      · exact Finset.sum_congr rfl fun γ' _ ↦ by rw [inv_pow, div_eq_mul_inv]
    rw [hpf2, Finset.sum_congr rfl htermB, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← CharTwo.sum_sq]
  -- Part C: Freeze `hasseP3` at `γ ∈ rootsMpowOdd`.
  set f0 := r + M * fourPowComp w0
  have hP3_powOdd_const : ∀ γ ∈ rootsMpowOdd,
      (∑ i : Fin f_w.natDegree, γ ^ 3 / (γ + α i) ^ 3) = γ ^ 3 * hasseP3 (f0.map ι) γ := by
    intro γ hγ
    have hγ_odd : γ ∈ rootsModd := hroots_union ▸ Finset.mem_union_right _ hγ
    have hf_P3 : hasseP3 (f_w.map ι) γ = ∑ i : Fin f_w.natDegree, (γ + α i)⁻¹ ^ 3 := by
      rw [hsplit_f]; exact hasseP3_prod_X_sub_C Finset.univ α (fun i _ h ↦ hα_ne_γ i γ hγ_odd h.symm)
    have hX4_dvd_fdiff : (Polynomial.X - C γ) ^ 4 ∣ f_w.map ι - f0.map ι := by
      have hMpow_0 : M_pow.eval₂ ι γ = 0 := by
        have h0 : M_powOdd.eval₂ ι γ = 0 := by
          rw [← Polynomial.eval_map, hsplit_MpowOdd_fs.1, Polynomial.eval_prod]
          exact Finset.prod_eq_zero hγ (by simp)
        obtain ⟨q, hq⟩ := hMpowOdd_dvd
        dsimp only [M_pow]; dsimp only [M_powOdd] at h0; rw [hq, Polynomial.eval₂_mul, h0, zero_mul]
      have hMpow_prod : M_pow = ∏ P ∈ (normalizedFactors M).toFinset.filter
          (fun P ↦ 2 ≤ (normalizedFactors M).count P), P ^ (normalizedFactors M).count P := rfl
      rw [hMpow_prod, ← Polynomial.eval_map, Polynomial.map_prod, Polynomial.eval_prod,
        Finset.prod_eq_zero_iff] at hMpow_0
      obtain ⟨P, hP_mem, hPpow0⟩ := hMpow_0
      have hP_pr : P ∈ primes F := by
        have hm := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hP_mem).1
        refine ⟨?_, irreducible_of_normalized_factor P hm⟩
        rw [← normalize_normalized_factor P hm]
        exact Polynomial.monic_normalize (irreducible_of_normalized_factor P hm).ne_zero
      have hP0 : (P.map ι).eval γ = 0 := by
        rw [Polynomial.map_pow, Polynomial.eval_pow] at hPpow0; exact eq_zero_of_pow_eq_zero hPpow0
      have hX_dvd_P : Polynomial.X - C γ ∣ P.map ι := Polynomial.dvd_iff_isRoot.mpr hP0
      have hP_dvd_Mpow : P ∣ M_pow :=
        (dvd_pow_self P (by have := (Finset.mem_filter.mp hP_mem).2; omega)).trans
          (show P ^ (normalizedFactors M).count P ∣ M_pow from
            Finset.dvd_prod_of_mem (fun Q ↦ Q ^ (normalizedFactors M).count Q) hP_mem)
      have hP2_M : P ^ 2 ∣ M :=
        ((powPart_isPowerful M).2 P hP_pr hP_dvd_Mpow).trans ⟨M_sqf, by rw [mul_comm, sqfPart_mul_powPart hM]⟩
      have hP4_fdiff : P ^ 4 ∣ f_w - f0 := by
        rw [show f_w - f0 = M * (fourPowComp (w0 + Q_fr * v) - fourPowComp w0) by simp only [hf_eq, f0]; ring]
        have hP2_w : P ^ 2 ∣ fourPowComp (w0 + Q_fr * v) - fourPowComp w0 :=
          ((hP2_dvd P hP_pr hP_dvd_Mpow).trans (dvd_pow_self _ (by decide : 2 ≠ 0))).trans
            (comp_X_sq_sq_dvd_fourPowComp_sub hQ_dvd)
        have hmul := mul_dvd_mul hP2_M hP2_w; rwa [← pow_add] at hmul
      exact (by rw [Polynomial.map_pow]; exact pow_dvd_pow_of_dvd hX_dvd_P 4 :
          (Polynomial.X - C γ) ^ 4 ∣ (P ^ 4).map ι).trans
        (by rw [← Polynomial.map_sub]; exact Polynomial.map_dvd ι hP4_fdiff)
    rw [← (hasseP3_eq_of_X_sub_C_pow_four_dvd hX4_dvd_fdiff).2, hf_P3, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [inv_pow, div_eq_mul_inv]
  -- Part D: Combine Parts A, B, C and `delta2Roots_append`.
  have hcross_sum :
      (∑ i : Fin f_w.natDegree, ∑ γ ∈ rootsModd, (α i) ^ 3 / (α i + γ) ^ 3) +
        (∑ γ ∈ rootsMsqf, ∑ i : Fin f_w.natDegree, γ ^ 3 / (γ + α i) ^ 3) =
      ((f_w.natDegree * rootsModd.card : ℕ) : L) +
        (∑ i : Fin f_w.natDegree, ∑ j : Fin M_odd.natDegree, (α i * γ_odd j) / (α i + γ_odd j) ^ 2) +
        (∑ γ ∈ rootsMpowOdd, γ ^ 3 * hasseP3 (f0.map ι) γ) := by
    have hpair : ∀ (i : Fin f_w.natDegree), ∀ γ ∈ rootsModd,
        (α i) ^ 3 / (α i + γ) ^ 3 + γ ^ 3 / (γ + α i) ^ 3 = 1 + (α i * γ) / (α i + γ) ^ 2 := by
      intro i γ hγ
      have hne : α i + γ ≠ 0 := fun h0 ↦ hα_ne_γ i γ hγ (CharTwo.add_eq_zero.mp h0)
      rw [add_comm γ (α i)]; field_simp [hne]
      linear_combination -(2 * α i ^ 2 * γ + 2 * α i * γ ^ 2) * h2L
    have hadd_all :
        (∑ i : Fin f_w.natDegree, ∑ γ ∈ rootsModd, (α i) ^ 3 / (α i + γ) ^ 3) +
          (∑ γ ∈ rootsModd, ∑ i : Fin f_w.natDegree, γ ^ 3 / (γ + α i) ^ 3) =
        ((f_w.natDegree * rootsModd.card : ℕ) : L) +
          ∑ i : Fin f_w.natDegree, ∑ j : Fin M_odd.natDegree, (α i * γ_odd j) / (α i + γ_odd j) ^ 2 := by
      rw [Finset.sum_comm (s := rootsModd), ← Finset.sum_add_distrib]
      have hinner : ∀ i : Fin f_w.natDegree,
          (∑ γ ∈ rootsModd, (α i) ^ 3 / (α i + γ) ^ 3) + (∑ γ ∈ rootsModd, γ ^ 3 / (γ + α i) ^ 3) =
          (rootsModd.card : L) + ∑ γ ∈ rootsModd, (α i * γ) / (α i + γ) ^ 2 := fun i ↦ by
        rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun γ hγ ↦ hpair i γ hγ),
          Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [Finset.sum_congr rfl (fun i _ ↦ hinner i), Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hroots_img, Finset.sum_image (fun j₁ _ j₂ _ h ↦ hinj_γ h)]
    have hsplit_B :
        (∑ γ ∈ rootsModd, ∑ i : Fin f_w.natDegree, γ ^ 3 / (γ + α i) ^ 3) =
          (∑ γ ∈ rootsMsqf, ∑ i : Fin f_w.natDegree, γ ^ 3 / (γ + α i) ^ 3) +
            ∑ γ ∈ rootsMpowOdd, γ ^ 3 * hasseP3 (f0.map ι) γ := by
      rw [hroots_union, Finset.sum_union hroots_disj]
      congr 1; exact Finset.sum_congr rfl hP3_powOdd_const
    rw [hsplit_B] at hadd_all
    linear_combination hadd_all - (∑ γ ∈ rootsMpowOdd, γ ^ 3 * hasseP3 (f0.map ι) γ) * h2L
  rw [map_add]
  change ι (resInfty U1 f_w) + ι (resInfty U2 (M_sqf ^ 7)) = _
  rw [hPartA, hPartB, delta2Roots_append, Nat.cast_add]
  linear_combination hcross_sum - delta2Roots γ_odd * h2L

/-- Per-point core of unified odd/even-`m` `M`-twisted sub-fibre freezing. -/
private lemma moebius_M_twisted_step' {F L : Type*} [Field F] [Finite F] [CharP F 2]
    {a : ℕ} (hcard : Nat.card F = 2 ^ a) [Field L] [Algebra F L] [IsAlgClosed L]
    {r M Q_good Q_bad Q_fr w0 v U4_0 : F[X]} {c C_1_F C_inf_F : F}
    (hr : r.Monic) (hM : M.Monic) (hcop : IsCoprime r M)
    (hlt : M.natDegree < r.natDegree)
    (hQu_ne : evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r) ≠ 0)
    (hc : c ≠ 0) (hQgood_mon : Q_good.Monic) (hQbad_mon : Q_bad.Monic)
    (hQT2_eq : M * Polynomial.derivative r + Polynomial.derivative M * r =
      C c * Q_good.comp (Polynomial.X ^ 2) * Q_bad.comp (Polynomial.X ^ 2))
    (hcop_gb : IsCoprime Q_good Q_bad)
    (hcop_gM : IsCoprime (Q_good.comp (Polynomial.X ^ 2)) M)
    (hcop_sqfM_b : IsCoprime (sqfPart M) (Q_bad.comp (Polynomial.X ^ 2)))
    (hP2_dvd : ∀ P ∈ primes F, P ∣ powPart M → P ^ 2 ∣ Q_bad.comp (Polynomial.X ^ 2))
    (hQ_dvd : Q_bad ∣ Q_fr)
    (hw0 : w0.degree < (((r.natDegree - M.natDegree + 3) / 4 : ℕ) : WithBot ℕ))
    (hcop0 : IsCoprime (r + M * fourPowComp w0) (Q_bad.comp (Polynomial.X ^ 2)))
    {rootsG : Finset L}
    (hsplitG : Q_good.map (algebraMap F L) = ∏ β ∈ rootsG, (Polynomial.X - C β))
    (hrootsG_frob : ∀ β ∈ rootsG, β ^ (2 ^ a) ∈ rootsG)
    {u_val γ_val : L → L}
    (hu : ∀ β, (u_val β) ^ 2 = r.eval₂ (algebraMap F L) (sqrtL β) / M.eval₂ (algebraMap F L) (sqrtL β))
    (hγ : ∀ β, (γ_val β) ^ 2 =
      ((Polynomial.hasseDeriv 2 (r * M ^ 3)).eval₂ (algebraMap F L) (sqrtL β)) ^ 3 /
        (((Polynomial.hasseDeriv 3 (r * M ^ 3)).eval₂ (algebraMap F L) (sqrtL β)) ^ 2 *
          (M.eval₂ (algebraMap F L) (sqrtL β)) ^ 4))
    (hM_ne_G : ∀ β ∈ rootsG, M.eval₂ (algebraMap F L) (sqrtL β) ≠ 0)
    (hU4_0_raw : C (c ^ 2) * powPart M ^ 7 * (Q_bad.comp (Polynomial.X ^ 2)) ^ 2 ∣
      (r + M * fourPowComp w0) * sqfPart M ^ 7 * (Q_good.comp (Polynomial.X ^ 2)) ^ 2 * U4_0 -
        Polynomial.X ^ 3 * (Polynomial.hasseDeriv 2 ((r + M * fourPowComp w0) * M ^ 3) ^ 3 +
          Polynomial.hasseDeriv 1 ((r + M * fourPowComp w0) * M ^ 3) *
            Polynomial.hasseDeriv 2 ((r + M * fourPowComp w0) * M ^ 3) *
            Polynomial.hasseDeriv 3 ((r + M * fourPowComp w0) * M ^ 3) +
          Polynomial.hasseDeriv 1 ((r + M * fourPowComp w0) * M ^ 3) ^ 2 *
            Polynomial.hasseDeriv 4 ((r + M * fourPowComp w0) * M ^ 3)))
    {γ_odd : Fin (oddMultPart M).natDegree → L}
    (hsplit_Modd : (oddMultPart M).map (algebraMap F L) =
      ∏ j : Fin (oddMultPart M).natDegree, (Polynomial.X - C (γ_odd j)))
    (hC1_F : algebraMap F L C_1_F =
      ((Nat.choose r.natDegree 2 +
          r.natDegree * ((oddMultPart M).map (algebraMap F L)).roots.toFinset.card : ℕ) : L) +
        delta2Roots γ_odd +
        (∑ γ ∈ ((sqfPart M).map (algebraMap F L)).roots.toFinset,
          ∑ γ' ∈ ((oddMultPart M).map (algebraMap F L)).roots.toFinset.erase γ, γ ^ 3 / (γ + γ') ^ 3) +
        (∑ γ ∈ ((powOddMultPart M).map (algebraMap F L)).roots.toFinset,
          γ ^ 3 * hasseP3 ((r + M * fourPowComp w0).map (algebraMap F L)) γ))
    (hCinf_eq : C_inf_F =
      ((Nat.choose (r.natDegree + 3 * M.natDegree) 4 : ℕ) : F) +
        resInfty (Polynomial.X ^ 3 * (Polynomial.hasseDeriv 2 (r * M ^ 3) ^ 3 +
          Polynomial.hasseDeriv 1 (r * M ^ 3) * Polynomial.hasseDeriv 2 (r * M ^ 3) *
            Polynomial.hasseDeriv 3 (r * M ^ 3)))
          ((r + M * fourPowComp w0) * M ^ 3 * Polynomial.hasseDeriv 1 (r * M ^ 3) ^ 2))
    (hv : (Q_fr * v).degree <
      ((((r.natDegree - M.natDegree + 3) / 4) -
        (if Even (r.natDegree - M.natDegree) then
          (r.natDegree + M.natDegree) / 2 - 1 -
            (evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r)).natDegree + 1
        else 0) : ℕ) : WithBot ℕ)) :
    let w := w0 + Q_fr * v
    let f_w := r + M * fourPowComp w
    let const_F := C_1_F + C_inf_F + resInfty U4_0 (C (c ^ 2) * powPart M ^ 7 * (Q_bad.comp (Polynomial.X ^ 2)) ^ 2)
    let ε : ℤ := moebius (oddMultPart M) * (-1 : ℤ) ^ (r.natDegree + (oddMultPart M).natDegree) * psi2 a const_F
    (f_w.Monic ∧ f_w.natDegree = r.natDegree) ∧
    (f_w.Separable ↔ ∀ β ∈ rootsG, w.eval₂ (algebraMap F L) β + u_val β ≠ 0) ∧
    (f_w.Separable → ∃ sum_F : F,
      algebraMap F L sum_F = ∑ β ∈ rootsG, γ_val β / (w.eval₂ (algebraMap F L) β + u_val β) ∧
      moebius f_w = ε * psi2 a sum_F) := by
  have : CharP L 2 := charP_two_of_algebra' F
  let ι : F →+* L := algebraMap F L
  let Q_T2 := M * Polynomial.derivative r + Polynomial.derivative M * r
  let M_sqf := sqfPart M
  let M_pow := powPart M
  let M_odd := oddMultPart M
  let QgT := Q_good.comp (Polynomial.X ^ 2)
  let QbT := Q_bad.comp (Polynomial.X ^ 2)
  let A2 := M_sqf ^ 7
  let A3 := QgT ^ 2
  let A4 := C (c ^ 2) * M_pow ^ 7 * QbT ^ 2
  let N1 := Polynomial.hasseDeriv 1 (r * M ^ 3)
  let N2 := Polynomial.hasseDeriv 2 (r * M ^ 3)
  let N3 := Polynomial.hasseDeriv 3 (r * M ^ 3)
  let f0 := r + M * fourPowComp w0
  let w := w0 + Q_fr * v
  let f_w := r + M * fourPowComp w
  let const_F := C_1_F + C_inf_F + resInfty U4_0 A4
  let ε : ℤ := moebius M_odd * (-1 : ℤ) ^ (r.natDegree + M_odd.natDegree) * psi2 a const_F
  set D := (r.natDegree - M.natDegree + 3) / 4
  set e_inf := if Even (r.natDegree - M.natDegree) then
    (r.natDegree + M.natDegree) / 2 - 1 - (evenPart Q_T2).natDegree + 1 else 0
  have hw_deg : w.degree < (D : WithBot ℕ) := by
    have hle : ((D - e_inf : ℕ) : WithBot ℕ) ≤ (D : WithBot ℕ) := by exact_mod_cast Nat.sub_le D e_inf
    exact (Polynomial.degree_add_le _ _).trans_lt (max_lt hw0 (hv.trans_le hle))
  have hMsqf_dvd_M : M_sqf ∣ M := ⟨M_pow, (sqfPart_mul_powPart hM).symm⟩
  have hMpow_dvd_M : M_pow ∣ M := ⟨M_sqf, by rw [mul_comm, sqfPart_mul_powPart hM]⟩
  obtain ⟨hModd_mon, hModd_sqf, _, hM_odd_half, _, _, _, _, _⟩ := oddMultPart_props hM
  have hModd_sep : M_odd.Separable := PerfectField.separable_iff_squarefree.mpr hModd_sqf
  have hfw_mon_deg : f_w.Monic ∧ f_w.natDegree = r.natDegree := monic_add_M_mul_fourPowComp hr hM hlt hw_deg
  have hcop_fw_M : IsCoprime f_w M := isCoprime_of_dvd_sub hcop ⟨fourPowComp w, by simp [f_w]⟩
  have hcop_fw_QbT : IsCoprime f_w QbT := by
    have hQb1 : QbT ∣ f_w - f0 := by
      rw [show f_w - f0 = M * (fourPowComp w - fourPowComp w0) by simp only [f_w, f0]; ring]
      exact ((dvd_pow_self QbT (by decide : 2 ≠ 0)).trans
        (comp_X_sq_sq_dvd_fourPowComp_sub hQ_dvd)).trans (dvd_mul_left _ _)
    exact isCoprime_of_dvd_sub hcop0 hQb1
  have hsep_iff : f_w.Separable ↔ ∀ β ∈ rootsG, w.eval₂ ι β + u_val β ≠ 0 := by
    rw [Polynomial.Separable]
    have h1 : IsCoprime f_w (Polynomial.derivative f_w) ↔ IsCoprime f_w (M * Polynomial.derivative f_w) := by
      rw [IsCoprime.mul_right_iff]; simp [hcop_fw_M]
    have h2 : IsCoprime f_w (M * Polynomial.derivative f_w) ↔ IsCoprime f_w Q_T2 := by
      have hQ_fw : M * Polynomial.derivative f_w + Polynomial.derivative M * f_w = Q_T2 :=
        Q_T2_add_M_mul_fourPowComp r M w
      exact ⟨fun h ↦ (isCoprime_of_dvd_sub h.symm ⟨Polynomial.derivative M, by linear_combination hQ_fw.symm⟩).symm,
        fun h ↦ (isCoprime_of_dvd_sub h.symm ⟨-(Polynomial.derivative M), by linear_combination hQ_fw⟩).symm⟩
    have h3 : IsCoprime f_w Q_T2 ↔ IsCoprime f_w QgT := by
      dsimp only [Q_T2, QgT]; dsimp only [QbT] at hcop_fw_QbT
      rw [hQT2_eq, IsCoprime.mul_right_iff, IsCoprime.mul_right_iff]
      simp [isCoprime_C_right hc f_w, hcop_fw_QbT]
    rw [h1, h2, h3, isCoprime_iff_map (L := L)]
    have hQg_comp_map : QgT.map ι = ∏ β ∈ rootsG, (Polynomial.X - C (sqrtL β)) ^ 2 := by
      dsimp only [QgT, ι]
      rw [Polynomial.map_comp, hsplitG, Polynomial.map_pow, Polynomial.map_X, Polynomial.prod_comp]
      refine Finset.prod_congr rfl fun β _ ↦ ?_
      rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, CharTwo.sub_eq_add,
        CharTwo.sub_eq_add, CharTwo.add_sq, ← map_pow, sqrtL_sq β]
    rw [hQg_comp_map, IsCoprime.prod_right_iff]
    refine forall₂_congr fun β hβ ↦ ?_
    rw [IsCoprime.pow_right_iff (by decide : 0 < 2), isCoprime_X_sub_C_iff_eval_ne_zero']
    have hMne := hM_ne_G β hβ
    have hfev : (f_w.map ι).eval (sqrtL β) = M.eval₂ ι (sqrtL β) * (w.eval₂ ι β + u_val β) ^ 2 := by
      dsimp only [f_w, ι]
      rw [Polynomial.eval_map, Polynomial.eval₂_add, Polynomial.eval₂_mul, eval₂_fourPowComp,
        sqrtL_sq β, CharTwo.add_sq, hu β]
      field_simp [hMne]; ring
    rw [hfev, mul_ne_zero_iff]; simp [hMne, sq, ι]
  refine ⟨hfw_mon_deg, hsep_iff, ?_⟩
  intro hsep
  have hw_ne : ∀ β ∈ rootsG, w.eval₂ ι β + u_val β ≠ 0 := hsep_iff.mp hsep
  let Ftw := f_w * M ^ 3
  let Nw := Polynomial.X ^ 3 * (Polynomial.hasseDeriv 2 Ftw ^ 3 +
    Polynomial.hasseDeriv 1 Ftw * Polynomial.hasseDeriv 2 Ftw * Polynomial.hasseDeriv 3 Ftw +
    Polynomial.hasseDeriv 1 Ftw ^ 2 * Polynomial.hasseDeriv 4 Ftw)
  have hcop_fw_QgT : IsCoprime f_w QgT := by
    have h1 : IsCoprime f_w Q_T2 := by
      have hQ_fw := Q_T2_add_M_mul_fourPowComp r M w
      have hm : IsCoprime f_w (M * Polynomial.derivative f_w) := hcop_fw_M.mul_right hsep
      exact (isCoprime_of_dvd_sub hm.symm ⟨Polynomial.derivative M, by linear_combination hQ_fw.symm⟩).symm
    dsimp only [Q_T2] at h1; rw [hQT2_eq, IsCoprime.mul_right_iff, IsCoprime.mul_right_iff] at h1; exact h1.1.2
  have hcop_12 : IsCoprime f_w A2 := (isCoprime_of_dvd_right' hcop_fw_M hMsqf_dvd_M).pow_right
  have hcop_13 : IsCoprime f_w A3 := hcop_fw_QgT.pow_right
  have hcop_14 : IsCoprime f_w A4 :=
    ((isCoprime_C_right (pow_ne_zero 2 hc) f_w).mul_right
      (isCoprime_of_dvd_right' hcop_fw_M hMpow_dvd_M).pow_right).mul_right hcop_fw_QbT.pow_right
  have hcop_23 : IsCoprime A2 A3 := (isCoprime_of_dvd_right' hcop_gM hMsqf_dvd_M).symm.pow_left.pow_right
  have hcop_24 : IsCoprime A2 A4 :=
    ((isCoprime_C_right (pow_ne_zero 2 hc) _).mul_right
      (isCoprime_sqfPart_powPart M).pow_left.pow_right).mul_right hcop_sqfM_b.pow_left.pow_right
  have hcop_34 : IsCoprime A3 A4 :=
    ((isCoprime_C_right (pow_ne_zero 2 hc) _).mul_right
      (isCoprime_of_dvd_right' hcop_gM hMpow_dvd_M).pow_left.pow_right).mul_right
      (isCoprime_comp_X_sq hcop_gb).pow_left.pow_right
  obtain ⟨U1, hU1⟩ : ∃ U1 : F[X], f_w ∣ (A2 * A3 * A4) * U1 - Nw := by
    obtain ⟨x, y, hxy⟩ := (hcop_12.mul_right hcop_13).mul_right hcop_14
    exact ⟨y * Nw, -(x * Nw), by have hm := congrArg (· * Nw) hxy; linear_combination hm⟩
  obtain ⟨U2, hU2⟩ : ∃ U2 : F[X], A2 ∣ (f_w * A3 * A4) * U2 - Nw := by
    obtain ⟨x, y, hxy⟩ := (hcop_12.symm.mul_right hcop_23).mul_right hcop_24
    exact ⟨y * Nw, -(x * Nw), by have hm := congrArg (· * Nw) hxy; linear_combination hm⟩
  obtain ⟨U3, hU3⟩ : ∃ U3 : F[X], A3 ∣ (f_w * A2 * A4) * U3 - Nw := by
    obtain ⟨x, y, hxy⟩ := (hcop_13.symm.mul_right hcop_23.symm).mul_right hcop_34
    exact ⟨y * Nw, -(x * Nw), by have hm := congrArg (· * Nw) hxy; linear_combination hm⟩
  obtain ⟨U4, hU4⟩ : ∃ U4 : F[X], A4 ∣ (f_w * A2 * A3) * U4 - Nw := by
    obtain ⟨x, y, hxy⟩ := (hcop_14.symm.mul_right hcop_24.symm).mul_right hcop_34.symm
    exact ⟨y * Nw, -(x * Nw), by have hm := congrArg (· * Nw) hxy; linear_combination hm⟩
  have hD_eq : Ftw * N1 ^ 2 = f_w * A2 * A3 * A4 := by
    have hN1_eq : N1 = M ^ 2 * (C c * QgT * QbT) := by
      dsimp only [N1, QgT, QbT]; rw [hasseDeriv_one_mul_cube, hQT2_eq]
    dsimp only [Ftw, A2, A3, A4]; rw [hN1_eq, (sqfPart_mul_powPart hM).symm, map_pow]; ring
  have hpf4 : resInfty Nw (Ftw * N1 ^ 2) =
      resInfty U1 f_w + resInfty U2 A2 + resInfty U3 A3 + resInfty U4 A4 := by
    let idxA : Fin 4 → F[X] := fun i ↦ match i with | 0 => f_w | 1 => A2 | 2 => A3 | 3 => A4
    let idxU : Fin 4 → F[X] := fun i ↦ match i with | 0 => U1 | 1 => U2 | 2 => U3 | 3 => U4
    have hA_ne : ∀ i : Fin 4, idxA i ≠ 0 := fun i ↦ by
      fin_cases i
      · exact hfw_mon_deg.1.ne_zero
      · exact ((sqfPart_monic M).pow 7).ne_zero
      · exact ((monic_comp_X_sq hQgood_mon).pow 2).ne_zero
      · exact mul_ne_zero (mul_ne_zero (Polynomial.C_ne_zero.mpr (pow_ne_zero 2 hc))
          ((powPart_monic M).pow 7).ne_zero) ((monic_comp_X_sq hQbad_mon).pow 2).ne_zero
    have hA_cop : ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)).Pairwise
        (fun i j ↦ IsCoprime (idxA i) (idxA j)) := by
      intro i _ j _ hne
      fin_cases i <;> fin_cases j <;> simp only [idxA, ne_eq, not_true_eq_false] at hne ⊢
      · exact hcop_12
      · exact hcop_13
      · exact hcop_14
      · exact hcop_12.symm
      · exact hcop_23
      · exact hcop_24
      · exact hcop_13.symm
      · exact hcop_23.symm
      · exact hcop_34
      · exact hcop_14.symm
      · exact hcop_24.symm
      · exact hcop_34.symm
    have he0 : (Finset.univ : Finset (Fin 4)).erase 0 = {1, 2, 3} := by decide
    have he1 : (Finset.univ : Finset (Fin 4)).erase 1 = {0, 2, 3} := by decide
    have he2 : (Finset.univ : Finset (Fin 4)).erase 2 = {0, 1, 3} := by decide
    have he3 : (Finset.univ : Finset (Fin 4)).erase 3 = {0, 1, 2} := by decide
    have hA_dvd : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
        idxA i ∣ (∏ j ∈ (Finset.univ : Finset (Fin 4)).erase i, idxA j) * idxU i - Nw := by
      intro i _; fin_cases i
      · change idxA 0 ∣ (∏ j ∈ (Finset.univ : Finset (Fin 4)).erase 0, idxA j) * idxU 0 - Nw
        rw [he0]; simpa [idxA, idxU, mul_assoc] using hU1
      · change idxA 1 ∣ (∏ j ∈ (Finset.univ : Finset (Fin 4)).erase 1, idxA j) * idxU 1 - Nw
        rw [he1]; simpa [idxA, idxU, mul_assoc] using hU2
      · change idxA 2 ∣ (∏ j ∈ (Finset.univ : Finset (Fin 4)).erase 2, idxA j) * idxU 2 - Nw
        rw [he2]; simpa [idxA, idxU, mul_assoc] using hU3
      · change idxA 3 ∣ (∏ j ∈ (Finset.univ : Finset (Fin 4)).erase 3, idxA j) * idxU 3 - Nw
        rw [he3]; simpa [idxA, idxU, mul_assoc] using hU4
    have hpf := resInfty_partial_fraction_finset Finset.univ idxA idxU Nw (fun i _ ↦ hA_ne i) hA_cop hA_dvd
    rw [show (∏ i : Fin 4, idxA i) = Ftw * N1 ^ 2 by rw [hD_eq, Fin.prod_univ_four],
      Fin.sum_univ_four] at hpf
    simpa [idxA, idxU, add_assoc] using hpf
  -- (1) Infinity term (unified odd and even `m`!):
  have hInf_eq : resInfty Nw (Ftw * N1 ^ 2) = C_inf_F := by
    rw [hCinf_eq]
    have hNw_rw : Nw = Polynomial.X ^ 3 * (N2 ^ 3 + N1 * N2 * N3 + N1 ^ 2 * Polynomial.hasseDeriv 4 Ftw) := by
      simp only [Nw, Ftw, f_w, N1, N2, N3,
        hasseDeriv_mul_cube_add_fourPowComp r M w (Or.inl rfl),
        hasseDeriv_mul_cube_add_fourPowComp r M w (Or.inr (Or.inl rfl)),
        hasseDeriv_mul_cube_add_fourPowComp r M w (Or.inr (Or.inr rfl))]
    rw [hNw_rw]
    by_cases heven : Even (r.natDegree - M.natDegree)
    · have hdiff : (w - w0).degree <
          ((((r.natDegree - M.natDegree + 3) / 4) -
            (((r.natDegree + M.natDegree) / 2 - 1 -
              (evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r)).natDegree) + 1) : ℕ) :
            WithBot ℕ) := by
        have hwsub : w - w0 = Q_fr * v := by simp [w]
        rw [hwsub]
        simpa only [D, e_inf, heven, ↓reduceIte] using hv
      exact resInfty_twisted_const_even hr hM hlt heven hQu_ne hw0 hw_deg hdiff
    · have hodd : Odd (r.natDegree - M.natDegree) := Nat.not_even_iff_odd.mp heven
      have hw_res := resInfty_twisted_const hr hM hlt hodd hw_deg
      have hw0_res := resInfty_twisted_const hr hM hlt hodd hw0
      -- Compare both `f_w` and `f0` against `r` via `resInfty_twisted_const`!
      have h0_eq : resInfty (Polynomial.X ^ 3 * (N2 ^ 3 + N1 * N2 * N3)) (f0 * M ^ 3 * N1 ^ 2) =
          resInfty (Polynomial.X ^ 3 * (N2 ^ 3 + N1 * N2 * N3)) (r * M ^ 3 * N1 ^ 2) := by
        have hN1_ne : N1 ≠ 0 := by
          obtain ⟨hQT2_mon, _⟩ := Q_T2_monic_of_odd_sub hr hM hlt hodd
          rw [show N1 = M ^ 2 * Q_T2 from hasseDeriv_one_mul_cube r M]
          exact mul_ne_zero (hM.pow 2).ne_zero hQT2_mon.ne_zero
        have hf0_mon := (monic_add_M_mul_fourPowComp hr hM hlt hw0).1
        have hFt0_mon : (f0 * M ^ 3).Monic := hf0_mon.mul (hM.pow 3)
        have hFt0_deg : (f0 * M ^ 3).natDegree = r.natDegree + 3 * M.natDegree := by
          rw [Polynomial.natDegree_mul hf0_mon.ne_zero (hM.pow 3).ne_zero, Polynomial.natDegree_pow,
            (monic_add_M_mul_fourPowComp hr hM hlt hw0).2]
        have hsplit0 : Polynomial.X ^ 3 * (N2 ^ 3 + N1 * N2 * N3 + N1 ^ 2 * Polynomial.hasseDeriv 4 (f0 * M ^ 3)) =
            Polynomial.X ^ 3 * Polynomial.hasseDeriv 4 (f0 * M ^ 3) * N1 ^ 2 +
              Polynomial.X ^ 3 * (N2 ^ 3 + N1 * N2 * N3) := by ring
        have hres0 : resInfty (Polynomial.X ^ 3 * (N2 ^ 3 + N1 * N2 * N3 +
              N1 ^ 2 * Polynomial.hasseDeriv 4 (f0 * M ^ 3))) (f0 * M ^ 3 * N1 ^ 2) =
            ((Nat.choose (r.natDegree + 3 * M.natDegree) 4 : ℕ) : F) +
              resInfty (Polynomial.X ^ 3 * (N2 ^ 3 + N1 * N2 * N3)) (f0 * M ^ 3 * N1 ^ 2) := by
          rw [hsplit0, resInfty_add_left, resInfty_mul_right_cancel (pow_ne_zero 2 hN1_ne),
            resInfty_X_cube_hasseDeriv_four hFt0_mon, hFt0_deg]
        exact add_left_cancel (hres0.symm.trans hw0_res)
      rw [h0_eq]; exact hw_res
  -- (2) `A4` freezing:
  have hA4_eq : resInfty U4 A4 = resInfty U4_0 A4 :=
    resInfty_A4_const' hM hc hcop hQT2_eq hcop_gb hcop_gM hcop_sqfM_b hP2_dvd hQ_dvd hcop0 hU4_0_raw hU4
  -- (3) `A3` local cube law + Frobenius descent:
  have hU3_eq : A3 ∣ f_w * M ^ 7 * (C c * QbT) ^ 2 * U3 - Nw := by
    have hfac : f_w * M ^ 7 * (C c * QbT) ^ 2 = f_w * A2 * A4 := by
      dsimp only [A2, A4]; rw [(sqfPart_mul_powPart hM).symm, mul_pow, map_pow]; ring
    rw [hfac]; exact hU3
  have hA3_local := resInfty_Q_good_twisted' hc hQT2_eq hcop_gb hcop_gM hsplitG
    (fun β _ ↦ sqrtL_sq β) (fun β _ ↦ hu β) (fun β _ ↦ hγ β) hw_ne hU3_eq
  let sum_L : L := ∑ β ∈ rootsG, γ_val β / (w.eval₂ ι β + u_val β)
  let y_S_L : L := ∑ β ∈ rootsG,
    sqrtL β * (N2.eval₂ ι (sqrtL β)) ^ 2 / (N3.eval₂ ι (sqrtL β) * Ftw.eval₂ ι (sqrtL β))
  have hpow_comm : ∀ (x : L) (k : ℕ), (x ^ k) ^ (2 ^ a) = (x ^ (2 ^ a)) ^ k := fun x k ↦ by
    rw [← pow_mul, mul_comm, pow_mul]
  have ht₀_frob : ∀ β : L, (sqrtL β) ^ (2 ^ a) = sqrtL (β ^ (2 ^ a)) := fun β ↦ sqrtL_pow_two_pow a β
  have hu_frob : ∀ β, (u_val β) ^ (2 ^ a) = u_val (β ^ (2 ^ a)) := fun β ↦ by
    apply sq_injective_char2
    rw [← pow_mul, mul_comm (2 ^ a) 2, pow_mul, hu β, hu (β ^ (2 ^ a)),
      div_pow, ← eval₂_pow_two_pow hcard, ← eval₂_pow_two_pow hcard, ht₀_frob β]
  have hγ_frob : ∀ β, (γ_val β) ^ (2 ^ a) = γ_val (β ^ (2 ^ a)) := fun β ↦ by
    apply sq_injective_char2
    rw [← pow_mul, mul_comm (2 ^ a) 2, pow_mul, hγ β, hγ (β ^ (2 ^ a)),
      div_pow, mul_pow, hpow_comm _ 3, hpow_comm _ 2, hpow_comm _ 4,
      ← eval₂_pow_two_pow hcard, ← eval₂_pow_two_pow hcard, ← eval₂_pow_two_pow hcard, ht₀_frob β]
  have hsum_fixed : sum_L ^ (2 ^ a) = sum_L := by
    refine sum_pow_two_pow_eq_self_of_equivariant a hrootsG_frob _ fun β _ ↦ ?_
    rw [div_pow, add_pow_two_pow, hγ_frob β, ← eval₂_pow_two_pow hcard, hu_frob β]
  have hyS_fixed : y_S_L ^ (2 ^ a) = y_S_L := by
    refine sum_pow_two_pow_eq_self_of_equivariant a hrootsG_frob _ fun β _ ↦ ?_
    rw [div_pow, mul_pow, mul_pow, hpow_comm _ 2, ht₀_frob β,
      ← eval₂_pow_two_pow hcard, ← eval₂_pow_two_pow hcard, ← eval₂_pow_two_pow hcard, ht₀_frob β]
  obtain ⟨sum_F, hsum_F⟩ := exists_algebraMap_of_pow_two_pow_eq' hcard hsum_fixed
  obtain ⟨y_S_F, hyS_F⟩ := exists_algebraMap_of_pow_two_pow_eq' hcard hyS_fixed
  have hA3_F : resInfty U3 A3 = sum_F ^ 2 + (y_S_F ^ 2 + y_S_F) := by
    apply ι.injective; change ι (resInfty U3 A3) = ι (sum_F ^ 2 + (y_S_F ^ 2 + y_S_F))
    rw [map_add, map_add, map_pow, map_pow, hsum_F, hyS_F]; exact hA3_local
  -- (4) `f_w` + `A2` term -> `delta2Roots (f_w * M_odd)` + `C_1_F` + `y_M ^ 2 + y_M`!
  have hf_roots_card : (f_w.map ι).roots.card = f_w.natDegree := by
    rw [← hfw_mon_deg.1.natDegree_map ι]
    exact (Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits _)).symm
  let l_f : List L := (f_w.map ι).roots.toList
  have hl_f_len : l_f.length = f_w.natDegree := by rw [Multiset.length_toList, hf_roots_card]
  let α : Fin f_w.natDegree → L := fun i ↦ l_f.get (i.cast hl_f_len.symm)
  have hsplit_f : f_w.map ι = ∏ i : Fin f_w.natDegree, (Polynomial.X - C (α i)) := by
    have hprod_ms : f_w.map ι = ((f_w.map ι).roots.map (fun r ↦ Polynomial.X - C r)).prod :=
      (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hfw_mon_deg.1.map ι)
        (by rw [hf_roots_card, hfw_mon_deg.1.natDegree_map])).symm
    rw [hprod_ms, show (f_w.map ι).roots = (l_f : Multiset L) from (Multiset.coe_toList _).symm,
      Multiset.map_coe, Multiset.prod_coe]
    have hfin : (l_f.map (fun r ↦ Polynomial.X - C r)).prod =
        ∏ i : Fin l_f.length, (Polynomial.X - C (l_f.get i)) := by
      rw [← List.prod_ofFn]; congr 1; apply List.ext_getElem <;> simp
    rw [hfin]; exact Fintype.prod_equiv (finCongr hl_f_len) _ _ (fun i ↦ by simp [α])
  have hU1_rw : f_w ∣ M ^ 3 * (Polynomial.hasseDeriv 1 Ftw) ^ 2 * U1 - Nw := by
    have hfac : M ^ 3 * (Polynomial.hasseDeriv 1 Ftw) ^ 2 = A2 * A3 * A4 := by
      dsimp only [Ftw, f_w, A2, A3, A4]
      rw [hasseDeriv_mul_cube_add_fourPowComp r M w (Or.inl rfl), hasseDeriv_one_mul_cube,
        hQT2_eq, (sqfPart_mul_powPart hM).symm, mul_pow, map_pow]; ring
    rw [hfac]; exact hU1
  have hU2_rw : M_sqf ^ 7 ∣
      f_w * M_pow ^ 7 * (M * Polynomial.derivative f_w + Polynomial.derivative M * f_w) ^ 2 * U2 - Nw := by
    have hfac : f_w * M_pow ^ 7 * (M * Polynomial.derivative f_w + Polynomial.derivative M * f_w) ^ 2 =
        f_w * A3 * A4 := by
      dsimp only [f_w, A3, A4]; rw [Q_T2_add_M_mul_fourPowComp r M w, hQT2_eq, mul_pow, map_pow]; ring
    rw [hfac]; exact hU2
  have hAB := resInfty_f_add_Msqf_twisted' hM hcop hP2_dvd hQ_dvd rfl hfw_mon_deg.1 hsep
    hsplit_f hsplit_Modd hU1_rw hU2_rw
  let rootsMsqf := (M_sqf.map ι).roots.toFinset
  let y_M_L : L := ∑ γ ∈ rootsMsqf,
    γ * ((Polynomial.hasseDeriv 1 f_w).eval₂ ι γ / f_w.eval₂ ι γ +
      (Polynomial.hasseDeriv 2 M).eval₂ ι γ / (Polynomial.hasseDeriv 1 M).eval₂ ι γ)
  have hyM_fixed : y_M_L ^ (2 ^ a) = y_M_L := by
    refine sum_pow_two_pow_eq_self_of_equivariant a
      (fun γ hγ ↦ frob_mem_roots_toFinset hcard (sqfPart_monic M).ne_zero hγ) _ fun γ _ ↦ ?_
    rw [mul_pow, add_pow_two_pow, div_pow, div_pow,
      ← eval₂_pow_two_pow hcard, ← eval₂_pow_two_pow hcard,
      ← eval₂_pow_two_pow hcard, ← eval₂_pow_two_pow hcard]
  obtain ⟨y_M_F, hyM_F⟩ := exists_algebraMap_of_pow_two_pow_eq' hcard hyM_fixed
  let G := f_w * M_odd
  have hG_mon : G.Monic := hfw_mon_deg.1.mul hModd_mon
  have hcop_fw_Modd : IsCoprime f_w M_odd :=
    isCoprime_of_dvd_right' hcop_fw_M ⟨halfPowPart M ^ 2, hM_odd_half.symm⟩
  have hG_sep : G.Separable := hsep.mul hModd_sep hcop_fw_Modd
  have hG_deg : G.natDegree = f_w.natDegree + M_odd.natDegree :=
    Polynomial.natDegree_mul hfw_mon_deg.1.ne_zero hModd_mon.ne_zero
  let β_G : Fin G.natDegree → L := fun k ↦ Fin.append α γ_odd (k.cast hG_deg)
  have hsplit_G : G.map ι = ∏ k : Fin G.natDegree, (Polynomial.X - C (β_G k)) := by
    conv_lhs => rw [show G = f_w * M_odd from rfl, Polynomial.map_mul, hsplit_f, hsplit_Modd]
    symm
    calc ∏ k : Fin G.natDegree, (Polynomial.X - C (β_G k))
        = ∏ k : Fin (f_w.natDegree + M_odd.natDegree), (Polynomial.X - C (Fin.append α γ_odd k)) :=
          Fintype.prod_equiv (finCongr hG_deg) _ _ (fun _ ↦ rfl)
      _ = (∏ i : Fin f_w.natDegree, (Polynomial.X - C (Fin.append α γ_odd (Fin.castAdd _ i)))) *
            (∏ j : Fin M_odd.natDegree, (Polynomial.X - C (Fin.append α γ_odd (Fin.natAdd _ j)))) :=
          Fin.prod_univ_add _
      _ = (∏ i : Fin f_w.natDegree, (Polynomial.X - C (α i))) *
            (∏ j : Fin M_odd.natDegree, (Polynomial.X - C (γ_odd j))) := by
          simp only [Fin.append_left, Fin.append_right]
  have hdelta_G : delta2Roots β_G = delta2Roots (Fin.append α γ_odd) := by
    unfold delta2Roots
    refine Finset.sum_bij (fun p _ ↦ (p.1.cast hG_deg, p.2.cast hG_deg))
      (fun p hp ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Fin.lt_def.mpr (Finset.mem_filter.mp hp).2)
      (fun p₁ _ p₂ _ heq ↦ by simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_cast] at heq; exact Prod.ext (Fin.ext heq.1) (Fin.ext heq.2))
      (fun q hq ↦ ⟨(q.1.cast hG_deg.symm, q.2.cast hG_deg.symm),
        by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Fin.lt_def.mpr (Finset.mem_filter.mp hq).2,
        by ext <;> simp⟩)
      (fun _ _ ↦ rfl)
  let d_G : F := const_F + sum_F ^ 2 + ((y_S_F + y_M_F) ^ 2 + (y_S_F + y_M_F))
  have hd_G : ι d_G = delta2Roots β_G := by
    have hpf_rearr : resInfty U1 f_w + resInfty U2 A2 =
        C_inf_F + resInfty U4_0 A4 + (sum_F ^ 2 + (y_S_F ^ 2 + y_S_F)) := by
      have h1 := hpf4; rw [hInf_eq, hA4_eq, hA3_F] at h1
      have h2F : (2 : F) = 0 := CharTwo.two_eq_zero
      linear_combination h1.symm - (resInfty U4_0 A4 + (sum_F ^ 2 + (y_S_F ^ 2 + y_S_F))) * h2F
    have hAB' : ι (resInfty U1 f_w + resInfty U2 A2) =
        delta2Roots (Fin.append α γ_odd) + ι C_1_F + (ι y_M_F ^ 2 + ι y_M_F) := by
      rw [hC1_F, hyM_F]; dsimp only [y_M_L, rootsMsqf, M_sqf, ι]
      have hdeg_raw : (r + M * fourPowComp (w0 + Q_fr * v)).natDegree = r.natDegree := hfw_mon_deg.2
      simpa only [hdeg_raw] using hAB
    rw [hpf_rearr] at hAB'; rw [hdelta_G]
    have h2L : (2 : L) = 0 := CharTwo.two_eq_zero
    simp only [d_G, const_F, map_add, map_pow] at hAB' ⊢
    linear_combination hAB' + (ι C_1_F + ι y_M_F ^ 2 + ι y_M_F + ι y_S_F * ι y_M_F) * h2L
  refine ⟨sum_F, hsum_F, ?_⟩
  have hmoeb_G := moebius_eq_neg_one_pow_mul_psi2 hcard hG_mon hG_sep hsplit_G hd_G
  have hmoeb_mul : moebius G = moebius f_w * moebius M_odd := hcop_fw_Modd.isRelPrime.moebius_mul
  have hModd_sq : moebius M_odd * moebius M_odd = 1 := by
    rcases moebius_eq_one_or_neg_one_of_squarefree hModd_mon hModd_sqf with h | h <;> simp [M_odd, h]
  have hpsi : psi2 a d_G = psi2 a const_F * psi2 a sum_F := by
    simp only [d_G]
    rw [psi2_add a (const_F + sum_F ^ 2) _ (pow_two_pow_eq_self_of_card hcard _)
        (pow_two_pow_eq_self_of_card hcard _),
      psi2_artin_schreier a (y_S_F + y_M_F) (pow_two_pow_eq_self_of_card hcard _), mul_one,
      psi2_add a const_F (sum_F ^ 2) (pow_two_pow_eq_self_of_card hcard _)
        (pow_two_pow_eq_self_of_card hcard _),
      psi2_sq a sum_F (pow_two_pow_eq_self_of_card hcard _)]
  have hG_deg' : G.natDegree = r.natDegree + M_odd.natDegree := by rw [hG_deg, hfw_mon_deg.2]
  rw [hmoeb_mul, hG_deg', hpsi] at hmoeb_G
  calc moebius f_w = (moebius f_w * moebius M_odd) * moebius M_odd := by rw [mul_assoc, hModd_sq, mul_one]
    _ = ((-1 : ℤ) ^ (r.natDegree + M_odd.natDegree) * (psi2 a const_F * psi2 a sum_F)) *
          moebius M_odd := by rw [hmoeb_G]
    _ = ε * psi2 a sum_F := by simp only [ε]; ring

/-- If coprimality with `Q_bad(X^2)` fails at `w0`, then `moebius (r + M * fourPowComp (w0 + Q_fr * v)) = 0`
for EVERY `v`. -/
private lemma moebius_M_twisted_eq_zero_of_not_coprime_Qbad {F : Type*} [Field F] [Finite F] [CharP F 2]
    {r M Q_fr w0 v : F[X]} (hM : M.Monic) (hcop : IsCoprime r M)
    (hQu_ne : evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r) ≠ 0)
    (hQ_dvd :
      powPart (C (evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r)).leadingCoeff⁻¹ *
          evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r)) *
        normalize (EuclideanDomain.gcd
          (sqfPart (C (evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r)).leadingCoeff⁻¹ *
            evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r)))
          (evenPart ((powPart M) ^ 2))) ∣ Q_fr)
    (hnotcop0 : ¬ IsCoprime (r + M * fourPowComp w0)
      ((powPart (C (evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r)).leadingCoeff⁻¹ *
          evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r)) *
        normalize (EuclideanDomain.gcd
          (sqfPart (C (evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r)).leadingCoeff⁻¹ *
            evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r)))
          (evenPart ((powPart M) ^ 2)))).comp (Polynomial.X ^ 2))) :
    moebius (r + M * fourPowComp (w0 + Q_fr * v)) = 0 := by
  set Q_T2 := M * Polynomial.derivative r + Polynomial.derivative M * r
  set Q_u := evenPart Q_T2
  set c := Q_u.leadingCoeff
  have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQu_ne
  set Q_u_mon := C c⁻¹ * Q_u
  set Q_sqf := sqfPart Q_u_mon
  set Q_pow := powPart Q_u_mon
  set g := normalize (EuclideanDomain.gcd Q_sqf (evenPart ((powPart M) ^ 2)))
  set Q_bad := Q_pow * g
  set Q_good := Q_sqf / g
  have hQgb : Q_good * Q_bad = Q_u_mon := (isCoprime_Q_good_M_props hM hcop hQu_ne).1
  have hQT2_eq : Q_T2 = C c * Q_good.comp (Polynomial.X ^ 2) * Q_bad.comp (Polynomial.X ^ 2) := by
    have hQu_eq : Q_u = C c * Q_good * Q_bad := by
      rw [mul_assoc, hQgb, show Q_u_mon = C c⁻¹ * Q_u from rfl, ← mul_assoc, ← map_mul,
        mul_inv_cancel₀ hc, map_one, one_mul]
    rw [show Q_T2 = M * Polynomial.derivative r + Polynomial.derivative M * r from rfl,
      Q_T2_eq_evenPart_comp_X_sq r M,
      show evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r) = Q_u from rfl,
      hQu_eq, Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.C_comp]
  set f0 := r + M * fourPowComp w0
  set f_w := r + M * fourPowComp (w0 + Q_fr * v)
  have hQb_diff : Q_bad.comp (Polynomial.X ^ 2) ∣ f_w - f0 := by
    rw [show f_w - f0 = M * (fourPowComp (w0 + Q_fr * v) - fourPowComp w0) by simp only [f_w, f0]; ring]
    exact ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans
      (comp_X_sq_sq_dvd_fourPowComp_sub hQ_dvd)).trans (dvd_mul_left _ _)
  have hnotcop_w : ¬ IsCoprime f_w (Q_bad.comp (Polynomial.X ^ 2)) := by
    intro hcop_w
    exact hnotcop0 (isCoprime_of_dvd_sub hcop_w (by
      obtain ⟨q, hq⟩ := hQb_diff; exact ⟨-q, by linear_combination -hq⟩))
  apply moebius_eq_zero_of_not_separable
  intro hsep
  have hcop_fw_M : IsCoprime f_w M := isCoprime_of_dvd_sub hcop ⟨fourPowComp (w0 + Q_fr * v), by simp [f_w]⟩
  have h1 : IsCoprime f_w (M * Polynomial.derivative f_w) := hcop_fw_M.mul_right hsep
  have hQ_fw : M * Polynomial.derivative f_w + Polynomial.derivative M * f_w = Q_T2 :=
    Q_T2_add_M_mul_fourPowComp r M (w0 + Q_fr * v)
  have h2 : IsCoprime f_w Q_T2 :=
    (isCoprime_of_dvd_sub h1.symm ⟨Polynomial.derivative M, by linear_combination hQ_fw.symm⟩).symm
  rw [hQT2_eq, IsCoprime.mul_right_iff] at h2
  exact hnotcop_w h2.2

/-- **Unified Odd/Even-`m` Frobenius-Equivariant `M`-Twisted Sub-Fibre Freezing Theorem (for Sum 3)**:
works uniformly for BOTH odd and even `m = r.natDegree - M.natDegree` (only requiring `Q_u ≠ 0`),
uses canonical `sqrtL`, and exposes Frobenius equivariance of `u_val, γ_val` and `M(sqrtL β) ≠ 0`. -/
private theorem moebius_M_twisted_subfibre_eq_psi2_equivariant
    {F L : Type*} [Field F] [Finite F] [CharP F 2]
    {a : ℕ} (hcard : Nat.card F = 2 ^ a) [Field L] [Algebra F L] [IsAlgClosed L]
    {r M Q_fr w0 : F[X]} (hr : r.Monic) (hM : M.Monic) (hcop : IsCoprime r M)
    (hlt : M.natDegree < r.natDegree)
    (hQu_ne : evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r) ≠ 0)
    (hQ_dvd :
      powPart (C (evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r)).leadingCoeff⁻¹ *
          evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r)) *
        normalize (EuclideanDomain.gcd
          (sqfPart (C (evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r)).leadingCoeff⁻¹ *
            evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r)))
          (evenPart ((powPart M) ^ 2))) ∣ Q_fr)
    (hw0 : w0.degree < (((r.natDegree - M.natDegree + 3) / 4 : ℕ) : WithBot ℕ))
    (hcop0 : IsCoprime (r + M * fourPowComp w0)
      ((powPart (C (evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r)).leadingCoeff⁻¹ *
          evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r)) *
        normalize (EuclideanDomain.gcd
          (sqfPart (C (evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r)).leadingCoeff⁻¹ *
            evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r)))
          (evenPart ((powPart M) ^ 2)))).comp (Polynomial.X ^ 2))) :
    let Q_T2 := M * Polynomial.derivative r + Polynomial.derivative M * r
    let Q_u := evenPart Q_T2
    let Q_u_mon := C Q_u.leadingCoeff⁻¹ * Q_u
    let M_pow_u := evenPart ((powPart M) ^ 2)
    let Q_sqf := sqfPart Q_u_mon
    let g := normalize (EuclideanDomain.gcd Q_sqf M_pow_u)
    let Q_good := Q_sqf / g
    let D := (r.natDegree - M.natDegree + 3) / 4
    let e_inf := if Even (r.natDegree - M.natDegree) then
      (r.natDegree + M.natDegree) / 2 - 1 - Q_u.natDegree + 1 else 0
    let rootsG := (Q_good.map (algebraMap F L)).roots.toFinset
    ∃ (ε : ℤ) (γ_val u_val : L → L),
      (ε = 1 ∨ ε = -1) ∧
      (Q_good.map (algebraMap F L) = ∏ β ∈ rootsG, (Polynomial.X - C β) ∧ rootsG.card = Q_good.natDegree) ∧
      (∀ β ∈ rootsG, M.eval₂ (algebraMap F L) (sqrtL β) ≠ 0) ∧
      (∀ β ∈ rootsG, (u_val β) ^ 2 =
        r.eval₂ (algebraMap F L) (sqrtL β) / M.eval₂ (algebraMap F L) (sqrtL β)) ∧
      (∀ β ∈ rootsG, (γ_val β = 0 ↔ (W2 r M).eval₂ (algebraMap F L) (sqrtL β) = 0)) ∧
      (∀ β ∈ rootsG, (u_val β) ^ (2 ^ a) = u_val (β ^ (2 ^ a))) ∧
      (∀ β ∈ rootsG, (γ_val β) ^ (2 ^ a) = γ_val (β ^ (2 ^ a))) ∧
      ∀ v : F[X], (Q_fr * v).degree < (((D - e_inf : ℕ) : WithBot ℕ)) →
        let w := w0 + Q_fr * v
        let f_w := r + M * fourPowComp w
        (f_w.Monic ∧ f_w.natDegree = r.natDegree) ∧
        (f_w.Separable ↔ ∀ β ∈ rootsG, w.eval₂ (algebraMap F L) β + u_val β ≠ 0) ∧
        (f_w.Separable → ∃ sum_F : F,
          algebraMap F L sum_F = ∑ β ∈ rootsG, γ_val β / (w.eval₂ (algebraMap F L) β + u_val β) ∧
          moebius f_w = ε * psi2 a sum_F) := by
  have : CharP L 2 := charP_two_of_algebra' F
  let ι : F →+* L := algebraMap F L
  set Q_T2 := M * Polynomial.derivative r + Polynomial.derivative M * r
  set Q_u := evenPart Q_T2
  set c : F := Q_u.leadingCoeff
  have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQu_ne
  set Q_u_mon := C c⁻¹ * Q_u
  set M_sqf := sqfPart M
  set M_pow := powPart M
  set M_odd := oddMultPart M
  set M_powOdd := powOddMultPart M
  set M_pow_u := evenPart (M_pow ^ 2)
  set Q_sqf := sqfPart Q_u_mon
  set Q_pow := powPart Q_u_mon
  set g := normalize (EuclideanDomain.gcd Q_sqf M_pow_u)
  set Q_bad := Q_pow * g
  set Q_good := Q_sqf / g
  have hprops := isCoprime_Q_good_M_props hM hcop hQu_ne
  have hQgb : Q_good * Q_bad = Q_u_mon := hprops.1
  have hQgood_mon : Q_good.Monic := hprops.2.1
  have hQbad_mon : Q_bad.Monic := hprops.2.2.1
  have hQgood_sqf : Squarefree Q_good := hprops.2.2.2.1
  have hcop_gb : IsCoprime Q_good Q_bad := hprops.2.2.2.2.1
  have hcop_gM : IsCoprime (Q_good.comp (Polynomial.X ^ 2)) M := hprops.2.2.2.2.2.1
  have hcop_sqfM_b : IsCoprime M_sqf (Q_bad.comp (Polynomial.X ^ 2)) := hprops.2.2.2.2.2.2.1
  have hP2_dvd : ∀ P ∈ primes F, P ∣ M_pow → P ^ 2 ∣ Q_bad.comp (Polynomial.X ^ 2) := hprops.2.2.2.2.2.2.2
  have hQT2_eq : Q_T2 = C c * Q_good.comp (Polynomial.X ^ 2) * Q_bad.comp (Polynomial.X ^ 2) := by
    have hQu_eq : Q_u = C c * Q_good * Q_bad := by
      rw [mul_assoc, hQgb, show Q_u_mon = C c⁻¹ * Q_u from rfl, ← mul_assoc, ← map_mul,
        mul_inv_cancel₀ hc, map_one, one_mul]
    rw [show Q_T2 = M * Polynomial.derivative r + Polynomial.derivative M * r from rfl,
      Q_T2_eq_evenPart_comp_X_sq r M,
      show evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r) = Q_u from rfl,
      hQu_eq, Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.C_comp]
  set rootsG := (Q_good.map ι).roots.toFinset
  have hsplit_card := monic_squarefree_splits_finset (L := L) hQgood_mon hQgood_sqf
  have hsplitG : Q_good.map ι = ∏ β ∈ rootsG, (Polynomial.X - C β) := hsplit_card.1
  let u_val : L → L := fun β ↦ sqrtL (r.eval₂ ι (sqrtL β) / M.eval₂ ι (sqrtL β))
  have hu : ∀ β, (u_val β) ^ 2 = r.eval₂ ι (sqrtL β) / M.eval₂ ι (sqrtL β) := fun β ↦ sqrtL_sq (L := L) _
  set N1 := Polynomial.hasseDeriv 1 (r * M ^ 3)
  set N2 := Polynomial.hasseDeriv 2 (r * M ^ 3)
  set N3 := Polynomial.hasseDeriv 3 (r * M ^ 3)
  let γ_val : L → L := fun β ↦
    sqrtL ((N2.eval₂ ι (sqrtL β)) ^ 3 / ((N3.eval₂ ι (sqrtL β)) ^ 2 * (M.eval₂ ι (sqrtL β)) ^ 4))
  have hγ : ∀ β, (γ_val β) ^ 2 =
      (N2.eval₂ ι (sqrtL β)) ^ 3 / ((N3.eval₂ ι (sqrtL β)) ^ 2 * (M.eval₂ ι (sqrtL β)) ^ 4) :=
    fun β ↦ sqrtL_sq (L := L) _
  have hpow_comm : ∀ (x : L) (k : ℕ), (x ^ k) ^ (2 ^ a) = (x ^ (2 ^ a)) ^ k := fun x k ↦ by
    rw [← pow_mul, mul_comm, pow_mul]
  have hu_frob : ∀ β, (u_val β) ^ (2 ^ a) = u_val (β ^ (2 ^ a)) := fun β ↦ by
    apply sq_injective_char2
    rw [← pow_mul, mul_comm (2 ^ a) 2, pow_mul, hu β, hu (β ^ (2 ^ a)),
      div_pow, ← eval₂_pow_two_pow hcard, ← eval₂_pow_two_pow hcard, sqrtL_pow_two_pow a β]
  have hγ_frob : ∀ β, (γ_val β) ^ (2 ^ a) = γ_val (β ^ (2 ^ a)) := fun β ↦ by
    apply sq_injective_char2
    rw [← pow_mul, mul_comm (2 ^ a) 2, pow_mul, hγ β, hγ (β ^ (2 ^ a)),
      div_pow, mul_pow, hpow_comm _ 3, hpow_comm _ 2, hpow_comm _ 4,
      ← eval₂_pow_two_pow hcard, ← eval₂_pow_two_pow hcard, ← eval₂_pow_two_pow hcard,
      sqrtL_pow_two_pow a β]
  have hM_ne_G : ∀ β ∈ rootsG, M.eval₂ ι (sqrtL β) ≠ 0 := by
    intro β hβ
    have hQg0 : (Q_good.comp (Polynomial.X ^ 2)).eval₂ ι (sqrtL β) = 0 := by
      rw [Polynomial.eval₂_comp, Polynomial.eval₂_pow, Polynomial.eval₂_X, sqrtL_sq β,
        ← Polynomial.eval_map, hsplitG, Polynomial.eval_prod]
      exact Finset.prod_eq_zero hβ (by simp)
    obtain ⟨x, y, hxy⟩ := hcop_gM
    have hev := congrArg (Polynomial.eval₂ ι (sqrtL β)) hxy
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_one, hQg0,
      mul_zero, zero_add] at hev
    intro h0; rw [h0, mul_zero] at hev; exact zero_ne_one hev
  have hQT2_zero_G : ∀ β ∈ rootsG, Q_T2.eval₂ ι (sqrtL β) = 0 := by
    intro β hβ
    have hQg0 : (Q_good.comp (Polynomial.X ^ 2)).eval₂ ι (sqrtL β) = 0 := by
      rw [Polynomial.eval₂_comp, Polynomial.eval₂_pow, Polynomial.eval₂_X, sqrtL_sq β,
        ← Polynomial.eval_map, hsplitG, Polynomial.eval_prod]
      exact Finset.prod_eq_zero hβ (by simp)
    rw [hQT2_eq]; simp [hQg0]
  have hN3_ne_G : ∀ β ∈ rootsG, N3.eval₂ ι (sqrtL β) ≠ 0 := by
    intro β hβ
    have hQg0 : (Q_good.map ι).eval β = 0 := by
      rw [hsplitG, Polynomial.eval_prod]; exact Finset.prod_eq_zero hβ (by simp)
    have hQT2_comp : Q_T2 = (C c * Q_good * Q_bad).comp (Polynomial.X ^ 2) := by
      symm; rw [Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.C_comp]; exact hQT2_eq.symm
    have hN3_ev : N3.eval₂ ι (sqrtL β) =
        (M.eval₂ ι (sqrtL β)) ^ 2 *
          (ι c * (Polynomial.derivative (Q_good.map ι)).eval β * Q_bad.eval₂ ι β) := by
      rw [show N3 = Polynomial.hasseDeriv 3 (r * M ^ 3) from rfl, hasseDeriv_three_mul_cube r M,
        Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
        show M * Polynomial.derivative r + Polynomial.derivative M * r = Q_T2 from rfl,
        hQT2_zero_G β hβ, mul_zero, add_zero, hQT2_comp, hasseDeriv_two_comp_X_sq, Polynomial.eval₂_comp]
      simp only [Polynomial.eval₂_pow, Polynomial.eval₂_X, sqrtL_sq β]
      congr 1
      rw [← Polynomial.eval_map, ← Polynomial.derivative_map, Polynomial.map_mul,
        Polynomial.map_mul, Polynomial.map_C]
      simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hQg0, mul_zero, add_zero,
        Polynomial.eval_map]
    have hGd_ne : (Polynomial.derivative (Q_good.map ι)).eval β ≠ 0 := by
      rw [hsplitG, Polynomial.derivative_prod_finset, Polynomial.eval_finsetSum, Finset.sum_eq_single β]
      · simp only [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
          sub_zero, mul_one, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C]
        rw [Finset.prod_ne_zero_iff]
        intro γ hγ; exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hγ).symm
      · intro γ _ hγβ
        rw [Polynomial.eval_mul, Polynomial.eval_prod,
          Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hγβ.symm, hβ⟩) (by simp), zero_mul]
      · intro hnot; exact absurd hβ hnot
    have hQb_ne : Q_bad.eval₂ ι β ≠ 0 := by
      obtain ⟨x, y, hxy⟩ := hcop_gb
      have hev := congrArg (Polynomial.eval₂ ι β) hxy
      have hQg0' : Q_good.eval₂ ι β = 0 := by rwa [← Polynomial.eval_map]
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_one, hQg0',
        mul_zero, zero_add] at hev
      intro h0; rw [h0, mul_zero] at hev; exact zero_ne_one hev
    rw [hN3_ev]
    exact mul_ne_zero (pow_ne_zero 2 (hM_ne_G β hβ))
      (mul_ne_zero (mul_ne_zero ((map_ne_zero ι).mpr hc) hGd_ne) hQb_ne)
  have hγ_zero_iff : ∀ β ∈ rootsG, γ_val β = 0 ↔ (W2 r M).eval₂ ι (sqrtL β) = 0 := by
    intro β hβ
    have hN2_ev : N2.eval₂ ι (sqrtL β) = (M.eval₂ ι (sqrtL β)) ^ 2 * (W2 r M).eval₂ ι (sqrtL β) := by
      rw [show N2 = Polynomial.hasseDeriv 2 (r * M ^ 3) from rfl, hasseDeriv_two_mul_cube r M,
        Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
        show M * Polynomial.derivative r + Polynomial.derivative M * r = Q_T2 from rfl,
        hQT2_zero_G β hβ, mul_zero, add_zero]
    have hMne := hM_ne_G β hβ
    have hN3ne := hN3_ne_G β hβ
    constructor
    · intro h0
      have hsq := hγ β
      rw [h0, zero_pow (by decide : 2 ≠ 0), eq_comm, div_eq_zero_iff] at hsq
      rcases hsq with h3 | hden
      · have hN2_0 : N2.eval₂ ι (sqrtL β) = 0 := eq_zero_of_pow_eq_zero h3
        rw [hN2_ev] at hN2_0
        exact (mul_eq_zero.mp hN2_0).resolve_left (pow_ne_zero 2 hMne)
      · exact absurd hden (mul_ne_zero (pow_ne_zero 2 hN3ne) (pow_ne_zero 4 hMne))
    · intro hW0
      have hsq := hγ β
      rw [hN2_ev, hW0, mul_zero, zero_pow (by decide : 3 ≠ 0), zero_div] at hsq
      exact eq_zero_of_pow_eq_zero hsq
  set f0 := r + M * fourPowComp w0
  set QgT := Q_good.comp (Polynomial.X ^ 2)
  set QbT := Q_bad.comp (Polynomial.X ^ 2)
  set A2 := M_sqf ^ 7
  set A3 := QgT ^ 2
  set A4 := C (c ^ 2) * M_pow ^ 7 * QbT ^ 2
  have hMsqf_dvd_M : M_sqf ∣ M := ⟨M_pow, (sqfPart_mul_powPart hM).symm⟩
  have hMpow_dvd_M : M_pow ∣ M := ⟨M_sqf, by rw [mul_comm, sqfPart_mul_powPart hM]⟩
  have hcop_f0_M : IsCoprime f0 M := isCoprime_of_dvd_sub hcop ⟨fourPowComp w0, by simp [f0]⟩
  have hcop_A4_base : IsCoprime A4 (f0 * A2 * A3) := by
    have hcop_c : IsCoprime (C (c ^ 2)) (f0 * A2 * A3) := (isCoprime_C_right (pow_ne_zero 2 hc) _).symm
    have hcop_Mpow : IsCoprime (M_pow ^ 7) (f0 * A2 * A3) :=
      (((isCoprime_of_dvd_right' hcop_f0_M hMpow_dvd_M).symm.mul_right
        (isCoprime_sqfPart_powPart M).symm.pow_right).mul_right
        (isCoprime_of_dvd_right' hcop_gM hMpow_dvd_M).symm.pow_right).pow_left
    have hcop_QbT : IsCoprime (QbT ^ 2) (f0 * A2 * A3) :=
      ((hcop0.symm.mul_right hcop_sqfM_b.symm.pow_right).mul_right
        (isCoprime_comp_X_sq hcop_gb).symm.pow_right).pow_left
    exact (hcop_c.mul_left hcop_Mpow).mul_left hcop_QbT
  set N0 := Polynomial.X ^ 3 * (N2 ^ 3 + N1 * N2 * N3 + N1 ^ 2 * Polynomial.hasseDeriv 4 (f0 * M ^ 3))
  obtain ⟨U4_0, hU4_0⟩ : ∃ U4_0 : F[X], A4 ∣ f0 * A2 * A3 * U4_0 - N0 := by
    obtain ⟨x, y, hxy⟩ := hcop_A4_base
    exact ⟨y * N0, -(x * N0), by have hmul := congrArg (· * N0) hxy; linear_combination hmul⟩
  obtain ⟨hModd_mon, hModd_sqf, _, _, hMpowOdd_mon, _, _, _, _⟩ := oddMultPart_props hM
  have hModd_sep : M_odd.Separable := PerfectField.separable_iff_squarefree.mpr hModd_sqf
  have hModd_roots_card : (M_odd.map ι).roots.card = M_odd.natDegree := by
    rw [← hModd_mon.natDegree_map ι]
    exact (Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits _)).symm
  let l_odd : List L := (M_odd.map ι).roots.toList
  have hl_odd_len : l_odd.length = M_odd.natDegree := by rw [Multiset.length_toList, hModd_roots_card]
  let γ_odd : Fin M_odd.natDegree → L := fun j ↦ l_odd.get (j.cast hl_odd_len.symm)
  have hsplit_Modd : M_odd.map ι = ∏ j : Fin M_odd.natDegree, (Polynomial.X - C (γ_odd j)) := by
    have hprod_ms : M_odd.map ι = ((M_odd.map ι).roots.map (fun r ↦ Polynomial.X - C r)).prod :=
      (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hModd_mon.map ι)
        (by rw [hModd_roots_card, hModd_mon.natDegree_map])).symm
    rw [hprod_ms, show (M_odd.map ι).roots = (l_odd : Multiset L) from (Multiset.coe_toList _).symm,
      Multiset.map_coe, Multiset.prod_coe]
    have hfin : (l_odd.map (fun r ↦ Polynomial.X - C r)).prod =
        ∏ i : Fin l_odd.length, (Polynomial.X - C (l_odd.get i)) := by
      rw [← List.prod_ofFn]; congr 1; apply List.ext_getElem <;> simp
    rw [hfin]; exact Fintype.prod_equiv (finCongr hl_odd_len) _ _ (fun i ↦ by simp [γ_odd])
  set rootsMsqf := (M_sqf.map ι).roots.toFinset
  set rootsModd := (M_odd.map ι).roots.toFinset
  set rootsMpowOdd := (M_powOdd.map ι).roots.toFinset
  set C_1_L : L :=
    ((Nat.choose r.natDegree 2 + r.natDegree * rootsModd.card : ℕ) : L) +
      delta2Roots γ_odd +
      (∑ γ ∈ rootsMsqf, ∑ γ' ∈ rootsModd.erase γ, γ ^ 3 / (γ + γ') ^ 3) +
      (∑ γ ∈ rootsMpowOdd, γ ^ 3 * hasseP3 (f0.map ι) γ)
  have hC1_fixed : C_1_L ^ (2 ^ a) = C_1_L := by
    obtain ⟨d_odd, hd_odd⟩ := exists_delta2_mem_base hcard hModd_mon hModd_sep hsplit_Modd
    have h1 : (((Nat.choose r.natDegree 2 + r.natDegree * rootsModd.card : ℕ) : L)) ^ (2 ^ a) =
        ((Nat.choose r.natDegree 2 + r.natDegree * rootsModd.card : ℕ) : L) := by
      rw [← map_natCast ι, ← map_pow, pow_two_pow_eq_self_of_card hcard]
    have h2 : (delta2Roots γ_odd) ^ (2 ^ a) = delta2Roots γ_odd := by
      rw [← hd_odd, ← map_pow, pow_two_pow_eq_self_of_card hcard]
    have hrootsMsqf_frob : ∀ γ ∈ rootsMsqf, γ ^ (2 ^ a) ∈ rootsMsqf := fun γ hγ ↦
      frob_mem_roots_toFinset hcard (sqfPart_monic M).ne_zero hγ
    have hrootsModd_frob : ∀ γ ∈ rootsModd, γ ^ (2 ^ a) ∈ rootsModd := fun γ hγ ↦
      frob_mem_roots_toFinset hcard hModd_mon.ne_zero hγ
    have hrootsMpowOdd_frob : ∀ γ ∈ rootsMpowOdd, γ ^ (2 ^ a) ∈ rootsMpowOdd := fun γ hγ ↦
      frob_mem_roots_toFinset hcard hMpowOdd_mon.ne_zero hγ
    have hfinj : Function.Injective (fun x : L ↦ x ^ (2 ^ a)) := fun _ _ h ↦
      pow_two_pow_injective_of_charTwo (F := F) (L := L) a h
    have h3 : (∑ γ ∈ rootsMsqf, ∑ γ' ∈ rootsModd.erase γ, γ ^ 3 / (γ + γ') ^ 3) ^ (2 ^ a) =
        ∑ γ ∈ rootsMsqf, ∑ γ' ∈ rootsModd.erase γ, γ ^ 3 / (γ + γ') ^ 3 := by
      refine sum_pow_two_pow_eq_self_of_equivariant a hrootsMsqf_frob _ fun γ _ ↦ ?_
      rw [sum_pow_two_pow]
      have himg : (rootsModd.erase γ).image (fun x ↦ x ^ (2 ^ a)) = rootsModd.erase (γ ^ (2 ^ a)) := by
        have himg_all : rootsModd.image (fun x ↦ x ^ (2 ^ a)) = rootsModd :=
          Finset.eq_of_subset_of_card_le
            (fun x hx ↦ by obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx; exact hrootsModd_frob y hy)
            (by rw [Finset.card_image_of_injective _ hfinj])
        rw [Finset.image_erase hfinj, himg_all]
      calc ∑ γ' ∈ rootsModd.erase γ, (γ ^ 3 / (γ + γ') ^ 3) ^ (2 ^ a)
          = ∑ γ' ∈ rootsModd.erase γ, (γ ^ (2 ^ a)) ^ 3 / (γ ^ (2 ^ a) + γ' ^ (2 ^ a)) ^ 3 :=
            Finset.sum_congr rfl fun γ' _ ↦ by rw [div_pow, hpow_comm _ 3, hpow_comm _ 3, add_pow_two_pow]
        _ = ∑ x ∈ (rootsModd.erase γ).image (fun y ↦ y ^ (2 ^ a)),
              (γ ^ (2 ^ a)) ^ 3 / (γ ^ (2 ^ a) + x) ^ 3 :=
            (Finset.sum_image (f := fun x ↦ (γ ^ (2 ^ a)) ^ 3 / (γ ^ (2 ^ a) + x) ^ 3)
              (fun _ _ _ _ h ↦ hfinj h)).symm
        _ = ∑ γ' ∈ rootsModd.erase (γ ^ (2 ^ a)), (γ ^ (2 ^ a)) ^ 3 / (γ ^ (2 ^ a) + γ') ^ 3 := by rw [himg]
    have h4 : (∑ γ ∈ rootsMpowOdd, γ ^ 3 * hasseP3 (f0.map ι) γ) ^ (2 ^ a) =
        ∑ γ ∈ rootsMpowOdd, γ ^ 3 * hasseP3 (f0.map ι) γ := by
      refine sum_pow_two_pow_eq_self_of_equivariant a hrootsMpowOdd_frob _ fun γ _ ↦ ?_
      unfold hasseP3
      simp only [ι, Polynomial.hasseDeriv_map, Polynomial.eval_map, mul_pow, add_pow_two_pow,
        div_pow, hpow_comm _ 3, ← eval₂_pow_two_pow hcard]
    simp only [C_1_L, add_pow_two_pow, h1, h2, h3, h4]
  obtain ⟨C_1_F, hC1_F⟩ := exists_algebraMap_of_pow_two_pow_eq' hcard hC1_fixed
  have hU4_0_raw : C (c ^ 2) * M_pow ^ 7 * QbT ^ 2 ∣
      f0 * M_sqf ^ 7 * QgT ^ 2 * U4_0 -
        Polynomial.X ^ 3 * (Polynomial.hasseDeriv 2 (f0 * M ^ 3) ^ 3 +
          Polynomial.hasseDeriv 1 (f0 * M ^ 3) * Polynomial.hasseDeriv 2 (f0 * M ^ 3) *
            Polynomial.hasseDeriv 3 (f0 * M ^ 3) +
          Polynomial.hasseDeriv 1 (f0 * M ^ 3) ^ 2 * Polynomial.hasseDeriv 4 (f0 * M ^ 3)) := by
    simpa only [A4, A2, A3, N0, N1, N2, N3, f0,
      hasseDeriv_mul_cube_add_fourPowComp r M w0 (Or.inl rfl),
      hasseDeriv_mul_cube_add_fourPowComp r M w0 (Or.inr (Or.inl rfl)),
      hasseDeriv_mul_cube_add_fourPowComp r M w0 (Or.inr (Or.inr rfl))] using hU4_0
  set C_inf_F : F :=
    ((Nat.choose (r.natDegree + 3 * M.natDegree) 4 : ℕ) : F) +
      resInfty (Polynomial.X ^ 3 * (N2 ^ 3 + N1 * N2 * N3)) (f0 * M ^ 3 * N1 ^ 2)
  set const_F : F := C_1_F + C_inf_F + resInfty U4_0 A4
  let ε : ℤ := moebius M_odd * (-1 : ℤ) ^ (r.natDegree + M_odd.natDegree) * psi2 a const_F
  have hrootsG_frob : ∀ β ∈ rootsG, β ^ (2 ^ a) ∈ rootsG := fun β hβ ↦
    frob_mem_roots_toFinset hcard hQgood_mon.ne_zero hβ
  refine ⟨ε, γ_val, u_val, ?_, hsplit_card, hM_ne_G, fun β _ ↦ hu β, hγ_zero_iff,
    fun β _ ↦ hu_frob β, fun β _ ↦ hγ_frob β, ?_⟩
  · have h1 := moebius_eq_one_or_neg_one_of_squarefree hModd_mon hModd_sqf
    have h2 : (-1 : ℤ) ^ (r.natDegree + M_odd.natDegree) = 1 ∨
        (-1 : ℤ) ^ (r.natDegree + M_odd.natDegree) = -1 := neg_one_pow_eq_or ℤ _
    have h3 := psi2_eq_one_or_neg_one a const_F
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
      simp [ε, M_odd, h1, h2, h3]
  · intro v hv
    exact moebius_M_twisted_step' hcard hr hM hcop hlt hQu_ne hc hQgood_mon hQbad_mon hQT2_eq
      hcop_gb hcop_gM hcop_sqfM_b hP2_dvd hQ_dvd hw0 hcop0 hsplitG hrootsG_frob hu hγ hM_ne_G
      hU4_0_raw hsplit_Modd hC1_F rfl hv

end EquivariantMTwistedFreezing

/-! ## §3. Region 4B — Sum 2 Bound (`sum2_rawQuads_bound`) -/

section RawQuadsAndRegion4B

/-- Uncoprime quadruple set for `region4BTerm`: `(a, b, c, d)` with `a * b + h = c * d`,
`deg a = n - d_b`, `deg b = d_b`, `deg c = n - d_d`, `deg d = d_d`. -/
private def rawQuads (F : Type*) [Field F] (h : F[X]) (n d_b d_d : ℕ) :
    Set (F[X] × F[X] × F[X] × F[X]) :=
  {q | q.1 ∈ monicOfDegree F (n - d_b) ∧
       q.2.1 ∈ monicOfDegree F d_b ∧
       q.2.2.1 ∈ monicOfDegree F (n - d_d) ∧
       q.2.2.2 ∈ monicOfDegree F d_d ∧
       q.1 * q.2.1 + h = q.2.2.1 * q.2.2.2}

private lemma rawQuads_finite (F : Type*) [Field F] [Finite F] (h : F[X]) (n d_b d_d : ℕ) :
    (rawQuads F h n d_b d_d).Finite :=
  ((monicOfDegree_finite (n - d_b)).prod
    ((monicOfDegree_finite d_b).prod
      ((monicOfDegree_finite (n - d_d)).prod (monicOfDegree_finite d_d)))).subset
    fun _ hq ↦ ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1⟩

/-- The weighted Möbius sum over `rawQuads F h n d_b d_d`. -/
private noncomputable def rawQuadSum (F : Type*) [Field F] [Finite F] (h : F[X]) (n d_b d_d : ℕ) : ℤ :=
  ∑ q ∈ (rawQuads_finite F h n d_b d_d).toFinset, moebius q.1 * moebius q.2.2.1

/-- Characteristic-2 symmetry `(a, b, c, d) ↦ (c, d, a, b)` for `rawQuadSum`. -/
private lemma rawQuadSum_symm {F : Type*} [Field F] [Finite F] [CharP F 2]
    (h : F[X]) (n d_b d_d : ℕ) :
    rawQuadSum F h n d_b d_d = rawQuadSum F h n d_d d_b := by
  unfold rawQuadSum
  refine Finset.sum_nbij (fun q ↦ (q.2.2.1, q.2.2.2, q.1, q.2.1)) ?_ ?_ ?_ ?_
  · rintro ⟨a, b, c, d⟩ hq
    rw [Set.Finite.mem_toFinset] at hq ⊢
    refine ⟨hq.2.2.1, hq.2.2.2.1, hq.1, hq.2.1, ?_⟩
    have heq : a * b + h = c * d := hq.2.2.2.2
    rw [← heq, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · rintro ⟨a₁, b₁, c₁, d₁⟩ _ ⟨a₂, b₂, c₂, d₂⟩ _ heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq; rfl
  · rintro ⟨c, d, a, b⟩ hq
    rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hq
    refine ⟨(a, b, c, d), ?_, rfl⟩
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    refine ⟨hq.2.2.1, hq.2.2.2.1, hq.1, hq.2.1, ?_⟩
    have heq : c * d + h = a * b := hq.2.2.2.2
    rw [← heq, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · intro q _; exact mul_comm _ _

/-- Exact rewrite of `region4BTerm L n h` as a double sum of `rawQuadSum` over `d_b, d_d < n - L`
with `d_b + d_d < n`. -/
private lemma region4BTerm_eq_sum_rawQuads {F : Type*} [Field F] [Finite F]
    {L n : ℕ} {h : F[X]} (hL : L < n) (hh_deg : h.degree < (n : WithBot ℕ)) :
    region4BTerm (F := F) L n h =
      ∑ d_b ∈ Finset.range (n - L),
        ∑ d_d ∈ Finset.range (n - L),
          if d_b + d_d < n then (d_b : ℤ) * (d_d : ℤ) * rawQuadSum F h n d_b d_d else 0 := by
  -- Flatten LHS to a single sigma sum over `⟨⟨f, a⟩, c⟩`.
  let M_n := (monicOfDegree_finite (F := F) n).toFinset
  let LHS_idx := (M_n.sigma fun f ↦ (monicDivisors f).filter (fun a ↦ L < a.natDegree)).sigma
    fun fa ↦ (monicDivisors (fa.1 + h)).filter (fun c ↦ L < c.natDegree ∧ n < fa.2.natDegree + c.natDegree)
  have hLHS : region4BTerm (F := F) L n h =
      ∑ x ∈ LHS_idx,
        moebius x.1.2 * ((x.1.1 / x.1.2).natDegree : ℤ) *
          (moebius x.2 * (((x.1.1 + h) / x.2).natDegree : ℤ)) := by
    unfold region4BTerm
    rw [Finset.sum_sigma, Finset.sum_sigma]
  -- Flatten RHS to a single sigma sum over `⟨(d_b, d_d), (a, b, c, d)⟩`.
  let Pairs := (Finset.range (n - L) ×ˢ Finset.range (n - L)).filter (fun p ↦ p.1 + p.2 < n)
  let RHS_idx := Pairs.sigma fun p ↦ (rawQuads_finite F h n p.1 p.2).toFinset
  have hRHS :
      (∑ d_b ∈ Finset.range (n - L),
        ∑ d_d ∈ Finset.range (n - L),
          if d_b + d_d < n then (d_b : ℤ) * (d_d : ℤ) * rawQuadSum F h n d_b d_d else 0) =
      ∑ y ∈ RHS_idx, (y.1.1 : ℤ) * (y.1.2 : ℤ) * (moebius y.2.1 * moebius y.2.2.2.1) := by
    rw [← Finset.sum_product', ← Finset.sum_filter, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    unfold rawQuadSum; rw [Finset.mul_sum]
  rw [hLHS, hRHS]
  refine Finset.sum_nbij
    (fun x ↦ ⟨((x.1.1 / x.1.2).natDegree, ((x.1.1 + h) / x.2).natDegree),
      (x.1.2, x.1.1 / x.1.2, x.2, (x.1.1 + h) / x.2)⟩)
    ?_ ?_ ?_ ?_
  · rintro ⟨⟨f, a⟩, c⟩ hx
    simp only [LHS_idx, Finset.mem_sigma, M_n, Set.Finite.mem_toFinset, Finset.mem_filter] at hx
    obtain ⟨⟨hf, ha_div, ha_gt⟩, hc_div, hc_gt, hac_gt⟩ := hx
    have hfh_mem : f + h ∈ monicOfDegree F n := by
      have hdegf : f.degree = (n : WithBot ℕ) := by rw [Polynomial.degree_eq_natDegree hf.1.ne_zero, hf.2]
      have hlt : h.degree < f.degree := hh_deg.trans_eq hdegf.symm
      refine ⟨hf.1.add_of_left hlt, ?_⟩
      rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, hf.2]
    obtain ⟨ha_mon, ha_dvd⟩ := (mem_monicDivisors hf.1.ne_zero).mp ha_div
    obtain ⟨hc_mon, hc_dvd⟩ := (mem_monicDivisors hfh_mem.1.ne_zero).mp hc_div
    have ha_le : a.natDegree ≤ n := hf.2 ▸ Polynomial.natDegree_le_of_dvd ha_dvd hf.1.ne_zero
    have hc_le : c.natDegree ≤ n := hfh_mem.2 ▸ Polynomial.natDegree_le_of_dvd hc_dvd hfh_mem.1.ne_zero
    have hb_deg : (f / a).natDegree = n - a.natDegree := by
      rw [natDegree_div_of_dvd hf.1.ne_zero ha_mon.ne_zero ha_dvd, hf.2]
    have hd_deg : ((f + h) / c).natDegree = n - c.natDegree := by
      rw [natDegree_div_of_dvd hfh_mem.1.ne_zero hc_mon.ne_zero hc_dvd, hfh_mem.2]
    have hb_mon : (f / a).Monic := monic_div_of_dvd hf.1 ha_mon ha_dvd
    have hd_mon : ((f + h) / c).Monic := monic_div_of_dvd hfh_mem.1 hc_mon hc_dvd
    have ha_eq : a * (f / a) = f := EuclideanDomain.mul_div_cancel' ha_mon.ne_zero ha_dvd
    have hc_eq : c * ((f + h) / c) = f + h := EuclideanDomain.mul_div_cancel' hc_mon.ne_zero hc_dvd
    simp only [RHS_idx, Pairs, Finset.mem_sigma, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range, Set.Finite.mem_toFinset, rawQuads, Set.mem_ofPred_eq]
    refine ⟨⟨⟨by omega, by omega⟩, by omega⟩,
      ⟨ha_mon, by omega⟩, ⟨hb_mon, rfl⟩, ⟨hc_mon, by omega⟩, ⟨hd_mon, rfl⟩, ?_⟩
    rw [ha_eq, hc_eq]
  · rintro ⟨⟨f₁, a₁⟩, c₁⟩ h₁ ⟨⟨f₂, a₂⟩, c₂⟩ h₂ heq
    simp only [Finset.mem_coe, LHS_idx, Finset.mem_sigma, M_n, Set.Finite.mem_toFinset,
      Finset.mem_filter] at h₁ h₂
    have ha₁ := (mem_monicDivisors h₁.1.1.1.ne_zero).mp h₁.1.2.1
    have ha₂ := (mem_monicDivisors h₂.1.1.1.ne_zero).mp h₂.1.2.1
    have hq_eq : (a₁, f₁ / a₁, c₁, (f₁ + h) / c₁) = (a₂, f₂ / a₂, c₂, (f₂ + h) / c₂) := by
      simpa using (Sigma.mk.inj_iff.mp heq).2
    have ha_eq : a₁ = a₂ := congrArg Prod.fst hq_eq
    have hb_eq : f₁ / a₁ = f₂ / a₂ := congrArg (fun p ↦ p.2.1) hq_eq
    have hc_eq : c₁ = c₂ := congrArg (fun p ↦ p.2.2.1) hq_eq
    have hf_eq : f₁ = f₂ := by
      rw [← EuclideanDomain.mul_div_cancel' ha₁.1.ne_zero ha₁.2,
        ← EuclideanDomain.mul_div_cancel' ha₂.1.ne_zero ha₂.2, hb_eq, ha_eq]
    subst ha_eq hc_eq hf_eq; rfl
  · rintro ⟨⟨d_b, d_d⟩, ⟨a, b, c, d⟩⟩ hy
    simp only [Finset.mem_coe, RHS_idx, Pairs, Finset.mem_sigma, Finset.mem_filter,
      Finset.mem_product, Finset.mem_range, Set.Finite.mem_toFinset, rawQuads, Set.mem_ofPred_eq] at hy
    obtain ⟨⟨⟨hdb_lt, hdd_lt⟩, hsum_lt⟩, ha, hb, hc, hd, heq⟩ := hy
    have hf_mem : a * b ∈ monicOfDegree F n := by
      refine ⟨ha.1.mul hb.1, ?_⟩
      rw [Polynomial.natDegree_mul ha.1.ne_zero hb.1.ne_zero, ha.2, hb.2]; omega
    have hfh_mem : a * b + h ∈ monicOfDegree F n := by
      rw [heq]; refine ⟨hc.1.mul hd.1, ?_⟩
      rw [Polynomial.natDegree_mul hc.1.ne_zero hd.1.ne_zero, hc.2, hd.2]; omega
    have hdiv_ab : a * b / a = b :=
      mul_left_cancel₀ ha.1.ne_zero (EuclideanDomain.mul_div_cancel' ha.1.ne_zero (dvd_mul_right a b))
    have hdiv_cd : (a * b + h) / c = d := by
      rw [heq]
      exact mul_left_cancel₀ hc.1.ne_zero (EuclideanDomain.mul_div_cancel' hc.1.ne_zero (dvd_mul_right c d))
    refine ⟨⟨⟨a * b, a⟩, c⟩, ?_, ?_⟩
    · simp only [Finset.mem_coe, LHS_idx, Finset.mem_sigma, M_n, Set.Finite.mem_toFinset,
        Finset.mem_filter]
      have ha2 := ha.2; have hc2 := hc.2
      refine ⟨⟨hf_mem, (mem_monicDivisors hf_mem.1.ne_zero).mpr ⟨ha.1, dvd_mul_right a b⟩, by omega⟩,
        (mem_monicDivisors hfh_mem.1.ne_zero).mpr ⟨hc.1, heq ▸ dvd_mul_right c d⟩, by omega, by omega⟩
    · refine Sigma.ext (Prod.ext (by dsimp only; rw [hdiv_ab, hb.2]) (by dsimp only; rw [hdiv_cd, hd.2])) ?_
      simp [hdiv_ab, hdiv_cd]
  · intro x _; dsimp only; ring

/-- The cubic forbidden-value set `sum2Forb` at a pole `β ∈ roots(S_c)` for Sum 2:
every `β ∈ roots(S_c)` has `(sum2Forb ... β).card ≤ 3`, and if `a₁(β^2) ∉ sum2Forb ... β`,
the combined cluster residue at `β` is guaranteed non-zero! -/
private noncomputable def sum2Forb {F L : Type*} [Field F] [Field L] [Algebra F L] [IsAlgClosed L]
    (d_c' : ℕ) (B a' h' r : F[X]) (β : L) : Finset L :=
  let ι : F →+* L := algebraMap F L
  let c₀ : L := (Polynomial.hasseDeriv 2 (fibreRep' d_c' B 0)).eval₂ ι (sqrtL β)
  let f3 : L := (Polynomial.hasseDeriv 3 (fibreRep' d_c' B 0)).eval₂ ι (sqrtL β)
  let γ_a_sq : L :=
    if a'.eval₂ ι (sqrtL β) = 0 then
      (r.eval₂ ι (sqrtL β) * h'.eval₂ ι (sqrtL β)) / (Polynomial.derivative a').eval₂ ι (sqrtL β)
    else 0
  let P : L[X] := (Polynomial.X + C c₀) ^ 3 - C (γ_a_sq * f3 ^ 2)
  P.roots.toFinset

private lemma card_sum2Forb_le_three {F L : Type*} [Field F] [Field L] [Algebra F L] [IsAlgClosed L]
    (d_c' : ℕ) (B a' h' r : F[X]) (β : L) :
    (sum2Forb (L := L) d_c' B a' h' r β).card ≤ 3 := by
  unfold sum2Forb
  dsimp only
  set c₀ : L := (Polynomial.hasseDeriv 2 (fibreRep' d_c' B 0)).eval₂ (algebraMap F L) (sqrtL β)
  set f3 : L := (Polynomial.hasseDeriv 3 (fibreRep' d_c' B 0)).eval₂ (algebraMap F L) (sqrtL β)
  set γ_a_sq : L :=
    if a'.eval₂ (algebraMap F L) (sqrtL β) = 0 then
      (r.eval₂ (algebraMap F L) (sqrtL β) * h'.eval₂ (algebraMap F L) (sqrtL β)) /
        (Polynomial.derivative a').eval₂ (algebraMap F L) (sqrtL β)
    else 0
  set P : L[X] := (Polynomial.X + C c₀) ^ 3 - C (γ_a_sq * f3 ^ 2)
  have hP_deg : P.natDegree ≤ 3 := by
    have h1 : ((Polynomial.X + C c₀ : L[X]) ^ 3).natDegree ≤ 3 := by
      have hx : (Polynomial.X + C c₀ : L[X]).natDegree = 1 := Polynomial.natDegree_X_add_C c₀
      calc ((Polynomial.X + C c₀ : L[X]) ^ 3).natDegree
          ≤ 3 * (Polynomial.X + C c₀ : L[X]).natDegree := Polynomial.natDegree_pow_le
        _ = 3 := by rw [hx, mul_one]
    have h2 : (C (γ_a_sq * f3 ^ 2) : L[X]).natDegree ≤ 3 := by rw [Polynomial.natDegree_C]; omega
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le h1 h2)
  exact ((Multiset.toFinset_card_le P.roots).trans (Polynomial.card_roots' P)).trans hP_deg

private lemma sum2Forb_poly_ne_zero {L : Type*} [Field L] (c₀ rhs : L) :
    ((Polynomial.X + C c₀ : L[X]) ^ 3 - C rhs) ≠ 0 := by
  have hmon : ((Polynomial.X + C c₀ : L[X]) ^ 3).Monic := (Polynomial.monic_X_add_C c₀).pow 3
  have hdeg3 : ((Polynomial.X + C c₀ : L[X]) ^ 3).degree = ((3 : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hmon.ne_zero, (Polynomial.monic_X_add_C c₀).natDegree_pow,
      Polynomial.natDegree_X_add_C, mul_one]
  have hlt : (C rhs : L[X]).degree < ((Polynomial.X + C c₀ : L[X]) ^ 3).degree := by
    rw [hdeg3]; exact lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast (by decide : 0 < 3))
  exact (hmon.sub_of_left hlt).ne_zero

/-- **Single-coset Artin–Schreier cancellation bound for Sum 2** (untwisted `M = 1` on `c'`,
twisted by `ψ₂(resMod a' (r * h' * polyInvMod a' c'))` and coprimality with `a' * g`). -/
private lemma sum2_single_coset_bound {a : ℕ} (ha : a ≠ 0)
    (hAS : VandermondeASBound a)
    {d_a' d_g d_c' : ℕ} (hd_a' : 1 ≤ d_a') (hd_c' : 4 ≤ d_c')
    {a' g h' r : (GaloisField 2 a)[X]}
    (ha' : a' ∈ monicOfDegree (GaloisField 2 a) d_a') (ha'_sqf : Squarefree a')
    (hg : g ∈ monicOfDegree (GaloisField 2 a) d_g) (hg_sqf : Squarefree g)
    (_hcop_ag : IsCoprime a' g)
    {B a₁ w0 : (GaloisField 2 a)[X]}
    (hB_mem : B ∈ Bset' (GaloisField 2 a) d_c') (ha₁_mem : a₁ ∈ A1set' (GaloisField 2 a) d_c')
    (hB_ne : B ≠ 0)
    {D' : ℕ}
    (hD'_pos : 1 ≤ D')
    (hsum_D :
      (powPart (C B.leadingCoeff⁻¹ * B)).natDegree +
        (if Even d_c' then d_c' / 2 - 1 - B.natDegree + 1 else 0) + D' = (d_c' + 3) / 4)
    (hw0 : w0.degree < (((d_c' + 3) / 4 : ℕ) : WithBot ℕ))
    (ha₁_good :
      let F := GaloisField 2 a
      let L := AlgebraicClosure F
      let ι : F →+* L := algebraMap F L
      let S_c := sqfPart (C B.leadingCoeff⁻¹ * B)
      let rootsS := (S_c.map ι).roots.toFinset
      D' - 1 ≤ (rootsS.filter fun β ↦ a₁.eval₂ ι (β ^ 2) ∉ sum2Forb (L := L) d_c' B a' h' r β).card) :
    let F := GaloisField 2 a
    let R_c := powPart (C B.leadingCoeff⁻¹ * B)
    ∃ K : ℕ, K ≤ (d_c' - 1) / 2 + d_a' + d_g ∧
      |(∑ v ∈ (finite_degree_lt (F := F) D').toFinset,
          let c' := fibreRep' d_c' B a₁ + fourPowComp (w0 + R_c * v)
          if IsCoprime c' (a' * g) then
            (moebius c' : ℝ) * (psi2 a (resMod a' (r * h' * polyInvMod a' c')) : ℝ)
          else 0)| ≤
        (∑ j ∈ Finset.range (D' + 1), (2 : ℝ) ^ j * (Nat.choose K j : ℝ)) *
          ((2 ^ a : ℕ) : ℝ) ^ (((D' : ℝ) + 1) / 2) := by
  let F := GaloisField 2 a
  let : Fintype F := Fintype.ofFinite F
  let L := AlgebraicClosure F
  let ι : F →+* L := algebraMap F L
  have : CharP L 2 := charP_two_of_algebra' F
  have hcard : Nat.card F = 2 ^ a := GaloisField.card 2 a ha
  set r_c : F[X] := fibreRep' d_c' B a₁
  have hrc_mon : r_c ∈ monicOfDegree F d_c' := fibreRep'_mem_monicOfDegree (by omega) hB_mem ha₁_mem
  have hrc_odd : oddPart r_c = B := oddPart_fibreRep' d_c' B a₁
  set B_mon : F[X] := C B.leadingCoeff⁻¹ * B
  have hB_mon : B_mon.Monic := by
    rw [show B_mon = C B.leadingCoeff⁻¹ * B from rfl, mul_comm]; exact Polynomial.monic_mul_leadingCoeff_inv hB_ne
  set S_c : F[X] := sqfPart B_mon
  set R_c : F[X] := powPart B_mon
  have hS_mon : S_c.Monic := sqfPart_monic B_mon
  have hR_mon : R_c.Monic := powPart_monic B_mon
  have hcop_SR : IsCoprime S_c R_c := isCoprime_sqfPart_powPart B_mon
  set D_c : ℕ := (d_c' + 3) / 4
  set e_inf : ℕ := if Even d_c' then d_c' / 2 - 1 - B.natDegree + 1 else 0
  have hB_deg_le : B.natDegree ≤ (d_c' - 1) / 2 := by
    by_cases he : Even d_c'
    · have hlt : B.degree < ((d_c' / 2 : ℕ) : WithBot ℕ) := by simpa [Bset', he] using hB_mem
      rw [Polynomial.degree_eq_natDegree hB_ne, Nat.cast_lt] at hlt
      rcases he with ⟨m, hm⟩; omega
    · have hm : B ∈ monicOfDegree F ((d_c' - 1) / 2) := by simpa [Bset', he] using hB_mem
      have := hm.2; omega
  have hV_deg_bound : ∀ v : F[X], v.degree < (D' : ℕ) →
      (R_c * v).degree < (((D_c - e_inf : ℕ) : WithBot ℕ)) := fun v hv ↦
    lt_of_lt_of_le (degree_mul_lt_of_monic' hR_mon hv) (Nat.cast_le.mpr (by omega))
  -- Case 1: coprimality with `R_c(X^2)` fails at `w0` -> `moebius c' = 0` for all `v`!
  by_cases hcop0 : IsCoprime (r_c + fourPowComp w0) (R_c.comp (Polynomial.X ^ 2))
  swap
  · refine ⟨0, Nat.zero_le _, ?_⟩
    have hsum0 : (∑ v ∈ (finite_degree_lt (F := F) D').toFinset,
        let c' := r_c + fourPowComp (w0 + R_c * v)
        if IsCoprime c' (a' * g) then
          (moebius c' : ℝ) * (psi2 a (resMod a' (r * h' * polyInvMod a' c')) : ℝ)
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      dsimp only
      split_ifs
      · have h0 : moebius (r_c + fourPowComp (w0 + R_c * v)) = 0 :=
          moebius_eq_zero_of_not_isCoprime_powPart' (Q_fr := R_c)
            (by rw [hrc_odd]; exact hB_ne) (by rw [hrc_odd]) (by rw [hrc_odd]; exact hcop0)
        simp [h0]
      · rfl
    rw [hsum0, abs_zero]; positivity
  -- Case 2: Apply equivariant untwisted freezing to `r_c`.
  have hfreeze := moebius_fourPower_subfibre_eq_psi2_equivariant' (L := L) (Q_fr := R_c)
    hcard hrc_mon.1 (by rw [hrc_odd]; exact hB_ne) (by rw [hrc_odd])
    (by rw [hrc_mon.2]; exact hw0) (by rw [hrc_odd]; exact hcop0)
  obtain ⟨ε_c, γ_c, u_c, hε_pm, hsplitS_card, hu_c, hf3_ne, hγ_c_sq, hu_c_frob, hγ_c_frob, hsub⟩ :=
    by simpa only [hrc_odd, hrc_mon.2, B_mon, S_c, D_c, e_inf, ι] using hfreeze
  set rootsS : Finset L := (S_c.map ι).roots.toFinset
  set rootsA : Finset L := (a'.map ι).roots.toFinset
  set rootsG : Finset L := (g.map ι).roots.toFinset
  have hsplitA_card := monic_squarefree_splits_finset (L := L) ha'.1 ha'_sqf
  have hsplitG_card := monic_squarefree_splits_finset (L := L) hg.1 hg_sqf
  have hsplitS : S_c.map ι = ∏ β ∈ rootsS, (Polynomial.X - C β) := hsplitS_card.1
  have hsplitA : a'.map ι = ∏ α ∈ rootsA, (Polynomial.X - C α) := hsplitA_card.1
  have hsplitG : g.map ι = ∏ η ∈ rootsG, (Polynomial.X - C η) := hsplitG_card.1
  have hScard : rootsS.card = S_c.natDegree := hsplitS_card.2
  have hAcard : rootsA.card = d_a' := by rw [hsplitA_card.2, ha'.2]
  have hGcard : rootsG.card = d_g := by rw [hsplitG_card.2, hg.2]
  have hR_ne_S : ∀ β ∈ rootsS, R_c.eval₂ ι β ≠ 0 := by
    intro β hβ hR0
    have hS0 : S_c.eval₂ ι β = 0 := by
      rw [← Polynomial.eval_map, hsplitS, Polynomial.eval_prod]; exact Finset.prod_eq_zero hβ (by simp)
    obtain ⟨x, y, hxy⟩ := hcop_SR
    have hev := congrArg (Polynomial.eval₂ ι β) hxy
    simp [hS0, hR0] at hev
  let u_a : L → L := fun α ↦ sqrtL (r_c.eval₂ ι α)
  let γ_a : L → L := fun α ↦
    sqrtL ((r.eval₂ ι α * h'.eval₂ ι α) / (Polynomial.derivative a').eval₂ ι α)
  have hu_a_sq : ∀ α, (u_a α) ^ 2 = r_c.eval₂ ι α := fun α ↦ sqrtL_sq _
  have hγ_a_sq : ∀ α, (γ_a α) ^ 2 =
      (r.eval₂ ι α * h'.eval₂ ι α) / (Polynomial.derivative a').eval₂ ι α := fun α ↦ sqrtL_sq _
  have hu_a_frob : ∀ α, (u_a α) ^ (2 ^ a) = u_a (α ^ (2 ^ a)) := fun α ↦ by
    apply sq_injective_char2
    rw [← pow_mul, mul_comm (2 ^ a) 2, pow_mul, hu_a_sq, hu_a_sq, ← eval₂_pow_two_pow hcard]
  have hγ_a_frob : ∀ α, (γ_a α) ^ (2 ^ a) = γ_a (α ^ (2 ^ a)) := fun α ↦ by
    apply sq_injective_char2
    rw [← pow_mul, mul_comm (2 ^ a) 2, pow_mul, hγ_a_sq, hγ_a_sq, div_pow, mul_pow,
      ← eval₂_pow_two_pow hcard, ← eval₂_pow_two_pow hcard, ← eval₂_pow_two_pow hcard]
  set rootsA_fix := rootsA.filter (fun α ↦ R_c.eval₂ ι (α ^ 2) = 0)
  set rootsA_free := rootsA.filter (fun α ↦ R_c.eval₂ ι (α ^ 2) ≠ 0)
  set rootsG_fix := rootsG.filter (fun η ↦ R_c.eval₂ ι (η ^ 2) = 0)
  set rootsG_free := rootsG.filter (fun η ↦ R_c.eval₂ ι (η ^ 2) ≠ 0)
  have hcop_a'_iff : ∀ (v : F[X]),
      IsCoprime (r_c + fourPowComp (w0 + R_c * v)) a' ↔
        ∀ α ∈ rootsA, (w0 + R_c * v).eval₂ ι (α ^ 2) + u_a α ≠ 0 := fun v ↦ by
    rw [isCoprime_iff_map (L := L), hsplitA, IsCoprime.prod_right_iff]
    refine forall₂_congr fun α _ ↦ ?_
    rw [isCoprime_X_sub_C_iff_eval_ne_zero', Polynomial.eval_map, Polynomial.eval₂_add,
      eval₂_fourPowComp, ← hu_a_sq α, ← CharTwo.add_sq, add_comm, ne_eq, sq, mul_eq_zero, or_self]
  have hcop_g_iff : ∀ (v : F[X]),
      IsCoprime (r_c + fourPowComp (w0 + R_c * v)) g ↔
        ∀ η ∈ rootsG, (w0 + R_c * v).eval₂ ι (η ^ 2) + u_a η ≠ 0 := fun v ↦ by
    rw [isCoprime_iff_map (L := L), hsplitG, IsCoprime.prod_right_iff]
    refine forall₂_congr fun η _ ↦ ?_
    rw [isCoprime_X_sub_C_iff_eval_ne_zero', Polynomial.eval_map, Polynomial.eval₂_add,
      eval₂_fourPowComp, ← hu_a_sq η, ← CharTwo.add_sq, add_comm, ne_eq, sq, mul_eq_zero, or_self]
  -- Subcase 2a: some frozen root of `a'` or `g` vanishes at `w0` -> entire coset sum is 0!
  by_cases hfix_ne :
      (∀ α ∈ rootsA_fix, w0.eval₂ ι (α ^ 2) + u_a α ≠ 0) ∧
      (∀ η ∈ rootsG_fix, w0.eval₂ ι (η ^ 2) + u_a η ≠ 0)
  swap
  · refine ⟨0, Nat.zero_le _, ?_⟩
    have hsum0 : (∑ v ∈ (finite_degree_lt (F := F) D').toFinset,
        let c' := r_c + fourPowComp (w0 + R_c * v)
        if IsCoprime c' (a' * g) then
          (moebius c' : ℝ) * (psi2 a (resMod a' (r * h' * polyInvMod a' c')) : ℝ)
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      dsimp only
      have hnotcop : ¬ IsCoprime (r_c + fourPowComp (w0 + R_c * v)) (a' * g) := by
        intro hcop_ag_v
        rw [IsCoprime.mul_right_iff] at hcop_ag_v
        apply hfix_ne; constructor
        · intro α hα
          obtain ⟨hαA, hR0⟩ := Finset.mem_filter.mp hα
          have hne := (hcop_a'_iff v).mp hcop_ag_v.1 α hαA
          rwa [Polynomial.eval₂_add, Polynomial.eval₂_mul, hR0, zero_mul, add_zero] at hne
        · intro η hη
          obtain ⟨hηG, hR0⟩ := Finset.mem_filter.mp hη
          have hne := (hcop_g_iff v).mp hcop_ag_v.2 η hηG
          rwa [Polynomial.eval₂_add, Polynomial.eval₂_mul, hR0, zero_mul, add_zero] at hne
      simp [hnotcop]
    rw [hsum0, abs_zero]; positivity
  -- Subcase 2b: frozen roots of `a'` and `g` do not vanish at `w0`.
  -- Extract Frobenius-fixed constant `c_fixed_A ∈ F` from `rootsA_fix`.
  set fixedSumA : L := ∑ α ∈ rootsA_fix, γ_a α / (w0.eval₂ ι (α ^ 2) + u_a α)
  have hrootsA_fix_frob : ∀ α ∈ rootsA_fix, α ^ (2 ^ a) ∈ rootsA_fix := fun α hα ↦ by
    obtain ⟨hαA, hR0⟩ := Finset.mem_filter.mp hα
    refine Finset.mem_filter.mpr ⟨frob_mem_roots_toFinset hcard ha'.1.ne_zero hαA, ?_⟩
    rw [← pow_mul, mul_comm (2 ^ a) 2, pow_mul, eval₂_pow_two_pow hcard, hR0,
      zero_pow (pow_ne_zero a (by decide : 2 ≠ 0))]
  have hfixA_frob : fixedSumA ^ (2 ^ a) = fixedSumA := by
    refine sum_pow_two_pow_eq_self_of_equivariant a hrootsA_fix_frob _ fun α _ ↦ ?_
    rw [div_pow, add_pow_two_pow, hγ_a_frob α, hu_a_frob α, ← eval₂_pow_two_pow hcard,
      ← pow_mul, mul_comm 2 (2 ^ a), pow_mul]
  obtain ⟨c_fixA, hc_fixA⟩ := exists_algebraMap_of_pow_two_pow_eq' hcard hfixA_frob
  -- Package all free poles into `Fin K` via `Fin 3 × L`:
  -- tag 0: `β ∈ rootsS` (pole `β`), tag 1: `α ∈ rootsA_free` (pole `α^2`), tag 2: `η ∈ rootsG_free` (pole `η^2`, γ = 0).
  let IdxFin : Finset (Fin 3 × L) :=
    (rootsS.image fun β ↦ ((0 : Fin 3), β)) ∪
    ((rootsA_free.image fun α ↦ ((1 : Fin 3), α)) ∪
     (rootsG_free.image fun η ↦ ((2 : Fin 3), η)))
  let K : ℕ := IdxFin.card
  have hK_card : Fintype.card IdxFin = K := Fintype.card_coe IdxFin
  let eIdx : Fin K ≃ {p : Fin 3 × L // p ∈ IdxFin} :=
    (finCongr hK_card.symm).trans (Fintype.equivFin {p : Fin 3 × L // p ∈ IdxFin}).symm
  have hK_le : K ≤ (d_c' - 1) / 2 + d_a' + d_g := by
    have hS_le : S_c.natDegree ≤ (d_c' - 1) / 2 := by
      have h1 : S_c.natDegree ≤ B_mon.natDegree := by
        rw [← natDegree_sqfPart_add_powPart hB_mon]; exact Nat.le_add_right _ _
      have h2 : B_mon.natDegree = B.natDegree :=
        Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hB_ne))
      omega
    calc K ≤ (rootsS.image fun β ↦ ((0 : Fin 3), β)).card +
            ((rootsA_free.image fun α ↦ ((1 : Fin 3), α)) ∪
             (rootsG_free.image fun η ↦ ((2 : Fin 3), η))).card := Finset.card_union_le _ _
      _ ≤ rootsS.card + ((rootsA_free.image fun α ↦ ((1 : Fin 3), α)).card +
            (rootsG_free.image fun η ↦ ((2 : Fin 3), η)).card) :=
          Nat.add_le_add Finset.card_image_le (Finset.card_union_le _ _)
      _ ≤ rootsS.card + (rootsA_free.card + rootsG_free.card) :=
          Nat.add_le_add_left (Nat.add_le_add Finset.card_image_le Finset.card_image_le) _
      _ ≤ rootsS.card + (rootsA.card + rootsG.card) :=
          Nat.add_le_add_left (Nat.add_le_add (Finset.card_filter_le _ _) (Finset.card_filter_le _ _)) _
      _ = S_c.natDegree + (d_a' + d_g) := by rw [hScard, hAcard, hGcard]
      _ ≤ (d_c' - 1) / 2 + d_a' + d_g := by omega
  let β_fn : Fin K → L := fun j ↦
    if (eIdx j).1.1 = 0 then (eIdx j).1.2 else ((eIdx j).1.2) ^ 2
  let u_fn : Fin K → L := fun j ↦
    if (eIdx j).1.1 = 0 then (w0.eval₂ ι (eIdx j).1.2 + u_c (eIdx j).1.2) / R_c.eval₂ ι (eIdx j).1.2
    else (w0.eval₂ ι ((eIdx j).1.2 ^ 2) + u_a (eIdx j).1.2) / R_c.eval₂ ι ((eIdx j).1.2 ^ 2)
  let γ_fn : Fin K → L := fun j ↦
    if (eIdx j).1.1 = 0 then γ_c (eIdx j).1.2 / R_c.eval₂ ι (eIdx j).1.2
    else if (eIdx j).1.1 = 1 then γ_a (eIdx j).1.2 / R_c.eval₂ ι ((eIdx j).1.2 ^ 2)
    else 0
  have hmem_Idx : ∀ p : Fin 3 × L, p ∈ IdxFin ↔
      (p.1 = 0 ∧ p.2 ∈ rootsS) ∨ (p.1 = 1 ∧ p.2 ∈ rootsA_free) ∨ (p.1 = 2 ∧ p.2 ∈ rootsG_free) := by
    rintro ⟨tag, x⟩
    simp only [IdxFin, Finset.mem_union, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro (⟨y, hy, h1, h2⟩ | ⟨y, hy, h1, h2⟩ | ⟨y, hy, h1, h2⟩)
      · exact Or.inl ⟨h1.symm, h2 ▸ hy⟩
      · exact Or.inr (Or.inl ⟨h1.symm, h2 ▸ hy⟩)
      · exact Or.inr (Or.inr ⟨h1.symm, h2 ▸ hy⟩)
    · rintro (⟨rfl, hx⟩ | ⟨rfl, hx⟩ | ⟨rfl, hx⟩)
      · exact Or.inl ⟨x, hx, rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨x, hx, rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨x, hx, rfl, rfl⟩)
  -- Hypothesis 1: Frobenius equivariance.
  have hFrob : ∃ σ : Equiv.Perm (Fin K), ∀ j : Fin K,
      β_fn (σ j) = (β_fn j) ^ (2 ^ a) ∧
      u_fn (σ j) = (u_fn j) ^ (2 ^ a) ∧
      γ_fn (σ j) = (γ_fn j) ^ (2 ^ a) := by
    have hAfree_frob : ∀ α ∈ rootsA_free, α ^ (2 ^ a) ∈ rootsA_free := fun α hα ↦ by
      obtain ⟨hαA, hRne⟩ := Finset.mem_filter.mp hα
      refine Finset.mem_filter.mpr ⟨frob_mem_roots_toFinset hcard ha'.1.ne_zero hαA, ?_⟩
      rw [← pow_mul, mul_comm (2 ^ a) 2, pow_mul, eval₂_pow_two_pow hcard]
      exact pow_ne_zero _ hRne
    have hGfree_frob : ∀ η ∈ rootsG_free, η ^ (2 ^ a) ∈ rootsG_free := fun η hη ↦ by
      obtain ⟨hηG, hRne⟩ := Finset.mem_filter.mp hη
      refine Finset.mem_filter.mpr ⟨frob_mem_roots_toFinset hcard hg.1.ne_zero hηG, ?_⟩
      rw [← pow_mul, mul_comm (2 ^ a) 2, pow_mul, eval₂_pow_two_pow hcard]
      exact pow_ne_zero _ hRne
    let frobSub : {p : Fin 3 × L // p ∈ IdxFin} → {p : Fin 3 × L // p ∈ IdxFin} := fun x ↦
      ⟨(x.1.1, x.1.2 ^ (2 ^ a)), by
        rw [hmem_Idx]
        rcases (hmem_Idx x.1).mp x.2 with ⟨h0, hx⟩ | ⟨h1, hx⟩ | ⟨h2, hx⟩
        · exact Or.inl ⟨h0, frob_mem_roots_toFinset hcard hS_mon.ne_zero hx⟩
        · exact Or.inr (Or.inl ⟨h1, hAfree_frob _ hx⟩)
        · exact Or.inr (Or.inr ⟨h2, hGfree_frob _ hx⟩)⟩
    have hfrob_inj : Function.Injective frobSub := fun x y hxy ↦ Subtype.ext (Prod.ext
      (congrArg (fun z ↦ z.1.1) hxy)
      (pow_two_pow_injective_of_charTwo (F := F) (L := L) a (congrArg (fun z ↦ z.1.2) hxy)))
    let σ_sub : Equiv.Perm {p : Fin 3 × L // p ∈ IdxFin} :=
      Equiv.ofBijective frobSub (Finite.injective_iff_bijective.mp hfrob_inj)
    let σ : Equiv.Perm (Fin K) := (eIdx.trans σ_sub).trans eIdx.symm
    refine ⟨σ, fun j ↦ ?_⟩
    have hσ_app : eIdx (σ j) = frobSub (eIdx j) := by simp [σ, σ_sub]
    have hpow2 : ∀ z : L, (z ^ (2 ^ a)) ^ 2 = (z ^ 2) ^ (2 ^ a) := fun z ↦ by
      rw [← pow_mul, mul_comm (2 ^ a) 2, pow_mul]
    rcases (hmem_Idx (eIdx j).1).mp (eIdx j).2 with ⟨htag, hx⟩ | ⟨htag, hx⟩ | ⟨htag, hx⟩
    · simp only [β_fn, u_fn, γ_fn, hσ_app, frobSub, htag, ↓reduceIte]
      refine ⟨trivial, ?_, ?_⟩
      · rw [div_pow, add_pow_two_pow, ← eval₂_pow_two_pow hcard, ← eval₂_pow_two_pow hcard,
          hu_c_frob _ hx]
      · rw [div_pow, ← eval₂_pow_two_pow hcard, hγ_c_frob _ hx]
    · simp only [β_fn, u_fn, γ_fn, hσ_app, frobSub, htag, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte]
      refine ⟨hpow2 _, ?_, ?_⟩
      · rw [hpow2, div_pow, add_pow_two_pow, ← eval₂_pow_two_pow hcard,
          ← eval₂_pow_two_pow hcard, hu_a_frob]
      · rw [hpow2, div_pow, ← eval₂_pow_two_pow hcard, hγ_a_frob]
    · simp only [β_fn, u_fn, γ_fn, hσ_app, frobSub, htag, show (2 : Fin 3) ≠ 0 by decide,
        show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte]
      refine ⟨hpow2 _, ?_, by simp⟩
      rw [hpow2, div_pow, add_pow_two_pow, ← eval₂_pow_two_pow hcard,
        ← eval₂_pow_two_pow hcard, hu_a_frob]
  -- Hypothesis 2: Active clusters ≥ `D' - 1` (using `ha₁_good` and cubic `sum2Forb`!).
  have hAct : D' - 1 ≤ ((Finset.univ.image β_fn).filter (fun b ↦
      ∃ c : L, (∑ j ∈ Finset.univ.filter (fun j ↦ β_fn j = b ∧ u_fn j = c), γ_fn j) ≠ 0)).card := by
    let goodS := rootsS.filter fun β ↦ a₁.eval₂ ι (β ^ 2) ∉ sum2Forb (L := L) d_c' B a' h' r β
    refine ha₁_good.trans (Finset.card_le_card ?_)
    intro β hβ
    obtain ⟨hβS, hβ_notforb⟩ := Finset.mem_filter.mp hβ
    have hRβ : R_c.eval₂ ι β ≠ 0 := hR_ne_S β hβS
    have hmem0 : ((0 : Fin 3), β) ∈ IdxFin := (hmem_Idx _).mpr (Or.inl ⟨rfl, hβS⟩)
    let j0 : Fin K := eIdx.symm ⟨((0 : Fin 3), β), hmem0⟩
    have hj0_eq : eIdx j0 = ⟨((0 : Fin 3), β), hmem0⟩ := eIdx.apply_symm_apply _
    have hj0_β : β_fn j0 = β := by simp [β_fn, hj0_eq]
    have hj0_u : u_fn j0 = (w0.eval₂ ι β + u_c β) / R_c.eval₂ ι β := by simp [u_fn, hj0_eq]
    have hj0_γ : γ_fn j0 = γ_c β / R_c.eval₂ ι β := by simp [γ_fn, hj0_eq]
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j0, Finset.mem_univ j0, hj0_β⟩, u_fn j0, ?_⟩
    set clus := Finset.univ.filter (fun j : Fin K ↦ β_fn j = β ∧ u_fn j = u_fn j0)
    -- Every `j ∈ clus` with `γ_fn j ≠ 0` is either `j0` or the unique tag-1 element `(1, sqrtL β)`!
    have huc_eq_ua : u_c β = u_a (sqrtL β) :=
      sq_injective_char2 ((hu_c β hβS).trans (hu_a_sq (sqrtL β)).symm)
    have hsum_val : ∑ j ∈ clus, γ_fn j =
        if hA : sqrtL β ∈ rootsA then
          (γ_c β + γ_a (sqrtL β)) / R_c.eval₂ ι β
        else
          γ_c β / R_c.eval₂ ι β := by
      by_cases hA : sqrtL β ∈ rootsA
      · simp only [hA, ↓reduceDIte]
        have hAfree : sqrtL β ∈ rootsA_free :=
          Finset.mem_filter.mpr ⟨hA, by rw [sqrtL_sq]; exact hRβ⟩
        have hmem1 : ((1 : Fin 3), sqrtL β) ∈ IdxFin := (hmem_Idx _).mpr (Or.inr (Or.inl ⟨rfl, hAfree⟩))
        let j1 : Fin K := eIdx.symm ⟨((1 : Fin 3), sqrtL β), hmem1⟩
        have hj1_eq : eIdx j1 = ⟨((1 : Fin 3), sqrtL β), hmem1⟩ := eIdx.apply_symm_apply _
        have hj1_ne : j0 ≠ j1 := by
          intro heq
          have h1 := congrArg (fun j ↦ (eIdx j).1.1) heq
          simp [hj0_eq, hj1_eq] at h1
        have hj1_mem : j1 ∈ clus := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simp [β_fn, hj1_eq, sqrtL_sq], by simp [u_fn, hj1_eq, hj0_u, sqrtL_sq, huc_eq_ua]⟩
        have hj0_mem : j0 ∈ clus := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0_β, rfl⟩
        have hsub : ({j0, j1} : Finset (Fin K)) ⊆ clus := by
          intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl <;> assumption
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_pair hj1_ne, hj0_γ, show γ_fn j1 = γ_a (sqrtL β) / R_c.eval₂ ι β by
            simp [γ_fn, hj1_eq, sqrtL_sq], add_div]
        · intro j hj_cl hj_not
          have hj_β : β_fn j = β := (Finset.mem_filter.mp hj_cl).2.1
          rcases (hmem_Idx (eIdx j).1).mp (eIdx j).2 with ⟨htag, _⟩ | ⟨htag, _⟩ | ⟨htag, _⟩
          · exfalso; apply hj_not
            have hval : (eIdx j).1.2 = β := by simpa [β_fn, htag] using hj_β
            have hj_eq : j = j0 := eIdx.injective (Subtype.ext (Prod.ext (by rw [htag, hj0_eq]) (by rw [hval, hj0_eq])))
            rw [hj_eq]; exact Finset.mem_insert_self _ _
          · exfalso; apply hj_not
            have hval : ((eIdx j).1.2) ^ 2 = β := by simpa [β_fn, htag] using hj_β
            have hval' : (eIdx j).1.2 = sqrtL β := sq_injective_char2 (hval.trans (sqrtL_sq β).symm)
            have hj_eq : j = j1 := eIdx.injective (Subtype.ext (Prod.ext (by rw [htag, hj1_eq]) (by rw [hval', hj1_eq])))
            rw [hj_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          · simp [γ_fn, htag]
      · simp only [hA, ↓reduceDIte]
        have hj0_mem : j0 ∈ clus := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0_β, rfl⟩
        rw [← Finset.sum_subset (Finset.singleton_subset_iff.mpr hj0_mem), Finset.sum_singleton, hj0_γ]
        intro j hj_cl hj_not
        have hj_β : β_fn j = β := (Finset.mem_filter.mp hj_cl).2.1
        rcases (hmem_Idx (eIdx j).1).mp (eIdx j).2 with ⟨htag, _⟩ | ⟨htag, hx⟩ | ⟨htag, _⟩
        · exfalso; apply hj_not; apply Finset.mem_singleton.mpr
          have hval : (eIdx j).1.2 = β := by simpa [β_fn, htag] using hj_β
          exact eIdx.injective (Subtype.ext (Prod.ext (by rw [htag, hj0_eq]) (by rw [hval, hj0_eq])))
        · exfalso
          have hval : ((eIdx j).1.2) ^ 2 = β := by simpa [β_fn, htag] using hj_β
          have hval' : (eIdx j).1.2 = sqrtL β := sq_injective_char2 (hval.trans (sqrtL_sq β).symm)
          exact hA (hval' ▸ (Finset.mem_filter.mp hx).1)
        · simp [γ_fn, htag]
    rw [hsum_val]
    have hnotroot : ((Polynomial.X + C ((Polynomial.hasseDeriv 2 (fibreRep' d_c' B 0)).eval₂ ι (sqrtL β))) ^ 3 -
        C ((if a'.eval₂ ι (sqrtL β) = 0 then
            (r.eval₂ ι (sqrtL β) * h'.eval₂ ι (sqrtL β)) / (Polynomial.derivative a').eval₂ ι (sqrtL β)
          else 0) * ((Polynomial.hasseDeriv 3 (fibreRep' d_c' B 0)).eval₂ ι (sqrtL β)) ^ 2)).eval
        (a₁.eval₂ ι (β ^ 2)) ≠ 0 := by
      intro h0
      apply hβ_notforb
      unfold sum2Forb; dsimp only
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (sum2Forb_poly_ne_zero _ _), Polynomial.IsRoot.def]
      exact h0
    have hf2_eq : (Polynomial.hasseDeriv 2 r_c).eval₂ ι (sqrtL β) =
        a₁.eval₂ ι (β ^ 2) + (Polynomial.hasseDeriv 2 (fibreRep' d_c' B 0)).eval₂ ι (sqrtL β) := by
      rw [show r_c = fibreRep' d_c' B a₁ from rfl, hasseDeriv_two_fibreRep', Polynomial.eval₂_add,
        Polynomial.eval₂_comp, Polynomial.eval₂_pow, Polynomial.eval₂_X,
        show (sqrtL β) ^ 4 = β ^ 2 by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sqrtL_sq], add_comm]
    have hf3_eq : (Polynomial.hasseDeriv 3 r_c).eval₂ ι (sqrtL β) =
        (Polynomial.hasseDeriv 3 (fibreRep' d_c' B 0)).eval₂ ι (sqrtL β) := by
      rw [show r_c = fibreRep' d_c' B a₁ from rfl, hasseDeriv_three_fibreRep', hasseDeriv_three_fibreRep']
    have hf3_ne' : (Polynomial.hasseDeriv 3 r_c).eval₂ ι (sqrtL β) ≠ 0 := hf3_ne β hβS
    have hA_iff : sqrtL β ∈ rootsA ↔ a'.eval₂ ι (sqrtL β) = 0 := by
      simp only [rootsA, Multiset.mem_toFinset, Polynomial.mem_roots (ha'.1.map ι).ne_zero,
        Polynomial.IsRoot.def, Polynomial.eval_map]
    split_ifs with hA
    · have ha'0 : a'.eval₂ ι (sqrtL β) = 0 := hA_iff.mp hA
      refine div_ne_zero (fun h0 ↦ hnotroot ?_) hRβ
      have hsq : (γ_c β) ^ 2 = (γ_a (sqrtL β)) ^ 2 := by
        have := CharTwo.add_eq_zero.mp h0; rw [this]
      rw [hγ_c_sq β hβS, hγ_a_sq (sqrtL β)] at hsq
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C, ha'0, ↓reduceIte]
      rw [← hf2_eq, ← hf3_eq]
      have hmul := (div_eq_iff (pow_ne_zero 2 hf3_ne')).mp hsq
      exact sub_eq_zero.mpr hmul
    · have ha'ne : a'.eval₂ ι (sqrtL β) ≠ 0 := fun h0 ↦ hA (hA_iff.mpr h0)
      refine div_ne_zero (fun h0 ↦ hnotroot ?_) hRβ
      have hsq := hγ_c_sq β hβS
      rw [h0, zero_pow (by decide : 2 ≠ 0), eq_comm, div_eq_zero_iff] at hsq
      have hcube : ((Polynomial.hasseDeriv 2 r_c).eval₂ ι (sqrtL β)) ^ 3 = 0 :=
        hsq.resolve_right (pow_ne_zero 2 hf3_ne')
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C, ha'ne, ↓reduceIte, zero_mul, sub_zero]
      rwa [← hf2_eq]
  -- Define `phaseF : (Fin D' → F) → F` and match the `v`-sum!
  let polyOf : (Fin D' → F) → F[X] := fun v ↦ ((Polynomial.degreeLTEquiv F D').symm v : F[X])
  have hpolyOf_deg : ∀ v : Fin D' → F, (polyOf v).degree < (D' : ℕ) := fun v ↦
    Polynomial.mem_degreeLT.mp ((Polynomial.degreeLTEquiv F D').symm v).2
  have hpolyOf_eval : ∀ (v : Fin D' → F) (b : L),
      (polyOf v).eval₂ ι b = ∑ i : Fin D', ι (v i) * b ^ (i : ℕ) := fun v b ↦
    eval₂_degreeLTEquiv_symm ι v b
  have hgood_iff : ∀ v : Fin D' → F,
      ((r_c + fourPowComp (w0 + R_c * polyOf v)).Separable ∧
        IsCoprime (r_c + fourPowComp (w0 + R_c * polyOf v)) (a' * g)) ↔
      (∀ j : Fin K, (∑ i : Fin D', ι (v i) * β_fn j ^ (i : ℕ)) + u_fn j ≠ 0) := fun v ↦ by
    have hsep_iff := (hsub (polyOf v) (hV_deg_bound (polyOf v) (hpolyOf_deg v))).2.1
    rw [hsep_iff, IsCoprime.mul_right_iff, hcop_a'_iff, hcop_g_iff]
    constructor
    · rintro ⟨hS, hA, hG⟩ j
      rcases (hmem_Idx (eIdx j).1).mp (eIdx j).2 with ⟨htag, hx⟩ | ⟨htag, hx⟩ | ⟨htag, hx⟩
      · simp only [β_fn, u_fn, htag, ↓reduceIte]
        have hne := hS _ hx; have hRne := hR_ne_S _ hx
        rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hpolyOf_eval] at hne
        intro h0; apply hne
        have hmul := congrArg (· * R_c.eval₂ ι (eIdx j).1.2) h0
        rw [zero_mul, add_mul, div_mul_cancel₀ _ hRne] at hmul; linear_combination hmul
      · simp only [β_fn, u_fn, htag, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte]
        obtain ⟨hαA, hRne⟩ := Finset.mem_filter.mp hx
        have hne := hA _ hαA
        rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hpolyOf_eval] at hne
        intro h0; apply hne
        have hmul := congrArg (· * R_c.eval₂ ι ((eIdx j).1.2 ^ 2)) h0
        rw [zero_mul, add_mul, div_mul_cancel₀ _ hRne] at hmul; linear_combination hmul
      · simp only [β_fn, u_fn, htag, show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte]
        obtain ⟨hηG, hRne⟩ := Finset.mem_filter.mp hx
        have hne := hG _ hηG
        rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hpolyOf_eval] at hne
        intro h0; apply hne
        have hmul := congrArg (· * R_c.eval₂ ι ((eIdx j).1.2 ^ 2)) h0
        rw [zero_mul, add_mul, div_mul_cancel₀ _ hRne] at hmul; linear_combination hmul
    · intro hall
      refine ⟨?_, ?_, ?_⟩
      · intro β hβ
        have hmem : ((0 : Fin 3), β) ∈ IdxFin := (hmem_Idx _).mpr (Or.inl ⟨rfl, hβ⟩)
        let j : Fin K := eIdx.symm ⟨((0 : Fin 3), β), hmem⟩
        have hj_eq : eIdx j = ⟨((0 : Fin 3), β), hmem⟩ := eIdx.apply_symm_apply _
        have hne := hall j; simp only [β_fn, u_fn, hj_eq, ↓reduceIte] at hne
        rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hpolyOf_eval]
        intro h0; apply hne
        have hRne := hR_ne_S β hβ
        apply mul_right_cancel₀ hRne
        rw [zero_mul, add_mul, div_mul_cancel₀ _ hRne]; linear_combination h0
      · intro α hα
        by_cases hR0 : R_c.eval₂ ι (α ^ 2) = 0
        · rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hR0, zero_mul, add_zero]
          exact hfix_ne.1 α (Finset.mem_filter.mpr ⟨hα, hR0⟩)
        · have hmem : ((1 : Fin 3), α) ∈ IdxFin :=
            (hmem_Idx _).mpr (Or.inr (Or.inl ⟨rfl, Finset.mem_filter.mpr ⟨hα, hR0⟩⟩))
          let j : Fin K := eIdx.symm ⟨((1 : Fin 3), α), hmem⟩
          have hj_eq : eIdx j = ⟨((1 : Fin 3), α), hmem⟩ := eIdx.apply_symm_apply _
          have hne := hall j; simp only [β_fn, u_fn, hj_eq, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte] at hne
          rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hpolyOf_eval]
          intro h0; apply hne
          apply mul_right_cancel₀ hR0
          rw [zero_mul, add_mul, div_mul_cancel₀ _ hR0]; linear_combination h0
      · intro η hη
        by_cases hR0 : R_c.eval₂ ι (η ^ 2) = 0
        · rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hR0, zero_mul, add_zero]
          exact hfix_ne.2 η (Finset.mem_filter.mpr ⟨hη, hR0⟩)
        · have hmem : ((2 : Fin 3), η) ∈ IdxFin :=
            (hmem_Idx _).mpr (Or.inr (Or.inr ⟨rfl, Finset.mem_filter.mpr ⟨hη, hR0⟩⟩))
          let j : Fin K := eIdx.symm ⟨((2 : Fin 3), η), hmem⟩
          have hj_eq : eIdx j = ⟨((2 : Fin 3), η), hmem⟩ := eIdx.apply_symm_apply _
          have hne := hall j; simp only [β_fn, u_fn, hj_eq, show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte] at hne
          rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hpolyOf_eval]
          intro h0; apply hne
          apply mul_right_cancel₀ hR0
          rw [zero_mul, add_mul, div_mul_cancel₀ _ hR0]; linear_combination h0
  -- Phase function `phaseF` on good `v`:
  have hphase_ex : ∀ v : Fin D' → F,
      ∃ ph : F, (∀ j : Fin K, (∑ i : Fin D', ι (v i) * β_fn j ^ (i : ℕ)) + u_fn j ≠ 0) →
        let c' := r_c + fourPowComp (w0 + R_c * polyOf v)
        ι ph = ∑ j : Fin K, γ_fn j / ((∑ i : Fin D', ι (v i) * β_fn j ^ (i : ℕ)) + u_fn j) ∧
        (moebius c' : ℝ) * (psi2 a (resMod a' (r * h' * polyInvMod a' c')) : ℝ) =
          ((ε_c * psi2 a c_fixA : ℤ) : ℝ) * (psi2 a ph : ℝ) := by
    intro v
    by_cases hv : ∀ j : Fin K, (∑ i : Fin D', ι (v i) * β_fn j ^ (i : ℕ)) + u_fn j ≠ 0
    · obtain ⟨hsep, hcop_ag_v⟩ := (hgood_iff v).mpr hv
      have hcop_a'_v : IsCoprime (r_c + fourPowComp (w0 + R_c * polyOf v)) a' :=
        (IsCoprime.mul_right_iff.mp hcop_ag_v).1
      obtain ⟨sum_c, hsum_c, hmoeb_c⟩ :=
        (hsub (polyOf v) (hV_deg_bound (polyOf v) (hpolyOf_deg v))).2.2 hsep
      set c' := r_c + fourPowComp (w0 + R_c * polyOf v)
      set res_F : F := (frobeniusEquiv F 2).symm (resMod a' (r * h' * polyInvMod a' c'))
      have hres_sq : res_F ^ 2 = resMod a' (r * h' * polyInvMod a' c') :=
        (frobeniusEquiv F 2).apply_symm_apply _
      have hres_L : ι res_F = ∑ α ∈ rootsA, γ_a α / ((w0 + R_c * polyOf v).eval₂ ι (α ^ 2) + u_a α) := by
        apply sq_injective_char2
        rw [← map_pow, hres_sq, algebraMap_resMod_eq_sum_roots ha' hd_a' hAcard hsplitA, CharTwo.sum_sq]
        refine Finset.sum_congr rfl fun α hα ↦ ?_
        have ha'_0 : a'.eval₂ ι α = 0 := by
          rw [← Polynomial.eval_map, hsplitA, Polynomial.eval_prod]; exact Finset.prod_eq_zero hα (by simp)
        have hc'_ev : c'.eval₂ ι α = ((w0 + R_c * polyOf v).eval₂ ι (α ^ 2) + u_a α) ^ 2 := by
          rw [show c' = r_c + fourPowComp (w0 + R_c * polyOf v) from rfl, Polynomial.eval₂_add,
            eval₂_fourPowComp, CharTwo.add_sq, hu_a_sq, add_comm]
        have hc'_ne : c'.eval₂ ι α ≠ 0 := by
          rw [hc'_ev]; exact pow_ne_zero 2 ((hcop_a'_iff (polyOf v)).mp hcop_a'_v α hα)
        have hinv_ev : (polyInvMod a' c').eval₂ ι α = (c'.eval₂ ι α)⁻¹ := by
          obtain ⟨q, hq⟩ := polyInvMod_spec hcop_a'_v.symm
          have hev := congrArg (Polynomial.eval₂ ι α) hq
          rw [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_one,
            Polynomial.eval₂_mul, ha'_0, zero_mul] at hev
          exact mul_left_cancel₀ hc'_ne ((sub_eq_zero.mp hev).trans (mul_inv_cancel₀ hc'_ne).symm)
        rw [div_pow, hγ_a_sq, Polynomial.eval₂_mul, Polynomial.eval₂_mul, hinv_ev, hc'_ev]; ring
      -- Split `rootsA` into `rootsA_fix ∪ rootsA_free`!
      have hres_split : ι (res_F + c_fixA) =
          ∑ α ∈ rootsA_free, γ_a α / ((w0 + R_c * polyOf v).eval₂ ι (α ^ 2) + u_a α) := by
        have hdisj : Disjoint rootsA_fix rootsA_free := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
        have hunion : rootsA = rootsA_fix ∪ rootsA_free := by
          ext α; simp only [rootsA_fix, rootsA_free, Finset.mem_union, Finset.mem_filter]
          by_cases h0 : R_c.eval₂ ι (α ^ 2) = 0
          · simp [h0]
          · simp [h0]
        have hfix_eq : ∑ α ∈ rootsA_fix, γ_a α / ((w0 + R_c * polyOf v).eval₂ ι (α ^ 2) + u_a α) =
            fixedSumA := Finset.sum_congr rfl fun α hα ↦ by
          rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, (Finset.mem_filter.mp hα).2, zero_mul, add_zero]
        rw [map_add, hres_L, hc_fixA, hunion, Finset.sum_union hdisj, hfix_eq]
        rw [add_comm fixedSumA, add_assoc, CharTwo.add_self_eq_zero, add_zero]
      refine ⟨sum_c + (res_F + c_fixA), fun _ ↦ ⟨?_, ?_⟩⟩
      · -- Match `ι (sum_c + (res_F + c_fixA))` to `∑ j : Fin K, γ_fn j / (v(β_fn j) + u_fn j)`!
        rw [map_add, hsum_c, hres_split]
        have hsum_K : (∑ j : Fin K, γ_fn j / ((∑ i : Fin D', ι (v i) * β_fn j ^ (i : ℕ)) + u_fn j)) =
            ∑ p ∈ IdxFin,
              if p.1 = 0 then γ_c p.2 / ((w0 + R_c * polyOf v).eval₂ ι p.2 + u_c p.2)
              else if p.1 = 1 then γ_a p.2 / ((w0 + R_c * polyOf v).eval₂ ι (p.2 ^ 2) + u_a p.2)
              else 0 := by
          rw [← Finset.sum_coe_sort IdxFin]
          refine Fintype.sum_equiv eIdx _ _ fun j ↦ ?_
          rcases (hmem_Idx (eIdx j).1).mp (eIdx j).2 with ⟨htag, hx⟩ | ⟨htag, hx⟩ | ⟨htag, hx⟩
          · simp only [β_fn, u_fn, γ_fn, htag, ↓reduceIte]
            have hRne := hR_ne_S _ hx
            rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hpolyOf_eval, div_div]
            congr 1
            rw [mul_add, mul_div_cancel₀ _ hRne]; ring
          · simp only [β_fn, u_fn, γ_fn, htag, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte]
            have hRne := (Finset.mem_filter.mp hx).2
            rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hpolyOf_eval, div_div]
            congr 1
            rw [mul_add, mul_div_cancel₀ _ hRne]; ring
          · simp only [γ_fn, htag, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
              ↓reduceIte, zero_div]
        rw [hsum_K]
        have hd01 : Disjoint (rootsS.image fun β ↦ ((0 : Fin 3), β))
            ((rootsA_free.image fun α ↦ ((1 : Fin 3), α)) ∪ (rootsG_free.image fun η ↦ ((2 : Fin 3), η))) := by
          rw [Finset.disjoint_left]; intro p h1 h2
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
          rcases Finset.mem_union.mp h2 with h2 | h2
          · obtain ⟨_, _, he⟩ := Finset.mem_image.mp h2
            have hfst : (1 : Fin 3) = 0 := congrArg Prod.fst he
            exact (by decide : (1 : Fin 3) ≠ 0) hfst
          · obtain ⟨_, _, he⟩ := Finset.mem_image.mp h2
            have hfst : (2 : Fin 3) = 0 := congrArg Prod.fst he
            exact (by decide : (2 : Fin 3) ≠ 0) hfst
        have hd12 : Disjoint (rootsA_free.image fun α ↦ ((1 : Fin 3), α))
            (rootsG_free.image fun η ↦ ((2 : Fin 3), η)) := by
          rw [Finset.disjoint_left]; intro p h1 h2
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨_, _, he⟩ := Finset.mem_image.mp h2
          have hfst : (2 : Fin 3) = 1 := congrArg Prod.fst he
          exact (by decide : (2 : Fin 3) ≠ 1) hfst
        dsimp only [IdxFin]
        rw [Finset.sum_union hd01, Finset.sum_union hd12,
          Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2),
          Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2),
          Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)]
        simp [ι]
      · rw [hmoeb_c, ← hres_sq, psi2_sq a res_F (pow_two_pow_eq_self_of_card hcard _)]
        have hpsi_sum : psi2 a (sum_c + (res_F + c_fixA)) =
            psi2 a sum_c * psi2 a res_F * psi2 a c_fixA := by
          rw [psi2_add a sum_c _ (pow_two_pow_eq_self_of_card hcard _) (pow_two_pow_eq_self_of_card hcard _),
            psi2_add a res_F c_fixA (pow_two_pow_eq_self_of_card hcard _) (pow_two_pow_eq_self_of_card hcard _),
            mul_assoc]
        have hcf_sq : (psi2 a c_fixA : ℝ) * (psi2 a c_fixA : ℝ) = 1 := by
          rcases psi2_eq_one_or_neg_one a c_fixA with h | h <;> simp [h]
        push_cast [hpsi_sum]
        calc (ε_c : ℝ) * (psi2 a sum_c : ℝ) * (psi2 a res_F : ℝ)
            = (ε_c : ℝ) * (psi2 a sum_c : ℝ) * (psi2 a res_F : ℝ) * ((psi2 a c_fixA : ℝ) * (psi2 a c_fixA : ℝ)) := by
              rw [hcf_sq, mul_one]
          _ = (ε_c : ℝ) * (psi2 a c_fixA : ℝ) * ((psi2 a sum_c : ℝ) * (psi2 a res_F : ℝ) * (psi2 a c_fixA : ℝ)) := by
              ring
    · exact ⟨0, fun hv' ↦ absurd hv' hv⟩
  choose phaseF hphaseF using hphase_ex
  have hε_tot : |((ε_c * psi2 a c_fixA : ℤ) : ℝ)| = 1 := by
    push_cast; rw [abs_mul, abs_psi2_eq_one, mul_one]
    rcases hε_pm with h | h <;> simp [h]
  refine ⟨K, hK_le, ?_⟩
  have hsum_eq :
      (∑ v ∈ (finite_degree_lt (F := F) D').toFinset,
          let c' := r_c + fourPowComp (w0 + R_c * v)
          if IsCoprime c' (a' * g) then
            (moebius c' : ℝ) * (psi2 a (resMod a' (r * h' * polyInvMod a' c')) : ℝ)
          else 0) =
      ((ε_c * psi2 a c_fixA : ℤ) : ℝ) *
        ∑ v ∈ Finset.univ.filter (fun v : Fin D' → F ↦
            ∀ j : Fin K, (∑ i : Fin D', ι (v i) * β_fn j ^ (i : ℕ)) + u_fn j ≠ 0),
          (psi2 a (phaseF v) : ℝ) := by
    rw [Finset.mul_sum]
    have hbij : (∑ v ∈ (finite_degree_lt (F := F) D').toFinset,
          let c' := r_c + fourPowComp (w0 + R_c * v)
          if IsCoprime c' (a' * g) then
            (moebius c' : ℝ) * (psi2 a (resMod a' (r * h' * polyInvMod a' c')) : ℝ)
          else 0) =
        ∑ v : Fin D' → F,
          let c' := r_c + fourPowComp (w0 + R_c * polyOf v)
          if IsCoprime c' (a' * g) then
            (moebius c' : ℝ) * (psi2 a (resMod a' (r * h' * polyInvMod a' c')) : ℝ)
          else 0 := by
      symm
      refine Finset.sum_bij (fun v _ ↦ polyOf v)
        (fun v _ ↦ (finite_degree_lt (F := F) D').mem_toFinset.mpr (hpolyOf_deg v))
        (fun _ _ _ _ he ↦ (Polynomial.degreeLTEquiv F D').symm.injective (Subtype.ext he))
        (fun w hw ↦ ⟨Polynomial.degreeLTEquiv F D' ⟨w, Polynomial.mem_degreeLT.mpr
            ((finite_degree_lt (F := F) D').mem_toFinset.mp hw)⟩, Finset.mem_univ _,
          by change ((Polynomial.degreeLTEquiv F D').symm (Polynomial.degreeLTEquiv F D' _) : F[X]) = w
             rw [(Polynomial.degreeLTEquiv F D').symm_apply_apply]⟩)
        (fun _ _ ↦ rfl)
    rw [hbij, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun v : Fin D' → F ↦ ∀ j : Fin K, (∑ i : Fin D', ι (v i) * β_fn j ^ (i : ℕ)) + u_fn j ≠ 0)]
    have hzero_bad : ∑ v ∈ Finset.univ.filter (fun v : Fin D' → F ↦
          ¬ ∀ j : Fin K, (∑ i : Fin D', ι (v i) * β_fn j ^ (i : ℕ)) + u_fn j ≠ 0),
        (let c' := r_c + fourPowComp (w0 + R_c * polyOf v)
         if IsCoprime c' (a' * g) then
           (moebius c' : ℝ) * (psi2 a (resMod a' (r * h' * polyInvMod a' c')) : ℝ)
         else 0) = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have hnot := (Finset.mem_filter.mp hv).2
      dsimp only
      split_ifs with hcop_v
      · have hnotsep : ¬ (r_c + fourPowComp (w0 + R_c * polyOf v)).Separable := fun hsep ↦
          hnot ((hgood_iff v).mp ⟨hsep, hcop_v⟩)
        simp [moebius_eq_zero_of_not_separable hnotsep]
      · rfl
    rw [hzero_bad, add_zero]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hgood := (Finset.mem_filter.mp hv).2
    have hcop_v := ((hgood_iff v).mpr hgood).2
    dsimp only; simp only [hcop_v, ↓reduceIte]
    exact (hphaseF v hgood).2
  rw [hsum_eq, abs_mul, hε_tot, one_mul]
  exact hAS D' K hD'_pos β_fn u_fn γ_fn hFrob hAct phaseF (fun v hv ↦ (hphaseF v hv).1)

/-- **Inactive `a₁` MDS count bound for Sum 2**:
at most `2 * 12 ^ D_v` polynomials `a₁ ∈ A1set' F d_c'` fail the Sum 2 active-cluster condition. -/
private lemma sum2_badA1_ncard_le {F : Type*} [Field F] [Finite F] [CharP F 2]
    {d_c' : ℕ} (hd_c' : 4 ≤ d_c') {a' h' r B : F[X]}
    (hB_mem : B ∈ Bset' F d_c') (hB_ne : B ≠ 0)
    {D' : ℕ}
    (hsum_D :
      (powPart (C B.leadingCoeff⁻¹ * B)).natDegree +
        (if Even d_c' then d_c' / 2 - 1 - B.natDegree + 1 else 0) + D' = (d_c' + 3) / 4) :
    let L := AlgebraicClosure F
    let ι : F →+* L := algebraMap F L
    let S_c := sqfPart (C B.leadingCoeff⁻¹ * B)
    let rootsS := (S_c.map ι).roots.toFinset
    Set.ncard {a₁ ∈ A1set' F d_c' |
      ¬ (D' - 1 ≤ (rootsS.filter fun β ↦ a₁.eval₂ ι (β ^ 2) ∉ sum2Forb (L := L) d_c' B a' h' r β).card)} ≤
      2 * 12 ^ ((d_c' + 1) / 4) := by
  let L := AlgebraicClosure F
  let ι : F →+* L := algebraMap F L
  have : CharP L 2 := charP_two_of_algebra' F
  set B_mon := C B.leadingCoeff⁻¹ * B
  have hB_mon : B_mon.Monic := by
    rw [show B_mon = C B.leadingCoeff⁻¹ * B from rfl, mul_comm]; exact Polynomial.monic_mul_leadingCoeff_inv hB_ne
  set S_c := sqfPart B_mon
  set R_c := powPart B_mon
  set rootsS := (S_c.map ι).roots.toFinset
  set D_v := (d_c' + 1) / 4
  by_cases hD1 : D' ≤ 1
  · have hemp : {a₁ ∈ A1set' F d_c' |
        ¬ (D' - 1 ≤ (rootsS.filter fun β ↦ a₁.eval₂ ι (β ^ 2) ∉ sum2Forb (L := L) d_c' B a' h' r β).card)} = ∅ := by
      ext a₁; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_not]
      intro _; omega
    dsimp only; rw [hemp, Set.ncard_empty]; exact Nat.zero_le _
  have hScard : rootsS.card = S_c.natDegree := (monic_squarefree_splits_finset (L := L) (sqfPart_monic B_mon) (sqfPart_squarefree B_mon)).2
  have hSR_deg : S_c.natDegree + R_c.natDegree = B.natDegree := by
    rw [natDegree_sqfPart_add_powPart hB_mon, Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hB_ne))]
  have hS_ge_Dv : D_v + (D' - 1) ≤ S_c.natDegree + 1 := by
    by_cases he : Even d_c'
    · rcases he with ⟨m, hm⟩
      have hB_lt : B.degree < ((d_c' / 2 : ℕ) : WithBot ℕ) := by simpa [Bset', show Even d_c' from ⟨m, hm⟩] using hB_mem
      rw [Polynomial.degree_eq_natDegree hB_ne, Nat.cast_lt] at hB_lt
      simp only [show Even d_c' from ⟨m, hm⟩, ↓reduceIte] at hsum_D
      omega
    · have hB_m : B ∈ monicOfDegree F ((d_c' - 1) / 2) := by simpa [Bset', he] using hB_mem
      have hB_deg := hB_m.2
      simp only [he, ↓reduceIte] at hsum_D
      have hodd := Nat.not_even_iff_odd.mp he
      rcases hodd with ⟨m, hm⟩
      omega
  have hS_le_2Dv : S_c.natDegree ≤ 2 * D_v + 1 := by
    by_cases he : Even d_c'
    · rcases he with ⟨m, hm⟩
      have hB_lt : B.degree < ((d_c' / 2 : ℕ) : WithBot ℕ) := by simpa [Bset', show Even d_c' from ⟨m, hm⟩] using hB_mem
      rw [Polynomial.degree_eq_natDegree hB_ne, Nat.cast_lt] at hB_lt
      omega
    · have hB_m : B ∈ monicOfDegree F ((d_c' - 1) / 2) := by simpa [Bset', he] using hB_mem
      have hB_deg := hB_m.2
      omega
  set S_sq : Finset L := rootsS.image (fun β ↦ β ^ 2)
  have hsq_inj : Function.Injective (fun β : L ↦ β ^ 2) := fun _ _ h ↦ sq_injective_char2 h
  have hSsq_card : S_sq.card = S_c.natDegree := by rw [Finset.card_image_of_injective _ hsq_inj, hScard]
  let forb_sq : L → Finset L := fun z ↦ sum2Forb (L := L) d_c' B a' h' r (sqrtL z)
  have hsub : {a₁ ∈ A1set' F d_c' |
      ¬ (D' - 1 ≤ (rootsS.filter fun β ↦ a₁.eval₂ ι (β ^ 2) ∉ sum2Forb (L := L) d_c' B a' h' r β).card)} ⊆
      {a₁ : F[X] | a₁.degree < (D_v : ℕ) ∧
        D_v ≤ (S_sq.filter fun z ↦ a₁.eval₂ ι z ∈ forb_sq z).card} := by
    intro a₁ ⟨ha₁_deg, ha₁_bad⟩
    refine ⟨ha₁_deg, ?_⟩
    have hcomp := Finset.card_filter_add_card_filter_not (s := rootsS)
      (fun β ↦ a₁.eval₂ ι (β ^ 2) ∈ sum2Forb (L := L) d_c' B a' h' r β)
    have hhits_eq : (rootsS.filter fun β ↦ a₁.eval₂ ι (β ^ 2) ∈ sum2Forb (L := L) d_c' B a' h' r β).card =
        (S_sq.filter fun z ↦ a₁.eval₂ ι z ∈ forb_sq z).card := by
      refine Finset.card_bij (fun β _ ↦ β ^ 2) ?_ (fun _ _ _ _ h ↦ hsq_inj h) ?_
      · intro β hβ
        obtain ⟨hβS, hmem⟩ := Finset.mem_filter.mp hβ
        exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hβS, by simpa only [forb_sq, sqrtL_sq_cancel] using hmem⟩
      · intro z hz
        obtain ⟨hzS, hmem⟩ := Finset.mem_filter.mp hz
        obtain ⟨β, hβS, rfl⟩ := Finset.mem_image.mp hzS
        exact ⟨β, Finset.mem_filter.mpr ⟨hβS, by simpa only [forb_sq, sqrtL_sq_cancel] using hmem⟩, rfl⟩
    omega
  have hfin : ({a₁ : F[X] | a₁.degree < (D_v : ℕ) ∧
      D_v ≤ (S_sq.filter fun z ↦ a₁.eval₂ ι z ∈ forb_sq z).card}).Finite :=
    (finite_degree_lt D_v).subset fun _ h ↦ h.1
  have hmds := ncard_degreeLT_multi_hits_le (F := F) S_sq forb_sq 3 D_v D_v
    (fun z _ ↦ card_sum2Forb_le_three d_c' B a' h' r (sqrtL z))
  have hch_le : Nat.choose S_sq.card D_v ≤ 2 * 4 ^ D_v := by
    have h1 : Nat.choose S_sq.card D_v ≤ 2 ^ S_sq.card := by
      by_cases hle : D_v ≤ S_sq.card
      · calc Nat.choose S_sq.card D_v
            ≤ ∑ j ∈ Finset.range (S_sq.card + 1), Nat.choose S_sq.card j :=
              Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
          _ = 2 ^ S_sq.card := Nat.sum_range_choose S_sq.card
      · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
    calc Nat.choose S_sq.card D_v ≤ 2 ^ S_sq.card := h1
      _ ≤ 2 ^ (2 * D_v + 1) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
      _ = 2 * 4 ^ D_v := by rw [pow_succ, pow_mul]; norm_num; ring
  calc Set.ncard {a₁ ∈ A1set' F d_c' |
          ¬ (D' - 1 ≤ (rootsS.filter fun β ↦ a₁.eval₂ ι (β ^ 2) ∉ sum2Forb (L := L) d_c' B a' h' r β).card)}
      ≤ Set.ncard {a₁ : F[X] | a₁.degree < (D_v : ℕ) ∧
          D_v ≤ (S_sq.filter fun z ↦ a₁.eval₂ ι z ∈ forb_sq z).card} := Set.ncard_le_ncard hsub hfin
    _ ≤ Nat.card F ^ (D_v - D_v) * 3 ^ D_v * Nat.choose S_sq.card D_v := hmds
    _ = 3 ^ D_v * Nat.choose S_sq.card D_v := by rw [Nat.sub_self, pow_zero, one_mul]
    _ ≤ 3 ^ D_v * (2 * 4 ^ D_v) := Nat.mul_le_mul_left _ hch_le
    _ = 2 * 12 ^ D_v := by rw [show (12 : ℕ) = 3 * 4 by decide, mul_pow]; ring

/-- **Full inner Sum 2 bound** (stratified by `t = deficitPow d_B B` with `α = 601 / 100`). -/
private lemma sum2_inner_bound {a : ℕ} (ha : 19 ≤ a)
    (hAS : VandermondeASBound a)
    {d_a' d_g d_c' : ℕ} (hd_a' : 1 ≤ d_a') (hd_c' : 8 ≤ d_c')
    (hratio : (((d_c' - 1) / 2 + d_a' + d_g : ℕ) : ℝ) / (((d_c' + 3) / 4 : ℕ) : ℝ) ≤ 601 / 100)
    {a' g h' r : (GaloisField 2 a)[X]}
    (ha' : a' ∈ monicOfDegree (GaloisField 2 a) d_a') (ha'_sqf : Squarefree a')
    (hg : g ∈ monicOfDegree (GaloisField 2 a) d_g) (hg_sqf : Squarefree g)
    (hcop_ag : IsCoprime a' g) :
    let F := GaloisField 2 a
    let q : ℝ := ((2 ^ a : ℕ) : ℝ)
    let D_c := (d_c' + 3) / 4
    let D_v := (d_c' + 1) / 4
    |(∑ c' ∈ (monicOfDegree_finite (F := F) d_c').toFinset,
        if IsCoprime c' (a' * g) then
          (moebius c' : ℝ) * (psi2 a (resMod a' (r * h' * polyInvMod a' c')) : ℝ)
        else 0)| ≤
      (10 * q * ((D_c : ℝ) + 1) ^ 2 * (betaTwo (601 / 100)) ^ D_c + 10 * q) *
        q ^ ((d_c' : ℝ) - (D_c : ℝ) / 2) +
      2 * (12 : ℝ) ^ D_v * q ^ ((d_c' : ℝ) - (D_v : ℝ)) := by
  let F := GaloisField 2 a
  let : Fintype F := Fintype.ofFinite F
  let L := AlgebraicClosure F
  let ι : F →+* L := algebraMap F L
  have ha0 : a ≠ 0 := by omega
  have hcard : Nat.card F = 2 ^ a := GaloisField.card 2 a ha0
  have hq4 : 4 ≤ Nat.card F := by rw [hcard]; exact le_trans (by decide : 4 ≤ 2 ^ 19) (Nat.pow_le_pow_right (by decide) ha)
  set q : ℝ := ((2 ^ a : ℕ) : ℝ)
  have hq_eq : (Nat.card F : ℝ) = q := by rw [hcard]
  have hqpos : (0 : ℝ) < q := by simp only [q]; positivity
  have hq1 : (1 : ℝ) ≤ q := by simp only [q]; exact_mod_cast (Nat.one_le_pow a 2 (by decide))
  set D_c : ℕ := (d_c' + 3) / 4
  set D_v : ℕ := (d_c' + 1) / 4
  set d_B : ℕ := (d_c' - 1) / 2
  set K_c : ℕ := if Even d_c' then d_c' / 2 else (d_c' - 1) / 2
  have hKc_sum : K_c + D_v + D_c = d_c' := by
    rcases Nat.even_or_odd' d_c' with ⟨m, rfl | rfl⟩
    · simp only [K_c, D_v, D_c, show Even (2 * m) from ⟨m, by omega⟩, ↓reduceIte]; omega
    · simp only [K_c, D_v, D_c, show ¬ Even (2 * m + 1) by rintro ⟨k, hk⟩; omega, ↓reduceIte]; omega
  have hDc_pos : 1 ≤ D_c := by omega
  let summand (c' : F[X]) : ℝ :=
    if IsCoprime c' (a' * g) then
      (moebius c' : ℝ) * (psi2 a (resMod a' (r * h' * polyInvMod a' c')) : ℝ)
    else 0
  have hsummand_le1 : ∀ c', |summand c'| ≤ 1 := fun c' ↦ by
    dsimp only [summand]; split_ifs
    · rw [abs_mul, abs_psi2_eq_one, mul_one]; exact abs_moebius_le_one c'
    · simp
  dsimp only
  rw [sum_monicOfDegree_eq_triple_sum' (by omega : 1 ≤ d_c') summand]
  set Bfin := (Bset'_finite (F := F) d_c').toFinset
  set Afin := (A1set'_finite (F := F) d_c').toFinset
  set Wfin := (Wset'_finite (F := F) d_c').toFinset
  have hAfin_card : (Afin.card : ℝ) = q ^ D_v := by
    rw [← hq_eq]; exact_mod_cast (by rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_A1set'])
  have hWfin_card : (Wfin.card : ℝ) = q ^ D_c := by
    rw [← hq_eq]; exact_mod_cast (by rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_Wset'])
  have hBfin_card : (Bfin.card : ℝ) = q ^ K_c := by
    rw [← hq_eq]; exact_mod_cast (by rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_Bset'])
  -- Measure bound for `B ∈ Bfin` with `t ≤ deficitPow d_B B`:
  have hB_meas : ∀ t : ℕ, ((Bfin.filter fun B ↦ t ≤ deficitPow d_B B).card : ℝ) ≤
      10 * q ^ ((K_c : ℝ) - (t : ℝ) / 2) := by
    intro t
    have hset : ((Bfin.filter fun B ↦ t ≤ deficitPow d_B B) : Set F[X]) =
        {B ∈ Bset' F d_c' | t ≤ deficitPow d_B B} := by
      ext B; simp [Bfin]
    rw [← Set.ncard_coe_finset, hset]
    by_cases he : Even d_c'
    · rcases he with ⟨m, hm⟩
      have hKc_eq : K_c = d_B + 1 := by simp only [K_c, show Even d_c' from ⟨m, hm⟩, ↓reduceIte, d_B]; omega
      have hBset_eq : {B ∈ Bset' F d_c' | t ≤ deficitPow d_B B} =
          {B : F[X] | B.degree < ((d_B + 1 : ℕ) : WithBot ℕ) ∧ t ≤ deficitPow d_B B} := by
        ext B; simp only [Bset', show Even d_c' from ⟨m, hm⟩, ↓reduceIte, Set.mem_ofPred_eq,
          show d_c' / 2 = d_B + 1 by omega]
      rw [hBset_eq, hKc_eq, ← hq_eq]
      simpa only [Nat.cast_add, Nat.cast_one] using ncard_degreeLT_deficitPow_ge_le hq4 d_B t
    · have hKc_eq : K_c = d_B := by simp only [K_c, he, ↓reduceIte, d_B]
      have hBset_eq : Bset' F d_c' = monicOfDegree F d_B := by simp only [Bset', he, ↓reduceIte, d_B]
      have hsub : {B ∈ Bset' F d_c' | t ≤ deficitPow d_B B} ⊆
          {B : F[X] | B ∈ monicOfDegree F d_B ∧ t ≤ (powPart B).natDegree} := by
        intro B ⟨hBm, hdt⟩
        rw [hBset_eq] at hBm
        refine ⟨hBm, ?_⟩
        simp only [deficitPow, hBm.1.ne_zero, ↓reduceIte, hBm.2, Nat.sub_self, zero_add,
          hBm.1.leadingCoeff, inv_one, map_one, one_mul] at hdt
        exact hdt
      have hfin : ({B : F[X] | B ∈ monicOfDegree F d_B ∧ t ≤ (powPart B).natDegree}).Finite :=
        (monicOfDegree_finite d_B).subset fun _ h ↦ h.1
      calc (Set.ncard {B ∈ Bset' F d_c' | t ≤ deficitPow d_B B} : ℝ)
          ≤ (Set.ncard {B : F[X] | B ∈ monicOfDegree F d_B ∧ t ≤ (powPart B).natDegree} : ℝ) := by
            exact_mod_cast Set.ncard_le_ncard hsub hfin
        _ ≤ 4 * (Nat.card F : ℝ) ^ ((d_B : ℝ) - (t : ℝ) / 2) := ncard_monic_powPart_ge_le hq4 d_B t
        _ ≤ 10 * q ^ ((K_c : ℝ) - (t : ℝ) / 2) := by
            rw [hKc_eq, hq_eq]; linarith [Real.rpow_nonneg hqpos.le ((d_B : ℝ) - (t : ℝ) / 2)]
  -- Split `Bfin` into `Btail` (`B = 0` or `e_inf + R_c.natDegree ≥ D_c`) and `Bmain` (`B ≠ 0` and `D' ≥ 1`).
  let e_inf_fn (B : F[X]) : ℕ := if Even d_c' then d_c' / 2 - 1 - B.natDegree + 1 else 0
  let R_c_fn (B : F[X]) : F[X] := powPart (C B.leadingCoeff⁻¹ * B)
  let isMain (B : F[X]) : Prop := B ≠ 0 ∧ (R_c_fn B).natDegree + e_inf_fn B < D_c
  set Bmain := Bfin.filter isMain
  set Btail := Bfin.filter (fun B ↦ ¬ isMain B)
  have hsplit_B :
      |∑ B ∈ Bfin, ∑ a₁ ∈ Afin, ∑ w ∈ Wfin, summand (fibreRep' d_c' B a₁ + fourPowComp w)| ≤
      (∑ B ∈ Btail, |∑ a₁ ∈ Afin, ∑ w ∈ Wfin, summand (fibreRep' d_c' B a₁ + fourPowComp w)|) +
      (∑ B ∈ Bmain, |∑ a₁ ∈ Afin, ∑ w ∈ Wfin, summand (fibreRep' d_c' B a₁ + fourPowComp w)|) := by
    rw [← Finset.sum_filter_add_sum_filter_not Bfin isMain, add_comm]
    exact (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _))
  -- 1. Bound `Btail` (every `B ∈ Btail` satisfies `D_c - 1 ≤ deficitPow d_B B`!).
  have hBtail_le :
      ∑ B ∈ Btail, |∑ a₁ ∈ Afin, ∑ w ∈ Wfin, summand (fibreRep' d_c' B a₁ + fourPowComp w)| ≤
        10 * q * q ^ ((d_c' : ℝ) - (D_c : ℝ) / 2) := by
    have hsub_tail : Btail ⊆ Bfin.filter (fun B ↦ D_c - 1 ≤ deficitPow d_B B) := by
      intro B hB
      obtain ⟨hBm, hnot⟩ := Finset.mem_filter.mp hB
      refine Finset.mem_filter.mpr ⟨hBm, ?_⟩
      by_cases hB0 : B = 0
      · rw [hB0, deficitPow_zero]; omega
      · have hge : D_c ≤ (R_c_fn B).natDegree + e_inf_fn B := by
          by_contra hlt; exact hnot ⟨hB0, Nat.lt_of_not_ge hlt⟩
        simp only [deficitPow, hB0, ↓reduceIte]
        dsimp only [R_c_fn] at hge
        by_cases he : Even d_c'
        · rcases he with ⟨m, hm⟩
          have h1 : e_inf_fn B = (d_B - B.natDegree) + 1 := by
            simp only [e_inf_fn, show Even d_c' from ⟨m, hm⟩, ↓reduceIte, d_B]; omega
          omega
        · have h1 : e_inf_fn B = 0 := by simp [e_inf_fn, he]
          omega
    have htriv_B : ∀ B, |∑ a₁ ∈ Afin, ∑ w ∈ Wfin, summand (fibreRep' d_c' B a₁ + fourPowComp w)| ≤
        q ^ D_v * q ^ D_c := fun B ↦ by
      calc |∑ a₁ ∈ Afin, ∑ w ∈ Wfin, summand (fibreRep' d_c' B a₁ + fourPowComp w)|
          ≤ ∑ a₁ ∈ Afin, |∑ w ∈ Wfin, summand (fibreRep' d_c' B a₁ + fourPowComp w)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _a₁ ∈ Afin, q ^ D_c := Finset.sum_le_sum fun a₁ _ ↦
            (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun w _ ↦ hsummand_le1 _).trans
              (by simp [hWfin_card]))
        _ = q ^ D_v * q ^ D_c := by simp [hAfin_card]
    have htail_card : (Btail.card : ℝ) ≤ 10 * q ^ ((K_c : ℝ) - ((D_c - 1 : ℕ) : ℝ) / 2) :=
      ((Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card hsub_tail)).trans (hB_meas (D_c - 1))
    calc ∑ B ∈ Btail, |∑ a₁ ∈ Afin, ∑ w ∈ Wfin, summand (fibreRep' d_c' B a₁ + fourPowComp w)|
        ≤ ∑ _B ∈ Btail, q ^ D_v * q ^ D_c := Finset.sum_le_sum fun B _ ↦ htriv_B B
      _ = (Btail.card : ℝ) * (q ^ D_v * q ^ D_c) := by simp
      _ ≤ (10 * q ^ ((K_c : ℝ) - ((D_c - 1 : ℕ) : ℝ) / 2)) * (q ^ D_v * q ^ D_c) :=
          mul_le_mul_of_nonneg_right htail_card (by positivity)
      _ ≤ 10 * q * q ^ ((d_c' : ℝ) - (D_c : ℝ) / 2) := by
          have hLHS_r : (10 * q ^ ((K_c : ℝ) - ((D_c - 1 : ℕ) : ℝ) / 2)) * (q ^ D_v * q ^ D_c) =
              10 * (q ^ ((K_c : ℝ) - ((D_c - 1 : ℕ) : ℝ) / 2) * q ^ (D_v : ℝ) * q ^ (D_c : ℝ)) := by
            rw [Real.rpow_natCast, Real.rpow_natCast]; ring
          have hRHS_r : 10 * q * q ^ ((d_c' : ℝ) - (D_c : ℝ) / 2) =
              10 * (q ^ (1 : ℝ) * q ^ ((d_c' : ℝ) - (D_c : ℝ) / 2)) := by
            rw [Real.rpow_one]; ring
          rw [hLHS_r, hRHS_r, ← Real.rpow_add hqpos, ← Real.rpow_add hqpos, ← Real.rpow_add hqpos]
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 ?_) (by norm_num)
          rw [Nat.cast_sub hDc_pos, Nat.cast_one]
          have hKcR : (K_c : ℝ) + (D_v : ℝ) + (D_c : ℝ) = (d_c' : ℝ) := by exact_mod_cast hKc_sum
          linarith
  -- 2. For each `B ∈ Bmain`, split `Afin` into `Agood B` and `Abad B`!
  let isGoodA1 (B a₁ : F[X]) : Prop :=
    let S_c := sqfPart (C B.leadingCoeff⁻¹ * B)
    let rootsS := (S_c.map ι).roots.toFinset
    let D' := D_c - e_inf_fn B - (R_c_fn B).natDegree
    D' - 1 ≤ (rootsS.filter fun β ↦ a₁.eval₂ ι (β ^ 2) ∉ sum2Forb (L := L) d_c' B a' h' r β).card
  have hperB_split : ∀ B ∈ Bmain,
      |∑ a₁ ∈ Afin, ∑ w ∈ Wfin, summand (fibreRep' d_c' B a₁ + fourPowComp w)| ≤
        2 * (12 : ℝ) ^ D_v * q ^ D_c +
        q ^ D_v * ((D_c : ℝ) + 1) * (betaTwo (601 / 100)) ^ D_c *
          q ^ ((D_c : ℝ) - ((D_c - e_inf_fn B - (R_c_fn B).natDegree : ℕ) : ℝ) / 2 + 1 / 2) := by
    intro B hB
    obtain ⟨hBm, hBne, hltD⟩ := Finset.mem_filter.mp hB
    have hB_mem : B ∈ Bset' F d_c' := (Bset'_finite (F := F) d_c').mem_toFinset.mp hBm
    set D' := D_c - e_inf_fn B - (R_c_fn B).natDegree
    have hD'_pos : 1 ≤ D' := by omega
    have hsum_D : (R_c_fn B).natDegree + e_inf_fn B + D' = D_c := by omega
    rw [← Finset.sum_filter_add_sum_filter_not Afin (isGoodA1 B), add_comm]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · -- Bad `a₁` contribution:
      have hbad_card : ((Afin.filter fun a₁ ↦ ¬ isGoodA1 B a₁).card : ℝ) ≤ 2 * (12 : ℝ) ^ D_v := by
        have hset : ((Afin.filter fun a₁ ↦ ¬ isGoodA1 B a₁) : Set F[X]) =
            {a₁ ∈ A1set' F d_c' | ¬ isGoodA1 B a₁} := by ext a₁; simp [Afin]
        rw [← Set.ncard_coe_finset, hset]
        exact_mod_cast sum2_badA1_ncard_le (F := F) (by omega : 4 ≤ d_c') hB_mem hBne hsum_D
      calc |∑ a₁ ∈ Afin.filter (fun a₁ ↦ ¬ isGoodA1 B a₁), ∑ w ∈ Wfin, summand (fibreRep' d_c' B a₁ + fourPowComp w)|
          ≤ ∑ a₁ ∈ Afin.filter (fun a₁ ↦ ¬ isGoodA1 B a₁), |∑ w ∈ Wfin, summand (fibreRep' d_c' B a₁ + fourPowComp w)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _a₁ ∈ Afin.filter (fun a₁ ↦ ¬ isGoodA1 B a₁), q ^ D_c :=
            Finset.sum_le_sum fun a₁ _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
              ((Finset.sum_le_sum fun w _ ↦ hsummand_le1 _).trans (by simp [hWfin_card]))
        _ = ((Afin.filter fun a₁ ↦ ¬ isGoodA1 B a₁).card : ℝ) * q ^ D_c := by simp
        _ ≤ (2 * (12 : ℝ) ^ D_v) * q ^ D_c := mul_le_mul_of_nonneg_right hbad_card (by positivity)
    · -- Good `a₁` contribution via `sum_degree_lt_eq_coset_sum'` + `sum2_single_coset_bound`!
      have hperA1 : ∀ a₁ ∈ Afin.filter (isGoodA1 B),
          |∑ w ∈ Wfin, summand (fibreRep' d_c' B a₁ + fourPowComp w)| ≤
            ((D_c : ℝ) + 1) * (betaTwo (601 / 100)) ^ D_c * q ^ ((D_c : ℝ) - (D' : ℝ) / 2 + 1 / 2) := by
        intro a₁ ha₁
        obtain ⟨ha₁m, ha₁g⟩ := Finset.mem_filter.mp ha₁
        have ha₁_mem : a₁ ∈ A1set' F d_c' := (A1set'_finite (F := F) d_c').mem_toFinset.mp ha₁m
        have hR_mon : (R_c_fn B).Monic := powPart_monic _
        have hW_eq : Wfin = (finite_degree_lt (F := F) D_c).toFinset := rfl
        rw [hW_eq, sum_degree_lt_eq_coset_sum' hR_mon hsum_D]
        set Cosets := (finite_degree_lt (F := F) (R_c_fn B).natDegree).toFinset ×ˢ
          (finite_degree_lt (F := F) (e_inf_fn B)).toFinset
        have hCos_card : (Cosets.card : ℝ) = q ^ ((R_c_fn B).natDegree + e_inf_fn B) := by
          rw [Finset.card_product, Nat.cast_mul, pow_add, ← hq_eq]
          have h1 : ((finite_degree_lt (F := F) (R_c_fn B).natDegree).toFinset.card : ℝ) =
              (Nat.card F : ℝ) ^ (R_c_fn B).natDegree := by
            exact_mod_cast (by rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_degree_lt])
          have h2 : ((finite_degree_lt (F := F) (e_inf_fn B)).toFinset.card : ℝ) =
              (Nat.card F : ℝ) ^ (e_inf_fn B) := by
            exact_mod_cast (by rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_degree_lt])
          rw [h1, h2]
        have hperCos : ∀ p ∈ Cosets,
            |∑ v ∈ (finite_degree_lt (F := F) D').toFinset,
              summand (fibreRep' d_c' B a₁ + fourPowComp (cosetBase' (R_c_fn B) D' p + R_c_fn B * v))| ≤
            ((D_c : ℝ) + 1) * (betaTwo (601 / 100)) ^ D_c * q ^ (((D' : ℝ) + 1) / 2) := by
          intro p hp
          obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
          have hw0 : (cosetBase' (R_c_fn B) D' p).degree < (D_c : ℕ) :=
            degree_cosetBase'_lt hR_mon hsum_D
              ((finite_degree_lt (F := F) _).mem_toFinset.mp hp1)
              ((finite_degree_lt (F := F) _).mem_toFinset.mp hp2)
          obtain ⟨K, hK_le, hcos⟩ := sum2_single_coset_bound ha0 hAS hd_a' (by omega) ha' ha'_sqf hg hg_sqf
            hcop_ag hB_mem ha₁_mem hBne hD'_pos hsum_D hw0 ha₁g
          have hKD_le : (K : ℝ) / (D_c : ℝ) ≤ 601 / 100 :=
            (div_le_div_of_nonneg_right (by exact_mod_cast hK_le) (by positivity)).trans hratio
          have hbinom : ∑ j ∈ Finset.range (D' + 1), (2 : ℝ) ^ j * (Nat.choose K j : ℝ) ≤
              ((D_c : ℝ) + 1) * (betaTwo (601 / 100)) ^ D_c := by
            calc ∑ j ∈ Finset.range (D' + 1), (2 : ℝ) ^ j * (Nat.choose K j : ℝ)
                ≤ ∑ j ∈ Finset.range (D_c + 1), (2 : ℝ) ^ j * (Nat.choose K j : ℝ) :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ ↦ by positivity)
              _ ≤ ((D_c : ℝ) + 1) * (betaTwo (601 / 100)) ^ D_c :=
                  sum_two_pow_mul_choose_le_betaTwo_of_le hDc_pos (by norm_num) hKD_le
          exact hcos.trans (mul_le_mul_of_nonneg_right hbinom (Real.rpow_nonneg hqpos.le _))
        calc |∑ p ∈ Cosets, ∑ v ∈ (finite_degree_lt (F := F) D').toFinset,
              summand (fibreRep' d_c' B a₁ + fourPowComp (cosetBase' (R_c_fn B) D' p + R_c_fn B * v))|
            ≤ ∑ p ∈ Cosets, |∑ v ∈ (finite_degree_lt (F := F) D').toFinset,
                summand (fibreRep' d_c' B a₁ + fourPowComp (cosetBase' (R_c_fn B) D' p + R_c_fn B * v))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _p ∈ Cosets, ((D_c : ℝ) + 1) * (betaTwo (601 / 100)) ^ D_c * q ^ (((D' : ℝ) + 1) / 2) :=
              Finset.sum_le_sum hperCos
          _ = q ^ ((R_c_fn B).natDegree + e_inf_fn B) *
                (((D_c : ℝ) + 1) * (betaTwo (601 / 100)) ^ D_c * q ^ (((D' : ℝ) + 1) / 2)) := by
              rw [Finset.sum_const, nsmul_eq_mul, hCos_card]
          _ = ((D_c : ℝ) + 1) * (betaTwo (601 / 100)) ^ D_c * q ^ ((D_c : ℝ) - (D' : ℝ) / 2 + 1 / 2) := by
              rw [← Real.rpow_natCast q ((R_c_fn B).natDegree + e_inf_fn B)]
              have hmul : q ^ (((R_c_fn B).natDegree + e_inf_fn B : ℕ) : ℝ) *
                  (((D_c : ℝ) + 1) * (betaTwo (601 / 100)) ^ D_c * q ^ (((D' : ℝ) + 1) / 2)) =
                  ((D_c : ℝ) + 1) * (betaTwo (601 / 100)) ^ D_c *
                  (q ^ (((R_c_fn B).natDegree + e_inf_fn B : ℕ) : ℝ) * q ^ (((D' : ℝ) + 1) / 2)) := by ring
              rw [hmul, ← Real.rpow_add hqpos]
              congr 2
              have hsumR : (((R_c_fn B).natDegree + e_inf_fn B : ℕ) : ℝ) + (D' : ℝ) = (D_c : ℝ) := by
                exact_mod_cast hsum_D
              linarith
      have hgood_card : ((Afin.filter (isGoodA1 B)).card : ℝ) ≤ q ^ D_v := by
        rw [← hAfin_card]; exact_mod_cast Finset.card_filter_le _ _
      calc |∑ a₁ ∈ Afin.filter (isGoodA1 B), ∑ w ∈ Wfin, summand (fibreRep' d_c' B a₁ + fourPowComp w)|
          ≤ ∑ a₁ ∈ Afin.filter (isGoodA1 B), |∑ w ∈ Wfin, summand (fibreRep' d_c' B a₁ + fourPowComp w)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _a₁ ∈ Afin.filter (isGoodA1 B),
              ((D_c : ℝ) + 1) * (betaTwo (601 / 100)) ^ D_c * q ^ ((D_c : ℝ) - (D' : ℝ) / 2 + 1 / 2) :=
            Finset.sum_le_sum hperA1
        _ = ((Afin.filter (isGoodA1 B)).card : ℝ) *
              (((D_c : ℝ) + 1) * (betaTwo (601 / 100)) ^ D_c * q ^ ((D_c : ℝ) - (D' : ℝ) / 2 + 1 / 2)) := by simp
        _ ≤ q ^ D_v * (((D_c : ℝ) + 1) * (betaTwo (601 / 100)) ^ D_c * q ^ ((D_c : ℝ) - (D' : ℝ) / 2 + 1 / 2)) :=
            mul_le_mul_of_nonneg_right hgood_card
              (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (betaTwo_pos (by norm_num)).le _))
                (Real.rpow_nonneg hqpos.le _))
        _ = q ^ D_v * ((D_c : ℝ) + 1) * (betaTwo (601 / 100)) ^ D_c * q ^ ((D_c : ℝ) - (D' : ℝ) / 2 + 1 / 2) := by
            ring
  -- 3. Sum `hperB_split` over `B ∈ Bmain`, stratifying the good term by `t = deficitPow d_B B < D_c`!
  have hBmain_le :
      ∑ B ∈ Bmain, |∑ a₁ ∈ Afin, ∑ w ∈ Wfin, summand (fibreRep' d_c' B a₁ + fourPowComp w)| ≤
        2 * (12 : ℝ) ^ D_v * q ^ ((d_c' : ℝ) - (D_v : ℝ)) +
        10 * q * ((D_c : ℝ) + 1) ^ 2 * (betaTwo (601 / 100)) ^ D_c * q ^ ((d_c' : ℝ) - (D_c : ℝ) / 2) := by
    calc ∑ B ∈ Bmain, |∑ a₁ ∈ Afin, ∑ w ∈ Wfin, summand (fibreRep' d_c' B a₁ + fourPowComp w)|
        ≤ ∑ B ∈ Bmain, (2 * (12 : ℝ) ^ D_v * q ^ D_c +
            q ^ D_v * ((D_c : ℝ) + 1) * (betaTwo (601 / 100)) ^ D_c *
              q ^ ((D_c : ℝ) - ((D_c - e_inf_fn B - (R_c_fn B).natDegree : ℕ) : ℝ) / 2 + 1 / 2)) :=
          Finset.sum_le_sum hperB_split
      _ = (∑ _B ∈ Bmain, 2 * (12 : ℝ) ^ D_v * q ^ D_c) +
          (∑ B ∈ Bmain, q ^ D_v * ((D_c : ℝ) + 1) * (betaTwo (601 / 100)) ^ D_c *
            q ^ ((D_c : ℝ) - ((D_c - e_inf_fn B - (R_c_fn B).natDegree : ℕ) : ℝ) / 2 + 1 / 2)) :=
          Finset.sum_add_distrib
      _ ≤ 2 * (12 : ℝ) ^ D_v * q ^ ((d_c' : ℝ) - (D_v : ℝ)) +
          10 * q * ((D_c : ℝ) + 1) ^ 2 * (betaTwo (601 / 100)) ^ D_c * q ^ ((d_c' : ℝ) - (D_c : ℝ) / 2) := by
        refine add_le_add ?_ ?_
        · -- Inactive term summed over `B ∈ Bmain` (`≤ q^{K_c}` choices):
          have hBm_card : (Bmain.card : ℝ) ≤ q ^ K_c := by
            rw [← hBfin_card]; exact_mod_cast Finset.card_filter_le _ _
          rw [Finset.sum_const, nsmul_eq_mul]
          calc (Bmain.card : ℝ) * (2 * (12 : ℝ) ^ D_v * q ^ D_c)
              ≤ q ^ K_c * (2 * (12 : ℝ) ^ D_v * q ^ D_c) := mul_le_mul_of_nonneg_right hBm_card (by positivity)
            _ = 2 * (12 : ℝ) ^ D_v * (q ^ K_c * q ^ D_c) := by ring
            _ = 2 * (12 : ℝ) ^ D_v * q ^ ((d_c' : ℝ) - (D_v : ℝ)) := by
                congr 1; rw [← Real.rpow_natCast q K_c, ← Real.rpow_natCast q D_c, ← Real.rpow_add hqpos]
                congr 1; have hKcR : (K_c : ℝ) + (D_v : ℝ) + (D_c : ℝ) = (d_c' : ℝ) := by exact_mod_cast hKc_sum
                linarith
        · -- Good term stratified by `t = deficitPow d_B B ∈ Finset.range D_c`!
          have hdef_lt : ∀ B ∈ Bmain, deficitPow d_B B < D_c := by
            intro B hB
            obtain ⟨hBm, hBne, hltD⟩ := Finset.mem_filter.mp hB
            have hB_mem : B ∈ Bset' F d_c' := (Bset'_finite (F := F) d_c').mem_toFinset.mp hBm
            simp only [deficitPow, hBne, ↓reduceIte]
            dsimp only [R_c_fn] at hltD
            by_cases he : Even d_c'
            · rcases he with ⟨m, hm⟩
              have h1 : e_inf_fn B = d_B - B.natDegree + 1 := by
                simp only [e_inf_fn, show Even d_c' from ⟨m, hm⟩, ↓reduceIte, d_B]; omega
              omega
            · have hB_m : B ∈ monicOfDegree F d_B := by simpa [Bset', he, d_B] using hB_mem
              have h1 : e_inf_fn B = 0 := by simp [e_inf_fn, he]
              rw [hB_m.2]; omega
          have hpart_t :
              (∑ B ∈ Bmain, q ^ D_v * ((D_c : ℝ) + 1) * (betaTwo (601 / 100)) ^ D_c *
                q ^ ((D_c : ℝ) - ((D_c - e_inf_fn B - (R_c_fn B).natDegree : ℕ) : ℝ) / 2 + 1 / 2)) =
              ∑ t ∈ Finset.range D_c,
                ∑ B ∈ Bmain.filter (fun B ↦ deficitPow d_B B = t),
                  q ^ D_v * ((D_c : ℝ) + 1) * (betaTwo (601 / 100)) ^ D_c *
                    q ^ ((D_c : ℝ) - ((D_c - e_inf_fn B - (R_c_fn B).natDegree : ℕ) : ℝ) / 2 + 1 / 2) := by
            symm
            exact Finset.sum_fiberwise_of_maps_to (fun B hB ↦ Finset.mem_range.mpr (hdef_lt B hB)) _
          rw [hpart_t]
          have hper_t : ∀ t ∈ Finset.range D_c,
              (∑ B ∈ Bmain.filter (fun B ↦ deficitPow d_B B = t),
                q ^ D_v * ((D_c : ℝ) + 1) * (betaTwo (601 / 100)) ^ D_c *
                  q ^ ((D_c : ℝ) - ((D_c - e_inf_fn B - (R_c_fn B).natDegree : ℕ) : ℝ) / 2 + 1 / 2)) ≤
              10 * q * ((D_c : ℝ) + 1) * (betaTwo (601 / 100)) ^ D_c * q ^ ((d_c' : ℝ) - (D_c : ℝ) / 2) := by
            intro t ht
            have ht_lt : t < D_c := Finset.mem_range.mp ht
            have hBt_card : ((Bmain.filter fun B ↦ deficitPow d_B B = t).card : ℝ) ≤
                10 * q ^ ((K_c : ℝ) - (t : ℝ) / 2) := by
              have hsub : Bmain.filter (fun B ↦ deficitPow d_B B = t) ⊆
                  Bfin.filter (fun B ↦ t ≤ deficitPow d_B B) := fun B hB ↦ by
                obtain ⟨hBm, hteq⟩ := Finset.mem_filter.mp hB
                exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hBm).1, le_of_eq hteq.symm⟩
              exact ((Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card hsub)).trans (hB_meas t)
            have hterm_t : ∀ B ∈ Bmain.filter (fun B ↦ deficitPow d_B B = t),
                q ^ D_v * ((D_c : ℝ) + 1) * (betaTwo (601 / 100)) ^ D_c *
                  q ^ ((D_c : ℝ) - ((D_c - e_inf_fn B - (R_c_fn B).natDegree : ℕ) : ℝ) / 2 + 1 / 2) ≤
                q ^ D_v * ((D_c : ℝ) + 1) * (betaTwo (601 / 100)) ^ D_c *
                  q ^ ((D_c : ℝ) / 2 + (t : ℝ) / 2 + 1) := by
              intro B hB
              obtain ⟨hBm_main, hteq⟩ := Finset.mem_filter.mp hB
              obtain ⟨hBm, hBne, hltD⟩ := Finset.mem_filter.mp hBm_main
              have hB_mem : B ∈ Bset' F d_c' := (Bset'_finite (F := F) d_c').mem_toFinset.mp hBm
              have hD'_ge : D_c - (t + 1) ≤ D_c - e_inf_fn B - (R_c_fn B).natDegree := by
                simp only [deficitPow, hBne, ↓reduceIte] at hteq
                dsimp only [R_c_fn] at hltD ⊢
                by_cases he : Even d_c'
                · rcases he with ⟨m, hm⟩
                  have h1 : e_inf_fn B = d_B - B.natDegree + 1 := by
                    simp only [e_inf_fn, show Even d_c' from ⟨m, hm⟩, ↓reduceIte, d_B]; omega
                  omega
                · have hB_m : B ∈ monicOfDegree F d_B := by simpa [Bset', he, d_B] using hB_mem
                  have h1 : e_inf_fn B = 0 := by simp [e_inf_fn, he]
                  rw [hB_m.2] at hteq; omega
              refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 ?_)
                (mul_nonneg (mul_nonneg (by positivity) (by positivity))
                  (pow_nonneg (betaTwo_pos (by norm_num)).le _))
              have h1R : ((D_c - (t + 1) : ℕ) : ℝ) ≤ ((D_c - e_inf_fn B - (R_c_fn B).natDegree : ℕ) : ℝ) := by
                exact_mod_cast hD'_ge
              have h2R : (D_c : ℝ) - ((t : ℝ) + 1) ≤ ((D_c - (t + 1) : ℕ) : ℝ) := by
                rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
              linarith
            calc ∑ B ∈ Bmain.filter (fun B ↦ deficitPow d_B B = t), _
                ≤ ∑ _B ∈ Bmain.filter (fun B ↦ deficitPow d_B B = t),
                    q ^ D_v * ((D_c : ℝ) + 1) * (betaTwo (601 / 100)) ^ D_c *
                      q ^ ((D_c : ℝ) / 2 + (t : ℝ) / 2 + 1) := Finset.sum_le_sum hterm_t
              _ = ((Bmain.filter fun B ↦ deficitPow d_B B = t).card : ℝ) *
                    (q ^ D_v * ((D_c : ℝ) + 1) * (betaTwo (601 / 100)) ^ D_c *
                      q ^ ((D_c : ℝ) / 2 + (t : ℝ) / 2 + 1)) := by simp
              _ ≤ (10 * q ^ ((K_c : ℝ) - (t : ℝ) / 2)) *
                    (q ^ D_v * ((D_c : ℝ) + 1) * (betaTwo (601 / 100)) ^ D_c *
                      q ^ ((D_c : ℝ) / 2 + (t : ℝ) / 2 + 1)) :=
                  mul_le_mul_of_nonneg_right hBt_card
                    (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
                      (pow_nonneg (betaTwo_pos (by norm_num)).le _)) (Real.rpow_nonneg hqpos.le _))
              _ = 10 * q * ((D_c : ℝ) + 1) * (betaTwo (601 / 100)) ^ D_c * q ^ ((d_c' : ℝ) - (D_c : ℝ) / 2) := by
                  have hrearr : (10 * q ^ ((K_c : ℝ) - (t : ℝ) / 2)) *
                        (q ^ D_v * ((D_c : ℝ) + 1) * (betaTwo (601 / 100)) ^ D_c *
                          q ^ ((D_c : ℝ) / 2 + (t : ℝ) / 2 + 1)) =
                      10 * ((D_c : ℝ) + 1) * (betaTwo (601 / 100)) ^ D_c *
                        (q ^ ((K_c : ℝ) - (t : ℝ) / 2) * q ^ (D_v : ℝ) * q ^ ((D_c : ℝ) / 2 + (t : ℝ) / 2 + 1)) := by
                    rw [Real.rpow_natCast]; ring
                  rw [hrearr, ← Real.rpow_add hqpos, ← Real.rpow_add hqpos]
                  have hexp : ((K_c : ℝ) - (t : ℝ) / 2) + (D_v : ℝ) + ((D_c : ℝ) / 2 + (t : ℝ) / 2 + 1) =
                      1 + ((d_c' : ℝ) - (D_c : ℝ) / 2) := by
                    have hKcR : (K_c : ℝ) + (D_v : ℝ) + (D_c : ℝ) = (d_c' : ℝ) := by exact_mod_cast hKc_sum
                    linarith
                  rw [hexp, Real.rpow_add hqpos, Real.rpow_one]; ring
          calc ∑ t ∈ Finset.range D_c, _
              ≤ ∑ _t ∈ Finset.range D_c,
                  10 * q * ((D_c : ℝ) + 1) * (betaTwo (601 / 100)) ^ D_c * q ^ ((d_c' : ℝ) - (D_c : ℝ) / 2) :=
                Finset.sum_le_sum hper_t
            _ = (D_c : ℝ) * (10 * q * ((D_c : ℝ) + 1) * (betaTwo (601 / 100)) ^ D_c *
                  q ^ ((d_c' : ℝ) - (D_c : ℝ) / 2)) := by simp
            _ ≤ ((D_c : ℝ) + 1) * (10 * q * ((D_c : ℝ) + 1) * (betaTwo (601 / 100)) ^ D_c *
                  q ^ ((d_c' : ℝ) - (D_c : ℝ) / 2)) :=
                mul_le_mul_of_nonneg_right (by linarith)
                  (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
                    (pow_nonneg (betaTwo_pos (by norm_num)).le _)) (Real.rpow_nonneg hqpos.le _))
            _ = 10 * q * ((D_c : ℝ) + 1) ^ 2 * (betaTwo (601 / 100)) ^ D_c *
                  q ^ ((d_c' : ℝ) - (D_c : ℝ) / 2) := by ring
  calc |∑ B ∈ Bfin, ∑ a₁ ∈ Afin, ∑ w ∈ Wfin, summand (fibreRep' d_c' B a₁ + fourPowComp w)|
      ≤ 10 * q * q ^ ((d_c' : ℝ) - (D_c : ℝ) / 2) +
        (2 * (12 : ℝ) ^ D_v * q ^ ((d_c' : ℝ) - (D_v : ℝ)) +
         10 * q * ((D_c : ℝ) + 1) ^ 2 * (betaTwo (601 / 100)) ^ D_c * q ^ ((d_c' : ℝ) - (D_c : ℝ) / 2)) :=
        hsplit_B.trans (add_le_add hBtail_le hBmain_le)
    _ = (10 * q * ((D_c : ℝ) + 1) ^ 2 * (betaTwo (601 / 100)) ^ D_c + 10 * q) *
          q ^ ((d_c' : ℝ) - (D_c : ℝ) / 2) +
        2 * (12 : ℝ) ^ D_v * q ^ ((d_c' : ℝ) - (D_v : ℝ)) := by ring

/-- Exact factorization of `rawQuadSum` by `g = normalize (gcd a c) ∈ (monicDivisors h).filter Squarefree`. -/
private lemma rawQuadSum_eq_sum_gcd_a'_c' {F : Type*} [Field F] [Finite F] [CharP F 2]
    {h : F[X]} (hh : h ≠ 0) {n d_b d_d : ℕ} (hh_deg : h.degree < (n : WithBot ℕ))
    (hdb_le : d_b + h.natDegree ≤ n) (hdd_le : d_d + h.natDegree ≤ n) :
    rawQuadSum F h n d_b d_d =
      ∑ g ∈ (monicDivisors h).filter Squarefree,
        ∑ a' ∈ (monicOfDegree_finite (F := F) (n - d_b - g.natDegree)).toFinset.filter
            (fun a' ↦ Squarefree a' ∧ IsCoprime a' g),
          moebius a' *
            ∑ c' ∈ (monicOfDegree_finite (F := F) (n - d_d - g.natDegree)).toFinset.filter
                (fun c' ↦ IsCoprime c' (a' * g)),
              moebius c' *
                (((monicOfDegree_finite (F := F) d_d).toFinset.filter
                    (fun d ↦ a' ∣ c' * d + h / g)).card : ℤ) := by
  let S_sqf := (rawQuads_finite F h n d_b d_d).toFinset.filter (fun q ↦ Squarefree q.1 ∧ Squarefree q.2.2.1)
  have hLHS : rawQuadSum F h n d_b d_d = ∑ q ∈ S_sqf, moebius q.1 * moebius q.2.2.1 := by
    unfold rawQuadSum
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun q ↦ Squarefree q.1 ∧ Squarefree q.2.2.1)]
    have h0 : ∑ q ∈ (rawQuads_finite F h n d_b d_d).toFinset.filter
        (fun q ↦ ¬ (Squarefree q.1 ∧ Squarefree q.2.2.1)), moebius q.1 * moebius q.2.2.1 = 0 := by
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      have hnot := (Finset.mem_filter.mp hq).2
      by_cases h1 : Squarefree q.1
      · have h2 : ¬ Squarefree q.2.2.1 := fun h2 ↦ hnot ⟨h1, h2⟩
        rw [moebius_of_not_squarefree h2, mul_zero]
      · rw [moebius_of_not_squarefree h1, zero_mul]
    rw [h0, add_zero]
  let Gfin := (monicDivisors h).filter Squarefree
  let Afin (g : F[X]) := (monicOfDegree_finite (F := F) (n - d_b - g.natDegree)).toFinset.filter
    (fun a' ↦ Squarefree a' ∧ IsCoprime a' g)
  let Cfin_all (g a' : F[X]) := (monicOfDegree_finite (F := F) (n - d_d - g.natDegree)).toFinset.filter
    (fun c' ↦ IsCoprime c' (a' * g))
  let Cfin (g a' : F[X]) := (Cfin_all g a').filter Squarefree
  let Dfin (g a' c' : F[X]) := (monicOfDegree_finite (F := F) d_d).toFinset.filter
    (fun d ↦ a' ∣ c' * d + h / g)
  let RHS_idx := ((Gfin.sigma Afin).sigma (fun ga ↦ Cfin ga.1 ga.2)).sigma
    (fun gac ↦ Dfin gac.1.1 gac.1.2 gac.2)
  have hRHS_sqf :
      (∑ g ∈ Gfin, ∑ a' ∈ Afin g, moebius a' * ∑ c' ∈ Cfin_all g a', moebius c' * ((Dfin g a' c').card : ℤ)) =
      ∑ g ∈ Gfin, ∑ a' ∈ Afin g, moebius a' * ∑ c' ∈ Cfin g a', moebius c' * ((Dfin g a' c').card : ℤ) := by
    refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun a' _ ↦ ?_
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not (Cfin_all g a') Squarefree]
    have h0 : ∑ c' ∈ (Cfin_all g a').filter (fun c' ↦ ¬ Squarefree c'),
        moebius c' * ((Dfin g a' c').card : ℤ) = 0 :=
      Finset.sum_eq_zero fun c' hc' ↦ by
        rw [moebius_of_not_squarefree (Finset.mem_filter.mp hc').2, zero_mul]
    rw [h0, add_zero]
  have hRHS :
      (∑ g ∈ Gfin, ∑ a' ∈ Afin g, moebius a' * ∑ c' ∈ Cfin g a', moebius c' * ((Dfin g a' c').card : ℤ)) =
      ∑ y ∈ RHS_idx, moebius y.1.1.2 * moebius y.1.2 := by
    rw [Finset.sum_sigma, Finset.sum_sigma, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    refine Finset.sum_congr rfl fun a' _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c' _ ↦ ?_
    dsimp only
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm ((Dfin g a' c').card : ℤ), mul_assoc]
  rw [hLHS, hRHS_sqf, hRHS]
  refine Finset.sum_nbij
    (fun q ↦ let g := normalize (EuclideanDomain.gcd q.1 q.2.2.1)
      ⟨⟨⟨g, q.1 / g⟩, q.2.2.1 / g⟩, q.2.2.2⟩)
    ?_ ?_ ?_ ?_
  · rintro ⟨a, b, c, d⟩ hq
    obtain ⟨hqm, ha_sqf, hc_sqf⟩ := Finset.mem_filter.mp hq
    obtain ⟨ha, hb, hc, hd, heq⟩ := (rawQuads_finite F h n d_b d_d).mem_toFinset.mp hqm
    set g := normalize (EuclideanDomain.gcd a c)
    have hgc_ne : EuclideanDomain.gcd a c ≠ 0 :=
      fun h0 ↦ ha.1.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
    have hg_mon : g.Monic := Polynomial.monic_normalize hgc_ne
    have hg_dvd_a : g ∣ a := (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_left _ _)
    have hg_dvd_c : g ∣ c := (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_right _ _)
    have hg_dvd_h : g ∣ h := by
      have h1 : g ∣ c * d - a * b := dvd_sub (dvd_mul_of_dvd_left hg_dvd_c d) (dvd_mul_of_dvd_left hg_dvd_a b)
      have h2 : c * d - a * b = h := by rw [← heq]; ring
      rwa [h2] at h1
    have hg_sqf : Squarefree g := ha_sqf.squarefree_of_dvd hg_dvd_a
    set a' := a / g; set c' := c / g; set h' := h / g
    have ha_eq : g * a' = a := EuclideanDomain.mul_div_cancel' hg_mon.ne_zero hg_dvd_a
    have hc_eq : g * c' = c := EuclideanDomain.mul_div_cancel' hg_mon.ne_zero hg_dvd_c
    have hh_eq : g * h' = h := EuclideanDomain.mul_div_cancel' hg_mon.ne_zero hg_dvd_h
    have ha'_mon : a'.Monic := monic_div_of_dvd ha.1 hg_mon hg_dvd_a
    have hc'_mon : c'.Monic := monic_div_of_dvd hc.1 hg_mon hg_dvd_c
    have ha'_deg : a'.natDegree = n - d_b - g.natDegree := by
      rw [natDegree_div_of_dvd ha.1.ne_zero hg_mon.ne_zero hg_dvd_a, ha.2]
    have hc'_deg : c'.natDegree = n - d_d - g.natDegree := by
      rw [natDegree_div_of_dvd hc.1.ne_zero hg_mon.ne_zero hg_dvd_c, hc.2]
    have ha'_sqf : Squarefree a' := ha_sqf.squarefree_of_dvd ⟨g, by rw [mul_comm, ha_eq]⟩
    have hc'_sqf : Squarefree c' := hc_sqf.squarefree_of_dvd ⟨g, by rw [mul_comm, hc_eq]⟩
    have hcop_a'g : IsCoprime a' g := by
      have hsq : Squarefree (g * a') := ha_eq.symm ▸ ha_sqf
      set u := EuclideanDomain.gcd a' g
      obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp
        (hsq u (mul_dvd_mul (EuclideanDomain.gcd_dvd_right a' g) (EuclideanDomain.gcd_dvd_left a' g)))
      exact ⟨EuclideanDomain.gcdA a' g * v, EuclideanDomain.gcdB a' g * v, by
        linear_combination v * (EuclideanDomain.gcd_eq_gcd_ab a' g).symm + hv⟩
    have hcop_c'g : IsCoprime c' g := by
      have hsq : Squarefree (g * c') := hc_eq.symm ▸ hc_sqf
      set u := EuclideanDomain.gcd c' g
      obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp
        (hsq u (mul_dvd_mul (EuclideanDomain.gcd_dvd_right c' g) (EuclideanDomain.gcd_dvd_left c' g)))
      exact ⟨EuclideanDomain.gcdA c' g * v, EuclideanDomain.gcdB c' g * v, by
        linear_combination v * (EuclideanDomain.gcd_eq_gcd_ab c' g).symm + hv⟩
    have hcop_c'a' : IsCoprime c' a' := by
      set u := EuclideanDomain.gcd c' a'
      have hgu_dvd : g * u ∣ g :=
        (EuclideanDomain.dvd_gcd (ha_eq ▸ mul_dvd_mul_left g (EuclideanDomain.gcd_dvd_right c' a'))
          (hc_eq ▸ mul_dvd_mul_left g (EuclideanDomain.gcd_dvd_left c' a'))).trans
          (normalize_associated _).symm.dvd
      obtain ⟨v, hv⟩ := hgu_dvd
      have huv : u * v = 1 := mul_left_cancel₀ hg_mon.ne_zero (by rw [mul_one, ← mul_assoc, ← hv])
      exact ⟨EuclideanDomain.gcdA c' a' * v, EuclideanDomain.gcdB c' a' * v, by
        linear_combination v * (EuclideanDomain.gcd_eq_gcd_ab c' a').symm + huv⟩
    have hdvd_eq : a' ∣ c' * d + h' := by
      refine ⟨b, ?_⟩
      apply mul_left_cancel₀ hg_mon.ne_zero
      have h1 : g * (c' * d + h') = c * d + h := by rw [mul_add, ← mul_assoc, hc_eq, hh_eq]
      have h2 : g * (a' * b) = a * b := by rw [← mul_assoc, ha_eq]
      rw [h1, h2, ← heq, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    simp only [RHS_idx, Gfin, Afin, Cfin, Cfin_all, Dfin, Finset.mem_sigma, Finset.mem_filter,
      Set.Finite.mem_toFinset]
    exact ⟨⟨⟨⟨(mem_monicDivisors hh).mpr ⟨hg_mon, hg_dvd_h⟩, hg_sqf⟩,
      ⟨ha'_mon, ha'_deg⟩, ha'_sqf, hcop_a'g⟩,
      ⟨⟨hc'_mon, hc'_deg⟩, hcop_c'a'.mul_right hcop_c'g⟩, hc'_sqf⟩, hd, hdvd_eq⟩
  · rintro ⟨a₁, b₁, c₁, d₁⟩ h₁ ⟨a₂, b₂, c₂, d₂⟩ h₂ heq
    simp only [Finset.mem_coe, S_sqf, Finset.mem_filter, Set.Finite.mem_toFinset] at h₁ h₂
    set g₁ := normalize (EuclideanDomain.gcd a₁ c₁)
    set g₂ := normalize (EuclideanDomain.gcd a₂ c₂)
    have hg₁_ne : g₁ ≠ 0 := (Polynomial.monic_normalize
      (fun h0 ↦ h₁.1.1.1.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).1)).ne_zero
    have hg₂_ne : g₂ ≠ 0 := (Polynomial.monic_normalize
      (fun h0 ↦ h₂.1.1.1.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).1)).ne_zero
    have h12_1 : (⟨⟨g₁, a₁ / g₁⟩, c₁ / g₁⟩ : Σ _ : (Σ _ : F[X], F[X]), F[X]) =
        ⟨⟨g₂, a₂ / g₂⟩, c₂ / g₂⟩ := by
      exact (Sigma.mk.inj_iff.mp heq).1
    have hd_eq : d₁ = d₂ := by
      have h := (Sigma.mk.inj_iff.mp heq).2; exact eq_of_heq h
    have hc'_eq : c₁ / g₁ = c₂ / g₂ := by
      have h := (Sigma.mk.inj_iff.mp h12_1).2; exact eq_of_heq h
    have hga_eq : (⟨g₁, a₁ / g₁⟩ : Σ _ : F[X], F[X]) = ⟨g₂, a₂ / g₂⟩ := (Sigma.mk.inj_iff.mp h12_1).1
    have hg_eq : g₁ = g₂ := (Sigma.mk.inj_iff.mp hga_eq).1
    have ha'_eq : a₁ / g₁ = a₂ / g₂ := eq_of_heq (Sigma.mk.inj_iff.mp hga_eq).2
    have ha_eq : a₁ = a₂ := by
      rw [← EuclideanDomain.mul_div_cancel' hg₁_ne ((normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_left _ _)),
        ← EuclideanDomain.mul_div_cancel' hg₂_ne ((normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_left _ _)),
        ha'_eq, hg_eq]
    have hc_eq : c₁ = c₂ := by
      rw [← EuclideanDomain.mul_div_cancel' hg₁_ne ((normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_right _ _)),
        ← EuclideanDomain.mul_div_cancel' hg₂_ne ((normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_right _ _)),
        hc'_eq, hg_eq]
    have hb_eq : b₁ = b₂ := by
      apply mul_left_cancel₀ h₁.1.1.1.ne_zero
      have h1 := h₁.1.2.2.2.2; have h2 := h₂.1.2.2.2.2
      dsimp only at h1 h2 ⊢
      rw [ha_eq, hc_eq, hd_eq] at h1
      have : a₂ * b₁ + h = a₂ * b₂ + h := h1.trans h2.symm
      rw [ha_eq]; exact add_right_cancel this
    subst ha_eq hb_eq hc_eq hd_eq; rfl
  · rintro ⟨⟨⟨g, a'⟩, c'⟩, d⟩ hy
    simp only [Finset.mem_coe, RHS_idx, Gfin, Afin, Cfin, Cfin_all, Dfin, Finset.mem_sigma, Finset.mem_filter,
      Set.Finite.mem_toFinset] at hy
    obtain ⟨⟨⟨⟨hg_div, hg_sqf⟩, ha', ha'_sqf, hcop_a'g⟩, ⟨hc', hcop_c'ag⟩, hc'_sqf⟩, hd, hdvd⟩ := hy
    obtain ⟨hg_mon, hg_dvd_h⟩ := (mem_monicDivisors hh).mp hg_div
    have hg_deg : g.natDegree ≤ h.natDegree := Polynomial.natDegree_le_of_dvd hg_dvd_h hh
    have hcop_c'a' : IsCoprime c' a' := (IsCoprime.mul_right_iff.mp hcop_c'ag).1
    have hcop_c'g : IsCoprime c' g := (IsCoprime.mul_right_iff.mp hcop_c'ag).2
    set h' := h / g
    have hh_eq : g * h' = h := EuclideanDomain.mul_div_cancel' hg_mon.ne_zero hg_dvd_h
    have hcd_mem : c' * d ∈ monicOfDegree F (n - g.natDegree) := by
      refine ⟨hc'.1.mul hd.1, ?_⟩
      rw [Polynomial.natDegree_mul hc'.1.ne_zero hd.1.ne_zero, hc'.2, hd.2]; omega
    have hh'_lt : h'.degree < (c' * d).degree := by
      have hdeg_cd : (c' * d).degree = ((n - g.natDegree : ℕ) : WithBot ℕ) := by
        rw [Polynomial.degree_eq_natDegree hcd_mem.1.ne_zero, hcd_mem.2]
      rw [hdeg_cd]
      have hh'_ne : h' ≠ 0 := fun h0 ↦ hh (by rw [← hh_eq, h0, mul_zero])
      rw [Polynomial.degree_eq_natDegree hh'_ne, Nat.cast_lt]
      have hh_nat : h.natDegree < n := by rwa [Polynomial.degree_eq_natDegree hh, Nat.cast_lt] at hh_deg
      rw [natDegree_div_of_dvd hh hg_mon.ne_zero hg_dvd_h]; omega
    have hcdh'_mem : c' * d + h' ∈ monicOfDegree F (n - g.natDegree) := by
      refine ⟨hcd_mem.1.add_of_left hh'_lt, ?_⟩
      rw [Polynomial.natDegree_add_eq_left_of_degree_lt hh'_lt, hcd_mem.2]
    set b := (c' * d + h') / a'
    have hb_mem : b ∈ monicOfDegree F d_b := by
      refine ⟨monic_div_of_dvd hcdh'_mem.1 ha'.1 hdvd, ?_⟩
      rw [natDegree_div_of_dvd hcdh'_mem.1.ne_zero ha'.1.ne_zero hdvd, hcdh'_mem.2, ha'.2]; omega
    have ha_mem : g * a' ∈ monicOfDegree F (n - d_b) := by
      refine ⟨hg_mon.mul ha'.1, ?_⟩
      rw [Polynomial.natDegree_mul hg_mon.ne_zero ha'.1.ne_zero, ha'.2]; omega
    have hc_mem : g * c' ∈ monicOfDegree F (n - d_d) := by
      refine ⟨hg_mon.mul hc'.1, ?_⟩
      rw [Polynomial.natDegree_mul hg_mon.ne_zero hc'.1.ne_zero, hc'.2]; omega
    have hga'_sqf : Squarefree (g * a') :=
      squarefree_mul_iff.mpr ⟨hcop_a'g.symm.isRelPrime, hg_sqf, ha'_sqf⟩
    have hgc'_sqf : Squarefree (g * c') :=
      squarefree_mul_iff.mpr ⟨hcop_c'g.symm.isRelPrime, hg_sqf, hc'_sqf⟩
    have heq_quad : (g * a') * b + h = (g * c') * d := by
      have ha'b : a' * b = c' * d + h' := EuclideanDomain.mul_div_cancel' ha'.1.ne_zero hdvd
      calc (g * a') * b + h = g * (a' * b) + g * h' := by rw [mul_assoc, hh_eq]
        _ = g * (c' * d + h') + g * h' := by rw [ha'b]
        _ = (g * c') * d + (g * h' + g * h') := by ring
        _ = (g * c') * d := by rw [CharTwo.add_self_eq_zero, add_zero]
    have hgcd_eq : normalize (EuclideanDomain.gcd (g * a') (g * c')) = g := by
      have hgcd_ne : EuclideanDomain.gcd (g * a') (g * c') ≠ 0 :=
        fun h0 ↦ ha_mem.1.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
      refine Polynomial.eq_of_monic_of_associated (Polynomial.monic_normalize hgcd_ne) hg_mon ?_
      refine (normalize_associated _).trans (associated_of_dvd_dvd ?_ ?_)
      · obtain ⟨u, v, huv⟩ := hcop_c'a'
        have hd1 : EuclideanDomain.gcd (g * a') (g * c') ∣ u * (g * c') + v * (g * a') :=
          dvd_add (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right _ _) u)
            (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left _ _) v)
        have heq1 : u * (g * c') + v * (g * a') = g * (u * c' + v * a') := by ring
        rwa [heq1, huv, mul_one] at hd1
      · exact EuclideanDomain.dvd_gcd (dvd_mul_right g a') (dvd_mul_right g c')
    refine ⟨(g * a', b, g * c', d), ?_, ?_⟩
    · simp only [Finset.mem_coe, S_sqf, Finset.mem_filter, Set.Finite.mem_toFinset]
      exact ⟨⟨ha_mem, hb_mem, hc_mem, hd, heq_quad⟩, hga'_sqf, hgc'_sqf⟩
    · simp only [hgcd_eq, mul_div_cancel_left₀ _ hg_mon.ne_zero]
  · rintro ⟨a, b, c, d⟩ hq
    obtain ⟨hqm, ha_sqf, hc_sqf⟩ := Finset.mem_filter.mp hq
    obtain ⟨ha, _, hc, _, _⟩ := (rawQuads_finite F h n d_b d_d).mem_toFinset.mp hqm
    set g := normalize (EuclideanDomain.gcd a c)
    have hgc_ne : EuclideanDomain.gcd a c ≠ 0 :=
      fun h0 ↦ ha.1.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
    have hg_mon : g.Monic := Polynomial.monic_normalize hgc_ne
    have hg_dvd_a : g ∣ a := (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_left _ _)
    have hg_dvd_c : g ∣ c := (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_right _ _)
    have hg_sqf : Squarefree g := ha_sqf.squarefree_of_dvd hg_dvd_a
    have ha_eq : g * (a / g) = a := EuclideanDomain.mul_div_cancel' hg_mon.ne_zero hg_dvd_a
    have hc_eq : g * (c / g) = c := EuclideanDomain.mul_div_cancel' hg_mon.ne_zero hg_dvd_c
    have hrel_a : IsRelPrime g (a / g) := (squarefree_mul_iff.mp (ha_eq.symm ▸ ha_sqf)).1
    have hrel_c : IsRelPrime g (c / g) := (squarefree_mul_iff.mp (hc_eq.symm ▸ hc_sqf)).1
    have hmg_sq : moebius g * moebius g = 1 := by
      rcases moebius_eq_one_or_neg_one_of_squarefree hg_mon hg_sqf with h1 | h1 <;> rw [h1] <;> norm_num
    change moebius a * moebius c = moebius (a / g) * moebius (c / g)
    calc moebius a * moebius c
        = moebius (g * (a / g)) * moebius (g * (c / g)) := by rw [ha_eq, hc_eq]
      _ = (moebius g * moebius (a / g)) * (moebius g * moebius (c / g)) := by
          rw [hrel_a.moebius_mul, hrel_c.moebius_mul]
      _ = (moebius g * moebius g) * (moebius (a / g) * moebius (c / g)) := by ring
      _ = moebius (a / g) * moebius (c / g) := by rw [hmg_sq, one_mul]

/-- Exact divisibility equivalence `a' ∣ c' * d + h' ↔ a' ∣ d + (h' * polyInvMod a' c') %ₘ a'`
when `IsCoprime c' a'` in char 2. -/
private lemma dvd_mul_add_iff_dvd_add_mod {F : Type*} [Field F] [CharP F 2]
    {a' c' h' d : F[X]} (_ha' : a'.Monic) (hcop : IsCoprime c' a') :
    a' ∣ c' * d + h' ↔ a' ∣ d + (h' * polyInvMod a' c') %ₘ a' := by
  set inv := polyInvMod a' c'
  set d₀ := (h' * inv) %ₘ a'
  have hinv_dvd : a' ∣ c' * inv + 1 := by
    obtain ⟨q, hq⟩ := polyInvMod_spec hcop.symm
    exact ⟨q, by rw [← CharTwo.sub_eq_add]; exact hq⟩
  have hd₀_dvd : a' ∣ d₀ + h' * inv := by
    refine ⟨(h' * inv) /ₘ a', ?_⟩
    have hdiv := Polynomial.modByMonic_add_div (h' * inv) a'
    calc d₀ + h' * inv = d₀ + (d₀ + a' * ((h' * inv) /ₘ a')) := by rw [hdiv]
      _ = (d₀ + d₀) + a' * ((h' * inv) /ₘ a') := by ring
      _ = a' * ((h' * inv) /ₘ a') := by rw [CharTwo.add_self_eq_zero, zero_add]
  constructor
  · intro h
    have h1 : a' ∣ inv * (c' * d + h') := dvd_mul_of_dvd_right h inv
    have h2 : a' ∣ (c' * inv + 1) * d := dvd_mul_of_dvd_left hinv_dvd d
    have h3 : a' ∣ (inv * (c' * d + h') + (c' * inv + 1) * d) + (d₀ + h' * inv) :=
      dvd_add (dvd_add h1 h2) hd₀_dvd
    have heq : (inv * (c' * d + h') + (c' * inv + 1) * d) + (d₀ + h' * inv) = d + d₀ := by
      calc (inv * (c' * d + h') + (c' * inv + 1) * d) + (d₀ + h' * inv)
          = (c' * inv * d + c' * inv * d) + (h' * inv + h' * inv) + (d + d₀) := by ring
        _ = d + d₀ := by rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, zero_add, zero_add]
    rwa [heq] at h3
  · intro h
    have h1 : a' ∣ c' * (d + d₀) := dvd_mul_of_dvd_right h c'
    have h2 : a' ∣ c' * (d₀ + h' * inv) := dvd_mul_of_dvd_right hd₀_dvd c'
    have h3 : a' ∣ h' * (c' * inv + 1) := dvd_mul_of_dvd_right hinv_dvd h'
    have h4 : a' ∣ (c' * (d + d₀) + c' * (d₀ + h' * inv)) + h' * (c' * inv + 1) :=
      dvd_add (dvd_add h1 h2) h3
    have heq : (c' * (d + d₀) + c' * (d₀ + h' * inv)) + h' * (c' * inv + 1) = c' * d + h' := by
      calc (c' * (d + d₀) + c' * (d₀ + h' * inv)) + h' * (c' * inv + 1)
          = (c' * d₀ + c' * d₀) + (c' * h' * inv + c' * h' * inv) + (c' * d + h') := by ring
        _ = c' * d + h' := by rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, zero_add, zero_add]
    rwa [heq] at h4

/-- Exact Fourier expansion for the count of `d ∈ monicOfDegree F d_d` with `a' ∣ c' * d + h'`
when `d_d < d_a'`. -/
private lemma sum2_card_Dfin_lt {a d_a' d_d : ℕ} (ha0 : a ≠ 0) (hdd_lt : d_d < d_a')
    {a' c' h' : (GaloisField 2 a)[X]}
    (ha' : a' ∈ monicOfDegree (GaloisField 2 a) d_a') (hcop : IsCoprime c' a') :
    let F := GaloisField 2 a
    ((2 ^ a : ℕ) : ℤ) ^ (d_a' - d_d) *
      (((monicOfDegree_finite (F := F) d_d).toFinset.filter (fun d ↦ a' ∣ c' * d + h')).card : ℤ) =
    ∑ r ∈ (finite_degree_lt (F := F) (d_a' - d_d)).toFinset,
      psi2 a (resMod a' (r * Polynomial.X ^ d_d)) *
      psi2 a (resMod a' (r * h' * polyInvMod a' c')) := by
  let F := GaloisField 2 a
  let : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = 2 ^ a := by rw [← Nat.card_eq_fintype_card, GaloisField.card 2 a ha0]
  set d₀ := (h' * polyInvMod a' c') %ₘ a'
  have hd₀_lt : d₀.degree < (d_a' : WithBot ℕ) := by
    have h := Polynomial.degree_modByMonic_lt (h' * polyInvMod a' c') ha'.1
    rwa [Polynomial.degree_eq_natDegree ha'.1.ne_zero, ha'.2] at h
  have hset_eq : (monicOfDegree_finite (F := F) d_d).toFinset.filter (fun d ↦ a' ∣ c' * d + h') =
      if d₀ ∈ monicOfDegree F d_d then {d₀} else ∅ := by
    ext d
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, dvd_mul_add_iff_dvd_add_mod ha'.1 hcop]
    constructor
    · rintro ⟨hd, hdvd⟩
      have hdeg_sum : (d + d₀).degree < a'.degree := by
        rw [Polynomial.degree_eq_natDegree ha'.1.ne_zero, ha'.2]
        refine lt_of_le_of_lt (Polynomial.degree_add_le d d₀) (max_lt ?_ hd₀_lt)
        rw [Polynomial.degree_eq_natDegree hd.1.ne_zero, hd.2]; exact_mod_cast hdd_lt
      have hsum0 : d + d₀ = 0 := Polynomial.eq_zero_of_dvd_of_degree_lt hdvd hdeg_sum
      have hd_eq : d = d₀ := by
        calc d = d + (d₀ + d₀) := by rw [CharTwo.add_self_eq_zero, add_zero]
          _ = (d + d₀) + d₀ := by ring
          _ = d₀ := by rw [hsum0, zero_add]
      subst hd_eq
      simp [hd]
    · intro hmem
      split_ifs at hmem with hd₀m
      · rw [Finset.mem_singleton.mp hmem]
        exact ⟨hd₀m, by rw [CharTwo.add_self_eq_zero]; exact dvd_zero _⟩
      · simp at hmem
  have hcard_eq : (((monicOfDegree_finite (F := F) d_d).toFinset.filter
      (fun d ↦ a' ∣ c' * d + h')).card : ℤ) =
      if (d₀ + Polynomial.X ^ d_d).degree < (d_d : WithBot ℕ) then 1 else 0 := by
    rw [hset_eq]
    have hiff : d₀ ∈ monicOfDegree F d_d ↔ (d₀ + Polynomial.X ^ d_d).degree < (d_d : WithBot ℕ) := by
      constructor
      · intro hd₀m
        have hlt := Polynomial.degree_sub_lt_left (p := d₀) (q := Polynomial.X ^ d_d)
          (by rw [Polynomial.degree_eq_natDegree hd₀m.1.ne_zero, hd₀m.2, Polynomial.degree_X_pow])
          hd₀m.1.ne_zero (by rw [hd₀m.1.leadingCoeff, (Polynomial.monic_X_pow d_d).leadingCoeff])
        rw [CharTwo.sub_eq_add, Polynomial.degree_eq_natDegree hd₀m.1.ne_zero, hd₀m.2] at hlt
        exact hlt
      · intro hlt
        have hX : (Polynomial.X ^ d_d : F[X]) ∈ monicOfDegree F d_d :=
          ⟨Polynomial.monic_X_pow d_d, Polynomial.natDegree_X_pow d_d⟩
        have hltX : (d₀ + Polynomial.X ^ d_d).degree < (Polynomial.X ^ d_d : F[X]).degree := by
          rwa [Polynomial.degree_X_pow]
        have heq : d₀ = Polynomial.X ^ d_d + (d₀ + Polynomial.X ^ d_d) := by
          rw [add_left_comm, CharTwo.add_self_eq_zero, add_zero]
        rw [heq]
        refine ⟨hX.1.add_of_left hltX, ?_⟩
        rw [Polynomial.natDegree_add_eq_left_of_degree_lt hltX, Polynomial.natDegree_X_pow]
    by_cases h1 : d₀ ∈ monicOfDegree F d_d
    · simp [h1, hiff.mp h1]
    · simp [h1, show ¬ (d₀ + Polynomial.X ^ d_d).degree < (d_d : WithBot ℕ) from fun h ↦ h1 (hiff.mpr h)]
  have hR_lt : (d₀ + Polynomial.X ^ d_d).degree < (d_a' : WithBot ℕ) := by
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt hd₀_lt ?_)
    rw [Polynomial.degree_X_pow]; exact_mod_cast hdd_lt
  have hfour := sum_psi2_resMod_degreeLT hcard ha' hdd_lt hR_lt
  dsimp only
  rw [hcard_eq]
  have hLHS_eq : ((2 ^ a : ℕ) : ℤ) ^ (d_a' - d_d) *
      (if (d₀ + Polynomial.X ^ d_d).degree < (d_d : WithBot ℕ) then (1 : ℤ) else 0) =
      if (d₀ + Polynomial.X ^ d_d).degree < (d_d : WithBot ℕ) then ((Fintype.card F ^ (d_a' - d_d) : ℕ) : ℤ) else 0 := by
    rw [hcard]; split_ifs <;> simp
  rw [hLHS_eq, ← hfour]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hres_eq : resMod a' (r * (d₀ + Polynomial.X ^ d_d)) =
      resMod a' (r * Polynomial.X ^ d_d) + resMod a' (r * h' * polyInvMod a' c') := by
    rw [mul_add, resMod_add, add_comm]
    congr 1
    have hdvd : a' ∣ r * h' * polyInvMod a' c' - r * d₀ := by
      have hdiv := Polynomial.modByMonic_add_div (h' * polyInvMod a' c') a'
      have h1 : a' ∣ h' * polyInvMod a' c' - d₀ :=
        ⟨(h' * polyInvMod a' c') /ₘ a', by linear_combination hdiv.symm⟩
      have h2 : r * h' * polyInvMod a' c' - r * d₀ = r * (h' * polyInvMod a' c' - d₀) := by ring
      rw [h2]; exact dvd_mul_of_dvd_right h1 r
    exact (resMod_congr ha'.1 hdvd).symm
  rw [hres_eq, psi2_add a _ _ (pow_two_pow_eq_self_of_card (GaloisField.card 2 a ha0) _)
    (pow_two_pow_eq_self_of_card (GaloisField.card 2 a ha0) _)]

/-- Exact lift count for `d ∈ monicOfDegree F d_d` with `a' ∣ c' * d + h'` when `d_a' ≤ d_d`. -/
private lemma sum2_card_Dfin_ge {a d_a' d_d : ℕ} (ha0 : a ≠ 0) (hle : d_a' ≤ d_d)
    {a' c' h' : (GaloisField 2 a)[X]}
    (ha' : a' ∈ monicOfDegree (GaloisField 2 a) d_a') (hcop : IsCoprime c' a') :
    let F := GaloisField 2 a
    ((monicOfDegree_finite (F := F) d_d).toFinset.filter (fun d ↦ a' ∣ c' * d + h')).card =
      (2 ^ a) ^ (d_d - d_a') := by
  let F := GaloisField 2 a
  set d₀ := (h' * polyInvMod a' c') %ₘ a'
  have hd₀_lt : d₀.degree < (d_a' : WithBot ℕ) := by
    have h := Polynomial.degree_modByMonic_lt (h' * polyInvMod a' c') ha'.1
    rwa [Polynomial.degree_eq_natDegree ha'.1.ne_zero, ha'.2] at h
  have hbij : ((monicOfDegree_finite (F := F) d_d).toFinset.filter (fun d ↦ a' ∣ c' * d + h')).card =
      (monicOfDegree_finite (F := F) (d_d - d_a')).toFinset.card := by
    symm
    refine Finset.card_bij (fun u _ ↦ d₀ + a' * u) ?_ ?_ ?_
    · intro u hu
      have hum : u ∈ monicOfDegree F (d_d - d_a') := (monicOfDegree_finite _).mem_toFinset.mp hu
      have hau : a' * u ∈ monicOfDegree F d_d := by
        refine ⟨ha'.1.mul hum.1, ?_⟩
        rw [Polynomial.natDegree_mul ha'.1.ne_zero hum.1.ne_zero, ha'.2, hum.2]; omega
      have hd₀_lt_au : d₀.degree < (a' * u).degree := by
        rw [Polynomial.degree_eq_natDegree hau.1.ne_zero, hau.2]
        exact lt_of_lt_of_le hd₀_lt (by exact_mod_cast hle)
      have hmem : d₀ + a' * u ∈ monicOfDegree F d_d := by
        refine ⟨hau.1.add_of_right hd₀_lt_au, ?_⟩
        rw [Polynomial.natDegree_add_eq_right_of_degree_lt hd₀_lt_au, hau.2]
      refine Finset.mem_filter.mpr ⟨(monicOfDegree_finite _).mem_toFinset.mpr hmem, ?_⟩
      rw [dvd_mul_add_iff_dvd_add_mod ha'.1 hcop]
      have : (d₀ + a' * u) + d₀ = a' * u := by rw [add_comm d₀, add_assoc, CharTwo.add_self_eq_zero, add_zero]
      rw [this]; exact dvd_mul_right a' u
    · intro u₁ _ u₂ _ heq
      exact mul_left_cancel₀ ha'.1.ne_zero (add_left_cancel heq)
    · intro d hd
      obtain ⟨hdm, hdvd⟩ := Finset.mem_filter.mp hd
      have hdm' : d ∈ monicOfDegree F d_d := (monicOfDegree_finite _).mem_toFinset.mp hdm
      rw [dvd_mul_add_iff_dvd_add_mod ha'.1 hcop] at hdvd
      have hd₀_lt_d : d₀.degree < d.degree := by
        rw [Polynomial.degree_eq_natDegree hdm'.1.ne_zero, hdm'.2]
        exact lt_of_lt_of_le hd₀_lt (by exact_mod_cast hle)
      have hsum_mem : d + d₀ ∈ monicOfDegree F d_d := by
        refine ⟨hdm'.1.add_of_left hd₀_lt_d, ?_⟩
        rw [Polynomial.natDegree_add_eq_left_of_degree_lt hd₀_lt_d, hdm'.2]
      set u := (d + d₀) / a'
      have hu_mem : u ∈ monicOfDegree F (d_d - d_a') := by
        refine ⟨monic_div_of_dvd hsum_mem.1 ha'.1 hdvd, ?_⟩
        rw [natDegree_div_of_dvd hsum_mem.1.ne_zero ha'.1.ne_zero hdvd, hsum_mem.2, ha'.2]
      refine ⟨u, (monicOfDegree_finite _).mem_toFinset.mpr hu_mem, ?_⟩
      have h1 : a' * u = d + d₀ := EuclideanDomain.mul_div_cancel' ha'.1.ne_zero hdvd
      rw [h1, add_left_comm, CharTwo.add_self_eq_zero, add_zero]
  dsimp only
  rw [hbij, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_monicOfDegree, GaloisField.card 2 a ha0]

/-- Pure real-arithmetic heart of `sum2_rawQuads_bound`: bounds `q^(n - d_b) * InnerRHS`
using `sum2_region_bounds` and `sum2_rate_of_le_slack`. -/
private lemma sum2_rate_algebra {q : ℝ} (hq_ge : ((2 : ℝ) ^ (19 : ℕ)) ≤ q)
    {n d_b d_d d_g : ℕ}
    (hn_ge1 : 1000000 ≤ n) (hn_dg : 4000 * d_g + 10000 ≤ n)
    (hdd_le_db : d_d ≤ d_b)
    (hsum_gt : (969 / 1000 : ℝ) * (n : ℝ) < (d_b : ℝ) + (d_d : ℝ))
    (hsum_lt : d_b + d_d < n) :
    let d_c' := n - d_d - d_g
    let D_c := (d_c' + 3) / 4
    let D_v := (d_c' + 1) / 4
    q ^ (n - d_b) *
      ((10 * q * ((D_c : ℝ) + 1) ^ 2 * (betaTwo (601 / 100)) ^ D_c + 10 * q) *
          q ^ ((d_c' : ℝ) - (D_c : ℝ) / 2) +
        2 * (12 : ℝ) ^ D_v * q ^ ((d_c' : ℝ) - (D_v : ℝ))) ≤
      (20 * q * ((n : ℝ) + 1) ^ 2 + 2) * q ^ ((1 - 1 / 20000 : ℝ) * (n : ℝ)) := by
  dsimp only
  have hqpos : (0 : ℝ) < q := by linarith [show (0 : ℝ) < (2 : ℝ) ^ (19 : ℕ) by positivity]
  have hq1 : (1 : ℝ) ≤ q := by linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ (19 : ℕ) by norm_num]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set d_c' := n - d_d - d_g
  set D_c := (d_c' + 3) / 4
  set D_v := (d_c' + 1) / 4
  have hDc_pos : 1 ≤ D_c := by omega
  have hDc_R_pos : (0 : ℝ) < (D_c : ℝ) := by exact_mod_cast hDc_pos
  have hDc_le_n : (D_c : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : D_c ≤ n)
  have hDc_lo : (1 / 10 : ℝ) * (n : ℝ) ≤ (D_c : ℝ) := by
    have h1 : n ≤ 10 * D_c := by omega
    have h1R : (n : ℝ) ≤ 10 * (D_c : ℝ) := by exact_mod_cast h1
    linarith only [h1R]
  have hpiece1 :
      q ^ (n - d_b) * ((10 * q * ((D_c : ℝ) + 1) ^ 2 * (betaTwo (601 / 100)) ^ D_c + 10 * q) *
        q ^ ((d_c' : ℝ) - (D_c : ℝ) / 2)) ≤
      20 * q * ((n : ℝ) + 1) ^ 2 * q ^ ((1 - 1 / 20000 : ℝ) * (n : ℝ)) := by
    have hbeta_ge1 : (1 : ℝ) ≤ betaTwo (601 / 100) := by
      have h := two_mul_lt_betaTwo (by norm_num : (1 : ℝ) < 601 / 100)
      linarith only [h]
    have hpref : 10 * q * ((D_c : ℝ) + 1) ^ 2 * (betaTwo (601 / 100)) ^ D_c + 10 * q ≤
        20 * q * ((n : ℝ) + 1) ^ 2 * (betaTwo (601 / 100)) ^ D_c := by
      have h2 : (1 : ℝ) ≤ (betaTwo (601 / 100)) ^ D_c := one_le_pow₀ hbeta_ge1
      have h3 : ((D_c : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by
        nlinarith only [hDc_R_pos, hDc_le_n]
      have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith only [hn_pos]
      have hA : 10 * q * ((D_c : ℝ) + 1) ^ 2 * (betaTwo (601 / 100)) ^ D_c ≤
          10 * q * ((n : ℝ) + 1) ^ 2 * (betaTwo (601 / 100)) ^ D_c := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by positivity))
          (pow_nonneg (by linarith only [hbeta_ge1]) _)
      have hB : 10 * q ≤ 10 * q * ((n : ℝ) + 1) ^ 2 * (betaTwo (601 / 100)) ^ D_c := by
        calc 10 * q = 10 * q * 1 * 1 := by ring
          _ ≤ 10 * q * ((n : ℝ) + 1) ^ 2 * (betaTwo (601 / 100)) ^ D_c :=
              mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (by norm_num) (by positivity)
      linarith only [hA, hB]
    set E2' : ℝ := ((n : ℝ) - (((n - d_b : ℕ) : ℝ) + (d_c' : ℝ) - (D_c : ℝ) / 2)) / (D_c : ℝ)
    have hE2'_ge : 535 / 2062 - 1 / 2000 ≤ E2' := by
      set b_frac : ℝ := (d_b : ℝ) / (n : ℝ)
      set d_frac : ℝ := (d_d : ℝ) / (n : ℝ)
      have hreg := sum2_region_bounds (b_frac := b_frac) (d_frac := d_frac)
        (div_nonneg (Nat.cast_nonneg _) hn_pos.le)
        (div_le_div_of_nonneg_right (by exact_mod_cast hdd_le_db) hn_pos.le)
        (by rw [← add_div, le_div_iff₀ hn_pos]; linarith only [hsum_gt])
        (by rw [← add_div, div_le_one hn_pos]; exact_mod_cast hsum_lt.le)
      have hE2_lo : 535 / 2062 ≤ 4 * (b_frac / (1 - d_frac) - 1) + 1 / 2 := hreg.2.2.2
      have hdd_lt_nR : (d_d : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : d_d < n)
      have hnd_pos : (0 : ℝ) < (n : ℝ) - (d_d : ℝ) := by linarith only [hdd_lt_nR]
      have hsum_leR : (d_b : ℝ) + (d_d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hsum_lt.le
      have hM_nonneg : (0 : ℝ) ≤ (n : ℝ) - (d_b : ℝ) - (d_d : ℝ) := by linarith only [hsum_leR]
      have hM_le : (n : ℝ) - (d_b : ℝ) - (d_d : ℝ) ≤ (31 / 1000 : ℝ) * (n : ℝ) := by linarith only [hsum_gt]
      have h1d_eq : 1 - d_frac = ((n : ℝ) - (d_d : ℝ)) / (n : ℝ) := by
        simp only [d_frac]; field_simp [hn_pos.ne']
      have hE2_eq : 4 * (b_frac / (1 - d_frac) - 1) + 1 / 2 =
          1 / 2 - 4 * ((n : ℝ) - (d_b : ℝ) - (d_d : ℝ)) / ((n : ℝ) - (d_d : ℝ)) := by
        rw [h1d_eq]; simp only [b_frac]
        field_simp [hn_pos.ne', hnd_pos.ne']; ring
      have hE2'_ge_M : 1 / 2 - ((n : ℝ) - (d_b : ℝ) - (d_d : ℝ)) / (D_c : ℝ) ≤ E2' := by
        have hndbR : ((n - d_b : ℕ) : ℝ) = (n : ℝ) - (d_b : ℝ) := by rw [Nat.cast_sub (by omega)]
        have hdc'R : (d_c' : ℝ) = (n : ℝ) - (d_d : ℝ) - (d_g : ℝ) := by
          simp only [d_c']; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        have hdg0 : (0 : ℝ) ≤ (d_g : ℝ) := Nat.cast_nonneg _
        have hnum_le : (n : ℝ) - (((n - d_b : ℕ) : ℝ) + (d_c' : ℝ) - (D_c : ℝ) / 2) =
            (D_c : ℝ) / 2 - ((n : ℝ) - (d_b : ℝ) - (d_d : ℝ)) + (d_g : ℝ) := by
          rw [hndbR, hdc'R]; ring
        simp only [E2']; rw [hnum_le]
        have hstep : ((D_c : ℝ) / 2 - ((n : ℝ) - (d_b : ℝ) - (d_d : ℝ))) / (D_c : ℝ) =
            1 / 2 - ((n : ℝ) - (d_b : ℝ) - (d_d : ℝ)) / (D_c : ℝ) := by field_simp [hDc_R_pos.ne']
        rw [← hstep]
        exact div_le_div_of_nonneg_right (by linarith only [hdg0]) hDc_R_pos.le
      have hDc_ge_qtr : ((n : ℝ) - (d_d : ℝ) - (d_g : ℝ)) / 4 ≤ (D_c : ℝ) := by
        have h1 : n - d_d - d_g ≤ 4 * D_c := by omega
        have hR : ((n - d_d - d_g : ℕ) : ℝ) ≤ 4 * (D_c : ℝ) := by exact_mod_cast h1
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at hR; linarith only [hR]
      have h1R : 2 * (d_d : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * d_d ≤ n)
      have h2R : 4000 * (d_g : ℝ) + 10000 ≤ (n : ℝ) := by exact_mod_cast hn_dg
      have hndg_pos : (499 / 1000 : ℝ) * (n : ℝ) ≤ (n : ℝ) - (d_d : ℝ) - (d_g : ℝ) := by
        linarith only [h1R, h2R]
      have hnd_ge : (1 / 2 : ℝ) * (n : ℝ) ≤ (n : ℝ) - (d_d : ℝ) := by linarith only [h1R]
      have hdg_le_n : 4000 * (d_g : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4000 * d_g ≤ n)
      have hdg0 : (0 : ℝ) ≤ (d_g : ℝ) := Nat.cast_nonneg _
      have hndg_gt0 : (0 : ℝ) < (n : ℝ) - (d_d : ℝ) - (d_g : ℝ) := by linarith only [hndg_pos, hn_pos]
      have hdiff_le : ((n : ℝ) - (d_b : ℝ) - (d_d : ℝ)) / (D_c : ℝ) -
          4 * ((n : ℝ) - (d_b : ℝ) - (d_d : ℝ)) / ((n : ℝ) - (d_d : ℝ)) ≤ 1 / 2000 := by
        have h1 : ((n : ℝ) - (d_b : ℝ) - (d_d : ℝ)) / (D_c : ℝ) ≤
            4 * ((n : ℝ) - (d_b : ℝ) - (d_d : ℝ)) / ((n : ℝ) - (d_d : ℝ) - (d_g : ℝ)) := by
          rw [div_le_div_iff₀ hDc_R_pos hndg_gt0]
          nlinarith only [hM_nonneg, hDc_ge_qtr]
        have h2 : 4 * ((n : ℝ) - (d_b : ℝ) - (d_d : ℝ)) / ((n : ℝ) - (d_d : ℝ) - (d_g : ℝ)) -
            4 * ((n : ℝ) - (d_b : ℝ) - (d_d : ℝ)) / ((n : ℝ) - (d_d : ℝ)) =
            4 * ((n : ℝ) - (d_b : ℝ) - (d_d : ℝ)) * (d_g : ℝ) /
              (((n : ℝ) - (d_d : ℝ) - (d_g : ℝ)) * ((n : ℝ) - (d_d : ℝ))) := by
          field_simp [hnd_pos.ne', hndg_gt0.ne']; ring
        have h3 : 4 * ((n : ℝ) - (d_b : ℝ) - (d_d : ℝ)) * (d_g : ℝ) /
            (((n : ℝ) - (d_d : ℝ) - (d_g : ℝ)) * ((n : ℝ) - (d_d : ℝ))) ≤ 1 / 2000 := by
          rw [div_le_iff₀ (mul_pos hndg_gt0 hnd_pos)]
          have hnum_ub : 4 * ((n : ℝ) - (d_b : ℝ) - (d_d : ℝ)) * (d_g : ℝ) ≤
              (31 / 1000000 : ℝ) * (n : ℝ) ^ 2 := by
            nlinarith only [hM_nonneg, hM_le, hdg0, hdg_le_n, hn_pos]
          have hden_lb : (499 / 2000 : ℝ) * (n : ℝ) ^ 2 ≤
              ((n : ℝ) - (d_d : ℝ) - (d_g : ℝ)) * ((n : ℝ) - (d_d : ℝ)) := by
            nlinarith only [hndg_pos, hnd_ge, hn_pos]
          nlinarith only [hnum_ub, hden_lb, hn_pos]
        linarith only [h1, h2, h3]
      linarith only [hE2_lo, hE2_eq, hE2'_ge_M, hdiff_le]
    have hrate : betaTwo (601 / 100) * q ^ (-E2') ≤ q ^ (-(1 / 2000 : ℝ)) :=
      sum2_rate_of_le_slack hq_ge (by norm_num) le_rfl hE2'_ge
    have hpow_rate : (betaTwo (601 / 100)) ^ D_c * q ^ ((((n - d_b : ℕ) : ℝ) + (d_c' : ℝ) - (D_c : ℝ) / 2)) ≤
        q ^ ((1 - 1 / 20000 : ℝ) * (n : ℝ)) := by
      have hrew : (betaTwo (601 / 100)) ^ D_c * q ^ ((((n - d_b : ℕ) : ℝ) + (d_c' : ℝ) - (D_c : ℝ) / 2)) =
          (betaTwo (601 / 100) * q ^ (-E2')) ^ D_c * q ^ (n : ℝ) := by
        rw [mul_pow, mul_assoc, ← Real.rpow_natCast (q ^ (-E2')) D_c, ← Real.rpow_mul hqpos.le,
          ← Real.rpow_add hqpos]
        congr 2
        simp only [E2']; field_simp [hDc_R_pos.ne']; ring
      rw [hrew]
      calc (betaTwo (601 / 100) * q ^ (-E2')) ^ D_c * q ^ (n : ℝ)
          ≤ (q ^ (-(1 / 2000 : ℝ))) ^ D_c * q ^ (n : ℝ) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀
              (mul_nonneg (betaTwo_pos (by norm_num)).le (Real.rpow_nonneg hqpos.le _)) hrate D_c)
              (Real.rpow_nonneg hqpos.le _)
        _ = q ^ ((n : ℝ) - (D_c : ℝ) / 2000) := by
            rw [← Real.rpow_natCast (q ^ (-(1 / 2000 : ℝ))) D_c, ← Real.rpow_mul hqpos.le,
              ← Real.rpow_add hqpos]
            congr 1; ring
        _ ≤ q ^ ((1 - 1 / 20000 : ℝ) * (n : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hq1 (by linarith only [hDc_lo])
    calc q ^ (n - d_b) * ((10 * q * ((D_c : ℝ) + 1) ^ 2 * (betaTwo (601 / 100)) ^ D_c + 10 * q) *
          q ^ ((d_c' : ℝ) - (D_c : ℝ) / 2))
        ≤ q ^ (n - d_b) * ((20 * q * ((n : ℝ) + 1) ^ 2 * (betaTwo (601 / 100)) ^ D_c) *
          q ^ ((d_c' : ℝ) - (D_c : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpref (Real.rpow_nonneg hqpos.le _))
            (pow_nonneg hqpos.le _)
      _ = 20 * q * ((n : ℝ) + 1) ^ 2 *
          ((betaTwo (601 / 100)) ^ D_c * q ^ (((n - d_b : ℕ) : ℝ) + (d_c' : ℝ) - (D_c : ℝ) / 2)) := by
          rw [← Real.rpow_natCast q (n - d_b)]
          have h1 : q ^ ((n - d_b : ℕ) : ℝ) * ((20 * q * ((n : ℝ) + 1) ^ 2 * (betaTwo (601 / 100)) ^ D_c) *
              q ^ ((d_c' : ℝ) - (D_c : ℝ) / 2)) =
              20 * q * ((n : ℝ) + 1) ^ 2 * ((betaTwo (601 / 100)) ^ D_c *
                (q ^ ((n - d_b : ℕ) : ℝ) * q ^ ((d_c' : ℝ) - (D_c : ℝ) / 2))) := by ring
          rw [h1, ← Real.rpow_add hqpos]; congr 3; ring
      _ ≤ 20 * q * ((n : ℝ) + 1) ^ 2 * q ^ ((1 - 1 / 20000 : ℝ) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow_rate (by positivity)
  have hpiece2 :
      q ^ (n - d_b) * (2 * (12 : ℝ) ^ D_v * q ^ ((d_c' : ℝ) - (D_v : ℝ))) ≤
      2 * q ^ ((1 - 1 / 20000 : ℝ) * (n : ℝ)) := by
    have h12_le : (12 : ℝ) ≤ q ^ (4 / 19 : ℝ) := by
      have h2_le : (2 : ℝ) ≤ q ^ (1 / 19 : ℝ) := by
        have h := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (19 : ℕ)) hq_ge (by norm_num : (0 : ℝ) ≤ 1 / 19)
        rwa [← Real.rpow_natCast (2 : ℝ) 19, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          show (19 : ℕ) * (1 / 19 : ℝ) = 1 by norm_num, Real.rpow_one] at h
      calc (12 : ℝ) ≤ (2 : ℝ) ^ (4 : ℝ) := by norm_num
        _ ≤ (q ^ (1 / 19 : ℝ)) ^ (4 : ℝ) := Real.rpow_le_rpow (by norm_num) h2_le (by norm_num)
        _ = q ^ (4 / 19 : ℝ) := by rw [← Real.rpow_mul hqpos.le]; norm_num
    have h12_pow : (12 : ℝ) ^ D_v ≤ q ^ ((4 / 19 : ℝ) * (D_v : ℝ)) := by
      calc (12 : ℝ) ^ D_v ≤ (q ^ (4 / 19 : ℝ)) ^ D_v := pow_le_pow_left₀ (by norm_num) h12_le D_v
        _ = q ^ ((4 / 19 : ℝ) * (D_v : ℝ)) := by
            rw [← Real.rpow_natCast (q ^ (4 / 19 : ℝ)) D_v, ← Real.rpow_mul hqpos.le]
    have hDv_lo : (1 / 9 : ℝ) * (n : ℝ) ≤ (D_v : ℝ) := by
      have h1 : n ≤ 9 * D_v := by omega
      have h1R : (n : ℝ) ≤ 9 * (D_v : ℝ) := by exact_mod_cast h1
      linarith only [h1R]
    have hexp2 : (4 / 19 : ℝ) * (D_v : ℝ) + ((n - d_b : ℕ) : ℝ) + ((d_c' : ℝ) - (D_v : ℝ)) ≤
        (1 - 1 / 20000 : ℝ) * (n : ℝ) := by
      have hndbR : ((n - d_b : ℕ) : ℝ) = (n : ℝ) - (d_b : ℝ) := by rw [Nat.cast_sub (by omega)]
      have hdc'R : (d_c' : ℝ) ≤ (n : ℝ) - (d_d : ℝ) := by
        have hle : d_c' + d_d ≤ n := by omega
        have hR : (d_c' : ℝ) + (d_d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
        linarith only [hR]
      linarith only [hDv_lo, hndbR, hdc'R, hsum_gt]
    calc q ^ (n - d_b) * (2 * (12 : ℝ) ^ D_v * q ^ ((d_c' : ℝ) - (D_v : ℝ)))
        ≤ q ^ (n - d_b) * (2 * q ^ ((4 / 19 : ℝ) * (D_v : ℝ)) * q ^ ((d_c' : ℝ) - (D_v : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h12_pow (by norm_num))
              (Real.rpow_nonneg hqpos.le _))
            (pow_nonneg hqpos.le _)
      _ = 2 * q ^ ((4 / 19 : ℝ) * (D_v : ℝ) + ((n - d_b : ℕ) : ℝ) + ((d_c' : ℝ) - (D_v : ℝ))) := by
          rw [← Real.rpow_natCast q (n - d_b)]
          have h1 : q ^ ((n - d_b : ℕ) : ℝ) *
              (2 * q ^ ((4 / 19 : ℝ) * (D_v : ℝ)) * q ^ ((d_c' : ℝ) - (D_v : ℝ))) =
              2 * (q ^ ((4 / 19 : ℝ) * (D_v : ℝ)) * q ^ ((n - d_b : ℕ) : ℝ) *
                q ^ ((d_c' : ℝ) - (D_v : ℝ))) := by ring
          rw [h1, ← Real.rpow_add hqpos, ← Real.rpow_add hqpos]
      _ ≤ 2 * q ^ ((1 - 1 / 20000 : ℝ) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 hexp2) (by norm_num)
  calc q ^ (n - d_b) * ((10 * q * ((D_c : ℝ) + 1) ^ 2 * (betaTwo (601 / 100)) ^ D_c + 10 * q) *
        q ^ ((d_c' : ℝ) - (D_c : ℝ) / 2) + 2 * (12 : ℝ) ^ D_v * q ^ ((d_c' : ℝ) - (D_v : ℝ)))
      = q ^ (n - d_b) * ((10 * q * ((D_c : ℝ) + 1) ^ 2 * (betaTwo (601 / 100)) ^ D_c + 10 * q) *
          q ^ ((d_c' : ℝ) - (D_c : ℝ) / 2)) +
        q ^ (n - d_b) * (2 * (12 : ℝ) ^ D_v * q ^ ((d_c' : ℝ) - (D_v : ℝ))) := by ring
    _ ≤ 20 * q * ((n : ℝ) + 1) ^ 2 * q ^ ((1 - 1 / 20000 : ℝ) * (n : ℝ)) +
        2 * q ^ ((1 - 1 / 20000 : ℝ) * (n : ℝ)) := add_le_add hpiece1 hpiece2
    _ = (20 * q * ((n : ℝ) + 1) ^ 2 + 2) * q ^ ((1 - 1 / 20000 : ℝ) * (n : ℝ)) := by ring

/-- **Complete Region 4B (Sum 2) Bound** with uniform exponent saving `δ₂ = 1 / 20000`:
for all `a ≥ 19`, `h ≠ 0`, `n ≥ max 1000000 (4000 * h.natDegree + 10000)`,
and every `(d_b, d_d)` with `d_d ≤ d_b < n - 9 * n / 20`, `(969 / 1000) * n < d_b + d_d < n`:
`|rawQuadSum (GaloisField 2 a) h n d_b d_d| ≤ (2 ^ h.natDegree * (20 * q * (n + 1) ^ 2 + 2)) * q ^ ((1 - 1 / 20000) * n)`. -/
private lemma sum2_rawQuads_bound {a : ℕ} (ha : 19 ≤ a) (hAS : VandermondeASBound a)
    {h : (GaloisField 2 a)[X]} (hh : h ≠ 0)
    {n d_b d_d : ℕ} (hh_deg : h.degree < (n : WithBot ℕ))
    (hn_large : max 1000000 (4000 * h.natDegree + 10000) ≤ n)
    (hdd_le_db : d_d ≤ d_b) (hdb_lt : d_b < n - 9 * n / 20)
    (hsum_gt : (969 / 1000 : ℝ) * (n : ℝ) < (d_b : ℝ) + (d_d : ℝ))
    (hsum_lt : d_b + d_d < n) :
    let F := GaloisField 2 a
    let q : ℝ := ((2 ^ a : ℕ) : ℝ)
    |(rawQuadSum F h n d_b d_d : ℝ)| ≤
      ((2 : ℝ) ^ h.natDegree * (20 * q * ((n : ℝ) + 1) ^ 2 + 2)) *
        q ^ ((1 - 1 / 20000 : ℝ) * (n : ℝ)) := by
  let F := GaloisField 2 a
  have ha0 : a ≠ 0 := by omega
  set q : ℝ := ((2 ^ a : ℕ) : ℝ)
  have hq_ge : ((2 : ℝ) ^ (19 : ℕ)) ≤ q := by
    simp only [q]; exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) ha
  have hqpos : (0 : ℝ) < q := by linarith [show (0 : ℝ) < (2 : ℝ) ^ (19 : ℕ) by positivity]
  have hq1 : (1 : ℝ) ≤ q := by linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ (19 : ℕ) by norm_num]
  have hn_ge1 : 1000000 ≤ n := le_trans (le_max_left _ _) hn_large
  have hn_ge2 : 4000 * h.natDegree + 10000 ≤ n := le_trans (le_max_right _ _) hn_large
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hdb_le_h : d_b + h.natDegree ≤ n := by omega
  have hdd_le_h : d_d + h.natDegree ≤ n := by omega
  -- Apply exact `gcd(a, c)` factorization
  dsimp only
  rw [rawQuadSum_eq_sum_gcd_a'_c' hh hh_deg hdb_le_h hdd_le_h]
  push_cast
  -- Bound each `g ∈ (monicDivisors h).filter Squarefree` uniformly
  set Gfin := (monicDivisors h).filter Squarefree
  have hGcard : (Gfin.card : ℝ) ≤ (2 : ℝ) ^ h.natDegree := by
    have h1 : Gfin.card ≤ (monicDivisors h).card := Finset.card_filter_le _ _
    exact_mod_cast h1.trans (card_monicDivisors_le hh)
  have hper_g : ∀ g ∈ Gfin,
      |∑ a' ∈ (monicOfDegree_finite (F := F) (n - d_b - g.natDegree)).toFinset.filter
          (fun a' ↦ Squarefree a' ∧ IsCoprime a' g),
        (moebius a' : ℝ) *
          ∑ c' ∈ (monicOfDegree_finite (F := F) (n - d_d - g.natDegree)).toFinset.filter
              (fun c' ↦ IsCoprime c' (a' * g)),
            (moebius c' : ℝ) *
              (((monicOfDegree_finite (F := F) d_d).toFinset.filter
                  (fun d ↦ a' ∣ c' * d + h / g)).card : ℝ)| ≤
      (20 * q * ((n : ℝ) + 1) ^ 2 + 2) * q ^ ((1 - 1 / 20000 : ℝ) * (n : ℝ)) := by
    intro g hg_mem
    obtain ⟨hg_div, hg_sqf⟩ := Finset.mem_filter.mp hg_mem
    obtain ⟨hg_mon, hg_dvd_h⟩ := (mem_monicDivisors hh).mp hg_div
    set d_g := g.natDegree
    have hdg_le : d_g ≤ h.natDegree := Polynomial.natDegree_le_of_dvd hg_dvd_h hh
    set d_a' := n - d_b - d_g
    set d_c' := n - d_d - d_g
    set D_c := (d_c' + 3) / 4
    set D_v := (d_c' + 1) / 4
    have hd_a'_pos : 1 ≤ d_a' := by omega
    have hd_c'_ge : 8 ≤ d_c' := by omega
    have hDc_pos : 1 ≤ D_c := by omega
    -- Verify the pole-to-dimension ratio `((d_c' - 1) / 2 + d_a' + d_g) / D_c ≤ 601 / 100`
    have hratio : (((d_c' - 1) / 2 + d_a' + d_g : ℕ) : ℝ) / ((D_c : ℕ) : ℝ) ≤ 601 / 100 := by
      rw [div_le_iff₀ (by exact_mod_cast (by omega : 0 < D_c))]
      have hnum : (d_c' - 1) / 2 + d_a' + d_g ≤ d_c' / 2 + d_c' + d_g := by omega
      have hnumR : (((d_c' - 1) / 2 + d_a' + d_g : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * (d_c' : ℝ) + (d_g : ℝ) := by
        have h1 : (((d_c' - 1) / 2 + d_a' + d_g : ℕ) : ℝ) ≤ ((d_c' / 2 : ℕ) : ℝ) + (d_c' : ℝ) + (d_g : ℝ) := by
          exact_mod_cast hnum
        have h2 : ((d_c' / 2 : ℕ) : ℝ) ≤ (d_c' : ℝ) / 2 := by
          have := Nat.div_mul_le_self d_c' 2; have : ((d_c' / 2 : ℕ) : ℝ) * 2 ≤ (d_c' : ℝ) := by exact_mod_cast this
          linarith
        linarith
      have hDc_lo : (d_c' : ℝ) / 4 ≤ (D_c : ℝ) := by
        have : d_c' ≤ 4 * D_c := by omega
        have : (d_c' : ℝ) ≤ 4 * (D_c : ℝ) := by exact_mod_cast this
        linarith
      have hdg_small : 4000 * (d_g : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4000 * d_g ≤ n)
      have hdc'_lo : (499 / 1000 : ℝ) * (n : ℝ) ≤ (d_c' : ℝ) := by
        have h1 : 2 * d_d < n := by omega
        have h2 : 4000 * d_g + 10000 ≤ n := by omega
        have h1R : 2 * (d_d : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1.le
        have h2R : 4000 * (d_g : ℝ) + 10000 ≤ (n : ℝ) := by exact_mod_cast h2
        have h3R : (d_c' : ℝ) = (n : ℝ) - (d_d : ℝ) - (d_g : ℝ) := by
          have : d_d + d_g ≤ n := by omega
          simp only [d_c']; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        linarith
      nlinarith only [hnumR, hDc_lo, hdg_small, hdc'_lo]
    set Afin_g := (monicOfDegree_finite (F := F) d_a').toFinset.filter
      (fun a' ↦ Squarefree a' ∧ IsCoprime a' g)
    set InnerRHS : ℝ :=
      (10 * q * ((D_c : ℝ) + 1) ^ 2 * (betaTwo (601 / 100)) ^ D_c + 10 * q) *
        q ^ ((d_c' : ℝ) - (D_c : ℝ) / 2) +
      2 * (12 : ℝ) ^ D_v * q ^ ((d_c' : ℝ) - (D_v : ℝ))
    have hInner_nonneg : 0 ≤ InnerRHS := by
      have hbpos := (betaTwo_pos (by norm_num : (1 : ℝ) < 601 / 100)).le
      have h1 : 0 ≤ (10 * q * ((D_c : ℝ) + 1) ^ 2 * (betaTwo (601 / 100)) ^ D_c + 10 * q) *
          q ^ ((d_c' : ℝ) - (D_c : ℝ) / 2) :=
        mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity)) (pow_nonneg hbpos _))
          (by positivity)) (Real.rpow_nonneg hqpos.le _)
      have h2 : 0 ≤ 2 * (12 : ℝ) ^ D_v * q ^ ((d_c' : ℝ) - (D_v : ℝ)) :=
        mul_nonneg (by positivity) (Real.rpow_nonneg hqpos.le _)
      linarith
    -- For each `a' ∈ Afin_g`, bound the `c'`-sum by `(if d_d < d_a' then 1 else q^(d_d - d_a')) * InnerRHS`
    have hper_a' : ∀ a' ∈ Afin_g,
        |(moebius a' : ℝ) *
          ∑ c' ∈ (monicOfDegree_finite (F := F) d_c').toFinset.filter (fun c' ↦ IsCoprime c' (a' * g)),
            (moebius c' : ℝ) *
              (((monicOfDegree_finite (F := F) d_d).toFinset.filter (fun d ↦ a' ∣ c' * d + h / g)).card : ℝ)| ≤
        (if d_d < d_a' then (1 : ℝ) else q ^ (d_d - d_a')) * InnerRHS := by
      intro a' ha'_mem
      obtain ⟨ha'_m0, ha'_sqf, hcop_a'g⟩ := Finset.mem_filter.mp ha'_mem
      have ha'_m : a' ∈ monicOfDegree F d_a' := (monicOfDegree_finite _).mem_toFinset.mp ha'_m0
      rw [abs_mul]
      calc |(moebius a' : ℝ)| * |∑ c' ∈ _, _|
          ≤ 1 * |∑ c' ∈ _, _| := mul_le_mul_of_nonneg_right (abs_moebius_le_one a') (abs_nonneg _)
        _ = |∑ c' ∈ _, _| := one_mul _
        _ ≤ (if d_d < d_a' then (1 : ℝ) else q ^ (d_d - d_a')) * InnerRHS := by
            by_cases hlt : d_d < d_a'
            · simp only [hlt, ↓reduceIte, one_mul]
              -- Exact Fourier expansion (`sum2_card_Dfin_lt`)
              set Rfin := (finite_degree_lt (F := F) (d_a' - d_d)).toFinset
              have hRcard : (Rfin.card : ℝ) = q ^ (d_a' - d_d) := by
                rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_degree_lt, GaloisField.card 2 a ha0]
                simp only [q]; push_cast; rfl
              have hmul_sum : q ^ (d_a' - d_d) *
                  (∑ c' ∈ (monicOfDegree_finite (F := F) d_c').toFinset.filter (fun c' ↦ IsCoprime c' (a' * g)),
                    (moebius c' : ℝ) *
                      (((monicOfDegree_finite (F := F) d_d).toFinset.filter (fun d ↦ a' ∣ c' * d + h / g)).card : ℝ)) =
                  ∑ r ∈ Rfin, (psi2 a (resMod a' (r * Polynomial.X ^ d_d)) : ℝ) *
                    ∑ c' ∈ (monicOfDegree_finite (F := F) d_c').toFinset,
                      if IsCoprime c' (a' * g) then
                        (moebius c' : ℝ) * (psi2 a (resMod a' (r * (h / g) * polyInvMod a' c')) : ℝ)
                      else 0 := by
                rw [Finset.mul_sum]
                have hinner_eq : ∀ c' ∈ (monicOfDegree_finite (F := F) d_c').toFinset.filter
                    (fun c' ↦ IsCoprime c' (a' * g)),
                    q ^ (d_a' - d_d) * ((moebius c' : ℝ) *
                      (((monicOfDegree_finite (F := F) d_d).toFinset.filter (fun d ↦ a' ∣ c' * d + h / g)).card : ℝ)) =
                    ∑ r ∈ Rfin, (psi2 a (resMod a' (r * Polynomial.X ^ d_d)) : ℝ) *
                      ((moebius c' : ℝ) * (psi2 a (resMod a' (r * (h / g) * polyInvMod a' c')) : ℝ)) := by
                  intro c' hc'
                  have hcop_ca : IsCoprime c' a' := (IsCoprime.mul_right_iff.mp (Finset.mem_filter.mp hc').2).1
                  have hfZ := sum2_card_Dfin_lt ha0 hlt ha'_m hcop_ca (h' := h / g)
                  have hfR : q ^ (d_a' - d_d) *
                      (((monicOfDegree_finite (F := F) d_d).toFinset.filter (fun d ↦ a' ∣ c' * d + h / g)).card : ℝ) =
                      ∑ r ∈ Rfin, (psi2 a (resMod a' (r * Polynomial.X ^ d_d)) : ℝ) *
                        (psi2 a (resMod a' (r * (h / g) * polyInvMod a' c')) : ℝ) := by
                    have hZ' : ((2 ^ a : ℕ) : ℤ) ^ (d_a' - d_d) *
                        (((monicOfDegree_finite (F := F) d_d).toFinset.filter (fun d ↦ a' ∣ c' * d + h / g)).card : ℤ) =
                        ∑ r ∈ Rfin, psi2 a (resMod a' (r * Polynomial.X ^ d_d)) *
                          psi2 a (resMod a' (r * (h / g) * polyInvMod a' c')) := hfZ
                    have := congrArg (Int.cast (R := ℝ)) hZ'
                    push_cast at this
                    simpa only [q, Nat.cast_pow, Nat.cast_ofNat] using this
                  calc q ^ (d_a' - d_d) * ((moebius c' : ℝ) *
                        (((monicOfDegree_finite (F := F) d_d).toFinset.filter (fun d ↦ a' ∣ c' * d + h / g)).card : ℝ))
                      = (moebius c' : ℝ) * (q ^ (d_a' - d_d) *
                        (((monicOfDegree_finite (F := F) d_d).toFinset.filter (fun d ↦ a' ∣ c' * d + h / g)).card : ℝ)) := by ring
                    _ = (moebius c' : ℝ) * ∑ r ∈ Rfin,
                          (psi2 a (resMod a' (r * Polynomial.X ^ d_d)) : ℝ) *
                          (psi2 a (resMod a' (r * (h / g) * polyInvMod a' c')) : ℝ) := by rw [hfR]
                    _ = ∑ r ∈ Rfin, (psi2 a (resMod a' (r * Polynomial.X ^ d_d)) : ℝ) *
                          ((moebius c' : ℝ) * (psi2 a (resMod a' (r * (h / g) * polyInvMod a' c')) : ℝ)) := by
                        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ by ring
                rw [Finset.sum_congr rfl hinner_eq, Finset.sum_comm]
                refine Finset.sum_congr rfl fun r _ ↦ ?_
                rw [Finset.mul_sum, Finset.sum_filter]
                refine Finset.sum_congr rfl fun c' _ ↦ by split_ifs <;> ring
              have hqpow_pos : (0 : ℝ) < q ^ (d_a' - d_d) := pow_pos hqpos _
              have habs_mul : q ^ (d_a' - d_d) *
                  |∑ c' ∈ (monicOfDegree_finite (F := F) d_c').toFinset.filter (fun c' ↦ IsCoprime c' (a' * g)),
                    (moebius c' : ℝ) *
                      (((monicOfDegree_finite (F := F) d_d).toFinset.filter (fun d ↦ a' ∣ c' * d + h / g)).card : ℝ)| ≤
                  q ^ (d_a' - d_d) * InnerRHS := by
                conv_lhs => rw [← abs_of_pos hqpow_pos, ← abs_mul, hmul_sum]
                calc |∑ r ∈ Rfin, _|
                    ≤ ∑ r ∈ Rfin, |(psi2 a (resMod a' (r * Polynomial.X ^ d_d)) : ℝ) * _| :=
                      Finset.abs_sum_le_sum_abs _ _
                  _ ≤ ∑ _r ∈ Rfin, InnerRHS := by
                      refine Finset.sum_le_sum fun r _ ↦ ?_
                      rw [abs_mul, abs_psi2_eq_one, one_mul]
                      exact sum2_inner_bound ha hAS hd_a'_pos hd_c'_ge hratio ha'_m ha'_sqf
                        ⟨hg_mon, rfl⟩ hg_sqf hcop_a'g
                  _ = q ^ (d_a' - d_d) * InnerRHS := by rw [Finset.sum_const, nsmul_eq_mul, hRcard]
              exact le_of_mul_le_mul_left habs_mul hqpow_pos
            · simp only [hlt, ↓reduceIte]
              have hle : d_a' ≤ d_d := Nat.le_of_not_lt hlt
              have hconst : ∑ c' ∈ (monicOfDegree_finite (F := F) d_c').toFinset.filter (fun c' ↦ IsCoprime c' (a' * g)),
                  (moebius c' : ℝ) *
                    (((monicOfDegree_finite (F := F) d_d).toFinset.filter (fun d ↦ a' ∣ c' * d + h / g)).card : ℝ) =
                  q ^ (d_d - d_a') *
                    ∑ c' ∈ (monicOfDegree_finite (F := F) d_c').toFinset,
                      if IsCoprime c' (a' * g) then
                        (moebius c' : ℝ) * (psi2 a (resMod a' (0 * (h / g) * polyInvMod a' c')) : ℝ)
                      else 0 := by
                rw [Finset.mul_sum, Finset.sum_filter]
                refine Finset.sum_congr rfl fun c' _ ↦ ?_
                split_ifs with hcop
                · have hca : IsCoprime c' a' := (IsCoprime.mul_right_iff.mp hcop).1
                  have hcardD := sum2_card_Dfin_ge ha0 hle ha'_m hca (h' := h / g)
                  have hcardDR : (((monicOfDegree_finite (F := F) d_d).toFinset.filter
                      (fun d ↦ a' ∣ c' * d + h / g)).card : ℝ) = q ^ (d_d - d_a') := by
                    rw [hcardD]; simp only [q]; push_cast; rfl
                  have hpsi0 : (psi2 a (resMod a' (0 * (h / g) * polyInvMod a' c')) : ℝ) = 1 := by
                    rw [zero_mul, zero_mul, resMod_zero, psi2_zero]; norm_num
                  rw [hcardDR, hpsi0, mul_one, mul_comm]
                · ring
              rw [hconst, abs_mul, abs_of_nonneg (pow_nonneg hqpos.le _)]
              exact mul_le_mul_of_nonneg_left
                (sum2_inner_bound ha hAS hd_a'_pos hd_c'_ge hratio ha'_m ha'_sqf
                  ⟨hg_mon, rfl⟩ hg_sqf hcop_a'g)
                (pow_nonneg hqpos.le _)
    -- Sum over `a' ∈ Afin_g` (`Afin_g.card ≤ q^{d_a'}`), obtaining `≤ q^{n - d_b} * InnerRHS`
    have hAcard : (Afin_g.card : ℝ) ≤ q ^ d_a' := by
      have h1 : Afin_g.card ≤ (monicOfDegree_finite (F := F) d_a').toFinset.card := Finset.card_filter_le _ _
      have h2 : (monicOfDegree_finite (F := F) d_a').toFinset.card = (2 ^ a) ^ d_a' := by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_monicOfDegree, GaloisField.card 2 a ha0]
      rw [h2] at h1
      have h1R : (Afin_g.card : ℝ) ≤ (((2 ^ a) ^ d_a' : ℕ) : ℝ) := by exact_mod_cast h1
      simpa only [q, Nat.cast_pow] using h1R
    have hcoeff_le : (Afin_g.card : ℝ) * (if d_d < d_a' then (1 : ℝ) else q ^ (d_d - d_a')) ≤ q ^ (n - d_b) := by
      by_cases hlt : d_d < d_a'
      · simp only [hlt, ↓reduceIte, mul_one]
        exact hAcard.trans (pow_le_pow_right₀ hq1 (by omega : d_a' ≤ n - d_b))
      · simp only [hlt, ↓reduceIte]
        calc (Afin_g.card : ℝ) * q ^ (d_d - d_a')
            ≤ q ^ d_a' * q ^ (d_d - d_a') := mul_le_mul_of_nonneg_right hAcard (pow_nonneg hqpos.le _)
          _ = q ^ (d_a' + (d_d - d_a')) := (pow_add q _ _).symm
          _ ≤ q ^ (n - d_b) := pow_le_pow_right₀ hq1 (by omega)
    let term_a' (a' : F[X]) : ℝ :=
      (moebius a' : ℝ) *
        ∑ c' ∈ (monicOfDegree_finite (F := F) d_c').toFinset.filter (fun c' ↦ IsCoprime c' (a' * g)),
          (moebius c' : ℝ) *
            (((monicOfDegree_finite (F := F) d_d).toFinset.filter (fun d ↦ a' ∣ c' * d + h / g)).card : ℝ)
    have hg_sum_le : |∑ a' ∈ Afin_g, term_a' a'| ≤ q ^ (n - d_b) * InnerRHS := by
      calc |∑ a' ∈ Afin_g, term_a' a'|
          ≤ ∑ a' ∈ Afin_g, |term_a' a'| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _a' ∈ Afin_g, (if d_d < d_a' then (1 : ℝ) else q ^ (d_d - d_a')) * InnerRHS :=
            Finset.sum_le_sum hper_a'
        _ = (Afin_g.card : ℝ) * ((if d_d < d_a' then (1 : ℝ) else q ^ (d_d - d_a')) * InnerRHS) := by simp
        _ = ((Afin_g.card : ℝ) * (if d_d < d_a' then (1 : ℝ) else q ^ (d_d - d_a'))) * InnerRHS := by ring
        _ ≤ q ^ (n - d_b) * InnerRHS := mul_le_mul_of_nonneg_right hcoeff_le hInner_nonneg
    exact hg_sum_le.trans (sum2_rate_algebra hq_ge hn_ge1 (by omega) hdd_le_db hsum_gt hsum_lt)
  let term_g (g : F[X]) : ℝ :=
    ∑ a' ∈ (monicOfDegree_finite (F := F) (n - d_b - g.natDegree)).toFinset.filter
        (fun a' ↦ Squarefree a' ∧ IsCoprime a' g),
      (moebius a' : ℝ) *
        ∑ c' ∈ (monicOfDegree_finite (F := F) (n - d_d - g.natDegree)).toFinset.filter
            (fun c' ↦ IsCoprime c' (a' * g)),
          (moebius c' : ℝ) *
            (((monicOfDegree_finite (F := F) d_d).toFinset.filter
                (fun d ↦ a' ∣ c' * d + h / g)).card : ℝ)
  calc |∑ g ∈ Gfin, term_g g|
      ≤ ∑ g ∈ Gfin, |term_g g| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _g ∈ Gfin, (20 * q * ((n : ℝ) + 1) ^ 2 + 2) * q ^ ((1 - 1 / 20000 : ℝ) * (n : ℝ)) :=
        Finset.sum_le_sum hper_g
    _ = (Gfin.card : ℝ) * ((20 * q * ((n : ℝ) + 1) ^ 2 + 2) * q ^ ((1 - 1 / 20000 : ℝ) * (n : ℝ))) := by simp
    _ ≤ (2 : ℝ) ^ h.natDegree * ((20 * q * ((n : ℝ) + 1) ^ 2 + 2) * q ^ ((1 - 1 / 20000 : ℝ) * (n : ℝ))) :=
        mul_le_mul_of_nonneg_right hGcard (mul_nonneg (by positivity) (Real.rpow_nonneg hqpos.le _))
    _ = ((2 : ℝ) ^ h.natDegree * (20 * q * ((n : ℝ) + 1) ^ 2 + 2)) * q ^ ((1 - 1 / 20000 : ℝ) * (n : ℝ)) := by ring

end RawQuadsAndRegion4B

/-! ## §4. Region 4C — Sum 3 Bound (`sum3_quads_bound`) -/

section Region4CSum3

section PowPartHelpers

variable {F : Type*} [Field F]

/-- Scaling by a nonzero constant does not change `powPart`. -/
private lemma powPart_C_mul {c : F} (hc : c ≠ 0) (f : F[X]) :
    powPart (C c * f) = powPart f := by
  by_cases hf : f = 0
  · subst hf; simp
  · unfold powPart
    have hnf : normalizedFactors (C c * f) = normalizedFactors f := by
      rw [normalizedFactors_mul (Polynomial.C_ne_zero.mpr hc) hf,
        normalizedFactors_of_isUnit (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)), zero_add]
    rw [hnf]

/-- Scaling by a nonzero constant does not change `sqfPart`. -/
private lemma sqfPart_C_mul {c : F} (hc : c ≠ 0) (f : F[X]) :
    sqfPart (C c * f) = sqfPart f := by
  by_cases hf : f = 0
  · subst hf; simp
  · unfold sqfPart
    have hnf : normalizedFactors (C c * f) = normalizedFactors f := by
      rw [normalizedFactors_mul (Polynomial.C_ne_zero.mpr hc) hf,
        normalizedFactors_of_isUnit (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)), zero_add]
    rw [hnf]

/-- For any nonzero `f : F[X]`, `powPart f ∣ f`. -/
private lemma powPart_dvd_self {f : F[X]} (hf : f ≠ 0) : powPart f ∣ f := by
  set c := f.leadingCoeff
  have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
  have hmon : (C c⁻¹ * f).Monic := by
    rw [mul_comm]; exact Polynomial.monic_mul_leadingCoeff_inv hf
  have hfac := sqfPart_mul_powPart hmon
  rw [powPart_C_mul (inv_ne_zero hc)] at hfac
  refine ⟨C c * sqfPart (C c⁻¹ * f), ?_⟩
  calc f = C c * (C c⁻¹ * f) := by rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
    _ = C c * (sqfPart (C c⁻¹ * f) * powPart f) := by rw [hfac]
    _ = powPart f * (C c * sqfPart (C c⁻¹ * f)) := by ring

/-- Every powerful divisor of a nonzero polynomial `f` divides `powPart f`. -/
private lemma isPowerful_dvd_powPart {f M : F[X]} (hf : f ≠ 0) (hM : IsPowerful M) (hdvd : M ∣ f) :
    M ∣ powPart f := by
  set c := f.leadingCoeff
  have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
  have hmon : (C c⁻¹ * f).Monic := by
    rw [mul_comm]; exact Polynomial.monic_mul_leadingCoeff_inv hf
  have hfac := sqfPart_mul_powPart hmon
  rw [powPart_C_mul (inv_ne_zero hc), sqfPart_C_mul (inv_ne_zero hc)] at hfac
  have hMdvd_mon : M ∣ sqfPart f * powPart f := by
    rw [hfac]; exact dvd_mul_of_dvd_right hdvd (C c⁻¹)
  have hcop : IsCoprime M (sqfPart f) := by
    by_contra hnot
    set g := EuclideanDomain.gcd M (sqfPart f)
    have hgM : g ∣ M := EuclideanDomain.gcd_dvd_left _ _
    have hgS : g ∣ sqfPart f := EuclideanDomain.gcd_dvd_right _ _
    have hgn : ¬ IsUnit g := by
      intro hu; apply hnot
      obtain ⟨u, hu'⟩ := isUnit_iff_exists_inv.mp hu
      exact ⟨EuclideanDomain.gcdA M (sqfPart f) * u, EuclideanDomain.gcdB M (sqfPart f) * u, by
        linear_combination u * (EuclideanDomain.gcd_eq_gcd_ab M (sqfPart f)).symm + hu'⟩
    have hg0 : g ≠ 0 := fun h0 ↦ hM.1.ne_zero (zero_dvd_iff.mp (h0 ▸ hgM))
    obtain ⟨P, hP_irr, hP_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hgn hg0
    set Pn := normalize P
    have hPn : Pn ∈ primes F :=
      ⟨Polynomial.monic_normalize hP_irr.ne_zero, (normalize_associated P).symm.irreducible hP_irr⟩
    have hPnM : Pn ∣ M := (normalize_associated P).dvd.trans (hP_dvd.trans hgM)
    have hPnS : Pn ∣ sqfPart f := (normalize_associated P).dvd.trans (hP_dvd.trans hgS)
    have hPn2_dvd : Pn ^ 2 ∣ sqfPart f * powPart f := (hM.2 Pn hPn hPnM).trans hMdvd_mon
    have hPn_not_pow : ¬ Pn ∣ powPart f := by
      intro hpow
      have hcopSP := isCoprime_sqfPart_powPart f
      exact hPn.2.not_isUnit (hcopSP.isUnit_of_dvd' hPnS hpow)
    have hcop_P2_pow : IsCoprime (Pn ^ 2) (powPart f) := by
      have h1 : IsCoprime Pn (powPart f) := (dvd_or_isCoprime_of_mem_primes hPn (powPart f)).resolve_left hPn_not_pow
      exact h1.pow_left
    have hPn2_S : Pn * Pn ∣ sqfPart f := by
      rw [← pow_two]; exact hcop_P2_pow.dvd_of_dvd_mul_right hPn2_dvd
    exact hPn.2.not_isUnit (sqfPart_squarefree f Pn hPn2_S)
  exact hcop.dvd_of_dvd_mul_left hMdvd_mon

/-- Divisibility monotonicity of `powPart`. -/
private lemma powPart_dvd_of_dvd {f g : F[X]} (hf : f ≠ 0) (hg : g ≠ 0) (hdvd : f ∣ g) :
    powPart f ∣ powPart g :=
  isPowerful_dvd_powPart hg (powPart_isPowerful f) ((powPart_dvd_self hf).trans hdvd)

/-- Degree monotonicity of `powPart`. -/
private lemma natDegree_powPart_le_of_dvd {f g : F[X]} (hf : f ≠ 0) (hg : g ≠ 0) (hdvd : f ∣ g) :
    (powPart f).natDegree ≤ (powPart g).natDegree :=
  Polynomial.natDegree_le_of_dvd (powPart_dvd_of_dvd hf hg hdvd) (powPart_monic g).ne_zero

/-- Multiplicative sub-additivity of `powPart`: `powPart (f * g) ∣ (normalize f) ^ 2 * powPart g`. -/
private lemma powPart_mul_dvd_sq_mul {f g : F[X]} (hf : f ≠ 0) (hg : g ≠ 0) :
    powPart (f * g) ∣ normalize f ^ 2 * powPart g := by
  set P := powPart (f * g)
  have hP_pow : IsPowerful P := powPart_isPowerful (f * g)
  have hP_dvd_fg : P ∣ f * g := powPart_dvd_self (mul_ne_zero hf hg)
  set c := g.leadingCoeff
  have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg
  have hg_mon : (C c⁻¹ * g).Monic := by rw [mul_comm]; exact Polynomial.monic_mul_leadingCoeff_inv hg
  have hg_fac : sqfPart g * powPart g = C c⁻¹ * g := by
    rw [← sqfPart_C_mul (inv_ne_zero hc), ← powPart_C_mul (inv_ne_zero hc)]
    exact sqfPart_mul_powPart hg_mon
  set fn := normalize f
  have hfn_mon : fn.Monic := Polynomial.monic_normalize hf
  have hfn_assoc : Associated fn f := normalize_associated f
  have hP_dvd_prod : P ∣ fn * sqfPart g * powPart g := by
    have h1 : P ∣ fn * (C c⁻¹ * g) := by
      have h2 : Associated (fn * (C c⁻¹ * g)) (f * g) := by
        refine (hfn_assoc.mul_right _).trans ?_
        refine ⟨(Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)).unit, ?_⟩
        calc f * (C c⁻¹ * g) * ↑(Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)).unit
            = f * ((C c⁻¹ * C c) * g) := by simp; ring
          _ = f * g := by rw [← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
      exact hP_dvd_fg.trans h2.symm.dvd
    rwa [← hg_fac, ← mul_assoc] at h1
  -- Split `u = normalize (gcd P (sqfPart g))`
  set d := EuclideanDomain.gcd P (sqfPart g)
  have hd_ne : d ≠ 0 := fun h0 ↦ hP_pow.1.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
  set u := normalize d
  have hu_mon : u.Monic := Polynomial.monic_normalize hd_ne
  have hu_dvd_P : u ∣ P := (normalize_associated d).dvd.trans (EuclideanDomain.gcd_dvd_left _ _)
  have hu_dvd_S : u ∣ sqfPart g := (normalize_associated d).dvd.trans (EuclideanDomain.gcd_dvd_right _ _)
  have hu_sqf : Squarefree u := (sqfPart_squarefree g).squarefree_of_dvd hu_dvd_S
  -- Show `u ∣ fn`: every prime dividing `u` divides `fn` (else `Q ^ 2 ∣ g`, impossible since `Q ∣ sqfPart g`)!
  have hu_dvd_fn : u ∣ fn := by
    have hprod : u = ∏ Q ∈ (normalizedFactors u).toFinset, Q := by
      have hnd := (squarefree_iff_nodup_normalizedFactors hu_mon.ne_zero).mp hu_sqf
      rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnd,
        Multiset.map_id', prod_normalizedFactors_eq hu_mon.ne_zero, hu_mon.normalize_eq_self]
    rw [hprod]
    have hrel : ∀ Q ∈ (normalizedFactors u).toFinset, Q ∣ fn := by
      intro Q hQ
      have hQmem := Multiset.mem_toFinset.mp hQ
      have hQ_irr := irreducible_of_normalized_factor Q hQmem
      have hQ_mon : Q.Monic := by
        rw [← normalize_normalized_factor Q hQmem]; exact Polynomial.monic_normalize hQ_irr.ne_zero
      have hQpr : Q ∈ primes F := ⟨hQ_mon, hQ_irr⟩
      have hQu : Q ∣ u := dvd_of_mem_normalizedFactors hQmem
      have hQP : Q ∣ P := hQu.trans hu_dvd_P
      have hQS : Q ∣ sqfPart g := hQu.trans hu_dvd_S
      have hQ2_dvd : Q ^ 2 ∣ fn * (sqfPart g * powPart g) := by
        rw [← mul_assoc]; exact (hP_pow.2 Q hQpr hQP).trans hP_dvd_prod
      by_contra hnotfn
      have hcop_fn : IsCoprime Q fn := (dvd_or_isCoprime_of_mem_primes hQpr fn).resolve_left hnotfn
      have hQ2_g : Q ^ 2 ∣ sqfPart g * powPart g := hcop_fn.pow_left.dvd_of_dvd_mul_left hQ2_dvd
      have hQ_not_pow : ¬ Q ∣ powPart g := fun hpow ↦
        hQpr.2.not_isUnit ((isCoprime_sqfPart_powPart g).isUnit_of_dvd' hQS hpow)
      have hcop_pow : IsCoprime Q (powPart g) := (dvd_or_isCoprime_of_mem_primes hQpr _).resolve_left hQ_not_pow
      have hQ2_S : Q * Q ∣ sqfPart g := by rw [← pow_two]; exact hcop_pow.pow_left.dvd_of_dvd_mul_right hQ2_g
      exact hQpr.2.not_isUnit (sqfPart_squarefree g Q hQ2_S)
    -- Product of distinct primes dividing `fn` divides `fn`
    have hprod_dvd : ∀ s : Finset F[X], (∀ Q ∈ s, Q ∈ primes F ∧ Q ∣ fn) → (∏ Q ∈ s, Q) ∣ fn := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert Q s hQs ih =>
        intro hs
        have hQ := hs Q (Finset.mem_insert_self _ _)
        have hs' : ∀ R ∈ s, R ∈ primes F ∧ R ∣ fn := fun R hR ↦ hs R (Finset.mem_insert_of_mem hR)
        rw [Finset.prod_insert hQs]
        have hcop_Qs : IsCoprime Q (∏ R ∈ s, R) := IsCoprime.prod_right fun R hR ↦
          isCoprime_of_mem_primes_ne hQ.1 (hs' R hR).1 (fun heq ↦ hQs (heq ▸ hR))
        exact hcop_Qs.mul_dvd hQ.2 (ih hs')
    refine hprod_dvd _ fun Q hQ ↦ ?_
    have hQmem := Multiset.mem_toFinset.mp hQ
    have hQ_irr := irreducible_of_normalized_factor Q hQmem
    have hQ_mon : Q.Monic := by
      rw [← normalize_normalized_factor Q hQmem]; exact Polynomial.monic_normalize hQ_irr.ne_zero
    exact ⟨⟨hQ_mon, hQ_irr⟩, hrel Q hQ⟩
  -- Divide `P` and `sqfPart g` by `u`; then `P / u` is coprime to `sqfPart g / u`, hence divides `fn * powPart g`!
  set P' := P / u
  set S' := sqfPart g / u
  have hP_eq : u * P' = P := EuclideanDomain.mul_div_cancel' hu_mon.ne_zero hu_dvd_P
  have hS_eq : u * S' = sqfPart g := EuclideanDomain.mul_div_cancel' hu_mon.ne_zero hu_dvd_S
  have hcop_P'S' : IsCoprime P' S' := by
    obtain ⟨v, hv⟩ := (normalize_associated d).symm
    refine ⟨EuclideanDomain.gcdA P (sqfPart g) * (v : F[X]),
      EuclideanDomain.gcdB P (sqfPart g) * (v : F[X]), mul_left_cancel₀ hu_mon.ne_zero ?_⟩
    have hab := EuclideanDomain.gcd_eq_gcd_ab P (sqfPart g)
    calc u * (EuclideanDomain.gcdA P (sqfPart g) * (v : F[X]) * P' +
          EuclideanDomain.gcdB P (sqfPart g) * (v : F[X]) * S')
        = ((u * P') * EuclideanDomain.gcdA P (sqfPart g) +
            (u * S') * EuclideanDomain.gcdB P (sqfPart g)) * (v : F[X]) := by ring
      _ = (P * EuclideanDomain.gcdA P (sqfPart g) + sqfPart g * EuclideanDomain.gcdB P (sqfPart g)) *
            (v : F[X]) := by rw [hP_eq, hS_eq]
      _ = d * (v : F[X]) := by rw [← hab]
      _ = u := hv
      _ = u * 1 := (mul_one u).symm
  have hP'_dvd : P' ∣ S' * (fn * powPart g) := by
    have h1 : u * P' ∣ u * (S' * (fn * powPart g)) := by
      rw [hP_eq, show u * (S' * (fn * powPart g)) = fn * (u * S') * powPart g by ring, hS_eq]
      exact hP_dvd_prod
    exact (mul_dvd_mul_iff_left hu_mon.ne_zero).mp h1
  have hP'_dvd_fn_pow : P' ∣ fn * powPart g := hcop_P'S'.dvd_of_dvd_mul_left hP'_dvd
  calc P = u * P' := hP_eq.symm
    _ ∣ fn * (fn * powPart g) := mul_dvd_mul hu_dvd_fn hP'_dvd_fn_pow
    _ = fn ^ 2 * powPart g := by ring

/-- Degree sub-additivity of `powPart`: `(powPart (f * g)).natDegree ≤ 2 * f.natDegree + (powPart g).natDegree`. -/
private lemma natDegree_powPart_mul_le {f g : F[X]} (hf : f ≠ 0) (hg : g ≠ 0) :
    (powPart (f * g)).natDegree ≤ 2 * f.natDegree + (powPart g).natDegree := by
  have hfn_mon : (normalize f).Monic := Polynomial.monic_normalize hf
  have hfn_deg : (normalize f).natDegree = f.natDegree := by
    have h1 := Polynomial.natDegree_le_of_dvd (normalize_associated f).dvd hf
    have h2 := Polynomial.natDegree_le_of_dvd (normalize_associated f).symm.dvd hfn_mon.ne_zero
    omega
  have hne : normalize f ^ 2 * powPart g ≠ 0 :=
    mul_ne_zero (hfn_mon.pow 2).ne_zero (powPart_monic g).ne_zero
  calc (powPart (f * g)).natDegree
      ≤ (normalize f ^ 2 * powPart g).natDegree :=
        Polynomial.natDegree_le_of_dvd (powPart_mul_dvd_sq_mul hf hg) hne
    _ = (normalize f ^ 2).natDegree + (powPart g).natDegree :=
        Polynomial.natDegree_mul (hfn_mon.pow 2).ne_zero (powPart_monic g).ne_zero
    _ = 2 * f.natDegree + (powPart g).natDegree := by
        rw [hfn_mon.natDegree_pow, hfn_deg]

/-- Field automorphisms preserve `powPart` (commute with `Polynomial.map e.toRingHom`). -/
private lemma powPart_map_ringEquiv {f : F[X]} (hf : f ≠ 0) (e : F ≃+* F) :
    powPart (f.map e.toRingHom) = (powPart f).map e.toRingHom := by
  set φ : F[X] ≃+* F[X] := Polynomial.mapEquiv e
  have hφ_app : ∀ p : F[X], φ p = p.map e.toRingHom := fun _ ↦ rfl
  have hφ_mon : ∀ {p : F[X]}, p.Monic → (φ p).Monic := fun hp ↦ hp.map e.toRingHom
  have hφ_irr : ∀ {p : F[X]}, Irreducible p → Irreducible (φ p) := fun hp ↦
    (MulEquiv.irreducible_iff φ.toMulEquiv).mpr hp
  have hφ_pr : ∀ {P : F[X]}, P ∈ primes F → φ P ∈ primes F := fun hP ↦ ⟨hφ_mon hP.1, hφ_irr hP.2⟩
  set c := f.leadingCoeff
  have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
  have hf_mon : (C c⁻¹ * f).Monic := by rw [mul_comm]; exact Polynomial.monic_mul_leadingCoeff_inv hf
  have hfac : C c⁻¹ * f = sqfPart f * powPart f := by
    rw [← sqfPart_C_mul (inv_ne_zero hc), ← powPart_C_mul (inv_ne_zero hc)]
    exact (sqfPart_mul_powPart hf_mon).symm
  have hφ_fac : φ (C c⁻¹ * f) = φ (sqfPart f) * φ (powPart f) := by rw [hfac, map_mul]
  have hS_sqf : Squarefree (φ (sqfPart f)) := by
    intro d hd
    have hd' : φ.symm d * φ.symm d ∣ sqfPart f := by
      obtain ⟨q, hq⟩ := hd
      refine ⟨φ.symm q, ?_⟩
      have := congrArg φ.symm hq
      simpa [map_mul] using this
    have hu := sqfPart_squarefree f (φ.symm d) hd'
    simpa using hu.map φ.toRingHom
  have hP_pow : IsPowerful (φ (powPart f)) := by
    refine ⟨hφ_mon (powPart_monic f), fun Q hQ hQdvd ↦ ?_⟩
    have hQ' : φ.symm Q ∈ primes F :=
      ⟨hQ.1.map e.symm.toRingHom, (MulEquiv.irreducible_iff φ.symm.toMulEquiv).mpr hQ.2⟩
    have hQ'_dvd : φ.symm Q ∣ powPart f := by
      obtain ⟨q, hq⟩ := hQdvd
      refine ⟨φ.symm q, ?_⟩
      have := congrArg φ.symm hq
      simpa [map_mul] using this
    have h2 := (powPart_isPowerful f).2 (φ.symm Q) hQ' hQ'_dvd
    obtain ⟨q, hq⟩ := h2
    refine ⟨φ q, ?_⟩
    have := congrArg φ hq
    simpa [map_mul, map_pow] using this
  have hcop : IsCoprime (φ (sqfPart f)) (φ (powPart f)) := by
    obtain ⟨u, v, huv⟩ := isCoprime_sqfPart_powPart f
    refine ⟨φ u, φ v, ?_⟩
    have := congrArg φ huv
    simpa [map_add, map_mul] using this
  have huniq := (sqfPart_powPart_unique hφ_fac (hφ_mon (sqfPart_monic f)) hS_sqf hP_pow hcop).2
  have hφ_C : φ (C c⁻¹ * f) = C (e c⁻¹) * f.map e.toRingHom := by
    simp [hφ_app, Polynomial.map_mul, Polynomial.map_C]
  have hec_ne : e c⁻¹ ≠ 0 := (map_ne_zero_iff e.toRingHom e.injective).mpr (inv_ne_zero hc)
  rw [hφ_C, powPart_C_mul hec_ne] at huniq
  exact huniq.symm

/-- In characteristic 2 over a finite field, `evenPart (p ^ 2) = p.map (frobeniusEquiv F 2).toRingHom`. -/
private lemma evenPart_sq_eq_map_frobenius [Finite F] [CharP F 2] (p : F[X]) :
    evenPart (p ^ 2) = p.map (frobeniusEquiv F 2).toRingHom := by
  ext j
  rw [coeff_evenPart, Polynomial.coeff_map, coeff_sq_even]
  rfl

/-- **Key Sum 3 powerful-part bridge:** if `d = g * M` and `a = g * r` (`g ≠ 0`) and
`Q_u = evenPart (M * r' + M' * r) ≠ 0`, then
`(powPart (C Q_u.leadingCoeff⁻¹ * Q_u)).natDegree ≤ (powPart (wronskianSqrt d a)).natDegree`. -/
private lemma natDegree_powPart_Qu_le_wronskianSqrt [Finite F] [CharP F 2]
    {g M r : F[X]} (hg : g ≠ 0)
    (hQu_ne : evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r) ≠ 0) :
    let Q_u := evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r)
    (powPart (C Q_u.leadingCoeff⁻¹ * Q_u)).natDegree ≤
      (powPart (wronskianSqrt (g * M) (g * r))).natDegree := by
  dsimp only
  set Q_u := evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r)
  have hc : Q_u.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQu_ne
  rw [powPart_C_mul (inv_ne_zero hc)]
  have hQu_eq : Q_u = (wronskianSqrt M r).map (frobeniusEquiv F 2).toRingHom := by
    have h1 : M * Polynomial.derivative r + Polynomial.derivative M * r = (wronskianSqrt M r) ^ 2 :=
      (wronskianSqrt_sq M r).symm
    change evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r) = _
    rw [h1, evenPart_sq_eq_map_frobenius]
  have hW_ne : wronskianSqrt M r ≠ 0 := by
    intro h0; apply hQu_ne; rw [hQu_eq, h0, Polynomial.map_zero]
  have hdeg_frob : (powPart Q_u).natDegree = (powPart (wronskianSqrt M r)).natDegree := by
    rw [hQu_eq, powPart_map_ringEquiv hW_ne (frobeniusEquiv F 2),
      Polynomial.natDegree_map_eq_of_injective (show Function.Injective (frobeniusEquiv F 2).toRingHom from
        (frobeniusEquiv F 2).injective)]
  have hW_fac : wronskianSqrt (g * M) (g * r) = g * wronskianSqrt M r := by
    apply poly_sq_injective
    rw [mul_pow, wronskianSqrt_sq, wronskianSqrt_sq, wronskian_eq_derivative_mul,
      wronskian_eq_derivative_mul, show (g * M) * (g * r) = g ^ 2 * (M * r) by ring,
      Polynomial.derivative_mul, derivative_sq_eq_zero, zero_mul, zero_add]
  rw [hdeg_frob, hW_fac]
  exact natDegree_powPart_le_of_dvd hW_ne (mul_ne_zero hg hW_ne) (dvd_mul_left _ _)

end PowPartHelpers

section Sum3ExceptionalMeasures

/-- **Symmetry bound on `powPart b` in `sum3Quads`:**
for `4 ≤ |F|` and `d_b + d_d ≤ n`, at most `4 * |F| ^ (n - r₀ / 2)` quadruples in `sum3Quads`
have `(powPart b).natDegree ≥ r₀`. -/
private lemma ncard_sum3_powPart_b_ge_le {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (hq : 4 ≤ Fintype.card F) {h : F[X]} {n d_b d_d : ℕ} (hsum : d_b + d_d ≤ n) (r₀ : ℕ) :
    (Set.ncard {q ∈ sum3Quads F h n d_b d_d | r₀ ≤ (powPart q.2.1).natDegree} : ℝ) ≤
      4 * (Fintype.card F : ℝ) ^ ((n : ℝ) - (r₀ : ℝ) / 2) := by
  let S₁ := {q ∈ sum3Quads F h n d_b d_d | r₀ ≤ (powPart q.2.1).natDegree}
  let S₂ := {q ∈ sum3Quads F h n d_d d_b | r₀ ≤ (powPart q.2.2.2).natDegree}
  have hS₂_fin : S₂.Finite := (sum3Quads_finite h n d_d d_b).subset fun _ hx ↦ hx.1
  have hmaps : Set.MapsTo (fun q : F[X] × F[X] × F[X] × F[X] ↦ (q.2.2.1, q.2.2.2, q.1, q.2.1)) S₁ S₂ := by
    rintro ⟨a, b, c, d⟩ ⟨⟨ha, hb, hc, hd, heq, hcop⟩, hrb⟩
    refine ⟨⟨hc, hd, ha, hb, ?_, hcop.symm⟩, hrb⟩
    calc c * d + h = (a * b + h) + h := by rw [← heq]
      _ = a * b + (h + h) := by ring
      _ = a * b := by rw [CharTwo.add_self_eq_zero, add_zero]
  have hinj : Set.InjOn (fun q : F[X] × F[X] × F[X] × F[X] ↦ (q.2.2.1, q.2.2.2, q.1, q.2.1)) S₁ := by
    rintro ⟨a₁, b₁, c₁, d₁⟩ _ ⟨a₂, b₂, c₂, d₂⟩ _ heq
    have h1 : c₁ = c₂ := congrArg Prod.fst heq
    have h2 : d₁ = d₂ := congrArg (fun p ↦ p.2.1) heq
    have h3 : a₁ = a₂ := congrArg (fun p ↦ p.2.2.1) heq
    have h4 : b₁ = b₂ := congrArg (fun p ↦ p.2.2.2) heq
    subst h1 h2 h3 h4; rfl
  have hle : (Set.ncard S₁ : ℝ) ≤ (Set.ncard S₂ : ℝ) := by
    exact_mod_cast Set.ncard_le_ncard_of_injOn _ hmaps hinj hS₂_fin
  exact hle.trans (ncard_sum3_powPart_d_ge_le hq (by omega : d_d + d_b ≤ n) r₀)

/-- **`E_Q2` powerful-part measure bound on `wronskianSqrt b c` in `sum3Quads`:**
when `d_b ≤ d_d`, `d_b + d_d ≤ n`, and `4 ≤ r_cut`, the number of quadruples in `sum3Quads`
with `(powPart b).natDegree < r_cut / 4` and `r_cut ≤ (powPart (wronskianSqrt b c)).natDegree`
is at most `10 * q ^ h.natDegree * q ^ (n - 3 * r_cut / 8)`. -/
private lemma ncard_sum3_powPart_Q2_ge_le {a : ℕ} (ha : 19 ≤ a)
    {h : (GaloisField 2 a)[X]} (hh : h ≠ 0)
    {n d_b d_d : ℕ} (hbd : d_b ≤ d_d) (hsum : d_b + d_d ≤ n)
    {r_cut : ℕ} (hr : 4 ≤ r_cut) :
    let F := GaloisField 2 a
    let q : ℝ := ((2 ^ a : ℕ) : ℝ)
    (Set.ncard {q ∈ sum3Quads F h n d_b d_d |
        (powPart q.2.1).natDegree < r_cut / 4 ∧
        r_cut ≤ (powPart (wronskianSqrt q.2.1 q.2.2.1)).natDegree} : ℝ) ≤
      10 * q ^ h.natDegree * q ^ ((n : ℝ) - 3 * (r_cut : ℝ) / 8) := by
  dsimp only
  let F := GaloisField 2 a
  let : Fintype F := Fintype.ofFinite F
  have ha0 : a ≠ 0 := by omega
  have hcard : Nat.card F = 2 ^ a := GaloisField.card 2 a ha0
  have hq4 : 4 ≤ Nat.card F := by
    rw [hcard]; exact le_trans (by decide : 4 ≤ 2 ^ 19) (Nat.pow_le_pow_right (by decide) ha)
  set q : ℝ := ((2 ^ a : ℕ) : ℝ)
  have hq_eq : (Nat.card F : ℝ) = q := by rw [hcard]
  have hqpos : (0 : ℝ) < q := by simp only [q]; positivity
  have hq1 : (1 : ℝ) ≤ q := by simp only [q]; exact_mod_cast (Nat.one_le_pow a 2 (by decide))
  set N : ℕ := n - d_d
  set t : ℕ := r_cut - r_cut / 4
  have ht_pos : 1 ≤ t := by omega
  set S := {q ∈ sum3Quads F h n d_b d_d |
    (powPart q.2.1).natDegree < r_cut / 4 ∧
    r_cut ≤ (powPart (wronskianSqrt q.2.1 q.2.2.1)).natDegree}
  set Bfin := (monicOfDegree_finite (F := F) d_b).toFinset.filter (fun b ↦ (powPart b).natDegree < r_cut / 4)
  -- For fixed `b ∈ Bfin`, bound the number of `c ∈ monicOfDegree F N` with `r_cut ≤ (powPart (wronskianSqrt b c)).natDegree`!
  have hC_bound : ∀ b ∈ Bfin,
      (Set.ncard {c ∈ monicOfDegree F N | r_cut ≤ (powPart (wronskianSqrt b c)).natDegree} : ℝ) ≤
        10 * q ^ ((N : ℝ) - (t : ℝ) / 2) := by
    intro b hb_mem
    obtain ⟨hb_m0, hb_pow⟩ := Finset.mem_filter.mp hb_mem
    have hb_m : b ∈ monicOfDegree F d_b := (monicOfDegree_finite _).mem_toFinset.mp hb_m0
    obtain ⟨g_b, b_til, hgb_mon, hbt_mon, hbt_sqf, hb_eq, _, hdeg_sum, hgb_le⟩ :=
      exists_sq_mul_squarefree hb_m.1
    set d_bt := b_til.natDegree
    have hb_deg := hb_m.2
    have hdbt_le : d_bt ≤ N := by omega
    have hbt_mem : b_til ∈ monicOfDegree F d_bt := ⟨hbt_mon, rfl⟩
    set K : ℕ := (N + d_bt) / 2
    have hKN : K ≤ N := by omega
    have hsub_t : {c ∈ monicOfDegree F N | r_cut ≤ (powPart (wronskianSqrt b c)).natDegree} ⊆
        {c ∈ monicOfDegree F N | t ≤ (powPart (wronskianSqrt b_til c)).natDegree} := by
      intro c ⟨hc_m, hrc⟩
      refine ⟨hc_m, ?_⟩
      have hW_eq : wronskianSqrt b c = g_b * wronskianSqrt b_til c := by
        rw [hb_eq]; unfold wronskianSqrt; rw [wronskian_mul_sq, polySqrt_mul_sq _ _ (wronskian_even b_til c)]
      have hWt_ne : wronskianSqrt b_til c ≠ 0 := by
        intro h0
        have hW0 : wronskianSqrt b c = 0 := by rw [hW_eq, h0, mul_zero]
        rw [hW0, powPart_zero, Polynomial.natDegree_one] at hrc; omega
      have hmul_le := natDegree_powPart_mul_le hgb_mon.ne_zero hWt_ne
      rw [← hW_eq] at hmul_le
      omega
    have hfin_t : ({c ∈ monicOfDegree F N | t ≤ (powPart (wronskianSqrt b_til c)).natDegree}).Finite :=
      (monicOfDegree_finite N).subset fun _ hx ↦ hx.1
    calc (Set.ncard {c ∈ monicOfDegree F N | r_cut ≤ (powPart (wronskianSqrt b c)).natDegree} : ℝ)
        ≤ (Set.ncard {c ∈ monicOfDegree F N | t ≤ (powPart (wronskianSqrt b_til c)).natDegree} : ℝ) := by
          exact_mod_cast Set.ncard_le_ncard hsub_t hfin_t
      _ ≤ 10 * q ^ ((N : ℝ) - (t : ℝ) / 2) := by
          rcases Nat.even_or_odd (N - d_bt) with heven | hodd
          · -- Even parity: `Q ∈ degreeLT F K`, `Q ≠ 0`, uniform fiber size `q ^ (N - K)`
            let Qset : Set F[X] := {Q : F[X] | Q.degree < (K : ℕ) ∧ t ≤ (powPart Q).natDegree}
            have hQfin : Qset.Finite := (finite_degree_lt (F := F) K).subset fun _ hx ↦ hx.1
            let Qfin : Finset F[X] := hQfin.toFinset
            have hcover : {c ∈ monicOfDegree F N | t ≤ (powPart (wronskianSqrt b_til c)).natDegree} ⊆
                ⋃ Q ∈ (Qfin : Set F[X]), {c ∈ monicOfDegree F N | wronskianSqrt b_til c = Q} := by
              intro c ⟨hc_m, htc⟩
              have hQdeg := wronskianSqrt_degree_lt_of_even hbt_mem hc_m hdbt_le heven
              exact Set.mem_iUnion₂.mpr ⟨wronskianSqrt b_til c, hQfin.mem_toFinset.mpr ⟨hQdeg, htc⟩, hc_m, rfl⟩
            have hdiv_eq : (N - d_bt) / 2 = N - K := by obtain ⟨r, hr⟩ := heven; omega
            have hnat : Set.ncard {c ∈ monicOfDegree F N | t ≤ (powPart (wronskianSqrt b_til c)).natDegree} ≤
                Set.ncard Qset * Nat.card F ^ (N - K) := by
              calc Set.ncard _
                  ≤ Set.ncard (⋃ Q ∈ (Qfin : Set F[X]), {c ∈ monicOfDegree F N | wronskianSqrt b_til c = Q}) :=
                    Set.ncard_le_ncard hcover (Qfin.finite_toSet.biUnion fun _ _ ↦
                      (monicOfDegree_finite N).subset fun _ hx ↦ hx.1)
                _ ≤ ∑ Q ∈ Qfin, Set.ncard {c ∈ monicOfDegree F N | wronskianSqrt b_til c = Q} :=
                    ncard_biUnion_finset_le' Qfin _ fun _ _ ↦ (monicOfDegree_finite N).subset fun _ hx ↦ hx.1
                _ = ∑ _Q ∈ Qfin, Nat.card F ^ (N - K) := by
                    refine Finset.sum_congr rfl fun Q hQ ↦ ?_
                    rw [ncard_fiber_wronskianSqrt_even hbt_mem hbt_sqf hdbt_le heven
                      (hQfin.mem_toFinset.mp hQ).1, hdiv_eq]
                _ = Set.ncard Qset * Nat.card F ^ (N - K) := by
                    rw [Finset.sum_const, smul_eq_mul, ← Set.ncard_coe_finset, hQfin.coe_toFinset]
            have hQ_le : (Set.ncard Qset : ℝ) ≤ 10 * q ^ ((K : ℝ) - (t : ℝ) / 2) := by
              by_cases hK0 : K = 0
              · have hemp : Qset = ∅ := by
                  ext Q; simp only [Qset, hK0, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
                  intro hdeg htQ
                  have hQ0 : Q = 0 := by
                    by_contra hne
                    rw [Polynomial.degree_eq_natDegree hne] at hdeg
                    exact absurd hdeg (by simp)
                  rw [hQ0, powPart_zero, Polynomial.natDegree_one] at htQ; omega
                rw [hemp, Set.ncard_empty, Nat.cast_zero]; positivity
              · have hK1 : 1 ≤ K := Nat.pos_of_ne_zero hK0
                set Qset' : Set F[X] := {Q : F[X] | Q ≠ 0 ∧ Q.natDegree ≤ K - 1 ∧
                    t ≤ (powPart (C Q.leadingCoeff⁻¹ * Q)).natDegree}
                have hsubQ : Qset ⊆ Qset' := by
                  intro Q ⟨hdeg, htQ⟩
                  have hQne : Q ≠ 0 := by
                    intro h0; rw [h0, powPart_zero, Polynomial.natDegree_one] at htQ; omega
                  have hdeg' : Q.natDegree < K := by rwa [Polynomial.degree_eq_natDegree hQne, Nat.cast_lt] at hdeg
                  refine ⟨hQne, by omega, ?_⟩
                  rwa [powPart_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hQne))]
                have hfinQ : Qset'.Finite :=
                  (finite_degree_lt K).subset fun Q ⟨hQne, hle, _⟩ ↦ by
                    change Q.degree < (K : WithBot ℕ)
                    rw [Polynomial.degree_eq_natDegree hQne]; exact_mod_cast (by omega : Q.natDegree < K)
                have h1 : (Set.ncard Qset : ℝ) ≤ (Set.ncard Qset' : ℝ) := by
                  exact_mod_cast Set.ncard_le_ncard hsubQ hfinQ
                have h2 := ncard_poly_powPart_ge_le hq4 (K - 1) t
                rw [hq_eq, Nat.cast_sub hK1, Nat.cast_one, sub_add_cancel] at h2
                exact h1.trans h2
            calc (Set.ncard _ : ℝ)
                ≤ (Set.ncard Qset : ℝ) * q ^ (N - K) := by rw [← hq_eq]; exact_mod_cast hnat
              _ ≤ (10 * q ^ ((K : ℝ) - (t : ℝ) / 2)) * q ^ (N - K) :=
                  mul_le_mul_of_nonneg_right hQ_le (pow_nonneg hqpos.le _)
              _ = 10 * q ^ ((N : ℝ) - (t : ℝ) / 2) := by
                  rw [← Real.rpow_natCast q (N - K), mul_assoc, ← Real.rpow_add hqpos]
                  congr 2; rw [Nat.cast_sub hKN]; ring
          · -- Odd parity: `Q ∈ monicOfDegree F K`, uniform fiber size `q ^ (N - K)`
            have hKeq : (N + d_bt - 1) / 2 = K := by obtain ⟨r, hr⟩ := hodd; omega
            have hdiv_eq : (N - d_bt + 1) / 2 = N - K := by obtain ⟨r, hr⟩ := hodd; omega
            let Qset : Set F[X] := {Q ∈ monicOfDegree F K | t ≤ (powPart Q).natDegree}
            have hQfin : Qset.Finite := (monicOfDegree_finite K).subset fun _ hx ↦ hx.1
            let Qfin : Finset F[X] := hQfin.toFinset
            have hcover : {c ∈ monicOfDegree F N | t ≤ (powPart (wronskianSqrt b_til c)).natDegree} ⊆
                ⋃ Q ∈ (Qfin : Set F[X]), {c ∈ monicOfDegree F N | wronskianSqrt b_til c = Q} := by
              intro c ⟨hc_m, htc⟩
              have hQmon := wronskianSqrt_mem_monicOfDegree_of_odd hbt_mem hc_m hdbt_le hodd
              rw [hKeq] at hQmon
              exact Set.mem_iUnion₂.mpr ⟨wronskianSqrt b_til c, hQfin.mem_toFinset.mpr ⟨hQmon, htc⟩, hc_m, rfl⟩
            have hnat : Set.ncard {c ∈ monicOfDegree F N | t ≤ (powPart (wronskianSqrt b_til c)).natDegree} ≤
                Set.ncard Qset * Nat.card F ^ (N - K) := by
              calc Set.ncard _
                  ≤ Set.ncard (⋃ Q ∈ (Qfin : Set F[X]), {c ∈ monicOfDegree F N | wronskianSqrt b_til c = Q}) :=
                    Set.ncard_le_ncard hcover (Qfin.finite_toSet.biUnion fun _ _ ↦
                      (monicOfDegree_finite N).subset fun _ hx ↦ hx.1)
                _ ≤ ∑ Q ∈ Qfin, Set.ncard {c ∈ monicOfDegree F N | wronskianSqrt b_til c = Q} :=
                    ncard_biUnion_finset_le' Qfin _ fun _ _ ↦ (monicOfDegree_finite N).subset fun _ hx ↦ hx.1
                _ = ∑ _Q ∈ Qfin, Nat.card F ^ (N - K) := by
                    refine Finset.sum_congr rfl fun Q hQ ↦ ?_
                    have hQmon : Q ∈ monicOfDegree F ((N + d_bt - 1) / 2) := by
                      rw [hKeq]; exact (hQfin.mem_toFinset.mp hQ).1
                    rw [ncard_fiber_wronskianSqrt_odd hbt_mem hbt_sqf hdbt_le hodd hQmon, hdiv_eq]
                _ = Set.ncard Qset * Nat.card F ^ (N - K) := by
                    rw [Finset.sum_const, smul_eq_mul, ← Set.ncard_coe_finset, hQfin.coe_toFinset]
            have hQ_le : (Set.ncard Qset : ℝ) ≤ 10 * q ^ ((K : ℝ) - (t : ℝ) / 2) := by
              have h1 := ncard_monic_powPart_ge_le (F := F) hq4 K t
              rw [hq_eq] at h1
              exact h1.trans (by linarith [Real.rpow_nonneg hqpos.le ((K : ℝ) - (t : ℝ) / 2)])
            calc (Set.ncard _ : ℝ)
                ≤ (Set.ncard Qset : ℝ) * q ^ (N - K) := by rw [← hq_eq]; exact_mod_cast hnat
              _ ≤ (10 * q ^ ((K : ℝ) - (t : ℝ) / 2)) * q ^ (N - K) :=
                  mul_le_mul_of_nonneg_right hQ_le (pow_nonneg hqpos.le _)
              _ = 10 * q ^ ((N : ℝ) - (t : ℝ) / 2) := by
                  rw [← Real.rpow_natCast q (N - K), mul_assoc, ← Real.rpow_add hqpos]
                  congr 2; rw [Nat.cast_sub hKN]; ring
  -- For fixed `(b, c)`, count `(a, d)` with `(a, b, c, d) ∈ sum3Quads F h n d_b d_d`: at most `(2 ^ a) ^ (d_d - d_b + h.natDegree)`!
  have hAD_bound : ∀ b ∈ monicOfDegree F d_b, ∀ c ∈ monicOfDegree F N,
      Set.ncard {q ∈ sum3Quads F h n d_b d_d | q.2.1 = b ∧ q.2.2.1 = c} ≤
        (2 ^ a) ^ (d_d - d_b + h.natDegree) := by
    intro b hb_m c hc_m
    set g_bc := normalize (EuclideanDomain.gcd b c)
    have hgc_ne : EuclideanDomain.gcd b c ≠ 0 :=
      fun h0 ↦ hb_m.1.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
    have hg_mon : g_bc.Monic := Polynomial.monic_normalize hgc_ne
    have hg_dvd_b : g_bc ∣ b := (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_left _ _)
    have hg_dvd_c : g_bc ∣ c := (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_right _ _)
    by_cases hgh : g_bc ∣ h
    · set b' := b / g_bc
      set c' := c / g_bc
      set h' := h / g_bc
      have hb_eq : g_bc * b' = b := EuclideanDomain.mul_div_cancel' hg_mon.ne_zero hg_dvd_b
      have hc_eq : g_bc * c' = c := EuclideanDomain.mul_div_cancel' hg_mon.ne_zero hg_dvd_c
      have hh_eq : g_bc * h' = h := EuclideanDomain.mul_div_cancel' hg_mon.ne_zero hgh
      have hb'_mem : b' ∈ monicOfDegree F (d_b - g_bc.natDegree) :=
        ⟨monic_div_of_dvd hb_m.1 hg_mon hg_dvd_b, by
          rw [natDegree_div_of_dvd hb_m.1.ne_zero hg_mon.ne_zero hg_dvd_b, hb_m.2]⟩
      have hcop_cb : IsCoprime c' b' := by
        obtain ⟨u, hu⟩ := (normalize_associated (EuclideanDomain.gcd b c)).symm
        refine ⟨EuclideanDomain.gcdB b c * (u : F[X]), EuclideanDomain.gcdA b c * (u : F[X]),
          mul_left_cancel₀ hg_mon.ne_zero ?_⟩
        have hab := EuclideanDomain.gcd_eq_gcd_ab b c
        calc g_bc * (EuclideanDomain.gcdB b c * (u : F[X]) * c' + EuclideanDomain.gcdA b c * (u : F[X]) * b')
            = ((g_bc * b') * EuclideanDomain.gcdA b c + (g_bc * c') * EuclideanDomain.gcdB b c) * (u : F[X]) := by ring
          _ = (b * EuclideanDomain.gcdA b c + c * EuclideanDomain.gcdB b c) * (u : F[X]) := by rw [hb_eq, hc_eq]
          _ = EuclideanDomain.gcd b c * (u : F[X]) := by rw [← hab]
          _ = g_bc := hu
          _ = g_bc * 1 := (mul_one g_bc).symm
      set Dset := ((monicOfDegree_finite (F := F) d_d).toFinset.filter (fun d ↦ b' ∣ c' * d + h') : Set F[X])
      have hmaps : Set.MapsTo (fun q : F[X] × F[X] × F[X] × F[X] ↦ q.2.2.2)
          {q ∈ sum3Quads F h n d_b d_d | q.2.1 = b ∧ q.2.2.1 = c} Dset := by
        rintro ⟨a, b₁, c₁, d⟩ ⟨⟨_, _, _, hd, heq, _⟩, hb1, hc1⟩
        dsimp only at hb1 hc1 heq; subst b₁ c₁
        simp only [Dset, Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset]
        refine ⟨hd, ⟨a, ?_⟩⟩
        apply mul_left_cancel₀ hg_mon.ne_zero
        calc g_bc * (c' * d + h') = c * d + h := by rw [mul_add, ← mul_assoc, hc_eq, hh_eq]
          _ = a * b := by rw [← heq, add_assoc, CharTwo.add_self_eq_zero, add_zero]
          _ = g_bc * (b' * a) := by rw [← mul_assoc, hb_eq, mul_comm]
      have hinj : Set.InjOn (fun q : F[X] × F[X] × F[X] × F[X] ↦ q.2.2.2)
          {q ∈ sum3Quads F h n d_b d_d | q.2.1 = b ∧ q.2.2.1 = c} := by
        rintro ⟨a₁, b₁, c₁, d₁⟩ ⟨hq₁, hb1, hc1⟩ ⟨a₂, b₂, c₂, d₂⟩ ⟨hq₂, hb2, hc2⟩ hd_eq
        dsimp only at hb1 hc1 hb2 hc2 hd_eq; subst b₁ c₁ b₂ c₂
        have ha_eq : a₁ = a₂ := by
          apply mul_right_cancel₀ hb_m.1.ne_zero
          have h1 := hq₁.2.2.2.2.1; have h2 := hq₂.2.2.2.2.1
          dsimp only at h1 h2
          rw [hd_eq] at h1
          exact add_right_cancel (h1.trans h2.symm)
        subst ha_eq hd_eq; rfl
      have hle_D := Set.ncard_le_ncard_of_injOn _ hmaps hinj (Finset.finite_toSet _)
      rw [Set.ncard_coe_finset, sum2_card_Dfin_ge ha0 (by omega : d_b - g_bc.natDegree ≤ d_d) hb'_mem hcop_cb] at hle_D
      have hdg_le : g_bc.natDegree ≤ h.natDegree := Polynomial.natDegree_le_of_dvd hgh hh
      have hdg_b : g_bc.natDegree ≤ d_b := hb_m.2 ▸ Polynomial.natDegree_le_of_dvd hg_dvd_b hb_m.1.ne_zero
      exact hle_D.trans (Nat.pow_le_pow_right (by positivity) (by omega))
    · have hemp : {q ∈ sum3Quads F h n d_b d_d | q.2.1 = b ∧ q.2.2.1 = c} = ∅ := by
        ext ⟨a, b₁, c₁, d⟩
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        rintro ⟨_, _, _, _, heq, _⟩ hb1 hc1
        dsimp only at hb1 hc1 heq; subst b₁ c₁
        apply hgh
        have h1 : g_bc ∣ c * d - a * b := dvd_sub (dvd_mul_of_dvd_left hg_dvd_c d) (dvd_mul_of_dvd_right hg_dvd_b a)
        have h2 : c * d - a * b = h := by rw [← heq]; ring
        rwa [h2] at h1
      rw [hemp, Set.ncard_empty]; exact Nat.zero_le _
  -- Assemble the triple sum over `b ∈ Bfin` and `c ∈ Cfin b`!
  let Cfin (b : F[X]) := (monicOfDegree_finite (F := F) N).toFinset.filter
    (fun c ↦ r_cut ≤ (powPart (wronskianSqrt b c)).natDegree)
  let BC := Bfin.sigma Cfin
  have hcover : S ⊆ ⋃ p ∈ (BC : Set (Σ _ : F[X], F[X])),
      {q ∈ sum3Quads F h n d_b d_d | q.2.1 = p.1 ∧ q.2.2.1 = p.2} := by
    rintro ⟨a, b, c, d⟩ ⟨hqm, hb_p, hQ2⟩
    refine Set.mem_iUnion₂.mpr ⟨⟨b, c⟩, ?_, hqm, rfl, rfl⟩
    simp only [Finset.mem_coe, BC, Bfin, Cfin, Finset.mem_sigma, Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨⟨hqm.2.1, hb_p⟩, hqm.2.2.1, hQ2⟩
  have hnat : Set.ncard S ≤ ∑ p ∈ BC, (2 ^ a) ^ (d_d - d_b + h.natDegree) := by
    calc Set.ncard S
        ≤ Set.ncard (⋃ p ∈ (BC : Set (Σ _ : F[X], F[X])),
            {q ∈ sum3Quads F h n d_b d_d | q.2.1 = p.1 ∧ q.2.2.1 = p.2}) :=
          Set.ncard_le_ncard hcover (BC.finite_toSet.biUnion fun _ _ ↦
            (sum3Quads_finite h n d_b d_d).subset fun _ hx ↦ hx.1)
      _ ≤ ∑ p ∈ BC, Set.ncard {q ∈ sum3Quads F h n d_b d_d | q.2.1 = p.1 ∧ q.2.2.1 = p.2} :=
          ncard_biUnion_finset_le' BC _ fun _ _ ↦ (sum3Quads_finite h n d_b d_d).subset fun _ hx ↦ hx.1
      _ ≤ ∑ p ∈ BC, (2 ^ a) ^ (d_d - d_b + h.natDegree) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          simp only [BC, Bfin, Cfin, Finset.mem_sigma, Finset.mem_filter, Set.Finite.mem_toFinset] at hp
          exact hAD_bound p.1 hp.1.1 p.2 hp.2.1
  have hBC_card : (BC.card : ℝ) ≤ q ^ d_b * (10 * q ^ ((N : ℝ) - (t : ℝ) / 2)) := by
    have hcard_sig : BC.card = ∑ b ∈ Bfin, (Cfin b).card := Finset.card_sigma Bfin Cfin
    have hB_card : (Bfin.card : ℝ) ≤ q ^ d_b := by
      have h1 : Bfin.card ≤ (monicOfDegree_finite (F := F) d_b).toFinset.card := Finset.card_filter_le _ _
      have h2 : (monicOfDegree_finite (F := F) d_b).toFinset.card = (2 ^ a) ^ d_b := by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_monicOfDegree, hcard]
      rw [h2] at h1
      have h1R : (Bfin.card : ℝ) ≤ (((2 ^ a) ^ d_b : ℕ) : ℝ) := by exact_mod_cast h1
      simpa only [q, Nat.cast_pow] using h1R
    rw [hcard_sig, Nat.cast_sum]
    calc ∑ b ∈ Bfin, ((Cfin b).card : ℝ)
        ≤ ∑ _b ∈ Bfin, 10 * q ^ ((N : ℝ) - (t : ℝ) / 2) := by
          refine Finset.sum_le_sum fun b hb ↦ ?_
          have heqC : ((Cfin b : Finset F[X]) : Set F[X]) =
              {c ∈ monicOfDegree F N | r_cut ≤ (powPart (wronskianSqrt b c)).natDegree} := by
            ext c; simp [Cfin]
          rw [← Set.ncard_coe_finset, heqC]
          exact hC_bound b hb
      _ = (Bfin.card : ℝ) * (10 * q ^ ((N : ℝ) - (t : ℝ) / 2)) := by simp
      _ ≤ q ^ d_b * (10 * q ^ ((N : ℝ) - (t : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_right hB_card (by positivity)
  have ht_ge : (3 / 4 : ℝ) * (r_cut : ℝ) ≤ (t : ℝ) := by
    have h1 : 4 * (r_cut / 4) ≤ r_cut := Nat.mul_div_le r_cut 4
    have h1R : 4 * ((r_cut / 4 : ℕ) : ℝ) ≤ (r_cut : ℝ) := by exact_mod_cast h1
    have htR : (t : ℝ) = (r_cut : ℝ) - ((r_cut / 4 : ℕ) : ℝ) := by
      simp only [t]; rw [Nat.cast_sub (by omega)]
    linarith
  have hreal : (Set.ncard S : ℝ) ≤ (BC.card : ℝ) * q ^ (d_d - d_b + h.natDegree) := by
    have h1 : Set.ncard S ≤ BC.card * (2 ^ a) ^ (d_d - d_b + h.natDegree) := by
      simpa using hnat
    have h1R : (Set.ncard S : ℝ) ≤ ((BC.card * (2 ^ a) ^ (d_d - d_b + h.natDegree) : ℕ) : ℝ) := by
      exact_mod_cast h1
    simpa only [q, Nat.cast_mul, Nat.cast_pow] using h1R
  calc (Set.ncard S : ℝ)
      ≤ (BC.card : ℝ) * q ^ (d_d - d_b + h.natDegree) := hreal
    _ ≤ (q ^ d_b * (10 * q ^ ((N : ℝ) - (t : ℝ) / 2))) * q ^ (d_d - d_b + h.natDegree) :=
        mul_le_mul_of_nonneg_right hBC_card (pow_nonneg hqpos.le _)
    _ = 10 * q ^ h.natDegree * q ^ ((n : ℝ) - (t : ℝ) / 2) := by
        rw [pow_add, ← Real.rpow_natCast q d_b, ← Real.rpow_natCast q (d_d - d_b)]
        have hrearr : (q ^ (d_b : ℝ) * (10 * q ^ ((N : ℝ) - (t : ℝ) / 2))) * (q ^ ((d_d - d_b : ℕ) : ℝ) * q ^ h.natDegree) =
            10 * q ^ h.natDegree * (q ^ (d_b : ℝ) * q ^ ((N : ℝ) - (t : ℝ) / 2) * q ^ ((d_d - d_b : ℕ) : ℝ)) := by ring
        rw [hrearr, ← Real.rpow_add hqpos, ← Real.rpow_add hqpos]
        congr 2
        have hNR : (N : ℝ) = (n : ℝ) - (d_d : ℝ) := by simp only [N]; rw [Nat.cast_sub (by omega)]
        have hddR : ((d_d - d_b : ℕ) : ℝ) = (d_d : ℝ) - (d_b : ℝ) := by rw [Nat.cast_sub hbd]
        linarith
    _ ≤ 10 * q ^ h.natDegree * q ^ ((n : ℝ) - 3 * (r_cut : ℝ) / 8) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)) (by positivity)

/-- **`E_even_B` measure bound:** when `m = n - d_b - d_d` is even and `r_cut ≤ m / 2`,
the number of quadruples in `sum3Quads` with `oddPart (a /ₘ d)` having degree `< m / 2 - r_cut`
is at most `q ^ (n - r_cut)`. -/
private lemma ncard_sum3_even_B_small_le {F : Type*} [Field F] [Finite F] [CharP F 2]
    {h : F[X]} {n d_b d_d r_cut : ℕ} (hsum : d_b + d_d < n)
    (heven : Even (n - d_b - d_d)) (hrc : r_cut ≤ (n - d_b - d_d) / 2) :
    let m := n - d_b - d_d
    Set.ncard {q ∈ sum3Quads F h n d_b d_d |
      (oddPart (q.1 /ₘ q.2.2.2)).degree < (((m / 2 - r_cut : ℕ) : WithBot ℕ))} ≤
      Nat.card F ^ (n - r_cut) := by
  let : Fintype F := Fintype.ofFinite F
  dsimp only
  set m := n - d_b - d_d
  have hm_pos : 1 ≤ m := by omega
  set S := {q ∈ sum3Quads F h n d_b d_d |
    (oddPart (q.1 /ₘ q.2.2.2)).degree < (((m / 2 - r_cut : ℕ) : WithBot ℕ))}
  set BD := (monicOfDegree_finite (F := F) d_b).toFinset ×ˢ (monicOfDegree_finite (F := F) d_d).toFinset
  have hcover : S ⊆ ⋃ bd ∈ (BD : Set (F[X] × F[X])),
      {q ∈ S | q.2.1 = bd.1 ∧ q.2.2.2 = bd.2} := by
    rintro ⟨a, b, c, d⟩ ⟨hqm, hdeg⟩
    refine Set.mem_iUnion₂.mpr ⟨(b, d), ?_, ⟨hqm, hdeg⟩, rfl, rfl⟩
    simp [BD, hqm.2.1, hqm.2.2.2.1]
  have hfib_le : ∀ bd ∈ BD, Set.ncard {q ∈ S | q.2.1 = bd.1 ∧ q.2.2.2 = bd.2} ≤ Nat.card F ^ (m - r_cut) := by
    rintro ⟨b, d⟩ hbd
    have hd_m : d ∈ monicOfDegree F d_d := (monicOfDegree_finite _).mem_toFinset.mp (Finset.mem_product.mp hbd).2
    by_cases hcop : IsCoprime b d
    · set Uset : Set F[X] := {u ∈ monicOfDegree F m | (oddPart u).degree < (((m / 2 - r_cut : ℕ) : WithBot ℕ))}
      have hUfin : Uset.Finite := (monicOfDegree_finite m).subset fun _ hx ↦ hx.1
      have hmaps : Set.MapsTo (fun q : F[X] × F[X] × F[X] × F[X] ↦ q.1 /ₘ d)
          {q ∈ S | q.2.1 = b ∧ q.2.2.2 = d} Uset := by
        rintro ⟨a, b₁, c, d₁⟩ ⟨⟨⟨ha, _, _, _, _, _⟩, hodd⟩, hb1, hd1⟩
        dsimp only at hb1 hd1 hodd ⊢; subst b₁ d₁
        refine ⟨⟨?_, ?_⟩, hodd⟩
        · have hdiv := Polynomial.modByMonic_add_div a d
          have hrem_lt : (a %ₘ d).degree < a.degree := by
            have h1 := Polynomial.degree_modByMonic_lt a hd_m.1
            rw [Polynomial.degree_eq_natDegree hd_m.1.ne_zero, hd_m.2] at h1
            rw [Polynomial.degree_eq_natDegree ha.1.ne_zero, ha.2]
            exact lt_of_lt_of_le h1 (Nat.cast_le.mpr (by omega))
          have hda_mon : (d * (a /ₘ d)).Monic := by
            have h1 : d * (a /ₘ d) = a - a %ₘ d := eq_sub_of_add_eq' hdiv
            rw [h1]; exact ha.1.sub_of_left hrem_lt
          have hlc := Polynomial.leadingCoeff_mul d (a /ₘ d)
          rw [hd_m.1.leadingCoeff, one_mul] at hlc
          exact hlc.symm.trans hda_mon.leadingCoeff
        · rw [Polynomial.natDegree_divByMonic a hd_m.1, ha.2, hd_m.2]
      have hinj : Set.InjOn (fun q : F[X] × F[X] × F[X] × F[X] ↦ q.1 /ₘ d)
          {q ∈ S | q.2.1 = b ∧ q.2.2.2 = d} := by
        rintro ⟨a₁, b₁, c₁, d₁⟩ ⟨⟨hq₁, _⟩, hb1, hd1⟩ ⟨a₂, b₂, c₂, d₂⟩ ⟨⟨hq₂, _⟩, hb2, hd2⟩ hu_eq
        dsimp only at hb1 hd1 hb2 hd2 hu_eq; subst b₁ d₁ b₂ d₂
        have hd_dvd_diff : d ∣ a₁ - a₂ := by
          have hd_mul : d ∣ (a₁ - a₂) * b := by
            refine ⟨c₁ - c₂, ?_⟩
            have h1 := hq₁.2.2.2.2.1; have h2 := hq₂.2.2.2.2.1
            dsimp only at h1 h2; linear_combination h1 - h2
          exact hcop.symm.dvd_of_dvd_mul_right hd_mul
        have hrem_eq : a₁ %ₘ d = a₂ %ₘ d := by
          have hdeg : (a₁ %ₘ d - a₂ %ₘ d).degree < d.degree :=
            lt_of_le_of_lt (Polynomial.degree_sub_le _ _)
              (max_lt (Polynomial.degree_modByMonic_lt _ hd_m.1) (Polynomial.degree_modByMonic_lt _ hd_m.1))
          have hdvd_rem : d ∣ a₁ %ₘ d - a₂ %ₘ d := by
            have h1 := Polynomial.modByMonic_add_div a₁ d
            have h2 := Polynomial.modByMonic_add_div a₂ d
            have heq : a₁ %ₘ d - a₂ %ₘ d = (a₁ - a₂) - d * (a₁ /ₘ d - a₂ /ₘ d) := by linear_combination h1 - h2
            rw [heq]; exact dvd_sub hd_dvd_diff (dvd_mul_right d _)
          exact sub_eq_zero.mp (Polynomial.eq_zero_of_dvd_of_degree_lt hdvd_rem hdeg)
        have ha_eq : a₁ = a₂ := by
          rw [← Polynomial.modByMonic_add_div a₁ d, ← Polynomial.modByMonic_add_div a₂ d, hrem_eq, hu_eq]
        have hc_eq : c₁ = c₂ := by
          apply mul_right_cancel₀ hd_m.1.ne_zero
          have h1 := hq₁.2.2.2.2.1; have h2 := hq₂.2.2.2.2.1
          dsimp only at h1 h2
          rw [ha_eq] at h1; exact h1.symm.trans h2
        subst ha_eq hc_eq; rfl
      -- Count `Uset` directly via `sum_monicOfDegree_eq_triple_sum'`!
      have hU_le : Set.ncard Uset ≤ Nat.card F ^ (m - r_cut) := by
        let ind : F[X] → ℕ := fun u ↦ if (oddPart u).degree < (((m / 2 - r_cut : ℕ) : WithBot ℕ)) then 1 else 0
        have hcard_eq : Set.ncard Uset = ∑ u ∈ (monicOfDegree_finite (F := F) m).toFinset, ind u := by
          rw [← hUfin.coe_toFinset, Set.ncard_coe_finset]
          have hfil : hUfin.toFinset = (monicOfDegree_finite (F := F) m).toFinset.filter
              (fun u ↦ (oddPart u).degree < (((m / 2 - r_cut : ℕ) : WithBot ℕ))) := by
            ext u; simp [Uset]
          rw [hfil, Finset.card_eq_sum_ones, Finset.sum_filter]
        rw [hcard_eq, sum_monicOfDegree_eq_triple_sum' hm_pos ind]
        have hodd_step : ∀ B a₁ w, ind (fibreRep' m B a₁ + fourPowComp w) =
            if B.degree < (((m / 2 - r_cut : ℕ) : WithBot ℕ)) then 1 else 0 := fun B a₁ w ↦ by
          have hodd4 : oddPart (fourPowComp w) = 0 := by
            ext j; rw [coeff_oddPart, coeff_fourPowComp_of_not_dvd _ (by omega), Polynomial.coeff_zero]
          simp only [ind, oddPart_add, oddPart_fibreRep', hodd4, add_zero]
        simp_rw [hodd_step, Finset.sum_const, smul_eq_mul, mul_ite, mul_one, mul_zero]
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        have hBsub : ((Bset'_finite (F := F) m).toFinset.filter
            (fun B ↦ B.degree < (((m / 2 - r_cut : ℕ) : WithBot ℕ)))).card ≤
            Nat.card F ^ (m / 2 - r_cut) := by
          have hsub : (Bset'_finite (F := F) m).toFinset.filter
              (fun B ↦ B.degree < (((m / 2 - r_cut : ℕ) : WithBot ℕ))) ⊆
              (finite_degree_lt (F := F) (m / 2 - r_cut)).toFinset := fun B hB ↦
            (finite_degree_lt _).mem_toFinset.mpr (Finset.mem_filter.mp hB).2
          calc _ ≤ (finite_degree_lt (F := F) (m / 2 - r_cut)).toFinset.card := Finset.card_le_card hsub
            _ = Nat.card F ^ (m / 2 - r_cut) := by
                rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_degree_lt]
        have hA_card : (A1set'_finite (F := F) m).toFinset.card = Nat.card F ^ ((m + 1) / 4) := by
          rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_A1set']
        have hW_card : (Wset'_finite (F := F) m).toFinset.card = Nat.card F ^ ((m + 3) / 4) := by
          rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_Wset']
        rw [hA_card, hW_card]
        calc _ ≤ Nat.card F ^ (m / 2 - r_cut) * (Nat.card F ^ ((m + 1) / 4) * Nat.card F ^ ((m + 3) / 4)) :=
              Nat.mul_le_mul_right _ hBsub
          _ = Nat.card F ^ (m / 2 - r_cut + ((m + 1) / 4 + (m + 3) / 4)) := by rw [← pow_add, ← pow_add]
          _ = Nat.card F ^ (m - r_cut) := by congr 1; obtain ⟨k, hk⟩ := heven; omega
      exact (Set.ncard_le_ncard_of_injOn _ hmaps hinj hUfin).trans hU_le
    · have hemp : {q ∈ S | q.2.1 = b ∧ q.2.2.2 = d} = ∅ := by
        ext ⟨a, b₁, c, d₁⟩
        simp only [S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        rintro ⟨hqm, _⟩ hb1 hd1
        subst b₁ d₁
        exact hcop hqm.2.2.2.2.2
      rw [hemp, Set.ncard_empty]; exact Nat.zero_le _
  calc Set.ncard S
      ≤ Set.ncard (⋃ bd ∈ (BD : Set (F[X] × F[X])), {q ∈ S | q.2.1 = bd.1 ∧ q.2.2.2 = bd.2}) :=
        Set.ncard_le_ncard hcover (BD.finite_toSet.biUnion fun _ _ ↦
          (sum3Quads_finite h n d_b d_d).subset fun _ hx ↦ hx.1.1)
    _ ≤ ∑ bd ∈ BD, Set.ncard {q ∈ S | q.2.1 = bd.1 ∧ q.2.2.2 = bd.2} :=
        ncard_biUnion_finset_le' BD _ fun _ _ ↦ (sum3Quads_finite h n d_b d_d).subset fun _ hx ↦ hx.1.1
    _ ≤ ∑ _bd ∈ BD, Nat.card F ^ (m - r_cut) := Finset.sum_le_sum hfib_le
    _ = BD.card * Nat.card F ^ (m - r_cut) := by simp
    _ = Nat.card F ^ d_b * Nat.card F ^ d_d * Nat.card F ^ (m - r_cut) := by
        rw [Finset.card_product, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_monicOfDegree,
          ← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_monicOfDegree]
    _ = Nat.card F ^ (n - r_cut) := by rw [← pow_add, ← pow_add]; congr 1; omega

end Sum3ExceptionalMeasures

section Sum3MainEngine

/-- Over a finite field of char 2, `fourPowComp (p.map frob⁻¹) = p.comp (X ^ 4)`. -/
private lemma fourPowComp_map_frobInv {F : Type*} [Field F] [Finite F] [CharP F 2] (p : F[X]) :
    fourPowComp (p.map (frobeniusEquiv F 2).symm.toRingHom) = p.comp (Polynomial.X ^ 4) := by
  ext k
  rw [coeff_comp_X_pow_four']
  by_cases h4 : 4 ∣ k
  · rcases h4 with ⟨j, rfl⟩
    simp only [dvd_mul_right 4 j, ↓reduceIte]
    rw [Nat.mul_div_right j (by decide : 0 < 4), coeff_fourPowComp_four_mul, Polynomial.coeff_map]
    exact (frobeniusEquiv F 2).apply_symm_apply (p.coeff j)
  · simp only [h4, ↓reduceIte]
    exact coeff_fourPowComp_of_not_dvd _ h4

/-- Bundled data for the canonical fixed-`(b, d)` reduction in Sum 3. -/
private structure Sum3BDData {F : Type*} [Field F] (h b d : F[X]) (n d_b d_d : ℕ) where
  a₀ : F[X]
  c₀ : F[X]
  g_ad : F[X]
  g_cb : F[X]
  a₀' : F[X]
  d' : F[X]
  c₀' : F[X]
  b' : F[X]
  h' : F[X]
  ha₀_def : a₀ = (h * polyInvMod d b) %ₘ d
  hc₀_def : c₀ = (a₀ * b + h) / d
  ha₀_lt : a₀.degree < (d_d : WithBot ℕ)
  hbase_eq : a₀ * b + h = c₀ * d
  hc₀_lt : c₀.degree < ((n - d_d : ℕ) : WithBot ℕ)
  hgad_mon : g_ad.Monic
  hgcb_mon : g_cb.Monic
  hgg_dvd_h : g_ad * g_cb ∣ h
  ha₀_eq : g_ad * a₀' = a₀
  hd_eq : g_ad * d' = d
  hc₀_eq : g_cb * c₀' = c₀
  hb_eq : g_cb * b' = b
  hh_eq : (g_ad * g_cb) * h' = h
  hd'_mon : d'.Monic
  hb'_mon : b'.Monic
  hcop_a'd' : IsCoprime a₀' d'
  hcop_c'b' : IsCoprime c₀' b'
  heq' : a₀' * b' + h' = c₀' * d'
  ha₀'_lt : a₀'.degree < d'.degree
  hc₀'_lt_m : c₀'.degree < ((b'.natDegree + (n - d_b - d_d) : ℕ) : WithBot ℕ)
  hc₀'_deg_bound : c₀'.natDegree < b'.natDegree ∨ c₀'.natDegree ≤ h.natDegree

/-- Construct `Sum3BDData` for fixed `(b, d)` with `IsCoprime b d`. -/
private noncomputable def mkSum3BDData {F : Type*} [Field F] [CharP F 2]
    {h b d : F[X]} (hh : h ≠ 0) {n d_b d_d : ℕ}
    (hh_deg : h.degree < (n : WithBot ℕ)) (hsum : d_b + d_d < n)
    (hb : b ∈ monicOfDegree F d_b) (hd : d ∈ monicOfDegree F d_d) (hcop : IsCoprime b d) :
    Sum3BDData h b d n d_b d_d := by
  set a₀ := (h * polyInvMod d b) %ₘ d
  have ha₀_lt : a₀.degree < (d_d : WithBot ℕ) := by
    have h1 := Polynomial.degree_modByMonic_lt (h * polyInvMod d b) hd.1
    rwa [Polynomial.degree_eq_natDegree hd.1.ne_zero, hd.2] at h1
  have hd_dvd : d ∣ a₀ * b + h := by
    rw [mul_comm a₀ b, dvd_mul_add_iff_dvd_add_mod hd.1 hcop, CharTwo.add_self_eq_zero]
    exact dvd_zero d
  set c₀ := (a₀ * b + h) / d
  have hbase_eq : a₀ * b + h = c₀ * d := by
    rw [mul_comm c₀ d]; exact (EuclideanDomain.mul_div_cancel' hd.1.ne_zero hd_dvd).symm
  have hc₀_lt : c₀.degree < ((n - d_d : ℕ) : WithBot ℕ) := by
    by_cases hc0 : c₀ = 0
    · rw [hc0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · have hcd_lt : (c₀ * d).degree < (n : WithBot ℕ) := by
        rw [← hbase_eq]
        refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ hh_deg)
        have h1 : (a₀ * b).degree < ((d_d + d_b : ℕ) : WithBot ℕ) := by
          rw [Polynomial.degree_mul, Polynomial.degree_eq_natDegree hb.1.ne_zero, hb.2, Nat.cast_add]
          exact WithBot.add_lt_add_right WithBot.coe_ne_bot ha₀_lt
        exact lt_of_lt_of_le h1 (Nat.cast_le.mpr (by omega))
      rw [Polynomial.degree_mul, Polynomial.degree_eq_natDegree hc0, Polynomial.degree_eq_natDegree hd.1.ne_zero,
        hd.2, ← Nat.cast_add, Nat.cast_lt] at hcd_lt
      rw [Polynomial.degree_eq_natDegree hc0, Nat.cast_lt]; omega
  set g_ad := normalize (EuclideanDomain.gcd a₀ d)
  set g_cb := normalize (EuclideanDomain.gcd c₀ b)
  have hgad_ne : EuclideanDomain.gcd a₀ d ≠ 0 :=
    fun h0 ↦ hd.1.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
  have hgcb_ne : EuclideanDomain.gcd c₀ b ≠ 0 :=
    fun h0 ↦ hb.1.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
  have hgad_mon : g_ad.Monic := Polynomial.monic_normalize hgad_ne
  have hgcb_mon : g_cb.Monic := Polynomial.monic_normalize hgcb_ne
  have hgad_a₀ : g_ad ∣ a₀ := (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_left _ _)
  have hgad_d : g_ad ∣ d := (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_right _ _)
  have hgcb_c₀ : g_cb ∣ c₀ := (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_left _ _)
  have hgcb_b : g_cb ∣ b := (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_right _ _)
  have hgad_h : g_ad ∣ h := by
    have h1 : g_ad ∣ c₀ * d - a₀ * b := dvd_sub (dvd_mul_of_dvd_right hgad_d c₀) (dvd_mul_of_dvd_left hgad_a₀ b)
    have h2 : c₀ * d - a₀ * b = h := by rw [← hbase_eq]; ring
    rwa [h2] at h1
  have hgcb_h : g_cb ∣ h := by
    have h1 : g_cb ∣ c₀ * d - a₀ * b := dvd_sub (dvd_mul_of_dvd_left hgcb_c₀ d) (dvd_mul_of_dvd_right hgcb_b a₀)
    have h2 : c₀ * d - a₀ * b = h := by rw [← hbase_eq]; ring
    rwa [h2] at h1
  have hcop_gg : IsCoprime g_ad g_cb :=
    isCoprime_of_dvd_right' (isCoprime_of_dvd_right' hcop hgad_d).symm hgcb_b
  have hgg_h : g_ad * g_cb ∣ h := hcop_gg.mul_dvd hgad_h hgcb_h
  set a₀' := a₀ / g_ad; set d' := d / g_ad; set c₀' := c₀ / g_cb; set b' := b / g_cb
  set h' := h / (g_ad * g_cb)
  have ha₀_eq : g_ad * a₀' = a₀ := EuclideanDomain.mul_div_cancel' hgad_mon.ne_zero hgad_a₀
  have hd_eq : g_ad * d' = d := EuclideanDomain.mul_div_cancel' hgad_mon.ne_zero hgad_d
  have hc₀_eq : g_cb * c₀' = c₀ := EuclideanDomain.mul_div_cancel' hgcb_mon.ne_zero hgcb_c₀
  have hb_eq : g_cb * b' = b := EuclideanDomain.mul_div_cancel' hgcb_mon.ne_zero hgcb_b
  have hh_eq : (g_ad * g_cb) * h' = h := EuclideanDomain.mul_div_cancel' (hgad_mon.mul hgcb_mon).ne_zero hgg_h
  have hd'_mon : d'.Monic := monic_div_of_dvd hd.1 hgad_mon hgad_d
  have hb'_mon : b'.Monic := monic_div_of_dvd hb.1 hgcb_mon hgcb_b
  have hcop_a'd' : IsCoprime a₀' d' := by
    obtain ⟨u, hu⟩ := (normalize_associated (EuclideanDomain.gcd a₀ d)).symm
    refine ⟨EuclideanDomain.gcdA a₀ d * (u : F[X]), EuclideanDomain.gcdB a₀ d * (u : F[X]),
      mul_left_cancel₀ hgad_mon.ne_zero ?_⟩
    have hab := EuclideanDomain.gcd_eq_gcd_ab a₀ d
    calc g_ad * (EuclideanDomain.gcdA a₀ d * (u : F[X]) * a₀' + EuclideanDomain.gcdB a₀ d * (u : F[X]) * d')
        = ((g_ad * a₀') * EuclideanDomain.gcdA a₀ d + (g_ad * d') * EuclideanDomain.gcdB a₀ d) * (u : F[X]) := by ring
      _ = (a₀ * EuclideanDomain.gcdA a₀ d + d * EuclideanDomain.gcdB a₀ d) * (u : F[X]) := by rw [ha₀_eq, hd_eq]
      _ = EuclideanDomain.gcd a₀ d * (u : F[X]) := by rw [← hab]
      _ = g_ad := hu
      _ = g_ad * 1 := (mul_one _).symm
  have hcop_c'b' : IsCoprime c₀' b' := by
    obtain ⟨u, hu⟩ := (normalize_associated (EuclideanDomain.gcd c₀ b)).symm
    refine ⟨EuclideanDomain.gcdA c₀ b * (u : F[X]), EuclideanDomain.gcdB c₀ b * (u : F[X]),
      mul_left_cancel₀ hgcb_mon.ne_zero ?_⟩
    have hab := EuclideanDomain.gcd_eq_gcd_ab c₀ b
    calc g_cb * (EuclideanDomain.gcdA c₀ b * (u : F[X]) * c₀' + EuclideanDomain.gcdB c₀ b * (u : F[X]) * b')
        = ((g_cb * c₀') * EuclideanDomain.gcdA c₀ b + (g_cb * b') * EuclideanDomain.gcdB c₀ b) * (u : F[X]) := by ring
      _ = (c₀ * EuclideanDomain.gcdA c₀ b + b * EuclideanDomain.gcdB c₀ b) * (u : F[X]) := by rw [hc₀_eq, hb_eq]
      _ = EuclideanDomain.gcd c₀ b * (u : F[X]) := by rw [← hab]
      _ = g_cb := hu
      _ = g_cb * 1 := (mul_one _).symm
  have heq' : a₀' * b' + h' = c₀' * d' := by
    apply mul_left_cancel₀ (hgad_mon.mul hgcb_mon).ne_zero
    calc (g_ad * g_cb) * (a₀' * b' + h')
        = (g_ad * a₀') * (g_cb * b') + (g_ad * g_cb) * h' := by ring
      _ = a₀ * b + h := by rw [ha₀_eq, hb_eq, hh_eq]
      _ = c₀ * d := hbase_eq
      _ = (g_cb * c₀') * (g_ad * d') := by rw [hc₀_eq, hd_eq]
      _ = (g_ad * g_cb) * (c₀' * d') := by ring
  have ha₀'_lt : a₀'.degree < d'.degree := by
    by_cases ha0' : a₀' = 0
    · rw [ha0', Polynomial.degree_zero, Polynomial.degree_eq_natDegree hd'_mon.ne_zero]
      exact WithBot.bot_lt_coe _
    · have ha0 : a₀ ≠ 0 := by rw [← ha₀_eq]; exact mul_ne_zero hgad_mon.ne_zero ha0'
      rw [Polynomial.degree_eq_natDegree ha0, Nat.cast_lt] at ha₀_lt
      rw [Polynomial.degree_eq_natDegree ha0', Polynomial.degree_eq_natDegree hd'_mon.ne_zero, Nat.cast_lt]
      have h1 : g_ad.natDegree + a₀'.natDegree = a₀.natDegree := by
        rw [← ha₀_eq, Polynomial.natDegree_mul hgad_mon.ne_zero ha0']
      have h2 : g_ad.natDegree + d'.natDegree = d_d := by
        rw [← hd.2, ← hd_eq, Polynomial.natDegree_mul hgad_mon.ne_zero hd'_mon.ne_zero]
      omega
  have hc₀'_lt_m : c₀'.degree < ((b'.natDegree + (n - d_b - d_d) : ℕ) : WithBot ℕ) := by
    by_cases hc0' : c₀' = 0
    · rw [hc0', Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · have hc0 : c₀ ≠ 0 := by rw [← hc₀_eq]; exact mul_ne_zero hgcb_mon.ne_zero hc0'
      rw [Polynomial.degree_eq_natDegree hc0, Nat.cast_lt] at hc₀_lt
      rw [Polynomial.degree_eq_natDegree hc0', Nat.cast_lt]
      have h1 : g_cb.natDegree + c₀'.natDegree = c₀.natDegree := by
        rw [← hc₀_eq, Polynomial.natDegree_mul hgcb_mon.ne_zero hc0']
      have h2 : g_cb.natDegree + b'.natDegree = d_b := by
        rw [← hb.2, ← hb_eq, Polynomial.natDegree_mul hgcb_mon.ne_zero hb'_mon.ne_zero]
      omega
  have hc₀'_deg_bound : c₀'.natDegree < b'.natDegree ∨ c₀'.natDegree ≤ h.natDegree := by
    by_cases hc0' : c₀' = 0
    · right; rw [hc0', Polynomial.natDegree_zero]; exact Nat.zero_le _
    · have hc0 : c₀ ≠ 0 := by rw [← hc₀_eq]; exact mul_ne_zero hgcb_mon.ne_zero hc0'
      have hcd_le : (c₀ * d).degree ≤ max (a₀ * b).degree h.degree := by
        rw [← hbase_eq]; exact Polynomial.degree_add_le _ _
      have hcd_nat : c₀.natDegree + d_d = (c₀ * d).natDegree := by
        rw [Polynomial.natDegree_mul hc0 hd.1.ne_zero, hd.2]
      have hcd_eq : (c₀ * d).degree = ((c₀.natDegree + d_d : ℕ) : WithBot ℕ) := by
        rw [Polynomial.degree_eq_natDegree (mul_ne_zero hc0 hd.1.ne_zero), hcd_nat]
      rw [hcd_eq] at hcd_le
      rcases le_max_iff.mp hcd_le with h1 | h2
      · left
        have hab_lt : (a₀ * b).degree < ((d_d + d_b : ℕ) : WithBot ℕ) := by
          rw [Polynomial.degree_mul, Polynomial.degree_eq_natDegree hb.1.ne_zero, hb.2, Nat.cast_add]
          exact WithBot.add_lt_add_right WithBot.coe_ne_bot ha₀_lt
        have hlt : c₀.natDegree + d_d < d_d + d_b := by exact_mod_cast (lt_of_le_of_lt h1 hab_lt)
        have h3 : g_cb.natDegree + c₀'.natDegree = c₀.natDegree := by
          rw [← hc₀_eq, Polynomial.natDegree_mul hgcb_mon.ne_zero hc0']
        have h4 : g_cb.natDegree + b'.natDegree = d_b := by
          rw [← hb.2, ← hb_eq, Polynomial.natDegree_mul hgcb_mon.ne_zero hb'_mon.ne_zero]
        omega
      · right
        rw [Polynomial.degree_eq_natDegree hh, Nat.cast_le] at h2
        have h3 : g_cb.natDegree + c₀'.natDegree = c₀.natDegree := by
          rw [← hc₀_eq, Polynomial.natDegree_mul hgcb_mon.ne_zero hc0']
        omega
  exact ⟨a₀, c₀, g_ad, g_cb, a₀', d', c₀', b', h', rfl, rfl, ha₀_lt, hbase_eq, hc₀_lt,
    hgad_mon, hgcb_mon, hgg_h, ha₀_eq, hd_eq, hc₀_eq, hb_eq, hh_eq, hd'_mon, hb'_mon,
    hcop_a'd', hcop_c'b', heq', ha₀'_lt, hc₀'_lt_m, hc₀'_deg_bound⟩

/-- Exact formula and degree of `Q_u = evenPart (M * r' + M' * r)` for `r = r₀ + M * fibreRep' m B a₁`:
completely independent of `a₁`, nonzero whenever `B ≠ 0` and `r₀.natDegree < M.natDegree ∨ r₀.natDegree < 2 * B.natDegree`! -/
private lemma sum3_QT2_props {F : Type*} [Field F] [CharP F 2]
    {m : ℕ} (hm : 1 ≤ m) {r₀ M B a₁ : F[X]}
    (hM : M.Monic) (hB : B ∈ Bset' F m) (ha₁ : a₁ ∈ A1set' F m)
    (hB_ne : B ≠ 0)
    (hr₀_lt_m : r₀.degree < ((M.natDegree + m : ℕ) : WithBot ℕ))
    (hr₀_bound : r₀.natDegree < M.natDegree ∨ r₀.natDegree < 2 * B.natDegree) :
    let r := r₀ + M * fibreRep' m B a₁
    let Q_T2 := M * Polynomial.derivative r + Polynomial.derivative M * r
    let Q_u := evenPart Q_T2
    r.Monic ∧ r.natDegree = M.natDegree + m ∧
    Q_T2 = Polynomial.derivative (M * r₀) + M ^ 2 * B.comp (Polynomial.X ^ 2) ∧
    Q_u ≠ 0 ∧
    Q_u.natDegree = M.natDegree + B.natDegree ∧
    (if Even (r.natDegree - M.natDegree) then
        (r.natDegree + M.natDegree) / 2 - 1 - Q_u.natDegree + 1 else 0) =
      (if Even m then m / 2 - B.natDegree else 0) := by
  dsimp only
  set u := fibreRep' m B a₁
  have hu_mem : u ∈ monicOfDegree F m := fibreRep'_mem_monicOfDegree hm hB ha₁
  have hMu_mem : M * u ∈ monicOfDegree F (M.natDegree + m) :=
    ⟨hM.mul hu_mem.1, by rw [Polynomial.natDegree_mul hM.ne_zero hu_mem.1.ne_zero, hu_mem.2]⟩
  have hr₀_lt_Mu : r₀.degree < (M * u).degree := by
    rw [Polynomial.degree_eq_natDegree hMu_mem.1.ne_zero, hMu_mem.2]; exact hr₀_lt_m
  have hr_mon : (r₀ + M * u).Monic := hMu_mem.1.add_of_right hr₀_lt_Mu
  have hr_deg : (r₀ + M * u).natDegree = M.natDegree + m := by
    rw [Polynomial.natDegree_add_eq_right_of_degree_lt hr₀_lt_Mu, hMu_mem.2]
  have hQT2_eq : M * Polynomial.derivative (r₀ + M * u) + Polynomial.derivative M * (r₀ + M * u) =
      Polynomial.derivative (M * r₀) + M ^ 2 * B.comp (Polynomial.X ^ 2) := by
    have h1 : M * Polynomial.derivative (r₀ + M * u) + Polynomial.derivative M * (r₀ + M * u) =
        Polynomial.derivative (M * (r₀ + M * u)) := by
      rw [Polynomial.derivative_mul]; ring
    have hder : Polynomial.derivative (M ^ 2 * u) = M ^ 2 * Polynomial.derivative u := by
      rw [Polynomial.derivative_mul, derivative_sq_eq_zero, zero_mul, zero_add]
    rw [h1, mul_add, map_add, show M * (M * u) = M ^ 2 * u by ring, hder,
      derivative_eq_oddPart_comp_sq u, oddPart_fibreRep']
  -- Compute degree of `M ^ 2 * B.comp (X ^ 2)` vs `derivative (M * r₀)`!
  have hBcomp_ne : B.comp (Polynomial.X ^ 2) ≠ 0 := by
    intro h0
    have := congrArg (fun p : F[X] ↦ p.coeff (2 * B.natDegree)) h0
    rw [coeff_comp_X_sq, Polynomial.coeff_zero] at this
    simp only [even_two_mul, ↓reduceIte, Nat.mul_div_right _ (by decide : 0 < 2)] at this
    exact Polynomial.leadingCoeff_ne_zero.mpr hB_ne (Polynomial.coeff_natDegree.symm.trans this)
  have hBcomp_deg : (B.comp (Polynomial.X ^ 2)).natDegree = 2 * B.natDegree := by
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow]; ring
  have hmain_ne : M ^ 2 * B.comp (Polynomial.X ^ 2) ≠ 0 :=
    mul_ne_zero (hM.pow 2).ne_zero hBcomp_ne
  have hmain_deg : (M ^ 2 * B.comp (Polynomial.X ^ 2)).natDegree = 2 * (M.natDegree + B.natDegree) := by
    rw [Polynomial.natDegree_mul (hM.pow 2).ne_zero hBcomp_ne, hM.natDegree_pow, hBcomp_deg]; ring
  have hrem_lt : (Polynomial.derivative (M * r₀)).degree < (M ^ 2 * B.comp (Polynomial.X ^ 2)).degree := by
    rw [Polynomial.degree_eq_natDegree hmain_ne, hmain_deg]
    by_cases hd0 : Polynomial.derivative (M * r₀) = 0
    · rw [hd0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · have hMr_ne : M * r₀ ≠ 0 := fun h0 ↦ hd0 (by rw [h0, map_zero])
      have hr₀_ne : r₀ ≠ 0 := fun h0 ↦ hMr_ne (by rw [h0, mul_zero])
      have hMr_deg_ne : (M * r₀).natDegree ≠ 0 := by
        intro h0
        apply hd0
        rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C]
      have hlt1 := Polynomial.natDegree_derivative_lt hMr_deg_ne
      rw [Polynomial.natDegree_mul hM.ne_zero hr₀_ne] at hlt1
      rw [Polynomial.degree_eq_natDegree hd0, Nat.cast_lt]
      rcases hr₀_bound with h1 | h2 <;> omega
  have hQT2_ne : (M * Polynomial.derivative (r₀ + M * u) + Polynomial.derivative M * (r₀ + M * u)) ≠ 0 := by
    rw [hQT2_eq]
    intro h0
    have hdeg := Polynomial.degree_add_eq_right_of_degree_lt hrem_lt
    rw [h0, Polynomial.degree_zero, Polynomial.degree_eq_natDegree hmain_ne] at hdeg
    exact absurd hdeg (WithBot.bot_ne_coe)
  have hQT2_natDeg : (M * Polynomial.derivative (r₀ + M * u) + Polynomial.derivative M * (r₀ + M * u)).natDegree =
      2 * (M.natDegree + B.natDegree) := by
    rw [hQT2_eq, Polynomial.natDegree_add_eq_right_of_degree_lt hrem_lt, hmain_deg]
  set Q_u := evenPart (M * Polynomial.derivative (r₀ + M * u) + Polynomial.derivative M * (r₀ + M * u))
  have hQu_comp : Q_u.comp (Polynomial.X ^ 2) =
      M * Polynomial.derivative (r₀ + M * u) + Polynomial.derivative M * (r₀ + M * u) :=
    (Q_T2_eq_evenPart_comp_X_sq (r₀ + M * u) M).symm
  have hQu_ne : Q_u ≠ 0 := fun h0 ↦ hQT2_ne (by rw [← hQu_comp, h0, Polynomial.zero_comp])
  have hQu_deg : Q_u.natDegree = M.natDegree + B.natDegree := by
    have h1 : (Q_u.comp (Polynomial.X ^ 2)).natDegree = 2 * Q_u.natDegree := by
      rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow]; ring
    rw [hQu_comp, hQT2_natDeg] at h1; omega
  have heinf_eq : (if Even ((r₀ + M * u).natDegree - M.natDegree) then
        ((r₀ + M * u).natDegree + M.natDegree) / 2 - 1 - Q_u.natDegree + 1 else 0) =
      (if Even m then m / 2 - B.natDegree else 0) := by
    rw [hr_deg, Nat.add_sub_cancel_left, hQu_deg]
    by_cases he : Even m
    · simp only [he, ↓reduceIte]
      have hB_lt : B.degree < ((m / 2 : ℕ) : WithBot ℕ) := by simpa [Bset', he] using hB
      rw [Polynomial.degree_eq_natDegree hB_ne, Nat.cast_lt] at hB_lt
      rcases he with ⟨k, hk⟩; omega
    · simp only [he, ↓reduceIte]
  exact ⟨hr_mon, hr_deg, hQT2_eq, hQu_ne, hQu_deg, heinf_eq⟩

/-- Coprimality criterion for `r + M * fourPowComp w` against a squarefree monic polynomial `g`
when `IsCoprime r M`: reduces to non-vanishing on roots of `g` where `M ≠ 0`. -/
private lemma sum3_coprime_factor_iff {F L : Type*} [Field F] [Finite F] [CharP F 2]
    [Field L] [Algebra F L] [IsAlgClosed L]
    {r M g w : F[X]} (hcop : IsCoprime r M) (hg_mon : g.Monic) (hg_sqf : Squarefree g) :
    let ι : F →+* L := algebraMap F L
    let rootsG := (g.map ι).roots.toFinset
    let rootsG_act := rootsG.filter fun α ↦ M.eval₂ ι α ≠ 0
    IsCoprime (r + M * fourPowComp w) g ↔
      ∀ α ∈ rootsG_act, w.eval₂ ι (α ^ 2) + sqrtL (r.eval₂ ι α / M.eval₂ ι α) ≠ 0 := by
  have : CharP L 2 := charP_two_of_algebra' F
  dsimp only
  let ι : F →+* L := algebraMap F L
  obtain ⟨hsplitG, _⟩ := monic_squarefree_splits_finset (L := L) hg_mon hg_sqf
  conv_lhs => rw [isCoprime_iff_map (L := L), hsplitG, IsCoprime.prod_right_iff]
  constructor
  · intro hall α hα
    obtain ⟨hαG, hMne⟩ := Finset.mem_filter.mp hα
    have hcop_α := hall α hαG
    rw [isCoprime_X_sub_C_iff_eval_ne_zero', Polynomial.eval_map, Polynomial.eval₂_add,
      Polynomial.eval₂_mul, eval₂_fourPowComp] at hcop_α
    intro h0; apply hcop_α
    have hsq := congrArg (· ^ 2) h0
    rw [CharTwo.add_sq, sqrtL_sq, zero_pow (by decide : 2 ≠ 0)] at hsq
    have hmul := congrArg (M.eval₂ ι α * ·) hsq
    rw [mul_zero, mul_add, mul_div_cancel₀ _ hMne, add_comm] at hmul
    exact hmul
  · intro hall α hαG
    rw [isCoprime_X_sub_C_iff_eval_ne_zero', Polynomial.eval_map, Polynomial.eval₂_add,
      Polynomial.eval₂_mul, eval₂_fourPowComp]
    by_cases hM0 : M.eval₂ ι α = 0
    · rw [hM0, zero_mul, add_zero]
      intro hr0
      obtain ⟨u, v, huv⟩ := hcop
      have hev := congrArg (Polynomial.eval₂ ι α) huv
      rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, hr0, hM0,
        mul_zero, mul_zero, add_zero, Polynomial.eval₂_one] at hev
      exact zero_ne_one hev
    · have hne := hall α (Finset.mem_filter.mpr ⟨hαG, hM0⟩)
      have heq : r.eval₂ ι α + M.eval₂ ι α * (w.eval₂ ι (α ^ 2)) ^ 2 =
          M.eval₂ ι α * (w.eval₂ ι (α ^ 2) + sqrtL (r.eval₂ ι α / M.eval₂ ι α)) ^ 2 := by
        rw [CharTwo.add_sq, sqrtL_sq, mul_add, mul_div_cancel₀ _ hM0, add_comm]
      rw [heq]; exact mul_ne_zero hM0 (pow_ne_zero 2 hne)

/-- **Single-coset Artin–Schreier cancellation bound for Sum 3** (simultaneous `M`-twisted
freezing on `a' = r_a + d' * fourPowComp w` and `c' = r_c + b' * fourPowComp w` with
coprimality constraints `IsCoprime a' g_ad` and `IsCoprime c' g_cb`!). -/
private lemma sum3_single_coset_bound {a : ℕ} (ha : a ≠ 0)
    (hAS : VandermondeASBound a)
    {m : ℕ} (hm : 1 ≤ m)
    {r_a r_c d' b' g_ad g_cb h' w0 : (GaloisField 2 a)[X]}
    (hra_mon : r_a.Monic) (hra_deg : r_a.natDegree = d'.natDegree + m)
    (hrc_mon : r_c.Monic) (hrc_deg : r_c.natDegree = b'.natDegree + m)
    (hd'_mon : d'.Monic) (hb'_mon : b'.Monic)
    (hcop_ad : IsCoprime r_a d') (hcop_cb : IsCoprime r_c b')
    (hgad_mon : g_ad.Monic) (hgad_sqf : Squarefree g_ad)
    (hgcb_mon : g_cb.Monic) (hgcb_sqf : Squarefree g_cb)
    (hcross : r_a * b' + r_c * d' = h')
    (hQu_a_ne : evenPart (d' * Polynomial.derivative r_a + Polynomial.derivative d' * r_a) ≠ 0)
    (hQu_c_ne : evenPart (b' * Polynomial.derivative r_c + Polynomial.derivative b' * r_c) ≠ 0)
    {e_inf D' : ℕ}
    (heinf_a : (if Even (r_a.natDegree - d'.natDegree) then
        (r_a.natDegree + d'.natDegree) / 2 - 1 -
          (evenPart (d' * Polynomial.derivative r_a + Polynomial.derivative d' * r_a)).natDegree + 1
        else 0) = e_inf)
    (heinf_c : (if Even (r_c.natDegree - b'.natDegree) then
        (r_c.natDegree + b'.natDegree) / 2 - 1 -
          (evenPart (b' * Polynomial.derivative r_c + Polynomial.derivative b' * r_c)).natDegree + 1
        else 0) = e_inf)
    (hD'_pos : 1 ≤ D')
    (hw0 : w0.degree < (((m + 3) / 4 : ℕ) : WithBot ℕ))
    (hsum_D :
      let Q_u_a := evenPart (d' * Polynomial.derivative r_a + Polynomial.derivative d' * r_a)
      let Q_u_c := evenPart (b' * Polynomial.derivative r_c + Polynomial.derivative b' * r_c)
      let Q_bad_a := powPart (C Q_u_a.leadingCoeff⁻¹ * Q_u_a) *
        normalize (EuclideanDomain.gcd (sqfPart (C Q_u_a.leadingCoeff⁻¹ * Q_u_a)) (evenPart ((powPart d') ^ 2)))
      let Q_bad_c := powPart (C Q_u_c.leadingCoeff⁻¹ * Q_u_c) *
        normalize (EuclideanDomain.gcd (sqfPart (C Q_u_c.leadingCoeff⁻¹ * Q_u_c)) (evenPart ((powPart b') ^ 2)))
      (Q_bad_a * Q_bad_c).natDegree + e_inf + D' = (m + 3) / 4)
    (ha₁_good :
      let F := GaloisField 2 a
      let L := AlgebraicClosure F
      let ι : F →+* L := algebraMap F L
      let Q_u_a := evenPart (d' * Polynomial.derivative r_a + Polynomial.derivative d' * r_a)
      let Q_u_c := evenPart (b' * Polynomial.derivative r_c + Polynomial.derivative b' * r_c)
      let Q_sqf_a := sqfPart (C Q_u_a.leadingCoeff⁻¹ * Q_u_a)
      let g_a := normalize (EuclideanDomain.gcd Q_sqf_a (evenPart ((powPart d') ^ 2)))
      let Q_good_a := Q_sqf_a / g_a
      let Q_bad_a := powPart (C Q_u_a.leadingCoeff⁻¹ * Q_u_a) * g_a
      let Q_bad_c := powPart (C Q_u_c.leadingCoeff⁻¹ * Q_u_c) *
        normalize (EuclideanDomain.gcd (sqfPart (C Q_u_c.leadingCoeff⁻¹ * Q_u_c)) (evenPart ((powPart b') ^ 2)))
      let Q_fr := Q_bad_a * Q_bad_c
      let rootsGa_free := (Q_good_a.map ι).roots.toFinset.filter (fun β ↦ Q_fr.eval₂ ι β ≠ 0)
      D' - 1 ≤ (rootsGa_free.filter fun β ↦
        h'.eval₂ ι (sqrtL β) ≠ 0 ∧ (W2 r_a d').eval₂ ι (sqrtL β) ≠ 0).card) :
    let F := GaloisField 2 a
    let Q_u_a := evenPart (d' * Polynomial.derivative r_a + Polynomial.derivative d' * r_a)
    let Q_u_c := evenPart (b' * Polynomial.derivative r_c + Polynomial.derivative b' * r_c)
    let Q_sqf_a := sqfPart (C Q_u_a.leadingCoeff⁻¹ * Q_u_a)
    let Q_sqf_c := sqfPart (C Q_u_c.leadingCoeff⁻¹ * Q_u_c)
    let g_a := normalize (EuclideanDomain.gcd Q_sqf_a (evenPart ((powPart d') ^ 2)))
    let g_c := normalize (EuclideanDomain.gcd Q_sqf_c (evenPart ((powPart b') ^ 2)))
    let Q_good_a := Q_sqf_a / g_a
    let Q_good_c := Q_sqf_c / g_c
    let Q_bad_a := powPart (C Q_u_a.leadingCoeff⁻¹ * Q_u_a) * g_a
    let Q_bad_c := powPart (C Q_u_c.leadingCoeff⁻¹ * Q_u_c) * g_c
    let Q_fr := Q_bad_a * Q_bad_c
    ∃ K : ℕ, K ≤ Q_good_a.natDegree + Q_good_c.natDegree + g_ad.natDegree + g_cb.natDegree ∧
      |(∑ v ∈ (finite_degree_lt (F := F) D').toFinset,
          let w := w0 + Q_fr * v
          let a' := r_a + d' * fourPowComp w
          let c' := r_c + b' * fourPowComp w
          if IsCoprime a' g_ad ∧ IsCoprime c' g_cb then
            (moebius a' : ℝ) * (moebius c' : ℝ)
          else 0)| ≤
        (∑ j ∈ Finset.range (D' + 1), (2 : ℝ) ^ j * (Nat.choose K j : ℝ)) *
          ((2 ^ a : ℕ) : ℝ) ^ (((D' : ℝ) + 1) / 2) := by
  dsimp only
  let F := GaloisField 2 a
  let : Fintype F := Fintype.ofFinite F
  let L := AlgebraicClosure F
  let ι : F →+* L := algebraMap F L
  have : CharP L 2 := charP_two_of_algebra' F
  have hcard : Nat.card F = 2 ^ a := GaloisField.card 2 a ha
  set Q_u_a := evenPart (d' * Polynomial.derivative r_a + Polynomial.derivative d' * r_a)
  set Q_u_c := evenPart (b' * Polynomial.derivative r_c + Polynomial.derivative b' * r_c)
  set Q_sqf_a := sqfPart (C Q_u_a.leadingCoeff⁻¹ * Q_u_a)
  set Q_sqf_c := sqfPart (C Q_u_c.leadingCoeff⁻¹ * Q_u_c)
  set g_a := normalize (EuclideanDomain.gcd Q_sqf_a (evenPart ((powPart d') ^ 2)))
  set g_c := normalize (EuclideanDomain.gcd Q_sqf_c (evenPart ((powPart b') ^ 2)))
  set Q_good_a := Q_sqf_a / g_a
  set Q_good_c := Q_sqf_c / g_c
  set Q_bad_a := powPart (C Q_u_a.leadingCoeff⁻¹ * Q_u_a) * g_a
  set Q_bad_c := powPart (C Q_u_c.leadingCoeff⁻¹ * Q_u_c) * g_c
  set Q_fr := Q_bad_a * Q_bad_c
  have hQfr_mon : Q_fr.Monic := by
    have h1 : Q_bad_a.Monic := (isCoprime_Q_good_M_props hd'_mon hcop_ad hQu_a_ne).2.2.1
    have h2 : Q_bad_c.Monic := (isCoprime_Q_good_M_props hb'_mon hcop_cb hQu_c_ne).2.2.1
    exact h1.mul h2
  have hQgood_a_mon : Q_good_a.Monic := (isCoprime_Q_good_M_props hd'_mon hcop_ad hQu_a_ne).2.1
  have hQgood_c_mon : Q_good_c.Monic := (isCoprime_Q_good_M_props hb'_mon hcop_cb hQu_c_ne).2.1
  have hd_sub_a : r_a.natDegree - d'.natDegree = m := by omega
  have hd_sub_c : r_c.natDegree - b'.natDegree = m := by omega
  -- Case 1: coprimality with `Q_bad_a(X^2)` or `Q_bad_c(X^2)` fails at `w0` -> entire coset sum is 0!
  by_cases hcop0_a : IsCoprime (r_a + d' * fourPowComp w0) (Q_bad_a.comp (Polynomial.X ^ 2))
  swap
  · refine ⟨0, Nat.zero_le _, ?_⟩
    have hsum0 : (∑ v ∈ (finite_degree_lt (F := F) D').toFinset,
        let w := w0 + Q_fr * v
        let a' := r_a + d' * fourPowComp w
        let c' := r_c + b' * fourPowComp w
        if IsCoprime a' g_ad ∧ IsCoprime c' g_cb then (moebius a' : ℝ) * (moebius c' : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      dsimp only; split_ifs
      · rw [moebius_M_twisted_eq_zero_of_not_coprime_Qbad hd'_mon hcop_ad hQu_a_ne (dvd_mul_right _ _) hcop0_a]
        simp
      · rfl
    rw [hsum0, abs_zero]
    exact mul_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) (Real.rpow_nonneg (by positivity) _)
  by_cases hcop0_c : IsCoprime (r_c + b' * fourPowComp w0) (Q_bad_c.comp (Polynomial.X ^ 2))
  swap
  · refine ⟨0, Nat.zero_le _, ?_⟩
    have hsum0 : (∑ v ∈ (finite_degree_lt (F := F) D').toFinset,
        let w := w0 + Q_fr * v
        let a' := r_a + d' * fourPowComp w
        let c' := r_c + b' * fourPowComp w
        if IsCoprime a' g_ad ∧ IsCoprime c' g_cb then (moebius a' : ℝ) * (moebius c' : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      dsimp only; split_ifs
      · rw [moebius_M_twisted_eq_zero_of_not_coprime_Qbad hb'_mon hcop_cb hQu_c_ne (dvd_mul_left _ _) hcop0_c]
        simp
      · rfl
    rw [hsum0, abs_zero]
    exact mul_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) (Real.rpow_nonneg (by positivity) _)
  -- Apply equivariant `M`-twisted freezing to BOTH `a'` and `c'`!
  have hfr_a := moebius_M_twisted_subfibre_eq_psi2_equivariant (L := L) hcard hra_mon hd'_mon hcop_ad
    (by omega) hQu_a_ne (dvd_mul_right Q_bad_a Q_bad_c) (by rwa [hd_sub_a]) hcop0_a
  have hfr_c := moebius_M_twisted_subfibre_eq_psi2_equivariant (L := L) hcard hrc_mon hb'_mon hcop_cb
    (by omega) hQu_c_ne (dvd_mul_left Q_bad_c Q_bad_a) (by rwa [hd_sub_c]) hcop0_c
  rcases hfr_a with ⟨ε_a, γ_a, u_a, hε_a, ⟨hsplitGa, hGacard⟩, hd'_ne_Ga, hu_a_sq, hγ_a_iff, hu_a_frob, hγ_a_frob, hsub_a⟩
  rcases hfr_c with ⟨ε_c, γ_c, u_c, hε_c, ⟨hsplitGc, hGccard⟩, hb'_ne_Gc, hu_c_sq, _, hu_c_frob, hγ_c_frob, hsub_c⟩
  set rootsGa := (Q_good_a.map ι).roots.toFinset
  set rootsGc := (Q_good_c.map ι).roots.toFinset
  set rootsGad := (g_ad.map ι).roots.toFinset
  set rootsGcb := (g_cb.map ι).roots.toFinset
  have hGad_card : rootsGad.card = g_ad.natDegree :=
    (monic_squarefree_splits_finset (L := L) hgad_mon hgad_sqf).2
  have hGcb_card : rootsGcb.card = g_cb.natDegree :=
    (monic_squarefree_splits_finset (L := L) hgcb_mon hgcb_sqf).2
  set rootsGad_act := rootsGad.filter fun α ↦ d'.eval₂ ι α ≠ 0
  set rootsGcb_act := rootsGcb.filter fun α ↦ b'.eval₂ ι α ≠ 0
  let u_ad : L → L := fun α ↦ sqrtL (r_a.eval₂ ι α / d'.eval₂ ι α)
  let u_cb : L → L := fun α ↦ sqrtL (r_c.eval₂ ι α / b'.eval₂ ι α)
  have hu_ad_frob : ∀ α : L, (u_ad α) ^ (2 ^ a) = u_ad (α ^ (2 ^ a)) := fun α ↦ by
    apply sq_injective_char2
    rw [← pow_mul, mul_comm (2 ^ a) 2, pow_mul, sqrtL_sq, sqrtL_sq, div_pow,
      eval₂_pow_two_pow hcard, eval₂_pow_two_pow hcard]
  have hu_cb_frob : ∀ α : L, (u_cb α) ^ (2 ^ a) = u_cb (α ^ (2 ^ a)) := fun α ↦ by
    apply sq_injective_char2
    rw [← pow_mul, mul_comm (2 ^ a) 2, pow_mul, sqrtL_sq, sqrtL_sq, div_pow,
      eval₂_pow_two_pow hcard, eval₂_pow_two_pow hcard]
  -- Split all 4 root sets into fixed (`Q_fr = 0`) vs free (`Q_fr ≠ 0`)!
  set rootsGa_fix := rootsGa.filter fun β ↦ Q_fr.eval₂ ι β = 0
  set rootsGa_free := rootsGa.filter fun β ↦ Q_fr.eval₂ ι β ≠ 0
  set rootsGc_fix := rootsGc.filter fun β ↦ Q_fr.eval₂ ι β = 0
  set rootsGc_free := rootsGc.filter fun β ↦ Q_fr.eval₂ ι β ≠ 0
  set rootsGad_fix := rootsGad_act.filter fun α ↦ Q_fr.eval₂ ι (α ^ 2) = 0
  set rootsGad_free := rootsGad_act.filter fun α ↦ Q_fr.eval₂ ι (α ^ 2) ≠ 0
  set rootsGcb_fix := rootsGcb_act.filter fun α ↦ Q_fr.eval₂ ι (α ^ 2) = 0
  set rootsGcb_free := rootsGcb_act.filter fun α ↦ Q_fr.eval₂ ι (α ^ 2) ≠ 0
  have hsum_D' : Q_fr.natDegree + e_inf + D' = (m + 3) / 4 := hsum_D
  have hV_deg_a : ∀ v : F[X], v.degree < (D' : ℕ) →
      (Q_fr * v).degree < ((((r_a.natDegree - d'.natDegree + 3) / 4 -
        (if Even (r_a.natDegree - d'.natDegree) then
          (r_a.natDegree + d'.natDegree) / 2 - 1 - Q_u_a.natDegree + 1 else 0) : ℕ) : WithBot ℕ)) := by
    intro v hv
    rw [heinf_a, hd_sub_a]
    exact lt_of_lt_of_le (degree_mul_lt_of_monic' hQfr_mon hv) (Nat.cast_le.mpr (by omega))
  have hV_deg_c : ∀ v : F[X], v.degree < (D' : ℕ) →
      (Q_fr * v).degree < ((((r_c.natDegree - b'.natDegree + 3) / 4 -
        (if Even (r_c.natDegree - b'.natDegree) then
          (r_c.natDegree + b'.natDegree) / 2 - 1 - Q_u_c.natDegree + 1 else 0) : ℕ) : WithBot ℕ)) := by
    intro v hv
    rw [heinf_c, hd_sub_c]
    exact lt_of_lt_of_le (degree_mul_lt_of_monic' hQfr_mon hv) (Nat.cast_le.mpr (by omega))
  -- Case 2: some fixed pole vanishes at `w0` -> entire coset sum is 0!
  by_cases hfix_ne :
      (∀ β ∈ rootsGa_fix, w0.eval₂ ι β + u_a β ≠ 0) ∧
      (∀ β ∈ rootsGc_fix, w0.eval₂ ι β + u_c β ≠ 0) ∧
      (∀ α ∈ rootsGad_fix, w0.eval₂ ι (α ^ 2) + u_ad α ≠ 0) ∧
      (∀ α ∈ rootsGcb_fix, w0.eval₂ ι (α ^ 2) + u_cb α ≠ 0)
  swap
  · refine ⟨0, Nat.zero_le _, ?_⟩
    have hsum0 : (∑ v ∈ (finite_degree_lt (F := F) D').toFinset,
        let w := w0 + Q_fr * v
        let a' := r_a + d' * fourPowComp w
        let c' := r_c + b' * fourPowComp w
        if IsCoprime a' g_ad ∧ IsCoprime c' g_cb then (moebius a' : ℝ) * (moebius c' : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have hv_deg : v.degree < (D' : ℕ) := (finite_degree_lt (F := F) D').mem_toFinset.mp hv
      dsimp only
      split_ifs with hcop_ac
      · have hnotboth : ¬ ((r_a + d' * fourPowComp (w0 + Q_fr * v)).Separable ∧
            (r_c + b' * fourPowComp (w0 + Q_fr * v)).Separable) := by
          rintro ⟨hsa, hsc⟩
          apply hfix_ne
          refine ⟨fun β hβ ↦ ?_, fun β hβ ↦ ?_, fun α hα ↦ ?_, fun α hα ↦ ?_⟩
          · obtain ⟨hβG, hQ0⟩ := Finset.mem_filter.mp hβ
            have hne := (hsub_a v (hV_deg_a v hv_deg)).2.1.mp hsa β hβG
            rwa [Polynomial.eval₂_add, Polynomial.eval₂_mul, hQ0, zero_mul, add_zero] at hne
          · obtain ⟨hβG, hQ0⟩ := Finset.mem_filter.mp hβ
            have hne := (hsub_c v (hV_deg_c v hv_deg)).2.1.mp hsc β hβG
            rwa [Polynomial.eval₂_add, Polynomial.eval₂_mul, hQ0, zero_mul, add_zero] at hne
          · obtain ⟨hαA, hQ0⟩ := Finset.mem_filter.mp hα
            have hne := (sum3_coprime_factor_iff (L := L) hcop_ad hgad_mon hgad_sqf).mp hcop_ac.1 α hαA
            rwa [Polynomial.eval₂_add, Polynomial.eval₂_mul, hQ0, zero_mul, add_zero] at hne
          · obtain ⟨hαB, hQ0⟩ := Finset.mem_filter.mp hα
            have hne := (sum3_coprime_factor_iff (L := L) hcop_cb hgcb_mon hgcb_sqf).mp hcop_ac.2 α hαB
            rwa [Polynomial.eval₂_add, Polynomial.eval₂_mul, hQ0, zero_mul, add_zero] at hne
        by_cases hsa : (r_a + d' * fourPowComp (w0 + Q_fr * v)).Separable
        · have hnotc : ¬ (r_c + b' * fourPowComp (w0 + Q_fr * v)).Separable := fun hsc ↦ hnotboth ⟨hsa, hsc⟩
          rw [moebius_eq_zero_of_not_separable hnotc]; simp
        · rw [moebius_eq_zero_of_not_separable hsa]; simp
      · rfl
    rw [hsum0, abs_zero]
    exact mul_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) (Real.rpow_nonneg (by positivity) _)
  -- Pull fixed-pole sums `fixedSum_a, fixedSum_c` into `F`!
  set fixedSum_a : L := ∑ β ∈ rootsGa_fix, γ_a β / (w0.eval₂ ι β + u_a β)
  set fixedSum_c : L := ∑ β ∈ rootsGc_fix, γ_c β / (w0.eval₂ ι β + u_c β)
  have hfix_a_inF : ∃ c_fa : F, ι c_fa = fixedSum_a := by
    apply exists_algebraMap_of_pow_two_pow_eq' hcard
    rw [show fixedSum_a = ∑ β ∈ rootsGa_fix, γ_a β / (w0.eval₂ ι β + u_a β) from rfl,
      sum_pow_two_pow]
    refine Finset.sum_bij (fun β _ ↦ β ^ (2 ^ a)) ?_ ?_ ?_ ?_
    · intro β hβ
      obtain ⟨hβG, hQ0⟩ := Finset.mem_filter.mp hβ
      refine Finset.mem_filter.mpr ⟨frob_mem_roots_toFinset hcard hQgood_a_mon.ne_zero hβG, ?_⟩
      rw [eval₂_pow_two_pow hcard, hQ0, zero_pow (by positivity)]
    · intro _ _ _ _ he; exact pow_two_pow_injective_of_charTwo (F := F) (L := L) a he
    · intro β hβ
      have hbij := Finite.injective_iff_bijective.mp
        (show Function.Injective (fun x : {x // x ∈ rootsGa_fix} ↦
          (⟨x.1 ^ (2 ^ a), Finset.mem_filter.mpr ⟨frob_mem_roots_toFinset hcard hQgood_a_mon.ne_zero
            (Finset.mem_filter.mp x.2).1, by rw [eval₂_pow_two_pow hcard, (Finset.mem_filter.mp x.2).2,
              zero_pow (by positivity)]⟩⟩ : {x // x ∈ rootsGa_fix})) from
          fun x y hxy ↦ Subtype.ext (pow_two_pow_injective_of_charTwo (F := F) (L := L) a (congrArg Subtype.val hxy)))
      obtain ⟨⟨γ, hγ⟩, hγeq⟩ := hbij.2 ⟨β, hβ⟩
      exact ⟨γ, hγ, congrArg Subtype.val hγeq⟩
    · intro β hβ
      have hβG := (Finset.mem_filter.mp hβ).1
      rw [div_pow, add_pow_two_pow, ← eval₂_pow_two_pow hcard, hu_a_frob β hβG, hγ_a_frob β hβG]
  have hfix_c_inF : ∃ c_fc : F, ι c_fc = fixedSum_c := by
    apply exists_algebraMap_of_pow_two_pow_eq' hcard
    rw [show fixedSum_c = ∑ β ∈ rootsGc_fix, γ_c β / (w0.eval₂ ι β + u_c β) from rfl,
      sum_pow_two_pow]
    refine Finset.sum_bij (fun β _ ↦ β ^ (2 ^ a)) ?_ ?_ ?_ ?_
    · intro β hβ
      obtain ⟨hβG, hQ0⟩ := Finset.mem_filter.mp hβ
      refine Finset.mem_filter.mpr ⟨frob_mem_roots_toFinset hcard hQgood_c_mon.ne_zero hβG, ?_⟩
      rw [eval₂_pow_two_pow hcard, hQ0, zero_pow (by positivity)]
    · intro _ _ _ _ he; exact pow_two_pow_injective_of_charTwo (F := F) (L := L) a he
    · intro β hβ
      have hbij := Finite.injective_iff_bijective.mp
        (show Function.Injective (fun x : {x // x ∈ rootsGc_fix} ↦
          (⟨x.1 ^ (2 ^ a), Finset.mem_filter.mpr ⟨frob_mem_roots_toFinset hcard hQgood_c_mon.ne_zero
            (Finset.mem_filter.mp x.2).1, by rw [eval₂_pow_two_pow hcard, (Finset.mem_filter.mp x.2).2,
              zero_pow (by positivity)]⟩⟩ : {x // x ∈ rootsGc_fix})) from
          fun x y hxy ↦ Subtype.ext (pow_two_pow_injective_of_charTwo (F := F) (L := L) a (congrArg Subtype.val hxy)))
      obtain ⟨⟨γ, hγ⟩, hγeq⟩ := hbij.2 ⟨β, hβ⟩
      exact ⟨γ, hγ, congrArg Subtype.val hγeq⟩
    · intro β hβ
      have hβG := (Finset.mem_filter.mp hβ).1
      rw [div_pow, add_pow_two_pow, ← eval₂_pow_two_pow hcard, hu_c_frob β hβG, hγ_c_frob β hβG]
  obtain ⟨c_fa, hc_fa⟩ := hfix_a_inF
  obtain ⟨c_fc, hc_fc⟩ := hfix_c_inF
  -- Build the 4-tag free-pole index `IdxFin ⊆ Fin 4 × L`!
  let IdxFin : Finset (Fin 4 × L) :=
    (rootsGa_free.image fun β ↦ ((0 : Fin 4), β)) ∪
    ((rootsGc_free.image fun β ↦ ((1 : Fin 4), β)) ∪
    ((rootsGad_free.image fun α ↦ ((2 : Fin 4), α)) ∪
     (rootsGcb_free.image fun α ↦ ((3 : Fin 4), α))))
  set K : ℕ := IdxFin.card
  let eIdx : Fin K ≃ {p : Fin 4 × L // p ∈ IdxFin} := (Fintype.equivFinOfCardEq (Fintype.card_coe IdxFin)).symm
  have hK_le : K ≤ Q_good_a.natDegree + Q_good_c.natDegree + g_ad.natDegree + g_cb.natDegree := by
    have h1 : rootsGa_free.card ≤ Q_good_a.natDegree := (Finset.card_filter_le _ _).trans_eq hGacard
    have h2 : rootsGc_free.card ≤ Q_good_c.natDegree := (Finset.card_filter_le _ _).trans_eq hGccard
    have h3 : rootsGad_free.card ≤ g_ad.natDegree :=
      ((Finset.card_filter_le _ _).trans (Finset.card_filter_le _ _)).trans_eq hGad_card
    have h4 : rootsGcb_free.card ≤ g_cb.natDegree :=
      ((Finset.card_filter_le _ _).trans (Finset.card_filter_le _ _)).trans_eq hGcb_card
    have hu1 := Finset.card_union_le (rootsGa_free.image fun β ↦ ((0 : Fin 4), β))
      ((rootsGc_free.image fun β ↦ ((1 : Fin 4), β)) ∪
       ((rootsGad_free.image fun α ↦ ((2 : Fin 4), α)) ∪ (rootsGcb_free.image fun α ↦ ((3 : Fin 4), α))))
    have hu2 := Finset.card_union_le (rootsGc_free.image fun β ↦ ((1 : Fin 4), β))
      ((rootsGad_free.image fun α ↦ ((2 : Fin 4), α)) ∪ (rootsGcb_free.image fun α ↦ ((3 : Fin 4), α)))
    have hu3 := Finset.card_union_le (rootsGad_free.image fun α ↦ ((2 : Fin 4), α))
      (rootsGcb_free.image fun α ↦ ((3 : Fin 4), α))
    have hi1 : (rootsGa_free.image fun β ↦ ((0 : Fin 4), β)).card ≤ rootsGa_free.card := Finset.card_image_le
    have hi2 : (rootsGc_free.image fun β ↦ ((1 : Fin 4), β)).card ≤ rootsGc_free.card := Finset.card_image_le
    have hi3 : (rootsGad_free.image fun α ↦ ((2 : Fin 4), α)).card ≤ rootsGad_free.card := Finset.card_image_le
    have hi4 : (rootsGcb_free.image fun α ↦ ((3 : Fin 4), α)).card ≤ rootsGcb_free.card := Finset.card_image_le
    dsimp only [K, IdxFin] at hu1 ⊢; omega
  have hmem_Idx : ∀ p : Fin 4 × L, p ∈ IdxFin ↔
      (p.1 = 0 ∧ p.2 ∈ rootsGa_free) ∨ (p.1 = 1 ∧ p.2 ∈ rootsGc_free) ∨
      (p.1 = 2 ∧ p.2 ∈ rootsGad_free) ∨ (p.1 = 3 ∧ p.2 ∈ rootsGcb_free) := by
    rintro ⟨tag, x⟩
    simp only [IdxFin, Finset.mem_union, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro (⟨y, hy, h1, h2⟩ | ⟨y, hy, h1, h2⟩ | ⟨y, hy, h1, h2⟩ | ⟨y, hy, h1, h2⟩)
      · exact Or.inl ⟨h1.symm, h2 ▸ hy⟩
      · exact Or.inr (Or.inl ⟨h1.symm, h2 ▸ hy⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h1.symm, h2 ▸ hy⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h1.symm, h2 ▸ hy⟩))
    · rintro (⟨rfl, hx⟩ | ⟨rfl, hx⟩ | ⟨rfl, hx⟩ | ⟨rfl, hx⟩)
      · exact Or.inl ⟨x, hx, rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨x, hx, rfl, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨x, hx, rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨x, hx, rfl, rfl⟩))
  let β_fn : Fin K → L := fun j ↦
    if (eIdx j).1.1 = 0 ∨ (eIdx j).1.1 = 1 then (eIdx j).1.2 else ((eIdx j).1.2) ^ 2
  let u_fn : Fin K → L := fun j ↦
    if (eIdx j).1.1 = 0 then (w0.eval₂ ι (eIdx j).1.2 + u_a (eIdx j).1.2) / Q_fr.eval₂ ι (eIdx j).1.2
    else if (eIdx j).1.1 = 1 then (w0.eval₂ ι (eIdx j).1.2 + u_c (eIdx j).1.2) / Q_fr.eval₂ ι (eIdx j).1.2
    else if (eIdx j).1.1 = 2 then (w0.eval₂ ι ((eIdx j).1.2 ^ 2) + u_ad (eIdx j).1.2) / Q_fr.eval₂ ι ((eIdx j).1.2 ^ 2)
    else (w0.eval₂ ι ((eIdx j).1.2 ^ 2) + u_cb (eIdx j).1.2) / Q_fr.eval₂ ι ((eIdx j).1.2 ^ 2)
  let γ_fn : Fin K → L := fun j ↦
    if (eIdx j).1.1 = 0 then γ_a (eIdx j).1.2 / Q_fr.eval₂ ι (eIdx j).1.2
    else if (eIdx j).1.1 = 1 then γ_c (eIdx j).1.2 / Q_fr.eval₂ ι (eIdx j).1.2
    else 0
  -- Hypothesis 1: Frobenius equivariance
  have hFrob : ∃ σ : Equiv.Perm (Fin K), ∀ j : Fin K,
      β_fn (σ j) = (β_fn j) ^ (2 ^ a) ∧
      u_fn (σ j) = (u_fn j) ^ (2 ^ a) ∧
      γ_fn (σ j) = (γ_fn j) ^ (2 ^ a) := by
    have hGa_frob : ∀ β ∈ rootsGa_free, β ^ (2 ^ a) ∈ rootsGa_free := fun β hβ ↦ by
      obtain ⟨hβG, hQne⟩ := Finset.mem_filter.mp hβ
      refine Finset.mem_filter.mpr ⟨frob_mem_roots_toFinset hcard hQgood_a_mon.ne_zero hβG, ?_⟩
      rw [eval₂_pow_two_pow hcard]; exact pow_ne_zero _ hQne
    have hGc_frob : ∀ β ∈ rootsGc_free, β ^ (2 ^ a) ∈ rootsGc_free := fun β hβ ↦ by
      obtain ⟨hβG, hQne⟩ := Finset.mem_filter.mp hβ
      refine Finset.mem_filter.mpr ⟨frob_mem_roots_toFinset hcard hQgood_c_mon.ne_zero hβG, ?_⟩
      rw [eval₂_pow_two_pow hcard]; exact pow_ne_zero _ hQne
    have hGad_frob : ∀ α ∈ rootsGad_free, α ^ (2 ^ a) ∈ rootsGad_free := fun α hα ↦ by
      obtain ⟨hαA, hQne⟩ := Finset.mem_filter.mp hα
      obtain ⟨hαG, hdne⟩ := Finset.mem_filter.mp hαA
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨frob_mem_roots_toFinset hcard hgad_mon.ne_zero hαG, ?_⟩, ?_⟩
      · rw [eval₂_pow_two_pow hcard]; exact pow_ne_zero _ hdne
      · rw [← pow_mul, mul_comm (2 ^ a) 2, pow_mul, eval₂_pow_two_pow hcard]; exact pow_ne_zero _ hQne
    have hGcb_frob : ∀ α ∈ rootsGcb_free, α ^ (2 ^ a) ∈ rootsGcb_free := fun α hα ↦ by
      obtain ⟨hαB, hQne⟩ := Finset.mem_filter.mp hα
      obtain ⟨hαG, hbne⟩ := Finset.mem_filter.mp hαB
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨frob_mem_roots_toFinset hcard hgcb_mon.ne_zero hαG, ?_⟩, ?_⟩
      · rw [eval₂_pow_two_pow hcard]; exact pow_ne_zero _ hbne
      · rw [← pow_mul, mul_comm (2 ^ a) 2, pow_mul, eval₂_pow_two_pow hcard]; exact pow_ne_zero _ hQne
    let frobSub : {p : Fin 4 × L // p ∈ IdxFin} → {p : Fin 4 × L // p ∈ IdxFin} := fun x ↦
      ⟨(x.1.1, x.1.2 ^ (2 ^ a)), by
        rw [hmem_Idx]
        rcases (hmem_Idx x.1).mp x.2 with ⟨h0, hx⟩ | ⟨h1, hx⟩ | ⟨h2, hx⟩ | ⟨h3, hx⟩
        · exact Or.inl ⟨h0, hGa_frob _ hx⟩
        · exact Or.inr (Or.inl ⟨h1, hGc_frob _ hx⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨h2, hGad_frob _ hx⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨h3, hGcb_frob _ hx⟩))⟩
    have hfrob_inj : Function.Injective frobSub := fun x y hxy ↦ Subtype.ext (Prod.ext
      (congrArg (fun z ↦ z.1.1) hxy)
      (pow_two_pow_injective_of_charTwo (F := F) (L := L) a (congrArg (fun z ↦ z.1.2) hxy)))
    let σ_sub : Equiv.Perm {p : Fin 4 × L // p ∈ IdxFin} :=
      Equiv.ofBijective frobSub (Finite.injective_iff_bijective.mp hfrob_inj)
    let σ : Equiv.Perm (Fin K) := (eIdx.trans σ_sub).trans eIdx.symm
    refine ⟨σ, fun j ↦ ?_⟩
    have hσ_app : eIdx (σ j) = frobSub (eIdx j) := by simp [σ, σ_sub]
    have hpow2 : ∀ z : L, (z ^ (2 ^ a)) ^ 2 = (z ^ 2) ^ (2 ^ a) := fun z ↦ by
      rw [← pow_mul, mul_comm (2 ^ a) 2, pow_mul]
    rcases (hmem_Idx (eIdx j).1).mp (eIdx j).2 with ⟨htag, hx⟩ | ⟨htag, hx⟩ | ⟨htag, hx⟩ | ⟨htag, hx⟩
    · simp only [β_fn, u_fn, γ_fn, hσ_app, frobSub, htag, true_or, ↓reduceIte]
      have hxG := (Finset.mem_filter.mp hx).1
      refine ⟨trivial, ?_, ?_⟩
      · rw [div_pow, add_pow_two_pow, ← eval₂_pow_two_pow hcard, ← eval₂_pow_two_pow hcard, hu_a_frob _ hxG]
      · rw [div_pow, ← eval₂_pow_two_pow hcard, hγ_a_frob _ hxG]
    · simp only [β_fn, u_fn, γ_fn, hσ_app, frobSub, htag, or_true, show (1 : Fin 4) ≠ 0 by decide, ↓reduceIte]
      have hxG := (Finset.mem_filter.mp hx).1
      refine ⟨trivial, ?_, ?_⟩
      · rw [div_pow, add_pow_two_pow, ← eval₂_pow_two_pow hcard, ← eval₂_pow_two_pow hcard, hu_c_frob _ hxG]
      · rw [div_pow, ← eval₂_pow_two_pow hcard, hγ_c_frob _ hxG]
    · simp only [β_fn, u_fn, γ_fn, hσ_app, frobSub, htag, show (2 : Fin 4) ≠ 0 by decide,
        show (2 : Fin 4) ≠ 1 by decide, or_self, ↓reduceIte]
      refine ⟨hpow2 _, ?_, by simp⟩
      rw [hpow2, div_pow, add_pow_two_pow, ← eval₂_pow_two_pow hcard, ← eval₂_pow_two_pow hcard, hu_ad_frob]
    · simp only [β_fn, u_fn, γ_fn, hσ_app, frobSub, htag, show (3 : Fin 4) ≠ 0 by decide,
        show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide, or_self, ↓reduceIte]
      refine ⟨hpow2 _, ?_, by simp⟩
      rw [hpow2, div_pow, add_pow_two_pow, ← eval₂_pow_two_pow hcard, ← eval₂_pow_two_pow hcard, hu_cb_frob]
  -- Hypothesis 2: Active clusters ≥ `D' - 1` (singleton `{j0}` via cross-identity `r_a * b' + r_c * d' = h'`!)
  have hAct : D' - 1 ≤ ((Finset.univ.image β_fn).filter (fun b ↦
      ∃ c : L, (∑ j ∈ Finset.univ.filter (fun j ↦ β_fn j = b ∧ u_fn j = c), γ_fn j) ≠ 0)).card := by
    refine ha₁_good.trans (Finset.card_le_card ?_)
    intro β hβ
    obtain ⟨hβ_free, hh'ne, hW2ne⟩ := Finset.mem_filter.mp hβ
    obtain ⟨hβGa, hQne⟩ := Finset.mem_filter.mp hβ_free
    have hmem0 : ((0 : Fin 4), β) ∈ IdxFin := (hmem_Idx _).mpr (Or.inl ⟨rfl, hβ_free⟩)
    let j0 : Fin K := eIdx.symm ⟨((0 : Fin 4), β), hmem0⟩
    have hj0_eq : eIdx j0 = ⟨((0 : Fin 4), β), hmem0⟩ := eIdx.apply_symm_apply _
    have hj0_β : β_fn j0 = β := by simp [β_fn, hj0_eq]
    have hj0_u : u_fn j0 = (w0.eval₂ ι β + u_a β) / Q_fr.eval₂ ι β := by simp [u_fn, hj0_eq]
    have hj0_γ : γ_fn j0 = γ_a β / Q_fr.eval₂ ι β := by simp [γ_fn, hj0_eq]
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j0, Finset.mem_univ j0, hj0_β⟩, u_fn j0, ?_⟩
    set clus := Finset.univ.filter (fun j : Fin K ↦ β_fn j = β ∧ u_fn j = u_fn j0)
    have hj0_mem : j0 ∈ clus := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0_β, rfl⟩
    have hsum_single : ∑ j ∈ clus, γ_fn j = γ_fn j0 := by
      rw [← Finset.sum_subset (Finset.singleton_subset_iff.mpr hj0_mem), Finset.sum_singleton]
      intro j hj_cl hj_not
      obtain ⟨_, hj_β, hj_u⟩ := Finset.mem_filter.mp hj_cl
      rcases (hmem_Idx (eIdx j).1).mp (eIdx j).2 with ⟨htag, _⟩ | ⟨htag, hx⟩ | ⟨htag, _⟩ | ⟨htag, _⟩
      · exfalso; apply hj_not
        have hval : (eIdx j).1.2 = β := by simpa [β_fn, htag] using hj_β
        have hj_eq : j = j0 := eIdx.injective (Subtype.ext (Prod.ext (by rw [htag, hj0_eq]) (by rw [hval, hj0_eq])))
        exact Finset.mem_singleton.mpr hj_eq
      · exfalso
        have hval : (eIdx j).1.2 = β := by simpa [β_fn, htag] using hj_β
        have hβGc : β ∈ rootsGc := hval ▸ (Finset.mem_filter.mp hx).1
        have hu_eq : (w0.eval₂ ι β + u_c β) / Q_fr.eval₂ ι β = (w0.eval₂ ι β + u_a β) / Q_fr.eval₂ ι β := by
          simpa [u_fn, htag, hval, hj0_u] using hj_u
        have huc_ua : u_c β = u_a β := add_left_cancel (div_left_inj' hQne |>.mp hu_eq)
        have hsq_eq : r_a.eval₂ ι (sqrtL β) / d'.eval₂ ι (sqrtL β) =
            r_c.eval₂ ι (sqrtL β) / b'.eval₂ ι (sqrtL β) := by
          rw [← hu_a_sq β hβGa, ← hu_c_sq β hβGc, huc_ua]
        have hd'_ne := hd'_ne_Ga β hβGa
        have hb'_ne := hb'_ne_Gc β hβGc
        have hcross_ev := congrArg (Polynomial.eval₂ ι (sqrtL β)) hcross
        rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul] at hcross_ev
        have hmul_eq : r_a.eval₂ ι (sqrtL β) * b'.eval₂ ι (sqrtL β) =
            r_c.eval₂ ι (sqrtL β) * d'.eval₂ ι (sqrtL β) := by
          have := (div_eq_div_iff hd'_ne hb'_ne).mp hsq_eq
          exact this
        rw [hmul_eq, CharTwo.add_self_eq_zero] at hcross_ev
        exact hh'ne hcross_ev.symm
      · simp [γ_fn, htag]
      · simp [γ_fn, htag]
    rw [hsum_single, hj0_γ]
    have hγa_ne : γ_a β ≠ 0 := fun h0 ↦ hW2ne ((hγ_a_iff β hβGa).mp h0)
    exact div_ne_zero hγa_ne hQne
  -- PolyOf equivalence `Fin D' → F` ↔ `degree < D'`
  let polyOf : (Fin D' → F) → F[X] := fun v ↦ ((Polynomial.degreeLTEquiv F D').symm v : F[X])
  have hpolyOf_deg : ∀ v : Fin D' → F, (polyOf v).degree < (D' : ℕ) :=
    fun v ↦ Polynomial.mem_degreeLT.mp ((Polynomial.degreeLTEquiv F D').symm v).2
  have hpolyOf_eval : ∀ (v : Fin D' → F) (z : L),
      (polyOf v).eval₂ ι z = ∑ i : Fin D', ι (v i) * z ^ (i : ℕ) :=
    fun v z ↦ eval₂_degreeLTEquiv_symm ι v z
  -- Good-`v` equivalence
  have hgood_iff : ∀ v : Fin D' → F,
      ((r_a + d' * fourPowComp (w0 + Q_fr * polyOf v)).Separable ∧
       (r_c + b' * fourPowComp (w0 + Q_fr * polyOf v)).Separable ∧
       IsCoprime (r_a + d' * fourPowComp (w0 + Q_fr * polyOf v)) g_ad ∧
       IsCoprime (r_c + b' * fourPowComp (w0 + Q_fr * polyOf v)) g_cb) ↔
      (∀ j : Fin K, (∑ i : Fin D', ι (v i) * β_fn j ^ (i : ℕ)) + u_fn j ≠ 0) := fun v ↦ by
    have hc1 := sum3_coprime_factor_iff (L := L) hcop_ad hgad_mon hgad_sqf (w := w0 + Q_fr * polyOf v)
    have hc2 := sum3_coprime_factor_iff (L := L) hcop_cb hgcb_mon hgcb_sqf (w := w0 + Q_fr * polyOf v)
    dsimp only at hc1 hc2
    rw [(hsub_a (polyOf v) (hV_deg_a (polyOf v) (hpolyOf_deg v))).2.1,
      (hsub_c (polyOf v) (hV_deg_c (polyOf v) (hpolyOf_deg v))).2.1, hc1, hc2]
    constructor
    · rintro ⟨hA, hC, hGad, hGcb⟩ j
      rcases (hmem_Idx (eIdx j).1).mp (eIdx j).2 with ⟨htag, hx⟩ | ⟨htag, hx⟩ | ⟨htag, hx⟩ | ⟨htag, hx⟩
      · simp only [β_fn, u_fn, htag, true_or, ↓reduceIte]
        obtain ⟨hxG, hQne⟩ := Finset.mem_filter.mp hx
        have hne := hA _ hxG
        rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hpolyOf_eval] at hne
        intro h0; apply hne
        have hmul := congrArg (· * Q_fr.eval₂ ι (eIdx j).1.2) h0
        rw [zero_mul, add_mul, div_mul_cancel₀ _ hQne] at hmul; linear_combination hmul
      · simp only [β_fn, u_fn, htag, or_true, show (1 : Fin 4) ≠ 0 by decide, ↓reduceIte]
        obtain ⟨hxG, hQne⟩ := Finset.mem_filter.mp hx
        have hne := hC _ hxG
        rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hpolyOf_eval] at hne
        intro h0; apply hne
        have hmul := congrArg (· * Q_fr.eval₂ ι (eIdx j).1.2) h0
        rw [zero_mul, add_mul, div_mul_cancel₀ _ hQne] at hmul; linear_combination hmul
      · simp only [β_fn, u_fn, htag, show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide,
          or_self, ↓reduceIte]
        obtain ⟨hxA, hQne⟩ := Finset.mem_filter.mp hx
        have hne := hGad _ hxA
        rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hpolyOf_eval] at hne
        intro h0; apply hne
        have hmul := congrArg (· * Q_fr.eval₂ ι ((eIdx j).1.2 ^ 2)) h0
        rw [zero_mul, add_mul, div_mul_cancel₀ _ hQne] at hmul; linear_combination hmul
      · simp only [β_fn, u_fn, htag, show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide,
          show (3 : Fin 4) ≠ 2 by decide, or_self, ↓reduceIte]
        obtain ⟨hxB, hQne⟩ := Finset.mem_filter.mp hx
        have hne := hGcb _ hxB
        rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hpolyOf_eval] at hne
        intro h0; apply hne
        have hmul := congrArg (· * Q_fr.eval₂ ι ((eIdx j).1.2 ^ 2)) h0
        rw [zero_mul, add_mul, div_mul_cancel₀ _ hQne] at hmul; linear_combination hmul
    · intro hall
      refine ⟨fun β hβ ↦ ?_, fun β hβ ↦ ?_, fun α hα ↦ ?_, fun α hα ↦ ?_⟩
      · by_cases hQ0 : Q_fr.eval₂ ι β = 0
        · rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hQ0, zero_mul, add_zero]
          exact hfix_ne.1 β (Finset.mem_filter.mpr ⟨hβ, hQ0⟩)
        · have hmem : ((0 : Fin 4), β) ∈ IdxFin := (hmem_Idx _).mpr (Or.inl ⟨rfl, Finset.mem_filter.mpr ⟨hβ, hQ0⟩⟩)
          let j : Fin K := eIdx.symm ⟨((0 : Fin 4), β), hmem⟩
          have hj_eq : eIdx j = ⟨((0 : Fin 4), β), hmem⟩ := eIdx.apply_symm_apply _
          have hne := hall j; simp only [β_fn, u_fn, hj_eq, true_or, ↓reduceIte] at hne
          rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hpolyOf_eval]
          intro h0; apply hne; apply mul_right_cancel₀ hQ0
          rw [zero_mul, add_mul, div_mul_cancel₀ _ hQ0]; linear_combination h0
      · by_cases hQ0 : Q_fr.eval₂ ι β = 0
        · rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hQ0, zero_mul, add_zero]
          exact hfix_ne.2.1 β (Finset.mem_filter.mpr ⟨hβ, hQ0⟩)
        · have hmem : ((1 : Fin 4), β) ∈ IdxFin := (hmem_Idx _).mpr (Or.inr (Or.inl ⟨rfl, Finset.mem_filter.mpr ⟨hβ, hQ0⟩⟩))
          let j : Fin K := eIdx.symm ⟨((1 : Fin 4), β), hmem⟩
          have hj_eq : eIdx j = ⟨((1 : Fin 4), β), hmem⟩ := eIdx.apply_symm_apply _
          have hne := hall j; simp only [β_fn, u_fn, hj_eq, or_true, show (1 : Fin 4) ≠ 0 by decide, ↓reduceIte] at hne
          rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hpolyOf_eval]
          intro h0; apply hne; apply mul_right_cancel₀ hQ0
          rw [zero_mul, add_mul, div_mul_cancel₀ _ hQ0]; linear_combination h0
      · by_cases hQ0 : Q_fr.eval₂ ι (α ^ 2) = 0
        · rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hQ0, zero_mul, add_zero]
          exact hfix_ne.2.2.1 α (Finset.mem_filter.mpr ⟨hα, hQ0⟩)
        · have hmem : ((2 : Fin 4), α) ∈ IdxFin :=
            (hmem_Idx _).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, Finset.mem_filter.mpr ⟨hα, hQ0⟩⟩)))
          let j : Fin K := eIdx.symm ⟨((2 : Fin 4), α), hmem⟩
          have hj_eq : eIdx j = ⟨((2 : Fin 4), α), hmem⟩ := eIdx.apply_symm_apply _
          have hne := hall j
          simp only [β_fn, u_fn, hj_eq, show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide,
            or_self, ↓reduceIte] at hne
          rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hpolyOf_eval]
          intro h0; apply hne; apply mul_right_cancel₀ hQ0
          rw [zero_mul, add_mul, div_mul_cancel₀ _ hQ0]; linear_combination h0
      · by_cases hQ0 : Q_fr.eval₂ ι (α ^ 2) = 0
        · rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hQ0, zero_mul, add_zero]
          exact hfix_ne.2.2.2 α (Finset.mem_filter.mpr ⟨hα, hQ0⟩)
        · have hmem : ((3 : Fin 4), α) ∈ IdxFin :=
            (hmem_Idx _).mpr (Or.inr (Or.inr (Or.inr ⟨rfl, Finset.mem_filter.mpr ⟨hα, hQ0⟩⟩)))
          let j : Fin K := eIdx.symm ⟨((3 : Fin 4), α), hmem⟩
          have hj_eq : eIdx j = ⟨((3 : Fin 4), α), hmem⟩ := eIdx.apply_symm_apply _
          have hne := hall j
          simp only [β_fn, u_fn, hj_eq, show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide,
            show (3 : Fin 4) ≠ 2 by decide, or_self, ↓reduceIte] at hne
          rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hpolyOf_eval]
          intro h0; apply hne; apply mul_right_cancel₀ hQ0
          rw [zero_mul, add_mul, div_mul_cancel₀ _ hQ0]; linear_combination h0
  -- Phase matching `phaseF`
  have hphase_ex : ∀ v : Fin D' → F,
      ∃ ph : F, (∀ j : Fin K, (∑ i : Fin D', ι (v i) * β_fn j ^ (i : ℕ)) + u_fn j ≠ 0) →
        let w := w0 + Q_fr * polyOf v
        ι ph = ∑ j : Fin K, γ_fn j / ((∑ i : Fin D', ι (v i) * β_fn j ^ (i : ℕ)) + u_fn j) ∧
        (moebius (r_a + d' * fourPowComp w) : ℝ) * (moebius (r_c + b' * fourPowComp w) : ℝ) =
          ((ε_a * ε_c * psi2 a (c_fa + c_fc) : ℤ) : ℝ) * (psi2 a ph : ℝ) := by
    intro v
    by_cases hv : ∀ j : Fin K, (∑ i : Fin D', ι (v i) * β_fn j ^ (i : ℕ)) + u_fn j ≠ 0
    · obtain ⟨hsa, hsc, _, _⟩ := (hgood_iff v).mpr hv
      obtain ⟨sum_a, hsum_a, hmoeb_a⟩ := (hsub_a (polyOf v) (hV_deg_a (polyOf v) (hpolyOf_deg v))).2.2 hsa
      obtain ⟨sum_c, hsum_c, hmoeb_c⟩ := (hsub_c (polyOf v) (hV_deg_c (polyOf v) (hpolyOf_deg v))).2.2 hsc
      set w := w0 + Q_fr * polyOf v
      have hsplit_a : ι (sum_a + c_fa) = ∑ β ∈ rootsGa_free, γ_a β / (w.eval₂ ι β + u_a β) := by
        have hdisj : Disjoint rootsGa_fix rootsGa_free := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
        have hunion : rootsGa = rootsGa_fix ∪ rootsGa_free := by
          ext β; simp only [rootsGa_fix, rootsGa_free, Finset.mem_union, Finset.mem_filter]
          by_cases h0 : Q_fr.eval₂ ι β = 0 <;> simp [h0]
        have hfix : ∑ β ∈ rootsGa_fix, γ_a β / (w.eval₂ ι β + u_a β) = fixedSum_a :=
          Finset.sum_congr rfl fun β hβ ↦ by
            rw [show w = w0 + Q_fr * polyOf v from rfl, Polynomial.eval₂_add, Polynomial.eval₂_mul,
              (Finset.mem_filter.mp hβ).2, zero_mul, add_zero]
        rw [map_add, hsum_a, hc_fa, hunion, Finset.sum_union hdisj, hfix, add_comm fixedSum_a,
          add_assoc, CharTwo.add_self_eq_zero, add_zero]
      have hsplit_c : ι (sum_c + c_fc) = ∑ β ∈ rootsGc_free, γ_c β / (w.eval₂ ι β + u_c β) := by
        have hdisj : Disjoint rootsGc_fix rootsGc_free := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
        have hunion : rootsGc = rootsGc_fix ∪ rootsGc_free := by
          ext β; simp only [rootsGc_fix, rootsGc_free, Finset.mem_union, Finset.mem_filter]
          by_cases h0 : Q_fr.eval₂ ι β = 0 <;> simp [h0]
        have hfix : ∑ β ∈ rootsGc_fix, γ_c β / (w.eval₂ ι β + u_c β) = fixedSum_c :=
          Finset.sum_congr rfl fun β hβ ↦ by
            rw [show w = w0 + Q_fr * polyOf v from rfl, Polynomial.eval₂_add, Polynomial.eval₂_mul,
              (Finset.mem_filter.mp hβ).2, zero_mul, add_zero]
        rw [map_add, hsum_c, hc_fc, hunion, Finset.sum_union hdisj, hfix, add_comm fixedSum_c,
          add_assoc, CharTwo.add_self_eq_zero, add_zero]
      refine ⟨(sum_a + c_fa) + (sum_c + c_fc), fun _ ↦ ⟨?_, ?_⟩⟩
      · rw [map_add, hsplit_a, hsplit_c]
        have hsum_K : (∑ j : Fin K, γ_fn j / ((∑ i : Fin D', ι (v i) * β_fn j ^ (i : ℕ)) + u_fn j)) =
            ∑ p ∈ IdxFin,
              if p.1 = 0 then γ_a p.2 / (w.eval₂ ι p.2 + u_a p.2)
              else if p.1 = 1 then γ_c p.2 / (w.eval₂ ι p.2 + u_c p.2)
              else 0 := by
          rw [← Finset.sum_coe_sort IdxFin]
          refine Fintype.sum_equiv eIdx _ _ fun j ↦ ?_
          rcases (hmem_Idx (eIdx j).1).mp (eIdx j).2 with ⟨htag, hx⟩ | ⟨htag, hx⟩ | ⟨htag, _⟩ | ⟨htag, _⟩
          · simp only [β_fn, u_fn, γ_fn, htag, true_or, ↓reduceIte]
            have hQne : Q_fr.eval₂ ι (eIdx j).1.2 ≠ 0 := (Finset.mem_filter.mp hx).2
            have hw_ev : w.eval₂ ι (eIdx j).1.2 = w0.eval₂ ι (eIdx j).1.2 +
                Q_fr.eval₂ ι (eIdx j).1.2 * ∑ i : Fin D', ι (v i) * (eIdx j).1.2 ^ (i : ℕ) := by
              rw [show w = w0 + Q_fr * polyOf v from rfl, Polynomial.eval₂_add, Polynomial.eval₂_mul, hpolyOf_eval]
            rw [hw_ev, div_div]
            congr 1; rw [mul_add, mul_div_cancel₀ _ hQne]; ring
          · simp only [β_fn, u_fn, γ_fn, htag, or_true, show (1 : Fin 4) ≠ 0 by decide, ↓reduceIte]
            have hQne : Q_fr.eval₂ ι (eIdx j).1.2 ≠ 0 := (Finset.mem_filter.mp hx).2
            have hw_ev : w.eval₂ ι (eIdx j).1.2 = w0.eval₂ ι (eIdx j).1.2 +
                Q_fr.eval₂ ι (eIdx j).1.2 * ∑ i : Fin D', ι (v i) * (eIdx j).1.2 ^ (i : ℕ) := by
              rw [show w = w0 + Q_fr * polyOf v from rfl, Polynomial.eval₂_add, Polynomial.eval₂_mul, hpolyOf_eval]
            rw [hw_ev, div_div]
            congr 1; rw [mul_add, mul_div_cancel₀ _ hQne]; ring
          · simp only [γ_fn, htag, show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide,
              ↓reduceIte, zero_div]
          · simp only [γ_fn, htag, show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide,
              ↓reduceIte, zero_div]
        rw [hsum_K]
        have hd0 : Disjoint (rootsGa_free.image fun β ↦ ((0 : Fin 4), β))
            ((rootsGc_free.image fun β ↦ ((1 : Fin 4), β)) ∪
             ((rootsGad_free.image fun α ↦ ((2 : Fin 4), α)) ∪ (rootsGcb_free.image fun α ↦ ((3 : Fin 4), α)))) := by
          rw [Finset.disjoint_left]; intro p h1 h2
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
          rcases Finset.mem_union.mp h2 with h2 | h2
          · obtain ⟨_, _, he⟩ := Finset.mem_image.mp h2
            exact (by decide : (1 : Fin 4) ≠ 0) (congrArg Prod.fst he)
          · rcases Finset.mem_union.mp h2 with h2 | h2
            · obtain ⟨_, _, he⟩ := Finset.mem_image.mp h2
              exact (by decide : (2 : Fin 4) ≠ 0) (congrArg Prod.fst he)
            · obtain ⟨_, _, he⟩ := Finset.mem_image.mp h2
              exact (by decide : (3 : Fin 4) ≠ 0) (congrArg Prod.fst he)
        have hd1 : Disjoint (rootsGc_free.image fun β ↦ ((1 : Fin 4), β))
            ((rootsGad_free.image fun α ↦ ((2 : Fin 4), α)) ∪ (rootsGcb_free.image fun α ↦ ((3 : Fin 4), α))) := by
          rw [Finset.disjoint_left]; intro p h1 h2
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
          rcases Finset.mem_union.mp h2 with h2 | h2
          · obtain ⟨_, _, he⟩ := Finset.mem_image.mp h2
            exact (by decide : (2 : Fin 4) ≠ 1) (congrArg Prod.fst he)
          · obtain ⟨_, _, he⟩ := Finset.mem_image.mp h2
            exact (by decide : (3 : Fin 4) ≠ 1) (congrArg Prod.fst he)
        have hd2 : Disjoint (rootsGad_free.image fun α ↦ ((2 : Fin 4), α))
            (rootsGcb_free.image fun α ↦ ((3 : Fin 4), α)) := by
          rw [Finset.disjoint_left]; intro p h1 h2
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨_, _, he⟩ := Finset.mem_image.mp h2
          exact (by decide : (3 : Fin 4) ≠ 2) (congrArg Prod.fst he)
        dsimp only [IdxFin]
        rw [Finset.sum_union hd0, Finset.sum_union hd1, Finset.sum_union hd2,
          Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2),
          Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2),
          Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2),
          Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)]
        simp [ι]
      · rw [hmoeb_a, hmoeb_c]
        have hfrobF : ∀ x : F, x ^ (2 ^ a) = x := pow_two_pow_eq_self_of_card hcard
        have hpsi_eq : psi2 a ((sum_a + c_fa) + (sum_c + c_fc)) =
            psi2 a sum_a * psi2 a sum_c * psi2 a (c_fa + c_fc) := by
          have hrearr : (sum_a + c_fa) + (sum_c + c_fc) = (sum_a + sum_c) + (c_fa + c_fc) := by ring
          rw [hrearr, psi2_add a _ _ (hfrobF _) (hfrobF _), psi2_add a _ _ (hfrobF _) (hfrobF _)]
        have hcf_sq : (psi2 a (c_fa + c_fc) : ℝ) * (psi2 a (c_fa + c_fc) : ℝ) = 1 := by
          rcases psi2_eq_one_or_neg_one a (c_fa + c_fc) with h | h <;> simp [h]
        push_cast [hpsi_eq]
        calc ((ε_a : ℝ) * (psi2 a sum_a : ℝ)) * ((ε_c : ℝ) * (psi2 a sum_c : ℝ))
            = ((ε_a : ℝ) * (psi2 a sum_a : ℝ)) * ((ε_c : ℝ) * (psi2 a sum_c : ℝ)) *
                ((psi2 a (c_fa + c_fc) : ℝ) * (psi2 a (c_fa + c_fc) : ℝ)) := by rw [hcf_sq, mul_one]
          _ = (ε_a : ℝ) * (ε_c : ℝ) * (psi2 a (c_fa + c_fc) : ℝ) *
                ((psi2 a sum_a : ℝ) * (psi2 a sum_c : ℝ) * (psi2 a (c_fa + c_fc) : ℝ)) := by ring
    · exact ⟨0, fun hv' ↦ absurd hv' hv⟩
  choose phaseF hphaseF using hphase_ex
  have hε_tot : |((ε_a * ε_c * psi2 a (c_fa + c_fc) : ℤ) : ℝ)| = 1 := by
    push_cast; rw [abs_mul, abs_mul, abs_psi2_eq_one, mul_one]
    rcases hε_a with h1 | h1 <;> rcases hε_c with h2 | h2 <;> simp [h1, h2]
  refine ⟨K, hK_le, ?_⟩
  have hsum_eq :
      (∑ v ∈ (finite_degree_lt (F := F) D').toFinset,
          let w := w0 + Q_fr * v
          let a' := r_a + d' * fourPowComp w
          let c' := r_c + b' * fourPowComp w
          if IsCoprime a' g_ad ∧ IsCoprime c' g_cb then (moebius a' : ℝ) * (moebius c' : ℝ) else 0) =
      ((ε_a * ε_c * psi2 a (c_fa + c_fc) : ℤ) : ℝ) *
        ∑ v ∈ Finset.univ.filter (fun v : Fin D' → F ↦
            ∀ j : Fin K, (∑ i : Fin D', ι (v i) * β_fn j ^ (i : ℕ)) + u_fn j ≠ 0),
          (psi2 a (phaseF v) : ℝ) := by
    rw [Finset.mul_sum]
    have hbij : (∑ v ∈ (finite_degree_lt (F := F) D').toFinset,
          let w := w0 + Q_fr * v
          let a' := r_a + d' * fourPowComp w
          let c' := r_c + b' * fourPowComp w
          if IsCoprime a' g_ad ∧ IsCoprime c' g_cb then (moebius a' : ℝ) * (moebius c' : ℝ) else 0) =
        ∑ v : Fin D' → F,
          let w := w0 + Q_fr * polyOf v
          let a' := r_a + d' * fourPowComp w
          let c' := r_c + b' * fourPowComp w
          if IsCoprime a' g_ad ∧ IsCoprime c' g_cb then (moebius a' : ℝ) * (moebius c' : ℝ) else 0 := by
      symm
      refine Finset.sum_bij (fun v _ ↦ polyOf v)
        (fun v _ ↦ (finite_degree_lt (F := F) D').mem_toFinset.mpr (hpolyOf_deg v))
        (fun _ _ _ _ he ↦ (Polynomial.degreeLTEquiv F D').symm.injective (Subtype.ext he))
        (fun w hw ↦ ⟨Polynomial.degreeLTEquiv F D' ⟨w, Polynomial.mem_degreeLT.mpr
            ((finite_degree_lt (F := F) D').mem_toFinset.mp hw)⟩, Finset.mem_univ _,
          by change ((Polynomial.degreeLTEquiv F D').symm (Polynomial.degreeLTEquiv F D' _) : F[X]) = w
             rw [(Polynomial.degreeLTEquiv F D').symm_apply_apply]⟩)
        (fun _ _ ↦ rfl)
    rw [hbij, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun v : Fin D' → F ↦ ∀ j : Fin K, (∑ i : Fin D', ι (v i) * β_fn j ^ (i : ℕ)) + u_fn j ≠ 0)]
    have hzero_bad : ∑ v ∈ Finset.univ.filter (fun v : Fin D' → F ↦
          ¬ ∀ j : Fin K, (∑ i : Fin D', ι (v i) * β_fn j ^ (i : ℕ)) + u_fn j ≠ 0),
        (let w := w0 + Q_fr * polyOf v
         let a' := r_a + d' * fourPowComp w
         let c' := r_c + b' * fourPowComp w
         if IsCoprime a' g_ad ∧ IsCoprime c' g_cb then (moebius a' : ℝ) * (moebius c' : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have hnot := (Finset.mem_filter.mp hv).2
      dsimp only; split_ifs with hcop_v
      · have hnotboth : ¬ ((r_a + d' * fourPowComp (w0 + Q_fr * polyOf v)).Separable ∧
            (r_c + b' * fourPowComp (w0 + Q_fr * polyOf v)).Separable) :=
          fun ⟨hsa, hsc⟩ ↦ hnot ((hgood_iff v).mp ⟨hsa, hsc, hcop_v.1, hcop_v.2⟩)
        by_cases hsa : (r_a + d' * fourPowComp (w0 + Q_fr * polyOf v)).Separable
        · have hnotc : ¬ (r_c + b' * fourPowComp (w0 + Q_fr * polyOf v)).Separable := fun hsc ↦ hnotboth ⟨hsa, hsc⟩
          simp [moebius_eq_zero_of_not_separable hnotc]
        · simp [moebius_eq_zero_of_not_separable hsa]
      · rfl
    rw [hzero_bad, add_zero]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hgood := (Finset.mem_filter.mp hv).2
    have hcop_v : IsCoprime (r_a + d' * fourPowComp (w0 + Q_fr * polyOf v)) g_ad ∧
        IsCoprime (r_c + b' * fourPowComp (w0 + Q_fr * polyOf v)) g_cb :=
      ⟨((hgood_iff v).mpr hgood).2.2.1, ((hgood_iff v).mpr hgood).2.2.2⟩
    dsimp only; simp only [hcop_v, and_self, ↓reduceIte]
    exact (hphaseF v hgood).2
  rw [hsum_eq, abs_mul, hε_tot, one_mul]
  exact hAS D' K hD'_pos β_fn u_fn γ_fn hFrob hAct phaseF (fun v hv ↦ (hphaseF v hv).1)

/-- **Inactive `a₁` MDS count bound for Sum 3** (using `W2_shift_fourPowComp` + `ncard_degreeLT_many_hits_le`):
for fixed `(b, d, B_u)` with `S_cand := rootsGa_free.filter (h'(sqrtL β) ≠ 0)`, at most
`|F| ^ h.natDegree * Nat.choose S_cand.card (D_v - h.natDegree)` polynomials `a₁ ∈ A1set' F m`
fail to have `D' - 1` active roots in `S_cand`. -/
private lemma sum3_badA1_ncard_le {F : Type*} [Field F] [Finite F] [CharP F 2]
    {m : ℕ} (_hm : 1 ≤ m)
    {a₀' d' h' B Q_good_a Q_bad_a Q_bad_c : F[X]}
    (_hd'_mon : d'.Monic) (hB_mem : B ∈ Bset' F m) (hB_ne : B ≠ 0) (hh'_ne : h' ≠ 0)
    (hQg_mon : Q_good_a.Monic) (hQg_sqf : Squarefree Q_good_a)
    (hQb_a_mon : Q_bad_a.Monic) (hQb_c_mon : Q_bad_c.Monic) (hcop_ag : IsCoprime Q_good_a Q_bad_a)
    (hQga_deg : Q_good_a.natDegree + Q_bad_a.natDegree = d'.natDegree + B.natDegree)
    (hd'_ne_Ga : ∀ β ∈ (Q_good_a.map (algebraMap F (AlgebraicClosure F))).roots.toFinset,
      d'.eval₂ (algebraMap F (AlgebraicClosure F)) (sqrtL β) ≠ 0)
    {h_deg D' : ℕ} (hD'_pos : 1 ≤ D') (hh'_deg : h'.natDegree ≤ h_deg) (hh_le_Dv : h_deg ≤ (m + 1) / 4)
    (hsum_D : (Q_bad_a * Q_bad_c).natDegree + (if Even m then m / 2 - B.natDegree else 0) + D' = (m + 3) / 4) :
    let L := AlgebraicClosure F
    let ι : F →+* L := algebraMap F L
    let Q_fr := Q_bad_a * Q_bad_c
    let rootsGa_free := (Q_good_a.map ι).roots.toFinset.filter (fun β ↦ Q_fr.eval₂ ι β ≠ 0)
    let S_cand := rootsGa_free.filter (fun β ↦ h'.eval₂ ι (sqrtL β) ≠ 0)
    let D_v := (m + 1) / 4
    Set.ncard {a₁ ∈ A1set' F m |
        ¬ (D' - 1 ≤ (rootsGa_free.filter fun β ↦
            h'.eval₂ ι (sqrtL β) ≠ 0 ∧
            (W2 (a₀' + d' * fibreRep' m B a₁) d').eval₂ ι (sqrtL β) ≠ 0).card)} ≤
      Nat.card F ^ h_deg * Nat.choose S_cand.card (D_v - h_deg) := by
  dsimp only
  let L := AlgebraicClosure F
  let ι : F →+* L := algebraMap F L
  have : CharP L 2 := charP_two_of_algebra' F
  set Q_fr := Q_bad_a * Q_bad_c
  set rootsGa := (Q_good_a.map ι).roots.toFinset
  set rootsGa_free := rootsGa.filter (fun β ↦ Q_fr.eval₂ ι β ≠ 0)
  set S_cand := rootsGa_free.filter (fun β ↦ h'.eval₂ ι (sqrtL β) ≠ 0)
  set D_v := (m + 1) / 4
  set m_hit := D_v - h_deg
  -- Lower bound `S_cand.card ≥ (D' - 1) + m_hit` (both odd and even `m`, cancelling `Q_fr.natDegree` and `e_inf`!)
  have hScand_ge : (D' - 1) + m_hit ≤ S_cand.card := by
    have hGa_card : rootsGa.card = Q_good_a.natDegree :=
      (monic_squarefree_splits_finset (L := L) hQg_mon hQg_sqf).2
    -- Number of `β ∈ rootsGa` with `Q_fr(β) = 0` is at most `Q_bad_c.natDegree`!
    have hfix_card : (rootsGa.filter fun β ↦ Q_fr.eval₂ ι β = 0).card ≤ Q_bad_c.natDegree := by
      have hsub : rootsGa.filter (fun β ↦ Q_fr.eval₂ ι β = 0) ⊆ (Q_bad_c.map ι).roots.toFinset := by
        intro β hβ
        obtain ⟨hβG, hQ0⟩ := Finset.mem_filter.mp hβ
        have hQa_ne : Q_bad_a.eval₂ ι β ≠ 0 := by
          intro h0
          obtain ⟨u, v, huv⟩ := hcop_ag
          have hev := congrArg (Polynomial.eval₂ ι β) huv
          have hQg0 : Q_good_a.eval₂ ι β = 0 := by
            rw [← Polynomial.eval_map]; exact (Polynomial.mem_roots (hQg_mon.map ι).ne_zero).mp (Multiset.mem_toFinset.mp hβG)
          rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, hQg0, h0,
            mul_zero, mul_zero, add_zero, Polynomial.eval₂_one] at hev
          exact zero_ne_one hev
        rw [show Q_fr = Q_bad_a * Q_bad_c from rfl, Polynomial.eval₂_mul, mul_eq_zero] at hQ0
        have hQc0 : Q_bad_c.eval₂ ι β = 0 := hQ0.resolve_left hQa_ne
        rw [Multiset.mem_toFinset, Polynomial.mem_roots (hQb_c_mon.map ι).ne_zero,
          Polynomial.IsRoot.def, Polynomial.eval_map]
        exact hQc0
      calc (rootsGa.filter fun β ↦ Q_fr.eval₂ ι β = 0).card
          ≤ (Q_bad_c.map ι).roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ (Q_bad_c.map ι).roots.card := Multiset.toFinset_card_le _
        _ ≤ (Q_bad_c.map ι).natDegree := Polynomial.card_roots' _
        _ = Q_bad_c.natDegree := hQb_c_mon.natDegree_map ι
    -- Number of `β ∈ rootsGa_free` with `h'(sqrtL β) = 0` is at most `h_deg`!
    have hcoll_card : (rootsGa_free.filter fun β ↦ h'.eval₂ ι (sqrtL β) = 0).card ≤ h_deg := by
      have hsub_img : (rootsGa_free.filter fun β ↦ h'.eval₂ ι (sqrtL β) = 0).image sqrtL ⊆
          (h'.map ι).roots.toFinset := by
        intro t ht
        obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp ht
        have hh'0 := (Finset.mem_filter.mp hβ).2
        rw [Multiset.mem_toFinset, Polynomial.mem_roots ((Polynomial.map_ne_zero_iff ι.injective).mpr hh'_ne),
          Polynomial.IsRoot.def, Polynomial.eval_map]
        exact hh'0
      have hsqrt_inj : Function.Injective (sqrtL (L := L)) := fun x y hxy ↦ by
        rw [← sqrtL_sq x, ← sqrtL_sq y, hxy]
      calc (rootsGa_free.filter fun β ↦ h'.eval₂ ι (sqrtL β) = 0).card
          = ((rootsGa_free.filter fun β ↦ h'.eval₂ ι (sqrtL β) = 0).image sqrtL).card :=
            (Finset.card_image_of_injective _ hsqrt_inj).symm
        _ ≤ (h'.map ι).roots.toFinset.card := Finset.card_le_card hsub_img
        _ ≤ (h'.map ι).roots.card := Multiset.toFinset_card_le _
        _ ≤ (h'.map ι).natDegree := Polynomial.card_roots' _
        _ = h'.natDegree := Polynomial.natDegree_map_eq_of_injective ι.injective h'
        _ ≤ h_deg := hh'_deg
    have hsplit1 : (rootsGa.filter fun β ↦ Q_fr.eval₂ ι β = 0).card + rootsGa_free.card = rootsGa.card := by
      simpa [rootsGa_free] using Finset.card_filter_add_card_filter_not (s := rootsGa) (fun β ↦ Q_fr.eval₂ ι β = 0)
    have hsplit2 : (rootsGa_free.filter fun β ↦ h'.eval₂ ι (sqrtL β) = 0).card + S_cand.card = rootsGa_free.card := by
      simpa [S_cand] using Finset.card_filter_add_card_filter_not (s := rootsGa_free) (fun β ↦ h'.eval₂ ι (sqrtL β) = 0)
    have hQfr_eq : Q_fr.natDegree = Q_bad_a.natDegree + Q_bad_c.natDegree :=
      Polynomial.natDegree_mul hQb_a_mon.ne_zero hQb_c_mon.ne_zero
    change Q_fr.natDegree + (if Even m then m / 2 - B.natDegree else 0) + D' = (m + 3) / 4 at hsum_D
    by_cases he : Even m
    · rcases he with ⟨k, hk⟩
      have hB_lt : B.degree < ((m / 2 : ℕ) : WithBot ℕ) := by simpa [Bset', show Even m from ⟨k, hk⟩] using hB_mem
      rw [Polynomial.degree_eq_natDegree hB_ne, Nat.cast_lt] at hB_lt
      simp only [show Even m from ⟨k, hk⟩, ↓reduceIte] at hsum_D
      omega
    · have hB_m : B ∈ monicOfDegree F ((m - 1) / 2) := by simpa [Bset', he] using hB_mem
      have hB_deg := hB_m.2
      simp only [he, ↓reduceIte] at hsum_D
      rcases Nat.not_even_iff_odd.mp he with ⟨k, hk⟩
      omega
  -- Map `S_cand` injectively by `β ↦ β ^ 2` to apply `ncard_degreeLT_many_hits_le`!
  set S_sq : Finset L := S_cand.image (fun β ↦ β ^ 2)
  have hsq_inj : Function.Injective (fun β : L ↦ β ^ 2) := fun _ _ h ↦ sq_injective_char2 h
  have hSsq_card : S_sq.card = S_cand.card := Finset.card_image_of_injective _ hsq_inj
  set r_a0 : F[X] := a₀' + d' * fibreRep' m B 0
  let c_targ : L → L := fun z ↦
    (W2 r_a0 d').eval₂ ι (sqrtL (sqrtL z)) / (d'.eval₂ ι (sqrtL (sqrtL z))) ^ 2
  have hsub : {a₁ ∈ A1set' F m |
        ¬ (D' - 1 ≤ (rootsGa_free.filter fun β ↦
            h'.eval₂ ι (sqrtL β) ≠ 0 ∧
            (W2 (a₀' + d' * fibreRep' m B a₁) d').eval₂ ι (sqrtL β) ≠ 0).card)} ⊆
      {a₁ : F[X] | a₁.degree < (D_v : ℕ) ∧
        m_hit ≤ (S_sq.filter fun z ↦ a₁.eval₂ ι z = c_targ z).card} := by
    intro a₁ ⟨ha₁_deg, ha₁_bad⟩
    refine ⟨ha₁_deg, ?_⟩
    have hW2_eq : W2 (a₀' + d' * fibreRep' m B a₁) d' = W2 r_a0 d' + d' ^ 2 * a₁.comp (Polynomial.X ^ 4) := by
      have hra_shift : a₀' + d' * fibreRep' m B a₁ =
          r_a0 + d' * Polynomial.X ^ 2 * fourPowComp (a₁.map (frobeniusEquiv F 2).symm.toRingHom) := by
        rw [fibreRep'_eq_zero_add, fourPowComp_map_frobInv]; simp only [r_a0]; ring
      rw [hra_shift, W2_shift_fourPowComp, fourPowComp_map_frobInv]
    have hhit_iff : ∀ β ∈ S_cand,
        (W2 (a₀' + d' * fibreRep' m B a₁) d').eval₂ ι (sqrtL β) = 0 ↔
        a₁.eval₂ ι (β ^ 2) = c_targ (β ^ 2) := by
      intro β hβ
      have hβGa : β ∈ rootsGa := (Finset.mem_filter.mp (Finset.mem_filter.mp hβ).1).1
      have hdne : d'.eval₂ ι (sqrtL β) ≠ 0 := hd'_ne_Ga β hβGa
      have hsqrt_sq : sqrtL (β ^ 2) = β := sq_injective_char2 (sqrtL_sq (β ^ 2))
      have ht4 : (sqrtL β) ^ 4 = β ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sqrtL_sq]
      rw [hW2_eq, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_comp,
        Polynomial.eval₂_pow, Polynomial.eval₂_X, ht4]
      simp only [c_targ, hsqrt_sq]
      have hd2_ne : (d'.eval₂ ι (sqrtL β)) ^ 2 ≠ 0 := pow_ne_zero 2 hdne
      constructor
      · intro h0
        apply mul_left_cancel₀ hd2_ne
        rw [mul_div_cancel₀ _ hd2_ne]
        calc (d'.eval₂ ι (sqrtL β)) ^ 2 * a₁.eval₂ ι (β ^ 2)
            = ((W2 r_a0 d').eval₂ ι (sqrtL β) + (W2 r_a0 d').eval₂ ι (sqrtL β)) +
                (d'.eval₂ ι (sqrtL β)) ^ 2 * a₁.eval₂ ι (β ^ 2) := by rw [CharTwo.add_self_eq_zero, zero_add]
          _ = (W2 r_a0 d').eval₂ ι (sqrtL β) +
                ((W2 r_a0 d').eval₂ ι (sqrtL β) + (d'.eval₂ ι (sqrtL β)) ^ 2 * a₁.eval₂ ι (β ^ 2)) := by ring
          _ = (W2 r_a0 d').eval₂ ι (sqrtL β) := by rw [h0, add_zero]
      · intro heq
        rw [heq, mul_div_cancel₀ _ hd2_ne, CharTwo.add_self_eq_zero]
    have hact_eq : (rootsGa_free.filter fun β ↦
        h'.eval₂ ι (sqrtL β) ≠ 0 ∧ (W2 (a₀' + d' * fibreRep' m B a₁) d').eval₂ ι (sqrtL β) ≠ 0) =
        S_cand.filter fun β ↦ (W2 (a₀' + d' * fibreRep' m B a₁) d').eval₂ ι (sqrtL β) ≠ 0 := by
      ext β; simp only [S_cand, Finset.mem_filter]; tauto
    have hcomp := Finset.card_filter_add_card_filter_not (s := S_cand)
      (fun β ↦ (W2 (a₀' + d' * fibreRep' m B a₁) d').eval₂ ι (sqrtL β) = 0)
    have hbad_lt : (S_cand.filter fun β ↦ (W2 (a₀' + d' * fibreRep' m B a₁) d').eval₂ ι (sqrtL β) ≠ 0).card < D' - 1 := by
      rw [← hact_eq]; exact Nat.lt_of_not_ge ha₁_bad
    have hcard_hits : (S_cand.filter fun β ↦ (W2 (a₀' + d' * fibreRep' m B a₁) d').eval₂ ι (sqrtL β) = 0).card =
        (S_sq.filter fun z ↦ a₁.eval₂ ι z = c_targ z).card := by
      rw [← Finset.card_image_of_injective _ hsq_inj]
      congr 1; ext z
      simp only [S_sq, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨β, ⟨hβ, h0⟩, rfl⟩
        exact ⟨⟨β, hβ, rfl⟩, (hhit_iff β hβ).mp h0⟩
      · rintro ⟨⟨β, hβ, rfl⟩, heq⟩
        exact ⟨β, ⟨hβ, (hhit_iff β hβ).mpr heq⟩, rfl⟩
    have hne_eq : (S_cand.filter fun β ↦ ¬ (W2 (a₀' + d' * fibreRep' m B a₁) d').eval₂ ι (sqrtL β) = 0) =
        (S_cand.filter fun β ↦ (W2 (a₀' + d' * fibreRep' m B a₁) d').eval₂ ι (sqrtL β) ≠ 0) := rfl
    rw [hne_eq] at hcomp
    rw [← hcard_hits]; omega
  have hfin : ({a₁ : F[X] | a₁.degree < (D_v : ℕ) ∧
      m_hit ≤ (S_sq.filter fun z ↦ a₁.eval₂ ι z = c_targ z).card}).Finite :=
    (finite_degree_lt D_v).subset fun _ hx ↦ hx.1
  have hmds := ncard_degreeLT_many_hits_le (F := F) S_sq c_targ D_v m_hit
  rw [hSsq_card, show D_v - m_hit = h_deg by omega] at hmds
  exact (Set.ncard_le_ncard hsub hfin).trans hmds

/-- Pure real-algebra step bounding `Nat.choose S_card m_hit` via `betaTwo 135 < 2 ^ 10 ≤ q ^ (10 / 19)`
for the inactive-`a₁` MDS count in Sum 3. -/
private lemma sum3_badA1_choose_algebra {q : ℝ} (hq_ge : ((2 : ℝ) ^ (19 : ℕ)) ≤ q)
    {n D_v S_card m_hit : ℕ} (hm_hit_pos : 1 ≤ m_hit) (hmhit_le_n : m_hit ≤ n)
    (hmhit_le_Dv : m_hit ≤ D_v) (hScand_le_n : S_card ≤ n) (hmhit_lo : n ≤ 135 * m_hit) :
    (Nat.choose S_card m_hit : ℝ) ≤ ((n : ℝ) + 1) * q ^ ((10 / 19 : ℝ) * (D_v : ℝ)) := by
  have hqpos : (0 : ℝ) < q := by linarith [show (0 : ℝ) < (2 : ℝ) ^ (19 : ℕ) by positivity]
  have hq1 : (1 : ℝ) ≤ q := by linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ (19 : ℕ) by norm_num]
  have hratio_bad : (S_card : ℝ) / (m_hit : ℝ) ≤ 135 := by
    rw [div_le_iff₀ (by exact_mod_cast hm_hit_pos)]
    have hSc_R : (S_card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hScand_le_n
    have hmhit_R : (n : ℝ) ≤ 135 * (m_hit : ℝ) := by exact_mod_cast hmhit_lo
    linarith only [hSc_R, hmhit_R]
  have hbeta135_lt : betaTwo 135 < (2 : ℝ) ^ (10 : ℕ) := by
    have h1 := betaTwo_lt_two_mul_exp (by norm_num : (1 : ℝ) < 135)
    have h2 := Real.exp_one_lt_d9
    nlinarith only [h1, h2]
  have hbeta135_q : betaTwo 135 ≤ q ^ (10 / 19 : ℝ) := by
    have h2_le : (2 : ℝ) ≤ q ^ (1 / 19 : ℝ) := by
      have h := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (19 : ℕ)) hq_ge (by norm_num : (0 : ℝ) ≤ 1 / 19)
      rwa [← Real.rpow_natCast (2 : ℝ) 19, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        show (19 : ℕ) * (1 / 19 : ℝ) = 1 by norm_num, Real.rpow_one] at h
    calc betaTwo 135 ≤ (2 : ℝ) ^ (10 : ℕ) := hbeta135_lt.le
      _ = (2 : ℝ) ^ (10 : ℝ) := (Real.rpow_natCast 2 10).symm
      _ ≤ (q ^ (1 / 19 : ℝ)) ^ (10 : ℝ) := Real.rpow_le_rpow (by norm_num) h2_le (by norm_num)
      _ = q ^ (10 / 19 : ℝ) := by rw [← Real.rpow_mul hqpos.le]; norm_num
  have hch1 : (Nat.choose S_card m_hit : ℝ) ≤
      ∑ j ∈ Finset.range (m_hit + 1), (2 : ℝ) ^ j * (Nat.choose S_card j : ℝ) := by
    have hmem : m_hit ∈ Finset.range (m_hit + 1) := Finset.mem_range.mpr (Nat.lt_succ_self _)
    have hterm : (Nat.choose S_card m_hit : ℝ) ≤ (2 : ℝ) ^ m_hit * (Nat.choose S_card m_hit : ℝ) :=
      le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ (by norm_num))
    exact hterm.trans (Finset.single_le_sum (f := fun j ↦ (2 : ℝ) ^ j * (Nat.choose S_card j : ℝ))
      (fun j _ ↦ by positivity) hmem)
  have hch2 := sum_two_pow_mul_choose_le_betaTwo_of_le hm_hit_pos (by norm_num : (2 : ℝ) ≤ 135) hratio_bad
  have hmhit_le_nR : (m_hit : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmhit_le_n
  have hmhit_le_DvR : (m_hit : ℝ) ≤ (D_v : ℝ) := by exact_mod_cast hmhit_le_Dv
  have hpow_le : (betaTwo 135) ^ m_hit ≤ q ^ ((10 / 19 : ℝ) * (D_v : ℝ)) := by
    calc (betaTwo 135) ^ m_hit
        ≤ (q ^ (10 / 19 : ℝ)) ^ m_hit := pow_le_pow_left₀ (betaTwo_pos (by norm_num)).le hbeta135_q m_hit
      _ = q ^ ((10 / 19 : ℝ) * (m_hit : ℝ)) := by
          rw [← Real.rpow_natCast (q ^ (10 / 19 : ℝ)) m_hit, ← Real.rpow_mul hqpos.le]
      _ ≤ q ^ ((10 / 19 : ℝ) * (D_v : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hq1 (by linarith only [hmhit_le_DvR])
  calc (Nat.choose S_card m_hit : ℝ)
      ≤ ((m_hit : ℝ) + 1) * (betaTwo 135) ^ m_hit := hch1.trans hch2
    _ ≤ ((n : ℝ) + 1) * q ^ ((10 / 19 : ℝ) * (D_v : ℝ)) :=
        mul_le_mul (by linarith only [hmhit_le_nR]) hpow_le
          (pow_nonneg (betaTwo_pos (by norm_num)).le _) (by positivity)

/-- Pure real-algebra step combining the `q ^ k_fr` coset count with the per-coset
`betaTwo (1294 / 10)` bound in Sum 3 (`sum3_rate_of_le_slack`). -/
private lemma sum3_coset_rate_algebra {q : ℝ} (hq_ge : ((2 : ℝ) ^ (19 : ℕ)) ≤ q)
    {n D_u D' k_fr : ℕ} (hsum_D : k_fr + D' = D_u) (hD'_le_n : (D' : ℝ) ≤ (n : ℝ))
    (hD'_lo : (77313 / 10000000 : ℝ) * (n : ℝ) ≤ (D' : ℝ)) :
    q ^ k_fr * (((D' : ℝ) + 1) * (betaTwo (1294 / 10)) ^ D' * q ^ (((D' : ℝ) + 1) / 2)) ≤
      q * ((n : ℝ) + 1) * q ^ ((D_u : ℝ) - (1 / 20000000 : ℝ) * (n : ℝ)) := by
  have hqpos : (0 : ℝ) < q := by linarith [show (0 : ℝ) < (2 : ℝ) ^ (19 : ℕ) by positivity]
  have hq1 : (1 : ℝ) ≤ q := by linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ (19 : ℕ) by norm_num]
  have hrate := sum3_rate_of_le_slack hq_ge (by norm_num : (1 : ℝ) < 1294 / 10) le_rfl
  calc q ^ k_fr * (((D' : ℝ) + 1) * (betaTwo (1294 / 10)) ^ D' * q ^ (((D' : ℝ) + 1) / 2))
      = q ^ (1 / 2 : ℝ) * ((D' : ℝ) + 1) * (betaTwo (1294 / 10) * q ^ (-(1 / 2 : ℝ))) ^ D' * q ^ (D_u : ℝ) := by
          rw [mul_pow, ← Real.rpow_natCast q k_fr,
            ← Real.rpow_natCast (q ^ (-(1 / 2 : ℝ))) D', ← Real.rpow_mul hqpos.le]
          have h1 : q ^ (k_fr : ℝ) *
              (((D' : ℝ) + 1) * (betaTwo (1294 / 10)) ^ D' * q ^ (((D' : ℝ) + 1) / 2)) =
              ((D' : ℝ) + 1) * (betaTwo (1294 / 10)) ^ D' *
                (q ^ (k_fr : ℝ) * q ^ (((D' : ℝ) + 1) / 2)) := by ring
          have h2 : q ^ (1 / 2 : ℝ) * ((D' : ℝ) + 1) * ((betaTwo (1294 / 10)) ^ D' *
              q ^ (-(1 / 2 : ℝ) * (D' : ℝ))) * q ^ (D_u : ℝ) =
              ((D' : ℝ) + 1) * (betaTwo (1294 / 10)) ^ D' *
                (q ^ (1 / 2 : ℝ) * q ^ (-(1 / 2 : ℝ) * (D' : ℝ)) * q ^ (D_u : ℝ)) := by ring
          rw [h1, h2, ← Real.rpow_add hqpos, ← Real.rpow_add hqpos, ← Real.rpow_add hqpos]
          congr 2
          have hsumR : (k_fr : ℝ) + (D' : ℝ) = (D_u : ℝ) := by exact_mod_cast hsum_D
          linarith only [hsumR]
    _ ≤ q * ((n : ℝ) + 1) * (q ^ (-(1 / 1000 : ℝ))) ^ D' * q ^ (D_u : ℝ) := by
          have hqhalf : q ^ (1 / 2 : ℝ) ≤ q := by
            conv_rhs => rw [← Real.rpow_one q]
            exact Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)
          have hpow_r : (betaTwo (1294 / 10) * q ^ (-(1 / 2 : ℝ))) ^ D' ≤ (q ^ (-(1 / 1000 : ℝ))) ^ D' :=
            pow_le_pow_left₀ (mul_nonneg (betaTwo_pos (by norm_num)).le (Real.rpow_nonneg hqpos.le _)) hrate D'
          have hA : q ^ (1 / 2 : ℝ) * ((D' : ℝ) + 1) ≤ q * ((n : ℝ) + 1) :=
            mul_le_mul hqhalf (by linarith only [hD'_le_n]) (by positivity) hqpos.le
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hA hpow_r (pow_nonneg (mul_nonneg (betaTwo_pos (by norm_num)).le
              (Real.rpow_nonneg hqpos.le _)) _) (by positivity))
            (Real.rpow_nonneg hqpos.le _)
    _ = q * ((n : ℝ) + 1) * q ^ ((D_u : ℝ) - (D' : ℝ) / 1000) := by
          rw [mul_assoc, ← Real.rpow_natCast (q ^ (-(1 / 1000 : ℝ))) D', ← Real.rpow_mul hqpos.le,
            ← Real.rpow_add hqpos]; congr 2; ring
    _ ≤ q * ((n : ℝ) + 1) * q ^ ((D_u : ℝ) - (1 / 20000000 : ℝ) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 (by linarith only [hD'_lo]))
            (by positivity)

/-- **Per-good-`a₁` Sum 3 coset-summed cancellation bound**: partitions `Wset' F m` into `Q_fr`-cosets,
applies `sum3_single_coset_bound` on every coset, and combines via `sum3_coset_rate_algebra`. -/
private lemma sum3_goodA1_inner_bound {a : ℕ} (ha : 19 ≤ a) (hAS : VandermondeASBound a)
    {n m h_deg e_inf D' : ℕ} (hm : 1 ≤ m)
    {r_a r_c d' b' g_ad g_cb h' : (GaloisField 2 a)[X]}
    (hra_mon : r_a.Monic) (hra_deg : r_a.natDegree = d'.natDegree + m)
    (hrc_mon : r_c.Monic) (hrc_deg : r_c.natDegree = b'.natDegree + m)
    (hd'_mon : d'.Monic) (hb'_mon : b'.Monic)
    (hcop_ad : IsCoprime r_a d') (hcop_cb : IsCoprime r_c b')
    (hgad_mon : g_ad.Monic) (hgad_sqf : Squarefree g_ad)
    (hgcb_mon : g_cb.Monic) (hgcb_sqf : Squarefree g_cb)
    (hcross : r_a * b' + r_c * d' = h')
    (hQu_a_ne : evenPart (d' * Polynomial.derivative r_a + Polynomial.derivative d' * r_a) ≠ 0)
    (hQu_c_ne : evenPart (b' * Polynomial.derivative r_c + Polynomial.derivative b' * r_c) ≠ 0)
    (heinf_a : (if Even (r_a.natDegree - d'.natDegree) then
        (r_a.natDegree + d'.natDegree) / 2 - 1 -
          (evenPart (d' * Polynomial.derivative r_a + Polynomial.derivative d' * r_a)).natDegree + 1
        else 0) = e_inf)
    (heinf_c : (if Even (r_c.natDegree - b'.natDegree) then
        (r_c.natDegree + b'.natDegree) / 2 - 1 -
          (evenPart (b' * Polynomial.derivative r_c + Polynomial.derivative b' * r_c)).natDegree + 1
        else 0) = e_inf)
    (hD'_pos : 1 ≤ D') (hD'_le_n : (D' : ℝ) ≤ (n : ℝ))
    (hD'_lo : (77313 / 10000000 : ℝ) * (n : ℝ) ≤ (D' : ℝ))
    (hhR_n : 10000 * (h_deg : ℝ) ≤ (n : ℝ))
    (hsum_D :
      let Q_u_a := evenPart (d' * Polynomial.derivative r_a + Polynomial.derivative d' * r_a)
      let Q_u_c := evenPart (b' * Polynomial.derivative r_c + Polynomial.derivative b' * r_c)
      let Q_bad_a := powPart (C Q_u_a.leadingCoeff⁻¹ * Q_u_a) *
        normalize (EuclideanDomain.gcd (sqfPart (C Q_u_a.leadingCoeff⁻¹ * Q_u_a)) (evenPart ((powPart d') ^ 2)))
      let Q_bad_c := powPart (C Q_u_c.leadingCoeff⁻¹ * Q_u_c) *
        normalize (EuclideanDomain.gcd (sqfPart (C Q_u_c.leadingCoeff⁻¹ * Q_u_c)) (evenPart ((powPart b') ^ 2)))
      (Q_bad_a * Q_bad_c).natDegree + e_inf + D' = (m + 3) / 4)
    (hKmax_le :
      let Q_u_a := evenPart (d' * Polynomial.derivative r_a + Polynomial.derivative d' * r_a)
      let Q_u_c := evenPart (b' * Polynomial.derivative r_c + Polynomial.derivative b' * r_c)
      let Q_sqf_a := sqfPart (C Q_u_a.leadingCoeff⁻¹ * Q_u_a)
      let Q_sqf_c := sqfPart (C Q_u_c.leadingCoeff⁻¹ * Q_u_c)
      let Q_good_a := Q_sqf_a / normalize (EuclideanDomain.gcd Q_sqf_a (evenPart ((powPart d') ^ 2)))
      let Q_good_c := Q_sqf_c / normalize (EuclideanDomain.gcd Q_sqf_c (evenPart ((powPart b') ^ 2)))
      Q_good_a.natDegree + Q_good_c.natDegree + g_ad.natDegree + g_cb.natDegree ≤ n + h_deg)
    (ha₁_good :
      let F := GaloisField 2 a
      let L := AlgebraicClosure F
      let ι : F →+* L := algebraMap F L
      let Q_u_a := evenPart (d' * Polynomial.derivative r_a + Polynomial.derivative d' * r_a)
      let Q_u_c := evenPart (b' * Polynomial.derivative r_c + Polynomial.derivative b' * r_c)
      let Q_sqf_a := sqfPart (C Q_u_a.leadingCoeff⁻¹ * Q_u_a)
      let g_a := normalize (EuclideanDomain.gcd Q_sqf_a (evenPart ((powPart d') ^ 2)))
      let Q_good_a := Q_sqf_a / g_a
      let Q_bad_a := powPart (C Q_u_a.leadingCoeff⁻¹ * Q_u_a) * g_a
      let Q_bad_c := powPart (C Q_u_c.leadingCoeff⁻¹ * Q_u_c) *
        normalize (EuclideanDomain.gcd (sqfPart (C Q_u_c.leadingCoeff⁻¹ * Q_u_c)) (evenPart ((powPart b') ^ 2)))
      let Q_fr := Q_bad_a * Q_bad_c
      let rootsGa_free := (Q_good_a.map ι).roots.toFinset.filter (fun β ↦ Q_fr.eval₂ ι β ≠ 0)
      D' - 1 ≤ (rootsGa_free.filter fun β ↦
        h'.eval₂ ι (sqrtL β) ≠ 0 ∧ (W2 r_a d').eval₂ ι (sqrtL β) ≠ 0).card) :
    let F := GaloisField 2 a
    let q : ℝ := ((2 ^ a : ℕ) : ℝ)
    |∑ w ∈ (Wset'_finite (F := F) m).toFinset,
        if IsCoprime (r_a + d' * fourPowComp w) g_ad ∧ IsCoprime (r_c + b' * fourPowComp w) g_cb then
          (moebius (r_a + d' * fourPowComp w) : ℝ) * (moebius (r_c + b' * fourPowComp w) : ℝ)
        else 0| ≤
      q * ((n : ℝ) + 1) * q ^ ((((m + 3) / 4 : ℕ) : ℝ) - (1 / 20000000 : ℝ) * (n : ℝ)) := by
  dsimp only
  let F := GaloisField 2 a
  have ha0 : a ≠ 0 := by omega
  have hcard : Nat.card F = 2 ^ a := GaloisField.card 2 a ha0
  set q : ℝ := ((2 ^ a : ℕ) : ℝ)
  have hq_ge : ((2 : ℝ) ^ (19 : ℕ)) ≤ q := by
    simp only [q]; exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) ha
  have hqpos : (0 : ℝ) < q := by linarith [show (0 : ℝ) < (2 : ℝ) ^ (19 : ℕ) by positivity]
  set Q_u_a := evenPart (d' * Polynomial.derivative r_a + Polynomial.derivative d' * r_a)
  set Q_u_c := evenPart (b' * Polynomial.derivative r_c + Polynomial.derivative b' * r_c)
  set Q_sqf_a := sqfPart (C Q_u_a.leadingCoeff⁻¹ * Q_u_a)
  set Q_sqf_c := sqfPart (C Q_u_c.leadingCoeff⁻¹ * Q_u_c)
  set g_a := normalize (EuclideanDomain.gcd Q_sqf_a (evenPart ((powPart d') ^ 2)))
  set g_c := normalize (EuclideanDomain.gcd Q_sqf_c (evenPart ((powPart b') ^ 2)))
  set Q_bad_a := powPart (C Q_u_a.leadingCoeff⁻¹ * Q_u_a) * g_a
  set Q_bad_c := powPart (C Q_u_c.leadingCoeff⁻¹ * Q_u_c) * g_c
  set Q_fr := Q_bad_a * Q_bad_c
  have hQfr_mon : Q_fr.Monic :=
    (isCoprime_Q_good_M_props hd'_mon hcop_ad hQu_a_ne).2.2.1.mul
      (isCoprime_Q_good_M_props hb'_mon hcop_cb hQu_c_ne).2.2.1
  let wterm (w : F[X]) : ℝ :=
    if IsCoprime (r_a + d' * fourPowComp w) g_ad ∧ IsCoprime (r_c + b' * fourPowComp w) g_cb then
      (moebius (r_a + d' * fourPowComp w) : ℝ) * (moebius (r_c + b' * fourPowComp w) : ℝ)
    else 0
  have hsum_D' : Q_fr.natDegree + e_inf + D' = (m + 3) / 4 := hsum_D
  have hW_eq : (Wset'_finite (F := F) m).toFinset = (finite_degree_lt (F := F) ((m + 3) / 4)).toFinset := by
    ext w; simp [Wset']
  rw [hW_eq]
  change |∑ w ∈ (finite_degree_lt (F := F) ((m + 3) / 4)).toFinset, wterm w| ≤ _
  rw [sum_degree_lt_eq_coset_sum' hQfr_mon hsum_D' wterm]
  set Cosets := (finite_degree_lt (F := F) Q_fr.natDegree).toFinset ×ˢ
    (finite_degree_lt (F := F) e_inf).toFinset
  have hCos_card : (Cosets.card : ℝ) = q ^ (Q_fr.natDegree + e_inf) := by
    have h1 : Cosets.card = (2 ^ a) ^ (Q_fr.natDegree + e_inf) := by
      rw [Finset.card_product,
        ← Set.ncard_coe_finset (finite_degree_lt (F := F) Q_fr.natDegree).toFinset, Set.Finite.coe_toFinset, ncard_degree_lt,
        ← Set.ncard_coe_finset (finite_degree_lt (F := F) e_inf).toFinset, Set.Finite.coe_toFinset, ncard_degree_lt,
        hcard, ← pow_add]
    rw [h1]; simp only [q, Nat.cast_pow]
  have hperCos : ∀ p ∈ Cosets,
      |∑ v ∈ (finite_degree_lt (F := F) D').toFinset, wterm (cosetBase' Q_fr D' p + Q_fr * v)| ≤
      ((D' : ℝ) + 1) * (betaTwo (1294 / 10)) ^ D' * q ^ (((D' : ℝ) + 1) / 2) := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    have hw0 : (cosetBase' Q_fr D' p).degree < (((m + 3) / 4 : ℕ) : WithBot ℕ) :=
      degree_cosetBase'_lt hQfr_mon hsum_D'
        ((finite_degree_lt (F := F) _).mem_toFinset.mp hp1)
        ((finite_degree_lt (F := F) _).mem_toFinset.mp hp2)
    obtain ⟨K, hK_le, hcos⟩ := sum3_single_coset_bound ha0 hAS hm hra_mon hra_deg
      hrc_mon hrc_deg hd'_mon hb'_mon hcop_ad hcop_cb
      hgad_mon hgad_sqf hgcb_mon hgcb_sqf hcross hQu_a_ne hQu_c_ne
      heinf_a heinf_c hD'_pos hw0 hsum_D ha₁_good
    have hKD_le : (K : ℝ) / (D' : ℝ) ≤ 1294 / 10 := by
      rw [div_le_iff₀ (by exact_mod_cast hD'_pos)]
      have hKR : (K : ℝ) ≤ (n : ℝ) + (h_deg : ℝ) := by exact_mod_cast (hK_le.trans hKmax_le)
      linarith only [hKR, hhR_n, hD'_lo]
    have hbinom := sum_two_pow_mul_choose_le_betaTwo_of_le hD'_pos (by norm_num : (2 : ℝ) ≤ 1294 / 10) hKD_le
    exact hcos.trans (mul_le_mul_of_nonneg_right hbinom (Real.rpow_nonneg hqpos.le _))
  calc |∑ p ∈ Cosets, ∑ v ∈ (finite_degree_lt (F := F) D').toFinset, wterm (cosetBase' Q_fr D' p + Q_fr * v)|
      ≤ ∑ p ∈ Cosets, |∑ v ∈ (finite_degree_lt (F := F) D').toFinset, wterm (cosetBase' Q_fr D' p + Q_fr * v)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ Cosets, ((D' : ℝ) + 1) * (betaTwo (1294 / 10)) ^ D' * q ^ (((D' : ℝ) + 1) / 2) :=
        Finset.sum_le_sum hperCos
    _ = q ^ (Q_fr.natDegree + e_inf) * (((D' : ℝ) + 1) * (betaTwo (1294 / 10)) ^ D' * q ^ (((D' : ℝ) + 1) / 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul, hCos_card]
    _ ≤ q * ((n : ℝ) + 1) * q ^ ((((m + 3) / 4 : ℕ) : ℝ) - (1 / 20000000 : ℝ) * (n : ℝ)) :=
        sum3_coset_rate_algebra hq_ge hsum_D' hD'_le_n hD'_lo

/-- **Per-`(b, d, B)` Sum 3 main-term cancellation bound** on any non-exceptional triple `(b, d, B)`:
combines `sum3_single_coset_bound` (`α = 1294 / 10` via `sum3_rate_of_le_slack`) and
`sum3_badA1_ncard_le` (`betaTwo 135 < 2 ^ 10 ≤ q ^ (10 / 19)`). -/
private lemma sum3_fixed_bd_B_bound {a : ℕ} (ha : 19 ≤ a) (hAS : VandermondeASBound a)
    {h b d B : (GaloisField 2 a)[X]} (hh : h ≠ 0)
    {n d_b d_d : ℕ} (hh_deg : h.degree < (n : WithBot ℕ))
    (hn_large : max 100000000 (10000 * h.natDegree + 10000) ≤ n)
    (_hbd : d_b ≤ d_d) (_hdd : (d_d : ℝ) ≤ (55 / 100 : ℝ) * (n : ℝ))
    (hsumR : (d_b : ℝ) + (d_d : ℝ) ≤ (969 / 1000 : ℝ) * (n : ℝ))
    (hb : b ∈ monicOfDegree (GaloisField 2 a) d_b)
    (hd : d ∈ monicOfDegree (GaloisField 2 a) d_d)
    (hcop : IsCoprime b d)
    (hB_mem : B ∈ Bset' (GaloisField 2 a) (n - d_b - d_d))
    (hB_ne : B ≠ 0)
    (hB_ge : (n - d_b - d_d) / 2 - (n - d_b - d_d) / 40000 ≤ B.natDegree)
    (hd_pow : (powPart d).natDegree < (n - d_b - d_d) / 40000)
    (hb_pow : (powPart b).natDegree < ((n - d_b - d_d) / 40000) / 4)
    (hQ1_pow :
      let a₀ := (h * polyInvMod d b) %ₘ d
      ((powPart (wronskianSqrt d (a₀ + d * fibreRep' (n - d_b - d_d) B 0))).natDegree : ℝ) <
        (1 / 500 : ℝ) * (((n - d_b - d_d : ℕ) : ℝ) / 4))
    (hQ2_pow :
      let a₀ := (h * polyInvMod d b) %ₘ d
      let c₀ := (a₀ * b + h) / d
      (powPart (wronskianSqrt b (c₀ + b * fibreRep' (n - d_b - d_d) B 0))).natDegree <
        (n - d_b - d_d) / 40000) :
    let F := GaloisField 2 a
    let q : ℝ := ((2 ^ a : ℕ) : ℝ)
    let m := n - d_b - d_d
    let a₀ := (h * polyInvMod d b) %ₘ d
    let c₀ := (a₀ * b + h) / d
    |(∑ a₁ ∈ (A1set'_finite (F := F) m).toFinset,
        ∑ w ∈ (Wset'_finite (F := F) m).toFinset,
          let u := fibreRep' m B a₁ + fourPowComp w
          (moebius (a₀ + d * u) : ℝ) * (moebius (c₀ + b * u) : ℝ))| ≤
      (q ^ h.natDegree + q) * ((n : ℝ) + 1) *
        q ^ ((((m + 1) / 4 + (m + 3) / 4 : ℕ) : ℝ) - (1 / 20000000 : ℝ) * (n : ℝ)) := by
  dsimp only
  let F := GaloisField 2 a
  let : Fintype F := Fintype.ofFinite F
  let L := AlgebraicClosure F
  let ι : F →+* L := algebraMap F L
  have ha0 : a ≠ 0 := by omega
  have hcard : Nat.card F = 2 ^ a := GaloisField.card 2 a ha0
  set q : ℝ := ((2 ^ a : ℕ) : ℝ)
  have hq_ge : ((2 : ℝ) ^ (19 : ℕ)) ≤ q := by
    simp only [q]; exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) ha
  have hqpos : (0 : ℝ) < q := by linarith [show (0 : ℝ) < (2 : ℝ) ^ (19 : ℕ) by positivity]
  have hq1 : (1 : ℝ) ≤ q := by linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ (19 : ℕ) by norm_num]
  have hn_big : 100000000 ≤ n := le_trans (le_max_left _ _) hn_large
  have hn_h : 10000 * h.natDegree + 10000 ≤ n := le_trans (le_max_right _ _) hn_large
  have hhR_n : 10000 * (h.natDegree : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 10000 * h.natDegree ≤ n)
  have hsum_nat : 1000 * (d_b + d_d) ≤ 969 * n := by
    have : (1000 * (d_b + d_d) : ℝ) ≤ (969 * n : ℝ) := by linarith only [hsumR]
    exact_mod_cast this
  set m := n - d_b - d_d
  have hm_lo : 31 * n ≤ 1000 * m := by omega
  have hm_ge1 : 1 ≤ m := by omega
  set r_cut := m / 40000
  set D_v := (m + 1) / 4
  set D_u := (m + 3) / 4
  obtain ⟨a₀, c₀, g_ad, g_cb, a₀', d', c₀', b', h',
    ha₀_def, hc₀_def, _ha₀_lt, _hbase_eq, _hc₀_lt, hgad_mon, hgcb_mon, hgg_dvd_h,
    ha₀_eq, hd_eq, hc₀_eq, hb_eq, hh_eq, hd'_mon, hb'_mon, hcop_a'd', hcop_c'b',
    heq', ha₀'_lt, hc₀'_lt_m, hc₀'_deg_bound⟩ :=
    mkSum3BDData hh hh_deg (by omega : d_b + d_d < n) hb hd hcop
  have ha₀_eq_def : (h * polyInvMod d b) %ₘ d = a₀ := ha₀_def.symm
  have hc₀_eq_def : (a₀ * b + h) / d = c₀ := hc₀_def.symm
  rw [ha₀_eq_def, hc₀_eq_def]
  have hh'_ne : h' ≠ 0 := fun h0 ↦ hh (by rw [← hh_eq, h0, mul_zero])
  have hgg_deg : g_ad.natDegree + g_cb.natDegree ≤ h.natDegree := by
    have h1 := Polynomial.natDegree_le_of_dvd hgg_dvd_h hh
    rwa [Polynomial.natDegree_mul hgad_mon.ne_zero hgcb_mon.ne_zero] at h1
  have hh'_deg : h'.natDegree ≤ h.natDegree := by
    have h1 : (g_ad * g_cb).natDegree + h'.natDegree = h.natDegree := by
      rw [← hh_eq, Polynomial.natDegree_mul (hgad_mon.mul hgcb_mon).ne_zero hh'_ne]
    omega
  -- If either `g_ad` or `g_cb` is not squarefree, every term vanishes!
  by_cases hgg_sqf : Squarefree g_ad ∧ Squarefree g_cb
  swap
  · have hsum0 : (∑ a₁ ∈ (A1set'_finite (F := F) m).toFinset,
        ∑ w ∈ (Wset'_finite (F := F) m).toFinset,
          let u := fibreRep' m B a₁ + fourPowComp w
          (moebius (a₀ + d * u) : ℝ) * (moebius (c₀ + b * u) : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun a₁ _ ↦ Finset.sum_eq_zero fun w _ ↦ ?_
      dsimp only
      have ha_fac : a₀ + d * (fibreRep' m B a₁ + fourPowComp w) = g_ad * (a₀' + d' * (fibreRep' m B a₁ + fourPowComp w)) := by
        rw [← ha₀_eq, ← hd_eq]; ring
      have hc_fac : c₀ + b * (fibreRep' m B a₁ + fourPowComp w) = g_cb * (c₀' + b' * (fibreRep' m B a₁ + fourPowComp w)) := by
        rw [← hc₀_eq, ← hb_eq]; ring
      by_cases h1 : Squarefree g_ad
      · have h2 : ¬ Squarefree g_cb := fun h2 ↦ hgg_sqf ⟨h1, h2⟩
        have hnc : ¬ Squarefree (c₀ + b * (fibreRep' m B a₁ + fourPowComp w)) := fun hsc ↦
          h2 (hsc.squarefree_of_dvd ⟨c₀' + b' * (fibreRep' m B a₁ + fourPowComp w), hc_fac⟩)
        rw [moebius_of_not_squarefree hnc]; simp
      · have hna : ¬ Squarefree (a₀ + d * (fibreRep' m B a₁ + fourPowComp w)) := fun hsa ↦
          h1 (hsa.squarefree_of_dvd ⟨a₀' + d' * (fibreRep' m B a₁ + fourPowComp w), ha_fac⟩)
        rw [moebius_of_not_squarefree hna]; simp
    rw [hsum0, abs_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (by positivity)) (Real.rpow_nonneg hqpos.le _)
  obtain ⟨hgad_sqf, hgcb_sqf⟩ := hgg_sqf
  -- Rewrite `(moebius (a₀ + d * u)) * (moebius (c₀ + b * u))` by pulling out `±1 = moebius g_ad * moebius g_cb`!
  have hmoeb_pull : ∀ u : F[X],
      (moebius (a₀ + d * u) : ℝ) * (moebius (c₀ + b * u) : ℝ) =
      ((moebius g_ad * moebius g_cb : ℤ) : ℝ) *
        (if IsCoprime (a₀' + d' * u) g_ad ∧ IsCoprime (c₀' + b' * u) g_cb then
          (moebius (a₀' + d' * u) : ℝ) * (moebius (c₀' + b' * u) : ℝ)
        else 0) := fun u ↦ by
    have ha_fac : a₀ + d * u = g_ad * (a₀' + d' * u) := by rw [← ha₀_eq, ← hd_eq]; ring
    have hc_fac : c₀ + b * u = g_cb * (c₀' + b' * u) := by rw [← hc₀_eq, ← hb_eq]; ring
    rw [ha_fac, hc_fac]
    split_ifs with hcop_gg
    · rw [hcop_gg.1.symm.isRelPrime.moebius_mul, hcop_gg.2.symm.isRelPrime.moebius_mul]
      push_cast; ring
    · rw [mul_zero]
      by_cases h1 : IsCoprime (a₀' + d' * u) g_ad
      · have h2 : ¬ IsCoprime (c₀' + b' * u) g_cb := fun h2 ↦ hcop_gg ⟨h1, h2⟩
        have hnot_sqf : ¬ Squarefree (g_cb * (c₀' + b' * u)) := fun hsq ↦ by
          have hrel := (squarefree_mul_iff.mp hsq).1
          apply h2
          set g := EuclideanDomain.gcd (c₀' + b' * u) g_cb
          obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp
            (hrel (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_left _ _))
          exact ⟨EuclideanDomain.gcdA _ _ * v, EuclideanDomain.gcdB _ _ * v, by
            linear_combination v * (EuclideanDomain.gcd_eq_gcd_ab (c₀' + b' * u) g_cb).symm + hv⟩
        rw [moebius_of_not_squarefree hnot_sqf]; simp
      · have hnot_sqf : ¬ Squarefree (g_ad * (a₀' + d' * u)) := fun hsq ↦ by
          have hrel := (squarefree_mul_iff.mp hsq).1
          apply h1
          obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp
            (hrel (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_left _ _))
          exact ⟨EuclideanDomain.gcdA _ _ * v, EuclideanDomain.gcdB _ _ * v, by
            linear_combination v * (EuclideanDomain.gcd_eq_gcd_ab (a₀' + d' * u) g_ad).symm + hv⟩
        rw [moebius_of_not_squarefree hnot_sqf]; simp
  have hε_gg : |((moebius g_ad * moebius g_cb : ℤ) : ℝ)| = 1 := by
    push_cast; rw [abs_mul]
    rcases moebius_eq_one_or_neg_one_of_squarefree hgad_mon hgad_sqf with h1 | h1 <;>
    rcases moebius_eq_one_or_neg_one_of_squarefree hgcb_mon hgcb_sqf with h2 | h2 <;>
    (rw [h1, h2]; norm_num)
  -- Extract `a₁`-independent `Q_u_a, Q_u_c, Q_good_a, Q_bad_a, Q_good_c, Q_bad_c, Q_fr, e_inf, D'`!
  have h0_mem : (0 : F[X]) ∈ A1set' F m := by
    simp only [A1set', Set.mem_ofPred_eq, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
  have h2B_gt_h : h.natDegree < 2 * B.natDegree := by omega
  have ha₀'_bound : a₀'.natDegree < d'.natDegree ∨ a₀'.natDegree < 2 * B.natDegree := by
    by_cases ha0' : a₀' = 0
    · right; rw [ha0', Polynomial.natDegree_zero]; omega
    · left
      have hlt := ha₀'_lt
      rwa [Polynomial.degree_eq_natDegree ha0', Polynomial.degree_eq_natDegree hd'_mon.ne_zero, Nat.cast_lt] at hlt
  have hc₀'_bound : c₀'.natDegree < b'.natDegree ∨ c₀'.natDegree < 2 * B.natDegree := by
    rcases hc₀'_deg_bound with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (lt_of_le_of_lt h2 h2B_gt_h)
  have ha₀'_lt_m : a₀'.degree < ((d'.natDegree + m : ℕ) : WithBot ℕ) :=
    lt_of_lt_of_le ha₀'_lt (by rw [Polynomial.degree_eq_natDegree hd'_mon.ne_zero]; exact Nat.cast_le.mpr (by omega))
  set r_a0 := a₀' + d' * fibreRep' m B 0
  set r_c0 := c₀' + b' * fibreRep' m B 0
  have hQT2_a0 := sum3_QT2_props hm_ge1 hd'_mon hB_mem h0_mem hB_ne ha₀'_lt_m ha₀'_bound
  have hQT2_c0 := sum3_QT2_props hm_ge1 hb'_mon hB_mem h0_mem hB_ne hc₀'_lt_m hc₀'_bound
  set Q_u_a := evenPart (d' * Polynomial.derivative r_a0 + Polynomial.derivative d' * r_a0)
  set Q_u_c := evenPart (b' * Polynomial.derivative r_c0 + Polynomial.derivative b' * r_c0)
  have hQu_a_ne : Q_u_a ≠ 0 := hQT2_a0.2.2.2.1
  have hQu_c_ne : Q_u_c ≠ 0 := hQT2_c0.2.2.2.1
  set Q_sqf_a := sqfPart (C Q_u_a.leadingCoeff⁻¹ * Q_u_a)
  set Q_sqf_c := sqfPart (C Q_u_c.leadingCoeff⁻¹ * Q_u_c)
  set g_a := normalize (EuclideanDomain.gcd Q_sqf_a (evenPart ((powPart d') ^ 2)))
  set g_c := normalize (EuclideanDomain.gcd Q_sqf_c (evenPart ((powPart b') ^ 2)))
  set Q_good_a := Q_sqf_a / g_a
  set Q_good_c := Q_sqf_c / g_c
  set Q_bad_a := powPart (C Q_u_a.leadingCoeff⁻¹ * Q_u_a) * g_a
  set Q_bad_c := powPart (C Q_u_c.leadingCoeff⁻¹ * Q_u_c) * g_c
  set Q_fr := Q_bad_a * Q_bad_c
  set e_inf := if Even m then m / 2 - B.natDegree else 0
  have hcop_ra0 : IsCoprime r_a0 d' := isCoprime_of_dvd_sub hcop_a'd' ⟨fibreRep' m B 0, by simp [r_a0]⟩
  have hcop_rc0 : IsCoprime r_c0 b' := isCoprime_of_dvd_sub hcop_c'b' ⟨fibreRep' m B 0, by simp [r_c0]⟩
  have hprops_a := isCoprime_Q_good_M_props hd'_mon hcop_ra0 hQu_a_ne
  have hprops_c := isCoprime_Q_good_M_props hb'_mon hcop_rc0 hQu_c_ne
  have hQfr_mon : Q_fr.Monic := hprops_a.2.2.1.mul hprops_c.2.2.1
  -- Certify freezing degree budget: `Q_fr.natDegree + e_inf < (24 / 10000) * (m / 4)`!
  dsimp only at hQ1_pow hQ2_pow
  have hQba_pow_le : ((powPart (C Q_u_a.leadingCoeff⁻¹ * Q_u_a)).natDegree : ℝ) < (1 / 500 : ℝ) * ((m : ℝ) / 4) := by
    have h1 := natDegree_powPart_Qu_le_wronskianSqrt hgad_mon.ne_zero hQu_a_ne
    have hmul_a : g_ad * r_a0 = a₀ + d * fibreRep' m B 0 := by rw [← ha₀_eq, ← hd_eq]; simp [r_a0]; ring
    rw [hd_eq, hmul_a] at h1
    rw [ha₀_eq_def] at hQ1_pow
    exact lt_of_le_of_lt (by exact_mod_cast h1) hQ1_pow
  have hQbc_pow_lt : (powPart (C Q_u_c.leadingCoeff⁻¹ * Q_u_c)).natDegree < r_cut := by
    have h1 := natDegree_powPart_Qu_le_wronskianSqrt hgcb_mon.ne_zero hQu_c_ne
    have hmul_c : g_cb * r_c0 = c₀ + b * fibreRep' m B 0 := by rw [← hc₀_eq, ← hb_eq]; simp [r_c0]; ring
    rw [hb_eq, hmul_c] at h1
    rw [ha₀_eq_def, hc₀_eq_def] at hQ2_pow
    exact lt_of_le_of_lt h1 hQ2_pow
  have hga_lt : g_a.natDegree < r_cut := by
    have hdvd1 : g_a ∣ evenPart ((powPart d') ^ 2) := (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_right _ _)
    have hev_eq : evenPart ((powPart d') ^ 2) = (powPart d').map (frobeniusEquiv F 2).toRingHom :=
      evenPart_sq_eq_map_frobenius _
    have hne : evenPart ((powPart d') ^ 2) ≠ 0 := by
      rw [hev_eq]; exact (Polynomial.map_ne_zero_iff (frobeniusEquiv F 2).injective).mpr (powPart_monic d').ne_zero
    have h1 := Polynomial.natDegree_le_of_dvd hdvd1 hne
    rw [hev_eq, Polynomial.natDegree_map_eq_of_injective (show Function.Injective (frobeniusEquiv F 2).toRingHom from
      (frobeniusEquiv F 2).injective)] at h1
    have h2 : (powPart d').natDegree ≤ (powPart d).natDegree :=
      natDegree_powPart_le_of_dvd hd'_mon.ne_zero hd.1.ne_zero ⟨g_ad, by rw [mul_comm, hd_eq]⟩
    omega
  have hgc_lt : g_c.natDegree < r_cut := by
    have hdvd1 : g_c ∣ evenPart ((powPart b') ^ 2) := (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_right _ _)
    have hev_eq : evenPart ((powPart b') ^ 2) = (powPart b').map (frobeniusEquiv F 2).toRingHom :=
      evenPart_sq_eq_map_frobenius _
    have hne : evenPart ((powPart b') ^ 2) ≠ 0 := by
      rw [hev_eq]; exact (Polynomial.map_ne_zero_iff (frobeniusEquiv F 2).injective).mpr (powPart_monic b').ne_zero
    have h1 := Polynomial.natDegree_le_of_dvd hdvd1 hne
    rw [hev_eq, Polynomial.natDegree_map_eq_of_injective (show Function.Injective (frobeniusEquiv F 2).toRingHom from
      (frobeniusEquiv F 2).injective)] at h1
    have h2 : (powPart b').natDegree ≤ (powPart b).natDegree :=
      natDegree_powPart_le_of_dvd hb'_mon.ne_zero hb.1.ne_zero ⟨g_cb, by rw [mul_comm, hb_eq]⟩
    omega
  have heinf_le : e_inf ≤ r_cut := by
    dsimp only [e_inf]; split_ifs <;> omega
  have hQfr_le_sum : Q_fr.natDegree + e_inf ≤
      (powPart (C Q_u_a.leadingCoeff⁻¹ * Q_u_a)).natDegree + g_a.natDegree +
      (powPart (C Q_u_c.leadingCoeff⁻¹ * Q_u_c)).natDegree + g_c.natDegree + e_inf := by
    have h1 : Q_fr.natDegree ≤ Q_bad_a.natDegree + Q_bad_c.natDegree := Polynomial.natDegree_mul_le
    have h2 : Q_bad_a.natDegree ≤ (powPart (C Q_u_a.leadingCoeff⁻¹ * Q_u_a)).natDegree + g_a.natDegree :=
      Polynomial.natDegree_mul_le
    have h3 : Q_bad_c.natDegree ≤ (powPart (C Q_u_c.leadingCoeff⁻¹ * Q_u_c)).natDegree + g_c.natDegree :=
      Polynomial.natDegree_mul_le
    omega
  have hfreeze_R : ((Q_fr.natDegree + e_inf : ℕ) : ℝ) < (24 / 10000 : ℝ) * ((m : ℝ) / 4) := by
    have h1 : ((Q_fr.natDegree + e_inf : ℕ) : ℝ) ≤
        ((powPart (C Q_u_a.leadingCoeff⁻¹ * Q_u_a)).natDegree : ℝ) + (g_a.natDegree : ℝ) +
        ((powPart (C Q_u_c.leadingCoeff⁻¹ * Q_u_c)).natDegree : ℝ) + (g_c.natDegree : ℝ) + (e_inf : ℝ) := by
      exact_mod_cast hQfr_le_sum
    have hrc_R : (r_cut : ℝ) ≤ (m : ℝ) / 40000 := by
      have : 40000 * r_cut ≤ m := Nat.mul_div_le m 40000
      have hR : 40000 * (r_cut : ℝ) ≤ (m : ℝ) := by exact_mod_cast this
      linarith only [hR]
    have hga_R : (g_a.natDegree : ℝ) ≤ (r_cut : ℝ) := by exact_mod_cast hga_lt.le
    have hQbc_R : ((powPart (C Q_u_c.leadingCoeff⁻¹ * Q_u_c)).natDegree : ℝ) ≤ (r_cut : ℝ) := by
      exact_mod_cast hQbc_pow_lt.le
    have hgc_R : (g_c.natDegree : ℝ) ≤ (r_cut : ℝ) := by exact_mod_cast hgc_lt.le
    have he_R : (e_inf : ℝ) ≤ (r_cut : ℝ) := by exact_mod_cast heinf_le
    linarith only [h1, hQba_pow_le, hga_R, hQbc_R, hgc_R, he_R, hrc_R]
  have hD'_lt : Q_fr.natDegree + e_inf < D_u := by
    have hDu_R : (m : ℝ) / 4 ≤ (D_u : ℝ) := by
      have : m ≤ 4 * D_u := by omega
      have hR : (m : ℝ) ≤ 4 * (D_u : ℝ) := by exact_mod_cast this
      linarith only [hR]
    have h1 : ((Q_fr.natDegree + e_inf : ℕ) : ℝ) < (D_u : ℝ) := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_ge1
      linarith only [hfreeze_R, hDu_R, hm_pos]
    exact_mod_cast h1
  set D' := D_u - (Q_fr.natDegree + e_inf)
  have hD'_pos : 1 ≤ D' := by omega
  have hD'_le_n : (D' : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : D' ≤ n)
  have hsum_D : Q_fr.natDegree + e_inf + D' = D_u := by omega
  have hD'_lo : (77313 / 10000000 : ℝ) * (n : ℝ) ≤ (D' : ℝ) := by
    have hDu_R : (m : ℝ) / 4 ≤ (D_u : ℝ) := by
      have : m ≤ 4 * D_u := by omega
      have hR : (m : ℝ) ≤ 4 * (D_u : ℝ) := by exact_mod_cast this
      linarith only [hR]
    have hm_R : (31 / 1000 : ℝ) * (n : ℝ) ≤ (m : ℝ) := by
      have : (31 * n : ℝ) ≤ (1000 * m : ℝ) := by exact_mod_cast hm_lo
      linarith only [this]
    have hD'_eq : (D' : ℝ) = (D_u : ℝ) - ((Q_fr.natDegree + e_inf : ℕ) : ℝ) := by
      simp only [D']; rw [Nat.cast_sub hD'_lt.le]
    have hn_R : (100000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_big
    linarith only [hD'_eq, hDu_R, hfreeze_R, hm_R, hn_R]
  -- Bound total pole count `K_max := Q_good_a.natDegree + Q_good_c.natDegree + g_ad.natDegree + g_cb.natDegree`!
  have hKmax_le : Q_good_a.natDegree + Q_good_c.natDegree + g_ad.natDegree + g_cb.natDegree ≤ n + h.natDegree := by
    have hQa_le : Q_good_a.natDegree ≤ d'.natDegree + B.natDegree := by
      have h1 : Q_good_a.natDegree + Q_bad_a.natDegree = Q_u_a.natDegree := by
        have := congrArg Polynomial.natDegree hprops_a.1
        rw [Polynomial.natDegree_mul hprops_a.2.1.ne_zero hprops_a.2.2.1.ne_zero,
          Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hQu_a_ne))] at this
        exact this
      have h2 : Q_u_a.natDegree = d'.natDegree + B.natDegree := hQT2_a0.2.2.2.2.1; omega
    have hQc_le : Q_good_c.natDegree ≤ b'.natDegree + B.natDegree := by
      have h1 : Q_good_c.natDegree + Q_bad_c.natDegree = Q_u_c.natDegree := by
        have := congrArg Polynomial.natDegree hprops_c.1
        rw [Polynomial.natDegree_mul hprops_c.2.1.ne_zero hprops_c.2.2.1.ne_zero,
          Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hQu_c_ne))] at this
        exact this
      have h2 : Q_u_c.natDegree = b'.natDegree + B.natDegree := hQT2_c0.2.2.2.2.1; omega
    have hB_le : 2 * B.natDegree ≤ m := by
      by_cases he : Even m
      · have hlt : B.degree < ((m / 2 : ℕ) : WithBot ℕ) := by simpa [Bset', he] using hB_mem
        rw [Polynomial.degree_eq_natDegree hB_ne, Nat.cast_lt] at hlt; omega
      · have hBm : B ∈ monicOfDegree F ((m - 1) / 2) := by simpa [Bset', he] using hB_mem
        have := hBm.2; omega
    have hd'_le : d'.natDegree ≤ d_d := by
      have h1 : g_ad.natDegree + d'.natDegree = d_d := by
        rw [← hd.2, ← hd_eq, Polynomial.natDegree_mul hgad_mon.ne_zero hd'_mon.ne_zero]
      omega
    have hb'_le : b'.natDegree ≤ d_b := by
      have h1 : g_cb.natDegree + b'.natDegree = d_b := by
        rw [← hb.2, ← hb_eq, Polynomial.natDegree_mul hgcb_mon.ne_zero hb'_mon.ne_zero]
      omega
    omega
  -- Split `a₁ ∈ Afin` into `Agood` and `Abad`!
  set Afin := (A1set'_finite (F := F) m).toFinset
  set Wfin := (Wset'_finite (F := F) m).toFinset
  have hAfin_card : (Afin.card : ℝ) = q ^ D_v := by
    have h1 : Afin.card = (2 ^ a) ^ D_v := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_A1set', hcard]
    rw [h1]; simp only [q, Nat.cast_pow]
  have hWfin_card : (Wfin.card : ℝ) = q ^ D_u := by
    have h1 : Wfin.card = (2 ^ a) ^ D_u := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_Wset', hcard]
    rw [h1]; simp only [q, Nat.cast_pow]
  set rootsGa := (Q_good_a.map ι).roots.toFinset
  set rootsGa_free := rootsGa.filter fun β ↦ Q_fr.eval₂ ι β ≠ 0
  let isGoodA1 (a₁ : F[X]) : Prop :=
    D' - 1 ≤ (rootsGa_free.filter fun β ↦
      h'.eval₂ ι (sqrtL β) ≠ 0 ∧ (W2 (a₀' + d' * fibreRep' m B a₁) d').eval₂ ι (sqrtL β) ≠ 0).card
  let innerSum (a₁ : F[X]) : ℝ :=
    ∑ w ∈ Wfin,
      let u := fibreRep' m B a₁ + fourPowComp w
      if IsCoprime (a₀' + d' * u) g_ad ∧ IsCoprime (c₀' + b' * u) g_cb then
        (moebius (a₀' + d' * u) : ℝ) * (moebius (c₀' + b' * u) : ℝ)
      else 0
  have hpull_eq :
      |(∑ a₁ ∈ Afin, ∑ w ∈ Wfin,
          let u := fibreRep' m B a₁ + fourPowComp w
          (moebius (a₀ + d * u) : ℝ) * (moebius (c₀ + b * u) : ℝ))| =
      |∑ a₁ ∈ Afin, innerSum a₁| := by
    have heq : (∑ a₁ ∈ Afin, ∑ w ∈ Wfin,
        let u := fibreRep' m B a₁ + fourPowComp w
        (moebius (a₀ + d * u) : ℝ) * (moebius (c₀ + b * u) : ℝ)) =
        ((moebius g_ad * moebius g_cb : ℤ) : ℝ) * ∑ a₁ ∈ Afin, innerSum a₁ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ hmoeb_pull _
    rw [heq, abs_mul, hε_gg, one_mul]
  rw [hpull_eq]
  -- 1. Bad `a₁` contribution via `sum3_badA1_ncard_le`!
  have hAbad_le : |∑ a₁ ∈ Afin.filter (fun a₁ ↦ ¬ isGoodA1 a₁), innerSum a₁| ≤
      q ^ h.natDegree * ((n : ℝ) + 1) *
        q ^ (((D_v + D_u : ℕ) : ℝ) - (1 / 20000000 : ℝ) * (n : ℝ)) := by
    have htriv : ∀ a₁, |innerSum a₁| ≤ q ^ D_u := fun a₁ ↦ by
      calc |innerSum a₁|
          ≤ ∑ w ∈ Wfin, |(let u := fibreRep' m B a₁ + fourPowComp w
              if IsCoprime (a₀' + d' * u) g_ad ∧ IsCoprime (c₀' + b' * u) g_cb then
                (moebius (a₀' + d' * u) : ℝ) * (moebius (c₀' + b' * u) : ℝ) else 0)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _w ∈ Wfin, (1 : ℝ) := Finset.sum_le_sum fun w _ ↦ by
            dsimp only; split_ifs
            · rw [abs_mul]
              exact (mul_le_mul (abs_moebius_le_one _) (abs_moebius_le_one _) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
            · simp
        _ = q ^ D_u := by simp [hWfin_card]
    -- Apply `sum3_badA1_ncard_le`!
    have hd'_ne_Ga : ∀ β ∈ rootsGa, d'.eval₂ ι (sqrtL β) ≠ 0 := by
      intro β hβ hd0
      obtain ⟨u, v, huv⟩ := hprops_a.2.2.2.2.2.1
      have hev := congrArg (Polynomial.eval₂ ι (sqrtL β)) huv
      have hQg0 : (Q_good_a.comp (Polynomial.X ^ 2)).eval₂ ι (sqrtL β) = 0 := by
        rw [Polynomial.eval₂_comp, Polynomial.eval₂_pow, Polynomial.eval₂_X, sqrtL_sq, ← Polynomial.eval_map]
        exact (Polynomial.mem_roots (hprops_a.2.1.map ι).ne_zero).mp (Multiset.mem_toFinset.mp hβ)
      rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, hQg0, hd0,
        mul_zero, mul_zero, add_zero, Polynomial.eval₂_one] at hev
      exact zero_ne_one hev
    have hQga_deg : Q_good_a.natDegree + Q_bad_a.natDegree = d'.natDegree + B.natDegree := by
      have h1 := congrArg Polynomial.natDegree hprops_a.1
      rw [Polynomial.natDegree_mul hprops_a.2.1.ne_zero hprops_a.2.2.1.ne_zero,
        Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hQu_a_ne))] at h1
      exact h1.trans hQT2_a0.2.2.2.2.1
    have hh_le_Dv : h.natDegree ≤ D_v := by omega
    have hbad_mds := sum3_badA1_ncard_le (a₀' := a₀') hm_ge1 hd'_mon hB_mem hB_ne hh'_ne
      hprops_a.2.1 hprops_a.2.2.2.1 hprops_a.2.2.1 hprops_c.2.2.1 hprops_a.2.2.2.2.1
      hQga_deg hd'_ne_Ga hD'_pos hh'_deg hh_le_Dv hsum_D
    set S_cand := rootsGa_free.filter fun β ↦ h'.eval₂ ι (sqrtL β) ≠ 0
    set m_hit := D_v - h.natDegree
    have hbad_card : ((Afin.filter (fun a₁ ↦ ¬ isGoodA1 a₁)).card : ℝ) ≤
        q ^ h.natDegree * (Nat.choose S_cand.card m_hit : ℝ) := by
      have hset_eq : ((Afin.filter (fun a₁ ↦ ¬ isGoodA1 a₁) : Finset F[X]) : Set F[X]) =
          {a₁ ∈ A1set' F m | ¬ (D' - 1 ≤ (rootsGa_free.filter fun β ↦
            h'.eval₂ ι (sqrtL β) ≠ 0 ∧ (W2 (a₀' + d' * fibreRep' m B a₁) d').eval₂ ι (sqrtL β) ≠ 0).card)} := by
        ext a₁; simp [Afin, isGoodA1]
      rw [← Set.ncard_coe_finset, hset_eq]
      have h1N : Set.ncard {a₁ ∈ A1set' F m | ¬ (D' - 1 ≤ (rootsGa_free.filter fun β ↦
            h'.eval₂ ι (sqrtL β) ≠ 0 ∧ (W2 (a₀' + d' * fibreRep' m B a₁) d').eval₂ ι (sqrtL β) ≠ 0).card)} ≤
          (2 ^ a) ^ h.natDegree * Nat.choose S_cand.card m_hit := by
        rw [← hcard]; exact hbad_mds
      have h1R : (Set.ncard {a₁ ∈ A1set' F m | ¬ (D' - 1 ≤ (rootsGa_free.filter fun β ↦
            h'.eval₂ ι (sqrtL β) ≠ 0 ∧ (W2 (a₀' + d' * fibreRep' m B a₁) d').eval₂ ι (sqrtL β) ≠ 0).card)} : ℝ) ≤
          (((2 ^ a) ^ h.natDegree * Nat.choose S_cand.card m_hit : ℕ) : ℝ) := by
        exact_mod_cast h1N
      rw [Nat.cast_mul, Nat.cast_pow] at h1R
      exact h1R
    -- Bound `Nat.choose S_cand.card m_hit ≤ (n + 1) * q ^ ((10 / 19) * D_v)`!
    have hm_hit_pos : 1 ≤ m_hit := by omega
    have hScand_le_n : S_cand.card ≤ n := by
      have h1 : S_cand.card ≤ rootsGa.card :=
        (Finset.card_filter_le _ _).trans (Finset.card_filter_le _ _)
      have h2 : rootsGa.card = Q_good_a.natDegree :=
        (monic_squarefree_splits_finset (L := L) hprops_a.2.1 hprops_a.2.2.2.1).2
      have h3 : Q_good_a.natDegree ≤ n := by
        have hB_le : 2 * B.natDegree ≤ m := by
          by_cases he : Even m
          · have hlt : B.degree < ((m / 2 : ℕ) : WithBot ℕ) := by simpa [Bset', he] using hB_mem
            rw [Polynomial.degree_eq_natDegree hB_ne, Nat.cast_lt] at hlt; omega
          · have hBm : B ∈ monicOfDegree F ((m - 1) / 2) := by simpa [Bset', he] using hB_mem
            have := hBm.2; omega
        have hd'_le : d'.natDegree ≤ d_d := by
          have h4 : g_ad.natDegree + d'.natDegree = d_d := by
            rw [← hd.2, ← hd_eq, Polynomial.natDegree_mul hgad_mon.ne_zero hd'_mon.ne_zero]
          omega
        omega
      omega
    have hchoose_le : (Nat.choose S_cand.card m_hit : ℝ) ≤ ((n : ℝ) + 1) * q ^ ((10 / 19 : ℝ) * (D_v : ℝ)) :=
      sum3_badA1_choose_algebra hq_ge hm_hit_pos (by omega) (by omega) hScand_le_n (by omega)
    have hDv_lo : (1 / 1000 : ℝ) * (n : ℝ) ≤ (D_v : ℝ) := by
      have : n ≤ 1000 * D_v := by omega
      have hR : (n : ℝ) ≤ 1000 * (D_v : ℝ) := by exact_mod_cast this
      linarith only [hR]
    calc |∑ a₁ ∈ Afin.filter (fun a₁ ↦ ¬ isGoodA1 a₁), innerSum a₁|
        ≤ ∑ a₁ ∈ Afin.filter (fun a₁ ↦ ¬ isGoodA1 a₁), |innerSum a₁| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a₁ ∈ Afin.filter (fun a₁ ↦ ¬ isGoodA1 a₁), q ^ D_u := Finset.sum_le_sum fun a₁ _ ↦ htriv a₁
      _ = ((Afin.filter (fun a₁ ↦ ¬ isGoodA1 a₁)).card : ℝ) * q ^ D_u := by simp
      _ ≤ (q ^ h.natDegree * (((n : ℝ) + 1) * q ^ ((10 / 19 : ℝ) * (D_v : ℝ)))) * q ^ D_u :=
          mul_le_mul_of_nonneg_right
            (hbad_card.trans (mul_le_mul_of_nonneg_left hchoose_le (by positivity))) (by positivity)
      _ = q ^ h.natDegree * ((n : ℝ) + 1) * q ^ ((10 / 19 : ℝ) * (D_v : ℝ) + (D_u : ℝ)) := by
          rw [← Real.rpow_natCast q D_u]
          have h1 : (q ^ h.natDegree * (((n : ℝ) + 1) * q ^ ((10 / 19 : ℝ) * (D_v : ℝ)))) * q ^ (D_u : ℝ) =
              q ^ h.natDegree * ((n : ℝ) + 1) * (q ^ ((10 / 19 : ℝ) * (D_v : ℝ)) * q ^ (D_u : ℝ)) := by ring
          rw [h1, ← Real.rpow_add hqpos]
      _ ≤ q ^ h.natDegree * ((n : ℝ) + 1) *
            q ^ (((D_v + D_u : ℕ) : ℝ) - (1 / 20000000 : ℝ) * (n : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 ?_) (by positivity)
          rw [Nat.cast_add]; linarith only [hDv_lo]
  -- 2. Good `a₁` contribution via coset partition + `sum3_single_coset_bound` + `sum3_rate_of_le_slack`!
  have hAgood_le : |∑ a₁ ∈ Afin.filter isGoodA1, innerSum a₁| ≤
      q * ((n : ℝ) + 1) * q ^ (((D_v + D_u : ℕ) : ℝ) - (1 / 20000000 : ℝ) * (n : ℝ)) := by
    have hper_a₁ : ∀ a₁ ∈ Afin.filter isGoodA1,
        |innerSum a₁| ≤ q * ((n : ℝ) + 1) * q ^ ((D_u : ℝ) - (1 / 20000000 : ℝ) * (n : ℝ)) := by
      intro a₁ ha₁_f
      obtain ⟨ha₁_m0, ha₁_g⟩ := Finset.mem_filter.mp ha₁_f
      have ha₁_m : a₁ ∈ A1set' F m := (A1set'_finite (F := F) m).mem_toFinset.mp ha₁_m0
      set r_a := a₀' + d' * fibreRep' m B a₁
      set r_c := c₀' + b' * fibreRep' m B a₁
      have hQT2_a := sum3_QT2_props hm_ge1 hd'_mon hB_mem ha₁_m hB_ne ha₀'_lt_m ha₀'_bound
      have hQT2_c := sum3_QT2_props hm_ge1 hb'_mon hB_mem ha₁_m hB_ne hc₀'_lt_m hc₀'_bound
      -- Notice `Q_T2(r_a, d') = Q_T2(r_a0, d')` and `Q_T2(r_c, b') = Q_T2(r_c0, b')`!
      have hQT2_a_eq : d' * Polynomial.derivative r_a + Polynomial.derivative d' * r_a =
          d' * Polynomial.derivative r_a0 + Polynomial.derivative d' * r_a0 :=
        hQT2_a.2.2.1.trans hQT2_a0.2.2.1.symm
      have hQT2_c_eq : b' * Polynomial.derivative r_c + Polynomial.derivative b' * r_c =
          b' * Polynomial.derivative r_c0 + Polynomial.derivative b' * r_c0 :=
        hQT2_c.2.2.1.trans hQT2_c0.2.2.1.symm
      have hcop_ra : IsCoprime r_a d' :=
        isCoprime_of_dvd_sub hcop_a'd' ⟨fibreRep' m B a₁, by simp [r_a]⟩
      have hcop_rc : IsCoprime r_c b' :=
        isCoprime_of_dvd_sub hcop_c'b' ⟨fibreRep' m B a₁, by simp [r_c]⟩
      have hcross_a₁ : r_a * b' + r_c * d' = h' := by
        have h1 : r_a * b' + r_c * d' = a₀' * b' + c₀' * d' + (d' * b' * fibreRep' m B a₁ + d' * b' * fibreRep' m B a₁) := by
          simp only [r_a, r_c]; ring
        rw [h1, CharTwo.add_self_eq_zero, add_zero, ← heq', ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
      have hinner_eq : innerSum a₁ = ∑ w ∈ Wfin,
          if IsCoprime (r_a + d' * fourPowComp w) g_ad ∧ IsCoprime (r_c + b' * fourPowComp w) g_cb then
            (moebius (r_a + d' * fourPowComp w) : ℝ) * (moebius (r_c + b' * fourPowComp w) : ℝ)
          else 0 := by
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        have h1 : a₀' + d' * (fibreRep' m B a₁ + fourPowComp w) = r_a + d' * fourPowComp w := by
          simp only [r_a]; ring
        have h2 : c₀' + b' * (fibreRep' m B a₁ + fourPowComp w) = r_c + b' * fourPowComp w := by
          simp only [r_c]; ring
        simp only [h1, h2]
      rw [hinner_eq]
      have hQu_a_ne' : evenPart (d' * Polynomial.derivative r_a + Polynomial.derivative d' * r_a) ≠ 0 := by
        rw [hQT2_a_eq]; exact hQu_a_ne
      have hQu_c_ne' : evenPart (b' * Polynomial.derivative r_c + Polynomial.derivative b' * r_c) ≠ 0 := by
        rw [hQT2_c_eq]; exact hQu_c_ne
      have hsum_D' :
          (let Q_u_a := evenPart (d' * Polynomial.derivative r_a + Polynomial.derivative d' * r_a)
           let Q_u_c := evenPart (b' * Polynomial.derivative r_c + Polynomial.derivative b' * r_c)
           let Q_bad_a := powPart (C Q_u_a.leadingCoeff⁻¹ * Q_u_a) *
             normalize (EuclideanDomain.gcd (sqfPart (C Q_u_a.leadingCoeff⁻¹ * Q_u_a)) (evenPart ((powPart d') ^ 2)))
           let Q_bad_c := powPart (C Q_u_c.leadingCoeff⁻¹ * Q_u_c) *
             normalize (EuclideanDomain.gcd (sqfPart (C Q_u_c.leadingCoeff⁻¹ * Q_u_c)) (evenPart ((powPart b') ^ 2)))
           (Q_bad_a * Q_bad_c).natDegree + e_inf + D' = (m + 3) / 4) := by
        dsimp only; rw [hQT2_a_eq, hQT2_c_eq]
        simpa only [Q_fr, Q_bad_a, Q_bad_c, g_a, g_c, Q_sqf_a, Q_sqf_c, Q_u_a, Q_u_c, D_u] using hsum_D
      have hKmax_le' :
          (let Q_u_a := evenPart (d' * Polynomial.derivative r_a + Polynomial.derivative d' * r_a)
           let Q_u_c := evenPart (b' * Polynomial.derivative r_c + Polynomial.derivative b' * r_c)
           let Q_sqf_a := sqfPart (C Q_u_a.leadingCoeff⁻¹ * Q_u_a)
           let Q_sqf_c := sqfPart (C Q_u_c.leadingCoeff⁻¹ * Q_u_c)
           let Q_good_a := Q_sqf_a / normalize (EuclideanDomain.gcd Q_sqf_a (evenPart ((powPart d') ^ 2)))
           let Q_good_c := Q_sqf_c / normalize (EuclideanDomain.gcd Q_sqf_c (evenPart ((powPart b') ^ 2)))
           Q_good_a.natDegree + Q_good_c.natDegree + g_ad.natDegree + g_cb.natDegree ≤ n + h.natDegree) := by
        dsimp only; rw [hQT2_a_eq, hQT2_c_eq]
        simpa only [Q_good_a, Q_good_c, g_a, g_c, Q_sqf_a, Q_sqf_c, Q_u_a, Q_u_c] using hKmax_le
      have ha₁_g' :
          (let Q_u_a := evenPart (d' * Polynomial.derivative r_a + Polynomial.derivative d' * r_a)
           let Q_u_c := evenPart (b' * Polynomial.derivative r_c + Polynomial.derivative b' * r_c)
           let Q_sqf_a := sqfPart (C Q_u_a.leadingCoeff⁻¹ * Q_u_a)
           let g_a := normalize (EuclideanDomain.gcd Q_sqf_a (evenPart ((powPart d') ^ 2)))
           let Q_good_a := Q_sqf_a / g_a
           let Q_bad_a := powPart (C Q_u_a.leadingCoeff⁻¹ * Q_u_a) * g_a
           let Q_bad_c := powPart (C Q_u_c.leadingCoeff⁻¹ * Q_u_c) *
             normalize (EuclideanDomain.gcd (sqfPart (C Q_u_c.leadingCoeff⁻¹ * Q_u_c)) (evenPart ((powPart b') ^ 2)))
           let Q_fr := Q_bad_a * Q_bad_c
           let rootsGa_free := (Q_good_a.map ι).roots.toFinset.filter (fun β ↦ Q_fr.eval₂ ι β ≠ 0)
           D' - 1 ≤ (rootsGa_free.filter fun β ↦
             h'.eval₂ ι (sqrtL β) ≠ 0 ∧ (W2 r_a d').eval₂ ι (sqrtL β) ≠ 0).card) := by
        dsimp only; rw [hQT2_a_eq, hQT2_c_eq]
        simpa only [isGoodA1, rootsGa_free, rootsGa, Q_fr, Q_bad_a, Q_bad_c, Q_good_a,
          g_a, g_c, Q_sqf_a, Q_sqf_c, Q_u_a, Q_u_c] using ha₁_g
      exact sum3_goodA1_inner_bound ha hAS hm_ge1 hQT2_a.1 hQT2_a.2.1 hQT2_c.1 hQT2_c.2.1
        hd'_mon hb'_mon hcop_ra hcop_rc hgad_mon hgad_sqf hgcb_mon hgcb_sqf
        hcross_a₁ hQu_a_ne' hQu_c_ne' hQT2_a.2.2.2.2.2 hQT2_c.2.2.2.2.2
        hD'_pos hD'_le_n hD'_lo hhR_n hsum_D' hKmax_le' ha₁_g'
    have hgood_card : ((Afin.filter isGoodA1).card : ℝ) ≤ q ^ D_v := by
      rw [← hAfin_card]; exact_mod_cast Finset.card_filter_le _ _
    calc |∑ a₁ ∈ Afin.filter isGoodA1, innerSum a₁|
        ≤ ∑ a₁ ∈ Afin.filter isGoodA1, |innerSum a₁| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a₁ ∈ Afin.filter isGoodA1, q * ((n : ℝ) + 1) * q ^ ((D_u : ℝ) - (1 / 20000000 : ℝ) * (n : ℝ)) :=
          Finset.sum_le_sum hper_a₁
      _ = ((Afin.filter isGoodA1).card : ℝ) * (q * ((n : ℝ) + 1) * q ^ ((D_u : ℝ) - (1 / 20000000 : ℝ) * (n : ℝ))) := by simp
      _ ≤ q ^ D_v * (q * ((n : ℝ) + 1) * q ^ ((D_u : ℝ) - (1 / 20000000 : ℝ) * (n : ℝ))) :=
          mul_le_mul_of_nonneg_right hgood_card (mul_nonneg (by positivity) (Real.rpow_nonneg hqpos.le _))
      _ = q * ((n : ℝ) + 1) * q ^ (((D_v + D_u : ℕ) : ℝ) - (1 / 20000000 : ℝ) * (n : ℝ)) := by
          rw [← Real.rpow_natCast q D_v]
          have h1 : q ^ (D_v : ℝ) * (q * ((n : ℝ) + 1) * q ^ ((D_u : ℝ) - (1 / 20000000 : ℝ) * (n : ℝ))) =
              q * ((n : ℝ) + 1) * (q ^ (D_v : ℝ) * q ^ ((D_u : ℝ) - (1 / 20000000 : ℝ) * (n : ℝ))) := by ring
          rw [h1, ← Real.rpow_add hqpos, Nat.cast_add]; congr 2; ring
  calc |∑ a₁ ∈ Afin, innerSum a₁|
      = |(∑ a₁ ∈ Afin.filter isGoodA1, innerSum a₁) + (∑ a₁ ∈ Afin.filter (fun a₁ ↦ ¬ isGoodA1 a₁), innerSum a₁)| := by
        rw [Finset.sum_filter_add_sum_filter_not]
    _ ≤ |∑ a₁ ∈ Afin.filter isGoodA1, innerSum a₁| + |∑ a₁ ∈ Afin.filter (fun a₁ ↦ ¬ isGoodA1 a₁), innerSum a₁| :=
        abs_add_le _ _
    _ ≤ q * ((n : ℝ) + 1) * q ^ (((D_v + D_u : ℕ) : ℝ) - (1 / 20000000 : ℝ) * (n : ℝ)) +
        q ^ h.natDegree * ((n : ℝ) + 1) * q ^ (((D_v + D_u : ℕ) : ℝ) - (1 / 20000000 : ℝ) * (n : ℝ)) :=
        add_le_add hAgood_le hAbad_le
    _ = (q ^ h.natDegree + q) * ((n : ℝ) + 1) * q ^ (((D_v + D_u : ℕ) : ℝ) - (1 / 20000000 : ℝ) * (n : ℝ)) := by ring

/-- Exact bijection rewriting a filtered sum over `sum3Quads` (for any predicate depending only
on `(b, d, oddPart (a /ₘ d))`) as a nested sum over `(b, d)`, `B`, `a₁`, `w`. -/
private lemma sum3_quads_filter_eq_nested_sum {F : Type*} [Field F] [Fintype F] [CharP F 2]
    {h : F[X]} (hh : h ≠ 0) {n d_b d_d : ℕ}
    (hh_deg : h.degree < (n : WithBot ℕ)) (hsum_lt : d_b + d_d < n)
    (P : F[X] → F[X] → F[X] → Prop) :
    let m := n - d_b - d_d
    let BD_cop := ((monicOfDegree_finite (F := F) d_b).toFinset ×ˢ
      (monicOfDegree_finite (F := F) d_d).toFinset).filter (fun bd ↦ IsCoprime bd.1 bd.2)
    (∑ q ∈ (sum3Quads_finite (F := F) h n d_b d_d).toFinset.filter
        (fun q ↦ P q.2.1 q.2.2.2 (oddPart (q.1 /ₘ q.2.2.2))),
        (moebius q.1 : ℝ) * (moebius q.2.2.1 : ℝ)) =
      ∑ bd ∈ BD_cop, ∑ B ∈ (Bset'_finite (F := F) m).toFinset.filter (fun B ↦ P bd.1 bd.2 B),
        ∑ a₁ ∈ (A1set'_finite (F := F) m).toFinset, ∑ w ∈ (Wset'_finite (F := F) m).toFinset,
          let a₀ := (h * polyInvMod bd.2 bd.1) %ₘ bd.2
          let c₀ := (a₀ * bd.1 + h) / bd.2
          let u := fibreRep' m B a₁ + fourPowComp w
          (moebius (a₀ + bd.2 * u) : ℝ) * (moebius (c₀ + bd.1 * u) : ℝ) := by
  dsimp only
  set m := n - d_b - d_d
  have hm_ge1 : 1 ≤ m := by omega
  set BD_cop := ((monicOfDegree_finite (F := F) d_b).toFinset ×ˢ
    (monicOfDegree_finite (F := F) d_d).toFinset).filter (fun bd ↦ IsCoprime bd.1 bd.2)
  set Qfin := (sum3Quads_finite (F := F) h n d_b d_d).toFinset
  set Bfin := (Bset'_finite (F := F) m).toFinset
  set Afin := (A1set'_finite (F := F) m).toFinset
  set Wfin := (Wset'_finite (F := F) m).toFinset
  let GoodIdx := (BD_cop.sigma fun bd ↦ Bfin.filter (fun B ↦ P bd.1 bd.2 B)).sigma
    fun _ ↦ Afin ×ˢ Wfin
  have hRHS_eq :
      (∑ bd ∈ BD_cop, ∑ B ∈ Bfin.filter (fun B ↦ P bd.1 bd.2 B),
        ∑ a₁ ∈ Afin, ∑ w ∈ Wfin,
          let a₀ := (h * polyInvMod bd.2 bd.1) %ₘ bd.2
          let c₀ := (a₀ * bd.1 + h) / bd.2
          let u := fibreRep' m B a₁ + fourPowComp w
          (moebius (a₀ + bd.2 * u) : ℝ) * (moebius (c₀ + bd.1 * u) : ℝ)) =
      ∑ x ∈ GoodIdx,
        let bd := x.1.1; let B := x.1.2; let a₁ := x.2.1; let w := x.2.2
        let a₀ := (h * polyInvMod bd.2 bd.1) %ₘ bd.2
        let c₀ := (a₀ * bd.1 + h) / bd.2
        let u := fibreRep' m B a₁ + fourPowComp w
        (moebius (a₀ + bd.2 * u) : ℝ) * (moebius (c₀ + bd.1 * u) : ℝ) := by
    simp only [GoodIdx, Finset.sum_sigma, Finset.sum_product]
  rw [hRHS_eq]
  symm
  refine Finset.sum_nbij
    (fun x ↦
      let bd := x.1.1; let B := x.1.2; let a₁ := x.2.1; let w := x.2.2
      let a₀ := (h * polyInvMod bd.2 bd.1) %ₘ bd.2
      let c₀ := (a₀ * bd.1 + h) / bd.2
      let u := fibreRep' m B a₁ + fourPowComp w
      (a₀ + bd.2 * u, bd.1, c₀ + bd.1 * u, bd.2))
    ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨⟨⟨b, d⟩, B⟩, ⟨a₁, w⟩⟩ hx
    simp only [GoodIdx, BD_cop, Bfin, Afin, Wfin, Finset.mem_sigma, Finset.mem_filter,
      Finset.mem_product, Set.Finite.mem_toFinset] at hx
    obtain ⟨⟨⟨⟨hb, hd⟩, hcop⟩, hB, hgood⟩, ha₁, hw⟩ := hx
    set data := mkSum3BDData hh hh_deg hsum_lt hb hd hcop
    set u := fibreRep' m B a₁ + fourPowComp w
    have hu_mem : u ∈ monicOfDegree F m := fibreRep'_add_fourPowComp_mem_monicOfDegree hm_ge1 hB ha₁ hw
    have hdu_mem : d * u ∈ monicOfDegree F (n - d_b) :=
      ⟨hd.1.mul hu_mem.1, by rw [Polynomial.natDegree_mul hd.1.ne_zero hu_mem.1.ne_zero, hd.2, hu_mem.2]; omega⟩
    have ha₀_lt_du : data.a₀.degree < (d * u).degree := by
      rw [Polynomial.degree_eq_natDegree hdu_mem.1.ne_zero, hdu_mem.2]
      exact lt_of_lt_of_le data.ha₀_lt (Nat.cast_le.mpr (by omega))
    have ha_mem : data.a₀ + d * u ∈ monicOfDegree F (n - d_b) :=
      ⟨hdu_mem.1.add_of_right ha₀_lt_du, by rw [Polynomial.natDegree_add_eq_right_of_degree_lt ha₀_lt_du, hdu_mem.2]⟩
    have hbu_mem : b * u ∈ monicOfDegree F (n - d_d) :=
      ⟨hb.1.mul hu_mem.1, by rw [Polynomial.natDegree_mul hb.1.ne_zero hu_mem.1.ne_zero, hb.2, hu_mem.2]; omega⟩
    have hc₀_lt_bu : data.c₀.degree < (b * u).degree := by
      rw [Polynomial.degree_eq_natDegree hbu_mem.1.ne_zero, hbu_mem.2]; exact data.hc₀_lt
    have hc_mem : data.c₀ + b * u ∈ monicOfDegree F (n - d_d) :=
      ⟨hbu_mem.1.add_of_right hc₀_lt_bu, by rw [Polynomial.natDegree_add_eq_right_of_degree_lt hc₀_lt_bu, hbu_mem.2]⟩
    have heq_p : (data.a₀ + d * u) * b + h = (data.c₀ + b * u) * d := by
      calc (data.a₀ + d * u) * b + h = (data.a₀ * b + h) + d * b * u := by ring
        _ = data.c₀ * d + d * b * u := by rw [data.hbase_eq]
        _ = (data.c₀ + b * u) * d := by ring
    have hdiv_u : (data.a₀ + d * u) /ₘ d = u := by
      rw [Polynomial.add_divByMonic, (Polynomial.divByMonic_eq_zero_iff hd.1).mpr
        (by rw [Polynomial.degree_eq_natDegree hd.1.ne_zero, hd.2]; exact data.ha₀_lt),
        zero_add, Polynomial.mul_divByMonic_cancel_left u hd.1]
    have hodd_u : oddPart ((data.a₀ + d * u) /ₘ d) = B := by
      have hodd4 : oddPart (fourPowComp w) = 0 := by
        ext j; rw [coeff_oddPart, coeff_fourPowComp_of_not_dvd _ (by omega), Polynomial.coeff_zero]
      rw [hdiv_u, oddPart_add, oddPart_fibreRep', hodd4, add_zero]
    simp only [Finset.mem_filter, Qfin, Set.Finite.mem_toFinset, ← data.ha₀_def, ← data.hc₀_def]
    exact ⟨⟨ha_mem, hb, hc_mem, hd, heq_p, hcop⟩, by rwa [hodd_u]⟩
  · rintro ⟨⟨⟨b₁, d₁⟩, B₁⟩, ⟨a₁, w₁⟩⟩ h₁ ⟨⟨⟨b₂, d₂⟩, B₂⟩, ⟨a₂, w₂⟩⟩ h₂ heq
    simp only [Finset.mem_coe, GoodIdx, BD_cop, Bfin, Afin, Wfin, Finset.mem_sigma, Finset.mem_filter,
      Finset.mem_product, Set.Finite.mem_toFinset] at h₁ h₂
    have hb_eq : b₁ = b₂ := congrArg (fun p ↦ p.2.1) heq
    have hd_eq : d₁ = d₂ := congrArg (fun p ↦ p.2.2.2) heq
    subst hb_eq hd_eq
    have ha_eq : ((h * polyInvMod d₁ b₁) %ₘ d₁) + d₁ * (fibreRep' m B₁ a₁ + fourPowComp w₁) =
        ((h * polyInvMod d₁ b₁) %ₘ d₁) + d₁ * (fibreRep' m B₂ a₂ + fourPowComp w₂) :=
      congrArg Prod.fst heq
    have hu_eq : fibreRep' m B₁ a₁ + fourPowComp w₁ = fibreRep' m B₂ a₂ + fourPowComp w₂ :=
      mul_left_cancel₀ h₁.1.1.1.2.1.ne_zero (add_left_cancel ha_eq)
    have htr : (B₁, a₁, w₁) = (B₂, a₂, w₂) :=
      fibreRep'_add_fourPowComp_injective m (a₁ := (B₁, a₁, w₁)) (a₂ := (B₂, a₂, w₂)) hu_eq
    have hB_eq : B₁ = B₂ := congrArg Prod.fst htr
    have ha1_eq : a₁ = a₂ := congrArg (fun p ↦ p.2.1) htr
    have hw_eq : w₁ = w₂ := congrArg (fun p ↦ p.2.2) htr
    subst hB_eq ha1_eq hw_eq; rfl
  · rintro ⟨a_p, b, c_p, d⟩ hq
    simp only [Finset.mem_coe, Finset.mem_filter, Qfin, Set.Finite.mem_toFinset] at hq
    obtain ⟨⟨ha_m, hb_m, hc_m, hd_m, heq_p, hcop⟩, hgood⟩ := hq
    set data := mkSum3BDData hh hh_deg hsum_lt hb_m hd_m hcop
    set u := a_p /ₘ d
    have ha_rem : a_p %ₘ d = data.a₀ := by
      have hd_dvd : d ∣ a_p - data.a₀ := by
        have hd_mul : d ∣ (a_p - data.a₀) * b := by
          refine ⟨c_p - data.c₀, ?_⟩; linear_combination heq_p - data.hbase_eq
        exact hcop.symm.dvd_of_dvd_mul_right hd_mul
      have hdeg : (a_p %ₘ d - data.a₀).degree < d.degree := by
        refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt (Polynomial.degree_modByMonic_lt _ hd_m.1) ?_)
        rw [Polynomial.degree_eq_natDegree hd_m.1.ne_zero, hd_m.2]; exact data.ha₀_lt
      have hdvd_r : d ∣ a_p %ₘ d - data.a₀ := by
        have hdiv := Polynomial.modByMonic_add_div a_p d
        have heq : a_p %ₘ d - data.a₀ = (a_p - data.a₀) - d * u := by linear_combination hdiv
        rw [heq]; exact dvd_sub hd_dvd (dvd_mul_right d u)
      exact sub_eq_zero.mp (Polynomial.eq_zero_of_dvd_of_degree_lt hdvd_r hdeg)
    have ha_eq : a_p = data.a₀ + d * u := by rw [← ha_rem, Polynomial.modByMonic_add_div a_p d]
    have hc_eq : c_p = data.c₀ + b * u := by
      apply mul_right_cancel₀ hd_m.1.ne_zero
      calc c_p * d = a_p * b + h := heq_p.symm
        _ = (data.a₀ * b + h) + d * b * u := by rw [ha_eq]; ring
        _ = data.c₀ * d + d * b * u := by rw [data.hbase_eq]
        _ = (data.c₀ + b * u) * d := by ring
    have hu_mem : u ∈ monicOfDegree F m := by
      refine ⟨?_, by rw [Polynomial.natDegree_divByMonic a_p hd_m.1, ha_m.2, hd_m.2]⟩
      have hrem_lt : data.a₀.degree < a_p.degree := by
        rw [Polynomial.degree_eq_natDegree ha_m.1.ne_zero, ha_m.2]
        exact lt_of_lt_of_le data.ha₀_lt (Nat.cast_le.mpr (by omega))
      have hdu_mon : (d * u).Monic := by
        have h1 : d * u = a_p - data.a₀ := eq_sub_of_add_eq' ha_eq.symm
        rw [h1]; exact ha_m.1.sub_of_left hrem_lt
      have hlc := Polynomial.leadingCoeff_mul d u
      rw [hd_m.1.leadingCoeff, one_mul] at hlc
      exact hlc.symm.trans hdu_mon.leadingCoeff
    have hex_tri : ∃ B ∈ Bset' F m, ∃ a₁ ∈ A1set' F m, ∃ w ∈ Wset' F m,
        u = fibreRep' m B a₁ + fourPowComp w := by
      let Φ : F[X] × F[X] × F[X] → F[X] := fun p ↦ fibreRep' m p.1 p.2.1 + fourPowComp p.2.2
      have himg : (Bfin ×ˢ (Afin ×ˢ Wfin)).image Φ = (monicOfDegree_finite (F := F) m).toFinset := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro f hf
          obtain ⟨⟨B, a₁, w⟩, hp, rfl⟩ := Finset.mem_image.mp hf
          simp only [Finset.mem_product, Bfin, Afin, Wfin, Set.Finite.mem_toFinset] at hp
          exact (monicOfDegree_finite _).mem_toFinset.mpr
            (fibreRep'_add_fourPowComp_mem_monicOfDegree hm_ge1 hp.1 hp.2.1 hp.2.2)
        · rw [Finset.card_image_of_injective _ (fibreRep'_add_fourPowComp_injective m),
            Finset.card_product, Finset.card_product,
            ← Set.ncard_coe_finset Bfin, Set.Finite.coe_toFinset,
            ← Set.ncard_coe_finset Afin, Set.Finite.coe_toFinset,
            ← Set.ncard_coe_finset Wfin, Set.Finite.coe_toFinset,
            ← Set.ncard_coe_finset (monicOfDegree_finite m).toFinset, Set.Finite.coe_toFinset,
            ncard_monicOfDegree, ← mul_assoc, ncard_Bset'_mul_A1set'_mul_Wset' hm_ge1]
      have hu_in : u ∈ (Bfin ×ˢ (Afin ×ˢ Wfin)).image Φ :=
        himg.symm ▸ (monicOfDegree_finite _).mem_toFinset.mpr hu_mem
      obtain ⟨⟨B, a₁, w⟩, hp, hpeq⟩ := Finset.mem_image.mp hu_in
      simp only [Finset.mem_product, Bfin, Afin, Wfin, Set.Finite.mem_toFinset] at hp
      exact ⟨B, hp.1, a₁, hp.2.1, w, hp.2.2, hpeq.symm⟩
    obtain ⟨B, hB, a₁, ha₁, w, hw, hu_eq⟩ := hex_tri
    have hB_eq : B = oddPart u := by
      have hodd4 : oddPart (fourPowComp w) = 0 := by
        ext j; rw [coeff_oddPart, coeff_fourPowComp_of_not_dvd _ (by omega), Polynomial.coeff_zero]
      rw [hu_eq, oddPart_add, oddPart_fibreRep', hodd4, add_zero]
    refine ⟨⟨⟨(b, d), B⟩, (a₁, w)⟩, ?_, ?_⟩
    · simp only [Finset.mem_coe, GoodIdx, BD_cop, Bfin, Afin, Wfin, Finset.mem_sigma,
        Finset.mem_filter, Finset.mem_product, Set.Finite.mem_toFinset]
      exact ⟨⟨⟨⟨hb_m, hd_m⟩, hcop⟩, hB, hB_eq ▸ hgood⟩, ha₁, hw⟩
    · dsimp only
      rw [← data.ha₀_def, ← data.hc₀_def, ← hu_eq, ← ha_eq, ← hc_eq]

/-- **Complete Region 4C (`sum3Quads`) Bound** with uniform exponent saving `δ₃ = 1 / 20000000`:
for `19 ≤ a`, `hAS : VandermondeASBound a`, and nonzero `h`, there exists `C_h > 0` (independent of
`n, d_b, d_d`) such that for every `n ≥ max 100000000 (10000 * h.natDegree + 10000)` with `h.degree < n`,
`d_b ≤ d_d`, `d_d ≤ (55 / 100) * n`, `d_b + d_d ≤ (969 / 1000) * n`,
`|∑ q ∈ sum3Quads F h n d_b d_d, μ(q.1) μ(q.2.2.1)| ≤ C_h * (n + 1) ^ 5 * q ^ ((1 - 1 / 20000000) * n)`. -/
private lemma sum3_quads_bound {a : ℕ} (ha : 19 ≤ a) (hAS : VandermondeASBound a)
    {h : (GaloisField 2 a)[X]} (hh : h ≠ 0) :
    let F := GaloisField 2 a
    let : Fintype F := Fintype.ofFinite F
    let q : ℝ := ((2 ^ a : ℕ) : ℝ)
    ∃ C_h > (0 : ℝ),
      ∀ n d_b d_d : ℕ,
        h.degree < (n : WithBot ℕ) →
        max 100000000 (10000 * h.natDegree + 10000) ≤ n →
        d_b ≤ d_d →
        (d_d : ℝ) ≤ (55 / 100 : ℝ) * (n : ℝ) →
        (d_b : ℝ) + (d_d : ℝ) ≤ (969 / 1000 : ℝ) * (n : ℝ) →
          |(∑ q ∈ (sum3Quads_finite (F := F) h n d_b d_d).toFinset,
              (moebius q.1 : ℝ) * (moebius q.2.2.1 : ℝ))| ≤
            C_h * ((n : ℝ) + 1) ^ 5 * q ^ ((1 - 1 / 20000000 : ℝ) * (n : ℝ)) := by
  dsimp only
  let F := GaloisField 2 a
  let : Fintype F := Fintype.ofFinite F
  have ha0 : a ≠ 0 := by omega
  have hcard : Nat.card F = 2 ^ a := GaloisField.card 2 a ha0
  have hcardF : Fintype.card F = 2 ^ a := by rw [← Nat.card_eq_fintype_card, hcard]
  have hq4 : 4 ≤ Fintype.card F := by
    rw [hcardF]; exact le_trans (by decide : 4 ≤ 2 ^ 19) (Nat.pow_le_pow_right (by decide) ha)
  set q : ℝ := ((2 ^ a : ℕ) : ℝ)
  have hqpos : (0 : ℝ) < q := by simp only [q]; positivity
  have hq1 : (1 : ℝ) ≤ q := by simp only [q]; exact_mod_cast (Nat.one_le_pow a 2 (by decide))
  have hAS_max2 : ASVandermondeBoundMax2 F a := asVandermondeBoundMax2_of_vandermondeASBound ha0 hAS
  obtain ⟨C_L1, hCL1_pos, hL1⟩ := sum3_large_prime_exceptional_uniform hcardF ha hAS_max2 hh
  set C_h : ℝ := C_L1 + 20 * q ^ h.natDegree + 20 * q + 20
  refine ⟨C_h, by positivity, fun n d_b d_d hh_deg hn_large hbd hdd hsumR ↦ ?_⟩
  have hn_big : 100000000 ≤ n := le_trans (le_max_left _ _) hn_large
  have hn_h : 10000 * h.natDegree + 10000 ≤ n := le_trans (le_max_right _ _) hn_large
  have hhR_n : 10000 * (h.natDegree : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 10000 * h.natDegree ≤ n)
  have hsum_nat : 1000 * (d_b + d_d) ≤ 969 * n := by
    have : (1000 * (d_b + d_d) : ℝ) ≤ (969 * n : ℝ) := by linarith only [hsumR]
    exact_mod_cast this
  have hsum_lt : d_b + d_d < n := by omega
  set m := n - d_b - d_d
  have hm_lo : 31 * n ≤ 1000 * m := by omega
  have hm_ge1 : 1 ≤ m := by omega
  set r_cut := m / 40000
  have hrc_ge4 : 4 ≤ r_cut := by omega
  -- Define the good triple predicate on `(b, d, B)`!
  let isGoodTriple (b d B : F[X]) : Prop :=
    let a₀ := (h * polyInvMod d b) %ₘ d
    let c₀ := (a₀ * b + h) / d
    (powPart d).natDegree < r_cut ∧
    (powPart b).natDegree < r_cut / 4 ∧
    B ≠ 0 ∧ m / 2 - r_cut ≤ B.natDegree ∧
    ((powPart (wronskianSqrt d (a₀ + d * fibreRep' m B 0))).natDegree : ℝ) < (1 / 500 : ℝ) * ((m : ℝ) / 4) ∧
    (powPart (wronskianSqrt b (c₀ + b * fibreRep' m B 0))).natDegree < r_cut
  -- Biject `sum3Quads F h n d_b d_d` onto `((BD_cop).sigma fun _ ↦ (monicOfDegree_finite m).toFinset)`!
  set BD_cop := ((monicOfDegree_finite (F := F) d_b).toFinset ×ˢ
    (monicOfDegree_finite (F := F) d_d).toFinset).filter (fun bd ↦ IsCoprime bd.1 bd.2)
  set Qfin := (sum3Quads_finite (F := F) h n d_b d_d).toFinset
  let isGoodQ (q : F[X] × F[X] × F[X] × F[X]) : Prop :=
    isGoodTriple q.2.1 q.2.2.2 (oddPart (q.1 /ₘ q.2.2.2))
  -- Split `Qfin` into `Qfin.filter isGoodQ` and `Qfin.filter (¬ isGoodQ)`!
  have hsplit :
      |∑ q ∈ Qfin, (moebius q.1 : ℝ) * (moebius q.2.2.1 : ℝ)| ≤
      |∑ q ∈ Qfin.filter isGoodQ, (moebius q.1 : ℝ) * (moebius q.2.2.1 : ℝ)| +
      ((Qfin.filter (fun q ↦ ¬ isGoodQ q)).card : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Qfin isGoodQ]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    calc |∑ q ∈ Qfin.filter (fun q ↦ ¬ isGoodQ q), (moebius q.1 : ℝ) * (moebius q.2.2.1 : ℝ)|
        ≤ ∑ q ∈ Qfin.filter (fun q ↦ ¬ isGoodQ q), |(moebius q.1 : ℝ) * (moebius q.2.2.1 : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _q ∈ Qfin.filter (fun q ↦ ¬ isGoodQ q), (1 : ℝ) := Finset.sum_le_sum fun q _ ↦ by
          rw [abs_mul]
          exact (mul_le_mul (abs_moebius_le_one _) (abs_moebius_le_one _) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
      _ = ((Qfin.filter (fun q ↦ ¬ isGoodQ q)).card : ℝ) := by simp
  -- 1. Bound the exceptional quadruples `Qfin.filter (¬ isGoodQ)` by `E_Q1 ∪ E_d ∪ E_b ∪ E_Q2 ∪ E_even_B`!
  have hExc_le : ((Qfin.filter (fun q ↦ ¬ isGoodQ q)).card : ℝ) ≤
      (C_L1 + 10 * q ^ h.natDegree + 9) * ((n : ℝ) + 1) ^ 5 * q ^ ((1 - 1 / 20000000 : ℝ) * (n : ℝ)) := by
    let E_d := {q ∈ sum3Quads F h n d_b d_d | r_cut ≤ (powPart q.2.2.2).natDegree}
    let E_b := {q ∈ sum3Quads F h n d_b d_d | r_cut / 4 ≤ (powPart q.2.1).natDegree}
    let E_Q1 := {q ∈ sum3Quads F h n d_b d_d |
      (1 / 500 : ℝ) * ((m : ℝ) / 4) ≤ ((powPart (wronskianSqrt q.2.2.2 q.1)).natDegree : ℝ)}
    let E_Q2 := {q ∈ sum3Quads F h n d_b d_d |
      (powPart q.2.1).natDegree < r_cut / 4 ∧ r_cut ≤ (powPart (wronskianSqrt q.2.1 q.2.2.1)).natDegree}
    let E_even := {q ∈ sum3Quads F h n d_b d_d |
      Even m ∧ (oddPart (q.1 /ₘ q.2.2.2)).degree < (((m / 2 - r_cut : ℕ) : WithBot ℕ))}
    have hcov : ((Qfin.filter (fun q ↦ ¬ isGoodQ q) : Finset _) : Set _) ⊆
        E_d ∪ E_b ∪ E_Q1 ∪ E_Q2 ∪ E_even := by
      rintro ⟨a_p, b, c_p, d⟩ hmem
      simp only [Finset.mem_coe, Finset.mem_filter, Qfin, Set.Finite.mem_toFinset] at hmem
      obtain ⟨hqm, hnot⟩ := hmem
      have ⟨ha_m, hb_m, hc_m, hd_m, heq_p, hcop_bd⟩ := hqm
      by_cases hd_bad : r_cut ≤ (powPart d).natDegree
      · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hqm, hd_bad⟩)))
      have hd_ok : (powPart d).natDegree < r_cut := Nat.lt_of_not_ge hd_bad
      by_cases hb_bad : r_cut / 4 ≤ (powPart b).natDegree
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hqm, hb_bad⟩)))
      have hb_ok : (powPart b).natDegree < r_cut / 4 := Nat.lt_of_not_ge hb_bad
      -- Express `a_p, c_p` via `u = a_p /ₘ d ∈ monicOfDegree F m`!
      set data := mkSum3BDData hh hh_deg hsum_lt hb_m hd_m hcop_bd
      set u := a_p /ₘ d
      have ha_rem : a_p %ₘ d = data.a₀ := by
        have hd_dvd : d ∣ a_p - data.a₀ := by
          have hd_mul : d ∣ (a_p - data.a₀) * b := by
            refine ⟨c_p - data.c₀, ?_⟩; linear_combination heq_p - data.hbase_eq
          exact hcop_bd.symm.dvd_of_dvd_mul_right hd_mul
        have hdeg : (a_p %ₘ d - data.a₀).degree < d.degree := by
          refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt (Polynomial.degree_modByMonic_lt _ hd_m.1) ?_)
          rw [Polynomial.degree_eq_natDegree hd_m.1.ne_zero, hd_m.2]; exact data.ha₀_lt
        have hdvd_r : d ∣ a_p %ₘ d - data.a₀ := by
          have hdiv := Polynomial.modByMonic_add_div a_p d
          have heq : a_p %ₘ d - data.a₀ = (a_p - data.a₀) - d * u := by linear_combination hdiv
          rw [heq]; exact dvd_sub hd_dvd (dvd_mul_right d u)
        exact sub_eq_zero.mp (Polynomial.eq_zero_of_dvd_of_degree_lt hdvd_r hdeg)
      have ha_eq : a_p = data.a₀ + d * u := by rw [← ha_rem, Polynomial.modByMonic_add_div a_p d]
      have hc_eq : c_p = data.c₀ + b * u := by
        apply mul_right_cancel₀ hd_m.1.ne_zero
        calc c_p * d = a_p * b + h := heq_p.symm
          _ = (data.a₀ * b + h) + d * b * u := by rw [ha_eq]; ring
          _ = data.c₀ * d + d * b * u := by rw [data.hbase_eq]
          _ = (data.c₀ + b * u) * d := by ring
      have hu_mem : u ∈ monicOfDegree F m := by
        refine ⟨?_, by rw [Polynomial.natDegree_divByMonic a_p hd_m.1, ha_m.2, hd_m.2]⟩
        have hrem_lt : data.a₀.degree < a_p.degree := by
          rw [Polynomial.degree_eq_natDegree ha_m.1.ne_zero, ha_m.2]
          exact lt_of_lt_of_le data.ha₀_lt (Nat.cast_le.mpr (by omega))
        have hdu_mon : (d * u).Monic := by
          have h1 : d * u = a_p - data.a₀ := eq_sub_of_add_eq' ha_eq.symm
          rw [h1]; exact ha_m.1.sub_of_left hrem_lt
        have hlc := Polynomial.leadingCoeff_mul d u
        rw [hd_m.1.leadingCoeff, one_mul] at hlc
        exact hlc.symm.trans hdu_mon.leadingCoeff
      set B := oddPart u
      have hB_ok_or_even : (B ≠ 0 ∧ m / 2 - r_cut ≤ B.natDegree) ∨
          (Even m ∧ B.degree < (((m / 2 - r_cut : ℕ) : WithBot ℕ))) := by
        by_cases hB0 : B = 0
        · right
          by_cases he : Even m
          · exact ⟨he, by rw [hB0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _⟩
          · exfalso
            -- For odd `m`, `u.coeff m = 1` so `B.coeff (m / 2) = 1 ≠ 0`!
            have hodd := Nat.not_even_iff_odd.mp he
            rcases hodd with ⟨k, hk⟩
            have h1 : B.coeff k = 1 := by
              rw [show B = oddPart u from rfl, coeff_oddPart, show 2 * k + 1 = m by omega, ← hu_mem.2]
              exact hu_mem.1.leadingCoeff
            rw [hB0, Polynomial.coeff_zero] at h1; exact zero_ne_one h1
        · by_cases hge : m / 2 - r_cut ≤ B.natDegree
          · exact Or.inl ⟨hB0, hge⟩
          · right
            have hlt : B.natDegree < m / 2 - r_cut := Nat.lt_of_not_ge hge
            by_cases he : Even m
            · exact ⟨he, by rw [Polynomial.degree_eq_natDegree hB0]; exact_mod_cast hlt⟩
            · exfalso
              rcases Nat.not_even_iff_odd.mp he with ⟨k, hk⟩
              have h1 : B.coeff k = 1 := by
                rw [show B = oddPart u from rfl, coeff_oddPart, show 2 * k + 1 = m by omega, ← hu_mem.2]
                exact hu_mem.1.leadingCoeff
              have hle : k ≤ B.natDegree := Polynomial.le_natDegree_of_ne_zero (h1 ▸ one_ne_zero)
              omega
      rcases hB_ok_or_even with ⟨hB_ne, hB_ge⟩ | hEv
      swap
      · exact Or.inr ⟨hqm, hEv⟩
      -- Show `wronskianSqrt d a_p = wronskianSqrt d (data.a₀ + d * fibreRep' m B 0)` and same for `(b, c_p)`!
      have hW1_eq : wronskianSqrt d a_p = wronskianSqrt d (data.a₀ + d * fibreRep' m B 0) := by
        apply poly_sq_injective
        have hd1 : Polynomial.derivative (d ^ 2 * u) = d ^ 2 * Polynomial.derivative u := by
          rw [Polynomial.derivative_mul, derivative_sq_eq_zero, zero_mul, zero_add]
        have hd2 : Polynomial.derivative (d ^ 2 * fibreRep' m B 0) = d ^ 2 * Polynomial.derivative (fibreRep' m B 0) := by
          rw [Polynomial.derivative_mul, derivative_sq_eq_zero, zero_mul, zero_add]
        rw [wronskianSqrt_sq, wronskianSqrt_sq, wronskian_eq_derivative_mul, wronskian_eq_derivative_mul,
          ha_eq, mul_add, mul_add, map_add, map_add, show d * (d * u) = d ^ 2 * u by ring,
          show d * (d * fibreRep' m B 0) = d ^ 2 * fibreRep' m B 0 by ring, hd1, hd2,
          derivative_eq_oddPart_comp_sq u, derivative_eq_oddPart_comp_sq (fibreRep' m B 0), oddPart_fibreRep']
      have hW2_eq : wronskianSqrt b c_p = wronskianSqrt b (data.c₀ + b * fibreRep' m B 0) := by
        apply poly_sq_injective
        have hb1 : Polynomial.derivative (b ^ 2 * u) = b ^ 2 * Polynomial.derivative u := by
          rw [Polynomial.derivative_mul, derivative_sq_eq_zero, zero_mul, zero_add]
        have hb2 : Polynomial.derivative (b ^ 2 * fibreRep' m B 0) = b ^ 2 * Polynomial.derivative (fibreRep' m B 0) := by
          rw [Polynomial.derivative_mul, derivative_sq_eq_zero, zero_mul, zero_add]
        rw [wronskianSqrt_sq, wronskianSqrt_sq, wronskian_eq_derivative_mul, wronskian_eq_derivative_mul,
          hc_eq, mul_add, mul_add, map_add, map_add, show b * (b * u) = b ^ 2 * u by ring,
          show b * (b * fibreRep' m B 0) = b ^ 2 * fibreRep' m B 0 by ring, hb1, hb2,
          derivative_eq_oddPart_comp_sq u, derivative_eq_oddPart_comp_sq (fibreRep' m B 0), oddPart_fibreRep']
      by_cases hQ1_bad : (1 / 500 : ℝ) * ((m : ℝ) / 4) ≤ ((powPart (wronskianSqrt d a_p)).natDegree : ℝ)
      · exact Or.inl (Or.inl (Or.inr ⟨hqm, hQ1_bad⟩))
      · have hQ1_ok : ((powPart (wronskianSqrt d (data.a₀ + d * fibreRep' m B 0))).natDegree : ℝ) <
            (1 / 500 : ℝ) * ((m : ℝ) / 4) := by
          rw [← hW1_eq]; exact lt_of_not_ge hQ1_bad
        by_cases hQ2_bad : r_cut ≤ (powPart (wronskianSqrt b c_p)).natDegree
        · exact Or.inl (Or.inr ⟨hqm, hb_ok, hQ2_bad⟩)
        · exfalso
          have hQ2_ok : (powPart (wronskianSqrt b (data.c₀ + b * fibreRep' m B 0))).natDegree < r_cut := by
            rw [← hW2_eq]; exact Nat.lt_of_not_ge hQ2_bad
          exact hnot ⟨hd_ok, hb_ok, hB_ne, hB_ge, by simpa [data.ha₀_def] using hQ1_ok,
            by simpa [data.ha₀_def, data.hc₀_def] using hQ2_ok⟩
    have hfin_u : (E_d ∪ E_b ∪ E_Q1 ∪ E_Q2 ∪ E_even).Finite :=
      ((((sum3Quads_finite h n d_b d_d).subset fun _ hx ↦ hx.1).union
        ((sum3Quads_finite h n d_b d_d).subset fun _ hx ↦ hx.1)).union
        ((sum3Quads_finite h n d_b d_d).subset fun _ hx ↦ hx.1)).union
        ((sum3Quads_finite h n d_b d_d).subset fun _ hx ↦ hx.1) |>.union
        ((sum3Quads_finite h n d_b d_d).subset fun _ hx ↦ hx.1)
    have hcard_le : ((Qfin.filter (fun q ↦ ¬ isGoodQ q)).card : ℝ) ≤
        (Set.ncard E_d : ℝ) + (Set.ncard E_b : ℝ) + (Set.ncard E_Q1 : ℝ) +
        (Set.ncard E_Q2 : ℝ) + (Set.ncard E_even : ℝ) := by
      have h1 : (Qfin.filter (fun q ↦ ¬ isGoodQ q)).card ≤
          Set.ncard E_d + Set.ncard E_b + Set.ncard E_Q1 + Set.ncard E_Q2 + Set.ncard E_even := by
        rw [← Set.ncard_coe_finset]
        calc Set.ncard ((Qfin.filter (fun q ↦ ¬ isGoodQ q) : Finset _) : Set _)
            ≤ Set.ncard (E_d ∪ E_b ∪ E_Q1 ∪ E_Q2 ∪ E_even) := Set.ncard_le_ncard hcov hfin_u
          _ ≤ Set.ncard (E_d ∪ E_b ∪ E_Q1 ∪ E_Q2) + Set.ncard E_even := Set.ncard_union_le _ _
          _ ≤ Set.ncard (E_d ∪ E_b ∪ E_Q1) + Set.ncard E_Q2 + Set.ncard E_even := by
              have := Set.ncard_union_le (E_d ∪ E_b ∪ E_Q1) E_Q2; omega
          _ ≤ Set.ncard (E_d ∪ E_b) + Set.ncard E_Q1 + Set.ncard E_Q2 + Set.ncard E_even := by
              have := Set.ncard_union_le (E_d ∪ E_b) E_Q1; omega
          _ ≤ Set.ncard E_d + Set.ncard E_b + Set.ncard E_Q1 + Set.ncard E_Q2 + Set.ncard E_even := by
              have := Set.ncard_union_le E_d E_b; omega
      exact_mod_cast h1
    have hq_exp : q ^ ((1 - 1 / 20000000 : ℝ) * (n : ℝ)) ≥ 0 := Real.rpow_nonneg hqpos.le _
    have hpoly5 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 5 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hrc_lo : (1 / 10000000 : ℝ) * (n : ℝ) ≤ ((r_cut / 4 : ℕ) : ℝ) := by
      have : n ≤ 10000000 * (r_cut / 4) := by omega
      have hR : (n : ℝ) ≤ 10000000 * ((r_cut / 4 : ℕ) : ℝ) := by exact_mod_cast this
      linarith only [hR]
    have hrc_ge_4 : 4 * ((r_cut / 4 : ℕ) : ℝ) ≤ (r_cut : ℝ) := by exact_mod_cast Nat.mul_div_le r_cut 4
    have hEd : (Set.ncard E_d : ℝ) ≤ 4 * q ^ ((1 - 1 / 20000000 : ℝ) * (n : ℝ)) := by
      have h1 := ncard_sum3_powPart_d_ge_le (F := F) (h := h) hq4 hsum_lt.le r_cut
      rw [show (Fintype.card F : ℝ) = q by simp [hcardF, q]] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 (by linarith only [hrc_lo, hrc_ge_4])) (by norm_num))
    have hEb : (Set.ncard E_b : ℝ) ≤ 4 * q ^ ((1 - 1 / 20000000 : ℝ) * (n : ℝ)) := by
      have h1 := ncard_sum3_powPart_b_ge_le (F := F) (h := h) hq4 hsum_lt.le (r_cut / 4)
      rw [show (Fintype.card F : ℝ) = q by simp [hcardF, q]] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 (by linarith only [hrc_lo])) (by norm_num))
    have hEQ1 : (Set.ncard E_Q1 : ℝ) ≤ C_L1 * ((n : ℝ) + 1) ^ 5 * q ^ ((1 - 1 / 20000000 : ℝ) * (n : ℝ)) := by
      have h1 := hL1 n d_b d_d hbd hdd hsumR
      rw [show (Fintype.card F : ℝ) = q by simp [hcardF, q]] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1
        (by linarith [Nat.cast_nonneg (α := ℝ) n])) (by positivity))
    have hEQ2 : (Set.ncard E_Q2 : ℝ) ≤ 10 * q ^ h.natDegree * q ^ ((1 - 1 / 20000000 : ℝ) * (n : ℝ)) := by
      have h1 := ncard_sum3_powPart_Q2_ge_le ha hh (n := n) hbd hsum_lt.le hrc_ge4
      exact h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1
        (by linarith only [hrc_lo, hrc_ge_4])) (by positivity))
    have hEev : (Set.ncard E_even : ℝ) ≤ q ^ ((1 - 1 / 20000000 : ℝ) * (n : ℝ)) := by
      by_cases he : Even m
      · have hsub : E_even ⊆ {q ∈ sum3Quads F h n d_b d_d |
            (oddPart (q.1 /ₘ q.2.2.2)).degree < (((m / 2 - r_cut : ℕ) : WithBot ℕ))} :=
          fun _ hx ↦ ⟨hx.1, hx.2.2⟩
        have h1 : Set.ncard E_even ≤ (2 ^ a) ^ (n - r_cut) := by
          have h2 := ncard_sum3_even_B_small_le (F := F) (h := h) hsum_lt he (by omega : r_cut ≤ m / 2)
          rw [hcard] at h2
          exact (Set.ncard_le_ncard hsub ((sum3Quads_finite h n d_b d_d).subset fun _ hx ↦ hx.1)).trans h2
        have h1R : (Set.ncard E_even : ℝ) ≤ q ^ ((n - r_cut : ℕ) : ℝ) := by
          rw [Real.rpow_natCast]; simp only [q]; exact_mod_cast h1
        refine h1R.trans (Real.rpow_le_rpow_of_exponent_le hq1 ?_)
        rw [Nat.cast_sub (by omega : r_cut ≤ n)]; linarith only [hrc_lo, hrc_ge_4]
      · have hemp : E_even = ∅ := by ext x; simp [E_even, he]
        rw [hemp, Set.ncard_empty, Nat.cast_zero]; exact hq_exp
    have hsum_all : (Set.ncard E_d : ℝ) + (Set.ncard E_b : ℝ) + (Set.ncard E_Q1 : ℝ) +
        (Set.ncard E_Q2 : ℝ) + (Set.ncard E_even : ℝ) ≤
        (C_L1 * ((n : ℝ) + 1) ^ 5 + (10 * q ^ h.natDegree + 9)) * q ^ ((1 - 1 / 20000000 : ℝ) * (n : ℝ)) := by
      linarith only [hEd, hEb, hEQ1, hEQ2, hEev]
    calc ((Qfin.filter (fun q ↦ ¬ isGoodQ q)).card : ℝ)
        ≤ (C_L1 * ((n : ℝ) + 1) ^ 5 + (10 * q ^ h.natDegree + 9)) * q ^ ((1 - 1 / 20000000 : ℝ) * (n : ℝ)) :=
          hcard_le.trans hsum_all
      _ ≤ (C_L1 + 10 * q ^ h.natDegree + 9) * ((n : ℝ) + 1) ^ 5 * q ^ ((1 - 1 / 20000000 : ℝ) * (n : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ hq_exp
          have h1 : (10 * q ^ h.natDegree + 9) * 1 ≤ (10 * q ^ h.natDegree + 9) * ((n : ℝ) + 1) ^ 5 :=
            mul_le_mul_of_nonneg_left hpoly5 (by positivity)
          linarith only [h1]
  -- 2. Bound the good sum `Qfin.filter isGoodQ` via `(b, d) ∈ BD_cop` and good `B ∈ Bfin` using `sum3_fixed_bd_B_bound`!
  have hGood_le : |∑ q ∈ Qfin.filter isGoodQ, (moebius q.1 : ℝ) * (moebius q.2.2.1 : ℝ)| ≤
      (q ^ h.natDegree + q) * ((n : ℝ) + 1) * q ^ ((1 - 1 / 20000000 : ℝ) * (n : ℝ)) := by
    set Bfin := (Bset'_finite (F := F) m).toFinset
    set Afin := (A1set'_finite (F := F) m).toFinset
    set Wfin := (Wset'_finite (F := F) m).toFinset
    have hnest := sum3_quads_filter_eq_nested_sum (F := F) hh hh_deg hsum_lt isGoodTriple
    dsimp only at hnest
    have hsum_eq : (∑ q ∈ Qfin.filter isGoodQ, (moebius q.1 : ℝ) * (moebius q.2.2.1 : ℝ)) =
        ∑ bd ∈ BD_cop, ∑ B ∈ Bfin.filter (fun B ↦ isGoodTriple bd.1 bd.2 B),
          ∑ a₁ ∈ Afin, ∑ w ∈ Wfin,
            let a₀ := (h * polyInvMod bd.2 bd.1) %ₘ bd.2
            let c₀ := (a₀ * bd.1 + h) / bd.2
            let u := fibreRep' m B a₁ + fourPowComp w
            (moebius (a₀ + bd.2 * u) : ℝ) * (moebius (c₀ + bd.1 * u) : ℝ) := by
      convert hnest
    rw [hsum_eq]
    have hBD_card : (BD_cop.card : ℝ) ≤ q ^ (d_b + d_d) := by
      have h1 : BD_cop.card ≤ ((monicOfDegree_finite (F := F) d_b).toFinset ×ˢ
          (monicOfDegree_finite (F := F) d_d).toFinset).card := Finset.card_filter_le _ _
      have h2 : ((monicOfDegree_finite (F := F) d_b).toFinset ×ˢ
          (monicOfDegree_finite (F := F) d_d).toFinset).card = (2 ^ a) ^ (d_b + d_d) := by
        rw [Finset.card_product,
          ← Set.ncard_coe_finset (monicOfDegree_finite (F := F) d_b).toFinset, Set.Finite.coe_toFinset, ncard_monicOfDegree,
          ← Set.ncard_coe_finset (monicOfDegree_finite (F := F) d_d).toFinset, Set.Finite.coe_toFinset, ncard_monicOfDegree,
          hcard, ← pow_add]
      have h1R : (BD_cop.card : ℝ) ≤ (((2 ^ a) ^ (d_b + d_d) : ℕ) : ℝ) := by exact_mod_cast (h1.trans_eq h2)
      simpa only [q, Nat.cast_pow] using h1R
    set K_u := if Even m then m / 2 else (m - 1) / 2
    have hB_card : (Bfin.card : ℝ) = q ^ K_u := by
      have h1 : Bfin.card = (2 ^ a) ^ K_u := by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_Bset', hcard]
      rw [h1]; simp only [q, Nat.cast_pow]
    have hKu_sum : d_b + d_d + K_u + ((m + 1) / 4 + (m + 3) / 4) = n := by
      rcases Nat.even_or_odd' m with ⟨k, hk | hk⟩
      · simp only [K_u, show Even m from ⟨k, by omega⟩, ↓reduceIte]; omega
      · simp only [K_u, show ¬ Even m by rintro ⟨j, hj⟩; omega, ↓reduceIte]; omega
    calc |∑ bd ∈ BD_cop, ∑ B ∈ Bfin.filter (fun B ↦ isGoodTriple bd.1 bd.2 B), _|
        ≤ ∑ bd ∈ BD_cop, ∑ B ∈ Bfin.filter (fun B ↦ isGoodTriple bd.1 bd.2 B),
            |∑ a₁ ∈ Afin, ∑ w ∈ Wfin, _| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun bd _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ bd ∈ BD_cop, ∑ _B ∈ Bfin.filter (fun B ↦ isGoodTriple bd.1 bd.2 B),
            (q ^ h.natDegree + q) * ((n : ℝ) + 1) *
              q ^ ((((m + 1) / 4 + (m + 3) / 4 : ℕ) : ℝ) - (1 / 20000000 : ℝ) * (n : ℝ)) := by
          refine Finset.sum_le_sum fun bd hbd_m ↦ Finset.sum_le_sum fun B hB_f ↦ ?_
          obtain ⟨hbd_p, hcop_bd⟩ := Finset.mem_filter.mp hbd_m
          have hb_m : bd.1 ∈ monicOfDegree F d_b := (monicOfDegree_finite _).mem_toFinset.mp (Finset.mem_product.mp hbd_p).1
          have hd_m : bd.2 ∈ monicOfDegree F d_d := (monicOfDegree_finite _).mem_toFinset.mp (Finset.mem_product.mp hbd_p).2
          obtain ⟨hB_m0, hd_p, hb_p, hB_ne, hB_ge, hQ1_p, hQ2_p⟩ := Finset.mem_filter.mp hB_f
          have hB_m : B ∈ Bset' F m := (Bset'_finite _).mem_toFinset.mp hB_m0
          exact sum3_fixed_bd_B_bound ha hAS hh hh_deg hn_large hbd hdd hsumR hb_m hd_m hcop_bd
            hB_m hB_ne hB_ge hd_p hb_p hQ1_p hQ2_p
      _ ≤ ∑ _bd ∈ BD_cop, q ^ K_u * ((q ^ h.natDegree + q) * ((n : ℝ) + 1) *
            q ^ ((((m + 1) / 4 + (m + 3) / 4 : ℕ) : ℝ) - (1 / 20000000 : ℝ) * (n : ℝ))) := by
          refine Finset.sum_le_sum fun bd _ ↦ ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by positivity) (Real.rpow_nonneg hqpos.le _))
          rw [← hB_card]; exact_mod_cast Finset.card_filter_le _ _
      _ ≤ q ^ (d_b + d_d) * (q ^ K_u * ((q ^ h.natDegree + q) * ((n : ℝ) + 1) *
            q ^ ((((m + 1) / 4 + (m + 3) / 4 : ℕ) : ℝ) - (1 / 20000000 : ℝ) * (n : ℝ)))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hBD_card (by positivity)
      _ = (q ^ h.natDegree + q) * ((n : ℝ) + 1) * q ^ ((1 - 1 / 20000000 : ℝ) * (n : ℝ)) := by
          rw [← Real.rpow_natCast q (d_b + d_d), ← Real.rpow_natCast q K_u]
          have h1 : q ^ ((d_b + d_d : ℕ) : ℝ) * (q ^ (K_u : ℝ) * ((q ^ h.natDegree + q) * ((n : ℝ) + 1) *
              q ^ ((((m + 1) / 4 + (m + 3) / 4 : ℕ) : ℝ) - (1 / 20000000 : ℝ) * (n : ℝ)))) =
              (q ^ h.natDegree + q) * ((n : ℝ) + 1) *
                (q ^ ((d_b + d_d : ℕ) : ℝ) * q ^ (K_u : ℝ) *
                  q ^ ((((m + 1) / 4 + (m + 3) / 4 : ℕ) : ℝ) - (1 / 20000000 : ℝ) * (n : ℝ))) := by ring
          rw [h1, ← Real.rpow_add hqpos, ← Real.rpow_add hqpos]
          congr 2
          have hsumR' : ((d_b + d_d : ℕ) : ℝ) + (K_u : ℝ) + (((m + 1) / 4 + (m + 3) / 4 : ℕ) : ℝ) = (n : ℝ) := by
            exact_mod_cast hKu_sum
          linarith only [hsumR']
  have hpoly15 : ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ 5 := by
    simpa [pow_one] using pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) ≤ (n : ℝ) + 1)
      (by decide : 1 ≤ 5)
  calc |∑ q ∈ Qfin, (moebius q.1 : ℝ) * (moebius q.2.2.1 : ℝ)|
      ≤ (q ^ h.natDegree + q) * ((n : ℝ) + 1) * q ^ ((1 - 1 / 20000000 : ℝ) * (n : ℝ)) +
        (C_L1 + 10 * q ^ h.natDegree + 9) * ((n : ℝ) + 1) ^ 5 * q ^ ((1 - 1 / 20000000 : ℝ) * (n : ℝ)) :=
        hsplit.trans (add_le_add hGood_le hExc_le)
    _ ≤ (q ^ h.natDegree + q) * ((n : ℝ) + 1) ^ 5 * q ^ ((1 - 1 / 20000000 : ℝ) * (n : ℝ)) +
        (C_L1 + 10 * q ^ h.natDegree + 9) * ((n : ℝ) + 1) ^ 5 * q ^ ((1 - 1 / 20000000 : ℝ) * (n : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpoly15 (by positivity)) (Real.rpow_nonneg hqpos.le _)) le_rfl
    _ = (C_L1 + 11 * q ^ h.natDegree + q + 9) * ((n : ℝ) + 1) ^ 5 * q ^ ((1 - 1 / 20000000 : ℝ) * (n : ℝ)) := by ring
    _ ≤ C_h * ((n : ℝ) + 1) ^ 5 * q ^ ((1 - 1 / 20000000 : ℝ) * (n : ℝ)) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (Real.rpow_nonneg hqpos.le _)
        simp only [C_h]; linarith [pow_nonneg hqpos.le h.natDegree, hqpos]

end Sum3MainEngine

end Region4CSum3

/-! ## §5. Master Assembly — Quantitative Twin Primes in Characteristic 2 -/

section MasterAssembly

/-- Exact reduction of `rawQuadSum` in Region 4C to `sum3Quads` by factoring `g = normalize (gcd b d) ∣ h`. -/
private lemma rawQuadSum_eq_sum_gcd_bd {F : Type*} [Field F] [Fintype F]
    {h : F[X]} (hh : h ≠ 0) {n d_b d_d : ℕ} (hbd : d_b ≤ d_d) (hsum : d_b + d_d < n) :
    rawQuadSum F h n d_b d_d =
      ∑ g ∈ (monicDivisors h).filter (fun g ↦ g.natDegree ≤ d_b),
        ∑ q ∈ (sum3Quads_finite (F := F) (h / g) (n - g.natDegree) (d_b - g.natDegree) (d_d - g.natDegree)).toFinset,
          moebius q.1 * moebius q.2.2.1 := by
  let Gfin := (monicDivisors h).filter (fun g ↦ g.natDegree ≤ d_b)
  let RHS_idx := Gfin.sigma fun g ↦
    (sum3Quads_finite (F := F) (h / g) (n - g.natDegree) (d_b - g.natDegree) (d_d - g.natDegree)).toFinset
  have hRHS_sig :
      (∑ g ∈ Gfin, ∑ q ∈ (sum3Quads_finite (F := F) (h / g) (n - g.natDegree) (d_b - g.natDegree) (d_d - g.natDegree)).toFinset,
          moebius q.1 * moebius q.2.2.1) =
      ∑ y ∈ RHS_idx, moebius y.2.1 * moebius y.2.2.2.1 := by
    simp only [RHS_idx, Finset.sum_sigma]
  rw [hRHS_sig]
  unfold rawQuadSum
  refine Finset.sum_nbij
    (fun q ↦ let g := normalize (EuclideanDomain.gcd q.2.1 q.2.2.2)
      ⟨g, (q.1, q.2.1 / g, q.2.2.1, q.2.2.2 / g)⟩)
    ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨a, b, c, d⟩ hq
    obtain ⟨ha, hb, hc, hd, heq⟩ := (rawQuads_finite F h n d_b d_d).mem_toFinset.mp hq
    set g := normalize (EuclideanDomain.gcd b d)
    have hgd_ne : EuclideanDomain.gcd b d ≠ 0 := fun h0 ↦ hb.1.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
    have hg_mon : g.Monic := Polynomial.monic_normalize hgd_ne
    have hg_b : g ∣ b := (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_left _ _)
    have hg_d : g ∣ d := (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_right _ _)
    have hg_h : g ∣ h := by
      have h1 : g ∣ c * d - a * b := dvd_sub (dvd_mul_of_dvd_right hg_d c) (dvd_mul_of_dvd_right hg_b a)
      have h2 : c * d - a * b = h := by rw [← heq]; ring
      rwa [h2] at h1
    have hg_le_b : g.natDegree ≤ d_b := hb.2 ▸ Polynomial.natDegree_le_of_dvd hg_b hb.1.ne_zero
    have hb_eq : g * (b / g) = b := EuclideanDomain.mul_div_cancel' hg_mon.ne_zero hg_b
    have hd_eq : g * (d / g) = d := EuclideanDomain.mul_div_cancel' hg_mon.ne_zero hg_d
    have hh_eq : g * (h / g) = h := EuclideanDomain.mul_div_cancel' hg_mon.ne_zero hg_h
    have hb'_m : b / g ∈ monicOfDegree F (d_b - g.natDegree) :=
      ⟨monic_div_of_dvd hb.1 hg_mon hg_b, by rw [natDegree_div_of_dvd hb.1.ne_zero hg_mon.ne_zero hg_b, hb.2]⟩
    have hd'_m : d / g ∈ monicOfDegree F (d_d - g.natDegree) :=
      ⟨monic_div_of_dvd hd.1 hg_mon hg_d, by rw [natDegree_div_of_dvd hd.1.ne_zero hg_mon.ne_zero hg_d, hd.2]⟩
    have heq' : a * (b / g) + h / g = c * (d / g) := by
      apply mul_left_cancel₀ hg_mon.ne_zero
      calc g * (a * (b / g) + h / g) = a * (g * (b / g)) + g * (h / g) := by ring
        _ = a * b + h := by rw [hb_eq, hh_eq]
        _ = c * d := heq
        _ = c * (g * (d / g)) := by rw [hd_eq]
        _ = g * (c * (d / g)) := by ring
    have hcop : IsCoprime (b / g) (d / g) := by
      obtain ⟨u, hu⟩ := (normalize_associated (EuclideanDomain.gcd b d)).symm
      refine ⟨EuclideanDomain.gcdA b d * (u : F[X]), EuclideanDomain.gcdB b d * (u : F[X]),
        mul_left_cancel₀ hg_mon.ne_zero ?_⟩
      have hab := EuclideanDomain.gcd_eq_gcd_ab b d
      calc g * (EuclideanDomain.gcdA b d * (u : F[X]) * (b / g) + EuclideanDomain.gcdB b d * (u : F[X]) * (d / g))
          = ((g * (b / g)) * EuclideanDomain.gcdA b d + (g * (d / g)) * EuclideanDomain.gcdB b d) * (u : F[X]) := by ring
        _ = (b * EuclideanDomain.gcdA b d + d * EuclideanDomain.gcdB b d) * (u : F[X]) := by rw [hb_eq, hd_eq]
        _ = EuclideanDomain.gcd b d * (u : F[X]) := by rw [← hab]
        _ = g := hu
        _ = g * 1 := (mul_one g).symm
    simp only [RHS_idx, Gfin, Finset.mem_sigma, Finset.mem_filter, Set.Finite.mem_toFinset]
    refine ⟨⟨(mem_monicDivisors hh).mpr ⟨hg_mon, hg_h⟩, hg_le_b⟩,
      ⟨ha.1, by rw [ha.2]; omega⟩, hb'_m, ⟨hc.1, by rw [hc.2]; omega⟩, hd'_m, heq', hcop⟩
  · rintro ⟨a₁, b₁, c₁, d₁⟩ h₁ ⟨a₂, b₂, c₂, d₂⟩ h₂ heq
    simp only [Finset.mem_coe, Set.Finite.mem_toFinset] at h₁ h₂
    set g₁ := normalize (EuclideanDomain.gcd b₁ d₁)
    set g₂ := normalize (EuclideanDomain.gcd b₂ d₂)
    have hg₁_ne : g₁ ≠ 0 := (Polynomial.monic_normalize
      (fun h0 ↦ h₁.2.1.1.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).1)).ne_zero
    have hg₂_ne : g₂ ≠ 0 := (Polynomial.monic_normalize
      (fun h0 ↦ h₂.2.1.1.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).1)).ne_zero
    have hg_eq : g₁ = g₂ := (Sigma.mk.inj_iff.mp heq).1
    have hq_eq : (a₁, b₁ / g₁, c₁, d₁ / g₁) = (a₂, b₂ / g₂, c₂, d₂ / g₂) := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
    have ha_eq : a₁ = a₂ := congrArg Prod.fst hq_eq
    have hb'_eq : b₁ / g₁ = b₂ / g₂ := congrArg (fun p ↦ p.2.1) hq_eq
    have hc_eq : c₁ = c₂ := congrArg (fun p ↦ p.2.2.1) hq_eq
    have hd'_eq : d₁ / g₁ = d₂ / g₂ := congrArg (fun p ↦ p.2.2.2) hq_eq
    have hb_eq : b₁ = b₂ := by
      rw [← EuclideanDomain.mul_div_cancel' hg₁_ne ((normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_left _ _)),
        ← EuclideanDomain.mul_div_cancel' hg₂_ne ((normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_left _ _)),
        hb'_eq, hg_eq]
    have hd_eq : d₁ = d₂ := by
      rw [← EuclideanDomain.mul_div_cancel' hg₁_ne ((normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_right _ _)),
        ← EuclideanDomain.mul_div_cancel' hg₂_ne ((normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_right _ _)),
        hd'_eq, hg_eq]
    subst ha_eq hb_eq hc_eq hd_eq; rfl
  · rintro ⟨g, ⟨a, b', c, d'⟩⟩ hy
    simp only [Finset.mem_coe, RHS_idx, Gfin, Finset.mem_sigma, Finset.mem_filter, Set.Finite.mem_toFinset] at hy
    obtain ⟨⟨hg_div, hg_le⟩, ha, hb', hc, hd', heq', hcop⟩ := hy
    obtain ⟨hg_mon, hg_h⟩ := (mem_monicDivisors hh).mp hg_div
    have hh_eq : g * (h / g) = h := EuclideanDomain.mul_div_cancel' hg_mon.ne_zero hg_h
    have hb_m : g * b' ∈ monicOfDegree F d_b :=
      ⟨hg_mon.mul hb'.1, by rw [Polynomial.natDegree_mul hg_mon.ne_zero hb'.1.ne_zero, hb'.2]; omega⟩
    have hd_m : g * d' ∈ monicOfDegree F d_d :=
      ⟨hg_mon.mul hd'.1, by rw [Polynomial.natDegree_mul hg_mon.ne_zero hd'.1.ne_zero, hd'.2]; omega⟩
    have heq_p : a * (g * b') + h = c * (g * d') := by
      calc a * (g * b') + h = g * (a * b' + h / g) := by rw [mul_add, hh_eq]; ring
        _ = g * (c * d') := by rw [heq']
        _ = c * (g * d') := by ring
    have hgcd_eq : normalize (EuclideanDomain.gcd (g * b') (g * d')) = g := by
      have hne : EuclideanDomain.gcd (g * b') (g * d') ≠ 0 :=
        fun h0 ↦ hb_m.1.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
      refine Polynomial.eq_of_monic_of_associated (Polynomial.monic_normalize hne) hg_mon ?_
      refine (normalize_associated _).trans (associated_of_dvd_dvd ?_ ?_)
      · obtain ⟨u, v, huv⟩ := hcop
        have hd1 : EuclideanDomain.gcd (g * b') (g * d') ∣ u * (g * b') + v * (g * d') :=
          dvd_add (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left _ _) u)
            (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right _ _) v)
        have heq1 : u * (g * b') + v * (g * d') = g * (u * b' + v * d') := by ring
        rwa [heq1, huv, mul_one] at hd1
      · exact EuclideanDomain.dvd_gcd (dvd_mul_right g b') (dvd_mul_right g d')
    refine ⟨(a, g * b', c, g * d'), ?_, ?_⟩
    · simp only [Finset.mem_coe, Set.Finite.mem_toFinset]
      exact ⟨⟨ha.1, by rw [ha.2]; omega⟩, hb_m, ⟨hc.1, by rw [hc.2]; omega⟩, hd_m, heq_p⟩
    · simp only [hgcd_eq, mul_div_cancel_left₀ _ hg_mon.ne_zero]

/-- **Region 4C bound on `rawQuadSum`** (obtained by summing `sum3_quads_bound` over `g ∈ monicDivisors h`). -/
private lemma rawQuadSum_region4C_bound {a : ℕ} (ha : 19 ≤ a) (hAS : VandermondeASBound a)
    {h : (GaloisField 2 a)[X]} (hh : h ≠ 0) :
    let F := GaloisField 2 a
    let q : ℝ := ((2 ^ a : ℕ) : ℝ)
    ∃ C_4C > (0 : ℝ),
      ∀ n d_b d_d : ℕ,
        h.degree < (n : WithBot ℕ) →
        100000000 + 10001 * h.natDegree ≤ n →
        d_b ≤ d_d →
        (d_d : ℝ) ≤ (55 / 100 : ℝ) * (n : ℝ) →
        (d_b : ℝ) + (d_d : ℝ) ≤ (969 / 1000 : ℝ) * (n : ℝ) →
          |(rawQuadSum F h n d_b d_d : ℝ)| ≤
            C_4C * ((n : ℝ) + 1) ^ 5 * q ^ ((1 - 1 / 20000000 : ℝ) * (n : ℝ)) := by
  dsimp only
  let F := GaloisField 2 a
  let : Fintype F := Fintype.ofFinite F
  set q : ℝ := ((2 ^ a : ℕ) : ℝ)
  have hqpos : (0 : ℝ) < q := by simp only [q]; positivity
  have hq1 : (1 : ℝ) ≤ q := by simp only [q]; exact_mod_cast (Nat.one_le_pow a 2 (by decide))
  have hex_g : ∀ g : {g : F[X] // g ∈ monicDivisors h},
      ∃ C_g > (0 : ℝ),
        ∀ n' d_b' d_d' : ℕ,
          (h / g.1).degree < (n' : WithBot ℕ) →
          max 100000000 (10000 * (h / g.1).natDegree + 10000) ≤ n' →
          d_b' ≤ d_d' →
          (d_d' : ℝ) ≤ (55 / 100 : ℝ) * (n' : ℝ) →
          (d_b' : ℝ) + (d_d' : ℝ) ≤ (969 / 1000 : ℝ) * (n' : ℝ) →
            |(∑ q ∈ (sum3Quads_finite (F := F) (h / g.1) n' d_b' d_d').toFinset,
                (moebius q.1 : ℝ) * (moebius q.2.2.1 : ℝ))| ≤
              C_g * ((n' : ℝ) + 1) ^ 5 * q ^ ((1 - 1 / 20000000 : ℝ) * (n' : ℝ)) := fun ⟨g, hg⟩ ↦ by
    obtain ⟨hg_mon, hg_dvd⟩ := (mem_monicDivisors hh).mp hg
    have hhg_ne : h / g ≠ 0 := fun h0 ↦ hh (by
      have := EuclideanDomain.mul_div_cancel' hg_mon.ne_zero hg_dvd
      rw [h0, mul_zero] at this; exact this.symm)
    exact sum3_quads_bound ha hAS hhg_ne
  choose C_g hCg_pos hCg_bd using hex_g
  set C_4C : ℝ := (∑ g ∈ (monicDivisors h).attach, C_g g) + 1
  refine ⟨C_4C, by
    have : 0 ≤ ∑ g ∈ (monicDivisors h).attach, C_g g := Finset.sum_nonneg fun g _ ↦ (hCg_pos g).le
    linarith, fun n d_b d_d hh_deg hn_large hbd hdd hsumR ↦ ?_⟩
  have hsum_nat : 1000 * (d_b + d_d) ≤ 969 * n := by
    have : (1000 * (d_b + d_d) : ℝ) ≤ (969 * n : ℝ) := by linarith only [hsumR]
    exact_mod_cast this
  have hn_big : 100000000 ≤ n := by omega
  have hn_h : 10001 * h.natDegree + 10000 ≤ n := by omega
  have hsum_lt : d_b + d_d < n := by omega
  rw [rawQuadSum_eq_sum_gcd_bd hh hbd hsum_lt]
  push_cast
  calc |∑ g ∈ (monicDivisors h).filter (fun g ↦ g.natDegree ≤ d_b),
          ∑ q ∈ (sum3Quads_finite (F := F) (h / g) (n - g.natDegree) (d_b - g.natDegree) (d_d - g.natDegree)).toFinset,
            (moebius q.1 : ℝ) * (moebius q.2.2.1 : ℝ)|
      ≤ ∑ g ∈ (monicDivisors h).filter (fun g ↦ g.natDegree ≤ d_b),
          |∑ q ∈ (sum3Quads_finite (F := F) (h / g) (n - g.natDegree) (d_b - g.natDegree) (d_d - g.natDegree)).toFinset,
            (moebius q.1 : ℝ) * (moebius q.2.2.1 : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ g ∈ (monicDivisors h).attach, C_g g * ((n : ℝ) + 1) ^ 5 * q ^ ((1 - 1 / 20000000 : ℝ) * (n : ℝ)) := by
        rw [← Finset.sum_attach ((monicDivisors h).filter (fun g ↦ g.natDegree ≤ d_b)) _]
        -- Compare over `attach` using `Finset.sum_le_sum_of_subset_of_nonneg`!
        let f_g (g : F[X]) : ℝ :=
          if hg : g ∈ monicDivisors h then
            C_g ⟨g, hg⟩ * ((n : ℝ) + 1) ^ 5 * q ^ ((1 - 1 / 20000000 : ℝ) * (n : ℝ))
          else 0
        have h1 : ∑ g ∈ ((monicDivisors h).filter (fun g ↦ g.natDegree ≤ d_b)).attach,
            |∑ q ∈ (sum3Quads_finite (F := F) (h / g.1) (n - g.1.natDegree) (d_b - g.1.natDegree) (d_d - g.1.natDegree)).toFinset,
              (moebius q.1 : ℝ) * (moebius q.2.2.1 : ℝ)| ≤
            ∑ g ∈ (monicDivisors h).filter (fun g ↦ g.natDegree ≤ d_b), f_g g := by
          rw [← Finset.sum_attach ((monicDivisors h).filter (fun g ↦ g.natDegree ≤ d_b)) f_g]
          refine Finset.sum_le_sum fun ⟨g, hg_f⟩ _ ↦ ?_
          obtain ⟨hg_m, hg_le⟩ := Finset.mem_filter.mp hg_f
          obtain ⟨hg_mon, hg_dvd⟩ := (mem_monicDivisors hh).mp hg_m
          have hdg_le_h : g.natDegree ≤ h.natDegree := Polynomial.natDegree_le_of_dvd hg_dvd hh
          have hhg_ne : h / g ≠ 0 := fun h0 ↦ hh (by
            have := EuclideanDomain.mul_div_cancel' hg_mon.ne_zero hg_dvd
            rw [h0, mul_zero] at this; exact this.symm)
          have hhg_deg : (h / g).natDegree = h.natDegree - g.natDegree :=
            natDegree_div_of_dvd hh hg_mon.ne_zero hg_dvd
          have hh_nat : h.natDegree < n := by rwa [Polynomial.degree_eq_natDegree hh, Nat.cast_lt] at hh_deg
          have hdeg' : (h / g).degree < ((n - g.natDegree : ℕ) : WithBot ℕ) := by
            rw [Polynomial.degree_eq_natDegree hhg_ne, hhg_deg, Nat.cast_lt]; omega
          have hn'_large : max 100000000 (10000 * (h / g).natDegree + 10000) ≤ n - g.natDegree := by
            rw [hhg_deg]; omega
          have hdd' : ((d_d - g.natDegree : ℕ) : ℝ) ≤ (55 / 100 : ℝ) * ((n - g.natDegree : ℕ) : ℝ) := by
            rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
            have hdg0 : (0 : ℝ) ≤ (g.natDegree : ℝ) := Nat.cast_nonneg _
            linarith only [hdd, hdg0]
          have hsum' : ((d_b - g.natDegree : ℕ) : ℝ) + ((d_d - g.natDegree : ℕ) : ℝ) ≤
              (969 / 1000 : ℝ) * ((n - g.natDegree : ℕ) : ℝ) := by
            rw [Nat.cast_sub hg_le, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
            have hdg0 : (0 : ℝ) ≤ (g.natDegree : ℝ) := Nat.cast_nonneg _
            linarith only [hsumR, hdg0]
          have hbd_g := hCg_bd ⟨g, hg_m⟩ (n - g.natDegree) (d_b - g.natDegree) (d_d - g.natDegree)
            hdeg' hn'_large (by omega) hdd' hsum'
          simp only [f_g, hg_m, ↓reduceDIte]
          have hn'_le : ((n - g.natDegree : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n g.natDegree
          have hpoly_le : (((n - g.natDegree : ℕ) : ℝ) + 1) ^ 5 ≤ ((n : ℝ) + 1) ^ 5 :=
            pow_le_pow_left₀ (by positivity) (by linarith only [hn'_le]) 5
          have hq_le : q ^ ((1 - 1 / 20000000 : ℝ) * ((n - g.natDegree : ℕ) : ℝ)) ≤
              q ^ ((1 - 1 / 20000000 : ℝ) * (n : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hq1 (by linarith only [hn'_le])
          exact hbd_g.trans (mul_le_mul (mul_le_mul_of_nonneg_left hpoly_le (hCg_pos _).le) hq_le
            (Real.rpow_nonneg hqpos.le _) (mul_nonneg (hCg_pos _).le (by positivity)))
        have h2 : ∑ g ∈ (monicDivisors h).filter (fun g ↦ g.natDegree ≤ d_b), f_g g ≤
            ∑ g ∈ monicDivisors h, f_g g :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun g hg_mem _ ↦ by
            simp only [f_g, hg_mem, ↓reduceDIte]
            exact mul_nonneg (mul_nonneg (hCg_pos ⟨g, hg_mem⟩).le (by positivity)) (Real.rpow_nonneg hqpos.le _)
        have h3 : ∑ g ∈ monicDivisors h, f_g g =
            ∑ g ∈ (monicDivisors h).attach, C_g g * ((n : ℝ) + 1) ^ 5 * q ^ ((1 - 1 / 20000000 : ℝ) * (n : ℝ)) := by
          rw [← Finset.sum_attach (monicDivisors h) f_g]
          refine Finset.sum_congr rfl fun ⟨g, hg⟩ _ ↦ by simp [f_g, hg]
        exact h1.trans (h2.trans_eq h3)
    _ = (∑ g ∈ (monicDivisors h).attach, C_g g) * ((n : ℝ) + 1) ^ 5 * q ^ ((1 - 1 / 20000000 : ℝ) * (n : ℝ)) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
    _ ≤ C_4C * ((n : ℝ) + 1) ^ 5 * q ^ ((1 - 1 / 20000000 : ℝ) * (n : ℝ)) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (Real.rpow_nonneg hqpos.le _)
        simp only [C_4C]; linarith

/-- **Uniform Region-4B saving for `region4BTerm (9 * n / 20) n h`** with `δ_4B = 1 / 40000000`:
combines `sum2_rawQuads_bound` (Region 4B) and `rawQuadSum_region4C_bound` (Region 4C) via
char-2 symmetry `rawQuadSum_symm`, absorbing all polynomial prefactors via `exists_poly_pow_exp_bound`. -/
private lemma region4BTerm_bound_of_vandermonde_bound {a : ℕ} (ha : 19 ≤ a)
    (hAS : VandermondeASBound a) :
    ∀ h : (GaloisField 2 a)[X], h ≠ 0 →
      ∃ C_4B > (0 : ℝ), ∀ n : ℕ, h.degree < n →
        |(region4BTerm (F := GaloisField 2 a) (9 * n / 20) n h : ℝ)| ≤
          C_4B * ((2 : ℕ) ^ a : ℝ) ^ ((1 - 1 / 40000000 : ℝ) * n) := by
  intro h hh
  let F := GaloisField 2 a
  set q : ℝ := ((2 : ℕ) ^ a : ℝ)
  have hq_eq : ((2 ^ a : ℕ) : ℝ) = q := by simp only [q, Nat.cast_pow, Nat.cast_ofNat]
  have hq_gt1 : (1 : ℝ) < q := by
    have : 2 ^ 19 ≤ (2 : ℕ) ^ a := Nat.pow_le_pow_right (by decide : 1 ≤ 2) ha
    have hR : ((2 ^ 19 : ℕ) : ℝ) ≤ q := by simpa only [q, Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr this
    linarith [show (1 : ℝ) < ((2 ^ 19 : ℕ) : ℝ) by norm_num]
  have hqpos : (0 : ℝ) < q := by linarith only [hq_gt1]
  have hq1 : (1 : ℝ) ≤ q := hq_gt1.le
  obtain ⟨C_4C, hC4C_pos, h4C⟩ := rawQuadSum_region4C_bound ha hAS hh
  set N₀ : ℕ := 100000000 + 10001 * h.natDegree
  set C_pair : ℝ := max ((2 : ℝ) ^ h.natDegree * (20 * q + 2)) C_4C
  have hCpair_pos : 0 < C_pair := lt_of_lt_of_le hC4C_pos (le_max_right _ _)
  obtain ⟨K_poly, hKpoly_pos, hKpoly⟩ :=
    exists_poly_pow_exp_bound hq_gt1 (by norm_num : (0 : ℝ) < 1 / 40000000) 9
  set C_small : ℝ := (∑ k ∈ Finset.range N₀, |(region4BTerm (F := F) (9 * k / 20) k h : ℝ)|) + 1
  have hCsmall_pos : 0 < C_small := by
    have : 0 ≤ ∑ k ∈ Finset.range N₀, |(region4BTerm (F := F) (9 * k / 20) k h : ℝ)| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  set C_4B : ℝ := max (C_pair * K_poly) C_small
  refine ⟨C_4B, lt_of_lt_of_le hCsmall_pos (le_max_right _ _), fun n hh_deg ↦ ?_⟩
  by_cases hn_lt : n < N₀
  · have hle_sum : |(region4BTerm (F := F) (9 * n / 20) n h : ℝ)| ≤ C_small := by
      have h1 := Finset.single_le_sum (f := fun k ↦ |(region4BTerm (F := F) (9 * k / 20) k h : ℝ)|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr hn_lt)
      simp only [C_small]; linarith
    have hq_ge1 : (1 : ℝ) ≤ q ^ ((1 - 1 / 40000000 : ℝ) * (n : ℝ)) := by
      conv_lhs => rw [← Real.rpow_zero q]
      exact Real.rpow_le_rpow_of_exponent_le hq1 (by positivity)
    calc |(region4BTerm (F := F) (9 * n / 20) n h : ℝ)|
        ≤ C_small := hle_sum
      _ ≤ C_4B := le_max_right _ _
      _ = C_4B * 1 := (mul_one _).symm
      _ ≤ C_4B * q ^ ((1 - 1 / 40000000 : ℝ) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hq_ge1 (lt_of_lt_of_le hCsmall_pos (le_max_right _ _)).le
  · have hn_ge : N₀ ≤ n := Nat.le_of_not_lt hn_lt
    have hL_lt : 9 * n / 20 < n := by omega
    rw [region4BTerm_eq_sum_rawQuads hL_lt hh_deg]
    push_cast
    -- Bound every `(d_b, d_d)` pair in `range (n - 9*n/20) × range (n - 9*n/20)` with `d_b + d_d < n`!
    have hpair_bd : ∀ d_b d_d : ℕ, d_b < n - 9 * n / 20 → d_d < n - 9 * n / 20 → d_b + d_d < n →
        |(rawQuadSum F h n d_b d_d : ℝ)| ≤
          C_pair * ((n : ℝ) + 1) ^ 5 * q ^ ((1 - 1 / 20000000 : ℝ) * (n : ℝ)) := by
      intro d_b d_d hdb_lt hdd_lt hsum_lt
      have hsub_le55 : ∀ d : ℕ, d < n - 9 * n / 20 → (d : ℝ) ≤ (55 / 100 : ℝ) * (n : ℝ) := fun d hd ↦ by
        have h1 : 20 * d ≤ 11 * n := by omega
        have h1R : 20 * (d : ℝ) ≤ 11 * (n : ℝ) := by exact_mod_cast h1
        linarith only [h1R]
      have hsum2_wrap : ∀ x y : ℕ, y ≤ x → x < n - 9 * n / 20 →
          (969 / 1000 : ℝ) * (n : ℝ) < (x : ℝ) + (y : ℝ) → x + y < n →
          |(rawQuadSum F h n x y : ℝ)| ≤
            C_pair * ((n : ℝ) + 1) ^ 5 * q ^ ((1 - 1 / 20000000 : ℝ) * (n : ℝ)) := by
        intro x y hyx hx_lt hgt hlt
        have h1 := sum2_rawQuads_bound ha hAS hh hh_deg (by omega) hyx hx_lt hgt hlt
        rw [hq_eq] at h1
        have hpoly2 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
        have hpoly25 : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 5 :=
          pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by decide : 2 ≤ 5)
        have hcoeff : (2 : ℝ) ^ h.natDegree * (20 * q * ((n : ℝ) + 1) ^ 2 + 2) ≤ C_pair * ((n : ℝ) + 1) ^ 5 := by
          have hA : 20 * q * ((n : ℝ) + 1) ^ 2 + 2 ≤ (20 * q + 2) * ((n : ℝ) + 1) ^ 2 := by nlinarith only [hpoly2]
          calc (2 : ℝ) ^ h.natDegree * (20 * q * ((n : ℝ) + 1) ^ 2 + 2)
              ≤ (2 : ℝ) ^ h.natDegree * ((20 * q + 2) * ((n : ℝ) + 1) ^ 2) :=
                mul_le_mul_of_nonneg_left hA (by positivity)
            _ = ((2 : ℝ) ^ h.natDegree * (20 * q + 2)) * ((n : ℝ) + 1) ^ 2 := by ring
            _ ≤ C_pair * ((n : ℝ) + 1) ^ 5 :=
                mul_le_mul (le_max_left _ _) hpoly25 (by positivity) hCpair_pos.le
        have hexp_le : q ^ ((1 - 1 / 20000 : ℝ) * (n : ℝ)) ≤ q ^ ((1 - 1 / 20000000 : ℝ) * (n : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hq1 (by linarith [Nat.cast_nonneg (α := ℝ) n])
        exact h1.trans (mul_le_mul hcoeff hexp_le (Real.rpow_nonneg hqpos.le _) (by positivity))
      have hsum3_wrap : ∀ x y : ℕ, x ≤ y → y < n - 9 * n / 20 →
          (x : ℝ) + (y : ℝ) ≤ (969 / 1000 : ℝ) * (n : ℝ) →
          |(rawQuadSum F h n x y : ℝ)| ≤
            C_pair * ((n : ℝ) + 1) ^ 5 * q ^ ((1 - 1 / 20000000 : ℝ) * (n : ℝ)) := by
        intro x y hxy hy_lt hle
        have h1 := h4C n x y hh_deg hn_ge hxy (hsub_le55 y hy_lt) hle
        rw [hq_eq] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (Real.rpow_nonneg hqpos.le _))
      by_cases hle_bd : d_d ≤ d_b
      · by_cases hgt : (969 / 1000 : ℝ) * (n : ℝ) < (d_b : ℝ) + (d_d : ℝ)
        · exact hsum2_wrap d_b d_d hle_bd hdb_lt hgt hsum_lt
        · rw [rawQuadSum_symm]
          exact hsum3_wrap d_d d_b hle_bd hdb_lt (by linarith [not_lt.mp hgt])
      · have hbd' : d_b ≤ d_d := le_of_not_ge hle_bd
        by_cases hgt : (969 / 1000 : ℝ) * (n : ℝ) < (d_b : ℝ) + (d_d : ℝ)
        · rw [rawQuadSum_symm]
          exact hsum2_wrap d_d d_b hbd' hdd_lt (by linarith only [hgt]) (by omega)
        · exact hsum3_wrap d_b d_d hbd' hdd_lt (not_lt.mp hgt)
    have hsum_bd :
        |∑ d_b ∈ Finset.range (n - 9 * n / 20), ∑ d_d ∈ Finset.range (n - 9 * n / 20),
          if d_b + d_d < n then (d_b : ℝ) * (d_d : ℝ) * (rawQuadSum F h n d_b d_d : ℝ) else 0| ≤
        C_pair * ((n : ℝ) + 1) ^ 9 * q ^ ((1 - 1 / 20000000 : ℝ) * (n : ℝ)) := by
      have hcard_r : ((Finset.range (n - 9 * n / 20)).card : ℝ) ≤ (n : ℝ) + 1 := by
        rw [Finset.card_range]; exact_mod_cast (by omega : n - 9 * n / 20 ≤ n + 1)
      calc |∑ d_b ∈ Finset.range (n - 9 * n / 20), ∑ d_d ∈ Finset.range (n - 9 * n / 20), _|
          ≤ ∑ d_b ∈ Finset.range (n - 9 * n / 20), ∑ d_d ∈ Finset.range (n - 9 * n / 20),
              |if d_b + d_d < n then (d_b : ℝ) * (d_d : ℝ) * (rawQuadSum F h n d_b d_d : ℝ) else 0| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _d_b ∈ Finset.range (n - 9 * n / 20), ∑ _d_d ∈ Finset.range (n - 9 * n / 20),
              ((n : ℝ) + 1) ^ 2 * (C_pair * ((n : ℝ) + 1) ^ 5 * q ^ ((1 - 1 / 20000000 : ℝ) * (n : ℝ))) := by
            refine Finset.sum_le_sum fun d_b hdb ↦ Finset.sum_le_sum fun d_d hdd ↦ ?_
            have hdb_lt := Finset.mem_range.mp hdb
            have hdd_lt := Finset.mem_range.mp hdd
            split_ifs with hsum_lt
            · rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg d_b), abs_of_nonneg (Nat.cast_nonneg d_d)]
              have hdbR : (d_b : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : d_b ≤ n + 1)
              have hddR : (d_d : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : d_d ≤ n + 1)
              have hprod : (d_b : ℝ) * (d_d : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
                rw [sq]; exact mul_le_mul hdbR hddR (Nat.cast_nonneg _) (by positivity)
              exact mul_le_mul hprod (hpair_bd d_b d_d hdb_lt hdd_lt hsum_lt) (abs_nonneg _) (by positivity)
            · rw [abs_zero]
              exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (Real.rpow_nonneg hqpos.le _))
        _ = ((Finset.range (n - 9 * n / 20)).card : ℝ) *
            (((Finset.range (n - 9 * n / 20)).card : ℝ) *
              (((n : ℝ) + 1) ^ 2 * (C_pair * ((n : ℝ) + 1) ^ 5 * q ^ ((1 - 1 / 20000000 : ℝ) * (n : ℝ))))) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((n : ℝ) + 1) * (((n : ℝ) + 1) *
              (((n : ℝ) + 1) ^ 2 * (C_pair * ((n : ℝ) + 1) ^ 5 * q ^ ((1 - 1 / 20000000 : ℝ) * (n : ℝ))))) := by
            exact mul_le_mul hcard_r (mul_le_mul_of_nonneg_right hcard_r (by positivity)) (by positivity) (by positivity)
        _ = C_pair * ((n : ℝ) + 1) ^ 9 * q ^ ((1 - 1 / 20000000 : ℝ) * (n : ℝ)) := by ring
    have habs_poly : ((n : ℝ) + 1) ^ 9 * q ^ ((1 - 1 / 20000000 : ℝ) * (n : ℝ)) ≤
        K_poly * q ^ ((1 - 1 / 40000000 : ℝ) * (n : ℝ)) := by
      have h1 := hKpoly n
      calc ((n : ℝ) + 1) ^ 9 * q ^ ((1 - 1 / 20000000 : ℝ) * (n : ℝ))
          = (((n : ℝ) + 1) ^ 9 * q ^ (-(1 / 40000000 : ℝ) * (n : ℝ))) *
              q ^ ((1 - 1 / 40000000 : ℝ) * (n : ℝ)) := by
            rw [mul_assoc, ← Real.rpow_add hqpos]; congr 2; ring
        _ ≤ K_poly * q ^ ((1 - 1 / 40000000 : ℝ) * (n : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hqpos.le _)
    calc |∑ d_b ∈ Finset.range (n - 9 * n / 20), ∑ d_d ∈ Finset.range (n - 9 * n / 20), _|
        ≤ C_pair * (((n : ℝ) + 1) ^ 9 * q ^ ((1 - 1 / 20000000 : ℝ) * (n : ℝ))) := by
          simpa [mul_assoc] using hsum_bd
      _ ≤ C_pair * (K_poly * q ^ ((1 - 1 / 40000000 : ℝ) * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left habs_poly hCpair_pos.le
      _ = (C_pair * K_poly) * q ^ ((1 - 1 / 40000000 : ℝ) * (n : ℝ)) := by ring
      _ ≤ C_4B * q ^ ((1 - 1 / 40000000 : ℝ) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hqpos.le _)

/-- **Quantitative Twin Primes Conjecture in Characteristic 2** (parameterized solely by the
Artin–Schreier Vandermonde bound `VandermondeASBound a` from `New.Chowla.Assembly`, matching
`main.lean`'s `twin_primes_char_two` definitionally!). -/
theorem twin_primes_char_two_of_vandermonde_bound {a : ℕ}
    (hq : (2 : ℕ) ^ a ≥ 2 ^ 19)
    (hAS : VandermondeASBound a) :
    ∃ δ > (0 : ℝ),
      ∀ h : (GaloisField 2 a)[X], h ≠ 0 →
        ∃ C > (0 : ℝ),
          ∀ n : ℕ, h.degree < n →
            |(∑' f : monicOfDegree (GaloisField 2 a) n,
                (vonMangoldt (f : (GaloisField 2 a)[X]) : ℝ) *
                (vonMangoldt (f + h : (GaloisField 2 a)[X]) : ℝ)) -
              𝔖_q h * ((2 : ℕ) ^ a : ℝ) ^ n| ≤
            C * ((2 : ℕ) ^ a : ℝ) ^ ((1 - δ) * n) := by
  have ha : 19 ≤ a := by
    by_contra hlt
    have h1 : (2 : ℕ) ^ a < 2 ^ 19 := Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_of_not_ge hlt)
    omega
  exact twin_primes_of_region4B_bound hq (by norm_num : (0 : ℝ) < 1 / 40000000)
    (region4BTerm_bound_of_vandermonde_bound ha hAS)

end MasterAssembly

end ChowlaAndTwinPrimeOverFqT
