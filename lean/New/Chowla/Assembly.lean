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

/-!
# Assembly of the `k`-Point Chowla Theorem in Characteristic 2

Proves `chowla_char_two_of_vandermonde_bound`: the complete `k`-point Chowla conjecture over
`𝔽_{2^a}[T]` for `2 ^ a > chowlaThreshold k`, cleanly parameterized by the single Vandermonde
Artin–Schreier character-sum bound `VandermondeASBound a`.

## Proof Architecture
1. **§0. Interface (`VandermondeASBound`)**: the exact Frobenius-equivariant Vandermonde
   Artin–Schreier character-sum bound to be instantiated by `New.Cohomology.MDSVanishing`.
2. **§1. Elementary Helpers**: unique char-2 square roots `sqrtL`, multiplicativity of `psi2`,
   `moebius` bounds and separability vanishing, polynomial-vs-exponential absorption, and
   `degreeLTEquiv` evaluation.
3. **§2. Equivariant Sub-Fibre Freezing**: Frobenius-equivariant refinement of
   `moebius_fourPower_subfibre_eq_psi2` plus non-coprime vanishing.
4. **§3. Four-Power Fibre Decomposition**: exact bijection `(B, a₁, w) ↦ fibreRep n B a₁ + fourPowComp w`
   between `Bset × A1set × Wset` and `monicOfDegree F n` in all four residues `n mod 4`, together
   with the char-2 identity `hasseDeriv 2 (X ^ 2 * a₁.comp (X ^ 4)) = a₁.comp (X ^ 4)`.
5. **§4. Coset Decomposition & Active-Cluster Cancellation**: partition `Wset` into cosets
   `w0 + Q_fr * v`, prove active-cluster lower bound `≥ D' - 1` and Frobenius equivariance,
   and apply `VandermondeASBound` + `chowla_threshold_balance`.
6. **§5. Three-Piece Assembly**: combine Piece 1 (`PowerfulDecay`), Piece 2 (`InactivePoleMDS`),
   Piece 3 (Artin–Schreier cancellation), and small `n < N₀` to establish
   `chowla_char_two_of_vandermonde_bound`.
-/

set_option autoImplicit false

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial UniqueFactorizationMonoid
open scoped Polynomial

/-! ## §0. Master Vandermonde Artin–Schreier Interface -/

open Classical in
/-- Master Vandermonde Artin–Schreier character-sum bound over `F = GaloisField 2 a`
(`L = AlgebraicClosure F`, `ι = algebraMap F L`):
for any dimension `D ≥ 1`, `K : ℕ`, evaluation points `β : Fin K → L`, shifts `u : Fin K → L`,
and residues `γ : Fin K → L` satisfying:
1. Frobenius equivariance: there exists `σ : Equiv.Perm (Fin K)` such that for all `j : Fin K`,
   `β (σ j) = (β j) ^ (2 ^ a)`, `u (σ j) = (u j) ^ (2 ^ a)`, `γ (σ j) = (γ j) ^ (2 ^ a)`;
2. Active clusters ≥ `D - 1`: letting
   `activeClusters := (Finset.univ.image β).filter (fun b => ∃ c : L, (∑ j ∈ Finset.univ.filter (fun j => β j = b ∧ u j = c), γ j) ≠ 0)`,
   we have `D - 1 ≤ activeClusters.card`.
Then for any `phaseF : (Fin D → GaloisField 2 a) → GaloisField 2 a` satisfying
`∀ v : Fin D → GaloisField 2 a, (∀ j : Fin K, (∑ i : Fin D, ι (v i) * β j ^ (i : ℕ)) + u j ≠ 0) → ι (phaseF v) = ∑ j : Fin K, γ j / ((∑ i : Fin D, ι (v i) * β j ^ (i : ℕ)) + u j)`,
we have:
`|(∑ v ∈ Finset.univ.filter (fun v : Fin D → F => ∀ j : Fin K, (∑ i : Fin D, ι (v i) * β j ^ (i : ℕ)) + u j ≠ 0), (psi2 a (phaseF v) : ℝ))| ≤ (∑ r ∈ Finset.range (D + 1), (2 : ℝ) ^ r * (Nat.choose K r : ℝ)) * ((2 ^ a : ℕ) : ℝ) ^ (((D : ℝ) + 1) / 2)`. -/
def VandermondeASBound (a : ℕ) : Prop :=
  let F := GaloisField 2 a
  let : Fintype F := Fintype.ofFinite F
  let L := AlgebraicClosure F
  let ι : F →+* L := algebraMap F L
  ∀ (D K : ℕ), 1 ≤ D → ∀ (β u γ : Fin K → L),
    (∃ σ : Equiv.Perm (Fin K), ∀ j : Fin K,
      β (σ j) = (β j) ^ (2 ^ a) ∧ u (σ j) = (u j) ^ (2 ^ a) ∧ γ (σ j) = (γ j) ^ (2 ^ a)) →
    (D - 1 ≤ ((Finset.univ.image β).filter (fun b =>
      ∃ c : L, (∑ j ∈ Finset.univ.filter (fun j => β j = b ∧ u j = c), γ j) ≠ 0)).card) →
    ∀ phaseF : (Fin D → F) → F,
      (∀ v : Fin D → F,
        (∀ j : Fin K, (∑ i : Fin D, ι (v i) * β j ^ (i : ℕ)) + u j ≠ 0) →
        ι (phaseF v) = ∑ j : Fin K, γ j / ((∑ i : Fin D, ι (v i) * β j ^ (i : ℕ)) + u j)) →
      |(∑ v ∈ Finset.univ.filter (fun v : Fin D → F =>
          ∀ j : Fin K, (∑ i : Fin D, ι (v i) * β j ^ (i : ℕ)) + u j ≠ 0),
          (psi2 a (phaseF v) : ℝ))| ≤
        (∑ r ∈ Finset.range (D + 1), (2 : ℝ) ^ r * (Nat.choose K r : ℝ)) *
          ((2 ^ a : ℕ) : ℝ) ^ (((D : ℝ) + 1) / 2)

/-! ## §1. Elementary Helpers -/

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

private lemma psi2_eq_one_or_neg_one {F : Type*} [Field F] (a : ℕ) (x : F) :
    psi2 a x = 1 ∨ psi2 a x = -1 := by
  unfold psi2
  split_ifs <;> simp

private lemma psi2_sum {F : Type*} [Field F] [Finite F] [CharP F 2] {a : ℕ}
    (hcard : Nat.card F = 2 ^ a) {ι : Type*} (s : Finset ι) (f : ι → F) :
    ∏ i ∈ s, psi2 a (f i) = psi2 a (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih,
      psi2_add a (f i) (∑ j ∈ s, f j) (pow_two_pow_eq_self_of_card hcard _)
        (pow_two_pow_eq_self_of_card hcard _)]

private lemma abs_moebius_le_one {F : Type*} [Field F] (f : F[X]) :
    |(moebius f : ℝ)| ≤ 1 := by
  classical
  unfold UniqueFactorizationMonoid.moebius
  split_ifs
  · push_cast
    rw [abs_pow, abs_neg, abs_one, one_pow]
  · simp

private lemma abs_prod_moebius_le_one {F : Type*} [Field F] {ι : Type*}
    (s : Finset ι) (g : ι → F[X]) :
    |∏ i ∈ s, (moebius (g i) : ℝ)| ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, abs_mul]
    calc |(moebius (g i) : ℝ)| * |∏ j ∈ s, (moebius (g j) : ℝ)|
        ≤ 1 * 1 := mul_le_mul (abs_moebius_le_one (g i)) ih (abs_nonneg _) (by norm_num)
      _ = 1 := one_mul 1

private lemma moebius_eq_zero_of_not_separable {F : Type*} [Field F] [Finite F] {f : F[X]}
    (h : ¬ f.Separable) : moebius f = 0 := by
  have hnsq : ¬ Squarefree f := fun hsq ↦ h (PerfectField.separable_iff_squarefree.mpr hsq)
  exact moebius_of_not_squarefree hnsq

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
    congr 1
    dsimp [α]
    ring
  have hexp_pos : 0 < Real.exp (α * (D : ℝ)) := Real.exp_pos _
  have hlin : α * (D : ℝ) + 1 ≤ Real.exp (α * (D : ℝ)) := Real.add_one_le_exp (α * (D : ℝ))
  have hnum : (D : ℝ) + 1 ≤ (1 + 1 / α) * (α * (D : ℝ) + 1) := by
    have hmul : (1 + 1 / α) * (α * (D : ℝ) + 1) =
        α * (D : ℝ) + 1 + (D : ℝ) + 1 / α := by
      field_simp [hα.ne']
      ring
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
    · rw [hp0, Polynomial.natDegree_zero]
      exact hDpos
    · rw [Polynomial.degree_eq_natDegree hp0] at hp_deg
      exact WithBot.coe_lt_coe.mp hp_deg

end Helpers

/-! ## §2. Equivariant Sub-Fibre Freezing -/

section EquivariantFreezing

/-- If `f0 = r + fourPowComp w0` is NOT coprime to `R(X^2)` and `R ∣ Q_fr`, then
`moebius (r + fourPowComp (w0 + Q_fr * v)) = 0` for every `v : F[X]`. -/
private lemma moebius_eq_zero_of_not_isCoprime_powPart {F : Type*} [Field F] [Finite F] [CharP F 2]
    {r Q_fr w0 v : F[X]} (hB : oddPart r ≠ 0)
    (hR_dvd : powPart (C (oddPart r).leadingCoeff⁻¹ * oddPart r) ∣ Q_fr)
    (hncop : ¬ IsCoprime (r + fourPowComp w0)
      ((powPart (C (oddPart r).leadingCoeff⁻¹ * oddPart r)).comp (X ^ 2))) :
    moebius (r + fourPowComp (w0 + Q_fr * v)) = 0 := by
  apply moebius_eq_zero_of_not_separable
  intro hsep
  set B := oddPart r
  set c : F := B.leadingCoeff
  have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hB
  set B_mon := C c⁻¹ * B
  have hB_mon : B_mon.Monic := by
    rw [show B_mon = C c⁻¹ * B from rfl, mul_comm]
    exact Polynomial.monic_mul_leadingCoeff_inv hB
  set S := sqfPart B_mon
  set R := powPart B_mon
  have hB_eq : B = C c * S * R := by
    have hmul : S * R = B_mon := sqfPart_mul_powPart hB_mon
    rw [mul_assoc, hmul, show B_mon = C c⁻¹ * B from rfl, ← mul_assoc, ← map_mul,
      mul_inv_cancel₀ hc, map_one, one_mul]
  set f0 := r + fourPowComp w0
  set f_w := r + fourPowComp (w0 + Q_fr * v)
  have hderiv : Polynomial.derivative f_w = C c * S.comp (X ^ 2) * R.comp (X ^ 2) := by
    rw [derivative_eq_oddPart_comp_sq, oddPart_add_fourPowComp, show oddPart r = B from rfl,
      hB_eq, Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.C_comp]
  have hcop_fw_R : IsCoprime f_w (R.comp (X ^ 2)) := by
    have h1 : IsCoprime f_w (C c * S.comp (X ^ 2) * R.comp (X ^ 2)) := by
      rw [← hderiv]
      exact hsep
    exact (IsCoprime.mul_right_iff.mp h1).2
  have hR_dvd_sub : R.comp (X ^ 2) ∣ f0 - f_w := by
    have hR2 : (R.comp (X ^ 2)) ^ 2 ∣ fourPowComp (w0 + Q_fr * v) - fourPowComp w0 :=
      comp_X_sq_sq_dvd_fourPowComp_sub hR_dvd
    have hdiff : f0 - f_w = -(fourPowComp (w0 + Q_fr * v) - fourPowComp w0) := by
      simp only [f0, f_w]; ring
    rw [hdiff]
    exact ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hR2).neg_right
  exact hncop (isCoprime_of_dvd_sub hcop_fw_R hR_dvd_sub)

open Classical in
/-- Frobenius-equivariant refinement of `moebius_fourPower_subfibre_eq_psi2`, using canonical
`sqrtL` and exposing Frobenius equivariance of `u_val` and `γ_val`. -/
private theorem moebius_fourPower_subfibre_eq_psi2_equivariant
    {F L : Type*} [Field F] [Finite F] [CharP F 2]
    {a : ℕ} (hcard : Nat.card F = 2 ^ a) [Field L] [Algebra F L] [IsAlgClosed L]
    {r Q_fr w0 : F[X]} (hr : r.Monic) (hB : oddPart r ≠ 0)
    (hR_dvd : powPart (C (oddPart r).leadingCoeff⁻¹ * oddPart r) ∣ Q_fr)
    (hw0 : w0.degree < (((r.natDegree + 3) / 4 : ℕ) : WithBot ℕ))
    (hcop0 : IsCoprime (r + fourPowComp w0)
      ((powPart (C (oddPart r).leadingCoeff⁻¹ * oddPart r)).comp (X ^ 2))) :
    let B := oddPart r
    let B_mon := C B.leadingCoeff⁻¹ * B
    let S := sqfPart B_mon
    let D := (r.natDegree + 3) / 4
    let e_inf := if Even r.natDegree then r.natDegree / 2 - 1 - B.natDegree + 1 else 0
    let rootsS := (S.map (algebraMap F L)).roots.toFinset
    ∃ (ε : ℤ) (γ_val u_val : L → L),
      (ε = 1 ∨ ε = -1) ∧
      (S.map (algebraMap F L) = ∏ β ∈ rootsS, (X - C β) ∧ rootsS.card = S.natDegree) ∧
      (∀ β ∈ rootsS, (u_val β) ^ 2 = r.eval₂ (algebraMap F L) (sqrtL β)) ∧
      (∀ β ∈ rootsS, (γ_val β = 0 ↔ (Polynomial.hasseDeriv 2 r).eval₂ (algebraMap F L) (sqrtL β) = 0)) ∧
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
    rw [show B_mon = C c⁻¹ * B from rfl, mul_comm]
    exact Polynomial.monic_mul_leadingCoeff_inv hB
  set S := sqfPart B_mon
  set R := powPart B_mon
  have hS_mon : S.Monic := sqfPart_monic B_mon
  have hS_sqf : Squarefree S := sqfPart_squarefree B_mon
  have hcopSR : IsCoprime S R := isCoprime_sqfPart_powPart B_mon
  have hB_eq : B = C c * S * R := by
    have hmul : S * R = B_mon := sqfPart_mul_powPart hB_mon
    rw [mul_assoc, hmul, show B_mon = C c⁻¹ * B from rfl, ← mul_assoc, ← map_mul,
      mul_inv_cancel₀ hc, map_one, one_mul]
  set D := (r.natDegree + 3) / 4
  set e_inf := if Even r.natDegree then r.natDegree / 2 - 1 - B.natDegree + 1 else 0
  set rootsS := (S.map ι).roots.toFinset
  have hsplit_card := monic_squarefree_splits_finset (L := L) hS_mon hS_sqf
  have hsplitS : S.map ι = ∏ β ∈ rootsS, (X - C β) := hsplit_card.1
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
        intro γ hγm
        exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hγm).symm
      · intro γ _ hγβ
        rw [Polynomial.eval_mul, Polynomial.eval_prod]
        have hβ_er : β ∈ rootsS.erase γ := Finset.mem_erase.mpr ⟨hγβ.symm, hβ⟩
        rw [Finset.prod_eq_zero hβ_er (by simp), zero_mul]
      · intro hnot; exact absurd hβ hnot
    have hR_eval_ne : R.eval₂ ι β ≠ 0 := by
      obtain ⟨x, y, hxy⟩ := hcopSR
      have hev := congrArg (Polynomial.eval₂ ι β) hxy
      have hS0 : S.eval₂ ι β = 0 := by
        rw [← Polynomial.eval_map, hsplitS, Polynomial.eval_prod]
        exact Finset.prod_eq_zero hβ (by simp)
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_one, hS0,
        mul_zero, zero_add] at hev
      intro hR0
      rw [hR0, mul_zero] at hev
      exact zero_ne_one hev
    have hS0 : (S.map ι).eval β = 0 := by
      rw [hsplitS, Polynomial.eval_prod]
      exact Finset.prod_eq_zero hβ (by simp)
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
  set N12 := X ^ 3 * (Polynomial.hasseDeriv 2 r ^ 3 +
    f1 * Polynomial.hasseDeriv 2 r * Polynomial.hasseDeriv 3 r)
  set A_S := (S.comp (X ^ 2)) ^ 2
  set A_R := (C c * R.comp (X ^ 2)) ^ 2
  have hcop_AS_AR : IsCoprime A_S A_R :=
    IsCoprime.pow_left (IsCoprime.pow_right
      (IsCoprime.mul_right (isCoprime_C_right hc _) (isCoprime_comp_X_sq hcopSR)))
  have hcop_f0_AR : IsCoprime f0 A_R :=
    IsCoprime.pow_right (IsCoprime.mul_right (isCoprime_C_right hc f0) hcop0)
  have hVR0_ex : ∃ V_R0 : F[X], A_R ∣ f0 * A_S * V_R0 - N12 := by
    obtain ⟨x, y, hxy⟩ := (hcop_f0_AR.mul_left hcop_AS_AR).symm
    refine ⟨y * N12, -(x * N12), ?_⟩
    have hmul := congrArg (· * N12) hxy
    linear_combination hmul
  obtain ⟨V_R0, hVR0⟩ := hVR0_ex
  set const_F : F :=
    ((Nat.choose r.natDegree 2 + Nat.choose r.natDegree 4 : ℕ) : F) +
      resInfty N12 (f0 * f1 ^ 2) + resInfty V_R0 A_R
  let ε : ℤ := (-1 : ℤ) ^ r.natDegree * psi2 a const_F
  refine ⟨ε, γ_val, u_val, ?_, hsplit_card, fun β _ ↦ hu β, ?_, fun β _ ↦ hu_frob β,
    fun β _ ↦ hγ_frob β, ?_⟩
  · have h1 : (-1 : ℤ) ^ r.natDegree = 1 ∨ (-1 : ℤ) ^ r.natDegree = -1 := neg_one_pow_eq_or ℤ _
    have h2 : psi2 a const_F = 1 ∨ psi2 a const_F = -1 := psi2_eq_one_or_neg_one a const_F
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [ε, h1, h2]
  · intro β hβ
    have hf3 := hf3_ne β hβ
    constructor
    · intro h0
      have hsq := hγ β
      rw [h0, zero_pow (by decide : 2 ≠ 0), eq_comm, div_eq_zero_iff] at hsq
      rcases hsq with h3 | hden
      · exact eq_zero_of_pow_eq_zero h3
      · exact absurd hden (pow_ne_zero 2 hf3)
    · intro h0
      have hsq := hγ β
      rw [h0, zero_pow (by decide : 3 ≠ 0), zero_div] at hsq
      exact eq_zero_of_pow_eq_zero hsq
  · intro v hv
    set w := w0 + Q_fr * v
    set f_w := r + fourPowComp w
    have hw_deg : w.degree < (D : WithBot ℕ) := by
      have hle : ((D - e_inf : ℕ) : WithBot ℕ) ≤ (D : WithBot ℕ) := by
        exact_mod_cast Nat.sub_le D e_inf
      exact (Polynomial.degree_add_le _ _).trans_lt (max_lt hw0 (hv.trans_le hle))
    have hfw_mon_deg : f_w.Monic ∧ f_w.natDegree = r.natDegree :=
      monic_add_fourPowComp hr hw_deg
    have hf1_eq : f1 = C c * S.comp (X ^ 2) * R.comp (X ^ 2) := by
      rw [show f1 = Polynomial.hasseDeriv 1 r from rfl, Polynomial.hasseDeriv_one,
        derivative_eq_oddPart_comp_sq, show oddPart r = B from rfl, hB_eq,
        Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.C_comp]
    have hfw_deriv : Polynomial.derivative f_w = f1 := by
      rw [← Polynomial.hasseDeriv_one, hasseDeriv_one_add_fourPowComp]
    have hcop_fw_R : IsCoprime f_w (R.comp (X ^ 2)) := by
      have hR2 : (R.comp (X ^ 2)) ^ 2 ∣ f_w - f0 := by
        have hdiff : f_w - f0 = fourPowComp w - fourPowComp w0 := by
          simp only [f_w, f0, add_sub_add_left_eq_sub]
        rw [hdiff]
        exact comp_X_sq_sq_dvd_fourPowComp_sub hR_dvd
      exact isCoprime_of_dvd_sub hcop0 ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hR2)
    have hsep_iff : f_w.Separable ↔ ∀ β ∈ rootsS, w.eval₂ ι β + u_val β ≠ 0 := by
      rw [Polynomial.Separable, hfw_deriv, hf1_eq]
      have h1 : IsCoprime f_w (C c * S.comp (X ^ 2) * R.comp (X ^ 2)) ↔
          IsCoprime f_w (S.comp (X ^ 2)) := by
        rw [IsCoprime.mul_right_iff, IsCoprime.mul_right_iff]
        have hc_cop : IsCoprime f_w (C c) := isCoprime_C_right hc f_w
        simp [hc_cop, hcop_fw_R]
      rw [h1, isCoprime_iff_map (L := L)]
      have hS_comp_map : (S.comp (X ^ 2)).map ι = ∏ β ∈ rootsS, (X - C (sqrtL β)) ^ 2 := by
        rw [Polynomial.map_comp, hsplitS, Polynomial.map_pow, Polynomial.map_X, Polynomial.prod_comp]
        refine Finset.prod_congr rfl fun β _ ↦ ?_
        rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, CharTwo.sub_eq_add,
          CharTwo.sub_eq_add, CharTwo.add_sq, ← map_pow, sqrtL_sq β]
      rw [hS_comp_map, IsCoprime.prod_right_iff]
      refine forall₂_congr fun β _ ↦ ?_
      rw [IsCoprime.pow_right_iff (by decide : 0 < 2), isCoprime_X_sub_C_iff_eval_ne_zero,
        Polynomial.eval_map, Polynomial.eval₂_add, eval₂_fourPowComp,
        sqrtL_sq β, ← hu β, ← CharTwo.add_sq, add_comm, ne_eq, sq, mul_eq_zero, or_self]
    refine ⟨hfw_mon_deg, hsep_iff, ?_⟩
    intro hsep
    have hw_ne : ∀ β ∈ rootsS, w.eval₂ ι β + u_val β ≠ 0 := hsep_iff.mp hsep
    have hcop_fw_AS : IsCoprime f_w A_S := by
      have hS_cop : IsCoprime f_w (S.comp (X ^ 2)) := by
        have h1 : IsCoprime f_w (C c * S.comp (X ^ 2) * R.comp (X ^ 2)) := by
          rw [← hf1_eq, ← hfw_deriv]; exact hsep
        rw [IsCoprime.mul_right_iff, IsCoprime.mul_right_iff] at h1
        exact h1.1.2
      exact hS_cop.pow_right
    have hcop_fw_AR : IsCoprime f_w A_R :=
      IsCoprime.pow_right (IsCoprime.mul_right (isCoprime_C_right hc f_w) hcop_fw_R)
    have hf1sq_eq : f1 ^ 2 = A_S * A_R := by
      simp only [A_S, A_R, hf1_eq]
      ring
    obtain ⟨V, hV⟩ := exists_hasse_bezout_lift hsep
    have hV' : f1 ^ 2 ∣ f_w * V - N12 := by
      simpa only [hasseDeriv_one_add_fourPowComp, hasseDeriv_two_add_fourPowComp,
        hasseDeriv_three_add_fourPowComp] using hV
    have hVS_ex : ∃ V_S : F[X], A_S ∣ f_w * A_R * V_S - N12 := by
      obtain ⟨x, y, hxy⟩ := (hcop_fw_AS.mul_left hcop_AS_AR.symm).symm
      refine ⟨y * N12, -(x * N12), ?_⟩
      have hmul := congrArg (· * N12) hxy
      linear_combination hmul
    obtain ⟨V_S, hVS⟩ := hVS_ex
    have hVR_ex : ∃ V_R : F[X], A_R ∣ f_w * A_S * V_R - N12 := by
      obtain ⟨x, y, hxy⟩ := (hcop_fw_AR.mul_left hcop_AS_AR).symm
      refine ⟨y * N12, -(x * N12), ?_⟩
      have hmul := congrArg (· * N12) hxy
      linear_combination hmul
    obtain ⟨V_R, hVR⟩ := hVR_ex
    have hpf_V : resInfty V (f1 ^ 2) = resInfty V_S A_S + resInfty V_R A_R := by
      rw [hf1sq_eq]
      have hAS_ne : A_S ≠ 0 := ((monic_comp_X_sq hS_mon).pow 2).ne_zero
      have hAR_ne : A_R ≠ 0 := by
        have hRm : (R.comp (X ^ 2)).Monic := monic_comp_X_sq (powPart_monic B_mon)
        exact pow_ne_zero 2 (mul_ne_zero (Polynomial.C_ne_zero.mpr hc) hRm.ne_zero)
      have hAS_V : A_S ∣ A_R * V_S - V := by
        have h1 : A_S ∣ f_w * V - N12 := (dvd_mul_right A_S A_R).trans (hf1sq_eq ▸ hV')
        have h2 : A_S ∣ f_w * (A_R * V_S - V) := by
          have : f_w * (A_R * V_S - V) = (f_w * A_R * V_S - N12) - (f_w * V - N12) := by ring
          rw [this]
          exact dvd_sub hVS h1
        exact hcop_fw_AS.symm.dvd_of_dvd_mul_left h2
      have hAR_V : A_R ∣ A_S * V_R - V := by
        have h1 : A_R ∣ f_w * V - N12 := (dvd_mul_left A_R A_S).trans (hf1sq_eq ▸ hV')
        have h2 : A_R ∣ f_w * (A_S * V_R - V) := by
          have : f_w * (A_S * V_R - V) = (f_w * A_S * V_R - N12) - (f_w * V - N12) := by ring
          rw [this]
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
            apply hB
            ext j; simp [B, hr1, coeff_oddPart, Polynomial.coeff_one]
          rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
          intro j hj
          rw [coeff_oddPart]
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        set g := d - 1 - B.natDegree
        have hg : B.natDegree = d - 1 - g := by omega
        have he_inf_eq : e_inf = g + 1 := by
          have hdiv2 : r.natDegree / 2 = d := by omega
          simp [e_inf, show Even r.natDegree from ⟨d, hd⟩, hdiv2, g]
        have hdiff_eq : w - w0 = Q_fr * v := by simp [w]
        have hdiff_deg : (w - w0).degree < (((D - (g + 1) : ℕ) : WithBot ℕ)) := by
          rw [hdiff_eq, ← he_inf_eq]
          exact hv
        exact resInfty_N12_const_even hr hdeg2d hB hg hw_deg hw0 hdiff_deg
      · have hodd : Odd r.natDegree := Nat.not_even_iff_odd.mp heven
        have hD_odd : (r.natDegree - 1) / 4 + 1 = D := by
          rcases hodd with ⟨d, hd⟩
          omega
        have hw_odd : w.degree < (((r.natDegree - 1) / 4 + 1 : ℕ) : WithBot ℕ) := by
          rwa [hD_odd]
        have hw0_odd : w0.degree < (((r.natDegree - 1) / 4 + 1 : ℕ) : WithBot ℕ) := by
          rwa [hD_odd]
        rw [resInfty_N12_const_odd hr hodd hw_odd, resInfty_N12_const_odd hr hodd hw0_odd]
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
      apply ι.injective
      change ι (resInfty V_S A_S) = ι (sum_F ^ 2 + (y_F ^ 2 + y_F))
      rw [map_add, map_add, map_pow, map_pow, hsum_F, hy_F]
      exact hlocal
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
        const_F + (sum_F ^ 2 + (y_F ^ 2 + y_F)) := by
      simp only [const_F]; ring
    rw [harg,
      psi2_add a const_F _ (pow_two_pow_eq_self_of_card hcard _) (pow_two_pow_eq_self_of_card hcard _),
      psi2_add a (sum_F ^ 2) _ (pow_two_pow_eq_self_of_card hcard _) (pow_two_pow_eq_self_of_card hcard _),
      psi2_sq a sum_F (pow_two_pow_eq_self_of_card hcard _),
      psi2_artin_schreier a y_F (pow_two_pow_eq_self_of_card hcard _),
      mul_one, ← mul_assoc]

end EquivariantFreezing

/-! ## §3. Exact Four-Power Fibre Decomposition of `monicOfDegree F n` -/

section FourPowerDecomposition

variable {F : Type*} [Field F]

/-- Coefficient formula for `p.comp (X ^ 4)`. -/
private lemma coeff_comp_X_pow_four (p : F[X]) (k : ℕ) :
    (p.comp (X ^ 4)).coeff k = if 4 ∣ k then p.coeff (k / 4) else 0 := by
  have hcomp : p.comp (X ^ 4) = (p.comp (X ^ 2)).comp (X ^ 2) := by
    rw [Polynomial.comp_assoc]
    congr 1
    rw [Polynomial.pow_comp, Polynomial.X_comp]
    ring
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
        rintro ⟨m, hm⟩
        rcases he with ⟨j, rfl⟩
        exact h4 ⟨m, by omega⟩
      simp [hne2]
    · rfl

/-- Coefficient formula for `X ^ 2 * p.comp (X ^ 4)`. -/
private lemma coeff_X_sq_mul_comp_X_pow_four (p : F[X]) (k : ℕ) :
    (X ^ 2 * p.comp (X ^ 4)).coeff k =
      if 2 ≤ k ∧ 4 ∣ (k - 2) then p.coeff ((k - 2) / 4) else 0 := by
  rw [Polynomial.coeff_X_pow_mul']
  by_cases h2 : 2 ≤ k
  · simp only [h2, ↓reduceIte, true_and, coeff_comp_X_pow_four]
  · simp only [h2, ↓reduceIte, false_and]

/-- Coefficient formula for `X * B.comp (X ^ 2)`. -/
private lemma coeff_X_mul_comp_X_sq (B : F[X]) (k : ℕ) :
    (X * B.comp (X ^ 2)).coeff k = if Odd k then B.coeff ((k - 1) / 2) else 0 := by
  rcases k with _ | k
  · simp
  · rw [Polynomial.coeff_X_mul, coeff_comp_X_sq]
    have hodd : Odd (k + 1) ↔ Even k := by
      constructor
      · rintro ⟨m, hm⟩; exact ⟨m, by omega⟩
      · rintro ⟨m, hm⟩; exact ⟨m, by omega⟩
    simp only [hodd, Nat.add_sub_cancel]

/-- In characteristic 2, `hasseDeriv 2 (X ^ 2 * a₁.comp (X ^ 4)) = a₁.comp (X ^ 4)`. -/
private lemma hasseDeriv_two_X_sq_mul_comp_X_pow_four [CharP F 2] (a₁ : F[X]) :
    Polynomial.hasseDeriv 2 (X ^ 2 * a₁.comp (X ^ 4)) = a₁.comp (X ^ 4) := by
  rw [hasseDeriv_mul_two]
  have h1 : Polynomial.hasseDeriv 1 (X ^ 2 : F[X]) = 0 := by
    rw [Polynomial.hasseDeriv_one, Polynomial.derivative_X_pow]
    simp [CharTwo.two_eq_zero]
  have h2 : Polynomial.hasseDeriv 2 (X ^ 2 : F[X]) = 1 := by
    ext m
    rw [Polynomial.hasseDeriv_coeff, Polynomial.coeff_X_pow, Polynomial.coeff_one]
    rcases m with _ | m
    · simp
    · simp
  have hp2 : Polynomial.hasseDeriv 2 (a₁.comp (X ^ 4)) = 0 := by
    apply hasseDeriv_eq_zero_of_four_dvd_support _ (Or.inr (Or.inl rfl))
    intro m hm
    rw [coeff_comp_X_pow_four]
    simp [hm]
  rw [h1, h2, hp2]
  simp

/-- Canonical representative of a four-power fibre in `monicOfDegree F n`. -/
private noncomputable def fibreRep (n : ℕ) (B a₁ : F[X]) : F[X] :=
  (if Even n then X ^ n else 0) + X ^ 2 * a₁.comp (X ^ 4) + X * B.comp (X ^ 2)

/-- Domain of `B = oddPart f` for `f ∈ monicOfDegree F n`. -/
private def Bset (F : Type*) [Field F] (n : ℕ) : Set F[X] :=
  if Even n then {B : F[X] | B.degree < ((n / 2 : ℕ) : WithBot ℕ)}
  else monicOfDegree F ((n - 1) / 2)

/-- Domain of `a₁` (free degree-`(4j + 2)` coefficients) for `f ∈ monicOfDegree F n`. -/
private def A1set (F : Type*) [Field F] (n : ℕ) : Set F[X] :=
  {a₁ : F[X] | a₁.degree < (((n + 1) / 4 : ℕ) : WithBot ℕ)}

/-- Domain of `w` (free four-power variable) for `f ∈ monicOfDegree F n`. -/
private def Wset (F : Type*) [Field F] (n : ℕ) : Set F[X] :=
  {w : F[X] | w.degree < (((n + 3) / 4 : ℕ) : WithBot ℕ)}

private lemma Bset_finite [Finite F] (n : ℕ) : (Bset F n).Finite := by
  unfold Bset
  split_ifs
  · exact finite_degree_lt (n / 2)
  · exact monicOfDegree_finite ((n - 1) / 2)

private lemma A1set_finite [Finite F] (n : ℕ) : (A1set F n).Finite :=
  finite_degree_lt ((n + 1) / 4)

private lemma Wset_finite [Finite F] (n : ℕ) : (Wset F n).Finite :=
  finite_degree_lt ((n + 3) / 4)

private lemma ncard_Bset (n : ℕ) :
    Set.ncard (Bset F n) = Nat.card F ^ (if Even n then n / 2 else (n - 1) / 2) := by
  unfold Bset
  split_ifs
  · exact ncard_degree_lt (n / 2)
  · exact ncard_monicOfDegree ((n - 1) / 2)

private lemma ncard_A1set (n : ℕ) :
    Set.ncard (A1set F n) = Nat.card F ^ ((n + 1) / 4) :=
  ncard_degree_lt ((n + 1) / 4)

private lemma ncard_Wset (n : ℕ) :
    Set.ncard (Wset F n) = Nat.card F ^ ((n + 3) / 4) :=
  ncard_degree_lt ((n + 3) / 4)

private lemma ncard_Bset_mul_A1set_mul_Wset {n : ℕ} (hn : 1 ≤ n) :
    Set.ncard (Bset F n) * Set.ncard (A1set F n) * Set.ncard (Wset F n) = Nat.card F ^ n := by
  rw [ncard_Bset, ncard_A1set, ncard_Wset, ← pow_add, ← pow_add]
  congr 1
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have he : Even (2 * m) := ⟨m, by omega⟩
    simp only [he, ↓reduceIte]
    omega
  · have ho : ¬ Even (2 * m + 1) := by rintro ⟨k, hk⟩; omega
    simp only [ho, ↓reduceIte]
    omega

private lemma oddPart_fibreRep (n : ℕ) (B a₁ : F[X]) :
    oddPart (fibreRep n B a₁) = B := by
  ext j
  rw [coeff_oddPart, fibreRep, Polynomial.coeff_add, Polynomial.coeff_add,
    coeff_X_sq_mul_comp_X_pow_four, coeff_X_mul_comp_X_sq]
  have hodd : Odd (2 * j + 1) := ⟨j, rfl⟩
  have hnot4 : ¬ (2 ≤ 2 * j + 1 ∧ 4 ∣ (2 * j + 1 - 2)) := by
    rintro ⟨_, ⟨m, hm⟩⟩
    omega
  have hXn : (if Even n then (X ^ n : F[X]) else 0).coeff (2 * j + 1) = 0 := by
    split_ifs with he
    · rw [Polynomial.coeff_X_pow]
      rcases he with ⟨m, hm⟩
      simp [show 2 * j + 1 ≠ n by omega]
    · simp
  have hdiv : (2 * j + 1 - 1) / 2 = j := by omega
  rw [hXn, ite_eq_right hnot4, ite_eq_left hodd, hdiv, zero_add, zero_add]

private lemma fibreRep_add_fourPowComp_mem_monicOfDegree [CharP F 2] {n : ℕ} (hn : 1 ≤ n)
    {B a₁ w : F[X]} (hB : B ∈ Bset F n) (ha₁ : a₁ ∈ A1set F n) (hw : w ∈ Wset F n) :
    fibreRep n B a₁ + fourPowComp w ∈ monicOfDegree F n := by
  have ha₁_zero : ∀ j, (n + 1) / 4 ≤ j → a₁.coeff j = 0 := fun j hj ↦
    Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le ha₁ (Nat.cast_le.mpr hj))
  have hw_zero : ∀ j, (n + 3) / 4 ≤ j → w.coeff j = 0 := fun j hj ↦
    Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hw (Nat.cast_le.mpr hj))
  set f : F[X] := fibreRep n B a₁ + fourPowComp w
  have hf_coeff : ∀ k, f.coeff k =
      (if Even n then (X ^ n : F[X]) else 0).coeff k +
        (if 2 ≤ k ∧ 4 ∣ (k - 2) then a₁.coeff ((k - 2) / 4) else 0) +
        (if Odd k then B.coeff ((k - 1) / 2) else 0) +
        (if 4 ∣ k then (w.coeff (k / 4)) ^ 2 else 0) := fun k ↦ by
    simp only [f, fibreRep, Polynomial.coeff_add, coeff_X_sq_mul_comp_X_pow_four,
      coeff_X_mul_comp_X_sq, coeff_fourPowComp]
  have hf_n : f.coeff n = 1 := by
    rw [hf_coeff n]
    by_cases he : Even n
    · have hnotOdd : ¬ Odd n := Nat.not_odd_iff_even.mpr he
      have h1 : (if Even n then (X ^ n : F[X]) else 0).coeff n = 1 := by simp [he]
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
      have hB_mon : B ∈ monicOfDegree F ((n - 1) / 2) := by
        simpa [Bset, he] using hB
      have h1 : (if Even n then (X ^ n : F[X]) else 0).coeff n = 0 := by simp [he]
      have h2 : ¬ (2 ≤ n ∧ 4 ∣ (n - 2)) := by
        rintro ⟨_, ⟨m, hm⟩⟩
        rcases ho with ⟨r, hr⟩
        omega
      have h4 : ¬ 4 ∣ n := by
        rintro ⟨m, hm⟩
        rcases ho with ⟨r, hr⟩
        omega
      have h3 : B.coeff ((n - 1) / 2) = 1 := by
        rw [← hB_mon.2]
        exact hB_mon.1.leadingCoeff
      simp [h1, h2, ho, h3, h4]
  have hf_gt : ∀ k, n < k → f.coeff k = 0 := fun k hk ↦ by
    rw [hf_coeff k]
    have h1 : (if Even n then (X ^ n : F[X]) else 0).coeff k = 0 := by
      split_ifs with he
      · rw [Polynomial.coeff_X_pow]
        simp [show k ≠ n by omega]
      · simp
    have h2 : (if 2 ≤ k ∧ 4 ∣ (k - 2) then a₁.coeff ((k - 2) / 4) else 0) = 0 := by
      split_ifs with h
      · exact ha₁_zero _ (by omega)
      · rfl
    have h3 : (if Odd k then B.coeff ((k - 1) / 2) else 0) = 0 := by
      split_ifs with ho
      · by_cases he : Even n
        · have hBdeg : B.degree < ((n / 2 : ℕ) : WithBot ℕ) := by simpa [Bset, he] using hB
          exact Polynomial.coeff_eq_zero_of_degree_lt
            (lt_of_lt_of_le hBdeg (Nat.cast_le.mpr (by rcases he with ⟨m, hm⟩; rcases ho with ⟨r, hr⟩; omega)))
        · have hBmon : B ∈ monicOfDegree F ((n - 1) / 2) := by simpa [Bset, he] using hB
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
  refine ⟨?_, hdeg⟩
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hf_n]

private lemma fibreRep_mem_monicOfDegree [CharP F 2] {n : ℕ} (hn : 1 ≤ n)
    {B a₁ : F[X]} (hB : B ∈ Bset F n) (ha₁ : a₁ ∈ A1set F n) :
    fibreRep n B a₁ ∈ monicOfDegree F n := by
  have h0 : (0 : F[X]) ∈ Wset F n := by
    change (0 : F[X]).degree < (((n + 3) / 4 : ℕ) : WithBot ℕ)
    rw [Polynomial.degree_zero]
    exact WithBot.bot_lt_coe _
  simpa using fibreRep_add_fourPowComp_mem_monicOfDegree hn hB ha₁ h0

private lemma fibreRep_add_fourPowComp_injective [CharP F 2] (n : ℕ) :
    Function.Injective (fun p : F[X] × F[X] × F[X] ↦ fibreRep n p.1 p.2.1 + fourPowComp p.2.2) := by
  rintro ⟨B₁, a₁, w₁⟩ ⟨B₂, a₂, w₂⟩ heq
  dsimp only at heq
  have hB : B₁ = B₂ := by
    have hodd := congrArg oddPart heq
    simpa only [oddPart_add_fourPowComp, oddPart_fibreRep] using hodd
  subst hB
  have hcancel : X ^ 2 * a₁.comp (X ^ 4) + fourPowComp w₁ =
      X ^ 2 * a₂.comp (X ^ 4) + fourPowComp w₂ := by
    simp only [fibreRep] at heq
    linear_combination heq
  have ha : a₁ = a₂ := by
    ext j
    have hc := congrArg (fun p : F[X] ↦ p.coeff (4 * j + 2)) hcancel
    simp only [Polynomial.coeff_add, coeff_X_sq_mul_comp_X_pow_four, coeff_fourPowComp] at hc
    have h2 : 2 ≤ 4 * j + 2 ∧ 4 ∣ (4 * j + 2 - 2) := ⟨by omega, ⟨j, by omega⟩⟩
    have hn4 : ¬ 4 ∣ (4 * j + 2) := by rintro ⟨m, hm⟩; omega
    have hdiv : (4 * j + 2 - 2) / 4 = j := by omega
    simpa [h2, hn4, hdiv] using hc
  subst ha
  have hw : w₁ = w₂ := by
    ext j
    have hc := congrArg (fun p : F[X] ↦ p.coeff (4 * j)) hcancel
    simp only [Polynomial.coeff_add, coeff_X_sq_mul_comp_X_pow_four,
      coeff_fourPowComp_four_mul] at hc
    have hsq : (w₁.coeff j) ^ 2 = (w₂.coeff j) ^ 2 := add_left_cancel hc
    exact sq_injective_char2 hsq
  subst hw
  rfl

open Classical in
/-- Exact triple sum decomposition of `monicOfDegree F n` into `(B, a₁, w)`. -/
private lemma sum_monicOfDegree_eq_triple_sum [Finite F] [CharP F 2] {n : ℕ} (hn : 1 ≤ n)
    {M : Type*} [AddCommMonoid M] (g : F[X] → M) :
    ∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset, g f =
      ∑ B ∈ (Bset_finite (F := F) n).toFinset,
        ∑ a₁ ∈ (A1set_finite (F := F) n).toFinset,
          ∑ w ∈ (Wset_finite (F := F) n).toFinset,
            g (fibreRep n B a₁ + fourPowComp w) := by
  set Bfin := (Bset_finite (F := F) n).toFinset
  set Afin := (A1set_finite (F := F) n).toFinset
  set Wfin := (Wset_finite (F := F) n).toFinset
  set Mfin := (monicOfDegree_finite (F := F) n).toFinset
  let Φ : F[X] × F[X] × F[X] → F[X] := fun p ↦ fibreRep n p.1 p.2.1 + fourPowComp p.2.2
  have himg_eq : (Bfin ×ˢ (Afin ×ˢ Wfin)).image Φ = Mfin := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro f hf
      obtain ⟨⟨B, a₁, w⟩, hp, rfl⟩ := Finset.mem_image.mp hf
      simp only [Finset.mem_product, Bfin, Afin, Wfin, Set.Finite.mem_toFinset] at hp
      exact (Set.Finite.mem_toFinset _).mpr
        (fibreRep_add_fourPowComp_mem_monicOfDegree hn hp.1 hp.2.1 hp.2.2)
    · rw [Finset.card_image_of_injective _ (fibreRep_add_fourPowComp_injective n),
        Finset.card_product, Finset.card_product]
      have hcardM : Mfin.card = Nat.card F ^ n := by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_monicOfDegree]
      have hcardB : Bfin.card = Set.ncard (Bset F n) := by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
      have hcardA : Afin.card = Set.ncard (A1set F n) := by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
      have hcardW : Wfin.card = Set.ncard (Wset F n) := by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
      rw [hcardM, hcardB, hcardA, hcardW, ← mul_assoc, ncard_Bset_mul_A1set_mul_Wset hn]
  rw [← himg_eq,
    Finset.sum_image (fun p₁ _ p₂ _ h ↦ fibreRep_add_fourPowComp_injective n h),
    Finset.sum_product]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  rw [Finset.sum_product]

end FourPowerDecomposition

/-! ## §4. Coset Partition of `Wset` and Single-Coset Artin–Schreier Cancellation -/

section CosetAndActiveClusters

variable {F : Type*} [Field F]

/-- Base representative `w0 = w_rem + Q_fr * (X ^ D' * q_top)` of a `Q_fr`-coset. -/
private noncomputable def cosetBase (Q_fr : F[X]) (D' : ℕ) (p : F[X] × F[X]) : F[X] :=
  p.1 + Q_fr * (X ^ D' * p.2)

private lemma degree_cosetBase_lt {Q_fr : F[X]} (hQ : Q_fr.Monic)
    {e_inf_max D' D : ℕ} (hsum : Q_fr.natDegree + e_inf_max + D' = D)
    {p : F[X] × F[X]}
    (hp1 : p.1.degree < (Q_fr.natDegree : ℕ))
    (hp2 : p.2.degree < (e_inf_max : ℕ)) :
    (cosetBase Q_fr D' p).degree < (D : ℕ) := by
  unfold cosetBase
  have h1 : p.1.degree < ((D : ℕ) : WithBot ℕ) :=
    lt_of_lt_of_le hp1 (Nat.cast_le.mpr (by omega))
  have h2 : (Q_fr * (X ^ D' * p.2)).degree < ((D : ℕ) : WithBot ℕ) := by
    by_cases hp20 : p.2 = 0
    · simp only [hp20, mul_zero, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe D
    · have hne : Q_fr * (X ^ D' * p.2) ≠ 0 :=
        mul_ne_zero hQ.ne_zero (mul_ne_zero (pow_ne_zero D' Polynomial.X_ne_zero) hp20)
      rw [Polynomial.degree_eq_natDegree hne]
      rw [Polynomial.degree_eq_natDegree hp20] at hp2
      have hp2_nat : p.2.natDegree < e_inf_max := WithBot.coe_lt_coe.mp hp2
      have hdeg : (Q_fr * (X ^ D' * p.2)).natDegree = Q_fr.natDegree + D' + p.2.natDegree := by
        rw [Polynomial.natDegree_mul hQ.ne_zero (mul_ne_zero (pow_ne_zero D' Polynomial.X_ne_zero) hp20),
          Polynomial.natDegree_mul (pow_ne_zero D' Polynomial.X_ne_zero) hp20,
          Polynomial.natDegree_X_pow]
        omega
      rw [hdeg]
      exact_mod_cast (show Q_fr.natDegree + D' + p.2.natDegree < D by omega)
  exact (Polynomial.degree_add_le _ _).trans_lt (max_lt h1 h2)

private lemma degree_mul_lt_of_monic {Q_fr v : F[X]} (hQ : Q_fr.Monic) {D' : ℕ}
    (hv : v.degree < (D' : ℕ)) :
    (Q_fr * v).degree < ((Q_fr.natDegree + D' : ℕ) : WithBot ℕ) := by
  by_cases hv0 : v = 0
  · simp only [hv0, mul_zero, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe _
  · have hne : Q_fr * v ≠ 0 := mul_ne_zero hQ.ne_zero hv0
    rw [Polynomial.degree_eq_natDegree hne, Polynomial.natDegree_mul hQ.ne_zero hv0]
    rw [Polynomial.degree_eq_natDegree hv0] at hv
    have hv_nat : v.natDegree < D' := WithBot.coe_lt_coe.mp hv
    exact_mod_cast (show Q_fr.natDegree + v.natDegree < Q_fr.natDegree + D' by omega)

open Classical in
/-- Exact partition of `{w | w.degree < D}` into `Q_fr`-cosets `cosetBase Q_fr D' p + Q_fr * v`. -/
private lemma sum_degree_lt_eq_coset_sum [Finite F] {Q_fr : F[X]} (hQ : Q_fr.Monic)
    {e_inf_max D' D : ℕ} (hsum : Q_fr.natDegree + e_inf_max + D' = D)
    {M : Type*} [AddCommMonoid M] (g : F[X] → M) :
    ∑ w ∈ (finite_degree_lt (F := F) D).toFinset, g w =
      ∑ p ∈ (finite_degree_lt (F := F) Q_fr.natDegree).toFinset ×ˢ
            (finite_degree_lt (F := F) e_inf_max).toFinset,
        ∑ v ∈ (finite_degree_lt (F := F) D').toFinset,
          g (cosetBase Q_fr D' p + Q_fr * v) := by
  set Wrem := (finite_degree_lt (F := F) Q_fr.natDegree).toFinset
  set Qtop := (finite_degree_lt (F := F) e_inf_max).toFinset
  set W0 := Wrem ×ˢ Qtop
  set Vfin := (finite_degree_lt (F := F) D').toFinset
  set Wfin := (finite_degree_lt (F := F) D).toFinset
  let Ψ : (F[X] × F[X]) × F[X] → F[X] := fun x ↦ cosetBase Q_fr D' x.1 + Q_fr * x.2
  have hinj : Set.InjOn Ψ (W0 ×ˢ Vfin : Finset _) := by
    rintro ⟨⟨r₁, q₁⟩, v₁⟩ h₁ ⟨⟨r₂, q₂⟩, v₂⟩ h₂ heq
    simp only [Finset.mem_coe, Finset.mem_product, W0, Wrem, Qtop, Vfin,
      Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h₁ h₂
    dsimp only [Ψ, cosetBase] at heq
    have hrem_eq : r₁ - r₂ = Q_fr * (X ^ D' * q₂ + v₂ - (X ^ D' * q₁ + v₁)) := by
      linear_combination heq
    have hr_zero : r₁ - r₂ = 0 := by
      by_contra hne
      have hlt : (r₁ - r₂).degree < Q_fr.degree := by
        rw [Polynomial.degree_eq_natDegree hQ.ne_zero]
        exact (Polynomial.degree_sub_le r₁ r₂).trans_lt (max_lt h₁.1.1 h₂.1.1)
      have hdvd : Q_fr ∣ r₁ - r₂ := ⟨_, hrem_eq⟩
      exact not_le_of_gt hlt (Polynomial.degree_le_of_dvd hdvd hne)
    have hr : r₁ = r₂ := sub_eq_zero.mp hr_zero
    subst hr
    have hmul_eq : Q_fr * (X ^ D' * q₁ + v₁) = Q_fr * (X ^ D' * q₂ + v₂) := by
      linear_combination heq
    have hq_add : X ^ D' * q₁ + v₁ = X ^ D' * q₂ + v₂ := mul_left_cancel₀ hQ.ne_zero hmul_eq
    have hv_eq : v₁ - v₂ = X ^ D' * (q₂ - q₁) := by linear_combination hq_add
    have hv_zero : v₁ - v₂ = 0 := by
      by_contra hne
      have hlt : (v₁ - v₂).degree < (X ^ D' : F[X]).degree := by
        rw [Polynomial.degree_X_pow]
        exact (Polynomial.degree_sub_le v₁ v₂).trans_lt (max_lt h₁.2 h₂.2)
      have hdvd : (X ^ D' : F[X]) ∣ v₁ - v₂ := ⟨_, hv_eq⟩
      exact not_le_of_gt hlt (Polynomial.degree_le_of_dvd hdvd hne)
    have hv : v₁ = v₂ := sub_eq_zero.mp hv_zero
    subst hv
    have hq_mul : X ^ D' * q₁ = X ^ D' * q₂ := by linear_combination hq_add
    have hq : q₁ = q₂ := mul_left_cancel₀ (pow_ne_zero D' Polynomial.X_ne_zero) hq_mul
    subst hq
    rfl
  have himg_eq : (W0 ×ˢ Vfin).image Ψ = Wfin := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro w hw
      obtain ⟨⟨p, v⟩, hpv, rfl⟩ := Finset.mem_image.mp hw
      simp only [Finset.mem_product, W0, Wrem, Qtop, Vfin,
        Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hpv
      rw [Set.Finite.mem_toFinset]
      change (cosetBase Q_fr D' p + Q_fr * v).degree < (D : ℕ)
      have h1 : (cosetBase Q_fr D' p).degree < (D : ℕ) :=
        degree_cosetBase_lt hQ hsum hpv.1.1 hpv.1.2
      have h2 : (Q_fr * v).degree < (D : ℕ) :=
        lt_of_lt_of_le (degree_mul_lt_of_monic hQ hpv.2) (Nat.cast_le.mpr (by omega))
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

open Classical in
/-- Single-coset Artin–Schreier cancellation bound for a good `(B, a₁)` fibre and base `w0`. -/
private lemma coset_sum_bound_of_vandermonde_bound {a : ℕ} (ha : a ≠ 0)
    (hAS : VandermondeASBound a)
    {k : ℕ} (hk : 1 ≤ k) {h : Fin k → (GaloisField 2 a)[X]} (hh_inj : Function.Injective h)
    {n : ℕ} (hn : 4 ≤ n) (hh_deg : ∀ i : Fin k, (h i).degree < (n : ℕ))
    {t : ℕ}
    {B a₁ : (GaloisField 2 a)[X]}
    (hB_mem : B ∈ Bset (GaloisField 2 a) n) (ha₁_mem : a₁ ∈ A1set (GaloisField 2 a) n)
    (hsmall : 2 * t + (∑ j ∈ Finset.univ.erase (⟨0, hk⟩ : Fin k),
      (h ⟨0, hk⟩ - h j).natDegree) + 3 < (n + 3) / 4)
    (hB_good : ∑ i : Fin k, deficitPow ((n - 1) / 2) (B + oddPart (h i)) < t)
    (ha₁_good :
      let F := GaloisField 2 a
      let L := AlgebraicClosure F
      let ι : F →+* L := algebraMap F L
      let B0 := B + oddPart (h ⟨0, hk⟩)
      let S0 := sqfPart (C B0.leadingCoeff⁻¹ * B0)
      let rootsS0 := (S0.map ι).roots.toFinset
      (rootsS0.filter fun β ↦
        (Polynomial.hasseDeriv 2 (fibreRep n B a₁ + h ⟨0, hk⟩)).eval₂ ι (sqrtL β) = 0).card <
        (n + 3) / 4 - (2 * t + (∑ j ∈ Finset.univ.erase (⟨0, hk⟩ : Fin k),
          (h ⟨0, hk⟩ - h j).natDegree) + 3))
    {Q_fr w0 : (GaloisField 2 a)[X]}
    (hQ_eq : Q_fr = ∏ i : Fin k,
      powPart (C (B + oddPart (h i)).leadingCoeff⁻¹ * (B + oddPart (h i))))
    {e_inf_max D' : ℕ}
    (he_max : e_inf_max = Finset.univ.sup (fun i : Fin k ↦
      if Even n then n / 2 - 1 - (B + oddPart (h i)).natDegree + 1 else 0))
    (hD'_eq : D' = (n + 3) / 4 - e_inf_max - Q_fr.natDegree)
    (hsum_D : Q_fr.natDegree + e_inf_max + D' = (n + 3) / 4)
    (hD'_pos : 1 ≤ D')
    (hw0 : w0.degree < (((n + 3) / 4 : ℕ) : WithBot ℕ)) :
    ∃ K : ℕ, K ≤ 2 * k * ((n + 3) / 4) ∧
      |(∑ v ∈ (finite_degree_lt (F := GaloisField 2 a) D').toFinset,
          ∏ i : Fin k,
            (moebius (fibreRep n B a₁ + h i + fourPowComp (w0 + Q_fr * v)) : ℝ))| ≤
        (∑ r ∈ Finset.range (D' + 1), (2 : ℝ) ^ r * (Nat.choose K r : ℝ)) *
          ((2 ^ a : ℕ) : ℝ) ^ (((D' : ℝ) + 1) / 2) := by
  let F := GaloisField 2 a
  let : Fintype F := Fintype.ofFinite F
  let L := AlgebraicClosure F
  let ι : F →+* L := algebraMap F L
  have : CharP L 2 := charP_two_of_algebra' F
  have hcard : Nat.card F = 2 ^ a := GaloisField.card 2 a ha
  set D : ℕ := (n + 3) / 4
  set d : ℕ := (n - 1) / 2
  set i0 : Fin k := ⟨0, hk⟩
  set C_h : ℕ := ∑ j ∈ Finset.univ.erase i0, (h i0 - h j).natDegree
  set r : F[X] := fibreRep n B a₁
  have hr_mon : r ∈ monicOfDegree F n := fibreRep_mem_monicOfDegree (by omega) hB_mem ha₁_mem
  let r_i : Fin k → F[X] := fun i ↦ r + h i
  let B_i : Fin k → F[X] := fun i ↦ B + oddPart (h i)
  let B_mon : Fin k → F[X] := fun i ↦ C (B_i i).leadingCoeff⁻¹ * B_i i
  let S_i : Fin k → F[X] := fun i ↦ sqfPart (B_mon i)
  let R_i : Fin k → F[X] := fun i ↦ powPart (B_mon i)
  let e_inf : Fin k → ℕ := fun i ↦ if Even n then n / 2 - 1 - (B_i i).natDegree + 1 else 0
  let rootsS : Fin k → Finset L := fun i ↦ ((S_i i).map ι).roots.toFinset
  have hri_mon : ∀ i : Fin k, r_i i ∈ monicOfDegree F n := fun i ↦ by
    have hdegr : r.degree = (n : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree hr_mon.1.ne_zero, hr_mon.2]
    have hlt : (h i).degree < r.degree := (hh_deg i).trans_eq hdegr.symm
    have hm : (r + h i).Monic := hr_mon.1.add_of_left hlt
    have hd : (r + h i).natDegree = n := by
      have h1 : ((r + h i).natDegree : WithBot ℕ) = (n : WithBot ℕ) := by
        rw [← Polynomial.degree_eq_natDegree hm.ne_zero,
          Polynomial.degree_add_eq_left_of_degree_lt hlt, hdegr]
      exact WithBot.coe_injective h1
    exact ⟨hm, hd⟩
  have hri_odd : ∀ i : Fin k, oddPart (r_i i) = B_i i := fun i ↦ by
    simp only [r_i, B_i, r, oddPart_add, oddPart_fibreRep]
  have hd_ge : 2 * D - 2 ≤ d := by omega
  have hd_le : d ≤ 2 * D := by omega
  have ht_le_d : t ≤ d := by omega
  have hB_good' : ∑ i : Fin k, deficitPow d (B_i i) < t := hB_good
  have hBi_ne : ∀ i : Fin k, B_i i ≠ 0 := fun i ↦ by
    intro h0
    have hle : deficitPow d (B_i i) ≤ ∑ j : Fin k, deficitPow d (B_i j) :=
      Finset.single_le_sum (f := fun j : Fin k ↦ deficitPow d (B_i j))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    rw [h0, deficitPow_zero] at hle
    omega
  have hBmon_mon : ∀ i : Fin k, (B_mon i).Monic := fun i ↦ by
    dsimp [B_mon]
    rw [mul_comm]
    exact Polynomial.monic_mul_leadingCoeff_inv (hBi_ne i)
  have hBi_deg_le : ∀ i : Fin k, (B_i i).natDegree ≤ d := fun i ↦ by
    have hri := hri_mon i
    rw [← hri_odd i]
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [coeff_oddPart]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hri.2]; omega)
  have hR_dvd : ∀ i : Fin k, R_i i ∣ Q_fr := fun i ↦ by
    rw [hQ_eq]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have hQ_mon : Q_fr.Monic := by
    rw [hQ_eq]
    exact Polynomial.monic_prod_of_monic _ _ fun i _ ↦ powPart_monic _
  have hV_deg_bound : ∀ (i : Fin k) (v : F[X]), v.degree < (D' : ℕ) →
      (Q_fr * v).degree < (((D - e_inf i : ℕ) : WithBot ℕ)) := fun i v hv ↦ by
    have hei : e_inf i ≤ e_inf_max := by
      rw [he_max]
      exact Finset.le_sup (f := e_inf) (Finset.mem_univ i)
    have hlt := degree_mul_lt_of_monic hQ_mon hv
    exact lt_of_lt_of_le hlt (Nat.cast_le.mpr (by omega))
  -- Case 1: some shift `i` fails coprimality with `R_i(X^2)` at `w0`.
  by_cases hcop_all : ∀ i : Fin k, IsCoprime (r_i i + fourPowComp w0) ((R_i i).comp (X ^ 2))
  swap
  · push Not at hcop_all
    obtain ⟨i_bad, hi_bad⟩ := hcop_all
    refine ⟨0, Nat.zero_le _, ?_⟩
    have hsum0 : (∑ v ∈ (finite_degree_lt (F := F) D').toFinset,
        ∏ i : Fin k, (moebius (r_i i + fourPowComp (w0 + Q_fr * v)) : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      refine Finset.prod_eq_zero (Finset.mem_univ i_bad) ?_
      have h0 : moebius (r_i i_bad + fourPowComp (w0 + Q_fr * v)) = 0 := by
        apply moebius_eq_zero_of_not_isCoprime_powPart (Q_fr := Q_fr)
        · rw [hri_odd i_bad]; exact hBi_ne i_bad
        · rw [hri_odd i_bad]; exact hR_dvd i_bad
        · rw [hri_odd i_bad]; exact hi_bad
      simp [h0]
    rw [hsum0, abs_zero]
    positivity
  -- Case 2: all shifts are coprime to `R_i(X^2)` at `w0`. Apply equivariant freezing to each `i`.
  have hfreeze : ∀ i : Fin k,
      ∃ (ε : ℤ) (γ_val u_val : L → L),
        (ε = 1 ∨ ε = -1) ∧
        ((S_i i).map ι = ∏ β ∈ rootsS i, (X - C β) ∧ (rootsS i).card = (S_i i).natDegree) ∧
        (∀ β ∈ rootsS i, (u_val β) ^ 2 = (r_i i).eval₂ ι (sqrtL β)) ∧
        (∀ β ∈ rootsS i, (γ_val β = 0 ↔ (Polynomial.hasseDeriv 2 (r_i i)).eval₂ ι (sqrtL β) = 0)) ∧
        (∀ β ∈ rootsS i, (u_val β) ^ (2 ^ a) = u_val (β ^ (2 ^ a))) ∧
        (∀ β ∈ rootsS i, (γ_val β) ^ (2 ^ a) = γ_val (β ^ (2 ^ a))) ∧
        ∀ v : F[X], (Q_fr * v).degree < (((D - e_inf i : ℕ) : WithBot ℕ)) →
          let w := w0 + Q_fr * v
          let f_w := r_i i + fourPowComp w
          (f_w.Monic ∧ f_w.natDegree = (r_i i).natDegree) ∧
          (f_w.Separable ↔ ∀ β ∈ rootsS i, w.eval₂ ι β + u_val β ≠ 0) ∧
          (f_w.Separable → ∃ sum_F : F,
            ι sum_F = ∑ β ∈ rootsS i, γ_val β / (w.eval₂ ι β + u_val β) ∧
            moebius f_w = ε * psi2 a sum_F) := fun i ↦ by
    have hres := moebius_fourPower_subfibre_eq_psi2_equivariant (L := L) (Q_fr := Q_fr)
      hcard (hri_mon i).1
      (by rw [hri_odd i]; exact hBi_ne i)
      (by rw [hri_odd i]; exact hR_dvd i)
      (by rw [(hri_mon i).2]; exact hw0)
      (by rw [hri_odd i]; exact hcop_all i)
    simpa only [hri_odd i, (hri_mon i).2, S_i, B_mon, D, e_inf, rootsS, ι] using hres
  choose ε_i γ_i u_i hε_pm hsplit_card hu_sq hγ_zero hu_frob hγ_frob hsubfibre using hfreeze
  -- Split `rootsS i` into `rootsFixed i` (`Q_fr(β) = 0`) and `rootsFree i` (`Q_fr(β) ≠ 0`).
  let rootsFixed : Fin k → Finset L := fun i ↦ (rootsS i).filter (fun β ↦ Q_fr.eval₂ ι β = 0)
  let rootsFree : Fin k → Finset L := fun i ↦ (rootsS i).filter (fun β ↦ Q_fr.eval₂ ι β ≠ 0)
  -- Subcase 2a: some fixed root vanishes at `w0`.
  by_cases hfixed_ne : ∀ i : Fin k, ∀ β ∈ rootsFixed i, w0.eval₂ ι β + u_i i β ≠ 0
  swap
  · push Not at hfixed_ne
    obtain ⟨i_bad, β_bad, hβ_fix, hβ_zero⟩ := hfixed_ne
    have hβ_S : β_bad ∈ rootsS i_bad := (Finset.mem_filter.mp hβ_fix).1
    have hQ0 : Q_fr.eval₂ ι β_bad = 0 := (Finset.mem_filter.mp hβ_fix).2
    refine ⟨0, Nat.zero_le _, ?_⟩
    have hsum0 : (∑ v ∈ (finite_degree_lt (F := F) D').toFinset,
        ∏ i : Fin k, (moebius (r_i i + fourPowComp (w0 + Q_fr * v)) : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have hv_deg : v.degree < (D' : ℕ) :=
        (Set.Finite.mem_toFinset (finite_degree_lt (F := F) D')).mp hv
      refine Finset.prod_eq_zero (Finset.mem_univ i_bad) ?_
      have hsep_iff := (hsubfibre i_bad v (hV_deg_bound i_bad v hv_deg)).2.1
      have hnotsep : ¬ (r_i i_bad + fourPowComp (w0 + Q_fr * v)).Separable := by
        intro hsep
        have hne := hsep_iff.mp hsep β_bad hβ_S
        have heval : (w0 + Q_fr * v).eval₂ ι β_bad + u_i i_bad β_bad = 0 := by
          rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hQ0, zero_mul, add_zero]
          exact hβ_zero
        exact hne heval
      simp [moebius_eq_zero_of_not_separable hnotsep]
    rw [hsum0, abs_zero]
    positivity
  -- Subcase 2b: all fixed roots are non-vanishing. Extract Frobenius-fixed constant `c_fixed ∈ F`.
  let fixedSum : Fin k → L := fun i ↦
    ∑ β ∈ rootsFixed i, γ_i i β / (w0.eval₂ ι β + u_i i β)
  have hfixed_frob : (∑ i : Fin k, fixedSum i) ^ (2 ^ a) = ∑ i : Fin k, fixedSum i := by
    rw [sum_pow_two_pow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine sum_pow_two_pow_eq_self_of_equivariant a ?_ _ fun β hβ ↦ ?_
    · intro β hβ
      have hβS : β ∈ rootsS i := (Finset.mem_filter.mp hβ).1
      have hQ0 : Q_fr.eval₂ ι β = 0 := (Finset.mem_filter.mp hβ).2
      refine Finset.mem_filter.mpr ⟨frob_mem_roots_toFinset hcard (sqfPart_monic _).ne_zero hβS, ?_⟩
      rw [eval₂_pow_two_pow hcard, hQ0, zero_pow (pow_ne_zero a (by norm_num : (2 : ℕ) ≠ 0))]
    · have hβS : β ∈ rootsS i := (Finset.mem_filter.mp hβ).1
      rw [div_pow, add_pow_two_pow, hγ_frob i β hβS, ← eval₂_pow_two_pow hcard, hu_frob i β hβS]
  obtain ⟨c_fixed, hc_fixed⟩ := exists_algebraMap_of_pow_two_pow_eq' hcard hfixed_frob
  -- Package all free poles `(i, β)` (`β ∈ rootsFree i`) into `Fin K`.
  let IdxFin : Finset (Fin k × L) :=
    (Finset.univ : Finset (Fin k)).biUnion fun i ↦ (rootsFree i).image (fun β ↦ (i, β))
  let K : ℕ := IdxFin.card
  have hK_card : Fintype.card IdxFin = K := Fintype.card_coe IdxFin
  let eIdx : Fin K ≃ {p : Fin k × L // p ∈ IdxFin} :=
    (finCongr hK_card.symm).trans (Fintype.equivFin {p : Fin k × L // p ∈ IdxFin}).symm
  have hmem_IdxFin : ∀ p : Fin k × L, p ∈ IdxFin ↔ p.2 ∈ rootsFree p.1 := fun ⟨i, b⟩ ↦ by
    simp only [IdxFin, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, true_and]
    constructor
    · rintro ⟨i', b', hb', heq⟩
      cases heq
      exact hb'
    · intro hb
      exact ⟨i, b, hb, rfl⟩
  -- Bound `K ≤ 2 * k * D`.
  have hK_le : K ≤ 2 * k * D := by
    calc K = IdxFin.card := rfl
      _ ≤ ∑ i : Fin k, ((rootsFree i).image (fun β ↦ (i, β))).card := Finset.card_biUnion_le
      _ ≤ ∑ i : Fin k, (rootsFree i).card :=
          Finset.sum_le_sum fun i _ ↦ Finset.card_image_le
      _ ≤ ∑ i : Fin k, (rootsS i).card :=
          Finset.sum_le_sum fun i _ ↦ Finset.card_filter_le _ _
      _ = ∑ i : Fin k, (S_i i).natDegree :=
          Finset.sum_congr rfl fun i _ ↦ (hsplit_card i).2
      _ ≤ ∑ _i : Fin k, d := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hS_le : (S_i i).natDegree ≤ (B_mon i).natDegree := by
            rw [← natDegree_sqfPart_add_powPart (hBmon_mon i)]
            exact Nat.le_add_right _ _
          have hBm_deg : (B_mon i).natDegree = (B_i i).natDegree :=
            Polynomial.natDegree_C_mul
              (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr (hBi_ne i)))
          exact hS_le.trans (hBm_deg.le.trans (hBi_deg_le i))
      _ = k * d := by simp
      _ ≤ 2 * k * D := by
          have : k * d ≤ k * (2 * D) := Nat.mul_le_mul_left k hd_le
          linarith
  -- Define `β, u, γ : Fin K → L`.
  let β_fn : Fin K → L := fun j ↦ (eIdx j).1.2
  let u_fn : Fin K → L := fun j ↦
    let p := (eIdx j).1
    (w0.eval₂ ι p.2 + u_i p.1 p.2) / Q_fr.eval₂ ι p.2
  let γ_fn : Fin K → L := fun j ↦
    let p := (eIdx j).1
    γ_i p.1 p.2 / Q_fr.eval₂ ι p.2
  -- Verify Hypothesis 1 of `VandermondeASBound`: Frobenius equivariance.
  have hFrob : ∃ σ : Equiv.Perm (Fin K), ∀ j : Fin K,
      β_fn (σ j) = (β_fn j) ^ (2 ^ a) ∧
      u_fn (σ j) = (u_fn j) ^ (2 ^ a) ∧
      γ_fn (σ j) = (γ_fn j) ^ (2 ^ a) := by
    let frobSub : {p : Fin k × L // p ∈ IdxFin} → {p : Fin k × L // p ∈ IdxFin} := fun x ↦
      ⟨(x.1.1, x.1.2 ^ (2 ^ a)), by
        rw [hmem_IdxFin]
        have hx : x.1.2 ∈ rootsFree x.1.1 := (hmem_IdxFin x.1).mp x.2
        have hxS : x.1.2 ∈ rootsS x.1.1 := (Finset.mem_filter.mp hx).1
        have hxQ : Q_fr.eval₂ ι x.1.2 ≠ 0 := (Finset.mem_filter.mp hx).2
        refine Finset.mem_filter.mpr ⟨frob_mem_roots_toFinset hcard (sqfPart_monic _).ne_zero hxS, ?_⟩
        rw [eval₂_pow_two_pow hcard]
        exact pow_ne_zero _ hxQ⟩
    have hfrob_inj : Function.Injective frobSub := by
      intro x y hxy
      have h1 : x.1.1 = y.1.1 := congrArg (fun z ↦ z.1.1) hxy
      have h2 : x.1.2 ^ (2 ^ a) = y.1.2 ^ (2 ^ a) := congrArg (fun z ↦ z.1.2) hxy
      have h2' : x.1.2 = y.1.2 := pow_two_pow_injective_of_charTwo (F := F) (L := L) a h2
      exact Subtype.ext (Prod.ext h1 h2')
    have hfrob_bij : Function.Bijective frobSub := Finite.injective_iff_bijective.mp hfrob_inj
    let σ_sub : Equiv.Perm {p : Fin k × L // p ∈ IdxFin} := Equiv.ofBijective frobSub hfrob_bij
    let σ : Equiv.Perm (Fin K) := (eIdx.trans σ_sub).trans eIdx.symm
    refine ⟨σ, fun j ↦ ?_⟩
    have hσ_app : eIdx (σ j) = frobSub (eIdx j) := by
      simp [σ, σ_sub]
    have hj_free : (eIdx j).1.2 ∈ rootsFree (eIdx j).1.1 := (hmem_IdxFin (eIdx j).1).mp (eIdx j).2
    have hj_S : (eIdx j).1.2 ∈ rootsS (eIdx j).1.1 := (Finset.mem_filter.mp hj_free).1
    refine ⟨?_, ?_, ?_⟩
    · simp only [β_fn, hσ_app, frobSub]
    · simp only [u_fn, hσ_app, frobSub]
      rw [div_pow, add_pow_two_pow, ← eval₂_pow_two_pow hcard, ← eval₂_pow_two_pow hcard,
        hu_frob _ _ hj_S]
    · simp only [γ_fn, hσ_app, frobSub]
      rw [div_pow, ← eval₂_pow_two_pow hcard, hγ_frob _ _ hj_S]
  -- Verify Hypothesis 2 of `VandermondeASBound`: active clusters ≥ `D' - 1`.
  have hActive : D' - 1 ≤ ((Finset.univ.image β_fn).filter (fun b ↦
      ∃ c : L, (∑ j ∈ Finset.univ.filter (fun j ↦ β_fn j = b ∧ u_fn j = c), γ_fn j) ≠ 0)).card := by
    let badQ : Finset L := (rootsS i0).filter (fun b ↦ Q_fr.eval₂ ι b = 0)
    let badDiff : Finset L := (rootsS i0).filter (fun b ↦
      ∃ i : Fin k, i ≠ i0 ∧ (h i0 - h i).eval₂ ι (sqrtL b) = 0)
    let badInact : Finset L := (rootsS i0).filter (fun b ↦
      (Polynomial.hasseDeriv 2 (r_i i0)).eval₂ ι (sqrtL b) = 0)
    let good0 : Finset L := (rootsS i0).filter (fun b ↦
      Q_fr.eval₂ ι b ≠ 0 ∧
      (∀ i : Fin k, i ≠ i0 → (h i0 - h i).eval₂ ι (sqrtL b) ≠ 0) ∧
      (Polynomial.hasseDeriv 2 (r_i i0)).eval₂ ι (sqrtL b) ≠ 0)
    have hbadQ_le : badQ.card ≤ Q_fr.natDegree := by
      have hQmap_ne : Q_fr.map ι ≠ 0 := (hQ_mon.map ι).ne_zero
      have hsub : badQ ⊆ (Q_fr.map ι).roots.toFinset := by
        intro b hb
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hQmap_ne, Polynomial.IsRoot.def,
          Polynomial.eval_map]
        exact (Finset.mem_filter.mp hb).2
      calc badQ.card ≤ (Q_fr.map ι).roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ (Q_fr.map ι).roots.card := Multiset.toFinset_card_le _
        _ ≤ (Q_fr.map ι).natDegree := Polynomial.card_roots' _
        _ = Q_fr.natDegree := hQ_mon.natDegree_map ι
    have hbadDiff_le : badDiff.card ≤ C_h := by
      have hsub : badDiff ⊆ (Finset.univ.erase i0).biUnion (fun i ↦
          (rootsS i0).filter (fun b ↦ (h i0 - h i).eval₂ ι (sqrtL b) = 0)) := by
        intro b hb
        obtain ⟨hbS, i, hi_ne, hi0⟩ := Finset.mem_filter.mp hb
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_erase.mpr ⟨hi_ne, Finset.mem_univ i⟩,
          Finset.mem_filter.mpr ⟨hbS, hi0⟩⟩
      calc badDiff.card
          ≤ ∑ i ∈ Finset.univ.erase i0,
              ((rootsS i0).filter (fun b ↦ (h i0 - h i).eval₂ ι (sqrtL b) = 0)).card :=
            (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        _ ≤ ∑ i ∈ Finset.univ.erase i0, (h i0 - h i).natDegree := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hi_ne : i ≠ i0 := (Finset.mem_erase.mp hi).1
            have hdiff_ne : h i0 - h i ≠ 0 := sub_ne_zero.mpr fun heq ↦ hi_ne (hh_inj heq).symm
            have hmap_ne : (h i0 - h i).map ι ≠ 0 := fun h0 ↦
              hdiff_ne (Polynomial.map_injective ι ι.injective (by simpa using h0))
            have hsqrt_inj : Function.Injective (sqrtL (L := L)) := fun x y hxy ↦ by
              calc x = (sqrtL x) ^ 2 := (sqrtL_sq x).symm
                _ = (sqrtL y) ^ 2 := by rw [hxy]
                _ = y := sqrtL_sq y
            have himg_sub : ((rootsS i0).filter (fun b ↦
                (h i0 - h i).eval₂ ι (sqrtL b) = 0)).image (sqrtL (L := L)) ⊆
                ((h i0 - h i).map ι).roots.toFinset := by
              intro x hx
              obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
              rw [Multiset.mem_toFinset, Polynomial.mem_roots hmap_ne, Polynomial.IsRoot.def,
                Polynomial.eval_map]
              exact (Finset.mem_filter.mp hb).2
            calc ((rootsS i0).filter (fun b ↦ (h i0 - h i).eval₂ ι (sqrtL b) = 0)).card
                = (((rootsS i0).filter (fun b ↦ (h i0 - h i).eval₂ ι (sqrtL b) = 0)).image
                    (sqrtL (L := L))).card :=
                  (Finset.card_image_of_injective _ hsqrt_inj).symm
              _ ≤ ((h i0 - h i).map ι).roots.toFinset.card := Finset.card_le_card himg_sub
              _ ≤ ((h i0 - h i).map ι).roots.card := Multiset.toFinset_card_le _
              _ ≤ ((h i0 - h i).map ι).natDegree := Polynomial.card_roots' _
              _ = (h i0 - h i).natDegree := Polynomial.natDegree_map_eq_of_injective ι.injective _
    have hbadInact_lt : badInact.card < D - (2 * t + C_h + 3) := ha₁_good
    have hcover : rootsS i0 ⊆ good0 ∪ (badQ ∪ (badDiff ∪ badInact)) := by
      intro b hb
      simp only [Finset.mem_union, good0, badQ, badDiff, badInact, Finset.mem_filter]
      by_cases hQ0 : Q_fr.eval₂ ι b = 0
      · exact Or.inr (Or.inl ⟨hb, hQ0⟩)
      · by_cases hDiff : ∃ i : Fin k, i ≠ i0 ∧ (h i0 - h i).eval₂ ι (sqrtL b) = 0
        · exact Or.inr (Or.inr (Or.inl ⟨hb, hDiff⟩))
        · by_cases hInact : (Polynomial.hasseDeriv 2 (r_i i0)).eval₂ ι (sqrtL b) = 0
          · exact Or.inr (Or.inr (Or.inr ⟨hb, hInact⟩))
          · push Not at hDiff
            exact Or.inl ⟨hb, hQ0, hDiff, hInact⟩
    have hroots0_card : (rootsS i0).card + deficitPow d (B_i i0) = d := by
      rw [(hsplit_card i0).2]
      have hBi0_ne : B_i i0 ≠ 0 := hBi_ne i0
      have hdef : deficitPow d (B_i i0) = (d - (B_i i0).natDegree) + (R_i i0).natDegree := by
        simp [deficitPow, hBi0_ne, R_i, B_mon]
      have hsum_deg : (S_i i0).natDegree + (R_i i0).natDegree = (B_i i0).natDegree := by
        rw [natDegree_sqfPart_add_powPart (hBmon_mon i0)]
        exact Polynomial.natDegree_C_mul
          (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hBi0_ne))
      have hle_d := hBi_deg_le i0
      omega
    have hdef0_lt : deficitPow d (B_i i0) < t := by
      have hle : deficitPow d (B_i i0) ≤ ∑ i : Fin k, deficitPow d (B_i i) :=
        Finset.single_le_sum (f := fun i : Fin k ↦ deficitPow d (B_i i))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i0)
      omega
    have hQ_deg_lt : Q_fr.natDegree < t := by
      have hQ_deg : Q_fr.natDegree = ∑ i : Fin k, (R_i i).natDegree := by
        rw [hQ_eq]
        exact Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ powPart_monic _
      have hle : ∑ i : Fin k, (R_i i).natDegree ≤ ∑ i : Fin k, deficitPow d (B_i i) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hBi_ne' := hBi_ne i
        simp only [deficitPow, hBi_ne', ↓reduceIte]
        exact Nat.le_add_left _ _
      omega
    have hD'_le_D : D' ≤ D := by omega
    have hgood0_ge : D' - 1 ≤ good0.card := by
      have hcard_cover : (rootsS i0).card ≤ good0.card + badQ.card + badDiff.card + badInact.card := by
        calc (rootsS i0).card
            ≤ (good0 ∪ (badQ ∪ (badDiff ∪ badInact))).card := Finset.card_le_card hcover
          _ ≤ good0.card + (badQ ∪ (badDiff ∪ badInact)).card := Finset.card_union_le _ _
          _ ≤ good0.card + (badQ.card + (badDiff ∪ badInact).card) :=
              Nat.add_le_add_left (Finset.card_union_le _ _) _
          _ ≤ good0.card + (badQ.card + (badDiff.card + badInact.card)) :=
              Nat.add_le_add_left (Nat.add_le_add_left (Finset.card_union_le _ _) _) _
          _ = good0.card + badQ.card + badDiff.card + badInact.card := by omega
      omega
    have hgood0_sub : good0 ⊆ (Finset.univ.image β_fn).filter (fun b ↦
        ∃ c : L, (∑ j ∈ Finset.univ.filter (fun j ↦ β_fn j = b ∧ u_fn j = c), γ_fn j) ≠ 0) := by
      intro b hb
      obtain ⟨hbS, hbQ, hbDiff, hbH2⟩ := Finset.mem_filter.mp hb
      have hb_free : b ∈ rootsFree i0 := Finset.mem_filter.mpr ⟨hbS, hbQ⟩
      have hb_idx : (i0, b) ∈ IdxFin := (hmem_IdxFin (i0, b)).mpr hb_free
      let j0 : Fin K := eIdx.symm ⟨(i0, b), hb_idx⟩
      have hj0_eq : eIdx j0 = ⟨(i0, b), hb_idx⟩ := eIdx.apply_symm_apply _
      have hj0_β : β_fn j0 = b := by simp [β_fn, hj0_eq]
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j0, Finset.mem_univ j0, hj0_β⟩,
        u_fn j0, ?_⟩
      have hfilt_eq : Finset.univ.filter (fun j : Fin K ↦ β_fn j = b ∧ u_fn j = u_fn j0) = {j0} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hβj, huj⟩
          have hb_eq : (eIdx j).1.2 = b := hβj
          have huj_eq : (w0.eval₂ ι b + u_i (eIdx j).1.1 b) / Q_fr.eval₂ ι b =
              (w0.eval₂ ι b + u_i i0 b) / Q_fr.eval₂ ι b := by
            simpa [u_fn, hb_eq, hj0_eq] using huj
          have hu_eq : u_i (eIdx j).1.1 b = u_i i0 b := by
            have hmul := congrArg (· * Q_fr.eval₂ ι b) huj_eq
            rw [div_mul_cancel₀ _ hbQ, div_mul_cancel₀ _ hbQ] at hmul
            exact add_left_cancel hmul
          have hsq_eq : (u_i (eIdx j).1.1 b) ^ 2 = (u_i i0 b) ^ 2 := by rw [hu_eq]
          have hj_S : b ∈ rootsS (eIdx j).1.1 := by
            have hfr := (hmem_IdxFin (eIdx j).1).mp (eIdx j).2
            rw [hb_eq] at hfr
            exact (Finset.mem_filter.mp hfr).1
          rw [hu_sq _ _ hj_S, hu_sq _ _ hbS] at hsq_eq
          have hhi_eq : (h i0 - h (eIdx j).1.1).eval₂ ι (sqrtL b) = 0 := by
            simp only [r_i, Polynomial.eval₂_add] at hsq_eq
            have h1 : (h (eIdx j).1.1).eval₂ ι (sqrtL b) = (h i0).eval₂ ι (sqrtL b) :=
              add_left_cancel hsq_eq
            rw [Polynomial.eval₂_sub, h1, sub_self]
          have hi_eq : (eIdx j).1.1 = i0 := by
            by_contra hne
            exact hbDiff _ hne hhi_eq
          apply eIdx.injective
          rw [hj0_eq]
          apply Subtype.ext
          exact Prod.ext hi_eq hb_eq
        · rintro rfl
          exact ⟨hj0_β, rfl⟩
      rw [hfilt_eq, Finset.sum_singleton]
      simp only [γ_fn, hj0_eq]
      have hγ0_ne : γ_i i0 b ≠ 0 := by
        intro h0
        exact hbH2 ((hγ_zero i0 b hbS).mp h0)
      exact div_ne_zero hγ0_ne hbQ
    exact hgood0_ge.trans (Finset.card_le_card hgood0_sub)
  -- Construct `phaseF : (Fin D' → F) → F` and verify the denominator / sum equivalence.
  let polyOf : (Fin D' → F) → F[X] := fun v ↦ ((Polynomial.degreeLTEquiv F D').symm v : F[X])
  have hpolyOf_deg : ∀ v : Fin D' → F, (polyOf v).degree < (D' : ℕ) := fun v ↦
    Polynomial.mem_degreeLT.mp ((Polynomial.degreeLTEquiv F D').symm v).2
  have hpolyOf_eval : ∀ (v : Fin D' → F) (b : L),
      (polyOf v).eval₂ ι b = ∑ m : Fin D', ι (v m) * b ^ (m : ℕ) := fun v b ↦
    eval₂_degreeLTEquiv_symm ι v b
  let goodV : Finset (Fin D' → F) := Finset.univ.filter fun v : Fin D' → F ↦
    ∀ j : Fin K, (∑ m : Fin D', ι (v m) * β_fn j ^ (m : ℕ)) + u_fn j ≠ 0
  have hsep_equiv : ∀ v : Fin D' → F,
      (∀ i : Fin k, (r_i i + fourPowComp (w0 + Q_fr * polyOf v)).Separable) ↔ v ∈ goodV := fun v ↦ by
    simp only [goodV, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hsep j
      set p := (eIdx j).1
      have hp_free : p.2 ∈ rootsFree p.1 := (hmem_IdxFin p).mp (eIdx j).2
      have hp_S : p.2 ∈ rootsS p.1 := (Finset.mem_filter.mp hp_free).1
      have hp_Q : Q_fr.eval₂ ι p.2 ≠ 0 := (Finset.mem_filter.mp hp_free).2
      have hne := (hsubfibre p.1 (polyOf v) (hV_deg_bound p.1 _ (hpolyOf_deg v))).2.1.mp
        (hsep p.1) p.2 hp_S
      intro h0
      apply hne
      rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hpolyOf_eval v p.2]
      have hident : w0.eval₂ ι p.2 + Q_fr.eval₂ ι p.2 * (∑ m : Fin D', ι (v m) * p.2 ^ (m : ℕ)) +
          u_i p.1 p.2 =
          Q_fr.eval₂ ι p.2 * ((∑ m : Fin D', ι (v m) * β_fn j ^ (m : ℕ)) + u_fn j) := by
        simp only [β_fn, u_fn, p]
        rw [mul_add, mul_div_cancel₀ _ hp_Q]
        ring
      rw [hident, h0, mul_zero]
    · intro hgood i
      rw [(hsubfibre i (polyOf v) (hV_deg_bound i _ (hpolyOf_deg v))).2.1]
      intro b hbS
      by_cases hQb : Q_fr.eval₂ ι b = 0
      · rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hQb, zero_mul, add_zero]
        exact hfixed_ne i b (Finset.mem_filter.mpr ⟨hbS, hQb⟩)
      · have hb_free : b ∈ rootsFree i := Finset.mem_filter.mpr ⟨hbS, hQb⟩
        let j : Fin K := eIdx.symm ⟨(i, b), (hmem_IdxFin (i, b)).mpr hb_free⟩
        have hj_eq : eIdx j = ⟨(i, b), (hmem_IdxFin (i, b)).mpr hb_free⟩ := eIdx.apply_symm_apply _
        have hj_ne := hgood j
        rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hpolyOf_eval v b]
        have hident : w0.eval₂ ι b + Q_fr.eval₂ ι b * (∑ m : Fin D', ι (v m) * b ^ (m : ℕ)) +
            u_i i b =
            Q_fr.eval₂ ι b * ((∑ m : Fin D', ι (v m) * β_fn j ^ (m : ℕ)) + u_fn j) := by
          simp only [β_fn, u_fn, hj_eq]
          rw [mul_add, mul_div_cancel₀ _ hQb]
          ring
        rw [hident]
        exact mul_ne_zero hQb hj_ne
  have hphase_ex : ∀ v : Fin D' → F,
      ∃ s : F,
        (v ∈ goodV →
          ι s = ∑ j : Fin K, γ_fn j / ((∑ m : Fin D', ι (v m) * β_fn j ^ (m : ℕ)) + u_fn j) ∧
          ∏ i : Fin k, moebius (r_i i + fourPowComp (w0 + Q_fr * polyOf v)) =
            ((∏ i : Fin k, ε_i i) * psi2 a c_fixed) * psi2 a s) := fun v ↦ by
    by_cases hv : v ∈ goodV
    · have hsep_all : ∀ i : Fin k, (r_i i + fourPowComp (w0 + Q_fr * polyOf v)).Separable :=
        (hsep_equiv v).mpr hv
      have hsums : ∀ i : Fin k, ∃ sum_F : F,
          ι sum_F = ∑ β ∈ rootsS i,
            γ_i i β / ((w0 + Q_fr * polyOf v).eval₂ ι β + u_i i β) ∧
          moebius (r_i i + fourPowComp (w0 + Q_fr * polyOf v)) = ε_i i * psi2 a sum_F := fun i ↦
        (hsubfibre i (polyOf v) (hV_deg_bound i _ (hpolyOf_deg v))).2.2 (hsep_all i)
      choose sum_F hsum_F_eq hmoeb_eq using hsums
      refine ⟨(∑ i : Fin k, sum_F i) + c_fixed, fun _ ↦ ⟨?_, ?_⟩⟩
      · have hsplit_i : ∀ i : Fin k,
            ∑ β ∈ rootsS i, γ_i i β / ((w0 + Q_fr * polyOf v).eval₂ ι β + u_i i β) =
              fixedSum i +
                ∑ β ∈ rootsFree i, γ_i i β / ((w0 + Q_fr * polyOf v).eval₂ ι β + u_i i β) := fun i ↦ by
          have hunion : rootsFixed i ∪ rootsFree i = rootsS i := by
            ext β; simp only [rootsFixed, rootsFree, Finset.mem_union, Finset.mem_filter]; tauto
          have hdisj : Disjoint (rootsFixed i) (rootsFree i) := by
            rw [Finset.disjoint_filter]; intro β _ h1 h2; exact h2 h1
          rw [← hunion, Finset.sum_union hdisj]
          congr 1
          refine Finset.sum_congr rfl fun β hβ ↦ ?_
          have hQ0 : Q_fr.eval₂ ι β = 0 := (Finset.mem_filter.mp hβ).2
          rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hQ0, zero_mul, add_zero]
        have hfree_sum :
            (∑ i : Fin k, ∑ β ∈ rootsFree i,
                γ_i i β / ((w0 + Q_fr * polyOf v).eval₂ ι β + u_i i β)) =
              ∑ j : Fin K, γ_fn j / ((∑ m : Fin D', ι (v m) * β_fn j ^ (m : ℕ)) + u_fn j) := by
          have h1 : (∑ i : Fin k, ∑ β ∈ rootsFree i,
                γ_i i β / ((w0 + Q_fr * polyOf v).eval₂ ι β + u_i i β)) =
              ∑ p ∈ IdxFin, γ_i p.1 p.2 / ((w0 + Q_fr * polyOf v).eval₂ ι p.2 + u_i p.1 p.2) := by
            rw [Finset.sum_biUnion]
            · refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.sum_image]
              intro b₁ _ b₂ _ heq
              exact congrArg Prod.snd heq
            · intro i₁ _ i₂ _ hne
              dsimp only [Function.onFun]
              rw [Finset.disjoint_left]
              intro p hp1 hp2
              obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
              obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hp2
              exact hne (congrArg Prod.fst heq).symm
          rw [h1, ← Finset.sum_coe_sort IdxFin]
          refine Fintype.sum_equiv eIdx.symm _ _ fun p ↦ ?_
          have hp_eq : eIdx (eIdx.symm p) = p := eIdx.apply_symm_apply p
          have hp_Q : Q_fr.eval₂ ι p.1.2 ≠ 0 :=
            (Finset.mem_filter.mp ((hmem_IdxFin p.1).mp p.2)).2
          simp only [β_fn, u_fn, γ_fn, hp_eq]
          rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hpolyOf_eval v p.1.2]
          have hden_ne : (∑ m : Fin D', ι (v m) * p.1.2 ^ (m : ℕ)) +
              (w0.eval₂ ι p.1.2 + u_i p.1.1 p.1.2) / Q_fr.eval₂ ι p.1.2 ≠ 0 := by
            have := (Finset.mem_filter.mp hv).2 (eIdx.symm p)
            simpa only [β_fn, u_fn, hp_eq] using this
          have hden_eq : w0.eval₂ ι p.1.2 +
              Q_fr.eval₂ ι p.1.2 * (∑ m : Fin D', ι (v m) * p.1.2 ^ (m : ℕ)) + u_i p.1.1 p.1.2 =
              Q_fr.eval₂ ι p.1.2 * ((∑ m : Fin D', ι (v m) * p.1.2 ^ (m : ℕ)) +
                (w0.eval₂ ι p.1.2 + u_i p.1.1 p.1.2) / Q_fr.eval₂ ι p.1.2) := by
            rw [mul_add, mul_div_cancel₀ _ hp_Q]
            ring
          rw [hden_eq, div_div, mul_comm (Q_fr.eval₂ ι p.1.2)]
        rw [map_add, map_sum, Finset.sum_congr rfl (fun i _ ↦ hsum_F_eq i),
          Finset.sum_congr rfl (fun i _ ↦ hsplit_i i), Finset.sum_add_distrib, hc_fixed,
          add_comm (∑ i : Fin k, fixedSum i), add_assoc, CharTwo.add_self_eq_zero, add_zero,
          hfree_sum]
      · have hprod_eq : (∏ i : Fin k, moebius (r_i i + fourPowComp (w0 + Q_fr * polyOf v))) =
            (∏ i : Fin k, ε_i i) * psi2 a (∑ i : Fin k, sum_F i) := by
          rw [Finset.prod_congr rfl (fun i _ ↦ hmoeb_eq i), Finset.prod_mul_distrib,
            psi2_sum hcard]
        rw [hprod_eq,
          psi2_add a (∑ i : Fin k, sum_F i) c_fixed
            (pow_two_pow_eq_self_of_card hcard _) (pow_two_pow_eq_self_of_card hcard _)]
        have hsq1 : psi2 a c_fixed * psi2 a c_fixed = 1 := by
          rcases psi2_eq_one_or_neg_one a c_fixed with h1 | h1 <;> simp [h1]
        calc (∏ i : Fin k, ε_i i) * psi2 a (∑ i : Fin k, sum_F i)
            = (∏ i : Fin k, ε_i i) * (psi2 a c_fixed * psi2 a c_fixed) *
                psi2 a (∑ i : Fin k, sum_F i) := by rw [hsq1, mul_one]
          _ = (∏ i : Fin k, ε_i i) * psi2 a c_fixed *
                (psi2 a (∑ i : Fin k, sum_F i) * psi2 a c_fixed) := by ring
    · exact ⟨0, fun h ↦ absurd h hv⟩
  choose phaseF hphaseF using hphase_ex
  -- Apply `hAS`!
  have hAS_bound := hAS D' K hD'_pos β_fn u_fn γ_fn hFrob hActive phaseF
    (fun v hv ↦ (hphaseF v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩)).1)
  -- Match the sum over `(finite_degree_lt D').toFinset` to `±1` times the `hAS` sum.
  set signC : ℤ := (∏ i : Fin k, ε_i i) * psi2 a c_fixed
  have hsign_abs : |(signC : ℝ)| = 1 := by
    have h1 : |((∏ i : Fin k, ε_i i : ℤ) : ℝ)| = 1 := by
      rw [← Int.cast_abs]
      have habs : |∏ i : Fin k, ε_i i| = 1 := by
        rw [Finset.abs_prod]
        refine Finset.prod_eq_one fun i _ ↦ ?_
        rcases hε_pm i with h1 | h1 <;> simp [h1]
      rw [habs]; simp
    have h2 : |(psi2 a c_fixed : ℝ)| = 1 := by
      rcases psi2_eq_one_or_neg_one a c_fixed with h | h <;> simp [h]
    simp only [signC, Int.cast_mul, abs_mul, h1, h2, mul_one]
  have hsum_eq :
      (∑ v ∈ (finite_degree_lt (F := F) D').toFinset,
          ∏ i : Fin k, (moebius (r_i i + fourPowComp (w0 + Q_fr * v)) : ℝ)) =
        (signC : ℝ) * ∑ v ∈ goodV, (psi2 a (phaseF v) : ℝ) := by
    have hbij : (∑ v ∈ (finite_degree_lt (F := F) D').toFinset,
          ∏ i : Fin k, (moebius (r_i i + fourPowComp (w0 + Q_fr * v)) : ℝ)) =
        ∑ v : Fin D' → F,
          ∏ i : Fin k, (moebius (r_i i + fourPowComp (w0 + Q_fr * polyOf v)) : ℝ) := by
      refine (Finset.sum_bij (fun (v : Fin D' → F) _ ↦ polyOf v) ?_ ?_ ?_ ?_).symm
      · intro v _
        exact (Set.Finite.mem_toFinset _).mpr (hpolyOf_deg v)
      · intro v₁ _ v₂ _ heq
        have hsub : (Polynomial.degreeLTEquiv F D').symm v₁ =
            (Polynomial.degreeLTEquiv F D').symm v₂ := Subtype.ext heq
        exact (Polynomial.degreeLTEquiv F D').symm.injective hsub
      · intro p hp
        have hp_deg : p ∈ Polynomial.degreeLT F D' :=
          Polynomial.mem_degreeLT.mpr ((Set.Finite.mem_toFinset (finite_degree_lt (F := F) D')).mp hp)
        refine ⟨Polynomial.degreeLTEquiv F D' ⟨p, hp_deg⟩, Finset.mem_univ _, ?_⟩
        simp [polyOf]
      · intro _ _; rfl
    rw [hbij, Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ goodV)]
    have hbad0 : (∑ v ∈ Finset.univ.filter (fun v : Fin D' → F ↦ v ∉ goodV),
        ∏ i : Fin k, (moebius (r_i i + fourPowComp (w0 + Q_fr * polyOf v)) : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have hv_not : v ∉ goodV := (Finset.mem_filter.mp hv).2
      have hnot_all : ¬ ∀ i : Fin k, (r_i i + fourPowComp (w0 + Q_fr * polyOf v)).Separable :=
        fun h ↦ hv_not ((hsep_equiv v).mp h)
      push Not at hnot_all
      obtain ⟨i_bad, hi_bad⟩ := hnot_all
      refine Finset.prod_eq_zero (Finset.mem_univ i_bad) ?_
      simp [moebius_eq_zero_of_not_separable hi_bad]
    rw [hbad0, add_zero]
    have hfilt_good : Finset.univ.filter (fun v : Fin D' → F ↦ v ∈ goodV) = goodV := by
      ext v; simp
    rw [hfilt_good]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hprod_int := (hphaseF v hv).2
    have hcast := congrArg (Int.cast (R := ℝ)) hprod_int
    simpa only [Int.cast_prod, Int.cast_mul, signC] using hcast
  refine ⟨K, hK_le, ?_⟩
  rw [hsum_eq, abs_mul, hsign_abs, one_mul]
  exact hAS_bound

end CosetAndActiveClusters

/-! ## §5. Three-Piece Assembly and Proof of `chowla_char_two_of_vandermonde_bound` -/

section Assembly

open Classical in
/-- **Piece 2 helper (MDS inactive-pole count bound for fixed `B`):**
for fixed `n ≥ 4`, `B`, `h₀`, and `S₀ ⊆ L`, the number of `a₁` of degree `< (n + 1) / 4`
for which `hasseDeriv 2 (fibreRep n B a₁ + h₀)` vanishes at `sqrtL β` for at least `m_eff`
points `β ∈ S₀` is at most `|F| ^ ((n + 1) / 4 - m_eff) * 2 ^ S₀.card`. -/
private lemma ncard_inactive_a1_le {F L : Type*} [Field F] [Finite F] [CharP F 2]
    [Field L] [Algebra F L] [IsAlgClosed L] (n : ℕ) (B h₀ : F[X]) (S₀ : Finset L) (m_eff : ℕ) :
    Set.ncard {a₁ : F[X] | a₁.degree < (((n + 1) / 4 : ℕ) : WithBot ℕ) ∧
        m_eff ≤ (S₀.filter fun β ↦
          (Polynomial.hasseDeriv 2 (fibreRep n B a₁ + h₀)).eval₂ (algebraMap F L) (sqrtL β) = 0).card} ≤
      Nat.card F ^ ((n + 1) / 4 - m_eff) * 2 ^ S₀.card := by
  have : CharP L 2 := charP_two_of_algebra' F
  let ι : F →+* L := algebraMap F L
  let fixedPart : F[X] := (if Even n then X ^ n else 0) + X * B.comp (X ^ 2) + h₀
  let S_sq : Finset L := S₀.image (fun β : L ↦ β ^ 2)
  let c_sq : L → L := fun x ↦ (Polynomial.hasseDeriv 2 fixedPart).eval₂ ι (sqrtL (sqrtL x))
  have hsq_inj : Function.Injective (fun β : L ↦ β ^ 2) := fun _ _ h ↦ sq_injective_char2 h
  have hS_sq_card : S_sq.card = S₀.card := Finset.card_image_of_injective S₀ hsq_inj
  have hfilt_card : ∀ a₁ : F[X],
      (S₀.filter fun β ↦
        (Polynomial.hasseDeriv 2 (fibreRep n B a₁ + h₀)).eval₂ ι (sqrtL β) = 0).card =
      (S_sq.filter fun x ↦ a₁.eval₂ ι x = c_sq x).card := fun a₁ ↦ by
    have hsplit : fibreRep n B a₁ + h₀ = X ^ 2 * a₁.comp (X ^ 4) + fixedPart := by
      simp only [fibreRep, fixedPart]
      ring
    have hhasse : Polynomial.hasseDeriv 2 (fibreRep n B a₁ + h₀) =
        a₁.comp (X ^ 4) + Polynomial.hasseDeriv 2 fixedPart := by
      rw [hsplit, map_add, hasseDeriv_two_X_sq_mul_comp_X_pow_four]
    have hiff : ∀ β : L,
        (Polynomial.hasseDeriv 2 (fibreRep n B a₁ + h₀)).eval₂ ι (sqrtL β) = 0 ↔
          a₁.eval₂ ι (β ^ 2) = c_sq (β ^ 2) := fun β ↦ by
      rw [hhasse, Polynomial.eval₂_add, Polynomial.eval₂_comp, Polynomial.eval₂_pow,
        Polynomial.eval₂_X]
      have hpow4 : (sqrtL β) ^ 4 = β ^ 2 := by
        calc (sqrtL β) ^ 4 = ((sqrtL β) ^ 2) ^ 2 := by ring
          _ = β ^ 2 := by rw [sqrtL_sq]
      have hcsq : c_sq (β ^ 2) = (Polynomial.hasseDeriv 2 fixedPart).eval₂ ι (sqrtL β) := by
        dsimp only [c_sq]
        rw [sqrtL_sq_cancel]
      rw [hpow4, hcsq, CharTwo.add_eq_zero]
    have himg : (S₀.filter fun β ↦
        (Polynomial.hasseDeriv 2 (fibreRep n B a₁ + h₀)).eval₂ ι (sqrtL β) = 0).image
        (fun β : L ↦ β ^ 2) = S_sq.filter fun x ↦ a₁.eval₂ ι x = c_sq x := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, S_sq]
      constructor
      · rintro ⟨β, ⟨hβS, hβ0⟩, rfl⟩
        exact ⟨⟨β, hβS, rfl⟩, (hiff β).mp hβ0⟩
      · rintro ⟨⟨β, hβS, rfl⟩, hx⟩
        exact ⟨β, ⟨hβS, (hiff β).mpr hx⟩, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ hsq_inj]
  have hset_eq :
      {a₁ : F[X] | a₁.degree < (((n + 1) / 4 : ℕ) : WithBot ℕ) ∧
          m_eff ≤ (S₀.filter fun β ↦
            (Polynomial.hasseDeriv 2 (fibreRep n B a₁ + h₀)).eval₂ ι (sqrtL β) = 0).card} =
        {a₁ : F[X] | a₁.degree < (((n + 1) / 4 : ℕ) : WithBot ℕ) ∧
          m_eff ≤ (S_sq.filter fun x ↦ a₁.eval₂ ι x = c_sq x).card} := by
    ext a₁
    simp only [Set.mem_ofPred_eq, hfilt_card a₁]
  rw [hset_eq]
  have hmds := ncard_degreeLT_many_hits_le (F := F) S_sq c_sq ((n + 1) / 4) m_eff
  have hchoose : Nat.choose S_sq.card m_eff ≤ 2 ^ S_sq.card := by
    calc Nat.choose S_sq.card m_eff
        = ((Finset.range S_sq.card).powersetCard m_eff).card := by simp
      _ ≤ (Finset.range S_sq.card).powerset.card :=
          Finset.card_le_card fun s hs ↦
            Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hs).1
      _ = 2 ^ S_sq.card := by simp
  calc Set.ncard {a₁ : F[X] | a₁.degree < (((n + 1) / 4 : ℕ) : WithBot ℕ) ∧
          m_eff ≤ (S_sq.filter fun x ↦ a₁.eval₂ ι x = c_sq x).card}
      ≤ Nat.card F ^ ((n + 1) / 4 - m_eff) * Nat.choose S_sq.card m_eff := hmds
    _ ≤ Nat.card F ^ ((n + 1) / 4 - m_eff) * 2 ^ S_sq.card := Nat.mul_le_mul_left _ hchoose
    _ = Nat.card F ^ ((n + 1) / 4 - m_eff) * 2 ^ S₀.card := by rw [hS_sq_card]

open Classical in
/-- **Piece 3 helper (good-fibre bound):** for a non-exceptional `B` and active `a₁`, summing over
all `w ∈ Wset F n` yields exponential decay `q ^ (D + 1/2) * (D + 1) * q ^ (-4 * δ₀ * D)`. -/
private lemma piece3_good_fibre_bound {a : ℕ} (ha : a ≠ 0)
    (hAS : VandermondeASBound a)
    {k : ℕ} (hk : 1 ≤ k) {h : Fin k → (GaloisField 2 a)[X]} (hh_inj : Function.Injective h)
    {n : ℕ} (hn : 4 ≤ n) (hh_deg : ∀ i : Fin k, (h i).degree < (n : ℕ))
    {t : ℕ}
    {η δ₀ : ℝ}
    (hbal1 : ∀ D D' K : ℕ, 2 * D' ≤ K → (K : ℝ) ≤ 2 * (k : ℝ) * D → (1 - η) * D ≤ D' →
      (∑ r ∈ Finset.range (D' + 1), (2 : ℝ) ^ r * (Nat.choose K r : ℝ)) *
          ((2 ^ a : ℕ) : ℝ) ^ (-(D' : ℝ) / 2) ≤
        (D' + 1 : ℝ) * ((2 ^ a : ℕ) : ℝ) ^ (-4 * δ₀ * D))
    (ht_eta : (t : ℝ) ≤ η * (((n + 3) / 4 : ℕ) : ℝ))
    (hsmall : 2 * t + (∑ j ∈ Finset.univ.erase (⟨0, hk⟩ : Fin k),
      (h ⟨0, hk⟩ - h j).natDegree) + 3 < (n + 3) / 4)
    {B a₁ : (GaloisField 2 a)[X]}
    (hB_mem : B ∈ Bset (GaloisField 2 a) n) (ha₁_mem : a₁ ∈ A1set (GaloisField 2 a) n)
    (hB_good : ∑ i : Fin k, deficitPow ((n - 1) / 2) (B + oddPart (h i)) < t)
    (ha₁_good :
      let F := GaloisField 2 a
      let L := AlgebraicClosure F
      let ι : F →+* L := algebraMap F L
      let B0 := B + oddPart (h ⟨0, hk⟩)
      let S0 := sqfPart (C B0.leadingCoeff⁻¹ * B0)
      let rootsS0 := (S0.map ι).roots.toFinset
      (rootsS0.filter fun β ↦
        (Polynomial.hasseDeriv 2 (fibreRep n B a₁ + h ⟨0, hk⟩)).eval₂ ι (sqrtL β) = 0).card <
        (n + 3) / 4 - (2 * t + (∑ j ∈ Finset.univ.erase (⟨0, hk⟩ : Fin k),
          (h ⟨0, hk⟩ - h j).natDegree) + 3)) :
    |(∑ w ∈ (Wset_finite (F := GaloisField 2 a) n).toFinset,
        ∏ i : Fin k, (moebius (fibreRep n B a₁ + h i + fourPowComp w) : ℝ))| ≤
      ((2 ^ a : ℕ) : ℝ) ^ (((n + 3) / 4 : ℕ) : ℝ) * ((2 ^ a : ℕ) : ℝ) ^ ((1 / 2 : ℝ)) *
        ((((n + 3) / 4 : ℕ) : ℝ) + 1) * ((2 ^ a : ℕ) : ℝ) ^ (-4 * δ₀ * (((n + 3) / 4 : ℕ) : ℝ)) := by
  let F := GaloisField 2 a
  have hcard : Nat.card F = 2 ^ a := GaloisField.card 2 a ha
  set q : ℝ := ((2 ^ a : ℕ) : ℝ)
  have hqpos : 0 < q := by positivity
  set D : ℕ := (n + 3) / 4
  set d : ℕ := (n - 1) / 2
  let B_i : Fin k → F[X] := fun i ↦ B + oddPart (h i)
  let R_i : Fin k → F[X] := fun i ↦ powPart (C (B_i i).leadingCoeff⁻¹ * B_i i)
  let Q_fr : F[X] := ∏ i : Fin k, R_i i
  let e_inf : Fin k → ℕ := fun i ↦ if Even n then n / 2 - 1 - (B_i i).natDegree + 1 else 0
  set e_inf_max : ℕ := Finset.univ.sup e_inf
  set D' : ℕ := D - e_inf_max - Q_fr.natDegree
  have hB_good' : ∑ i : Fin k, deficitPow d (B_i i) < t := hB_good
  have hQ_mon : Q_fr.Monic := Polynomial.monic_prod_of_monic _ _ fun i _ ↦ powPart_monic _
  have hQ_deg : Q_fr.natDegree = ∑ i : Fin k, (R_i i).natDegree :=
    Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ powPart_monic _
  have hBi_ne : ∀ i : Fin k, B_i i ≠ 0 := fun i ↦ by
    intro h0
    have hle : deficitPow d (B_i i) ≤ ∑ j : Fin k, deficitPow d (B_i j) :=
      Finset.single_le_sum (f := fun j : Fin k ↦ deficitPow d (B_i j))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    rw [h0, deficitPow_zero] at hle
    omega
  -- Prove `e_inf_max + Q_fr.natDegree ≤ t`.
  have heQ_le : e_inf_max + Q_fr.natDegree ≤ t := by
    by_cases he : Even n
    · have hne_univ : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
      obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup Finset.univ hne_univ e_inf
      have hd_eq : n / 2 - 1 = d := by
        rcases he with ⟨m, hm⟩
        omega
      have he_j0 : e_inf_max = (d - (B_i j₀).natDegree) + 1 := by
        rw [show e_inf_max = e_inf j₀ from hj₀]
        simp [e_inf, he, hd_eq]
      have hsum_le : (d - (B_i j₀).natDegree) + ∑ i : Fin k, (R_i i).natDegree ≤
          ∑ i : Fin k, deficitPow d (B_i i) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
          ← Finset.add_sum_erase _ (fun i ↦ deficitPow d (B_i i)) (Finset.mem_univ j₀), ← add_assoc]
        apply Nat.add_le_add
        · have hj0_ne : B_i j₀ ≠ 0 := hBi_ne j₀
          simp only [deficitPow, hj0_ne, ↓reduceIte, R_i]
          exact le_rfl
        · refine Finset.sum_le_sum fun i _ ↦ ?_
          have hi_ne : B_i i ≠ 0 := hBi_ne i
          simp only [deficitPow, hi_ne, ↓reduceIte, R_i]
          exact Nat.le_add_left _ _
      rw [he_j0, hQ_deg]
      omega
    · have he0 : e_inf_max = 0 :=
        Nat.eq_zero_of_le_zero (Finset.sup_le fun i _ ↦ by simp [e_inf, he])
      have hsum_le : ∑ i : Fin k, (R_i i).natDegree ≤ ∑ i : Fin k, deficitPow d (B_i i) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hi_ne : B_i i ≠ 0 := hBi_ne i
        simp only [deficitPow, hi_ne, ↓reduceIte, R_i]
        exact Nat.le_add_left _ _
      rw [he0, hQ_deg]
      omega
  have hsum_D : Q_fr.natDegree + e_inf_max + D' = D := by omega
  have hD'_pos : 1 ≤ D' := by omega
  have hD'_le_D : D' ≤ D := by omega
  have hD'_ge_eta : (1 - η) * (D : ℝ) ≤ (D' : ℝ) := by
    have hnat : D - t ≤ D' := by omega
    have hreal : ((D - t : ℕ) : ℝ) ≤ (D' : ℝ) := by exact_mod_cast hnat
    have ht_le_D : t ≤ D := by omega
    rw [Nat.cast_sub ht_le_D] at hreal
    linarith
  -- Partition `Wset F n` into `Q_fr`-cosets.
  set W0 := (finite_degree_lt (F := F) Q_fr.natDegree).toFinset ×ˢ
      (finite_degree_lt (F := F) e_inf_max).toFinset
  have hW_eq : (Wset_finite (F := F) n).toFinset = (finite_degree_lt (F := F) D).toFinset := by
    ext w; simp [Wset, D]
  rw [hW_eq, sum_degree_lt_eq_coset_sum hQ_mon hsum_D]
  -- Bound each coset sum uniformly.
  have hcoset_le : ∀ p ∈ W0,
      |(∑ v ∈ (finite_degree_lt (F := F) D').toFinset,
          ∏ i : Fin k,
            (moebius (fibreRep n B a₁ + h i + fourPowComp (cosetBase Q_fr D' p + Q_fr * v)) : ℝ))| ≤
        q ^ ((D' : ℝ) + (1 / 2 : ℝ)) * ((D : ℝ) + 1) * q ^ (-4 * δ₀ * (D : ℝ)) := fun p hp ↦ by
    have hp1 : p.1.degree < (Q_fr.natDegree : ℕ) :=
      (Set.Finite.mem_toFinset (finite_degree_lt (F := F) Q_fr.natDegree)).mp (Finset.mem_product.mp hp).1
    have hp2 : p.2.degree < (e_inf_max : ℕ) :=
      (Set.Finite.mem_toFinset (finite_degree_lt (F := F) e_inf_max)).mp (Finset.mem_product.mp hp).2
    have hw0 : (cosetBase Q_fr D' p).degree < (D : ℕ) :=
      degree_cosetBase_lt hQ_mon hsum_D hp1 hp2
    obtain ⟨K, hK_le, hbound⟩ := coset_sum_bound_of_vandermonde_bound ha hAS hk hh_inj hn hh_deg
      hB_mem ha₁_mem hsmall hB_good ha₁_good rfl rfl rfl hsum_D hD'_pos hw0
    set K' : ℕ := max K (2 * D')
    have h2D'_K' : 2 * D' ≤ K' := le_max_right K (2 * D')
    have hK'_le : (K' : ℝ) ≤ 2 * (k : ℝ) * (D : ℝ) := by
      have h1 : K ≤ 2 * k * D := hK_le
      have h2 : 2 * D' ≤ 2 * k * D := by
        calc 2 * D' ≤ 2 * D := by omega
          _ = 2 * 1 * D := by ring
          _ ≤ 2 * k * D := Nat.mul_le_mul_right D (Nat.mul_le_mul_left 2 hk)
      have hnat : K' ≤ 2 * k * D := max_le h1 h2
      have hcast : (K' : ℝ) ≤ ((2 * k * D : ℕ) : ℝ) := by exact_mod_cast hnat
      simpa [Nat.cast_mul] using hcast
    have hsum_pad :
        (∑ r ∈ Finset.range (D' + 1), (2 : ℝ) ^ r * (Nat.choose K r : ℝ)) ≤
          ∑ r ∈ Finset.range (D' + 1), (2 : ℝ) ^ r * (Nat.choose K' r : ℝ) := by
      refine Finset.sum_le_sum fun r _ ↦ ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact_mod_cast Nat.choose_le_choose r (le_max_left K (2 * D'))
    have hbal := hbal1 D D' K' h2D'_K' hK'_le hD'_ge_eta
    have hD'1_le : (D' : ℝ) + 1 ≤ (D : ℝ) + 1 := by
      have : (D' : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD'_le_D
      linarith
    have hpow_split : q ^ (((D' : ℝ) + 1) / 2) =
        q ^ (-(D' : ℝ) / 2) * q ^ ((D' : ℝ) + (1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hqpos]
      congr 1
      ring
    calc |(∑ v ∈ (finite_degree_lt (F := F) D').toFinset,
            ∏ i : Fin k,
              (moebius (fibreRep n B a₁ + h i +
                fourPowComp (cosetBase Q_fr D' p + Q_fr * v)) : ℝ))|
        ≤ (∑ r ∈ Finset.range (D' + 1), (2 : ℝ) ^ r * (Nat.choose K r : ℝ)) *
            q ^ (((D' : ℝ) + 1) / 2) := hbound
      _ ≤ (∑ r ∈ Finset.range (D' + 1), (2 : ℝ) ^ r * (Nat.choose K' r : ℝ)) *
            q ^ (((D' : ℝ) + 1) / 2) :=
          mul_le_mul_of_nonneg_right hsum_pad (Real.rpow_nonneg hqpos.le _)
      _ = ((∑ r ∈ Finset.range (D' + 1), (2 : ℝ) ^ r * (Nat.choose K' r : ℝ)) *
            q ^ (-(D' : ℝ) / 2)) * q ^ ((D' : ℝ) + (1 / 2 : ℝ)) := by
          rw [hpow_split]; ring
      _ ≤ ((D' + 1 : ℝ) * q ^ (-4 * δ₀ * (D : ℝ))) * q ^ ((D' : ℝ) + (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hbal (Real.rpow_nonneg hqpos.le _)
      _ ≤ (((D : ℝ) + 1) * q ^ (-4 * δ₀ * (D : ℝ))) * q ^ ((D' : ℝ) + (1 / 2 : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hqpos.le _)
          exact mul_le_mul_of_nonneg_right hD'1_le (Real.rpow_nonneg hqpos.le _)
      _ = q ^ ((D' : ℝ) + (1 / 2 : ℝ)) * ((D : ℝ) + 1) * q ^ (-4 * δ₀ * (D : ℝ)) := by ring
  have hW0_card : (W0.card : ℝ) = q ^ ((D : ℝ) - (D' : ℝ)) := by
    have hnat : W0.card = (2 ^ a) ^ (D - D') := by
      simp only [W0, Finset.card_product]
      have h1 : (finite_degree_lt (F := F) Q_fr.natDegree).toFinset.card = (2 ^ a) ^ Q_fr.natDegree := by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_degree_lt, hcard]
      have h2 : (finite_degree_lt (F := F) e_inf_max).toFinset.card = (2 ^ a) ^ e_inf_max := by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_degree_lt, hcard]
      rw [h1, h2, ← pow_add]
      congr 1
      omega
    rw [hnat]
    have hcast : (((2 ^ a) ^ (D - D') : ℕ) : ℝ) = q ^ (D - D') := by
      simp [q]
    rw [hcast, ← Real.rpow_natCast, Nat.cast_sub hD'_le_D]
  have hq_combine : q ^ ((D : ℝ) - (D' : ℝ)) * q ^ ((D' : ℝ) + (1 / 2 : ℝ)) =
      q ^ (D : ℝ) * q ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hqpos, ← Real.rpow_add hqpos]
    congr 1
    ring
  calc |(∑ p ∈ W0, ∑ v ∈ (finite_degree_lt (F := F) D').toFinset,
          ∏ i : Fin k,
            (moebius (fibreRep n B a₁ + h i +
              fourPowComp (cosetBase Q_fr D' p + Q_fr * v)) : ℝ))|
      ≤ ∑ p ∈ W0, |(∑ v ∈ (finite_degree_lt (F := F) D').toFinset,
          ∏ i : Fin k,
            (moebius (fibreRep n B a₁ + h i +
              fourPowComp (cosetBase Q_fr D' p + Q_fr * v)) : ℝ))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ W0, (q ^ ((D' : ℝ) + (1 / 2 : ℝ)) * ((D : ℝ) + 1) * q ^ (-4 * δ₀ * (D : ℝ))) :=
        Finset.sum_le_sum hcoset_le
    _ = (W0.card : ℝ) * (q ^ ((D' : ℝ) + (1 / 2 : ℝ)) * ((D : ℝ) + 1) * q ^ (-4 * δ₀ * (D : ℝ))) := by
        simp
    _ = (q ^ ((D : ℝ) - (D' : ℝ)) * q ^ ((D' : ℝ) + (1 / 2 : ℝ))) *
          (((D : ℝ) + 1) * q ^ (-4 * δ₀ * (D : ℝ))) := by
        rw [hW0_card]; ring
    _ = q ^ (D : ℝ) * q ^ (1 / 2 : ℝ) * ((D : ℝ) + 1) * q ^ (-4 * δ₀ * (D : ℝ)) := by
        rw [hq_combine]; ring

open Classical in
/-- **Three-piece large-`n` bound:** combines Piece 1 (powerful-part decay), Piece 2 (MDS
inactive-pole bound), and Piece 3 (Artin–Schreier cancellation on good fibres). -/
private lemma chowla_large_n_bound {a : ℕ} (ha : a ≠ 0) (hq4 : 4 ≤ 2 ^ a)
    (hAS : VandermondeASBound a)
    {k : ℕ} (hk : 1 ≤ k) {h : Fin k → (GaloisField 2 a)[X]} (hh_inj : Function.Injective h)
    {n : ℕ} (hn : 4 ≤ n) (hh_deg : ∀ i : Fin k, (h i).degree < (n : ℕ))
    {t : ℕ} (ht_pos : 1 ≤ t)
    {η δ₀ : ℝ} (hη_lt : η < 1 / 4)
    (hbal1 : ∀ D D' K : ℕ, 2 * D' ≤ K → (K : ℝ) ≤ 2 * (k : ℝ) * D → (1 - η) * D ≤ D' →
      (∑ r ∈ Finset.range (D' + 1), (2 : ℝ) ^ r * (Nat.choose K r : ℝ)) *
          ((2 ^ a : ℕ) : ℝ) ^ (-(D' : ℝ) / 2) ≤
        (D' + 1 : ℝ) * ((2 ^ a : ℕ) : ℝ) ^ (-4 * δ₀ * D))
    (hbal2 : ∀ D N m : ℕ, N ≤ 2 * D → (1 - η) * D ≤ m →
      (2 : ℝ) ^ N * ((2 ^ a : ℕ) : ℝ) ^ (-(m : ℝ)) ≤ ((2 ^ a : ℕ) : ℝ) ^ (-4 * δ₀ * D))
    (hmargin : ((2 * t + (∑ j ∈ Finset.univ.erase (⟨0, hk⟩ : Fin k),
      (h ⟨0, hk⟩ - h j).natDegree) + 3 : ℕ) : ℝ) ≤ η * (((n + 3) / 4 : ℕ) : ℝ)) :
    |(∑ f ∈ (monicOfDegree_finite (F := GaloisField 2 a) n).toFinset,
        ∏ i : Fin k, (moebius (f + h i) : ℝ))| ≤
      10 * (k : ℝ) * ((2 ^ a : ℕ) : ℝ) ^ ((n : ℝ) - (t : ℝ) / (2 * (k : ℝ))) +
        ((2 ^ a : ℕ) : ℝ) ^ (n : ℝ) * ((2 ^ a : ℕ) : ℝ) ^ (-4 * δ₀ * (((n + 3) / 4 : ℕ) : ℝ)) +
        ((2 ^ a : ℕ) : ℝ) ^ (n : ℝ) * ((2 ^ a : ℕ) : ℝ) ^ ((1 / 2 : ℝ)) *
          ((((n + 3) / 4 : ℕ) : ℝ) + 1) *
          ((2 ^ a : ℕ) : ℝ) ^ (-4 * δ₀ * (((n + 3) / 4 : ℕ) : ℝ)) := by
  let F := GaloisField 2 a
  let L := AlgebraicClosure F
  let ι : F →+* L := algebraMap F L
  have hcard : Nat.card F = 2 ^ a := GaloisField.card 2 a ha
  have hq4F : 4 ≤ Nat.card F := by rwa [hcard]
  set q : ℝ := ((2 ^ a : ℕ) : ℝ)
  have hqpos : 0 < q := by positivity
  set D : ℕ := (n + 3) / 4
  set D₁ : ℕ := (n + 1) / 4
  set d : ℕ := (n - 1) / 2
  set i0 : Fin k := ⟨0, hk⟩
  set C_h : ℕ := ∑ j ∈ Finset.univ.erase i0, (h i0 - h j).natDegree
  set m_eff : ℕ := D - (2 * t + C_h + 3)
  have hD_pos : 1 ≤ D := by omega
  have hsmall : 2 * t + C_h + 3 < D := by
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
    have hlt : ((2 * t + C_h + 3 : ℕ) : ℝ) < (D : ℝ) := by nlinarith
    exact_mod_cast hlt
  have ht_eta : (t : ℝ) ≤ η * (D : ℝ) := by
    have hle : (t : ℝ) ≤ ((2 * t + C_h + 3 : ℕ) : ℝ) := by exact_mod_cast (show t ≤ 2 * t + C_h + 3 by omega)
    exact hle.trans hmargin
  have hm_eff_ge : (1 - η) * (D : ℝ) ≤ (m_eff : ℝ) := by
    rw [show (m_eff : ℝ) = (D : ℝ) - ((2 * t + C_h + 3 : ℕ) : ℝ) by
      exact Nat.cast_sub hsmall.le]
    linarith
  have hm_eff_le_D1 : m_eff ≤ D₁ := by omega
  set Bfin := (Bset_finite (F := F) n).toFinset
  set Afin := (A1set_finite (F := F) n).toFinset
  set Wfin := (Wset_finite (F := F) n).toFinset
  set Mfin := (monicOfDegree_finite (F := F) n).toFinset
  let badB : F[X] → Prop := fun B ↦ t ≤ ∑ i : Fin k, deficitPow d (B + oddPart (h i))
  let badA1 : F[X] → F[X] → Prop := fun B a₁ ↦
    let B0 := B + oddPart (h i0)
    let S0 := sqfPart (C B0.leadingCoeff⁻¹ * B0)
    let rootsS0 := (S0.map ι).roots.toFinset
    m_eff ≤ (rootsS0.filter fun β ↦
      (Polynomial.hasseDeriv 2 (fibreRep n B a₁ + h i0)).eval₂ ι (sqrtL β) = 0).card
  let term : F[X] → ℝ := fun f ↦ ∏ i : Fin k, (moebius (f + h i) : ℝ)
  have hterm_abs : ∀ f : F[X], |term f| ≤ 1 := fun f ↦
    abs_prod_moebius_le_one Finset.univ (fun i ↦ f + h i)
  -- Split the triple sum into Piece 1, Piece 2, Piece 3.
  set P1 : ℝ := ∑ B ∈ Bfin.filter badB, ∑ a₁ ∈ Afin, ∑ w ∈ Wfin,
      term (fibreRep n B a₁ + fourPowComp w)
  set P2 : ℝ := ∑ B ∈ Bfin.filter (fun B ↦ ¬ badB B), ∑ a₁ ∈ Afin.filter (badA1 B), ∑ w ∈ Wfin,
      term (fibreRep n B a₁ + fourPowComp w)
  set P3 : ℝ := ∑ B ∈ Bfin.filter (fun B ↦ ¬ badB B), ∑ a₁ ∈ Afin.filter (fun a₁ ↦ ¬ badA1 B a₁),
      ∑ w ∈ Wfin, term (fibreRep n B a₁ + fourPowComp w)
  have hsplit_sum : (∑ f ∈ Mfin, term f) = P1 + P2 + P3 := by
    rw [sum_monicOfDegree_eq_triple_sum (by omega : 1 ≤ n),
      ← Finset.sum_filter_add_sum_filter_not Bfin badB]
    have hsplit23 :
        (∑ B ∈ Bfin.filter (fun B ↦ ¬ badB B),
            ∑ a₁ ∈ Afin, ∑ w ∈ Wfin, term (fibreRep n B a₁ + fourPowComp w)) = P2 + P3 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun B _ ↦ ?_
      exact (Finset.sum_filter_add_sum_filter_not Afin (badA1 B) _).symm
    rw [hsplit23, ← add_assoc]
  -- Cardinality helpers.
  have hcard_BAW : (Bfin.card : ℝ) * (Afin.card : ℝ) * (Wfin.card : ℝ) = q ^ (n : ℝ) := by
    have hnat : Bfin.card * Afin.card * Wfin.card = (2 ^ a) ^ n := by
      have hB : Bfin.card = Set.ncard (Bset F n) := by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
      have hA : Afin.card = Set.ncard (A1set F n) := by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
      have hW : Wfin.card = Set.ncard (Wset F n) := by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
      rw [hB, hA, hW, ncard_Bset_mul_A1set_mul_Wset (by omega : 1 ≤ n), hcard]
    have hcast : ((Bfin.card * Afin.card * Wfin.card : ℕ) : ℝ) = (((2 ^ a) ^ n : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, ← Real.rpow_natCast] at hcast
    exact hcast
  have hA_card : (Afin.card : ℝ) = q ^ (D₁ : ℝ) := by
    have hnat : Afin.card = (2 ^ a) ^ D₁ := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_A1set, hcard]
    rw [hnat, Nat.cast_pow, ← Real.rpow_natCast]
  have hW_card : (Wfin.card : ℝ) = q ^ (D : ℝ) := by
    have hnat : Wfin.card = (2 ^ a) ^ D := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_Wset, hcard]
    rw [hnat, Nat.cast_pow, ← Real.rpow_natCast]
  -- Bound Piece 1 via `ncard_monic_shifts_deficitPow_ge_le`.
  have hP1 : |P1| ≤ 10 * (k : ℝ) * q ^ ((n : ℝ) - (t : ℝ) / (2 * (k : ℝ))) := by
    let badF : Set F[X] :=
      {f : F[X] | f ∈ monicOfDegree F n ∧ t ≤ ∑ i : Fin k, deficitPow d (oddPart (f + h i))}
    have hbadF_fin : badF.Finite := (monicOfDegree_finite n).subset fun _ hf ↦ hf.1
    let Φ : F[X] × F[X] × F[X] → F[X] := fun p ↦ fibreRep n p.1 p.2.1 + fourPowComp p.2.2
    have himg_sub : ((Bfin.filter badB) ×ˢ (Afin ×ˢ Wfin)).image Φ ⊆ hbadF_fin.toFinset := by
      intro f hf
      obtain ⟨⟨B, a₁, w⟩, hp, rfl⟩ := Finset.mem_image.mp hf
      simp only [Finset.mem_product, Finset.mem_filter, Bfin, Afin, Wfin,
        Set.Finite.mem_toFinset] at hp
      rw [Set.Finite.mem_toFinset]
      refine ⟨fibreRep_add_fourPowComp_mem_monicOfDegree (by omega) hp.1.1 hp.2.1 hp.2.2, ?_⟩
      have hodd_eq : ∀ i : Fin k,
          oddPart (fibreRep n B a₁ + fourPowComp w + h i) = B + oddPart (h i) := fun i ↦ by
        rw [oddPart_add, oddPart_add_fourPowComp, oddPart_fibreRep]
      dsimp only [Φ]
      simpa only [hodd_eq] using hp.1.2
    have hcard_P1_nat :
        ((Bfin.filter badB).card * Afin.card * Wfin.card) ≤ Set.ncard badF := by
      calc (Bfin.filter badB).card * Afin.card * Wfin.card
          = ((Bfin.filter badB) ×ˢ (Afin ×ˢ Wfin)).card := by
            rw [Finset.card_product, Finset.card_product, mul_assoc]
        _ = (((Bfin.filter badB) ×ˢ (Afin ×ˢ Wfin)).image Φ).card :=
            (Finset.card_image_of_injective _ (fibreRep_add_fourPowComp_injective n)).symm
        _ ≤ hbadF_fin.toFinset.card := Finset.card_le_card himg_sub
        _ = Set.ncard badF := by rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    have hP1_card : |P1| ≤ ((Bfin.filter badB).card * Afin.card * Wfin.card : ℕ) := by
      calc |P1|
          ≤ ∑ B ∈ Bfin.filter badB, |∑ a₁ ∈ Afin, ∑ w ∈ Wfin,
              term (fibreRep n B a₁ + fourPowComp w)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ B ∈ Bfin.filter badB, ∑ a₁ ∈ Afin,
              |∑ w ∈ Wfin, term (fibreRep n B a₁ + fourPowComp w)| :=
            Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ B ∈ Bfin.filter badB, ∑ a₁ ∈ Afin, ∑ w ∈ Wfin,
              |term (fibreRep n B a₁ + fourPowComp w)| :=
            Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _B ∈ Bfin.filter badB, ∑ _a₁ ∈ Afin, ∑ _w ∈ Wfin, (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
              Finset.sum_le_sum fun _ _ ↦ hterm_abs _
        _ = ((Bfin.filter badB).card * Afin.card * Wfin.card : ℕ) := by
            simp [Nat.cast_mul, mul_assoc]
    have hncard_le : (Set.ncard badF : ℝ) ≤
        10 * (k : ℝ) * q ^ ((n : ℝ) - (t : ℝ) / (2 * (k : ℝ))) := by
      simpa only [q, hcard] using
        ncard_monic_shifts_deficitPow_ge_le (F := F) hq4F hk h (by omega : 1 ≤ n) hh_deg t
    exact hP1_card.trans ((by exact_mod_cast hcard_P1_nat : (_ : ℝ) ≤ (Set.ncard badF : ℝ)).trans hncard_le)
  -- Bound Piece 2 via `ncard_inactive_a1_le` and `hbal2`.
  have hP2 : |P2| ≤ q ^ (n : ℝ) * q ^ (-4 * δ₀ * (D : ℝ)) := by
    have hP2_B : ∀ B ∈ Bfin.filter (fun B ↦ ¬ badB B),
        |∑ a₁ ∈ Afin.filter (badA1 B), ∑ w ∈ Wfin, term (fibreRep n B a₁ + fourPowComp w)| ≤
          q ^ (D₁ : ℝ) * q ^ (D : ℝ) * q ^ (-4 * δ₀ * (D : ℝ)) := fun B hB ↦ by
      have hB_mem : B ∈ Bset F n := (Set.Finite.mem_toFinset (Bset_finite n)).mp (Finset.mem_filter.mp hB).1
      have hB_notbad : ¬ badB B := (Finset.mem_filter.mp hB).2
      have hB_good : ∑ i : Fin k, deficitPow d (B + oddPart (h i)) < t := Nat.lt_of_not_ge hB_notbad
      set B0 : F[X] := B + oddPart (h i0)
      set S0 : F[X] := sqfPart (C B0.leadingCoeff⁻¹ * B0)
      set rootsS0 : Finset L := (S0.map ι).roots.toFinset
      have hB0_ne : B0 ≠ 0 := by
        intro h0
        have hle : deficitPow d B0 ≤ ∑ i : Fin k, deficitPow d (B + oddPart (h i)) :=
          Finset.single_le_sum (f := fun i : Fin k ↦ deficitPow d (B + oddPart (h i)))
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i0)
        rw [h0, deficitPow_zero] at hle
        omega
      have hB0_deg_le : B0.natDegree ≤ d := by
        have ha0 : (0 : F[X]) ∈ A1set F n := by
          change (0 : F[X]).degree < ((D₁ : ℕ) : WithBot ℕ)
          rw [Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
        have hr0 := fibreRep_mem_monicOfDegree (by omega : 1 ≤ n) hB_mem ha0
        have hdegr : (fibreRep n B 0).degree = (n : WithBot ℕ) := by
          rw [Polynomial.degree_eq_natDegree hr0.1.ne_zero, hr0.2]
        have hlt : (h i0).degree < (fibreRep n B 0).degree := (hh_deg i0).trans_eq hdegr.symm
        have hm := hr0.1.add_of_left hlt
        have hd_add : (fibreRep n B 0 + h i0).natDegree = n := by
          have h1 : ((fibreRep n B 0 + h i0).natDegree : WithBot ℕ) = (n : WithBot ℕ) := by
            rw [← Polynomial.degree_eq_natDegree hm.ne_zero,
              Polynomial.degree_add_eq_left_of_degree_lt hlt, hdegr]
          exact WithBot.coe_injective h1
        have hodd : oddPart (fibreRep n B 0 + h i0) = B0 := by
          rw [oddPart_add, oddPart_fibreRep]
        rw [← hodd, Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro j hj
        rw [coeff_oddPart]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hd_add]; omega)
      have hroots0_le : rootsS0.card ≤ 2 * D := by
        have hB0m : (C B0.leadingCoeff⁻¹ * B0).Monic := by
          rw [mul_comm]; exact Polynomial.monic_mul_leadingCoeff_inv hB0_ne
        have hcardS : rootsS0.card = S0.natDegree :=
          (monic_squarefree_splits_finset (L := L) (sqfPart_monic _) (sqfPart_squarefree _)).2
        have hS0_le : S0.natDegree ≤ B0.natDegree := by
          have h1 : S0.natDegree ≤ (C B0.leadingCoeff⁻¹ * B0).natDegree := by
            rw [← natDegree_sqfPart_add_powPart hB0m]
            exact Nat.le_add_right _ _
          have h2 : (C B0.leadingCoeff⁻¹ * B0).natDegree = B0.natDegree :=
            Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hB0_ne))
          omega
        omega
      have hA1_bad_card : ((Afin.filter (badA1 B)).card : ℝ) ≤
          q ^ (D₁ : ℝ) * q ^ (-4 * δ₀ * (D : ℝ)) := by
        have hnat : (Afin.filter (badA1 B)).card ≤ (2 ^ a) ^ (D₁ - m_eff) * 2 ^ rootsS0.card := by
          have hsub : (↑(Afin.filter (badA1 B)) : Set F[X]) ⊆
              {a₁ : F[X] | a₁.degree < ((D₁ : ℕ) : WithBot ℕ) ∧
                m_eff ≤ (rootsS0.filter fun β ↦
                  (Polynomial.hasseDeriv 2 (fibreRep n B a₁ + h i0)).eval₂ ι (sqrtL β) = 0).card} := by
            intro a₁ ha₁
            rw [Finset.mem_coe, Finset.mem_filter] at ha₁
            exact ⟨(Set.Finite.mem_toFinset (A1set_finite n)).mp ha₁.1, ha₁.2⟩
          have hfin : ({a₁ : F[X] | a₁.degree < ((D₁ : ℕ) : WithBot ℕ) ∧
                m_eff ≤ (rootsS0.filter fun β ↦
                  (Polynomial.hasseDeriv 2 (fibreRep n B a₁ + h i0)).eval₂ ι (sqrtL β) = 0).card}).Finite :=
            (finite_degree_lt D₁).subset fun _ hp ↦ hp.1
          calc (Afin.filter (badA1 B)).card
              = Set.ncard (↑(Afin.filter (badA1 B)) : Set F[X]) := (Set.ncard_coe_finset _).symm
            _ ≤ Set.ncard _ := Set.ncard_le_ncard hsub hfin
            _ ≤ Nat.card F ^ (D₁ - m_eff) * 2 ^ rootsS0.card :=
                ncard_inactive_a1_le n B (h i0) rootsS0 m_eff
            _ = (2 ^ a) ^ (D₁ - m_eff) * 2 ^ rootsS0.card := by rw [hcard]
        have hreal : ((Afin.filter (badA1 B)).card : ℝ) ≤
            q ^ (D₁ - m_eff) * (2 : ℝ) ^ rootsS0.card := by
          have hcast : ((Afin.filter (badA1 B)).card : ℝ) ≤
              (((2 ^ a) ^ (D₁ - m_eff) * 2 ^ rootsS0.card : ℕ) : ℝ) := by exact_mod_cast hnat
          simpa [q, Nat.cast_mul, Nat.cast_pow] using hcast
        have hq_sub : q ^ (D₁ - m_eff) = q ^ (D₁ : ℝ) * q ^ (-(m_eff : ℝ)) := by
          rw [← Real.rpow_natCast, Nat.cast_sub hm_eff_le_D1, ← Real.rpow_add hqpos]
          congr 1
        have hbal := hbal2 D rootsS0.card m_eff hroots0_le hm_eff_ge
        calc ((Afin.filter (badA1 B)).card : ℝ)
            ≤ q ^ (D₁ - m_eff) * (2 : ℝ) ^ rootsS0.card := hreal
          _ = q ^ (D₁ : ℝ) * ((2 : ℝ) ^ rootsS0.card * q ^ (-(m_eff : ℝ))) := by
              rw [hq_sub]; ring
          _ ≤ q ^ (D₁ : ℝ) * q ^ (-4 * δ₀ * (D : ℝ)) :=
              mul_le_mul_of_nonneg_left hbal (Real.rpow_nonneg hqpos.le _)
      calc |∑ a₁ ∈ Afin.filter (badA1 B), ∑ w ∈ Wfin, term (fibreRep n B a₁ + fourPowComp w)|
          ≤ ∑ a₁ ∈ Afin.filter (badA1 B), |∑ w ∈ Wfin, term (fibreRep n B a₁ + fourPowComp w)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a₁ ∈ Afin.filter (badA1 B), ∑ w ∈ Wfin, |term (fibreRep n B a₁ + fourPowComp w)| :=
            Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _a₁ ∈ Afin.filter (badA1 B), ∑ _w ∈ Wfin, (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ hterm_abs _
        _ = ((Afin.filter (badA1 B)).card : ℝ) * (Wfin.card : ℝ) := by simp
        _ ≤ (q ^ (D₁ : ℝ) * q ^ (-4 * δ₀ * (D : ℝ))) * q ^ (D : ℝ) := by
            rw [hW_card]
            exact mul_le_mul_of_nonneg_right hA1_bad_card (Real.rpow_nonneg hqpos.le _)
        _ = q ^ (D₁ : ℝ) * q ^ (D : ℝ) * q ^ (-4 * δ₀ * (D : ℝ)) := by ring
    have hB_filt_le : ((Bfin.filter (fun B ↦ ¬ badB B)).card : ℝ) ≤ (Bfin.card : ℝ) := by
      exact_mod_cast Finset.card_filter_le Bfin _
    calc |P2|
        ≤ ∑ B ∈ Bfin.filter (fun B ↦ ¬ badB B),
            |∑ a₁ ∈ Afin.filter (badA1 B), ∑ w ∈ Wfin, term (fibreRep n B a₁ + fourPowComp w)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _B ∈ Bfin.filter (fun B ↦ ¬ badB B),
            (q ^ (D₁ : ℝ) * q ^ (D : ℝ) * q ^ (-4 * δ₀ * (D : ℝ))) :=
          Finset.sum_le_sum hP2_B
      _ = ((Bfin.filter (fun B ↦ ¬ badB B)).card : ℝ) *
            (q ^ (D₁ : ℝ) * q ^ (D : ℝ) * q ^ (-4 * δ₀ * (D : ℝ))) := by simp
      _ ≤ (Bfin.card : ℝ) * (q ^ (D₁ : ℝ) * q ^ (D : ℝ) * q ^ (-4 * δ₀ * (D : ℝ))) :=
          mul_le_mul_of_nonneg_right hB_filt_le (by positivity)
      _ = ((Bfin.card : ℝ) * (Afin.card : ℝ) * (Wfin.card : ℝ)) * q ^ (-4 * δ₀ * (D : ℝ)) := by
          rw [hA_card, hW_card]; ring
      _ = q ^ (n : ℝ) * q ^ (-4 * δ₀ * (D : ℝ)) := by rw [hcard_BAW]
  -- Bound Piece 3 via `piece3_good_fibre_bound`.
  have hP3 : |P3| ≤ q ^ (n : ℝ) * q ^ (1 / 2 : ℝ) * ((D : ℝ) + 1) * q ^ (-4 * δ₀ * (D : ℝ)) := by
    have hP3_Ba : ∀ B ∈ Bfin.filter (fun B ↦ ¬ badB B),
        ∀ a₁ ∈ Afin.filter (fun a₁ ↦ ¬ badA1 B a₁),
          |∑ w ∈ Wfin, term (fibreRep n B a₁ + fourPowComp w)| ≤
            q ^ (D : ℝ) * q ^ (1 / 2 : ℝ) * ((D : ℝ) + 1) * q ^ (-4 * δ₀ * (D : ℝ)) := fun B hB a₁ ha₁ ↦ by
      have hB_mem : B ∈ Bset F n :=
        (Set.Finite.mem_toFinset (Bset_finite n)).mp (Finset.mem_filter.mp hB).1
      have hB_good : ∑ i : Fin k, deficitPow d (B + oddPart (h i)) < t :=
        Nat.lt_of_not_ge (Finset.mem_filter.mp hB).2
      have ha₁_mem : a₁ ∈ A1set F n :=
        (Set.Finite.mem_toFinset (A1set_finite n)).mp (Finset.mem_filter.mp ha₁).1
      have ha₁_good := Nat.lt_of_not_ge (Finset.mem_filter.mp ha₁).2
      have hterm_eq : (∑ w ∈ Wfin, term (fibreRep n B a₁ + fourPowComp w)) =
          ∑ w ∈ Wfin, ∏ i : Fin k, (moebius (fibreRep n B a₁ + h i + fourPowComp w) : ℝ) := by
        refine Finset.sum_congr rfl fun w _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
        rw [add_right_comm]
      rw [hterm_eq]
      exact piece3_good_fibre_bound ha hAS hk hh_inj hn hh_deg hbal1 ht_eta hsmall
        hB_mem ha₁_mem hB_good ha₁_good
    have hB_filt_le : ((Bfin.filter (fun B ↦ ¬ badB B)).card : ℝ) ≤ (Bfin.card : ℝ) := by
      exact_mod_cast Finset.card_filter_le Bfin _
    have hA_filt_le : ∀ B, ((Afin.filter (fun a₁ ↦ ¬ badA1 B a₁)).card : ℝ) ≤ (Afin.card : ℝ) := fun B ↦ by
      exact_mod_cast Finset.card_filter_le Afin _
    calc |P3|
        ≤ ∑ B ∈ Bfin.filter (fun B ↦ ¬ badB B),
            |∑ a₁ ∈ Afin.filter (fun a₁ ↦ ¬ badA1 B a₁),
              ∑ w ∈ Wfin, term (fibreRep n B a₁ + fourPowComp w)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ B ∈ Bfin.filter (fun B ↦ ¬ badB B),
            ∑ a₁ ∈ Afin.filter (fun a₁ ↦ ¬ badA1 B a₁),
              |∑ w ∈ Wfin, term (fibreRep n B a₁ + fourPowComp w)| :=
          Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ B ∈ Bfin.filter (fun B ↦ ¬ badB B),
            ∑ _a₁ ∈ Afin.filter (fun a₁ ↦ ¬ badA1 B a₁),
              (q ^ (D : ℝ) * q ^ (1 / 2 : ℝ) * ((D : ℝ) + 1) * q ^ (-4 * δ₀ * (D : ℝ))) :=
          Finset.sum_le_sum fun B hB ↦ Finset.sum_le_sum fun a₁ ha₁ ↦ hP3_Ba B hB a₁ ha₁
      _ ≤ ∑ _B ∈ Bfin.filter (fun B ↦ ¬ badB B),
            ((Afin.card : ℝ) *
              (q ^ (D : ℝ) * q ^ (1 / 2 : ℝ) * ((D : ℝ) + 1) * q ^ (-4 * δ₀ * (D : ℝ)))) := by
          refine Finset.sum_le_sum fun B _ ↦ ?_
          simp only [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (hA_filt_le B) (by positivity)
      _ = ((Bfin.filter (fun B ↦ ¬ badB B)).card : ℝ) * ((Afin.card : ℝ) *
            (q ^ (D : ℝ) * q ^ (1 / 2 : ℝ) * ((D : ℝ) + 1) * q ^ (-4 * δ₀ * (D : ℝ)))) := by simp
      _ ≤ (Bfin.card : ℝ) * ((Afin.card : ℝ) *
            (q ^ (D : ℝ) * q ^ (1 / 2 : ℝ) * ((D : ℝ) + 1) * q ^ (-4 * δ₀ * (D : ℝ)))) :=
          mul_le_mul_of_nonneg_right hB_filt_le (by positivity)
      _ = ((Bfin.card : ℝ) * (Afin.card : ℝ) * (Wfin.card : ℝ)) *
            (q ^ (1 / 2 : ℝ) * ((D : ℝ) + 1) * q ^ (-4 * δ₀ * (D : ℝ))) := by
          rw [hW_card]; ring
      _ = q ^ (n : ℝ) * q ^ (1 / 2 : ℝ) * ((D : ℝ) + 1) * q ^ (-4 * δ₀ * (D : ℝ)) := by
          rw [hcard_BAW]; ring
  -- Combine all three pieces by triangle inequality.
  have htri : |P1 + P2 + P3| ≤ |P1| + |P2| + |P3| :=
    (abs_add_le (P1 + P2) P3).trans (add_le_add (abs_add_le P1 P2) le_rfl)
  rw [hsplit_sum]
  exact htri.trans (add_le_add (add_le_add hP1 hP2) hP3)

/-- **Complete `k`-point Chowla theorem in characteristic 2** parameterized by `VandermondeASBound a`. -/
theorem chowla_char_two_of_vandermonde_bound {a : ℕ}
    (hAS : VandermondeASBound a)
    (k : ℕ) (hk : k ≥ 1) (hq : ((2 ^ a : ℕ) : ℝ) > chowlaThreshold k) :
    ∃ δ > (0 : ℝ),
      ∀ h : Fin k → (GaloisField 2 a)[X], Function.Injective h →
        ∃ C > (0 : ℝ),
          ∀ n : ℕ, (∀ i, (h i).degree < n) →
            |((∑' f : monicOfDegree (GaloisField 2 a) n,
                ∏ i, moebius ((f : (GaloisField 2 a)[X]) + h i) : ℤ) : ℝ)| ≤
              C * ((2 ^ a : ℕ) : ℝ) ^ ((1 - δ) * n) := by
  classical
  let F := GaloisField 2 a
  set q : ℝ := ((2 ^ a : ℕ) : ℝ)
  have h64 : (64 : ℝ) < q := lt_of_le_of_lt (sixty_four_le_chowlaThreshold hk) hq
  have hq1 : (1 : ℝ) < q := by linarith
  have hqpos : 0 < q := by linarith
  have hq4 : 4 ≤ 2 ^ a := by
    have h4R : (4 : ℝ) ≤ ((2 ^ a : ℕ) : ℝ) := by linarith
    exact_mod_cast h4R
  have ha : a ≠ 0 := by
    intro h0
    subst h0
    norm_num [q] at h64
  have hcard : Nat.card F = 2 ^ a := GaloisField.card 2 a ha
  -- Extract exponential balance parameters `η, δ₀` depending ONLY on `k, q`.
  obtain ⟨η, hη_pos, hη_lt, δ₀, hδ₀_pos, _, hbal1, hbal2⟩ := chowla_threshold_balance k hk hq
  set η₀ : ℝ := η / 4
  have hη₀_pos : 0 < η₀ := by positivity
  have hk_posR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  set δ : ℝ := min (δ₀ / 2) (η₀ / (16 * (k : ℝ)))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_le1 : δ ≤ δ₀ / 2 := min_le_left _ _
  have hδ_le2 : δ ≤ η₀ / (16 * (k : ℝ)) := min_le_right _ _
  obtain ⟨C_poly, hC_poly_pos, hC_poly⟩ := exists_poly_exp_bound hq1 (show 0 < 2 * δ₀ by positivity)
  refine ⟨δ, hδ_pos, fun h hh_inj ↦ ?_⟩
  set i0 : Fin k := ⟨0, hk⟩
  set C_h : ℕ := ∑ j ∈ Finset.univ.erase i0, (h i0 - h j).natDegree
  -- Choose threshold `N₀ = N₀(k, q, h)`.
  set N₀ : ℕ := max 16 (max (⌈4 / η₀⌉₊ + 1)
    (max (⌈8 * ((C_h : ℝ) + 4) / η⌉₊ + 1) (⌈8 / η₀⌉₊ + 1)))
  set C : ℝ := max (q ^ (δ * (N₀ : ℝ))) (10 * (k : ℝ) + 1 + q ^ (1 / 2 : ℝ) * C_poly)
  have hC_pos : 0 < C := lt_of_lt_of_le (Real.rpow_pos_of_pos hqpos _) (le_max_left _ _)
  refine ⟨C, hC_pos, fun n hh_deg ↦ ?_⟩
  -- Convert the `tsum` over `monicOfDegree F n` into a finite sum in `ℝ`.
  have htsum_eq :
      ((∑' f : monicOfDegree F n, ∏ i : Fin k, moebius ((f : F[X]) + h i) : ℤ) : ℝ) =
        ∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
          ∏ i : Fin k, (moebius (f + h i) : ℝ) := by
    have htsum_int :
        (∑' f : monicOfDegree F n, ∏ i : Fin k, moebius ((f : F[X]) + h i)) =
          ∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
            ∏ i : Fin k, moebius (f + h i) := by
      let : Fintype (monicOfDegree F n) := (monicOfDegree_finite (F := F) n).fintype
      rw [tsum_fintype]
      exact Finset.sum_bij (fun (f : monicOfDegree F n) _ ↦ (f : F[X]))
        (fun f _ ↦ (Set.Finite.mem_toFinset (monicOfDegree_finite n)).mpr f.2)
        (fun _ _ _ _ heq ↦ Subtype.ext heq)
        (fun f hf ↦ ⟨⟨f, (Set.Finite.mem_toFinset (monicOfDegree_finite n)).mp hf⟩,
          Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [htsum_int, Int.cast_sum]
    refine Finset.sum_congr rfl fun f _ ↦ by rw [Int.cast_prod]
  rw [htsum_eq]
  -- Split `n < N₀` vs `N₀ ≤ n`.
  by_cases hn_lt : n < N₀
  · -- Small `n < N₀`: trivial triangle inequality bound `≤ q ^ n ≤ q ^ (δ * N₀) * q ^ ((1 - δ) * n)`.
    have hM_card : ((monicOfDegree_finite (F := F) n).toFinset.card : ℝ) = q ^ (n : ℝ) := by
      have hnat : (monicOfDegree_finite (F := F) n).toFinset.card = (2 ^ a) ^ n := by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_monicOfDegree, hcard]
      rw [hnat, Nat.cast_pow, ← Real.rpow_natCast]
    have htriv :
        |(∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
            ∏ i : Fin k, (moebius (f + h i) : ℝ))| ≤ q ^ (n : ℝ) := by
      calc |(∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
              ∏ i : Fin k, (moebius (f + h i) : ℝ))|
          ≤ ∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
              |∏ i : Fin k, (moebius (f + h i) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _f ∈ (monicOfDegree_finite (F := F) n).toFinset, (1 : ℝ) :=
            Finset.sum_le_sum fun f _ ↦ abs_prod_moebius_le_one Finset.univ (fun i ↦ f + h i)
        _ = q ^ (n : ℝ) := by simp [hM_card]
    have hsmall_pow : q ^ (n : ℝ) ≤ q ^ (δ * (N₀ : ℝ)) * q ^ ((1 - δ) * (n : ℝ)) := by
      rw [← Real.rpow_add hqpos]
      apply Real.rpow_le_rpow_of_exponent_le hq1.le
      have hnR : (n : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hn_lt.le
      nlinarith
    exact htriv.trans (hsmall_pow.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hqpos.le _)))
  · -- Large `n ≥ N₀`: apply three-piece bound.
    have hn_ge : N₀ ≤ n := Nat.le_of_not_lt hn_lt
    have hn16 : 16 ≤ n := (le_max_left _ _).trans hn_ge
    set D : ℕ := (n + 3) / 4
    set t : ℕ := ⌊η₀ * (D : ℝ)⌋₊
    have h4D_ge_n : (n : ℝ) ≤ 4 * (D : ℝ) := by
      have hnat : n ≤ 4 * D := by omega
      exact_mod_cast hnat
    have hn_ge1 : (4 / η₀ : ℝ) ≤ (n : ℝ) := by
      have h1 : ⌈4 / η₀⌉₊ ≤ n :=
        (Nat.le_succ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hn_ge))
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hn_ge2 : (8 * ((C_h : ℝ) + 4) / η : ℝ) ≤ (n : ℝ) := by
      have h1 : ⌈8 * ((C_h : ℝ) + 4) / η⌉₊ ≤ n :=
        (Nat.le_succ _).trans ((le_max_left _ _).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans hn_ge)))
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hn_ge3 : (8 / η₀ : ℝ) ≤ (n : ℝ) := by
      have h1 : ⌈8 / η₀⌉₊ ≤ n :=
        (Nat.le_succ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans hn_ge)))
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have ht_pos : 1 ≤ t := by
      apply Nat.le_floor
      have h1 : (1 : ℝ) ≤ η₀ * ((n : ℝ) / 4) := by
        have hmul := mul_le_mul_of_nonneg_left hn_ge1 hη₀_pos.le
        have hcancel : η₀ * (4 / η₀) = 4 := by field_simp [hη₀_pos.ne']
        linarith
      push_cast
      nlinarith
    have ht_le_real : (t : ℝ) ≤ η₀ * (D : ℝ) := Nat.floor_le (by positivity)
    have ht_gt_real : η₀ * (D : ℝ) - 1 < (t : ℝ) := by
      have := Nat.lt_floor_add_one (η₀ * (D : ℝ))
      linarith
    have hmargin : ((2 * t + C_h + 3 : ℕ) : ℝ) ≤ η * (D : ℝ) := by
      have hCh4 : (C_h : ℝ) + 4 ≤ (η / 2) * (D : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hn_ge2 hη_pos.le
        have hcancel : η * (8 * ((C_h : ℝ) + 4) / η) = 8 * ((C_h : ℝ) + 4) := by
          field_simp [hη_pos.ne']
        nlinarith
      push_cast
      dsimp only [η₀] at ht_le_real
      linarith
    have hlarge := chowla_large_n_bound ha hq4 hAS hk hh_inj (by omega : 4 ≤ n) hh_deg
      ht_pos hη_lt hbal1 hbal2 hmargin
    -- Compare each of the three exponents to `(1 - δ) * n`.
    have hexp1 : (n : ℝ) - (t : ℝ) / (2 * (k : ℝ)) ≤ (1 - δ) * (n : ℝ) := by
      have h1 : (1 : ℝ) / (2 * (k : ℝ)) ≤ η₀ / (16 * (k : ℝ)) * (n : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hn_ge3 (show (0 : ℝ) ≤ η₀ / (16 * (k : ℝ)) by positivity)
        have hcancel : η₀ / (16 * (k : ℝ)) * (8 / η₀) = 1 / (2 * (k : ℝ)) := by
          field_simp [hη₀_pos.ne', hk_posR.ne']
          ring
        linarith
      have h2 : η₀ * ((n : ℝ) / 4) - 1 ≤ (t : ℝ) := by nlinarith
      have h3 : η₀ / (8 * (k : ℝ)) * (n : ℝ) - 1 / (2 * (k : ℝ)) ≤ (t : ℝ) / (2 * (k : ℝ)) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (k : ℝ))]
        have hmul : (η₀ / (8 * (k : ℝ)) * (n : ℝ) - 1 / (2 * (k : ℝ))) * (2 * (k : ℝ)) =
            η₀ * ((n : ℝ) / 4) - 1 := by
          field_simp [hk_posR.ne']
          ring
        linarith
      have h4 : δ * (n : ℝ) ≤ (t : ℝ) / (2 * (k : ℝ)) := by
        have h5 : δ * (n : ℝ) ≤ η₀ / (16 * (k : ℝ)) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right hδ_le2 (Nat.cast_nonneg n)
        have hhalf : η₀ / (8 * (k : ℝ)) * (n : ℝ) = 2 * (η₀ / (16 * (k : ℝ)) * (n : ℝ)) := by ring
        linarith
      linarith
    have hexp2 : (n : ℝ) - 2 * δ₀ * (D : ℝ) ≤ (1 - δ) * (n : ℝ) := by
      have h1 : δ * (n : ℝ) ≤ (δ₀ / 2) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hδ_le1 (Nat.cast_nonneg n)
      nlinarith
    have hterm1 : 10 * (k : ℝ) * q ^ ((n : ℝ) - (t : ℝ) / (2 * (k : ℝ))) ≤
        10 * (k : ℝ) * q ^ ((1 - δ) * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1.le hexp1) (by positivity)
    have hterm2 : q ^ (n : ℝ) * q ^ (-4 * δ₀ * (D : ℝ)) ≤ 1 * q ^ ((1 - δ) * (n : ℝ)) := by
      rw [one_mul, ← Real.rpow_add hqpos]
      apply Real.rpow_le_rpow_of_exponent_le hq1.le
      have hnn : 0 ≤ 2 * δ₀ * (D : ℝ) := by positivity
      linarith
    have hterm3 : q ^ (n : ℝ) * q ^ (1 / 2 : ℝ) * ((D : ℝ) + 1) * q ^ (-4 * δ₀ * (D : ℝ)) ≤
        (q ^ (1 / 2 : ℝ) * C_poly) * q ^ ((1 - δ) * (n : ℝ)) := by
      have hsplit_rpow : q ^ (-4 * δ₀ * (D : ℝ)) =
          q ^ (-2 * δ₀ * (D : ℝ)) * q ^ (-2 * δ₀ * (D : ℝ)) := by
        rw [← Real.rpow_add hqpos]
        congr 1; ring
      have hq_exp : q ^ (n : ℝ) * q ^ (-2 * δ₀ * (D : ℝ)) ≤ q ^ ((1 - δ) * (n : ℝ)) := by
        rw [← Real.rpow_add hqpos]
        apply Real.rpow_le_rpow_of_exponent_le hq1.le
        linarith
      calc q ^ (n : ℝ) * q ^ (1 / 2 : ℝ) * ((D : ℝ) + 1) * q ^ (-4 * δ₀ * (D : ℝ))
          = q ^ (1 / 2 : ℝ) * (((D : ℝ) + 1) * q ^ (-2 * δ₀ * (D : ℝ))) *
              (q ^ (n : ℝ) * q ^ (-2 * δ₀ * (D : ℝ))) := by
            rw [hsplit_rpow]; ring
        _ ≤ q ^ (1 / 2 : ℝ) * C_poly * q ^ ((1 - δ) * (n : ℝ)) := by
            have hC_poly' : ((D : ℝ) + 1) * q ^ (-2 * δ₀ * (D : ℝ)) ≤ C_poly := by
              simpa only [neg_mul] using hC_poly D
            have h1 : q ^ (1 / 2 : ℝ) * (((D : ℝ) + 1) * q ^ (-2 * δ₀ * (D : ℝ))) ≤
                q ^ (1 / 2 : ℝ) * C_poly :=
              mul_le_mul_of_nonneg_left hC_poly' (Real.rpow_nonneg hqpos.le _)
            exact mul_le_mul h1 hq_exp (by positivity) (by positivity)
    calc |(∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
            ∏ i : Fin k, (moebius (f + h i) : ℝ))|
        ≤ 10 * (k : ℝ) * q ^ ((n : ℝ) - (t : ℝ) / (2 * (k : ℝ))) +
            q ^ (n : ℝ) * q ^ (-4 * δ₀ * (D : ℝ)) +
            q ^ (n : ℝ) * q ^ (1 / 2 : ℝ) * ((D : ℝ) + 1) * q ^ (-4 * δ₀ * (D : ℝ)) := hlarge
      _ ≤ 10 * (k : ℝ) * q ^ ((1 - δ) * (n : ℝ)) +
            1 * q ^ ((1 - δ) * (n : ℝ)) +
            (q ^ (1 / 2 : ℝ) * C_poly) * q ^ ((1 - δ) * (n : ℝ)) :=
          add_le_add (add_le_add hterm1 hterm2) hterm3
      _ = (10 * (k : ℝ) + 1 + q ^ (1 / 2 : ℝ) * C_poly) * q ^ ((1 - δ) * (n : ℝ)) := by ring
      _ ≤ C * q ^ ((1 - δ) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hqpos.le _)

end Assembly

end ChowlaAndTwinPrimeOverFqT
