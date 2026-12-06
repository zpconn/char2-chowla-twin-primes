import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Statements
import New.Algebra.BerlekampSwan
import New.Chowla.PowerfulDecay

/-!
# Four-Power Fibres, Infinity Residue Stability, Char-2 Pole-Order-1 Cube Law, and `M`-Twisted Freezing

Develops the characteristic-2 algebraic engine on four-power fibres `f_w = r + fourPowComp w`
(for Chowla) and `M`-twisted four-power fibres `f_w = r + M * fourPowComp w` (for Twin Primes):

1. **§1. Four-Power Composition & Hasse-Derivative Invariance**:
   `fourPowComp w := (w.comp (X ^ 2)) ^ 2`, its coefficient, degree, ring-homomorphism, and
   `oddPart`/`evenPart` laws, together with vanishing of its 1st, 2nd, and 3rd Hasse derivatives.
2. **§2. Infinity Residue Stability & Even/Odd `n` Freezing**:
   `resInfty_sub_eq_zero_of_degree` (`resInfty_eq_of_degree_diff`) and its odd-`n` constancy
   (`resInfty_N12_const_odd`) and even-`n` top-`(g + 1)` freezing (`resInfty_N12_const_even`).
3. **§3. Exact Char-2 Lucas Pole-Order-1 Cube Law at Simple Roots of `B(u) = 0`**:
   Sub-fibre freezing at `R(T^2)^2` (`resInfty_R_const_on_subfibre`), exact local Taylor mod `z^4`
   cube law (`resInfty_S_eq_sum_simple_poles`), and the master untwisted sub-fibre freezing
   theorem (`moebius_fourPower_subfibre_eq_psi2`).
4. **§4. Universal `M`-Twisted Modular-Inverse Mimicry & `W₂`-Shift / `W₃`-Norm Freezing**:
   Coprimality `isCoprime_Q_good_M`, the exact Wronskian shift `W2_shift_fourPowComp`, the
   master `M`-twisted sub-fibre freezing theorem (`moebius_M_twisted_subfibre_eq_psi2`), and the
   Route (a) even-`m` split helper (`even_deg_split_odd`).
-/

set_option autoImplicit false

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial UniqueFactorizationMonoid
open scoped Polynomial

/-! ## §1. Four-Power Composition & Hasse-Derivative Invariance -/

section FourPowerComp

variable {F : Type*} [Field F]

/-- `evenPart (p.comp (X ^ 2)) = p` over any field. -/
@[simp]
lemma evenPart_comp_X_sq (p : F[X]) : evenPart (p.comp (X ^ 2)) = p := by
  ext j
  rw [coeff_evenPart, coeff_comp_X_sq]
  have he : Even (2 * j) := ⟨j, by omega⟩
  simp [he]

/-- `oddPart (p.comp (X ^ 2)) = 0` over any field. -/
@[simp]
lemma oddPart_comp_X_sq (p : F[X]) : oddPart (p.comp (X ^ 2)) = 0 := by
  ext j
  rw [coeff_oddPart, coeff_comp_X_sq, Polynomial.coeff_zero]
  have ho : ¬ Even (2 * j + 1) := by
    rintro ⟨m, hm⟩
    omega
  simp [ho]

/-- `p ↦ p.comp (X ^ 2)` is injective. -/
lemma comp_X_sq_injective : Function.Injective (fun p : F[X] ↦ p.comp (X ^ 2)) := by
  intro p q h
  have := congrArg evenPart h
  simpa using this

/-- `natDegree` of `p.comp (X ^ 2)` is `2 * p.natDegree`. -/
lemma natDegree_comp_X_sq (p : F[X]) : (p.comp (X ^ 2)).natDegree = 2 * p.natDegree := by
  rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow, mul_comm]

/-- `leadingCoeff` of `p.comp (X ^ 2)` equals `p.leadingCoeff`. -/
lemma leadingCoeff_comp_X_sq (p : F[X]) : (p.comp (X ^ 2)).leadingCoeff = p.leadingCoeff := by
  by_cases hp : p = 0
  · simp [hp]
  · rw [Polynomial.leadingCoeff, natDegree_comp_X_sq, coeff_comp_X_sq]
    have he : Even (2 * p.natDegree) := ⟨p.natDegree, by omega⟩
    have hdiv : 2 * p.natDegree / 2 = p.natDegree := by omega
    rw [ite_eq_left he, hdiv]
    rfl

lemma monic_comp_X_sq {p : F[X]} (hp : p.Monic) : (p.comp (X ^ 2)).Monic := by
  rw [Polynomial.Monic, leadingCoeff_comp_X_sq, hp.leadingCoeff]

/-- The four-power composition `w ↦ w(T^2)^2`. In characteristic 2, this equals
`∑_j w_j^2 T^{4j}`. -/
noncomputable def fourPowComp (w : F[X]) : F[X] :=
  (w.comp (X ^ 2)) ^ 2

@[simp]
lemma fourPowComp_zero : fourPowComp (0 : F[X]) = 0 := by
  simp [fourPowComp]

@[simp]
lemma fourPowComp_one : fourPowComp (1 : F[X]) = 1 := by
  simp [fourPowComp]

lemma fourPowComp_mul (w₁ w₂ : F[X]) :
    fourPowComp (w₁ * w₂) = fourPowComp w₁ * fourPowComp w₂ := by
  unfold fourPowComp
  rw [Polynomial.mul_comp, mul_pow]

lemma fourPowComp_eq_comp_sq (w : F[X]) :
    fourPowComp w = (w ^ 2).comp (X ^ 2) := by
  unfold fourPowComp
  rw [sq (w.comp _), sq w, Polynomial.mul_comp]

lemma fourPowComp_eq_zero_iff (w : F[X]) : fourPowComp w = 0 ↔ w = 0 := by
  constructor
  · intro h
    unfold fourPowComp at h
    have h1 : w.comp (X ^ 2) = 0 := by
      rw [sq, mul_eq_zero, or_self] at h
      exact h
    exact comp_X_sq_injective (by simpa using h1)
  · rintro rfl
    exact fourPowComp_zero

lemma natDegree_fourPowComp (w : F[X]) : (fourPowComp w).natDegree = 4 * w.natDegree := by
  unfold fourPowComp
  rw [Polynomial.natDegree_pow, natDegree_comp_X_sq]
  ring

lemma degree_fourPowComp (w : F[X]) (hw : w ≠ 0) :
    (fourPowComp w).degree = ((4 * w.natDegree : ℕ) : WithBot ℕ) := by
  have hne : fourPowComp w ≠ 0 := by rwa [ne_eq, fourPowComp_eq_zero_iff]
  rw [Polynomial.degree_eq_natDegree hne, natDegree_fourPowComp]

lemma degree_fourPowComp_lt {D : ℕ} {w : F[X]} (hw : w.degree < (D : ℕ)) :
    (fourPowComp w).degree < ((4 * D : ℕ) : WithBot ℕ) := by
  by_cases h0 : w = 0
  · simp only [h0, fourPowComp_zero, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe _
  · rw [degree_fourPowComp w h0]
    rw [Polynomial.degree_eq_natDegree h0] at hw
    have hlt : w.natDegree < D := by exact_mod_cast hw
    have h4 : 4 * w.natDegree < 4 * D := by omega
    exact_mod_cast h4

lemma eval₂_fourPowComp {L : Type*} [CommRing L] (ι : F →+* L) (w : F[X]) (t : L) :
    (fourPowComp w).eval₂ ι t = (w.eval₂ ι (t ^ 2)) ^ 2 := by
  unfold fourPowComp
  rw [Polynomial.eval₂_pow, Polynomial.eval₂_comp]
  simp

variable [CharP F 2]

/-- In characteristic 2, the square of a polynomial has coefficients `(p.coeff (k/2))^2` at even
indices and `0` at odd indices. -/
lemma coeff_sq_char2 (p : F[X]) (k : ℕ) :
    (p ^ 2).coeff k = if Even k then (p.coeff (k / 2)) ^ 2 else 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [CharTwo.add_sq, Polynomial.coeff_add, hp, hq]
    split_ifs
    · rw [Polynomial.coeff_add, CharTwo.add_sq]
    · simp
  | monomial n a =>
    rw [sq, Polynomial.monomial_mul_monomial, Polynomial.coeff_monomial, ← sq]
    split_ifs with h1 h2 h3
    · subst h1
      have hdiv : (n + n) / 2 = n := by omega
      simp [hdiv]
    · exfalso
      exact h2 ⟨n, h1.symm⟩
    · rcases h3 with ⟨m, rfl⟩
      have hne : n ≠ m := by omega
      have hdiv : (m + m) / 2 = m := by omega
      simp [hdiv, Polynomial.coeff_monomial, hne]
    · rfl

/-- In characteristic 2, `p ^ 2 = (evenPart (p ^ 2)).comp (X ^ 2)`. -/
lemma sq_eq_evenPart_comp_X_sq (p : F[X]) : p ^ 2 = (evenPart (p ^ 2)).comp (X ^ 2) := by
  ext k
  rw [coeff_sq_char2, coeff_comp_X_sq]
  split_ifs with hk
  · rw [coeff_evenPart, coeff_sq_char2]
    have he : Even (2 * (k / 2)) := ⟨k / 2, by omega⟩
    have hdiv : 2 * (k / 2) / 2 = k / 2 := by omega
    simp [he, hdiv]
  · rfl

lemma fourPowComp_add (w₁ w₂ : F[X]) :
    fourPowComp (w₁ + w₂) = fourPowComp w₁ + fourPowComp w₂ := by
  unfold fourPowComp
  rw [Polynomial.add_comp, CharTwo.add_sq]

lemma fourPowComp_sub (w₁ w₂ : F[X]) :
    fourPowComp (w₁ - w₂) = fourPowComp w₁ - fourPowComp w₂ := by
  rw [CharTwo.sub_eq_add, CharTwo.sub_eq_add, fourPowComp_add]

lemma coeff_fourPowComp (w : F[X]) (k : ℕ) :
    (fourPowComp w).coeff k = if 4 ∣ k then (w.coeff (k / 4)) ^ 2 else 0 := by
  rw [fourPowComp_eq_comp_sq, coeff_comp_X_sq]
  by_cases h4 : 4 ∣ k
  · rcases h4 with ⟨j, rfl⟩
    have he1 : Even (4 * j) := ⟨2 * j, by omega⟩
    have he2 : Even (4 * j / 2) := ⟨j, by omega⟩
    have hdiv : 4 * j / 2 / 2 = j := by omega
    have hdiv4 : 4 * j / 4 = j := by omega
    have hdvd : 4 ∣ 4 * j := ⟨j, rfl⟩
    simp [he1, he2, hdiv, hdiv4, hdvd, coeff_sq_char2]
  · simp only [h4, ↓reduceIte]
    split_ifs with he
    · rw [coeff_sq_char2]
      have hne2 : ¬ Even (k / 2) := by
        rintro ⟨m, hm⟩
        rcases he with ⟨j, rfl⟩
        apply h4
        refine ⟨m, ?_⟩
        omega
      simp [hne2]
    · rfl

@[simp]
lemma coeff_fourPowComp_four_mul (w : F[X]) (j : ℕ) :
    (fourPowComp w).coeff (4 * j) = (w.coeff j) ^ 2 := by
  rw [coeff_fourPowComp]
  have hdvd : 4 ∣ 4 * j := ⟨j, rfl⟩
  have hdiv : 4 * j / 4 = j := by omega
  simp [hdvd, hdiv]

lemma coeff_fourPowComp_of_not_dvd (w : F[X]) {k : ℕ} (hk : ¬ 4 ∣ k) :
    (fourPowComp w).coeff k = 0 := by
  rw [coeff_fourPowComp]
  simp [hk]

/-- In characteristic 2, `C(4*j, k) = 0` for `k = 1, 2, 3`. -/
private lemma cast_choose_four_mul_eq_zero (j : ℕ) {k : ℕ} (hk : k = 1 ∨ k = 2 ∨ k = 3) :
    ((Nat.choose (4 * j) k : ℕ) : F) = 0 := by
  rw [CharP.cast_eq_zero_iff F 2]
  rcases hk with rfl | rfl | rfl
  · rw [Nat.choose_one_right]
    exact ⟨2 * j, by omega⟩
  · rw [Nat.choose_two_right]
    rcases j with _ | j
    · simp
    · refine ⟨(j + 1) * (4 * (j + 1) - 1), ?_⟩
      have : 4 * (j + 1) * (4 * (j + 1) - 1) = 2 * (2 * ((j + 1) * (4 * (j + 1) - 1))) := by ring
      omega
  · rcases j with _ | j
    · simp
    · have hmul : Nat.choose (4 * (j + 1)) 3 * Nat.factorial 3 =
          4 * (j + 1) * (4 * (j + 1) - 1) * (4 * (j + 1) - 2) := by
        have h1 := Nat.descFactorial_eq_factorial_mul_choose (4 * (j + 1)) 3
        simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, Nat.sub_zero] at h1
        linarith
      have hfac : Nat.factorial 3 = 6 := by decide
      rw [hfac] at hmul
      have h8 : 8 ∣ 4 * (j + 1) * (4 * (j + 1) - 1) * (4 * (j + 1) - 2) := by
        refine ⟨(j + 1) * (4 * (j + 1) - 1) * (2 * (j + 1) - 1), ?_⟩
        have hsub : 4 * (j + 1) - 2 = 2 * (2 * (j + 1) - 1) := by omega
        rw [hsub]
        ring
      rw [← hmul] at h8
      rcases h8 with ⟨m, hm⟩
      exact ⟨2 * m - Nat.choose (4 * (j + 1)) 3, by omega⟩

/-- Any polynomial supported on degrees divisible by `4` has vanishing 1st, 2nd, and 3rd
Hasse derivatives in characteristic 2. -/
lemma hasseDeriv_eq_zero_of_four_dvd_support {p : F[X]}
    (hp : ∀ m, ¬ 4 ∣ m → p.coeff m = 0) {k : ℕ} (hk : k = 1 ∨ k = 2 ∨ k = 3) :
    Polynomial.hasseDeriv k p = 0 := by
  ext m
  rw [Polynomial.hasseDeriv_coeff, Polynomial.coeff_zero]
  by_cases h4 : 4 ∣ m + k
  · rcases h4 with ⟨j, hj⟩
    rw [hj, cast_choose_four_mul_eq_zero j hk, zero_mul]
  · rw [hp (m + k) h4, mul_zero]

@[simp]
lemma hasseDeriv_one_fourPowComp (w : F[X]) :
    Polynomial.hasseDeriv 1 (fourPowComp w) = 0 :=
  hasseDeriv_eq_zero_of_four_dvd_support (fun _ hk ↦ coeff_fourPowComp_of_not_dvd w hk) (Or.inl rfl)

@[simp]
lemma hasseDeriv_two_fourPowComp (w : F[X]) :
    Polynomial.hasseDeriv 2 (fourPowComp w) = 0 :=
  hasseDeriv_eq_zero_of_four_dvd_support (fun _ hk ↦ coeff_fourPowComp_of_not_dvd w hk)
    (Or.inr (Or.inl rfl))

@[simp]
lemma hasseDeriv_three_fourPowComp (w : F[X]) :
    Polynomial.hasseDeriv 3 (fourPowComp w) = 0 :=
  hasseDeriv_eq_zero_of_four_dvd_support (fun _ hk ↦ coeff_fourPowComp_of_not_dvd w hk)
    (Or.inr (Or.inr rfl))

/-- In characteristic 2, `M ^ 4` is supported on degrees divisible by `4`, so its 1st, 2nd, and
3rd Hasse derivatives vanish. -/
lemma coeff_pow_four_of_not_dvd (M : F[X]) {k : ℕ} (hk : ¬ 4 ∣ k) : (M ^ 4).coeff k = 0 := by
  have h4 : M ^ 4 = (M ^ 2) ^ 2 := by ring
  rw [h4, coeff_sq_char2]
  split_ifs with he
  · rw [coeff_sq_char2]
    have hne2 : ¬ Even (k / 2) := by
      rintro ⟨m, hm⟩
      rcases he with ⟨j, rfl⟩
      exact hk ⟨m, by omega⟩
    simp [hne2]
  · rfl

lemma hasseDeriv_pow_four_eq_zero (M : F[X]) {k : ℕ} (hk : k = 1 ∨ k = 2 ∨ k = 3) :
    Polynomial.hasseDeriv k (M ^ 4) = 0 :=
  hasseDeriv_eq_zero_of_four_dvd_support (fun _ h ↦ coeff_pow_four_of_not_dvd M h) hk

omit [CharP F 2] in
@[simp]
lemma oddPart_add_fourPowComp (r w : F[X]) : oddPart (r + fourPowComp w) = oddPart r := by
  rw [oddPart_add, fourPowComp_eq_comp_sq, oddPart_comp_X_sq, add_zero]

omit [CharP F 2] in
@[simp]
lemma evenPart_add_fourPowComp (r w : F[X]) : evenPart (r + fourPowComp w) = evenPart r + w ^ 2 := by
  rw [evenPart_add, fourPowComp_eq_comp_sq, evenPart_comp_X_sq]

@[simp]
lemma hasseDeriv_one_add_fourPowComp (r w : F[X]) :
    Polynomial.hasseDeriv 1 (r + fourPowComp w) = Polynomial.hasseDeriv 1 r := by
  rw [map_add, hasseDeriv_one_fourPowComp, add_zero]

@[simp]
lemma hasseDeriv_two_add_fourPowComp (r w : F[X]) :
    Polynomial.hasseDeriv 2 (r + fourPowComp w) = Polynomial.hasseDeriv 2 r := by
  rw [map_add, hasseDeriv_two_fourPowComp, add_zero]

@[simp]
lemma hasseDeriv_three_add_fourPowComp (r w : F[X]) :
    Polynomial.hasseDeriv 3 (r + fourPowComp w) = Polynomial.hasseDeriv 3 r := by
  rw [map_add, hasseDeriv_three_fourPowComp, add_zero]

/-- In characteristic 2, `hasseDeriv 2 (B(X^2)) = (derivative B)(X^2)`. -/
lemma hasseDeriv_two_comp_X_sq (B : F[X]) :
    Polynomial.hasseDeriv 2 (B.comp (X ^ 2)) = (Polynomial.derivative B).comp (X ^ 2) := by
  ext k
  rw [Polynomial.hasseDeriv_coeff, coeff_comp_X_sq, coeff_comp_X_sq]
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · have he1 : Even (2 * j) := ⟨j, by omega⟩
    have he2 : Even (2 * j + 2) := ⟨j + 1, by omega⟩
    have hdiv1 : 2 * j / 2 = j := by omega
    have hdiv2 : (2 * j + 2) / 2 = j + 1 := by omega
    simp only [he1, he2, ↓reduceIte, hdiv1, hdiv2, Polynomial.coeff_derivative]
    have hchoose : ((Nat.choose (2 * j + 2) 2 : ℕ) : F) = ((j + 1 : ℕ) : F) := by
      have hval : Nat.choose (2 * j + 2) 2 = (j + 1) * (2 * j + 1) := by
        rw [Nat.choose_two_right]
        have : (2 * j + 2) * (2 * j + 2 - 1) = 2 * ((j + 1) * (2 * j + 1)) := by
          have : 2 * j + 2 - 1 = 2 * j + 1 := by omega
          rw [this]
          ring
        omega
      have hodd : ((2 * j + 1 : ℕ) : F) = 1 := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
          CharTwo.two_eq_zero, zero_mul, zero_add]
      rw [hval, Nat.cast_mul, hodd, mul_one]
    rw [hchoose, mul_comm]
    simp [Nat.cast_add]
  · have ho1 : ¬ Even (2 * j + 1) := by
      rintro ⟨m, hm⟩
      omega
    have ho2 : ¬ Even (2 * j + 1 + 2) := by
      rintro ⟨m, hm⟩
      omega
    simp [ho1, ho2]

omit [CharP F 2] in
/-- Composition identity for `hasseDeriv k (hasseDeriv l p)`. -/
lemma hasseDeriv_comp_apply (k l : ℕ) (p : F[X]) :
    Polynomial.hasseDeriv k (Polynomial.hasseDeriv l p) =
      C ((Nat.choose (k + l) k : ℕ) : F) * Polynomial.hasseDeriv (k + l) p := by
  have h := congrArg (fun f ↦ f p) (Polynomial.hasseDeriv_comp (R := F) k l)
  rw [LinearMap.comp_apply, LinearMap.smul_apply, nsmul_eq_mul, ← Polynomial.C_eq_natCast] at h
  exact h

/-- In characteristic 2, `hasseDeriv 3 r = (derivative (oddPart r))(X^2)`. -/
lemma hasseDeriv_three_eq_derivative_oddPart_comp_sq (r : F[X]) :
    Polynomial.hasseDeriv 3 r = (Polynomial.derivative (oddPart r)).comp (X ^ 2) := by
  have hcomp : Polynomial.hasseDeriv 2 (Polynomial.hasseDeriv 1 r) =
      Polynomial.hasseDeriv 3 r := by
    rw [hasseDeriv_comp_apply 2 1 r]
    have h3 : ((Nat.choose 3 2 : ℕ) : F) = 1 := by
      rw [show Nat.choose 3 2 = 3 by decide]
      have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
      change ((2 + 1 : ℕ) : F) = 1
      rw [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, h2, zero_add]
    rw [h3, map_one, one_mul]
  rw [← hcomp, Polynomial.hasseDeriv_one, derivative_eq_oddPart_comp_sq, hasseDeriv_two_comp_X_sq]

end FourPowerComp

/-! ## §2. Infinity Residue Stability & Even/Odd `n` Freezing -/

section ResInftyStability

variable {F : Type*} [Field F]

/-- Auxiliary top-coefficient extraction: if `deg u < deg A`, then
`(B * u).coeff (A.natDegree + B.natDegree - 1) = B.leadingCoeff * u.coeff (A.natDegree - 1)`
when `A.natDegree ≠ 0`. -/
private lemma coeff_mul_sub_one_of_degree_lt' {A B u : F[X]} (hA : A ≠ 0)
    (hu : u.degree < A.degree) (hdA : A.natDegree ≠ 0) :
    (B * u).coeff (A.natDegree + B.natDegree - 1) = B.leadingCoeff * u.coeff (A.natDegree - 1) := by
  rw [Polynomial.coeff_mul]
  have hmem : (B.natDegree, A.natDegree - 1) ∈
      Finset.antidiagonal (A.natDegree + B.natDegree - 1) := by
    rw [Finset.mem_antidiagonal]
    omega
  rw [Finset.sum_eq_single (B.natDegree, A.natDegree - 1)]
  · rw [Polynomial.coeff_natDegree]
  · intro p hp hne
    rw [Finset.mem_antidiagonal] at hp
    by_cases h1 : B.natDegree < p.1
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h1, zero_mul]
    · have h2 : A.natDegree - 1 < p.2 := by
        by_contra hle
        apply hne
        ext <;> dsimp <;> omega
      have hu_coeff : u.coeff p.2 = 0 := by
        by_cases hu0 : u = 0
        · simp [hu0]
        · apply Polynomial.coeff_eq_zero_of_natDegree_lt
          rw [Polynomial.degree_eq_natDegree hu0, Polynomial.degree_eq_natDegree hA] at hu
          have hlt : u.natDegree < A.natDegree := WithBot.coe_lt_coe.mp hu
          omega
      rw [hu_coeff, mul_zero]
  · intro hnot
    exact absurd hmem hnot

/-- **Infinity Residue Stability**: if `Q₁, Q₂ ≠ 0` and either `P = 0`, `Q₁ = Q₂`, or
`deg P + deg (Q₁ - Q₂) + 2 ≤ deg Q₁ + deg Q₂`, then `resInfty P Q₁ = resInfty P Q₂`. -/
theorem resInfty_sub_eq_zero_of_degree {P Q₁ Q₂ : F[X]} (hQ₁ : Q₁ ≠ 0) (hQ₂ : Q₂ ≠ 0)
    (h : P = 0 ∨ Q₁ = Q₂ ∨ P.natDegree + (Q₁ - Q₂).natDegree + 2 ≤ Q₁.natDegree + Q₂.natDegree) :
    resInfty P Q₁ = resInfty P Q₂ := by
  rcases h with rfl | rfl | hdeg
  · simp
  · rfl
  · by_cases hP : P = 0
    · simp [hP]
    by_cases hQeq : Q₁ = Q₂
    · simp [hQeq]
    have hQ₁_pos : Q₁.natDegree ≠ 0 := by
      intro hd1
      have hQ₂_pos : 0 < Q₂.natDegree := by omega
      have hlt : Q₁.natDegree < Q₂.natDegree := by omega
      have hdiff_deg : (Q₁ - Q₂).natDegree = Q₂.natDegree := by
        rw [← neg_sub, Polynomial.natDegree_neg, Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt]
      omega
    have hQ₂_pos : Q₂.natDegree ≠ 0 := by
      intro hd2
      have hQ₁_pos' : 0 < Q₁.natDegree := by omega
      have hlt : Q₂.natDegree < Q₁.natDegree := by omega
      have hdiff_deg : (Q₁ - Q₂).natDegree = Q₁.natDegree :=
        Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt
      omega
    let q₁ := P / Q₁
    let r₁ := P % Q₁
    let q₂ := P / Q₂
    let r₂ := P % Q₂
    have hdiv₁ : Q₁ * q₁ + r₁ = P := EuclideanDomain.div_add_mod P Q₁
    have hdiv₂ : Q₂ * q₂ + r₂ = P := EuclideanDomain.div_add_mod P Q₂
    have hr₁_deg : r₁.degree < Q₁.degree := Polynomial.degree_mod_lt P hQ₁
    have hr₂_deg : r₂.degree < Q₂.degree := Polynomial.degree_mod_lt P hQ₂
    have hident : (q₂ - q₁) * (Q₁ * Q₂) = (r₁ * Q₂ - r₂ * Q₁) - P * (Q₂ - Q₁) := by
      linear_combination Q₁ * hdiv₂ - Q₂ * hdiv₁
    have hQ₁₂_ne : Q₁ * Q₂ ≠ 0 := mul_ne_zero hQ₁ hQ₂
    have hdeg_r₁Q₂ : (r₁ * Q₂).degree < (Q₁ * Q₂).degree := by
      by_cases hr₁0 : r₁ = 0
      · simp only [hr₁0, zero_mul, Polynomial.degree_zero]
        exact bot_lt_iff_ne_bot.mpr (Polynomial.degree_ne_bot.mpr hQ₁₂_ne)
      · rw [Polynomial.degree_mul, Polynomial.degree_mul]
        exact WithBot.add_lt_add_right (Polynomial.degree_ne_bot.mpr hQ₂) hr₁_deg
    have hdeg_r₂Q₁ : (r₂ * Q₁).degree < (Q₁ * Q₂).degree := by
      by_cases hr₂0 : r₂ = 0
      · simp only [hr₂0, zero_mul, Polynomial.degree_zero]
        exact bot_lt_iff_ne_bot.mpr (Polynomial.degree_ne_bot.mpr hQ₁₂_ne)
      · rw [Polynomial.degree_mul, Polynomial.degree_mul, add_comm Q₁.degree]
        exact WithBot.add_lt_add_right (Polynomial.degree_ne_bot.mpr hQ₁) hr₂_deg
    have hQdiff' : Q₂ - Q₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hQeq)
    have hdeg_PQdiff_nat : (P * (Q₂ - Q₁)).natDegree ≤ Q₁.natDegree + Q₂.natDegree - 2 := by
      rw [Polynomial.natDegree_mul hP hQdiff', ← neg_sub Q₁ Q₂, Polynomial.natDegree_neg]
      omega
    have hdeg_PQdiff : (P * (Q₂ - Q₁)).degree < (Q₁ * Q₂).degree := by
      rw [Polynomial.degree_eq_natDegree (mul_ne_zero hP hQdiff'),
        Polynomial.degree_eq_natDegree hQ₁₂_ne, Polynomial.natDegree_mul hQ₁ hQ₂]
      have hlt : (P * (Q₂ - Q₁)).natDegree < Q₁.natDegree + Q₂.natDegree := by omega
      exact_mod_cast hlt
    have hdeg_rhs : ((r₁ * Q₂ - r₂ * Q₁) - P * (Q₂ - Q₁)).degree < (Q₁ * Q₂).degree := by
      refine (Polynomial.degree_sub_le _ _).trans_lt (max_lt ?_ hdeg_PQdiff)
      exact (Polynomial.degree_sub_le _ _).trans_lt (max_lt hdeg_r₁Q₂ hdeg_r₂Q₁)
    have hq_eq : q₁ = q₂ := by
      by_contra hne
      have hsub_ne : q₂ - q₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      have hge : (Q₁ * Q₂).degree ≤ ((q₂ - q₁) * (Q₁ * Q₂)).degree := by
        rw [Polynomial.degree_eq_natDegree hQ₁₂_ne,
          Polynomial.degree_eq_natDegree (mul_ne_zero hsub_ne hQ₁₂_ne),
          Polynomial.natDegree_mul hsub_ne hQ₁₂_ne]
        exact_mod_cast (Nat.le_add_left (Q₁ * Q₂).natDegree (q₂ - q₁).natDegree)
      rw [hident] at hge
      exact not_lt_of_ge hge hdeg_rhs
    have hr_eq : r₁ * Q₂ - r₂ * Q₁ = P * (Q₂ - Q₁) := by
      rw [hq_eq, sub_self, zero_mul] at hident
      exact sub_eq_zero.mp hident.symm
    have hcoeff0 : (r₁ * Q₂ - r₂ * Q₁).coeff (Q₁.natDegree + Q₂.natDegree - 1) = 0 := by
      rw [hr_eq]
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      omega
    rw [Polynomial.coeff_sub, mul_comm r₁ Q₂, mul_comm r₂ Q₁,
      coeff_mul_sub_one_of_degree_lt' hQ₁ hr₁_deg hQ₁_pos,
      add_comm Q₁.natDegree Q₂.natDegree,
      coeff_mul_sub_one_of_degree_lt' hQ₂ hr₂_deg hQ₂_pos, sub_eq_zero] at hcoeff0
    unfold resInfty
    simp only [hQ₁_pos, hQ₂_pos, ↓reduceIte]
    have hl₁ : Q₁.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ₁
    have hl₂ : Q₂.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ₂
    rw [div_eq_div_iff hl₁ hl₂]
    change r₁.coeff (Q₁.natDegree - 1) * Q₂.leadingCoeff = r₂.coeff (Q₂.natDegree - 1) * Q₁.leadingCoeff
    linear_combination hcoeff0

/-- Alias for `resInfty_sub_eq_zero_of_degree`. -/
lemma resInfty_eq_of_degree_diff {P Q₁ Q₂ : F[X]} (hQ₁ : Q₁ ≠ 0) (hQ₂ : Q₂ ≠ 0)
    (h : P = 0 ∨ Q₁ = Q₂ ∨ P.natDegree + (Q₁ - Q₂).natDegree + 2 ≤ Q₁.natDegree + Q₂.natDegree) :
    resInfty P Q₁ = resInfty P Q₂ :=
  resInfty_sub_eq_zero_of_degree hQ₁ hQ₂ h

/-- Canceling a common nonzero right factor inside `resInfty`. -/
lemma resInfty_mul_right_cancel {P Q C : F[X]} (hC : C ≠ 0) :
    resInfty (P * C) (Q * C) = resInfty P Q := by
  by_cases hQ : Q = 0
  · simp [hQ]
  by_cases hdQ : Q.natDegree = 0
  · have hQu : IsUnit Q := Polynomial.isUnit_iff_degree_eq_zero.mpr
      (by rw [Polynomial.degree_eq_natDegree hQ, hdQ]; rfl)
    obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp hQu
    have hQC_dvd : Q * C ∣ P * C := ⟨P * u, by linear_combination P * C * hu.symm⟩
    have hmod0 : (P * C) % (Q * C) = 0 := EuclideanDomain.mod_eq_zero.mpr hQC_dvd
    unfold resInfty
    simp [hdQ, hmod0]
  · have hmod : (P * C) % (Q * C) = (P % Q) * C := by
      have hdiv := EuclideanDomain.div_add_mod P Q
      have hdeg_lt : ((P % Q) * C).degree < (Q * C).degree := by
        by_cases hr0 : P % Q = 0
        · simp only [hr0, zero_mul, Polynomial.degree_zero]
          exact bot_lt_iff_ne_bot.mpr (Polynomial.degree_ne_bot.mpr (mul_ne_zero hQ hC))
        · rw [Polynomial.degree_mul, Polynomial.degree_mul]
          exact WithBot.add_lt_add_right (Polynomial.degree_ne_bot.mpr hC)
            (Polynomial.degree_mod_lt P hQ)
      have hdvd : Q * C ∣ P * C - (P % Q) * C := ⟨P / Q, by linear_combination C * hdiv.symm⟩
      have hsub0 : (P * C - (P % Q) * C) % (Q * C) = 0 := EuclideanDomain.mod_eq_zero.mpr hdvd
      rw [Polynomial.sub_mod, sub_eq_zero] at hsub0
      rw [hsub0, (Polynomial.mod_eq_self_iff (mul_ne_zero hQ hC)).mpr hdeg_lt]
    unfold resInfty
    have hdQC : Q.natDegree + C.natDegree ≠ 0 := by omega
    rw [Polynomial.natDegree_mul hQ hC, Polynomial.leadingCoeff_mul]
    simp only [hdQ, hdQC, ↓reduceIte, hmod]
    rw [mul_comm (P % Q) C, coeff_mul_sub_one_of_degree_lt' hQ (Polynomial.degree_mod_lt P hQ) hdQ]
    have hlC : C.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hC
    rw [mul_comm Q.leadingCoeff C.leadingCoeff, mul_div_mul_left _ _ hlC]

/-- `resInfty` commutes with field embeddings `ι : F →+* L`. -/
lemma resInfty_map {L : Type*} [Field L] (ι : F →+* L) (P Q : F[X]) :
    resInfty (P.map ι) (Q.map ι) = ι (resInfty P Q) := by
  by_cases hQ : Q = 0
  · simp [hQ]
  have hQmap : Q.map ι ≠ 0 := fun h0 ↦ hQ (Polynomial.map_injective ι ι.injective (by simpa using h0))
  have hmod : (P.map ι) % (Q.map ι) = (P % Q).map ι := by
    have hdiv := EuclideanDomain.div_add_mod P Q
    have hdeg_lt : ((P % Q).map ι).degree < (Q.map ι).degree := by
      rw [Polynomial.degree_map_eq_of_injective ι.injective,
        Polynomial.degree_map_eq_of_injective ι.injective]
      exact Polynomial.degree_mod_lt P hQ
    have hdvd : Q.map ι ∣ P.map ι - (P % Q).map ι := by
      refine ⟨(P / Q).map ι, ?_⟩
      have hm := congrArg (Polynomial.map ι) hdiv
      simp only [Polynomial.map_add, Polynomial.map_mul] at hm
      linear_combination -hm
    have hsub0 : (P.map ι - (P % Q).map ι) % (Q.map ι) = 0 := EuclideanDomain.mod_eq_zero.mpr hdvd
    rw [Polynomial.sub_mod, sub_eq_zero] at hsub0
    rw [hsub0, (Polynomial.mod_eq_self_iff hQmap).mpr hdeg_lt]
  unfold resInfty
  rw [Polynomial.natDegree_map_eq_of_injective ι.injective,
    Polynomial.leadingCoeff_map_of_injective ι.injective]
  split_ifs with h0
  · simp
  · rw [hmod, Polynomial.coeff_map, map_div₀]

/-- Partial-fraction additivity of `resInfty` over any finset of pairwise coprime denominators. -/
lemma resInfty_partial_fraction_finset {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (A U : ι → F[X]) (N : F[X])
    (hne : ∀ i ∈ s, A i ≠ 0)
    (hcop : (s : Set ι).Pairwise (fun i j ↦ IsCoprime (A i) (A j)))
    (hdvd : ∀ i ∈ s, A i ∣ (∏ j ∈ s.erase i, A j) * U i - N) :
    resInfty N (∏ i ∈ s, A i) = ∑ i ∈ s, resInfty (U i) (A i) := by
  induction s using Finset.induction_on generalizing N with
  | empty =>
    simp [resInfty]
  | insert a s ha ih =>
    have ha_ne : A a ≠ 0 := hne a (Finset.mem_insert_self a s)
    have hs_ne : ∀ i ∈ s, A i ≠ 0 := fun i hi ↦ hne i (Finset.mem_insert_of_mem hi)
    have hP_ne : (∏ j ∈ s, A j) ≠ 0 := Finset.prod_ne_zero_iff.mpr hs_ne
    have hcop_aP : IsCoprime (A a) (∏ j ∈ s, A j) :=
      IsCoprime.prod_right fun j hj ↦
        hcop (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hj) (fun h ↦ ha (h ▸ hj))
    have ⟨x, y, hxy⟩ := hcop_aP
    let V : F[X] := x * N
    have hV : (∏ j ∈ s, A j) ∣ A a * V - N := by
      refine ⟨-(y * N), ?_⟩
      have hmul := congrArg (· * N) hxy
      linear_combination hmul
    have hUa : A a ∣ (∏ j ∈ s, A j) * U a - N := by
      simpa [Finset.erase_insert ha] using hdvd a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      resInfty_partial_fraction hcop_aP ha_ne hP_ne hUa hV]
    congr 1
    refine ih V hs_ne (hcop.mono (by simp)) fun i hi ↦ ?_
    have hia : i ≠ a := fun h ↦ ha (h ▸ hi)
    have hAi_dvd_P : A i ∣ ∏ j ∈ s, A j := Finset.dvd_prod_of_mem A hi
    have hAi_V : A i ∣ A a * V - N := hAi_dvd_P.trans hV
    have hAi_Ui : A i ∣ A a * ((∏ j ∈ s.erase i, A j) * U i) - N := by
      have h1 := hdvd i (Finset.mem_insert_of_mem hi)
      have her : (insert a s).erase i = insert a (s.erase i) := Finset.erase_insert_of_ne hia.symm
      rw [her, Finset.prod_insert (fun h ↦ ha (Finset.mem_of_mem_erase h)), mul_assoc] at h1
      exact h1
    have hsub : A i ∣ A a * ((∏ j ∈ s.erase i, A j) * U i - V) := by
      have heq : A a * ((∏ j ∈ s.erase i, A j) * U i - V) =
          (A a * ((∏ j ∈ s.erase i, A j) * U i) - N) - (A a * V - N) := by ring
      rw [heq]
      exact dvd_sub hAi_Ui hAi_V
    have hcop_ia : IsCoprime (A i) (A a) :=
      hcop (Finset.mem_insert_of_mem hi) (Finset.mem_insert_self a s) hia
    exact hcop_ia.dvd_of_dvd_mul_left hsub

/-- Upper bound `(hasseDeriv k r).natDegree ≤ r.natDegree - k`. -/
lemma natDegree_hasseDeriv_le (k : ℕ) (r : F[X]) :
    (Polynomial.hasseDeriv k r).natDegree ≤ r.natDegree - k := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro m hm
  rw [Polynomial.hasseDeriv_coeff]
  have hgt : r.natDegree < m + k := by omega
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero]

/-- If `r.natDegree < k`, then `hasseDeriv k r = 0`. -/
lemma hasseDeriv_eq_zero_of_natDegree_lt {k : ℕ} {r : F[X]} (h : r.natDegree < k) :
    Polynomial.hasseDeriv k r = 0 := by
  ext m
  rw [Polynomial.hasseDeriv_coeff, Polynomial.coeff_zero]
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : r.natDegree < m + k), mul_zero]

/-- Upper bound for `N12 = X^3 * (f2^3 + f1 * f2 * f3)` when `r` has degree `n ≥ 2`. -/
lemma natDegree_N12_le {r : F[X]} (hn : 2 ≤ r.natDegree) :
    (X ^ 3 * (Polynomial.hasseDeriv 2 r ^ 3 +
      Polynomial.hasseDeriv 1 r * Polynomial.hasseDeriv 2 r * Polynomial.hasseDeriv 3 r)).natDegree ≤
      3 * r.natDegree - 3 := by
  set n := r.natDegree
  set f1 := Polynomial.hasseDeriv 1 r
  set f2 := Polynomial.hasseDeriv 2 r
  set f3 := Polynomial.hasseDeriv 3 r
  have hf1 : f1.natDegree ≤ n - 1 := natDegree_hasseDeriv_le 1 r
  have hf2 : f2.natDegree ≤ n - 2 := natDegree_hasseDeriv_le 2 r
  have hf3 : f3.natDegree ≤ n - 3 := natDegree_hasseDeriv_le 3 r
  have hterm1 : (f2 ^ 3).natDegree ≤ 3 * n - 6 := by
    calc (f2 ^ 3).natDegree ≤ 3 * f2.natDegree := Polynomial.natDegree_pow_le
      _ ≤ 3 * (n - 2) := Nat.mul_le_mul_left 3 hf2
      _ = 3 * n - 6 := by omega
  have hterm2 : (f1 * f2 * f3).natDegree ≤ 3 * n - 6 := by
    by_cases h0 : f1 * f2 * f3 = 0
    · simp [h0]
    · have hf3_ne : f3 ≠ 0 := right_ne_zero_of_mul h0
      have hn3 : 3 ≤ n := by
        by_contra hlt
        exact hf3_ne (hasseDeriv_eq_zero_of_natDegree_lt (by omega))
      calc (f1 * f2 * f3).natDegree
          ≤ (f1 * f2).natDegree + f3.natDegree := Polynomial.natDegree_mul_le
        _ ≤ f1.natDegree + f2.natDegree + f3.natDegree :=
            Nat.add_le_add_right Polynomial.natDegree_mul_le _
        _ ≤ (n - 1) + (n - 2) + (n - 3) := by omega
        _ = 3 * n - 6 := by omega
  have hsum : (f2 ^ 3 + f1 * f2 * f3).natDegree ≤ 3 * n - 6 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le hterm1 hterm2)
  calc (X ^ 3 * (f2 ^ 3 + f1 * f2 * f3)).natDegree
      ≤ (X ^ 3 : F[X]).natDegree + (f2 ^ 3 + f1 * f2 * f3).natDegree := Polynomial.natDegree_mul_le
    _ = 3 + (f2 ^ 3 + f1 * f2 * f3).natDegree := by rw [Polynomial.natDegree_X_pow]
    _ ≤ 3 + (3 * n - 6) := Nat.add_le_add_left hsum 3
    _ = 3 * n - 3 := by omega

variable [CharP F 2]

omit [CharP F 2] in
/-- For monic `r` of odd degree `n`, `oddPart r` is monic of degree `(n - 1) / 2`. -/
lemma monic_oddPart_of_odd_natDegree {r : F[X]} (hr : r.Monic) (hodd : Odd r.natDegree) :
    (oddPart r).Monic ∧ (oddPart r).natDegree = (r.natDegree - 1) / 2 := by
  rcases hodd with ⟨d, hd⟩
  have hdeg_le : (oddPart r).natDegree ≤ d := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [coeff_oddPart]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hcoeff_d : (oddPart r).coeff d = 1 := by
    rw [coeff_oddPart, ← hd]
    exact hr.coeff_natDegree
  have hdeg_eq : (oddPart r).natDegree = d := by
    refine le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero ?_)
    rw [hcoeff_d]
    exact one_ne_zero
  refine ⟨?_, by omega⟩
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg_eq, hcoeff_d]

lemma monic_hasseDeriv_one_of_odd_natDegree {r : F[X]} (hr : r.Monic) (hodd : Odd r.natDegree) :
    (Polynomial.hasseDeriv 1 r).Monic ∧ (Polynomial.hasseDeriv 1 r).natDegree = r.natDegree - 1 := by
  obtain ⟨hm, hd⟩ := monic_oddPart_of_odd_natDegree hr hodd
  rw [Polynomial.hasseDeriv_one, derivative_eq_oddPart_comp_sq]
  refine ⟨monic_comp_X_sq hm, ?_⟩
  rw [natDegree_comp_X_sq, hd]
  rcases hodd with ⟨d, hdeq⟩
  omega

omit [CharP F 2] in
/-- Adding `fourPowComp w` with `w.degree < (r.natDegree + 3) / 4` preserves monicity and degree
for any monic `r` of positive degree. -/
lemma monic_add_fourPowComp {r w : F[X]} (hr : r.Monic)
    (hw : w.degree < (((r.natDegree + 3) / 4 : ℕ) : WithBot ℕ)) :
    (r + fourPowComp w).Monic ∧ (r + fourPowComp w).natDegree = r.natDegree := by
  have hlt : (fourPowComp w).degree < r.degree := by
    by_cases hw0 : w = 0
    · simp only [hw0, fourPowComp_zero, Polynomial.degree_zero]
      exact bot_lt_iff_ne_bot.mpr (Polynomial.degree_ne_bot.mpr hr.ne_zero)
    · rw [degree_fourPowComp w hw0, Polynomial.degree_eq_natDegree hr.ne_zero]
      rw [Polynomial.degree_eq_natDegree hw0] at hw
      have hw_nat : w.natDegree < (r.natDegree + 3) / 4 := by exact_mod_cast hw
      have h4 : 4 * w.natDegree < r.natDegree := by omega
      exact_mod_cast h4
  refine ⟨hr.add_of_left hlt, ?_⟩
  have hne : r + fourPowComp w ≠ 0 := (hr.add_of_left hlt).ne_zero
  have hdeg := Polynomial.degree_add_eq_left_of_degree_lt hlt
  rw [Polynomial.degree_eq_natDegree hne, Polynomial.degree_eq_natDegree hr.ne_zero] at hdeg
  exact WithBot.coe_injective hdeg

/-- **Odd-`n` Infinity Constancy**: for monic `r` of odd degree `n` and `w` of degree
`< (n - 1) / 4 + 1`, `resInfty N12 ((r + fourPowComp w) * f1 ^ 2)` is constant in `w`. -/
theorem resInfty_N12_const_odd {r w : F[X]} (hr : r.Monic) (hodd : Odd r.natDegree)
    (hw : w.degree < (((r.natDegree - 1) / 4 + 1 : ℕ) : WithBot ℕ)) :
    resInfty
      (X ^ 3 * (Polynomial.hasseDeriv 2 r ^ 3 +
        Polynomial.hasseDeriv 1 r * Polynomial.hasseDeriv 2 r * Polynomial.hasseDeriv 3 r))
      ((r + fourPowComp w) * Polynomial.hasseDeriv 1 r ^ 2) =
    resInfty
      (X ^ 3 * (Polynomial.hasseDeriv 2 r ^ 3 +
        Polynomial.hasseDeriv 1 r * Polynomial.hasseDeriv 2 r * Polynomial.hasseDeriv 3 r))
      (r * Polynomial.hasseDeriv 1 r ^ 2) := by
  set n := r.natDegree
  set f1 := Polynomial.hasseDeriv 1 r
  set N12 := X ^ 3 * (Polynomial.hasseDeriv 2 r ^ 3 +
    f1 * Polynomial.hasseDeriv 2 r * Polynomial.hasseDeriv 3 r)
  by_cases hn1 : n = 1
  · have hf2 : Polynomial.hasseDeriv 2 r = 0 := hasseDeriv_eq_zero_of_natDegree_lt (by omega)
    have hN0 : N12 = 0 := by simp [N12, hf2]
    simp [hN0]
  have hn3 : 3 ≤ n := by
    rcases hodd with ⟨d, hd⟩
    omega
  have hw' : w.degree < (((n + 3) / 4 : ℕ) : WithBot ℕ) := by
    have : (n - 1) / 4 + 1 = (n + 3) / 4 := by omega
    rwa [← this]
  obtain ⟨hfw_mon, hfw_deg⟩ := monic_add_fourPowComp hr hw'
  obtain ⟨hf1_mon, hf1_deg⟩ := monic_hasseDeriv_one_of_odd_natDegree hr hodd
  have hQ₁_ne : (r + fourPowComp w) * f1 ^ 2 ≠ 0 := mul_ne_zero hfw_mon.ne_zero (hf1_mon.pow 2).ne_zero
  have hQ₂_ne : r * f1 ^ 2 ≠ 0 := mul_ne_zero hr.ne_zero (hf1_mon.pow 2).ne_zero
  apply resInfty_sub_eq_zero_of_degree hQ₁_ne hQ₂_ne
  by_cases hw0 : w = 0
  · exact Or.inr (Or.inl (by simp [hw0]))
  refine Or.inr (Or.inr ?_)
  have hN_deg : N12.natDegree ≤ 3 * n - 3 := natDegree_N12_le (by omega)
  have hQ₁_deg : ((r + fourPowComp w) * f1 ^ 2).natDegree = 3 * n - 2 := by
    rw [Polynomial.natDegree_mul hfw_mon.ne_zero (hf1_mon.pow 2).ne_zero,
      Polynomial.natDegree_pow, hfw_deg, hf1_deg]
    omega
  have hQ₂_deg : (r * f1 ^ 2).natDegree = 3 * n - 2 := by
    rw [Polynomial.natDegree_mul hr.ne_zero (hf1_mon.pow 2).ne_zero,
      Polynomial.natDegree_pow, hf1_deg]
    omega
  have hdiff_eq : (r + fourPowComp w) * f1 ^ 2 - r * f1 ^ 2 = fourPowComp w * f1 ^ 2 := by ring
  rw [Polynomial.degree_eq_natDegree hw0] at hw
  have hw_nat : w.natDegree < (n - 1) / 4 + 1 := by exact_mod_cast hw
  have hdiff_deg : ((r + fourPowComp w) * f1 ^ 2 - r * f1 ^ 2).natDegree ≤ 3 * n - 3 := by
    rw [hdiff_eq]
    calc (fourPowComp w * f1 ^ 2).natDegree
        ≤ (fourPowComp w).natDegree + (f1 ^ 2).natDegree := Polynomial.natDegree_mul_le
      _ = 4 * w.natDegree + 2 * f1.natDegree := by
          rw [natDegree_fourPowComp, Polynomial.natDegree_pow]
      _ ≤ (n - 1) + 2 * (n - 1) := by rw [hf1_deg]; omega
      _ = 3 * n - 3 := by omega
  omega

/-- **Even-`n` Top-`(g + 1)` Freezing**: for monic `r` of even degree `n = 2 * d` with
`B = oddPart r ≠ 0` of degree `d - 1 - g`, if `w₁, w₂` have degree `< D = (n + 3) / 4` and
`(w₁ - w₂).degree < D - (g + 1)`, then `resInfty N12 ((r + fourPowComp w₁) * f1 ^ 2) =
resInfty N12 ((r + fourPowComp w₂) * f1 ^ 2)`. -/
theorem resInfty_N12_const_even {r w₁ w₂ : F[X]} {d g : ℕ}
    (hr : r.Monic) (hdeg : r.natDegree = 2 * d) (hB : oddPart r ≠ 0)
    (hg : (oddPart r).natDegree = d - 1 - g)
    (hw₁ : w₁.degree < (((r.natDegree + 3) / 4 : ℕ) : WithBot ℕ))
    (hw₂ : w₂.degree < (((r.natDegree + 3) / 4 : ℕ) : WithBot ℕ))
    (hdiff : (w₁ - w₂).degree < (((r.natDegree + 3) / 4 - (g + 1) : ℕ) : WithBot ℕ)) :
    resInfty
      (X ^ 3 * (Polynomial.hasseDeriv 2 r ^ 3 +
        Polynomial.hasseDeriv 1 r * Polynomial.hasseDeriv 2 r * Polynomial.hasseDeriv 3 r))
      ((r + fourPowComp w₁) * Polynomial.hasseDeriv 1 r ^ 2) =
    resInfty
      (X ^ 3 * (Polynomial.hasseDeriv 2 r ^ 3 +
        Polynomial.hasseDeriv 1 r * Polynomial.hasseDeriv 2 r * Polynomial.hasseDeriv 3 r))
      ((r + fourPowComp w₂) * Polynomial.hasseDeriv 1 r ^ 2) := by
  set n := r.natDegree
  set f1 := Polynomial.hasseDeriv 1 r
  set N12 := X ^ 3 * (Polynomial.hasseDeriv 2 r ^ 3 +
    f1 * Polynomial.hasseDeriv 2 r * Polynomial.hasseDeriv 3 r)
  by_cases hw_eq : w₁ = w₂
  · rw [hw_eq]
  have hw_sub_ne : w₁ - w₂ ≠ 0 := sub_ne_zero.mpr hw_eq
  rw [Polynomial.degree_eq_natDegree hw_sub_ne] at hdiff
  have hdiff_nat : (w₁ - w₂).natDegree < (n + 3) / 4 - (g + 1) := by exact_mod_cast hdiff
  have hd_pos : 1 ≤ d := by
    by_contra hd0
    have hr1 : r = 1 := Polynomial.eq_one_of_monic_natDegree_zero hr (by omega)
    apply hB
    ext j
    simp [hr1, coeff_oddPart, Polynomial.coeff_one]
  have hf1_eq : f1 = (oddPart r).comp (X ^ 2) := by
    rw [show f1 = Polynomial.hasseDeriv 1 r from rfl, Polynomial.hasseDeriv_one,
      derivative_eq_oddPart_comp_sq]
  have hf1_ne : f1 ≠ 0 := by
    rw [hf1_eq]
    intro h0
    exact hB (comp_X_sq_injective (by simpa using h0))
  have hf1_deg : f1.natDegree = n - 2 - 2 * g := by
    rw [hf1_eq, natDegree_comp_X_sq, hg]
    omega
  obtain ⟨hf1w_mon, hf1w_deg⟩ := monic_add_fourPowComp hr hw₁
  obtain ⟨hf2w_mon, hf2w_deg⟩ := monic_add_fourPowComp hr hw₂
  have hQ₁_ne : (r + fourPowComp w₁) * f1 ^ 2 ≠ 0 :=
    mul_ne_zero hf1w_mon.ne_zero (pow_ne_zero 2 hf1_ne)
  have hQ₂_ne : (r + fourPowComp w₂) * f1 ^ 2 ≠ 0 :=
    mul_ne_zero hf2w_mon.ne_zero (pow_ne_zero 2 hf1_ne)
  apply resInfty_sub_eq_zero_of_degree hQ₁_ne hQ₂_ne
  refine Or.inr (Or.inr ?_)
  have hN_deg : N12.natDegree ≤ 3 * n - 3 := natDegree_N12_le (by omega)
  have hQ₁_deg : ((r + fourPowComp w₁) * f1 ^ 2).natDegree = 3 * n - 4 - 4 * g := by
    rw [Polynomial.natDegree_mul hf1w_mon.ne_zero (pow_ne_zero 2 hf1_ne),
      Polynomial.natDegree_pow, hf1w_deg, hf1_deg]
    omega
  have hQ₂_deg : ((r + fourPowComp w₂) * f1 ^ 2).natDegree = 3 * n - 4 - 4 * g := by
    rw [Polynomial.natDegree_mul hf2w_mon.ne_zero (pow_ne_zero 2 hf1_ne),
      Polynomial.natDegree_pow, hf2w_deg, hf1_deg]
    omega
  have hdiff_eq : (r + fourPowComp w₁) * f1 ^ 2 - (r + fourPowComp w₂) * f1 ^ 2 =
      fourPowComp (w₁ - w₂) * f1 ^ 2 := by
    rw [fourPowComp_sub]
    ring
  have hdiff_deg : ((r + fourPowComp w₁) * f1 ^ 2 - (r + fourPowComp w₂) * f1 ^ 2).natDegree ≤
      3 * n - 9 - 8 * g := by
    rw [hdiff_eq]
    calc (fourPowComp (w₁ - w₂) * f1 ^ 2).natDegree
        ≤ (fourPowComp (w₁ - w₂)).natDegree + (f1 ^ 2).natDegree := Polynomial.natDegree_mul_le
      _ = 4 * (w₁ - w₂).natDegree + 2 * f1.natDegree := by
          rw [natDegree_fourPowComp, Polynomial.natDegree_pow]
      _ ≤ (n - 5 - 4 * g) + 2 * (n - 2 - 2 * g) := by rw [hf1_deg]; omega
      _ = 3 * n - 9 - 8 * g := by omega
  omega

end ResInftyStability

/-! ## §3. Exact Char-2 Lucas Pole-Order-1 Cube Law at Simple Roots of `B(u) = 0` -/

section LocalCubeLaw

/-- Any field extension `L / F` of a char-2 field `F` has `CharP L 2`. -/
lemma charP_two_of_algebra' (F : Type*) {L : Type*} [Field F] [CharP F 2]
    [Field L] [Algebra F L] : CharP L 2 :=
  ((algebraMap F L).charP_iff_charP 2).mp inferInstance

/-- Squaring is injective in characteristic 2. -/
lemma sq_injective_char2 {L : Type*} [Field L] [CharP L 2] {x y : L} (h : x ^ 2 = y ^ 2) :
    x = y := by
  have h0 : (x + y) ^ 2 = 0 := by
    rw [CharTwo.add_sq, h, CharTwo.add_self_eq_zero]
  have hxy : x + y = 0 := by
    rw [sq, mul_eq_zero, or_self] at h0
    exact h0
  exact CharTwo.add_eq_zero.mp hxy

/-- In any field extension `L / F` with `|F| = 2 ^ a`, elements of `L` fixed by `x ↦ x ^ (2 ^ a)`
lie in the image of `algebraMap F L`. -/
lemma exists_algebraMap_of_pow_two_pow_eq' {F L : Type*} [Field F] [Finite F]
    {a : ℕ} (hcard : Nat.card F = 2 ^ a) [Field L] [Algebra F L]
    {x : L} (hx : x ^ (2 ^ a) = x) :
    ∃ c : F, algebraMap F L c = x := by
  classical
  have : Fintype F := Fintype.ofFinite F
  have hcardF : Fintype.card F = 2 ^ a := by rw [← Nat.card_eq_fintype_card, hcard]
  have h1lt : 1 < 2 ^ a := by rw [← hcardF]; exact Fintype.one_lt_card
  let p : L[X] := X ^ (2 ^ a) - X
  have hp_deg : p.natDegree = 2 ^ a := by
    have hlt : (X : L[X]).natDegree < (X ^ (2 ^ a) : L[X]).natDegree := by simp [h1lt]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hp_ne : p ≠ 0 := by
    intro h0
    have : p.natDegree = 0 := by simp [h0]
    omega
  let S : Finset L := Finset.univ.image (algebraMap F L)
  have hScard : S.card = 2 ^ a := by
    rw [Finset.card_image_of_injective _ (algebraMap F L).injective, Finset.card_univ, hcardF]
  by_contra hnot
  have hxnotS : x ∉ S := by
    intro hxS
    rw [Finset.mem_image] at hxS
    obtain ⟨c, _, hc⟩ := hxS
    exact hnot ⟨c, hc⟩
  have hsub : insert x S ⊆ p.roots.toFinset := by
    intro y hy
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne]
    simp only [Finset.mem_insert] at hy
    rcases hy with rfl | hyS
    · simp [p, hx]
    · rw [Finset.mem_image] at hyS
      obtain ⟨c, _, rfl⟩ := hyS
      simp [p, ← map_pow, pow_two_pow_eq_self_of_card hcard c]
  have hle1 : (insert x S).card ≤ p.roots.toFinset.card := Finset.card_le_card hsub
  have hle2 : p.roots.toFinset.card ≤ p.roots.card := Multiset.toFinset_card_le p.roots
  have hle3 : p.roots.card ≤ p.natDegree := Polynomial.card_roots' p
  rw [Finset.card_insert_of_notMem hxnotS, hScard] at hle1
  rw [hp_deg] at hle3
  omega

/-- Over a finite field `F` with `|F| = 2 ^ a`, evaluating a polynomial `p ∈ F[X]` at `x ^ (2 ^ a)`
equals `(p.eval₂ ι x) ^ (2 ^ a)`. -/
lemma eval₂_pow_two_pow {F L : Type*} [Field F] [Finite F] [CharP F 2]
    {a : ℕ} (hcard : Nat.card F = 2 ^ a) [Field L] [Algebra F L] (p : F[X]) (x : L) :
    p.eval₂ (algebraMap F L) (x ^ (2 ^ a)) = (p.eval₂ (algebraMap F L) x) ^ (2 ^ a) := by
  have : CharP L 2 := charP_two_of_algebra' F
  let φ : L →+* L :=
    { toFun := fun z ↦ z ^ (2 ^ a)
      map_one' := one_pow _
      map_mul' := fun y z ↦ mul_pow y z _
      map_zero' := zero_pow (pow_ne_zero a (by norm_num : (2 : ℕ) ≠ 0))
      map_add' := fun y z ↦ add_pow_two_pow a y z }
  have hcomp : φ.comp (algebraMap F L) = algebraMap F L := by
    ext c
    change (algebraMap F L c) ^ (2 ^ a) = algebraMap F L c
    rw [← map_pow, pow_two_pow_eq_self_of_card hcard c]
  have h := Polynomial.hom_eval₂ p (algebraMap F L) φ x
  rw [hcomp] at h
  exact h.symm

/-- Coprimality in `F[X]` is equivalent to coprimality after base-change to `L[X]`. -/
lemma isCoprime_iff_map {F L : Type*} [Field F] [Field L] [Algebra F L] (A B : F[X]) :
    IsCoprime A B ↔ IsCoprime (A.map (algebraMap F L)) (B.map (algebraMap F L)) := by
  constructor
  · intro h
    exact h.map (Polynomial.mapRingHom (algebraMap F L))
  · intro hmap
    classical
    by_contra hnot
    set g := EuclideanDomain.gcd A B
    have hg_not_unit : ¬ IsUnit g := by
      intro hu
      obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp hu
      have hab := EuclideanDomain.gcd_eq_gcd_ab A B
      apply hnot
      refine ⟨EuclideanDomain.gcdA A B * u, EuclideanDomain.gcdB A B * u, ?_⟩
      linear_combination u * hab.symm + hu
    have hgm_dvd_A : g.map (algebraMap F L) ∣ A.map (algebraMap F L) :=
      Polynomial.map_dvd _ (EuclideanDomain.gcd_dvd_left A B)
    have hgm_dvd_B : g.map (algebraMap F L) ∣ B.map (algebraMap F L) :=
      Polynomial.map_dvd _ (EuclideanDomain.gcd_dvd_right A B)
    have hgm_unit : IsUnit (g.map (algebraMap F L)) := hmap.isUnit_of_dvd' hgm_dvd_A hgm_dvd_B
    by_cases hg0 : g = 0
    · rw [hg0, Polynomial.map_zero] at hgm_unit
      exact not_isUnit_zero hgm_unit
    · have hdeg0 : (g.map (algebraMap F L)).natDegree = 0 :=
        Polynomial.natDegree_eq_zero_of_isUnit hgm_unit
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap F L).injective] at hdeg0
      have hgu : IsUnit g := Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hg0, hdeg0]; rfl)
      exact hg_not_unit hgu

/-- Composition with `X ^ 2` preserves coprimality. -/
lemma isCoprime_comp_X_sq {F : Type*} [Field F] {A B : F[X]} (h : IsCoprime A B) :
    IsCoprime (A.comp (X ^ 2)) (B.comp (X ^ 2)) := by
  obtain ⟨a, b, hab⟩ := h
  refine ⟨a.comp (X ^ 2), b.comp (X ^ 2), ?_⟩
  rw [← Polynomial.mul_comp, ← Polynomial.mul_comp, ← Polynomial.add_comp, hab, Polynomial.one_comp]

/-- A polynomial `p ∈ L[X]` is coprime to `X - C a` iff `p.eval a ≠ 0`. -/
lemma isCoprime_X_sub_C_iff_eval_ne_zero {L : Type*} [Field L] (p : L[X]) (a : L) :
    IsCoprime p (X - C a) ↔ p.eval a ≠ 0 := by
  constructor
  · intro h hev
    have hdvd : X - C a ∣ p := Polynomial.dvd_iff_isRoot.mpr hev
    have hu : IsUnit (X - C a) := h.isUnit_of_dvd' hdvd dvd_rfl
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    have h1 := Polynomial.natDegree_X_sub_C a
    omega
  · intro hne
    have hroot : (p - C (p.eval a)).eval a = 0 := by simp
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
    refine ⟨C (p.eval a)⁻¹, -(C (p.eval a)⁻¹ * q), ?_⟩
    have hmul : C (p.eval a)⁻¹ * C (p.eval a) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hne, map_one]
    linear_combination C (p.eval a)⁻¹ * hq + hmul

/-- Any polynomial is coprime to a nonzero constant `C c`. -/
lemma isCoprime_C_right {F : Type*} [Field F] {c : F} (hc : c ≠ 0) (p : F[X]) :
    IsCoprime p (C c) :=
  ⟨0, C c⁻¹, by rw [zero_mul, zero_add, ← map_mul, inv_mul_cancel₀ hc, map_one]⟩

/-- If `IsCoprime A D` and `D ∣ B - A`, then `IsCoprime B D`. -/
lemma isCoprime_of_dvd_sub {R : Type*} [CommRing R] {A B D : R}
    (h : IsCoprime A D) (hdvd : D ∣ B - A) : IsCoprime B D := by
  obtain ⟨x, y, hxy⟩ := h
  obtain ⟨q, hq⟩ := hdvd
  refine ⟨x, y - x * q, ?_⟩
  linear_combination hxy + x * hq

/-- `R(X^2)^2` divides `fourPowComp (w0 + Q_fr * v) - fourPowComp w0` whenever `R ∣ Q_fr`. -/
lemma comp_X_sq_sq_dvd_fourPowComp_sub {F : Type*} [Field F] [CharP F 2]
    {R Q_fr w0 v : F[X]} (hR : R ∣ Q_fr) :
    (R.comp (X ^ 2)) ^ 2 ∣ fourPowComp (w0 + Q_fr * v) - fourPowComp w0 := by
  obtain ⟨h, rfl⟩ := hR
  have hsub : fourPowComp (w0 + R * h * v) - fourPowComp w0 =
      fourPowComp R * fourPowComp (h * v) := by
    rw [fourPowComp_add, add_sub_cancel_left, mul_assoc, fourPowComp_mul]
  rw [hsub]
  exact dvd_mul_right ((R.comp (X ^ 2)) ^ 2) _

/-- **Sub-Fibre Freezing at `R(T^2)^2`**: if `R ∣ Q_fr`, then the `(C c * R(T^2))^2`
partial-fraction residue is constant along the sub-fibre `w = w0 + Q_fr * v`. -/
theorem resInfty_R_const_on_subfibre {F : Type*} [Field F] [CharP F 2]
    {r S R Q_fr w0 v V_R V_R0 : F[X]} {c : F}
    (hc : c ≠ 0) (hcopSR : IsCoprime S R) (hR_dvd : R ∣ Q_fr)
    (hcop0 : IsCoprime (r + fourPowComp w0) (R.comp (X ^ 2)))
    (hVR0 : (C c * R.comp (X ^ 2)) ^ 2 ∣
      (r + fourPowComp w0) * (S.comp (X ^ 2)) ^ 2 * V_R0 -
        X ^ 3 * (Polynomial.hasseDeriv 2 r ^ 3 +
          Polynomial.hasseDeriv 1 r * Polynomial.hasseDeriv 2 r * Polynomial.hasseDeriv 3 r))
    (hVR : (C c * R.comp (X ^ 2)) ^ 2 ∣
      (r + fourPowComp (w0 + Q_fr * v)) * (S.comp (X ^ 2)) ^ 2 * V_R -
        X ^ 3 * (Polynomial.hasseDeriv 2 r ^ 3 +
          Polynomial.hasseDeriv 1 r * Polynomial.hasseDeriv 2 r * Polynomial.hasseDeriv 3 r)) :
    resInfty V_R ((C c * R.comp (X ^ 2)) ^ 2) = resInfty V_R0 ((C c * R.comp (X ^ 2)) ^ 2) := by
  set D := (C c * R.comp (X ^ 2)) ^ 2
  set f0 := r + fourPowComp w0
  set f_w := r + fourPowComp (w0 + Q_fr * v)
  set N12 := X ^ 3 * (Polynomial.hasseDeriv 2 r ^ 3 +
    Polynomial.hasseDeriv 1 r * Polynomial.hasseDeriv 2 r * Polynomial.hasseDeriv 3 r)
  have hR2_dvd_diff : (R.comp (X ^ 2)) ^ 2 ∣ f_w - f0 := by
    have hdiff : f_w - f0 = fourPowComp (w0 + Q_fr * v) - fourPowComp w0 := by
      simp only [f_w, f0, add_sub_add_left_eq_sub]
    rw [hdiff]
    exact comp_X_sq_sq_dvd_fourPowComp_sub hR_dvd
  have hD_dvd_diff : D ∣ f_w - f0 := by
    have hD_eq : D = C (c ^ 2) * (R.comp (X ^ 2)) ^ 2 := by
      simp only [D, mul_pow, map_pow]
    rw [hD_eq]
    obtain ⟨q, hq⟩ := hR2_dvd_diff
    refine ⟨C ((c ^ 2)⁻¹) * q, ?_⟩
    rw [hq, mul_comm (C (c ^ 2)), mul_assoc, ← mul_assoc (C (c ^ 2)), ← map_mul,
      mul_inv_cancel₀ (pow_ne_zero 2 hc), map_one, one_mul]
  have hcop_fw_R : IsCoprime f_w (R.comp (X ^ 2)) := by
    have hR1 : R.comp (X ^ 2) ∣ f_w - f0 := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans hR2_dvd_diff
    exact isCoprime_of_dvd_sub hcop0 hR1
  have hcop_fw_D : IsCoprime f_w D := by
    refine IsCoprime.pow_right ?_
    exact IsCoprime.mul_right (isCoprime_C_right hc f_w) hcop_fw_R
  have hcop_S2_D : IsCoprime ((S.comp (X ^ 2)) ^ 2) D := by
    refine IsCoprime.pow_left (IsCoprime.pow_right ?_)
    exact IsCoprime.mul_right (isCoprime_C_right hc _) (isCoprime_comp_X_sq hcopSR)
  have hcop_prod : IsCoprime D (f_w * (S.comp (X ^ 2)) ^ 2) :=
    (hcop_fw_D.mul_left hcop_S2_D).symm
  have hD_dvd_mul : D ∣ f_w * (S.comp (X ^ 2)) ^ 2 * (V_R - V_R0) := by
    have hident : f_w * (S.comp (X ^ 2)) ^ 2 * (V_R - V_R0) =
        (f_w * (S.comp (X ^ 2)) ^ 2 * V_R - N12) -
          (f0 * (S.comp (X ^ 2)) ^ 2 * V_R0 - N12) -
            (f_w - f0) * ((S.comp (X ^ 2)) ^ 2 * V_R0) := by ring
    rw [hident]
    exact dvd_sub (dvd_sub hVR hVR0) (dvd_mul_of_dvd_left hD_dvd_diff _)
  exact resInfty_mod_eq V_R V_R0 D (hcop_prod.dvd_of_dvd_mul_left hD_dvd_mul)

/-- `taylor t₀` commutes with `hasseDeriv k`. -/
lemma taylor_hasseDeriv {L : Type*} [Field L] (t₀ : L) (k : ℕ) (P : L[X]) :
    Polynomial.taylor t₀ (Polynomial.hasseDeriv k P) =
      Polynomial.hasseDeriv k (Polynomial.taylor t₀ P) := by
  ext m
  rw [Polynomial.taylor_coeff, Polynomial.hasseDeriv_coeff, Polynomial.taylor_coeff,
    hasseDeriv_comp_apply, Polynomial.eval_mul, Polynomial.eval_C, add_comm m k,
    Nat.choose_symm_add, add_comm k m]

/-- `taylor t₀` sends `X - C t₀` to `X`. -/
lemma taylor_X_sub_C {L : Type*} [Field L] (t₀ : L) :
    Polynomial.taylor t₀ (X - C t₀) = X := by
  rw [map_sub, Polynomial.taylor_X, Polynomial.taylor_C, add_sub_cancel_right]

/-- `taylor t₀` preserves powers. -/
lemma taylor_pow {L : Type*} [Field L] (t₀ : L) (P : L[X]) (m : ℕ) :
    Polynomial.taylor t₀ (P ^ m) = (Polynomial.taylor t₀ P) ^ m := by
  induction m with
  | zero => simp [Polynomial.taylor_apply]
  | succ m ih => rw [pow_succ, pow_succ, Polynomial.taylor_mul, ih]

/-- For any `U : L[X]`, `t₀ : L`, and `m ≥ 1`,
`resInfty U ((X - C t₀) ^ m) = (taylor t₀ U).coeff (m - 1)`. -/
lemma resInfty_X_sub_C_pow {L : Type*} [Field L] (U : L[X]) (t₀ : L) {m : ℕ} (hm : 1 ≤ m) :
    resInfty U ((X - C t₀) ^ m) = (Polynomial.taylor t₀ U).coeff (m - 1) := by
  set D : L[X] := (X - C t₀) ^ m
  have hD_mon : D.Monic := (Polynomial.monic_X_sub_C t₀).pow m
  have hD_deg : D.natDegree = m := by
    rw [show D = (X - C t₀) ^ m from rfl, Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C,
      mul_one]
  set R : L[X] := U % D
  have hR_deg : R.degree < D.degree := Polynomial.degree_mod_lt U hD_mon.ne_zero
  have hD_dvd : D ∣ U - R := by
    refine ⟨U / D, ?_⟩
    have hdiv := EuclideanDomain.div_add_mod U D
    linear_combination -hdiv
  have hXm_dvd : X ^ m ∣ Polynomial.taylor t₀ U - Polynomial.taylor t₀ R := by
    obtain ⟨q, hq⟩ := hD_dvd
    refine ⟨Polynomial.taylor t₀ q, ?_⟩
    have ht := congrArg (Polynomial.taylor t₀) hq
    rw [map_sub, Polynomial.taylor_mul, show D = (X - C t₀) ^ m from rfl,
      taylor_pow, taylor_X_sub_C] at ht
    exact ht
  have hcoeff_eq : (Polynomial.taylor t₀ U).coeff (m - 1) = (Polynomial.taylor t₀ R).coeff (m - 1) := by
    obtain ⟨q, hq⟩ := hXm_dvd
    have h0 : (Polynomial.taylor t₀ U - Polynomial.taylor t₀ R).coeff (m - 1) = 0 := by
      rw [hq, Polynomial.coeff_X_pow_mul']
      simp [show ¬ m ≤ m - 1 by omega]
    rw [Polynomial.coeff_sub, sub_eq_zero] at h0
    exact h0
  have hR_coeff0 : ∀ k, m ≤ k → R.coeff k = 0 := by
    intro k hk
    by_cases hR0 : R = 0
    · simp [hR0]
    · apply Polynomial.coeff_eq_zero_of_natDegree_lt
      rw [Polynomial.degree_eq_natDegree hR0, Polynomial.degree_eq_natDegree hD_mon.ne_zero,
        hD_deg] at hR_deg
      have hlt : R.natDegree < m := by exact_mod_cast hR_deg
      omega
  have hhasse_R : Polynomial.hasseDeriv (m - 1) R = C (R.coeff (m - 1)) := by
    ext n
    rw [Polynomial.hasseDeriv_coeff, Polynomial.coeff_C]
    rcases n with _ | n
    · simp
    · simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [hR_coeff0 (n + 1 + (m - 1)) (by omega), mul_zero]
  have hres : resInfty U D = R.coeff (m - 1) := by
    unfold resInfty
    have hm0 : m ≠ 0 := by omega
    rw [hD_deg, hD_mon.leadingCoeff, div_one, ite_eq_right (fun h ↦ absurd h hm0)]
  rw [hres, hcoeff_eq, Polynomial.taylor_coeff, hhasse_R, Polynomial.eval_C]

private lemma coeff_mul_0 {L : Type*} [Semiring L] (p q : L[X]) :
    (p * q).coeff 0 = p.coeff 0 * q.coeff 0 := by
  simp [Polynomial.coeff_mul]

private lemma coeff_mul_1 {L : Type*} [Semiring L] (p q : L[X]) :
    (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  simp [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]

private lemma coeff_mul_2 {L : Type*} [Semiring L] (p q : L[X]) :
    (p * q).coeff 2 = p.coeff 0 * q.coeff 2 + p.coeff 1 * q.coeff 1 + p.coeff 2 * q.coeff 0 := by
  simp [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ, add_assoc]

private lemma coeff_mul_3 {L : Type*} [Semiring L] (p q : L[X]) :
    (p * q).coeff 3 =
      p.coeff 0 * q.coeff 3 + p.coeff 1 * q.coeff 2 + p.coeff 2 * q.coeff 1 + p.coeff 3 * q.coeff 0 := by
  simp [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ, add_assoc]

/-- **Exact Local Pole-Order-4 Taylor Law in Char 2**:
For any `P, Q, U ∈ L[X]` over a char-2 field `L` and `t₀ ∈ L` with
`hasseDeriv 1 P = (X - C t₀)^2 * Q`, `P(t₀) ≠ 0`, `(hasseDeriv 3 P)(t₀) ≠ 0`, and
`(X - C t₀)^4 ∣ P * Q^2 * U - X^3 * (P₂^3 + P₁ P₂ P₃)`:
`resInfty U ((X - C t₀)^4) = f₂^3 / (f₃^2 f₀) + (t₀ f₂^2 / (f₃ f₀))^2 + t₀ f₂^2 / (f₃ f₀)`. -/
theorem resInfty_local_pole_order_4 {L : Type*} [Field L] [CharP L 2]
    {P Q U : L[X]} {t₀ : L}
    (hP1 : Polynomial.hasseDeriv 1 P = (X - C t₀) ^ 2 * Q)
    (hP0 : P.eval t₀ ≠ 0)
    (hP3 : (Polynomial.hasseDeriv 3 P).eval t₀ ≠ 0)
    (hU : (X - C t₀) ^ 4 ∣
      P * Q ^ 2 * U - X ^ 3 * (Polynomial.hasseDeriv 2 P ^ 3 +
        Polynomial.hasseDeriv 1 P * Polynomial.hasseDeriv 2 P * Polynomial.hasseDeriv 3 P)) :
    resInfty U ((X - C t₀) ^ 4) =
      ((Polynomial.hasseDeriv 2 P).eval t₀) ^ 3 /
        (((Polynomial.hasseDeriv 3 P).eval t₀) ^ 2 * P.eval t₀) +
        ((t₀ * ((Polynomial.hasseDeriv 2 P).eval t₀) ^ 2 /
          ((Polynomial.hasseDeriv 3 P).eval t₀ * P.eval t₀)) ^ 2 +
          t₀ * ((Polynomial.hasseDeriv 2 P).eval t₀) ^ 2 /
            ((Polynomial.hasseDeriv 3 P).eval t₀ * P.eval t₀)) := by
  have h2L : (2 : L) = 0 := CharTwo.two_eq_zero
  let f0 : L := P.eval t₀
  let f2 : L := (Polynomial.hasseDeriv 2 P).eval t₀
  let f3 : L := (Polynomial.hasseDeriv 3 P).eval t₀
  let Pt : L[X] := Polynomial.taylor t₀ P
  let Qt : L[X] := Polynomial.taylor t₀ Q
  let Ut : L[X] := Polynomial.taylor t₀ U
  let P1t : L[X] := Polynomial.taylor t₀ (Polynomial.hasseDeriv 1 P)
  let P2t : L[X] := Polynomial.taylor t₀ (Polynomial.hasseDeriv 2 P)
  let P3t : L[X] := Polynomial.taylor t₀ (Polynomial.hasseDeriv 3 P)
  let M : L[X] := P2t ^ 3 + P1t * P2t * P3t
  let N12t : L[X] := (X + C t₀) ^ 3 * M
  have hP1t_eq : P1t = X ^ 2 * Qt := by
    have ht := congrArg (Polynomial.taylor t₀) hP1
    rw [Polynomial.taylor_mul, taylor_pow, taylor_X_sub_C] at ht
    exact ht
  have hP1t_c : ∀ m, P1t.coeff m = ((Nat.choose (m + 1) m : ℕ) : L) * (Polynomial.hasseDeriv (m + 1) P).eval t₀ := by
    intro m
    rw [show P1t = Polynomial.taylor t₀ (Polynomial.hasseDeriv 1 P) from rfl,
      Polynomial.taylor_coeff, hasseDeriv_comp_apply, Polynomial.eval_mul, Polynomial.eval_C]
  have hP1t0 : P1t.coeff 0 = 0 := by rw [hP1t_eq, Polynomial.coeff_X_pow_mul']; simp
  have hP1t1 : P1t.coeff 1 = 0 := by rw [hP1t_eq, Polynomial.coeff_X_pow_mul']; simp
  have hP1t2 : P1t.coeff 2 = f3 := by
    rw [hP1t_c 2, show Nat.choose 3 2 = 3 by decide]
    have h3 : ((3 : ℕ) : L) = 1 := by norm_num; linear_combination h2L
    rw [h3, one_mul]
  have hP1t3 : P1t.coeff 3 = 0 := by
    rw [hP1t_c 3, show Nat.choose 4 3 = 4 by decide]
    have h4 : ((4 : ℕ) : L) = 0 := by norm_num; linear_combination 2 * h2L
    rw [h4, zero_mul]
  have hQt0 : Qt.coeff 0 = f3 := by
    have h := congrArg (fun p : L[X] ↦ p.coeff 2) hP1t_eq
    rw [hP1t2, Polynomial.coeff_X_pow_mul Qt 2 0] at h
    exact h.symm
  have hQt1 : Qt.coeff 1 = 0 := by
    have h := congrArg (fun p : L[X] ↦ p.coeff 3) hP1t_eq
    rw [hP1t3, Polynomial.coeff_X_pow_mul Qt 2 1] at h
    exact h.symm
  have hQt2_0 : (Qt ^ 2).coeff 0 = f3 ^ 2 := by rw [coeff_sq_char2]; simp [hQt0]
  have hQt2_1 : (Qt ^ 2).coeff 1 = 0 := by
    rw [coeff_sq_char2]
    have h1 : ¬ Even 1 := by decide
    simp [h1]
  have hQt2_2 : (Qt ^ 2).coeff 2 = 0 := by
    rw [coeff_sq_char2]
    have h2 : Even 2 := by decide
    simp [h2, hQt1]
  have hQt2_3 : (Qt ^ 2).coeff 3 = 0 := by
    rw [coeff_sq_char2]
    have h3 : ¬ Even 3 := by decide
    simp [h3]
  have hPt0 : Pt.coeff 0 = f0 := by
    rw [show Pt = Polynomial.taylor t₀ P from rfl, Polynomial.taylor_coeff, Polynomial.hasseDeriv_zero]
    rfl
  have hPt1 : Pt.coeff 1 = 0 := by
    have h := hP1t0
    rw [hP1t_c 0, show Nat.choose 1 0 = 1 by decide, Nat.cast_one, one_mul] at h
    rw [show Pt = Polynomial.taylor t₀ P from rfl, Polynomial.taylor_coeff]
    exact h
  have hPt2 : Pt.coeff 2 = f2 := by
    rw [show Pt = Polynomial.taylor t₀ P from rfl, Polynomial.taylor_coeff]
  have hPt3 : Pt.coeff 3 = f3 := by
    rw [show Pt = Polynomial.taylor t₀ P from rfl, Polynomial.taylor_coeff]
  have hP2t_c : ∀ m, P2t.coeff m = ((Nat.choose (m + 2) m : ℕ) : L) * (Polynomial.hasseDeriv (m + 2) P).eval t₀ := by
    intro m
    rw [show P2t = Polynomial.taylor t₀ (Polynomial.hasseDeriv 2 P) from rfl,
      Polynomial.taylor_coeff, hasseDeriv_comp_apply, Polynomial.eval_mul, Polynomial.eval_C]
  have hP2t0 : P2t.coeff 0 = f2 := by rw [hP2t_c 0]; simp [f2]
  have hP2t1 : P2t.coeff 1 = f3 := by
    rw [hP2t_c 1, show Nat.choose 3 1 = 3 by decide]
    have h3 : ((3 : ℕ) : L) = 1 := by norm_num; linear_combination h2L
    rw [h3, one_mul]
  have hP2t2 : P2t.coeff 2 = 0 := by
    rw [hP2t_c 2, show Nat.choose 4 2 = 6 by decide]
    have h6 : ((6 : ℕ) : L) = 0 := by norm_num; linear_combination 3 * h2L
    rw [h6, zero_mul]
  have hP2t3 : P2t.coeff 3 = 0 := by
    rw [hP2t_c 3, show Nat.choose 5 3 = 10 by decide]
    have h10 : ((10 : ℕ) : L) = 0 := by norm_num; linear_combination 5 * h2L
    rw [h10, zero_mul]
  have hP3t_c : ∀ m, P3t.coeff m = ((Nat.choose (m + 3) m : ℕ) : L) * (Polynomial.hasseDeriv (m + 3) P).eval t₀ := by
    intro m
    rw [show P3t = Polynomial.taylor t₀ (Polynomial.hasseDeriv 3 P) from rfl,
      Polynomial.taylor_coeff, hasseDeriv_comp_apply, Polynomial.eval_mul, Polynomial.eval_C]
  have hP3t0 : P3t.coeff 0 = f3 := by rw [hP3t_c 0]; simp [f3]
  have hP3t1 : P3t.coeff 1 = 0 := by
    rw [hP3t_c 1, show Nat.choose 4 1 = 4 by decide]
    have h4 : ((4 : ℕ) : L) = 0 := by norm_num; linear_combination 2 * h2L
    rw [h4, zero_mul]
  have hP3t2 : P3t.coeff 2 = 0 := by
    rw [hP3t_c 2, show Nat.choose 5 2 = 10 by decide]
    have h10 : ((10 : ℕ) : L) = 0 := by norm_num; linear_combination 5 * h2L
    rw [h10, zero_mul]
  have hP3t3 : P3t.coeff 3 = 0 := by
    rw [hP3t_c 3, show Nat.choose 6 3 = 20 by decide]
    have h20 : ((20 : ℕ) : L) = 0 := by norm_num; linear_combination 10 * h2L
    rw [h20, zero_mul]
  -- Apply `taylor t₀` to `hU`.
  have hX4_dvd : X ^ 4 ∣ Pt * Qt ^ 2 * Ut - N12t := by
    obtain ⟨q, hq⟩ := hU
    refine ⟨Polynomial.taylor t₀ q, ?_⟩
    have ht := congrArg (Polynomial.taylor t₀) hq
    rw [map_sub, Polynomial.taylor_mul, Polynomial.taylor_mul, Polynomial.taylor_mul,
      Polynomial.taylor_mul, map_add, Polynomial.taylor_mul, Polynomial.taylor_mul,
      taylor_pow, taylor_pow, taylor_pow, taylor_pow, taylor_X_sub_C, Polynomial.taylor_X] at ht
    exact ht
  have hcoeff_eq : ∀ k < 4, (Pt * Qt ^ 2 * Ut).coeff k = N12t.coeff k := by
    intro k hk
    obtain ⟨q, hq⟩ := hX4_dvd
    have h0 : (Pt * Qt ^ 2 * Ut - N12t).coeff k = 0 := by
      rw [hq, Polynomial.coeff_X_pow_mul']
      simp [show ¬ 4 ≤ k by omega]
    rw [Polynomial.coeff_sub, sub_eq_zero] at h0
    exact h0
  -- Coefficients `0, 1, 2, 3` of `P2t ^ 2`, `P2t ^ 3`, `P1t * P2t`, `P1t * P2t * P3t`, and `M`.
  have hP2sq0 : (P2t ^ 2).coeff 0 = f2 ^ 2 := by rw [coeff_sq_char2]; simp [hP2t0]
  have hP2sq1 : (P2t ^ 2).coeff 1 = 0 := by
    rw [coeff_sq_char2]
    have h1 : ¬ Even 1 := by decide
    simp [h1]
  have hP2sq2 : (P2t ^ 2).coeff 2 = f3 ^ 2 := by
    rw [coeff_sq_char2]
    have h2 : Even 2 := by decide
    simp [h2, hP2t1]
  have hP2sq3 : (P2t ^ 2).coeff 3 = 0 := by
    rw [coeff_sq_char2]
    have h3 : ¬ Even 3 := by decide
    simp [h3]
  have hP23_eq : P2t ^ 3 = P2t ^ 2 * P2t := by ring
  have hP23_0 : (P2t ^ 3).coeff 0 = f2 ^ 3 := by
    rw [hP23_eq, coeff_mul_0, hP2sq0, hP2t0]; ring
  have hP23_1 : (P2t ^ 3).coeff 1 = f2 ^ 2 * f3 := by
    rw [hP23_eq, coeff_mul_1, hP2sq0, hP2sq1, hP2t0, hP2t1]; ring
  have hP23_2 : (P2t ^ 3).coeff 2 = f2 * f3 ^ 2 := by
    rw [hP23_eq, coeff_mul_2, hP2sq0, hP2sq1, hP2sq2, hP2t0, hP2t1, hP2t2]; ring
  have hP23_3 : (P2t ^ 3).coeff 3 = f3 ^ 3 := by
    rw [hP23_eq, coeff_mul_3, hP2sq0, hP2sq1, hP2sq2, hP2sq3, hP2t0, hP2t1, hP2t2, hP2t3]; ring
  have h12_0 : (P1t * P2t).coeff 0 = 0 := by rw [coeff_mul_0, hP1t0]; ring
  have h12_1 : (P1t * P2t).coeff 1 = 0 := by rw [coeff_mul_1, hP1t0, hP1t1]; ring
  have h12_2 : (P1t * P2t).coeff 2 = f2 * f3 := by
    rw [coeff_mul_2, hP1t0, hP1t1, hP1t2, hP2t0]; ring
  have h12_3 : (P1t * P2t).coeff 3 = f3 ^ 2 := by
    rw [coeff_mul_3, hP1t0, hP1t1, hP1t2, hP1t3, hP2t0, hP2t1]; ring
  have h123_0 : (P1t * P2t * P3t).coeff 0 = 0 := by rw [coeff_mul_0, h12_0]; ring
  have h123_1 : (P1t * P2t * P3t).coeff 1 = 0 := by rw [coeff_mul_1, h12_0, h12_1]; ring
  have h123_2 : (P1t * P2t * P3t).coeff 2 = f2 * f3 ^ 2 := by
    rw [coeff_mul_2, h12_0, h12_1, h12_2, hP3t0]; ring
  have h123_3 : (P1t * P2t * P3t).coeff 3 = f3 ^ 3 := by
    rw [coeff_mul_3, h12_0, h12_1, h12_2, h12_3, hP3t0, hP3t1]; ring
  have hM0 : M.coeff 0 = f2 ^ 3 := by
    rw [show M = P2t ^ 3 + P1t * P2t * P3t from rfl, Polynomial.coeff_add, hP23_0, h123_0, add_zero]
  have hM1 : M.coeff 1 = f2 ^ 2 * f3 := by
    rw [show M = P2t ^ 3 + P1t * P2t * P3t from rfl, Polynomial.coeff_add, hP23_1, h123_1, add_zero]
  have hM2 : M.coeff 2 = 0 := by
    rw [show M = P2t ^ 3 + P1t * P2t * P3t from rfl, Polynomial.coeff_add, hP23_2, h123_2,
      CharTwo.add_self_eq_zero]
  have hM3 : M.coeff 3 = 0 := by
    rw [show M = P2t ^ 3 + P1t * P2t * P3t from rfl, Polynomial.coeff_add, hP23_3, h123_3,
      CharTwo.add_self_eq_zero]
  -- Coefficients `0, 1, 2, 3` of `(X + C t₀) ^ 3`.
  have hX3_eq : (X + C t₀ : L[X]) ^ 3 =
      C (t₀ ^ 3) + C (t₀ ^ 2) * X + C t₀ * X ^ 2 + X ^ 3 := by
    have h2P : (2 : L[X]) = 0 := CharTwo.two_eq_zero
    rw [map_pow, map_pow]
    linear_combination (X ^ 2 * C t₀ + X * C t₀ ^ 2) * h2P
  have hX3_0 : ((X + C t₀ : L[X]) ^ 3).coeff 0 = t₀ ^ 3 := by
    rw [hX3_eq]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
      Polynomial.coeff_X, Polynomial.coeff_X_pow]
    simp
  have hX3_1 : ((X + C t₀ : L[X]) ^ 3).coeff 1 = t₀ ^ 2 := by
    rw [hX3_eq]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
      Polynomial.coeff_X, Polynomial.coeff_X_pow]
    simp
  have hX3_2 : ((X + C t₀ : L[X]) ^ 3).coeff 2 = t₀ := by
    rw [hX3_eq]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
      Polynomial.coeff_X, Polynomial.coeff_X_pow]
    simp
  have hX3_3 : ((X + C t₀ : L[X]) ^ 3).coeff 3 = 1 := by
    rw [hX3_eq]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
      Polynomial.coeff_X, Polynomial.coeff_X_pow]
    simp
  -- Coefficients `0, 1, 3` of `N12t = (X + C t₀)^3 * M`.
  have hN0 : N12t.coeff 0 = t₀ ^ 3 * f2 ^ 3 := by
    rw [show N12t = (X + C t₀) ^ 3 * M from rfl, coeff_mul_0, hX3_0, hM0]
  have hN1 : N12t.coeff 1 = t₀ ^ 2 * f2 ^ 3 + t₀ ^ 3 * f2 ^ 2 * f3 := by
    rw [show N12t = (X + C t₀) ^ 3 * M from rfl, coeff_mul_1, hX3_0, hX3_1, hM0, hM1]; ring
  have hN3 : N12t.coeff 3 = f2 ^ 3 + t₀ * f2 ^ 2 * f3 := by
    rw [show N12t = (X + C t₀) ^ 3 * M from rfl, coeff_mul_3,
      hX3_0, hX3_1, hX3_2, hX3_3, hM0, hM1, hM2, hM3]; ring
  -- Coefficients `0, 1, 2, 3` of `A := Pt * Qt ^ 2`.
  let A : L[X] := Pt * Qt ^ 2
  have hA0 : A.coeff 0 = f0 * f3 ^ 2 := by rw [coeff_mul_0, hPt0, hQt2_0]
  have hA1 : A.coeff 1 = 0 := by rw [coeff_mul_1, hPt0, hPt1, hQt2_0, hQt2_1]; ring
  have hA2 : A.coeff 2 = f2 * f3 ^ 2 := by
    rw [coeff_mul_2, hPt0, hPt1, hPt2, hQt2_0, hQt2_1, hQt2_2]; ring
  have hA3 : A.coeff 3 = f3 ^ 3 := by
    rw [coeff_mul_3, hPt0, hPt1, hPt2, hPt3, hQt2_0, hQt2_1, hQt2_2, hQt2_3]; ring
  -- Extract linear system for `Ut.coeff 0, Ut.coeff 1, Ut.coeff 3`.
  have heq0 : f0 * f3 ^ 2 * Ut.coeff 0 = t₀ ^ 3 * f2 ^ 3 := by
    have h := hcoeff_eq 0 (by decide)
    change (A * Ut).coeff 0 = N12t.coeff 0 at h
    rw [coeff_mul_0, hA0, hN0] at h
    exact h
  have heq1 : f0 * f3 ^ 2 * Ut.coeff 1 = t₀ ^ 2 * f2 ^ 3 + t₀ ^ 3 * f2 ^ 2 * f3 := by
    have h := hcoeff_eq 1 (by decide)
    change (A * Ut).coeff 1 = N12t.coeff 1 at h
    rw [coeff_mul_1, hA0, hA1, hN1] at h
    linear_combination h
  have heq3 : f0 * f3 ^ 2 * Ut.coeff 3 + f2 * f3 ^ 2 * Ut.coeff 1 + f3 ^ 3 * Ut.coeff 0 =
      f2 ^ 3 + t₀ * f2 ^ 2 * f3 := by
    have h := hcoeff_eq 3 (by decide)
    change (A * Ut).coeff 3 = N12t.coeff 3 at h
    rw [coeff_mul_3, hA0, hA1, hA2, hA3, hN3] at h
    linear_combination h
  -- Solve for `Ut.coeff 3`.
  rw [resInfty_X_sub_C_pow U t₀ (by decide : 1 ≤ 4)]
  change Ut.coeff 3 = f2 ^ 3 / (f3 ^ 2 * f0) + ((t₀ * f2 ^ 2 / (f3 * f0)) ^ 2 + t₀ * f2 ^ 2 / (f3 * f0))
  have hf0 : f0 ≠ 0 := hP0
  have hf3 : f3 ≠ 0 := hP3
  field_simp [hf0, hf3]
  linear_combination f0 * heq3 - f2 * heq1 - f3 * heq0 -
    (f2 ^ 3 * f3 * t₀ ^ 3 + f2 ^ 4 * t₀ ^ 2) * h2L

/-- **Exact Local Residue Cube Law (`resInfty_S_eq_sum_simple_poles`)**:
At the simple roots `rootsS` of `S` (where `B = oddPart r = C c * S * R`, `IsCoprime S R`,
`c ≠ 0`), the partial-fraction residue at `(S(X^2))^2` equals the square of the simple-pole sum
`∑ β ∈ rootsS, γ_β / (w(β) + u_β)` plus the explicit Artin–Schreier element `y^2 + y`. -/
theorem resInfty_S_eq_sum_simple_poles {F L : Type*} [Field F] [CharP F 2] [Field L] [Algebra F L]
    {r S R w V_S : F[X]} {c : F}
    (hc : c ≠ 0) (hB : oddPart r = C c * S * R) (hcopSR : IsCoprime S R)
    {rootsS : Finset L}
    (hsplitS : S.map (algebraMap F L) = ∏ β ∈ rootsS, (X - C β))
    {t₀ u_val γ_val : L → L}
    (ht₀ : ∀ β ∈ rootsS, (t₀ β) ^ 2 = β)
    (hu : ∀ β ∈ rootsS, (u_val β) ^ 2 = r.eval₂ (algebraMap F L) (t₀ β))
    (hγ : ∀ β ∈ rootsS, (γ_val β) ^ 2 =
      ((Polynomial.hasseDeriv 2 r).eval₂ (algebraMap F L) (t₀ β)) ^ 3 /
        ((Polynomial.hasseDeriv 3 r).eval₂ (algebraMap F L) (t₀ β)) ^ 2)
    (hw_ne : ∀ β ∈ rootsS, w.eval₂ (algebraMap F L) β + u_val β ≠ 0)
    (hVS : (S.comp (X ^ 2)) ^ 2 ∣
      (r + fourPowComp w) * (C c * R.comp (X ^ 2)) ^ 2 * V_S -
        X ^ 3 * (Polynomial.hasseDeriv 2 r ^ 3 +
          Polynomial.hasseDeriv 1 r * Polynomial.hasseDeriv 2 r * Polynomial.hasseDeriv 3 r)) :
    let y : L :=
      ∑ β ∈ rootsS,
        t₀ β * ((Polynomial.hasseDeriv 2 r).eval₂ (algebraMap F L) (t₀ β)) ^ 2 /
          ((Polynomial.hasseDeriv 3 r).eval₂ (algebraMap F L) (t₀ β) *
            (r + fourPowComp w).eval₂ (algebraMap F L) (t₀ β))
    algebraMap F L (resInfty V_S ((S.comp (X ^ 2)) ^ 2)) =
      (∑ β ∈ rootsS, γ_val β / (w.eval₂ (algebraMap F L) β + u_val β)) ^ 2 + (y ^ 2 + y) := by
  classical
  have : CharP L 2 := charP_two_of_algebra' F
  let ι : F →+* L := algebraMap F L
  set f_w : F[X] := r + fourPowComp w
  set N12 : F[X] := X ^ 3 * (Polynomial.hasseDeriv 2 r ^ 3 +
    Polynomial.hasseDeriv 1 r * Polynomial.hasseDeriv 2 r * Polynomial.hasseDeriv 3 r)
  -- Express `((S.comp (X^2))^2).map ι` as `∏ β ∈ rootsS, (X - C (t₀ β)) ^ 4`.
  have hX2_factor : ∀ β ∈ rootsS, (X ^ 2 - C β : L[X]) = (X - C (t₀ β)) ^ 2 := by
    intro β hβ
    rw [CharTwo.sub_eq_add, CharTwo.sub_eq_add, CharTwo.add_sq, ← map_pow, ht₀ β hβ]
  have hS_comp_map : (S.comp (X ^ 2)).map ι = ∏ β ∈ rootsS, (X - C (t₀ β)) ^ 2 := by
    rw [Polynomial.map_comp, hsplitS, Polynomial.map_pow, Polynomial.map_X, Polynomial.prod_comp]
    refine Finset.prod_congr rfl fun β hβ ↦ ?_
    rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, hX2_factor β hβ]
  have hS2_map : ((S.comp (X ^ 2)) ^ 2).map ι = ∏ β ∈ rootsS, (X - C (t₀ β)) ^ 4 := by
    rw [Polynomial.map_pow, hS_comp_map, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun β _ ↦ by ring
  -- Pairwise coprimality of `(X - C (t₀ β)) ^ 4`.
  have ht₀_inj : Set.InjOn t₀ rootsS := by
    intro β₁ hβ₁ β₂ hβ₂ heq
    calc β₁ = (t₀ β₁) ^ 2 := (ht₀ β₁ hβ₁).symm
      _ = (t₀ β₂) ^ 2 := by rw [heq]
      _ = β₂ := ht₀ β₂ hβ₂
  have hcop4 : (rootsS : Set L).Pairwise (fun β₁ β₂ ↦
      IsCoprime ((X - C (t₀ β₁)) ^ 4) ((X - C (t₀ β₂)) ^ 4)) := by
    intro β₁ hβ₁ β₂ hβ₂ hne
    have htne : t₀ β₁ ≠ t₀ β₂ := fun h ↦ hne (ht₀_inj hβ₁ hβ₂ h)
    refine IsCoprime.pow_left (IsCoprime.pow_right ?_)
    exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr htne))
  -- Build local Bézout lifts `U_β` for `V_S.map ι` at each `(X - C (t₀ β)) ^ 4`.
  have hU_exists : ∀ β ∈ rootsS, ∃ U : L[X],
      (X - C (t₀ β)) ^ 4 ∣ (∏ γ ∈ rootsS.erase β, (X - C (t₀ γ)) ^ 4) * U - V_S.map ι := by
    intro β hβ
    have hcop_β : IsCoprime ((X - C (t₀ β)) ^ 4) (∏ γ ∈ rootsS.erase β, (X - C (t₀ γ)) ^ 4) :=
      IsCoprime.prod_right fun γ hγ ↦
        hcop4 hβ (Finset.mem_of_mem_erase hγ) (Finset.ne_of_mem_erase hγ).symm
    obtain ⟨a, b, hab⟩ := hcop_β
    refine ⟨b * V_S.map ι, -(a * V_S.map ι), ?_⟩
    have hmul := congrArg (· * V_S.map ι) hab
    linear_combination hmul
  let U : L → L[X] := fun β ↦ if hβ : β ∈ rootsS then (hU_exists β hβ).choose else 0
  have hU_spec : ∀ β ∈ rootsS,
      (X - C (t₀ β)) ^ 4 ∣ (∏ γ ∈ rootsS.erase β, (X - C (t₀ γ)) ^ 4) * U β - V_S.map ι := by
    intro β hβ
    simpa only [U, hβ, ↓reduceDIte] using (hU_exists β hβ).choose_spec
  -- Apply `resInfty_partial_fraction_finset` in `L[X]`.
  have hpf : algebraMap F L (resInfty V_S ((S.comp (X ^ 2)) ^ 2)) =
      ∑ β ∈ rootsS, resInfty (U β) ((X - C (t₀ β)) ^ 4) := by
    rw [← resInfty_map ι, hS2_map]
    exact resInfty_partial_fraction_finset rootsS (fun β ↦ (X - C (t₀ β)) ^ 4) U (V_S.map ι)
      (fun β _ ↦ ((Polynomial.monic_X_sub_C (t₀ β)).pow 4).ne_zero) hcop4 hU_spec
  -- Compute each local term via `resInfty_local_pole_order_4`.
  have hterm : ∀ β ∈ rootsS,
      resInfty (U β) ((X - C (t₀ β)) ^ 4) =
        (γ_val β / (w.eval₂ ι β + u_val β)) ^ 2 +
          ((t₀ β * ((Polynomial.hasseDeriv 2 r).eval₂ ι (t₀ β)) ^ 2 /
            ((Polynomial.hasseDeriv 3 r).eval₂ ι (t₀ β) * f_w.eval₂ ι (t₀ β))) ^ 2 +
            t₀ β * ((Polynomial.hasseDeriv 2 r).eval₂ ι (t₀ β)) ^ 2 /
              ((Polynomial.hasseDeriv 3 r).eval₂ ι (t₀ β) * f_w.eval₂ ι (t₀ β))) := by
    intro β hβ
    set P : L[X] := f_w.map ι
    set S_er : L[X] := ∏ γ ∈ rootsS.erase β, (X - C (t₀ γ)) ^ 2
    set Q : L[X] := C (ι c) * S_er * (R.comp (X ^ 2)).map ι
    have hP1 : Polynomial.hasseDeriv 1 P = (X - C (t₀ β)) ^ 2 * Q := by
      have h1 : Polynomial.hasseDeriv 1 f_w = C c * S.comp (X ^ 2) * R.comp (X ^ 2) := by
        rw [hasseDeriv_one_add_fourPowComp, Polynomial.hasseDeriv_one,
          derivative_eq_oddPart_comp_sq, hB, Polynomial.mul_comp, Polynomial.mul_comp,
          Polynomial.C_comp]
      rw [show P = f_w.map ι from rfl, Polynomial.hasseDeriv_map, h1, Polynomial.map_mul,
        Polynomial.map_mul, Polynomial.map_C, hS_comp_map,
        ← Finset.mul_prod_erase rootsS (fun γ ↦ (X - C (t₀ γ)) ^ 2) hβ]
      ring
    have hfw_eval : P.eval (t₀ β) = (w.eval₂ ι β + u_val β) ^ 2 := by
      rw [show P = f_w.map ι from rfl, Polynomial.eval_map, Polynomial.eval₂_add,
        eval₂_fourPowComp, ht₀ β hβ, ← hu β hβ, CharTwo.add_sq, add_comm]
    have hP0 : P.eval (t₀ β) ≠ 0 := by
      rw [hfw_eval]
      exact pow_ne_zero 2 (hw_ne β hβ)
    -- Show `(hasseDeriv 3 P).eval (t₀ β) ≠ 0`.
    have hS_deriv_ne : (Polynomial.derivative (S.map ι)).eval β ≠ 0 := by
      rw [hsplitS, Polynomial.derivative_prod_finset, Polynomial.eval_finsetSum,
        Finset.sum_eq_single β]
      · simp only [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
          sub_zero, mul_one, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C]
        rw [Finset.prod_ne_zero_iff]
        intro γ hγ
        exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hγ).symm
      · intro γ _ hγβ
        rw [Polynomial.eval_mul, Polynomial.eval_prod]
        have hβ_er : β ∈ rootsS.erase γ := Finset.mem_erase.mpr ⟨hγβ.symm, hβ⟩
        rw [Finset.prod_eq_zero hβ_er (by simp), zero_mul]
      · intro hnot; exact absurd hβ hnot
    have hR_eval_ne : R.eval₂ ι β ≠ 0 := by
      obtain ⟨a, b, hab⟩ := hcopSR
      have hev := congrArg (Polynomial.eval₂ ι β) hab
      have hS0 : S.eval₂ ι β = 0 := by
        rw [← Polynomial.eval_map, hsplitS, Polynomial.eval_prod]
        exact Finset.prod_eq_zero hβ (by simp)
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_one, hS0,
        mul_zero, zero_add] at hev
      intro hR0
      rw [hR0, mul_zero] at hev
      exact zero_ne_one hev
    have hP3_eq : (Polynomial.hasseDeriv 3 P).eval (t₀ β) =
        ι c * (Polynomial.derivative (S.map ι)).eval β * R.eval₂ ι β := by
      rw [show P = f_w.map ι from rfl, Polynomial.hasseDeriv_map,
        hasseDeriv_three_add_fourPowComp, hasseDeriv_three_eq_derivative_oddPart_comp_sq,
        Polynomial.eval_map, Polynomial.eval₂_comp]
      simp only [Polynomial.eval₂_pow, Polynomial.eval₂_X, ht₀ β hβ]
      rw [← Polynomial.eval_map, ← Polynomial.derivative_map, hB, Polynomial.map_mul,
        Polynomial.map_mul, Polynomial.map_C]
      have hS0 : (S.map ι).eval β = 0 := by
        rw [hsplitS, Polynomial.eval_prod]
        exact Finset.prod_eq_zero hβ (by simp)
      simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hS0, mul_zero, add_zero,
        Polynomial.eval_map]
    have hP3 : (Polynomial.hasseDeriv 3 P).eval (t₀ β) ≠ 0 := by
      rw [hP3_eq]
      exact mul_ne_zero (mul_ne_zero ((map_ne_zero ι).mpr hc) hS_deriv_ne) hR_eval_ne
    -- Show `(X - C (t₀ β)) ^ 4 ∣ P * Q ^ 2 * U β - N12(P)`.
    have hU_local : (X - C (t₀ β)) ^ 4 ∣
        P * Q ^ 2 * U β - X ^ 3 * (Polynomial.hasseDeriv 2 P ^ 3 +
          Polynomial.hasseDeriv 1 P * Polynomial.hasseDeriv 2 P * Polynomial.hasseDeriv 3 P) := by
      have hN12_eq : X ^ 3 * (Polynomial.hasseDeriv 2 P ^ 3 +
          Polynomial.hasseDeriv 1 P * Polynomial.hasseDeriv 2 P * Polynomial.hasseDeriv 3 P) =
          N12.map ι := by
        simp only [P, Polynomial.hasseDeriv_map]
        rw [show f_w = r + fourPowComp w from rfl, hasseDeriv_one_add_fourPowComp,
          hasseDeriv_two_add_fourPowComp, hasseDeriv_three_add_fourPowComp]
        simp only [N12, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X]
      rw [hN12_eq]
      have hVS_map : ((S.comp (X ^ 2)) ^ 2).map ι ∣
          P * ((C c * R.comp (X ^ 2)) ^ 2).map ι * V_S.map ι - N12.map ι := by
        have hm := Polynomial.map_dvd ι hVS
        simpa only [P, Polynomial.map_sub, Polynomial.map_mul] using hm
      have hX4_dvd_S2 : (X - C (t₀ β)) ^ 4 ∣ ((S.comp (X ^ 2)) ^ 2).map ι := by
        rw [hS2_map]
        exact Finset.dvd_prod_of_mem _ hβ
      have h1 : (X - C (t₀ β)) ^ 4 ∣
          P * ((C c * R.comp (X ^ 2)) ^ 2).map ι * V_S.map ι - N12.map ι :=
        hX4_dvd_S2.trans hVS_map
      have hQ2_eq : Q ^ 2 = ((C c * R.comp (X ^ 2)) ^ 2).map ι *
          ∏ γ ∈ rootsS.erase β, (X - C (t₀ γ)) ^ 4 := by
        have hS_er2 : S_er ^ 2 = ∏ γ ∈ rootsS.erase β, (X - C (t₀ γ)) ^ 4 := by
          rw [show S_er = ∏ γ ∈ rootsS.erase β, (X - C (t₀ γ)) ^ 2 from rfl, ← Finset.prod_pow]
          refine Finset.prod_congr rfl fun γ _ ↦ by ring
        simp only [Q, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_C]
        rw [← hS_er2]
        ring
      have h2 : (X - C (t₀ β)) ^ 4 ∣
          P * ((C c * R.comp (X ^ 2)) ^ 2).map ι *
            ((∏ γ ∈ rootsS.erase β, (X - C (t₀ γ)) ^ 4) * U β - V_S.map ι) :=
        dvd_mul_of_dvd_right (hU_spec β hβ) _
      have hident : P * Q ^ 2 * U β - N12.map ι =
          P * ((C c * R.comp (X ^ 2)) ^ 2).map ι *
            ((∏ γ ∈ rootsS.erase β, (X - C (t₀ γ)) ^ 4) * U β - V_S.map ι) +
            (P * ((C c * R.comp (X ^ 2)) ^ 2).map ι * V_S.map ι - N12.map ι) := by
        rw [hQ2_eq]
        ring
      rw [hident]
      exact dvd_add h2 h1
    rw [resInfty_local_pole_order_4 hP1 hP0 hP3 hU_local]
    have hf2_eq : (Polynomial.hasseDeriv 2 P).eval (t₀ β) =
        (Polynomial.hasseDeriv 2 r).eval₂ ι (t₀ β) := by
      rw [show P = f_w.map ι from rfl, Polynomial.hasseDeriv_map,
        hasseDeriv_two_add_fourPowComp, Polynomial.eval_map]
    have hf3_eq : (Polynomial.hasseDeriv 3 P).eval (t₀ β) =
        (Polynomial.hasseDeriv 3 r).eval₂ ι (t₀ β) := by
      rw [show P = f_w.map ι from rfl, Polynomial.hasseDeriv_map,
        hasseDeriv_three_add_fourPowComp, Polynomial.eval_map]
    have hf0_eq : P.eval (t₀ β) = f_w.eval₂ ι (t₀ β) := by
      rw [show P = f_w.map ι from rfl, Polynomial.eval_map]
    rw [hf2_eq, hf3_eq, hf0_eq]
    congr 1
    rw [← hf0_eq, hfw_eval, div_pow, hγ β hβ, div_div]
  -- Sum all local terms in characteristic 2.
  rw [hpf, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← CharTwo.sum_sq, ← CharTwo.sum_sq]

open Classical in
/-- Splitting of a monic squarefree polynomial over a perfect field into distinct linear factors
over an algebraically closed extension. -/
lemma monic_squarefree_splits_finset {F L : Type*} [Field F] [PerfectField F]
    [Field L] [Algebra F L] [IsAlgClosed L] {S : F[X]} (hSm : S.Monic) (hSsq : Squarefree S) :
    S.map (algebraMap F L) = ∏ β ∈ (S.map (algebraMap F L)).roots.toFinset, (X - C β) ∧
      (S.map (algebraMap F L)).roots.toFinset.card = S.natDegree := by
  let ι : F →+* L := algebraMap F L
  have hsep : S.Separable := PerfectField.separable_iff_squarefree.mpr hSsq
  have hnd : (S.map ι).roots.Nodup := Polynomial.nodup_roots hsep.map
  have hsplits : (S.map ι).Splits := IsAlgClosed.splits (S.map ι)
  have hcard : (S.map ι).roots.card = S.natDegree := by
    rw [← hSm.natDegree_map ι]
    exact (Polynomial.Splits.natDegree_eq_card_roots hsplits).symm
  have hprod : S.map ι = ((S.map ι).roots.map (fun β ↦ X - C β)).prod :=
    (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hSm.map ι)
      (by rw [hcard, hSm.natDegree_map])).symm
  constructor
  · rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnd]
    exact hprod
  · rw [Multiset.toFinset_card_of_nodup hnd, hcard]

open Classical in
/-- Frobenius `x ↦ x ^ (2 ^ a)` maps the root set of any polynomial `S ∈ F[X]` (`|F| = 2 ^ a`)
bijectively onto itself. -/
lemma frob_mem_roots_toFinset {F L : Type*} [Field F] [Finite F] [CharP F 2]
    {a : ℕ} (hcard : Nat.card F = 2 ^ a) [Field L] [Algebra F L]
    {S : F[X]} (hS : S ≠ 0) {β : L} (hβ : β ∈ (S.map (algebraMap F L)).roots.toFinset) :
    β ^ (2 ^ a) ∈ (S.map (algebraMap F L)).roots.toFinset := by
  have hSm_ne : S.map (algebraMap F L) ≠ 0 := fun h0 ↦
    hS (Polynomial.map_injective _ (algebraMap F L).injective (by simpa using h0))
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hSm_ne, Polynomial.IsRoot, Polynomial.eval_map] at hβ ⊢
  rw [eval₂_pow_two_pow hcard, hβ, zero_pow (pow_ne_zero a (by norm_num : (2 : ℕ) ≠ 0))]

/-- Any sum `∑ β ∈ s, g β` over a finite set `s ⊆ L` closed under `x ↦ x ^ (2 ^ a)` where `g` is
Frobenius-equivariant is fixed by `x ↦ x ^ (2 ^ a)`. -/
lemma sum_pow_two_pow_eq_self_of_equivariant {L : Type*} [Field L] [CharP L 2]
    (a : ℕ) {s : Finset L} (hs : ∀ β ∈ s, β ^ (2 ^ a) ∈ s)
    (g : L → L) (hg : ∀ β ∈ s, (g β) ^ (2 ^ a) = g (β ^ (2 ^ a))) :
    (∑ β ∈ s, g β) ^ (2 ^ a) = ∑ β ∈ s, g β := by
  classical
  have hfinj : Function.Injective (fun x : L ↦ x ^ (2 ^ a)) := by
    intro x y hxy
    dsimp only at hxy
    have h0 : (x + y) ^ (2 ^ a) = 0 := by
      rw [add_pow_two_pow, hxy, CharTwo.add_self_eq_zero]
    have hxy0 : x + y = 0 := by
      have : ∀ k (z : L), z ^ (2 ^ k) = 0 → z = 0 := by
        intro k
        induction k with
        | zero => intro z hz; simpa using hz
        | succ k ih =>
          intro z hz
          rw [pow_succ, pow_mul, sq, mul_eq_zero, or_self] at hz
          exact ih z hz
      exact this a (x + y) h0
    exact CharTwo.add_eq_zero.mp hxy0
  have himg : s.image (fun β ↦ β ^ (2 ^ a)) = s := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hx
      exact hs β hβ
    · rw [Finset.card_image_of_injective s hfinj]
  rw [sum_pow_two_pow]
  calc ∑ β ∈ s, (g β) ^ (2 ^ a)
      = ∑ β ∈ s, g (β ^ (2 ^ a)) := Finset.sum_congr rfl hg
    _ = ∑ x ∈ s.image (fun β ↦ β ^ (2 ^ a)), g x :=
        (Finset.sum_image (fun β₁ _ β₂ _ h ↦ hfinj h)).symm
    _ = ∑ x ∈ s, g x := by rw [himg]

open Classical in
/-- **Master Untwisted Sub-Fibre Freezing Theorem**:
For a finite field `F` of characteristic `2` with `|F| = 2 ^ a`, an algebraically closed extension
`L / F`, monic `r ∈ F[X]` with `B = oddPart r ≠ 0`, `S = sqfPart (monic B)`, `R = powPart (monic B)`,
any multiple `Q_fr` of `R`, and any base `w0` with `deg w0 < D := (deg r + 3) / 4` and
`IsCoprime (r + fourPowComp w0) (R(X^2))`:
on the sub-fibre `w = w0 + Q_fr * v` with `deg(Q_fr * v) < D - e_∞`
(`e_∞ = 0` for odd `deg r`, `e_∞ = (deg r / 2 - 1 - deg B) + 1` for even `deg r`),
`moebius (r + fourPowComp w)` reduces to `ε * psi2 a sum_F` where `sum_F` lifts to a simple-pole
sum over the roots of `S`, with `ε ∈ {±1}` and poles/residues independent of `v`. -/
theorem moebius_fourPower_subfibre_eq_psi2 {F L : Type*} [Field F] [Finite F] [CharP F 2]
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
    ∃ (ε : ℤ) (t₀ γ_val u_val : L → L),
      (ε = 1 ∨ ε = -1) ∧
      (S.map (algebraMap F L) = ∏ β ∈ rootsS, (X - C β) ∧ rootsS.card = S.natDegree) ∧
      (∀ β ∈ rootsS, (t₀ β) ^ 2 = β) ∧
      (∀ β ∈ rootsS, (u_val β) ^ 2 = r.eval₂ (algebraMap F L) (t₀ β)) ∧
      (∀ β ∈ rootsS, (γ_val β = 0 ↔ (Polynomial.hasseDeriv 2 r).eval₂ (algebraMap F L) (t₀ β) = 0)) ∧
      ∀ v : F[X], (Q_fr * v).degree < (((D - e_inf : ℕ) : WithBot ℕ)) →
        let w := w0 + Q_fr * v
        let f_w := r + fourPowComp w
        (f_w.Monic ∧ f_w.natDegree = r.natDegree) ∧
        (f_w.Separable ↔ ∀ β ∈ rootsS, w.eval₂ (algebraMap F L) β + u_val β ≠ 0) ∧
        (f_w.Separable → ∃ sum_F : F,
          algebraMap F L sum_F = ∑ β ∈ rootsS, γ_val β / (w.eval₂ (algebraMap F L) β + u_val β) ∧
          moebius f_w = ε * psi2 a sum_F) := by
  classical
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
  -- Choose square roots `t₀, u_val, γ_val` in the algebraically closed field `L`.
  let t₀ : L → L := fun β ↦ (IsAlgClosed.exists_pow_nat_eq β (by decide : 0 < 2)).choose
  have ht₀ : ∀ β, (t₀ β) ^ 2 = β := fun β ↦
    (IsAlgClosed.exists_pow_nat_eq β (by decide : 0 < 2)).choose_spec
  let u_val : L → L := fun β ↦
    (IsAlgClosed.exists_pow_nat_eq (r.eval₂ ι (t₀ β)) (by decide : 0 < 2)).choose
  have hu : ∀ β, (u_val β) ^ 2 = r.eval₂ ι (t₀ β) := fun β ↦
    (IsAlgClosed.exists_pow_nat_eq (r.eval₂ ι (t₀ β)) (by decide : 0 < 2)).choose_spec
  let γ_val : L → L := fun β ↦
    (IsAlgClosed.exists_pow_nat_eq
      (((Polynomial.hasseDeriv 2 r).eval₂ ι (t₀ β)) ^ 3 /
        ((Polynomial.hasseDeriv 3 r).eval₂ ι (t₀ β)) ^ 2) (by decide : 0 < 2)).choose
  have hγ : ∀ β, (γ_val β) ^ 2 =
      ((Polynomial.hasseDeriv 2 r).eval₂ ι (t₀ β)) ^ 3 /
        ((Polynomial.hasseDeriv 3 r).eval₂ ι (t₀ β)) ^ 2 := fun β ↦
    (IsAlgClosed.exists_pow_nat_eq _ (by decide : 0 < 2)).choose_spec
  -- Show `(hasseDeriv 3 r).eval₂ ι (t₀ β) ≠ 0` for all `β ∈ rootsS`.
  have hf3_ne : ∀ β ∈ rootsS, (Polynomial.hasseDeriv 3 r).eval₂ ι (t₀ β) ≠ 0 := by
    intro β hβ
    have hS_deriv_ne : (Polynomial.derivative (S.map ι)).eval β ≠ 0 := by
      rw [hsplitS, Polynomial.derivative_prod_finset, Polynomial.eval_finsetSum,
        Finset.sum_eq_single β]
      · simp only [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
          sub_zero, mul_one, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C]
        rw [Finset.prod_ne_zero_iff]
        intro γ hγ
        exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hγ).symm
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
    simp only [Polynomial.eval₂_pow, Polynomial.eval₂_X, ht₀ β]
    rw [← Polynomial.eval_map, ← Polynomial.derivative_map, show oddPart r = B from rfl,
      hB_eq, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hS0, mul_zero, add_zero,
      Polynomial.eval_map]
    exact mul_ne_zero (mul_ne_zero ((map_ne_zero ι).mpr hc) hS_deriv_ne) hR_eval_ne
  -- Build the constant Bézout lift `V_R0` at `w0` (exists since `IsCoprime f0 (R(X^2))`).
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
  -- Define the frozen base constant `const_F` and sign `ε`.
  set const_F : F :=
    ((Nat.choose r.natDegree 2 + Nat.choose r.natDegree 4 : ℕ) : F) +
      resInfty N12 (f0 * f1 ^ 2) + resInfty V_R0 A_R
  let ε : ℤ := (-1 : ℤ) ^ r.natDegree * psi2 a const_F
  refine ⟨ε, t₀, γ_val, u_val, ?_, hsplit_card, fun β _ ↦ ht₀ β, fun β _ ↦ hu β, ?_, ?_⟩
  · -- `ε = 1 ∨ ε = -1`
    have h1 : (-1 : ℤ) ^ r.natDegree = 1 ∨ (-1 : ℤ) ^ r.natDegree = -1 := neg_one_pow_eq_or ℤ _
    have h2 : psi2 a const_F = 1 ∨ psi2 a const_F = -1 := by
      unfold psi2; split_ifs <;> simp
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [ε, h1, h2]
  · -- `γ_val β = 0 ↔ (hasseDeriv 2 r).eval₂ ι (t₀ β) = 0`
    intro β hβ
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
  · -- Main sub-fibre statement for each `v`.
    intro v hv
    set w := w0 + Q_fr * v
    set f_w := r + fourPowComp w
    have hw_deg : w.degree < (D : WithBot ℕ) := by
      have hle : ((D - e_inf : ℕ) : WithBot ℕ) ≤ (D : WithBot ℕ) := by
        exact_mod_cast Nat.sub_le D e_inf
      exact (Polynomial.degree_add_le _ _).trans_lt (max_lt hw0 (hv.trans_le hle))
    have hfw_mon_deg : f_w.Monic ∧ f_w.natDegree = r.natDegree :=
      monic_add_fourPowComp hr hw_deg
    -- Separability characterization.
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
      have hS_comp_map : (S.comp (X ^ 2)).map ι = ∏ β ∈ rootsS, (X - C (t₀ β)) ^ 2 := by
        rw [Polynomial.map_comp, hsplitS, Polynomial.map_pow, Polynomial.map_X, Polynomial.prod_comp]
        refine Finset.prod_congr rfl fun β _ ↦ ?_
        rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, CharTwo.sub_eq_add,
          CharTwo.sub_eq_add, CharTwo.add_sq, ← map_pow, ht₀ β]
      rw [hS_comp_map, IsCoprime.prod_right_iff]
      refine forall₂_congr fun β _ ↦ ?_
      rw [IsCoprime.pow_right_iff (by decide : 0 < 2), isCoprime_X_sub_C_iff_eval_ne_zero,
        Polynomial.eval_map, Polynomial.eval₂_add, eval₂_fourPowComp,
        ht₀ β, ← hu β, ← CharTwo.add_sq, add_comm, ne_eq, sq, mul_eq_zero, or_self]
    refine ⟨hfw_mon_deg, hsep_iff, ?_⟩
    -- Now assume `f_w.Separable` and compute `moebius f_w`.
    intro hsep
    have hw_ne : ∀ β ∈ rootsS, w.eval₂ ι β + u_val β ≠ 0 := hsep_iff.mp hsep
    -- Build `V`, `V_S`, `V_R`.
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
    -- Partial fraction split of `resInfty V (f1 ^ 2) = resInfty V_S A_S + resInfty V_R A_R`.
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
    -- `resInfty V_R A_R = resInfty V_R0 A_R`.
    have hVR_const : resInfty V_R A_R = resInfty V_R0 A_R :=
      resInfty_R_const_on_subfibre hc hcopSR hR_dvd hcop0 hVR0 hVR
    -- `resInfty N12 (f_w * f1 ^ 2) = resInfty N12 (f0 * f1 ^ 2)`.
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
    -- Apply `resInfty_S_eq_sum_simple_poles` and Frobenius descent.
    have hlocal := resInfty_S_eq_sum_simple_poles hc hB_eq hcopSR hsplitS
      (fun β _ ↦ ht₀ β) (fun β _ ↦ hu β) (fun β _ ↦ hγ β) hw_ne hVS
    set sum_L : L := ∑ β ∈ rootsS, γ_val β / (w.eval₂ ι β + u_val β)
    set y_L : L := ∑ β ∈ rootsS,
      t₀ β * ((Polynomial.hasseDeriv 2 r).eval₂ ι (t₀ β)) ^ 2 /
        ((Polynomial.hasseDeriv 3 r).eval₂ ι (t₀ β) * f_w.eval₂ ι (t₀ β))
    have hroots_frob : ∀ β ∈ rootsS, β ^ (2 ^ a) ∈ rootsS := fun β hβ ↦
      frob_mem_roots_toFinset hcard hS_mon.ne_zero hβ
    have ht₀_frob : ∀ β, (t₀ β) ^ (2 ^ a) = t₀ (β ^ (2 ^ a)) := fun β ↦ by
      apply sq_injective_char2
      rw [← pow_mul, mul_comm (2 ^ a) 2, pow_mul, ht₀ β, ht₀ (β ^ (2 ^ a))]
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
    -- Combine with `moebius_eq_resInfty_formula`.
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

end LocalCubeLaw

/-! ## §4. Universal `M`-Twisted Modular-Inverse Mimicry & `W₂`-Shift / `W₃`-Norm Freezing -/

section MTwistedFibre

/-- The second-order Wronskian `W₂(r, M) = M * hasseDeriv 2 r + hasseDeriv 2 M * r`. -/
noncomputable def W2 {F : Type*} [Field F] (r M : F[X]) : F[X] :=
  M * Polynomial.hasseDeriv 2 r + Polynomial.hasseDeriv 2 M * r

/-- Leibniz rule for `hasseDeriv 2` of a product. -/
lemma hasseDeriv_mul_two {R : Type*} [CommSemiring R] (f g : R[X]) :
    Polynomial.hasseDeriv 2 (f * g) =
      f * Polynomial.hasseDeriv 2 g + Polynomial.hasseDeriv 1 f * Polynomial.hasseDeriv 1 g +
        Polynomial.hasseDeriv 2 f * g := by
  rw [Polynomial.hasseDeriv_mul]
  simp [Finset.Nat.sum_antidiagonal_succ, Polynomial.hasseDeriv_zero, add_assoc]

/-- Leibniz rule for `hasseDeriv 3` of a product. -/
lemma hasseDeriv_mul_three {R : Type*} [CommSemiring R] (f g : R[X]) :
    Polynomial.hasseDeriv 3 (f * g) =
      f * Polynomial.hasseDeriv 3 g + Polynomial.hasseDeriv 1 f * Polynomial.hasseDeriv 2 g +
        Polynomial.hasseDeriv 2 f * Polynomial.hasseDeriv 1 g + Polynomial.hasseDeriv 3 f * g := by
  rw [Polynomial.hasseDeriv_mul]
  simp [Finset.Nat.sum_antidiagonal_succ, Polynomial.hasseDeriv_zero, add_assoc]

/-- In characteristic 2, `hasseDeriv 1 (X ^ 2 * fourPowComp v) = 0`. -/
lemma hasseDeriv_one_X_sq_mul_fourPowComp {F : Type*} [Field F] [CharP F 2] (v : F[X]) :
    Polynomial.hasseDeriv 1 (X ^ 2 * fourPowComp v) = 0 := by
  rw [Polynomial.hasseDeriv_one, Polynomial.derivative_mul, Polynomial.derivative_X_pow,
    ← Polynomial.hasseDeriv_one, hasseDeriv_one_fourPowComp, mul_zero, add_zero]
  have h2 : (C (2 : F) : F[X]) = 0 := by rw [CharTwo.two_eq_zero, map_zero]
  simp [h2]

/-- In characteristic 2, `hasseDeriv 2 (X ^ 2 * fourPowComp v) = fourPowComp v`. -/
lemma hasseDeriv_two_X_sq_mul_fourPowComp {F : Type*} [Field F] [CharP F 2] (v : F[X]) :
    Polynomial.hasseDeriv 2 (X ^ 2 * fourPowComp v) = fourPowComp v := by
  rw [hasseDeriv_mul_two, hasseDeriv_one_fourPowComp, hasseDeriv_two_fourPowComp,
    mul_zero, mul_zero, zero_add, zero_add]
  have hX2 : Polynomial.hasseDeriv 2 (X ^ 2 : F[X]) = 1 := by
    ext m
    rw [Polynomial.hasseDeriv_coeff, Polynomial.coeff_X_pow, Polynomial.coeff_one]
    rcases m with _ | m
    · simp
    · simp
  rw [hX2, one_mul]

/-- **Exact `W₂` Wronskian Shift Identity**:
In characteristic 2, `W2 (r + M * X ^ 2 * fourPowComp v) M = W2 r M + M ^ 2 * fourPowComp v`. -/
theorem W2_shift_fourPowComp {F : Type*} [Field F] [CharP F 2] (r M v : F[X]) :
    W2 (r + M * X ^ 2 * fourPowComp v) M = W2 r M + M ^ 2 * fourPowComp v := by
  have h2_mul : Polynomial.hasseDeriv 2 (M * (X ^ 2 * fourPowComp v)) =
      M * fourPowComp v + Polynomial.hasseDeriv 2 M * (X ^ 2 * fourPowComp v) := by
    rw [hasseDeriv_mul_two, hasseDeriv_one_X_sq_mul_fourPowComp,
      hasseDeriv_two_X_sq_mul_fourPowComp, mul_zero, add_zero]
  unfold W2
  rw [mul_assoc M (X ^ 2), map_add, h2_mul]
  have h2P : (2 : F[X]) = 0 := CharTwo.two_eq_zero
  linear_combination (Polynomial.hasseDeriv 2 M * M * X ^ 2 * fourPowComp v) * h2P

/-- In characteristic 2, `Q_T2 = M * derivative r + derivative M * r` has vanishing derivative,
hence `Q_T2 = (evenPart Q_T2).comp (X ^ 2)`. -/
lemma Q_T2_eq_evenPart_comp_X_sq {F : Type*} [Field F] [CharP F 2] (r M : F[X]) :
    M * Polynomial.derivative r + Polynomial.derivative M * r =
      (evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r)).comp (X ^ 2) := by
  set Q := M * Polynomial.derivative r + Polynomial.derivative M * r
  have hderiv0 : Polynomial.derivative Q = 0 := by
    have hdd : ∀ p : F[X], Polynomial.derivative (Polynomial.derivative p) = 0 := fun p ↦ by
      rw [← Polynomial.hasseDeriv_one, hasseDeriv_comp_apply 1 1 p]
      have h2 : ((Nat.choose 2 1 : ℕ) : F) = 0 := by
        rw [show Nat.choose 2 1 = 2 by decide]; exact CharTwo.two_eq_zero
      rw [h2, map_zero, zero_mul]
    simp only [Q, Polynomial.derivative_add, Polynomial.derivative_mul, hdd, mul_zero, zero_mul,
      add_zero, zero_add]
    rw [mul_comm (Polynomial.derivative M), CharTwo.add_self_eq_zero]
  rw [derivative_eq_oddPart_comp_sq] at hderiv0
  have hodd0 : oddPart Q = 0 := comp_X_sq_injective (by simpa using hderiv0)
  conv_lhs => rw [eq_evenPart_add_X_mul_oddPart Q]
  simp [hodd0]

/-- In characteristic 2, `Q_T2` is invariant under `r ↦ r + M * fourPowComp w`. -/
lemma Q_T2_add_M_mul_fourPowComp {F : Type*} [Field F] [CharP F 2] (r M w : F[X]) :
    M * Polynomial.derivative (r + M * fourPowComp w) +
      Polynomial.derivative M * (r + M * fourPowComp w) =
    M * Polynomial.derivative r + Polynomial.derivative M * r := by
  have hdw : Polynomial.derivative (fourPowComp w) = 0 := by
    rw [← Polynomial.hasseDeriv_one, hasseDeriv_one_fourPowComp]
  rw [Polynomial.derivative_add, Polynomial.derivative_mul, hdw, mul_zero, add_zero]
  have h2P : (2 : F[X]) = 0 := CharTwo.two_eq_zero
  linear_combination (M * Polynomial.derivative M * fourPowComp w) * h2P

/-- For monic `r, M` with `M.natDegree < r.natDegree` and odd `r.natDegree - M.natDegree`,
`Q_T2 = M * r' + M' * r` is monic of degree `r.natDegree + M.natDegree - 1`. -/
lemma Q_T2_monic_of_odd_sub {F : Type*} [Field F] [CharP F 2] {r M : F[X]}
    (hr : r.Monic) (hM : M.Monic) (hlt : M.natDegree < r.natDegree)
    (hodd : Odd (r.natDegree - M.natDegree)) :
    (M * Polynomial.derivative r + Polynomial.derivative M * r).Monic ∧
      (M * Polynomial.derivative r + Polynomial.derivative M * r).natDegree =
        r.natDegree + M.natDegree - 1 := by
  set Q := M * Polynomial.derivative r + Polynomial.derivative M * r
  set d := r.natDegree + M.natDegree - 1
  have hdeg_le : Q.natDegree ≤ d := by
    have h1 : (M * Polynomial.derivative r).natDegree ≤ d := by
      calc (M * Polynomial.derivative r).natDegree
          ≤ M.natDegree + (Polynomial.derivative r).natDegree := Polynomial.natDegree_mul_le
        _ ≤ M.natDegree + (r.natDegree - 1) :=
            Nat.add_le_add_left (Polynomial.natDegree_derivative_le r) _
        _ = d := by omega
    have h2 : (Polynomial.derivative M * r).natDegree ≤ d := by
      by_cases hM0 : M.natDegree = 0
      · have hM1 : M = 1 := Polynomial.eq_one_of_monic_natDegree_zero hM hM0
        simp [hM1]
      · calc (Polynomial.derivative M * r).natDegree
            ≤ (Polynomial.derivative M).natDegree + r.natDegree := Polynomial.natDegree_mul_le
          _ ≤ (M.natDegree - 1) + r.natDegree :=
              Nat.add_le_add_right (Polynomial.natDegree_derivative_le M) _
          _ = d := by omega
    exact (Polynomial.natDegree_add_le _ _).trans (max_le h1 h2)
  -- Compute `Q.coeff d = (r.natDegree + M.natDegree : F) = 1`.
  have hc1 : (M * Polynomial.derivative r).coeff d = (r.natDegree : F) := by
    rw [Polynomial.coeff_mul]
    have hmem : (M.natDegree, r.natDegree - 1) ∈ Finset.antidiagonal d := by
      rw [Finset.mem_antidiagonal]; omega
    rw [Finset.sum_eq_single (M.natDegree, r.natDegree - 1)]
    · rw [Polynomial.coeff_natDegree, hM.leadingCoeff, one_mul, Polynomial.coeff_derivative]
      have hsub : r.natDegree - 1 + 1 = r.natDegree := by omega
      dsimp only
      rw [hsub, Polynomial.coeff_natDegree, hr.leadingCoeff, one_mul, ← Nat.cast_add_one]
      exact congrArg Nat.cast hsub
    · intro p hp hne
      rw [Finset.mem_antidiagonal] at hp
      by_cases h1 : M.natDegree < p.1
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h1, zero_mul]
      · have h2 : r.natDegree - 1 < p.2 := by
          by_contra hle; apply hne; ext <;> dsimp <;> omega
        rw [Polynomial.coeff_derivative,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : r.natDegree < p.2 + 1), zero_mul,
          mul_zero]
    · intro hnot; exact absurd hmem hnot
  have hc2 : (Polynomial.derivative M * r).coeff d = (M.natDegree : F) := by
    by_cases hM0 : M.natDegree = 0
    · have hM1 : M = 1 := Polynomial.eq_one_of_monic_natDegree_zero hM hM0
      simp [hM1]
    · rw [Polynomial.coeff_mul]
      have hmem : (M.natDegree - 1, r.natDegree) ∈ Finset.antidiagonal d := by
        rw [Finset.mem_antidiagonal]; omega
      rw [Finset.sum_eq_single (M.natDegree - 1, r.natDegree)]
      · rw [Polynomial.coeff_natDegree, hr.leadingCoeff, mul_one, Polynomial.coeff_derivative]
        have hsub : M.natDegree - 1 + 1 = M.natDegree := by omega
        dsimp only
        rw [hsub, Polynomial.coeff_natDegree, hM.leadingCoeff, one_mul, ← Nat.cast_add_one]
        exact congrArg Nat.cast hsub
      · intro p hp hne
        rw [Finset.mem_antidiagonal] at hp
        by_cases h2 : r.natDegree < p.2
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h2, mul_zero]
        · have h1 : M.natDegree - 1 < p.1 := by
            by_contra hle; apply hne; ext <;> dsimp <;> omega
          rw [Polynomial.coeff_derivative,
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : M.natDegree < p.1 + 1), zero_mul,
            zero_mul]
      · intro hnot; exact absurd hmem hnot
  have hcQ : Q.coeff d = 1 := by
    rw [Polynomial.coeff_add, hc1, hc2, ← Nat.cast_add]
    rcases hodd with ⟨k, hk⟩
    have hsum : r.natDegree + M.natDegree = 2 * (k + M.natDegree) + 1 := by omega
    rw [hsum, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, CharTwo.two_eq_zero,
      zero_mul, zero_add]
  have hdeg_eq : Q.natDegree = d :=
    le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero (by rw [hcQ]; exact one_ne_zero))
  refine ⟨?_, hdeg_eq⟩
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg_eq, hcQ]

/-- Divisibility over `F[X]` descends from divisibility over `L[X]`. -/
lemma dvd_of_map_dvd' {F L : Type*} [Field F] [Field L] [Algebra F L]
    {g P : F[X]} (hdvd : g.map (algebraMap F L) ∣ P.map (algebraMap F L)) :
    g ∣ P := by
  by_cases hg : g = 0
  · subst hg
    simp only [Polynomial.map_zero, zero_dvd_iff] at hdvd
    have hP : P = 0 := Polynomial.map_injective _ (algebraMap F L).injective (by simpa using hdvd)
    simp [hP]
  · have hmod : P % g = 0 := by
      by_contra hne
      have hdiv_eq : P = g * (P / g) + P % g := (EuclideanDomain.div_add_mod P g).symm
      have hmap_eq : P.map (algebraMap F L) =
          g.map (algebraMap F L) * (P / g).map (algebraMap F L) + (P % g).map (algebraMap F L) := by
        rw [← Polynomial.map_mul, ← Polynomial.map_add, ← hdiv_eq]
      have hdvd_rem : g.map (algebraMap F L) ∣ (P % g).map (algebraMap F L) := by
        have h1 : (P % g).map (algebraMap F L) =
            P.map (algebraMap F L) - g.map (algebraMap F L) * (P / g).map (algebraMap F L) := by
          rw [hmap_eq]; ring
        rw [h1]
        exact dvd_sub hdvd (dvd_mul_right _ _)
      have hrem_ne : (P % g).map (algebraMap F L) ≠ 0 := fun h0 ↦
        hne (Polynomial.map_injective _ (algebraMap F L).injective (by simpa using h0))
      have hle : (g.map (algebraMap F L)).degree ≤ ((P % g).map (algebraMap F L)).degree :=
        Polynomial.degree_le_of_dvd hdvd_rem hrem_ne
      rw [Polynomial.degree_map_eq_of_injective (algebraMap F L).injective,
        Polynomial.degree_map_eq_of_injective (algebraMap F L).injective] at hle
      exact not_le_of_gt (Polynomial.degree_mod_lt P hg) hle
    have hdiv := EuclideanDomain.div_add_mod P g
    rw [hmod, add_zero] at hdiv
    exact ⟨P / g, hdiv.symm⟩

private lemma eval_powPart_eq_zero_of_M_QT2 {F L : Type*} [Field F] [PerfectField F] [CharP F 2]
    [Field L] [Algebra F L] {r M : F[X]} (hM : M.Monic) (hcop : IsCoprime r M) {γ : L}
    (hMγ : M.eval₂ (algebraMap F L) γ = 0)
    (hQγ : (M * Polynomial.derivative r + Polynomial.derivative M * r).eval₂ (algebraMap F L) γ = 0) :
    (powPart M).eval₂ (algebraMap F L) γ = 0 := by
  have hrγ : r.eval₂ (algebraMap F L) γ ≠ 0 := by
    obtain ⟨a, b, hab⟩ := hcop
    have hev := congrArg (Polynomial.eval₂ (algebraMap F L) γ) hab
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_one, hMγ,
      mul_zero, add_zero] at hev
    intro hr0
    rw [hr0, mul_zero] at hev
    exact zero_ne_one hev
  have hMdγ : (Polynomial.derivative M).eval₂ (algebraMap F L) γ = 0 := by
    have hQev : (M * Polynomial.derivative r + Polynomial.derivative M * r).eval₂ (algebraMap F L) γ =
        M.eval₂ (algebraMap F L) γ * (Polynomial.derivative r).eval₂ (algebraMap F L) γ +
          (Polynomial.derivative M).eval₂ (algebraMap F L) γ * r.eval₂ (algebraMap F L) γ := by simp
    rw [hQγ, hMγ, zero_mul, zero_add] at hQev
    exact (mul_eq_zero.mp hQev.symm).resolve_right hrγ
  by_contra hpow_ne
  have hMfact : M = sqfPart M * powPart M := (sqfPart_mul_powPart hM).symm
  have hsqf0 : (sqfPart M).eval₂ (algebraMap F L) γ = 0 := by
    have hm := congrArg (Polynomial.eval₂ (algebraMap F L) γ) hMfact
    rw [hMγ, Polynomial.eval₂_mul] at hm
    exact (mul_eq_zero.mp hm.symm).resolve_right hpow_ne
  have hsqf_sep : (sqfPart M).Separable :=
    PerfectField.separable_iff_squarefree.mpr (sqfPart_squarefree M)
  have hsqfd_ne : (Polynomial.derivative (sqfPart M)).eval₂ (algebraMap F L) γ ≠ 0 := by
    obtain ⟨a, b, hab⟩ := hsqf_sep
    have hev := congrArg (Polynomial.eval₂ (algebraMap F L) γ) hab
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_one, hsqf0,
      mul_zero, zero_add] at hev
    intro h0
    rw [h0, mul_zero] at hev
    exact zero_ne_one hev
  have hMd_eq : (Polynomial.derivative M).eval₂ (algebraMap F L) γ =
      (Polynomial.derivative (sqfPart M)).eval₂ (algebraMap F L) γ *
        (powPart M).eval₂ (algebraMap F L) γ := by
    conv_lhs => rw [hMfact]
    simp [Polynomial.derivative_mul, hsqf0]
  rw [hMdγ] at hMd_eq
  exact mul_ne_zero hsqfd_ne hpow_ne hMd_eq.symm

/-- Coprimality with a multiset product. -/
private lemma isCoprime_multiset_prod_right {R : Type*} [CommRing R] {a : R} {s : Multiset R}
    (h : ∀ b ∈ s, IsCoprime a b) : IsCoprime a s.prod := by
  induction s using Multiset.induction_on with
  | empty => exact isCoprime_one_right
  | cons b s ih =>
    rw [Multiset.prod_cons]
    exact (h b (Multiset.mem_cons_self b s)).mul_right
      (ih fun c hc ↦ h c (Multiset.mem_cons_of_mem hc))

/-- Abstract algebraic properties of a factorization `Q_sqf = Q_good * g`, `Q_bad = Q_pow * g`. -/
private lemma Q_good_bad_factor_aux {F : Type*} [Field F]
    {Q_u_mon Q_sqf Q_pow g Q_good Q_bad : F[X]}
    (hQum : Q_sqf * Q_pow = Q_u_mon)
    (hQsqf_mon : Q_sqf.Monic) (hQpow_mon : Q_pow.Monic) (hg_mon : g.Monic)
    (hQsqf_sqf : Squarefree Q_sqf) (hcop_sp : IsCoprime Q_sqf Q_pow)
    (hQsqf_eq : Q_good * g = Q_sqf) (hQbad_eq : Q_bad = Q_pow * g) :
    Q_good * Q_bad = Q_u_mon ∧ Q_good.Monic ∧ Q_bad.Monic ∧ Squarefree Q_good ∧
      IsCoprime Q_good g ∧ IsCoprime Q_good Q_bad := by
  have hQgood_mon : Q_good.Monic := hg_mon.of_mul_monic_right (hQsqf_eq.symm ▸ hQsqf_mon)
  have hQbad_mon : Q_bad.Monic := hQbad_eq ▸ hQpow_mon.mul hg_mon
  have hQgood_bad : Q_good * Q_bad = Q_u_mon := by
    calc Q_good * Q_bad = (Q_good * g) * Q_pow := by rw [hQbad_eq]; ring
      _ = Q_sqf * Q_pow := by rw [hQsqf_eq]
      _ = Q_u_mon := hQum
  have hQgood_sqf : Squarefree Q_good := fun d hd ↦
    hQsqf_sqf d (hd.trans (hQsqf_eq ▸ dvd_mul_right Q_good g))
  have hcop_good_g : IsCoprime Q_good g := by
    classical
    by_contra hnot
    set d := EuclideanDomain.gcd Q_good g
    have hd_not_unit : ¬ IsUnit d := by
      intro hu
      obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp hu
      have hab := EuclideanDomain.gcd_eq_gcd_ab Q_good g
      apply hnot
      refine ⟨EuclideanDomain.gcdA Q_good g * u, EuclideanDomain.gcdB Q_good g * u, ?_⟩
      linear_combination u * hab.symm + hu
    have hd2 : d * d ∣ Q_sqf := by
      rw [← hQsqf_eq]
      exact mul_dvd_mul (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _)
    exact hd_not_unit (hQsqf_sqf d hd2)
  have hcop_good_pow : IsCoprime Q_good Q_pow := by
    rw [← hQsqf_eq] at hcop_sp
    exact hcop_sp.of_mul_left_left
  have hcop_good_bad : IsCoprime Q_good Q_bad := by
    rw [hQbad_eq]
    exact hcop_good_pow.mul_right hcop_good_g
  exact ⟨hQgood_bad, hQgood_mon, hQbad_mon, hQgood_sqf, hcop_good_g, hcop_good_bad⟩

/-- Abstract coprimality & prime-power divisibility for `(Q_good, Q_bad)`. -/
private lemma Q_good_bad_coprime_aux {F : Type*} [Field F] [PerfectField F] [CharP F 2]
    {r M Q_u Q_u_mon Q_sqf Q_pow M_pow_u g Q_good Q_bad : F[X]}
    (hM : M.Monic) (hcop : IsCoprime r M)
    (hQu_def : Q_u = evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r))
    (hQu : Q_u ≠ 0)
    (hQum_def : Q_u_mon = C Q_u.leadingCoeff⁻¹ * Q_u)
    (hMpowu_def : M_pow_u = evenPart ((powPart M) ^ 2))
    (hQgood_bad : Q_good * Q_bad = Q_u_mon)
    (hQsqf_eq : Q_good * g = Q_sqf)
    (hQbad_eq : Q_bad = Q_pow * g)
    (hQum_sp : Q_sqf * Q_pow = Q_u_mon)
    (hcop_good_g : IsCoprime Q_good g)
    (hg_zero : ∀ β : AlgebraicClosure F,
      Q_sqf.eval₂ (algebraMap F (AlgebraicClosure F)) β = 0 →
      M_pow_u.eval₂ (algebraMap F (AlgebraicClosure F)) β = 0 →
      g.eval₂ (algebraMap F (AlgebraicClosure F)) β = 0) :
    IsCoprime (Q_good.comp (X ^ 2)) M ∧
      IsCoprime (sqfPart M) (Q_bad.comp (X ^ 2)) ∧
      (∀ P ∈ primes F, P ∣ powPart M → P ^ 2 ∣ Q_bad.comp (X ^ 2)) := by
  classical
  have hcQ : Q_u.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQu
  let L := AlgebraicClosure F
  let ι : F →+* L := algebraMap F L
  have : CharP L 2 := charP_two_of_algebra' F
  have hQT2_eq : M * Polynomial.derivative r + Polynomial.derivative M * r = Q_u.comp (X ^ 2) := by
    rw [hQu_def]; exact Q_T2_eq_evenPart_comp_X_sq r M
  have hQu_of_Qum : ∀ β : L, Q_u_mon.eval₂ ι β = 0 → Q_u.eval₂ ι β = 0 := by
    intro β h1
    rw [hQum_def, Polynomial.eval₂_mul, Polynomial.eval₂_C] at h1
    exact (mul_eq_zero.mp h1).resolve_left ((map_ne_zero ι).mpr (inv_ne_zero hcQ))
  have hMpowu_of_Mpow : ∀ γ : L, (powPart M).eval₂ ι γ = 0 → M_pow_u.eval₂ ι (γ ^ 2) = 0 := by
    intro γ h0
    have hsq := sq_eq_evenPart_comp_X_sq (powPart M)
    have hev := congrArg (Polynomial.eval₂ ι γ) hsq
    simp only [Polynomial.eval₂_pow, h0, zero_pow (by decide : 2 ≠ 0),
      Polynomial.eval₂_comp, Polynomial.eval₂_X] at hev
    rw [hMpowu_def]
    exact hev.symm
  -- (1) `IsCoprime (Q_good.comp (X ^ 2)) M`.
  have hcop_good_M : IsCoprime (Q_good.comp (X ^ 2)) M := by
    rw [isCoprime_iff_map (L := L)]
    have hM_splits : M.map ι = ((M.map ι).roots.map (fun γ ↦ X - C γ)).prod :=
      (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hM.map ι)
        (Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits _)).symm).symm
    rw [hM_splits]
    refine isCoprime_multiset_prod_right fun q hq ↦ ?_
    obtain ⟨γ, hγ_mem, rfl⟩ := Multiset.mem_map.mp hq
    rw [isCoprime_X_sub_C_iff_eval_ne_zero]
    intro hQg_eval
    have hMγ : M.eval₂ ι γ = 0 := by
      rw [← Polynomial.eval_map]; exact (Polynomial.mem_roots (hM.map ι).ne_zero).mp hγ_mem
    have hQg_sq : Q_good.eval₂ ι (γ ^ 2) = 0 := by
      simpa [Polynomial.eval_map, Polynomial.eval₂_comp] using hQg_eval
    have hQsqf_sq : Q_sqf.eval₂ ι (γ ^ 2) = 0 := by
      rw [← hQsqf_eq, Polynomial.eval₂_mul, hQg_sq, zero_mul]
    have hQu_sq : Q_u.eval₂ ι (γ ^ 2) = 0 :=
      hQu_of_Qum _ (by rw [← hQgood_bad, Polynomial.eval₂_mul, hQg_sq, zero_mul])
    have hQT2γ : (M * Polynomial.derivative r + Polynomial.derivative M * r).eval₂ ι γ = 0 := by
      rw [hQT2_eq, Polynomial.eval₂_comp]; simpa using hQu_sq
    have hMpowγ : (powPart M).eval₂ ι γ = 0 := eval_powPart_eq_zero_of_M_QT2 hM hcop hMγ hQT2γ
    obtain ⟨a, b, hab⟩ := hcop_good_g
    have hg0 : g.eval₂ ι (γ ^ 2) = 0 := hg_zero (γ ^ 2) hQsqf_sq (hMpowu_of_Mpow γ hMpowγ)
    have hev := congrArg (Polynomial.eval₂ ι (γ ^ 2)) hab
    simp [hQg_sq, hg0] at hev
  -- (2) `IsCoprime (sqfPart M) (Q_bad.comp (X ^ 2))`.
  have hcop_sqfM_bad : IsCoprime (sqfPart M) (Q_bad.comp (X ^ 2)) := by
    rw [isCoprime_iff_map (L := L)]
    have hsplit_sqf := monic_squarefree_splits_finset (L := L) (sqfPart_monic M) (sqfPart_squarefree M)
    rw [hsplit_sqf.1, isCoprime_comm, IsCoprime.prod_right_iff]
    intro γ hγ
    rw [isCoprime_X_sub_C_iff_eval_ne_zero]
    intro hQb_eval
    have hsqfγ : (sqfPart M).eval₂ ι γ = 0 := by
      rw [← Polynomial.eval_map, hsplit_sqf.1, Polynomial.eval_prod]
      exact Finset.prod_eq_zero hγ (by simp)
    have hMγ : M.eval₂ ι γ = 0 := by
      rw [← sqfPart_mul_powPart hM, Polynomial.eval₂_mul, hsqfγ, zero_mul]
    have hQb_sq : Q_bad.eval₂ ι (γ ^ 2) = 0 := by
      simpa [Polynomial.eval_map, Polynomial.eval₂_comp] using hQb_eval
    have hQu_sq : Q_u.eval₂ ι (γ ^ 2) = 0 :=
      hQu_of_Qum _ (by rw [← hQgood_bad, Polynomial.eval₂_mul, hQb_sq, mul_zero])
    have hQT2γ : (M * Polynomial.derivative r + Polynomial.derivative M * r).eval₂ ι γ = 0 := by
      rw [hQT2_eq, Polynomial.eval₂_comp]; simpa using hQu_sq
    have hMpowγ : (powPart M).eval₂ ι γ = 0 := eval_powPart_eq_zero_of_M_QT2 hM hcop hMγ hQT2γ
    obtain ⟨a, b, hab⟩ := isCoprime_sqfPart_powPart M
    have hev := congrArg (Polynomial.eval₂ ι γ) hab
    simp [hsqfγ, hMpowγ] at hev
  -- (3) For every `P ∈ primes F` with `P ∣ powPart M`, `P ^ 2 ∣ Q_bad.comp (X ^ 2)`.
  have hP2_dvd : ∀ P ∈ primes F, P ∣ powPart M → P ^ 2 ∣ Q_bad.comp (X ^ 2) := by
    intro P hP hPM
    apply dvd_of_map_dvd' (L := L)
    have hsplitP := monic_squarefree_splits_finset (L := L) hP.1 hP.2.squarefree
    rw [Polynomial.map_pow, hsplitP.1, ← Finset.prod_pow]
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro γ₁ _ γ₂ _ hne
      exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne))).pow_left.pow_right
    · intro γ hγ
      have hPγ : P.eval₂ ι γ = 0 := by
        rw [← Polynomial.eval_map, hsplitP.1, Polynomial.eval_prod]
        exact Finset.prod_eq_zero hγ (by simp)
      have hP2_dvd_M : P ^ 2 ∣ M :=
        ((powPart_isPowerful M).2 P hP hPM).trans ⟨sqfPart M, by rw [mul_comm, sqfPart_mul_powPart hM]⟩
      have hMγ : M.eval₂ ι γ = 0 := by
        obtain ⟨q, hq⟩ := hP2_dvd_M
        rw [hq, Polynomial.eval₂_mul, Polynomial.eval₂_pow, hPγ]
        simp
      have hMdγ : (Polynomial.derivative M).eval₂ ι γ = 0 := by
        obtain ⟨q, hq⟩ := hP2_dvd_M
        have hC2 : (C (2 : F) : F[X]) = 0 := by rw [CharTwo.two_eq_zero, map_zero]
        rw [hq, Polynomial.derivative_mul, Polynomial.derivative_pow]
        simp [Polynomial.eval₂_pow, hPγ, hC2]
      have hQT2γ : (M * Polynomial.derivative r + Polynomial.derivative M * r).eval₂ ι γ = 0 := by
        simp [hMγ, hMdγ]
      have hQu_sq : Q_u.eval₂ ι (γ ^ 2) = 0 := by
        rw [hQT2_eq, Polynomial.eval₂_comp] at hQT2γ
        simpa using hQT2γ
      have hQum_sq : Q_u_mon.eval₂ ι (γ ^ 2) = 0 := by rw [hQum_def]; simp [hQu_sq]
      have hMpowγ : (powPart M).eval₂ ι γ = 0 := by obtain ⟨q, hq⟩ := hPM; rw [hq]; simp [hPγ]
      have hQbad_sq : Q_bad.eval₂ ι (γ ^ 2) = 0 := by
        rw [← hQum_sp, Polynomial.eval₂_mul] at hQum_sq
        rcases mul_eq_zero.mp hQum_sq with hsqf0 | hpow0
        · rw [hQbad_eq, Polynomial.eval₂_mul,
            hg_zero (γ ^ 2) hsqf0 (hMpowu_of_Mpow γ hMpowγ), mul_zero]
        · rw [hQbad_eq, Polynomial.eval₂_mul, hpow0, zero_mul]
      obtain ⟨q, hq⟩ := (Polynomial.dvd_iff_isRoot (p := Q_bad.map ι) (a := γ ^ 2)).mpr
        (by rw [Polynomial.IsRoot, Polynomial.eval_map]; exact hQbad_sq)
      refine ⟨q.comp (X ^ 2), ?_⟩
      rw [Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X, hq, Polynomial.mul_comp,
        Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, CharTwo.sub_eq_add,
        CharTwo.sub_eq_add, CharTwo.add_sq, map_pow]
  exact ⟨hcop_good_M, hcop_sqfM_bad, hP2_dvd⟩

open Classical in
/-- Structural properties of the `(Q_good, Q_bad)` splitting of `Q_u = evenPart Q_T2`
over a perfect field of characteristic 2, including **`isCoprime_Q_good_M`**! -/
theorem isCoprime_Q_good_M_props {F : Type*} [Field F] [PerfectField F] [CharP F 2]
    {r M : F[X]} (hM : M.Monic) (hcop : IsCoprime r M)
    (hQu : evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r) ≠ 0) :
    let Q_T2 := M * Polynomial.derivative r + Polynomial.derivative M * r
    let Q_u := evenPart Q_T2
    let Q_u_mon := C Q_u.leadingCoeff⁻¹ * Q_u
    let M_pow_T := powPart M
    let M_pow_u := evenPart (M_pow_T ^ 2)
    let Q_sqf := sqfPart Q_u_mon
    let Q_pow := powPart Q_u_mon
    let g := normalize (EuclideanDomain.gcd Q_sqf M_pow_u)
    let Q_bad := Q_pow * g
    let Q_good := Q_sqf / g
    Q_good * Q_bad = Q_u_mon ∧
      Q_good.Monic ∧ Q_bad.Monic ∧ Squarefree Q_good ∧
      IsCoprime Q_good Q_bad ∧
      IsCoprime (Q_good.comp (X ^ 2)) M ∧
      IsCoprime (sqfPart M) (Q_bad.comp (X ^ 2)) ∧
      (∀ P ∈ primes F, P ∣ M_pow_T → P ^ 2 ∣ Q_bad.comp (X ^ 2)) := by
  intro Q_T2 Q_u Q_u_mon M_pow_T M_pow_u Q_sqf Q_pow g Q_bad Q_good
  have hQum_mon : Q_u_mon.Monic := by
    rw [show Q_u_mon = C Q_u.leadingCoeff⁻¹ * Q_u from rfl, mul_comm]
    exact Polynomial.monic_mul_leadingCoeff_inv hQu
  have hgcd_ne : EuclideanDomain.gcd Q_sqf M_pow_u ≠ 0 := fun h0 ↦
    (sqfPart_monic Q_u_mon).ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
  have hg_mon : g.Monic := Polynomial.monic_normalize hgcd_ne
  have hg_dvd : g ∣ Q_sqf := (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_left _ _)
  have hQsqf_eq : Q_good * g = Q_sqf := by
    rw [mul_comm]; exact EuclideanDomain.mul_div_cancel' hg_mon.ne_zero hg_dvd
  have hfac := Q_good_bad_factor_aux (sqfPart_mul_powPart hQum_mon) (sqfPart_monic Q_u_mon)
    (powPart_monic Q_u_mon) hg_mon (sqfPart_squarefree Q_u_mon)
    (isCoprime_sqfPart_powPart Q_u_mon) hQsqf_eq rfl
  have hg_zero : ∀ β : AlgebraicClosure F,
      Q_sqf.eval₂ (algebraMap F (AlgebraicClosure F)) β = 0 →
      M_pow_u.eval₂ (algebraMap F (AlgebraicClosure F)) β = 0 →
      g.eval₂ (algebraMap F (AlgebraicClosure F)) β = 0 := by
    intro β h1 h2
    obtain ⟨u, hu⟩ := (normalize_associated (EuclideanDomain.gcd Q_sqf M_pow_u)).symm
    have hab := EuclideanDomain.gcd_eq_gcd_ab Q_sqf M_pow_u
    have hg_eq : g = (Q_sqf * EuclideanDomain.gcdA Q_sqf M_pow_u +
        M_pow_u * EuclideanDomain.gcdB Q_sqf M_pow_u) * (u : F[X]) := by
      rw [← hab]
      exact hu.symm
    rw [hg_eq]; simp [h1, h2]
  have hcop3 := Q_good_bad_coprime_aux hM hcop rfl hQu rfl rfl hfac.1 hQsqf_eq rfl
    (sqfPart_mul_powPart hQum_mon) hfac.2.2.2.2.1 hg_zero
  exact ⟨hfac.1, hfac.2.1, hfac.2.2.1, hfac.2.2.2.1, hfac.2.2.2.2.2,
    hcop3.1, hcop3.2.1, hcop3.2.2⟩

open Classical in
/-- **`isCoprime_Q_good_M`**: `Q_good(X^2)` is coprime to `M`. -/
theorem isCoprime_Q_good_M {F : Type*} [Field F] [PerfectField F] [CharP F 2]
    {r M : F[X]} (hM : M.Monic) (hcop : IsCoprime r M)
    (hQu : evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r) ≠ 0) :
    let Q_T2 := M * Polynomial.derivative r + Polynomial.derivative M * r
    let Q_u := evenPart Q_T2
    let Q_u_mon := C Q_u.leadingCoeff⁻¹ * Q_u
    let M_pow_u := evenPart ((powPart M) ^ 2)
    let Q_sqf := sqfPart Q_u_mon
    let g := normalize (EuclideanDomain.gcd Q_sqf M_pow_u)
    IsCoprime ((Q_sqf / g).comp (X ^ 2)) M :=
  (isCoprime_Q_good_M_props hM hcop hQu).2.2.2.2.2.1

/-- Universal Hasse-derivative divisibility: `P ^ (m - j) ∣ hasseDeriv j (P ^ m)`. -/
lemma pow_sub_dvd_hasseDeriv_pow {R : Type*} [CommRing R] (P : R[X]) :
    ∀ m j : ℕ, P ^ (m - j) ∣ Polynomial.hasseDeriv j (P ^ m) := by
  intro m
  induction m with
  | zero =>
    intro j
    simp
  | succ m ih =>
    intro j
    rw [pow_succ', Polynomial.hasseDeriv_mul]
    refine Finset.dvd_sum fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    rcases p with ⟨a, b⟩
    dsimp only at hp ⊢
    rcases a with _ | a
    · simp only [Polynomial.hasseDeriv_zero, LinearMap.id_apply]
      have hsub : m + 1 - j ≤ 1 + (m - b) := by omega
      have h1 : P ^ (1 + (m - b)) ∣ P * Polynomial.hasseDeriv b (P ^ m) := by
        rw [pow_add, pow_one]
        exact mul_dvd_mul_left P (ih b)
      exact (pow_dvd_pow P hsub).trans h1
    · have hsub : m + 1 - j ≤ m - b := by omega
      exact ((pow_dvd_pow P hsub).trans (ih b)).trans (dvd_mul_left _ _)

/-- If `P ^ m ∣ G`, then `P ^ (m - j) ∣ hasseDeriv j G`. -/
lemma pow_sub_dvd_hasseDeriv_of_pow_dvd {R : Type*} [CommRing R] {P G : R[X]} {m : ℕ}
    (h : P ^ m ∣ G) (j : ℕ) : P ^ (m - j) ∣ Polynomial.hasseDeriv j G := by
  obtain ⟨H, rfl⟩ := h
  rw [Polynomial.hasseDeriv_mul]
  refine Finset.dvd_sum fun p hp ↦ ?_
  rw [Finset.mem_antidiagonal] at hp
  have hle : m - j ≤ m - p.1 := by omega
  exact ((pow_dvd_pow P hle).trans (pow_sub_dvd_hasseDeriv_pow P m p.1)).trans (dvd_mul_right _ _)

/-- Exact Hasse-derivative identities for `f * M ^ 3` in characteristic 2. -/
lemma hasseDeriv_one_mul_cube {F : Type*} [Field F] [CharP F 2] (f M : F[X]) :
    Polynomial.hasseDeriv 1 (f * M ^ 3) =
      M ^ 2 * (M * Polynomial.derivative f + Polynomial.derivative M * f) := by
  have hC3 : (C (3 : F) : F[X]) = 1 := by
    have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
    have h3F : (3 : F) = 1 := by linear_combination h2
    rw [h3F, map_one]
  rw [Polynomial.hasseDeriv_one, Polynomial.derivative_mul, Polynomial.derivative_pow]
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, hC3, one_mul]
  ring

lemma hasseDeriv_two_mul_cube {F : Type*} [Field F] [CharP F 2] (f M : F[X]) :
    Polynomial.hasseDeriv 2 (f * M ^ 3) =
      M ^ 2 * W2 f M + M * Polynomial.derivative M *
        (M * Polynomial.derivative f + Polynomial.derivative M * f) := by
  have h2P : (2 : F[X]) = 0 := CharTwo.two_eq_zero
  have hC2 : (C (2 : F) : F[X]) = 0 := by rw [CharTwo.two_eq_zero, map_zero]
  have hC3 : (C (3 : F) : F[X]) = 1 := by
    have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
    have h3F : (3 : F) = 1 := by linear_combination h2
    rw [h3F, map_one]
  have hM2_1 : Polynomial.hasseDeriv 1 (M ^ 2) = 0 := by
    rw [Polynomial.hasseDeriv_one, Polynomial.derivative_pow]
    simp [hC2]
  have hM2_2 : Polynomial.hasseDeriv 2 (M ^ 2) = (Polynomial.derivative M) ^ 2 := by
    rw [sq, hasseDeriv_mul_two, Polynomial.hasseDeriv_one]
    linear_combination (M * Polynomial.hasseDeriv 2 M) * h2P
  have hM3_1 : Polynomial.hasseDeriv 1 (M ^ 3) = M ^ 2 * Polynomial.derivative M := by
    rw [Polynomial.hasseDeriv_one, Polynomial.derivative_pow]
    simp [hC3]
  have hM3_2 : Polynomial.hasseDeriv 2 (M ^ 3) =
      M * (Polynomial.derivative M) ^ 2 + M ^ 2 * Polynomial.hasseDeriv 2 M := by
    rw [show M ^ 3 = M * M ^ 2 by ring, hasseDeriv_mul_two, hM2_1, hM2_2, mul_zero, add_zero]
    ring
  rw [hasseDeriv_mul_two, hM3_1, hM3_2, Polynomial.hasseDeriv_one, W2]
  ring

lemma hasseDeriv_three_mul_cube {F : Type*} [Field F] [CharP F 2] (f M : F[X]) :
    let Q := M * Polynomial.derivative f + Polynomial.derivative M * f
    Polynomial.hasseDeriv 3 (f * M ^ 3) =
      M ^ 2 * Polynomial.hasseDeriv 2 Q + (Polynomial.derivative M) ^ 2 * Q := by
  have h2P : (2 : F[X]) = 0 := CharTwo.two_eq_zero
  have hC2 : (C (2 : F) : F[X]) = 0 := by rw [CharTwo.two_eq_zero, map_zero]
  have hcomp : Polynomial.hasseDeriv 2 (Polynomial.hasseDeriv 1 (f * M ^ 3)) =
      Polynomial.hasseDeriv 3 (f * M ^ 3) := by
    rw [hasseDeriv_comp_apply 2 1]
    have h3 : ((Nat.choose 3 2 : ℕ) : F) = 1 := by
      rw [show Nat.choose 3 2 = 3 by decide]
      have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
      change ((2 + 1 : ℕ) : F) = 1
      rw [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, h2, zero_add]
    rw [h3, map_one, one_mul]
  have hM2_1 : Polynomial.hasseDeriv 1 (M ^ 2) = 0 := by
    rw [Polynomial.hasseDeriv_one, Polynomial.derivative_pow]
    simp [hC2]
  have hM2_2 : Polynomial.hasseDeriv 2 (M ^ 2) = (Polynomial.derivative M) ^ 2 := by
    rw [sq, hasseDeriv_mul_two, Polynomial.hasseDeriv_one]
    linear_combination (M * Polynomial.hasseDeriv 2 M) * h2P
  rw [← hcomp, hasseDeriv_one_mul_cube, hasseDeriv_mul_two, hM2_1, hM2_2, zero_mul, add_zero]

/-- For `k = 1, 2, 3`, `hasseDeriv k ((r + M * fourPowComp w) * M ^ 3) = hasseDeriv k (r * M ^ 3)`. -/
lemma hasseDeriv_mul_cube_add_fourPowComp {F : Type*} [Field F] [CharP F 2]
    (r M w : F[X]) {k : ℕ} (hk : k = 1 ∨ k = 2 ∨ k = 3) :
    Polynomial.hasseDeriv k ((r + M * fourPowComp w) * M ^ 3) =
      Polynomial.hasseDeriv k (r * M ^ 3) := by
  have heq : (r + M * fourPowComp w) * M ^ 3 = r * M ^ 3 + M ^ 4 * fourPowComp w := by ring
  rw [heq, map_add]
  have hzero : Polynomial.hasseDeriv k (M ^ 4 * fourPowComp w) = 0 := by
    rw [Polynomial.hasseDeriv_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    rcases p with ⟨a, b⟩
    dsimp only at hp ⊢
    by_cases ha : a = 0
    · subst ha
      have hb : b = 1 ∨ b = 2 ∨ b = 3 := by omega
      rcases hb with rfl | rfl | rfl
      · rw [hasseDeriv_one_fourPowComp, mul_zero]
      · rw [hasseDeriv_two_fourPowComp, mul_zero]
      · rw [hasseDeriv_three_fourPowComp, mul_zero]
    · have ha' : a = 1 ∨ a = 2 ∨ a = 3 := by omega
      rw [hasseDeriv_pow_four_eq_zero M ha', zero_mul]
  rw [hzero, add_zero]

/-- The characteristic-2 logarithmic power-sum invariant
`hasseP3 P a = e₁³ + e₁ e₂ + e₃` where `e_k = (hasseDeriv k P)(a) / P(a)`.
It is additive under multiplication (`hasseP3 (P * Q) a = hasseP3 P a + hasseP3 Q a`),
vanishes on squares, and equals `∑_r (a + r)⁻³` on a split polynomial. -/
noncomputable def hasseP3 {L : Type*} [Field L] (P : L[X]) (a : L) : L :=
  ((Polynomial.hasseDeriv 1 P).eval a / P.eval a) ^ 3 +
    ((Polynomial.hasseDeriv 1 P).eval a / P.eval a) *
      ((Polynomial.hasseDeriv 2 P).eval a / P.eval a) +
    (Polynomial.hasseDeriv 3 P).eval a / P.eval a

lemma hasseP3_one {L : Type*} [Field L] (a : L) : hasseP3 (1 : L[X]) a = 0 := by
  unfold hasseP3
  have h2 : Polynomial.hasseDeriv 2 (1 : L[X]) = 0 := hasseDeriv_eq_zero_of_natDegree_lt (by simp)
  have h3 : Polynomial.hasseDeriv 3 (1 : L[X]) = 0 := hasseDeriv_eq_zero_of_natDegree_lt (by simp)
  simp [Polynomial.hasseDeriv_one, h2, h3]

lemma hasseP3_X_sub_C {L : Type*} [Field L] [CharP L 2] (r a : L) :
    hasseP3 (X - C r) a = (a + r)⁻¹ ^ 3 := by
  unfold hasseP3
  have h1 : Polynomial.hasseDeriv 1 (X - C r : L[X]) = 1 := by
    rw [Polynomial.hasseDeriv_one]; simp
  have h2 : Polynomial.hasseDeriv 2 (X - C r : L[X]) = 0 :=
    hasseDeriv_eq_zero_of_natDegree_lt (by rw [Polynomial.natDegree_X_sub_C]; decide)
  have h3 : Polynomial.hasseDeriv 3 (X - C r : L[X]) = 0 :=
    hasseDeriv_eq_zero_of_natDegree_lt (by rw [Polynomial.natDegree_X_sub_C]; decide)
  rw [h1, h2, h3]
  simp [CharTwo.sub_eq_add]

lemma hasseP3_mul {L : Type*} [Field L] [CharP L 2] {P Q : L[X]} {a : L}
    (hP : P.eval a ≠ 0) (hQ : Q.eval a ≠ 0) :
    hasseP3 (P * Q) a = hasseP3 P a + hasseP3 Q a := by
  have h2L : (2 : L) = 0 := CharTwo.two_eq_zero
  have h1 : Polynomial.hasseDeriv 1 (P * Q) =
      P * Polynomial.hasseDeriv 1 Q + Polynomial.hasseDeriv 1 P * Q := by
    rw [Polynomial.hasseDeriv_one, Polynomial.derivative_mul]; ring
  have h2 := hasseDeriv_mul_two P Q
  have h3 := hasseDeriv_mul_three P Q
  unfold hasseP3
  rw [h1, h2, h3]
  simp only [Polynomial.eval_add, Polynomial.eval_mul]
  set p0 := P.eval a
  set p1 := (Polynomial.hasseDeriv 1 P).eval a
  set p2 := (Polynomial.hasseDeriv 2 P).eval a
  set p3 := (Polynomial.hasseDeriv 3 P).eval a
  set q0 := Q.eval a
  set q1 := (Polynomial.hasseDeriv 1 Q).eval a
  set q2 := (Polynomial.hasseDeriv 2 Q).eval a
  set q3 := (Polynomial.hasseDeriv 3 Q).eval a
  field_simp [hP, hQ]
  linear_combination
    (2 * p0 * p1 ^ 2 * q0 ^ 2 * q1 + 2 * p0 ^ 2 * p1 * q0 * q1 ^ 2 +
      p0 ^ 2 * p1 * q0 ^ 2 * q2 + p0 ^ 2 * p2 * q0 ^ 2 * q1) * h2L

lemma hasseP3_sq {L : Type*} [Field L] [CharP L 2] {P : L[X]} {a : L} (hP : P.eval a ≠ 0) :
    hasseP3 (P ^ 2) a = 0 := by
  rw [sq, hasseP3_mul hP hP, CharTwo.add_self_eq_zero]

lemma hasseP3_cube {L : Type*} [Field L] [CharP L 2] {P : L[X]} {a : L} (hP : P.eval a ≠ 0) :
    hasseP3 (P ^ 3) a = hasseP3 P a := by
  have hP2 : (P ^ 2).eval a ≠ 0 := by simpa [Polynomial.eval_pow] using pow_ne_zero 2 hP
  rw [show P ^ 3 = P * P ^ 2 by ring, hasseP3_mul hP hP2, hasseP3_sq hP, add_zero]

lemma hasseP3_prod_X_sub_C {ι L : Type*} [Field L] [CharP L 2] (s : Finset ι)
    (r : ι → L) {a : L} (hne : ∀ i ∈ s, a ≠ r i) :
    hasseP3 (∏ i ∈ s, (X - C (r i))) a = ∑ i ∈ s, (a + r i)⁻¹ ^ 3 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hasseP3_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    have h1 : (X - C (r i)).eval a ≠ 0 := by
      simp [sub_ne_zero.mpr (hne i (Finset.mem_insert_self i s))]
    have h2 : (∏ j ∈ s, (X - C (r j))).eval a ≠ 0 := by
      rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
      intro j hj
      simp [sub_ne_zero.mpr (hne j (Finset.mem_insert_of_mem hj))]
    rw [hasseP3_mul h1 h2, hasseP3_X_sub_C, ih (fun j hj ↦ hne j (Finset.mem_insert_of_mem hj))]

lemma hasseP3_eq_of_X_sub_C_pow_four_dvd {L : Type*} [Field L] {P Q : L[X]} {a : L}
    (hdvd : (X - C a) ^ 4 ∣ P - Q) :
    P.eval a = Q.eval a ∧ hasseP3 P a = hasseP3 Q a := by
  have hX4 : X ^ 4 ∣ Polynomial.taylor a P - Polynomial.taylor a Q := by
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨Polynomial.taylor a q, ?_⟩
    have ht := congrArg (Polynomial.taylor a) hq
    rw [map_sub, Polynomial.taylor_mul, taylor_pow, taylor_X_sub_C] at ht
    exact ht
  have hk : ∀ k < 4, (Polynomial.hasseDeriv k P).eval a = (Polynomial.hasseDeriv k Q).eval a := by
    intro k hk
    obtain ⟨q, hq⟩ := hX4
    have h0 : (Polynomial.taylor a P - Polynomial.taylor a Q).coeff k = 0 := by
      rw [hq, Polynomial.coeff_X_pow_mul']
      simp [show ¬ 4 ≤ k by omega]
    rw [Polynomial.coeff_sub, Polynomial.taylor_coeff, Polynomial.taylor_coeff, sub_eq_zero] at h0
    exact h0
  have h0 : P.eval a = Q.eval a := by
    simpa [Polynomial.hasseDeriv_zero] using hk 0 (by decide)
  refine ⟨h0, ?_⟩
  unfold hasseP3
  rw [h0, hk 1 (by decide), hk 2 (by decide), hk 3 (by decide)]

/-- For `Ft = (X - C α) * H` with `H(α) ≠ 0`,
`(X^3 * (N₂^3 + N₁ N₂ N₃ + N₁^2 N₄))(α) / N₁(α)^3 = α^3 * hasseP3 H α`. -/
lemma eval_N_div_N1_cube_at_simple_root {L : Type*} [Field L] {H : L[X]} {α : L}
    (hH : H.eval α ≠ 0) :
    let Ft := (X - C α) * H
    let N1 := Polynomial.hasseDeriv 1 Ft
    let N2 := Polynomial.hasseDeriv 2 Ft
    let N3 := Polynomial.hasseDeriv 3 Ft
    let N4 := Polynomial.hasseDeriv 4 Ft
    (X ^ 3 * (N2 ^ 3 + N1 * N2 * N3 + N1 ^ 2 * N4)).eval α / (N1.eval α) ^ 3 =
      α ^ 3 * hasseP3 H α := by
  set Ft := (X - C α) * H
  have hsucc : ∀ k : ℕ, (Polynomial.hasseDeriv (k + 1) Ft).eval α = (Polynomial.hasseDeriv k H).eval α := by
    intro k
    rw [← Polynomial.taylor_coeff, show Ft = (X - C α) * H from rfl, Polynomial.taylor_mul,
      taylor_X_sub_C, Polynomial.coeff_X_mul, Polynomial.taylor_coeff]
  have h1 : (Polynomial.hasseDeriv 1 Ft).eval α = H.eval α := by
    simpa [Polynomial.hasseDeriv_zero] using hsucc 0
  have h2 : (Polynomial.hasseDeriv 2 Ft).eval α = (Polynomial.hasseDeriv 1 H).eval α := hsucc 1
  have h3 : (Polynomial.hasseDeriv 3 Ft).eval α = (Polynomial.hasseDeriv 2 H).eval α := hsucc 2
  have h4 : (Polynomial.hasseDeriv 4 Ft).eval α = (Polynomial.hasseDeriv 3 H).eval α := hsucc 3
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    h1, h2, h3, h4, hasseP3]
  field_simp [hH]

private lemma coeff_mul_4 {L : Type*} [Semiring L] (p q : L[X]) :
    (p * q).coeff 4 =
      p.coeff 0 * q.coeff 4 + p.coeff 1 * q.coeff 3 + p.coeff 2 * q.coeff 2 +
        p.coeff 3 * q.coeff 1 + p.coeff 4 * q.coeff 0 := by
  simp [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ, add_assoc]

private lemma coeff_mul_5 {L : Type*} [Semiring L] (p q : L[X]) :
    (p * q).coeff 5 =
      p.coeff 0 * q.coeff 5 + p.coeff 1 * q.coeff 4 + p.coeff 2 * q.coeff 3 +
        p.coeff 3 * q.coeff 2 + p.coeff 4 * q.coeff 1 + p.coeff 5 * q.coeff 0 := by
  simp [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ, add_assoc]

private lemma coeff_mul_6 {L : Type*} [Semiring L] (p q : L[X]) :
    (p * q).coeff 6 =
      p.coeff 0 * q.coeff 6 + p.coeff 1 * q.coeff 5 + p.coeff 2 * q.coeff 4 +
        p.coeff 3 * q.coeff 3 + p.coeff 4 * q.coeff 2 + p.coeff 5 * q.coeff 1 +
        p.coeff 6 * q.coeff 0 := by
  simp [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ, add_assoc]

/-- **Exact Local Pole-Order-7 Taylor Law at a Simple Root `γ` of `M` in Char 2**:
For `F̃ = (X - C γ)^3 * H` (`H(γ) ≠ 0`) and `N₁ = (X - C γ)^2 * K`, if
`(X - C γ)^7 ∣ H * K^2 * U - X^3 * (N₂^3 + N₁ N₂ N₃ + N₁^2 N₄)`, then
`resInfty U ((X - C γ)^7) = γ^3 * hasseP3 H γ + (γ * e₁)^2 + γ * e₁`,
where `e₁ = (hasseDeriv 1 H)(γ) / H(γ)`. -/
theorem resInfty_local_pole_order_7 {L : Type*} [Field L] [CharP L 2]
    {H K U : L[X]} {γ : L} (hH : H.eval γ ≠ 0)
    (hK : Polynomial.hasseDeriv 1 ((X - C γ) ^ 3 * H) = (X - C γ) ^ 2 * K)
    (hU : (X - C γ) ^ 7 ∣
      H * K ^ 2 * U - X ^ 3 *
        (Polynomial.hasseDeriv 2 ((X - C γ) ^ 3 * H) ^ 3 +
          Polynomial.hasseDeriv 1 ((X - C γ) ^ 3 * H) *
            Polynomial.hasseDeriv 2 ((X - C γ) ^ 3 * H) *
            Polynomial.hasseDeriv 3 ((X - C γ) ^ 3 * H) +
          Polynomial.hasseDeriv 1 ((X - C γ) ^ 3 * H) ^ 2 *
            Polynomial.hasseDeriv 4 ((X - C γ) ^ 3 * H))) :
    resInfty U ((X - C γ) ^ 7) =
      γ ^ 3 * hasseP3 H γ +
        ((γ * ((Polynomial.hasseDeriv 1 H).eval γ / H.eval γ)) ^ 2 +
          γ * ((Polynomial.hasseDeriv 1 H).eval γ / H.eval γ)) := by
  have h2L : (2 : L) = 0 := CharTwo.two_eq_zero
  set Ft : L[X] := (X - C γ) ^ 3 * H
  let Ht : L[X] := Polynomial.taylor γ H
  let Kt : L[X] := Polynomial.taylor γ K
  let Ut : L[X] := Polynomial.taylor γ U
  let N1t : L[X] := Polynomial.taylor γ (Polynomial.hasseDeriv 1 Ft)
  let N2t : L[X] := Polynomial.taylor γ (Polynomial.hasseDeriv 2 Ft)
  let N3t : L[X] := Polynomial.taylor γ (Polynomial.hasseDeriv 3 Ft)
  let N4t : L[X] := Polynomial.taylor γ (Polynomial.hasseDeriv 4 Ft)
  let M : L[X] := N2t ^ 3 + N1t * N2t * N3t + N1t ^ 2 * N4t
  let Nt : L[X] := (X + C γ) ^ 3 * M
  have hFt : Polynomial.taylor γ Ft = X ^ 3 * Ht := by
    rw [show Ft = (X - C γ) ^ 3 * H from rfl, Polynomial.taylor_mul, taylor_pow, taylor_X_sub_C]
  have hN1t_eq : N1t = X ^ 2 * Kt := by
    have ht := congrArg (Polynomial.taylor γ) hK
    rw [Polynomial.taylor_mul, taylor_pow, taylor_X_sub_C] at ht
    exact ht
  have hNjt : ∀ j m, (Polynomial.taylor γ (Polynomial.hasseDeriv j Ft)).coeff m =
      ((Nat.choose (m + j) j : ℕ) : L) * (X ^ 3 * Ht).coeff (m + j) := by
    intro j m
    rw [taylor_hasseDeriv, hFt, Polynomial.hasseDeriv_coeff]
  have hX3H : ∀ k, (X ^ 3 * Ht).coeff k = if 3 ≤ k then Ht.coeff (k - 3) else 0 := by
    intro k
    rw [Polynomial.coeff_X_pow_mul']
  let h0 : L := Ht.coeff 0
  let h1 : L := Ht.coeff 1
  let h2 : L := Ht.coeff 2
  let h3 : L := Ht.coeff 3
  let h4 : L := Ht.coeff 4
  have hh0 : h0 = H.eval γ := by
    rw [show h0 = Ht.coeff 0 from rfl, Polynomial.taylor_coeff, Polynomial.hasseDeriv_zero]; rfl
  have hh1 : h1 = (Polynomial.hasseDeriv 1 H).eval γ := Polynomial.taylor_coeff γ H 1
  have hh2 : h2 = (Polynomial.hasseDeriv 2 H).eval γ := Polynomial.taylor_coeff γ H 2
  have hh3 : h3 = (Polynomial.hasseDeriv 3 H).eval γ := Polynomial.taylor_coeff γ H 3
  -- Helper for evaluating `((Nat.choose n k : ℕ) : L)` in char 2.
  have hcast_even : ∀ n : ℕ, Even n → (n : L) = 0 := fun n ⟨m, hm⟩ ↦ by
    rw [hm, show m + m = 2 * m by omega, Nat.cast_mul, Nat.cast_ofNat, h2L, zero_mul]
  have hcast_odd : ∀ n : ℕ, Odd n → (n : L) = 1 := fun n ⟨m, hm⟩ ↦ by
    rw [hm, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, h2L, zero_mul, zero_add]
  -- Coefficients `0..6` of `N1t`.
  have hN1_0 : N1t.coeff 0 = 0 := by rw [hNjt 1 0, hX3H]; simp
  have hN1_1 : N1t.coeff 1 = 0 := by rw [hNjt 1 1, hX3H]; simp
  have hN1_2 : N1t.coeff 2 = h0 := by
    rw [hNjt 1 2, hX3H, hcast_odd _ (by decide)]; simp [h0]
  have hN1_3 : N1t.coeff 3 = 0 := by
    rw [hNjt 1 3, hcast_even _ (by decide), zero_mul]
  have hN1_4 : N1t.coeff 4 = h2 := by
    rw [hNjt 1 4, hX3H, hcast_odd _ (by decide)]; simp [h2]
  have hN1_5 : N1t.coeff 5 = 0 := by
    rw [hNjt 1 5, hcast_even _ (by decide), zero_mul]
  have hN1_6 : N1t.coeff 6 = h4 := by
    rw [hNjt 1 6, hX3H, hcast_odd _ (by decide)]; simp [h4]
  -- Coefficients `0..4` of `Kt` and `0..6` of `Kt ^ 2`.
  have hKt0 : Kt.coeff 0 = h0 := by
    have h := congrArg (fun p : L[X] ↦ p.coeff 2) hN1t_eq
    rw [hN1_2, Polynomial.coeff_X_pow_mul Kt 2 0] at h; exact h.symm
  have hKt1 : Kt.coeff 1 = 0 := by
    have h := congrArg (fun p : L[X] ↦ p.coeff 3) hN1t_eq
    rw [hN1_3, Polynomial.coeff_X_pow_mul Kt 2 1] at h; exact h.symm
  have hKt2 : Kt.coeff 2 = h2 := by
    have h := congrArg (fun p : L[X] ↦ p.coeff 4) hN1t_eq
    rw [hN1_4, Polynomial.coeff_X_pow_mul Kt 2 2] at h; exact h.symm
  have hKt3 : Kt.coeff 3 = 0 := by
    have h := congrArg (fun p : L[X] ↦ p.coeff 5) hN1t_eq
    rw [hN1_5, Polynomial.coeff_X_pow_mul Kt 2 3] at h; exact h.symm
  have hKt2_0 : (Kt ^ 2).coeff 0 = h0 ^ 2 := by rw [coeff_sq_char2]; simp [hKt0]
  have hKt2_1 : (Kt ^ 2).coeff 1 = 0 := by
    rw [coeff_sq_char2]
    have h : ¬ Even 1 := by decide
    simp [h]
  have hKt2_2 : (Kt ^ 2).coeff 2 = 0 := by
    rw [coeff_sq_char2]
    have h : Even 2 := by decide
    simp [h, hKt1]
  have hKt2_3 : (Kt ^ 2).coeff 3 = 0 := by
    rw [coeff_sq_char2]
    have h : ¬ Even 3 := by decide
    simp [h]
  have hKt2_4 : (Kt ^ 2).coeff 4 = h2 ^ 2 := by
    rw [coeff_sq_char2]
    have h : Even 4 := by decide
    simp [h, hKt2]
  have hKt2_5 : (Kt ^ 2).coeff 5 = 0 := by
    rw [coeff_sq_char2]
    have h : ¬ Even 5 := by decide
    simp [h]
  have hKt2_6 : (Kt ^ 2).coeff 6 = 0 := by
    rw [coeff_sq_char2]
    have h : Even 6 := by decide
    simp [h, hKt3]
  -- Coefficients `0..6` of `N2t`.
  have hN2_0 : N2t.coeff 0 = 0 := by rw [hNjt 2 0, hX3H]; simp
  have hN2_1 : N2t.coeff 1 = h0 := by
    rw [hNjt 2 1, hX3H, hcast_odd _ (by decide)]; simp [h0]
  have hN2_2 : N2t.coeff 2 = 0 := by rw [hNjt 2 2, hcast_even _ (by decide), zero_mul]
  have hN2_3 : N2t.coeff 3 = 0 := by rw [hNjt 2 3, hcast_even _ (by decide), zero_mul]
  have hN2_4 : N2t.coeff 4 = h3 := by
    rw [hNjt 2 4, hX3H, hcast_odd _ (by decide)]; simp [h3]
  have hN2_5 : N2t.coeff 5 = h4 := by
    rw [hNjt 2 5, hX3H, hcast_odd _ (by decide)]; simp [h4]
  have hN2_6 : N2t.coeff 6 = 0 := by rw [hNjt 2 6, hcast_even _ (by decide), zero_mul]
  -- Coefficients `0..6` of `N3t`.
  have hN3_0 : N3t.coeff 0 = h0 := by
    rw [hNjt 3 0, hX3H, hcast_odd _ (by decide)]; simp [h0]
  have hN3_1 : N3t.coeff 1 = 0 := by rw [hNjt 3 1, hcast_even _ (by decide), zero_mul]
  have hN3_2 : N3t.coeff 2 = 0 := by rw [hNjt 3 2, hcast_even _ (by decide), zero_mul]
  have hN3_3 : N3t.coeff 3 = 0 := by rw [hNjt 3 3, hcast_even _ (by decide), zero_mul]
  -- Coefficients `0..2` of `N4t`.
  have hN4_0 : N4t.coeff 0 = h1 := by
    rw [hNjt 4 0, hX3H, hcast_odd _ (by decide)]; simp [h1]
  have hN4_1 : N4t.coeff 1 = h2 := by
    rw [hNjt 4 1, hX3H, hcast_odd _ (by decide)]; simp [h2]
  have hN4_2 : N4t.coeff 2 = h3 := by
    rw [hNjt 4 2, hX3H, hcast_odd _ (by decide)]; simp [h3]
  -- Coefficients `0..6` of `N2t ^ 2`, `N2t ^ 3`, `N1t * N2t`, `N1t * N2t * N3t`, `N1t ^ 2`, `N1t ^ 2 * N4t`, and `M`.
  have hN2sq0 : (N2t ^ 2).coeff 0 = 0 := by rw [coeff_sq_char2]; simp [hN2_0]
  have hN2sq1 : (N2t ^ 2).coeff 1 = 0 := by
    rw [coeff_sq_char2]
    have h : ¬ Even 1 := by decide
    simp [h]
  have hN2sq2 : (N2t ^ 2).coeff 2 = h0 ^ 2 := by
    rw [coeff_sq_char2]
    have h : Even 2 := by decide
    simp [h, hN2_1]
  have hN2sq3 : (N2t ^ 2).coeff 3 = 0 := by
    rw [coeff_sq_char2]
    have h : ¬ Even 3 := by decide
    simp [h]
  have hN2sq4 : (N2t ^ 2).coeff 4 = 0 := by
    rw [coeff_sq_char2]
    have h : Even 4 := by decide
    simp [h, hN2_2]
  have hN2sq5 : (N2t ^ 2).coeff 5 = 0 := by
    rw [coeff_sq_char2]
    have h : ¬ Even 5 := by decide
    simp [h]
  have hN2sq6 : (N2t ^ 2).coeff 6 = 0 := by
    rw [coeff_sq_char2]
    have h : Even 6 := by decide
    simp [h, hN2_3]
  have hN23_eq : N2t ^ 3 = N2t ^ 2 * N2t := by ring
  have hN23_0 : (N2t ^ 3).coeff 0 = 0 := by rw [hN23_eq, coeff_mul_0, hN2sq0]; ring
  have hN23_1 : (N2t ^ 3).coeff 1 = 0 := by rw [hN23_eq, coeff_mul_1, hN2sq0, hN2sq1]; ring
  have hN23_2 : (N2t ^ 3).coeff 2 = 0 := by rw [hN23_eq, coeff_mul_2, hN2sq0, hN2sq1, hN2sq2, hN2_0]; ring
  have hN23_3 : (N2t ^ 3).coeff 3 = h0 ^ 3 := by
    rw [hN23_eq, coeff_mul_3, hN2sq0, hN2sq1, hN2sq2, hN2sq3, hN2_0, hN2_1]; ring
  have hN23_4 : (N2t ^ 3).coeff 4 = 0 := by
    rw [hN23_eq, coeff_mul_4, hN2sq0, hN2sq1, hN2sq2, hN2sq3, hN2sq4, hN2_0, hN2_1, hN2_2]; ring
  have hN23_5 : (N2t ^ 3).coeff 5 = 0 := by
    rw [hN23_eq, coeff_mul_5, hN2sq0, hN2sq1, hN2sq2, hN2sq3, hN2sq4, hN2sq5, hN2_0, hN2_1, hN2_2, hN2_3]; ring
  have hN23_6 : (N2t ^ 3).coeff 6 = h0 ^ 2 * h3 := by
    rw [hN23_eq, coeff_mul_6, hN2sq0, hN2sq1, hN2sq2, hN2sq3, hN2sq4, hN2sq5, hN2sq6,
      hN2_0, hN2_1, hN2_2, hN2_3, hN2_4]; ring
  have h12_0 : (N1t * N2t).coeff 0 = 0 := by rw [coeff_mul_0, hN1_0]; ring
  have h12_1 : (N1t * N2t).coeff 1 = 0 := by rw [coeff_mul_1, hN1_0, hN1_1]; ring
  have h12_2 : (N1t * N2t).coeff 2 = 0 := by rw [coeff_mul_2, hN1_0, hN1_1, hN1_2, hN2_0]; ring
  have h12_3 : (N1t * N2t).coeff 3 = h0 ^ 2 := by
    rw [coeff_mul_3, hN1_0, hN1_1, hN1_2, hN1_3, hN2_0, hN2_1]; ring
  have h12_4 : (N1t * N2t).coeff 4 = 0 := by
    rw [coeff_mul_4, hN1_0, hN1_1, hN1_2, hN1_3, hN1_4, hN2_0, hN2_1, hN2_2]; ring
  have h12_5 : (N1t * N2t).coeff 5 = h0 * h2 := by
    rw [coeff_mul_5, hN1_0, hN1_1, hN1_2, hN1_3, hN1_4, hN1_5, hN2_0, hN2_1, hN2_2, hN2_3]; ring
  have h12_6 : (N1t * N2t).coeff 6 = h0 * h3 := by
    rw [coeff_mul_6, hN1_0, hN1_1, hN1_2, hN1_3, hN1_4, hN1_5, hN1_6,
      hN2_0, hN2_1, hN2_2, hN2_3, hN2_4]; ring
  have h123_0 : (N1t * N2t * N3t).coeff 0 = 0 := by rw [coeff_mul_0, h12_0]; ring
  have h123_1 : (N1t * N2t * N3t).coeff 1 = 0 := by rw [coeff_mul_1, h12_0, h12_1]; ring
  have h123_2 : (N1t * N2t * N3t).coeff 2 = 0 := by rw [coeff_mul_2, h12_0, h12_1, h12_2]; ring
  have h123_3 : (N1t * N2t * N3t).coeff 3 = h0 ^ 3 := by
    rw [coeff_mul_3, h12_0, h12_1, h12_2, h12_3, hN3_0]; ring
  have h123_4 : (N1t * N2t * N3t).coeff 4 = 0 := by
    rw [coeff_mul_4, h12_0, h12_1, h12_2, h12_3, h12_4, hN3_0, hN3_1]; ring
  have h123_5 : (N1t * N2t * N3t).coeff 5 = h0 ^ 2 * h2 := by
    rw [coeff_mul_5, h12_0, h12_1, h12_2, h12_3, h12_4, h12_5, hN3_0, hN3_1, hN3_2]; ring
  have h123_6 : (N1t * N2t * N3t).coeff 6 = h0 ^ 2 * h3 := by
    rw [coeff_mul_6, h12_0, h12_1, h12_2, h12_3, h12_4, h12_5, h12_6, hN3_0, hN3_1, hN3_2, hN3_3]; ring
  have hN1sq0 : (N1t ^ 2).coeff 0 = 0 := by rw [coeff_sq_char2]; simp [hN1_0]
  have hN1sq1 : (N1t ^ 2).coeff 1 = 0 := by
    rw [coeff_sq_char2]
    have h : ¬ Even 1 := by decide
    simp [h]
  have hN1sq2 : (N1t ^ 2).coeff 2 = 0 := by
    rw [coeff_sq_char2]
    have h : Even 2 := by decide
    simp [h, hN1_1]
  have hN1sq3 : (N1t ^ 2).coeff 3 = 0 := by
    rw [coeff_sq_char2]
    have h : ¬ Even 3 := by decide
    simp [h]
  have hN1sq4 : (N1t ^ 2).coeff 4 = h0 ^ 2 := by
    rw [coeff_sq_char2]
    have h : Even 4 := by decide
    simp [h, hN1_2]
  have hN1sq5 : (N1t ^ 2).coeff 5 = 0 := by
    rw [coeff_sq_char2]
    have h : ¬ Even 5 := by decide
    simp [h]
  have hN1sq6 : (N1t ^ 2).coeff 6 = 0 := by
    rw [coeff_sq_char2]
    have h : Even 6 := by decide
    simp [h, hN1_3]
  have h114_0 : (N1t ^ 2 * N4t).coeff 0 = 0 := by rw [coeff_mul_0, hN1sq0]; ring
  have h114_1 : (N1t ^ 2 * N4t).coeff 1 = 0 := by rw [coeff_mul_1, hN1sq0, hN1sq1]; ring
  have h114_2 : (N1t ^ 2 * N4t).coeff 2 = 0 := by rw [coeff_mul_2, hN1sq0, hN1sq1, hN1sq2]; ring
  have h114_3 : (N1t ^ 2 * N4t).coeff 3 = 0 := by rw [coeff_mul_3, hN1sq0, hN1sq1, hN1sq2, hN1sq3]; ring
  have h114_4 : (N1t ^ 2 * N4t).coeff 4 = h0 ^ 2 * h1 := by
    rw [coeff_mul_4, hN1sq0, hN1sq1, hN1sq2, hN1sq3, hN1sq4, hN4_0]; ring
  have h114_5 : (N1t ^ 2 * N4t).coeff 5 = h0 ^ 2 * h2 := by
    rw [coeff_mul_5, hN1sq0, hN1sq1, hN1sq2, hN1sq3, hN1sq4, hN1sq5, hN4_0, hN4_1]; ring
  have h114_6 : (N1t ^ 2 * N4t).coeff 6 = h0 ^ 2 * h3 := by
    rw [coeff_mul_6, hN1sq0, hN1sq1, hN1sq2, hN1sq3, hN1sq4, hN1sq5, hN1sq6, hN4_0, hN4_1, hN4_2]; ring
  have hM0 : M.coeff 0 = 0 := by simp [M, hN23_0, h123_0, h114_0]
  have hM1 : M.coeff 1 = 0 := by simp [M, hN23_1, h123_1, h114_1]
  have hM2 : M.coeff 2 = 0 := by simp [M, hN23_2, h123_2, h114_2]
  have hM3 : M.coeff 3 = 0 := by
    rw [show M = N2t ^ 3 + N1t * N2t * N3t + N1t ^ 2 * N4t from rfl,
      Polynomial.coeff_add, Polynomial.coeff_add, hN23_3, h123_3, h114_3, CharTwo.add_self_eq_zero,
      zero_add]
  have hM4 : M.coeff 4 = h0 ^ 2 * h1 := by simp [M, hN23_4, h123_4, h114_4]
  have hM5 : M.coeff 5 = 0 := by
    rw [show M = N2t ^ 3 + N1t * N2t * N3t + N1t ^ 2 * N4t from rfl,
      Polynomial.coeff_add, Polynomial.coeff_add, hN23_5, h123_5, h114_5, zero_add,
      CharTwo.add_self_eq_zero]
  have hM6 : M.coeff 6 = h0 ^ 2 * h3 := by
    rw [show M = N2t ^ 3 + N1t * N2t * N3t + N1t ^ 2 * N4t from rfl,
      Polynomial.coeff_add, Polynomial.coeff_add, hN23_6, h123_6, h114_6,
      CharTwo.add_self_eq_zero, zero_add]
  -- Coefficients `0..6` of `(X + C γ) ^ 3` and `Nt = (X + C γ) ^ 3 * M`.
  have hX3_eq : (X + C γ : L[X]) ^ 3 = C (γ ^ 3) + C (γ ^ 2) * X + C γ * X ^ 2 + X ^ 3 := by
    have h2P : (2 : L[X]) = 0 := CharTwo.two_eq_zero
    rw [map_pow, map_pow]
    linear_combination (X ^ 2 * C γ + X * C γ ^ 2) * h2P
  have hX3_0 : ((X + C γ : L[X]) ^ 3).coeff 0 = γ ^ 3 := by
    rw [hX3_eq]; simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
      Polynomial.coeff_X, Polynomial.coeff_X_pow]; simp
  have hX3_1 : ((X + C γ : L[X]) ^ 3).coeff 1 = γ ^ 2 := by
    rw [hX3_eq]; simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
      Polynomial.coeff_X, Polynomial.coeff_X_pow]; simp
  have hX3_2 : ((X + C γ : L[X]) ^ 3).coeff 2 = γ := by
    rw [hX3_eq]; simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
      Polynomial.coeff_X, Polynomial.coeff_X_pow]; simp
  have hX3_3 : ((X + C γ : L[X]) ^ 3).coeff 3 = 1 := by
    rw [hX3_eq]; simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
      Polynomial.coeff_X, Polynomial.coeff_X_pow]; simp
  have hNt0 : Nt.coeff 0 = 0 := by rw [show Nt = (X + C γ) ^ 3 * M from rfl, coeff_mul_0, hM0]; ring
  have hNt1 : Nt.coeff 1 = 0 := by rw [show Nt = (X + C γ) ^ 3 * M from rfl, coeff_mul_1, hM0, hM1]; ring
  have hNt2 : Nt.coeff 2 = 0 := by rw [show Nt = (X + C γ) ^ 3 * M from rfl, coeff_mul_2, hM0, hM1, hM2]; ring
  have hNt3 : Nt.coeff 3 = 0 := by rw [show Nt = (X + C γ) ^ 3 * M from rfl, coeff_mul_3, hM0, hM1, hM2, hM3]; ring
  have hNt4 : Nt.coeff 4 = γ ^ 3 * h0 ^ 2 * h1 := by
    rw [show Nt = (X + C γ) ^ 3 * M from rfl, coeff_mul_4, hX3_0, hM0, hM1, hM2, hM3, hM4]; ring
  have hNt5 : Nt.coeff 5 = γ ^ 2 * h0 ^ 2 * h1 := by
    rw [show Nt = (X + C γ) ^ 3 * M from rfl, coeff_mul_5, hX3_0, hX3_1, hM0, hM1, hM2, hM3, hM4, hM5]; ring
  have hNt6 : Nt.coeff 6 = γ * h0 ^ 2 * h1 + γ ^ 3 * h0 ^ 2 * h3 := by
    rw [show Nt = (X + C γ) ^ 3 * M from rfl, coeff_mul_6, hX3_0, hX3_1, hX3_2,
      hM0, hM1, hM2, hM3, hM4, hM5, hM6]; ring
  -- Coefficients `0..2` of `A := Ht * Kt ^ 2`.
  let A : L[X] := Ht * Kt ^ 2
  have hA0 : A.coeff 0 = h0 ^ 3 := by rw [coeff_mul_0, show Ht.coeff 0 = h0 from rfl, hKt2_0]; ring
  have hA1 : A.coeff 1 = h0 ^ 2 * h1 := by
    rw [coeff_mul_1, show Ht.coeff 0 = h0 from rfl, show Ht.coeff 1 = h1 from rfl, hKt2_0, hKt2_1]; ring
  have hA2 : A.coeff 2 = h0 ^ 2 * h2 := by
    rw [coeff_mul_2, show Ht.coeff 0 = h0 from rfl, show Ht.coeff 1 = h1 from rfl,
      show Ht.coeff 2 = h2 from rfl, hKt2_0, hKt2_1, hKt2_2]; ring
  -- Apply `taylor γ` to `hU`.
  have hX7_dvd : X ^ 7 ∣ A * Ut - Nt := by
    obtain ⟨q, hq⟩ := hU
    refine ⟨Polynomial.taylor γ q, ?_⟩
    have ht := congrArg (Polynomial.taylor γ) hq
    rw [map_sub, Polynomial.taylor_mul, Polynomial.taylor_mul, Polynomial.taylor_mul,
      Polynomial.taylor_mul, map_add, map_add, Polynomial.taylor_mul, Polynomial.taylor_mul,
      Polynomial.taylor_mul, taylor_pow, taylor_pow, taylor_pow, taylor_pow, taylor_pow,
      taylor_X_sub_C, Polynomial.taylor_X] at ht
    exact ht
  have hcoeff_eq : ∀ k < 7, (A * Ut).coeff k = Nt.coeff k := by
    intro k hk
    obtain ⟨q, hq⟩ := hX7_dvd
    have h0' : (A * Ut - Nt).coeff k = 0 := by
      rw [hq, Polynomial.coeff_X_pow_mul']
      simp [show ¬ 7 ≤ k by omega]
    rw [Polynomial.coeff_sub, sub_eq_zero] at h0'
    exact h0'
  have hh0_ne : h0 ≠ 0 := by rwa [hh0]
  have hh03_ne : h0 ^ 3 ≠ 0 := pow_ne_zero 3 hh0_ne
  have hu0 : Ut.coeff 0 = 0 := by
    have h := hcoeff_eq 0 (by decide)
    rw [coeff_mul_0, hA0, hNt0] at h
    exact (mul_eq_zero.mp h).resolve_left hh03_ne
  have hu1 : Ut.coeff 1 = 0 := by
    have h := hcoeff_eq 1 (by decide)
    rw [coeff_mul_1, hA0, hu0, mul_zero, add_zero, hNt1] at h
    exact (mul_eq_zero.mp h).resolve_left hh03_ne
  have hu2 : Ut.coeff 2 = 0 := by
    have h := hcoeff_eq 2 (by decide)
    rw [coeff_mul_2, hA0, hu0, hu1, mul_zero, mul_zero, add_zero, add_zero, hNt2] at h
    exact (mul_eq_zero.mp h).resolve_left hh03_ne
  have hu3 : Ut.coeff 3 = 0 := by
    have h := hcoeff_eq 3 (by decide)
    rw [coeff_mul_3, hA0, hu0, hu1, hu2, mul_zero, mul_zero, mul_zero,
      add_zero, add_zero, add_zero, hNt3] at h
    exact (mul_eq_zero.mp h).resolve_left hh03_ne
  have heq4 : h0 ^ 3 * Ut.coeff 4 = γ ^ 3 * h0 ^ 2 * h1 := by
    have h := hcoeff_eq 4 (by decide)
    rw [coeff_mul_4, hA0, hu0, hu1, hu2, hu3, hNt4] at h
    linear_combination h
  have heq5 : h0 ^ 3 * Ut.coeff 5 + h0 ^ 2 * h1 * Ut.coeff 4 = γ ^ 2 * h0 ^ 2 * h1 := by
    have h := hcoeff_eq 5 (by decide)
    rw [coeff_mul_5, hA0, hA1, hu0, hu1, hu2, hu3, hNt5] at h
    linear_combination h
  have heq6 : h0 ^ 3 * Ut.coeff 6 + h0 ^ 2 * h1 * Ut.coeff 5 + h0 ^ 2 * h2 * Ut.coeff 4 =
      γ * h0 ^ 2 * h1 + γ ^ 3 * h0 ^ 2 * h3 := by
    have h := hcoeff_eq 6 (by decide)
    rw [coeff_mul_6, hA0, hA1, hA2, hu0, hu1, hu2, hu3, hNt6] at h
    linear_combination h
  -- Solve for `Ut.coeff 6`.
  rw [resInfty_X_sub_C_pow U γ (by decide : 1 ≤ 7)]
  unfold hasseP3
  rw [show (7 - 1 : ℕ) = 6 from rfl, ← hh0, ← hh1, ← hh2, ← hh3]
  change Ut.coeff 6 = γ ^ 3 * ((h1 / h0) ^ 3 + h1 / h0 * (h2 / h0) + h3 / h0) +
    ((γ * (h1 / h0)) ^ 2 + γ * (h1 / h0))
  field_simp [hh0_ne]
  have h4' : h0 * Ut.coeff 4 = γ ^ 3 * h1 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hh0_ne)
    linear_combination heq4
  have h5' : h0 * Ut.coeff 5 + h1 * Ut.coeff 4 = γ ^ 2 * h1 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hh0_ne)
    linear_combination heq5
  have h6' : h0 * Ut.coeff 6 + h1 * Ut.coeff 5 + h2 * Ut.coeff 4 = γ * h1 + γ ^ 3 * h3 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hh0_ne)
    linear_combination heq6
  linear_combination h0 ^ 2 * h6' - h0 * h1 * h5' + (h1 ^ 2 - h0 * h2) * h4' -
    (γ ^ 3 * h0 * h1 * h2 + γ ^ 2 * h0 * h1 ^ 2) * h2L

open Classical in
/-- The odd-multiplicity squarefree part of `M`: product of all monic irreducibles appearing
with odd multiplicity in `M`. -/
noncomputable def oddMultPart {F : Type*} [Field F] (M : F[X]) : F[X] :=
  ∏ P ∈ (normalizedFactors M).toFinset.filter (fun P ↦ Odd ((normalizedFactors M).count P)), P

open Classical in
/-- The half-power part of `M`: `∏ P ^ (count P / 2)`, satisfying
`oddMultPart M * (halfPowPart M) ^ 2 = M` for monic `M`. -/
noncomputable def halfPowPart {F : Type*} [Field F] (M : F[X]) : F[X] :=
  ∏ P ∈ (normalizedFactors M).toFinset, P ^ ((normalizedFactors M).count P / 2)

open Classical in
/-- Product of all monic irreducibles appearing with odd multiplicity `≥ 3` in `M`. -/
noncomputable def powOddMultPart {F : Type*} [Field F] (M : F[X]) : F[X] :=
  ∏ P ∈ (normalizedFactors M).toFinset.filter
    (fun P ↦ Odd ((normalizedFactors M).count P) ∧ 2 ≤ (normalizedFactors M).count P), P

lemma oddMultPart_props {F : Type*} [Field F] {M : F[X]} (hM : M.Monic) :
    (oddMultPart M).Monic ∧ Squarefree (oddMultPart M) ∧
      (halfPowPart M).Monic ∧
      oddMultPart M * (halfPowPart M) ^ 2 = M ∧
      (powOddMultPart M).Monic ∧ Squarefree (powOddMultPart M) ∧
      sqfPart M * powOddMultPart M = oddMultPart M ∧
      IsCoprime (sqfPart M) (powOddMultPart M) ∧
      powOddMultPart M ∣ powPart M := by
  classical
  set s := (normalizedFactors M).toFinset
  set e : F[X] → ℕ := fun P ↦ (normalizedFactors M).count P
  have hs_pr : ∀ P ∈ s, P ∈ primes F := fun P hP ↦ by
    have hmem : P ∈ normalizedFactors M := Multiset.mem_toFinset.mp hP
    refine ⟨?_, irreducible_of_normalized_factor P hmem⟩
    rw [← normalize_normalized_factor P hmem]
    exact Polynomial.monic_normalize (irreducible_of_normalized_factor P hmem).ne_zero
  have hprod_sqf : ∀ t : Finset F[X], (∀ P ∈ t, P ∈ primes F) → Squarefree (∏ P ∈ t, P) := by
    intro t ht
    induction t using Finset.induction_on with
    | empty => simp
    | insert P t hPt ih =>
      rw [Finset.prod_insert hPt]
      have hP := ht P (Finset.mem_insert_self P t)
      have ht' := fun Q hQ ↦ ht Q (Finset.mem_insert_of_mem hQ)
      have hcop : IsCoprime P (∏ Q ∈ t, Q) :=
        IsCoprime.prod_right fun Q hQ ↦
          isCoprime_of_mem_primes_ne hP (ht' Q hQ) (fun h ↦ hPt (h ▸ hQ))
      exact squarefree_mul_iff.mpr ⟨hcop.isRelPrime, hP.2.squarefree, ih ht'⟩
  have hodd_mon : (oddMultPart M).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun P hP ↦ (hs_pr P (Finset.mem_filter.mp hP).1).1
  have hodd_sqf : Squarefree (oddMultPart M) :=
    hprod_sqf _ fun P hP ↦ hs_pr P (Finset.mem_filter.mp hP).1
  have hhalf_mon : (halfPowPart M).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun P hP ↦ (hs_pr P hP).1.pow _
  have hpowodd_mon : (powOddMultPart M).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun P hP ↦ (hs_pr P (Finset.mem_filter.mp hP).1).1
  have hpowodd_sqf : Squarefree (powOddMultPart M) :=
    hprod_sqf _ fun P hP ↦ hs_pr P (Finset.mem_filter.mp hP).1
  have hM_eq : oddMultPart M * (halfPowPart M) ^ 2 = M := by
    have hMprod : ∏ P ∈ s, P ^ e P = M := by
      rw [← Finset.prod_multiset_count, prod_normalizedFactors_eq hM.ne_zero, hM.normalize_eq_self]
    have hodd_ite : oddMultPart M = ∏ P ∈ s, P ^ (if Odd (e P) then 1 else 0) := by
      unfold oddMultPart
      rw [← Finset.prod_filter_mul_prod_filter_not s (fun P ↦ Odd (e P))]
      have h1 : (∏ P ∈ s.filter (fun P ↦ Odd (e P)), P ^ (if Odd (e P) then 1 else 0)) =
          ∏ P ∈ s.filter (fun P ↦ Odd (e P)), P :=
        Finset.prod_congr rfl fun P hP ↦ by simp [(Finset.mem_filter.mp hP).2]
      have h2 : (∏ P ∈ s.filter (fun P ↦ ¬ Odd (e P)), P ^ (if Odd (e P) then 1 else 0)) = 1 :=
        Finset.prod_eq_one fun P hP ↦ by simp [(Finset.mem_filter.mp hP).2]
      rw [h1, h2, mul_one]
    rw [hodd_ite, show halfPowPart M = ∏ P ∈ s, P ^ (e P / 2) from rfl,
      ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← hMprod]
    refine Finset.prod_congr rfl fun P _ ↦ ?_
    rw [← pow_mul, ← pow_add]
    congr 1
    by_cases ho : Odd (e P)
    · rcases ho with ⟨k, hk⟩; simp [show Odd (e P) from ⟨k, hk⟩]; omega
    · have he : Even (e P) := Nat.not_odd_iff_even.mp ho
      rcases he with ⟨k, hk⟩; simp [ho]; omega
  have hsplit_odd : sqfPart M * powOddMultPart M = oddMultPart M := by
    unfold sqfPart powOddMultPart oddMultPart
    rw [← Finset.prod_union]
    · congr 1
      ext P
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hP, h1⟩ | ⟨hP, ho, _⟩)
        · exact ⟨hP, by rw [h1]; exact odd_one⟩
        · exact ⟨hP, ho⟩
      · rintro ⟨hP, ho⟩
        have hpos : 1 ≤ e P := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hP)
        rcases eq_or_lt_of_le hpos with h1 | h2
        · exact Or.inl ⟨hP, h1.symm⟩
        · exact Or.inr ⟨hP, ho, h2⟩
    · rw [Finset.disjoint_filter]
      intro P _ h1 h2
      omega
  have hcop_sqf_powodd : IsCoprime (sqfPart M) (powOddMultPart M) := by
    unfold sqfPart powOddMultPart
    refine IsCoprime.prod_left fun P hP ↦ IsCoprime.prod_right fun Q hQ ↦ ?_
    have hne : P ≠ Q := by
      rintro rfl
      have h1 := (Finset.mem_filter.mp hP).2
      have h2 := (Finset.mem_filter.mp hQ).2.2
      omega
    exact isCoprime_of_mem_primes_ne (hs_pr P (Finset.mem_filter.mp hP).1)
      (hs_pr Q (Finset.mem_filter.mp hQ).1) hne
  have hpowodd_dvd : powOddMultPart M ∣ powPart M := by
    unfold powOddMultPart powPart
    have hsub : s.filter (fun P ↦ Odd (e P) ∧ 2 ≤ e P) ⊆ s.filter (fun P ↦ 2 ≤ e P) := fun P hP ↦ by
      simp only [Finset.mem_filter] at hP ⊢
      exact ⟨hP.1, hP.2.2⟩
    refine (Finset.prod_dvd_prod_of_dvd _ _ fun P hP ↦ ?_).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
    have h2 : 2 ≤ (normalizedFactors M).count P := (Finset.mem_filter.mp hP).2.2
    exact dvd_pow_self P (by omega)
  exact ⟨hodd_mon, hodd_sqf, hhalf_mon, hM_eq, hpowodd_mon, hpowodd_sqf,
    hsplit_odd, hcop_sqf_powodd, hpowodd_dvd⟩

/-- `delta2Roots` of an appended root tuple `Fin.append α γ` splits into
`delta2Roots α + delta2Roots γ + ∑ i, ∑ j, (α i * γ j) / (α i + γ j) ^ 2`. -/
lemma delta2Roots_append {L : Type*} [Field L] {n m : ℕ} (α : Fin n → L) (γ : Fin m → L) :
    delta2Roots (Fin.append α γ) =
      delta2Roots α + delta2Roots γ +
        ∑ i : Fin n, ∑ j : Fin m, (α i * γ j) / (α i + γ j) ^ 2 := by
  classical
  set P := Finset.univ.filter (fun p : Fin (n + m) × Fin (n + m) ↦ p.1 < p.2)
  set P1 := P.filter (fun p ↦ p.2.1 < n)
  set P2 := P.filter (fun p ↦ n ≤ p.1.1)
  set P3 := P.filter (fun p ↦ p.1.1 < n ∧ n ≤ p.2.1)
  have hdisj12 : Disjoint P1 P2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp1).1).2
    have h1 := (Finset.mem_filter.mp hp1).2
    have h2 := (Finset.mem_filter.mp hp2).2
    have : p.1.1 < p.2.1 := hlt
    omega
  have hdisj12_3 : Disjoint (P1 ∪ P2) P3 := by
    rw [Finset.disjoint_left]
    intro p hp12 hp3
    have h3 := (Finset.mem_filter.mp hp3).2
    rcases Finset.mem_union.mp hp12 with hp1 | hp2
    · have h1 := (Finset.mem_filter.mp hp1).2; omega
    · have h2 := (Finset.mem_filter.mp hp2).2; omega
  have hunion : P = (P1 ∪ P2) ∪ P3 := by
    ext p
    simp only [Finset.mem_union, P1, P2, P3, Finset.mem_filter]
    constructor
    · intro hp
      have hlt : p.1.1 < p.2.1 := (Finset.mem_filter.mp hp).2
      by_cases h1 : p.2.1 < n
      · exact Or.inl (Or.inl ⟨hp, h1⟩)
      · by_cases h2 : n ≤ p.1.1
        · exact Or.inl (Or.inr ⟨hp, h2⟩)
        · exact Or.inr ⟨hp, by omega, by omega⟩
    · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
  have happ_left : ∀ k : Fin (n + m), (hk : k.1 < n) → Fin.append α γ k = α ⟨k.1, hk⟩ := by
    intro k hk
    have hkeq : k = Fin.castAdd m ⟨k.1, hk⟩ := by ext; simp
    conv_lhs => rw [hkeq]
    exact Fin.append_left α γ ⟨k.1, hk⟩
  have happ_right : ∀ k : Fin (n + m), (hk : n ≤ k.1) →
      Fin.append α γ k = γ ⟨k.1 - n, by omega⟩ := by
    intro k hk
    have hkeq : k = Fin.natAdd n ⟨k.1 - n, by omega⟩ := by ext; simp; omega
    conv_lhs => rw [hkeq]
    exact Fin.append_right α γ ⟨k.1 - n, by omega⟩
  unfold delta2Roots
  change ∑ p ∈ P, (Fin.append α γ p.1 * Fin.append α γ p.2) /
      (Fin.append α γ p.1 + Fin.append α γ p.2) ^ 2 = _
  rw [hunion, Finset.sum_union hdisj12_3, Finset.sum_union hdisj12]
  congr 1
  · congr 1
    · refine Finset.sum_bij (fun p hp ↦ (⟨p.1.1, by
          have hlt : p.1.1 < p.2.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
          have h2 := (Finset.mem_filter.mp hp).2
          omega⟩, ⟨p.2.1, (Finset.mem_filter.mp hp).2⟩)) ?_ ?_ ?_ ?_
      · intro p hp
        have hlt : p.1.1 < p.2.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hlt
      · intro p₁ _ p₂ _ heq
        simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
        exact Prod.ext (Fin.ext heq.1) (Fin.ext heq.2)
      · intro q hq
        have hlt : q.1 < q.2 := (Finset.mem_filter.mp hq).2
        refine ⟨(Fin.castAdd m q.1, Fin.castAdd m q.2), ?_, ?_⟩
        · simp only [P1, P, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hlt, q.2.2⟩
        · ext <;> simp
      · intro p hp
        have h2 : p.2.1 < n := (Finset.mem_filter.mp hp).2
        have hlt : p.1.1 < p.2.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        rw [happ_left p.1 (by omega), happ_left p.2 h2]
    · refine Finset.sum_bij (fun p hp ↦
        (⟨p.1.1 - n, by
          have h1 : n ≤ p.1.1 := (Finset.mem_filter.mp hp).2
          have := p.1.2
          omega⟩, ⟨p.2.1 - n, by
          have h1 : n ≤ p.1.1 := (Finset.mem_filter.mp hp).2
          have hlt : p.1.1 < p.2.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
          have := p.2.2
          omega⟩)) ?_ ?_ ?_ ?_
      · intro p hp
        have hlt : p.1.1 < p.2.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        have h1 : n ≤ p.1.1 := (Finset.mem_filter.mp hp).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Fin.lt_def.mpr (show p.1.1 - n < p.2.1 - n by omega)
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1 := (Finset.mem_filter.mp hp₁).2
        have h2 := (Finset.mem_filter.mp hp₂).2
        have hlt1 : p₁.1.1 < p₁.2.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2
        have hlt2 : p₂.1.1 < p₂.2.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2
        simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      · intro q hq
        have hlt : q.1 < q.2 := (Finset.mem_filter.mp hq).2
        refine ⟨(Fin.natAdd n q.1, Fin.natAdd n q.2), ?_, ?_⟩
        · simp only [P2, P, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨Fin.lt_def.mpr (by simp; exact hlt), by simp⟩
        · ext <;> simp
      · intro p hp
        have h1 : n ≤ p.1.1 := (Finset.mem_filter.mp hp).2
        have hlt : p.1.1 < p.2.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        rw [happ_right p.1 h1, happ_right p.2 (by omega)]
  · rw [← Finset.sum_product']
    refine Finset.sum_bij (fun p hp ↦
      (⟨p.1.1, (Finset.mem_filter.mp hp).2.1⟩, ⟨p.2.1 - n, by
        have h3 := (Finset.mem_filter.mp hp).2
        have := p.2.2
        omega⟩)) ?_ ?_ ?_ ?_
    · intro _ _; simp
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
      exact Prod.ext (Fin.ext heq.1) (Fin.ext (by omega))
    · intro q _
      refine ⟨(Fin.castAdd m q.1, Fin.natAdd n q.2), ?_, ?_⟩
      · simp only [P3, P, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨Fin.lt_def.mpr (by simp; omega), by simp, by simp⟩
      · ext <;> simp
    · intro p hp
      have h3 := (Finset.mem_filter.mp hp).2
      rw [happ_left p.1 h3.1, happ_right p.2 h3.2]

/-- Adding `M * fourPowComp w` with `w.degree < (r.natDegree - M.natDegree + 3) / 4` preserves
monicity and degree. -/
lemma monic_add_M_mul_fourPowComp {F : Type*} [Field F] {r M w : F[X]}
    (hr : r.Monic) (hM : M.Monic) (hlt : M.natDegree < r.natDegree)
    (hw : w.degree < (((r.natDegree - M.natDegree + 3) / 4 : ℕ) : WithBot ℕ)) :
    (r + M * fourPowComp w).Monic ∧ (r + M * fourPowComp w).natDegree = r.natDegree := by
  have hdeg_lt : (M * fourPowComp w).degree < r.degree := by
    by_cases hw0 : w = 0
    · simp only [hw0, fourPowComp_zero, mul_zero, Polynomial.degree_zero]
      exact bot_lt_iff_ne_bot.mpr (Polynomial.degree_ne_bot.mpr hr.ne_zero)
    · have hfw_ne : fourPowComp w ≠ 0 := by rwa [ne_eq, fourPowComp_eq_zero_iff]
      rw [Polynomial.degree_eq_natDegree (mul_ne_zero hM.ne_zero hfw_ne),
        Polynomial.natDegree_mul hM.ne_zero hfw_ne, natDegree_fourPowComp,
        Polynomial.degree_eq_natDegree hr.ne_zero]
      rw [Polynomial.degree_eq_natDegree hw0] at hw
      have hw_nat : w.natDegree < (r.natDegree - M.natDegree + 3) / 4 := by exact_mod_cast hw
      have h4 : M.natDegree + 4 * w.natDegree < r.natDegree := by omega
      exact_mod_cast h4
  refine ⟨hr.add_of_left hdeg_lt, ?_⟩
  have hne : r + M * fourPowComp w ≠ 0 := (hr.add_of_left hdeg_lt).ne_zero
  have hdeg := Polynomial.degree_add_eq_left_of_degree_lt hdeg_lt
  rw [Polynomial.degree_eq_natDegree hne, Polynomial.degree_eq_natDegree hr.ne_zero] at hdeg
  exact WithBot.coe_injective hdeg

/-- For any monic polynomial `P`, `resInfty (X ^ 3 * hasseDeriv 4 P) P = C(deg P, 4)`. -/
lemma resInfty_X_cube_hasseDeriv_four {F : Type*} [Field F] {P : F[X]} (hP : P.Monic) :
    resInfty (X ^ 3 * Polynomial.hasseDeriv 4 P) P = ((Nat.choose P.natDegree 4 : ℕ) : F) := by
  by_cases h4 : P.natDegree < 4
  · rw [hasseDeriv_eq_zero_of_natDegree_lt h4, mul_zero, resInfty_zero_left,
      Nat.choose_eq_zero_of_lt h4, Nat.cast_zero]
  · have hge4 : 4 ≤ P.natDegree := by omega
    have hdeg_lt : (X ^ 3 * Polynomial.hasseDeriv 4 P).degree < P.degree := by
      by_cases h0 : Polynomial.hasseDeriv 4 P = 0
      · simp only [h0, mul_zero, Polynomial.degree_zero]
        exact bot_lt_iff_ne_bot.mpr (Polynomial.degree_ne_bot.mpr hP.ne_zero)
      · have hne : X ^ 3 * Polynomial.hasseDeriv 4 P ≠ 0 :=
          mul_ne_zero (pow_ne_zero 3 Polynomial.X_ne_zero) h0
        rw [Polynomial.degree_eq_natDegree hne, Polynomial.degree_eq_natDegree hP.ne_zero]
        have hle1 : (X ^ 3 * Polynomial.hasseDeriv 4 P).natDegree ≤
            3 + (Polynomial.hasseDeriv 4 P).natDegree := by
          calc (X ^ 3 * Polynomial.hasseDeriv 4 P).natDegree
              ≤ (X ^ 3 : F[X]).natDegree + (Polynomial.hasseDeriv 4 P).natDegree :=
                Polynomial.natDegree_mul_le
            _ = 3 + (Polynomial.hasseDeriv 4 P).natDegree := by rw [Polynomial.natDegree_X_pow]
        have hle2 : (Polynomial.hasseDeriv 4 P).natDegree ≤ P.natDegree - 4 :=
          natDegree_hasseDeriv_le 4 P
        have hlt : (X ^ 3 * Polynomial.hasseDeriv 4 P).natDegree < P.natDegree := by omega
        exact_mod_cast hlt
    have hmod : (X ^ 3 * Polynomial.hasseDeriv 4 P) % P = X ^ 3 * Polynomial.hasseDeriv 4 P :=
      (Polynomial.mod_eq_self_iff hP.ne_zero).mpr hdeg_lt
    unfold resInfty
    have hne0 : P.natDegree ≠ 0 := by omega
    rw [ite_eq_right (fun h ↦ absurd h hne0), hmod, hP.leadingCoeff, div_one,
      Polynomial.coeff_X_pow_mul']
    have h3le : 3 ≤ P.natDegree - 1 := by omega
    rw [ite_eq_left h3le, Polynomial.hasseDeriv_coeff]
    have hsub : P.natDegree - 1 - 3 + 4 = P.natDegree := by omega
    rw [hsub, Polynomial.coeff_natDegree, hP.leadingCoeff, mul_one]

/-- **Infinity Residue Constancy for `M`-Twisted Four-Power Fibres**:
For monic `r, M` with odd `m = r.natDegree - M.natDegree` and `w.degree < (m + 3) / 4`,
the infinity residue `resInfty (X^3 * (N2^3 + N1 N2 N3 + N1^2 N4_w)) (Ft_w * N1^2)` is constant
in `w`. -/
lemma resInfty_twisted_const {F : Type*} [Field F] [CharP F 2] {r M w : F[X]}
    (hr : r.Monic) (hM : M.Monic) (hlt : M.natDegree < r.natDegree)
    (hodd : Odd (r.natDegree - M.natDegree))
    (hw : w.degree < (((r.natDegree - M.natDegree + 3) / 4 : ℕ) : WithBot ℕ)) :
    let f_w := r + M * fourPowComp w
    let Ft_w := f_w * M ^ 3
    let Ft_r := r * M ^ 3
    let N1 := Polynomial.hasseDeriv 1 Ft_r
    let N2 := Polynomial.hasseDeriv 2 Ft_r
    let N3 := Polynomial.hasseDeriv 3 Ft_r
    let N4_w := Polynomial.hasseDeriv 4 Ft_w
    resInfty (X ^ 3 * (N2 ^ 3 + N1 * N2 * N3 + N1 ^ 2 * N4_w)) (Ft_w * N1 ^ 2) =
      ((Nat.choose (r.natDegree + 3 * M.natDegree) 4 : ℕ) : F) +
        resInfty (X ^ 3 * (N2 ^ 3 + N1 * N2 * N3)) (Ft_r * N1 ^ 2) := by
  intro f_w Ft_w Ft_r N1 N2 N3 N4_w
  obtain ⟨hfw_mon, hfw_deg⟩ := monic_add_M_mul_fourPowComp hr hM hlt hw
  have hFtw_mon : Ft_w.Monic := hfw_mon.mul (hM.pow 3)
  have hFtr_mon : Ft_r.Monic := hr.mul (hM.pow 3)
  have hFtw_deg : Ft_w.natDegree = r.natDegree + 3 * M.natDegree := by
    rw [show Ft_w = f_w * M ^ 3 from rfl, Polynomial.natDegree_mul hfw_mon.ne_zero (hM.pow 3).ne_zero,
      Polynomial.natDegree_pow, hfw_deg]
  have hFtr_deg : Ft_r.natDegree = r.natDegree + 3 * M.natDegree := by
    rw [show Ft_r = r * M ^ 3 from rfl, Polynomial.natDegree_mul hr.ne_zero (hM.pow 3).ne_zero,
      Polynomial.natDegree_pow]
  obtain ⟨hQT2_mon, hQT2_deg⟩ := Q_T2_monic_of_odd_sub hr hM hlt hodd
  have hN1_eq : N1 = M ^ 2 * (M * Polynomial.derivative r + Polynomial.derivative M * r) :=
    hasseDeriv_one_mul_cube r M
  have hN1_mon : N1.Monic := hN1_eq ▸ (hM.pow 2).mul hQT2_mon
  have hN1_deg : N1.natDegree = Ft_r.natDegree - 1 := by
    rw [hN1_eq, Polynomial.natDegree_mul (hM.pow 2).ne_zero hQT2_mon.ne_zero,
      Polynomial.natDegree_pow, hQT2_deg, hFtr_deg]
    omega
  have hsplit : X ^ 3 * (N2 ^ 3 + N1 * N2 * N3 + N1 ^ 2 * N4_w) =
      X ^ 3 * N4_w * N1 ^ 2 + X ^ 3 * (N2 ^ 3 + N1 * N2 * N3) := by ring
  rw [hsplit, resInfty_add_left, resInfty_mul_right_cancel (hN1_mon.pow 2).ne_zero,
    resInfty_X_cube_hasseDeriv_four hFtw_mon, hFtw_deg]
  congr 1
  by_cases hNdeg1 : Ft_r.natDegree = 1
  · have hN2_0 : N2 = 0 := hasseDeriv_eq_zero_of_natDegree_lt (by omega)
    simp [hN2_0]
  have hNdeg2 : 2 ≤ Ft_r.natDegree := by omega
  have hQ1_ne : Ft_w * N1 ^ 2 ≠ 0 := mul_ne_zero hFtw_mon.ne_zero (hN1_mon.pow 2).ne_zero
  have hQ2_ne : Ft_r * N1 ^ 2 ≠ 0 := mul_ne_zero hFtr_mon.ne_zero (hN1_mon.pow 2).ne_zero
  apply resInfty_sub_eq_zero_of_degree hQ1_ne hQ2_ne
  by_cases hw0 : w = 0
  · exact Or.inr (Or.inl (by simp [Ft_w, Ft_r, f_w, hw0]))
  refine Or.inr (Or.inr ?_)
  have hN_deg : (X ^ 3 * (N2 ^ 3 + N1 * N2 * N3)).natDegree ≤ 3 * Ft_r.natDegree - 3 :=
    natDegree_N12_le hNdeg2
  have hQ1_deg : (Ft_w * N1 ^ 2).natDegree = 3 * Ft_r.natDegree - 2 := by
    rw [Polynomial.natDegree_mul hFtw_mon.ne_zero (hN1_mon.pow 2).ne_zero,
      Polynomial.natDegree_pow, hFtw_deg, ← hFtr_deg, hN1_deg]
    omega
  have hQ2_deg : (Ft_r * N1 ^ 2).natDegree = 3 * Ft_r.natDegree - 2 := by
    rw [Polynomial.natDegree_mul hFtr_mon.ne_zero (hN1_mon.pow 2).ne_zero,
      Polynomial.natDegree_pow, hN1_deg]
    omega
  have hdiff_eq : Ft_w * N1 ^ 2 - Ft_r * N1 ^ 2 = M ^ 4 * fourPowComp w * N1 ^ 2 := by
    simp only [Ft_w, Ft_r, f_w]; ring
  rw [Polynomial.degree_eq_natDegree hw0] at hw
  have hw_nat : w.natDegree < (r.natDegree - M.natDegree + 3) / 4 := by exact_mod_cast hw
  have h4w : 4 * w.natDegree ≤ r.natDegree - M.natDegree - 1 := by
    rcases hodd with ⟨k, hk⟩
    omega
  have hdiff_deg : (Ft_w * N1 ^ 2 - Ft_r * N1 ^ 2).natDegree ≤ 3 * Ft_r.natDegree - 3 := by
    rw [hdiff_eq]
    calc (M ^ 4 * fourPowComp w * N1 ^ 2).natDegree
        ≤ (M ^ 4 * fourPowComp w).natDegree + (N1 ^ 2).natDegree := Polynomial.natDegree_mul_le
      _ ≤ (M ^ 4).natDegree + (fourPowComp w).natDegree + (N1 ^ 2).natDegree :=
          Nat.add_le_add_right Polynomial.natDegree_mul_le _
      _ = 4 * M.natDegree + 4 * w.natDegree + 2 * N1.natDegree := by
          rw [Polynomial.natDegree_pow, natDegree_fourPowComp, Polynomial.natDegree_pow]
      _ ≤ (Ft_r.natDegree - 1) + 2 * (Ft_r.natDegree - 1) := by rw [hN1_deg, hFtr_deg]; omega
      _ = 3 * Ft_r.natDegree - 3 := by omega
  omega

/-- `halfPowPart M ∣ powPart M` for any polynomial `M`. -/
lemma halfPowPart_dvd_powPart {F : Type*} [Field F] (M : F[X]) :
    halfPowPart M ∣ powPart M := by
  classical
  unfold halfPowPart powPart
  set s := (normalizedFactors M).toFinset
  rw [← Finset.prod_filter_mul_prod_filter_not s (fun P ↦ 2 ≤ (normalizedFactors M).count P)]
  have h1 : (∏ P ∈ s.filter (fun P ↦ ¬ 2 ≤ (normalizedFactors M).count P),
      P ^ ((normalizedFactors M).count P / 2)) = 1 := by
    refine Finset.prod_eq_one fun P hP ↦ ?_
    have hlt : (normalizedFactors M).count P < 2 := Nat.not_le.mp (Finset.mem_filter.mp hP).2
    have hdiv0 : (normalizedFactors M).count P / 2 = 0 := by omega
    rw [hdiv0, pow_zero]
  rw [h1, mul_one]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun P _ ↦ ?_
  exact pow_dvd_pow P (Nat.div_le_self _ 2)

/-- For any monic squarefree `P ∈ F[X]`, `moebius P = 1 ∨ moebius P = -1`. -/
lemma moebius_eq_one_or_neg_one_of_squarefree {F : Type*} [Field F] {P : F[X]}
    (hPm : P.Monic) (hPsq : Squarefree P) : moebius P = 1 ∨ moebius P = -1 := by
  classical
  have hnd : (normalizedFactors P).Nodup :=
    (squarefree_iff_nodup_normalizedFactors hPm.ne_zero).mp hPsq
  let S : Finset F[X] := (normalizedFactors P).toFinset
  have hmem : ∀ Q ∈ S, Q ∈ primes F := fun Q hQ ↦ by
    rw [Multiset.mem_toFinset] at hQ
    refine ⟨?_, irreducible_of_normalized_factor Q hQ⟩
    rw [← normalize_normalized_factor Q hQ]
    exact Polynomial.monic_normalize (irreducible_of_normalized_factor Q hQ).ne_zero
  let S' : Finset (primes F) := S.subtype (· ∈ primes F)
  have hprod : P = ∏ Q ∈ S', (Q : F[X]) := by
    rw [Finset.prod_subtype_eq_prod_filter (fun x ↦ x), Finset.filter_true_of_mem hmem,
      Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnd,
      Multiset.map_id', prod_normalizedFactors_eq hPm.ne_zero, hPm.normalize_eq_self]
  rw [hprod, moebius_prod_primes]
  exact neg_one_pow_eq_or ℤ S'.card

private lemma isCoprime_of_dvd_right {R : Type*} [CommSemiring R] {a b c : R}
    (h : IsCoprime a b) (hd : c ∣ b) : IsCoprime a c := by
  obtain ⟨k, rfl⟩ := hd
  exact h.of_mul_right_left

/-- **Freezing of the `A₄ = C c^2 * M_pow^7 * Q_bad(X^2)^2` Partial-Fraction Term**:
On `w = w0 + Q_fr * v` (`Q_bad ∣ Q_fr`), the residue at `A₄` is 100% independent of `v`. -/
private lemma resInfty_A4_const {F : Type*} [Field F] [CharP F 2]
    {r M Q_bad Q_good Q_fr w0 v U4 U4_0 : F[X]} {c : F}
    (hM : M.Monic) (hc : c ≠ 0) (hcop_rM : IsCoprime r M)
    (hQT2_eq : M * Polynomial.derivative r + Polynomial.derivative M * r =
      C c * Q_good.comp (X ^ 2) * Q_bad.comp (X ^ 2))
    (hcop_gb : IsCoprime Q_good Q_bad)
    (hcop_gM : IsCoprime (Q_good.comp (X ^ 2)) M)
    (hcop_sqfM_b : IsCoprime (sqfPart M) (Q_bad.comp (X ^ 2)))
    (hP2_dvd : ∀ P ∈ primes F, P ∣ powPart M → P ^ 2 ∣ Q_bad.comp (X ^ 2))
    (hQ_dvd : Q_bad ∣ Q_fr)
    (hcop0_b : IsCoprime (r + M * fourPowComp w0) (Q_bad.comp (X ^ 2)))
    (hU4_0 : C (c ^ 2) * powPart M ^ 7 * (Q_bad.comp (X ^ 2)) ^ 2 ∣
      (r + M * fourPowComp w0) * sqfPart M ^ 7 * (Q_good.comp (X ^ 2)) ^ 2 * U4_0 -
        X ^ 3 * (Polynomial.hasseDeriv 2 ((r + M * fourPowComp w0) * M ^ 3) ^ 3 +
          Polynomial.hasseDeriv 1 ((r + M * fourPowComp w0) * M ^ 3) *
            Polynomial.hasseDeriv 2 ((r + M * fourPowComp w0) * M ^ 3) *
            Polynomial.hasseDeriv 3 ((r + M * fourPowComp w0) * M ^ 3) +
          Polynomial.hasseDeriv 1 ((r + M * fourPowComp w0) * M ^ 3) ^ 2 *
            Polynomial.hasseDeriv 4 ((r + M * fourPowComp w0) * M ^ 3)))
    (hU4 : C (c ^ 2) * powPart M ^ 7 * (Q_bad.comp (X ^ 2)) ^ 2 ∣
      (r + M * fourPowComp (w0 + Q_fr * v)) * sqfPart M ^ 7 * (Q_good.comp (X ^ 2)) ^ 2 * U4 -
        X ^ 3 * (Polynomial.hasseDeriv 2 ((r + M * fourPowComp (w0 + Q_fr * v)) * M ^ 3) ^ 3 +
          Polynomial.hasseDeriv 1 ((r + M * fourPowComp (w0 + Q_fr * v)) * M ^ 3) *
            Polynomial.hasseDeriv 2 ((r + M * fourPowComp (w0 + Q_fr * v)) * M ^ 3) *
            Polynomial.hasseDeriv 3 ((r + M * fourPowComp (w0 + Q_fr * v)) * M ^ 3) +
          Polynomial.hasseDeriv 1 ((r + M * fourPowComp (w0 + Q_fr * v)) * M ^ 3) ^ 2 *
            Polynomial.hasseDeriv 4 ((r + M * fourPowComp (w0 + Q_fr * v)) * M ^ 3))) :
    resInfty U4 (C (c ^ 2) * powPart M ^ 7 * (Q_bad.comp (X ^ 2)) ^ 2) =
      resInfty U4_0 (C (c ^ 2) * powPart M ^ 7 * (Q_bad.comp (X ^ 2)) ^ 2) := by
  classical
  set M_sqf := sqfPart M
  set M_pow := powPart M
  set QgT := Q_good.comp (X ^ 2)
  set QbT := Q_bad.comp (X ^ 2)
  set A4 := C (c ^ 2) * M_pow ^ 7 * QbT ^ 2
  set f0 := r + M * fourPowComp w0
  set f_w := r + M * fourPowComp (w0 + Q_fr * v)
  set Ft0 := f0 * M ^ 3
  set Ftw := f_w * M ^ 3
  set N1 := Polynomial.hasseDeriv 1 (r * M ^ 3)
  set N2 := Polynomial.hasseDeriv 2 (r * M ^ 3)
  set N3 := Polynomial.hasseDeriv 3 (r * M ^ 3)
  set N0 := X ^ 3 * (N2 ^ 3 + N1 * N2 * N3 + N1 ^ 2 * Polynomial.hasseDeriv 4 Ft0)
  set Nw := X ^ 3 * (N2 ^ 3 + N1 * N2 * N3 + N1 ^ 2 * Polynomial.hasseDeriv 4 Ftw)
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
  -- Helper: `M_pow ^ k ∣ G` iff `∀ P ∈ s2, P ^ (k * e P) ∣ G`.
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
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun P _ ↦ by rw [← pow_mul, mul_comm]
    rw [hpow_eq]
    refine Finset.prod_dvd_of_coprime ?_ hG
    intro P hP Q hQ hne
    exact (isCoprime_of_mem_primes_ne (hs2_pr P hP) (hs2_pr Q hQ) hne).pow_left.pow_right
  have hP_dvd_Mpow : ∀ P ∈ s2, P ∣ M_pow := fun P hP ↦ by
    have he2 : 2 ≤ (normalizedFactors M).count P := (Finset.mem_filter.mp hP).2
    exact (dvd_pow_self P (by omega)).trans
      (show P ^ (normalizedFactors M).count P ∣ M_pow from
        Finset.dvd_prod_of_mem (fun Q ↦ Q ^ (normalizedFactors M).count Q) hP)
  have hMpow_dvd_M : M_pow ∣ M := ⟨M_sqf, by rw [mul_comm, sqfPart_mul_powPart hM]⟩
  have hPe_dvd_M : ∀ P ∈ s2, P ^ (normalizedFactors M).count P ∣ M := fun P hP ↦
    (show P ^ (normalizedFactors M).count P ∣ M_pow from
      Finset.dvd_prod_of_mem (fun Q ↦ Q ^ (normalizedFactors M).count Q) hP).trans hMpow_dvd_M
  -- Step 1: Show `M_pow ^ 6 ∣ N0`.
  have hMpow6_dvd_N0 : M_pow ^ 6 ∣ N0 := by
    apply hMpow_pow_dvd 6 N0
    intro P hP
    set e := (normalizedFactors M).count P
    have he2 : 2 ≤ e := (Finset.mem_filter.mp hP).2
    have hPe_M : P ^ e ∣ M := hPe_dvd_M P hP
    have hP2_QT2 : P ^ 2 ∣ M * Polynomial.derivative r + Polynomial.derivative M * r := by
      rw [hQT2_eq]
      exact (hP2_dvd P (hs2_pr P hP) (hP_dvd_Mpow P hP)).trans (dvd_mul_left _ _)
    have hP2e_N2 : P ^ (2 * e) ∣ N2 := by
      have hN2_eq : N2 = M ^ 2 * W2 r M + M * Polynomial.derivative M *
          (M * Polynomial.derivative r + Polynomial.derivative M * r) :=
        hasseDeriv_two_mul_cube r M
      rw [hN2_eq]
      refine dvd_add ?_ ?_
      · exact (show P ^ (2 * e) ∣ M ^ 2 from by
            rw [mul_comm 2 e, pow_mul]; exact pow_dvd_pow_of_dvd hPe_M 2).trans
          (dvd_mul_right _ _)
      · have hMd : P ^ (e - 1) ∣ Polynomial.derivative M := by
          rw [← Polynomial.hasseDeriv_one]
          exact pow_sub_dvd_hasseDeriv_of_pow_dvd hPe_M 1
        have hmul : P ^ (e + (e - 1) + 2) ∣
            M * Polynomial.derivative M *
              (M * Polynomial.derivative r + Polynomial.derivative M * r) := by
          rw [pow_add, pow_add]
          exact mul_dvd_mul (mul_dvd_mul hPe_M hMd) hP2_QT2
        exact (pow_dvd_pow P (by omega : 2 * e ≤ e + (e - 1) + 2)).trans hmul
    have hN1_dvd : P ^ (2 * e + 2) ∣ N1 := by
      rw [show N1 = M ^ 2 * (M * Polynomial.derivative r + Polynomial.derivative M * r) from
        hasseDeriv_one_mul_cube r M, pow_add]
      exact mul_dvd_mul (show P ^ (2 * e) ∣ M ^ 2 from by
        rw [mul_comm 2 e, pow_mul]; exact pow_dvd_pow_of_dvd hPe_M 2) hP2_QT2
    have hN3_dvd : P ^ (3 * e - 3) ∣ N3 := by
      have h3e : P ^ (3 * e) ∣ r * M ^ 3 := by
        rw [mul_comm 3 e, pow_mul]
        exact (pow_dvd_pow_of_dvd hPe_M 3).trans (dvd_mul_left _ _)
      exact pow_sub_dvd_hasseDeriv_of_pow_dvd h3e 3
    have hN4_dvd : P ^ (3 * e - 4) ∣ Polynomial.hasseDeriv 4 Ft0 := by
      have h3e : P ^ (3 * e) ∣ Ft0 := by
        rw [mul_comm 3 e, pow_mul]
        exact (pow_dvd_pow_of_dvd hPe_M 3).trans (dvd_mul_left _ _)
      exact pow_sub_dvd_hasseDeriv_of_pow_dvd h3e 4
    refine dvd_mul_of_dvd_right (dvd_add (dvd_add ?_ ?_) ?_) (X ^ 3)
    · rw [show 6 * e = (2 * e) * 3 by ring, pow_mul]
      exact pow_dvd_pow_of_dvd hP2e_N2 3
    · have hmul : P ^ ((2 * e + 2) + 2 * e + (3 * e - 3)) ∣ N1 * N2 * N3 := by
        rw [pow_add, pow_add]
        exact mul_dvd_mul (mul_dvd_mul hN1_dvd hP2e_N2) hN3_dvd
      exact (pow_dvd_pow P (by omega : 6 * e ≤ (2 * e + 2) + 2 * e + (3 * e - 3))).trans hmul
    · have hmul : P ^ (2 * (2 * e + 2) + (3 * e - 4)) ∣ N1 ^ 2 * Polynomial.hasseDeriv 4 Ft0 := by
        rw [pow_add, mul_comm 2 (2 * e + 2), pow_mul]
        exact mul_dvd_mul (pow_dvd_pow_of_dvd hN1_dvd 2) hN4_dvd
      exact (pow_dvd_pow P (by omega : 6 * e ≤ 2 * (2 * e + 2) + (3 * e - 4))).trans hmul
  -- Step 2: Deduce `M_pow ^ 6 ∣ U4_0`.
  have hcop_f0_M : IsCoprime f0 M := isCoprime_of_dvd_sub hcop_rM ⟨fourPowComp w0, by simp [f0]⟩
  have hcop_Mpow_f0 : IsCoprime M_pow f0 :=
    (isCoprime_of_dvd_right hcop_f0_M hMpow_dvd_M).symm
  have hcop_Mpow_Msqf : IsCoprime M_pow M_sqf := (isCoprime_sqfPart_powPart M).symm
  have hcop_Mpow_QgT : IsCoprime M_pow QgT :=
    (isCoprime_of_dvd_right hcop_gM hMpow_dvd_M).symm
  have hMpow6_dvd_U40 : M_pow ^ 6 ∣ U4_0 := by
    have h6_A4 : M_pow ^ 6 ∣ A4 := by
      have h1 : M_pow ^ 6 ∣ M_pow ^ 7 := pow_dvd_pow M_pow (by decide)
      exact (h1.trans (dvd_mul_left _ _)).trans (dvd_mul_right _ _)
    have h6_sub : M_pow ^ 6 ∣ f0 * M_sqf ^ 7 * QgT ^ 2 * U4_0 - N0 := h6_A4.trans hU4_0'
    have h6_prod : M_pow ^ 6 ∣ f0 * M_sqf ^ 7 * QgT ^ 2 * U4_0 := by
      have := dvd_add h6_sub hMpow6_dvd_N0
      simpa [sub_add_cancel] using this
    have hcop6 : IsCoprime (M_pow ^ 6) (f0 * M_sqf ^ 7 * QgT ^ 2) :=
      ((hcop_Mpow_f0.mul_right (hcop_Mpow_Msqf.pow_right)).mul_right hcop_Mpow_QgT.pow_right).pow_left
    exact hcop6.dvd_of_dvd_mul_left h6_prod
  -- Step 3: Show `A4 ∣ (f_w - f0) * U4_0`.
  have hQb2_dvd_wdiff : QbT ^ 2 ∣ fourPowComp (w0 + Q_fr * v) - fourPowComp w0 :=
    comp_X_sq_sq_dvd_fourPowComp_sub hQ_dvd
  have hA4_dvd_fdiff_U40 : A4 ∣ (f_w - f0) * U4_0 := by
    have hfdiff : f_w - f0 = M * (fourPowComp (w0 + Q_fr * v) - fourPowComp w0) := by
      simp only [f_w, f0]; ring
    have hMpow_Qb2 : M_pow * QbT ^ 2 ∣ f_w - f0 := by
      rw [hfdiff]
      exact mul_dvd_mul hMpow_dvd_M hQb2_dvd_wdiff
    have h7 : M_pow ^ 7 * QbT ^ 2 ∣ (f_w - f0) * U4_0 := by
      have hmul := mul_dvd_mul hMpow_Qb2 hMpow6_dvd_U40
      have heq : M_pow * QbT ^ 2 * M_pow ^ 6 = M_pow ^ 7 * QbT ^ 2 := by ring
      rwa [heq] at hmul
    obtain ⟨q, hq⟩ := h7
    refine ⟨C ((c ^ 2)⁻¹) * q, ?_⟩
    rw [hq, show A4 = C (c ^ 2) * M_pow ^ 7 * QbT ^ 2 from rfl]
    have hc2 : C (c ^ 2) * C ((c ^ 2)⁻¹) = 1 := by
      rw [← map_mul, mul_inv_cancel₀ (pow_ne_zero 2 hc), map_one]
    linear_combination (M_pow ^ 7 * QbT ^ 2 * q) * hc2.symm
  -- Step 4: Show `M_pow ^ 3 ∣ hasseDeriv 4 Ftw - hasseDeriv 4 Ft0`, hence `A4 ∣ Nw - N0`.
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
    have hP4_wdiff : P ^ 4 ∣ fourPowComp (w0 + Q_fr * v) - fourPowComp w0 := by
      have hP2_Qb : P ^ 2 ∣ QbT := hP2_dvd P (hs2_pr P hP) (hP_dvd_Mpow P hP)
      exact (show P ^ 4 ∣ QbT ^ 2 by rw [show 4 = 2 * 2 by decide, pow_mul]; exact pow_dvd_pow_of_dvd hP2_Qb 2).trans hQb2_dvd_wdiff
    refine Finset.dvd_sum fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    have h1 : P ^ (4 * e - p.1) ∣ Polynomial.hasseDeriv p.1 (M ^ 4) :=
      pow_sub_dvd_hasseDeriv_of_pow_dvd hP4e_M4 p.1
    have h2 : P ^ (4 - p.2) ∣ Polynomial.hasseDeriv p.2 (fourPowComp (w0 + Q_fr * v) - fourPowComp w0) :=
      pow_sub_dvd_hasseDeriv_of_pow_dvd hP4_wdiff p.2
    have hmul : P ^ ((4 * e - p.1) + (4 - p.2)) ∣
        Polynomial.hasseDeriv p.1 (M ^ 4) *
          Polynomial.hasseDeriv p.2 (fourPowComp (w0 + Q_fr * v) - fourPowComp w0) := by
      rw [pow_add]; exact mul_dvd_mul h1 h2
    exact (pow_dvd_pow P (by omega : 3 * e ≤ (4 * e - p.1) + (4 - p.2))).trans hmul
  have hA4_dvd_Ndiff : A4 ∣ Nw - N0 := by
    have hNdiff : Nw - N0 = X ^ 3 * N1 ^ 2 * (Polynomial.hasseDeriv 4 Ftw - Polynomial.hasseDeriv 4 Ft0) := by
      simp only [Nw, N0]; ring
    rw [hNdiff]
    have hN1sq : C (c ^ 2) * M_pow ^ 4 * QbT ^ 2 ∣ N1 ^ 2 := by
      have hN1_eq : N1 = M ^ 2 * (C c * QgT * QbT) := by
        rw [show N1 = Polynomial.hasseDeriv 1 (r * M ^ 3) from rfl, hasseDeriv_one_mul_cube,
          hQT2_eq]
      rw [hN1_eq]
      refine ⟨M_sqf ^ 4 * QgT ^ 2, ?_⟩
      have hMfact : M = M_sqf * M_pow := (sqfPart_mul_powPart hM).symm
      rw [hMfact, map_pow]; ring
    have hmul := mul_dvd_mul hN1sq hMpow3_dvd_N4diff
    have heq : C (c ^ 2) * M_pow ^ 4 * QbT ^ 2 * M_pow ^ 3 = A4 := by
      simp only [A4]; ring
    rw [heq] at hmul
    exact hmul.trans (by rw [mul_assoc]; exact dvd_mul_left _ _)
  -- Step 5: Conclude `A4 ∣ U4 - U4_0`, hence `resInfty U4 A4 = resInfty U4_0 A4`.
  have hcop_fw_M : IsCoprime f_w M :=
    isCoprime_of_dvd_sub hcop_rM ⟨fourPowComp (w0 + Q_fr * v), by simp [f_w]⟩
  have hcop_fw_QbT : IsCoprime f_w QbT := by
    have hQb1 : QbT ∣ f_w - f0 := by
      have hfdiff : f_w - f0 = M * (fourPowComp (w0 + Q_fr * v) - fourPowComp w0) := by
        simp only [f_w, f0]; ring
      rw [hfdiff]
      exact ((dvd_pow_self QbT (by decide : 2 ≠ 0)).trans hQb2_dvd_wdiff).trans (dvd_mul_left _ _)
    exact isCoprime_of_dvd_sub hcop0_b hQb1
  have hcop_A4_rhs : IsCoprime A4 (f_w * M_sqf ^ 7 * QgT ^ 2) := by
    have hcop_c : IsCoprime (C (c ^ 2)) (f_w * M_sqf ^ 7 * QgT ^ 2) :=
      (isCoprime_C_right (pow_ne_zero 2 hc) _).symm
    have hcop_Mpow : IsCoprime (M_pow ^ 7) (f_w * M_sqf ^ 7 * QgT ^ 2) := by
      have h1 : IsCoprime M_pow f_w :=
        (isCoprime_of_dvd_right hcop_fw_M hMpow_dvd_M).symm
      exact ((h1.mul_right hcop_Mpow_Msqf.pow_right).mul_right hcop_Mpow_QgT.pow_right).pow_left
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

/-- Local residue evaluation at `Q_good(X^2)^2` in the `M`-twisted fibre, via
`resInfty_local_pole_order_4` applied to `P = (f_w * M ^ 3).map ι`. -/
private lemma resInfty_Q_good_twisted {F L : Type*} [Field F] [CharP F 2] [Field L] [Algebra F L]
    {r M Q_good Q_bad w U3 : F[X]} {c : F}
    (hc : c ≠ 0)
    (hQT2_eq : M * Polynomial.derivative r + Polynomial.derivative M * r =
      C c * Q_good.comp (X ^ 2) * Q_bad.comp (X ^ 2))
    (hcop_gb : IsCoprime Q_good Q_bad)
    (hcop_gM : IsCoprime (Q_good.comp (X ^ 2)) M)
    {rootsG : Finset L}
    (hsplitG : Q_good.map (algebraMap F L) = ∏ β ∈ rootsG, (X - C β))
    {t₀ u_val γ_val : L → L}
    (ht₀ : ∀ β ∈ rootsG, (t₀ β) ^ 2 = β)
    (hu : ∀ β ∈ rootsG, (u_val β) ^ 2 =
      r.eval₂ (algebraMap F L) (t₀ β) / M.eval₂ (algebraMap F L) (t₀ β))
    (hγ : ∀ β ∈ rootsG, (γ_val β) ^ 2 =
      ((Polynomial.hasseDeriv 2 (r * M ^ 3)).eval₂ (algebraMap F L) (t₀ β)) ^ 3 /
        (((Polynomial.hasseDeriv 3 (r * M ^ 3)).eval₂ (algebraMap F L) (t₀ β)) ^ 2 *
          (M.eval₂ (algebraMap F L) (t₀ β)) ^ 4))
    (hw_ne : ∀ β ∈ rootsG, w.eval₂ (algebraMap F L) β + u_val β ≠ 0)
    (hU3 : (Q_good.comp (X ^ 2)) ^ 2 ∣
      (r + M * fourPowComp w) * M ^ 7 * (C c * Q_bad.comp (X ^ 2)) ^ 2 * U3 -
        X ^ 3 * (Polynomial.hasseDeriv 2 ((r + M * fourPowComp w) * M ^ 3) ^ 3 +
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
    algebraMap F L (resInfty U3 ((Q_good.comp (X ^ 2)) ^ 2)) =
      (∑ β ∈ rootsG, γ_val β / (w.eval₂ (algebraMap F L) β + u_val β)) ^ 2 + (y_S ^ 2 + y_S) := by
  classical
  have : CharP L 2 := charP_two_of_algebra' F
  let ι : F →+* L := algebraMap F L
  set f_w := r + M * fourPowComp w
  set Ftw := f_w * M ^ 3
  set N1 := Polynomial.hasseDeriv 1 (r * M ^ 3)
  set N2 := Polynomial.hasseDeriv 2 (r * M ^ 3)
  set N3 := Polynomial.hasseDeriv 3 (r * M ^ 3)
  set N12 := X ^ 3 * (N2 ^ 3 + N1 * N2 * N3)
  -- Strip the `N1^2 * N4` term from `hU3` since `(Q_good.comp (X^2))^2 ∣ N1^2`.
  have hN1_eq : N1 = M ^ 2 * (C c * Q_good.comp (X ^ 2) * Q_bad.comp (X ^ 2)) := by
    rw [show N1 = Polynomial.hasseDeriv 1 (r * M ^ 3) from rfl, hasseDeriv_one_mul_cube, hQT2_eq]
  have hU3_main : (Q_good.comp (X ^ 2)) ^ 2 ∣
      f_w * M ^ 7 * (C c * Q_bad.comp (X ^ 2)) ^ 2 * U3 - N12 := by
    have hU3' : (Q_good.comp (X ^ 2)) ^ 2 ∣
        f_w * M ^ 7 * (C c * Q_bad.comp (X ^ 2)) ^ 2 * U3 -
          (N12 + X ^ 3 * N1 ^ 2 * Polynomial.hasseDeriv 4 Ftw) := by
      have heq : X ^ 3 * (N2 ^ 3 + N1 * N2 * N3 + N1 ^ 2 * Polynomial.hasseDeriv 4 Ftw) =
          N12 + X ^ 3 * N1 ^ 2 * Polynomial.hasseDeriv 4 Ftw := by simp only [N12]; ring
      rw [← heq]
      simpa only [f_w, Ftw, N1, N2, N3,
        hasseDeriv_mul_cube_add_fourPowComp r M w (Or.inl rfl),
        hasseDeriv_mul_cube_add_fourPowComp r M w (Or.inr (Or.inl rfl)),
        hasseDeriv_mul_cube_add_fourPowComp r M w (Or.inr (Or.inr rfl))] using hU3
    have hQg2_N12 : (Q_good.comp (X ^ 2)) ^ 2 ∣ X ^ 3 * N1 ^ 2 * Polynomial.hasseDeriv 4 Ftw := by
      have hd1 : Q_good.comp (X ^ 2) ∣ N1 := by
        rw [hN1_eq]; exact ⟨M ^ 2 * C c * Q_bad.comp (X ^ 2), by ring⟩
      exact ((pow_dvd_pow_of_dvd hd1 2).trans (dvd_mul_left _ _)).trans (dvd_mul_right _ _)
    have hsum := dvd_add hU3' hQg2_N12
    have hident : f_w * M ^ 7 * (C c * Q_bad.comp (X ^ 2)) ^ 2 * U3 -
        (N12 + X ^ 3 * N1 ^ 2 * Polynomial.hasseDeriv 4 Ftw) +
        X ^ 3 * N1 ^ 2 * Polynomial.hasseDeriv 4 Ftw =
        f_w * M ^ 7 * (C c * Q_bad.comp (X ^ 2)) ^ 2 * U3 - N12 := by ring
    rwa [hident] at hsum
  -- Factor `((Q_good.comp (X^2))^2).map ι = ∏ β ∈ rootsG, (X - C (t₀ β)) ^ 4`.
  have hQg_comp_map : (Q_good.comp (X ^ 2)).map ι = ∏ β ∈ rootsG, (X - C (t₀ β)) ^ 2 := by
    rw [Polynomial.map_comp, hsplitG, Polynomial.map_pow, Polynomial.map_X, Polynomial.prod_comp]
    refine Finset.prod_congr rfl fun β hβ ↦ ?_
    rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, CharTwo.sub_eq_add,
      CharTwo.sub_eq_add, CharTwo.add_sq, ← map_pow, ht₀ β hβ]
  have hQg2_map : ((Q_good.comp (X ^ 2)) ^ 2).map ι = ∏ β ∈ rootsG, (X - C (t₀ β)) ^ 4 := by
    rw [Polynomial.map_pow, hQg_comp_map, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun β _ ↦ by ring
  have ht₀_inj : Set.InjOn t₀ rootsG := fun β₁ hβ₁ β₂ hβ₂ heq ↦ by
    calc β₁ = (t₀ β₁) ^ 2 := (ht₀ β₁ hβ₁).symm
      _ = (t₀ β₂) ^ 2 := by rw [heq]
      _ = β₂ := ht₀ β₂ hβ₂
  have hcop4 : (rootsG : Set L).Pairwise (fun β₁ β₂ ↦
      IsCoprime ((X - C (t₀ β₁)) ^ 4) ((X - C (t₀ β₂)) ^ 4)) := fun β₁ hβ₁ β₂ hβ₂ hne ↦
    (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun h ↦ hne (ht₀_inj hβ₁ hβ₂ h)))).pow_left.pow_right
  have hU_exists : ∀ β ∈ rootsG, ∃ U : L[X],
      (X - C (t₀ β)) ^ 4 ∣ (∏ γ ∈ rootsG.erase β, (X - C (t₀ γ)) ^ 4) * U - U3.map ι := by
    intro β hβ
    have hcop_β : IsCoprime ((X - C (t₀ β)) ^ 4) (∏ γ ∈ rootsG.erase β, (X - C (t₀ γ)) ^ 4) :=
      IsCoprime.prod_right fun γ hγ ↦
        hcop4 hβ (Finset.mem_of_mem_erase hγ) (Finset.ne_of_mem_erase hγ).symm
    obtain ⟨a, b, hab⟩ := hcop_β
    refine ⟨b * U3.map ι, -(a * U3.map ι), ?_⟩
    have hmul := congrArg (· * U3.map ι) hab
    linear_combination hmul
  let U : L → L[X] := fun β ↦ if hβ : β ∈ rootsG then (hU_exists β hβ).choose else 0
  have hU_spec : ∀ β ∈ rootsG,
      (X - C (t₀ β)) ^ 4 ∣ (∏ γ ∈ rootsG.erase β, (X - C (t₀ γ)) ^ 4) * U β - U3.map ι :=
    fun β hβ ↦ by simpa only [U, hβ, ↓reduceDIte] using (hU_exists β hβ).choose_spec
  have hpf : algebraMap F L (resInfty U3 ((Q_good.comp (X ^ 2)) ^ 2)) =
      ∑ β ∈ rootsG, resInfty (U β) ((X - C (t₀ β)) ^ 4) := by
    rw [← resInfty_map ι, hQg2_map]
    exact resInfty_partial_fraction_finset rootsG (fun β ↦ (X - C (t₀ β)) ^ 4) U (U3.map ι)
      (fun β _ ↦ ((Polynomial.monic_X_sub_C (t₀ β)).pow 4).ne_zero) hcop4 hU_spec
  -- Evaluate each local term via `resInfty_local_pole_order_4` applied to `P = Ftw.map ι`.
  have hterm : ∀ β ∈ rootsG,
      resInfty (U β) ((X - C (t₀ β)) ^ 4) =
        (γ_val β / (w.eval₂ ι β + u_val β)) ^ 2 +
          ((t₀ β * (N2.eval₂ ι (t₀ β)) ^ 2 / (N3.eval₂ ι (t₀ β) * Ftw.eval₂ ι (t₀ β))) ^ 2 +
            t₀ β * (N2.eval₂ ι (t₀ β)) ^ 2 / (N3.eval₂ ι (t₀ β) * Ftw.eval₂ ι (t₀ β))) := by
    intro β hβ
    set P : L[X] := Ftw.map ι
    set S_er : L[X] := ∏ γ ∈ rootsG.erase β, (X - C (t₀ γ)) ^ 2
    set Q : L[X] := (M ^ 2 * C c * Q_bad.comp (X ^ 2)).map ι * S_er
    have hP1 : Polynomial.hasseDeriv 1 P = (X - C (t₀ β)) ^ 2 * Q := by
      have h1 : Polynomial.hasseDeriv 1 Ftw = M ^ 2 * C c * Q_bad.comp (X ^ 2) * Q_good.comp (X ^ 2) := by
        rw [hasseDeriv_mul_cube_add_fourPowComp r M w (Or.inl rfl),
          show Polynomial.hasseDeriv 1 (r * M ^ 3) = N1 from rfl, hN1_eq]
        ring
      rw [show P = Ftw.map ι from rfl, Polynomial.hasseDeriv_map, h1, Polynomial.map_mul,
        hQg_comp_map, ← Finset.mul_prod_erase rootsG (fun γ ↦ (X - C (t₀ γ)) ^ 2) hβ]
      simp only [Q]; ring
    have hM_ne : M.eval₂ ι (t₀ β) ≠ 0 := by
      obtain ⟨a, b, hab⟩ := hcop_gM
      have hQg0 : (Q_good.comp (X ^ 2)).eval₂ ι (t₀ β) = 0 := by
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
      dsimp only [ι] at hM_ne ⊢
      field_simp [hM_ne]
      ring
    have hP0 : P.eval (t₀ β) ≠ 0 := by
      rw [hP_eval]
      exact mul_ne_zero (pow_ne_zero 4 hM_ne) (pow_ne_zero 2 (hw_ne β hβ))
    -- Show `(hasseDeriv 3 P).eval (t₀ β) ≠ 0`.
    have hP3 : (Polynomial.hasseDeriv 3 P).eval (t₀ β) ≠ 0 := by
      have h3_eq : Polynomial.hasseDeriv 3 P = N3.map ι := by
        rw [show P = Ftw.map ι from rfl, Polynomial.hasseDeriv_map,
          hasseDeriv_mul_cube_add_fourPowComp r M w (Or.inr (Or.inr rfl))]
      rw [h3_eq, Polynomial.eval_map]
      have hN3_form := hasseDeriv_three_mul_cube r M
      have hQT2_comp : M * Polynomial.derivative r + Polynomial.derivative M * r =
          (C c * Q_good * Q_bad).comp (X ^ 2) := by
        rw [hQT2_eq, Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.C_comp]
      have hQg0 : (Q_good.map ι).eval β = 0 := by
        rw [hsplitG, Polynomial.eval_prod]
        exact Finset.prod_eq_zero hβ (by simp)
      have hQT2_0 : (M * Polynomial.derivative r + Polynomial.derivative M * r).eval₂ ι (t₀ β) = 0 := by
        have hQg0' : Q_good.eval₂ ι β = 0 := by rwa [← Polynomial.eval_map]
        rw [hQT2_comp, Polynomial.eval₂_comp, Polynomial.eval₂_pow, Polynomial.eval₂_X, ht₀ β hβ,
          Polynomial.eval₂_mul, Polynomial.eval₂_mul, hQg0', mul_zero, zero_mul]
      have hN3_ev : N3.eval₂ ι (t₀ β) =
          (M.eval₂ ι (t₀ β)) ^ 2 * (ι c * (Polynomial.derivative (Q_good.map ι)).eval β * Q_bad.eval₂ ι β) := by
        rw [show N3 = Polynomial.hasseDeriv 3 (r * M ^ 3) from rfl, hN3_form,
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
        rw [hsplitG, Polynomial.derivative_prod_finset, Polynomial.eval_finsetSum,
          Finset.sum_eq_single β]
        · simp only [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
            sub_zero, mul_one, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C]
          rw [Finset.prod_ne_zero_iff]
          intro γ hγ
          exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hγ).symm
        · intro γ _ hγβ
          rw [Polynomial.eval_mul, Polynomial.eval_prod]
          have hβ_er : β ∈ rootsG.erase γ := Finset.mem_erase.mpr ⟨hγβ.symm, hβ⟩
          rw [Finset.prod_eq_zero hβ_er (by simp), zero_mul]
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
    -- Show `(X - C (t₀ β)) ^ 4 ∣ P * Q ^ 2 * U β - N12(P)`.
    have hU_local : (X - C (t₀ β)) ^ 4 ∣
        P * Q ^ 2 * U β - X ^ 3 * (Polynomial.hasseDeriv 2 P ^ 3 +
          Polynomial.hasseDeriv 1 P * Polynomial.hasseDeriv 2 P * Polynomial.hasseDeriv 3 P) := by
      have hN12_eq : X ^ 3 * (Polynomial.hasseDeriv 2 P ^ 3 +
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
      have hU3_map : ((Q_good.comp (X ^ 2)) ^ 2).map ι ∣
          (f_w * M ^ 7 * (C c * Q_bad.comp (X ^ 2)) ^ 2).map ι * U3.map ι - N12.map ι := by
        have hm := Polynomial.map_dvd ι hU3_main
        simpa only [Polynomial.map_sub, Polynomial.map_mul] using hm
      have hX4_dvd : (X - C (t₀ β)) ^ 4 ∣ ((Q_good.comp (X ^ 2)) ^ 2).map ι := by
        rw [hQg2_map]; exact Finset.dvd_prod_of_mem _ hβ
      have h1 : (X - C (t₀ β)) ^ 4 ∣
          (f_w * M ^ 7 * (C c * Q_bad.comp (X ^ 2)) ^ 2).map ι * U3.map ι - N12.map ι :=
        hX4_dvd.trans hU3_map
      have hPQ2_eq : P * Q ^ 2 =
          (f_w * M ^ 7 * (C c * Q_bad.comp (X ^ 2)) ^ 2).map ι *
            ∏ γ ∈ rootsG.erase β, (X - C (t₀ γ)) ^ 4 := by
        have hS_er2 : S_er ^ 2 = ∏ γ ∈ rootsG.erase β, (X - C (t₀ γ)) ^ 4 := by
          rw [show S_er = ∏ γ ∈ rootsG.erase β, (X - C (t₀ γ)) ^ 2 from rfl, ← Finset.prod_pow]
          refine Finset.prod_congr rfl fun γ _ ↦ by ring
        simp only [P, Ftw, Q, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C]
        rw [mul_pow, hS_er2]
        ring
      have h2 : (X - C (t₀ β)) ^ 4 ∣
          (f_w * M ^ 7 * (C c * Q_bad.comp (X ^ 2)) ^ 2).map ι *
            ((∏ γ ∈ rootsG.erase β, (X - C (t₀ γ)) ^ 4) * U β - U3.map ι) :=
        dvd_mul_of_dvd_right (hU_spec β hβ) _
      have hident : P * Q ^ 2 * U β - N12.map ι =
          (f_w * M ^ 7 * (C c * Q_bad.comp (X ^ 2)) ^ 2).map ι *
            ((∏ γ ∈ rootsG.erase β, (X - C (t₀ γ)) ^ 4) * U β - U3.map ι) +
            ((f_w * M ^ 7 * (C c * Q_bad.comp (X ^ 2)) ^ 2).map ι * U3.map ι - N12.map ι) := by
        rw [hPQ2_eq]; ring
      rw [hident]
      exact dvd_add h2 h1
    rw [resInfty_local_pole_order_4 hP1 hP0 hP3 hU_local]
    have hP2_ev : (Polynomial.hasseDeriv 2 P).eval (t₀ β) = N2.eval₂ ι (t₀ β) := by
      rw [show P = Ftw.map ι from rfl, Polynomial.hasseDeriv_map,
        hasseDeriv_mul_cube_add_fourPowComp r M w (Or.inr (Or.inl rfl)), Polynomial.eval_map]
    have hP3_ev : (Polynomial.hasseDeriv 3 P).eval (t₀ β) = N3.eval₂ ι (t₀ β) := by
      rw [show P = Ftw.map ι from rfl, Polynomial.hasseDeriv_map,
        hasseDeriv_mul_cube_add_fourPowComp r M w (Or.inr (Or.inr rfl)), Polynomial.eval_map]
    have hP0_ev : P.eval (t₀ β) = Ftw.eval₂ ι (t₀ β) := by
      rw [show P = Ftw.map ι from rfl, Polynomial.eval_map]
    rw [hP2_ev, hP3_ev, hP0_ev]
    congr 1
    rw [← hP0_ev, hP_eval, div_pow, hγ β hβ, div_div, mul_assoc]
  rw [hpf, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← CharTwo.sum_sq, ← CharTwo.sum_sq]

open Classical in
/-- **Evaluation of `resInfty U1 f + resInfty U2 (sqfPart M ^ 7)` in terms of
`delta2Roots (f * oddMultPart M)`**:
Separates the residue at `f * (sqfPart M)^7` into `delta2Roots` of `f * oddMultPart M`,
a constant frozen along the sub-fibre `f_w = r + M * fourPowComp (w0 + Q_fr * v)`,
and an explicit Frobenius-invariant Artin–Schreier term `y_M ^ 2 + y_M`. -/
private lemma resInfty_f_add_Msqf_twisted {F L : Type*} [Field F] [PerfectField F] [CharP F 2]
    [Field L] [Algebra F L] [IsAlgClosed L]
    {r M Q_bad Q_fr w0 v U1 U2 : F[X]}
    (hM : M.Monic) (hcop_rM : IsCoprime r M)
    (hP2_dvd : ∀ P ∈ primes F, P ∣ powPart M → P ^ 2 ∣ Q_bad.comp (X ^ 2))
    (hQ_dvd : Q_bad ∣ Q_fr)
    {f_w : F[X]} (hf_eq : f_w = r + M * fourPowComp (w0 + Q_fr * v))
    (hfw_mon : f_w.Monic) (hfw_sep : f_w.Separable)
    {α : Fin f_w.natDegree → L}
    (hsplit_f : f_w.map (algebraMap F L) = ∏ i : Fin f_w.natDegree, (X - C (α i)))
    {γ_odd : Fin (oddMultPart M).natDegree → L}
    (hsplit_Modd : (oddMultPart M).map (algebraMap F L) =
      ∏ j : Fin (oddMultPart M).natDegree, (X - C (γ_odd j)))
    (hU1 : f_w ∣ M ^ 3 * (Polynomial.hasseDeriv 1 (f_w * M ^ 3)) ^ 2 * U1 -
      X ^ 3 * (Polynomial.hasseDeriv 2 (f_w * M ^ 3) ^ 3 +
        Polynomial.hasseDeriv 1 (f_w * M ^ 3) * Polynomial.hasseDeriv 2 (f_w * M ^ 3) *
          Polynomial.hasseDeriv 3 (f_w * M ^ 3) +
        Polynomial.hasseDeriv 1 (f_w * M ^ 3) ^ 2 * Polynomial.hasseDeriv 4 (f_w * M ^ 3)))
    (hU2 : (sqfPart M) ^ 7 ∣
      f_w * (powPart M) ^ 7 *
        (M * Polynomial.derivative f_w + Polynomial.derivative M * f_w) ^ 2 * U2 -
      X ^ 3 * (Polynomial.hasseDeriv 2 (f_w * M ^ 3) ^ 3 +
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
  classical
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
  set N := X ^ 3 * (N2 ^ 3 + N1 * N2 * N3 + N1 ^ 2 * N4)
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
  -- `rootsModd` is the disjoint union of `rootsMsqf` and `rootsMpowOdd`, and equals `Finset.univ.image γ_odd`.
  have hroots_disj : Disjoint rootsMsqf rootsMpowOdd := by
    rw [Finset.disjoint_left]
    intro γ h1 h2
    have hev1 : M_sqf.eval₂ ι γ = 0 := by
      rw [← Polynomial.eval_map, hsplit_Msqf.1, Polynomial.eval_prod]
      exact Finset.prod_eq_zero h1 (by simp)
    have hev2 : M_powOdd.eval₂ ι γ = 0 := by
      rw [← Polynomial.eval_map, hsplit_MpowOdd_fs.1, Polynomial.eval_prod]
      exact Finset.prod_eq_zero h2 (by simp)
    obtain ⟨a, b, hab⟩ := hcop_sqf_powOdd
    have hev := congrArg (Polynomial.eval₂ ι γ) hab
    dsimp only [M_sqf, M_powOdd] at hev1 hev2
    simp [hev1, hev2] at hev
  have hroots_union : rootsModd = rootsMsqf ∪ rootsMpowOdd := by
    ext γ
    simp only [rootsModd, rootsMsqf, rootsMpowOdd, M_odd, M_sqf, M_powOdd, Finset.mem_union,
      Multiset.mem_toFinset,
      Polynomial.mem_roots (hModd_mon.map ι).ne_zero,
      Polynomial.mem_roots ((sqfPart_monic M).map ι).ne_zero,
      Polynomial.mem_roots (hMpowOdd_mon.map ι).ne_zero,
      Polynomial.IsRoot, Polynomial.eval_map]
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
    intro i γ hγ heq
    subst heq
    have hf0 : f_w.eval₂ ι (α i) = 0 := by
      rw [← Polynomial.eval_map, hsplit_f, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    have hM0 : M.eval₂ ι (α i) = 0 := by
      have hModd0 : M_odd.eval₂ ι (α i) = 0 := by
        rw [← Polynomial.eval_map, hsplit_Modd_fs.1, Polynomial.eval_prod]
        exact Finset.prod_eq_zero hγ (by simp)
      rw [← hM_odd_half, Polynomial.eval₂_mul, hModd0, zero_mul]
    obtain ⟨a, b, hab⟩ := hcop_fw_M
    have hev := congrArg (Polynomial.eval₂ ι (α i)) hab
    simp [hf0, hM0] at hev
  -- Part A: Compute `ι (resInfty U1 f_w)`.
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
          Polynomial.derivative_mul]
        simp [hf_root, Polynomial.eval₂_pow]
      have hU1_ev : (M.eval₂ ι (α i)) ^ 3 * (N1.eval₂ ι (α i)) ^ 2 * U1.eval₂ ι (α i) =
          N.eval₂ ι (α i) := by
        obtain ⟨k, hk⟩ := hU1
        have hev := congrArg (Polynomial.eval₂ ι (α i)) hk
        simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow, hf_root,
          zero_mul] at hev
        exact sub_eq_zero.mp hev
      have hratio : U1.eval₂ ι (α i) / (Polynomial.derivative f_w).eval₂ ι (α i) =
          N.eval₂ ι (α i) / (N1.eval₂ ι (α i)) ^ 3 := by
        have hN1_ne : N1.eval₂ ι (α i) ≠ 0 := by
          rw [hN1_ev]; exact mul_ne_zero hfd_ne (pow_ne_zero 3 hM_ne)
        rw [← hU1_ev]
        field_simp [hfd_ne, hN1_ne, hM_ne]
        rw [hN1_ev]; ring
      rw [hratio]
      set H_i : L[X] := (∏ j ∈ Finset.univ.erase i, (X - C (α j))) * (M.map ι) ^ 3
      have hFt_eq : Ftw.map ι = (X - C (α i)) * H_i := by
        rw [show Ftw = f_w * M ^ 3 from rfl, Polynomial.map_mul, Polynomial.map_pow, hsplit_f,
          ← Finset.mul_prod_erase Finset.univ (fun j ↦ X - C (α j)) (Finset.mem_univ i)]
        simp only [H_i]; ring
      have hHi_ne : H_i.eval (α i) ≠ 0 := by
        rw [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_map]
        refine mul_ne_zero ?_ (pow_ne_zero 3 hM_ne)
        rw [Finset.prod_ne_zero_iff]
        intro j hj
        simp [sub_ne_zero.mpr (fun h ↦ (Finset.ne_of_mem_erase hj).symm (hinj_α h))]
      have hNev : N.eval₂ ι (α i) / (N1.eval₂ ι (α i)) ^ 3 = (α i) ^ 3 * hasseP3 H_i (α i) := by
        have h := eval_N_div_N1_cube_at_simple_root hHi_ne
        rw [← hFt_eq] at h
        simpa only [N, N1, N2, N3, N4, ← Polynomial.eval_map, Polynomial.map_mul,
          Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
          ← Polynomial.hasseDeriv_map] using h
      rw [hNev]
      have hprod_ne : (∏ j ∈ Finset.univ.erase i, (X - C (α j))).eval (α i) ≠ 0 := by
        rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
        intro j hj
        simp [sub_ne_zero.mpr (fun h ↦ (Finset.ne_of_mem_erase hj).symm (hinj_α h))]
      have hM_map_ne : (M.map ι).eval (α i) ≠ 0 := by rwa [Polynomial.eval_map]
      have hM3_ne : ((M.map ι) ^ 3).eval (α i) ≠ 0 := by
        simpa [Polynomial.eval_pow] using pow_ne_zero 3 hM_map_ne
      have hModd_ne : (M_odd.map ι).eval (α i) ≠ 0 := by
        intro h0
        apply hM_map_ne
        rw [← hM_odd_half, Polynomial.map_mul, Polynomial.eval_mul, h0, zero_mul]
      have hMhalf_ne : (M_half.map ι).eval (α i) ≠ 0 := by
        intro h0
        apply hM_map_ne
        rw [← hM_odd_half, Polynomial.map_mul, Polynomial.map_pow, Polynomial.eval_mul,
          Polynomial.eval_pow, h0, zero_pow (by decide : 2 ≠ 0), mul_zero]
      have hP3_M : hasseP3 (M.map ι) (α i) = ∑ γ ∈ rootsModd, (α i + γ)⁻¹ ^ 3 := by
        rw [← hM_odd_half, Polynomial.map_mul, Polynomial.map_pow,
          hasseP3_mul hModd_ne (by simpa [Polynomial.eval_pow] using pow_ne_zero 2 hMhalf_ne),
          hasseP3_sq hMhalf_ne, add_zero, hsplit_Modd_fs.1]
        exact hasseP3_prod_X_sub_C rootsModd (fun γ ↦ γ) (fun γ hγ ↦ hα_ne_γ i γ hγ)
      rw [show H_i = (∏ j ∈ Finset.univ.erase i, (X - C (α j))) * (M.map ι) ^ 3 from rfl,
        hasseP3_mul hprod_ne hM3_ne, hasseP3_cube hM_map_ne, hP3_M,
        hasseP3_prod_X_sub_C (Finset.univ.erase i) α
          (fun j hj h ↦ (Finset.ne_of_mem_erase hj).symm (hinj_α h)),
        mul_add]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ _ ↦ by rw [inv_pow, div_eq_mul_inv]
    rw [Finset.sum_congr rfl (fun i _ ↦ htermA i), Finset.sum_add_distrib]
    congr 1
    -- Sum `∑ i, α i ^ 3 * ∑ j ≠ i, (α i + α j)⁻¹ ^ 3 = C(n, 2) + delta2Roots α` (as in BerlekampSwan).
    let n := f_w.natDegree
    have h1 : (∑ i : Fin n, (α i) ^ 3 * ∑ j ∈ Finset.univ.erase i, ((α i + α j)⁻¹) ^ 3) =
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2),
          (α p.1) ^ 3 / (α p.1 + α p.2) ^ 3 := by
      calc (∑ i : Fin n, (α i) ^ 3 * ∑ j ∈ Finset.univ.erase i, ((α i + α j)⁻¹) ^ 3)
          = ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (α i) ^ 3 / (α i + α j) ^ 3 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by rw [inv_pow, div_eq_mul_inv]
        _ = ∑ p ∈ Finset.univ.sigma (fun i : Fin n ↦ Finset.univ.erase i),
              (α p.1) ^ 3 / (α p.1 + α p.2) ^ 3 := by rw [Finset.sum_sigma]
        _ = ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2),
              (α p.1) ^ 3 / (α p.1 + α p.2) ^ 3 := by
            refine Finset.sum_bij (fun p _ ↦ (p.1, p.2)) ?_ ?_ ?_ ?_
            · intro p hp
              simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and] at hp
              simp [hp.1.symm]
            · rintro ⟨a₁, a₂⟩ _ ⟨b₁, b₂⟩ _ h; cases h; rfl
            · intro p hp
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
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
      refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp; simpa [pairsLT] using hp
      · rintro ⟨a₁, a₂⟩ _ ⟨b₁, b₂⟩ _ h; cases h; rfl
      · intro p hp; exact ⟨(p.2, p.1), by simpa [pairsLT] using hp, rfl⟩
      · intro p _; rw [add_comm (α p.1)]
    have hcard_pairs : pairsLT.card = Nat.choose n 2 := by
      have hfin : (Finset.univ : Finset (Fin n)).card = n := by simp
      conv_rhs => rw [← hfin, ← Finset.card_powersetCard 2 (Finset.univ : Finset (Fin n))]
      refine Finset.card_bij (fun p _ ↦ ({p.1, p.2} : Finset (Fin n))) ?_ ?_ ?_
      · intro p hp
        have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hlt.ne⟩
      · intro p hp q hq heq
        have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
        have hq_lt : q.1 < q.2 := (Finset.mem_filter.mp hq).2
        have h1 : p.1 ∈ ({q.1, q.2} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self _ _
        have h2 : p.2 ∈ ({q.1, q.2} : Finset (Fin n)) :=
          heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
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
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      have hne : α p.1 + α p.2 ≠ 0 := fun h0 ↦ hlt.ne (hinj_α (CharTwo.add_eq_zero.mp h0))
      field_simp [hne]
      linear_combination -(2 * α p.1 ^ 2 * α p.2 + 2 * α p.1 * α p.2 ^ 2) * h2L
    rw [Finset.sum_congr rfl hpair_id, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_one, hcard_pairs]
    rfl
  -- Part B: Compute `ι (resInfty U2 (M_sqf ^ 7))` via `resInfty_local_pole_order_7`.
  have hPartB : ι (resInfty U2 (M_sqf ^ 7)) =
      (∑ γ ∈ rootsMsqf, ∑ i : Fin f_w.natDegree, γ ^ 3 / (γ + α i) ^ 3) +
        (∑ γ ∈ rootsMsqf, ∑ γ' ∈ rootsModd.erase γ, γ ^ 3 / (γ + γ') ^ 3) +
        ((∑ γ ∈ rootsMsqf, γ * ((Polynomial.hasseDeriv 1 f_w).eval₂ ι γ / f_w.eval₂ ι γ +
          (Polynomial.hasseDeriv 2 M).eval₂ ι γ / (Polynomial.hasseDeriv 1 M).eval₂ ι γ)) ^ 2 +
          ∑ γ ∈ rootsMsqf, γ * ((Polynomial.hasseDeriv 1 f_w).eval₂ ι γ / f_w.eval₂ ι γ +
            (Polynomial.hasseDeriv 2 M).eval₂ ι γ / (Polynomial.hasseDeriv 1 M).eval₂ ι γ)) := by
    have hMsqf7_map : (M_sqf ^ 7).map ι = ∏ γ ∈ rootsMsqf, (X - C γ) ^ 7 := by
      rw [Polynomial.map_pow, hsplit_Msqf.1, ← Finset.prod_pow]
    have hcop7 : (rootsMsqf : Set L).Pairwise (fun γ₁ γ₂ ↦
        IsCoprime ((X - C γ₁) ^ 7) ((X - C γ₂) ^ 7)) := fun γ₁ _ γ₂ _ hne ↦
      (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne))).pow_left.pow_right
    have hW_exists : ∀ γ ∈ rootsMsqf, ∃ W : L[X],
        (X - C γ) ^ 7 ∣ (∏ γ' ∈ rootsMsqf.erase γ, (X - C γ') ^ 7) * W - U2.map ι := by
      intro γ hγ
      have hcop_γ : IsCoprime ((X - C γ) ^ 7) (∏ γ' ∈ rootsMsqf.erase γ, (X - C γ') ^ 7) :=
        IsCoprime.prod_right fun γ' hγ' ↦
          hcop7 hγ (Finset.mem_of_mem_erase hγ') (Finset.ne_of_mem_erase hγ').symm
      obtain ⟨a, b, hab⟩ := hcop_γ
      refine ⟨b * U2.map ι, -(a * U2.map ι), ?_⟩
      have hmul := congrArg (· * U2.map ι) hab
      linear_combination hmul
    let W : L → L[X] := fun γ ↦ if hγ : γ ∈ rootsMsqf then (hW_exists γ hγ).choose else 0
    have hW_spec : ∀ γ ∈ rootsMsqf,
        (X - C γ) ^ 7 ∣ (∏ γ' ∈ rootsMsqf.erase γ, (X - C γ') ^ 7) * W γ - U2.map ι :=
      fun γ hγ ↦ by simpa only [W, hγ, ↓reduceDIte] using (hW_exists γ hγ).choose_spec
    have hpf2 : ι (resInfty U2 (M_sqf ^ 7)) = ∑ γ ∈ rootsMsqf, resInfty (W γ) ((X - C γ) ^ 7) := by
      rw [← resInfty_map ι, hMsqf7_map]
      exact resInfty_partial_fraction_finset rootsMsqf (fun γ ↦ (X - C γ) ^ 7) W (U2.map ι)
        (fun γ _ ↦ ((Polynomial.monic_X_sub_C γ).pow 7).ne_zero) hcop7 hW_spec
    have htermB : ∀ γ ∈ rootsMsqf,
        resInfty (W γ) ((X - C γ) ^ 7) =
          (∑ i : Fin f_w.natDegree, γ ^ 3 / (γ + α i) ^ 3) +
            (∑ γ' ∈ rootsModd.erase γ, γ ^ 3 / (γ + γ') ^ 3) +
            ((γ * ((Polynomial.hasseDeriv 1 f_w).eval₂ ι γ / f_w.eval₂ ι γ +
              (Polynomial.hasseDeriv 2 M).eval₂ ι γ / (Polynomial.hasseDeriv 1 M).eval₂ ι γ)) ^ 2 +
              γ * ((Polynomial.hasseDeriv 1 f_w).eval₂ ι γ / f_w.eval₂ ι γ +
                (Polynomial.hasseDeriv 2 M).eval₂ ι γ / (Polynomial.hasseDeriv 1 M).eval₂ ι γ)) := by
      intro γ hγ
      have hγ_odd : γ ∈ rootsModd := hroots_union ▸ Finset.mem_union_left _ hγ
      set M_er : L[X] := (∏ γ' ∈ rootsMsqf.erase γ, (X - C γ')) * M_pow.map ι
      have hM_fac : M.map ι = (X - C γ) * M_er := by
        rw [← sqfPart_mul_powPart hM, Polynomial.map_mul, hsplit_Msqf.1,
          ← Finset.mul_prod_erase rootsMsqf (fun γ' ↦ X - C γ') hγ]
        simp only [M_er]; ring
      set H_γ : L[X] := f_w.map ι * M_er ^ 3
      set K_γ : L[X] := M_er ^ 2 *
        (M * Polynomial.derivative f_w + Polynomial.derivative M * f_w).map ι
      have hFt_fac : Ftw.map ι = (X - C γ) ^ 3 * H_γ := by
        rw [show Ftw = f_w * M ^ 3 from rfl, Polynomial.map_mul, Polynomial.map_pow, hM_fac]
        simp only [H_γ]; ring
      have hK_eq : Polynomial.hasseDeriv 1 ((X - C γ) ^ 3 * H_γ) = (X - C γ) ^ 2 * K_γ := by
        rw [← hFt_fac, Polynomial.hasseDeriv_map, show Ftw = f_w * M ^ 3 from rfl,
          hasseDeriv_one_mul_cube, Polynomial.map_mul, Polynomial.map_pow, hM_fac]
        simp only [K_γ]; ring
      have hMsqf_0 : M_sqf.eval₂ ι γ = 0 := by
        rw [← Polynomial.eval_map, hsplit_Msqf.1, Polynomial.eval_prod]
        exact Finset.prod_eq_zero hγ (by simp)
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
        dsimp only [M_sqf] at hMsqf_0
        dsimp only [M_pow]
        simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_one, hMsqf_0,
          mul_zero, zero_add] at hev
        intro h0; rw [h0, mul_zero] at hev; exact zero_ne_one hev
      have hMer_ne : M_er.eval γ ≠ 0 := by
        rw [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_map]
        refine mul_ne_zero ?_ hMpow_ne
        rw [Finset.prod_ne_zero_iff]
        intro γ' hγ'
        simp [sub_ne_zero.mpr (Finset.ne_of_mem_erase hγ').symm]
      have hH_ne : H_γ.eval γ ≠ 0 := by
        rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_map]
        exact mul_ne_zero hf_ne (pow_ne_zero 3 hMer_ne)
      -- Verify `(X - C γ)^7 ∣ H_γ * K_γ^2 * W γ - N(Ft)`.
      have hW_local : (X - C γ) ^ 7 ∣
          H_γ * K_γ ^ 2 * W γ - X ^ 3 *
            (Polynomial.hasseDeriv 2 ((X - C γ) ^ 3 * H_γ) ^ 3 +
              Polynomial.hasseDeriv 1 ((X - C γ) ^ 3 * H_γ) *
                Polynomial.hasseDeriv 2 ((X - C γ) ^ 3 * H_γ) *
                Polynomial.hasseDeriv 3 ((X - C γ) ^ 3 * H_γ) +
              Polynomial.hasseDeriv 1 ((X - C γ) ^ 3 * H_γ) ^ 2 *
                Polynomial.hasseDeriv 4 ((X - C γ) ^ 3 * H_γ)) := by
        have hN_eq : X ^ 3 *
            (Polynomial.hasseDeriv 2 ((X - C γ) ^ 3 * H_γ) ^ 3 +
              Polynomial.hasseDeriv 1 ((X - C γ) ^ 3 * H_γ) *
                Polynomial.hasseDeriv 2 ((X - C γ) ^ 3 * H_γ) *
                Polynomial.hasseDeriv 3 ((X - C γ) ^ 3 * H_γ) +
              Polynomial.hasseDeriv 1 ((X - C γ) ^ 3 * H_γ) ^ 2 *
                Polynomial.hasseDeriv 4 ((X - C γ) ^ 3 * H_γ)) = N.map ι := by
          rw [← hFt_fac]
          simp only [N, N1, N2, N3, N4, Polynomial.hasseDeriv_map, Polynomial.map_mul,
            Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X]
        rw [hN_eq]
        have hU2_map : (M_sqf ^ 7).map ι ∣
            (f_w * M_pow ^ 7 *
              (M * Polynomial.derivative f_w + Polynomial.derivative M * f_w) ^ 2).map ι *
              U2.map ι - N.map ι := by
          have hm := Polynomial.map_dvd ι hU2
          simpa only [Polynomial.map_sub, Polynomial.map_mul] using hm
        have h1 : (X - C γ) ^ 7 ∣
            (f_w * M_pow ^ 7 *
              (M * Polynomial.derivative f_w + Polynomial.derivative M * f_w) ^ 2).map ι *
              U2.map ι - N.map ι :=
          (hMsqf7_map ▸ Finset.dvd_prod_of_mem _ hγ).trans hU2_map
        have hHK2_eq : H_γ * K_γ ^ 2 =
            (f_w * M_pow ^ 7 *
              (M * Polynomial.derivative f_w + Polynomial.derivative M * f_w) ^ 2).map ι *
              ∏ γ' ∈ rootsMsqf.erase γ, (X - C γ') ^ 7 := by
          have hpow7 : (∏ γ' ∈ rootsMsqf.erase γ, (X - C γ')) ^ 7 =
              ∏ γ' ∈ rootsMsqf.erase γ, (X - C γ') ^ 7 := (Finset.prod_pow _ _ _).symm
          simp only [H_γ, K_γ, M_er, Polynomial.map_mul, Polynomial.map_pow]
          rw [← hpow7]; ring
        have h2 : (X - C γ) ^ 7 ∣
            (f_w * M_pow ^ 7 *
              (M * Polynomial.derivative f_w + Polynomial.derivative M * f_w) ^ 2).map ι *
              ((∏ γ' ∈ rootsMsqf.erase γ, (X - C γ') ^ 7) * W γ - U2.map ι) :=
          dvd_mul_of_dvd_right (hW_spec γ hγ) _
        have hident : H_γ * K_γ ^ 2 * W γ - N.map ι =
            (f_w * M_pow ^ 7 *
              (M * Polynomial.derivative f_w + Polynomial.derivative M * f_w) ^ 2).map ι *
              ((∏ γ' ∈ rootsMsqf.erase γ, (X - C γ') ^ 7) * W γ - U2.map ι) +
              ((f_w * M_pow ^ 7 *
                (M * Polynomial.derivative f_w + Polynomial.derivative M * f_w) ^ 2).map ι *
                U2.map ι - N.map ι) := by
          rw [hHK2_eq]; ring
        rw [hident]
        exact dvd_add h2 h1
      rw [resInfty_local_pole_order_7 hH_ne hK_eq hW_local]
      -- Compute `hasseP3 H_γ γ`.
      have hP3_H : hasseP3 H_γ γ =
          (∑ i : Fin f_w.natDegree, (γ + α i)⁻¹ ^ 3) +
            ∑ γ' ∈ rootsModd.erase γ, (γ + γ')⁻¹ ^ 3 := by
        have hMer_alt : M_er = (∏ γ' ∈ rootsModd.erase γ, (X - C γ')) * (M_half.map ι) ^ 2 := by
          apply mul_left_cancel₀ (Polynomial.monic_X_sub_C γ).ne_zero
          rw [← hM_fac, ← hM_odd_half, Polynomial.map_mul, Polynomial.map_pow, hsplit_Modd_fs.1,
            ← Finset.mul_prod_erase rootsModd (fun γ' ↦ X - C γ') hγ_odd]
          ring
        have hMhalf_ne : (M_half.map ι).eval γ ≠ 0 := by
          intro h0
          obtain ⟨q, hq⟩ := halfPowPart_dvd_powPart M
          apply hMpow_ne
          dsimp only [M_pow]
          rw [← Polynomial.eval_map, hq, Polynomial.map_mul, Polynomial.eval_mul, h0, zero_mul]
        have hprod_Modd_ne : (∏ γ' ∈ rootsModd.erase γ, (X - C γ')).eval γ ≠ 0 := by
          rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
          intro γ' hγ'
          simp [sub_ne_zero.mpr (Finset.ne_of_mem_erase hγ').symm]
        have hf_map_ne : (f_w.map ι).eval γ ≠ 0 := by rwa [Polynomial.eval_map]
        have hMer3_ne : (M_er ^ 3).eval γ ≠ 0 := by
          simpa [Polynomial.eval_pow] using pow_ne_zero 3 hMer_ne
        rw [show H_γ = f_w.map ι * M_er ^ 3 from rfl, hasseP3_mul hf_map_ne hMer3_ne,
          hasseP3_cube hMer_ne, hsplit_f,
          hasseP3_prod_X_sub_C Finset.univ α (fun i _ h ↦ hα_ne_γ i γ hγ_odd h.symm),
          hMer_alt,
          hasseP3_mul hprod_Modd_ne (by simpa [Polynomial.eval_pow] using pow_ne_zero 2 hMhalf_ne),
          hasseP3_sq hMhalf_ne, add_zero]
        congr 1
        exact hasseP3_prod_X_sub_C (rootsModd.erase γ) (fun γ' ↦ γ')
          (fun γ' hγ' h ↦ (Finset.ne_of_mem_erase hγ').symm h)
      -- Compute `(hasseDeriv 1 H_γ).eval γ / H_γ.eval γ` purely in terms of `f_w, M`.
      have he1_eq : (Polynomial.hasseDeriv 1 H_γ).eval γ / H_γ.eval γ =
          (Polynomial.hasseDeriv 1 f_w).eval₂ ι γ / f_w.eval₂ ι γ +
            (Polynomial.hasseDeriv 2 M).eval₂ ι γ / (Polynomial.hasseDeriv 1 M).eval₂ ι γ := by
        have hM1_eq : (Polynomial.hasseDeriv 1 M).eval₂ ι γ = M_er.eval γ := by
          rw [← Polynomial.eval_map, ← Polynomial.hasseDeriv_map, hM_fac, ← Polynomial.taylor_coeff,
            Polynomial.taylor_mul, taylor_X_sub_C, Polynomial.coeff_X_mul, Polynomial.taylor_coeff,
            Polynomial.hasseDeriv_zero]
          rfl
        have hM2_eq : (Polynomial.hasseDeriv 2 M).eval₂ ι γ = (Polynomial.hasseDeriv 1 M_er).eval γ := by
          rw [← Polynomial.eval_map, ← Polynomial.hasseDeriv_map, hM_fac, ← Polynomial.taylor_coeff,
            Polynomial.taylor_mul, taylor_X_sub_C, Polynomial.coeff_X_mul, Polynomial.taylor_coeff]
        have hH1 : Polynomial.hasseDeriv 1 H_γ =
            Polynomial.hasseDeriv 1 (f_w.map ι) * M_er ^ 3 +
              f_w.map ι * (M_er ^ 2 * Polynomial.hasseDeriv 1 M_er) := by
          have hC3 : (C (3 : L) : L[X]) = 1 := by
            have h3L : (3 : L) = 1 := by linear_combination h2L
            rw [h3L, map_one]
          rw [show H_γ = f_w.map ι * M_er ^ 3 from rfl, Polynomial.hasseDeriv_one,
            Polynomial.derivative_mul, Polynomial.derivative_pow]
          simp only [Nat.cast_ofNat, Nat.add_one_sub_one, hC3, one_mul]
        rw [hM1_eq, hM2_eq, hH1]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.hasseDeriv_map, Polynomial.eval_map, show H_γ = f_w.map ι * M_er ^ 3 from rfl]
        field_simp [hf_ne, hMer_ne]
      rw [hP3_H, he1_eq, mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1; congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ by rw [inv_pow, div_eq_mul_inv]
      · refine Finset.sum_congr rfl fun γ' _ ↦ by rw [inv_pow, div_eq_mul_inv]
    rw [hpf2, Finset.sum_congr rfl htermB, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← CharTwo.sum_sq]
  -- Part C: Freeze `hasseP3 (f_w.map ι) γ = hasseP3 (f0.map ι) γ` at `γ ∈ rootsMpowOdd`.
  set f0 := r + M * fourPowComp w0
  have hP3_powOdd_const : ∀ γ ∈ rootsMpowOdd,
      (∑ i : Fin f_w.natDegree, γ ^ 3 / (γ + α i) ^ 3) = γ ^ 3 * hasseP3 (f0.map ι) γ := by
    intro γ hγ
    have hγ_odd : γ ∈ rootsModd := hroots_union ▸ Finset.mem_union_right _ hγ
    have hf_P3 : hasseP3 (f_w.map ι) γ = ∑ i : Fin f_w.natDegree, (γ + α i)⁻¹ ^ 3 := by
      rw [hsplit_f]
      exact hasseP3_prod_X_sub_C Finset.univ α (fun i _ h ↦ hα_ne_γ i γ hγ_odd h.symm)
    have hX4_dvd_fdiff : (X - C γ) ^ 4 ∣ f_w.map ι - f0.map ι := by
      -- Find the prime `P ∈ primes F` with `P ∣ M_pow` and `P(γ) = 0`.
      have hMpow_0 : M_pow.eval₂ ι γ = 0 := by
        have h0 : M_powOdd.eval₂ ι γ = 0 := by
          rw [← Polynomial.eval_map, hsplit_MpowOdd_fs.1, Polynomial.eval_prod]
          exact Finset.prod_eq_zero hγ (by simp)
        obtain ⟨q, hq⟩ := hMpowOdd_dvd
        dsimp only [M_pow]
        dsimp only [M_powOdd] at h0
        rw [hq, Polynomial.eval₂_mul, h0, zero_mul]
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
        rw [Polynomial.map_pow, Polynomial.eval_pow] at hPpow0
        exact eq_zero_of_pow_eq_zero hPpow0
      have hX_dvd_P : X - C γ ∣ P.map ι := Polynomial.dvd_iff_isRoot.mpr hP0
      have hP_dvd_Mpow : P ∣ M_pow := by
        have he2 : 2 ≤ (normalizedFactors M).count P := (Finset.mem_filter.mp hP_mem).2
        exact (dvd_pow_self P (by omega)).trans
          (show P ^ (normalizedFactors M).count P ∣ M_pow from
            Finset.dvd_prod_of_mem (fun Q ↦ Q ^ (normalizedFactors M).count Q) hP_mem)
      have hP2_M : P ^ 2 ∣ M :=
        ((powPart_isPowerful M).2 P hP_pr hP_dvd_Mpow).trans
          ⟨M_sqf, by rw [mul_comm, sqfPart_mul_powPart hM]⟩
      have hP2_Qb : P ^ 2 ∣ Q_bad.comp (X ^ 2) := hP2_dvd P hP_pr hP_dvd_Mpow
      have hP4_fdiff : P ^ 4 ∣ f_w - f0 := by
        have hdiff : f_w - f0 = M * (fourPowComp (w0 + Q_fr * v) - fourPowComp w0) := by
          simp only [hf_eq, f0]; ring
        rw [hdiff]
        have hP2_w : P ^ 2 ∣ fourPowComp (w0 + Q_fr * v) - fourPowComp w0 :=
          (hP2_Qb.trans (dvd_pow_self _ (by decide : 2 ≠ 0))).trans
            (comp_X_sq_sq_dvd_fourPowComp_sub hQ_dvd)
        have hmul := mul_dvd_mul hP2_M hP2_w
        rwa [← pow_add] at hmul
      have h1 : (X - C γ) ^ 4 ∣ (P ^ 4).map ι := by
        rw [Polynomial.map_pow]; exact pow_dvd_pow_of_dvd hX_dvd_P 4
      have h2 : (P ^ 4).map ι ∣ f_w.map ι - f0.map ι := by
        rw [← Polynomial.map_sub]; exact Polynomial.map_dvd ι hP4_fdiff
      exact h1.trans h2
    have hP3_eq := (hasseP3_eq_of_X_sub_C_pow_four_dvd hX4_dvd_fdiff).2
    rw [← hP3_eq, hf_P3, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [inv_pow, div_eq_mul_inv]
  -- Part D: Combine Parts A, B, C and `delta2Roots_append` in characteristic 2!
  have hcross_sum :
      (∑ i : Fin f_w.natDegree, ∑ γ ∈ rootsModd, (α i) ^ 3 / (α i + γ) ^ 3) +
        (∑ γ ∈ rootsMsqf, ∑ i : Fin f_w.natDegree, γ ^ 3 / (γ + α i) ^ 3) =
      ((f_w.natDegree * rootsModd.card : ℕ) : L) +
        (∑ i : Fin f_w.natDegree, ∑ j : Fin M_odd.natDegree, (α i * γ_odd j) / (α i + γ_odd j) ^ 2) +
        (∑ γ ∈ rootsMpowOdd, γ ^ 3 * hasseP3 (f0.map ι) γ) := by
    have hpair : ∀ (i : Fin f_w.natDegree), ∀ γ ∈ rootsModd,
        (α i) ^ 3 / (α i + γ) ^ 3 + γ ^ 3 / (γ + α i) ^ 3 =
          1 + (α i * γ) / (α i + γ) ^ 2 := by
      intro i γ hγ
      have hne : α i + γ ≠ 0 := fun h0 ↦ hα_ne_γ i γ hγ (CharTwo.add_eq_zero.mp h0)
      rw [add_comm γ (α i)]
      field_simp [hne]
      linear_combination -(2 * α i ^ 2 * γ + 2 * α i * γ ^ 2) * h2L
    have hadd_all :
        (∑ i : Fin f_w.natDegree, ∑ γ ∈ rootsModd, (α i) ^ 3 / (α i + γ) ^ 3) +
          (∑ γ ∈ rootsModd, ∑ i : Fin f_w.natDegree, γ ^ 3 / (γ + α i) ^ 3) =
        ((f_w.natDegree * rootsModd.card : ℕ) : L) +
          ∑ i : Fin f_w.natDegree, ∑ j : Fin M_odd.natDegree,
            (α i * γ_odd j) / (α i + γ_odd j) ^ 2 := by
      rw [Finset.sum_comm (s := rootsModd), ← Finset.sum_add_distrib]
      have hinner : ∀ i : Fin f_w.natDegree,
          (∑ γ ∈ rootsModd, (α i) ^ 3 / (α i + γ) ^ 3) +
            (∑ γ ∈ rootsModd, γ ^ 3 / (γ + α i) ^ 3) =
          (rootsModd.card : L) + ∑ γ ∈ rootsModd, (α i * γ) / (α i + γ) ^ 2 := by
        intro i
        rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun γ hγ ↦ hpair i γ hγ),
          Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [Finset.sum_congr rfl (fun i _ ↦ hinner i), Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hroots_img, Finset.sum_image (fun j₁ _ j₂ _ h ↦ hinj_γ h)]
    have hsplit_B :
        (∑ γ ∈ rootsModd, ∑ i : Fin f_w.natDegree, γ ^ 3 / (γ + α i) ^ 3) =
          (∑ γ ∈ rootsMsqf, ∑ i : Fin f_w.natDegree, γ ^ 3 / (γ + α i) ^ 3) +
            ∑ γ ∈ rootsMpowOdd, γ ^ 3 * hasseP3 (f0.map ι) γ := by
      rw [hroots_union, Finset.sum_union hroots_disj]
      congr 1
      exact Finset.sum_congr rfl hP3_powOdd_const
    rw [hsplit_B] at hadd_all
    linear_combination hadd_all - (∑ γ ∈ rootsMpowOdd, γ ^ 3 * hasseP3 (f0.map ι) γ) * h2L
  -- Assemble the final identity in characteristic 2.
  rw [map_add]
  change ι (resInfty U1 f_w) + ι (resInfty U2 (M_sqf ^ 7)) = _
  rw [hPartA, hPartB, delta2Roots_append, Nat.cast_add]
  linear_combination hcross_sum - delta2Roots γ_odd * h2L

open Classical in
/-- Per-point core of `moebius_M_twisted_subfibre_eq_psi2`, taking plain polynomial parameters
to keep elaboration lightweight and modular. -/
private lemma moebius_M_twisted_step {F L : Type*} [Field F] [Finite F] [CharP F 2]
    {a : ℕ} (hcard : Nat.card F = 2 ^ a) [Field L] [Algebra F L] [IsAlgClosed L]
    {r M Q_good Q_bad Q_fr w0 v U4_0 : F[X]} {c C_1_F C_inf_F : F}
    (hr : r.Monic) (hM : M.Monic) (hcop : IsCoprime r M)
    (hlt : M.natDegree < r.natDegree) (hodd : Odd (r.natDegree - M.natDegree))
    (hc : c ≠ 0) (hQgood_mon : Q_good.Monic) (hQbad_mon : Q_bad.Monic)
    (hQT2_eq : M * Polynomial.derivative r + Polynomial.derivative M * r =
      C c * Q_good.comp (X ^ 2) * Q_bad.comp (X ^ 2))
    (hcop_gb : IsCoprime Q_good Q_bad)
    (hcop_gM : IsCoprime (Q_good.comp (X ^ 2)) M)
    (hcop_sqfM_b : IsCoprime (sqfPart M) (Q_bad.comp (X ^ 2)))
    (hP2_dvd : ∀ P ∈ primes F, P ∣ powPart M → P ^ 2 ∣ Q_bad.comp (X ^ 2))
    (hQ_dvd : Q_bad ∣ Q_fr)
    (hcop0 : IsCoprime (r + M * fourPowComp w0) (Q_bad.comp (X ^ 2)))
    {rootsG : Finset L}
    (hsplitG : Q_good.map (algebraMap F L) = ∏ β ∈ rootsG, (X - C β))
    (hrootsG_frob : ∀ β ∈ rootsG, β ^ (2 ^ a) ∈ rootsG)
    {t₀ u_val γ_val : L → L}
    (ht₀ : ∀ β, (t₀ β) ^ 2 = β)
    (hu : ∀ β, (u_val β) ^ 2 = r.eval₂ (algebraMap F L) (t₀ β) / M.eval₂ (algebraMap F L) (t₀ β))
    (hγ : ∀ β, (γ_val β) ^ 2 =
      ((Polynomial.hasseDeriv 2 (r * M ^ 3)).eval₂ (algebraMap F L) (t₀ β)) ^ 3 /
        (((Polynomial.hasseDeriv 3 (r * M ^ 3)).eval₂ (algebraMap F L) (t₀ β)) ^ 2 *
          (M.eval₂ (algebraMap F L) (t₀ β)) ^ 4))
    (hM_ne_G : ∀ β ∈ rootsG, M.eval₂ (algebraMap F L) (t₀ β) ≠ 0)
    (hU4_0_raw : C (c ^ 2) * powPart M ^ 7 * (Q_bad.comp (X ^ 2)) ^ 2 ∣
      (r + M * fourPowComp w0) * sqfPart M ^ 7 * (Q_good.comp (X ^ 2)) ^ 2 * U4_0 -
        X ^ 3 * (Polynomial.hasseDeriv 2 ((r + M * fourPowComp w0) * M ^ 3) ^ 3 +
          Polynomial.hasseDeriv 1 ((r + M * fourPowComp w0) * M ^ 3) *
            Polynomial.hasseDeriv 2 ((r + M * fourPowComp w0) * M ^ 3) *
            Polynomial.hasseDeriv 3 ((r + M * fourPowComp w0) * M ^ 3) +
          Polynomial.hasseDeriv 1 ((r + M * fourPowComp w0) * M ^ 3) ^ 2 *
            Polynomial.hasseDeriv 4 ((r + M * fourPowComp w0) * M ^ 3)))
    {γ_odd : Fin (oddMultPart M).natDegree → L}
    (hsplit_Modd : (oddMultPart M).map (algebraMap F L) =
      ∏ j : Fin (oddMultPart M).natDegree, (X - C (γ_odd j)))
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
        resInfty (X ^ 3 * (Polynomial.hasseDeriv 2 (r * M ^ 3) ^ 3 +
          Polynomial.hasseDeriv 1 (r * M ^ 3) * Polynomial.hasseDeriv 2 (r * M ^ 3) *
            Polynomial.hasseDeriv 3 (r * M ^ 3)))
          (r * M ^ 3 * Polynomial.hasseDeriv 1 (r * M ^ 3) ^ 2))
    (hv : (w0 + Q_fr * v).degree < (((r.natDegree - M.natDegree + 3) / 4 : ℕ) : WithBot ℕ)) :
    let w := w0 + Q_fr * v
    let f_w := r + M * fourPowComp w
    let const_F := C_1_F + C_inf_F + resInfty U4_0 (C (c ^ 2) * powPart M ^ 7 * (Q_bad.comp (X ^ 2)) ^ 2)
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
  let QgT := Q_good.comp (X ^ 2)
  let QbT := Q_bad.comp (X ^ 2)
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
  have hMsqf_dvd_M : M_sqf ∣ M := ⟨M_pow, (sqfPart_mul_powPart hM).symm⟩
  have hMpow_dvd_M : M_pow ∣ M := ⟨M_sqf, by rw [mul_comm, sqfPart_mul_powPart hM]⟩
  obtain ⟨hModd_mon, hModd_sqf, _, hM_odd_half, _, _, _, _, _⟩ := oddMultPart_props hM
  have hModd_sep : M_odd.Separable := PerfectField.separable_iff_squarefree.mpr hModd_sqf
  have hfw_mon_deg : f_w.Monic ∧ f_w.natDegree = r.natDegree :=
    monic_add_M_mul_fourPowComp hr hM hlt hv
  have hcop_fw_M : IsCoprime f_w M := isCoprime_of_dvd_sub hcop ⟨fourPowComp w, by simp [f_w]⟩
  have hcop_fw_QbT : IsCoprime f_w QbT := by
    have hQb1 : QbT ∣ f_w - f0 := by
      have hdiff : f_w - f0 = M * (fourPowComp w - fourPowComp w0) := by
        simp only [f_w, f0]; ring
      rw [hdiff]
      exact ((dvd_pow_self QbT (by decide : 2 ≠ 0)).trans
        (comp_X_sq_sq_dvd_fourPowComp_sub hQ_dvd)).trans (dvd_mul_left _ _)
    exact isCoprime_of_dvd_sub hcop0 hQb1
  -- Separability characterization.
  have hsep_iff : f_w.Separable ↔ ∀ β ∈ rootsG, w.eval₂ ι β + u_val β ≠ 0 := by
    rw [Polynomial.Separable]
    have h1 : IsCoprime f_w (Polynomial.derivative f_w) ↔
        IsCoprime f_w (M * Polynomial.derivative f_w) := by
      rw [IsCoprime.mul_right_iff]; simp [hcop_fw_M]
    have h2 : IsCoprime f_w (M * Polynomial.derivative f_w) ↔ IsCoprime f_w Q_T2 := by
      have hQ_fw : M * Polynomial.derivative f_w + Polynomial.derivative M * f_w = Q_T2 :=
        Q_T2_add_M_mul_fourPowComp r M w
      constructor
      · intro h
        refine (isCoprime_of_dvd_sub h.symm ?_).symm
        exact ⟨Polynomial.derivative M, by linear_combination hQ_fw.symm⟩
      · intro h
        refine (isCoprime_of_dvd_sub h.symm ?_).symm
        exact ⟨-(Polynomial.derivative M), by linear_combination hQ_fw⟩
    have h3 : IsCoprime f_w Q_T2 ↔ IsCoprime f_w QgT := by
      dsimp only [Q_T2, QgT]
      dsimp only [QbT] at hcop_fw_QbT
      rw [hQT2_eq, IsCoprime.mul_right_iff, IsCoprime.mul_right_iff]
      simp [isCoprime_C_right hc f_w, hcop_fw_QbT]
    rw [h1, h2, h3, isCoprime_iff_map (L := L)]
    have hQg_comp_map : QgT.map ι = ∏ β ∈ rootsG, (X - C (t₀ β)) ^ 2 := by
      dsimp only [QgT, ι]
      rw [Polynomial.map_comp, hsplitG, Polynomial.map_pow, Polynomial.map_X, Polynomial.prod_comp]
      refine Finset.prod_congr rfl fun β _ ↦ ?_
      rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, CharTwo.sub_eq_add,
        CharTwo.sub_eq_add, CharTwo.add_sq, ← map_pow, ht₀ β]
    rw [hQg_comp_map, IsCoprime.prod_right_iff]
    refine forall₂_congr fun β hβ ↦ ?_
    rw [IsCoprime.pow_right_iff (by decide : 0 < 2), isCoprime_X_sub_C_iff_eval_ne_zero]
    have hMne := hM_ne_G β hβ
    have hfev : (f_w.map ι).eval (t₀ β) = M.eval₂ ι (t₀ β) * (w.eval₂ ι β + u_val β) ^ 2 := by
      dsimp only [f_w, ι]
      rw [Polynomial.eval_map, Polynomial.eval₂_add, Polynomial.eval₂_mul, eval₂_fourPowComp,
        ht₀ β, CharTwo.add_sq, hu β]
      field_simp [hMne]
      ring
    rw [hfev, mul_ne_zero_iff]
    simp [hMne, sq, ι]
  refine ⟨hfw_mon_deg, hsep_iff, ?_⟩
  intro hsep
  have hw_ne : ∀ β ∈ rootsG, w.eval₂ ι β + u_val β ≠ 0 := hsep_iff.mp hsep
  let Ftw := f_w * M ^ 3
  let Nw := X ^ 3 * (Polynomial.hasseDeriv 2 Ftw ^ 3 +
    Polynomial.hasseDeriv 1 Ftw * Polynomial.hasseDeriv 2 Ftw * Polynomial.hasseDeriv 3 Ftw +
    Polynomial.hasseDeriv 1 Ftw ^ 2 * Polynomial.hasseDeriv 4 Ftw)
  have hcop_fw_QgT : IsCoprime f_w QgT := by
    have h1 : IsCoprime f_w Q_T2 := by
      have hQ_fw := Q_T2_add_M_mul_fourPowComp r M w
      have hm : IsCoprime f_w (M * Polynomial.derivative f_w) := hcop_fw_M.mul_right hsep
      exact (isCoprime_of_dvd_sub hm.symm ⟨Polynomial.derivative M, by linear_combination hQ_fw.symm⟩).symm
    dsimp only [Q_T2] at h1
    rw [hQT2_eq, IsCoprime.mul_right_iff, IsCoprime.mul_right_iff] at h1
    exact h1.1.2
  have hcop_12 : IsCoprime f_w A2 :=
    (isCoprime_of_dvd_right hcop_fw_M hMsqf_dvd_M).pow_right
  have hcop_13 : IsCoprime f_w A3 := hcop_fw_QgT.pow_right
  have hcop_14 : IsCoprime f_w A4 := by
    have hcop_Mpow : IsCoprime f_w M_pow := isCoprime_of_dvd_right hcop_fw_M hMpow_dvd_M
    exact ((isCoprime_C_right (pow_ne_zero 2 hc) f_w).mul_right hcop_Mpow.pow_right).mul_right
      hcop_fw_QbT.pow_right
  have hcop_23 : IsCoprime A2 A3 :=
    (isCoprime_of_dvd_right hcop_gM hMsqf_dvd_M).symm.pow_left.pow_right
  have hcop_24 : IsCoprime A2 A4 :=
    (((isCoprime_C_right (pow_ne_zero 2 hc) _).mul_right
      (isCoprime_sqfPart_powPart M).pow_left.pow_right).mul_right
      hcop_sqfM_b.pow_left.pow_right)
  have hcop_34 : IsCoprime A3 A4 := by
    have hcop_gMpow : IsCoprime QgT M_pow := isCoprime_of_dvd_right hcop_gM hMpow_dvd_M
    exact ((isCoprime_C_right (pow_ne_zero 2 hc) _).mul_right
      hcop_gMpow.pow_left.pow_right).mul_right (isCoprime_comp_X_sq hcop_gb).pow_left.pow_right
  have hU1_ex : ∃ U1 : F[X], f_w ∣ (A2 * A3 * A4) * U1 - Nw := by
    obtain ⟨x, y, hxy⟩ := (hcop_12.mul_right hcop_13).mul_right hcop_14
    refine ⟨y * Nw, -(x * Nw), ?_⟩
    have hm := congrArg (· * Nw) hxy; linear_combination hm
  have hU2_ex : ∃ U2 : F[X], A2 ∣ (f_w * A3 * A4) * U2 - Nw := by
    obtain ⟨x, y, hxy⟩ := (hcop_12.symm.mul_right hcop_23).mul_right hcop_24
    refine ⟨y * Nw, -(x * Nw), ?_⟩
    have hm := congrArg (· * Nw) hxy; linear_combination hm
  have hU3_ex : ∃ U3 : F[X], A3 ∣ (f_w * A2 * A4) * U3 - Nw := by
    obtain ⟨x, y, hxy⟩ := (hcop_13.symm.mul_right hcop_23.symm).mul_right hcop_34
    refine ⟨y * Nw, -(x * Nw), ?_⟩
    have hm := congrArg (· * Nw) hxy; linear_combination hm
  have hU4_ex : ∃ U4 : F[X], A4 ∣ (f_w * A2 * A3) * U4 - Nw := by
    obtain ⟨x, y, hxy⟩ := (hcop_14.symm.mul_right hcop_24.symm).mul_right hcop_34.symm
    refine ⟨y * Nw, -(x * Nw), ?_⟩
    have hm := congrArg (· * Nw) hxy; linear_combination hm
  obtain ⟨U1, hU1⟩ := hU1_ex
  obtain ⟨U2, hU2⟩ := hU2_ex
  obtain ⟨U3, hU3⟩ := hU3_ex
  obtain ⟨U4, hU4⟩ := hU4_ex
  have hD_eq : Ftw * N1 ^ 2 = f_w * A2 * A3 * A4 := by
    have hN1_eq : N1 = M ^ 2 * (C c * QgT * QbT) := by
      dsimp only [N1, QgT, QbT]
      rw [hasseDeriv_one_mul_cube, hQT2_eq]
    have hMfact : M = M_sqf * M_pow := (sqfPart_mul_powPart hM).symm
    dsimp only [Ftw, A2, A3, A4]
    rw [hN1_eq, hMfact, map_pow]
    ring
  have hpf4 : resInfty Nw (Ftw * N1 ^ 2) =
      resInfty U1 f_w + resInfty U2 A2 + resInfty U3 A3 + resInfty U4 A4 := by
    let idxA : Fin 4 → F[X] := fun i ↦ match i with | 0 => f_w | 1 => A2 | 2 => A3 | 3 => A4
    let idxU : Fin 4 → F[X] := fun i ↦ match i with | 0 => U1 | 1 => U2 | 2 => U3 | 3 => U4
    have hA_ne : ∀ i : Fin 4, idxA i ≠ 0 := by
      intro i; fin_cases i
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
      intro i _
      fin_cases i
      · change idxA 0 ∣ (∏ j ∈ (Finset.univ : Finset (Fin 4)).erase 0, idxA j) * idxU 0 - Nw
        rw [he0]; simpa [idxA, idxU, mul_assoc] using hU1
      · change idxA 1 ∣ (∏ j ∈ (Finset.univ : Finset (Fin 4)).erase 1, idxA j) * idxU 1 - Nw
        rw [he1]; simpa [idxA, idxU, mul_assoc] using hU2
      · change idxA 2 ∣ (∏ j ∈ (Finset.univ : Finset (Fin 4)).erase 2, idxA j) * idxU 2 - Nw
        rw [he2]; simpa [idxA, idxU, mul_assoc] using hU3
      · change idxA 3 ∣ (∏ j ∈ (Finset.univ : Finset (Fin 4)).erase 3, idxA j) * idxU 3 - Nw
        rw [he3]; simpa [idxA, idxU, mul_assoc] using hU4
    have hpf := resInfty_partial_fraction_finset Finset.univ idxA idxU Nw
      (fun i _ ↦ hA_ne i) hA_cop hA_dvd
    have hprod4 : (∏ i : Fin 4, idxA i) = Ftw * N1 ^ 2 := by
      rw [hD_eq, Fin.prod_univ_four]
    rw [hprod4, Fin.sum_univ_four] at hpf
    simpa [idxA, idxU, add_assoc] using hpf
  -- (1) Infinity term:
  have hInf_eq : resInfty Nw (Ftw * N1 ^ 2) = C_inf_F := by
    have h := resInfty_twisted_const hr hM hlt hodd hv
    rw [hCinf_eq]
    simpa only [Nw, Ftw, f_w, N1, N2, N3,
      hasseDeriv_mul_cube_add_fourPowComp r M w (Or.inl rfl),
      hasseDeriv_mul_cube_add_fourPowComp r M w (Or.inr (Or.inl rfl)),
      hasseDeriv_mul_cube_add_fourPowComp r M w (Or.inr (Or.inr rfl))] using h
  -- (2) `A4` freezing:
  have hA4_eq : resInfty U4 A4 = resInfty U4_0 A4 :=
    resInfty_A4_const hM hc hcop hQT2_eq hcop_gb hcop_gM hcop_sqfM_b hP2_dvd hQ_dvd
      hcop0 hU4_0_raw hU4
  -- (3) `A3` local cube law + Frobenius descent:
  have hU3_eq : A3 ∣ f_w * M ^ 7 * (C c * QbT) ^ 2 * U3 - Nw := by
    have hfac : f_w * M ^ 7 * (C c * QbT) ^ 2 = f_w * A2 * A4 := by
      have hMfact : M = M_sqf * M_pow := (sqfPart_mul_powPart hM).symm
      dsimp only [A2, A4]
      rw [hMfact, mul_pow, map_pow]; ring
    rw [hfac]
    exact hU3
  have hA3_local := resInfty_Q_good_twisted hc hQT2_eq hcop_gb hcop_gM hsplitG
    (fun β _ ↦ ht₀ β) (fun β _ ↦ hu β) (fun β _ ↦ hγ β) hw_ne hU3_eq
  let sum_L : L := ∑ β ∈ rootsG, γ_val β / (w.eval₂ ι β + u_val β)
  let y_S_L : L := ∑ β ∈ rootsG,
    t₀ β * (N2.eval₂ ι (t₀ β)) ^ 2 / (N3.eval₂ ι (t₀ β) * Ftw.eval₂ ι (t₀ β))
  have hpow_comm : ∀ (x : L) (k : ℕ), (x ^ k) ^ (2 ^ a) = (x ^ (2 ^ a)) ^ k := fun x k ↦ by
    rw [← pow_mul, mul_comm, pow_mul]
  have ht₀_frob : ∀ β, (t₀ β) ^ (2 ^ a) = t₀ (β ^ (2 ^ a)) := fun β ↦ by
    apply sq_injective_char2
    rw [← pow_mul, mul_comm (2 ^ a) 2, pow_mul, ht₀ β, ht₀ (β ^ (2 ^ a))]
  have hu_frob : ∀ β, (u_val β) ^ (2 ^ a) = u_val (β ^ (2 ^ a)) := fun β ↦ by
    apply sq_injective_char2
    rw [← pow_mul, mul_comm (2 ^ a) 2, pow_mul, hu β, hu (β ^ (2 ^ a)),
      div_pow, ← eval₂_pow_two_pow hcard, ← eval₂_pow_two_pow hcard, ht₀_frob β]
  have hγ_frob : ∀ β, (γ_val β) ^ (2 ^ a) = γ_val (β ^ (2 ^ a)) := fun β ↦ by
    apply sq_injective_char2
    rw [← pow_mul, mul_comm (2 ^ a) 2, pow_mul, hγ β, hγ (β ^ (2 ^ a)),
      div_pow, mul_pow, hpow_comm _ 3, hpow_comm _ 2, hpow_comm _ 4,
      ← eval₂_pow_two_pow hcard, ← eval₂_pow_two_pow hcard, ← eval₂_pow_two_pow hcard,
      ht₀_frob β]
  have hsum_fixed : sum_L ^ (2 ^ a) = sum_L := by
    refine sum_pow_two_pow_eq_self_of_equivariant a hrootsG_frob _ fun β _ ↦ ?_
    rw [div_pow, add_pow_two_pow, hγ_frob β, ← eval₂_pow_two_pow hcard, hu_frob β]
  have hyS_fixed : y_S_L ^ (2 ^ a) = y_S_L := by
    refine sum_pow_two_pow_eq_self_of_equivariant a hrootsG_frob _ fun β _ ↦ ?_
    rw [div_pow, mul_pow, mul_pow, hpow_comm _ 2, ht₀_frob β,
      ← eval₂_pow_two_pow hcard, ← eval₂_pow_two_pow hcard, ← eval₂_pow_two_pow hcard,
      ht₀_frob β]
  obtain ⟨sum_F, hsum_F⟩ := exists_algebraMap_of_pow_two_pow_eq' hcard hsum_fixed
  obtain ⟨y_S_F, hyS_F⟩ := exists_algebraMap_of_pow_two_pow_eq' hcard hyS_fixed
  have hA3_F : resInfty U3 A3 = sum_F ^ 2 + (y_S_F ^ 2 + y_S_F) := by
    apply ι.injective
    change ι (resInfty U3 A3) = ι (sum_F ^ 2 + (y_S_F ^ 2 + y_S_F))
    rw [map_add, map_add, map_pow, map_pow, hsum_F, hyS_F]
    exact hA3_local
  -- (4) `f_w` + `A2` term -> `delta2Roots (f_w * M_odd)` + `C_1_F` + `y_M ^ 2 + y_M`!
  have hf_roots_card : (f_w.map ι).roots.card = f_w.natDegree := by
    rw [← hfw_mon_deg.1.natDegree_map ι]
    exact (Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits _)).symm
  let l_f : List L := (f_w.map ι).roots.toList
  have hl_f_len : l_f.length = f_w.natDegree := by rw [Multiset.length_toList, hf_roots_card]
  let α : Fin f_w.natDegree → L := fun i ↦ l_f.get (i.cast hl_f_len.symm)
  have hsplit_f : f_w.map ι = ∏ i : Fin f_w.natDegree, (X - C (α i)) := by
    have hprod_ms : f_w.map ι = ((f_w.map ι).roots.map (fun r ↦ X - C r)).prod :=
      (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hfw_mon_deg.1.map ι)
        (by rw [hf_roots_card, hfw_mon_deg.1.natDegree_map])).symm
    rw [hprod_ms, show (f_w.map ι).roots = (l_f : Multiset L) from (Multiset.coe_toList _).symm,
      Multiset.map_coe, Multiset.prod_coe]
    have hfin : (l_f.map (fun r ↦ X - C r)).prod = ∏ i : Fin l_f.length, (X - C (l_f.get i)) := by
      rw [← List.prod_ofFn]; congr 1; apply List.ext_getElem <;> simp
    rw [hfin]
    exact Fintype.prod_equiv (finCongr hl_f_len) _ _ (fun i ↦ by simp [α])
  have hU1_rw : f_w ∣ M ^ 3 * (Polynomial.hasseDeriv 1 Ftw) ^ 2 * U1 - Nw := by
    have hfac : M ^ 3 * (Polynomial.hasseDeriv 1 Ftw) ^ 2 = A2 * A3 * A4 := by
      dsimp only [Ftw, f_w, A2, A3, A4]
      rw [hasseDeriv_mul_cube_add_fourPowComp r M w (Or.inl rfl),
        hasseDeriv_one_mul_cube, hQT2_eq]
      have hMfact : M = M_sqf * M_pow := (sqfPart_mul_powPart hM).symm
      rw [hMfact, mul_pow, map_pow]; ring
    rw [hfac]
    exact hU1
  have hU2_rw : M_sqf ^ 7 ∣
      f_w * M_pow ^ 7 * (M * Polynomial.derivative f_w + Polynomial.derivative M * f_w) ^ 2 * U2 - Nw := by
    have hfac : f_w * M_pow ^ 7 * (M * Polynomial.derivative f_w + Polynomial.derivative M * f_w) ^ 2 =
        f_w * A3 * A4 := by
      dsimp only [f_w, A3, A4]
      rw [Q_T2_add_M_mul_fourPowComp r M w, hQT2_eq, mul_pow, map_pow]; ring
    rw [hfac]
    exact hU2
  have hAB := resInfty_f_add_Msqf_twisted hM hcop hP2_dvd hQ_dvd rfl hfw_mon_deg.1 hsep
    hsplit_f hsplit_Modd hU1_rw hU2_rw
  let rootsMsqf := (M_sqf.map ι).roots.toFinset
  let y_M_L : L := ∑ γ ∈ rootsMsqf,
    γ * ((Polynomial.hasseDeriv 1 f_w).eval₂ ι γ / f_w.eval₂ ι γ +
      (Polynomial.hasseDeriv 2 M).eval₂ ι γ / (Polynomial.hasseDeriv 1 M).eval₂ ι γ)
  have hrootsMsqf_frob : ∀ γ ∈ rootsMsqf, γ ^ (2 ^ a) ∈ rootsMsqf := fun γ hγ ↦
    frob_mem_roots_toFinset hcard (sqfPart_monic M).ne_zero hγ
  have hyM_fixed : y_M_L ^ (2 ^ a) = y_M_L := by
    refine sum_pow_two_pow_eq_self_of_equivariant a hrootsMsqf_frob _ fun γ _ ↦ ?_
    rw [mul_pow, add_pow_two_pow, div_pow, div_pow,
      ← eval₂_pow_two_pow hcard, ← eval₂_pow_two_pow hcard,
      ← eval₂_pow_two_pow hcard, ← eval₂_pow_two_pow hcard]
  obtain ⟨y_M_F, hyM_F⟩ := exists_algebraMap_of_pow_two_pow_eq' hcard hyM_fixed
  -- Apply `moebius_eq_neg_one_pow_mul_psi2` to `G := f_w * M_odd`!
  let G := f_w * M_odd
  have hG_mon : G.Monic := hfw_mon_deg.1.mul hModd_mon
  have hcop_fw_Modd : IsCoprime f_w M_odd :=
    isCoprime_of_dvd_right hcop_fw_M ⟨halfPowPart M ^ 2, hM_odd_half.symm⟩
  have hG_sep : G.Separable := hsep.mul hModd_sep hcop_fw_Modd
  have hG_deg : G.natDegree = f_w.natDegree + M_odd.natDegree :=
    Polynomial.natDegree_mul hfw_mon_deg.1.ne_zero hModd_mon.ne_zero
  let β_G : Fin G.natDegree → L := fun k ↦ Fin.append α γ_odd (k.cast hG_deg)
  have hsplit_G : G.map ι = ∏ k : Fin G.natDegree, (X - C (β_G k)) := by
    conv_lhs => rw [show G = f_w * M_odd from rfl, Polynomial.map_mul, hsplit_f, hsplit_Modd]
    symm
    calc ∏ k : Fin G.natDegree, (X - C (β_G k))
        = ∏ k : Fin (f_w.natDegree + M_odd.natDegree), (X - C (Fin.append α γ_odd k)) :=
          Fintype.prod_equiv (finCongr hG_deg) _ _ (fun _ ↦ rfl)
      _ = (∏ i : Fin f_w.natDegree, (X - C (Fin.append α γ_odd (Fin.castAdd _ i)))) *
            (∏ j : Fin M_odd.natDegree, (X - C (Fin.append α γ_odd (Fin.natAdd _ j)))) :=
          Fin.prod_univ_add _
      _ = (∏ i : Fin f_w.natDegree, (X - C (α i))) *
            (∏ j : Fin M_odd.natDegree, (X - C (γ_odd j))) := by
          simp only [Fin.append_left, Fin.append_right]
  have hdelta_G : delta2Roots β_G = delta2Roots (Fin.append α γ_odd) := by
    unfold delta2Roots
    refine Finset.sum_bij (fun p _ ↦ (p.1.cast hG_deg, p.2.cast hG_deg)) ?_ ?_ ?_ ?_
    · intro p hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Fin.lt_def.mpr hlt
    · intro p₁ _ p₂ _ heq
      simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_cast] at heq
      exact Prod.ext (Fin.ext heq.1) (Fin.ext heq.2)
    · intro q hq
      have hlt : q.1 < q.2 := (Finset.mem_filter.mp hq).2
      refine ⟨(q.1.cast hG_deg.symm, q.2.cast hG_deg.symm), ?_, by ext <;> simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Fin.lt_def.mpr hlt
    · intro _ _; rfl
  let d_G : F := const_F + sum_F ^ 2 + ((y_S_F + y_M_F) ^ 2 + (y_S_F + y_M_F))
  have hd_G : ι d_G = delta2Roots β_G := by
    have hpf_rearr : resInfty U1 f_w + resInfty U2 A2 =
        C_inf_F + resInfty U4_0 A4 + (sum_F ^ 2 + (y_S_F ^ 2 + y_S_F)) := by
      have h1 := hpf4
      rw [hInf_eq, hA4_eq, hA3_F] at h1
      have h2F : (2 : F) = 0 := CharTwo.two_eq_zero
      linear_combination h1.symm - (resInfty U4_0 A4 + (sum_F ^ 2 + (y_S_F ^ 2 + y_S_F))) * h2F
    have hAB' : ι (resInfty U1 f_w + resInfty U2 A2) =
        delta2Roots (Fin.append α γ_odd) + ι C_1_F + (ι y_M_F ^ 2 + ι y_M_F) := by
      rw [hC1_F, hyM_F]
      dsimp only [y_M_L, rootsMsqf, M_sqf, ι]
      have hdeg_raw : (r + M * fourPowComp (w0 + Q_fr * v)).natDegree = r.natDegree := hfw_mon_deg.2
      simpa only [hdeg_raw] using hAB
    rw [hpf_rearr] at hAB'
    rw [hdelta_G]
    have h2L : (2 : L) = 0 := CharTwo.two_eq_zero
    simp only [d_G, const_F, map_add, map_pow] at hAB' ⊢
    linear_combination hAB' +
      (ι C_1_F + ι y_M_F ^ 2 + ι y_M_F + ι y_S_F * ι y_M_F) * h2L
  refine ⟨sum_F, hsum_F, ?_⟩
  have hmoeb_G := moebius_eq_neg_one_pow_mul_psi2 hcard hG_mon hG_sep hsplit_G hd_G
  have hmoeb_mul : moebius G = moebius f_w * moebius M_odd :=
    hcop_fw_Modd.isRelPrime.moebius_mul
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
  calc moebius f_w = (moebius f_w * moebius M_odd) * moebius M_odd := by
        rw [mul_assoc, hModd_sq, mul_one]
    _ = ((-1 : ℤ) ^ (r.natDegree + M_odd.natDegree) * (psi2 a const_F * psi2 a sum_F)) *
          moebius M_odd := by rw [hmoeb_G]
    _ = ε * psi2 a sum_F := by simp only [ε]; ring

open Classical in
/-- **Master `M`-Twisted Sub-Fibre Freezing Theorem (for Twin Primes!)**:
For a finite field `F` of characteristic `2` with `|F| = 2 ^ a`, an algebraically closed extension
`L / F`, monic `r, M ∈ F[X]` with `IsCoprime r M`, `M.natDegree < r.natDegree`, and
odd `m = r.natDegree - M.natDegree`:
setting `Q_T2 = M r' + M' r`, `Q_u = evenPart Q_T2`, `Q_u_mon = C Q_u.leadingCoeff⁻¹ * Q_u`,
`M_pow_u = evenPart ((powPart M) ^ 2)`, `Q_sqf = sqfPart Q_u_mon`, `Q_pow = powPart Q_u_mon`,
`g = normalize (gcd Q_sqf M_pow_u)`, `Q_bad = Q_pow * g`, `Q_good = Q_sqf / g`:
for any multiple `Q_fr` of `Q_bad` and any base `w0` with
`IsCoprime (r + M * fourPowComp w0) (Q_bad(X^2))`:
on `w = w0 + Q_fr * v` with `w.degree < (m + 3) / 4`, `f_w = r + M * fourPowComp w`:
1. `f_w.Monic ∧ f_w.natDegree = r.natDegree`,
2. `f_w.Separable ↔ ∀ β ∈ roots(Q_good), w(β) + u_β ≠ 0`,
3. When `f_w.Separable`, `moebius f_w = ε * psi2 a sum_F` where `ι sum_F = ∑ β ∈ roots(Q_good), γ_β / (w(β) + u_β)`,
4. `γ_β = 0 ↔ (W2 r M)(t₀ β) = 0`,
with `ε ∈ {±1}` and `t₀, γ_β, u_β` completely independent of `v`! -/
theorem moebius_M_twisted_subfibre_eq_psi2 {F L : Type*} [Field F] [Finite F] [CharP F 2]
    {a : ℕ} (hcard : Nat.card F = 2 ^ a) [Field L] [Algebra F L] [IsAlgClosed L]
    {r M Q_fr w0 : F[X]} (hr : r.Monic) (hM : M.Monic) (hcop : IsCoprime r M)
    (hlt : M.natDegree < r.natDegree) (hodd : Odd (r.natDegree - M.natDegree))
    (hQ_dvd :
      powPart (C (evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r)).leadingCoeff⁻¹ *
          evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r)) *
        normalize (EuclideanDomain.gcd
          (sqfPart (C (evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r)).leadingCoeff⁻¹ *
            evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r)))
          (evenPart ((powPart M) ^ 2))) ∣ Q_fr)
    (hcop0 : IsCoprime (r + M * fourPowComp w0)
      ((powPart (C (evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r)).leadingCoeff⁻¹ *
          evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r)) *
        normalize (EuclideanDomain.gcd
          (sqfPart (C (evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r)).leadingCoeff⁻¹ *
            evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r)))
          (evenPart ((powPart M) ^ 2)))).comp (X ^ 2))) :
    let Q_T2 := M * Polynomial.derivative r + Polynomial.derivative M * r
    let Q_u := evenPart Q_T2
    let Q_u_mon := C Q_u.leadingCoeff⁻¹ * Q_u
    let M_pow_u := evenPart ((powPart M) ^ 2)
    let Q_sqf := sqfPart Q_u_mon
    let g := normalize (EuclideanDomain.gcd Q_sqf M_pow_u)
    let Q_good := Q_sqf / g
    let rootsG := (Q_good.map (algebraMap F L)).roots.toFinset
    ∃ (ε : ℤ) (t₀ γ_val u_val : L → L),
      (ε = 1 ∨ ε = -1) ∧
      (Q_good.map (algebraMap F L) = ∏ β ∈ rootsG, (X - C β) ∧ rootsG.card = Q_good.natDegree) ∧
      (∀ β ∈ rootsG, (t₀ β) ^ 2 = β) ∧
      (∀ β ∈ rootsG, (u_val β) ^ 2 =
        r.eval₂ (algebraMap F L) (t₀ β) / M.eval₂ (algebraMap F L) (t₀ β)) ∧
      (∀ β ∈ rootsG, (γ_val β = 0 ↔ (W2 r M).eval₂ (algebraMap F L) (t₀ β) = 0)) ∧
      ∀ v : F[X], (w0 + Q_fr * v).degree < (((r.natDegree - M.natDegree + 3) / 4 : ℕ) : WithBot ℕ) →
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
  obtain ⟨hQT2_mon, _⟩ := Q_T2_monic_of_odd_sub hr hM hlt hodd
  have hQu_ne : Q_u ≠ 0 := by
    intro h0
    have h := Q_T2_eq_evenPart_comp_X_sq r M
    rw [show evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r) = Q_u from rfl,
      h0, Polynomial.zero_comp] at h
    exact hQT2_mon.ne_zero h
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
  have hcop_gM : IsCoprime (Q_good.comp (X ^ 2)) M := hprops.2.2.2.2.2.1
  have hcop_sqfM_b : IsCoprime M_sqf (Q_bad.comp (X ^ 2)) := hprops.2.2.2.2.2.2.1
  have hP2_dvd : ∀ P ∈ primes F, P ∣ M_pow → P ^ 2 ∣ Q_bad.comp (X ^ 2) := hprops.2.2.2.2.2.2.2
  have hQT2_eq : Q_T2 = C c * Q_good.comp (X ^ 2) * Q_bad.comp (X ^ 2) := by
    have hQu_eq : Q_u = C c * Q_good * Q_bad := by
      rw [mul_assoc, hQgb, show Q_u_mon = C c⁻¹ * Q_u from rfl, ← mul_assoc, ← map_mul,
        mul_inv_cancel₀ hc, map_one, one_mul]
    rw [show Q_T2 = M * Polynomial.derivative r + Polynomial.derivative M * r from rfl,
      Q_T2_eq_evenPart_comp_X_sq r M,
      show evenPart (M * Polynomial.derivative r + Polynomial.derivative M * r) = Q_u from rfl,
      hQu_eq, Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.C_comp]
  set rootsG := (Q_good.map ι).roots.toFinset
  have hsplit_card := monic_squarefree_splits_finset (L := L) hQgood_mon hQgood_sqf
  have hsplitG : Q_good.map ι = ∏ β ∈ rootsG, (X - C β) := hsplit_card.1
  -- Choose `t₀, u_val, γ_val` in `L`.
  let t₀ : L → L := fun β ↦ (IsAlgClosed.exists_pow_nat_eq β (by decide : 0 < 2)).choose
  have ht₀ : ∀ β, (t₀ β) ^ 2 = β := fun β ↦
    (IsAlgClosed.exists_pow_nat_eq β (by decide : 0 < 2)).choose_spec
  let u_val : L → L := fun β ↦
    (IsAlgClosed.exists_pow_nat_eq (r.eval₂ ι (t₀ β) / M.eval₂ ι (t₀ β)) (by decide : 0 < 2)).choose
  have hu : ∀ β, (u_val β) ^ 2 = r.eval₂ ι (t₀ β) / M.eval₂ ι (t₀ β) := fun β ↦
    (IsAlgClosed.exists_pow_nat_eq _ (by decide : 0 < 2)).choose_spec
  set N1 := Polynomial.hasseDeriv 1 (r * M ^ 3)
  set N2 := Polynomial.hasseDeriv 2 (r * M ^ 3)
  set N3 := Polynomial.hasseDeriv 3 (r * M ^ 3)
  let γ_val : L → L := fun β ↦
    (IsAlgClosed.exists_pow_nat_eq
      ((N2.eval₂ ι (t₀ β)) ^ 3 / ((N3.eval₂ ι (t₀ β)) ^ 2 * (M.eval₂ ι (t₀ β)) ^ 4))
      (by decide : 0 < 2)).choose
  have hγ : ∀ β, (γ_val β) ^ 2 =
      (N2.eval₂ ι (t₀ β)) ^ 3 / ((N3.eval₂ ι (t₀ β)) ^ 2 * (M.eval₂ ι (t₀ β)) ^ 4) := fun β ↦
    (IsAlgClosed.exists_pow_nat_eq _ (by decide : 0 < 2)).choose_spec
  -- Show `M(t₀ β) ≠ 0`, `N3(t₀ β) ≠ 0`, and `γ_val β = 0 ↔ (W2 r M)(t₀ β) = 0` for `β ∈ rootsG`.
  have hM_ne_G : ∀ β ∈ rootsG, M.eval₂ ι (t₀ β) ≠ 0 := by
    intro β hβ
    have hQg0 : (Q_good.comp (X ^ 2)).eval₂ ι (t₀ β) = 0 := by
      rw [Polynomial.eval₂_comp, Polynomial.eval₂_pow, Polynomial.eval₂_X, ht₀ β,
        ← Polynomial.eval_map, hsplitG, Polynomial.eval_prod]
      exact Finset.prod_eq_zero hβ (by simp)
    obtain ⟨x, y, hxy⟩ := hcop_gM
    have hev := congrArg (Polynomial.eval₂ ι (t₀ β)) hxy
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_one, hQg0,
      mul_zero, zero_add] at hev
    intro h0; rw [h0, mul_zero] at hev; exact zero_ne_one hev
  have hQT2_zero_G : ∀ β ∈ rootsG, Q_T2.eval₂ ι (t₀ β) = 0 := by
    intro β hβ
    have hQg0 : (Q_good.comp (X ^ 2)).eval₂ ι (t₀ β) = 0 := by
      rw [Polynomial.eval₂_comp, Polynomial.eval₂_pow, Polynomial.eval₂_X, ht₀ β,
        ← Polynomial.eval_map, hsplitG, Polynomial.eval_prod]
      exact Finset.prod_eq_zero hβ (by simp)
    rw [hQT2_eq]; simp [hQg0]
  have hN3_ne_G : ∀ β ∈ rootsG, N3.eval₂ ι (t₀ β) ≠ 0 := by
    intro β hβ
    have hQg0 : (Q_good.map ι).eval β = 0 := by
      rw [hsplitG, Polynomial.eval_prod]; exact Finset.prod_eq_zero hβ (by simp)
    have hQT2_comp : Q_T2 = (C c * Q_good * Q_bad).comp (X ^ 2) := by
      symm
      rw [Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.C_comp]
      exact hQT2_eq.symm
    have hN3_ev : N3.eval₂ ι (t₀ β) =
        (M.eval₂ ι (t₀ β)) ^ 2 *
          (ι c * (Polynomial.derivative (Q_good.map ι)).eval β * Q_bad.eval₂ ι β) := by
      rw [show N3 = Polynomial.hasseDeriv 3 (r * M ^ 3) from rfl, hasseDeriv_three_mul_cube r M,
        Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
        show M * Polynomial.derivative r + Polynomial.derivative M * r = Q_T2 from rfl,
        hQT2_zero_G β hβ, mul_zero, add_zero, hQT2_comp, hasseDeriv_two_comp_X_sq,
        Polynomial.eval₂_comp]
      simp only [Polynomial.eval₂_pow, Polynomial.eval₂_X, ht₀ β]
      congr 1
      rw [← Polynomial.eval_map, ← Polynomial.derivative_map, Polynomial.map_mul,
        Polynomial.map_mul, Polynomial.map_C]
      simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hQg0, mul_zero, add_zero,
        Polynomial.eval_map]
    have hGd_ne : (Polynomial.derivative (Q_good.map ι)).eval β ≠ 0 := by
      rw [hsplitG, Polynomial.derivative_prod_finset, Polynomial.eval_finsetSum,
        Finset.sum_eq_single β]
      · simp only [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
          sub_zero, mul_one, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C]
        rw [Finset.prod_ne_zero_iff]
        intro γ hγ; exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hγ).symm
      · intro γ _ hγβ
        rw [Polynomial.eval_mul, Polynomial.eval_prod]
        exact mul_eq_zero_of_left
          (Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hγβ.symm, hβ⟩) (by simp)) _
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
  have hγ_zero_iff : ∀ β ∈ rootsG, γ_val β = 0 ↔ (W2 r M).eval₂ ι (t₀ β) = 0 := by
    intro β hβ
    have hN2_ev : N2.eval₂ ι (t₀ β) = (M.eval₂ ι (t₀ β)) ^ 2 * (W2 r M).eval₂ ι (t₀ β) := by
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
      · have hN2_0 : N2.eval₂ ι (t₀ β) = 0 := eq_zero_of_pow_eq_zero h3
        rw [hN2_ev] at hN2_0
        exact (mul_eq_zero.mp hN2_0).resolve_left (pow_ne_zero 2 hMne)
      · exact absurd hden (mul_ne_zero (pow_ne_zero 2 hN3ne) (pow_ne_zero 4 hMne))
    · intro hW0
      have hsq := hγ β
      rw [hN2_ev, hW0, mul_zero, zero_pow (by decide : 3 ≠ 0), zero_div] at hsq
      exact eq_zero_of_pow_eq_zero hsq
  -- Build the frozen base constants (`U4_0`, `C_1`, `C_inf`, `ε`) independent of `v`!
  set f0 := r + M * fourPowComp w0
  set QgT := Q_good.comp (X ^ 2)
  set QbT := Q_bad.comp (X ^ 2)
  set A2 := M_sqf ^ 7
  set A3 := QgT ^ 2
  set A4 := C (c ^ 2) * M_pow ^ 7 * QbT ^ 2
  have hMsqf_dvd_M : M_sqf ∣ M := ⟨M_pow, (sqfPart_mul_powPart hM).symm⟩
  have hMpow_dvd_M : M_pow ∣ M := ⟨M_sqf, by rw [mul_comm, sqfPart_mul_powPart hM]⟩
  have hcop_f0_M : IsCoprime f0 M := isCoprime_of_dvd_sub hcop ⟨fourPowComp w0, by simp [f0]⟩
  have hcop_A4_base : IsCoprime A4 (f0 * A2 * A3) := by
    have hcop_c : IsCoprime (C (c ^ 2)) (f0 * A2 * A3) :=
      (isCoprime_C_right (pow_ne_zero 2 hc) _).symm
    have hcop_Mpow_f0 : IsCoprime M_pow f0 :=
      (isCoprime_of_dvd_right hcop_f0_M hMpow_dvd_M).symm
    have hcop_Mpow_Msqf : IsCoprime M_pow M_sqf := (isCoprime_sqfPart_powPart M).symm
    have hcop_Mpow_QgT : IsCoprime M_pow QgT :=
      (isCoprime_of_dvd_right hcop_gM hMpow_dvd_M).symm
    have hcop_Mpow : IsCoprime (M_pow ^ 7) (f0 * A2 * A3) :=
      ((hcop_Mpow_f0.mul_right hcop_Mpow_Msqf.pow_right).mul_right hcop_Mpow_QgT.pow_right).pow_left
    have hcop_QbT : IsCoprime (QbT ^ 2) (f0 * A2 * A3) :=
      ((hcop0.symm.mul_right hcop_sqfM_b.symm.pow_right).mul_right
        (isCoprime_comp_X_sq hcop_gb).symm.pow_right).pow_left
    exact (hcop_c.mul_left hcop_Mpow).mul_left hcop_QbT
  set N0 := X ^ 3 * (N2 ^ 3 + N1 * N2 * N3 + N1 ^ 2 * Polynomial.hasseDeriv 4 (f0 * M ^ 3))
  have hU4_0_ex : ∃ U4_0 : F[X], A4 ∣ f0 * A2 * A3 * U4_0 - N0 := by
    obtain ⟨x, y, hxy⟩ := hcop_A4_base
    refine ⟨y * N0, -(x * N0), ?_⟩
    have hmul := congrArg (· * N0) hxy
    linear_combination hmul
  obtain ⟨U4_0, hU4_0⟩ := hU4_0_ex
  -- Fix a root enumeration `γ_odd : Fin M_odd.natDegree → L` of `M_odd` and build frozen `C_1 ∈ F`.
  obtain ⟨hModd_mon, hModd_sqf, _, hM_odd_half, hMpowOdd_mon, _, _, _, _⟩ := oddMultPart_props hM
  have hModd_sep : M_odd.Separable := PerfectField.separable_iff_squarefree.mpr hModd_sqf
  have hModd_roots_card : (M_odd.map ι).roots.card = M_odd.natDegree := by
    rw [← hModd_mon.natDegree_map ι]
    exact (Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits _)).symm
  let l_odd : List L := (M_odd.map ι).roots.toList
  have hl_odd_len : l_odd.length = M_odd.natDegree := by
    rw [Multiset.length_toList, hModd_roots_card]
  let γ_odd : Fin M_odd.natDegree → L := fun j ↦ l_odd.get (j.cast hl_odd_len.symm)
  have hsplit_Modd : M_odd.map ι = ∏ j : Fin M_odd.natDegree, (X - C (γ_odd j)) := by
    have hprod_ms : M_odd.map ι = ((M_odd.map ι).roots.map (fun r ↦ X - C r)).prod :=
      (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hModd_mon.map ι)
        (by rw [hModd_roots_card, hModd_mon.natDegree_map])).symm
    rw [hprod_ms, show (M_odd.map ι).roots = (l_odd : Multiset L) from (Multiset.coe_toList _).symm,
      Multiset.map_coe, Multiset.prod_coe]
    have hfin : (l_odd.map (fun r ↦ X - C r)).prod = ∏ i : Fin l_odd.length, (X - C (l_odd.get i)) := by
      rw [← List.prod_ofFn]
      congr 1
      apply List.ext_getElem <;> simp
    rw [hfin]
    exact Fintype.prod_equiv (finCongr hl_odd_len) _ _ (fun i ↦ by simp [γ_odd])
  set rootsMsqf := (M_sqf.map ι).roots.toFinset
  set rootsModd := (M_odd.map ι).roots.toFinset
  set rootsMpowOdd := (M_powOdd.map ι).roots.toFinset
  set C_1_L : L :=
    ((Nat.choose r.natDegree 2 + r.natDegree * rootsModd.card : ℕ) : L) +
      delta2Roots γ_odd +
      (∑ γ ∈ rootsMsqf, ∑ γ' ∈ rootsModd.erase γ, γ ^ 3 / (γ + γ') ^ 3) +
      (∑ γ ∈ rootsMpowOdd, γ ^ 3 * hasseP3 (f0.map ι) γ)
  -- Show `C_1_L` lies in `F` (fixed by `x ↦ x ^ (2 ^ a)`).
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
    have hpow_comm : ∀ (x : L) (k : ℕ), (x ^ k) ^ (2 ^ a) = (x ^ (2 ^ a)) ^ k := fun x k ↦ by
      rw [← pow_mul, mul_comm, pow_mul]
    have hfinj : Function.Injective (fun x : L ↦ x ^ (2 ^ a)) := by
      intro x y hxy
      dsimp only at hxy
      have h0 : (x + y) ^ (2 ^ a) = 0 := by rw [add_pow_two_pow, hxy, CharTwo.add_self_eq_zero]
      have hxy0 : x + y = 0 := by
        have : ∀ k (z : L), z ^ (2 ^ k) = 0 → z = 0 := fun k ↦ by
          induction k with
          | zero => intro z hz; simpa using hz
          | succ k ih =>
            intro z hz; rw [pow_succ, pow_mul, sq, mul_eq_zero, or_self] at hz; exact ih z hz
        exact this a (x + y) h0
      exact CharTwo.add_eq_zero.mp hxy0
    have h3 : (∑ γ ∈ rootsMsqf, ∑ γ' ∈ rootsModd.erase γ, γ ^ 3 / (γ + γ') ^ 3) ^ (2 ^ a) =
        ∑ γ ∈ rootsMsqf, ∑ γ' ∈ rootsModd.erase γ, γ ^ 3 / (γ + γ') ^ 3 := by
      refine sum_pow_two_pow_eq_self_of_equivariant a hrootsMsqf_frob _ fun γ _ ↦ ?_
      rw [sum_pow_two_pow]
      have himg : (rootsModd.erase γ).image (fun x ↦ x ^ (2 ^ a)) =
          rootsModd.erase (γ ^ (2 ^ a)) := by
        have himg_all : rootsModd.image (fun x ↦ x ^ (2 ^ a)) = rootsModd :=
          Finset.eq_of_subset_of_card_le
            (fun x hx ↦ by obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx; exact hrootsModd_frob y hy)
            (by rw [Finset.card_image_of_injective _ hfinj])
        rw [Finset.image_erase hfinj, himg_all]
      calc ∑ γ' ∈ rootsModd.erase γ, (γ ^ 3 / (γ + γ') ^ 3) ^ (2 ^ a)
          = ∑ γ' ∈ rootsModd.erase γ, (γ ^ (2 ^ a)) ^ 3 / (γ ^ (2 ^ a) + γ' ^ (2 ^ a)) ^ 3 := by
            refine Finset.sum_congr rfl fun γ' _ ↦ ?_
            rw [div_pow, hpow_comm _ 3, hpow_comm _ 3, add_pow_two_pow]
        _ = ∑ x ∈ (rootsModd.erase γ).image (fun y ↦ y ^ (2 ^ a)),
              (γ ^ (2 ^ a)) ^ 3 / (γ ^ (2 ^ a) + x) ^ 3 :=
            (Finset.sum_image (f := fun x ↦ (γ ^ (2 ^ a)) ^ 3 / (γ ^ (2 ^ a) + x) ^ 3)
              (fun y₁ _ y₂ _ h ↦ hfinj h)).symm
        _ = ∑ γ' ∈ rootsModd.erase (γ ^ (2 ^ a)), (γ ^ (2 ^ a)) ^ 3 / (γ ^ (2 ^ a) + γ') ^ 3 := by
            rw [himg]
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
        X ^ 3 * (Polynomial.hasseDeriv 2 (f0 * M ^ 3) ^ 3 +
          Polynomial.hasseDeriv 1 (f0 * M ^ 3) * Polynomial.hasseDeriv 2 (f0 * M ^ 3) *
            Polynomial.hasseDeriv 3 (f0 * M ^ 3) +
          Polynomial.hasseDeriv 1 (f0 * M ^ 3) ^ 2 * Polynomial.hasseDeriv 4 (f0 * M ^ 3)) := by
    simpa only [A4, A2, A3, N0, N1, N2, N3, f0,
      hasseDeriv_mul_cube_add_fourPowComp r M w0 (Or.inl rfl),
      hasseDeriv_mul_cube_add_fourPowComp r M w0 (Or.inr (Or.inl rfl)),
      hasseDeriv_mul_cube_add_fourPowComp r M w0 (Or.inr (Or.inr rfl))] using hU4_0
  set C_inf_F : F :=
    ((Nat.choose (r.natDegree + 3 * M.natDegree) 4 : ℕ) : F) +
      resInfty (X ^ 3 * (N2 ^ 3 + N1 * N2 * N3)) (r * M ^ 3 * N1 ^ 2)
  set const_F : F := C_1_F + C_inf_F + resInfty U4_0 A4
  let ε : ℤ := moebius M_odd * (-1 : ℤ) ^ (r.natDegree + M_odd.natDegree) * psi2 a const_F
  have hrootsG_frob : ∀ β ∈ rootsG, β ^ (2 ^ a) ∈ rootsG := fun β hβ ↦
    frob_mem_roots_toFinset hcard hQgood_mon.ne_zero hβ
  refine ⟨ε, t₀, γ_val, u_val, ?_, hsplit_card, fun β _ ↦ ht₀ β, fun β _ ↦ hu β, hγ_zero_iff, ?_⟩
  · -- `ε = 1 ∨ ε = -1`
    have h1 : moebius M_odd = 1 ∨ moebius M_odd = -1 :=
      moebius_eq_one_or_neg_one_of_squarefree hModd_mon hModd_sqf
    have h2 : (-1 : ℤ) ^ (r.natDegree + M_odd.natDegree) = 1 ∨
        (-1 : ℤ) ^ (r.natDegree + M_odd.natDegree) = -1 := neg_one_pow_eq_or ℤ _
    have h3 : psi2 a const_F = 1 ∨ psi2 a const_F = -1 := by unfold psi2; split_ifs <;> simp
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
      simp [ε, h1, h2, h3]
  · -- Main sub-fibre statement for each `v`.
    intro v hv
    exact moebius_M_twisted_step hcard hr hM hcop hlt hodd hc hQgood_mon hQbad_mon hQT2_eq
      hcop_gb hcop_gM hcop_sqfM_b hP2_dvd hQ_dvd hcop0 hsplitG hrootsG_frob ht₀ hu hγ hM_ne_G
      hU4_0_raw hsplit_Modd hC1_F rfl hv

/-- **Route (a) Even-`m` Split Helper Lemma**:
For `f = a₀ + M * g` with `g` monic of even degree `m ≥ 2`, splitting `g = C c₀ + X * g₁`
(with `c₀ = g.coeff 0`, `g₁ = g.divX`) expresses `f = (a₀ + C c₀ * M) + (X * M) * g₁`
where `g₁` is monic of odd degree `m - 1`. -/
theorem even_deg_split_odd {F : Type*} [Field F] {a₀ M g : F[X]} {m : ℕ}
    (hg : g.Monic) (hdeg : g.natDegree = m) (heven : Even m) (hm : 2 ≤ m) :
    let c₀ := g.coeff 0
    let g₁ := g.divX
    g₁.Monic ∧ g₁.natDegree = m - 1 ∧ Odd g₁.natDegree ∧
      a₀ + M * g = (a₀ + C c₀ * M) + (X * M) * g₁ := by
  set c₀ := g.coeff 0
  set g₁ := g.divX
  have hg_split : g = C c₀ + X * g₁ := by
    have h := Polynomial.X_mul_divX_add g
    linear_combination -h
  have hdeg_le : g₁.natDegree ≤ m - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [Polynomial.coeff_divX]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hcoeff : g₁.coeff (m - 1) = 1 := by
    rw [Polynomial.coeff_divX, show m - 1 + 1 = m by omega, ← hdeg]
    exact hg.coeff_natDegree
  have hdeg_eq : g₁.natDegree = m - 1 :=
    le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; exact one_ne_zero))
  have hg₁_mon : g₁.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg_eq, hcoeff]
  have hodd : Odd g₁.natDegree := by
    rcases heven with ⟨k, hk⟩
    exact ⟨k - 1, by omega⟩
  refine ⟨hg₁_mon, hdeg_eq, hodd, ?_⟩
  rw [hg_split]
  ring

end MTwistedFibre

end ChowlaAndTwinPrimeOverFqT
