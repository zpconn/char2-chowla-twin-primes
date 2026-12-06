import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Finset.Powerset
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.Sign
import Statements

/-!
# Characteristic-2 Berlekamp–Swan / Stickelberger–Swan Theorem and Newton–Hasse Residue Formula

Implements three foundational algebraic components over finite fields of characteristic `2`:

1. **Trace and additive character (`trace2`, `psi2`)**: the absolute trace
   `Tr_{𝔽_{2^a}/𝔽_2}(x) = ∑_{r < a} x^{2^r}` and the additive character `ψ₂(x) = (-1)^{Tr(x)}`.
2. **Characteristic-2 Stickelberger–Swan theorem (`moebius_eq_neg_one_pow_mul_psi2`)**:
   for a monic separable polynomial `f ∈ 𝔽_{2^a}[T]` splitting with roots `α₁, …, α_n` in an
   extension field `L`, `μ(f) = (-1)^{deg f} ψ₂(δ₂(f))`, where
   `δ₂(f) = ∑_{i < j} (α_i α_j) / (α_i + α_j)² ∈ 𝔽_{2^a}`.
3. **Algebraic residue at infinity (`resInfty`) and Newton–Hasse residue theorem
   (`delta2Roots_eq_hasse_sum`, `delta2Roots_eq_resInfty`, `moebius_eq_resInfty_formula`)**:
   computes `δ₂(f)` purely rationally from `f` and its Hasse derivatives `f₁, f₂, f₃` via
   `δ₂(f) = C(n, 2) + C(n, 4) + res_∞(N₁₂ / (f f₁²)) + res_∞(V / f₁²)`, where
   `N₁₂ = X³ (f₂³ + f₁ f₂ f₃)` and `f₁² ∣ f V - N₁₂`.
-/

set_option autoImplicit false

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial UniqueFactorizationMonoid
open scoped Polynomial

/-! ## §1. Characteristic-2 Finite Field Trace and Additive Character -/

section Char2Trace

/-- In characteristic 2, `(x + y) ^ (2 ^ r) = x ^ (2 ^ r) + y ^ (2 ^ r)`. -/
lemma add_pow_two_pow {R : Type*} [CommSemiring R] [CharP R 2] (r : ℕ) (x y : R) :
    (x + y) ^ (2 ^ r) = x ^ (2 ^ r) + y ^ (2 ^ r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, pow_mul, ih, CharTwo.add_sq, ← pow_mul, ← pow_mul]

/-- In characteristic 2, `(∑ i ∈ s, f i) ^ (2 ^ r) = ∑ i ∈ s, (f i) ^ (2 ^ r)`. -/
lemma sum_pow_two_pow {ι R : Type*} [CommSemiring R] [CharP R 2] (r : ℕ)
    (s : Finset ι) (f : ι → R) :
    (∑ i ∈ s, f i) ^ (2 ^ r) = ∑ i ∈ s, (f i) ^ (2 ^ r) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [zero_pow (pow_ne_zero r (by norm_num : (2 : ℕ) ≠ 0))]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_pow_two_pow, ih, Finset.sum_insert ha]

/-- Every element of a finite field `F` with `|F| = 2 ^ a` satisfies `x ^ (2 ^ a) = x`. -/
lemma pow_two_pow_eq_self_of_card {F : Type*} [Field F] [Finite F] {a : ℕ}
    (hcard : Nat.card F = 2 ^ a) (x : F) : x ^ (2 ^ a) = x := by
  have : Fintype F := Fintype.ofFinite F
  have h : Fintype.card F = 2 ^ a := by rw [← Nat.card_eq_fintype_card, hcard]
  rw [← h]
  exact FiniteField.pow_card x

variable {F : Type*} [Field F]

/-- The characteristic-2 trace `Tr_a(x) = ∑_{r < a} x^{2^r}`. -/
def trace2 (a : ℕ) (x : F) : F :=
  ∑ r ∈ Finset.range a, x ^ (2 ^ r)

@[simp]
lemma trace2_zero (a : ℕ) : trace2 a (0 : F) = 0 := by
  unfold trace2
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  exact zero_pow (pow_ne_zero r (by norm_num : (2 : ℕ) ≠ 0))

lemma trace2_map {L : Type*} [Field L] (φ : F →+* L) (a : ℕ) (x : F) :
    trace2 a (φ x) = φ (trace2 a x) := by
  unfold trace2
  rw [map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_pow]

open Classical in
/-- The standard additive character `ψ₂(x) = (-1)^{Tr_a(x)} ∈ {±1}` on a char-2 field. -/
noncomputable def psi2 (a : ℕ) (x : F) : ℤ :=
  if trace2 a x = 0 then 1 else -1

@[simp]
lemma psi2_zero (a : ℕ) : psi2 a (0 : F) = 1 := by
  simp [psi2]

lemma psi2_map {L : Type*} [Field L] [Algebra F L] (a : ℕ) (x : F) :
    psi2 a (algebraMap F L x) = psi2 a x := by
  unfold psi2
  rw [trace2_map (algebraMap F L) a x, map_eq_zero_iff (algebraMap F L) (algebraMap F L).injective]

variable [CharP F 2]

lemma trace2_add (a : ℕ) (x y : F) : trace2 a (x + y) = trace2 a x + trace2 a y := by
  unfold trace2
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  exact add_pow_two_pow r x y

lemma trace2_telescope {L : Type*} [Field L] [CharP L 2] (a : ℕ) (β : L) :
    trace2 a (β ^ 2 + β) = β ^ (2 ^ a) + β := by
  induction a with
  | zero =>
    simp [trace2, CharTwo.add_self_eq_zero]
  | succ a ih =>
    unfold trace2 at ih ⊢
    rw [Finset.sum_range_succ, ih, add_pow_two_pow, ← pow_mul, ← pow_succ']
    rw [add_assoc, add_comm β, ← add_assoc, add_comm (β ^ 2 ^ (a + 1)), CharTwo.add_cancel_left]

lemma trace2_artin_schreier (a : ℕ) (x : F) (hx : x ^ (2 ^ a) = x) :
    trace2 a (x ^ 2 + x) = 0 := by
  rw [trace2_telescope, hx, CharTwo.add_self_eq_zero]

lemma trace2_sq (a : ℕ) (x : F) (hx : x ^ (2 ^ a) = x) :
    trace2 a (x ^ 2) = trace2 a x := by
  have h := trace2_artin_schreier a x hx
  rw [trace2_add] at h
  exact CharTwo.add_eq_zero.mp h

lemma trace2_sq_eq_sq_trace2 (a : ℕ) (x : F) :
    trace2 a (x ^ 2) = (trace2 a x) ^ 2 := by
  unfold trace2
  rw [CharTwo.sum_sq]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← pow_mul, ← pow_mul, mul_comm 2 (2 ^ r)]

lemma trace2_eq_zero_or_one (a : ℕ) (x : F) (hx : x ^ (2 ^ a) = x) :
    trace2 a x = 0 ∨ trace2 a x = 1 := by
  have hsq : (trace2 a x) ^ 2 = trace2 a x := by
    rw [← trace2_sq_eq_sq_trace2, trace2_sq a x hx]
  have hmul : trace2 a x * (trace2 a x - 1) = 0 := by
    rw [mul_sub, mul_one, ← sq, hsq, sub_self]
  rcases mul_eq_zero.mp hmul with h | h
  · exact Or.inl h
  · exact Or.inr (sub_eq_zero.mp h)

lemma psi2_add (a : ℕ) (x y : F) (hx : x ^ (2 ^ a) = x) (hy : y ^ (2 ^ a) = y) :
    psi2 a (x + y) = psi2 a x * psi2 a y := by
  unfold psi2
  rcases trace2_eq_zero_or_one a x hx with htx | htx <;>
    rcases trace2_eq_zero_or_one a y hy with hty | hty <;>
    simp [trace2_add, htx, hty, CharTwo.add_self_eq_zero]

lemma psi2_sq (a : ℕ) (x : F) (hx : x ^ (2 ^ a) = x) :
    psi2 a (x ^ 2) = psi2 a x := by
  unfold psi2
  rw [trace2_sq a x hx]

lemma psi2_artin_schreier (a : ℕ) (x : F) (hx : x ^ (2 ^ a) = x) :
    psi2 a (x ^ 2 + x) = 1 := by
  unfold psi2
  simp [trace2_artin_schreier a x hx]

lemma psi2_eq_neg_one_pow_of_trace2_eq_natCast (a : ℕ) (x : F) {k : ℕ}
    (hk : trace2 a x = (k : F)) : psi2 a x = (-1 : ℤ) ^ k := by
  unfold psi2
  rw [hk, CharTwo.natCast_eq_ite]
  by_cases he : Even k
  · simp [he, he.neg_one_pow]
  · have ho : Odd k := Nat.not_even_iff_odd.mp he
    simp [he, ho.neg_one_pow]

end Char2Trace

/-! ## §2. Characteristic-2 Stickelberger–Swan Theorem -/

section StickelbergerSwan

/-- The Berlekamp–Swan root invariant `δ₂(α) = ∑_{i < j} (α_i α_j) / (α_i + α_j)²`. -/
def delta2Roots {L : Type*} [Field L] {n : ℕ} (α : Fin n → L) : L :=
  ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
    (α p.1 * α p.2) / (α p.1 + α p.2) ^ 2

/-- The set of strictly ordered pairs `(i, j)` in `Fin n × Fin n`. -/
private def pairsLT (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)

/-- Number of inversions of a permutation `π : Equiv.Perm (Fin n)`. -/
private def invCount {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  ((pairsLT n).filter (fun p ↦ π p.2 < π p.1)).card

/-- The induced bijection `(i, j) ↦ (min (π i) (π j), max (π i) (π j))` on `pairsLT n`. -/
private def pairMap {n : ℕ} (π : Equiv.Perm (Fin n)) (p : Fin n × Fin n) : Fin n × Fin n :=
  (min (π p.1) (π p.2), max (π p.1) (π p.2))

private lemma pairMap_mem {n : ℕ} (π : Equiv.Perm (Fin n)) {p : Fin n × Fin n}
    (hp : p ∈ pairsLT n) : pairMap π p ∈ pairsLT n := by
  simp only [pairsLT, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  have hne : π p.1 ≠ π p.2 := fun h ↦ hp.ne (π.injective h)
  rcases lt_or_gt_of_ne hne with h | h
  · simp [pairMap, min_eq_left h.le, max_eq_right h.le, h]
  · simp [pairMap, min_eq_right h.le, max_eq_left h.le, h]

private lemma pairMap_invol {n : ℕ} (π : Equiv.Perm (Fin n)) {p : Fin n × Fin n}
    (hp : p ∈ pairsLT n) : pairMap π⁻¹ (pairMap π p) = p := by
  simp only [pairsLT, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  have hne : π p.1 ≠ π p.2 := fun h ↦ hp.ne (π.injective h)
  rcases lt_or_gt_of_ne hne with h | h
  · simp [pairMap, min_eq_left h.le, max_eq_right h.le, min_eq_left hp.le, max_eq_right hp.le]
  · simp [pairMap, min_eq_right h.le, max_eq_left h.le, min_eq_right hp.le, max_eq_left hp.le]

private lemma pairMap_injOn {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Set.InjOn (pairMap π) (pairsLT n) := by
  intro p hp q hq h
  have := congrArg (pairMap π⁻¹) h
  rwa [pairMap_invol π hp, pairMap_invol π hq] at this

private lemma pairMap_surjOn {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Set.SurjOn (pairMap π) (pairsLT n) (pairsLT n) := by
  intro q hq
  refine ⟨pairMap π⁻¹ q, pairMap_mem π⁻¹ hq, ?_⟩
  simpa using pairMap_invol π⁻¹ hq

/-- `Equiv.Perm.sign π = (-1 : ℤˣ) ^ invCount π` for `π : Equiv.Perm (Fin n)`. -/
private lemma perm_sign_eq_neg_one_pow_invCount {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign π = (-1 : ℤˣ) ^ invCount π := by
  have hsignAux : Equiv.Perm.sign π = Equiv.Perm.signAux π := by
    induction π using Equiv.Perm.swap_induction_on with
    | one => simp
    | swap_mul σ x y hxy ih =>
      rw [map_mul, Equiv.Perm.sign_swap hxy, ih, Equiv.Perm.signAux_mul,
        Equiv.Perm.signAux_swap hxy]
  rw [hsignAux, Equiv.Perm.signAux]
  have hbij :
      (∏ x ∈ Equiv.Perm.finPairsLT n, if π x.1 ≤ π x.2 then (-1 : ℤˣ) else 1) =
        ∏ p ∈ pairsLT n, if π p.2 < π p.1 then (-1 : ℤˣ) else 1 := by
    refine Finset.prod_bij (fun x _ ↦ (x.2, x.1)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [pairsLT, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Equiv.Perm.mem_finPairsLT.mp hx
    · rintro ⟨a₁, a₂⟩ _ ⟨b₁, b₂⟩ _ h
      cases h
      rfl
    · intro p hp
      refine ⟨⟨p.2, p.1⟩, Equiv.Perm.mem_finPairsLT.mpr ?_, rfl⟩
      simpa [pairsLT] using hp
    · intro x hx
      have hlt : x.2 < x.1 := Equiv.Perm.mem_finPairsLT.mp hx
      have hne : π x.1 ≠ π x.2 := fun h ↦ hlt.ne' (π.injective h)
      have hiff : π x.1 ≤ π x.2 ↔ π x.1 < π x.2 := ⟨fun h ↦ lt_of_le_of_ne h hne, le_of_lt⟩
      simp [hiff]
  rw [hbij, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rfl

/-- Any field extension `L / F` of a char-2 field `F` has `CharP L 2`. -/
private lemma charP_two_of_algebra (F : Type*) {L : Type*} [Field F] [CharP F 2]
    [Field L] [Algebra F L] : CharP L 2 :=
  (algebraMap F L).charP_iff_charP 2 |>.mp inferInstance

/-- The `q`-power Frobenius ring hom `x ↦ x ^ (2 ^ a)` on a char-2 field. -/
private def frobPow {L : Type*} [Field L] [CharP L 2] (a : ℕ) : L →+* L where
  toFun x := x ^ (2 ^ a)
  map_one' := one_pow _
  map_mul' x y := mul_pow x y _
  map_zero' := zero_pow (pow_ne_zero a (by norm_num : (2 : ℕ) ≠ 0))
  map_add' x y := add_pow_two_pow a x y

private lemma frobPow_apply {L : Type*} [Field L] [CharP L 2] (a : ℕ) (x : L) :
    frobPow a x = x ^ (2 ^ a) := rfl

private lemma frobPow_algebraMap {F L : Type*} [Field F] [Finite F] [CharP F 2]
    {a : ℕ} (hcard : Nat.card F = 2 ^ a) [Field L] [CharP L 2] [Algebra F L] (c : F) :
    frobPow a (algebraMap F L c) = algebraMap F L c := by
  rw [frobPow_apply, ← map_pow, pow_two_pow_eq_self_of_card hcard c]

/-- Evaluating a mapped polynomial at a mapped element commutes with ring homomorphisms. -/
private lemma eval_map_apply_self {L : Type*} [CommSemiring L] (φ : L →+* L) (p : L[X]) (x : L) :
    (p.map φ).eval (φ x) = φ (p.eval x) := by
  rw [Polynomial.eval_map, ← Polynomial.eval₂_id (p := p)]
  simp

/-- In any field extension `L / F` with `|F| = 2 ^ a`, the elements of `L` fixed by `x ↦ x ^ (2 ^ a)`
are precisely the image of `algebraMap F L`. -/
private lemma exists_algebraMap_of_pow_two_pow_eq {F L : Type*} [Field F] [Finite F]
    {a : ℕ} (hcard : Nat.card F = 2 ^ a) [Field L] [Algebra F L]
    {x : L} (hx : x ^ (2 ^ a) = x) :
    ∃ c : F, algebraMap F L c = x := by
  classical
  have : Fintype F := Fintype.ofFinite F
  have hcardF : Fintype.card F = 2 ^ a := by rw [← Nat.card_eq_fintype_card, hcard]
  have h1lt : 1 < 2 ^ a := by rw [← hcardF]; exact Fintype.one_lt_card
  let p : L[X] := X ^ (2 ^ a) - X
  have hp_deg : p.natDegree = 2 ^ a := by
    have hlt : (X : L[X]).natDegree < (X ^ (2 ^ a) : L[X]).natDegree := by
      simp [h1lt]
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

/-- Descent of a polynomial `g ∈ L[X]` whose coefficients are fixed by `x ↦ x ^ (2 ^ a)`. -/
private lemma exists_poly_map_eq_of_frobPow_map_eq {F L : Type*} [Field F] [Finite F] [CharP F 2]
    {a : ℕ} (hcard : Nat.card F = 2 ^ a) [Field L] [CharP L 2] [Algebra F L]
    {g : L[X]} (hg : g.map (frobPow a) = g) :
    ∃ g₀ : F[X], g₀.map (algebraMap F L) = g := by
  classical
  have hcoeff : ∀ k : ℕ, ∃ c : F, algebraMap F L c = g.coeff k := fun k ↦ by
    apply exists_algebraMap_of_pow_two_pow_eq hcard
    have := congrArg (fun p : L[X] ↦ p.coeff k) hg
    simpa [Polynomial.coeff_map, frobPow_apply] using this
  let g₀ : F[X] := ∑ k ∈ g.support, Polynomial.monomial k (hcoeff k).choose
  refine ⟨g₀, ?_⟩
  rw [Polynomial.map_sum]
  calc ∑ k ∈ g.support, (Polynomial.monomial k (hcoeff k).choose).map (algebraMap F L)
      = ∑ k ∈ g.support, Polynomial.monomial k (g.coeff k) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Polynomial.map_monomial, (hcoeff k).choose_spec]
    _ = g := g.as_sum_support.symm

/-- Divisibility over `F[X]` descends from divisibility over `L[X]`. -/
private lemma dvd_of_map_dvd {F L : Type*} [Field F] [Field L] [Algebra F L]
    {g₀ P : F[X]} (hdvd : g₀.map (algebraMap F L) ∣ P.map (algebraMap F L)) :
    g₀ ∣ P := by
  by_cases hg₀ : g₀ = 0
  · subst hg₀
    simp only [Polynomial.map_zero, zero_dvd_iff] at hdvd
    have hP : P = 0 := Polynomial.map_injective _ (algebraMap F L).injective (by simpa using hdvd)
    simp [hP]
  · have hmod : P % g₀ = 0 := by
      by_contra hne
      have hdiv_eq : P = g₀ * (P / g₀) + P % g₀ := (EuclideanDomain.div_add_mod P g₀).symm
      have hmap_eq : P.map (algebraMap F L) =
          g₀.map (algebraMap F L) * (P / g₀).map (algebraMap F L) +
            (P % g₀).map (algebraMap F L) := by
        rw [← Polynomial.map_mul, ← Polynomial.map_add, ← hdiv_eq]
      have hdvd_rem : g₀.map (algebraMap F L) ∣ (P % g₀).map (algebraMap F L) := by
        have h1 : (P % g₀).map (algebraMap F L) =
            P.map (algebraMap F L) - g₀.map (algebraMap F L) * (P / g₀).map (algebraMap F L) := by
          rw [hmap_eq]; ring
        rw [h1]
        exact dvd_sub hdvd (dvd_mul_right _ _)
      have hrem_map_ne : (P % g₀).map (algebraMap F L) ≠ 0 := fun h0 ↦
        hne (Polynomial.map_injective _ (algebraMap F L).injective (by simpa using h0))
      have hle : (g₀.map (algebraMap F L)).degree ≤ ((P % g₀).map (algebraMap F L)).degree :=
        Polynomial.degree_le_of_dvd hdvd_rem hrem_map_ne
      rw [Polynomial.degree_map_eq_of_injective (algebraMap F L).injective,
        Polynomial.degree_map_eq_of_injective (algebraMap F L).injective] at hle
      exact (not_le_of_gt (Polynomial.degree_mod_lt P hg₀)) hle
    have hdiv := EuclideanDomain.div_add_mod P g₀
    rw [hmod, add_zero] at hdiv
    exact ⟨P / g₀, hdiv.symm⟩

/-- The roots `α : Fin f.natDegree → L` of a separable polynomial `f` are pairwise distinct. -/
lemma injective_roots_of_separable {F L : Type*} [Field F] [Field L] [Algebra F L]
    {f : F[X]} (hsep : f.Separable) {α : Fin f.natDegree → L}
    (hsplit : f.map (algebraMap F L) = ∏ i : Fin f.natDegree, (X - C (α i))) :
    Function.Injective α := by
  intro i j hij
  by_contra hne
  have hsq : Squarefree (f.map (algebraMap F L)) := hsep.map.squarefree
  have hpair : ({i, j} : Finset (Fin f.natDegree)) ⊆ Finset.univ := Finset.subset_univ _
  have hdvd : (∏ k ∈ ({i, j} : Finset (Fin f.natDegree)), (X - C (α k))) ∣
      ∏ k : Fin f.natDegree, (X - C (α k)) := Finset.prod_dvd_prod_of_subset _ _ _ hpair
  rw [Finset.prod_pair hne, hij, ← hsplit] at hdvd
  have hunit : IsUnit (X - C (α j)) := hsq (X - C (α j)) hdvd
  have hdeg0 : (X - C (α j)).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
  have hdeg1 : (X - C (α j)).natDegree = 1 := Polynomial.natDegree_X_sub_C (α j)
  omega

/-- Construction of the Frobenius permutation `π : Equiv.Perm (Fin f.natDegree)` satisfying
`α (π i) = (α i) ^ (2 ^ a)`. -/
private lemma exists_frob_perm {F L : Type*} [Field F] [Finite F] [CharP F 2]
    {a : ℕ} (hcard : Nat.card F = 2 ^ a) [Field L] [CharP L 2] [Algebra F L]
    {f : F[X]} (hsep : f.Separable) {α : Fin f.natDegree → L}
    (hsplit : f.map (algebraMap F L) = ∏ i : Fin f.natDegree, (X - C (α i))) :
    ∃ π : Equiv.Perm (Fin f.natDegree), ∀ i, α (π i) = (α i) ^ (2 ^ a) := by
  have hinj : Function.Injective α := injective_roots_of_separable hsep hsplit
  have hfrob_comp : (frobPow a).comp (algebraMap F L) = algebraMap F L := by
    ext c
    exact frobPow_algebraMap hcard c
  have hmap_frob : (f.map (algebraMap F L)).map (frobPow a) = f.map (algebraMap F L) := by
    rw [Polynomial.map_map, hfrob_comp]
  have hroot : ∀ i : Fin f.natDegree, ∃ j : Fin f.natDegree, α j = (α i) ^ (2 ^ a) := by
    intro i
    have hev : (f.map (algebraMap F L)).eval ((α i) ^ (2 ^ a)) = 0 := by
      have h0 : (f.map (algebraMap F L)).eval (α i) = 0 := by
        rw [hsplit, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
      rw [← hmap_frob, ← frobPow_apply, eval_map_apply_self, h0, map_zero]
    rw [hsplit, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hev
    obtain ⟨j, _, hj⟩ := hev
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hj
    exact ⟨j, hj.symm⟩
  let g : Fin f.natDegree → Fin f.natDegree := fun i ↦ (hroot i).choose
  have hg_spec : ∀ i, α (g i) = (α i) ^ (2 ^ a) := fun i ↦ (hroot i).choose_spec
  have hg_inj : Function.Injective g := by
    intro i j hij
    have h1 : frobPow a (α i) = frobPow a (α j) := by
      rw [frobPow_apply, frobPow_apply, ← hg_spec i, ← hg_spec j, hij]
    exact hinj ((frobPow a).injective h1)
  have hg_bij : Function.Bijective g := Finite.injective_iff_bijective.mp hg_inj
  exact ⟨Equiv.ofBijective g hg_bij, fun i ↦ hg_spec i⟩

/-- For any monic separable `f ∈ 𝔽_{2^a}[X]` splitting in `L`, `δ₂(α)` lies in `𝔽_{2^a}`. -/
lemma exists_delta2_mem_base {F L : Type*} [Field F] [Finite F] [CharP F 2]
    {a : ℕ} (hcard : Nat.card F = 2 ^ a) [Field L] [Algebra F L]
    {f : F[X]} (hf : f.Monic) (hsep : f.Separable) {α : Fin f.natDegree → L}
    (hsplit : f.map (algebraMap F L) = ∏ i : Fin f.natDegree, (X - C (α i))) :
    ∃ d : F, algebraMap F L d = delta2Roots α := by
  have : CharP L 2 := charP_two_of_algebra F
  have _ := hf
  obtain ⟨π, hπ⟩ := exists_frob_perm hcard hsep hsplit
  apply exists_algebraMap_of_pow_two_pow_eq hcard
  rw [← frobPow_apply, delta2Roots, map_sum]
  change ∑ p ∈ pairsLT f.natDegree, frobPow a ((α p.1 * α p.2) / (α p.1 + α p.2) ^ 2) =
    ∑ p ∈ pairsLT f.natDegree, (α p.1 * α p.2) / (α p.1 + α p.2) ^ 2
  refine Finset.sum_nbij (pairMap π) (fun p hp ↦ pairMap_mem π hp)
    (pairMap_injOn π) (pairMap_surjOn π) ?_
  intro p hp
  have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  have hne : π p.1 ≠ π p.2 := fun h ↦ hlt.ne (π.injective h)
  rw [map_div₀, map_mul, map_pow, map_add, frobPow_apply, frobPow_apply, ← hπ p.1, ← hπ p.2]
  rcases lt_or_gt_of_ne hne with h | h
  · simp [pairMap, min_eq_left h.le, max_eq_right h.le]
  · simp [pairMap, min_eq_right h.le, max_eq_left h.le, mul_comm, add_comm]

/-- Relating the sign of the Frobenius permutation `π` to `moebius f` via the irreducible
factorization of `f`. -/
private lemma moebius_eq_neg_one_pow_mul_perm_sign {F L : Type*} [Field F] [Finite F] [CharP F 2]
    {a : ℕ} (hcard : Nat.card F = 2 ^ a) [Field L] [CharP L 2] [Algebra F L]
    {f : F[X]} (hf : f.Monic) (hsep : f.Separable) {α : Fin f.natDegree → L}
    (hsplit : f.map (algebraMap F L) = ∏ i : Fin f.natDegree, (X - C (α i)))
    {π : Equiv.Perm (Fin f.natDegree)} (hπ : ∀ i, α (π i) = (α i) ^ (2 ^ a)) :
    moebius f = (-1 : ℤ) ^ f.natDegree * (Equiv.Perm.sign π : ℤ) := by
  classical
  have hinj : Function.Injective α := injective_roots_of_separable hsep hsplit
  have hnd : (normalizedFactors f).Nodup :=
    (squarefree_iff_nodup_normalizedFactors hf.ne_zero).mp hsep.squarefree
  let S : Finset F[X] := (normalizedFactors f).toFinset
  have hS_monic : ∀ P ∈ S, P.Monic := fun P hP ↦ by
    rw [Multiset.mem_toFinset] at hP
    rw [← normalize_normalized_factor P hP]
    exact Polynomial.monic_normalize (irreducible_of_normalized_factor P hP).ne_zero
  have hS_irr : ∀ P ∈ S, Irreducible P := fun P hP ↦
    irreducible_of_normalized_factor P (Multiset.mem_toFinset.mp hP)
  have hf_prod : f = ∏ P ∈ S, P := by
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnd,
      Multiset.map_id', prod_normalizedFactors_eq hf.ne_zero, hf.normalize_eq_self]
  have hmoeb : moebius f = (-1 : ℤ) ^ S.card := by
    let S' : Finset (primes F) := S.subtype (· ∈ primes F)
    have hmem' : ∀ P ∈ S, P ∈ primes F := fun P hP ↦ ⟨hS_monic P hP, hS_irr P hP⟩
    have hprod' : f = ∏ P ∈ S', (P : F[X]) := by
      rw [hf_prod, Finset.prod_subtype_eq_prod_filter (fun x ↦ x), Finset.filter_true_of_mem hmem']
    have hcard' : S'.card = S.card := by
      rw [Finset.card_subtype, Finset.filter_true_of_mem hmem']
    rw [hprod', moebius_prod_primes, hcard']
  have hdeg_sum : f.natDegree = ∑ P ∈ S, P.natDegree := by
    conv_lhs => rw [hf_prod]
    exact Polynomial.natDegree_prod_of_monic S id (fun P hP ↦ hS_monic P hP)
  -- For each `P ∈ S`, define `O P` as the set of root indices of `P`.
  let O : F[X] → Finset (Fin f.natDegree) :=
    fun P ↦ Finset.univ.filter (fun i ↦ P.eval₂ (algebraMap F L) (α i) = 0)
  have hO_cover : ∀ i : Fin f.natDegree, ∃ P ∈ S, i ∈ O P := by
    intro i
    have h0 : (f.map (algebraMap F L)).eval (α i) = 0 := by
      rw [hsplit, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [hf_prod, Polynomial.map_prod, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h0
    obtain ⟨P, hPS, hP0⟩ := h0
    exact ⟨P, hPS, by simpa [O, Polynomial.eval_map] using hP0⟩
  have hO_disj : ∀ P ∈ S, ∀ Q ∈ S, P ≠ Q → Disjoint (O P) (O Q) := by
    intro P hPS Q hQS hPQ
    rw [Finset.disjoint_left]
    intro i hiP hiQ
    have hP0 : (P.map (algebraMap F L)).eval (α i) = 0 := by
      simpa [O, Polynomial.eval_map] using hiP
    have hQ0 : (Q.map (algebraMap F L)).eval (α i) = 0 := by
      simpa [O, Polynomial.eval_map] using hiQ
    have hdP : (X - C (α i)) ∣ P.map (algebraMap F L) := Polynomial.dvd_iff_isRoot.mpr hP0
    have hdQ : (X - C (α i)) ∣ Q.map (algebraMap F L) := Polynomial.dvd_iff_isRoot.mpr hQ0
    have hPQ_dvd : P * Q ∣ f := by
      rw [hf_prod]
      have hsub : ({P, Q} : Finset F[X]) ⊆ S := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      simpa [Finset.prod_pair hPQ] using Finset.prod_dvd_prod_of_subset _ _ _ hsub
    have hsq_dvd : (X - C (α i)) * (X - C (α i)) ∣ f.map (algebraMap F L) :=
      (mul_dvd_mul hdP hdQ).trans (by
        rw [← Polynomial.map_mul]
        exact Polynomial.map_dvd (algebraMap F L) hPQ_dvd)
    have hunit : IsUnit (X - C (α i)) := hsep.map.squarefree _ hsq_dvd
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
    have h1 := Polynomial.natDegree_X_sub_C (α i)
    omega
  -- Show `P.map (algebraMap F L) = ∏ i ∈ O P, (X - C (α i))` for every `P ∈ S`.
  have hP_split : ∀ P ∈ S, P.map (algebraMap F L) = ∏ i ∈ O P, (X - C (α i)) := by
    have hdvd_each : ∀ P ∈ S, (∏ i ∈ O P, (X - C (α i))) ∣ P.map (algebraMap F L) := by
      intro P _
      refine Finset.prod_dvd_of_coprime ?_ ?_
      · intro i _ j _ hij
        have hne : α i ≠ α j := fun h ↦ hij (hinj h)
        exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne))
      · intro i hi
        exact Polynomial.dvd_iff_isRoot.mpr (by simpa [O, Polynomial.eval_map] using hi)
    have hcard_le : ∀ P ∈ S, (O P).card ≤ P.natDegree := by
      intro P hPS
      have hPm : (P.map (algebraMap F L)).Monic := (hS_monic P hPS).map _
      have hle := Polynomial.natDegree_le_of_dvd (hdvd_each P hPS) hPm.ne_zero
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ ↦ Polynomial.monic_X_sub_C _),
        (hS_monic P hPS).natDegree_map (algebraMap F L)] at hle
      simpa [Polynomial.natDegree_X_sub_C] using hle
    have hunion : S.biUnion O = Finset.univ := by
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
      exact hO_cover i
    have hsum_card : ∑ P ∈ S, (O P).card = f.natDegree := by
      rw [← Finset.card_biUnion (fun P hPS Q hQS hPQ ↦ hO_disj P hPS Q hQS hPQ), hunion,
        Finset.card_univ, Fintype.card_fin]
    have hcard_eq : ∀ P ∈ S, (O P).card = P.natDegree := by
      intro P hPS
      by_contra hne
      have hlt : (O P).card < P.natDegree := lt_of_le_of_ne (hcard_le P hPS) hne
      have hstrict : ∑ Q ∈ S, (O Q).card < ∑ Q ∈ S, Q.natDegree :=
        Finset.sum_lt_sum (fun Q hQS ↦ hcard_le Q hQS) ⟨P, hPS, hlt⟩
      omega
    intro P hPS
    have hmonL : (∏ i ∈ O P, (X - C (α i))).Monic :=
      Polynomial.monic_prod_of_monic _ _ (fun _ _ ↦ Polynomial.monic_X_sub_C _)
    have hmonR : (P.map (algebraMap F L)).Monic := (hS_monic P hPS).map _
    obtain ⟨q, hq⟩ := hdvd_each P hPS
    have hq_ne : q ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hq; exact hmonR.ne_zero hq
    have hdeg_q : q.natDegree = 0 := by
      have hdeg := congrArg Polynomial.natDegree hq
      rw [Polynomial.natDegree_mul hmonL.ne_zero hq_ne,
        Polynomial.natDegree_prod_of_monic _ _ (fun _ _ ↦ Polynomial.monic_X_sub_C _),
        (hS_monic P hPS).natDegree_map] at hdeg
      simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one] at hdeg
      rw [hcard_eq P hPS] at hdeg
      omega
    have hq_monic : q.Monic := hmonL.of_mul_monic_left (hq ▸ hmonR)
    have hq_one : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq_monic hdeg_q
    rw [hq, hq_one, mul_one]
  have hO_card : ∀ P ∈ S, (O P).card = P.natDegree := by
    intro P hPS
    have h := congrArg Polynomial.natDegree (hP_split P hPS)
    rw [(hS_monic P hPS).natDegree_map,
      Polynomial.natDegree_prod_of_monic _ _ (fun _ _ ↦ Polynomial.monic_X_sub_C _)] at h
    simpa [Polynomial.natDegree_X_sub_C] using h.symm
  -- Each `O P` is `π`-invariant.
  have hO_inv : ∀ P ∈ S, ∀ i, i ∈ O P → π i ∈ O P := by
    intro P _ i hi
    simp only [O, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have h1 : (P.map (algebraMap F L)).eval (α i) = 0 := by
      simpa [Polynomial.eval_map] using hi
    have hfrob_comp : (frobPow a).comp (algebraMap F L) = algebraMap F L := by
      ext c; exact frobPow_algebraMap hcard c
    have h2 : (P.map (algebraMap F L)).eval (frobPow a (α i)) = 0 := by
      have := congrArg (frobPow a) h1
      rw [map_zero, Polynomial.eval_map, Polynomial.hom_eval₂, hfrob_comp] at this
      simpa [Polynomial.eval_map] using this
    rw [frobPow_apply, ← hπ i] at h2
    simpa [Polynomial.eval_map] using h2
  have hO_iff : ∀ P ∈ S, ∀ i, π i ∈ O P ↔ i ∈ O P := by
    intro P hPS i
    refine ⟨fun hpi ↦ ?_, hO_inv P hPS i⟩
    -- Since `π` maps `O P` into `O P` injectively, its image equals `O P`.
    have himg : (O P).image π = O P := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro j hj
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
        exact hO_inv P hPS k hk
      · rw [Finset.card_image_of_injective _ π.injective]
    rw [← himg, Finset.mem_image] at hpi
    obtain ⟨k, hk, hki⟩ := hpi
    rwa [π.injective hki] at hk
  -- Each `O P` is a single orbit of `π` (`SameCycle π`).
  have hO_sameCycle : ∀ P ∈ S, ∀ i ∈ O P, ∀ j ∈ O P, π.SameCycle i j := by
    intro P hPS i₀ hi₀
    let orb : Finset (Fin f.natDegree) := Finset.univ.filter (fun j ↦ π.SameCycle i₀ j)
    have horb_sub : orb ⊆ O P := by
      intro j hj
      have hsc : π.SameCycle i₀ j := (Finset.mem_filter.mp hj).2
      obtain ⟨k, rfl⟩ := hsc
      -- Show `(π ^ k) i₀ ∈ O P` for any `k : ℤ`.
      have hz : ∀ m : ℤ, (π ^ m) i₀ ∈ O P := by
        intro m
        induction m using Int.induction_on with
        | zero => simpa using hi₀
        | succ m ih =>
          rw [add_comm (m : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply]
          exact hO_inv P hPS _ ih
        | pred m ih =>
          rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
          rw [← hO_iff P hPS]
          simpa using ih
      exact hz k
    let g : L[X] := ∏ j ∈ orb, (X - C (α j))
    have hg_frob : g.map (frobPow a) = g := by
      simp only [g, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      refine Finset.prod_bij (fun j _ ↦ π j) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [orb, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        obtain ⟨k, hk⟩ := hj
        exact ⟨k + 1, by rw [add_comm k 1, zpow_add, zpow_one, Equiv.Perm.mul_apply, hk]⟩
      · intro j₁ _ j₂ _ h; exact π.injective h
      · intro j hj
        refine ⟨π⁻¹ j, ?_, π.apply_symm_apply j⟩
        simp only [orb, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        obtain ⟨k, hk⟩ := hj
        exact ⟨k - 1, by rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, hk]⟩
      · intro j _
        rw [frobPow_apply, hπ j]
    obtain ⟨g₀, hg₀⟩ := exists_poly_map_eq_of_frobPow_map_eq hcard hg_frob
    have hg_dvd : g ∣ P.map (algebraMap F L) := by
      rw [hP_split P hPS]
      exact Finset.prod_dvd_prod_of_subset _ _ _ horb_sub
    have hg₀_dvd : g₀ ∣ P := dvd_of_map_dvd (by rwa [hg₀])
    have hg_monic : g.Monic :=
      Polynomial.monic_prod_of_monic _ _ (fun _ _ ↦ Polynomial.monic_X_sub_C _)
    have hg₀_monic : g₀.Monic := by
      rw [Polynomial.Monic, ← (algebraMap F L).injective.eq_iff, map_one,
        ← Polynomial.leadingCoeff_map_of_injective (algebraMap F L).injective, hg₀]
      exact hg_monic.leadingCoeff
    have hi₀orb : i₀ ∈ orb :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Equiv.Perm.SameCycle.refl π i₀⟩
    have horb_pos : 0 < orb.card := Finset.card_pos.mpr ⟨i₀, hi₀orb⟩
    have hg₀_deg : g₀.natDegree = orb.card := by
      have h := congrArg Polynomial.natDegree hg₀
      rw [hg₀_monic.natDegree_map,
        Polynomial.natDegree_prod_of_monic _ _ (fun _ _ ↦ Polynomial.monic_X_sub_C _)] at h
      simpa [Polynomial.natDegree_X_sub_C] using h
    have hg₀_not_unit : ¬ IsUnit g₀ := fun hu ↦ by
      have := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    have hassoc : Associated g₀ P := by
      obtain ⟨q, hq⟩ := hg₀_dvd
      rcases (hS_irr P hPS).isUnit_or_isUnit hq with hu | hu
      · exact absurd hu hg₀_not_unit
      · exact ⟨hu.unit, hq.symm⟩
    have hg₀_eq_P : g₀ = P :=
      Polynomial.eq_of_monic_of_associated hg₀_monic (hS_monic P hPS) hassoc
    have horb_eq_O : orb = O P := by
      refine Finset.eq_of_subset_of_card_le horb_sub ?_
      rw [hO_card P hPS, ← hg₀_eq_P, hg₀_deg]
    intro j hj
    rw [← horb_eq_O] at hj
    exact (Finset.mem_filter.mp hj).2
  -- Build the restriction permutation `σ P` acting as `π` on `O P` and `id` outside.
  let σ : F[X] → Equiv.Perm (Fin f.natDegree) := fun P ↦
    if hPS : P ∈ S then
      { toFun := fun i ↦ if i ∈ O P then π i else i
        invFun := fun i ↦ if i ∈ O P then π⁻¹ i else i
        left_inv := fun i ↦ by
          by_cases hi : i ∈ O P
          · have hpi : π i ∈ O P := hO_inv P hPS i hi
            simp only [hi, hpi, ↓reduceIte]
            exact π.symm_apply_apply i
          · simp [hi]
        right_inv := fun i ↦ by
          by_cases hi : i ∈ O P
          · have hpi : π⁻¹ i ∈ O P := by
              rw [← hO_iff P hPS]; simpa using hi
            simp only [hi, hpi, ↓reduceIte]
            exact π.apply_symm_apply i
          · simp [hi] }
    else 1
  have hσ_apply : ∀ P ∈ S, ∀ i, σ P i = if i ∈ O P then π i else i := fun P hPS i ↦ by
    simp [σ, hPS]
  have hσ_disj : ∀ P ∈ S, ∀ Q ∈ S, P ≠ Q → Equiv.Perm.Disjoint (σ P) (σ Q) := by
    intro P hPS Q hQS hPQ i
    by_cases hiP : i ∈ O P
    · right
      have hiQ : i ∉ O Q := Finset.disjoint_left.mp (hO_disj P hPS Q hQS hPQ) hiP
      simp [hσ_apply Q hQS, hiQ]
    · left
      simp [hσ_apply P hPS, hiP]
  have hσ_comm : (S : Set F[X]).Pairwise (fun P Q ↦ Commute (σ P) (σ Q)) := fun P hPS Q hQS hPQ ↦
    (hσ_disj P hPS Q hQS hPQ).commute
  -- Prove `S.noncommProd σ hσ_comm = π`.
  have hprod_eq : ∀ T : Finset F[X], (hT : T ⊆ S) →
      ∀ i : Fin f.natDegree,
        T.noncommProd σ (hσ_comm.mono hT) i = if ∃ P ∈ T, i ∈ O P then π i else i := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _ i; simp
    | insert P T hPT ih =>
      intro hT i
      have hPS : P ∈ S := hT (Finset.mem_insert_self P T)
      have hTS : T ⊆ S := (Finset.subset_insert P T).trans hT
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hPT, Equiv.Perm.mul_apply, ih hTS]
      by_cases hiT : ∃ Q ∈ T, i ∈ O Q
      · have hex : ∃ Q ∈ insert P T, i ∈ O Q := by
          obtain ⟨Q, hQT, hiQ⟩ := hiT
          exact ⟨Q, Finset.mem_insert_of_mem hQT, hiQ⟩
        obtain ⟨Q, hQT, hiQ⟩ := hiT
        have hQS : Q ∈ S := hTS hQT
        have hPQ : P ≠ Q := fun h ↦ hPT (h ▸ hQT)
        have hpiQ : π i ∈ O Q := hO_inv Q hQS i hiQ
        have hpiP : π i ∉ O P := Finset.disjoint_right.mp (hO_disj P hPS Q hQS hPQ) hpiQ
        have hiT' : ∃ Q ∈ T, i ∈ O Q := ⟨Q, hQT, hiQ⟩
        simp only [hiT', hex, ↓reduceIte, hσ_apply P hPS, hpiP]
      · simp only [hiT, ↓reduceIte, hσ_apply P hPS]
        by_cases hiP : i ∈ O P
        · have hex : ∃ Q ∈ insert P T, i ∈ O Q := ⟨P, Finset.mem_insert_self P T, hiP⟩
          simp only [hiP, hex, ↓reduceIte]
        · have hno : ¬ ∃ Q ∈ insert P T, i ∈ O Q := by
            rintro ⟨Q, hQ, hiQ⟩
            rcases Finset.mem_insert.mp hQ with rfl | hQT
            · exact hiP hiQ
            · exact hiT ⟨Q, hQT, hiQ⟩
          simp only [hiP, hno, ↓reduceIte]
  have hπ_eq : S.noncommProd σ hσ_comm = π := by
    ext i
    rw [hprod_eq S (Finset.Subset.refl S) i]
    simp [hO_cover i]
  -- Compute `Equiv.Perm.sign (σ P) = (-1 : ℤˣ) ^ (P.natDegree - 1)` for each `P ∈ S`.
  have hσ_sign : ∀ P ∈ S, Equiv.Perm.sign (σ P) = (-1 : ℤˣ) ^ (P.natDegree - 1) := by
    intro P hPS
    rw [← hO_card P hPS]
    have hpos : 0 < (O P).card := by rw [hO_card P hPS]; exact (hS_irr P hPS).natDegree_pos
    by_cases h1 : (O P).card = 1
    · have hσ1 : σ P = 1 := by
        ext i
        rw [hσ_apply P hPS, Equiv.Perm.one_apply]
        by_cases hi : i ∈ O P
        · simp only [hi, ↓reduceIte]
          obtain ⟨a₀, ha₀⟩ := Finset.card_eq_one.mp h1
          have hi' : i = a₀ := by simpa [ha₀] using hi
          have hpi' : π i = a₀ := by simpa [ha₀] using hO_inv P hPS i hi
          rw [hpi', hi']
        · simp [hi]
      rw [hσ1, map_one, h1]
      simp
    · have h2 : 2 ≤ (O P).card := by omega
      have hmove : ∀ i ∈ O P, π i ≠ i := by
        intro i hi hfix
        obtain ⟨j, hj, hji⟩ := Finset.exists_mem_ne (by omega : 1 < (O P).card) i
        obtain ⟨k, hk⟩ := hO_sameCycle P hPS i hi j hj
        have hpow_fix : ∀ m : ℤ, (π ^ m) i = i := by
          intro m
          induction m using Int.induction_on with
          | zero => simp
          | succ m ihm =>
            rw [add_comm (m : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply, ihm, hfix]
          | pred m ihm =>
            have hinv : π⁻¹ i = i := by
              have := congrArg (fun x ↦ π⁻¹ x) hfix
              simpa using this.symm
            rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, ihm, hinv]
        rw [hpow_fix k] at hk
        exact hji hk.symm
      have hsupp : (σ P).support = O P := by
        ext i
        simp only [Equiv.Perm.mem_support, hσ_apply P hPS]
        by_cases hi : i ∈ O P
        · simp [hi, hmove i hi]
        · simp [hi]
      have hcyc : (σ P).IsCycle := by
        obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hpos
        refine ⟨i₀, ?_, ?_⟩
        · rw [hσ_apply P hPS]; simp [hi₀, hmove i₀ hi₀]
        · intro j hj
          have hjO : j ∈ O P := by
            rw [← hsupp, Equiv.Perm.mem_support]
            exact hj
          obtain ⟨k, hk⟩ := hO_sameCycle P hPS i₀ hi₀ j hjO
          refine ⟨k, ?_⟩
          have hz : ∀ m : ℤ, (σ P ^ m) i₀ = (π ^ m) i₀ ∧ (π ^ m) i₀ ∈ O P := by
            intro m
            induction m using Int.induction_on with
            | zero => simpa using hi₀
            | succ m ih =>
              rw [add_comm (m : ℤ) 1, zpow_add, zpow_add, zpow_one, zpow_one,
                Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih.1,
                hσ_apply P hPS, ite_eq_left ih.2]
              exact ⟨rfl, hO_inv P hPS _ ih.2⟩
            | pred m ih =>
              have hpinv : π⁻¹ ((π ^ (-m : ℤ)) i₀) ∈ O P := by
                rw [← hO_iff P hPS]; simpa using ih.2
              have hσinv : (σ P)⁻¹ ((π ^ (-m : ℤ)) i₀) = π⁻¹ ((π ^ (-m : ℤ)) i₀) := by
                have h1 : σ P (π⁻¹ ((π ^ (-m : ℤ)) i₀)) = (π ^ (-m : ℤ)) i₀ := by
                  rw [hσ_apply P hPS, ite_eq_left hpinv]
                  exact π.apply_symm_apply _
                exact Equiv.Perm.inv_eq_iff_eq.mpr h1.symm
              rw [sub_eq_neg_add, zpow_add, zpow_add, zpow_neg_one, zpow_neg_one,
                Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih.1, hσinv]
              exact ⟨rfl, hpinv⟩
          rw [(hz k).1, hk]
      rw [hcyc.sign, hsupp]
      have hpow : (-1 : ℤˣ) ^ (O P).card = -((-1 : ℤˣ) ^ ((O P).card - 1)) := by
        have hsub : (O P).card = ((O P).card - 1) + 1 := (Nat.sub_add_cancel hpos).symm
        conv_lhs => rw [hsub, pow_succ]
        simp
      rw [hpow, neg_neg]
  -- Combine signs across `S`.
  have hsign_noncomm : ∀ T : Finset F[X], (hT : T ⊆ S) →
      Equiv.Perm.sign (T.noncommProd σ (hσ_comm.mono hT)) = ∏ P ∈ T, Equiv.Perm.sign (σ P) := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | insert P T hPT ih =>
      intro hT
      have hTS : T ⊆ S := (Finset.subset_insert P T).trans hT
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hPT, map_mul, Finset.prod_insert hPT, ih hTS]
  have hsign_prod : Equiv.Perm.sign π = (-1 : ℤˣ) ^ (∑ P ∈ S, (P.natDegree - 1)) := by
    rw [← hπ_eq, hsign_noncomm S (Finset.Subset.refl S), ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl hσ_sign
  have hsum_add : (∑ P ∈ S, (P.natDegree - 1)) + S.card = f.natDegree := by
    have hcard_sum : S.card = ∑ _P ∈ S, 1 := by simp
    rw [hdeg_sum, hcard_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun P hPS ↦ ?_
    exact Nat.sub_add_cancel (hS_irr P hPS).natDegree_pos
  rw [hmoeb, hsign_prod]
  push_cast
  rw [← pow_add, ← hsum_add, add_comm (∑ P ∈ S, (P.natDegree - 1)), add_assoc, ← two_mul,
    pow_add, pow_mul]
  norm_num

/-- **Characteristic-2 Stickelberger–Swan Theorem**:
For a monic separable `f ∈ 𝔽_{2^a}[X]` splitting over `L` as `∏ i, (X - C (α i))`, if
`d ∈ 𝔽_{2^a}` lifts to `delta2Roots α`, then `μ(f) = (-1) ^ deg(f) * ψ₂(d)`. -/
theorem moebius_eq_neg_one_pow_mul_psi2 {F L : Type*} [Field F] [Finite F] [CharP F 2]
    {a : ℕ} (hcard : Nat.card F = 2 ^ a) [Field L] [Algebra F L]
    {f : F[X]} (hf : f.Monic) (hsep : f.Separable) {α : Fin f.natDegree → L}
    (hsplit : f.map (algebraMap F L) = ∏ i : Fin f.natDegree, (X - C (α i)))
    {d : F} (hd : algebraMap F L d = delta2Roots α) :
    moebius f = (-1 : ℤ) ^ f.natDegree * psi2 a d := by
  have : CharP L 2 := charP_two_of_algebra F
  have hinj : Function.Injective α := injective_roots_of_separable hsep hsplit
  obtain ⟨π, hπ⟩ := exists_frob_perm hcard hsep hsplit
  -- Define `β = ∑_{i < j} α_i / (α_i + α_j)` in `L`.
  let β : L := ∑ p ∈ pairsLT f.natDegree, α p.1 / (α p.1 + α p.2)
  have hβ_as : β ^ 2 + β = delta2Roots α := by
    rw [CharTwo.sum_sq, ← Finset.sum_add_distrib]
    unfold delta2Roots
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hne : α p.1 + α p.2 ≠ 0 := by
      intro h0
      exact hlt.ne (hinj (CharTwo.add_eq_zero.mp h0))
    have h2 : (2 : L) = 0 := CharTwo.two_eq_zero
    field_simp [hne]
    linear_combination α p.1 ^ 2 * h2
  have hβ_frob : β ^ (2 ^ a) + β = (invCount π : L) := by
    have hfrob_β : β ^ (2 ^ a) =
        ∑ p ∈ pairsLT f.natDegree, α (π p.1) / (α (π p.1) + α (π p.2)) := by
      rw [← frobPow_apply, map_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [map_div₀, map_add, frobPow_apply, frobPow_apply, ← hπ p.1, ← hπ p.2]
    have hterm : ∀ p ∈ pairsLT f.natDegree,
        α (π p.1) / (α (π p.1) + α (π p.2)) =
          (if π p.2 < π p.1 then (1 : L) else 0) +
            α (pairMap π p).1 / (α (pairMap π p).1 + α (pairMap π p).2) := by
      intro p hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      have hne : π p.1 ≠ π p.2 := fun h ↦ hlt.ne (π.injective h)
      have hsum_ne : α (π p.1) + α (π p.2) ≠ 0 := fun h0 ↦
        hne (hinj (CharTwo.add_eq_zero.mp h0))
      rcases lt_or_gt_of_ne hne with h | h
      · have hnot : ¬ π p.2 < π p.1 := not_lt_of_gt h
        simp [pairMap, min_eq_left h.le, max_eq_right h.le, hnot]
      · simp only [pairMap, min_eq_right h.le, max_eq_left h.le, h, ↓reduceIte]
        rw [add_comm (α (π p.2)) (α (π p.1))]
        have h2 : (2 : L) = 0 := CharTwo.two_eq_zero
        field_simp [hsum_ne]
        linear_combination -α (π p.2) * h2
    have hbij_sum :
        (∑ p ∈ pairsLT f.natDegree,
            α (pairMap π p).1 / (α (pairMap π p).1 + α (pairMap π p).2)) = β := by
      refine Finset.sum_nbij (pairMap π) (fun p hp ↦ pairMap_mem π hp)
        (pairMap_injOn π) (pairMap_surjOn π) (fun _ _ ↦ rfl)
    rw [hfrob_β, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, hbij_sum,
      CharTwo.add_cancel_right]
    simp [invCount]
  have htrace : trace2 a d = (invCount π : F) := by
    apply (algebraMap F L).injective
    rw [← trace2_map (algebraMap F L) a d, hd, ← hβ_as, trace2_telescope, hβ_frob, map_natCast]
  rw [moebius_eq_neg_one_pow_mul_perm_sign hcard hf hsep hsplit hπ,
    perm_sign_eq_neg_one_pow_invCount,
    psi2_eq_neg_one_pow_of_trace2_eq_natCast a d htrace]
  simp

end StickelbergerSwan

/-! ## §3. Algebraic Infinity Residue and Newton–Hasse Residue Theorem -/

section ResInftyAndHasse

variable {F : Type*} [Field F]

/-- Algebraic residue at infinity of the rational function `P / Q` over `F`:
`res_∞(P / Q) = coeff_{deg Q - 1}(P mod Q) / lc(Q)` when `deg Q > 0`, and `0` when `deg Q = 0`. -/
noncomputable def resInfty (P Q : F[X]) : F :=
  if Q.natDegree = 0 then 0 else (P % Q).coeff (Q.natDegree - 1) / Q.leadingCoeff

@[simp]
lemma resInfty_zero_left (Q : F[X]) : resInfty (0 : F[X]) Q = 0 := by
  simp [resInfty]

@[simp]
lemma resInfty_zero_right (P : F[X]) : resInfty P (0 : F[X]) = 0 := by
  simp [resInfty]

lemma resInfty_add_left (P₁ P₂ Q : F[X]) :
    resInfty (P₁ + P₂) Q = resInfty P₁ Q + resInfty P₂ Q := by
  unfold resInfty
  split_ifs
  · simp
  · rw [Polynomial.add_mod, Polynomial.coeff_add, add_div]

lemma resInfty_mod_eq (P₁ P₂ Q : F[X]) (h : Q ∣ P₁ - P₂) :
    resInfty P₁ Q = resInfty P₂ Q := by
  unfold resInfty
  split_ifs with h0
  · rfl
  · have hsub0 : (P₁ - P₂) % Q = 0 := EuclideanDomain.mod_eq_zero.mpr h
    rw [Polynomial.sub_mod, sub_eq_zero] at hsub0
    rw [hsub0]

lemma resInfty_mul_add_right (P A Q : F[X]) :
    resInfty (P + A * Q) Q = resInfty P Q := by
  refine resInfty_mod_eq (P + A * Q) P Q ?_
  exact ⟨A, by ring⟩

/-- Auxiliary coefficient extraction for the top `(deg A + deg B - 1)` term of `B * u`
when `deg u < deg A`. -/
private lemma coeff_mul_sub_one_of_degree_lt {A B u : F[X]} (hA : A ≠ 0)
    (hu : u.degree < A.degree) :
    (B * u).coeff (A.natDegree + B.natDegree - 1) =
      if A.natDegree = 0 then 0 else B.leadingCoeff * u.coeff (A.natDegree - 1) := by
  by_cases hdA : A.natDegree = 0
  · simp only [hdA, ↓reduceIte]
    have hu0 : u = 0 := by
      by_contra hne
      rw [Polynomial.degree_eq_natDegree hA, hdA, Polynomial.degree_eq_natDegree hne] at hu
      exact (not_lt_of_ge (Nat.zero_le u.natDegree)) (WithBot.coe_lt_coe.mp hu)
    simp [hu0]
  · simp only [hdA, ↓reduceIte]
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
    · intro hnot; exact absurd hmem hnot

/-- Partial-fraction additivity of `resInfty`. -/
lemma resInfty_partial_fraction {A B N U V : F[X]}
    (hcop : IsCoprime A B) (hA : A ≠ 0) (hB : B ≠ 0)
    (hU : A ∣ B * U - N) (hV : B ∣ A * V - N) :
    resInfty N (A * B) = resInfty U A + resInfty V B := by
  let u : F[X] := U % A
  let v : F[X] := V % B
  have hu_deg : u.degree < A.degree := Polynomial.degree_mod_lt U hA
  have hv_deg : v.degree < B.degree := Polynomial.degree_mod_lt V hB
  have hAu : A ∣ U - u := by
    refine ⟨U / A, ?_⟩
    have := EuclideanDomain.div_add_mod U A
    linear_combination -this
  have hBv : B ∣ V - v := by
    refine ⟨V / B, ?_⟩
    have := EuclideanDomain.div_add_mod V B
    linear_combination -this
  have hdvdA : A ∣ (B * u + A * v) - N := by
    have h1 : (B * u + A * v) - N = (B * U - N) - B * (U - u) + A * v := by ring
    rw [h1]
    exact dvd_add (dvd_sub hU (dvd_mul_of_dvd_right hAu B)) (dvd_mul_right A v)
  have hdvdB : B ∣ (B * u + A * v) - N := by
    have h1 : (B * u + A * v) - N = (A * V - N) - A * (V - v) + B * u := by ring
    rw [h1]
    exact dvd_add (dvd_sub hV (dvd_mul_of_dvd_right hBv A)) (dvd_mul_right B u)
  have hdvdAB : A * B ∣ (B * u + A * v) - N := hcop.mul_dvd hdvdA hdvdB
  have hdeg_Bu : (B * u).degree < (A * B).degree := by
    by_cases hu0 : u = 0
    · simp only [hu0, mul_zero, Polynomial.degree_zero]
      exact bot_lt_iff_ne_bot.mpr (Polynomial.degree_ne_bot.mpr (mul_ne_zero hA hB))
    · rw [Polynomial.degree_mul, Polynomial.degree_mul, add_comm A.degree]
      exact WithBot.add_lt_add_left (Polynomial.degree_ne_bot.mpr hB) hu_deg
  have hdeg_Av : (A * v).degree < (A * B).degree := by
    by_cases hv0 : v = 0
    · simp only [hv0, mul_zero, Polynomial.degree_zero]
      exact bot_lt_iff_ne_bot.mpr (Polynomial.degree_ne_bot.mpr (mul_ne_zero hA hB))
    · rw [Polynomial.degree_mul, Polynomial.degree_mul]
      exact WithBot.add_lt_add_left (Polynomial.degree_ne_bot.mpr hA) hv_deg
  have hdeg_sum : (B * u + A * v).degree < (A * B).degree :=
    (Polynomial.degree_add_le _ _).trans_lt (max_lt hdeg_Bu hdeg_Av)
  have hmod_eq : N % (A * B) = B * u + A * v := by
    have h1 : N % (A * B) = (B * u + A * v) % (A * B) := by
      have hsub0 : ((B * u + A * v) - N) % (A * B) = 0 := EuclideanDomain.mod_eq_zero.mpr hdvdAB
      rw [Polynomial.sub_mod, sub_eq_zero] at hsub0
      exact hsub0.symm
    rw [h1, Polynomial.mod_eq_self_iff (mul_ne_zero hA hB) |>.mpr hdeg_sum]
  unfold resInfty
  rw [Polynomial.natDegree_mul hA hB, Polynomial.leadingCoeff_mul]
  by_cases hAB0 : A.natDegree + B.natDegree = 0
  · have hA0 : A.natDegree = 0 := by omega
    have hB0 : B.natDegree = 0 := by omega
    simp [hA0, hB0]
  · simp only [hAB0, ↓reduceIte]
    rw [hmod_eq, Polynomial.coeff_add,
      coeff_mul_sub_one_of_degree_lt hA hu_deg,
      add_comm A.natDegree B.natDegree,
      coeff_mul_sub_one_of_degree_lt hB hv_deg]
    have hlA : A.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hA
    have hlB : B.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hB
    rw [add_div]
    congr 1
    · split_ifs with hA0
      · simp
      · field_simp [hlA, hlB]; rfl
    · split_ifs with hB0
      · simp
      · field_simp [hlA, hlB]; rfl

/-- Lagrange interpolation at distinct points `α` on a finset `s`:
any polynomial `P ∈ L[X]` of degree `< s.card` equals its Lagrange interpolant, and when
`s.card ≥ 1`, its `(s.card - 1)`-th coefficient is `∑ i ∈ s, P(α i) / ∏_{j ∈ s \ {i}} (α i - α j)`. -/
private lemma coeff_eq_sum_lagrange {ι L : Type*} [DecidableEq ι] [Field L]
    (s : Finset ι) (α : ι → L) (hinj : Set.InjOn α s)
    (P : L[X]) (hdeg : P.degree < s.card) :
    P.coeff (s.card - 1) = ∑ i ∈ s, P.eval (α i) / ∏ j ∈ s.erase i, (α i - α j) := by
  classical
  let g : L[X] :=
    ∑ i ∈ s, C (P.eval (α i) / ∏ j ∈ s.erase i, (α i - α j)) *
      ∏ j ∈ s.erase i, (X - C (α j))
  have hprod_ne : ∀ i ∈ s, (∏ j ∈ s.erase i, (α i - α j)) ≠ 0 := by
    intro i hi
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have hjs : j ∈ s := Finset.mem_of_mem_erase hj
    exact sub_ne_zero.mpr (fun h ↦ hji (hinj hjs hi h.symm))
  have hPg : P = g := by
    by_contra hne
    let h : L[X] := P - g
    have hh_ne : h ≠ 0 := sub_ne_zero.mpr hne
    have hg_deg : g.degree < s.card := by
      have hterm_lt : ∀ i ∈ s,
          (C (P.eval (α i) / ∏ j ∈ s.erase i, (α i - α j)) *
            ∏ j ∈ s.erase i, (X - C (α j))).degree < s.card := by
        intro i hi
        have hterm_le : (C (P.eval (α i) / ∏ j ∈ s.erase i, (α i - α j)) *
            ∏ j ∈ s.erase i, (X - C (α j))).degree ≤ (s.erase i).card := by
          calc (C (P.eval (α i) / ∏ j ∈ s.erase i, (α i - α j)) *
                ∏ j ∈ s.erase i, (X - C (α j))).degree
              ≤ (C (P.eval (α i) / ∏ j ∈ s.erase i, (α i - α j))).degree +
                  (∏ j ∈ s.erase i, (X - C (α j))).degree := Polynomial.degree_mul_le _ _
            _ ≤ 0 + (∏ j ∈ s.erase i, (X - C (α j))).degree := by
                gcongr; exact Polynomial.degree_C_le
            _ = (s.erase i).card := by
                rw [zero_add,
                  Polynomial.degree_eq_natDegree
                    (Polynomial.monic_prod_of_monic _ _ (fun _ _ ↦ Polynomial.monic_X_sub_C _)).ne_zero,
                  Polynomial.natDegree_prod_of_monic _ _ (fun _ _ ↦ Polynomial.monic_X_sub_C _)]
                simp
        have hcard_lt : (s.erase i).card < s.card := Finset.card_erase_lt_of_mem hi
        exact hterm_le.trans_lt (WithBot.coe_lt_coe.mpr hcard_lt)
      have hsup : ∀ t : Finset ι, (∀ i ∈ t,
          (C (P.eval (α i) / ∏ j ∈ s.erase i, (α i - α j)) *
            ∏ j ∈ s.erase i, (X - C (α j))).degree < s.card) →
          (∑ i ∈ t, C (P.eval (α i) / ∏ j ∈ s.erase i, (α i - α j)) *
            ∏ j ∈ s.erase i, (X - C (α j))).degree < s.card := by
        intro t
        induction t using Finset.induction_on with
        | empty =>
          intro _
          simp only [Finset.sum_empty, Polynomial.degree_zero]
          exact WithBot.bot_lt_coe s.card
        | insert a t hat ih =>
          intro ht
          rw [Finset.sum_insert hat]
          exact (Polynomial.degree_add_le _ _).trans_lt
            (max_lt (ht a (Finset.mem_insert_self a t))
              (ih (fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))))
      exact hsup s hterm_lt
    have hh_deg : h.natDegree < s.card := by
      have hlt : h.degree < s.card :=
        (Polynomial.degree_sub_le P g).trans_lt (max_lt hdeg hg_deg)
      rwa [Polynomial.degree_eq_natDegree hh_ne, Nat.cast_lt] at hlt
    have hroots : s.image α ⊆ h.roots.toFinset := by
      intro y hy
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hh_ne]
      have hgk : g.eval (α k) = P.eval (α k) := by
        simp only [g, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
        rw [Finset.sum_eq_single k]
        · exact div_mul_cancel₀ _ (hprod_ne k hk)
        · intro i hi hik
          have hk_er : k ∈ s.erase i := Finset.mem_erase.mpr ⟨hik.symm, hk⟩
          have hprod0 : (∏ j ∈ s.erase i, (α k - α j)) = 0 :=
            Finset.prod_eq_zero hk_er (sub_self (α k))
          rw [hprod0, mul_zero]
        · intro hk'; exact absurd hk hk'
      simp [h, hgk]
    have hcard_im : (s.image α).card = s.card := Finset.card_image_of_injOn hinj
    have hle1 : s.card ≤ h.roots.toFinset.card := hcard_im ▸ Finset.card_le_card hroots
    have hle2 : h.roots.toFinset.card ≤ h.roots.card := Multiset.toFinset_card_le _
    have hle3 : h.roots.card ≤ h.natDegree := Polynomial.card_roots' h
    omega
  conv_lhs => rw [hPg]
  simp only [g, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Polynomial.coeff_C_mul]
  have hmon : (∏ j ∈ s.erase i, (X - C (α j))).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun _ _ ↦ Polynomial.monic_X_sub_C _)
  have hndeg : (∏ j ∈ s.erase i, (X - C (α j))).natDegree = s.card - 1 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ ↦ Polynomial.monic_X_sub_C _)]
    simp [Finset.card_erase_of_mem hi]
  rw [← hndeg, Polynomial.coeff_natDegree, hmon.leadingCoeff, mul_one]

/-- Residue at infinity equals the sum of residues at the roots of a monic separable polynomial. -/
lemma resInfty_eq_sum_roots {L : Type*} [Field L] [Algebra F L]
    {f : F[X]} (hf : f.Monic) (hsep : f.Separable) {α : Fin f.natDegree → L}
    (hsplit : f.map (algebraMap F L) = ∏ i : Fin f.natDegree, (X - C (α i))) (U : F[X]) :
    algebraMap F L (resInfty U f) =
      ∑ i : Fin f.natDegree,
        U.eval₂ (algebraMap F L) (α i) / (Polynomial.derivative f).eval₂ (algebraMap F L) (α i) := by
  by_cases hn0 : f.natDegree = 0
  · have : IsEmpty (Fin f.natDegree) := by rw [hn0]; infer_instance
    simp [resInfty, hn0]
  · have hinj : Function.Injective α := injective_roots_of_separable hsep hsplit
    let r : F[X] := U % f
    have hr_deg : (r.map (algebraMap F L)).degree < (Finset.univ : Finset (Fin f.natDegree)).card := by
      rw [Polynomial.degree_map_eq_of_injective (algebraMap F L).injective,
        Finset.card_univ, Fintype.card_fin, ← Polynomial.degree_eq_natDegree hf.ne_zero]
      exact Polynomial.degree_mod_lt U hf.ne_zero
    have hcoeff : algebraMap F L (resInfty U f) =
        (r.map (algebraMap F L)).coeff ((Finset.univ : Finset (Fin f.natDegree)).card - 1) := by
      simp [resInfty, hn0, hf.leadingCoeff, r, Polynomial.coeff_map]
    rw [hcoeff, coeff_eq_sum_lagrange Finset.univ α (fun _ _ _ _ h ↦ hinj h) _ hr_deg]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hroot : f.eval₂ (algebraMap F L) (α i) = 0 := by
      rw [← Polynomial.eval_map, hsplit, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    have hU_eq : (r.map (algebraMap F L)).eval (α i) = U.eval₂ (algebraMap F L) (α i) := by
      rw [Polynomial.eval_map]
      have hdiv := EuclideanDomain.div_add_mod U f
      have := congrArg (Polynomial.eval₂ (algebraMap F L) (α i)) hdiv
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, hroot, zero_mul, zero_add] at this
      exact this
    have hderiv : (Polynomial.derivative f).eval₂ (algebraMap F L) (α i) =
        ∏ j ∈ Finset.univ.erase i, (α i - α j) := by
      rw [← Polynomial.eval_map, ← Polynomial.derivative_map, hsplit,
        Polynomial.derivative_prod_finset, Polynomial.eval_finsetSum]
      rw [Finset.sum_eq_single i]
      · simp [Polynomial.eval_prod]
      · intro k _ hki
        rw [Polynomial.eval_mul, Polynomial.eval_prod]
        have hi_er : i ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hki.symm, Finset.mem_univ i⟩
        rw [Finset.prod_eq_zero hi_er (by simp), zero_mul]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hU_eq, hderiv]

/-- Elementary symmetric sum of degree `k` over a finset `s` with weights `c`. -/
private def elemSymm {ι L : Type*} [CommSemiring L] (s : Finset ι) (c : ι → L) (k : ℕ) : L :=
  ∑ t ∈ s.powersetCard k, ∏ j ∈ t, c j

private lemma elemSymm_zero {ι L : Type*} [CommSemiring L] (s : Finset ι) (c : ι → L) :
    elemSymm s c 0 = 1 := by
  simp [elemSymm]

private lemma elemSymm_one {ι L : Type*} [CommSemiring L] (s : Finset ι) (c : ι → L) :
    elemSymm s c 1 = ∑ j ∈ s, c j := by
  simp [elemSymm, Finset.powersetCard_one]

private lemma elemSymm_empty_succ {ι L : Type*} [CommSemiring L] (c : ι → L) (k : ℕ) :
    elemSymm (∅ : Finset ι) c (k + 1) = 0 := by
  unfold elemSymm
  refine Finset.sum_eq_zero fun t ht ↦ ?_
  rw [Finset.mem_powersetCard] at ht
  have : t = ∅ := Finset.subset_empty.mp ht.1
  subst this
  simp at ht

private lemma elemSymm_insert_succ {ι L : Type*} [DecidableEq ι] [CommSemiring L]
    {a : ι} {s : Finset ι} (ha : a ∉ s) (c : ι → L) (k : ℕ) :
    elemSymm (insert a s) c (k + 1) = c a * elemSymm s c k + elemSymm s c (k + 1) := by
  unfold elemSymm
  rw [Finset.powersetCard_succ_insert ha, Finset.sum_union]
  · rw [Finset.sum_image]
    · rw [add_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hat : a ∉ t := fun h ↦ ha ((Finset.mem_powersetCard.mp ht).1 h)
      rw [Finset.prod_insert hat]
    · intro t₁ ht₁ t₂ ht₂ heq
      have ha₁ : a ∉ t₁ := fun h ↦ ha ((Finset.mem_powersetCard.mp ht₁).1 h)
      have ha₂ : a ∉ t₂ := fun h ↦ ha ((Finset.mem_powersetCard.mp ht₂).1 h)
      have := congrArg (fun u ↦ u.erase a) heq
      simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this
  · rw [Finset.disjoint_left]
    intro u hu1 hu2
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hu2
    exact ha ((Finset.mem_powersetCard.mp hu1).1 (Finset.mem_insert_self a t))

/-- Coefficient extraction for `∏ j ∈ s, (C (c j) * X + 1)`. -/
private lemma coeff_prod_C_mul_X_add_one {ι L : Type*} [CommSemiring L]
    (s : Finset ι) (c : ι → L) (k : ℕ) :
    (∏ j ∈ s, (C (c j) * X + 1)).coeff k = elemSymm s c k := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp [elemSymm_zero]
    | succ k => simp [elemSymm_empty_succ, Polynomial.coeff_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, add_mul, one_mul, Polynomial.coeff_add,
      mul_assoc, Polynomial.coeff_C_mul]
    cases k with
    | zero =>
      simp [ih 0, elemSymm_zero]
    | succ k =>
      rw [Polynomial.coeff_X_mul, ih k, ih (k + 1), elemSymm_insert_succ ha]

/-- Characteristic-2 Newton identity: `e₁³ + e₁ e₂ = p₃ + e₃`. -/
private lemma elemSymm_newton_char2 {ι L : Type*} [CommRing L] [CharP L 2]
    (s : Finset ι) (c : ι → L) :
    (elemSymm s c 1) ^ 3 + elemSymm s c 1 * elemSymm s c 2 =
      (∑ j ∈ s, (c j) ^ 3) + elemSymm s c 3 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [elemSymm_empty_succ]
  | insert a s ha ih =>
    rw [elemSymm_insert_succ ha c 0, elemSymm_zero, mul_one,
      elemSymm_insert_succ ha c 1, elemSymm_insert_succ ha c 2, Finset.sum_insert ha]
    have h2 : (2 : L) = 0 := CharTwo.two_eq_zero
    linear_combination ih + (2 * c a ^ 2 * elemSymm s c 1 + 2 * c a * elemSymm s c 1 ^ 2) * h2

/-- Evaluating `hasseDeriv (k + 1) f` at a root `α i` of `f` in characteristic 2. -/
private lemma hasseDeriv_succ_eval_root {L : Type*} [CharP F 2] [Field L] [CharP L 2]
    [Algebra F L] {f : F[X]} (hsep : f.Separable) {α : Fin f.natDegree → L}
    (hsplit : f.map (algebraMap F L) = ∏ j : Fin f.natDegree, (X - C (α j)))
    (i : Fin f.natDegree) (k : ℕ) :
    (Polynomial.hasseDeriv (k + 1) f).eval₂ (algebraMap F L) (α i) =
      (∏ j ∈ Finset.univ.erase i, (α i + α j)) *
        elemSymm (Finset.univ.erase i) (fun j ↦ (α i + α j)⁻¹) k := by
  have hinj : Function.Injective α := injective_roots_of_separable hsep hsplit
  rw [← Polynomial.eval_map, ← Polynomial.hasseDeriv_map, ← Polynomial.taylor_coeff,
    Polynomial.taylor_apply, hsplit, Polynomial.prod_comp]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hi_term : (X - C (α i)).comp (X + C (α i)) = X := by
    simp [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
  have hother : ∀ j ∈ Finset.univ.erase i,
      (X - C (α j)).comp (X + C (α i)) =
        C (α i + α j) * (C ((α i + α j)⁻¹) * X + 1) := by
    intro j hj
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have hne : α i + α j ≠ 0 := fun h0 ↦ hji (hinj (CharTwo.add_eq_zero.mp h0)).symm
    simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
    rw [mul_add, mul_one, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hne, map_one, one_mul,
      CharTwo.sub_eq_add, add_assoc, ← map_add]
  rw [hi_term, Finset.prod_congr rfl hother, Finset.prod_mul_distrib, ← map_prod,
    Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, coeff_prod_C_mul_X_add_one]

/-- Cardinality of strictly ordered pairs in `Fin n` is `Nat.choose n 2`. -/
private lemma card_pairsLT (n : ℕ) : (pairsLT n).card = Nat.choose n 2 := by
  have hfin : (Finset.univ : Finset (Fin n)).card = n := by simp
  conv_rhs => rw [← hfin, ← Finset.card_powersetCard 2 (Finset.univ : Finset (Fin n))]
  refine Finset.card_bij (fun p _ ↦ ({p.1, p.2} : Finset (Fin n))) ?_ ?_ ?_
  · intro p hp
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, Finset.card_pair hlt.ne⟩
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
    rw [Finset.mem_powersetCard] at ht
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp ht.2
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨(a, b), by simp [pairsLT, h], rfl⟩
    · exact ⟨(b, a), by simp [pairsLT, h], by rw [Finset.pair_comm]⟩

/-- **Newton–Hasse Root Sum Identity**:
In characteristic 2, for a monic separable `f` with roots `α_i`,
`δ₂(α) = C(n, 2) + C(n, 4) + ∑_i N₁₂(α_i) / f₁(α_i)³`,
where `N₁₂ = X³ (f₂³ + f₁ f₂ f₃)`. -/
theorem delta2Roots_eq_hasse_sum {L : Type*} [CharP F 2] [Field L] [Algebra F L]
    {f : F[X]} (hf : f.Monic) (hsep : f.Separable) {α : Fin f.natDegree → L}
    (hsplit : f.map (algebraMap F L) = ∏ i : Fin f.natDegree, (X - C (α i))) :
    delta2Roots α =
      ((Nat.choose f.natDegree 2 + Nat.choose f.natDegree 4 : ℕ) : L) +
        ∑ i : Fin f.natDegree,
          (X ^ 3 * (Polynomial.hasseDeriv 2 f ^ 3 +
            Polynomial.hasseDeriv 1 f * Polynomial.hasseDeriv 2 f *
              Polynomial.hasseDeriv 3 f)).eval₂ (algebraMap F L) (α i) /
            ((Polynomial.hasseDeriv 1 f).eval₂ (algebraMap F L) (α i)) ^ 3 := by
  have : CharP L 2 := charP_two_of_algebra F
  have _ := hf
  have hinj : Function.Injective α := injective_roots_of_separable hsep hsplit
  let n := f.natDegree
  -- Step 1: Rewrite each summand via `hasseDeriv_succ_eval_root` and `elemSymm_newton_char2`.
  have hterm : ∀ i : Fin n,
      (X ^ 3 * (Polynomial.hasseDeriv 2 f ^ 3 +
        Polynomial.hasseDeriv 1 f * Polynomial.hasseDeriv 2 f *
          Polynomial.hasseDeriv 3 f)).eval₂ (algebraMap F L) (α i) /
        ((Polynomial.hasseDeriv 1 f).eval₂ (algebraMap F L) (α i)) ^ 3 =
      (α i) ^ 3 * (∑ j ∈ Finset.univ.erase i, ((α i + α j)⁻¹) ^ 3) +
        (α i) ^ 3 * elemSymm (Finset.univ.erase i) (fun j ↦ (α i + α j)⁻¹) 3 := by
    intro i
    have h1 := hasseDeriv_succ_eval_root hsep hsplit i 0
    have h2 := hasseDeriv_succ_eval_root hsep hsplit i 1
    have h3 := hasseDeriv_succ_eval_root hsep hsplit i 2
    rw [elemSymm_zero, mul_one] at h1
    set D : L := ∏ j ∈ Finset.univ.erase i, (α i + α j)
    have hD_ne : D ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro j hj
      exact fun h0 ↦ (Finset.ne_of_mem_erase hj) (hinj (CharTwo.add_eq_zero.mp h0)).symm
    have hN : (X ^ 3 * (Polynomial.hasseDeriv 2 f ^ 3 +
        Polynomial.hasseDeriv 1 f * Polynomial.hasseDeriv 2 f *
          Polynomial.hasseDeriv 3 f)).eval₂ (algebraMap F L) (α i) =
        (α i) ^ 3 * D ^ 3 *
          ((elemSymm (Finset.univ.erase i) (fun j ↦ (α i + α j)⁻¹) 1) ^ 3 +
            elemSymm (Finset.univ.erase i) (fun j ↦ (α i + α j)⁻¹) 1 *
              elemSymm (Finset.univ.erase i) (fun j ↦ (α i + α j)⁻¹) 2) := by
      simp only [Polynomial.eval₂_mul, Polynomial.eval₂_add, Polynomial.eval₂_pow,
        Polynomial.eval₂_X]
      rw [h1, h2, h3]
      ring
    rw [hN, h1, mul_assoc ((α i) ^ 3), mul_comm (D ^ 3), ← mul_assoc, mul_div_cancel_right₀ _ (pow_ne_zero 3 hD_ne),
      elemSymm_newton_char2, mul_add]
  -- Step 2: Sum the `p₃` part.
  have hsum_p3 :
      (∑ i : Fin n, (α i) ^ 3 * ∑ j ∈ Finset.univ.erase i, ((α i + α j)⁻¹) ^ 3) =
        (Nat.choose n 2 : L) + delta2Roots α := by
    have h1 : (∑ i : Fin n, (α i) ^ 3 * ∑ j ∈ Finset.univ.erase i, ((α i + α j)⁻¹) ^ 3) =
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2),
          (α p.1) ^ 3 / (α p.1 + α p.2) ^ 3 := by
      calc (∑ i : Fin n, (α i) ^ 3 * ∑ j ∈ Finset.univ.erase i, ((α i + α j)⁻¹) ^ 3)
          = ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (α i) ^ 3 / (α i + α j) ^ 3 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by rw [inv_pow, div_eq_mul_inv]
        _ = ∑ p ∈ Finset.univ.sigma (fun i : Fin n ↦ Finset.univ.erase i),
              (α p.1) ^ 3 / (α p.1 + α p.2) ^ 3 := by
            rw [Finset.sum_sigma]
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
    have hsplit_ne :
        Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2) =
          pairsLT n ∪ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 < p.1) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, pairsLT]
      exact ne_iff_lt_or_gt
    have hdisj_ne :
        Disjoint (pairsLT n) (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 < p.1)) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [pairsLT, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      exact lt_asymm hp1 hp2
    have hswap :
        (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 < p.1),
            (α p.1) ^ 3 / (α p.1 + α p.2) ^ 3) =
          ∑ p ∈ pairsLT n, (α p.2) ^ 3 / (α p.1 + α p.2) ^ 3 := by
      refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp; simpa [pairsLT] using hp
      · rintro ⟨a₁, a₂⟩ _ ⟨b₁, b₂⟩ _ h; cases h; rfl
      · intro p hp; exact ⟨(p.2, p.1), by simpa [pairsLT] using hp, rfl⟩
      · intro p _; rw [add_comm (α p.1)]
    rw [h1, hsplit_ne, Finset.sum_union hdisj_ne, hswap, ← Finset.sum_add_distrib]
    have hpair_id : ∀ p ∈ pairsLT n,
        (α p.1) ^ 3 / (α p.1 + α p.2) ^ 3 + (α p.2) ^ 3 / (α p.1 + α p.2) ^ 3 =
          1 + (α p.1 * α p.2) / (α p.1 + α p.2) ^ 2 := by
      intro p hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      have hne : α p.1 + α p.2 ≠ 0 := fun h0 ↦ hlt.ne (hinj (CharTwo.add_eq_zero.mp h0))
      have h2 : (2 : L) = 0 := CharTwo.two_eq_zero
      field_simp [hne]
      linear_combination -(2 * α p.1 ^ 2 * α p.2 + 2 * α p.1 * α p.2 ^ 2) * h2
    rw [Finset.sum_congr rfl hpair_id, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_one, card_pairsLT]
    rfl
  -- Step 3: Sum the `e₃` part using Lagrange interpolation for `X³` on 4-element subsets.
  have hsum_e3 :
      (∑ i : Fin n, (α i) ^ 3 * elemSymm (Finset.univ.erase i) (fun j ↦ (α i + α j)⁻¹) 3) =
        (Nat.choose n 4 : L) := by
    have hbij :
        (∑ i : Fin n, (α i) ^ 3 * elemSymm (Finset.univ.erase i) (fun j ↦ (α i + α j)⁻¹) 3) =
          ∑ t ∈ (Finset.univ : Finset (Fin n)).powersetCard 4,
            ∑ i ∈ t, (α i) ^ 3 / ∏ j ∈ t.erase i, (α i + α j) := by
      calc (∑ i : Fin n, (α i) ^ 3 * elemSymm (Finset.univ.erase i) (fun j ↦ (α i + α j)⁻¹) 3)
          = ∑ p ∈ (Finset.univ : Finset (Fin n)).sigma
                (fun i ↦ (Finset.univ.erase i).powersetCard 3),
              (α p.1) ^ 3 / ∏ j ∈ p.2, (α p.1 + α j) := by
            rw [Finset.sum_sigma]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            unfold elemSymm
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ ↦ by
              rw [Finset.prod_inv_distrib, div_eq_mul_inv]
        _ = ∑ q ∈ ((Finset.univ : Finset (Fin n)).powersetCard 4).sigma (fun t ↦ t),
              (α q.2) ^ 3 / ∏ j ∈ q.1.erase q.2, (α q.2 + α j) := by
            refine Finset.sum_bij (fun p _ ↦ ⟨insert p.1 p.2, p.1⟩) ?_ ?_ ?_ ?_
            · intro p hp
              simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_powersetCard,
                true_and] at hp ⊢
              have hnot : p.1 ∉ p.2 := fun h ↦ (Finset.notMem_erase p.1 Finset.univ) (hp.1 h)
              exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hnot, hp.2]⟩,
                Finset.mem_insert_self _ _⟩
            · intro p₁ hp₁ p₂ hp₂ heq
              simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
              obtain ⟨hins, h1⟩ := heq
              simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_powersetCard,
                true_and] at hp₁ hp₂
              have hnot₁ : p₁.1 ∉ p₁.2 := fun h ↦ (Finset.notMem_erase _ _) (hp₁.1 h)
              have hnot₂ : p₂.1 ∉ p₂.2 := fun h ↦ (Finset.notMem_erase _ _) (hp₂.1 h)
              have h2 : p₁.2 = p₂.2 := by
                have := congrArg (fun u ↦ u.erase p₁.1) hins
                rw [Finset.erase_insert hnot₁, h1, Finset.erase_insert hnot₂] at this
                exact this
              cases p₁; cases p₂; simp only at h1 h2; subst h1; subst h2; rfl
            · intro q hq
              simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ,
                true_and] at hq
              refine ⟨⟨q.2, q.1.erase q.2⟩, ?_, ?_⟩
              · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_powersetCard, true_and]
                refine ⟨fun x hx ↦ Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hx, Finset.mem_univ _⟩,
                  ?_⟩
                rw [Finset.card_erase_of_mem hq.2, hq.1]
              · simp [Finset.insert_erase hq.2]
            · intro p hp
              simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_powersetCard, true_and] at hp
              have hnot : p.1 ∉ p.2 := fun h ↦ (Finset.notMem_erase _ _) (hp.1 h)
              simp [Finset.erase_insert hnot]
        _ = ∑ t ∈ (Finset.univ : Finset (Fin n)).powersetCard 4,
              ∑ i ∈ t, (α i) ^ 3 / ∏ j ∈ t.erase i, (α i + α j) := by
            rw [Finset.sum_sigma]
    rw [hbij]
    have heach : ∀ t ∈ (Finset.univ : Finset (Fin n)).powersetCard 4,
        (∑ i ∈ t, (α i) ^ 3 / ∏ j ∈ t.erase i, (α i + α j)) = 1 := by
      intro t ht
      have hcard4 : t.card = 4 := (Finset.mem_powersetCard.mp ht).2
      have hlag := coeff_eq_sum_lagrange t α (fun _ _ _ _ h ↦ hinj h) (X ^ 3 : L[X])
        (by rw [Polynomial.degree_X_pow, hcard4]; norm_cast)
      rw [hcard4] at hlag
      simp only [Nat.reduceSub, Polynomial.coeff_X_pow_self, Polynomial.eval_pow,
        Polynomial.eval_X] at hlag
      rw [hlag]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      exact (CharTwo.sub_eq_add _ _).symm
    rw [Finset.sum_congr rfl heach, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  -- Step 4: Combine everything in characteristic 2.
  rw [Finset.sum_congr rfl (fun i _ ↦ hterm i), Finset.sum_add_distrib, hsum_p3, hsum_e3]
  rw [Nat.cast_add]
  have hcancel : ∀ x y z : L, y = (x + z) + ((x + y) + z) := fun x y z ↦ by
    have h2 : (2 : L) = 0 := CharTwo.two_eq_zero
    linear_combination -(x + z) * h2
  exact hcancel (Nat.choose n 2 : L) (delta2Roots α) (Nat.choose n 4 : L)

/-- Existence of a Bézout lift `V` for the Newton–Hasse partial-fraction formula. -/
lemma exists_hasse_bezout_lift {f : F[X]} (hsep : f.Separable) :
    ∃ V : F[X], (Polynomial.hasseDeriv 1 f) ^ 2 ∣
      f * V - X ^ 3 * (Polynomial.hasseDeriv 2 f ^ 3 +
        Polynomial.hasseDeriv 1 f * Polynomial.hasseDeriv 2 f * Polynomial.hasseDeriv 3 f) := by
  have hcop1 : IsCoprime f (Polynomial.hasseDeriv 1 f) := by
    rw [Polynomial.hasseDeriv_one]
    exact hsep
  have hcop2 : IsCoprime f ((Polynomial.hasseDeriv 1 f) ^ 2) := hcop1.pow_right
  obtain ⟨a, b, hab⟩ := hcop2
  let N12 : F[X] := X ^ 3 * (Polynomial.hasseDeriv 2 f ^ 3 +
    Polynomial.hasseDeriv 1 f * Polynomial.hasseDeriv 2 f * Polynomial.hasseDeriv 3 f)
  refine ⟨a * N12, -(b * N12), ?_⟩
  have hmul := congrArg (· * N12) hab
  linear_combination hmul

/-- **Newton–Hasse Residue Formula for `δ₂(α)`**:
In characteristic 2, for any monic separable `f` splitting over `L` as `∏ i, (X - C (α i))`
and any `V ∈ F[X]` with `f₁² ∣ f V - N₁₂`,
`ι(C(n, 2) + C(n, 4) + res_∞(N₁₂ / (f f₁²)) + res_∞(V / f₁²)) = δ₂(α)`. -/
theorem delta2Roots_eq_resInfty {L : Type*} [CharP F 2] [Field L] [Algebra F L]
    {f : F[X]} (hf : f.Monic) (hsep : f.Separable) {α : Fin f.natDegree → L}
    (hsplit : f.map (algebraMap F L) = ∏ i : Fin f.natDegree, (X - C (α i)))
    {V : F[X]}
    (hV : (Polynomial.hasseDeriv 1 f) ^ 2 ∣
      f * V - X ^ 3 * (Polynomial.hasseDeriv 2 f ^ 3 +
        Polynomial.hasseDeriv 1 f * Polynomial.hasseDeriv 2 f * Polynomial.hasseDeriv 3 f)) :
    algebraMap F L
      (((Nat.choose f.natDegree 2 + Nat.choose f.natDegree 4 : ℕ) : F) +
        resInfty
          (X ^ 3 * (Polynomial.hasseDeriv 2 f ^ 3 +
            Polynomial.hasseDeriv 1 f * Polynomial.hasseDeriv 2 f * Polynomial.hasseDeriv 3 f))
          (f * (Polynomial.hasseDeriv 1 f) ^ 2) +
        resInfty V ((Polynomial.hasseDeriv 1 f) ^ 2)) = delta2Roots α := by
  have : CharP L 2 := charP_two_of_algebra F
  let f1 : F[X] := Polynomial.hasseDeriv 1 f
  let N12 : F[X] := X ^ 3 * (Polynomial.hasseDeriv 2 f ^ 3 +
    f1 * Polynomial.hasseDeriv 2 f * Polynomial.hasseDeriv 3 f)
  by_cases hn0 : f.natDegree = 0
  · have hf1 : f = 1 := Polynomial.eq_one_of_monic_natDegree_zero hf hn0
    have : IsEmpty (Fin f.natDegree) := by rw [hn0]; infer_instance
    simp [delta2Roots, hf1, Polynomial.hasseDeriv_one]
  · have hcop1 : IsCoprime f f1 := by
      change IsCoprime f (Polynomial.hasseDeriv 1 f)
      rw [Polynomial.hasseDeriv_one]
      exact hsep
    have hcop2 : IsCoprime f (f1 ^ 2) := hcop1.pow_right
    have hf1_ne : f1 ≠ 0 := by
      intro h0
      rw [h0] at hcop1
      have hunit : IsUnit f := isCoprime_zero_right.mp hcop1
      exact hn0 (Polynomial.natDegree_eq_zero_of_isUnit hunit)
    have ⟨a, b, hab⟩ := hcop2
    let U : F[X] := b * N12
    have hU : f ∣ f1 ^ 2 * U - N12 := by
      refine ⟨-(a * N12), ?_⟩
      have hmul := congrArg (· * N12) hab
      linear_combination hmul
    have hpf : resInfty N12 (f * f1 ^ 2) = resInfty U f + resInfty V (f1 ^ 2) :=
      resInfty_partial_fraction hcop2 hf.ne_zero (pow_ne_zero 2 hf1_ne) hU hV
    have hres_sum : resInfty N12 (f * f1 ^ 2) + resInfty V (f1 ^ 2) = resInfty U f := by
      rw [hpf, CharTwo.add_cancel_right]
    change algebraMap F L (((Nat.choose f.natDegree 2 + Nat.choose f.natDegree 4 : ℕ) : F) +
      resInfty N12 (f * f1 ^ 2) + resInfty V (f1 ^ 2)) = delta2Roots α
    rw [add_assoc, hres_sum, map_add, map_natCast, resInfty_eq_sum_roots hf hsep hsplit U,
      delta2Roots_eq_hasse_sum hf hsep hsplit]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hroot : f.eval₂ (algebraMap F L) (α i) = 0 := by
      rw [← Polynomial.eval_map, hsplit, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    have hderiv_eq : (Polynomial.derivative f).eval₂ (algebraMap F L) (α i) =
        f1.eval₂ (algebraMap F L) (α i) := by
      simp [f1, Polynomial.hasseDeriv_one]
    have hderiv_ne : f1.eval₂ (algebraMap F L) (α i) ≠ 0 := by
      have h1 := hasseDeriv_succ_eval_root hsep hsplit i 0
      rw [elemSymm_zero, mul_one] at h1
      rw [show f1 = Polynomial.hasseDeriv 1 f from rfl, h1, Finset.prod_ne_zero_iff]
      intro j hj
      have hinj := injective_roots_of_separable hsep hsplit
      exact fun h0 ↦ (Finset.ne_of_mem_erase hj) (hinj (CharTwo.add_eq_zero.mp h0)).symm
    obtain ⟨k, hk⟩ := hU
    have hev := congrArg (Polynomial.eval₂ (algebraMap F L) (α i)) hk
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow, hroot,
      zero_mul] at hev
    have hUev : (f1.eval₂ (algebraMap F L) (α i)) ^ 2 * U.eval₂ (algebraMap F L) (α i) =
        N12.eval₂ (algebraMap F L) (α i) := sub_eq_zero.mp hev
    change U.eval₂ (algebraMap F L) (α i) / (Polynomial.derivative f).eval₂ (algebraMap F L) (α i) =
      N12.eval₂ (algebraMap F L) (α i) / (f1.eval₂ (algebraMap F L) (α i)) ^ 3
    rw [hderiv_eq, ← hUev, pow_succ _ 2, mul_div_mul_left _ _ (pow_ne_zero 2 hderiv_ne)]

/-- **Characteristic-2 Möbius Residue Formula**:
For any finite field `F` of characteristic `2` with `|F| = 2 ^ a`, any monic separable `f ∈ F[X]`,
and any `V ∈ F[X]` with `f₁² ∣ f V - N₁₂`,
`μ(f) = (-1)^{deg f} ψ₂(C(deg f, 2) + C(deg f, 4) + res_∞(N₁₂ / (f f₁²)) + res_∞(V / f₁²))`. -/
theorem moebius_eq_resInfty_formula [Finite F] [CharP F 2] {a : ℕ}
    (hcard : Nat.card F = 2 ^ a) {f : F[X]} (hf : f.Monic) (hsep : f.Separable) {V : F[X]}
    (hV : (Polynomial.hasseDeriv 1 f) ^ 2 ∣
      f * V - X ^ 3 * (Polynomial.hasseDeriv 2 f ^ 3 +
        Polynomial.hasseDeriv 1 f * Polynomial.hasseDeriv 2 f * Polynomial.hasseDeriv 3 f)) :
    moebius f = (-1 : ℤ) ^ f.natDegree *
      psi2 a (((Nat.choose f.natDegree 2 + Nat.choose f.natDegree 4 : ℕ) : F) +
        resInfty
          (X ^ 3 * (Polynomial.hasseDeriv 2 f ^ 3 +
            Polynomial.hasseDeriv 1 f * Polynomial.hasseDeriv 2 f * Polynomial.hasseDeriv 3 f))
          (f * (Polynomial.hasseDeriv 1 f) ^ 2) +
        resInfty V ((Polynomial.hasseDeriv 1 f) ^ 2)) := by
  let L := f.SplittingField
  let ι : F →+* L := algebraMap F L
  have hsplits : (f.map ι).Splits := Polynomial.SplittingField.splits f
  have hmonic : (f.map ι).Monic := hf.map ι
  have hroots_card : (f.map ι).roots.card = f.natDegree := by
    rw [← hf.natDegree_map ι]
    exact (Polynomial.Splits.natDegree_eq_card_roots hsplits).symm
  let l : List L := (f.map ι).roots.toList
  have hl_len : l.length = f.natDegree := by
    rw [Multiset.length_toList, hroots_card]
  let α : Fin f.natDegree → L := fun i ↦ l.get (i.cast hl_len.symm)
  have hsplit : f.map ι = ∏ i : Fin f.natDegree, (X - C (α i)) := by
    have hprod_ms : f.map ι = ((f.map ι).roots.map (fun r ↦ X - C r)).prod :=
      (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic
        (by rw [hroots_card, hf.natDegree_map])).symm
    rw [hprod_ms]
    have hms_list : (f.map ι).roots = (l : Multiset L) := (Multiset.coe_toList _).symm
    rw [hms_list, Multiset.map_coe, Multiset.prod_coe]
    have hfin : (l.map (fun r ↦ X - C r)).prod = ∏ i : Fin l.length, (X - C (l.get i)) := by
      rw [← List.prod_ofFn]
      congr 1
      apply List.ext_getElem
      · simp
      · intro k hk1 hk2
        simp
    rw [hfin]
    exact Fintype.prod_equiv (finCongr hl_len) (fun i ↦ X - C (l.get i))
      (fun i ↦ X - C (α i)) (fun i ↦ by simp [α])
  have hd := delta2Roots_eq_resInfty hf hsep hsplit hV
  exact moebius_eq_neg_one_pow_mul_psi2 hcard hf hsep hsplit hd

end ResInftyAndHasse

end ChowlaAndTwinPrimeOverFqT
