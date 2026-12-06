/-
Adapted from AxiomMath/LeanEval-solutions (`stacks/LeanEval/Chowla/ChowlaDraft/Etale/`),
licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib
public import Lib.Etale.ComplexEulerCard

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# The rank Euler characteristic of a perfect complex over `ℤ/ℓⁿ⁺¹`

For a bounded complex `P` of finite projective `ℤ/ℓⁿ⁺¹`-modules, the integer
`∑ (-1)ⁱ rank Pⁱ` is `1/(n+1)` times `∑ (-1)ⁱ v_ℓ |Hⁱ(P)|`, so is invariant under
quasi-isomorphism (and indeed isomorphism in the derived category).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v

namespace ChowlaDraft

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- `ℤ/ℓⁿ⁺¹` is nontrivial. -/
instance nontrivial_zmod_prime_pow_succ (n : ℕ) : Nontrivial (ZMod (ℓ ^ (n + 1))) := by
  haveI : Fact (1 < ℓ ^ (n + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero n) (Fact.out : ℓ.Prime).one_lt⟩
  exact ZMod.nontrivial _

/-- `ℤ/ℓⁿ⁺¹` is a local ring. -/
instance isLocalRing_zmod_prime_pow_succ (n : ℕ) : IsLocalRing (ZMod (ℓ ^ (n + 1))) := by
  haveI : NeZero (ℓ ^ n) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  exact IsLocalRing.of_surjective' (PadicInt.toZModPow (p := ℓ) (n + 1)) (fun x =>
    ⟨(x.val : ℤ_[ℓ]), by simp⟩)

/-- The rank Euler characteristic `∑ (-1)ⁱ rank Pⁱ`. -/
noncomputable def rankEuler {R : Type} [CommRing R] (P : CochainComplex (ModuleCat.{v} R) ℤ) : ℤ :=
  ∑ᶠ i : ℤ, sgn i * (Module.finrank R (P.X i) : ℤ)

/-- A finite free `ℤ/ℓⁿ⁺¹`-module of rank `r` has cardinality `ℓ^((n+1) r)`, i.e. `ℓ`-adic valuation of its cardinality `(n+1) * r`. -/
lemma cardVal_eq_of_free (n : ℕ) (M : Type v) [AddCommGroup M] [Module (ZMod (ℓ ^ (n + 1))) M]
    [Module.Finite (ZMod (ℓ ^ (n + 1))) M] [Module.Free (ZMod (ℓ ^ (n + 1))) M] :
    cardVal ℓ M = (n + 1) * Module.finrank (ZMod (ℓ ^ (n + 1))) M := by
  let b := Module.Free.chooseBasis (ZMod (ℓ ^ (n + 1))) M
  have h1 : Nat.card M = ℓ ^ ((n + 1) * Module.finrank (ZMod (ℓ ^ (n + 1))) M) := by
    rw [Nat.card_congr b.equivFun.toEquiv, Nat.card_fun, Nat.card_zmod, ← pow_mul,
      Module.finrank_eq_nat_card_basis b]
  unfold cardVal
  rw [h1, padicValNat.prime_pow]

/-- For a bounded complex, the degrees in which `P.X i` is nontrivial lie in the interval `[a, b]`. -/
lemma nontrivial_X_subset_Icc {R : Type} [Ring R] (P : CochainComplex (ModuleCat.{v} R) ℤ)
    (a b : ℤ) [P.IsStrictlyGE a] [P.IsStrictlyLE b] :
    {i | Nontrivial (P.X i)} ⊆ Set.Icc a b := by
  intro i hi
  by_contra hab
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hab
  have hz : IsZero (P.X i) := by
    rcases hab with h | h
    · exact P.isZero_of_isStrictlyGE a i h
    · exact P.isZero_of_isStrictlyLE b i h
  have : Subsingleton (P.X i) := ModuleCat.subsingleton_of_isZero hz
  exact (not_nontrivial_iff_subsingleton.mpr this) hi

/-- The Euler-characteristic summands `(-1)ⁱ rank Pⁱ` of a bounded complex are supported in `[a, b]`. -/
lemma support_rankEuler_subset {R : Type} [CommRing R] [Nontrivial R] (P : CochainComplex (ModuleCat.{v} R) ℤ)
    (a b : ℤ) [P.IsStrictlyGE a] [P.IsStrictlyLE b] :
    Function.support (fun i : ℤ => sgn i * (Module.finrank R (P.X i) : ℤ)) ⊆ Set.Icc a b := by
  intro i hi
  apply nontrivial_X_subset_Icc P a b
  by_contra hc
  rw [Set.mem_setOf_eq, not_nontrivial_iff_subsingleton] at hc
  apply hi
  show sgn i * (Module.finrank R (P.X i) : ℤ) = 0
  rw [Module.finrank_zero_of_subsingleton]; simp

/-- **Rank versus cardinality Euler characteristic**: for a bounded complex `P` of finite projective `ℤ/ℓⁿ⁺¹`-modules, `(n+1) * χ_rank(P) = ∑ᶠ (-1)ⁱ v_ℓ(|Hⁱ(P)|)`. -/
theorem natCast_succ_mul_rankEuler (n : ℕ)
    (P : CochainComplex (ModuleCat.{v} (ZMod (ℓ ^ (n + 1)))) ℤ) (a b : ℤ)
    [P.IsStrictlyGE a] [P.IsStrictlyLE b]
    [∀ i, Module.Finite (ZMod (ℓ ^ (n + 1))) (P.X i)]
    [∀ i, Module.Projective (ZMod (ℓ ^ (n + 1))) (P.X i)] :
    ((n : ℤ) + 1) * rankEuler P = ∑ᶠ i : ℤ, sgn i * (cardVal ℓ (P.homology i) : ℤ) := by
  have hfree : ∀ i, Module.Free (ZMod (ℓ ^ (n + 1))) (P.X i) := fun i =>
    Module.free_of_flat_of_isLocalRing
  have hfin : ∀ i, Finite (P.X i) := fun i => Module.finite_of_finite (ZMod (ℓ ^ (n + 1)))
  have hs : {i | Nontrivial (P.X i)}.Finite := (Set.finite_Icc a b).subset
    (nontrivial_X_subset_Icc P a b)
  rw [← finsum_sgn_cardVal ℓ P hs, rankEuler, mul_finsum]
  · refine finsum_congr fun i => ?_
    rw [cardVal_eq_of_free n (P.X i)]; push_cast; ring

/-- **The rank Euler characteristic is a derived invariant.** -/
theorem rankEuler_eq_of_iso (n : ℕ)
    (P P' : CochainComplex (ModuleCat.{v} (ZMod (ℓ ^ (n + 1)))) ℤ) (a b a' b' : ℤ)
    [P.IsStrictlyGE a] [P.IsStrictlyLE b] [P'.IsStrictlyGE a'] [P'.IsStrictlyLE b']
    [∀ i, Module.Finite (ZMod (ℓ ^ (n + 1))) (P.X i)]
    [∀ i, Module.Projective (ZMod (ℓ ^ (n + 1))) (P.X i)]
    [∀ i, Module.Finite (ZMod (ℓ ^ (n + 1))) (P'.X i)]
    [∀ i, Module.Projective (ZMod (ℓ ^ (n + 1))) (P'.X i)]
    (e : DerivedCategory.Q.obj P ≅ DerivedCategory.Q.obj P') :
    rankEuler P = rankEuler P' := by
  have h := natCast_succ_mul_rankEuler (ℓ := ℓ) n P a b
  have h' := natCast_succ_mul_rankEuler (ℓ := ℓ) n P' a' b'
  have hc : ∀ i, cardVal ℓ (P.homology i) = cardVal ℓ (P'.homology i) := fun i => by
    let iso : P.homology i ≅ P'.homology i :=
      ((DerivedCategory.homologyFunctorFactors (ModuleCat.{v} (ZMod (ℓ ^ (n + 1)))) i).app P).symm
        ≪≫ (DerivedCategory.homologyFunctor (ModuleCat.{v} (ZMod (ℓ ^ (n + 1)))) i).mapIso e ≪≫
        (DerivedCategory.homologyFunctorFactors (ModuleCat.{v} (ZMod (ℓ ^ (n + 1)))) i).app P'
    unfold cardVal
    rw [Nat.card_congr iso.toLinearEquiv.toEquiv]
  have : ((n : ℤ) + 1) * rankEuler P = ((n : ℤ) + 1) * rankEuler P' := by
    rw [h, h']; exact finsum_congr fun i => by rw [hc i]
  exact mul_left_cancel₀ (by positivity) this

end ChowlaDraft
