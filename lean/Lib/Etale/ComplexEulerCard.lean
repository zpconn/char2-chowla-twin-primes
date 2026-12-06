/-
Adapted from AxiomMath/LeanEval-solutions (`stacks/LeanEval/Chowla/ChowlaDraft/Etale/`),
licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Euler characteristic of a bounded complex of finite modules, via cardinalities

For a bounded complex `C` of finite modules, the alternating sum of `v_ℓ |Cⁱ|` equals the
alternating sum of `v_ℓ |Hⁱ(C)|` (`ℓ`-adic valuations of the cardinalities).
-/

@[expose] public section

open CategoryTheory

universe v u

namespace ChowlaDraft

/-- The sign `(-1)ⁱ` as an integer. -/
def sgn (i : ℤ) : ℤ := if Even i then 1 else -1

/-- The signs `(-1)ⁱ` alternate: `sgn (i + 1) = - sgn i`. -/
lemma sgn_succ (i : ℤ) : sgn (i + 1) = - sgn i := by
  by_cases h : Even i <;> simp [sgn, h, Int.even_add_one]

/-- The `ℓ`-adic valuation of the cardinality of a type. -/
noncomputable def cardVal (ℓ : ℕ) (M : Type*) : ℕ := padicValNat ℓ (Nat.card M)

section
variable {R : Type u} [Ring R]

/-- For a short complex with finite middle term, the cardinality of the middle term is the product of the cardinalities of the homology, the image of `f` and the image of `g`. -/
lemma natCard_X₂ (S : ShortComplex (ModuleCat.{v} R)) [Finite S.X₂] :
    Nat.card S.X₂ = Nat.card S.homology * Nat.card (LinearMap.range S.f.hom) *
      Nat.card (LinearMap.range S.g.hom) := by
  have h1 : Nat.card S.X₂ = Nat.card (S.X₂ ⧸ LinearMap.ker S.g.hom) *
      Nat.card (LinearMap.ker S.g.hom) := by
    rw [mul_comm]; exact Submodule.card_eq_card_quotient_mul_card _
  have h2 : Nat.card (S.X₂ ⧸ LinearMap.ker S.g.hom) = Nat.card (LinearMap.range S.g.hom) :=
    Nat.card_congr (S.g.hom.quotKerEquivRange.toEquiv)
  have h3 : Nat.card (LinearMap.ker S.g.hom) =
      Nat.card (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) *
        Nat.card (LinearMap.range S.moduleCatToCycles) := by
    rw [mul_comm]; exact Submodule.card_eq_card_quotient_mul_card _
  have h4 : Nat.card (LinearMap.range S.moduleCatToCycles) = Nat.card (LinearMap.range S.f.hom) := by
    refine Nat.card_congr (Equiv.ofBijective
      (fun x => ⟨x.1.1, by obtain ⟨y, hy⟩ := x.2; exact ⟨y, by rw [← hy]; rfl⟩⟩) ⟨?_, ?_⟩)
    · intro x y hxy
      apply Subtype.ext; apply Subtype.ext
      have := congrArg Subtype.val hxy
      simpa using this
    · rintro ⟨_, y, rfl⟩
      exact ⟨⟨S.moduleCatToCycles y, y, rfl⟩, rfl⟩
  have h5 : Nat.card S.homology =
      Nat.card (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) :=
    Nat.card_congr (S.moduleCatHomologyIso.toLinearEquiv.toEquiv)
  rw [h1, h2, h3, h4, h5]; ring

/-- The `ℓ`-adic valuation of the cardinality of the middle term of a short complex is the sum of those of the homology and of the images of `f` and `g`. -/
lemma cardVal_X₂ (ℓ : ℕ) [Fact ℓ.Prime] (S : ShortComplex (ModuleCat.{v} R)) [Finite S.X₂] :
    cardVal ℓ S.X₂ = cardVal ℓ S.homology + cardVal ℓ (LinearMap.range S.f.hom) +
      cardVal ℓ (LinearMap.range S.g.hom) := by
  have : Finite (LinearMap.ker S.g.hom) := Finite.of_injective Subtype.val Subtype.val_injective
  have hq : Finite S.moduleCatLeftHomologyData.H :=
    Finite.of_surjective (α := LinearMap.ker S.g.hom) _ (Submodule.mkQ_surjective _)
  have : Finite S.homology :=
    Finite.of_equiv _ S.moduleCatHomologyIso.toLinearEquiv.toEquiv.symm
  have : Finite (LinearMap.range S.f.hom) := Finite.of_injective _ Subtype.val_injective
  have : Finite (LinearMap.range S.g.hom) :=
    Finite.of_surjective S.g.hom.rangeRestrict (LinearMap.surjective_rangeRestrict _)
  unfold cardVal
  rw [natCard_X₂ S, padicValNat.mul, padicValNat.mul]
  · exact Nat.card_pos.ne'
  · exact Nat.card_pos.ne'
  · exact (Nat.mul_pos Nat.card_pos Nat.card_pos).ne'
  · exact Nat.card_pos.ne'

/-- **Euler characteristic by cardinalities.** -/
theorem finsum_sgn_cardVal (ℓ : ℕ) [Fact ℓ.Prime] (C : CochainComplex (ModuleCat.{v} R) ℤ)
    [∀ i, Finite (C.X i)] (hs : {i | Nontrivial (C.X i)}.Finite) :
    ∑ᶠ i : ℤ, sgn i * (cardVal ℓ (C.X i) : ℤ) =
      ∑ᶠ i : ℤ, sgn i * (cardVal ℓ (C.homology i) : ℤ) := by
  let bf : ℤ → ℕ := fun j => cardVal ℓ (LinearMap.range (C.d j (j + 1)).hom)
  have key : ∀ j : ℤ, (cardVal ℓ (C.X (j + 1)) : ℤ) =
      cardVal ℓ (C.homology (j + 1)) + bf j + bf (j + 1) := by
    intro j
    have : Finite (C.sc' j (j + 1) (j + 1 + 1)).X₂ := inferInstanceAs (Finite (C.X (j + 1)))
    have hS : cardVal ℓ (C.X (j + 1)) = cardVal ℓ (C.sc' j (j + 1) (j + 1 + 1)).X₂ := rfl
    have e : C.homology (j + 1) ≅ (C.sc' j (j + 1) (j + 1 + 1)).homology :=
      C.homologyIsoSc' j (j + 1) (j + 1 + 1) (by simp) (by simp)
    have hh : cardVal ℓ (C.homology (j + 1)) = cardVal ℓ (C.sc' j (j + 1) (j + 1 + 1)).homology := by
      unfold cardVal; rw [Nat.card_congr e.toLinearEquiv.toEquiv]
    have : cardVal ℓ (C.X (j + 1)) = cardVal ℓ (C.homology (j + 1)) + bf j + bf (j + 1) := by
      rw [hS, cardVal_X₂ ℓ (C.sc' j (j + 1) (j + 1 + 1)), hh]; rfl
    exact_mod_cast this
  have hx0 : ∀ j : ℤ, ¬ Nontrivial (C.X (j + 1)) →
      cardVal ℓ (C.homology (j + 1)) = 0 ∧ bf j = 0 ∧ bf (j + 1) = 0 := by
    intro j hj
    rw [not_nontrivial_iff_subsingleton] at hj
    have h0 : cardVal ℓ (C.X (j + 1)) = 0 := by
      simp [cardVal, Nat.card_of_subsingleton]
    have := key j
    rw [h0] at this
    omega
  let N : Set ℤ := (fun j : ℤ => j + 1) ⁻¹' {i | Nontrivial (C.X i)}
  have hN : N.Finite := hs.preimage (Set.injOn_of_injective (add_left_injective 1))
  have hsupp : ∀ F : ℤ → ℤ, (∀ j, F j ≠ 0 → Nontrivial (C.X (j + 1))) →
      (Function.support F).Finite := fun F hF => hN.subset fun j hj => hF j hj
  let g : ℤ → ℤ := fun j => sgn j * (bf j : ℤ)
  have hg1 : (Function.support g).Finite := hsupp g fun j hj => by
    by_contra hc
    exact hj (by simp [g, (hx0 j hc).2.1])
  have hg2 : (Function.support fun j => g (j + 1)).Finite := hsupp _ fun j hj => by
    by_contra hc
    exact hj (by simp [g, (hx0 j hc).2.2])
  have hh : (Function.support fun j => sgn (j + 1) * (cardVal ℓ (C.homology (j + 1)) : ℤ)).Finite :=
    hsupp _ fun j hj => by
      by_contra hc
      exact hj (by simp [(hx0 j hc).1])
  have hsh : ∑ᶠ j : ℤ, (g (j + 1) - g j) = 0 := by
    rw [finsum_sub_distrib hg2 hg1]
    have := finsum_comp_equiv (Equiv.addRight (1 : ℤ)) (f := g)
    simp only [Equiv.coe_addRight] at this
    rw [this]; ring
  have e1 : ∀ F : ℤ → ℤ, ∑ᶠ i : ℤ, F i = ∑ᶠ j : ℤ, F (j + 1) := fun F => by
    have := finsum_comp_equiv (Equiv.addRight (1 : ℤ)) (f := F)
    simp only [Equiv.coe_addRight] at this
    exact this.symm
  rw [e1 (fun i => sgn i * (cardVal ℓ (C.X i) : ℤ)),
    e1 (fun i => sgn i * (cardVal ℓ (C.homology i) : ℤ))]
  have : ∀ j : ℤ, sgn (j + 1) * (cardVal ℓ (C.X (j + 1)) : ℤ) =
      sgn (j + 1) * (cardVal ℓ (C.homology (j + 1)) : ℤ) + (g (j + 1) - g j) := fun j => by
    rw [key j]; simp only [g, sgn_succ]; ring
  rw [finsum_congr this, finsum_add_distrib hh ((hg2.union hg1).subset (Function.support_sub _ _)), hsh, add_zero]
end

end ChowlaDraft
