/-
Adapted from AxiomMath/LeanEval-solutions (`stacks/LeanEval/Chowla/ChowlaDraft/Etale/`),
licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.DeligneConjectureConclusions

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Deligne's conclusions for characters of order at most two

A character `ρ : G →* GL₁(K)` with `ρ g ^ 2 = 1` and open kernel satisfies
`Stacks.EtaleCohomology.HasDeligneConclusions`: Frobenius eigenvalues are `±1`, and the
companions are the same `±1`-valued character with values in every `E_v`.
-/

@[expose] public section

namespace ChowlaDraft

open Polynomial IsDedekindDomain NumberField
open scoped NumberField

section Aux

variable {F : Type*} [Field F]

/-- An element of `GL₁(F)` squaring to `1` in characteristic zero is `1` or `-1`. -/
lemma gl1_eq_one_or_eq_neg_one [CharZero F] (A : GL (Fin 1) F) (h : A ^ 2 = 1) :
    A = 1 ∨ A = -1 := by
  have h' : (A : Matrix (Fin 1) (Fin 1) F) * A = 1 := by
    have := congrArg Units.val h
    simpa [sq] using this
  have h0 : (A : Matrix (Fin 1) (Fin 1) F) 0 0 * (A : Matrix (Fin 1) (Fin 1) F) 0 0 = 1 := by
    have := congrFun (congrFun h' 0) 0
    simpa [Matrix.mul_apply] using this
  have : (A : Matrix (Fin 1) (Fin 1) F) 0 0 = 1 ∨ (A : Matrix (Fin 1) (Fin 1) F) 0 0 = -1 :=
    mul_self_eq_one_iff.1 h0
  rcases this with h1 | h1
  · left
    ext i j
    fin_cases i; fin_cases j
    simpa using h1
  · right
    ext i j
    fin_cases i; fin_cases j
    simpa using h1

/-- In characteristic zero, `-1 ≠ 1` in `GL₁(F)`. -/
lemma gl1_neg_one_ne_one [CharZero F] : (-1 : GL (Fin 1) F) ≠ 1 := by
  intro h
  have := congrArg (fun A : GL (Fin 1) F => (A : Matrix (Fin 1) (Fin 1) F) 0 0) h
  simp at this
  have h2 : (2 : F) = 0 := by linear_combination -this
  exact two_ne_zero h2

/-- The characteristic polynomial of `A ∈ GL₁(F)` equal to `±1` is `X - a` with the matching sign `a = ±1`. -/
lemma charpoly_gl1_sign (A : GL (Fin 1) F) (a : F) (h : A = 1 ∧ a = 1 ∨ A = -1 ∧ a = -1) :
    (A : Matrix (Fin 1) (Fin 1) F).charpoly = X - C a := by
  have : (A : Matrix (Fin 1) (Fin 1) F) = Matrix.diagonal (fun _ => a) := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · ext i j; fin_cases i; fin_cases j; simp
    · ext i j; fin_cases i; fin_cases j; simp
  rw [this, Matrix.charpoly_diagonal]
  simp

/-- The `±1`-valued character attached to a sign-valued `ρ`. -/
noncomputable def signChar {G K : Type*} [Group G] [Field K] [CharZero K]
    (ρ : G →* GL (Fin 1) K) (hsq : ∀ g, ρ g ^ 2 = 1) (F : Type*) [Field F] [CharZero F] :
    G →* GL (Fin 1) F where
  toFun g := by classical exact if ρ g = 1 then 1 else -1
  map_one' := by simp
  map_mul' g h := by
    classical
    rcases gl1_eq_one_or_eq_neg_one _ (hsq g) with h1 | h1 <;>
    rcases gl1_eq_one_or_eq_neg_one _ (hsq h) with h2 | h2 <;>
    simp [h1, h2, gl1_neg_one_ne_one]

end Aux

open Stacks.EtaleCohomology in
/-- **Deligne's conclusions for characters of order `≤ 2`.** -/
theorem hasDeligneConclusions_of_sq_eq_one {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {P : Type*} {K : Type*} [Field K]
    [CharZero K] (Fr : P → G) (p : ℕ) (ι : K →+* ℂ) (ρ : G →* GL (Fin 1) K)
    (hsq : ∀ g, ρ g ^ 2 = 1) (hker : IsOpen (ρ.ker : Set G)) :
    HasDeligneConclusions Fr p ι ρ := by
  classical
  let s : G → K := fun g => if ρ g = 1 then 1 else -1
  have hs : ∀ g, ((ρ g : GL (Fin 1) K) : Matrix (Fin 1) (Fin 1) K).charpoly = X - C (s g) := by
    intro g
    apply charpoly_gl1_sign
    rcases gl1_eq_one_or_eq_neg_one _ (hsq g) with h | h
    · left; simp [s, h]
    · right; refine ⟨h, ?_⟩; simp [s, h, gl1_neg_one_ne_one]
  have hs1 : ∀ g, s g = 1 ∨ s g = -1 := fun g => by
    by_cases h : ρ g = 1 <;> simp [s, h]
  have hcomp : ∃ (E : IntermediateField ℚ K) (_ : NumberField E) (Q : P → E[X]),
      (∀ x, (Q x).map (algebraMap E K) =
        ((ρ (Fr x) : GL (Fin 1) K) : Matrix (Fin 1) (Fin 1) K).charpoly) ∧
      ∀ v : HeightOneSpectrum (𝓞 E), (p : 𝓞 E) ∉ v.asIdeal →
        ∃ ρv : G →* GL (Fin 1) (v.adicCompletion E), Continuous ρv ∧
          ∀ x, ((ρv (Fr x) : GL (Fin 1) (v.adicCompletion E)) :
            Matrix (Fin 1) (Fin 1) (v.adicCompletion E)).charpoly =
              (Q x).map (algebraMap E (v.adicCompletion E)) := by
    haveI : NumberField (⊥ : IntermediateField ℚ K) := ⟨⟩
    let q : G → (⊥ : IntermediateField ℚ K) := fun g => if ρ g = 1 then 1 else -1
    have hq : ∀ g, algebraMap (⊥ : IntermediateField ℚ K) K (q g) = s g := by
      intro g; by_cases h : ρ g = 1 <;> simp [q, s, h]
    refine ⟨⊥, inferInstance, fun x => X - C (q (Fr x)), fun x => ?_, fun v _ => ?_⟩
    · simp [hs, hq]
    · haveI : CharZero (v.adicCompletion (⊥ : IntermediateField ℚ K)) :=
        (RingHom.charZero_iff (algebraMap (⊥ : IntermediateField ℚ K)
          (v.adicCompletion (⊥ : IntermediateField ℚ K))).injective).1 inferInstance
      refine ⟨signChar ρ hsq _, ?_, fun x => ?_⟩
      · -- continuity
        have hopen : IsOpen {g : G | ρ g ≠ 1} := by
          rw [isOpen_iff_mem_nhds]
          intro g hg
          have : (fun k => g * k) '' (ρ.ker : Set G) ⊆ {g | ρ g ≠ 1} := by
            rintro _ ⟨k, hk, rfl⟩
            simpa [MonoidHom.mem_ker.1 hk] using hg
          refine Filter.mem_of_superset ?_ this
          have : (fun k => g * k) '' (ρ.ker : Set G) = (fun k => g⁻¹ * k) ⁻¹' (ρ.ker : Set G) := by
            ext y; constructor
            · rintro ⟨k, hk, rfl⟩; simpa using hk
            · intro hy; exact ⟨g⁻¹ * y, hy, by simp⟩
          rw [this]
          exact (hker.preimage (continuous_const.mul continuous_id)).mem_nhds
            (by simpa using ρ.ker.one_mem)
        have hclopen : IsClopen {g : G | ρ g = 1} :=
          ⟨by simpa [← isOpen_compl_iff, Set.compl_setOf] using hopen, hker⟩
        refine continuous_if (fun a ha => ?_) continuous_const.continuousOn continuous_const.continuousOn
        rw [hclopen.frontier_eq] at ha
        exact absurd ha (Set.notMem_empty _)
      · rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
        apply charpoly_gl1_sign
        by_cases h : ρ (Fr x) = 1
        · left; simp [signChar, q, h]
        · right; simp [signChar, q, h]
  obtain ⟨E, hE, Q, hQ, hc⟩ := hcomp
  refine ⟨?_, ?_, ⟨E, hE, Q, hQ, hc⟩⟩
  · refine ⟨E, hE.to_finiteDimensional, fun x n => ?_⟩
    rw [← hQ x, coeff_map]
    exact (Q x).coeff n |>.2
  · intro x z hz
    rw [hs, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] at hz
    simp only [IsRoot, eval_sub, eval_X, eval_C] at hz
    have : z = ι (s (Fr x)) := sub_eq_zero.1 hz
    rcases hs1 (Fr x) with h | h <;> simp [this, h]

/-- A continuous order-`≤ 2` character `G → GL₁(ℚ_ℓ)` has open kernel. -/
theorem isOpen_ker_of_continuous_of_sq_eq_one {G : Type*} [Group G] [TopologicalSpace G]
    {ℓ : ℕ} [Fact ℓ.Prime] (ρ : G →* GL (Fin 1) ℚ_[ℓ]) (hρ : Continuous ρ)
    (hsq : ∀ g, ρ g ^ 2 = 1) : IsOpen (ρ.ker : Set G) := by
  obtain ⟨U, hU, h1U, hmU⟩ : ∃ U : Set (GL (Fin 1) ℚ_[ℓ]), IsOpen U ∧ (1 : GL (Fin 1) ℚ_[ℓ]) ∈ U
      ∧ (-1 : GL (Fin 1) ℚ_[ℓ]) ∉ U := by
    obtain ⟨U, V, hU, _, h1, h2, hd⟩ := t2_separation (gl1_neg_one_ne_one (F := ℚ_[ℓ])).symm
    exact ⟨U, hU, h1, fun h => Set.disjoint_left.1 hd h h2⟩
  have : (ρ.ker : Set G) = ρ ⁻¹' U := by
    ext g
    simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_preimage]
    rcases gl1_eq_one_or_eq_neg_one _ (hsq g) with h | h
    · simp [h, h1U]
    · simp [h, hmU, gl1_neg_one_ne_one]
  rw [this]
  exact hU.preimage hρ

/-- The `ℓ`-adic corollary of `hasDeligneConclusions_of_sq_eq_one`. -/
theorem hasDeligneConclusions_of_continuous_of_sq_eq_one {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {P : Type*} {ℓ : ℕ} [Fact ℓ.Prime]
    (Fr : P → G) (p : ℕ) (ρ : G →* GL (Fin 1) ℚ_[ℓ]) (hρ : Continuous ρ)
    (hsq : ∀ g, ρ g ^ 2 = 1) (ι : ℚ_[ℓ] →+* ℂ) :
    Stacks.EtaleCohomology.HasDeligneConclusions Fr p ι ρ :=
  hasDeligneConclusions_of_sq_eq_one Fr p ι ρ hsq
    (isOpen_ker_of_continuous_of_sq_eq_one ρ hρ hsq)

end ChowlaDraft
