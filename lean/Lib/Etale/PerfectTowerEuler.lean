/-
Adapted from AxiomMath/LeanEval-solutions (`stacks/LeanEval/Chowla/ChowlaDraft/Etale/`),
licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib
public import StacksFrontier.Homology.DerivedCategory.InverseSystem.PerfectTowerSystem
public import StacksFrontier.Homology.Perfect.ZModPrimePowerBaseChange
public import Lib.Etale.PerfectEulerRank

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# The `ℓ`-adic Euler characteristic of a perfect tower

The `ℓ`-adic trace of the tower with all endomorphisms replaced by the identity is the integer
`∑ (-1)ⁱ dim_{ℤ/ℓ} Hⁱ(K₀)`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Stacks.InverseSystem
open scoped TensorProduct

universe v

namespace Stacks.InverseSystem

variable {ℓ : ℕ}

/-- The perfect tower with the same levels and transitions but all endomorphisms `πₙ` replaced by
the identity. Its `ℓ`-adic trace is the `ℓ`-adic Euler characteristic of the tower. -/
noncomputable def PerfectTower.withIdEndo (T : PerfectTower.{v} ℓ) :
    PerfectTower.{v} ℓ where
  obj := T.obj
  isPerfect := T.isPerfect
  endo n := 𝟙 _
  transition := T.transition
  comparison_isIso := T.comparison_isIso
  endo_compatible n := by simp

end Stacks.InverseSystem

namespace ChowlaDraft

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- `P` is a finite projective model of the `n`-th level of the tower. -/
def IsModel (T : PerfectTower.{v} ℓ) (n : ℕ)
    (P : CochainComplex (ModuleCat.{v} (ZMod (ℓ ^ (n + 1)))) ℤ) : Prop :=
  FilteredDerived.finiteProjectiveComplex (ZMod (ℓ ^ (n + 1))) P ∧
    Nonempty (DerivedCategory.Q.obj P ≅ T.obj n)

/-- Every level of a perfect tower has a finite projective model. -/
lemma exists_isModel (T : PerfectTower.{v} ℓ) (n : ℕ) : ∃ P, IsModel T n P := by
  obtain ⟨P, hP, e⟩ := (FilteredDerived.isPerfect_iff _ _).mp (T.isPerfect n)
  exact ⟨P, hP, e⟩

/-- A finite projective model of a perfect tower level is a bounded complex. -/
lemma IsModel.bounds {T : PerfectTower.{v} ℓ} {n : ℕ}
    {P : CochainComplex (ModuleCat.{v} (ZMod (ℓ ^ (n + 1)))) ℤ} (h : IsModel T n P) :
    ∃ a b : ℤ, P.IsStrictlyGE a ∧ P.IsStrictlyLE b := by
  obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, _⟩ := h.1
  exact ⟨a, b, ha, hb⟩

/-- The trace of the identity endomorphism on the `n`-th level is the rank Euler characteristic of any model, mod `ℓⁿ⁺¹`. -/
lemma traceAtLevel_withIdEndo_eq (T : PerfectTower.{v} ℓ) (n : ℕ)
    {P : CochainComplex (ModuleCat.{v} (ZMod (ℓ ^ (n + 1)))) ℤ} (h : IsModel T n P) :
    traceAtLevel T.withIdEndo n = ((rankEuler P : ℤ) : ZMod (ℓ ^ (n + 1))) := by
  obtain ⟨hP, ⟨e⟩⟩ := h
  have hfree : ∀ i, Module.Free (ZMod (ℓ ^ (n + 1))) (P.X i) := fun i =>
    haveI := (hP.2 i).1
    haveI := (hP.2 i).2
    Module.free_of_flat_of_isLocalRing
  have := FilteredDerived.perfectDerivedTrace_eq_alternatingTrace (ZMod (ℓ ^ (n + 1)))
    (T.withIdEndo.perfectObj n) (𝟙 _) P hP e (𝟙 P) (by simp only [Category.id_comp]; exact (DerivedCategory.Q.map_id P).trans e.hom_inv_id.symm)
  have h2 := Stacks.InverseSystem.alternatingTrace_eval_eq_sum_trace P hP (𝟙 P)
  have hend : T.withIdEndo.endo n = 𝟙 _ := rfl
  unfold traceAtLevel
  rw [hend, this, h2]
  obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hterms⟩ := hP
  have hfin' : ∀ i, Module.Finite (ZMod (ℓ ^ (n + 1))) (P.X i) := fun i => (hterms i).2
  have hfin := (Set.finite_Icc a b).subset (support_rankEuler_subset P a b)
  have hterm : ∀ i : ℤ, (if Even i then (1 : ZMod (ℓ ^ (n + 1))) else -1) *
      LinearMap.trace (ZMod (ℓ ^ (n + 1))) (P.X i) ((𝟙 P : P ⟶ P).f i).hom =
      ((sgn i * (Module.finrank (ZMod (ℓ ^ (n + 1))) (P.X i) : ℤ) : ℤ) : ZMod (ℓ ^ (n + 1))) := by
    intro i
    haveI := hfin' i
    haveI := hfree i
    have : ((𝟙 P : P ⟶ P).f i).hom = LinearMap.id := by simp
    rw [this, LinearMap.trace_id]
    by_cases hi : Even i <;> simp [sgn, hi]
  rw [finsum_congr hterm, rankEuler]
  exact ((Int.castAddHom (ZMod (ℓ ^ (n + 1)))).map_finsum hfin).symm

section BaseChange

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

/-- Extension of scalars along the structure map of an algebra is the base change `S ⊗[R] M`. -/
noncomputable def extendScalarsTensorIso (M : ModuleCat.{v} R) :
    (ModuleCat.extendScalars.{0, 0, v} (algebraMap R S)).obj M ≅ ModuleCat.of S (S ⊗[R] M) := by
  let X := (ModuleCat.restrictScalars.{0, 0, 0} (algebraMap R S)).obj (ModuleCat.of S S)
  have : IsScalarTower R S X := IsScalarTower.of_algebraMap_smul (fun _ _ ↦ rfl)
  let e : X ≃ₗ[S] S := LinearEquiv.refl S S
  exact (TensorProduct.AlgebraTensorModule.congr e (LinearEquiv.refl R M)).toModuleIso

/-- Extension of scalars preserves the rank of a free module. -/
lemma finrank_extendScalars_obj [Nontrivial R] [Nontrivial S] (M : ModuleCat.{v} R) [Module.Free R M] :
    Module.finrank S ((ModuleCat.extendScalars.{0, 0, v} (algebraMap R S)).obj M) =
      Module.finrank R M := by
  rw [(extendScalarsTensorIso (S := S) M).toLinearEquiv.finrank_eq]
  exact Module.finrank_baseChange

end BaseChange

/-- Termwise reduction of a model of the `(n+1)`-st level is a model of the `n`-th level, with the
same rank Euler characteristic. -/
lemma isModel_baseChange (T : PerfectTower.{v} ℓ) (n : ℕ)
    {P : CochainComplex (ModuleCat.{v} (ZMod (ℓ ^ (n + 1 + 1)))) ℤ} (h : IsModel T (n + 1) P) :
    IsModel T n (((ModuleCat.extendScalars.{0, 0, v} (levelCast ℓ n)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj P) ∧
    rankEuler (((ModuleCat.extendScalars.{0, 0, v} (levelCast ℓ n)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj P) = rankEuler P := by
  letI : Algebra (ZMod (ℓ ^ (n + 1 + 1))) (ZMod (ℓ ^ (n + 1))) := (levelCast ℓ n).toAlgebra
  obtain ⟨hP, ⟨e0⟩⟩ := h
  obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hterms⟩ := hP
  have hfree : ∀ i, Module.Free (ZMod (ℓ ^ (n + 1 + 1))) (P.X i) := fun i =>
    haveI := (hterms i).1
    haveI := (hterms i).2
    Module.free_of_flat_of_isLocalRing
  let P' : CochainComplex (ModuleCat.{v} (ZMod (ℓ ^ (n + 1)))) ℤ := ((ModuleCat.extendScalars.{0, 0, v} (levelCast ℓ n)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj P
  have eT : ∀ i, P'.X i ≅ ModuleCat.of (ZMod (ℓ ^ (n + 1)))
      (ZMod (ℓ ^ (n + 1)) ⊗[ZMod (ℓ ^ (n + 1 + 1))] P.X i) := fun i =>
    extendScalarsTensorIso (R := ZMod (ℓ ^ (n + 1 + 1))) (S := ZMod (ℓ ^ (n + 1))) (P.X i)
  have hfree' : ∀ i, Module.Free (ZMod (ℓ ^ (n + 1))) (P'.X i) := fun i =>
    haveI := hfree i
    Module.Free.of_equiv (eT i).toLinearEquiv.symm
  have hfin' : ∀ i, Module.Finite (ZMod (ℓ ^ (n + 1))) (P'.X i) := fun i =>
    haveI := (hterms i).2
    Module.Finite.equiv (eT i).toLinearEquiv.symm
  have hzero : ∀ i, IsZero (P.X i) → IsZero (P'.X i) := fun i hi =>
    Functor.map_isZero (ModuleCat.extendScalars.{0, 0, v} (levelCast ℓ n)) hi
  have hGE : P'.IsStrictlyGE a := (CochainComplex.isStrictlyGE_iff P' a).mpr fun i hi =>
    hzero i (P.isZero_of_isStrictlyGE a i hi)
  have hLE : P'.IsStrictlyLE b := (CochainComplex.isStrictlyLE_iff P' b).mpr fun i hi =>
    hzero i (P.isZero_of_isStrictlyLE b i hi)
  refine ⟨⟨⟨⟨⟨a, hGE⟩, ⟨b, hLE⟩⟩, fun i => ⟨?_, hfin' i⟩⟩, ?_⟩, ?_⟩
  · haveI := hfree' i
    infer_instance
  · have : ∀ j, Projective (P.X j) := fun j => by
      haveI := (hterms j).1
      infer_instance
    have hiso : IsIso ((levelComparison.{v} n).app P) :=
      (levelExtensionData.{v} ℓ n).comparison_isIso_of_projective P b
    have e1 : (levelBaseChange.{v} ℓ n).obj (DerivedCategory.Q.obj P) ≅ DerivedCategory.Q.obj P' :=
      asIso ((levelComparison.{v} n).app P)
    have e2 : (levelBaseChange.{v} ℓ n).obj (T.obj (n + 1)) ≅ T.obj n :=
      haveI := T.comparison_isIso n
      asIso (((levelAdjunction.{v} ℓ n).homEquiv _ _).symm (T.transition n))
    exact ⟨e1.symm ≪≫ (levelBaseChange.{v} ℓ n).mapIso e0 ≪≫ e2⟩
  · unfold rankEuler
    refine finsum_congr fun i => ?_
    haveI := hfree i
    rw [show Module.finrank (ZMod (ℓ ^ (n + 1))) (P'.X i) = Module.finrank (ZMod (ℓ ^ (n + 1 + 1))) (P.X i) from
      finrank_extendScalars_obj (R := ZMod (ℓ ^ (n + 1 + 1))) (S := ZMod (ℓ ^ (n + 1))) (P.X i)]

/-- The rank Euler characteristic is independent of the choice of model: any two models of the same level have the same `rankEuler`. -/
lemma rankEuler_eq_of_isModel (T : PerfectTower.{v} ℓ) (n : ℕ)
    {P P' : CochainComplex (ModuleCat.{v} (ZMod (ℓ ^ (n + 1)))) ℤ}
    (h : IsModel T n P) (h' : IsModel T n P') : rankEuler P = rankEuler P' := by
  obtain ⟨a, b, ha, hb⟩ := h.bounds
  obtain ⟨a', b', ha', hb'⟩ := h'.bounds
  haveI := fun i => (h.1.2 i).1
  haveI := fun i => (h.1.2 i).2
  haveI := fun i => (h'.1.2 i).1
  haveI := fun i => (h'.1.2 i).2
  obtain ⟨e⟩ := h.2
  obtain ⟨e'⟩ := h'.2
  exact rankEuler_eq_of_iso n P P' a b a' b' (e ≪≫ e'.symm)

/-- The rank Euler characteristic of any model of any level is the same integer. -/
lemma rankEuler_eq_of_isModel_all (T : PerfectTower.{v} ℓ)
    {P0 : CochainComplex (ModuleCat.{v} (ZMod (ℓ ^ (0 + 1)))) ℤ} (h0 : IsModel T 0 P0) :
    ∀ (n : ℕ) (P : CochainComplex (ModuleCat.{v} (ZMod (ℓ ^ (n + 1)))) ℤ),
      IsModel T n P → rankEuler P = rankEuler P0 := by
  intro n
  induction n with
  | zero => exact fun P hP => rankEuler_eq_of_isModel T 0 hP h0
  | succ n ih =>
    intro P hP
    obtain ⟨h1, h2⟩ := isModel_baseChange T n hP
    rw [← h2]
    exact ih _ h1

/-- **The traces of the identity of a perfect tower are the reductions of one integer**, the
rank Euler characteristic, which is `∑ (-1)ⁱ v_ℓ |Hⁱ(K₀)|`. -/
theorem exists_traceAtLevel_withIdEndo (T : PerfectTower.{v} ℓ) :
    ∃ N : ℤ, (∀ n, traceAtLevel T.withIdEndo n = (N : ZMod (ℓ ^ (n + 1)))) ∧
      N = ∑ᶠ i : ℤ, sgn i * (cardVal ℓ (levelCohomology T i 0) : ℤ) := by
  obtain ⟨P0, h0⟩ := exists_isModel T 0
  refine ⟨rankEuler P0, fun n => ?_, ?_⟩
  · obtain ⟨P, hP⟩ := exists_isModel T n
    rw [traceAtLevel_withIdEndo_eq T n hP, rankEuler_eq_of_isModel_all T h0 n P hP]
  · obtain ⟨a, b, ha, hb⟩ := h0.bounds
    haveI := fun i => (h0.1.2 i).1
    haveI := fun i => (h0.1.2 i).2
    have h := natCast_succ_mul_rankEuler (ℓ := ℓ) 0 P0 a b
    obtain ⟨e⟩ := h0.2
    have hc : ∀ i, cardVal ℓ (P0.homology i) = cardVal ℓ (levelCohomology T i 0) := fun i => by
      let iso : P0.homology i ≅ levelCohomology T i 0 :=
        ((DerivedCategory.homologyFunctorFactors (ModuleCat.{v} (ZMod (ℓ ^ (0 + 1)))) i).app P0).symm
          ≪≫ (DerivedCategory.homologyFunctor (ModuleCat.{v} (ZMod (ℓ ^ (0 + 1)))) i).mapIso e
      unfold cardVal
      rw [Nat.card_congr iso.toLinearEquiv.toEquiv]
    simp only [Nat.cast_zero, zero_add, one_mul] at h
    rw [h]
    exact finsum_congr fun i => by rw [hc i]

end ChowlaDraft
