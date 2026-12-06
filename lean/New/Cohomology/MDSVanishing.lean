import New.Cohomology.ArtinSchreierBridge
import New.Cohomology.DerivedTruncation
import New.Cohomology.HyperplaneArrangement
import New.Chowla.Assembly
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactlySupportedCohomologyExt
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.AffineFiniteType
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.SeparablyClosed
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.DenseOpenSmoothDuality
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.LisseExtVanishing
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.CurvePointDuality
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.ProperCurveRelativeDualityInputProof
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.TopCohomologyPointClassProof
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.PoincareDualityFibrationStepProof
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricLAdicCompactSupport
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.WeilIIFinalAssemblyLeaves
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ModuleTensor.Monoidal
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ModuleTensor.InverseImageMonoidal
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.CohomologicalBound
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.LocallyFreeProjectionFormula
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.InverseImageFamilyVanishing
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.LocallyConstantEtaleCover
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.LocallyConstantTensor
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.ArtinSchreierLevelSheafTensor
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.ArtinSchreierTwistNoInvariants
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactSupportSchemeIsoTransport
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.CompactSupportTopExcision
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.CurveTopCompactSupportNoConstantQuotient
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.FourierGenericCoinvariantCurveHalf
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.HenselianRings.StrictHenselizationDiscreteValuation
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SpecializationStalkIdentifications
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.EtaleModuleExtForgetPullback
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Kunneth.TensorBaseChangeOverField
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Kunneth.ProjectionMapConstructible
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Kunneth.EtaleCoefficientsAbelianPullback
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Kunneth.BaseChangeMapBoundedBelow
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LocalAcyclicity.ProperSpecialization
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.ProperBaseChangeTheoremUnconditional
import StacksFrontier.CategoryTheory.Sites.Cohomology.UnboundedDerivedFunctor.SingleObject
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmoothBaseChange.LocalAcyclicity.SmoothMorphisms
import StacksFrontier.AlgebraicGeometry.ProjCoherentCohomologyFinite.Basic
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.BaseChange
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.HomologyGeometricFibres
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.ConstructibilityUnconditional

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-!
# MDS High- & Low-Degree Vanishing for Characteristic-2 Artin–Schreier Sheaves (Theorems B1 & B2)

This file proves:
* **Lower-degree vanishing (`isZero_asHcMod3_of_lt`)**: `H^i_c(A, ℒ_g) = 0` for all `i < D`
  unconditionally for every affine hyperplane arrangement `A` with `A.prodPoly ≠ 0`.
* **Theorem B1 (`isZero_asHcMod3_of_isMDS_isGAP`)**: for an MDS general-affine-position (`IsGAP`)
  cluster arrangement `C` over an algebraically closed field `K` of characteristic `2` with
  `D ≤ C.activeClusters.card`, `H^i_c(C, ℒ_g) = 0` for all `i ≠ D`.
* **Theorem B2 (`isZero_asHcMod3_of_isMDS`)**: for any MDS cluster arrangement `C` over `K` with
  `1 ≤ D` and `D - 1 ≤ C.activeClusters.card` (without `IsGAP`), `H^i_c(C, ℒ_g) = 0` for all
  `i ∉ {D, D + 1}`.
* **Master Vandermonde corollary (`vandermondeASBound_of_betti_bound`)**: reduces
  `VandermondeASBound a` cleanly to the total-Betti bound from `LerayGOSBetti`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MonoidalCategory
open AlgebraicGeometry Stacks.EtaleCohomology New.Cohomology

namespace ChowlaAndTwinPrimeOverFqT

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
attribute [-instance] AlgebraicGeometry.Scheme.etaleSheaves_enoughInjectives

/-! ## §1. Artin–Schreier Sheaf Structure and Unconditional Lower/Upper Vanishing -/

section ArtinSchreierSheafStructure

/-- In characteristic `2`, `(3 : K)` is a unit. -/
lemma isUnit_three_of_char2 (K : Type*) [Field K] [CharP K 2] : IsUnit (3 : K) := by
  have h3 : (3 : K) = 1 := by
    have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
    calc (3 : K) = (2 : K) + 1 := by norm_num
      _ = 0 + 1 := by rw [h2]
      _ = 1 := zero_add 1
  rw [h3]
  exact isUnit_one

/-- For a split ring `A × A`, the first projection `Spec A ⟶ Spec (A × A)` is a closed immersion. -/
private lemma isClosedImmersion_specMap_fst (A : Type) [CommRing A] :
    IsClosedImmersion (Spec.map (CommRingCat.ofHom (RingHom.fst A A))) :=
  IsClosedImmersion.spec_of_surjective _ fun a => ⟨(a, 0), rfl⟩

/-- For a split ring `A × A`, the second projection `Spec A ⟶ Spec (A × A)` is a closed immersion. -/
private lemma isClosedImmersion_specMap_snd (A : Type) [CommRing A] :
    IsClosedImmersion (Spec.map (CommRingCat.ofHom (RingHom.snd A A))) :=
  IsClosedImmersion.spec_of_surjective _ fun a => ⟨(0, a), rfl⟩

/-- Every prime ideal of `A × A` lies in the range of `Spec (fst)` or `Spec (snd)`, disjointly. -/
private lemma range_specMap_fst_compl (A : Type) [CommRing A] :
    Set.range (Spec.map (CommRingCat.ofHom (RingHom.fst A A))).base =
      (Set.range (Spec.map (CommRingCat.ofHom (RingHom.snd A A))).base)ᶜ := by
  ext 𝔭
  constructor
  · rintro ⟨𝔮, h𝔮⟩ ⟨𝔯, h𝔯⟩
    have h10 : ((1 : A), (0 : A)) ∈ 𝔭.asIdeal := by
      have : ((1 : A), (0 : A)) ∈ Ideal.comap (RingHom.snd A A) 𝔯.asIdeal := by
        simp [Ideal.mem_comap]
      rwa [← h𝔯]
    have h01 : ((0 : A), (1 : A)) ∈ 𝔭.asIdeal := by
      have : ((0 : A), (1 : A)) ∈ Ideal.comap (RingHom.fst A A) 𝔮.asIdeal := by
        simp [Ideal.mem_comap]
      rwa [← h𝔮]
    have h1 : ((1 : A), (1 : A)) ∈ 𝔭.asIdeal := by
      simpa using 𝔭.asIdeal.add_mem h10 h01
    exact 𝔭.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  · intro hnot
    have hmul : ((1 : A), (0 : A)) * ((0 : A), (1 : A)) ∈ 𝔭.asIdeal := by
      have h0 : ((1 : A), (0 : A)) * ((0 : A), (1 : A)) = 0 := by ext <;> simp
      rw [h0]
      exact 𝔭.asIdeal.zero_mem
    rcases 𝔭.isPrime.mem_or_mem hmul with h10 | h01
    · exfalso
      apply hnot
      let I : Ideal A :=
        { carrier := {b : A | ((0 : A), b) ∈ 𝔭.asIdeal}
          add_mem' := fun {b₁ b₂} h₁ h₂ => by
            change ((0 : A), b₁ + b₂) ∈ 𝔭.asIdeal
            simpa using 𝔭.asIdeal.add_mem h₁ h₂
          zero_mem' := 𝔭.asIdeal.zero_mem
          smul_mem' := fun c {b} hb => by
            change ((0 : A), c * b) ∈ 𝔭.asIdeal
            have := 𝔭.asIdeal.mul_mem_left ((0 : A), c) hb
            simpa using this }
      have hI_mem : ∀ x : A × A, x ∈ 𝔭.asIdeal ↔ x.2 ∈ I := fun ⟨a, b⟩ => by
        change (a, b) ∈ 𝔭.asIdeal ↔ (0, b) ∈ 𝔭.asIdeal
        have ha : (a, (0 : A)) ∈ 𝔭.asIdeal := by
          have := 𝔭.asIdeal.mul_mem_left (a, (0 : A)) h10
          simpa using this
        constructor
        · intro hab
          have := 𝔭.asIdeal.sub_mem hab ha
          simpa using this
        · intro h0b
          have := 𝔭.asIdeal.add_mem ha h0b
          simpa using this
      have hI_prime : I.IsPrime := by
        refine ⟨fun htop => ?_, fun {b₁ b₂} h => ?_⟩
        · have h1I : (1 : A) ∈ I := htop.symm ▸ Submodule.mem_top
          have h01' : ((0 : A), (1 : A)) ∈ 𝔭.asIdeal := h1I
          have h11 : ((1 : A), (1 : A)) ∈ 𝔭.asIdeal := by
            simpa using 𝔭.asIdeal.add_mem h10 h01'
          exact 𝔭.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h11 isUnit_one)
        · have h' : ((0 : A), b₁ * b₂) ∈ 𝔭.asIdeal := h
          have hmul' : ((0 : A), b₁) * ((0 : A), b₂) ∈ 𝔭.asIdeal := by
            simpa using h'
          exact 𝔭.isPrime.mem_or_mem hmul'
      refine ⟨⟨I, hI_prime⟩, PrimeSpectrum.ext (Ideal.ext fun x => ?_)⟩
      exact (hI_mem x).symm
    · let I : Ideal A :=
        { carrier := {a : A | (a, (0 : A)) ∈ 𝔭.asIdeal}
          add_mem' := fun {a₁ a₂} h₁ h₂ => by
            change (a₁ + a₂, (0 : A)) ∈ 𝔭.asIdeal
            simpa using 𝔭.asIdeal.add_mem h₁ h₂
          zero_mem' := 𝔭.asIdeal.zero_mem
          smul_mem' := fun c {a} ha => by
            change (c * a, (0 : A)) ∈ 𝔭.asIdeal
            have := 𝔭.asIdeal.mul_mem_left (c, (0 : A)) ha
            simpa using this }
      have hI_mem : ∀ x : A × A, x ∈ 𝔭.asIdeal ↔ x.1 ∈ I := fun ⟨a, b⟩ => by
        change (a, b) ∈ 𝔭.asIdeal ↔ (a, 0) ∈ 𝔭.asIdeal
        have hb : ((0 : A), b) ∈ 𝔭.asIdeal := by
          have := 𝔭.asIdeal.mul_mem_left ((0 : A), b) h01
          simpa using this
        constructor
        · intro hab
          have := 𝔭.asIdeal.sub_mem hab hb
          simpa using this
        · intro ha0
          have := 𝔭.asIdeal.add_mem ha0 hb
          simpa using this
      have hI_prime : I.IsPrime := by
        refine ⟨fun htop => ?_, fun {a₁ a₂} h => ?_⟩
        · have h1I : (1 : A) ∈ I := htop.symm ▸ Submodule.mem_top
          have h10' : ((1 : A), (0 : A)) ∈ 𝔭.asIdeal := h1I
          have h11 : ((1 : A), (1 : A)) ∈ 𝔭.asIdeal := by
            simpa using 𝔭.asIdeal.add_mem h10' h01
          exact 𝔭.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h11 isUnit_one)
        · have h' : (a₁ * a₂, (0 : A)) ∈ 𝔭.asIdeal := h
          have hmul' : (a₁, (0 : A)) * (a₂, (0 : A)) ∈ 𝔭.asIdeal := by
            simpa using h'
          exact 𝔭.isPrime.mem_or_mem hmul'
      refine ⟨⟨I, hI_prime⟩, PrimeSpectrum.ext (Ideal.ext fun x => ?_)⟩
      exact (hI_mem x).symm

/-- A morphism in `EtaleModules Λ X` is an isomorphism if its inverse images along a jointly
surjective family of morphisms are isomorphisms. -/
private lemma isIso_of_forall_isIso_etaleModuleInverseImage (Λ : Type) [Ring Λ]
    {X : Scheme.{0}} {ι : Type} {Y : ι → Scheme.{0}} (g : ∀ i, Y i ⟶ X)
    (hsurj : ⋃ i, Set.range (g i).base = Set.univ)
    {M N : EtaleModules.{0, 0} Λ X} (φ : M ⟶ N)
    (hφ : ∀ i, IsIso ((etaleModuleInverseImage.{0, 0} Λ (g i)).map φ)) :
    IsIso φ := by
  have hker : IsZero (Limits.kernel φ) := by
    refine isZero_of_forall_isZero_etaleModuleInverseImage Λ g hsurj _ fun i => ?_
    have := etaleModuleInverseImage_preservesFiniteLimits.{0, 0} Λ (g i)
    have := hφ i
    have hk : IsZero (Limits.kernel ((etaleModuleInverseImage.{0, 0} Λ (g i)).map φ)) := by
      rw [IsZero.iff_id_eq_zero, ← cancel_mono (Limits.kernel.ι _), Category.id_comp,
        Limits.zero_comp, ← cancel_mono ((etaleModuleInverseImage.{0, 0} Λ (g i)).map φ),
        Limits.kernel.condition, Limits.zero_comp]
    exact hk.of_iso (PreservesKernel.iso (etaleModuleInverseImage.{0, 0} Λ (g i)) φ)
  have hcoker : IsZero (Limits.cokernel φ) := by
    refine isZero_of_forall_isZero_etaleModuleInverseImage Λ g hsurj _ fun i => ?_
    have := etaleModuleInverseImage_preservesFiniteColimits.{0, 0} Λ (g i)
    have := hφ i
    have hc : IsZero (Limits.cokernel ((etaleModuleInverseImage.{0, 0} Λ (g i)).map φ)) := by
      rw [IsZero.iff_id_eq_zero, ← cancel_epi (Limits.cokernel.π _), Category.comp_id,
        Limits.comp_zero, ← cancel_epi ((etaleModuleInverseImage.{0, 0} Λ (g i)).map φ),
        Limits.cokernel.condition, Limits.comp_zero]
    exact hc.of_iso (PreservesCokernel.iso (etaleModuleInverseImage.{0, 0} Λ (g i)) φ)
  have : Mono φ := Preadditive.mono_of_kernel_zero (hker.eq_of_src _ _)
  have : Epi φ := Preadditive.epi_of_cokernel_zero (hcoker.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi φ

/-- Pullback of a closed-immersion pushforward along a disjoint morphism vanishes. -/
private lemma isZero_etaleModuleInverseImage_directImage_of_disjoint (Λ : Type) [Ring Λ]
    {X Y Z : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i] (j : Y ⟶ X)
    (hdisj : Disjoint (Set.range j.base) (Set.range i.base))
    (M : EtaleModules.{0, 0} Λ Z) :
    IsZero ((etaleModuleInverseImage.{0, 0} Λ j).obj
      ((etaleModuleDirectImage.{0, 0} Λ i).obj M)) := by
  have : IsIntegralHom i := inferInstance
  have := isIso_etaleModuleBaseChange_of_isIntegralHom Λ i (pullback.snd i j) j (pullback.fst i j)
    (IsPullback.of_hasPullback i j).flip
  have hEmpty : IsEmpty (pullback i j : Scheme.{0}) := by
    refine ⟨fun x => ?_⟩
    have h1 : (pullback.snd i j ≫ j).base x ∈ Set.range j.base := ⟨(pullback.snd i j).base x, rfl⟩
    have h2 : (pullback.fst i j ≫ i).base x ∈ Set.range i.base := ⟨(pullback.fst i j).base x, rfl⟩
    rw [pullback.condition] at h2
    exact Set.disjoint_left.mp hdisj h1 h2
  have hzero_pb : IsZero ((etaleModuleInverseImage.{0, 0} Λ (pullback.fst i j)).obj M) := by
    refine isZero_of_forall_isZero_etaleModuleInverseImage Λ
      (T := fun x : PEmpty => PEmpty.elim x) (fun x => PEmpty.elim x) ?_ _ (fun x => PEmpty.elim x)
    ext x
    exact (hEmpty.false x).elim
  have hzero_di : IsZero ((etaleModuleDirectImage.{0, 0} Λ (pullback.snd i j)).obj
      ((etaleModuleInverseImage.{0, 0} Λ (pullback.fst i j)).obj M)) :=
    (etaleModuleDirectImage.{0, 0} Λ (pullback.snd i j)).map_isZero hzero_pb
  exact hzero_di.of_iso (asIso ((etaleModuleBaseChange.{0, 0} Λ i (pullback.snd i j) j
    (pullback.fst i j) (IsPullback.of_hasPullback i j).flip.w).app M))

/-- Any monomorphism `s : Y ⟶ X` yields a pullback square `(𝟙 Y, 𝟙 Y, s, s)`. -/
private lemma isPullback_id_of_mono {X Y : Scheme.{0}} (s : Y ⟶ X) [Mono s] :
    IsPullback (𝟙 Y) (𝟙 Y) s s where
  w := rfl
  isLimit' := ⟨PullbackCone.IsLimit.mk rfl (fun t => t.fst)
    (fun t => Category.comp_id t.fst)
    (fun t => by
      rw [Category.comp_id]
      exact (cancel_mono s).mp t.condition)
    (fun t m hm _ => by simpa using hm)⟩

/-- Any sheaf `N` on `Spec (A × A)` splits canonically as `(s₀)_* s₀⁻¹ N ⊞ (s₁)_* s₁⁻¹ N`. -/
private def splitProdSheafIso (Λ : Type) [Ring Λ] (A : Type) [CommRing A]
    (N : EtaleModules.{0, 0} Λ (Spec (.of (A × A)))) :
    N ≅ (etaleModuleDirectImage.{0, 0} Λ (Spec.map (CommRingCat.ofHom (RingHom.fst A A)))).obj
        ((etaleModuleInverseImage.{0, 0} Λ (Spec.map (CommRingCat.ofHom (RingHom.fst A A)))).obj N) ⊞
      (etaleModuleDirectImage.{0, 0} Λ (Spec.map (CommRingCat.ofHom (RingHom.snd A A)))).obj
        ((etaleModuleInverseImage.{0, 0} Λ (Spec.map (CommRingCat.ofHom (RingHom.snd A A)))).obj N) := by
  let s₀ : Spec (.of A) ⟶ Spec (.of (A × A)) := Spec.map (CommRingCat.ofHom (RingHom.fst A A))
  let s₁ : Spec (.of A) ⟶ Spec (.of (A × A)) := Spec.map (CommRingCat.ofHom (RingHom.snd A A))
  have : IsClosedImmersion s₀ := isClosedImmersion_specMap_fst A
  have : IsClosedImmersion s₁ := isClosedImmersion_specMap_snd A
  have : IsIntegralHom s₀ := inferInstance
  have : IsIntegralHom s₁ := inferInstance
  have hdisj : Disjoint (Set.range s₀.base) (Set.range s₁.base) := by
    rw [range_specMap_fst_compl A]
    exact disjoint_compl_left
  let u₀ := (etaleModuleInverseImageAdj.{0, 0} Λ s₀).unit.app N
  let u₁ := (etaleModuleInverseImageAdj.{0, 0} Λ s₁).unit.app N
  let φ := biprod.lift u₀ u₁
  have hsurj : ⋃ b : Bool, Set.range (if b then s₀ else s₁).base = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Bool.exists_bool, ↓reduceIte, Set.mem_univ, iff_true]
    by_cases hx : x ∈ Set.range s₁.base
    · exact Or.inl hx
    · refine Or.inr ?_
      change x ∈ Set.range s₀.base
      rw [range_specMap_fst_compl A]
      exact hx
  have hiso_unit : ∀ (s : Spec (.of A) ⟶ Spec (.of (A × A))) [IsClosedImmersion s],
      IsIso ((etaleModuleInverseImage.{0, 0} Λ s).map
        ((etaleModuleInverseImageAdj.{0, 0} Λ s).unit.app N)) := by
    intro s _
    have : IsIntegralHom s := inferInstance
    have : Mono s := inferInstance
    have hsq : IsPullback (𝟙 (Spec (.of A))) (𝟙 (Spec (.of A))) s s := isPullback_id_of_mono s
    have := isIso_etaleModuleBaseChange_of_isIntegralHom Λ s (𝟙 _) s (𝟙 _) hsq
    have htri := (etaleModuleInverseImageAdj.{0, 0} Λ s).left_triangle_components N
    have hbc := inverseImage_map_etaleModuleBaseChange_comp_counit Λ s (𝟙 _) s (𝟙 _) hsq.w
      ((etaleModuleInverseImage.{0, 0} Λ s).obj N)
    have hEqId : (etaleModuleInverseImage.{0, 0} Λ (𝟙 (Spec (.of A)))).IsEquivalence :=
      Functor.isEquivalence_of_iso (etaleModuleInverseImageIdIso.{0, 0} Λ (Spec (.of A))).symm
    have hEqR : (etaleModuleDirectImage.{0, 0} Λ (𝟙 (Spec (.of A)))).IsEquivalence :=
      (etaleModuleInverseImageAdj.{0, 0} Λ (𝟙 (Spec (.of A)))).isEquivalence_right_of_isEquivalence_left
    have : IsIso ((etaleModuleInverseImageAdj.{0, 0} Λ (𝟙 (Spec (.of A)))).counit) :=
      (etaleModuleInverseImageAdj.{0, 0} Λ (𝟙 (Spec (.of A)))).counit_isIso_of_R_fully_faithful
    have : IsIso ((etaleModuleInverseImageAdj.{0, 0} Λ (𝟙 (Spec (.of A)))).counit.app
        ((etaleModuleInverseImage.{0, 0} Λ (𝟙 _)).obj
          ((etaleModuleInverseImage.{0, 0} Λ s).obj N))) :=
      NatIso.isIso_app_of_isIso _ _
    have h1 : IsIso ((etaleModuleInverseImage.{0, 0} Λ (𝟙 (Spec (.of A)))).map
        ((etaleModuleBaseChange.{0, 0} Λ s (𝟙 _) s (𝟙 _) hsq.w).app
          ((etaleModuleInverseImage.{0, 0} Λ s).obj N)) ≫
        (etaleModuleInverseImageAdj.{0, 0} Λ (𝟙 _)).counit.app _) := by
      have : IsIso ((etaleModuleBaseChange.{0, 0} Λ s (𝟙 _) s (𝟙 _) hsq.w).app
          ((etaleModuleInverseImage.{0, 0} Λ s).obj N)) := NatIso.isIso_app_of_isIso _ _
      infer_instance
    rw [hbc] at h1
    let c₀ := (etaleModuleInverseImageAdj.{0, 0} Λ s).counit.app
      ((etaleModuleInverseImage.{0, 0} Λ s).obj N)
    let D₀ := (etaleModuleDirectImage.{0, 0} Λ s).obj
      ((etaleModuleInverseImage.{0, 0} Λ s).obj N)
    let iso₁ := (etaleModuleInverseImageCompIso.{0, 0} Λ (𝟙 _) s).inv.app D₀
    let iso₂ := (etaleModuleBaseChangeComparison.{0, 0} Λ s (𝟙 _) s (𝟙 _) hsq.w).inv.app D₀
    have h1' : IsIso (iso₁ ≫ iso₂ ≫ (etaleModuleInverseImage.{0, 0} Λ (𝟙 (Spec (.of A)))).map c₀) :=
      h1
    have h1'' : IsIso (iso₂ ≫ (etaleModuleInverseImage.{0, 0} Λ (𝟙 (Spec (.of A)))).map c₀) :=
      IsIso.of_isIso_comp_left iso₁ _
    have h2 : IsIso ((etaleModuleInverseImage.{0, 0} Λ (𝟙 (Spec (.of A)))).map c₀) :=
      IsIso.of_isIso_comp_left iso₂ _
    have hcounit : IsIso c₀ :=
      isIso_of_reflects_iso c₀ (etaleModuleInverseImage.{0, 0} Λ (𝟙 (Spec (.of A))))
    have hcomp : IsIso ((etaleModuleInverseImage.{0, 0} Λ s).map
        ((etaleModuleInverseImageAdj.{0, 0} Λ s).unit.app N) ≫ c₀) := by
      change IsIso ((etaleModuleInverseImage.{0, 0} Λ s).map
        ((etaleModuleInverseImageAdj.{0, 0} Λ s).unit.app N) ≫
        (etaleModuleInverseImageAdj.{0, 0} Λ s).counit.app
          ((etaleModuleInverseImage.{0, 0} Λ s).obj N))
      rw [htri]
      exact IsIso.id _
    exact IsIso.of_isIso_comp_right _ c₀
  have hφ_iso : IsIso φ := by
    refine isIso_of_forall_isIso_etaleModuleInverseImage Λ (fun b : Bool => if b then s₀ else s₁)
      hsurj φ fun b => ?_
    cases b
    · have hz : IsZero ((etaleModuleInverseImage.{0, 0} Λ s₁).obj
          ((etaleModuleDirectImage.{0, 0} Λ s₀).obj
            ((etaleModuleInverseImage.{0, 0} Λ s₀).obj N))) :=
        isZero_etaleModuleInverseImage_directImage_of_disjoint Λ s₀ s₁ hdisj.symm _
      let F := etaleModuleInverseImage.{0, 0} Λ s₁
      have : PreservesFiniteLimits F := etaleModuleInverseImage_preservesFiniteLimits.{0, 0} Λ s₁
      have : PreservesFiniteColimits F := etaleModuleInverseImage_preservesFiniteColimits.{0, 0} Λ s₁
      have : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBinaryProducts F
      have : IsIso (F.map u₁) := hiso_unit s₁
      let eBip := F.mapBiprod
        ((etaleModuleDirectImage.{0, 0} Λ s₀).obj ((etaleModuleInverseImage.{0, 0} Λ s₀).obj N))
        ((etaleModuleDirectImage.{0, 0} Λ s₁).obj ((etaleModuleInverseImage.{0, 0} Λ s₁).obj N))
      let eSnd : F.obj ((etaleModuleDirectImage.{0, 0} Λ s₀).obj
            ((etaleModuleInverseImage.{0, 0} Λ s₀).obj N)) ⊞
          F.obj ((etaleModuleDirectImage.{0, 0} Λ s₁).obj
            ((etaleModuleInverseImage.{0, 0} Λ s₁).obj N)) ≅
          F.obj ((etaleModuleDirectImage.{0, 0} Λ s₁).obj
            ((etaleModuleInverseImage.{0, 0} Λ s₁).obj N)) :=
        { hom := biprod.snd
          inv := biprod.inr
          hom_inv_id := by
            apply biprod.hom_ext
            · exact hz.eq_of_tgt _ _
            · simp
          inv_hom_id := biprod.inr_snd }
      have hcomp : F.map φ ≫ (eBip ≪≫ eSnd).hom = F.map u₁ := by
        have h1 : F.map φ ≫ eBip.hom = biprod.lift (F.map u₀) (F.map u₁) := by
          apply biprod.hom_ext
          · change (F.map (biprod.lift u₀ u₁) ≫ biprod.lift (F.map biprod.fst) (F.map biprod.snd)) ≫
              biprod.fst = biprod.lift (F.map u₀) (F.map u₁) ≫ biprod.fst
            rw [Category.assoc, biprod.lift_fst, biprod.lift_fst, ← F.map_comp, biprod.lift_fst]
          · change (F.map (biprod.lift u₀ u₁) ≫ biprod.lift (F.map biprod.fst) (F.map biprod.snd)) ≫
              biprod.snd = biprod.lift (F.map u₀) (F.map u₁) ≫ biprod.snd
            rw [Category.assoc, biprod.lift_snd, biprod.lift_snd, ← F.map_comp, biprod.lift_snd]
        rw [Iso.trans_hom, ← Category.assoc, h1]
        exact biprod.lift_snd _ _
      have : IsIso (F.map φ ≫ (eBip ≪≫ eSnd).hom) := by
        rw [hcomp]
        infer_instance
      exact IsIso.of_isIso_comp_right (F.map φ) (eBip ≪≫ eSnd).hom
    · have hz : IsZero ((etaleModuleInverseImage.{0, 0} Λ s₀).obj
          ((etaleModuleDirectImage.{0, 0} Λ s₁).obj
            ((etaleModuleInverseImage.{0, 0} Λ s₁).obj N))) :=
        isZero_etaleModuleInverseImage_directImage_of_disjoint Λ s₁ s₀ hdisj _
      let F := etaleModuleInverseImage.{0, 0} Λ s₀
      have : PreservesFiniteLimits F := etaleModuleInverseImage_preservesFiniteLimits.{0, 0} Λ s₀
      have : PreservesFiniteColimits F := etaleModuleInverseImage_preservesFiniteColimits.{0, 0} Λ s₀
      have : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBinaryProducts F
      have : IsIso (F.map u₀) := hiso_unit s₀
      let eBip := F.mapBiprod
        ((etaleModuleDirectImage.{0, 0} Λ s₀).obj ((etaleModuleInverseImage.{0, 0} Λ s₀).obj N))
        ((etaleModuleDirectImage.{0, 0} Λ s₁).obj ((etaleModuleInverseImage.{0, 0} Λ s₁).obj N))
      let eFst : F.obj ((etaleModuleDirectImage.{0, 0} Λ s₀).obj
            ((etaleModuleInverseImage.{0, 0} Λ s₀).obj N)) ⊞
          F.obj ((etaleModuleDirectImage.{0, 0} Λ s₁).obj
            ((etaleModuleInverseImage.{0, 0} Λ s₁).obj N)) ≅
          F.obj ((etaleModuleDirectImage.{0, 0} Λ s₀).obj
            ((etaleModuleInverseImage.{0, 0} Λ s₀).obj N)) :=
        { hom := biprod.fst
          inv := biprod.inl
          hom_inv_id := by
            apply biprod.hom_ext
            · simp
            · exact hz.eq_of_tgt _ _
          inv_hom_id := biprod.inl_fst }
      have hcomp : F.map φ ≫ (eBip ≪≫ eFst).hom = F.map u₀ := by
        have h1 : F.map φ ≫ eBip.hom = biprod.lift (F.map u₀) (F.map u₁) := by
          apply biprod.hom_ext
          · change (F.map (biprod.lift u₀ u₁) ≫ biprod.lift (F.map biprod.fst) (F.map biprod.snd)) ≫
              biprod.fst = biprod.lift (F.map u₀) (F.map u₁) ≫ biprod.fst
            rw [Category.assoc, biprod.lift_fst, biprod.lift_fst, ← F.map_comp, biprod.lift_fst]
          · change (F.map (biprod.lift u₀ u₁) ≫ biprod.lift (F.map biprod.fst) (F.map biprod.snd)) ≫
              biprod.snd = biprod.lift (F.map u₀) (F.map u₁) ≫ biprod.snd
            rw [Category.assoc, biprod.lift_snd, biprod.lift_snd, ← F.map_comp, biprod.lift_snd]
        rw [Iso.trans_hom, ← Category.assoc, h1]
        exact biprod.lift_fst _ _
      have : IsIso (F.map φ ≫ (eBip ≪≫ eFst).hom) := by
        rw [hcomp]
        infer_instance
      exact IsIso.of_isIso_comp_right (F.map φ) (eBip ≪≫ eFst).hom
  exact asIso φ

/-- For the trivial degree-2 cover `f : Spec (A × A) ⟶ Spec A` and any sheaf `M` on `Spec A`,
`cokernel (unit_f.app M) ≅ M`. -/
private theorem nonempty_cokernel_unit_prodDiag_iso (Λ : Type) [Ring Λ] (A : Type) [CommRing A]
    (M : EtaleModules.{0, 0} Λ (Spec (.of A))) :
    let f : Spec (.of (A × A)) ⟶ Spec (.of A) :=
      Spec.map (CommRingCat.ofHom (RingHom.prod (RingHom.id A) (RingHom.id A)))
    Nonempty (Limits.cokernel ((etaleModuleInverseImageAdj.{0, 0} Λ f).unit.app M) ≅ M) := by
  let f : Spec (.of (A × A)) ⟶ Spec (.of A) :=
    Spec.map (CommRingCat.ofHom (RingHom.prod (RingHom.id A) (RingHom.id A)))
  let s₀ : Spec (.of A) ⟶ Spec (.of (A × A)) := Spec.map (CommRingCat.ofHom (RingHom.fst A A))
  let s₁ : Spec (.of A) ⟶ Spec (.of (A × A)) := Spec.map (CommRingCat.ofHom (RingHom.snd A A))
  have hs₀f : s₀ ≫ f = 𝟙 (Spec (.of A)) := by
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
  have hs₁f : s₁ ≫ f = 𝟙 (Spec (.of A)) := by
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
  let adjf := etaleModuleInverseImageAdj.{0, 0} Λ f
  let Ff := etaleModuleDirectImage.{0, 0} Λ f
  have : Ff.IsRightAdjoint := adjf.isRightAdjoint
  have : PreservesBinaryBiproducts Ff := preservesBinaryBiproducts_of_preservesBinaryProducts Ff
  let N := (etaleModuleInverseImage.{0, 0} Λ f).obj M
  have hiso_comp_unit : ∀ (s : Spec (.of A) ⟶ Spec (.of (A × A))) (hs : s ≫ f = 𝟙 (Spec (.of A))),
      IsIso (adjf.unit.app M ≫ Ff.map ((etaleModuleInverseImageAdj.{0, 0} Λ s).unit.app N)) := by
    intro s hs
    let adjc := adjf.comp (etaleModuleInverseImageAdj.{0, 0} Λ s)
    have hL : (etaleModuleInverseImage.{0, 0} Λ f ⋙
        etaleModuleInverseImage.{0, 0} Λ s).IsEquivalence :=
      Functor.isEquivalence_of_iso
        (((etaleModuleInverseImageCompIso.{0, 0} Λ s f).symm ≪≫
          eqToIso (congrArg (fun m => etaleModuleInverseImage.{0, 0} Λ m) hs) ≪≫
          etaleModuleInverseImageIdIso.{0, 0} Λ (Spec (.of A))).symm)
    have : IsIso adjc.unit := adjc.unit_isIso_of_L_fully_faithful
    exact NatIso.isIso_app_of_isIso adjc.unit M
  let eSplit : Ff.obj N ≅
      Ff.obj ((etaleModuleDirectImage.{0, 0} Λ s₀).obj ((etaleModuleInverseImage.{0, 0} Λ s₀).obj N)) ⊞
      Ff.obj ((etaleModuleDirectImage.{0, 0} Λ s₁).obj ((etaleModuleInverseImage.{0, 0} Λ s₁).obj N)) :=
    Ff.mapIso (splitProdSheafIso Λ A N) ≪≫ Ff.mapBiprod _ _
  have hfst_eq : eSplit.hom ≫ biprod.fst =
      Ff.map ((etaleModuleInverseImageAdj.{0, 0} Λ s₀).unit.app N) := by
    change (Ff.map (splitProdSheafIso Λ A N).hom ≫
      biprod.lift (Ff.map biprod.fst) (Ff.map biprod.snd)) ≫ biprod.fst = _
    rw [Category.assoc, biprod.lift_fst, ← Ff.map_comp]
    simp [splitProdSheafIso]
    rfl
  have hsnd_eq : eSplit.hom ≫ biprod.snd =
      Ff.map ((etaleModuleInverseImageAdj.{0, 0} Λ s₁).unit.app N) := by
    change (Ff.map (splitProdSheafIso Λ A N).hom ≫
      biprod.lift (Ff.map biprod.fst) (Ff.map biprod.snd)) ≫ biprod.snd = _
    rw [Category.assoc, biprod.lift_snd, ← Ff.map_comp]
    simp [splitProdSheafIso]
    rfl
  have hα : IsIso (adjf.unit.app M ≫ eSplit.hom ≫ biprod.fst) := by
    rw [hfst_eq]
    exact hiso_comp_unit s₀ hs₀f
  have hβ : IsIso (adjf.unit.app M ≫ eSplit.hom ≫ biprod.snd) := by
    rw [hsnd_eq]
    exact hiso_comp_unit s₁ hs₁f
  let α : M ≅ Ff.obj ((etaleModuleDirectImage.{0, 0} Λ s₀).obj ((etaleModuleInverseImage.{0, 0} Λ s₀).obj N)) :=
    asIso (adjf.unit.app M ≫ eSplit.hom ≫ biprod.fst)
  let β : M ≅ Ff.obj ((etaleModuleDirectImage.{0, 0} Λ s₁).obj ((etaleModuleInverseImage.{0, 0} Λ s₁).obj N)) :=
    asIso (adjf.unit.app M ≫ eSplit.hom ≫ biprod.snd)
  let e : Ff.obj N ≅ M ⊞ M := eSplit ≪≫ biprod.mapIso α.symm β.symm
  have hu : adjf.unit.app M ≫ e.hom = biprod.lift (𝟙 M) (𝟙 M) := by
    apply biprod.hom_ext
    · rw [biprod.lift_fst]
      simp only [e, Iso.trans_hom, biprod.mapIso_hom, Category.assoc, biprod.map_fst]
      rw [← Category.assoc (adjf.unit.app M), ← Category.assoc (adjf.unit.app M ≫ eSplit.hom)]
      exact α.hom_inv_id
    · rw [biprod.lift_snd]
      simp only [e, Iso.trans_hom, biprod.mapIso_hom, Category.assoc, biprod.map_snd]
      rw [← Category.assoc (adjf.unit.app M), ← Category.assoc (adjf.unit.app M ≫ eSplit.hom)]
      exact β.hom_inv_id
  have eCok : Limits.cokernel (adjf.unit.app M) ≅ Limits.cokernel (biprod.lift (𝟙 M) (𝟙 M)) :=
    Limits.cokernel.mapIso (adjf.unit.app M) (biprod.lift (𝟙 M) (𝟙 M)) (Iso.refl M) e
      (by simpa using hu)
  let eSplitCok : Limits.cokernel (biprod.lift (𝟙 M) (𝟙 M)) ≅ M :=
    cokernelIsoOfSplit (biprod.lift (𝟙 M) (𝟙 M)) (biprod.desc (-𝟙 M) (𝟙 M))
      biprod.fst biprod.inr
      (by simp)
      (by simp)
      (by apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp)
  exact ⟨eCok ≪≫ eSplitCok⟩

/-- When `g = r^2 - r` splits over `A`, `Ring (ZMod 2) g ≃ₐ[A] A × A`. -/
private def asRingSplitEquiv {A : Type} [CommRing A] [Algebra (ZMod 2) A] (r : A) :
    Stacks.ArtinSchreier.Ring (ZMod 2) (r ^ 2 - r) ≃ₐ[A] A × A := by
  have h2 : (2 : A) = 0 := by
    simpa using Stacks.ArtinSchreier.card_cast_eq_zero (ZMod 2) (A := A)
  have hroot_eval : Polynomial.eval₂ (algebraMap A (A × A)) (r, r + 1)
      (Stacks.ArtinSchreier.poly (ZMod 2) (r ^ 2 - r)) = 0 := by
    change Polynomial.eval₂ (algebraMap A (A × A)) (r, r + 1)
      (Polynomial.X ^ Fintype.card (ZMod 2) - (Polynomial.X + Polynomial.C (r ^ 2 - r))) = 0
    rw [ZMod.card 2, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_add,
      Polynomial.eval₂_X, Polynomial.eval₂_C]
    ext
    · change r ^ 2 - (r + (r ^ 2 - r)) = 0; ring
    · change (r + 1) ^ 2 - (r + 1 + (r ^ 2 - r)) = 0
      calc (r + 1) ^ 2 - (r + 1 + (r ^ 2 - r)) = (2 : A) * r := by ring
        _ = 0 := by rw [h2, zero_mul]
  let toFun : Stacks.ArtinSchreier.Ring (ZMod 2) (r ^ 2 - r) →ₐ[A] A × A :=
    AdjoinRoot.liftAlgHom (Stacks.ArtinSchreier.poly (ZMod 2) (r ^ 2 - r))
      (Algebra.ofId A (A × A)) (r, r + 1) hroot_eval
  let t : Stacks.ArtinSchreier.Ring (ZMod 2) (r ^ 2 - r) :=
    AdjoinRoot.root (Stacks.ArtinSchreier.poly (ZMod 2) (r ^ 2 - r))
  have ht2 : t ^ 2 = t + algebraMap A _ (r ^ 2 - r) := by
    have hpow := Stacks.ArtinSchreier.root_pow_card (ZMod 2) (r ^ 2 - r)
    rw [ZMod.card 2] at hpow
    exact hpow
  let e₁ : Stacks.ArtinSchreier.Ring (ZMod 2) (r ^ 2 - r) := t - algebraMap A _ r
  let e₀ : Stacks.ArtinSchreier.Ring (ZMod 2) (r ^ 2 - r) := 1 - e₁
  have h2' : (2 : Stacks.ArtinSchreier.Ring (ZMod 2) (r ^ 2 - r)) = 0 := by
    have hmap : algebraMap A (Stacks.ArtinSchreier.Ring (ZMod 2) (r ^ 2 - r)) 2 = 0 := by
      rw [h2, map_zero]
    simpa only [map_ofNat] using hmap
  have he₁_sq : e₁ ^ 2 = e₁ := by
    calc e₁ ^ 2 = t ^ 2 - 2 * t * algebraMap A _ r + (algebraMap A _ r) ^ 2 := by
          simp only [e₁]; ring
      _ = (t + algebraMap A _ (r ^ 2 - r)) - 0 * t * algebraMap A _ r + algebraMap A _ (r ^ 2) := by
          rw [ht2, h2', ← map_pow]
      _ = t + (algebraMap A _ (r ^ 2) - algebraMap A _ r) + algebraMap A _ (r ^ 2) := by
          rw [map_sub]; ring
      _ = e₁ + 2 * algebraMap A _ (r ^ 2) := by simp only [e₁]; ring
      _ = e₁ := by rw [h2', zero_mul, add_zero]
  have he₀_sq : e₀ ^ 2 = e₀ := by
    calc e₀ ^ 2 = 1 - 2 * e₁ + e₁ ^ 2 := by simp only [e₀]; ring
      _ = 1 - 2 * e₁ + e₁ := by rw [he₁_sq]
      _ = 1 - e₁ := by ring
  have he₀e₁ : e₀ * e₁ = 0 := by
    calc e₀ * e₁ = e₁ - e₁ ^ 2 := by simp only [e₀]; ring
      _ = 0 := by rw [he₁_sq, sub_self]
  let invFun : A × A →ₐ[A] Stacks.ArtinSchreier.Ring (ZMod 2) (r ^ 2 - r) :=
    { toFun := fun p => algebraMap A _ p.1 * e₀ + algebraMap A _ p.2 * e₁
      map_one' := by simp [e₀]
      map_mul' := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ => by
        simp only [Prod.mk_mul_mk, map_mul]
        calc algebraMap A _ a₁ * algebraMap A _ a₂ * e₀ +
              algebraMap A _ b₁ * algebraMap A _ b₂ * e₁
            = algebraMap A _ a₁ * algebraMap A _ a₂ * e₀ ^ 2 +
              (algebraMap A _ a₁ * algebraMap A _ b₂ + algebraMap A _ b₁ * algebraMap A _ a₂) *
                (e₀ * e₁) +
              algebraMap A _ b₁ * algebraMap A _ b₂ * e₁ ^ 2 := by
              rw [he₀_sq, he₁_sq, he₀e₁, mul_zero, add_zero]
          _ = (algebraMap A _ a₁ * e₀ + algebraMap A _ b₁ * e₁) *
              (algebraMap A _ a₂ * e₀ + algebraMap A _ b₂ * e₁) := by ring
      map_zero' := by simp
      map_add' := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ => by simp only [Prod.mk_add_mk, map_add]; ring
      commutes' := fun a => by
        change algebraMap A _ a * e₀ + algebraMap A _ a * e₁ = algebraMap A _ a
        simp only [e₀]; ring }
  have hto_t : toFun t = (r, r + 1) := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hto_of : ∀ a : A, toFun (algebraMap A _ a) = (a, a) := fun a => toFun.commutes a
  refine AlgEquiv.ofAlgHom toFun invFun ?_ ?_
  · ext ⟨a, b⟩
    · change (toFun (algebraMap A _ a * e₀ + algebraMap A _ b * e₁)).1 = a
      simp only [map_add, map_mul, Prod.fst_add, Prod.fst_mul, hto_of, e₀, e₁, map_sub, map_one,
        Prod.fst_sub, Prod.fst_one, hto_t]
      ring
    · change (toFun (algebraMap A _ a * e₀ + algebraMap A _ b * e₁)).2 = b
      simp only [map_add, map_mul, Prod.snd_add, Prod.snd_mul, hto_of, e₀, e₁, map_sub, map_one,
        Prod.snd_sub, Prod.snd_one, hto_t]
      ring
  · refine AdjoinRoot.algHom_ext ?_
    change invFun (toFun t) = t
    rw [hto_t]
    change algebraMap A _ r * e₀ + algebraMap A _ (r + 1) * e₁ = t
    rw [map_add, map_one]
    simp only [e₀, e₁]
    ring

private lemma asRingSplitEquiv_root {A : Type} [CommRing A] [Algebra (ZMod 2) A] (r : A) :
    asRingSplitEquiv r (AdjoinRoot.root (Stacks.ArtinSchreier.poly (ZMod 2) (r ^ 2 - r))) =
      (r, r + 1) := by
  apply (asRingSplitEquiv r).symm.injective
  rw [AlgEquiv.symm_apply_apply]
  let R := Stacks.ArtinSchreier.Ring (ZMod 2) (r ^ 2 - r)
  let t : R := AdjoinRoot.root (Stacks.ArtinSchreier.poly (ZMod 2) (r ^ 2 - r))
  change t = algebraMap A R r * (1 - (t - algebraMap A R r)) +
    algebraMap A R (r + 1) * (t - algebraMap A R r)
  rw [map_add, map_one]
  ring

/-- **Trivialization of split Artin–Schreier sheaves**: whenever `g = r^2 - r` in `A`,
`asSheafModN N g ≅ constSheafModN N (Spec A)`. -/
theorem nonempty_asSheafModN_iso_const_of_exists_root (N : ℕ) {A : Type} [CommRing A]
    [Algebra (ZMod 2) A] (g : A) (hr : ∃ r : A, r ^ 2 - r = g) :
    Nonempty (asSheafModN N g ≅ constSheafModN N (Spec (.of A))) := by
  rcases hr with ⟨r, rfl⟩
  let eRing := asRingSplitEquiv r
  let f : Spec (.of (A × A)) ⟶ Spec (.of A) :=
    Spec.map (CommRingCat.ofHom (RingHom.prod (RingHom.id A) (RingHom.id A)))
  let eSch : Spec (.of (A × A)) ≅ Spec (.of (Stacks.ArtinSchreier.Ring (ZMod 2) (r ^ 2 - r))) :=
    Scheme.Spec.mapIso eRing.toRingEquiv.toCommRingCatIso.op
  have hcomm : eSch.hom ≫ asCoverHom (r ^ 2 - r) = f := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
    exact eRing.commutes a
  let sq : IsPullback f eSch.hom (𝟙 (Spec (.of A))) (asCoverHom (r ^ 2 - r)) :=
    IsPullback.of_vert_isIso ⟨by simpa using hcomm.symm⟩
  have : IsIntegralHom (asCoverHom (r ^ 2 - r)) :=
    ((IsFinite.iff_isIntegralHom_and_locallyOfFiniteType (asCoverHom (r ^ 2 - r))).1
      inferInstance).1
  obtain ⟨e1⟩ := nonempty_inverseImage_cokernel_unit_iso (ZMod N) (asCoverHom (r ^ 2 - r))
    (𝟙 (Spec (.of A))) eSch.hom f sq (constSheafModN N (Spec (.of A)))
  obtain ⟨e2⟩ := nonempty_cokernel_unit_prodDiag_iso (ZMod N) A
    ((etaleModuleInverseImage.{0, 0} (ZMod N) (𝟙 (Spec (.of A)))).obj
      (constSheafModN N (Spec (.of A))))
  let eId := (etaleModuleInverseImageIdIso.{0, 0} (ZMod N) (Spec (.of A))).app
  exact ⟨(eId (asSheafModN N (r ^ 2 - r))).symm ≪≫ e1 ≪≫ e2 ≪≫ eId (constSheafModN N (Spec (.of A)))⟩

/-- Pulling back `asSheafModN N g` along its own finite étale cover `asCoverHom g` trivializes it
to the constant sheaf `constSheafModN N`. -/
theorem nonempty_inverseImage_asCoverHom_asSheafModN_iso (N : ℕ) {A : Type} [CommRing A]
    [Algebra (ZMod 2) A] (g : A) :
    Nonempty ((etaleModuleInverseImage.{0, 0} (ZMod N) (asCoverHom g)).obj (asSheafModN N g) ≅
      constSheafModN N (Spec (.of (Stacks.ArtinSchreier.Ring (ZMod 2) g)))) := by
  obtain ⟨e1⟩ := nonempty_inverseImage_asSheafModN_iso N
    (algebraMap A (Stacks.ArtinSchreier.Ring (ZMod 2) g)) g _ rfl
  have hr : ∃ r : Stacks.ArtinSchreier.Ring (ZMod 2) g,
      r ^ 2 - r = algebraMap A (Stacks.ArtinSchreier.Ring (ZMod 2) g) g := by
    refine ⟨AdjoinRoot.root (Stacks.ArtinSchreier.poly (ZMod 2) g), ?_⟩
    have hpow := Stacks.ArtinSchreier.root_pow_card (ZMod 2) g
    rw [ZMod.card 2] at hpow
    rw [hpow, add_sub_cancel_left]
  obtain ⟨e2⟩ := nonempty_asSheafModN_iso_const_of_exists_root N _ hr
  exact ⟨e1 ≪≫ e2⟩

/-- `asCoverHom g : Spec (Ring (ZMod 2) g) ⟶ Spec A` is surjective (the Artin–Schreier polynomial
`T^2 - T - g` is monic of degree `2 ≥ 1`, hence integral and injective on `A`). -/
lemma surjective_asCoverHom {A : Type} [CommRing A] [Algebra (ZMod 2) A] (g : A) :
    Function.Surjective (asCoverHom g).base := by
  rcases subsingleton_or_nontrivial A with hsub | _
  · intro 𝔭
    exfalso
    exact 𝔭.isPrime.ne_top (Subsingleton.elim _ _)
  have hdeg : (Stacks.ArtinSchreier.poly (ZMod 2) g).natDegree = 2 := by
    change (Polynomial.X ^ Fintype.card (ZMod 2) - (Polynomial.X + Polynomial.C g)).natDegree = 2
    rw [ZMod.card 2, Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow 2
    · rw [Polynomial.natDegree_X_pow 2]
      calc (Polynomial.X + Polynomial.C g : Polynomial A).natDegree
          ≤ max (Polynomial.X : Polynomial A).natDegree (Polynomial.C g).natDegree :=
            Polynomial.natDegree_add_le _ _
        _ ≤ max 1 0 := max_le Polynomial.natDegree_X_le (by simp)
        _ < 2 := by decide
  have hinj : Function.Injective (algebraMap A (Stacks.ArtinSchreier.Ring (ZMod 2) g)) := by
    let hpb := AdjoinRoot.powerBasis' (Stacks.ArtinSchreier.monic_poly (ZMod 2) g)
    have hdim : 0 < hpb.dim := by
      change 0 < (Stacks.ArtinSchreier.poly (ZMod 2) g).natDegree
      omega
    intro a₁ a₂ h
    have h0 : algebraMap A (Stacks.ArtinSchreier.Ring (ZMod 2) g) (a₁ - a₂) = 0 := by
      rw [map_sub, h, sub_self]
    have hrepr := congrArg (fun x => hpb.basis.repr x ⟨0, hdim⟩) h0
    have h1 : hpb.basis ⟨0, hdim⟩ = 1 := by
      rw [hpb.basis_eq_pow]
      exact pow_zero _
    have hsmul : algebraMap A (Stacks.ArtinSchreier.Ring (ZMod 2) g) (a₁ - a₂) =
        (a₁ - a₂) • hpb.basis ⟨0, hdim⟩ := by
      rw [h1, Algebra.smul_def, mul_one]
    rw [hsmul, map_smul, Finsupp.smul_apply, smul_eq_mul, hpb.basis.repr_self,
      Finsupp.single_eq_same, mul_one, map_zero, Finsupp.zero_apply] at hrepr
    exact sub_eq_zero.mp hrepr
  have hint : Algebra.IsIntegral A (Stacks.ArtinSchreier.Ring (ZMod 2) g) :=
    Algebra.IsIntegral.of_finite A _
  intro 𝔭
  have h𝔭 : (𝔭 : PrimeSpectrum A).asIdeal.IsPrime := (𝔭 : PrimeSpectrum A).isPrime
  have hbot : (⊥ : Ideal (Stacks.ArtinSchreier.Ring (ZMod 2) g)).IsPrime ∨ True := Or.inr trivial
  have hle : Ideal.comap (algebraMap A (Stacks.ArtinSchreier.Ring (ZMod 2) g)) ⊥ ≤
      (𝔭 : PrimeSpectrum A).asIdeal := by
    rw [Ideal.comap_bot_of_injective _ hinj]
    exact bot_le
  obtain ⟨𝔮, _, h𝔮_prime, h𝔮_over⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral (R := A)
      (S := Stacks.ArtinSchreier.Ring (ZMod 2) g) (𝔭 : PrimeSpectrum A).asIdeal ⊥ hle
  exact ⟨⟨𝔮, h𝔮_prime⟩, PrimeSpectrum.ext h𝔮_over⟩

/-- **`asSheafModN N g` is locally constant with value `ULift (ZMod N)`** (hence locally free of
rank 1 and finite-type locally constant). -/
theorem isLocallyConstantWith_asSheafModN (N : ℕ) {A : Type} [CommRing A] [Algebra (ZMod 2) A]
    (g : A) (P : ModuleCat.{1} (ZMod N) → Prop)
    (hP : P (ModuleCat.of (ZMod N) (ULift.{1} (ZMod N)))) :
    Stacks.ConstantSheaf.IsLocallyConstantWith (ZMod N) (Spec (.of A)).smallEtaleTopology P
      (asSheafModN N g) := by
  refine isLocallyConstantWith_of_etale_cover (ZMod N) P
    (ι := PUnit) (O := fun _ => Spec (.of (Stacks.ArtinSchreier.Ring (ZMod 2) g)))
    (fun _ => asCoverHom g)
    (fun x => ⟨PUnit.unit, surjective_asCoverHom g x⟩) (asSheafModN N g) fun _ V => ?_
  obtain ⟨eTriv⟩ := nonempty_inverseImage_asCoverHom_asSheafModN_iso N g
  refine ⟨PUnit, fun _ => V, fun _ => 𝟙 V, ?_, fun _ => ?_⟩
  · rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
    exact Set.eq_univ_of_forall fun v => Set.mem_iUnion.2 ⟨PUnit.unit, v, rfl⟩
  · refine ⟨ModuleCat.of (ZMod N) (ULift.{1} (ZMod N)), hP, ⟨?_⟩⟩
    exact overPullbackIsoConstantOfEtaleModuleInverseImage (ZMod N) V _ _
      ((etaleModuleInverseImage.{0, 0} (ZMod N) V.hom).mapIso eTriv ≪≫
        (etaleModuleInverseImageConstantIso.{0, 0} (ZMod N) V.hom).app _)

/-- `asSheafModN 3 g` is finite-type locally constant. -/
theorem isFiniteTypeLocallyConstant_asSheafModN3 {A : Type} [CommRing A] [Algebra (ZMod 2) A]
    (g : A) :
    Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (ZMod 3) (Spec (.of A)).smallEtaleTopology
      (asSheafModN 3 g) := by
  refine isLocallyConstantWith_asSheafModN 3 g (ModuleCat.isFG (ZMod 3)) ?_
  rw [ModuleCat.isFG_iff]
  exact Module.Finite.equiv (ULift.moduleEquiv (R := ZMod 3) (M := ZMod 3)).symm

/-- `asSheafModN 3 g` is locally constant with finite free values (rank 1 over `ZMod 3`). -/
theorem isLocallyFreeFinite_asSheafModN3 {A : Type} [CommRing A] [Algebra (ZMod 2) A] (g : A) :
    Stacks.ConstantSheaf.IsLocallyConstantWith (ZMod 3) (Spec (.of A)).smallEtaleTopology
      (fun E => Module.Free (ZMod 3) E ∧ Module.Finite (ZMod 3) E) (asSheafModN 3 g) := by
  refine isLocallyConstantWith_asSheafModN 3 g _ ⟨?_, ?_⟩
  · exact Module.Free.of_equiv (ULift.moduleEquiv (R := ZMod 3) (M := ZMod 3)).symm
  · exact Module.Finite.equiv (ULift.moduleEquiv (R := ZMod 3) (M := ZMod 3)).symm

end ArtinSchreierSheafStructure

/-! ### Unconditional Lower-Degree & Upper-Degree Vanishing (`i < D` and `i > 2D`) -/

section LowerUpperVanishing

private lemma topologicalKrullDim_eq_ringKrullDim_of_isAffine' (X : Scheme.{0}) [IsAffine X] :
    topologicalKrullDim X = ringKrullDim Γ(X, ⊤) := by
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  exact IsHomeomorph.topologicalKrullDim_eq _ X.isoSpec.hom.homeomorph.isHomeomorph

private lemma topologicalKrullDim_le_of_isFinite' {X Y : Scheme.{0}} [IsAffine X] [IsAffine Y]
    (f : X ⟶ Y) [IsFinite f] : topologicalKrullDim X ≤ topologicalKrullDim Y := by
  have hf : f.appTop.hom.Finite := f.finite_app ⊤ (isAffineOpen_top Y)
  let _ : Algebra Γ(Y, ⊤) Γ(X, ⊤) := f.appTop.hom.toAlgebra
  have : Algebra.IsIntegral Γ(Y, ⊤) Γ(X, ⊤) := ⟨fun x => hf.to_isIntegral x⟩
  rw [topologicalKrullDim_eq_ringKrullDim_of_isAffine',
    topologicalKrullDim_eq_ringKrullDim_of_isAffine']
  exact Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap Γ(Y, ⊤) Γ(X, ⊤)))
    fun _ _ h => Ideal.IsIntegral.under_lt_under h

/-- **Artin vanishing for `Ext^q(L, M)` on a connected affine scheme of dimension `≤ D` over an
algebraically closed field**: for `L` finite-type locally constant of `ZMod 3`-modules and `q > D`,
`Ext^q(L, M) = 0`. -/
private theorem subsingleton_ext_of_gt_affine_connected
    {K : Type} [Field K] [IsAlgClosed K] {W : Scheme.{0}} [IsAffine W] [ConnectedSpace W]
    (f : W ⟶ Spec (.of K)) [LocallyOfFiniteType f] (D : ℕ) (hdim : topologicalKrullDim W ≤ D)
    (L : EtaleModules.{0, 0} (ZMod 3) W)
    (hL : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (ZMod 3) W.smallEtaleTopology L)
    (M : EtaleModules.{0, 0} (ZMod 3) W) (q : ℕ) (hq : D < q) :
    Subsingleton (Ext L M q) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine subsingleton_ext_of_isFiniteTypeLocallyConstant_of_connectedSpace q (fun T π _ _ N => ?_)
    L hL M
  have hT : IsAffine T := isAffine_of_isAffineHom π
  have hdimT : topologicalKrullDim T ≤ D := (topologicalKrullDim_le_of_isFinite' π).trans hdim
  have : LocallyOfFiniteType (π ≫ f) := inferInstance
  have hcd : Scheme.etaleCohomologicalDimension T ≤ D := by
    have h := Scheme.etaleCohomologicalDimension_le_add_of_topologicalKrullDim_le K T (π ≫ f)
      D hdimT
    have h0 : Scheme.etaleCohomologicalDimension (Spec (.of K)) ≤ 0 :=
      Scheme.etaleCohomologicalDimension_spec_le_zero_of_isSepClosed K
    simpa using h.trans (add_le_add_right h0 _)
  have h : Subsingleton (Sheaf.H.{1} ((etaleModuleUnderlyingAbelian T (ZMod 3)).obj N) q) := by
    refine (Scheme.etaleCohomologicalDimension_le_iff T D).1 hcd _ ?_ q (by exact_mod_cast hq)
    intro V x
    refine ⟨⊤, T.smallEtaleTopology.top_mem V, fun W' g _ => ⟨3, by decide, ?_⟩⟩
    let y : N.obj.obj (Opposite.op W') := (N.obj.map g.op).hom x
    change (3 : ℕ) • y = 0
    rw [← Nat.cast_smul_eq_nsmul (ZMod 3), ZMod.natCast_self, zero_smul]
  exact (extForgetSheafHAddEquiv (ZMod 3) T N q).toEquiv.subsingleton

/-- **Poincaré duality vanishing for smooth irreducible schemes**: if `Ext^{2e - j}_W(L, ℤ/3) = 0`,
then `H^j_c(W, L) = 0`. -/
private theorem isZero_Hc_mod3_of_subsingleton_ext {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    {W : Scheme.{0}} (f : W ⟶ Spec (.of K)) (e : ℕ) [SmoothOfRelativeDimension e f]
    [TopologicalSpace.NoetherianSpace W] [IrreducibleSpace W]
    [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
    (jc : CompactificationOf (Over.mk f)) (L : EtaleModules.{0, 0} (ZMod 3) W)
    (hL : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (ZMod 3) W.smallEtaleTopology L)
    (j : ℤ) (hj : j ≤ 2 * e)
    (hExt : ∀ q : ℕ, (q : ℤ) + j = 2 * e →
      Subsingleton (Ext L (ExtensionTorsor.unitSheaf (X := W) 3) q)) :
    IsZero ((compactlySupportedCohomologyGroup.{0, 0} K f jc (ZMod 3) j).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj L)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h3 : IsUnit (3 : K) := isUnit_three_of_char2 K
  by_cases hneg : j < 0
  · exact isZero_compactlySupportedCohomologyGroup_single_of_neg K f jc (ZMod 3) L j hneg
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, j = (i : ℤ) := ⟨j.toNat, by omega⟩
  have : CompactSpace W := inferInstance
  obtain ⟨jc', hdim⟩ := exists_compactification_topologicalKrullDim_le (k := K) e f
  have hK : isTorsionPlus.{0, 0} (ZMod 3) W ((DerivedCategory.Plus.singleFunctor _ 0).obj L) :=
    fun _ => isTorsionEtaleModule_of_natCast_eq_zero (ZMod 3) 3 (by decide) (ZMod.natCast_self 3) _
  let iso := (Functor.isoWhiskerRight (derivedLowerShriekCompactificationIso f jc jc' (ZMod 3))
    (etaleModuleDerivedGlobalSections.{0, 0} (ZMod 3) (Spec (.of K)) ⋙
      DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} (ZMod 3)) (i : ℤ))).app
    ⟨_, hK⟩
  refine IsZero.of_iso ?_ iso
  have hcore : PoincareDualityCore 3 K :=
    poincareDualityCore_of_leaves 3 K h3 (properCurveRelativeDualityInput 3 K)
  have hUPD : UnitPoincareDualityUpTo 3 K e :=
    unitPoincareDualityUpTo_of_poincareDualityCoreAt 3 h3 e (fun e' _ => hcore e')
  obtain ⟨⟨φ⟩, -⟩ := topCohomologyPointClass 3 K h3 e W f jc'
  have hdual := lisseDualityOfUnitInput 3 K h3 e hUPD W f jc' hdim φ.toAddMonoidHom
    φ.injective L hL i (2 * e - i) (by omega)
  have : Subsingleton (Ext L (ExtensionTorsor.unitSheaf (X := W) 3) (2 * e - i)) :=
    hExt (2 * e - i) (by omega)
  have : Subsingleton (Ext ((etaleModuleExtensionByZero.{0, 0} (ZMod 3) jc'.immersion).obj L)
      ((etaleModuleExtensionByZero.{0, 0} (ZMod 3) jc'.immersion).obj
        (ExtensionTorsor.unitSheaf (X := W) 3)) (2 * e - i)) :=
    (bijective_mapExactFunctor_extensionByZero f jc' 3 _ L (2 * e - i)).surjective.subsingleton
  have : Subsingleton (Ext ((etaleModuleExtensionByZero.{0, 0} (ZMod 3) jc'.immersion).obj L)
      ((etaleModuleExtensionByZero.{0, 0} (ZMod 3) jc'.immersion).obj
        (ExtensionTorsor.unitSheaf (X := W) 3)) (2 * e - i) →+ ZMod 3) := inferInstance
  have hsub : Subsingleton (Ext (ExtensionTorsor.unitSheaf (X := jc'.space) 3)
      ((etaleModuleExtensionByZero.{0, 0} (ZMod 3) jc'.immersion).obj L) i) :=
    hdual.injective.subsingleton
  refine ModuleCat.isZero_iff_subsingleton.2 ?_
  have e1 := compactlySupportedCohomologyGroupSingleIsoExt (ZMod 3) K f jc' L i
  have : Subsingleton ((extFunctorObj (Stacks.Cohomology.GlobalSections.constantModuleSheaf
      (ZMod 3) jc'.space.smallEtaleTopology) i).obj
      ((etaleModuleExtensionByZero.{0, 0} (ZMod 3) jc'.immersion).obj L)) := hsub
  exact e1.addCommGroupIsoToAddEquiv.injective.subsingleton

/-- **Unconditional Lower-Degree Vanishing**: for ANY affine hyperplane arrangement `A` in `𝔸^D_K`
over an algebraically closed field `K` of characteristic `2` with `A.prodPoly ≠ 0`,
`H^i_c(U_A, ℒ_{A.phaseElem}) = 0` for all `i < D`. -/
theorem isZero_asHcMod3_of_lt {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    {D K_hyp : ℕ} (A : AffineHyperplaneArrangement K D K_hyp) (hG : A.prodPoly ≠ 0)
    (i : ℤ) (hi : i < (D : ℤ)) :
    IsZero (asHcMod3 K D A.prodPoly A.phaseElem i) := by
  let _ : Algebra (ZMod 2) A.complementRing := algebraZMod2OfChar2 K A.complementRing
  have : IrreducibleSpace A.complementScheme := A.irreducibleSpace_complementScheme hG
  have : ConnectedSpace A.complementScheme := A.connectedSpace_complementScheme hG
  have : SmoothOfRelativeDimension D A.toSpec := A.smoothOfRelativeDimension_toSpec hG
  refine isZero_Hc_mod3_of_subsingleton_ext A.toSpec D
    (ChowlaDraft.principalOpenCompactification K D A.prodPoly) (asSheafModN 3 A.phaseElem)
    (isFiniteTypeLocallyConstant_asSheafModN3 A.phaseElem) i (by omega) fun q hq => ?_
  exact subsingleton_ext_of_gt_affine_connected A.toSpec D A.topologicalKrullDim_complementScheme_le
    (asSheafModN 3 A.phaseElem) (isFiniteTypeLocallyConstant_asSheafModN3 A.phaseElem) _ q
    (by omega)

/-- **Unconditional Upper-Degree Vanishing**: `H^i_c(U_A, ℒ_{A.phaseElem}) = 0` for all `i > 2D`. -/
theorem isZero_asHcMod3_of_gt_two_mul {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    {D K_hyp : ℕ} (A : AffineHyperplaneArrangement K D K_hyp)
    (i : ℤ) (hi : 2 * (D : ℤ) < i) :
    IsZero (asHcMod3 K D A.prodPoly A.phaseElem i) := by
  let _ : Algebra (ZMod 2) A.complementRing := algebraZMod2OfChar2 K A.complementRing
  have h := isZero_homology_derivedLowerShriek_of_two_mul_lt (ZMod 3) K A.toSpec
    (ChowlaDraft.principalOpenCompactification K D A.prodPoly) D
    A.topologicalKrullDim_complementScheme_le (asSheafModN 3 A.phaseElem) i hi
  have : HasLimitsOfSize.{0, 0} (ModuleCat.{1} (ZMod 3)) := ModuleCat.hasLimitsOfSize.{0, 0, 1}
  have : HasSheafify (Spec (.of K)).smallEtaleTopology (ModuleCat.{1} (ZMod 3)) :=
    hasSheafifyEtale.{0, 0} (Spec (.of K)) (ZMod 3)
  have := isEquivalence_globalSections_of_isSepClosed K (ModuleCat.{1} (ZMod 3))
  let Γ := etaleModuleGlobalSections.{0, 0} (ZMod 3) (Spec (.of K))
  exact (Γ.map_isZero h).of_iso
    ((Stacks.DerivedFunctor.exactRightDerivedPlusHomologyIso Γ i).app _)

end LowerUpperVanishing

/-! ## §1b. Artin–Schreier Tensor Product, Non-Triviality, and Cohomological Invariance -/

section ArtinSchreierTensor

open Stacks.ArtinSchreier

attribute [local instance] Sheaf.monoidalCategory isMonoidal_W_etaleModules

/-- The nontrivial additive character `ψ₂ : ZMod 2 → ZMod 3` sending `0 ↦ 1`, `1 ↦ -1`. -/
private def psiZMod2To3 : AddChar (ZMod 2) (ZMod 3) where
  toFun a := if a = 0 then 1 else -1
  map_zero_eq_one' := rfl
  map_add_eq_mul' a b := by fin_cases a <;> fin_cases b <;> decide

/-- Over any geometric point `x` of `Spec A`, the Artin–Schreier cover `T^2 - T = g` has a
nonempty geometric fibre (since `x.residueField` is algebraically closed). -/
private lemma nonempty_asCover_fiber {A : Type} [CommRing A] [Algebra (ZMod 2) A]
    (x : GeometricPoint (Spec (.of A))) (g : A) :
    Nonempty ((finiteEtaleFiberFunctor x).obj (Stacks.ArtinSchreier.cover (ZMod 2) A g)) := by
  let P : Polynomial x.residueField :=
    (Stacks.ArtinSchreier.poly (ZMod 2) g).map (Spec.preimage x.hom).hom
  have hP_eq : P = Polynomial.X ^ 2 - (Polynomial.X + Polynomial.C ((Spec.preimage x.hom).hom g)) := by
    change Polynomial.map (Spec.preimage x.hom).hom
      (Polynomial.X ^ Fintype.card (ZMod 2) - (Polynomial.X + Polynomial.C g)) = _
    rw [ZMod.card 2, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
  have hP_deg : P.natDegree = 2 := by
    rw [hP_eq, Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · simp
    · calc (Polynomial.X + Polynomial.C ((Spec.preimage x.hom).hom g)).natDegree ≤ max 1 0 :=
            Polynomial.natDegree_add_le _ _ |>.trans (max_le Polynomial.natDegree_X_le (by simp))
        _ < (Polynomial.X ^ 2 : Polynomial x.residueField).natDegree := by simp
  have hP_ne_deg0 : P.degree ≠ 0 := by
    intro h0
    have hnd0 : P.natDegree = 0 := Polynomial.natDegree_eq_of_degree_eq_some h0
    rw [hP_deg] at hnd0
    exact absurd hnd0 (by decide)
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root P hP_ne_deg0
  have hα' : Polynomial.eval₂ (Spec.preimage x.hom).hom α
      (Stacks.ArtinSchreier.poly (ZMod 2) g) = 0 := by
    simpa [P, Polynomial.eval_map] using hα
  let φp : Stacks.ArtinSchreier.Ring (ZMod 2) g →+* x.residueField :=
    AdjoinRoot.lift (Spec.preimage x.hom).hom α hα'
  refine ⟨⟨Spec.map (CommRingCat.ofHom φp), ?_⟩⟩
  change Spec.map (CommRingCat.ofHom φp) ≫ Spec.map (CommRingCat.ofHom (algebraMap A _)) = x.hom
  rw [← Spec.map_comp, ← Spec.map_preimage x.hom]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext fun r => AdjoinRoot.lift_of hα')

/-- Over any connected `Spec A`, the `StacksFrontier` Artin–Schreier level sheaf
`artinSchreierLevelSheaf (ZMod 2) A g (ZMod 3) psiZMod2To3` is isomorphic to `asSheafModN 3 g`. -/
private lemma nonempty_artinSchreierLevelSheaf_iso_asSheafModN3
    (B : BigEtaleSite.{0}) {A : Type} [CommRing A] [Algebra (ZMod 2) A]
    [ConnectedSpace (Spec (.of A))]
    (hX : schemeSizeBelow B.cutoff (Spec (.of A)))
    (g : A) (x : GeometricPoint (Spec (.of A)))
    (p₀ : (finiteEtaleFiberFunctor x).obj (Stacks.ArtinSchreier.cover (ZMod 2) A g)) :
    Nonempty (artinSchreierLevelSheaf (ZMod 2) A g (ZMod 3) psiZMod2To3 B hX x p₀ ≅
      asSheafModN 3 g) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : ∀ (S T : B.Scheme) (f : T ⟶ S),
      ((AlgebraicGeometry.smallEtaleBaseChange B f).sheafPushforwardContinuous
        (ModuleCat.{1} (ZMod 3))
        (SmallEtale.topology B S.1 S.property)
        (SmallEtale.topology B T.1 T.property)).IsRightAdjoint :=
    fun S T f => SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring B (ZMod 3) S T f
  have : ∀ (T : B.Scheme) (V : SmallEtale B T.1 T.property),
      HasWeakSheafify ((SmallEtale.topology B T.1 T.property).over V) (ModuleCat.{1} (ZMod 3)) :=
    fun T V => SmallEtale.hasWeakSheafify_over_moduleCat_ring B (ZMod 3) T V
  let eMod : characterContinuousModule (ZMod 3)
        (artinSchreierCharacter (ZMod 2) A g psiZMod2To3 x p₀)
        (isOpen_ker_artinSchreierCharacter (ZMod 2) A g (ZMod 3) psiZMod2To3 x p₀) ≅
      levelModule (asCharZ3 g x p₀) (continuous_asCharZ3 g x p₀) 1 := by
    let eLin : ULift.{1} (ZMod 3) ≃ₗ[ZMod 3] ULift.{1} (Fin 1 → ZMod 3) :=
      { toFun := fun v => ULift.up (fun _ => v.down)
        invFun := fun w => ULift.up (w.down 0)
        left_inv := fun _ => rfl
        right_inv := fun w => ULift.ext (funext fun i => by fin_cases i; rfl)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    refine finiteTypeContinuousModuleIsoOfLinearEquiv (ZMod 3) eLin fun σ v => ?_
    apply ULift.ext; funext i; fin_cases i
    change ((artinSchreierCharacter (ZMod 2) A g psiZMod2To3 x p₀ σ : ZMod 3) * v.down) =
      (Matrix.mulVec ((asCharZ3 g x p₀ σ).val.map (PadicInt.toZModPow 1)) (fun _ => v.down)) 0
    simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton, Matrix.map_apply, asCharZ3_apply_val]
    congr 1
    change psiZMod2To3 (-Multiplicative.toAdd ((torsorCover (ZMod 2) A g).character x p₀ σ)) =
      PadicInt.toZModPow 1 (psiZMod2 (-Multiplicative.toAdd
        ((torsorCover (ZMod 2) A g).character x p₀ σ)))
    generalize Multiplicative.toAdd ((torsorCover (ZMod 2) A g).character x p₀ σ) = a
    fin_cases a
    · change psiZMod2To3 0 = PadicInt.toZModPow 1 (psiZMod2 0)
      rw [psiZMod2_zero, map_one]; rfl
    · change psiZMod2To3 1 = PadicInt.toZModPow 1 (psiZMod2 1)
      rw [psiZMod2_one, map_neg, RingHom.map_one]; rfl
  by_cases hnt : ∃ σ : EtaleFundamentalGroup (Spec (.of A)) x,
      (Stacks.ArtinSchreier.torsorCover (ZMod 2) A g).character x p₀ σ ≠ 1
  · obtain ⟨e⟩ := nonempty_lisseEtaleSheaf_asCharZ3_iso_asSheafModN_of_nontrivial
      B hX g x p₀ hnt
    exact ⟨(lisseEtaleSheaf B ⟨Spec (.of A), hX⟩ x (ZMod 3)).mapIso eMod ≪≫ e⟩
  · push Not at hnt
    obtain ⟨e⟩ := nonempty_lisseEtaleSheaf_asCharZ3_iso_asSheafModN_of_trivial
      B hX g x p₀ hnt
    exact ⟨(lisseEtaleSheaf B ⟨Spec (.of A), hX⟩ x (ZMod 3)).mapIso eMod ≪≫ e⟩

/-- **Multiplicativity of mod-3 Artin–Schreier sheaves**: on any connected affine scheme
`Spec A` over `ZMod 2`, `ℒ_{g₁ + g₂} ≅ ℒ_{g₁} ⊗ ℒ_{g₂}`. -/
lemma nonempty_asSheafModN3_add_iso_tensor {A : Type} [CommRing A] [Algebra (ZMod 2) A]
    [ConnectedSpace (Spec (.of A))] (g₁ g₂ : A) :
    Nonempty (asSheafModN 3 (g₁ + g₂) ≅ asSheafModN 3 g₁ ⊗ asSheafModN 3 g₂) := by
  let B : BigEtaleSite.{0} := BigEtaleSite.ofSet {Spec (.of A)}
  have hX : schemeSizeBelow B.cutoff (Spec (.of A)) :=
    BigEtaleSite.contains_ofSet _ (Set.mem_singleton _)
  obtain ⟨y0⟩ : Nonempty (Spec (.of A)) := ConnectedSpace.toNonempty
  let x : GeometricPoint (Spec (.of A)) := Stacks.Frobenius.geometricPointAt _ y0
  obtain ⟨p₁⟩ := nonempty_asCover_fiber x g₁
  obtain ⟨p₂⟩ := nonempty_asCover_fiber x g₂
  obtain ⟨p₁₂⟩ := nonempty_asCover_fiber x (g₁ + g₂)
  obtain ⟨e₁⟩ := nonempty_artinSchreierLevelSheaf_iso_asSheafModN3 B hX g₁ x p₁
  obtain ⟨e₂⟩ := nonempty_artinSchreierLevelSheaf_iso_asSheafModN3 B hX g₂ x p₂
  obtain ⟨e₁₂⟩ := nonempty_artinSchreierLevelSheaf_iso_asSheafModN3 B hX (g₁ + g₂) x p₁₂
  let eT := artinSchreierLevelSheafTensorIso (ZMod 2) A g₁ g₂ (ZMod 3) psiZMod2To3 B hX x p₁ p₂ p₁₂
  exact ⟨e₁₂.symm ≪≫ eT.symm ≪≫ tensorIso e₁ e₂⟩

/-- **Self-duality in characteristic 2**: `ℒ_g ⊗ ℒ_g ≅ ℤ/3` on any connected `Spec A`. -/
lemma nonempty_asSheafModN3_tensor_self_iso {A : Type} [CommRing A] [Algebra (ZMod 2) A]
    [ConnectedSpace (Spec (.of A))] (g : A) :
    Nonempty (asSheafModN 3 g ⊗ asSheafModN 3 g ≅ constSheafModN 3 (Spec (.of A))) := by
  obtain ⟨eadd⟩ := nonempty_asSheafModN3_add_iso_tensor g g
  have h2g : g + g = 0 := by
    have h2 : (2 : A) = 0 := by
      simpa [ZMod.card 2] using Stacks.ArtinSchreier.card_cast_eq_zero (k := ZMod 2) (A := A)
    linear_combination g * h2
  obtain ⟨e0⟩ := nonempty_asSheafModN_iso_const_of_exists_root 3 (0 : A) ⟨0, by simp⟩
  exact ⟨eadd.symm ≪≫ eqToIso (by rw [h2g]) ≪≫ e0⟩

/-- **Constant-shift invariance over an algebraically closed char-2 field `K`**:
adding a scalar `algebraMap K A c` leaves `asSheafModN 3 g` unchanged up to isomorphism. -/
lemma nonempty_asSheafModN3_add_const_iso {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    {A : Type} [CommRing A] [Algebra K A] [ConnectedSpace (Spec (.of A))]
    (g : A) (c : K) :
    letI : Algebra (ZMod 2) A := algebraZMod2OfChar2 K A
    Nonempty (asSheafModN 3 (g + algebraMap K A c) ≅ asSheafModN 3 g) := by
  let : Algebra (ZMod 2) A := algebraZMod2OfChar2 K A
  obtain ⟨eadd⟩ := nonempty_asSheafModN3_add_iso_tensor g (algebraMap K A c)
  -- Since `K` is algebraically closed, `X^2 - X - c` has a root `α ∈ K`.
  let P : Polynomial K := Polynomial.X ^ 2 - (Polynomial.X + Polynomial.C c)
  have hP_deg : P.natDegree = 2 := by
    rw [show P = Polynomial.X ^ 2 - (Polynomial.X + Polynomial.C c) from rfl,
      Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · simp
    · calc (Polynomial.X + Polynomial.C c).natDegree ≤ max 1 0 :=
            Polynomial.natDegree_add_le _ _ |>.trans (max_le Polynomial.natDegree_X_le (by simp))
        _ < (Polynomial.X ^ 2 : Polynomial K).natDegree := by simp
  have hP_ne : P.degree ≠ 0 := by
    intro h0
    have hnd0 := Polynomial.natDegree_eq_of_degree_eq_some h0
    rw [hP_deg] at hnd0
    exact absurd hnd0 (by decide)
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root P hP_ne
  have hroot : (algebraMap K A α) ^ 2 - algebraMap K A α = algebraMap K A c := by
    have hα' : α ^ 2 - α = c := by
      have : α ^ 2 - (α + c) = 0 := by simpa [P] using hα
      linear_combination this
    rw [← map_pow, ← map_sub, hα']
  obtain ⟨ec⟩ := nonempty_asSheafModN_iso_const_of_exists_root 3 (algebraMap K A c)
    ⟨algebraMap K A α, hroot⟩
  let eUnit : constSheafModN 3 (Spec (.of A)) ≅ 𝟙_ (EtaleModules.{0, 0} (ZMod 3) (Spec (.of A))) :=
    Iso.refl _
  exact ⟨eadd ≪≫ whiskerLeftIso (asSheafModN 3 g) (ec ≪≫ eUnit) ≪≫ ρ_ (asSheafModN 3 g)⟩

/-- **Connected Artin–Schreier cover has no nonzero map to a finite constant sheaf**:
if `Spec (A[T]/(T^2 - T - g))` is connected, every morphism `ℒ_g ⟶ E̲` vanishes. -/
private lemma eq_zero_hom_asSheafModN3_const_of_connected_cover
    {A : Type} [CommRing A] [Algebra (ZMod 2) A]
    [ConnectedSpace (Spec (.of A))] (g : A)
    [ConnectedSpace (Spec (.of (Stacks.ArtinSchreier.Ring (ZMod 2) g)))]
    (E : ModuleCat.{1} (ZMod 3)) [Finite E]
    (φ : asSheafModN 3 g ⟶ etaleModuleConstantSheaf (ZMod 3) E (Spec (.of A))) :
    φ = 0 := by
  let B : BigEtaleSite.{0} := BigEtaleSite.ofSet {Spec (.of A)}
  have hX : schemeSizeBelow B.cutoff (Spec (.of A)) :=
    BigEtaleSite.contains_ofSet _ (Set.mem_singleton _)
  obtain ⟨y0⟩ : Nonempty (Spec (.of A)) := ConnectedSpace.toNonempty
  let x : GeometricPoint (Spec (.of A)) := Stacks.Frobenius.geometricPointAt _ y0
  obtain ⟨p₀⟩ := nonempty_asCover_fiber x g
  obtain ⟨eL⟩ := nonempty_artinSchreierLevelSheaf_iso_asSheafModN3 B hX g x p₀
  let X : B.Scheme := ⟨Spec (.of A), hX⟩
  let G := EtaleFundamentalGroup X.1 x
  let χ := artinSchreierCharacter (ZMod 2) A g psiZMod2To3 x p₀
  let hχ := isOpen_ker_artinSchreierCharacter (ZMod 2) A g (ZMod 3) psiZMod2To3 x p₀
  let M₁ := characterTwistContinuousModule (ZMod 3) (1 : G →* (ZMod 3)ˣ) (isOpen_ker_one (ZMod 3)) E
  obtain ⟨eE⟩ := nonempty_lisseEtaleSheaf_iso_constantSheaf_of_trivial B X x (ZMod 3) M₁ fun σ => by
    refine End.ext (ModuleCat.hom_ext (LinearMap.ext fun v => ?_))
    change (((1 : G →* (ZMod 3)ˣ) σ : (ZMod 3)ˣ) : ZMod 3) • v = v
    rw [MonoidHom.one_apply, Units.val_one, one_smul]
  have : ConnectedSpace (torsorCover (ZMod 2) A g).cover.left :=
    inferInstanceAs (ConnectedSpace (Spec (.of (Stacks.ArtinSchreier.Ring (ZMod 2) g))))
  have hsurj : Function.Surjective ((torsorCover (ZMod 2) A g).character x p₀) :=
    (torsorCover (ZMod 2) A g).surjective_character x p₀
  obtain ⟨σ, hσ⟩ := hsurj (Multiplicative.ofAdd (1 : ZMod 2))
  have hχσ : (χ σ : ZMod 3) = -1 := by
    change psiZMod2To3 (-Multiplicative.toAdd ((torsorCover (ZMod 2) A g).character x p₀ σ)) = -1
    rw [hσ]; decide
  let hff := lisseEtaleSheafFullyFaithful B X x (ZMod 3)
  have hext : ∀ f₁ f₂ : characterContinuousModule (ZMod 3) χ hχ ⟶ M₁, f₁ = f₂ := by
    have hzero : ∀ f : characterContinuousModule (ZMod 3) χ hχ ⟶ M₁, f.hom.hom.hom.hom.hom = 0 := fun f => by
      ext v
      have hcomm := ConcreteCategory.congr_hom (f.hom.hom.hom.comm σ) v
      change f.hom.hom.hom.hom.hom ((χ σ : ZMod 3) • v) =
        (((1 : G →* (ZMod 3)ˣ) σ : (ZMod 3)ˣ) : ZMod 3) • f.hom.hom.hom.hom.hom v at hcomm
      rw [hχσ, MonoidHom.one_apply, Units.val_one, one_smul, neg_one_smul, map_neg] at hcomm
      have h2 : (2 : ZMod 3) • f.hom.hom.hom.hom.hom v = 0 := by
        rw [two_smul]
        exact eq_neg_iff_add_eq_zero.mp hcomm.symm
      have h1 : (2 : ZMod 3) • ((2 : ZMod 3) • f.hom.hom.hom.hom.hom v) = 0 := by
        rw [h2, smul_zero]
      rw [smul_smul, show (2 : ZMod 3) * 2 = 1 by decide, one_smul] at h1
      exact h1
    intro f₁ f₂
    apply ObjectProperty.hom_ext
    apply InducedCategory.hom_ext
    apply InducedCategory.hom_ext
    apply Action.hom_ext
    apply ModuleCat.hom_ext
    rw [hzero f₁, hzero f₂]
  let eE' : (lisseEtaleSheaf B X x (ZMod 3)).obj M₁ ≅
      etaleModuleConstantSheaf (ZMod 3) E (Spec (.of A)) := eE
  let φ' : (lisseEtaleSheaf B X x (ZMod 3)).obj (characterContinuousModule (ZMod 3) χ hχ) ⟶
      (lisseEtaleSheaf B X x (ZMod 3)).obj M₁ := eL.hom ≫ φ ≫ eE'.inv
  have hmap0 : φ' = 0 := by
    rw [← hff.map_preimage φ', ← hff.map_preimage 0, hext (hff.preimage φ') (hff.preimage 0)]
  have hstep : eL.hom ≫ φ = 0 := by
    rw [← cancel_mono eE'.inv, zero_comp, Category.assoc]
    exact hmap0
  refine (eL.inv_hom_id_assoc φ).symm.trans ?_
  rw [hstep, comp_zero]

/-- **Scheme-isomorphism invariance of compactly supported cohomology**: if `α : Y ⟶ X` is an
isomorphism over `Spec K` (`α ≫ fX = fY`), then `H^i_c(Y, α⁻¹ G) ≅ H^i_c(X, G)` for any
compactifications `jX, jY`. -/
private lemma nonempty_compactlySupportedCohomologyGroup_iso_of_schemeIso
    (K : Type) [Field K] {X Y : Scheme.{0}} (fX : X ⟶ Spec (.of K)) (fY : Y ⟶ Spec (.of K))
    [LocallyOfFiniteType fX] [QuasiCompact fX] [IsSeparated fX]
    [LocallyOfFiniteType fY] [QuasiCompact fY] [IsSeparated fY]
    (jX : CompactificationOf (Over.mk fX)) (jY : CompactificationOf (Over.mk fY))
    (α : Y ⟶ X) [IsIso α] (hα : α ≫ fX = fY)
    (G : EtaleModules.{0, 0} (ZMod 3) X) (i : ℤ) :
    Nonempty ((compactlySupportedCohomologyGroup.{0, 0} K fY jY (ZMod 3) i).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj
          ((etaleModuleInverseImage.{0, 0} (ZMod 3) α).obj G)) ≅
      (compactlySupportedCohomologyGroup.{0, 0} K fX jX (ZMod 3) i).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj G)) := by
  subst hα
  have : IsOpenImmersion α := IsOpenImmersion.of_isIso α
  let jY' : CompactificationOf (Over.mk (α ≫ fX)) := jX.restrictOpen α
  let Sα := (DerivedCategory.Plus.singleFunctor (EtaleModules.{0, 0} (ZMod 3) Y) 0).obj
    ((etaleModuleInverseImage.{0, 0} (ZMod 3) α).obj G)
  let SX := (DerivedCategory.Plus.singleFunctor (EtaleModules.{0, 0} (ZMod 3) X) 0).obj G
  have htor : isTorsionPlus.{0, 0} (ZMod 3) Y Sα := isTorsionPlus_of_finite (ZMod 3) Y Sα
  -- Step 1: Change compactification of `Y` from `jY` to `jX.restrictOpen α`.
  let eComp : (derivedLowerShriek.{0, 0} (α ≫ fX) jY (ZMod 3)).obj Sα ≅
      (derivedLowerShriek.{0, 0} (α ≫ fX) jY' (ZMod 3)).obj Sα :=
    (derivedLowerShriekCompactificationIso (α ≫ fX) jY jY' (ZMod 3)).app ⟨Sα, htor⟩
  -- Step 2: `(α ≫ jX.immersion)_! (α⁻¹ G) ≅ jX.immersion_! (α_! α⁻¹ G) ≅ jX.immersion_! G`.
  let eSh : (etaleModuleExtensionByZero.{0, 0} (ZMod 3) (α ≫ jX.immersion)).obj
        ((etaleModuleInverseImage.{0, 0} (ZMod 3) α).obj G) ≅
      (etaleModuleExtensionByZero.{0, 0} (ZMod 3) jX.immersion).obj G :=
    (etaleModuleExtensionByZeroCompIso.{0, 0} (ZMod 3) α jX.immersion).app _ ≪≫
      (etaleModuleExtensionByZero.{0, 0} (ZMod 3) jX.immersion).mapIso
        ((etaleModuleInverseImageExtensionByZeroIsoOfIsIso (ZMod 3) α).app G)
  let F₁ := etaleModuleExtensionByZero.{0, 0} (ZMod 3) (α ≫ jX.immersion)
  let F₂ := etaleModuleExtensionByZero.{0, 0} (ZMod 3) jX.immersion
  have : F₁.Additive := inferInstance
  have : PreservesFiniteLimits F₁ := inferInstance
  have : PreservesFiniteColimits F₁ := inferInstance
  have : F₂.Additive := inferInstance
  have : PreservesFiniteLimits F₂ := inferInstance
  have : PreservesFiniteColimits F₂ := inferInstance
  let e₁ : DerivedCategory.Plus.ι.obj (F₁.mapDerivedCategoryPlus.obj Sα) ≅
      DerivedCategory.Plus.ι.obj ((DerivedCategory.Plus.singleFunctor _ 0).obj
        (F₁.obj ((etaleModuleInverseImage.{0, 0} (ZMod 3) α).obj G))) :=
    (F₁.mapDerivedCategorySingleFunctor 0).app _
  let e₂ : DerivedCategory.Plus.ι.obj (F₂.mapDerivedCategoryPlus.obj SX) ≅
      DerivedCategory.Plus.ι.obj ((DerivedCategory.Plus.singleFunctor _ 0).obj (F₂.obj G)) :=
    (F₂.mapDerivedCategorySingleFunctor 0).app G
  let eDer1 : (etaleModuleDerivedExtensionByZero.{0, 0} (ZMod 3) jY'.immersion).obj Sα ≅
      (DerivedCategory.Plus.singleFunctor _ 0).obj
        (F₁.obj ((etaleModuleInverseImage.{0, 0} (ZMod 3) α).obj G)) :=
    (F₁.rightDerivedFunctorPlusIsoMapDerivedCategoryPlus).app Sα ≪≫
      DerivedCategory.Plus.ι.preimageIso e₁
  let eDer2 : (etaleModuleDerivedExtensionByZero.{0, 0} (ZMod 3) jX.immersion).obj SX ≅
      (DerivedCategory.Plus.singleFunctor _ 0).obj (F₂.obj G) :=
    (F₂.rightDerivedFunctorPlusIsoMapDerivedCategoryPlus).app SX ≪≫
      DerivedCategory.Plus.ι.preimageIso e₂
  let eDer : (etaleModuleDerivedExtensionByZero.{0, 0} (ZMod 3) jY'.immersion).obj Sα ≅
      (etaleModuleDerivedExtensionByZero.{0, 0} (ZMod 3) jX.immersion).obj SX :=
    eDer1 ≪≫ (DerivedCategory.Plus.singleFunctor _ 0).mapIso eSh ≪≫ eDer2.symm
  let eLow : (derivedLowerShriek.{0, 0} (α ≫ fX) jY' (ZMod 3)).obj Sα ≅
      (derivedLowerShriek.{0, 0} fX jX (ZMod 3)).obj SX :=
    (etaleModuleDerivedDirectImage.{0, 0} (ZMod 3) jX.toBase).mapIso eDer
  exact ⟨(DerivedCategory.Plus.homologyFunctor _ i).mapIso
    ((etaleModuleDerivedGlobalSections.{0, 0} (ZMod 3) (Spec (.of K))).mapIso (eComp ≪≫ eLow))⟩

/-- **Algebra-isomorphism invariance of `asHcMod3`**: a `K`-algebra equivalence
`e : Localization.Away G₁ ≃ₐ[K] Localization.Away G₂` sending `g₁ ↦ g₂` induces an isomorphism
`asHcMod3 K D G₁ g₁ i ≅ asHcMod3 K D G₂ g₂ i`. -/
lemma nonempty_asHcMod3_iso_of_algEquiv {K : Type} [Field K] [CharP K 2] {D₁ D₂ : ℕ}
    {G₁ : MvPolynomial (Fin D₁) K} {G₂ : MvPolynomial (Fin D₂) K}
    (g₁ : Localization.Away G₁) (g₂ : Localization.Away G₂)
    (e : Localization.Away G₁ ≃ₐ[K] Localization.Away G₂) (hg : e g₁ = g₂) (i : ℤ) :
    Nonempty (asHcMod3 K D₁ G₁ g₁ i ≅ asHcMod3 K D₂ G₂ g₂ i) := by
  let : Algebra (ZMod 2) (Localization.Away G₁) := algebraZMod2OfChar2 K _
  let : Algebra (ZMod 2) (Localization.Away G₂) := algebraZMod2OfChar2 K _
  let α : Spec (.of (Localization.Away G₂)) ⟶ Spec (.of (Localization.Away G₁)) :=
    Spec.map e.toRingEquiv.toCommRingCatIso.hom
  have : IsIso α := Functor.map_isIso Scheme.Spec e.toRingEquiv.toCommRingCatIso.hom.op
  have hα : α ≫ ChowlaDraft.specStructureMap K (Localization.Away G₁) =
      ChowlaDraft.specStructureMap K (Localization.Away G₂) := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun c => e.commutes c)
  obtain ⟨eSh'⟩ := nonempty_inverseImage_asSheafModN_iso 3 e.toRingEquiv.toRingHom g₁ g₂ hg
  obtain ⟨eHc⟩ := nonempty_compactlySupportedCohomologyGroup_iso_of_schemeIso K
    (ChowlaDraft.specStructureMap K (Localization.Away G₁))
    (ChowlaDraft.specStructureMap K (Localization.Away G₂))
    (ChowlaDraft.principalOpenCompactification K D₁ G₁)
    (ChowlaDraft.principalOpenCompactification K D₂ G₂)
    α hα (asSheafModN 3 g₁) i
  let eF := (compactlySupportedCohomologyGroup.{0, 0} K
      (ChowlaDraft.specStructureMap K (Localization.Away G₂))
      (ChowlaDraft.principalOpenCompactification K D₂ G₂) (ZMod 3) i).mapIso
    ((DerivedCategory.Plus.singleFunctor _ 0).mapIso eSh')
  exact ⟨eHc.symm ≪≫ eF⟩

/-- **Constant-shift invariance of `asHcMod3`**: adding a scalar `algebraMap K _ c` to `g`
induces an isomorphism on `asHcMod3` over an algebraically closed char-2 field `K`. -/
lemma nonempty_asHcMod3_iso_of_add_const {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    {D : ℕ} {G : MvPolynomial (Fin D) K} (hG : G ≠ 0)
    (g : Localization.Away G) (c : K) (i : ℤ) :
    Nonempty (asHcMod3 K D G (g + algebraMap K (Localization.Away G) c) i ≅
      asHcMod3 K D G g i) := by
  let : Algebra (ZMod 2) (Localization.Away G) := algebraZMod2OfChar2 K _
  have : ConnectedSpace (Spec (.of (Localization.Away G))) :=
    ChowlaDraft.PrincipalOpenRing.connectedSpace hG
  obtain ⟨eSh⟩ := nonempty_asSheafModN3_add_const_iso g c
  exact ⟨(compactlySupportedCohomologyGroup.{0, 0} K
      (ChowlaDraft.specStructureMap K (Localization.Away G))
      (ChowlaDraft.principalOpenCompactification K D G) (ZMod 3) i).mapIso
    ((DerivedCategory.Plus.singleFunctor _ 0).mapIso eSh)⟩

end ArtinSchreierTensor

/-! ## §2. General Affine Position (`IsGAP`), Valuation Contradiction, Curve `H²_c`, and Base Cases -/

section IsGAPAndValuation

open Opposite

attribute [local instance] Sheaf.monoidalCategory isMonoidal_W_etaleModules

open Classical in
/-- **General Affine Position (`IsGAP`)**: at every point `x ∈ k^D`, hyperplanes from at most `D`
distinct clusters pass through `x`. This is the exact condition under which the `D`-dimensional
sharp vanishing Theorem B1 (`H^i_c = 0` for all `i ≠ D`) holds unconditionally. -/
def _root_.New.Cohomology.ClusterArrangement.IsGAP {k : Type*} [Field k] {D K M : ℕ}
    (C : ClusterArrangement k D K M) : Prop :=
  ∀ x : Fin D → k,
    ((Finset.univ.filter (fun j : Fin K => MvPolynomial.eval x (C.linearPoly j) = 0)).image
      C.cluster).card ≤ D

lemma clusterArrangement_prodPoly_ne_zero {k : Type*} [Field k] {D K M : ℕ}
    (C : ClusterArrangement k D K M) : C.prodPoly ≠ 0 :=
  C.toAffineHyperplaneArrangement.prodPoly_ne_zero_of_lin_ne_zero fun j => by
    rw [C.lin_eq_normal j]; exact C.normal_ne_zero (C.cluster j)

lemma affineTransform_isGAP {k : Type*} [Field k] {D K M : ℕ}
    (C : ClusterArrangement k D K M) (T : (Fin D → k) ≃ₗ[k] (Fin D → k)) (s : Fin D → k)
    (hGAP : C.IsGAP) : (C.affineTransform T s).IsGAP := by
  classical
  intro x
  have hsub : (Finset.univ.filter (fun j : Fin K =>
        MvPolynomial.eval x ((C.affineTransform T s).linearPoly j) = 0)).image
        (C.affineTransform T s).cluster ⊆
      (Finset.univ.filter (fun j : Fin K =>
        MvPolynomial.eval (T x + s) (C.linearPoly j) = 0)).image C.cluster := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
    refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩, rfl⟩
    have heval := (Finset.mem_filter.mp hj).2
    rw [AffineHyperplaneArrangement.eval_linearPoly] at heval ⊢
    change (∑ r : Fin D, (∑ i : Fin D, C.lin j i * T (Pi.single r 1) i) * x r) +
        ((∑ i : Fin D, C.lin j i * s i) + C.const j) = 0 at heval
    have hlin : ∑ r : Fin D, (∑ i : Fin D, C.lin j i * T (Pi.single r 1) i) * x r =
        ∑ i : Fin D, C.lin j i * T x i := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hTx : T x i = ∑ r : Fin D, x r * T (Pi.single r 1) i := by
        have hx : x = ∑ r : Fin D, x r • Pi.single r (1 : k) := by
          ext r; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hx]
        simp [map_sum, map_smul, Finset.sum_apply]
      rw [hTx, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hlin] at heval
    simpa [Pi.add_apply, mul_add, Finset.sum_add_distrib, add_assoc] using heval
  exact (Finset.card_le_card hsub).trans (hGAP (T x + s))

/-- **Every generic transverse MDS hyperplane slice satisfies `IsGAP`**: if `D' + 1` distinct
clusters vanished at `y ∈ H`, their normals would span `k^{D'+1}` by `C.IsMDS`, forcing the
transverse vector `w_x` to vanish and contradicting `ℓ_lin · w_x = 1`. -/
lemma isGAP_of_transverse_mds_slice {k : Type*} [Field k] {D' K M : ℕ}
    (C : ClusterArrangement k (D' + 1) K M) (hMDS : C.IsMDS)
    (ℓ_lin : Fin (D' + 1) → k) (ℓ_const : k)
    (ι_H : (Fin D' → k) →ₗ[k] (Fin (D' + 1) → k)) (x₀ : Fin (D' + 1) → k)
    (C_H : ClusterArrangement k D' K M)
    (hι_orth : ∀ y : Fin D' → k, ∑ i : Fin (D' + 1), ℓ_lin i * ι_H y i = 0)
    (hx₀_on : (∑ i : Fin (D' + 1), ℓ_lin i * x₀ i) + ℓ_const = 0)
    (hCH_eq : C_H.toAffineHyperplaneArrangement =
      C.toAffineHyperplaneArrangement.affinePullback ι_H x₀)
    (hCH_cl : C_H.cluster = C.cluster)
    (htrans : ∀ x : Fin (D' + 1) → k, (∑ i : Fin (D' + 1), ℓ_lin i * x i) + ℓ_const = 0 →
      ∃ w_x : Fin (D' + 1) → k,
        (∑ i : Fin (D' + 1), ℓ_lin i * w_x i = 1) ∧
        ∀ j : Fin K, (∑ i : Fin (D' + 1), C.lin j i * x i) + C.const j = 0 →
          ∑ i : Fin (D' + 1), C.lin j i * w_x i = 0) :
    C_H.IsGAP := by
  classical
  intro y
  by_contra hgt
  push Not at hgt
  let x : Fin (D' + 1) → k := ι_H y + x₀
  have hx_on : (∑ i : Fin (D' + 1), ℓ_lin i * x i) + ℓ_const = 0 := by
    simp only [x, Pi.add_apply, mul_add, Finset.sum_add_distrib, hι_orth y, zero_add, hx₀_on]
  obtain ⟨w_x, hw1, hw_orth⟩ := htrans x hx_on
  let S_y := Finset.univ.filter (fun j : Fin K => MvPolynomial.eval y (C_H.linearPoly j) = 0)
  obtain ⟨S', hS'_sub, hS'_card⟩ := Finset.exists_subset_card_eq hgt
  have hS'_orth : ∀ m ∈ S', ∑ i : Fin (D' + 1), C.normal m i * w_x i = 0 := by
    intro m hm
    rcases Finset.mem_image.mp (hS'_sub hm) with ⟨j, hj, hjm⟩
    have hj_eval : MvPolynomial.eval y (C_H.linearPoly j) = 0 := (Finset.mem_filter.mp hj).2
    have hcl_j : C.cluster j = m := by rw [← hCH_cl]; exact hjm
    have hvan : (∑ i : Fin (D' + 1), C.lin j i * x i) + C.const j = 0 := by
      have hj_eq : C_H.linearPoly j =
          (C.toAffineHyperplaneArrangement.affinePullback ι_H x₀).linearPoly j := by
        rw [← hCH_eq]
      rw [hj_eq, AffineHyperplaneArrangement.eval_linearPoly] at hj_eval
      change (∑ r : Fin D', (∑ i : Fin (D' + 1), C.lin j i * ι_H (Pi.single r 1) i) * y r) +
          ((∑ i : Fin (D' + 1), C.lin j i * x₀ i) + C.const j) = 0 at hj_eval
      have hlin : ∑ r : Fin D', (∑ i : Fin (D' + 1), C.lin j i * ι_H (Pi.single r 1) i) * y r =
          ∑ i : Fin (D' + 1), C.lin j i * ι_H y i := by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hy : y = ∑ r : Fin D', y r • Pi.single r (1 : k) := by
          ext r; simp [Finset.sum_apply, Pi.single_apply]
        have hιy : ι_H y i = ∑ r : Fin D', y r * ι_H (Pi.single r 1) i := by
          conv_lhs => rw [hy]
          simp [map_sum, map_smul, Finset.sum_apply]
        rw [hιy, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring
      rw [hlin] at hj_eval
      simpa [x, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_assoc] using hj_eval
    rw [← hcl_j, ← C.lin_eq_normal j]
    exact hw_orth j hvan
  have hli := hMDS S' hS'_card.le
  have hspan : Submodule.span k (Set.range (fun m : S' => C.normal m.1)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, Fintype.card_coe, hS'_card, Module.finrank_fin_fun]
  let f : (Fin (D' + 1) → k) →ₗ[k] k :=
    { toFun := fun v => ∑ i : Fin (D' + 1), v i * w_x i
      map_add' := fun v₁ v₂ => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum] }
  have hker : Submodule.span k (Set.range (fun m : S' => C.normal m.1)) ≤ LinearMap.ker f := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨m, hm⟩, rfl⟩
    exact LinearMap.mem_ker.mpr (hS'_orth m hm)
  rw [hspan] at hker
  have h0 : f ℓ_lin = 0 := LinearMap.mem_ker.mp (hker Submodule.mem_top)
  exact zero_ne_one (h0.symm.trans hw1)

/-- For a linearly independent `(D'+1)`-tuple of normals in `k^{D'+1}`, at most one point
`z ∈ k^{D'+1}` satisfies all `D'+1` affine equations simultaneously. -/
private lemma eq_of_eval_eq_zero_of_linearIndependent {k : Type*} [Field k] {D K : ℕ}
    (A : AffineHyperplaneArrangement k D K) (T : Finset (Fin K)) (hTcard : T.card = D)
    (hTlin : LinearIndependent k (fun j : T => A.lin j.1))
    {x₁ x₂ : Fin D → k}
    (hx₁ : ∀ j ∈ T, MvPolynomial.eval x₁ (A.linearPoly j) = 0)
    (hx₂ : ∀ j ∈ T, MvPolynomial.eval x₂ (A.linearPoly j) = 0) :
    x₁ = x₂ := by
  have hspan : Submodule.span k (Set.range (fun j : T => A.lin j.1)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hTlin, Fintype.card_coe, hTcard, Module.finrank_fin_fun]
  let f : (Fin D → k) →ₗ[k] k :=
    { toFun := fun v => ∑ i : Fin D, v i * (x₁ i - x₂ i)
      map_add' := fun v₁ v₂ => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum] }
  have hker : Submodule.span k (Set.range (fun j : T => A.lin j.1)) ≤ LinearMap.ker f := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨j, hj⟩, rfl⟩
    change ∑ i : Fin D, A.lin j i * (x₁ i - x₂ i) = 0
    have h1 := hx₁ j hj; have h2 := hx₂ j hj
    rw [AffineHyperplaneArrangement.eval_linearPoly] at h1 h2
    have hsub : ((∑ i : Fin D, A.lin j i * x₁ i) + A.const j) -
        ((∑ i : Fin D, A.lin j i * x₂ i) + A.const j) = 0 := by rw [h1, h2, sub_self]
    simpa [mul_sub, Finset.sum_sub_distrib] using hsub
  rw [hspan] at hker
  ext i
  have hi : f (Pi.single i 1) = 0 := LinearMap.mem_ker.mp (hker Submodule.mem_top)
  change ∑ r : Fin D, Pi.single (M := fun _ : Fin D => k) i (1 : k) r * (x₁ r - x₂ r) = 0 at hi
  rw [Finset.sum_eq_single i] at hi
  · exact sub_eq_zero.mp (by simpa using hi)
  · intro r _ hri; simp [Pi.single_eq_of_ne hri]
  · intro hi'; exact absurd (Finset.mem_univ i) hi'

/-- **Generic-fibre `IsGAP` (cofinite version)**: for any MDS cluster arrangement in `𝔸^{D'+1}_K`
and any cluster `m₀`, all fibres `C.clusterFibre hD' hMDS m₀ t₀` outside a finite set `bad : Finset K`
satisfy `IsGAP`. -/
lemma exists_finset_isGAP_clusterFibre {K : Type*} [Field K] {D' K_hyp M : ℕ}
    (C : ClusterArrangement K (D' + 1) K_hyp M) (hD' : 1 ≤ D') (hMDS : C.IsMDS) (m₀ : Fin M) :
    ∃ bad : Finset K, ∀ t₀ : K, t₀ ∉ bad → (C.clusterFibre hD' hMDS m₀ t₀).IsGAP := by
  classical
  let C' := C.alignClusterToZero m₀
  have hMDS' : C'.IsMDS := C.alignClusterToZero_isMDS m₀ hMDS
  let fullSubsets : Finset (Finset (Fin K_hyp)) :=
    Finset.univ.powerset.filter (fun T : Finset (Fin K_hyp) =>
      T.card = D' + 1 ∧ LinearIndependent K (fun j : T => C'.lin j.1))
  let badVal (T : Finset (Fin K_hyp)) : Set K :=
    {t₀ : K | ∃ z : Fin (D' + 1) → K, z 0 = t₀ ∧
      ∀ j ∈ T, MvPolynomial.eval z (C'.linearPoly j) = 0}
  have hsub : ∀ T ∈ fullSubsets, (badVal T).Subsingleton := by
    intro T hT t₁ ⟨z₁, hz₁0, hz₁⟩ t₂ ⟨z₂, hz₂0, hz₂⟩
    obtain ⟨hcard, hlin⟩ := (Finset.mem_filter.mp hT).2
    have hzeq := eq_of_eval_eq_zero_of_linearIndependent C'.toAffineHyperplaneArrangement
      T hcard hlin hz₁ hz₂
    rw [← hz₁0, ← hz₂0, hzeq]
  have hfin : (⋃ T ∈ fullSubsets, badVal T).Finite :=
    fullSubsets.finite_toSet.biUnion fun T hT => (hsub T hT).finite
  refine ⟨hfin.toFinset, fun t₀ ht₀ y => ?_⟩
  by_contra hgt
  push Not at hgt
  let CF := C.clusterFibre hD' hMDS m₀ t₀
  let S_y := Finset.univ.filter (fun j' : Fin (C.remFinset m₀).card =>
    MvPolynomial.eval y (CF.linearPoly j') = 0)
  obtain ⟨M', hM'_sub, hM'_card⟩ := Finset.exists_subset_card_eq hgt
  have hpick : ∀ m' : M', ∃ j' ∈ S_y, CF.cluster j' = m'.1 := fun m' =>
    Finset.mem_image.mp (hM'_sub m'.2)
  let fp : M' → Fin (C.remFinset m₀).card := fun m' => (hpick m').choose
  have hfp_mem : ∀ m' : M', fp m' ∈ S_y := fun m' => (hpick m').choose_spec.1
  have hfp_cl : ∀ m' : M', CF.cluster (fp m') = m'.1 := fun m' => (hpick m').choose_spec.2
  let fK : M' → Fin K_hyp := fun m' => (C.remEquiv m₀ (fp m')).1
  have hfK_cl : ∀ m' : M', C'.cluster (fK m') = ClusterArrangement.otherClusterEmb m₀ m'.1 := fun m' => by
    have hspec := (ClusterArrangement.exists_otherClusterEmb_eq m₀ (C.cluster (C.remEquiv m₀ (fp m')).1)
      (Finset.mem_filter.mp (C.remEquiv m₀ (fp m')).2).2).choose_spec
    change C.cluster (C.remEquiv m₀ (fp m')).1 = _
    rw [← hfp_cl m']
    exact hspec.symm
  have hfK_inj : Function.Injective fK := fun m₁ m₂ h =>
    Subtype.ext ((ClusterArrangement.otherClusterEmb m₀).injective ((hfK_cl m₁).symm.trans
      ((congrArg C'.cluster h).trans (hfK_cl m₂))))
  let T : Finset (Fin K_hyp) := Finset.univ.image fK
  have hTcard : T.card = D' + 1 := by
    rw [Finset.card_image_of_injective _ hfK_inj, Finset.card_univ, Fintype.card_coe, hM'_card]
  have hTlin : LinearIndependent K (fun j : T => C'.lin j.1) := by
    let S_cl : Finset (Fin M) := M'.image (ClusterArrangement.otherClusterEmb m₀)
    have hScl_card : S_cl.card = D' + 1 := by
      rw [Finset.card_image_of_injective _ (ClusterArrangement.otherClusterEmb m₀).injective, hM'_card]
    let e₁ : M' ≃ T := Equiv.ofBijective
      (fun m' => ⟨fK m', Finset.mem_image.mpr ⟨m', Finset.mem_univ m', rfl⟩⟩)
      ⟨fun m₁ m₂ h => hfK_inj (congrArg (Subtype.val : T → Fin K_hyp) h), fun j => by
        rcases Finset.mem_image.mp j.2 with ⟨m', _, hm'⟩
        exact ⟨m', Subtype.ext hm'⟩⟩
    let e₂ : M' ≃ S_cl := Equiv.ofBijective
      (fun m' => ⟨ClusterArrangement.otherClusterEmb m₀ m'.1, Finset.mem_image.mpr ⟨m'.1, m'.2, rfl⟩⟩)
      ⟨fun m₁ m₂ h => Subtype.ext ((ClusterArrangement.otherClusterEmb m₀).injective (congrArg Subtype.val h)),
        fun m => by
          rcases Finset.mem_image.mp m.2 with ⟨m', hm', hmeq⟩
          exact ⟨⟨m', hm'⟩, Subtype.ext hmeq⟩⟩
    rw [← linearIndependent_equiv e₁]
    have hfn : (fun m' : M' => C'.lin (e₁ m').1) = (fun m' : M' => C'.normal (e₂ m').1) := by
      ext m' i
      change C'.lin (fK m') i = C'.normal (ClusterArrangement.otherClusterEmb m₀ m'.1) i
      rw [C'.lin_eq_normal, hfK_cl]
    change LinearIndependent K (fun m' : M' => C'.lin (e₁ m').1)
    rw [hfn]
    exact (linearIndependent_equiv e₂).mpr (hMDS' S_cl hScl_card.le)
  have hT_mem : T ∈ fullSubsets :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ T), hTcard, hTlin⟩
  have ht₀_bad : t₀ ∈ badVal T := by
    refine ⟨Fin.cons t₀ y, rfl, fun j hj => ?_⟩
    rcases Finset.mem_image.mp hj with ⟨m', _, rfl⟩
    have hv := (Finset.mem_filter.mp (hfp_mem m')).2
    rw [AffineHyperplaneArrangement.eval_linearPoly] at hv ⊢
    rw [Fin.sum_univ_succ]
    change C'.lin (fK m') 0 * t₀ +
        (∑ r : Fin D', C'.lin (fK m') r.succ * y r) + C'.const (fK m') = 0
    have hconst : C'.const (fK m') = C.const (fK m') := C.alignClusterToZero_const m₀ _
    rw [hconst]
    have hv' : (∑ r : Fin D', C'.lin (fK m') r.succ * y r) +
        (C'.lin (fK m') 0 * t₀ + C.const (fK m')) = 0 := hv
    linear_combination hv'
  exact ht₀ (hfin.mem_toFinset.mpr (Set.mem_biUnion hT_mem ht₀_bad))

/-- **Generic-fibre `IsGAP` at a transcendental parameter**: if `t_gen : L` is not in the image of
`φ : K →+* L`, then `(C.baseChange φ).clusterFibre hD' hMDS_L m₀ t_gen` satisfies `IsGAP`. -/
lemma isGAP_clusterFibre_of_not_mem_range {K L : Type*} [Field K] [Field L]
    (φ : K →+* L) {D' K_hyp M : ℕ}
    (C : ClusterArrangement K (D' + 1) K_hyp M) (hD' : 1 ≤ D') (hMDS : C.IsMDS) (m₀ : Fin M)
    (t_gen : L) (ht_gen : t_gen ∉ Set.range φ) :
    ((C.baseChange φ).clusterFibre hD' (C.baseChange_isMDS φ hMDS) m₀ t_gen).IsGAP := by
  classical
  let C' := C.alignClusterToZero m₀
  have hMDS' : C'.IsMDS := C.alignClusterToZero_isMDS m₀ hMDS
  -- Over `K`, any `(D'+1)`-subset of hyperplanes with independent normals has a unique solution in `K^{D'+1}`.
  intro y
  by_contra hgt
  push Not at hgt
  let CL := C.baseChange φ
  let hMDSL : CL.IsMDS := C.baseChange_isMDS φ hMDS
  let CF := CL.clusterFibre hD' hMDSL m₀ t_gen
  let S_y := Finset.univ.filter (fun j' : Fin (CL.remFinset m₀).card =>
    MvPolynomial.eval y (CF.linearPoly j') = 0)
  obtain ⟨M', hM'_sub, hM'_card⟩ := Finset.exists_subset_card_eq hgt
  have hpick : ∀ m' : M', ∃ j' ∈ S_y, CF.cluster j' = m'.1 := fun m' =>
    Finset.mem_image.mp (hM'_sub m'.2)
  let fp : M' → Fin (CL.remFinset m₀).card := fun m' => (hpick m').choose
  have hfp_mem : ∀ m' : M', fp m' ∈ S_y := fun m' => (hpick m').choose_spec.1
  have hfp_cl : ∀ m' : M', CF.cluster (fp m') = m'.1 := fun m' => (hpick m').choose_spec.2
  let fK : M' → Fin K_hyp := fun m' => (CL.remEquiv m₀ (fp m')).1
  have hfK_cl : ∀ m' : M', C.cluster (fK m') = ClusterArrangement.otherClusterEmb m₀ m'.1 := fun m' => by
    have hspec := (ClusterArrangement.exists_otherClusterEmb_eq m₀ (CL.cluster (CL.remEquiv m₀ (fp m')).1)
      (Finset.mem_filter.mp (CL.remEquiv m₀ (fp m')).2).2).choose_spec
    change CL.cluster (CL.remEquiv m₀ (fp m')).1 = _
    rw [← hfp_cl m']
    exact hspec.symm
  have hfK_inj : Function.Injective fK := fun m₁ m₂ h =>
    Subtype.ext ((ClusterArrangement.otherClusterEmb m₀).injective ((hfK_cl m₁).symm.trans
      ((congrArg C.cluster h).trans (hfK_cl m₂))))
  let T : Finset (Fin K_hyp) := Finset.univ.image fK
  have hTcard : T.card = D' + 1 := by
    rw [Finset.card_image_of_injective _ hfK_inj, Finset.card_univ, Fintype.card_coe, hM'_card]
  -- Pull back the solution `z_L = Fin.cons t_gen y` along `coordChangeToZero` on `CL` to `C`:
  -- at `x_L = T_0 (Fin.cons t_gen y)`, `CL.linearPoly j` vanishes for all `j ∈ T`, AND
  -- `C.clusterNormalPoly m₀` evaluates to `t_gen`!
  let T₀ := coordChangeToZero (CL.normal m₀) (CL.normal_ne_zero m₀)
  let z_L : Fin (D' + 1) → L := Fin.cons t_gen y
  let x_L : Fin (D' + 1) → L := T₀ z_L
  have hxL_m₀ : ∑ i : Fin (D' + 1), CL.normal m₀ i * x_L i = t_gen := by
    simpa [x_L, z_L, T₀] using dot_coordChangeToZero (CL.normal m₀) (CL.normal_ne_zero m₀) z_L
  have hxL_van : ∀ j ∈ T, MvPolynomial.eval x_L (CL.linearPoly j) = 0 := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨m', _, rfl⟩
    have hv := (Finset.mem_filter.mp (hfp_mem m')).2
    rw [AffineHyperplaneArrangement.eval_linearPoly] at hv ⊢
    -- Expand `CL.alignClusterToZero m₀` at `z_L = Fin.cons t_gen y`.
    have hv' : (∑ r : Fin D', (CL.alignClusterToZero m₀).lin (fK m') r.succ * y r) +
        ((CL.alignClusterToZero m₀).lin (fK m') 0 * t_gen + CL.const (fK m')) = 0 := hv
    have hsum_all : (∑ r : Fin (D' + 1), (CL.alignClusterToZero m₀).lin (fK m') r *
        z_L r) + CL.const (fK m') = 0 := by
      rw [Fin.sum_univ_succ]
      simp only [z_L, Fin.cons_zero, Fin.cons_succ]
      linear_combination hv'
    have hlin : ∑ r : Fin (D' + 1), (CL.alignClusterToZero m₀).lin (fK m') r * z_L r =
        ∑ i : Fin (D' + 1), CL.lin (fK m') i * x_L i := by
      change ∑ r : Fin (D' + 1), (∑ i : Fin (D' + 1), CL.lin (fK m') i * T₀ (Pi.single r 1) i) *
          z_L r = _
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hx : z_L = ∑ r : Fin (D' + 1), z_L r • Pi.single r (1 : L) := by
        ext r; simp [Finset.sum_apply, Pi.single_apply]
      have hTx : x_L i = ∑ r : Fin (D' + 1), z_L r * T₀ (Pi.single r 1) i := by
        change T₀ z_L i = _
        conv_lhs => rw [hx]
        simp [map_sum, map_smul, Finset.sum_apply]
      rw [hTx, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    rwa [← hlin]
  -- Over `K`, the `D'+1` normals `{C.lin j | j ∈ T}` are linearly independent, hence a basis of `K^{D'+1}`!
  have hTlin_K : LinearIndependent K (fun j : T => C.lin j.1) := by
    let S_cl : Finset (Fin M) := M'.image (ClusterArrangement.otherClusterEmb m₀)
    have hScl_card : S_cl.card = D' + 1 := by
      rw [Finset.card_image_of_injective _ (ClusterArrangement.otherClusterEmb m₀).injective, hM'_card]
    let e₁ : M' ≃ T := Equiv.ofBijective
      (fun m' => ⟨fK m', Finset.mem_image.mpr ⟨m', Finset.mem_univ m', rfl⟩⟩)
      ⟨fun m₁ m₂ h => hfK_inj (congrArg (Subtype.val : T → Fin K_hyp) h), fun j => by
        rcases Finset.mem_image.mp j.2 with ⟨m', _, hm'⟩
        exact ⟨m', Subtype.ext hm'⟩⟩
    let e₂ : M' ≃ S_cl := Equiv.ofBijective
      (fun m' => ⟨ClusterArrangement.otherClusterEmb m₀ m'.1, Finset.mem_image.mpr ⟨m'.1, m'.2, rfl⟩⟩)
      ⟨fun m₁ m₂ h => Subtype.ext ((ClusterArrangement.otherClusterEmb m₀).injective (congrArg Subtype.val h)),
        fun m => by
          rcases Finset.mem_image.mp m.2 with ⟨m', hm', hmeq⟩
          exact ⟨⟨m', hm'⟩, Subtype.ext hmeq⟩⟩
    rw [← linearIndependent_equiv e₁]
    have hfn : (fun m' : M' => C.lin (e₁ m').1) = (fun m' : M' => C.normal (e₂ m').1) := by
      ext m' i
      change C.lin (fK m') i = C.normal (ClusterArrangement.otherClusterEmb m₀ m'.1) i
      rw [C.lin_eq_normal, hfK_cl]
    change LinearIndependent K (fun m' : M' => C.lin (e₁ m').1)
    rw [hfn]
    exact (linearIndependent_equiv e₂).mpr (hMDS S_cl hScl_card.le)
  -- Express `C.normal m₀` as a `K`-linear combination of `{C.lin j | j ∈ T}`!
  have hspan_K : Submodule.span K (Set.range (fun j : T => C.lin j.1)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hTlin_K, Fintype.card_coe, hTcard, Module.finrank_fin_fun]
  have hmem_span : C.normal m₀ ∈ Submodule.span K (Set.range (fun j : T => C.lin j.1)) := by
    rw [hspan_K]; exact Submodule.mem_top
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem_span
  obtain ⟨c, hc⟩ := hmem_span
  -- Then `t_gen = CL.normal m₀ · x_L = ∑ j : T, φ(c j) * (CL.lin j · x_L) = ∑ j : T, φ(c j) * (-φ(C.const j)) ∈ range φ`!
  have ht_in : t_gen = φ (∑ j : T, c j * (-C.const j.1)) := by
    rw [← hxL_m₀, map_sum]
    have hnorm : ∀ i : Fin (D' + 1), CL.normal m₀ i = ∑ j : T, φ (c j) * CL.lin j.1 i := fun i => by
      change φ (C.normal m₀ i) = _
      rw [← congrFun hc i]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
      rfl
    simp_rw [hnorm, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hv := hxL_van j.1 j.2
    rw [AffineHyperplaneArrangement.eval_linearPoly] at hv
    have hdot : ∑ i : Fin (D' + 1), CL.lin j.1 i * x_L i = -φ (C.const j.1) :=
      eq_neg_of_add_eq_zero_left hv
    calc ∑ i : Fin (D' + 1), φ (c j) * CL.lin j.1 i * x_L i
        = φ (c j) * ∑ i : Fin (D' + 1), CL.lin j.1 i * x_L i := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = φ (c j) * (-φ (C.const j.1)) := by rw [hdot]
      _ = φ (c j * -C.const j.1) := by rw [map_mul, map_neg]
  exact ht_gen ⟨∑ j : T, c j * (-C.const j.1), ht_in.symm⟩

/-! ### Prime-Element / DVR Valuation Contradiction for Simple Artin–Schreier Poles -/

/-- **Prime-element simple-pole valuation contradiction**: in an integral domain `R` with a prime
element `π` admitting finite `π`-adic factorization (`∀ x ≠ 0, ∃ n y, x = π^n * y ∧ ¬ π ∣ y`),
an element `g ∈ FractionRing R` with a simple pole at `π` (`ι (π * c) * g = ι u` with `¬ π ∣ c`,
`¬ π ∣ u`) has NO Artin–Schreier root `α^2 - α = g` in `FractionRing R`. -/
lemma not_exists_artinSchreier_root_of_prime_simple_pole {R : Type*} [CommRing R] [IsDomain R]
    (π : R) (hπ : Prime π)
    (hfac : ∀ x : R, x ≠ 0 → ∃ (n : ℕ) (y : R), x = π ^ n * y ∧ ¬ π ∣ y)
    {c u : R} (hc : ¬ π ∣ c) (hu : ¬ π ∣ u)
    (g : FractionRing R)
    (hg : algebraMap R (FractionRing R) (π * c) * g = algebraMap R (FractionRing R) u) :
    ¬ ∃ α : FractionRing R, α ^ 2 - α = g := by
  rintro ⟨α, hα⟩
  have hπ0 : π ≠ 0 := hπ.ne_zero
  have hu0 : u ≠ 0 := fun h => hu (h ▸ dvd_zero π)
  obtain ⟨⟨a, ⟨b, hb⟩⟩, hαeq⟩ := IsLocalization.surj (nonZeroDivisors R) α
  have hb0 : (b : R) ≠ 0 := nonZeroDivisors.ne_zero hb
  -- Clear denominators: `π * c * (a^2 - a * b) = u * b^2` in `R`.
  have hclear : π * c * (a ^ 2 - a * (b : R)) = u * (b : R) ^ 2 := by
    apply IsFractionRing.injective R (FractionRing R)
    have hαb : α * algebraMap R (FractionRing R) (b : R) = algebraMap R (FractionRing R) a := hαeq
    have hmul : algebraMap R (FractionRing R) (π * c) * (α ^ 2 - α) *
        (algebraMap R (FractionRing R) (b : R)) ^ 2 =
        algebraMap R (FractionRing R) u * (algebraMap R (FractionRing R) (b : R)) ^ 2 := by
      rw [hα, hg]
    have hLHS : algebraMap R (FractionRing R) (π * c) * (α ^ 2 - α) *
        (algebraMap R (FractionRing R) (b : R)) ^ 2 =
        algebraMap R (FractionRing R) (π * c * (a ^ 2 - a * (b : R))) := by
      simp only [map_mul, map_sub, map_pow]
      rw [← hαb]
      ring
    rw [hLHS, ← map_pow, ← map_mul] at hmul
    exact hmul
  by_cases ha0 : a = 0
  · subst ha0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, sub_self,
      mul_zero] at hclear
    rcases mul_eq_zero.mp hclear.symm with h0 | h0
    · exact hu0 h0
    · exact hb0 (eq_zero_of_pow_eq_zero h0)
  obtain ⟨m, a₀, ha_eq, ha₀⟩ := hfac a ha0
  obtain ⟨n, b₀, hb_eq, hb₀⟩ := hfac (b : R) hb0
  rcases le_or_gt n m with hnm | hmn
  · -- `m = n + k`: cancel `π^(2n)` to get `π ∣ u * b₀^2`.
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    have hfactor : π ^ (2 * n) * (π * c * (π ^ (2 * k) * a₀ ^ 2 - π ^ k * a₀ * b₀)) =
        π ^ (2 * n) * (u * b₀ ^ 2) := by
      calc π ^ (2 * n) * (π * c * (π ^ (2 * k) * a₀ ^ 2 - π ^ k * a₀ * b₀))
          = π * c * ((π ^ (n + k) * a₀) ^ 2 - (π ^ (n + k) * a₀) * (π ^ n * b₀)) := by
              have h1 : (n + k) * 2 = 2 * n + 2 * k := by omega
              rw [mul_pow, ← pow_mul, h1, pow_add, pow_add, two_mul, pow_add]; ring
        _ = π * c * (a ^ 2 - a * (b : R)) := by rw [← ha_eq, ← hb_eq]
        _ = u * (b : R) ^ 2 := hclear
        _ = π ^ (2 * n) * (u * b₀ ^ 2) := by
              rw [hb_eq, mul_pow, ← pow_mul, mul_comm n 2]; ring
    have hcancel := mul_left_cancel₀ (pow_ne_zero (2 * n) hπ0) hfactor
    have hdvd : π ∣ u * b₀ ^ 2 := ⟨c * (π ^ (2 * k) * a₀ ^ 2 - π ^ k * a₀ * b₀), by
      rw [← hcancel]; ring⟩
    rcases hπ.dvd_or_dvd hdvd with h | h
    · exact hu h
    · exact hb₀ (hπ.dvd_of_dvd_pow h)
  · -- `n = m + k + 1`: cancel `π^(2m + 1)` to get `π ∣ c * a₀^2`.
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hmn
    have hfactor : π ^ (2 * m + 1) * (c * a₀ ^ 2) =
        π ^ (2 * m + 1) * (π * (c * π ^ k * a₀ * b₀ + π ^ (2 * k) * u * b₀ ^ 2)) := by
      have h1 : π * c * (a ^ 2 - a * (b : R)) =
          π ^ (2 * m + 1) * (c * a₀ ^ 2 - π * (c * π ^ k * a₀ * b₀)) := by
        rw [ha_eq, hb_eq, mul_pow, ← pow_mul, mul_comm m 2]
        have he1 : π ^ (2 * m + 1) = π ^ (2 * m) * π := pow_succ _ _
        have he2 : π ^ (m + k + 1) = π ^ m * π ^ k * π := by rw [pow_succ, pow_add]
        have he3 : π ^ (2 * m) = π ^ m * π ^ m := by rw [two_mul, pow_add]
        rw [he1, he2, he3]; ring
      have h2 : u * (b : R) ^ 2 = π ^ (2 * m + 1) * (π * (π ^ (2 * k) * u * b₀ ^ 2)) := by
        rw [hb_eq, mul_pow, ← pow_mul]
        have he : (m + k + 1) * 2 = (2 * m + 1) + 1 + 2 * k := by omega
        rw [he, pow_add, pow_add, pow_one]; ring
      rw [h1, h2] at hclear
      linear_combination hclear
    have hcancel := mul_left_cancel₀ (pow_ne_zero (2 * m + 1) hπ0) hfactor
    have hdvd : π ∣ c * a₀ ^ 2 := ⟨c * π ^ k * a₀ * b₀ + π ^ (2 * k) * u * b₀ ^ 2, hcancel⟩
    rcases hπ.dvd_or_dvd hdvd with h | h
    · exact hc h
    · exact ha₀ (hπ.dvd_of_dvd_pow h)

/-- Over a field `F` of characteristic `2`, if `g : F` has no Artin–Schreier root `α^2 - α = g`,
then `Stacks.ArtinSchreier.Ring (ZMod 2) g` is a field (hence an integral domain). -/
lemma isDomain_asRing_field_of_not_exists_root {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (g : F) (hno : ¬ ∃ α : F, α ^ 2 - α = g) :
    IsDomain (Stacks.ArtinSchreier.Ring (ZMod 2) g) := by
  let P : Polynomial F := Stacks.ArtinSchreier.poly (ZMod 2) g
  have hP_eq : P = Polynomial.X ^ 2 - (Polynomial.X + Polynomial.C g) := by
    change Polynomial.X ^ Fintype.card (ZMod 2) - (Polynomial.X + Polynomial.C g) = _
    rw [ZMod.card 2]
  have hP_deg : P.natDegree = 2 := by
    rw [hP_eq, Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · simp
    · calc (Polynomial.X + Polynomial.C g : Polynomial F).natDegree ≤ max 1 0 :=
            Polynomial.natDegree_add_le _ _ |>.trans (max_le Polynomial.natDegree_X_le (by simp))
        _ < (Polynomial.X ^ 2 : Polynomial F).natDegree := by simp
  have hP_noroot : ∀ α : F, ¬ P.IsRoot α := fun α hα => by
    apply hno
    refine ⟨α, ?_⟩
    have : α ^ 2 - (α + g) = 0 := by simpa [Polynomial.IsRoot, hP_eq] using hα
    linear_combination this
  have hP_irred : Irreducible P := by
    refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ hP_noroot
    rw [hP_deg]
    decide
  have : Fact (Irreducible P) := ⟨hP_irred⟩
  let _ : Field (AdjoinRoot P) := inferInstance
  exact inferInstanceAs (IsDomain (AdjoinRoot P))

/-- If an injective ring map `φ : A →+* F` sends `g : A` to an element whose Artin–Schreier ring
is an integral domain, then `Stacks.ArtinSchreier.Ring (ZMod 2) g` is an integral domain and its
spectrum is connected! -/
lemma connectedSpace_asCover_of_injective_isDomain {A F : Type} [CommRing A] [Algebra (ZMod 2) A]
    [CommRing F] [Algebra (ZMod 2) F] (φ : A →+* F) (hφ : Function.Injective φ) (g : A)
    [IsDomain (Stacks.ArtinSchreier.Ring (ZMod 2) (φ g))] :
    ConnectedSpace (Spec (.of (Stacks.ArtinSchreier.Ring (ZMod 2) g))) := by
  let ψ : Stacks.ArtinSchreier.Ring (ZMod 2) g →+* Stacks.ArtinSchreier.Ring (ZMod 2) (φ g) :=
    Stacks.ArtinSchreier.ringMap (ZMod 2) g (ringHomToAlgHomZMod2 φ)
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    let pbA := AdjoinRoot.powerBasis' (Stacks.ArtinSchreier.monic_poly (ZMod 2) g)
    let pbF := AdjoinRoot.powerBasis' (Stacks.ArtinSchreier.monic_poly (ZMod 2) (φ g))
    have hdegA : pbA.dim = 2 := by
      have : Nontrivial A := by
        have : Nontrivial (Stacks.ArtinSchreier.Ring (ZMod 2) (φ g)) := inferInstance
        have : Nontrivial F :=
          RingHom.domain_nontrivial (algebraMap F (Stacks.ArtinSchreier.Ring (ZMod 2) (φ g)))
        exact RingHom.domain_nontrivial φ
      change (Polynomial.X ^ Fintype.card (ZMod 2) - (Polynomial.X + Polynomial.C g)).natDegree = 2
      rw [ZMod.card 2, Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · simp
      · calc (Polynomial.X + Polynomial.C g : Polynomial A).natDegree ≤ max 1 0 :=
              Polynomial.natDegree_add_le _ _ |>.trans (max_le Polynomial.natDegree_X_le (by simp))
          _ < (Polynomial.X ^ 2 : Polynomial A).natDegree := by simp
    have hdegF : pbF.dim = 2 := by
      have : Nontrivial (Stacks.ArtinSchreier.Ring (ZMod 2) (φ g)) := inferInstance
      have : Nontrivial F :=
        RingHom.domain_nontrivial (algebraMap F (Stacks.ArtinSchreier.Ring (ZMod 2) (φ g)))
      change (Polynomial.X ^ Fintype.card (ZMod 2) - (Polynomial.X + Polynomial.C (φ g))).natDegree = 2
      rw [ZMod.card 2, Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · simp
      · calc (Polynomial.X + Polynomial.C (φ g) : Polynomial F).natDegree ≤ max 1 0 :=
              Polynomial.natDegree_add_le _ _ |>.trans (max_le Polynomial.natDegree_X_le (by simp))
          _ < (Polynomial.X ^ 2 : Polynomial F).natDegree := by simp
    have hx_repr : x = ∑ i : Fin pbA.dim,
        algebraMap A (Stacks.ArtinSchreier.Ring (ZMod 2) g) (pbA.basis.repr x i) * pbA.gen ^ (i : ℕ) := by
      conv_lhs => rw [← pbA.basis.sum_repr x]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, pbA.basis_eq_pow]
    have hmap : ∑ i : Fin pbF.dim,
        algebraMap F (Stacks.ArtinSchreier.Ring (ZMod 2) (φ g))
          (φ (pbA.basis.repr x (i.cast (hdegF.trans hdegA.symm)))) * pbF.gen ^ (i : ℕ) = 0 := by
      rw [← hx]
      conv_rhs => rw [hx_repr, map_sum]
      symm
      refine Finset.sum_equiv (finCongr (hdegA.trans hdegF.symm)) (by simp) fun i _ => ?_
      have hbase : ∀ r : A, ψ (algebraMap A (Stacks.ArtinSchreier.Ring (ZMod 2) g) r) =
          algebraMap F (Stacks.ArtinSchreier.Ring (ZMod 2) (φ g)) (φ r) := fun r =>
        Stacks.ArtinSchreier.ringMap_algebraMap (ZMod 2) g (ringHomToAlgHomZMod2 φ) r
      have hgen : ψ pbA.gen = pbF.gen := Stacks.ArtinSchreier.ringMap_root (ZMod 2) g _
      rw [map_mul, map_pow, hbase, hgen]
      simp [finCongr]
    have hcoeff0 : ∀ i : Fin pbF.dim,
        φ (pbA.basis.repr x (i.cast (hdegF.trans hdegA.symm))) = 0 := by
      have hlin := pbF.basis.linearIndependent
      rw [Fintype.linearIndependent_iff] at hlin
      refine hlin _ ?_
      convert hmap using 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, pbF.basis_eq_pow]
    rw [hx_repr]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi0 : pbA.basis.repr x i = 0 := by
      apply hφ
      rw [map_zero]
      simpa using hcoeff0 (i.cast (hdegA.trans hdegF.symm))
    rw [hi0, map_zero, zero_mul]
  have : IsDomain (Stacks.ArtinSchreier.Ring (ZMod 2) g) := hψ_inj.isDomain ψ
  have : IrreducibleSpace (Spec (.of (Stacks.ArtinSchreier.Ring (ZMod 2) g))) := inferInstance
  exact inferInstance

/-! ### Base Cases `D = 0` and `D = 1` of Theorems B1 & B2 -/

/-- **Base case `D = 0` of Theorem B1**: any `0`-dimensional `IsGAP` arrangement has
`H^i_c = 0` for all `i ≠ 0`. -/
theorem isZero_asHcMod3_of_isMDS_isGAP_zero {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    {K_hyp M : ℕ} (C : ClusterArrangement K 0 K_hyp M)
    (i : ℤ) (hi : i ≠ 0) :
    IsZero (asHcMod3 K 0 C.prodPoly C.phaseElem i) := by
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · exact isZero_asHcMod3_of_lt C.toAffineHyperplaneArrangement
      (clusterArrangement_prodPoly_ne_zero C) i hlt
  · exact isZero_asHcMod3_of_gt_two_mul C.toAffineHyperplaneArrangement i (by omega)

/-- **Base case `D = 1` of Theorem B2**: any `1`-dimensional cluster arrangement has
`H^i_c = 0` for all `i ∉ {1, 2}`. -/
theorem isZero_asHcMod3_of_isMDS_one {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    {K_hyp M : ℕ} (C : ClusterArrangement K 1 K_hyp M)
    (i : ℤ) (hi1 : i ≠ 1) (hi2 : i ≠ 2) :
    IsZero (asHcMod3 K 1 C.prodPoly C.phaseElem i) := by
  by_cases hlt : i < 1
  · exact isZero_asHcMod3_of_lt C.toAffineHyperplaneArrangement
      (clusterArrangement_prodPoly_ne_zero C) i hlt
  · exact isZero_asHcMod3_of_gt_two_mul C.toAffineHyperplaneArrangement i (by omega)

/-- Explicit `K`-algebra equivalence `MvPolynomial (Fin 1) K ≃ₐ[K] Polynomial K`. -/
private def mvPolyFin1EquivPoly (K : Type*) [Field K] :
    MvPolynomial (Fin 1) K ≃ₐ[K] Polynomial K :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval (fun _ : Fin 1 => Polynomial.X))
    (Polynomial.aeval (MvPolynomial.X (0 : Fin 1)))
    (Polynomial.algHom_ext (by simp))
    (MvPolynomial.algHom_ext fun i => by fin_cases i; simp)

/-- Wrapper around `isZero_homology_two_derivedLowerShriek_affineLineOpen` returning
`IsZero ((compactlySupportedCohomologyGroup K _ jc (ZMod 3) 2).obj ((single 0).obj N))`. -/
private lemma isZero_Hc2_open_affineLine_of_hasNoConstantSimpleQuotient
    (K : Type) [Field K] [CharP K 2] [IsAlgClosed K]
    {C : Scheme.{0}} (ι : C ⟶ Spec (.of (Polynomial K))) [IsOpenImmersion ι] [Nonempty C]
    (g : C ⟶ Spec (.of K))
    (hg : ι ≫ Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K))) = g)
    [LocallyOfFiniteType g] [QuasiCompact g] [IsSeparated g]
    (jc : CompactificationOf (Over.mk g))
    (N : EtaleModules.{0, 0} (ZMod 3) C)
    (hN : Stacks.ConstantSheaf.IsLocallyConstantWith (ZMod 3) C.smallEtaleTopology
      (fun E => Module.Finite (ZMod 3) E) N)
    (hNQ : HasNoConstantSimpleQuotient (ZMod 3) N) :
    IsZero ((compactlySupportedCohomologyGroup.{0, 0} K g jc (ZMod 3) 2).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj N)) := by
  subst hg
  have h3 : IsUnit ((ringChar (ZMod 3) : ℕ) : K) := by
    rw [ZMod.ringChar_zmod_n 3]
    exact isUnit_three_of_char2 K
  -- Identify `Spec K[X]` with `AffineSpace (ULift (Fin 1)) (Spec K)`.
  let eRing : MvPolynomial (ULift.{0} (Fin 1)) K ≃ₐ[K] Polynomial K :=
    (MvPolynomial.renameEquiv K Equiv.ulift).trans (mvPolyFin1EquivPoly K)
  let eAff : Spec (.of (Polynomial K)) ≅ AffineSpace (ULift.{0} (Fin 1)) (Spec (.of K)) :=
    Scheme.Spec.mapIso eRing.toRingEquiv.toCommRingCatIso.op ≪≫
      (AffineSpace.SpecIso (ULift.{0} (Fin 1)) (CommRingCat.of K)).symm
  have heAff : eAff.hom ≫ (AffineSpace (ULift.{0} (Fin 1)) (Spec (.of K)) ↘ Spec (.of K)) =
      Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K))) := by
    dsimp only [eAff, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
    rw [Category.assoc, AffineSpace.SpecIso_inv_over]
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun c => eRing.commutes c)
  have hzero := isZero_homology_two_derivedLowerShriek_affineLineOpen K (ZMod 3) h3
    (Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K)))) ⟨eAff, heAff⟩ ι N hN hNQ jc
  have : HasLimitsOfSize.{0, 0} (ModuleCat.{1} (ZMod 3)) := ModuleCat.hasLimitsOfSize.{0, 0, 1}
  have : HasSheafify (Spec (.of K)).smallEtaleTopology (ModuleCat.{1} (ZMod 3)) :=
    hasSheafifyEtale.{0, 0} (Spec (.of K)) (ZMod 3)
  have := isEquivalence_globalSections_of_isSepClosed K (ModuleCat.{1} (ZMod 3))
  let Γ := etaleModuleGlobalSections.{0, 0} (ZMod 3) (Spec (.of K))
  exact (Γ.map_isZero hzero).of_iso
    ((Stacks.DerivedFunctor.exactRightDerivedPlusHomologyIso Γ 2).app _)

/-- **Base case `D = 1` of Theorem B1**: for a `1`-dimensional `IsGAP` cluster arrangement over an
algebraically closed char-2 field `K` with at least `1` active cluster, `H^i_c = 0` for all `i ≠ 1`. -/
theorem isZero_asHcMod3_of_isMDS_isGAP_one {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    {K_hyp M : ℕ} (C : ClusterArrangement K 1 K_hyp M) (hGAP : C.IsGAP)
    (hact : 1 ≤ C.activeClusters.card)
    (i : ℤ) (hi : i ≠ 1) :
    IsZero (asHcMod3 K 1 C.prodPoly C.phaseElem i) := by
  classical
  by_cases hi2 : i ≠ 2
  · exact isZero_asHcMod3_of_isMDS_one C i hi hi2
  push Not at hi2
  subst hi2
  let : Algebra (ZMod 2) C.complementRing := algebraZMod2OfChar2 K C.complementRing
  have hG : C.prodPoly ≠ 0 := clusterArrangement_prodPoly_ne_zero C
  have : IsDomain C.complementRing := C.isDomain_complementRing hG
  have : IrreducibleSpace C.complementScheme := C.irreducibleSpace_complementScheme
  have : ConnectedSpace C.complementScheme := C.connectedSpace_complementScheme
  have : Nonempty C.complementScheme := ConnectedSpace.toNonempty
  -- Pick an active cluster `m₀` with nonzero residue `r = C.clusterResidueAt m₀ b ≠ 0` at `x₀ = -(b / a₀)`.
  obtain ⟨m₀, hm₀⟩ := Finset.card_pos.mp (by omega : 0 < C.activeClusters.card)
  obtain ⟨b, hb⟩ := (ClusterArrangement.mem_activeClusters C m₀).mp hm₀
  let a₀ : K := C.normal m₀ 0
  have ha₀ : a₀ ≠ 0 := fun h0 => C.normal_ne_zero m₀ (funext fun r => by fin_cases r; exact h0)
  let x₀ : K := -(b / a₀)
  have hx₀ : a₀ * x₀ + b = 0 := by simp only [x₀]; field_simp [ha₀]; ring
  -- Show `C.phaseElem` has a simple pole at `π = X - C x₀` in `FractionRing (Polynomial K)`.
  let eP := mvPolyFin1EquivPoly K
  let F := FractionRing (Polynomial K)
  let : Algebra (ZMod 2) F := algebraZMod2OfChar2 K F
  let toFrac : C.complementRing →+* F :=
    IsLocalization.Away.lift C.prodPoly
      (g := (algebraMap (Polynomial K) F).comp eP.toRingHom)
      (by
        change IsUnit (algebraMap (Polynomial K) F (eP C.prodPoly))
        refine isUnit_iff_ne_zero.mpr ?_
        intro h0
        have h1 : eP C.prodPoly = 0 := (IsFractionRing.injective (Polynomial K) F) (by simpa using h0)
        exact hG (eP.injective (by simpa using h1)))
  have htoFrac_inj : Function.Injective toFrac := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨k, p, hpk⟩ := IsLocalization.Away.surj C.prodPoly z
    have hp0 : algebraMap (Polynomial K) F (eP p) = 0 := by
      have h := congrArg toFrac hpk
      simp only [map_mul, map_pow, hz, zero_mul] at h
      have halg : toFrac (algebraMap (MvPolynomial (Fin 1) K) C.complementRing p) =
          algebraMap (Polynomial K) F (eP p) := by
        simp [toFrac]
      rw [halg] at h
      exact h.symm
    have hp : p = 0 := eP.injective ((IsFractionRing.injective (Polynomial K) F) (by simpa using hp0))
    rw [hp, map_zero] at hpk
    have hu : IsUnit (algebraMap (MvPolynomial (Fin 1) K) C.complementRing C.prodPoly ^ k) :=
      (IsLocalization.Away.algebraMap_isUnit C.prodPoly).pow k
    exact hu.mul_left_eq_zero.mp hpk
  let π : Polynomial K := Polynomial.X - Polynomial.C x₀
  have hπ : Prime π := (Polynomial.irreducible_X_sub_C x₀).prime
  have hπ_fac : ∀ p : Polynomial K, p ≠ 0 →
      ∃ (n : ℕ) (q : Polynomial K), p = π ^ n * q ∧ ¬ π ∣ q := fun p hp => by
    have hfin : FiniteMultiplicity π p :=
      FiniteMultiplicity.of_prime_left hπ hp
    refine ⟨emultiplicity π p |>.toNat, ?_⟩
    have hdvd : π ^ (emultiplicity π p).toNat ∣ p := by
      have := pow_multiplicity_dvd π p
      simpa [multiplicity, hfin] using this
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨q, hq, fun hπq => ?_⟩
    obtain ⟨q', rfl⟩ := hπq
    have hdvd1 : π ^ ((emultiplicity π p).toNat + 1) ∣ p :=
      ⟨q', by
        rw [pow_succ]
        calc p = π ^ (emultiplicity π p).toNat * (π * q') := hq
          _ = π ^ (emultiplicity π p).toNat * π * q' := by ring⟩
    have hle := hfin.emultiplicity_eq_multiplicity
    have hgt : ((emultiplicity π p).toNat + 1 : ℕ) ≤ multiplicity π p := by
      have h1 := le_emultiplicity_of_pow_dvd hdvd1
      rw [hle] at h1 ⊢
      exact_mod_cast h1
    rw [hle] at hgt
    simp at hgt
  -- Decompose `Fin K_hyp` into `S₀ = {j | cluster j = m₀ ∧ const j = b}` and `S₀ᶜ`.
  let S₀ : Finset (Fin K_hyp) :=
    Finset.univ.filter (fun j : Fin K_hyp => C.cluster j = m₀ ∧ C.const j = b)
  have hS₀_nonempty : S₀.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact hb (by change ∑ j ∈ S₀, C.coeff j = 0; rw [hemp]; simp)
  have heP_lin : ∀ j : Fin K_hyp,
      eP (C.linearPoly j) = Polynomial.C (C.lin j 0) * Polynomial.X + Polynomial.C (C.const j) := by
    intro j
    simp [eP, mvPolyFin1EquivPoly, AffineHyperplaneArrangement.linearPoly]
  have heP_S₀ : ∀ j ∈ S₀, eP (C.linearPoly j) = Polynomial.C a₀ * π := by
    intro j hj
    obtain ⟨hcl, hcb⟩ := (Finset.mem_filter.mp hj).2
    rw [heP_lin j, C.lin_eq_normal j, hcl, hcb]
    simp only [π, mul_sub, ← map_mul, a₀]
    have hbx : -(a₀ * x₀) = b := by linear_combination -hx₀
    rw [sub_eq_add_neg, ← map_neg, hbx]
  have heval_compl : ∀ j ∈ S₀ᶜ, Polynomial.eval x₀ (eP (C.linearPoly j)) ≠ 0 := by
    intro j hj
    have hj_not : ¬ (C.cluster j = m₀ ∧ C.const j = b) := by
      simpa [S₀] using hj
    rw [heP_lin j, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_C]
    by_cases hcl : C.cluster j = m₀
    · have hcb : C.const j ≠ b := fun h => hj_not ⟨hcl, h⟩
      rw [C.lin_eq_normal j, hcl]
      intro h0
      exact hcb (by linear_combination h0 - hx₀)
    · intro h0
      obtain ⟨j₀, hj₀⟩ := hS₀_nonempty
      have hj₀_ev : MvPolynomial.eval (fun _ : Fin 1 => x₀) (C.linearPoly j₀) = 0 := by
        rw [AffineHyperplaneArrangement.eval_linearPoly]
        obtain ⟨hcl₀, hcb₀⟩ := (Finset.mem_filter.mp hj₀).2
        simp [C.lin_eq_normal j₀, hcl₀, hcb₀, a₀, hx₀]
      have hj_ev : MvPolynomial.eval (fun _ : Fin 1 => x₀) (C.linearPoly j) = 0 := by
        rw [AffineHyperplaneArrangement.eval_linearPoly]; simpa using h0
      let Mset := (Finset.univ.filter (fun r : Fin K_hyp =>
        MvPolynomial.eval (fun _ : Fin 1 => x₀) (C.linearPoly r) = 0)).image C.cluster
      have hm₀_in : m₀ ∈ Mset :=
        Finset.mem_image.mpr ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀_ev⟩,
          (Finset.mem_filter.mp hj₀).2.1⟩
      have hmj_in : C.cluster j ∈ Mset :=
        Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_ev⟩, rfl⟩
      have hcard2 : 2 ≤ Mset.card := by
        have hsub : ({m₀, C.cluster j} : Finset (Fin M)) ⊆ Mset := by
          intro m hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl <;> assumption
        calc 2 = ({m₀, C.cluster j} : Finset (Fin M)).card := (Finset.card_pair (Ne.symm hcl)).symm
          _ ≤ Mset.card := Finset.card_le_card hsub
      have hcard1 : Mset.card ≤ 1 := hGAP (fun _ : Fin 1 => x₀)
      omega
  let c : Polynomial K := ∏ j ∈ S₀ᶜ, eP (C.linearPoly j)
  have hc_eval : Polynomial.eval x₀ c ≠ 0 := by
    rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
    exact heval_compl
  have hc_ndvd : ¬ π ∣ c := fun ⟨q, hq⟩ => hc_eval (by simp [hq, π])
  let h_rem : Polynomial K :=
    ∑ j ∈ S₀ᶜ, Polynomial.C (C.coeff j) * ∏ r ∈ S₀ᶜ.erase j, eP (C.linearPoly r)
  let u : Polynomial K := Polynomial.C (C.clusterResidueAt m₀ b * a₀⁻¹) * c + π * h_rem
  have hu_eval : Polynomial.eval x₀ u ≠ 0 := by
    simp only [u, π, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X, sub_self, zero_mul, add_zero]
    exact mul_ne_zero (mul_ne_zero hb (inv_ne_zero ha₀)) hc_eval
  have hu_ndvd : ¬ π ∣ u := fun ⟨q, hq⟩ => hu_eval (by simp [hq, π])
  have hg_eq : algebraMap (Polynomial K) F (π * c) * toFrac C.phaseElem =
      algebraMap (Polynomial K) F u := by
    have htoFrac_lin : ∀ j : Fin K_hyp,
        toFrac (algebraMap (MvPolynomial (Fin 1) K) C.complementRing (C.linearPoly j)) =
          algebraMap (Polynomial K) F (eP (C.linearPoly j)) := fun j => by
      simp [toFrac]
    have htoFrac_inv : ∀ j : Fin K_hyp,
        toFrac ↑(C.linearPoly_isUnit j).unit⁻¹ =
          (algebraMap (Polynomial K) F (eP (C.linearPoly j)))⁻¹ := fun j => by
      have hne : algebraMap (Polynomial K) F (eP (C.linearPoly j)) ≠ 0 := by
        intro h0
        have h1 : C.linearPoly j = 0 :=
          eP.injective ((IsFractionRing.injective (Polynomial K) F) (by simpa using h0))
        exact (C.toAffineHyperplaneArrangement.prodPoly_ne_zero_iff.mp hG j) h1
      have hmul : algebraMap (Polynomial K) F (eP (C.linearPoly j)) *
          toFrac ↑(C.linearPoly_isUnit j).unit⁻¹ = 1 := by
        rw [← htoFrac_lin j, ← map_mul, IsUnit.mul_val_inv (C.linearPoly_isUnit j), map_one]
      exact eq_inv_of_mul_eq_one_right hmul
    unfold AffineHyperplaneArrangement.phaseElem
    rw [map_sum, Finset.mul_sum, ← Finset.sum_add_sum_compl S₀]
    have hpart1 : ∑ j ∈ S₀, algebraMap (Polynomial K) F (π * c) *
        toFrac (algebraMap (MvPolynomial (Fin 1) K) C.complementRing (MvPolynomial.C (C.coeff j)) *
          ↑(C.linearPoly_isUnit j).unit⁻¹) =
        algebraMap (Polynomial K) F (Polynomial.C (C.clusterResidueAt m₀ b * a₀⁻¹) * c) := by
      have hterm : ∀ j ∈ S₀, algebraMap (Polynomial K) F (π * c) *
          toFrac (algebraMap (MvPolynomial (Fin 1) K) C.complementRing (MvPolynomial.C (C.coeff j)) *
            ↑(C.linearPoly_isUnit j).unit⁻¹) =
          algebraMap (Polynomial K) F (Polynomial.C (C.coeff j * a₀⁻¹) * c) := fun j hj => by
        rw [map_mul toFrac, show toFrac (algebraMap (MvPolynomial (Fin 1) K) C.complementRing
            (MvPolynomial.C (C.coeff j))) = algebraMap (Polynomial K) F (Polynomial.C (C.coeff j)) by
            simp [toFrac, eP, mvPolyFin1EquivPoly], htoFrac_inv j, heP_S₀ j hj]
        have hπ_ne : algebraMap (Polynomial K) F π ≠ 0 := fun h0 =>
          hπ.ne_zero ((IsFractionRing.injective (Polynomial K) F) (by simpa using h0))
        simp only [map_mul]
        have hinv_a₀ : (algebraMap (Polynomial K) F (Polynomial.C a₀))⁻¹ =
            algebraMap (Polynomial K) F (Polynomial.C a₀⁻¹) := by
          symm
          apply eq_inv_of_mul_eq_one_right
          rw [← map_mul, ← map_mul, mul_inv_cancel₀ ha₀, map_one, map_one]
        rw [mul_inv, hinv_a₀]
        have hπ_cancel : algebraMap (Polynomial K) F π * (algebraMap (Polynomial K) F π)⁻¹ = 1 :=
          mul_inv_cancel₀ hπ_ne
        linear_combination
          (algebraMap (Polynomial K) F c * algebraMap (Polynomial K) F (Polynomial.C (C.coeff j)) *
            algebraMap (Polynomial K) F (Polynomial.C a₀⁻¹)) * hπ_cancel
      rw [Finset.sum_congr rfl hterm, ← map_sum]
      congr 1
      simp only [← Finset.sum_mul, ← map_sum, ← Finset.sum_mul, ClusterArrangement.clusterResidueAt,
        S₀]
    have hpart2 : ∑ j ∈ S₀ᶜ, algebraMap (Polynomial K) F (π * c) *
        toFrac (algebraMap (MvPolynomial (Fin 1) K) C.complementRing (MvPolynomial.C (C.coeff j)) *
          ↑(C.linearPoly_isUnit j).unit⁻¹) =
        algebraMap (Polynomial K) F (π * h_rem) := by
      rw [Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [map_mul toFrac, show toFrac (algebraMap (MvPolynomial (Fin 1) K) C.complementRing
          (MvPolynomial.C (C.coeff j))) = algebraMap (Polynomial K) F (Polynomial.C (C.coeff j)) by
          simp [toFrac, eP, mvPolyFin1EquivPoly], htoFrac_inv j]
      have hc_split : c = eP (C.linearPoly j) * ∏ r ∈ S₀ᶜ.erase j, eP (C.linearPoly r) :=
        (Finset.mul_prod_erase S₀ᶜ (fun r => eP (C.linearPoly r)) hj).symm
      have hj_ne : algebraMap (Polynomial K) F (eP (C.linearPoly j)) ≠ 0 := fun h0 =>
        heval_compl j hj (by
          have h1 : eP (C.linearPoly j) = 0 :=
            (IsFractionRing.injective (Polynomial K) F) (by simpa using h0)
          rw [h1, Polynomial.eval_zero])
      rw [hc_split]
      simp only [map_mul]
      have hj_cancel : algebraMap (Polynomial K) F (eP (C.linearPoly j)) *
          (algebraMap (Polynomial K) F (eP (C.linearPoly j)))⁻¹ = 1 :=
        mul_inv_cancel₀ hj_ne
      linear_combination
        (algebraMap (Polynomial K) F π *
          algebraMap (Polynomial K) F (∏ r ∈ S₀ᶜ.erase j, eP (C.linearPoly r)) *
          algebraMap (Polynomial K) F (Polynomial.C (C.coeff j))) * hj_cancel
    rw [hpart1, hpart2, ← map_add]
  have hno := not_exists_artinSchreier_root_of_prime_simple_pole π hπ hπ_fac hc_ndvd hu_ndvd
    (toFrac C.phaseElem) hg_eq
  have : IsDomain (Stacks.ArtinSchreier.Ring (ZMod 2) (toFrac C.phaseElem)) :=
    isDomain_asRing_field_of_not_exists_root (toFrac C.phaseElem) hno
  have : ConnectedSpace (Spec (.of (Stacks.ArtinSchreier.Ring (ZMod 2) C.phaseElem))) :=
    connectedSpace_asCover_of_injective_isDomain toFrac htoFrac_inj C.phaseElem
  -- Hence `asSheafModN 3 C.phaseElem` has no constant simple quotient, so `H^2_c = 0`!
  have hNQ : HasNoConstantSimpleQuotient (ZMod 3) (asSheafModN 3 C.phaseElem) := by
    intro E hE φ
    have : Nontrivial E := IsSimpleModule.nontrivial (ZMod 3) E
    have : Module.Finite (ZMod 3) E := by
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      obtain ⟨e, he⟩ := exists_ne (0 : E)
      have hspan : Submodule.span (ZMod 3) {e} = ⊤ :=
        (eq_bot_or_eq_top _).resolve_left fun hbot => he <| by
          have : e ∈ (⊥ : Submodule (ZMod 3) E) := hbot ▸ Submodule.subset_span rfl
          simpa using this
      exact Module.finite_def.mpr ⟨{e}, by simpa using hspan⟩
    have : Finite E := Module.finite_of_finite (ZMod 3)
    exact eq_zero_hom_asSheafModN3_const_of_connected_cover C.phaseElem E φ
  have hN : Stacks.ConstantSheaf.IsLocallyConstantWith (ZMod 3)
      C.complementScheme.smallEtaleTopology (fun E => Module.Finite (ZMod 3) E)
      (asSheafModN 3 C.phaseElem) :=
    isLocallyConstantWith_of_imp (ZMod 3) (fun _ h => h.2)
      (isLocallyFreeFinite_asSheafModN3 C.phaseElem)
  -- Open immersion `C.complementScheme ↪ Spec K[X]` via `eP`.
  let ι : C.complementScheme ⟶ Spec (.of (Polynomial K)) :=
    Spec.map (CommRingCat.ofHom
      ((algebraMap (MvPolynomial (Fin 1) K) C.complementRing).comp eP.symm.toRingHom))
  have hι_open : IsOpenImmersion ι := by
    have hcomp : ι = Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin 1) K) C.complementRing)) ≫
        Spec.map eP.symm.toRingEquiv.toCommRingCatIso.hom := by
      rw [← Spec.map_comp]; rfl
    rw [hcomp]
    have : IsOpenImmersion (Spec.map (CommRingCat.ofHom
        (algebraMap (MvPolynomial (Fin 1) K) C.complementRing))) :=
      AlgebraicGeometry.IsOpenImmersion.of_isLocalization C.prodPoly
    have : IsIso (Spec.map eP.symm.toRingEquiv.toCommRingCatIso.hom) :=
      Functor.map_isIso Scheme.Spec eP.symm.toRingEquiv.toCommRingCatIso.hom.op
    have : IsOpenImmersion (Spec.map eP.symm.toRingEquiv.toCommRingCatIso.hom) :=
      IsOpenImmersion.of_isIso _
    infer_instance
  have hι_comm : ι ≫ Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K))) = C.toSpec := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun c => ?_)
    change algebraMap (MvPolynomial (Fin 1) K) C.complementRing (eP.symm (algebraMap K (Polynomial K) c)) = _
    rw [eP.symm.commutes c, ← IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 1) K)]
    rfl
  exact isZero_Hc2_open_affineLine_of_hasNoConstantSimpleQuotient K ι C.toSpec hι_comm
    (ChowlaDraft.principalOpenCompactification K 1 C.prodPoly) (asSheafModN 3 C.phaseElem) hN hNQ

/-! ### Curve Excision, Finite-Skyscraper Vanishing, and Monodromy `H²_c` Vanishing -/

/-- Over a separably closed field `K`, `H^q_c(X, G) = 0` iff `Ext^q_{X̄}(ℤ/3, j_! G)` is subsingleton. -/
private lemma isZero_Hc_single_iff_subsingleton_ext
    (K : Type) [Field K] [IsSepClosed K]
    {X : Scheme.{0}} (f : X ⟶ Spec (.of K))
    [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
    (jc : CompactificationOf (Over.mk f))
    (G : EtaleModules.{0, 0} (ZMod 3) X) (q : ℕ) :
    IsZero ((compactlySupportedCohomologyGroup.{0, 0} K f jc (ZMod 3) q).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj G)) ↔
      Subsingleton (Ext (Stacks.Cohomology.GlobalSections.constantModuleSheaf.{0} (ZMod 3)
        jc.space.smallEtaleTopology)
        ((etaleModuleExtensionByZero.{0, 0} (ZMod 3) jc.immersion).obj G) q) := by
  have e := (compactlySupportedCohomologyGroupSingleIsoExt (ZMod 3) K f jc G q).addCommGroupIsoToAddEquiv
  constructor
  · intro h
    have : Subsingleton ((compactlySupportedCohomologyGroup.{0, 0} K f jc (ZMod 3) q).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj G)) := by
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      exact subsingleton_of_isZero_moduleCat h
    exact e.symm.toEquiv.subsingleton
  · intro h
    have : Subsingleton ((compactlySupportedCohomologyGroup.{0, 0} K f jc (ZMod 3) q).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj G)) :=
      @Equiv.subsingleton _ _ e.toEquiv h
    exact ModuleCat.isZero_of_subsingleton _

/-- **Dimension-0 closed complement** of a nonempty open `U` in a nonempty open `C ⊆ Spec K[X]`. -/
private lemma exists_zeroDim_closed_complement_affineLineOpen
    (K : Type) [Field K]
    {C : Scheme.{0}} (ι : C ⟶ Spec (.of (Polynomial K))) [IsOpenImmersion ι] [Nonempty C]
    (U : C.Opens) [Nonempty U] :
    ∃ (Z : Scheme.{0}) (iZ : Z ⟶ C) (_ : IsClosedImmersion iZ),
      Set.range U.ι.base = (Set.range iZ.base)ᶜ ∧ topologicalKrullDim Z ≤ ((0 : ℕ) : WithBot ℕ∞) := by
  have hAff_irr : IrreducibleSpace (Spec (.of (Polynomial K))) := inferInstance
  have hAff_noeth : TopologicalSpace.NoetherianSpace (Spec (.of (Polynomial K))) := inferInstance
  have hC_irr : IrreducibleSpace C := ι.isOpenEmbedding.irreducibleSpace
  have hC_noeth : TopologicalSpace.NoetherianSpace C :=
    ι.isOpenEmbedding.isInducing.noetherianSpace
  have hdim_aff : topologicalKrullDim (Spec (.of (Polynomial K))) ≤ ((1 : ℕ) : WithBot ℕ∞) := by
    have hK : ringKrullDim (Polynomial K) = 1 := by
      rw [Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]; norm_num
    rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim] at hK
    exact hK.le
  have hdimC : topologicalKrullDim C ≤ ((1 : ℕ) : WithBot ℕ∞) :=
    ι.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans hdim_aff
  obtain ⟨Zc, iC, hiC, hrange⟩ := exists_isClosedImmersion_range_eq ((U : Set C)ᶜ)
    U.isOpen.isClosed_compl
  have : IsClosedImmersion iC := hiC
  have hUne : (U : Set C).Nonempty := ⟨(Classical.arbitrary U).1, (Classical.arbitrary U).2⟩
  have hint : interior ((U : Set C)ᶜ) = ∅ := by
    rw [interior_compl, (U.isOpen.dense hUne).closure_eq, Set.compl_univ]
  have hlt := topologicalKrullDim_lt_of_isClosed_of_interior_eq_empty U.isOpen.isClosed_compl
    hint hdimC iC.isEmbedding.isInducing hrange.le
  have hdimZ : topologicalKrullDim Zc ≤ ((0 : ℕ) : WithBot ℕ∞) := by
    rcases hZ : topologicalKrullDim Zc with _ | y
    · exact bot_le
    · rw [hZ] at hlt
      have h0 : (y : WithBot ℕ∞) < ((1 : ℕ) : WithBot ℕ∞) := hlt
      have h1 : y < ((0 : ℕ) : ℕ∞) + 1 := by exact_mod_cast WithBot.coe_lt_coe.1 h0
      exact WithBot.coe_le_coe.2 (Order.le_of_lt_add_one h1)
  have hiU : Set.range U.ι.base = (Set.range iC.base)ᶜ := by
    rw [hrange, compl_compl, Scheme.Opens.range_ι]
  exact ⟨Zc, iC, hiC, hiU, hdimZ⟩

/-- **`H²_c` on an open curve `C ⊆ Spec K[X]` is detected on any nonempty open `U ⊆ C`**. -/
private lemma isZero_Hc2_open_affineLine_of_dense_open
    (K : Type) [Field K] [IsAlgClosed K]
    {C : Scheme.{0}} (ι : C ⟶ Spec (.of (Polynomial K))) [IsOpenImmersion ι] [Nonempty C]
    (g : C ⟶ Spec (.of K))
    [LocallyOfFiniteType g] [QuasiCompact g] [IsSeparated g]
    (jc : CompactificationOf (Over.mk g))
    (U : C.Opens) [Nonempty U] [QuasiCompact U.ι]
    (F : EtaleModules.{0, 0} (ZMod 3) C)
    (hU : IsZero ((compactlySupportedCohomologyGroup.{0, 0} K (U.ι ≫ g) (jc.restrictOpen U.ι)
      (ZMod 3) 2).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj
        ((etaleModuleInverseImage.{0, 0} (ZMod 3) U.ι).obj F)))) :
    IsZero ((compactlySupportedCohomologyGroup.{0, 0} K g jc (ZMod 3) 2).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj F)) := by
  have : CompactSpace jc.space := ⟨by
    simpa using QuasiCompact.isCompact_preimage (f := jc.toBase) Set.univ isOpen_univ
      isCompact_univ⟩
  have : IsLocallyNoetherian jc.space := LocallyOfFiniteType.isLocallyNoetherian jc.toBase
  have : IsNoetherian jc.space := ⟨⟩
  obtain ⟨Zc, iC, hiC, hiU, hdimZ⟩ := exists_zeroDim_closed_complement_affineLineOpen K ι U
  have : IsClosedImmersion iC := hiC
  have hbij := bijective_ext_extensionByZero_counit_of_closed (ℓ := 3) jc U iC hiU 0 hdimZ F 2
    (by omega)
  have hsubU : Subsingleton (Ext (Stacks.Cohomology.GlobalSections.constantModuleSheaf.{0} (ZMod 3)
      jc.space.smallEtaleTopology)
      ((etaleModuleExtensionByZero.{0, 0} (ZMod 3) (U.ι ≫ jc.immersion)).obj
        ((etaleModuleInverseImage.{0, 0} (ZMod 3) U.ι).obj F)) 2) :=
    (isZero_Hc_single_iff_subsingleton_ext K (U.ι ≫ g) (jc.restrictOpen U.ι) _ 2).mp hU
  let e1 : (etaleModuleExtensionByZero.{0, 0} (ZMod 3) (U.ι ≫ jc.immersion)).obj
        ((etaleModuleInverseImage.{0, 0} (ZMod 3) U.ι).obj F) ≅
      (etaleModuleExtensionByZero.{0, 0} (ZMod 3) jc.immersion).obj
        ((etaleModuleExtensionByZeroOfRestriction.{0, 0} (ZMod 3) U.ι).obj F) :=
    (etaleModuleExtensionByZeroCompIso (ZMod 3) U.ι jc.immersion).app _ ≪≫
      (etaleModuleExtensionByZero.{0, 0} (ZMod 3) jc.immersion).mapIso
        ((etaleModuleExtensionByZero.{0, 0} (ZMod 3) U.ι).mapIso
          ((etaleModuleInverseImageRestrictionIso.{0, 0} (ZMod 3) U.ι).app F))
  have hsubU' : Subsingleton (Ext (Stacks.EtaleCohomology.ExtensionTorsor.unitSheaf (X := jc.space) 3)
      ((etaleModuleExtensionByZero.{0, 0} (ZMod 3) jc.immersion).obj
        ((etaleModuleExtensionByZeroOfRestriction.{0, 0} (ZMod 3) U.ι).obj F)) 2) :=
    Stacks.CohomologyVanishing.subsingleton_ext_of_iso_target e1 2 hsubU
  have hsubC : Subsingleton (Ext (Stacks.Cohomology.GlobalSections.constantModuleSheaf.{0} (ZMod 3)
      jc.space.smallEtaleTopology)
      ((etaleModuleExtensionByZero.{0, 0} (ZMod 3) jc.immersion).obj F) 2) :=
    @Function.Surjective.subsingleton _ _ _ hsubU' hbij.2
  exact (isZero_Hc_single_iff_subsingleton_ext K g jc F 2).mpr hsubC

/-- **Finite-skyscraper vanishing (`H^q_c(C, F) = 0` for all `q ≥ 1`)**: if `F` on a nonempty open
`C ⊆ Spec K[X]` restricts to `0` on some nonempty open `U ⊆ C`, then `H^q_c(C, F) = 0` for all
`q : ℤ` with `1 ≤ q`. -/
private lemma isZero_Hc_ge_one_of_finite_support
    (K : Type) [Field K] [IsAlgClosed K]
    {C : Scheme.{0}} (ι : C ⟶ Spec (.of (Polynomial K))) [IsOpenImmersion ι] [Nonempty C]
    (g : C ⟶ Spec (.of K))
    [LocallyOfFiniteType g] [QuasiCompact g] [IsSeparated g]
    (jc : CompactificationOf (Over.mk g))
    (U : C.Opens) [Nonempty U]
    (F : EtaleModules.{0, 0} (ZMod 3) C)
    (hFU : IsZero ((etaleModuleInverseImage.{0, 0} (ZMod 3) U.ι).obj F))
    (q : ℤ) (hq : 1 ≤ q) :
    IsZero ((compactlySupportedCohomologyGroup.{0, 0} K g jc (ZMod 3) q).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj F)) := by
  have : CompactSpace jc.space := ⟨by
    simpa using QuasiCompact.isCompact_preimage (f := jc.toBase) Set.univ isOpen_univ
      isCompact_univ⟩
  have : IsLocallyNoetherian jc.space := LocallyOfFiniteType.isLocallyNoetherian jc.toBase
  have : IsNoetherian jc.space := ⟨⟩
  obtain ⟨Zc, iC, hiC, hiU, hdimZ⟩ := exists_zeroDim_closed_complement_affineLineOpen K ι U
  have : IsClosedImmersion iC := hiC
  obtain ⟨h, hS⟩ := shortExact_etaleModuleExtensionByZero_directImage (ZMod 3) iC U.ι hiU F
  -- Since `U.ι⁻¹ F = 0`, `U_! U_res F = 0`, hence `F ≅ iC_* (iC⁻¹ F)`!
  have hzero1 : IsZero ((etaleModuleExtensionByZeroOfRestriction.{0, 0} (ZMod 3) U.ι).obj F) := by
    have hres : IsZero ((etaleModuleRestriction.{0, 0} (ZMod 3) U.ι).obj F) :=
      hFU.of_iso ((etaleModuleInverseImageRestrictionIso.{0, 0} (ZMod 3) U.ι).app F).symm
    exact (etaleModuleExtensionByZero.{0, 0} (ZMod 3) U.ι).map_isZero hres
  have hiso_g : IsIso (ShortComplex.mk
      ((etaleModuleExtensionByZeroAdj.{0, 0} (ZMod 3) U.ι).counit.app F)
      ((etaleModuleInverseImageAdj.{0, 0} (ZMod 3) iC).unit.app F) h).g :=
    hS.isIso_g_iff.mpr hzero1
  let eF : F ≅ (etaleModuleDirectImage.{0, 0} (ZMod 3) iC).obj
      ((etaleModuleInverseImage.{0, 0} (ZMod 3) iC).obj F) :=
    @asIso _ _ _ _ ((etaleModuleInverseImageAdj.{0, 0} (ZMod 3) iC).unit.app F) hiso_g
  let n : ℕ := q.toNat
  have hnq : (n : ℤ) = q := Int.toNat_of_nonneg (by omega)
  have hn1 : 2 * 0 < n := by omega
  have hsubZ := subsingleton_ext_extensionByZero_directImage_of_closed (ℓ := 3) jc iC 0 hdimZ
    ((etaleModuleInverseImage.{0, 0} (ZMod 3) iC).obj F) n hn1
  have hsubF : Subsingleton (Ext (Stacks.Cohomology.GlobalSections.constantModuleSheaf.{0} (ZMod 3)
      jc.space.smallEtaleTopology)
      ((etaleModuleExtensionByZero.{0, 0} (ZMod 3) jc.immersion).obj F) n) :=
    Stacks.CohomologyVanishing.subsingleton_ext_of_iso_target
      ((etaleModuleExtensionByZero.{0, 0} (ZMod 3) jc.immersion).mapIso eF).symm n hsubZ
  rw [← hnq]
  exact (isZero_Hc_single_iff_subsingleton_ext K g jc F n).mpr hsubF

/-- On an irreducible, geometrically unibranch scheme `C`, a morphism `φ : N ⟶ const(E)` from a
finite-type locally constant sheaf `N` to a constant sheaf vanishes as soon as its pullback to a
single geometric point `x : GeometricPoint C` vanishes. -/
private lemma eq_zero_hom_const_of_inverseImage_geometricPoint_eq_zero
    {C : Scheme.{0}} [IrreducibleSpace C] (hC : IsGeometricallyUnibranch C)
    (N : EtaleModules.{0, 0} (ZMod 3) C)
    (hN : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (ZMod 3) C.smallEtaleTopology N)
    (E : ModuleCat.{1} (ZMod 3)) (x : GeometricPoint C)
    (φ : N ⟶ (constantSheaf C.smallEtaleTopology (ModuleCat.{1} (ZMod 3))).obj E)
    (hφ : (etaleModuleInverseImage.{0, 0} (ZMod 3) x.hom).map φ = 0) :
    φ = 0 := by
  have : Nonempty C := IrreducibleSpace.toNonempty
  have : ConnectedSpace C :=
    connectedSpace_iff_univ.2 (IrreducibleSpace.isIrreducible_univ C).isConnected
  obtain ⟨A, M, _, ⟨e⟩⟩ := trivializedByPointedGaloisCovers hC x (ZMod 3) N hN
  let G := A.etaleGaloisCovering hC
  let W : C.Etale := G.cover
  have : IrreducibleSpace W.left := G.irreducibleSpace
  have : IrreducibleSpace (Spec (.of x.residueField)) := inferInstance
  refine G.hom_ext e ?_
  -- Lift `x.hom : Spec Ω ⟶ C` to `w : Spec Ω ⟶ W.left` via `A.pt`.
  let w : Spec (.of x.residueField) ⟶ W.left := A.pt.1
  have hw : w ≫ W.hom = x.hom := A.pt.2
  -- Show `φ.hom.app (op W) = 0` by checking every `σ ∈ N(W)` pulls back to `0` at `x`.
  ext σ
  have hbW := Scheme.bijective_toSheafify_const_app_of_irreducibleSpace (ZMod 3) E W
  obtain ⟨e₀, he₀⟩ := hbW.2 (φ.hom.app (op W) σ)
  suffices h0 : e₀ = 0 by
    change φ.hom.app (op W) σ = 0
    rw [← he₀, h0, map_zero]
    rfl
  -- Compare pullback along `x.hom` with sections over `(W, w)` using `smallEtaleSectionsPullbackAb`
  -- via the counit/unit of `x.hom⁻¹ ⊣ x.hom_*`.
  let W_et : (Spec (.of x.residueField)).Etale := Scheme.Etale.mk (𝟙 _)
  let fW : W_et ⟶ (smallEtaleBaseChange x.hom).obj W :=
    MorphismProperty.Over.homMk (pullback.lift w (𝟙 _) (by simpa [W_et] using hw))
      (pullback.lift_snd _ _ _)
  -- The unit `η : F ⟶ x.hom_* (x.hom⁻¹ F)` at `W` composed with restriction along `fW` gives a
  -- natural map `F(W) ⟶ (x.hom⁻¹ F)(Spec Ω)`.
  let evalF : ∀ F : EtaleModules.{0, 0} (ZMod 3) C,
      F.obj.obj (op W) ⟶ ((etaleModuleInverseImage.{0, 0} (ZMod 3) x.hom).obj F).obj.obj (op W_et) :=
    fun F => ((etaleModuleInverseImageAdj.{0, 0} (ZMod 3) x.hom).unit.app F).hom.app (op W) ≫
      ((etaleModuleInverseImage.{0, 0} (ZMod 3) x.hom).obj F).obj.map fW.op
  have hnat : φ.hom.app (op W) ≫ evalF ((constantSheaf C.smallEtaleTopology _).obj E) =
      evalF N ≫ ((etaleModuleInverseImage.{0, 0} (ZMod 3) x.hom).map φ).hom.app (op W_et) := by
    have h1 := congrArg (fun α => α.hom.app (op W))
      ((etaleModuleInverseImageAdj.{0, 0} (ZMod 3) x.hom).unit.naturality φ)
    have h2 := ((etaleModuleInverseImage.{0, 0} (ZMod 3) x.hom).map φ).hom.naturality fW.op
    ext s
    have h1s := ConcreteCategory.congr_hom h1 s
    have h2s := ConcreteCategory.congr_hom h2
      (((etaleModuleInverseImageAdj.{0, 0} (ZMod 3) x.hom).unit.app N).hom.app (op W) s)
    let F_C := (constantSheaf C.smallEtaleTopology (ModuleCat.{1} (ZMod 3))).obj E
    change ((etaleModuleInverseImage.{0, 0} (ZMod 3) x.hom).obj F_C).obj.map fW.op
        (((etaleModuleInverseImageAdj.{0, 0} (ZMod 3) x.hom).unit.app F_C).hom.app (op W)
          (φ.hom.app (op W) s)) =
      ((etaleModuleInverseImage.{0, 0} (ZMod 3) x.hom).map φ).hom.app (op W_et)
        (((etaleModuleInverseImage.{0, 0} (ZMod 3) x.hom).obj N).obj.map fW.op
          (((etaleModuleInverseImageAdj.{0, 0} (ZMod 3) x.hom).unit.app N).hom.app (op W) s))
    have h1s' : ((etaleModuleInverseImageAdj.{0, 0} (ZMod 3) x.hom).unit.app F_C).hom.app (op W)
          (φ.hom.app (op W) s) =
        ((etaleModuleInverseImage.{0, 0} (ZMod 3) x.hom).map φ).hom.app
          (op ((smallEtaleBaseChange x.hom).obj W))
          (((etaleModuleInverseImageAdj.{0, 0} (ZMod 3) x.hom).unit.app N).hom.app (op W) s) :=
      h1s
    rw [h1s']
    exact h2s.symm
  have heval0 : evalF ((constantSheaf C.smallEtaleTopology _).obj E) (φ.hom.app (op W) σ) = 0 := by
    have h := ConcreteCategory.congr_hom hnat σ
    rw [hφ] at h
    simpa using h
  -- Construct an explicit morphism `β' : x.hom⁻¹ (const_C E) ⟶ const_Ω E` whose composition with
  -- `toSheafify_W ≫ evalF (const_C E)` is `toSheafify_{Spec Ω}`!
  let F_C := (constantSheaf C.smallEtaleTopology (ModuleCat.{1} (ZMod 3))).obj E
  let F_Ω := (constantSheaf (Spec (.of x.residueField)).smallEtaleTopology
    (ModuleCat.{1} (ZMod 3))).obj E
  let preToΩ : (Functor.const C.Etaleᵒᵖ).obj E ⟶
      ((etaleModuleDirectImage.{0, 0} (ZMod 3) x.hom).obj F_Ω).obj :=
    { app := fun V =>
        (toSheafify (Spec (.of x.residueField)).smallEtaleTopology
          ((Functor.const (Spec (.of x.residueField)).Etaleᵒᵖ).obj E)).app
            (op ((smallEtaleBaseChange x.hom).obj V.unop))
      naturality := fun _ _ f =>
        (Category.id_comp _).trans
          ((toSheafify (Spec (.of x.residueField)).smallEtaleTopology
            ((Functor.const (Spec (.of x.residueField)).Etaleᵒᵖ).obj E)).naturality
              ((smallEtaleBaseChange x.hom).map f.unop).op) }
  let β : F_C ⟶ (etaleModuleDirectImage.{0, 0} (ZMod 3) x.hom).obj F_Ω :=
    ((sheafificationAdjunction C.smallEtaleTopology (ModuleCat.{1} (ZMod 3))).homEquiv
      ((Functor.const C.Etaleᵒᵖ).obj E)
      ((etaleModuleDirectImage.{0, 0} (ZMod 3) x.hom).obj F_Ω)).symm preToΩ
  let β' : (etaleModuleInverseImage.{0, 0} (ZMod 3) x.hom).obj F_C ⟶ F_Ω :=
    ((etaleModuleInverseImageAdj.{0, 0} (ZMod 3) x.hom).homEquiv F_C F_Ω).symm β
  have hβ_app : (toSheafify C.smallEtaleTopology ((Functor.const C.Etaleᵒᵖ).obj E)).app (op W) ≫
      β.hom.app (op W) = preToΩ.app (op W) :=
    congrArg (fun τ => τ.app (op W))
      (((sheafificationAdjunction C.smallEtaleTopology (ModuleCat.{1} (ZMod 3))).homEquiv
        ((Functor.const C.Etaleᵒᵖ).obj E)
        ((etaleModuleDirectImage.{0, 0} (ZMod 3) x.hom).obj F_Ω)).apply_symm_apply preToΩ)
  have hβ'_unit : ((etaleModuleInverseImageAdj.{0, 0} (ZMod 3) x.hom).unit.app F_C).hom.app (op W) ≫
      β'.hom.app (op ((smallEtaleBaseChange x.hom).obj W)) = β.hom.app (op W) := by
    have h := congrArg (fun α => α.hom.app (op W))
      (((etaleModuleInverseImageAdj.{0, 0} (ZMod 3) x.hom).homEquiv F_C F_Ω).apply_symm_apply β)
    exact h
  have hconst_comm : β'.hom.app (op W_et) (evalF F_C
      ((toSheafify C.smallEtaleTopology ((Functor.const C.Etaleᵒᵖ).obj E)).app (op W) e₀)) =
      (toSheafify (Spec (.of x.residueField)).smallEtaleTopology
        ((Functor.const (Spec (.of x.residueField)).Etaleᵒᵖ).obj E)).app (op W_et) e₀ := by
    have hstep1 : β'.hom.app (op W_et)
        (((etaleModuleInverseImage.{0, 0} (ZMod 3) x.hom).obj F_C).obj.map fW.op
          (((etaleModuleInverseImageAdj.{0, 0} (ZMod 3) x.hom).unit.app F_C).hom.app (op W)
            ((toSheafify C.smallEtaleTopology ((Functor.const C.Etaleᵒᵖ).obj E)).app (op W) e₀))) =
        F_Ω.obj.map fW.op (β'.hom.app (op ((smallEtaleBaseChange x.hom).obj W))
          (((etaleModuleInverseImageAdj.{0, 0} (ZMod 3) x.hom).unit.app F_C).hom.app (op W)
            ((toSheafify C.smallEtaleTopology ((Functor.const C.Etaleᵒᵖ).obj E)).app (op W) e₀))) :=
      ConcreteCategory.congr_hom (β'.hom.naturality fW.op) _
    have hstep2 : β'.hom.app (op ((smallEtaleBaseChange x.hom).obj W))
        (((etaleModuleInverseImageAdj.{0, 0} (ZMod 3) x.hom).unit.app F_C).hom.app (op W)
          ((toSheafify C.smallEtaleTopology ((Functor.const C.Etaleᵒᵖ).obj E)).app (op W) e₀)) =
        β.hom.app (op W)
          ((toSheafify C.smallEtaleTopology ((Functor.const C.Etaleᵒᵖ).obj E)).app (op W) e₀) :=
      ConcreteCategory.congr_hom hβ'_unit _
    have hstep3 : β.hom.app (op W)
        ((toSheafify C.smallEtaleTopology ((Functor.const C.Etaleᵒᵖ).obj E)).app (op W) e₀) =
        (toSheafify (Spec (.of x.residueField)).smallEtaleTopology
          ((Functor.const (Spec (.of x.residueField)).Etaleᵒᵖ).obj E)).app
          (op ((smallEtaleBaseChange x.hom).obj W)) e₀ :=
      ConcreteCategory.congr_hom hβ_app e₀
    have hstep4 : F_Ω.obj.map fW.op
        ((toSheafify (Spec (.of x.residueField)).smallEtaleTopology
          ((Functor.const (Spec (.of x.residueField)).Etaleᵒᵖ).obj E)).app
          (op ((smallEtaleBaseChange x.hom).obj W)) e₀) =
        (toSheafify (Spec (.of x.residueField)).smallEtaleTopology
          ((Functor.const (Spec (.of x.residueField)).Etaleᵒᵖ).obj E)).app (op W_et) e₀ :=
      (ConcreteCategory.congr_hom
        ((toSheafify (Spec (.of x.residueField)).smallEtaleTopology
          ((Functor.const (Spec (.of x.residueField)).Etaleᵒᵖ).obj E)).naturality fW.op) e₀).symm
    exact hstep1.trans ((congrArg (F_Ω.obj.map fW.op) (hstep2.trans hstep3)).trans hstep4)
  have : IrreducibleSpace W_et.left :=
    inferInstanceAs (IrreducibleSpace (Spec (.of x.residueField)))
  have hbΩ := Scheme.bijective_toSheafify_const_app_of_irreducibleSpace (ZMod 3) E W_et
  apply hbΩ.1
  rw [map_zero, ← hconst_comm, he₀, heval0, map_zero]
  rfl

/-- **Strict henselization of `𝔸¹_K = Spec K[X]` at a closed point `t₀ : K`**: the étale local ring
`R_sh` is a DVR domain, and the image `π_sh` of `X - C t₀` is a uniformizer (hence irreducible and
prime), not dividing the image of any polynomial `p ∈ K[X]` with `p(t₀) ≠ 0`. -/
private lemma etaleLocalRing_affineLine_dvr_uniformizer
    (K : Type) [Field K] [IsAlgClosed K]
    (B : BigEtaleSite.{0}) (hA : B.Contains (Spec (.of (Polynomial K)))) (t₀ : K) :
    let s : GeometricPoint (Spec (.of (Polynomial K))) :=
      ⟨K, Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom t₀))⟩
    let R_sh := etaleLocalRing B (Spec (.of (Polynomial K))) hA s
    let ρ_sh : Polynomial K →+* R_sh :=
      (Scheme.Spec.preimage (strictHenselizationToBase B (Spec (.of (Polynomial K))) hA s)).unop.hom
    ∃ (_ : IsDomain R_sh) (_ : IsDiscreteValuationRing R_sh),
      Prime (ρ_sh (Polynomial.X - Polynomial.C t₀)) ∧
      (∀ x : R_sh, x ≠ 0 → ∃ (n : ℕ) (y : R_sh),
        x = (ρ_sh (Polynomial.X - Polynomial.C t₀)) ^ n * y ∧
          ¬ ρ_sh (Polynomial.X - Polynomial.C t₀) ∣ y) ∧
      (∀ p : Polynomial K, Polynomial.eval t₀ p ≠ 0 →
        ¬ ρ_sh (Polynomial.X - Polynomial.C t₀) ∣ ρ_sh p) := by
  intro s R_sh ρ_sh
  set x : Spec (.of (Polynomial K)) := s.hom (IsLocalRing.closedPoint s.residueField)
  have hx_prime : x.asIdeal.IsPrime := x.isPrime
  have hx_ideal : x.asIdeal = Ideal.span {Polynomial.X - Polynomial.C t₀} := by
    ext p
    have hmem : p ∈ x.asIdeal ↔ Polynomial.eval t₀ p = 0 := by
      change p ∈ Ideal.comap (Polynomial.evalRingHom t₀) (IsLocalRing.maximalIdeal K) ↔ _
      rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_ne_zero,
        not_not]
      rfl
    rw [hmem, Ideal.mem_span_singleton, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
  -- `O_x ≃+* Localization.AtPrime x.asIdeal` is a Noetherian DVR domain!
  let eStalk : Localization.AtPrime x.asIdeal ≃+*
      ↑((Spec (.of (Polynomial K))).presheaf.stalk x) :=
    (Spec.stalkIso (.of (Polynomial K)) x).symm.commRingCatIsoToRingEquiv
  have hLoc_dom : IsDomain (Localization.AtPrime x.asIdeal) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (Localization.AtPrime x.asIdeal)
      (M := x.asIdeal.primeCompl)
      (le_nonZeroDivisors_of_noZeroDivisors fun h0 => h0 (Ideal.zero_mem x.asIdeal))
  have hLoc_pid : IsPrincipalIdealRing (Localization.AtPrime x.asIdeal) := ⟨fun I => by
    obtain ⟨a, ha⟩ := IsPrincipalIdealRing.principal (Ideal.under (Polynomial K) I)
    refine ⟨algebraMap (Polynomial K) (Localization.AtPrime x.asIdeal) a, ?_⟩
    have hmu := IsLocalization.map_under x.asIdeal.primeCompl (Localization.AtPrime x.asIdeal) I
    rw [← hmu]
    change Ideal.map (algebraMap (Polynomial K) (Localization.AtPrime x.asIdeal))
        (Ideal.under (Polynomial K) I) = _
    rw [ha, Ideal.map_span, Set.image_singleton]⟩
  have hLoc_noeth : IsNoetherianRing (Localization.AtPrime x.asIdeal) :=
    IsLocalization.isNoetherianRing x.asIdeal.primeCompl (Localization.AtPrime x.asIdeal)
      (inferInstanceAs (IsNoetherianRing (Polynomial K)))
  have hLoc_max_span : IsLocalRing.maximalIdeal (Localization.AtPrime x.asIdeal) =
      Ideal.span {(algebraMap (Polynomial K) (Localization.AtPrime x.asIdeal)
        (Polynomial.X - Polynomial.C t₀))} := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal x.asIdeal (Localization.AtPrime x.asIdeal)]
    conv_lhs => arg 2; rw [hx_ideal]
    rw [Ideal.map_span, Set.image_singleton]
  have hLoc_max_ne : IsLocalRing.maximalIdeal (Localization.AtPrime x.asIdeal) ≠ ⊥ := by
    rw [hLoc_max_span, Submodule.ne_bot_iff]
    refine ⟨algebraMap (Polynomial K) (Localization.AtPrime x.asIdeal) (Polynomial.X - Polynomial.C t₀),
      Ideal.subset_span rfl, ?_⟩
    intro h0
    have hinj : Function.Injective (algebraMap (Polynomial K) (Localization.AtPrime x.asIdeal)) :=
      IsLocalization.injective (M := x.asIdeal.primeCompl) (Localization.AtPrime x.asIdeal)
        (le_nonZeroDivisors_of_noZeroDivisors fun h => h (Ideal.zero_mem x.asIdeal))
    exact Polynomial.X_sub_C_ne_zero t₀ (hinj (h0.trans (map_zero _).symm))
  have hLoc_dvr : IsDiscreteValuationRing (Localization.AtPrime x.asIdeal) :=
    IsDiscreteValuationRing.mk hLoc_max_ne
  have hOx_dom : IsDomain ↑((Spec (.of (Polynomial K))).presheaf.stalk x) :=
    eStalk.symm.toMulEquiv.isDomain _
  have hOx_noeth : IsNoetherianRing ↑((Spec (.of (Polynomial K))).presheaf.stalk x) :=
    isNoetherianRing_of_ringEquiv (Localization.AtPrime x.asIdeal) eStalk
  have hOx_dvr : IsDiscreteValuationRing ↑((Spec (.of (Polynomial K))).presheaf.stalk x) :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing eStalk
  obtain ⟨hRsh_dom, hRsh_dvr⟩ :=
    isDomain_and_isDiscreteValuationRing_etaleLocalRing B (Spec (.of (Polynomial K))) hA s
  -- Identify `ρ_sh` with `K[X] → O_x → R_sh`!
  have hρ_eq : ∀ p : Polynomial K, ρ_sh p =
      structureSheafStalkFromLocalRing B (Spec (.of (Polynomial K))) hA s
        (eStalk (algebraMap (Polynomial K) (Localization.AtPrime x.asIdeal) p)) := fun p => by
    have hcomp : strictHenselizationToBase B (Spec (.of (Polynomial K))) hA s =
        Spec.map (CommRingCat.ofHom
          (structureSheafStalkFromLocalRing B (Spec (.of (Polynomial K))) hA s)) ≫
          (Spec (.of (Polynomial K))).fromSpecStalk x := rfl
    have hpre : Scheme.Spec.preimage (strictHenselizationToBase B (Spec (.of (Polynomial K))) hA s) =
        ((Scheme.ΓSpecIso (.of (Polynomial K))).inv ≫
          (Spec (.of (Polynomial K))).presheaf.germ ⊤ x trivial ≫
          CommRingCat.ofHom
            (structureSheafStalkFromLocalRing B (Spec (.of (Polynomial K))) hA s)).op := by
      apply Scheme.Spec.map_injective
      rw [Scheme.Spec.map_preimage, hcomp, Spec.fromSpecStalk_eq]
      change Spec.map _ ≫ Spec.map _ = Spec.map _
      rw [← Spec.map_comp, Category.assoc]
      rfl
    have hp := congrArg (fun f => f.unop.hom p) hpre
    refine hp.trans ?_
    change structureSheafStalkFromLocalRing B (Spec (.of (Polynomial K))) hA s
        (((Scheme.ΓSpecIso (.of (Polynomial K))).inv ≫
          (Spec (.of (Polynomial K))).presheaf.germ ⊤ x trivial).hom p) = _
    congr 1
    let _ : Algebra (Polynomial K) ↑((structurePresheafInCommRingCat (Polynomial K)).stalk x) :=
      StructureSheaf.stalkAlgebra (Polynomial K) x
    exact ((StructureSheaf.stalkIso (Polynomial K) x).commutes p).symm
  -- Transfer the maximal ideal generator `X - C t₀` along `eStalk` and `indEtale_etaleLocalRing`!
  have hOx_max : IsLocalRing.maximalIdeal ↑((Spec (.of (Polynomial K))).presheaf.stalk x) =
      Ideal.span {(eStalk (algebraMap (Polynomial K) (Localization.AtPrime x.asIdeal)
        (Polynomial.X - Polynomial.C t₀)))} := by
    rw [← IsLocalRing.map_maximalIdeal_of_surjective eStalk.toRingHom eStalk.surjective,
      hLoc_max_span, Ideal.map_span, Set.image_singleton]
    rfl
  have hRsh_max : IsLocalRing.maximalIdeal R_sh =
      Ideal.span {(ρ_sh (Polynomial.X - Polynomial.C t₀))} := by
    let _ : Algebra ↑((Spec (.of (Polynomial K))).presheaf.stalk
        (s.hom (IsLocalRing.closedPoint s.residueField)))
        ↑(etaleLocalRing B (Spec (.of (Polynomial K))) hA s) :=
      etaleLocalRingAlgebra B (Spec (.of (Polynomial K))) hA s
    have _ : IsLocalHom (algebraMap ↑((Spec (.of (Polynomial K))).presheaf.stalk
        (s.hom (IsLocalRing.closedPoint s.residueField)))
        ↑(etaleLocalRing B (Spec (.of (Polynomial K))) hA s)) :=
      isLocalHom_algebraMap_etaleLocalRing B (Spec (.of (Polynomial K))) hA s
    have hmap := CommAlgCat.map_maximalIdeal_of_ind_etale
      (StacksDraft.indEtale_iff.mp (indEtale_etaleLocalRing B (Spec (.of (Polynomial K))) hA s))
    rw [← hmap, show IsLocalRing.maximalIdeal ↑((Spec (.of (Polynomial K))).presheaf.stalk
        (s.hom (IsLocalRing.closedPoint s.residueField))) = _ from hOx_max,
      Ideal.map_span, Set.image_singleton]
    rw [hρ_eq (Polynomial.X - Polynomial.C t₀)]
    rfl
  have hπ_irred : Irreducible (ρ_sh (Polynomial.X - Polynomial.C t₀)) :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr hRsh_max
  have hπ_prime : Prime (ρ_sh (Polynomial.X - Polynomial.C t₀)) := hπ_irred.prime
  refine ⟨hRsh_dom, hRsh_dvr, hπ_prime, fun z hz => ?_, fun p hp hdvd => ?_⟩
  · obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hz hπ_irred
    refine ⟨n, (u : R_sh), by rw [hu, mul_comm], fun h => ?_⟩
    exact hπ_irred.not_isUnit (isUnit_of_dvd_unit h u.isUnit)
  · -- If `p(t₀) ≠ 0`, then `p ∉ x.asIdeal`, so its image in `Localization.AtPrime x.asIdeal` is a unit,
    -- hence `ρ_sh p` is a unit, contradicting `π_sh ∣ ρ_sh p`!
    have hp_not_mem : p ∉ x.asIdeal := by
      rw [hx_ideal, Ideal.mem_span_singleton, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
      exact hp
    have hu_loc : IsUnit (algebraMap (Polynomial K) (Localization.AtPrime x.asIdeal) p) :=
      IsLocalization.map_units (Localization.AtPrime x.asIdeal)
        (⟨p, hp_not_mem⟩ : x.asIdeal.primeCompl)
    have hu_sh : IsUnit (ρ_sh p) := by
      rw [hρ_eq p]
      exact (hu_loc.map eStalk.toRingHom).map
        (structureSheafStalkFromLocalRing B (Spec (.of (Polynomial K))) hA s)
    exact hπ_irred.not_isUnit (isUnit_of_dvd_unit hdvd hu_sh)

/-- Auxiliary natural iso between `etaleAbelianInverseImage g` and `smallEtalePullbackAb g`. -/
private def etaleAbelianInverseImageIsoSmallEtalePullbackAb {X Y : Scheme.{0}} (g : Y ⟶ X) :
    etaleAbelianInverseImage.{0, 0} g ≅ smallEtalePullbackAb g :=
  (etaleAbelianInverseImageDirectImageAdj.{0, 0} g).leftAdjointUniq (smallEtaleAdjunctionAb g)

/-- **Curve `H²_c` vanishing for `M|_{B₀} ⊗ L_{base}` from surjective specialization at a simple
Artin–Schreier pole `t₀`**: if `M` on `Spec K[X]` is locally constant with finite values on a
nonempty open `U ⊆ B₀ ⊆ Spec K[X]`, `g_base` on `B₀` has a simple pole at `t₀`, and the
specialization map `M_{t₀} ⟶ M_{η̄}` (to the generic geometric point of `Spec 𝒪^{sh}_{𝔸¹, t₀}`)
is surjective, then `H²_c(B₀, M|_{B₀} ⊗ L_{g_base}) = 0`! -/
private lemma isZero_Hc2_curve_tensor_asSheaf_of_epi_sp
    (K : Type) [Field K] [CharP K 2] [IsAlgClosed K]
    (B : BigEtaleSite.{0}) (hA : B.Contains (Spec (.of (Polynomial K))))
    (t₀ : K)
    (f_base : Polynomial K) (hf_base : f_base ≠ 0)
    (g_base : Localization.Away f_base)
    [Algebra (ZMod 2) (Localization.Away f_base)]
    (hpole : ∃ (c u : Polynomial K), Polynomial.eval t₀ c ≠ 0 ∧ Polynomial.eval t₀ u ≠ 0 ∧
      algebraMap (Polynomial K) (Localization.Away f_base) ((Polynomial.X - Polynomial.C t₀) * c) *
        g_base =
      algebraMap (Polynomial K) (Localization.Away f_base) u)
    (U : (Spec (.of (Localization.Away f_base))).Opens) [Nonempty U]
    (M : EtaleModules.{0, 0} (ZMod 3) (Spec (.of (Polynomial K))))
    (hMU : Stacks.ConstantSheaf.IsLocallyConstantWith (ZMod 3) U.toScheme.smallEtaleTopology
      (fun E => Module.Finite (ZMod 3) E)
      ((etaleModuleInverseImage.{0, 0} (ZMod 3)
        (U.ι ≫ Spec.map (CommRingCat.ofHom (algebraMap (Polynomial K)
          (Localization.Away f_base))))).obj M))
    (hsp : let s : GeometricPoint (Spec (.of (Polynomial K))) :=
        ⟨K, Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom t₀))⟩
      let R_sh := etaleLocalRing B (Spec (.of (Polynomial K))) hA s
      let _ : IsDomain R_sh := (etaleLocalRing_affineLine_dvr_uniformizer K B hA t₀).choose
      let F := FractionRing R_sh
      let t : GeometricPoint (strictHenselization B (Spec (.of (Polynomial K))) hA s) :=
        ⟨AlgebraicClosure F, Spec.map (CommRingCat.ofHom
          ((algebraMap F (AlgebraicClosure F)).comp (algebraMap R_sh F)))⟩
      Epi ((smallEtaleSpecializationStalkAb B (Spec (.of (Polynomial K))) hA s t).app
        ((etaleModuleUnderlyingAbelian (Spec (.of (Polynomial K))) (ZMod 3)).obj M)))
    (jc : CompactificationOf (Over.mk
      (Spec.map (CommRingCat.ofHom (algebraMap K (Localization.Away f_base)))))) :
    let ι₀ : Spec (.of (Localization.Away f_base)) ⟶ Spec (.of (Polynomial K)) :=
      Spec.map (CommRingCat.ofHom (algebraMap (Polynomial K) (Localization.Away f_base)))
    IsZero ((compactlySupportedCohomologyGroup.{0, 0} K
      (Spec.map (CommRingCat.ofHom (algebraMap K (Localization.Away f_base)))) jc (ZMod 3) 2).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj
        ((etaleModuleInverseImage.{0, 0} (ZMod 3) ι₀).obj M ⊗ asSheafModN 3 g_base))) := by
  intro ι₀
  let B₀ : Scheme.{0} := Spec (.of (Localization.Away f_base))
  let gB₀ : B₀ ⟶ Spec (.of K) :=
    Spec.map (CommRingCat.ofHom (algebraMap K (Localization.Away f_base)))
  have : IsOpenImmersion ι₀ := AlgebraicGeometry.IsOpenImmersion.of_isLocalization f_base
  have hB₀_dom : IsDomain (Localization.Away f_base) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (Localization.Away f_base)
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hf_base))
  have hB₀_irr : IrreducibleSpace B₀ := inferInstance
  have hB₀_ne : Nonempty B₀ := IrreducibleSpace.toNonempty
  have hB₀_noeth : TopologicalSpace.NoetherianSpace B₀ :=
    ι₀.isOpenEmbedding.isInducing.noetherianSpace
  have hU_noeth : TopologicalSpace.NoetherianSpace U.toScheme :=
    U.ι.isOpenEmbedding.isInducing.noetherianSpace
  have hU_comp : CompactSpace U.toScheme := inferInstance
  have hU_qc : QuasiCompact U.ι := inferInstance
  have : IsOpenImmersion (U.ι ≫ ι₀) := inferInstance
  have hU_irr : IrreducibleSpace U.toScheme := (U.ι ≫ ι₀).isOpenEmbedding.irreducibleSpace
  -- Step 1: Reduce `H²_c(B₀, M|_{B₀} ⊗ L_{base}) = 0` to `H²_c(U, (M|_{B₀} ⊗ L_{base})|_U) = 0`.
  refine isZero_Hc2_open_affineLine_of_dense_open K ι₀ gB₀ jc U
    ((etaleModuleInverseImage.{0, 0} (ZMod 3) ι₀).obj M ⊗ asSheafModN 3 g_base) ?_
  -- Identify `(M|_{B₀} ⊗ L_{base})|_U ≅ M|_U ⊗ L_{base}|_U`.
  let ι' : U.toScheme ⟶ Spec (.of (Polynomial K)) := U.ι ≫ ι₀
  let MU : EtaleModules.{0, 0} (ZMod 3) U.toScheme :=
    (etaleModuleInverseImage.{0, 0} (ZMod 3) ι').obj M
  let LU : EtaleModules.{0, 0} (ZMod 3) U.toScheme :=
    (etaleModuleInverseImage.{0, 0} (ZMod 3) U.ι).obj (asSheafModN 3 g_base)
  let _ := etaleModuleInverseImageSheafPullbackMonoidal (ZMod 3) U.ι
  let eTens : (etaleModuleInverseImage.{0, 0} (ZMod 3) U.ι).obj
        ((etaleModuleInverseImage.{0, 0} (ZMod 3) ι₀).obj M ⊗ asSheafModN 3 g_base) ≅
      MU ⊗ LU :=
    (Functor.Monoidal.μIso (etaleModuleInverseImage.{0, 0} (ZMod 3) U.ι)
        ((etaleModuleInverseImage.{0, 0} (ZMod 3) ι₀).obj M) (asSheafModN 3 g_base)).symm ≪≫
      whiskerRightIso ((etaleModuleInverseImageCompIso.{0, 0} (ZMod 3) U.ι ι₀).app M).symm LU
  refine IsZero.of_iso ?_
    ((compactlySupportedCohomologyGroup.{0, 0} K (U.ι ≫ gB₀) (jc.restrictOpen U.ι) (ZMod 3) 2).mapIso
      ((DerivedCategory.Plus.singleFunctor _ 0).mapIso eTens))
  -- Step 2: Apply `isZero_Hc2_open_affineLine_of_hasNoConstantSimpleQuotient` on `U ⊆ Spec K[X]`!
  have hgU : ι' ≫ Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K))) = U.ι ≫ gB₀ := by
    change U.ι ≫ ι₀ ≫ Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K))) = U.ι ≫ gB₀
    refine congrArg (U.ι ≫ ·) ?_
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun c =>
      (IsScalarTower.algebraMap_apply K (Polynomial K) (Localization.Away f_base) c).symm))
  have hLU_lf : Stacks.ConstantSheaf.IsLocallyConstantWith (ZMod 3) U.toScheme.smallEtaleTopology
      (fun E => Module.Free (ZMod 3) E ∧ Module.Finite (ZMod 3) E) LU :=
    isLocallyConstantWith_inverseImage (ZMod 3) _ U.ι (isLocallyFreeFinite_asSheafModN3 g_base)
  have hN_fin : Stacks.ConstantSheaf.IsLocallyConstantWith (ZMod 3) U.toScheme.smallEtaleTopology
      (fun E => Module.Finite (ZMod 3) E) (MU ⊗ LU) := by
    refine isLocallyConstantWith_of_imp (ZMod 3) ?_
      (isLocallyConstantWith_tensor (ZMod 3) _ _ hMU hLU_lf)
    rintro E ⟨E₁, E₂, h₁, h₂, rfl⟩
    have := h₁; have := h₂.2
    exact inferInstanceAs (Module.Finite (ZMod 3) (TensorProduct (ZMod 3) E₁ E₂))
  refine isZero_Hc2_open_affineLine_of_hasNoConstantSimpleQuotient K ι' (U.ι ≫ gB₀) hgU
    (jc.restrictOpen U.ι) (MU ⊗ LU) hN_fin ?_
  -- Step 3: Prove `HasNoConstantSimpleQuotient (ZMod 3) (MU ⊗ LU)`!
  -- Set up the strict henselization `S_sh = Spec R_sh` at `t₀`, its function field `F`, and `Ω = F̄`.
  let s : GeometricPoint (Spec (.of (Polynomial K))) :=
    ⟨K, Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom t₀))⟩
  let R_sh := etaleLocalRing B (Spec (.of (Polynomial K))) hA s
  let S_sh := strictHenselization B (Spec (.of (Polynomial K))) hA s
  let p_sh : S_sh ⟶ Spec (.of (Polynomial K)) :=
    strictHenselizationToBase B (Spec (.of (Polynomial K))) hA s
  have hdvr_all := etaleLocalRing_affineLine_dvr_uniformizer K B hA t₀
  have hRsh_dom : IsDomain R_sh := hdvr_all.choose
  have hRsh_dvr : IsDiscreteValuationRing R_sh := hdvr_all.choose_spec.choose
  obtain ⟨hπ_prime, hπ_fac, hπ_ndvd⟩ := hdvr_all.choose_spec.choose_spec
  let ρ_sh : Polynomial K →+* R_sh := (Scheme.Spec.preimage p_sh).unop.hom
  let F := FractionRing R_sh
  let Ω := AlgebraicClosure F
  let : Algebra (ZMod 2) F := by
    have : CharP R_sh 2 := charP_of_injective_ringHom
      (ρ_sh.comp Polynomial.C).injective 2
    have : CharP F 2 := charP_of_injective_ringHom (IsFractionRing.injective R_sh F) 2
    exact algebraZMod2OfChar2 F F
  let : Algebra (ZMod 2) Ω := by
    have : CharP R_sh 2 := charP_of_injective_ringHom (ρ_sh.comp Polynomial.C).injective 2
    have : CharP F 2 := charP_of_injective_ringHom (IsFractionRing.injective R_sh F) 2
    have : CharP Ω 2 := charP_of_injective_ringHom (algebraMap F Ω).injective 2
    exact algebraZMod2OfChar2 Ω Ω
  let j_F : Spec (.of F) ⟶ S_sh := Spec.map (CommRingCat.ofHom (algebraMap R_sh F))
  let t_F : Spec (.of Ω) ⟶ Spec (.of F) := Spec.map (CommRingCat.ofHom (algebraMap F Ω))
  let t : GeometricPoint S_sh := ⟨Ω, t_F ≫ j_F⟩
  have ht_eq : t = ⟨Ω, Spec.map (CommRingCat.ofHom
      ((algebraMap F Ω).comp (algebraMap R_sh F)))⟩ := by
    dsimp only [t]
    congr 1
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    rfl
  -- Factor `j_F ≫ p_sh : Spec F ⟶ Spec K[X]` through the open immersion `ι' : U ↪ Spec K[X]`.
  have hbot_mem : p_sh (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R_sh) ∈ Set.range ι'.base := by
    have hUopen : IsOpen (Set.range ι'.base) := ι'.isOpenEmbedding.isOpen_range
    let V_open : (Spec (.of (Polynomial K))).Opens := ⟨Set.range ι'.base, hUopen⟩
    have hVne : (V_open : Set (Spec (.of (Polynomial K)))).Nonempty :=
      ⟨ι'.base (Classical.arbitrary U.toScheme), Classical.arbitrary _, rfl⟩
    exact strictHenselizationToBase_bot_mem B (Spec (.of (Polynomial K))) hA s V_open hVne
  have hF_range : Set.range (j_F ≫ p_sh).base ⊆ Set.range ι'.base := by
    rintro _ ⟨q, rfl⟩
    have hq_eq : j_F.base q = (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R_sh) :=
      PrimeSpectrum.ext (by
        have := q.isPrime
        have hbot : q.asIdeal = ⊥ := Ideal.eq_bot_of_prime q.asIdeal
        change Ideal.comap (algebraMap R_sh F) q.asIdeal = ⊥
        rw [hbot]
        exact Ideal.comap_bot_of_injective _ (IsFractionRing.injective R_sh F))
    change p_sh.base (j_F.base q) ∈ Set.range ι'.base
    rw [hq_eq]
    exact hbot_mem
  let η : Spec (.of F) ⟶ U.toScheme := IsOpenImmersion.lift ι' (j_F ≫ p_sh) hF_range
  have hη : η ≫ ι' = j_F ≫ p_sh := IsOpenImmersion.lift_fac ι' (j_F ≫ p_sh) hF_range
  let xU : GeometricPoint U.toScheme := ⟨Ω, t_F ≫ η⟩
  have hxU : xU.hom ≫ ι' = t.hom ≫ p_sh := by
    change (t_F ≫ η) ≫ ι' = (t_F ≫ j_F) ≫ p_sh
    rw [Category.assoc, hη, Category.assoc]
  -- Compute the pulled-back Artin–Schreier element `g_F : F` along `η ≫ U.ι : Spec F ⟶ B₀`.
  let toF : Localization.Away f_base →+* F := (Scheme.Spec.preimage (η ≫ U.ι)).unop.hom
  have htoF_alg : ∀ p : Polynomial K,
      toF (algebraMap (Polynomial K) (Localization.Away f_base) p) = algebraMap R_sh F (ρ_sh p) := by
    intro p
    have hspec : Spec.map (CommRingCat.ofHom toF) ≫ ι₀ = j_F ≫ p_sh := by
      have : Spec.map (CommRingCat.ofHom toF) = η ≫ U.ι := by
        simpa [toF] using Scheme.Spec.map_preimage (η ≫ U.ι)
      rw [this, Category.assoc]
      exact hη
    have hpre := congrArg (fun f => (Scheme.Spec.preimage f).unop.hom p) hspec
    have hL : (Scheme.Spec.preimage (Spec.map (CommRingCat.ofHom toF) ≫ ι₀)).unop.hom p =
        toF (algebraMap (Polynomial K) (Localization.Away f_base) p) := by
      have h1 : Spec.map (CommRingCat.ofHom toF) ≫ ι₀ =
          Scheme.Spec.map (CommRingCat.ofHom
            (toF.comp (algebraMap (Polynomial K) (Localization.Away f_base)))).op := by
        change Spec.map _ ≫ Spec.map _ = Spec.map _
        rw [← Spec.map_comp]; rfl
      rw [h1, Scheme.Spec.preimage_map]
      rfl
    have hR : (Scheme.Spec.preimage (j_F ≫ p_sh)).unop.hom p = algebraMap R_sh F (ρ_sh p) := by
      have h1 : p_sh = Spec.map (CommRingCat.ofHom ρ_sh) := (Scheme.Spec.map_preimage p_sh).symm
      have h2 : j_F ≫ p_sh = Scheme.Spec.map (CommRingCat.ofHom ((algebraMap R_sh F).comp ρ_sh)).op := by
        conv_lhs => rw [h1]
        change Spec.map _ ≫ Spec.map _ = Spec.map _
        rw [← Spec.map_comp]; rfl
      rw [h2, Scheme.Spec.preimage_map]
      rfl
    rw [← hL, ← hR, hpre]
  let g_F : F := toF g_base
  -- Show `g_F` has a simple pole at `π_sh`, hence `Spec (Ring (ZMod 2) g_F)` is connected!
  obtain ⟨c, u, hc_ev, hu_ev, hcu_eq⟩ := hpole
  have hgF_pole : algebraMap R_sh F (ρ_sh (Polynomial.X - Polynomial.C t₀) * ρ_sh c) * g_F =
      algebraMap R_sh F (ρ_sh u) := by
    have h := congrArg toF hcu_eq
    rw [map_mul, htoF_alg, htoF_alg, map_mul ρ_sh] at h
    exact h
  have hnoF : ¬ ∃ α : F, α ^ 2 - α = g_F :=
    not_exists_artinSchreier_root_of_prime_simple_pole (ρ_sh (Polynomial.X - Polynomial.C t₀))
      hπ_prime hπ_fac (hπ_ndvd c hc_ev) (hπ_ndvd u hu_ev) g_F hgF_pole
  have hdomF : IsDomain (Stacks.ArtinSchreier.Ring (ZMod 2) g_F) :=
    isDomain_asRing_field_of_not_exists_root g_F hnoF
  have hconnF : ConnectedSpace (Spec (.of (Stacks.ArtinSchreier.Ring (ZMod 2) g_F))) :=
    inferInstance
  -- Identify `η⁻¹ LU ≅ asSheafModN 3 g_F` on `Spec F`!
  obtain ⟨eLF⟩ : Nonempty ((etaleModuleInverseImage.{0, 0} (ZMod 3) η).obj LU ≅ asSheafModN 3 g_F) := by
    have htoF_spec : Spec.map (CommRingCat.ofHom toF) = η ≫ U.ι :=
      Scheme.Spec.map_preimage (η ≫ U.ι)
    obtain ⟨e1⟩ := nonempty_inverseImage_asSheafModN_iso 3 toF g_base (toF g_base) rfl
    exact ⟨((etaleModuleInverseImageCompIso.{0, 0} (ZMod 3) η U.ι).app (asSheafModN 3 g_base)).symm ≪≫
      eqToIso (congrArg (fun f => (etaleModuleInverseImage.{0, 0} (ZMod 3) f).obj
        (asSheafModN 3 g_base)) htoF_spec.symm) ≪≫ e1⟩
  -- Identify `t_F⁻¹ (asSheafModN 3 g_F) ≅ 𝟙_` on `Spec Ω` (since `Ω` is alg closed)!
  obtain ⟨eLΩ⟩ : Nonempty ((etaleModuleInverseImage.{0, 0} (ZMod 3) t_F).obj (asSheafModN 3 g_F) ≅
      𝟙_ (EtaleModules.{0, 0} (ZMod 3) (Spec (.of Ω)))) := by
    obtain ⟨e1⟩ := nonempty_inverseImage_asSheafModN_iso 3 (algebraMap F Ω) g_F
      (algebraMap F Ω g_F) rfl
    obtain ⟨α, hα⟩ : ∃ α : Ω, α ^ 2 - α = algebraMap F Ω g_F := by
      let P : Polynomial Ω := Polynomial.X ^ 2 - Polynomial.X - Polynomial.C (algebraMap F Ω g_F)
      have hdeg : P.degree ≠ 0 := by
        have hnat : P.natDegree = 2 := by
          have h1 : P = Polynomial.X ^ 2 - (Polynomial.X + Polynomial.C (algebraMap F Ω g_F)) := by
            simp only [P]; ring
          rw [h1, Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
          · simp
          · calc (Polynomial.X + Polynomial.C (algebraMap F Ω g_F) : Polynomial Ω).natDegree
                ≤ max 1 0 := Polynomial.natDegree_add_le _ _ |>.trans
                    (max_le Polynomial.natDegree_X_le (by simp))
              _ < (Polynomial.X ^ 2 : Polynomial Ω).natDegree := by simp
        intro h0
        have : P.natDegree = 0 := by rw [Polynomial.natDegree, h0]; rfl
        omega
      obtain ⟨α, hα⟩ := IsAlgClosed.exists_root P hdeg
      refine ⟨α, ?_⟩
      have : α ^ 2 - α - algebraMap F Ω g_F = 0 := by simpa [Polynomial.IsRoot, P] using hα
      linear_combination this
    obtain ⟨e2⟩ := nonempty_asSheafModN_iso_const_of_exists_root 3 (algebraMap F Ω g_F) ⟨α, hα⟩
    exact ⟨e1 ≪≫ e2⟩
  -- Now prove `HasNoConstantSimpleQuotient (ZMod 3) (MU ⊗ LU)`!
  intro E hE φ
  have hE_fin : Module.Finite (ZMod 3) E := by
    have := IsSimpleModule.nontrivial (ZMod 3) E
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨e, he⟩ := exists_ne (0 : E)
    have hspan : Submodule.span (ZMod 3) {e} = ⊤ :=
      (eq_bot_or_eq_top _).resolve_left fun hbot => he <| by
        have : e ∈ (⊥ : Submodule (ZMod 3) E) := hbot ▸ Submodule.subset_span rfl
        simpa using this
    exact Module.finite_def.mpr ⟨{e}, by simpa using hspan⟩
  have hE_finite : Finite E := Module.finite_of_finite (ZMod 3)
  have hU_unibranch : IsGeometricallyUnibranch U.toScheme := by
    have : IsNormal (Spec (.of K)) :=
      isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed K)
    have : Smooth (U.ι ≫ gB₀) := by
      rw [← hgU]
      have : Smooth (Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K)))) := by
        let eRing : MvPolynomial (ULift.{0} (Fin 1)) K ≃ₐ[K] Polynomial K :=
          (MvPolynomial.renameEquiv K Equiv.ulift).trans (mvPolyFin1EquivPoly K)
        have hfac : Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K))) =
            Spec.map eRing.toRingEquiv.toCommRingCatIso.hom ≫
              (AffineSpace.SpecIso (ULift.{0} (Fin 1)) (CommRingCat.of K)).inv ≫
              (AffineSpace (ULift.{0} (Fin 1)) (Spec (.of K)) ↘ Spec (.of K)) := by
          rw [AffineSpace.SpecIso_inv_over]
          change Spec.map _ = Spec.map _ ≫ Spec.map _
          rw [← Spec.map_comp]
          congr 1
          exact CommRingCat.hom_ext (RingHom.ext fun c => (eRing.commutes c).symm)
        rw [hfac]
        have : IsIso (Spec.map eRing.toRingEquiv.toCommRingCatIso.hom) :=
          Functor.map_isIso Scheme.Spec eRing.toRingEquiv.toCommRingCatIso.hom.op
        infer_instance
      infer_instance
    have : IsNormal U.toScheme := isNormal_of_smooth (U.ι ≫ gB₀)
    exact isGeometricallyUnibranch_of_isNormal
  have hN_ftlc : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (ZMod 3)
      U.toScheme.smallEtaleTopology (MU ⊗ LU) :=
    isLocallyConstantWith_of_imp (ZMod 3) (fun _ h => (ModuleCat.isFG_iff _).2 h) hN_fin
  -- By `eq_zero_hom_const_of_inverseImage_geometricPoint_eq_zero`, it suffices to show `xU⁻¹ φ = 0`!
  refine eq_zero_hom_const_of_inverseImage_geometricPoint_eq_zero hU_unibranch (MU ⊗ LU) hN_ftlc
    E xU φ ?_
  -- Step 4: On `Spec F`, every global section `σ ∈ Γ(S_sh, p_sh⁻¹ M)` induces `ψ_σ : L_{g_F} ⟶ const(E)`,
  -- which vanishes by `eq_zero_hom_asSheafModN3_const_of_connected_cover`!
  let M_sh : EtaleModules.{0, 0} (ZMod 3) S_sh :=
    (etaleModuleInverseImage.{0, 0} (ZMod 3) p_sh).obj M
  let oneSh (X : Scheme.{0}) : EtaleModules.{0, 0} (ZMod 3) X :=
    (constantSheaf X.smallEtaleTopology (ModuleCat.{1} (ZMod 3))).obj
      (ModuleCat.of (ZMod 3) (ULift.{1} (ZMod 3)))
  let eM_F : (etaleModuleInverseImage.{0, 0} (ZMod 3) j_F).obj M_sh ≅
      (etaleModuleInverseImage.{0, 0} (ZMod 3) η).obj MU :=
    ((etaleModuleInverseImageCompIso.{0, 0} (ZMod 3) j_F p_sh).app M).symm ≪≫
      eqToIso (congrArg (fun f => (etaleModuleInverseImage.{0, 0} (ZMod 3) f).obj M) hη.symm) ≪≫
      (etaleModuleInverseImageCompIso.{0, 0} (ZMod 3) η ι').app M
  let _ := etaleModuleInverseImageSheafPullbackMonoidal (ZMod 3) η
  let _ := etaleModuleInverseImageSheafPullbackMonoidal (ZMod 3) t_F
  let eTensF : (etaleModuleInverseImage.{0, 0} (ZMod 3) η).obj MU ⊗ asSheafModN 3 g_F ≅
      (etaleModuleInverseImage.{0, 0} (ZMod 3) η).obj (MU ⊗ LU) :=
    whiskerLeftIso _ eLF.symm ≪≫
      Functor.Monoidal.μIso (etaleModuleInverseImage.{0, 0} (ZMod 3) η) MU LU
  have hkill_section : ∀ α : oneSh S_sh ⟶ M_sh,
      ((etaleModuleInverseImage.{0, 0} (ZMod 3) j_F).map α ≫ eM_F.hom) ▷ asSheafModN 3 g_F ≫
        eTensF.hom ≫ (etaleModuleInverseImage.{0, 0} (ZMod 3) η).map φ = 0 := fun α => by
    -- Compose with `const_F(ZMod 3) ⊗ L_{g_F} ≅ L_{g_F}` and `η⁻¹ const(E) ≅ const(E)` on `Spec F`!
    let eUnitF : asSheafModN 3 g_F ≅
        (etaleModuleInverseImage.{0, 0} (ZMod 3) j_F).obj (oneSh S_sh) ⊗ asSheafModN 3 g_F :=
      (λ_ (asSheafModN 3 g_F)).symm ≪≫
        whiskerRightIso ((etaleModuleInverseImageConstantIso.{0, 0} (ZMod 3) j_F).app _).symm _
    let eConstF : (etaleModuleInverseImage.{0, 0} (ZMod 3) η).obj
        ((constantSheaf U.toScheme.smallEtaleTopology (ModuleCat.{1} (ZMod 3))).obj E) ≅
        (constantSheaf (Spec (.of F)).smallEtaleTopology (ModuleCat.{1} (ZMod 3))).obj E :=
      (etaleModuleInverseImageConstantIso.{0, 0} (ZMod 3) η).app E
    let ψ : asSheafModN 3 g_F ⟶
        (constantSheaf (Spec (.of F)).smallEtaleTopology (ModuleCat.{1} (ZMod 3))).obj E :=
      eUnitF.hom ≫
        (((etaleModuleInverseImage.{0, 0} (ZMod 3) j_F).map α ≫ eM_F.hom) ▷ asSheafModN 3 g_F) ≫
        eTensF.hom ≫ (etaleModuleInverseImage.{0, 0} (ZMod 3) η).map φ ≫ eConstF.hom
    have hψ0 : ψ = 0 := eq_zero_hom_asSheafModN3_const_of_connected_cover g_F E ψ
    have h1 : eUnitF.hom ≫
        ((((etaleModuleInverseImage.{0, 0} (ZMod 3) j_F).map α ≫ eM_F.hom) ▷ asSheafModN 3 g_F) ≫
          eTensF.hom ≫ (etaleModuleInverseImage.{0, 0} (ZMod 3) η).map φ) ≫ eConstF.hom = 0 := by
      simpa [ψ, Category.assoc] using hψ0
    rw [← cancel_epi eUnitF.hom, ← cancel_mono eConstF.hom]
    simpa [Category.assoc] using h1
  -- Step 5: Pull `hkill_section` back along `t_F : Spec Ω ⟶ Spec F` and use surjectivity of `sp`!
  -- Work on `Spec Ω` via global sections `Γ_Ω` (an equivalence of categories!).
  have : HasLimitsOfSize.{0, 0} (ModuleCat.{1} (ZMod 3)) := ModuleCat.hasLimitsOfSize.{0, 0, 1}
  have : HasSheafify (Spec (.of Ω)).smallEtaleTopology (ModuleCat.{1} (ZMod 3)) :=
    hasSheafifyEtale.{0, 0} (Spec (.of Ω)) (ZMod 3)
  have := isEquivalence_globalSections_of_isSepClosed Ω (ModuleCat.{1} (ZMod 3))
  let ΓΩ := etaleModuleGlobalSections.{0, 0} (ZMod 3) (Spec (.of Ω))
  -- Reduce `(etaleModuleInverseImage (ZMod 3) xU.hom).map φ = 0` to `t_F⁻¹ (η⁻¹ φ) = 0`!
  suffices hφΩ : (etaleModuleInverseImage.{0, 0} (ZMod 3) t_F).map
      ((etaleModuleInverseImage.{0, 0} (ZMod 3) η).map φ) = 0 by
    have hnat := ((etaleModuleInverseImageCompIso.{0, 0} (ZMod 3) t_F η).hom).naturality φ
    dsimp only [Functor.comp_map] at hnat
    rw [hφΩ, comp_zero] at hnat
    let eEnd := (etaleModuleInverseImageCompIso.{0, 0} (ZMod 3) t_F η).app
      ((constantSheaf U.toScheme.smallEtaleTopology (ModuleCat.{1} (ZMod 3))).obj E)
    exact (cancel_mono eEnd.hom).1 (hnat.trans zero_comp.symm)
  -- Equivalently, `t_F⁻¹ (eTensF.hom ≫ η⁻¹ φ) ≫ ...` vanishes on `(t_F⁻¹ (j_F⁻¹ M_sh)) ⊗ 1_Ω`!
  let eR : (etaleModuleInverseImage.{0, 0} (ZMod 3) t_F).obj
        ((etaleModuleInverseImage.{0, 0} (ZMod 3) j_F).obj M_sh) ≅
      (etaleModuleInverseImage.{0, 0} (ZMod 3) t_F).obj
        ((etaleModuleInverseImage.{0, 0} (ZMod 3) η).obj (MU ⊗ LU)) :=
    (ρ_ _).symm ≪≫
      whiskerLeftIso _ eLΩ.symm ≪≫
      whiskerRightIso ((etaleModuleInverseImage.{0, 0} (ZMod 3) t_F).mapIso eM_F) _ ≪≫
      Functor.Monoidal.μIso (etaleModuleInverseImage.{0, 0} (ZMod 3) t_F)
        ((etaleModuleInverseImage.{0, 0} (ZMod 3) η).obj MU) (asSheafModN 3 g_F) ≪≫
      (etaleModuleInverseImage.{0, 0} (ZMod 3) t_F).mapIso eTensF
  suffices hcomp0 : eR.hom ≫ (etaleModuleInverseImage.{0, 0} (ZMod 3) t_F).map
      ((etaleModuleInverseImage.{0, 0} (ZMod 3) η).map φ) = 0 by
    rw [← cancel_epi eR.hom, hcomp0, comp_zero]
  -- Show `hcomp0` by checking that `t_F⁻¹ (j_F⁻¹ α) ≫ eR.hom ≫ t_F⁻¹ (η⁻¹ φ) = 0` for EVERY
  -- `α : oneSh S_sh ⟶ M_sh`, and that the images of `ΓΩ (t_F⁻¹ (j_F⁻¹ α))` cover `ΓΩ (t_F⁻¹ (j_F⁻¹ M_sh))`!
  have hkill_Ω : ∀ α : oneSh S_sh ⟶ M_sh,
      (etaleModuleInverseImage.{0, 0} (ZMod 3) t_F).map
          ((etaleModuleInverseImage.{0, 0} (ZMod 3) j_F).map α) ≫
        eR.hom ≫ (etaleModuleInverseImage.{0, 0} (ZMod 3) t_F).map
          ((etaleModuleInverseImage.{0, 0} (ZMod 3) η).map φ) = 0 := fun α => by
    have hk := congrArg (etaleModuleInverseImage.{0, 0} (ZMod 3) t_F).map (hkill_section α)
    rw [Functor.map_zero, Functor.map_comp, Functor.map_comp] at hk
    -- Move `t_F⁻¹ (j_F⁻¹ α)` past `ρ_⁻¹ ≫ (id ⊗ eLΩ⁻¹) ≫ (t_F⁻¹ eM_F ⊗ id) ≫ μIso`!
    let αΩ := (etaleModuleInverseImage.{0, 0} (ZMod 3) t_F).map
      ((etaleModuleInverseImage.{0, 0} (ZMod 3) j_F).map α)
    have hcomm : αΩ ≫ eR.hom =
        (ρ_ _).inv ≫ whiskerLeft _ eLΩ.inv ≫
          ((etaleModuleInverseImage.{0, 0} (ZMod 3) t_F).map
            ((etaleModuleInverseImage.{0, 0} (ZMod 3) j_F).map α ≫ eM_F.hom) ▷
            (etaleModuleInverseImage.{0, 0} (ZMod 3) t_F).obj (asSheafModN 3 g_F)) ≫
          (Functor.Monoidal.μIso (etaleModuleInverseImage.{0, 0} (ZMod 3) t_F)
            ((etaleModuleInverseImage.{0, 0} (ZMod 3) η).obj MU) (asSheafModN 3 g_F)).hom ≫
          (etaleModuleInverseImage.{0, 0} (ZMod 3) t_F).map eTensF.hom := by
      simp only [eR, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
        Functor.mapIso_hom, αΩ, Functor.map_comp, comp_whiskerRight, Category.assoc]
      rw [rightUnitor_inv_naturality_assoc]
      have hwe : (etaleModuleInverseImage.{0, 0} (ZMod 3) t_F).map
            ((etaleModuleInverseImage.{0, 0} (ZMod 3) j_F).map α) ▷
            (𝟙_ (EtaleModules.{0, 0} (ZMod 3) (Spec (.of Ω)))) ≫
          ((etaleModuleInverseImage.{0, 0} (ZMod 3) t_F).obj
            ((etaleModuleInverseImage.{0, 0} (ZMod 3) j_F).obj M_sh) ◁ eLΩ.inv) =
          ((etaleModuleInverseImage.{0, 0} (ZMod 3) t_F).obj
            ((etaleModuleInverseImage.{0, 0} (ZMod 3) j_F).obj (oneSh S_sh)) ◁ eLΩ.inv) ≫
          ((etaleModuleInverseImage.{0, 0} (ZMod 3) t_F).map
            ((etaleModuleInverseImage.{0, 0} (ZMod 3) j_F).map α) ▷
            (etaleModuleInverseImage.{0, 0} (ZMod 3) t_F).obj (asSheafModN 3 g_F)) :=
        (MonoidalCategory.whisker_exchange _ _).symm
      rw [reassoc_of% hwe]
    have hμ_nat := Functor.LaxMonoidal.μ_natural_left (etaleModuleInverseImage.{0, 0} (ZMod 3) t_F)
      ((etaleModuleInverseImage.{0, 0} (ZMod 3) j_F).map α ≫ eM_F.hom) (asSheafModN 3 g_F)
    rw [← Category.assoc, hcomm]
    simp only [Category.assoc, Functor.Monoidal.μIso_hom]
    rw [reassoc_of% hμ_nat]
    rw [← Functor.map_comp_assoc] at hk
    -- Now the tail matches `hk`!
    have htail :
        (etaleModuleInverseImage.{0, 0} (ZMod 3) t_F).map
            (((etaleModuleInverseImage.{0, 0} (ZMod 3) j_F).map α ≫ eM_F.hom) ▷
              asSheafModN 3 g_F) ≫
          (etaleModuleInverseImage.{0, 0} (ZMod 3) t_F).map eTensF.hom ≫
          (etaleModuleInverseImage.{0, 0} (ZMod 3) t_F).map
            ((etaleModuleInverseImage.{0, 0} (ZMod 3) η).map φ) = 0 := by
      simpa [Category.assoc] using hk
    rw [htail, comp_zero, comp_zero, comp_zero]
  -- Apply faithful `ΓΩ`: it suffices to show every element of `ΓΩ (t_F⁻¹ (j_F⁻¹ M_sh))` lies in the
  -- image of `ΓΩ (t_F⁻¹ (j_F⁻¹ α))` for some `α : oneSh S_sh ⟶ M_sh`!
  apply ΓΩ.map_injective
  rw [Functor.map_zero]
  ext z
  -- Transport `hsp` (surjectivity of `sp : M_s ⟶ M_{t'}` on `Ab`) to surjectivity of global-section
  -- restriction `Γ(S_sh, M_sh) ⟶ Γ(Spec Ω, t_F⁻¹ (j_F⁻¹ M_sh))`!
  let M_ab := (etaleModuleUnderlyingAbelian (Spec (.of (Polynomial K))) (ZMod 3)).obj M
  have hsp_eq := congrArg (fun τ => τ.app M_ab)
    (smallEtaleSpecializationStalkAb_eq_sectionsRestrictionAb B (Spec (.of (Polynomial K))) hA s t)
  dsimp only at hsp
  have hsp' : Epi ((smallEtaleSpecializationStalkAb B (Spec (.of (Polynomial K))) hA s t).app M_ab) := by
    rw [ht_eq]
    exact hsp
  -- Hence `smallEtaleSectionsRestrictionAb (𝟙 S_sh ≫ p_sh) t.hom (t.hom ≫ p_sh) _` is an epi (surjective)!
  have hcomp_t : t.hom ≫ (𝟙 S_sh ≫ p_sh) = t.hom ≫ p_sh :=
    (Category.assoc t.hom (𝟙 S_sh) p_sh).symm.trans
      (congrArg (fun y : t.source ⟶ S_sh => y ≫ p_sh) (Category.comp_id t.hom))
  have hsec_epi : Epi ((smallEtaleSectionsRestrictionAb
      (𝟙 S_sh ≫ p_sh) t.hom (t.hom ≫ p_sh) hcomp_t).app M_ab) := by
    dsimp only [NatTrans.comp_app] at hsp_eq
    let eGeo := (geometricStalkPullbackSectionsAbIso (t.hom ≫ p_sh)).app M_ab
    have h0 : Epi (((etaleStalkSectionsAbIso B (Spec (.of (Polynomial K))) hA s).hom.app M_ab) ≫
        (smallEtaleSectionsRestrictionAb (𝟙 S_sh ≫ p_sh) t.hom (t.hom ≫ p_sh) hcomp_t).app M_ab ≫
        eGeo.inv) := by
      change Epi (((etaleStalkSectionsAbIso B (Spec (.of (Polynomial K))) hA s).hom.app M_ab) ≫
        (smallEtaleSectionsRestrictionAb (𝟙 S_sh ≫ p_sh) t.hom (t.hom ≫ p_sh) hcomp_t).app M_ab ≫
        (geometricStalkPullbackSectionsAbIso (t.hom ≫ p_sh)).inv.app M_ab)
      rw [← hsp_eq]; exact hsp'
    have h1 : Epi (((etaleStalkSectionsAbIso B (Spec (.of (Polynomial K))) hA s).hom.app M_ab) ≫
        (smallEtaleSectionsRestrictionAb (𝟙 S_sh ≫ p_sh) t.hom (t.hom ≫ p_sh) hcomp_t).app M_ab) := by
      have hfac : (((etaleStalkSectionsAbIso B (Spec (.of (Polynomial K))) hA s).hom.app M_ab) ≫
          (smallEtaleSectionsRestrictionAb (𝟙 S_sh ≫ p_sh) t.hom (t.hom ≫ p_sh) hcomp_t).app M_ab ≫
          eGeo.inv) ≫ eGeo.hom =
        ((etaleStalkSectionsAbIso B (Spec (.of (Polynomial K))) hA s).hom.app M_ab) ≫
          (smallEtaleSectionsRestrictionAb (𝟙 S_sh ≫ p_sh) t.hom (t.hom ≫ p_sh) hcomp_t).app M_ab := by
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [← hfac]
      exact epi_comp _ eGeo.hom
    exact epi_of_epi ((etaleStalkSectionsAbIso B (Spec (.of (Polynomial K))) hA s).hom.app M_ab) _
  -- Compare `smallEtaleGlobalSectionsRestrictionAb t.hom` on `smallEtalePullbackAb p_sh` with
  -- restriction `Γ(S_sh, M_sh) ⟶ Γ(Spec Ω, t_F⁻¹ (j_F⁻¹ M_sh))`!
  -- First, `smallEtaleGlobalSectionsRestrictionAb t.hom` at `(smallEtalePullbackAb (𝟙 S_sh ≫ p_sh)).obj M_ab` is surjective:
  have hres_epi : Epi ((smallEtaleGlobalSectionsRestrictionAb t.hom).app
      ((smallEtalePullbackAb (𝟙 S_sh ≫ p_sh)).obj M_ab)) := by
    let eComp := (smallEtalePullbackAbCompIso t.hom (𝟙 S_sh ≫ p_sh) ≪≫
      eqToIso (congrArg smallEtalePullbackAb hcomp_t)).app M_ab
    have hsec_epi' : Epi ((smallEtaleGlobalSectionsRestrictionAb t.hom).app
        ((smallEtalePullbackAb (𝟙 S_sh ≫ p_sh)).obj M_ab) ≫
        (Sheaf.Γ (Spec (.of Ω)).smallEtaleTopology Ab.{1}).map eComp.hom) := hsec_epi
    have hfac : ((smallEtaleGlobalSectionsRestrictionAb t.hom).app
          ((smallEtalePullbackAb (𝟙 S_sh ≫ p_sh)).obj M_ab) ≫
        (Sheaf.Γ (Spec (.of Ω)).smallEtaleTopology Ab.{1}).map eComp.hom) ≫
        (Sheaf.Γ (Spec (.of Ω)).smallEtaleTopology Ab.{1}).map eComp.inv =
      (smallEtaleGlobalSectionsRestrictionAb t.hom).app
        ((smallEtalePullbackAb (𝟙 S_sh ≫ p_sh)).obj M_ab) := by
      rw [Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
        CategoryTheory.Functor.map_id]
      exact Category.comp_id _
    have hIso : IsIso ((Sheaf.Γ (Spec (.of Ω)).smallEtaleTopology Ab.{1}).map eComp.inv) :=
      Functor.map_isIso _ _
    have : Epi ((Sheaf.Γ (Spec (.of Ω)).smallEtaleTopology Ab.{1}).map eComp.inv) :=
      @IsIso.epi_of_iso _ _ _ _ _ hIso
    rw [← hfac]
    exact epi_comp _ _
  -- Transport along the iso `(smallEtalePullbackAb (𝟙 S_sh ≫ p_sh)).obj M_ab ≅ U(M_sh)`!
  let eU_sh : (smallEtalePullbackAb (𝟙 S_sh ≫ p_sh)).obj M_ab ≅
      (etaleModuleUnderlyingAbelian S_sh (ZMod 3)).obj M_sh :=
    (eqToIso (congrArg (fun f => (smallEtalePullbackAb f).obj M_ab) (Category.id_comp p_sh))) ≪≫
      ((etaleAbelianInverseImageIsoSmallEtalePullbackAb p_sh).symm.app M_ab) ≪≫
      (etaleModuleUnderlyingAbelianInverseImageIso (ZMod 3) p_sh).app M
  have hres_Msh_epi : Epi ((smallEtaleGlobalSectionsRestrictionAb t.hom).app
      ((etaleModuleUnderlyingAbelian S_sh (ZMod 3)).obj M_sh)) := by
    have hnat := (smallEtaleGlobalSectionsRestrictionAb t.hom).naturality eU_sh.hom
    have hIsoMap : IsIso
        ((smallEtalePullbackAb t.hom ⋙ Sheaf.Γ (Spec (.of Ω)).smallEtaleTopology Ab.{1}).map
          eU_sh.hom) :=
      Functor.map_isIso _ eU_sh.hom
    have hEpiMap : Epi
        ((smallEtalePullbackAb t.hom ⋙ Sheaf.Γ (Spec (.of Ω)).smallEtaleTopology Ab.{1}).map
          eU_sh.hom) := @IsIso.epi_of_iso _ _ _ _ _ hIsoMap
    have hComp : Epi ((Sheaf.Γ S_sh.smallEtaleTopology Ab.{1}).map eU_sh.hom ≫
        (smallEtaleGlobalSectionsRestrictionAb t.hom).app
          ((etaleModuleUnderlyingAbelian S_sh (ZMod 3)).obj M_sh)) := by
      rw [hnat]
      exact epi_comp ((smallEtaleGlobalSectionsRestrictionAb t.hom).app _) _
    exact epi_of_epi ((Sheaf.Γ S_sh.smallEtaleTopology Ab.{1}).map eU_sh.hom) _
  -- Compare `smallEtaleGlobalSectionsRestrictionAb t.hom` on `U(M_sh)` with the `EtaleModules`
  -- restriction map `Γ(S_sh, M_sh) ⟶ Γ(Spec Ω, t_F⁻¹ (j_F⁻¹ M_sh))`!
  let eU_natIso :
      etaleModuleUnderlyingAbelian S_sh (ZMod 3) ⋙ smallEtalePullbackAb t.hom ≅
      (etaleModuleInverseImage.{0, 0} (ZMod 3) j_F ⋙
          etaleModuleInverseImage.{0, 0} (ZMod 3) t_F) ⋙
        etaleModuleUnderlyingAbelian (Spec (.of Ω)) (ZMod 3) :=
    Functor.isoWhiskerLeft (etaleModuleUnderlyingAbelian S_sh (ZMod 3))
        (etaleAbelianInverseImageIsoSmallEtalePullbackAb t.hom).symm ≪≫
      etaleModuleUnderlyingAbelianInverseImageIso (ZMod 3) t.hom ≪≫
      Functor.isoWhiskerRight (etaleModuleInverseImageCompIso.{0, 0} (ZMod 3) t_F j_F)
        (etaleModuleUnderlyingAbelian (Spec (.of Ω)) (ZMod 3))
  let eU_Ω := eU_natIso.app M_sh
  let adjS := constantSheafAdj S_sh.smallEtaleTopology (ModuleCat.{1} (ZMod 3))
    (etaleSiteTerminalIsTerminal S_sh)
  -- For any `σ : M_sh.obj.obj (op (Scheme.Etale.mk (𝟙 S_sh)))`, build `α_σ : oneSh S_sh ⟶ M_sh`.
  let mkAlpha (σ : M_sh.obj.obj (op (Scheme.Etale.mk (𝟙 S_sh)))) : oneSh S_sh ⟶ M_sh :=
    (adjS.homEquiv (ModuleCat.of (ZMod 3) (ULift.{1} (ZMod 3))) M_sh).symm
      (ModuleCat.ofHom
        { toFun := fun a => a.down • σ
          map_add' := fun a b => add_smul a.down b.down σ
          map_smul' := fun r a => by
            change (r * a.down) • σ = r • (a.down • σ)
            rw [mul_smul] })
  -- Show that `z` is in the image of `ΓΩ (t_F⁻¹ (j_F⁻¹ (mkAlpha σ)))` for some `σ`!
  have hsurj_ab : Function.Surjective ((smallEtaleGlobalSectionsRestrictionAb t.hom).app
      ((etaleModuleUnderlyingAbelian S_sh (ZMod 3)).obj M_sh)) :=
    (AddCommGrpCat.epi_iff_surjective _).mp hres_Msh_epi
  let onePre : S_sh.Etaleᵒᵖ ⥤ ModuleCat.{1} (ZMod 3) :=
    (Functor.const S_sh.Etaleᵒᵖ).obj (ModuleCat.of (ZMod 3) (ULift.{1} (ZMod 3)))
  let oneSec : (oneSh S_sh).obj.obj (op (Scheme.Etale.mk (𝟙 S_sh))) :=
    (toSheafify S_sh.smallEtaleTopology onePre).app (op (Scheme.Etale.mk (𝟙 S_sh)))
      (ULift.up (1 : ZMod 3))
  have hnat_mkAlpha : ∀ σ : M_sh.obj.obj (op (Scheme.Etale.mk (𝟙 S_sh))),
      ((smallEtaleGlobalSectionsRestrictionAb t.hom).app
          ((etaleModuleUnderlyingAbelian S_sh (ZMod 3)).obj M_sh))
        ((Sheaf.Γ S_sh.smallEtaleTopology Ab.{1}).map
          ((etaleModuleUnderlyingAbelian S_sh (ZMod 3)).map (mkAlpha σ))
          ((Sheaf.ΓNatIsoSheafSections S_sh.smallEtaleTopology Ab.{1}
            (isTerminalEtaleMkId S_sh)).inv.app _ oneSec)) =
      ((smallEtalePullbackAb t.hom ⋙ Sheaf.Γ (Spec (.of Ω)).smallEtaleTopology Ab.{1}).map
          ((etaleModuleUnderlyingAbelian S_sh (ZMod 3)).map (mkAlpha σ)))
        (((smallEtaleGlobalSectionsRestrictionAb t.hom).app
          ((etaleModuleUnderlyingAbelian S_sh (ZMod 3)).obj (oneSh S_sh)))
          ((Sheaf.ΓNatIsoSheafSections S_sh.smallEtaleTopology Ab.{1}
            (isTerminalEtaleMkId S_sh)).inv.app _ oneSec)) := fun σ =>
    ConcreteCategory.congr_hom
      ((smallEtaleGlobalSectionsRestrictionAb t.hom).naturality
        ((etaleModuleUnderlyingAbelian S_sh (ZMod 3)).map (mkAlpha σ))) _
  -- Evaluate `((mkAlpha σ)(id S_sh)) oneSec = σ`!
  have hmkAlpha_eval : ∀ σ : M_sh.obj.obj (op (Scheme.Etale.mk (𝟙 S_sh))),
      (mkAlpha σ).hom.app (op (Scheme.Etale.mk (𝟙 S_sh))) oneSec = σ := fun σ => by
    have h := Stacks.ConstantSheaf.constantSheafAdj_homEquiv_apply_eq S_sh.smallEtaleTopology
      (ModuleCat.{1} (ZMod 3)) (etaleSiteTerminalIsTerminal S_sh)
      (ModuleCat.of (ZMod 3) (ULift.{1} (ZMod 3))) M_sh (mkAlpha σ)
    have h2 : (adjS.homEquiv (ModuleCat.of (ZMod 3) (ULift.{1} (ZMod 3))) M_sh) (mkAlpha σ) =
        ModuleCat.ofHom
          { toFun := fun a => a.down • σ
            map_add' := fun a b => add_smul a.down b.down σ
            map_smul' := fun r a => by change (r * a.down) • σ = r • (a.down • σ); rw [mul_smul] } :=
      Equiv.apply_symm_apply _ _
    have h3 := ConcreteCategory.congr_hom (h.symm.trans h2) (ULift.up (1 : ZMod 3))
    exact h3.trans (one_smul (ZMod 3) σ)
  -- Lift `z` via `eΓΩ`, `eU_Ω`, and `hsurj_ab` to `σ_Γ : Γ(S_sh, U M_sh)`, then read as `σ ∈ M_sh(id S_sh)`!
  let eΓΩ := Sheaf.ΓNatIsoSheafSections (Spec (.of Ω)).smallEtaleTopology (ModuleCat.{1} (ZMod 3))
    (isTerminalEtaleMkId (Spec (.of Ω)))
  let z_sec : ((etaleModuleInverseImage.{0, 0} (ZMod 3) t_F).obj
      ((etaleModuleInverseImage.{0, 0} (ZMod 3) j_F).obj M_sh)).obj.obj
      (op (Scheme.Etale.mk (𝟙 (Spec (.of Ω))))) :=
    eΓΩ.hom.app _ z
  let z_ab := ((Sheaf.Γ (Spec (.of Ω)).smallEtaleTopology Ab.{1}).map eU_Ω.inv)
    ((Sheaf.ΓNatIsoSheafSections (Spec (.of Ω)).smallEtaleTopology Ab.{1}
      (isTerminalEtaleMkId (Spec (.of Ω)))).inv.app _ z_sec)
  obtain ⟨σ_Γ, hσ_Γ⟩ := hsurj_ab z_ab
  let σ : M_sh.obj.obj (op (Scheme.Etale.mk (𝟙 S_sh))) :=
    (Sheaf.ΓNatIsoSheafSections S_sh.smallEtaleTopology Ab.{1}
      (isTerminalEtaleMkId S_sh)).hom.app _ σ_Γ
  -- By `hmkAlpha_eval`, `(mkAlpha σ)(1) = σ`, so `Γ(U(mkAlpha σ))(1) = σ_Γ`!
  have hσ_eq : (Sheaf.Γ S_sh.smallEtaleTopology Ab.{1}).map
      ((etaleModuleUnderlyingAbelian S_sh (ZMod 3)).map (mkAlpha σ))
      ((Sheaf.ΓNatIsoSheafSections S_sh.smallEtaleTopology Ab.{1}
        (isTerminalEtaleMkId S_sh)).inv.app _ oneSec) = σ_Γ := by
    have hnat_Γ := (Sheaf.ΓNatIsoSheafSections S_sh.smallEtaleTopology Ab.{1}
      (isTerminalEtaleMkId S_sh)).inv.naturality
      ((etaleModuleUnderlyingAbelian S_sh (ZMod 3)).map (mkAlpha σ))
    have h1 := ConcreteCategory.congr_hom hnat_Γ.symm oneSec
    change (Sheaf.Γ S_sh.smallEtaleTopology Ab.{1}).map
        ((etaleModuleUnderlyingAbelian S_sh (ZMod 3)).map (mkAlpha σ))
        ((Sheaf.ΓNatIsoSheafSections S_sh.smallEtaleTopology Ab.{1}
          (isTerminalEtaleMkId S_sh)).inv.app
          ((etaleModuleUnderlyingAbelian S_sh (ZMod 3)).obj (oneSh S_sh)) oneSec) =
      (Sheaf.ΓNatIsoSheafSections S_sh.smallEtaleTopology Ab.{1}
        (isTerminalEtaleMkId S_sh)).inv.app
        ((etaleModuleUnderlyingAbelian S_sh (ZMod 3)).obj M_sh)
        (((etaleModuleUnderlyingAbelian S_sh (ZMod 3)).map (mkAlpha σ)).hom.app
          (op (Scheme.Etale.mk (𝟙 S_sh))) oneSec) at h1
    rw [h1]
    have h2 : ((etaleModuleUnderlyingAbelian S_sh (ZMod 3)).map (mkAlpha σ)).hom.app
        (op (Scheme.Etale.mk (𝟙 S_sh))) oneSec = σ := hmkAlpha_eval σ
    rw [h2]
    exact ConcreteCategory.congr_hom
      ((Sheaf.ΓNatIsoSheafSections S_sh.smallEtaleTopology Ab.{1}
        (isTerminalEtaleMkId S_sh)).hom_inv_id_app _) σ_Γ
  -- Now transport `hnat_mkAlpha σ` across `eU_Ω.hom` to express `z` as `ΓΩ(t_F⁻¹ (j_F⁻¹ (mkAlpha σ))) (u₀)`!
  let eU_one := eU_natIso.app (oneSh S_sh)
  have heU_nat : (smallEtalePullbackAb t.hom).map
        ((etaleModuleUnderlyingAbelian S_sh (ZMod 3)).map (mkAlpha σ)) ≫ eU_Ω.hom =
      eU_one.hom ≫ (etaleModuleUnderlyingAbelian (Spec (.of Ω)) (ZMod 3)).map
        ((etaleModuleInverseImage.{0, 0} (ZMod 3) t_F).map
          ((etaleModuleInverseImage.{0, 0} (ZMod 3) j_F).map (mkAlpha σ))) :=
    eU_natIso.hom.naturality (mkAlpha σ)
  let u₀_sec : ((etaleModuleInverseImage.{0, 0} (ZMod 3) t_F).obj
      ((etaleModuleInverseImage.{0, 0} (ZMod 3) j_F).obj (oneSh S_sh))).obj.obj
      (op (Scheme.Etale.mk (𝟙 (Spec (.of Ω))))) :=
    (Sheaf.ΓNatIsoSheafSections (Spec (.of Ω)).smallEtaleTopology Ab.{1}
      (isTerminalEtaleMkId (Spec (.of Ω)))).hom.app _
      ((Sheaf.Γ (Spec (.of Ω)).smallEtaleTopology Ab.{1}).map eU_one.hom
        (((smallEtaleGlobalSectionsRestrictionAb t.hom).app
          ((etaleModuleUnderlyingAbelian S_sh (ZMod 3)).obj (oneSh S_sh)))
          ((Sheaf.ΓNatIsoSheafSections S_sh.smallEtaleTopology Ab.{1}
            (isTerminalEtaleMkId S_sh)).inv.app _ oneSec)))
  let u₀ : ΓΩ.obj ((etaleModuleInverseImage.{0, 0} (ZMod 3) t_F).obj
      ((etaleModuleInverseImage.{0, 0} (ZMod 3) j_F).obj (oneSh S_sh))) :=
    eΓΩ.inv.app _ u₀_sec
  have hz_eq : ΓΩ.map ((etaleModuleInverseImage.{0, 0} (ZMod 3) t_F).map
      ((etaleModuleInverseImage.{0, 0} (ZMod 3) j_F).map (mkAlpha σ))) u₀ = z := by
    have hsec_eq : ((etaleModuleInverseImage.{0, 0} (ZMod 3) t_F).map
        ((etaleModuleInverseImage.{0, 0} (ZMod 3) j_F).map (mkAlpha σ))).hom.app
        (op (Scheme.Etale.mk (𝟙 (Spec (.of Ω))))) u₀_sec = z_sec := by
      have hnat_sec := (Sheaf.ΓNatIsoSheafSections (Spec (.of Ω)).smallEtaleTopology Ab.{1}
        (isTerminalEtaleMkId (Spec (.of Ω)))).hom.naturality
        ((etaleModuleUnderlyingAbelian (Spec (.of Ω)) (ZMod 3)).map
          ((etaleModuleInverseImage.{0, 0} (ZMod 3) t_F).map
            ((etaleModuleInverseImage.{0, 0} (ZMod 3) j_F).map (mkAlpha σ))))
      have hΓ := congrArg (Sheaf.Γ (Spec (.of Ω)).smallEtaleTopology Ab.{1}).map heU_nat
      simp only [Functor.map_comp] at hΓ
      have hstep1 := hnat_mkAlpha σ
      rw [hσ_eq, hσ_Γ] at hstep1
      dsimp only [Functor.comp_map] at hstep1
      have hstep2 := ConcreteCategory.congr_hom hΓ
        (((smallEtaleGlobalSectionsRestrictionAb t.hom).app
          ((etaleModuleUnderlyingAbelian S_sh (ZMod 3)).obj (oneSh S_sh)))
          ((Sheaf.ΓNatIsoSheafSections S_sh.smallEtaleTopology Ab.{1}
            (isTerminalEtaleMkId S_sh)).inv.app _ oneSec))
      dsimp only [AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply] at hstep2
      rw [← hstep1] at hstep2
      have hstep3 := ConcreteCategory.congr_hom hnat_sec
        ((Sheaf.Γ (Spec (.of Ω)).smallEtaleTopology Ab.{1}).map eU_one.hom
          (((smallEtaleGlobalSectionsRestrictionAb t.hom).app
            ((etaleModuleUnderlyingAbelian S_sh (ZMod 3)).obj (oneSh S_sh)))
            ((Sheaf.ΓNatIsoSheafSections S_sh.smallEtaleTopology Ab.{1}
              (isTerminalEtaleMkId S_sh)).inv.app _ oneSec)))
      dsimp only [Functor.comp_map, AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp,
        Function.comp_apply] at hstep3
      have hstep3' : ((etaleModuleInverseImage.{0, 0} (ZMod 3) t_F).map
            ((etaleModuleInverseImage.{0, 0} (ZMod 3) j_F).map (mkAlpha σ))).hom.app
            (op (Scheme.Etale.mk (𝟙 (Spec (.of Ω))))) u₀_sec =
          (Sheaf.ΓNatIsoSheafSections (Spec (.of Ω)).smallEtaleTopology Ab.{1}
            (isTerminalEtaleMkId (Spec (.of Ω)))).hom.app _
            ((Sheaf.Γ (Spec (.of Ω)).smallEtaleTopology Ab.{1}).map
              ((etaleModuleUnderlyingAbelian (Spec (.of Ω)) (ZMod 3)).map
                ((etaleModuleInverseImage.{0, 0} (ZMod 3) t_F).map
                  ((etaleModuleInverseImage.{0, 0} (ZMod 3) j_F).map (mkAlpha σ))))
              ((Sheaf.Γ (Spec (.of Ω)).smallEtaleTopology Ab.{1}).map eU_one.hom
                (((smallEtaleGlobalSectionsRestrictionAb t.hom).app
                  ((etaleModuleUnderlyingAbelian S_sh (ZMod 3)).obj (oneSh S_sh)))
                  ((Sheaf.ΓNatIsoSheafSections S_sh.smallEtaleTopology Ab.{1}
                    (isTerminalEtaleMkId S_sh)).inv.app _ oneSec)))) := hstep3.symm
      rw [hstep3', ← hstep2]
      dsimp only [z_ab]
      let M_Ω_ab := (etaleModuleUnderlyingAbelian (Spec (.of Ω)) (ZMod 3)).obj
        ((etaleModuleInverseImage.{0, 0} (ZMod 3) t_F).obj
          ((etaleModuleInverseImage.{0, 0} (ZMod 3) j_F).obj M_sh))
      have hinv1 : (Sheaf.Γ (Spec (.of Ω)).smallEtaleTopology Ab.{1}).map eU_Ω.hom
          ((Sheaf.Γ (Spec (.of Ω)).smallEtaleTopology Ab.{1}).map eU_Ω.inv
            ((Sheaf.ΓNatIsoSheafSections (Spec (.of Ω)).smallEtaleTopology Ab.{1}
              (isTerminalEtaleMkId (Spec (.of Ω)))).inv.app M_Ω_ab z_sec)) =
          (Sheaf.ΓNatIsoSheafSections (Spec (.of Ω)).smallEtaleTopology Ab.{1}
            (isTerminalEtaleMkId (Spec (.of Ω)))).inv.app M_Ω_ab z_sec :=
        ConcreteCategory.congr_hom
          (((Sheaf.Γ (Spec (.of Ω)).smallEtaleTopology Ab.{1}).mapIso eU_Ω).inv_hom_id) _
      have hinv2 : (Sheaf.ΓNatIsoSheafSections (Spec (.of Ω)).smallEtaleTopology Ab.{1}
          (isTerminalEtaleMkId (Spec (.of Ω)))).hom.app M_Ω_ab
          ((Sheaf.ΓNatIsoSheafSections (Spec (.of Ω)).smallEtaleTopology Ab.{1}
            (isTerminalEtaleMkId (Spec (.of Ω)))).inv.app M_Ω_ab z_sec) = z_sec := by
        change ((Sheaf.ΓNatIsoSheafSections (Spec (.of Ω)).smallEtaleTopology Ab.{1}
            (isTerminalEtaleMkId (Spec (.of Ω)))).inv.app M_Ω_ab ≫
          (Sheaf.ΓNatIsoSheafSections (Spec (.of Ω)).smallEtaleTopology Ab.{1}
            (isTerminalEtaleMkId (Spec (.of Ω)))).hom.app M_Ω_ab) z_sec = z_sec
        rw [(Sheaf.ΓNatIsoSheafSections (Spec (.of Ω)).smallEtaleTopology Ab.{1}
          (isTerminalEtaleMkId (Spec (.of Ω)))).inv_hom_id_app M_Ω_ab]
        rfl
      exact (congrArg
        ((Sheaf.ΓNatIsoSheafSections (Spec (.of Ω)).smallEtaleTopology Ab.{1}
          (isTerminalEtaleMkId (Spec (.of Ω)))).hom.app M_Ω_ab) hinv1).trans hinv2
    have hnat_mod := ConcreteCategory.congr_hom
      (eΓΩ.inv.naturality ((etaleModuleInverseImage.{0, 0} (ZMod 3) t_F).map
        ((etaleModuleInverseImage.{0, 0} (ZMod 3) j_F).map (mkAlpha σ)))) u₀_sec
    have hnat_mod' : ΓΩ.map ((etaleModuleInverseImage.{0, 0} (ZMod 3) t_F).map
          ((etaleModuleInverseImage.{0, 0} (ZMod 3) j_F).map (mkAlpha σ)))
          (eΓΩ.inv.app _ u₀_sec) =
        eΓΩ.inv.app _ (((etaleModuleInverseImage.{0, 0} (ZMod 3) t_F).map
          ((etaleModuleInverseImage.{0, 0} (ZMod 3) j_F).map (mkAlpha σ))).hom.app
            (op (Scheme.Etale.mk (𝟙 (Spec (.of Ω))))) u₀_sec) := by
      simpa using hnat_mod.symm
    change ΓΩ.map _ (eΓΩ.inv.app _ u₀_sec) = z
    rw [hnat_mod', hsec_eq]
    dsimp only [z_sec]
    change (eΓΩ.hom.app ((etaleModuleInverseImage.{0, 0} (ZMod 3) t_F).obj
        ((etaleModuleInverseImage.{0, 0} (ZMod 3) j_F).obj M_sh)) ≫
      eΓΩ.inv.app ((etaleModuleInverseImage.{0, 0} (ZMod 3) t_F).obj
        ((etaleModuleInverseImage.{0, 0} (ZMod 3) j_F).obj M_sh))) z = z
    rw [eΓΩ.hom_inv_id_app]
    rfl
  -- Finish by evaluating `ΓΩ (hkill_Ω (mkAlpha σ))` at `u₀`!
  have hfinal := ConcreteCategory.congr_hom (congrArg ΓΩ.map (hkill_Ω (mkAlpha σ))) u₀
  rw [Functor.map_comp, Functor.map_zero] at hfinal
  dsimp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at hfinal
  rw [hz_eq] at hfinal
  simpa using hfinal

end IsGAPAndValuation

/-! ## §3. Single-Point Proper Specialization, Étale Invariance, and Product Local Acyclicity -/

section LocalAcyclicityAndProperSpecialization

open Opposite
open Stacks.EtaleCohomology.EtaleCoefficients
open Stacks.Cohomology.DerivedPullbackPushforwardAdjunction

attribute [local instance] isGrothendieckAbelian_sheaf_smallEtale_objectUniverse

/-! ### §3.1 Single-Point Proper Specialization -/

/-- **Single-fibre version of Tag 0GJU**: `i⁻¹ β_{K,s,t}` is an isomorphism as soon as `f` is
locally acyclic relative to `K` at every geometric point of the closed geometric fibre `X_s`. -/
private theorem isIso_pullback_cospecializationUnit_at_fibre
    (B : BigEtaleSite.{0}) {X S : Scheme.{0}} (hX : B.Contains X) (hS : B.Contains S)
    (f : X ⟶ S) (s : GeometricPoint S) (t : GeometricPoint (strictHenselization B S hS s))
    (h03Q9 : DerivedPushforwardStalkFormula B)
    (K : smallEtaleDerivedCategory X) (m : ℤ) (hK : K.IsGE m)
    (hla : ∀ x : GeometricPoint (geometricFibre f s),
      IsLocallyAcyclicAt B hX hS f K (x.map (geometricFibreToSource f s))) :
    IsIso ((smallEtaleDerivedPullbackAb
      (geometricFibreToStrictHenselizationBaseChange B hS f s)).map
        (cospecializationUnit B hS f s t K)) := by
  have hS₀ := contains_strictHenselization B S hS s
  have hY := contains_strictHenselizationBaseChange B hS hX f s
  refine isIso_of_forall_isIso_smallEtaleDerivedStalkAb _ fun x => ?_
  refine (NatIso.isIso_map_iff (Functor.mapDerivedCategoryCompIsoOfCompIso
    (smallEtaleStalkPullbackAbIso (geometricFibreToStrictHenselizationBaseChange B hS f s)
      x.hom)) _).2 ?_
  set y := x.map (geometricFibreToStrictHenselizationBaseChange B hS f s)
  set h := cospecializationFibreToBaseChange B hS f s t
  set M := (smallEtaleDerivedPullbackAb (strictHenselizationBaseChangeToSource B hS f s)).obj K
  have hy := liesOver_closedPoint_map B hS f s x
  have hy_src : y.map (strictHenselizationBaseChangeToSource B hS f s) =
      x.map (geometricFibreToSource f s) := by
    dsimp only [y, GeometricPoint.map]
    congr 1
    rw [Category.assoc, geometricFibreToStrictHenselizationBaseChange_comp_toSource]
  have hla_y : IsLocallyAcyclicAt B hX hS f K (y.map (strictHenselizationBaseChangeToSource B hS f s)) := by
    rw [hy_src]
    exact hla x
  have hla₀ := isLocallyAcyclicAt_strictHenselizationBaseChange B hX hS f s K y
    hla_y (cospecializationStalkPoint B hS f s t hS₀ y hy)
  rw [vanishingCyclesFibreMap_eq] at hla₀
  have hV : IsIso ((vanishingCyclesMap B _ hY y
      (strictHenselizationBaseChangeToStrictHenselization B hY h y)).app M) := by
    rw [← cospecializationStalkFibreIso_hom_comp B hS f s t hS₀ hY y hy,
      vanishingCyclesMap_comp]
    have := isIso_smallEtaleDerivedGlobalSectionsRestriction
      (cospecializationStalkFibreIso B hS f s t hS₀ hY y hy).hom
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.associator_inv_app,
      Functor.whiskerRight_app, Category.id_comp]
    refine @IsIso.comp_isIso _ _ _ _ _ _ _ hla₀ (@IsIso.comp_isIso _ _ _ _ _ _ _ ?_ ?_)
    · exact NatIso.isIso_app_of_isIso _ _
    · exact Functor.map_isIso _ _
  have : IsSeparated t.hom := inferInstance
  have : QuasiSeparated t.hom := IsSeparated.instQuasiSeparated t.hom
  have : QuasiSeparated h := instQuasiSeparatedFstScheme _ t.hom
  have hX₀ := h03Q9 hY h y ((smallEtaleDerivedPullbackAb h).obj M) m
    ((smallEtalePullbackAb h).isGE_obj_mapDerivedCategory M m
      ((smallEtalePullbackAb _).isGE_obj_mapDerivedCategory K m hK))
  have key := derivedStalk_unit_comp_derivedPushforwardStalkToStrictHenselizationSections
    B hY h y M
  have hunit : IsIso ((smallEtaleDerivedStalkAb y.hom).map
      ((smallEtaleDerivedAdjunctionAb h).unit.app M)) := by
    rw [← key] at hV
    have hmap : IsIso ((smallEtaleDerivedGlobalSections (strictHenselizationBaseChange B hY h y)).map
        ((smallEtaleDerivedPullbackAbCompIsoQhLift
          (strictHenselizationBaseChangePullbackAbCompIso B hY h y)).hom.app M)) :=
      Functor.map_isIso _ _
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _
      (@IsIso.comp_isIso _ _ _ _ _ _ _ hX₀ hmap) hV
  rw [cospecializationUnit_eq, Functor.map_comp]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ hunit (Functor.map_isIso _ _)

/-- **Single-fibre version of Tag 0GJW**: if `f : X ⟶ S` is proper, `K ∈ D⁺_tors(X_étale)`, and
`f` is locally acyclic relative to `K` at every geometric point of the closed fibre `X_s`, then
the specialization map `(Rf_* K)_s ⟶ (Rf_* K)_{t'}` is an isomorphism. -/
private theorem isIso_specializationMap_of_isProper_at_fibre
    (B : BigEtaleSite.{0}) {X S : Scheme.{0}} (hX : B.Contains X) (hS : B.Contains S)
    (f : X ⟶ S) [IsProper f] (s : GeometricPoint S)
    (t : GeometricPoint (strictHenselization B S hS s))
    (K : smallEtaleDerivedCategory X) (m : ℤ) (hK : K.IsGE m)
    (hKt : Stacks.Torsion.torsionCohomologyProperty.{1} X.smallEtaleTopology K)
    (hla : ∀ x : GeometricPoint (geometricFibre f s),
      IsLocallyAcyclicAt B hX hS f K (x.map (geometricFibreToSource f s))) :
    IsIso ((smallEtaleDerivedSpecializationStalkAbAt B S hS s t).app
      ((smallEtaleDerivedPushforwardAb f).obj K)) := by
  have : IsSeparated f := inferInstance
  have : QuasiSeparated f := IsSeparated.instQuasiSeparated f
  have : QuasiCompact f := inferInstance
  have h095T : ∀ ⦃X' S' : Scheme.{0}⦄ (g : X' ⟶ S') [IsProper g],
      CohomologyCommutesWithBaseChange.{0, 0} g :=
    fun _ _ g _ => cohomologyCommutesWithBaseChange_of_isProper.{0} g
  have h03Q9 : DerivedPushforwardStalkFormula B := derivedPushforwardStalkFormula B
  have hi_beta := isIso_pullback_cospecializationUnit_at_fibre B hX hS f s t h03Q9 K m hK hla
  have hsec_beta : IsIso ((smallEtaleDerivedGlobalSections (strictHenselizationBaseChange B hS f s)).map
      (cospecializationUnit B hS f s t K)) := by
    have hpbc := hasClosedGeometricFibreRestrictionIso_of_cohomologyCommutesWithBaseChange B h095T
    have := hpbc hS f s _ m
      ((smallEtalePullbackAb
        (strictHenselizationBaseChangeToSource B hS f s)).isGE_obj_mapDerivedCategory K m hK)
      (torsionCohomologyProperty_smallEtaleDerivedPullbackAb _ K hKt)
    have := hpbc hS f s _ m (isGE_pushforward_cospecializationFibre B hS f s t K m hK)
      (torsionCohomologyProperty_pushforward_cospecializationFibre B hS f s t K m hK hKt)
    refine @IsIso.of_isIso_comp_right _ _ _ _ _ _ ((smallEtaleDerivedGlobalSectionsRestriction
      (geometricFibreToStrictHenselizationBaseChange B hS f s)).app _) inferInstance ?_
    rw [(smallEtaleDerivedGlobalSectionsRestriction
      (geometricFibreToStrictHenselizationBaseChange B hS f s)).naturality, Functor.comp_map]
    infer_instance
  set t' := specializedGeometricPoint B S hS s t
  set M := (smallEtaleDerivedPullbackAb (strictHenselizationBaseChangeToSource B hS f s)).obj K
  set φ := strictHenselizationBaseChangeSpecializationMapAt B hS f s t
  set i' := geometricFibreToStrictHenselizationBaseChange B hS f t'
  set h := cospecializationFibreToBaseChange B hS f s t
  set e := geometricFibreIsoCospecializationFibre B hS f s t
  have hh : IsIso ((smallEtaleDerivedGlobalSectionsRestriction h).app M) :=
    (isIso_restriction_cospecializationFibre_iff B hS f s t K).2 hsec_beta
  have he : IsIso (smallEtaleDerivedGlobalSectionsRestriction e.hom) :=
    isIso_smallEtaleDerivedGlobalSectionsRestriction e.hom
  have hres_comp : ∀ {W₀ W₁ W₂ : Scheme.{0}} (a : W₀ ⟶ W₁) (b : W₁ ⟶ W₂)
      (N : smallEtaleDerivedCategory W₂),
      (smallEtaleDerivedGlobalSectionsRestriction (a ≫ b)).app N =
        (smallEtaleDerivedGlobalSectionsRestriction b).app N ≫
          (smallEtaleDerivedGlobalSectionsRestriction a).app ((smallEtaleDerivedPullbackAb b).obj N) ≫
          (smallEtaleDerivedGlobalSections W₀).map
            ((smallEtaleDerivedPullbackAbCompIsoQhLift (smallEtalePullbackAbCompIso a b)).hom.app N) := by
    intro W₀ W₁ W₂ a b N
    rw [smallEtaleDerivedGlobalSectionsRestriction_comp]
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.associator_inv_app,
      Functor.whiskerRight_app, Category.id_comp]
  have heh : IsIso ((smallEtaleDerivedGlobalSectionsRestriction (e.hom ≫ h)).app M) := by
    rw [hres_comp]
    infer_instance
  have hi' : IsIso ((smallEtaleDerivedGlobalSectionsRestriction i').app
      ((smallEtaleDerivedPullbackAb φ).obj M)) :=
    hasClosedGeometricFibreRestrictionIso_of_cohomologyCommutesWithBaseChange B h095T hS f t' _ m
      ((smallEtalePullbackAb φ).isGE_obj_mapDerivedCategory _ m
        ((smallEtalePullbackAb _).isGE_obj_mapDerivedCategory K m hK))
      (torsionCohomologyProperty_smallEtaleDerivedPullbackAb _ _
        (torsionCohomologyProperty_smallEtaleDerivedPullbackAb _ K hKt))
  have hφ : IsIso ((smallEtaleDerivedGlobalSectionsRestriction φ).app M) := by
    have hcomp : IsIso ((smallEtaleDerivedGlobalSectionsRestriction (i' ≫ φ)).app M) := by
      rwa [← geometricFibreIsoCospecializationFibre_hom_comp]
    rwa [hres_comp, ← Category.assoc, isIso_comp_right_iff, isIso_comp_right_iff] at hcomp
  have hsec : IsIso ((strictHenselizationSectionsSpecializationAt B hS f s t).app K) := by
    rw [strictHenselizationSectionsSpecializationAt_eq]
    simp only [strictHenselizationSectionsSpecialization, NatTrans.comp_app,
      Functor.whiskerLeft_app, Functor.associator_inv_app, Functor.whiskerRight_app,
      Category.id_comp]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ hφ (Iso.isIso_hom (Functor.mapIso _
      ((smallEtaleDerivedPullbackAbCompIsoQhLift
        (strictHenselizationBaseChangeSpecializationPullbackAbCompIso B hS f s t)).app K)))
  have key := NatTrans.congr_app
    (derivedPushforwardStalkToStrictHenselizationSections_comp_sectionsSpecialization
      B hS f s t) K
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app] at key
  have h0 := h03Q9 hS f s K m hK
  have h1 := h03Q9 hS f t' K m hK
  have : IsIso ((smallEtaleDerivedSpecializationStalkAbAt B S hS s t).app
      ((smallEtaleDerivedPushforwardAb f).obj K) ≫
        (derivedPushforwardStalkToStrictHenselizationSections B hS f t').app K) := by
    rw [← key]
    infer_instance
  exact IsIso.of_isIso_comp_right _
    ((derivedPushforwardStalkToStrictHenselizationSections B hS f t').app K)

/-- Derived-stalk specialization isomorphism induces stalk specialization isomorphism on each
cohomology sheaf `Hⁿ E`. -/
private theorem isIso_smallEtaleSpecializationStalkAb_app_homology_local
    (B : BigEtaleSite.{0}) (S : Scheme.{0}) (hS : B.Contains S) (s : GeometricPoint S)
    (t : GeometricPoint (strictHenselization B S hS s)) (E : smallEtaleDerivedCategory S)
    (h : IsIso ((smallEtaleDerivedSpecializationStalkAb B S hS s t).app E)) (n : ℤ) :
    IsIso ((smallEtaleSpecializationStalkAb B S hS s t).app
      ((DerivedCategory.homologyFunctor _ n).obj E)) := by
  let α := smallEtaleSpecializationStalkAb B S hS s t
  obtain ⟨J, ⟨e⟩⟩ : ∃ J, Nonempty (DerivedCategory.Qh.obj J ≅ E) :=
    ⟨_, ⟨DerivedCategory.Qh.objObjPreimageIso E⟩⟩
  have hJ : IsIso ((smallEtaleDerivedSpecializationStalkAb B S hS s t).app
      (DerivedCategory.Qh.obj J)) :=
    (NatTrans.isIso_app_iff_of_iso _ e).2 h
  rw [smallEtaleDerivedSpecializationStalkAb_app] at hJ
  let ψ := (NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ)).app J.as
  let A := (smallEtaleStalkAb s.hom).mapDerivedCategoryFactorsh.app J
  let C := (smallEtaleStalkAb
    (t.hom ≫ strictHenselizationToBase B S hS s)).mapDerivedCategoryFactorsh.app J
  have hJ' :
      IsIso (A.hom ≫ DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map ψ) ≫ C.inv) := hJ
  have h1 : IsIso (DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map ψ) ≫ C.inv) :=
    @IsIso.of_isIso_comp_left _ _ _ _ _ A.hom _ _ hJ'
  have h2 : IsIso (DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map ψ)) :=
    @IsIso.of_isIso_comp_right _ _ _ _ _ _ C.inv (Iso.isIso_inv C) h1
  have hψ : QuasiIso ψ := (HomotopyCategory.quotient_map_mem_quasiIso_iff ψ).1
    ((DerivedCategory.isIso_Qh_map_iff _).1 h2)
  have h3 : IsIso (HomologicalComplex.homologyMap ψ n) :=
    (quasiIsoAt_iff_isIso_homologyMap ψ n).1 (hψ.quasiIsoAt n)
  have h4 : IsIso (α.app (J.as.homology n)) := by
    change IsIso (α.app (J.as.sc n).homology)
    rw [NatTrans.app_homology α (J.as.sc n)]
    have h3' : IsIso (ShortComplex.homologyMap ((J.as.sc n).mapNatTrans α)) := h3
    infer_instance
  let i : (DerivedCategory.homologyFunctor _ n).obj E ≅ J.as.homology n :=
    (DerivedCategory.homologyFunctor _ n).mapIso e.symm ≪≫
      (DerivedCategory.homologyFunctorFactorsh _ n).app J ≪≫
        (HomotopyCategory.homologyFunctorFactors _ _ n).app J.as
  exact (NatTrans.isIso_app_iff_of_iso α i).2 h4

/-- **Degree-`q` extraction for `ZMod 3`-modules and a compactified `Rf_!`**: if `jc` is a
compactification of `g : U ⟶ S`, `L : EtaleModules (ZMod 3) U`, and `jc.toBase` is locally acyclic
relative to `(jc.immersion)_! L` at every geometric point of the closed fibre over `s`, then the
specialization map on `H^q(Rg_! L)` from `s` to `t` is an isomorphism. -/
private theorem isIso_smallEtaleSpecializationStalkAb_derivedLowerShriek_of_isProper_at_fibre
    (B : BigEtaleSite.{0}) {U S : Scheme.{0}} (g : U ⟶ S) (jc : CompactificationOf (Over.mk g))
    (hP : B.Contains jc.space) (hS : B.Contains S)
    (s : GeometricPoint S) (t : GeometricPoint (strictHenselization B S hS s))
    (L : EtaleModules.{0, 0} (ZMod 3) U) (q : ℕ)
    (hla : ∀ x : GeometricPoint (geometricFibre jc.toBase s),
      IsLocallyAcyclicAt B hP hS jc.toBase
        ((DerivedCategory.singleFunctor _ 0).obj
          ((etaleModuleUnderlyingAbelian jc.space (ZMod 3)).obj
            ((etaleModuleExtensionByZero.{0, 0} (ZMod 3) jc.immersion).obj L)))
        (x.map (geometricFibreToSource jc.toBase s))) :
    IsIso ((smallEtaleSpecializationStalkAb B S hS s t).app
      ((etaleModuleUnderlyingAbelian S (ZMod 3)).obj
        ((DerivedCategory.Plus.homologyFunctor (EtaleModules.{0, 0} (ZMod 3) S) (q : ℤ)).obj
          ((derivedLowerShriek.{0, 0} g jc (ZMod 3)).obj
            ((DerivedCategory.Plus.singleFunctor _ 0).obj L))))) := by
  let P := jc.space
  let F : EtaleModules.{0, 0} (ZMod 3) P :=
    (etaleModuleExtensionByZero.{0, 0} (ZMod 3) jc.immersion).obj L
  let F_ab : Sheaf P.smallEtaleTopology Ab.{1} :=
    (etaleModuleUnderlyingAbelian P (ZMod 3)).obj F
  have hFtors : Stacks.Torsion.torsionSheafProperty P.smallEtaleTopology F_ab := by
    intro V a
    refine ⟨⊤, P.smallEtaleTopology.top_mem V, fun W r _ => ⟨3, by norm_num, ?_⟩⟩
    change (3 : ℕ) • (F.obj.map r.op a : F.obj.obj (op W)) = 0
    rw [← Nat.cast_smul_eq_nsmul (ZMod 3), CharP.cast_eq_zero, zero_smul]
  have hKt : Stacks.Torsion.torsionCohomologyProperty.{1} P.smallEtaleTopology
      ((DerivedCategory.singleFunctor _ 0).obj F_ab) :=
    Stacks.Torsion.torsionCohomologyProperty_singleFunctor P.smallEtaleTopology F_ab hFtors
  have hspD := isIso_specializationMap_of_isProper_at_fibre B hP hS jc.toBase s t
    ((DerivedCategory.singleFunctor _ 0).obj F_ab) 0 inferInstance hKt hla
  have hspHq := isIso_smallEtaleSpecializationStalkAb_app_homology_local B S hS s t _ hspD (q : ℤ)
  let e1 : (DerivedCategory.homologyFunctor _ (q : ℤ)).obj ((smallEtaleDerivedPushforwardAb jc.toBase).obj
        ((DerivedCategory.singleFunctor (Sheaf P.smallEtaleTopology Ab.{1}) 0).obj F_ab)) ≅
      ((etaleAbelianDirectImage.{0, 0} jc.toBase).rightDerived q).obj F_ab :=
    Stacks.DerivedFunctor.homologyTotalRightDerivedSingleIso (smallEtalePushforwardAb jc.toBase)
      (smallEtaleDerivedPushforwardAb jc.toBase) (smallEtaleDerivedPushforwardAbUnit jc.toBase)
      (fun K : CochainComplex (Sheaf P.smallEtaleTopology Ab.{1}) ℤ =>
        Stacks.DerivedFunctor.exists_quasiIso_isKInjective K) F_ab q
  have hspRq : IsIso ((smallEtaleSpecializationStalkAb B S hS s t).app
      (((etaleAbelianDirectImage.{0, 0} jc.toBase).rightDerived q).obj F_ab)) :=
    (NatTrans.isIso_app_iff_of_iso _ e1).1 hspHq
  -- Identify `U(H^q(R(g)_! (L[0]))) ≅ R^q (jc.toBase)_* (U F)` via `etaleModuleDerivedDirectImageForgetIso`!
  let _ := etaleModules_enoughInjectives.{0, 0} (ZMod 3) P
  let eExt : (etaleModuleDerivedExtensionByZero.{0, 0} (ZMod 3) jc.immersion).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj L) ≅
      (DerivedCategory.Plus.singleFunctor _ 0).obj F :=
    (Functor.rightDerivedFunctorPlusIsoMapDerivedCategoryPlus
      (etaleModuleExtensionByZero.{0, 0} (ZMod 3) jc.immersion)).app _ ≪≫
    (Functor.FullyFaithful.ofFullyFaithful DerivedCategory.Plus.ι).preimageIso
      (((etaleModuleExtensionByZero.{0, 0} (ZMod 3) jc.immersion).mapDerivedCategorySingleFunctor 0).app L)
  let eForgetPlus :
      (etaleModuleUnderlyingAbelian P (ZMod 3)).mapDerivedCategoryPlus.obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj F) ≅
      (DerivedCategory.Plus.singleFunctor _ 0).obj F_ab :=
    (Functor.FullyFaithful.ofFullyFaithful DerivedCategory.Plus.ι).preimageIso
      (((etaleModuleUnderlyingAbelian P (ZMod 3)).mapDerivedCategorySingleFunctor 0).app F)
  let eM : (etaleModuleUnderlyingAbelian S (ZMod 3)).obj
        ((DerivedCategory.Plus.homologyFunctor (EtaleModules.{0, 0} (ZMod 3) S) (q : ℤ)).obj
          ((derivedLowerShriek.{0, 0} g jc (ZMod 3)).obj
            ((DerivedCategory.Plus.singleFunctor _ 0).obj L))) ≅
      ((etaleAbelianDirectImage.{0, 0} jc.toBase).rightDerived q).obj F_ab :=
    (etaleModuleUnderlyingAbelian S (ZMod 3)).mapIso
      ((DerivedCategory.Plus.homologyFunctor _ (q : ℤ)).mapIso
        ((etaleModuleDerivedDirectImage.{0, 0} (ZMod 3) jc.toBase).mapIso eExt)) ≪≫
    ((StacksDraft.PseudoCoherence.mapDerivedCategoryHomologyIso
      (etaleModuleUnderlyingAbelian S (ZMod 3)) (q : ℤ)).app _).symm ≪≫
    (DerivedCategory.Plus.homologyFunctor _ (q : ℤ)).mapIso
      ((etaleModuleDerivedDirectImageForgetIso (ZMod 3) jc.toBase).app
        ((DerivedCategory.Plus.singleFunctor _ 0).obj F)) ≪≫
    (DerivedCategory.Plus.homologyFunctor _ (q : ℤ)).mapIso
      ((etaleAbelianDirectImage.{0, 0} jc.toBase).rightDerivedFunctorPlus.mapIso eForgetPlus) ≪≫
    ((Stacks.DerivedIndexing.rightDerivedIso (etaleAbelianDirectImage.{0, 0} jc.toBase) q).app F_ab).symm
  exact (NatTrans.isIso_app_iff_of_iso _ eM).2 hspRq

/-! ### §3.2 Étale Invariance of Local Acyclicity -/

/-- **Étale morphisms induce isomorphisms on strict henselizations**: if `u : W ⟶ X` is étale and
`w` is a geometric point of `W`, then `Spec 𝒪^{sh}_{W, w} ⟶ Spec 𝒪^{sh}_{X, u(w)}` is an
isomorphism. -/
private theorem isIso_strictHenselizationSquareMap_of_etale
    (B : BigEtaleSite.{0}) {W X : Scheme.{0}} (hW : B.Contains W) (hX : B.Contains X)
    (u : W ⟶ X) [Etale u] (w : GeometricPoint W) :
    IsIso (strictHenselizationSquareMap B hW hX u w) := by
  let x := w.map u
  let S_W := strictHenselization B W hW w
  let S_X := strictHenselization B X hX x
  let σ : S_W ⟶ S_X := strictHenselizationSquareMap B hW hX u w
  have hlift := exists_lift_of_strictlyHenselian_of_weaklyEtale u
    (strictHenselizationToBase B X hX x)
    (geometricPointToStrictHenselization B X hX x)
    (geometricPointToStrictHenselization_closedPoint B X hX x)
    w.hom
    (geometricPointToStrictHenselization_comp B X hX x).symm
  let r : S_X ⟶ W := hlift.exists.choose
  have hr_u : r ≫ u = strictHenselizationToBase B X hX x := hlift.exists.choose_spec.1
  have hr_pt : geometricPointToStrictHenselization B X hX x ≫ r = w.hom :=
    hlift.exists.choose_spec.2
  have hS_X : B.Contains S_X := contains_strictHenselization B X hX x
  let x₀ : GeometricPoint S_X := ⟨x.residueField, geometricPointToStrictHenselization B X hX x⟩
  have hx₀_r : x₀.map r = w := by
    cases w
    dsimp only [x₀, x, GeometricPoint.map] at hr_pt ⊢
    congr 1
  have hp₀_iso : IsIso (strictHenselizationToBase B S_X hS_X x₀) :=
    isIso_strictHenselizationToBase_of_strictlyHenselian B ↥(etaleLocalRing B X hX x) hS_X x₀
      (by
        change geometricPointToStrictHenselization B X hX x default = _
        rw [Subsingleton.elim (default : Spec (.of x.residueField))
          (IsLocalRing.closedPoint x.residueField)]
        exact geometricPointToStrictHenselization_closedPoint B X hX x)
  let τ : S_X ⟶ S_W :=
    inv (strictHenselizationToBase B S_X hS_X x₀) ≫
      strictHenselizationSquareMap B hS_X hW r x₀ ≫
      eqToHom (congrArg (strictHenselization B W hW) hx₀_r)
  have hτ_base : τ ≫ strictHenselizationToBase B W hW w = r := by
    dsimp only [τ]
    rw [Category.assoc, Category.assoc,
      Stacks.EtaleCohomology.SmoothBaseChange.eqToHom_strictHenselizationToBase hx₀_r,
      strictHenselizationSquareMap_comp, IsIso.inv_hom_id_assoc]
  have hτ_pt : geometricPointToStrictHenselization B X hX x ≫ τ =
      geometricPointToStrictHenselization B W hW w := by
    have h1 : geometricPointToStrictHenselization B S_X hS_X x₀ ≫
        strictHenselizationToBase B S_X hS_X x₀ =
        geometricPointToStrictHenselization B X hX x :=
      geometricPointToStrictHenselization_comp B S_X hS_X x₀
    have h2 : geometricPointToStrictHenselization B X hX x ≫
        inv (strictHenselizationToBase B S_X hS_X x₀) =
        geometricPointToStrictHenselization B S_X hS_X x₀ := by
      rw [← h1, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    dsimp only [τ]
    rw [← Category.assoc, ← Category.assoc, h2,
      geometricPointToStrictHenselization_strictHenselizationSquareMap,
      Stacks.EtaleCohomology.SmoothBaseChange.geometricPointToStrictHenselization_eqToHom hx₀_r]
    exact (congrArg (· ≫ geometricPointToStrictHenselization B W hW w)
      (eqToHom_refl _ _)).trans (Category.id_comp _)
  have hτσ : τ ≫ σ = 𝟙 S_X := by
    have huniq := existsUnique_strictHenselizationSquareMap B hX hX (𝟙 X) x
    have hid_eq : x.map (𝟙 X) = x := by cases x; simp [GeometricPoint.map]
    let eIdInv : S_X ⟶ strictHenselization B X hX (x.map (𝟙 X)) :=
      eqToHom (congrArg (strictHenselization B X hX) hid_eq.symm)
    have : IsIso eIdInv := inferInstanceAs (IsIso (eqToHom _))
    have heq : (τ ≫ σ) ≫ eIdInv = (𝟙 S_X) ≫ eIdInv := by
      refine huniq.unique ⟨?_, ?_⟩ ⟨?_, ?_⟩
      · dsimp only [eIdInv]
        rw [Category.assoc,
          Stacks.EtaleCohomology.SmoothBaseChange.eqToHom_strictHenselizationToBase hid_eq.symm,
          Category.assoc, strictHenselizationSquareMap_comp, ← Category.assoc, hτ_base, hr_u,
          Category.comp_id]
      · dsimp only [eIdInv]
        rw [← Category.assoc, ← Category.assoc, hτ_pt,
          geometricPointToStrictHenselization_strictHenselizationSquareMap,
          Stacks.EtaleCohomology.SmoothBaseChange.geometricPointToStrictHenselization_eqToHom hid_eq.symm]
        exact (congrArg (· ≫ geometricPointToStrictHenselization B X hX (x.map (𝟙 X)))
          (eqToHom_refl _ _)).trans (Category.id_comp _)
      · dsimp only [eIdInv]
        rw [Category.id_comp,
          Stacks.EtaleCohomology.SmoothBaseChange.eqToHom_strictHenselizationToBase hid_eq.symm,
          Category.comp_id]
      · dsimp only [eIdInv]
        rw [Category.id_comp,
          Stacks.EtaleCohomology.SmoothBaseChange.geometricPointToStrictHenselization_eqToHom hid_eq.symm]
        exact (congrArg (· ≫ geometricPointToStrictHenselization B X hX (x.map (𝟙 X)))
          (eqToHom_refl _ _)).trans (Category.id_comp _)
    exact (cancel_mono eIdInv).1 heq
  have hσr : σ ≫ r = strictHenselizationToBase B W hW w := by
    have hliftW := exists_lift_of_strictlyHenselian_of_weaklyEtale u
      (strictHenselizationToBase B W hW w ≫ u)
      (geometricPointToStrictHenselization B W hW w)
      (geometricPointToStrictHenselization_closedPoint B W hW w)
      w.hom
      (by rw [← Category.assoc, geometricPointToStrictHenselization_comp])
    exact hliftW.unique
      ⟨by rw [Category.assoc, hr_u, strictHenselizationSquareMap_comp],
        by rw [← Category.assoc, geometricPointToStrictHenselization_strictHenselizationSquareMap, hr_pt]⟩
      ⟨rfl, geometricPointToStrictHenselization_comp B W hW w⟩
  have hστ : σ ≫ τ = 𝟙 S_W := by
    have huniq := existsUnique_strictHenselizationSquareMap B hW hW (𝟙 W) w
    have hid_eq : w.map (𝟙 W) = w := by cases w; simp [GeometricPoint.map]
    let eIdInv : S_W ⟶ strictHenselization B W hW (w.map (𝟙 W)) :=
      eqToHom (congrArg (strictHenselization B W hW) hid_eq.symm)
    have : IsIso eIdInv := inferInstanceAs (IsIso (eqToHom _))
    have heq : (σ ≫ τ) ≫ eIdInv = (𝟙 S_W) ≫ eIdInv := by
      refine huniq.unique ⟨?_, ?_⟩ ⟨?_, ?_⟩
      · dsimp only [eIdInv]
        rw [Category.assoc,
          Stacks.EtaleCohomology.SmoothBaseChange.eqToHom_strictHenselizationToBase hid_eq.symm,
          Category.assoc, hτ_base, hσr, Category.comp_id]
      · dsimp only [eIdInv]
        rw [← Category.assoc, ← Category.assoc,
          geometricPointToStrictHenselization_strictHenselizationSquareMap, hτ_pt,
          Stacks.EtaleCohomology.SmoothBaseChange.geometricPointToStrictHenselization_eqToHom hid_eq.symm]
        exact (congrArg (· ≫ geometricPointToStrictHenselization B W hW (w.map (𝟙 W)))
          (eqToHom_refl _ _)).trans (Category.id_comp _)
      · dsimp only [eIdInv]
        rw [Category.id_comp,
          Stacks.EtaleCohomology.SmoothBaseChange.eqToHom_strictHenselizationToBase hid_eq.symm,
          Category.comp_id]
      · dsimp only [eIdInv]
        rw [Category.id_comp,
          Stacks.EtaleCohomology.SmoothBaseChange.geometricPointToStrictHenselization_eqToHom hid_eq.symm]
        exact (congrArg (· ≫ geometricPointToStrictHenselization B W hW (w.map (𝟙 W)))
          (eqToHom_refl _ _)).trans (Category.id_comp _)
    exact (cancel_mono eIdInv).1 heq
  exact ⟨⟨τ, hστ, hτσ⟩⟩

/-- **Local acyclicity at a geometric point is invariant under isomorphism of complexes.** -/
private theorem isLocallyAcyclicAt_iff_of_iso
    (B : BigEtaleSite.{0}) {X S : Scheme.{0}} (hX : B.Contains X) (hS : B.Contains S)
    (f : X ⟶ S) {K₁ K₂ : smallEtaleDerivedCategory X} (e : K₁ ≅ K₂) (x : GeometricPoint X) :
    IsLocallyAcyclicAt B hX hS f K₁ x ↔ IsLocallyAcyclicAt B hX hS f K₂ x :=
  forall_congr' fun t => NatTrans.isIso_app_iff_of_iso (vanishingCyclesFibreMap B hX hS f x t) e

/-- Auxiliary fibre isomorphism for étale invariance of local acyclicity: abstracted over the
strict-henselization base identification `eSHom` / `eSInv` to keep `isDefEq` fast. -/
private lemma exists_vanishingCyclesFibre_iso_of_etale
    (B : BigEtaleSite.{0}) {W X S : Scheme.{0}} (hW : B.Contains W) (hX : B.Contains X)
    (hS : B.Contains S) (u : W ⟶ X) (f : X ⟶ S) (w : GeometricPoint W)
    (hσu : IsIso (strictHenselizationSquareMap B hW hX u w))
    (eSHom : strictHenselization B S hS ((w.map u).map f) ⟶
      strictHenselization B S hS (w.map (u ≫ f)))
    (eSInv : strictHenselization B S hS (w.map (u ≫ f)) ⟶
      strictHenselization B S hS ((w.map u).map f))
    [IsIso eSHom]
    (heS_inv_hom : eSInv ≫ eSHom = 𝟙 _)
    (hcomp_sq : strictHenselizationSquareMap B hW hX u w ≫
      strictHenselizationSquareMap B hX hS f (w.map u) ≫ eSHom =
      strictHenselizationSquareMap B hW hS (u ≫ f) w)
    (t : GeometricPoint (strictHenselization B S hS (w.map (u ≫ f)))) :
    let t' := t.map eSInv
    ∃ ι : vanishingCyclesFibre B hW hS (u ≫ f) w t ⟶ vanishingCyclesFibre B hX hS f (w.map u) t',
      IsIso ι ∧
      vanishingCyclesFibreToStrictHenselization B hW hS (u ≫ f) w t ≫
          strictHenselizationSquareMap B hW hX u w =
        ι ≫ vanishingCyclesFibreToStrictHenselization B hX hS f (w.map u) t' := by
  intro t'
  have ht' : t'.hom ≫ eSHom = t.hom := by
    dsimp only [t', GeometricPoint.map]
    rw [Category.assoc, heS_inv_hom]
    erw [Category.comp_id]
  let σ_w := strictHenselizationSquareMap B hW hS (u ≫ f) w
  let σ_x := strictHenselizationSquareMap B hX hS f (w.map u)
  let σ_u := strictHenselizationSquareMap B hW hX u w
  have hcomp_sq' : σ_u ≫ σ_x ≫ eSHom = σ_w := hcomp_sq
  let q := vanishingCyclesFibreToStrictHenselization B hX hS f (w.map u) t'
  let q' := vanishingCyclesFibreToStrictHenselization B hW hS (u ≫ f) w t
  have hPB1 : IsPullback q' (pullback.fst t.hom σ_w) σ_w t.hom :=
    (IsPullback.of_hasPullback t.hom σ_w).flip
  have hPB2 : IsPullback (q ≫ inv σ_u) (pullback.fst t'.hom σ_x) σ_w t.hom :=
    (IsPullback.of_hasPullback t'.hom σ_x).flip.of_iso
      (Iso.refl _) (asIso σ_u).symm (Iso.refl _) (asIso eSHom)
      (Category.id_comp _).symm
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      (by
        change σ_x ≫ eSHom = inv σ_u ≫ σ_w
        rw [← hcomp_sq', IsIso.inv_hom_id_assoc])
      (ht'.trans (Category.id_comp _).symm)
  let eFibre := hPB1.isoIsPullback _ _ hPB2
  refine ⟨eFibre.hom, eFibre.isIso_hom, ?_⟩
  have h1 : eFibre.hom ≫ (q ≫ inv σ_u) = q' := hPB1.isoIsPullback_hom_fst _ _ hPB2
  change q' ≫ σ_u = eFibre.hom ≫ q
  rw [← h1, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- **Étale invariance of local acyclicity**: for an étale morphism `u : W ⟶ X` and a geometric
point `w` of `W`, `f : X ⟶ S` is locally acyclic at `u(w)` relative to `K` iff `u ≫ f` is locally
acyclic at `w` relative to `u⁻¹ K`. -/
private theorem isLocallyAcyclicAt_of_etale_iff
    (B : BigEtaleSite.{0}) {W X S : Scheme.{0}} (hW : B.Contains W) (hX : B.Contains X)
    (hS : B.Contains S) (u : W ⟶ X) [Etale u] (f : X ⟶ S)
    (K : smallEtaleDerivedCategory X) (w : GeometricPoint W) :
    IsLocallyAcyclicAt B hW hS (u ≫ f) ((smallEtaleDerivedPullbackAb u).obj K) w ↔
      IsLocallyAcyclicAt B hX hS f K (w.map u) := by
  have hσu : IsIso (strictHenselizationSquareMap B hW hX u w) :=
    isIso_strictHenselizationSquareMap_of_etale B hW hX u w
  have hpt : (w.map u).map f = w.map (u ≫ f) := by
    cases w; simp [GeometricPoint.map, Category.assoc]
  let eSHom : strictHenselization B S hS ((w.map u).map f) ⟶
      strictHenselization B S hS (w.map (u ≫ f)) :=
    eqToHom (congrArg (strictHenselization B S hS) hpt)
  let eSInv : strictHenselization B S hS (w.map (u ≫ f)) ⟶
      strictHenselization B S hS ((w.map u).map f) :=
    eqToHom (congrArg (strictHenselization B S hS) hpt.symm)
  have : IsIso eSHom := inferInstanceAs (IsIso (eqToHom _))
  have heS_inv_hom : eSInv ≫ eSHom = 𝟙 _ := by simp [eSHom, eSInv]
  have heS_hom_inv : eSHom ≫ eSInv = 𝟙 _ := by simp [eSHom, eSInv]
  have hcomp_sq : strictHenselizationSquareMap B hW hX u w ≫
      strictHenselizationSquareMap B hX hS f (w.map u) ≫ eSHom =
      strictHenselizationSquareMap B hW hS (u ≫ f) w := by
    refine (existsUnique_strictHenselizationSquareMap B hW hS (u ≫ f) w).unique ⟨?_, ?_⟩
      ⟨strictHenselizationSquareMap_comp B hW hS (u ≫ f) w,
        geometricPointToStrictHenselization_strictHenselizationSquareMap B hW hS (u ≫ f) w⟩
    · dsimp only [eSHom]
      rw [Category.assoc, Category.assoc,
        Stacks.EtaleCohomology.SmoothBaseChange.eqToHom_strictHenselizationToBase hpt,
        strictHenselizationSquareMap_comp, ← Category.assoc,
        strictHenselizationSquareMap_comp, Category.assoc]
    · dsimp only [eSHom]
      rw [← Category.assoc, ← Category.assoc,
        geometricPointToStrictHenselization_strictHenselizationSquareMap,
        geometricPointToStrictHenselization_strictHenselizationSquareMap,
        Stacks.EtaleCohomology.SmoothBaseChange.geometricPointToStrictHenselization_eqToHom hpt]
      exact (congrArg (· ≫ geometricPointToStrictHenselization B S hS (w.map (u ≫ f)))
        (eqToHom_refl _ _)).trans (Category.id_comp _)
  have hiff : ∀ t : GeometricPoint (strictHenselization B S hS (w.map (u ≫ f))),
      IsIso ((vanishingCyclesFibreMap B hW hS (u ≫ f) w t).app
        ((smallEtaleDerivedPullbackAb u).obj K)) ↔
      IsIso ((vanishingCyclesFibreMap B hX hS f (w.map u) (t.map eSInv)).app K) := by
    intro t
    let t' := t.map eSInv
    let q := vanishingCyclesFibreToStrictHenselization B hX hS f (w.map u) t'
    let q' := vanishingCyclesFibreToStrictHenselization B hW hS (u ≫ f) w t
    obtain ⟨ι, hι_iso, hι⟩ :=
      exists_vanishingCyclesFibre_iso_of_etale B hW hX hS u f w hσu eSHom eSInv heS_inv_hom hcomp_sq t
    have key := NatTrans.congr_app (vanishingCyclesMap_pullback B hX hW u w q q' ι hι) K
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.associator_inv_app, Category.id_comp] at key
    have hres_iso : IsIso (smallEtaleDerivedGlobalSectionsRestriction ι) :=
      isIso_smallEtaleDerivedGlobalSectionsRestriction ι
    have hres_app : IsIso ((smallEtaleDerivedGlobalSectionsRestriction ι).app
        ((smallEtaleDerivedPullbackAb (q ≫ strictHenselizationToBase B X hX (w.map u))).obj K)) :=
      @NatIso.isIso_app_of_isIso _ _ _ _ _ _ (smallEtaleDerivedGlobalSectionsRestriction ι)
        hres_iso _
    rw [vanishingCyclesFibreMap_eq, vanishingCyclesFibreMap_eq]
    change IsIso ((vanishingCyclesMap B W hW w q').app ((smallEtaleDerivedPullbackAb u).obj K)) ↔
      IsIso ((vanishingCyclesMap B X hX (w.map u) q).app K)
    let tail_mor :=
      (smallEtaleDerivedGlobalSectionsRestriction ι).app
          ((smallEtaleDerivedPullbackAb (q ≫ strictHenselizationToBase B X hX (w.map u))).obj K) ≫
        (smallEtaleDerivedGlobalSections (vanishingCyclesFibre B hW hS (u ≫ f) w t)).map
          ((Functor.mapDerivedCategoryCompIsoOfCompIso
            (smallEtalePullbackAbCompIso ι (q ≫ strictHenselizationToBase B X hX (w.map u)) ≪≫
              eqToIso (congrArg (fun m : _ ⟶ X => smallEtalePullbackAb m)
                (comp_strictHenselizationToBase_of_comp B hX hW u w q q' ι hι)))).hom.app K)
    have hmid : IsIso tail_mor :=
      @IsIso.comp_isIso _ _ _ _ _ _ _ hres_app
        (Functor.map_isIso (smallEtaleDerivedGlobalSections _) _)
    constructor
    · intro hL
      have hRHS : IsIso ((vanishingCyclesMap B X hX (w.map u) q).app K ≫ tail_mor) := by
        dsimp only [tail_mor]
        rw [← key]
        exact @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance
          (@IsIso.comp_isIso _ _ _ _ _ _ _ hL
            (Functor.map_isIso (smallEtaleDerivedGlobalSections _) _))
      exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hmid hRHS
    · intro hR
      have hLHS : IsIso ((Functor.mapDerivedCategoryCompIsoOfCompIso
            (smallEtaleStalkPullbackAbIso u w.hom)).inv.app K ≫
          (vanishingCyclesMap B W hW w q').app ((smallEtaleDerivedPullbackAb u).obj K) ≫
          (smallEtaleDerivedGlobalSections _).map
            ((Functor.mapDerivedCategoryCompIsoOfCompIso
              (smallEtalePullbackAbCompIso (q' ≫ strictHenselizationToBase B W hW w) u)).hom.app K)) := by
        rw [key]
        exact @IsIso.comp_isIso _ _ _ _ _ _ _ hR hmid
      have h1 := @IsIso.of_isIso_comp_left _ _ _ _ _
        ((Functor.mapDerivedCategoryCompIsoOfCompIso (smallEtaleStalkPullbackAbIso u w.hom)).inv.app K)
        _ inferInstance hLHS
      exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _
        (Functor.map_isIso (smallEtaleDerivedGlobalSections _) _) h1
  constructor
  · intro hL t'
    have ht_back : (t'.map eSHom).map eSInv = t' := by
      cases t'; simp [GeometricPoint.map, Category.assoc, heS_hom_inv]
    rw [← ht_back]
    exact (hiff (t'.map eSHom)).1 (hL (t'.map eSHom))
  · intro hR t
    exact (hiff t).2 (hR (t.map eSInv))

/-! ### §3.3 Product Local Acyclicity via Tag 0F1J -/

/-- **Unit factorization for `pullback Λ c ⊣ pushforward Λ c`** on `DerivedModules Λ`: checked
directly via `derivedAdjunction_counit_fac` and triangle identities. -/
private theorem adjunction_unit_app_Qh (Λ : Type 1) [CommRing Λ] {T Z : Scheme.{0}} (c : T ⟶ Z)
    (J : HomotopyCategory (SheafOfModules.{1}
      (Stacks.SheafOfModules.Tensor.ringSheaf (ringedTopos Λ Z).O)) (.up ℤ)) :
    (adjunction Λ c).unit.app (DerivedCategory.Qh.obj J) ≫
        (pushforward Λ c).map ((derivedPullbackComparison (ringedToposHom Λ c)).app J) =
      DerivedCategory.Qh.map
          ((homotopyPullbackPushforwardAdjunction (ringedToposHom Λ c)).unit.app J) ≫
        (derivedPushforwardUnit (ringedToposHom Λ c)).app
          (((ringedToposHom Λ c).pullbackTopos.mapHomotopyCategory (.up ℤ)).obj J) := by
  apply ((adjunction Λ c).homEquiv _ _).symm.injective
  simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
  have hnat_c := (adjunction Λ c).counit.naturality ((derivedPullbackComparison (ringedToposHom Λ c)).app J)
  dsimp only [Functor.comp_map, Functor.id_map] at hnat_c
  rw [hnat_c, ← Category.assoc]
  change ((pullback Λ c).map ((adjunction Λ c).unit.app (DerivedCategory.Qh.obj J)) ≫
      (adjunction Λ c).counit.app ((pullback Λ c).obj (DerivedCategory.Qh.obj J))) ≫
      (derivedPullbackComparison (ringedToposHom Λ c)).app J = _
  rw [show (pullback Λ c).map ((adjunction Λ c).unit.app (DerivedCategory.Qh.obj J)) ≫
      (adjunction Λ c).counit.app ((pullback Λ c).obj (DerivedCategory.Qh.obj J)) = 𝟙 _ from
      (adjunction Λ c).left_triangle_components (DerivedCategory.Qh.obj J), Category.id_comp]
  have hcounit :
      (pullback Λ c).map ((derivedPushforwardUnit (ringedToposHom Λ c)).app
        (((ringedToposHom Λ c).pullbackTopos.mapHomotopyCategory (.up ℤ)).obj J)) ≫
      (adjunction Λ c).counit.app ((pullbackOnHomotopy (ringedToposHom Λ c)).obj J) =
      (derivedPullbackComparison (ringedToposHom Λ c)).app
        (((ringedToposHom Λ c).pushforwardTopos.mapHomotopyCategory (.up ℤ)).obj
          (((ringedToposHom Λ c).pullbackTopos.mapHomotopyCategory (.up ℤ)).obj J)) ≫
      DerivedCategory.Qh.map ((homotopyPullbackPushforwardAdjunction (ringedToposHom Λ c)).counit.app
        (((ringedToposHom Λ c).pullbackTopos.mapHomotopyCategory (.up ℤ)).obj J)) :=
    Stacks.Cohomology.DerivedPullbackOnRingedTopoi.derivedAdjunction_counit_fac
      (ringedToposHom Λ c) (isMorphismOfSites_ringedToposHom Λ c)
      (((ringedToposHom Λ c).pullbackTopos.mapHomotopyCategory (.up ℤ)).obj J)
  rw [hcounit]
  have hnat :
      (pullback Λ c).map (DerivedCategory.Qh.map
          ((homotopyPullbackPushforwardAdjunction (ringedToposHom Λ c)).unit.app J)) ≫
        (derivedPullbackComparison (ringedToposHom Λ c)).app
          (((ringedToposHom Λ c).pushforwardTopos.mapHomotopyCategory (.up ℤ)).obj
            (((ringedToposHom Λ c).pullbackTopos.mapHomotopyCategory (.up ℤ)).obj J)) =
      (derivedPullbackComparison (ringedToposHom Λ c)).app J ≫
        DerivedCategory.Qh.map (((ringedToposHom Λ c).pullbackTopos.mapHomotopyCategory (.up ℤ)).map
          ((homotopyPullbackPushforwardAdjunction (ringedToposHom Λ c)).unit.app J)) :=
    (derivedPullbackComparison (ringedToposHom Λ c)).naturality
      ((homotopyPullbackPushforwardAdjunction (ringedToposHom Λ c)).unit.app J)
  rw [← Category.assoc, hnat, Category.assoc, ← DerivedCategory.Qh.map_comp,
    show ((ringedToposHom Λ c).pullbackTopos.mapHomotopyCategory (.up ℤ)).map
        ((homotopyPullbackPushforwardAdjunction (ringedToposHom Λ c)).unit.app J) ≫
      (homotopyPullbackPushforwardAdjunction (ringedToposHom Λ c)).counit.app
        (((ringedToposHom Λ c).pullbackTopos.mapHomotopyCategory (.up ℤ)).obj J) = 𝟙 _ from
      (homotopyPullbackPushforwardAdjunction (ringedToposHom Λ c)).left_triangle_components J,
    DerivedCategory.Qh.map_id]
  exact (Category.comp_id _).symm

/-- Comparison isomorphism identifying `forgetDerived Z (pushforward c (Qh (ι J')))` with
`smallEtaleDerivedPushforwardAb c (forgetDerived T (Qh (ι J')))` for a bounded-below complex `J'`. -/
private def forgetDerived_pushforward_Qh_iso
    {T Z : Scheme.{0}} (c : T ⟶ Z)
    (J' : HomotopyCategory.Plus (SheafOfModules.{1}
      (Stacks.SheafOfModules.Tensor.ringSheaf (ringedTopos (ULift.{1} (ZMod 3)) T).O))) :
    let Λ := ULift.{1} (ZMod 3)
    (forgetDerived Λ Z).obj
        ((pushforward Λ c).obj (DerivedCategory.Qh.obj ((HomotopyCategory.Plus.ι _).obj J'))) ≅
      (smallEtaleDerivedPushforwardAb c).obj
        ((forgetDerived Λ T).obj (DerivedCategory.Qh.obj ((HomotopyCategory.Plus.ι _).obj J'))) :=
  let Λ := ULift.{1} (ZMod 3)
  let bIsoAb := Functor.boundedDerivedIso (smallEtalePushforwardAb c)
    (smallEtaleDerivedPushforwardAb c) (smallEtaleDerivedPushforwardAbUnit c)
    (fun K => Stacks.DerivedFunctor.exists_quasiIso_isKInjective K)
  let bIsoMod := Functor.boundedDerivedIso (ringedToposHom Λ c).pushforwardTopos (pushforward Λ c)
    (derivedPushforwardUnit (ringedToposHom Λ c))
    (exists_quasiIso_isKInjective (ringedTopos Λ T))
  let pfIso := pushforwardPlusForgetIso Λ c
  (forgetDerived Λ Z).mapIso (bIsoMod.app (DerivedCategory.Plus.Qh.obj J')).symm ≪≫
    DerivedCategory.Plus.ι.mapIso (pfIso.app (DerivedCategory.Plus.Qh.obj J')) ≪≫
    bIsoAb.app ((forgetDerivedPlus Λ T).obj (DerivedCategory.Plus.Qh.obj J'))

/-- `forgetDerived_pushforward_Qh_iso` intertwines `derivedPushforwardUnit` with
`smallEtaleDerivedPushforwardAbUnit` on bounded-below complexes. -/
private lemma forgetDerived_pushforward_unit_Qh
    {T Z : Scheme.{0}} (c : T ⟶ Z)
    (J' : HomotopyCategory.Plus (SheafOfModules.{1}
      (Stacks.SheafOfModules.Tensor.ringSheaf (ringedTopos (ULift.{1} (ZMod 3)) T).O))) :
    let Λ := ULift.{1} (ZMod 3)
    let J'₀ := (HomotopyCategory.Plus.ι _).obj J'
    (etaleToSheaf Λ Z).mapDerivedCategoryFactorsh.inv.app
        (((ringedToposHom Λ c).pushforwardTopos.mapHomotopyCategory (.up ℤ)).obj J'₀) ≫
      (forgetDerived Λ Z).map ((derivedPushforwardUnit (ringedToposHom Λ c)).app J'₀) ≫
      (forgetDerived_pushforward_Qh_iso c J').hom =
      DerivedCategory.Qh.map
          ((Functor.mapHomotopyCategoryCompIso (pushforwardEtaleToSheafIso Λ c) (.up ℤ)).hom.app J'₀ ≫
            (Functor.mapHomotopyCategoryCompIso (Iso.refl _) (.up ℤ)).inv.app J'₀) ≫
        (smallEtaleDerivedPushforwardAbUnit c).app
            (((etaleToSheaf Λ T).mapHomotopyCategory (.up ℤ)).obj J'₀) ≫
        (smallEtaleDerivedPushforwardAb c).map
            ((etaleToSheaf Λ T).mapDerivedCategoryFactorsh.inv.app J'₀) := by
  intro Λ J'₀
  set F_push := (ringedToposHom Λ c).pushforwardTopos
  let J'_ab : HomotopyCategory.Plus _ := (etaleToSheaf Λ T).mapHomotopyCategoryPlus.obj J'
  let bIsoAb := Functor.boundedDerivedIso (smallEtalePushforwardAb c)
    (smallEtaleDerivedPushforwardAb c) (smallEtaleDerivedPushforwardAbUnit c)
    (fun K => Stacks.DerivedFunctor.exists_quasiIso_isKInjective K)
  let bIsoMod := Functor.boundedDerivedIso F_push (pushforward Λ c)
    (derivedPushforwardUnit (ringedToposHom Λ c))
    (exists_quasiIso_isKInjective (ringedTopos Λ T))
  let pfIso := pushforwardPlusForgetIso Λ c
  have hfac_mod := Functor.boundedDerivedIso_hom_app F_push (pushforward Λ c)
    (derivedPushforwardUnit (ringedToposHom Λ c))
    (exists_quasiIso_isKInjective (ringedTopos Λ T)) J'
  have hfac_sq := Functor.rightDerivedFunctorPlusExactSquareIso_hom_app_Qh
    (pushforwardEtaleToSheafIso Λ c) (rightAcyclic_smallEtalePushforwardAb_etaleToSheaf Λ c) J'
  have hfac_ab := Functor.boundedDerivedIso_hom_app (smallEtalePushforwardAb c)
    (smallEtaleDerivedPushforwardAb c) (smallEtaleDerivedPushforwardAbUnit c)
    (fun K => Stacks.DerivedFunctor.exists_quasiIso_isKInjective K) J'_ab
  have h1 : (forgetDerived Λ Z).map ((derivedPushforwardUnit (ringedToposHom Λ c)).app J'₀) ≫
      (forgetDerived Λ Z).map (bIsoMod.inv.app (DerivedCategory.Plus.Qh.obj J')) =
      (forgetDerived Λ Z).map (DerivedCategory.Plus.ι.map (F_push.rightDerivedFunctorPlusUnith.app J')) := by
    rw [← (forgetDerived Λ Z).map_comp]
    congr 1
    change (derivedPushforwardUnit (ringedToposHom Λ c)).app ((HomotopyCategory.Plus.ι _).obj J') ≫
      bIsoMod.inv.app (DerivedCategory.Plus.Qh.obj J') = _
    rw [← hfac_mod, Category.assoc, Iso.hom_inv_id_app]
    erw [Category.comp_id]
  simp only [forgetDerived_pushforward_Qh_iso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  rw [← Category.assoc ((forgetDerived Λ Z).map _),
    show (forgetDerived Λ Z).map ((derivedPushforwardUnit (ringedToposHom Λ c)).app J'₀) ≫
      (forgetDerived Λ Z).map (bIsoMod.app (DerivedCategory.Plus.Qh.obj J')).inv =
      (forgetDerived Λ Z).map (DerivedCategory.Plus.ι.map (F_push.rightDerivedFunctorPlusUnith.app J')) from h1]
  have hsq' :
      DerivedCategory.Plus.ι.map ((forgetDerivedPlus Λ Z).map (F_push.rightDerivedFunctorPlusUnith.app J')) ≫
      DerivedCategory.Plus.ι.map (pfIso.hom.app (DerivedCategory.Plus.Qh.obj J')) =
      DerivedCategory.Plus.ι.map ((etaleToSheaf Λ Z).mapDerivedCategoryPlusFactorsh.hom.app
        (F_push.mapHomotopyCategoryPlus.obj J')) ≫
      DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Qh.map
        ((Functor.mapHomotopyCategoryPlusCompIso (pushforwardEtaleToSheafIso Λ c)).hom.app J' ≫
          (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl _)).inv.app J')) ≫
      DerivedCategory.Plus.ι.map ((smallEtalePushforwardAb c).rightDerivedFunctorPlusUnith.app J'_ab) ≫
      DerivedCategory.Plus.ι.map ((smallEtalePushforwardAb c).rightDerivedFunctorPlus.map
        ((etaleToSheaf Λ T).mapDerivedCategoryPlusFactorsh.inv.app J')) := by
    have h := congrArg DerivedCategory.Plus.ι.map hfac_sq
    rw [DerivedCategory.Plus.ι.map_comp, DerivedCategory.Plus.ι.map_comp,
      DerivedCategory.Plus.ι.map_comp, DerivedCategory.Plus.ι.map_comp] at h
    exact h
  have h2 : (etaleToSheaf Λ Z).mapDerivedCategoryFactorsh.inv.app
        ((F_push.mapHomotopyCategory (.up ℤ)).obj J'₀) ≫
      DerivedCategory.Plus.ι.map ((forgetDerivedPlus Λ Z).map (F_push.rightDerivedFunctorPlusUnith.app J')) ≫
      DerivedCategory.Plus.ι.map (pfIso.hom.app (DerivedCategory.Plus.Qh.obj J')) =
      DerivedCategory.Qh.map ((Functor.mapHomotopyCategoryCompIso (pushforwardEtaleToSheafIso Λ c) (.up ℤ)).hom.app J'₀ ≫
        (Functor.mapHomotopyCategoryCompIso (Iso.refl _) (.up ℤ)).inv.app J'₀) ≫
      DerivedCategory.Plus.ι.map ((smallEtalePushforwardAb c).rightDerivedFunctorPlusUnith.app J'_ab) ≫
      DerivedCategory.Plus.ι.map ((smallEtalePushforwardAb c).rightDerivedFunctorPlus.map
        ((etaleToSheaf Λ T).mapDerivedCategoryPlusFactorsh.inv.app J')) := by
    let mA := (etaleToSheaf Λ Z).mapDerivedCategoryFactorsh.inv.app
      ((F_push.mapHomotopyCategory (.up ℤ)).obj J'₀)
    let mB : DerivedCategory.Plus.ι.obj
          ((DerivedCategory.Plus.Qh ⋙ (etaleToSheaf Λ Z).mapDerivedCategoryPlus).obj
            (F_push.mapHomotopyCategoryPlus.obj J')) ⟶
        DerivedCategory.Plus.ι.obj
          (((etaleToSheaf Λ Z).mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).obj
            (F_push.mapHomotopyCategoryPlus.obj J')) :=
      DerivedCategory.Plus.ι.map ((etaleToSheaf Λ Z).mapDerivedCategoryPlusFactorsh.hom.app
        (F_push.mapHomotopyCategoryPlus.obj J'))
    let mC := DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Qh.map
        ((Functor.mapHomotopyCategoryPlusCompIso (pushforwardEtaleToSheafIso Λ c)).hom.app J' ≫
          (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl _)).inv.app J'))
    let mD := DerivedCategory.Plus.ι.map ((smallEtalePushforwardAb c).rightDerivedFunctorPlusUnith.app J'_ab)
    let mE := DerivedCategory.Plus.ι.map ((smallEtalePushforwardAb c).rightDerivedFunctorPlus.map
        ((etaleToSheaf Λ T).mapDerivedCategoryPlusFactorsh.inv.app J'))
    have hcan : mA ≫ mB = 𝟙 _ := Iso.inv_hom_id_app _ _
    refine (congrArg (mA ≫ ·) hsq').trans ?_
    change mA ≫ mB ≫ mC ≫ mD ≫ mE = mC ≫ mD ≫ mE
    rw [← Category.assoc mA mB, hcan, Category.id_comp]
  let mA₀ := (etaleToSheaf Λ Z).mapDerivedCategoryFactorsh.inv.app
    ((F_push.mapHomotopyCategory (.up ℤ)).obj J'₀)
  let mU₀ := DerivedCategory.Plus.ι.map ((forgetDerivedPlus Λ Z).map (F_push.rightDerivedFunctorPlusUnith.app J'))
  let mP₀ := DerivedCategory.Plus.ι.map (pfIso.hom.app (DerivedCategory.Plus.Qh.obj J'))
  let mB₀ := bIsoAb.hom.app ((forgetDerivedPlus Λ T).obj (DerivedCategory.Plus.Qh.obj J'))
  change mA₀ ≫ mU₀ ≫ mP₀ ≫ mB₀ = _
  have h2_assoc : mA₀ ≫ mU₀ ≫ mP₀ ≫ mB₀ =
      DerivedCategory.Qh.map ((Functor.mapHomotopyCategoryCompIso (pushforwardEtaleToSheafIso Λ c) (.up ℤ)).hom.app J'₀ ≫
        (Functor.mapHomotopyCategoryCompIso (Iso.refl _) (.up ℤ)).inv.app J'₀) ≫
      DerivedCategory.Plus.ι.map ((smallEtalePushforwardAb c).rightDerivedFunctorPlusUnith.app J'_ab) ≫
      DerivedCategory.Plus.ι.map ((smallEtalePushforwardAb c).rightDerivedFunctorPlus.map
        ((etaleToSheaf Λ T).mapDerivedCategoryPlusFactorsh.inv.app J')) ≫ mB₀ := by
    have h := congrArg (· ≫ mB₀) h2
    simp only [Category.assoc] at h
    exact (congrArg (mA₀ ≫ ·) (Category.assoc mU₀ mP₀ mB₀)).symm.trans h
  refine h2_assoc.trans ?_
  congr 1
  have hnat_b :
      DerivedCategory.Plus.ι.map ((smallEtalePushforwardAb c).rightDerivedFunctorPlus.map
        ((etaleToSheaf Λ T).mapDerivedCategoryPlusFactorsh.inv.app J')) ≫ mB₀ =
      bIsoAb.hom.app (DerivedCategory.Plus.Qh.obj J'_ab) ≫
        (smallEtaleDerivedPushforwardAb c).map
          (DerivedCategory.Plus.ι.map ((etaleToSheaf Λ T).mapDerivedCategoryPlusFactorsh.inv.app J')) :=
    bIsoAb.hom.naturality ((etaleToSheaf Λ T).mapDerivedCategoryPlusFactorsh.inv.app J')
  rw [hnat_b, ← Category.assoc, hfac_ab]
  rfl

/-- Homotopy-category level compatibility between `etaleToSheaf` and the pullback-pushforward unit. -/
private lemma etaleToSheaf_homotopy_unit_compat
    {T Z : Scheme.{0}} (c : T ⟶ Z)
    (J₀ : HomotopyCategory (SheafOfModules.{1}
      (Stacks.SheafOfModules.Tensor.ringSheaf (ringedTopos (ULift.{1} (ZMod 3)) Z).O)) (.up ℤ)) :
    let Λ := ULift.{1} (ZMod 3)
    ((etaleToSheaf Λ Z).mapHomotopyCategory (.up ℤ)).map
        ((homotopyPullbackPushforwardAdjunction (ringedToposHom Λ c)).unit.app J₀) ≫
      (Functor.mapHomotopyCategoryCompIso (pushforwardEtaleToSheafIso Λ c) (.up ℤ)).hom.app
        (((ringedToposHom Λ c).pullbackTopos.mapHomotopyCategory (.up ℤ)).obj J₀) ≫
      (Functor.mapHomotopyCategoryCompIso (Iso.refl _) (.up ℤ)).inv.app
        (((ringedToposHom Λ c).pullbackTopos.mapHomotopyCategory (.up ℤ)).obj J₀) ≫
      ((smallEtalePushforwardAb c).mapHomotopyCategory (.up ℤ)).map
        ((Functor.mapHomotopyCategoryCompIso (pullbackEtaleToSheafIso 3 c) (.up ℤ)).hom.app J₀) =
      (Adjunction.mapHomotopyCategoryAdjunction (smallEtaleAdjunctionAb c) (.up ℤ)).unit.app
        (((etaleToSheaf Λ Z).mapHomotopyCategory (.up ℤ)).obj J₀) := by
  intro Λ
  let C := J₀.as
  apply HomotopyCategory.eq_of_homotopy
  refine Homotopy.ofEq ?_
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  dsimp only [Functor.mapHomotopyCategory_map, HomologicalComplex.comp_f,
    Functor.mapHomotopyCategoryCompIso, Functor.mapHomologicalComplexCompIso,
    Adjunction.mapHomotopyCategoryAdjunction]
  change (etaleToSheaf Λ Z).map
      ((ringedToposHom Λ c).pullbackPushforwardAdjunctionTopos.unit.app (C.X n)) ≫
    ((pushforwardEtaleToSheafIso Λ c).hom.app ((ringedToposHom Λ c).pullbackTopos.obj (C.X n)) ≫
      𝟙 _ ≫ (smallEtalePushforwardAb c).map ((pullbackEtaleToSheafIso 3 c).hom.app (C.X n))) =
    (smallEtaleAdjunctionAb c).unit.app ((etaleToSheaf Λ Z).obj (C.X n))
  rw [Category.id_comp]
  exact etaleToSheaf_map_unit 3 c (C.X n)

/-- Abstracted compatibility square between `forgetDerived ((adjunction Λ c).unit)` and
`(smallEtaleDerivedAdjunctionAb c).unit` at `Qh J₀`, parameterized over `ePush` so the kernel
never unfolds `forgetDerived_pushforward_Qh_iso`. -/
private lemma forgetDerived_adjunction_unit_Qh_compat_aux
    {T Z : Scheme.{0}} (c : T ⟶ Z)
    (J₀ : HomotopyCategory (SheafOfModules.{1}
      (Stacks.SheafOfModules.Tensor.ringSheaf (ringedTopos (ULift.{1} (ZMod 3)) Z).O)) (.up ℤ))
    (ePush :
      let Λ := ULift.{1} (ZMod 3)
      (forgetDerived Λ Z).obj
          ((pushforward Λ c).obj (DerivedCategory.Qh.obj
            (((ringedToposHom Λ c).pullbackTopos.mapHomotopyCategory (.up ℤ)).obj J₀))) ≅
        (smallEtaleDerivedPushforwardAb c).obj
          ((forgetDerived Λ T).obj (DerivedCategory.Qh.obj
            (((ringedToposHom Λ c).pullbackTopos.mapHomotopyCategory (.up ℤ)).obj J₀))))
    (hPush_unit :
      let Λ := ULift.{1} (ZMod 3)
      let F_pull := (ringedToposHom Λ c).pullbackTopos
      let F_push := (ringedToposHom Λ c).pushforwardTopos
      (etaleToSheaf Λ Z).mapDerivedCategoryFactorsh.inv.app ((F_push.mapHomotopyCategory (.up ℤ)).obj ((F_pull.mapHomotopyCategory (.up ℤ)).obj J₀)) ≫
      (forgetDerived Λ Z).map ((derivedPushforwardUnit (ringedToposHom Λ c)).app ((F_pull.mapHomotopyCategory (.up ℤ)).obj J₀)) ≫
      ePush.hom =
      DerivedCategory.Qh.map ((Functor.mapHomotopyCategoryCompIso (pushforwardEtaleToSheafIso Λ c) (.up ℤ)).hom.app ((F_pull.mapHomotopyCategory (.up ℤ)).obj J₀) ≫
        (Functor.mapHomotopyCategoryCompIso (Iso.refl _) (.up ℤ)).inv.app ((F_pull.mapHomotopyCategory (.up ℤ)).obj J₀)) ≫
      (smallEtaleDerivedPushforwardAbUnit c).app (((etaleToSheaf Λ T).mapHomotopyCategory (.up ℤ)).obj ((F_pull.mapHomotopyCategory (.up ℤ)).obj J₀)) ≫
      (smallEtaleDerivedPushforwardAb c).map ((etaleToSheaf Λ T).mapDerivedCategoryFactorsh.inv.app ((F_pull.mapHomotopyCategory (.up ℤ)).obj J₀))) :
    let Λ := ULift.{1} (ZMod 3)
    ∃ eTarget : (forgetDerived Λ Z).obj
          ((pushforward Λ c).obj ((pullback Λ c).obj (DerivedCategory.Qh.obj J₀))) ≅
        (smallEtaleDerivedPushforwardAb c).obj
          ((smallEtaleDerivedPullbackAb c).obj ((forgetDerived Λ Z).obj (DerivedCategory.Qh.obj J₀))),
      (forgetDerived Λ Z).map ((adjunction Λ c).unit.app (DerivedCategory.Qh.obj J₀)) ≫
          eTarget.hom =
        (smallEtaleDerivedAdjunctionAb c).unit.app
          ((forgetDerived Λ Z).obj (DerivedCategory.Qh.obj J₀)) := by
  intro Λ
  set F_pull := (ringedToposHom Λ c).pullbackTopos
  set F_push := (ringedToposHom Λ c).pushforwardTopos
  have := isIso_derivedPullbackComparison_app_ringedToposHom Λ c J₀
  let eTarget : (forgetDerived Λ Z).obj ((pushforward Λ c).obj ((pullback Λ c).obj (DerivedCategory.Qh.obj J₀))) ≅
      (smallEtaleDerivedPushforwardAb c).obj
        ((smallEtaleDerivedPullbackAb c).obj ((forgetDerived Λ Z).obj (DerivedCategory.Qh.obj J₀))) :=
    (forgetDerived Λ Z).mapIso ((pushforward Λ c).mapIso
      (asIso ((derivedPullbackComparison (ringedToposHom Λ c)).app J₀))) ≪≫
    ePush ≪≫
    (smallEtaleDerivedPushforwardAb c).mapIso
      ((etaleToSheaf Λ T).mapDerivedCategoryFactorsh.app ((F_pull.mapHomotopyCategory (.up ℤ)).obj J₀) ≪≫
      DerivedCategory.Qh.mapIso
        ((Functor.mapHomotopyCategoryCompIso (pullbackEtaleToSheafIso 3 c) (.up ℤ)).app J₀) ≪≫
      ((smallEtalePullbackAb c).mapDerivedCategoryFactorsh.app
        (((etaleToSheaf Λ Z).mapHomotopyCategory (.up ℤ)).obj J₀)).symm ≪≫
      (smallEtaleDerivedPullbackAb c).mapIso ((etaleToSheaf Λ Z).mapDerivedCategoryFactorsh.app J₀).symm)
  refine ⟨eTarget, ?_⟩
  have hMod := congrArg (forgetDerived Λ Z).map (adjunction_unit_app_Qh Λ c J₀)
  rw [(forgetDerived Λ Z).map_comp, (forgetDerived Λ Z).map_comp] at hMod
  apply (cancel_epi ((etaleToSheaf Λ Z).mapDerivedCategoryFactorsh.inv.app J₀)).1
  have hAb := smallEtaleDerivedAdjunctionAb_unit_app_Qh c
    (((etaleToSheaf Λ Z).mapHomotopyCategory (.up ℤ)).obj J₀)
  have hnatAb := (smallEtaleDerivedAdjunctionAb c).unit.naturality
    ((etaleToSheaf Λ Z).mapDerivedCategoryFactorsh.inv.app J₀)
  dsimp only [Functor.comp_map, Functor.id_map] at hnatAb
  dsimp only [eTarget, Iso.trans_hom, Functor.mapIso_hom, asIso_hom, Iso.symm_hom]
  rw [reassoc_of% hMod]
  have hfac_nat :
      DerivedCategory.Qh.map (((etaleToSheaf Λ Z).mapHomotopyCategory (.up ℤ)).map
        ((homotopyPullbackPushforwardAdjunction (ringedToposHom Λ c)).unit.app J₀)) ≫
      (etaleToSheaf Λ Z).mapDerivedCategoryFactorsh.inv.app
        ((F_push.mapHomotopyCategory (.up ℤ)).obj ((F_pull.mapHomotopyCategory (.up ℤ)).obj J₀)) =
      (etaleToSheaf Λ Z).mapDerivedCategoryFactorsh.inv.app J₀ ≫
      (forgetDerived Λ Z).map (DerivedCategory.Qh.map
        ((homotopyPullbackPushforwardAdjunction (ringedToposHom Λ c)).unit.app J₀)) :=
    (etaleToSheaf Λ Z).mapDerivedCategoryFactorsh.inv.naturality
      ((homotopyPullbackPushforwardAdjunction (ringedToposHom Λ c)).unit.app J₀)
  rw [← Category.assoc ((etaleToSheaf Λ Z).mapDerivedCategoryFactorsh.inv.app J₀), ← hfac_nat,
    Category.assoc]
  rw [reassoc_of% hPush_unit]
  have hunit_homotopy := etaleToSheaf_homotopy_unit_compat c J₀
  have hnat_u :
      DerivedCategory.Qh.map (((smallEtalePushforwardAb c).mapHomotopyCategory (.up ℤ)).map
        ((Functor.mapHomotopyCategoryCompIso (pullbackEtaleToSheafIso 3 c) (.up ℤ)).hom.app J₀)) ≫
      (smallEtaleDerivedPushforwardAbUnit c).app
        (((smallEtalePullbackAb c).mapHomotopyCategory (.up ℤ)).obj
          (((etaleToSheaf Λ Z).mapHomotopyCategory (.up ℤ)).obj J₀)) =
      (smallEtaleDerivedPushforwardAbUnit c).app
        (((etaleToSheaf Λ T).mapHomotopyCategory (.up ℤ)).obj
          ((F_pull.mapHomotopyCategory (.up ℤ)).obj J₀)) ≫
      (smallEtaleDerivedPushforwardAb c).map (DerivedCategory.Qh.map
        ((Functor.mapHomotopyCategoryCompIso (pullbackEtaleToSheafIso 3 c) (.up ℤ)).hom.app J₀)) :=
    (smallEtaleDerivedPushforwardAbUnit c).naturality
      ((Functor.mapHomotopyCategoryCompIso (pullbackEtaleToSheafIso 3 c) (.up ℤ)).hom.app J₀)
  rw [← (smallEtaleDerivedPushforwardAb c).map_comp]
  have hclean :
      (etaleToSheaf Λ T).mapDerivedCategoryFactorsh.inv.app ((F_pull.mapHomotopyCategory (.up ℤ)).obj J₀) ≫
      ((etaleToSheaf Λ T).mapDerivedCategoryFactorsh.app ((F_pull.mapHomotopyCategory (.up ℤ)).obj J₀)).hom ≫
      DerivedCategory.Qh.map ((Functor.mapHomotopyCategoryCompIso (pullbackEtaleToSheafIso 3 c) (.up ℤ)).app J₀).hom ≫
      ((smallEtalePullbackAb c).mapDerivedCategoryFactorsh.app
        (((etaleToSheaf Λ Z).mapHomotopyCategory (.up ℤ)).obj J₀)).inv ≫
      (smallEtaleDerivedPullbackAb c).map ((etaleToSheaf Λ Z).mapDerivedCategoryFactorsh.app J₀).inv =
      DerivedCategory.Qh.map ((Functor.mapHomotopyCategoryCompIso (pullbackEtaleToSheafIso 3 c) (.up ℤ)).hom.app J₀) ≫
      ((smallEtalePullbackAb c).mapDerivedCategoryFactorsh.inv.app
        (((etaleToSheaf Λ Z).mapHomotopyCategory (.up ℤ)).obj J₀)) ≫
      (smallEtaleDerivedPullbackAb c).map ((etaleToSheaf Λ Z).mapDerivedCategoryFactorsh.inv.app J₀) := by
    rw [← Category.assoc]
    exact (congrArg (· ≫ _) (Iso.inv_hom_id ((etaleToSheaf Λ T).mapDerivedCategoryFactorsh.app _))).trans
      (Category.id_comp _)
  rw [hclean, (smallEtaleDerivedPushforwardAb c).map_comp, (smallEtaleDerivedPushforwardAb c).map_comp,
    ← Category.assoc ((smallEtaleDerivedPushforwardAbUnit c).app _), ← hnat_u]
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← DerivedCategory.Qh.map_comp,
    ← Category.assoc (DerivedCategory.Qh.map _), ← DerivedCategory.Qh.map_comp]
  have hEqQ :
      (((etaleToSheaf Λ Z).mapHomotopyCategory (.up ℤ)).map
          ((homotopyPullbackPushforwardAdjunction (ringedToposHom Λ c)).unit.app J₀) ≫
        (Functor.mapHomotopyCategoryCompIso (pushforwardEtaleToSheafIso Λ c) (.up ℤ)).hom.app _ ≫
        (Functor.mapHomotopyCategoryCompIso (Iso.refl _) (.up ℤ)).inv.app _) ≫
      ((smallEtalePushforwardAb c).mapHomotopyCategory (.up ℤ)).map
        ((Functor.mapHomotopyCategoryCompIso (pullbackEtaleToSheafIso 3 c) (.up ℤ)).hom.app J₀) =
      (Adjunction.mapHomotopyCategoryAdjunction (smallEtaleAdjunctionAb c) (.up ℤ)).unit.app
        (((etaleToSheaf Λ Z).mapHomotopyCategory (.up ℤ)).obj J₀) := by
    simpa only [Category.assoc] using hunit_homotopy
  rw [hEqQ, Category.assoc (DerivedCategory.Qh.map _), ← hAb]
  exact hnatAb.symm

/-- Auxiliary compatibility square between `forgetDerived ((adjunction Λ c).unit)` and
`(smallEtaleDerivedAdjunctionAb c).unit` at `Qh (ι J)` for a bounded-below complex `J`. -/
private lemma forgetDerived_adjunction_unit_Qh_compat
    {T Z : Scheme.{0}} (c : T ⟶ Z)
    (J : HomotopyCategory.Plus (SheafOfModules.{1}
      (Stacks.SheafOfModules.Tensor.ringSheaf (ringedTopos (ULift.{1} (ZMod 3)) Z).O))) :
    let Λ := ULift.{1} (ZMod 3)
    let J₀ := (HomotopyCategory.Plus.ι _).obj J
    ∃ eTarget : (forgetDerived Λ Z).obj
          ((pushforward Λ c).obj ((pullback Λ c).obj (DerivedCategory.Qh.obj J₀))) ≅
        (smallEtaleDerivedPushforwardAb c).obj
          ((smallEtaleDerivedPullbackAb c).obj ((forgetDerived Λ Z).obj (DerivedCategory.Qh.obj J₀))),
      (forgetDerived Λ Z).map ((adjunction Λ c).unit.app (DerivedCategory.Qh.obj J₀)) ≫
          eTarget.hom =
        (smallEtaleDerivedAdjunctionAb c).unit.app
          ((forgetDerived Λ Z).obj (DerivedCategory.Qh.obj J₀)) :=
  forgetDerived_adjunction_unit_Qh_compat_aux c ((HomotopyCategory.Plus.ι _).obj J)
    (forgetDerived_pushforward_Qh_iso c ((ringedToposHom (ULift.{1} (ZMod 3)) c).pullbackTopos.mapHomotopyCategoryPlus.obj J))
    (forgetDerived_pushforward_unit_Qh c ((ringedToposHom (ULift.{1} (ZMod 3)) c).pullbackTopos.mapHomotopyCategoryPlus.obj J))

/-- **Stalk-level compatibility between `(adjunction Λ c).unit` and `(smallEtaleDerivedAdjunctionAb c).unit`**
for `Λ = ULift (ZMod 3)` and any bounded-below object `A ∈ D⁺(Z_étale, ℤ/3)`: for any geometric
point `z : Spec Ω ⟶ Z`, `z⁻¹ (η_c(A))` is an isomorphism in `D(Spec Ω, ℤ/3)` iff the derived stalk
of the abelian unit `η_c(forget A)` at `z` is an isomorphism. -/
private theorem isIso_pullback_adjunction_unit_iff_smallEtaleDerivedStalkAb
    {T Z : Scheme.{0}} (c : T ⟶ Z) {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    (z : Spec (.of Ω) ⟶ Z)
    (A_plus : DerivedCategory.Plus (SheafOfModules.{1}
      (Stacks.SheafOfModules.Tensor.ringSheaf (ringedTopos (ULift.{1} (ZMod 3)) Z).O))) :
    IsIso ((pullback (ULift.{1} (ZMod 3)) z).map
        ((adjunction (ULift.{1} (ZMod 3)) c).unit.app (DerivedCategory.Plus.ι.obj A_plus))) ↔
      IsIso ((smallEtaleDerivedStalkAb z).map
        ((smallEtaleDerivedAdjunctionAb c).unit.app
          ((forgetDerived (ULift.{1} (ZMod 3)) Z).obj (DerivedCategory.Plus.ι.obj A_plus)))) := by
  let Λ := ULift.{1} (ZMod 3)
  let A := DerivedCategory.Plus.ι.obj A_plus
  -- Represent `A_plus` as `DerivedCategory.Plus.Qh.obj J` for a bounded-below complex `J`.
  obtain ⟨J, ⟨eJ⟩⟩ : ∃ J : HomotopyCategory.Plus _, Nonempty (DerivedCategory.Plus.Qh.obj J ≅ A_plus) :=
    ⟨_, ⟨DerivedCategory.Plus.Qh.objObjPreimageIso A_plus⟩⟩
  let eA : DerivedCategory.Qh.obj ((HomotopyCategory.Plus.ι _).obj J) ≅ A :=
    DerivedCategory.Plus.ι.mapIso eJ
  -- Naturality of both units reduces to `A = DerivedCategory.Qh.obj ((HomotopyCategory.Plus.ι _).obj J)`.
  have hLHS_iff : IsIso ((pullback Λ z).map ((adjunction Λ c).unit.app A)) ↔
      IsIso ((pullback Λ z).map ((adjunction Λ c).unit.app
        (DerivedCategory.Qh.obj ((HomotopyCategory.Plus.ι _).obj J)))) := by
    have hnat := (adjunction Λ c).unit.naturality eA.hom
    have hnat' := congrArg (pullback Λ z).map hnat
    simp only [Functor.map_comp, Functor.id_map] at hnat'
    constructor
    · intro h
      have : IsIso ((pullback Λ z).map ((adjunction Λ c).unit.app _) ≫
          (pullback Λ z).map ((pullback Λ c ⋙ pushforward Λ c).map eA.hom)) := by
        rw [← hnat']; exact @IsIso.comp_isIso _ _ _ _ _ _ _ (Functor.map_isIso _ _) h
      exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ (Functor.map_isIso _ _) this
    · intro h
      have : IsIso ((pullback Λ z).map eA.hom ≫ (pullback Λ z).map ((adjunction Λ c).unit.app A)) := by
        rw [hnat']; exact @IsIso.comp_isIso _ _ _ _ _ _ _ h (Functor.map_isIso _ _)
      exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ (Functor.map_isIso _ _) this
  have hRHS_iff : IsIso ((smallEtaleDerivedStalkAb z).map
        ((smallEtaleDerivedAdjunctionAb c).unit.app ((forgetDerived Λ Z).obj A))) ↔
      IsIso ((smallEtaleDerivedStalkAb z).map
        ((smallEtaleDerivedAdjunctionAb c).unit.app
          ((forgetDerived Λ Z).obj (DerivedCategory.Qh.obj ((HomotopyCategory.Plus.ι _).obj J))))) := by
    have hnat := (smallEtaleDerivedAdjunctionAb c).unit.naturality ((forgetDerived Λ Z).map eA.hom)
    have hnat' := congrArg (smallEtaleDerivedStalkAb z).map hnat
    simp only [Functor.map_comp, Functor.id_map] at hnat'
    constructor
    · intro h
      have : IsIso ((smallEtaleDerivedStalkAb z).map ((smallEtaleDerivedAdjunctionAb c).unit.app _) ≫
          (smallEtaleDerivedStalkAb z).map
            ((smallEtaleDerivedPullbackAb c ⋙ smallEtaleDerivedPushforwardAb c).map
              ((forgetDerived Λ Z).map eA.hom))) := by
        rw [← hnat']; exact @IsIso.comp_isIso _ _ _ _ _ _ _ (Functor.map_isIso _ _) h
      exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ (Functor.map_isIso _ _) this
    · intro h
      have : IsIso ((smallEtaleDerivedStalkAb z).map ((forgetDerived Λ Z).map eA.hom) ≫
          (smallEtaleDerivedStalkAb z).map ((smallEtaleDerivedAdjunctionAb c).unit.app _)) := by
        rw [hnat']; exact @IsIso.comp_isIso _ _ _ _ _ _ _ h (Functor.map_isIso _ _)
      exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ (Functor.map_isIso _ _) this
  change IsIso ((pullback Λ z).map ((adjunction Λ c).unit.app A)) ↔
    IsIso ((smallEtaleDerivedStalkAb z).map ((smallEtaleDerivedAdjunctionAb c).unit.app ((forgetDerived Λ Z).obj A)))
  rw [hLHS_iff, hRHS_iff]
  set J₀ := (HomotopyCategory.Plus.ι _).obj J
  obtain ⟨eTarget, hUnitSq⟩ := forgetDerived_adjunction_unit_Qh_compat c J
  -- Step 4: Now apply `pullback Λ z` / `smallEtaleDerivedStalkAb z`!
  -- `forgetDerived Λ (Spec Ω)` reflects isomorphisms, `pullbackForgetIso 3 z` commutes with `z⁻¹`,
  -- and `smallEtaleDerivedStalkAb z ≅ smallEtaleDerivedPullbackAb z ⋙ (Sheaf.Γ _ Ab).mapDerivedCategory`
  -- where `Sheaf.Γ (Spec Ω).smallEtaleTopology Ab` is an equivalence!
  have h1 : IsIso ((pullback Λ z).map ((adjunction Λ c).unit.app (DerivedCategory.Qh.obj J₀))) ↔
      IsIso ((smallEtaleDerivedPullbackAb z).map
        ((forgetDerived Λ Z).map ((adjunction Λ c).unit.app (DerivedCategory.Qh.obj J₀)))) := by
    rw [isIso_iff_isIso_forgetDerived_map Λ (Spec (.of Ω))]
    exact NatIso.isIso_map_iff (pullbackForgetIso 3 z) _
  have h2 : IsIso ((smallEtaleDerivedPullbackAb z).map
        ((forgetDerived Λ Z).map ((adjunction Λ c).unit.app (DerivedCategory.Qh.obj J₀)))) ↔
      IsIso ((smallEtaleDerivedPullbackAb z).map
        ((smallEtaleDerivedAdjunctionAb c).unit.app
          ((forgetDerived Λ Z).obj (DerivedCategory.Qh.obj J₀)))) := by
    rw [← hUnitSq, (smallEtaleDerivedPullbackAb z).map_comp]
    exact (isIso_comp_right_iff _ _).symm
  have h3 : IsIso ((smallEtaleDerivedPullbackAb z).map
        ((smallEtaleDerivedAdjunctionAb c).unit.app
          ((forgetDerived Λ Z).obj (DerivedCategory.Qh.obj J₀)))) ↔
      IsIso ((smallEtaleDerivedStalkAb z).map
        ((smallEtaleDerivedAdjunctionAb c).unit.app
          ((forgetDerived Λ Z).obj (DerivedCategory.Qh.obj J₀)))) := by
    have : HasLimitsOfSize.{0, 0} Ab.{1} := inferInstance
    have : HasSheafify (Spec (.of Ω)).smallEtaleTopology Ab.{1} := inferInstance
    have hEqΓ : (Sheaf.Γ (Spec (.of Ω)).smallEtaleTopology Ab.{1}).IsEquivalence :=
      isEquivalence_globalSections_of_isSepClosed Ω Ab.{1}
    have : PreservesLimitsOfSize.{0, 0} (Sheaf.Γ (Spec (.of Ω)).smallEtaleTopology Ab.{1}) :=
      inferInstance
    have : PreservesColimitsOfSize.{0, 0} (Sheaf.Γ (Spec (.of Ω)).smallEtaleTopology Ab.{1}) :=
      inferInstance
    have : PreservesFiniteLimits (Sheaf.Γ (Spec (.of Ω)).smallEtaleTopology Ab.{1}) :=
      PreservesLimitsOfSize.preservesFiniteLimits _
    have : PreservesFiniteColimits (Sheaf.Γ (Spec (.of Ω)).smallEtaleTopology Ab.{1}) :=
      PreservesColimitsOfSize.preservesFiniteColimits _
    have : (Sheaf.Γ (Spec (.of Ω)).smallEtaleTopology Ab.{1}).Additive :=
      Functor.additive_of_preserves_binary_products _
    let eStalk : smallEtaleDerivedPullbackAb z ⋙
          (Sheaf.Γ (Spec (.of Ω)).smallEtaleTopology Ab.{1}).mapDerivedCategory ≅
        smallEtaleDerivedStalkAb z :=
      Functor.mapDerivedCategoryCompIsoOfCompIso (geometricStalkPullbackSectionsAbIso z).symm
    rw [← NatIso.isIso_map_iff eStalk]
    refine ⟨fun h => @Functor.map_isIso _ _ _ _ _ _
      (Sheaf.Γ (Spec (.of Ω)).smallEtaleTopology Ab.{1}).mapDerivedCategory _ h, fun h => ?_⟩
    rw [DerivedCategory.isIso_iff]
    intro n
    have hΓ : IsIso ((DerivedCategory.homologyFunctor Ab.{1} n).map
        (((smallEtaleDerivedPullbackAb z ⋙
          (Sheaf.Γ (Spec (.of Ω)).smallEtaleTopology Ab.{1}).mapDerivedCategory).map
            ((smallEtaleDerivedAdjunctionAb c).unit.app
              ((forgetDerived Λ Z).obj (DerivedCategory.Qh.obj J₀)))))) :=
      @Functor.map_isIso _ _ _ _ _ _ _ _ h
    have hΓ' : IsIso ((Sheaf.Γ (Spec (.of Ω)).smallEtaleTopology Ab.{1}).map
        ((DerivedCategory.homologyFunctor _ n).map
          ((smallEtaleDerivedPullbackAb z).map
            ((smallEtaleDerivedAdjunctionAb c).unit.app
              ((forgetDerived Λ Z).obj (DerivedCategory.Qh.obj J₀)))))) :=
      (NatIso.isIso_map_iff
        (Stacks.Homology.derivedHomologyIso (Sheaf.Γ (Spec (.of Ω)).smallEtaleTopology Ab.{1}) n) _).1 hΓ
    exact isIso_of_reflects_iso _ (Sheaf.Γ (Spec (.of Ω)).smallEtaleTopology Ab.{1})
  exact h1.trans (h2.trans h3)

/-- **Fact B (strictly henselian base unit)**: if `S'` is equal to its own strict henselization at
`s'` and `t` is any geometric point of `Spec 𝒪^{sh}_{S', s'}`, then for `g : t.source ⟶ S'`, the
pullback `(s'.hom)⁻¹ (η_g(ℤ/3[0]))` is an isomorphism in `D(Spec κ(s'), ℤ/3)`. -/
private theorem isIso_pullback_unit_adjunction_unit_of_strictlyHenselian
    (B : BigEtaleSite.{0}) {S' : Scheme.{0}} (hS' : B.Contains S') (s' : GeometricPoint S')
    [IsIso (strictHenselizationToBase B S' hS' s')]
    (t : GeometricPoint (strictHenselization B S' hS' s')) :
    let Λ := ULift.{1} (ZMod 3)
    let g : t.source ⟶ S' := t.hom ≫ strictHenselizationToBase B S' hS' s'
    IsIso ((pullback Λ s'.hom).map ((adjunction Λ g).unit.app (unit Λ S'))) := by
  intro Λ g
  let unitPlus : DerivedCategory.Plus (SheafOfModules.{1}
      (Stacks.SheafOfModules.Tensor.ringSheaf (ringedTopos Λ S').O)) :=
    (DerivedCategory.Plus.singleFunctor _ 0).obj (SheafOfModules.unit _)
  have hunit_eq : DerivedCategory.Plus.ι.obj unitPlus = unit Λ S' := rfl
  rw [← hunit_eq, isIso_pullback_adjunction_unit_iff_smallEtaleDerivedStalkAb g s'.hom unitPlus]
  -- Compare `(forgetDerived Λ S').obj (unit Λ S')` with `smallEtaleConstantZModComplex S' 3`!
  let eUnit : (forgetDerived Λ S').obj (DerivedCategory.Plus.ι.obj unitPlus) ≅
      smallEtaleConstantZModComplex S' 3 :=
    ((etaleToSheaf Λ S').mapDerivedCategorySingleFunctor 0).app (SheafOfModules.unit _) ≪≫
      (DerivedCategory.singleFunctor _ 0).mapIso (etaleToSheafUnitIso 3 S')
  have hnat := (smallEtaleDerivedAdjunctionAb g).unit.naturality eUnit.hom
  have hnat' := congrArg (smallEtaleDerivedStalkAb s'.hom).map hnat
  simp only [Functor.map_comp] at hnat'
  suffices hC : IsIso ((smallEtaleDerivedStalkAb s'.hom).map
      ((smallEtaleDerivedAdjunctionAb g).unit.app (smallEtaleConstantZModComplex S' 3))) by
    have : IsIso ((smallEtaleDerivedStalkAb s'.hom).map
        ((smallEtaleDerivedAdjunctionAb g).unit.app ((forgetDerived Λ S').obj _)) ≫
        (smallEtaleDerivedStalkAb s'.hom).map
          ((smallEtaleDerivedPullbackAb g ⋙ smallEtaleDerivedPushforwardAb g).map eUnit.hom)) := by
      rw [← hnat']; exact @IsIso.comp_isIso _ _ _ _ _ _ _ (Functor.map_isIso _ _) hC
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ (Functor.map_isIso _ _) this
  -- Use `derivedStalk_unit_comp_derivedPushforwardStalkToStrictHenselizationSections` + Tag 03Q9!
  have : IsAffineHom g :=
    inferInstanceAs (IsAffineHom (t.hom ≫ strictHenselizationToBase B S' hS' s'))
  have : IsSeparated g := inferInstance
  have : QuasiSeparated g := IsSeparated.instQuasiSeparated g
  have h03Q9 := derivedPushforwardStalkFormula B hS' g s'
    ((smallEtaleDerivedPullbackAb g).obj (smallEtaleConstantZModComplex S' 3)) 0
    ((smallEtalePullbackAb g).isGE_obj_mapDerivedCategory (smallEtaleConstantZModComplex S' 3) 0
      (show (smallEtaleConstantZModComplex S' 3).IsGE 0 from inferInstanceAs
        (((DerivedCategory.singleFunctor (Sheaf S'.smallEtaleTopology Ab.{1}) 0).obj _).IsGE 0)))
  have key := derivedStalk_unit_comp_derivedPushforwardStalkToStrictHenselizationSections
    B hS' g s' (smallEtaleConstantZModComplex S' 3)
  suffices hV : IsIso ((vanishingCyclesMap B S' hS' s'
      (strictHenselizationBaseChangeToStrictHenselization B hS' g s')).app
        (smallEtaleConstantZModComplex S' 3)) by
    rw [← key] at hV
    have hmap : IsIso ((smallEtaleDerivedGlobalSections (strictHenselizationBaseChange B hS' g s')).map
        ((smallEtaleDerivedPullbackAbCompIsoQhLift
          (strictHenselizationBaseChangePullbackAbCompIso B hS' g s')).hom.app
            (smallEtaleConstantZModComplex S' 3))) :=
      Functor.map_isIso _ _
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _
      (@IsIso.comp_isIso _ _ _ _ _ _ _ h03Q9 hmap) hV
  -- Identify `strictHenselizationBaseChange B hS' g s' ≅ t.source` over `Spec 𝒪^{sh}_{S', s'}`!
  let π := strictHenselizationToBase B S' hS' s'
  let q_bc := strictHenselizationBaseChangeToStrictHenselization B hS' g s'
  let φ : t.source ⟶ strictHenselizationBaseChange B hS' g s' :=
    pullback.lift (𝟙 t.source) t.hom (Category.id_comp g)
  have hφ_iso : IsIso φ := ⟨⟨pullback.fst g π, by
    change pullback.lift (𝟙 t.source) t.hom (Category.id_comp g) ≫ pullback.fst g π = 𝟙 t.source
    exact pullback.lift_fst _ _ _, by
    change pullback.fst g π ≫ φ = 𝟙 (pullback g π)
    apply pullback.hom_ext
    · rw [Category.assoc, Category.id_comp]
      exact (congrArg (pullback.fst g π ≫ ·) (pullback.lift_fst _ _ _)).trans (Category.comp_id _)
    · apply (cancel_mono π).1
      rw [Category.assoc, Category.assoc, Category.id_comp]
      change pullback.fst g π ≫ (φ ≫ pullback.snd g π) ≫ π = pullback.snd g π ≫ π
      rw [pullback.lift_snd]
      exact pullback.condition⟩⟩
  have hφ_q : φ ≫ q_bc = t.hom := pullback.lift_snd _ _ _
  have ht_iso : IsIso ((smallEtaleDerivedGlobalSectionsRestriction t.hom).app
      (smallEtaleConstantZModComplex (strictHenselization B S' hS' s') 3)) :=
    isIso_smallEtaleDerivedGlobalSectionsRestriction_app_constantComplex_of_strictlyHenselian
      (geometricPointToStrictHenselization B S' hS' s')
      (geometricPointToStrictHenselization_base_default B S' hS' s') t.hom
      (AddCommGrpCat.of (ULift.{1} (ZMod 3)))
  have hq_iso : IsIso ((vanishingCyclesMap B S' hS' s' t.hom).app
      (smallEtaleConstantZModComplex S' 3)) :=
    (isIso_vanishingCyclesMap_app_iff B S' hS' s' t.hom _).2
      ((NatTrans.isIso_app_iff_of_iso _
        (smallEtaleDerivedPullbackAbConstantComplexIso
          (𝟙 _ ≫ π) (AddCommGrpCat.of (ULift.{1} (ZMod 3))))).2 ht_iso)
  rw [← hφ_q, vanishingCyclesMap_comp] at hq_iso
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.associator_inv_app,
    Functor.whiskerRight_app, Category.id_comp] at hq_iso
  have hφ_res : IsIso (smallEtaleDerivedGlobalSectionsRestriction φ) :=
    isIso_smallEtaleDerivedGlobalSectionsRestriction φ
  have htail : IsIso ((smallEtaleDerivedGlobalSectionsRestriction φ).app
        ((smallEtaleDerivedPullbackAb (q_bc ≫ strictHenselizationToBase B S' hS' s')).obj
          (smallEtaleConstantZModComplex S' 3)) ≫
      (smallEtaleDerivedGlobalSections t.source).map
        ((Functor.mapDerivedCategoryCompIsoOfCompIso
          (etaleStalkSectionsRestrictionCompIso B S' hS' s' q_bc φ)).hom.app
            (smallEtaleConstantZModComplex S' 3))) :=
    @IsIso.comp_isIso _ _ _ _ _ _ _
      (@NatIso.isIso_app_of_isIso _ _ _ _ _ _ (smallEtaleDerivedGlobalSectionsRestriction φ) hφ_res _)
      (Functor.map_isIso _ _)
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ htail hq_iso

/-- **Product Local Acyclicity in Characteristic 2 (via Tag 0F1J)**:
For ANY schemes `X, S` over a characteristic-2 field `K` and ANY `ZMod 3`-module sheaf `E` on `X`,
the projection `p_2 : X ×_K S ⟶ S` is locally acyclic at EVERY geometric point `x` of `X ×_K S`
relative to `p_1⁻¹ E`. -/
private theorem isLocallyAcyclicAt_product_of_char2
    (K : Type) [Field K] [CharP K 2]
    {X S : Scheme.{0}} (πX : X ⟶ Spec (.of K)) (πS : S ⟶ Spec (.of K))
    (B : BigEtaleSite.{0}) (hP : B.Contains (pullback πX πS)) (hS : B.Contains S)
    (E : EtaleModules.{0, 0} (ZMod 3) X) (x : GeometricPoint (pullback πX πS)) :
    IsLocallyAcyclicAt B hP hS (pullback.snd πX πS)
      ((smallEtaleDerivedPullbackAb (pullback.fst πX πS)).obj
        ((DerivedCategory.singleFunctor _ 0).obj
          ((etaleModuleUnderlyingAbelian X (ZMod 3)).obj E))) x := by
  let P := pullback πX πS
  let p₁ : P ⟶ X := pullback.fst πX πS
  let p₂ : P ⟶ S := pullback.snd πX πS
  -- Step 1: Reduce to the strictly henselian base `S' = Spec 𝒪^{sh}_{S, p₂(x)}`!
  let s := x.map p₂
  let π := strictHenselizationToBase B S hS s
  let S' := strictHenselization B S hS s
  let hS' := contains_strictHenselization B S hS s
  let X' := pullback p₂ π
  let hX' := Stacks.EtaleCohomology.SmoothBaseChange.contains_strictHenselizationBaseChange B hP hS p₂ x
  let x' := Stacks.EtaleCohomology.SmoothBaseChange.strictHenselizationBaseChangePoint B hS p₂ x
  let f' : X' ⟶ S' := pullback.snd p₂ π
  let p : X' ⟶ X := pullback.fst p₂ π ≫ p₁
  have hIsoBase := Stacks.EtaleCohomology.SmoothBaseChange.isIso_baseChangeStrictHenselizationMap B hS p₂ x
  have hIsoS' := Stacks.EtaleCohomology.SmoothBaseChange.isIso_strictHenselizationToBase_strictHenselizationBaseChangePoint hS p₂ x
  suffices hred : IsLocallyAcyclicAt B hX' hS' f'
      ((smallEtaleDerivedPullbackAb p).obj
        ((DerivedCategory.singleFunctor _ 0).obj
          ((etaleModuleUnderlyingAbelian X (ZMod 3)).obj E))) x' by
    have hred' : IsLocallyAcyclicAt B hX' hS' f'
        ((smallEtaleDerivedPullbackAb (pullback.fst p₂ π)).obj
          ((smallEtaleDerivedPullbackAb p₁).obj
            ((DerivedCategory.singleFunctor _ 0).obj
              ((etaleModuleUnderlyingAbelian X (ZMod 3)).obj E)))) x' :=
      (isLocallyAcyclicAt_iff_of_iso B hX' hS' f'
        ((Functor.mapDerivedCategoryCompIsoOfCompIso
          (smallEtalePullbackAbCompIso (pullback.fst p₂ π) p₁)).app _).symm x').1 hred
    have hdesc := Stacks.EtaleCohomology.SmoothBaseChange.isLocallyAcyclicAt_of_isPushout_of_isIso
      B hP hS hS' hX' (IsPullback.of_hasPullback p₂ π)
      ((smallEtaleDerivedPullbackAb p₁).obj
        ((DerivedCategory.singleFunctor _ 0).obj
          ((etaleModuleUnderlyingAbelian X (ZMod 3)).obj E)))
      (Stacks.EtaleCohomology.SmoothBaseChange.isPushout_strictHenselizationBaseChange B hP hS p₂ x)
      hred'
    rw [← Stacks.EtaleCohomology.SmoothBaseChange.strictHenselizationBaseChangePoint_map_fst hS p₂ x]
    exact hdesc
  -- Step 2: Lift `U E` to `E_mod : SheafOfModules (etaleRing (ULift (ZMod 3)) X)`!
  let Λ := ULift.{1} (ZMod 3)
  have hE3 : (3 : ℕ) • 𝟙 ((etaleModuleUnderlyingAbelian X (ZMod 3)).obj E) = 0 := by
    rw [nsmul_id_eq_zero_iff 3]
    intro U a
    let b : E.obj.obj U := a
    change (3 : ℕ) • b = 0
    rw [← Nat.cast_smul_eq_nsmul (ZMod 3), CharP.cast_eq_zero, zero_smul]
  obtain ⟨E_mod, ⟨eE_mod⟩⟩ := (mem_essImage_etaleToSheaf_iff 3 X _).2 hE3
  let E_D : DerivedModules Λ X := (DerivedCategory.singleFunctor _ 0).obj E_mod
  let A_plus : DerivedCategory.Plus (SheafOfModules.{1}
      (Stacks.SheafOfModules.Tensor.ringSheaf (ringedTopos Λ X').O)) :=
    ((ringedToposHom Λ p).pullbackTopos.mapDerivedCategoryPlus).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj E_mod)
  let A : DerivedModules Λ X' := (pullback Λ p).obj E_D
  let eA_plus : DerivedCategory.Plus.ι.obj A_plus ≅ A :=
    ((Stacks.Sheaves.DerivedPullback.derivedPullbackIsoMapDerived (ringedToposHom Λ p)).app E_D).symm
  let eA_ab : (forgetDerived Λ X').obj A ≅
      (smallEtaleDerivedPullbackAb p).obj
        ((DerivedCategory.singleFunctor _ 0).obj
          ((etaleModuleUnderlyingAbelian X (ZMod 3)).obj E)) :=
    (pullbackForgetIso 3 p).app E_D ≪≫
      (smallEtaleDerivedPullbackAb p).mapIso
        (((etaleToSheaf Λ X).mapDerivedCategorySingleFunctor 0).app E_mod ≪≫
          (DerivedCategory.singleFunctor _ 0).mapIso eE_mod)
  -- Check `hX'_pb : IsPullback p f' πX (π ≫ πS)`.
  have hX'_pb : IsPullback p f' πX (π ≫ πS) :=
    (IsPullback.of_hasPullback p₂ π).paste_horiz (IsPullback.of_hasPullback πX πS)
  -- Step 3: For each `t : GeometricPoint (Spec 𝒪^{sh}_{S', f'(x')})`, apply Tag 0F1J!
  intro t
  let π' := strictHenselizationToBase B S' hS' (x'.map f')
  let g : t.source ⟶ S' := t.hom ≫ π'
  let Y := pullback f' g
  let h : Y ⟶ X' := pullback.fst f' g
  let e : Y ⟶ t.source := pullback.snd f' g
  have hY : IsPullback h e f' g := IsPullback.of_hasPullback f' g
  have : IsAffineHom g := inferInstanceAs (IsAffineHom (t.hom ≫ π'))
  have : QuasiSeparated g := IsSeparated.instQuasiSeparated g
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hTor : HasTorAmplitudeGE Λ E_D 0 :=
    hasTorAmplitudeGE_singleFunctor_obj Λ E_mod (isFlat_of_fact_prime 3 E_mod) 0
  have h0F1J : IsIso (tensorBaseChangeMap Λ f' g h e hY.w A ((pullback Λ g).obj (unit Λ S'))) :=
    isIso_tensorBaseChangeMap_of_isUnit K 3 (isUnit_three_of_char2 K) πX (π ≫ πS) p f' hX'_pb
      g h e hY E_D ⟨0, inferInstance⟩ 0 hTor ((pullback Λ g).obj (unit Λ S'))
      ⟨0, isGE_pullback_obj Λ g (unit Λ S') 0 inferInstance⟩
  -- Identify `(id_A ⊗ (f')⁻¹ η_g(1)) ≫ tensorBaseChangeMap` with `η_h(A ⊗ (f')⁻¹ 1) ≫ Rh_* ι_iso`!
  let β := pullbackCompIso Λ h f' ≪≫ pullbackCongr Λ hY.w ≪≫ (pullbackCompIso Λ e g).symm
  let A' := ((tensor Λ X').obj A).obj ((pullback Λ f').obj (unit Λ S'))
  let u_g : unit Λ S' ⟶ (pushforward Λ g).obj ((pullback Λ g).obj (unit Λ S')) :=
    (adjunction Λ g).unit.app (unit Λ S')
  let Φ : A' ⟶ (pushforward Λ h).obj (((tensor Λ Y).obj ((pullback Λ h).obj A)).obj
        ((pullback Λ e).obj ((pullback Λ g).obj (unit Λ S')))) :=
    ((tensor Λ X').obj A).map ((pullback Λ f').map u_g) ≫
      tensorBaseChangeMap Λ f' g h e hY.w A ((pullback Λ g).obj (unit Λ S'))
  let ι_iso : (pullback Λ h).obj A' ≅
      ((tensor Λ Y).obj ((pullback Λ h).obj A)).obj
        ((pullback Λ e).obj ((pullback Λ g).obj (unit Λ S'))) :=
    (pullbackTensorIso Λ h).app (A, (pullback Λ f').obj (unit Λ S')) ≪≫
      ((tensor Λ Y).obj ((pullback Λ h).obj A)).mapIso (β.app (unit Λ S'))
  have hΦ_eq : Φ = (adjunction Λ h).unit.app A' ≫ (pushforward Λ h).map ι_iso.hom := by
    apply ((adjunction Λ h).homEquiv _ _).symm.injective
    dsimp only [Φ, tensorBaseChangeMap]
    rw [Stacks.Cohomology.AbstractKunnethMap.tensorBaseChangeMap_eq_adjunctionCupProductOfMaps]
    -- Use `homEquiv_naturality_left_symm` on LHS and RHS!
    have hR : ((adjunction Λ h).homEquiv A'
          (((tensor Λ Y).obj ((pullback Λ h).obj A)).obj
            ((pullback Λ e).obj ((pullback Λ g).obj (unit Λ S'))))).symm
        ((adjunction Λ h).unit.app A' ≫ (pushforward Λ h).map ι_iso.hom) = ι_iso.hom := by
      rw [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
      have hnat_c := (adjunction Λ h).counit.naturality ι_iso.hom
      dsimp only [Functor.comp_map, Functor.id_map] at hnat_c
      rw [hnat_c, ← Category.assoc]
      exact (congrArg (· ≫ ι_iso.hom) ((adjunction Λ h).left_triangle_components A')).trans
        (Category.id_comp ι_iso.hom)
    rw [hR, Adjunction.homEquiv_naturality_left_symm]
    unfold Stacks.Cohomology.KunnethMapOnRingedTopoi.adjunctionCupProductOfMaps
    erw [Equiv.symm_apply_apply]
    -- Naturality of `pullbackTensorIso Λ h` moves `(pullback Λ h).map (id ⊗ f'⁻¹ u_g)` past `pullbackTensorIso`!
    have hnatT := (pullbackTensorIso Λ h).hom.naturality
      ((𝟙 A, (pullback Λ f').map u_g) :
        (A, (pullback Λ f').obj (unit Λ S')) ⟶
        (A, (pullback Λ f').obj ((pushforward Λ g).obj ((pullback Λ g).obj (unit Λ S')))))
    have huncL : (Functor.uncurry.obj (tensor Λ X')).map
        ((𝟙 A, (pullback Λ f').map u_g) :
          (A, (pullback Λ f').obj (unit Λ S')) ⟶
          (A, (pullback Λ f').obj ((pushforward Λ g).obj ((pullback Λ g).obj (unit Λ S'))))) =
        ((tensor Λ X').obj A).map ((pullback Λ f').map u_g) := by
      simp [Functor.uncurry]
    dsimp only [Functor.comp_map, Functor.prod_map] at hnatT
    rw [huncL] at hnatT
    rw [← Category.assoc, hnatT, Category.assoc, ← Functor.map_comp]
    have hnatβ := β.hom.naturality u_g
    dsimp only [Functor.comp_map] at hnatβ
    have hsec : (pullback Λ h).map ((pullback Λ f').map u_g) ≫
        β.hom.app ((pushforward Λ g).obj ((pullback Λ g).obj (unit Λ S'))) ≫
        (pullback Λ e).map ((adjunction Λ g).counit.app ((pullback Λ g).obj (unit Λ S'))) =
        β.hom.app (unit Λ S') := by
      rw [← Category.assoc, hnatβ, Category.assoc, ← (pullback Λ e).map_comp,
        (adjunction Λ g).left_triangle_components, (pullback Λ e).map_id]
      exact Category.comp_id _
    dsimp only [ι_iso, Iso.trans_hom, Functor.mapIso_hom]
    congr 1
    have hpair :
        (Prod.mkHom ((pullback Λ h).map (𝟙 A)) ((pullback Λ h).map ((pullback Λ f').map u_g)) :
          ((pullback Λ h).obj A, (pullback Λ h).obj ((pullback Λ f').obj (unit Λ S'))) ⟶
          ((pullback Λ h).obj A, (pullback Λ h).obj ((pullback Λ f').obj ((pushforward Λ g).obj ((pullback Λ g).obj (unit Λ S')))))) ≫
        Prod.mkHom (𝟙 ((pullback Λ h).obj A))
          (β.hom.app ((pushforward Λ g).obj ((pullback Λ g).obj (unit Λ S'))) ≫
            (pullback Λ e).map ((adjunction Λ g).counit.app ((pullback Λ g).obj (unit Λ S')))) =
        Prod.mkHom (𝟙 ((pullback Λ h).obj A)) (β.hom.app (unit Λ S')) := by
      apply Prod.ext
      · change (pullback Λ h).map (𝟙 A) ≫ 𝟙 _ = 𝟙 _
        rw [(pullback Λ h).map_id, Category.id_comp]
      · exact hsec
    erw [hpair]
    simp [Functor.uncurry]
  -- Apply `pullback Λ x'.hom` to `Φ` and use Fact B!
  have hFactB : IsIso ((pullback Λ (x'.map f').hom).map u_g) :=
    isIso_pullback_unit_adjunction_unit_of_strictlyHenselian B hS' (x'.map f') t
  have hx'f'_u : IsIso ((pullback Λ x'.hom).map ((pullback Λ f').map u_g)) := by
    have hnat := (pullbackCompIso Λ x'.hom f').hom.naturality u_g
    dsimp only [Functor.comp_map] at hnat
    have : IsIso ((pullback Λ x'.hom).map ((pullback Λ f').map u_g) ≫
        (pullbackCompIso Λ x'.hom f').hom.app _) := by
      rw [hnat]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance hFactB
    exact IsIso.of_isIso_comp_right _ ((pullbackCompIso Λ x'.hom f').hom.app _)
  have hx'_tens : IsIso ((pullback Λ x'.hom).map (((tensor Λ X').obj A).map ((pullback Λ f').map u_g))) := by
    have hnat := (pullbackTensorIso Λ x'.hom).hom.naturality
      ((𝟙 A, (pullback Λ f').map u_g) :
        (A, (pullback Λ f').obj (unit Λ S')) ⟶
        (A, (pullback Λ f').obj ((pushforward Λ g).obj ((pullback Λ g).obj (unit Λ S')))))
    have hunc1 : (Functor.uncurry.obj (tensor Λ X')).map
        ((𝟙 A, (pullback Λ f').map u_g) :
          (A, (pullback Λ f').obj (unit Λ S')) ⟶
          (A, (pullback Λ f').obj ((pushforward Λ g).obj ((pullback Λ g).obj (unit Λ S'))))) =
        ((tensor Λ X').obj A).map ((pullback Λ f').map u_g) := by
      simp [Functor.uncurry]
    have hunc2 : (Functor.uncurry.obj (tensor Λ x'.source)).map
        (((pullback Λ x'.hom).map (𝟙 A), (pullback Λ x'.hom).map ((pullback Λ f').map u_g)) :
          ((pullback Λ x'.hom).obj A, (pullback Λ x'.hom).obj ((pullback Λ f').obj (unit Λ S'))) ⟶
          ((pullback Λ x'.hom).obj A, (pullback Λ x'.hom).obj ((pullback Λ f').obj ((pushforward Λ g).obj ((pullback Λ g).obj (unit Λ S')))))) =
        ((tensor Λ x'.source).obj ((pullback Λ x'.hom).obj A)).map
          ((pullback Λ x'.hom).map ((pullback Λ f').map u_g)) := by
      simp [Functor.uncurry]
    dsimp only [Functor.comp_map, Functor.prod_map] at hnat
    rw [hunc1, hunc2] at hnat
    have : IsIso ((pullback Λ x'.hom).map (((tensor Λ X').obj A).map ((pullback Λ f').map u_g)) ≫
        (pullbackTensorIso Λ x'.hom).hom.app
          (A, (pullback Λ f').obj ((pushforward Λ g).obj ((pullback Λ g).obj (unit Λ S'))))) := by
      rw [hnat]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance (Functor.map_isIso _ _)
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ inferInstance this
  have hx'_Φ : IsIso ((pullback Λ x'.hom).map Φ) := by
    dsimp only [Φ]
    rw [(pullback Λ x'.hom).map_comp]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ hx'_tens (Functor.map_isIso _ _)
  have hx'_unitA' : IsIso ((pullback Λ x'.hom).map ((adjunction Λ h).unit.app A')) := by
    rw [hΦ_eq, (pullback Λ x'.hom).map_comp] at hx'_Φ
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ (Functor.map_isIso _ _) hx'_Φ
  -- Transport `hx'_unitA'` along the iso `A ≅ A'`!
  let eAA' : A ≅ A' :=
    ((Stacks.DerivedTensor.RingedSite.DerivedTensorProduct.rightUnitorNatIso
      ⟨(ringedTopos Λ X').C, (ringedTopos Λ X').J, (ringedTopos Λ X').O⟩
      (Stacks.DerivedTensor.RingedSite.canonicalDerivedTensorProduct (ringedTopos Λ X').O)).app A).symm ≪≫
    ((tensor Λ X').obj A).mapIso (pullbackUnitIso Λ f').symm
  have hx'_unitA : IsIso ((pullback Λ x'.hom).map ((adjunction Λ h).unit.app A)) := by
    have hnat := congrArg (pullback Λ x'.hom).map ((adjunction Λ h).unit.naturality eAA'.hom)
    simp only [Functor.map_comp] at hnat
    have : IsIso ((pullback Λ x'.hom).map ((adjunction Λ h).unit.app A) ≫
        (pullback Λ x'.hom).map ((pullback Λ h ⋙ pushforward Λ h).map eAA'.hom)) := by
      rw [← hnat]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ (Functor.map_isIso _ _) hx'_unitA'
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ (Functor.map_isIso _ _) this
  -- Transport to `smallEtaleDerivedStalkAb x'.hom` of `(smallEtaleDerivedAdjunctionAb h).unit`!
  have hx'_unitPlus : IsIso ((pullback Λ x'.hom).map
      ((adjunction Λ h).unit.app (DerivedCategory.Plus.ι.obj A_plus))) := by
    have hnat := congrArg (pullback Λ x'.hom).map ((adjunction Λ h).unit.naturality eA_plus.hom)
    simp only [Functor.map_comp] at hnat
    have : IsIso ((pullback Λ x'.hom).map ((adjunction Λ h).unit.app (DerivedCategory.Plus.ι.obj A_plus)) ≫
        (pullback Λ x'.hom).map ((pullback Λ h ⋙ pushforward Λ h).map eA_plus.hom)) := by
      rw [← hnat]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ (Functor.map_isIso _ _) hx'_unitA
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ (Functor.map_isIso _ _) this
  have hStalkPlus : IsIso ((smallEtaleDerivedStalkAb x'.hom).map
      ((smallEtaleDerivedAdjunctionAb h).unit.app
        ((forgetDerived Λ X').obj (DerivedCategory.Plus.ι.obj A_plus)))) :=
    (isIso_pullback_adjunction_unit_iff_smallEtaleDerivedStalkAb h x'.hom A_plus).1 hx'_unitPlus
  -- Transport along `eA_plus` and `eA_ab` to `M_ab := p⁻¹ (U E)[0]`!
  let M_ab := (smallEtaleDerivedPullbackAb p).obj
    ((DerivedCategory.singleFunctor _ 0).obj ((etaleModuleUnderlyingAbelian X (ZMod 3)).obj E))
  let ePlusM : (forgetDerived Λ X').obj (DerivedCategory.Plus.ι.obj A_plus) ≅ M_ab :=
    (forgetDerived Λ X').mapIso eA_plus ≪≫ eA_ab
  have hStalkM : IsIso ((smallEtaleDerivedStalkAb x'.hom).map
      ((smallEtaleDerivedAdjunctionAb h).unit.app M_ab)) := by
    have hnat := congrArg (smallEtaleDerivedStalkAb x'.hom).map
      ((smallEtaleDerivedAdjunctionAb h).unit.naturality ePlusM.hom)
    simp only [Functor.map_comp, Functor.id_map] at hnat
    have : IsIso ((smallEtaleDerivedStalkAb x'.hom).map ePlusM.hom ≫
        (smallEtaleDerivedStalkAb x'.hom).map ((smallEtaleDerivedAdjunctionAb h).unit.app M_ab)) := by
      rw [hnat]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ hStalkPlus (Functor.map_isIso _ _)
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ (Functor.map_isIso _ _) this
  -- Step 4: Convert `hStalkM` to `IsIso ((vanishingCyclesFibreMap B hX' hS' f' x' t).app M_ab)`
  -- via Tag 03Q9 (`derivedPushforwardStalkFormula B`) + the iso `Y ×_{X'} X'_{x'} ≅ F_{x', t}`!
  have : QuasiSeparated h := instQuasiSeparatedFstScheme f' g
  have h03Q9 := derivedPushforwardStalkFormula B hX' h x'
    ((smallEtaleDerivedPullbackAb h).obj M_ab) 0
    ((smallEtalePullbackAb h).isGE_obj_mapDerivedCategory M_ab 0
      ((smallEtalePullbackAb p).isGE_obj_mapDerivedCategory _ 0 inferInstance))
  have key := derivedStalk_unit_comp_derivedPushforwardStalkToStrictHenselizationSections
    B hX' h x' M_ab
  have hV_bc : IsIso ((vanishingCyclesMap B X' hX' x'
      (strictHenselizationBaseChangeToStrictHenselization B hX' h x')).app M_ab) := by
    rw [← key]
    have hmap : IsIso ((smallEtaleDerivedGlobalSections (strictHenselizationBaseChange B hX' h x')).map
        ((smallEtaleDerivedPullbackAbCompIsoQhLift
          (strictHenselizationBaseChangePullbackAbCompIso B hX' h x')).hom.app M_ab)) :=
      Functor.map_isIso _ _
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ hStalkM
      (@IsIso.comp_isIso _ _ _ _ _ _ _ h03Q9 hmap)
  -- Identify `strictHenselizationBaseChange B hX' h x' ≅ vanishingCyclesFibre B hX' hS' f' x' t`!
  let σ' := strictHenselizationSquareMap B hX' hS' f' x'
  let p_sh := strictHenselizationToBase B X' hX' x'
  let qV : vanishingCyclesFibre B hX' hS' f' x' t ⟶ strictHenselization B X' hX' x' :=
    vanishingCyclesFibreToStrictHenselization B hX' hS' f' x' t
  let qBC : strictHenselizationBaseChange B hX' h x' ⟶ strictHenselization B X' hX' x' :=
    strictHenselizationBaseChangeToStrictHenselization B hX' h x'
  have hT : IsPullback qBC (pullback.fst h p_sh ≫ e) (p_sh ≫ f') g :=
    (IsPullback.of_hasPullback h p_sh).flip.paste_vert (IsPullback.of_hasPullback f' g)
  have hF : IsPullback qV (pullback.fst t.hom σ') (p_sh ≫ f') g :=
    (IsPullback.of_hasPullback t.hom σ').flip.of_iso
      (Iso.refl _) (Iso.refl _) (Iso.refl _) (asIso π')
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      (by simpa [σ', p_sh] using strictHenselizationSquareMap_comp B hX' hS' f' x')
      (by simp [g])
  let eFibre : vanishingCyclesFibre B hX' hS' f' x' t ≅ strictHenselizationBaseChange B hX' h x' :=
    hF.isoIsPullback _ _ hT
  let ψ : vanishingCyclesFibre B hX' hS' f' x' t ⟶ strictHenselizationBaseChange B hX' h x' :=
    eFibre.hom
  have hψ_iso : IsIso ψ := eFibre.isIso_hom
  have hψ_q : ψ ≫ qBC = qV := IsPullback.isoIsPullback_hom_fst _ _ _ _
  rw [vanishingCyclesFibreMap_eq]
  change IsIso ((vanishingCyclesMap B X' hX' x' qV).app M_ab)
  rw [← hψ_q, vanishingCyclesMap_comp]
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.associator_inv_app,
    Functor.whiskerRight_app, Category.id_comp]
  have hψ_res : IsIso (smallEtaleDerivedGlobalSectionsRestriction ψ) :=
    isIso_smallEtaleDerivedGlobalSectionsRestriction ψ
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ hV_bc
    (@IsIso.comp_isIso _ _ _ _ _ _ _
      (@NatIso.isIso_app_of_isIso _ _ _ _ _ _ (smallEtaleDerivedGlobalSectionsRestriction ψ) hψ_res _)
      (Functor.map_isIso _ _))

end LocalAcyclicityAndProperSpecialization

/-! ## §4. Projective Compactification, Local `t`-Shear, and Active-Pole Specialization -/

section ActivePoleSpecialization

open Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart HomogeneousLocalization
open scoped TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### §4.1 Algebraic Pullback Squares, Linear Algebra, and Base Change of `IsGAP` -/

/-- Pasting a monomorphism onto the right and bottom of a pullback square preserves `IsPullback`. -/
private lemma isPullback_comp_mono {𝒞 : Type*} [Category 𝒞] {P X Y Z W : 𝒞}
    {p₁ : P ⟶ X} {p₂ : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback p₁ p₂ f g) (m : Z ⟶ W) [Mono m] :
    IsPullback p₁ p₂ (f ≫ m) (g ≫ m) :=
  IsPullback.of_isLimit (PullbackCone.IsLimit.mk (by rw [← Category.assoc, h.w, Category.assoc])
    (fun s => h.lift s.fst s.snd (by
      have := s.condition
      simp only [← Category.assoc] at this
      exact (cancel_mono m).mp this))
    (fun s => h.lift_fst _ _ _)
    (fun s => h.lift_snd _ _ _)
    (fun s k hk1 hk2 => h.hom_ext (hk1.trans (h.lift_fst _ _ _).symm)
      (hk2.trans (h.lift_snd _ _ _).symm)))

/-- Localization away from an element is a pushout in `CommRingCat`:
`B ⊗_A A[1/a] ≅ B[1/φ(a)]`. -/
private lemma isPushout_localizationAway {A B : Type} [CommRing A] [CommRing B]
    (φ : A →+* B) (a : A) :
    let hunit : IsUnit (algebraMap B (Localization.Away (φ a)) (φ a)) :=
      IsLocalization.Away.algebraMap_isUnit (φ a)
    let liftHom : Localization.Away a →+* Localization.Away (φ a) :=
      IsLocalization.Away.lift a (g := (algebraMap B (Localization.Away (φ a))).comp φ) hunit
    IsPushout (CommRingCat.ofHom (algebraMap A (Localization.Away a)))
      (CommRingCat.ofHom φ) (CommRingCat.ofHom liftHom)
      (CommRingCat.ofHom (algebraMap B (Localization.Away (φ a)))) := by
  intro hunit liftHom
  have hw : CommRingCat.ofHom (algebraMap A (Localization.Away a)) ≫ CommRingCat.ofHom liftHom =
      CommRingCat.ofHom φ ≫ CommRingCat.ofHom (algebraMap B (Localization.Away (φ a))) := by
    refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
    exact IsLocalization.Away.lift_eq a hunit x
  let hs_unit (s : PushoutCocone (CommRingCat.ofHom (algebraMap A (Localization.Away a)))
      (CommRingCat.ofHom φ)) : IsUnit (s.inr.hom (φ a)) := by
    have heq : s.inr.hom (φ a) = s.inl.hom (algebraMap A (Localization.Away a) a) :=
      (congrArg (fun f => f.hom a) s.condition).symm
    rw [heq]
    exact (IsLocalization.Away.algebraMap_isUnit a).map s.inl.hom
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk hw
    (fun s => CommRingCat.ofHom (IsLocalization.Away.lift (φ a) (hs_unit s)))
    (fun s => by
      refine CommRingCat.hom_ext (IsLocalization.ringHom_ext (Submonoid.powers a) ?_)
      ext x
      have h1 : liftHom (algebraMap A (Localization.Away a) x) =
          algebraMap B (Localization.Away (φ a)) (φ x) := IsLocalization.Away.lift_eq a hunit x
      change IsLocalization.Away.lift (φ a) (hs_unit s)
          (liftHom (algebraMap A (Localization.Away a) x)) =
        s.inl.hom (algebraMap A (Localization.Away a) x)
      rw [h1, IsLocalization.Away.lift_eq]
      exact (congrArg (fun f => f.hom x) s.condition).symm)
    (fun s => by
      refine CommRingCat.hom_ext (RingHom.ext fun b => ?_)
      exact IsLocalization.Away.lift_eq (φ a) (hs_unit s) b)
    (fun s m _hm1 hm2 => by
      refine CommRingCat.hom_ext (IsLocalization.ringHom_ext (Submonoid.powers (φ a)) ?_)
      ext b
      change m.hom (algebraMap B (Localization.Away (φ a)) b) =
        IsLocalization.Away.lift (φ a) (hs_unit s) (algebraMap B (Localization.Away (φ a)) b)
      rw [IsLocalization.Away.lift_eq]
      exact congrArg (fun f => f.hom b) hm2))

/-- Base change of a principal open `Spec A[1/a] ⟶ Spec A` along `Spec φ : Spec B ⟶ Spec A`
is `Spec B[1/φ(a)] ⟶ Spec B`. -/
private lemma isPullback_specMap_away {A B : Type} [CommRing A] [CommRing B]
    (φ : A →+* B) (a : A) :
    let hunit : IsUnit (algebraMap B (Localization.Away (φ a)) (φ a)) :=
      IsLocalization.Away.algebraMap_isUnit (φ a)
    let liftHom : Localization.Away a →+* Localization.Away (φ a) :=
      IsLocalization.Away.lift a (g := (algebraMap B (Localization.Away (φ a))).comp φ) hunit
    IsPullback
      (Spec.map (CommRingCat.ofHom liftHom))
      (Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away (φ a)))))
      (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away a))))
      (Spec.map (CommRingCat.ofHom φ)) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout_localizationAway φ a)

/-- Abstract pullback square for principal open localization: if `T` is a localization of `S`
away from `φ f` and `ψ : R_f →+* T` commutes with `φ` on `R`, then `Spec T` is the pullback
of `Spec R_f ⟶ Spec R` along `Spec S ⟶ Spec R`. -/
private lemma isPullback_specMap_away_of_isLocalization
    {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    (φ : R →+* S) (f : R) [Algebra S T] [IsLocalization.Away (φ f) T]
    (ψ : Localization.Away f →+* T)
    (hψ : ∀ r : R, ψ (algebraMap R (Localization.Away f) r) = algebraMap S T (φ r)) :
    IsPullback
      (Spec.map (CommRingCat.ofHom ψ))
      (Spec.map (CommRingCat.ofHom (algebraMap S T)))
      (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f))))
      (Spec.map (CommRingCat.ofHom φ)) := by
  have hraw := isPullback_specMap_away φ f
  let eAlg := IsLocalization.algEquiv (Submonoid.powers (φ f)) (Localization.Away (φ f)) T
  let e : Localization.Away (φ f) ≃+* T := eAlg.toRingEquiv
  refine hraw.of_iso (Scheme.Spec.mapIso e.toCommRingCatIso.op).symm
    (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp)
  · simp only [Iso.refl_hom, Category.comp_id, Iso.symm_hom, Functor.mapIso_inv]
    change Spec.map (CommRingCat.ofHom _) =
      Spec.map e.toCommRingCatIso.inv ≫ Spec.map (CommRingCat.ofHom ψ)
    rw [← Spec.map_comp]
    congr 1
    refine CommRingCat.hom_ext (IsLocalization.ringHom_ext (Submonoid.powers f) ?_)
    refine RingHom.ext fun r => ?_
    apply e.injective
    change e (IsLocalization.Away.lift f
        (g := (algebraMap S (Localization.Away (φ f))).comp φ)
        (IsLocalization.Away.algebraMap_isUnit (φ f))
        (algebraMap R (Localization.Away f) r)) =
      e (e.symm (ψ (algebraMap R (Localization.Away f) r)))
    rw [RingEquiv.apply_symm_apply, IsLocalization.Away.lift_eq, hψ r]
    exact eAlg.commutes (φ r)
  · simp only [Iso.refl_hom, Category.comp_id, Iso.symm_hom, Functor.mapIso_inv]
    change Spec.map (CommRingCat.ofHom (algebraMap S _)) =
      Spec.map e.toCommRingCatIso.inv ≫ Spec.map (CommRingCat.ofHom (algebraMap S T))
    rw [← Spec.map_comp]
    congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun s => ?_)
    apply e.injective
    change e (algebraMap S (Localization.Away (φ f)) s) = e (e.symm (algebraMap S T s))
    rw [RingEquiv.apply_symm_apply]
    exact eAlg.commutes s

/-- `Spec (K[t][X₁, ..., X_{D'}])` is the fibre product `Spec K[X₁, ..., X_{D'}] ×_{Spec K} Spec K[t]`. -/
private lemma isPullback_mvPolyPoly_spec (K : Type) [Field K] (D' : ℕ) :
    IsPullback
      (Spec.map (CommRingCat.ofHom (MvPolynomial.map (Polynomial.C : K →+* Polynomial K) :
        MvPolynomial (Fin D') K →+* MvPolynomial (Fin D') (Polynomial K))))
      (Spec.map (CommRingCat.ofHom (MvPolynomial.C :
        Polynomial K →+* MvPolynomial (Fin D') (Polynomial K))))
      (Spec.map (CommRingCat.ofHom (MvPolynomial.C : K →+* MvPolynomial (Fin D') K)))
      (Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K))) := by
  let e := MvPolynomial.scalarRTensorAlgEquiv (R := K) (N := Polynomial K) (σ := Fin D')
  have hP : IsPushout
      (CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K))
      (CommRingCat.ofHom (MvPolynomial.C : K →+* MvPolynomial (Fin D') K))
      (CommRingCat.ofHom (MvPolynomial.C :
        Polynomial K →+* MvPolynomial (Fin D') (Polynomial K)))
      (CommRingCat.ofHom (MvPolynomial.map (Polynomial.C : K →+* Polynomial K) :
        MvPolynomial (Fin D') K →+* MvPolynomial (Fin D') (Polynomial K))) := by
    refine (CommRingCat.isPushout_tensorProduct K (Polynomial K) (MvPolynomial (Fin D') K)).of_iso
      (Iso.refl _) (Iso.refl _) (Iso.refl _) e.toRingEquiv.toCommRingCatIso
      (by simp) (by simp) ?_ ?_
    · refine CommRingCat.hom_ext (RingHom.ext fun p => ?_)
      change e (p ⊗ₜ[K] 1) = MvPolynomial.C p
      simpa [e] using e.commutes p
    · refine CommRingCat.hom_ext (RingHom.ext fun p => ?_)
      change e ((1 : Polynomial K) ⊗ₜ[K] p) = MvPolynomial.map Polynomial.C p
      induction p using MvPolynomial.induction_on with
      | C c =>
        have h1 : (1 : Polynomial K) ⊗ₜ[K] MvPolynomial.C c =
            Polynomial.C c ⊗ₜ[K] (1 : MvPolynomial (Fin D') K) := by
          rw [show MvPolynomial.C c = c • (1 : MvPolynomial (Fin D') K) by
              simp [Algebra.smul_def],
            TensorProduct.tmul_smul]
          simp [Algebra.smul_def]
        rw [h1, MvPolynomial.map_C]
        exact e.commutes (Polynomial.C c)
      | add p q hp hq => rw [TensorProduct.tmul_add, map_add, map_add, hp, hq]
      | mul_X p i hp =>
        have hmul : (1 : Polynomial K) ⊗ₜ[K] (p * MvPolynomial.X i) =
            ((1 : Polynomial K) ⊗ₜ[K] p) * ((1 : Polynomial K) ⊗ₜ[K] MvPolynomial.X i) := by
          simp [Algebra.TensorProduct.tmul_mul_tmul]
        rw [hmul, map_mul, map_mul, hp, MvPolynomial.map_X]
        congr 1
        change AddMonoidAlgebra.scalarTensorEquiv K (Polynomial K)
            ((1 : Polynomial K) ⊗ₜ[K] MvPolynomial.monomial (Finsupp.single i 1) 1) =
          MvPolynomial.monomial (Finsupp.single i 1) 1
        simp [AddMonoidAlgebra.scalarTensorEquiv, MvPolynomial.monomial]
  exact (isPullback_SpecMap_of_isPushout _ _ _ _ hP).flip

/-- **Tag 03S6 for `EtaleModules`**: extension by zero commutes with inverse image along any
pullback square. -/
private def etaleModuleExtensionByZeroBaseChangeIso_local (Λ : Type) [Ring Λ]
    {U X Y : Scheme.{0}} (j : U ⟶ X) [Etale j] (f : Y ⟶ X) :
    etaleModuleInverseImage.{0, 0} Λ (pullback.fst j f) ⋙
        etaleModuleExtensionByZero.{0, 0} Λ (pullback.snd j f) ≅
      etaleModuleExtensionByZero.{0, 0} Λ j ⋙ etaleModuleInverseImage.{0, 0} Λ f :=
  Adjunction.leftAdjointCompIso
    (etaleModuleInverseImageAdj.{0, 0} Λ (pullback.fst j f))
    (etaleModuleExtensionByZeroAdj.{0, 0} Λ (pullback.snd j f))
    ((etaleModuleExtensionByZeroAdj.{0, 0} Λ j).comp (etaleModuleInverseImageAdj.{0, 0} Λ f))
    (smallEtaleRestrictionPushforwardBaseChangeIso.{0, _, _} j f (ModuleCat.{1} Λ))

/-- Base change of extension by zero along an arbitrary `IsPullback` square with étale vertical maps. -/
private lemma nonempty_etaleModuleExtensionByZero_inverseImage_iso_of_isPullback
    (Λ : Type) [Ring Λ] {W U X Y : Scheme.{0}}
    {fst' : W ⟶ U} {snd' : W ⟶ Y} {j : U ⟶ X} {f : Y ⟶ X}
    [Etale j] [Etale snd'] (hsq : IsPullback fst' snd' j f)
    (F : EtaleModules.{0, 0} Λ U) :
    Nonempty ((etaleModuleExtensionByZero.{0, 0} Λ snd').obj
        ((etaleModuleInverseImage.{0, 0} Λ fst').obj F) ≅
      (etaleModuleInverseImage.{0, 0} Λ f).obj
        ((etaleModuleExtensionByZero.{0, 0} Λ j).obj F)) := by
  let e : W ≅ pullback j f := hsq.isoPullback
  have he_fst : e.hom ≫ pullback.fst j f = fst' := hsq.isoPullback_hom_fst
  have he_snd : e.hom ≫ pullback.snd j f = snd' := hsq.isoPullback_hom_snd
  have : IsIso e.hom := e.isIso_hom
  have : IsOpenImmersion e.hom := IsOpenImmersion.of_isIso e.hom
  have : Etale e.hom := inferInstance
  let e1 : (etaleModuleInverseImage.{0, 0} Λ fst').obj F ≅
      (etaleModuleInverseImage.{0, 0} Λ e.hom).obj
        ((etaleModuleInverseImage.{0, 0} Λ (pullback.fst j f)).obj F) :=
    eqToIso (congrArg (fun m => (etaleModuleInverseImage.{0, 0} Λ m).obj F) he_fst.symm) ≪≫
      (etaleModuleInverseImageCompIso.{0, 0} Λ e.hom (pullback.fst j f)).app F
  let e2 : (etaleModuleExtensionByZero.{0, 0} Λ snd').obj
        ((etaleModuleInverseImage.{0, 0} Λ fst').obj F) ≅
      (etaleModuleExtensionByZero.{0, 0} Λ (pullback.snd j f)).obj
        ((etaleModuleExtensionByZero.{0, 0} Λ e.hom).obj
          ((etaleModuleInverseImage.{0, 0} Λ e.hom).obj
            ((etaleModuleInverseImage.{0, 0} Λ (pullback.fst j f)).obj F))) :=
    (etaleModuleExtensionByZero.{0, 0} Λ snd').mapIso e1 ≪≫
      (etaleModuleExtensionByZeroCongrIso Λ he_snd.symm).app _ ≪≫
      (etaleModuleExtensionByZeroCompIso.{0, 0} Λ e.hom (pullback.snd j f)).app _
  let e3 : (etaleModuleExtensionByZero.{0, 0} Λ (pullback.snd j f)).obj
        ((etaleModuleExtensionByZero.{0, 0} Λ e.hom).obj
          ((etaleModuleInverseImage.{0, 0} Λ e.hom).obj
            ((etaleModuleInverseImage.{0, 0} Λ (pullback.fst j f)).obj F))) ≅
      (etaleModuleExtensionByZero.{0, 0} Λ (pullback.snd j f)).obj
        ((etaleModuleInverseImage.{0, 0} Λ (pullback.fst j f)).obj F) :=
    (etaleModuleExtensionByZero.{0, 0} Λ (pullback.snd j f)).mapIso
      ((etaleModuleInverseImageExtensionByZeroIsoOfIsIso Λ e.hom).app _)
  exact ⟨e2 ≪≫ e3 ≪≫ (etaleModuleExtensionByZeroBaseChangeIso_local Λ j f).app F⟩

/-- Given a linearly independent family `u : S → (ι → K)` over a field `K` and target values
`c : S → K`, there exists a vector `v : ι → K` with `∑ i, u m i * v i = c m` for all `m`. -/
private lemma exists_dot_eq_of_linearIndependent {K : Type*} [Field K]
    {ι S : Type*} [Fintype ι] [DecidableEq ι]
    (u : S → (ι → K)) (hu : LinearIndependent K u) (c : S → K) :
    ∃ v : ι → K, ∀ m : S, ∑ i : ι, u m i * v i = c m := by
  let f : (S →₀ K) →ₗ[K] (ι → K) := Finsupp.linearCombination K u
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective f (LinearMap.ker_eq_bot.mpr hu)
  let ψ : (ι → K) →ₗ[K] K := (Finsupp.linearCombination K c).comp g
  refine ⟨fun i => ψ (Pi.single i 1), fun m => ?_⟩
  have hsum : ∑ i : ι, u m i * ψ (Pi.single i 1) = ψ (u m) := by
    have hu_eq : u m = ∑ i : ι, u m i • Pi.single i (1 : K) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hu_eq]
    simp [map_sum, map_smul, smul_eq_mul]
  rw [hsum]
  have hfm : f (Finsupp.single m 1) = u m := by simp [f]
  have hgm : g (u m) = Finsupp.single m 1 := by
    rw [← hfm]
    exact congrArg (fun h : (S →₀ K) →ₗ[K] (S →₀ K) => h (Finsupp.single m 1)) hg
  change (Finsupp.linearCombination K c) (g (u m)) = c m
  rw [hgm]
  simp

private lemma geometricPoint_eq_of_hom {X : Scheme.{0}}
    {p : GeometricPoint X} {h : Spec (.of p.residueField) ⟶ X} (hh : h = p.hom) :
    (⟨p.residueField, h⟩ : GeometricPoint X) = p := by
  cases p; cases hh; rfl

/-- Over ANY `ZMod 2`-algebra `A` (without assuming `Spec A` is connected), adding a coboundary
`r ^ 2 - r` leaves the degree-2 Artin–Schreier sheaf `asSheafModN N g` unchanged up to isomorphism. -/
private lemma nonempty_asSheafModN_add_coboundary_iso (N : ℕ) {A : Type} [CommRing A]
    [Algebra (ZMod 2) A] (g r : A) :
    Nonempty (asSheafModN N (g + (r ^ 2 - r)) ≅ asSheafModN N g) := by
  let R₁ := Stacks.ArtinSchreier.Ring (ZMod 2) g
  let R₂ := Stacks.ArtinSchreier.Ring (ZMod 2) (g + (r ^ 2 - r))
  have hcard2 : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have h2R₁ : (2 : R₁) = 0 := by
    have h2A : (2 : A) = 0 := by
      simpa [hcard2] using Stacks.ArtinSchreier.card_cast_eq_zero (k := ZMod 2) (A := A)
    have h := congrArg (algebraMap A R₁) h2A
    rw [map_ofNat, map_zero] at h
    exact h
  have h2R₂ : (2 : R₂) = 0 := by
    have h2A : (2 : A) = 0 := by
      simpa [hcard2] using Stacks.ArtinSchreier.card_cast_eq_zero (k := ZMod 2) (A := A)
    have h := congrArg (algebraMap A R₂) h2A
    rw [map_ofNat, map_zero] at h
    exact h
  let t₁ : R₁ := AdjoinRoot.root (Stacks.ArtinSchreier.poly (ZMod 2) g)
  let t₂ : R₂ := AdjoinRoot.root (Stacks.ArtinSchreier.poly (ZMod 2) (g + (r ^ 2 - r)))
  have ht₁_sq : t₁ ^ 2 = t₁ + algebraMap A R₁ g := by
    have h := Stacks.ArtinSchreier.root_pow_card (ZMod 2) g
    rw [hcard2] at h
    exact h
  have ht₂_sq : t₂ ^ 2 = t₂ + algebraMap A R₂ (g + (r ^ 2 - r)) := by
    have h := Stacks.ArtinSchreier.root_pow_card (ZMod 2) (g + (r ^ 2 - r))
    rw [hcard2] at h
    exact h
  have h12 : Polynomial.eval₂ (algebraMap A R₁) (t₁ + algebraMap A R₁ r)
      (Stacks.ArtinSchreier.poly (ZMod 2) (g + (r ^ 2 - r))) = 0 := by
    change Polynomial.eval₂ (algebraMap A R₁) (t₁ + algebraMap A R₁ r)
      (Polynomial.X ^ Fintype.card (ZMod 2) - (Polynomial.X + Polynomial.C (g + (r ^ 2 - r)))) = 0
    rw [hcard2, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_add,
      Polynomial.eval₂_X, Polynomial.eval₂_C]
    simp only [map_add, map_sub, map_pow]
    linear_combination ht₁_sq + t₁ * algebraMap A R₁ r * h2R₁
  have h21 : Polynomial.eval₂ (algebraMap A R₂) (t₂ - algebraMap A R₂ r)
      (Stacks.ArtinSchreier.poly (ZMod 2) g) = 0 := by
    change Polynomial.eval₂ (algebraMap A R₂) (t₂ - algebraMap A R₂ r)
      (Polynomial.X ^ Fintype.card (ZMod 2) - (Polynomial.X + Polynomial.C g)) = 0
    rw [hcard2, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_add,
      Polynomial.eval₂_X, Polynomial.eval₂_C]
    have hadd : algebraMap A R₂ (g + (r ^ 2 - r)) =
        algebraMap A R₂ g + ((algebraMap A R₂ r) ^ 2 - algebraMap A R₂ r) := by
      simp [map_add, map_sub, map_pow]
    linear_combination ht₂_sq + hadd + ((algebraMap A R₂ r) ^ 2 - t₂ * algebraMap A R₂ r) * h2R₂
  let φ : R₂ →+* R₁ := AdjoinRoot.lift (algebraMap A R₁) (t₁ + algebraMap A R₁ r) h12
  let ψ : R₁ →+* R₂ := AdjoinRoot.lift (algebraMap A R₂) (t₂ - algebraMap A R₂ r) h21
  have hφψ : φ.comp ψ = RingHom.id R₁ := by
    refine AdjoinRoot.ringHom_ext ?_ ?_
    · refine RingHom.ext fun a => ?_
      change φ (ψ (AdjoinRoot.of _ a)) = AdjoinRoot.of _ a
      rw [AdjoinRoot.lift_of]
      exact AdjoinRoot.lift_of h12
    · change φ (ψ t₁) = t₁
      rw [show ψ t₁ = t₂ - algebraMap A R₂ r from AdjoinRoot.lift_root h21, map_sub,
        show φ t₂ = t₁ + algebraMap A R₁ r from AdjoinRoot.lift_root h12,
        show φ (algebraMap A R₂ r) = algebraMap A R₁ r from AdjoinRoot.lift_of h12]
      ring
  have hψφ : ψ.comp φ = RingHom.id R₂ := by
    refine AdjoinRoot.ringHom_ext ?_ ?_
    · refine RingHom.ext fun a => ?_
      change ψ (φ (AdjoinRoot.of _ a)) = AdjoinRoot.of _ a
      rw [AdjoinRoot.lift_of]
      exact AdjoinRoot.lift_of h21
    · change ψ (φ t₂) = t₂
      rw [show φ t₂ = t₁ + algebraMap A R₁ r from AdjoinRoot.lift_root h12, map_add,
        show ψ t₁ = t₂ - algebraMap A R₂ r from AdjoinRoot.lift_root h21,
        show ψ (algebraMap A R₁ r) = algebraMap A R₂ r from AdjoinRoot.lift_of h21]
      ring
  let eRing : R₂ ≃+* R₁ :=
    { toFun := φ, invFun := ψ, left_inv := RingHom.congr_fun hψφ, right_inv := RingHom.congr_fun hφψ,
      map_mul' := φ.map_mul', map_add' := φ.map_add' }
  let eCover : Spec (.of R₁) ≅ Spec (.of R₂) := Scheme.Spec.mapIso eRing.toCommRingCatIso.op
  have hw : asCoverHom g ≫ 𝟙 (Spec (.of A)) = eCover.hom ≫ asCoverHom (g + (r ^ 2 - r)) := by
    rw [Category.comp_id]
    change Spec.map (CommRingCat.ofHom (algebraMap A R₁)) =
      Spec.map eRing.toCommRingCatIso.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap A R₂))
    rw [← Spec.map_comp]
    congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
    exact (AdjoinRoot.lift_of h12).symm
  have hsq : IsPullback (asCoverHom g) eCover.hom (𝟙 (Spec (.of A))) (asCoverHom (g + (r ^ 2 - r))) :=
    (IsPullback.of_horiz_isIso ⟨hw.symm⟩).flip
  have : IsIntegralHom (asCoverHom (g + (r ^ 2 - r))) :=
    ((IsFinite.iff_isIntegralHom_and_locallyOfFiniteType _).1 inferInstance).1
  obtain ⟨eBC⟩ := nonempty_inverseImage_cokernel_unit_iso (ZMod N) (asCoverHom (g + (r ^ 2 - r)))
    (𝟙 (Spec (.of A))) eCover.hom (asCoverHom g) hsq (constSheafModN N (Spec (.of A)))
  let eId := (etaleModuleInverseImageIdIso.{0, 0} (ZMod N) (Spec (.of A))).app
  exact ⟨(eId (asSheafModN N (g + (r ^ 2 - r)))).symm ≪≫ eBC ≪≫
    Limits.cokernel.mapIso _ _ (eId _)
      ((etaleModuleInverseImage.{0, 0} (ZMod N) (asCoverHom g) ⋙
        etaleModuleDirectImage.{0, 0} (ZMod N) (asCoverHom g)).mapIso (eId _))
      ((etaleModuleInverseImageAdj.{0, 0} (ZMod N) (asCoverHom g)).unit.naturality (eId _).hom).symm⟩

/-- **Field base change preserves `IsGAP`** for any MDS cluster arrangement: if `D + 1` distinct
clusters vanish at `x ∈ Ω^D`, the first `D` determine `x` uniquely over `K` by `C.IsMDS`,
forcing `x ∈ φ(K)^D` and contradicting `C.IsGAP`. -/
private lemma baseChange_isGAP {K Ω : Type*} [Field K] [Field Ω] {D K_hyp M : ℕ}
    (C : ClusterArrangement K D K_hyp M) (hMDS : C.IsMDS) (hGAP : C.IsGAP) (φ : K →+* Ω) :
    (C.baseChange φ).IsGAP := by
  classical
  intro x
  let Z : Finset (Fin K_hyp) :=
    Finset.univ.filter fun j => MvPolynomial.eval x ((C.baseChange φ).linearPoly j) = 0
  let S : Finset (Fin M) := Z.image (C.baseChange φ).cluster
  change S.card ≤ D
  by_contra hgt
  push Not at hgt
  have hpick : ∀ m : S, ∃ j ∈ Z, C.cluster j = m.1 := fun m => Finset.mem_image.mp m.2
  let f : S → Fin K_hyp := fun m => (hpick m).choose
  have hf_Z : ∀ m : S, f m ∈ Z := fun m => (hpick m).choose_spec.1
  have hf_cl : ∀ m : S, C.cluster (f m) = m.1 := fun m => (hpick m).choose_spec.2
  obtain ⟨S₀, hS₀_sub, hS₀_card⟩ := Finset.exists_subset_card_eq (Nat.le_of_succ_le hgt)
  have hlinK : LinearIndependent K (fun m : S₀ => C.normal m.1) := hMDS S₀ (le_of_eq hS₀_card)
  obtain ⟨x_K, hx_K⟩ := exists_dot_eq_of_linearIndependent (fun m : S₀ => C.normal m.1) hlinK
    (fun m : S₀ => -C.const (f ⟨m.1, hS₀_sub m.2⟩))
  -- Show `x = φ ∘ x_K` because `φ ∘ C.normal m` (`m ∈ S₀`) spans all of `Fin D → Ω`!
  have hlinΩ : LinearIndependent Ω (fun m : S₀ => (C.baseChange φ).normal m.1) :=
    C.baseChange_isMDS φ hMDS S₀ (le_of_eq hS₀_card)
  have hspan_top : Submodule.span Ω (Set.range (fun m : S₀ => (C.baseChange φ).normal m.1)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hlinΩ, Fintype.card_coe, hS₀_card, Module.finrank_fin_fun]
  have hx_eq : ∀ i : Fin D, x i = φ (x_K i) := by
    let δ : (Fin D → Ω) →ₗ[Ω] Ω :=
      { toFun := fun v => ∑ i : Fin D, v i * (x i - φ (x_K i))
        map_add' := fun v₁ v₂ => by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun a v => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum] }
    have hδ_zero : ∀ v ∈ Set.range (fun m : S₀ => (C.baseChange φ).normal m.1), δ v = 0 := by
      rintro _ ⟨m, rfl⟩
      change ∑ i : Fin D, φ (C.normal m.1 i) * (x i - φ (x_K i)) = 0
      let ms : S := ⟨m.1, hS₀_sub m.2⟩
      have h1_ev : MvPolynomial.eval x ((C.baseChange φ).linearPoly (f ms)) = 0 :=
        (Finset.mem_filter.mp (hf_Z ms)).2
      rw [AffineHyperplaneArrangement.eval_linearPoly] at h1_ev
      have h1 : (∑ i : Fin D, φ (C.normal m.1 i) * x i) + φ (C.const (f ms)) = 0 := by
        simpa [ClusterArrangement.baseChange, AffineHyperplaneArrangement.baseChange,
          C.lin_eq_normal (f ms), hf_cl ms] using h1_ev
      have h2 : (∑ i : Fin D, φ (C.normal m.1 i) * φ (x_K i)) + φ (C.const (f ms)) = 0 := by
        have hK := congrArg φ (hx_K m)
        rw [map_sum, map_neg] at hK
        have hK' : ∑ i : Fin D, φ (C.normal m.1 i) * φ (x_K i) = -φ (C.const (f ms)) := by
          simpa [map_mul] using hK
        rw [hK', neg_add_cancel]
      have hsub : ((∑ i : Fin D, φ (C.normal m.1 i) * x i) + φ (C.const (f ms))) -
          ((∑ i : Fin D, φ (C.normal m.1 i) * φ (x_K i)) + φ (C.const (f ms))) = 0 := by
        rw [h1, h2, sub_self]
      simpa [mul_sub, Finset.sum_sub_distrib] using hsub
    have hker : Submodule.span Ω (Set.range (fun m : S₀ => (C.baseChange φ).normal m.1)) ≤
        LinearMap.ker δ := Submodule.span_le.mpr fun v hv => LinearMap.mem_ker.mpr (hδ_zero v hv)
    rw [hspan_top] at hker
    intro i
    have hi : δ (Pi.single i 1) = 0 := LinearMap.mem_ker.mp (hker Submodule.mem_top)
    have hi' : x i - φ (x_K i) = 0 := by
      change ∑ r : Fin D,
          Pi.single (M := fun _ : Fin D => Ω) i (1 : Ω) r * (x r - φ (x_K r)) = 0 at hi
      rw [Finset.sum_eq_single i] at hi
      · simpa using hi
      · intro r _ hri; simp [Pi.single_eq_of_ne hri]
      · intro hi''; exact absurd (Finset.mem_univ i) hi''
    exact sub_eq_zero.mp hi'
  -- Now all `m ∈ S` vanish at `x_K ∈ K^D`, contradicting `hGAP`!
  have hS_sub : S ⊆ (Finset.univ.filter fun j => MvPolynomial.eval x_K (C.linearPoly j) = 0).image
      C.cluster := by
    intro m hm
    refine Finset.mem_image.mpr ⟨f ⟨m, hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hf_cl ⟨m, hm⟩⟩
    rw [AffineHyperplaneArrangement.eval_linearPoly]
    apply φ.injective
    rw [map_zero, map_add, map_sum]
    have h1_ev : MvPolynomial.eval x ((C.baseChange φ).linearPoly (f ⟨m, hm⟩)) = 0 :=
      (Finset.mem_filter.mp (hf_Z ⟨m, hm⟩)).2
    rw [AffineHyperplaneArrangement.eval_linearPoly] at h1_ev
    have hEq : (∑ i : Fin D, φ (C.lin (f ⟨m, hm⟩) i * x_K i)) + φ (C.const (f ⟨m, hm⟩)) =
        (∑ i : Fin D, (C.baseChange φ).lin (f ⟨m, hm⟩) i * x i) + (C.baseChange φ).const (f ⟨m, hm⟩) := by
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, ← hx_eq i]
      rfl
    rw [hEq]
    exact h1_ev
  have hS_le : S.card ≤ D := (Finset.card_le_card hS_sub).trans (hGAP x_K)
  omega

/-! ### §4.2 Unified Étale-Correspondence Local-Acyclicity Criterion -/

/-- Canonical ring map `A_K[1/Q_bad] →+* A_Kt[1/(inc_K Q_bad * Q_good)]`. -/
private def awayBadToProd {K : Type} [Field K] {D' : ℕ}
    (Q_bad : MvPolynomial (Fin D') K) (Q_good : MvPolynomial (Fin D') (Polynomial K)) :
    Localization.Away Q_bad →+*
      Localization.Away (MvPolynomial.map Polynomial.C Q_bad * Q_good) :=
  IsLocalization.Away.lift Q_bad
    (g := (algebraMap (MvPolynomial (Fin D') (Polynomial K))
        (Localization.Away (MvPolynomial.map Polynomial.C Q_bad * Q_good))).comp
      (MvPolynomial.map Polynomial.C))
    (show IsUnit (algebraMap (MvPolynomial (Fin D') (Polynomial K))
        (Localization.Away (MvPolynomial.map Polynomial.C Q_bad * Q_good))
        (MvPolynomial.map Polynomial.C Q_bad)) from
      isUnit_of_dvd_unit (map_dvd _ (dvd_mul_right (MvPolynomial.map Polynomial.C Q_bad) Q_good))
        (IsLocalization.Away.algebraMap_isUnit (MvPolynomial.map Polynomial.C Q_bad * Q_good)))

/-- Canonical ring map `A_Kt[1/Q_good] →+* A_Kt[1/(inc_K Q_bad * Q_good)]`. -/
private def awayGoodToProd {K : Type} [Field K] {D' : ℕ}
    (Q_bad : MvPolynomial (Fin D') K) (Q_good : MvPolynomial (Fin D') (Polynomial K)) :
    Localization.Away Q_good →+*
      Localization.Away (MvPolynomial.map Polynomial.C Q_bad * Q_good) :=
  IsLocalization.Away.lift Q_good
    (g := algebraMap (MvPolynomial (Fin D') (Polynomial K))
      (Localization.Away (MvPolynomial.map Polynomial.C Q_bad * Q_good)))
    (isUnit_of_dvd_unit (map_dvd _ (dvd_mul_left Q_good (MvPolynomial.map Polynomial.C Q_bad)))
      (IsLocalization.Away.algebraMap_isUnit (MvPolynomial.map Polynomial.C Q_bad * Q_good)))

private lemma awayBadToProd_algebraMap {K : Type} [Field K] {D' : ℕ}
    (Q_bad : MvPolynomial (Fin D') K) (Q_good : MvPolynomial (Fin D') (Polynomial K))
    (p : MvPolynomial (Fin D') K) :
    awayBadToProd Q_bad Q_good
        (algebraMap (MvPolynomial (Fin D') K) (Localization.Away Q_bad) p) =
      algebraMap (MvPolynomial (Fin D') (Polynomial K))
        (Localization.Away (MvPolynomial.map Polynomial.C Q_bad * Q_good))
        (MvPolynomial.map Polynomial.C p) := by
  unfold awayBadToProd
  exact IsLocalization.Away.lift_eq (S := Localization.Away Q_bad) Q_bad _ p

private lemma awayGoodToProd_algebraMap {K : Type} [Field K] {D' : ℕ}
    (Q_bad : MvPolynomial (Fin D') K) (Q_good : MvPolynomial (Fin D') (Polynomial K))
    (p : MvPolynomial (Fin D') (Polynomial K)) :
    awayGoodToProd Q_bad Q_good
        (algebraMap (MvPolynomial (Fin D') (Polynomial K)) (Localization.Away Q_good) p) =
      algebraMap (MvPolynomial (Fin D') (Polynomial K))
        (Localization.Away (MvPolynomial.map Polynomial.C Q_bad * Q_good)) p := by
  unfold awayGoodToProd
  exact IsLocalization.Away.lift_eq (S := Localization.Away Q_good) Q_good _ p

/-- `A_Kt[1/(inc_K Q_bad * Q_good)]` is the localization of `A_Kt[1/Q_good]` away from
`algebraMap (inc_K Q_bad)`. -/
private lemma isLocalization_awayGoodToProd {K : Type} [Field K] {D' : ℕ}
    (Q_bad : MvPolynomial (Fin D') K) (Q_good : MvPolynomial (Fin D') (Polynomial K)) :
    letI : Algebra (Localization.Away Q_good)
        (Localization.Away (MvPolynomial.map Polynomial.C Q_bad * Q_good)) :=
      (awayGoodToProd Q_bad Q_good).toAlgebra
    IsLocalization.Away
      (algebraMap (MvPolynomial (Fin D') (Polynomial K)) (Localization.Away Q_good)
        (MvPolynomial.map Polynomial.C Q_bad))
      (Localization.Away (MvPolynomial.map Polynomial.C Q_bad * Q_good)) := by
  let A_Kt := MvPolynomial (Fin D') (Polynomial K)
  let q_b : A_Kt := MvPolynomial.map Polynomial.C Q_bad
  let L_g := Localization.Away Q_good
  let L_p := Localization.Away (q_b * Q_good)
  let _ : Algebra L_g L_p := (awayGoodToProd Q_bad Q_good).toAlgebra
  have hcomp : ∀ x : A_Kt, awayGoodToProd Q_bad Q_good (algebraMap A_Kt L_g x) =
      algebraMap A_Kt L_p x := fun x => by
    unfold awayGoodToProd
    exact IsLocalization.Away.lift_eq Q_good _ x
  refine IsLocalization.Away.mk (algebraMap A_Kt L_g q_b) ?_ ?_ ?_
  · change IsUnit (awayGoodToProd Q_bad Q_good (algebraMap A_Kt L_g q_b))
    rw [hcomp]
    exact isUnit_of_dvd_unit (map_dvd _ (dvd_mul_right q_b Q_good))
      (IsLocalization.Away.algebraMap_isUnit (q_b * Q_good))
  · intro z
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (q_b * Q_good) z
    refine ⟨n, algebraMap A_Kt L_g a *
        ↑((IsLocalization.Away.algebraMap_isUnit (S := L_g) Q_good).pow n).unit⁻¹, ?_⟩
    have hu_g : IsUnit (algebraMap A_Kt L_p Q_good ^ n) :=
      (isUnit_of_dvd_unit (map_dvd _ (dvd_mul_left Q_good q_b))
        (IsLocalization.Away.algebraMap_isUnit (q_b * Q_good))).pow n
    refine hu_g.mul_right_cancel ?_
    change z * (awayGoodToProd Q_bad Q_good (algebraMap A_Kt L_g q_b)) ^ n *
        algebraMap A_Kt L_p Q_good ^ n =
      awayGoodToProd Q_bad Q_good
          (algebraMap A_Kt L_g a *
            ↑((IsLocalization.Away.algebraMap_isUnit (S := L_g) Q_good).pow n).unit⁻¹) *
        algebraMap A_Kt L_p Q_good ^ n
    rw [hcomp, mul_assoc, ← mul_pow, ← map_mul, ha, map_mul, hcomp, mul_assoc]
    have hinv : awayGoodToProd Q_bad Q_good
          (↑((IsLocalization.Away.algebraMap_isUnit (S := L_g) Q_good).pow n).unit⁻¹) *
        algebraMap A_Kt L_p Q_good ^ n = 1 := by
      have h1 : (↑((IsLocalization.Away.algebraMap_isUnit (S := L_g) Q_good).pow n).unit⁻¹ : L_g) *
          algebraMap A_Kt L_g Q_good ^ n = 1 :=
        ((IsLocalization.Away.algebraMap_isUnit (S := L_g) Q_good).pow n).unit.inv_mul
      have h2 := congrArg (awayGoodToProd Q_bad Q_good) h1
      rw [map_mul, map_pow, hcomp Q_good, map_one] at h2
      exact h2
    rw [hinv, mul_one]
  · intro x y hxy
    obtain ⟨m, a, ha⟩ := IsLocalization.Away.surj Q_good x
    obtain ⟨k, b, hb⟩ := IsLocalization.Away.surj Q_good y
    let u_g : L_g := algebraMap A_Kt L_g Q_good
    have hprod_eq : algebraMap A_Kt L_p (a * Q_good ^ k) = algebraMap A_Kt L_p (b * Q_good ^ m) := by
      have h1 : awayGoodToProd Q_bad Q_good (x * u_g ^ (m + k)) =
          awayGoodToProd Q_bad Q_good (y * u_g ^ (m + k)) := by
        rw [map_mul, map_mul]
        exact congrArg (· * awayGoodToProd Q_bad Q_good (u_g ^ (m + k))) hxy
      have hL : x * u_g ^ (m + k) = algebraMap A_Kt L_g (a * Q_good ^ k) := by
        rw [pow_add, ← mul_assoc, ha, map_mul, map_pow]
      have hR : y * u_g ^ (m + k) = algebraMap A_Kt L_g (b * Q_good ^ m) := by
        rw [add_comm m k, pow_add, ← mul_assoc, hb, map_mul, map_pow]
      rw [hL, hR, hcomp, hcomp] at h1
      exact h1
    obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (q_b * Q_good) hprod_eq
    refine ⟨n, ?_⟩
    have hu_tot : IsUnit (u_g ^ (m + k + n)) := (IsLocalization.Away.algebraMap_isUnit Q_good).pow _
    refine hu_tot.mul_right_cancel ?_
    have hmap := congrArg (algebraMap A_Kt L_g) hn
    simp only [map_mul, map_pow] at hmap
    calc algebraMap A_Kt L_g q_b ^ n * x * u_g ^ (m + k + n)
        = algebraMap A_Kt L_g q_b ^ n * u_g ^ n * (x * u_g ^ m * u_g ^ k) := by ring
      _ = algebraMap A_Kt L_g q_b ^ n * u_g ^ n * (algebraMap A_Kt L_g a * u_g ^ k) := by rw [ha]
      _ = algebraMap A_Kt L_g q_b ^ n * u_g ^ n * (algebraMap A_Kt L_g b * u_g ^ m) := by
          simpa [u_g, mul_pow] using hmap
      _ = algebraMap A_Kt L_g q_b ^ n * u_g ^ n * (y * u_g ^ k * u_g ^ m) := by rw [hb]
      _ = algebraMap A_Kt L_g q_b ^ n * y * u_g ^ (m + k + n) := by ring

/-- Transporting `smallEtaleDerivedPullbackAb f` applied to a single-degree `EtaleModules` object
to `singleFunctor 0` of the `EtaleModules` inverse image. -/
private def smallEtaleDerivedPullbackAb_single_iso {X Y : Scheme.{0}} (f : Y ⟶ X)
    (F : EtaleModules.{0, 0} (ZMod 3) X) :
    (smallEtaleDerivedPullbackAb f).obj
        ((DerivedCategory.singleFunctor _ 0).obj
          ((etaleModuleUnderlyingAbelian X (ZMod 3)).obj F)) ≅
      (DerivedCategory.singleFunctor _ 0).obj
        ((etaleModuleUnderlyingAbelian Y (ZMod 3)).obj
          ((etaleModuleInverseImage.{0, 0} (ZMod 3) f).obj F)) :=
  ((smallEtalePullbackAb f).mapDerivedCategorySingleFunctor 0).app
      ((etaleModuleUnderlyingAbelian X (ZMod 3)).obj F) ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso
      (((etaleAbelianInverseImageIsoSmallEtalePullbackAb f).symm.app
          ((etaleModuleUnderlyingAbelian X (ZMod 3)).obj F)) ≪≫
        (etaleModuleUnderlyingAbelianInverseImageIso (ZMod 3) f).app F)

/-- **Unified étale-correspondence local-acyclicity criterion**: if on an open chart
`u_chart : Spec K[t][X₁,...,X_{D'}] ↪ P` over `Spec K[t]`, after localizing at `Q_good`
(nonvanishing at `p_V`), the pullback of `j_U : Spec A_rem ↪ P` is `D(Q_bad(X) * Q_good(t, X))`
and `g_rem` splits as `g_bad(X) + g_good(t, X)`, then `toBase : P ⟶ Spec K[t]` is locally acyclic
relative to `(j_U)_! (ℒ_{g_rem})[0]` at `p_V.map (j_V ≫ u_chart)`! -/
private theorem isLocallyAcyclicAt_of_chart_shear_split
    (K : Type) [Field K] [CharP K 2] [IsAlgClosed K]
    (B : BigEtaleSite.{0}) (hA : B.Contains (Spec (.of (Polynomial K))))
    {D' : ℕ} {P : Scheme.{0}} (hP : B.Contains P)
    (toBase : P ⟶ Spec (.of (Polynomial K)))
    {A_rem : Type} [CommRing A_rem] [Algebra (ZMod 2) A_rem]
    (g_rem : A_rem) (j_U : Spec (.of A_rem) ⟶ P) [IsOpenImmersion j_U]
    (u_chart : Spec (.of (MvPolynomial (Fin D') (Polynomial K))) ⟶ P) [IsOpenImmersion u_chart]
    (hu_base : u_chart ≫ toBase =
      Spec.map (CommRingCat.ofHom
        (MvPolynomial.C : Polynomial K →+* MvPolynomial (Fin D') (Polynomial K))))
    (Q_bad : MvPolynomial (Fin D') K)
    (Q_good : MvPolynomial (Fin D') (Polynomial K))
    (g_bad : Localization.Away Q_bad)
    (g_good : Localization.Away Q_good)
    (φ_rem : A_rem →+* Localization.Away (MvPolynomial.map Polynomial.C Q_bad * Q_good))
    (hsq : IsPullback
      (Spec.map (CommRingCat.ofHom φ_rem))
      (Spec.map (CommRingCat.ofHom (awayGoodToProd Q_bad Q_good)))
      j_U
      (Spec.map (CommRingCat.ofHom
        (algebraMap (MvPolynomial (Fin D') (Polynomial K)) (Localization.Away Q_good))) ≫ u_chart))
    (hphase : φ_rem g_rem = awayBadToProd Q_bad Q_good g_bad + awayGoodToProd Q_bad Q_good g_good)
    (p_V : GeometricPoint (Spec (.of (Localization.Away Q_good)))) :
    IsLocallyAcyclicAt B hP hA toBase
      ((DerivedCategory.singleFunctor _ 0).obj
        ((etaleModuleUnderlyingAbelian P (ZMod 3)).obj
          ((etaleModuleExtensionByZero.{0, 0} (ZMod 3) j_U).obj (asSheafModN 3 g_rem))))
      (p_V.map (Spec.map (CommRingCat.ofHom
        (algebraMap (MvPolynomial (Fin D') (Polynomial K)) (Localization.Away Q_good))) ≫
          u_chart)) := by
  let A_K := MvPolynomial (Fin D') K
  let A_Kt := MvPolynomial (Fin D') (Polynomial K)
  let inc_K : A_K →+* A_Kt := MvPolynomial.map Polynomial.C
  let Q_prod : A_Kt := inc_K Q_bad * Q_good
  let : Algebra (ZMod 2) (Localization.Away Q_bad) := algebraZMod2OfChar2 K _
  let : Algebra (ZMod 2) (Localization.Away Q_good) := algebraZMod2OfChar2 K _
  let : Algebra (ZMod 2) (Localization.Away Q_prod) := algebraZMod2OfChar2 K _
  let V : Scheme.{0} := Spec (.of (Localization.Away Q_good))
  let j_V : V ⟶ Spec (.of A_Kt) :=
    Spec.map (CommRingCat.ofHom (algebraMap A_Kt (Localization.Away Q_good)))
  have : IsOpenImmersion j_V := AlgebraicGeometry.IsOpenImmersion.of_isLocalization Q_good
  let R_W := Stacks.ArtinSchreier.Ring (ZMod 2) g_good
  let W : Scheme.{0} := Spec (.of R_W)
  let π_W : W ⟶ V := asCoverHom g_good
  have : Etale π_W := Stacks.ArtinSchreier.etale_coverHom (ZMod 2) (Localization.Away Q_good) g_good
  have : IsFinite π_W :=
    Stacks.ArtinSchreier.isFinite_coverHom (ZMod 2) (Localization.Away Q_good) g_good
  -- Step 1: Big-site containment of all auxiliary schemes from `hA : B.Contains (Spec K[t])`.
  have hB_K : B.Contains (Spec (.of K)) := by
    let ev0 : Spec (.of K) ⟶ Spec (.of (Polynomial K)) :=
      Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : K)))
    have : IsClosedImmersion ev0 := IsClosedImmersion.spec_of_surjective _ fun c =>
      ⟨Polynomial.C c, Polynomial.eval_C⟩
    exact Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact ev0 hA
  let X : Scheme.{0} := Spec (.of A_K)
  let S : Scheme.{0} := Spec (.of (Polynomial K))
  let πX : X ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (MvPolynomial.C : K →+* A_K))
  let πS : S ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K))
  have hB_X : B.Contains X := by
    have : LocallyOfFiniteType πX := by
      rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
      exact RingHom.finiteType_algebraMap.mpr inferInstance
    exact Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact πX hB_K
  have hB_Kt : B.Contains (Spec (.of A_Kt)) :=
    Scheme.size_lt_of_isOpenImmersion u_chart hP
  have hB_V : B.Contains V := Scheme.size_lt_of_isOpenImmersion j_V hB_Kt
  have hB_W : B.Contains W := Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact π_W hB_V
  have hB_prod : B.Contains (pullback πX πS) := Scheme.size_pullback_lt πX πS hB_X hA
  -- Step 2: Lift `p_V : Spec Ω ⟶ V` to `w : GeometricPoint W` along the Artin–Schreier cover `π_W`.
  let Ω := p_V.residueField
  let ρ_V : Localization.Away Q_good →+* Ω := (Scheme.Spec.preimage p_V.hom).unop.hom
  have hρ_V : Spec.map (CommRingCat.ofHom ρ_V) = p_V.hom := by
    have h1 := Scheme.Spec.map_preimage p_V.hom
    simpa [ρ_V] using h1
  let polyAS : Polynomial Ω := Polynomial.X ^ 2 - (Polynomial.X + Polynomial.C (ρ_V g_good))
  have hdeg_AS : polyAS.degree ≠ 0 := by
    have hnat : polyAS.natDegree = 2 := by
      have h1 : (Polynomial.X + Polynomial.C (ρ_V g_good) : Polynomial Ω).natDegree ≤ 1 :=
        (Polynomial.natDegree_add_le _ _).trans (by simp)
      have hlt : (Polynomial.X + Polynomial.C (ρ_V g_good) : Polynomial Ω).natDegree <
          (Polynomial.X ^ 2 : Polynomial Ω).natDegree := by
        rw [Polynomial.natDegree_X_pow]
        omega
      rw [show polyAS = Polynomial.X ^ 2 - (Polynomial.X + Polynomial.C (ρ_V g_good)) from rfl,
        Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
    intro h0
    have hnd : polyAS.natDegree = 0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    omega
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root polyAS hdeg_AS
  have hα_eval : Polynomial.eval₂ ρ_V α (Stacks.ArtinSchreier.poly (ZMod 2) g_good) = 0 := by
    have hcard2 : Fintype.card (ZMod 2) = 2 := ZMod.card 2
    change Polynomial.eval₂ ρ_V α
      (Polynomial.X ^ Fintype.card (ZMod 2) - (Polynomial.X + Polynomial.C g_good)) = 0
    rw [hcard2, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_add,
      Polynomial.eval₂_X, Polynomial.eval₂_C]
    have hr : Polynomial.eval α polyAS = 0 := hα
    simpa [polyAS, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C] using hr
  let ρ_W : R_W →+* Ω := AdjoinRoot.lift ρ_V α hα_eval
  let w : GeometricPoint W := ⟨Ω, Spec.map (CommRingCat.ofHom ρ_W)⟩
  have hw_V : w.map π_W = p_V :=
    geometricPoint_eq_of_hom (by
      change Spec.map (CommRingCat.ofHom ρ_W) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away Q_good) R_W)) = p_V.hom
      rw [← Spec.map_comp, ← hρ_V]
      congr 1
      refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
      exact AdjoinRoot.lift_of hα_eval)
  -- Step 3: Set up `u_prod : W ⟶ Spec A_Kt`, `u_P : W ⟶ P`, and the product iso `Spec A_Kt ≅ X ×_K S`.
  let u_prod : W ⟶ Spec (.of A_Kt) := π_W ≫ j_V
  let u_P : W ⟶ P := u_prod ≫ u_chart
  have : Etale u_prod := inferInstance
  have : Etale u_P := inferInstance
  have hpbProd := isPullback_mvPolyPoly_spec K D'
  let eProd : Spec (.of A_Kt) ≅ pullback πX πS := hpbProd.isoPullback
  let u_prod' : W ⟶ pullback πX πS := u_prod ≫ eProd.hom
  have : IsIso eProd.hom := eProd.isIso_hom
  have : IsOpenImmersion eProd.hom := IsOpenImmersion.of_isIso eProd.hom
  have : Etale eProd.hom := inferInstance
  have : Etale u_prod' := inferInstance
  have hu_base_eq : u_prod' ≫ pullback.snd πX πS = u_P ≫ toBase := by
    dsimp only [u_prod', u_P]
    rw [Category.assoc, hpbProd.isoPullback_hom_snd, Category.assoc u_prod, hu_base]
  have hu_fst_eq : u_prod' ≫ pullback.fst πX πS = u_prod ≫ Spec.map (CommRingCat.ofHom inc_K) := by
    dsimp only [u_prod']
    rw [Category.assoc, hpbProd.isoPullback_hom_fst]
  -- Step 4: Product local acyclicity on `pullback πX πS` pulled back along étale `u_prod'`.
  let j_bad : Spec (.of (Localization.Away Q_bad)) ⟶ X :=
    Spec.map (CommRingCat.ofHom (algebraMap A_K (Localization.Away Q_bad)))
  have : IsOpenImmersion j_bad := AlgebraicGeometry.IsOpenImmersion.of_isLocalization Q_bad
  let E : EtaleModules.{0, 0} (ZMod 3) X :=
    (etaleModuleExtensionByZero.{0, 0} (ZMod 3) j_bad).obj (asSheafModN 3 g_bad)
  have hla_prod := isLocallyAcyclicAt_product_of_char2 K πX πS B hB_prod hA E (w.map u_prod')
  have hla_W_prod : IsLocallyAcyclicAt B hB_W hA (u_prod' ≫ pullback.snd πX πS)
      ((smallEtaleDerivedPullbackAb u_prod').obj
        ((smallEtaleDerivedPullbackAb (pullback.fst πX πS)).obj
          ((DerivedCategory.singleFunctor _ 0).obj
            ((etaleModuleUnderlyingAbelian X (ZMod 3)).obj E)))) w :=
    (isLocallyAcyclicAt_of_etale_iff B hB_W hB_prod hA u_prod' (pullback.snd πX πS) _ w).2 hla_prod
  -- Step 5: Identify the two pullbacks to `W` via base change on `W_0 = Spec (R_W[1/q_W])`!
  let φ_K_W : A_K →+* R_W :=
    (algebraMap (Localization.Away Q_good) R_W).comp
      ((algebraMap A_Kt (Localization.Away Q_good)).comp inc_K)
  let q_W : R_W := φ_K_W Q_bad
  let W_0 : Scheme.{0} := Spec (.of (Localization.Away q_W))
  let : Algebra (ZMod 2) (Localization.Away q_W) :=
    letI : Algebra (Localization.Away Q_good) R_W := inferInstance
    letI : Algebra K R_W := Algebra.compHom R_W
      ((algebraMap (Localization.Away Q_good) R_W).comp (algebraMap K (Localization.Away Q_good)))
    letI : Algebra K (Localization.Away q_W) := Algebra.compHom (Localization.Away q_W)
      ((algebraMap R_W (Localization.Away q_W)).comp (algebraMap K R_W))
    algebraZMod2OfChar2 K (Localization.Away q_W)
  let j_W0 : W_0 ⟶ W := Spec.map (CommRingCat.ofHom (algebraMap R_W (Localization.Away q_W)))
  have : IsOpenImmersion j_W0 := AlgebraicGeometry.IsOpenImmersion.of_isLocalization q_W
  -- Right pullback square: `Spec (Away Q_bad) ×_X W ≅ W_0`.
  have hpb_bad_raw := isPullback_specMap_away φ_K_W Q_bad
  let lift_bad_W0 : Localization.Away Q_bad →+* Localization.Away q_W :=
    IsLocalization.Away.lift Q_bad
      (g := (algebraMap R_W (Localization.Away q_W)).comp φ_K_W)
      (IsLocalization.Away.algebraMap_isUnit q_W)
  have hmap_W_X : Spec.map (CommRingCat.ofHom φ_K_W) = u_prod ≫ Spec.map (CommRingCat.ofHom inc_K) := by
    dsimp only [u_prod, π_W, j_V, asCoverHom, Stacks.ArtinSchreier.coverHom, φ_K_W]
    rw [← Spec.map_comp, ← Spec.map_comp]
    rfl
  have hpb_bad : IsPullback (Spec.map (CommRingCat.ofHom lift_bad_W0)) j_W0 j_bad
      (u_prod ≫ Spec.map (CommRingCat.ofHom inc_K)) := by
    rw [← hmap_W_X]
    exact hpb_bad_raw
  -- Left pullback square: `U_rem ×_P W ≅ W_0`, pasted from `hsq` and `W_0 ≅ U_V ×_V W`!
  let q_good_bad : Localization.Away Q_good :=
    algebraMap A_Kt (Localization.Away Q_good) (inc_K Q_bad)
  have hloc_prod := isLocalization_awayGoodToProd Q_bad Q_good
  let _ : Algebra (Localization.Away Q_good) (Localization.Away Q_prod) :=
    (awayGoodToProd Q_bad Q_good).toAlgebra
  let eProdLoc : Localization.Away q_good_bad ≃+* Localization.Away Q_prod :=
    (IsLocalization.algEquiv (Submonoid.powers q_good_bad)
      (Localization.Away q_good_bad) (Localization.Away Q_prod)).toRingEquiv
  have heProdLoc_alg : ∀ y : Localization.Away Q_good,
      eProdLoc (algebraMap _ (Localization.Away q_good_bad) y) = awayGoodToProd Q_bad Q_good y :=
    fun y => (IsLocalization.algEquiv_apply _ _ _ _).trans (IsLocalization.map_eq _ y)
  have hqW_eq : algebraMap (Localization.Away Q_good) R_W q_good_bad = q_W := rfl
  let lift_prod_W0 : Localization.Away Q_prod →+* Localization.Away q_W :=
    (IsLocalization.Away.lift q_good_bad
      (g := (algebraMap R_W (Localization.Away q_W)).comp (algebraMap (Localization.Away Q_good) R_W))
      (IsLocalization.Away.algebraMap_isUnit q_W)).comp eProdLoc.symm.toRingHom
  have hlift_prod_good : ∀ y : Localization.Away Q_good,
      lift_prod_W0 (awayGoodToProd Q_bad Q_good y) =
        algebraMap R_W (Localization.Away q_W) (algebraMap (Localization.Away Q_good) R_W y) := fun y => by
    dsimp only [lift_prod_W0, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← heProdLoc_alg y, RingEquiv.symm_apply_apply]
    exact IsLocalization.Away.lift_eq q_good_bad _ y
  have hpb_UV_W : IsPullback (Spec.map (CommRingCat.ofHom lift_prod_W0)) j_W0
      (Spec.map (CommRingCat.ofHom (awayGoodToProd Q_bad Q_good))) π_W := by
    have hraw := isPullback_specMap_away (algebraMap (Localization.Away Q_good) R_W) q_good_bad
    refine hraw.of_iso (Iso.refl _) (Scheme.Spec.mapIso eProdLoc.toCommRingCatIso.op).symm
      (Iso.refl _) (Iso.refl _) ?_ (by simp; rfl) ?_ (by simp; rfl)
    · simp only [Iso.refl_hom, Category.id_comp, Iso.symm_hom, Functor.mapIso_inv]
      change Spec.map (CommRingCat.ofHom _) ≫ Spec.map eProdLoc.toCommRingCatIso.inv =
        Spec.map (CommRingCat.ofHom lift_prod_W0)
      rw [← Spec.map_comp]
      rfl
    · simp only [Iso.refl_hom, Category.comp_id, Iso.symm_hom, Functor.mapIso_inv]
      change Spec.map (CommRingCat.ofHom (algebraMap _ (Localization.Away q_good_bad))) =
        Spec.map eProdLoc.toCommRingCatIso.inv ≫ Spec.map (CommRingCat.ofHom (awayGoodToProd Q_bad Q_good))
      rw [← Spec.map_comp]
      congr 1
      refine CommRingCat.hom_ext (RingHom.ext fun y => ?_)
      apply eProdLoc.injective
      change eProdLoc (algebraMap _ (Localization.Away q_good_bad) y) =
        eProdLoc (eProdLoc.symm (awayGoodToProd Q_bad Q_good y))
      rw [RingEquiv.apply_symm_apply]
      exact heProdLoc_alg y
  have hpb_rem_raw : IsPullback
      (Spec.map (CommRingCat.ofHom lift_prod_W0) ≫ Spec.map (CommRingCat.ofHom φ_rem))
      j_W0 j_U (π_W ≫ j_V ≫ u_chart) :=
    hpb_UV_W.paste_horiz hsq
  let ψ_rem : A_rem →+* Localization.Away q_W := lift_prod_W0.comp φ_rem
  have hpb_rem : IsPullback (Spec.map (CommRingCat.ofHom ψ_rem)) j_W0 j_U u_P := by
    have htop : Spec.map (CommRingCat.ofHom lift_prod_W0) ≫ Spec.map (CommRingCat.ofHom φ_rem) =
        Spec.map (CommRingCat.ofHom ψ_rem) := by
      rw [← Spec.map_comp]; rfl
    have hbot : π_W ≫ j_V ≫ u_chart = u_P := (Category.assoc π_W j_V u_chart).symm
    rw [htop, hbot] at hpb_rem_raw
    exact hpb_rem_raw
  -- Compare `ψ_rem g_rem` and `lift_bad_W0 g_bad` on `W_0`: their difference has an AS root!
  have hlift_bad_eq : ∀ z : Localization.Away Q_bad,
      lift_prod_W0 (awayBadToProd Q_bad Q_good z) = lift_bad_W0 z := by
    have hhom : lift_prod_W0.comp (awayBadToProd Q_bad Q_good) = lift_bad_W0 := by
      refine IsLocalization.ringHom_ext (Submonoid.powers Q_bad) ?_
      refine RingHom.ext fun p => ?_
      change lift_prod_W0 (awayBadToProd Q_bad Q_good (algebraMap A_K _ p)) =
        lift_bad_W0 (algebraMap A_K _ p)
      have h1 : awayBadToProd Q_bad Q_good (algebraMap A_K _ p) =
          algebraMap A_Kt (Localization.Away Q_prod) (inc_K p) :=
        IsLocalization.Away.lift_eq (S := Localization.Away Q_bad) Q_bad _ p
      have h2 : algebraMap A_Kt (Localization.Away Q_prod) (inc_K p) =
          awayGoodToProd Q_bad Q_good (algebraMap A_Kt (Localization.Away Q_good) (inc_K p)) :=
        (IsLocalization.Away.lift_eq (S := Localization.Away Q_good) Q_good _ (inc_K p)).symm
      rw [h1, h2, hlift_prod_good]
      exact (IsLocalization.Away.lift_eq
        (g := (algebraMap R_W (Localization.Away q_W)).comp φ_K_W)
        (S := Localization.Away Q_bad) (P := Localization.Away q_W)
        Q_bad (IsLocalization.Away.algebraMap_isUnit q_W) p).symm
    exact fun z => RingHom.congr_fun hhom z
  let g_good_W0 : Localization.Away q_W :=
    algebraMap R_W (Localization.Away q_W) (algebraMap (Localization.Away Q_good) R_W g_good)
  have hψ_phase : ψ_rem g_rem = lift_bad_W0 g_bad + g_good_W0 := by
    change lift_prod_W0 (φ_rem g_rem) = _
    rw [hphase, map_add, hlift_bad_eq, hlift_prod_good]
  have hgood_root : ∃ r : Localization.Away q_W, r ^ 2 - r = g_good_W0 := by
    refine ⟨algebraMap R_W (Localization.Away q_W)
      (AdjoinRoot.root (Stacks.ArtinSchreier.poly (ZMod 2) g_good)), ?_⟩
    rw [← map_pow, ← map_sub]
    have hroot := Stacks.ArtinSchreier.root_pow_card (ZMod 2) g_good
    have hcard2 : Fintype.card (ZMod 2) = 2 := ZMod.card 2
    rw [hcard2] at hroot
    have hsub : (AdjoinRoot.root (Stacks.ArtinSchreier.poly (ZMod 2) g_good)) ^ 2 -
        AdjoinRoot.root (Stacks.ArtinSchreier.poly (ZMod 2) g_good) =
        algebraMap (Localization.Away Q_good) R_W g_good := by
      rw [hroot, add_sub_cancel_left]
    rw [hsub]
  -- Assemble the sheaf isomorphism on `W` (no `ConnectedSpace` needed on `W_0`!).
  obtain ⟨r_W0, hr_W0⟩ := hgood_root
  obtain ⟨eW0_cob⟩ := nonempty_asSheafModN_add_coboundary_iso 3 (lift_bad_W0 g_bad) r_W0
  let eW0 : asSheafModN 3 (ψ_rem g_rem) ≅ asSheafModN 3 (lift_bad_W0 g_bad) :=
    eqToIso (congrArg (asSheafModN 3) (hψ_phase.trans (congrArg (lift_bad_W0 g_bad + ·) hr_W0.symm))) ≪≫
      eW0_cob
  obtain ⟨eBC_rem⟩ := nonempty_etaleModuleExtensionByZero_inverseImage_iso_of_isPullback
    (ZMod 3) hpb_rem (asSheafModN 3 g_rem)
  obtain ⟨eBC_bad⟩ := nonempty_etaleModuleExtensionByZero_inverseImage_iso_of_isPullback
    (ZMod 3) hpb_bad (asSheafModN 3 g_bad)
  obtain ⟨eInv_rem⟩ := nonempty_inverseImage_asSheafModN_iso 3 ψ_rem g_rem (ψ_rem g_rem) rfl
  obtain ⟨eInv_bad⟩ := nonempty_inverseImage_asSheafModN_iso 3 lift_bad_W0 g_bad (lift_bad_W0 g_bad) rfl
  let eSheafW :
      (etaleModuleInverseImage.{0, 0} (ZMod 3) (u_prod ≫ Spec.map (CommRingCat.ofHom inc_K))).obj E ≅
      (etaleModuleInverseImage.{0, 0} (ZMod 3) u_P).obj
        ((etaleModuleExtensionByZero.{0, 0} (ZMod 3) j_U).obj (asSheafModN 3 g_rem)) :=
    eBC_bad.symm ≪≫
      (etaleModuleExtensionByZero.{0, 0} (ZMod 3) j_W0).mapIso
        (eInv_bad ≪≫ eW0.symm ≪≫ eInv_rem.symm) ≪≫
      eBC_rem
  -- Step 6: Transport local acyclicity on `W` across `eSheafW` and descend along étale `u_P`!
  let eComplexW :
      (smallEtaleDerivedPullbackAb u_prod').obj
        ((smallEtaleDerivedPullbackAb (pullback.fst πX πS)).obj
          ((DerivedCategory.singleFunctor _ 0).obj
            ((etaleModuleUnderlyingAbelian X (ZMod 3)).obj E))) ≅
      (smallEtaleDerivedPullbackAb u_P).obj
        ((DerivedCategory.singleFunctor _ 0).obj
          ((etaleModuleUnderlyingAbelian P (ZMod 3)).obj
            ((etaleModuleExtensionByZero.{0, 0} (ZMod 3) j_U).obj (asSheafModN 3 g_rem)))) :=
    (Functor.mapDerivedCategoryCompIsoOfCompIso
      (smallEtalePullbackAbCompIso u_prod' (pullback.fst πX πS) ≪≫
        eqToIso (congrArg smallEtalePullbackAb hu_fst_eq))).app _ ≪≫
    smallEtaleDerivedPullbackAb_single_iso (u_prod ≫ Spec.map (CommRingCat.ofHom inc_K)) E ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso
      ((etaleModuleUnderlyingAbelian W (ZMod 3)).mapIso eSheafW) ≪≫
    (smallEtaleDerivedPullbackAb_single_iso u_P _).symm
  have hla_W_P : IsLocallyAcyclicAt B hB_W hA (u_P ≫ toBase)
      ((smallEtaleDerivedPullbackAb u_P).obj
        ((DerivedCategory.singleFunctor _ 0).obj
          ((etaleModuleUnderlyingAbelian P (ZMod 3)).obj
            ((etaleModuleExtensionByZero.{0, 0} (ZMod 3) j_U).obj (asSheafModN 3 g_rem))))) w := by
    rw [← hu_base_eq]
    exact (isLocallyAcyclicAt_iff_of_iso B hB_W hA (u_prod' ≫ pullback.snd πX πS) eComplexW w).1
      hla_W_prod
  have hpt_eq : w.map u_P = p_V.map (j_V ≫ u_chart) := by
    change w.map (π_W ≫ j_V ≫ u_chart) = p_V.map (j_V ≫ u_chart)
    rw [← hw_V]
    cases w
    simp [GeometricPoint.map, Category.assoc]
  rw [← hpt_eq]
  exact (isLocallyAcyclicAt_of_etale_iff B hB_W hP hA u_P toBase _ w).1 hla_W_P

/-! ### §4.3 Projective Compactification of `U_rem`, Chart Overlaps, and `t`-Shears -/

/-- The coordinate ring `Localization.Away (C.alignedRemPoly m₀)` of the remaining-hyperplanes
open `U_rem ⊆ 𝔸^{D'+1}_K`. -/
private abbrev alignedRemRing {K : Type} [Field K] {D' K_hyp M : ℕ}
    (C : ClusterArrangement K (D' + 1) K_hyp M) (m₀ : Fin M) : Type :=
  Localization.Away (C.alignedRemPoly m₀)

/-- The remaining-hyperplanes phase `∑_{j : cluster j ≠ m₀} coeff j / L'_j` on `alignedRemRing`. -/
private def alignedRemPhase {K : Type} [Field K] {D' K_hyp M : ℕ}
    (C : ClusterArrangement K (D' + 1) K_hyp M) (m₀ : Fin M) : alignedRemRing C m₀ :=
  ∑ j ∈ (C.remFinset m₀).attach,
    algebraMap (MvPolynomial (Fin (D' + 1)) K) (alignedRemRing C m₀)
      (MvPolynomial.C ((C.alignClusterToZero m₀).coeff j.1)) *
      ↑(isUnit_of_dvd_unit
          (map_dvd (algebraMap (MvPolynomial (Fin (D' + 1)) K) (alignedRemRing C m₀))
            (Finset.dvd_prod_of_mem (fun r => (C.alignClusterToZero m₀).linearPoly r) j.2))
          (IsLocalization.Away.algebraMap_isUnit (C.alignedRemPoly m₀))).unit⁻¹

/-- The `K`-algebra map `K[t] →ₐ[K] alignedRemRing C m₀` sending `t ↦ X 0`. -/
private def alignedRemProjAlgHom {K : Type} [Field K] {D' K_hyp M : ℕ}
    (C : ClusterArrangement K (D' + 1) K_hyp M) (m₀ : Fin M) :
    Polynomial K →ₐ[K] alignedRemRing C m₀ :=
  (IsScalarTower.toAlgHom K (MvPolynomial (Fin (D' + 1)) K) (alignedRemRing C m₀)).comp
    (Polynomial.aeval (MvPolynomial.X (0 : Fin (D' + 1))))

/-- The projection morphism `U_rem ⟶ Spec K[t]` along the aligned 0-th coordinate. -/
private def alignedRemProj {K : Type} [Field K] {D' K_hyp M : ℕ}
    (C : ClusterArrangement K (D' + 1) K_hyp M) (m₀ : Fin M) :
    Spec (.of (alignedRemRing C m₀)) ⟶ Spec (.of (Polynomial K)) :=
  Spec.map (CommRingCat.ofHom (alignedRemProjAlgHom C m₀).toRingHom)

/-- Index bijection `Fin D' ≃ {j : Fin (D' + 1) // j ≠ 0}` sending `s ↦ s.succ`. -/
private def chart0IdxEquiv (D' : ℕ) : Fin D' ≃ {j : Fin (D' + 1) // j ≠ 0} where
  toFun s := ⟨s.succ, Fin.succ_ne_zero s⟩
  invFun j := j.1.pred j.2
  left_inv s := by simp
  right_inv j := Subtype.ext (Fin.succ_pred j.1 j.2)

/-- Index bijection `Fin D' ≃ {j : Fin (D' + 1) // j ≠ k.succ}` sending `k ↦ 0` and
`s ↦ s.succ` for `s ≠ k`. -/
private def chartSuccIdxEquiv {D' : ℕ} (k : Fin D') : Fin D' ≃ {j : Fin (D' + 1) // j ≠ k.succ} where
  toFun s := if h : s = k then ⟨0, (Fin.succ_ne_zero k).symm⟩
    else ⟨s.succ, fun heq => h (Fin.succ_injective _ heq)⟩
  invFun j := Fin.cases k (fun s => s) j.1
  left_inv s := by
    by_cases h : s = k
    · subst h; simp
    · simp [h]
  right_inv j := by
    rcases j with ⟨j, hj⟩
    refine Fin.cases (fun _ => by simp) (fun s hs => ?_) j hj
    have hsk : s ≠ k := fun h => hs (congrArg Fin.succ h)
    simp [hsk]

/-- Standard chart `0` ring isomorphism `R[Y₀, ..., Y_{D'-1}] ≃+* R[T]_{(T₀)}`. -/
private def chart0Equiv (R : Type) [CommRing R] (D' : ℕ) :
    MvPolynomial (Fin D') R ≃+* Away (polyGrading R D') (MvPolynomial.X 0) :=
  (MvPolynomial.renameEquiv R (chart0IdxEquiv D')).toRingEquiv.trans (chartEquiv R D' 0)

/-- Standard chart `k.succ` ring isomorphism `R[Z₀, ..., Z_{D'-1}] ≃+* R[T]_{(T_{k+1})}` with
`Z_k` mapping to `T₀ / T_{k+1}`. -/
private def chartSuccEquiv (R : Type) [CommRing R] {D' : ℕ} (k : Fin D') :
    MvPolynomial (Fin D') R ≃+* Away (polyGrading R D') (MvPolynomial.X k.succ) :=
  (MvPolynomial.renameEquiv R (chartSuccIdxEquiv k)).toRingEquiv.trans (chartEquiv R D' k.succ)

private lemma chart0Equiv_C (R : Type) [CommRing R] (D' : ℕ) (r : R) :
    chart0Equiv R D' (MvPolynomial.C r) = coeffToAway R D' 0 r := by
  simp [chart0Equiv, chartEquiv_apply, chartHom_C]

private lemma chart0Equiv_X (R : Type) [CommRing R] (D' : ℕ) (s : Fin D') :
    chart0Equiv R D' (MvPolynomial.X s) = chartCoord R D' 0 ⟨s.succ, Fin.succ_ne_zero s⟩ := by
  simp [chart0Equiv, chart0IdxEquiv, chartEquiv_apply, chartHom_X]

private lemma chartSuccEquiv_C (R : Type) [CommRing R] {D' : ℕ} (k : Fin D') (r : R) :
    chartSuccEquiv R k (MvPolynomial.C r) = coeffToAway R D' k.succ r := by
  simp [chartSuccEquiv, chartEquiv_apply, chartHom_C]

private lemma chartSuccEquiv_X_self (R : Type) [CommRing R] {D' : ℕ} (k : Fin D') :
    chartSuccEquiv R k (MvPolynomial.X k) =
      chartCoord R D' k.succ ⟨0, (Fin.succ_ne_zero k).symm⟩ := by
  simp [chartSuccEquiv, chartSuccIdxEquiv, chartEquiv_apply, chartHom_X]

private lemma chartSuccEquiv_X_ne (R : Type) [CommRing R] {D' : ℕ} (k s : Fin D') (hsk : s ≠ k) :
    chartSuccEquiv R k (MvPolynomial.X s) =
      chartCoord R D' k.succ ⟨s.succ, fun heq => hsk (Fin.succ_injective _ heq)⟩ := by
  simp [chartSuccEquiv, chartSuccIdxEquiv, hsk, chartEquiv_apply, chartHom_X]

/-- Chart `0` open immersion `Spec R[Y] ↪ Proj R[T₀, ..., T_{D'}]`. -/
private def projChart0 (R : Type) [CommRing R] (D' : ℕ) :
    Spec (.of (MvPolynomial (Fin D') R)) ⟶ Proj (polyGrading R D') :=
  Spec.map (chart0Equiv R D').toCommRingCatIso.inv ≫
    Proj.awayι (polyGrading R D') (MvPolynomial.X 0) (X_mem_one R D' 0) Nat.one_pos

/-- Chart `k.succ` open immersion `Spec R[Z] ↪ Proj R[T₀, ..., T_{D'}]`. -/
private def projChartSucc (R : Type) [CommRing R] {D' : ℕ} (k : Fin D') :
    Spec (.of (MvPolynomial (Fin D') R)) ⟶ Proj (polyGrading R D') :=
  Spec.map (chartSuccEquiv R k).toCommRingCatIso.inv ≫
    Proj.awayι (polyGrading R D') (MvPolynomial.X k.succ) (X_mem_one R D' k.succ) Nat.one_pos

private instance isOpenImmersion_projChart0 (R : Type) [CommRing R] (D' : ℕ) :
    IsOpenImmersion (projChart0 R D') := by
  unfold projChart0
  have : IsIso (Spec.map (chart0Equiv R D').toCommRingCatIso.inv) :=
    Functor.map_isIso Scheme.Spec (chart0Equiv R D').toCommRingCatIso.inv.op
  have : IsOpenImmersion (Spec.map (chart0Equiv R D').toCommRingCatIso.inv) :=
    IsOpenImmersion.of_isIso _
  infer_instance

private instance isOpenImmersion_projChartSucc (R : Type) [CommRing R] {D' : ℕ} (k : Fin D') :
    IsOpenImmersion (projChartSucc R k) := by
  unfold projChartSucc
  have : IsIso (Spec.map (chartSuccEquiv R k).toCommRingCatIso.inv) :=
    Functor.map_isIso Scheme.Spec (chartSuccEquiv R k).toCommRingCatIso.inv.op
  have : IsOpenImmersion (Spec.map (chartSuccEquiv R k).toCommRingCatIso.inv) :=
    IsOpenImmersion.of_isIso _
  infer_instance

private lemma projZeroRingHom'_algebraMap (R : Type) [CommRing R] (D' : ℕ) (r : R) :
    GradedRing.projZeroRingHom' (polyGrading R D')
        (algebraMap R (MvPolynomial (Fin (D' + 1)) R) r) =
      algebraMap R (polyGrading R D' 0) r := by
  apply Subtype.ext
  change (DirectSum.decompose (polyGrading R D') (MvPolynomial.C r) 0 :
      MvPolynomial (Fin (D' + 1)) R) =
    (algebraMap R (polyGrading R D' 0) r : MvPolynomial (Fin (D' + 1)) R)
  have hmem : (MvPolynomial.C r : MvPolynomial (Fin (D' + 1)) R) ∈ polyGrading R D' 0 :=
    (MvPolynomial.mem_homogeneousSubmodule _ _).2 (MvPolynomial.isHomogeneous_C _ _)
  rw [DirectSum.decompose_of_mem_same (polyGrading R D') hmem, SetLike.GradeZero.coe_algebraMap]
  rfl

private lemma projChart0_comp_toBase (R : Type) [CommRing R] (D' : ℕ) :
    projChart0 R D' ≫ projToSpecCoeff R D' =
      Spec.map (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin D') R)) := by
  unfold projChart0 projToSpecCoeff
  rw [Category.assoc, ← Category.assoc (Proj.awayι _ _ _ _), Proj.awayι_toSpecZero,
    ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun r => ?_)
  apply (chart0Equiv R D').injective
  change chart0Equiv R D' ((chart0Equiv R D').symm _) = chart0Equiv R D' (MvPolynomial.C r)
  rw [RingEquiv.apply_symm_apply, chart0Equiv_C]
  change fromZeroRingHom (polyGrading R D') (Submonoid.powers (MvPolynomial.X 0))
      (GradedRing.projZeroRingHom' (polyGrading R D') (MvPolynomial.C r)) =
    fromZeroRingHom (polyGrading R D') (Submonoid.powers (MvPolynomial.X 0))
      (algebraMap R (polyGrading R D' 0) r)
  rw [← MvPolynomial.algebraMap_eq, projZeroRingHom'_algebraMap]

private lemma projChartSucc_comp_toBase (R : Type) [CommRing R] {D' : ℕ} (k : Fin D') :
    projChartSucc R k ≫ projToSpecCoeff R D' =
      Spec.map (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin D') R)) := by
  unfold projChartSucc projToSpecCoeff
  rw [Category.assoc, ← Category.assoc (Proj.awayι _ _ _ _), Proj.awayι_toSpecZero,
    ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun r => ?_)
  apply (chartSuccEquiv R k).injective
  change chartSuccEquiv R k ((chartSuccEquiv R k).symm _) = chartSuccEquiv R k (MvPolynomial.C r)
  rw [RingEquiv.apply_symm_apply, chartSuccEquiv_C]
  change fromZeroRingHom (polyGrading R D') (Submonoid.powers (MvPolynomial.X k.succ))
      (GradedRing.projZeroRingHom' (polyGrading R D') (MvPolynomial.C r)) =
    fromZeroRingHom (polyGrading R D') (Submonoid.powers (MvPolynomial.X k.succ))
      (algebraMap R (polyGrading R D' 0) r)
  rw [← MvPolynomial.algebraMap_eq, projZeroRingHom'_algebraMap]

private lemma isLocalization_overlapSucc (R : Type) [CommRing R] {D' : ℕ} (k : Fin D') :
    let 𝒜 := polyGrading R D'
    let hx : (MvPolynomial.X (0 : Fin (D' + 1)) : MvPolynomial (Fin (D' + 1)) R) *
        MvPolynomial.X k.succ = MvPolynomial.X k.succ * MvPolynomial.X 0 := mul_comm _ _
    letI : Algebra (Away 𝒜 (MvPolynomial.X k.succ))
        (Away 𝒜 (MvPolynomial.X 0 * MvPolynomial.X k.succ)) :=
      (awayMap 𝒜 (X_mem_one R D' 0) hx).toAlgebra
    IsLocalization (Submonoid.powers ((chartSuccEquiv R k).toMonoidHom (MvPolynomial.X k)))
      (Away 𝒜 (MvPolynomial.X 0 * MvPolynomial.X k.succ)) := by
  intro 𝒜 hx
  let : Algebra (Away 𝒜 (MvPolynomial.X k.succ))
      (Away 𝒜 (MvPolynomial.X 0 * MvPolynomial.X k.succ)) :=
    (awayMap 𝒜 (X_mem_one R D' 0) hx).toAlgebra
  have hloc : IsLocalization.Away
      (Away.isLocalizationElem (X_mem_one R D' k.succ) (X_mem_one R D' 0))
      (Away 𝒜 (MvPolynomial.X 0 * MvPolynomial.X k.succ)) :=
    Away.isLocalization_mul (X_mem_one R D' k.succ) (X_mem_one R D' 0) hx one_ne_zero
  have heq : (chartSuccEquiv R k).toMonoidHom (MvPolynomial.X k) =
      Away.isLocalizationElem (X_mem_one R D' k.succ) (X_mem_one R D' 0) := by
    change chartSuccEquiv R k (MvPolynomial.X k) = _
    rw [chartSuccEquiv_X_self, HomogeneousLocalization.ext_iff_val]
    simp [chartCoord, Away.isLocalizationElem, Away.val_mk]
  exact heq ▸ hloc

/-- Ring equivalence identifying `R[Z][1/Z_k]` with the overlap ring `R[T]_{(T₀ T_{k+1})}`. -/
private def overlapSuccEquiv (R : Type) [CommRing R] {D' : ℕ} (k : Fin D') :
    Localization.Away (MvPolynomial.X k : MvPolynomial (Fin D') R) ≃+*
      Away (polyGrading R D') (MvPolynomial.X 0 * MvPolynomial.X k.succ) :=
  letI : Algebra (Away (polyGrading R D') (MvPolynomial.X k.succ))
      (Away (polyGrading R D') (MvPolynomial.X 0 * MvPolynomial.X k.succ)) :=
    (awayMap (polyGrading R D') (X_mem_one R D' 0) (mul_comm _ _)).toAlgebra
  letI := isLocalization_overlapSucc R k
  IsLocalization.ringEquivOfRingEquiv
    (Localization.Away (MvPolynomial.X k : MvPolynomial (Fin D') R))
    (Away (polyGrading R D') (MvPolynomial.X 0 * MvPolynomial.X k.succ))
    (chartSuccEquiv R k)
    (Submonoid.map_powers (chartSuccEquiv R k).toMonoidHom (MvPolynomial.X k))

/-- Transition homomorphism `R[Y] →+* R[Z][1/Z_k]` from chart `0` to the overlap `D(Z_k)` on
chart `k.succ`. -/
private def overlapTransitionHom (R : Type) [CommRing R] {D' : ℕ} (k : Fin D') :
    MvPolynomial (Fin D') R →+* Localization.Away (MvPolynomial.X k : MvPolynomial (Fin D') R) :=
  (overlapSuccEquiv R k).symm.toRingHom.comp
    ((awayMap (polyGrading R D') (X_mem_one R D' k.succ) rfl).comp (chart0Equiv R D').toRingHom)

private lemma overlapSuccEquiv_algebraMap (R : Type) [CommRing R] {D' : ℕ} (k : Fin D')
    (p : MvPolynomial (Fin D') R) :
    overlapSuccEquiv R k
        (algebraMap (MvPolynomial (Fin D') R)
          (Localization.Away (MvPolynomial.X k : MvPolynomial (Fin D') R)) p) =
      awayMap (polyGrading R D') (X_mem_one R D' 0) (mul_comm _ _) (chartSuccEquiv R k p) := by
  let _ : Algebra (Away (polyGrading R D') (MvPolynomial.X k.succ))
      (Away (polyGrading R D') (MvPolynomial.X 0 * MvPolynomial.X k.succ)) :=
    (awayMap (polyGrading R D') (X_mem_one R D' 0) (mul_comm _ _)).toAlgebra
  have _ := isLocalization_overlapSucc R k
  exact IsLocalization.ringEquivOfRingEquiv_eq
    (Submonoid.map_powers (chartSuccEquiv R k).toMonoidHom (MvPolynomial.X k)) p

private lemma overlapSuccEquiv_transition (R : Type) [CommRing R] {D' : ℕ} (k : Fin D')
    (p : MvPolynomial (Fin D') R) :
    overlapSuccEquiv R k (overlapTransitionHom R k p) =
      awayMap (polyGrading R D') (X_mem_one R D' k.succ) rfl (chart0Equiv R D' p) := by
  unfold overlapTransitionHom
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    RingEquiv.apply_symm_apply]

private lemma overlapTransitionHom_C (R : Type) [CommRing R] {D' : ℕ} (k : Fin D') (r : R) :
    overlapTransitionHom R k (MvPolynomial.C r) =
      algebraMap (MvPolynomial (Fin D') R)
        (Localization.Away (MvPolynomial.X k : MvPolynomial (Fin D') R)) (MvPolynomial.C r) := by
  apply (overlapSuccEquiv R k).injective
  rw [overlapSuccEquiv_transition, overlapSuccEquiv_algebraMap, chart0Equiv_C, chartSuccEquiv_C]
  simp only [coeffToAway, RingHom.comp_apply, HomogeneousLocalization.algebraMap_eq]
  rw [awayMap_fromZeroRingHom, awayMap_fromZeroRingHom]

private lemma overlapTransitionHom_X_self_mul (R : Type) [CommRing R] {D' : ℕ} (k : Fin D') :
    overlapTransitionHom R k (MvPolynomial.X k) *
      algebraMap (MvPolynomial (Fin D') R)
        (Localization.Away (MvPolynomial.X k : MvPolynomial (Fin D') R)) (MvPolynomial.X k) = 1 := by
  apply (overlapSuccEquiv R k).injective
  rw [map_mul, overlapSuccEquiv_transition, overlapSuccEquiv_algebraMap, map_one,
    chart0Equiv_X, chartSuccEquiv_X_self, HomogeneousLocalization.ext_iff_val, val_mul, val_one]
  simp only [chartCoord, awayMap_mk, Away.val_mk, Localization.mk_mul, ← Localization.mk_one,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, mul_one, pow_one]
  ring

private lemma overlapTransitionHom_X_ne_mul (R : Type) [CommRing R] {D' : ℕ} (k s : Fin D')
    (hsk : s ≠ k) :
    overlapTransitionHom R k (MvPolynomial.X s) *
      algebraMap (MvPolynomial (Fin D') R)
        (Localization.Away (MvPolynomial.X k : MvPolynomial (Fin D') R)) (MvPolynomial.X k) =
      algebraMap (MvPolynomial (Fin D') R)
        (Localization.Away (MvPolynomial.X k : MvPolynomial (Fin D') R)) (MvPolynomial.X s) := by
  apply (overlapSuccEquiv R k).injective
  rw [map_mul, overlapSuccEquiv_transition, overlapSuccEquiv_algebraMap,
    overlapSuccEquiv_algebraMap, chart0Equiv_X, chartSuccEquiv_X_self,
    chartSuccEquiv_X_ne R k s hsk, HomogeneousLocalization.ext_iff_val, val_mul]
  simp only [chartCoord, awayMap_mk, Away.val_mk, Localization.mk_mul,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, pow_one]
  ring

/-- The overlap pullback square between `projChart0 R D'` and `projChartSucc R k`. -/
private lemma isPullback_projChart0_projChartSucc (R : Type) [CommRing R] {D' : ℕ} (k : Fin D') :
    IsPullback
      (Spec.map (CommRingCat.ofHom (overlapTransitionHom R k)))
      (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin D') R)
        (Localization.Away (MvPolynomial.X k : MvPolynomial (Fin D') R)))))
      (projChart0 R D')
      (projChartSucc R k) := by
  let 𝒜 := polyGrading R D'
  let a0 := Proj.awayι 𝒜 (MvPolynomial.X 0) (X_mem_one R D' 0) Nat.one_pos
  let ak := Proj.awayι 𝒜 (MvPolynomial.X k.succ) (X_mem_one R D' k.succ) Nat.one_pos
  let pbIso := Proj.pullbackAwayιIso 𝒜 (X_mem_one R D' 0) Nat.one_pos
    (X_mem_one R D' k.succ) Nat.one_pos (rfl : MvPolynomial.X 0 * MvPolynomial.X k.succ = _)
  let eTop : pullback a0 ak ≅
      Spec (.of (Localization.Away (MvPolynomial.X k : MvPolynomial (Fin D') R))) :=
    pbIso ≪≫ (Scheme.Spec.mapIso (overlapSuccEquiv R k).toCommRingCatIso.op)
  have hbase := IsPullback.of_hasPullback a0 ak
  refine hbase.of_iso eTop
    (Scheme.Spec.mapIso (chart0Equiv R D').toCommRingCatIso.op)
    (Scheme.Spec.mapIso (chartSuccEquiv R k).toCommRingCatIso.op)
    (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [← cancel_epi pbIso.inv, ← Category.assoc, Proj.pullbackAwayιIso_inv_fst]
    simp only [eTop, Iso.trans_hom, Category.assoc, Iso.inv_hom_id_assoc]
    change Spec.map (CommRingCat.ofHom (awayMap 𝒜 (X_mem_one R D' k.succ) rfl)) ≫
        Spec.map (chart0Equiv R D').toCommRingCatIso.hom =
      Spec.map (overlapSuccEquiv R k).toCommRingCatIso.hom ≫
        Spec.map (CommRingCat.ofHom (overlapTransitionHom R k))
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun p => ?_)
    exact (overlapSuccEquiv_transition R k p).symm
  · rw [← cancel_epi pbIso.inv, ← Category.assoc, Proj.pullbackAwayιIso_inv_snd]
    simp only [eTop, Iso.trans_hom, Category.assoc, Iso.inv_hom_id_assoc]
    change Spec.map (CommRingCat.ofHom (awayMap 𝒜 (X_mem_one R D' 0) (mul_comm _ _))) ≫
        Spec.map (chartSuccEquiv R k).toCommRingCatIso.hom =
      Spec.map (overlapSuccEquiv R k).toCommRingCatIso.hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap _ _))
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun p => ?_)
    exact (overlapSuccEquiv_algebraMap R k p).symm
  · simp only [Iso.refl_hom, Category.comp_id, Functor.mapIso_hom]
    change a0 = Spec.map (chart0Equiv R D').toCommRingCatIso.hom ≫
      Spec.map (chart0Equiv R D').toCommRingCatIso.inv ≫ a0
    rw [← Category.assoc, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.id_comp]
  · simp only [Iso.refl_hom, Category.comp_id, Functor.mapIso_hom]
    change ak = Spec.map (chartSuccEquiv R k).toCommRingCatIso.hom ≫
      Spec.map (chartSuccEquiv R k).toCommRingCatIso.inv ≫ ak
    rw [← Category.assoc, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.id_comp]

/-- Ring isomorphism identifying `alignedRemRing C m₀` with
`Localization.Away (mvPolySplitFirstEquiv D' (C.alignedRemPoly m₀))`. -/
private def alignedRemSplitEquiv {K : Type} [Field K] {D' K_hyp M : ℕ}
    (C : ClusterArrangement K (D' + 1) K_hyp M) (m₀ : Fin M) :
    alignedRemRing C m₀ ≃+*
      Localization.Away (mvPolySplitFirstEquiv (k := K) D' (C.alignedRemPoly m₀)) :=
  letI : IsLocalization
      (Submonoid.powers ((mvPolySplitFirstEquiv (k := K) D').toRingEquiv.toMonoidHom
        (C.alignedRemPoly m₀)))
      (Localization.Away (mvPolySplitFirstEquiv (k := K) D' (C.alignedRemPoly m₀))) :=
    inferInstanceAs (IsLocalization.Away
      (mvPolySplitFirstEquiv (k := K) D' (C.alignedRemPoly m₀)) _)
  IsLocalization.ringEquivOfRingEquiv
    (alignedRemRing C m₀)
    (Localization.Away (mvPolySplitFirstEquiv (k := K) D' (C.alignedRemPoly m₀)))
    (mvPolySplitFirstEquiv (k := K) D').toRingEquiv
    (Submonoid.map_powers (mvPolySplitFirstEquiv (k := K) D').toRingEquiv.toMonoidHom
      (C.alignedRemPoly m₀))

private lemma alignedRemSplitEquiv_algebraMap {K : Type} [Field K] {D' K_hyp M : ℕ}
    (C : ClusterArrangement K (D' + 1) K_hyp M) (m₀ : Fin M)
    (P : MvPolynomial (Fin (D' + 1)) K) :
    alignedRemSplitEquiv C m₀ (algebraMap (MvPolynomial (Fin (D' + 1)) K) (alignedRemRing C m₀) P) =
      algebraMap (MvPolynomial (Fin D') (Polynomial K)) _ (mvPolySplitFirstEquiv D' P) := by
  let _ : IsLocalization
      (Submonoid.powers ((mvPolySplitFirstEquiv (k := K) D').toRingEquiv.toMonoidHom
        (C.alignedRemPoly m₀)))
      (Localization.Away (mvPolySplitFirstEquiv (k := K) D' (C.alignedRemPoly m₀))) :=
    inferInstanceAs (IsLocalization.Away
      (mvPolySplitFirstEquiv (k := K) D' (C.alignedRemPoly m₀)) _)
  exact IsLocalization.ringEquivOfRingEquiv_eq
    (Submonoid.map_powers (mvPolySplitFirstEquiv (k := K) D').toRingEquiv.toMonoidHom
      (C.alignedRemPoly m₀)) P

private def alignedRemImm {K : Type} [Field K] {D' K_hyp M : ℕ}
    (C : ClusterArrangement K (D' + 1) K_hyp M) (m₀ : Fin M) :
    Spec (.of (alignedRemRing C m₀)) ⟶ Proj (polyGrading (Polynomial K) D') :=
  Spec.map (alignedRemSplitEquiv C m₀).toCommRingCatIso.inv ≫
    Spec.map (CommRingCat.ofHom
      (algebraMap (MvPolynomial (Fin D') (Polynomial K))
        (Localization.Away (mvPolySplitFirstEquiv (k := K) D' (C.alignedRemPoly m₀))))) ≫
    projChart0 (Polynomial K) D'

private lemma alignedRemImm_comp_proj {K : Type} [Field K] {D' K_hyp M : ℕ}
    (C : ClusterArrangement K (D' + 1) K_hyp M) (m₀ : Fin M) :
    alignedRemImm C m₀ ≫ projToSpecCoeff (Polynomial K) D' = alignedRemProj C m₀ := by
  unfold alignedRemImm
  rw [Category.assoc, Category.assoc, projChart0_comp_toBase, ← Spec.map_comp, ← Spec.map_comp]
  unfold alignedRemProj
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun p => ?_)
  apply (alignedRemSplitEquiv C m₀).injective
  symm
  change alignedRemSplitEquiv C m₀ (alignedRemProjAlgHom C m₀ p) =
    alignedRemSplitEquiv C m₀
      ((alignedRemSplitEquiv C m₀).symm
        (algebraMap (MvPolynomial (Fin D') (Polynomial K))
          (Localization.Away (mvPolySplitFirstEquiv (k := K) D' (C.alignedRemPoly m₀)))
          (MvPolynomial.C p)))
  rw [RingEquiv.apply_symm_apply]
  change alignedRemSplitEquiv C m₀
      (algebraMap (MvPolynomial (Fin (D' + 1)) K) (alignedRemRing C m₀)
        (Polynomial.aeval (MvPolynomial.X 0) p)) = _
  rw [alignedRemSplitEquiv_algebraMap, mvPolySplitFirstEquiv_aeval_X0]

private instance isOpenImmersion_alignedRemImm {K : Type} [Field K] {D' K_hyp M : ℕ}
    (C : ClusterArrangement K (D' + 1) K_hyp M) (m₀ : Fin M) :
    IsOpenImmersion (alignedRemImm C m₀) := by
  unfold alignedRemImm
  have : IsIso (Spec.map (alignedRemSplitEquiv C m₀).toCommRingCatIso.inv) :=
    Functor.map_isIso Scheme.Spec (alignedRemSplitEquiv C m₀).toCommRingCatIso.inv.op
  have : IsOpenImmersion (Spec.map (alignedRemSplitEquiv C m₀).toCommRingCatIso.inv) :=
    IsOpenImmersion.of_isIso _
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (algebraMap (MvPolynomial (Fin D') (Polynomial K))
        (Localization.Away (mvPolySplitFirstEquiv (k := K) D' (C.alignedRemPoly m₀)))))) :=
    AlgebraicGeometry.IsOpenImmersion.of_isLocalization
      (mvPolySplitFirstEquiv (k := K) D' (C.alignedRemPoly m₀))
  infer_instance

/-- **Explicit projective compactification of `alignedRemProj C m₀ : U_rem ⟶ Spec K[t]`** inside
`ℙ^{D'}_{K[t]} = Proj (K[t][T₀, ..., T_{D'}])`. -/
private abbrev alignedRemCompactification {K : Type} [Field K] {D' K_hyp M : ℕ}
    (C : ClusterArrangement K (D' + 1) K_hyp M) (m₀ : Fin M) :
    CompactificationOf (Over.mk (alignedRemProj C m₀)) :=
  ⟨StructuredArrow.mk (Y := Over.mk (projToSpecCoeff (Polynomial K) D'))
      (Over.homMk (alignedRemImm C m₀) (alignedRemImm_comp_proj C m₀)),
    ⟨isOpenImmersion_alignedRemImm C m₀,
      Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff (Polynomial K) D'⟩⟩

private instance isOpenImmersion_alignedRemCompactification_immersion {K : Type} [Field K]
    {D' K_hyp M : ℕ} (C : ClusterArrangement K (D' + 1) K_hyp M) (m₀ : Fin M) :
    IsOpenImmersion (alignedRemCompactification C m₀).immersion :=
  (alignedRemCompactification C m₀).property.1

private instance isProper_alignedRemCompactification_toBase {K : Type} [Field K]
    {D' K_hyp M : ℕ} (C : ClusterArrangement K (D' + 1) K_hyp M) (m₀ : Fin M) :
    IsProper (alignedRemCompactification C m₀).toBase :=
  (alignedRemCompactification C m₀).property.2

/-- `K[t]`-algebra shear automorphism on chart `0`: `Y_s ↦ Y_s + v_s (t - t₀)`. -/
private def shear0Equiv {K : Type} [Field K] {D' : ℕ} (v : Fin D' → K) (t₀ : K) :
    MvPolynomial (Fin D') (Polynomial K) ≃ₐ[Polynomial K] MvPolynomial (Fin D') (Polynomial K) := by
  let shift (w : Fin D' → K) :
      MvPolynomial (Fin D') (Polynomial K) →ₐ[Polynomial K] MvPolynomial (Fin D') (Polynomial K) :=
    MvPolynomial.aeval fun s =>
      MvPolynomial.X s + MvPolynomial.C (Polynomial.C (w s) * (Polynomial.X - Polynomial.C t₀))
  refine AlgEquiv.ofAlgHom (shift v) (shift (-v)) ?_ ?_
  · refine MvPolynomial.algHom_ext fun s => ?_
    simp only [AlgHom.comp_apply, AlgHom.id_apply, shift, MvPolynomial.aeval_X, map_add,
      MvPolynomial.aeval_C, Pi.neg_apply, map_neg, neg_mul, MvPolynomial.algebraMap_eq]
    ring
  · refine MvPolynomial.algHom_ext fun s => ?_
    simp only [AlgHom.comp_apply, AlgHom.id_apply, shift, MvPolynomial.aeval_X, map_add,
      MvPolynomial.aeval_C, Pi.neg_apply, map_neg, neg_mul, MvPolynomial.algebraMap_eq]
    ring

@[simp]
private lemma shear0Equiv_X {K : Type} [Field K] {D' : ℕ} (v : Fin D' → K) (t₀ : K) (s : Fin D') :
    shear0Equiv v t₀ (MvPolynomial.X s) =
      MvPolynomial.X s + MvPolynomial.C (Polynomial.C (v s) * (Polynomial.X - Polynomial.C t₀)) :=
  MvPolynomial.aeval_X _ s

@[simp]
private lemma shear0Equiv_C {K : Type} [Field K] {D' : ℕ} (v : Fin D' → K) (t₀ : K)
    (p : Polynomial K) :
    shear0Equiv v t₀ (MvPolynomial.C p) = MvPolynomial.C p := by
  simpa [MvPolynomial.algebraMap_eq] using (shear0Equiv v t₀).commutes p

/-- `K[t]`-algebra shear automorphism on chart `k.succ`: fixes `Z_k`, and sends
`Z_s ↦ Z_s + v_s (t - t₀) Z_k` (with `v k = 0`). -/
private def shearSuccEquiv {K : Type} [Field K] {D' : ℕ} (k : Fin D')
    (v : Fin D' → K) (hv : v k = 0) (t₀ : K) :
    MvPolynomial (Fin D') (Polynomial K) ≃ₐ[Polynomial K] MvPolynomial (Fin D') (Polynomial K) := by
  let shift (w : Fin D' → K) :
      MvPolynomial (Fin D') (Polynomial K) →ₐ[Polynomial K] MvPolynomial (Fin D') (Polynomial K) :=
    MvPolynomial.aeval fun s =>
      MvPolynomial.X s +
        MvPolynomial.C (Polynomial.C (w s) * (Polynomial.X - Polynomial.C t₀)) * MvPolynomial.X k
  refine AlgEquiv.ofAlgHom (shift v) (shift (-v)) ?_ ?_
  · refine MvPolynomial.algHom_ext fun s => ?_
    simp only [AlgHom.comp_apply, AlgHom.id_apply, shift, MvPolynomial.aeval_X, map_add, map_mul,
      MvPolynomial.aeval_C, Pi.neg_apply, map_neg, neg_mul, MvPolynomial.algebraMap_eq, hv,
      map_zero, zero_mul, add_zero]
    ring
  · refine MvPolynomial.algHom_ext fun s => ?_
    simp only [AlgHom.comp_apply, AlgHom.id_apply, shift, MvPolynomial.aeval_X, map_add, map_mul,
      MvPolynomial.aeval_C, Pi.neg_apply, map_neg, neg_mul, MvPolynomial.algebraMap_eq, hv,
      map_zero, zero_mul, neg_zero, add_zero]
    ring

@[simp]
private lemma shearSuccEquiv_X {K : Type} [Field K] {D' : ℕ} (k : Fin D')
    (v : Fin D' → K) (hv : v k = 0) (t₀ : K) (s : Fin D') :
    shearSuccEquiv k v hv t₀ (MvPolynomial.X s) =
      MvPolynomial.X s +
        MvPolynomial.C (Polynomial.C (v s) * (Polynomial.X - Polynomial.C t₀)) * MvPolynomial.X k :=
  MvPolynomial.aeval_X _ s

@[simp]
private lemma shearSuccEquiv_X_self {K : Type} [Field K] {D' : ℕ} (k : Fin D')
    (v : Fin D' → K) (hv : v k = 0) (t₀ : K) :
    shearSuccEquiv k v hv t₀ (MvPolynomial.X k) = MvPolynomial.X k := by
  simp [shearSuccEquiv_X, hv]

@[simp]
private lemma shearSuccEquiv_C {K : Type} [Field K] {D' : ℕ} (k : Fin D')
    (v : Fin D' → K) (hv : v k = 0) (t₀ : K) (p : Polynomial K) :
    shearSuccEquiv k v hv t₀ (MvPolynomial.C p) = MvPolynomial.C p := by
  simpa [MvPolynomial.algebraMap_eq] using (shearSuccEquiv k v hv t₀).commutes p

/-- Express `mvPolySplitFirstEquiv D' ((C.alignClusterToZero m₀).linearPoly j)` explicitly in
`MvPolynomial (Fin D') (Polynomial K)`. -/
private lemma mvPolySplitFirstEquiv_alignedLinearPoly {K : Type} [Field K] {D' K_hyp M : ℕ}
    (C : ClusterArrangement K (D' + 1) K_hyp M) (m₀ : Fin M) (j : Fin K_hyp) :
    let C' := C.alignClusterToZero m₀
    mvPolySplitFirstEquiv D' (C'.linearPoly j) =
      MvPolynomial.C (Polynomial.C (C'.lin j 0) * Polynomial.X + Polynomial.C (C'.const j)) +
        ∑ s : Fin D', MvPolynomial.C (Polynomial.C (C'.lin j s.succ)) * MvPolynomial.X s := by
  intro C'
  unfold AffineHyperplaneArrangement.linearPoly
  rw [map_add, map_sum, Fin.sum_univ_succ, map_mul, mvPolySplitFirstEquiv_X_zero]
  have hC : ∀ c : K, mvPolySplitFirstEquiv D' (MvPolynomial.C c) =
      MvPolynomial.C (Polynomial.C c) := fun c => by
    simpa [MvPolynomial.algebraMap_eq] using (mvPolySplitFirstEquiv (k := K) D').commutes c
  rw [hC, hC, map_add, map_mul]
  have hsum : ∑ s : Fin D',
      mvPolySplitFirstEquiv D' (MvPolynomial.C (C'.lin j s.succ) * MvPolynomial.X s.succ) =
      ∑ s : Fin D', MvPolynomial.C (Polynomial.C (C'.lin j s.succ)) * MvPolynomial.X s := by
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul, hC, mvPolySplitFirstEquiv_X_succ]
  rw [hsum]
  ring

/-- The homogenized linear form `L'^{(k)}_j ∈ K[t][Z]` on chart `k.succ` satisfying
`overlapTransitionHom (Polynomial K) k (mvPolySplitFirstEquiv D' (C'.linearPoly j)) * Z_k = L'^{(k)}_j`. -/
private def chartSuccLinearPoly {K : Type} [Field K] {D' K_hyp M : ℕ}
    (C : ClusterArrangement K (D' + 1) K_hyp M) (m₀ : Fin M) (k : Fin D') (j : Fin K_hyp) :
    MvPolynomial (Fin D') (Polynomial K) :=
  let C' := C.alignClusterToZero m₀
  MvPolynomial.C (Polynomial.C (C'.lin j 0) * Polynomial.X + Polynomial.C (C'.const j)) *
      MvPolynomial.X k +
    MvPolynomial.C (Polynomial.C (C'.lin j k.succ)) +
    ∑ s ∈ Finset.univ.erase k,
      MvPolynomial.C (Polynomial.C (C'.lin j s.succ)) * MvPolynomial.X s

private lemma overlapTransitionHom_alignedLinearPoly_mul {K : Type} [Field K] {D' K_hyp M : ℕ}
    (C : ClusterArrangement K (D' + 1) K_hyp M) (m₀ : Fin M) (k : Fin D') (j : Fin K_hyp) :
    let A_Kt := MvPolynomial (Fin D') (Polynomial K)
    overlapTransitionHom (Polynomial K) k
        (mvPolySplitFirstEquiv D' ((C.alignClusterToZero m₀).linearPoly j)) *
      algebraMap A_Kt (Localization.Away (MvPolynomial.X k : A_Kt)) (MvPolynomial.X k) =
    algebraMap A_Kt (Localization.Away (MvPolynomial.X k : A_Kt)) (chartSuccLinearPoly C m₀ k j) := by
  intro A_Kt
  let C' := C.alignClusterToZero m₀
  rw [mvPolySplitFirstEquiv_alignedLinearPoly]
  simp only [map_add, map_sum, map_mul, overlapTransitionHom_C, add_mul, Finset.sum_mul]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
  have hself : algebraMap A_Kt (Localization.Away (MvPolynomial.X k : A_Kt))
        (MvPolynomial.C (Polynomial.C (C'.lin j k.succ))) *
      overlapTransitionHom (Polynomial K) k (MvPolynomial.X k) *
      algebraMap A_Kt (Localization.Away (MvPolynomial.X k : A_Kt)) (MvPolynomial.X k) =
      algebraMap A_Kt (Localization.Away (MvPolynomial.X k : A_Kt))
        (MvPolynomial.C (Polynomial.C (C'.lin j k.succ))) := by
    rw [mul_assoc, overlapTransitionHom_X_self_mul (Polynomial K) k, mul_one]
  have herase : ∑ s ∈ Finset.univ.erase k,
      algebraMap A_Kt (Localization.Away (MvPolynomial.X k : A_Kt))
          (MvPolynomial.C (Polynomial.C (C'.lin j s.succ))) *
        overlapTransitionHom (Polynomial K) k (MvPolynomial.X s) *
        algebraMap A_Kt (Localization.Away (MvPolynomial.X k : A_Kt)) (MvPolynomial.X k) =
      ∑ s ∈ Finset.univ.erase k,
        algebraMap A_Kt (Localization.Away (MvPolynomial.X k : A_Kt))
          (MvPolynomial.C (Polynomial.C (C'.lin j s.succ)) * MvPolynomial.X s) := by
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [mul_assoc, overlapTransitionHom_X_ne_mul (Polynomial K) k s (Finset.ne_of_mem_erase hs),
      map_mul]
  dsimp only [A_Kt] at hself herase ⊢
  rw [hself, herase]
  unfold chartSuccLinearPoly
  simp only [map_add, map_sum, map_mul]
  ring

/-- Localizing `A_Kt[1/Z_k]` away from `a * u` (for a unit `u`) is `A_Kt[1/(Z_k * P)]`. -/
private lemma isLocalization_away_X_mul_prod {K : Type} [Field K] {D' : ℕ} (k : Fin D')
    (P : MvPolynomial (Fin D') (Polynomial K))
    (hXk : IsUnit (algebraMap (MvPolynomial (Fin D') (Polynomial K))
      (Localization.Away (MvPolynomial.X k * P)) (MvPolynomial.X k))) :
    @IsLocalization.Away
      (Localization.Away (MvPolynomial.X k : MvPolynomial (Fin D') (Polynomial K))) _
      (algebraMap (MvPolynomial (Fin D') (Polynomial K))
        (Localization.Away (MvPolynomial.X k : MvPolynomial (Fin D') (Polynomial K))) P)
      (Localization.Away (MvPolynomial.X k * P)) _
      (IsLocalization.Away.lift (MvPolynomial.X k)
        (g := algebraMap (MvPolynomial (Fin D') (Polynomial K))
          (Localization.Away (MvPolynomial.X k * P))) hXk).toAlgebra := by
  let A_Kt := MvPolynomial (Fin D') (Polynomial K)
  let L_k := Localization.Away (MvPolynomial.X k : A_Kt)
  let L_tot := Localization.Away (MvPolynomial.X k * P : A_Kt)
  let liftK : L_k →+* L_tot :=
    IsLocalization.Away.lift (MvPolynomial.X k) (g := algebraMap A_Kt L_tot) hXk
  let : Algebra L_k L_tot := liftK.toAlgebra
  have hcomp : ∀ x : A_Kt, liftK (algebraMap A_Kt L_k x) = algebraMap A_Kt L_tot x :=
    fun x => IsLocalization.Away.lift_eq (MvPolynomial.X k) _ x
  refine IsLocalization.Away.mk (algebraMap A_Kt L_k P) ?_ ?_ ?_
  · change IsUnit (liftK (algebraMap A_Kt L_k P))
    rw [hcomp]
    exact isUnit_of_dvd_unit (map_dvd _ (dvd_mul_left P (MvPolynomial.X k)))
      (IsLocalization.Away.algebraMap_isUnit (MvPolynomial.X k * P))
  · intro z
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (MvPolynomial.X k * P) z
    refine ⟨n, algebraMap A_Kt L_k a *
        ↑((IsLocalization.Away.algebraMap_isUnit (S := L_k) (MvPolynomial.X k : A_Kt)).pow n).unit⁻¹, ?_⟩
    have hu_k : IsUnit (algebraMap A_Kt L_tot (MvPolynomial.X k) ^ n) :=
      (isUnit_of_dvd_unit (map_dvd _ (dvd_mul_right (MvPolynomial.X k) P))
        (IsLocalization.Away.algebraMap_isUnit (MvPolynomial.X k * P))).pow n
    refine hu_k.mul_right_cancel ?_
    change z * (liftK (algebraMap A_Kt L_k P)) ^ n * algebraMap A_Kt L_tot (MvPolynomial.X k) ^ n =
      liftK (algebraMap A_Kt L_k a *
          ↑((IsLocalization.Away.algebraMap_isUnit (S := L_k) (MvPolynomial.X k : A_Kt)).pow n).unit⁻¹) *
        algebraMap A_Kt L_tot (MvPolynomial.X k) ^ n
    rw [hcomp, mul_assoc, ← mul_pow, mul_comm (algebraMap A_Kt L_tot P), ← map_mul, ha,
      map_mul, hcomp, mul_assoc]
    have hinv : liftK (↑((IsLocalization.Away.algebraMap_isUnit (S := L_k) (MvPolynomial.X k : A_Kt)).pow n).unit⁻¹) *
        algebraMap A_Kt L_tot (MvPolynomial.X k) ^ n = 1 := by
      have h1 : (↑((IsLocalization.Away.algebraMap_isUnit (S := L_k) (MvPolynomial.X k : A_Kt)).pow n).unit⁻¹ : L_k) *
          algebraMap A_Kt L_k (MvPolynomial.X k) ^ n = 1 :=
        ((IsLocalization.Away.algebraMap_isUnit (S := L_k) (MvPolynomial.X k : A_Kt)).pow n).unit.inv_mul
      have h2 := congrArg liftK h1
      rw [map_mul, map_pow, hcomp (MvPolynomial.X k), map_one] at h2
      exact h2
    rw [hinv, mul_one]
  · intro x y hxy
    obtain ⟨m, a, ha⟩ := IsLocalization.Away.surj (MvPolynomial.X k : A_Kt) x
    obtain ⟨r, b, hb⟩ := IsLocalization.Away.surj (MvPolynomial.X k : A_Kt) y
    let u_k : L_k := algebraMap A_Kt L_k (MvPolynomial.X k)
    have hprod_eq : algebraMap A_Kt L_tot (a * MvPolynomial.X k ^ r) =
        algebraMap A_Kt L_tot (b * MvPolynomial.X k ^ m) := by
      have h1 : liftK (x * u_k ^ (m + r)) = liftK (y * u_k ^ (m + r)) := by
        rw [map_mul, map_mul]
        exact congrArg (· * liftK (u_k ^ (m + r))) hxy
      have hL : x * u_k ^ (m + r) = algebraMap A_Kt L_k (a * MvPolynomial.X k ^ r) := by
        rw [pow_add, ← mul_assoc, ha, map_mul, map_pow]
      have hR : y * u_k ^ (m + r) = algebraMap A_Kt L_k (b * MvPolynomial.X k ^ m) := by
        rw [add_comm m r, pow_add, ← mul_assoc, hb, map_mul, map_pow]
      rw [hL, hR, hcomp, hcomp] at h1
      exact h1
    obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (MvPolynomial.X k * P) hprod_eq
    refine ⟨n, ?_⟩
    have hu_tot : IsUnit (u_k ^ (m + r + n)) := (IsLocalization.Away.algebraMap_isUnit _).pow _
    refine hu_tot.mul_right_cancel ?_
    have hmap := congrArg (algebraMap A_Kt L_k) hn
    simp only [map_mul, map_pow] at hmap
    calc algebraMap A_Kt L_k P ^ n * x * u_k ^ (m + r + n)
        = u_k ^ n * algebraMap A_Kt L_k P ^ n * (x * u_k ^ m * u_k ^ r) := by ring
      _ = u_k ^ n * algebraMap A_Kt L_k P ^ n * (algebraMap A_Kt L_k a * u_k ^ r) := by rw [ha]
      _ = u_k ^ n * algebraMap A_Kt L_k P ^ n * (algebraMap A_Kt L_k b * u_k ^ m) := by
          simpa [u_k, mul_pow] using hmap
      _ = u_k ^ n * algebraMap A_Kt L_k P ^ n * (y * u_k ^ r * u_k ^ m) := by rw [hb]
      _ = algebraMap A_Kt L_k P ^ n * y * u_k ^ (m + r + n) := by ring

/-- If `q * u = p` for a unit `u` in `R`, then `IsLocalization.Away p S` implies
`IsLocalization.Away q S`. -/
private lemma isLocalization_away_of_mul_unit {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {p q u : R} (hu : IsUnit u) (h : q * u = p) [IsLocalization.Away p S] :
    IsLocalization.Away q S := by
  refine IsLocalization.Away.mk q ?_ ?_ ?_
  · have hp : IsUnit (algebraMap R S p) := IsLocalization.Away.algebraMap_isUnit p
    rw [← h, map_mul] at hp
    exact isUnit_of_mul_isUnit_left hp
  · intro z
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj p z
    refine ⟨n, a * ↑(hu.pow n).unit⁻¹, ?_⟩
    refine ((hu.pow n).map (algebraMap R S)).mul_right_cancel ?_
    calc z * algebraMap R S q ^ n * algebraMap R S (u ^ n)
        = z * algebraMap R S (q * u) ^ n := by rw [map_mul, map_pow, mul_pow]; ring
      _ = z * algebraMap R S p ^ n := by rw [h]
      _ = algebraMap R S a := ha
      _ = algebraMap R S a * algebraMap R S (↑(hu.pow n).unit⁻¹ * u ^ n) := by
            rw [show (↑(hu.pow n).unit⁻¹ : R) * u ^ n = 1 from (hu.pow n).unit.inv_mul,
              map_one, mul_one]
      _ = algebraMap R S (a * ↑(hu.pow n).unit⁻¹) * algebraMap R S (u ^ n) := by
            rw [map_mul, map_mul, mul_assoc]
  · intro x y hxy
    obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq p hxy
    refine ⟨n, ?_⟩
    refine (hu.pow n).mul_right_cancel ?_
    calc q ^ n * x * u ^ n = (q * u) ^ n * x := by rw [mul_pow]; ring
      _ = p ^ n * x := by rw [h]
      _ = p ^ n * y := hn
      _ = (q * u) ^ n * y := by rw [h]
      _ = q ^ n * y * u ^ n := by rw [mul_pow]; ring

set_option maxHeartbeats 400000 in
/-- Local acyclicity at a geometric point of the closed fibre over `t₀ = -b` landing in the finite
chart `D₊(T₀)` (uses `C.IsGAP` + `C.IsMDS` + `shear0Equiv`). -/
private theorem isLocallyAcyclicAt_alignedRem_chart0
    (K : Type) [Field K] [CharP K 2] [IsAlgClosed K]
    (B : BigEtaleSite.{0}) (hA : B.Contains (Spec (.of (Polynomial K))))
    {D' K_hyp M : ℕ} (C : ClusterArrangement K (D' + 1) K_hyp M)
    (hMDS : C.IsMDS) (hGAP : C.IsGAP) (m₀ : Fin M) (b : K) (hb : C.clusterResidueAt m₀ b ≠ 0)
    (hB_P : B.Contains (alignedRemCompactification C m₀).space)
    (p_P : GeometricPoint (alignedRemCompactification C m₀).space)
    (φ_K : K →+* p_P.residueField)
    (hp_toBase : p_P.hom ≫ (alignedRemCompactification C m₀).toBase =
      Spec.map (CommRingCat.ofHom (φ_K.comp (Polynomial.evalRingHom (-b)))))
    (hmem0 : p_P.hom.base default ∈ (projChart0 (Polynomial K) D').opensRange) :
    let _ : Algebra (ZMod 2) (alignedRemRing C m₀) := algebraZMod2OfChar2 K _
    IsLocallyAcyclicAt B hB_P hA (alignedRemCompactification C m₀).toBase
      ((DerivedCategory.singleFunctor _ 0).obj
        ((etaleModuleUnderlyingAbelian (alignedRemCompactification C m₀).space (ZMod 3)).obj
          ((etaleModuleExtensionByZero.{0, 0} (ZMod 3) (alignedRemCompactification C m₀).immersion).obj
            (asSheafModN 3 (alignedRemPhase C m₀))))) p_P := by
  let _ : Algebra (ZMod 2) (alignedRemRing C m₀) := algebraZMod2OfChar2 K _
  let jc := alignedRemCompactification C m₀
  let P := jc.space
  let toBase := jc.toBase
  let Ω := p_P.residueField
  let C' := C.alignClusterToZero m₀
  have hMDS' : C'.IsMDS := C.alignClusterToZero_isMDS m₀ hMDS
  have hGAP' : C'.IsGAP := affineTransform_isGAP C _ 0 hGAP
  let A_K := MvPolynomial (Fin D') K
  let A_Kt := MvPolynomial (Fin D') (Polynomial K)
  let : Algebra (ZMod 2) A_K := algebraZMod2OfChar2 K A_K
  let : Algebra (ZMod 2) A_Kt := algebraZMod2OfChar2 K A_Kt
  have hrange0 : Set.range p_P.hom.base ⊆ Set.range (projChart0 (Polynomial K) D').base := by
    rintro _ ⟨q₀, rfl⟩
    rw [Subsingleton.elim q₀ default]
    exact hmem0
  let p_0_hom : Spec (.of Ω) ⟶ Spec (.of A_Kt) :=
    IsOpenImmersion.lift (projChart0 (Polynomial K) D') p_P.hom hrange0
  have hp_0_fac : p_0_hom ≫ projChart0 (Polynomial K) D' = p_P.hom :=
    IsOpenImmersion.lift_fac _ _ _
  let ρ_0 : A_Kt →+* Ω := (Scheme.Spec.preimage p_0_hom).unop.hom
  have hρ_0_map : Spec.map (CommRingCat.ofHom ρ_0) = p_0_hom := by
    simpa [ρ_0] using Scheme.Spec.map_preimage p_0_hom
  have hρ_0_C : ∀ p : Polynomial K, ρ_0 (MvPolynomial.C p) = φ_K (Polynomial.eval (-b) p) := by
    intro p
    have hcomp : Spec.map (CommRingCat.ofHom (ρ_0.comp MvPolynomial.C)) =
        Spec.map (CommRingCat.ofHom (φ_K.comp (Polynomial.evalRingHom (-b)))) := by
      rw [← hp_toBase, ← hp_0_fac, Category.assoc]
      change Spec.map (CommRingCat.ofHom (ρ_0.comp MvPolynomial.C)) =
        p_0_hom ≫ projChart0 (Polynomial K) D' ≫ projToSpecCoeff (Polynomial K) D'
      rw [projChart0_comp_toBase, ← hρ_0_map, ← Spec.map_comp]
      rfl
    exact congrArg (fun f => f.unop.hom p) (Scheme.Spec.map_injective hcomp)
  let y : Fin D' → Ω := fun s => ρ_0 (MvPolynomial.X s)
  let x_Ω : Fin (D' + 1) → Ω := Fin.cons (φ_K (-b)) y
  have hρ_0_lin : ∀ j : Fin K_hyp,
      ρ_0 (mvPolySplitFirstEquiv D' (C'.linearPoly j)) =
        MvPolynomial.eval x_Ω ((C'.baseChange φ_K).linearPoly j) := by
    intro j
    rw [mvPolySplitFirstEquiv_alignedLinearPoly, AffineHyperplaneArrangement.eval_linearPoly]
    simp only [map_add, map_sum, map_mul, hρ_0_C, Polynomial.eval_C, Polynomial.eval_X,
      Fin.sum_univ_succ, x_Ω, Fin.cons_zero, Fin.cons_succ]
    change φ_K (C'.lin j 0) * φ_K (-b) + φ_K (C'.const j) +
        ∑ s : Fin D', φ_K (C'.lin j s.succ) * y s =
      (φ_K (C'.lin j 0) * φ_K (-b) + ∑ s : Fin D', φ_K (C'.lin j s.succ) * y s) +
        φ_K (C'.const j)
    ring
  -- Find `j₀` in cluster `m₀` with `C.const j₀ = b` (using `hb : C.clusterResidueAt m₀ b ≠ 0`).
  classical
  have hj₀_ex : ∃ j₀ : Fin K_hyp, C.cluster j₀ = m₀ ∧ C.const j₀ = b := by
    by_contra hall
    push Not at hall
    apply hb
    unfold ClusterArrangement.clusterResidueAt
    refine Finset.sum_eq_zero fun j hj => ?_
    have hmem := (Finset.mem_filter.mp hj).2
    exact absurd hmem.2 (hall j hmem.1)
  obtain ⟨j₀, hj₀_cl, hj₀_const⟩ := hj₀_ex
  -- Define `M_bad = {m ≠ m₀ | ∃ j ∈ remFinset m₀, C.cluster j = m ∧ L'_j(x_Ω) = 0}`.
  let M_bad : Finset (Fin M) := Finset.univ.filter fun m =>
    m ≠ m₀ ∧ ∃ j ∈ C.remFinset m₀, C.cluster j = m ∧
      ρ_0 (mvPolySplitFirstEquiv D' (C'.linearPoly j)) = 0
  have hMbad_card : M_bad.card ≤ D' := by
    have hm₀_notMem : m₀ ∉ M_bad := fun h => (Finset.mem_filter.mp h).2.1 rfl
    have hGAP_Ω : (C'.baseChange φ_K).IsGAP := baseChange_isGAP C' hMDS' hGAP' φ_K
    have hsub : insert m₀ M_bad ⊆
        (Finset.univ.filter fun j =>
          MvPolynomial.eval x_Ω ((C'.baseChange φ_K).linearPoly j) = 0).image
            (C'.baseChange φ_K).cluster := by
      intro m hm
      rcases Finset.mem_insert.mp hm with hm₀ | hm'
      · rw [hm₀]
        refine Finset.mem_image.mpr ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hj₀_cl⟩
        rw [← hρ_0_lin j₀, C.alignClusterToZero_linearPoly_eq m₀ hj₀_cl, map_add,
          mvPolySplitFirstEquiv_X_zero]
        have hC_b : mvPolySplitFirstEquiv D' (MvPolynomial.C (C.const j₀)) =
            MvPolynomial.C (Polynomial.C (C.const j₀)) := by
          simpa [MvPolynomial.algebraMap_eq] using
            (mvPolySplitFirstEquiv (k := K) D').commutes (C.const j₀)
        rw [hC_b, map_add, hρ_0_C, hρ_0_C, Polynomial.eval_X, Polynomial.eval_C, hj₀_const,
          ← map_add, neg_add_cancel, map_zero]
      · obtain ⟨j, _, hj_cl, hj_zero⟩ := (Finset.mem_filter.mp hm').2.2
        refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hj_cl⟩
        rw [← hρ_0_lin j]
        exact hj_zero
    have hle : (insert m₀ M_bad).card ≤ D' + 1 := (Finset.card_le_card hsub).trans (hGAP_Ω x_Ω)
    rw [Finset.card_insert_of_notMem hm₀_notMem] at hle
    omega
  -- By `clusterFibre_normals_isMDS`, the `y`-normals of `M_bad` are linearly independent over `K`!
  let M_bad' : Finset (Fin (M - 1)) := M_bad.attach.image fun m =>
    (ClusterArrangement.exists_otherClusterEmb_eq m₀ m.1 (Finset.mem_filter.mp m.2).2.1).choose
  have hMbad'_card : M_bad'.card ≤ D' :=
    (Finset.card_image_le.trans (by simp)).trans hMbad_card
  have hlin_bad : LinearIndependent K (fun m : M_bad => fun s : Fin D' => C'.normal m.1 s.succ) := by
    have hlin' := C.clusterFibre_normals_isMDS hMDS m₀ M_bad' hMbad'_card
    let eM : M_bad ≃ M_bad' :=
      { toFun := fun m => ⟨(ClusterArrangement.exists_otherClusterEmb_eq m₀ m.1
            (Finset.mem_filter.mp m.2).2.1).choose,
          Finset.mem_image.mpr ⟨m, Finset.mem_attach _ _, rfl⟩⟩
        invFun := fun m' =>
          ⟨ClusterArrangement.otherClusterEmb m₀ m'.1, by
            rcases Finset.mem_image.mp m'.2 with ⟨m, _, hm⟩
            have hspec := (ClusterArrangement.exists_otherClusterEmb_eq m₀ m.1
              (Finset.mem_filter.mp m.2).2.1).choose_spec
            rw [← hm, hspec]
            exact m.2⟩
        left_inv := fun m => Subtype.ext (ClusterArrangement.exists_otherClusterEmb_eq m₀ m.1
          (Finset.mem_filter.mp m.2).2.1).choose_spec
        right_inv := fun m' => by
          apply Subtype.ext
          apply (ClusterArrangement.otherClusterEmb m₀).injective
          dsimp only
          exact (ClusterArrangement.exists_otherClusterEmb_eq m₀
            (ClusterArrangement.otherClusterEmb m₀ m'.1)
            (ClusterArrangement.otherClusterEmb_ne m₀ m'.1)).choose_spec }
    rw [← linearIndependent_equiv eM] at hlin'
    convert hlin' using 1
    ext m s
    have hspec := (ClusterArrangement.exists_otherClusterEmb_eq m₀ m.1
      (Finset.mem_filter.mp m.2).2.1).choose_spec
    change C'.normal m.1 s.succ =
      C'.normal (ClusterArrangement.otherClusterEmb m₀ (eM m).1) s.succ
    rw [show ClusterArrangement.otherClusterEmb m₀ (eM m).1 = m.1 from hspec]
  obtain ⟨v, hv⟩ := exists_dot_eq_of_linearIndependent
    (fun m : M_bad => fun s : Fin D' => C'.normal m.1 s.succ) hlin_bad
    (fun m : M_bad => -C'.normal m.1 0)
  -- Apply `shear0Equiv v (-b)`!
  let Φ := shear0Equiv v (-b)
  let S_bad : Finset (Fin K_hyp) := (C.remFinset m₀).filter (fun j => C.cluster j ∈ M_bad)
  let S_good : Finset (Fin K_hyp) := (C.remFinset m₀).filter (fun j => C.cluster j ∉ M_bad)
  let badLinK (j : Fin K_hyp) : A_K :=
    MvPolynomial.C (C'.lin j 0 * (-b) + C'.const j) +
      ∑ s : Fin D', MvPolynomial.C (C'.lin j s.succ) * MvPolynomial.X s
  have hΦ_bad : ∀ j ∈ S_bad,
      Φ (mvPolySplitFirstEquiv D' (C'.linearPoly j)) = MvPolynomial.map Polynomial.C (badLinK j) := by
    intro j hj
    have hj_M : C.cluster j ∈ M_bad := (Finset.mem_filter.mp hj).2
    rw [mvPolySplitFirstEquiv_alignedLinearPoly]
    simp only [Φ, map_add, map_sum, map_mul, shear0Equiv_C, shear0Equiv_X, mul_add,
      Finset.sum_add_distrib]
    have hdot : ∑ x : Fin D',
        (MvPolynomial.C (Polynomial.C (C'.lin j x.succ)) : A_Kt) *
          (MvPolynomial.C (Polynomial.C (v x)) * MvPolynomial.C (Polynomial.X - Polynomial.C (-b))) =
        (MvPolynomial.C (Polynomial.C (-C'.lin j 0) * (Polynomial.X - Polynomial.C (-b))) : A_Kt) := by
      have hvj : ∑ s : Fin D', C'.lin j s.succ * v s = -C'.lin j 0 := by
        have h1 := hv ⟨C.cluster j, hj_M⟩
        simp only [C'.lin_eq_normal j, show C'.cluster j = C.cluster j from rfl]
        exact h1
      rw [← hvj, map_sum, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [map_mul, mul_assoc]
    rw [hdot]
    unfold badLinK
    simp only [map_add, map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X, map_sub, map_neg]
    ring
  let Q_bad : A_K := ∏ j ∈ S_bad, badLinK j
  let Q_good : A_Kt := ∏ j ∈ S_good, Φ (mvPolySplitFirstEquiv D' (C'.linearPoly j))
  have hΦ_prod : Φ (mvPolySplitFirstEquiv D' (C.alignedRemPoly m₀)) =
      MvPolynomial.map Polynomial.C Q_bad * Q_good := by
    unfold ClusterArrangement.alignedRemPoly
    rw [map_prod, map_prod]
    have hpart := (Finset.prod_filter_mul_prod_filter_not (C.remFinset m₀)
      (fun j => C.cluster j ∈ M_bad)
      (fun j => Φ (mvPolySplitFirstEquiv D' (C'.linearPoly j)))).symm
    rw [hpart]
    congr 1
    rw [map_prod]
    exact Finset.prod_congr rfl fun j hj => hΦ_bad j hj
  -- Construct `g_bad`, `g_good`, `φ_rem`, and verify `hsq`, `hphase`, and `p_V`!
  let : Algebra (ZMod 2) (Localization.Away Q_bad) := algebraZMod2OfChar2 K _
  let : Algebra (ZMod 2) (Localization.Away Q_good) := algebraZMod2OfChar2 K _
  let Q_prod : A_Kt := MvPolynomial.map Polynomial.C Q_bad * Q_good
  let hbad_u (j : S_bad) : IsUnit (algebraMap A_K (Localization.Away Q_bad) (badLinK j.1)) :=
    isUnit_of_dvd_unit (map_dvd _ (Finset.dvd_prod_of_mem badLinK j.2))
      (IsLocalization.Away.algebraMap_isUnit Q_bad)
  let hgood_u (j : S_good) : IsUnit (algebraMap A_Kt (Localization.Away Q_good)
      (Φ (mvPolySplitFirstEquiv D' (C'.linearPoly j.1)))) :=
    isUnit_of_dvd_unit
      (map_dvd _ (Finset.dvd_prod_of_mem (fun r => Φ (mvPolySplitFirstEquiv D' (C'.linearPoly r))) j.2))
      (IsLocalization.Away.algebraMap_isUnit Q_good)
  let g_bad : Localization.Away Q_bad :=
    ∑ j ∈ S_bad.attach, algebraMap A_K _ (MvPolynomial.C (C'.coeff j.1)) * ↑(hbad_u j).unit⁻¹
  let g_good : Localization.Away Q_good :=
    ∑ j ∈ S_good.attach,
      algebraMap A_Kt _ (MvPolynomial.C (Polynomial.C (C'.coeff j.1))) * ↑(hgood_u j).unit⁻¹
  let φ_Kt_prod : A_Kt →+* Localization.Away Q_prod :=
    (algebraMap A_Kt (Localization.Away Q_prod)).comp Φ.toRingHom
  have hunit_rem : IsUnit (φ_Kt_prod (mvPolySplitFirstEquiv D' (C.alignedRemPoly m₀))) := by
    change IsUnit (algebraMap A_Kt (Localization.Away Q_prod)
      (Φ (mvPolySplitFirstEquiv D' (C.alignedRemPoly m₀))))
    rw [hΦ_prod]
    exact IsLocalization.Away.algebraMap_isUnit Q_prod
  let lift_Kt_prod : Localization.Away (mvPolySplitFirstEquiv (k := K) D' (C.alignedRemPoly m₀)) →+*
      Localization.Away Q_prod :=
    IsLocalization.Away.lift (mvPolySplitFirstEquiv (k := K) D' (C.alignedRemPoly m₀))
      (g := φ_Kt_prod) hunit_rem
  let φ_rem : alignedRemRing C m₀ →+* Localization.Away Q_prod :=
    lift_Kt_prod.comp (alignedRemSplitEquiv C m₀).toRingHom
  have hφ_rem_alg : ∀ P : MvPolynomial (Fin (D' + 1)) K,
      φ_rem (algebraMap (MvPolynomial (Fin (D' + 1)) K) (alignedRemRing C m₀) P) =
        algebraMap A_Kt (Localization.Away Q_prod) (Φ (mvPolySplitFirstEquiv D' P)) := fun P => by
    dsimp only [φ_rem, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    rw [alignedRemSplitEquiv_algebraMap]
    exact IsLocalization.Away.lift_eq _ hunit_rem _
  have hphase : φ_rem (alignedRemPhase C m₀) =
      awayBadToProd Q_bad Q_good g_bad + awayGoodToProd Q_bad Q_good g_good := by
    unfold alignedRemPhase
    rw [map_sum]
    have hpart := (Finset.sum_filter_add_sum_filter_not (C.remFinset m₀)
      (fun j => C.cluster j ∈ M_bad)
      (fun j => if hj : j ∈ C.remFinset m₀ then
        φ_rem (algebraMap (MvPolynomial (Fin (D' + 1)) K) (alignedRemRing C m₀)
            (MvPolynomial.C (C'.coeff j)) *
          ↑(isUnit_of_dvd_unit
            (map_dvd (algebraMap (MvPolynomial (Fin (D' + 1)) K) (alignedRemRing C m₀))
              (Finset.dvd_prod_of_mem (fun r => C'.linearPoly r) hj))
            (IsLocalization.Away.algebraMap_isUnit (C.alignedRemPoly m₀))).unit⁻¹)
        else 0)).symm
    have hsum_dite : ∑ j ∈ C.remFinset m₀,
        (if hj : j ∈ C.remFinset m₀ then
          φ_rem (algebraMap (MvPolynomial (Fin (D' + 1)) K) (alignedRemRing C m₀)
              (MvPolynomial.C (C'.coeff j)) *
            ↑(isUnit_of_dvd_unit
              (map_dvd (algebraMap (MvPolynomial (Fin (D' + 1)) K) (alignedRemRing C m₀))
                (Finset.dvd_prod_of_mem (fun r => C'.linearPoly r) hj))
              (IsLocalization.Away.algebraMap_isUnit (C.alignedRemPoly m₀))).unit⁻¹)
          else 0) =
        ∑ j ∈ (C.remFinset m₀).attach,
          φ_rem (algebraMap (MvPolynomial (Fin (D' + 1)) K) (alignedRemRing C m₀)
              (MvPolynomial.C (C'.coeff j.1)) *
            ↑(isUnit_of_dvd_unit
              (map_dvd (algebraMap (MvPolynomial (Fin (D' + 1)) K) (alignedRemRing C m₀))
                (Finset.dvd_prod_of_mem (fun r => C'.linearPoly r) j.2))
              (IsLocalization.Away.algebraMap_isUnit (C.alignedRemPoly m₀))).unit⁻¹) := by
      rw [← Finset.sum_attach (C.remFinset m₀)]
      refine Finset.sum_congr rfl fun j _ => dite_eq_left j.2
    rw [← hsum_dite, hpart]
    congr 1
    · rw [← Finset.sum_attach S_bad, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj_rem : j.1 ∈ C.remFinset m₀ := (Finset.mem_filter.mp j.2).1
      rw [dite_eq_left hj_rem, map_mul, map_mul, hφ_rem_alg]
      have hC_eq : Φ (mvPolySplitFirstEquiv D' (MvPolynomial.C (C'.coeff j.1))) =
          MvPolynomial.map Polynomial.C (MvPolynomial.C (C'.coeff j.1)) := by
        have h1 : mvPolySplitFirstEquiv D' (MvPolynomial.C (C'.coeff j.1)) =
            MvPolynomial.C (Polynomial.C (C'.coeff j.1)) := by
          simpa [MvPolynomial.algebraMap_eq] using
            (mvPolySplitFirstEquiv (k := K) D').commutes (C'.coeff j.1)
        rw [h1, shear0Equiv_C, MvPolynomial.map_C]
      rw [hC_eq, awayBadToProd_algebraMap]
      refine congrArg (_ * ·) ?_
      have hu_prod : IsUnit (algebraMap A_Kt (Localization.Away Q_prod)
          (MvPolynomial.map Polynomial.C (badLinK j.1))) := by
        rw [← awayBadToProd_algebraMap Q_bad Q_good (badLinK j.1)]
        exact (hbad_u j).map (awayBadToProd Q_bad Q_good)
      have hu_rem : IsUnit (algebraMap (MvPolynomial (Fin (D' + 1)) K) (alignedRemRing C m₀)
          (C'.linearPoly j.1)) :=
        isUnit_of_dvd_unit
          (map_dvd (algebraMap (MvPolynomial (Fin (D' + 1)) K) (alignedRemRing C m₀))
            (Finset.dvd_prod_of_mem (fun r => C'.linearPoly r) hj_rem))
          (IsLocalization.Away.algebraMap_isUnit (C.alignedRemPoly m₀))
      have hlin_bad : φ_rem (algebraMap (MvPolynomial (Fin (D' + 1)) K) (alignedRemRing C m₀)
            (C'.linearPoly j.1)) =
          algebraMap A_Kt (Localization.Away Q_prod)
            (MvPolynomial.map Polynomial.C (badLinK j.1)) := by
        rw [hφ_rem_alg, hΦ_bad j.1 j.2]
      have h1 := map_unit_inv_eq φ_rem hlin_bad hu_rem hu_prod
      have h2 := map_unit_inv_eq (awayBadToProd Q_bad Q_good)
        (awayBadToProd_algebraMap Q_bad Q_good (badLinK j.1)) (hbad_u j) hu_prod
      exact h1.trans h2.symm
    · rw [← Finset.sum_attach S_good, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj_rem : j.1 ∈ C.remFinset m₀ := (Finset.mem_filter.mp j.2).1
      rw [dite_eq_left hj_rem, map_mul, map_mul, hφ_rem_alg]
      have hC_eq : Φ (mvPolySplitFirstEquiv D' (MvPolynomial.C (C'.coeff j.1))) =
          MvPolynomial.C (Polynomial.C (C'.coeff j.1)) := by
        have h1 : mvPolySplitFirstEquiv D' (MvPolynomial.C (C'.coeff j.1)) =
            MvPolynomial.C (Polynomial.C (C'.coeff j.1)) := by
          simpa [MvPolynomial.algebraMap_eq] using
            (mvPolySplitFirstEquiv (k := K) D').commutes (C'.coeff j.1)
        rw [h1, shear0Equiv_C]
      rw [hC_eq, awayGoodToProd_algebraMap]
      refine congrArg (_ * ·) ?_
      have hu_prod : IsUnit (algebraMap A_Kt (Localization.Away Q_prod)
          (Φ (mvPolySplitFirstEquiv D' (C'.linearPoly j.1)))) := by
        rw [← awayGoodToProd_algebraMap Q_bad Q_good (Φ (mvPolySplitFirstEquiv D' (C'.linearPoly j.1)))]
        exact (hgood_u j).map (awayGoodToProd Q_bad Q_good)
      have hu_rem : IsUnit (algebraMap (MvPolynomial (Fin (D' + 1)) K) (alignedRemRing C m₀)
          (C'.linearPoly j.1)) :=
        isUnit_of_dvd_unit
          (map_dvd (algebraMap (MvPolynomial (Fin (D' + 1)) K) (alignedRemRing C m₀))
            (Finset.dvd_prod_of_mem (fun r => C'.linearPoly r) hj_rem))
          (IsLocalization.Away.algebraMap_isUnit (C.alignedRemPoly m₀))
      have h1 := map_unit_inv_eq φ_rem (hφ_rem_alg (C'.linearPoly j.1)) hu_rem hu_prod
      have h2 := map_unit_inv_eq (awayGoodToProd Q_bad Q_good)
        (awayGoodToProd_algebraMap Q_bad Q_good _) (hgood_u j) hu_prod
      exact h1.trans h2.symm
  let u_chart : Spec (.of A_Kt) ⟶ P :=
    Spec.map Φ.toRingEquiv.toCommRingCatIso.hom ≫ projChart0 (Polynomial K) D'
  have : IsIso (Spec.map Φ.toRingEquiv.toCommRingCatIso.hom) :=
    Functor.map_isIso Scheme.Spec Φ.toRingEquiv.toCommRingCatIso.hom.op
  have : IsOpenImmersion (Spec.map Φ.toRingEquiv.toCommRingCatIso.hom) :=
    IsOpenImmersion.of_isIso _
  have : IsOpenImmersion u_chart := inferInstance
  have hu_base : u_chart ≫ toBase =
      Spec.map (CommRingCat.ofHom (MvPolynomial.C : Polynomial K →+* A_Kt)) := by
    change (Spec.map Φ.toRingEquiv.toCommRingCatIso.hom ≫ projChart0 (Polynomial K) D') ≫
      projToSpecCoeff (Polynomial K) D' = _
    rw [Category.assoc, projChart0_comp_toBase, ← Spec.map_comp]
    congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun p => ?_)
    exact shear0Equiv_C v (-b) p
  let j_V : Spec (.of (Localization.Away Q_good)) ⟶ Spec (.of A_Kt) :=
    Spec.map (CommRingCat.ofHom (algebraMap A_Kt (Localization.Away Q_good)))
  have hsq : IsPullback
      (Spec.map (CommRingCat.ofHom φ_rem))
      (Spec.map (CommRingCat.ofHom (awayGoodToProd Q_bad Q_good)))
      jc.immersion
      (j_V ≫ u_chart) := by
    let φ_step : A_Kt →+* Localization.Away Q_good :=
      (algebraMap A_Kt (Localization.Away Q_good)).comp Φ.toRingHom
    have hφ_step_Q : φ_step (mvPolySplitFirstEquiv (k := K) D' (C.alignedRemPoly m₀)) =
        algebraMap A_Kt (Localization.Away Q_good) (MvPolynomial.map Polynomial.C Q_bad) *
          algebraMap A_Kt (Localization.Away Q_good) Q_good := by
      change algebraMap A_Kt (Localization.Away Q_good)
          (Φ (mvPolySplitFirstEquiv D' (C.alignedRemPoly m₀))) = _
      rw [hΦ_prod, map_mul]
    let _ : Algebra (Localization.Away Q_good) (Localization.Away Q_prod) :=
      (awayGoodToProd Q_bad Q_good).toAlgebra
    have _ : IsLocalization.Away
        (algebraMap A_Kt (Localization.Away Q_good) (MvPolynomial.map Polynomial.C Q_bad))
        (Localization.Away Q_prod) := isLocalization_awayGoodToProd Q_bad Q_good
    have hu_g := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away Q_good) Q_good
    have _ : IsLocalization.Away (φ_step (mvPolySplitFirstEquiv (k := K) D' (C.alignedRemPoly m₀)))
        (Localization.Away Q_prod) :=
      isLocalization_away_of_mul_unit
        (p := algebraMap A_Kt (Localization.Away Q_good) (MvPolynomial.map Polynomial.C Q_bad))
        (u := ↑hu_g.unit⁻¹) hu_g.unit⁻¹.isUnit
        (by
          rw [hφ_step_Q, mul_assoc,
            show algebraMap A_Kt (Localization.Away Q_good) Q_good *
              (↑hu_g.unit⁻¹ : Localization.Away Q_good) = 1 from hu_g.unit.mul_inv,
            mul_one])
    have hpb_step := isPullback_specMap_away_of_isLocalization φ_step
      (mvPolySplitFirstEquiv (k := K) D' (C.alignedRemPoly m₀)) lift_Kt_prod fun p => by
        change lift_Kt_prod (algebraMap A_Kt _ p) = awayGoodToProd Q_bad Q_good (φ_step p)
        rw [IsLocalization.Away.lift_eq
          (S := Localization.Away (mvPolySplitFirstEquiv (k := K) D' (C.alignedRemPoly m₀)))
          (mvPolySplitFirstEquiv (k := K) D' (C.alignedRemPoly m₀)) hunit_rem p]
        exact (awayGoodToProd_algebraMap Q_bad Q_good (Φ p)).symm
    have hpb_A_Kt : IsPullback
        (Spec.map (CommRingCat.ofHom φ_rem))
        (Spec.map (CommRingCat.ofHom (awayGoodToProd Q_bad Q_good)))
        (Spec.map (alignedRemSplitEquiv C m₀).toCommRingCatIso.inv ≫
          Spec.map (CommRingCat.ofHom (algebraMap A_Kt _)))
        (j_V ≫ Spec.map Φ.toRingEquiv.toCommRingCatIso.hom) := by
      refine hpb_step.of_iso (Iso.refl _)
        (Scheme.Spec.mapIso (alignedRemSplitEquiv C m₀).toCommRingCatIso.op)
        (Iso.refl _) (Iso.refl _) ?_ (by simp) ?_ ?_
      · simp only [Iso.refl_hom, Category.id_comp, Functor.mapIso_hom]
        change Spec.map (CommRingCat.ofHom lift_Kt_prod) ≫
            Spec.map (alignedRemSplitEquiv C m₀).toCommRingCatIso.hom =
          Spec.map (CommRingCat.ofHom φ_rem)
        rw [← Spec.map_comp]
        rfl
      · simp only [Iso.refl_hom, Category.comp_id, Functor.mapIso_hom]
        change Spec.map (CommRingCat.ofHom (algebraMap A_Kt _)) =
          Spec.map (alignedRemSplitEquiv C m₀).toCommRingCatIso.hom ≫
            Spec.map (alignedRemSplitEquiv C m₀).toCommRingCatIso.inv ≫
            Spec.map (CommRingCat.ofHom (algebraMap A_Kt _))
        rw [← Category.assoc, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.id_comp]
      · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
        change Spec.map (CommRingCat.ofHom φ_step) = j_V ≫ Spec.map Φ.toRingEquiv.toCommRingCatIso.hom
        dsimp only [j_V, φ_step]
        rw [← Spec.map_comp]
        rfl
    have hmono := isPullback_comp_mono hpb_A_Kt (projChart0 (Polynomial K) D')
    change IsPullback _ _ (Spec.map (alignedRemSplitEquiv C m₀).toCommRingCatIso.inv ≫
      Spec.map (CommRingCat.ofHom (algebraMap A_Kt _)) ≫ projChart0 (Polynomial K) D') _
    simpa only [u_chart, Category.assoc] using hmono
  have hρ_0_Φ : ρ_0.comp Φ.toRingHom = ρ_0 := by
    refine MvPolynomial.ringHom_ext (fun p => ?_) (fun s => ?_)
    · change ρ_0 (Φ (MvPolynomial.C p)) = ρ_0 (MvPolynomial.C p)
      rw [shear0Equiv_C]
    · change ρ_0 (Φ (MvPolynomial.X s)) = ρ_0 (MvPolynomial.X s)
      rw [shear0Equiv_X, map_add, hρ_0_C]
      simp [Polynomial.eval_mul]
  have hQgood_ne : ρ_0 Q_good ≠ 0 := by
    change ρ_0 (∏ j ∈ S_good, Φ (mvPolySplitFirstEquiv D' (C'.linearPoly j))) ≠ 0
    rw [map_prod, Finset.prod_ne_zero_iff]
    intro j hj
    have hj_rem : j ∈ C.remFinset m₀ := (Finset.mem_filter.mp hj).1
    have hj_notM : C.cluster j ∉ M_bad := (Finset.mem_filter.mp hj).2
    have heval : ρ_0 (Φ (mvPolySplitFirstEquiv D' (C'.linearPoly j))) =
        ρ_0 (mvPolySplitFirstEquiv D' (C'.linearPoly j)) :=
      RingHom.congr_fun hρ_0_Φ _
    rw [heval]
    intro h0
    apply hj_notM
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj_rem).2,
      ⟨j, hj_rem, rfl, h0⟩⟩
  let ρ_V : Localization.Away Q_good →+* Ω :=
    IsLocalization.Away.lift Q_good (g := ρ_0) (isUnit_iff_ne_zero.mpr hQgood_ne)
  let p_V : GeometricPoint (Spec (.of (Localization.Away Q_good))) :=
    ⟨Ω, Spec.map (CommRingCat.ofHom ρ_V)⟩
  have hp_V_map : p_V.map (j_V ≫ u_chart) = p_P := by
    have hhom : Spec.map (CommRingCat.ofHom ρ_V) ≫
        (j_V ≫ Spec.map Φ.toRingEquiv.toCommRingCatIso.hom) = p_0_hom := by
      dsimp only [j_V]
      rw [← hρ_0_map, ← Spec.map_comp, ← Spec.map_comp]
      congr 1
      refine CommRingCat.hom_ext (RingHom.ext fun p => ?_)
      change ρ_V (algebraMap A_Kt (Localization.Away Q_good) (Φ p)) = ρ_0 p
      rw [IsLocalization.Away.lift_eq]
      exact RingHom.congr_fun hρ_0_Φ p
    have hhom' : (p_V.map (j_V ≫ u_chart)).hom = p_P.hom := by
      dsimp only [p_V, GeometricPoint.map, u_chart]
      calc Spec.map (CommRingCat.ofHom ρ_V) ≫ j_V ≫
            Spec.map Φ.toRingEquiv.toCommRingCatIso.hom ≫ projChart0 (Polynomial K) D'
          = (Spec.map (CommRingCat.ofHom ρ_V) ≫
              (j_V ≫ Spec.map Φ.toRingEquiv.toCommRingCatIso.hom)) ≫
              projChart0 (Polynomial K) D' := by
            simp only [Category.assoc]
        _ = p_0_hom ≫ projChart0 (Polynomial K) D' := by rw [hhom]
        _ = p_P.hom := hp_0_fac
    exact geometricPoint_eq_of_hom hhom'
  rw [← hp_V_map]
  exact isLocallyAcyclicAt_of_chart_shear_split K B hA hB_P toBase (alignedRemPhase C m₀)
    jc.immersion u_chart hu_base Q_bad Q_good g_bad g_good φ_rem hsq hphase p_V

set_option maxHeartbeats 400000 in
/-- Local acyclicity at a geometric point of the closed fibre over `t₀ = -b` landing at infinity
(`Z_k = 0`) in chart `D₊(T_{k+1})` (uses `C.IsMDS` + `shearSuccEquiv`). -/
private theorem isLocallyAcyclicAt_alignedRem_chartSucc_inf
    (K : Type) [Field K] [CharP K 2] [IsAlgClosed K]
    (B : BigEtaleSite.{0}) (hA : B.Contains (Spec (.of (Polynomial K))))
    {D' K_hyp M : ℕ} (hD' : 1 ≤ D') (C : ClusterArrangement K (D' + 1) K_hyp M)
    (hMDS : C.IsMDS) (m₀ : Fin M) (b : K)
    (hB_P : B.Contains (alignedRemCompactification C m₀).space)
    (p_P : GeometricPoint (alignedRemCompactification C m₀).space)
    (φ_K : K →+* p_P.residueField)
    (hp_toBase : p_P.hom ≫ (alignedRemCompactification C m₀).toBase =
      Spec.map (CommRingCat.ofHom (φ_K.comp (Polynomial.evalRingHom (-b)))))
    (k : Fin D')
    (p_k_hom : Spec (.of p_P.residueField) ⟶ Spec (.of (MvPolynomial (Fin D') (Polynomial K))))
    (hp_k_fac : p_k_hom ≫ projChartSucc (Polynomial K) k = p_P.hom)
    (hzk : (Scheme.Spec.preimage p_k_hom).unop.hom (MvPolynomial.X k) = 0) :
    let _ : Algebra (ZMod 2) (alignedRemRing C m₀) := algebraZMod2OfChar2 K _
    IsLocallyAcyclicAt B hB_P hA (alignedRemCompactification C m₀).toBase
      ((DerivedCategory.singleFunctor _ 0).obj
        ((etaleModuleUnderlyingAbelian (alignedRemCompactification C m₀).space (ZMod 3)).obj
          ((etaleModuleExtensionByZero.{0, 0} (ZMod 3) (alignedRemCompactification C m₀).immersion).obj
            (asSheafModN 3 (alignedRemPhase C m₀))))) p_P := by
  let _ : Algebra (ZMod 2) (alignedRemRing C m₀) := algebraZMod2OfChar2 K _
  let jc := alignedRemCompactification C m₀
  let P := jc.space
  let toBase := jc.toBase
  let Ω := p_P.residueField
  let C' := C.alignClusterToZero m₀
  let A_K := MvPolynomial (Fin D') K
  let A_Kt := MvPolynomial (Fin D') (Polynomial K)
  let : Algebra (ZMod 2) A_K := algebraZMod2OfChar2 K A_K
  let : Algebra (ZMod 2) A_Kt := algebraZMod2OfChar2 K A_Kt
  let ρ_k : A_Kt →+* Ω := (Scheme.Spec.preimage p_k_hom).unop.hom
  have hρ_k_map : Spec.map (CommRingCat.ofHom ρ_k) = p_k_hom := by
    simpa [ρ_k] using Scheme.Spec.map_preimage p_k_hom
  have hρ_k_C : ∀ p : Polynomial K, ρ_k (MvPolynomial.C p) = φ_K (Polynomial.eval (-b) p) := by
    intro p
    have hcomp : Spec.map (CommRingCat.ofHom (ρ_k.comp MvPolynomial.C)) =
        Spec.map (CommRingCat.ofHom (φ_K.comp (Polynomial.evalRingHom (-b)))) := by
      rw [← hp_toBase, ← hp_k_fac, Category.assoc]
      change Spec.map (CommRingCat.ofHom (ρ_k.comp MvPolynomial.C)) =
        p_k_hom ≫ projChartSucc (Polynomial K) k ≫ projToSpecCoeff (Polynomial K) D'
      rw [projChartSucc_comp_toBase, ← hρ_k_map, ← Spec.map_comp]
      rfl
    exact congrArg (fun f => f.unop.hom p) (Scheme.Spec.map_injective hcomp)
  let w_Ω : Fin D' → Ω := fun s => if s = k then 1 else ρ_k (MvPolynomial.X s)
  have hρ_k_lin : ∀ j : Fin K_hyp,
      ρ_k (chartSuccLinearPoly C m₀ k j) =
        ∑ s : Fin D', φ_K (C'.lin j s.succ) * w_Ω s := by
    intro j
    unfold chartSuccLinearPoly
    simp only [map_add, map_sum, map_mul, hρ_k_C, Polynomial.eval_C]
    rw [show ρ_k (MvPolynomial.X k) = 0 from hzk, mul_zero, zero_add]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
    congr 1
    · simp [w_Ω, C']
    · refine Finset.sum_congr rfl fun s hs => ?_
      have hsk : s ≠ k := Finset.ne_of_mem_erase hs
      simp [w_Ω, hsk, C']
  classical
  let M_bad : Finset (Fin M) := Finset.univ.filter fun m =>
    m ≠ m₀ ∧ ∑ s : Fin D', φ_K (C'.normal m s.succ) * w_Ω s = 0
  have hMbad_lt : M_bad.card < D' := by
    by_contra hge
    push Not at hge
    obtain ⟨S₀, hS₀_sub, hS₀_card⟩ := Finset.exists_subset_card_eq hge
    let S₀' : Finset (Fin (M - 1)) := S₀.attach.image fun m =>
      (ClusterArrangement.exists_otherClusterEmb_eq m₀ m.1
        (Finset.mem_filter.mp (hS₀_sub m.2)).2.1).choose
    have hS₀'_card : S₀'.card = D' := by
      rw [Finset.card_image_of_injective _ (fun m₁ m₂ h => Subtype.ext (by
        have h1 := (ClusterArrangement.exists_otherClusterEmb_eq m₀ m₁.1
          (Finset.mem_filter.mp (hS₀_sub m₁.2)).2.1).choose_spec
        have h2 := (ClusterArrangement.exists_otherClusterEmb_eq m₀ m₂.1
          (Finset.mem_filter.mp (hS₀_sub m₂.2)).2.1).choose_spec
        rw [← h1, ← h2, h]))]
      simpa using hS₀_card
    have hlin_Ω : LinearIndependent Ω
        (fun m : S₀ => fun s : Fin D' => φ_K (C'.normal m.1 s.succ)) := by
      have hfibre := (C.clusterFibre hD' hMDS m₀ 0).baseChange_isMDS φ_K
        (C.clusterFibre_isMDS hD' hMDS m₀ 0) S₀' (le_of_eq hS₀'_card)
      let eS : S₀ ≃ S₀' :=
        { toFun := fun m => ⟨(ClusterArrangement.exists_otherClusterEmb_eq m₀ m.1
              (Finset.mem_filter.mp (hS₀_sub m.2)).2.1).choose,
            Finset.mem_image.mpr ⟨m, Finset.mem_attach _ _, rfl⟩⟩
          invFun := fun m' =>
            ⟨ClusterArrangement.otherClusterEmb m₀ m'.1, by
              rcases Finset.mem_image.mp m'.2 with ⟨m, _, hm⟩
              have hspec := (ClusterArrangement.exists_otherClusterEmb_eq m₀ m.1
                (Finset.mem_filter.mp (hS₀_sub m.2)).2.1).choose_spec
              rw [← hm, hspec]
              exact m.2⟩
          left_inv := fun m => Subtype.ext (ClusterArrangement.exists_otherClusterEmb_eq m₀ m.1
            (Finset.mem_filter.mp (hS₀_sub m.2)).2.1).choose_spec
          right_inv := fun m' => by
            apply Subtype.ext
            apply (ClusterArrangement.otherClusterEmb m₀).injective
            dsimp only
            exact (ClusterArrangement.exists_otherClusterEmb_eq m₀
              (ClusterArrangement.otherClusterEmb m₀ m'.1)
              (ClusterArrangement.otherClusterEmb_ne m₀ m'.1)).choose_spec }
      rw [← linearIndependent_equiv eS] at hfibre
      convert hfibre using 1
      ext m s
      have hspec := (ClusterArrangement.exists_otherClusterEmb_eq m₀ m.1
        (Finset.mem_filter.mp (hS₀_sub m.2)).2.1).choose_spec
      change φ_K (C'.normal m.1 s.succ) =
        φ_K (C'.normal (ClusterArrangement.otherClusterEmb m₀ (eS m).1) s.succ)
      rw [show ClusterArrangement.otherClusterEmb m₀ (eS m).1 = m.1 from hspec]
    have hspan : Submodule.span Ω
        (Set.range (fun m : S₀ => fun s : Fin D' => φ_K (C'.normal m.1 s.succ))) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_eq_card hlin_Ω, Fintype.card_coe, hS₀_card, Module.finrank_fin_fun]
    let f_w : (Fin D' → Ω) →ₗ[Ω] Ω :=
      { toFun := fun u => ∑ s : Fin D', u s * w_Ω s
        map_add' := fun u₁ u₂ => by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun a u => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc]
          rw [Finset.mul_sum] }
    have hker : Submodule.span Ω
        (Set.range (fun m : S₀ => fun s : Fin D' => φ_K (C'.normal m.1 s.succ))) ≤
        LinearMap.ker f_w :=
      Submodule.span_le.mpr (by
        rintro _ ⟨m, rfl⟩
        exact LinearMap.mem_ker.mpr (Finset.mem_filter.mp (hS₀_sub m.2)).2.2)
    rw [hspan] at hker
    have hk0 : f_w (Pi.single k 1) = 0 := LinearMap.mem_ker.mp (hker Submodule.mem_top)
    have h10 : (1 : Ω) = 0 := by
      change ∑ s : Fin D', Pi.single (M := fun _ : Fin D' => Ω) k (1 : Ω) s * w_Ω s = 0 at hk0
      rw [Finset.sum_eq_single k] at hk0
      · simp [w_Ω] at hk0
      · intro s _ hsk; simp [Pi.single_eq_of_ne hsk]
      · intro hk'; exact absurd (Finset.mem_univ k) hk'
    exact one_ne_zero h10
  have hlin_proj : LinearIndependent K
      (fun m : M_bad => fun s : {s : Fin D' // s ≠ k} => C'.normal m.1 s.1.succ) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hk_sum : ∑ m : M_bad, c m * C'.normal m.1 k.succ = 0 := by
      apply φ_K.injective
      rw [map_zero, map_sum]
      have htot : ∑ m : M_bad, φ_K (c m) *
          (∑ s : Fin D', φ_K (C'.normal m.1 s.succ) * w_Ω s) = 0 :=
        Finset.sum_eq_zero fun m _ => by
          rw [(Finset.mem_filter.mp m.2).2.2, mul_zero]
      have hsplit : ∑ m : M_bad, φ_K (c m) *
          (∑ s : Fin D', φ_K (C'.normal m.1 s.succ) * w_Ω s) =
          (∑ m : M_bad, φ_K (c m * C'.normal m.1 k.succ)) +
          ∑ s ∈ Finset.univ.erase k,
            (∑ m : M_bad, φ_K (c m) * φ_K (C'.normal m.1 s.succ)) * w_Ω s := by
        have h1 : ∀ m : M_bad,
            φ_K (c m) * (∑ s : Fin D', φ_K (C'.normal m.1 s.succ) * w_Ω s) =
            φ_K (c m * C'.normal m.1 k.succ) +
            ∑ s ∈ Finset.univ.erase k, φ_K (c m) * φ_K (C'.normal m.1 s.succ) * w_Ω s := fun m => by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), mul_add,
            Finset.mul_sum, map_mul]
          congr 1
          · simp [w_Ω]
          · refine Finset.sum_congr rfl fun s _ => by ring
        simp only [h1, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => (Finset.sum_mul _ _ _).symm
      have hrest : ∑ s ∈ Finset.univ.erase k,
          (∑ m : M_bad, φ_K (c m) * φ_K (C'.normal m.1 s.succ)) * w_Ω s = 0 := by
        refine Finset.sum_eq_zero fun s hs => ?_
        have hcs := congrFun hc ⟨s, Finset.ne_of_mem_erase hs⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcs
        have hφs := congrArg φ_K hcs
        rw [map_sum, map_zero] at hφs
        have hφs' : ∑ m : M_bad, φ_K (c m) * φ_K (C'.normal m.1 s.succ) = 0 := by
          simpa [map_mul] using hφs
        rw [hφs', zero_mul]
      rw [hsplit, hrest, add_zero] at htot
      exact htot
    let M_bad' : Finset (Fin (M - 1)) := M_bad.attach.image fun m =>
      (ClusterArrangement.exists_otherClusterEmb_eq m₀ m.1 (Finset.mem_filter.mp m.2).2.1).choose
    have hMbad'_card : M_bad'.card ≤ D' :=
      (Finset.card_image_le.trans (by simp)).trans hMbad_lt.le
    have hlin_full : LinearIndependent K
        (fun m : M_bad => fun s : Fin D' => C'.normal m.1 s.succ) := by
      have hlin' := C.clusterFibre_normals_isMDS hMDS m₀ M_bad' hMbad'_card
      let eM : M_bad ≃ M_bad' :=
        { toFun := fun m => ⟨(ClusterArrangement.exists_otherClusterEmb_eq m₀ m.1
              (Finset.mem_filter.mp m.2).2.1).choose,
            Finset.mem_image.mpr ⟨m, Finset.mem_attach _ _, rfl⟩⟩
          invFun := fun m' =>
            ⟨ClusterArrangement.otherClusterEmb m₀ m'.1, by
              rcases Finset.mem_image.mp m'.2 with ⟨m, _, hm⟩
              have hspec := (ClusterArrangement.exists_otherClusterEmb_eq m₀ m.1
                (Finset.mem_filter.mp m.2).2.1).choose_spec
              rw [← hm, hspec]
              exact m.2⟩
          left_inv := fun m => Subtype.ext (ClusterArrangement.exists_otherClusterEmb_eq m₀ m.1
            (Finset.mem_filter.mp m.2).2.1).choose_spec
          right_inv := fun m' => by
            apply Subtype.ext
            apply (ClusterArrangement.otherClusterEmb m₀).injective
            dsimp only
            exact (ClusterArrangement.exists_otherClusterEmb_eq m₀
              (ClusterArrangement.otherClusterEmb m₀ m'.1)
              (ClusterArrangement.otherClusterEmb_ne m₀ m'.1)).choose_spec }
      rw [← linearIndependent_equiv eM] at hlin'
      convert hlin' using 1
      ext m s
      have hspec := (ClusterArrangement.exists_otherClusterEmb_eq m₀ m.1
        (Finset.mem_filter.mp m.2).2.1).choose_spec
      change C'.normal m.1 s.succ =
        C'.normal (ClusterArrangement.otherClusterEmb m₀ (eM m).1) s.succ
      rw [show ClusterArrangement.otherClusterEmb m₀ (eM m).1 = m.1 from hspec]
    refine Fintype.linearIndependent_iff.mp hlin_full c ?_
    ext s
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    by_cases hsk : s = k
    · subst hsk; exact hk_sum
    · simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hc ⟨s, hsk⟩
  obtain ⟨v', hv'⟩ := exists_dot_eq_of_linearIndependent
    (fun m : M_bad => fun s : {s : Fin D' // s ≠ k} => C'.normal m.1 s.1.succ) hlin_proj
    (fun m : M_bad => -C'.normal m.1 0)
  let v : Fin D' → K := fun s => if h : s = k then 0 else v' ⟨s, h⟩
  have hvk : v k = 0 := by simp [v]
  let Φ := shearSuccEquiv k v hvk (-b)
  let S_bad : Finset (Fin K_hyp) := (C.remFinset m₀).filter (fun j => C.cluster j ∈ M_bad)
  let S_good : Finset (Fin K_hyp) := (C.remFinset m₀).filter (fun j => C.cluster j ∉ M_bad)
  let badLinK (j : Fin K_hyp) : A_K :=
    MvPolynomial.C (C'.lin j 0 * (-b) + C'.const j) * MvPolynomial.X k +
      MvPolynomial.C (C'.lin j k.succ) +
      ∑ s ∈ Finset.univ.erase k, MvPolynomial.C (C'.lin j s.succ) * MvPolynomial.X s
  have hΦ_bad : ∀ j ∈ S_bad,
      Φ (chartSuccLinearPoly C m₀ k j) = MvPolynomial.map Polynomial.C (badLinK j) := by
    intro j hj
    have hj_M : C.cluster j ∈ M_bad := (Finset.mem_filter.mp hj).2
    have hΦ_exp : Φ (chartSuccLinearPoly C m₀ k j) =
        MvPolynomial.C (Polynomial.C (C'.lin j 0) * Polynomial.X + Polynomial.C (C'.const j)) *
            MvPolynomial.X k +
          MvPolynomial.C (Polynomial.C (C'.lin j k.succ)) +
          ((∑ s ∈ Finset.univ.erase k,
              MvPolynomial.C (Polynomial.C (C'.lin j s.succ)) * MvPolynomial.X s) +
            ∑ s ∈ Finset.univ.erase k,
              MvPolynomial.C (Polynomial.C (C'.lin j s.succ)) *
                (MvPolynomial.C (Polynomial.C (v s) * (Polynomial.X - Polynomial.C (-b))) *
                  MvPolynomial.X k)) := by
      unfold chartSuccLinearPoly
      rw [map_add, map_add, map_mul, map_sum, shearSuccEquiv_C, shearSuccEquiv_X_self,
        shearSuccEquiv_C]
      congr 1
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_mul, shearSuccEquiv_C, shearSuccEquiv_X, mul_add]
    rw [hΦ_exp]
    have hdot : ∑ s ∈ Finset.univ.erase k,
        MvPolynomial.C (Polynomial.C (C'.lin j s.succ)) *
          (MvPolynomial.C (Polynomial.C (v s) * (Polynomial.X - Polynomial.C (-b))) *
            MvPolynomial.X k) =
        MvPolynomial.C (Polynomial.C (-C'.lin j 0) * (Polynomial.X - Polynomial.C (-b))) *
          MvPolynomial.X k := by
      have hvj : ∑ s ∈ Finset.univ.erase k, C'.lin j s.succ * v s = -C'.lin j 0 := by
        have h1 := hv' ⟨C.cluster j, hj_M⟩
        have hsum_eq : ∑ s ∈ Finset.univ.erase k, C'.lin j s.succ * v s =
            ∑ s : {s : Fin D' // s ≠ k}, C'.normal (C.cluster j) s.1.succ * v' s := by
          rw [← Finset.sum_coe_sort (Finset.univ.erase k)]
          let eErase : {s // s ∈ Finset.univ.erase k} ≃ {s : Fin D' // s ≠ k} :=
            { toFun := fun s => ⟨s.1, Finset.ne_of_mem_erase s.2⟩
              invFun := fun s => ⟨s.1, Finset.mem_erase.mpr ⟨s.2, Finset.mem_univ _⟩⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          refine Fintype.sum_equiv eErase _ _ fun s => ?_
          have hne : s.1 ≠ k := Finset.ne_of_mem_erase s.2
          simp only [eErase, Equiv.coe_fn_mk, v, dite_eq_right (fun h => absurd h hne)]
          rw [C'.lin_eq_normal j]
          rfl
        rw [hsum_eq, h1]
        rw [C'.lin_eq_normal j]
        rfl
      rw [← hvj]
      have hpull : ∑ s ∈ Finset.univ.erase k,
          MvPolynomial.C (Polynomial.C (C'.lin j s.succ)) *
            (MvPolynomial.C (Polynomial.C (v s) * (Polynomial.X - Polynomial.C (-b))) *
              MvPolynomial.X k) =
          (∑ s ∈ Finset.univ.erase k,
            MvPolynomial.C (Polynomial.C (C'.lin j s.succ * v s) *
              (Polynomial.X - Polynomial.C (-b)))) * MvPolynomial.X k := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [map_mul]
        ring
      rw [hpull, ← map_sum, ← Finset.sum_mul, ← map_sum]
    have hrearr :
        MvPolynomial.C (Polynomial.C (C'.lin j 0) * Polynomial.X + Polynomial.C (C'.const j)) *
            MvPolynomial.X k +
          MvPolynomial.C (Polynomial.C (C'.lin j k.succ)) +
          ((∑ s ∈ Finset.univ.erase k,
              MvPolynomial.C (Polynomial.C (C'.lin j s.succ)) * MvPolynomial.X s) +
            ∑ s ∈ Finset.univ.erase k,
              MvPolynomial.C (Polynomial.C (C'.lin j s.succ)) *
                (MvPolynomial.C (Polynomial.C (v s) * (Polynomial.X - Polynomial.C (-b))) *
                  MvPolynomial.X k)) =
        (MvPolynomial.C (Polynomial.C (C'.lin j 0) * Polynomial.X + Polynomial.C (C'.const j)) *
            MvPolynomial.X k +
          ∑ s ∈ Finset.univ.erase k,
            MvPolynomial.C (Polynomial.C (C'.lin j s.succ)) *
              (MvPolynomial.C (Polynomial.C (v s) * (Polynomial.X - Polynomial.C (-b))) *
                MvPolynomial.X k)) +
          MvPolynomial.C (Polynomial.C (C'.lin j k.succ)) +
          ∑ s ∈ Finset.univ.erase k,
            MvPolynomial.C (Polynomial.C (C'.lin j s.succ)) * MvPolynomial.X s := by ring
    rw [hrearr, hdot]
    unfold badLinK
    simp only [map_add, map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X]
    congr 2
    rw [← add_mul]
    simp only [map_neg, map_sub]
    ring
  let Q_bad : A_K := MvPolynomial.X k * ∏ j ∈ S_bad, badLinK j
  let Q_good : A_Kt := ∏ j ∈ S_good, Φ (chartSuccLinearPoly C m₀ k j)
  let P_succ : A_Kt := ∏ j ∈ C.remFinset m₀, chartSuccLinearPoly C m₀ k j
  have hΦ_prod : Φ (MvPolynomial.X k * P_succ) =
      MvPolynomial.map Polynomial.C Q_bad * Q_good := by
    dsimp only [P_succ, Q_bad, Q_good]
    rw [map_mul, shearSuccEquiv_X_self, map_prod, map_mul, MvPolynomial.map_X, map_prod]
    have hpart := (Finset.prod_filter_mul_prod_filter_not (C.remFinset m₀)
      (fun j => C.cluster j ∈ M_bad)
      (fun j => Φ (chartSuccLinearPoly C m₀ k j))).symm
    rw [hpart, mul_assoc]
    congr 2
    exact Finset.prod_congr rfl fun j hj => hΦ_bad j hj
  let : Algebra (ZMod 2) (Localization.Away Q_bad) := algebraZMod2OfChar2 K _
  let : Algebra (ZMod 2) (Localization.Away Q_good) := algebraZMod2OfChar2 K _
  let Q_prod : A_Kt := MvPolynomial.map Polynomial.C Q_bad * Q_good
  let hbad_u (j : S_bad) : IsUnit (algebraMap A_K (Localization.Away Q_bad) (badLinK j.1)) :=
    isUnit_of_dvd_unit (map_dvd _ (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem badLinK j.2) _))
      (IsLocalization.Away.algebraMap_isUnit Q_bad)
  let hgood_u (j : S_good) : IsUnit (algebraMap A_Kt (Localization.Away Q_good)
      (Φ (chartSuccLinearPoly C m₀ k j.1))) :=
    isUnit_of_dvd_unit
      (map_dvd _ (Finset.dvd_prod_of_mem (fun r => Φ (chartSuccLinearPoly C m₀ k r)) j.2))
      (IsLocalization.Away.algebraMap_isUnit Q_good)
  let g_bad : Localization.Away Q_bad :=
    ∑ j ∈ S_bad.attach,
      algebraMap A_K _ (MvPolynomial.C (C'.coeff j.1) * MvPolynomial.X k) * ↑(hbad_u j).unit⁻¹
  let g_good : Localization.Away Q_good :=
    ∑ j ∈ S_good.attach,
      algebraMap A_Kt _ (MvPolynomial.C (Polynomial.C (C'.coeff j.1)) * MvPolynomial.X k) *
        ↑(hgood_u j).unit⁻¹
  let L_k := Localization.Away (MvPolynomial.X k : A_Kt)
  let L_tot := Localization.Away (MvPolynomial.X k * P_succ : A_Kt)
  let liftK_tot : L_k →+* L_tot :=
    IsLocalization.Away.lift (MvPolynomial.X k) (g := algebraMap A_Kt L_tot)
      (isUnit_of_dvd_unit (map_dvd _ (dvd_mul_right (MvPolynomial.X k) P_succ))
        (IsLocalization.Away.algebraMap_isUnit (MvPolynomial.X k * P_succ)))
  have htrans_prod :
      overlapTransitionHom (Polynomial K) k
          (mvPolySplitFirstEquiv D' (C.alignedRemPoly m₀)) *
        algebraMap A_Kt L_k (MvPolynomial.X k) ^ (C.remFinset m₀).card =
      algebraMap A_Kt L_k P_succ := by
    unfold ClusterArrangement.alignedRemPoly
    dsimp only [P_succ]
    rw [map_prod, map_prod, map_prod, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => overlapTransitionHom_alignedLinearPoly_mul C m₀ k j
  have hunit_tot : IsUnit (liftK_tot (overlapTransitionHom (Polynomial K) k
      (mvPolySplitFirstEquiv D' (C.alignedRemPoly m₀)))) := by
    have hmul_eq : liftK_tot (overlapTransitionHom (Polynomial K) k
          (mvPolySplitFirstEquiv D' (C.alignedRemPoly m₀))) *
        algebraMap A_Kt L_tot (MvPolynomial.X k) ^ (C.remFinset m₀).card =
        algebraMap A_Kt L_tot P_succ := by
      have h1 := congrArg liftK_tot htrans_prod
      rw [map_mul, map_pow, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq] at h1
      exact h1
    have hu_P : IsUnit (algebraMap A_Kt L_tot P_succ) :=
      isUnit_of_dvd_unit (map_dvd _ (dvd_mul_left P_succ (MvPolynomial.X k)))
        (IsLocalization.Away.algebraMap_isUnit (MvPolynomial.X k * P_succ))
    rw [← hmul_eq] at hu_P
    exact isUnit_of_mul_isUnit_left hu_P
  let lift_rem_tot :
      Localization.Away (mvPolySplitFirstEquiv (k := K) D' (C.alignedRemPoly m₀)) →+* L_tot :=
    IsLocalization.Away.lift (mvPolySplitFirstEquiv (k := K) D' (C.alignedRemPoly m₀))
      (g := liftK_tot.comp (overlapTransitionHom (Polynomial K) k)) hunit_tot
  let eΦ_tot : L_tot ≃+* Localization.Away Q_prod :=
    IsLocalization.ringEquivOfRingEquiv L_tot (Localization.Away Q_prod) Φ.toRingEquiv
      ((Submonoid.map_powers Φ.toRingEquiv.toMonoidHom (MvPolynomial.X k * P_succ)).trans
        (congrArg Submonoid.powers hΦ_prod))
  let φ_rem : alignedRemRing C m₀ →+* Localization.Away Q_prod :=
    (eΦ_tot.toRingHom.comp lift_rem_tot).comp (alignedRemSplitEquiv C m₀).toRingHom
  have heΦ_alg : ∀ p : A_Kt,
      eΦ_tot (algebraMap A_Kt L_tot p) = algebraMap A_Kt (Localization.Away Q_prod) (Φ p) :=
    fun p => IsLocalization.ringEquivOfRingEquiv_eq _ p
  have hφ_rem_lin : ∀ j : Fin K_hyp,
      φ_rem (algebraMap (MvPolynomial (Fin (D' + 1)) K) (alignedRemRing C m₀) (C'.linearPoly j)) *
        algebraMap A_Kt (Localization.Away Q_prod) (MvPolynomial.X k) =
      algebraMap A_Kt (Localization.Away Q_prod) (Φ (chartSuccLinearPoly C m₀ k j)) := fun j => by
    dsimp only [φ_rem, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    rw [alignedRemSplitEquiv_algebraMap]
    have h1 : lift_rem_tot (algebraMap A_Kt
          (Localization.Away (mvPolySplitFirstEquiv (k := K) D' (C.alignedRemPoly m₀)))
          (mvPolySplitFirstEquiv D' (C'.linearPoly j))) =
        liftK_tot (overlapTransitionHom (Polynomial K) k
          (mvPolySplitFirstEquiv D' (C'.linearPoly j))) :=
      IsLocalization.Away.lift_eq
        (S := Localization.Away (mvPolySplitFirstEquiv (k := K) D' (C.alignedRemPoly m₀)))
        (mvPolySplitFirstEquiv (k := K) D' (C.alignedRemPoly m₀)) hunit_tot
        (mvPolySplitFirstEquiv D' (C'.linearPoly j))
    rw [h1]
    have hXk : algebraMap A_Kt (Localization.Away Q_prod) (MvPolynomial.X k) =
        eΦ_tot (liftK_tot (algebraMap A_Kt L_k (MvPolynomial.X k))) := by
      rw [IsLocalization.Away.lift_eq (S := L_k) (MvPolynomial.X k), heΦ_alg, shearSuccEquiv_X_self]
    rw [hXk, ← map_mul, ← map_mul, overlapTransitionHom_alignedLinearPoly_mul,
      IsLocalization.Away.lift_eq (S := L_k) (MvPolynomial.X k), heΦ_alg]
  have hφ_rem_C : ∀ c : K,
      φ_rem (algebraMap (MvPolynomial (Fin (D' + 1)) K) (alignedRemRing C m₀) (MvPolynomial.C c)) =
        algebraMap A_Kt (Localization.Away Q_prod) (MvPolynomial.C (Polynomial.C c)) := fun c => by
    dsimp only [φ_rem, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    rw [alignedRemSplitEquiv_algebraMap]
    have hC : mvPolySplitFirstEquiv D' (MvPolynomial.C c) = MvPolynomial.C (Polynomial.C c) := by
      simpa [MvPolynomial.algebraMap_eq] using (mvPolySplitFirstEquiv (k := K) D').commutes c
    rw [hC,
      IsLocalization.Away.lift_eq
        (S := Localization.Away (mvPolySplitFirstEquiv (k := K) D' (C.alignedRemPoly m₀)))
        (mvPolySplitFirstEquiv (k := K) D' (C.alignedRemPoly m₀)) hunit_tot,
      RingHom.comp_apply, overlapTransitionHom_C,
      IsLocalization.Away.lift_eq (S := L_k) (MvPolynomial.X k), heΦ_alg, shearSuccEquiv_C]
  have hphase : φ_rem (alignedRemPhase C m₀) =
      awayBadToProd Q_bad Q_good g_bad + awayGoodToProd Q_bad Q_good g_good := by
    unfold alignedRemPhase
    rw [map_sum]
    have hpart := (Finset.sum_filter_add_sum_filter_not (C.remFinset m₀)
      (fun j => C.cluster j ∈ M_bad)
      (fun j => if hj : j ∈ C.remFinset m₀ then
        φ_rem (algebraMap (MvPolynomial (Fin (D' + 1)) K) (alignedRemRing C m₀)
            (MvPolynomial.C (C'.coeff j)) *
          ↑(isUnit_of_dvd_unit
            (map_dvd (algebraMap (MvPolynomial (Fin (D' + 1)) K) (alignedRemRing C m₀))
              (Finset.dvd_prod_of_mem (fun r => C'.linearPoly r) hj))
            (IsLocalization.Away.algebraMap_isUnit (C.alignedRemPoly m₀))).unit⁻¹)
        else 0)).symm
    have hsum_dite : ∑ j ∈ C.remFinset m₀,
        (if hj : j ∈ C.remFinset m₀ then
          φ_rem (algebraMap (MvPolynomial (Fin (D' + 1)) K) (alignedRemRing C m₀)
              (MvPolynomial.C (C'.coeff j)) *
            ↑(isUnit_of_dvd_unit
              (map_dvd (algebraMap (MvPolynomial (Fin (D' + 1)) K) (alignedRemRing C m₀))
                (Finset.dvd_prod_of_mem (fun r => C'.linearPoly r) hj))
              (IsLocalization.Away.algebraMap_isUnit (C.alignedRemPoly m₀))).unit⁻¹)
          else 0) =
        ∑ j ∈ (C.remFinset m₀).attach,
          φ_rem (algebraMap (MvPolynomial (Fin (D' + 1)) K) (alignedRemRing C m₀)
              (MvPolynomial.C (C'.coeff j.1)) *
            ↑(isUnit_of_dvd_unit
              (map_dvd (algebraMap (MvPolynomial (Fin (D' + 1)) K) (alignedRemRing C m₀))
                (Finset.dvd_prod_of_mem (fun r => C'.linearPoly r) j.2))
              (IsLocalization.Away.algebraMap_isUnit (C.alignedRemPoly m₀))).unit⁻¹) := by
      rw [← Finset.sum_attach (C.remFinset m₀)]
      refine Finset.sum_congr rfl fun j _ => dite_eq_left j.2
    rw [← hsum_dite, hpart]
    congr 1
    · rw [← Finset.sum_attach S_bad, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj_rem : j.1 ∈ C.remFinset m₀ := (Finset.mem_filter.mp j.2).1
      rw [dite_eq_left hj_rem, map_mul, map_mul, hφ_rem_C]
      have hbad_num : awayBadToProd Q_bad Q_good
            (algebraMap A_K (Localization.Away Q_bad)
              (MvPolynomial.C (C'.coeff j.1) * MvPolynomial.X k)) =
          algebraMap A_Kt (Localization.Away Q_prod)
            (MvPolynomial.C (Polynomial.C (C'.coeff j.1))) *
            algebraMap A_Kt (Localization.Away Q_prod) (MvPolynomial.X k) := by
        have h1 := awayBadToProd_algebraMap Q_bad Q_good
          (MvPolynomial.C (C'.coeff j.1) * MvPolynomial.X k)
        have hmap : MvPolynomial.map Polynomial.C (MvPolynomial.C (C'.coeff j.1) * MvPolynomial.X k) =
            MvPolynomial.C (Polynomial.C (C'.coeff j.1)) * MvPolynomial.X k := by
          rw [map_mul, MvPolynomial.map_C, MvPolynomial.map_X]
        exact h1.trans (by
          change algebraMap A_Kt (Localization.Away Q_prod)
            (MvPolynomial.map Polynomial.C (MvPolynomial.C (C'.coeff j.1) * MvPolynomial.X k)) = _
          rw [hmap, map_mul])
      rw [hbad_num, mul_assoc]
      refine congrArg (_ * ·) ?_
      have hu_bad_prod : IsUnit (algebraMap A_Kt (Localization.Away Q_prod)
          (MvPolynomial.map Polynomial.C (badLinK j.1))) := by
        rw [← awayBadToProd_algebraMap Q_bad Q_good (badLinK j.1)]
        exact (hbad_u j).map (awayBadToProd Q_bad Q_good)
      have hinv_bad : awayBadToProd Q_bad Q_good ↑(hbad_u j).unit⁻¹ =
          ↑hu_bad_prod.unit⁻¹ :=
        map_unit_inv_eq (awayBadToProd Q_bad Q_good)
          (awayBadToProd_algebraMap Q_bad Q_good (badLinK j.1)) (hbad_u j) hu_bad_prod
      rw [hinv_bad]
      refine hu_bad_prod.mul_left_cancel ?_
      have hmul_id : ∀ (hu : IsUnit (algebraMap (MvPolynomial (Fin (D' + 1)) K) (alignedRemRing C m₀)
            (C'.linearPoly j.1))),
          algebraMap A_Kt (Localization.Away Q_prod)
            (MvPolynomial.map Polynomial.C (badLinK j.1)) *
          φ_rem (↑hu.unit⁻¹ : alignedRemRing C m₀) =
          algebraMap A_Kt (Localization.Away Q_prod) (MvPolynomial.X k) := by
        intro hu
        rw [← hΦ_bad j.1 j.2, ← hφ_rem_lin j.1, mul_comm (φ_rem _), mul_assoc, ← map_mul,
          show algebraMap (MvPolynomial (Fin (D' + 1)) K) (alignedRemRing C m₀) (C'.linearPoly j.1) *
            (↑hu.unit⁻¹ : alignedRemRing C m₀) = 1 from hu.unit.mul_inv,
          map_one, mul_one]
      rw [hmul_id, mul_left_comm,
        show algebraMap A_Kt (Localization.Away Q_prod)
            (MvPolynomial.map Polynomial.C (badLinK j.1)) *
          (↑hu_bad_prod.unit⁻¹ : Localization.Away Q_prod) = 1 from hu_bad_prod.unit.mul_inv,
        mul_one]
    · rw [← Finset.sum_attach S_good, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj_rem : j.1 ∈ C.remFinset m₀ := (Finset.mem_filter.mp j.2).1
      rw [dite_eq_left hj_rem, map_mul, map_mul, hφ_rem_C]
      have hgood_num : awayGoodToProd Q_bad Q_good
            (algebraMap A_Kt (Localization.Away Q_good)
              (MvPolynomial.C (Polynomial.C (C'.coeff j.1)) * MvPolynomial.X k)) =
          algebraMap A_Kt (Localization.Away Q_prod)
            (MvPolynomial.C (Polynomial.C (C'.coeff j.1))) *
            algebraMap A_Kt (Localization.Away Q_prod) (MvPolynomial.X k) := by
        have h1 := awayGoodToProd_algebraMap Q_bad Q_good
          (MvPolynomial.C (Polynomial.C (C'.coeff j.1)) * MvPolynomial.X k)
        exact h1.trans (by
          change algebraMap A_Kt (Localization.Away Q_prod)
            (MvPolynomial.C (Polynomial.C (C'.coeff j.1)) * MvPolynomial.X k) = _
          rw [map_mul])
      rw [hgood_num, mul_assoc]
      refine congrArg (_ * ·) ?_
      have hu_good_prod : IsUnit (algebraMap A_Kt (Localization.Away Q_prod)
          (Φ (chartSuccLinearPoly C m₀ k j.1))) := by
        rw [← awayGoodToProd_algebraMap Q_bad Q_good (Φ (chartSuccLinearPoly C m₀ k j.1))]
        exact (hgood_u j).map (awayGoodToProd Q_bad Q_good)
      have hinv_good : awayGoodToProd Q_bad Q_good ↑(hgood_u j).unit⁻¹ =
          ↑hu_good_prod.unit⁻¹ :=
        map_unit_inv_eq (awayGoodToProd Q_bad Q_good)
          (awayGoodToProd_algebraMap Q_bad Q_good _) (hgood_u j) hu_good_prod
      rw [hinv_good]
      refine hu_good_prod.mul_left_cancel ?_
      have hmul_id : ∀ (hu : IsUnit (algebraMap (MvPolynomial (Fin (D' + 1)) K) (alignedRemRing C m₀)
            (C'.linearPoly j.1))),
          algebraMap A_Kt (Localization.Away Q_prod)
            (Φ (chartSuccLinearPoly C m₀ k j.1)) *
          φ_rem (↑hu.unit⁻¹ : alignedRemRing C m₀) =
          algebraMap A_Kt (Localization.Away Q_prod) (MvPolynomial.X k) := by
        intro hu
        rw [← hφ_rem_lin j.1, mul_comm (φ_rem _), mul_assoc, ← map_mul,
          show algebraMap (MvPolynomial (Fin (D' + 1)) K) (alignedRemRing C m₀) (C'.linearPoly j.1) *
            (↑hu.unit⁻¹ : alignedRemRing C m₀) = 1 from hu.unit.mul_inv,
          map_one, mul_one]
      rw [hmul_id, mul_left_comm,
        show algebraMap A_Kt (Localization.Away Q_prod)
            (Φ (chartSuccLinearPoly C m₀ k j.1)) *
          (↑hu_good_prod.unit⁻¹ : Localization.Away Q_prod) = 1 from hu_good_prod.unit.mul_inv,
        mul_one]
  let u_chart : Spec (.of A_Kt) ⟶ P :=
    Spec.map Φ.toRingEquiv.toCommRingCatIso.hom ≫ projChartSucc (Polynomial K) k
  have : IsIso (Spec.map Φ.toRingEquiv.toCommRingCatIso.hom) :=
    Functor.map_isIso Scheme.Spec Φ.toRingEquiv.toCommRingCatIso.hom.op
  have : IsOpenImmersion (Spec.map Φ.toRingEquiv.toCommRingCatIso.hom) :=
    IsOpenImmersion.of_isIso _
  have : IsOpenImmersion u_chart := inferInstance
  have hu_base : u_chart ≫ toBase =
      Spec.map (CommRingCat.ofHom (MvPolynomial.C : Polynomial K →+* A_Kt)) := by
    change (Spec.map Φ.toRingEquiv.toCommRingCatIso.hom ≫ projChartSucc (Polynomial K) k) ≫
      projToSpecCoeff (Polynomial K) D' = _
    rw [Category.assoc, projChartSucc_comp_toBase, ← Spec.map_comp]
    congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun p => ?_)
    exact shearSuccEquiv_C k v hvk (-b) p
  let j_V : Spec (.of (Localization.Away Q_good)) ⟶ Spec (.of A_Kt) :=
    Spec.map (CommRingCat.ofHom (algebraMap A_Kt (Localization.Away Q_good)))
  have hpb_chartk : IsPullback
      (Spec.map (CommRingCat.ofHom (lift_rem_tot.comp (alignedRemSplitEquiv C m₀).toRingHom)))
      (Spec.map (CommRingCat.ofHom (algebraMap A_Kt L_tot)))
      jc.immersion
      (projChartSucc (Polynomial K) k) := by
    have hpb_ov := isPullback_projChart0_projChartSucc (Polynomial K) k
    let q_tr : L_k := overlapTransitionHom (Polynomial K) k
      (mvPolySplitFirstEquiv D' (C.alignedRemPoly m₀))
    let _ : Algebra L_k L_tot := liftK_tot.toAlgebra
    have _ : IsLocalization.Away (algebraMap A_Kt L_k P_succ) L_tot :=
      isLocalization_away_X_mul_prod k P_succ
        (isUnit_of_dvd_unit (map_dvd _ (dvd_mul_right (MvPolynomial.X k) P_succ))
          (IsLocalization.Away.algebraMap_isUnit (MvPolynomial.X k * P_succ)))
    have _ : IsLocalization.Away q_tr L_tot :=
      isLocalization_away_of_mul_unit
        ((IsLocalization.Away.algebraMap_isUnit (S := L_k) (MvPolynomial.X k : A_Kt)).pow
          (C.remFinset m₀).card)
        htrans_prod
    have hpb_top : IsPullback
        (Spec.map (CommRingCat.ofHom lift_rem_tot))
        (Spec.map (CommRingCat.ofHom liftK_tot))
        (Spec.map (CommRingCat.ofHom (algebraMap A_Kt _)))
        (Spec.map (CommRingCat.ofHom (overlapTransitionHom (Polynomial K) k))) :=
      isPullback_specMap_away_of_isLocalization (overlapTransitionHom (Polynomial K) k)
        (mvPolySplitFirstEquiv (k := K) D' (C.alignedRemPoly m₀)) lift_rem_tot
        fun p => IsLocalization.Away.lift_eq
          (S := Localization.Away (mvPolySplitFirstEquiv (k := K) D' (C.alignedRemPoly m₀)))
          (mvPolySplitFirstEquiv (k := K) D' (C.alignedRemPoly m₀)) hunit_tot p
    have hpaste := hpb_top.paste_vert hpb_ov
    have hbot : Spec.map (CommRingCat.ofHom liftK_tot) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A_Kt L_k)) =
        Spec.map (CommRingCat.ofHom (algebraMap A_Kt L_tot)) := by
      rw [← Spec.map_comp]
      congr 1
      refine CommRingCat.hom_ext (RingHom.ext fun p =>
        IsLocalization.Away.lift_eq (S := L_k) (MvPolynomial.X k)
          (isUnit_of_dvd_unit (map_dvd _ (dvd_mul_right (MvPolynomial.X k) P_succ))
            (IsLocalization.Away.algebraMap_isUnit (MvPolynomial.X k * P_succ))) p)
    rw [hbot] at hpaste
    refine hpaste.of_iso (Iso.refl _)
      (Scheme.Spec.mapIso (alignedRemSplitEquiv C m₀).toCommRingCatIso.op)
      (Iso.refl _) (Iso.refl _) ?_ (by simp) ?_ (by simp)
    · simp only [Iso.refl_hom, Category.id_comp, Functor.mapIso_hom]
      change Spec.map (CommRingCat.ofHom lift_rem_tot) ≫
          Spec.map (alignedRemSplitEquiv C m₀).toCommRingCatIso.hom =
        Spec.map (CommRingCat.ofHom (lift_rem_tot.comp (alignedRemSplitEquiv C m₀).toRingHom))
      rw [← Spec.map_comp]
      rfl
    · simp only [Iso.refl_hom, Category.comp_id, Functor.mapIso_hom]
      change Spec.map (CommRingCat.ofHom (algebraMap A_Kt _)) ≫ projChart0 (Polynomial K) D' =
        Spec.map (alignedRemSplitEquiv C m₀).toCommRingCatIso.hom ≫
          Spec.map (alignedRemSplitEquiv C m₀).toCommRingCatIso.inv ≫
          Spec.map (CommRingCat.ofHom (algebraMap A_Kt _)) ≫ projChart0 (Polynomial K) D'
      rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id,
        Category.id_comp]
  have hpb_V_Φ : IsPullback
      (Spec.map eΦ_tot.toCommRingCatIso.hom)
      (Spec.map (CommRingCat.ofHom (awayGoodToProd Q_bad Q_good)))
      (Spec.map (CommRingCat.ofHom (algebraMap A_Kt L_tot)))
      (j_V ≫ Spec.map Φ.toRingEquiv.toCommRingCatIso.hom) := by
    let φ_step : A_Kt →+* Localization.Away Q_good :=
      (algebraMap A_Kt (Localization.Away Q_good)).comp Φ.toRingHom
    have hφ_step_Q : φ_step (MvPolynomial.X k * P_succ) =
        algebraMap A_Kt (Localization.Away Q_good) (MvPolynomial.map Polynomial.C Q_bad) *
          algebraMap A_Kt (Localization.Away Q_good) Q_good := by
      change algebraMap A_Kt (Localization.Away Q_good) (Φ (MvPolynomial.X k * P_succ)) = _
      rw [hΦ_prod, map_mul]
    let _ : Algebra (Localization.Away Q_good) (Localization.Away Q_prod) :=
      (awayGoodToProd Q_bad Q_good).toAlgebra
    have _ : IsLocalization.Away
        (algebraMap A_Kt (Localization.Away Q_good) (MvPolynomial.map Polynomial.C Q_bad))
        (Localization.Away Q_prod) := isLocalization_awayGoodToProd Q_bad Q_good
    have hu_g := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away Q_good) Q_good
    have _ : IsLocalization.Away (φ_step (MvPolynomial.X k * P_succ))
        (Localization.Away Q_prod) :=
      isLocalization_away_of_mul_unit
        (p := algebraMap A_Kt (Localization.Away Q_good) (MvPolynomial.map Polynomial.C Q_bad))
        (u := ↑hu_g.unit⁻¹) hu_g.unit⁻¹.isUnit
        (by
          rw [hφ_step_Q, mul_assoc,
            show algebraMap A_Kt (Localization.Away Q_good) Q_good *
              (↑hu_g.unit⁻¹ : Localization.Away Q_good) = 1 from hu_g.unit.mul_inv,
            mul_one])
    have hpb_step := isPullback_specMap_away_of_isLocalization φ_step
      (MvPolynomial.X k * P_succ) eΦ_tot.toRingHom fun p => by
        change eΦ_tot (algebraMap A_Kt L_tot p) = awayGoodToProd Q_bad Q_good (φ_step p)
        exact (heΦ_alg p).trans (awayGoodToProd_algebraMap Q_bad Q_good (Φ p)).symm
    refine hpb_step.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) (by simp) ?_
    simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    dsimp only [j_V, φ_step]
    rw [← Spec.map_comp]
    rfl
  have hsq : IsPullback
      (Spec.map (CommRingCat.ofHom φ_rem))
      (Spec.map (CommRingCat.ofHom (awayGoodToProd Q_bad Q_good)))
      jc.immersion
      (j_V ≫ u_chart) := by
    have hp := hpb_V_Φ.paste_horiz hpb_chartk
    have htop : Spec.map eΦ_tot.toCommRingCatIso.hom ≫
        Spec.map (CommRingCat.ofHom (lift_rem_tot.comp (alignedRemSplitEquiv C m₀).toRingHom)) =
        Spec.map (CommRingCat.ofHom φ_rem) := by
      rw [← Spec.map_comp]; rfl
    rw [htop, Category.assoc] at hp
    exact hp
  have hρ_k_Φ : ρ_k.comp Φ.toRingHom = ρ_k := by
    refine MvPolynomial.ringHom_ext (fun p => ?_) (fun s => ?_)
    · change ρ_k (Φ (MvPolynomial.C p)) = ρ_k (MvPolynomial.C p)
      rw [shearSuccEquiv_C]
    · change ρ_k (Φ (MvPolynomial.X s)) = ρ_k (MvPolynomial.X s)
      rw [shearSuccEquiv_X, map_add, map_mul]
      rw [show ρ_k (MvPolynomial.X k) = 0 from hzk, mul_zero, add_zero]
  have hQgood_ne : ρ_k Q_good ≠ 0 := by
    change ρ_k (∏ j ∈ S_good, Φ (chartSuccLinearPoly C m₀ k j)) ≠ 0
    rw [map_prod, Finset.prod_ne_zero_iff]
    intro j hj
    have hj_rem : j ∈ C.remFinset m₀ := (Finset.mem_filter.mp hj).1
    have hj_notM : C.cluster j ∉ M_bad := (Finset.mem_filter.mp hj).2
    have heval : ρ_k (Φ (chartSuccLinearPoly C m₀ k j)) = ρ_k (chartSuccLinearPoly C m₀ k j) :=
      RingHom.congr_fun hρ_k_Φ _
    rw [heval, hρ_k_lin]
    intro h0
    apply hj_notM
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj_rem).2, ?_⟩
    rw [show C'.lin j = C'.normal (C.cluster j) from C'.lin_eq_normal j] at h0
    exact h0
  let ρ_V : Localization.Away Q_good →+* Ω :=
    IsLocalization.Away.lift Q_good (g := ρ_k) (isUnit_iff_ne_zero.mpr hQgood_ne)
  let p_V : GeometricPoint (Spec (.of (Localization.Away Q_good))) :=
    ⟨Ω, Spec.map (CommRingCat.ofHom ρ_V)⟩
  have hp_V_map : p_V.map (j_V ≫ u_chart) = p_P := by
    have hhom : Spec.map (CommRingCat.ofHom ρ_V) ≫
        (j_V ≫ Spec.map Φ.toRingEquiv.toCommRingCatIso.hom) = p_k_hom := by
      dsimp only [j_V]
      rw [← hρ_k_map, ← Spec.map_comp, ← Spec.map_comp]
      congr 1
      refine CommRingCat.hom_ext (RingHom.ext fun p => ?_)
      change ρ_V (algebraMap A_Kt (Localization.Away Q_good) (Φ p)) = ρ_k p
      rw [IsLocalization.Away.lift_eq]
      exact RingHom.congr_fun hρ_k_Φ p
    have hhom' : (p_V.map (j_V ≫ u_chart)).hom = p_P.hom := by
      dsimp only [p_V, GeometricPoint.map, u_chart]
      calc Spec.map (CommRingCat.ofHom ρ_V) ≫ j_V ≫
            Spec.map Φ.toRingEquiv.toCommRingCatIso.hom ≫ projChartSucc (Polynomial K) k
          = (Spec.map (CommRingCat.ofHom ρ_V) ≫
              (j_V ≫ Spec.map Φ.toRingEquiv.toCommRingCatIso.hom)) ≫
              projChartSucc (Polynomial K) k := by
            simp only [Category.assoc]
        _ = p_k_hom ≫ projChartSucc (Polynomial K) k := by rw [hhom]
        _ = p_P.hom := hp_k_fac
    exact geometricPoint_eq_of_hom hhom'
  rw [← hp_V_map]
  exact isLocallyAcyclicAt_of_chart_shear_split K B hA hB_P toBase (alignedRemPhase C m₀)
    jc.immersion u_chart hu_base Q_bad Q_good g_bad g_good φ_rem hsq hphase p_V

/-- **Main Theorem of §4 (`ActivePoleSpecialization`)**: for an MDS GAP cluster arrangement `C` in
dimension `D' + 1` (`1 ≤ D'`) over an algebraically closed field `K` of characteristic `2`, with
active cluster `m₀` having nonzero residue at `b : K`, the specialization map of
`H^q(R(alignedRemProj C m₀)_! (ℒ_{alignedRemPhase}[0]))` at `t₀ = -b` is an isomorphism for EVERY
degree `q : ℕ` and every geometric point `t` of the strict henselization at `t₀ = -b`! -/
private theorem isIso_sp_alignedRem_at_activePole
    (K : Type) [Field K] [CharP K 2] [IsAlgClosed K]
    (B : BigEtaleSite.{0}) (hA : B.Contains (Spec (.of (Polynomial K))))
    {D' K_hyp M : ℕ} (hD' : 1 ≤ D')
    (C : ClusterArrangement K (D' + 1) K_hyp M) (hMDS : C.IsMDS) (hGAP : C.IsGAP)
    (m₀ : Fin M) (b : K) (hb : C.clusterResidueAt m₀ b ≠ 0)
    (t : GeometricPoint (strictHenselization B (Spec (.of (Polynomial K))) hA
      ⟨K, Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (-b)))⟩))
    (q : ℕ) :
    let _ : Algebra (ZMod 2) (alignedRemRing C m₀) := algebraZMod2OfChar2 K _
    IsIso ((smallEtaleSpecializationStalkAb B (Spec (.of (Polynomial K))) hA
        ⟨K, Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (-b)))⟩ t).app
      ((etaleModuleUnderlyingAbelian (Spec (.of (Polynomial K))) (ZMod 3)).obj
        ((DerivedCategory.Plus.homologyFunctor
            (EtaleModules.{0, 0} (ZMod 3) (Spec (.of (Polynomial K)))) (q : ℤ)).obj
          ((derivedLowerShriek.{0, 0} (alignedRemProj C m₀)
              (alignedRemCompactification C m₀) (ZMod 3)).obj
            ((DerivedCategory.Plus.singleFunctor _ 0).obj
              (asSheafModN 3 (alignedRemPhase C m₀))))))) := by
  let _ : Algebra (ZMod 2) (alignedRemRing C m₀) := algebraZMod2OfChar2 K _
  let jc := alignedRemCompactification C m₀
  let P := jc.space
  let toBase := jc.toBase
  let s : GeometricPoint (Spec (.of (Polynomial K))) :=
    ⟨K, Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (-b)))⟩
  have hB_P : B.Contains P :=
    Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact toBase hA
  refine isIso_smallEtaleSpecializationStalkAb_derivedLowerShriek_of_isProper_at_fibre
    B (alignedRemProj C m₀) jc hB_P hA s t (asSheafModN 3 (alignedRemPhase C m₀)) q ?_
  intro x
  let p_P : GeometricPoint P := x.map (geometricFibreToSource toBase s)
  let Ω := p_P.residueField
  have hp_base_fac : p_P.hom ≫ toBase =
      (x.hom ≫ pullback.snd toBase s.hom) ≫ s.hom := by
    dsimp only [p_P, GeometricPoint.map, geometricFibreToSource]
    rw [Category.assoc, pullback.condition, Category.assoc]
  let φ_K : K →+* Ω := (Scheme.Spec.preimage (x.hom ≫ pullback.snd toBase s.hom)).unop.hom
  have hφ_K_map : Spec.map (CommRingCat.ofHom φ_K) = x.hom ≫ pullback.snd toBase s.hom := by
    simpa [φ_K] using Scheme.Spec.map_preimage (x.hom ≫ pullback.snd toBase s.hom)
  have hp_toBase : p_P.hom ≫ toBase =
      Spec.map (CommRingCat.ofHom (φ_K.comp (Polynomial.evalRingHom (-b)))) := by
    rw [hp_base_fac, ← hφ_K_map]
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    rfl
  have hcov : ∃ r : Fin (D' + 1), p_P.hom.base default ∈
      (Proj.awayι (polyGrading (Polynomial K) D') (MvPolynomial.X r)
        (X_mem_one (Polynomial K) D' r) Nat.one_pos).opensRange := by
    have htop := iSup_basicOpen_X_eq_top (Polynomial K) D'
    have hmem : p_P.hom.base default ∈
        (⨆ r : Fin (D' + 1), Proj.basicOpen (polyGrading (Polynomial K) D') (MvPolynomial.X r) :
          TopologicalSpace.Opens P) := by
      rw [htop]
      trivial
    rcases TopologicalSpace.Opens.mem_iSup.mp hmem with ⟨r, hr⟩
    refine ⟨r, ?_⟩
    rwa [Proj.opensRange_awayι]
  rcases hcov with ⟨r, hr⟩
  refine Fin.cases ?_ (fun k => ?_) r hr
  · intro h0
    refine isLocallyAcyclicAt_alignedRem_chart0 K B hA C hMDS hGAP m₀ b hb hB_P p_P φ_K hp_toBase ?_
    have heq : (projChart0 (Polynomial K) D').opensRange =
        (Proj.awayι (polyGrading (Polynomial K) D') (MvPolynomial.X 0)
          (X_mem_one (Polynomial K) D' 0) Nat.one_pos).opensRange := by
      unfold projChart0
      let e0 := Scheme.Spec.mapIso (chart0Equiv (Polynomial K) D').toCommRingCatIso.op
      ext z
      simp [Scheme.Hom.opensRange, Set.mem_range]
      constructor
      · rintro ⟨w, rfl⟩; exact ⟨_, rfl⟩
      · rintro ⟨w, rfl⟩
        exact ⟨e0.hom.base w, by
          have h1 : (e0.hom ≫ e0.inv).base w = w := by rw [e0.hom_inv_id]; rfl
          change (Proj.awayι _ _ _ _).base ((e0.hom ≫ e0.inv).base w) = _
          rw [h1]⟩
    rwa [heq]
  · intro hk
    have hmemk : p_P.hom.base default ∈ (projChartSucc (Polynomial K) k).opensRange := by
      have heq : (projChartSucc (Polynomial K) k).opensRange =
          (Proj.awayι (polyGrading (Polynomial K) D') (MvPolynomial.X k.succ)
            (X_mem_one (Polynomial K) D' k.succ) Nat.one_pos).opensRange := by
        unfold projChartSucc
        let ek := Scheme.Spec.mapIso (chartSuccEquiv (Polynomial K) k).toCommRingCatIso.op
        ext z
        simp [Scheme.Hom.opensRange, Set.mem_range]
        constructor
        · rintro ⟨w, rfl⟩; exact ⟨_, rfl⟩
        · rintro ⟨w, rfl⟩
          exact ⟨ek.hom.base w, by
            have h1 : (ek.hom ≫ ek.inv).base w = w := by rw [ek.hom_inv_id]; rfl
            change (Proj.awayι _ _ _ _).base ((ek.hom ≫ ek.inv).base w) = _
            rw [h1]⟩
      rwa [heq]
    have hrangek : Set.range p_P.hom.base ⊆ Set.range (projChartSucc (Polynomial K) k).base := by
      rintro _ ⟨q₀, rfl⟩
      rw [Subsingleton.elim q₀ default]
      exact hmemk
    let p_k_hom : Spec (.of Ω) ⟶ Spec (.of (MvPolynomial (Fin D') (Polynomial K))) :=
      IsOpenImmersion.lift (projChartSucc (Polynomial K) k) p_P.hom hrangek
    have hp_k_fac : p_k_hom ≫ projChartSucc (Polynomial K) k = p_P.hom :=
      IsOpenImmersion.lift_fac _ _ _
    let ρ_k : MvPolynomial (Fin D') (Polynomial K) →+* Ω := (Scheme.Spec.preimage p_k_hom).unop.hom
    have hρ_k_map : Spec.map (CommRingCat.ofHom ρ_k) = p_k_hom := by
      simpa [ρ_k] using Scheme.Spec.map_preimage p_k_hom
    by_cases hzk : ρ_k (MvPolynomial.X k) = 0
    · exact isLocallyAcyclicAt_alignedRem_chartSucc_inf K B hA hD' C hMDS m₀ b hB_P p_P φ_K
        hp_toBase k p_k_hom hp_k_fac hzk
    · refine isLocallyAcyclicAt_alignedRem_chart0 K B hA C hMDS hGAP m₀ b hb hB_P p_P φ_K
        hp_toBase ?_
      let ρ_ov : Localization.Away (MvPolynomial.X k : MvPolynomial (Fin D') (Polynomial K)) →+* Ω :=
        IsLocalization.Away.lift (MvPolynomial.X k) (g := ρ_k) (isUnit_iff_ne_zero.mpr hzk)
      have hpb_ov := isPullback_projChart0_projChartSucc (Polynomial K) k
      have hfac_ov : Spec.map (CommRingCat.ofHom ρ_ov) ≫
          Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin D') (Polynomial K))
            (Localization.Away (MvPolynomial.X k : MvPolynomial (Fin D') (Polynomial K))))) =
          p_k_hom := by
        rw [← hρ_k_map, ← Spec.map_comp]
        congr 1
        refine CommRingCat.hom_ext (RingHom.ext fun p =>
          IsLocalization.Away.lift_eq (MvPolynomial.X k) (isUnit_iff_ne_zero.mpr hzk) p)
      have hmem : p_P.hom.base default =
          (projChart0 (Polynomial K) D').base
            ((Spec.map (CommRingCat.ofHom ρ_ov) ≫
              Spec.map (CommRingCat.ofHom (overlapTransitionHom (Polynomial K) k))).base default) := by
        have hcomp : Spec.map (CommRingCat.ofHom ρ_ov) ≫
            Spec.map (CommRingCat.ofHom (overlapTransitionHom (Polynomial K) k)) ≫
            projChart0 (Polynomial K) D' = p_P.hom := by
          rw [hpb_ov.w, ← Category.assoc, hfac_ov, hp_k_fac]
        rw [← hcomp]
        rfl
      exact ⟨_, hmem.symm⟩

end ActivePoleSpecialization

/-! ## §5. Simultaneous Induction: Theorems B1 & B2 -/

section SimultaneousInduction

open New.Cohomology Stacks.AlgebraicGeometry.ProjPolyChart
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Multiplication by `3` annihilates the identity on any `EtaleModules (ZMod 3) X`. -/
private lemma three_nsmul_id_etaleModules {X : Scheme.{0}}
    (Q : EtaleModules.{0, 0} (ZMod 3) X) :
    (3 : ℕ) • 𝟙 Q = 0 := by
  have h3 : (3 : ZMod 3) = 0 := by decide
  refine Sheaf.hom_ext (NatTrans.ext (funext fun V => ?_))
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  change (3 : ℕ) • x = 0
  rw [← Nat.cast_smul_eq_nsmul (ZMod 3), show ((3 : ℕ) : ZMod 3) = 0 from h3, zero_smul]

/-- Over an algebraically closed field `Ω`, vanishing of `H^q_c(X, K)` implies vanishing of
`H^q(Rf_! K)` as a sheaf on `Spec Ω`. -/
private lemma isZero_homology_derivedLowerShriek_of_compactlySupported
    (Ω : Type) [Field Ω] [IsAlgClosed Ω]
    {X : Scheme.{0}} (f : X ⟶ Spec (.of Ω))
    [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
    (j : CompactificationOf (Over.mk f))
    (K : DerivedCategory.Plus (EtaleModules.{0, 0} (ZMod 3) X)) (q : ℤ)
    (hc : IsZero ((compactlySupportedCohomologyGroup.{0, 0} Ω f j (ZMod 3) q).obj K)) :
    IsZero ((DerivedCategory.Plus.homologyFunctor _ q).obj
      ((derivedLowerShriek.{0, 0} f j (ZMod 3)).obj K)) := by
  have : HasLimitsOfSize.{0, 0} (ModuleCat.{1} (ZMod 3)) := ModuleCat.hasLimitsOfSize.{0, 0, 1}
  have : HasSheafify (Spec (.of Ω)).smallEtaleTopology (ModuleCat.{1} (ZMod 3)) :=
    hasSheafifyEtale.{0, 0} (Spec (.of Ω)) (ZMod 3)
  have := isEquivalence_globalSections_of_isSepClosed Ω (ModuleCat.{1} (ZMod 3))
  let Γ := etaleModuleGlobalSections.{0, 0} (ZMod 3) (Spec (.of Ω))
  let L := (derivedLowerShriek.{0, 0} f j (ZMod 3)).obj K
  have h1 : IsZero (Γ.obj ((DerivedCategory.Plus.homologyFunctor _ q).obj L)) :=
    hc.of_iso ((Stacks.DerivedFunctor.exactRightDerivedPlusHomologyIso Γ q).app L).symm
  rw [IsZero.iff_id_eq_zero]
  exact Γ.map_injective (by rw [Γ.map_id, Functor.map_zero]; exact h1.eq_of_src _ _)

/-- **Base change for `H^q(Rf_! (Q[0]))`** along any pullback square (Tag 0F7L + Tag 0F7I). -/
private lemma nonempty_homology_derivedLowerShriek_baseChange_iso
    {X Y X' Y' : Scheme.{0}} {f : X ⟶ Y} {g : Y' ⟶ Y} {g' : X' ⟶ X} {f' : X' ⟶ Y'}
    (sq : IsPullback g' f' f g) (jf : CompactificationOf (Over.mk f))
    [CompactSpace Y'] [QuasiSeparatedSpace Y'] [IsSeparated f'] [LocallyOfFiniteType f']
    [QuasiCompact f'] (jf' : CompactificationOf (Over.mk f'))
    (Q : EtaleModules.{0, 0} (ZMod 3) X) (q : ℤ) :
    Nonempty ((DerivedCategory.Plus.homologyFunctor _ q).obj
        ((derivedLowerShriek.{0, 0} f' jf' (ZMod 3)).obj
          ((DerivedCategory.Plus.singleFunctor _ 0).obj
            ((etaleModuleInverseImage.{0, 0} (ZMod 3) g').obj Q))) ≅
      (etaleModuleInverseImage.{0, 0} (ZMod 3) g).obj
        ((DerivedCategory.Plus.homologyFunctor _ q).obj
          ((derivedLowerShriek.{0, 0} f jf (ZMod 3)).obj
            ((DerivedCategory.Plus.singleFunctor _ 0).obj Q)))) := by
  obtain ⟨e⟩ := nonempty_lowerShriekHomology_inverseImage_iso (ZMod 3) sq jf jf' Q 3 (by decide)
    (three_nsmul_id_etaleModules Q) q
  let e1 : (DerivedCategory.Plus.singleFunctor _ 0).obj
        ((etaleModuleInverseImage.{0, 0} (ZMod 3) g').obj Q) ≅
      DerivedCategory.Plus.Q.obj ((singlePlus _).obj
        ((etaleModuleInverseImage.{0, 0} (ZMod 3) g').obj Q)) :=
    ((StacksDraft.DerivedSectionsComparison.singlePlusQIso _).app _).symm
  let e2 : DerivedCategory.Plus.Q.obj ((singlePlus _).obj Q) ≅
      (DerivedCategory.Plus.singleFunctor _ 0).obj Q :=
    (StacksDraft.DerivedSectionsComparison.singlePlusQIso _).app Q
  exact ⟨(DerivedCategory.Plus.homologyFunctor _ q).mapIso
      ((derivedLowerShriek.{0, 0} f' jf' (ZMod 3)).mapIso e1) ≪≫ e ≪≫
    (etaleModuleInverseImage.{0, 0} (ZMod 3) g).mapIso
      ((DerivedCategory.Plus.homologyFunctor _ q).mapIso
        ((derivedLowerShriek.{0, 0} f jf (ZMod 3)).mapIso e2))⟩

/-- **Geometric-fibre vanishing criterion for `u⁻¹ H^q(Rf_! (Q[0]))`**: if `H^q_c` vanishes on the
geometric fibre over every point `y : V` (pulled back along `u : V ⟶ Y`), then
`u⁻¹ H^q(Rf_! (Q[0])) = 0`. -/
private lemma isZero_inverseImage_homology_derivedLowerShriek_of_geometricFibres
    {X Y V : Scheme.{0}} (f : X ⟶ Y) (jf : CompactificationOf (Over.mk f)) (u : V ⟶ Y)
    (Q : EtaleModules.{0, 0} (ZMod 3) X) (q : ℤ)
    (h : ∀ y : V,
      let p := GeometricPoint.ofPoint V y
      let Ω := p.residueField
      let s : Spec (.of Ω) ⟶ Y := p.hom ≫ u
      ∃ (X' : Scheme.{0}) (g' : X' ⟶ X) (f' : X' ⟶ Spec (.of Ω))
        (_ : LocallyOfFiniteType f') (_ : QuasiCompact f') (_ : IsSeparated f')
        (_ : IsPullback g' f' f s) (jf' : CompactificationOf (Over.mk f')),
        IsZero ((compactlySupportedCohomologyGroup.{0, 0} Ω f' jf' (ZMod 3) q).obj
          ((DerivedCategory.Plus.singleFunctor _ 0).obj
            ((etaleModuleInverseImage.{0, 0} (ZMod 3) g').obj Q)))) :
    IsZero ((etaleModuleInverseImage.{0, 0} (ZMod 3) u).obj
      ((DerivedCategory.Plus.homologyFunctor _ q).obj
        ((derivedLowerShriek.{0, 0} f jf (ZMod 3)).obj
          ((DerivedCategory.Plus.singleFunctor _ 0).obj Q)))) := by
  refine isZero_of_forall_isZero_etaleModuleInverseImage (ZMod 3)
    (fun y : V => (GeometricPoint.ofPoint V y).hom) (iUnion_range_geometricPoint_ofPoint V) _
    fun y => ?_
  let p := GeometricPoint.ofPoint V y
  let Ω := p.residueField
  let s : Spec (.of Ω) ⟶ Y := p.hom ≫ u
  obtain ⟨X', g', f', hLFT, hQC, hSep, sq, jf', hZero⟩ := h y
  have : LocallyOfFiniteType f' := hLFT
  have : QuasiCompact f' := hQC
  have : IsSeparated f' := hSep
  have hShZero := isZero_homology_derivedLowerShriek_of_compactlySupported Ω f' jf' _ q hZero
  obtain ⟨eBC⟩ := nonempty_homology_derivedLowerShriek_baseChange_iso sq jf jf' Q q
  let eComp := (etaleModuleInverseImageCompIso.{0, 0} (ZMod 3) p.hom u).app
    ((DerivedCategory.Plus.homologyFunctor _ q).obj
      ((derivedLowerShriek.{0, 0} f jf (ZMod 3)).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj Q)))
  exact hShZero.of_iso (eBC ≪≫ eComp).symm

/-- Compactification of an open affine curve `Spec (Localization.Away P) ⟶ Spec K` inside
`ℙ¹_K = Proj K[T₀, T₁]`. -/
private def openAffineLineCompactification (K : Type) [Field K] (P : Polynomial K) :
    CompactificationOf (Over.mk
      (Spec.map (CommRingCat.ofHom (algebraMap K (Localization.Away P))))) :=
  let e1 := mvPolyFin1EquivPoly K
  let imm : Spec (.of (Localization.Away P)) ⟶ Proj (polyGrading K 1) :=
    Spec.map (CommRingCat.ofHom (algebraMap (Polynomial K) (Localization.Away P))) ≫
      Spec.map e1.toRingEquiv.toCommRingCatIso.hom ≫
      projChart0 K 1
  have hfac : imm ≫ projToSpecCoeff K 1 =
      Spec.map (CommRingCat.ofHom (algebraMap K (Localization.Away P))) := by
    dsimp only [imm]
    rw [Category.assoc, Category.assoc, projChart0_comp_toBase, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun c => ?_)
    change algebraMap (Polynomial K) (Localization.Away P) (e1 (MvPolynomial.C c)) =
      algebraMap K (Localization.Away P) c
    have hc : e1 (MvPolynomial.C c) = Polynomial.C c := by
      simpa [MvPolynomial.algebraMap_eq] using e1.commutes c
    rw [hc, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply K (Polynomial K)]
  have hOpen : IsOpenImmersion imm := by
    dsimp only [imm]
    have : IsOpenImmersion (Spec.map (CommRingCat.ofHom
        (algebraMap (Polynomial K) (Localization.Away P)))) :=
      AlgebraicGeometry.IsOpenImmersion.of_isLocalization P
    have : IsIso (Spec.map e1.toRingEquiv.toCommRingCatIso.hom) :=
      Functor.map_isIso Scheme.Spec e1.toRingEquiv.toCommRingCatIso.hom.op
    have : IsOpenImmersion (Spec.map e1.toRingEquiv.toCommRingCatIso.hom) :=
      IsOpenImmersion.of_isIso _
    infer_instance
  ⟨StructuredArrow.mk (Y := Over.mk (projToSpecCoeff K 1)) (Over.homMk imm hfac),
    ⟨hOpen, Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff K 1⟩⟩

/-- Compactification of `Spec K[X] ⟶ Spec K` inside `ℙ¹_K = Proj K[T₀, T₁]`. -/
private def affineLineCompactification (K : Type) [Field K] :
    CompactificationOf (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K))))) :=
  let e1 := mvPolyFin1EquivPoly K
  let imm : Spec (.of (Polynomial K)) ⟶ Proj (polyGrading K 1) :=
    Spec.map e1.toRingEquiv.toCommRingCatIso.hom ≫ projChart0 K 1
  have hfac : imm ≫ projToSpecCoeff K 1 =
      Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K))) := by
    dsimp only [imm]
    rw [Category.assoc, projChart0_comp_toBase, ← Spec.map_comp]
    congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun c => ?_)
    change e1 (MvPolynomial.C c) = algebraMap K (Polynomial K) c
    simpa [MvPolynomial.algebraMap_eq] using e1.commutes c
  have hOpen : IsOpenImmersion imm := by
    dsimp only [imm]
    have : IsIso (Spec.map e1.toRingEquiv.toCommRingCatIso.hom) :=
      Functor.map_isIso Scheme.Spec e1.toRingEquiv.toCommRingCatIso.hom.op
    have : IsOpenImmersion (Spec.map e1.toRingEquiv.toCommRingCatIso.hom) :=
      IsOpenImmersion.of_isIso _
    infer_instance
  ⟨StructuredArrow.mk (Y := Over.mk (projToSpecCoeff K 1)) (Over.homMk imm hfac),
    ⟨hOpen, Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff K 1⟩⟩

private lemma topologicalKrullDim_spec_awayPoly_le_one (K : Type) [Field K] (P : Polynomial K) :
    topologicalKrullDim (Spec (.of (Localization.Away P))) ≤ ((1 : ℕ) : WithBot ℕ∞) := by
  let ι : Spec (.of (Localization.Away P)) ⟶ Spec (.of (Polynomial K)) :=
    Spec.map (CommRingCat.ofHom (algebraMap (Polynomial K) (Localization.Away P)))
  have : IsOpenImmersion ι := AlgebraicGeometry.IsOpenImmersion.of_isLocalization P
  have hdim_aff : topologicalKrullDim (Spec (.of (Polynomial K))) ≤ ((1 : ℕ) : WithBot ℕ∞) := by
    have hK : ringKrullDim (Polynomial K) = 1 := by
      rw [Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]; norm_num
    rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim] at hK
    exact hK.le
  exact ι.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans hdim_aff

private lemma topologicalKrullDim_spec_poly_le_one (K : Type) [Field K] :
    topologicalKrullDim (Spec (.of (Polynomial K))) ≤ ((1 : ℕ) : WithBot ℕ∞) := by
  have hK : ringKrullDim (Polynomial K) = 1 := by
    rw [Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]; norm_num
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim] at hK
  exact hK.le

/-- **Universal geometric-fibre ring isomorphism** for first-coordinate projection
`Localization.Away P → Localization.Away (Q * P(X 0))` along ANY ring homomorphism
`ρ : Localization.Away P →+* Ω` into a field `Ω` (covering BOTH closed AND generic points,
for BOTH `P = 1` in B2 AND `P = C.clusterBasePoly m₀` in B1!). -/
private def firstCoordGeomFibreHom {K Ω : Type} [Field K] [Field Ω] {D' : ℕ}
    (P : Polynomial K) (Q : MvPolynomial (Fin (D' + 1)) K)
    (ρ : Localization.Away P →+* Ω) :
    let φ : K →+* Ω := ρ.comp (algebraMap K (Localization.Away P))
    let t_Ω : Ω := ρ (algebraMap (Polynomial K) (Localization.Away P) Polynomial.X)
    let G_Ω : MvPolynomial (Fin D') Ω := substFirstCoord t_Ω (MvPolynomial.map φ Q)
    Localization.Away (Q * Polynomial.aeval (MvPolynomial.X 0) P) →+* Localization.Away G_Ω :=
  let φ : K →+* Ω := ρ.comp (algebraMap K (Localization.Away P))
  let t_Ω : Ω := ρ (algebraMap (Polynomial K) (Localization.Away P) Polynomial.X)
  let G_Ω : MvPolynomial (Fin D') Ω := substFirstCoord t_Ω (MvPolynomial.map φ Q)
  let baseHom : MvPolynomial (Fin (D' + 1)) K →+* MvPolynomial (Fin D') Ω :=
    (substFirstCoord t_Ω).toRingHom.comp (MvPolynomial.map φ)
  have hP_eval : baseHom (Polynomial.aeval (MvPolynomial.X 0) P) =
      MvPolynomial.C (ρ (algebraMap (Polynomial K) (Localization.Away P) P)) := by
    have hEq : baseHom.comp (Polynomial.aeval (MvPolynomial.X (0 : Fin (D' + 1)))).toRingHom =
        MvPolynomial.C.comp (ρ.comp (algebraMap (Polynomial K) (Localization.Away P))) := by
      refine Polynomial.ringHom_ext (fun c => ?_) ?_
      · change substFirstCoord t_Ω (MvPolynomial.map φ
            (Polynomial.aeval (MvPolynomial.X (0 : Fin (D' + 1))) (Polynomial.C c))) =
          MvPolynomial.C (ρ (algebraMap (Polynomial K) (Localization.Away P) (Polynomial.C c)))
        rw [Polynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.map_C, substFirstCoord_C,
          ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply K (Polynomial K)]
        rfl
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Polynomial.aeval_X, baseHom, MvPolynomial.map_X, substFirstCoord_X_zero, t_Ω]
    exact RingHom.congr_fun hEq P
  IsLocalization.Away.lift (Q * Polynomial.aeval (MvPolynomial.X 0) P)
    (g := (algebraMap (MvPolynomial (Fin D') Ω) (Localization.Away G_Ω)).comp baseHom)
    (by
      change IsUnit (algebraMap (MvPolynomial (Fin D') Ω) (Localization.Away G_Ω)
        (baseHom (Q * Polynomial.aeval (MvPolynomial.X 0) P)))
      rw [map_mul, hP_eval, map_mul]
      refine IsUnit.mul (IsLocalization.Away.algebraMap_isUnit G_Ω) ?_
      have huP : IsUnit (ρ (algebraMap (Polynomial K) (Localization.Away P) P)) :=
        (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away P) P).map ρ
      exact huP.map ((algebraMap (MvPolynomial (Fin D') Ω) (Localization.Away G_Ω)).comp MvPolynomial.C))

private lemma firstCoordGeomFibreHom_algebraMap {K Ω : Type} [Field K] [Field Ω] {D' : ℕ}
    (P : Polynomial K) (Q : MvPolynomial (Fin (D' + 1)) K)
    (ρ : Localization.Away P →+* Ω) (r : MvPolynomial (Fin (D' + 1)) K) :
    firstCoordGeomFibreHom P Q ρ
        (algebraMap (MvPolynomial (Fin (D' + 1)) K)
          (Localization.Away (Q * Polynomial.aeval (MvPolynomial.X 0) P)) r) =
      algebraMap (MvPolynomial (Fin D') Ω) _
        (substFirstCoord (ρ (algebraMap (Polynomial K) (Localization.Away P) Polynomial.X))
          (MvPolynomial.map (ρ.comp (algebraMap K (Localization.Away P))) r)) := by
  unfold firstCoordGeomFibreHom
  exact IsLocalization.Away.lift_eq (Q * Polynomial.aeval (MvPolynomial.X 0) P) _ r

private lemma firstCoordGeomFibreHom_comp_proj {K Ω : Type} [Field K] [Field Ω] {D' : ℕ}
    (P : Polynomial K) (Q : MvPolynomial (Fin (D' + 1)) K)
    (ρ : Localization.Away P →+* Ω) (b : Localization.Away P) :
    firstCoordGeomFibreHom P Q ρ (firstCoordProjAlgHom P Q b) =
      algebraMap Ω _ (ρ b) := by
  have hEq : (firstCoordGeomFibreHom P Q ρ).comp (firstCoordProjAlgHom P Q).toRingHom =
      (algebraMap Ω _).comp ρ := by
    refine IsLocalization.ringHom_ext (Submonoid.powers P) ?_
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · change firstCoordGeomFibreHom P Q ρ
          (firstCoordProjAlgHom P Q (algebraMap (Polynomial K) (Localization.Away P) (Polynomial.C c))) =
        algebraMap Ω _ (ρ (algebraMap (Polynomial K) (Localization.Away P) (Polynomial.C c)))
      rw [firstCoordProjAlgHom_algebraMap, Polynomial.aeval_C, MvPolynomial.algebraMap_eq,
        firstCoordGeomFibreHom_algebraMap, MvPolynomial.map_C, substFirstCoord_C,
        ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply Ω (MvPolynomial (Fin D') Ω),
        RingHom.comp_apply, IsScalarTower.algebraMap_apply K (Polynomial K)]
      rfl
    · change firstCoordGeomFibreHom P Q ρ
          (firstCoordProjAlgHom P Q (algebraMap (Polynomial K) (Localization.Away P) Polynomial.X)) =
        algebraMap Ω _ (ρ (algebraMap (Polynomial K) (Localization.Away P) Polynomial.X))
      rw [firstCoordProjAlgHom_algebraMap, Polynomial.aeval_X, firstCoordGeomFibreHom_algebraMap,
        MvPolynomial.map_X, substFirstCoord_X_zero, ← MvPolynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply Ω (MvPolynomial (Fin D') Ω)]
  exact RingHom.congr_fun hEq b

/-- **Scheme pullback square for ANY geometric fibre** (closed or generic) of
`firstCoordProjAlgHom P Q`. -/
private lemma isPullback_firstCoordGeomFibre {K Ω : Type} [Field K] [Field Ω] {D' : ℕ}
    (P : Polynomial K) (Q : MvPolynomial (Fin (D' + 1)) K)
    (ρ : Localization.Away P →+* Ω) :
    let φ : K →+* Ω := ρ.comp (algebraMap K (Localization.Away P))
    let t_Ω : Ω := ρ (algebraMap (Polynomial K) (Localization.Away P) Polynomial.X)
    let G_Ω : MvPolynomial (Fin D') Ω := substFirstCoord t_Ω (MvPolynomial.map φ Q)
    IsPullback
      (Spec.map (CommRingCat.ofHom (firstCoordGeomFibreHom P Q ρ)))
      (Spec.map (CommRingCat.ofHom (algebraMap Ω (Localization.Away G_Ω))))
      (Spec.map (CommRingCat.ofHom (firstCoordProjAlgHom P Q).toRingHom))
      (Spec.map (CommRingCat.ofHom ρ)) := by
  intro φ t_Ω G_Ω
  let B := Localization.Away P
  let A := Localization.Away (Q * Polynomial.aeval (MvPolynomial.X 0) P)
  let F := Localization.Away G_Ω
  have hw : CommRingCat.ofHom (firstCoordProjAlgHom P Q).toRingHom ≫
        CommRingCat.ofHom (firstCoordGeomFibreHom P Q ρ) =
      CommRingCat.ofHom ρ ≫ CommRingCat.ofHom (algebraMap Ω F) :=
    CommRingCat.hom_ext (RingHom.ext fun b => firstCoordGeomFibreHom_comp_proj P Q ρ b)
  let gCocone (s : PushoutCocone (CommRingCat.ofHom (firstCoordProjAlgHom P Q).toRingHom)
      (CommRingCat.ofHom ρ)) : MvPolynomial (Fin D') Ω →+* s.pt :=
    MvPolynomial.eval₂Hom s.inr.hom
      (fun r => s.inl.hom (algebraMap (MvPolynomial (Fin (D' + 1)) K) A (MvPolynomial.X r.succ)))
  have hgCocone_subst (s : PushoutCocone (CommRingCat.ofHom (firstCoordProjAlgHom P Q).toRingHom)
      (CommRingCat.ofHom ρ)) :
      (gCocone s).comp ((substFirstCoord t_Ω).toRingHom.comp (MvPolynomial.map φ)) =
        s.inl.hom.comp (algebraMap (MvPolynomial (Fin (D' + 1)) K) A) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · change MvPolynomial.eval₂ s.inr.hom _ (substFirstCoord t_Ω (MvPolynomial.map φ (MvPolynomial.C c))) = _
      rw [MvPolynomial.map_C, substFirstCoord_C, MvPolynomial.eval₂_C]
      have hcomm := (congrArg (fun ψ => ψ.hom (algebraMap K B c)) s.condition).symm
      refine hcomm.trans ?_
      change s.inl.hom (firstCoordProjAlgHom P Q (algebraMap K B c)) = _
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply K (MvPolynomial (Fin (D' + 1)) K) A,
        MvPolynomial.algebraMap_eq]
      rfl
    · refine Fin.cases ?_ (fun r => ?_) i
      · change MvPolynomial.eval₂ s.inr.hom _ (substFirstCoord t_Ω (MvPolynomial.map φ (MvPolynomial.X 0))) = _
        rw [MvPolynomial.map_X, substFirstCoord_X_zero, MvPolynomial.eval₂_C]
        have hcomm := (congrArg (fun ψ => ψ.hom (algebraMap (Polynomial K) B Polynomial.X)) s.condition).symm
        refine hcomm.trans ?_
        change s.inl.hom (firstCoordProjAlgHom P Q (algebraMap (Polynomial K) B Polynomial.X)) = _
        rw [firstCoordProjAlgHom_algebraMap, Polynomial.aeval_X]
        rfl
      · change MvPolynomial.eval₂ s.inr.hom _
            (substFirstCoord t_Ω (MvPolynomial.map φ (MvPolynomial.X r.succ))) = _
        rw [MvPolynomial.map_X, substFirstCoord_X_succ, MvPolynomial.eval₂_X]
        rfl
  have hs_unit (s : PushoutCocone (CommRingCat.ofHom (firstCoordProjAlgHom P Q).toRingHom)
      (CommRingCat.ofHom ρ)) : IsUnit (gCocone s G_Ω) := by
    have hq := RingHom.congr_fun (hgCocone_subst s) Q
    change gCocone s G_Ω = s.inl.hom (algebraMap (MvPolynomial (Fin (D' + 1)) K) A Q) at hq
    rw [hq]
    have hQA : IsUnit (algebraMap (MvPolynomial (Fin (D' + 1)) K) A Q) :=
      isUnit_of_dvd_unit (map_dvd _ (dvd_mul_right Q _))
        (IsLocalization.Away.algebraMap_isUnit (Q * Polynomial.aeval (MvPolynomial.X 0) P))
    exact hQA.map s.inl.hom
  have hP : IsPushout
      (CommRingCat.ofHom (firstCoordProjAlgHom P Q).toRingHom)
      (CommRingCat.ofHom ρ)
      (CommRingCat.ofHom (firstCoordGeomFibreHom P Q ρ))
      (CommRingCat.ofHom (algebraMap Ω F)) := by
    refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk hw
      (fun s => CommRingCat.ofHom (IsLocalization.Away.lift G_Ω (g := gCocone s) (hs_unit s)))
      (fun s => by
        refine CommRingCat.hom_ext (IsLocalization.ringHom_ext
          (Submonoid.powers (Q * Polynomial.aeval (MvPolynomial.X 0) P)) ?_)
        refine RingHom.ext fun p => ?_
        change IsLocalization.Away.lift G_Ω (hs_unit s)
            (firstCoordGeomFibreHom P Q ρ (algebraMap (MvPolynomial (Fin (D' + 1)) K) A p)) = _
        rw [firstCoordGeomFibreHom_algebraMap, IsLocalization.Away.lift_eq]
        exact RingHom.congr_fun (hgCocone_subst s) p)
      (fun s => by
        refine CommRingCat.hom_ext (RingHom.ext fun ω => ?_)
        change IsLocalization.Away.lift G_Ω (hs_unit s) (algebraMap Ω F ω) = s.inr.hom ω
        rw [IsScalarTower.algebraMap_apply Ω (MvPolynomial (Fin D') Ω) F, MvPolynomial.algebraMap_eq,
          IsLocalization.Away.lift_eq]
        exact MvPolynomial.eval₂_C _ _ ω)
      (fun s m hm1 hm2 => by
        refine CommRingCat.hom_ext (IsLocalization.ringHom_ext (Submonoid.powers G_Ω) ?_)
        refine MvPolynomial.ringHom_ext (fun ω => ?_) (fun r => ?_)
        · change m.hom (algebraMap (MvPolynomial (Fin D') Ω) F (MvPolynomial.C ω)) =
            IsLocalization.Away.lift G_Ω (hs_unit s)
              (algebraMap (MvPolynomial (Fin D') Ω) F (MvPolynomial.C ω))
          rw [IsLocalization.Away.lift_eq, show gCocone s (MvPolynomial.C ω) = s.inr.hom ω from
              MvPolynomial.eval₂_C _ _ ω, ← MvPolynomial.algebraMap_eq,
            ← IsScalarTower.algebraMap_apply Ω (MvPolynomial (Fin D') Ω) F]
          exact congrArg (fun ψ => ψ.hom ω) hm2
        · change m.hom (algebraMap (MvPolynomial (Fin D') Ω) F (MvPolynomial.X r)) =
            IsLocalization.Away.lift G_Ω (hs_unit s)
              (algebraMap (MvPolynomial (Fin D') Ω) F (MvPolynomial.X r))
          rw [IsLocalization.Away.lift_eq, show gCocone s (MvPolynomial.X r) =
              s.inl.hom (algebraMap (MvPolynomial (Fin (D' + 1)) K) A (MvPolynomial.X r.succ)) from
              MvPolynomial.eval₂_X _ _ r]
          have hxr : firstCoordGeomFibreHom P Q ρ
                (algebraMap (MvPolynomial (Fin (D' + 1)) K) A (MvPolynomial.X r.succ)) =
              algebraMap (MvPolynomial (Fin D') Ω) F (MvPolynomial.X r) := by
            rw [firstCoordGeomFibreHom_algebraMap, MvPolynomial.map_X, substFirstCoord_X_succ]
          rw [← hxr]
          exact congrArg (fun ψ => ψ.hom (algebraMap (MvPolynomial (Fin (D' + 1)) K) A
            (MvPolynomial.X r.succ))) hm1))
  exact isPullback_SpecMap_of_isPushout _ _ _ _ hP

open Classical in
/-- **Universal finite bad set for `IsGAP` on first-coordinate fibres** of an MDS arrangement:
if `C₁ : ClusterArrangement K (D' + 1) K_hyp M` is MDS, there exists a finite set `S_bad : Finset K`
such that for ANY field hom `φ : K →+* Ω` and ANY `t_Ω : Ω` with `t_Ω ∉ S_bad.image φ`, at most
`D'` distinct clusters of `C₁.baseChange φ` can vanish simultaneously at `(t_Ω, y)` for any
`y : Fin D' → Ω`. -/
private lemma exists_finset_isGAP_firstCoordFibre {K : Type} [Field K] {D' K_hyp M : ℕ}
    (C₁ : ClusterArrangement K (D' + 1) K_hyp M) (hMDS : C₁.IsMDS) :
    ∃ S_bad : Finset K, ∀ (Ω : Type) [Field Ω] (φ : K →+* Ω) (t_Ω : Ω),
      t_Ω ∉ S_bad.image φ →
      ∀ y : Fin D' → Ω,
        ((Finset.univ.filter fun j : Fin K_hyp =>
          MvPolynomial.eval (Fin.cons t_Ω y) ((C₁.baseChange φ).linearPoly j) = 0).image
            C₁.cluster).card ≤ D' := by
  classical
  let goodSubsets : Finset (Finset (Fin K_hyp)) :=
    Finset.univ.powerset.filter fun T => T.card = D' + 1 ∧ Set.InjOn C₁.cluster (T : Set (Fin K_hyp))
  have hlin_T : ∀ T ∈ goodSubsets, LinearIndependent K (fun j : T => C₁.lin j.1) := by
    intro T hT
    obtain ⟨hcard, hinj⟩ := (Finset.mem_filter.mp hT).2
    let M_T : Finset (Fin M) := T.image C₁.cluster
    have hMT_card : M_T.card = D' + 1 := by
      rw [Finset.card_image_of_injOn hinj, hcard]
    let eT : T ≃ M_T :=
      { toFun := fun j => ⟨C₁.cluster j.1, Finset.mem_image_of_mem C₁.cluster j.2⟩
        invFun := fun m =>
          ⟨(Finset.mem_image.mp m.2).choose, (Finset.mem_image.mp m.2).choose_spec.1⟩
        left_inv := fun j => Subtype.ext (hinj
          (Finset.mem_image.mp (Finset.mem_image_of_mem C₁.cluster j.2)).choose_spec.1 j.2
          (Finset.mem_image.mp (Finset.mem_image_of_mem C₁.cluster j.2)).choose_spec.2)
        right_inv := fun m => Subtype.ext (Finset.mem_image.mp m.2).choose_spec.2 }
    have hMDS_T := hMDS M_T hMT_card.le
    rw [← linearIndependent_equiv eT] at hMDS_T
    convert hMDS_T using 1
    ext j i
    exact congrFun (C₁.lin_eq_normal j.1) i
  have hsol_ex : ∀ T : goodSubsets, ∃ x : Fin (D' + 1) → K,
      ∀ j : T.1, ∑ i : Fin (D' + 1), C₁.lin j.1 i * x i = -C₁.const j.1 := fun T =>
    exists_dot_eq_of_linearIndependent (fun j : T.1 => C₁.lin j.1) (hlin_T T.1 T.2)
      (fun j : T.1 => -C₁.const j.1)
  let S_bad : Finset K := goodSubsets.attach.image fun T => (hsol_ex T).choose 0
  refine ⟨S_bad, fun Ω _ φ t_Ω ht_not y => ?_⟩
  by_contra hgt
  push Not at hgt
  let Z : Finset (Fin K_hyp) := Finset.univ.filter fun j =>
    MvPolynomial.eval (Fin.cons t_Ω y) ((C₁.baseChange φ).linearPoly j) = 0
  obtain ⟨M', hM'_sub, hM'_card⟩ := Finset.exists_subset_card_eq hgt
  have hpick : ∀ m : M', ∃ j ∈ Z, C₁.cluster j = m.1 := fun m => Finset.mem_image.mp (hM'_sub m.2)
  let f : M' → Fin K_hyp := fun m => (hpick m).choose
  have hf_mem : ∀ m : M', f m ∈ Z := fun m => (hpick m).choose_spec.1
  have hf_cl : ∀ m : M', C₁.cluster (f m) = m.1 := fun m => (hpick m).choose_spec.2
  have hf_inj : Function.Injective f := fun m₁ m₂ h =>
    Subtype.ext ((hf_cl m₁).symm.trans ((congrArg C₁.cluster h).trans (hf_cl m₂)))
  let T : Finset (Fin K_hyp) := Finset.univ.image f
  have hT_card : T.card = D' + 1 := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_coe, hM'_card]
  have hT_inj : Set.InjOn C₁.cluster (T : Set (Fin K_hyp)) := by
    intro j₁ hj₁ j₂ hj₂ hcl
    rcases Finset.mem_image.mp hj₁ with ⟨m₁, _, rfl⟩
    rcases Finset.mem_image.mp hj₂ with ⟨m₂, _, rfl⟩
    rw [hf_cl m₁, hf_cl m₂] at hcl
    exact congrArg f (Subtype.ext hcl)
  have hT_good : T ∈ goodSubsets :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ T), hT_card, hT_inj⟩
  let x_T : Fin (D' + 1) → K := (hsol_ex ⟨T, hT_good⟩).choose
  have hx_T : ∀ j : T, ∑ i : Fin (D' + 1), C₁.lin j.1 i * x_T i = -C₁.const j.1 :=
    (hsol_ex ⟨T, hT_good⟩).choose_spec
  -- Over `Ω`, both `Fin.cons t_Ω y` and `φ ∘ x_T` solve the invertible `(D'+1)×(D'+1)` system `T`.
  have hlin_Ω : LinearIndependent Ω (fun j : T => (C₁.baseChange φ).lin j.1) := by
    have hMDS_Ω := C₁.baseChange_isMDS φ hMDS M' hM'_card.le
    let eTM : T ≃ M' :=
      { toFun := fun j => ⟨C₁.cluster j.1, by
          rcases Finset.mem_image.mp j.2 with ⟨m, _, hm⟩
          rw [← hm, hf_cl m]; exact m.2⟩
        invFun := fun m => ⟨f m, Finset.mem_image_of_mem f (Finset.mem_univ m)⟩
        left_inv := fun j => by
          rcases Finset.mem_image.mp j.2 with ⟨m, _, hm⟩
          apply Subtype.ext
          have hcl : C₁.cluster j.1 = m.1 := by rw [← hm, hf_cl m]
          have hm_eq : (⟨C₁.cluster j.1, by rw [← hm, hf_cl m]; exact m.2⟩ : M') = m :=
            Subtype.ext hcl
          simpa [hm_eq] using hm
        right_inv := fun m => Subtype.ext (hf_cl m) }
    rw [← linearIndependent_equiv eTM] at hMDS_Ω
    convert hMDS_Ω using 1
    ext j i
    exact congrFun ((C₁.baseChange φ).lin_eq_normal j.1) i
  have hspan : Submodule.span Ω (Set.range (fun j : T => (C₁.baseChange φ).lin j.1)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hlin_Ω, Fintype.card_coe, hT_card, Module.finrank_fin_fun]
  let δ : Fin (D' + 1) → Ω := fun i => Fin.cons (α := fun _ => Ω) t_Ω y i - φ (x_T i)
  let f_δ : (Fin (D' + 1) → Ω) →ₗ[Ω] Ω :=
    { toFun := fun u => ∑ i : Fin (D' + 1), u i * δ i
      map_add' := fun u₁ u₂ => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a u => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc]; rw [Finset.mul_sum] }
  have hker : Submodule.span Ω (Set.range (fun j : T => (C₁.baseChange φ).lin j.1)) ≤
      LinearMap.ker f_δ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    change ∑ i : Fin (D' + 1), φ (C₁.lin j.1 i) * (Fin.cons (α := fun _ => Ω) t_Ω y i - φ (x_T i)) = 0
    simp only [mul_sub, Finset.sum_sub_distrib]
    have hj_Z : j.1 ∈ Z := by
      rcases Finset.mem_image.mp j.2 with ⟨m, _, hm⟩
      rw [← hm]
      exact hf_mem m
    have h1 : ∑ i : Fin (D' + 1), φ (C₁.lin j.1 i) * Fin.cons (α := fun _ => Ω) t_Ω y i =
        -φ (C₁.const j.1) := by
      have hev := (Finset.mem_filter.mp hj_Z).2
      rw [AffineHyperplaneArrangement.eval_linearPoly] at hev
      exact eq_neg_of_add_eq_zero_left hev
    have h2 : ∑ i : Fin (D' + 1), φ (C₁.lin j.1 i) * φ (x_T i) = -φ (C₁.const j.1) := by
      have h := congrArg φ (hx_T j)
      simpa [map_sum, map_mul, map_neg] using h
    rw [h1, h2, sub_self]
  rw [hspan] at hker
  have hδ0 : f_δ (Pi.single 0 1) = 0 := LinearMap.mem_ker.mp (hker Submodule.mem_top)
  have ht_eq : t_Ω = φ (x_T 0) := by
    have h0 : δ 0 = 0 := by
      change ∑ i : Fin (D' + 1), Pi.single (M := fun _ : Fin (D' + 1) => Ω) 0 (1 : Ω) i * δ i = 0 at hδ0
      rw [Finset.sum_eq_single 0] at hδ0
      · simpa using hδ0
      · intro i _ hi0; simp [Pi.single_eq_of_ne hi0]
      · intro h0'; exact absurd (Finset.mem_univ 0) h0'
    exact sub_eq_zero.mp h0
  exact ht_not (Finset.mem_image.mpr ⟨x_T 0, Finset.mem_image.mpr ⟨⟨T, hT_good⟩, Finset.mem_attach _ _, rfl⟩, ht_eq.symm⟩)

/-- Two-degree Leray vanishing along `f ≫ g = h` without `Eq.rec` on compactifications. -/
private theorem compactlySupportedCohomology_leray_curve_two_degree_vanishing_mod3_of_eq
    (K : Type) [Field K] [IsSepClosed K]
    {U C : Scheme.{0}} [CompactSpace U] [QuasiSeparatedSpace U]
    [CompactSpace C] [QuasiSeparatedSpace C]
    (f : U ⟶ C) (g : C ⟶ Spec (.of K)) (h : U ⟶ Spec (.of K)) (hfg : f ≫ g = h)
    [IsSeparated f] [LocallyOfFiniteType f]
    [LocallyOfFiniteType g] [QuasiCompact g] [IsSeparated g]
    [LocallyOfFiniteType h] [QuasiCompact h] [IsSeparated h]
    (jf : CompactificationOf (Over.mk f)) (jc : CompactificationOf (Over.mk g))
    (jh : CompactificationOf (Over.mk h))
    (hC : topologicalKrullDim C ≤ ((1 : ℕ) : WithBot ℕ∞))
    (K_U : DerivedCategory.Plus (EtaleModules.{0, 0} (ZMod 3) U)) (m : ℤ)
    (hLE : ∀ q : ℤ, m < q →
      IsZero ((DerivedCategory.Plus.homologyFunctor (EtaleModules.{0, 0} (ZMod 3) C) q).obj
        ((derivedLowerShriek.{0, 0} f jf (ZMod 3)).obj K_U)))
    (hTop : ∀ p : ℤ, 1 ≤ p →
      IsZero ((compactlySupportedCohomologyGroup.{0, 0} K g jc (ZMod 3) p).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj
          ((DerivedCategory.Plus.homologyFunctor (EtaleModules.{0, 0} (ZMod 3) C) m).obj
            ((derivedLowerShriek.{0, 0} f jf (ZMod 3)).obj K_U)))))
    (hSub : IsZero ((compactlySupportedCohomologyGroup.{0, 0} K g jc (ZMod 3) 2).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj
        ((DerivedCategory.Plus.homologyFunctor (EtaleModules.{0, 0} (ZMod 3) C) (m - 1)).obj
          ((derivedLowerShriek.{0, 0} f jf (ZMod 3)).obj K_U)))))
    (i : ℤ) (hi : m + 1 ≤ i) :
    IsZero ((compactlySupportedCohomologyGroup.{0, 0} K h jh (ZMod 3) i).obj K_U) := by
  subst hfg
  exact compactlySupportedCohomology_leray_curve_two_degree_vanishing_mod3 K f g jf jc jh hC
    K_U m hLE hTop hSub i hi

/-- Explicit ring equivalence identifying `Localization.Away (Q * P(X 0))` with
`Localization.Away (φ_PB Q)` over `B = Localization.Away P`. -/
private def firstCoordProjFromLoc {K : Type} [Field K] {D' : ℕ}
    (P : Polynomial K) (Q : MvPolynomial (Fin (D' + 1)) K) :
    let B := Localization.Away P
    let φ_PB : MvPolynomial (Fin (D' + 1)) K →+* MvPolynomial (Fin D') B :=
      (MvPolynomial.map (algebraMap (Polynomial K) B)).comp (mvPolySplitFirstEquiv (k := K) D').toRingHom
    Localization.Away (φ_PB Q) →+*
      Localization.Away (Q * Polynomial.aeval (MvPolynomial.X 0) P) := by
  intro B φ_PB
  let A := Localization.Away (Q * Polynomial.aeval (MvPolynomial.X 0) P)
  let fromBase : MvPolynomial (Fin D') B →+* A :=
    MvPolynomial.eval₂Hom (firstCoordProjAlgHom P Q).toRingHom
      (fun r => algebraMap (MvPolynomial (Fin (D' + 1)) K) A (MvPolynomial.X r.succ))
  have hfrom_comp : fromBase.comp φ_PB = algebraMap (MvPolynomial (Fin (D' + 1)) K) A := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · change fromBase (MvPolynomial.map (algebraMap (Polynomial K) B)
          (mvPolySplitFirstEquiv D' (MvPolynomial.C c))) = _
      have hc : mvPolySplitFirstEquiv D' (MvPolynomial.C c) = MvPolynomial.C (Polynomial.C c) := by
        simpa [MvPolynomial.algebraMap_eq] using (mvPolySplitFirstEquiv (k := K) D').commutes c
      rw [hc, MvPolynomial.map_C]
      change MvPolynomial.eval₂ (firstCoordProjAlgHom P Q).toRingHom _ (MvPolynomial.C _) = _
      rw [MvPolynomial.eval₂_C]
      change firstCoordProjAlgHom P Q (algebraMap (Polynomial K) B (Polynomial.C c)) = _
      rw [firstCoordProjAlgHom_algebraMap, Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
    · refine Fin.cases ?_ (fun r => ?_) i
      · change fromBase (MvPolynomial.map (algebraMap (Polynomial K) B)
            (mvPolySplitFirstEquiv D' (MvPolynomial.X 0))) = _
        rw [mvPolySplitFirstEquiv_X_zero, MvPolynomial.map_C]
        change MvPolynomial.eval₂ (firstCoordProjAlgHom P Q).toRingHom _ (MvPolynomial.C _) = _
        rw [MvPolynomial.eval₂_C]
        change firstCoordProjAlgHom P Q (algebraMap (Polynomial K) B Polynomial.X) = _
        rw [firstCoordProjAlgHom_algebraMap, Polynomial.aeval_X]
      · change fromBase (MvPolynomial.map (algebraMap (Polynomial K) B)
            (mvPolySplitFirstEquiv D' (MvPolynomial.X r.succ))) = _
        rw [mvPolySplitFirstEquiv_X_succ, MvPolynomial.map_X]
        simp [fromBase]
  have hunit_from : IsUnit (fromBase (φ_PB Q)) := by
    change IsUnit ((fromBase.comp φ_PB) Q)
    rw [hfrom_comp]
    exact isUnit_of_dvd_unit (map_dvd _ (dvd_mul_right Q _))
      (IsLocalization.Away.algebraMap_isUnit (Q * Polynomial.aeval (MvPolynomial.X 0) P))
  exact IsLocalization.Away.lift (φ_PB Q) (g := fromBase) hunit_from

private lemma firstCoordProjFromLoc_algebraMap {K : Type} [Field K] {D' : ℕ}
    (P : Polynomial K) (Q : MvPolynomial (Fin (D' + 1)) K)
    (p : MvPolynomial (Fin D') (Localization.Away P)) :
    firstCoordProjFromLoc P Q (algebraMap (MvPolynomial (Fin D') (Localization.Away P)) _ p) =
      MvPolynomial.eval₂Hom (firstCoordProjAlgHom P Q).toRingHom
        (fun r => algebraMap (MvPolynomial (Fin (D' + 1)) K)
          (Localization.Away (Q * Polynomial.aeval (MvPolynomial.X 0) P)) (MvPolynomial.X r.succ)) p := by
  unfold firstCoordProjFromLoc
  exact IsLocalization.Away.lift_eq _ _ p

private def firstCoordProjSplitEquiv {K : Type} [Field K] {D' : ℕ}
    (P : Polynomial K) (Q : MvPolynomial (Fin (D' + 1)) K) :
    let B := Localization.Away P
    let φ_PB : MvPolynomial (Fin (D' + 1)) K →+* MvPolynomial (Fin D') B :=
      (MvPolynomial.map (algebraMap (Polynomial K) B)).comp (mvPolySplitFirstEquiv (k := K) D').toRingHom
    Localization.Away (Q * Polynomial.aeval (MvPolynomial.X 0) P) ≃+*
      Localization.Away (φ_PB Q) := by
  intro B φ_PB
  let A := Localization.Away (Q * Polynomial.aeval (MvPolynomial.X 0) P)
  let L := Localization.Away (φ_PB Q)
  have hP_map : φ_PB (Polynomial.aeval (MvPolynomial.X 0) P) =
      MvPolynomial.C (algebraMap (Polynomial K) B P) := by
    change MvPolynomial.map (algebraMap (Polynomial K) B)
        (mvPolySplitFirstEquiv D' (Polynomial.aeval (MvPolynomial.X 0) P)) = _
    rw [mvPolySplitFirstEquiv_aeval_X0, MvPolynomial.map_C]
  have hunit_to : IsUnit (((algebraMap (MvPolynomial (Fin D') B) L).comp φ_PB)
      (Q * Polynomial.aeval (MvPolynomial.X 0) P)) := by
    change IsUnit (algebraMap (MvPolynomial (Fin D') B) L
      (φ_PB (Q * Polynomial.aeval (MvPolynomial.X 0) P)))
    rw [map_mul, hP_map, map_mul]
    refine IsUnit.mul (IsLocalization.Away.algebraMap_isUnit (φ_PB Q)) ?_
    exact (IsLocalization.Away.algebraMap_isUnit (S := B) P).map
      ((algebraMap (MvPolynomial (Fin D') B) L).comp MvPolynomial.C)
  let toLoc : A →+* L :=
    IsLocalization.Away.lift (Q * Polynomial.aeval (MvPolynomial.X 0) P)
      (g := (algebraMap (MvPolynomial (Fin D') B) L).comp φ_PB) hunit_to
  have htoLoc_alg : ∀ p : MvPolynomial (Fin (D' + 1)) K,
      toLoc (algebraMap (MvPolynomial (Fin (D' + 1)) K) A p) =
        algebraMap (MvPolynomial (Fin D') B) L (φ_PB p) := fun p =>
    IsLocalization.Away.lift_eq (S := A) (Q * Polynomial.aeval (MvPolynomial.X 0) P)
      (g := (algebraMap (MvPolynomial (Fin D') B) L).comp φ_PB) hunit_to p
  let fromLoc : L →+* A := firstCoordProjFromLoc P Q
  have hfrom_comp : ∀ p : MvPolynomial (Fin (D' + 1)) K,
      fromLoc (algebraMap (MvPolynomial (Fin D') B) L (φ_PB p)) =
        algebraMap (MvPolynomial (Fin (D' + 1)) K) A p := by
    intro p
    rw [show fromLoc (algebraMap (MvPolynomial (Fin D') B) L (φ_PB p)) =
        (MvPolynomial.eval₂Hom (firstCoordProjAlgHom P Q).toRingHom
          (fun r => algebraMap (MvPolynomial (Fin (D' + 1)) K) A (MvPolynomial.X r.succ))).comp φ_PB p from
        firstCoordProjFromLoc_algebraMap P Q (φ_PB p)]
    refine RingHom.congr_fun ?_ p
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · change MvPolynomial.eval₂ _ _ (MvPolynomial.map (algebraMap (Polynomial K) B)
          (mvPolySplitFirstEquiv D' (MvPolynomial.C c))) = _
      have hc : mvPolySplitFirstEquiv D' (MvPolynomial.C c) = MvPolynomial.C (Polynomial.C c) := by
        simpa [MvPolynomial.algebraMap_eq] using (mvPolySplitFirstEquiv (k := K) D').commutes c
      rw [hc, MvPolynomial.map_C, MvPolynomial.eval₂_C]
      change firstCoordProjAlgHom P Q (algebraMap (Polynomial K) B (Polynomial.C c)) = _
      rw [firstCoordProjAlgHom_algebraMap, Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
    · refine Fin.cases ?_ (fun r => ?_) i
      · change MvPolynomial.eval₂ _ _ (MvPolynomial.map (algebraMap (Polynomial K) B)
            (mvPolySplitFirstEquiv D' (MvPolynomial.X 0))) = _
        rw [mvPolySplitFirstEquiv_X_zero, MvPolynomial.map_C, MvPolynomial.eval₂_C]
        change firstCoordProjAlgHom P Q (algebraMap (Polynomial K) B Polynomial.X) = _
        rw [firstCoordProjAlgHom_algebraMap, Polynomial.aeval_X]
      · change MvPolynomial.eval₂ _ _ (MvPolynomial.map (algebraMap (Polynomial K) B)
            (mvPolySplitFirstEquiv D' (MvPolynomial.X r.succ))) = _
        rw [mvPolySplitFirstEquiv_X_succ, MvPolynomial.map_X, MvPolynomial.eval₂_X]
  have hleft : fromLoc.comp toLoc = RingHom.id A := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (Q * Polynomial.aeval (MvPolynomial.X 0) P)) ?_
    refine RingHom.ext fun p => ?_
    change fromLoc (toLoc (algebraMap (MvPolynomial (Fin (D' + 1)) K) A p)) = _
    rw [htoLoc_alg p, hfrom_comp p]
    rfl
  have hright : toLoc.comp fromLoc = RingHom.id L := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (φ_PB Q)) ?_
    refine MvPolynomial.ringHom_ext (fun b => ?_) (fun r => ?_)
    · have hbEq : (toLoc.comp (firstCoordProjAlgHom P Q).toRingHom) =
          (algebraMap (MvPolynomial (Fin D') B) L).comp MvPolynomial.C := by
        refine IsLocalization.ringHom_ext (Submonoid.powers P) ?_
        refine Polynomial.ringHom_ext (fun c => ?_) ?_
        · change toLoc (firstCoordProjAlgHom P Q (algebraMap (Polynomial K) B (Polynomial.C c))) = _
          rw [firstCoordProjAlgHom_algebraMap, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, htoLoc_alg]
          have hc : mvPolySplitFirstEquiv D' (MvPolynomial.C c) = MvPolynomial.C (Polynomial.C c) := by
            simpa [MvPolynomial.algebraMap_eq] using (mvPolySplitFirstEquiv (k := K) D').commutes c
          change algebraMap (MvPolynomial (Fin D') B) L
              (MvPolynomial.map (algebraMap (Polynomial K) B)
                (mvPolySplitFirstEquiv D' (MvPolynomial.C c))) = _
          rw [hc, MvPolynomial.map_C]
          rfl
        · change toLoc (firstCoordProjAlgHom P Q (algebraMap (Polynomial K) B Polynomial.X)) = _
          rw [firstCoordProjAlgHom_algebraMap, Polynomial.aeval_X, htoLoc_alg]
          change algebraMap (MvPolynomial (Fin D') B) L
              (MvPolynomial.map (algebraMap (Polynomial K) B)
                (mvPolySplitFirstEquiv D' (MvPolynomial.X 0))) = _
          rw [mvPolySplitFirstEquiv_X_zero, MvPolynomial.map_C]
          rfl
      change toLoc (fromLoc (algebraMap (MvPolynomial (Fin D') B) L (MvPolynomial.C b))) = _
      rw [firstCoordProjFromLoc_algebraMap,
        show MvPolynomial.eval₂Hom (firstCoordProjAlgHom P Q).toRingHom _ (MvPolynomial.C b) =
            firstCoordProjAlgHom P Q b from MvPolynomial.eval₂_C _ _ b]
      exact RingHom.congr_fun hbEq b
    · change toLoc (fromLoc (algebraMap (MvPolynomial (Fin D') B) L (MvPolynomial.X r))) = _
      rw [firstCoordProjFromLoc_algebraMap, MvPolynomial.eval₂Hom_X', htoLoc_alg]
      change algebraMap (MvPolynomial (Fin D') B) L
          (MvPolynomial.map (algebraMap (Polynomial K) B)
            (mvPolySplitFirstEquiv D' (MvPolynomial.X r.succ))) = _
      rw [mvPolySplitFirstEquiv_X_succ, MvPolynomial.map_X]
      rfl
  exact
    { toFun := toLoc
      invFun := fromLoc
      left_inv := RingHom.congr_fun hleft
      right_inv := RingHom.congr_fun hright
      map_mul' := toLoc.map_mul'
      map_add' := toLoc.map_add' }

private lemma firstCoordProjSplitEquiv_symm_C {K : Type} [Field K] {D' : ℕ}
    (P : Polynomial K) (Q : MvPolynomial (Fin (D' + 1)) K) (b : Localization.Away P) :
    (firstCoordProjSplitEquiv P Q).symm
        (algebraMap (MvPolynomial (Fin D') (Localization.Away P)) _ (MvPolynomial.C b)) =
      firstCoordProjAlgHom P Q b := by
  change firstCoordProjFromLoc P Q
      (algebraMap (MvPolynomial (Fin D') (Localization.Away P)) _ (MvPolynomial.C b)) = _
  rw [firstCoordProjFromLoc_algebraMap]
  exact MvPolynomial.eval₂_C _ _ b

private def firstCoordProjCompactification (K : Type) [Field K] {D' : ℕ}
    (P : Polynomial K) (Q : MvPolynomial (Fin (D' + 1)) K) :
    CompactificationOf (Over.mk
      (Spec.map (CommRingCat.ofHom (firstCoordProjAlgHom P Q).toRingHom))) := by
  let B := Localization.Away P
  let φ_PB : MvPolynomial (Fin (D' + 1)) K →+* MvPolynomial (Fin D') B :=
    (MvPolynomial.map (algebraMap (Polynomial K) B)).comp (mvPolySplitFirstEquiv (k := K) D').toRingHom
  let e := firstCoordProjSplitEquiv P Q
  let imm : Spec (.of (Localization.Away (Q * Polynomial.aeval (MvPolynomial.X 0) P))) ⟶
      Proj (polyGrading B D') :=
    Spec.map e.toCommRingCatIso.inv ≫
      Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin D') B) (Localization.Away (φ_PB Q)))) ≫
      projChart0 B D'
  have hfac : imm ≫ projToSpecCoeff B D' =
      Spec.map (CommRingCat.ofHom (firstCoordProjAlgHom P Q).toRingHom) := by
    dsimp only [imm]
    rw [Category.assoc, Category.assoc, projChart0_comp_toBase, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun b => ?_)
    exact firstCoordProjSplitEquiv_symm_C P Q b
  have hOpen : IsOpenImmersion imm := by
    dsimp only [imm]
    have : IsIso (Spec.map e.toCommRingCatIso.inv) :=
      Functor.map_isIso Scheme.Spec e.toCommRingCatIso.inv.op
    have : IsOpenImmersion (Spec.map e.toCommRingCatIso.inv) := IsOpenImmersion.of_isIso _
    have : IsOpenImmersion (Spec.map (CommRingCat.ofHom
        (algebraMap (MvPolynomial (Fin D') B) (Localization.Away (φ_PB Q))))) :=
      AlgebraicGeometry.IsOpenImmersion.of_isLocalization (φ_PB Q)
    infer_instance
  exact ⟨StructuredArrow.mk (Y := Over.mk (projToSpecCoeff B D')) (Over.homMk imm hfac),
    ⟨hOpen, Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff B D'⟩⟩

private lemma locallyOfFiniteType_specMap_awayPoly (K : Type) [Field K] (P : Polynomial K) :
    LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K (Localization.Away P)))) := by
  let jc := openAffineLineCompactification K P
  have hcomp : jc.immersion ≫ jc.toBase =
      Spec.map (CommRingCat.ofHom (algebraMap K (Localization.Away P))) := Over.w jc.obj.hom
  have : IsOpenImmersion jc.immersion := jc.property.1
  have : IsProper jc.toBase := jc.property.2
  rw [← hcomp]; infer_instance

private lemma locallyOfFiniteType_firstCoordProj (K : Type) [Field K] {D' : ℕ}
    (P : Polynomial K) (Q : MvPolynomial (Fin (D' + 1)) K) :
    LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (firstCoordProjAlgHom P Q).toRingHom)) := by
  let jf := firstCoordProjCompactification K P Q
  have hcomp : jf.immersion ≫ jf.toBase =
      Spec.map (CommRingCat.ofHom (firstCoordProjAlgHom P Q).toRingHom) := Over.w jf.obj.hom
  have : IsOpenImmersion jf.immersion := jf.property.1
  have : IsProper jf.toBase := jf.property.2
  rw [← hcomp]; infer_instance

/-- Helper for Theorem B2 inductive step: choose a linear automorphism `T` so that the fibre
projection normals of `C.affineTransform T 0` remain MDS in dimension `D'`. -/
private lemma exists_mds_firstCoord_align {K : Type} [Field K] [IsAlgClosed K]
    {D' K_hyp M : ℕ} (C : ClusterArrangement K (D' + 1) K_hyp M) (hMDS : C.IsMDS)
    (hact : D' ≤ C.activeClusters.card) :
    ∃ T : (Fin (D' + 1) → K) ≃ₗ[K] (Fin (D' + 1) → K),
      (C.affineTransform T 0).IsMDS ∧
      D' ≤ (C.affineTransform T 0).activeClusters.card ∧
      ∀ S : Finset (Fin M), S.card ≤ D' →
        LinearIndependent K (fun m : S => fun r : Fin D' => (C.affineTransform T 0).normal m.1 r.succ) := by
  classical
  let smallSubsets : Finset (Finset (Fin M)) :=
    (Finset.univ : Finset (Fin M)).powerset.filter fun (S : Finset (Fin M)) => S.card ≤ D'
  let badSubmodules : Finset (Submodule K (Fin (D' + 1) → K)) :=
    smallSubsets.image fun (S : Finset (Fin M)) => Submodule.span K (C.normal '' (S : Set (Fin M)))
  have hbad_proper : ∀ W ∈ badSubmodules, W ≠ ⊤ := by
    intro W hW
    rcases Finset.mem_image.mp hW with ⟨S, hS, rfl⟩
    have hScard : S.card ≤ D' := (Finset.mem_filter.mp hS).2
    intro htop
    have hdim_top : Module.finrank K (Submodule.span K (C.normal '' (S : Set (Fin M)))) = D' + 1 := by
      rw [htop, finrank_top, Module.finrank_fin_fun]
    have hdim_le : Module.finrank K (Submodule.span K (C.normal '' (S : Set (Fin M)))) ≤ S.card := by
      have h1 : C.normal '' (S : Set (Fin M)) = ((S.image C.normal : Finset _) : Set _) := by
        ext v; simp
      rw [h1]
      exact (finrank_span_le_card _).trans
        (by simpa using Finset.card_image_le (f := C.normal) (s := S))
    omega
  obtain ⟨ℓ_lin, hℓ_avoid_fin⟩ := exists_not_mem_finset_submodules badSubmodules hbad_proper
  have hℓ_avoid : ∀ S : Finset (Fin M), S.card ≤ D' →
      ℓ_lin ∉ Submodule.span K (C.normal '' (S : Set (Fin M))) := fun S hS =>
    hℓ_avoid_fin _ (Finset.mem_image.mpr ⟨S, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ S), hS⟩, rfl⟩)
  have hℓ_ne : ℓ_lin ≠ 0 := fun h0 =>
    hℓ_avoid ∅ (Nat.zero_le D') (h0 ▸ Submodule.zero_mem _)
  let T := coordChangeToZero ℓ_lin hℓ_ne
  refine ⟨T, C.affineTransform_isMDS T 0 hMDS, ?_, ?_⟩
  · rw [C.affineTransform_activeClusters T 0]; exact hact
  · intro S hS
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let v : Fin (D' + 1) → K := ∑ m : S, c m • C.normal m.1
    have hv_succ : ∀ r : Fin D', ∑ j : Fin (D' + 1), v j * T (Pi.single r.succ 1) j = 0 := fun r => by
      have hr := congrFun hc r
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hr
      simp only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      convert hr using 2 with m _
      change ∑ j : Fin (D' + 1), c m * C.normal m.1 j * T (Pi.single r.succ 1) j =
        c m * ∑ j : Fin (D' + 1), C.normal m.1 j * T (Pi.single r.succ 1) j
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    let α : K := ∑ j : Fin (D' + 1), v j * T (Pi.single 0 1) j
    have hv_eq : v = α • ℓ_lin := by
      have hpair : ∀ w : Fin (D' + 1) → K,
          ∑ j : Fin (D' + 1), v j * T w j = α * ∑ j : Fin (D' + 1), ℓ_lin j * T w j := fun w => by
        rw [dot_coordChangeToZero ℓ_lin hℓ_ne w]
        have hw : w = ∑ k : Fin (D' + 1), w k • Pi.single k (1 : K) := by
          ext k; simp [Finset.sum_apply, Pi.single_apply]
        have hTw : ∀ j, T w j = ∑ k : Fin (D' + 1), w k * T (Pi.single k 1) j := fun j => by
          conv_lhs => rw [hw]
          simp [map_sum, map_smul, Finset.sum_apply]
        simp_rw [hTw, Finset.mul_sum]
        rw [Finset.sum_comm, Fin.sum_univ_succ]
        have hrest : ∑ r : Fin D', ∑ j : Fin (D' + 1), v j * (w r.succ * T (Pi.single r.succ 1) j) = 0 := by
          refine Finset.sum_eq_zero fun r _ => ?_
          calc ∑ j : Fin (D' + 1), v j * (w r.succ * T (Pi.single r.succ 1) j)
              = w r.succ * ∑ j : Fin (D' + 1), v j * T (Pi.single r.succ 1) j := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
            _ = 0 := by rw [hv_succ r, mul_zero]
        rw [hrest, add_zero]
        simp only [α, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      ext j
      have hj := hpair (T.symm (Pi.single j 1))
      simp only [LinearEquiv.apply_symm_apply] at hj
      rw [Finset.sum_eq_single j, Finset.sum_eq_single j] at hj
      · simpa using hj
      · intro r _ hrj; simp [Pi.single_eq_of_ne hrj]
      · intro hj'; exact absurd (Finset.mem_univ j) hj'
      · intro r _ hrj; simp [Pi.single_eq_of_ne hrj]
      · intro hj'; exact absurd (Finset.mem_univ j) hj'
    have hα0 : α = 0 := by
      by_contra hα
      have hv_mem : v ∈ Submodule.span K (C.normal '' (S : Set (Fin M))) :=
        Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ (c m) (Submodule.subset_span ⟨m.1, m.2, rfl⟩)
      have hℓ_mem : ℓ_lin ∈ Submodule.span K (C.normal '' (S : Set (Fin M))) := by
        have h1 := Submodule.smul_mem _ α⁻¹ hv_mem
        rwa [hv_eq, smul_smul, inv_mul_cancel₀ hα, one_smul] at h1
      exact hℓ_avoid S hS hℓ_mem
    have hv0 : v = 0 := by rw [hv_eq, hα0, zero_smul]
    exact Fintype.linearIndependent_iff.mp (hMDS S (hS.trans (Nat.le_succ D'))) c hv0

/-- Geometric fibre cluster arrangement over `ρ : Localization.Away (1 : Polynomial K) →+* Ω`
for Theorem B2's first-coordinate projection. -/
private noncomputable def step_B2_mkFibre {K : Type} [Field K] {D' K_hyp M : ℕ} (hD' : 1 ≤ D')
    (C₁ : ClusterArrangement K (D' + 1) K_hyp M)
    (hMDS_fib : ∀ S : Finset (Fin M), S.card ≤ D' →
      LinearIndependent K (fun m : S => fun r : Fin D' => C₁.normal m.1 r.succ))
    (Ω : Type) [Field Ω] (ρ : Localization.Away (1 : Polynomial K) →+* Ω) :
    ClusterArrangement Ω D' K_hyp M :=
  let φ : K →+* Ω := ρ.comp (algebraMap K (Localization.Away (1 : Polynomial K)))
  let t_Ω : Ω := ρ (algebraMap (Polynomial K) (Localization.Away (1 : Polynomial K)) Polynomial.X)
  { lin := fun j r => φ (C₁.lin j r.succ)
    const := fun j => φ (C₁.lin j 0) * t_Ω + φ (C₁.const j)
    coeff := fun j => φ (C₁.coeff j)
    cluster := C₁.cluster
    normal := fun m r => φ (C₁.normal m r.succ)
    normal_ne_zero := fun m h0 => by
      have hne : (fun r : Fin D' => C₁.normal m r.succ) ≠ 0 :=
        (hMDS_fib {m} (by simpa using hD')).ne_zero ⟨m, Finset.mem_singleton_self m⟩
      apply hne
      funext r
      exact φ.injective ((congrFun h0 r).trans (map_zero φ).symm)
    lin_eq_normal := fun j => funext fun r => by
      rw [C₁.lin_eq_normal j] }

/-- Geometric fibre properties & pullback transport for Theorem B2's first-coordinate projection. -/
private lemma step_B2_fibre_vanishing {K : Type} [Field K] [CharP K 2]
    {D' K_hyp M : ℕ} (hD' : 1 ≤ D') (C₁ : ClusterArrangement K (D' + 1) K_hyp M)
    (hact₁ : D' ≤ C₁.activeClusters.card)
    (hMDS_fib : ∀ S : Finset (Fin M), S.card ≤ D' →
      LinearIndependent K (fun m : S => fun r : Fin D' => C₁.normal m.1 r.succ))
    (hprod1 : C₁.prodPoly = C₁.prodPoly * Polynomial.aeval (MvPolynomial.X 0) (1 : Polynomial K))
    [Algebra (ZMod 2) (Localization.Away (C₁.prodPoly * Polynomial.aeval (MvPolynomial.X 0) (1 : Polynomial K)))]
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] (ρ : Localization.Away (1 : Polynomial K) →+* Ω) (q : ℤ) :
    let _ : CharP Ω 2 := charP_of_injective_ringHom (ρ.comp (algebraMap K _)).injective 2
    let CF := step_B2_mkFibre hD' C₁ hMDS_fib Ω ρ
    let g₁ := localizationAwayCongr (k := K) hprod1 C₁.phaseElem
    let f₁ : Spec (.of (Localization.Away (C₁.prodPoly * Polynomial.aeval (MvPolynomial.X 0) (1 : Polynomial K)))) ⟶
        Spec (.of (Localization.Away (1 : Polynomial K))) :=
      Spec.map (CommRingCat.ofHom (firstCoordProjAlgHom (1 : Polynomial K) C₁.prodPoly).toRingHom)
    CF.IsMDS ∧ D' ≤ CF.activeClusters.card ∧
    (IsZero (asHcMod3 Ω D' CF.prodPoly CF.phaseElem q) →
      ∃ (X' : Scheme.{0})
        (g' : X' ⟶ Spec (.of (Localization.Away (C₁.prodPoly * Polynomial.aeval (MvPolynomial.X 0) (1 : Polynomial K)))))
        (f' : X' ⟶ Spec (.of Ω))
        (_ : LocallyOfFiniteType f') (_ : QuasiCompact f') (_ : IsSeparated f')
        (_ : IsPullback g' f' f₁ (Spec.map (CommRingCat.ofHom ρ)))
        (jf' : CompactificationOf (Over.mk f')),
        IsZero ((compactlySupportedCohomologyGroup.{0, 0} Ω f' jf' (ZMod 3) q).obj
          ((DerivedCategory.Plus.singleFunctor _ 0).obj
            ((etaleModuleInverseImage.{0, 0} (ZMod 3) g').obj (asSheafModN 3 g₁))))) := by
  classical
  let φ : K →+* Ω := ρ.comp (algebraMap K (Localization.Away (1 : Polynomial K)))
  let t_Ω : Ω := ρ (algebraMap (Polynomial K) (Localization.Away (1 : Polynomial K)) Polynomial.X)
  let _ : CharP Ω 2 := charP_of_injective_ringHom φ.injective 2
  let CF := step_B2_mkFibre hD' C₁ hMDS_fib Ω ρ
  let g₁ := localizationAwayCongr (k := K) hprod1 C₁.phaseElem
  let C₁_fib : ClusterArrangement K D' K_hyp M :=
    { lin := fun j r => C₁.lin j r.succ
      const := C₁.const
      coeff := C₁.coeff
      cluster := C₁.cluster
      normal := fun m r => C₁.normal m r.succ
      normal_ne_zero := fun m => (hMDS_fib {m} (by simpa using hD')).ne_zero ⟨m, Finset.mem_singleton_self m⟩
      lin_eq_normal := fun j => funext fun r => congrFun (C₁.lin_eq_normal j) r.succ }
  have hCF_MDS : CF.IsMDS := C₁_fib.baseChange_isMDS φ hMDS_fib
  have hCF_act : D' ≤ CF.activeClusters.card := by
    have hsub : C₁.activeClusters ⊆ CF.activeClusters := by
      intro m hm
      obtain ⟨b, hb⟩ := (ClusterArrangement.mem_activeClusters C₁ m).mp hm
      rw [ClusterArrangement.mem_activeClusters]
      refine ⟨φ (C₁.normal m 0) * t_Ω + φ b, ?_⟩
      have hres : CF.clusterResidueAt m (φ (C₁.normal m 0) * t_Ω + φ b) = φ (C₁.clusterResidueAt m b) := by
        unfold ClusterArrangement.clusterResidueAt
        rw [map_sum]
        refine Finset.sum_congr ?_ fun j _ => rfl
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, CF, step_B2_mkFibre]
        refine and_congr_right fun hcl => ?_
        rw [C₁.lin_eq_normal j, hcl, add_right_inj, φ.injective.eq_iff]
      rw [hres]
      exact fun h0 => hb (φ.injective (h0.trans (map_zero φ).symm))
    exact hact₁.trans (Finset.card_le_card hsub)
  refine ⟨hCF_MDS, hCF_act, fun hZ => ?_⟩
  have hprod_fib : substFirstCoord t_Ω (MvPolynomial.map φ C₁.prodPoly) = CF.prodPoly := by
    unfold AffineHyperplaneArrangement.prodPoly
    rw [map_prod, map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    unfold AffineHyperplaneArrangement.linearPoly
    rw [map_add, map_sum, map_add, map_sum, Fin.sum_univ_succ]
    simp only [map_mul, MvPolynomial.map_C, MvPolynomial.map_X, substFirstCoord_C,
      substFirstCoord_X_zero, substFirstCoord_X_succ]
    dsimp only [CF, step_B2_mkFibre]
    rw [map_add MvPolynomial.C, map_mul MvPolynomial.C]
    ring
  let G_Ω := substFirstCoord t_Ω (MvPolynomial.map φ C₁.prodPoly)
  let _ : Algebra (ZMod 2) (Localization.Away G_Ω) := algebraZMod2OfChar2 Ω _
  let _ : Algebra (ZMod 2) CF.complementRing := algebraZMod2OfChar2 Ω _
  let eF : Localization.Away G_Ω ≃ₐ[Ω] CF.complementRing := localizationAwayCongr hprod_fib
  let σ_fib : Localization.Away (C₁.prodPoly * Polynomial.aeval (MvPolynomial.X 0) (1 : Polynomial K)) →+*
      Localization.Away G_Ω := firstCoordGeomFibreHom (1 : Polynomial K) C₁.prodPoly ρ
  have hphase_fib : eF (σ_fib g₁) = CF.phaseElem := by
    dsimp only [g₁]
    unfold AffineHyperplaneArrangement.phaseElem
    simp only [map_sum, map_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hC : eF (σ_fib (localizationAwayCongr (k := K) hprod1
        (algebraMap (MvPolynomial (Fin (D' + 1)) K) C₁.complementRing (MvPolynomial.C (C₁.coeff j))))) =
        algebraMap (MvPolynomial (Fin D') Ω) CF.complementRing (MvPolynomial.C (CF.coeff j)) := by
      rw [localizationAwayCongr_algebraMap, firstCoordGeomFibreHom_algebraMap, MvPolynomial.map_C,
        substFirstCoord_C, localizationAwayCongr_algebraMap]
      rfl
    rw [hC]
    refine congrArg (_ * ·) ?_
    let ψ_tot : C₁.complementRing →+* CF.complementRing :=
      eF.toRingHom.comp (σ_fib.comp (localizationAwayCongr (k := K) hprod1).toRingHom)
    have hlin_map : ψ_tot (algebraMap (MvPolynomial (Fin (D' + 1)) K) C₁.complementRing (C₁.linearPoly j)) =
        algebraMap (MvPolynomial (Fin D') Ω) CF.complementRing (CF.linearPoly j) := by
      change eF (σ_fib (localizationAwayCongr (k := K) hprod1
        (algebraMap (MvPolynomial (Fin (D' + 1)) K) C₁.complementRing (C₁.linearPoly j)))) = _
      rw [localizationAwayCongr_algebraMap, firstCoordGeomFibreHom_algebraMap,
        localizationAwayCongr_algebraMap]
      congr 1
      unfold AffineHyperplaneArrangement.linearPoly
      rw [map_add, map_sum, map_add, map_sum, Fin.sum_univ_succ]
      simp only [map_mul, MvPolynomial.map_C, MvPolynomial.map_X, substFirstCoord_C,
        substFirstCoord_X_zero, substFirstCoord_X_succ]
      dsimp only [CF, step_B2_mkFibre]
      rw [map_add MvPolynomial.C, map_mul MvPolynomial.C]
      ring
    exact map_unit_inv_eq ψ_tot hlin_map (C₁.linearPoly_isUnit j) (CF.linearPoly_isUnit j)
  obtain ⟨eSh⟩ := nonempty_inverseImage_asSheafModN_iso 3 σ_fib g₁ (σ_fib g₁) rfl
  obtain ⟨eHc_fib⟩ := nonempty_asHcMod3_iso_of_algEquiv (σ_fib g₁) CF.phaseElem eF hphase_fib q
  have hZ_loc : IsZero (asHcMod3 Ω D' G_Ω (σ_fib g₁) q) := hZ.of_iso eHc_fib
  have hZ_pull : IsZero ((compactlySupportedCohomologyGroup.{0, 0} Ω
      (ChowlaDraft.specStructureMap Ω (Localization.Away G_Ω))
      (ChowlaDraft.principalOpenCompactification Ω D' G_Ω) (ZMod 3) q).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj
        ((etaleModuleInverseImage.{0, 0} (ZMod 3) (Spec.map (CommRingCat.ofHom σ_fib))).obj
          (asSheafModN 3 g₁)))) :=
    hZ_loc.of_iso ((compactlySupportedCohomologyGroup.{0, 0} Ω _ _ (ZMod 3) q).mapIso
      ((DerivedCategory.Plus.singleFunctor _ 0).mapIso eSh))
  refine ⟨Spec (.of (Localization.Away G_Ω)), Spec.map (CommRingCat.ofHom σ_fib),
    ChowlaDraft.specStructureMap Ω (Localization.Away G_Ω), inferInstance, inferInstance,
    inferInstance, isPullback_firstCoordGeomFibre (1 : Polynomial K) C₁.prodPoly ρ,
    ChowlaDraft.principalOpenCompactification Ω D' G_Ω, hZ_pull⟩

/-- Aligned core of the inductive step for Theorem B2 (`D' → D' + 1`, `1 ≤ D'`), parameterized over
`[Algebra (ZMod 2) _]` to keep kernel defeq instantaneous. -/
private theorem isZero_asHcMod3_step_B2_aligned_core {D' : ℕ} (hD' : 1 ≤ D')
    (IH_B1 : ∀ (Ω : Type) [Field Ω] [CharP Ω 2] [IsAlgClosed Ω] {K_hyp M : ℕ}
      (C : ClusterArrangement Ω D' K_hyp M),
      C.IsMDS → C.IsGAP → D' ≤ C.activeClusters.card →
      ∀ i : ℤ, i ≠ D' → IsZero (asHcMod3 Ω D' C.prodPoly C.phaseElem i))
    (IH_B2 : ∀ (Ω : Type) [Field Ω] [CharP Ω 2] [IsAlgClosed Ω] {K_hyp M : ℕ}
      (C : ClusterArrangement Ω D' K_hyp M),
      C.IsMDS → D' - 1 ≤ C.activeClusters.card →
      ∀ i : ℤ, i ≠ D' → i ≠ (D' : ℤ) + 1 → IsZero (asHcMod3 Ω D' C.prodPoly C.phaseElem i))
    {K : Type} [Field K] [CharP K 2] [IsAlgClosed K] {K_hyp M : ℕ}
    (C₁ : ClusterArrangement K (D' + 1) K_hyp M) (hMDS₁ : C₁.IsMDS)
    (hact₁ : D' ≤ C₁.activeClusters.card)
    (hMDS_fib : ∀ S : Finset (Fin M), S.card ≤ D' →
      LinearIndependent K (fun m : S => fun r : Fin D' => C₁.normal m.1 r.succ))
    (hprod1 : C₁.prodPoly = C₁.prodPoly * Polynomial.aeval (MvPolynomial.X 0) (1 : Polynomial K))
    [Algebra (ZMod 2) (Localization.Away (C₁.prodPoly * Polynomial.aeval (MvPolynomial.X 0) (1 : Polynomial K)))]
    (i : ℤ) (hge : ((D' : ℤ) + 2) + 1 ≤ i) :
    IsZero ((compactlySupportedCohomologyGroup.{0, 0} K
      (ChowlaDraft.specStructureMap K
        (ChowlaDraft.PrincipalOpenRing K (D' + 1)
          (C₁.prodPoly * Polynomial.aeval (MvPolynomial.X 0) (1 : Polynomial K))))
      (ChowlaDraft.principalOpenCompactification K (D' + 1)
        (C₁.prodPoly * Polynomial.aeval (MvPolynomial.X 0) (1 : Polynomial K))) (ZMod 3) i).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj
        (asSheafModN 3 (localizationAwayCongr (k := K) hprod1 C₁.phaseElem)))) := by
  classical
  let P₁ : Polynomial K := 1
  let g₁ : Localization.Away (C₁.prodPoly * Polynomial.aeval (MvPolynomial.X 0) P₁) :=
    localizationAwayCongr (k := K) hprod1 C₁.phaseElem
  let X₁ : Scheme.{0} := Spec (.of (Localization.Away (C₁.prodPoly * Polynomial.aeval (MvPolynomial.X 0) P₁)))
  let B₁ : Scheme.{0} := Spec (.of (Localization.Away P₁))
  let f₁ : X₁ ⟶ B₁ := Spec.map (CommRingCat.ofHom (firstCoordProjAlgHom P₁ C₁.prodPoly).toRingHom)
  let gB₁ : B₁ ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K (Localization.Away P₁)))
  have hf₁g : f₁ ≫ gB₁ = ChowlaDraft.specStructureMap K
      (Localization.Away (C₁.prodPoly * Polynomial.aeval (MvPolynomial.X 0) P₁)) := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun c => (firstCoordProjAlgHom P₁ C₁.prodPoly).commutes c)
  let jf₁ := firstCoordProjCompactification K P₁ C₁.prodPoly
  let jc₁ := openAffineLineCompactification K P₁
  have : LocallyOfFiniteType f₁ := locallyOfFiniteType_firstCoordProj K P₁ C₁.prodPoly
  have : IsSeparated f₁ := inferInstance
  have : LocallyOfFiniteType gB₁ := locallyOfFiniteType_specMap_awayPoly K P₁
  have : QuasiCompact gB₁ := inferInstance
  have : IsSeparated gB₁ := inferInstance
  have hVan_ge : ∀ q : ℤ, (D' : ℤ) + 2 ≤ q →
      IsZero ((DerivedCategory.Plus.homologyFunctor _ q).obj
        ((derivedLowerShriek.{0, 0} f₁ jf₁ (ZMod 3)).obj
          ((DerivedCategory.Plus.singleFunctor _ 0).obj (asSheafModN 3 g₁)))) := by
    intro q hq
    have hId := isZero_inverseImage_homology_derivedLowerShriek_of_geometricFibres f₁ jf₁ (𝟙 B₁)
      (asSheafModN 3 g₁) q fun y => by
      dsimp only
      let p := GeometricPoint.ofPoint B₁ y
      let Ω := p.residueField
      let ρ : Localization.Away P₁ →+* Ω := (Scheme.Spec.preimage (p.hom ≫ 𝟙 B₁)).unop.hom
      have hρ_map : Spec.map (CommRingCat.ofHom ρ) = p.hom ≫ 𝟙 B₁ := by
        simpa [ρ] using Scheme.Spec.map_preimage (p.hom ≫ 𝟙 B₁)
      let _ : CharP Ω 2 := charP_of_injective_ringHom (ρ.comp (algebraMap K _)).injective 2
      obtain ⟨hCF_MDS, hCF_act, hCF_imp⟩ :=
        step_B2_fibre_vanishing hD' C₁ hact₁ hMDS_fib hprod1 Ω ρ q
      rw [← hρ_map]
      exact hCF_imp (IH_B2 Ω (step_B2_mkFibre hD' C₁ hMDS_fib Ω ρ) hCF_MDS (by omega) q (by omega) (by omega))
    exact hId.of_iso ((etaleModuleInverseImageIdIso.{0, 0} (ZMod 3) B₁).app _).symm
  have hSub : IsZero ((compactlySupportedCohomologyGroup.{0, 0} K gB₁ jc₁ (ZMod 3) 2).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj
        ((DerivedCategory.Plus.homologyFunctor _ (((D' : ℤ) + 2) - 1)).obj
          ((derivedLowerShriek.{0, 0} f₁ jf₁ (ZMod 3)).obj
            ((DerivedCategory.Plus.singleFunctor _ 0).obj (asSheafModN 3 g₁)))))) := by
    obtain ⟨S_bad, hS_bad⟩ := exists_finset_isGAP_firstCoordFibre C₁ hMDS₁
    let P_bad : Polynomial K := ∏ a ∈ S_bad, (Polynomial.X - Polynomial.C a)
    have hPbad_ne : P_bad ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun a _ => Polynomial.X_sub_C_ne_zero a
    let p_bad : Localization.Away P₁ := algebraMap (Polynomial K) (Localization.Away P₁) P_bad
    have hP1_ne : P₁ ≠ 0 := one_ne_zero
    have hB₁_dom : IsDomain (Localization.Away P₁) :=
      IsLocalization.isDomain_of_le_nonZeroDivisors (Localization.Away P₁)
        (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hP1_ne))
    have hpbad_ne : p_bad ≠ 0 := by
      intro h0
      exact hPbad_ne (IsLocalization.injective (Localization.Away P₁)
        (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hP1_ne))
        (h0.trans (map_zero _).symm))
    let U : B₁.Opens := PrimeSpectrum.basicOpen p_bad
    have : Nonempty U := ⟨⟨(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (Localization.Away P₁)), by
      change p_bad ∉ (⊥ : Ideal (Localization.Away P₁))
      simpa using hpbad_ne⟩⟩
    have : Nonempty B₁ := ⟨⟨⊥, Ideal.isPrime_bot⟩⟩
    let ιB₁ : B₁ ⟶ Spec (.of (Polynomial K)) :=
      Spec.map (CommRingCat.ofHom (algebraMap (Polynomial K) (Localization.Away P₁)))
    have : IsOpenImmersion ιB₁ := AlgebraicGeometry.IsOpenImmersion.of_isLocalization P₁
    have hFU : IsZero ((etaleModuleInverseImage.{0, 0} (ZMod 3) U.ι).obj
        ((DerivedCategory.Plus.homologyFunctor _ (((D' : ℤ) + 2) - 1)).obj
          ((derivedLowerShriek.{0, 0} f₁ jf₁ (ZMod 3)).obj
            ((DerivedCategory.Plus.singleFunctor _ 0).obj (asSheafModN 3 g₁))))) := by
      refine isZero_inverseImage_homology_derivedLowerShriek_of_geometricFibres f₁ jf₁ U.ι
        (asSheafModN 3 g₁) (((D' : ℤ) + 2) - 1) fun y => ?_
      dsimp only
      let p := GeometricPoint.ofPoint U.toScheme y
      let Ω := p.residueField
      let ρ : Localization.Away P₁ →+* Ω := (Scheme.Spec.preimage (p.hom ≫ U.ι)).unop.hom
      have hρ_map : Spec.map (CommRingCat.ofHom ρ) = p.hom ≫ U.ι := by
        simpa [ρ] using Scheme.Spec.map_preimage (p.hom ≫ U.ι)
      let φ : K →+* Ω := ρ.comp (algebraMap K (Localization.Away P₁))
      let t_Ω : Ω := ρ (algebraMap (Polynomial K) (Localization.Away P₁) Polynomial.X)
      let _ : CharP Ω 2 := charP_of_injective_ringHom φ.injective 2
      have hρ_pbad : ρ p_bad ≠ 0 := by
        have hmem : (Spec.map (CommRingCat.ofHom ρ)).base default ∈ (U : Set B₁) := by
          rw [hρ_map]
          exact Scheme.Opens.range_ι U ▸ Set.mem_range_self (p.hom.base default)
        rw [show ((Spec.map (CommRingCat.ofHom ρ)).base default ∈ (U : Set B₁)) ↔
            p_bad ∉ ((Spec.map (CommRingCat.ofHom ρ)).base default).asIdeal from
          PrimeSpectrum.mem_basicOpen _ _] at hmem
        intro h0
        apply hmem
        exact (Ideal.mem_comap (f := ρ)).mpr (by rw [h0]; exact Ideal.zero_mem _)
      have ht_not : t_Ω ∉ S_bad.image φ := by
        intro ht_in
        rcases Finset.mem_image.mp ht_in with ⟨a, ha, hta⟩
        apply hρ_pbad
        change ρ (algebraMap (Polynomial K) (Localization.Away P₁)
          (∏ c ∈ S_bad, (Polynomial.X - Polynomial.C c))) = 0
        rw [map_prod, map_prod]
        refine Finset.prod_eq_zero ha ?_
        rw [map_sub, map_sub, ← Polynomial.algebraMap_eq,
          ← IsScalarTower.algebraMap_apply K (Polynomial K) (Localization.Away P₁)]
        exact sub_eq_zero.mpr hta.symm
      have hCF_GAP : (step_B2_mkFibre hD' C₁ hMDS_fib Ω ρ).IsGAP := by
        intro z
        have hfilt : (Finset.univ.filter fun j : Fin K_hyp =>
            MvPolynomial.eval z ((step_B2_mkFibre hD' C₁ hMDS_fib Ω ρ).linearPoly j) = 0) =
            (Finset.univ.filter fun j : Fin K_hyp =>
              MvPolynomial.eval (Fin.cons t_Ω z) ((C₁.baseChange φ).linearPoly j) = 0) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            AffineHyperplaneArrangement.eval_linearPoly, Fin.sum_univ_succ, Fin.cons_zero,
            Fin.cons_succ, step_B2_mkFibre, ClusterArrangement.baseChange,
            AffineHyperplaneArrangement.baseChange]
          dsimp only [φ, t_Ω]
          constructor <;> intro h <;> linear_combination h
        change ((Finset.univ.filter fun j : Fin K_hyp =>
            MvPolynomial.eval z ((step_B2_mkFibre hD' C₁ hMDS_fib Ω ρ).linearPoly j) = 0).image C₁.cluster).card ≤ D'
        rw [hfilt]
        exact hS_bad Ω φ t_Ω ht_not z
      obtain ⟨hCF_MDS, hCF_act, hCF_imp⟩ :=
        step_B2_fibre_vanishing hD' C₁ hact₁ hMDS_fib hprod1 Ω ρ (((D' : ℤ) + 2) - 1)
      rw [← hρ_map]
      exact hCF_imp (IH_B1 Ω (step_B2_mkFibre hD' C₁ hMDS_fib Ω ρ) hCF_MDS hCF_GAP hCF_act (((D' : ℤ) + 2) - 1) (by omega))
    exact isZero_Hc_ge_one_of_finite_support K ιB₁ gB₁ jc₁ U _ hFU 2 (by omega)
  exact compactlySupportedCohomology_leray_curve_two_degree_vanishing_mod3_of_eq K f₁ gB₁
    (ChowlaDraft.specStructureMap K _) hf₁g jf₁ jc₁
    (ChowlaDraft.principalOpenCompactification K (D' + 1)
      (C₁.prodPoly * Polynomial.aeval (MvPolynomial.X 0) P₁))
    (topologicalKrullDim_spec_awayPoly_le_one K P₁)
    ((DerivedCategory.Plus.singleFunctor _ 0).obj (asSheafModN 3 g₁)) ((D' : ℤ) + 2)
    (fun q hq => hVan_ge q (by omega))
    (fun p _ => (compactlySupportedCohomologyGroup.{0, 0} K gB₁ jc₁ (ZMod 3) p).map_isZero
      ((DerivedCategory.Plus.singleFunctor _ 0).map_isZero (hVan_ge ((D' : ℤ) + 2) le_rfl)))
    hSub i hge

/-- Aligned core wrapper for Theorem B2 (`D' → D' + 1`, `1 ≤ D'`). -/
private theorem isZero_asHcMod3_step_B2_aligned {D' : ℕ} (hD' : 1 ≤ D')
    (IH_B1 : ∀ (Ω : Type) [Field Ω] [CharP Ω 2] [IsAlgClosed Ω] {K_hyp M : ℕ}
      (C : ClusterArrangement Ω D' K_hyp M),
      C.IsMDS → C.IsGAP → D' ≤ C.activeClusters.card →
      ∀ i : ℤ, i ≠ D' → IsZero (asHcMod3 Ω D' C.prodPoly C.phaseElem i))
    (IH_B2 : ∀ (Ω : Type) [Field Ω] [CharP Ω 2] [IsAlgClosed Ω] {K_hyp M : ℕ}
      (C : ClusterArrangement Ω D' K_hyp M),
      C.IsMDS → D' - 1 ≤ C.activeClusters.card →
      ∀ i : ℤ, i ≠ D' → i ≠ (D' : ℤ) + 1 → IsZero (asHcMod3 Ω D' C.prodPoly C.phaseElem i))
    {K : Type} [Field K] [CharP K 2] [IsAlgClosed K] {K_hyp M : ℕ}
    (C₁ : ClusterArrangement K (D' + 1) K_hyp M) (hMDS₁ : C₁.IsMDS)
    (hact₁ : D' ≤ C₁.activeClusters.card)
    (hMDS_fib : ∀ S : Finset (Fin M), S.card ≤ D' →
      LinearIndependent K (fun m : S => fun r : Fin D' => C₁.normal m.1 r.succ))
    (i : ℤ) (hi1 : i ≠ ((D' + 1 : ℕ) : ℤ)) (hi2 : i ≠ ((D' + 1 : ℕ) : ℤ) + 1) :
    IsZero (asHcMod3 K (D' + 1) C₁.prodPoly C₁.phaseElem i) := by
  by_cases hlt : i < ((D' + 1 : ℕ) : ℤ)
  · exact isZero_asHcMod3_of_lt C₁.toAffineHyperplaneArrangement
      (clusterArrangement_prodPoly_ne_zero C₁) i hlt
  have hprod1 : C₁.prodPoly = C₁.prodPoly * Polynomial.aeval (MvPolynomial.X 0) (1 : Polynomial K) := by
    simp
  let g₁ := localizationAwayCongr (k := K) hprod1 C₁.phaseElem
  obtain ⟨eHc_tr⟩ := nonempty_asHcMod3_iso_of_algEquiv C₁.phaseElem g₁
    (localizationAwayCongr (k := K) hprod1) rfl i
  exact (@isZero_asHcMod3_step_B2_aligned_core D' hD' IH_B1 IH_B2 K _ _ _ K_hyp M C₁ hMDS₁ hact₁
    hMDS_fib hprod1 (algebraZMod2OfChar2 K _) i (by omega)).of_iso eHc_tr

/-- **Inductive step for Theorem B2 (`D' → D' + 1`, `1 ≤ D'`)**: uses ONLY `IH_B1(D')` and
`IH_B2(D')` via subspace avoidance + first-coordinate projection to `𝔸¹_K`! -/
private theorem isZero_asHcMod3_step_B2 {D' : ℕ} (hD' : 1 ≤ D')
    (IH_B1 : ∀ (Ω : Type) [Field Ω] [CharP Ω 2] [IsAlgClosed Ω] {K_hyp M : ℕ}
      (C : ClusterArrangement Ω D' K_hyp M),
      C.IsMDS → C.IsGAP → D' ≤ C.activeClusters.card →
      ∀ i : ℤ, i ≠ D' → IsZero (asHcMod3 Ω D' C.prodPoly C.phaseElem i))
    (IH_B2 : ∀ (Ω : Type) [Field Ω] [CharP Ω 2] [IsAlgClosed Ω] {K_hyp M : ℕ}
      (C : ClusterArrangement Ω D' K_hyp M),
      C.IsMDS → D' - 1 ≤ C.activeClusters.card →
      ∀ i : ℤ, i ≠ D' → i ≠ (D' : ℤ) + 1 → IsZero (asHcMod3 Ω D' C.prodPoly C.phaseElem i))
    {K : Type} [Field K] [CharP K 2] [IsAlgClosed K] {K_hyp M : ℕ}
    (C : ClusterArrangement K (D' + 1) K_hyp M) (hMDS : C.IsMDS)
    (hact : D' ≤ C.activeClusters.card)
    (i : ℤ) (hi1 : i ≠ ((D' + 1 : ℕ) : ℤ)) (hi2 : i ≠ ((D' + 1 : ℕ) : ℤ) + 1) :
    IsZero (asHcMod3 K (D' + 1) C.prodPoly C.phaseElem i) := by
  obtain ⟨T, hMDS₁, hact₁, hMDS_fib⟩ := exists_mds_firstCoord_align C hMDS hact
  obtain ⟨eHc⟩ := nonempty_asHcMod3_iso_of_algEquiv C.phaseElem (C.affineTransform T 0).phaseElem
    (C.toAffineHyperplaneArrangement.affineTransformEquiv T 0)
    (C.toAffineHyperplaneArrangement.affineTransformEquiv_phaseElem T 0) i
  exact (isZero_asHcMod3_step_B2_aligned hD' IH_B1 IH_B2 (C.affineTransform T 0) hMDS₁ hact₁
    hMDS_fib i hi1 hi2).of_iso eHc

/-- **Simple pole of `C.clusterBasePhase m₀`** at `t₀ = -b` whenever `C.clusterResidueAt m₀ b ≠ 0`. -/
private lemma exists_simplePole_clusterBasePhase {K : Type} [Field K] {D K_hyp M : ℕ}
    (C : ClusterArrangement K D K_hyp M) (m₀ : Fin M) (b : K)
    (hb : C.clusterResidueAt m₀ b ≠ 0) :
    ∃ (c u : Polynomial K),
      Polynomial.eval (-b) c ≠ 0 ∧ Polynomial.eval (-b) u ≠ 0 ∧
      algebraMap (Polynomial K) (C.clusterBaseRing m₀) ((Polynomial.X - Polynomial.C (-b)) * c) *
          C.clusterBasePhase m₀ =
        algebraMap (Polynomial K) (C.clusterBaseRing m₀) u := by
  classical
  let S := Finset.univ.filter (fun j : Fin K_hyp => C.cluster j = m₀)
  let S₀ := Finset.univ.filter (fun j : Fin K_hyp => C.cluster j = m₀ ∧ C.const j = b)
  let S₁ := Finset.univ.filter (fun j : Fin K_hyp => C.cluster j = m₀ ∧ C.const j ≠ b)
  let π : Polynomial K := Polynomial.X - Polynomial.C (-b)
  have hπ_eq : π = Polynomial.X + Polynomial.C b := by
    simp [π, sub_eq_add_neg]
  let c : Polynomial K := ∏ j ∈ S₁, (Polynomial.X + Polynomial.C (C.const j))
  have hc_eval : Polynomial.eval (-b) c ≠ 0 := by
    rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
    intro j hj
    have hcb : C.const j ≠ b := (Finset.mem_filter.mp hj).2.2
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    intro h0
    exact hcb (by linear_combination h0)
  let h_rem : Polynomial K :=
    ∑ j ∈ S₁, Polynomial.C (C.coeff j) *
      ∏ r ∈ S₁.erase j, (Polynomial.X + Polynomial.C (C.const r))
  let u : Polynomial K := Polynomial.C (C.clusterResidueAt m₀ b) * c + π * h_rem
  have hu_eval : Polynomial.eval (-b) u ≠ 0 := by
    simp only [u, π, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X, sub_self, zero_mul, add_zero]
    exact mul_ne_zero hb hc_eval
  refine ⟨c, u, hc_eval, hu_eval, ?_⟩
  let ι := algebraMap (Polynomial K) (C.clusterBaseRing m₀)
  have hS_disj : Disjoint S₀ S₁ := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.2 h1.2
  have hS_union : S = S₀ ∪ S₁ := by
    ext j
    simp only [S, S₀, S₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hcb : C.const j = b <;> simp [hcb]
  have hinv_cancel : ∀ (j : S),
      ι (Polynomial.X + Polynomial.C (C.const j.1)) *
        (↑(isUnit_of_dvd_unit
          (map_dvd ι (Finset.dvd_prod_of_mem
            (fun r : Fin K_hyp => Polynomial.X + Polynomial.C (C.const r)) j.2))
          (IsLocalization.Away.algebraMap_isUnit (C.clusterBasePoly m₀))).unit⁻¹ :
            C.clusterBaseRing m₀) = 1 := fun j =>
    (isUnit_of_dvd_unit
      (map_dvd ι (Finset.dvd_prod_of_mem
        (fun r : Fin K_hyp => Polynomial.X + Polynomial.C (C.const r)) j.2))
      (IsLocalization.Away.algebraMap_isUnit (C.clusterBasePoly m₀))).unit.mul_inv
  unfold ClusterArrangement.clusterBasePhase
  dsimp only
  rw [Finset.mul_sum]
  let termFn : Fin K_hyp → C.clusterBaseRing m₀ := fun j =>
    if hj : j ∈ S then
      ι (π * c) * (ι (Polynomial.C (C.coeff j)) *
        ↑(isUnit_of_dvd_unit
          (map_dvd ι (Finset.dvd_prod_of_mem
            (fun r : Fin K_hyp => Polynomial.X + Polynomial.C (C.const r)) hj))
          (IsLocalization.Away.algebraMap_isUnit (C.clusterBasePoly m₀))).unit⁻¹)
    else 0
  have hsum_dite :
      ∑ j ∈ S.attach,
        ι (π * c) * (ι (Polynomial.C (C.coeff j.1)) *
          ↑(isUnit_of_dvd_unit
            (map_dvd ι (Finset.dvd_prod_of_mem
              (fun r : Fin K_hyp => Polynomial.X + Polynomial.C (C.const r)) j.2))
            (IsLocalization.Away.algebraMap_isUnit (C.clusterBasePoly m₀))).unit⁻¹) =
      ∑ j ∈ S, termFn j := by
    rw [← Finset.sum_attach S termFn]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [termFn, dite_eq_left j.2]
  rw [hsum_dite, hS_union, Finset.sum_union hS_disj]
  have hS₀_sub : S₀ ⊆ S := fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.1⟩
  have hS₁_sub : S₁ ⊆ S := fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.1⟩
  have hpart0 : ∑ j ∈ S₀, termFn j = ι (Polynomial.C (C.clusterResidueAt m₀ b) * c) := by
    have hterm : ∀ j ∈ S₀, termFn j = ι (Polynomial.C (C.coeff j) * c) := fun j hj => by
      have hjS : j ∈ S := hS₀_sub hj
      have hcb : C.const j = b := (Finset.mem_filter.mp hj).2.2
      have hπ_const : π = Polynomial.X + Polynomial.C (C.const j) := by rw [hcb, hπ_eq]
      have hcan : ι π * (↑(isUnit_of_dvd_unit
          (map_dvd ι (Finset.dvd_prod_of_mem
            (fun r : Fin K_hyp => Polynomial.X + Polynomial.C (C.const r)) hjS))
          (IsLocalization.Away.algebraMap_isUnit (C.clusterBasePoly m₀))).unit⁻¹ :
            C.clusterBaseRing m₀) = 1 := by
        rw [hπ_const]
        exact hinv_cancel ⟨j, hjS⟩
      simp only [termFn, dite_eq_left hjS, map_mul]
      linear_combination (ι c * ι (Polynomial.C (C.coeff j))) * hcan
    rw [Finset.sum_congr rfl hterm, ← map_sum]
    congr 1
    simp only [← Finset.sum_mul, ← map_sum, ClusterArrangement.clusterResidueAt, S₀]
  have hpart1 : ∑ j ∈ S₁, termFn j = ι (π * h_rem) := by
    have hterm : ∀ j ∈ S₁, termFn j = ι (π * (Polynomial.C (C.coeff j) *
        ∏ r ∈ S₁.erase j, (Polynomial.X + Polynomial.C (C.const r)))) := fun j hj => by
      have hjS : j ∈ S := hS₁_sub hj
      have hcan := hinv_cancel ⟨j, hjS⟩
      have hc_eq : c = (Polynomial.X + Polynomial.C (C.const j)) *
          ∏ r ∈ S₁.erase j, (Polynomial.X + Polynomial.C (C.const r)) :=
        (Finset.mul_prod_erase S₁ (fun r => Polynomial.X + Polynomial.C (C.const r)) hj).symm
      simp only [termFn, dite_eq_left hjS]
      rw [hc_eq]
      simp only [map_mul]
      linear_combination (ι π * ι (Polynomial.C (C.coeff j)) *
        ι (∏ r ∈ S₁.erase j, (Polynomial.X + Polynomial.C (C.const r)))) * hcan
    rw [Finset.sum_congr rfl hterm, ← map_sum, ← Finset.mul_sum]
  rw [hpart0, hpart1, ← map_add]

attribute [local instance] SmallEtale.hasWeakSheafify_over_moduleCat_ring
  SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring in
/-- **Generic lisseness of `H^q(R(alignedRemProj C m₀)_! (ℒ_{alignedRemPhase}[0]))`** on a
nonempty open `U ⊆ Spec (C.clusterBaseRing m₀)`, via Stacks 0GL0 (`ConstructibilityUnconditional`). -/
private lemma exists_open_locallyConstant_alignedRem_homology
    (K : Type) [Field K] [CharP K 2]
    (B : BigEtaleSite.{0}) (hA : B.Contains (Spec (.of (Polynomial K))))
    {D' K_hyp M : ℕ} (C : ClusterArrangement K (D' + 1) K_hyp M) (m₀ : Fin M) (q : ℤ) :
    let _ : Algebra (ZMod 2) (alignedRemRing C m₀) := algebraZMod2OfChar2 K _
    let ι₀ : Spec (.of (C.clusterBaseRing m₀)) ⟶ Spec (.of (Polynomial K)) :=
      Spec.map (CommRingCat.ofHom (algebraMap (Polynomial K) (C.clusterBaseRing m₀)))
    ∃ (U : (Spec (.of (C.clusterBaseRing m₀))).Opens) (_ : Nonempty U),
      Stacks.ConstantSheaf.IsLocallyConstantWith (ZMod 3) U.toScheme.smallEtaleTopology
        (fun E => Module.Finite (ZMod 3) E)
        ((etaleModuleInverseImage.{0, 0} (ZMod 3) (U.ι ≫ ι₀)).obj
          ((DerivedCategory.Plus.homologyFunctor _ q).obj
            ((derivedLowerShriek.{0, 0} (alignedRemProj C m₀)
                (alignedRemCompactification C m₀) (ZMod 3)).obj
              ((DerivedCategory.Plus.singleFunctor _ 0).obj
                (asSheafModN 3 (alignedRemPhase C m₀)))))) := by
  let _ : Algebra (ZMod 2) (alignedRemRing C m₀) := algebraZMod2OfChar2 K _
  let Y_sch : Scheme.{0} := Spec (.of (Polynomial K))
  let X_sch : Scheme.{0} := Spec (.of (alignedRemRing C m₀))
  let B₀ : Scheme.{0} := Spec (.of (C.clusterBaseRing m₀))
  let ι₀ : B₀ ⟶ Y_sch :=
    Spec.map (CommRingCat.ofHom (algebraMap (Polynomial K) (C.clusterBaseRing m₀)))
  have : IsProper (projToSpecCoeff (Polynomial K) D') :=
    Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff (Polynomial K) D'
  have hLFT : LocallyOfFiniteType (alignedRemProj C m₀) := by
    rw [← alignedRemImm_comp_proj C m₀]
    infer_instance
  have hLFP : LocallyOfFinitePresentation (alignedRemProj C m₀) := inferInstance
  have hSep : IsSeparated (alignedRemProj C m₀) := inferInstance
  have hQC : QuasiCompact (alignedRemProj C m₀) := inferInstance
  have hX_B : B.Contains X_sch :=
    Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact (alignedRemProj C m₀) hA
  let Y_B : B.Scheme := ⟨Y_sch, hA⟩
  let X_B : B.Scheme := ⟨X_sch, hX_B⟩
  have hF_constr : IsBigSiteConstructibleEtaleModule B X_B (ZMod 3)
      (asSheafModN 3 (alignedRemPhase C m₀)) := by
    let := SmallEtale.hasSheafify_moduleCat.{0, 0, 0} B X_B (ZMod 3)
    exact isConstructibleModuleSheaf_of_isFiniteTypeLocallyConstant B X_B (ZMod 3) _
      ((SmallEtale.isFiniteTypeLocallyConstant_sheafEquiv_inverse_iff B X_B (ZMod 3) _).mpr
        (isFiniteTypeLocallyConstant_asSheafModN3 (alignedRemPhase C m₀)))
  have hF_tor : IsTorsionEtaleModule (ZMod 3) X_sch (asSheafModN 3 (alignedRemPhase C m₀)) :=
    isTorsionEtaleModule_of_nsmul_id_eq_zero_typeZero (asSheafModN 3 (alignedRemPhase C m₀))
      3 (by decide) (three_nsmul_id_etaleModules _)
  let M_sh : EtaleModules.{0, 0} (ZMod 3) Y_sch :=
    (DerivedCategory.Plus.homologyFunctor _ q).obj
      ((derivedLowerShriek.{0, 0} (alignedRemProj C m₀)
          (alignedRemCompactification C m₀) (ZMod 3)).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj
          (asSheafModN 3 (alignedRemPhase C m₀))))
  have hM_constr : IsBigSiteConstructibleEtaleModule B Y_B (ZMod 3) M_sh :=
    (isConstructibleEtaleModule_homology_derivedLowerShriek_of_isConstructible B
      (X := X_B) (Y := Y_B) (alignedRemProj C m₀) (alignedRemCompactification C m₀) (ZMod 3)).1
      ((DerivedCategory.Plus.singleFunctor _ 0).obj (asSheafModN 3 (alignedRemPhase C m₀)))
      (fun n => ⟨isConstructibleEtaleModule_homology_singleFunctor hF_constr n,
        isTorsionEtaleModule_homology_singleFunctor hF_tor n⟩) q
  let η : Y_sch := ⟨⊥, Ideal.isPrime_bot⟩
  have hη : η ∈ genericPoints Y_sch := by
    change closure ({(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (Polynomial K))} :
      Set (PrimeSpectrum (Polynomial K))) ∈ irreducibleComponents (PrimeSpectrum (Polynomial K))
    rw [PrimeSpectrum.closure_singleton]
    change PrimeSpectrum.zeroLocus ((⊥ : Ideal (Polynomial K)) : Set (Polynomial K)) ∈
      irreducibleComponents (PrimeSpectrum (Polynomial K))
    rw [PrimeSpectrum.zeroLocus_bot]
    exact ⟨IrreducibleSpace.isIrreducible_univ (PrimeSpectrum (Polynomial K)),
      fun _ _ _ => Set.subset_univ _⟩
  obtain ⟨O, o, ho_open, hηO, ho_lc⟩ :=
    exists_isOpenImmersion_isFiniteTypeLocallyConstant_of_isConstructibleEtaleModule B Y_B M_sh
      hM_constr hη
  have : IsOpenImmersion (B.inclusion.map o) := ho_open
  let U : B₀.Opens :=
    ⟨ι₀.base ⁻¹' Set.range (B.inclusion.map o).base,
      (B.inclusion.map o).isOpenEmbedding.isOpen_range.preimage ι₀.continuous⟩
  have hbase_ne : C.clusterBasePoly m₀ ≠ 0 := by
    unfold ClusterArrangement.clusterBasePoly
    exact Finset.prod_ne_zero_iff.mpr fun j _ =>
      by simpa [sub_eq_add_neg] using Polynomial.X_sub_C_ne_zero (-C.const j)
  have hB₀_dom : IsDomain (C.clusterBaseRing m₀) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (C.clusterBaseRing m₀)
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hbase_ne))
  have hU_ne : Nonempty U := by
    refine ⟨⟨⟨⊥, Ideal.isPrime_bot⟩, ?_⟩⟩
    have hmap_bot : ι₀.base (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (C.clusterBaseRing m₀)) = η :=
      PrimeSpectrum.ext (Ideal.comap_bot_of_injective _
        (IsLocalization.injective (C.clusterBaseRing m₀)
          (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hbase_ne))))
    change ι₀.base ⟨⊥, Ideal.isPrime_bot⟩ ∈ Set.range (B.inclusion.map o).base
    rw [hmap_bot]
    exact hηO
  have hrange : Set.range (U.ι ≫ ι₀).base ⊆ Set.range (B.inclusion.map o).base := by
    rintro _ ⟨u, rfl⟩
    exact u.2
  let v : U.toScheme ⟶ O.obj := IsOpenImmersion.lift (B.inclusion.map o) (U.ι ≫ ι₀) hrange
  have hv : v ≫ B.inclusion.map o = U.ι ≫ ι₀ :=
    IsOpenImmersion.lift_fac (B.inclusion.map o) (U.ι ≫ ι₀) hrange
  have ho_fin : Stacks.ConstantSheaf.IsLocallyConstantWith (ZMod 3) O.obj.smallEtaleTopology
      (fun E => Module.Finite (ZMod 3) E)
      ((etaleModuleInverseImage.{0, 0} (ZMod 3) (B.inclusion.map o)).obj M_sh) :=
    isLocallyConstantWith_of_imp (ZMod 3) (fun _ h => (ModuleCat.isFG_iff _).mp h) ho_lc
  have hv_fin : Stacks.ConstantSheaf.IsLocallyConstantWith (ZMod 3) U.toScheme.smallEtaleTopology
      (fun E => Module.Finite (ZMod 3) E)
      ((etaleModuleInverseImage.{0, 0} (ZMod 3) v).obj
        ((etaleModuleInverseImage.{0, 0} (ZMod 3) (B.inclusion.map o)).obj M_sh)) :=
    isLocallyConstantWith_inverseImage (ZMod 3) _ v ho_fin
  let eComp : (etaleModuleInverseImage.{0, 0} (ZMod 3) v).obj
        ((etaleModuleInverseImage.{0, 0} (ZMod 3) (B.inclusion.map o)).obj M_sh) ≅
      (etaleModuleInverseImage.{0, 0} (ZMod 3) (U.ι ≫ ι₀)).obj M_sh :=
    ((etaleModuleInverseImageCompIso.{0, 0} (ZMod 3) v (B.inclusion.map o)).app M_sh).symm ≪≫
      eqToIso (congrArg (fun f => (etaleModuleInverseImage.{0, 0} (ZMod 3) f).obj M_sh) hv)
  refine ⟨U, hU_ne, ?_⟩
  exact isLocallyConstantWith_of_iso (ZMod 3) _ eComp hv_fin

attribute [local instance] Sheaf.monoidalCategory isMonoidal_W_etaleModules in
/-- **Projection formula + base change for `clusterProj`**: on `B₀ = Spec (C.clusterBaseRing m₀)`,
`H^q(Rf_! (ℒ_{g_alg}[0])) ≅ ι₀⁻¹ H^q(R(alignedRemProj C m₀)_! (ℒ_{alignedRemPhase}[0])) ⊗ ℒ_{base}`! -/
private lemma nonempty_homology_clusterProj_iso_pullback_alignedRem_tensor_base
    (K : Type) [Field K] [CharP K 2] {D' K_hyp M : ℕ}
    (C : ClusterArrangement K (D' + 1) K_hyp M) (m₀ : Fin M) (q : ℤ) :
    let A_alg := Localization.Away (C.alignedRemPoly m₀ *
      Polynomial.aeval (MvPolynomial.X 0) (C.clusterBasePoly m₀))
    let _ : Algebra (ZMod 2) A_alg := algebraZMod2OfChar2 K A_alg
    let _ : Algebra (ZMod 2) (alignedRemRing C m₀) := algebraZMod2OfChar2 K _
    let _ : Algebra (ZMod 2) (C.clusterBaseRing m₀) := algebraZMod2OfChar2 K _
    let f : Spec (.of A_alg) ⟶ Spec (.of (C.clusterBaseRing m₀)) :=
      Spec.map (CommRingCat.ofHom
        (firstCoordProjAlgHom (C.clusterBasePoly m₀) (C.alignedRemPoly m₀)).toRingHom)
    let ι₀ : Spec (.of (C.clusterBaseRing m₀)) ⟶ Spec (.of (Polynomial K)) :=
      Spec.map (CommRingCat.ofHom (algebraMap (Polynomial K) (C.clusterBaseRing m₀)))
    let g_alg : A_alg := C.clusterAlignEquiv m₀ C.phaseElem
    Nonempty ((DerivedCategory.Plus.homologyFunctor _ q).obj
        ((derivedLowerShriek.{0, 0} f
            (firstCoordProjCompactification K (C.clusterBasePoly m₀) (C.alignedRemPoly m₀))
            (ZMod 3)).obj
          ((DerivedCategory.Plus.singleFunctor _ 0).obj (asSheafModN 3 g_alg))) ≅
      (etaleModuleInverseImage.{0, 0} (ZMod 3) ι₀).obj
          ((DerivedCategory.Plus.homologyFunctor _ q).obj
            ((derivedLowerShriek.{0, 0} (alignedRemProj C m₀)
                (alignedRemCompactification C m₀) (ZMod 3)).obj
              ((DerivedCategory.Plus.singleFunctor _ 0).obj
                (asSheafModN 3 (alignedRemPhase C m₀))))) ⊗
        asSheafModN 3 (C.clusterBasePhase m₀)) := by
  intro A_alg _ _ _ f ι₀ g_alg
  let B₀ : Scheme.{0} := Spec (.of (C.clusterBaseRing m₀))
  let jf := firstCoordProjCompactification K (C.clusterBasePoly m₀) (C.alignedRemPoly m₀)
  -- Step 1: Build `remToAlg : alignedRemRing C m₀ →ₐ[K] A_alg` and the pullback square over `Spec K[t]`.
  let remToAlg : alignedRemRing C m₀ →ₐ[K] A_alg :=
    IsLocalization.Away.liftAlgHom (S := alignedRemRing C m₀) (C.alignedRemPoly m₀)
      (f := IsScalarTower.toAlgHom K (MvPolynomial (Fin (D' + 1)) K) A_alg)
      (by
        change IsUnit (algebraMap (MvPolynomial (Fin (D' + 1)) K) A_alg (C.alignedRemPoly m₀))
        exact isUnit_of_dvd_unit (map_dvd _ (dvd_mul_right _ _))
          (IsLocalization.Away.algebraMap_isUnit
            (C.alignedRemPoly m₀ * Polynomial.aeval (MvPolynomial.X 0) (C.clusterBasePoly m₀))))
  let j_rem : Spec (.of A_alg) ⟶ Spec (.of (alignedRemRing C m₀)) :=
    Spec.map (CommRingCat.ofHom remToAlg.toRingHom)
  have hPush : IsPushout
      (CommRingCat.ofHom (alignedRemProjAlgHom C m₀).toRingHom)
      (CommRingCat.ofHom (algebraMap (Polynomial K) (C.clusterBaseRing m₀)))
      (CommRingCat.ofHom remToAlg.toRingHom)
      (CommRingCat.ofHom
        (firstCoordProjAlgHom (C.clusterBasePoly m₀) (C.alignedRemPoly m₀)).toRingHom) := by
    have hw : CommRingCat.ofHom (alignedRemProjAlgHom C m₀).toRingHom ≫
          CommRingCat.ofHom remToAlg.toRingHom =
        CommRingCat.ofHom (algebraMap (Polynomial K) (C.clusterBaseRing m₀)) ≫
          CommRingCat.ofHom
            (firstCoordProjAlgHom (C.clusterBasePoly m₀) (C.alignedRemPoly m₀)).toRingHom := by
      refine CommRingCat.hom_ext (RingHom.ext fun p => ?_)
      change remToAlg (alignedRemProjAlgHom C m₀ p) =
        firstCoordProjAlgHom (C.clusterBasePoly m₀) (C.alignedRemPoly m₀)
          (algebraMap (Polynomial K) (C.clusterBaseRing m₀) p)
      rw [firstCoordProjAlgHom_algebraMap]
      change remToAlg (algebraMap (MvPolynomial (Fin (D' + 1)) K) (alignedRemRing C m₀)
        (Polynomial.aeval (MvPolynomial.X 0) p)) = _
      simp [remToAlg]
      rfl
    let hs_unit (s : PushoutCocone (CommRingCat.ofHom (alignedRemProjAlgHom C m₀).toRingHom)
        (CommRingCat.ofHom (algebraMap (Polynomial K) (C.clusterBaseRing m₀)))) :
        IsUnit ((s.inl.hom.comp (algebraMap (MvPolynomial (Fin (D' + 1)) K) (alignedRemRing C m₀)))
          (C.alignedRemPoly m₀ * Polynomial.aeval (MvPolynomial.X 0) (C.clusterBasePoly m₀))) := by
      rw [map_mul]
      refine IsUnit.mul ?_ ?_
      · exact (IsLocalization.Away.algebraMap_isUnit (S := alignedRemRing C m₀)
          (C.alignedRemPoly m₀)).map s.inl.hom
      · have hcomm : s.inl.hom (alignedRemProjAlgHom C m₀ (C.clusterBasePoly m₀)) =
            s.inr.hom (algebraMap (Polynomial K) (C.clusterBaseRing m₀) (C.clusterBasePoly m₀)) :=
          congrArg (fun φ => φ.hom (C.clusterBasePoly m₀)) s.condition
        change IsUnit (s.inl.hom (alignedRemProjAlgHom C m₀ (C.clusterBasePoly m₀)))
        rw [hcomm]
        exact (IsLocalization.Away.algebraMap_isUnit (S := C.clusterBaseRing m₀)
          (C.clusterBasePoly m₀)).map s.inr.hom
    refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk hw
      (fun s => CommRingCat.ofHom (IsLocalization.Away.lift
        (C.alignedRemPoly m₀ * Polynomial.aeval (MvPolynomial.X 0) (C.clusterBasePoly m₀))
        (g := s.inl.hom.comp (algebraMap (MvPolynomial (Fin (D' + 1)) K) (alignedRemRing C m₀)))
        (hs_unit s)))
      (fun s => by
        refine CommRingCat.hom_ext (IsLocalization.ringHom_ext (Submonoid.powers (C.alignedRemPoly m₀)) ?_)
        refine RingHom.ext fun p => ?_
        change IsLocalization.Away.lift _ (hs_unit s)
            (remToAlg (algebraMap (MvPolynomial (Fin (D' + 1)) K) (alignedRemRing C m₀) p)) = _
        have h1 : remToAlg (algebraMap (MvPolynomial (Fin (D' + 1)) K) (alignedRemRing C m₀) p) =
            algebraMap (MvPolynomial (Fin (D' + 1)) K) A_alg p := by simp [remToAlg]
        rw [h1, IsLocalization.Away.lift_eq])
      (fun s => by
        refine CommRingCat.hom_ext (IsLocalization.ringHom_ext (Submonoid.powers (C.clusterBasePoly m₀)) ?_)
        refine RingHom.ext fun p => ?_
        change IsLocalization.Away.lift _ (hs_unit s)
            (firstCoordProjAlgHom (C.clusterBasePoly m₀) (C.alignedRemPoly m₀)
              (algebraMap (Polynomial K) (C.clusterBaseRing m₀) p)) = _
        rw [firstCoordProjAlgHom_algebraMap, IsLocalization.Away.lift_eq]
        exact congrArg (fun φ => φ.hom p) s.condition)
      (fun s m hm1 _ => by
        refine CommRingCat.hom_ext (IsLocalization.ringHom_ext
          (Submonoid.powers (C.alignedRemPoly m₀ *
            Polynomial.aeval (MvPolynomial.X 0) (C.clusterBasePoly m₀))) ?_)
        refine RingHom.ext fun p => ?_
        change m.hom (algebraMap (MvPolynomial (Fin (D' + 1)) K) A_alg p) =
          IsLocalization.Away.lift _ (hs_unit s) (algebraMap (MvPolynomial (Fin (D' + 1)) K) A_alg p)
        rw [IsLocalization.Away.lift_eq]
        have h1 : remToAlg (algebraMap (MvPolynomial (Fin (D' + 1)) K) (alignedRemRing C m₀) p) =
            algebraMap (MvPolynomial (Fin (D' + 1)) K) A_alg p := by simp [remToAlg]
        rw [← h1]
        exact congrArg (fun φ => φ.hom (algebraMap (MvPolynomial (Fin (D' + 1)) K)
          (alignedRemRing C m₀) p)) hm1))
  have hsq : IsPullback j_rem f (alignedRemProj C m₀) ι₀ :=
    isPullback_SpecMap_of_isPushout _ _ _ _ hPush
  -- Step 2: Phase splitting `g_alg = remToAlg (alignedRemPhase C m₀) + firstCoordProjAlgHom (clusterBasePhase m₀)`.
  have hg_split : g_alg = remToAlg (alignedRemPhase C m₀) +
      firstCoordProjAlgHom (C.clusterBasePoly m₀) (C.alignedRemPoly m₀) (C.clusterBasePhase m₀) := by
    have h1 := congrArg (C.clusterAlignEquiv m₀) (C.phaseElem_eq_clusterBase_add_rem m₀)
    rw [map_add] at h1
    rw [add_comm ((C.clusterAlignEquiv m₀) ((C.clusterProjAlgHom m₀) (C.clusterBasePhase m₀)))] at h1
    change g_alg = _ at h1
    rw [h1]
    congr 1
    · have h2 : C.clusterAlignEquiv m₀
          (C.toAffineHyperplaneArrangement.phaseSubset (C.remFinset m₀)) =
          remToAlg (alignedRemPhase C m₀) := by
        unfold AffineHyperplaneArrangement.phaseSubset alignedRemPhase
        rw [← Finset.sum_attach (C.remFinset m₀), map_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, map_mul]
        have hC : C.clusterAlignEquiv m₀
              (algebraMap (MvPolynomial (Fin (D' + 1)) K) C.complementRing (MvPolynomial.C (C.coeff j.1))) =
            remToAlg (algebraMap (MvPolynomial (Fin (D' + 1)) K) (alignedRemRing C m₀)
              (MvPolynomial.C ((C.alignClusterToZero m₀).coeff j.1))) := by
          rw [C.clusterAlignEquiv_algebraMap, mvPolyAffineEquiv_apply, mvPolyAffineHom_C]
          simp [remToAlg, ClusterArrangement.alignClusterToZero, ClusterArrangement.affineTransform,
            AffineHyperplaneArrangement.affinePullback]
          rfl
        rw [hC]
        refine congrArg (_ * ·) ?_
        have hlin_C : C.clusterAlignEquiv m₀
              (algebraMap (MvPolynomial (Fin (D' + 1)) K) C.complementRing (C.linearPoly j.1)) =
            algebraMap (MvPolynomial (Fin (D' + 1)) K) A_alg ((C.alignClusterToZero m₀).linearPoly j.1) := by
          rw [C.clusterAlignEquiv_algebraMap, mvPolyAffineEquiv_apply,
            C.toAffineHyperplaneArrangement.mvPolyAffineHom_linearPoly]
          rfl
        have hlin_rem : remToAlg (algebraMap (MvPolynomial (Fin (D' + 1)) K) (alignedRemRing C m₀)
              ((C.alignClusterToZero m₀).linearPoly j.1)) =
            algebraMap (MvPolynomial (Fin (D' + 1)) K) A_alg ((C.alignClusterToZero m₀).linearPoly j.1) := by
          simp [remToAlg]
        have hu_alg : IsUnit (algebraMap (MvPolynomial (Fin (D' + 1)) K) A_alg
            ((C.alignClusterToZero m₀).linearPoly j.1)) :=
          isUnit_of_dvd_unit
            (map_dvd _ ((Finset.dvd_prod_of_mem _ j.2).trans (dvd_mul_right _ _)))
            (IsLocalization.Away.algebraMap_isUnit
              (C.alignedRemPoly m₀ * Polynomial.aeval (MvPolynomial.X 0) (C.clusterBasePoly m₀)))
        have hL := map_unit_inv_eq (C.clusterAlignEquiv m₀).toRingHom hlin_C (C.linearPoly_isUnit j.1) hu_alg
        have hu_rem : IsUnit (algebraMap (MvPolynomial (Fin (D' + 1)) K) (alignedRemRing C m₀)
            ((C.alignClusterToZero m₀).linearPoly j.1)) :=
          isUnit_of_dvd_unit
            (map_dvd _ (Finset.dvd_prod_of_mem (fun r => (C.alignClusterToZero m₀).linearPoly r) j.2))
            (IsLocalization.Away.algebraMap_isUnit (C.alignedRemPoly m₀))
        have hR := map_unit_inv_eq remToAlg.toRingHom hlin_rem hu_rem hu_alg
        exact hL.trans hR.symm
      exact h2
    · exact congrArg (fun φ => φ (C.clusterBasePhase m₀)) (C.clusterAlignEquiv_comp_proj m₀)
  -- Step 3: Sheaf decomposition `asSheafModN 3 g_alg ≅ j_rem⁻¹ ℒ_rem ⊗ f⁻¹ ℒ_base`.
  have hprod_ne : C.alignedRemPoly m₀ *
      Polynomial.aeval (MvPolynomial.X 0) (C.clusterBasePoly m₀) ≠ 0 := by
    rw [← C.alignClusterToZero_prodPoly_eq m₀]
    exact clusterArrangement_prodPoly_ne_zero (C.alignClusterToZero m₀)
  have : ConnectedSpace (Spec (.of A_alg)) := ChowlaDraft.PrincipalOpenRing.connectedSpace hprod_ne
  obtain ⟨eAdd⟩ := nonempty_asSheafModN3_add_iso_tensor
    (remToAlg (alignedRemPhase C m₀))
    (firstCoordProjAlgHom (C.clusterBasePoly m₀) (C.alignedRemPoly m₀) (C.clusterBasePhase m₀))
  obtain ⟨eRem⟩ := nonempty_inverseImage_asSheafModN_iso 3 remToAlg.toRingHom
    (alignedRemPhase C m₀) (remToAlg (alignedRemPhase C m₀)) rfl
  obtain ⟨eBase⟩ := nonempty_inverseImage_asSheafModN_iso 3
    (firstCoordProjAlgHom (C.clusterBasePoly m₀) (C.alignedRemPoly m₀)).toRingHom
    (C.clusterBasePhase m₀) _ rfl
  let M_rem : EtaleModules.{0, 0} (ZMod 3) (Spec (.of A_alg)) :=
    (etaleModuleInverseImage.{0, 0} (ZMod 3) j_rem).obj (asSheafModN 3 (alignedRemPhase C m₀))
  let N_base : EtaleModules.{0, 0} (ZMod 3) B₀ := asSheafModN 3 (C.clusterBasePhase m₀)
  let eSh : asSheafModN 3 g_alg ≅ M_rem ⊗ (etaleModuleInverseImage.{0, 0} (ZMod 3) f).obj N_base :=
    eqToIso (congrArg (asSheafModN 3) hg_split) ≪≫ eAdd ≪≫ tensorIso eRem.symm eBase.symm
  -- Step 4: Projection formula for `Rf_!` + exactness of `- ⊗ N_base` + base change along `hsq`!
  have hN_lf : Stacks.ConstantSheaf.IsLocallyConstantWith (ZMod 3) B₀.smallEtaleTopology
      (fun E => Module.Free (ZMod 3) E ∧ Module.Finite (ZMod 3) E) N_base :=
    isLocallyFreeFinite_asSheafModN3 (C.clusterBasePhase m₀)
  have hf_ex := additive_preservesFiniteLimits_preservesFiniteColimits_tensorRight_inverseImage f N_base hN_lf
  have hN_ex := additive_preservesFiniteLimits_preservesFiniteColimits_tensorRight_of_isLocallyConstantWith N_base hN_lf
  have : (MonoidalCategory.tensorRight ((etaleModuleInverseImage.{0, 0} (ZMod 3) f).obj N_base)).Additive := hf_ex.1
  have : PreservesFiniteLimits (MonoidalCategory.tensorRight ((etaleModuleInverseImage.{0, 0} (ZMod 3) f).obj N_base)) := hf_ex.2.1
  have : PreservesFiniteColimits (MonoidalCategory.tensorRight ((etaleModuleInverseImage.{0, 0} (ZMod 3) f).obj N_base)) := hf_ex.2.2
  have : (MonoidalCategory.tensorRight N_base).Additive := hN_ex.1
  have : PreservesFiniteLimits (MonoidalCategory.tensorRight N_base) := hN_ex.2.1
  have : PreservesFiniteColimits (MonoidalCategory.tensorRight N_base) := hN_ex.2.2
  let e1 : (DerivedCategory.Plus.singleFunctor _ 0).obj (asSheafModN 3 g_alg) ≅
      (MonoidalCategory.tensorRight ((etaleModuleInverseImage.{0, 0} (ZMod 3) f).obj N_base)).mapDerivedCategoryPlus.obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj M_rem) :=
    (DerivedCategory.Plus.singleFunctor _ 0).mapIso eSh ≪≫
      ((Stacks.DerivedFunctor.exactMapDerivedCategoryPlusSingle
        (MonoidalCategory.tensorRight ((etaleModuleInverseImage.{0, 0} (ZMod 3) f).obj N_base)) 0).app M_rem).symm
  let e2 : (derivedLowerShriek.{0, 0} f jf (ZMod 3)).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj (asSheafModN 3 g_alg)) ≅
      (MonoidalCategory.tensorRight N_base).mapDerivedCategoryPlus.obj
        ((derivedLowerShriek.{0, 0} f jf (ZMod 3)).obj
          ((DerivedCategory.Plus.singleFunctor _ 0).obj M_rem)) :=
    (derivedLowerShriek.{0, 0} f jf (ZMod 3)).mapIso e1 ≪≫
      (derivedLowerShriekProjectionIso f jf N_base hN_lf).app
        ((DerivedCategory.Plus.singleFunctor _ 0).obj M_rem)
  let e3 : (DerivedCategory.Plus.homologyFunctor _ q).obj
        ((derivedLowerShriek.{0, 0} f jf (ZMod 3)).obj
          ((DerivedCategory.Plus.singleFunctor _ 0).obj (asSheafModN 3 g_alg))) ≅
      ((DerivedCategory.Plus.homologyFunctor _ q).obj
        ((derivedLowerShriek.{0, 0} f jf (ZMod 3)).obj
          ((DerivedCategory.Plus.singleFunctor _ 0).obj M_rem))) ⊗ N_base :=
    (DerivedCategory.Plus.homologyFunctor _ q).mapIso e2 ≪≫
      (DerivedCategory.Plus.homologyFunctor _ q).mapIso
        ((Stacks.DerivedFunctor.exactMapDerivedCategoryPlusIso
          (MonoidalCategory.tensorRight N_base)).app _) ≪≫
      (Stacks.DerivedFunctor.exactRightDerivedPlusHomologyIso
        (MonoidalCategory.tensorRight N_base) q).app _
  have : LocallyOfFiniteType f := by
    have hcomp : jf.immersion ≫ jf.toBase = f := Over.w jf.obj.hom
    have : IsOpenImmersion jf.immersion := jf.property.1
    have : IsProper jf.toBase := jf.property.2
    rw [← hcomp]; infer_instance
  have : IsSeparated f := inferInstance
  have : QuasiCompact f := inferInstance
  obtain ⟨eBC⟩ := nonempty_homology_derivedLowerShriek_baseChange_iso hsq
    (alignedRemCompactification C m₀) jf (asSheafModN 3 (alignedRemPhase C m₀)) q
  exact ⟨e3 ≪≫ whiskerRightIso eBC N_base⟩

/-- Geometric fibre cluster arrangement over `ρ : C.clusterBaseRing m₀ →+* Ω` for Theorem B1's
active-cluster projection. -/
private noncomputable def step_B1_mkFibre {K : Type} [Field K] {D' K_hyp M : ℕ} (hD' : 1 ≤ D')
    (C : ClusterArrangement K (D' + 1) K_hyp M) (hMDS : C.IsMDS) (m₀ : Fin M)
    (Ω : Type) [Field Ω] (ρ : C.clusterBaseRing m₀ →+* Ω) :
    ClusterArrangement Ω D' (C.remFinset m₀).card (M - 1) :=
  let C' := C.alignClusterToZero m₀
  let φ : K →+* Ω := ρ.comp (algebraMap K (C.clusterBaseRing m₀))
  let t_Ω : Ω := ρ (algebraMap (Polynomial K) (C.clusterBaseRing m₀) Polynomial.X)
  { lin := fun j' r => φ (C'.lin (C.remEquiv m₀ j').1 r.succ)
    const := fun j' => φ (C'.lin (C.remEquiv m₀ j').1 0) * t_Ω + φ (C.const (C.remEquiv m₀ j').1)
    coeff := fun j' => φ (C.coeff (C.remEquiv m₀ j').1)
    cluster := fun j' =>
      (ClusterArrangement.exists_otherClusterEmb_eq m₀ (C.cluster (C.remEquiv m₀ j').1)
        (Finset.mem_filter.mp (C.remEquiv m₀ j').2).2).choose
    normal := fun m' r => φ (C'.normal (ClusterArrangement.otherClusterEmb m₀ m') r.succ)
    normal_ne_zero := fun m' =>
      ((C.clusterFibre hD' hMDS m₀ 0).baseChange φ).normal_ne_zero m'
    lin_eq_normal := fun j' => funext fun r => by
      have hcl := (ClusterArrangement.exists_otherClusterEmb_eq m₀
        (C.cluster (C.remEquiv m₀ j').1)
        (Finset.mem_filter.mp (C.remEquiv m₀ j').2).2).choose_spec
      change φ (C'.lin (C.remEquiv m₀ j').1 r.succ) = _
      rw [hcl, C'.lin_eq_normal]
      rfl }

/-- Geometric fibre properties & pullback transport for Theorem B1's active-cluster projection. -/
private lemma step_B1_fibre_vanishing {K : Type} [Field K] [CharP K 2]
    {D' K_hyp M : ℕ} (hD' : 1 ≤ D') (C : ClusterArrangement K (D' + 1) K_hyp M)
    (hMDS : C.IsMDS) (hact : D' + 1 ≤ C.activeClusters.card)
    (m₀ : Fin M) (hm₀ : m₀ ∈ C.activeClusters)
    [Algebra (ZMod 2) (Localization.Away (C.alignedRemPoly m₀ *
      Polynomial.aeval (MvPolynomial.X 0) (C.clusterBasePoly m₀)))]
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] (ρ : C.clusterBaseRing m₀ →+* Ω) (q : ℤ) :
    let A_alg := Localization.Away (C.alignedRemPoly m₀ *
      Polynomial.aeval (MvPolynomial.X 0) (C.clusterBasePoly m₀))
    let _ : CharP Ω 2 := charP_of_injective_ringHom (ρ.comp (algebraMap K _)).injective 2
    let CF := step_B1_mkFibre hD' C hMDS m₀ Ω ρ
    let g_alg : A_alg := C.clusterAlignEquiv m₀ C.phaseElem
    let f : Spec (.of A_alg) ⟶ Spec (.of (C.clusterBaseRing m₀)) :=
      Spec.map (CommRingCat.ofHom (firstCoordProjAlgHom (C.clusterBasePoly m₀) (C.alignedRemPoly m₀)).toRingHom)
    CF.IsMDS ∧ D' ≤ CF.activeClusters.card ∧
    (IsZero (asHcMod3 Ω D' CF.prodPoly CF.phaseElem q) →
      ∃ (X' : Scheme.{0}) (g' : X' ⟶ Spec (.of A_alg)) (f' : X' ⟶ Spec (.of Ω))
        (_ : LocallyOfFiniteType f') (_ : QuasiCompact f') (_ : IsSeparated f')
        (_ : IsPullback g' f' f (Spec.map (CommRingCat.ofHom ρ)))
        (jf' : CompactificationOf (Over.mk f')),
        IsZero ((compactlySupportedCohomologyGroup.{0, 0} Ω f' jf' (ZMod 3) q).obj
          ((DerivedCategory.Plus.singleFunctor _ 0).obj
            ((etaleModuleInverseImage.{0, 0} (ZMod 3) g').obj (asSheafModN 3 g_alg))))) := by
  classical
  let C' := C.alignClusterToZero m₀
  let A_alg := Localization.Away (C.alignedRemPoly m₀ *
    Polynomial.aeval (MvPolynomial.X 0) (C.clusterBasePoly m₀))
  let φ : K →+* Ω := ρ.comp (algebraMap K (C.clusterBaseRing m₀))
  let t_Ω : Ω := ρ (algebraMap (Polynomial K) (C.clusterBaseRing m₀) Polynomial.X)
  let _ : CharP Ω 2 := charP_of_injective_ringHom φ.injective 2
  let CF := step_B1_mkFibre hD' C hMDS m₀ Ω ρ
  let g_alg : A_alg := C.clusterAlignEquiv m₀ C.phaseElem
  have hCF_MDS : CF.IsMDS :=
    (C.clusterFibre hD' hMDS m₀ 0).baseChange_isMDS φ (C.clusterFibre_isMDS hD' hMDS m₀ 0)
  have hCF_act : D' ≤ CF.activeClusters.card := by
    have hcard_er : D' ≤ (C.activeClusters.erase m₀).card := by
      rw [Finset.card_erase_of_mem hm₀]; omega
    have hM2 : 2 ≤ M := by
      have hle := Finset.card_le_univ C.activeClusters
      simp only [Fintype.card_fin] at hle
      omega
    refine hcard_er.trans ?_
    refine Finset.card_le_card_of_injOn
      (fun m => if hm : m = m₀ then ⟨0, by omega⟩
        else (ClusterArrangement.exists_otherClusterEmb_eq m₀ m hm).choose)
      (fun m hm => ?_) (fun m₁ hm₁ m₂ hm₂ h => ?_)
    · have hm_ne : m ≠ m₀ := (Finset.mem_erase.mp hm).1
      have hm_act : C.IsActiveCluster m :=
        (ClusterArrangement.mem_activeClusters C m).mp (Finset.mem_erase.mp hm).2
      simp only [dite_eq_right (fun h => absurd h hm_ne), Finset.mem_coe,
        ClusterArrangement.mem_activeClusters]
      let m' := (ClusterArrangement.exists_otherClusterEmb_eq m₀ m hm_ne).choose
      have hm'_eq : ClusterArrangement.otherClusterEmb m₀ m' = m :=
        (ClusterArrangement.exists_otherClusterEmb_eq m₀ m hm_ne).choose_spec
      obtain ⟨b', hb'⟩ := hm_act
      refine ⟨φ (C'.normal m 0) * t_Ω + φ b', ?_⟩
      have hres : CF.clusterResidueAt m' (φ (C'.normal m 0) * t_Ω + φ b') =
          φ (C.clusterResidueAt m b') := by
        unfold ClusterArrangement.clusterResidueAt
        rw [map_sum]
        refine Finset.sum_nbij (fun j' => (C.remEquiv m₀ j').1) ?_ ?_ ?_ ?_
        · intro j' hj'
          obtain ⟨hcl', hconst'⟩ := (Finset.mem_filter.mp hj').2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hspec := (ClusterArrangement.exists_otherClusterEmb_eq m₀
            (C.cluster (C.remEquiv m₀ j').1)
            (Finset.mem_filter.mp (C.remEquiv m₀ j').2).2).choose_spec
          have hcl : C.cluster (C.remEquiv m₀ j').1 = m := by
            rw [← hm'_eq, ← show CF.cluster j' = m' from hcl']
            exact hspec.symm
          refine ⟨hcl, ?_⟩
          have hlin0 : C'.lin (C.remEquiv m₀ j').1 0 = C'.normal m 0 := by
            rw [C'.lin_eq_normal, show C'.cluster _ = C.cluster _ from rfl, hcl]
          have hc1 : φ (C'.lin (C.remEquiv m₀ j').1 0) * t_Ω + φ (C.const (C.remEquiv m₀ j').1) =
              φ (C'.normal m 0) * t_Ω + φ b' := hconst'
          rw [hlin0] at hc1
          exact φ.injective (add_left_cancel hc1)
        · intro j₁ _ j₂ _ h; exact (C.remEquiv m₀).injective (Subtype.ext h)
        · intro j hj
          obtain ⟨hcl, hconst⟩ := (Finset.mem_filter.mp hj).2
          have hj_rem : j ∈ C.remFinset m₀ :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcl.symm ▸ hm_ne⟩
          refine ⟨(C.remEquiv m₀).symm ⟨j, hj_rem⟩, ?_, by simp⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · let j' := (C.remEquiv m₀).symm ⟨j, hj_rem⟩
            apply (ClusterArrangement.otherClusterEmb m₀).injective
            have hspec := (ClusterArrangement.exists_otherClusterEmb_eq m₀
              (C.cluster (C.remEquiv m₀ j').1)
              (Finset.mem_filter.mp (C.remEquiv m₀ j').2).2).choose_spec
            dsimp only [CF, step_B1_mkFibre]
            rw [hspec, hm'_eq]
            simpa [j'] using hcl
          · change φ (C'.lin (C.remEquiv m₀ ((C.remEquiv m₀).symm ⟨j, hj_rem⟩)).1 0) * t_Ω +
                φ (C.const (C.remEquiv m₀ ((C.remEquiv m₀).symm ⟨j, hj_rem⟩)).1) = _
            rw [Equiv.apply_symm_apply, C'.lin_eq_normal,
              show C'.cluster j = C.cluster j from rfl, hcl, hconst]
        · intro j' _; rfl
      rw [hres]
      exact fun h0 => hb' (φ.injective (h0.trans (map_zero φ).symm))
    · have h1 : m₁ ≠ m₀ := (Finset.mem_erase.mp hm₁).1
      have h2 : m₂ ≠ m₀ := (Finset.mem_erase.mp hm₂).1
      simp only [dite_eq_right (fun h0 => absurd h0 h1),
        dite_eq_right (fun h0 => absurd h0 h2)] at h
      have hc1 := (ClusterArrangement.exists_otherClusterEmb_eq m₀ m₁ h1).choose_spec
      have hc2 := (ClusterArrangement.exists_otherClusterEmb_eq m₀ m₂ h2).choose_spec
      rw [← hc1, ← hc2, h]
  refine ⟨hCF_MDS, hCF_act, fun hZ => ?_⟩
  have hprod_fib : substFirstCoord t_Ω (MvPolynomial.map φ (C.alignedRemPoly m₀)) = CF.prodPoly := by
    unfold ClusterArrangement.alignedRemPoly AffineHyperplaneArrangement.prodPoly
    rw [map_prod, map_prod]
    symm
    refine Finset.prod_nbij (fun j' => (C.remEquiv m₀ j').1)
      (fun j' _ => (C.remEquiv m₀ j').2)
      (fun j₁ _ j₂ _ h => (C.remEquiv m₀).injective (Subtype.ext h))
      (fun j hj => ⟨(C.remEquiv m₀).symm ⟨j, hj⟩, Finset.mem_univ _, by simp⟩)
      (fun j' _ => ?_)
    symm
    unfold AffineHyperplaneArrangement.linearPoly
    rw [map_add, map_sum, map_add, map_sum, Fin.sum_univ_succ]
    simp only [map_mul, MvPolynomial.map_C, MvPolynomial.map_X, substFirstCoord_C,
      substFirstCoord_X_zero, substFirstCoord_X_succ, C.alignClusterToZero_const m₀]
    dsimp only [CF, step_B1_mkFibre]
    rw [map_add MvPolynomial.C, map_mul MvPolynomial.C]
    ring
  let G_Ω := substFirstCoord t_Ω (MvPolynomial.map φ (C.alignedRemPoly m₀))
  let _ : Algebra (ZMod 2) (Localization.Away G_Ω) := algebraZMod2OfChar2 Ω _
  let _ : Algebra (ZMod 2) CF.complementRing := algebraZMod2OfChar2 Ω _
  let eF : Localization.Away G_Ω ≃ₐ[Ω] CF.complementRing := localizationAwayCongr hprod_fib
  let σ_fib : A_alg →+* Localization.Away G_Ω :=
    firstCoordGeomFibreHom (C.clusterBasePoly m₀) (C.alignedRemPoly m₀) ρ
  have hphase_fib : eF (σ_fib g_alg) =
      CF.phaseElem + algebraMap Ω CF.complementRing (ρ (C.clusterBasePhase m₀)) := by
    have h1 := congrArg (C.clusterAlignEquiv m₀) (C.phaseElem_eq_clusterBase_add_rem m₀)
    rw [map_add] at h1
    rw [add_comm ((C.clusterAlignEquiv m₀) ((C.clusterProjAlgHom m₀) (C.clusterBasePhase m₀)))] at h1
    change g_alg = _ at h1
    rw [h1, map_add, map_add]
    congr 1
    · let ψ_tot : C.complementRing →+* CF.complementRing :=
        eF.toRingHom.comp (σ_fib.comp (C.clusterAlignEquiv m₀).toRingHom)
      change ψ_tot (C.toAffineHyperplaneArrangement.phaseSubset (C.remFinset m₀)) = CF.phaseElem
      unfold AffineHyperplaneArrangement.phaseSubset AffineHyperplaneArrangement.phaseElem
      rw [map_sum]
      symm
      refine Finset.sum_nbij (fun j' => (C.remEquiv m₀ j').1)
        (fun j' _ => (C.remEquiv m₀ j').2)
        (fun j₁ _ j₂ _ h => (C.remEquiv m₀).injective (Subtype.ext h))
        (fun j hj => ⟨(C.remEquiv m₀).symm ⟨j, hj⟩, Finset.mem_univ _, by simp⟩)
        (fun j' _ => ?_)
      symm
      rw [map_mul]
      have hC : ψ_tot (algebraMap (MvPolynomial (Fin (D' + 1)) K) C.complementRing
            (MvPolynomial.C (C.coeff (C.remEquiv m₀ j').1))) =
          algebraMap (MvPolynomial (Fin D') Ω) CF.complementRing (MvPolynomial.C (CF.coeff j')) := by
        change eF (σ_fib (C.clusterAlignEquiv m₀ _)) = _
        rw [C.clusterAlignEquiv_algebraMap, mvPolyAffineEquiv_apply, mvPolyAffineHom_C,
          firstCoordGeomFibreHom_algebraMap, MvPolynomial.map_C, substFirstCoord_C,
          localizationAwayCongr_algebraMap]
        rfl
      rw [hC]
      refine congrArg (_ * ·) ?_
      have hlin : ψ_tot (algebraMap (MvPolynomial (Fin (D' + 1)) K) C.complementRing
            (C.linearPoly (C.remEquiv m₀ j').1)) =
          algebraMap (MvPolynomial (Fin D') Ω) CF.complementRing (CF.linearPoly j') := by
        change eF (σ_fib (C.clusterAlignEquiv m₀ _)) = _
        rw [C.clusterAlignEquiv_algebraMap, mvPolyAffineEquiv_apply,
          C.toAffineHyperplaneArrangement.mvPolyAffineHom_linearPoly,
          firstCoordGeomFibreHom_algebraMap, localizationAwayCongr_algebraMap]
        congr 1
        change substFirstCoord t_Ω (MvPolynomial.map φ (C'.linearPoly (C.remEquiv m₀ j').1)) = _
        unfold AffineHyperplaneArrangement.linearPoly
        rw [map_add, map_sum, map_add, map_sum, Fin.sum_univ_succ]
        simp only [map_mul, MvPolynomial.map_C, MvPolynomial.map_X, substFirstCoord_C,
          substFirstCoord_X_zero, substFirstCoord_X_succ]
        rw [show C'.const (C.remEquiv m₀ j').1 = C.const (C.remEquiv m₀ j').1 from
          C.alignClusterToZero_const m₀ _]
        dsimp only [CF, step_B1_mkFibre, φ, t_Ω]
        rw [map_add MvPolynomial.C, map_mul MvPolynomial.C]
        ring
      exact map_unit_inv_eq ψ_tot hlin (C.linearPoly_isUnit _) (CF.linearPoly_isUnit j')
    · have h2 := congrArg (fun ψ => ψ (C.clusterBasePhase m₀)) (C.clusterAlignEquiv_comp_proj m₀)
      change eF (σ_fib (C.clusterAlignEquiv m₀ (C.clusterProjAlgHom m₀ (C.clusterBasePhase m₀)))) = _
      rw [show C.clusterAlignEquiv m₀ (C.clusterProjAlgHom m₀ (C.clusterBasePhase m₀)) =
          firstCoordProjAlgHom (C.clusterBasePoly m₀) (C.alignedRemPoly m₀) (C.clusterBasePhase m₀) from h2,
        firstCoordGeomFibreHom_comp_proj, eF.commutes]
  obtain ⟨eSh⟩ := nonempty_inverseImage_asSheafModN_iso 3 σ_fib g_alg (σ_fib g_alg) rfl
  obtain ⟨eHc_fib⟩ := nonempty_asHcMod3_iso_of_algEquiv (σ_fib g_alg) _ eF hphase_fib q
  obtain ⟨eHc_const⟩ := nonempty_asHcMod3_iso_of_add_const (clusterArrangement_prodPoly_ne_zero CF)
    CF.phaseElem (ρ (C.clusterBasePhase m₀)) q
  have hZ_loc : IsZero (asHcMod3 Ω D' G_Ω (σ_fib g_alg) q) := hZ.of_iso (eHc_fib ≪≫ eHc_const)
  have hZ_pull : IsZero ((compactlySupportedCohomologyGroup.{0, 0} Ω
      (ChowlaDraft.specStructureMap Ω (Localization.Away G_Ω))
      (ChowlaDraft.principalOpenCompactification Ω D' G_Ω) (ZMod 3) q).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj
        ((etaleModuleInverseImage.{0, 0} (ZMod 3) (Spec.map (CommRingCat.ofHom σ_fib))).obj
          (asSheafModN 3 g_alg)))) :=
    hZ_loc.of_iso ((compactlySupportedCohomologyGroup.{0, 0} Ω _ _ (ZMod 3) q).mapIso
      ((DerivedCategory.Plus.singleFunctor _ 0).mapIso eSh))
  refine ⟨Spec (.of (Localization.Away G_Ω)), Spec.map (CommRingCat.ofHom σ_fib),
    ChowlaDraft.specStructureMap Ω (Localization.Away G_Ω), inferInstance, inferInstance,
    inferInstance, isPullback_firstCoordGeomFibre (C.clusterBasePoly m₀) (C.alignedRemPoly m₀) ρ,
    ChowlaDraft.principalOpenCompactification Ω D' G_Ω, hZ_pull⟩

attribute [local instance] Sheaf.monoidalCategory isMonoidal_W_etaleModules in
/-- Sub-top vanishing `H²_c(B₀, R^{D'} f_! ℒ) = 0` for Theorem B1's active-cluster projection:
projection formula + Stacks 0GL0 constructibility + §4 specialization + §2 curve `H²_c`. -/
private lemma step_B1_hSub {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    {D' K_hyp M : ℕ} (hD' : 1 ≤ D') (C : ClusterArrangement K (D' + 1) K_hyp M)
    (hMDS : C.IsMDS) (hGAP : C.IsGAP) (m₀ : Fin M) (b : K) (hb : C.clusterResidueAt m₀ b ≠ 0) :
    let A_alg := Localization.Away (C.alignedRemPoly m₀ *
      Polynomial.aeval (MvPolynomial.X 0) (C.clusterBasePoly m₀))
    let _ : Algebra (ZMod 2) A_alg := algebraZMod2OfChar2 K A_alg
    let f : Spec (.of A_alg) ⟶ Spec (.of (C.clusterBaseRing m₀)) :=
      Spec.map (CommRingCat.ofHom (firstCoordProjAlgHom (C.clusterBasePoly m₀) (C.alignedRemPoly m₀)).toRingHom)
    let gB₀ : Spec (.of (C.clusterBaseRing m₀)) ⟶ Spec (.of K) :=
      Spec.map (CommRingCat.ofHom (algebraMap K (C.clusterBaseRing m₀)))
    have _ : LocallyOfFiniteType gB₀ := locallyOfFiniteType_specMap_awayPoly K (C.clusterBasePoly m₀)
    IsZero ((compactlySupportedCohomologyGroup.{0, 0} K gB₀
        (openAffineLineCompactification K (C.clusterBasePoly m₀)) (ZMod 3) 2).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj
        ((DerivedCategory.Plus.homologyFunctor _ (((D' : ℤ) + 1) - 1)).obj
          ((derivedLowerShriek.{0, 0} f
              (firstCoordProjCompactification K (C.clusterBasePoly m₀) (C.alignedRemPoly m₀)) (ZMod 3)).obj
            ((DerivedCategory.Plus.singleFunctor _ 0).obj
              (asSheafModN 3 (C.clusterAlignEquiv m₀ C.phaseElem))))))) := by
  let A_alg := Localization.Away (C.alignedRemPoly m₀ *
    Polynomial.aeval (MvPolynomial.X 0) (C.clusterBasePoly m₀))
  let _ : Algebra (ZMod 2) A_alg := algebraZMod2OfChar2 K A_alg
  let _ : Algebra (ZMod 2) (alignedRemRing C m₀) := algebraZMod2OfChar2 K _
  let _ : Algebra (ZMod 2) (C.clusterBaseRing m₀) := algebraZMod2OfChar2 K _
  let gB₀ : Spec (.of (C.clusterBaseRing m₀)) ⟶ Spec (.of K) :=
    Spec.map (CommRingCat.ofHom (algebraMap K (C.clusterBaseRing m₀)))
  let jc := openAffineLineCompactification K (C.clusterBasePoly m₀)
  have _ : LocallyOfFiniteType gB₀ := locallyOfFiniteType_specMap_awayPoly K (C.clusterBasePoly m₀)
  have hq_eq : (((D' : ℤ) + 1) - 1) = (D' : ℤ) := by ring
  rw [hq_eq]
  obtain ⟨eProj⟩ := nonempty_homology_clusterProj_iso_pullback_alignedRem_tensor_base K C m₀ (D' : ℤ)
  refine IsZero.of_iso ?_
    ((compactlySupportedCohomologyGroup.{0, 0} K gB₀ jc (ZMod 3) 2).mapIso
      ((DerivedCategory.Plus.singleFunctor _ 0).mapIso eProj))
  let B : BigEtaleSite.{0} := BigEtaleSite.ofSet {Spec (.of (Polynomial K))}
  have hA : B.Contains (Spec (.of (Polynomial K))) :=
    BigEtaleSite.contains_ofSet _ (Set.mem_singleton _)
  have hbase_ne : C.clusterBasePoly m₀ ≠ 0 := by
    unfold ClusterArrangement.clusterBasePoly
    exact Finset.prod_ne_zero_iff.mpr fun j _ =>
      by simpa [sub_eq_add_neg] using Polynomial.X_sub_C_ne_zero (-C.const j)
  obtain ⟨U, hU_ne, hMU⟩ := exists_open_locallyConstant_alignedRem_homology K B hA C m₀ (D' : ℤ)
  have : Nonempty U := hU_ne
  have hpole := exists_simplePole_clusterBasePhase C m₀ b hb
  refine isZero_Hc2_curve_tensor_asSheaf_of_epi_sp K B hA (-b) (C.clusterBasePoly m₀) hbase_ne
    (C.clusterBasePhase m₀) hpole U _ hMU ?_ jc
  exact (isIso_sp_alignedRem_at_activePole K B hA hD' C hMDS hGAP m₀ b hb _ D').epi_of_iso

/-- Core of the inductive step for Theorem B1 (`D' → D' + 1`, `1 ≤ D'`), parameterized over
`[Algebra (ZMod 2) _]` to keep kernel defeq instantaneous. -/
private theorem isZero_asHcMod3_step_B1_core {D' : ℕ} (hD' : 1 ≤ D')
    (IH_B1 : ∀ (Ω : Type) [Field Ω] [CharP Ω 2] [IsAlgClosed Ω] {K_hyp M : ℕ}
      (C : ClusterArrangement Ω D' K_hyp M),
      C.IsMDS → C.IsGAP → D' ≤ C.activeClusters.card →
      ∀ i : ℤ, i ≠ D' → IsZero (asHcMod3 Ω D' C.prodPoly C.phaseElem i))
    (IH_B2 : ∀ (Ω : Type) [Field Ω] [CharP Ω 2] [IsAlgClosed Ω] {K_hyp M : ℕ}
      (C : ClusterArrangement Ω D' K_hyp M),
      C.IsMDS → D' - 1 ≤ C.activeClusters.card →
      ∀ i : ℤ, i ≠ D' → i ≠ (D' : ℤ) + 1 → IsZero (asHcMod3 Ω D' C.prodPoly C.phaseElem i))
    {K : Type} [Field K] [CharP K 2] [IsAlgClosed K] {K_hyp M : ℕ}
    (C : ClusterArrangement K (D' + 1) K_hyp M) (hMDS : C.IsMDS)
    (hact : D' + 1 ≤ C.activeClusters.card)
    (m₀ : Fin M) (hm₀ : m₀ ∈ C.activeClusters)
    [Algebra (ZMod 2) (Localization.Away (C.alignedRemPoly m₀ *
      Polynomial.aeval (MvPolynomial.X 0) (C.clusterBasePoly m₀)))]
    (hSub :
      let A_alg := Localization.Away (C.alignedRemPoly m₀ *
        Polynomial.aeval (MvPolynomial.X 0) (C.clusterBasePoly m₀))
      let f : Spec (.of A_alg) ⟶ Spec (.of (C.clusterBaseRing m₀)) :=
        Spec.map (CommRingCat.ofHom (firstCoordProjAlgHom (C.clusterBasePoly m₀) (C.alignedRemPoly m₀)).toRingHom)
      let gB₀ : Spec (.of (C.clusterBaseRing m₀)) ⟶ Spec (.of K) :=
        Spec.map (CommRingCat.ofHom (algebraMap K (C.clusterBaseRing m₀)))
      have _ : LocallyOfFiniteType gB₀ := locallyOfFiniteType_specMap_awayPoly K (C.clusterBasePoly m₀)
      IsZero ((compactlySupportedCohomologyGroup.{0, 0} K gB₀
          (openAffineLineCompactification K (C.clusterBasePoly m₀)) (ZMod 3) 2).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj
          ((DerivedCategory.Plus.homologyFunctor _ (((D' : ℤ) + 1) - 1)).obj
            ((derivedLowerShriek.{0, 0} f
                (firstCoordProjCompactification K (C.clusterBasePoly m₀) (C.alignedRemPoly m₀)) (ZMod 3)).obj
              ((DerivedCategory.Plus.singleFunctor _ 0).obj
                (asSheafModN 3 (C.clusterAlignEquiv m₀ C.phaseElem))))))))
    (i : ℤ) (hge : ((D' : ℤ) + 1) + 1 ≤ i) :
    IsZero ((compactlySupportedCohomologyGroup.{0, 0} K
      (ChowlaDraft.specStructureMap K
        (ChowlaDraft.PrincipalOpenRing K (D' + 1)
          (C.alignedRemPoly m₀ * Polynomial.aeval (MvPolynomial.X 0) (C.clusterBasePoly m₀))))
      (ChowlaDraft.principalOpenCompactification K (D' + 1)
        (C.alignedRemPoly m₀ * Polynomial.aeval (MvPolynomial.X 0) (C.clusterBasePoly m₀))) (ZMod 3) i).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj
        (asSheafModN 3 (C.clusterAlignEquiv m₀ C.phaseElem)))) := by
  classical
  let C' := C.alignClusterToZero m₀
  have hMDS' : C'.IsMDS := C.alignClusterToZero_isMDS m₀ hMDS
  let A_alg := Localization.Away (C.alignedRemPoly m₀ *
    Polynomial.aeval (MvPolynomial.X 0) (C.clusterBasePoly m₀))
  let g_alg : A_alg := C.clusterAlignEquiv m₀ C.phaseElem
  let X_alg : Scheme.{0} := Spec (.of A_alg)
  let B₀ : Scheme.{0} := Spec (.of (C.clusterBaseRing m₀))
  let f : X_alg ⟶ B₀ := Spec.map (CommRingCat.ofHom
    (firstCoordProjAlgHom (C.clusterBasePoly m₀) (C.alignedRemPoly m₀)).toRingHom)
  let gB₀ : B₀ ⟶ Spec (.of K) :=
    Spec.map (CommRingCat.ofHom (algebraMap K (C.clusterBaseRing m₀)))
  let ι₀ : B₀ ⟶ Spec (.of (Polynomial K)) :=
    Spec.map (CommRingCat.ofHom (algebraMap (Polynomial K) (C.clusterBaseRing m₀)))
  have hfg : f ≫ gB₀ = ChowlaDraft.specStructureMap K A_alg := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun c =>
      (firstCoordProjAlgHom (C.clusterBasePoly m₀) (C.alignedRemPoly m₀)).commutes c)
  let jf := firstCoordProjCompactification K (C.clusterBasePoly m₀) (C.alignedRemPoly m₀)
  let jc := openAffineLineCompactification K (C.clusterBasePoly m₀)
  have : LocallyOfFiniteType f := locallyOfFiniteType_firstCoordProj K (C.clusterBasePoly m₀) (C.alignedRemPoly m₀)
  have : IsSeparated f := inferInstance
  have : LocallyOfFiniteType gB₀ := locallyOfFiniteType_specMap_awayPoly K (C.clusterBasePoly m₀)
  have : QuasiCompact gB₀ := inferInstance
  have : IsSeparated gB₀ := inferInstance
  have : IsOpenImmersion ι₀ := AlgebraicGeometry.IsOpenImmersion.of_isLocalization (C.clusterBasePoly m₀)
  have hLE : ∀ q : ℤ, (D' : ℤ) + 1 < q →
      IsZero ((DerivedCategory.Plus.homologyFunctor _ q).obj
        ((derivedLowerShriek.{0, 0} f jf (ZMod 3)).obj
          ((DerivedCategory.Plus.singleFunctor _ 0).obj (asSheafModN 3 g_alg)))) := by
    intro q hq
    have hId := isZero_inverseImage_homology_derivedLowerShriek_of_geometricFibres f jf (𝟙 B₀)
      (asSheafModN 3 g_alg) q fun y => by
      dsimp only
      let p := GeometricPoint.ofPoint B₀ y
      let Ω := p.residueField
      let ρ : C.clusterBaseRing m₀ →+* Ω := (Scheme.Spec.preimage (p.hom ≫ 𝟙 B₀)).unop.hom
      have hρ_map : Spec.map (CommRingCat.ofHom ρ) = p.hom ≫ 𝟙 B₀ := by
        simpa [ρ] using Scheme.Spec.map_preimage (p.hom ≫ 𝟙 B₀)
      let _ : CharP Ω 2 := charP_of_injective_ringHom (ρ.comp (algebraMap K _)).injective 2
      obtain ⟨hCF_MDS, hCF_act, hCF_imp⟩ :=
        step_B1_fibre_vanishing hD' C hMDS hact m₀ hm₀ Ω ρ q
      rw [← hρ_map]
      exact hCF_imp (IH_B2 Ω (step_B1_mkFibre hD' C hMDS m₀ Ω ρ) hCF_MDS (by omega) q (by omega) (by omega))
    exact hId.of_iso ((etaleModuleInverseImageIdIso.{0, 0} (ZMod 3) B₀).app _).symm
  have hTop : ∀ p : ℤ, 1 ≤ p →
      IsZero ((compactlySupportedCohomologyGroup.{0, 0} K gB₀ jc (ZMod 3) p).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj
          ((DerivedCategory.Plus.homologyFunctor _ ((D' : ℤ) + 1)).obj
            ((derivedLowerShriek.{0, 0} f jf (ZMod 3)).obj
              ((DerivedCategory.Plus.singleFunctor _ 0).obj (asSheafModN 3 g_alg)))))) := by
    intro p hp
    obtain ⟨S_bad, hS_bad⟩ := exists_finset_isGAP_firstCoordFibre C' hMDS'
    let P_bad : Polynomial K := ∏ a ∈ S_bad, (Polynomial.X - Polynomial.C a)
    have hPbad_ne : P_bad ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun a _ => Polynomial.X_sub_C_ne_zero a
    have hbase_ne : C.clusterBasePoly m₀ ≠ 0 := by
      unfold ClusterArrangement.clusterBasePoly
      exact Finset.prod_ne_zero_iff.mpr fun j _ =>
        by simpa [sub_eq_add_neg] using Polynomial.X_sub_C_ne_zero (-C.const j)
    have hB₀_dom : IsDomain (C.clusterBaseRing m₀) :=
      IsLocalization.isDomain_of_le_nonZeroDivisors (C.clusterBaseRing m₀)
        (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hbase_ne))
    let p_bad : C.clusterBaseRing m₀ := algebraMap (Polynomial K) (C.clusterBaseRing m₀) P_bad
    have hpbad_ne : p_bad ≠ 0 := fun h0 =>
      hPbad_ne (IsLocalization.injective (C.clusterBaseRing m₀)
        (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hbase_ne))
        (h0.trans (map_zero _).symm))
    let U : B₀.Opens := PrimeSpectrum.basicOpen p_bad
    have : Nonempty U := ⟨⟨(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (C.clusterBaseRing m₀)), by
      change p_bad ∉ (⊥ : Ideal (C.clusterBaseRing m₀))
      simpa using hpbad_ne⟩⟩
    have : Nonempty B₀ := ⟨⟨⊥, Ideal.isPrime_bot⟩⟩
    have hFU : IsZero ((etaleModuleInverseImage.{0, 0} (ZMod 3) U.ι).obj
        ((DerivedCategory.Plus.homologyFunctor _ ((D' : ℤ) + 1)).obj
          ((derivedLowerShriek.{0, 0} f jf (ZMod 3)).obj
            ((DerivedCategory.Plus.singleFunctor _ 0).obj (asSheafModN 3 g_alg))))) := by
      refine isZero_inverseImage_homology_derivedLowerShriek_of_geometricFibres f jf U.ι
        (asSheafModN 3 g_alg) ((D' : ℤ) + 1) fun y => ?_
      dsimp only
      let pt := GeometricPoint.ofPoint U.toScheme y
      let Ω := pt.residueField
      let ρ : C.clusterBaseRing m₀ →+* Ω := (Scheme.Spec.preimage (pt.hom ≫ U.ι)).unop.hom
      have hρ_map : Spec.map (CommRingCat.ofHom ρ) = pt.hom ≫ U.ι := by
        simpa [ρ] using Scheme.Spec.map_preimage (pt.hom ≫ U.ι)
      let φ : K →+* Ω := ρ.comp (algebraMap K (C.clusterBaseRing m₀))
      let t_Ω : Ω := ρ (algebraMap (Polynomial K) (C.clusterBaseRing m₀) Polynomial.X)
      let _ : CharP Ω 2 := charP_of_injective_ringHom φ.injective 2
      have hρ_pbad : ρ p_bad ≠ 0 := by
        have hmem : (Spec.map (CommRingCat.ofHom ρ)).base default ∈ (U : Set B₀) := by
          rw [hρ_map]
          exact Scheme.Opens.range_ι U ▸ Set.mem_range_self (pt.hom.base default)
        rw [show ((Spec.map (CommRingCat.ofHom ρ)).base default ∈ (U : Set B₀)) ↔
            p_bad ∉ ((Spec.map (CommRingCat.ofHom ρ)).base default).asIdeal from
          PrimeSpectrum.mem_basicOpen _ _] at hmem
        intro h0
        apply hmem
        exact (Ideal.mem_comap (f := ρ)).mpr (by rw [h0]; exact Ideal.zero_mem _)
      have ht_not : t_Ω ∉ S_bad.image φ := by
        intro ht_in
        rcases Finset.mem_image.mp ht_in with ⟨a, ha, hta⟩
        apply hρ_pbad
        change ρ (algebraMap (Polynomial K) (C.clusterBaseRing m₀)
          (∏ c ∈ S_bad, (Polynomial.X - Polynomial.C c))) = 0
        rw [map_prod, map_prod]
        refine Finset.prod_eq_zero ha ?_
        rw [map_sub, map_sub, ← Polynomial.algebraMap_eq,
          ← IsScalarTower.algebraMap_apply K (Polynomial K) (C.clusterBaseRing m₀)]
        exact sub_eq_zero.mpr hta.symm
      have hCF_GAP : (step_B1_mkFibre hD' C hMDS m₀ Ω ρ).IsGAP := by
        intro z
        have hcard_le := hS_bad Ω φ t_Ω ht_not z
        refine le_trans ?_ hcard_le
        refine Finset.card_le_card_of_injOn (ClusterArrangement.otherClusterEmb m₀)
          (fun m' hm' => ?_) (fun m₁ _ m₂ _ h => (ClusterArrangement.otherClusterEmb m₀).injective h)
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hm') with ⟨j', hj', rfl⟩
        have hev := (Finset.mem_filter.mp hj').2
        rw [Finset.mem_coe]
        refine Finset.mem_image.mpr ⟨(C.remEquiv m₀ j').1, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [AffineHyperplaneArrangement.eval_linearPoly] at hev ⊢
          rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ, ClusterArrangement.baseChange,
            AffineHyperplaneArrangement.baseChange]
          rw [show C'.const (C.remEquiv m₀ j').1 = C.const (C.remEquiv m₀ j').1 from
            C.alignClusterToZero_const m₀ _]
          dsimp only [step_B1_mkFibre, φ, t_Ω] at hev ⊢
          linear_combination hev
        · exact (ClusterArrangement.exists_otherClusterEmb_eq m₀
            (C.cluster (C.remEquiv m₀ j').1)
            (Finset.mem_filter.mp (C.remEquiv m₀ j').2).2).choose_spec.symm
      obtain ⟨hCF_MDS, hCF_act, hCF_imp⟩ :=
        step_B1_fibre_vanishing hD' C hMDS hact m₀ hm₀ Ω ρ ((D' : ℤ) + 1)
      rw [← hρ_map]
      exact hCF_imp (IH_B1 Ω (step_B1_mkFibre hD' C hMDS m₀ Ω ρ) hCF_MDS hCF_GAP hCF_act ((D' : ℤ) + 1) (by omega))
    exact isZero_Hc_ge_one_of_finite_support K ι₀ gB₀ jc U _ hFU p hp
  exact compactlySupportedCohomology_leray_curve_two_degree_vanishing_mod3_of_eq K f gB₀
    (ChowlaDraft.specStructureMap K _) hfg jf jc
    (ChowlaDraft.principalOpenCompactification K (D' + 1)
      (C.alignedRemPoly m₀ * Polynomial.aeval (MvPolynomial.X 0) (C.clusterBasePoly m₀)))
    (topologicalKrullDim_spec_awayPoly_le_one K (C.clusterBasePoly m₀))
    ((DerivedCategory.Plus.singleFunctor _ 0).obj (asSheafModN 3 g_alg)) ((D' : ℤ) + 1)
    hLE hTop hSub i hge

/-- **Inductive step for Theorem B1 (`D' → D' + 1`, `1 ≤ D'`)**: combines `IH_B1(D')`, `IH_B2(D')`,
the active-cluster Leray projection `clusterProj m₀`, the projection formula, Stacks 0GL0
constructibility, §4 active-pole specialization `isIso_sp_alignedRem_at_activePole`, and §2
monodromy `H²_c`-vanishing `isZero_Hc2_curve_tensor_asSheaf_of_epi_sp`! -/
private theorem isZero_asHcMod3_step_B1 {D' : ℕ} (hD' : 1 ≤ D')
    (IH_B1 : ∀ (Ω : Type) [Field Ω] [CharP Ω 2] [IsAlgClosed Ω] {K_hyp M : ℕ}
      (C : ClusterArrangement Ω D' K_hyp M),
      C.IsMDS → C.IsGAP → D' ≤ C.activeClusters.card →
      ∀ i : ℤ, i ≠ D' → IsZero (asHcMod3 Ω D' C.prodPoly C.phaseElem i))
    (IH_B2 : ∀ (Ω : Type) [Field Ω] [CharP Ω 2] [IsAlgClosed Ω] {K_hyp M : ℕ}
      (C : ClusterArrangement Ω D' K_hyp M),
      C.IsMDS → D' - 1 ≤ C.activeClusters.card →
      ∀ i : ℤ, i ≠ D' → i ≠ (D' : ℤ) + 1 → IsZero (asHcMod3 Ω D' C.prodPoly C.phaseElem i))
    {K : Type} [Field K] [CharP K 2] [IsAlgClosed K] {K_hyp M : ℕ}
    (C : ClusterArrangement K (D' + 1) K_hyp M) (hMDS : C.IsMDS) (hGAP : C.IsGAP)
    (hact : D' + 1 ≤ C.activeClusters.card)
    (i : ℤ) (hi : i ≠ ((D' + 1 : ℕ) : ℤ)) :
    IsZero (asHcMod3 K (D' + 1) C.prodPoly C.phaseElem i) := by
  by_cases hlt : i < ((D' + 1 : ℕ) : ℤ)
  · exact isZero_asHcMod3_of_lt C.toAffineHyperplaneArrangement
      (clusterArrangement_prodPoly_ne_zero C) i hlt
  obtain ⟨m₀, hm₀⟩ := Finset.card_pos.mp (by omega : 0 < C.activeClusters.card)
  obtain ⟨b, hb⟩ := (ClusterArrangement.mem_activeClusters C m₀).mp hm₀
  obtain ⟨eHc_tr⟩ := nonempty_asHcMod3_iso_of_algEquiv C.phaseElem
    (C.clusterAlignEquiv m₀ C.phaseElem) (C.clusterAlignEquiv m₀) rfl i
  exact (@isZero_asHcMod3_step_B1_core D' hD' IH_B1 IH_B2 K _ _ _ K_hyp M C hMDS hact m₀ hm₀
    (algebraZMod2OfChar2 K _) (step_B1_hSub hD' C hMDS hGAP m₀ b hb) i (by omega)).of_iso eHc_tr

/-- Simultaneous induction proving Theorems B1 and B2 for all `D : ℕ`. -/
private theorem isZero_asHcMod3_simul_induction (D : ℕ) :
    (∀ (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] {K_hyp M : ℕ}
      (C : ClusterArrangement K D K_hyp M),
      C.IsMDS → C.IsGAP → D ≤ C.activeClusters.card →
      ∀ i : ℤ, i ≠ D → IsZero (asHcMod3 K D C.prodPoly C.phaseElem i)) ∧
    (1 ≤ D → ∀ (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] {K_hyp M : ℕ}
      (C : ClusterArrangement K D K_hyp M),
      C.IsMDS → D - 1 ≤ C.activeClusters.card →
      ∀ i : ℤ, i ≠ D → i ≠ (D : ℤ) + 1 → IsZero (asHcMod3 K D C.prodPoly C.phaseElem i)) := by
  induction D with
  | zero =>
    refine ⟨fun K _ _ _ _ _ C _ _ _ i hi => isZero_asHcMod3_of_isMDS_isGAP_zero C i hi,
      fun h => absurd h (by decide)⟩
  | succ D' ih =>
    rcases Nat.eq_zero_or_pos D' with rfl | hD'_pos
    · refine ⟨fun K _ _ _ _ _ C _ hGAP hact i hi => isZero_asHcMod3_of_isMDS_isGAP_one C hGAP hact i hi,
        fun _ K _ _ _ _ _ C _ _ i hi1 hi2 => isZero_asHcMod3_of_isMDS_one C i hi1 hi2⟩
    · refine ⟨fun K _ _ _ _ _ C hMDS hGAP hact i hi =>
        isZero_asHcMod3_step_B1 hD'_pos ih.1 (ih.2 hD'_pos) C hMDS hGAP hact i hi,
        fun _ K _ _ _ _ _ C hMDS hact i hi1 hi2 =>
          isZero_asHcMod3_step_B2 hD'_pos ih.1 (ih.2 hD'_pos) C hMDS hact i hi1 hi2⟩

/-- **Theorem B1 (MDS + GAP Sharp Vanishing)**: for an MDS general-affine-position (`IsGAP`)
cluster arrangement `C` in `𝔸^D_K` over an algebraically closed field `K` of characteristic `2`
with at least `D` active clusters, `H^i_c(U_C, ℒ_g) = 0` for ALL `i ≠ D`. -/
theorem isZero_asHcMod3_of_isMDS_isGAP
    {K : Type} [Field K] [CharP K 2] [IsAlgClosed K] {D K_hyp M : ℕ}
    (C : ClusterArrangement K D K_hyp M)
    (hMDS : C.IsMDS) (hGAP : C.IsGAP) (hact : D ≤ C.activeClusters.card)
    (i : ℤ) (hi : i ≠ (D : ℤ)) :
    IsZero (asHcMod3 K D C.prodPoly C.phaseElem i) :=
  (isZero_asHcMod3_simul_induction D).1 K C hMDS hGAP hact i hi

/-- **Theorem B2 (MDS Two-Degree Vanishing, NO `IsGAP`)**: for any MDS cluster arrangement `C` in
`𝔸^D_K` (`1 ≤ D`) over an algebraically closed field `K` of characteristic `2` with at least
`D - 1` active clusters, `H^i_c(U_C, ℒ_g) = 0` for ALL `i ∉ {D, D + 1}`. -/
theorem isZero_asHcMod3_of_isMDS
    {K : Type} [Field K] [CharP K 2] [IsAlgClosed K] {D K_hyp M : ℕ}
    (hD : 1 ≤ D) (C : ClusterArrangement K D K_hyp M)
    (hMDS : C.IsMDS) (hact : D - 1 ≤ C.activeClusters.card)
    (i : ℤ) (hi1 : i ≠ (D : ℤ)) (hi2 : i ≠ (D : ℤ) + 1) :
    IsZero (asHcMod3 K D C.prodPoly C.phaseElem i) :=
  (isZero_asHcMod3_simul_induction D).2 hD K C hMDS hact i hi1 hi2

end SimultaneousInduction

/-! ## §6. Master Vandermonde Corollary: Reduction of `VandermondeASBound` to `LerayGOSBetti` -/

section VandermondeReduction

open New.Cohomology

/-- Evaluating `MvPolynomial.map f P` at `f ∘ v` equals `f (MvPolynomial.eval v P)`. -/
private lemma mvPoly_eval_map_comp {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) {σ : Type*} (v : σ → R) (P : MvPolynomial σ R) :
    MvPolynomial.eval (fun i => f (v i)) (MvPolynomial.map f P) = f (MvPolynomial.eval v P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- **Frobenius descent for multivariate polynomials**: if `P ∈ L[X₁, ..., X_D]` is fixed under
applying `x ↦ x ^ (2 ^ a)` to every coefficient (where `|F| = 2 ^ a` and `L / F` is a char-2
field extension), then `P = MvPolynomial.map (algebraMap F L) P_F` for some `P_F ∈ F[X₁, ..., X_D]`. -/
private lemma exists_mvPoly_map_eq_of_frob_fixed {F L : Type*} [Field F] [Finite F]
    {a : ℕ} (hcard : Nat.card F = 2 ^ a) [Field L] [CharP L 2] [Algebra F L] {D : ℕ}
    (P : MvPolynomial (Fin D) L)
    (hfix : ∀ m : Fin D →₀ ℕ, (P.coeff m) ^ (2 ^ a) = P.coeff m) :
    ∃ P_F : MvPolynomial (Fin D) F, MvPolynomial.map (algebraMap F L) P_F = P := by
  classical
  have hdesc : ∀ m : Fin D →₀ ℕ, ∃ c : F, algebraMap F L c = P.coeff m := fun m =>
    exists_algebraMap_of_pow_two_pow_eq' hcard (hfix m)
  refine ⟨∑ m ∈ P.support, MvPolynomial.monomial m (hdesc m).choose, ?_⟩
  rw [map_sum]
  conv_rhs => rw [P.as_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.map_monomial, (hdesc m).choose_spec]

/-- **Master Vandermonde Reduction Theorem**: for any `a ≠ 0`, `VandermondeASBound a` follows
directly from Theorem B2 (`isZero_asHcMod3_of_isMDS`) and the total Betti bound on affine
hyperplane arrangements (`LerayGOSBetti`). -/
theorem vandermondeASBound_of_betti_bound (a : ℕ) (ha : a ≠ 0)
    (hBetti :
      let F := GaloisField 2 a
      let L := AlgebraicClosure F
      letI : CharP L 2 :=
        charP_of_injective_algebraMap (algebraMap F L).injective 2
      ∀ (D K : ℕ) (A : AffineHyperplaneArrangement L D K), A.prodPoly ≠ 0 →
        ∑ i ∈ Finset.Icc (0 : ℤ) (2 * (D : ℤ)),
          Module.finrank (ZMod 3) (asHcMod3 L D A.prodPoly A.phaseElem i) ≤
            ∑ r ∈ Finset.range (D + 1), 2 ^ r * Nat.choose K r) :
    VandermondeASBound a := by
  classical
  let F := GaloisField 2 a
  let _ : Fintype F := Fintype.ofFinite F
  let L := AlgebraicClosure F
  let ι : F →+* L := algebraMap F L
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard_nat : Nat.card F = 2 ^ a := GaloisField.card 2 a ha
  have hcard : Fintype.card F = 2 ^ a := by rw [← Nat.card_eq_fintype_card]; exact hcard_nat
  have : CharP F 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) F).injective 2
  have : CharP L 2 := charP_of_injective_algebraMap ι.injective 2
  intro D K hD β u γ ⟨σ, hσ⟩ hact phaseF hphaseF
  -- Step 1: Package `vandermondeArrangement L D K β u γ` as an MDS `ClusterArrangement`.
  let A : AffineHyperplaneArrangement L D K := vandermondeArrangement L D K β u γ
  let B_img : Finset L := Finset.univ.image β
  let eB : Fin B_img.card ≃ B_img := (Fintype.equivFinOfCardEq (Fintype.card_coe B_img)).symm
  let C : ClusterArrangement L D K B_img.card :=
    { toAffineHyperplaneArrangement := A
      cluster := fun j => eB.symm ⟨β j, Finset.mem_image_of_mem β (Finset.mem_univ j)⟩
      normal := fun m i => (eB m).1 ^ (i : ℕ)
      normal_ne_zero := fun m h0 => by
        have h := congrFun h0 ⟨0, hD⟩
        simp at h
      lin_eq_normal := fun j => funext fun i => by
        change (β j) ^ (i : ℕ) = (eB (eB.symm ⟨β j, _⟩)).1 ^ (i : ℕ)
        rw [Equiv.apply_symm_apply] }
  have hMDS : C.IsMDS := by
    intro S hS
    exact vandermonde_mds (fun m => (eB m).1) (fun _ => 0) (fun _ => 0) S hS
      (fun m₁ _ m₂ _ h => eB.injective (Subtype.ext h))
  have hactC : D - 1 ≤ C.activeClusters.card := by
    by_cases hB0 : B_img.card = 0
    · have hemp : B_img = ∅ := Finset.card_eq_zero.mp hB0
      have hact' : D - 1 ≤ (B_img.filter (fun b =>
          ∃ c : L, (∑ j ∈ Finset.univ.filter (fun j => β j = b ∧ u j = c), γ j) ≠ 0)).card := hact
      rw [hemp] at hact'
      simp at hact'
      omega
    refine hact.trans ?_
    refine Finset.card_le_card_of_injOn
      (fun b => if hb : b ∈ B_img then eB.symm ⟨b, hb⟩ else ⟨0, Nat.pos_of_ne_zero hB0⟩)
      (fun b hb => ?_) (fun b₁ hb₁ b₂ hb₂ h => ?_)
    · have hb_img : b ∈ B_img := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1
      obtain ⟨c, hc⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
      simp only [dite_eq_left hb_img, Finset.mem_coe, ClusterArrangement.mem_activeClusters]
      refine ⟨c, ?_⟩
      have hres : C.clusterResidueAt (eB.symm ⟨b, hb_img⟩) c =
          ∑ j ∈ Finset.univ.filter (fun j => β j = b ∧ u j = c), γ j := by
        unfold ClusterArrangement.clusterResidueAt
        refine Finset.sum_congr ?_ fun j _ => rfl
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, C]
        refine and_congr_left fun _ => ?_
        constructor
        · intro h
          have h' := congrArg (fun m => (eB m).1) h
          simpa using h'
        · intro h
          apply eB.injective
          simp [h]
      rwa [hres]
    · have hb₁' : b₁ ∈ B_img := (Finset.mem_filter.mp (Finset.mem_coe.mp hb₁)).1
      have hb₂' : b₂ ∈ B_img := (Finset.mem_filter.mp (Finset.mem_coe.mp hb₂)).1
      simp only [dite_eq_left hb₁', dite_eq_left hb₂'] at h
      have h' := congrArg (fun m => (eB m).1) h
      simpa using h'
  have hA_ne : A.prodPoly ≠ 0 := clusterArrangement_prodPoly_ne_zero C
  -- Step 2: Frobenius descent of `A.prodPoly` and numerator `N_L` from `L` to `F`.
  let frobL : L →+* L :=
    { toFun := fun x => x ^ (2 ^ a)
      map_one' := one_pow (2 ^ a)
      map_mul' := fun x y => mul_pow x y (2 ^ a)
      map_zero' := zero_pow (pow_ne_zero a two_ne_zero)
      map_add' := fun x y => add_pow_char_pow x y 2 a }
  have hfrob_lin : ∀ j : Fin K, MvPolynomial.map frobL (A.linearPoly j) = A.linearPoly (σ j) := fun j => by
    unfold AffineHyperplaneArrangement.linearPoly
    rw [map_add, map_sum, MvPolynomial.map_C]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, MvPolynomial.map_C, MvPolynomial.map_X]
      congr 2
      change ((β j) ^ (i : ℕ)) ^ (2 ^ a) = (β (σ j)) ^ (i : ℕ)
      rw [← pow_mul, mul_comm, pow_mul, (hσ j).1]
    · congr 1
      exact (hσ j).2.1.symm
  have hfrob_prod : MvPolynomial.map frobL A.prodPoly = A.prodPoly := by
    unfold AffineHyperplaneArrangement.prodPoly
    rw [map_prod]
    calc ∏ j : Fin K, MvPolynomial.map frobL (A.linearPoly j)
        = ∏ j : Fin K, A.linearPoly (σ j) := Finset.prod_congr rfl fun j _ => hfrob_lin j
      _ = ∏ j : Fin K, A.linearPoly j := Equiv.prod_comp σ A.linearPoly
  let N_L : MvPolynomial (Fin D) L :=
    ∑ j : Fin K, MvPolynomial.C (γ j) * ∏ k ∈ Finset.univ.erase j, A.linearPoly k
  have hfrob_N : MvPolynomial.map frobL N_L = N_L := by
    unfold N_L
    rw [map_sum]
    calc ∑ j : Fin K, MvPolynomial.map frobL
            (MvPolynomial.C (γ j) * ∏ k ∈ Finset.univ.erase j, A.linearPoly k)
        = ∑ j : Fin K, MvPolynomial.C (γ (σ j)) *
            ∏ k ∈ Finset.univ.erase (σ j), A.linearPoly k := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_mul, MvPolynomial.map_C, map_prod]
          congr 1
          · congr 1; exact (hσ j).2.2.symm
          · refine Finset.prod_nbij σ ?_ ?_ ?_ ?_
            · intro k hk
              rw [Finset.mem_erase] at hk ⊢
              exact ⟨fun h => hk.1 (σ.injective h), Finset.mem_univ _⟩
            · intro k₁ _ k₂ _ h; exact σ.injective h
            · intro k hk
              refine ⟨σ.symm k, Finset.mem_erase.mpr
                ⟨fun h => (Finset.mem_erase.mp hk).1 (by rw [← h, Equiv.apply_symm_apply]),
                  Finset.mem_univ _⟩, Equiv.apply_symm_apply σ k⟩
            · intro k _; exact hfrob_lin k
      _ = N_L := Equiv.sum_comp σ (fun j => MvPolynomial.C (γ j) *
            ∏ k ∈ Finset.univ.erase j, A.linearPoly k)
  obtain ⟨G_F, hGF_map⟩ := exists_mvPoly_map_eq_of_frob_fixed hcard_nat A.prodPoly fun m => by
    have h := congrArg (fun P => P.coeff m) hfrob_prod
    rw [MvPolynomial.coeff_map] at h
    exact h
  obtain ⟨N_F, hNF_map⟩ := exists_mvPoly_map_eq_of_frob_fixed hcard_nat N_L fun m => by
    have h := congrArg (fun P => P.coeff m) hfrob_N
    rw [MvPolynomial.coeff_map] at h
    exact h
  have hGF_ne : G_F ≠ 0 := fun h0 => hA_ne (by rw [← hGF_map, h0, map_zero])
  let g_F : ChowlaDraft.PrincipalOpenRing F D G_F :=
    algebraMap (MvPolynomial (Fin D) F) (ChowlaDraft.PrincipalOpenRing F D G_F) N_F *
      ↑(IsLocalization.Away.algebraMap_isUnit (S := ChowlaDraft.PrincipalOpenRing F D G_F) G_F).unit⁻¹
  -- Step 3: Identify `baseChangePrincipalOpen F L D G_F g_F` with `A.phaseElem`!
  let eG : ChowlaDraft.PrincipalOpenRing L D (MvPolynomial.map ι G_F) ≃ₐ[L] A.complementRing :=
    localizationAwayCongr hGF_map
  have hg_base : eG (baseChangePrincipalOpen F L D G_F g_F) = A.phaseElem := by
    have hmul_A : algebraMap (MvPolynomial (Fin D) L) A.complementRing A.prodPoly * A.phaseElem =
        algebraMap (MvPolynomial (Fin D) L) A.complementRing N_L := by
      unfold AffineHyperplaneArrangement.phaseElem N_L
      rw [Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hprod_er : A.prodPoly = A.linearPoly j * ∏ k ∈ Finset.univ.erase j, A.linearPoly k :=
        (Finset.mul_prod_erase Finset.univ A.linearPoly (Finset.mem_univ j)).symm
      have hprod_alg : algebraMap (MvPolynomial (Fin D) L) A.complementRing A.prodPoly =
          algebraMap (MvPolynomial (Fin D) L) A.complementRing (A.linearPoly j) *
            algebraMap (MvPolynomial (Fin D) L) A.complementRing
              (∏ k ∈ Finset.univ.erase j, A.linearPoly k) := by
        rw [← map_mul, ← hprod_er]
      rw [hprod_alg, map_mul]
      have hcan : algebraMap (MvPolynomial (Fin D) L) A.complementRing (A.linearPoly j) *
          (↑(A.linearPoly_isUnit j).unit⁻¹ : A.complementRing) = 1 :=
        (A.linearPoly_isUnit j).unit.mul_inv
      rw [show A.coeff j = γ j from rfl]
      linear_combination (algebraMap (MvPolynomial (Fin D) L) A.complementRing
        (∏ k ∈ Finset.univ.erase j, A.linearPoly k) *
        algebraMap (MvPolynomial (Fin D) L) A.complementRing (MvPolynomial.C (γ j))) * hcan
    have hmul_g : algebraMap (MvPolynomial (Fin D) L) A.complementRing A.prodPoly *
        eG (baseChangePrincipalOpen F L D G_F g_F) =
        algebraMap (MvPolynomial (Fin D) L) A.complementRing N_L := by
      have h1 : algebraMap (MvPolynomial (Fin D) F) (ChowlaDraft.PrincipalOpenRing F D G_F) G_F * g_F =
          algebraMap (MvPolynomial (Fin D) F) (ChowlaDraft.PrincipalOpenRing F D G_F) N_F := by
        dsimp only [g_F]
        have hcan : algebraMap (MvPolynomial (Fin D) F) (ChowlaDraft.PrincipalOpenRing F D G_F) G_F *
            (↑(IsLocalization.Away.algebraMap_isUnit
                (S := ChowlaDraft.PrincipalOpenRing F D G_F) G_F).unit⁻¹ :
              ChowlaDraft.PrincipalOpenRing F D G_F) = 1 :=
          (IsLocalization.Away.algebraMap_isUnit
            (S := ChowlaDraft.PrincipalOpenRing F D G_F) G_F).unit.mul_inv
        linear_combination (algebraMap (MvPolynomial (Fin D) F)
          (ChowlaDraft.PrincipalOpenRing F D G_F) N_F) * hcan
      have h2 := congrArg (fun x => eG (baseChangePrincipalOpen F L D G_F x)) h1
      simp only [map_mul, baseChangePrincipalOpen_algebraMap] at h2
      have hL : eG (algebraMap (MvPolynomial (Fin D) L)
            (ChowlaDraft.PrincipalOpenRing L D (MvPolynomial.map (algebraMap F L) G_F))
            (MvPolynomial.map (algebraMap F L) G_F)) =
          algebraMap (MvPolynomial (Fin D) L) A.complementRing
            (MvPolynomial.map (algebraMap F L) G_F) :=
        localizationAwayCongr_algebraMap hGF_map _
      have hR : eG (algebraMap (MvPolynomial (Fin D) L)
            (ChowlaDraft.PrincipalOpenRing L D (MvPolynomial.map (algebraMap F L) G_F))
            (MvPolynomial.map (algebraMap F L) N_F)) =
          algebraMap (MvPolynomial (Fin D) L) A.complementRing
            (MvPolynomial.map (algebraMap F L) N_F) :=
        localizationAwayCongr_algebraMap hGF_map _
      rw [hL, hR] at h2
      have hG_alg : algebraMap (MvPolynomial (Fin D) L) A.complementRing
            (MvPolynomial.map (algebraMap F L) G_F) =
          algebraMap (MvPolynomial (Fin D) L) A.complementRing A.prodPoly :=
        congrArg _ hGF_map
      have hN_alg : algebraMap (MvPolynomial (Fin D) L) A.complementRing
            (MvPolynomial.map (algebraMap F L) N_F) =
          algebraMap (MvPolynomial (Fin D) L) A.complementRing N_L :=
        congrArg _ hNF_map
      rwa [hG_alg, hN_alg] at h2
    exact (IsLocalization.Away.algebraMap_isUnit (S := A.complementRing) A.prodPoly).mul_left_cancel
      (hmul_g.trans hmul_A.symm)
  -- Step 4: Verify vanishing outside `{D, D+1}` and Betti sum bound from Theorem B2 + `hBetti`!
  have hvanish : ∀ i : ℤ, i ≠ (D : ℤ) → i ≠ (D : ℤ) + 1 →
      letI : CharP L 2 := charP_of_injective_algebraMap ι.injective 2
      Module.finrank (ZMod 3)
        (asHcMod3 L D (MvPolynomial.map ι G_F) (baseChangePrincipalOpen F L D G_F g_F) i) = 0 := by
    intro i hi1 hi2
    obtain ⟨eHc⟩ := nonempty_asHcMod3_iso_of_algEquiv (baseChangePrincipalOpen F L D G_F g_F)
      A.phaseElem eG hg_base i
    have hZ : IsZero (asHcMod3 L D (MvPolynomial.map ι G_F)
        (baseChangePrincipalOpen F L D G_F g_F) i) :=
      (isZero_asHcMod3_of_isMDS hD C hMDS hactC i hi1 hi2).of_iso eHc
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have : Subsingleton (asHcMod3 L D (MvPolynomial.map ι G_F)
        (baseChangePrincipalOpen F L D G_F g_F) i) := subsingleton_of_isZero_moduleCat hZ
    exact Module.finrank_zero_of_subsingleton
  let B_nat : ℕ := ∑ r ∈ Finset.range (D + 1), 2 ^ r * Nat.choose K r
  have hsum :
      letI : CharP L 2 := charP_of_injective_algebraMap ι.injective 2
      Module.finrank (ZMod 3)
        (asHcMod3 L D (MvPolynomial.map ι G_F) (baseChangePrincipalOpen F L D G_F g_F) D) +
      Module.finrank (ZMod 3)
        (asHcMod3 L D (MvPolynomial.map ι G_F) (baseChangePrincipalOpen F L D G_F g_F) ((D : ℤ) + 1)) ≤
        B_nat := by
    obtain ⟨eD⟩ := nonempty_asHcMod3_iso_of_algEquiv (baseChangePrincipalOpen F L D G_F g_F)
      A.phaseElem eG hg_base D
    obtain ⟨eD1⟩ := nonempty_asHcMod3_iso_of_algEquiv (baseChangePrincipalOpen F L D G_F g_F)
      A.phaseElem eG hg_base ((D : ℤ) + 1)
    rw [LinearEquiv.finrank_eq eD.toLinearEquiv, LinearEquiv.finrank_eq eD1.toLinearEquiv]
    have hsub_pair : ({(D : ℤ), (D : ℤ) + 1} : Finset ℤ) ⊆ Finset.Icc (0 : ℤ) (2 * (D : ℤ)) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_Icc]
      rcases hx with rfl | rfl <;> omega
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun i => Module.finrank (ZMod 3) (asHcMod3 L D A.prodPoly A.phaseElem i))
      hsub_pair (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair (by omega)] at hle
    exact hle.trans (hBetti D K A hA_ne)
  -- Step 5: Apply `abs_sum_psi2_le_of_betti_bound` and match the finite-field character sum!
  have hBound := abs_sum_psi2_le_of_betti_bound hcard G_F hGF_ne g_F B_nat hvanish hsum
  have heval_iff : ∀ v : Fin D → F, MvPolynomial.eval v G_F ≠ 0 ↔
      ∀ j : Fin K, (∑ i : Fin D, ι (v i) * β j ^ (i : ℕ)) + u j ≠ 0 := fun v => by
    have h1 : ι (MvPolynomial.eval v G_F) =
        ∏ j : Fin K, ((∑ i : Fin D, ι (v i) * β j ^ (i : ℕ)) + u j) := by
      rw [← mvPoly_eval_map_comp ι v G_F, hGF_map]
      unfold AffineHyperplaneArrangement.prodPoly
      rw [map_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [vandermonde_linearPoly_eval]
    constructor
    · intro hne j
      have hprod_ne : ∏ r : Fin K, ((∑ i : Fin D, ι (v i) * β r ^ (i : ℕ)) + u r) ≠ 0 := by
        rw [← h1]; exact fun h0 => hne (ι.injective (h0.trans (map_zero ι).symm))
      exact Finset.prod_ne_zero_iff.mp hprod_ne j (Finset.mem_univ j)
    · intro hall h0
      have hprod0 : ∏ j : Fin K, ((∑ i : Fin D, ι (v i) * β j ^ (i : ℕ)) + u j) = 0 := by
        rw [← h1, h0, map_zero]
      rcases Finset.prod_eq_zero_iff.mp hprod0 with ⟨j, _, hj0⟩
      exact hall j hj0
  have heval_g : ∀ v : {v : Fin D → F // MvPolynomial.eval v G_F ≠ 0},
      evalPrincipalOpen G_F v g_F = phaseF v.1 := fun v => by
    apply ι.injective
    have hall := (heval_iff v.1).mp v.2
    rw [hphaseF v.1 hall]
    have hmul : MvPolynomial.eval v.1 G_F * evalPrincipalOpen G_F v g_F = MvPolynomial.eval v.1 N_F := by
      have h1 : algebraMap (MvPolynomial (Fin D) F) (ChowlaDraft.PrincipalOpenRing F D G_F) G_F * g_F =
          algebraMap (MvPolynomial (Fin D) F) (ChowlaDraft.PrincipalOpenRing F D G_F) N_F := by
        dsimp only [g_F]
        have hcan : algebraMap (MvPolynomial (Fin D) F) (ChowlaDraft.PrincipalOpenRing F D G_F) G_F *
            (↑(IsLocalization.Away.algebraMap_isUnit
                (S := ChowlaDraft.PrincipalOpenRing F D G_F) G_F).unit⁻¹ :
              ChowlaDraft.PrincipalOpenRing F D G_F) = 1 :=
          (IsLocalization.Away.algebraMap_isUnit
            (S := ChowlaDraft.PrincipalOpenRing F D G_F) G_F).unit.mul_inv
        linear_combination (algebraMap (MvPolynomial (Fin D) F)
          (ChowlaDraft.PrincipalOpenRing F D G_F) N_F) * hcan
      have h2 := congrArg (evalPrincipalOpen G_F v) h1
      rw [show evalPrincipalOpen G_F v
            (algebraMap (MvPolynomial (Fin D) F) (ChowlaDraft.PrincipalOpenRing F D G_F) G_F * g_F) =
          evalPrincipalOpen G_F v
            (algebraMap (MvPolynomial (Fin D) F) (ChowlaDraft.PrincipalOpenRing F D G_F) G_F) *
            evalPrincipalOpen G_F v g_F from
          map_mul ((ChowlaDraft.algHomAwayEquiv G_F).symm v) _ _,
        evalPrincipalOpen_algebraMap, evalPrincipalOpen_algebraMap] at h2
      exact h2
    have hmulL : ι (MvPolynomial.eval v.1 G_F) * ι (evalPrincipalOpen G_F v g_F) =
        ι (MvPolynomial.eval v.1 N_F) := by
      rw [← map_mul, hmul]
    have hGL : ι (MvPolynomial.eval v.1 G_F) =
        ∏ j : Fin K, ((∑ i : Fin D, ι (v.1 i) * β j ^ (i : ℕ)) + u j) := by
      rw [← mvPoly_eval_map_comp ι v.1 G_F, hGF_map]
      unfold AffineHyperplaneArrangement.prodPoly
      rw [map_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [vandermonde_linearPoly_eval]
    have hNL : ι (MvPolynomial.eval v.1 N_F) =
        ∑ j : Fin K, γ j * ∏ k ∈ Finset.univ.erase j,
          ((∑ i : Fin D, ι (v.1 i) * β k ^ (i : ℕ)) + u k) := by
      rw [← mvPoly_eval_map_comp ι v.1 N_F, hNF_map]
      unfold N_L
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, MvPolynomial.eval_C, map_prod]
      congr 1
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [vandermonde_linearPoly_eval]
    have hG_neL : ι (MvPolynomial.eval v.1 G_F) ≠ 0 := fun h0 =>
      v.2 (ι.injective (h0.trans (map_zero ι).symm))
    apply mul_left_cancel₀ hG_neL
    rw [hmulL, hNL, hGL, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsplit : ∏ r : Fin K, ((∑ i : Fin D, ι (v.1 i) * β r ^ (i : ℕ)) + u r) =
        ((∑ i : Fin D, ι (v.1 i) * β j ^ (i : ℕ)) + u j) *
        ∏ k ∈ Finset.univ.erase j, ((∑ i : Fin D, ι (v.1 i) * β k ^ (i : ℕ)) + u k) :=
      (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)).symm
    rw [hsplit]
    have hj_ne := hall j
    dsimp only [ι, F, L] at hj_ne ⊢
    field_simp [hj_ne]
  have hsum_eq :
      (∑ v ∈ Finset.univ.filter (fun v : Fin D → F =>
          ∀ j : Fin K, (∑ i : Fin D, ι (v i) * β j ^ (i : ℕ)) + u j ≠ 0),
          (psi2 a (phaseF v) : ℝ)) =
      ((∑ v : {v : Fin D → F // MvPolynomial.eval v G_F ≠ 0},
          psi2 a (evalPrincipalOpen G_F v g_F) : ℤ) : ℝ) := by
    rw [Int.cast_sum]
    symm
    refine Finset.sum_nbij (fun v => v.1) ?_ ?_ ?_ ?_
    · intro v _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (heval_iff v.1).mp v.2⟩
    · intro v₁ _ v₂ _ h; exact Subtype.ext h
    · intro v hv
      exact ⟨⟨v, (heval_iff v).mpr (Finset.mem_filter.mp hv).2⟩, Finset.mem_univ _, rfl⟩
    · intro v _; rw [heval_g v]
  rw [hsum_eq]
  refine hBound.trans ?_
  have hBcast : (B_nat : ℝ) = ∑ r ∈ Finset.range (D + 1), (2 : ℝ) ^ r * (Nat.choose K r : ℝ) := by
    simp [B_nat]
  rw [hBcast, hcard]

end VandermondeReduction

end ChowlaAndTwinPrimeOverFqT
