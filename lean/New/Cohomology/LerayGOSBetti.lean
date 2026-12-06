import New.Cohomology.ArtinSchreierBridge
import New.Cohomology.DerivedTruncation
import New.Cohomology.HyperplaneArrangement
import New.Cohomology.CurveGOS
import New.Cohomology.MDSVanishing
import New.Chowla.Assembly
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.ConstructibilityUnconditional
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.ConstructibleHomology
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.HomologyGeometricFibres
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.LowerShriekHomologyBaseChange
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.LocallyFreeProjectionFormula
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.OpenClosedTriangle
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.AffineLineNagata
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.ConstructibleKernelCokernel
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.FourierTransformFiniteStalks
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.RelativeAffineLineCompactSupport
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.AffineLineTopCompactSupportRankOne
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.RelativeKernelVanishing
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionModules.CompactSupportCurveFiniteness
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionModules.CompactSupportFiniteness
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactSupportCurves.ConstructibleBigSiteIndependence
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleSheaves.EtaleModuleFunctoriality
import StacksFrontier.AlgebraicGeometry.NagataCompactification.NoetherianCase
import StacksFrontier.AlgebraicGeometry.Different.TheDifferent.SmoothFlat

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-!
# Total Betti Bound for Characteristic-2 Artin–Schreier Sheaves on Hyperplane Complements

This file completes the formalization by proving **Theorem C1 (`sum_finrank_asHcMod3_le`)**
and discharging **`vandermondeASBound_char_two`** unconditionally:

1. **§1. Combinatorial Pascal Recurrence**:
   `bettiBound D K_hyp = ∑ r ∈ Finset.range (D + 1), 2 ^ r * Nat.choose K_hyp r` satisfies
   `bettiBound (D' + 1) K' + 2 * bettiBound D' K' = bettiBound (D' + 1) (K' + 1)`.
2. **§2. Unconditional Finiteness and Base Cases (`D = 0` and `K_hyp = 0`)**:
   * `module_finite_HcMod3_of_isConstructible` / `module_finite_asHcMod3`.
   * `D = 0`: `A.complementScheme ≅ Spec K`, `asSheafModN 3 A.phaseElem ≅ constSheafModN 3`,
     giving total Betti number `1 ≤ bettiBound 0 K_hyp`.
   * `K_hyp = 0`: affine-line Leray induction `H_c^i(𝔸^{D'+1}_K, ℤ/3) ≅ H_c^{i-2}(𝔸^{D'}_K, ℤ/3)`,
     giving total Betti number `1 = bettiBound D 0`.
3. **§3. Open–Closed Subadditivity, Projection Formula, and Constructibility on `𝔾_m`**:
   * `sum_finrank_HcMod3_openClosed_le` and `sum_finrank_asHcMod3_deleteLast_le`.
   * `isLocallyConstantWith_finrank_of_isFiniteTypeLocallyConstant_connected`.
   * `nonempty_homology_derivedLowerShriek_tensor_iso` (projection formula for `R π_!`).
   * `exists_gmFibre_and_isGmConstructible_projGm` (simultaneous generic fibre `t₀ : Kˣ` and
     `IsGmConstructible K ℳ_q r_q` for `ℳ_q = H^q(R π_! L_del_U)`).
4. **§4. Inductive Proof of Theorem C1 (`sum_finrank_asHcMod3_le`) & Master Bound
   (`vandermondeASBound_char_two`)**.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated MonoidalCategory
open AlgebraicGeometry Stacks.EtaleCohomology New.Cohomology New.Cohomology.AffineHyperplaneArrangement
open scoped Polynomial TensorProduct

namespace ChowlaAndTwinPrimeOverFqT

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
attribute [local instance] Sheaf.monoidalCategory isMonoidal_W_etaleModules
  etaleModuleInverseImageSheafPullbackMonoidal
  etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits
  etaleModuleRestriction_preservesFiniteLimits
  etaleModuleRestriction_preservesFiniteColimits
attribute [-instance] AlgebraicGeometry.Scheme.etaleSheaves_enoughInjectives
  Stacks.Models.RegularModelSituation.commRingR
  Stacks.Models.RegularModelSituation.isDomainR
  Stacks.Models.RegularModelSituation.isDiscreteValuationRingR
  Stacks.Models.RegularModelSituation.fieldK Stacks.Models.RegularModelSituation.algebraRK
  Stacks.Models.RegularModelSituation.isFractionRingRK Stacks.Models.RegularModelSituation.fieldk
  Stacks.Models.RegularModelSituation.algebraRk Stacks.Models.RegularModelSituation.isCurve
  Stacks.Models.RegularModelSituation.smooth Stacks.Models.RegularModelSituation.flat
  Stacks.Models.RegularModelSituation.locallyOfFiniteType
  Stacks.Models.RegularModelSituation.quasiCompact

/-! ## §1. Combinatorial Pascal Recurrence -/

section Combinatorics

/-- The total Betti number upper bound `B(D, K) = ∑_{r=0}^D 2^r * C(K, r)`. -/
def bettiBound (D K_hyp : ℕ) : ℕ :=
  ∑ r ∈ Finset.range (D + 1), 2 ^ r * Nat.choose K_hyp r

lemma bettiBound_zero_left (K_hyp : ℕ) : bettiBound 0 K_hyp = 1 := by
  simp [bettiBound]

lemma bettiBound_zero_right (D : ℕ) : bettiBound D 0 = 1 := by
  unfold bettiBound
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_zero_succ, mul_zero, Finset.sum_const_zero, zero_add, pow_zero,
    Nat.choose_zero_right, mul_one]

lemma bettiBound_mono_right (D K' : ℕ) : bettiBound D K' ≤ bettiBound D (K' + 1) := by
  unfold bettiBound
  refine Finset.sum_le_sum fun r _ => Nat.mul_le_mul_left _ (Nat.choose_le_succ K' r)

/-- Pascal recurrence for `bettiBound`: `B(D' + 1, K') + 2 * B(D', K') = B(D' + 1, K' + 1)`. -/
theorem pascal_betti_recurrence (D' K' : ℕ) :
    bettiBound (D' + 1) K' + 2 * bettiBound D' K' = bettiBound (D' + 1) (K' + 1) := by
  unfold bettiBound
  rw [Finset.sum_range_succ' (fun r => 2 ^ r * Nat.choose (K' + 1) r) (D' + 1)]
  rw [Finset.sum_range_succ' (fun r => 2 ^ r * Nat.choose K' r) (D' + 1)]
  have hterm :
      ∑ r ∈ Finset.range (D' + 1), 2 ^ (r + 1) * Nat.choose (K' + 1) (r + 1) =
        (∑ r ∈ Finset.range (D' + 1), 2 ^ (r + 1) * Nat.choose K' (r + 1)) +
          2 * ∑ r ∈ Finset.range (D' + 1), 2 ^ r * Nat.choose K' r := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Nat.choose_succ_succ, pow_succ]
    ring
  rw [hterm]
  simp only [pow_zero, Nat.choose_zero_right, mul_one]
  ring

end Combinatorics

/-! ## §2. Unconditional Finiteness and Base Cases (`D = 0` and `K_hyp = 0`) -/

section BaseCases

/-- Over a separably closed field `K`, `Γ(Spec K, constSheaf M) ≅ M`. -/
private def globalSectionsConstantSheafIso (K : Type) [Field K] [IsSepClosed K]
    (M : ModuleCat.{1} (ZMod 3)) :
    (etaleModuleGlobalSections.{0, 0} (ZMod 3) (Spec (.of K))).obj
        (etaleModuleConstantSheaf (ZMod 3) M (Spec (.of K))) ≅ M := by
  haveI : HasLimitsOfSize.{0, 0} (ModuleCat.{1} (ZMod 3)) := ModuleCat.hasLimitsOfSize.{0, 0, 1}
  haveI := isEquivalence_globalSections_of_isSepClosed K (ModuleCat.{1} (ZMod 3))
  exact (asIso ((constantSheafΓAdj (Spec (.of K)).smallEtaleTopology (ModuleCat.{1} (ZMod 3))).unit.app
    M)).symm

/-- Over a separably closed field `K`, `Γ(Spec K, constSheafModN 3 (Spec K))` has finrank `1`. -/
private lemma finrank_globalSections_constSheafMod3 (K : Type) [Field K] [IsSepClosed K] :
    Module.finrank (ZMod 3)
      ((etaleModuleGlobalSections.{0, 0} (ZMod 3) (Spec (.of K))).obj
        (constSheafModN 3 (Spec (.of K)))) = 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let e := globalSectionsConstantSheafIso K (ModuleCat.of (ZMod 3) (ULift.{1} (ZMod 3)))
  unfold constSheafModN
  rw [e.toLinearEquiv.finrank_eq]
  change Module.finrank (ZMod 3) (ULift.{1} (ZMod 3)) = 1
  rw [(ULift.moduleEquiv (R := ZMod 3) (M := ZMod 3)).finrank_eq, Module.finrank_self]

/-- Any constructible `ZMod 3`-sheaf on a separated finite-type scheme over an algebraically closed
field `K` has finite-dimensional compactly supported cohomology in every degree `q`. -/
lemma module_finite_HcMod3_of_isConstructible
    {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
    (j : CompactificationOf (Over.mk f))
    (ℱ : EtaleModules.{0, 0} (ZMod 3) X)
    (hℱ : IsConstructibleEtaleModule (ZMod 3) ℱ) (q : ℤ) :
    Module.Finite (ZMod 3) ((HcMod3 f j q).obj ℱ) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let B := BigEtaleSite.containing X
  have hXB : B.Contains X := BigEtaleSite.contains_containing X
  have hc : IsBigSiteConstructibleEtaleModule B (B.obj X hXB) (ZMod 3) ℱ :=
    (isConstructibleEtaleModule_iff_isConstructibleModuleSheaf (ZMod 3) B hXB ℱ).1 hℱ
  exact TorsionModules.module_finite_compactlySupportedCohomologyGroup_zmod B (B.obj X hXB) f j
    3 1 (fun _ _ g _ _ _ hdim _ ℓ _ r =>
      isConstructibleEtaleModule_rightDerivedConstantUnit_of_isNoetherian _ g hdim ℓ r)
    ℱ hc (isTorsionEtaleModule_zmod3 ℱ) q

/-- Unconditional finiteness of `asHcMod3` over an algebraically closed char-2 field. -/
lemma module_finite_asHcMod3
    {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    (D : ℕ) (G : MvPolynomial (Fin D) K) (g : ChowlaDraft.PrincipalOpenRing K D G) (q : ℤ) :
    Module.Finite (ZMod 3) (asHcMod3 K D G g q) := by
  let _ : Algebra (ZMod 2) (ChowlaDraft.PrincipalOpenRing K D G) :=
    algebraZMod2OfChar2 K (ChowlaDraft.PrincipalOpenRing K D G)
  exact module_finite_HcMod3_of_isConstructible
    (ChowlaDraft.specStructureMap K (ChowlaDraft.PrincipalOpenRing K D G))
    (ChowlaDraft.principalOpenCompactification K D G)
    (asSheafModN 3 g)
    (isConstructibleEtaleModule_of_isFiniteTypeLocallyConstant (ZMod 3)
      (isFiniteTypeLocallyConstant_asSheafModN3 g)) q

/-- **Base case `D = 0`**: for any `0`-dimensional arrangement with `A.prodPoly ≠ 0`,
`asHcMod3 K 0 A.prodPoly A.phaseElem 0` has finrank `1` and vanishes for `i ≠ 0`. -/
lemma finrank_asHcMod3_zero_dim
    {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    (K_hyp : ℕ) (A : AffineHyperplaneArrangement K 0 K_hyp) (hG : A.prodPoly ≠ 0) :
    Module.finrank (ZMod 3) (asHcMod3 K 0 A.prodPoly A.phaseElem 0) = 1 ∧
    ∀ i : ℤ, i ≠ 0 → IsZero (asHcMod3 K 0 A.prodPoly A.phaseElem i) := by
  let _ : Algebra (ZMod 2) A.complementRing := algebraZMod2OfChar2 K A.complementRing
  -- `A.complementRing ≃ₐ[K] K` since `MvPolynomial (Fin 0) K ≃ₐ[K] K` and `A.prodPoly ≠ 0`.
  let ePoly : MvPolynomial (Fin 0) K ≃ₐ[K] K := MvPolynomial.isEmptyAlgEquiv K (Fin 0)
  have hunit : IsUnit (ePoly A.prodPoly) :=
    isUnit_iff_ne_zero.mpr (fun h0 => hG (ePoly.injective (h0.trans (map_zero ePoly).symm)))
  let toK : A.complementRing →ₐ[K] K :=
    IsLocalization.Away.liftAlgHom (S := A.complementRing) A.prodPoly (f := ePoly.toAlgHom) hunit
  let eRing : A.complementRing ≃ₐ[K] K :=
    AlgEquiv.ofAlgHom toK (Algebra.ofId K A.complementRing)
      (by ext)
      (by
        refine IsLocalization.algHom_ext (Submonoid.powers A.prodPoly) ?_
        refine MvPolynomial.algHom_ext fun i => i.elim0)
  have hIsoToSpec : IsIso A.toSpec := by
    have hEq : A.toSpec = (Scheme.Spec.mapIso eRing.toRingEquiv.symm.toCommRingCatIso.op).hom := by
      unfold AffineHyperplaneArrangement.toSpec
      congr 1
    rw [hEq]
    infer_instance
  have : IsFinite A.toSpec := inferInstance
  -- Since `A.complementRing ≃ₐ[K] K` and `K` is algebraically closed, `A.phaseElem` has a root!
  have : Module.Finite K A.complementRing := Module.Finite.equiv eRing.symm.toLinearEquiv
  obtain ⟨r, hr⟩ := exists_as_root_of_module_finite_algClosed (K := K) (A := A.complementRing)
    A.phaseElem
  obtain ⟨eAS⟩ := nonempty_asSheafModN_iso_const_of_root A.phaseElem r hr
  -- Identify `asHcMod3` via `CompactificationOf.ofProper A.toSpec`
  let eComp : ∀ i : ℤ, asHcMod3 K 0 A.prodPoly A.phaseElem i ≅
      (HcMod3 A.toSpec (CompactificationOf.ofProper A.toSpec) i).obj
        (constSheafModN 3 A.complementScheme) := fun i =>
    (HcMod3_compactificationIso A.toSpec
      (ChowlaDraft.principalOpenCompactification K 0 A.prodPoly)
      (CompactificationOf.ofProper A.toSpec) i).app (asSheafModN 3 A.phaseElem) ≪≫
    (HcMod3 A.toSpec (CompactificationOf.ofProper A.toSpec) i).mapIso eAS
  refine ⟨?_, fun i hi => ?_⟩
  · let eqv : EtaleModules.{0, 0} (ZMod 3) (Spec (.of K)) ≌
        EtaleModules.{0, 0} (ZMod 3) A.complementScheme :=
      CategoryTheory.Equivalence.mk
        (etaleModuleInverseImage.{0, 0} (ZMod 3) A.toSpec)
        (etaleModuleInverseImage.{0, 0} (ZMod 3) (inv A.toSpec))
        ((etaleModuleInverseImageIdIso.{0, 0} (ZMod 3) (Spec (.of K))).symm ≪≫
          eqToIso (congrArg (etaleModuleInverseImage.{0, 0} (ZMod 3))
            (IsIso.inv_hom_id A.toSpec).symm) ≪≫
          etaleModuleInverseImageCompIso.{0, 0} (ZMod 3) (inv A.toSpec) A.toSpec)
        ((etaleModuleInverseImageCompIso.{0, 0} (ZMod 3) A.toSpec (inv A.toSpec)).symm ≪≫
          eqToIso (congrArg (etaleModuleInverseImage.{0, 0} (ZMod 3))
            (IsIso.hom_inv_id A.toSpec)) ≪≫
          etaleModuleInverseImageIdIso.{0, 0} (ZMod 3) A.complementScheme)
    have : (etaleModuleInverseImage.{0, 0} (ZMod 3) A.toSpec).IsEquivalence := eqv.isEquivalence_functor
    have : IsIso (etaleModuleInverseImageAdj.{0, 0} (ZMod 3) A.toSpec).unit :=
      (etaleModuleInverseImageAdj.{0, 0} (ZMod 3) A.toSpec).unit_isIso_of_L_fully_faithful
    have : IsIso ((etaleModuleInverseImageAdj.{0, 0} (ZMod 3) A.toSpec).unit.app
        (constSheafModN 3 (Spec (.of K)))) := NatIso.isIso_app_of_isIso _ _
    let e0 : asHcMod3 K 0 A.prodPoly A.phaseElem 0 ≅
        (etaleModuleGlobalSections.{0, 0} (ZMod 3) (Spec (.of K))).obj
          (constSheafModN 3 (Spec (.of K))) :=
      eComp 0 ≪≫
      HcMod3_zero_iso_globalSections_of_isFinite A.toSpec (constSheafModN 3 A.complementScheme) ≪≫
      ((etaleModuleGlobalSectionsDirectImageIso A.toSpec (ZMod 3)).app _).symm ≪≫
      (etaleModuleGlobalSections.{0, 0} (ZMod 3) (Spec (.of K))).mapIso
        ((etaleModuleDirectImage.{0, 0} (ZMod 3) A.toSpec).mapIso
          ((etaleModuleInverseImageConstantIso.{0, 0} (ZMod 3) A.toSpec).app _).symm ≪≫
          (asIso ((etaleModuleInverseImageAdj.{0, 0} (ZMod 3) A.toSpec).unit.app
            (constSheafModN 3 (Spec (.of K))))).symm)
    rw [e0.toLinearEquiv.finrank_eq]
    exact finrank_globalSections_constSheafMod3 K
  · exact (isZero_HcMod3_of_isFinite_ne_zero A.toSpec (constSheafModN 3 A.complementScheme) hi).of_iso
      (eComp i)

/-- **Base case `D = 0` Betti bound**. -/
theorem sum_finrank_asHcMod3_le_zero_dim
    {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    (K_hyp : ℕ) (A : AffineHyperplaneArrangement K 0 K_hyp) (hG : A.prodPoly ≠ 0) :
    ∑ i ∈ Finset.Icc (0 : ℤ) (2 * ((0 : ℕ) : ℤ)),
      Module.finrank (ZMod 3) (asHcMod3 K 0 A.prodPoly A.phaseElem i) ≤
        bettiBound 0 K_hyp := by
  have h := (finrank_asHcMod3_zero_dim K_hyp A hG).1
  rw [bettiBound_zero_left]
  simp [h]

/-! ### Base case `K_hyp = 0`: Affine-Line Leray Induction on `𝔸^D_K` -/

/-- Scheme-isomorphism invariance of `HcMod3`: if `α : Y ⟶ X` is an isomorphism over `Spec K`
(`α ≫ fX = fY`), then `H^i_c(Y, α⁻¹ G) ≅ H^i_c(X, G)` for any compactifications `jX, jY`. -/
private lemma nonempty_HcMod3_iso_of_schemeIso
    (K : Type) [Field K] {X Y : Scheme.{0}} (fX : X ⟶ Spec (.of K)) (fY : Y ⟶ Spec (.of K))
    [LocallyOfFiniteType fX] [QuasiCompact fX] [IsSeparated fX]
    [LocallyOfFiniteType fY] [QuasiCompact fY] [IsSeparated fY]
    (jX : CompactificationOf (Over.mk fX)) (jY : CompactificationOf (Over.mk fY))
    (α : Y ⟶ X) [IsIso α] (hα : α ≫ fX = fY)
    (G : EtaleModules.{0, 0} (ZMod 3) X) (i : ℤ) :
    Nonempty ((HcMod3 fY jY i).obj ((etaleModuleInverseImage.{0, 0} (ZMod 3) α).obj G) ≅
      (HcMod3 fX jX i).obj G) := by
  subst hα
  have : IsOpenImmersion α := IsOpenImmersion.of_isIso α
  let jY' : CompactificationOf (Over.mk (α ≫ fX)) := jX.restrictOpen α
  let Sα := (DerivedCategory.Plus.singleFunctor (EtaleModules.{0, 0} (ZMod 3) Y) 0).obj
    ((etaleModuleInverseImage.{0, 0} (ZMod 3) α).obj G)
  let SX := (DerivedCategory.Plus.singleFunctor (EtaleModules.{0, 0} (ZMod 3) X) 0).obj G
  let eComp : (derivedLowerShriek.{0, 0} (α ≫ fX) jY (ZMod 3)).obj Sα ≅
      (derivedLowerShriek.{0, 0} (α ≫ fX) jY' (ZMod 3)).obj Sα :=
    (derivedLowerShriekCompactificationIso (α ≫ fX) jY jY' (ZMod 3)).app
      ⟨Sα, isTorsionPlus_zmod3 Sα⟩
  let F₁ := etaleModuleExtensionByZero.{0, 0} (ZMod 3) (α ≫ jX.immersion)
  let F₂ := etaleModuleExtensionByZero.{0, 0} (ZMod 3) jX.immersion
  let eSh : F₁.obj ((etaleModuleInverseImage.{0, 0} (ZMod 3) α).obj G) ≅ F₂.obj G :=
    (etaleModuleExtensionByZeroCompIso.{0, 0} (ZMod 3) α jX.immersion).app _ ≪≫
      F₂.mapIso ((etaleModuleInverseImageExtensionByZeroIsoOfIsIso (ZMod 3) α).app G)
  let eDer1 : (etaleModuleDerivedExtensionByZero.{0, 0} (ZMod 3) jY'.immersion).obj Sα ≅
      (DerivedCategory.Plus.singleFunctor _ 0).obj
        (F₁.obj ((etaleModuleInverseImage.{0, 0} (ZMod 3) α).obj G)) :=
    F₁.rightDerivedFunctorPlusIsoMapDerivedCategoryPlus.app Sα ≪≫
      DerivedCategory.Plus.ι.preimageIso ((F₁.mapDerivedCategorySingleFunctor 0).app _)
  let eDer2 : (etaleModuleDerivedExtensionByZero.{0, 0} (ZMod 3) jX.immersion).obj SX ≅
      (DerivedCategory.Plus.singleFunctor _ 0).obj (F₂.obj G) :=
    F₂.rightDerivedFunctorPlusIsoMapDerivedCategoryPlus.app SX ≪≫
      DerivedCategory.Plus.ι.preimageIso ((F₂.mapDerivedCategorySingleFunctor 0).app G)
  let eLow : (derivedLowerShriek.{0, 0} (α ≫ fX) jY' (ZMod 3)).obj Sα ≅
      (derivedLowerShriek.{0, 0} fX jX (ZMod 3)).obj SX :=
    (etaleModuleDerivedDirectImage.{0, 0} (ZMod 3) jX.toBase).mapIso
      (eDer1 ≪≫ (DerivedCategory.Plus.singleFunctor _ 0).mapIso eSh ≪≫ eDer2.symm)
  exact ⟨(DerivedCategory.Plus.homologyFunctor _ i).mapIso
    ((etaleModuleDerivedGlobalSections.{0, 0} (ZMod 3) (Spec (.of K))).mapIso (eComp ≪≫ eLow))⟩

/-- Ring isomorphism `MvPolynomial (Fin D') K ⊗[ZMod 2] Polynomial (ZMod 2) ≃+* MvPolynomial (Fin (D' + 1)) K`. -/
private def mvPolySuccTensorEquiv (K : Type) [Field K] [Algebra (ZMod 2) K] (D' : ℕ) :
    (MvPolynomial (Fin D') K ⊗[ZMod 2] Polynomial (ZMod 2)) ≃+*
      MvPolynomial (Fin (D' + 1)) K := by
  let leftMap : MvPolynomial (Fin D') K →ₐ[ZMod 2] MvPolynomial (Fin (D' + 1)) K :=
    ringHomToAlgHomZMod2 (MvPolynomial.rename (R := K) Fin.succ).toRingHom
  let rightMap : Polynomial (ZMod 2) →ₐ[ZMod 2] MvPolynomial (Fin (D' + 1)) K :=
    Polynomial.aeval (MvPolynomial.X (0 : Fin (D' + 1)))
  let toS : (MvPolynomial (Fin D') K ⊗[ZMod 2] Polynomial (ZMod 2)) →ₐ[ZMod 2]
      MvPolynomial (Fin (D' + 1)) K :=
    Algebra.TensorProduct.lift leftMap rightMap (fun _ _ => Commute.all _ _)
  let incL : MvPolynomial (Fin D') K →+*
      (MvPolynomial (Fin D') K ⊗[ZMod 2] Polynomial (ZMod 2)) :=
    Algebra.TensorProduct.includeLeftRingHom
  let incR : Polynomial (ZMod 2) →+*
      (MvPolynomial (Fin D') K ⊗[ZMod 2] Polynomial (ZMod 2)) :=
    (Algebra.TensorProduct.includeRight (R := ZMod 2) (A := MvPolynomial (Fin D') K)
      (B := Polynomial (ZMod 2))).toRingHom
  let fromS : MvPolynomial (Fin (D' + 1)) K →+*
      (MvPolynomial (Fin D') K ⊗[ZMod 2] Polynomial (ZMod 2)) :=
    MvPolynomial.eval₂Hom (incL.comp MvPolynomial.C)
      (Fin.cons (incR Polynomial.X) (fun r => incL (MvPolynomial.X r)))
  have hleft : toS.toRingHom.comp fromS = RingHom.id (MvPolynomial (Fin (D' + 1)) K) := by
    refine MvPolynomial.ringHom_ext ?_ ?_
    · intro c
      simp only [RingHom.comp_apply, RingHom.id_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        fromS, MvPolynomial.eval₂Hom_C, incL]
      change toS (MvPolynomial.C c ⊗ₜ[ZMod 2] (1 : Polynomial (ZMod 2))) = MvPolynomial.C c
      dsimp only [toS]
      rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
      change MvPolynomial.rename Fin.succ (MvPolynomial.C c) = MvPolynomial.C c
      simp
    · intro i
      refine Fin.cases ?_ (fun r => ?_) i
      · simp only [RingHom.comp_apply, RingHom.id_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          fromS, MvPolynomial.eval₂Hom_X', Fin.cons_zero, incR]
        change toS ((1 : MvPolynomial (Fin D') K) ⊗ₜ[ZMod 2] Polynomial.X) = MvPolynomial.X 0
        dsimp only [toS]
        rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
        simp [rightMap]
      · simp only [RingHom.comp_apply, RingHom.id_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          fromS, MvPolynomial.eval₂Hom_X', Fin.cons_succ, incL]
        change toS (MvPolynomial.X r ⊗ₜ[ZMod 2] (1 : Polynomial (ZMod 2))) = MvPolynomial.X r.succ
        dsimp only [toS]
        rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
        change MvPolynomial.rename Fin.succ (MvPolynomial.X r) = MvPolynomial.X r.succ
        simp
  have hfrom_left : fromS.comp leftMap.toRingHom = incL := by
    refine MvPolynomial.ringHom_ext ?_ ?_
    · intro c
      change fromS (MvPolynomial.rename Fin.succ (MvPolynomial.C c)) = incL (MvPolynomial.C c)
      simp [fromS]
    · intro r
      change fromS (MvPolynomial.rename Fin.succ (MvPolynomial.X r)) = incL (MvPolynomial.X r)
      simp [fromS]
  have hfrom_right : fromS.comp rightMap.toRingHom = incR := by
    refine Polynomial.ringHom_ext ?_ ?_
    · intro c
      change fromS (rightMap (Polynomial.C c)) = incR (Polynomial.C c)
      rw [← Polynomial.algebraMap_eq, AlgHom.commutes]
      have h1 : algebraMap (ZMod 2) (MvPolynomial (Fin (D' + 1)) K) c =
          MvPolynomial.C (algebraMap (ZMod 2) K c) := rfl
      rw [h1]
      simp only [fromS, MvPolynomial.eval₂Hom_C]
      change algebraMap (ZMod 2) (MvPolynomial (Fin D') K) c ⊗ₜ[ZMod 2] (1 : Polynomial (ZMod 2)) =
        (1 : MvPolynomial (Fin D') K) ⊗ₜ[ZMod 2] algebraMap (ZMod 2) (Polynomial (ZMod 2)) c
      rw [← mul_one (algebraMap (ZMod 2) (MvPolynomial (Fin D') K) c), ← Algebra.smul_def,
        TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    · change fromS (rightMap Polynomial.X) = incR Polynomial.X
      simp [rightMap, fromS]
  have hright : fromS.comp toS.toRingHom = RingHom.id _ := by
    refine RingHom.ext fun z => ?_
    induction z using TensorProduct.inductionOn with
    | add x y hx hy =>
      simp only [RingHom.comp_apply, RingHom.id_apply, map_add] at hx hy ⊢
      rw [hx, hy]
    | tmul r p =>
      simp only [RingHom.comp_apply, RingHom.id_apply]
      change fromS (toS (r ⊗ₜ[ZMod 2] p)) = r ⊗ₜ[ZMod 2] p
      dsimp only [toS]
      rw [Algebra.TensorProduct.lift_tmul, map_mul]
      have hr : fromS (leftMap r) = incL r := congrArg (fun φ => φ r) hfrom_left
      have hp : fromS (rightMap p) = incR p := congrArg (fun φ => φ p) hfrom_right
      rw [hr, hp]
      change (r ⊗ₜ[ZMod 2] (1 : Polynomial (ZMod 2))) *
          ((1 : MvPolynomial (Fin D') K) ⊗ₜ[ZMod 2] p) = r ⊗ₜ[ZMod 2] p
      simp
  exact
    { toFun := toS.toRingHom
      invFun := fromS
      left_inv := RingHom.congr_fun hright
      right_inv := RingHom.congr_fun hleft
      map_mul' := toS.toRingHom.map_mul'
      map_add' := toS.toRingHom.map_add' }

private lemma mvPolySuccTensorEquiv_tmul_one (K : Type) [Field K] [Algebra (ZMod 2) K] (D' : ℕ)
    (r : MvPolynomial (Fin D') K) :
    mvPolySuccTensorEquiv K D' (r ⊗ₜ[ZMod 2] (1 : Polynomial (ZMod 2))) =
      MvPolynomial.rename Fin.succ r := by
  change Algebra.TensorProduct.lift
      (ringHomToAlgHomZMod2 (MvPolynomial.rename (R := K) Fin.succ).toRingHom)
      (Polynomial.aeval (MvPolynomial.X (0 : Fin (D' + 1)))) (fun _ _ => Commute.all _ _)
      (r ⊗ₜ[ZMod 2] (1 : Polynomial (ZMod 2))) = _
  rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]; rfl

private lemma mvPolySuccTensorEquiv_one_tmul (K : Type) [Field K] [Algebra (ZMod 2) K] (D' : ℕ)
    (p : Polynomial (ZMod 2)) :
    mvPolySuccTensorEquiv K D' ((1 : MvPolynomial (Fin D') K) ⊗ₜ[ZMod 2] p) =
      Polynomial.aeval (R := ZMod 2) (MvPolynomial.X (0 : Fin (D' + 1))) p := by
  change Algebra.TensorProduct.lift
      (ringHomToAlgHomZMod2 (MvPolynomial.rename (R := K) Fin.succ).toRingHom)
      (Polynomial.aeval (MvPolynomial.X (0 : Fin (D' + 1)))) (fun _ _ => Commute.all _ _)
      ((1 : MvPolynomial (Fin D') K) ⊗ₜ[ZMod 2] p) = _
  rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]

/-- Pullback square exhibiting `𝔸^{D'+1}_K ⟶ 𝔸^{D'}_K` as the base change of
`𝔸¹_{𝔽₂} ⟶ Spec 𝔽₂`. -/
private lemma isPullback_affineSpace_succ_over_ZMod2 (K : Type) [Field K] [Algebra (ZMod 2) K]
    (D' : ℕ) :
    let W : Scheme.{0} := Spec (.of (MvPolynomial (Fin D') K))
    let P : Scheme.{0} := Spec (.of (MvPolynomial (Fin (D' + 1)) K))
    let pr : P ⟶ W := Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := K) Fin.succ).toRingHom)
    let πW : W ⟶ Spec (.of (ZMod 2)) :=
      Spec.map (CommRingCat.ofHom (algebraMap (ZMod 2) (MvPolynomial (Fin D') K)))
    let T : P ⟶ Spec (.of (Polynomial (ZMod 2))) :=
      Spec.map (CommRingCat.ofHom
        (Polynomial.aeval (R := ZMod 2) (MvPolynomial.X (0 : Fin (D' + 1)) :
          MvPolynomial (Fin (D' + 1)) K)).toRingHom)
    IsPullback T pr (Stacks.ArtinSchreier.affineLineStructureMap (ZMod 2)) πW := by
  let eps := mvPolySuccTensorEquiv K D'
  have hP : IsPushout
      (CommRingCat.ofHom (algebraMap (ZMod 2) (MvPolynomial (Fin D') K)))
      (CommRingCat.ofHom (algebraMap (ZMod 2) (Polynomial (ZMod 2))))
      (CommRingCat.ofHom (MvPolynomial.rename (R := K) Fin.succ).toRingHom)
      (CommRingCat.ofHom
        (Polynomial.aeval (R := ZMod 2) (MvPolynomial.X (0 : Fin (D' + 1)) :
          MvPolynomial (Fin (D' + 1)) K)).toRingHom) := by
    refine (CommRingCat.isPushout_tensorProduct (ZMod 2) (MvPolynomial (Fin D') K)
      (Polynomial (ZMod 2))).of_iso
      (Iso.refl _) (Iso.refl _) (Iso.refl _) eps.toCommRingCatIso (by simp) (by simp) ?_ ?_
    · refine CommRingCat.hom_ext (RingHom.ext fun r => ?_)
      exact mvPolySuccTensorEquiv_tmul_one K D' r
    · refine CommRingCat.hom_ext (RingHom.ext fun p => ?_)
      exact mvPolySuccTensorEquiv_one_tmul K D' p
  exact isPullback_SpecMap_of_isPushout _ _ _ _ hP.flip

/-- Identify `asHcMod3 K n 1 0 k` with `H^k_c(Spec K[X_0,...,X_{n-1}], constSheafModN 3)` along
any structure morphism `f` equal to `Spec.map (algebraMap K _)`. -/
private lemma nonempty_asHcMod3_one_zero_iso_mvPoly
    {K : Type} [Field K] [CharP K 2] (n : ℕ)
    (f : Spec (.of (MvPolynomial (Fin n) K)) ⟶ Spec (.of K))
    (hf : f = Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin n) K))))
    [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
    (jSpec : CompactificationOf (Over.mk f)) (k : ℤ) :
    Nonempty (asHcMod3 K n (1 : MvPolynomial (Fin n) K) 0 k ≅
      (HcMod3 f jSpec k).obj
        (constSheafModN 3 (Spec (.of (MvPolynomial (Fin n) K))))) := by
  let : Algebra (ZMod 2) (Localization.Away (1 : MvPolynomial (Fin n) K)) :=
    algebraZMod2OfChar2 K _
  let toPoly : Localization.Away (1 : MvPolynomial (Fin n) K) →ₐ[K] MvPolynomial (Fin n) K :=
    IsLocalization.Away.liftAlgHom (S := Localization.Away (1 : MvPolynomial (Fin n) K)) 1
      (f := AlgHom.id K (MvPolynomial (Fin n) K)) isUnit_one
  let locOneEquiv : Localization.Away (1 : MvPolynomial (Fin n) K) ≃ₐ[K] MvPolynomial (Fin n) K :=
    AlgEquiv.ofAlgHom toPoly (IsScalarTower.toAlgHom K (MvPolynomial (Fin n) K) _)
      (by
        refine MvPolynomial.algHom_ext fun r => ?_
        change toPoly (algebraMap (MvPolynomial (Fin n) K) _ (MvPolynomial.X r)) = MvPolynomial.X r
        exact IsLocalization.Away.lift_eq 1 isUnit_one (MvPolynomial.X r))
      (by
        refine IsLocalization.algHom_ext (Submonoid.powers (1 : MvPolynomial (Fin n) K)) ?_
        refine MvPolynomial.algHom_ext fun r => ?_
        change algebraMap (MvPolynomial (Fin n) K) _
          (toPoly (algebraMap (MvPolynomial (Fin n) K) _ (MvPolynomial.X r))) =
          algebraMap (MvPolynomial (Fin n) K) _ (MvPolynomial.X r)
        have hX : toPoly (algebraMap (MvPolynomial (Fin n) K) _ (MvPolynomial.X r)) = MvPolynomial.X r :=
          IsLocalization.Away.lift_eq 1 isUnit_one (MvPolynomial.X r)
        rw [hX])
  obtain ⟨eAS0⟩ := nonempty_asSheafModN_iso_const_of_exists_root 3
    (0 : Localization.Away (1 : MvPolynomial (Fin n) K)) ⟨0, by simp⟩
  let α : Spec (.of (MvPolynomial (Fin n) K)) ⟶
      Spec (.of (Localization.Away (1 : MvPolynomial (Fin n) K))) :=
    Spec.map locOneEquiv.toRingEquiv.toCommRingCatIso.hom
  have : IsIso α := Functor.map_isIso Scheme.Spec locOneEquiv.toRingEquiv.toCommRingCatIso.hom.op
  have hα : α ≫ ChowlaDraft.specStructureMap K (Localization.Away (1 : MvPolynomial (Fin n) K)) = f := by
    rw [hf]
    dsimp only [α, ChowlaDraft.specStructureMap]
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun c => locOneEquiv.commutes c)
  obtain ⟨eIso⟩ := nonempty_HcMod3_iso_of_schemeIso K
    (ChowlaDraft.specStructureMap K (Localization.Away (1 : MvPolynomial (Fin n) K)))
    f (ChowlaDraft.principalOpenCompactification K n 1) jSpec α hα (constSheafModN 3 _) k
  let eHc1 := (HcMod3 (ChowlaDraft.specStructureMap K _)
    (ChowlaDraft.principalOpenCompactification K n 1) k).mapIso eAS0
  let eCst := (HcMod3 f jSpec k).mapIso
    ((etaleModuleInverseImageConstantIso.{0, 0} (ZMod 3) α).app
      (ModuleCat.of (ZMod 3) (ULift.{1} (ZMod 3))))
  exact ⟨eHc1 ≪≫ eIso.symm ≪≫ eCst⟩

/-- Step 2 of affine-line induction: `H²(R pr_! (pr⁻¹ constSheaf)) ≅ constSheaf` on `𝔸^{D'}_K`. -/
private lemma nonempty_homology_two_affineSpace_succ_iso
    (K : Type) [Field K] [Algebra (ZMod 2) K] [IsAlgClosed K] (D' : ℕ)
    (jA1 : CompactificationOf (Over.mk (Stacks.ArtinSchreier.affineLineStructureMap (ZMod 2)))) :
    let W : Scheme.{0} := Spec (.of (MvPolynomial (Fin D') K))
    let P : Scheme.{0} := Spec (.of (MvPolynomial (Fin (D' + 1)) K))
    let pr : P ⟶ W := Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := K) Fin.succ).toRingHom)
    let jpr : CompactificationOf (Over.mk pr) :=
      jA1.baseChange (isPullback_affineSpace_succ_over_ZMod2 K D')
    let G : EtaleModules.{0, 0} (ZMod 3) W := constSheafModN 3 W
    Nonempty ((DerivedCategory.Plus.homologyFunctor _ 2).obj
        ((derivedLowerShriek.{0, 0} pr jpr (ZMod 3)).obj
          ((DerivedCategory.Plus.singleFunctor _ 0).obj
            ((etaleModuleInverseImage.{0, 0} (ZMod 3) pr).obj G))) ≅ G) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let W : Scheme.{0} := Spec (.of (MvPolynomial (Fin D') K))
  let P : Scheme.{0} := Spec (.of (MvPolynomial (Fin (D' + 1)) K))
  let fW : W ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin D') K)))
  let pr : P ⟶ W := Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := K) Fin.succ).toRingHom)
  let πW : W ⟶ Spec (.of (ZMod 2)) :=
    Spec.map (CommRingCat.ofHom (algebraMap (ZMod 2) (MvPolynomial (Fin D') K)))
  let sK : Spec (.of K) ⟶ Spec (.of (ZMod 2)) := Stacks.Frobenius.specAlgebraMap (ZMod 2) K
  let T_map := Spec.map (CommRingCat.ofHom
    (Polynomial.aeval (R := ZMod 2) (MvPolynomial.X (0 : Fin (D' + 1)) :
      MvPolynomial (Fin (D' + 1)) K)).toRingHom)
  have hπW_fac : fW ≫ sK = πW := by
    dsimp only [fW, sK, πW, Stacks.Frobenius.specAlgebraMap]
    rw [← Spec.map_comp]; congr 1
  have sq := isPullback_affineSpace_succ_over_ZMod2 K D'
  let jpr : CompactificationOf (Over.mk pr) := jA1.baseChange sq
  let M₀ : ModuleCat.{1} (ZMod 3) := ModuleCat.of (ZMod 3) (ULift.{1} (ZMod 3))
  let G : EtaleModules.{0, 0} (ZMod 3) W := constSheafModN 3 W
  let K₀ := (DerivedCategory.Plus.singleFunctor
    (EtaleModules.{0, 0} (ZMod 3) (Spec (.of (Polynomial (ZMod 2))))) 0).obj
      ((affineLineConstantSheaf (ZMod 2) (ZMod 3)).obj M₀)
  have hq2 : IsUnit ((Fintype.card (ZMod 2) : ℕ) : ZMod 3) := by
    rw [ZMod.card 2]
    exact ⟨⟨(2 : ZMod 3), (2 : ZMod 3), rfl, rfl⟩, rfl⟩
  have := isIso_derivedLowerShriekBaseChange_app (ZMod 3) sq jA1 K₀
    (isTorsionPlus_of_finite (ZMod 3) _ K₀)
  let eShP : (etaleModuleInverseImage.{0, 0} (ZMod 3) T_map).obj
        ((affineLineConstantSheaf (ZMod 2) (ZMod 3)).obj M₀) ≅
      (etaleModuleInverseImage.{0, 0} (ZMod 3) pr).obj G :=
    (etaleModuleInverseImageConstantIso.{0, 0} (ZMod 3) T_map).app M₀ ≪≫
      ((etaleModuleInverseImageConstantIso.{0, 0} (ZMod 3) pr).app M₀).symm
  let eU : (etaleModuleDerivedInverseImagePlus.{0, 0} (ZMod 3) T_map).obj K₀ ≅
      (DerivedCategory.Plus.singleFunctor _ 0).obj
        ((etaleModuleInverseImage.{0, 0} (ZMod 3) pr).obj G) :=
    (Stacks.DerivedFunctor.exactMapDerivedCategoryPlusSingle
      (etaleModuleInverseImage.{0, 0} (ZMod 3) T_map) 0).app _ ≪≫
    (DerivedCategory.Plus.singleFunctor _ 0).mapIso eShP
  let ℋ := (DerivedCategory.Plus.homologyFunctor _ 2).obj
    ((derivedLowerShriek.{0, 0} (Stacks.ArtinSchreier.affineLineStructureMap (ZMod 2)) jA1
      (ZMod 3)).obj K₀)
  let eBC2 : (DerivedCategory.Plus.homologyFunctor _ 2).obj
        ((derivedLowerShriek.{0, 0} pr jpr (ZMod 3)).obj
          ((DerivedCategory.Plus.singleFunctor _ 0).obj
            ((etaleModuleInverseImage.{0, 0} (ZMod 3) pr).obj G))) ≅
      (etaleModuleInverseImage.{0, 0} (ZMod 3) πW).obj ℋ :=
    (DerivedCategory.Plus.homologyFunctor _ 2).mapIso
      ((derivedLowerShriek.{0, 0} pr jpr (ZMod 3)).mapIso eU.symm ≪≫
        (asIso ((derivedLowerShriekBaseChange.{0, 0} (ZMod 3) sq jA1).app K₀)).symm) ≪≫
    (etaleModuleInverseImageHomologyIso (ZMod 3) πW _ 2).symm
  let eFac : (etaleModuleInverseImage.{0, 0} (ZMod 3) πW).obj ℋ ≅
      (etaleModuleInverseImage.{0, 0} (ZMod 3) fW).obj
        ((etaleModuleInverseImage.{0, 0} (ZMod 3) sK).obj ℋ) :=
    eqToIso (congrArg (fun m => (etaleModuleInverseImage.{0, 0} (ZMod 3) m).obj ℋ) hπW_fac.symm) ≪≫
      (etaleModuleInverseImageCompIso.{0, 0} (ZMod 3) fW sK).app ℋ
  let ΓK := etaleModuleGlobalSections.{0, 0} (ZMod 3) (Spec (.of K))
  let eStalk : ΓK.obj ((etaleModuleInverseImage.{0, 0} (ZMod 3) sK).obj ℋ) ≅
      (compactSupportSheafCohomology (ZMod 3) (Stacks.ArtinSchreier.affineLineStructureMap (ZMod 2))
        jA1 K 2).obj ((affineLineConstantSheaf (ZMod 2) (ZMod 3)).obj M₀) :=
    ΓK.mapIso (etaleModuleInverseImageHomologyIso (ZMod 3) sK _ 2) ≪≫
    ((Stacks.DerivedFunctor.exactRightDerivedPlusHomologyIso ΓK 2).app _).symm ≪≫
    derivedLowerShriekSingleStalkIso (ZMod 3)
      (Stacks.ArtinSchreier.affineLineStructureMap (ZMod 2)) jA1 K _ 2
  obtain ⟨eLin⟩ := nonempty_linearEquiv_compactSupportSheafCohomology_two_constantSheaf_affineLine
    (ZMod 2) (ZMod 3) K hq2 jA1
  let eM : ΓK.obj ((etaleModuleInverseImage.{0, 0} (ZMod 3) sK).obj ℋ) ≅ M₀ :=
    eStalk ≪≫ (eLin.trans (ULift.moduleEquiv (R := ZMod 3) (M := ZMod 3)).symm).toModuleIso
  let eK : (etaleModuleInverseImage.{0, 0} (ZMod 3) sK).obj ℋ ≅ constSheafModN 3 (Spec (.of K)) :=
    (etaleModuleConstantSheafGlobalSectionsIso (ZMod 3) K _).symm ≪≫
      (constantSheaf (Spec (.of K)).smallEtaleTopology (ModuleCat.{1} (ZMod 3))).mapIso eM
  exact ⟨eBC2 ≪≫ eFac ≪≫ (etaleModuleInverseImage.{0, 0} (ZMod 3) fW).mapIso eK ≪≫
    (etaleModuleInverseImageConstantIso.{0, 0} (ZMod 3) fW).app M₀⟩

/-- Abstract Leray degree-2 shift: if `R pr_!(F[0])` is concentrated in degree `2` with
`H²(R pr_!(F[0])) ≅ G`, then `H^i_c(P, F) ≅ H^{i-2}_c(W, G)`. -/
private lemma nonempty_HcMod3_shift_two_of_concentrated
    {K : Type} [Field K] [IsSepClosed K] {W P : Scheme.{0}}
    (pr : P ⟶ W) (fW : W ⟶ Spec (.of K))
    [CompactSpace P] [QuasiSeparatedSpace P] [CompactSpace W] [QuasiSeparatedSpace W]
    [LocallyOfFiniteType pr] [IsSeparated pr]
    [LocallyOfFiniteType fW] [QuasiCompact fW] [IsSeparated fW]
    [LocallyOfFiniteType (pr ≫ fW)] [QuasiCompact (pr ≫ fW)] [IsSeparated (pr ≫ fW)]
    (jpr : CompactificationOf (Over.mk pr)) (jW : CompactificationOf (Over.mk fW))
    (jPf : CompactificationOf (Over.mk (pr ≫ fW)))
    (F : EtaleModules.{0, 0} (ZMod 3) P) (G : EtaleModules.{0, 0} (ZMod 3) W)
    (hZero : ∀ q : ℤ, q ≠ 2 →
      IsZero ((DerivedCategory.Plus.homologyFunctor _ q).obj
        ((derivedLowerShriek.{0, 0} pr jpr (ZMod 3)).obj
          ((DerivedCategory.Plus.singleFunctor _ 0).obj F))))
    (eH2 : (DerivedCategory.Plus.homologyFunctor _ 2).obj
      ((derivedLowerShriek.{0, 0} pr jpr (ZMod 3)).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj F)) ≅ G)
    (i : ℤ) :
    Nonempty ((HcMod3 (pr ≫ fW) jPf i).obj F ≅ (HcMod3 fW jW (i - 2)).obj G) := by
  let K_P := (DerivedCategory.Plus.singleFunctor (EtaleModules.{0, 0} (ZMod 3) P) 0).obj F
  let X := (derivedLowerShriek.{0, 0} pr jpr (ZMod 3)).obj K_P
  have : X.IsGE 2 := (DerivedCategory.Plus.isGE_iff X 2).2 fun q hq => hZero q (by omega)
  have : X.IsLE 2 := (DerivedCategory.Plus.isLE_iff X 2).2 fun q hq => hZero q (by omega)
  let eX : X ≅ (DerivedCategory.Plus.singleFunctor _ 2).obj G :=
    isoSingleOfIsGEOfIsLE X 2 ≪≫ (DerivedCategory.Plus.singleFunctor _ 2).mapIso eH2
  let hLeray : (HcMod3 (pr ≫ fW) jPf i).obj F ≅
      (compactlySupportedCohomologyGroup.{0, 0} K fW jW (ZMod 3) i).obj X :=
    (compactlySupportedCohomologyGroupLerayIso K pr fW jpr jW jPf (ZMod 3) i).app
      ⟨K_P, isTorsionPlus_zmod3 K_P⟩
  let F_W := compactlySupportedCohomology.{0, 0} K fW jW (ZMod 3) ⋙ DerivedCategory.Plus.ι
  let eShift : (compactlySupportedCohomologyGroup.{0, 0} K fW jW (ZMod 3) i).obj
        ((DerivedCategory.Plus.singleFunctor _ 2).obj G) ≅
      (HcMod3 fW jW (i - 2)).obj G :=
    (singleFunctorCompHomologyShiftIso F_W (i - 2) 2 i (by omega)).app G
  exact ⟨hLeray ≪≫ (compactlySupportedCohomologyGroup.{0, 0} K fW jW (ZMod 3) i).mapIso eX ≪≫
    eShift⟩

/-- Helper for `nonempty_asHcMod3_affineSpace_succ_iso` keeping `[Algebra (ZMod 2) K]` opaque. -/
private lemma nonempty_asHcMod3_affineSpace_succ_iso_aux
    {K : Type} [Field K] [CharP K 2] [Algebra (ZMod 2) K] [IsAlgClosed K] (D' : ℕ) (i : ℤ) :
    Nonempty (asHcMod3 K (D' + 1) (1 : MvPolynomial (Fin (D' + 1)) K) 0 i ≅
      asHcMod3 K D' (1 : MvPolynomial (Fin D') K) 0 (i - 2)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let W : Scheme.{0} := Spec (.of (MvPolynomial (Fin D') K))
  let P : Scheme.{0} := Spec (.of (MvPolynomial (Fin (D' + 1)) K))
  let fW : W ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin D') K)))
  let pr : P ⟶ W := Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := K) Fin.succ).toRingHom)
  let πW : W ⟶ Spec (.of (ZMod 2)) :=
    Spec.map (CommRingCat.ofHom (algebraMap (ZMod 2) (MvPolynomial (Fin D') K)))
  have hpr_comp : pr ≫ fW =
      Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin (D' + 1)) K))) := by
    dsimp only [pr, fW]
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun c => by simp)
  have hLFT_W : LocallyOfFiniteType fW :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr inferInstance)
  have hLFT_P : LocallyOfFiniteType (pr ≫ fW) := by
    rw [hpr_comp]
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr inferInstance)
  have hLFT_pr : LocallyOfFiniteType pr :=
    LocallyOfFiniteType.of_comp (f := pr) (g := fW) hLFT_P
  have : LocallyOfFiniteType (Stacks.ArtinSchreier.affineLineStructureMap (ZMod 2)) :=
    locallyOfFiniteType_specPolynomial (ZMod 2)
  have : IsNoetherian (Spec (.of (ZMod 2))) := inferInstance
  have : IsNoetherian (Spec (.of K)) := inferInstance
  obtain ⟨jA1⟩ := hasCompactification_of_isNoetherian (Stacks.ArtinSchreier.affineLineStructureMap (ZMod 2))
  obtain ⟨jW⟩ := hasCompactification_of_isNoetherian fW
  obtain ⟨jPf⟩ := hasCompactification_of_isNoetherian (pr ≫ fW)
  have sq := isPullback_affineSpace_succ_over_ZMod2 K D'
  let jpr : CompactificationOf (Over.mk pr) := jA1.baseChange sq
  let M₀ : ModuleCat.{1} (ZMod 3) := ModuleCat.of (ZMod 3) (ULift.{1} (ZMod 3))
  let G : EtaleModules.{0, 0} (ZMod 3) W := constSheafModN 3 W
  have hq2 : IsUnit ((Fintype.card (ZMod 2) : ℕ) : ZMod 3) := by
    rw [ZMod.card 2]
    exact ⟨⟨(2 : ZMod 3), (2 : ZMod 3), rfl, rfl⟩, rfl⟩
  have hG_fin : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (w : Spec (.of Ω) ⟶ W),
      Finite ((etaleModuleGlobalSections.{0, 0} (ZMod 3) (Spec (.of Ω))).obj
        ((etaleModuleInverseImage.{0, 0} (ZMod 3) w).obj G)) := fun Ω _ _ w => by
    let e := (etaleModuleGlobalSections.{0, 0} (ZMod 3) (Spec (.of Ω))).mapIso
      ((etaleModuleInverseImageConstantIso.{0, 0} (ZMod 3) w).app M₀) ≪≫
      globalSectionsConstantSheafIso Ω M₀
    exact Finite.of_equiv (ULift.{1} (ZMod 3)) e.symm.toLinearEquiv.toEquiv
  have hX_zero : ∀ q : ℤ, q ≠ 2 →
      IsZero ((DerivedCategory.Plus.homologyFunctor _ q).obj
        ((derivedLowerShriek.{0, 0} pr jpr (ZMod 3)).obj
          ((DerivedCategory.Plus.singleFunctor _ 0).obj
            ((etaleModuleInverseImage.{0, 0} (ZMod 3) pr).obj G)))) :=
    fun q hq =>
      isZero_homology_derivedLowerShriek_inverseImage_affineLine (ZMod 2) (ZMod 3) hq2 jA1 πW sq G
        hG_fin q hq
  obtain ⟨eH2'⟩ := nonempty_homology_two_affineSpace_succ_iso K D' jA1
  obtain ⟨eShift⟩ := nonempty_HcMod3_shift_two_of_concentrated pr fW jpr jW jPf
    ((etaleModuleInverseImage.{0, 0} (ZMod 3) pr).obj G) G hX_zero eH2' i
  obtain ⟨e1⟩ := nonempty_asHcMod3_one_zero_iso_mvPoly (K := K) (D' + 1) (pr ≫ fW) hpr_comp jPf i
  obtain ⟨e2⟩ := nonempty_asHcMod3_one_zero_iso_mvPoly (K := K) D' fW rfl jW (i - 2)
  exact ⟨e1 ≪≫
    (HcMod3 (pr ≫ fW) jPf i).mapIso ((etaleModuleInverseImageConstantIso.{0, 0} (ZMod 3) pr).app M₀).symm ≪≫
    eShift ≪≫ e2.symm⟩

/-- Inductive affine-line shift for constant mod-3 cohomology on `𝔸^D_K`:
`asHcMod3 K (D' + 1) 1 0 i ≅ asHcMod3 K D' 1 0 (i - 2)`. -/
private lemma nonempty_asHcMod3_affineSpace_succ_iso
    {K : Type} [Field K] [CharP K 2] [IsAlgClosed K] (D' : ℕ) (i : ℤ) :
    Nonempty (asHcMod3 K (D' + 1) (1 : MvPolynomial (Fin (D' + 1)) K) 0 i ≅
      asHcMod3 K D' (1 : MvPolynomial (Fin D') K) 0 (i - 2)) := by
  let : Algebra (ZMod 2) K := ZMod.algebra K 2
  exact nonempty_asHcMod3_affineSpace_succ_iso_aux D' i

/-- Exact mod-3 compactly supported cohomology of `𝔸^D_K`: finrank `1` in degree `2D`, and `0` in
all other degrees. -/
private lemma finrank_asHcMod3_affineSpace
    {K : Type} [Field K] [CharP K 2] [IsAlgClosed K] (D : ℕ) :
    Module.finrank (ZMod 3) (asHcMod3 K D (1 : MvPolynomial (Fin D) K) 0 (2 * (D : ℤ))) = 1 ∧
    ∀ i : ℤ, i ≠ 2 * (D : ℤ) → IsZero (asHcMod3 K D (1 : MvPolynomial (Fin D) K) 0 i) := by
  induction D with
  | zero =>
    let A0 : AffineHyperplaneArrangement K 0 0 :=
      { lin := fun j => j.elim0, const := fun j => j.elim0, coeff := fun j => j.elim0 }
    have hA0_prod : A0.prodPoly = 1 := rfl
    have hA0_phase : A0.phaseElem = 0 := rfl
    have h0 := finrank_asHcMod3_zero_dim 0 A0 (by rw [hA0_prod]; exact one_ne_zero)
    have hEq : ∀ i : ℤ, Nonempty (asHcMod3 K 0 (1 : MvPolynomial (Fin 0) K) 0 i ≅
        asHcMod3 K 0 A0.prodPoly A0.phaseElem i) := fun i =>
      nonempty_asHcMod3_iso_of_algEquiv 0 A0.phaseElem (localizationAwayCongr hA0_prod.symm)
        (by rw [map_zero, hA0_phase]) i
    refine ⟨?_, fun i hi => ?_⟩
    · obtain ⟨e⟩ := hEq 0
      rw [show 2 * ((0 : ℕ) : ℤ) = 0 by simp, e.toLinearEquiv.finrank_eq]
      exact h0.1
    · obtain ⟨e⟩ := hEq i
      exact (h0.2 i (by simpa using hi)).of_iso e
  | succ D' ih =>
    refine ⟨?_, fun i hi => ?_⟩
    · obtain ⟨e⟩ := nonempty_asHcMod3_affineSpace_succ_iso (K := K) D' (2 * ((D' + 1 : ℕ) : ℤ))
      have heq : 2 * ((D' + 1 : ℕ) : ℤ) - 2 = 2 * (D' : ℤ) := by push_cast; ring
      rw [e.toLinearEquiv.finrank_eq, heq]
      exact ih.1
    · obtain ⟨e⟩ := nonempty_asHcMod3_affineSpace_succ_iso (K := K) D' i
      exact (ih.2 (i - 2) (by push_cast at hi; omega)).of_iso e

/-- **Base case `K_hyp = 0` Betti bound**: total mod-3 Betti number of `𝔸^D_K` is `1 = B(D, 0)`. -/
theorem sum_finrank_asHcMod3_le_zero_hyp
    {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    (D : ℕ) (A : AffineHyperplaneArrangement K D 0) :
    ∑ i ∈ Finset.Icc (0 : ℤ) (2 * (D : ℤ)),
      Module.finrank (ZMod 3) (asHcMod3 K D A.prodPoly A.phaseElem i) ≤
        bettiBound D 0 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hprod : A.prodPoly = 1 := rfl
  have hphase : A.phaseElem = 0 := rfl
  have hEq : ∀ i : ℤ, Nonempty (asHcMod3 K D A.prodPoly A.phaseElem i ≅
      asHcMod3 K D (1 : MvPolynomial (Fin D) K) 0 i) := fun i =>
    nonempty_asHcMod3_iso_of_algEquiv A.phaseElem 0 (localizationAwayCongr hprod)
      (by rw [hphase, map_zero]) i
  obtain ⟨htop, hvan⟩ := finrank_asHcMod3_affineSpace (K := K) D
  rw [bettiBound_zero_right]
  have hsum :
      ∑ i ∈ Finset.Icc (0 : ℤ) (2 * (D : ℤ)),
        Module.finrank (ZMod 3) (asHcMod3 K D A.prodPoly A.phaseElem i) = 1 := by
    rw [Finset.sum_eq_single (2 * (D : ℤ))]
    · obtain ⟨e⟩ := hEq (2 * (D : ℤ))
      rw [e.toLinearEquiv.finrank_eq]
      exact htop
    · intro i _ hne
      obtain ⟨e⟩ := hEq i
      exact finrank_eq_zero_of_isZero_moduleCat ((hvan i hne).of_iso e)
    · intro hnot
      exact absurd (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) hnot
  omega

end BaseCases

/-! ## §3. Open–Closed Subadditivity, Projection Formula, and Constructibility on `𝔾_m` -/

section OpenClosedAndGmProjection

/-! ### §3.1. Open–Closed Betti Subadditivity -/

/-- Open–closed Betti subadditivity for mod-3 compactly supported cohomology: for an open-closed
decomposition `U ↪ X ← Z` over `Spec K`,
`∑_{i=0}^m dim H^i_c(U, jU⁻¹ ℱ) ≤ ∑_{i=0}^m dim H^i_c(X, ℱ) + ∑_{i=0}^{m-1} dim H^i_c(Z, iZ⁻¹ ℱ)`. -/
lemma sum_finrank_HcMod3_openClosed_le
    {K : Type} [Field K] [IsSepClosed K] {X U Z : Scheme.{0}}
    (fX : X ⟶ Spec (.of K)) [LocallyOfFiniteType fX] [QuasiCompact fX] [IsSeparated fX]
    (jX : CompactificationOf (Over.mk fX))
    (jU : U ⟶ X) [IsOpenImmersion jU]
    (iZ : Z ⟶ X) [IsClosedImmersion iZ]
    (hij : Set.range jU.base = (Set.range iZ.base)ᶜ)
    [LocallyOfFiniteType (jU ≫ fX)] [QuasiCompact (jU ≫ fX)] [IsSeparated (jU ≫ fX)]
    [LocallyOfFiniteType (iZ ≫ fX)] [QuasiCompact (iZ ≫ fX)] [IsSeparated (iZ ≫ fX)]
    (ℱ : EtaleModules.{0, 0} (ZMod 3) X) (m : ℕ)
    (hFinU : ∀ i ∈ Finset.Icc (0 : ℤ) (m : ℤ),
      Module.Finite (ZMod 3) ((HcMod3 (jU ≫ fX) (jX.restrictOpen jU) i).obj
        ((etaleModuleInverseImage.{0, 0} (ZMod 3) jU).obj ℱ)))
    (hFinX : ∀ i ∈ Finset.Icc (0 : ℤ) (m : ℤ),
      Module.Finite (ZMod 3) ((HcMod3 fX jX i).obj ℱ))
    (hFinZ : ∀ i ∈ Finset.Icc (0 : ℤ) ((m : ℤ) - 1),
      Module.Finite (ZMod 3) ((HcMod3 (iZ ≫ fX) (jX.restrictClosed iZ) i).obj
        ((etaleModuleInverseImage.{0, 0} (ZMod 3) iZ).obj ℱ))) :
    ∑ i ∈ Finset.Icc (0 : ℤ) (m : ℤ),
      Module.finrank (ZMod 3) ((HcMod3 (jU ≫ fX) (jX.restrictOpen jU) i).obj
        ((etaleModuleInverseImage.{0, 0} (ZMod 3) jU).obj ℱ)) ≤
    (∑ i ∈ Finset.Icc (0 : ℤ) (m : ℤ),
      Module.finrank (ZMod 3) ((HcMod3 fX jX i).obj ℱ)) +
    (∑ i ∈ Finset.Icc (0 : ℤ) ((m : ℤ) - 1),
      Module.finrank (ZMod 3) ((HcMod3 (iZ ≫ fX) (jX.restrictClosed iZ) i).obj
        ((etaleModuleInverseImage.{0, 0} (ZMod 3) iZ).obj ℱ))) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨a, b, c, hT⟩ := exists_distTriang_HcMod3_openClosed fX jX jU iZ hij ℱ
  let T := Triangle.mk a b c
  let H (i : ℤ) := DerivedCategory.homologyFunctor (ModuleCat.{1} (ZMod 3)) i
  have hstep : ∀ i ∈ Finset.Icc (0 : ℤ) (m : ℤ),
      Module.finrank (ZMod 3) ((HcMod3 (jU ≫ fX) (jX.restrictOpen jU) i).obj
        ((etaleModuleInverseImage.{0, 0} (ZMod 3) jU).obj ℱ)) ≤
      Module.finrank (ZMod 3) ((HcMod3 fX jX i).obj ℱ) +
      Module.finrank (ZMod 3) ((HcMod3 (iZ ≫ fX) (jX.restrictClosed iZ) (i - 1)).obj
        ((etaleModuleInverseImage.{0, 0} (ZMod 3) iZ).obj ℱ)) := by
    intro i hi
    have hFU : Module.Finite (ZMod 3) ((H i).obj T.obj₁) := hFinU i hi
    have hFX : Module.Finite (ZMod 3) ((H i).obj T.obj₂) := hFinX i hi
    have hFZ : Module.Finite (ZMod 3) ((H (i - 1)).obj T.obj₃) := by
      rcases eq_or_lt_of_le (Finset.mem_Icc.mp hi).1 with rfl | hpos
      · exact module_finite_of_isZero_moduleCat
          (isZero_compactlySupportedCohomologyGroup_single_of_neg K (iZ ≫ fX)
            (jX.restrictClosed iZ) (ZMod 3) _ (0 - 1) (by omega))
      · exact hFinZ (i - 1) (Finset.mem_Icc.mpr ⟨by omega, by have := (Finset.mem_Icc.mp hi).2; omega⟩)
    have hex : LinearMap.range (DerivedCategory.HomologySequence.δ T (i - 1) i (by omega)).hom =
        LinearMap.ker ((H i).map T.mor₁).hom :=
      (DerivedCategory.HomologySequence.exact₁ T hT (i - 1) i (by omega)).moduleCat_range_eq_ker
    have hdim := finrank_eq_finrank_range_add_finrank_range
      (DerivedCategory.HomologySequence.δ T (i - 1) i (by omega)).hom ((H i).map T.mor₁).hom hex
    have hle1 : Module.finrank (ZMod 3)
          (LinearMap.range (DerivedCategory.HomologySequence.δ T (i - 1) i (by omega)).hom) ≤
        Module.finrank (ZMod 3) ((H (i - 1)).obj T.obj₃) :=
      LinearMap.finrank_range_le _
    have hle2 : Module.finrank (ZMod 3) (LinearMap.range ((H i).map T.mor₁).hom) ≤
        Module.finrank (ZMod 3) ((H i).obj T.obj₂) :=
      Submodule.finrank_le _
    change Module.finrank (ZMod 3) ((H i).obj T.obj₁) ≤
      Module.finrank (ZMod 3) ((H i).obj T.obj₂) + Module.finrank (ZMod 3) ((H (i - 1)).obj T.obj₃)
    dsimp only [H] at hdim hle1 hle2 ⊢
    omega
  have hsum := Finset.sum_le_sum hstep
  rw [Finset.sum_add_distrib] at hsum
  refine hsum.trans (Nat.add_le_add_left ?_ _)
  have hzero_neg : Module.finrank (ZMod 3)
      ((HcMod3 (iZ ≫ fX) (jX.restrictClosed iZ) (0 - 1)).obj
        ((etaleModuleInverseImage.{0, 0} (ZMod 3) iZ).obj ℱ)) = 0 :=
    finrank_eq_zero_of_isZero_moduleCat
      (isZero_compactlySupportedCohomologyGroup_single_of_neg K (iZ ≫ fX)
        (jX.restrictClosed iZ) (ZMod 3) _ (0 - 1) (by omega))
  have hshift :
      ∑ i ∈ Finset.Icc (0 : ℤ) (m : ℤ),
        Module.finrank (ZMod 3) ((HcMod3 (iZ ≫ fX) (jX.restrictClosed iZ) (i - 1)).obj
          ((etaleModuleInverseImage.{0, 0} (ZMod 3) iZ).obj ℱ)) =
      ∑ i ∈ Finset.Icc (0 : ℤ) ((m : ℤ) - 1),
        Module.finrank (ZMod 3) ((HcMod3 (iZ ≫ fX) (jX.restrictClosed iZ) i).obj
          ((etaleModuleInverseImage.{0, 0} (ZMod 3) iZ).obj ℱ)) := by
    have hsplit : Finset.Icc (0 : ℤ) (m : ℤ) = insert 0 (Finset.Icc (1 : ℤ) (m : ℤ)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), hzero_neg, zero_add]
    refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_Icc] at hi ⊢; omega
    · intro i₁ _ i₂ _ h; omega
    · intro j hj; refine ⟨j + 1, ?_, by omega⟩; rw [Finset.mem_Icc] at hj ⊢; omega
    · intro i _; rfl
  exact le_of_eq hshift

/-- Open–closed Betti subadditivity for deleting the last hyperplane of an arrangement:
`∑ dim H^i_c(U, L_{del}|_U) ≤ ∑ dim H^i_c(U_{del}, L_{del}) + ∑ dim H^i_c(Z, L_Z)`. -/
theorem sum_finrank_asHcMod3_deleteLast_le
    {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    {D' K' : ℕ} (A : AffineHyperplaneArrangement K (D' + 1) (K' + 1))
    (hlast : A.lin (Fin.last K') ≠ 0) :
    letI : Algebra (ZMod 2) A.complementRing := algebraZMod2OfChar2 K A.complementRing
    ∑ i ∈ Finset.Icc (0 : ℤ) (2 * ((D' + 1 : ℕ) : ℤ)),
      Module.finrank (ZMod 3)
        (asHcMod3 K (D' + 1) A.prodPoly (A.deleteLastToComplAlgHom A.deleteLast.phaseElem) i) ≤
    (∑ i ∈ Finset.Icc (0 : ℤ) (2 * ((D' + 1 : ℕ) : ℤ)),
      Module.finrank (ZMod 3)
        (asHcMod3 K (D' + 1) A.deleteLast.prodPoly A.deleteLast.phaseElem i)) +
    (∑ i ∈ Finset.Icc (0 : ℤ) (2 * (D' : ℤ)),
      Module.finrank (ZMod 3)
        (asHcMod3 K D' (A.restrictLast hlast).prodPoly (A.restrictLast hlast).phaseElem i)) := by
  let : Algebra (ZMod 2) A.complementRing := algebraZMod2OfChar2 K A.complementRing
  let : Algebra (ZMod 2) A.deleteLast.complementRing :=
    algebraZMod2OfChar2 K A.deleteLast.complementRing
  let : Algebra (ZMod 2) (A.restrictLast hlast).complementRing :=
    algebraZMod2OfChar2 K (A.restrictLast hlast).complementRing
  let jX := ChowlaDraft.principalOpenCompactification K (D' + 1) A.deleteLast.prodPoly
  let jU := A.deleteLastOpenImmersion
  let iZ := A.restrictLastClosedImmersion hlast
  have hij : Set.range jU.base = (Set.range iZ.base)ᶜ := by
    have h := A.range_restrictLastClosedImmersion_eq_compl hlast
    change Set.range iZ.base = (Set.range jU.base)ᶜ at h
    rw [h, compl_compl]
  have hcompU : jU ≫ A.deleteLast.toSpec = A.toSpec := A.deleteLastOpenImmersion_comp_toSpec
  have hcompZ : iZ ≫ A.deleteLast.toSpec = (A.restrictLast hlast).toSpec :=
    A.restrictLastClosedImmersion_comp_toSpec hlast
  have : LocallyOfFiniteType (jU ≫ A.deleteLast.toSpec) := by rw [hcompU]; infer_instance
  have : QuasiCompact (jU ≫ A.deleteLast.toSpec) := by rw [hcompU]; infer_instance
  have : IsSeparated (jU ≫ A.deleteLast.toSpec) := by rw [hcompU]; infer_instance
  have : LocallyOfFiniteType (iZ ≫ A.deleteLast.toSpec) := by rw [hcompZ]; infer_instance
  have : QuasiCompact (iZ ≫ A.deleteLast.toSpec) := by rw [hcompZ]; infer_instance
  have : IsSeparated (iZ ≫ A.deleteLast.toSpec) := by rw [hcompZ]; infer_instance
  let ℱ := asSheafModN 3 A.deleteLast.phaseElem
  -- Identify `jU⁻¹ ℱ ≅ asSheafModN 3 (deleteLastToComplAlgHom deleteLast.phaseElem)`
  obtain ⟨eShU⟩ := nonempty_inverseImage_asSheafModN_iso 3 A.deleteLastToComplAlgHom.toRingHom
    A.deleteLast.phaseElem (A.deleteLastToComplAlgHom A.deleteLast.phaseElem) rfl
  -- Identify `iZ⁻¹ ℱ ≅ asSheafModN 3 (restrictLast hlast).phaseElem`
  obtain ⟨eShZ⟩ := nonempty_inverseImage_asSheafModN_iso 3
    ((A.restrictLastQuotientEquiv hlast).toAlgHom.comp (Ideal.Quotient.mkₐ K _)).toRingHom
    A.deleteLast.phaseElem (A.restrictLast hlast).phaseElem
    (A.restrictLastQuotientEquiv_mk_phaseElem hlast)
  -- Identify cohomology groups on `U` and `Z` with `asHcMod3`
  have eHcU : ∀ i : ℤ, Nonempty ((HcMod3 (jU ≫ A.deleteLast.toSpec) (jX.restrictOpen jU) i).obj
        ((etaleModuleInverseImage.{0, 0} (ZMod 3) jU).obj ℱ) ≅
      asHcMod3 K (D' + 1) A.prodPoly (A.deleteLastToComplAlgHom A.deleteLast.phaseElem) i) := by
    intro i
    obtain ⟨e1⟩ := nonempty_HcMod3_iso_of_schemeIso K A.toSpec (jU ≫ A.deleteLast.toSpec)
      (ChowlaDraft.principalOpenCompactification K (D' + 1) A.prodPoly) (jX.restrictOpen jU)
      (𝟙 A.complementScheme) (by rw [Category.id_comp]; exact hcompU.symm)
      (asSheafModN 3 (A.deleteLastToComplAlgHom A.deleteLast.phaseElem)) i
    let eId := (etaleModuleInverseImageIdIso.{0, 0} (ZMod 3) A.complementScheme).app
      (asSheafModN 3 (A.deleteLastToComplAlgHom A.deleteLast.phaseElem))
    exact ⟨(HcMod3 (jU ≫ A.deleteLast.toSpec) (jX.restrictOpen jU) i).mapIso
        (eShU ≪≫ eId.symm) ≪≫ e1⟩
  have eHcZ : ∀ i : ℤ, Nonempty ((HcMod3 (iZ ≫ A.deleteLast.toSpec) (jX.restrictClosed iZ) i).obj
        ((etaleModuleInverseImage.{0, 0} (ZMod 3) iZ).obj ℱ) ≅
      asHcMod3 K D' (A.restrictLast hlast).prodPoly (A.restrictLast hlast).phaseElem i) := by
    intro i
    obtain ⟨e1⟩ := nonempty_HcMod3_iso_of_schemeIso K (A.restrictLast hlast).toSpec
      (iZ ≫ A.deleteLast.toSpec)
      (ChowlaDraft.principalOpenCompactification K D' (A.restrictLast hlast).prodPoly)
      (jX.restrictClosed iZ) (𝟙 (A.restrictLast hlast).complementScheme)
      (by rw [Category.id_comp]; exact hcompZ.symm)
      (asSheafModN 3 (A.restrictLast hlast).phaseElem) i
    let eId := (etaleModuleInverseImageIdIso.{0, 0} (ZMod 3) (A.restrictLast hlast).complementScheme).app
      (asSheafModN 3 (A.restrictLast hlast).phaseElem)
    exact ⟨(HcMod3 (iZ ≫ A.deleteLast.toSpec) (jX.restrictClosed iZ) i).mapIso
        (eShZ ≪≫ eId.symm) ≪≫ e1⟩
  have hMain := sum_finrank_HcMod3_openClosed_le A.deleteLast.toSpec jX jU iZ hij ℱ (2 * (D' + 1))
    (fun i _ => by
      obtain ⟨e⟩ := eHcU i
      have := module_finite_asHcMod3 (K := K) (D' + 1) A.prodPoly
        (A.deleteLastToComplAlgHom A.deleteLast.phaseElem) i
      exact module_finite_of_iso_moduleCat e.symm)
    (fun i _ => module_finite_asHcMod3 (K := K) (D' + 1) A.deleteLast.prodPoly A.deleteLast.phaseElem i)
    (fun i _ => by
      obtain ⟨e⟩ := eHcZ i
      have := module_finite_asHcMod3 (K := K) D' (A.restrictLast hlast).prodPoly
        (A.restrictLast hlast).phaseElem i
      exact module_finite_of_iso_moduleCat e.symm)
  have hEqU :
      ∑ i ∈ Finset.Icc (0 : ℤ) (2 * ((D' + 1 : ℕ) : ℤ)),
        Module.finrank (ZMod 3)
          (asHcMod3 K (D' + 1) A.prodPoly (A.deleteLastToComplAlgHom A.deleteLast.phaseElem) i) =
      ∑ i ∈ Finset.Icc (0 : ℤ) ((2 * (D' + 1) : ℕ) : ℤ),
        Module.finrank (ZMod 3) ((HcMod3 (jU ≫ A.deleteLast.toSpec) (jX.restrictOpen jU) i).obj
          ((etaleModuleInverseImage.{0, 0} (ZMod 3) jU).obj ℱ)) := by
    refine Finset.sum_congr (by push_cast; rfl) fun i _ => ?_
    obtain ⟨e⟩ := eHcU i
    exact (finrank_eq_of_iso_moduleCat e).symm
  have hEqX :
      ∑ i ∈ Finset.Icc (0 : ℤ) ((2 * (D' + 1) : ℕ) : ℤ),
        Module.finrank (ZMod 3) ((HcMod3 A.deleteLast.toSpec jX i).obj ℱ) =
      ∑ i ∈ Finset.Icc (0 : ℤ) (2 * ((D' + 1 : ℕ) : ℤ)),
        Module.finrank (ZMod 3)
          (asHcMod3 K (D' + 1) A.deleteLast.prodPoly A.deleteLast.phaseElem i) :=
    Finset.sum_congr (by push_cast; rfl) fun _ _ => rfl
  have hEqZ :
      ∑ i ∈ Finset.Icc (0 : ℤ) (((2 * (D' + 1) : ℕ) : ℤ) - 1),
        Module.finrank (ZMod 3) ((HcMod3 (iZ ≫ A.deleteLast.toSpec) (jX.restrictClosed iZ) i).obj
          ((etaleModuleInverseImage.{0, 0} (ZMod 3) iZ).obj ℱ)) =
      ∑ i ∈ Finset.Icc (0 : ℤ) (2 * (D' : ℤ)),
        Module.finrank (ZMod 3)
          (asHcMod3 K D' (A.restrictLast hlast).prodPoly (A.restrictLast hlast).phaseElem i) := by
    have hstep1 :
        ∑ i ∈ Finset.Icc (0 : ℤ) (((2 * (D' + 1) : ℕ) : ℤ) - 1),
          Module.finrank (ZMod 3) ((HcMod3 (iZ ≫ A.deleteLast.toSpec) (jX.restrictClosed iZ) i).obj
            ((etaleModuleInverseImage.{0, 0} (ZMod 3) iZ).obj ℱ)) =
        ∑ i ∈ Finset.Icc (0 : ℤ) (2 * (D' : ℤ) + 1),
          Module.finrank (ZMod 3)
            (asHcMod3 K D' (A.restrictLast hlast).prodPoly (A.restrictLast hlast).phaseElem i) := by
      refine Finset.sum_congr (by congr 1; push_cast; ring) fun i _ => ?_
      obtain ⟨e⟩ := eHcZ i
      exact finrank_eq_of_iso_moduleCat e
    rw [hstep1]
    have hsplit : Finset.Icc (0 : ℤ) (2 * (D' : ℤ) + 1) =
        insert (2 * (D' : ℤ) + 1) (Finset.Icc (0 : ℤ) (2 * (D' : ℤ))) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have htop0 : Module.finrank (ZMod 3)
        (asHcMod3 K D' (A.restrictLast hlast).prodPoly (A.restrictLast hlast).phaseElem
          (2 * (D' : ℤ) + 1)) = 0 := by
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      exact finrank_eq_zero_of_isZero_moduleCat
        (isZero_asHcMod3_of_gt_two_mul (A.restrictLast hlast) (2 * (D' : ℤ) + 1) (by omega))
    rw [htop0, zero_add]
  rw [hEqU]
  exact hMain.trans (by rw [hEqX, hEqZ])

/-! ### §3.2. Constant Generic Rank on Connected Schemes -/

private lemma isLocallyConstantWith_of_iso' {X : Scheme.{0}}
    {Q : ModuleCat.{1} (ZMod 3) → Prop} {ℱ 𝒢 : EtaleModules.{0, 0} (ZMod 3) X}
    (hℱ : Stacks.ConstantSheaf.IsLocallyConstantWith (ZMod 3) X.smallEtaleTopology Q ℱ)
    (e : ℱ ≅ 𝒢) :
    Stacks.ConstantSheaf.IsLocallyConstantWith (ZMod 3) X.smallEtaleTopology Q 𝒢 := by
  intro W
  obtain ⟨I, V, f, hcov, hloc⟩ := hℱ W
  refine ⟨I, V, f, hcov, fun i => ?_⟩
  obtain ⟨E, hE, ⟨eE⟩⟩ := hloc i
  exact ⟨E, hE, ⟨eE ≪≫ (X.smallEtaleTopology.overPullback (ModuleCat.{1} (ZMod 3)) (V i)).mapIso e⟩⟩

/-- If `ℱ` is constant with value `E` on an étale neighborhood `V : U.Etale`, then the geometric
stalk of `ℱ` at any algebraically closed point `w : Spec Ω ⟶ U` lying over `range V.hom` is
isomorphic to `E`. -/
private lemma nonempty_stalk_iso_of_overPullback_iso
    {U : Scheme.{0}} {ℱ : EtaleModules.{0, 0} (ZMod 3) U}
    (V : U.Etale) (E : ModuleCat.{1} (ZMod 3))
    (e : (constantSheaf (U.smallEtaleTopology.over V) (ModuleCat.{1} (ZMod 3))).obj E ≅
      (U.smallEtaleTopology.overPullback (ModuleCat.{1} (ZMod 3)) V).obj ℱ)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] (w : Spec (.of Ω) ⟶ U)
    (hw : w.base default ∈ Set.range V.hom.base) :
    Nonempty ((etaleModuleGlobalSections.{0, 0} (ZMod 3) (Spec (.of Ω))).obj
      ((etaleModuleInverseImage.{0, 0} (ZMod 3) w).obj ℱ) ≅ E) := by
  obtain ⟨v, hv⟩ := hw
  obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback v default hv
  let gp := GeometricPoint.ofPoint (pullback V.hom w) z
  let Ω' := gp.residueField
  let g : Spec (.of Ω') ⟶ pullback V.hom w := gp.hom
  let a : Spec (.of Ω') ⟶ V.left := g ≫ pullback.fst V.hom w
  let b : Spec (.of Ω') ⟶ Spec (.of Ω) := g ≫ pullback.snd V.hom w
  have hab : a ≫ V.hom = b ≫ w := by
    simp only [a, b, Category.assoc, pullback.condition]
  let M := (etaleModuleGlobalSections.{0, 0} (ZMod 3) (Spec (.of Ω))).obj
    ((etaleModuleInverseImage.{0, 0} (ZMod 3) w).obj ℱ)
  let eV : (etaleModuleInverseImage.{0, 0} (ZMod 3) V.hom).obj ℱ ≅
      etaleModuleConstantSheaf (ZMod 3) E V.left :=
    etaleModuleInverseImageIsoConstantOfOverPullback V (ZMod 3) ℱ E e
  let eLeft : (etaleModuleInverseImage.{0, 0} (ZMod 3) (b ≫ w)).obj ℱ ≅
      etaleModuleConstantSheaf (ZMod 3) M (Spec (.of Ω')) :=
    (etaleModuleInverseImageCompIso.{0, 0} (ZMod 3) b w).app ℱ ≪≫
    (etaleModuleInverseImage.{0, 0} (ZMod 3) b).mapIso
      (etaleModuleConstantSheafGlobalSectionsIso (ZMod 3) Ω _).symm ≪≫
    (etaleModuleInverseImageConstantIso.{0, 0} (ZMod 3) b).app M
  let eRight : (etaleModuleInverseImage.{0, 0} (ZMod 3) (a ≫ V.hom)).obj ℱ ≅
      etaleModuleConstantSheaf (ZMod 3) E (Spec (.of Ω')) :=
    (etaleModuleInverseImageCompIso.{0, 0} (ZMod 3) a V.hom).app ℱ ≪≫
    (etaleModuleInverseImage.{0, 0} (ZMod 3) a).mapIso eV ≪≫
    (etaleModuleInverseImageConstantIso.{0, 0} (ZMod 3) a).app E
  let eEq : (etaleModuleInverseImage.{0, 0} (ZMod 3) (b ≫ w)).obj ℱ ≅
      (etaleModuleInverseImage.{0, 0} (ZMod 3) (a ≫ V.hom)).obj ℱ :=
    eqToIso (congrArg (fun m => (etaleModuleInverseImage.{0, 0} (ZMod 3) m).obj ℱ) hab.symm)
  let Γ' := etaleModuleGlobalSections.{0, 0} (ZMod 3) (Spec (.of Ω'))
  exact ⟨(globalSectionsConstantSheafIso Ω' M).symm ≪≫
    Γ'.mapIso (eLeft.symm ≪≫ eEq ≪≫ eRight) ≪≫
    globalSectionsConstantSheafIso Ω' E⟩

/-- On a connected scheme `U`, any finite-type locally constant `ZMod 3`-sheaf `ℱ` whose geometric
stalk at one algebraically closed point `t₀ : Spec K ⟶ U` has finrank `r` is locally constant with
values of finrank `r`. -/
lemma isLocallyConstantWith_finrank_of_isFiniteTypeLocallyConstant_connected
    {K : Type} [Field K] [IsAlgClosed K] {U : Scheme.{0}} [ConnectedSpace U]
    (ℱ : EtaleModules.{0, 0} (ZMod 3) U)
    (hℱ : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (ZMod 3) U.smallEtaleTopology ℱ)
    (t₀ : Spec (.of K) ⟶ U) (r : ℕ)
    (hr : Module.finrank (ZMod 3)
      ((etaleModuleGlobalSections.{0, 0} (ZMod 3) (Spec (.of K))).obj
        ((etaleModuleInverseImage.{0, 0} (ZMod 3) t₀).obj ℱ)) = r) :
    Stacks.ConstantSheaf.IsLocallyConstantWith (ZMod 3) U.smallEtaleTopology
      (fun M => Module.Finite (ZMod 3) M ∧ Module.finrank (ZMod 3) M = r) ℱ := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let stalkRank : U → ℕ := fun u =>
    Module.finrank (ZMod 3)
      ((etaleModuleGlobalSections.{0, 0} (ZMod 3)
        (Spec (.of (GeometricPoint.ofPoint U u).residueField))).obj
        ((etaleModuleInverseImage.{0, 0} (ZMod 3) (GeometricPoint.ofPoint U u).hom).obj ℱ))
  -- Cover `U` by trivializing étale charts for `𝟙 U`.
  obtain ⟨I₀, V₀, f₀, hcov₀, htriv₀⟩ := hℱ (Scheme.Etale.mk (𝟙 U))
  choose E₀ _ he₀ using htriv₀
  have hopen_V₀ : ∀ i : I₀, IsOpen (Set.range (V₀ i).hom.base) := fun i => by
    have : Etale (V₀ i).hom := (V₀ i).prop
    exact (isOpenMap_of_generalizingMap (V₀ i).hom (Flat.generalizingMap (V₀ i).hom)).isOpen_range
  have hcover_U : ∀ u : U, ∃ i : I₀, u ∈ Set.range (V₀ i).hom.base := fun u => by
    have hu : u ∈ ⋃ i, Set.range (f₀ i).left.base :=
      (Scheme.ofArrows_mem_smallEtaleTopology_iff _).1 hcov₀ ▸ Set.mem_univ u
    rcases Set.mem_iUnion.1 hu with ⟨i, v, hv⟩
    refine ⟨i, v, ?_⟩
    have hw : (f₀ i).left ≫ 𝟙 U = (V₀ i).hom := MorphismProperty.Over.w (f₀ i)
    have hw' : (f₀ i).left = (V₀ i).hom := (Category.comp_id (f₀ i).left).symm.trans hw
    rw [← hw']; exact hv
  have hrank_on : ∀ (i : I₀) (u : U), u ∈ Set.range (V₀ i).hom.base →
      stalkRank u = Module.finrank (ZMod 3) (E₀ i) := fun i u hu => by
    obtain ⟨eV⟩ := he₀ i
    have hpt : (GeometricPoint.ofPoint U u).hom.base default ∈ Set.range (V₀ i).hom.base := by
      have hlie : (GeometricPoint.ofPoint U u).hom.base default = u :=
        GeometricPoint.ofPoint_liesOver U u
      rw [hlie]; exact hu
    obtain ⟨eSt⟩ := nonempty_stalk_iso_of_overPullback_iso (V₀ i) (E₀ i) eV
      (GeometricPoint.ofPoint U u).hom hpt
    exact finrank_eq_of_iso_moduleCat eSt
  let S : Set U := {u : U | stalkRank u = r}
  have hS_open : IsOpen S := by
    have hEq : S = ⋃ (i : I₀) (_ : Module.finrank (ZMod 3) (E₀ i) = r),
        Set.range (V₀ i).hom.base := by
      ext u
      simp only [S, Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro hu
        obtain ⟨i, hi⟩ := hcover_U u
        exact ⟨i, (hrank_on i u hi).symm.trans hu, hi⟩
      · rintro ⟨i, hiEq, hi⟩
        exact (hrank_on i u hi).trans hiEq
    rw [hEq]
    exact isOpen_iUnion fun i => isOpen_iUnion fun _ => hopen_V₀ i
  have hSc_open : IsOpen Sᶜ := by
    have hEq : Sᶜ = ⋃ (i : I₀) (_ : Module.finrank (ZMod 3) (E₀ i) ≠ r),
        Set.range (V₀ i).hom.base := by
      ext u
      simp only [S, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro hu
        obtain ⟨i, hi⟩ := hcover_U u
        exact ⟨i, fun h => hu ((hrank_on i u hi).trans h), hi⟩
      · rintro ⟨i, hiNe, hi⟩ hu
        exact hiNe ((hrank_on i u hi).symm.trans hu)
    rw [hEq]
    exact isOpen_iUnion fun i => isOpen_iUnion fun _ => hopen_V₀ i
  have hS_ne : S.Nonempty := by
    refine ⟨t₀.base default, ?_⟩
    obtain ⟨i, hi⟩ := hcover_U (t₀.base default)
    obtain ⟨eV⟩ := he₀ i
    obtain ⟨eT⟩ := nonempty_stalk_iso_of_overPullback_iso (V₀ i) (E₀ i) eV t₀ hi
    have hEq : Module.finrank (ZMod 3) (E₀ i) = r :=
      (finrank_eq_of_iso_moduleCat eT).symm.trans hr
    exact (hrank_on i (t₀.base default) hi).trans hEq
  have hS_univ : S = Set.univ :=
    IsClopen.eq_univ ⟨isOpen_compl_iff.mp hSc_open, hS_open⟩ hS_ne
  -- Now upgrade any trivializing cover by filtering to nonempty charts!
  intro W
  obtain ⟨I, V, f, hcov, htriv⟩ := hℱ W
  let I' : Type 1 := {i : I // Nonempty (V i).left}
  refine ⟨I', fun i => V i.1, fun i => f i.1, ?_, fun i => ?_⟩
  · refine (Scheme.ofArrows_mem_smallEtaleTopology_iff _).2 (Set.eq_univ_of_forall fun w => ?_)
    have hw : w ∈ ⋃ j, Set.range (f j).left.base :=
      (Scheme.ofArrows_mem_smallEtaleTopology_iff _).1 hcov ▸ Set.mem_univ w
    rcases Set.mem_iUnion.1 hw with ⟨j, v, hv⟩
    exact Set.mem_iUnion.2 ⟨⟨j, ⟨v⟩⟩, v, hv⟩
  · obtain ⟨E, hE_fg, ⟨eE⟩⟩ := htriv i.1
    obtain ⟨v⟩ := i.2
    let u : U := (V i.1).hom.base v
    have huS : stalkRank u = r := by
      have : u ∈ S := hS_univ ▸ Set.mem_univ u
      exact this
    have hpt : (GeometricPoint.ofPoint U u).hom.base default ∈ Set.range (V i.1).hom.base := by
      have hlie : (GeometricPoint.ofPoint U u).hom.base default = u :=
        GeometricPoint.ofPoint_liesOver U u
      rw [hlie]
      exact ⟨v, rfl⟩
    obtain ⟨eSt⟩ := nonempty_stalk_iso_of_overPullback_iso (V i.1) E eE
      (GeometricPoint.ofPoint U u).hom hpt
    refine ⟨E, ⟨(ModuleCat.isFG_iff E).1 hE_fg, (finrank_eq_of_iso_moduleCat eSt).symm.trans huS⟩,
      ⟨eE⟩⟩

/-! ### §3.3. Artin–Schreier Splitting and Projection Formula Along `A.projGm` -/

lemma gmToComplAlgHom_gmAsElem {K : Type} [Field K] {D K' : ℕ}
    (A : AffineHyperplaneArrangement K D (K' + 1)) (γ : K) :
    A.gmToComplAlgHom (gmAsElem K γ) =
      algebraMap (MvPolynomial (Fin D) K) A.complementRing (MvPolynomial.C γ) *
        ↑(A.linearPoly_isUnit (Fin.last K')).unit⁻¹ := by
  unfold gmAsElem
  rw [map_mul, A.gmToComplAlgHom.commutes γ,
    IsScalarTower.algebraMap_apply K (MvPolynomial (Fin D) K) A.complementRing,
    MvPolynomial.algebraMap_eq]
  congr 1
  exact New.Cohomology.map_unit_inv_eq A.gmToComplAlgHom.toRingHom
    (A.gmToComplAlgHom_X)
    (IsLocalization.Away.algebraMap_isUnit (S := GmRing K) (Polynomial.X : Polynomial K))
    (A.linearPoly_isUnit (Fin.last K'))

lemma phaseElem_eq_deleteLast_add_gmAsElem {K : Type} [Field K] {D K' : ℕ}
    (A : AffineHyperplaneArrangement K D (K' + 1)) :
    A.phaseElem =
      A.deleteLastToComplAlgHom A.deleteLast.phaseElem +
        A.gmToComplAlgHom (gmAsElem K (A.coeff (Fin.last K'))) := by
  rw [A.phaseElem_eq_deleteLast_add_last, gmToComplAlgHom_gmAsElem]

/-- Multiplicative splitting of `asSheafModN 3 A.phaseElem` along `A.projGm : U ⟶ 𝔾_m`. -/
lemma nonempty_asSheafModN3_split_gm {K : Type} [Field K] [CharP K 2] {D K' : ℕ}
    (A : AffineHyperplaneArrangement K D (K' + 1)) (hG : A.prodPoly ≠ 0) :
    letI : Algebra (ZMod 2) A.complementRing := algebraZMod2OfChar2 K A.complementRing
    Nonempty (asSheafModN 3 A.phaseElem ≅
      asSheafModN 3 (A.deleteLastToComplAlgHom A.deleteLast.phaseElem) ⊗
        (etaleModuleInverseImage.{0, 0} (ZMod 3) A.projGm).obj
          (gmAsSheaf K (A.coeff (Fin.last K')))) := by
  let : Algebra (ZMod 2) A.complementRing := algebraZMod2OfChar2 K A.complementRing
  let : Algebra (ZMod 2) (GmRing K) := algebraZMod2OfChar2 K (GmRing K)
  have : ConnectedSpace A.complementScheme := A.connectedSpace_complementScheme hG
  obtain ⟨eAdd⟩ := nonempty_asSheafModN3_add_iso_tensor
    (A.deleteLastToComplAlgHom A.deleteLast.phaseElem)
    (A.gmToComplAlgHom (gmAsElem K (A.coeff (Fin.last K'))))
  obtain ⟨ePull⟩ := nonempty_inverseImage_asSheafModN_iso 3 A.gmToComplAlgHom.toRingHom
    (gmAsElem K (A.coeff (Fin.last K'))) _ rfl
  exact ⟨eqToIso (congrArg (asSheafModN 3) (phaseElem_eq_deleteLast_add_gmAsElem A)) ≪≫
    eAdd ≪≫ whiskerLeftIso _ ePull.symm⟩

/-- Projection formula on cohomology sheaves of `R f_!`: for any locally free `ZMod 3`-sheaf `ℒ`
on `Y`, `H^q(R f_! ((ℱ ⊗ f⁻¹ ℒ)[0])) ≅ H^q(R f_! (ℱ[0])) ⊗ ℒ`. -/
lemma nonempty_homology_derivedLowerShriek_tensor_iso
    {U Y : Scheme.{0}} (f : U ⟶ Y) (jf : CompactificationOf (Over.mk f))
    (ℱ : EtaleModules.{0, 0} (ZMod 3) U) (ℒ : EtaleModules.{0, 0} (ZMod 3) Y)
    (hℒ : IsLocallyFreeEtaleModule (ZMod 3) ℒ) (q : ℤ) :
    Nonempty ((DerivedCategory.Plus.homologyFunctor _ q).obj
        ((derivedLowerShriek.{0, 0} f jf (ZMod 3)).obj
          ((DerivedCategory.Plus.singleFunctor _ 0).obj
            (ℱ ⊗ (etaleModuleInverseImage.{0, 0} (ZMod 3) f).obj ℒ))) ≅
      ((DerivedCategory.Plus.homologyFunctor _ q).obj
        ((derivedLowerShriek.{0, 0} f jf (ZMod 3)).obj
          ((DerivedCategory.Plus.singleFunctor _ 0).obj ℱ))) ⊗ ℒ) := by
  have hf := additive_preservesFiniteLimits_preservesFiniteColimits_tensorRight_inverseImage f ℒ hℒ
  have hg :=
    additive_preservesFiniteLimits_preservesFiniteColimits_tensorRight_of_isLocallyConstantWith
      ℒ hℒ
  have := hf.1; have := hf.2.1; have := hf.2.2
  have := hg.1; have := hg.2.1; have := hg.2.2
  let S := DerivedCategory.Plus.singleFunctor (EtaleModules.{0, 0} (ZMod 3) U) 0
  let H := DerivedCategory.Plus.homologyFunctor (EtaleModules.{0, 0} (ZMod 3) Y) q
  let eL : S.obj (ℱ ⊗ (etaleModuleInverseImage.{0, 0} (ZMod 3) f).obj ℒ) ≅
      (MonoidalCategory.tensorRight
        ((etaleModuleInverseImage.{0, 0} (ZMod 3) f).obj ℒ)).mapDerivedCategoryPlus.obj (S.obj ℱ) :=
    ((Stacks.DerivedFunctor.exactMapDerivedCategoryPlusSingle
      (MonoidalCategory.tensorRight ((etaleModuleInverseImage.{0, 0} (ZMod 3) f).obj ℒ)) 0).app
        ℱ).symm
  let eP := (derivedLowerShriekProjectionIso f jf ℒ hℒ).app (S.obj ℱ)
  let eH : H.obj ((MonoidalCategory.tensorRight ℒ).mapDerivedCategoryPlus.obj
        ((derivedLowerShriek.{0, 0} f jf (ZMod 3)).obj (S.obj ℱ))) ≅
      H.obj ((derivedLowerShriek.{0, 0} f jf (ZMod 3)).obj (S.obj ℱ)) ⊗ ℒ :=
    H.mapIso ((Stacks.DerivedFunctor.exactMapDerivedCategoryPlusIso
        (MonoidalCategory.tensorRight ℒ)).app _) ≪≫
      (Stacks.DerivedFunctor.exactRightDerivedPlusHomologyIso
        (MonoidalCategory.tensorRight ℒ) q).app _
  exact ⟨H.mapIso ((derivedLowerShriek.{0, 0} f jf (ZMod 3)).mapIso eL ≪≫ eP) ≪≫ eH⟩

/-! ### §3.4. Fibre-Dimension Amplitude Bound Along `A.projGm` -/

/-- Any scheme smooth of relative dimension `d` over `Spec Ω` (`Ω` a field) has topological Krull
dimension at most `d`. -/
private lemma topologicalKrullDim_le_of_smoothOfRelativeDimension_specField
    {Ω : Type} [Field Ω] {X : Scheme.{0}} (f : X ⟶ Spec (.of Ω)) (d : ℕ)
    [SmoothOfRelativeDimension d f] :
    topologicalKrullDim X ≤ (d : WithBot ℕ∞) := by
  have : IsIso ((Spec (.of Ω)).fromSpecResidueField default) :=
    isIso_fromSpecResidueField_spec_field Ω default
  have : IsIso (f.fiberι default) := by
    change IsIso (pullback.fst f ((Spec (.of Ω)).fromSpecResidueField default))
    infer_instance
  let e := Scheme.homeoOfIso (asIso (f.fiberι default))
  rw [← IsHomeomorph.topologicalKrullDim_eq _ e.isHomeomorph,
    TopologicalSpace.topologicalKrullDim_eq_iSup_localKrullDim]
  refine iSup_le fun z => ?_
  rw [← TopologicalSpace.topologicalKrullDimAt_eq_localKrullDim,
    topologicalKrullDimAt_fiber_eq_of_smoothOfRelativeDimension f d default z]

private lemma three_nsmul_id_etaleModule_zmod3 {X : Scheme.{0}}
    (ℱ : EtaleModules.{0, 0} (ZMod 3) X) : (3 : ℕ) • 𝟙 ℱ = 0 := by
  ext U x
  change (3 : ℕ) • x = 0
  rw [← Nat.cast_smul_eq_nsmul (ZMod 3) 3, ZMod.natCast_self, zero_smul]

private lemma three_nsmul_id_single_zmod3 {X : Scheme.{0}}
    (ℱ : EtaleModules.{0, 0} (ZMod 3) X) :
    (3 : ℕ) • 𝟙 ((DerivedCategory.Plus.singleFunctor (EtaleModules.{0, 0} (ZMod 3) X) 0).obj ℱ) = 0 := by
  rw [← (DerivedCategory.Plus.singleFunctor (EtaleModules.{0, 0} (ZMod 3) X) 0).map_id,
    ← Functor.map_nsmul, three_nsmul_id_etaleModule_zmod3 ℱ, Functor.map_zero]

/-- For `A.lin (Fin.last K') ≠ 0`, `R^q A.projGm_! (ℱ)` vanishes for all `q ∉ [0, 2 D']`. -/
lemma isZero_homology_derivedLowerShriek_projGm_outside
    {K : Type} [Field K] {D' K' : ℕ}
    (A : AffineHyperplaneArrangement K (D' + 1) (K' + 1)) (hlast : A.lin (Fin.last K') ≠ 0)
    (jπ : CompactificationOf (Over.mk A.projGm))
    (ℱ : EtaleModules.{0, 0} (ZMod 3) A.complementScheme)
    (q : ℤ) (hq : q ∉ Finset.Icc (0 : ℤ) (2 * (D' : ℤ))) :
    IsZero ((DerivedCategory.Plus.homologyFunctor _ q).obj
      ((derivedLowerShriek.{0, 0} A.projGm jπ (ZMod 3)).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj ℱ))) := by
  have : SmoothOfRelativeDimension D' A.projGm := A.smoothOfRelativeDimension_projGm hlast
  have : Smooth A.projGm := SmoothOfRelativeDimension.smooth D' A.projGm
  have : LocallyOfFiniteType A.projGm := inferInstance
  refine isZero_homology_derivedLowerShriek_of_geometricFibres (ZMod 3) A.projGm jπ
    ((DerivedCategory.Plus.singleFunctor _ 0).obj ℱ) 3 (by decide)
    (three_nsmul_id_single_zmod3 ℱ) q fun y => ?_
  let gp := GeometricPoint.ofPoint (GmScheme K) y
  let Ω := gp.residueField
  let s : Spec (.of Ω) ⟶ GmScheme K := gp.hom
  let f' := pullback.snd A.projGm s
  let sq := IsPullback.of_hasPullback A.projGm s
  have : SmoothOfRelativeDimension D' f' :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := D')).of_isPullback sq inferInstance
  have : LocallyOfFiniteType f' := inferInstance
  have : QuasiCompact f' := MorphismProperty.of_isPullback (P := @QuasiCompact) sq inferInstance
  have : IsSeparated f' := MorphismProperty.of_isPullback (P := @IsSeparated) sq inferInstance
  let ePull := (Stacks.DerivedFunctor.exactMapDerivedCategoryPlusSingle
    (etaleModuleInverseImage.{0, 0} (ZMod 3) (pullback.fst A.projGm s)) 0).app ℱ
  refine IsZero.of_iso ?_
    ((DerivedCategory.Plus.homologyFunctor _ q).mapIso
      ((derivedLowerShriek.{0, 0} f' (jπ.baseChange sq) (ZMod 3)).mapIso ePull))
  simp only [Finset.mem_Icc, not_and_or, not_le] at hq
  rcases hq with hneg | hgt
  · have : HasLimitsOfSize.{0, 0} (ModuleCat.{1} (ZMod 3)) := ModuleCat.hasLimitsOfSize.{0, 0, 1}
    have : HasSheafify (Spec (.of Ω)).smallEtaleTopology (ModuleCat.{1} (ZMod 3)) :=
      hasSheafifyEtale.{0, 0} (Spec (.of Ω)) (ZMod 3)
    have := isEquivalence_globalSections_of_isSepClosed Ω (ModuleCat.{1} (ZMod 3))
    let Γ := etaleModuleGlobalSections.{0, 0} (ZMod 3) (Spec (.of Ω))
    let ℱ' := (etaleModuleInverseImage.{0, 0} (ZMod 3) (pullback.fst A.projGm s)).obj ℱ
    have hZΓ : IsZero (Γ.obj ((DerivedCategory.Plus.homologyFunctor _ q).obj
        ((derivedLowerShriek.{0, 0} f' (jπ.baseChange sq) (ZMod 3)).obj
          ((DerivedCategory.Plus.singleFunctor _ 0).obj ℱ')))) :=
      (isZero_compactlySupportedCohomologyGroup_single_of_neg Ω f' (jπ.baseChange sq)
        (ZMod 3) ℱ' q hneg).of_iso
          ((Stacks.DerivedFunctor.exactRightDerivedPlusHomologyIso Γ q).app
            ((derivedLowerShriek.{0, 0} f' (jπ.baseChange sq) (ZMod 3)).obj
              ((DerivedCategory.Plus.singleFunctor _ 0).obj ℱ'))).symm
    exact (Functor.map_isZero (constantSheaf (Spec (.of Ω)).smallEtaleTopology
      (ModuleCat.{1} (ZMod 3))) hZΓ).of_iso (etaleModuleConstantSheafGlobalSectionsIso (ZMod 3) Ω _).symm
  · have hdim : topologicalKrullDim (pullback A.projGm s : Scheme.{0}) ≤ (D' : WithBot ℕ∞) :=
      topologicalKrullDim_le_of_smoothOfRelativeDimension_specField f' D'
    exact isZero_homology_derivedLowerShriek_of_two_mul_lt (ZMod 3) Ω f' (jπ.baseChange sq) D'
      hdim _ q hgt

/-! ### §3.5. Simultaneous Generic Fibre and `IsGmConstructible` for `R^q A.projGm_! (L_{del}|_U)` -/

/-- On the fibre `{L_{last} = t₀}`, `A.deleteLast.phaseElem` restricts on the nose to
`(A.gmFibre hlast t₀).phaseElem`. -/
lemma gmFibreAlgHom_deleteLast_phaseElem {K : Type} [Field K] {D' K' : ℕ}
    (A : AffineHyperplaneArrangement K (D' + 1) (K' + 1)) (hlast : A.lin (Fin.last K') ≠ 0)
    (t₀ : Kˣ) :
    A.gmFibreAlgHom hlast t₀ (A.deleteLastToComplAlgHom A.deleteLast.phaseElem) =
      (A.gmFibre hlast t₀).phaseElem := by
  unfold AffineHyperplaneArrangement.phaseElem
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_mul, A.deleteLastToComplAlgHom_algebraMap, A.gmFibreAlgHom_algebraMap]
  have hC : mvPolyAffineHom (A.lastHyperplaneLin hlast)
      (coordChangeToZero (A.lin (Fin.last K')) hlast (Pi.single 0 (t₀ : K)) +
        coordChangeShift (A.lin (Fin.last K')) hlast (A.const (Fin.last K')))
      (MvPolynomial.C (A.deleteLast.coeff j)) =
      MvPolynomial.C ((A.gmFibre hlast t₀).coeff j) := by
    simp [AffineHyperplaneArrangement.gmFibre, AffineHyperplaneArrangement.deleteLast,
      AffineHyperplaneArrangement.affinePullback]
  rw [hC]
  congr 1
  exact New.Cohomology.map_unit_inv_eq
    ((A.gmFibreAlgHom hlast t₀).comp A.deleteLastToComplAlgHom).toRingHom
    (by
      change A.gmFibreAlgHom hlast t₀ (A.deleteLastToComplAlgHom
        (algebraMap (MvPolynomial (Fin (D' + 1)) K) A.deleteLast.complementRing
          (A.deleteLast.linearPoly j))) = _
      rw [A.deleteLastToComplAlgHom_algebraMap, A.gmFibreAlgHom_algebraMap,
        A.deleteLast.mvPolyAffineHom_linearPoly]
      rfl)
    (A.deleteLast.linearPoly_isUnit j) ((A.gmFibre hlast t₀).linearPoly_isUnit j)

/-- Evaluating the 0-th variable at `t` agrees with evaluating coefficients of `mvPolySplitFirstEquiv`. -/
private lemma substFirstCoord_eq_map_eval_mvPolySplitFirstEquiv {K : Type} [Field K] {D' : ℕ}
    (t : K) (P : MvPolynomial (Fin (D' + 1)) K) :
    substFirstCoord t P =
      MvPolynomial.map (Polynomial.evalRingHom t) (mvPolySplitFirstEquiv D' P) := by
  let f₁ : MvPolynomial (Fin (D' + 1)) K →+* MvPolynomial (Fin D') K :=
    (substFirstCoord t).toRingHom
  let f₂ : MvPolynomial (Fin (D' + 1)) K →+* MvPolynomial (Fin D') K :=
    (MvPolynomial.map (Polynomial.evalRingHom t)).comp (mvPolySplitFirstEquiv D').toRingHom
  have heq : f₁ = f₂ := by
    refine MvPolynomial.ringHom_ext ?_ ?_
    · intro c
      change substFirstCoord t (MvPolynomial.C c) =
        MvPolynomial.map (Polynomial.evalRingHom t) (mvPolySplitFirstEquiv D' (MvPolynomial.C c))
      rw [substFirstCoord_C]
      have hC : mvPolySplitFirstEquiv (k := K) D' (MvPolynomial.C c) =
          MvPolynomial.C (Polynomial.C c) := by
        change mvPolySplitFirstEquiv (k := K) D' (algebraMap K (MvPolynomial (Fin (D' + 1)) K) c) = _
        rw [AlgEquiv.commutes]
        rfl
      rw [hC, MvPolynomial.map_C]
      simp
    · intro i
      refine Fin.cases ?_ (fun r => ?_) i
      · change substFirstCoord t (MvPolynomial.X 0) =
          MvPolynomial.map (Polynomial.evalRingHom t) (mvPolySplitFirstEquiv D' (MvPolynomial.X 0))
        rw [substFirstCoord_X_zero, mvPolySplitFirstEquiv_X_zero, MvPolynomial.map_C]
        simp
      · change substFirstCoord t (MvPolynomial.X r.succ) =
          MvPolynomial.map (Polynomial.evalRingHom t) (mvPolySplitFirstEquiv D' (MvPolynomial.X r.succ))
        rw [substFirstCoord_X_succ, mvPolySplitFirstEquiv_X_succ, MvPolynomial.map_X]
  exact congrArg (fun φ => φ P) heq

/-- Stalk of `H^q(R A.projGm_! (L_{del}|_U))` at `t₀ : Kˣ` is isomorphic to
`asHcMod3 K D' (A.gmFibre hlast t₀).prodPoly (A.gmFibre hlast t₀).phaseElem q`. -/
private lemma nonempty_stalk_projGm_iso_gmFibre
    {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    {D' K' : ℕ} (A : AffineHyperplaneArrangement K (D' + 1) (K' + 1))
    (hlast : A.lin (Fin.last K') ≠ 0) (jπ : CompactificationOf (Over.mk A.projGm))
    (t₀ : Kˣ) (q : ℤ) :
    letI : Algebra (ZMod 2) A.complementRing := algebraZMod2OfChar2 K A.complementRing
    let L_del_U := asSheafModN 3 (A.deleteLastToComplAlgHom A.deleteLast.phaseElem)
    let ℳ_q := (DerivedCategory.Plus.homologyFunctor _ q).obj
      ((derivedLowerShriek.{0, 0} A.projGm jπ (ZMod 3)).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj L_del_U))
    Nonempty ((etaleModuleGlobalSections.{0, 0} (ZMod 3) (Spec (.of K))).obj
        ((etaleModuleInverseImage.{0, 0} (ZMod 3)
          (Spec.map (CommRingCat.ofHom (evalGm t₀).toRingHom))).obj ℳ_q) ≅
      asHcMod3 K D' (A.gmFibre hlast t₀).prodPoly (A.gmFibre hlast t₀).phaseElem q) := by
  let : Algebra (ZMod 2) A.complementRing := algebraZMod2OfChar2 K A.complementRing
  let : Algebra (ZMod 2) (A.gmFibre hlast t₀).complementRing :=
    algebraZMod2OfChar2 K (A.gmFibre hlast t₀).complementRing
  let L_del_U := asSheafModN 3 (A.deleteLastToComplAlgHom A.deleteLast.phaseElem)
  let jFib := ChowlaDraft.principalOpenCompactification K D' (A.gmFibre hlast t₀).prodPoly
  let sq := (A.isPullback_gmFibre hlast t₀).flip
  let ev : Spec (.of K) ⟶ GmScheme K := Spec.map (CommRingCat.ofHom (evalGm t₀).toRingHom)
  let g' : (A.gmFibre hlast t₀).complementScheme ⟶ A.complementScheme :=
    Spec.map (CommRingCat.ofHom (A.gmFibreAlgHom hlast t₀).toRingHom)
  obtain ⟨eBC⟩ := nonempty_lowerShriekHomology_inverseImage_iso (ZMod 3) sq jπ jFib L_del_U 3
    (by decide) (three_nsmul_id_etaleModule_zmod3 L_del_U) q
  obtain ⟨eShFib⟩ := nonempty_inverseImage_asSheafModN_iso 3 (A.gmFibreAlgHom hlast t₀).toRingHom
    (A.deleteLastToComplAlgHom A.deleteLast.phaseElem) (A.gmFibre hlast t₀).phaseElem
    (gmFibreAlgHom_deleteLast_phaseElem A hlast t₀)
  let eSingleU := (StacksDraft.DerivedSectionsComparison.singlePlusQIso
    (EtaleModules.{0, 0} (ZMod 3) A.complementScheme)).app L_del_U
  let eSingleF := (StacksDraft.DerivedSectionsComparison.singlePlusQIso
    (EtaleModules.{0, 0} (ZMod 3) (A.gmFibre hlast t₀).complementScheme)).app
      ((etaleModuleInverseImage.{0, 0} (ZMod 3) g').obj L_del_U)
  let e1 : (etaleModuleInverseImage.{0, 0} (ZMod 3) ev).obj
        ((DerivedCategory.Plus.homologyFunctor _ q).obj
          ((derivedLowerShriek.{0, 0} A.projGm jπ (ZMod 3)).obj
            ((DerivedCategory.Plus.singleFunctor _ 0).obj L_del_U))) ≅
      (DerivedCategory.Plus.homologyFunctor _ q).obj
        ((derivedLowerShriek.{0, 0} (A.gmFibre hlast t₀).toSpec jFib (ZMod 3)).obj
          ((DerivedCategory.Plus.singleFunctor _ 0).obj
            (asSheafModN 3 (A.gmFibre hlast t₀).phaseElem))) :=
    (etaleModuleInverseImage.{0, 0} (ZMod 3) ev).mapIso
      ((DerivedCategory.Plus.homologyFunctor _ q).mapIso
        ((derivedLowerShriek.{0, 0} A.projGm jπ (ZMod 3)).mapIso eSingleU.symm)) ≪≫
    eBC.symm ≪≫
    (DerivedCategory.Plus.homologyFunctor _ q).mapIso
      ((derivedLowerShriek.{0, 0} (A.gmFibre hlast t₀).toSpec jFib (ZMod 3)).mapIso
        (eSingleF ≪≫ (DerivedCategory.Plus.singleFunctor _ 0).mapIso eShFib))
  have : HasLimitsOfSize.{0, 0} (ModuleCat.{1} (ZMod 3)) := ModuleCat.hasLimitsOfSize.{0, 0, 1}
  have : HasSheafify (Spec (.of K)).smallEtaleTopology (ModuleCat.{1} (ZMod 3)) :=
    hasSheafifyEtale.{0, 0} (Spec (.of K)) (ZMod 3)
  have := isEquivalence_globalSections_of_isSepClosed K (ModuleCat.{1} (ZMod 3))
  let Γ := etaleModuleGlobalSections.{0, 0} (ZMod 3) (Spec (.of K))
  exact ⟨Γ.mapIso e1 ≪≫
    ((Stacks.DerivedFunctor.exactRightDerivedPlusHomologyIso Γ q).app _).symm⟩

/-- Pullback of a constructible `ZMod 3`-sheaf on `𝔾_m` to a finite closed subscheme `Z` has
finite-dimensional global sections. -/
private lemma module_finite_globalSections_closedFinite_of_constructible
    {K : Type} [Field K] [IsAlgClosed K]
    (ℳ : EtaleModules.{0, 0} (ZMod 3) (GmScheme K))
    (hℳ : IsConstructibleEtaleModule (ZMod 3) ℳ)
    {Z : Scheme.{0}} (iZ : Z ⟶ GmScheme K) [IsClosedImmersion iZ]
    [IsFinite (iZ ≫ gmToSpec K)] :
    Module.Finite (ZMod 3)
      ((etaleModuleGlobalSections.{0, 0} (ZMod 3) Z).obj
        ((etaleModuleInverseImage.{0, 0} (ZMod 3) iZ).obj ℳ)) := by
  let B' : BigEtaleSite.{0} := BigEtaleSite.ofSet {GmScheme K, Z}
  have hGB' : B'.Contains (GmScheme K) := BigEtaleSite.contains_ofSet _ (by simp)
  have hZB' : B'.Contains Z := BigEtaleSite.contains_ofSet _ (by simp)
  have hCons' : IsBigSiteConstructibleEtaleModule B' (B'.obj (GmScheme K) hGB') (ZMod 3) ℳ :=
    (isConstructibleEtaleModule_iff_isConstructibleModuleSheaf (ZMod 3) B' hGB' ℳ).1 hℳ
  let iZ_B' : B'.obj Z hZB' ⟶ B'.obj (GmScheme K) hGB' := ObjectProperty.homMk iZ
  have hConsZ : IsConstructibleEtaleModule (ZMod 3)
      ((etaleModuleInverseImage.{0, 0} (ZMod 3) iZ).obj ℳ) :=
    (isConstructibleEtaleModule_iff_isConstructibleModuleSheaf (ZMod 3) B' hZB' _).2
      (isConstructibleEtaleModule_inverseImage B' (ZMod 3) iZ_B' hCons')
  have : LocallyOfFiniteType (iZ ≫ gmToSpec K) :=
    ((IsFinite.iff_isIntegralHom_and_locallyOfFiniteType _).1 inferInstance).2
  have : QuasiCompact (iZ ≫ gmToSpec K) := inferInstance
  have : IsSeparated (iZ ≫ gmToSpec K) := inferInstance
  have : IsProper (iZ ≫ gmToSpec K) := inferInstance
  have hFin0 := module_finite_HcMod3_of_isConstructible (iZ ≫ gmToSpec K)
    (CompactificationOf.ofProper (iZ ≫ gmToSpec K))
    ((etaleModuleInverseImage.{0, 0} (ZMod 3) iZ).obj ℳ) hConsZ 0
  exact module_finite_of_iso_moduleCat
    (HcMod3_zero_iso_globalSections_of_isFinite (iZ ≫ gmToSpec K) _)

/-- Any constructible `ZMod 3`-sheaf on `𝔾_m` is finite-type locally constant on `D(f)` for some
nonzero polynomial `f : K[t]`, and hence on `D(F)` for any nonzero multiple `F` of `f`. -/
private lemma exists_awayPoly_isFiniteTypeLocallyConstant_gm
    {K : Type} [Field K]
    (ℳ : EtaleModules.{0, 0} (ZMod 3) (GmScheme K))
    (hℳ : IsConstructibleEtaleModule (ZMod 3) ℳ) :
    ∃ (f : Polynomial K), f ≠ 0 ∧
      ∀ (F : Polynomial K), f ∣ F →
        Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (ZMod 3)
          (Spec (.of (Localization.Away (algebraMap (Polynomial K) (GmRing K) F)))).smallEtaleTopology
          ((etaleModuleInverseImage.{0, 0} (ZMod 3)
            (Spec.map (CommRingCat.ofHom
              (algebraMap (GmRing K)
                (Localization.Away (algebraMap (Polynomial K) (GmRing K) F)))))).obj ℳ) := by
  let B : BigEtaleSite.{0} := BigEtaleSite.containing (GmScheme K)
  have hGB : B.Contains (GmScheme K) := BigEtaleSite.contains_containing (GmScheme K)
  let GB : B.Scheme := B.obj (GmScheme K) hGB
  have hCons : IsBigSiteConstructibleEtaleModule B GB (ZMod 3) ℳ :=
    (isConstructibleEtaleModule_iff_isConstructibleModuleSheaf (ZMod 3) B hGB ℳ).1 hℳ
  have hDomGm : IsDomain (GmRing K) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (GmRing K)
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero (Polynomial.X_ne_zero (R := K))))
  have : IsReduced (GmScheme K) := inferInstance
  have : IrreducibleSpace (GmScheme K) := inferInstance
  let η : GmScheme K := genericPoint (GmScheme K)
  have hη : η ∈ genericPoints (GmScheme K) := by
    rw [genericPoints_eq_singleton]; rfl
  obtain ⟨O, o, ho, hηO, hFO⟩ :=
    exists_isOpenImmersion_isFiniteTypeLocallyConstant_of_isConstructibleEtaleModule B GB
      ℳ hCons hη
  have : IsOpenImmersion (B.inclusion.map o) := ho
  have hopen : IsOpen (Set.range (B.inclusion.map o).base) :=
    (B.inclusion.map o).isOpenEmbedding.isOpen_range
  obtain ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, hηa, ha_sub⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hηO hopen
  have ha_ne : a ≠ 0 := by
    intro h0
    subst h0
    simp at hηa
    exact hηa
  obtain ⟨n, f, hf_eq⟩ := IsLocalization.Away.surj (Polynomial.X : Polynomial K) a
  have hf_ne : f ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hf_eq
    have hu : IsUnit ((algebraMap (Polynomial K) (GmRing K) Polynomial.X) ^ n) :=
      (IsLocalization.Away.algebraMap_isUnit (S := GmRing K) (Polynomial.X : Polynomial K)).pow n
    exact ha_ne (hu.mul_left_eq_zero.mp hf_eq)
  have hbas_eq : (PrimeSpectrum.basicOpen (algebraMap (Polynomial K) (GmRing K) f) :
        Set (PrimeSpectrum (GmRing K))) =
      (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum (GmRing K))) := by
    ext p
    simp only [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen, ← hf_eq]
    have hX_not : (algebraMap (Polynomial K) (GmRing K) Polynomial.X) ^ n ∉ p.asIdeal := by
      intro hmem
      exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem
        ((IsLocalization.Away.algebraMap_isUnit (S := GmRing K)
          (Polynomial.X : Polynomial K)).pow n))
    constructor
    · intro h ha; exact h (p.asIdeal.mul_mem_right _ ha)
    · intro h hmul; exact (p.isPrime.mem_or_mem hmul).elim h hX_not
  refine ⟨f, hf_ne, fun F hdvd => ?_⟩
  let F_Gm : GmRing K := algebraMap (Polynomial K) (GmRing K) F
  let U_F : Scheme.{0} := Spec (.of (Localization.Away F_Gm))
  let jU_F : U_F ⟶ GmScheme K :=
    Spec.map (CommRingCat.ofHom (algebraMap (GmRing K) (Localization.Away F_Gm)))
  have hsub_F : Set.range jU_F.base ⊆ Set.range (B.inclusion.map o).base := by
    have hrange_F : Set.range jU_F.base =
        (PrimeSpectrum.basicOpen F_Gm : Set (PrimeSpectrum (GmRing K))) :=
      PrimeSpectrum.localization_away_comap_range (Localization.Away F_Gm) F_Gm
    rw [hrange_F]
    refine Set.Subset.trans ?_ (hbas_eq ▸ ha_sub)
    intro p hp
    simp only [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen] at hp ⊢
    intro hfm
    rcases map_dvd (algebraMap (Polynomial K) (GmRing K)) hdvd with ⟨c, hc⟩
    exact hp (by
      change algebraMap (Polynomial K) (GmRing K) F ∈ p.asIdeal
      rw [hc]
      exact p.asIdeal.mul_mem_right c hfm)
  let u : U_F ⟶ O.obj := IsOpenImmersion.lift (B.inclusion.map o) jU_F hsub_F
  have hu : u ≫ B.inclusion.map o = jU_F :=
    IsOpenImmersion.lift_fac (B.inclusion.map o) jU_F hsub_F
  let ePull : (etaleModuleInverseImage.{0, 0} (ZMod 3) jU_F).obj ℳ ≅
      (etaleModuleInverseImage.{0, 0} (ZMod 3) u).obj
        ((etaleModuleInverseImage.{0, 0} (ZMod 3) (B.inclusion.map o)).obj ℳ) :=
    eqToIso (congrArg (fun m => (etaleModuleInverseImage.{0, 0} (ZMod 3) m).obj ℳ) hu.symm) ≪≫
      (etaleModuleInverseImageCompIso.{0, 0} (ZMod 3) u _).app ℳ
  exact isLocallyConstantWith_of_iso'
    (isLocallyConstantWith_inverseImage (ZMod 3) (ModuleCat.isFG (ZMod 3)) u hFO) ePull.symm

/-- Package `IsGmConstructible K ℳ r` from constructibility, lisseness on `D(F)`, and the stalk
rank at a point `t₀ : Kˣ` with `F(t₀) ≠ 0`. -/
private lemma isGmConstructible_of_awayPoly_at_point
    {K : Type} [Field K] [IsAlgClosed K]
    (ℳ : EtaleModules.{0, 0} (ZMod 3) (GmScheme K))
    (hℳ : IsConstructibleEtaleModule (ZMod 3) ℳ)
    (F : Polynomial K) (hF_ne : F ≠ 0)
    (hFT : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (ZMod 3)
      (Spec (.of (Localization.Away (algebraMap (Polynomial K) (GmRing K) F)))).smallEtaleTopology
      ((etaleModuleInverseImage.{0, 0} (ZMod 3)
        (Spec.map (CommRingCat.ofHom
          (algebraMap (GmRing K)
            (Localization.Away (algebraMap (Polynomial K) (GmRing K) F)))))).obj ℳ))
    (t₀ : Kˣ) (hF_t₀ : Polynomial.eval (t₀ : K) F ≠ 0) (r : ℕ)
    (hr : Module.finrank (ZMod 3)
      ((etaleModuleGlobalSections.{0, 0} (ZMod 3) (Spec (.of K))).obj
        ((etaleModuleInverseImage.{0, 0} (ZMod 3)
          (Spec.map (CommRingCat.ofHom (evalGm t₀).toRingHom))).obj ℳ)) = r) :
    IsGmConstructible K ℳ r := by
  let F_Gm : GmRing K := algebraMap (Polynomial K) (GmRing K) F
  let U_F : Scheme.{0} := Spec (.of (Localization.Away F_Gm))
  let jU_F : U_F ⟶ GmScheme K :=
    Spec.map (CommRingCat.ofHom (algebraMap (GmRing K) (Localization.Away F_Gm)))
  obtain ⟨_, _, hiZ_F, _, hfinZ_F⟩ := gm_awayPoly_openClosed K F hF_ne
  refine isGmConstructible_of_awayPoly ℳ r F hF_ne ?_ ?_
  · have hF_Gm_ne : F_Gm ≠ 0 := fun h0 =>
      hF_ne (IsLocalization.injective (GmRing K)
        (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero (Polynomial.X_ne_zero (R := K))))
        (h0.trans (map_zero _).symm))
    have : IsDomain (Localization.Away F_Gm) :=
      IsLocalization.isDomain_of_le_nonZeroDivisors (Localization.Away F_Gm)
        (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hF_Gm_ne))
    have : IrreducibleSpace U_F := inferInstance
    have : ConnectedSpace U_F := inferInstance
    have hunit_ev : IsUnit (evalGm t₀ F_Gm) := by
      have hev : evalGm t₀ F_Gm = Polynomial.eval (t₀ : K) F := by simp [evalGm, F_Gm]
      rw [hev]; exact isUnit_iff_ne_zero.mpr hF_t₀
    let evalU : Localization.Away F_Gm →+* K :=
      IsLocalization.Away.lift (S := Localization.Away F_Gm) F_Gm (g := (evalGm t₀).toRingHom)
        hunit_ev
    let ptU : Spec (.of K) ⟶ U_F := Spec.map (CommRingCat.ofHom evalU)
    have hptU_comp : ptU ≫ jU_F = Spec.map (CommRingCat.ofHom (evalGm t₀).toRingHom) := by
      dsimp only [ptU, jU_F]
      rw [← Spec.map_comp]
      congr 1
      refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
      exact IsLocalization.Away.lift_eq (S := Localization.Away F_Gm) F_Gm hunit_ev x
    let eStalkComp : (etaleModuleInverseImage.{0, 0} (ZMod 3) ptU).obj
          ((etaleModuleInverseImage.{0, 0} (ZMod 3) jU_F).obj ℳ) ≅
        (etaleModuleInverseImage.{0, 0} (ZMod 3)
          (Spec.map (CommRingCat.ofHom (evalGm t₀).toRingHom))).obj ℳ :=
      ((etaleModuleInverseImageCompIso.{0, 0} (ZMod 3) ptU jU_F).app ℳ).symm ≪≫
        eqToIso (congrArg (fun m => (etaleModuleInverseImage.{0, 0} (ZMod 3) m).obj ℳ) hptU_comp)
    have hrank_t₀ : Module.finrank (ZMod 3)
        ((etaleModuleGlobalSections.{0, 0} (ZMod 3) (Spec (.of K))).obj
          ((etaleModuleInverseImage.{0, 0} (ZMod 3) ptU).obj
            ((etaleModuleInverseImage.{0, 0} (ZMod 3) jU_F).obj ℳ))) = r :=
      (finrank_eq_of_iso_moduleCat
        ((etaleModuleGlobalSections.{0, 0} (ZMod 3) (Spec (.of K))).mapIso eStalkComp)).trans hr
    exact isLocallyConstantWith_finrank_of_isFiniteTypeLocallyConstant_connected _ hFT ptU r
      hrank_t₀
  · exact module_finite_globalSections_closedFinite_of_constructible ℳ hℳ _

/-- **Simultaneous generic fibre and constructibility on `𝔾_m`**: when `A.lin (Fin.last K') ≠ 0`
and `(A.restrictLast hlast).prodPoly ≠ 0`, there exists `t₀ : Kˣ` with `(A.gmFibre hlast t₀).prodPoly ≠ 0`
such that for every `q ∈ [0, 2 D']`, `ℳ_q = H^q(R A.projGm_! (L_{del}|_U))` satisfies
`IsGmConstructible K ℳ_q (finrank (asHcMod3 K D' (A.gmFibre hlast t₀).prodPoly (A.gmFibre hlast t₀).phaseElem q))`. -/
theorem exists_gmFibre_and_isGmConstructible_projGm
    {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    {D' K' : ℕ} (A : AffineHyperplaneArrangement K (D' + 1) (K' + 1))
    (hlast : A.lin (Fin.last K') ≠ 0)
    (hres_ne : (A.restrictLast hlast).prodPoly ≠ 0)
    (jπ : CompactificationOf (Over.mk A.projGm)) :
    letI : Algebra (ZMod 2) A.complementRing := algebraZMod2OfChar2 K A.complementRing
    let L_del_U := asSheafModN 3 (A.deleteLastToComplAlgHom A.deleteLast.phaseElem)
    ∃ t₀ : Kˣ,
      (A.gmFibre hlast t₀).prodPoly ≠ 0 ∧
      ∀ q ∈ Finset.Icc (0 : ℤ) (2 * (D' : ℤ)),
        IsGmConstructible K
          ((DerivedCategory.Plus.homologyFunctor _ q).obj
            ((derivedLowerShriek.{0, 0} A.projGm jπ (ZMod 3)).obj
              ((DerivedCategory.Plus.singleFunctor _ 0).obj L_del_U)))
          (Module.finrank (ZMod 3)
            (asHcMod3 K D' (A.gmFibre hlast t₀).prodPoly (A.gmFibre hlast t₀).phaseElem q)) := by
  classical
  let : Algebra (ZMod 2) A.complementRing := algebraZMod2OfChar2 K A.complementRing
  let L_del_U := asSheafModN 3 (A.deleteLastToComplAlgHom A.deleteLast.phaseElem)
  let ℳ : ℤ → EtaleModules.{0, 0} (ZMod 3) (GmScheme K) := fun q =>
    (DerivedCategory.Plus.homologyFunctor _ q).obj
      ((derivedLowerShriek.{0, 0} A.projGm jπ (ZMod 3)).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj L_del_U))
  -- Step 1: Constructibility of `ℳ q` on `GmScheme K` via Stacks 0GL0.
  let B : BigEtaleSite.{0} := BigEtaleSite.ofSet {A.complementScheme, GmScheme K}
  have hUB : B.Contains A.complementScheme := BigEtaleSite.contains_ofSet _ (by simp)
  have hGB : B.Contains (GmScheme K) := BigEtaleSite.contains_ofSet _ (by simp)
  let UB : B.Scheme := B.obj A.complementScheme hUB
  let GB : B.Scheme := B.obj (GmScheme K) hGB
  have : SmoothOfRelativeDimension D' A.projGm := A.smoothOfRelativeDimension_projGm hlast
  have : Smooth A.projGm := SmoothOfRelativeDimension.smooth D' A.projGm
  have : LocallyOfFinitePresentation A.projGm := inferInstance
  have hL_del_cons : IsBigSiteConstructibleEtaleModule B UB (ZMod 3) L_del_U :=
    (isConstructibleEtaleModule_iff_isConstructibleModuleSheaf (ZMod 3) B hUB L_del_U).1
      (isConstructibleEtaleModule_of_isFiniteTypeLocallyConstant (ZMod 3)
        (isFiniteTypeLocallyConstant_asSheafModN3 _))
  have hCons : ∀ q : ℤ, IsConstructibleEtaleModule (ZMod 3) (ℳ q) := fun q =>
    (isConstructibleEtaleModule_iff_isConstructibleModuleSheaf (ZMod 3) B hGB (ℳ q)).2
      ((isConstructibleEtaleModule_homology_derivedLowerShriek_of_isConstructible B
        (X := UB) (Y := GB) A.projGm jπ (ZMod 3)).1
        ((DerivedCategory.Plus.singleFunctor _ 0).obj L_del_U)
        (fun q' => ⟨isConstructibleEtaleModule_homology_singleFunctor hL_del_cons q',
          isTorsionEtaleModule_zmod3 _⟩) q)
  -- Step 2: For each `q`, pick a nonzero polynomial `f_q : K[t]` on whose complement `ℳ q` is lisse.
  choose f_q hf_q_ne hFT_q using fun q : ℤ =>
    exists_awayPoly_isFiniteTypeLocallyConstant_gm (ℳ q) (hCons q)
  -- Step 3: Nonzero polynomial `g_bad : K[t]` avoiding degenerate fibres `(A.gmFibre hlast t₀).prodPoly = 0`.
  let Q : MvPolynomial (Fin (D' + 1)) K := (A.gmAlignArr hlast).deleteLast.prodPoly
  let Q_split : MvPolynomial (Fin D') (Polynomial K) := mvPolySplitFirstEquiv D' Q
  have hQ_zero : substFirstCoord (0 : K) Q = (A.restrictLast hlast).prodPoly := by
    have hcomp := congrArg (fun φ => φ A.deleteLast.prodPoly)
      (A.mvPolyAffineHom_restrictLast_eq_comp hlast)
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, mvPolyAffineEquiv_apply] at hcomp
    rw [A.deleteLast.mvPolyAffineHom_prodPoly, A.deleteLast.mvPolyAffineHom_prodPoly] at hcomp
    exact hcomp.symm
  have hQ_t₀ : ∀ t₀ : Kˣ, substFirstCoord (t₀ : K) Q = (A.gmFibre hlast t₀).prodPoly := fun t₀ => by
    have hcomp := congrArg (fun φ => φ A.deleteLast.prodPoly)
      (A.mvPolyAffineHom_gmFibre_eq_comp hlast t₀)
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, mvPolyAffineEquiv_apply] at hcomp
    rw [A.deleteLast.mvPolyAffineHom_prodPoly, A.deleteLast.mvPolyAffineHom_prodPoly] at hcomp
    exact hcomp.symm
  have hQ_split_ne : Q_split ≠ 0 := by
    intro h0
    apply hres_ne
    rw [← hQ_zero, substFirstCoord_eq_map_eval_mvPolySplitFirstEquiv]
    change MvPolynomial.map (Polynomial.evalRingHom 0) Q_split = 0
    rw [h0, map_zero]
  have hex_m : ∃ m : Fin D' →₀ ℕ, Q_split.coeff m ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hQ_split_ne (MvPolynomial.ext Q_split 0 fun m => hall m)
  obtain ⟨m_bad, hg_bad_ne⟩ := hex_m
  let g_bad : Polynomial K := Q_split.coeff m_bad
  -- Step 4: Multiply all `f_q` (`q ∈ Icc 0 (2 D')`) into one nonzero polynomial `F` and choose `t₀ : Kˣ`.
  let F : Polynomial K := ∏ q ∈ Finset.Icc (0 : ℤ) (2 * (D' : ℤ)), f_q q
  have hF_ne : F ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q _ => hf_q_ne q
  have hProd_ne : F * g_bad * Polynomial.X ≠ 0 :=
    mul_ne_zero (mul_ne_zero hF_ne hg_bad_ne) Polynomial.X_ne_zero
  obtain ⟨x₀, hx₀_not⟩ := Infinite.exists_notMem_finset (F * g_bad * Polynomial.X).roots.toFinset
  have hx₀_eval : Polynomial.eval x₀ (F * g_bad * Polynomial.X) ≠ 0 := by
    intro h0
    exact hx₀_not (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hProd_ne).mpr h0))
  simp only [Polynomial.eval_mul, Polynomial.eval_X, mul_ne_zero_iff] at hx₀_eval
  let t₀ : Kˣ := Units.mk0 x₀ hx₀_eval.2
  have hF_t₀ : Polynomial.eval (t₀ : K) F ≠ 0 := hx₀_eval.1.1
  have hg_bad_t₀ : Polynomial.eval (t₀ : K) g_bad ≠ 0 := hx₀_eval.1.2
  have hfib_ne : (A.gmFibre hlast t₀).prodPoly ≠ 0 := by
    intro h0
    apply hg_bad_t₀
    have hc := congrArg (fun P => P.coeff m_bad) (hQ_t₀ t₀)
    rw [h0, show (0 : MvPolynomial (Fin D') K).coeff m_bad = 0 from rfl,
      substFirstCoord_eq_map_eval_mvPolySplitFirstEquiv, MvPolynomial.coeff_map] at hc
    exact hc
  -- Step 5: Verify `IsGmConstructible K (ℳ q) r_q` for every `q ∈ Icc 0 (2 D')` using `F`.
  refine ⟨t₀, hfib_ne, fun q hq => ?_⟩
  obtain ⟨eFib⟩ := nonempty_stalk_projGm_iso_gmFibre A hlast jπ t₀ q
  exact isGmConstructible_of_awayPoly_at_point (ℳ q) (hCons q) F hF_ne
    (hFT_q q F (Finset.dvd_prod_of_mem f_q hq)) t₀ hF_t₀ _ (finrank_eq_of_iso_moduleCat eFib)

end OpenClosedAndGmProjection

/-! ## §4. Inductive Proof of Theorem C1 and Master Vandermonde Bound -/

section MainTheorem

/-- **Subcase A** (`A.lin (Fin.last K') = 0`): the last hyperplane is a nonzero constant, so
`A.complementRing ≃ₐ[K] A.deleteLast.complementRing` and `A.phaseElem` differs by a scalar shift. -/
private lemma sum_finrank_asHcMod3_subcaseA
    {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    {D' K' : ℕ} (A : AffineHyperplaneArrangement K (D' + 1) (K' + 1))
    (hG : A.prodPoly ≠ 0) (hlin0 : A.lin (Fin.last K') = 0)
    (ihK : ∀ B : AffineHyperplaneArrangement K (D' + 1) K', B.prodPoly ≠ 0 →
      ∑ i ∈ Finset.Icc (0 : ℤ) (2 * ((D' + 1 : ℕ) : ℤ)),
        Module.finrank (ZMod 3) (asHcMod3 K (D' + 1) B.prodPoly B.phaseElem i) ≤
          bettiBound (D' + 1) K') :
    ∑ i ∈ Finset.Icc (0 : ℤ) (2 * ((D' + 1 : ℕ) : ℤ)),
      Module.finrank (ZMod 3) (asHcMod3 K (D' + 1) A.prodPoly A.phaseElem i) ≤
        bettiBound (D' + 1) (K' + 1) := by
  have hprod_mul := A.prodPoly_eq_deleteLast_mul_last
  have hdel_ne : A.deleteLast.prodPoly ≠ 0 := by
    intro h0; exact hG (by rw [hprod_mul, h0, zero_mul])
  have hL_ne : A.linearPoly (Fin.last K') ≠ 0 := by
    intro h0; exact hG (by rw [hprod_mul, h0, mul_zero])
  have hL_eq : A.linearPoly (Fin.last K') = MvPolynomial.C (A.const (Fin.last K')) := by
    unfold AffineHyperplaneArrangement.linearPoly
    simp [hlin0]
  have hc_ne : A.const (Fin.last K') ≠ 0 := fun h0 =>
    hL_ne (by rw [hL_eq, h0, map_zero])
  have hprod_unit : IsUnit (algebraMap (MvPolynomial (Fin (D' + 1)) K) A.deleteLast.complementRing
      A.prodPoly) := by
    rw [hprod_mul, hL_eq, map_mul]
    refine IsUnit.mul (IsLocalization.Away.algebraMap_isUnit A.deleteLast.prodPoly) ?_
    exact (isUnit_iff_ne_zero.mpr hc_ne).map
      ((algebraMap (MvPolynomial (Fin (D' + 1)) K) A.deleteLast.complementRing).comp MvPolynomial.C)
  let invHom : A.complementRing →ₐ[K] A.deleteLast.complementRing :=
    IsLocalization.Away.liftAlgHom (S := A.complementRing) A.prodPoly
      (f := IsScalarTower.toAlgHom K (MvPolynomial (Fin (D' + 1)) K) A.deleteLast.complementRing)
      hprod_unit
  let e : A.deleteLast.complementRing ≃ₐ[K] A.complementRing :=
    AlgEquiv.ofAlgHom A.deleteLastToComplAlgHom invHom
      (by
        refine IsLocalization.algHom_ext (Submonoid.powers A.prodPoly) ?_
        refine MvPolynomial.algHom_ext fun i => ?_
        change A.deleteLastToComplAlgHom
            (invHom (algebraMap (MvPolynomial (Fin (D' + 1)) K) A.complementRing (MvPolynomial.X i))) =
          algebraMap (MvPolynomial (Fin (D' + 1)) K) A.complementRing (MvPolynomial.X i)
        have h1 : invHom (algebraMap (MvPolynomial (Fin (D' + 1)) K) A.complementRing (MvPolynomial.X i)) =
            algebraMap (MvPolynomial (Fin (D' + 1)) K) A.deleteLast.complementRing (MvPolynomial.X i) :=
          IsLocalization.Away.lift_eq A.prodPoly hprod_unit (MvPolynomial.X i)
        rw [h1, A.deleteLastToComplAlgHom_algebraMap])
      (by
        refine IsLocalization.algHom_ext (Submonoid.powers A.deleteLast.prodPoly) ?_
        refine MvPolynomial.algHom_ext fun i => ?_
        change invHom (A.deleteLastToComplAlgHom
            (algebraMap (MvPolynomial (Fin (D' + 1)) K) A.deleteLast.complementRing (MvPolynomial.X i))) =
          algebraMap (MvPolynomial (Fin (D' + 1)) K) A.deleteLast.complementRing (MvPolynomial.X i)
        rw [A.deleteLastToComplAlgHom_algebraMap]
        exact IsLocalization.Away.lift_eq A.prodPoly hprod_unit (MvPolynomial.X i))
  let cShift : K := A.coeff (Fin.last K') * (A.const (Fin.last K'))⁻¹
  have he_phase : e (A.deleteLast.phaseElem + algebraMap K A.deleteLast.complementRing cShift) =
      A.phaseElem := by
    rw [map_add, e.commutes cShift, A.phaseElem_eq_deleteLast_add_last]
    change A.deleteLastToComplAlgHom A.deleteLast.phaseElem + _ = _
    congr 1
    rw [show cShift = A.coeff (Fin.last K') * (A.const (Fin.last K'))⁻¹ from rfl, map_mul,
      IsScalarTower.algebraMap_apply K (MvPolynomial (Fin (D' + 1)) K) A.complementRing,
      MvPolynomial.algebraMap_eq]
    congr 1
    refine (A.linearPoly_isUnit (Fin.last K')).mul_left_cancel ?_
    rw [show algebraMap (MvPolynomial (Fin (D' + 1)) K) A.complementRing (A.linearPoly (Fin.last K')) *
        (↑(A.linearPoly_isUnit (Fin.last K')).unit⁻¹ : A.complementRing) = 1 from
        (A.linearPoly_isUnit (Fin.last K')).unit.mul_inv]
    rw [hL_eq, ← MvPolynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply K (MvPolynomial (Fin (D' + 1)) K) A.complementRing,
      ← map_mul, mul_inv_cancel₀ hc_ne, map_one]
  have hsum_eq :
      ∑ i ∈ Finset.Icc (0 : ℤ) (2 * ((D' + 1 : ℕ) : ℤ)),
        Module.finrank (ZMod 3) (asHcMod3 K (D' + 1) A.prodPoly A.phaseElem i) =
      ∑ i ∈ Finset.Icc (0 : ℤ) (2 * ((D' + 1 : ℕ) : ℤ)),
        Module.finrank (ZMod 3)
          (asHcMod3 K (D' + 1) A.deleteLast.prodPoly A.deleteLast.phaseElem i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨e1⟩ := nonempty_asHcMod3_iso_of_algEquiv
      (A.deleteLast.phaseElem + algebraMap K A.deleteLast.complementRing cShift)
      A.phaseElem e he_phase i
    obtain ⟨e2⟩ := nonempty_asHcMod3_iso_of_add_const hdel_ne A.deleteLast.phaseElem cShift i
    exact (finrank_eq_of_iso_moduleCat (e2.symm ≪≫ e1)).symm
  rw [hsum_eq]
  exact (ihK A.deleteLast hdel_ne).trans (bettiBound_mono_right (D' + 1) K')

/-- **Subcase B** (`A.lin (Fin.last K') ≠ 0`, `(A.restrictLast hlast).prodPoly = 0`): the last
hyperplane is a nonzero scalar multiple of an earlier hyperplane `j₀`, so merging their phase
coefficients reduces `K' + 1` to `K'`. -/
private lemma sum_finrank_asHcMod3_subcaseB
    {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    {D' K' : ℕ} (A : AffineHyperplaneArrangement K (D' + 1) (K' + 1))
    (hG : A.prodPoly ≠ 0) (hlast : A.lin (Fin.last K') ≠ 0)
    (hres0 : (A.restrictLast hlast).prodPoly = 0)
    (ihK : ∀ B : AffineHyperplaneArrangement K (D' + 1) K', B.prodPoly ≠ 0 →
      ∑ i ∈ Finset.Icc (0 : ℤ) (2 * ((D' + 1 : ℕ) : ℤ)),
        Module.finrank (ZMod 3) (asHcMod3 K (D' + 1) B.prodPoly B.phaseElem i) ≤
          bettiBound (D' + 1) K') :
    ∑ i ∈ Finset.Icc (0 : ℤ) (2 * ((D' + 1 : ℕ) : ℤ)),
      Module.finrank (ZMod 3) (asHcMod3 K (D' + 1) A.prodPoly A.phaseElem i) ≤
        bettiBound (D' + 1) (K' + 1) := by
  have hdel_ne : A.deleteLast.prodPoly ≠ 0 := by
    intro h0; exact hG (by rw [A.prodPoly_eq_deleteLast_mul_last, h0, zero_mul])
  have hex_j₀ : ∃ j₀ : Fin K', (A.restrictLast hlast).linearPoly j₀ = 0 := by
    by_contra hall
    push Not at hall
    exact ((A.restrictLast hlast).prodPoly_ne_zero_iff.mpr hall) hres0
  obtain ⟨j₀, hj₀⟩ := hex_j₀
  let T := coordChangeToZero (A.lin (Fin.last K')) hlast
  let s := coordChangeShift (A.lin (Fin.last K')) hlast (A.const (Fin.last K'))
  have hsub0 : substFirstCoord (0 : K) ((A.gmAlignArr hlast).linearPoly j₀.castSucc) = 0 := by
    have hcomp := congrArg (fun φ => φ (A.linearPoly j₀.castSucc))
      (A.mvPolyAffineHom_restrictLast_eq_comp hlast)
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, mvPolyAffineEquiv_apply] at hcomp
    have hL : mvPolyAffineHom T.toLinearMap s (A.linearPoly j₀.castSucc) =
        (A.gmAlignArr hlast).linearPoly j₀.castSucc := A.mvPolyAffineHom_linearPoly _ _ _
    have hR : mvPolyAffineHom (A.lastHyperplaneLin hlast) s (A.linearPoly j₀.castSucc) =
        (A.restrictLast hlast).linearPoly j₀ := by
      rw [← A.deleteLast_linearPoly j₀, A.deleteLast.mvPolyAffineHom_linearPoly]; rfl
    rw [hL, hR, hj₀] at hcomp
    exact hcomp.symm
  let B0 : AffineHyperplaneArrangement K D' 1 :=
    { lin := fun _ r => (A.gmAlignArr hlast).lin j₀.castSucc r.succ
      const := fun _ => (A.gmAlignArr hlast).const j₀.castSucc
      coeff := fun _ => 0 }
  have hB0_eq : B0.linearPoly 0 = substFirstCoord (0 : K) ((A.gmAlignArr hlast).linearPoly j₀.castSucc) := by
    unfold AffineHyperplaneArrangement.linearPoly
    rw [map_add, map_sum, Fin.sum_univ_succ, map_mul, substFirstCoord_C, substFirstCoord_X_zero,
      map_zero, mul_zero, zero_add, substFirstCoord_C]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, substFirstCoord_C, substFirstCoord_X_succ]
  have hB0_zero : B0.lin 0 = 0 ∧ B0.const 0 = 0 :=
    (B0.linearPoly_eq_zero_iff 0).mp (hB0_eq.trans hsub0)
  let c : K := (A.gmAlignArr hlast).lin j₀.castSucc 0
  have hAlign_mul : (A.gmAlignArr hlast).linearPoly j₀.castSucc =
      MvPolynomial.C c * MvPolynomial.X 0 := by
    unfold AffineHyperplaneArrangement.linearPoly
    rw [Fin.sum_univ_succ]
    have htail : ∑ r : Fin D', MvPolynomial.C ((A.gmAlignArr hlast).lin j₀.castSucc r.succ) *
        MvPolynomial.X r.succ = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      have hr : (A.gmAlignArr hlast).lin j₀.castSucc r.succ = 0 := congrFun hB0_zero.1 r
      rw [hr, map_zero, zero_mul]
    have hco : (A.gmAlignArr hlast).const j₀.castSucc = 0 := hB0_zero.2
    rw [htail, hco, map_zero, add_zero, add_zero]
  have hL_mul : A.linearPoly j₀.castSucc = MvPolynomial.C c * A.linearPoly (Fin.last K') := by
    apply (mvPolyAffineEquiv T s).injective
    rw [map_mul, mvPolyAffineEquiv_apply, mvPolyAffineEquiv_apply, mvPolyAffineEquiv_apply,
      mvPolyAffineHom_C, A.mvPolyAffineHom_linearPoly, A.mvPolyAffineHom_linearPoly]
    have hX0 : (A.gmAlignArr hlast).linearPoly (Fin.last K') = MvPolynomial.X 0 :=
      A.affinePullback_coordChangeToZero_linearPoly (Fin.last K') hlast
    exact hAlign_mul.trans (congrArg (MvPolynomial.C c * ·) hX0.symm)
  have hc_ne : c ≠ 0 := by
    intro h0
    have hL0 : A.linearPoly j₀.castSucc = 0 := by rw [hL_mul, h0, map_zero, zero_mul]
    exact (A.prodPoly_ne_zero_iff.mp hG j₀.castSucc) hL0
  let A_m : AffineHyperplaneArrangement K (D' + 1) K' :=
    { lin := A.deleteLast.lin
      const := A.deleteLast.const
      coeff := fun j => if j = j₀ then A.coeff j₀.castSucc + A.coeff (Fin.last K') * c
                        else A.coeff j.castSucc }
  have hAm_prod : A_m.prodPoly = A.deleteLast.prodPoly := rfl
  have hAm_ne : A_m.prodPoly ≠ 0 := hdel_ne
  have hLast_eq : A.linearPoly (Fin.last K') = MvPolynomial.C c⁻¹ * A_m.linearPoly j₀ := by
    change A.linearPoly (Fin.last K') = MvPolynomial.C c⁻¹ * A.linearPoly j₀.castSucc
    rw [hL_mul, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc_ne, map_one, one_mul]
  have hprod_unit : IsUnit (algebraMap (MvPolynomial (Fin (D' + 1)) K) A_m.complementRing A.prodPoly) := by
    rw [A.prodPoly_eq_deleteLast_mul_last, hLast_eq, map_mul, map_mul]
    refine IsUnit.mul (IsLocalization.Away.algebraMap_isUnit A_m.prodPoly) (IsUnit.mul ?_ ?_)
    · exact (isUnit_iff_ne_zero.mpr (inv_ne_zero hc_ne)).map
        ((algebraMap (MvPolynomial (Fin (D' + 1)) K) A_m.complementRing).comp MvPolynomial.C)
    · exact A_m.linearPoly_isUnit j₀
  let invHom : A.complementRing →ₐ[K] A_m.complementRing :=
    IsLocalization.Away.liftAlgHom (S := A.complementRing) A.prodPoly
      (f := IsScalarTower.toAlgHom K (MvPolynomial (Fin (D' + 1)) K) A_m.complementRing) hprod_unit
  let e : A_m.complementRing ≃ₐ[K] A.complementRing :=
    AlgEquiv.ofAlgHom A.deleteLastToComplAlgHom invHom
      (by
        refine IsLocalization.algHom_ext (Submonoid.powers A.prodPoly) ?_
        refine MvPolynomial.algHom_ext fun i => ?_
        change A.deleteLastToComplAlgHom
            (invHom (algebraMap (MvPolynomial (Fin (D' + 1)) K) A.complementRing (MvPolynomial.X i))) =
          algebraMap (MvPolynomial (Fin (D' + 1)) K) A.complementRing (MvPolynomial.X i)
        have h1 : invHom (algebraMap (MvPolynomial (Fin (D' + 1)) K) A.complementRing (MvPolynomial.X i)) =
            algebraMap (MvPolynomial (Fin (D' + 1)) K) A_m.complementRing (MvPolynomial.X i) :=
          IsLocalization.Away.lift_eq A.prodPoly hprod_unit (MvPolynomial.X i)
        rw [h1]
        exact A.deleteLastToComplAlgHom_algebraMap (MvPolynomial.X i))
      (by
        refine IsLocalization.algHom_ext (Submonoid.powers A_m.prodPoly) ?_
        refine MvPolynomial.algHom_ext fun i => ?_
        change invHom (A.deleteLastToComplAlgHom
            (algebraMap (MvPolynomial (Fin (D' + 1)) K) A.deleteLast.complementRing (MvPolynomial.X i))) =
          algebraMap (MvPolynomial (Fin (D' + 1)) K) A_m.complementRing (MvPolynomial.X i)
        rw [A.deleteLastToComplAlgHom_algebraMap]
        exact IsLocalization.Away.lift_eq A.prodPoly hprod_unit (MvPolynomial.X i))
  have hinv_rel : (↑(A.linearPoly_isUnit (Fin.last K')).unit⁻¹ : A.complementRing) =
      algebraMap (MvPolynomial (Fin (D' + 1)) K) A.complementRing (MvPolynomial.C c) *
        ↑(A.linearPoly_isUnit j₀.castSucc).unit⁻¹ := by
    refine (A.linearPoly_isUnit (Fin.last K')).mul_left_cancel ?_
    rw [show algebraMap (MvPolynomial (Fin (D' + 1)) K) A.complementRing (A.linearPoly (Fin.last K')) *
        (↑(A.linearPoly_isUnit (Fin.last K')).unit⁻¹ : A.complementRing) = 1 from
        (A.linearPoly_isUnit (Fin.last K')).unit.mul_inv]
    have hmul : algebraMap (MvPolynomial (Fin (D' + 1)) K) A.complementRing (A.linearPoly (Fin.last K')) *
        algebraMap (MvPolynomial (Fin (D' + 1)) K) A.complementRing (MvPolynomial.C c) =
        algebraMap (MvPolynomial (Fin (D' + 1)) K) A.complementRing (A.linearPoly j₀.castSucc) := by
      rw [← map_mul, mul_comm, ← hL_mul]
    rw [← mul_assoc, hmul]
    exact (A.linearPoly_isUnit j₀.castSucc).unit.mul_inv.symm
  have he_phase : e A_m.phaseElem = A.phaseElem := by
    unfold AffineHyperplaneArrangement.phaseElem
    rw [Fin.sum_univ_castSucc, map_sum,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    have he_alg : ∀ P : MvPolynomial (Fin (D' + 1)) K,
        e (algebraMap (MvPolynomial (Fin (D' + 1)) K) A_m.complementRing P) =
          algebraMap (MvPolynomial (Fin (D' + 1)) K) A.complementRing P := fun P =>
      A.deleteLastToComplAlgHom_algebraMap P
    have hmap_unit : ∀ j : Fin K',
        e ↑(A_m.linearPoly_isUnit j).unit⁻¹ =
          ↑(A.linearPoly_isUnit j.castSucc).unit⁻¹ := fun j =>
      New.Cohomology.map_unit_inv_eq e.toRingHom (he_alg (A.linearPoly j.castSucc))
        (A_m.linearPoly_isUnit j) (A.linearPoly_isUnit j.castSucc)
    have htail :
        ∑ x ∈ Finset.univ.erase j₀,
          e (algebraMap (MvPolynomial (Fin (D' + 1)) K) A_m.complementRing (MvPolynomial.C (A_m.coeff x)) *
              ↑(A_m.linearPoly_isUnit x).unit⁻¹) =
        ∑ x ∈ Finset.univ.erase j₀,
          algebraMap (MvPolynomial (Fin (D' + 1)) K) A.complementRing (MvPolynomial.C (A.coeff x.castSucc)) *
            ↑(A.linearPoly_isUnit x.castSucc).unit⁻¹ := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxne : x ≠ j₀ := (Finset.mem_erase.mp hx).1
      rw [map_mul, he_alg, hmap_unit x]
      simp [A_m, hxne]
    rw [htail, add_right_comm]
    congr 1
    rw [map_mul, he_alg, hmap_unit j₀, hinv_rel]
    simp only [A_m, ↓reduceIte, map_add, map_mul]
    ring
  have hsum_eq :
      ∑ i ∈ Finset.Icc (0 : ℤ) (2 * ((D' + 1 : ℕ) : ℤ)),
        Module.finrank (ZMod 3) (asHcMod3 K (D' + 1) A.prodPoly A.phaseElem i) =
      ∑ i ∈ Finset.Icc (0 : ℤ) (2 * ((D' + 1 : ℕ) : ℤ)),
        Module.finrank (ZMod 3) (asHcMod3 K (D' + 1) A_m.prodPoly A_m.phaseElem i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨eHc⟩ := nonempty_asHcMod3_iso_of_algEquiv A_m.phaseElem A.phaseElem e he_phase i
    exact (finrank_eq_of_iso_moduleCat eHc).symm
  rw [hsum_eq]
  exact (ihK A_m hAm_ne).trans (bettiBound_mono_right (D' + 1) K')

/-- **Subcase D** (`A.lin (Fin.last K') ≠ 0`, `(A.restrictLast hlast).prodPoly ≠ 0`,
`A.coeff (Fin.last K') ≠ 0`): combine the 3-column Leray Betti sandwich on `A.projGm : U ⟶ 𝔾_m`,
the 1D mod-3 GOS twist inequality (`curve_gm_as_twist_betti_ineq`) cancelling `∑ h²_c(𝔾_m, ℳ_q)`,
and open–closed Betti subadditivity (`sum_finrank_asHcMod3_deleteLast_le`). -/
private lemma sum_finrank_asHcMod3_subcaseD
    {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    {D' K' : ℕ} (A : AffineHyperplaneArrangement K (D' + 1) (K' + 1))
    (hG : A.prodPoly ≠ 0) (hlast : A.lin (Fin.last K') ≠ 0)
    (hres_ne : (A.restrictLast hlast).prodPoly ≠ 0) (hγ : A.coeff (Fin.last K') ≠ 0)
    (ihD : ∀ (K_hyp : ℕ) (B : AffineHyperplaneArrangement K D' K_hyp), B.prodPoly ≠ 0 →
      ∑ i ∈ Finset.Icc (0 : ℤ) (2 * (D' : ℤ)),
        Module.finrank (ZMod 3) (asHcMod3 K D' B.prodPoly B.phaseElem i) ≤
          bettiBound D' K_hyp)
    (ihK : ∀ B : AffineHyperplaneArrangement K (D' + 1) K', B.prodPoly ≠ 0 →
      ∑ i ∈ Finset.Icc (0 : ℤ) (2 * ((D' + 1 : ℕ) : ℤ)),
        Module.finrank (ZMod 3) (asHcMod3 K (D' + 1) B.prodPoly B.phaseElem i) ≤
          bettiBound (D' + 1) K') :
    ∑ i ∈ Finset.Icc (0 : ℤ) (2 * ((D' + 1 : ℕ) : ℤ)),
      Module.finrank (ZMod 3) (asHcMod3 K (D' + 1) A.prodPoly A.phaseElem i) ≤
        bettiBound (D' + 1) (K' + 1) := by
  let : Algebra (ZMod 2) A.complementRing := algebraZMod2OfChar2 K A.complementRing
  have hdel_ne : A.deleteLast.prodPoly ≠ 0 := by
    intro h0; exact hG (by rw [A.prodPoly_eq_deleteLast_mul_last, h0, zero_mul])
  let γ : K := A.coeff (Fin.last K')
  let jGm := gmCompactification K
  have : SmoothOfRelativeDimension D' A.projGm := A.smoothOfRelativeDimension_projGm hlast
  have : Smooth A.projGm := SmoothOfRelativeDimension.smooth D' A.projGm
  have : LocallyOfFiniteType A.projGm := inferInstance
  have : IsNoetherian (GmScheme K) := inferInstance
  have : IsNoetherian (Spec (.of K)) := inferInstance
  have hcomp_spec : A.projGm ≫ gmToSpec K = A.toSpec := A.projGm_comp_toSpec
  have : LocallyOfFiniteType (A.projGm ≫ gmToSpec K) := by rw [hcomp_spec]; infer_instance
  have : QuasiCompact (A.projGm ≫ gmToSpec K) := by rw [hcomp_spec]; infer_instance
  have : IsSeparated (A.projGm ≫ gmToSpec K) := by rw [hcomp_spec]; infer_instance
  obtain ⟨jπ⟩ := hasCompactification_of_isNoetherian A.projGm
  obtain ⟨jComp⟩ := hasCompactification_of_isNoetherian (A.projGm ≫ gmToSpec K)
  let L_U := asSheafModN 3 A.phaseElem
  let L_del_U := asSheafModN 3 (A.deleteLastToComplAlgHom A.deleteLast.phaseElem)
  let K_U := (DerivedCategory.Plus.singleFunctor _ 0).obj L_U
  let K_del := (DerivedCategory.Plus.singleFunctor _ 0).obj L_del_U
  let ℳ : ℤ → EtaleModules.{0, 0} (ZMod 3) (GmScheme K) := fun q =>
    (DerivedCategory.Plus.homologyFunctor _ q).obj
      ((derivedLowerShriek.{0, 0} A.projGm jπ (ZMod 3)).obj K_del)
  let 𝒩 : ℤ → EtaleModules.{0, 0} (ZMod 3) (GmScheme K) := fun q =>
    (DerivedCategory.Plus.homologyFunctor _ q).obj
      ((derivedLowerShriek.{0, 0} A.projGm jπ (ZMod 3)).obj K_U)
  -- Step 1: Projection formula `𝒩 q ≅ ℳ q ⊗ gmAsSheaf K γ` for all `q : ℤ`.
  obtain ⟨eSplit⟩ := nonempty_asSheafModN3_split_gm A hG
  have hProj : ∀ q : ℤ, Nonempty (𝒩 q ≅ ℳ q ⊗ gmAsSheaf K γ) := fun q => by
    obtain ⟨eT⟩ := nonempty_homology_derivedLowerShriek_tensor_iso A.projGm jπ L_del_U
      (gmAsSheaf K γ) (isLocallyFreeEtaleModule_gmAsSheaf K γ hγ) q
    exact ⟨(DerivedCategory.Plus.homologyFunctor _ q).mapIso
      ((derivedLowerShriek.{0, 0} A.projGm jπ (ZMod 3)).mapIso
        ((DerivedCategory.Plus.singleFunctor _ 0).mapIso eSplit)) ≪≫ eT⟩
  -- Step 2: Simultaneous generic fibre `t₀ : Kˣ` and `IsGmConstructible K (ℳ q) (r q)`.
  obtain ⟨t₀, hfib_ne, hCons⟩ := exists_gmFibre_and_isGmConstructible_projGm A hlast hres_ne jπ
  let r : ℤ → ℕ := fun q =>
    Module.finrank (ZMod 3)
      (asHcMod3 K D' (A.gmFibre hlast t₀).prodPoly (A.gmFibre hlast t₀).phaseElem q)
  -- Step 3: Apply the 1D GOS twist inequality for each `q ∈ [0, 2 D']`.
  have hGOS_q : ∀ q ∈ Finset.Icc (0 : ℤ) (2 * (D' : ℤ)),
      (∀ p : ℤ, Module.Finite (ZMod 3) ((HcMod3 (gmToSpec K) jGm p).obj (ℳ q))) ∧
      (∀ p : ℤ, Module.Finite (ZMod 3) ((HcMod3 (gmToSpec K) jGm p).obj (𝒩 q))) ∧
      (Module.finrank (ZMod 3) ((HcMod3 (gmToSpec K) jGm 0).obj (𝒩 q)) +
        Module.finrank (ZMod 3) ((HcMod3 (gmToSpec K) jGm 1).obj (𝒩 q)) +
        Module.finrank (ZMod 3) ((HcMod3 (gmToSpec K) jGm 2).obj (𝒩 q))) +
        Module.finrank (ZMod 3) ((HcMod3 (gmToSpec K) jGm 2).obj (ℳ q)) ≤
      (Module.finrank (ZMod 3) ((HcMod3 (gmToSpec K) jGm 0).obj (ℳ q)) +
        Module.finrank (ZMod 3) ((HcMod3 (gmToSpec K) jGm 1).obj (ℳ q))) + r q := by
    intro q hq
    obtain ⟨_, _, hfin_M, hfin_tw, h0_eq, h12_ineq, _⟩ :=
      curve_gm_as_twist_betti_ineq γ hγ jGm (hCons q hq)
    obtain ⟨ePq⟩ := hProj q
    have hfin_N : ∀ p : ℤ, Module.Finite (ZMod 3) ((HcMod3 (gmToSpec K) jGm p).obj (𝒩 q)) := fun p =>
      have := hfin_tw p
      module_finite_of_iso_moduleCat ((HcMod3 (gmToSpec K) jGm p).mapIso ePq).symm
    have hfr_N : ∀ p : ℤ,
        Module.finrank (ZMod 3) ((HcMod3 (gmToSpec K) jGm p).obj (𝒩 q)) =
        Module.finrank (ZMod 3) ((HcMod3 (gmToSpec K) jGm p).obj (ℳ q ⊗ gmAsSheaf K γ)) := fun p =>
      finrank_eq_of_iso_moduleCat ((HcMod3 (gmToSpec K) jGm p).mapIso ePq)
    refine ⟨hfin_M, hfin_N, ?_⟩
    rw [hfr_N 0, hfr_N 1, hfr_N 2]
    change Module.finrank (ZMod 3) ((HcMod3 (gmToSpec K) jGm 0).obj (ℳ q ⊗ gmAsSheaf K γ)) =
        Module.finrank (ZMod 3) ((HcMod3 (gmToSpec K) jGm 0).obj (ℳ q)) at h0_eq
    change Module.finrank (ZMod 3) ((HcMod3 (gmToSpec K) jGm 1).obj (ℳ q ⊗ gmAsSheaf K γ)) +
        Module.finrank (ZMod 3) ((HcMod3 (gmToSpec K) jGm 2).obj (ℳ q ⊗ gmAsSheaf K γ)) +
        Module.finrank (ZMod 3) ((HcMod3 (gmToSpec K) jGm 2).obj (ℳ q)) ≤
        Module.finrank (ZMod 3) ((HcMod3 (gmToSpec K) jGm 1).obj (ℳ q)) + r q at h12_ineq
    omega
  -- Step 4: Apply the 3-column Leray Betti sandwich on `A.projGm : U ⟶ 𝔾_m` to `L_U` and `L_del_U`.
  have hdimGm : topologicalKrullDim (GmScheme K) ≤ ((1 : ℕ) : WithBot ℕ∞) :=
    Stacks.Zeta.topologicalKrullDim_le_one (gmToSpec K)
  have hSand_U := compactlySupportedCohomology_leray_curve_betti_sandwich_mod3 K A.projGm
    (gmToSpec K) jπ jGm jComp hdimGm K_U 0 (2 * (D' : ℤ))
    (fun q hq => isZero_homology_derivedLowerShriek_projGm_outside A hlast jπ L_U q hq)
    (fun q hq p _ => (hGOS_q q hq).2.1 p)
  have hSand_del := compactlySupportedCohomology_leray_curve_betti_sandwich_mod3 K A.projGm
    (gmToSpec K) jπ jGm jComp hdimGm K_del 0 (2 * (D' : ℤ))
    (fun q hq => isZero_homology_derivedLowerShriek_projGm_outside A hlast jπ L_del_U q hq)
    (fun q hq p _ => (hGOS_q q hq).1 p)
  -- Identify `HcMod3 (A.projGm ≫ gmToSpec K) jComp i` with `asHcMod3` on both `L_U` and `L_del_U`.
  have hEq_U :
      ∑ i ∈ Finset.Icc (0 : ℤ) (2 * ((D' + 1 : ℕ) : ℤ)),
        Module.finrank (ZMod 3) (asHcMod3 K (D' + 1) A.prodPoly A.phaseElem i) =
      ∑ i ∈ Finset.Icc (0 : ℤ) (2 * (D' : ℤ) + 2),
        Module.finrank (ZMod 3)
          ((compactlySupportedCohomologyGroup.{0, 0} K (A.projGm ≫ gmToSpec K) jComp (ZMod 3) i).obj
            K_U) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨e⟩ := nonempty_HcMod3_iso_of_schemeIso K A.toSpec (A.projGm ≫ gmToSpec K)
      (ChowlaDraft.principalOpenCompactification K (D' + 1) A.prodPoly) jComp
      (𝟙 A.complementScheme) (by rw [Category.id_comp]; exact hcomp_spec.symm) L_U i
    let eId := (etaleModuleInverseImageIdIso.{0, 0} (ZMod 3) A.complementScheme).app L_U
    exact (finrank_eq_of_iso_moduleCat
      ((HcMod3 (A.projGm ≫ gmToSpec K) jComp i).mapIso eId.symm ≪≫ e)).symm
  have hEq_del :
      ∑ i ∈ Finset.Icc (0 : ℤ) (2 * ((D' + 1 : ℕ) : ℤ)),
        Module.finrank (ZMod 3)
          (asHcMod3 K (D' + 1) A.prodPoly (A.deleteLastToComplAlgHom A.deleteLast.phaseElem) i) =
      ∑ i ∈ Finset.Icc (0 : ℤ) (2 * (D' : ℤ) + 2),
        Module.finrank (ZMod 3)
          ((compactlySupportedCohomologyGroup.{0, 0} K (A.projGm ≫ gmToSpec K) jComp (ZMod 3) i).obj
            K_del) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨e⟩ := nonempty_HcMod3_iso_of_schemeIso K A.toSpec (A.projGm ≫ gmToSpec K)
      (ChowlaDraft.principalOpenCompactification K (D' + 1) A.prodPoly) jComp
      (𝟙 A.complementScheme) (by rw [Category.id_comp]; exact hcomp_spec.symm) L_del_U i
    let eId := (etaleModuleInverseImageIdIso.{0, 0} (ZMod 3) A.complementScheme).app L_del_U
    exact (finrank_eq_of_iso_moduleCat
      ((HcMod3 (A.projGm ≫ gmToSpec K) jComp i).mapIso eId.symm ≪≫ e)).symm
  -- Step 5: Sum the 1D GOS twist inequality over `q ∈ [0, 2 D']` and cancel `∑ h²(ℳ_q)`!
  have hSum_GOS :
      (∑ q ∈ Finset.Icc (0 : ℤ) (2 * (D' : ℤ)),
        (Module.finrank (ZMod 3) ((HcMod3 (gmToSpec K) jGm 0).obj (𝒩 q)) +
          Module.finrank (ZMod 3) ((HcMod3 (gmToSpec K) jGm 1).obj (𝒩 q)) +
          Module.finrank (ZMod 3) ((HcMod3 (gmToSpec K) jGm 2).obj (𝒩 q)))) +
      (∑ q ∈ Finset.Icc (0 : ℤ) (2 * (D' : ℤ)),
        Module.finrank (ZMod 3) ((HcMod3 (gmToSpec K) jGm 2).obj (ℳ q))) ≤
      (∑ q ∈ Finset.Icc (0 : ℤ) (2 * (D' : ℤ)),
        (Module.finrank (ZMod 3) ((HcMod3 (gmToSpec K) jGm 0).obj (ℳ q)) +
          Module.finrank (ZMod 3) ((HcMod3 (gmToSpec K) jGm 1).obj (ℳ q)))) +
      (∑ q ∈ Finset.Icc (0 : ℤ) (2 * (D' : ℤ)), r q) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun q hq => (hGOS_q q hq).2.2
  have hUp :
      ∑ i ∈ Finset.Icc (0 : ℤ) (2 * ((D' + 1 : ℕ) : ℤ)),
        Module.finrank (ZMod 3) (asHcMod3 K (D' + 1) A.prodPoly A.phaseElem i) ≤
      ∑ q ∈ Finset.Icc (0 : ℤ) (2 * (D' : ℤ)),
        (Module.finrank (ZMod 3) ((HcMod3 (gmToSpec K) jGm 0).obj (𝒩 q)) +
          Module.finrank (ZMod 3) ((HcMod3 (gmToSpec K) jGm 1).obj (𝒩 q)) +
          Module.finrank (ZMod 3) ((HcMod3 (gmToSpec K) jGm 2).obj (𝒩 q))) := by
    rw [hEq_U]; exact hSand_U.2.2.1
  have hLow :
      ∑ q ∈ Finset.Icc (0 : ℤ) (2 * (D' : ℤ)),
        (Module.finrank (ZMod 3) ((HcMod3 (gmToSpec K) jGm 0).obj (ℳ q)) +
          Module.finrank (ZMod 3) ((HcMod3 (gmToSpec K) jGm 1).obj (ℳ q))) ≤
      (∑ i ∈ Finset.Icc (0 : ℤ) (2 * ((D' + 1 : ℕ) : ℤ)),
        Module.finrank (ZMod 3)
          (asHcMod3 K (D' + 1) A.prodPoly (A.deleteLastToComplAlgHom A.deleteLast.phaseElem) i)) +
      ∑ q ∈ Finset.Icc (0 : ℤ) (2 * (D' : ℤ)),
        Module.finrank (ZMod 3) ((HcMod3 (gmToSpec K) jGm 2).obj (ℳ q)) := by
    rw [hEq_del]; exact hSand_del.2.2.2
  have hCancel :
      ∑ i ∈ Finset.Icc (0 : ℤ) (2 * ((D' + 1 : ℕ) : ℤ)),
        Module.finrank (ZMod 3) (asHcMod3 K (D' + 1) A.prodPoly A.phaseElem i) ≤
      (∑ i ∈ Finset.Icc (0 : ℤ) (2 * ((D' + 1 : ℕ) : ℤ)),
        Module.finrank (ZMod 3)
          (asHcMod3 K (D' + 1) A.prodPoly (A.deleteLastToComplAlgHom A.deleteLast.phaseElem) i)) +
      ∑ q ∈ Finset.Icc (0 : ℤ) (2 * (D' : ℤ)), r q := by
    omega
  -- Step 6: Apply open–closed subadditivity + induction hypotheses + Pascal recurrence!
  have hOpenClosed := sum_finrank_asHcMod3_deleteLast_le A hlast
  have hIH_del := ihK A.deleteLast hdel_ne
  have hIH_res := ihD K' (A.restrictLast hlast) hres_ne
  have hIH_fib := ihD K' (A.gmFibre hlast t₀) hfib_ne
  have hPascal := pascal_betti_recurrence D' K'
  dsimp only [r] at hCancel
  omega

/-- **Theorem C1 (`sum_finrank_asHcMod3_le`)**: For any algebraically closed field `K` of
characteristic `2` and any `D`-dimensional affine hyperplane arrangement `A` of `K_hyp` hyperplanes
with `A.prodPoly ≠ 0`, the total mod-3 compactly supported Betti number of `asSheafModN 3 A.phaseElem`
is bounded by `∑_{r=0}^D 2^r * Nat.choose K_hyp r`. -/
theorem sum_finrank_asHcMod3_le
    {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    (D K_hyp : ℕ) (A : New.Cohomology.AffineHyperplaneArrangement K D K_hyp)
    (hG : A.prodPoly ≠ 0) :
    ∑ i ∈ Finset.Icc (0 : ℤ) (2 * (D : ℤ)),
      Module.finrank (ZMod 3) (asHcMod3 K D A.prodPoly A.phaseElem i) ≤
        ∑ r ∈ Finset.range (D + 1), 2 ^ r * Nat.choose K_hyp r := by
  change _ ≤ bettiBound D K_hyp
  induction D generalizing K_hyp with
  | zero => exact sum_finrank_asHcMod3_le_zero_dim K_hyp A hG
  | succ D' ihD =>
    induction K_hyp with
    | zero => exact sum_finrank_asHcMod3_le_zero_hyp (D' + 1) A
    | succ K' ihK =>
      by_cases hlin0 : A.lin (Fin.last K') = 0
      · exact sum_finrank_asHcMod3_subcaseA A hG hlin0 ihK
      · by_cases hres0 : (A.restrictLast hlin0).prodPoly = 0
        · exact sum_finrank_asHcMod3_subcaseB A hG hlin0 hres0 ihK
        · by_cases hγ0 : A.coeff (Fin.last K') = 0
          · -- Subcase C: `A.coeff (Fin.last K') = 0`, apply open–closed subadditivity directly.
            have hdel_ne : A.deleteLast.prodPoly ≠ 0 := by
              intro h0; exact hG (by rw [A.prodPoly_eq_deleteLast_mul_last, h0, zero_mul])
            have hph : A.phaseElem = A.deleteLastToComplAlgHom A.deleteLast.phaseElem := by
              rw [A.phaseElem_eq_deleteLast_add_last, hγ0, map_zero, map_zero, zero_mul, add_zero]
            have hOC := sum_finrank_asHcMod3_deleteLast_le A hlin0
            have hIH_del := ihK A.deleteLast hdel_ne
            have hIH_res := ihD K' (A.restrictLast hlin0) hres0
            have hPascal := pascal_betti_recurrence D' K'
            rw [hph]
            omega
          · exact sum_finrank_asHcMod3_subcaseD A hG hlin0 hres0 hγ0 ihD ihK

/-- **Master Vandermonde Artin–Schreier Bound in Characteristic 2 (`vandermondeASBound_char_two`)**:
discharges `VandermondeASBound a` unconditionally for every `a ≠ 0`! -/
theorem vandermondeASBound_char_two (a : ℕ) (ha : a ≠ 0) : VandermondeASBound a :=
  vandermondeASBound_of_betti_bound a ha fun D K A hA => sum_finrank_asHcMod3_le D K A hA

end MainTheorem

end ChowlaAndTwinPrimeOverFqT
