import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Unramified.Field
import Mathlib.FieldTheory.SeparableDegree
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Ideal.Maximal
import New.Cohomology.SwanAlgebra
import New.Cohomology.BrauerLift
import New.Cohomology.CurveLefschetz
import New.Cohomology.ArtinSchreierBridge
import New.Cohomology.HyperplaneArrangement
import New.Cohomology.DerivedTruncation
import StacksFrontier.AlgebraicGeometry.Scheme.Glueing.ProjectiveLine
import StacksFrontier.AlgebraicGeometry.Scheme.Glueing.ProjectiveLineSmooth
import StacksFrontier.AlgebraicGeometry.Scheme.Glueing.ProjectiveLineIntegral
import StacksFrontier.AlgebraicGeometry.Scheme.Glueing.ProjectiveLinePoints
import StacksFrontier.AlgebraicGeometry.Scheme.Glueing.ProjectiveLineProper
import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.ProjectiveLine
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.AffineLineProjectiveCompactification
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CoverCompactification
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CoverCompactificationBoundary
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.ConstantCurveCohomology
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CoverDeckRegularDescent
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CoverDeckStepEight
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CoverDeckTwist
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.ExactPushforwardTwistTrace
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.SelfMapCohomologyExt
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.SelfMapCohomologyExtTwist
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.SelfMapCohomologyRootsOfUnity
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.SelfMapDimensionZero
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.SelfMapOpenClosedTrace
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.DimensionZeroTrace
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.FiniteEtaleSections
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteLocallyConstant.MonodromyDescentIso
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteLocallyConstant.DescentSheafExactness
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteLocallyConstant.GaloisCoverDescent
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteLocallyConstant.RegularDescentSheafRestrictScalars
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.OpenClosedTriangle
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.FiniteComposition
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactlySupportedCohomology
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactlySupportedCohomologyZero
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactlySupportedCohomologyExt
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.CompactSupportDegreeZeroLisse
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.CompactSupportDegreeZeroNoPunctual
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.NoPunctualSectionsTensor
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.LocallyFreeTensor
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.LocallyConstantTensor
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ModuleTensor.Monoidal
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ModuleTensor.InverseImageMonoidal
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ModuleTensor.Flat
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteGSetCover
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.TransitiveFiberConnected
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.GaloisCategoryTransitivity
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ArtinSchreierSheaf.Algebra
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ArtinSchreierSheaf.Cover
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ArtinSchreierSheaf.InertiaTwist

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-!
# 1D Mod-3 Grothendieck–Ogg–Shafarevich and Master Twist Inequality on `𝔾_m`

This file proves:
1. **§0. Pure Algebraic Lemmas**:
   * Double-coset invariance of `Swan.swanConductor` for induced 1-dimensional characters
     (`swanConductor_indFun_oneDim_eq_of_ker_eq`).
   * Cyclotomic characteristic-polynomial eigenspace invariance across characteristic `0` and
     characteristic `3` (`finrank_ker_sub_smul_eq_of_cyclotomic_charpoly`).
   * Frobenius reciprocity for tensor invariants with induced 1D characters.
2. **§1. Mod-3 1D Grothendieck–Ogg–Shafarevich (`gos_mod3_lisse_open_curve`)**:
   For any smooth proper curve `X` over an algebraically closed field `K` of characteristic `2`,
   any nonempty open subscheme `U ⊆ X` with nonempty finite closed complement `B = X \ U`, and
   any finite-type locally constant `ZMod 3`-sheaf `ℱ` on `U`,
   `h_c^0(U, ℱ) - h_c^1(U, ℱ) + h_c^2(U, ℱ) = rk(ℱ) * (2 - 2 * genus(X) - |B|) - ∑_{x ∈ B} Sw_x(ℱ)`.
3. **§2. Artin–Schreier Sheaf `ℒ_γ` on `𝔾_m = Spec K[t, t⁻¹]` and Local Ramification**:
   For `γ ≠ 0`, `ℒ_γ = asSheafModN 3 (γ / t)` is lisse of rank `1` on `GmScheme K`, unramified at
   `∞` and at every finite point `z ∈ GmScheme K`, and slope-`1` wildly ramified at `0`, yielding
   `2 * dim((V ⊗ χ_γ)_{I_0}) + Sw_0(ℱ ⊗ ℒ_γ) - Sw_0(ℱ) ≤ rk(ℱ)`.
4. **§3. Master 1D Twist Inequality on `𝔾_m` (`curve_gm_as_twist_betti_ineq`)**:
   For any curve-constructible `ZMod 3`-sheaf `ℳ` of generic rank `r` on `GmScheme K` and `γ ≠ 0`,
   `h0 (ℳ ⊗ ℒ_γ) = h0 ℳ`,
   `h1 (ℳ ⊗ ℒ_γ) + h2 (ℳ ⊗ ℒ_γ) + h2 ℳ ≤ h1 ℳ + r`, and
   `h0 (ℳ ⊗ ℒ_γ) + h1 (ℳ ⊗ ℒ_γ) + h2 (ℳ ⊗ ℒ_γ) + h2 ℳ ≤ h0 ℳ + h1 ℳ + r`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open AlgebraicGeometry Stacks.EtaleCohomology New.Cohomology
open scoped Polynomial TensorProduct

namespace ChowlaAndTwinPrimeOverFqT

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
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

/-! ## §0. Pure Algebraic Lemmas: Double-Coset Swan Invariance, Cyclotomic Eigenspaces, Reciprocity -/

section AlgebraicCore

/-! ### §0.1. Double-Coset Invariance of `swanConductor` for Induced 1D Characters -/

section DoubleCosetSwan

variable {G : Type*} [Group G]

/-- Equivalence relation on `G` defining double cosets `H \ G / J`. -/
private def doubleCosetSetoid (H J : Subgroup G) : Setoid G where
  r g₁ g₂ := ∃ h ∈ H, ∃ j ∈ J, g₂ = h * g₁ * j
  iseqv :=
    { refl := fun g => ⟨1, H.one_mem, 1, J.one_mem, by simp⟩
      symm := by
        rintro g₁ g₂ ⟨h, hh, j, hj, rfl⟩
        exact ⟨h⁻¹, H.inv_mem hh, j⁻¹, J.inv_mem hj, by group⟩
      trans := by
        rintro g₁ g₂ g₃ ⟨h₁, hh₁, j₁, hj₁, rfl⟩ ⟨h₂, hh₂, j₂, hj₂, rfl⟩
        exact ⟨h₂ * h₁, H.mul_mem hh₂ hh₁, j₁ * j₂, J.mul_mem hj₁ hj₂, by group⟩ }

/-- Predicate on double cosets `H g J` characterizing when an `H`-invariant section of
`Ind_J^G(μ)` can be nonzero on `H g J`: `g J g⁻¹ ∩ H ⊆ g (ker μ) g⁻¹`. -/
private def isGoodDoubleCosetRep (H J : Subgroup G) (K : Subgroup J) (g : G) : Prop :=
  ∀ j : J, g * (j : G) * g⁻¹ ∈ H → j ∈ K

private lemma isGoodDoubleCosetRep_congr {H J : Subgroup G} {K : Subgroup J}
    (hK : K.Normal) {g₁ g₂ : G} (hrel : (doubleCosetSetoid H J).r g₁ g₂) :
    isGoodDoubleCosetRep H J K g₁ ↔ isGoodDoubleCosetRep H J K g₂ := by
  obtain ⟨h, hh, j₀, hj₀, rfl⟩ := hrel
  constructor
  · intro hg₁ j hj
    have hconj : g₁ * ((j₀ * (j : G) * j₀⁻¹ : G)) * g₁⁻¹ ∈ H := by
      have h1 : h⁻¹ * (h * g₁ * j₀ * (j : G) * (h * g₁ * j₀)⁻¹) * h ∈ H :=
        H.mul_mem (H.mul_mem (H.inv_mem hh) hj) hh
      convert h1 using 1
      group
    let j' : J := ⟨j₀, hj₀⟩ * j * ⟨j₀, hj₀⟩⁻¹
    have hj' : j' ∈ K := hg₁ j' (by simpa [j', mul_assoc] using hconj)
    have hconjK : ⟨j₀, hj₀⟩⁻¹ * j' * ⟨j₀, hj₀⟩ ∈ K := hK.conj_mem' j' hj' ⟨j₀, hj₀⟩
    simpa [j', mul_assoc] using hconjK
  · intro hg₂ j hj
    let j' : J := ⟨j₀, hj₀⟩⁻¹ * j * ⟨j₀, hj₀⟩
    have hconj : h * g₁ * j₀ * (j' : G) * (h * g₁ * j₀)⁻¹ ∈ H := by
      have h1 : h * (g₁ * (j : G) * g₁⁻¹) * h⁻¹ ∈ H :=
        H.mul_mem (H.mul_mem hh hj) (H.inv_mem hh)
      convert h1 using 1
      simp only [j', Subgroup.coe_mul, InvMemClass.coe_inv]
      group
    have hj' : j' ∈ K := hg₂ j' hconj
    have hconjK : ⟨j₀, hj₀⟩ * j' * ⟨j₀, hj₀⟩⁻¹ ∈ K := hK.conj_mem j' hj' ⟨j₀, hj₀⟩
    simpa [j', mul_assoc] using hconjK

/-- Dimension of `H`-invariants of `Ind_J^G(μ)` equals the number of good double cosets
`H \ G / J`, hence depends ONLY on `(H, J, ker μ)` and NOT on the coefficient field `L`! -/
theorem finrank_invariants_indFun_oneDim_eq_card [Finite G]
    {L : Type*} [Field L] (H J : Subgroup G) (μ : J →* Lˣ) :
    Module.finrank L (Swan.invariantsSubmodule (Brauer.indFun J (Brauer.ofOneDim L μ)) H) =
      Nat.card { c : Quotient (doubleCosetSetoid H J) //
        isGoodDoubleCosetRep H J (MonoidHom.ker μ) (Quotient.out c) } := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let S := doubleCosetSetoid H J
  let Good := { c : Quotient S // isGoodDoubleCosetRep H J (MonoidHom.ker μ) (Quotient.out c) }
  let _ : Fintype Good := Fintype.ofFinite Good
  let ρ := Brauer.indFun J (Brauer.ofOneDim L μ)
  -- Evaluation at chosen representatives of good double cosets.
  let ev : Swan.invariantsSubmodule ρ H →ₗ[L] (Good → L) :=
    { toFun := fun f c => f.1.1 (Quotient.out c.1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  -- Helper: any `H`-invariant `f ∈ IndFun J (ofOneDim L μ)` satisfies `f(h * g * j) = (μ j)⁻¹ * f(g)`.
  have hinv_law : ∀ (f : Swan.invariantsSubmodule ρ H) (h : H) (g : G) (j : J),
      f.1.1 ((h : G) * g * (j : G)) = ((μ j⁻¹ : Lˣ) : L) * f.1.1 g := by
    intro f h g j
    have hJ := f.1.2 ((h : G) * g) j
    have hH : (ρ h⁻¹ f.1).1 g = f.1.1 g := congrArg (fun x => x.1 g) (f.2 h⁻¹)
    simp only [Brauer.indFun_apply_val, inv_inv, ρ] at hH
    rw [Brauer.ofOneDim_apply, hH] at hJ
    exact hJ
  have hev_inj : Function.Injective ev := by
    intro f₁ f₂ hEq
    apply Subtype.ext
    apply Subtype.ext
    funext g
    set c : Quotient S := Quotient.mk S g
    have hrel : S.r (Quotient.out c) g := Quotient.exact (Quotient.out_eq c)
    obtain ⟨h, hh, j, hj, hg⟩ := hrel
    by_cases hgood : isGoodDoubleCosetRep H J (MonoidHom.ker μ) (Quotient.out c)
    · have hval : f₁.1.1 (Quotient.out c) = f₂.1.1 (Quotient.out c) :=
        congrFun hEq ⟨c, hgood⟩
      rw [hg, hinv_law f₁ ⟨h, hh⟩ (Quotient.out c) ⟨j, hj⟩,
        hinv_law f₂ ⟨h, hh⟩ (Quotient.out c) ⟨j, hj⟩, hval]
    · -- On a bad double coset, every `H`-invariant vanishes at `Quotient.out c`.
      have hzero : ∀ f : Swan.invariantsSubmodule ρ H, f.1.1 (Quotient.out c) = 0 := by
        intro f
        unfold isGoodDoubleCosetRep at hgood
        push Not at hgood
        obtain ⟨j₀, hj₀H, hj₀ker⟩ := hgood
        have hμne : ((μ j₀⁻¹ : Lˣ) : L) ≠ 1 := by
          intro h1
          apply hj₀ker
          rw [MonoidHom.mem_ker]
          have : μ j₀⁻¹ = 1 := Units.ext h1
          simpa [map_inv] using this
        have hstep := hinv_law f ⟨Quotient.out c * (j₀ : G) * (Quotient.out c)⁻¹, hj₀H⟩
          (Quotient.out c) j₀⁻¹
        have hprod : (Quotient.out c * (j₀ : G) * (Quotient.out c)⁻¹) * Quotient.out c *
            ((j₀⁻¹ : J) : G) = Quotient.out c := by
          simp only [InvMemClass.coe_inv]
          group
        rw [hprod] at hstep
        have hmul : (((μ j₀ : Lˣ) : L) - 1) * f.1.1 (Quotient.out c) = 0 := by
          have hstep' : f.1.1 (Quotient.out c) = ((μ j₀ : Lˣ) : L) * f.1.1 (Quotient.out c) := by
            simpa using hstep
          linear_combination -hstep'
        have hne : ((μ j₀ : Lˣ) : L) - 1 ≠ 0 := by
          intro h0
          apply hj₀ker
          rw [MonoidHom.mem_ker]
          exact Units.ext (sub_eq_zero.mp h0)
        exact (mul_eq_zero.mp hmul).resolve_left hne
      rw [hg, hinv_law f₁ ⟨h, hh⟩ (Quotient.out c) ⟨j, hj⟩,
        hinv_law f₂ ⟨h, hh⟩ (Quotient.out c) ⟨j, hj⟩, hzero f₁, hzero f₂]
  have hev_surj : Function.Surjective ev := by
    intro φ
    -- Define `f g` on each double coset `c = [g]` via a witness `g = h * out(c) * j`.
    let raw : G → L := fun g =>
      let c : Quotient S := Quotient.mk S g
      if hgood : isGoodDoubleCosetRep H J (MonoidHom.ker μ) (Quotient.out c) then
        let hrel : S.r (Quotient.out c) g := Quotient.exact (Quotient.out_eq c)
        let j : J := ⟨hrel.choose_spec.2.choose, hrel.choose_spec.2.choose_spec.1⟩
        ((μ j⁻¹ : Lˣ) : L) * φ ⟨c, hgood⟩
      else 0
    -- Well-definedness formula: `raw (h * out(c) * j) = (μ j⁻¹) * φ c` on good cosets.
    have hraw_good : ∀ (c : Good) (h : H) (j : J),
        raw ((h : G) * Quotient.out c.1 * (j : G)) = ((μ j⁻¹ : Lˣ) : L) * φ c := by
      intro c h j
      have hmk : Quotient.mk S ((h : G) * Quotient.out c.1 * (j : G)) = c.1 :=
        (Quotient.sound (show S.r (Quotient.out c.1) ((h : G) * Quotient.out c.1 * (j : G))
          from ⟨h, h.2, j, j.2, rfl⟩)).symm.trans (Quotient.out_eq c.1)
      dsimp only [raw]
      rw [dite_eq_left (by simpa [hmk] using c.2)]
      set hrel : S.r (Quotient.out (Quotient.mk S ((h : G) * Quotient.out c.1 * (j : G))))
          ((h : G) * Quotient.out c.1 * (j : G)) :=
        Quotient.exact (Quotient.out_eq _)
      let h' : H := ⟨hrel.choose, hrel.choose_spec.1⟩
      let j' : J := ⟨hrel.choose_spec.2.choose, hrel.choose_spec.2.choose_spec.1⟩
      have heq' : (h : G) * Quotient.out c.1 * (j : G) =
          (h' : G) * Quotient.out (Quotient.mk S ((h : G) * Quotient.out c.1 * (j : G))) *
            (j' : G) := hrel.choose_spec.2.choose_spec.2
      rw [hmk] at heq'
      have hconj : Quotient.out c.1 * ((j * j'⁻¹ : J) : G) * (Quotient.out c.1)⁻¹ ∈ H := by
        have hmem : (h : G)⁻¹ * (h' : G) ∈ H := H.mul_mem (H.inv_mem h.2) h'.2
        have heq_conj : Quotient.out c.1 * ((j * j'⁻¹ : J) : G) * (Quotient.out c.1)⁻¹ =
            (h : G)⁻¹ * (h' : G) := by
          simp only [Subgroup.coe_mul, InvMemClass.coe_inv]
          have h1 : (h : G) * Quotient.out c.1 * (j : G) * (j' : G)⁻¹ =
              (h' : G) * Quotient.out c.1 := by
            rw [heq']; group
          calc Quotient.out c.1 * ((j : G) * (j' : G)⁻¹) * (Quotient.out c.1)⁻¹
              = (h : G)⁻¹ * ((h : G) * Quotient.out c.1 * (j : G) * (j' : G)⁻¹) *
                  (Quotient.out c.1)⁻¹ := by group
            _ = (h : G)⁻¹ * ((h' : G) * Quotient.out c.1) * (Quotient.out c.1)⁻¹ := by rw [h1]
            _ = (h : G)⁻¹ * (h' : G) := by group
        rw [heq_conj]
        exact hmem
      have hker : j * j'⁻¹ ∈ MonoidHom.ker μ := c.2 (j * j'⁻¹) hconj
      have hμeq : μ j' = μ j := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one] at hker
        exact hker.symm
      have hφeq : φ ⟨Quotient.mk S ((h : G) * Quotient.out c.1 * (j : G)),
          by simpa [hmk] using c.2⟩ = φ c := by
        congr 1
        exact Subtype.ext hmk
      change ((μ j'⁻¹ : Lˣ) : L) * φ _ = ((μ j⁻¹ : Lˣ) : L) * φ c
      rw [map_inv, hμeq, ← map_inv, hφeq]
    have hraw_bad : ∀ (g : G),
        ¬ isGoodDoubleCosetRep H J (MonoidHom.ker μ) (Quotient.out (Quotient.mk S g)) →
        raw g = 0 := by
      intro g hbad
      dsimp only [raw]
      rw [dite_eq_right hbad]
    have hraw_ind : raw ∈ Brauer.IndFun J (Brauer.ofOneDim L μ) := by
      intro g j
      set c : Quotient S := Quotient.mk S g
      have hmk : Quotient.mk S (g * (j : G)) = c :=
        (Quotient.sound (show S.r g (g * (j : G)) from ⟨1, H.one_mem, j, j.2, by simp⟩)).symm
      by_cases hgood : isGoodDoubleCosetRep H J (MonoidHom.ker μ) (Quotient.out c)
      · obtain ⟨h₀, hh₀, j₀, hj₀, hg⟩ := Quotient.exact (Quotient.out_eq c)
        have h1 := hraw_good ⟨c, hgood⟩ ⟨h₀, hh₀⟩ ⟨j₀, hj₀⟩
        have h2 := hraw_good ⟨c, hgood⟩ ⟨h₀, hh₀⟩ (⟨j₀, hj₀⟩ * j)
        have hg' : g * (j : G) = h₀ * Quotient.out c * ((⟨j₀, hj₀⟩ * j : J) : G) := by
          rw [hg]; simp [mul_assoc]
        rw [hg', h2, Brauer.ofOneDim_apply]
        conv_rhs => rw [hg]
        rw [h1]
        simp only [mul_inv_rev, map_mul, Units.val_mul]
        ring
      · rw [hraw_bad (g * j) (by simpa [hmk] using hgood), hraw_bad g hgood, map_zero]
    have hraw_inv : ⟨raw, hraw_ind⟩ ∈ Swan.invariantsSubmodule ρ H := by
      intro h
      apply Subtype.ext
      funext g
      change raw ((h : G)⁻¹ * g) = raw g
      set c : Quotient S := Quotient.mk S g
      have hmk : Quotient.mk S ((h : G)⁻¹ * g) = c :=
        (Quotient.sound (show S.r g ((h : G)⁻¹ * g) from
          ⟨(h : G)⁻¹, H.inv_mem h.2, 1, J.one_mem, by simp⟩)).symm
      by_cases hgood : isGoodDoubleCosetRep H J (MonoidHom.ker μ) (Quotient.out c)
      · obtain ⟨h₀, hh₀, j₀, hj₀, hg⟩ := Quotient.exact (Quotient.out_eq c)
        have h1 := hraw_good ⟨c, hgood⟩ ⟨h₀, hh₀⟩ ⟨j₀, hj₀⟩
        have h2 := hraw_good ⟨c, hgood⟩ (h⁻¹ * ⟨h₀, hh₀⟩) ⟨j₀, hj₀⟩
        have hg' : (h : G)⁻¹ * g = ((h⁻¹ * ⟨h₀, hh₀⟩ : H) : G) * Quotient.out c * j₀ := by
          rw [hg]; simp [mul_assoc]
        rw [hg', h2]
        conv_rhs => rw [hg]
        rw [h1]
      · rw [hraw_bad ((h : G)⁻¹ * g) (by simpa [hmk] using hgood), hraw_bad g hgood]
    refine ⟨⟨⟨raw, hraw_ind⟩, hraw_inv⟩, funext fun c => ?_⟩
    change raw (Quotient.out c.1) = φ c
    have h1 := hraw_good c 1 1
    simpa using h1
  let e : Swan.invariantsSubmodule ρ H ≃ₗ[L] (Good → L) :=
    LinearEquiv.ofBijective ev ⟨hev_inj, hev_surj⟩
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

/-- **Kernel-Only Invariance of `swanConductor` for Induced 1D Characters**:
If `μ₁ : J →* L₁ˣ` and `μ₂ : J →* L₂ˣ` are 1-dimensional characters of `J ≤ G` over ANY two
fields `L₁, L₂` having the **same kernel** `MonoidHom.ker μ₁ = MonoidHom.ker μ₂`, then
`Ind_J^G(μ₁)` and `Ind_J^G(μ₂)` have the **exact same Swan conductor** for every ramification
filtration `F` on `G`! -/
theorem swanConductor_indFun_oneDim_eq_of_ker_eq [Finite G] {p : ℕ}
    (F : Swan.RamificationFiltration G p)
    {L₁ L₂ : Type*} [Field L₁] [Field L₂]
    (J : Subgroup G) (μ₁ : J →* L₁ˣ) (μ₂ : J →* L₂ˣ)
    (hker : MonoidHom.ker μ₁ = MonoidHom.ker μ₂) :
    Swan.swanConductor F (Brauer.indFun J (Brauer.ofOneDim L₁ μ₁)) =
      Swan.swanConductor F (Brauer.indFun J (Brauer.ofOneDim L₂ μ₂)) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype (G ⧸ J) := Fintype.ofFinite (G ⧸ J)
  have hdim₁ : Module.finrank L₁ (Brauer.IndFun J (Brauer.ofOneDim L₁ μ₁)) = Fintype.card (G ⧸ J) := by
    rw [(Brauer.indFunLinearEquiv J (Brauer.ofOneDim L₁ μ₁)).finrank_eq,
      Module.finrank_fintype_fun_eq_card]
  have hdim₂ : Module.finrank L₂ (Brauer.IndFun J (Brauer.ofOneDim L₂ μ₂)) = Fintype.card (G ⧸ J) := by
    rw [(Brauer.indFunLinearEquiv J (Brauer.ofOneDim L₂ μ₂)).finrank_eq,
      Module.finrank_fintype_fun_eq_card]
  unfold Swan.swanConductor
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hdim₁, hdim₂,
    finrank_invariants_indFun_oneDim_eq_card (F.G_sub i) J μ₁,
    finrank_invariants_indFun_oneDim_eq_card (F.G_sub i) J μ₂, hker]

/-- **Kernel-Only Invariance of `swanConductor` for Restricted Induced 1D Characters**:
If `I, J ≤ G` are subgroups of a finite group `G`, `F` is a ramification filtration on `I`,
and `μ₁ : J →* L₁ˣ`, `μ₂ : J →* L₂ˣ` have the same kernel, then `(Ind_J^G μ₁)|_I` and
`(Ind_J^G μ₂)|_I` have the exact same Swan conductor with respect to `F`. -/
theorem swanConductor_restrict_indFun_oneDim_eq_of_ker_eq [Finite G] {p : ℕ}
    {I : Subgroup G} (F : Swan.RamificationFiltration I p)
    {L₁ L₂ : Type*} [Field L₁] [Field L₂]
    (J : Subgroup G) (μ₁ : J →* L₁ˣ) (μ₂ : J →* L₂ˣ)
    (hker : MonoidHom.ker μ₁ = MonoidHom.ker μ₂) :
    Swan.swanConductor F ((Brauer.indFun J (Brauer.ofOneDim L₁ μ₁)).comp I.subtype) =
      Swan.swanConductor F ((Brauer.indFun J (Brauer.ofOneDim L₂ μ₂)).comp I.subtype) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype (G ⧸ J) := Fintype.ofFinite (G ⧸ J)
  have hdim₁ : Module.finrank L₁ (Brauer.IndFun J (Brauer.ofOneDim L₁ μ₁)) = Fintype.card (G ⧸ J) := by
    rw [(Brauer.indFunLinearEquiv J (Brauer.ofOneDim L₁ μ₁)).finrank_eq,
      Module.finrank_fintype_fun_eq_card]
  have hdim₂ : Module.finrank L₂ (Brauer.IndFun J (Brauer.ofOneDim L₂ μ₂)) = Fintype.card (G ⧸ J) := by
    rw [(Brauer.indFunLinearEquiv J (Brauer.ofOneDim L₂ μ₂)).finrank_eq,
      Module.finrank_fintype_fun_eq_card]
  have hinv_eq₁ : ∀ (K : Subgroup I),
      Swan.invariantsSubmodule ((Brauer.indFun J (Brauer.ofOneDim L₁ μ₁)).comp I.subtype) K =
        Swan.invariantsSubmodule (Brauer.indFun J (Brauer.ofOneDim L₁ μ₁)) (K.map I.subtype) := by
    intro K; ext v
    simp only [Swan.invariantsSubmodule, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
    constructor
    · rintro hv ⟨g, k, hk, rfl⟩; exact hv ⟨k, hk⟩
    · rintro hv ⟨k, hk⟩; exact hv ⟨I.subtype k, k, hk, rfl⟩
  have hinv_eq₂ : ∀ (K : Subgroup I),
      Swan.invariantsSubmodule ((Brauer.indFun J (Brauer.ofOneDim L₂ μ₂)).comp I.subtype) K =
        Swan.invariantsSubmodule (Brauer.indFun J (Brauer.ofOneDim L₂ μ₂)) (K.map I.subtype) := by
    intro K; ext v
    simp only [Swan.invariantsSubmodule, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
    constructor
    · rintro hv ⟨g, k, hk, rfl⟩; exact hv ⟨k, hk⟩
    · rintro hv ⟨k, hk⟩; exact hv ⟨I.subtype k, k, hk, rfl⟩
  unfold Swan.swanConductor
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hdim₁, hdim₂, hinv_eq₁ (F.G_sub i), hinv_eq₂ (F.G_sub i),
    finrank_invariants_indFun_oneDim_eq_card ((F.G_sub i).map I.subtype) J μ₁,
    finrank_invariants_indFun_oneDim_eq_card ((F.G_sub i).map I.subtype) J μ₂, hker]

end DoubleCosetSwan

/-! ### §0.2. Cyclotomic Characteristic-Polynomial Eigenspace Invariance -/

section CyclotomicEigenspace

/-- A monic polynomial `P ∈ ℚ[X]` dividing `(X ^ d - 1) ^ N` factors uniquely as a product of
cyclotomic polynomials `∏ m ∈ d.divisors, (cyclotomic m ℚ) ^ (c m)`. -/
theorem exists_cyclotomic_prod_eq_of_dvd_X_pow_sub_one_pow
    {d : ℕ} (hd : 0 < d) {P : ℚ[X]} (hP_monic : P.Monic) {N : ℕ}
    (hP_dvd : P ∣ (Polynomial.X ^ d - 1 : ℚ[X]) ^ N) :
    ∃ c : ℕ → ℕ, P = ∏ m ∈ d.divisors, (Polynomial.cyclotomic m ℚ) ^ (c m) := by
  classical
  have hXprod : (Polynomial.X ^ d - 1 : ℚ[X]) = ∏ m ∈ d.divisors, Polynomial.cyclotomic m ℚ :=
    (Polynomial.prod_cyclotomic_eq_X_pow_sub_one hd ℚ).symm
  rw [hXprod, ← Finset.prod_pow] at hP_dvd
  -- Strong induction on the number of factors in `s ⊆ d.divisors`.
  have hgen : ∀ (s : Finset ℕ), (∀ m ∈ s, 0 < m) →
      ∀ (Q : ℚ[X]), Q.Monic → (Q ∣ ∏ m ∈ s, (Polynomial.cyclotomic m ℚ) ^ N) →
      ∃ c : ℕ → ℕ, Q = ∏ m ∈ s, (Polynomial.cyclotomic m ℚ) ^ (c m) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _ Q hQ_monic hQ_dvd
      rw [Finset.prod_empty] at hQ_dvd
      refine ⟨fun _ => 0, ?_⟩
      rw [Finset.prod_empty]
      exact Polynomial.eq_one_of_monic_natDegree_zero hQ_monic
        (Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hQ_dvd))
    | insert a s ha ih =>
      intro hs Q hQ_monic hQ_dvd
      rw [Finset.prod_insert ha] at hQ_dvd
      have ha_pos : 0 < a := hs a (Finset.mem_insert_self a s)
      have hs_pos : ∀ m ∈ s, 0 < m := fun m hm => hs m (Finset.mem_insert_of_mem hm)
      have hirr_a : Irreducible (Polynomial.cyclotomic a ℚ) :=
        Polynomial.cyclotomic.irreducible_rat ha_pos
      have hΦa_monic : (Polynomial.cyclotomic a ℚ).Monic := Polynomial.cyclotomic.monic a ℚ
      -- Use `UniqueFactorizationMonoid`: `Q ∣ Φ_a^N * ∏_{m ∈ s} Φ_m^N` splits as `Q = Q₁ * Q₂`.
      obtain ⟨Q₁, Q₂, hQ₁_dvd, hQ₂_dvd, hQ_eq⟩ := exists_dvd_and_dvd_of_dvd_mul hQ_dvd
      obtain ⟨k, _, hk_assoc⟩ := (dvd_prime_pow hirr_a.prime N).mp hQ₁_dvd
      -- Normalize `Q₁` to be `(cyclotomic a ℚ) ^ k` and adjust `Q₂` by the unit.
      obtain ⟨u, hu⟩ := hk_assoc.symm
      -- `Q₁ = (cyclotomic a ℚ) ^ k * u`, so `Q = (cyclotomic a ℚ) ^ k * (u * Q₂)`.
      set Q₂' : ℚ[X] := (u : ℚ[X]) * Q₂
      have hQ_fac : Q = (Polynomial.cyclotomic a ℚ) ^ k * Q₂' := by
        rw [hQ_eq, ← hu]
        ring
      have hQ₂'_monic : Q₂'.Monic := by
        have h1 : ((Polynomial.cyclotomic a ℚ) ^ k).Monic := hΦa_monic.pow k
        have hlc := congrArg Polynomial.leadingCoeff hQ_fac
        rw [hQ_monic.leadingCoeff, Polynomial.leadingCoeff_mul, h1.leadingCoeff, one_mul] at hlc
        exact hlc.symm
      have hQ₂'_dvd : Q₂' ∣ ∏ m ∈ s, (Polynomial.cyclotomic m ℚ) ^ N := by
        exact (Units.isUnit u).mul_left_dvd.mpr hQ₂_dvd
      obtain ⟨c, hc⟩ := ih hs_pos Q₂' hQ₂'_monic hQ₂'_dvd
      refine ⟨Function.update c a k, ?_⟩
      rw [Finset.prod_insert ha, Function.update_self, hQ_fac, hc]
      congr 1
      refine Finset.prod_congr rfl fun m hm => ?_
      have hma : m ≠ a := fun h => ha (h ▸ hm)
      rw [Function.update_of_ne hma]
  exact hgen d.divisors (fun m hm => Nat.pos_of_mem_divisors hm) P hP_monic hP_dvd

/-- Helper: if `ω` is a root of `T.charpoly` for a finite-dimensional linear endomorphism `T`,
then `T` has a nonzero `ω`-eigenvector. -/
private lemma exists_eigenvector_of_isRoot_charpoly
    {L : Type*} [Field L] {V : Type*} [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    (T : V →ₗ[L] V) {ω : L} (hroot : Polynomial.IsRoot T.charpoly ω) :
    ∃ v : V, v ≠ 0 ∧ T v = ω • v := by
  let b := Module.finBasis L V
  let M := LinearMap.toMatrix b b T
  have hM_root : Polynomial.IsRoot M.charpoly ω := by
    rwa [LinearMap.charpoly_toMatrix T b]
  have hspec : ω ∈ spectrum L M := Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hM_root
  have hsc : Matrix.scalar (Fin (Module.finrank L V)) ω = ω • (1 : Matrix _ _ L) := by
    ext i j
    simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
  have hnot_unit : ¬ IsUnit (Matrix.scalar (Fin (Module.finrank L V)) ω - M) := by
    rw [hsc]
    simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] using hspec
  have hdet0 : (Matrix.scalar (Fin (Module.finrank L V)) ω - M).det = 0 := by
    by_contra hne
    exact hnot_unit ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne))
  obtain ⟨c, hc_ne, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  refine ⟨b.equivFun.symm c, fun h0 => hc_ne ?_, ?_⟩
  · have h1 := congrArg b.equivFun h0
    rwa [b.equivFun.apply_symm_apply, map_zero] at h1
  · apply b.equivFun.injective
    have h1 : b.equivFun (T (b.equivFun.symm c)) = M.mulVec c := by
      have h := LinearMap.toMatrix_mulVec_repr b b T (b.equivFun.symm c)
      change b.equivFun (T (b.equivFun.symm c)) = M.mulVec c
      have hrepr : b.repr (b.equivFun.symm c) = Finsupp.equivFunOnFinite.symm c := by
        ext i; exact congrFun (b.equivFun.apply_symm_apply c) i
      change ⇑(b.repr (T (b.equivFun.symm c))) = M.mulVec c
      rw [← h]
      congr 1
      ext i
      exact congrFun (b.equivFun.apply_symm_apply c) i
    have h2 : b.equivFun (ω • b.equivFun.symm c) =
        (Matrix.scalar (Fin (Module.finrank L V)) ω).mulVec c := by
      rw [map_smul, b.equivFun.apply_symm_apply]
      ext i
      simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
    rw [h1, h2]
    have hsub : (Matrix.scalar (Fin (Module.finrank L V)) ω).mulVec c - M.mulVec c = 0 := by
      rwa [← Matrix.sub_mulVec]
    exact (sub_eq_zero.mp hsub).symm

/-- If `T : V →ₗ[L] V` on a finite-dimensional `L`-vector space satisfies `T ^ d = 1` (with
`0 < d` and `(d : L) ≠ 0`), then for EVERY `d`-th root of unity `ω : L` (`ω ^ d = 1`),
`Module.finrank L (LinearMap.ker (T - ω • LinearMap.id)) = T.charpoly.rootMultiplicity ω`. -/
theorem finrank_ker_sub_smul_eq_rootMultiplicity
    {L : Type*} [Field L] {V : Type*} [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    (T : V →ₗ[L] V) {d : ℕ} (hd : 0 < d) (hdL : (d : L) ≠ 0)
    (hTd : T ^ d = 1) {ω : L} (hω : ω ^ d = 1) :
    Module.finrank L (LinearMap.ker (T - ω • LinearMap.id)) =
      T.charpoly.rootMultiplicity ω := by
  have hroot : Polynomial.IsRoot (Polynomial.X ^ d - 1 : L[X]) ω := by
    simp [Polynomial.IsRoot, hω]
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  have hω_ne : ω ≠ 0 := by
    intro h0
    rw [h0, zero_pow hd.ne'] at hω
    exact zero_ne_one hω
  have hq_eval : q.eval ω ≠ 0 := by
    have hderiv := congrArg (fun p : L[X] => p.derivative.eval ω) hq
    simp only [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_one,
      sub_zero, Polynomial.derivative_mul, Polynomial.derivative_X, Polynomial.derivative_C,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_self, zero_mul, add_zero, one_mul, Polynomial.eval_pow] at hderiv
    rw [← hderiv]
    exact mul_ne_zero hdL (pow_ne_zero (d - 1) hω_ne)
  have hcop : IsCoprime (Polynomial.X - Polynomial.C ω) q := by
    refine (Polynomial.irreducible_X_sub_C ω).coprime_iff_not_dvd.mpr fun hdvd => ?_
    exact hq_eval (Polynomial.dvd_iff_isRoot.mp hdvd)
  obtain ⟨a, b, hab⟩ := hcop
  let S₁ : Submodule L V := LinearMap.ker (T - ω • LinearMap.id)
  let S₂ : Submodule L V := LinearMap.ker (Polynomial.aeval T q)
  have haeval_lin : Polynomial.aeval T (Polynomial.X - Polynomial.C ω) = T - ω • LinearMap.id := by
    simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    rfl
  have haeval_Xd : Polynomial.aeval T (Polynomial.X ^ d - 1 : L[X]) = 0 := by
    simp [map_sub, map_pow, map_one, hTd]
  have hprod_eval : (T - ω • LinearMap.id) ∘ₗ Polynomial.aeval T q = 0 := by
    have h1 := congrArg (Polynomial.aeval T) hq
    rw [haeval_Xd, map_mul, haeval_lin] at h1
    exact h1.symm
  have hprod_eval' : Polynomial.aeval T q ∘ₗ (T - ω • LinearMap.id) = 0 := by
    have hcomm : (T - ω • LinearMap.id) ∘ₗ Polynomial.aeval T q =
        Polynomial.aeval T q ∘ₗ (T - ω • LinearMap.id) := by
      rw [← haeval_lin]
      change Polynomial.aeval T (Polynomial.X - Polynomial.C ω) * Polynomial.aeval T q =
        Polynomial.aeval T q * Polynomial.aeval T (Polynomial.X - Polynomial.C ω)
      rw [← map_mul, ← map_mul, mul_comm]
    exact hcomm.symm.trans hprod_eval
  have hbez : Polynomial.aeval T a ∘ₗ (T - ω • LinearMap.id) +
      Polynomial.aeval T b ∘ₗ Polynomial.aeval T q = LinearMap.id := by
    have h1 := congrArg (Polynomial.aeval T) hab
    rw [map_add, map_mul, map_mul, map_one, haeval_lin] at h1
    exact h1
  have hdisj : Disjoint S₁ S₂ := by
    rw [Submodule.disjoint_def]
    intro v hv₁ hv₂
    have hv := LinearMap.congr_fun hbez v
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at hv
    rw [LinearMap.mem_ker.mp hv₁, LinearMap.mem_ker.mp hv₂, map_zero, map_zero, add_zero] at hv
    exact hv.symm
  have hsup : S₁ ⊔ S₂ = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv := LinearMap.congr_fun hbez v
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at hv
    rw [← hv, add_comm]
    refine Submodule.add_mem_sup ?_ ?_
    · rw [LinearMap.mem_ker]
      have hcomm : (T - ω • LinearMap.id) ∘ₗ Polynomial.aeval T b =
          Polynomial.aeval T b ∘ₗ (T - ω • LinearMap.id) := by
        rw [← haeval_lin]
        change Polynomial.aeval T (Polynomial.X - Polynomial.C ω) * Polynomial.aeval T b =
          Polynomial.aeval T b * Polynomial.aeval T (Polynomial.X - Polynomial.C ω)
        rw [← map_mul, ← map_mul, mul_comm]
      have h0 := LinearMap.congr_fun hprod_eval v
      simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h0
      have hc := LinearMap.congr_fun hcomm (Polynomial.aeval T q v)
      simp only [LinearMap.comp_apply] at hc
      rw [hc, h0, map_zero]
    · rw [LinearMap.mem_ker]
      have hcomm : Polynomial.aeval T q ∘ₗ Polynomial.aeval T a =
          Polynomial.aeval T a ∘ₗ Polynomial.aeval T q := by
        change Polynomial.aeval T q * Polynomial.aeval T a =
          Polynomial.aeval T a * Polynomial.aeval T q
        rw [← map_mul, ← map_mul, mul_comm]
      have h0 := LinearMap.congr_fun hprod_eval' v
      simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h0
      have hc := LinearMap.congr_fun hcomm ((T - ω • (LinearMap.id : V →ₗ[L] V)) v)
      simp only [LinearMap.comp_apply] at hc
      rw [hc, h0, map_zero]
  have hcompl : IsCompl S₁ S₂ := ⟨hdisj, codisjoint_iff.mpr hsup⟩
  have hinv₁ : ∀ v ∈ S₁, T v ∈ S₁ := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    have hv' : T v = ω • v := sub_eq_zero.mp hv
    simp [hv']
  have hinv₂ : ∀ v ∈ S₂, T v ∈ S₂ := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    have hcomm : Polynomial.aeval T q ∘ₗ T = T ∘ₗ Polynomial.aeval T q := by
      have h1 := congrArg (Polynomial.aeval T) (mul_comm q (Polynomial.X : L[X]))
      simpa only [map_mul, Polynomial.aeval_X, Module.End.mul_eq_comp] using h1
    have hc := LinearMap.congr_fun hcomm v
    simp only [LinearMap.comp_apply] at hc
    rw [hc, hv, map_zero]
  let T₁ : S₁ →ₗ[L] S₁ := T.restrict hinv₁
  let T₂ : S₂ →ₗ[L] S₂ := T.restrict hinv₂
  let e : (S₁ × S₂) ≃ₗ[L] V := Submodule.prodEquivOfIsCompl S₁ S₂ hcompl
  have he_map : ∀ p : S₁ × S₂, T (e p) = e (T₁ p.1, T₂ p.2) := fun p => by
    change T (p.1.1 + p.2.1) = (T p.1.1) + (T p.2.1)
    exact map_add T _ _
  have hchar_mul : T.charpoly = T₁.charpoly * T₂.charpoly := by
    let b₁ := Module.finBasis L S₁
    let b₂ := Module.finBasis L S₂
    let b := (b₁.prod b₂).map e
    rw [← LinearMap.charpoly_toMatrix T b,
      ← LinearMap.charpoly_toMatrix T₁ b₁, ← LinearMap.charpoly_toMatrix T₂ b₂]
    have hblk : LinearMap.toMatrix b b T =
        Matrix.fromBlocks (LinearMap.toMatrix b₁ b₁ T₁) 0 0 (LinearMap.toMatrix b₂ b₂ T₂) := by
      ext (i | i) (j | j)
      · simp [b, LinearMap.toMatrix_apply, he_map]
      · simp [b, LinearMap.toMatrix_apply, he_map]
      · simp [b, LinearMap.toMatrix_apply, he_map]
      · simp [b, LinearMap.toMatrix_apply, he_map]
    rw [hblk, Matrix.charpoly_fromBlocks_zero₁₂]
  have hT₁_eq : T₁ = ω • LinearMap.id := by
    ext ⟨v, hv⟩
    have hv' : T v = ω • v := sub_eq_zero.mp (LinearMap.mem_ker.mp hv)
    simpa [T₁] using hv'
  have hT₁_char : T₁.charpoly = (Polynomial.X - Polynomial.C ω) ^ Module.finrank L S₁ := by
    let b₁ := Module.finBasis L S₁
    rw [← LinearMap.charpoly_toMatrix T₁ b₁, hT₁_eq]
    have hmat : LinearMap.toMatrix b₁ b₁ (ω • (LinearMap.id : S₁ →ₗ[L] S₁)) =
        Matrix.diagonal (fun _ : Fin (Module.finrank L S₁) => ω) := by
      ext i j
      simp [LinearMap.toMatrix_apply, Matrix.diagonal_apply, Finsupp.single_apply, eq_comm]
    rw [hmat, Matrix.charpoly_diagonal, Finset.prod_const, Finset.card_fin]
  have hT₂_not_root : ¬ Polynomial.IsRoot T₂.charpoly ω := by
    intro hroot₂
    obtain ⟨⟨v, hv₂⟩, hv_ne, hv_eig⟩ := exists_eigenvector_of_isRoot_charpoly T₂ hroot₂
    have hv₁ : v ∈ S₁ := by
      rw [LinearMap.mem_ker]
      have hTv : T v = ω • v := congrArg Subtype.val hv_eig
      exact sub_eq_zero.mpr hTv
    have hv0 : v = 0 := Submodule.disjoint_def.mp hdisj v hv₁ hv₂
    exact hv_ne (Subtype.ext hv0)
  have hT₁_ne : T₁.charpoly ≠ 0 := T₁.charpoly_monic.ne_zero
  have hT₂_ne : T₂.charpoly ≠ 0 := T₂.charpoly_monic.ne_zero
  rw [hchar_mul, Polynomial.rootMultiplicity_mul (mul_ne_zero hT₁_ne hT₂_ne),
    hT₁_char, Polynomial.rootMultiplicity_X_sub_C_pow,
    Polynomial.rootMultiplicity_eq_zero_iff.mpr (fun h => (hT₂_not_root h).elim), add_zero]

/-- Root multiplicity of a product of nonzero polynomials over a field is the sum of root
multiplicities. -/
private lemma rootMultiplicity_finset_prod {L : Type*} [Field L] {ι : Type*} (s : Finset ι)
    (f : ι → L[X]) (hf : ∀ i ∈ s, f i ≠ 0) (ω : L) :
    (∏ i ∈ s, f i).rootMultiplicity ω = ∑ i ∈ s, (f i).rootMultiplicity ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_ne : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs_ne : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hprod_ne : ∏ i ∈ s, f i ≠ 0 := Finset.prod_ne_zero_iff.mpr hs_ne
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      Polynomial.rootMultiplicity_mul (mul_ne_zero ha_ne hprod_ne), ih hs_ne]

/-- Root multiplicity of `f ^ n` for a nonzero polynomial `f` over a field. -/
private lemma rootMultiplicity_pow_self {L : Type*} [Field L] {f : L[X]} (hf : f ≠ 0)
    (n : ℕ) (ω : L) : (f ^ n).rootMultiplicity ω = n * f.rootMultiplicity ω := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Polynomial.rootMultiplicity_mul (mul_ne_zero hf (pow_ne_zero n hf)), ih]
    ring

/-- Root multiplicity of a primitive `d`-th root of unity `ω ∈ L` (with `(d : L) ≠ 0`) in a
product of cyclotomic polynomials `∏ m ∈ d.divisors, (cyclotomic m L) ^ (c m)` equals `c d`. -/
theorem rootMultiplicity_prod_cyclotomic_eq
    {L : Type*} [Field L] {d : ℕ} (hd : 0 < d) (hdL : (d : L) ≠ 0)
    {ω : L} (hω : IsPrimitiveRoot ω d) (c : ℕ → ℕ) :
    (∏ m ∈ d.divisors, (Polynomial.cyclotomic m L) ^ (c m)).rootMultiplicity ω = c d := by
  classical
  have hne : ∀ m ∈ d.divisors, (Polynomial.cyclotomic m L) ^ (c m) ≠ 0 := fun m _ =>
    ((Polynomial.cyclotomic.monic m L).pow (c m)).ne_zero
  rw [rootMultiplicity_finset_prod d.divisors _ hne ω]
  have hterm : ∀ m ∈ d.divisors,
      ((Polynomial.cyclotomic m L) ^ (c m)).rootMultiplicity ω = if m = d then c d else 0 := by
    intro m hm
    rw [rootMultiplicity_pow_self (Polynomial.cyclotomic.monic m L).ne_zero]
    by_cases hmd : m = d
    · subst m
      rw [ite_eq_left rfl]
      have hsep : (Polynomial.X ^ d - 1 : L[X]).Separable := by
        simpa using Polynomial.separable_X_pow_sub_C (F := L) (1 : L) hdL one_ne_zero
      have hcyc_dvd : Polynomial.cyclotomic d L ∣ Polynomial.X ^ d - 1 :=
        Polynomial.cyclotomic.dvd_X_pow_sub_one d L
      have hcyc_sep : (Polynomial.cyclotomic d L).Separable := hsep.of_dvd hcyc_dvd
      have hroot : Polynomial.IsRoot (Polynomial.cyclotomic d L) ω :=
        hω.isRoot_cyclotomic hd
      have hmult1 : (Polynomial.cyclotomic d L).rootMultiplicity ω = 1 := by
        obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
        have hr_ne : r ≠ 0 := by
          intro hr0
          rw [hr0, mul_zero] at hr
          exact (Polynomial.cyclotomic.monic d L).ne_zero hr
        have hderiv_ne : (Polynomial.cyclotomic d L).derivative.eval ω ≠ 0 := by
          obtain ⟨a, b, hab⟩ := hcyc_sep
          intro h0
          have hev := congrArg (Polynomial.eval ω) hab
          simp [hroot.eq_zero, h0] at hev
        have hr_not_root : ¬ Polynomial.IsRoot r ω := by
          intro hrr
          apply hderiv_ne
          rw [hr, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
            Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
            Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul,
            add_zero]
          exact hrr.eq_zero
        rw [hr, Polynomial.rootMultiplicity_mul
          (mul_ne_zero (Polynomial.X_sub_C_ne_zero ω) hr_ne),
          Polynomial.rootMultiplicity_X_sub_C, ite_eq_left rfl,
          Polynomial.rootMultiplicity_eq_zero_iff.mpr (fun h => (hr_not_root h).elim), add_zero]
      rw [hmult1, mul_one]
    · rw [ite_eq_right hmd]
      have hnot_root : ¬ Polynomial.IsRoot (Polynomial.cyclotomic m L) ω := by
        intro hroot
        have hm_dvd : m ∣ d := Nat.dvd_of_mem_divisors hm
        have hm_pos : 0 < m := Nat.pos_of_mem_divisors hm
        have hm_lt : m < d := lt_of_le_of_ne (Nat.le_of_dvd hd hm_dvd) hmd
        have hXm : Polynomial.IsRoot (Polynomial.X ^ m - 1 : L[X]) ω := by
          obtain ⟨r, hr⟩ := Polynomial.cyclotomic.dvd_X_pow_sub_one m L
          simp [Polynomial.IsRoot, hr, hroot.eq_zero]
        simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_one, sub_eq_zero] at hXm
        have hdm : d ∣ m := hω.dvd_of_pow_eq_one m hXm
        exact absurd (Nat.le_of_dvd hm_pos hdm) (not_le_of_gt hm_lt)
      rw [Polynomial.rootMultiplicity_eq_zero_iff.mpr (fun h => (hnot_root h).elim), mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' d.divisors d,
    ite_eq_left (Nat.mem_divisors.mpr ⟨dvd_rfl, hd.ne'⟩)]

/-- Helper: if every element `p` of a multiset `s` divides `Q`, then `s.prod ∣ Q ^ s.card`. -/
private lemma multiset_prod_dvd_pow_card {R : Type*} [CommMonoid R] {s : Multiset R} {Q : R}
    (h : ∀ p ∈ s, p ∣ Q) : s.prod ∣ Q ^ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, Multiset.card_cons, pow_succ']
    exact mul_dvd_mul (h a (Multiset.mem_cons_self a s))
      (ih fun p hp => h p (Multiset.mem_cons_of_mem hp))

/-- **Cyclotomic Charpoly Eigenspace Invariance (Char `0` ↔ Char `3`)**:
Given a rational monic polynomial `χ ∈ ℚ[X]` and a `ℤ_[3]`-polynomial `F ∈ ℤ_[3][X]` with
`F.map Coe = χ.map (algebraMap ℚ ℚ_[3])`, if two finite-dimensional operators `T₁` (over `k₀` of
char `3` with `(d : k₀) ≠ 0`, `T₁^d = 1`) and `T₂` (over `K_big` of char `0`, `T₂^d = 1`) have
characteristic polynomials equal to the images of `F` in `k₀[X]` and `K_big[X]`, then for ANY
primitive `d`-th roots of unity `ω₁ ∈ k₀` and `ω₂ ∈ K_big`, the eigenspaces `ker(T₁ - ω₁ I)` and
`ker(T₂ - ω₂ I)` have the **exact same dimension**! -/
theorem finrank_ker_sub_smul_eq_of_padic_rat_charpoly
    {d : ℕ} (hd : 0 < d)
    {k₀ K_big : Type*} [Field k₀] [Field K_big]
    (φ₁ : ZMod 3 →+* k₀) (φ₂ : ℚ_[3] →+* K_big)
    (hd₁ : (d : k₀) ≠ 0) (hd₂ : (d : K_big) ≠ 0)
    {χ : ℚ[X]} (hχ_monic : χ.Monic) {F : ℤ_[3][X]}
    (hF_rat : F.map PadicInt.Coe.ringHom = χ.map (algebraMap ℚ ℚ_[3]))
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module k₀ V₁] [FiniteDimensional k₀ V₁]
    [AddCommGroup V₂] [Module K_big V₂] [FiniteDimensional K_big V₂]
    (T₁ : V₁ →ₗ[k₀] V₁) (T₂ : V₂ →ₗ[K_big] V₂)
    (hT₁d : T₁ ^ d = 1) (hT₂d : T₂ ^ d = 1)
    (hT₁_char : T₁.charpoly = (F.map (PadicInt.toZModPow 1)).map
      (φ₁.comp (ZMod.castHom (by norm_num : 3 ∣ 3 ^ 1) (ZMod 3))))
    (hT₂_char : T₂.charpoly = (F.map PadicInt.Coe.ringHom).map φ₂)
    {ω₁ : k₀} (hω₁ : IsPrimitiveRoot ω₁ d)
    {ω₂ : K_big} (hω₂ : IsPrimitiveRoot ω₂ d) :
    Module.finrank k₀ (LinearMap.ker (T₁ - ω₁ • LinearMap.id)) =
      Module.finrank K_big (LinearMap.ker (T₂ - ω₂ • LinearMap.id)) := by
  -- Step 1: Every root of `T₂.charpoly = χ.map (φ₂ ∘ algebraMap ℚ ℚ_[3])` in `AlgebraicClosure K_big`
  -- is an eigenvalue of `T₂`, hence satisfies `α ^ d = 1`, so `χ ∣ (X ^ d - 1) ^ χ.natDegree` in `ℚ[X]`.
  have hχ_dvd : χ ∣ (Polynomial.X ^ d - 1 : ℚ[X]) ^ χ.natDegree := by
    let ψ : ℚ →+* AlgebraicClosure K_big :=
      (algebraMap K_big (AlgebraicClosure K_big)).comp (φ₂.comp (algebraMap ℚ ℚ_[3]))
    have hψ_inj : Function.Injective ψ := ψ.injective
    have hsplit : (χ.map ψ).Splits := IsAlgClosed.splits (χ.map ψ)
    have hroots : ∀ α ∈ (χ.map ψ).roots, α ^ d = 1 := by
      intro α hα
      have hroot : Polynomial.IsRoot (χ.map ψ) α := Polynomial.isRoot_of_mem_roots hα
      let T₂bar := T₂.baseChange (AlgebraicClosure K_big)
      have hT₂bar_char : T₂bar.charpoly = χ.map ψ := by
        rw [LinearMap.charpoly_baseChange, hT₂_char, hF_rat, Polynomial.map_map, Polynomial.map_map]
        rfl
      rw [← hT₂bar_char] at hroot
      obtain ⟨v, hv_ne, hv_eig⟩ := exists_eigenvector_of_isRoot_charpoly T₂bar hroot
      have hpow : ∀ n : ℕ, (T₂bar ^ n) v = α ^ n • v := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ', Module.End.mul_apply, ih, LinearMap.map_smul, hv_eig,
            smul_smul, pow_succ]
      have hT₂bar_d : T₂bar ^ d = 1 := by
        have hpow_bc : ∀ n : ℕ, T₂bar ^ n = (T₂ ^ n).baseChange (AlgebraicClosure K_big) := by
          intro n
          induction n with
          | zero =>
            apply LinearMap.ext; intro x
            induction x using TensorProduct.inductionOn with
            | tmul a w => simp
            | add x y hx hy => rw [map_add, map_add, hx, hy]
          | succ n ih =>
            rw [pow_succ', pow_succ', ih]
            apply LinearMap.ext; intro x
            induction x using TensorProduct.inductionOn with
            | tmul a w => simp [T₂bar, Module.End.mul_apply]
            | add x y hx hy => rw [map_add, map_add, hx, hy]
        rw [hpow_bc d, hT₂d]
        apply LinearMap.ext; intro x
        induction x using TensorProduct.inductionOn with
        | tmul a w => simp
        | add x y hx hy => rw [map_add, map_add, hx, hy]
      have h1v : α ^ d • v = (1 : AlgebraicClosure K_big) • v := by
        rw [← hpow d, hT₂bar_d, Module.End.one_apply, one_smul]
      have hsub0 : (α ^ d - 1) • v = 0 := by
        rw [sub_smul, h1v, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub0).resolve_right hv_ne)
    have hmon_ψ : (χ.map ψ).Monic := hχ_monic.map ψ
    have hdeg_ψ : (χ.map ψ).natDegree = χ.natDegree := hχ_monic.natDegree_map ψ
    have hcard_roots : (χ.map ψ).roots.card = χ.natDegree := by
      rw [← hdeg_ψ]
      exact hsplit.natDegree_eq_card_roots.symm
    have hprod_eq : χ.map ψ = ((χ.map ψ).roots.map fun α => Polynomial.X - Polynomial.C α).prod :=
      hsplit.eq_prod_roots_of_monic hmon_ψ
    have hdvd_ψ : χ.map ψ ∣ ((Polynomial.X ^ d - 1 : ℚ[X]) ^ χ.natDegree).map ψ := by
      have hmap_Xd : ((Polynomial.X ^ d - 1 : ℚ[X]) ^ χ.natDegree).map ψ =
          (Polynomial.X ^ d - 1 : (AlgebraicClosure K_big)[X]) ^ (χ.map ψ).roots.card := by
        rw [hcard_roots, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_pow,
          Polynomial.map_X, Polynomial.map_one]
      rw [hprod_eq, hmap_Xd]
      have hlin_dvd : ∀ p ∈ ((χ.map ψ).roots.map fun α => Polynomial.X - Polynomial.C α),
          p ∣ (Polynomial.X ^ d - 1 : (AlgebraicClosure K_big)[X]) := by
        intro p hp
        obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hp
        exact Polynomial.dvd_iff_isRoot.mpr (by simp [Polynomial.IsRoot, hroots α hα])
      have hcard_map : ((χ.map ψ).roots.map fun α => Polynomial.X - Polynomial.C α).card =
          (χ.map ψ).roots.card := Multiset.card_map _ _
      rw [← hcard_map]
      exact multiset_prod_dvd_pow_card hlin_dvd
    -- Descent of divisibility from `(AlgebraicClosure K_big)[X]` back to `ℚ[X]` via `modByMonic`.
    have hmod0 : (((Polynomial.X ^ d - 1 : ℚ[X]) ^ χ.natDegree) %ₘ χ).map ψ = 0 := by
      rw [Polynomial.map_modByMonic ψ hχ_monic,
        Polynomial.modByMonic_eq_zero_iff_dvd hmon_ψ]
      exact hdvd_ψ
    have hmod_rat0 : ((Polynomial.X ^ d - 1 : ℚ[X]) ^ χ.natDegree) %ₘ χ = 0 := by
      apply Polynomial.map_injective ψ hψ_inj
      simpa using hmod0
    exact (Polynomial.modByMonic_eq_zero_iff_dvd hχ_monic).mp hmod_rat0
  obtain ⟨c, hc⟩ := exists_cyclotomic_prod_eq_of_dvd_X_pow_sub_one_pow hd hχ_monic hχ_dvd
  -- Step 2: `P_int := ∏ m ∈ d.divisors, (cyclotomic m ℤ) ^ (c m)` lifts `χ` to `ℤ[X]`, hence `F`!
  let P_int : ℤ[X] := ∏ m ∈ d.divisors, (Polynomial.cyclotomic m ℤ) ^ (c m)
  have hP_rat : P_int.map (Int.castRingHom ℚ) = χ := by
    rw [hc]
    simp only [P_int, Polynomial.map_prod, Polynomial.map_pow, Polynomial.map_cyclotomic_int]
  have hF_eq : F = P_int.map (Int.castRingHom ℤ_[3]) := by
    apply Polynomial.map_injective PadicInt.Coe.ringHom (fun a b h => Subtype.ext h)
    rw [hF_rat, ← hP_rat, Polynomial.map_map, Polynomial.map_map]
    exact congrArg (fun φ => P_int.map φ) (RingHom.ext_int _ _)
  -- Step 3: Compute both eigenspace dimensions via `rootMultiplicity_prod_cyclotomic_eq`!
  have hT₁_prod : T₁.charpoly = ∏ m ∈ d.divisors, (Polynomial.cyclotomic m k₀) ^ (c m) := by
    rw [hT₁_char, hF_eq, Polynomial.map_map, Polynomial.map_map]
    have hcast : ((φ₁.comp (ZMod.castHom (by norm_num : 3 ∣ 3 ^ 1) (ZMod 3))).comp
        (PadicInt.toZModPow 1)).comp (Int.castRingHom ℤ_[3]) = Int.castRingHom k₀ :=
      RingHom.ext_int _ _
    rw [hcast]
    simp only [P_int, Polynomial.map_prod, Polynomial.map_pow, Polynomial.map_cyclotomic_int]
  have hT₂_prod : T₂.charpoly = ∏ m ∈ d.divisors, (Polynomial.cyclotomic m K_big) ^ (c m) := by
    rw [hT₂_char, hF_eq, Polynomial.map_map, Polynomial.map_map]
    have hcast : (φ₂.comp PadicInt.Coe.ringHom).comp (Int.castRingHom ℤ_[3]) =
        Int.castRingHom K_big := RingHom.ext_int _ _
    rw [hcast]
    simp only [P_int, Polynomial.map_prod, Polynomial.map_pow, Polynomial.map_cyclotomic_int]
  rw [finrank_ker_sub_smul_eq_rootMultiplicity T₁ hd hd₁ hT₁d hω₁.pow_eq_one,
    finrank_ker_sub_smul_eq_rootMultiplicity T₂ hd hd₂ hT₂d hω₂.pow_eq_one,
    hT₁_prod, hT₂_prod,
    rootMultiplicity_prod_cyclotomic_eq hd hd₁ hω₁ c,
    rootMultiplicity_prod_cyclotomic_eq hd hd₂ hω₂ c]

/-- **Cyclotomic Charpoly Eigenspace Invariance for Integer/Permutation Operators**:
Same invariance for an integer monic polynomial `P ∈ ℤ[X]` reducing to BOTH `k₀` (of char `3`)
and `K_big` (an extension of `ℚ_[3]`). -/
theorem finrank_ker_sub_smul_eq_of_int_charpoly
    {d : ℕ} (hd : 0 < d)
    {k₀ K_big : Type*} [Field k₀] [Field K_big]
    (φ₁ : ZMod 3 →+* k₀) (φ₂ : ℚ_[3] →+* K_big)
    (hd₁ : (d : k₀) ≠ 0) (hd₂ : (d : K_big) ≠ 0)
    {P : ℤ[X]} (hP_monic : P.Monic)
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module k₀ V₁] [FiniteDimensional k₀ V₁]
    [AddCommGroup V₂] [Module K_big V₂] [FiniteDimensional K_big V₂]
    (T₁ : V₁ →ₗ[k₀] V₁) (T₂ : V₂ →ₗ[K_big] V₂)
    (hT₁d : T₁ ^ d = 1) (hT₂d : T₂ ^ d = 1)
    (hT₁_char : T₁.charpoly = P.map (Int.castRingHom k₀))
    (hT₂_char : T₂.charpoly = P.map (Int.castRingHom K_big))
    {ω₁ : k₀} (hω₁ : IsPrimitiveRoot ω₁ d)
    {ω₂ : K_big} (hω₂ : IsPrimitiveRoot ω₂ d) :
    Module.finrank k₀ (LinearMap.ker (T₁ - ω₁ • LinearMap.id)) =
      Module.finrank K_big (LinearMap.ker (T₂ - ω₂ • LinearMap.id)) := by
  refine finrank_ker_sub_smul_eq_of_padic_rat_charpoly hd φ₁ φ₂ hd₁ hd₂
    (hP_monic.map (Int.castRingHom ℚ)) (F := P.map (Int.castRingHom ℤ_[3])) ?_
    T₁ T₂ hT₁d hT₂d ?_ ?_ hω₁ hω₂
  · rw [Polynomial.map_map, Polynomial.map_map]
    exact congrArg (fun φ => P.map φ) (RingHom.ext_int _ _)
  · rw [hT₁_char, Polynomial.map_map, Polynomial.map_map]
    exact congrArg (fun φ => P.map φ) (RingHom.ext_int _ _)
  · rw [hT₂_char, Polynomial.map_map, Polynomial.map_map]
    exact congrArg (fun φ => P.map φ) (RingHom.ext_int _ _)

end CyclotomicEigenspace

/-! ### §0.3. Frobenius Reciprocity and Cyclic Eigenspace Projector -/

section FrobeniusReciprocity

/-- **Frobenius Reciprocity for Tensor Invariants with `Ind_J^G(μ)`**:
For ANY finite-dimensional `L`-representation `ρ_M : Representation L G M` (over a field `L`),
any subgroup `J ≤ G`, and any character `μ : J →* Lˣ`:
`(M ⊗_L IndFun J (ofOneDim L μ))^G ≃ₗ[L] { m ∈ M | ∀ j : J, ρ_M j m = (μ j)⁻¹ • m }`!
In particular, if `K_sub = ker μ ⊴ J` and `Q = J ⧸ K_sub` is cyclic generated by `j₀ : J`, then
`dim_L (M ⊗_L IndFun J (ofOneDim L μ))^G = dim_L ker(ρ_M(j₀)|_{M^{K_sub}} - (μ j₀)⁻¹ • id)`! -/
theorem finrank_invariants_tensor_indFun_oneDim_eq
    {G : Type*} [Group G] [Finite G]
    {L : Type*} [Field L]
    {M : Type*} [AddCommGroup M] [Module L M] [FiniteDimensional L M]
    (ρM : Representation L G M)
    (J : Subgroup G) (μ : J →* Lˣ)
    (j₀ : J) (hgen : ∀ j : J, ∃ (k : MonoidHom.ker μ) (n : ℕ), j = k.1 * j₀ ^ n) :
    Module.finrank L (Swan.invariantsSubmodule
        (ρM.tprod (Brauer.indFun J (Brauer.ofOneDim L μ))) ⊤) =
      Module.finrank L (LinearMap.ker
        ((ρM j₀).restrict (p := Swan.invariantsSubmodule ρM ((MonoidHom.ker μ).map J.subtype))
          (fun m hm => by
            intro ⟨g, hg⟩
            obtain ⟨k, hk, rfl⟩ := Subgroup.mem_map.mp hg
            have hconj : j₀⁻¹ * k * j₀ ∈ MonoidHom.ker μ := by
              rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp hk,
                mul_one, inv_mul_cancel]
            have hmemK : ((j₀⁻¹ * k * j₀ : J) : G) ∈ (MonoidHom.ker μ).map J.subtype :=
              Subgroup.mem_map.mpr ⟨_, hconj, rfl⟩
            have h1 := hm ⟨_, hmemK⟩
            have hmul : (k : G) * (j₀ : G) = (j₀ : G) * ((j₀⁻¹ * k * j₀ : J) : G) := by
              simp only [Subgroup.coe_mul, InvMemClass.coe_inv]; group
            change ρM k (ρM j₀ m) = ρM j₀ m
            rw [← Module.End.mul_apply, ← map_mul, hmul, map_mul, Module.End.mul_apply]
            exact congrArg (ρM j₀) h1) -
          ((μ j₀⁻¹ : Lˣ) : L) • LinearMap.id)) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype (G ⧸ J) := Fintype.ofFinite (G ⧸ J)
  let K : Subgroup G := (MonoidHom.ker μ).map J.subtype
  have hK_norm : ∀ m ∈ Swan.invariantsSubmodule ρM K, ρM j₀ m ∈ Swan.invariantsSubmodule ρM K := by
    intro m hm ⟨g, hg⟩
    obtain ⟨k, hk, rfl⟩ := Subgroup.mem_map.mp hg
    have hconj : j₀⁻¹ * k * j₀ ∈ MonoidHom.ker μ := by
      rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp hk,
        mul_one, inv_mul_cancel]
    have hmemK : ((j₀⁻¹ * k * j₀ : J) : G) ∈ K := Subgroup.mem_map.mpr ⟨_, hconj, rfl⟩
    have h1 := hm ⟨_, hmemK⟩
    change ρM k (ρM j₀ m) = ρM j₀ m
    have hmul : (k : G) * (j₀ : G) = (j₀ : G) * ((j₀⁻¹ * k * j₀ : J) : G) := by
      simp only [Subgroup.coe_mul, InvMemClass.coe_inv]; group
    rw [← Module.End.mul_apply, ← map_mul, hmul, map_mul, Module.End.mul_apply]
    exact congrArg (ρM j₀) h1
  let mkInd : G → Brauer.IndFun J (Brauer.ofOneDim L μ) := fun g =>
    ⟨fun x => if h : g⁻¹ * x ∈ J then ((μ ⟨g⁻¹ * x, h⟩⁻¹ : Lˣ) : L) else 0, fun x j => by
      dsimp only
      by_cases hx : g⁻¹ * x ∈ J
      · have hxj : g⁻¹ * (x * (j : G)) ∈ J := by
          rw [← mul_assoc]; exact J.mul_mem hx j.2
        rw [dite_eq_left hxj, dite_eq_left hx, Brauer.ofOneDim_apply]
        have heq : (⟨g⁻¹ * (x * (j : G)), hxj⟩ : J) = ⟨g⁻¹ * x, hx⟩ * j := by
          ext; simp [mul_assoc]
        rw [heq, mul_inv_rev, map_mul, Units.val_mul]
      · have hxj : ¬ g⁻¹ * (x * (j : G)) ∈ J := by
          intro hmem
          apply hx
          have : g⁻¹ * (x * (j : G)) * (j : G)⁻¹ ∈ J := J.mul_mem hmem (J.inv_mem j.2)
          simpa [mul_assoc] using this
        rw [dite_eq_right hxj, dite_eq_right hx, map_zero]⟩
  -- Evaluation at `1 ∈ G` gives a linear map `M ⊗_L IndFun J (ofOneDim L μ) →ₗ[L] M`.
  let ev1 : M ⊗[L] Brauer.IndFun J (Brauer.ofOneDim L μ) →ₗ[L] M :=
    TensorProduct.lift
      { toFun := fun m =>
          { toFun := fun f => f.1 1 • m
            map_add' := fun f₁ f₂ => add_smul _ _ _
            map_smul' := fun c f => smul_assoc c (f.1 1) m }
        map_add' := fun m₁ m₂ => by ext f; exact smul_add _ _ _
        map_smul' := fun c m => by ext f; exact smul_comm _ _ _ }
  -- More generally, evaluation at `g ∈ G`: `ev g (m ⊗ f) = f g • m`.
  let evAt : G → (M ⊗[L] Brauer.IndFun J (Brauer.ofOneDim L μ) →ₗ[L] M) := fun g =>
    TensorProduct.lift
      { toFun := fun m =>
          { toFun := fun f => f.1 g • m
            map_add' := fun f₁ f₂ => add_smul _ _ _
            map_smul' := fun c f => smul_assoc c (f.1 g) m }
        map_add' := fun m₁ m₂ => by ext f; exact smul_add _ _ _
        map_smul' := fun c m => by ext f; exact smul_comm _ _ _ }
  have hevAt_act : ∀ (g₀ g : G) (x : M ⊗[L] Brauer.IndFun J (Brauer.ofOneDim L μ)),
      evAt g (ρM.tprod (Brauer.indFun J (Brauer.ofOneDim L μ)) g₀ x) = ρM g₀ (evAt (g₀⁻¹ * g) x) := by
    intro g₀ g x
    induction x using TensorProduct.inductionOn with
    | tmul m f =>
      simp only [Representation.tprod_apply, TensorProduct.map_tmul, evAt, TensorProduct.lift.tmul,
        LinearMap.coe_mk, AddHom.coe_mk, Brauer.indFun_apply_val, LinearMap.map_smul]
    | add x y hx hy => rw [map_add, map_add, hx, hy, ← map_add, ← map_add]
  have hevAt_J : ∀ (g : G) (j : J) (x : M ⊗[L] Brauer.IndFun J (Brauer.ofOneDim L μ)),
      evAt (g * (j : G)) x = ((μ j⁻¹ : Lˣ) : L) • evAt g x := by
    intro g j x
    induction x using TensorProduct.inductionOn with
    | tmul m f =>
      simp only [evAt, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
        f.2 g j, Brauer.ofOneDim_apply, smul_smul]
    | add x y hx hy => rw [map_add, map_add, hx, hy, smul_add]
  have hinv_ev1 : ∀ (x : Swan.invariantsSubmodule
      (ρM.tprod (Brauer.indFun J (Brauer.ofOneDim L μ))) ⊤) (j : J),
      ρM j (ev1 x.1) = ((μ j⁻¹ : Lˣ) : L) • ev1 x.1 := by
    intro x j
    have hG := congrArg (evAt (j : G)) (x.2 ⟨j, Subgroup.mem_top _⟩)
    rw [hevAt_act, inv_mul_cancel] at hG
    have hJ := hevAt_J 1 j x.1
    rw [one_mul] at hJ
    exact hG.trans hJ
  let target := LinearMap.ker
    ((ρM j₀).restrict (fun m hm => hK_norm m hm) - ((μ j₀⁻¹ : Lˣ) : L) • LinearMap.id)
  let fwd : Swan.invariantsSubmodule (ρM.tprod (Brauer.indFun J (Brauer.ofOneDim L μ))) ⊤ →ₗ[L]
      target :=
    { toFun := fun x =>
        ⟨⟨ev1 x.1, fun ⟨g, hg⟩ => by
            obtain ⟨k, hk, rfl⟩ := Subgroup.mem_map.mp hg
            have h1 := hinv_ev1 x k
            rw [map_inv, MonoidHom.mem_ker.mp hk, inv_one, Units.val_one, one_smul] at h1
            exact h1⟩, by
          rw [LinearMap.mem_ker]
          apply Subtype.ext
          change ρM j₀ (ev1 x.1) - ((μ j₀⁻¹ : Lˣ) : L) • ev1 x.1 = 0
          exact sub_eq_zero.mpr (hinv_ev1 x j₀)⟩
      map_add' := fun x y => Subtype.ext (Subtype.ext (map_add ev1 x.1 y.1))
      map_smul' := fun c x => Subtype.ext (Subtype.ext (map_smul ev1 c x.1)) }
  let bwd : target →ₗ[L]
      Swan.invariantsSubmodule (ρM.tprod (Brauer.indFun J (Brauer.ofOneDim L μ))) ⊤ :=
    { toFun := fun m =>
        have hmJ : ∀ j : J, ρM j m.1.1 = ((μ j⁻¹ : Lˣ) : L) • m.1.1 := by
          intro j
          obtain ⟨k, n, rfl⟩ := hgen j
          have hmK : ρM k.1 m.1.1 = m.1.1 :=
            m.1.2 ⟨k.1, Subgroup.mem_map.mpr ⟨k.1, k.2, rfl⟩⟩
          have hmj0 : ρM j₀ m.1.1 = ((μ j₀⁻¹ : Lˣ) : L) • m.1.1 := by
            have hk0 := congrArg Subtype.val (LinearMap.mem_ker.mp m.2)
            exact sub_eq_zero.mp hk0
          have hpow : ∀ r : ℕ, ρM ((j₀ ^ r : J) : G) m.1.1 = ((μ (j₀ ^ r)⁻¹ : Lˣ) : L) • m.1.1 := by
            intro r
            induction r with
            | zero => simp
            | succ r ih =>
              rw [pow_succ', Subgroup.coe_mul, map_mul, Module.End.mul_apply, ih,
                LinearMap.map_smul, hmj0, smul_smul, mul_inv_rev, map_mul, Units.val_mul]
          have hμk : μ (k.1)⁻¹ = 1 := by rw [map_inv, MonoidHom.mem_ker.mp k.2, inv_one]
          rw [Subgroup.coe_mul, map_mul, Module.End.mul_apply, hpow n, LinearMap.map_smul, hmK,
            mul_inv_rev, map_mul, hμk, mul_one]
        ⟨∑ q : G ⧸ J, (ρM (Quotient.out q) m.1.1) ⊗ₜ[L] mkInd (Quotient.out q), by
          intro ⟨g₀, _⟩
          rw [map_sum]
          have hterm : ∀ q : G ⧸ J,
              (ρM.tprod (Brauer.indFun J (Brauer.ofOneDim L μ)) g₀)
                ((ρM (Quotient.out q) m.1.1) ⊗ₜ[L] mkInd (Quotient.out q)) =
              (ρM (Quotient.out (g₀ • q)) m.1.1) ⊗ₜ[L] mkInd (Quotient.out (g₀ • q)) := by
            intro q
            have hq : QuotientGroup.mk (s := J) (g₀ * Quotient.out q) = g₀ • q := by
              conv_rhs => rw [← Quotient.out_eq q]
              rfl
            have hj_mem : (Quotient.out (g₀ • q))⁻¹ * (g₀ * Quotient.out q) ∈ J := by
              rw [← QuotientGroup.eq]
              change Quotient.mk _ (Quotient.out (g₀ • q)) = QuotientGroup.mk (g₀ * Quotient.out q)
              rw [Quotient.out_eq, hq]
            let j : J := ⟨(Quotient.out (g₀ • q))⁻¹ * (g₀ * Quotient.out q), hj_mem⟩
            have hgj : g₀ * Quotient.out q = Quotient.out (g₀ • q) * (j : G) := by
              simp [j]
            have hM_eq : ρM g₀ (ρM (Quotient.out q) m.1.1) =
                ((μ j⁻¹ : Lˣ) : L) • ρM (Quotient.out (g₀ • q)) m.1.1 := by
              rw [← Module.End.mul_apply, ← map_mul, hgj, map_mul, Module.End.mul_apply,
                hmJ j, LinearMap.map_smul]
            have hInd_eq : Brauer.indFun J (Brauer.ofOneDim L μ) g₀ (mkInd (Quotient.out q)) =
                ((μ j : Lˣ) : L) • mkInd (Quotient.out (g₀ • q)) := by
              apply Subtype.ext
              funext x
              change (if h : (Quotient.out q)⁻¹ * (g₀⁻¹ * x) ∈ J then
                  ((μ ⟨(Quotient.out q)⁻¹ * (g₀⁻¹ * x), h⟩⁻¹ : Lˣ) : L) else 0) =
                ((μ j : Lˣ) : L) * (if h : (Quotient.out (g₀ • q))⁻¹ * x ∈ J then
                  ((μ ⟨(Quotient.out (g₀ • q))⁻¹ * x, h⟩⁻¹ : Lˣ) : L) else 0)
              have hrel : (Quotient.out q)⁻¹ * (g₀⁻¹ * x) =
                  (j : G)⁻¹ * ((Quotient.out (g₀ • q))⁻¹ * x) := by
                have := congrArg (fun a => a⁻¹ * x) hgj
                simpa [mul_inv_rev, mul_assoc] using this
              simp_rw [hrel]
              by_cases hx : (Quotient.out (g₀ • q))⁻¹ * x ∈ J
              · have hx' : (j : G)⁻¹ * ((Quotient.out (g₀ • q))⁻¹ * x) ∈ J :=
                  J.mul_mem (J.inv_mem j.2) hx
                rw [dite_eq_left hx, dite_eq_left hx']
                have heq : (⟨(j : G)⁻¹ * ((Quotient.out (g₀ • q))⁻¹ * x), hx'⟩ : J) =
                    j⁻¹ * ⟨(Quotient.out (g₀ • q))⁻¹ * x, hx⟩ := by ext; rfl
                rw [heq, mul_inv_rev, inv_inv, map_mul, Units.val_mul, mul_comm]
              · have hx' : ¬ (j : G)⁻¹ * ((Quotient.out (g₀ • q))⁻¹ * x) ∈ J := by
                  intro hmem
                  apply hx
                  have := J.mul_mem j.2 hmem
                  simpa [mul_assoc] using this
                rw [dite_eq_right hx, dite_eq_right hx', mul_zero]
            simp only [Representation.tprod_apply, TensorProduct.map_tmul, hM_eq, hInd_eq,
              TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
            rw [← Units.val_mul, map_inv, mul_inv_cancel, Units.val_one, one_smul]
          simp_rw [hterm]
          exact Fintype.sum_equiv (MulAction.toPerm g₀) _ _ (fun _ => rfl)⟩
      map_add' := fun m₁ m₂ => Subtype.ext (by
        simp only [Submodule.coe_add, map_add, TensorProduct.add_tmul, Finset.sum_add_distrib])
      map_smul' := fun c m => Subtype.ext (by
        simp only [SetLike.val_smul, LinearMap.map_smul, TensorProduct.smul_tmul',
          Finset.smul_sum, RingHom.id_apply]) }
  have hleft : Function.LeftInverse bwd fwd := by
    intro x
    apply Subtype.ext
    let bInd : Module.Basis (G ⧸ J) L (Brauer.IndFun J (Brauer.ofOneDim L μ)) :=
      (Pi.basisFun L (G ⧸ J)).map (Brauer.indFunLinearEquiv J (Brauer.ofOneDim L μ)).symm
    have hbInd_eq : ∀ q : G ⧸ J, bInd q = mkInd (Quotient.out q) := by
      intro q
      apply Subtype.ext
      funext g
      rw [show bInd q = (Brauer.indFunLinearEquiv J (Brauer.ofOneDim L μ)).symm (Pi.single q 1) from by
        simp [bInd, Module.Basis.map_apply, Pi.basisFun_apply]]
      change ((Brauer.ofOneDim L μ) ⟨(Quotient.out (g : G ⧸ J))⁻¹ * g, _⟩⁻¹)
          (Pi.single (M := fun _ : G ⧸ J => L) q (1 : L) (g : G ⧸ J)) =
        if h : (Quotient.out q)⁻¹ * g ∈ J then
          ((μ ⟨(Quotient.out q)⁻¹ * g, h⟩⁻¹ : Lˣ) : L) else 0
      by_cases hq : (g : G ⧸ J) = q
      · have hmem : (Quotient.out q)⁻¹ * g ∈ J := by
          rw [← QuotientGroup.eq]
          change Quotient.mk _ (Quotient.out q) = (g : G ⧸ J)
          rw [Quotient.out_eq, hq]
        simp only [dite_eq_left hmem, hq, Pi.single_eq_same, Brauer.ofOneDim_apply, mul_one]
      · have hmem : ¬ (Quotient.out q)⁻¹ * g ∈ J := by
          intro h
          apply hq
          rw [← Quotient.out_eq q]
          exact (QuotientGroup.eq.mpr h).symm
        rw [dite_eq_right hmem, Pi.single_eq_of_ne hq, map_zero]
    have hdecomp : ∀ y : M ⊗[L] Brauer.IndFun J (Brauer.ofOneDim L μ),
        y = ∑ q : G ⧸ J, (evAt (Quotient.out q) y) ⊗ₜ[L] mkInd (Quotient.out q) := by
      intro y
      induction y using TensorProduct.inductionOn with
      | tmul m f =>
        conv_lhs => rw [← bInd.sum_repr f]
        rw [TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [hbInd_eq q, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
        have hrepr : bInd.repr f q = f.1 (Quotient.out q) := rfl
        rw [hrepr]
        rfl
      | add y₁ y₂ hy₁ hy₂ =>
        conv_lhs => rw [hy₁, hy₂]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ => by rw [map_add, TensorProduct.add_tmul]
    conv_rhs => rw [hdecomp x.1]
    refine Finset.sum_congr rfl fun q _ => ?_
    congr 1
    have hG := congrArg (evAt (Quotient.out q)) (x.2 ⟨Quotient.out q, Subgroup.mem_top _⟩)
    rw [hevAt_act, inv_mul_cancel] at hG
    exact hG
  have hright : Function.RightInverse bwd fwd := by
    intro m
    apply Subtype.ext
    apply Subtype.ext
    change ev1 (∑ q : G ⧸ J, (ρM (Quotient.out q) m.1.1) ⊗ₜ[L] mkInd (Quotient.out q)) = m.1.1
    rw [map_sum]
    set q₁ : G ⧸ J := QuotientGroup.mk (1 : G)
    rw [Finset.sum_eq_single q₁]
    · have hmem : (Quotient.out q₁)⁻¹ * (1 : G) ∈ J := by
        rw [← QuotientGroup.eq]
        change Quotient.mk _ (Quotient.out q₁) = q₁
        exact Quotient.out_eq q₁
      simp only [ev1, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk, mkInd]
      rw [dite_eq_left hmem]
      have houtJ : Quotient.out q₁ ∈ J := by
        have h := J.inv_mem hmem
        simpa using h
      let j : J := ⟨Quotient.out q₁, houtJ⟩
      have hmJ : ρM j m.1.1 = ((μ j⁻¹ : Lˣ) : L) • m.1.1 := by
        obtain ⟨k, n, hj_eq⟩ := hgen j
        have hmK : ρM k.1 m.1.1 = m.1.1 :=
          m.1.2 ⟨k.1, Subgroup.mem_map.mpr ⟨k.1, k.2, rfl⟩⟩
        have hmj0 : ρM j₀ m.1.1 = ((μ j₀⁻¹ : Lˣ) : L) • m.1.1 :=
          sub_eq_zero.mp (congrArg Subtype.val (LinearMap.mem_ker.mp m.2))
        have hpow : ∀ r : ℕ, ρM ((j₀ ^ r : J) : G) m.1.1 = ((μ (j₀ ^ r)⁻¹ : Lˣ) : L) • m.1.1 := by
          intro r
          induction r with
          | zero => simp
          | succ r ih =>
            rw [pow_succ', Subgroup.coe_mul, map_mul, Module.End.mul_apply, ih,
              LinearMap.map_smul, hmj0, smul_smul, mul_inv_rev, map_mul, Units.val_mul]
        have hμk : μ (k.1)⁻¹ = 1 := by rw [map_inv, MonoidHom.mem_ker.mp k.2, inv_one]
        rw [hj_eq, Subgroup.coe_mul, map_mul, Module.End.mul_apply, hpow n, LinearMap.map_smul,
          hmK, mul_inv_rev, map_mul, hμk, mul_one]
      have heq_j : (⟨(Quotient.out q₁)⁻¹ * 1, hmem⟩ : J)⁻¹ = j := by ext; simp [j]
      rw [heq_j]
      change ((μ j : Lˣ) : L) • ρM j m.1.1 = m.1.1
      rw [hmJ, smul_smul, ← Units.val_mul, map_inv, mul_inv_cancel, Units.val_one, one_smul]
    · intro q _ hq
      simp only [ev1, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk, mkInd]
      have hnot : ¬ (Quotient.out q)⁻¹ * (1 : G) ∈ J := by
        intro hmem
        apply hq
        rw [← Quotient.out_eq q]
        exact QuotientGroup.eq.mpr hmem
      rw [dite_eq_right hnot, zero_smul]
    · intro hnot; exact absurd (Finset.mem_univ q₁) hnot
  let e : (Swan.invariantsSubmodule (ρM.tprod (Brauer.indFun J (Brauer.ofOneDim L μ))) ⊤) ≃ₗ[L]
      target :=
    { fwd with invFun := bwd, left_inv := hleft, right_inv := hright }
  exact e.finrank_eq

end FrobeniusReciprocity

end AlgebraicCore

/-! ## §1. Mod-3 1D Grothendieck–Ogg–Shafarevich on Open Curves -/

section Mod3GOS

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme Stacks.EtaleCohomology

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize

private local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-! ### §1.1. Exactness of Eigenspaces for Finite-Order Coprime Automorphisms -/

section EigenspaceExactness

/-- If `T : V →ₗ[L] V` satisfies `T ^ d = 1` with `(d : L) ≠ 0` and `α ^ d = 1`, then the
averaging projector `e = d⁻¹ • ∑_{t : Fin d} α⁻¹ ^ t • T ^ t` is an idempotent with
`range e = ker (T - α • id)` and `T ∘ e = α • e`. -/
lemma eigenspace_projector_properties
    {L : Type*} [Field L] {V : Type*} [AddCommGroup V] [Module L V]
    (T : V →ₗ[L] V) (d : ℕ) (hd0 : (d : L) ≠ 0) (hTd : T ^ d = 1)
    (α : Lˣ) (hαd : α ^ d = 1) :
    let e : V →ₗ[L] V :=
      (d : L)⁻¹ • ∑ t : Fin d, (((α⁻¹ : Lˣ) ^ (t : ℕ) : Lˣ) : L) • (T ^ (t : ℕ))
    e ∘ₗ e = e ∧
      T ∘ₗ e = (α : L) • e ∧
      LinearMap.range e = LinearMap.ker (T - (α : L) • LinearMap.id) ∧
      ∀ v : V, T v = (α : L) • v → e v = v := by
  intro e
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (fun h => hd0 (by simp [h]))
  have hTe : T ∘ₗ e = (α : L) • e := by
    ext v
    simp only [e, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply,
      map_smul, map_sum, Module.End.pow_apply]
    rw [smul_comm (α : L) (d : L)⁻¹ _]
    congr 1
    rw [Finset.smul_sum]
    have hterm : ∀ t : Fin d,
        (((α⁻¹ : Lˣ) ^ (t : ℕ) : Lˣ) : L) • T ((T ^ (t : ℕ)) v) =
          (α : L) • ((((α⁻¹ : Lˣ) ^ ((t : ℕ) + 1) : Lˣ) : L) • (T ^ ((t : ℕ) + 1)) v) := by
      intro t
      rw [smul_smul, ← Units.val_mul, pow_succ', ← mul_assoc,
        mul_inv_cancel, one_mul, pow_succ', Module.End.mul_apply]
    simp_rw [← Module.End.pow_apply, hterm]
    -- Reindex `t ↦ (t + 1) mod d` using `T^d = 1` and `α^d = 1`
    let σ : Fin d ≃ Fin d :=
      { toFun := fun t => ⟨(t.1 + 1) % d, Nat.mod_lt _ hd_pos⟩
        invFun := fun t => ⟨(t.1 + (d - 1)) % d, Nat.mod_lt _ hd_pos⟩
        left_inv := fun t => Fin.ext (by
          change ((t.1 + 1) % d + (d - 1)) % d = t.1
          rw [Nat.mod_add_mod, add_assoc, show 1 + (d - 1) = d by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt t.2])
        right_inv := fun t => Fin.ext (by
          change ((t.1 + (d - 1)) % d + 1) % d = t.1
          rw [Nat.mod_add_mod, add_assoc, show (d - 1) + 1 = d by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt t.2]) }
    refine Fintype.sum_equiv σ _ _ (fun t => ?_)
    have hmod : ((σ t : Fin d) : ℕ) = ((t : ℕ) + 1) % d := rfl
    have hα_mod : (α⁻¹ : Lˣ) ^ ((σ t : Fin d) : ℕ) = (α⁻¹ : Lˣ) ^ ((t : ℕ) + 1) := by
      rw [hmod]
      have hinv : (α⁻¹ : Lˣ) ^ d = 1 := by rw [inv_pow, hαd, inv_one]
      have hdiv := Nat.div_add_mod ((t : ℕ) + 1) d
      conv_rhs => rw [← hdiv, pow_add, pow_mul, hinv, one_pow, one_mul]
    have hT_mod : T ^ ((σ t : Fin d) : ℕ) = T ^ ((t : ℕ) + 1) := by
      rw [hmod]
      have hdiv := Nat.div_add_mod ((t : ℕ) + 1) d
      conv_rhs => rw [← hdiv, pow_add, pow_mul, hTd, one_pow, one_mul]
    rw [hα_mod, hT_mod]
  have hfix : ∀ v : V, T v = (α : L) • v → e v = v := by
    intro v hv
    have hpow : ∀ n : ℕ, (T ^ n) v = ((α ^ n : Lˣ) : L) • v := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', Module.End.mul_apply, ih, LinearMap.map_smul, hv, smul_smul,
          ← Units.val_mul, pow_succ]
    simp only [e, LinearMap.smul_apply, LinearMap.sum_apply, hpow, smul_smul, ← Units.val_mul,
      ← mul_pow, inv_mul_cancel, one_pow, Units.val_one, one_smul, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul L d v, smul_smul, inv_mul_cancel₀ hd0, one_smul]
  have hee : e ∘ₗ e = e := by
    ext v
    have hTev : T (e v) = (α : L) • (e v) := LinearMap.congr_fun hTe v
    exact hfix (e v) hTev
  have hrng : LinearMap.range e = LinearMap.ker (T - (α : L) • LinearMap.id) := by
    ext v
    simp only [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, sub_eq_zero]
    constructor
    · rintro ⟨w, rfl⟩
      exact LinearMap.congr_fun hTe w
    · intro hv
      exact ⟨v, hfix v hv⟩
  exact ⟨hee, hTe, hrng, hfix⟩

/-- Taking the `α`-eigenspace `ker(T - α • id)` is exact on equivariant short exact sequences
for finite-order endomorphisms of order `d` invertible in `L`. -/
lemma finrank_ker_sub_smul_of_equivariant_shortExact
    {L : Type*} [Field L]
    {A B C : Type*} [AddCommGroup A] [Module L A] [FiniteDimensional L A]
    [AddCommGroup B] [Module L B] [FiniteDimensional L B]
    [AddCommGroup C] [Module L C] [FiniteDimensional L C]
    (f : A →ₗ[L] B) (g : B →ₗ[L] C)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hex : LinearMap.range f = LinearMap.ker g)
    (TA : A →ₗ[L] A) (TB : B →ₗ[L] B) (TC : C →ₗ[L] C)
    (hfT : f ∘ₗ TA = TB ∘ₗ f) (hgT : g ∘ₗ TB = TC ∘ₗ g)
    (d : ℕ) (hd0 : (d : L) ≠ 0) (hTBd : TB ^ d = 1) (hTCd : TC ^ d = 1)
    (α : Lˣ) (hαd : α ^ d = 1) :
    Module.finrank L (LinearMap.ker (TB - (α : L) • LinearMap.id)) =
      Module.finrank L (LinearMap.ker (TA - (α : L) • LinearMap.id)) +
        Module.finrank L (LinearMap.ker (TC - (α : L) • LinearMap.id)) := by
  let KA := LinearMap.ker (TA - (α : L) • LinearMap.id)
  let KB := LinearMap.ker (TB - (α : L) • LinearMap.id)
  let KC := LinearMap.ker (TC - (α : L) • LinearMap.id)
  have hf_mem : ∀ a ∈ KA, f a ∈ KB := by
    intro a ha
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero] at ha ⊢
    calc TB (f a) = f (TA a) := (LinearMap.congr_fun hfT a).symm
      _ = (α : L) • f a := by rw [ha, map_smul]
  have hg_mem : ∀ b ∈ KB, g b ∈ KC := by
    intro b hb
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero] at hb ⊢
    calc TC (g b) = g (TB b) := (LinearMap.congr_fun hgT b).symm
      _ = (α : L) • g b := by rw [hb, map_smul]
  let fK : KA →ₗ[L] KB := f.restrict hf_mem
  let gK : KB →ₗ[L] KC := g.restrict hg_mem
  have hfK_inj : Function.Injective fK := fun x y hxy =>
    Subtype.ext (hf (congrArg Subtype.val hxy))
  have hgK_surj : Function.Surjective gK := by
    intro c
    obtain ⟨b, hb⟩ := hg c.1
    obtain ⟨_, hTeB, hrngB, hfixB⟩ := eigenspace_projector_properties TB d hd0 hTBd α hαd
    obtain ⟨_, _, _, hfixC⟩ := eigenspace_projector_properties TC d hd0 hTCd α hαd
    let eB : B →ₗ[L] B :=
      (d : L)⁻¹ • ∑ t : Fin d, (((α⁻¹ : Lˣ) ^ (t : ℕ) : Lˣ) : L) • (TB ^ (t : ℕ))
    let eC : C →ₗ[L] C :=
      (d : L)⁻¹ • ∑ t : Fin d, (((α⁻¹ : Lˣ) ^ (t : ℕ) : Lˣ) : L) • (TC ^ (t : ℕ))
    have hg_pow : ∀ n : ℕ, g ∘ₗ (TB ^ n) = (TC ^ n) ∘ₗ g := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', pow_succ', Module.End.mul_eq_comp, Module.End.mul_eq_comp,
          ← LinearMap.comp_assoc, hgT, LinearMap.comp_assoc, ih, ← LinearMap.comp_assoc]
    have hge : g (eB b) = eC (g b) := by
      simp only [eB, eC, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      exact congrArg _ (LinearMap.congr_fun (hg_pow t.1) b)
    have heB_mem : eB b ∈ KB := by
      change eB b ∈ LinearMap.ker (TB - (α : L) • LinearMap.id)
      rw [← hrngB]; exact LinearMap.mem_range_self eB b
    refine ⟨⟨eB b, heB_mem⟩, Subtype.ext ?_⟩
    change g (eB b) = c.1
    rw [hge, hb]
    exact hfixC c.1 (sub_eq_zero.mp (LinearMap.mem_ker.mp c.2))
  have hexK : LinearMap.range fK = LinearMap.ker gK := by
    ext ⟨b, hb⟩
    simp only [LinearMap.mem_range, LinearMap.mem_ker, Subtype.ext_iff]
    constructor
    · rintro ⟨⟨a, ha⟩, hfa⟩
      change g b = 0
      rw [← hfa]
      have : f a ∈ LinearMap.ker g := hex ▸ LinearMap.mem_range_self f a
      exact LinearMap.mem_ker.mp this
    · intro hgb
      have hmem : b ∈ LinearMap.range f := hex.symm ▸ LinearMap.mem_ker.mpr hgb
      obtain ⟨a, ha⟩ := hmem
      have ha_mem : a ∈ KA := by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
          sub_eq_zero]
        apply hf
        rw [map_smul, ha]
        change (f ∘ₗ TA) a = (α : L) • b
        rw [hfT]
        change TB (f a) = (α : L) • b
        rw [ha]
        exact sub_eq_zero.mp (LinearMap.mem_ker.mp hb)
      exact ⟨⟨a, ha_mem⟩, ha⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker gK
  rw [LinearMap.range_eq_top.mpr hgK_surj, finrank_top, ← hexK,
    LinearMap.finrank_range_of_inj hfK_inj] at h1
  change Module.finrank L KB = Module.finrank L KA + Module.finrank L KC
  omega

/-- Dimension of an eigenspace of the base change of an endomorphism to a field extension
equals the dimension over the base field when the eigenvalue lies in the extension,
and scales by `[k₀ : ZMod 3]` when viewed over `ZMod 3`. -/
lemma finrank_baseChange_ker_sub_smul_eq_mul
    {F L : Type*} [Field F] [Field L] [Algebra F L] [Module.Finite F L]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (T : V →ₗ[F] V) (α : L) :
    Module.finrank F (LinearMap.ker (T.baseChange L - α • LinearMap.id)) =
      Module.finrank F L * Module.finrank L (LinearMap.ker (T.baseChange L - α • LinearMap.id)) :=
  (Module.finrank_mul_finrank F L _).symm

end EigenspaceExactness

/-! ### §1.2. Compactly Supported `ZMod 3`-Cohomology on Curves -/

section Mod3CurveCohomology

/-- Compactly supported `ZMod 3`-cohomology in degree `i` of a single sheaf `ℱ` on `U`
over `K`, computed via compactification `jU`. -/
abbrev HcMod3 {K : Type} [Field K] {U : Scheme.{0}}
    (fU : U ⟶ Spec (.of K)) [LocallyOfFiniteType fU] [QuasiCompact fU] [IsSeparated fU]
    (jU : CompactificationOf (Over.mk fU)) (i : ℤ) :
    EtaleModules.{0, 0} (ZMod 3) U ⥤ ModuleCat.{1} (ZMod 3) :=
  DerivedCategory.Plus.singleFunctor (EtaleModules.{0, 0} (ZMod 3) U) 0 ⋙
    compactlySupportedCohomologyGroup.{0, 0} K fU jU (ZMod 3) i

/-- Compactly supported `ZMod 3`-cohomology of a sheaf on a curve over a separably closed field
vanishes outside degrees `0, 1, 2`. -/
lemma isZero_HcMod3_of_not_mem {K : Type} [Field K] [IsSepClosed K] {U : Scheme.{0}}
    (fU : U ⟶ Spec (.of K)) [LocallyOfFiniteType fU] [QuasiCompact fU] [IsSeparated fU]
    (jU : CompactificationOf (Over.mk fU))
    (hU : topologicalKrullDim U ≤ ((1 : ℕ) : WithBot ℕ∞))
    (ℱ : EtaleModules.{0, 0} (ZMod 3) U) {i : ℤ} (hi : i < 0 ∨ 2 < i) :
    IsZero ((HcMod3 fU jU i).obj ℱ) :=
  hasAmplitude02_compactlySupportedCohomology_curve (ZMod 3) K fU jU hU ℱ i hi

/-- Every `ZMod 3`-module sheaf on a scheme is torsion (`3 • x = 0`). -/
lemma isTorsionEtaleModule_zmod3 {U : Scheme.{0}} (ℱ : EtaleModules.{0, 0} (ZMod 3) U) :
    IsTorsionEtaleModule.{0, 0} (ZMod 3) U ℱ := fun V x =>
  ⟨⊤, U.smallEtaleTopology.top_mem V, fun _ g _ => ⟨3, by norm_num, by
    rw [← Nat.cast_smul_eq_nsmul (ZMod 3) 3]
    change (0 : ZMod 3) • _ = 0
    exact zero_smul _ _⟩⟩

/-- Every object of `D⁺(EtaleModules (ZMod 3) U)` lies in `isTorsionPlus`. -/
lemma isTorsionPlus_zmod3 {U : Scheme.{0}}
    (X : DerivedCategory.Plus (EtaleModules.{0, 0} (ZMod 3) U)) :
    isTorsionPlus.{0, 0} (ZMod 3) U X := fun i =>
  isTorsionEtaleModule_zmod3 ((DerivedCategory.Plus.homologyFunctor _ i).obj X)

/-- Compactly supported `ZMod 3`-cohomology is independent of the chosen compactification. -/
def HcMod3_compactificationIso {K : Type} [Field K] {U : Scheme.{0}}
    [CompactSpace U] [QuasiSeparatedSpace U]
    (fU : U ⟶ Spec (.of K)) [LocallyOfFiniteType fU] [QuasiCompact fU] [IsSeparated fU]
    (j₁ j₂ : CompactificationOf (Over.mk fU)) (i : ℤ) :
    HcMod3 fU j₁ i ≅ HcMod3 fU j₂ i :=
  NatIso.ofComponents
    (fun ℱ =>
      (DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} (ZMod 3)) i).mapIso
        ((etaleModuleDerivedGlobalSections.{0, 0} (ZMod 3) (Spec (.of K))).mapIso
          ((derivedLowerShriekCompactificationIso fU j₁ j₂ (ZMod 3)).app
            ⟨(DerivedCategory.Plus.singleFunctor _ 0).obj ℱ, isTorsionPlus_zmod3 _⟩)))
    (fun {ℱ 𝒢} φ => by
      have hnat := (derivedLowerShriekCompactificationIso fU j₁ j₂ (ZMod 3)).hom.naturality
        (ObjectProperty.homMk ((DerivedCategory.Plus.singleFunctor _ 0).map φ) :
          (⟨(DerivedCategory.Plus.singleFunctor _ 0).obj ℱ, isTorsionPlus_zmod3 _⟩ :
            (isTorsionPlus.{0, 0} (ZMod 3) U).FullSubcategory) ⟶
          ⟨(DerivedCategory.Plus.singleFunctor _ 0).obj 𝒢, isTorsionPlus_zmod3 _⟩)
      have h1 := congrArg
        ((etaleModuleDerivedGlobalSections.{0, 0} (ZMod 3) (Spec (.of K))) ⋙
          DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} (ZMod 3)) i).map hnat
      rw [Functor.map_comp, Functor.map_comp] at h1
      exact h1)

/-- A short exact sequence of sheaves on `U` induces a distinguished triangle in
`DerivedCategory (ModuleCat.{1} (ZMod 3))` under `RΓ_c(U, -)`. -/
lemma exists_distTriang_HcMod3_of_shortExact {K : Type} [Field K] {U : Scheme.{0}}
    (fU : U ⟶ Spec (.of K)) [LocallyOfFiniteType fU] [QuasiCompact fU] [IsSeparated fU]
    (jU : CompactificationOf (Over.mk fU))
    (S : ShortComplex (EtaleModules.{0, 0} (ZMod 3) U)) (hS : S.ShortExact) :
    let RF : DerivedCategory.Plus (EtaleModules.{0, 0} (ZMod 3) U) ⥤
        DerivedCategory (ModuleCat.{1} (ZMod 3)) :=
      compactlySupportedCohomology.{0, 0} K fU jU (ZMod 3) ⋙ DerivedCategory.Plus.ι
    ∃ δ, RF.mapTriangle.obj
        (Triangle.mk ((DerivedCategory.Plus.singleFunctor _ 0).map S.f)
          ((DerivedCategory.Plus.singleFunctor _ 0).map S.g) δ) ∈
      distTriang (DerivedCategory (ModuleCat.{1} (ZMod 3))) := by
  intro RF
  obtain ⟨δ, hT⟩ := Functor.exists_distTriang_singleFunctor (A := EtaleModules.{0, 0} (ZMod 3) U) hS
  exact ⟨δ, RF.map_distinguished _ hT⟩

/-- Long exact sequence exactness & Euler characteristic additivity for a short exact sequence
of `ZMod 3`-sheaves on a curve over a separably closed field. -/
theorem module_finite_and_eulerChar_HcMod3_of_shortExact
    {K : Type} [Field K] [IsSepClosed K] {U : Scheme.{0}}
    (fU : U ⟶ Spec (.of K)) [LocallyOfFiniteType fU] [QuasiCompact fU] [IsSeparated fU]
    (jU : CompactificationOf (Over.mk fU))
    (hU : topologicalKrullDim U ≤ ((1 : ℕ) : WithBot ℕ∞))
    (S : ShortComplex (EtaleModules.{0, 0} (ZMod 3) U)) (hS : S.ShortExact)
    [Module.Finite (ZMod 3) ((HcMod3 fU jU 0).obj S.X₁)]
    [Module.Finite (ZMod 3) ((HcMod3 fU jU 1).obj S.X₁)]
    [Module.Finite (ZMod 3) ((HcMod3 fU jU 2).obj S.X₁)]
    [Module.Finite (ZMod 3) ((HcMod3 fU jU 0).obj S.X₃)]
    [Module.Finite (ZMod 3) ((HcMod3 fU jU 1).obj S.X₃)]
    [Module.Finite (ZMod 3) ((HcMod3 fU jU 2).obj S.X₃)] :
    Module.Finite (ZMod 3) ((HcMod3 fU jU 0).obj S.X₂) ∧
    Module.Finite (ZMod 3) ((HcMod3 fU jU 1).obj S.X₂) ∧
    Module.Finite (ZMod 3) ((HcMod3 fU jU 2).obj S.X₂) ∧
    ((Module.finrank (ZMod 3) ((HcMod3 fU jU 0).obj S.X₂) : ℤ) -
        (Module.finrank (ZMod 3) ((HcMod3 fU jU 1).obj S.X₂) : ℤ) +
        (Module.finrank (ZMod 3) ((HcMod3 fU jU 2).obj S.X₂) : ℤ) =
      ((Module.finrank (ZMod 3) ((HcMod3 fU jU 0).obj S.X₁) : ℤ) -
        (Module.finrank (ZMod 3) ((HcMod3 fU jU 1).obj S.X₁) : ℤ) +
        (Module.finrank (ZMod 3) ((HcMod3 fU jU 2).obj S.X₁) : ℤ)) +
      ((Module.finrank (ZMod 3) ((HcMod3 fU jU 0).obj S.X₃) : ℤ) -
        (Module.finrank (ZMod 3) ((HcMod3 fU jU 1).obj S.X₃) : ℤ) +
        (Module.finrank (ZMod 3) ((HcMod3 fU jU 2).obj S.X₃) : ℤ))) := by
  let RF : DerivedCategory.Plus (EtaleModules.{0, 0} (ZMod 3) U) ⥤
      DerivedCategory (ModuleCat.{1} (ZMod 3)) :=
    compactlySupportedCohomology.{0, 0} K fU jU (ZMod 3) ⋙ DerivedCategory.Plus.ι
  obtain ⟨δ, hT⟩ := exists_distTriang_HcMod3_of_shortExact fU jU S hS
  set T := RF.mapTriangle.obj
    (Triangle.mk ((DerivedCategory.Plus.singleFunctor _ 0).map S.f)
      ((DerivedCategory.Plus.singleFunctor _ 0).map S.g) δ)
  let H (i : ℤ) := DerivedCategory.homologyFunctor (ModuleCat.{1} (ZMod 3)) i
  -- Notice `(H i).obj (RF.obj (single 0 X))` is definitionally `(HcMod3 fU jU i).obj X`.
  have hzero₁ : ∀ i : ℤ, i < 0 ∨ 2 < i → IsZero ((H i).obj T.obj₁) := fun i hi =>
    isZero_HcMod3_of_not_mem fU jU hU S.X₁ hi
  have hzero₃ : ∀ i : ℤ, i < 0 ∨ 2 < i → IsZero ((H i).obj T.obj₃) := fun i hi =>
    isZero_HcMod3_of_not_mem fU jU hU S.X₃ hi
  -- Exactness of the 9-term sequence `0 → H⁰(T₁) → H⁰(T₂) → H⁰(T₃) → H¹(T₁) → H¹(T₂) → H¹(T₃) → H²(T₁) → H²(T₂) → H²(T₃) → 0`
  have h_ex_mid : ∀ i : ℤ,
      LinearMap.range ((H i).map T.mor₁).hom = LinearMap.ker ((H i).map T.mor₂).hom := fun i =>
    (DerivedCategory.HomologySequence.exact₂ T hT i).moduleCat_range_eq_ker
  have h_ex_right : ∀ i : ℤ,
      LinearMap.range ((H i).map T.mor₂).hom =
        LinearMap.ker (DerivedCategory.HomologySequence.δ T i (i + 1) rfl).hom := fun i =>
    (DerivedCategory.HomologySequence.exact₃ T hT i (i + 1) rfl).moduleCat_range_eq_ker
  have h_ex_left : ∀ i : ℤ,
      LinearMap.range (DerivedCategory.HomologySequence.δ T i (i + 1) rfl).hom =
        LinearMap.ker ((H (i + 1)).map T.mor₁).hom := fun i =>
    (DerivedCategory.HomologySequence.exact₁ T hT i (i + 1) rfl).moduleCat_range_eq_ker
  have hmono0 : Function.Injective ((H 0).map T.mor₁).hom := by
    have : Mono ((H 0).map T.mor₁) :=
      (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff T hT (-1) 0 (by omega)).mpr
        ((hzero₃ (-1) (Or.inl (by omega))).eq_of_src _ _)
    exact (ModuleCat.mono_iff_injective _).mp this
  have hepi2 : Function.Surjective ((H 2).map T.mor₂).hom := by
    have : Epi ((H 2).map T.mor₂) :=
      (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff T hT 2 3 rfl).mpr
        ((hzero₁ 3 (Or.inr (by omega))).eq_of_tgt _ _)
    exact (ModuleCat.epi_iff_surjective _).mp this
  -- Finiteness of `H^0(T₂), H^1(T₂), H^2(T₂)`
  have : Module.Finite (ZMod 3) ((H 0).obj T.obj₁) :=
    inferInstanceAs (Module.Finite (ZMod 3) ((HcMod3 fU jU 0).obj S.X₁))
  have : Module.Finite (ZMod 3) ((H 1).obj T.obj₁) :=
    inferInstanceAs (Module.Finite (ZMod 3) ((HcMod3 fU jU 1).obj S.X₁))
  have : Module.Finite (ZMod 3) ((H 2).obj T.obj₁) :=
    inferInstanceAs (Module.Finite (ZMod 3) ((HcMod3 fU jU 2).obj S.X₁))
  have : Module.Finite (ZMod 3) ((H 0).obj T.obj₃) :=
    inferInstanceAs (Module.Finite (ZMod 3) ((HcMod3 fU jU 0).obj S.X₃))
  have : Module.Finite (ZMod 3) ((H 1).obj T.obj₃) :=
    inferInstanceAs (Module.Finite (ZMod 3) ((HcMod3 fU jU 1).obj S.X₃))
  have : Module.Finite (ZMod 3) ((H 2).obj T.obj₃) :=
    inferInstanceAs (Module.Finite (ZMod 3) ((HcMod3 fU jU 2).obj S.X₃))
  have hfin₂_0 : Module.Finite (ZMod 3) ((H 0).obj T.obj₂) :=
    module_finite_of_exact ((H 0).map T.mor₁).hom ((H 0).map T.mor₂).hom (h_ex_mid 0)
  have hfin₂_1 : Module.Finite (ZMod 3) ((H 1).obj T.obj₂) :=
    module_finite_of_exact ((H 1).map T.mor₁).hom ((H 1).map T.mor₂).hom (h_ex_mid 1)
  have hfin₂_2 : Module.Finite (ZMod 3) ((H 2).obj T.obj₂) :=
    module_finite_of_exact ((H 2).map T.mor₁).hom ((H 2).map T.mor₂).hom (h_ex_mid 2)
  -- Rank-nullity on the 9-term exact sequence
  have hr_f0 : Module.finrank (ZMod 3) (LinearMap.range ((H 0).map T.mor₁).hom) =
      Module.finrank (ZMod 3) ((H 0).obj T.obj₁) := LinearMap.finrank_range_of_inj hmono0
  have hr_g2 : Module.finrank (ZMod 3) (LinearMap.range ((H 2).map T.mor₂).hom) =
      Module.finrank (ZMod 3) ((H 2).obj T.obj₃) := by
    rw [LinearMap.range_eq_top.mpr hepi2, finrank_top]
  have hB0 := finrank_eq_finrank_range_add_finrank_range ((H 0).map T.mor₁).hom ((H 0).map T.mor₂).hom (h_ex_mid 0)
  have hB1 := finrank_eq_finrank_range_add_finrank_range ((H 1).map T.mor₁).hom ((H 1).map T.mor₂).hom (h_ex_mid 1)
  have hB2 := finrank_eq_finrank_range_add_finrank_range ((H 2).map T.mor₁).hom ((H 2).map T.mor₂).hom (h_ex_mid 2)
  have hC0 := finrank_eq_finrank_range_add_finrank_range ((H 0).map T.mor₂).hom
    (DerivedCategory.HomologySequence.δ T 0 1 rfl).hom (h_ex_right 0)
  have hA1 := finrank_eq_finrank_range_add_finrank_range
    (DerivedCategory.HomologySequence.δ T 0 1 rfl).hom ((H 1).map T.mor₁).hom (h_ex_left 0)
  have hC1 := finrank_eq_finrank_range_add_finrank_range ((H 1).map T.mor₂).hom
    (DerivedCategory.HomologySequence.δ T 1 2 rfl).hom (h_ex_right 1)
  have hA2 := finrank_eq_finrank_range_add_finrank_range
    (DerivedCategory.HomologySequence.δ T 1 2 rfl).hom ((H 2).map T.mor₁).hom (h_ex_left 1)
  refine ⟨hfin₂_0, hfin₂_1, hfin₂_2, ?_⟩
  change (Module.finrank (ZMod 3) ((H 0).obj T.obj₂) : ℤ) -
      (Module.finrank (ZMod 3) ((H 1).obj T.obj₂) : ℤ) +
      (Module.finrank (ZMod 3) ((H 2).obj T.obj₂) : ℤ) =
    ((Module.finrank (ZMod 3) ((H 0).obj T.obj₁) : ℤ) -
      (Module.finrank (ZMod 3) ((H 1).obj T.obj₁) : ℤ) +
      (Module.finrank (ZMod 3) ((H 2).obj T.obj₁) : ℤ)) +
    ((Module.finrank (ZMod 3) ((H 0).obj T.obj₃) : ℤ) -
      (Module.finrank (ZMod 3) ((H 1).obj T.obj₃) : ℤ) +
      (Module.finrank (ZMod 3) ((H 2).obj T.obj₃) : ℤ))
  dsimp only [H] at hr_f0 hr_g2 hB0 hB1 hB2 hC0 hA1 hC1 hA2 ⊢
  omega

/-- Right exactness of `H_c^2(U, -)` on a curve over a separably closed field:
an epimorphism of sheaves induces a surjection on `H_c^2`. -/
lemma surjective_HcMod3_two_map_of_epi {K : Type} [Field K] [IsSepClosed K] {U : Scheme.{0}}
    (fU : U ⟶ Spec (.of K)) [LocallyOfFiniteType fU] [QuasiCompact fU] [IsSeparated fU]
    (jU : CompactificationOf (Over.mk fU))
    (hU : topologicalKrullDim U ≤ ((1 : ℕ) : WithBot ℕ∞))
    {ℱ 𝒢 : EtaleModules.{0, 0} (ZMod 3) U} (b : ℱ ⟶ 𝒢) [Epi b] :
    Function.Surjective ((HcMod3 fU jU 2).map b).hom := by
  let S : ShortComplex (EtaleModules.{0, 0} (ZMod 3) U) :=
    ShortComplex.mk (kernel.ι b) b (kernel.condition b)
  have hS : S.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel b) inferInstance inferInstance
  let RF : DerivedCategory.Plus (EtaleModules.{0, 0} (ZMod 3) U) ⥤
      DerivedCategory (ModuleCat.{1} (ZMod 3)) :=
    compactlySupportedCohomology.{0, 0} K fU jU (ZMod 3) ⋙ DerivedCategory.Plus.ι
  obtain ⟨δ, hT⟩ := exists_distTriang_HcMod3_of_shortExact fU jU S hS
  set T := RF.mapTriangle.obj
    (Triangle.mk ((DerivedCategory.Plus.singleFunctor _ 0).map S.f)
      ((DerivedCategory.Plus.singleFunctor _ 0).map S.g) δ)
  have hz : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{1} (ZMod 3)) 3).obj T.obj₁) :=
    isZero_HcMod3_of_not_mem fU jU hU (kernel b) (Or.inr (by norm_num))
  have hepiT : Epi ((DerivedCategory.homologyFunctor (ModuleCat.{1} (ZMod 3)) 2).map T.mor₂) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff T hT 2 3 rfl).mpr (hz.eq_of_tgt _ _)
  exact (ModuleCat.epi_iff_surjective _).mp hepiT

/-- For a finite scheme `fW : W ⟶ Spec K` over a separably closed field `K`,
`H_c^i(W, 𝒩) = 0` for `i ≠ 0`, and `H_c^0(W, 𝒩) ≅ Γ(W, 𝒩)`. -/
lemma isZero_HcMod3_of_isFinite_ne_zero {K : Type} [Field K] [IsSepClosed K] {W : Scheme.{0}}
    (fW : W ⟶ Spec (.of K)) [IsFinite fW]
    (𝒩 : EtaleModules.{0, 0} (ZMod 3) W) {i : ℤ} (hi : i ≠ 0) :
    IsZero ((HcMod3 fW (CompactificationOf.ofProper fW) i).obj 𝒩) := by
  have : PreservesFiniteLimits (etaleModuleDirectImage.{0, 0} (ZMod 3) fW) := inferInstance
  have : PreservesFiniteColimits (etaleModuleDirectImage.{0, 0} (ZMod 3) fW) :=
    ((exactFunctor_iff _).1 (etaleModuleDirectImage_exact_of_isIntegralHom (ZMod 3) fW)).2
  let e₁ := (etaleModuleExtensionByZeroIdIso (ZMod 3) W).app 𝒩
  let e₂ := (etaleModuleExtensionByZero.{0, 0} (ZMod 3)
    (CompactificationOf.ofProper fW).immersion).rightDerivedFunctorPlusObjSingleIso 𝒩
  let e₃ := (etaleModuleDirectImage.{0, 0} (ZMod 3) fW).rightDerivedFunctorPlusObjSingleIso
    ((etaleModuleExtensionByZero.{0, 0} (ZMod 3) (CompactificationOf.ofProper fW).immersion).obj 𝒩)
  let e₄ := (etaleModuleGlobalSections.{0, 0} (ZMod 3) (Spec (.of K))).rightDerivedFunctorPlusObjSingleIso
    ((etaleModuleDirectImage.{0, 0} (ZMod 3) fW).obj
      ((etaleModuleExtensionByZero.{0, 0} (ZMod 3) (CompactificationOf.ofProper fW).immersion).obj 𝒩))
  let eAll : (compactlySupportedCohomology.{0, 0} K fW (CompactificationOf.ofProper fW) (ZMod 3)).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj 𝒩) ≅
      (DerivedCategory.Plus.singleFunctor (ModuleCat.{1} (ZMod 3)) 0).obj
        ((etaleModuleGlobalSections.{0, 0} (ZMod 3) (Spec (.of K))).obj
          ((etaleModuleDirectImage.{0, 0} (ZMod 3) fW).obj 𝒩)) :=
    (etaleModuleDerivedGlobalSections.{0, 0} (ZMod 3) (Spec (.of K))).mapIso
      ((etaleModuleDerivedDirectImage.{0, 0} (ZMod 3) fW).mapIso e₂ ≪≫ e₃) ≪≫ e₄ ≪≫
      (DerivedCategory.Plus.singleFunctor _ 0).mapIso
        ((etaleModuleGlobalSections.{0, 0} (ZMod 3) (Spec (.of K))).mapIso
          ((etaleModuleDirectImage.{0, 0} (ZMod 3) fW).mapIso e₁))
  have hz : IsZero ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} (ZMod 3)) i).obj
      ((DerivedCategory.Plus.singleFunctor (ModuleCat.{1} (ZMod 3)) 0).obj
        ((etaleModuleGlobalSections.{0, 0} (ZMod 3) (Spec (.of K))).obj
          ((etaleModuleDirectImage.{0, 0} (ZMod 3) fW).obj 𝒩)))) := by
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · exact DerivedCategory.Plus.isZero_homology_of_isGE _ 0 i hlt
    · exact DerivedCategory.Plus.isZero_homology_of_isLE _ 0 i hgt
  exact hz.of_iso ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} (ZMod 3)) i).mapIso eAll)

/-- For a finite scheme `fW : W ⟶ Spec K` over a separably closed field `K`,
`H_c^0(W, 𝒩) ≅ Γ(W, 𝒩)` naturally in `𝒩`. -/
def HcMod3_zero_iso_globalSections_of_isFinite {K : Type} [Field K] [IsSepClosed K] {W : Scheme.{0}}
    (fW : W ⟶ Spec (.of K)) [IsFinite fW] (𝒩 : EtaleModules.{0, 0} (ZMod 3) W) :
    (HcMod3 fW (CompactificationOf.ofProper fW) 0).obj 𝒩 ≅
      (etaleModuleGlobalSections.{0, 0} (ZMod 3) W).obj 𝒩 := by
  haveI : PreservesFiniteLimits (etaleModuleDirectImage.{0, 0} (ZMod 3) fW) := inferInstance
  haveI : PreservesFiniteColimits (etaleModuleDirectImage.{0, 0} (ZMod 3) fW) :=
    ((exactFunctor_iff _).1 (etaleModuleDirectImage_exact_of_isIntegralHom (ZMod 3) fW)).2
  let e₁ := (etaleModuleExtensionByZeroIdIso (ZMod 3) W).app 𝒩
  let e₂ := (etaleModuleExtensionByZero.{0, 0} (ZMod 3)
    (CompactificationOf.ofProper fW).immersion).rightDerivedFunctorPlusObjSingleIso 𝒩
  let e₃ := (etaleModuleDirectImage.{0, 0} (ZMod 3) fW).rightDerivedFunctorPlusObjSingleIso
    ((etaleModuleExtensionByZero.{0, 0} (ZMod 3) (CompactificationOf.ofProper fW).immersion).obj 𝒩)
  let e₄ := (etaleModuleGlobalSections.{0, 0} (ZMod 3) (Spec (.of K))).rightDerivedFunctorPlusObjSingleIso
    ((etaleModuleDirectImage.{0, 0} (ZMod 3) fW).obj
      ((etaleModuleExtensionByZero.{0, 0} (ZMod 3) (CompactificationOf.ofProper fW).immersion).obj 𝒩))
  let eAll := (etaleModuleDerivedGlobalSections.{0, 0} (ZMod 3) (Spec (.of K))).mapIso
      ((etaleModuleDerivedDirectImage.{0, 0} (ZMod 3) fW).mapIso e₂ ≪≫ e₃) ≪≫ e₄ ≪≫
      (DerivedCategory.Plus.singleFunctor _ 0).mapIso
        ((etaleModuleGlobalSections.{0, 0} (ZMod 3) (Spec (.of K))).mapIso
          ((etaleModuleDirectImage.{0, 0} (ZMod 3) fW).mapIso e₁))
  exact (DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} (ZMod 3)) 0).mapIso eAll ≪≫
    (DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso 0).app _ ≪≫
    (etaleModuleGlobalSectionsDirectImageIso fW (ZMod 3)).app 𝒩

/-- For a finite étale `fW : W ⟶ Spec K` over a separably closed field `K`,
`H_c^0(W, 𝒩) ≃ₗ[ZMod 3] ((y : EtaleSections fW) → 𝒩(y))`. -/
def HcMod3_zero_linearEquiv_etaleSections {K : Type} [Field K] [IsSepClosed K] {W : Scheme.{0}}
    (fW : W ⟶ Spec (.of K)) [IsFinite fW] [Etale fW]
    (𝒩 : EtaleModules.{0, 0} (ZMod 3) W) :
    (HcMod3 fW (CompactificationOf.ofProper fW) 0).obj 𝒩 ≃ₗ[ZMod 3]
      ((y : EtaleSections fW) → 𝒩.obj.obj (op (etaleSectionObj fW y))) :=
  (HcMod3_zero_iso_globalSections_of_isFinite fW 𝒩 ≪≫
    (Sheaf.ΓNatIsoSheafSections _ _ (isTerminalEtaleMkId W)).app 𝒩).toLinearEquiv.trans
    (etaleSectionsLinearEquiv (ZMod 3) fW 𝒩)

/-- On a connected open curve `U` whose compactification `jU` does not have closed image,
`H_c^0(U, ℱ) = 0` for any locally constant sheaf `ℱ`. -/
lemma isZero_HcMod3_zero_of_isLocallyConstant {K : Type} [Field K] [IsSepClosed K] {U : Scheme.{0}}
    (fU : U ⟶ Spec (.of K)) [LocallyOfFiniteType fU] [QuasiCompact fU] [IsSeparated fU]
    (jU : CompactificationOf (Over.mk fU)) [ConnectedSpace U]
    (hjU : ¬ IsClosed (Set.range jU.immersion))
    (Q : ModuleCat.{1} (ZMod 3) → Prop) (ℱ : EtaleModules.{0, 0} (ZMod 3) U)
    (hℱ : Stacks.ConstantSheaf.IsLocallyConstantWith (ZMod 3) U.smallEtaleTopology Q ℱ) :
    IsZero ((HcMod3 fU jU 0).obj ℱ) := by
  have hz := isZero_homology_zero_derivedLowerShriek_of_isLocallyConstantWith
    (ZMod 3) Q K fU jU hjU ℱ hℱ
  let Γ := etaleModuleGlobalSections.{0, 0} (ZMod 3) (Spec (.of K))
  have e : (HcMod3 fU jU 0).obj ℱ ≅
      Γ.obj ((DerivedCategory.Plus.homologyFunctor _ 0).obj
        ((derivedLowerShriek.{0, 0} fU jU (ZMod 3)).obj
          ((DerivedCategory.Plus.singleFunctor _ 0).obj ℱ))) :=
    (Stacks.DerivedFunctor.exactRightDerivedPlusHomologyIso Γ 0).app _
  exact (Γ.map_isZero hz).of_iso e

/-- Naturality of the connecting homomorphism `δ` of a short exact sequence of cochain complexes
of modules with respect to an endomorphism `φ : S ⟶ S`. -/
lemma shortExact_cochain_δ_naturality {R : Type} [Ring R]
    {S : ShortComplex (CochainComplex (ModuleCat.{1} R) ℤ)} (hS : S.ShortExact)
    (φ : S ⟶ S) (i j : ℤ) (hij : (ComplexShape.up ℤ).Rel i j) :
    HomologicalComplex.homologyMap φ.τ₃ i ≫ hS.δ i j hij =
      hS.δ i j hij ≫ HomologicalComplex.homologyMap φ.τ₁ j := by
  have : Mono (S.f.f j) := (ShortComplex.ShortExact.map_of_exact hS
    (HomologicalComplex.eval _ _ j)).mono_f
  have : Epi (S.g.f i) := (ShortComplex.ShortExact.map_of_exact hS
    (HomologicalComplex.eval _ _ i)).epi_g
  ext z₃
  obtain ⟨c₃, rfl⟩ := (ModuleCat.epi_iff_surjective (S.X₃.homologyπ i)).mp inferInstance z₃
  let x₃ : S.X₃.X i := S.X₃.iCycles i c₃
  have hx₃ : S.X₃.d i j x₃ = 0 := by
    have := ConcreteCategory.congr_hom (S.X₃.iCycles_d i j) c₃
    simpa only [x₃, ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply] using this
  obtain ⟨x₂, hx₂⟩ := (ModuleCat.epi_iff_surjective (S.g.f i)).mp inferInstance x₃
  have hgx₂ : S.g.f j (S.X₂.d i j x₂) = 0 := by
    have hcomm := ConcreteCategory.congr_hom (S.g.comm i j) x₂
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hcomm
    rw [← hcomm, hx₂, hx₃]
  have hex_j := (ShortComplex.moduleCat_exact_iff_range_eq_ker
    (S.map (HomologicalComplex.eval _ _ j))).mp
    (ShortComplex.ShortExact.map_of_exact hS (HomologicalComplex.eval _ _ j)).exact
  obtain ⟨x₁, hx₁⟩ : ∃ x₁ : S.X₁.X j, S.f.f j x₁ = S.X₂.d i j x₂ := by
    have hmem : S.X₂.d i j x₂ ∈ LinearMap.range (S.f.f j).hom :=
      hex_j.symm ▸ LinearMap.mem_ker.mpr hgx₂
    exact hmem
  -- Express `δ` on `[x₃]` and on `[φ.τ₃ x₃]` using `hS.δ_eq` with `A = ModuleCat.of R (ULift.{1} R)`.
  let A : ModuleCat.{1} R := ModuleCat.of R (ULift.{1} R)
  let mkHom : ∀ {M : ModuleCat.{1} R}, M → (A ⟶ M) := fun m =>
    ModuleCat.ofHom ((LinearMap.toSpanSingleton R _ m).comp (ULift.moduleEquiv (R := R)).toLinearMap)
  have hmk : ∀ {M N : ModuleCat.{1} R} (m : M) (u : M ⟶ N),
      mkHom m ≫ u = mkHom (u m) := fun m u => by
    ext r
    simp [mkHom]
  have hx₁d : S.X₁.d j (j + 1) x₁ = 0 := by
    have h1 : S.f.f (j + 1) (S.X₁.d j (j + 1) x₁) = 0 := by
      have hc := ConcreteCategory.congr_hom (S.f.comm j (j + 1)) x₁
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hc
      rw [← hc, hx₁]
      have hd := ConcreteCategory.congr_hom (S.X₂.d_comp_d i j (j + 1)) x₂
      simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
        LinearMap.zero_apply] using hd
    have hinj : Function.Injective (S.f.f (j + 1)).hom :=
      (ModuleCat.mono_iff_injective _).mp
        (ShortComplex.ShortExact.map_of_exact hS (HomologicalComplex.eval _ _ (j + 1))).mono_f
    exact hinj (h1.trans (map_zero _).symm)
  have hmk_x₁ : mkHom x₁ ≫ S.X₁.d j (j + 1) = 0 := by rw [hmk, hx₁d]; ext r; simp [mkHom]
  have hmk_x₃ : mkHom x₃ ≫ S.X₃.d i j = 0 := by rw [hmk, hx₃]; ext r; simp [mkHom]
  let u1 : A := ULift.up (1 : R)
  have hnext_j : (ComplexShape.up ℤ).next j = j + 1 := (ComplexShape.up ℤ).next_eq' rfl
  let c₁ : S.X₁.cycles j := (S.X₁.liftCycles (mkHom x₁) (j + 1) hnext_j hmk_x₁) u1
  have hδ₁ : (hS.δ i j hij) (S.X₃.homologyπ i c₃) = S.X₁.homologyπ j c₁ := by
    have heq := hS.δ_eq i j hij (mkHom x₃) hmk_x₃
      (mkHom x₂) (by rw [hmk, hx₂]) (mkHom x₁) (by rw [hmk, hmk, hx₁]) (j + 1) hnext_j
    have h1 := ConcreteCategory.congr_hom heq u1
    have hlift : (S.X₃.liftCycles (mkHom x₃) j ((ComplexShape.up ℤ).next_eq' hij) hmk_x₃) u1 = c₃ := by
      apply (ModuleCat.mono_iff_injective (S.X₃.iCycles i)).mp inferInstance
      have hi := ConcreteCategory.congr_hom
        (S.X₃.liftCycles_i (mkHom x₃) j ((ComplexShape.up ℤ).next_eq' hij) hmk_x₃) u1
      change S.X₃.iCycles i ((S.X₃.liftCycles _ _ _ _) u1) = (mkHom x₃) u1 at hi
      rw [hi]
      change (1 : R) • x₃ = x₃
      exact one_smul R x₃
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, hlift, c₁] using h1
  -- Same calculation for `(φ.τ₃ x₃, φ.τ₂ x₂, φ.τ₁ x₁)`.
  have hx₃' : S.X₃.d i j (φ.τ₃.f i x₃) = 0 := by
    have hc := ConcreteCategory.congr_hom (φ.τ₃.comm i j) x₃
    change S.X₃.d i j (φ.τ₃.f i x₃) = φ.τ₃.f j (S.X₃.d i j x₃) at hc
    rw [hc, hx₃, map_zero]
  have hx₂' : S.g.f i (φ.τ₂.f i x₂) = φ.τ₃.f i x₃ := by
    have hc := ConcreteCategory.congr_hom (congrArg (fun m => m.f i) φ.comm₂₃) x₂
    change S.g.f i (φ.τ₂.f i x₂) = φ.τ₃.f i (S.g.f i x₂) at hc
    rw [hc, hx₂]
  have hx₁' : S.f.f j (φ.τ₁.f j x₁) = S.X₂.d i j (φ.τ₂.f i x₂) := by
    have hc1 := ConcreteCategory.congr_hom (congrArg (fun m => m.f j) φ.comm₁₂) x₁
    have hc2 := ConcreteCategory.congr_hom (φ.τ₂.comm i j) x₂
    change S.f.f j (φ.τ₁.f j x₁) = φ.τ₂.f j (S.f.f j x₁) at hc1
    change S.X₂.d i j (φ.τ₂.f i x₂) = φ.τ₂.f j (S.X₂.d i j x₂) at hc2
    rw [hc1, hx₁, ← hc2]
  have hmk_x₃' : mkHom (φ.τ₃.f i x₃) ≫ S.X₃.d i j = 0 := by rw [hmk, hx₃']; ext r; simp [mkHom]
  have heq' := hS.δ_eq i j hij (mkHom (φ.τ₃.f i x₃)) hmk_x₃'
    (mkHom (φ.τ₂.f i x₂)) (by rw [hmk, hx₂']) (mkHom (φ.τ₁.f j x₁))
    (by rw [hmk, hmk, hx₁']) (j + 1) hnext_j
  have h2 := ConcreteCategory.congr_hom heq' u1
  have hlift3 : (S.X₃.liftCycles (mkHom (φ.τ₃.f i x₃)) j ((ComplexShape.up ℤ).next_eq' hij) hmk_x₃') u1 =
      HomologicalComplex.cyclesMap φ.τ₃ i c₃ := by
    apply (ModuleCat.mono_iff_injective (S.X₃.iCycles i)).mp inferInstance
    have hi := ConcreteCategory.congr_hom
      (S.X₃.liftCycles_i (mkHom (φ.τ₃.f i x₃)) j ((ComplexShape.up ℤ).next_eq' hij) hmk_x₃') u1
    have hci := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i φ.τ₃ i) c₃
    change S.X₃.iCycles i ((S.X₃.liftCycles _ _ _ _) u1) = (mkHom (φ.τ₃.f i x₃)) u1 at hi
    change S.X₃.iCycles i (HomologicalComplex.cyclesMap φ.τ₃ i c₃) = φ.τ₃.f i x₃ at hci
    rw [hi, hci]
    change (1 : R) • (φ.τ₃.f i x₃) = φ.τ₃.f i x₃
    exact one_smul R _
  have hmk_x₁' : mkHom (φ.τ₁.f j x₁) ≫ S.X₁.d j (j + 1) = 0 := by
    rw [hmk]
    have hc := ConcreteCategory.congr_hom (φ.τ₁.comm j (j + 1)) x₁
    change S.X₁.d j (j + 1) (φ.τ₁.f j x₁) = φ.τ₁.f (j + 1) (S.X₁.d j (j + 1) x₁) at hc
    rw [hc, hx₁d, map_zero]
    ext r; simp [mkHom]
  have hlift1 : (S.X₁.liftCycles (mkHom (φ.τ₁.f j x₁)) (j + 1) hnext_j hmk_x₁') u1 =
      HomologicalComplex.cyclesMap φ.τ₁ j c₁ := by
    apply (ModuleCat.mono_iff_injective (S.X₁.iCycles j)).mp inferInstance
    have hi := ConcreteCategory.congr_hom
      (S.X₁.liftCycles_i (mkHom (φ.τ₁.f j x₁)) (j + 1) hnext_j hmk_x₁') u1
    have hi0 := ConcreteCategory.congr_hom
      (S.X₁.liftCycles_i (mkHom x₁) (j + 1) hnext_j hmk_x₁) u1
    have hci := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i φ.τ₁ j) c₁
    change S.X₁.iCycles j ((S.X₁.liftCycles _ _ _ _) u1) = (mkHom (φ.τ₁.f j x₁)) u1 at hi
    change S.X₁.iCycles j c₁ = (mkHom x₁) u1 at hi0
    change S.X₁.iCycles j (HomologicalComplex.cyclesMap φ.τ₁ j c₁) = φ.τ₁.f j (S.X₁.iCycles j c₁) at hci
    rw [hi, hci, hi0]
    change (1 : R) • (φ.τ₁.f j x₁) = φ.τ₁.f j ((1 : R) • x₁)
    rw [one_smul, one_smul]
  have hπ3 := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality φ.τ₃ i) c₃
  have hπ1 := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality φ.τ₁ j) c₁
  change (hS.δ i j hij) (S.X₃.homologyπ i ((S.X₃.liftCycles _ _ _ _) u1)) =
    S.X₁.homologyπ j ((S.X₁.liftCycles _ _ _ _) u1) at h2
  change HomologicalComplex.homologyMap φ.τ₃ i (S.X₃.homologyπ i c₃) =
    S.X₃.homologyπ i (HomologicalComplex.cyclesMap φ.τ₃ i c₃) at hπ3
  change HomologicalComplex.homologyMap φ.τ₁ j (S.X₁.homologyπ j c₁) =
    S.X₁.homologyπ j (HomologicalComplex.cyclesMap φ.τ₁ j c₁) at hπ1
  change (hS.δ i j hij) (HomologicalComplex.homologyMap φ.τ₃ i (S.X₃.homologyπ i c₃)) =
    HomologicalComplex.homologyMap φ.τ₁ j ((hS.δ i j hij) (S.X₃.homologyπ i c₃))
  rw [hδ₁, hπ3, ← hlift3, h2, hlift1, ← hπ1]

end Mod3CurveCohomology

/-! ### §1.3. Equivariant Open-Closed `ZMod 3`-Cohomology on Smooth Proper Curves -/

section CurveSelfMapH1H2

attribute [local instance]
  isGrothendieckAbelian_sheaf_smallEtale_objectUniverse
  Sheaf.monoidalCategory etaleModuleInverseImageSheafPullbackMonoidal
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits

/-- Standalone equivariant Kummer identification of `H²(C, ZMod 3) ≃+ ZMod 3` (trivial `Ψ`-action)
and `H¹(C, ZMod 3) ≃+ Pic(C)[3]` (`Ψ^*`-action) for a smooth proper curve `gC : C ⟶ Spec K`
over an algebraically closed field `K` of characteristic `2`. -/
private lemma selfMapCohomologyCurveH2H1
    {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    {C : Scheme.{0}} (gC : C ⟶ Spec (.of K))
    [IsCurve K gC] [Smooth gC] [IsProper gC]
    (Ψ : C ≅ C) (hΨ : Ψ.hom ≫ gC = gC) :
    let ΛK := Stacks.Cohomology.GlobalSections.constantModuleSheaf (ZMod 3)
      (Spec (.of K)).smallEtaleTopology
    let C₀ := (Stacks.DerivedIndexing.singlePlusFunctor _ 0).obj ΛK
    (∃ e2 : (DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} (ZMod 3)) 2).obj
        (selfMapCohomology.{0, 0} (ZMod 3) gC C₀) ≃+ ZMod 3,
      ∀ x, e2 (((DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} (ZMod 3)) 2).map
        (selfMapCohomologyEndo.{0, 0} (ZMod 3) gC Ψ.hom hΨ C₀)).hom x) = e2 x) ∧
    (∃ e1 : (DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} (ZMod 3)) 1).obj
        (selfMapCohomology.{0, 0} (ZMod 3) gC C₀) ≃+ Submodule.torsionBy ℤ (Stacks.Picard.ofScheme C) 3,
      ∀ x, e1 (((DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} (ZMod 3)) 1).map
        (selfMapCohomologyEndo.{0, 0} (ZMod 3) gC Ψ.hom hΨ C₀)).hom x) =
        Stacks.Picard.torsionByRestrict (A := Stacks.Picard.ofScheme C)
          (Stacks.Picard.schemePullbackClassHom Ψ.hom) 3 (e1 x)) := by
  intro ΛK C₀
  have h3_ne : (3 : K) ≠ 0 := by
    have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
    have : (3 : K) = (2 : K) + 1 := by norm_num
    rw [this, h2, zero_add]; exact one_ne_zero
  have h3_unit : IsUnit (3 : K) := isUnit_iff_ne_zero.mpr h3_ne
  have : NeZero (3 : K) := ⟨h3_ne⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K 3
  have : IsIntegral C := IsCurve.toIsVariety.toIsIntegral (k := K) (f := gC)
  have : (C.smallEtaleTopology.W (A := ModuleCat.{1} (ZMod 3))).IsMonoidal :=
    isMonoidal_W_etaleModules (ZMod 3) C
  have : PreservesFiniteColimits (etaleModuleDirectImage.{0, 0} (ZMod 3) Ψ.hom) :=
    ((exactFunctor_iff _).1 (etaleModuleDirectImage_exact_of_isIntegralHom (ZMod 3) Ψ.hom)).2
  have hdegΨ : ∀ L : Stacks.Picard.ofScheme C,
      Stacks.Picard.picardDegree gC (IsCurve.topologicalKrullDim_eq_one (f := gC)).le
        (Stacks.Picard.schemePullbackClassHom Ψ.hom L) =
      (1 : ℤ) * Stacks.Picard.picardDegree gC (IsCurve.topologicalKrullDim_eq_one (f := gC)).le L :=
    fun L => by rw [one_mul]; exact picardDegree_schemePullbackClass_iso gC Ψ L
  constructor
  · let eA := selfMapCohomologyRootsOfUnityAddEquiv gC hζ (by norm_num) 2
    let eB := Stacks.Kummer.smoothProperCurveTrace gC h3_unit
    refine ⟨eA.trans eB, fun x => ?_⟩
    have hact := selfMapCohomologyRootsOfUnityAddEquiv_selfMapCohomologyEndo gC Ψ.hom hΨ hζ (by norm_num) 2 x
    have htr := Stacks.Kummer.smoothProperCurveTrace_rootsOfUnityPullbackMap gC gC h3_unit h3_unit
      Ψ.hom 1 hdegΨ (eA x)
    rw [one_zsmul] at htr
    have hstep1 : eB (eA (((DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} (ZMod 3)) 2).map
        (selfMapCohomologyEndo.{0, 0} (ZMod 3) gC Ψ.hom hΨ C₀)).hom x)) =
        eB (rootsOfUnityPullbackMap.{0, 0, 1} Ψ.hom 3 2 (eA x)) :=
      congrArg eB hact
    exact hstep1.trans htr
  · have hC_unit : IsUnit ((3 : ℕ) : Γ(C, ⊤)) := Stacks.Kummer.isUnit_globalSections gC h3_unit
    have hC_surj := Stacks.Kummer.surjective_sheafH_map_powMap_zero.{1, 0, 0} C (n := 3)
      (Stacks.Kummer.exists_pow_eq_globalUnit.{0} C 3 gC (by norm_num))
    let eA := selfMapCohomologyRootsOfUnityAddEquiv gC hζ (by norm_num) 1
    let eB := Stacks.Kummer.h1RootsOfUnityAddEquivPicardTorsion.{1, 0, 0} C 3 (by norm_num) hC_unit hC_surj
    refine ⟨eA.trans eB, fun x => Subtype.ext ?_⟩
    have hact := selfMapCohomologyRootsOfUnityAddEquiv_selfMapCohomologyEndo gC Ψ.hom hΨ hζ (by norm_num) 1 x
    have hnat := Stacks.Kummer.h1RootsOfUnityAddEquivPicardTorsion_naturality.{1, 0, 0}
      Ψ.hom 3 (by norm_num) hC_unit hC_unit hC_surj hC_surj (eA x)
    have hstep1 : (eB (eA (((DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} (ZMod 3)) 1).map
        (selfMapCohomologyEndo.{0, 0} (ZMod 3) gC Ψ.hom hΨ C₀)).hom x))).1 =
        (eB (rootsOfUnityPullbackMap.{0, 0, 1} Ψ.hom 3 1 (eA x))).1 :=
      congrArg (fun y => (eB y).1) hact
    exact hstep1.trans hnat

end CurveSelfMapH1H2

section OpenClosedCurveEquivariant

attribute [local instance]
  Sheaf.monoidalCategory
  etaleModuleInverseImageSheafPullbackMonoidal
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits

/-- Any additive homomorphism between `ZMod 3`-modules is `ZMod 3`-linear. -/
def addMonoidHomToZMod3LinearMap {M N : Type*} [AddCommGroup M] [Module (ZMod 3) M]
    [AddCommGroup N] [Module (ZMod 3) N] (f : M →+ N) : M →ₗ[ZMod 3] N where
  toFun := f
  map_add' := f.map_add
  map_smul' c x := by
    change f (c • x) = c • f x
    rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_nsmul]

/-- Direct `ZMod 3`-module structure on the `3`-torsion of any abelian group. -/
@[instance_reducible]
def torsionByZMod3Module (P : Type*) [AddCommGroup P] :
    Module (ZMod 3) (Submodule.torsionBy ℤ P 3) :=
  { smul := fun c x => ⟨c.val • x.1, by
      rw [Submodule.mem_torsionBy_iff]
      rw [smul_comm, (Submodule.mem_torsionBy_iff _ _).mp x.2, smul_zero]⟩
    one_smul := fun x => Subtype.ext (by
      change (1 : ZMod 3).val • x.1 = x.1
      rw [ZMod.val_one, one_smul])
    mul_smul := fun a b x => Subtype.ext (by
      change (a * b).val • x.1 = a.val • (b.val • x.1)
      rw [← mul_smul, ZMod.val_mul]
      have h3 : (3 : ℕ) • x.1 = 0 := by
        have hx := (Submodule.mem_torsionBy_iff _ _).mp x.2
        exact_mod_cast hx
      have hdiv := Nat.div_add_mod (a.val * b.val) 3
      conv_rhs => rw [← hdiv, add_smul, mul_comm 3 _, mul_smul, h3, smul_zero, zero_add])
    smul_zero := fun a => Subtype.ext (smul_zero _)
    smul_add := fun a x y => Subtype.ext (smul_add _ _ _)
    add_smul := fun a b x => Subtype.ext (by
      change (a + b).val • x.1 = a.val • x.1 + b.val • x.1
      rw [← add_smul, ZMod.val_add]
      have h3 : (3 : ℕ) • x.1 = 0 := by
        have hx := (Submodule.mem_torsionBy_iff _ _).mp x.2
        exact_mod_cast hx
      have hdiv := Nat.div_add_mod (a.val + b.val) 3
      conv_rhs => rw [← hdiv, add_smul, mul_comm 3 _, mul_smul, h3, smul_zero, zero_add])
    zero_smul := fun x => Subtype.ext (by change (0 : ZMod 3).val • x.1 = 0; simp) }

/-- Any additive equivalence between `ZMod 3`-modules is a `ZMod 3`-linear equivalence. -/
def addEquivToZMod3LinearEquiv {M N : Type*} [AddCommGroup M] [Module (ZMod 3) M]
    [AddCommGroup N] [Module (ZMod 3) N] (e : M ≃+ N) : M ≃ₗ[ZMod 3] N :=
  { addMonoidHomToZMod3LinearMap e.toAddMonoidHom with
    invFun := e.symm
    left_inv := e.left_inv
    right_inv := e.right_inv }

/-- The constant-function linear map `ZMod 3 →ₗ[ZMod 3] (S → ZMod 3)`. -/
def constPointMapMod3 (S : Type*) : ZMod 3 →ₗ[ZMod 3] (S → ZMod 3) where
  toFun c _ := c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Bijection between `K`-sections of the reduced finite étale boundary `W = C \ V`
and the `Finset` `S` of closed points of `C` outside `V`, intertwining `ΨW` with `Ψ.hom`. -/
def etaleSectionsEquivBoundaryClosedPoints {K : Type} [Field K] [IsSepClosed K]
    {C V W : Scheme.{0}} (gC : C ⟶ Spec (.of K))
    (jV : V ⟶ C) (iW : W ⟶ C) [IsClosedImmersion iW]
    (hij : Set.range jV.base = (Set.range iW.base)ᶜ)
    [Etale (iW ≫ gC)]
    (hcl : ∀ z : C, z ∉ Set.range jV.base → IsClosed ({z} : Set C))
    (S : Finset (Stacks.Zeta.ClosedPoint C))
    (hS : ∀ y : Stacks.Zeta.ClosedPoint C, y ∈ S ↔ y.1 ∉ Set.range jV.base) :
    EtaleSections (iW ≫ gC) ≃ S := by
  refine Equiv.ofBijective
    (fun y =>
      have hy_not : (y.1 ≫ iW).base default ∉ Set.range jV.base := by
        rw [hij, Set.mem_compl_iff, not_not]
        exact ⟨y.1.base default, rfl⟩
      ⟨⟨(y.1 ≫ iW).base default, hcl _ hy_not⟩, (hS _).mpr hy_not⟩)
    ⟨?_, ?_⟩
  · intro y₁ y₂ heq
    apply Subtype.ext
    apply eq_of_etale_section_apply_eq (iW ≫ gC) y₁.1 y₂.1 y₁.2 y₂.2
    have hval : (y₁.1 ≫ iW).base default = (y₂.1 ≫ iW).base default :=
      congrArg (fun s : S => s.1.1) heq
    exact iW.isClosedEmbedding.injective hval
  · intro ⟨c, hc⟩
    have hmem : c.1 ∈ Set.range iW.base := by
      have h1 : c.1 ∉ Set.range jV.base := (hS c).mp hc
      rwa [hij, Set.mem_compl_iff, not_not] at h1
    obtain ⟨w, hw⟩ := hmem
    obtain ⟨l, hl, hlw⟩ := exists_fac_of_etale_of_isSepClosed (iW ≫ gC) (𝟙 _) w
      (Subsingleton.elim _ _)
    refine ⟨⟨l, hl⟩, Subtype.ext (Subtype.ext ?_)⟩
    change iW.base (l.base default) = c.1
    rw [hlw, hw]

/-- `etaleSectionsEquivBoundaryClosedPoints` intertwines post-composition with `ΨW` and
the action of `Ψ.hom` on `S`. -/
lemma etaleSectionsEquivBoundaryClosedPoints_map {K : Type} [Field K] [IsSepClosed K]
    {C V W : Scheme.{0}} (gC : C ⟶ Spec (.of K))
    (jV : V ⟶ C) (iW : W ⟶ C) [IsClosedImmersion iW]
    (hij : Set.range jV.base = (Set.range iW.base)ᶜ)
    [Etale (iW ≫ gC)]
    (hcl : ∀ z : C, z ∉ Set.range jV.base → IsClosed ({z} : Set C))
    (S : Finset (Stacks.Zeta.ClosedPoint C))
    (hS : ∀ y : Stacks.Zeta.ClosedPoint C, y ∈ S ↔ y.1 ∉ Set.range jV.base)
    (Ψ : C ⟶ C) (hΨ : Ψ ≫ gC = gC) (ΨW : W ⟶ W) (hΨW : ΨW ≫ iW = iW ≫ Ψ)
    (y : EtaleSections (iW ≫ gC)) :
    (etaleSectionsEquivBoundaryClosedPoints gC jV iW hij hcl S hS
      ⟨y.1 ≫ ΨW, by rw [Category.assoc, reassoc_of% hΨW, hΨ, y.2]⟩).1.1 =
      Ψ.base (etaleSectionsEquivBoundaryClosedPoints gC jV iW hij hcl S hS y).1.1 := by
  change (y.1 ≫ ΨW ≫ iW).base default = Ψ.base ((y.1 ≫ iW).base default)
  rw [hΨW]
  rfl

/-- Generalization of `selfMapPointRestriction_comp_selfMapPointTwist` to arbitrary `y₂ = y ≫ φ`
(not necessarily fixed!): pulling back along `fW` to `y₂` followed by the self-map twist to `y`
equals pulling back along `fW` to `y`. -/
lemma selfMapPointRestriction_comp_selfMapPointTwist_general
    (Λ : Type) [Ring Λ] {Ω : Type} [Field Ω] [IsSepClosed Ω] {W : Scheme.{0}}
    (f : W ⟶ Spec (.of Ω)) [Etale f] (φ : W ⟶ W) (w : φ ≫ f = f)
    {y y₂ : EtaleSections f} (hy : y₂.1 = y.1 ≫ φ) :
    selfMapPointRestriction.{0, 0} Λ f y₂ ≫
        selfMapPointTwist.{0, 0} Λ f φ (selfMapTwist.{0, 0} Λ f φ w) hy =
      selfMapPointRestriction.{0, 0} Λ f y := by
  ext C : 2
  set G := ((etaleModuleInverseImage.{0, 0} Λ f).obj C).obj
  set t := ((selfMapTwist.{0, 0} Λ f φ w).app C).hom
  set U := op (Scheme.Etale.mk (𝟙 (Spec (.of Ω))))
  have hstar : ((etaleModuleInverseImageAdj.{0, 0} Λ f).unit.app C).hom.app U ≫
      t.app (op (pullbackTop f)) ≫ G.map (pullbackTopSelfMap f φ w).op =
        ((etaleModuleInverseImageAdj.{0, 0} Λ f).unit.app C).hom.app U := by
    have h := congrArg (fun z => z ≫ (selfMapDirectImageComp.{0, 0} Λ f φ w).hom.app
      ((etaleModuleInverseImage.{0, 0} Λ f).obj C)) (unit_comp_map_selfMapTwist Λ f φ w C)
    simp only [Category.assoc, Iso.inv_hom_id_app] at h
    have h' := congrArg (fun z => z.hom.app U) h
    simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app] at h'
    rw [etaleModuleDirectImageComp_hom_app_hom_app] at h'
    exact (Category.assoc _ _ _).symm.trans h'
  have hn := t.naturality (toPullbackTop f (etaleSectionObj f y₂)).op
  have hc : G.map (pullbackTopSelfMap f φ w).op ≫ G.map (toPullbackTop f (etaleSectionObj f y)).op =
      G.map ((smallEtaleBaseChange φ).map (toPullbackTop f (etaleSectionObj f y₂))).op ≫
        G.map (selfMapSectionLift f φ hy).op := by
    have ht : toPullbackTop f (etaleSectionObj f y) ≫ pullbackTopSelfMap f φ w =
        selfMapSectionLift f φ hy ≫
          (smallEtaleBaseChange φ).map (toPullbackTop f (etaleSectionObj f y₂)) :=
      (isTerminalSelfMapPullbackTop f φ w).hom_ext _ _
    rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, ht]
  have pointChase2 : ∀ {X₀ X₁ X₂ X₂' X₃ X₄ : ModuleCat.{1} Λ} (a : X₀ ⟶ X₁)
      (b₂ : X₁ ⟶ X₂) (b₁ : X₁ ⟶ X₂') (c : X₂ ⟶ X₃) (d : X₃ ⟶ X₂') (t' : X₁ ⟶ X₄)
      (b' : X₄ ⟶ X₃) (s : X₄ ⟶ X₁)
      (_ : b₂ ≫ c = t' ≫ b') (_ : b' ≫ d = s ≫ b₁) (_ : a ≫ t' ≫ s = a),
      (a ≫ b₂) ≫ c ≫ d = a ≫ b₁ := by
    intro X₀ X₁ X₂ X₂' X₃ X₄ a b₂ b₁ c d t' b' s h1 h2 h3
    rw [Category.assoc, reassoc_of% h1, h2, ← Category.assoc t', ← Category.assoc,
      ← Category.assoc, Category.assoc a, h3]
  exact pointChase2 _ _ _ _ _ _ _ _ hn hc.symm hstar

/-- The open-curve compactly supported cohomology complex `RΓ(Spec K, R(gC)_*(jV_! jV^{-1} gC^{-1} (ZMod 3)))`
as a `DerivedCategory.Plus` object, and the twist endomorphism induced by an automorphism `Ψ` of `C`
restricting to `a` on `V`. -/
abbrev openCurveSelfMapCohomology {K : Type} [Field K] {C V : Scheme.{0}}
    (gC : C ⟶ Spec (.of K)) (jV : V ⟶ C) [IsOpenImmersion jV] :
    DerivedCategory.Plus (ModuleCat.{1} (ZMod 3)) :=
  (etaleModuleGlobalSections.{0, 0} (ZMod 3) (Spec (.of K))).rightDerivedFunctorPlus.obj
    ((etaleModuleDirectImage.{0, 0} (ZMod 3) gC).rightDerivedFunctorPlus.obj
      (DerivedCategory.Plus.Q.obj
        ((etaleModuleExtensionByZero.{0, 0} (ZMod 3) jV).mapCochainComplexPlus.obj
          ((etaleModuleRestriction.{0, 0} (ZMod 3) jV).mapCochainComplexPlus.obj
            ((etaleModuleInverseImage.{0, 0} (ZMod 3) gC).mapCochainComplexPlus.obj
              ((Stacks.DerivedIndexing.singlePlusFunctor _ 0).obj
                (Stacks.Cohomology.GlobalSections.constantModuleSheaf (ZMod 3)
                  (Spec (.of K)).smallEtaleTopology)))))))

/-- The twist `jV_! jV^{-1} gC^{-1} (ZMod 3) ⟶ Ψ_* (jV_! jV^{-1} gC^{-1} (ZMod 3))` on degree 0
associated to `Ψ : C ≅ C` over `Spec K` restricting to `a : V ≅ V`. -/
def openCurveSelfMapSheafTwist {K : Type} [Field K] {C V : Scheme.{0}}
    (gC : C ⟶ Spec (.of K)) (jV : V ⟶ C) [IsOpenImmersion jV]
    (a : V ≅ V) (Ψ : C ≅ C) (hΨ : Ψ.hom ≫ gC = gC)
    (sqΨ : IsPullback a.hom jV jV Ψ.hom) :
    (etaleModuleExtensionByZero.{0, 0} (ZMod 3) jV).obj
        ((etaleModuleRestriction.{0, 0} (ZMod 3) jV).obj
          ((etaleModuleInverseImage.{0, 0} (ZMod 3) gC).obj
            (Stacks.Cohomology.GlobalSections.constantModuleSheaf (ZMod 3)
              (Spec (.of K)).smallEtaleTopology))) ⟶
      (etaleModuleDirectImage.{0, 0} (ZMod 3) Ψ.hom).obj
        ((etaleModuleExtensionByZero.{0, 0} (ZMod 3) jV).obj
          ((etaleModuleRestriction.{0, 0} (ZMod 3) jV).obj
            ((etaleModuleInverseImage.{0, 0} (ZMod 3) gC).obj
              (Stacks.Cohomology.GlobalSections.constantModuleSheaf (ZMod 3)
                (Spec (.of K)).smallEtaleTopology)))) :=
  extensionByZeroTwist (ZMod 3) jV a.hom Ψ.hom sqΨ _
    ((selfMapTwist.{0, 0} (ZMod 3) gC Ψ.hom hΨ).app
      (Stacks.Cohomology.GlobalSections.constantModuleSheaf (ZMod 3)
        (Spec (.of K)).smallEtaleTopology))

/-- The twist morphism on the single complex `(jV_! jV^{-1} gC^{-1} (ZMod 3))[0]`,
defined degreewise via `extensionByZeroTwist` and `selfMapTwist`. -/
def openCurveSelfMapComplexTwist {K : Type} [Field K] {C V : Scheme.{0}}
    (gC : C ⟶ Spec (.of K)) (jV : V ⟶ C) [IsOpenImmersion jV]
    (a : V ≅ V) (Ψ : C ≅ C) (hΨ : Ψ.hom ≫ gC = gC)
    (sqΨ : IsPullback a.hom jV jV Ψ.hom) :
    ((etaleModuleExtensionByZero.{0, 0} (ZMod 3) jV).mapCochainComplexPlus.obj
        ((etaleModuleRestriction.{0, 0} (ZMod 3) jV).mapCochainComplexPlus.obj
          ((etaleModuleInverseImage.{0, 0} (ZMod 3) gC).mapCochainComplexPlus.obj
            ((Stacks.DerivedIndexing.singlePlusFunctor _ 0).obj
              (Stacks.Cohomology.GlobalSections.constantModuleSheaf (ZMod 3)
                (Spec (.of K)).smallEtaleTopology))))).obj ⟶
      ((etaleModuleDirectImage.{0, 0} (ZMod 3) Ψ.hom).mapHomologicalComplex _).obj
        (((etaleModuleExtensionByZero.{0, 0} (ZMod 3) jV).mapCochainComplexPlus.obj
          ((etaleModuleRestriction.{0, 0} (ZMod 3) jV).mapCochainComplexPlus.obj
            ((etaleModuleInverseImage.{0, 0} (ZMod 3) gC).mapCochainComplexPlus.obj
              ((Stacks.DerivedIndexing.singlePlusFunctor _ 0).obj
                (Stacks.Cohomology.GlobalSections.constantModuleSheaf (ZMod 3)
                  (Spec (.of K)).smallEtaleTopology))))).obj) where
  f n := extensionByZeroTwist (ZMod 3) jV a.hom Ψ.hom sqΨ
    ((etaleModuleInverseImage.{0, 0} (ZMod 3) gC).obj
      (((Stacks.DerivedIndexing.singlePlusFunctor _ 0).obj
        (Stacks.Cohomology.GlobalSections.constantModuleSheaf (ZMod 3)
          (Spec (.of K)).smallEtaleTopology)).obj.X n))
    ((selfMapTwist.{0, 0} (ZMod 3) gC Ψ.hom hΨ).app _)
  comm' i j _ := by
    let ΛK := Stacks.Cohomology.GlobalSections.constantModuleSheaf (ZMod 3)
      (Spec (.of K)).smallEtaleTopology
    have hd : (((Stacks.DerivedIndexing.singlePlusFunctor _ 0).obj ΛK).obj).d i j = 0 :=
      HomologicalComplex.single_obj_d (ComplexShape.up ℤ) 0 ΛK i j
    change _ ≫ (etaleModuleDirectImage.{0, 0} (ZMod 3) Ψ.hom).map
        ((etaleModuleExtensionByZero.{0, 0} (ZMod 3) jV).map
          ((etaleModuleRestriction.{0, 0} (ZMod 3) jV).map
            ((etaleModuleInverseImage.{0, 0} (ZMod 3) gC).map
              ((((Stacks.DerivedIndexing.singlePlusFunctor _ 0).obj ΛK).obj).d i j)))) =
      (etaleModuleExtensionByZero.{0, 0} (ZMod 3) jV).map
        ((etaleModuleRestriction.{0, 0} (ZMod 3) jV).map
          ((etaleModuleInverseImage.{0, 0} (ZMod 3) gC).map
            ((((Stacks.DerivedIndexing.singlePlusFunctor _ 0).obj ΛK).obj).d i j))) ≫ _
    rw [hd, Functor.map_zero, Functor.map_zero, Functor.map_zero, Functor.map_zero,
      comp_zero, zero_comp]

/-- Compatibility of `openCurveSelfMapComplexTwist` with the counit `jV_! jV^{-1} gC^{-1} Λ_K ⟶ gC^{-1} Λ_K`
and `selfMapTwist` on `gC^{-1} Λ_K`. -/
lemma openCurveSelfMapComplexTwist_comp_counit {K : Type} [Field K] {C V W : Scheme.{0}}
    (gC : C ⟶ Spec (.of K)) (iW : W ⟶ C) [IsClosedImmersion iW]
    (jV : V ⟶ C) [IsOpenImmersion jV] (hij : Set.range jV.base = (Set.range iW.base)ᶜ)
    (fW : W ⟶ Spec (.of K)) (hW : fW = iW ≫ gC)
    (a : V ≅ V) (Ψ : C ≅ C) (hΨ : Ψ.hom ≫ gC = gC)
    (sqΨ : IsPullback a.hom jV jV Ψ.hom) :
    let ΛK := Stacks.Cohomology.GlobalSections.constantModuleSheaf (ZMod 3)
      (Spec (.of K)).smallEtaleTopology
    let C₀ := (Stacks.DerivedIndexing.singlePlusFunctor _ 0).obj ΛK
    openCurveSelfMapComplexTwist gC jV a Ψ hΨ sqΨ ≫
      ((etaleModuleDirectImage.{0, 0} (ZMod 3) Ψ.hom).mapHomologicalComplex _).map
        (selfMapOpenClosedShortComplex (ZMod 3) gC iW jV hij fW hW C₀).f =
      (selfMapOpenClosedShortComplex (ZMod 3) gC iW jV hij fW hW C₀).f ≫
        (NatTrans.mapHomologicalComplex (selfMapTwist.{0, 0} (ZMod 3) gC Ψ.hom hΨ) _).app C₀.obj := by
  intro ΛK C₀
  ext n : 1
  exact extensionByZeroTwist_comp_counit (ZMod 3) jV a.hom Ψ.hom sqΨ
    ((etaleModuleInverseImage.{0, 0} (ZMod 3) gC).obj (C₀.obj.X n))
    ((selfMapTwist.{0, 0} (ZMod 3) gC Ψ.hom hΨ).app (C₀.obj.X n))

/-- The endomorphism of `openCurveSelfMapCohomology gC jV` induced by `Ψ : C ≅ C` restricting
to `a : V ≅ V`. -/
def openCurveSelfMapEndo {K : Type} [Field K] {C V : Scheme.{0}}
    (gC : C ⟶ Spec (.of K)) (jV : V ⟶ C) [IsOpenImmersion jV]
    (a : V ≅ V) (Ψ : C ≅ C) (hΨ : Ψ.hom ≫ gC = gC)
    (sqΨ : IsPullback a.hom jV jV Ψ.hom) :
    openCurveSelfMapCohomology gC jV ⟶ openCurveSelfMapCohomology gC jV :=
  Functor.derivedTwistEndo
    (etaleModuleDirectImage.{0, 0} (ZMod 3) Ψ.hom)
    (etaleModuleDirectImage.{0, 0} (ZMod 3) gC)
    (etaleModuleGlobalSections.{0, 0} (ZMod 3) (Spec (.of K)))
    (selfMapDirectImageComp.{0, 0} (ZMod 3) gC Ψ.hom hΨ)
    _
    (Functor.plusTwist (etaleModuleDirectImage.{0, 0} (ZMod 3) Ψ.hom)
      (((etaleModuleExtensionByZero.{0, 0} (ZMod 3) jV).mapCochainComplexPlus.obj
        ((etaleModuleRestriction.{0, 0} (ZMod 3) jV).mapCochainComplexPlus.obj
          ((etaleModuleInverseImage.{0, 0} (ZMod 3) gC).mapCochainComplexPlus.obj
            ((Stacks.DerivedIndexing.singlePlusFunctor _ 0).obj
              (Stacks.Cohomology.GlobalSections.constantModuleSheaf (ZMod 3)
                (Spec (.of K)).smallEtaleTopology))))).property)
      (openCurveSelfMapComplexTwist gC jV a Ψ hΨ sqΨ))

/-- Any sheaf isomorphic to a constant `ZMod 3`-sheaf satisfies `IsLocallyConstantWith` for `fun _ => True`. -/
lemma isLocallyConstantWith_of_iso_constantSheaf {V : Scheme.{0}}
    {M : ModuleCat.{1} (ZMod 3)} {ℱ : EtaleModules.{0, 0} (ZMod 3) V}
    (e : ℱ ≅ etaleModuleConstantSheaf (ZMod 3) M V) :
    Stacks.ConstantSheaf.IsLocallyConstantWith (ZMod 3) V.smallEtaleTopology (fun _ => True) ℱ := by
  intro U
  refine ⟨PUnit, fun _ => U, fun _ => 𝟙 U, ?_, fun _ => ?_⟩
  · refine V.smallEtaleTopology.superset_covering ?_ (V.smallEtaleTopology.top_mem U)
    intro W g _
    exact ⟨U, g, 𝟙 U, Presieve.ofArrows.mk PUnit.unit, Category.comp_id g⟩
  · exact ⟨M, trivial, ⟨(Stacks.ConstantSheaf.overPullbackConstantSheafIso V.smallEtaleTopology
      (ModuleCat.{1} (ZMod 3)) U).app M ≪≫
      (V.smallEtaleTopology.overPullback (ModuleCat.{1} (ZMod 3)) U).mapIso e.symm⟩⟩

/-- Degree-0 vanishing of `openCurveSelfMapCohomology gC jV` when the complement `W` is nonempty. -/
lemma isZero_openCurveSelfMapCohomology_zero
    {K : Type} [Field K] [IsSepClosed K]
    {C V W : Scheme.{0}} (gC : C ⟶ Spec (.of K))
    [IsCurve K gC] [IsProper gC]
    (jV : V ⟶ C) [IsOpenImmersion jV] [ConnectedSpace V]
    (iW : W ⟶ C) [IsClosedImmersion iW] [Nonempty W]
    (hij : Set.range jV.base = (Set.range iW.base)ᶜ) :
    IsZero ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} (ZMod 3)) 0).obj
      (openCurveSelfMapCohomology gC jV)) := by
  let ΛK := Stacks.Cohomology.GlobalSections.constantModuleSheaf (ZMod 3)
    (Spec (.of K)).smallEtaleTopology
  let C₀ := (Stacks.DerivedIndexing.singlePlusFunctor _ 0).obj ΛK
  let F₁ := etaleModuleDirectImage.{0, 0} (ZMod 3) gC
  let F₂ := etaleModuleGlobalSections.{0, 0} (ZMod 3) (Spec (.of K))
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian gC
  have : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace gC
  have : IsNoetherian C := ⟨⟩
  have hnoethV : TopologicalSpace.NoetherianSpace V :=
    jV.isOpenEmbedding.isInducing.noetherianSpace
  have : QuasiCompact jV := ⟨fun U _ _ =>
    TopologicalSpace.noetherianSpace_iff_isCompact.mp hnoethV (jV ⁻¹' U)⟩
  let jC : CompactificationOf (Over.mk (jV ≫ gC)) :=
    CompactificationOf.ofFactor (X₀ := Over.mk (𝟙 V)) jV gC (jV ≫ gC) rfl
  have hjV_not_closed : ¬ IsClosed (Set.range jC.immersion) := by
    intro hcl_V
    change IsClosed (Set.range jV.base) at hcl_V
    have hVne : Nonempty V := ConnectedSpace.toNonempty
    have hVdense : Dense (Set.range jV.base) :=
      jV.isOpenEmbedding.isOpen_range.dense ⟨jV.base (Classical.arbitrary V), ⟨_, rfl⟩⟩
    have huniv : Set.range jV.base = Set.univ := by
      rw [← hcl_V.closure_eq]
      exact hVdense.closure_eq
    have hempty : Set.range iW.base = ∅ := by
      have := congrArg compl hij
      rw [compl_compl, huniv, Set.compl_univ] at this
      exact this.symm
    exact Set.notMem_empty (iW.base (Classical.arbitrary W)) (hempty ▸ ⟨_, rfl⟩)
  let G0 := (etaleModuleRestriction.{0, 0} (ZMod 3) jV).obj
    ((etaleModuleInverseImage.{0, 0} (ZMod 3) gC).obj ΛK)
  have hlc : Stacks.ConstantSheaf.IsLocallyConstantWith (ZMod 3) V.smallEtaleTopology
      (fun _ => True) G0 :=
    isLocallyConstantWith_of_iso_constantSheaf
      ((etaleModuleRestriction.{0, 0} (ZMod 3) jV).mapIso
          (inverseImageEtaleModuleConstantSheafIso.{0, 0} (ZMod 3) _ gC) ≪≫
        restrictionConstantIso (ZMod 3) _ jV)
  have hz := isZero_HcMod3_zero_of_isLocallyConstant (jV ≫ gC) jC hjV_not_closed
    (fun _ => True) G0 hlc
  let e1 : (etaleModuleExtensionByZero.{0, 0} (ZMod 3) jV).mapCochainComplexPlus.obj
        ((etaleModuleRestriction.{0, 0} (ZMod 3) jV).mapCochainComplexPlus.obj
          ((etaleModuleInverseImage.{0, 0} (ZMod 3) gC).mapCochainComplexPlus.obj C₀)) ≅
      (Stacks.DerivedIndexing.singlePlusFunctor (EtaleModules.{0, 0} (ZMod 3) C) 0).obj
        ((etaleModuleExtensionByZero.{0, 0} (ZMod 3) jV).obj G0) :=
    (etaleModuleExtensionByZero.{0, 0} (ZMod 3) jV).mapCochainComplexPlus.mapIso
      ((etaleModuleRestriction.{0, 0} (ZMod 3) jV).mapCochainComplexPlus.mapIso
        (mapCochainComplexPlusSinglePlusIso (etaleModuleInverseImage.{0, 0} (ZMod 3) gC) ΛK) ≪≫
        mapCochainComplexPlusSinglePlusIso (etaleModuleRestriction.{0, 0} (ZMod 3) jV) _) ≪≫
      mapCochainComplexPlusSinglePlusIso (etaleModuleExtensionByZero.{0, 0} (ZMod 3) jV) G0
  let eSingle : DerivedCategory.Plus.Q.obj
        ((Stacks.DerivedIndexing.singlePlusFunctor (EtaleModules.{0, 0} (ZMod 3) C) 0).obj
          ((etaleModuleExtensionByZero.{0, 0} (ZMod 3) jV).obj G0)) ≅
      (DerivedCategory.Plus.singleFunctor (EtaleModules.{0, 0} (ZMod 3) C) 0).obj
        ((etaleModuleExtensionByZero.{0, 0} (ZMod 3) jV).obj G0) :=
    (DerivedCategory.Plus.quotientCompQhIso (EtaleModules.{0, 0} (ZMod 3) C)).app _
  let eQ : DerivedCategory.Plus.Q.obj
      ((etaleModuleExtensionByZero.{0, 0} (ZMod 3) jV).mapCochainComplexPlus.obj
        ((etaleModuleRestriction.{0, 0} (ZMod 3) jV).mapCochainComplexPlus.obj
          ((etaleModuleInverseImage.{0, 0} (ZMod 3) gC).mapCochainComplexPlus.obj C₀))) ≅
      (etaleModuleDerivedExtensionByZero.{0, 0} (ZMod 3) jV).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj G0) :=
    DerivedCategory.Plus.Q.mapIso e1 ≪≫ eSingle ≪≫
      ((etaleModuleExtensionByZero.{0, 0} (ZMod 3) jV).rightDerivedFunctorPlusObjSingleIso G0).symm
  let eObj : openCurveSelfMapCohomology gC jV ≅
      (etaleModuleDerivedGlobalSections.{0, 0} (ZMod 3) (Spec (.of K))).obj
        ((derivedLowerShriek.{0, 0} (jV ≫ gC) jC (ZMod 3)).obj
          ((DerivedCategory.Plus.singleFunctor _ 0).obj G0)) :=
    F₂.rightDerivedFunctorPlus.mapIso (F₁.rightDerivedFunctorPlus.mapIso eQ)
  exact hz.of_iso ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} (ZMod 3)) 0).mapIso eObj)

set_option maxHeartbeats 400000 in
/-- Equivariant boundary identification for `selfMapOpenClosedShortComplex`:
given a `TwistResolution` `Rs` of `selfMapOpenClosedShortComplex` on `(C, V, W, Ψ)`,
identifies `H^i(imgSC.X₃)` (`= 0` for `i ≠ 0`, `≃ₗ[ZMod 3] (S → ZMod 3)` for `i = 0`),
intertwining `imgEndo.τ₃` with `T_S` and showing `range(imgSC.g 0) = range(constPointMapMod3 S)`. -/
private lemma openCurveBoundaryCohomology
    {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    {C V W : Scheme.{0}} (gC : C ⟶ Spec (.of K))
    [IsCurve K gC] [Smooth gC] [IsProper gC]
    (jV : V ⟶ C) [IsOpenImmersion jV] [ConnectedSpace V]
    (iW : W ⟶ C) [IsClosedImmersion iW] [Nonempty W]
    (hij : Set.range jV.base = (Set.range iW.base)ᶜ)
    [IsFinite (iW ≫ gC)] [Etale (iW ≫ gC)]
    (hcl : ∀ z : C, z ∉ Set.range jV.base → IsClosed ({z} : Set C))
    (S : Finset (Stacks.Zeta.ClosedPoint C))
    (hS : ∀ y : Stacks.Zeta.ClosedPoint C, y ∈ S ↔ y.1 ∉ Set.range jV.base)
    (a : V ≅ V) (Ψ : C ≅ C) (hΨ : Ψ.hom ≫ gC = gC)
    (sqΨ : IsPullback a.hom jV jV Ψ.hom)
    (ΨW : W ⟶ W) (hΨW : ΨW ≫ iW = iW ≫ Ψ.hom)
    (hS_Ψ : ∀ y : S, ⟨Ψ.hom.base y.1.1, (Stacks.Zeta.closedPointPerm Ψ y.1).2⟩ ∈ S)
    (Rs : Functor.TwistResolution (etaleModuleDirectImage.{0, 0} (ZMod 3) Ψ.hom)
      (selfMapOpenClosedTwist (ZMod 3) gC Ψ.hom hΨ iW jV hij (iW ≫ gC) rfl ΨW
        (by rw [reassoc_of% hΨW, hΨ]) hΨW
        ((Stacks.DerivedIndexing.singlePlusFunctor _ 0).obj
          (Stacks.Cohomology.GlobalSections.constantModuleSheaf (ZMod 3)
            (Spec (.of K)).smallEtaleTopology))
        (openCurveSelfMapComplexTwist gC jV a Ψ hΨ sqΨ)
        (openCurveSelfMapComplexTwist_comp_counit gC iW jV hij (iW ≫ gC) rfl a Ψ hΨ sqΨ))) :
    let F₁ := etaleModuleDirectImage.{0, 0} (ZMod 3) gC
    let F₂ := etaleModuleGlobalSections.{0, 0} (ZMod 3) (Spec (.of K))
    let θ := selfMapDirectImageComp.{0, 0} (ZMod 3) gC Ψ.hom hΨ
    let imgSC := Rs.image F₁ F₂
    let imgEndo := Rs.imageEndo F₁ F₂ θ
    let T_S : (S → ZMod 3) →ₗ[ZMod 3] (S → ZMod 3) :=
      { toFun := fun f y => f ⟨⟨Ψ.hom.base y.1.1, (Stacks.Zeta.closedPointPerm Ψ y.1).2⟩, hS_Ψ y⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    (∀ i : ℤ, i ≠ 0 → IsZero (imgSC.X₃.homology i)) ∧
    (∃ e3_S : imgSC.X₃.homology 0 ≃ₗ[ZMod 3] (S → ZMod 3),
      (∀ x, e3_S ((HomologicalComplex.homologyMap imgEndo.τ₃ 0).hom x) = T_S (e3_S x)) ∧
      LinearMap.range (e3_S.toLinearMap.comp (HomologicalComplex.homologyMap imgSC.g 0).hom) =
        LinearMap.range (constPointMapMod3 S)) := by
  intro F₁ F₂ θ imgSC imgEndo T_S
  have : IsIntegral C := IsCurve.toIsVariety.toIsIntegral (k := K) (f := gC)
  have : PreservesFiniteColimits (etaleModuleDirectImage.{0, 0} (ZMod 3) Ψ.hom) :=
    ((exactFunctor_iff _).1 (etaleModuleDirectImage_exact_of_isIntegralHom (ZMod 3) Ψ.hom)).2
  have : PreservesFiniteColimits (etaleModuleDirectImage.{0, 0} (ZMod 3) iW) :=
    ((exactFunctor_iff _).1 (etaleModuleDirectImage_exact_of_isIntegralHom (ZMod 3) iW)).2
  let ΛK := Stacks.Cohomology.GlobalSections.constantModuleSheaf (ZMod 3)
    (Spec (.of K)).smallEtaleTopology
  let C₀ := (Stacks.DerivedIndexing.singlePlusFunctor _ 0).obj ΛK
  let fW : W ⟶ Spec (.of K) := iW ≫ gC
  have hwW : ΨW ≫ fW = fW := by
    change ΨW ≫ iW ≫ gC = iW ≫ gC
    rw [reassoc_of% hΨW, hΨ]
  let SC := selfMapOpenClosedShortComplex (ZMod 3) gC iW jV hij fW rfl C₀
  let τ := selfMapOpenClosedTwist (ZMod 3) gC Ψ.hom hΨ iW jV hij fW rfl ΨW hwW hΨW C₀
    (openCurveSelfMapComplexTwist gC jV a Ψ hΨ sqΨ)
    (openCurveSelfMapComplexTwist_comp_counit gC iW jV hij fW rfl a Ψ hΨ sqΨ)
  have h₁ : CochainComplex.plus (EtaleModules.{0, 0} (ZMod 3) C) SC.X₁ :=
    ((etaleModuleExtensionByZero.{0, 0} (ZMod 3) jV).mapCochainComplexPlus.obj
      ((etaleModuleRestriction.{0, 0} (ZMod 3) jV).mapCochainComplexPlus.obj
        ((etaleModuleInverseImage.{0, 0} (ZMod 3) gC).mapCochainComplexPlus.obj C₀))).property
  have h₂ : CochainComplex.plus (EtaleModules.{0, 0} (ZMod 3) C) SC.X₂ :=
    ((etaleModuleInverseImage.{0, 0} (ZMod 3) gC).mapCochainComplexPlus.obj C₀).property
  have h₃ : CochainComplex.plus (EtaleModules.{0, 0} (ZMod 3) C) SC.X₃ :=
    ((etaleModuleDirectImage.{0, 0} (ZMod 3) iW).mapCochainComplexPlus.obj
      ((etaleModuleInverseImage.{0, 0} (ZMod 3) fW).mapCochainComplexPlus.obj C₀)).property
  let P := etaleModuleDirectImage.{0, 0} (ZMod 3) Ψ.hom
  let F₁W := etaleModuleDirectImage.{0, 0} (ZMod 3) fW
  have : PreservesFiniteColimits F₁W :=
    ((exactFunctor_iff _).1 (etaleModuleDirectImage_exact_of_isIntegralHom (ZMod 3) fW)).2
  let K3W : CochainComplex.Plus (EtaleModules.{0, 0} (ZMod 3) W) :=
    (etaleModuleInverseImage.{0, 0} (ZMod 3) fW).mapCochainComplexPlus.obj C₀
  let G := etaleModuleDirectImage.{0, 0} (ZMod 3) iW
  let PW := etaleModuleDirectImage.{0, 0} (ZMod 3) ΨW
  let γ := etaleModuleDirectImageComp.{0, 0} (ZMod 3) iW gC fW rfl
  let ρ := directImageTwistTransfer (ZMod 3) iW ΨW Ψ.hom hΨW
  let θW := selfMapDirectImageComp.{0, 0} (ZMod 3) fW ΨW hwW
  let e1_0 := (DerivedCategory.homologyFunctor (ModuleCat.{1} (ZMod 3)) 0).mapIso (Rs.iso₁ F₁ F₂ h₁) ≪≫
    (DerivedCategory.homologyFunctorFactors (ModuleCat.{1} (ZMod 3)) 0).app imgSC.X₁
  let e2_0 := (DerivedCategory.homologyFunctor (ModuleCat.{1} (ZMod 3)) 0).mapIso (Rs.iso₂ F₁ F₂ h₂) ≪≫
    (DerivedCategory.homologyFunctorFactors (ModuleCat.{1} (ZMod 3)) 0).app imgSC.X₂
  let e3 (i : ℤ) := (DerivedCategory.homologyFunctor (ModuleCat.{1} (ZMod 3)) i).mapIso (Rs.iso₃ F₁ F₂ h₃) ≪≫
    (DerivedCategory.homologyFunctorFactors (ModuleCat.{1} (ZMod 3)) i).app imgSC.X₃
  have himgSC : imgSC.ShortExact := Rs.image_shortExact F₁ F₂
  have himgX₁_0 : IsZero (imgSC.X₁.homology 0) :=
    (isZero_openCurveSelfMapCohomology_zero gC jV iW hij).of_iso e1_0.symm
  -- Build injective resolution `ψW : K3W ⟶ TW` lifting `selfMapComplexTwist`!
  obtain ⟨TW, ψW, hqW, hinjW, gW, hgW⟩ :=
    Functor.exists_twist_lift_of_injectiveResolution PW K3W
      (selfMapComplexTwist.{0, 0} (ZMod 3) fW ΨW hwW C₀)
  have : QuasiIso ψW.hom := hqW
  have : ∀ n, Injective (TW.obj.X n) := hinjW
  have hqG : QuasiIso (G.mapCochainComplexPlus.map ψW).hom :=
    inferInstanceAs (QuasiIso ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map ψW.hom))
  have hinjG : ∀ n, Injective ((G.mapCochainComplexPlus.obj TW).obj.X n) := fun n =>
    inferInstanceAs (Injective (G.obj (TW.obj.X n)))
  have hqFW : QuasiIso (F₂.mapCochainComplexPlus.map (F₁W.mapCochainComplexPlus.map ψW)).hom :=
    inferInstanceAs (QuasiIso (((F₁W ⋙ F₂).mapHomologicalComplex (ComplexShape.up ℤ)).map ψW.hom))
  have : IsIso (DerivedCategory.Q.map (F₂.mapCochainComplexPlus.map (F₁W.mapCochainComplexPlus.map ψW)).hom) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 hqFW
  let rG := Functor.twistResolutionIso F₁ F₂ (G.mapCochainComplexPlus.map ψW) hinjG
  let isoRes : DerivedCategory.Q.obj (F₂.mapCochainComplexPlus.obj (F₁.mapCochainComplexPlus.obj
        (G.mapCochainComplexPlus.obj TW))).obj ≅
      DerivedCategory.Q.obj (F₂.mapCochainComplexPlus.obj (F₁W.mapCochainComplexPlus.obj TW)).obj :=
    DerivedCategory.Q.mapIso
      ((NatIso.mapHomologicalComplex (Functor.isoWhiskerRight γ F₂) _).app TW.obj)
  let isoToK3W : DerivedCategory.Plus.ι.obj (F₂.rightDerivedFunctorPlus.obj
        (F₁.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj ⟨SC.X₃, h₃⟩))) ≅
      DerivedCategory.Q.obj (F₂.mapCochainComplexPlus.obj (F₁W.mapCochainComplexPlus.obj K3W)).obj :=
    rG ≪≫ isoRes ≪≫
      (asIso (DerivedCategory.Q.map
        (F₂.mapCochainComplexPlus.map (F₁W.mapCochainComplexPlus.map ψW)).hom)).symm
  let W0_obj : ModuleCat.{1} (ZMod 3) :=
    F₂.obj (F₁W.obj ((etaleModuleInverseImage.{0, 0} (ZMod 3) fW).obj ΛK))
  let eSingW : (F₂.mapCochainComplexPlus.obj (F₁W.mapCochainComplexPlus.obj K3W)).obj ≅
      (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj W0_obj :=
    (F₂.mapHomologicalComplex _).mapIso
      ((F₁W.mapHomologicalComplex _).mapIso
        ((HomologicalComplex.singleMapHomologicalComplex
          (etaleModuleInverseImage.{0, 0} (ZMod 3) fW) (ComplexShape.up ℤ) 0).app ΛK) ≪≫
        (HomologicalComplex.singleMapHomologicalComplex F₁W (ComplexShape.up ℤ) 0).app _) ≪≫
      (HomologicalComplex.singleMapHomologicalComplex F₂ (ComplexShape.up ℤ) 0).app _
  -- Part A: `H^i(imgSC.X₃) = 0` for `i ≠ 0`!
  have hX₃_zero : ∀ i : ℤ, i ≠ 0 → IsZero (imgSC.X₃.homology i) := fun i hi => by
    have hz : IsZero (((HomologicalComplex.single (ModuleCat.{1} (ZMod 3))
        (ComplexShape.up ℤ) 0).obj W0_obj).homology i) := by
      have hX : IsZero (((HomologicalComplex.single (ModuleCat.{1} (ZMod 3))
          (ComplexShape.up ℤ) 0).obj W0_obj).X i) :=
        HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 W0_obj i hi
      exact (((HomologicalComplex.single (ModuleCat.{1} (ZMod 3))
        (ComplexShape.up ℤ) 0).obj W0_obj).sc i).isZero_homology_of_isZero_X₂ hX
    have eAll : imgSC.X₃.homology i ≅ _ :=
      (e3 i).symm ≪≫ (DerivedCategory.homologyFunctor _ i).mapIso isoToK3W ≪≫
        (DerivedCategory.homologyFunctorFactors _ i).app _ ≪≫
        HomologicalComplex.homologyMapIso eSingW i
    exact hz.of_iso eAll
  -- Part B: Build `e3_S : imgSC.X₃.homology 0 ≃ₗ[ZMod 3] (S → ZMod 3)` and prove equivariance!
  let eTopW : W0_obj ≅ (selfMapSections.{0, 0} (ZMod 3) fW (pullbackTop fW)).obj ΛK :=
    (Sheaf.ΓNatIsoSheafSections _ _ (isTerminalEtaleMkId (Spec (.of K)))).app _
  let hIsoW0 : imgSC.X₃.homology 0 ≅
      (selfMapSections.{0, 0} (ZMod 3) fW (pullbackTop fW)).obj ΛK :=
    (e3 0).symm ≪≫
      (DerivedCategory.homologyFunctor (ModuleCat.{1} (ZMod 3)) 0).mapIso isoToK3W ≪≫
      (DerivedCategory.homologyFunctorFactors (ModuleCat.{1} (ZMod 3)) 0).app _ ≪≫
      HomologicalComplex.homologyMapIso eSingW 0 ≪≫
      HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 W0_obj ≪≫ eTopW
  have he3_comm :
      ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} (ZMod 3)) 0).map
        (Functor.derivedTwistEndo P F₁ F₂ θ ⟨SC.X₃, h₃⟩ (Functor.plusTwist P h₃ τ.τ₃))) ≫ (e3 0).hom =
      (e3 0).hom ≫ HomologicalComplex.homologyMap imgEndo.τ₃ 0 := by
    have hcomp := Rs.iso₃_hom_comp F₁ F₂ θ h₃
    have hmap := congrArg (DerivedCategory.homologyFunctor (ModuleCat.{1} (ZMod 3)) 0).map hcomp
    simp only [Functor.map_comp] at hmap
    have hnat := (DerivedCategory.homologyFunctorFactors (ModuleCat.{1} (ZMod 3)) 0).hom.naturality imgEndo.τ₃
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) hmap).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hnat)))
  have hθ_compat : ∀ X, F₁.map (ρ.app X) ≫ θ.hom.app (G.obj X) ≫ γ.hom.app X =
      γ.hom.app (PW.obj X) ≫ θW.hom.app X :=
    fun X => directImageTwistTransfer_compat (ZMod 3) iW ΨW Ψ.hom gC fW hΨW rfl hΨ.symm hwW.symm X
  let endoG := Functor.twistChainEndo P F₁ F₂ θ (G.mapCochainComplexPlus.obj TW)
    (G.mapCochainComplexPlus.map gW ≫ Functor.twistTransferMap P PW G ρ TW)
  let endoW := Functor.twistChainEndo PW F₁W F₂ θW TW gW
  let endoK3W := Functor.twistChainEndo PW F₁W F₂ θW K3W
    (selfMapComplexTwist.{0, 0} (ZMod 3) fW ΨW hwW C₀)
  have hTW_comm : DerivedCategory.Q.map (endoG.hom) ≫ isoRes.hom =
      isoRes.hom ≫ DerivedCategory.Q.map (endoW.hom) := by
    dsimp only [isoRes, Functor.mapIso_hom]
    rw [← DerivedCategory.Q.map_comp, ← DerivedCategory.Q.map_comp]
    congr 1
    ext n : 1
    change F₂.map (F₁.map (G.map (gW.hom.f n) ≫ ρ.app (TW.obj.X n)) ≫
        θ.hom.app (G.obj (TW.obj.X n))) ≫ F₂.map (γ.hom.app (TW.obj.X n)) =
      F₂.map (γ.hom.app (TW.obj.X n)) ≫ F₂.map (F₁W.map (gW.hom.f n) ≫ θW.hom.app (TW.obj.X n))
    rw [← F₂.map_comp, ← F₂.map_comp]
    congr 1
    exact Functor.transferChase₂ F₁ (G.map (gW.hom.f n)) (ρ.app (TW.obj.X n))
      (θ.hom.app (G.obj (TW.obj.X n))) (γ.hom.app (TW.obj.X n))
      (γ.hom.app (TW.obj.X n)) (F₁W.map (gW.hom.f n)) (γ.hom.app (PW.obj (TW.obj.X n)))
      (θW.hom.app (TW.obj.X n)) (hθ_compat (TW.obj.X n)) (γ.hom.naturality (gW.hom.f n))
  have hK3W_comm : DerivedCategory.Q.map (endoK3W.hom) ≫
      DerivedCategory.Q.map (F₂.mapCochainComplexPlus.map (F₁W.mapCochainComplexPlus.map ψW)).hom =
    DerivedCategory.Q.map (F₂.mapCochainComplexPlus.map (F₁W.mapCochainComplexPlus.map ψW)).hom ≫
      DerivedCategory.Q.map (endoW.hom) := by
    have hmap : DerivedCategory.Q.map (F₂.mapCochainComplexPlus.map
        (F₁W.mapCochainComplexPlus.map (selfMapComplexTwist.{0, 0} (ZMod 3) fW ΨW hwW C₀ ≫
          PW.mapCochainComplexPlus.map ψW))).hom =
        DerivedCategory.Q.map (F₂.mapCochainComplexPlus.map
          (F₁W.mapCochainComplexPlus.map (ψW ≫ gW))).hom :=
      Functor.Q_map_mapHomologicalComplex_eq (F₁W ⋙ F₂) (congrArg DerivedCategory.Plus.ι.map hgW)
    have h1 : DerivedCategory.Q.map (endoK3W.hom ≫
          (F₂.mapCochainComplexPlus.map (F₁W.mapCochainComplexPlus.map ψW)).hom) =
        DerivedCategory.Q.map ((F₂.mapCochainComplexPlus.map (F₁W.mapCochainComplexPlus.map
          (selfMapComplexTwist.{0, 0} (ZMod 3) fW ΨW hwW C₀ ≫ PW.mapCochainComplexPlus.map ψW))).hom ≫
          ((NatTrans.mapHomologicalComplex (Functor.whiskerRight θW.hom F₂) _).app TW.obj)) := by
      congr 1
      ext n : 1
      simp only [endoK3W, Functor.twistChainEndo, Functor.twistCompMap, HomologicalComplex.comp_f,
        mapCochainComplexPlus_map_hom_f, NatTrans.mapHomologicalComplex_app_f,
        Functor.whiskerRight_app, ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom]
      rw [← F₂.map_comp, ← F₂.map_comp]
      congr 1
      rw [Category.assoc, ← θW.hom.naturality (ψW.hom.f n)]
      exact (F₁W.map_comp_assoc _ _ _).symm
    have h2 : DerivedCategory.Q.map ((F₂.mapCochainComplexPlus.map (F₁W.mapCochainComplexPlus.map ψW)).hom ≫
          endoW.hom) =
        DerivedCategory.Q.map ((F₂.mapCochainComplexPlus.map (F₁W.mapCochainComplexPlus.map
          (ψW ≫ gW))).hom ≫
          ((NatTrans.mapHomologicalComplex (Functor.whiskerRight θW.hom F₂) _).app TW.obj)) := by
      congr 1
      ext n : 1
      simp only [endoW, Functor.twistChainEndo, Functor.twistCompMap, HomologicalComplex.comp_f,
        mapCochainComplexPlus_map_hom_f, NatTrans.mapHomologicalComplex_app_f,
        Functor.whiskerRight_app, ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom]
      rw [← F₂.map_comp, ← F₂.map_comp]
      congr 1
    rw [← DerivedCategory.Q.map_comp, ← DerivedCategory.Q.map_comp, h1, h2,
      DerivedCategory.Q.map_comp, DerivedCategory.Q.map_comp, hmap]
  have hrG_comm : DerivedCategory.Plus.ι.map
        (Functor.derivedTwistEndo P F₁ F₂ θ ⟨SC.X₃, h₃⟩ (Functor.plusTwist P h₃ τ.τ₃)) ≫ rG.hom =
      rG.hom ≫ DerivedCategory.Q.map endoG.hom := by
    refine Functor.twistResolutionIso_hom_comp P F₁ F₂ θ (G.mapCochainComplexPlus.map ψW) hinjG
      (Functor.plusTwist P h₃ τ.τ₃)
      (G.mapCochainComplexPlus.map gW ≫ Functor.twistTransferMap P PW G ρ TW) ?_
    apply DerivedCategory.Plus.ι.map_injective
    have hGeq : DerivedCategory.Q.map (G.mapCochainComplexPlus.map
          (selfMapComplexTwist.{0, 0} (ZMod 3) fW ΨW hwW C₀ ≫ PW.mapCochainComplexPlus.map ψW)).hom =
        DerivedCategory.Q.map (G.mapCochainComplexPlus.map (ψW ≫ gW)).hom :=
      Functor.Q_map_mapHomologicalComplex_eq G (congrArg DerivedCategory.Plus.ι.map hgW)
    have hnat_ρ : Functor.twistTransferMap P PW G ρ K3W ≫
          P.mapCochainComplexPlus.map (G.mapCochainComplexPlus.map ψW) =
        G.mapCochainComplexPlus.map (PW.mapCochainComplexPlus.map ψW) ≫
          Functor.twistTransferMap P PW G ρ TW := by
      apply ObjectProperty.hom_ext
      ext n : 1
      exact (ρ.naturality (ψW.hom.f n)).symm
    have hlhs : Functor.plusTwist P h₃ τ.τ₃ ≫
          P.mapCochainComplexPlus.map (G.mapCochainComplexPlus.map ψW) =
        G.mapCochainComplexPlus.map
          (selfMapComplexTwist.{0, 0} (ZMod 3) fW ΨW hwW C₀ ≫ PW.mapCochainComplexPlus.map ψW) ≫
          Functor.twistTransferMap P PW G ρ TW := by
      change (G.mapCochainComplexPlus.map (selfMapComplexTwist.{0, 0} (ZMod 3) fW ΨW hwW C₀) ≫
          Functor.twistTransferMap P PW G ρ K3W) ≫
          P.mapCochainComplexPlus.map (G.mapCochainComplexPlus.map ψW) = _
      rw [Category.assoc, hnat_ρ, ← Category.assoc, ← G.mapCochainComplexPlus.map_comp]
    have hrhs : G.mapCochainComplexPlus.map (ψW ≫ gW) ≫ Functor.twistTransferMap P PW G ρ TW =
        G.mapCochainComplexPlus.map ψW ≫
          (G.mapCochainComplexPlus.map gW ≫ Functor.twistTransferMap P PW G ρ TW) := by
      rw [G.mapCochainComplexPlus.map_comp, Category.assoc]
    exact (congrArg (fun m => DerivedCategory.Q.map m.hom) hlhs).trans
      ((DerivedCategory.Q.map_comp _ _).trans
        ((congrArg (· ≫ _) hGeq).trans
          ((DerivedCategory.Q.map_comp _ _).symm.trans
            (congrArg (fun m => DerivedCategory.Q.map m.hom) hrhs))))
  have hisoToK3W_comm : DerivedCategory.Plus.ι.map
        (Functor.derivedTwistEndo P F₁ F₂ θ ⟨SC.X₃, h₃⟩ (Functor.plusTwist P h₃ τ.τ₃)) ≫ isoToK3W.hom =
      isoToK3W.hom ≫ DerivedCategory.Q.map endoK3W.hom := by
    have hinv_k3 : DerivedCategory.Q.map endoW.hom ≫
          (asIso (DerivedCategory.Q.map (F₂.mapCochainComplexPlus.map (F₁W.mapCochainComplexPlus.map ψW)).hom)).inv =
        (asIso (DerivedCategory.Q.map (F₂.mapCochainComplexPlus.map (F₁W.mapCochainComplexPlus.map ψW)).hom)).inv ≫
          DerivedCategory.Q.map endoK3W.hom := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, asIso_hom]
      exact hK3W_comm.symm
    dsimp only [isoToK3W, Iso.trans_hom, Iso.symm_hom]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) hrG_comm).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (rG.hom ≫ ·)
            ((Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ _) hTW_comm).trans
                ((Category.assoc _ _ _).trans
                  ((congrArg (isoRes.hom ≫ ·) hinv_k3).trans
                    (Category.assoc isoRes.hom _ _).symm))))).trans
            (Category.assoc rG.hom (isoRes.hom ≫ _) _).symm)))
  have hendoK3W_top :
      HomologicalComplex.homologyMap endoK3W.hom 0 ≫
        (HomologicalComplex.homologyMapIso eSingW 0 ≪≫
          HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 W0_obj ≪≫ eTopW).hom =
      (HomologicalComplex.homologyMapIso eSingW 0 ≪≫
        HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 W0_obj ≪≫ eTopW).hom ≫
        (selfMapSectionsTwistEndo.{0, 0} (ZMod 3) fW ΨW hwW
          (selfMapTwist.{0, 0} (ZMod 3) fW ΨW hwW)).app ΛK := by
    have hdeg0 : endoK3W.hom ≫ eSingW.hom =
        eSingW.hom ≫ (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).map
          (F₂.map (F₁W.map ((selfMapTwist.{0, 0} (ZMod 3) fW ΨW hwW).app ΛK) ≫
            θW.hom.app ((etaleModuleInverseImage.{0, 0} (ZMod 3) fW).obj ΛK))) := by
      apply HomologicalComplex.hom_ext
      intro n
      by_cases hn : n = 0
      · subst hn
        have heSingW0 : eSingW.hom.f 0 =
            F₂.map (F₁W.map ((etaleModuleInverseImage.{0, 0} (ZMod 3) fW).map
              (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 ΛK).hom)) ≫
              (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 W0_obj).inv := by
          have ha1 : ((HomologicalComplex.singleMapHomologicalComplex
              (etaleModuleInverseImage.{0, 0} (ZMod 3) fW) (ComplexShape.up ℤ) 0).hom.app ΛK).f 0 =
              (etaleModuleInverseImage.{0, 0} (ZMod 3) fW).map
                (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 ΛK).hom ≫
                (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _).inv :=
            HomologicalComplex.singleMapHomologicalComplex_hom_app_self _ _ 0 ΛK
          have ha2 : ((HomologicalComplex.singleMapHomologicalComplex F₁W (ComplexShape.up ℤ) 0).hom.app
              ((etaleModuleInverseImage.{0, 0} (ZMod 3) fW).obj ΛK)).f 0 =
              F₁W.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _).hom ≫
                (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _).inv :=
            HomologicalComplex.singleMapHomologicalComplex_hom_app_self F₁W _ 0 _
          have ha3 : ((HomologicalComplex.singleMapHomologicalComplex F₂ (ComplexShape.up ℤ) 0).hom.app
              (F₁W.obj ((etaleModuleInverseImage.{0, 0} (ZMod 3) fW).obj ΛK))).f 0 =
              F₂.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _).hom ≫
                (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 W0_obj).inv :=
            HomologicalComplex.singleMapHomologicalComplex_hom_app_self F₂ _ 0 _
          change F₂.map (F₁W.map (((HomologicalComplex.singleMapHomologicalComplex
              (etaleModuleInverseImage.{0, 0} (ZMod 3) fW) (ComplexShape.up ℤ) 0).hom.app ΛK).f 0) ≫
              ((HomologicalComplex.singleMapHomologicalComplex F₁W (ComplexShape.up ℤ) 0).hom.app
                ((etaleModuleInverseImage.{0, 0} (ZMod 3) fW).obj ΛK)).f 0) ≫
              ((HomologicalComplex.singleMapHomologicalComplex F₂ (ComplexShape.up ℤ) 0).hom.app
                (F₁W.obj ((etaleModuleInverseImage.{0, 0} (ZMod 3) fW).obj ΛK))).f 0 = _
          rw [ha1, ha2, ha3]
          have hc1 : F₁W.map ((etaleModuleInverseImage.{0, 0} (ZMod 3) fW).map
                (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 ΛK).hom ≫
                (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
                  ((etaleModuleInverseImage.{0, 0} (ZMod 3) fW).obj ΛK)).inv) ≫
              F₁W.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
                ((etaleModuleInverseImage.{0, 0} (ZMod 3) fW).obj ΛK)).hom =
              F₁W.map ((etaleModuleInverseImage.{0, 0} (ZMod 3) fW).map
                (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 ΛK).hom) := by
            rw [← F₁W.map_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
          have hc1' : F₁W.map ((etaleModuleInverseImage.{0, 0} (ZMod 3) fW).map
                (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 ΛK).hom ≫
                (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
                  ((etaleModuleInverseImage.{0, 0} (ZMod 3) fW).obj ΛK)).inv) ≫
              F₁W.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
                ((etaleModuleInverseImage.{0, 0} (ZMod 3) fW).obj ΛK)).hom ≫
              (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
                (F₁W.obj ((etaleModuleInverseImage.{0, 0} (ZMod 3) fW).obj ΛK))).inv =
              F₁W.map ((etaleModuleInverseImage.{0, 0} (ZMod 3) fW).map
                (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 ΛK).hom) ≫
              (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
                (F₁W.obj ((etaleModuleInverseImage.{0, 0} (ZMod 3) fW).obj ΛK))).inv := by
            rw [← Category.assoc, hc1]
          rw [hc1']
          have hc2 : F₂.map (F₁W.map ((etaleModuleInverseImage.{0, 0} (ZMod 3) fW).map
                (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 ΛK).hom) ≫
                (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
                  (F₁W.obj ((etaleModuleInverseImage.{0, 0} (ZMod 3) fW).obj ΛK))).inv) ≫
              F₂.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
                (F₁W.obj ((etaleModuleInverseImage.{0, 0} (ZMod 3) fW).obj ΛK))).hom =
              F₂.map (F₁W.map ((etaleModuleInverseImage.{0, 0} (ZMod 3) fW).map
                (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 ΛK).hom)) := by
            rw [← F₂.map_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
          rw [← Category.assoc, hc2]
        have hnat := (selfMapTwist.{0, 0} (ZMod 3) fW ΨW hwW).naturality
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 ΛK).hom
        have hnat_θ := θW.hom.naturality
          ((etaleModuleInverseImage.{0, 0} (ZMod 3) fW).map
            (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 ΛK).hom)
        have h0_eq :
            F₂.map (F₁W.map ((selfMapTwist.{0, 0} (ZMod 3) fW ΨW hwW).app
                  (((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj ΛK).X 0)) ≫
                θW.hom.app ((etaleModuleInverseImage.{0, 0} (ZMod 3) fW).obj
                  (((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj ΛK).X 0))) ≫
              (F₂.map (F₁W.map ((etaleModuleInverseImage.{0, 0} (ZMod 3) fW).map
                (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 ΛK).hom)) ≫
                (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 W0_obj).inv) =
            (F₂.map (F₁W.map ((etaleModuleInverseImage.{0, 0} (ZMod 3) fW).map
              (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 ΛK).hom)) ≫
              (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 W0_obj).inv) ≫
              ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 W0_obj).hom ≫
                F₂.map (F₁W.map ((selfMapTwist.{0, 0} (ZMod 3) fW ΨW hwW).app ΛK) ≫
                  θW.hom.app ((etaleModuleInverseImage.{0, 0} (ZMod 3) fW).obj ΛK)) ≫
                (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 W0_obj).inv) := by
          rw [Category.assoc, Iso.inv_hom_id_assoc, ← F₂.map_comp_assoc, ← F₂.map_comp_assoc]
          congr 2
          rw [Category.assoc, ← hnat_θ]
          exact (F₁W.map_comp_assoc _ _ _).symm.trans
            ((congrArg (fun m => F₁W.map m ≫ _) hnat.symm).trans (F₁W.map_comp_assoc _ _ _))
        exact (congrArg (_ ≫ ·) heSingW0).trans
          (h0_eq.trans ((congrArg (· ≫ _) heSingW0.symm).trans
            (congrArg (eSingW.hom.f 0 ≫ ·) (HomologicalComplex.single_map_f_self _ 0 _).symm)))
      · have hz : IsZero (((F₂.mapCochainComplexPlus.obj (F₁W.mapCochainComplexPlus.obj K3W)).obj).X n) := by
          refine F₂.map_isZero (F₁W.map_isZero ((etaleModuleInverseImage.{0, 0} (ZMod 3) fW).map_isZero ?_))
          exact HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 ΛK n hn
        exact hz.eq_of_src _ _
    have hH0_deg : HomologicalComplex.homologyMap endoK3W.hom 0 ≫
          (HomologicalComplex.homologyMapIso eSingW 0).hom ≫
          (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 W0_obj).hom =
        (HomologicalComplex.homologyMapIso eSingW 0).hom ≫
          (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 W0_obj).hom ≫
          F₂.map (F₁W.map ((selfMapTwist.{0, 0} (ZMod 3) fW ΨW hwW).app ΛK) ≫
            θW.hom.app ((etaleModuleInverseImage.{0, 0} (ZMod 3) fW).obj ΛK)) := by
      have h1 := congrArg (fun m => HomologicalComplex.homologyMap m 0) hdeg0
      simp only [HomologicalComplex.homologyMap_comp] at h1
      have hnat_s := HomologicalComplex.singleObjHomologySelfIso_hom_naturality (ComplexShape.up ℤ) 0
        (F₂.map (F₁W.map ((selfMapTwist.{0, 0} (ZMod 3) fW ΨW hwW).app ΛK) ≫
          θW.hom.app ((etaleModuleInverseImage.{0, 0} (ZMod 3) fW).obj ΛK)))
      change HomologicalComplex.homologyMap endoK3W.hom 0 ≫
          HomologicalComplex.homologyMap eSingW.hom 0 ≫
          (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 W0_obj).hom = _
      rw [← Category.assoc, h1, Category.assoc]
      exact congrArg (HomologicalComplex.homologyMap eSingW.hom 0 ≫ ·) hnat_s
    have heTop_nat : F₂.map (F₁W.map ((selfMapTwist.{0, 0} (ZMod 3) fW ΨW hwW).app ΛK) ≫
          θW.hom.app ((etaleModuleInverseImage.{0, 0} (ZMod 3) fW).obj ΛK)) ≫ eTopW.hom =
        eTopW.hom ≫ (selfMapSectionsTwistEndo.{0, 0} (ZMod 3) fW ΨW hwW
          (selfMapTwist.{0, 0} (ZMod 3) fW ΨW hwW)).app ΛK := by
      have hn := (Sheaf.ΓNatIsoSheafSections _ _ (isTerminalEtaleMkId (Spec (.of K)))).hom.naturality
        (F₁W.map ((selfMapTwist.{0, 0} (ZMod 3) fW ΨW hwW).app ΛK) ≫
          θW.hom.app ((etaleModuleInverseImage.{0, 0} (ZMod 3) fW).obj ΛK))
      refine hn.trans (congrArg (eTopW.hom ≫ ·) ?_)
      change ((F₁W.map ((selfMapTwist.{0, 0} (ZMod 3) fW ΨW hwW).app ΛK)).hom.app
          (op (Scheme.Etale.mk (𝟙 (Spec (.of K))))) ≫
        (θW.hom.app ((etaleModuleInverseImage.{0, 0} (ZMod 3) fW).obj ΛK)).hom.app
          (op (Scheme.Etale.mk (𝟙 (Spec (.of K)))))) = _
      rw [etaleModuleDirectImageComp_hom_app_hom_app]
      rfl
    dsimp only [Iso.trans_hom]
    rw [reassoc_of% hH0_deg, heTop_nat]
    simp only [Category.assoc]
  have hhIsoW0_twist :
      HomologicalComplex.homologyMap imgEndo.τ₃ 0 ≫ hIsoW0.hom =
      hIsoW0.hom ≫ (selfMapSectionsTwistEndo.{0, 0} (ZMod 3) fW ΨW hwW
        (selfMapTwist.{0, 0} (ZMod 3) fW ΨW hwW)).app ΛK := by
    have hcomm3' : HomologicalComplex.homologyMap imgEndo.τ₃ 0 ≫ (e3 0).inv =
        (e3 0).inv ≫ (DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} (ZMod 3)) 0).map
          (Functor.derivedTwistEndo P F₁ F₂ θ ⟨SC.X₃, h₃⟩ (Functor.plusTwist P h₃ τ.τ₃)) :=
      (Iso.eq_inv_comp (e3 0)).mpr
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ (e3 0).inv) he3_comm.symm).trans
            ((Category.assoc _ _ _).trans
              ((congrArg (_ ≫ ·) (e3 0).hom_inv_id).trans (Category.comp_id _)))))
    have hmap_k3 := congrArg (DerivedCategory.homologyFunctor (ModuleCat.{1} (ZMod 3)) 0).map hisoToK3W_comm
    simp only [Functor.map_comp] at hmap_k3
    have hnat_fac := (DerivedCategory.homologyFunctorFactors (ModuleCat.{1} (ZMod 3)) 0).hom.naturality endoK3W.hom
    let mA := (DerivedCategory.homologyFunctor (ModuleCat.{1} (ZMod 3)) 0).map isoToK3W.hom
    let mB := (DerivedCategory.homologyFunctorFactors (ModuleCat.{1} (ZMod 3)) 0).hom.app
      (F₂.mapCochainComplexPlus.obj (F₁W.mapCochainComplexPlus.obj K3W)).obj
    let mC := (HomologicalComplex.homologyMapIso eSingW 0 ≪≫
      HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 W0_obj ≪≫ eTopW).hom
    have hfactor : hIsoW0.hom = (e3 0).inv ≫ mA ≫ mB ≫ mC := rfl
    have hstep1 : HomologicalComplex.homologyMap imgEndo.τ₃ 0 ≫ (e3 0).inv ≫ mA ≫ mB ≫ mC =
        (e3 0).inv ≫
          ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} (ZMod 3)) 0).map
            (Functor.derivedTwistEndo P F₁ F₂ θ ⟨SC.X₃, h₃⟩ (Functor.plusTwist P h₃ τ.τ₃)) ≫ mA) ≫
          mB ≫ mC :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ mA ≫ mB ≫ mC) hcomm3').trans
          ((Category.assoc _ _ _).trans (congrArg ((e3 0).inv ≫ ·) (Category.assoc _ _ _).symm)))
    have hstep2 : (e3 0).inv ≫
          ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} (ZMod 3)) 0).map
            (Functor.derivedTwistEndo P F₁ F₂ θ ⟨SC.X₃, h₃⟩ (Functor.plusTwist P h₃ τ.τ₃)) ≫ mA) ≫
          mB ≫ mC =
        (e3 0).inv ≫ mA ≫
          ((DerivedCategory.homologyFunctor (ModuleCat.{1} (ZMod 3)) 0).map
            (DerivedCategory.Q.map endoK3W.hom) ≫ mB) ≫ mC :=
      congrArg ((e3 0).inv ≫ ·)
        ((congrArg (· ≫ mB ≫ mC) hmap_k3).trans (Category.assoc _ _ _))
    have hstep3 : (e3 0).inv ≫ mA ≫
          ((DerivedCategory.homologyFunctor (ModuleCat.{1} (ZMod 3)) 0).map
            (DerivedCategory.Q.map endoK3W.hom) ≫ mB) ≫ mC =
        (e3 0).inv ≫ mA ≫ mB ≫ (HomologicalComplex.homologyMap endoK3W.hom 0 ≫ mC) :=
      congrArg ((e3 0).inv ≫ mA ≫ ·)
        ((congrArg (· ≫ mC) hnat_fac).trans (Category.assoc _ _ _))
    have hstep4 : (e3 0).inv ≫ mA ≫ mB ≫ (HomologicalComplex.homologyMap endoK3W.hom 0 ≫ mC) =
        ((e3 0).inv ≫ mA ≫ mB ≫ mC) ≫
          (selfMapSectionsTwistEndo.{0, 0} (ZMod 3) fW ΨW hwW
            (selfMapTwist.{0, 0} (ZMod 3) fW ΨW hwW)).app ΛK :=
      (congrArg ((e3 0).inv ≫ mA ≫ mB ≫ ·) hendoK3W_top).trans
        ((congrArg ((e3 0).inv ≫ mA ≫ ·) (Category.assoc mB mC _).symm).trans
          ((congrArg ((e3 0).inv ≫ ·) (Category.assoc mA (mB ≫ mC) _).symm).trans
            (Category.assoc (e3 0).inv (mA ≫ mB ≫ mC) _).symm))
    exact (congrArg (HomologicalComplex.homologyMap imgEndo.τ₃ 0 ≫ ·) hfactor).trans
      (hstep1.trans (hstep2.trans (hstep3.trans
        (hstep4.trans (congrArg (· ≫ _) hfactor.symm)))))
  let eW_S : EtaleSections fW ≃ S :=
    etaleSectionsEquivBoundaryClosedPoints gC jV iW hij hcl S hS
  let ΛK_val : ModuleCat.{1} (ZMod 3) := ΛK.obj.obj (op (Scheme.Etale.mk (𝟙 (Spec (.of K)))))
  have : ∀ y : EtaleSections fW, IsIso ((selfMapPointRestriction.{0, 0} (ZMod 3) fW y).app ΛK) :=
    fun y => isIso_selfMapPointRestriction_app (ZMod 3) fW y ΛK
  let eΛK_val : ΛK_val ≃ₗ[ZMod 3] ZMod 3 := by
    let e1' := ((smallEtaleConstantSheafIsoLocallyConstantMapsModule.{0, 0} (ZMod 3) (Spec (.of K))
      (ModuleCat.of (ZMod 3) (ULift.{1} (ZMod 3)))).hom.hom.app (op (Scheme.Etale.mk (𝟙 (Spec (.of K))))))
    haveI : IsIso e1' := inferInstance
    let e2' : LocallyConstant (Spec (.of K)) (ULift.{1} (ZMod 3)) ≃ₗ[ZMod 3] ZMod 3 :=
      { toFun := fun f => (f default).down
        invFun := fun c => LocallyConstant.const _ (ULift.up c)
        left_inv := fun f => LocallyConstant.ext fun x => by
          rw [Subsingleton.elim x default]; rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact (asIso e1').toLinearEquiv.trans e2'
  let toFunS : (selfMapSections.{0, 0} (ZMod 3) fW (pullbackTop fW)).obj ΛK →ₗ[ZMod 3] (S → ZMod 3) :=
    LinearMap.pi fun s =>
      eΛK_val.toLinearMap.comp
        ((asIso ((selfMapPointRestriction.{0, 0} (ZMod 3) fW (eW_S.symm s)).app ΛK)).inv.hom.comp
          ((selfMapBlockRestriction.{0, 0} (ZMod 3) fW (eW_S.symm s)).app ΛK).hom)
  have htoFunS_bij : Function.Bijective toFunS := by
    let eTopW' : (selfMapSections.{0, 0} (ZMod 3) fW (pullbackTop fW)).obj ΛK ≃ₗ[ZMod 3]
        ((etaleModuleInverseImage.{0, 0} (ZMod 3) fW).obj ΛK).obj.obj (op (Scheme.Etale.mk (𝟙 W))) :=
      (asIso (((etaleModuleInverseImage.{0, 0} (ZMod 3) fW).obj ΛK).obj.map
        ((isTerminalPullbackTop fW).uniqueUpToIso (isTerminalEtaleMkId W)).inv.op)).toLinearEquiv
    have hcomp_eq : ∀ x (s : S), toFunS x s =
        eΛK_val ((asIso ((selfMapPointRestriction.{0, 0} (ZMod 3) fW (eW_S.symm s)).app ΛK)).inv.hom
          (etaleSectionsLinearEquiv (ZMod 3) fW ((etaleModuleInverseImage.{0, 0} (ZMod 3) fW).obj ΛK)
            (eTopW' x) (eW_S.symm s))) := fun x s => by
      have hm : etaleSectionToTop fW (eW_S.symm s) ≫
          ((isTerminalPullbackTop fW).uniqueUpToIso (isTerminalEtaleMkId W)).inv =
          toPullbackTop fW (etaleSectionObj fW (eW_S.symm s)) :=
        (isTerminalPullbackTop fW).hom_ext _ _
      change eΛK_val ((asIso ((selfMapPointRestriction.{0, 0} (ZMod 3) fW (eW_S.symm s)).app ΛK)).inv.hom
        ((((etaleModuleInverseImage.{0, 0} (ZMod 3) fW).obj ΛK).obj.map
          (toPullbackTop fW (etaleSectionObj fW (eW_S.symm s))).op).hom x)) = _
      rw [← hm, op_comp, Functor.map_comp]
      rfl
    let ePi : ((y : EtaleSections fW) →
          ((etaleModuleInverseImage.{0, 0} (ZMod 3) fW).obj ΛK).obj.obj (op (etaleSectionObj fW y))) ≃ₗ[ZMod 3]
        (S → ZMod 3) :=
      (LinearEquiv.piCongrLeft' (ZMod 3) _ eW_S).trans
        (LinearEquiv.piCongrRight fun s =>
          (asIso ((selfMapPointRestriction.{0, 0} (ZMod 3) fW (eW_S.symm s)).app ΛK)).symm.toLinearEquiv.trans
            eΛK_val)
    have hEq : (toFunS : _ → _) = ePi ∘ etaleSectionsLinearEquiv (ZMod 3) fW _ ∘ eTopW' := by
      funext x s
      exact hcomp_eq x s
    rw [hEq]
    exact ePi.bijective.comp ((etaleSectionsLinearEquiv (ZMod 3) fW _).bijective.comp eTopW'.bijective)
  let ePullbackS : (selfMapSections.{0, 0} (ZMod 3) fW (pullbackTop fW)).obj ΛK ≃ₗ[ZMod 3] (S → ZMod 3) :=
    LinearEquiv.ofBijective toFunS htoFunS_bij
  have hePullbackS_twist : ∀ x,
      ePullbackS (((selfMapSectionsTwistEndo.{0, 0} (ZMod 3) fW ΨW hwW
        (selfMapTwist.{0, 0} (ZMod 3) fW ΨW hwW)).app ΛK).hom x) =
      T_S (ePullbackS x) := fun x => by
    funext s
    let y : EtaleSections fW := eW_S.symm s
    let y₂ : EtaleSections fW := ⟨y.1 ≫ ΨW, by rw [Category.assoc, hwW, y.2]⟩
    have hy₂_eq : eW_S y₂ = ⟨⟨Ψ.hom.base s.1.1, (Stacks.Zeta.closedPointPerm Ψ s.1).2⟩, hS_Ψ s⟩ := by
      apply Subtype.ext; apply Subtype.ext
      have h1 := etaleSectionsEquivBoundaryClosedPoints_map gC jV iW hij hcl S hS Ψ.hom hΨ ΨW hΨW y
      change (eW_S y₂).1.1 = Ψ.hom.base s.1.1
      rw [h1, Equiv.apply_symm_apply]
    have hsymm : eW_S.symm ⟨⟨Ψ.hom.base s.1.1, (Stacks.Zeta.closedPointPerm Ψ s.1).2⟩, hS_Ψ s⟩ = y₂ := by
      rw [← hy₂_eq, Equiv.symm_apply_apply]
    change eΛK_val ((asIso ((selfMapPointRestriction.{0, 0} (ZMod 3) fW y).app ΛK)).inv.hom
      (((selfMapSectionsTwistEndo.{0, 0} (ZMod 3) fW ΨW hwW
          (selfMapTwist.{0, 0} (ZMod 3) fW ΨW hwW) ≫
        selfMapBlockRestriction.{0, 0} (ZMod 3) fW y).app ΛK).hom x)) =
      eΛK_val ((asIso ((selfMapPointRestriction.{0, 0} (ZMod 3) fW (eW_S.symm _)).app ΛK)).inv.hom
        (((selfMapBlockRestriction.{0, 0} (ZMod 3) fW (eW_S.symm _)).app ΛK).hom x))
    rw [hsymm]
    congr 1
    have hperm := congrArg (fun nt => nt.app ΛK)
      (selfMapSectionsTwistEndo_comp_selfMapBlockRestriction (ZMod 3) fW ΨW hwW
        (selfMapTwist.{0, 0} (ZMod 3) fW ΨW hwW) (y := y) (y₂ := y₂) rfl)
    have hpt := congrArg (fun nt => nt.app ΛK)
      (selfMapPointRestriction_comp_selfMapPointTwist_general (ZMod 3) fW ΨW hwW (y := y) (y₂ := y₂) rfl)
    dsimp only [NatTrans.comp_app] at hperm hpt
    have hinv : (selfMapPointTwist.{0, 0} (ZMod 3) fW ΨW
          (selfMapTwist.{0, 0} (ZMod 3) fW ΨW hwW) (y := y) (y₂ := y₂) rfl).app ΛK ≫
        (asIso ((selfMapPointRestriction.{0, 0} (ZMod 3) fW y).app ΛK)).inv =
      (asIso ((selfMapPointRestriction.{0, 0} (ZMod 3) fW y₂).app ΛK)).inv := by
      rw [Iso.comp_inv_eq, Iso.eq_inv_comp, asIso_hom, asIso_hom, hpt]
    have hfin := congrArg (fun m => (m ≫ (asIso ((selfMapPointRestriction.{0, 0} (ZMod 3) fW y).app ΛK)).inv).hom x) hperm
    simp only [Category.assoc, hinv] at hfin
    exact hfin
  let e3_S : imgSC.X₃.homology 0 ≃ₗ[ZMod 3] (S → ZMod 3) :=
    hIsoW0.toLinearEquiv.trans ePullbackS
  have he3_S_twist : ∀ x, e3_S ((HomologicalComplex.homologyMap imgEndo.τ₃ 0).hom x) = T_S (e3_S x) := by
    intro x
    change ePullbackS (hIsoW0.hom ((HomologicalComplex.homologyMap imgEndo.τ₃ 0).hom x)) =
      T_S (ePullbackS (hIsoW0.hom x))
    rw [← hePullbackS_twist]
    exact congrArg ePullbackS (ConcreteCategory.congr_hom hhIsoW0_twist x)
  -- Part C: Prove `range (e3_S ∘ imgSC.g 0) = range (constPointMapMod3 S)`!
  have hrange_g0 :
      LinearMap.range (e3_S.toLinearMap.comp (HomologicalComplex.homologyMap imgSC.g 0).hom) =
        LinearMap.range (constPointMapMod3 S) := by
    have hdim_X2_0 : Module.finrank (ZMod 3) (imgSC.X₂.homology 0) = 1 := by
      let eH0C : (DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} (ZMod 3)) 0).obj
            (selfMapCohomology.{0, 0} (ZMod 3) gC C₀) ≅
            (etaleModuleGlobalSections.{0, 0} (ZMod 3) C).obj
              ((etaleModuleInverseImage.{0, 0} (ZMod 3) gC).obj ΛK) :=
        selfMapCohomologySingleIso.{0, 0} (ZMod 3) gC ΛK 0 ≪≫
          ((Stacks.DerivedIndexing.rightDerivedIso
              (etaleModuleGlobalSections.{0, 0} (ZMod 3) C) 0).symm ≪≫
            (etaleModuleGlobalSections.{0, 0} (ZMod 3) C).rightDerivedZeroIsoSelf).app _
      have : ConnectedSpace C := inferInstance
      let eLC : (etaleModuleGlobalSections.{0, 0} (ZMod 3) C).obj
            ((etaleModuleInverseImage.{0, 0} (ZMod 3) gC).obj ΛK) ≅
          ModuleCat.of (ZMod 3) (LocallyConstant C (ULift.{1} (ZMod 3))) :=
        (etaleModuleGlobalSections.{0, 0} (ZMod 3) C).mapIso
            (inverseImageEtaleModuleConstantSheafIso.{0, 0} (ZMod 3) _ gC ≪≫
              smallEtaleConstantSheafIsoLocallyConstantMapsModule.{0, 0} (ZMod 3) C _) ≪≫
          (Sheaf.ΓNatIsoSheafSections _ _ (isTerminalEtaleMkId C)).app _
      let eConst : LocallyConstant C (ULift.{1} (ZMod 3)) ≃ₗ[ZMod 3] ZMod 3 :=
        { toFun := fun f => (f (Classical.arbitrary C)).down
          invFun := fun c => LocallyConstant.const _ (ULift.up c)
          left_inv := fun f => LocallyConstant.ext fun x =>
            f.apply_eq_of_isPreconnected isPreconnected_univ (Set.mem_univ x) (Set.mem_univ _)
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have eTot : imgSC.X₂.homology 0 ≃ₗ[ZMod 3] ZMod 3 :=
        (e2_0.symm ≪≫ eH0C ≪≫ eLC).toLinearEquiv.trans eConst
      rw [eTot.finrank_eq, Module.finrank_self]
    have hconst_mem : LinearMap.range (constPointMapMod3 S) ≤
        LinearMap.range (e3_S.toLinearMap.comp (HomologicalComplex.homologyMap imgSC.g 0).hom) := by
      rintro _ ⟨c, rfl⟩
      let m₂ : F₂.mapCochainComplexPlus.obj (F₁.mapCochainComplexPlus.obj ⟨SC.X₂, h₂⟩) ⟶
          F₂.mapCochainComplexPlus.obj (F₁.mapCochainComplexPlus.obj ⟨Rs.T.X₂, Rs.plus₂⟩) :=
        ObjectProperty.homMk ((F₂.mapHomologicalComplex _).map ((F₁.mapHomologicalComplex _).map Rs.ψ.τ₂))
      let m₃ : F₂.mapCochainComplexPlus.obj (F₁.mapCochainComplexPlus.obj ⟨SC.X₃, h₃⟩) ⟶
          F₂.mapCochainComplexPlus.obj (F₁.mapCochainComplexPlus.obj ⟨Rs.T.X₃, Rs.plus₃⟩) :=
        ObjectProperty.homMk ((F₂.mapHomologicalComplex _).map ((F₁.mapHomologicalComplex _).map Rs.ψ.τ₃))
      have htc_R3 : DerivedCategory.Q.map m₃.hom =
          DerivedCategory.Plus.ι.map (Functor.twistComparison F₁ F₂ ⟨SC.X₃, h₃⟩) ≫
            (Rs.iso₃ F₁ F₂ h₃).hom := by
        have := Functor.isIso_twistComparison F₁ F₂ ⟨Rs.T.X₃, Rs.plus₃⟩ Rs.injective₃
        have hnat := Functor.twistComparison_naturality F₁ F₂
          (ObjectProperty.homMk Rs.ψ.τ₃ : ⟨SC.X₃, h₃⟩ ⟶ ⟨Rs.T.X₃, Rs.plus₃⟩)
        have h1 : DerivedCategory.Plus.Q.map m₃ =
            Functor.twistComparison F₁ F₂ ⟨SC.X₃, h₃⟩ ≫
              F₂.rightDerivedFunctorPlus.map (F₁.rightDerivedFunctorPlus.map
                (DerivedCategory.Plus.Q.map
                  (ObjectProperty.homMk Rs.ψ.τ₃ : ⟨SC.X₃, h₃⟩ ⟶ ⟨Rs.T.X₃, Rs.plus₃⟩))) ≫
              CategoryTheory.inv (Functor.twistComparison F₁ F₂ ⟨Rs.T.X₃, Rs.plus₃⟩) :=
          (Category.comp_id _).symm.trans
            ((congrArg (DerivedCategory.Plus.Q.map m₃ ≫ ·)
              (IsIso.hom_inv_id (Functor.twistComparison F₁ F₂ ⟨Rs.T.X₃, Rs.plus₃⟩)).symm).trans
              ((Category.assoc _ _ _).symm.trans
                ((congrArg (· ≫ CategoryTheory.inv (Functor.twistComparison F₁ F₂ ⟨Rs.T.X₃, Rs.plus₃⟩)) hnat).trans
                  (Category.assoc _ _ _))))
        exact (congrArg DerivedCategory.Plus.ι.map h1).trans (DerivedCategory.Plus.ι.map_comp _ _)
      have htc_rG : DerivedCategory.Q.map (F₂.mapCochainComplexPlus.map
            (F₁.mapCochainComplexPlus.map (G.mapCochainComplexPlus.map ψW))).hom =
          DerivedCategory.Plus.ι.map (Functor.twistComparison F₁ F₂ ⟨SC.X₃, h₃⟩) ≫ rG.hom := by
        have := Functor.isIso_twistComparison F₁ F₂ (G.mapCochainComplexPlus.obj TW) hinjG
        have hnat := Functor.twistComparison_naturality F₁ F₂ (G.mapCochainComplexPlus.map ψW)
        have h1 : DerivedCategory.Plus.Q.map (F₂.mapCochainComplexPlus.map
              (F₁.mapCochainComplexPlus.map (G.mapCochainComplexPlus.map ψW))) =
            Functor.twistComparison F₁ F₂ (G.mapCochainComplexPlus.obj K3W) ≫
              F₂.rightDerivedFunctorPlus.map (F₁.rightDerivedFunctorPlus.map
                (DerivedCategory.Plus.Q.map (G.mapCochainComplexPlus.map ψW))) ≫
              CategoryTheory.inv (Functor.twistComparison F₁ F₂ (G.mapCochainComplexPlus.obj TW)) :=
          (Category.comp_id _).symm.trans
            ((congrArg (DerivedCategory.Plus.Q.map _ ≫ ·)
              (IsIso.hom_inv_id (Functor.twistComparison F₁ F₂ (G.mapCochainComplexPlus.obj TW))).symm).trans
              ((Category.assoc _ _ _).symm.trans
                ((congrArg (· ≫ CategoryTheory.inv (Functor.twistComparison F₁ F₂ (G.mapCochainComplexPlus.obj TW))) hnat).trans
                  (Category.assoc _ _ _))))
        exact (congrArg DerivedCategory.Plus.ι.map h1).trans (DerivedCategory.Plus.ι.map_comp _ _)
      have hQ_m3_iso : DerivedCategory.Q.map m₃.hom ≫ (Rs.iso₃ F₁ F₂ h₃).inv ≫ isoToK3W.hom =
          DerivedCategory.Q.map ((NatIso.mapHomologicalComplex (Functor.isoWhiskerRight γ F₂) _).hom.app K3W.obj) := by
        have hnat_γ : (F₂.mapCochainComplexPlus.map (F₁.mapCochainComplexPlus.map
              (G.mapCochainComplexPlus.map ψW))).hom ≫
            (NatIso.mapHomologicalComplex (Functor.isoWhiskerRight γ F₂) _).hom.app TW.obj =
          (NatIso.mapHomologicalComplex (Functor.isoWhiskerRight γ F₂) _).hom.app K3W.obj ≫
            (F₂.mapCochainComplexPlus.map (F₁W.mapCochainComplexPlus.map ψW)).hom :=
          (NatIso.mapHomologicalComplex (Functor.isoWhiskerRight γ F₂) _).hom.naturality ψW.hom
        have hnat_γQ := congrArg DerivedCategory.Q.map hnat_γ
        simp only [DerivedCategory.Q.map_comp] at hnat_γQ
        let invW := (asIso (DerivedCategory.Q.map
          (F₂.mapCochainComplexPlus.map (F₁W.mapCochainComplexPlus.map ψW)).hom)).inv
        have hstep1 : DerivedCategory.Q.map m₃.hom ≫ (Rs.iso₃ F₁ F₂ h₃).inv ≫ isoToK3W.hom =
            DerivedCategory.Plus.ι.map (Functor.twistComparison F₁ F₂ ⟨SC.X₃, h₃⟩) ≫ isoToK3W.hom :=
          (congrArg (· ≫ (Rs.iso₃ F₁ F₂ h₃).inv ≫ isoToK3W.hom) htc_R3).trans
            ((Category.assoc _ _ _).trans
              (congrArg (DerivedCategory.Plus.ι.map (Functor.twistComparison F₁ F₂ ⟨SC.X₃, h₃⟩) ≫ ·)
                ((Category.assoc _ _ _).symm.trans
                  ((congrArg (· ≫ isoToK3W.hom) (Rs.iso₃ F₁ F₂ h₃).hom_inv_id).trans
                    (Category.id_comp _)))))
        have hstep2 : DerivedCategory.Plus.ι.map (Functor.twistComparison F₁ F₂ ⟨SC.X₃, h₃⟩) ≫ isoToK3W.hom =
            (DerivedCategory.Plus.ι.map (Functor.twistComparison F₁ F₂ ⟨SC.X₃, h₃⟩) ≫ rG.hom) ≫
              isoRes.hom ≫ invW :=
          (Category.assoc _ _ _).symm
        have hstep3 : (DerivedCategory.Plus.ι.map (Functor.twistComparison F₁ F₂ ⟨SC.X₃, h₃⟩) ≫ rG.hom) ≫
              isoRes.hom ≫ invW =
            DerivedCategory.Q.map ((NatIso.mapHomologicalComplex (Functor.isoWhiskerRight γ F₂) _).hom.app K3W.obj) :=
          (congrArg (· ≫ isoRes.hom ≫ invW) htc_rG.symm).trans
            ((Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ invW) hnat_γQ).trans
                ((Category.assoc _ _ _).trans
                  ((congrArg (_ ≫ ·) (asIso (DerivedCategory.Q.map
                    (F₂.mapCochainComplexPlus.map (F₁W.mapCochainComplexPlus.map ψW)).hom)).hom_inv_id).trans
                    (Category.comp_id _)))))
        exact hstep1.trans (hstep2.trans hstep3)
      have hsq_g : (F₂.mapHomologicalComplex _).map ((F₁.mapHomologicalComplex _).map SC.g) ≫ m₃.hom =
          m₂.hom ≫ imgSC.g := by
        change (F₂.mapHomologicalComplex _).map ((F₁.mapHomologicalComplex _).map SC.g) ≫
            (F₂.mapHomologicalComplex _).map ((F₁.mapHomologicalComplex _).map Rs.ψ.τ₃) =
          (F₂.mapHomologicalComplex _).map ((F₁.mapHomologicalComplex _).map Rs.ψ.τ₂) ≫
            (F₂.mapHomologicalComplex _).map ((F₁.mapHomologicalComplex _).map Rs.T.g)
        rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, Rs.ψ.comm₂₃]
      let C0_obj : ModuleCat.{1} (ZMod 3) :=
        F₂.obj (F₁.obj ((etaleModuleInverseImage.{0, 0} (ZMod 3) gC).obj ΛK))
      let eSingC : (F₂.mapCochainComplexPlus.obj (F₁.mapCochainComplexPlus.obj ⟨SC.X₂, h₂⟩)).obj ≅
          (HomologicalComplex.single (ModuleCat.{1} (ZMod 3)) (ComplexShape.up ℤ) 0).obj C0_obj :=
        (F₂.mapHomologicalComplex _).mapIso
          ((F₁.mapHomologicalComplex _).mapIso
            ((HomologicalComplex.singleMapHomologicalComplex
              (etaleModuleInverseImage.{0, 0} (ZMod 3) gC) (ComplexShape.up ℤ) 0).app ΛK) ≪≫
            (HomologicalComplex.singleMapHomologicalComplex F₁ (ComplexShape.up ℤ) 0).app _) ≪≫
          (HomologicalComplex.singleMapHomologicalComplex F₂ (ComplexShape.up ℤ) 0).app _
      let eTopC : F₂.obj ΛK ≅ ΛK_val :=
        (Sheaf.ΓNatIsoSheafSections _ _ (isTerminalEtaleMkId (Spec (.of K)))).app ΛK
      let uC : ΛK ⟶ F₁.obj ((etaleModuleInverseImage.{0, 0} (ZMod 3) gC).obj ΛK) :=
        (etaleModuleInverseImageAdj.{0, 0} (ZMod 3) gC).unit.app ΛK
      let z₂ : imgSC.X₂.homology 0 :=
        (HomologicalComplex.homologyMap m₂.hom 0)
          ((HomologicalComplex.homologyMapIso eSingC 0).inv
            ((HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 C0_obj).inv
              (F₂.map uC (eTopC.inv (eΛK_val.symm c)))))
      refine ⟨z₂, ?_⟩
      have hcomm_H0 : HomologicalComplex.homologyMap m₃.hom 0 ≫ hIsoW0.hom =
          HomologicalComplex.homologyMap
              ((NatIso.mapHomologicalComplex (Functor.isoWhiskerRight γ F₂) _).hom.app K3W.obj) 0 ≫
            (HomologicalComplex.homologyMapIso eSingW 0 ≪≫
              HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 W0_obj ≪≫ eTopW).hom := by
        have hQ0 := congrArg (DerivedCategory.homologyFunctor (ModuleCat.{1} (ZMod 3)) 0).map hQ_m3_iso
        simp only [Functor.map_comp] at hQ0
        have hn1 := (DerivedCategory.homologyFunctorFactors (ModuleCat.{1} (ZMod 3)) 0).hom.naturality m₃.hom
        have hn2 := (DerivedCategory.homologyFunctorFactors (ModuleCat.{1} (ZMod 3)) 0).hom.naturality
          ((NatIso.mapHomologicalComplex (Functor.isoWhiskerRight γ F₂) _).hom.app K3W.obj)
        let H0 := DerivedCategory.homologyFunctor (ModuleCat.{1} (ZMod 3)) 0
        let fac := DerivedCategory.homologyFunctorFactors (ModuleCat.{1} (ZMod 3)) 0
        let mC_W := (HomologicalComplex.homologyMapIso eSingW 0 ≪≫
          HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 W0_obj ≪≫ eTopW).hom
        have h2 : HomologicalComplex.homologyMap m₃.hom 0 ≫ (e3 0).inv =
            fac.inv.app (F₂.mapCochainComplexPlus.obj (F₁.mapCochainComplexPlus.obj ⟨SC.X₃, h₃⟩)).obj ≫
              H0.map (DerivedCategory.Q.map m₃.hom) ≫ H0.map (Rs.iso₃ F₁ F₂ h₃).inv := by
          have h2a : HomologicalComplex.homologyMap m₃.hom 0 ≫ fac.inv.app imgSC.X₃ =
              fac.inv.app _ ≫ H0.map (DerivedCategory.Q.map m₃.hom) :=
            (Iso.eq_inv_comp (fac.app _)).mpr
              ((Category.assoc _ _ _).symm.trans
                ((congrArg (· ≫ fac.inv.app imgSC.X₃) hn1.symm).trans
                  ((Category.assoc _ _ _).trans
                    ((congrArg (_ ≫ ·) (fac.app imgSC.X₃).hom_inv_id).trans (Category.comp_id _)))))
          exact (Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ H0.map (Rs.iso₃ F₁ F₂ h₃).inv) h2a).trans (Category.assoc _ _ _))
        have h_mid : HomologicalComplex.homologyMap m₃.hom 0 ≫ (e3 0).inv ≫
              H0.map isoToK3W.hom ≫ fac.hom.app _ =
            HomologicalComplex.homologyMap
              ((NatIso.mapHomologicalComplex (Functor.isoWhiskerRight γ F₂) _).hom.app K3W.obj) 0 := by
          have hstepA : HomologicalComplex.homologyMap m₃.hom 0 ≫ (e3 0).inv ≫
                H0.map isoToK3W.hom ≫ fac.hom.app _ =
              fac.inv.app _ ≫ (H0.map (DerivedCategory.Q.map m₃.hom) ≫
                H0.map (Rs.iso₃ F₁ F₂ h₃).inv ≫ H0.map isoToK3W.hom) ≫ fac.hom.app _ :=
            (Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ H0.map isoToK3W.hom ≫ fac.hom.app _) h2).trans
                ((Category.assoc _ _ _).trans
                  (congrArg (fac.inv.app _ ≫ ·)
                    ((Category.assoc _ _ _).trans
                      ((congrArg (H0.map (DerivedCategory.Q.map m₃.hom) ≫ ·)
                        (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm)))))
          have hstepB : fac.inv.app _ ≫ (H0.map (DerivedCategory.Q.map m₃.hom) ≫
                H0.map (Rs.iso₃ F₁ F₂ h₃).inv ≫ H0.map isoToK3W.hom) ≫ fac.hom.app _ =
              HomologicalComplex.homologyMap
                ((NatIso.mapHomologicalComplex (Functor.isoWhiskerRight γ F₂) _).hom.app K3W.obj) 0 :=
            (congrArg (fun x => fac.inv.app _ ≫ x ≫ fac.hom.app _) hQ0).trans
              ((congrArg (fac.inv.app _ ≫ ·) hn2).trans
                ((Category.assoc _ _ _).symm.trans
                  ((congrArg (· ≫ _) (fac.app _).inv_hom_id).trans (Category.id_comp _))))
          exact hstepA.trans hstepB
        -- Directly associate `hIsoW0.hom = (e3 0).inv ≫ H0.map isoToK3W.hom ≫ fac.hom.app _ ≫ mC_W`!
        have hfacW0' : HomologicalComplex.homologyMap m₃.hom 0 ≫ hIsoW0.hom =
            (HomologicalComplex.homologyMap m₃.hom 0 ≫ (e3 0).inv ≫
              H0.map isoToK3W.hom ≫ fac.hom.app _) ≫ mC_W :=
          (congrArg (HomologicalComplex.homologyMap m₃.hom 0 ≫ (e3 0).inv ≫ H0.map isoToK3W.hom ≫ ·)
              rfl).trans
            ((congrArg (HomologicalComplex.homologyMap m₃.hom 0 ≫ (e3 0).inv ≫ ·)
              (Category.assoc _ _ _).symm).trans
              ((congrArg (HomologicalComplex.homologyMap m₃.hom 0 ≫ ·)
                (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm))
        exact hfacW0'.trans (congrArg (· ≫ mC_W) h_mid)
      have hg_deg0 : eSingC.inv ≫
          (F₂.mapHomologicalComplex _).map ((F₁.mapHomologicalComplex _).map SC.g) ≫
          ((NatIso.mapHomologicalComplex (Functor.isoWhiskerRight γ F₂) _).hom.app K3W.obj) ≫
          eSingW.hom =
        (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).map
          (F₂.map (F₁.map ((selfMapRestriction.{0, 0} (ZMod 3) gC iW fW rfl).app ΛK) ≫
            γ.hom.app ((etaleModuleInverseImage.{0, 0} (ZMod 3) fW).obj ΛK))) := by
        apply HomologicalComplex.hom_ext
        intro n
        by_cases hn : n = 0
        · subst hn
          let s0 := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 ΛK
          have heSingC_inv0 : eSingC.inv.f 0 =
              (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 C0_obj).hom ≫
                F₂.map (F₁.map ((etaleModuleInverseImage.{0, 0} (ZMod 3) gC).map s0.inv)) := by
            have hb1 : ((HomologicalComplex.singleMapHomologicalComplex
                (etaleModuleInverseImage.{0, 0} (ZMod 3) gC) (ComplexShape.up ℤ) 0).inv.app ΛK).f 0 =
                (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _).hom ≫
                  (etaleModuleInverseImage.{0, 0} (ZMod 3) gC).map s0.inv :=
              HomologicalComplex.singleMapHomologicalComplex_inv_app_self _ _ 0 ΛK
            have hb2 : ((HomologicalComplex.singleMapHomologicalComplex F₁ (ComplexShape.up ℤ) 0).inv.app
                ((etaleModuleInverseImage.{0, 0} (ZMod 3) gC).obj ΛK)).f 0 =
                (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _).hom ≫
                  F₁.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _).inv :=
              HomologicalComplex.singleMapHomologicalComplex_inv_app_self F₁ _ 0 _
            have hb3 : ((HomologicalComplex.singleMapHomologicalComplex F₂ (ComplexShape.up ℤ) 0).inv.app
                (F₁.obj ((etaleModuleInverseImage.{0, 0} (ZMod 3) gC).obj ΛK))).f 0 =
                (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 C0_obj).hom ≫
                  F₂.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _).inv :=
              HomologicalComplex.singleMapHomologicalComplex_inv_app_self F₂ _ 0 _
            change ((HomologicalComplex.singleMapHomologicalComplex F₂ (ComplexShape.up ℤ) 0).inv.app _).f 0 ≫
                F₂.map (((HomologicalComplex.singleMapHomologicalComplex F₁ (ComplexShape.up ℤ) 0).inv.app _).f 0 ≫
                  F₁.map (((HomologicalComplex.singleMapHomologicalComplex
                    (etaleModuleInverseImage.{0, 0} (ZMod 3) gC) (ComplexShape.up ℤ) 0).inv.app ΛK).f 0)) = _
            rw [hb1, hb2, hb3]
            have hc1 : F₁.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _).inv ≫
                  F₁.map ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _).hom ≫
                    (etaleModuleInverseImage.{0, 0} (ZMod 3) gC).map s0.inv) =
                F₁.map ((etaleModuleInverseImage.{0, 0} (ZMod 3) gC).map s0.inv) := by
              rw [← F₁.map_comp, Iso.inv_hom_id_assoc]
            have hc2 : F₂.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _).inv ≫
                  F₂.map ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _).hom ≫
                    F₁.map ((etaleModuleInverseImage.{0, 0} (ZMod 3) gC).map s0.inv)) =
                F₂.map (F₁.map ((etaleModuleInverseImage.{0, 0} (ZMod 3) gC).map s0.inv)) := by
              rw [← F₂.map_comp, Iso.inv_hom_id_assoc]
            exact (Category.assoc _ _ _).trans
              (congrArg ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 C0_obj).hom ≫ ·)
                ((congrArg (F₂.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _).inv ≫ F₂.map ·)
                  ((Category.assoc _ _ _).trans
                    (congrArg ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _).hom ≫ ·) hc1))).trans hc2))
          have heSingW_hom0 : eSingW.hom.f 0 =
              F₂.map (F₁W.map ((etaleModuleInverseImage.{0, 0} (ZMod 3) fW).map s0.hom)) ≫
                (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 W0_obj).inv := by
            have ha1 : ((HomologicalComplex.singleMapHomologicalComplex
                (etaleModuleInverseImage.{0, 0} (ZMod 3) fW) (ComplexShape.up ℤ) 0).hom.app ΛK).f 0 =
                (etaleModuleInverseImage.{0, 0} (ZMod 3) fW).map s0.hom ≫
                  (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _).inv :=
              HomologicalComplex.singleMapHomologicalComplex_hom_app_self _ _ 0 ΛK
            have ha2 : ((HomologicalComplex.singleMapHomologicalComplex F₁W (ComplexShape.up ℤ) 0).hom.app
                ((etaleModuleInverseImage.{0, 0} (ZMod 3) fW).obj ΛK)).f 0 =
                F₁W.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _).hom ≫
                  (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _).inv :=
              HomologicalComplex.singleMapHomologicalComplex_hom_app_self F₁W _ 0 _
            have ha3 : ((HomologicalComplex.singleMapHomologicalComplex F₂ (ComplexShape.up ℤ) 0).hom.app
                (F₁W.obj ((etaleModuleInverseImage.{0, 0} (ZMod 3) fW).obj ΛK))).f 0 =
                F₂.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _).hom ≫
                  (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 W0_obj).inv :=
              HomologicalComplex.singleMapHomologicalComplex_hom_app_self F₂ _ 0 _
            change F₂.map (F₁W.map (((HomologicalComplex.singleMapHomologicalComplex
                (etaleModuleInverseImage.{0, 0} (ZMod 3) fW) (ComplexShape.up ℤ) 0).hom.app ΛK).f 0) ≫
                ((HomologicalComplex.singleMapHomologicalComplex F₁W (ComplexShape.up ℤ) 0).hom.app _).f 0) ≫
                ((HomologicalComplex.singleMapHomologicalComplex F₂ (ComplexShape.up ℤ) 0).hom.app _).f 0 = _
            rw [ha1, ha2, ha3]
            have hc1 : F₁W.map ((etaleModuleInverseImage.{0, 0} (ZMod 3) fW).map s0.hom ≫
                  (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _).inv) ≫
                F₁W.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _).hom ≫
                (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _).inv =
                F₁W.map ((etaleModuleInverseImage.{0, 0} (ZMod 3) fW).map s0.hom) ≫
                (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _).inv := by
              rw [← Category.assoc, ← F₁W.map_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
            rw [hc1, ← Category.assoc, ← F₂.map_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
          have hnat_r := (selfMapRestriction.{0, 0} (ZMod 3) gC iW fW rfl).naturality s0.inv
          have hinner : F₁.map ((etaleModuleInverseImage.{0, 0} (ZMod 3) gC).map s0.inv) ≫
                F₁.map ((selfMapRestriction.{0, 0} (ZMod 3) gC iW fW rfl).app
                  (((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj ΛK).X 0)) ≫
                γ.hom.app ((etaleModuleInverseImage.{0, 0} (ZMod 3) fW).obj
                  (((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj ΛK).X 0)) ≫
                F₁W.map ((etaleModuleInverseImage.{0, 0} (ZMod 3) fW).map s0.hom) =
              F₁.map ((selfMapRestriction.{0, 0} (ZMod 3) gC iW fW rfl).app ΛK) ≫
                γ.hom.app ((etaleModuleInverseImage.{0, 0} (ZMod 3) fW).obj ΛK) := by
            have hc : F₁.map (G.map ((etaleModuleInverseImage.{0, 0} (ZMod 3) fW).map s0.inv)) ≫
                  γ.hom.app _ ≫ F₁W.map ((etaleModuleInverseImage.{0, 0} (ZMod 3) fW).map s0.hom) =
                γ.hom.app ((etaleModuleInverseImage.{0, 0} (ZMod 3) fW).obj ΛK) := by
              have hn := γ.hom.naturality ((etaleModuleInverseImage.{0, 0} (ZMod 3) fW).map s0.inv)
              rw [reassoc_of% hn, ← F₁W.map_comp, ← (etaleModuleInverseImage.{0, 0} (ZMod 3) fW).map_comp,
                Iso.inv_hom_id, (etaleModuleInverseImage.{0, 0} (ZMod 3) fW).map_id, F₁W.map_id, Category.comp_id]
            rw [← F₁.map_comp_assoc, hnat_r, F₁.map_comp_assoc]
            exact congrArg (F₁.map ((selfMapRestriction.{0, 0} (ZMod 3) gC iW fW rfl).app ΛK) ≫ ·) hc
          have hLHS_f : (eSingC.inv ≫
              (F₂.mapHomologicalComplex _).map ((F₁.mapHomologicalComplex _).map SC.g) ≫
              ((NatIso.mapHomologicalComplex (Functor.isoWhiskerRight γ F₂) _).hom.app K3W.obj) ≫
              eSingW.hom).f 0 =
            (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 C0_obj).hom ≫
              F₂.map (F₁.map ((etaleModuleInverseImage.{0, 0} (ZMod 3) gC).map s0.inv) ≫
                F₁.map ((selfMapRestriction.{0, 0} (ZMod 3) gC iW fW rfl).app
                  (((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj ΛK).X 0)) ≫
                γ.hom.app ((etaleModuleInverseImage.{0, 0} (ZMod 3) fW).obj
                  (((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj ΛK).X 0)) ≫
                F₁W.map ((etaleModuleInverseImage.{0, 0} (ZMod 3) fW).map s0.hom)) ≫
              (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 W0_obj).inv := by
            let mMid := F₂.map (F₁.map ((selfMapRestriction.{0, 0} (ZMod 3) gC iW fW rfl).app
                (((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj ΛK).X 0))) ≫
              F₂.map (γ.hom.app ((etaleModuleInverseImage.{0, 0} (ZMod 3) fW).obj
                (((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj ΛK).X 0)))
            have h1 : (eSingC.inv ≫
                  (F₂.mapHomologicalComplex _).map ((F₁.mapHomologicalComplex _).map SC.g) ≫
                  ((NatIso.mapHomologicalComplex (Functor.isoWhiskerRight γ F₂) _).hom.app K3W.obj) ≫
                  eSingW.hom).f 0 =
                ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 C0_obj).hom ≫
                  F₂.map (F₁.map ((etaleModuleInverseImage.{0, 0} (ZMod 3) gC).map s0.inv))) ≫
                mMid ≫ eSingW.hom.f 0 :=
              congrArg (fun x => x ≫ mMid ≫ eSingW.hom.f 0) heSingC_inv0
            have h2 : ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 C0_obj).hom ≫
                  F₂.map (F₁.map ((etaleModuleInverseImage.{0, 0} (ZMod 3) gC).map s0.inv))) ≫
                mMid ≫ eSingW.hom.f 0 =
                ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 C0_obj).hom ≫
                  F₂.map (F₁.map ((etaleModuleInverseImage.{0, 0} (ZMod 3) gC).map s0.inv))) ≫
                mMid ≫ F₂.map (F₁W.map ((etaleModuleInverseImage.{0, 0} (ZMod 3) fW).map s0.hom)) ≫
                  (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 W0_obj).inv :=
              congrArg (fun y => ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 C0_obj).hom ≫
                  F₂.map (F₁.map ((etaleModuleInverseImage.{0, 0} (ZMod 3) gC).map s0.inv))) ≫
                mMid ≫ y) heSingW_hom0
            refine h1.trans (h2.trans ?_)
            dsimp only [mMid]
            rw [Category.assoc, Category.assoc, ← F₂.map_comp_assoc, ← F₂.map_comp_assoc,
              ← F₂.map_comp_assoc, Category.assoc, Category.assoc]
          exact hLHS_f.trans ((congrArg (fun m =>
              (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 C0_obj).hom ≫
                F₂.map m ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 W0_obj).inv) hinner).trans
            (HomologicalComplex.single_map_f_self _ 0 _).symm)
        · have hz : IsZero (((HomologicalComplex.single (ModuleCat.{1} (ZMod 3))
              (ComplexShape.up ℤ) 0).obj C0_obj).X n) :=
            HomologicalComplex.isZero_single_obj_X _ 0 _ n hn
          exact hz.eq_of_src _ _
      have hu_eq : uC ≫ F₁.map ((selfMapRestriction.{0, 0} (ZMod 3) gC iW fW rfl).app ΛK) ≫
            γ.hom.app ((etaleModuleInverseImage.{0, 0} (ZMod 3) fW).obj ΛK) =
          (etaleModuleInverseImageAdj.{0, 0} (ZMod 3) fW).unit.app ΛK :=
        (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ γ.hom.app ((etaleModuleInverseImage.{0, 0} (ZMod 3) fW).obj ΛK))
            (unit_comp_map_selfMapRestriction (ZMod 3) gC iW fW rfl ΛK)).trans
            ((Category.assoc _ _ _).trans
              ((congrArg (_ ≫ ·) (γ.inv_hom_id_app _)).trans (Category.comp_id _))))
      have hstep : hIsoW0.hom ((HomologicalComplex.homologyMap imgSC.g 0).hom z₂) =
          (((etaleModuleInverseImageAdj.{0, 0} (ZMod 3) fW).unit.app ΛK).hom.app
            (op (Scheme.Etale.mk (𝟙 (Spec (.of K)))))) (eΛK_val.symm c) := by
        let gW_cpx := (F₂.mapHomologicalComplex (ComplexShape.up ℤ)).map
          ((F₁.mapHomologicalComplex (ComplexShape.up ℤ)).map SC.g)
        let γ_cpx := (NatIso.mapHomologicalComplex (Functor.isoWhiskerRight γ F₂) _).hom.app K3W.obj
        let mC_W := (HomologicalComplex.homologyMapIso eSingW 0 ≪≫
          HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 W0_obj ≪≫ eTopW).hom
        have h1 : HomologicalComplex.homologyMap m₂.hom 0 ≫
              HomologicalComplex.homologyMap imgSC.g 0 ≫ hIsoW0.hom =
            HomologicalComplex.homologyMap (gW_cpx ≫ γ_cpx) 0 ≫ mC_W := by
          have hsq0 : HomologicalComplex.homologyMap gW_cpx 0 ≫ HomologicalComplex.homologyMap m₃.hom 0 =
              HomologicalComplex.homologyMap m₂.hom 0 ≫ HomologicalComplex.homologyMap imgSC.g 0 := by
            rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
            exact congrArg (fun m => HomologicalComplex.homologyMap m 0) hsq_g
          exact (Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ hIsoW0.hom) hsq0.symm).trans
              ((Category.assoc _ _ _).trans
                ((congrArg (HomologicalComplex.homologyMap gW_cpx 0 ≫ ·) hcomm_H0).trans
                  ((Category.assoc _ _ _).symm.trans
                    (congrArg (· ≫ mC_W) (HomologicalComplex.homologyMap_comp gW_cpx γ_cpx 0).symm)))))
        have h2 : (HomologicalComplex.homologyMapIso eSingC 0).inv ≫
              HomologicalComplex.homologyMap m₂.hom 0 ≫
              HomologicalComplex.homologyMap imgSC.g 0 ≫ hIsoW0.hom =
            (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 C0_obj).hom ≫
              F₂.map (F₁.map ((selfMapRestriction.{0, 0} (ZMod 3) gC iW fW rfl).app ΛK) ≫
                γ.hom.app ((etaleModuleInverseImage.{0, 0} (ZMod 3) fW).obj ΛK)) ≫ eTopW.hom := by
          have hg0 := congrArg (fun m => HomologicalComplex.homologyMap m 0) hg_deg0
          have hg0' : HomologicalComplex.homologyMap eSingC.inv 0 ≫
                HomologicalComplex.homologyMap (gW_cpx ≫ γ_cpx) 0 ≫
                HomologicalComplex.homologyMap eSingW.hom 0 =
              HomologicalComplex.homologyMap
                ((HomologicalComplex.single (ModuleCat.{1} (ZMod 3)) (ComplexShape.up ℤ) 0).map
                  (F₂.map (F₁.map ((selfMapRestriction.{0, 0} (ZMod 3) gC iW fW rfl).app ΛK) ≫
                    γ.hom.app ((etaleModuleInverseImage.{0, 0} (ZMod 3) fW).obj ΛK)))) 0 := by
            simp only [← HomologicalComplex.homologyMap_comp]
            exact hg0
          have hnat_s := HomologicalComplex.singleObjHomologySelfIso_hom_naturality (ComplexShape.up ℤ) 0
            (F₂.map (F₁.map ((selfMapRestriction.{0, 0} (ZMod 3) gC iW fW rfl).app ΛK) ≫
              γ.hom.app ((etaleModuleInverseImage.{0, 0} (ZMod 3) fW).obj ΛK)))
          have h2a : (HomologicalComplex.homologyMapIso eSingC 0).inv ≫
                HomologicalComplex.homologyMap m₂.hom 0 ≫
                HomologicalComplex.homologyMap imgSC.g 0 ≫ hIsoW0.hom =
              (HomologicalComplex.homologyMap eSingC.inv 0 ≫
                HomologicalComplex.homologyMap (gW_cpx ≫ γ_cpx) 0 ≫
                HomologicalComplex.homologyMap eSingW.hom 0) ≫
                (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 W0_obj).hom ≫ eTopW.hom :=
            (congrArg ((HomologicalComplex.homologyMapIso eSingC 0).inv ≫ ·) h1).trans
              (by simp only [mC_W, Iso.trans_hom, HomologicalComplex.homologyMapIso_hom,
                HomologicalComplex.homologyMapIso_inv, Category.assoc])
          exact h2a.trans
            ((congrArg (· ≫ (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 W0_obj).hom ≫
              eTopW.hom) hg0').trans
              ((Category.assoc _ _ _).symm.trans
                ((congrArg (· ≫ eTopW.hom) hnat_s).trans (Category.assoc _ _ _))))
        have h3 := ConcreteCategory.congr_hom h2
          ((HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 C0_obj).inv
            (F₂.map uC (eTopC.inv (eΛK_val.symm c))))
        change hIsoW0.hom ((HomologicalComplex.homologyMap imgSC.g 0).hom z₂) =
          eTopW.hom (F₂.map (F₁.map ((selfMapRestriction.{0, 0} (ZMod 3) gC iW fW rfl).app ΛK) ≫
            γ.hom.app ((etaleModuleInverseImage.{0, 0} (ZMod 3) fW).obj ΛK))
            ((HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 C0_obj).hom
              ((HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 C0_obj).inv
                (F₂.map uC (eTopC.inv (eΛK_val.symm c)))))) at h3
        rw [h3]
        have hinv_s : (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 C0_obj).hom
            ((HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 C0_obj).inv
              (F₂.map uC (eTopC.inv (eΛK_val.symm c)))) =
            F₂.map uC (eTopC.inv (eΛK_val.symm c)) :=
          ConcreteCategory.congr_hom
            (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 C0_obj).inv_hom_id _
        rw [hinv_s]
        have hcomp_u : eTopC.inv ≫ F₂.map uC ≫
            F₂.map (F₁.map ((selfMapRestriction.{0, 0} (ZMod 3) gC iW fW rfl).app ΛK) ≫
              γ.hom.app ((etaleModuleInverseImage.{0, 0} (ZMod 3) fW).obj ΛK)) ≫ eTopW.hom =
          ((etaleModuleInverseImageAdj.{0, 0} (ZMod 3) fW).unit.app ΛK).hom.app
            (op (Scheme.Etale.mk (𝟙 (Spec (.of K))))) := by
          have h1 : F₂.map uC ≫
                F₂.map (F₁.map ((selfMapRestriction.{0, 0} (ZMod 3) gC iW fW rfl).app ΛK) ≫
                  γ.hom.app ((etaleModuleInverseImage.{0, 0} (ZMod 3) fW).obj ΛK)) =
              F₂.map ((etaleModuleInverseImageAdj.{0, 0} (ZMod 3) fW).unit.app ΛK) :=
            (F₂.map_comp _ _).symm.trans (congrArg F₂.map hu_eq)
          have hn := (Sheaf.ΓNatIsoSheafSections _ _ (isTerminalEtaleMkId (Spec (.of K)))).hom.naturality
            ((etaleModuleInverseImageAdj.{0, 0} (ZMod 3) fW).unit.app ΛK)
          have h2 : eTopC.inv ≫ F₂.map ((etaleModuleInverseImageAdj.{0, 0} (ZMod 3) fW).unit.app ΛK) ≫ eTopW.hom =
              ((etaleModuleInverseImageAdj.{0, 0} (ZMod 3) fW).unit.app ΛK).hom.app
                (op (Scheme.Etale.mk (𝟙 (Spec (.of K))))) :=
            (congrArg (eTopC.inv ≫ ·) hn).trans
              ((Category.assoc _ _ _).symm.trans
                ((congrArg (· ≫ _) eTopC.inv_hom_id).trans (Category.id_comp _)))
          exact (congrArg (eTopC.inv ≫ ·)
            ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ eTopW.hom) h1))).trans h2
        exact ConcreteCategory.congr_hom hcomp_u (eΛK_val.symm c)
      change ePullbackS (hIsoW0.hom ((HomologicalComplex.homologyMap imgSC.g 0).hom z₂)) = constPointMapMod3 S c
      rw [hstep]
      funext s
      change eΛK_val ((asIso ((selfMapPointRestriction.{0, 0} (ZMod 3) fW (eW_S.symm s)).app ΛK)).inv.hom
        (((selfMapPointRestriction.{0, 0} (ZMod 3) fW (eW_S.symm s)).app ΛK).hom (eΛK_val.symm c))) = c
      have h1 := ConcreteCategory.congr_hom
        (asIso ((selfMapPointRestriction.{0, 0} (ZMod 3) fW (eW_S.symm s)).app ΛK)).hom_inv_id
        (eΛK_val.symm c)
      change (asIso ((selfMapPointRestriction.{0, 0} (ZMod 3) fW (eW_S.symm s)).app ΛK)).inv.hom
        (((selfMapPointRestriction.{0, 0} (ZMod 3) fW (eW_S.symm s)).app ΛK).hom
          (eΛK_val.symm c)) = eΛK_val.symm c at h1
      rw [h1, LinearEquiv.apply_symm_apply]
    have hS_ne : Nonempty S := by
      let y0 : W := Classical.arbitrary W
      have hy0_not : iW.base y0 ∉ Set.range jV.base := by
        rw [hij, Set.mem_compl_iff, not_not]; exact ⟨y0, rfl⟩
      exact ⟨⟨⟨iW.base y0, hcl _ hy0_not⟩, (hS _).mpr hy0_not⟩⟩
    have hconst_inj : Function.Injective (constPointMapMod3 S) := fun a b hab =>
      congrFun hab (Classical.arbitrary S)
    have hmono_g0 : Mono (HomologicalComplex.homologyMap imgSC.g 0) :=
      (himgSC.homology_exact₂ 0).mono_g (himgX₁_0.eq_of_src _ _)
    have hg0_inj : Function.Injective (e3_S.toLinearMap.comp (HomologicalComplex.homologyMap imgSC.g 0).hom) :=
      e3_S.injective.comp ((ModuleCat.mono_iff_injective _).mp hmono_g0)
    have hfin_eq : Module.finrank (ZMod 3) (LinearMap.range (constPointMapMod3 S)) =
        Module.finrank (ZMod 3) (LinearMap.range (e3_S.toLinearMap.comp (HomologicalComplex.homologyMap imgSC.g 0).hom)) := by
      rw [LinearMap.finrank_range_of_inj hconst_inj, LinearMap.finrank_range_of_inj hg0_inj,
        Module.finrank_self, hdim_X2_0]
    exact (Submodule.eq_of_le_of_finrank_eq hconst_mem hfin_eq).symm
  exact ⟨hX₃_zero, ⟨e3_S, he3_S_twist, hrange_g0⟩⟩

/-- **Equivariant Open-Closed `ZMod 3`-Cohomology of a Punctured Smooth Proper Curve**:
For a smooth proper curve `gC : C ⟶ Spec K` over an algebraically closed field `K` of char `2`,
a nonempty open `jV : V ⟶ C` with nonempty finite reduced complement `iW : W ⟶ C` (closed points `S`),
and a `K`-automorphism `Ψ : C ≅ C` restricting to `a : V ≅ V` and `ΨW : W ⟶ W`:
1. `H^0` of `openCurveSelfMapCohomology gC jV` is zero.
2. `H^2` of `openCurveSelfMapCohomology gC jV` is isomorphic to `ZMod 3` with trivial `Ψ`-action.
3. There is a `Ψ`-equivariant short exact sequence
   `0 → ((S → ZMod 3) ⧸ const) → H^1(openCurveSelfMapCohomology gC jV) → Pic(C)[3] → 0`,
   where `Ψ` acts on `(S → ZMod 3)` by `f ↦ f ∘ Ψ` and on `Pic(C)[3]` by `schemePullbackClassHom Ψ.hom`. -/
theorem curve_open_closed_mod3_equivariant
    {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    {C V W : Scheme.{0}} (gC : C ⟶ Spec (.of K))
    [IsCurve K gC] [Smooth gC] [IsProper gC]
    (jV : V ⟶ C) [IsOpenImmersion jV] [ConnectedSpace V]
    (iW : W ⟶ C) [IsClosedImmersion iW] [Nonempty W]
    (hij : Set.range jV.base = (Set.range iW.base)ᶜ)
    [IsFinite (iW ≫ gC)] [Etale (iW ≫ gC)]
    (hcl : ∀ z : C, z ∉ Set.range jV.base → IsClosed ({z} : Set C))
    (S : Finset (Stacks.Zeta.ClosedPoint C))
    (hS : ∀ y : Stacks.Zeta.ClosedPoint C, y ∈ S ↔ y.1 ∉ Set.range jV.base)
    (a : V ≅ V) (Ψ : C ≅ C) (hΨ : Ψ.hom ≫ gC = gC)
    (sqΨ : IsPullback a.hom jV jV Ψ.hom)
    (ΨW : W ⟶ W) (hΨW : ΨW ≫ iW = iW ≫ Ψ.hom) :
    letI : Module (ZMod 3) (Submodule.torsionBy ℤ (Stacks.Picard.ofScheme C) 3) :=
      torsionByZMod3Module (Stacks.Picard.ofScheme C)
    let H (i : ℤ) := (DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} (ZMod 3)) i).obj
      (openCurveSelfMapCohomology gC jV)
    let T (i : ℤ) : H i →ₗ[ZMod 3] H i :=
      ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} (ZMod 3)) i).map
        (openCurveSelfMapEndo gC jV a Ψ hΨ sqΨ)).hom
    let hS_Ψ : ∀ y : S, ⟨Ψ.hom.base y.1.1, (Stacks.Zeta.closedPointPerm Ψ y.1).2⟩ ∈ S := fun y =>
      (hS _).mpr (fun ⟨v, hv⟩ => by
        have hnot : y.1.1 ∉ Set.range jV.base := (hS y.1).mp y.2
        apply hnot
        refine ⟨a.inv.base v, ?_⟩
        have hsq : jV ≫ Ψ.inv = a.inv ≫ jV := by
          rw [Iso.comp_inv_eq, Category.assoc, ← sqΨ.w, Iso.inv_hom_id_assoc]
        have h1 : Ψ.inv.base (Ψ.hom.base y.1.1) = y.1.1 := by
          change (Ψ.hom ≫ Ψ.inv).base y.1.1 = y.1.1
          rw [Ψ.hom_inv_id]; rfl
        change jV.base v = Ψ.hom.base y.1.1 at hv
        rw [← h1, ← hv]
        exact (Scheme.Hom.comp_apply a.inv jV v).symm.trans
          ((congrArg (fun m : V ⟶ C => m.base v) hsq.symm).trans
            (Scheme.Hom.comp_apply jV Ψ.inv v)))
    let T_S : (S → ZMod 3) →ₗ[ZMod 3] (S → ZMod 3) :=
      { toFun := fun f y => f ⟨⟨Ψ.hom.base y.1.1, (Stacks.Zeta.closedPointPerm Ψ y.1).2⟩, hS_Ψ y⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let T_Sq : ((S → ZMod 3) ⧸ LinearMap.range (constPointMapMod3 S)) →ₗ[ZMod 3]
        ((S → ZMod 3) ⧸ LinearMap.range (constPointMapMod3 S)) :=
      Submodule.mapQ _ _ T_S (by rintro _ ⟨c, rfl⟩; exact ⟨c, rfl⟩)
    let T_Pic : Submodule.torsionBy ℤ (Stacks.Picard.ofScheme C) 3 →ₗ[ZMod 3]
        Submodule.torsionBy ℤ (Stacks.Picard.ofScheme C) 3 :=
      addMonoidHomToZMod3LinearMap
        (Stacks.Picard.torsionByRestrict (A := Stacks.Picard.ofScheme C)
          (Stacks.Picard.schemePullbackClassHom Ψ.hom) 3)
    IsZero (H 0) ∧
    (∃ e₂ : H 2 ≃ₗ[ZMod 3] ZMod 3, ∀ x, e₂ (T 2 x) = e₂ x) ∧
    (∃ (α : ((S → ZMod 3) ⧸ LinearMap.range (constPointMapMod3 S)) →ₗ[ZMod 3] H 1)
       (β : H 1 →ₗ[ZMod 3] Submodule.torsionBy ℤ (Stacks.Picard.ofScheme C) 3),
       Function.Injective α ∧ Function.Surjective β ∧
       LinearMap.range α = LinearMap.ker β ∧
       α ∘ₗ T_Sq = T 1 ∘ₗ α ∧ β ∘ₗ T 1 = T_Pic ∘ₗ β) := by
  let _ : Module (ZMod 3) (Submodule.torsionBy ℤ (Stacks.Picard.ofScheme C) 3) :=
    torsionByZMod3Module (Stacks.Picard.ofScheme C)
  intro H T hS_Ψ T_S T_Sq T_Pic
  have h3_ne : (3 : K) ≠ 0 := by
    have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
    have : (3 : K) = (2 : K) + 1 := by norm_num
    rw [this, h2, zero_add]
    exact one_ne_zero
  have h3_unit : IsUnit (3 : K) := isUnit_iff_ne_zero.mpr h3_ne
  have : NeZero (3 : K) := ⟨h3_ne⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K 3
  have : IsIntegral C := IsCurve.toIsVariety.toIsIntegral (k := K) (f := gC)
  have : (C.smallEtaleTopology.W (A := ModuleCat.{1} (ZMod 3))).IsMonoidal :=
    isMonoidal_W_etaleModules (ZMod 3) C
  have : PreservesFiniteColimits (etaleModuleDirectImage.{0, 0} (ZMod 3) Ψ.hom) :=
    ((exactFunctor_iff _).1 (etaleModuleDirectImage_exact_of_isIntegralHom (ZMod 3) Ψ.hom)).2
  let ΛK := Stacks.Cohomology.GlobalSections.constantModuleSheaf (ZMod 3)
    (Spec (.of K)).smallEtaleTopology
  let C₀ := (Stacks.DerivedIndexing.singlePlusFunctor _ 0).obj ΛK
  let fW : W ⟶ Spec (.of K) := iW ≫ gC
  have hwW : ΨW ≫ fW = fW := by
    change ΨW ≫ iW ≫ gC = iW ≫ gC
    rw [reassoc_of% hΨW, hΨ]
  let SC := selfMapOpenClosedShortComplex (ZMod 3) gC iW jV hij fW rfl C₀
  have hSC : SC.ShortExact := selfMapOpenClosedShortComplex_shortExact (ZMod 3) gC iW jV hij fW rfl C₀
  let τ := selfMapOpenClosedTwist (ZMod 3) gC Ψ.hom hΨ iW jV hij fW rfl ΨW hwW hΨW C₀
    (openCurveSelfMapComplexTwist gC jV a Ψ hΨ sqΨ)
    (openCurveSelfMapComplexTwist_comp_counit gC iW jV hij fW rfl a Ψ hΨ sqΨ)
  have h₁ : CochainComplex.plus (EtaleModules.{0, 0} (ZMod 3) C) SC.X₁ :=
    ((etaleModuleExtensionByZero.{0, 0} (ZMod 3) jV).mapCochainComplexPlus.obj
      ((etaleModuleRestriction.{0, 0} (ZMod 3) jV).mapCochainComplexPlus.obj
        ((etaleModuleInverseImage.{0, 0} (ZMod 3) gC).mapCochainComplexPlus.obj C₀))).property
  have h₂ : CochainComplex.plus (EtaleModules.{0, 0} (ZMod 3) C) SC.X₂ :=
    ((etaleModuleInverseImage.{0, 0} (ZMod 3) gC).mapCochainComplexPlus.obj C₀).property
  have h₃ : CochainComplex.plus (EtaleModules.{0, 0} (ZMod 3) C) SC.X₃ :=
    ((etaleModuleDirectImage.{0, 0} (ZMod 3) iW).mapCochainComplexPlus.obj
      ((etaleModuleInverseImage.{0, 0} (ZMod 3) fW).mapCochainComplexPlus.obj C₀)).property
  let P := etaleModuleDirectImage.{0, 0} (ZMod 3) Ψ.hom
  let F₁ := etaleModuleDirectImage.{0, 0} (ZMod 3) gC
  let F₂ := etaleModuleGlobalSections.{0, 0} (ZMod 3) (Spec (.of K))
  let θ := selfMapDirectImageComp.{0, 0} (ZMod 3) gC Ψ.hom hΨ
  obtain ⟨Rs⟩ := Functor.TwistResolution.nonempty P hSC h₁ h₃ τ
  let imgSC := Rs.image F₁ F₂
  have himgSC : imgSC.ShortExact := Rs.image_shortExact F₁ F₂
  let imgEndo := Rs.imageEndo F₁ F₂ θ
  let e1 (i : ℤ) : H i ≅ imgSC.X₁.homology i :=
    (DerivedCategory.homologyFunctor (ModuleCat.{1} (ZMod 3)) i).mapIso (Rs.iso₁ F₁ F₂ h₁) ≪≫
      (DerivedCategory.homologyFunctorFactors (ModuleCat.{1} (ZMod 3)) i).app imgSC.X₁
  let e2 (i : ℤ) : (DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} (ZMod 3)) i).obj
        (selfMapCohomology.{0, 0} (ZMod 3) gC C₀) ≅ imgSC.X₂.homology i :=
    (DerivedCategory.homologyFunctor (ModuleCat.{1} (ZMod 3)) i).mapIso (Rs.iso₂ F₁ F₂ h₂) ≪≫
      (DerivedCategory.homologyFunctorFactors (ModuleCat.{1} (ZMod 3)) i).app imgSC.X₂
  have he1_comm : ∀ i : ℤ,
      ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} (ZMod 3)) i).map
        (openCurveSelfMapEndo gC jV a Ψ hΨ sqΨ)) ≫ (e1 i).hom =
      (e1 i).hom ≫ HomologicalComplex.homologyMap imgEndo.τ₁ i := fun i => by
    have hcomp := Rs.iso₁_hom_comp F₁ F₂ θ h₁
    have hmap := congrArg (DerivedCategory.homologyFunctor (ModuleCat.{1} (ZMod 3)) i).map hcomp
    simp only [Functor.map_comp] at hmap
    have hnat := (DerivedCategory.homologyFunctorFactors (ModuleCat.{1} (ZMod 3)) i).hom.naturality imgEndo.τ₁
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) hmap).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hnat)))
  have he2_comm : ∀ i : ℤ,
      ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} (ZMod 3)) i).map
        (selfMapCohomologyEndo.{0, 0} (ZMod 3) gC Ψ.hom hΨ C₀)) ≫ (e2 i).hom =
      (e2 i).hom ≫ HomologicalComplex.homologyMap imgEndo.τ₂ i := fun i => by
    have hcomp := Rs.iso₂_hom_comp F₁ F₂ θ h₂
    have hmap := congrArg (DerivedCategory.homologyFunctor (ModuleCat.{1} (ZMod 3)) i).map hcomp
    simp only [Functor.map_comp] at hmap
    have hnat := (DerivedCategory.homologyFunctorFactors (ModuleCat.{1} (ZMod 3)) i).hom.naturality imgEndo.τ₂
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) hmap).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hnat)))
  have hH0_zero : IsZero (H 0) := isZero_openCurveSelfMapCohomology_zero gC jV iW hij
  obtain ⟨hX₃_zero, e3_S, he3_S_twist, hrange_g0⟩ :=
    openCurveBoundaryCohomology gC jV iW hij hcl S hS a Ψ hΨ sqΨ ΨW hΨW hS_Ψ Rs
  obtain ⟨⟨eC2_add, heC2_add⟩, ⟨eC1_add, heC1_add⟩⟩ :=
    selfMapCohomologyCurveH2H1 gC Ψ hΨ
  -- Degree 2: `H 2 ≃ₗ[ZMod 3] ZMod 3` with trivial `Ψ`-action!
  have hX₃_1 : IsZero (imgSC.X₃.homology 1) := hX₃_zero 1 (by norm_num)
  have hX₃_2 : IsZero (imgSC.X₃.homology 2) := hX₃_zero 2 (by norm_num)
  have hmono_f2 : Mono (HomologicalComplex.homologyMap imgSC.f 2) :=
    (himgSC.homology_exact₁ 1 2 (by norm_num)).mono_g (hX₃_1.eq_of_src _ _)
  have hepi_f2 : Epi (HomologicalComplex.homologyMap imgSC.f 2) :=
    (himgSC.homology_exact₂ 2).epi_f (hX₃_2.eq_of_tgt _ _)
  have hiso_f2 : IsIso (HomologicalComplex.homologyMap imgSC.f 2) := isIso_of_mono_of_epi _
  let eC2 : (DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} (ZMod 3)) 2).obj
        (selfMapCohomology.{0, 0} (ZMod 3) gC C₀) ≃ₗ[ZMod 3] ZMod 3 :=
    addEquivToZMod3LinearEquiv eC2_add
  let iso2 : H 2 ≅ (DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} (ZMod 3)) 2).obj
        (selfMapCohomology.{0, 0} (ZMod 3) gC C₀) :=
    e1 2 ≪≫ asIso (HomologicalComplex.homologyMap imgSC.f 2) ≪≫ (e2 2).symm
  let e2_full : H 2 ≃ₗ[ZMod 3] ZMod 3 := iso2.toLinearEquiv.trans eC2
  have he2_full : ∀ x : H 2, e2_full (T 2 x) = e2_full x := fun x => by
    have hf_nat : HomologicalComplex.homologyMap imgEndo.τ₁ 2 ≫
        HomologicalComplex.homologyMap imgSC.f 2 =
      HomologicalComplex.homologyMap imgSC.f 2 ≫ HomologicalComplex.homologyMap imgEndo.τ₂ 2 := by
      rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp, imgEndo.comm₁₂]
    have htot : ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} (ZMod 3)) 2).map
        (openCurveSelfMapEndo gC jV a Ψ hΨ sqΨ)) ≫ iso2.hom =
      iso2.hom ≫ ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} (ZMod 3)) 2).map
          (selfMapCohomologyEndo.{0, 0} (ZMod 3) gC Ψ.hom hΨ C₀)) := by
      have hcomm2' : HomologicalComplex.homologyMap imgEndo.τ₂ 2 ≫ (e2 2).inv =
          (e2 2).inv ≫ (DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} (ZMod 3)) 2).map
            (selfMapCohomologyEndo.{0, 0} (ZMod 3) gC Ψ.hom hΨ C₀) := by
        rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
        exact (he2_comm 2).symm
      dsimp only [iso2, Iso.trans_hom, asIso_hom, Iso.symm_hom]
      rw [← Category.assoc, he1_comm 2, Category.assoc, reassoc_of% hf_nat, hcomm2']
      simp only [Category.assoc]
    have hx := ConcreteCategory.congr_hom htot x
    simp only [e2_full, LinearEquiv.trans_apply, Iso.toLinearEquiv_apply]
    change eC2 (iso2.hom (T 2 x)) = eC2 (iso2.hom x)
    rw [show iso2.hom (T 2 x) = ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} (ZMod 3)) 2).map
        (selfMapCohomologyEndo.{0, 0} (ZMod 3) gC Ψ.hom hΨ C₀)) (iso2.hom x) from hx]
    exact heC2_add (iso2.hom x)
  -- Degree 1: `0 → ((S → ZMod 3) / const) → H 1 → Pic(C)[3] → 0`!
  let eC1 : (DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} (ZMod 3)) 1).obj
        (selfMapCohomology.{0, 0} (ZMod 3) gC C₀) ≃ₗ[ZMod 3]
        Submodule.torsionBy ℤ (Stacks.Picard.ofScheme C) 3 :=
    addEquivToZMod3LinearEquiv eC1_add
  let m1 : H 1 ⟶ (DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} (ZMod 3)) 1).obj
        (selfMapCohomology.{0, 0} (ZMod 3) gC C₀) :=
    (e1 1).hom ≫ HomologicalComplex.homologyMap imgSC.f 1 ≫ (e2 1).inv
  let β : H 1 →ₗ[ZMod 3] Submodule.torsionBy ℤ (Stacks.Picard.ofScheme C) 3 :=
    eC1.toLinearMap.comp m1.hom
  have hβ_surj : Function.Surjective β := by
    have : Epi (HomologicalComplex.homologyMap imgSC.f 1) :=
      (himgSC.homology_exact₂ 1).epi_f (hX₃_1.eq_of_tgt _ _)
    have hsurj1 : Function.Surjective m1.hom := (ModuleCat.epi_iff_surjective m1).mp inferInstance
    exact eC1.surjective.comp hsurj1
  have hβ_comm : β ∘ₗ T 1 = T_Pic ∘ₗ β := by
    apply LinearMap.ext; intro x
    have hf_nat : HomologicalComplex.homologyMap imgEndo.τ₁ 1 ≫
        HomologicalComplex.homologyMap imgSC.f 1 =
      HomologicalComplex.homologyMap imgSC.f 1 ≫ HomologicalComplex.homologyMap imgEndo.τ₂ 1 := by
      rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp, imgEndo.comm₁₂]
    have htot : ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} (ZMod 3)) 1).map
        (openCurveSelfMapEndo gC jV a Ψ hΨ sqΨ)) ≫ m1 =
      m1 ≫ ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} (ZMod 3)) 1).map
          (selfMapCohomologyEndo.{0, 0} (ZMod 3) gC Ψ.hom hΨ C₀)) := by
      have hcomm2' : HomologicalComplex.homologyMap imgEndo.τ₂ 1 ≫ (e2 1).inv =
          (e2 1).inv ≫ (DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} (ZMod 3)) 1).map
            (selfMapCohomologyEndo.{0, 0} (ZMod 3) gC Ψ.hom hΨ C₀) := by
        rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
        exact (he2_comm 1).symm
      dsimp only [m1]
      rw [← Category.assoc, he1_comm 1, Category.assoc, reassoc_of% hf_nat, hcomm2']
      simp only [Category.assoc]
    have hx := ConcreteCategory.congr_hom htot x
    simp only [LinearMap.comp_apply, β, LinearEquiv.coe_toLinearMap]
    rw [show m1.hom (T 1 x) = ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} (ZMod 3)) 1).map
        (selfMapCohomologyEndo.{0, 0} (ZMod 3) gC Ψ.hom hΨ C₀)).hom (m1.hom x) from hx]
    exact heC1_add (m1.hom x)
  let δ01 : (S → ZMod 3) →ₗ[ZMod 3] H 1 :=
    ((himgSC.δ 0 1 rfl ≫ (e1 1).inv).hom).comp e3_S.symm.toLinearMap
  have hker_δ01 : LinearMap.ker δ01 = LinearMap.range (constPointMapMod3 S) := by
    rw [← hrange_g0]
    have hex3 := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp (himgSC.homology_exact₃ 0 1 rfl)
    ext f
    simp only [δ01, LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mem_range,
      ModuleCat.hom_comp, LinearEquiv.coe_toLinearMap]
    constructor
    · intro hf
      have h0 : (himgSC.δ 0 1 rfl).hom (e3_S.symm f) = 0 := by
        have hinj : Function.Injective (e1 1).inv.hom := (ModuleCat.mono_iff_injective _).mp inferInstance
        exact hinj (hf.trans (map_zero _).symm)
      have hmem : e3_S.symm f ∈ LinearMap.range (HomologicalComplex.homologyMap imgSC.g 0).hom :=
        hex3.symm ▸ LinearMap.mem_ker.mpr h0
      obtain ⟨x, hx⟩ := hmem
      exact ⟨x, by rw [hx, LinearEquiv.apply_symm_apply]⟩
    · rintro ⟨x, rfl⟩
      rw [LinearEquiv.symm_apply_apply]
      have h0 : (himgSC.δ 0 1 rfl).hom ((HomologicalComplex.homologyMap imgSC.g 0).hom x) = 0 :=
        LinearMap.mem_ker.mp (hex3 ▸ LinearMap.mem_range_self _ x)
      rw [h0, map_zero]
  let α : ((S → ZMod 3) ⧸ LinearMap.range (constPointMapMod3 S)) →ₗ[ZMod 3] H 1 :=
    Submodule.liftQ (LinearMap.range (constPointMapMod3 S)) δ01 hker_δ01.symm.le
  have hα_inj : Function.Injective α := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ, hker_δ01, Submodule.eq_bot_iff]
    rintro _ ⟨x, hx, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero _).mpr hx
  have hα_range : LinearMap.range α = LinearMap.ker β := by
    rw [Submodule.range_liftQ]
    have hex1 := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp (himgSC.homology_exact₁ 0 1 rfl)
    ext x
    simp only [δ01, β, m1, LinearMap.mem_range, LinearMap.mem_ker, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, ModuleCat.hom_comp]
    constructor
    · rintro ⟨f, rfl⟩
      have h1 : (e1 1).hom ((e1 1).inv ((himgSC.δ 0 1 rfl) (e3_S.symm f))) =
          (himgSC.δ 0 1 rfl) (e3_S.symm f) :=
        ConcreteCategory.congr_hom (e1 1).inv_hom_id _
      rw [h1]
      have h0 : (HomologicalComplex.homologyMap imgSC.f 1) ((himgSC.δ 0 1 rfl) (e3_S.symm f)) = 0 :=
        LinearMap.mem_ker.mp (hex1 ▸ LinearMap.mem_range_self _ _)
      rw [h0, map_zero, map_zero]
    · intro hx
      have h0 : (HomologicalComplex.homologyMap imgSC.f 1) ((e1 1).hom x) = 0 := by
        have hinv0 : (e2 1).inv.hom ((HomologicalComplex.homologyMap imgSC.f 1).hom ((e1 1).hom.hom x)) = 0 :=
          eC1.injective (hx.trans (map_zero eC1).symm)
        exact ((ModuleCat.mono_iff_injective (e2 1).inv).mp inferInstance)
          (hinv0.trans (map_zero (e2 1).inv.hom).symm)
      have hmem : (e1 1).hom x ∈ LinearMap.range (himgSC.δ 0 1 rfl).hom :=
        hex1.symm ▸ LinearMap.mem_ker.mpr h0
      obtain ⟨z, hz⟩ := hmem
      refine ⟨e3_S z, ?_⟩
      rw [LinearEquiv.symm_apply_apply, hz]
      exact ConcreteCategory.congr_hom (e1 1).hom_inv_id x
  have hα_comm : α ∘ₗ T_Sq = T 1 ∘ₗ α := by
    apply Submodule.linearMap_qext
    ext f
    change δ01 (T_S f) = T 1 (δ01 f)
    have hnat_δ := shortExact_cochain_δ_naturality himgSC imgEndo 0 1 rfl
    have he3_symm : e3_S.symm (T_S f) = (HomologicalComplex.homologyMap imgEndo.τ₃ 0).hom (e3_S.symm f) := by
      apply e3_S.injective
      rw [LinearEquiv.apply_symm_apply, he3_S_twist, LinearEquiv.apply_symm_apply]
    have hcomm1' : HomologicalComplex.homologyMap imgEndo.τ₁ 1 ≫ (e1 1).inv =
        (e1 1).inv ≫ (DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} (ZMod 3)) 1).map
          (openCurveSelfMapEndo gC jV a Ψ hΨ sqΨ) := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      exact (he1_comm 1).symm
    change (e1 1).inv ((himgSC.δ 0 1 rfl) (e3_S.symm (T_S f))) =
      T 1 ((e1 1).inv ((himgSC.δ 0 1 rfl) (e3_S.symm f)))
    rw [he3_symm]
    have h1 := ConcreteCategory.congr_hom hnat_δ (e3_S.symm f)
    change (himgSC.δ 0 1 rfl) ((HomologicalComplex.homologyMap imgEndo.τ₃ 0).hom (e3_S.symm f)) =
      (HomologicalComplex.homologyMap imgEndo.τ₁ 1) ((himgSC.δ 0 1 rfl) (e3_S.symm f)) at h1
    rw [h1]
    exact ConcreteCategory.congr_hom hcomm1' ((himgSC.δ 0 1 rfl) (e3_S.symm f))
  exact ⟨hH0_zero, ⟨e2_full, he2_full⟩, ⟨α, β, hα_inj, hβ_surj, hα_range, hα_comm, hβ_comm⟩⟩

end OpenClosedCurveEquivariant

/-! ### §1.4. Pushforward Comparison (`coverOpenHcIso`) and Exact `H_c^2` Coinvariants Formula -/

section CoverOpenHcBridge

/-- General derived transfer isomorphism intertwining `derivedTwistEndo` along an exact functor `G`
preserving injectives (following `ExactPushforwardTwistTrace.lean`). -/
private lemma derivedTwistEndo_transfer_iso
    {R : Type} [Ring R] {C C' D : Type 2} [Category.{1} C] [Category.{1} C']
    [Category.{1} D] [Abelian C] [Abelian C'] [Abelian D] [EnoughInjectives C]
    [EnoughInjectives C'] [EnoughInjectives D]
    (P : C ⥤ C) (F₁ : C ⥤ D) (P' : C' ⥤ C') (F₁' : C' ⥤ D)
    (F₂ : D ⥤ ModuleCat.{1} R) (G : C' ⥤ C)
    [P.Additive] [F₁.Additive] [P'.Additive] [F₁'.Additive] [F₂.Additive] [G.Additive]
    [P.PreservesInjectiveObjects] [P'.PreservesInjectiveObjects]
    [F₁.PreservesInjectiveObjects] [F₁'.PreservesInjectiveObjects]
    [G.PreservesInjectiveObjects] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (θ : P ⋙ F₁ ≅ F₁) (θ' : P' ⋙ F₁' ≅ F₁') (γ : G ⋙ F₁ ≅ F₁')
    (ρ : P' ⋙ G ⟶ G ⋙ P)
    (hθ : ∀ X, F₁.map (ρ.app X) ≫ θ.hom.app (G.obj X) ≫ γ.hom.app X =
      γ.hom.app (P'.obj X) ≫ θ'.hom.app X)
    (K' : CochainComplex.Plus C') (τ' : K' ⟶ P'.mapCochainComplexPlus.obj K') :
    ∃ e : DerivedCategory.Plus.ι.obj (F₂.rightDerivedFunctorPlus.obj
          (F₁.rightDerivedFunctorPlus.obj
            (DerivedCategory.Plus.Q.obj (G.mapCochainComplexPlus.obj K')))) ≅
        DerivedCategory.Plus.ι.obj (F₂.rightDerivedFunctorPlus.obj
          (F₁'.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj K'))),
      DerivedCategory.Plus.ι.map (Functor.derivedTwistEndo P F₁ F₂ θ
          (G.mapCochainComplexPlus.obj K')
          (G.mapCochainComplexPlus.map τ' ≫ Functor.twistTransferMap P P' G ρ K')) ≫ e.hom =
        e.hom ≫ DerivedCategory.Plus.ι.map (Functor.derivedTwistEndo P' F₁' F₂ θ' K' τ') := by
  obtain ⟨T, ψ, hq, hinj, g, hg⟩ := Functor.exists_twist_lift_of_injectiveResolution P' K' τ'
  have hqG : QuasiIso (G.mapCochainComplexPlus.map ψ).hom :=
    inferInstanceAs (QuasiIso ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map ψ.hom))
  have hinjG : ∀ n, Injective ((G.mapCochainComplexPlus.obj T).obj.X n) :=
    fun n => inferInstanceAs (Injective (G.obj (T.obj.X n)))
  let rG := Functor.twistResolutionIso F₁ F₂ (G.mapCochainComplexPlus.map ψ) hinjG
  let r' := Functor.twistResolutionIso F₁' F₂ ψ hinj
  let isoγ := DerivedCategory.Q.mapIso
    ((NatIso.mapHomologicalComplex (Functor.isoWhiskerRight γ F₂) _).app T.obj)
  have hgG : DerivedCategory.Plus.Q.map ((G.mapCochainComplexPlus.map τ' ≫
      Functor.twistTransferMap P P' G ρ K') ≫
        P.mapCochainComplexPlus.map (G.mapCochainComplexPlus.map ψ)) =
      DerivedCategory.Plus.Q.map (G.mapCochainComplexPlus.map ψ ≫
        (G.mapCochainComplexPlus.map g ≫ Functor.twistTransferMap P P' G ρ T)) := by
    apply DerivedCategory.Plus.ι.map_injective
    have h₀ : DerivedCategory.Q.map (τ' ≫ P'.mapCochainComplexPlus.map ψ).hom =
        DerivedCategory.Q.map (ψ ≫ g).hom := DerivedCategory.Plus.ι.congr_map hg
    have h₁ := Functor.Q_map_mapHomologicalComplex_eq G h₀
    have hnat_ρ : Functor.twistTransferMap P P' G ρ K' ≫
          P.mapCochainComplexPlus.map (G.mapCochainComplexPlus.map ψ) =
        G.mapCochainComplexPlus.map (P'.mapCochainComplexPlus.map ψ) ≫
          Functor.twistTransferMap P P' G ρ T := by
      apply ObjectProperty.hom_ext
      ext n : 1
      exact (ρ.naturality (ψ.hom.f n)).symm
    have hlhs : (G.mapCochainComplexPlus.map τ' ≫ Functor.twistTransferMap P P' G ρ K') ≫
          P.mapCochainComplexPlus.map (G.mapCochainComplexPlus.map ψ) =
        G.mapCochainComplexPlus.map (τ' ≫ P'.mapCochainComplexPlus.map ψ) ≫
          Functor.twistTransferMap P P' G ρ T := by
      rw [Category.assoc, hnat_ρ, ← Category.assoc, ← G.mapCochainComplexPlus.map_comp]
    have hrhs : G.mapCochainComplexPlus.map (ψ ≫ g) ≫ Functor.twistTransferMap P P' G ρ T =
        G.mapCochainComplexPlus.map ψ ≫
          (G.mapCochainComplexPlus.map g ≫ Functor.twistTransferMap P P' G ρ T) := by
      rw [G.mapCochainComplexPlus.map_comp, Category.assoc]
    exact (congrArg (fun m => DerivedCategory.Q.map m.hom) hlhs).trans
      ((DerivedCategory.Q.map_comp _ _).trans
        ((congrArg (· ≫ _) h₁).trans
          ((DerivedCategory.Q.map_comp _ _).symm.trans
            (congrArg (fun m => DerivedCategory.Q.map m.hom) hrhs))))
  have hrG_comm := Functor.twistResolutionIso_hom_comp P F₁ F₂ θ
    (G.mapCochainComplexPlus.map ψ) hinjG
    (G.mapCochainComplexPlus.map τ' ≫ Functor.twistTransferMap P P' G ρ K')
    (G.mapCochainComplexPlus.map g ≫ Functor.twistTransferMap P P' G ρ T) hgG
  have hr'_comm := Functor.twistResolutionIso_hom_comp P' F₁' F₂ θ' ψ hinj τ' g hg
  have hγ_comm : DerivedCategory.Q.map
        (Functor.twistChainEndo P F₁ F₂ θ (G.mapCochainComplexPlus.obj T)
          (G.mapCochainComplexPlus.map g ≫ Functor.twistTransferMap P P' G ρ T)).hom ≫ isoγ.hom =
      isoγ.hom ≫ DerivedCategory.Q.map (Functor.twistChainEndo P' F₁' F₂ θ' T g).hom := by
    dsimp only [isoγ, Functor.mapIso_hom]
    rw [← DerivedCategory.Q.map_comp, ← DerivedCategory.Q.map_comp]
    congr 1
    ext n : 1
    change F₂.map (F₁.map (G.map (g.hom.f n) ≫ ρ.app (T.obj.X n)) ≫
        θ.hom.app (G.obj (T.obj.X n))) ≫ F₂.map (γ.hom.app (T.obj.X n)) =
      F₂.map (γ.hom.app (T.obj.X n)) ≫ F₂.map (F₁'.map (g.hom.f n) ≫ θ'.hom.app (T.obj.X n))
    rw [← F₂.map_comp, ← F₂.map_comp]
    congr 1
    exact Functor.transferChase₂ F₁ (G.map (g.hom.f n)) (ρ.app (T.obj.X n))
      (θ.hom.app (G.obj (T.obj.X n))) (γ.hom.app (T.obj.X n))
      (γ.hom.app (T.obj.X n)) (F₁'.map (g.hom.f n)) (γ.hom.app (P'.obj (T.obj.X n)))
      (θ'.hom.app (T.obj.X n)) (hθ (T.obj.X n)) (γ.hom.naturality (g.hom.f n))
  have hr'_inv : DerivedCategory.Q.map (Functor.twistChainEndo P' F₁' F₂ θ' T g).hom ≫ r'.inv =
      r'.inv ≫ DerivedCategory.Plus.ι.map (Functor.derivedTwistEndo P' F₁' F₂ θ' K' τ') := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact hr'_comm.symm
  refine ⟨rG ≪≫ isoγ ≪≫ r'.symm, ?_⟩
  dsimp only [Iso.trans_hom, Iso.symm_hom]
  rw [← Category.assoc, hrG_comm, Category.assoc, ← Category.assoc _ isoγ.hom, hγ_comm,
    Category.assoc, hr'_inv]
  simp only [Category.assoc]
  rfl

/-- For the identity twist functor `P = 𝟭 C` and `θ = Iso.refl F₁`, `derivedTwistEndo` equals
ordinary derived functoriality `RF₂(RF₁(Q φ))`. -/
private lemma derivedTwistEndo_id_eq
    {C D : Type 2} {E : Type*} [Category.{1} C] [Category.{1} D] [Category* E]
    [Abelian C] [Abelian D] [Abelian E] [EnoughInjectives C] [EnoughInjectives D]
    (F₁ : C ⥤ D) (F₂ : D ⥤ E) [F₁.Additive] [F₂.Additive] [F₁.PreservesInjectiveObjects]
    (K : CochainComplex.Plus C) (φ : K ⟶ (𝟭 C).mapCochainComplexPlus.obj K) :
    Functor.derivedTwistEndo (𝟭 C) F₁ F₂ (Iso.refl F₁) K φ =
      F₂.rightDerivedFunctorPlus.map
        (F₁.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map φ)) := by
  obtain ⟨T, ψ, hq, hinj, g, hg⟩ := Functor.exists_twist_lift_of_injectiveResolution (𝟭 C) K φ
  have hq_iso : IsIso (DerivedCategory.Plus.Q.map ψ) :=
    have : IsIso (DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map ψ)) :=
      (DerivedCategory.isIso_Q_map_iff_quasiIso _ ψ.hom).2 hq
    isIso_of_fully_faithful DerivedCategory.Plus.ι _
  have := Functor.isIso_twistComparison F₁ F₂ T hinj
  have hchain : Functor.twistChainEndo (𝟭 C) F₁ F₂ (Iso.refl F₁) T g =
      F₂.mapCochainComplexPlus.map (F₁.mapCochainComplexPlus.map g) := by
    apply ObjectProperty.hom_ext
    ext n : 1
    change F₂.map (F₁.map (g.hom.f n) ≫ 𝟙 _) = F₂.map (F₁.map (g.hom.f n))
    rw [Category.comp_id]
  have h1 := Functor.twistResolutionIso_hom_comp (𝟭 C) F₁ F₂ (Iso.refl F₁) ψ hinj φ g hg
  rw [hchain] at h1
  have h2 : DerivedCategory.Plus.ι.map (F₂.rightDerivedFunctorPlus.map
        (F₁.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map φ))) ≫
        (Functor.twistResolutionIso F₁ F₂ ψ hinj).hom =
      (Functor.twistResolutionIso F₁ F₂ ψ hinj).hom ≫
        DerivedCategory.Q.map (F₂.mapCochainComplexPlus.map (F₁.mapCochainComplexPlus.map g)).hom := by
    have hn := Functor.twistComparison_naturality F₁ F₂ g
    have hn' : F₂.rightDerivedFunctorPlus.map
          (F₁.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map g)) ≫
          CategoryTheory.inv (Functor.twistComparison F₁ F₂ T) =
        CategoryTheory.inv (Functor.twistComparison F₁ F₂ T) ≫
          DerivedCategory.Plus.Q.map
            (F₂.mapCochainComplexPlus.map (F₁.mapCochainComplexPlus.map g)) := by
      rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
      exact hn.symm
    change DerivedCategory.Plus.ι.map _ ≫ DerivedCategory.Plus.ι.map _ =
      DerivedCategory.Plus.ι.map _ ≫ DerivedCategory.Plus.ι.map
        (DerivedCategory.Plus.Q.map (F₂.mapCochainComplexPlus.map (F₁.mapCochainComplexPlus.map g)))
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    change F₂.rightDerivedFunctorPlus.map (F₁.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map φ)) ≫
        (F₂.rightDerivedFunctorPlus.map (F₁.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map ψ)) ≫
          CategoryTheory.inv (Functor.twistComparison F₁ F₂ T)) =
      (F₂.rightDerivedFunctorPlus.map (F₁.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map ψ)) ≫
          CategoryTheory.inv (Functor.twistComparison F₁ F₂ T)) ≫
        DerivedCategory.Plus.Q.map (F₂.mapCochainComplexPlus.map (F₁.mapCochainComplexPlus.map g))
    rw [← Category.assoc, ← F₂.rightDerivedFunctorPlus.map_comp, ← F₁.rightDerivedFunctorPlus.map_comp,
      ← DerivedCategory.Plus.Q.map_comp]
    have hψ_id : (𝟭 C).mapCochainComplexPlus.map ψ = ψ := rfl
    rw [hψ_id] at hg
    rw [hg, DerivedCategory.Plus.Q.map_comp, F₁.rightDerivedFunctorPlus.map_comp,
      F₂.rightDerivedFunctorPlus.map_comp, Category.assoc, hn', ← Category.assoc]
  exact DerivedCategory.Plus.ι.map_injective
    ((cancel_mono (Functor.twistResolutionIso F₁ F₂ ψ hinj).hom).mp (h1.trans h2.symm))

/-- Under `inverseImageEtaleModuleConstantSheafIso : gC⁻¹ M_{Spec K} ≅ M_C`, the self-map twist
`(selfMapTwist gC Ψ hΨ).app M_{Spec K}` corresponds to `constantSelfMapTwist M Ψ`. -/
private lemma inverseImageConstantIso_intertwines_selfMapTwist
    {K : Type} [Field K] {C : Scheme.{0}} (gC : C ⟶ Spec (.of K))
    (Ψ : C ⟶ C) (hΨ : Ψ ≫ gC = gC) (M : ModuleCat.{1} (ZMod 3)) :
    (selfMapTwist.{0, 0} (ZMod 3) gC Ψ hΨ).app
        (etaleModuleConstantSheaf (ZMod 3) M (Spec (.of K))) ≫
      (etaleModuleDirectImage.{0, 0} (ZMod 3) Ψ).map
        (inverseImageEtaleModuleConstantSheafIso.{0, 0} (ZMod 3) M gC).hom =
    (inverseImageEtaleModuleConstantSheafIso.{0, 0} (ZMod 3) M gC).hom ≫
      constantSelfMapTwist (ZMod 3) M Ψ := by
  rw [← Iso.inv_comp_eq]
  obtain ⟨ρ₀, hρ₀⟩ := exists_pulledBackConstantSection_comp_selfMapTwist (ZMod 3) M gC Ψ hΨ
  exact constantSheaf_hom_ext (ZMod 3) M
    ((constantSheafSection_comp_transportedConstantTwist (ZMod 3) M gC Ψ _ ρ₀ hρ₀).trans
      (constantSheafSection_comp_constantSelfMapTwist (ZMod 3) M Ψ).symm)

set_option maxHeartbeats 400000 in
/-- Helper 1a for `coverOpenHcIso_intertwines_pushforward`: isomorphism on `V`,
`(C.j)⁻¹ (C.q)⁻¹ ΛK ≅ 𝓛_V(ZMod 3)`, intertwining `restrictionTwist` with
`locallyConstantToDirectImage`. -/
private lemma coverOpenHc_eV_iso
    {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    {X U V : Scheme.{0}} (gX : X ⟶ Spec (.of K))
    [IsCurve K gX] [Smooth gX] [IsProper gX]
    (jU : U ⟶ X) [IsOpenImmersion jU]
    {fU : U ⟶ Spec (.of K)} (hfU : jU ≫ gX = fU)
    (f : V ⟶ U) [IsFinite f] [Etale f] [ConnectedSpace V]
    (C : CoverCompactification K gX jU f)
    (a : V ≅ V) (ha : a.hom ≫ f = f) :
    let Ψ := C.extendIso fU hfU a ha
    let hΨ : Ψ.hom ≫ C.q = C.q := C.extend_comp_q fU hfU a.hom ha
    let sqΨ : IsPullback a.hom C.j C.j Ψ.hom := C.isPullback_extend fU hfU a ha
    let ΛK : EtaleModules.{0, 0} (ZMod 3) (Spec (.of K)) :=
      Stacks.Cohomology.GlobalSections.constantModuleSheaf (ZMod 3) (Spec (.of K)).smallEtaleTopology
    let G0 : EtaleModules.{0, 0} (ZMod 3) C.Vb := (etaleModuleInverseImage.{0, 0} (ZMod 3) C.q).obj ΛK
    let ε0 : G0 ⟶ (etaleModuleDirectImage.{0, 0} (ZMod 3) Ψ.hom).obj G0 :=
      (selfMapTwist.{0, 0} (ZMod 3) C.q Ψ.hom hΨ).app ΛK
    ∃ eV : (etaleModuleRestriction.{0, 0} (ZMod 3) C.j).obj G0 ≅
        smallEtaleLocallyConstantMapsModuleSheaf.{0, 0} (ZMod 3) V (ULift.{1} (ZMod 3)),
      eV.hom ≫ locallyConstantToDirectImage (ZMod 3) (ULift.{1} (ZMod 3)) a.hom =
        restrictionTwist (ZMod 3) C.j a.hom Ψ.hom sqΨ G0 ε0 ≫
          (etaleModuleDirectImage.{0, 0} (ZMod 3) a.hom).map eV.hom := by
  intro Ψ hΨ sqΨ ΛK G0 ε0
  let M : ModuleCat.{1} (ZMod 3) := ModuleCat.of (ZMod 3) (ULift.{1} (ZMod 3))
  let eC : G0 ≅ etaleModuleConstantSheaf (ZMod 3) M C.Vb :=
    inverseImageEtaleModuleConstantSheafIso.{0, 0} (ZMod 3) M C.q
  have heC : eC.hom ≫ constantSelfMapTwist (ZMod 3) M Ψ.hom =
      ε0 ≫ (etaleModuleDirectImage.{0, 0} (ZMod 3) Ψ.hom).map eC.hom :=
    (inverseImageConstantIso_intertwines_selfMapTwist C.q Ψ.hom hΨ M).symm
  let eV : (etaleModuleRestriction.{0, 0} (ZMod 3) C.j).obj G0 ≅
      smallEtaleLocallyConstantMapsModuleSheaf.{0, 0} (ZMod 3) V (ULift.{1} (ZMod 3)) :=
    (etaleModuleRestriction.{0, 0} (ZMod 3) C.j).mapIso eC ≪≫
      restrictionConstantIso (ZMod 3) M C.j ≪≫
      smallEtaleConstantSheafIsoLocallyConstantMapsModule.{0, 0} (ZMod 3) V M
  refine ⟨eV, ?_⟩
  have h1 := restrictionTwist_naturality (ZMod 3) C.j a.hom Ψ.hom sqΨ ε0
    (constantSelfMapTwist (ZMod 3) M Ψ.hom) eC.hom heC
  have h2 := restrictionConstantIso_hom_comp_constantSelfMapTwist_eq_restrictionTwist
    (ZMod 3) M C.j a.hom Ψ.hom sqΨ
  have h3 : (smallEtaleConstantSheafIsoLocallyConstantMapsModule.{0, 0} (ZMod 3) V M).hom ≫
        locallyConstantToDirectImage (ZMod 3) (ULift.{1} (ZMod 3)) a.hom =
      constantSelfMapTwist (ZMod 3) M a.hom ≫
        (etaleModuleDirectImage.{0, 0} (ZMod 3) a.hom).map
          (smallEtaleConstantSheafIsoLocallyConstantMapsModule.{0, 0} (ZMod 3) V M).hom :=
    constantSheafToLocallyConstant_comp_locallyConstantToDirectImage (ZMod 3) M a.hom
  change ((etaleModuleRestriction.{0, 0} (ZMod 3) C.j).map eC.hom ≫
      (restrictionConstantIso (ZMod 3) M C.j).hom ≫
      (smallEtaleConstantSheafIsoLocallyConstantMapsModule.{0, 0} (ZMod 3) V M).hom) ≫
      locallyConstantToDirectImage (ZMod 3) (ULift.{1} (ZMod 3)) a.hom =
    restrictionTwist (ZMod 3) C.j a.hom Ψ.hom sqΨ G0 ε0 ≫
      (etaleModuleDirectImage.{0, 0} (ZMod 3) a.hom).map
        ((etaleModuleRestriction.{0, 0} (ZMod 3) C.j).map eC.hom ≫
          (restrictionConstantIso (ZMod 3) M C.j).hom ≫
          (smallEtaleConstantSheafIsoLocallyConstantMapsModule.{0, 0} (ZMod 3) V M).hom)
  rw [Category.assoc, Category.assoc, h3, ← Category.assoc (restrictionConstantIso (ZMod 3) M C.j).hom,
    h2, Category.assoc, reassoc_of% h1]
  simp only [Functor.map_comp]

/-- Generic helper for `coverOpenHc_sheaf_iso`: abstracts `G0` and `ε0` so the kernel checks
the `extensionByZeroDirectImageMap_comp_extensionByZeroTwist` diagram without unfolding `ΛK`. -/
private lemma coverOpenHc_sheaf_iso_general
    {X U V Vb : Scheme.{0}}
    (jU : U ⟶ X) [IsOpenImmersion jU]
    (jV : V ⟶ Vb) [IsOpenImmersion jV]
    (f : V ⟶ U) [IsFinite f] [Etale f]
    (fb : Vb ⟶ X) [IsFinite fb]
    (sq : IsPullback f jV jU fb)
    (a : V ≅ V) (Ψ : Vb ≅ Vb)
    (ha : a.hom ≫ f = f) (hΨfb : Ψ.hom ≫ fb = fb)
    (sqΨ : IsPullback a.hom jV jV Ψ.hom)
    (G0 : EtaleModules.{0, 0} (ZMod 3) Vb)
    (ε0 : G0 ⟶ (etaleModuleDirectImage.{0, 0} (ZMod 3) Ψ.hom).obj G0)
    (eV : (etaleModuleRestriction.{0, 0} (ZMod 3) jV).obj G0 ≅
      smallEtaleLocallyConstantMapsModuleSheaf.{0, 0} (ZMod 3) V (ULift.{1} (ZMod 3)))
    (heV : eV.hom ≫ locallyConstantToDirectImage (ZMod 3) (ULift.{1} (ZMod 3)) a.hom =
      restrictionTwist (ZMod 3) jV a.hom Ψ.hom sqΨ G0 ε0 ≫
        (etaleModuleDirectImage.{0, 0} (ZMod 3) a.hom).map eV.hom) :
    let ℱ_V : EtaleModules.{0, 0} (ZMod 3) U :=
      (etaleModuleDirectImage.{0, 0} (ZMod 3) f).obj
        (smallEtaleLocallyConstantMapsModuleSheaf.{0, 0} (ZMod 3) V (ULift.{1} (ZMod 3)))
    let X_C : EtaleModules.{0, 0} (ZMod 3) Vb :=
      (etaleModuleExtensionByZero.{0, 0} (ZMod 3) jV).obj
        ((etaleModuleRestriction.{0, 0} (ZMod 3) jV).obj G0)
    let ρ : etaleModuleDirectImage.{0, 0} (ZMod 3) Ψ.hom ⋙
          etaleModuleDirectImage.{0, 0} (ZMod 3) fb ⟶
        etaleModuleDirectImage.{0, 0} (ZMod 3) fb ⋙ 𝟭 (EtaleModules.{0, 0} (ZMod 3) X) :=
      (etaleModuleDirectImageComp.{0, 0} (ZMod 3) Ψ.hom fb fb hΨfb.symm).hom
    ∃ eX : (etaleModuleExtensionByZero.{0, 0} (ZMod 3) jU).obj ℱ_V ≅
        (etaleModuleDirectImage.{0, 0} (ZMod 3) fb).obj X_C,
      (etaleModuleExtensionByZero.{0, 0} (ZMod 3) jU).map
          (locallyConstantPushforwardMap (ZMod 3) (ULift.{1} (ZMod 3)) f f a.hom ha) ≫ eX.hom =
        eX.hom ≫
          (etaleModuleDirectImage.{0, 0} (ZMod 3) fb).map
            (extensionByZeroTwist (ZMod 3) jV a.hom Ψ.hom sqΨ G0 ε0) ≫ ρ.app X_C := by
  intro ℱ_V X_C ρ
  let eU : (etaleModuleDirectImage.{0, 0} (ZMod 3) f).obj
        ((etaleModuleRestriction.{0, 0} (ZMod 3) jV).obj G0) ≅ ℱ_V :=
    (etaleModuleDirectImage.{0, 0} (ZMod 3) f).mapIso eV
  have heU : eU.hom ≫ locallyConstantPushforwardMap (ZMod 3) (ULift.{1} (ZMod 3)) f f a.hom ha =
      directImageTwist (ZMod 3) f a.hom ha ((etaleModuleRestriction.{0, 0} (ZMod 3) jV).obj G0)
        (restrictionTwist (ZMod 3) jV a.hom Ψ.hom sqΨ G0 ε0) ≫ eU.hom := by
    have hnat := directImageTwist_naturality (ZMod 3) f a.hom ha
      (restrictionTwist (ZMod 3) jV a.hom Ψ.hom sqΨ G0 ε0)
      (locallyConstantToDirectImage (ZMod 3) (ULift.{1} (ZMod 3)) a.hom) eV.hom heV
    have hpush := locallyConstantPushforwardMap_eq_map_comp (ZMod 3) (ULift.{1} (ZMod 3)) f a.hom ha
    change (etaleModuleDirectImage.{0, 0} (ZMod 3) f).map eV.hom ≫ _ = _
    rw [hpush]
    exact hnat
  have : IsIso (extensionByZeroDirectImageMap (ZMod 3) jU jV f fb sq
      ((etaleModuleRestriction.{0, 0} (ZMod 3) jV).obj G0)) :=
    isIso_extensionByZeroDirectImageMap_of_isOpenImmersion (ZMod 3) jU jV f fb sq _
  let extIso : (etaleModuleExtensionByZero.{0, 0} (ZMod 3) jU).obj
        ((etaleModuleDirectImage.{0, 0} (ZMod 3) f).obj
          ((etaleModuleRestriction.{0, 0} (ZMod 3) jV).obj G0)) ≅
      (etaleModuleDirectImage.{0, 0} (ZMod 3) fb).obj X_C :=
    asIso (extensionByZeroDirectImageMap (ZMod 3) jU jV f fb sq _)
  let eX : (etaleModuleExtensionByZero.{0, 0} (ZMod 3) jU).obj ℱ_V ≅
      (etaleModuleDirectImage.{0, 0} (ZMod 3) fb).obj X_C :=
    (etaleModuleExtensionByZero.{0, 0} (ZMod 3) jU).mapIso eU.symm ≪≫ extIso
  refine ⟨eX, ?_⟩
  have heU_inv : locallyConstantPushforwardMap (ZMod 3) (ULift.{1} (ZMod 3)) f f a.hom ha ≫ eU.inv =
      eU.inv ≫ directImageTwist (ZMod 3) f a.hom ha
        ((etaleModuleRestriction.{0, 0} (ZMod 3) jV).obj G0)
        (restrictionTwist (ZMod 3) jV a.hom Ψ.hom sqΨ G0 ε0) := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact heU
  have hcomp_ext := extensionByZeroDirectImageMap_comp_extensionByZeroTwist (ZMod 3) jU jV f fb
    sq a.hom Ψ.hom sqΨ hΨfb ha G0 ε0
  dsimp only [eX, extIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, asIso_hom]
  rw [← Category.assoc, ← (etaleModuleExtensionByZero.{0, 0} (ZMod 3) jU).map_comp, heU_inv,
    (etaleModuleExtensionByZero.{0, 0} (ZMod 3) jU).map_comp, Category.assoc]
  exact congrArg (_ ≫ ·) hcomp_ext

/-- Helper 1b for `coverOpenHcIso_intertwines_pushforward`: sheaf-level isomorphism
`(jU)_! (f_* 𝓛_V(ZMod 3)) ≅ (C.fb)_* ((C.j)_! (C.j)⁻¹ (C.q)⁻¹ ΛK)` intertwining the deck
automorphism pushforward with `openCurveSelfMapSheafTwist`. -/
private lemma coverOpenHc_sheaf_iso
    {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    {X U V : Scheme.{0}} (gX : X ⟶ Spec (.of K))
    [IsCurve K gX] [Smooth gX] [IsProper gX]
    (jU : U ⟶ X) [IsOpenImmersion jU]
    {fU : U ⟶ Spec (.of K)} (hfU : jU ≫ gX = fU)
    (f : V ⟶ U) [IsFinite f] [Etale f] [ConnectedSpace V]
    (C : CoverCompactification K gX jU f)
    (a : V ≅ V) (ha : a.hom ≫ f = f) :
    let Ψ := C.extendIso fU hfU a ha
    let hΨ : Ψ.hom ≫ C.q = C.q := C.extend_comp_q fU hfU a.hom ha
    let sqΨ : IsPullback a.hom C.j C.j Ψ.hom := C.isPullback_extend fU hfU a ha
    let hΨfb : Ψ.hom ≫ C.fb = C.fb := C.extend_comp_fb fU hfU a.hom ha
    let ΛK : EtaleModules.{0, 0} (ZMod 3) (Spec (.of K)) :=
      Stacks.Cohomology.GlobalSections.constantModuleSheaf (ZMod 3) (Spec (.of K)).smallEtaleTopology
    let G0 : EtaleModules.{0, 0} (ZMod 3) C.Vb := (etaleModuleInverseImage.{0, 0} (ZMod 3) C.q).obj ΛK
    let ℱ_V : EtaleModules.{0, 0} (ZMod 3) U :=
      (etaleModuleDirectImage.{0, 0} (ZMod 3) f).obj
        (smallEtaleLocallyConstantMapsModuleSheaf.{0, 0} (ZMod 3) V (ULift.{1} (ZMod 3)))
    let X_C : EtaleModules.{0, 0} (ZMod 3) C.Vb :=
      (etaleModuleExtensionByZero.{0, 0} (ZMod 3) C.j).obj
        ((etaleModuleRestriction.{0, 0} (ZMod 3) C.j).obj G0)
    let ρ : etaleModuleDirectImage.{0, 0} (ZMod 3) Ψ.hom ⋙
          etaleModuleDirectImage.{0, 0} (ZMod 3) C.fb ⟶
        etaleModuleDirectImage.{0, 0} (ZMod 3) C.fb ⋙ 𝟭 (EtaleModules.{0, 0} (ZMod 3) X) :=
      (etaleModuleDirectImageComp.{0, 0} (ZMod 3) Ψ.hom C.fb C.fb hΨfb.symm).hom
    ∃ eX : (etaleModuleExtensionByZero.{0, 0} (ZMod 3) jU).obj ℱ_V ≅
        (etaleModuleDirectImage.{0, 0} (ZMod 3) C.fb).obj X_C,
      (etaleModuleExtensionByZero.{0, 0} (ZMod 3) jU).map
          (locallyConstantPushforwardMap (ZMod 3) (ULift.{1} (ZMod 3)) f f a.hom ha) ≫ eX.hom =
        eX.hom ≫
          (etaleModuleDirectImage.{0, 0} (ZMod 3) C.fb).map
            (openCurveSelfMapSheafTwist C.q C.j a Ψ hΨ sqΨ) ≫ ρ.app X_C := by
  intro Ψ hΨ sqΨ hΨfb ΛK G0 ℱ_V X_C ρ
  obtain ⟨eV, heV⟩ := coverOpenHc_eV_iso gX jU hfU f C a ha
  exact coverOpenHc_sheaf_iso_general jU C.j f C.fb C.isPullback.flip a Ψ ha hΨfb sqΨ G0
    ((selfMapTwist.{0, 0} (ZMod 3) C.q Ψ.hom hΨ).app ΛK) eV heV

/-- Pure abelian-category helper for `coverOpenHc_complex_iso`: abstracts all sheaf functors so the
kernel checks the `singlePlusFunctor` / `twistTransferMap` diagrams without unfolding `EtaleModules`. -/
private lemma coverOpenHc_complex_iso_general.{u, v}
    {𝒜 ℬ 𝒞 𝒟 : Type u} [Category.{v} 𝒜] [Abelian 𝒜] [Category.{v} ℬ] [Abelian ℬ]
    [Category.{v} 𝒞] [Abelian 𝒞] [Category.{v} 𝒟] [Abelian 𝒟]
    (q_inv : 𝒜 ⥤ ℬ) [q_inv.Additive]
    (j_res : ℬ ⥤ 𝒞) [j_res.Additive]
    (j_ext : 𝒞 ⥤ ℬ) [j_ext.Additive]
    (P' : ℬ ⥤ ℬ) [P'.Additive]
    (G : ℬ ⥤ 𝒟) [G.Additive]
    (ρ : P' ⋙ G ⟶ G ⋙ 𝟭 𝒟)
    (ΛK : 𝒜) (Y_U : 𝒟) (φ : Y_U ⟶ Y_U)
    (τ : j_ext.obj (j_res.obj (q_inv.obj ΛK)) ⟶ P'.obj (j_ext.obj (j_res.obj (q_inv.obj ΛK))))
    (τ_C :
      j_ext.mapCochainComplexPlus.obj
        (j_res.mapCochainComplexPlus.obj
          (q_inv.mapCochainComplexPlus.obj
            ((Stacks.DerivedIndexing.singlePlusFunctor 𝒜 0).obj ΛK))) ⟶
      P'.mapCochainComplexPlus.obj
        (j_ext.mapCochainComplexPlus.obj
          (j_res.mapCochainComplexPlus.obj
            (q_inv.mapCochainComplexPlus.obj
              ((Stacks.DerivedIndexing.singlePlusFunctor 𝒜 0).obj ΛK)))))
    (hτ0 :
      j_ext.map (j_res.map (q_inv.map
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 ΛK).hom)) ≫ τ =
        τ_C.hom.f 0 ≫ P'.map (j_ext.map (j_res.map (q_inv.map
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 ΛK).hom))))
    (eX : Y_U ≅ G.obj (j_ext.obj (j_res.obj (q_inv.obj ΛK))))
    (heX : φ ≫ eX.hom = eX.hom ≫ G.map τ ≫ ρ.app (j_ext.obj (j_res.obj (q_inv.obj ΛK)))) :
    let C₀ := (Stacks.DerivedIndexing.singlePlusFunctor 𝒜 0).obj ΛK
    let K_C : CochainComplex.Plus ℬ :=
      j_ext.mapCochainComplexPlus.obj
        (j_res.mapCochainComplexPlus.obj (q_inv.mapCochainComplexPlus.obj C₀))
    let K_U : CochainComplex.Plus 𝒟 :=
      (Stacks.DerivedIndexing.singlePlusFunctor 𝒟 0).obj Y_U
    let φ_U : K_U ⟶ K_U :=
      (Stacks.DerivedIndexing.singlePlusFunctor 𝒟 0).map φ
    ∃ eCpx : K_U ≅ G.mapCochainComplexPlus.obj K_C,
      φ_U ≫ eCpx.hom =
        eCpx.hom ≫ (G.mapCochainComplexPlus.map τ_C ≫
          Functor.twistTransferMap (𝟭 𝒟) P' G ρ K_C) := by
  intro C₀ K_C K_U φ_U
  let G0 : ℬ := q_inv.obj ΛK
  let X_C : ℬ := j_ext.obj (j_res.obj G0)
  let eKC_single : K_C ≅ (Stacks.DerivedIndexing.singlePlusFunctor ℬ 0).obj X_C :=
    j_ext.mapCochainComplexPlus.mapIso
      (j_res.mapCochainComplexPlus.mapIso
        (mapCochainComplexPlusSinglePlusIso q_inv ΛK) ≪≫
        mapCochainComplexPlusSinglePlusIso j_res G0) ≪≫
      mapCochainComplexPlusSinglePlusIso j_ext (j_res.obj G0)
  let eCpx : K_U ≅ G.mapCochainComplexPlus.obj K_C :=
    (Stacks.DerivedIndexing.singlePlusFunctor 𝒟 0).mapIso eX ≪≫
      (mapCochainComplexPlusSinglePlusIso G X_C).symm ≪≫
      G.mapCochainComplexPlus.mapIso eKC_single.symm
  refine ⟨eCpx, ?_⟩
  have hKC_nat : τ_C ≫ P'.mapCochainComplexPlus.map eKC_single.hom =
      eKC_single.hom ≫
        (Stacks.DerivedIndexing.singlePlusFunctor ℬ 0).map τ ≫
        (mapCochainComplexPlusSinglePlusIso P' X_C).inv := by
    apply ObjectProperty.hom_ext
    apply HomologicalComplex.hom_ext
    intro n
    by_cases hn : n = 0
    · subst hn
      let s0 := (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 ΛK).hom
      have heKC0 : eKC_single.hom.hom.f 0 =
          j_ext.map (j_res.map (q_inv.map s0)) ≫
            (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X_C).inv := by
        have ha1 : ((HomologicalComplex.singleMapHomologicalComplex q_inv (ComplexShape.up ℤ) 0).hom.app ΛK).f 0 =
            q_inv.map s0 ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 G0).inv :=
          HomologicalComplex.singleMapHomologicalComplex_hom_app_self q_inv _ 0 ΛK
        have ha2 : ((HomologicalComplex.singleMapHomologicalComplex j_res (ComplexShape.up ℤ) 0).hom.app G0).f 0 =
            j_res.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 G0).hom ≫
              (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (j_res.obj G0)).inv :=
          HomologicalComplex.singleMapHomologicalComplex_hom_app_self j_res _ 0 G0
        have ha3 : ((HomologicalComplex.singleMapHomologicalComplex j_ext (ComplexShape.up ℤ) 0).hom.app (j_res.obj G0)).f 0 =
            j_ext.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (j_res.obj G0)).hom ≫
              (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X_C).inv :=
          HomologicalComplex.singleMapHomologicalComplex_hom_app_self j_ext _ 0 (j_res.obj G0)
        have heKC_f : eKC_single.hom.hom.f 0 =
            j_ext.map (j_res.map (((HomologicalComplex.singleMapHomologicalComplex q_inv (ComplexShape.up ℤ) 0).hom.app ΛK).f 0) ≫
              ((HomologicalComplex.singleMapHomologicalComplex j_res (ComplexShape.up ℤ) 0).hom.app G0).f 0) ≫
              ((HomologicalComplex.singleMapHomologicalComplex j_ext (ComplexShape.up ℤ) 0).hom.app (j_res.obj G0)).f 0 := by
          simp only [eKC_single, mapCochainComplexPlusSinglePlusIso, Iso.trans_hom, Functor.mapIso_hom,
            ObjectProperty.FullSubcategory.comp_hom,
            HomologicalComplex.comp_f, mapCochainComplexPlus_map_hom_f]
          rfl
        rw [heKC_f, ha1, ha2, ha3]
        have hc1 : j_res.map (q_inv.map s0 ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 G0).inv) ≫
            j_res.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 G0).hom ≫
            (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (j_res.obj G0)).inv =
            j_res.map (q_inv.map s0) ≫
            (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (j_res.obj G0)).inv := by
          rw [← Category.assoc, ← j_res.map_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
        rw [hc1, ← Category.assoc, ← j_ext.map_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      have hP'0 : (mapCochainComplexPlusSinglePlusIso P' X_C).inv.hom.f 0 =
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (P'.obj X_C)).hom ≫
            P'.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X_C).inv :=
        HomologicalComplex.singleMapHomologicalComplex_inv_app_self P' (ComplexShape.up ℤ) 0 X_C
      have h0_eq :
          τ_C.hom.f 0 ≫
            P'.map (j_ext.map (j_res.map (q_inv.map s0)) ≫
              (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X_C).inv) =
          (j_ext.map (j_res.map (q_inv.map s0)) ≫
            (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X_C).inv) ≫
            ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X_C).hom ≫
              τ ≫
              (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (P'.obj X_C)).inv) ≫
            ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (P'.obj X_C)).hom ≫
              P'.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X_C).inv) := by
        rw [P'.map_comp, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, Category.assoc,
          Iso.inv_hom_id_assoc, ← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ P'.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X_C).inv)
          hτ0.symm
      exact (congrArg (· ≫ P'.map (eKC_single.hom.hom.f 0)) rfl).trans
        ((congrArg (_ ≫ P'.map ·) heKC0).trans
          (h0_eq.trans
            ((congrArg (· ≫ _) heKC0.symm).trans
              (congrArg (eKC_single.hom.hom.f 0 ≫ ·)
                ((congrArg (· ≫ _) (HomologicalComplex.single_map_f_self _ 0 _).symm).trans
                  (congrArg (_ ≫ ·) hP'0.symm))))))
    · have hz : IsZero (K_C.obj.X n) := by
        refine j_ext.map_isZero (j_res.map_isZero (q_inv.map_isZero ?_))
        exact HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 ΛK n hn
      exact hz.eq_of_src _ _
  have hKC_inv : eKC_single.inv ≫ τ_C =
      (Stacks.DerivedIndexing.singlePlusFunctor ℬ 0).map τ ≫
        (mapCochainComplexPlusSinglePlusIso P' X_C).inv ≫
        P'.mapCochainComplexPlus.map eKC_single.inv := by
    rw [Iso.inv_comp_eq]
    calc τ_C = τ_C ≫ P'.mapCochainComplexPlus.map (eKC_single.hom ≫ eKC_single.inv) := by
            rw [Iso.hom_inv_id, P'.mapCochainComplexPlus.map_id, Category.comp_id]
      _ = (τ_C ≫ P'.mapCochainComplexPlus.map eKC_single.hom) ≫
            P'.mapCochainComplexPlus.map eKC_single.inv := by
            rw [P'.mapCochainComplexPlus.map_comp, Category.assoc]
      _ = _ := by rw [hKC_nat]; simp only [Category.assoc]
  have hρ_nat : G.mapCochainComplexPlus.map (P'.mapCochainComplexPlus.map eKC_single.inv) ≫
        Functor.twistTransferMap (𝟭 𝒟) P' G ρ K_C =
      Functor.twistTransferMap (𝟭 𝒟) P' G ρ
          ((Stacks.DerivedIndexing.singlePlusFunctor ℬ 0).obj X_C) ≫
        G.mapCochainComplexPlus.map eKC_single.inv := by
    apply ObjectProperty.hom_ext
    ext n : 1
    exact ρ.naturality (eKC_single.inv.hom.f n)
  have hsingle_ρ : (mapCochainComplexPlusSinglePlusIso G X_C).inv ≫
        G.mapCochainComplexPlus.map
          ((Stacks.DerivedIndexing.singlePlusFunctor ℬ 0).map τ ≫
            (mapCochainComplexPlusSinglePlusIso P' X_C).inv) ≫
        Functor.twistTransferMap (𝟭 𝒟) P' G ρ
          ((Stacks.DerivedIndexing.singlePlusFunctor ℬ 0).obj X_C) =
      (Stacks.DerivedIndexing.singlePlusFunctor 𝒟 0).map (G.map τ ≫ ρ.app X_C) ≫
        (mapCochainComplexPlusSinglePlusIso G X_C).inv := by
    apply ObjectProperty.hom_ext
    apply HomologicalComplex.hom_ext
    intro n
    by_cases hn : n = 0
    · subst hn
      have hG0 : (mapCochainComplexPlusSinglePlusIso G X_C).inv.hom.f 0 =
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (G.obj X_C)).hom ≫
            G.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X_C).inv :=
        HomologicalComplex.singleMapHomologicalComplex_inv_app_self G (ComplexShape.up ℤ) 0 X_C
      have hP'0 : (mapCochainComplexPlusSinglePlusIso P' X_C).inv.hom.f 0 =
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (P'.obj X_C)).hom ≫
            P'.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X_C).inv :=
        HomologicalComplex.singleMapHomologicalComplex_inv_app_self P' (ComplexShape.up ℤ) 0 X_C
      have hnat_ρ0 := ρ.naturality (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X_C).inv
      have h0_eq :
          ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (G.obj X_C)).hom ≫
            G.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X_C).inv) ≫
          G.map (((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X_C).hom ≫
              τ ≫
              (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (P'.obj X_C)).inv) ≫
            ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (P'.obj X_C)).hom ≫
              P'.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X_C).inv)) ≫
          ρ.app (((HomologicalComplex.single ℬ (ComplexShape.up ℤ) 0).obj X_C).X 0) =
        ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (G.obj X_C)).hom ≫
          (G.map τ ≫ ρ.app X_C) ≫
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (G.obj X_C)).inv) ≫
        ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (G.obj X_C)).hom ≫
          G.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X_C).inv) := by
        have h_in : ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X_C).hom ≫
              τ ≫
              (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (P'.obj X_C)).inv) ≫
            ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (P'.obj X_C)).hom ≫
              P'.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X_C).inv) =
            (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X_C).hom ≫
              τ ≫
              P'.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X_C).inv := by
          rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
        have h_mid : G.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X_C).inv ≫
              G.map ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X_C).hom ≫
                τ ≫
                P'.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X_C).inv) ≫
              ρ.app (((HomologicalComplex.single ℬ (ComplexShape.up ℤ) 0).obj X_C).X 0) =
            (G.map τ ≫ ρ.app X_C) ≫
              G.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X_C).inv := by
          change G.map (P'.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X_C).inv) ≫
              ρ.app _ = ρ.app X_C ≫ G.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X_C).inv
            at hnat_ρ0
          rw [← G.map_comp_assoc, Iso.inv_hom_id_assoc, G.map_comp, Category.assoc, hnat_ρ0,
            ← Category.assoc]
        rw [h_in, Category.assoc, h_mid, Category.assoc, Category.assoc, Category.assoc,
          Iso.inv_hom_id_assoc, Category.assoc]
      let mG := G.map (((HomologicalComplex.single ℬ (ComplexShape.up ℤ) 0).map τ).f 0 ≫
          (mapCochainComplexPlusSinglePlusIso P' X_C).inv.hom.f 0) ≫
        ρ.app (((HomologicalComplex.single ℬ (ComplexShape.up ℤ) 0).obj X_C).X 0)
      have hL1 : ((mapCochainComplexPlusSinglePlusIso G X_C).inv ≫
            G.mapCochainComplexPlus.map
              ((Stacks.DerivedIndexing.singlePlusFunctor ℬ 0).map τ ≫
                (mapCochainComplexPlusSinglePlusIso P' X_C).inv) ≫
            Functor.twistTransferMap (𝟭 𝒟) P' G ρ
              ((Stacks.DerivedIndexing.singlePlusFunctor ℬ 0).obj X_C)).hom.f 0 =
          ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (G.obj X_C)).hom ≫
            G.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X_C).inv) ≫ mG :=
        congrArg (· ≫ mG) hG0
      have hL2 : ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (G.obj X_C)).hom ≫
            G.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X_C).inv) ≫ mG =
          ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (G.obj X_C)).hom ≫
            G.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X_C).inv) ≫
          G.map (((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X_C).hom ≫
              τ ≫
              (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (P'.obj X_C)).inv) ≫
            ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (P'.obj X_C)).hom ≫
              P'.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X_C).inv)) ≫
          ρ.app (((HomologicalComplex.single ℬ (ComplexShape.up ℤ) 0).obj X_C).X 0) :=
        congrArg (fun x => ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (G.obj X_C)).hom ≫
            G.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X_C).inv) ≫
            G.map x ≫ ρ.app _)
          ((congrArg (· ≫ _) (HomologicalComplex.single_map_f_self _ 0 _)).trans
            (congrArg (_ ≫ ·) hP'0))
      exact hL1.trans (hL2.trans (h0_eq.trans
        ((congrArg (· ≫ _) (HomologicalComplex.single_map_f_self _ 0 _).symm).trans
          (congrArg (_ ≫ ·) hG0.symm))))
    · have hz : IsZero (((Stacks.DerivedIndexing.singlePlusFunctor 𝒟 0).obj (G.obj X_C)).obj.X n) :=
        HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (G.obj X_C) n hn
      exact hz.eq_of_src _ _
  dsimp only [eCpx, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  calc φ_U ≫ (Stacks.DerivedIndexing.singlePlusFunctor 𝒟 0).map eX.hom ≫
          (mapCochainComplexPlusSinglePlusIso G X_C).inv ≫
          G.mapCochainComplexPlus.map eKC_single.inv
      = ((Stacks.DerivedIndexing.singlePlusFunctor 𝒟 0).map (φ ≫ eX.hom)) ≫
          (mapCochainComplexPlusSinglePlusIso G X_C).inv ≫
          G.mapCochainComplexPlus.map eKC_single.inv := by
        rw [← Category.assoc, ← Functor.map_comp]
    _ = (Stacks.DerivedIndexing.singlePlusFunctor 𝒟 0).map eX.hom ≫
          ((Stacks.DerivedIndexing.singlePlusFunctor 𝒟 0).map (G.map τ ≫ ρ.app X_C) ≫
          (mapCochainComplexPlusSinglePlusIso G X_C).inv) ≫
          G.mapCochainComplexPlus.map eKC_single.inv := by
        rw [heX, Functor.map_comp, Category.assoc, Category.assoc]
    _ = (Stacks.DerivedIndexing.singlePlusFunctor 𝒟 0).map eX.hom ≫
          (mapCochainComplexPlusSinglePlusIso G X_C).inv ≫
          G.mapCochainComplexPlus.map
            ((Stacks.DerivedIndexing.singlePlusFunctor ℬ 0).map τ ≫
              (mapCochainComplexPlusSinglePlusIso P' X_C).inv) ≫
          (Functor.twistTransferMap (𝟭 𝒟) P' G ρ
            ((Stacks.DerivedIndexing.singlePlusFunctor ℬ 0).obj X_C) ≫
          G.mapCochainComplexPlus.map eKC_single.inv) := by
        rw [← hsingle_ρ]; simp only [Category.assoc]
    _ = (Stacks.DerivedIndexing.singlePlusFunctor 𝒟 0).map eX.hom ≫
          (mapCochainComplexPlusSinglePlusIso G X_C).inv ≫
          (G.mapCochainComplexPlus.map (eKC_single.inv ≫ τ_C)) ≫
          Functor.twistTransferMap (𝟭 𝒟) P' G ρ K_C := by
        rw [← hρ_nat, hKC_inv]
        simp only [G.mapCochainComplexPlus.map_comp, Category.assoc]
    _ = _ := by
        rw [G.mapCochainComplexPlus.map_comp]; simp only [Category.assoc]

/-- Helper 2 for `coverOpenHcIso_intertwines_pushforward`: bounded-below complex isomorphism
`singlePlus 0 ((jU)_! ℱ_V) ≅ (C.fb)_* K_C` intertwining pushforward with the transferred twist. -/
private lemma coverOpenHc_complex_iso
    {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    {X U V : Scheme.{0}} (gX : X ⟶ Spec (.of K))
    [IsCurve K gX] [Smooth gX] [IsProper gX]
    (jU : U ⟶ X) [IsOpenImmersion jU]
    {fU : U ⟶ Spec (.of K)} (hfU : jU ≫ gX = fU)
    (f : V ⟶ U) [IsFinite f] [Etale f] [ConnectedSpace V]
    (C : CoverCompactification K gX jU f)
    (a : V ≅ V) (ha : a.hom ≫ f = f) :
    let Ψ := C.extendIso fU hfU a ha
    let hΨ : Ψ.hom ≫ C.q = C.q := C.extend_comp_q fU hfU a.hom ha
    let sqΨ : IsPullback a.hom C.j C.j Ψ.hom := C.isPullback_extend fU hfU a ha
    let hΨfb : Ψ.hom ≫ C.fb = C.fb := C.extend_comp_fb fU hfU a.hom ha
    let ΛK : EtaleModules.{0, 0} (ZMod 3) (Spec (.of K)) :=
      Stacks.Cohomology.GlobalSections.constantModuleSheaf (ZMod 3) (Spec (.of K)).smallEtaleTopology
    let C₀ := (Stacks.DerivedIndexing.singlePlusFunctor _ 0).obj ΛK
    let ℱ_V : EtaleModules.{0, 0} (ZMod 3) U :=
      (etaleModuleDirectImage.{0, 0} (ZMod 3) f).obj
        (smallEtaleLocallyConstantMapsModuleSheaf.{0, 0} (ZMod 3) V (ULift.{1} (ZMod 3)))
    let G := etaleModuleDirectImage.{0, 0} (ZMod 3) C.fb
    let P' := etaleModuleDirectImage.{0, 0} (ZMod 3) Ψ.hom
    let ρ : P' ⋙ G ⟶ G ⋙ 𝟭 (EtaleModules.{0, 0} (ZMod 3) X) :=
      (etaleModuleDirectImageComp.{0, 0} (ZMod 3) Ψ.hom C.fb C.fb hΨfb.symm).hom
    let K_C : CochainComplex.Plus (EtaleModules.{0, 0} (ZMod 3) C.Vb) :=
      (etaleModuleExtensionByZero.{0, 0} (ZMod 3) C.j).mapCochainComplexPlus.obj
        ((etaleModuleRestriction.{0, 0} (ZMod 3) C.j).mapCochainComplexPlus.obj
          ((etaleModuleInverseImage.{0, 0} (ZMod 3) C.q).mapCochainComplexPlus.obj C₀))
    let τ_C : K_C ⟶ P'.mapCochainComplexPlus.obj K_C :=
      Functor.plusTwist P' K_C.property (openCurveSelfMapComplexTwist C.q C.j a Ψ hΨ sqΨ)
    let K_U : CochainComplex.Plus (EtaleModules.{0, 0} (ZMod 3) X) :=
      (Stacks.DerivedIndexing.singlePlusFunctor (EtaleModules.{0, 0} (ZMod 3) X) 0).obj
        ((etaleModuleExtensionByZero.{0, 0} (ZMod 3) jU).obj ℱ_V)
    let φ_U : K_U ⟶ K_U :=
      (Stacks.DerivedIndexing.singlePlusFunctor _ 0).map
        ((etaleModuleExtensionByZero.{0, 0} (ZMod 3) jU).map
          (locallyConstantPushforwardMap (ZMod 3) (ULift.{1} (ZMod 3)) f f a.hom ha))
    ∃ eCpx : K_U ≅ G.mapCochainComplexPlus.obj K_C,
      φ_U ≫ eCpx.hom =
        eCpx.hom ≫ (G.mapCochainComplexPlus.map τ_C ≫
          Functor.twistTransferMap (𝟭 _) P' G ρ K_C) := by
  intro Ψ hΨ sqΨ hΨfb ΛK C₀ ℱ_V G P' ρ K_C τ_C K_U φ_U
  obtain ⟨eX, heX⟩ := coverOpenHc_sheaf_iso gX jU hfU f C a ha
  let s0 := (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 ΛK).hom
  have hnat_self := (selfMapTwist.{0, 0} (ZMod 3) C.q Ψ.hom hΨ).naturality s0
  have hτ0 := extensionByZeroTwist_naturality (ZMod 3) C.j a.hom Ψ.hom sqΨ
    ((selfMapTwist.{0, 0} (ZMod 3) C.q Ψ.hom hΨ).app _)
    ((selfMapTwist.{0, 0} (ZMod 3) C.q Ψ.hom hΨ).app ΛK)
    ((etaleModuleInverseImage.{0, 0} (ZMod 3) C.q).map s0) hnat_self
  exact coverOpenHc_complex_iso_general
    (etaleModuleInverseImage.{0, 0} (ZMod 3) C.q)
    (etaleModuleRestriction.{0, 0} (ZMod 3) C.j)
    (etaleModuleExtensionByZero.{0, 0} (ZMod 3) C.j)
    P' G ρ ΛK ((etaleModuleExtensionByZero.{0, 0} (ZMod 3) jU).obj ℱ_V)
    ((etaleModuleExtensionByZero.{0, 0} (ZMod 3) jU).map
      (locallyConstantPushforwardMap (ZMod 3) (ULift.{1} (ZMod 3)) f f a.hom ha))
    (openCurveSelfMapSheafTwist C.q C.j a Ψ hΨ sqΨ)
    τ_C hτ0 eX heX

/-- **Cover Open-Curve `H_c` Comparison (`coverOpenHcIso_intertwines_pushforward`)**:
For a connected finite étale cover `f : V ⟶ U` of an open `jU : U ⟶ X` of a smooth proper curve
`gX : X ⟶ Spec K`, with smooth projective compactification `C : CoverCompactification K gX jU f`
and deck automorphism `a : V ≅ V` over `U` extending to `Ψ := C.extendIso fU rfl a ha`,
there is an isomorphism
`H_c^i(U, f_* 𝓛_V(ZMod 3)) ≅ H^i(openCurveSelfMapCohomology C.q C.j)`
intertwining `H_c^i(locallyConstantPushforwardMap a)` with `H^i(openCurveSelfMapEndo C.q C.j a Ψ)`. -/
theorem coverOpenHcIso_intertwines_pushforward
    {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    {X U V : Scheme.{0}} (gX : X ⟶ Spec (.of K))
    [IsCurve K gX] [Smooth gX] [IsProper gX]
    (jU : U ⟶ X) [IsOpenImmersion jU]
    {fU : U ⟶ Spec (.of K)} (hfU : jU ≫ gX = fU)
    [LocallyOfFiniteType fU] [QuasiCompact fU] [IsSeparated fU]
    (jU_comp : CompactificationOf (Over.mk fU))
    (f : V ⟶ U) [IsFinite f] [Etale f] [ConnectedSpace V]
    (C : CoverCompactification K gX jU f)
    (a : V ≅ V) (ha : a.hom ≫ f = f) (i : ℤ) :
    let Ψ := C.extendIso fU hfU a ha
    let hΨ : Ψ.hom ≫ C.q = C.q := C.extend_comp_q fU hfU a.hom ha
    let sqΨ : IsPullback a.hom C.j C.j Ψ.hom := C.isPullback_extend fU hfU a ha
    let ℱ_V : EtaleModules.{0, 0} (ZMod 3) U :=
      (etaleModuleDirectImage.{0, 0} (ZMod 3) f).obj
        (smallEtaleLocallyConstantMapsModuleSheaf.{0, 0} (ZMod 3) V (ULift.{1} (ZMod 3)))
    ∃ e : (HcMod3 fU jU_comp i).obj ℱ_V ≅
        (DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} (ZMod 3)) i).obj
          (openCurveSelfMapCohomology C.q C.j),
      (HcMod3 fU jU_comp i).map
          (locallyConstantPushforwardMap (ZMod 3) (ULift.{1} (ZMod 3)) f f a.hom ha) ≫ e.hom =
        e.hom ≫ (DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} (ZMod 3)) i).map
          (openCurveSelfMapEndo C.q C.j a Ψ hΨ sqΨ) := by
  intro Ψ hΨ sqΨ ℱ_V
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian gX
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace gX
  have : IsNoetherian X := ⟨⟩
  have hnoethU : TopologicalSpace.NoetherianSpace U :=
    jU.isOpenEmbedding.isInducing.noetherianSpace
  have : CompactSpace U := ⟨TopologicalSpace.noetherianSpace_iff_isCompact.mp hnoethU Set.univ⟩
  have : QuasiSeparatedSpace U :=
    ⟨fun _ _ _ _ _ _ => TopologicalSpace.noetherianSpace_iff_isCompact.mp hnoethU _⟩
  have : QuasiCompact jU := ⟨fun W _ _ =>
    TopologicalSpace.noetherianSpace_iff_isCompact.mp hnoethU (jU ⁻¹' W)⟩
  let jU₀ : CompactificationOf (Over.mk fU) :=
    CompactificationOf.ofFactor (X₀ := Over.mk (𝟙 U)) jU gX fU hfU
  suffices h0 : ∃ e₀ : (HcMod3 fU jU₀ i).obj ℱ_V ≅
        (DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} (ZMod 3)) i).obj
          (openCurveSelfMapCohomology C.q C.j),
      (HcMod3 fU jU₀ i).map
          (locallyConstantPushforwardMap (ZMod 3) (ULift.{1} (ZMod 3)) f f a.hom ha) ≫ e₀.hom =
        e₀.hom ≫ (DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} (ZMod 3)) i).map
          (openCurveSelfMapEndo C.q C.j a Ψ hΨ sqΨ) by
    obtain ⟨e₀, he₀⟩ := h0
    let cIso := (HcMod3_compactificationIso fU jU_comp jU₀ i).app ℱ_V
    have hnat := (HcMod3_compactificationIso fU jU_comp jU₀ i).hom.naturality
      (locallyConstantPushforwardMap (ZMod 3) (ULift.{1} (ZMod 3)) f f a.hom ha)
    refine ⟨cIso ≪≫ e₀, ?_⟩
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ e₀.hom) hnat).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (cIso.hom ≫ ·) he₀).trans (Category.assoc _ _ _).symm)))
  let ΛK : EtaleModules.{0, 0} (ZMod 3) (Spec (.of K)) :=
    Stacks.Cohomology.GlobalSections.constantModuleSheaf (ZMod 3) (Spec (.of K)).smallEtaleTopology
  let C₀ := (Stacks.DerivedIndexing.singlePlusFunctor _ 0).obj ΛK
  have hΨfb : Ψ.hom ≫ C.fb = C.fb := C.extend_comp_fb fU hfU a.hom ha
  let F₁ := etaleModuleDirectImage.{0, 0} (ZMod 3) gX
  let F₁' := etaleModuleDirectImage.{0, 0} (ZMod 3) C.q
  let F₂ := etaleModuleGlobalSections.{0, 0} (ZMod 3) (Spec (.of K))
  let G := etaleModuleDirectImage.{0, 0} (ZMod 3) C.fb
  let P' := etaleModuleDirectImage.{0, 0} (ZMod 3) Ψ.hom
  have : PreservesFiniteColimits G :=
    ((exactFunctor_iff _).1 (etaleModuleDirectImage_exact_of_isIntegralHom (ZMod 3) C.fb)).2
  let ρ : P' ⋙ G ⟶ G ⋙ 𝟭 (EtaleModules.{0, 0} (ZMod 3) X) :=
    (etaleModuleDirectImageComp.{0, 0} (ZMod 3) Ψ.hom C.fb C.fb hΨfb.symm).hom
  let θ' := selfMapDirectImageComp.{0, 0} (ZMod 3) C.q Ψ.hom hΨ
  let γ : G ⋙ F₁ ≅ F₁' := etaleModuleDirectImageComp.{0, 0} (ZMod 3) C.fb gX C.q C.hq.symm
  have hθ : ∀ S : EtaleModules.{0, 0} (ZMod 3) C.Vb,
      F₁.map (ρ.app S) ≫ (Iso.refl F₁).hom.app (G.obj S) ≫ γ.hom.app S =
        γ.hom.app (P'.obj S) ≫ θ'.hom.app S := fun S => by
    have hass := smallEtalePushforwardComp'_assoc Ψ.hom C.fb gX C.fb hΨfb.symm C.q C.hq.symm
      C.q C.hq.symm hΨ.symm (ModuleCat.{1} (ZMod 3))
    have hS := congrArg (fun e => e.hom.app S) hass
    simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
      Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.associator_hom_app, Category.id_comp] at hS
    simp only [Iso.refl_hom, NatTrans.id_app]
    exact hS
  let K_C : CochainComplex.Plus (EtaleModules.{0, 0} (ZMod 3) C.Vb) :=
    (etaleModuleExtensionByZero.{0, 0} (ZMod 3) C.j).mapCochainComplexPlus.obj
      ((etaleModuleRestriction.{0, 0} (ZMod 3) C.j).mapCochainComplexPlus.obj
        ((etaleModuleInverseImage.{0, 0} (ZMod 3) C.q).mapCochainComplexPlus.obj C₀))
  let τ_C : K_C ⟶ P'.mapCochainComplexPlus.obj K_C :=
    Functor.plusTwist P' K_C.property (openCurveSelfMapComplexTwist C.q C.j a Ψ hΨ sqΨ)
  obtain ⟨eTrans, heTrans⟩ := derivedTwistEndo_transfer_iso
    (𝟭 (EtaleModules.{0, 0} (ZMod 3) X)) F₁ P' F₁' F₂ G (Iso.refl F₁) θ' γ ρ hθ K_C τ_C
  obtain ⟨eCpx, heCpx_comm⟩ := coverOpenHc_complex_iso gX jU hfU f C a ha
  let K_U : CochainComplex.Plus (EtaleModules.{0, 0} (ZMod 3) X) :=
    (Stacks.DerivedIndexing.singlePlusFunctor (EtaleModules.{0, 0} (ZMod 3) X) 0).obj
      ((etaleModuleExtensionByZero.{0, 0} (ZMod 3) jU).obj ℱ_V)
  let φ_U : K_U ⟶ K_U :=
    (Stacks.DerivedIndexing.singlePlusFunctor _ 0).map
      ((etaleModuleExtensionByZero.{0, 0} (ZMod 3) jU).map
        (locallyConstantPushforwardMap (ZMod 3) (ULift.{1} (ZMod 3)) f f a.hom ha))
  let jU_ext := etaleModuleExtensionByZero.{0, 0} (ZMod 3) jU
  let S_V := (Stacks.DerivedIndexing.singlePlusFunctor (EtaleModules.{0, 0} (ZMod 3) U) 0).obj ℱ_V
  have hunit_iso : IsIso ((Functor.mapCochainComplexPlusDerivedUnit jU_ext).app S_V) :=
    isIso_mapCochainComplexPlusDerivedUnit_app jU_ext S_V fun _ => Functor.rightAcyclic_of_exact jU_ext _
  let eExt : (etaleModuleDerivedExtensionByZero.{0, 0} (ZMod 3) jU).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj ℱ_V) ≅
      DerivedCategory.Plus.Q.obj K_U :=
    (etaleModuleDerivedExtensionByZero.{0, 0} (ZMod 3) jU).mapIso
        ((DerivedCategory.Plus.quotientCompQhIso _).symm.app S_V) ≪≫
      (asIso ((Functor.mapCochainComplexPlusDerivedUnit jU_ext).app S_V)).symm ≪≫
      DerivedCategory.Plus.Q.mapIso (mapCochainComplexPlusSinglePlusIso jU_ext ℱ_V)
  let pV := locallyConstantPushforwardMap (ZMod 3) (ULift.{1} (ZMod 3)) f f a.hom ha
  have heExt_comm :
      (etaleModuleDerivedExtensionByZero.{0, 0} (ZMod 3) jU).map
          ((DerivedCategory.Plus.singleFunctor _ 0).map pV) ≫ eExt.hom =
        eExt.hom ≫ DerivedCategory.Plus.Q.map φ_U := by
    let pS := (Stacks.DerivedIndexing.singlePlusFunctor _ 0).map pV
    let m1 := (etaleModuleDerivedExtensionByZero.{0, 0} (ZMod 3) jU).map
      ((DerivedCategory.Plus.quotientCompQhIso _).inv.app S_V)
    let m2 := (asIso ((Functor.mapCochainComplexPlusDerivedUnit jU_ext).app S_V)).inv
    let m3 := DerivedCategory.Plus.Q.map (mapCochainComplexPlusSinglePlusIso jU_ext ℱ_V).hom
    have hq_nat : (etaleModuleDerivedExtensionByZero.{0, 0} (ZMod 3) jU).map
          ((DerivedCategory.Plus.singleFunctor _ 0).map pV) ≫ m1 =
        m1 ≫ jU_ext.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map pS) :=
      ((etaleModuleDerivedExtensionByZero.{0, 0} (ZMod 3) jU).map_comp _ _).symm.trans
        ((congrArg (etaleModuleDerivedExtensionByZero.{0, 0} (ZMod 3) jU).map
          ((DerivedCategory.Plus.quotientCompQhIso _).inv.naturality pS)).trans
          ((etaleModuleDerivedExtensionByZero.{0, 0} (ZMod 3) jU).map_comp _ _))
    have hu_inv : jU_ext.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map pS) ≫ m2 =
        m2 ≫ DerivedCategory.Plus.Q.map (jU_ext.mapCochainComplexPlus.map pS) := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, asIso_hom]
      exact ((Functor.mapCochainComplexPlusDerivedUnit jU_ext).naturality pS).symm
    have hsing_nat : DerivedCategory.Plus.Q.map (jU_ext.mapCochainComplexPlus.map pS) ≫ m3 =
        m3 ≫ DerivedCategory.Plus.Q.map φ_U :=
      (DerivedCategory.Plus.Q.map_comp _ _).symm.trans
        ((congrArg DerivedCategory.Plus.Q.map
          (ObjectProperty.hom_ext _
            ((HomologicalComplex.singleMapHomologicalComplex jU_ext (ComplexShape.up ℤ) 0).hom.naturality pV))).trans
          (DerivedCategory.Plus.Q.map_comp _ _))
    have hext_def : eExt.hom = m1 ≫ m2 ≫ m3 := rfl
    exact (congrArg (_ ≫ ·) hext_def).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ m2 ≫ m3) hq_nat).trans
          ((Category.assoc _ _ _).trans
            ((congrArg (m1 ≫ ·)
              ((Category.assoc _ _ _).symm.trans
                ((congrArg (· ≫ m3) hu_inv).trans
                  ((Category.assoc _ _ _).trans
                    ((congrArg (m2 ≫ ·) hsing_nat).trans (Category.assoc _ _ _).symm))))).trans
              ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hext_def.symm))))))
  let eDer : DerivedCategory.Plus.ι.obj
        ((compactlySupportedCohomology.{0, 0} K fU jU₀ (ZMod 3)).obj
          ((DerivedCategory.Plus.singleFunctor _ 0).obj ℱ_V)) ≅
      DerivedCategory.Plus.ι.obj (openCurveSelfMapCohomology C.q C.j) :=
    DerivedCategory.Plus.ι.mapIso
        (F₂.rightDerivedFunctorPlus.mapIso
          (F₁.rightDerivedFunctorPlus.mapIso (eExt ≪≫ DerivedCategory.Plus.Q.mapIso eCpx))) ≪≫
      eTrans
  have heDer_comm :
      DerivedCategory.Plus.ι.map
          ((compactlySupportedCohomology.{0, 0} K fU jU₀ (ZMod 3)).map
            ((DerivedCategory.Plus.singleFunctor _ 0).map pV)) ≫ eDer.hom =
        eDer.hom ≫ DerivedCategory.Plus.ι.map (openCurveSelfMapEndo C.q C.j a Ψ hΨ sqΨ) := by
    have hstep1 : (compactlySupportedCohomology.{0, 0} K fU jU₀ (ZMod 3)).map
          ((DerivedCategory.Plus.singleFunctor _ 0).map pV) ≫
          F₂.rightDerivedFunctorPlus.map (F₁.rightDerivedFunctorPlus.map eExt.hom) =
        F₂.rightDerivedFunctorPlus.map (F₁.rightDerivedFunctorPlus.map eExt.hom) ≫
          F₂.rightDerivedFunctorPlus.map (F₁.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map φ_U)) :=
      (F₂.rightDerivedFunctorPlus.map_comp _ _).symm.trans
        ((congrArg F₂.rightDerivedFunctorPlus.map
          ((F₁.rightDerivedFunctorPlus.map_comp _ _).symm.trans
            ((congrArg F₁.rightDerivedFunctorPlus.map heExt_comm).trans
              (F₁.rightDerivedFunctorPlus.map_comp _ _)))).trans
          (F₂.rightDerivedFunctorPlus.map_comp _ _))
    have hstep2 : F₂.rightDerivedFunctorPlus.map
          (F₁.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map φ_U)) ≫
          F₂.rightDerivedFunctorPlus.map
            (F₁.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map eCpx.hom)) =
        F₂.rightDerivedFunctorPlus.map
            (F₁.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map eCpx.hom)) ≫
          Functor.derivedTwistEndo (𝟭 _) F₁ F₂ (Iso.refl F₁) (G.mapCochainComplexPlus.obj K_C)
            (G.mapCochainComplexPlus.map τ_C ≫ Functor.twistTransferMap (𝟭 _) P' G ρ K_C) := by
      rw [derivedTwistEndo_id_eq F₁ F₂, ← F₂.rightDerivedFunctorPlus.map_comp,
        ← F₁.rightDerivedFunctorPlus.map_comp, ← DerivedCategory.Plus.Q.map_comp, heCpx_comm,
        DerivedCategory.Plus.Q.map_comp, F₁.rightDerivedFunctorPlus.map_comp,
        F₂.rightDerivedFunctorPlus.map_comp]
    have hcomb : (compactlySupportedCohomology.{0, 0} K fU jU₀ (ZMod 3)).map
          ((DerivedCategory.Plus.singleFunctor _ 0).map pV) ≫
          F₂.rightDerivedFunctorPlus.map
            (F₁.rightDerivedFunctorPlus.map (eExt ≪≫ DerivedCategory.Plus.Q.mapIso eCpx).hom) =
        F₂.rightDerivedFunctorPlus.map
            (F₁.rightDerivedFunctorPlus.map (eExt ≪≫ DerivedCategory.Plus.Q.mapIso eCpx).hom) ≫
          Functor.derivedTwistEndo (𝟭 _) F₁ F₂ (Iso.refl F₁) (G.mapCochainComplexPlus.obj K_C)
            (G.mapCochainComplexPlus.map τ_C ≫ Functor.twistTransferMap (𝟭 _) P' G ρ K_C) := by
      have hmap_split : F₂.rightDerivedFunctorPlus.map
            (F₁.rightDerivedFunctorPlus.map (eExt ≪≫ DerivedCategory.Plus.Q.mapIso eCpx).hom) =
          F₂.rightDerivedFunctorPlus.map (F₁.rightDerivedFunctorPlus.map eExt.hom) ≫
            F₂.rightDerivedFunctorPlus.map
              (F₁.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map eCpx.hom)) :=
        (congrArg F₂.rightDerivedFunctorPlus.map (F₁.rightDerivedFunctorPlus.map_comp _ _)).trans
          (F₂.rightDerivedFunctorPlus.map_comp _ _)
      exact (congrArg (_ ≫ ·) hmap_split).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) hstep1).trans
            ((Category.assoc _ _ _).trans
              ((congrArg (_ ≫ ·) hstep2).trans
                ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hmap_split.symm))))))
    have hcomb_ι := congrArg DerivedCategory.Plus.ι.map hcomb
    simp only [DerivedCategory.Plus.ι.map_comp] at hcomb_ι
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ eTrans.hom) hcomb_ι).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) heTrans).trans (Category.assoc _ _ _).symm)))
  refine ⟨(DerivedCategory.homologyFunctor (ModuleCat.{1} (ZMod 3)) i).mapIso eDer, ?_⟩
  have hH := congrArg (DerivedCategory.homologyFunctor (ModuleCat.{1} (ZMod 3)) i).map heDer_comm
  simp only [Functor.map_comp] at hH
  exact hH

/-- The automorphism `G.act g` of an `EtaleGaloisCovering` as an isomorphism. -/
def etaleGaloisActIso {U : Scheme.{0}} {H : Type} [Group H]
    (G : EtaleGaloisCovering U H) (g : H) : G.cover.left ≅ G.cover.left where
  hom := G.act g
  inv := G.act g⁻¹
  hom_inv_id := by rw [← G.act_mul, inv_mul_cancel, G.act_one]
  inv_hom_id := by rw [← G.act_mul, mul_inv_cancel, G.act_one]

/-- The `ZMod 3`-descent sheaf of a `ZMod 3[H]`-representation `(N, ρ)` along `G`, pinned in
`EtaleModules.{0, 0} (ZMod 3) U`. -/
abbrev descentSheafMod3 {U : Scheme.{0}} {H : Type} [Group H]
    (G : EtaleGaloisCovering U H) (N : Type 1) [AddCommGroup N] [Module (ZMod 3) N]
    (ρ : Representation (ZMod 3) H N) : EtaleModules.{0, 0} (ZMod 3) U :=
  G.descentSheaf.{0, 0, 0, 0} (ZMod 3) N ρ

/-- Congruence for `G.descentSheafMap` when two equivariant linear maps agree. -/
private lemma descentSheafMap_congr {U : Scheme.{0}} {H : Type} [Group H]
    (G : EtaleGaloisCovering U H)
    {N₁ N₂ : Type 1} [AddCommGroup N₁] [Module (ZMod 3) N₁]
    [AddCommGroup N₂] [Module (ZMod 3) N₂]
    {ρ₁ : Representation (ZMod 3) H N₁} {ρ₂ : Representation (ZMod 3) H N₂}
    {φ₁ φ₂ : N₁ →ₗ[ZMod 3] N₂} (h : φ₁ = φ₂)
    (hφ₁ : ∀ (h : H) (x : N₁), φ₁ (ρ₁ h x) = ρ₂ h (φ₁ x))
    (hφ₂ : ∀ (h : H) (x : N₁), φ₂ (ρ₁ h x) = ρ₂ h (φ₂ x)) :
    G.descentSheafMap (ρ₁ := ρ₁) (ρ₂ := ρ₂) φ₁ hφ₁ =
      G.descentSheafMap (ρ₁ := ρ₁) (ρ₂ := ρ₂) φ₂ hφ₂ := by
  subst h; rfl

/-- `G.descentSheafMap` is additive on equivariant linear maps. -/
private lemma descentSheafMap_add {U : Scheme.{0}} {H : Type} [Group H]
    (G : EtaleGaloisCovering U H)
    {N₁ N₂ : Type 1} [AddCommGroup N₁] [Module (ZMod 3) N₁]
    [AddCommGroup N₂] [Module (ZMod 3) N₂]
    {ρ₁ : Representation (ZMod 3) H N₁} {ρ₂ : Representation (ZMod 3) H N₂}
    (φ₁ φ₂ : N₁ →ₗ[ZMod 3] N₂)
    (hφ₁ : ∀ (h : H) (x : N₁), φ₁ (ρ₁ h x) = ρ₂ h (φ₁ x))
    (hφ₂ : ∀ (h : H) (x : N₁), φ₂ (ρ₁ h x) = ρ₂ h (φ₂ x)) :
    G.descentSheafMap (ρ₁ := ρ₁) (ρ₂ := ρ₂) (φ₁ + φ₂) (fun h x => by simp [hφ₁, hφ₂]) =
      G.descentSheafMap (ρ₁ := ρ₁) (ρ₂ := ρ₂) φ₁ hφ₁ +
        G.descentSheafMap (ρ₁ := ρ₁) (ρ₂ := ρ₂) φ₂ hφ₂ := by
  apply Sheaf.hom_ext
  ext W f
  refine Subtype.ext (LocallyConstant.ext fun z => rfl)

/-- `G.descentSheafMap` sends zero to zero. -/
private lemma descentSheafMap_zero {U : Scheme.{0}} {H : Type} [Group H]
    (G : EtaleGaloisCovering U H)
    {N₁ N₂ : Type 1} [AddCommGroup N₁] [Module (ZMod 3) N₁]
    [AddCommGroup N₂] [Module (ZMod 3) N₂]
    (ρ₁ : Representation (ZMod 3) H N₁) (ρ₂ : Representation (ZMod 3) H N₂) :
    G.descentSheafMap (ρ₁ := ρ₁) (ρ₂ := ρ₂) (0 : N₁ →ₗ[ZMod 3] N₂) (fun _ _ => by simp) = 0 := by
  apply Sheaf.hom_ext
  ext W f
  refine Subtype.ext (LocallyConstant.ext fun z => rfl)

/-- `G.descentSheafMap` sends the identity to the identity. -/
private lemma descentSheafMap_id {U : Scheme.{0}} {H : Type} [Group H]
    (G : EtaleGaloisCovering U H)
    {N : Type 1} [AddCommGroup N] [Module (ZMod 3) N]
    (ρ : Representation (ZMod 3) H N) :
    G.descentSheafMap (ρ₁ := ρ) (ρ₂ := ρ) (LinearMap.id : N →ₗ[ZMod 3] N) (fun _ _ => rfl) = 𝟙 _ := by
  apply Sheaf.hom_ext
  ext W f
  refine Subtype.ext (LocallyConstant.ext fun z => rfl)

/-- `G.descentSheafMap` preserves finite sums of equivariant linear maps. -/
private lemma descentSheafMap_sum {U : Scheme.{0}} {H : Type} [Group H]
    (G : EtaleGaloisCovering U H)
    {N₁ N₂ : Type 1} [AddCommGroup N₁] [Module (ZMod 3) N₁]
    [AddCommGroup N₂] [Module (ZMod 3) N₂]
    {ρ₁ : Representation (ZMod 3) H N₁} {ρ₂ : Representation (ZMod 3) H N₂}
    {ι : Type*} (s : Finset ι) (φ : ι → (N₁ →ₗ[ZMod 3] N₂))
    (hφ : ∀ i, ∀ (h : H) (x : N₁), φ i (ρ₁ h x) = ρ₂ h (φ i x)) :
    G.descentSheafMap (ρ₁ := ρ₁) (ρ₂ := ρ₂) (∑ i ∈ s, φ i)
        (fun h x => by simp only [LinearMap.sum_apply, map_sum, hφ]) =
      ∑ i ∈ s, G.descentSheafMap (ρ₁ := ρ₁) (ρ₂ := ρ₂) (φ i) (hφ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine (descentSheafMap_congr G (Finset.sum_empty) _ (fun _ _ => by simp)).trans ?_
    rw [Finset.sum_empty]
    exact descentSheafMap_zero G ρ₁ ρ₂
  | insert a s ha ih =>
    refine (descentSheafMap_congr G (Finset.sum_insert ha) _
      (fun h x => by simp [hφ, LinearMap.sum_apply, map_sum])).trans ?_
    rw [descentSheafMap_add G (φ a) (∑ i ∈ s, φ i) (hφ a)
      (fun h x => by simp only [LinearMap.sum_apply, map_sum, hφ]), ih, Finset.sum_insert ha]

/-- The right regular representation of `H` on `ULift (MonoidAlgebra (ZMod 3) H)` via
`h • x = x * [h⁻¹]`. -/
private def regMod3Rep (H : Type) [Group H] :
    Representation (ZMod 3) H (ULift.{1} (MonoidAlgebra (ZMod 3) H)) where
  toFun h :=
    { toFun := fun x => ULift.up (x.down * MonoidAlgebra.single h⁻¹ 1)
      map_add' := fun _ _ => by apply ULift.ext; exact add_mul _ _ _
      map_smul' := fun c x => by
        apply ULift.ext
        change (c • x.down) * MonoidAlgebra.single h⁻¹ 1 =
          c • (x.down * MonoidAlgebra.single h⁻¹ 1)
        rw [smul_mul_assoc] }
  map_one' := by
    refine LinearMap.ext fun x => ULift.ext ?_
    change x.down * MonoidAlgebra.single 1⁻¹ 1 = x.down
    rw [inv_one]
    exact mul_one x.down
  map_mul' h₁ h₂ := by
    refine LinearMap.ext fun x => ULift.ext ?_
    change x.down * MonoidAlgebra.single (h₁ * h₂)⁻¹ 1 =
      x.down * MonoidAlgebra.single h₂⁻¹ 1 * MonoidAlgebra.single h₁⁻¹ 1
    rw [mul_inv_rev, mul_assoc, MonoidAlgebra.single_mul_single, one_mul]

/-- Left multiplication by `[g⁻¹]` on `ULift (MonoidAlgebra (ZMod 3) H)`. -/
private def regMod3LeftMul (H : Type) [Group H] (g : H) :
    ULift.{1} (MonoidAlgebra (ZMod 3) H) →ₗ[ZMod 3] ULift.{1} (MonoidAlgebra (ZMod 3) H) where
  toFun x := ULift.up (MonoidAlgebra.single g⁻¹ 1 * x.down)
  map_add' _ _ := by apply ULift.ext; exact mul_add _ _ _
  map_smul' c x := by
    apply ULift.ext
    change MonoidAlgebra.single g⁻¹ 1 * (c • x.down) =
      c • (MonoidAlgebra.single g⁻¹ 1 * x.down)
    rw [mul_smul_comm]

private lemma regMod3LeftMul_equivariant (H : Type) [Group H] (g h : H)
    (x : ULift.{1} (MonoidAlgebra (ZMod 3) H)) :
    regMod3LeftMul H g (regMod3Rep H h x) = regMod3Rep H h (regMod3LeftMul H g x) := by
  apply ULift.ext
  change MonoidAlgebra.single g⁻¹ 1 * (x.down * MonoidAlgebra.single h⁻¹ 1) =
    MonoidAlgebra.single g⁻¹ 1 * x.down * MonoidAlgebra.single h⁻¹ 1
  rw [mul_assoc]

/-- Left multiplication by `g⁻¹` acts trivially on `H_c^2(U, D(ZMod 3[H]))`. -/
private lemma HcMod3_two_regMod3LeftMul_eq_id
    {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    {X U : Scheme.{0}} (gX : X ⟶ Spec (.of K))
    [IsCurve K gX] [Smooth gX] [IsProper gX]
    (jU : U ⟶ X) [IsOpenImmersion jU] [Nonempty U]
    (hB_ne : Nonempty ((Set.range jU.base)ᶜ : Set X))
    {fU : U ⟶ Spec (.of K)} (hfU : jU ≫ gX = fU)
    [LocallyOfFiniteType fU] [QuasiCompact fU] [IsSeparated fU]
    (jU_comp : CompactificationOf (Over.mk fU))
    {H : Type} [Group H] [Fintype H]
    (G : EtaleGaloisCovering U H) [IsFinite G.cover.hom] [ConnectedSpace G.cover.left]
    (g : H) :
    (HcMod3 fU jU_comp 2).map
        (G.descentSheafMap (regMod3LeftMul H g) (regMod3LeftMul_equivariant H g)) = 𝟙 _ := by
  classical
  have : IsCurve K fU := by
    have : IsIntegral X := IsCurve.toIsVariety.toIsIntegral (k := K) (f := gX)
    have : IsIntegral U := isIntegral_of_isOpenImmersion jU
    have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian gX
    have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace gX
    have : IsNoetherian X := ⟨⟩
    have hdimU_eq : topologicalKrullDim U = 1 := by
      rw [← IsCurve.topologicalKrullDim_eq_one gX,
        topologicalKrullDim_eq_of_isOpen K X gX (Set.range jU.base) jU.isOpenEmbedding.isOpen_range
          (Set.range_nonempty _)]
      exact IsHomeomorph.topologicalKrullDim_eq _
        (jU.isOpenEmbedding.toIsEmbedding.toHomeomorph).isHomeomorph
    have : IsIntegral ((𝟭 Scheme).obj U) := ‹IsIntegral U›
    exact (isCurve_iff K fU).2 ⟨IsVariety.mk, hdimU_eq⟩
  have : Smooth fU := by
    rw [← hfU]
    infer_instance
  have : ConnectedSpace ((𝟭 Scheme).obj G.cover.left) := ‹ConnectedSpace G.cover.left›
  obtain ⟨C⟩ := nonempty_coverCompactification K fU gX jU hfU G.cover.hom
  have hC_fb_surj : Function.Surjective C.fb.base := by
    have hdenseU : Dense (Set.range jU.base) :=
      jU.isOpenEmbedding.isOpen_range.dense ⟨jU.base (Classical.arbitrary U), ⟨_, rfl⟩⟩
    have hdense_fb : Dense (Set.range C.fb.base) := hdenseU.mono (by
      rintro _ ⟨u, rfl⟩
      obtain ⟨v, hv⟩ := G.surjective u
      refine ⟨C.j.base v, ?_⟩
      rw [← Scheme.Hom.comp_apply, C.w, Scheme.Hom.comp_apply, hv])
    have hcl_eq : Set.range C.fb.base = Set.univ := by
      rw [← C.fb.isClosedMap.isClosed_range.closure_eq]
      exact hdense_fb.closure_eq
    intro x
    exact (Set.ext_iff.mp hcl_eq x).mpr (Set.mem_univ x)
  have hW_ne : Nonempty C.boundary := by
    obtain ⟨x, hx⟩ := hB_ne
    obtain ⟨y, hy⟩ := hC_fb_surj x
    have hy_not : y ∉ Set.range C.j.base := by
      rintro ⟨v, rfl⟩
      apply hx
      rw [← hy, ← Scheme.Hom.comp_apply, C.w, Scheme.Hom.comp_apply]
      exact ⟨G.cover.hom.base v, rfl⟩
    obtain ⟨w, _⟩ := (C.range_boundaryι.symm ▸ hy_not : y ∈ Set.range C.boundaryι.base)
    exact ⟨w⟩
  let S_fin : Finset (Stacks.Zeta.ClosedPoint C.Vb) :=
    (C.finite_compl.preimage (Subtype.val_injective.injOn)).toFinset
  have hS_fin : ∀ y : Stacks.Zeta.ClosedPoint C.Vb, y ∈ S_fin ↔ y.1 ∉ Set.range C.j.base := fun y =>
    Set.Finite.mem_toFinset _
  let R_H : Type 1 := ULift.{1} (MonoidAlgebra (ZMod 3) H)
  let eReg_hom : descentSheafMod3 G R_H (regMod3Rep H) ⟶
      G.regularDescentRestrictScalars (A := ZMod 3) :=
    ObjectProperty.homMk
      { app := fun W => ModuleCat.ofHom
          (X := (descentSheafMod3 G R_H (regMod3Rep H)).obj.obj W)
          (Y := (G.regularDescentRestrictScalars (A := ZMod 3)).obj.obj W)
          { toFun := fun f =>
              (⟨f.1, fun h z => f.2 h z⟩ :
                G.equivariantMaps (MonoidAlgebra (ZMod 3) H) R_H
                  (EtaleGaloisCovering.rightRegularRepULift.{0} (ZMod 3) H) W.unop)
            map_add' := fun _ _ => rfl
            map_smul' := fun c f => by
              apply Subtype.ext
              refine LocallyConstant.ext fun z => ?_
              apply ULift.ext
              ext k
              change c * (f.1 z).down.coeff k = (MonoidAlgebra.single 1 c * (f.1 z).down).coeff k
              rw [MonoidAlgebra.coeff_single_mul_apply, inv_one, one_mul] }
        naturality := fun _ _ _ => rfl }
  let eReg_inv : G.regularDescentRestrictScalars (A := ZMod 3) ⟶
      descentSheafMod3 G R_H (regMod3Rep H) :=
    ObjectProperty.homMk
      { app := fun W => ModuleCat.ofHom
          (X := (G.regularDescentRestrictScalars (A := ZMod 3)).obj.obj W)
          (Y := (descentSheafMod3 G R_H (regMod3Rep H)).obj.obj W)
          { toFun := fun f =>
              let f' : G.equivariantMaps (MonoidAlgebra (ZMod 3) H) R_H
                  (EtaleGaloisCovering.rightRegularRepULift.{0} (ZMod 3) H) W.unop := f
              ⟨f'.1, fun h z => f'.2 h z⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun c f => by
              apply Subtype.ext
              refine LocallyConstant.ext fun z => ?_
              apply ULift.ext
              ext k
              change (MonoidAlgebra.single 1 c * (f.1 z).down).coeff k = c * (f.1 z).down.coeff k
              rw [MonoidAlgebra.coeff_single_mul_apply, inv_one, one_mul] }
        naturality := fun _ _ _ => rfl }
  let eReg : descentSheafMod3 G R_H (regMod3Rep H) ≅
      G.regularDescentRestrictScalars (A := ZMod 3) :=
    ⟨eReg_hom, eReg_inv, rfl, rfl⟩
  let a : G.cover.left ≅ G.cover.left := etaleGaloisActIso G g
  have ha : a.hom ≫ G.cover.hom = G.cover.hom := G.act_comp_hom g
  let Ψ := C.extendIso fU hfU a ha
  have hΨ : Ψ.hom ≫ C.q = C.q := C.extend_comp_q fU hfU a.hom ha
  have sqΨ : IsPullback a.hom C.j C.j Ψ.hom := C.isPullback_extend fU hfU a ha
  let ΨW : C.boundary ⟶ C.boundary := C.boundaryExtend hfU a ha
  have hΨW : ΨW ≫ C.boundaryι = C.boundaryι ≫ Ψ.hom := C.boundaryExtend_comp_ι hfU a ha
  obtain ⟨_, ⟨e2_C, he2_C⟩, _⟩ := curve_open_closed_mod3_equivariant C.q C.j C.boundaryι
    C.range_j_eq_compl C.isClosed_compl S_fin hS_fin a Ψ hΨ sqΨ ΨW hΨW
  obtain ⟨eCov, heCov⟩ := coverOpenHcIso_intertwines_pushforward gX jU hfU jU_comp G.cover.hom C
    a ha 2
  have hcomm_reg : G.descentSheafMap (regMod3LeftMul H g) (regMod3LeftMul_equivariant H g) ≫
        (eReg ≪≫ G.regularDescentRestrictScalarsIso (A := ZMod 3)).hom =
      (eReg ≪≫ G.regularDescentRestrictScalarsIso (A := ZMod 3)).hom ≫
        locallyConstantPushforwardMap (ZMod 3) (ULift.{1} (ZMod 3)) G.cover.hom G.cover.hom a.hom ha := by
    have h1 : G.descentSheafMap (regMod3LeftMul H g) (regMod3LeftMul_equivariant H g) ≫ eReg.hom =
        eReg.hom ≫ (etaleModuleRestrictScalarsNatTrans
          (MonoidAlgebra.singleOneRingHom (R := ZMod 3) (M := H))
          (Stacks.Trace.groupElementAction.{0, 0, 1} (ZMod 3) H g) U).app G.regularDescentSheaf := by
      apply Sheaf.hom_ext
      ext W f
      apply Subtype.ext
      refine LocallyConstant.ext fun z => ?_
      apply ULift.ext
      rfl
    dsimp only [Iso.trans_hom, EtaleGaloisCovering.regularDescentRestrictScalarsIso, asIso_hom]
    rw [reassoc_of% h1, G.regularDescentRestrictScalarsHom_groupElementAction (A := ZMod 3) g,
      Category.assoc]
    rfl
  let eAll := (HcMod3 fU jU_comp 2).mapIso (eReg ≪≫ G.regularDescentRestrictScalarsIso (A := ZMod 3)) ≪≫
    eCov
  have heAll_comm : (HcMod3 fU jU_comp 2).map
        (G.descentSheafMap (regMod3LeftMul H g) (regMod3LeftMul_equivariant H g)) ≫ eAll.hom =
      eAll.hom ≫ (DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} (ZMod 3)) 2).map
        (openCurveSelfMapEndo C.q C.j a Ψ hΨ sqΨ) := by
    dsimp only [eAll]
    rw [Iso.trans_hom, Functor.mapIso_hom, ← Category.assoc, ← (HcMod3 fU jU_comp 2).map_comp,
      hcomm_reg, (HcMod3 fU jU_comp 2).map_comp, Category.assoc, heCov, ← Category.assoc]
  have hEndo_id : (DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} (ZMod 3)) 2).map
      (openCurveSelfMapEndo C.q C.j a Ψ hΨ sqΨ) = 𝟙 _ := by
    ext x
    exact e2_C.injective (he2_C x)
  rw [hEndo_id, Category.comp_id] at heAll_comm
  exact (cancel_mono eAll.hom).mp (heAll_comm.trans (Category.id_comp eAll.hom).symm)

set_option maxHeartbeats 400000 in
/-- **Exact `H_c^2` Coinvariants Formula for Descent Sheaves on Open Curves**:
For a connected finite étale Galois covering `G : EtaleGaloisCovering U H` of a proper nonempty
open `jU : U ⟶ X` of a smooth proper curve `gX : X ⟶ Spec K` (`CharP K 2`, `IsAlgClosed K`) and
any finite-dimensional `ZMod 3[H]`-representation `(N, ρ)`:
`H_c^2(U, descentSheafMod3 G N ρ)` is finite-dimensional over `ZMod 3` and has
`finrank (ZMod 3) (H_c^2(U, descentSheafMod3 G N ρ)) = finrank (ZMod 3) (Swan.coinvQuot ρ)`. -/
theorem finrank_HcMod3_two_descentSheaf_eq_coinv
    {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    {X U : Scheme.{0}} (gX : X ⟶ Spec (.of K))
    [IsCurve K gX] [Smooth gX] [IsProper gX]
    (jU : U ⟶ X) [IsOpenImmersion jU] [Nonempty U]
    (hB_ne : Nonempty ((Set.range jU.base)ᶜ : Set X))
    {fU : U ⟶ Spec (.of K)} (hfU : jU ≫ gX = fU)
    [LocallyOfFiniteType fU] [QuasiCompact fU] [IsSeparated fU]
    (jU_comp : CompactificationOf (Over.mk fU))
    {H : Type} [Group H] [Fintype H]
    (G : EtaleGaloisCovering U H) [IsFinite G.cover.hom] [ConnectedSpace G.cover.left]
    {N : Type 1} [AddCommGroup N] [Module (ZMod 3) N] [Module.Finite (ZMod 3) N]
    (ρ : Representation (ZMod 3) H N) :
    Module.Finite (ZMod 3) ((HcMod3 fU jU_comp 2).obj (descentSheafMod3 G N ρ)) ∧
    Module.finrank (ZMod 3) ((HcMod3 fU jU_comp 2).obj (descentSheafMod3 G N ρ)) =
      Module.finrank (ZMod 3) (Swan.coinvQuot ρ) := by
  classical
  have hdimU : topologicalKrullDim U ≤ ((1 : ℕ) : WithBot ℕ∞) := by
    have hX := Stacks.Zeta.topologicalKrullDim_le_one gX
    exact (topologicalKrullDim_le_of_etale jU).trans hX
  have : IsCurve K fU := by
    have : IsIntegral X := IsCurve.toIsVariety.toIsIntegral (k := K) (f := gX)
    have : IsIntegral U := isIntegral_of_isOpenImmersion jU
    have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian gX
    have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace gX
    have : IsNoetherian X := ⟨⟩
    have hdimU_eq : topologicalKrullDim U = 1 := by
      rw [← IsCurve.topologicalKrullDim_eq_one gX,
        topologicalKrullDim_eq_of_isOpen K X gX (Set.range jU.base) jU.isOpenEmbedding.isOpen_range
          (Set.range_nonempty _)]
      exact IsHomeomorph.topologicalKrullDim_eq _
        (jU.isOpenEmbedding.toIsEmbedding.toHomeomorph).isHomeomorph
    have : IsIntegral ((𝟭 Scheme).obj U) := ‹IsIntegral U›
    exact (isCurve_iff K fU).2 ⟨IsVariety.mk, hdimU_eq⟩
  have : Smooth fU := by
    rw [← hfU]
    infer_instance
  let R_H : Type 1 := ULift.{1} (MonoidAlgebra (ZMod 3) H)
  let regRep := regMod3Rep H
  let leftMul := regMod3LeftMul H
  have hleftMul_eq := regMod3LeftMul_equivariant H
  have hleftMul_Hc2 : ∀ g : H,
      (HcMod3 fU jU_comp 2).map (G.descentSheafMap (leftMul g) (hleftMul_eq g)) = 𝟙 _ :=
    fun g => HcMod3_two_regMod3LeftMul_eq_id gX jU hB_ne hfU jU_comp G g
  -- Step 3: For any `v : N`, build `φ_v : R_H →ₗ[ZMod 3] N` equivariant with `φ_{ρ g v - v} = φ_v ∘ (leftMul g - id)`.
  let φ_of (v : N) : R_H →ₗ[ZMod 3] N :=
    { toFun := fun x => ∑ h : H, (x.down.coeff h) • ρ h⁻¹ v
      map_add' := fun x y => by
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun h _ => ?_
        change (x.down.coeff h + y.down.coeff h) • ρ h⁻¹ v = _
        exact add_smul _ _ _
      map_smul' := fun c x => by
        simp only [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun h _ => ?_
        change (c * x.down.coeff h) • ρ h⁻¹ v = c • (x.down.coeff h • ρ h⁻¹ v)
        exact mul_smul _ _ _ }
  have hφ_eq : ∀ (v : N) (g : H) (x : R_H), φ_of v (regRep g x) = ρ g (φ_of v x) := fun v g x => by
    dsimp only [φ_of, LinearMap.coe_mk, AddHom.coe_mk, regRep, regMod3Rep]
    rw [map_sum]
    refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun h => ?_
    change ((x.down * MonoidAlgebra.single g⁻¹ 1).coeff h) • ρ h⁻¹ v =
      ρ g ((x.down.coeff (h * g)) • ρ (h * g)⁻¹ v)
    rw [MonoidAlgebra.coeff_mul_single_apply, inv_inv, mul_one, map_smul, mul_inv_rev,
      ρ.map_mul, Module.End.mul_apply, ← Module.End.mul_apply, ← ρ.map_mul,
      mul_inv_cancel, map_one, Module.End.one_apply]
  have hφ_leftMul : ∀ (v : N) (g : H), (φ_of v).comp (leftMul g) = φ_of (ρ g v) := fun v g => by
    ext x
    dsimp only [LinearMap.comp_apply, φ_of, leftMul, regMod3LeftMul, LinearMap.coe_mk, AddHom.coe_mk]
    refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h => ?_
    change ((MonoidAlgebra.single g⁻¹ 1 * x.down).coeff h) • ρ h⁻¹ v =
      (x.down.coeff (g * h)) • ρ (g * h)⁻¹ (ρ g v)
    rw [MonoidAlgebra.coeff_single_mul_apply, inv_inv, one_mul, mul_inv_rev,
      ← Module.End.mul_apply, ← ρ.map_mul, inv_mul_cancel_right]
  have hφ_diff_zero : ∀ (v : N) (g : H),
      (HcMod3 fU jU_comp 2).map (G.descentSheafMap (φ_of (ρ g v - v)) (hφ_eq (ρ g v - v))) = 0 := by
    intro v g
    have hfac : φ_of (ρ g v - v) = (φ_of v).comp (leftMul g - (LinearMap.id : R_H →ₗ[ZMod 3] R_H)) := by
      ext x
      rw [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, map_sub,
        show φ_of v (leftMul g x) = φ_of (ρ g v) x from LinearMap.congr_fun (hφ_leftMul v g) x]
      dsimp only [φ_of, LinearMap.coe_mk, AddHom.coe_mk]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [map_sub, smul_sub]
    have hsub_eq : ∀ (h : H) (x : R_H),
        (leftMul g - (LinearMap.id : R_H →ₗ[ZMod 3] R_H)) (regRep h x) =
          regRep h ((leftMul g - (LinearMap.id : R_H →ₗ[ZMod 3] R_H)) x) := fun h x => by
      rw [LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.id_apply,
        map_sub, hleftMul_eq g h x]
    have hcomp_sheaf : G.descentSheafMap (φ_of (ρ g v - v)) (hφ_eq (ρ g v - v)) =
        G.descentSheafMap (leftMul g - (LinearMap.id : R_H →ₗ[ZMod 3] R_H)) hsub_eq ≫
          G.descentSheafMap (φ_of v) (hφ_eq v) := by
      rw [G.descentSheafMap_comp]
      apply Sheaf.hom_ext; ext W f; apply Subtype.ext; refine LocallyConstant.ext fun z => ?_
      exact LinearMap.congr_fun hfac (f.1 z)
    have hsub_sheaf : G.descentSheafMap (leftMul g - (LinearMap.id : R_H →ₗ[ZMod 3] R_H)) hsub_eq =
        G.descentSheafMap (leftMul g) (hleftMul_eq g) - 𝟙 _ := by
      rw [← descentSheafMap_id G regRep]
      apply Sheaf.hom_ext; ext W f; apply Subtype.ext; refine LocallyConstant.ext fun z => ?_
      rfl
    rw [hcomp_sheaf, (HcMod3 fU jU_comp 2).map_comp, hsub_sheaf, Functor.map_sub,
      (HcMod3 fU jU_comp 2).map_id, hleftMul_Hc2 g, sub_self, zero_comp]
  -- Step 4: Show `H_c^2(U, D(K)) ⟶ H_c^2(U, D(N))` is zero for `K = Swan.coinvSubmodule ρ`.
  let K_sub : Submodule (ZMod 3) N := Swan.coinvSubmodule ρ
  let ρ_K : Representation (ZMod 3) H K_sub := Swan.coinvSubRep ρ
  let Q_coinv := Swan.coinvQuot ρ
  let ρ_Q : Representation (ZMod 3) H Q_coinv := Representation.trivial (ZMod 3) H Q_coinv
  have hι_eq : ∀ (h : H) (x : K_sub), K_sub.subtype (ρ_K h x) = ρ h (K_sub.subtype x) :=
    fun _ _ => rfl
  have hq_eq : ∀ (h : H) (x : N), K_sub.mkQ (ρ h x) = ρ_Q h (K_sub.mkQ x) := fun h x => by
    change K_sub.mkQ (ρ h x) = K_sub.mkQ x
    rw [← sub_eq_zero, ← map_sub]
    exact (Submodule.Quotient.mk_eq_zero K_sub).mpr (Submodule.subset_span ⟨h, x, rfl⟩)
  have hι_Hc2_zero : (HcMod3 fU jU_comp 2).map (G.descentSheafMap K_sub.subtype hι_eq) = 0 := by
    -- Pick finitely many generators `w_j = ρ g_j v_j - v_j` spanning `K_sub`.
    have hfg : K_sub.FG := IsNoetherian.noetherian K_sub
    obtain ⟨S_gen, hS_gen⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hfg
    -- Wait: each element of `K_sub` is a finite linear combination of `{ρ g v - v}`!
    have hK_span : ∃ (m : ℕ) (g_i : Fin m → H) (v_i : Fin m → N),
        Submodule.span (ZMod 3) (Set.range fun j : Fin m => ρ (g_i j) (v_i j) - v_i j) = K_sub := by
      have hsub_fin : ∀ x ∈ K_sub, ∃ (T : Finset (H × N)),
          x ∈ Submodule.span (ZMod 3) ((fun p : H × N => ρ p.1 p.2 - p.2) '' (T : Set (H × N))) := by
        intro x hx
        induction hx using Submodule.span_induction with
        | mem y hy =>
          rcases hy with ⟨g, v, rfl⟩
          exact ⟨{(g, v)}, Submodule.subset_span ⟨(g, v), Finset.mem_singleton_self _, rfl⟩⟩
        | zero => exact ⟨∅, Submodule.zero_mem _⟩
        | add y₁ y₂ _ _ h₁ h₂ =>
          obtain ⟨T₁, hT₁⟩ := h₁
          obtain ⟨T₂, hT₂⟩ := h₂
          refine ⟨T₁ ∪ T₂, Submodule.add_mem _
            (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr Finset.subset_union_left)) hT₁)
            (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr Finset.subset_union_right)) hT₂)⟩
        | smul c y _ hy =>
          obtain ⟨T, hT⟩ := hy
          exact ⟨T, Submodule.smul_mem _ c hT⟩
      -- Union the finite sets for the finite basis of `K_sub`!
      obtain ⟨r, s, hs⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hfg
      have hs_mem : ∀ j : Fin r, s j ∈ K_sub := fun j => hs ▸ Submodule.subset_span ⟨j, rfl⟩
      choose T hT using fun j : Fin r => hsub_fin (s j) (hs_mem j)
      let T_all : Finset (H × N) := Finset.univ.biUnion T
      let eT := T_all.equivFin
      refine ⟨T_all.card, fun j => (eT.symm j).1.1, fun j => (eT.symm j).1.2, le_antisymm ?_ ?_⟩
      · rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        exact Submodule.subset_span ⟨(eT.symm j).1.1, (eT.symm j).1.2, rfl⟩
      · rw [← hs, Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        refine Submodule.span_mono ?_ (hT j)
        rintro _ ⟨p, hp, rfl⟩
        have hp_all : p ∈ T_all := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hp⟩
        exact ⟨eT ⟨p, hp_all⟩, by simp⟩
    obtain ⟨m, g_i, v_i, hspan_m⟩ := hK_span
    let M_free := Fin m → R_H
    let ρ_free : Representation (ZMod 3) H M_free := Brauer.repPi (fun _ : Fin m => regRep)
    let w_i : Fin m → K_sub := fun j =>
      ⟨ρ (g_i j) (v_i j) - v_i j, Submodule.subset_span ⟨g_i j, v_i j, rfl⟩⟩
    let ψ_j (j : Fin m) : R_H →ₗ[ZMod 3] K_sub :=
      { toFun := fun x => ⟨φ_of (w_i j).1 x, by
          dsimp only [φ_of, LinearMap.coe_mk, AddHom.coe_mk]
          exact Submodule.sum_mem _ fun h _ =>
            Submodule.smul_mem _ _ (Swan.coinvSubmodule_invariant ρ h⁻¹ (w_i j).2)⟩
        map_add' := fun x y => Subtype.ext (map_add (φ_of (w_i j).1) x y)
        map_smul' := fun c x => Subtype.ext (map_smul (φ_of (w_i j).1) c x) }
    let Ψ_surj : M_free →ₗ[ZMod 3] K_sub :=
      ∑ j : Fin m, (ψ_j j).comp (LinearMap.proj j)
    have hΨ_eq : ∀ (h : H) (x : M_free), Ψ_surj (ρ_free h x) = ρ_K h (Ψ_surj x) := fun h x => by
      apply Subtype.ext
      simp only [Ψ_surj, ψ_j, ρ_free, ρ_K, LinearMap.sum_apply, LinearMap.comp_apply,
        AddSubmonoidClass.coe_finsetSum, map_sum]
      exact Finset.sum_congr rfl fun j _ => hφ_eq (w_i j).1 h (x j)
    have hΨ_surj : Function.Surjective Ψ_surj := by
      intro ⟨y, hy⟩
      have hmem_range : (⟨y, hy⟩ : K_sub) ∈ LinearMap.range Ψ_surj := by
        have hy' : y ∈ Submodule.span (ZMod 3) (Set.range fun j : Fin m => (w_i j).1) :=
          hspan_m.symm ▸ hy
        induction hy' using Submodule.span_induction with
        | mem z hz =>
          rcases hz with ⟨j, rfl⟩
          refine ⟨Pi.single (M := fun _ : Fin m => R_H) j (ULift.up (MonoidAlgebra.single 1 1)), ?_⟩
          apply Subtype.ext
          simp only [Ψ_surj, ψ_j, LinearMap.sum_apply, LinearMap.comp_apply,
            AddSubmonoidClass.coe_finsetSum]
          change ∑ k : Fin m, φ_of (w_i k).1
              (Pi.single (M := fun _ : Fin m => R_H) j (ULift.up (MonoidAlgebra.single (1 : H) (1 : ZMod 3))) k) =
            (w_i j).1
          rw [Finset.sum_eq_single j]
          · rw [Pi.single_eq_same]
            change ∑ h : H, ((MonoidAlgebra.single (1 : H) (1 : ZMod 3)).coeff h) • ρ h⁻¹ (w_i j).1 = (w_i j).1
            rw [Finset.sum_eq_single (1 : H)]
            · simp
            · intro h _ hh
              have h0 : (MonoidAlgebra.single (1 : H) (1 : ZMod 3)).coeff h = 0 := by
                change (Finsupp.single (1 : H) (1 : ZMod 3)) h = 0
                rw [Finsupp.single_apply, ite_eq_right (fun h1 => absurd h1.symm hh)]
              rw [h0, zero_smul]
            · intro h1; exact absurd (Finset.mem_univ _) h1
          · intro k _ hkj
            rw [Pi.single_eq_of_ne hkj]
            exact map_zero (φ_of (w_i k).1)
          · intro hj; exact absurd (Finset.mem_univ j) hj
        | zero => exact Submodule.zero_mem _
        | add z₁ z₂ hz₁ hz₂ ih₁ ih₂ =>
          exact Submodule.add_mem _ (ih₁ (hspan_m ▸ hz₁)) (ih₂ (hspan_m ▸ hz₂))
        | smul c z hz ih =>
          exact Submodule.smul_mem _ c (ih (hspan_m ▸ hz))
      exact hmem_range
    have : Epi (G.descentSheafMap Ψ_surj hΨ_eq) := G.epi_descentSheafMap Ψ_surj hΨ_eq hΨ_surj
    have hsurj_Hc2 : Function.Surjective ((HcMod3 fU jU_comp 2).map (G.descentSheafMap Ψ_surj hΨ_eq)).hom :=
      surjective_HcMod3_two_map_of_epi fU jU_comp hdimU _
    have hcomp_zero : (HcMod3 fU jU_comp 2).map (G.descentSheafMap Ψ_surj hΨ_eq) ≫
        (HcMod3 fU jU_comp 2).map (G.descentSheafMap K_sub.subtype hι_eq) = 0 := by
      rw [← (HcMod3 fU jU_comp 2).map_comp, G.descentSheafMap_comp]
      have hsum_map : K_sub.subtype ∘ₗ Ψ_surj =
          ∑ j : Fin m, (φ_of (w_i j).1).comp (LinearMap.proj (R := ZMod 3) j) := by
        ext x
        simp [Ψ_surj, ψ_j]
      have hterm_eq : ∀ j : Fin m, ∀ (h : H) (x : M_free),
          ((φ_of (w_i j).1).comp (LinearMap.proj (R := ZMod 3) j)) (ρ_free h x) =
            ρ h (((φ_of (w_i j).1).comp (LinearMap.proj (R := ZMod 3) j)) x) := fun j h x =>
        hφ_eq (w_i j).1 h (x j)
      have hproj_eq : ∀ j : Fin m, ∀ (h : H) (x : M_free),
          (LinearMap.proj (R := ZMod 3) (φ := fun _ : Fin m => R_H) j) (ρ_free h x) =
            regRep h ((LinearMap.proj (R := ZMod 3) (φ := fun _ : Fin m => R_H) j) x) :=
        fun _ _ _ => rfl
      have hds_eq : G.descentSheafMap (ρ₁ := ρ_free) (ρ₂ := ρ) (K_sub.subtype ∘ₗ Ψ_surj)
            (fun h x => by simp only [LinearMap.comp_apply, hΨ_eq, hι_eq]) =
          ∑ j : Fin m, G.descentSheafMap (ρ₁ := ρ_free) (ρ₂ := regRep)
              (LinearMap.proj (R := ZMod 3) (φ := fun _ : Fin m => R_H) j) (hproj_eq j) ≫
            G.descentSheafMap (φ_of (w_i j).1) (hφ_eq (w_i j).1) := by
        have h1 : G.descentSheafMap (ρ₁ := ρ_free) (ρ₂ := ρ) (K_sub.subtype ∘ₗ Ψ_surj)
              (fun h x => by simp only [LinearMap.comp_apply, hΨ_eq, hι_eq]) =
            G.descentSheafMap (ρ₁ := ρ_free) (ρ₂ := ρ)
              (∑ j : Fin m, (φ_of (w_i j).1).comp (LinearMap.proj (R := ZMod 3) j))
              (fun h x => by simp only [LinearMap.sum_apply, map_sum, hterm_eq]) := by
          apply Sheaf.hom_ext; ext W f; apply Subtype.ext; refine LocallyConstant.ext fun z => ?_
          exact LinearMap.congr_fun hsum_map (f.1 z)
        rw [h1, descentSheafMap_sum G Finset.univ _ hterm_eq]
        refine Finset.sum_congr rfl fun j _ => (G.descentSheafMap_comp _ _ _ _).symm
      rw [hds_eq, Functor.map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [(HcMod3 fU jU_comp 2).map_comp, hφ_diff_zero (v_i j) (g_i j), comp_zero]
    ext y
    obtain ⟨x, rfl⟩ := hsurj_Hc2 y
    exact ConcreteCategory.congr_hom hcomp_zero x
  -- Step 5: Exact sequence `0 → D(K_sub) → D(N) → D(Q_coinv) → 0` gives `H_c^2(U, D(N)) ≃ₗ H_c^2(U, D(Q_coinv))`!
  let SC_sheaf : ShortComplex (EtaleModules.{0, 0} (ZMod 3) U) :=
    ShortComplex.mk (G.descentSheafMap K_sub.subtype hι_eq) (G.descentSheafMap K_sub.mkQ hq_eq) (by
      rw [G.descentSheafMap_comp]
      have h0 : K_sub.mkQ ∘ₗ K_sub.subtype = 0 :=
        LinearMap.ext fun x => (Submodule.Quotient.mk_eq_zero K_sub).mpr x.2
      apply Sheaf.hom_ext; ext W f; apply Subtype.ext; refine LocallyConstant.ext fun z => ?_
      exact LinearMap.congr_fun h0 (f.1 z))
  have : Mono SC_sheaf.f := G.mono_descentSheafMap K_sub.subtype hι_eq Subtype.val_injective
  have : Epi SC_sheaf.g := G.epi_descentSheafMap K_sub.mkQ hq_eq (Submodule.mkQ_surjective K_sub)
  have hSC_sheaf : SC_sheaf.ShortExact := by
    have hlim := G.isLimitDescentSheafMap K_sub.subtype hι_eq K_sub.mkQ hq_eq
      Subtype.val_injective
      (fun y hy => ⟨⟨y, (Submodule.Quotient.mk_eq_zero K_sub).mp hy⟩, rfl⟩)
      (fun x => (Submodule.Quotient.mk_eq_zero K_sub).mpr x.2)
    exact ShortComplex.ShortExact.mk' (SC_sheaf.exact_of_f_is_kernel hlim)
      inferInstance inferInstance
  let RF := compactlySupportedCohomology.{0, 0} K fU jU_comp (ZMod 3) ⋙ DerivedCategory.Plus.ι
  obtain ⟨δ, hT⟩ := exists_distTriang_HcMod3_of_shortExact fU jU_comp SC_sheaf hSC_sheaf
  set T := RF.mapTriangle.obj
    (Triangle.mk ((DerivedCategory.Plus.singleFunctor _ 0).map SC_sheaf.f)
      ((DerivedCategory.Plus.singleFunctor _ 0).map SC_sheaf.g) δ)
  have hEx2 := (DerivedCategory.HomologySequence.exact₂ T hT 2).moduleCat_range_eq_ker
  have hSurj2 : Function.Surjective ((HcMod3 fU jU_comp 2).map SC_sheaf.g).hom :=
    surjective_HcMod3_two_map_of_epi fU jU_comp hdimU SC_sheaf.g
  have hInj2 : Function.Injective ((HcMod3 fU jU_comp 2).map SC_sheaf.g).hom := by
    rw [← LinearMap.ker_eq_bot]
    change LinearMap.ker ((DerivedCategory.homologyFunctor (ModuleCat.{1} (ZMod 3)) 2).map T.mor₂).hom = ⊥
    rw [← hEx2]
    change LinearMap.range ((HcMod3 fU jU_comp 2).map (G.descentSheafMap K_sub.subtype hι_eq)).hom = ⊥
    rw [hι_Hc2_zero]
    exact LinearMap.range_zero
  let eNQ : (HcMod3 fU jU_comp 2).obj (descentSheafMod3 G N ρ) ≃ₗ[ZMod 3]
      (HcMod3 fU jU_comp 2).obj (descentSheafMod3 G Q_coinv ρ_Q) :=
    LinearEquiv.ofBijective ((HcMod3 fU jU_comp 2).map SC_sheaf.g).hom ⟨hInj2, hSurj2⟩
  -- Step 6: Compute `H_c^2(U, D(Q_coinv)) ≃ₗ[ZMod 3] (Fin r → ZMod 3)` where `r = finrank (ZMod 3) Q_coinv`!
  let r := Module.finrank (ZMod 3) Q_coinv
  let eQ_fin : Q_coinv ≃ₗ[ZMod 3] (Fin r → ULift.{1} (ZMod 3)) :=
    (Module.finBasis (ZMod 3) Q_coinv).equivFun.trans
      (LinearEquiv.piCongrRight fun _ => (ULift.moduleEquiv (R := ZMod 3)).symm)
  let trivFin : Representation (ZMod 3) H (Fin r → ULift.{1} (ZMod 3)) :=
    Representation.trivial (ZMod 3) H _
  let trivOne : Representation (ZMod 3) H (ULift.{1} (ZMod 3)) :=
    Representation.trivial (ZMod 3) H _
  have : IsIso (G.descentSheafMap eQ_fin.toLinearMap (fun _ _ => rfl) :
      descentSheafMod3 G Q_coinv ρ_Q ⟶
        descentSheafMod3 G (Fin r → ULift.{1} (ZMod 3)) trivFin) :=
    G.isIso_descentSheafMap eQ_fin.toLinearMap (fun _ _ => rfl) eQ_fin.bijective
  let eQ_sheaf : (HcMod3 fU jU_comp 2).obj (descentSheafMod3 G Q_coinv ρ_Q) ≃ₗ[ZMod 3]
      (HcMod3 fU jU_comp 2).obj (descentSheafMod3 G (Fin r → ULift.{1} (ZMod 3)) trivFin) :=
    ((HcMod3 fU jU_comp 2).mapIso (asIso (G.descentSheafMap eQ_fin.toLinearMap (fun _ _ => rfl)))).toLinearEquiv
  have hproj_triv : ∀ j : Fin r, ∀ (h : H) (x : Fin r → ULift.{1} (ZMod 3)),
      (LinearMap.proj (R := ZMod 3) (φ := fun _ : Fin r => ULift.{1} (ZMod 3)) j) (trivFin h x) =
        trivOne h ((LinearMap.proj (R := ZMod 3) j) x) := fun _ _ _ => rfl
  have hsingle_triv : ∀ j : Fin r, ∀ (h : H) (x : ULift.{1} (ZMod 3)),
      (LinearMap.single (ZMod 3) (fun _ : Fin r => ULift.{1} (ZMod 3)) j) (trivOne h x) =
        trivFin h ((LinearMap.single (ZMod 3) (fun _ : Fin r => ULift.{1} (ZMod 3)) j) x) :=
    fun _ _ _ => rfl
  have hsp_triv : ∀ j : Fin r, ∀ (h : H) (x : Fin r → ULift.{1} (ZMod 3)),
      ((LinearMap.single (ZMod 3) (fun _ : Fin r => ULift.{1} (ZMod 3)) j).comp
        (LinearMap.proj (R := ZMod 3) j)) (trivFin h x) =
        trivFin h (((LinearMap.single (ZMod 3) (fun _ : Fin r => ULift.{1} (ZMod 3)) j).comp
          (LinearMap.proj (R := ZMod 3) j)) x) := fun _ _ _ => rfl
  let ePi : (HcMod3 fU jU_comp 2).obj (descentSheafMod3 G (Fin r → ULift.{1} (ZMod 3)) trivFin) ≃ₗ[ZMod 3]
      (Fin r → (HcMod3 fU jU_comp 2).obj (descentSheafMod3 G (ULift.{1} (ZMod 3)) trivOne)) :=
    { toFun := fun x j =>
        ((HcMod3 fU jU_comp 2).map (G.descentSheafMap (ρ₁ := trivFin) (ρ₂ := trivOne)
          (LinearMap.proj (R := ZMod 3) (φ := fun _ : Fin r => ULift.{1} (ZMod 3)) j)
          (hproj_triv j))).hom x
      invFun := fun f =>
        ∑ j : Fin r, ((HcMod3 fU jU_comp 2).map (G.descentSheafMap (ρ₁ := trivOne) (ρ₂ := trivFin)
          (LinearMap.single (ZMod 3) (fun _ : Fin r => ULift.{1} (ZMod 3)) j)
          (hsingle_triv j))).hom (f j)
      map_add' := fun x y => funext fun j => map_add _ x y
      map_smul' := fun c x => funext fun j => map_smul _ c x
      left_inv := fun x => by
        have hid : ∑ j : Fin r,
            (LinearMap.single (ZMod 3) (fun _ : Fin r => ULift.{1} (ZMod 3)) j).comp
              (LinearMap.proj (R := ZMod 3) j) = LinearMap.id := by
          ext v i; simp [Pi.single_apply]
        have hsum_hc : ∑ j : Fin r,
            (HcMod3 fU jU_comp 2).map (G.descentSheafMap (ρ₁ := trivFin) (ρ₂ := trivOne)
              (LinearMap.proj (R := ZMod 3) (φ := fun _ : Fin r => ULift.{1} (ZMod 3)) j)
              (hproj_triv j)) ≫
            (HcMod3 fU jU_comp 2).map (G.descentSheafMap (ρ₁ := trivOne) (ρ₂ := trivFin)
              (LinearMap.single (ZMod 3) (fun _ : Fin r => ULift.{1} (ZMod 3)) j)
              (hsingle_triv j)) = 𝟙 _ := by
          rw [← (HcMod3 fU jU_comp 2).map_id, ← descentSheafMap_id G trivFin]
          have h1 : ∀ j : Fin r,
              (HcMod3 fU jU_comp 2).map (G.descentSheafMap (ρ₁ := trivFin) (ρ₂ := trivOne)
                (LinearMap.proj (R := ZMod 3) (φ := fun _ : Fin r => ULift.{1} (ZMod 3)) j)
                (hproj_triv j)) ≫
              (HcMod3 fU jU_comp 2).map (G.descentSheafMap (ρ₁ := trivOne) (ρ₂ := trivFin)
                (LinearMap.single (ZMod 3) (fun _ : Fin r => ULift.{1} (ZMod 3)) j)
                (hsingle_triv j)) =
              (HcMod3 fU jU_comp 2).map (G.descentSheafMap (ρ₁ := trivFin) (ρ₂ := trivFin)
                ((LinearMap.single (ZMod 3) (fun _ : Fin r => ULift.{1} (ZMod 3)) j).comp
                  (LinearMap.proj (R := ZMod 3) j)) (hsp_triv j)) := fun j => by
            rw [← (HcMod3 fU jU_comp 2).map_comp, G.descentSheafMap_comp]
          simp_rw [h1]
          rw [← Functor.map_sum, ← descentSheafMap_sum G Finset.univ _ hsp_triv]
          congr 1
          apply Sheaf.hom_ext; ext W f; apply Subtype.ext; refine LocallyConstant.ext fun z => ?_
          exact LinearMap.congr_fun hid (f.1 z)
        have hx := ConcreteCategory.congr_hom hsum_hc x
        simpa using hx
      right_inv := fun f => by
        ext i
        dsimp only
        rw [map_sum, Finset.sum_eq_single i]
        · have h1 : (LinearMap.proj (R := ZMod 3) (φ := fun _ : Fin r => ULift.{1} (ZMod 3)) i).comp
              (LinearMap.single (ZMod 3) (fun _ : Fin r => ULift.{1} (ZMod 3)) i) = LinearMap.id := by
            ext v; simp
          have hm : (HcMod3 fU jU_comp 2).map (G.descentSheafMap (ρ₁ := trivOne) (ρ₂ := trivFin)
                (LinearMap.single (ZMod 3) (fun _ : Fin r => ULift.{1} (ZMod 3)) i) (hsingle_triv i)) ≫
              (HcMod3 fU jU_comp 2).map (G.descentSheafMap (ρ₁ := trivFin) (ρ₂ := trivOne)
                (LinearMap.proj (R := ZMod 3) i) (hproj_triv i)) = 𝟙 _ := by
            rw [← (HcMod3 fU jU_comp 2).map_comp, G.descentSheafMap_comp,
              ← (HcMod3 fU jU_comp 2).map_id, ← descentSheafMap_id G trivOne]
            congr 1
            apply Sheaf.hom_ext; ext W s; apply Subtype.ext; refine LocallyConstant.ext fun z => ?_
            exact LinearMap.congr_fun h1 (s.1 z)
          exact ConcreteCategory.congr_hom hm (f i)
        · intro j _ hji
          have h0 : (LinearMap.proj (R := ZMod 3) (φ := fun _ : Fin r => ULift.{1} (ZMod 3)) i).comp
              (LinearMap.single (ZMod 3) (fun _ : Fin r => ULift.{1} (ZMod 3)) j) = 0 := by
            ext v; simp [Pi.single_eq_of_ne (Ne.symm hji)]
          have hm : (HcMod3 fU jU_comp 2).map (G.descentSheafMap (ρ₁ := trivOne) (ρ₂ := trivFin)
                (LinearMap.single (ZMod 3) (fun _ : Fin r => ULift.{1} (ZMod 3)) j) (hsingle_triv j)) ≫
              (HcMod3 fU jU_comp 2).map (G.descentSheafMap (ρ₁ := trivFin) (ρ₂ := trivOne)
                (LinearMap.proj (R := ZMod 3) i) (hproj_triv i)) = 0 := by
            rw [← (HcMod3 fU jU_comp 2).map_comp, G.descentSheafMap_comp,
              ← (HcMod3 fU jU_comp 2).map_zero, ← descentSheafMap_zero G trivOne trivOne]
            congr 1
            apply Sheaf.hom_ext; ext W s; apply Subtype.ext; refine LocallyConstant.ext fun z => ?_
            exact LinearMap.congr_fun h0 (s.1 z)
          exact ConcreteCategory.congr_hom hm (f j)
        · intro hi; exact absurd (Finset.mem_univ i) hi }
  -- Finally, `H_c^2(U, D(ULift (ZMod 3))) ≃ₗ[ZMod 3] ZMod 3` via `coverOpenHcIso` on `id : U ⟶ U`!
  obtain ⟨eConst⟩ := G.nonempty_descentSheaf_iso_constantSheaf (ULift.{1} (ZMod 3)) trivOne (fun _ => rfl)
  let eOne_lc : descentSheafMod3 G (ULift.{1} (ZMod 3)) trivOne ≅
      (etaleModuleDirectImage.{0, 0} (ZMod 3) (𝟙 U)).obj
        (smallEtaleLocallyConstantMapsModuleSheaf.{0, 0} (ZMod 3) U (ULift.{1} (ZMod 3))) :=
    eConst ≪≫
      smallEtaleConstantSheafIsoLocallyConstantMapsModule.{0, 0} (ZMod 3) U
        (ModuleCat.of (ZMod 3) (ULift.{1} (ZMod 3))) ≪≫
      (etaleModuleDirectImageIdIso.{0, 0} (ZMod 3) U).symm.app _
  have : ConnectedSpace U := by
    have : IsIntegral X := IsCurve.toIsVariety.toIsIntegral (k := K) (f := gX)
    have : IsIntegral U := isIntegral_of_isOpenImmersion jU
    infer_instance
  obtain ⟨C_id⟩ := nonempty_coverCompactification K fU gX jU hfU (𝟙 U)
  have hC_id_surj : Function.Surjective C_id.fb.base := by
    have hdenseU : Dense (Set.range jU.base) :=
      jU.isOpenEmbedding.isOpen_range.dense ⟨jU.base (Classical.arbitrary U), ⟨_, rfl⟩⟩
    have hdense_fb : Dense (Set.range C_id.fb.base) := hdenseU.mono (by
      rintro _ ⟨u, rfl⟩
      refine ⟨C_id.j.base u, ?_⟩
      rw [← Scheme.Hom.comp_apply, C_id.w]
      rfl)
    have hcl_eq : Set.range C_id.fb.base = Set.univ := by
      rw [← C_id.fb.isClosedMap.isClosed_range.closure_eq]
      exact hdense_fb.closure_eq
    intro x
    exact (Set.ext_iff.mp hcl_eq x).mpr (Set.mem_univ x)
  have hWid_ne : Nonempty C_id.boundary := by
    obtain ⟨x, hx⟩ := hB_ne
    obtain ⟨y, hy⟩ := hC_id_surj x
    have hy_not : y ∉ Set.range C_id.j.base := by
      rintro ⟨u, rfl⟩
      apply hx
      rw [← hy, ← Scheme.Hom.comp_apply, C_id.w]
      exact ⟨u, rfl⟩
    obtain ⟨w, _⟩ := (C_id.range_boundaryι.symm ▸ hy_not : y ∈ Set.range C_id.boundaryι.base)
    exact ⟨w⟩
  let S_id : Finset (Stacks.Zeta.ClosedPoint C_id.Vb) :=
    (C_id.finite_compl.preimage (Subtype.val_injective.injOn)).toFinset
  have hS_id : ∀ y : Stacks.Zeta.ClosedPoint C_id.Vb, y ∈ S_id ↔ y.1 ∉ Set.range C_id.j.base :=
    fun y => Set.Finite.mem_toFinset _
  let Ψ_id := C_id.extendIso fU hfU (Iso.refl U) (Category.id_comp _)
  have hΨ_id : Ψ_id.hom ≫ C_id.q = C_id.q := C_id.extend_comp_q fU hfU (𝟙 U) (Category.id_comp _)
  have sqΨ_id : IsPullback (Iso.refl U).hom C_id.j C_id.j Ψ_id.hom :=
    C_id.isPullback_extend fU hfU (Iso.refl U) (Category.id_comp _)
  let ΨW_id := C_id.boundaryExtend hfU (Iso.refl U) (Category.id_comp _)
  have hΨW_id : ΨW_id ≫ C_id.boundaryι = C_id.boundaryι ≫ Ψ_id.hom :=
    C_id.boundaryExtend_comp_ι hfU (Iso.refl U) (Category.id_comp _)
  obtain ⟨_, ⟨e2_id, _⟩, _⟩ := curve_open_closed_mod3_equivariant C_id.q C_id.j C_id.boundaryι
    C_id.range_j_eq_compl C_id.isClosed_compl S_id hS_id (Iso.refl U) Ψ_id hΨ_id sqΨ_id ΨW_id hΨW_id
  obtain ⟨eCov_id, _⟩ := coverOpenHcIso_intertwines_pushforward gX jU hfU jU_comp (𝟙 U) C_id
    (Iso.refl U) (Category.id_comp _) 2
  let eOne : (HcMod3 fU jU_comp 2).obj (descentSheafMod3 G (ULift.{1} (ZMod 3)) trivOne) ≃ₗ[ZMod 3]
      ZMod 3 :=
    (((HcMod3 fU jU_comp 2).mapIso eOne_lc ≪≫ eCov_id).toLinearEquiv).trans e2_id
  let eFinal : (HcMod3 fU jU_comp 2).obj (descentSheafMod3 G N ρ) ≃ₗ[ZMod 3]
      (Fin r → ZMod 3) :=
    eNQ.trans (eQ_sheaf.trans (ePi.trans (LinearEquiv.piCongrRight fun _ => eOne)))
  refine ⟨Module.Finite.equiv eFinal.symm, ?_⟩
  rw [eFinal.finrank_eq, Module.finrank_fin_fun]

end CoverOpenHcBridge

/-! ### §1.5. Assembly of Mod-3 1D Grothendieck–Ogg–Shafarevich (`gos_mod3_lisse_open_curve`) -/

section Mod3GOSAssembly

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme Opposite
open Stacks.EtaleCohomology
open scoped Classical TensorProduct Polynomial

/-! #### §1.5A. `CurveAutAction` and Galois Function-Field Fixed Points -/

private lemma isCurve_of_open_immersion
    {K : Type} [Field K] {X U : Scheme.{0}} (gX : X ⟶ Spec (.of K))
    [IsCurve K gX] [IsProper gX]
    (jU : U ⟶ X) [IsOpenImmersion jU] [Nonempty U]
    {fU : U ⟶ Spec (.of K)} (hfU : jU ≫ gX = fU) :
    IsCurve K fU := by
  have : IsIntegral X := IsCurve.toIsVariety.toIsIntegral (k := K) (f := gX)
  have : IsIntegral U := isIntegral_of_isOpenImmersion jU
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian gX
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace gX
  have : IsNoetherian X := ⟨⟩
  have hdimU_eq : topologicalKrullDim U = 1 := by
    rw [← IsCurve.topologicalKrullDim_eq_one gX,
      topologicalKrullDim_eq_of_isOpen K X gX (Set.range jU.base) jU.isOpenEmbedding.isOpen_range
        (Set.range_nonempty _)]
    exact IsHomeomorph.topologicalKrullDim_eq _
      (jU.isOpenEmbedding.toIsEmbedding.toHomeomorph).isHomeomorph
  have : IsSeparated fU := hfU ▸ inferInstance
  have : LocallyOfFiniteType fU := hfU ▸ inferInstance
  have : QuasiCompact jU := inferInstance
  have : QuasiCompact fU := hfU ▸ inferInstance
  have : IsIntegral ((𝟭 Scheme).obj U) := ‹IsIntegral U›
  exact (isCurve_iff K fU).2 ⟨IsVariety.mk, hdimU_eq⟩

/-- The faithful `CurveAutAction C.q H` induced on a smooth projective compactification `C` of a
connected finite étale Galois covering `G : EtaleGaloisCovering U H`. -/
def etaleGaloisCurveAutAction
    {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    {X U : Scheme.{0}} (gX : X ⟶ Spec (.of K))
    [IsCurve K gX] [Smooth gX] [IsProper gX]
    (jU : U ⟶ X) [IsOpenImmersion jU]
    {fU : U ⟶ Spec (.of K)} (hfU : jU ≫ gX = fU)
    {H : Type} [Group H]
    (G : EtaleGaloisCovering U H) [IsFinite G.cover.hom] [ConnectedSpace G.cover.left]
    (C : CoverCompactification K gX jU G.cover.hom) :
    CurveAutAction C.q H :=
  haveI : ConnectedSpace ((𝟭 Scheme).obj G.cover.left) := ‹ConnectedSpace G.cover.left›
  { iso := fun h => C.extendIso fU hfU (etaleGaloisActIso G h) (G.act_comp_hom h)
    comp_struct := fun h => C.extend_comp_q fU hfU (G.act h) (G.act_comp_hom h)
    iso_one := Iso.ext (by
      change C.extend fU hfU (G.act 1) (G.act_comp_hom 1) = 𝟙 C.Vb
      rw [← C.extend_id fU hfU]
      exact (C.eq_extend fU hfU (𝟙 _) (Category.id_comp _) _ (C.extend_comp_q fU hfU _ _)
        (by rw [C.j_comp_extend, G.act_one]; rfl)))
    iso_mul := fun h₁ h₂ => by
      change C.extend fU hfU (G.act (h₁ * h₂)) (G.act_comp_hom (h₁ * h₂)) =
        C.extend fU hfU (G.act h₂) (G.act_comp_hom h₂) ≫
          C.extend fU hfU (G.act h₁) (G.act_comp_hom h₁)
      rw [← C.extend_comp fU hfU]
      exact (C.eq_extend fU hfU (G.act h₂ ≫ G.act h₁) _ _ (C.extend_comp_q fU hfU _ _)
        (by rw [C.j_comp_extend, G.act_mul]))
    faithful := fun h₁ h₂ heq => by
      have hhom : C.extend fU hfU (G.act h₁) (G.act_comp_hom h₁) =
          C.extend fU hfU (G.act h₂) (G.act_comp_hom h₂) := congrArg Iso.hom heq
      have hV : G.act h₁ = G.act h₂ := by
        apply (cancel_mono C.j).mp
        rw [← C.j_comp_extend fU hfU (G.act h₁) (G.act_comp_hom h₁),
          ← C.j_comp_extend fU hfU (G.act h₂) (G.act_comp_hom h₂), hhom]
      have : Nonempty G.cover.left := ConnectedSpace.toNonempty
      exact G.eq_of_comp_eq (𝟙 G.cover.left) (by simpa using hV) }

lemma isDominant_coverCompactification_fb
    {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    {X U : Scheme.{0}} (gX : X ⟶ Spec (.of K))
    [IsCurve K gX] [Smooth gX] [IsProper gX]
    (jU : U ⟶ X) [IsOpenImmersion jU] [Nonempty U]
    {H : Type} [Group H]
    (G : EtaleGaloisCovering U H) [IsFinite G.cover.hom] [ConnectedSpace G.cover.left]
    (C : CoverCompactification K gX jU G.cover.hom) :
    IsDominant C.fb := by
  have : IsIntegral X := IsCurve.toIsVariety.toIsIntegral (k := K) (f := gX)
  have hdenseU : Dense (Set.range jU.base) :=
    jU.isOpenEmbedding.isOpen_range.dense ⟨jU.base (Classical.arbitrary U), ⟨_, rfl⟩⟩
  refine ⟨hdenseU.mono ?_⟩
  rintro _ ⟨u, rfl⟩
  obtain ⟨v, hv⟩ := G.surjective u
  refine ⟨C.j.base v, ?_⟩
  rw [← Scheme.Hom.comp_apply, C.w, Scheme.Hom.comp_apply, hv]

/-- For a connected finite étale Galois covering `G : EtaleGaloisCovering U H` of an open curve
`U ⊆ X` with compactification `C`, `X.functionField` identifies with `C.Vb.functionField^H`. -/
lemma exists_functionField_equiv_fixedPoints_of_etaleGaloisCovering
    {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    {X U : Scheme.{0}} (gX : X ⟶ Spec (.of K))
    [IsCurve K gX] [Smooth gX] [IsProper gX]
    (jU : U ⟶ X) [IsOpenImmersion jU] [Nonempty U]
    {fU : U ⟶ Spec (.of K)} (hfU : jU ≫ gX = fU)
    {H : Type} [Group H] [Fintype H]
    (G : EtaleGaloisCovering U H) [IsFinite G.cover.hom] [ConnectedSpace G.cover.left]
    (C : CoverCompactification K gX jU G.cover.hom) :
    haveI : IsDominant C.fb := isDominant_coverCompactification_fb gX jU G C
    let act := etaleGaloisCurveAutAction gX jU hfU G C
    letI : MulSemiringAction H C.Vb.functionField := act.fieldMulSemiringAction
    ∃ eL : X.functionField ≃+* FixedPoints.subfield H C.Vb.functionField,
      ∀ z : X.functionField,
        ((eL z : FixedPoints.subfield H C.Vb.functionField) : C.Vb.functionField) =
          (Scheme.Hom.functionFieldMap C.fb).hom z := by
  have : ConnectedSpace ((𝟭 Scheme).obj G.cover.left) := ‹ConnectedSpace G.cover.left›
  let V : Scheme.{0} := G.cover.left
  let f : V ⟶ U := G.cover.hom
  have : IsFinite f := ‹IsFinite G.cover.hom›
  have : Etale f := G.cover.prop
  have : Nonempty V := ConnectedSpace.toNonempty
  have : IsIntegral X := IsCurve.toIsVariety.toIsIntegral (k := K) (f := gX)
  have : IsIntegral U := isIntegral_of_isOpenImmersion jU
  have : IsIntegral V := isIntegral_of_isOpenImmersion C.j
  have : IsDominant C.fb := isDominant_coverCompactification_fb gX jU G C
  have : IsDominant jU := ⟨jU.isOpenEmbedding.isOpen_range.dense ⟨jU.base (Classical.arbitrary U), ⟨_, rfl⟩⟩⟩
  have : IsDominant f := ⟨G.surjective.denseRange⟩
  let act := etaleGaloisCurveAutAction gX jU hfU G C
  let _ : MulSemiringAction H C.Vb.functionField := act.fieldMulSemiringAction
  let φ : X.functionField →+* C.Vb.functionField := (Scheme.Hom.functionFieldMap C.fb).hom
  have hφ_inv : ∀ (h : H) (z : X.functionField), h • φ z = φ z := by
    intro h z
    change (act.actField h) (φ z) = φ z
    change (Stacks.Chow.functionFieldRingEquivOfIso (act.iso h⁻¹)).symm (φ z) = φ z
    rw [functionFieldRingEquivOfIso_symm_apply]
    change (Scheme.Hom.functionFieldMap C.fb ≫ Scheme.Hom.functionFieldMap (act.iso h⁻¹).hom).hom z =
      (Scheme.Hom.functionFieldMap C.fb).hom z
    have hcomp : (act.iso h⁻¹).hom ≫ C.fb = C.fb :=
      C.extend_comp_fb fU hfU (G.act h⁻¹) (G.act_comp_hom h⁻¹)
    exact congrArg (fun m => m.hom z)
      ((functionFieldMap_comp_eq (act.iso h⁻¹).hom C.fb).symm.trans (functionFieldMap_congr hcomp))
  let φ₀ : X.functionField →+* FixedPoints.subfield H C.Vb.functionField :=
    φ.codRestrict (FixedPoints.subfield H C.Vb.functionField) (fun z h => hφ_inv h z)
  let W_U : U.Opens := (U.affineCover.f (U.affineCover.idx (genericPoint U))).opensRange
  have hWU : IsAffineOpen W_U := isAffineOpen_opensRange _
  have hηU : genericPoint U ∈ W_U := U.affineCover.covers (genericPoint U)
  have : Nonempty W_U := ⟨⟨genericPoint U, hηU⟩⟩
  let W_V : V.Opens := f ⁻¹ᵁ W_U
  have hWV : IsAffineOpen W_V := hWU.preimage f
  have hηV : genericPoint V ∈ W_V := by
    change f.base (genericPoint V) ∈ W_U
    rw [genericPoint_eq_of_isDominant f]
    exact hηU
  have : Nonempty W_V := ⟨⟨genericPoint V, hηV⟩⟩
  let A := Γ(U, W_U)
  let B := Γ(V, W_V)
  have hFracA : IsFractionRing A U.functionField :=
    functionField_isFractionRing_of_isAffineOpen U W_U hWU
  have hFracB : IsFractionRing B V.functionField :=
    functionField_isFractionRing_of_isAffineOpen V W_V hWV
  have : IsDomain A := Function.Injective.isDomain _ (IsFractionRing.injective A U.functionField)
  have : IsDomain B := Function.Injective.isDomain _ (IsFractionRing.injective B V.functionField)
  let _ : Algebra A B := (f.app W_U).hom.toAlgebra
  have hEtAB : Algebra.Etale A B := by
    have h := HasRingHomProperty.appLE (P := @Etale) (f := f) ‹Etale f› ⟨W_U, hWU⟩ ⟨W_V, hWV⟩ le_rfl
    have heq : f.appLE W_U W_V le_rfl = f.app W_U := by
      change f.app W_U ≫ V.presheaf.map (𝟙 _) = f.app W_U
      rw [V.presheaf.map_id, Category.comp_id]
    rw [heq] at h
    exact RingHom.etale_algebraMap.mp h
  have hFinAB : Module.Finite A B := by
    have : IsAffine W_U.toScheme := hWU
    have : IsAffine W_V.toScheme := hWV
    have hfin_res : IsFinite (f ∣_ W_U) := inferInstance
    have hspec : Spec.map (f ∣_ W_U).appTop =
        W_V.toScheme.isoSpec.inv ≫ (f ∣_ W_U) ≫ W_U.toScheme.isoSpec.hom := by
      rw [← Scheme.isoSpec_hom_naturality (f ∣_ W_U), Iso.inv_hom_id_assoc]
    have hfin_top : RingHom.Finite (f ∣_ W_U).appTop.hom :=
      (IsFinite.SpecMap_iff _).mp (hspec ▸ inferInstance)
    have hmr := morphismRestrict_appTop f W_U
    have hfin_mor : RingHom.Finite
        (f.app (W_U.ι ''ᵁ ⊤) ≫ V.presheaf.map
          (eqToHom (by ext x; simp : (f ⁻¹ᵁ W_U).ι ''ᵁ (f ∣_ W_U) ⁻¹ᵁ ⊤ = f ⁻¹ᵁ (W_U.ι ''ᵁ ⊤))).op).hom := by
      have h := congrArg (fun m : Γ(W_U.toScheme, ⊤) ⟶ Γ(W_V.toScheme, ⊤) => m.hom) hmr
      exact h ▸ hfin_top
    have hfin_img : RingHom.Finite (f.app (W_U.ι ''ᵁ ⊤)).hom := by
      rw [CommRingCat.hom_comp, RingHom.finite_respectsIso.cancel_right_isIso] at hfin_mor
      exact hfin_mor
    have himg : W_U.ι ''ᵁ ⊤ = W_U := by ext x; simp
    have hnat := f.naturality (eqToHom himg.symm).op
    refine RingHom.finite_algebraMap.mp ?_
    change RingHom.Finite (f.app W_U).hom
    have h1 : RingHom.Finite (U.presheaf.map (eqToHom himg.symm).op ≫ f.app W_U).hom := by
      rw [hnat, CommRingCat.hom_comp, RingHom.finite_respectsIso.cancel_right_isIso]
      exact hfin_img
    rw [CommRingCat.hom_comp, RingHom.finite_respectsIso.cancel_left_isIso] at h1
    exact h1
  let _ : Algebra U.functionField V.functionField := (Scheme.Hom.functionFieldMap f).hom.toAlgebra
  let _ : Algebra A V.functionField :=
    ((Scheme.Hom.functionFieldMap f).hom.comp (U.germToFunctionField W_U).hom).toAlgebra
  have hcomm_AB : ∀ a : A, algebraMap B V.functionField (algebraMap A B a) =
      algebraMap U.functionField V.functionField (algebraMap A U.functionField a) := by
    intro a
    change (f.app W_U ≫ V.presheaf.germ W_V (genericPoint V) hηV) a =
      (U.presheaf.germ W_U (genericPoint U) hηU ≫
        U.presheaf.stalkSpecializes (specializes_genericPoint_of_isDominant f) ≫
        f.stalkMap (genericPoint V)) a
    rw [TopCat.Presheaf.germ_stalkSpecializes_assoc U.presheaf hηU
      (specializes_genericPoint_of_isDominant f)]
    exact congrArg (fun m => m a) (f.germ_stalkMap W_U (genericPoint V) hηV).symm
  let _ : IsScalarTower A U.functionField V.functionField :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : IsScalarTower A B V.functionField :=
    IsScalarTower.of_algebraMap_eq fun a => (hcomm_AB a).symm
  let tensMap : U.functionField ⊗[A] B →ₐ[U.functionField] V.functionField :=
    Algebra.TensorProduct.lift (Algebra.ofId U.functionField V.functionField)
      { toRingHom := algebraMap B V.functionField
        commutes' := fun a => hcomm_AB a } (fun _ _ => mul_comm _ _)
  have htens_tmul : ∀ (q : U.functionField) (b : B),
      tensMap (q ⊗ₜ[A] b) = algebraMap U.functionField V.functionField q * algebraMap B V.functionField b :=
    fun _ _ => rfl
  have htens_inj : Function.Injective tensMap := by
    have hex_single : ∀ x : U.functionField ⊗[A] B,
        ∃ (s : nonZeroDivisors A) (b : B),
          x = (algebraMap A U.functionField s)⁻¹ ⊗ₜ[A] b := by
      intro x
      induction x using TensorProduct.inductionOn with
      | tmul q b =>
        obtain ⟨⟨a, s⟩, hq⟩ := IsLocalization.surj (nonZeroDivisors A) q
        have hs0 : algebraMap A U.functionField s ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective A U.functionField)).mpr
            (mem_nonZeroDivisors_iff_ne_zero.mp s.2)
        have hq' : q = algebraMap A U.functionField a * (algebraMap A U.functionField s)⁻¹ := by
          apply mul_right_cancel₀ hs0
          rw [mul_assoc, inv_mul_cancel₀ hs0, mul_one]
          exact hq
        refine ⟨s, a • b, ?_⟩
        rw [hq', ← Algebra.smul_def, TensorProduct.smul_tmul]
      | add x y hx hy =>
        obtain ⟨s₁, b₁, rfl⟩ := hx
        obtain ⟨s₂, b₂, rfl⟩ := hy
        refine ⟨s₁ * s₂, (s₂ : A) • b₁ + (s₁ : A) • b₂, ?_⟩
        have hs₁ : algebraMap A U.functionField s₁ ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective A U.functionField)).mpr
            (mem_nonZeroDivisors_iff_ne_zero.mp s₁.2)
        have hs₂ : algebraMap A U.functionField s₂ ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective A U.functionField)).mpr
            (mem_nonZeroDivisors_iff_ne_zero.mp s₂.2)
        rw [TensorProduct.tmul_add, ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul]
        congr 1
        · rw [Submonoid.coe_mul, map_mul, mul_inv, Algebra.smul_def]
          congr 1
          field_simp [hs₁, hs₂]
        · rw [Submonoid.coe_mul, map_mul, mul_inv, Algebra.smul_def]
          congr 1
          field_simp [hs₁, hs₂]
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨s, b, rfl⟩ := hex_single x
    have hs0 : algebraMap A U.functionField s ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective A U.functionField)).mpr
        (mem_nonZeroDivisors_iff_ne_zero.mp s.2)
    have h0 : algebraMap U.functionField V.functionField (algebraMap A U.functionField s)⁻¹ *
        algebraMap B V.functionField b = 0 := by
      rw [← htens_tmul]
      exact hx
    have hb0 : algebraMap B V.functionField b = 0 :=
      (mul_eq_zero.mp h0).resolve_left (by simp [hs0])
    have hb : b = 0 := IsFractionRing.injective B V.functionField (by simpa using hb0)
    rw [hb, TensorProduct.tmul_zero]
  have hFinTens : Module.Finite U.functionField (U.functionField ⊗[A] B) := inferInstance
  have hDomTens : IsDomain (U.functionField ⊗[A] B) :=
    Function.Injective.isDomain tensMap.toRingHom htens_inj
  have : Algebra.IsIntegral U.functionField (U.functionField ⊗[A] B) :=
    Algebra.IsIntegral.of_finite U.functionField _
  have hFieldTens : IsField (U.functionField ⊗[A] B) :=
    (Algebra.IsIntegral.isField_iff_isField
      (algebraMap U.functionField (U.functionField ⊗[A] B)).injective).mp
        (Field.toIsField U.functionField)
  have htens_surj : Function.Surjective tensMap := by
    intro y
    obtain ⟨⟨b₁, b₂⟩, hy⟩ := IsLocalization.surj (nonZeroDivisors B) y
    have hb2 : (1 : U.functionField) ⊗ₜ[A] (b₂ : B) ≠ 0 := by
      intro h0
      have h1 : tensMap ((1 : U.functionField) ⊗ₜ[A] (b₂ : B)) = 0 := by rw [h0, map_zero]
      rw [htens_tmul, map_one, one_mul] at h1
      exact (mem_nonZeroDivisors_iff_ne_zero.mp b₂.2)
        (IsFractionRing.injective B V.functionField (by simp [h1]))
    obtain ⟨inv2, hinv2⟩ := hFieldTens.mul_inv_cancel hb2
    refine ⟨((1 : U.functionField) ⊗ₜ[A] b₁) * inv2, ?_⟩
    have hb2V : algebraMap B V.functionField b₂ ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective B V.functionField)).mpr
        (mem_nonZeroDivisors_iff_ne_zero.mp b₂.2)
    have htmul_b2 : algebraMap B V.functionField b₂ = tensMap ((1 : U.functionField) ⊗ₜ[A] (b₂ : B)) := by
      rw [htens_tmul, map_one, one_mul]
    apply mul_right_cancel₀ hb2V
    calc tensMap (((1 : U.functionField) ⊗ₜ[A] b₁) * inv2) * algebraMap B V.functionField b₂
        = tensMap (((1 : U.functionField) ⊗ₜ[A] b₁) * inv2) *
            tensMap ((1 : U.functionField) ⊗ₜ[A] (b₂ : B)) := by rw [htmul_b2]
      _ = tensMap (((1 : U.functionField) ⊗ₜ[A] b₁) * (inv2 * ((1 : U.functionField) ⊗ₜ[A] (b₂ : B)))) := by
          rw [← map_mul, mul_assoc]
      _ = tensMap ((1 : U.functionField) ⊗ₜ[A] b₁) := by rw [mul_comm inv2, hinv2, mul_one]
      _ = algebraMap B V.functionField b₁ := by rw [htens_tmul, map_one, one_mul]
      _ = y * algebraMap B V.functionField b₂ := hy.symm
  let eTens : U.functionField ⊗[A] B ≃ₐ[U.functionField] V.functionField :=
    AlgEquiv.ofBijective tensMap ⟨htens_inj, htens_surj⟩
  have hFinUV : Module.Finite U.functionField V.functionField :=
    Module.Finite.equiv eTens.toLinearEquiv
  have hEtUV : Algebra.Etale U.functionField V.functionField :=
    Algebra.Etale.of_equiv eTens
  have hSepUV : Algebra.IsSeparable U.functionField V.functionField :=
    (Algebra.FormallyUnramified.iff_isSeparable U.functionField V.functionField).mp inferInstance
  let Ω := AlgebraicClosure V.functionField
  let ι_V : Spec (.of Ω) ⟶ V :=
    Spec.map (CommRingCat.ofHom (algebraMap V.functionField Ω)) ≫ V.fromSpecStalk (genericPoint V)
  have hfrom_f : V.fromSpecStalk (genericPoint V) ≫ f =
      Spec.map (Scheme.Hom.functionFieldMap f) ≫ U.fromSpecStalk (genericPoint U) := by
    rw [Scheme.Hom.functionFieldMap, Spec.map_comp, Category.assoc,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk (X := U)
        (specializes_genericPoint_of_isDominant f),
      Scheme.SpecMap_stalkMap_fromSpecStalk f]
  have hmono_from : ∀ (σ₁ σ₂ : V.functionField →+* Ω),
      Spec.map (CommRingCat.ofHom σ₁) ≫ V.fromSpecStalk (genericPoint V) =
      Spec.map (CommRingCat.ofHom σ₂) ≫ V.fromSpecStalk (genericPoint V) → σ₁ = σ₂ := by
    intro σ₁ σ₂ heq
    rw [← hWV.fromSpecStalk_eq_fromSpecStalk hηV, IsAffineOpen.fromSpecStalk,
      ← Category.assoc, ← Category.assoc] at heq
    have heq' := (cancel_mono hWV.fromSpec).mp heq
    rw [← Spec.map_comp, ← Spec.map_comp] at heq'
    have hring := congrArg CommRingCat.Hom.hom (Spec.map_injective heq')
    exact IsLocalization.ringHom_ext (nonZeroDivisors B) hring
  have hcard_emb : Nat.card (Field.Emb U.functionField V.functionField) ≤ Fintype.card H := by
    have hpick : ∀ σ : Field.Emb U.functionField V.functionField,
        ∃ h : H, ι_V ≫ G.act h =
          Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ V.fromSpecStalk (genericPoint V) := by
      intro σ
      let mσ : Spec (.of Ω) ⟶ V :=
        Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ V.fromSpecStalk (genericPoint V)
      have hm_eq : ι_V ≫ f = mσ ≫ f := by
        dsimp only [ι_V, mσ]
        rw [Category.assoc, Category.assoc, hfrom_f, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
        congr 2
        refine CommRingCat.hom_ext (RingHom.ext fun z => ?_)
        change algebraMap V.functionField Ω (algebraMap U.functionField V.functionField z) =
          σ (algebraMap U.functionField V.functionField z)
        rw [σ.commutes]
        rfl
      have : Nonempty (Spec (.of Ω)) := inferInstance
      let w0 : Spec (.of Ω) := Classical.arbitrary _
      obtain ⟨h, hw, hmem⟩ := G.exists_mem_agreeLocus ι_V mσ hm_eq w0
      refine ⟨h, ?_⟩
      let O := Scheme.Hom.agreeLocus f (ι_V ≫ G.act h) mσ hw
      have hOtop : O = ⊤ := by
        ext x
        exact ⟨fun _ => trivial, fun _ => (Subsingleton.elim x w0) ▸ hmem⟩
      have hι : O.ι ≫ (ι_V ≫ G.act h) = O.ι ≫ mσ := Scheme.Hom.agreeLocus_ι_comp f _ _ hw
      have hIso : IsIso O.ι := by
        rw [hOtop]
        infer_instance
      exact (IsIso.inv_hom_id_assoc O.ι (ι_V ≫ G.act h)).symm.trans
        ((congrArg (inv O.ι ≫ ·) hι).trans (IsIso.inv_hom_id_assoc O.ι mσ))
    choose g hg using hpick
    have hg_inj : Function.Injective g := by
      intro σ₁ σ₂ heq
      apply AlgHom.ext
      have h1 : Spec.map (CommRingCat.ofHom σ₁.toRingHom) ≫ V.fromSpecStalk (genericPoint V) =
          Spec.map (CommRingCat.ofHom σ₂.toRingHom) ≫ V.fromSpecStalk (genericPoint V) := by
        rw [← hg σ₁, ← hg σ₂, heq]
      exact RingHom.congr_fun (hmono_from σ₁.toRingHom σ₂.toRingHom h1)
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective g hg_inj
  have hfin_UV_le : Module.finrank U.functionField V.functionField ≤ Fintype.card H := by
    rw [← (Field.finSepDegree_eq_finrank_iff U.functionField V.functionField).mpr hSepUV]
    exact hcard_emb
  have hIsoStalkSpec : ∀ {Z₁ Z₂ : Scheme.{0}} [IsIntegral Z₁] [IsIntegral Z₂]
      (ι : Z₁ ⟶ Z₂) [IsOpenImmersion ι] [Nonempty Z₁],
      haveI : IsDominant ι := ⟨ι.isOpenEmbedding.isOpen_range.dense ⟨ι.base (Classical.arbitrary Z₁), ⟨_, rfl⟩⟩⟩
      IsIso (Scheme.Hom.functionFieldMap ι) := by
    intro Z₁ Z₂ _ _ ι _ _
    have : IsDominant ι := ⟨ι.isOpenEmbedding.isOpen_range.dense ⟨ι.base (Classical.arbitrary Z₁), ⟨_, rfl⟩⟩⟩
    rw [Scheme.Hom.functionFieldMap]
    have : IsIso (ι.stalkMap (genericPoint Z₁)) := (IsOpenImmersion.iff_isIso_stalkMap.mp inferInstance).2 _
    have hsp : ι.base (genericPoint Z₁) = genericPoint Z₂ := genericPoint_eq_of_isOpenImmersion ι
    have haux : ∀ (x y : Z₂) (hxy : x = y) (hsp' : x ⤳ y), IsIso (Z₂.presheaf.stalkSpecializes hsp') := by
      intro x y hxy hsp'
      subst hxy
      rw [TopCat.Presheaf.stalkSpecializes_refl]
      infer_instance
    have : IsIso (Z₂.presheaf.stalkSpecializes (specializes_genericPoint_of_isDominant ι)) :=
      haux _ _ hsp _
    infer_instance
  have : IsIso (Scheme.Hom.functionFieldMap jU) := hIsoStalkSpec jU
  have : IsIso (Scheme.Hom.functionFieldMap C.j) := hIsoStalkSpec C.j
  let eXU : X.functionField ≃+* U.functionField :=
    (asIso (Scheme.Hom.functionFieldMap jU)).commRingCatIsoToRingEquiv
  let eCV : C.Vb.functionField ≃+* V.functionField :=
    (asIso (Scheme.Hom.functionFieldMap C.j)).commRingCatIsoToRingEquiv
  have he_comm : ∀ z : X.functionField, eCV (φ z) = algebraMap U.functionField V.functionField (eXU z) := by
    intro z
    change (Scheme.Hom.functionFieldMap C.fb ≫ Scheme.Hom.functionFieldMap C.j).hom z =
      (Scheme.Hom.functionFieldMap jU ≫ Scheme.Hom.functionFieldMap f).hom z
    have hdom1 : IsDominant (C.j ≫ C.fb) := inferInstance
    have hdom2 : IsDominant (f ≫ jU) := inferInstance
    rw [← functionFieldMap_comp_eq C.j C.fb, ← functionFieldMap_comp_eq f jU,
      functionFieldMap_congr C.w]
  let _ : Algebra X.functionField C.Vb.functionField := φ.toAlgebra
  let _ : Algebra X.functionField (FixedPoints.subfield H C.Vb.functionField) := φ₀.toAlgebra
  let _ : IsScalarTower X.functionField (FixedPoints.subfield H C.Vb.functionField) C.Vb.functionField :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let bUV := Module.finBasis U.functionField V.functionField
  let bXC : Module.Basis (Fin (Module.finrank U.functionField V.functionField))
      X.functionField C.Vb.functionField :=
    Module.Basis.mk (v := fun i => eCV.symm (bUV i))
      (by
        rw [linearIndependent_iff']
        intro s c hc i hi
        have h1 := congrArg eCV hc
        rw [map_sum, map_zero] at h1
        have h2 : ∑ j ∈ s, eXU (c j) • bUV j = 0 := by
          rw [← h1]
          refine Finset.sum_congr rfl fun j _ => ?_
          change eXU (c j) • bUV j = eCV (φ (c j) * eCV.symm (bUV j))
          rw [map_mul, he_comm, eCV.apply_symm_apply]
          rfl
        have h0 := linearIndependent_iff'.mp bUV.linearIndependent s (fun j => eXU (c j)) h2 i hi
        exact eXU.injective (h0.trans (map_zero eXU).symm))
      (by
        intro w _
        let rep := bUV.repr (eCV w)
        have hw : w = ∑ i, eXU.symm (rep i) • eCV.symm (bUV i) := by
          apply eCV.injective
          rw [map_sum]
          have hsum : eCV w = ∑ i, rep i • bUV i := (bUV.sum_repr (eCV w)).symm
          rw [hsum]
          refine Finset.sum_congr rfl fun i _ => ?_
          change rep i • bUV i = eCV (φ (eXU.symm (rep i)) * eCV.symm (bUV i))
          rw [map_mul, he_comm, eXU.apply_symm_apply, eCV.apply_symm_apply]
          rfl
        rw [hw]
        exact Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  have hFinXC : Module.Finite X.functionField C.Vb.functionField :=
    Module.Finite.of_basis bXC
  have hfin_XC_le : Module.finrank X.functionField C.Vb.functionField ≤ Fintype.card H := by
    rw [Module.finrank_eq_card_basis bXC, Fintype.card_fin]
    exact hfin_UV_le
  have : FaithfulSMul H C.Vb.functionField := by
    let _ := Stacks.Zeta.ffAlg C.q
    refine ⟨fun {h₁ h₂} h => act.actField_injective ?_⟩
    exact AlgEquiv.ext fun z => h z
  have hfin_LC : Module.finrank (FixedPoints.subfield H C.Vb.functionField) C.Vb.functionField =
      Fintype.card H := FixedPoints.finrank_eq_card H C.Vb.functionField
  have hfin_XL : Module.Finite X.functionField (FixedPoints.subfield H C.Vb.functionField) :=
    Module.Finite.of_injective
      (IsScalarTower.toAlgHom X.functionField (FixedPoints.subfield H C.Vb.functionField) C.Vb.functionField).toLinearMap
      Subtype.val_injective
  have hmul := Module.finrank_mul_finrank X.functionField
    (FixedPoints.subfield H C.Vb.functionField) C.Vb.functionField
  rw [hfin_LC] at hmul
  have hpos_XL : 0 < Module.finrank X.functionField (FixedPoints.subfield H C.Vb.functionField) :=
    Module.finrank_pos
  have hpos_H : 0 < Fintype.card H := Fintype.card_pos
  have hXL_eq1 : Module.finrank X.functionField (FixedPoints.subfield H C.Vb.functionField) = 1 := by
    nlinarith
  have hφ₀_surj : Function.Surjective φ₀ := by
    have htop : (LinearMap.range (Algebra.linearMap X.functionField
        (FixedPoints.subfield H C.Vb.functionField))) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [LinearMap.finrank_range_of_inj φ₀.injective, Module.finrank_self, hXL_eq1]
    intro y
    have hy : y ∈ LinearMap.range (Algebra.linearMap X.functionField
        (FixedPoints.subfield H C.Vb.functionField)) := htop ▸ Submodule.mem_top
    exact hy
  exact ⟨RingEquiv.ofBijective φ₀ ⟨φ₀.injective, hφ₀_surj⟩, fun _ => rfl⟩

/-! #### §1.5B. Intermediate Quotient Covers and Equivariant Pushforward-Descent Comparison -/

private lemma surjective_of_isFinite_etale_of_connected {V Y : Scheme.{0}}
    [ConnectedSpace Y] [Nonempty V] (q : V ⟶ Y) [IsFinite q] [Etale q] :
    Function.Surjective q.base := by
  have hclopen : IsClopen (Set.range q.base) :=
    ⟨q.isClosedMap.isClosed_range, (AlgebraicGeometry.isOpenMap_of_etale q inferInstance).isOpen_range⟩
  have huniv : Set.range q.base = Set.univ := hclopen.eq_univ (Set.range_nonempty _)
  intro y
  exact (Set.ext_iff.mp huniv y).mpr (Set.mem_univ y)

private lemma isClosed_agreeLocus_of_isSeparated {W A X : Scheme.{0}}
    (f : A ⟶ X) [FormallyUnramified f] [LocallyOfFiniteType f] [IsSeparated f]
    (a b : W ⟶ A) (h : a ≫ f = b ≫ f) :
    IsClosed (Scheme.Hom.agreeLocus f a b h : Set W) :=
  (pullback.diagonal f).isClosedMap.isClosed_range.preimage (pullback.lift a b h).base.hom.continuous

/-- Intermediate quotient cover `V → Y = V/K_sub → U` with induced automorphism `a₀ : Y ≅ Y`
coming from an element `j₀ ∈ N_H(K_sub)`. -/
structure IntermediateQuotientCover {U : Scheme.{0}} {H : Type} [Group H]
    (G : EtaleGaloisCovering U H) [IsFinite G.cover.hom]
    (K_sub : Subgroup H) (j₀ : H) where
  Y : Scheme.{0}
  hom : Y ⟶ U
  [isFinite_hom : IsFinite hom]
  [etale_hom : Etale hom]
  [connected_Y : ConnectedSpace Y]
  q : G.cover.left ⟶ Y
  [isFinite_q : IsFinite q]
  [etale_q : Etale q]
  q_comp_hom : q ≫ hom = G.cover.hom
  act_comp_q : ∀ k : K_sub, G.act k.1 ≫ q = q
  surjective_q : Function.Surjective q.base
  exists_mem_agreeLocus_q : ∀ {W : Scheme.{0}} (a b : W ⟶ G.cover.left)
    (_hab : a ≫ q = b ≫ q) (w : W),
    ∃ (k : K_sub) (hw : (a ≫ G.act k.1) ≫ q = b ≫ q),
      w ∈ Scheme.Hom.agreeLocus q _ _ hw
  a₀ : Y ≅ Y
  a₀_comp_hom : a₀.hom ≫ hom = hom
  act_j₀_comp_q : G.act j₀ ≫ q = q ≫ a₀.hom

attribute [instance] IntermediateQuotientCover.isFinite_hom IntermediateQuotientCover.etale_hom
  IntermediateQuotientCover.connected_Y IntermediateQuotientCover.isFinite_q
  IntermediateQuotientCover.etale_q

def IntermediateQuotientCover.galoisCovering {U : Scheme.{0}} {H : Type} [Group H]
    {G : EtaleGaloisCovering U H} [IsFinite G.cover.hom]
    {K_sub : Subgroup H} {j₀ : H}
    (I : IntermediateQuotientCover G K_sub j₀) :
    EtaleGaloisCovering I.Y K_sub where
  cover := Scheme.Etale.mk I.q
  act k := G.act k.1
  act_comp_hom k := I.act_comp_q k
  act_one := G.act_one
  act_mul k₁ k₂ := G.act_mul k₁.1 k₂.1
  surjective := I.surjective_q
  irreducibleSpace := G.irreducibleSpace
  exists_mem_agreeLocus a b hab w := I.exists_mem_agreeLocus_q a b hab w
  eq_of_comp_eq c _ _ hc := Subtype.ext (G.eq_of_comp_eq c hc)

lemma nonempty_intermediateQuotientCover
    {U : Scheme.{0}} [ConnectedSpace U] [Nonempty U]
    {H : Type} [Group H] [Fintype H]
    (G : EtaleGaloisCovering U H) [IsFinite G.cover.hom] [ConnectedSpace G.cover.left]
    (K_sub : Subgroup H) (j₀ : H)
    (hnorm : ∀ k : H, k ∈ K_sub ↔ j₀ * k * j₀⁻¹ ∈ K_sub) :
    Nonempty (IntermediateQuotientCover G K_sub j₀) := by
  let V_fe : FiniteEtaleOver U := MorphismProperty.Over.mk ⊤ G.cover.hom ⟨‹IsFinite G.cover.hom›, G.cover.prop⟩
  let u₀ : U := Classical.arbitrary U
  let Ω₀ := AlgebraicClosure (U.residueField u₀)
  let x : GeometricPoint U :=
    { residueField := Ω₀
      hom := Spec.map (CommRingCat.ofHom (algebraMap (U.residueField u₀) Ω₀)) ≫
        U.fromSpecResidueField u₀ }
  have : ∀ Y : FiniteEtaleOver U, Finite ((finiteEtaleFiberFunctor x).obj Y) :=
    finite_finiteEtaleFiber x
  have hconnV : PreGaloisCategory.IsConnected V_fe :=
    (isConnected_iff_connectedSpace_left V_fe).mpr ‹ConnectedSpace G.cover.left›
  have hV_nonempty : Nonempty ((finiteEtaleFiberFunctor x).obj V_fe) :=
    (PreGaloisCategory.not_initial_iff_fiber_nonempty
      (finiteEtaleFiberFintypeFunctor U x) V_fe).1 hconnV.notInitial
  obtain ⟨y₀⟩ := hV_nonempty
  let actFE (h : H) : V_fe ⟶ V_fe := MorphismProperty.Over.homMk (G.act h) (G.act_comp_hom h)
  let toFib : H → (finiteEtaleFiberFunctor x).obj V_fe := fun h =>
    (finiteEtaleFiberFunctor x).map (actFE h⁻¹) y₀
  have htoFib_bij : Function.Bijective toFib := by
    constructor
    · intro h₁ h₂ heq
      have h1 : y₀.1 ≫ G.act h₁⁻¹ = y₀.1 ≫ G.act h₂⁻¹ := congrArg Subtype.val heq
      have : Nonempty (Spec (.of x.residueField)) := inferInstance
      exact inv_injective (G.eq_of_comp_eq y₀.1 h1)
    · intro y
      have hcomp : y₀.1 ≫ G.cover.hom = y.1 ≫ G.cover.hom := y₀.2.trans y.2.symm
      have : Nonempty (Spec (.of x.residueField)) := inferInstance
      let w0 : Spec (.of x.residueField) := Classical.arbitrary _
      obtain ⟨h, hw, hmem⟩ := G.exists_mem_agreeLocus y₀.1 y.1 hcomp w0
      let O := Scheme.Hom.agreeLocus G.cover.hom (y₀.1 ≫ G.act h) y.1 hw
      have hOtop : O = ⊤ := by
        ext z; exact ⟨fun _ => trivial, fun _ => (Subsingleton.elim z w0) ▸ hmem⟩
      have hIso : IsIso O.ι := by rw [hOtop]; infer_instance
      have hι : O.ι ≫ (y₀.1 ≫ G.act h) = O.ι ≫ y.1 := Scheme.Hom.agreeLocus_ι_comp G.cover.hom _ _ hw
      have heq : y₀.1 ≫ G.act h = y.1 :=
        (IsIso.inv_hom_id_assoc O.ι (y₀.1 ≫ G.act h)).symm.trans
          ((congrArg (inv O.ι ≫ ·) hι).trans (IsIso.inv_hom_id_assoc O.ι y.1))
      refine ⟨h⁻¹, Subtype.ext ?_⟩
      change y₀.1 ≫ G.act (h⁻¹)⁻¹ = y.1
      rw [inv_inv]; exact heq
  let eH : H ≃ (finiteEtaleFiberFunctor x).obj V_fe := Equiv.ofBijective toFib htoFib_bij
  have heH_actFE : ∀ (g h : H),
      (finiteEtaleFiberFunctor x).map (actFE g) (eH h) = eH (h * g⁻¹) := fun g h => by
    apply Subtype.ext
    have h1 : (y₀.1 ≫ G.act h⁻¹) ≫ G.act g = y₀.1 ≫ (G.act h⁻¹ ≫ G.act g) :=
      Category.assoc (y₀.1 : x.source ⟶ G.cover.left) (G.act h⁻¹) (G.act g)
    have h2 : G.act h⁻¹ ≫ G.act g = G.act (h * g⁻¹)⁻¹ := by
      rw [← G.act_mul, mul_inv_rev, inv_inv]
    exact h1.trans (congrArg (y₀.1 ≫ ·) h2)
  have hpi_actFE : ∀ (σ : EtaleFundamentalGroup U x) (g : H) (y : (finiteEtaleFiberFunctor x).obj V_fe),
      σ • ((finiteEtaleFiberFunctor x).map (actFE g) y) =
        (finiteEtaleFiberFunctor x).map (actFE g) (σ • y) := fun σ g y =>
    ConcreteCategory.congr_hom (σ.asIso.hom.naturality (actFE g)) y
  let φ_π : EtaleFundamentalGroup U x →* H :=
    { toFun := fun σ => eH.symm (σ • y₀)
      map_one' := by
        change eH.symm ((1 : EtaleFundamentalGroup U x) • y₀) = 1
        rw [one_smul]
        exact eH.symm_apply_eq.mpr (Subtype.ext (by
          change y₀.1 = y₀.1 ≫ G.act 1⁻¹
          rw [inv_one, G.act_one]
          exact (Category.comp_id (y₀.1 : x.source ⟶ G.cover.left)).symm))
      map_mul' := fun σ₁ σ₂ => by
        apply eH.injective
        rw [Equiv.apply_symm_apply, mul_smul]
        let h₁ : H := eH.symm (σ₁ • y₀)
        let h₂ : H := eH.symm (σ₂ • y₀)
        have hy₁ : σ₁ • y₀ = eH h₁ := (eH.apply_symm_apply (σ₁ • y₀)).symm
        have hy₂ : σ₂ • y₀ = (finiteEtaleFiberFunctor x).map (actFE h₂⁻¹) y₀ :=
          (eH.apply_symm_apply (σ₂ • y₀)).symm
        calc σ₁ • (σ₂ • y₀)
            = σ₁ • ((finiteEtaleFiberFunctor x).map (actFE h₂⁻¹) y₀) := by rw [hy₂]
          _ = (finiteEtaleFiberFunctor x).map (actFE h₂⁻¹) (σ₁ • y₀) := hpi_actFE σ₁ h₂⁻¹ y₀
          _ = (finiteEtaleFiberFunctor x).map (actFE h₂⁻¹) (eH h₁) := by rw [hy₁]
          _ = eH (h₁ * h₂) := by rw [heH_actFE, inv_inv] }
  have hpi_eH : ∀ (σ : EtaleFundamentalGroup U x) (h : H),
      σ • (eH h) = eH (φ_π σ * h) := fun σ h => by
    change σ • ((finiteEtaleFiberFunctor x).map (actFE h⁻¹) y₀) = eH (φ_π σ * h)
    rw [hpi_actFE]
    have hy : σ • y₀ = eH (φ_π σ) := (eH.apply_symm_apply _).symm
    rw [hy, heH_actFE, inv_inv]
  have hφ_surj : Function.Surjective φ_π := by
    intro h
    let _ : IsGaloisCategory (finiteEtaleFiberFunctor x) :=
      Stacks.FundamentalGroup.isGaloisCategory_finiteEtaleFiberFunctor x
    obtain ⟨σ, hσ⟩ := Stacks.FundamentalGroup.exists_aut_app_eq_of_isConnected
      (finiteEtaleFiberFunctor x) V_fe y₀ (eH h)
    let σ' : EtaleFundamentalGroup U x := σ
    refine ⟨σ', eH.injective ?_⟩
    change eH (eH.symm (σ' • y₀)) = eH h
    rw [Equiv.apply_symm_apply]
    exact hσ
  let _ : MulAction (EtaleFundamentalGroup U x) (H ⧸ K_sub) :=
    MulAction.compHom (H ⧸ K_sub) φ_π
  have hstab_open : ∀ s : H ⧸ K_sub,
      IsOpen (MulAction.stabilizer (EtaleFundamentalGroup U x) s : Set (EtaleFundamentalGroup U x)) := by
    have hker_open : IsOpen (MonoidHom.ker φ_π : Set (EtaleFundamentalGroup U x)) := by
      have hst : (MonoidHom.ker φ_π : Set (EtaleFundamentalGroup U x)) =
          (MulAction.stabilizer (EtaleFundamentalGroup U x) y₀ : Set (EtaleFundamentalGroup U x)) := by
        ext σ
        simp only [SetLike.mem_coe, MonoidHom.mem_ker, MulAction.mem_stabilizer_iff]
        have he1 : eH 1 = y₀ := Subtype.ext (by
          change y₀.1 ≫ G.act 1⁻¹ = y₀.1
          rw [inv_one, G.act_one]
          exact Category.comp_id (y₀.1 : x.source ⟶ G.cover.left))
        constructor
        · intro h1
          have := hpi_eH σ 1
          rw [h1, mul_one, he1] at this
          exact this
        · intro h1
          have := hpi_eH σ 1
          rw [he1, h1, ← he1, mul_one] at this
          exact (eH.injective this).symm
      rw [hst]
      exact EtaleFundamentalGroup.isOpen_coe_of_isOpenSubgroup ⟨V_fe, y₀, rfl⟩
    intro s
    have hsub : (MonoidHom.ker φ_π : Set (EtaleFundamentalGroup U x)) ⊆
        (MulAction.stabilizer (EtaleFundamentalGroup U x) s : Set (EtaleFundamentalGroup U x)) := by
      intro σ hσ
      rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff]
      change φ_π σ • s = s
      rw [MonoidHom.mem_ker.mp hσ, one_smul]
    exact Subgroup.isOpen_of_mem_nhds _
      (Filter.mem_of_superset (hker_open.mem_nhds (MonoidHom.ker φ_π).one_mem) hsub)
  obtain ⟨Y_K, eK, heK⟩ := exists_finiteEtaleOver_fiber_equiv x (H ⧸ K_sub) hstab_open
  have hYK_conn : ConnectedSpace Y_K.left := by
    refine connectedSpace_left_of_isPretransitive x Y_K (eK.symm (QuotientGroup.mk 1)) fun y => ?_
    induction hq : eK y using QuotientGroup.induction_on with | H h => ?_
    obtain ⟨σ, hσ⟩ := hφ_surj h
    refine ⟨σ, eK.injective ?_⟩
    rw [heK, Equiv.apply_symm_apply, hq]
    change φ_π σ • (QuotientGroup.mk 1 : H ⧸ K_sub) = (h : H ⧸ K_sub)
    rw [hσ]
    exact congrArg QuotientGroup.mk (mul_one h)
  obtain ⟨q_V, hq_V⟩ := exists_hom_of_equivariant x (Y := V_fe) (Y' := Y_K)
    (fun y => eK.symm (QuotientGroup.mk (eH.symm y))) (fun σ y => by
      obtain ⟨h, rfl⟩ := eH.surjective y
      rw [hpi_eH, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      apply eK.injective
      rw [heK, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rfl)
  let rMul (g : H) (hg : ∀ k : H, k ∈ K_sub ↔ g * k * g⁻¹ ∈ K_sub) : H ⧸ K_sub → H ⧸ K_sub :=
    Quotient.lift (fun h : H => (QuotientGroup.mk (h * g⁻¹) : H ⧸ K_sub)) (fun h₁ h₂ hrel => by
      have hrel' : h₁⁻¹ * h₂ ∈ K_sub := (QuotientGroup.leftRel_apply (s := K_sub)).mp hrel
      rw [QuotientGroup.eq]
      have hconj : (h₁ * g⁻¹)⁻¹ * (h₂ * g⁻¹) = g * (h₁⁻¹ * h₂) * g⁻¹ := by group
      rw [hconj]
      exact (hg _).mp hrel')
  have hnorm_inv : ∀ k : H, k ∈ K_sub ↔ j₀⁻¹ * k * (j₀⁻¹)⁻¹ ∈ K_sub := fun k => by
    rw [inv_inv]
    constructor
    · intro hk; exact (hnorm (j₀⁻¹ * k * j₀)).mpr (by simpa [mul_assoc] using hk)
    · intro hk; simpa [mul_assoc] using (hnorm (j₀⁻¹ * k * j₀)).mp hk
  obtain ⟨a₀_hom, ha₀_hom⟩ := exists_hom_of_equivariant x (Y := Y_K) (Y' := Y_K)
    (fun y => eK.symm (rMul j₀ hnorm (eK y))) (fun σ y => by
      apply eK.injective
      rw [heK, Equiv.apply_symm_apply, heK]
      induction hq : eK y using QuotientGroup.induction_on with | H h => ?_
      rw [Equiv.apply_symm_apply]
      change QuotientGroup.mk ((φ_π σ * h) * j₀⁻¹) = QuotientGroup.mk (φ_π σ * (h * j₀⁻¹))
      rw [mul_assoc])
  obtain ⟨a₀_inv, ha₀_inv⟩ := exists_hom_of_equivariant x (Y := Y_K) (Y' := Y_K)
    (fun y => eK.symm (rMul j₀⁻¹ hnorm_inv (eK y))) (fun σ y => by
      apply eK.injective
      rw [heK, Equiv.apply_symm_apply, heK]
      induction hq : eK y using QuotientGroup.induction_on with | H h => ?_
      rw [Equiv.apply_symm_apply]
      change QuotientGroup.mk ((φ_π σ * h) * (j₀⁻¹)⁻¹) = QuotientGroup.mk (φ_π σ * (h * (j₀⁻¹)⁻¹))
      rw [mul_assoc])
  let a₀_fe : Y_K ≅ Y_K :=
    { hom := a₀_hom
      inv := a₀_inv
      hom_inv_id := finiteEtaleFiberFunctor_map_injective x fun y => by
        rw [(finiteEtaleFiberFunctor x).map_comp, types_comp_apply,
          (finiteEtaleFiberFunctor x).map_id, types_id_apply, ha₀_hom, ha₀_inv,
          Equiv.apply_symm_apply]
        apply eK.injective
        rw [Equiv.apply_symm_apply]
        induction hq : eK y using QuotientGroup.induction_on with | H h => ?_
        change QuotientGroup.mk ((h * j₀⁻¹) * (j₀⁻¹)⁻¹) = QuotientGroup.mk h
        rw [inv_inv, inv_mul_cancel_right]
      inv_hom_id := finiteEtaleFiberFunctor_map_injective x fun y => by
        rw [(finiteEtaleFiberFunctor x).map_comp, types_comp_apply,
          (finiteEtaleFiberFunctor x).map_id, types_id_apply, ha₀_inv, ha₀_hom,
          Equiv.apply_symm_apply]
        apply eK.injective
        rw [Equiv.apply_symm_apply]
        induction hq : eK y using QuotientGroup.induction_on with | H h => ?_
        change QuotientGroup.mk ((h * (j₀⁻¹)⁻¹) * j₀⁻¹) = QuotientGroup.mk h
        rw [inv_inv, mul_inv_cancel_right] }
  let q_hom : G.cover.left ⟶ Y_K.left := q_V.left
  have hq_comp : q_hom ≫ Y_K.hom = G.cover.hom := MorphismProperty.Over.w q_V
  let a₀ : Y_K.left ≅ Y_K.left :=
    { hom := a₀_fe.hom.left
      inv := a₀_fe.inv.left
      hom_inv_id := congrArg (fun m : Y_K ⟶ Y_K => m.left) a₀_fe.hom_inv_id
      inv_hom_id := congrArg (fun m : Y_K ⟶ Y_K => m.left) a₀_fe.inv_hom_id }
  have ha₀_comp : a₀.hom ≫ Y_K.hom = Y_K.hom := MorphismProperty.Over.w a₀_fe.hom
  have hq_K : ∀ k : K_sub, G.act k.1 ≫ q_hom = q_hom := fun k => by
    have hfe : actFE k.1 ≫ q_V = q_V := finiteEtaleFiberFunctor_map_injective x fun y => by
      obtain ⟨h, rfl⟩ := eH.surjective y
      rw [(finiteEtaleFiberFunctor x).map_comp, types_comp_apply, heH_actFE, hq_V, hq_V,
        Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      congr 1
      rw [QuotientGroup.eq]
      have : (h * k.1⁻¹)⁻¹ * h = k.1 := by group
      rw [this]
      exact k.2
    exact congrArg (fun m : V_fe ⟶ Y_K => m.left) hfe
  have hq_j0 : G.act j₀ ≫ q_hom = q_hom ≫ a₀.hom := by
    have hfe : actFE j₀ ≫ q_V = q_V ≫ a₀_fe.hom := finiteEtaleFiberFunctor_map_injective x fun y => by
      obtain ⟨h, rfl⟩ := eH.surjective y
      rw [(finiteEtaleFiberFunctor x).map_comp, (finiteEtaleFiberFunctor x).map_comp,
        types_comp_apply, types_comp_apply, heH_actFE, hq_V, hq_V, ha₀_hom,
        Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
      rfl
    exact congrArg (fun m : V_fe ⟶ Y_K => m.left) hfe
  have hY_fin : IsFinite Y_K.hom := Y_K.prop.1
  have hY_et : Etale Y_K.hom := Y_K.prop.2
  have hq_et : Etale q_hom := by
    have : Etale (q_hom ≫ Y_K.hom) := hq_comp ▸ G.cover.prop
    exact Etale.of_comp q_hom Y_K.hom
  have hq_fin : IsFinite q_hom := by
    have : IsFinite (q_hom ≫ Y_K.hom) := hq_comp ▸ ‹IsFinite G.cover.hom›
    exact IsFinite.of_comp q_hom Y_K.hom
  have hq_surj : Function.Surjective q_hom.base :=
    @surjective_of_isFinite_etale_of_connected G.cover.left Y_K.left hYK_conn
      ConnectedSpace.toNonempty q_hom hq_fin hq_et
  refine ⟨{
    Y := Y_K.left
    hom := Y_K.hom
    isFinite_hom := hY_fin
    etale_hom := hY_et
    connected_Y := hYK_conn
    q := q_hom
    isFinite_q := hq_fin
    etale_q := hq_et
    q_comp_hom := hq_comp
    act_comp_q := hq_K
    surjective_q := hq_surj
    exists_mem_agreeLocus_q := fun {W} a b hab w => by
      have hab_U : a ≫ G.cover.hom = b ≫ G.cover.hom := by
        rw [← hq_comp, ← Category.assoc, ← Category.assoc, hab]
      obtain ⟨h, hw_U, hmem_U⟩ := G.exists_mem_agreeLocus a b hab_U w
      let O_U := Scheme.Hom.agreeLocus G.cover.hom (a ≫ G.act h) b hw_U
      have hO_eq : O_U.ι ≫ (a ≫ G.act h) = O_U.ι ≫ b :=
        Scheme.Hom.agreeLocus_ι_comp G.cover.hom _ _ hw_U
      have hw_Y : (G.act h ≫ q_hom) ≫ Y_K.hom = q_hom ≫ Y_K.hom := by
        rw [Category.assoc, hq_comp, G.act_comp_hom]
      let O_V := Scheme.Hom.agreeLocus Y_K.hom (G.act h ≫ q_hom) q_hom hw_Y
      have hV_agree : (O_U.ι ≫ a).base ⟨w, hmem_U⟩ ∈ O_V := by
        refine Scheme.Hom.mem_agreeLocus_of_comp_eq Y_K.hom _ _ hw_Y (O_U.ι ≫ a) ?_ ⟨w, hmem_U⟩
        have h1 : (O_U.ι ≫ a) ≫ (G.act h ≫ q_hom) = (O_U.ι ≫ (a ≫ G.act h)) ≫ q_hom := by
          simp only [Category.assoc]
        have h2 : (O_U.ι ≫ b) ≫ q_hom = (O_U.ι ≫ a) ≫ q_hom := by
          rw [Category.assoc, Category.assoc, hab]
        exact h1.trans ((congrArg (· ≫ q_hom) hO_eq).trans h2)
      have hcl_agree : IsClosed (O_V : Set G.cover.left) :=
        isClosed_agreeLocus_of_isSeparated Y_K.hom (G.act h ≫ q_hom) q_hom hw_Y
      have htop_agree : O_V = ⊤ := by
        have huniv := IsClopen.eq_univ ⟨hcl_agree, O_V.isOpen⟩ ⟨_, hV_agree⟩
        ext v; exact ⟨fun _ => trivial, fun _ => huniv ▸ Set.mem_univ v⟩
      have hIsoV : IsIso O_V.ι := by rw [htop_agree]; infer_instance
      have hιV : O_V.ι ≫ (G.act h ≫ q_hom) = O_V.ι ≫ q_hom :=
        Scheme.Hom.agreeLocus_ι_comp Y_K.hom _ _ hw_Y
      have hact_q : G.act h ≫ q_hom = q_hom :=
        (IsIso.inv_hom_id_assoc O_V.ι (G.act h ≫ q_hom)).symm.trans
          ((congrArg (inv O_V.ι ≫ ·) hιV).trans (IsIso.inv_hom_id_assoc O_V.ι q_hom))
      have hk_mem : h ∈ K_sub := by
        have hfe : actFE h ≫ q_V = q_V := by ext : 1; exact hact_q
        have hfib := ConcreteCategory.congr_hom (congrArg (finiteEtaleFiberFunctor x).map hfe) (eH 1)
        rw [(finiteEtaleFiberFunctor x).map_comp, types_comp_apply, heH_actFE, hq_V, hq_V,
          Equiv.symm_apply_apply, Equiv.symm_apply_apply, one_mul] at hfib
        have hqeq := eK.symm.injective hfib
        rw [QuotientGroup.eq, inv_inv, mul_one] at hqeq
        exact hqeq
      refine ⟨⟨h, hk_mem⟩, by rw [Category.assoc, hq_K ⟨h, hk_mem⟩, hab], ?_⟩
      exact Scheme.Hom.mem_agreeLocus_of_comp_eq q_hom _ _ _ O_U.ι hO_eq ⟨w, hmem_U⟩
    a₀ := a₀
    a₀_comp_hom := ha₀_comp
    act_j₀_comp_q := hq_j0 }⟩

/-- Left-coset `ZMod 3`-representation of `H` on `ULift (H ⧸ K_sub → ZMod 3)`. -/
def cosetMod3Rep {H : Type} [Group H] (K_sub : Subgroup H) :
    Representation (ZMod 3) H (ULift.{1} (H ⧸ K_sub → ZMod 3)) where
  toFun h :=
    { toFun := fun f => ULift.up fun q => f.down (h⁻¹ • q)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    ext f q
    change f.down ((1 : H)⁻¹ • q) = f.down q
    rw [inv_one, one_smul]
  map_mul' h₁ h₂ := by
    ext f q
    change f.down ((h₁ * h₂)⁻¹ • q) = f.down (h₂⁻¹ • (h₁⁻¹ • q))
    rw [mul_inv_rev, mul_smul]

/-- Right-shift `H`-equivariant endomorphism `f(g K_sub) ↦ f((g * j₀⁻¹) K_sub)`. -/
def cosetRightShift {H : Type} [Group H] (K_sub : Subgroup H) (j₀ : H)
    (hnorm : ∀ k : H, k ∈ K_sub ↔ j₀ * k * j₀⁻¹ ∈ K_sub) :
    ULift.{1} (H ⧸ K_sub → ZMod 3) →ₗ[ZMod 3] ULift.{1} (H ⧸ K_sub → ZMod 3) where
  toFun f := ULift.up (Quotient.lift (fun g : H => f.down (QuotientGroup.mk (g * j₀⁻¹)))
    (fun g₁ g₂ hrel => by
      apply congrArg f.down
      have hrel' : g₁⁻¹ * g₂ ∈ K_sub := (QuotientGroup.leftRel_apply (s := K_sub)).mp hrel
      rw [QuotientGroup.eq]
      have hconj : (g₁ * j₀⁻¹)⁻¹ * (g₂ * j₀⁻¹) = j₀ * (g₁⁻¹ * g₂) * j₀⁻¹ := by group
      rw [hconj]
      exact (hnorm _).mp hrel'))
  map_add' _ _ := by
    apply ULift.ext; funext q
    induction q using QuotientGroup.induction_on with | H g => rfl
  map_smul' _ _ := by
    apply ULift.ext; funext q
    induction q using QuotientGroup.induction_on with | H g => rfl

lemma cosetRightShift_equivariant {H : Type} [Group H] (K_sub : Subgroup H) (j₀ : H)
    (hnorm : ∀ k : H, k ∈ K_sub ↔ j₀ * k * j₀⁻¹ ∈ K_sub) (h : H) :
    ∀ x, cosetRightShift K_sub j₀ hnorm (cosetMod3Rep K_sub h x) =
      cosetMod3Rep K_sub h (cosetRightShift K_sub j₀ hnorm x) := by
  intro f; apply ULift.ext; funext q
  induction q using QuotientGroup.induction_on with | H g =>
  change f.down (QuotientGroup.mk (h⁻¹ * (g * j₀⁻¹))) =
    f.down (QuotientGroup.mk ((h⁻¹ * g) * j₀⁻¹))
  rw [mul_assoc]

/-- Sectionwise sheaf isomorphism `(I.hom)_* 𝓛_{I.Y}(ZMod 3) ≅ D(H ⧸ K_sub → ZMod 3)`
intertwining `locallyConstantPushforwardMap I.a₀` with `cosetRightShift`. -/
lemma intermediateCoverPushforwardIsoDescentSheaf
    {U : Scheme.{0}} {H : Type} [Group H] [Fintype H]
    (G : EtaleGaloisCovering U H) [IsFinite G.cover.hom]
    (K_sub : Subgroup H) (j₀ : H)
    (hnorm : ∀ k : H, k ∈ K_sub ↔ j₀ * k * j₀⁻¹ ∈ K_sub)
    (I : IntermediateQuotientCover G K_sub j₀) :
    ∃ e : (etaleModuleDirectImage.{0, 0} (ZMod 3) I.hom).obj
        (smallEtaleLocallyConstantMapsModuleSheaf.{0, 0} (ZMod 3) I.Y (ULift.{1} (ZMod 3))) ≅
        descentSheafMod3 G (ULift.{1} (H ⧸ K_sub → ZMod 3)) (cosetMod3Rep K_sub),
      locallyConstantPushforwardMap (ZMod 3) (ULift.{1} (ZMod 3)) I.hom I.hom I.a₀.hom
          I.a₀_comp_hom ≫ e.hom =
        e.hom ≫ G.descentSheafMap (ρ₁ := cosetMod3Rep K_sub) (ρ₂ := cosetMod3Rep K_sub)
          (cosetRightShift K_sub j₀ hnorm)
          (cosetRightShift_equivariant K_sub j₀ hnorm) := by
  let p_q (W : U.Etale) : G.fiberProd W ⟶ pullback W.hom I.hom :=
    pullback.map W.hom G.cover.hom W.hom I.hom (𝟙 W.left) I.q (𝟙 U)
      (by simp) (by simp [I.q_comp_hom])
  have hpq_actK : ∀ (W : U.Etale) (k : K_sub), G.pullbackAct W k.1 ≫ p_q W = p_q W := fun W k => by
    apply pullback.hom_ext
    · simp [p_q]
    · simp [p_q, I.act_comp_q k]
  have hpq_a0 : ∀ (W : U.Etale),
      G.pullbackAct W j₀ ≫ p_q W =
        p_q W ≫ pullback.map W.hom I.hom W.hom I.hom (𝟙 W.left) I.a₀.hom (𝟙 U)
          (by simp) (by simp [I.a₀_comp_hom]) := fun W => by
    apply pullback.hom_ext
    · simp [p_q]
    · simp [p_q, I.act_j₀_comp_q]
  have hpq_nat : ∀ {W W' : U.Etale} (g : W' ⟶ W),
      G.pullbackMap g ≫ p_q W =
        p_q W' ≫ pullback.map W'.hom I.hom W.hom I.hom g.left (𝟙 I.Y) (𝟙 U)
          ((Category.comp_id W'.hom).trans (MorphismProperty.Over.w g).symm) (by simp) := fun g => by
    apply pullback.hom_ext <;> simp [p_q]
  have hpq_isPullback : ∀ (W : U.Etale),
      IsPullback (pullback.snd W.hom G.cover.hom) (p_q W) I.q (pullback.snd W.hom I.hom) := by
    intro W
    have h1 := IsPullback.of_hasPullback W.hom G.cover.hom
    have h2 := IsPullback.of_hasPullback W.hom I.hom
    have hcomp : p_q W ≫ pullback.fst W.hom I.hom = pullback.fst W.hom G.cover.hom := by simp [p_q]
    exact (IsPullback.of_right (by simpa [hcomp, I.q_comp_hom] using h1) (by simp [p_q]) h2).flip
  have hpq_et : ∀ (W : U.Etale), Etale (p_q W) := fun W =>
    MorphismProperty.of_isPullback (P := @Etale) (hpq_isPullback W) I.etale_q
  have hpq_surj : ∀ (W : U.Etale), Function.Surjective (p_q W).base := fun W =>
    have : Surjective I.q := ⟨I.surjective_q⟩
    (MorphismProperty.of_isPullback (P := @Surjective) (hpq_isPullback W) inferInstance).1
  have hpq_fiber : ∀ (W : U.Etale) (z₁ z₂ : G.fiberProd W),
      (p_q W).base z₁ = (p_q W).base z₂ → ∃ k : K_sub, (G.pullbackAct W k.1).base z₁ = z₂ := by
    intro W z₁ z₂ hz
    let ZV : Scheme.{0} := G.fiberProd W
    let ZY : Scheme.{0} := pullback W.hom I.hom
    let y : ZY := (p_q W).base z₁
    let κy := ZY.residueField y
    let κ₁ := ZV.residueField z₁
    let κ₂ := ZV.residueField z₂
    let f₁ : κy →+* κ₁ := ((p_q W).residueFieldMap z₁).hom
    let f₂ : κy →+* κ₂ :=
      ((ZY.residueFieldCongr hz).hom ≫ (p_q W).residueFieldMap z₂).hom
    let _ : Algebra κy κ₁ := f₁.toAlgebra
    let _ : Algebra κy κ₂ := f₂.toAlgebra
    have : Nontrivial (TensorProduct κy κ₁ κ₂) := inferInstance
    obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal (TensorProduct κy κ₁ κ₂)
    let Ω := (TensorProduct κy κ₁ κ₂) ⧸ 𝔪
    let _ : Field Ω := Ideal.Quotient.field 𝔪
    let ι₁ : κ₁ →+* Ω := (Ideal.Quotient.mk 𝔪).comp Algebra.TensorProduct.includeLeftRingHom
    let ι₂ : κ₂ →+* Ω := (Ideal.Quotient.mk 𝔪).comp Algebra.TensorProduct.includeRight.toRingHom
    have hι_eq : ι₁.comp f₁ = ι₂.comp f₂ := by
      ext r
      change Ideal.Quotient.mk 𝔪 (algebraMap κy κ₁ r ⊗ₜ[κy] (1 : κ₂)) =
        Ideal.Quotient.mk 𝔪 ((1 : κ₁) ⊗ₜ[κy] algebraMap κy κ₂ r)
      rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, Algebra.algebraMap_eq_smul_one]
    let m₁ : Spec (.of Ω) ⟶ ZV := Spec.map (CommRingCat.ofHom ι₁) ≫ ZV.fromSpecResidueField z₁
    let m₂ : Spec (.of Ω) ⟶ ZV := Spec.map (CommRingCat.ofHom ι₂) ≫ ZV.fromSpecResidueField z₂
    let w0 : Spec (.of Ω) := Classical.arbitrary _
    have hm1_base : m₁.base w0 = z₁ := by
      rw [Scheme.Hom.comp_apply]
      exact ZV.fromSpecResidueField_apply z₁ _
    have hm2_base : m₂.base w0 = z₂ := by
      rw [Scheme.Hom.comp_apply]
      exact ZV.fromSpecResidueField_apply z₂ _
    have hm_pq : m₁ ≫ p_q W = m₂ ≫ p_q W := by
      dsimp only [m₁, m₂]
      rw [Category.assoc, Category.assoc,
        ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField (p_q W) z₁,
        ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField (p_q W) z₂,
        ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
      have hcong : ZY.fromSpecResidueField ((p_q W).base z₂) =
          Spec.map (ZY.residueFieldCongr hz).hom ≫ ZY.fromSpecResidueField y :=
        (ZY.residueFieldCongr_fromSpecResidueField hz).symm
      rw [hcong, ← Spec.map_comp_assoc]
      congr 2
      exact CommRingCat.hom_ext hι_eq
    have hm_fst : m₁ ≫ pullback.fst W.hom G.cover.hom = m₂ ≫ pullback.fst W.hom G.cover.hom := by
      have hf : p_q W ≫ pullback.fst W.hom I.hom = pullback.fst W.hom G.cover.hom := by simp [p_q]
      rw [← hf, ← Category.assoc, ← Category.assoc, hm_pq]
    have hm_snd_q : (m₁ ≫ pullback.snd W.hom G.cover.hom) ≫ I.q =
        (m₂ ≫ pullback.snd W.hom G.cover.hom) ≫ I.q := by
      have hs : p_q W ≫ pullback.snd W.hom I.hom = pullback.snd W.hom G.cover.hom ≫ I.q := by simp [p_q]
      calc (m₁ ≫ pullback.snd W.hom G.cover.hom) ≫ I.q
          = m₁ ≫ (pullback.snd W.hom G.cover.hom ≫ I.q) := Category.assoc _ _ _
        _ = m₁ ≫ (p_q W ≫ pullback.snd W.hom I.hom) := by rw [← hs]
        _ = (m₁ ≫ p_q W) ≫ pullback.snd W.hom I.hom := (Category.assoc _ _ _).symm
        _ = (m₂ ≫ p_q W) ≫ pullback.snd W.hom I.hom := by rw [hm_pq]
        _ = m₂ ≫ (p_q W ≫ pullback.snd W.hom I.hom) := Category.assoc _ _ _
        _ = m₂ ≫ (pullback.snd W.hom G.cover.hom ≫ I.q) := by rw [hs]
        _ = (m₂ ≫ pullback.snd W.hom G.cover.hom) ≫ I.q := (Category.assoc _ _ _).symm
    obtain ⟨k, hw, hmem⟩ := I.exists_mem_agreeLocus_q
      (m₁ ≫ pullback.snd W.hom G.cover.hom) (m₂ ≫ pullback.snd W.hom G.cover.hom) hm_snd_q w0
    let O := Scheme.Hom.agreeLocus I.q ((m₁ ≫ pullback.snd W.hom G.cover.hom) ≫ G.act k.1)
      (m₂ ≫ pullback.snd W.hom G.cover.hom) hw
    have hOtop : O = ⊤ := by
      ext z; exact ⟨fun _ => trivial, fun _ => (Subsingleton.elim z w0) ▸ hmem⟩
    have hIsoO : IsIso O.ι := by rw [hOtop]; infer_instance
    have hιO : O.ι ≫ ((m₁ ≫ pullback.snd W.hom G.cover.hom) ≫ G.act k.1) =
        O.ι ≫ (m₂ ≫ pullback.snd W.hom G.cover.hom) :=
      Scheme.Hom.agreeLocus_ι_comp I.q _ _ hw
    have hm_snd : (m₁ ≫ pullback.snd W.hom G.cover.hom) ≫ G.act k.1 =
        m₂ ≫ pullback.snd W.hom G.cover.hom :=
      (IsIso.inv_hom_id_assoc O.ι _).symm.trans
        ((congrArg (inv O.ι ≫ ·) hιO).trans (IsIso.inv_hom_id_assoc O.ι _))
    have hm_act : m₁ ≫ G.pullbackAct W k.1 = m₂ := by
      apply pullback.hom_ext
      · rw [Category.assoc, G.pullbackAct_fst, hm_fst]
      · rw [Category.assoc, G.pullbackAct_snd, ← Category.assoc, hm_snd]
    refine ⟨k, ?_⟩
    calc (G.pullbackAct W k.1).base z₁
        = (G.pullbackAct W k.1).base (m₁.base w0) := by rw [hm1_base]
      _ = (m₁ ≫ G.pullbackAct W k.1).base w0 := (Scheme.Hom.comp_apply _ _ _).symm
      _ = m₂.base w0 := by rw [hm_act]
      _ = z₂ := hm2_base
  let Φ (W : U.Etale) :
      LocallyConstant (pullback W.hom I.hom : Scheme.{0}) (ULift.{1} (ZMod 3)) →ₗ[ZMod 3]
        G.equivariantMaps (ZMod 3) (ULift.{1} (H ⧸ K_sub → ZMod 3)) (cosetMod3Rep K_sub) W :=
    { toFun := fun t =>
        have hwd : ∀ (z : (G.fiberProd W : Scheme.{0})) (g₁ g₂ : H),
            QuotientGroup.leftRel K_sub g₁ g₂ →
            (t ((p_q W).base ((G.pullbackAct W g₁⁻¹).base z))).down =
              (t ((p_q W).base ((G.pullbackAct W g₂⁻¹).base z))).down := fun z g₁ g₂ hrel => by
          have hrel' : g₁⁻¹ * g₂ ∈ K_sub := (QuotientGroup.leftRel_apply (s := K_sub)).mp hrel
          let k : K_sub := ⟨g₁⁻¹ * g₂, hrel'⟩
          have hg₂ : g₂⁻¹ = k.1⁻¹ * g₁⁻¹ := by simp only [k]; group
          have hpt : (p_q W).base ((G.pullbackAct W g₁⁻¹).base z) =
              (p_q W).base ((G.pullbackAct W g₂⁻¹).base z) := by
            rw [hg₂, G.pullbackAct_mul, Scheme.Hom.comp_apply]
            change (p_q W).base ((G.pullbackAct W g₁⁻¹).base z) =
              (G.pullbackAct W (k⁻¹ : K_sub).1 ≫ p_q W).base ((G.pullbackAct W g₁⁻¹).base z)
            rw [hpq_actK W k⁻¹]
          exact congrArg (fun y => (t y).down) hpt
        ⟨{ toFun := fun z => ULift.up (Quotient.lift
              (fun g : H => (t ((p_q W).base ((G.pullbackAct W g⁻¹).base z))).down)
              (hwd z))
           isLocallyConstant := by
             rw [IsLocallyConstant.iff_isOpen_fiber]
             intro φ
             have heq_set : (fun z => ULift.up (Quotient.lift
                 (fun g : H => (t ((p_q W).base ((G.pullbackAct W g⁻¹).base z))).down) (hwd z))) ⁻¹' {φ} =
                 ⋂ (g : H), (fun z => (t ((p_q W).base ((G.pullbackAct W g⁻¹).base z))).down) ⁻¹'
                   {φ.down (QuotientGroup.mk g)} := by
               ext z
               simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter]
               constructor
               · intro h g
                 exact congrArg (fun u : ULift (H ⧸ K_sub → ZMod 3) => u.down (QuotientGroup.mk g)) h
               · intro h
                 apply ULift.ext; funext q
                 induction q using QuotientGroup.induction_on with | H g =>
                 exact h g
             rw [heq_set]
             refine isOpen_iInter_of_finite fun g => ?_
             have hlc : IsLocallyConstant (fun z => (t ((p_q W).base ((G.pullbackAct W g⁻¹).base z))).down) :=
               ((t.isLocallyConstant.comp_continuous (p_q W).base.hom.continuous).comp_continuous
                 (G.pullbackAct W g⁻¹).base.hom.continuous).comp ULift.down
             exact (IsLocallyConstant.iff_isOpen_fiber.mp hlc) _ },
         fun h z => by
           apply ULift.ext; funext q
           induction q using QuotientGroup.induction_on with | H g =>
           change (t ((p_q W).base ((G.pullbackAct W g⁻¹).base ((G.pullbackAct W h).base z)))).down =
             (t ((p_q W).base ((G.pullbackAct W (h⁻¹ * g)⁻¹).base z))).down
           rw [← Scheme.Hom.comp_apply (G.pullbackAct W h) (G.pullbackAct W g⁻¹),
             ← G.pullbackAct_mul, mul_inv_rev, inv_inv]⟩
      map_add' := fun t₁ t₂ => by
        apply Subtype.ext; refine LocallyConstant.ext fun z => ?_
        apply ULift.ext; funext q
        induction q using QuotientGroup.induction_on with | H g => rfl
      map_smul' := fun c t => by
        apply Subtype.ext; refine LocallyConstant.ext fun z => ?_
        apply ULift.ext; funext q
        induction q using QuotientGroup.induction_on with | H g => rfl }
  have hΦ_bij : ∀ W : U.Etale, Function.Bijective (Φ W) := by
    intro W
    constructor
    · intro t₁ t₂ heq
      refine LocallyConstant.ext fun y => ?_
      obtain ⟨z, rfl⟩ := hpq_surj W y
      have h1 := congrArg (fun f => (f.1 z).down (QuotientGroup.mk 1)) heq
      change (t₁ ((p_q W).base ((G.pullbackAct W 1⁻¹).base z))).down =
        (t₂ ((p_q W).base ((G.pullbackAct W 1⁻¹).base z))).down at h1
      rw [inv_one, G.pullbackAct_one] at h1
      exact ULift.ext h1
    · intro f
      let f₁ : LocallyConstant (G.fiberProd W) (ULift.{1} (ZMod 3)) :=
        f.1.map (fun u => ULift.up (u.down (QuotientGroup.mk 1)))
      have hf1_fib : ∀ z₁ z₂, (p_q W).base z₁ = (p_q W).base z₂ → f₁ z₁ = f₁ z₂ := by
        intro z₁ z₂ hz
        obtain ⟨k, rfl⟩ := hpq_fiber W z₁ z₂ hz
        apply ULift.ext
        change (f.1 z₁).down (QuotientGroup.mk 1) =
          (f.1 ((G.pullbackAct W k.1).base z₁)).down (QuotientGroup.mk 1)
        rw [f.2 k.1 z₁]
        change (f.1 z₁).down (QuotientGroup.mk 1) =
          (f.1 z₁).down (k.1⁻¹ • QuotientGroup.mk 1)
        apply congrArg (f.1 z₁).down
        change QuotientGroup.mk 1 = QuotientGroup.mk (k.1⁻¹ * 1)
        rw [mul_one, QuotientGroup.eq, inv_one, one_mul]
        exact K_sub.inv_mem k.2
      have hopen_pq : IsOpenMap (p_q W).base :=
        AlgebraicGeometry.isOpenMap_of_etale (p_q W) (hpq_et W)
      have hquot : Topology.IsQuotientMap (p_q W).base :=
        hopen_pq.isQuotientMap (p_q W).base.hom.continuous (hpq_surj W)
      let ZY : Scheme.{0} := pullback W.hom I.hom
      let t_fun : ZY → ULift.{1} (ZMod 3) :=
        fun y => f₁ (Classical.choose (hpq_surj W y))
      have ht_comp : ∀ z, t_fun ((p_q W).base z) = f₁ z := fun z =>
        hf1_fib _ z (Classical.choose_spec (hpq_surj W ((p_q W).base z)))
      have ht_lc : IsLocallyConstant t_fun := by
        rw [IsLocallyConstant.iff_isOpen_fiber]
        intro v
        rw [← hquot.isOpen_preimage]
        have hpre : (p_q W).base ⁻¹' (t_fun ⁻¹' {v}) = f₁ ⁻¹' {v} := by
          ext z; simp [ht_comp z]
        rw [hpre]
        exact (IsLocallyConstant.iff_isOpen_fiber.mp f₁.isLocallyConstant) v
      refine ⟨⟨t_fun, ht_lc⟩, Subtype.ext (LocallyConstant.ext fun z => ?_)⟩
      apply ULift.ext; funext q
      induction q using QuotientGroup.induction_on with | H g =>
      change (t_fun ((p_q W).base ((G.pullbackAct W g⁻¹).base z))).down =
        (f.1 z).down (QuotientGroup.mk g)
      rw [ht_comp]
      change (f.1 ((G.pullbackAct W g⁻¹).base z)).down (QuotientGroup.mk 1) =
        (f.1 z).down (QuotientGroup.mk g)
      rw [f.2 g⁻¹ z]
      change (f.1 z).down ((g⁻¹)⁻¹ • QuotientGroup.mk 1) = (f.1 z).down (QuotientGroup.mk g)
      rw [inv_inv]
      apply congrArg (f.1 z).down
      exact congrArg QuotientGroup.mk (mul_one g)
  let e : (etaleModuleDirectImage.{0, 0} (ZMod 3) I.hom).obj
      (smallEtaleLocallyConstantMapsModuleSheaf.{0, 0} (ZMod 3) I.Y (ULift.{1} (ZMod 3))) ≅
      descentSheafMod3 G (ULift.{1} (H ⧸ K_sub → ZMod 3)) (cosetMod3Rep K_sub) :=
    (fullyFaithfulSheafToPresheaf _ _).preimageIso
      (NatIso.ofComponents
        (fun W => (LinearEquiv.ofBijective (Φ W.unop) (hΦ_bij W.unop)).toModuleIso)
        (fun {W W'} g => by
          ext t
          let t' : LocallyConstant (pullback W.unop.hom I.hom : Scheme.{0}) (ULift.{1} (ZMod 3)) := t
          apply Subtype.ext; refine LocallyConstant.ext fun z => ?_
          apply ULift.ext; funext q
          induction q using QuotientGroup.induction_on with | H h =>
          have hmor : G.pullbackAct W'.unop h⁻¹ ≫ p_q W'.unop ≫
                pullback.map W'.unop.hom I.hom W.unop.hom I.hom g.unop.left (𝟙 I.Y) (𝟙 U)
                  ((Category.comp_id W'.unop.hom).trans (MorphismProperty.Over.w g.unop).symm) (by simp) =
              G.pullbackMap g.unop ≫ G.pullbackAct W.unop h⁻¹ ≫ p_q W.unop := by
            rw [← hpq_nat g.unop, ← Category.assoc, ← G.pullbackMap_pullbackAct, Category.assoc]
          exact congrArg (fun m => (t' (m.base z)).down) hmor))
  refine ⟨e, ?_⟩
  apply Sheaf.hom_ext
  ext W t
  let t' : LocallyConstant (pullback W.unop.hom I.hom : Scheme.{0}) (ULift.{1} (ZMod 3)) := t
  apply Subtype.ext; refine LocallyConstant.ext fun z => ?_
  apply ULift.ext; funext q
  induction q using QuotientGroup.induction_on with | H g =>
  have hmor : G.pullbackAct W.unop g⁻¹ ≫ p_q W.unop ≫
        pullback.map W.unop.hom I.hom W.unop.hom I.hom (𝟙 W.unop.left) I.a₀.hom (𝟙 U)
          (by simp) (by simp [I.a₀_comp_hom]) =
      G.pullbackAct W.unop (g * j₀⁻¹)⁻¹ ≫ p_q W.unop := by
    rw [← hpq_a0 W.unop, ← Category.assoc, ← G.pullbackAct_mul, mul_inv_rev, inv_inv]
  exact congrArg (fun m => (t' (m.base z)).down) hmor

/-! #### §1.5C. Compactification Map `q_C : C.Vb ⟶ C_K.Vb` and Characteristic-0 Comparison -/

lemma mem_range_coverCompactification_j_iff
    {K : Type} [Field K] {X U V : Scheme.{0}}
    {pX : X ⟶ Spec (.of K)} {jU : U ⟶ X} [IsOpenImmersion jU]
    {f : V ⟶ U} (C : CoverCompactification K pX jU f) (y : C.Vb) :
    y ∈ Set.range C.j.base ↔ C.fb.base y ∈ Set.range jU.base := by
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨f.base v, ?_⟩
    rw [← Scheme.Hom.comp_apply f jU, ← C.w, Scheme.Hom.comp_apply]
  · rintro ⟨u, hu⟩
    obtain ⟨z, hz1, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := C.fb) (g := jU) y u hu.symm
    let e := C.isPullback.isoPullback
    refine ⟨e.inv.base z, ?_⟩
    have h1 : e.inv ≫ C.j = pullback.fst C.fb jU := by
      rw [Iso.inv_comp_eq]; exact (C.isPullback.isoPullback_hom_fst).symm
    rw [← Scheme.Hom.comp_apply, h1]
    exact hz1

lemma exists_intermediate_compactification_map
    {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    {X U V Y : Scheme.{0}} (gX : X ⟶ Spec (.of K))
    [IsCurve K gX] [Smooth gX] [IsProper gX]
    (jU : U ⟶ X) [IsOpenImmersion jU] [Nonempty U]
    {fU : U ⟶ Spec (.of K)} (hfU : jU ≫ gX = fU)
    (f : V ⟶ U) [IsFinite f] [Etale f] [ConnectedSpace V]
    (fY : Y ⟶ U) [IsFinite fY] [Etale fY] [ConnectedSpace Y]
    (q : V ⟶ Y) [IsFinite q] [Etale q] (hq_comp : q ≫ fY = f) (hq_surj : Function.Surjective q.base)
    (C : CoverCompactification K gX jU f)
    (C_K : CoverCompactification K gX jU fY)
    {H : Type} [Group H]
    (act : CurveAutAction C.q H)
    (K_sub : Subgroup H) (j₀ : H)
    (a₀ : Y ≅ Y) (ha₀ : a₀.hom ≫ fY = fY)
    (hact_q_K : ∀ k : K_sub, ∃ actV : V ⟶ V, C.j ≫ (act.iso k.1).hom = actV ≫ C.j ∧ actV ≫ q = q)
    (hact_q_j0 : ∃ actV : V ⟶ V, C.j ≫ (act.iso j₀).hom = actV ≫ C.j ∧ actV ≫ q = q ≫ a₀.hom) :
    let Ψ₀ := C_K.extendIso fU hfU a₀ ha₀
    ∃ (q_C : C.Vb ⟶ C_K.Vb) (_ : IsFinite q_C) (_ : IsDominant q_C)
      (_ : IsPullback C.j q q_C C_K.j),
      C.j ≫ q_C = q ≫ C_K.j ∧
      q_C ≫ C_K.fb = C.fb ∧
      q_C ≫ C_K.q = C.q ∧
      (∀ k : K_sub, (act.iso k.1).hom ≫ q_C = q_C) ∧
      (act.iso j₀).hom ≫ q_C = q_C ≫ Ψ₀.hom := by
  intro Ψ₀
  have : Nonempty V := ConnectedSpace.toNonempty
  have : Nonempty Y := ConnectedSpace.toNonempty
  have : IsIntegral C.Vb := IsCurve.toIsVariety.toIsIntegral (k := K) (f := C.q)
  have : IsIntegral C_K.Vb := IsCurve.toIsVariety.toIsIntegral (k := K) (f := C_K.q)
  have hdense : Dense ((C.j.opensRange : C.Vb.Opens) : Set C.Vb) :=
    C.j.opensRange.isOpen.dense ⟨_, Classical.arbitrary V, rfl⟩
  have hfin' : (((C.j.opensRange : C.Vb.Opens) : Set C.Vb)ᶜ).Finite := by
    simpa [Scheme.Hom.coe_opensRange] using C.finite_compl
  have hstalk : ∀ z : C.Vb, z ∉ ((C.j.opensRange : C.Vb.Opens) : Set C.Vb) →
      ∃ _ : IsDomain (C.Vb.presheaf.stalk z), ValuationRing (C.Vb.presheaf.stalk z) := by
    intro z hz
    have := IsCurve.isDiscreteValuationRing_stalk_of_isClosed K C.q
      (C.isClosed_compl z (by simpa [Scheme.Hom.coe_opensRange] using hz))
    exact ⟨inferInstance, inferInstance⟩
  have hq_comp_q : (q ≫ C_K.j) ≫ C_K.q = C.j ≫ C.q := by
    rw [Category.assoc, C_K.j_comp_q fU hfU, ← Category.assoc, hq_comp, C.j_comp_q fU hfU]
  obtain ⟨q_C, hqC_q, hqC_open⟩ := exists_extension_of_finite_compl_valuationRing_stalk
    C.q C_K.q C.j.opensRange hdense hfin' hstalk (C.j.isoOpensRange.inv ≫ q ≫ C_K.j) (by
      rw [Category.assoc, hq_comp_q, ← Category.assoc, Scheme.Hom.isoOpensRange_inv_comp])
  have hqC_j : C.j ≫ q_C = q ≫ C_K.j := by
    calc C.j ≫ q_C = C.j.isoOpensRange.hom ≫ (C.j.opensRange.ι ≫ q_C) := by
          rw [← Category.assoc, Scheme.Hom.isoOpensRange_hom_ι]
      _ = q ≫ C_K.j := by rw [hqC_open, Iso.hom_inv_id_assoc]
  have hqC_fb : q_C ≫ C_K.fb = C.fb := by
    refine ext_of_isDominant_of_isSeparated gX (by rw [Category.assoc, C_K.hq, hqC_q, C.hq]) C.j ?_
    rw [← Category.assoc, hqC_j, Category.assoc, C_K.w, ← Category.assoc, hq_comp, C.w]
  have hfin_qC : IsFinite q_C := by
    have : IsFinite (q_C ≫ C_K.fb) := hqC_fb ▸ C.isFinite
    exact IsFinite.of_comp q_C C_K.fb
  have hdom_qC : IsDominant q_C := by
    have hdenseY : Dense (Set.range C_K.j.base) :=
      C_K.j.isOpenEmbedding.isOpen_range.dense ⟨C_K.j.base (Classical.arbitrary Y), ⟨_, rfl⟩⟩
    refine ⟨hdenseY.mono ?_⟩
    rintro _ ⟨y, rfl⟩
    obtain ⟨v, rfl⟩ := hq_surj y
    refine ⟨C.j.base v, ?_⟩
    rw [← Scheme.Hom.comp_apply, hqC_j, Scheme.Hom.comp_apply]
  have hpb_qC : IsPullback C.j q q_C C_K.j := by
    refine IsPullback.of_bot ?_ hqC_j C_K.isPullback
    rw [hq_comp, hqC_fb]
    exact C.isPullback
  have hK_inv : ∀ k : K_sub, (act.iso k.1).hom ≫ q_C = q_C := by
    intro k
    obtain ⟨actV, hactV_j, hactV_q⟩ := hact_q_K k
    refine ext_of_isDominant_of_isSeparated C_K.q (by
      rw [Category.assoc, hqC_q, act.comp_struct k.1]) C.j ?_
    rw [← Category.assoc, hactV_j, Category.assoc, hqC_j, ← Category.assoc, hactV_q]
  have hj0_comm : (act.iso j₀).hom ≫ q_C = q_C ≫ Ψ₀.hom := by
    obtain ⟨actV, hactV_j, hactV_q⟩ := hact_q_j0
    have hΨ_hom : Ψ₀.hom = C_K.extend fU hfU a₀.hom ha₀ := rfl
    refine ext_of_isDominant_of_isSeparated C_K.q (by
      rw [Category.assoc, hqC_q, act.comp_struct j₀, Category.assoc, hΨ_hom,
        C_K.extend_comp_q fU hfU a₀.hom ha₀, hqC_q]) C.j ?_
    rw [← Category.assoc, hactV_j, Category.assoc, hqC_j, ← Category.assoc, hactV_q,
      Category.assoc, ← C_K.j_comp_extend fU hfU a₀.hom ha₀, ← Category.assoc, ← hqC_j,
      Category.assoc, hΨ_hom]
  exact ⟨q_C, hfin_qC, hdom_qC, hpb_qC, hqC_j, hqC_fb, hqC_q, hK_inv, hj0_comm⟩

lemma intermediateCover_charZero_comparison
    {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    {X U V Y : Scheme.{0}} (gX : X ⟶ Spec (.of K))
    [IsCurve K gX] [Smooth gX] [IsProper gX]
    (jU : U ⟶ X) [IsOpenImmersion jU] [Nonempty U]
    {fU : U ⟶ Spec (.of K)} (hfU : jU ≫ gX = fU)
    (f : V ⟶ U) [IsFinite f] [Etale f] [ConnectedSpace V]
    (fY : Y ⟶ U) [IsFinite fY] [Etale fY] [ConnectedSpace Y]
    (C : CoverCompactification K gX jU f)
    (C_K : CoverCompactification K gX jU fY)
    (q_C : C.Vb ⟶ C_K.Vb) [IsFinite q_C] [IsDominant q_C]
    (hqC_fb : q_C ≫ C_K.fb = C.fb) (hqC_q : q_C ≫ C_K.q = C.q)
    {H : Type} [Group H] [Fintype H]
    (act : CurveAutAction C.q H)
    (hact_fb : ∀ h : H, (act.iso h).hom ≫ C.fb = C.fb)
    (K_sub : Subgroup H) (j₀ : H)
    (hK_inv : ∀ k : K_sub, (act.iso k.1).hom ≫ q_C = q_C)
    (a₀ : Y ≅ Y) (ha₀ : a₀.hom ≫ fY = fY)
    (hj0_comm : (act.iso j₀).hom ≫ q_C = q_C ≫ (C_K.extendIso fU hfU a₀ ha₀).hom)
    (heL_K : letI : MulSemiringAction K_sub C.Vb.functionField := (act.restrict K_sub).fieldMulSemiringAction
      ∃ eL : C_K.Vb.functionField ≃+* FixedPoints.subfield K_sub C.Vb.functionField,
        ∀ z : C_K.Vb.functionField,
          ((eL z : FixedPoints.subfield K_sub C.Vb.functionField) : C.Vb.functionField) =
            (Scheme.Hom.functionFieldMap q_C).hom z)
    (S : Finset (Stacks.Zeta.ClosedPoint C.Vb))
    (hS_iff : ∀ y : Stacks.Zeta.ClosedPoint C.Vb, y ∈ S ↔ y.1 ∉ Set.range C.j.base)
    (S_K : Finset (Stacks.Zeta.ClosedPoint C_K.Vb))
    (hSK_iff : ∀ y : Stacks.Zeta.ClosedPoint C_K.Vb, y ∈ S_K ↔ y.1 ∉ Set.range C_K.j.base) :
    have hS : ∀ γ : H, ∀ y ∈ S, act.actPoint γ y ∈ S := fun γ y hy => by
      rw [hS_iff, mem_range_coverCompactification_j_iff] at hy ⊢
      change C.fb.base ((act.iso γ).hom.base y.1) ∉ Set.range jU.base
      rw [← Scheme.Hom.comp_apply, hact_fb γ]
      exact hy
    let Ψ₀ := C_K.extendIso fU hfU a₀ ha₀
    have hSK_Ψ : ∀ y : S_K, ⟨Ψ₀.hom.base y.1.1, (Stacks.Zeta.closedPointPerm Ψ₀ y.1).2⟩ ∈ S_K := fun y => by
      rw [hSK_iff, mem_range_coverCompactification_j_iff]
      change C_K.fb.base ((C_K.extend fU hfU a₀.hom ha₀).base y.1.1) ∉ Set.range jU.base
      rw [← Scheme.Hom.comp_apply, C_K.extend_comp_fb fU hfU a₀.hom ha₀]
      exact (mem_range_coverCompactification_j_iff C_K y.1.1).not.mp ((hSK_iff y.1).mp y.2)
    let T_SK_Q : (S_K → ℚ_[3]) →ₗ[ℚ_[3]] (S_K → ℚ_[3]) :=
      { toFun := fun f y => f ⟨⟨Ψ₀.hom.base y.1.1, (Stacks.Zeta.closedPointPerm Ψ₀ y.1).2⟩, hSK_Ψ y⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let T_SKq_Q : ((S_K → ℚ_[3]) ⧸ LinearMap.range (constPointMap S_K 3)) →ₗ[ℚ_[3]]
        ((S_K → ℚ_[3]) ⧸ LinearMap.range (constPointMap S_K 3)) :=
      Submodule.mapQ _ _ T_SK_Q (by rintro _ ⟨c, rfl⟩; exact ⟨c, rfl⟩)
    (∃ ePic : picardTateRat C_K.Vb 3 ≃ₗ[ℚ_[3]]
        Swan.invariantsSubmodule (act.picardTateRatRep 3) K_sub,
      ∀ x : picardTateRat C_K.Vb 3,
        (ePic (picardTateRatMap (ℓ := 3) (Stacks.Picard.schemePullbackClassHom Ψ₀.hom) x)).1 =
          act.picardTateRatRep 3 j₀⁻¹ (ePic x).1) ∧
    (∃ eS : ((S_K → ℚ_[3]) ⧸ LinearMap.range (constPointMap S_K 3)) ≃ₗ[ℚ_[3]]
        Swan.invariantsSubmodule (pointSetQuotRep act S hS 3) K_sub,
      ∀ x, (eS (T_SKq_Q x)).1 = pointSetQuotRep act S hS 3 j₀⁻¹ (eS x).1) := by
  intro hS Ψ₀ hSK_Ψ T_SK_Q T_SKq_Q
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let actK : CurveAutAction C.q K_sub := act.restrict K_sub
  have hcardK_ne : (Nat.card K_sub : ℚ_[3]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos (α := K_sub)).ne'
  have hcardK_ft_ne : (Fintype.card K_sub : ℚ_[3]) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  let ιP : picardTateRat C_K.Vb 3 →ₗ[ℚ_[3]] picardTateRat C.Vb 3 :=
    picardTateRatMap (Stacks.Picard.schemePullbackClassHom q_C)
  let pP : picardTateRat C.Vb 3 →ₗ[ℚ_[3]] picardTateRat C_K.Vb 3 :=
    (Fintype.card K_sub : ℚ_[3])⁻¹ •
      picardTateRatMap (picPushforward C.q C_K.q q_C hqC_q actK hK_inv heL_K)
  have hpιP : pP.comp ιP = LinearMap.id := by
    have hInt : (picardTateInt.map (ℓ := 3) (picPushforward C.q C_K.q q_C hqC_q actK hK_inv heL_K)).comp
        (picardTateInt.map (ℓ := 3) (Stacks.Picard.schemePullbackClassHom q_C)) =
        Fintype.card K_sub • LinearMap.id := by
      rw [← picardTateInt.map_comp, picPushforward_comp_pullback C.q C_K.q q_C hqC_q actK hK_inv heL_K,
        picardTateInt.map_nsmul_hom, picardTateInt.map_id]
    refine LinearMap.ext fun v => ?_
    induction v using TensorProduct.inductionOn with
    | tmul a x =>
      simp only [pP, ιP, picardTateRatMap, LinearMap.comp_apply, LinearMap.smul_apply,
        LinearMap.baseChange_tmul, LinearMap.id_apply]
      have hx := LinearMap.congr_fun hInt x
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at hx
      rw [hx, TensorProduct.tmul_smul, ← Nat.cast_smul_eq_nsmul ℚ_[3], smul_smul,
        inv_mul_cancel₀ hcardK_ft_ne, one_smul]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have hιpP : ιP.comp pP = Swan.avgProj (act.picardTateRatRep 3) K_sub hcardK_ne := by
    have hInt : (picardTateInt.map (ℓ := 3) (Stacks.Picard.schemePullbackClassHom q_C)).comp
        (picardTateInt.map (ℓ := 3) (picPushforward C.q C_K.q q_C hqC_q actK hK_inv heL_K)) =
        ∑ k : K_sub, picardTateInt.map (ℓ := 3) (Stacks.Picard.schemePullbackClassHom (actK.iso k⁻¹).hom) := by
      rw [← picardTateInt.map_comp, pullback_comp_picPushforward C.q C_K.q q_C hqC_q actK hK_inv heL_K]
      have hsum : ∀ (s : Finset K_sub),
          picardTateInt.map (ℓ := 3) (∑ k ∈ s, Stacks.Picard.schemePullbackClassHom (actK.iso k⁻¹).hom) =
          ∑ k ∈ s, picardTateInt.map (ℓ := 3) (Stacks.Picard.schemePullbackClassHom (actK.iso k⁻¹).hom) := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          rw [Finset.sum_empty, Finset.sum_empty]
          exact LinearMap.ext fun _ => picardTateInt.ext fun _ => Subtype.ext rfl
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, picardTateInt.map_add_hom, ih]
      exact hsum Finset.univ
    rw [Swan.avgProj_eq_sum, Nat.card_eq_fintype_card]
    refine LinearMap.ext fun v => ?_
    induction v using TensorProduct.inductionOn with
    | tmul a x =>
      simp only [pP, ιP, picardTateRatMap, LinearMap.comp_apply, LinearMap.smul_apply,
        LinearMap.baseChange_tmul, LinearMap.sum_apply, CurveAutAction.picardTateRatRep]
      rw [map_smul]
      congr 1
      have hx := LinearMap.congr_fun hInt x
      simp only [LinearMap.comp_apply, LinearMap.sum_apply] at hx
      rw [LinearMap.baseChange_tmul, hx, TensorProduct.tmul_sum]
      rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have hιP_mem : ∀ x, ιP x ∈ Swan.invariantsSubmodule (act.picardTateRatRep 3) K_sub := fun x => by
    rw [← Swan.range_avgProj_eq_invariants (act.picardTateRatRep 3) K_sub hcardK_ne, ← hιpP]
    refine ⟨ιP x, ?_⟩
    change ιP (pP (ιP x)) = ιP x
    have h1 := LinearMap.congr_fun hpιP x
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1
    rw [h1]
  let ePic : picardTateRat C_K.Vb 3 ≃ₗ[ℚ_[3]]
      Swan.invariantsSubmodule (act.picardTateRatRep 3) K_sub :=
    { toFun := fun x => ⟨ιP x, hιP_mem x⟩
      map_add' := fun x y => Subtype.ext (map_add ιP x y)
      map_smul' := fun c x => Subtype.ext (map_smul ιP c x)
      invFun := fun y => pP y.1
      left_inv := fun x => by
        have h1 := LinearMap.congr_fun hpιP x
        simpa [LinearMap.comp_apply] using h1
      right_inv := fun y => Subtype.ext (by
        change (ιP.comp pP) y.1 = y.1
        rw [hιpP]
        have hy : y.1 ∈ LinearMap.range (Swan.avgProj (act.picardTateRatRep 3) K_sub hcardK_ne) :=
          (Swan.range_avgProj_eq_invariants (act.picardTateRatRep 3) K_sub hcardK_ne).symm ▸ y.2
        obtain ⟨z, hz⟩ := hy
        rw [← hz]
        have hidem := LinearMap.congr_fun (Swan.avgProj_idempotent (act.picardTateRatRep 3) K_sub hcardK_ne) z
        simpa [LinearMap.comp_apply] using hidem) }
  have hePic_comm : ∀ x : picardTateRat C_K.Vb 3,
      (ePic (picardTateRatMap (ℓ := 3) (Stacks.Picard.schemePullbackClassHom Ψ₀.hom) x)).1 =
        act.picardTateRatRep 3 j₀⁻¹ (ePic x).1 := by
    intro x
    change (ιP.comp (picardTateRatMap (ℓ := 3) (Stacks.Picard.schemePullbackClassHom Ψ₀.hom))) x =
      ((act.picardTateRatRep 3 j₀⁻¹).comp ιP) x
    have hcomp_hom :
        (Stacks.Picard.schemePullbackClassHom q_C).comp (Stacks.Picard.schemePullbackClassHom Ψ₀.hom) =
        (Stacks.Picard.schemePullbackClassHom (act.iso j₀⁻¹⁻¹).hom).comp
          (Stacks.Picard.schemePullbackClassHom q_C) := by
      rw [inv_inv]
      ext c
      change Stacks.Picard.schemePullbackClass q_C (Stacks.Picard.schemePullbackClass Ψ₀.hom c) =
        Stacks.Picard.schemePullbackClass (act.iso j₀).hom (Stacks.Picard.schemePullbackClass q_C c)
      rw [Stacks.Picard.schemePullbackClass_comp, Stacks.Picard.schemePullbackClass_comp, hj0_comm]
    induction x using TensorProduct.inductionOn with
    | tmul a v =>
      simp only [ιP, picardTateRatMap, CurveAutAction.picardTateRatRep, LinearMap.comp_apply,
        LinearMap.baseChange_tmul]
      congr 1
      have hv := LinearMap.congr_fun
        ((picardTateInt.map_comp _ _).symm.trans ((congrArg (picardTateInt.map (ℓ := 3)) hcomp_hom).trans
          (picardTateInt.map_comp _ _))) v
      simpa [LinearMap.comp_apply] using hv
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  obtain ⟨_, hFibK, _⟩ := galois_fiber_structure C.q C_K.q q_C hqC_q actK hK_inv heL_K
  have hmap_S : ∀ y : Stacks.Zeta.ClosedPoint C.Vb,
      y ∈ S ↔ mapClosedPointOfFinite q_C y ∈ S_K := fun y => by
    rw [hS_iff, hSK_iff, mem_range_coverCompactification_j_iff, mem_range_coverCompactification_j_iff]
    change C.fb.base y.1 ∉ Set.range jU.base ↔ C_K.fb.base (q_C.base y.1) ∉ Set.range jU.base
    rw [← Scheme.Hom.comp_apply, hqC_fb]
  let ιS : (S_K → ℚ_[3]) →ₗ[ℚ_[3]] (S → ℚ_[3]) :=
    { toFun := fun f y => f ⟨mapClosedPointOfFinite q_C y.1, (hmap_S y.1).mp y.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hsurj_S : ∀ yK : S_K, ∃ y : S, mapClosedPointOfFinite q_C y.1 = yK.1 := by
    intro yK
    obtain ⟨⟨y, hy⟩⟩ := (hFibK yK.1).1
    have hy_map : mapClosedPointOfFinite q_C y = yK.1 := Subtype.ext hy
    exact ⟨⟨y, (hmap_S y).mpr (hy_map ▸ yK.2)⟩, hy_map⟩
  let pickS : S_K → S := fun yK => Classical.choose (hsurj_S yK)
  have hpickS : ∀ yK : S_K, mapClosedPointOfFinite q_C (pickS yK).1 = yK.1 :=
    fun yK => Classical.choose_spec (hsurj_S yK)
  let pS : (S → ℚ_[3]) →ₗ[ℚ_[3]] (S_K → ℚ_[3]) :=
    { toFun := fun f yK => (Fintype.card K_sub : ℚ_[3])⁻¹ *
        ∑ k : K_sub, f ⟨act.actPoint k.1⁻¹ (pickS yK).1, hS k.1⁻¹ (pickS yK).1 (pickS yK).2⟩
      map_add' := fun f₁ f₂ => by ext yK; simp [Finset.sum_add_distrib, mul_add]
      map_smul' := fun c f => by
        ext yK
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]
        ring }
  have hpιS : pS.comp ιS = LinearMap.id := by
    refine LinearMap.ext fun fn => funext fun yK => ?_
    simp only [pS, ιS, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply]
    have hterm : ∀ k : K_sub,
        fn ⟨mapClosedPointOfFinite q_C (act.actPoint k.1⁻¹ (pickS yK).1),
          (hmap_S _).mp (hS k.1⁻¹ _ (pickS yK).2)⟩ = fn yK := fun k => by
      congr 1; apply Subtype.ext; apply Subtype.ext
      change q_C.base ((act.iso k.1⁻¹).hom.base (pickS yK).1.1) = yK.1.1
      rw [← Scheme.Hom.comp_apply]
      change ((act.iso (k⁻¹ : K_sub).1).hom ≫ q_C).base (pickS yK).1.1 = yK.1.1
      rw [hK_inv k⁻¹]
      exact congrArg Subtype.val (hpickS yK)
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hcardK_ft_ne, one_mul]
  have hιpS : ιS.comp pS = Swan.avgProj (pointSetRep act S hS 3) K_sub hcardK_ne := by
    rw [Swan.avgProj_eq_sum, Nat.card_eq_fintype_card]
    refine LinearMap.ext fun fn => funext fun y => ?_
    simp only [pS, ιS, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
      LinearMap.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    congr 1
    let yK : S_K := ⟨mapClosedPointOfFinite q_C y.1, (hmap_S y.1).mp y.2⟩
    have hfib_eq : q_C.base (pickS yK).1.1 = q_C.base y.1.1 :=
      congrArg Subtype.val (hpickS yK)
    obtain ⟨k₀, hk₀⟩ := (hFibK yK.1).2.2 ⟨(pickS yK).1, hfib_eq⟩ ⟨y.1, rfl⟩
    refine Fintype.sum_equiv (Equiv.mulLeft k₀) _ _ fun k => ?_
    change fn ⟨act.actPoint k.1⁻¹ (pickS yK).1, _⟩ =
      fn ⟨act.actPoint (k₀ * k).1⁻¹ y.1, _⟩
    congr 1; apply Subtype.ext
    change act.actPoint k.1⁻¹ (pickS yK).1 = act.actPoint (k₀ * k).1⁻¹ y.1
    have h1 : act.actPoint k₀.1 (pickS yK).1 = y.1 := hk₀
    rw [← h1]
    change act.actPoint k.1⁻¹ (pickS yK).1 =
      act.actPoint (k₀.1 * k.1)⁻¹ (act.actPoint k₀.1 (pickS yK).1)
    rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  have hιS_const : ∀ c, ιS (constPointMap S_K 3 c) = constPointMap S 3 c := fun _ => rfl
  have hpS_const : ∀ c, pS (constPointMap S 3 c) = constPointMap S_K 3 c := fun c => by
    ext yK
    simp only [pS, constPointMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hcardK_ft_ne, one_mul]
  let ιSq := Submodule.mapQ (LinearMap.range (constPointMap S_K 3))
    (LinearMap.range (constPointMap S 3)) ιS (by rintro _ ⟨c, rfl⟩; exact ⟨c, (hιS_const c).symm⟩)
  let pSq := Submodule.mapQ (LinearMap.range (constPointMap S 3))
    (LinearMap.range (constPointMap S_K 3)) pS (by rintro _ ⟨c, rfl⟩; exact ⟨c, (hpS_const c).symm⟩)
  have hpιSq : pSq.comp ιSq = LinearMap.id := by
    apply Submodule.linearMap_qext; refine LinearMap.ext fun fn => ?_
    change Submodule.Quotient.mk ((pS.comp ιS) fn) = Submodule.Quotient.mk fn
    rw [hpιS]; rfl
  have hιpSq : ιSq.comp pSq = Swan.avgProj (pointSetQuotRep act S hS 3) K_sub hcardK_ne := by
    apply Submodule.linearMap_qext; refine LinearMap.ext fun fn => ?_
    change Submodule.Quotient.mk ((ιS.comp pS) fn) =
      Swan.avgProj (pointSetQuotRep act S hS 3) K_sub hcardK_ne (Submodule.Quotient.mk fn)
    rw [hιpS, Swan.avgProj_eq_sum, Swan.avgProj_eq_sum]
    simp only [LinearMap.smul_apply, LinearMap.sum_apply]
    rw [Submodule.Quotient.mk_smul]
    congr 1
    exact map_sum (Submodule.mkQ _) _ _
  have hιSq_mem : ∀ x, ιSq x ∈ Swan.invariantsSubmodule (pointSetQuotRep act S hS 3) K_sub := fun x => by
    rw [← Swan.range_avgProj_eq_invariants (pointSetQuotRep act S hS 3) K_sub hcardK_ne, ← hιpSq]
    refine ⟨ιSq x, ?_⟩
    have h1 := LinearMap.congr_fun hpιSq x
    simpa [LinearMap.comp_apply] using congrArg ιSq h1
  let eS : ((S_K → ℚ_[3]) ⧸ LinearMap.range (constPointMap S_K 3)) ≃ₗ[ℚ_[3]]
      Swan.invariantsSubmodule (pointSetQuotRep act S hS 3) K_sub :=
    { toFun := fun x => ⟨ιSq x, hιSq_mem x⟩
      map_add' := fun x y => Subtype.ext (map_add ιSq x y)
      map_smul' := fun c x => Subtype.ext (map_smul ιSq c x)
      invFun := fun y => pSq y.1
      left_inv := fun x => by simpa [LinearMap.comp_apply] using LinearMap.congr_fun hpιSq x
      right_inv := fun y => Subtype.ext (by
        change (ιSq.comp pSq) y.1 = y.1
        rw [hιpSq]
        have hy : y.1 ∈ LinearMap.range (Swan.avgProj (pointSetQuotRep act S hS 3) K_sub hcardK_ne) :=
          (Swan.range_avgProj_eq_invariants (pointSetQuotRep act S hS 3) K_sub hcardK_ne).symm ▸ y.2
        obtain ⟨z, hz⟩ := hy
        rw [← hz]
        simpa [LinearMap.comp_apply] using
          LinearMap.congr_fun (Swan.avgProj_idempotent (pointSetQuotRep act S hS 3) K_sub hcardK_ne) z) }
  have heS_comm : ∀ x, (eS (T_SKq_Q x)).1 = pointSetQuotRep act S hS 3 j₀⁻¹ (eS x).1 := by
    intro x
    induction x using Submodule.Quotient.induction_on with | _ f =>
    change Submodule.Quotient.mk (ιS (T_SK_Q f)) =
      Submodule.Quotient.mk (pointSetRep act S hS 3 j₀⁻¹ (ιS f))
    congr 1; ext y
    apply congrArg f
    apply Subtype.ext; apply Subtype.ext
    change Ψ₀.hom.base (q_C.base y.1.1) = q_C.base ((act.iso j₀⁻¹⁻¹).hom.base y.1.1)
    rw [inv_inv, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hj0_comm]
  exact ⟨⟨ePic, hePic_comm⟩, ⟨eS, heS_comm⟩⟩

/-! #### §1.5D. Finiteness, Induced 1D Character GOS, and General Mod-3 GOS -/

/-- `H_c^0(U, D(N)) = 0` and `H_c^i(U, D(N))` is finite-dimensional over `ZMod 3` for ALL `i : ℤ`. -/
theorem module_finite_HcMod3_descentSheaf
    {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    {X U : Scheme.{0}} (gX : X ⟶ Spec (.of K))
    [IsCurve K gX] [Smooth gX] [IsProper gX]
    (jU : U ⟶ X) [IsOpenImmersion jU] [Nonempty U]
    (hB_ne : Nonempty ((Set.range jU.base)ᶜ : Set X))
    {fU : U ⟶ Spec (.of K)} (hfU : jU ≫ gX = fU)
    [LocallyOfFiniteType fU] [QuasiCompact fU] [IsSeparated fU]
    (jU_comp : CompactificationOf (Over.mk fU))
    {H : Type} [Group H] [Fintype H]
    (G : EtaleGaloisCovering U H) [IsFinite G.cover.hom] [ConnectedSpace G.cover.left]
    {N : Type 1} [AddCommGroup N] [Module (ZMod 3) N] [Module.Finite (ZMod 3) N]
    (ρ : Representation (ZMod 3) H N) :
    IsZero ((HcMod3 fU jU_comp 0).obj (descentSheafMod3 G N ρ)) ∧
    ∀ i : ℤ, Module.Finite (ZMod 3) ((HcMod3 fU jU_comp i).obj (descentSheafMod3 G N ρ)) := by
  have : IsCurve K fU := isCurve_of_open_immersion gX jU hfU
  have : Smooth fU := hfU ▸ inferInstance
  have : IsIntegral X := IsCurve.toIsVariety.toIsIntegral (k := K) (f := gX)
  have : IsIntegral U := isIntegral_of_isOpenImmersion jU
  have : ConnectedSpace U := inferInstance
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian gX
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace gX
  have : IsNoetherian X := ⟨⟩
  have hnoethU : TopologicalSpace.NoetherianSpace U := jU.isOpenEmbedding.isInducing.noetherianSpace
  have : CompactSpace U := ⟨TopologicalSpace.noetherianSpace_iff_isCompact.mp hnoethU Set.univ⟩
  have : QuasiSeparatedSpace U :=
    ⟨fun _ _ _ _ _ _ => TopologicalSpace.noetherianSpace_iff_isCompact.mp hnoethU _⟩
  have : QuasiCompact jU := ⟨fun W _ _ =>
    TopologicalSpace.noetherianSpace_iff_isCompact.mp hnoethU (jU ⁻¹' W)⟩
  have hdimU : topologicalKrullDim U ≤ ((1 : ℕ) : WithBot ℕ∞) :=
    (topologicalKrullDim_le_of_etale jU).trans (Stacks.Zeta.topologicalKrullDim_le_one gX)
  let jU₀ : CompactificationOf (Over.mk fU) :=
    CompactificationOf.ofFactor (X₀ := Over.mk (𝟙 U)) jU gX fU hfU
  have hjU₀_notClosed : ¬ IsClosed (Set.range jU₀.immersion) := by
    intro hcl
    have hclopen : IsClopen (Set.range jU.base) := ⟨hcl, jU.isOpenEmbedding.isOpen_range⟩
    have huniv : Set.range jU.base = Set.univ := hclopen.eq_univ (Set.range_nonempty _)
    obtain ⟨x, hx⟩ := hB_ne
    exact hx (huniv ▸ Set.mem_univ x)
  have hZero0 : ∀ {M : Type 1} [AddCommGroup M] [Module (ZMod 3) M] [Module.Finite (ZMod 3) M]
      (σ : Representation (ZMod 3) H M),
      IsZero ((HcMod3 fU jU_comp 0).obj (descentSheafMod3 G M σ)) := by
    intro M _ _ _ σ
    have hlc := G.isFiniteTypeLocallyConstant_descentSheaf.{0, 0, 0, 0} (ZMod 3) M σ
    have hz0 := isZero_HcMod3_zero_of_isLocallyConstant fU jU₀ hjU₀_notClosed _ _ hlc
    exact IsZero.of_iso hz0 ((HcMod3_compactificationIso fU jU_comp jU₀ 0).app _)
  -- Step 1: `H_c^1(U, D(R_H))` is finite-dimensional via `coverOpenHcIso` + `curve_open_closed_mod3_equivariant`!
  let R_H : Type 1 := ULift.{1} (MonoidAlgebra (ZMod 3) H)
  have hFin_RH_1 : Module.Finite (ZMod 3) ((HcMod3 fU jU_comp 1).obj (descentSheafMod3 G R_H (regMod3Rep H))) := by
    have : ConnectedSpace ((𝟭 Scheme).obj G.cover.left) := ‹ConnectedSpace G.cover.left›
    obtain ⟨C⟩ := nonempty_coverCompactification K fU gX jU hfU G.cover.hom
    have hC_fb_surj : Function.Surjective C.fb.base := by
      have hdenseU : Dense (Set.range jU.base) :=
        jU.isOpenEmbedding.isOpen_range.dense ⟨jU.base (Classical.arbitrary U), ⟨_, rfl⟩⟩
      have hdense_fb : Dense (Set.range C.fb.base) := hdenseU.mono (by
        rintro _ ⟨u, rfl⟩
        obtain ⟨v, hv⟩ := G.surjective u
        refine ⟨C.j.base v, ?_⟩
        rw [← Scheme.Hom.comp_apply, C.w, Scheme.Hom.comp_apply, hv])
      have hcl_eq : Set.range C.fb.base = Set.univ := by
        rw [← C.fb.isClosedMap.isClosed_range.closure_eq]
        exact hdense_fb.closure_eq
      intro x; exact (Set.ext_iff.mp hcl_eq x).mpr (Set.mem_univ x)
    have hW_ne : Nonempty C.boundary := by
      obtain ⟨x, hx⟩ := hB_ne
      obtain ⟨y, hy⟩ := hC_fb_surj x
      have hy_not : y ∉ Set.range C.j.base := by
        rintro ⟨v, rfl⟩; apply hx
        rw [← hy, ← Scheme.Hom.comp_apply, C.w, Scheme.Hom.comp_apply]; exact ⟨_, rfl⟩
      obtain ⟨w, _⟩ := (C.range_boundaryι.symm ▸ hy_not : y ∈ Set.range C.boundaryι.base)
      exact ⟨w⟩
    let S_fin : Finset (Stacks.Zeta.ClosedPoint C.Vb) :=
      (C.finite_compl.preimage (Subtype.val_injective.injOn)).toFinset
    have hS_fin : ∀ y : Stacks.Zeta.ClosedPoint C.Vb, y ∈ S_fin ↔ y.1 ∉ Set.range C.j.base :=
      fun y => Set.Finite.mem_toFinset _
    let eReg_hom : descentSheafMod3 G R_H (regMod3Rep H) ⟶
        G.regularDescentRestrictScalars (A := ZMod 3) :=
      ObjectProperty.homMk
        { app := fun W => ModuleCat.ofHom
            (X := (descentSheafMod3 G R_H (regMod3Rep H)).obj.obj W)
            (Y := (G.regularDescentRestrictScalars (A := ZMod 3)).obj.obj W)
            { toFun := fun f =>
                (⟨f.1, fun h z => f.2 h z⟩ :
                  G.equivariantMaps (MonoidAlgebra (ZMod 3) H) R_H
                    (EtaleGaloisCovering.rightRegularRepULift.{0} (ZMod 3) H) W.unop)
              map_add' := fun _ _ => rfl
              map_smul' := fun c f => by
                apply Subtype.ext; refine LocallyConstant.ext fun z => ?_; apply ULift.ext; ext k
                change c * (f.1 z).down.coeff k = (MonoidAlgebra.single 1 c * (f.1 z).down).coeff k
                rw [MonoidAlgebra.coeff_single_mul_apply, inv_one, one_mul] }
          naturality := fun _ _ _ => rfl }
    let eReg_inv : G.regularDescentRestrictScalars (A := ZMod 3) ⟶
        descentSheafMod3 G R_H (regMod3Rep H) :=
      ObjectProperty.homMk
        { app := fun W => ModuleCat.ofHom
            (X := (G.regularDescentRestrictScalars (A := ZMod 3)).obj.obj W)
            (Y := (descentSheafMod3 G R_H (regMod3Rep H)).obj.obj W)
            { toFun := fun f =>
                let f' : G.equivariantMaps (MonoidAlgebra (ZMod 3) H) R_H
                    (EtaleGaloisCovering.rightRegularRepULift.{0} (ZMod 3) H) W.unop := f
                ⟨f'.1, fun h z => f'.2 h z⟩
              map_add' := fun _ _ => rfl
              map_smul' := fun c f => by
                apply Subtype.ext; refine LocallyConstant.ext fun z => ?_; apply ULift.ext; ext k
                change (MonoidAlgebra.single 1 c * (f.1 z).down).coeff k = c * (f.1 z).down.coeff k
                rw [MonoidAlgebra.coeff_single_mul_apply, inv_one, one_mul] }
          naturality := fun _ _ _ => rfl }
    let eReg : descentSheafMod3 G R_H (regMod3Rep H) ≅
        (etaleModuleDirectImage.{0, 0} (ZMod 3) G.cover.hom).obj
          (smallEtaleLocallyConstantMapsModuleSheaf.{0, 0} (ZMod 3) G.cover.left (ULift.{1} (ZMod 3))) :=
      (⟨eReg_hom, eReg_inv, rfl, rfl⟩ : descentSheafMod3 G R_H (regMod3Rep H) ≅
        G.regularDescentRestrictScalars (A := ZMod 3)) ≪≫
        G.regularDescentRestrictScalarsIso (A := ZMod 3)
    obtain ⟨eCov, _⟩ := coverOpenHcIso_intertwines_pushforward gX jU hfU jU_comp G.cover.hom C
      (Iso.refl _) (Category.id_comp _) 1
    let Ψ := C.extendIso fU hfU (Iso.refl _) (Category.id_comp _)
    obtain ⟨_, _, ⟨α, β, _, hβ_surj, hex, _, _⟩⟩ :=
      curve_open_closed_mod3_equivariant C.q C.j C.boundaryι C.range_j_eq_compl C.isClosed_compl
        S_fin hS_fin (Iso.refl _) Ψ (C.extend_comp_q fU hfU (Iso.refl _).hom (Category.id_comp _))
        (C.isPullback_extend fU hfU (Iso.refl _) (Category.id_comp _))
        (C.boundaryExtend hfU (Iso.refl _) (Category.id_comp _))
        (C.boundaryExtend_comp_ι hfU (Iso.refl _) (Category.id_comp _))
    let _ : Module (ZMod 3) (Submodule.torsionBy ℤ (Stacks.Picard.ofScheme C.Vb) 3) :=
      torsionByZMod3Module (Stacks.Picard.ofScheme C.Vb)
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    have h3K : (3 : K) ≠ 0 := by
      have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
      intro h3
      have h1 : (1 : K) = 0 := by
        have : (3 : K) = (2 : K) + 1 := by norm_num
        rw [this, h2, zero_add] at h3; exact h3
      exact one_ne_zero h1
    obtain ⟨_, E, _⟩ := exists_picardTateInt_equiv_fin 3 h3K C.q
    let eCast : ZMod (3 ^ 1) ≃+* ZMod 3 := ZMod.ringEquivCongr (pow_one 3)
    let ePic : Submodule.torsionBy ℤ (Stacks.Picard.ofScheme C.Vb) 3 ≃ₗ[ZMod 3]
        (Fin (2 * genus C.q) → ZMod 3) :=
      addEquivToZMod3LinearEquiv ((E 1).trans (AddEquiv.piCongrRight fun _ => eCast.toAddEquiv))
    have hFinPic : Module.Finite (ZMod 3) (Submodule.torsionBy ℤ (Stacks.Picard.ofScheme C.Vb) 3) :=
      Module.Finite.equiv ePic.symm
    have hFinS : Module.Finite (ZMod 3) ((S_fin → ZMod 3) ⧸ LinearMap.range (constPointMapMod3 S_fin)) :=
      inferInstance
    have hFinKer : Module.Finite (ZMod 3) (LinearMap.ker β) := by
      rw [← hex]
      exact Module.Finite.range α
    have hFinQuot : Module.Finite (ZMod 3)
        (((DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} (ZMod 3)) 1).obj
          (openCurveSelfMapCohomology C.q C.j)) ⧸ LinearMap.ker β) :=
      Module.Finite.equiv (LinearMap.quotKerEquivOfSurjective β hβ_surj).symm
    have hFinH1 : Module.Finite (ZMod 3)
        ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} (ZMod 3)) 1).obj
          (openCurveSelfMapCohomology C.q C.j)) :=
      Module.Finite.of_submodule_quotient (LinearMap.ker β)
    exact Module.Finite.equiv (((HcMod3 fU jU_comp 1).mapIso eReg ≪≫ eCov).toLinearEquiv.symm)
  -- Step 2: Surject `(Fin r → R_H) →ₗ N` equivariantly and use LES `H_c^1(Fin r → R_H) → H_c^1(N) → H_c^2(K)`!
  have hFin1 : Module.Finite (ZMod 3) ((HcMod3 fU jU_comp 1).obj (descentSheafMod3 G N ρ)) := by
    let r := Module.finrank (ZMod 3) N
    let bN := Module.finBasis (ZMod 3) N
    let M_free : Type 1 := Fin r → R_H
    let ρ_free : Representation (ZMod 3) H M_free :=
      { toFun := fun h => LinearMap.pi fun j => (regMod3Rep H h).comp (LinearMap.proj (R := ZMod 3) j)
        map_one' := by
          refine LinearMap.ext fun x => funext fun j => ?_
          change regMod3Rep H 1 (x j) = x j; rw [map_one]; rfl
        map_mul' := fun h₁ h₂ => by
          refine LinearMap.ext fun x => funext fun j => ?_
          change regMod3Rep H (h₁ * h₂) (x j) = regMod3Rep H h₁ (regMod3Rep H h₂ (x j))
          rw [map_mul]; rfl }
    let φ_of (v : N) : R_H →ₗ[ZMod 3] N :=
      { toFun := fun x => ∑ h : H, (x.down.coeff h) • ρ h⁻¹ v
        map_add' := fun x y => by
          simp only [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun h _ => add_smul _ _ _
        map_smul' := fun c x => by
          simp only [RingHom.id_apply, Finset.smul_sum]
          refine Finset.sum_congr rfl fun h _ => mul_smul _ _ _ }
    have hφ_eq : ∀ (v : N) (g : H) (x : R_H), φ_of v (regMod3Rep H g x) = ρ g (φ_of v x) :=
      fun v g x => by
        dsimp only [φ_of, LinearMap.coe_mk, AddHom.coe_mk, regMod3Rep]
        rw [map_sum]
        refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun h => ?_
        change ((x.down * MonoidAlgebra.single g⁻¹ 1).coeff h) • ρ h⁻¹ v =
          ρ g ((x.down.coeff (h * g)) • ρ (h * g)⁻¹ v)
        rw [MonoidAlgebra.coeff_mul_single_apply, inv_inv, mul_one, map_smul, mul_inv_rev,
          ρ.map_mul, Module.End.mul_apply, ← Module.End.mul_apply, ← ρ.map_mul,
          mul_inv_cancel, map_one, Module.End.one_apply]
    let Ψ_surj : M_free →ₗ[ZMod 3] N :=
      ∑ j : Fin r, (φ_of (bN j)).comp (LinearMap.proj (R := ZMod 3) j)
    have hΨ_eq : ∀ (h : H) (x : M_free), Ψ_surj (ρ_free h x) = ρ h (Ψ_surj x) := fun h x => by
      simp only [Ψ_surj, LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ => hφ_eq (bN j) h (x j)
    have hΨ_surj : Function.Surjective Ψ_surj := by
      intro v
      let e1 : R_H := ULift.up (MonoidAlgebra.single (1 : H) (1 : ZMod 3))
      have hφ_e1 : ∀ w : N, φ_of w e1 = w := fun w => by
        change ∑ h : H, (MonoidAlgebra.single (1 : H) (1 : ZMod 3)).coeff h • ρ h⁻¹ w = w
        rw [Finset.sum_eq_single (1 : H)]
        · change (Finsupp.single (1 : H) (1 : ZMod 3) 1) • ρ (1 : H)⁻¹ w = w
          simp
        · intro h _ h1
          change (Finsupp.single (1 : H) (1 : ZMod 3) h) • ρ h⁻¹ w = 0
          rw [Finsupp.single_apply, ite_eq_right_iff.mpr (fun heq => absurd heq.symm h1), zero_smul]
        · intro h1; exact absurd (Finset.mem_univ (1 : H)) h1
      refine ⟨fun j => (bN.repr v j) • e1, ?_⟩
      simp only [Ψ_surj, LinearMap.sum_apply, LinearMap.comp_apply]
      change ∑ j : Fin r, φ_of (bN j) ((bN.repr v j) • e1) = v
      simp only [map_smul, hφ_e1]
      exact bN.sum_repr v
    let K_ker : Submodule (ZMod 3) M_free := LinearMap.ker Ψ_surj
    have : Module.Finite (ZMod 3) R_H :=
      Module.Finite.equiv (ULift.moduleEquiv (R := ZMod 3)).symm
    have : Module.Finite (ZMod 3) M_free := inferInstance
    have : Module.Finite (ZMod 3) K_ker := inferInstance
    let ρ_ker : Representation (ZMod 3) H K_ker :=
      { toFun := fun h =>
          { toFun := fun x => ⟨ρ_free h x.1, by
              rw [LinearMap.mem_ker, hΨ_eq, LinearMap.mem_ker.mp x.2, map_zero]⟩
            map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
            map_smul' := fun c _ => Subtype.ext (map_smul _ c _) }
        map_one' := by
          refine LinearMap.ext fun x => Subtype.ext ?_
          change ρ_free 1 x.1 = x.1; rw [map_one]; rfl
        map_mul' := fun h₁ h₂ => by
          refine LinearMap.ext fun x => Subtype.ext ?_
          change ρ_free (h₁ * h₂) x.1 = ρ_free h₁ (ρ_free h₂ x.1); rw [map_mul]; rfl }
    have hι_eq : ∀ (h : H) (x : K_ker), K_ker.subtype (ρ_ker h x) = ρ_free h (K_ker.subtype x) :=
      fun _ _ => rfl
    let SC_sheaf : ShortComplex (EtaleModules.{0, 0} (ZMod 3) U) :=
      ShortComplex.mk (G.descentSheafMap K_ker.subtype hι_eq) (G.descentSheafMap Ψ_surj hΨ_eq) (by
        rw [G.descentSheafMap_comp]
        apply Sheaf.hom_ext; ext W f; apply Subtype.ext; refine LocallyConstant.ext fun z => ?_
        exact LinearMap.mem_ker.mp (f.1 z).2)
    have : Mono SC_sheaf.f := G.mono_descentSheafMap K_ker.subtype hι_eq Subtype.val_injective
    have : Epi SC_sheaf.g := G.epi_descentSheafMap Ψ_surj hΨ_eq hΨ_surj
    have hSC_sheaf : SC_sheaf.ShortExact := by
      have hlim := G.isLimitDescentSheafMap K_ker.subtype hι_eq Ψ_surj hΨ_eq
        Subtype.val_injective (fun y hy => ⟨⟨y, hy⟩, rfl⟩) (fun x => LinearMap.mem_ker.mp x.2)
      exact ShortComplex.ShortExact.mk' (SC_sheaf.exact_of_f_is_kernel hlim) inferInstance inferInstance
    -- `H_c^1(U, D(M_free)) ≃ₗ (Fin r → H_c^1(U, D(R_H)))` is finite-dimensional!
    have hproj_eq : ∀ (j : Fin r) (h : H) (x : M_free),
        (LinearMap.proj (R := ZMod 3) (φ := fun _ : Fin r => R_H) j) (ρ_free h x) =
          regMod3Rep H h ((LinearMap.proj (R := ZMod 3) j) x) := fun _ _ _ => rfl
    have hsingle_eq : ∀ (j : Fin r) (h : H) (x : R_H),
        (LinearMap.single (ZMod 3) (fun _ : Fin r => R_H) j) (regMod3Rep H h x) =
          ρ_free h ((LinearMap.single (ZMod 3) (fun _ : Fin r => R_H) j) x) := fun j h x => by
      refine funext fun i => ?_
      by_cases hij : i = j
      · subst hij
        change Pi.single (M := fun _ : Fin r => R_H) i (regMod3Rep H h x) i =
          regMod3Rep H h (Pi.single (M := fun _ : Fin r => R_H) i x i)
        rw [Pi.single_eq_same, Pi.single_eq_same]
      · change Pi.single (M := fun _ : Fin r => R_H) j (regMod3Rep H h x) i =
          regMod3Rep H h (Pi.single (M := fun _ : Fin r => R_H) j x i)
        rw [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij, map_zero]
    have hsp_eq : ∀ (j : Fin r) (h : H) (x : M_free),
        ((LinearMap.single (ZMod 3) (fun _ : Fin r => R_H) j).comp
          (LinearMap.proj (R := ZMod 3) j)) (ρ_free h x) =
        ρ_free h (((LinearMap.single (ZMod 3) (fun _ : Fin r => R_H) j).comp
          (LinearMap.proj (R := ZMod 3) j)) x) := fun j h x => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hproj_eq, hsingle_eq]
    let ePi : (HcMod3 fU jU_comp 1).obj (descentSheafMod3 G M_free ρ_free) ≃ₗ[ZMod 3]
        (Fin r → (HcMod3 fU jU_comp 1).obj (descentSheafMod3 G R_H (regMod3Rep H))) :=
      { toFun := fun x j => ((HcMod3 fU jU_comp 1).map
          (G.descentSheafMap (ρ₁ := ρ_free) (ρ₂ := regMod3Rep H)
            (LinearMap.proj (R := ZMod 3) j) (hproj_eq j))).hom x
        map_add' := fun _ _ => by ext j; simp [map_add]
        map_smul' := fun _ _ => by ext j; simp [map_smul]
        invFun := fun f => ∑ j : Fin r, ((HcMod3 fU jU_comp 1).map
          (G.descentSheafMap (ρ₁ := regMod3Rep H) (ρ₂ := ρ_free)
            (LinearMap.single (ZMod 3) (fun _ : Fin r => R_H) j) (hsingle_eq j))).hom (f j)
        left_inv := fun x => by
          have hid : ∑ j : Fin r, (LinearMap.single (ZMod 3) (fun _ : Fin r => R_H) j).comp
              (LinearMap.proj (R := ZMod 3) j) = LinearMap.id := by
            ext v i; simp [Finset.sum_apply, Pi.single_apply]
          have hsum_hc : ∑ j : Fin r,
              (HcMod3 fU jU_comp 1).map (G.descentSheafMap (ρ₁ := ρ_free) (ρ₂ := regMod3Rep H)
                (LinearMap.proj (R := ZMod 3) j) (hproj_eq j)) ≫
              (HcMod3 fU jU_comp 1).map (G.descentSheafMap (ρ₁ := regMod3Rep H) (ρ₂ := ρ_free)
                (LinearMap.single (ZMod 3) (fun _ : Fin r => R_H) j) (hsingle_eq j)) = 𝟙 _ := by
            have h1 : ∀ j : Fin r,
                (HcMod3 fU jU_comp 1).map (G.descentSheafMap (ρ₁ := ρ_free) (ρ₂ := regMod3Rep H)
                  (LinearMap.proj (R := ZMod 3) j) (hproj_eq j)) ≫
                (HcMod3 fU jU_comp 1).map (G.descentSheafMap (ρ₁ := regMod3Rep H) (ρ₂ := ρ_free)
                  (LinearMap.single (ZMod 3) (fun _ : Fin r => R_H) j) (hsingle_eq j)) =
                (HcMod3 fU jU_comp 1).map (G.descentSheafMap (ρ₁ := ρ_free) (ρ₂ := ρ_free)
                  ((LinearMap.single (ZMod 3) (fun _ : Fin r => R_H) j).comp
                    (LinearMap.proj (R := ZMod 3) j)) (hsp_eq j)) := fun j => by
              rw [← (HcMod3 fU jU_comp 1).map_comp, G.descentSheafMap_comp]
            simp_rw [h1]
            rw [← Functor.map_sum, ← descentSheafMap_sum G Finset.univ _ hsp_eq,
              ← (HcMod3 fU jU_comp 1).map_id, ← descentSheafMap_id G ρ_free]
            congr 1; apply Sheaf.hom_ext; ext W f; apply Subtype.ext; refine LocallyConstant.ext fun z => ?_
            exact LinearMap.congr_fun hid (f.1 z)
          simpa using ConcreteCategory.congr_hom hsum_hc x
        right_inv := fun f => by
          ext i; dsimp only; rw [map_sum, Finset.sum_eq_single i]
          · have h1 : (LinearMap.proj (R := ZMod 3) (φ := fun _ : Fin r => R_H) i).comp
                (LinearMap.single (ZMod 3) (fun _ : Fin r => R_H) i) = LinearMap.id := by ext v; simp
            have hm : (HcMod3 fU jU_comp 1).map (G.descentSheafMap (ρ₁ := regMod3Rep H) (ρ₂ := ρ_free)
                  (LinearMap.single (ZMod 3) (fun _ : Fin r => R_H) i) (hsingle_eq i)) ≫
                (HcMod3 fU jU_comp 1).map (G.descentSheafMap (ρ₁ := ρ_free) (ρ₂ := regMod3Rep H)
                  (LinearMap.proj (R := ZMod 3) i) (hproj_eq i)) = 𝟙 _ := by
              rw [← (HcMod3 fU jU_comp 1).map_comp, G.descentSheafMap_comp,
                ← (HcMod3 fU jU_comp 1).map_id, ← descentSheafMap_id G (regMod3Rep H)]
              congr 1; apply Sheaf.hom_ext; ext W s; apply Subtype.ext; refine LocallyConstant.ext fun z => ?_
              exact LinearMap.congr_fun h1 (s.1 z)
            exact ConcreteCategory.congr_hom hm (f i)
          · intro j _ hji
            have h0 : (LinearMap.proj (R := ZMod 3) (φ := fun _ : Fin r => R_H) i).comp
                (LinearMap.single (ZMod 3) (fun _ : Fin r => R_H) j) = 0 := by
              ext v; simp [Pi.single_eq_of_ne (Ne.symm hji)]
            have hm : (HcMod3 fU jU_comp 1).map (G.descentSheafMap (ρ₁ := regMod3Rep H) (ρ₂ := ρ_free)
                  (LinearMap.single (ZMod 3) (fun _ : Fin r => R_H) j) (hsingle_eq j)) ≫
                (HcMod3 fU jU_comp 1).map (G.descentSheafMap (ρ₁ := ρ_free) (ρ₂ := regMod3Rep H)
                  (LinearMap.proj (R := ZMod 3) i) (hproj_eq i)) = 0 := by
              rw [← (HcMod3 fU jU_comp 1).map_comp, G.descentSheafMap_comp,
                ← (HcMod3 fU jU_comp 1).map_zero, ← descentSheafMap_zero G (regMod3Rep H) (regMod3Rep H)]
              congr 1; apply Sheaf.hom_ext; ext W s; apply Subtype.ext; refine LocallyConstant.ext fun z => ?_
              exact LinearMap.congr_fun h0 (s.1 z)
            exact ConcreteCategory.congr_hom hm (f j)
          · intro hi; exact absurd (Finset.mem_univ i) hi }
    have hFinFree1 : Module.Finite (ZMod 3) ((HcMod3 fU jU_comp 1).obj (descentSheafMod3 G M_free ρ_free)) :=
      Module.Finite.equiv ePi.symm
    have hFinKer2 : Module.Finite (ZMod 3) ((HcMod3 fU jU_comp 2).obj (descentSheafMod3 G K_ker ρ_ker)) :=
      (finrank_HcMod3_two_descentSheaf_eq_coinv gX jU hB_ne hfU jU_comp G ρ_ker).1
    let RF := compactlySupportedCohomology.{0, 0} K fU jU_comp (ZMod 3) ⋙ DerivedCategory.Plus.ι
    obtain ⟨δ, hT⟩ := exists_distTriang_HcMod3_of_shortExact fU jU_comp SC_sheaf hSC_sheaf
    set T := RF.mapTriangle.obj
      (Triangle.mk ((DerivedCategory.Plus.singleFunctor _ 0).map SC_sheaf.f)
        ((DerivedCategory.Plus.singleFunctor _ 0).map SC_sheaf.g) δ)
    have hEx3 := (DerivedCategory.HomologySequence.exact₃ T hT 1 2 rfl).moduleCat_range_eq_ker
    let g1 : (HcMod3 fU jU_comp 1).obj (descentSheafMod3 G M_free ρ_free) →ₗ[ZMod 3]
        (HcMod3 fU jU_comp 1).obj (descentSheafMod3 G N ρ) :=
      ((DerivedCategory.homologyFunctor (ModuleCat.{1} (ZMod 3)) 1).map T.mor₂).hom
    let δ1 : (HcMod3 fU jU_comp 1).obj (descentSheafMod3 G N ρ) →ₗ[ZMod 3]
        (HcMod3 fU jU_comp 2).obj (descentSheafMod3 G K_ker ρ_ker) :=
      (DerivedCategory.HomologySequence.δ T 1 2 rfl).hom
    have hFinKerδ : Module.Finite (ZMod 3) (LinearMap.ker δ1) := by
      have : LinearMap.ker δ1 = LinearMap.range g1 := hEx3.symm
      rw [this]
      exact Module.Finite.range g1
    have hFinQuotδ : Module.Finite (ZMod 3)
        (((HcMod3 fU jU_comp 1).obj (descentSheafMod3 G N ρ)) ⧸ LinearMap.ker δ1) :=
      Module.Finite.equiv (LinearMap.quotKerEquivRange δ1).symm
    exact Module.Finite.of_submodule_quotient (LinearMap.ker δ1)
  have hSub_of_isZero : ∀ {M : ModuleCat.{1} (ZMod 3)}, IsZero M → Subsingleton M := fun {M} hz => by
    have h0 : (𝟙 M : M ⟶ M) = 0 := hz.eq_of_src _ _
    exact ⟨fun a b => (ConcreteCategory.congr_hom h0 a).trans (ConcreteCategory.congr_hom h0 b).symm⟩
  refine ⟨hZero0 ρ, fun i => ?_⟩
  by_cases hi0 : i = 0
  · subst hi0
    have : Subsingleton ((HcMod3 fU jU_comp 0).obj (descentSheafMod3 G N ρ)) := hSub_of_isZero (hZero0 ρ)
    exact Module.Finite.of_finite
  by_cases hi1 : i = 1
  · subst hi1; exact hFin1
  by_cases hi2 : i = 2
  · subst hi2; exact (finrank_HcMod3_two_descentSheaf_eq_coinv gX jU hB_ne hfU jU_comp G ρ).1
  have hz := isZero_HcMod3_of_not_mem fU jU_comp hdimU (descentSheafMod3 G N ρ) (by
    by_cases hneg : i < 0
    · exact Or.inl hneg
    · exact Or.inr (by omega))
  have : Subsingleton ((HcMod3 fU jU_comp i).obj (descentSheafMod3 G N ρ)) := hSub_of_isZero hz
  exact Module.Finite.of_finite

private lemma exists_charZero_character_lift_of_finiteField
    {H : Type} [Group H] [Finite H]
    (J : Subgroup H)
    {k : Type} [Field k] [Finite k] [CharP k 3]
    (μ : J →* kˣ) :
    ∃ (j₀ : J) (d : ℕ) (μ₀ : J →* (AlgebraicClosure ℚ_[3])ˣ),
      0 < d ∧
      (d : k) ≠ 0 ∧ (d : ZMod 3) ≠ 0 ∧ (d : AlgebraicClosure ℚ_[3]) ≠ 0 ∧
      IsPrimitiveRoot (μ j₀ : k) d ∧
      IsPrimitiveRoot (μ₀ j₀ : AlgebraicClosure ℚ_[3]) d ∧
      j₀ ^ d ∈ MonoidHom.ker μ ∧
      (∀ j : J, ∃ (k' : MonoidHom.ker μ) (n : ℕ), j = k'.1 * j₀ ^ n) ∧
      (∀ j : J, ∃ (k' : MonoidHom.ker μ) (n : ℕ), j = k'.1 * (j₀⁻¹) ^ n) ∧
      MonoidHom.ker μ₀ = MonoidHom.ker μ ∧
      (∀ h : H, h ∈ (MonoidHom.ker μ).map J.subtype ↔
        j₀.1 * h * j₀.1⁻¹ ∈ (MonoidHom.ker μ).map J.subtype) := by
  let _ : Fintype k := Fintype.ofFinite k
  let _ : Fintype H := Fintype.ofFinite H
  have hcyc_rng : IsCyclic (MonoidHom.range μ) := inferInstance
  obtain ⟨u₀, hu₀⟩ := hcyc_rng.exists_generator
  obtain ⟨j₀, hj₀⟩ := u₀.2
  let d : ℕ := orderOf (μ j₀)
  have hd_pos : 0 < d := orderOf_pos (μ j₀)
  have hd_dvd_units : d ∣ Fintype.card kˣ := orderOf_dvd_card
  have hcard_k : 3 ∣ Fintype.card k := by
    let _ : Algebra (ZMod 3) k := ZMod.algebra k 3
    have hcard := Module.card_eq_pow_finrank (K := ZMod 3) (V := k)
    rw [ZMod.card] at hcard
    have hpos : 0 < Module.finrank (ZMod 3) k := Module.finrank_pos
    rw [hcard]
    exact dvd_pow_self 3 hpos.ne'
  have hcop_units : Nat.Coprime 3 (Fintype.card kˣ) := by
    rw [Fintype.card_units]
    obtain ⟨m, hm⟩ := hcard_k
    have hm_pos : 0 < m := by
      have hgt := Fintype.one_lt_card (α := k)
      omega
    rw [hm, Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)]
    intro hdvd
    have h1 : 3 ∣ 3 * m - (3 * m - 1) := Nat.dvd_sub (dvd_mul_right 3 m) hdvd
    have h2 : 3 * m - (3 * m - 1) = 1 := by omega
    rw [h2] at h1
    omega
  have hcop_d : Nat.Coprime 3 d := hcop_units.coprime_dvd_right hd_dvd_units
  have hd_ne_zmod3 : (d : ZMod 3) ≠ 0 := by
    intro h0
    have hdvd : 3 ∣ d := (ZMod.natCast_eq_zero_iff d 3).mp h0
    have h3 : 3 ∣ Nat.gcd 3 d := Nat.dvd_gcd dvd_rfl hdvd
    rw [hcop_d.gcd_eq_one] at h3
    omega
  have hd_ne_k : (d : k) ≠ 0 := by
    intro h0
    have hdvd : 3 ∣ d := (CharP.cast_eq_zero_iff k 3 d).mp h0
    have h3 : 3 ∣ Nat.gcd 3 d := Nat.dvd_gcd dvd_rfl hdvd
    rw [hcop_d.gcd_eq_one] at h3
    omega
  have hd_ne_big : (d : AlgebraicClosure ℚ_[3]) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hprim_k : IsPrimitiveRoot (μ j₀ : k) d :=
    ⟨by rw [← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one],
     fun l hl => orderOf_dvd_of_pow_eq_one (Units.ext (by simpa [Units.val_pow_eq_pow_val] using hl))⟩
  let K_big := AlgebraicClosure ℚ_[3]
  have : NeZero (d : K_big) := ⟨hd_ne_big⟩
  obtain ⟨ω₀, hω₀_root⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic d K_big)
    (Polynomial.degree_cyclotomic_pos d K_big hd_pos).ne'
  have hω₀ : IsPrimitiveRoot ω₀ d := (Polynomial.isRoot_cyclotomic_iff (n := d) (μ := ω₀)).mp hω₀_root
  let ω₀_u : K_bigˣ := (hω₀.isUnit hd_pos.ne').unit
  have hω₀_u_val : (ω₀_u : K_big) = ω₀ := rfl
  have hord_ω₀_u : orderOf ω₀_u = d := by
    refine orderOf_eq_of_pow_and_pow_div_prime hd_pos ?_ ?_
    · exact Units.ext (by simp [Units.val_pow_eq_pow_val, hω₀_u_val, hω₀.pow_eq_one])
    · intro p hp hp_dvd hpow
      have h1 : ω₀ ^ (d / p) = 1 := by
        have := congrArg Units.val hpow
        simpa [Units.val_pow_eq_pow_val, hω₀_u_val] using this
      have h2 := hω₀.dvd_of_pow_eq_one (d / p) h1
      have h3 : d / p < d := Nat.div_lt_self hd_pos hp.one_lt
      have h4 : 0 < d / p := Nat.div_pos (Nat.le_of_dvd hd_pos hp_dvd) hp.pos
      exact (Nat.le_of_dvd h4 h2).not_gt h3
  have hgen_zpow : ∀ j : J, ∃ n : ℕ, μ j = (μ j₀) ^ n := by
    intro j
    have hmem : ⟨μ j, ⟨j, rfl⟩⟩ ∈ Subgroup.zpowers u₀ := hu₀ ⟨μ j, ⟨j, rfl⟩⟩
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have hm' : (μ j₀) ^ m = μ j := by
      have := congrArg Subtype.val hm
      simpa [hj₀] using this
    let r : ℕ := (m % (d : ℤ)).toNat
    have hr : (r : ℤ) = m % (d : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg m (by omega))
    refine ⟨r, ?_⟩
    rw [← hm', ← zpow_natCast, hr, ← zpow_mod_orderOf]
  let φ_rng : MonoidHom.range μ →* K_bigˣ :=
    { toFun := fun u => ω₀_u ^ (Classical.choose (hgen_zpow (Classical.choose u.2)))
      map_one' := by
        have h1 : (μ j₀) ^ (Classical.choose (hgen_zpow (Classical.choose (1 : MonoidHom.range μ).2))) = 1 := by
          rw [← Classical.choose_spec (hgen_zpow _)]
          exact Classical.choose_spec (1 : MonoidHom.range μ).2
        have hdvd : d ∣ Classical.choose (hgen_zpow (Classical.choose (1 : MonoidHom.range μ).2)) :=
          orderOf_dvd_of_pow_eq_one h1
        rw [← hord_ω₀_u] at hdvd
        exact orderOf_dvd_iff_pow_eq_one.mp hdvd
      map_mul' := fun u₁ u₂ => by
        let n₁ := Classical.choose (hgen_zpow (Classical.choose u₁.2))
        let n₂ := Classical.choose (hgen_zpow (Classical.choose u₂.2))
        let n₁₂ := Classical.choose (hgen_zpow (Classical.choose (u₁ * u₂).2))
        have h1 : (μ j₀) ^ n₁ = u₁.1 :=
          (Classical.choose_spec (hgen_zpow _)).symm.trans (Classical.choose_spec u₁.2)
        have h2 : (μ j₀) ^ n₂ = u₂.1 :=
          (Classical.choose_spec (hgen_zpow _)).symm.trans (Classical.choose_spec u₂.2)
        have h12 : (μ j₀) ^ n₁₂ = u₁.1 * u₂.1 :=
          (Classical.choose_spec (hgen_zpow _)).symm.trans (Classical.choose_spec (u₁ * u₂).2)
        have hpow : (μ j₀) ^ n₁₂ = (μ j₀) ^ (n₁ + n₂) := by rw [pow_add, h1, h2, h12]
        have hmod : n₁₂ ≡ n₁ + n₂ [MOD orderOf ω₀_u] := by
          rw [hord_ω₀_u]; exact pow_eq_pow_iff_modEq.mp hpow
        change ω₀_u ^ n₁₂ = ω₀_u ^ n₁ * ω₀_u ^ n₂
        rw [← pow_add]
        exact pow_eq_pow_iff_modEq.mpr hmod }
  have hφ_pow : ∀ n : ℕ, φ_rng ⟨(μ j₀) ^ n, ⟨j₀ ^ n, map_pow μ j₀ n⟩⟩ = ω₀_u ^ n := by
    intro n
    let u : MonoidHom.range μ := ⟨(μ j₀) ^ n, ⟨j₀ ^ n, map_pow μ j₀ n⟩⟩
    let m := Classical.choose (hgen_zpow (Classical.choose u.2))
    have hm : (μ j₀) ^ m = (μ j₀) ^ n :=
      (Classical.choose_spec (hgen_zpow _)).symm.trans (Classical.choose_spec u.2)
    have hmod : m ≡ n [MOD orderOf ω₀_u] := by
      rw [hord_ω₀_u]; exact pow_eq_pow_iff_modEq.mp hm
    exact pow_eq_pow_iff_modEq.mpr hmod
  let μ₀ : J →* K_bigˣ := φ_rng.comp μ.rangeRestrict
  have hμ₀_j0 : μ₀ j₀ = ω₀_u := by
    change φ_rng ⟨μ j₀, ⟨j₀, rfl⟩⟩ = ω₀_u
    simpa [pow_one] using hφ_pow 1
  have hker_eq : MonoidHom.ker μ₀ = MonoidHom.ker μ := by
    ext j
    simp only [MonoidHom.mem_ker, μ₀, MonoidHom.coe_comp, Function.comp_apply]
    obtain ⟨n, hn⟩ := hgen_zpow j
    have hval : μ.rangeRestrict j = ⟨(μ j₀) ^ n, ⟨j₀ ^ n, map_pow μ j₀ n⟩⟩ :=
      Subtype.ext hn
    rw [hval, hφ_pow n, hn, ← orderOf_dvd_iff_pow_eq_one, ← orderOf_dvd_iff_pow_eq_one,
      hord_ω₀_u]
  have hj0_d : j₀ ^ d ∈ MonoidHom.ker μ := by
    rw [MonoidHom.mem_ker, map_pow]
    exact pow_orderOf_eq_one (μ j₀)
  have hgen1 : ∀ j : J, ∃ (k' : MonoidHom.ker μ) (n : ℕ), j = k'.1 * j₀ ^ n := by
    intro j
    obtain ⟨n, hn⟩ := hgen_zpow j
    refine ⟨⟨j * (j₀ ^ n)⁻¹, ?_⟩, n, by group⟩
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_pow, hn, mul_inv_cancel]
  have hgen2 : ∀ j : J, ∃ (k' : MonoidHom.ker μ) (n : ℕ), j = k'.1 * (j₀⁻¹) ^ n := by
    intro j
    obtain ⟨k', n, rfl⟩ := hgen1 j
    let r : ℕ := (d - n % d) % d
    have hmul_d : d ∣ n + r := by
      have hdiv := Nat.div_add_mod n d
      have hlt := Nat.mod_lt n hd_pos
      by_cases h0 : n % d = 0
      · have hr0 : r = 0 := by simp [r, h0]
        rw [hr0, add_zero]
        exact Nat.dvd_of_mod_eq_zero h0
      · have hr_eq : r = d - n % d := Nat.mod_eq_of_lt (by omega)
        refine ⟨n / d + 1, ?_⟩
        rw [hr_eq]
        have hsub : n % d + (d - n % d) = d := Nat.add_sub_cancel' hlt.le
        nlinarith
    have hpow_eq : j₀ ^ n * ((j₀⁻¹) ^ r)⁻¹ ∈ MonoidHom.ker μ := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, map_pow, map_pow, map_inv, inv_pow, inv_inv,
        ← pow_add]
      exact orderOf_dvd_iff_pow_eq_one.mp hmul_d
    refine ⟨⟨k'.1 * (j₀ ^ n * ((j₀⁻¹) ^ r)⁻¹), (MonoidHom.ker μ).mul_mem k'.2 hpow_eq⟩, r, by group⟩
  have hnorm : ∀ h : H, h ∈ (MonoidHom.ker μ).map J.subtype ↔
      j₀.1 * h * j₀.1⁻¹ ∈ (MonoidHom.ker μ).map J.subtype := by
    intro h
    constructor
    · intro hh
      obtain ⟨k', hk', rfl⟩ := Subgroup.mem_map.mp hh
      refine Subgroup.mem_map.mpr ⟨j₀ * k' * j₀⁻¹, ?_, rfl⟩
      rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp hk', mul_one, mul_inv_cancel]
    · intro hh
      obtain ⟨k', hk', hk'eq⟩ := Subgroup.mem_map.mp hh
      change (k' : H) = j₀.1 * h * j₀.1⁻¹ at hk'eq
      refine Subgroup.mem_map.mpr ⟨j₀⁻¹ * k' * j₀, ?_, ?_⟩
      · rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp hk', mul_one, inv_mul_cancel]
      · simp only [Subgroup.coe_subtype, Subgroup.coe_mul, InvMemClass.coe_inv]
        rw [hk'eq]; group
  refine ⟨j₀, d, μ₀, hd_pos, hd_ne_k, hd_ne_zmod3, hd_ne_big, hprim_k, ?_, hj0_d, hgen1, hgen2,
    hker_eq, hnorm⟩
  rw [hμ₀_j0, hω₀_u_val]
  exact hω₀

/-- Eigenspace dimension equality between `Pic(C)[3]` (base-changed to `k`) and
`picardTateRat C 3` (base-changed to `AlgebraicClosure ℚ_[3]`) for a finite-order automorphism `Ψ`. -/
private lemma picard_mod3_eigenspace_eq_padic
    {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    {C : Scheme.{0}} (gC : C ⟶ Spec (.of K)) [IsCurve K gC] [Smooth gC] [IsProper gC]
    (Ψ : C ≅ C) (hΨ : Ψ.hom ≫ gC = gC)
    {k : Type} [Field k] [CharP k 3]
    {d : ℕ} (hd : 0 < d) (hd_k : (d : k) ≠ 0) (hΨd : iterIso Ψ d = Iso.refl C)
    {ω₁ : k} (hω₁ : IsPrimitiveRoot ω₁ d)
    {ω₂ : AlgebraicClosure ℚ_[3]} (hω₂ : IsPrimitiveRoot ω₂ d) :
    letI : Algebra (ZMod 3) k := ZMod.algebra k 3
    letI : Module (ZMod 3) (Submodule.torsionBy ℤ (Stacks.Picard.ofScheme C) 3) :=
      torsionByZMod3Module (Stacks.Picard.ofScheme C)
    let T_Pic : Submodule.torsionBy ℤ (Stacks.Picard.ofScheme C) 3 →ₗ[ZMod 3]
        Submodule.torsionBy ℤ (Stacks.Picard.ofScheme C) 3 :=
      addMonoidHomToZMod3LinearMap
        (Stacks.Picard.torsionByRestrict (A := Stacks.Picard.ofScheme C)
          (Stacks.Picard.schemePullbackClassHom Ψ.hom) 3)
    Module.Finite (ZMod 3) (Submodule.torsionBy ℤ (Stacks.Picard.ofScheme C) 3) ∧
    T_Pic ^ d = 1 ∧
    Module.finrank k (LinearMap.ker (T_Pic.baseChange k - ω₁ • LinearMap.id)) =
      Module.finrank (AlgebraicClosure ℚ_[3]) (LinearMap.ker
        ((picardTateRatMap (ℓ := 3) (Stacks.Picard.schemePullbackClassHom Ψ.hom)).baseChange
          (AlgebraicClosure ℚ_[3]) - ω₂ • LinearMap.id)) := by
  let _ : Algebra (ZMod 3) k := ZMod.algebra k 3
  let _ : Module (ZMod 3) (Submodule.torsionBy ℤ (Stacks.Picard.ofScheme C) 3) :=
    torsionByZMod3Module (Stacks.Picard.ofScheme C)
  intro T_Pic
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h3K : (3 : K) ≠ 0 := by
    have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
    intro h3
    have h1 : (1 : K) = 0 := by
      have : (3 : K) = (2 : K) + 1 := by norm_num
      rw [this, h2, zero_add] at h3; exact h3
    exact one_ne_zero h1
  let hdim := Stacks.Zeta.topologicalKrullDim_le_one gC
  let _ : ∀ n : ℕ, Module (ZMod (3 ^ n))
      (Submodule.torsionBy ℤ (Stacks.Picard.picardDegree gC hdim).ker ((3 : ℤ) ^ n)) :=
    fun n => torsionByZModPowModule 3 n
  let u : (Stacks.Picard.picardDegree gC hdim).ker →+ (Stacks.Picard.picardDegree gC hdim).ker :=
    { toFun := fun c => ⟨Stacks.Picard.schemePullbackClass Ψ.hom c.1, by
        rw [AddMonoidHom.mem_ker, picardDegree_schemePullbackClass_iso gC Ψ c.1]
        exact AddMonoidHom.mem_ker.mp c.2⟩
      map_zero' := Subtype.ext (map_zero (Stacks.Picard.schemePullbackClassHom Ψ.hom))
      map_add' := fun a b => Subtype.ext (map_add (Stacks.Picard.schemePullbackClassHom Ψ.hom) a.1 b.1) }
  have hu : ∀ c, (u c : Stacks.Picard.ofScheme C) = Stacks.Picard.schemePullbackClass Ψ.hom c.1 :=
    fun _ => rfl
  obtain ⟨χ, F, hχ_mon, _, hF_rat, hF_mat⟩ :=
    exists_rat_charpoly_picard_endo 2 3 (by decide) gC Ψ.hom hΨ u hu
  have ⟨hTate_char, _⟩ := charpoly_and_trace_picardTateRatMap 3 h3K gC
    (Stacks.Picard.schemePullbackClassHom Ψ.hom) u hu hF_mat
  have ⟨hFinTate, _⟩ := finrank_picardTateRat 3 h3K gC
  obtain ⟨_, E, _⟩ := exists_picardTateInt_equiv_fin 3 h3K gC
  let E₁ : Submodule.torsionBy ℤ (Stacks.Picard.picardDegree gC hdim).ker ((3 : ℤ) ^ 1) ≃+
      (Fin (2 * genus gC) → ZMod (3 ^ 1)) :=
    (torsionByKerAddEquiv' (Stacks.Picard.picardDegree gC hdim) (by norm_num)).trans (E 1)
  let eCast : ZMod (3 ^ 1) ≃+* ZMod 3 := ZMod.ringEquivCongr (pow_one 3)
  let ePic : Submodule.torsionBy ℤ (Stacks.Picard.ofScheme C) 3 ≃+ (Fin (2 * genus gC) → ZMod 3) :=
    (E 1).trans (AddEquiv.piCongrRight fun _ => eCast.toAddEquiv)
  let ePicL : Submodule.torsionBy ℤ (Stacks.Picard.ofScheme C) 3 ≃ₗ[ZMod 3]
      (Fin (2 * genus gC) → ZMod 3) := addEquivToZMod3LinearEquiv ePic
  have hFinPic : Module.Finite (ZMod 3) (Submodule.torsionBy ℤ (Stacks.Picard.ofScheme C) 3) :=
    Module.Finite.equiv ePicL.symm
  have hTPic_d : T_Pic ^ d = 1 := by
    have hpow : ∀ n : ℕ, ∀ x, (T_Pic ^ n) x =
        ⟨Stacks.Picard.schemePullbackClass (iterIso Ψ n).hom x.1, by
          rw [Submodule.mem_torsionBy_iff]
          change (3 : ℤ) • (Stacks.Picard.schemePullbackClassHom (iterIso Ψ n).hom) x.1 = 0
          have hx2 : (3 : ℤ) • x.1 = 0 := by have h := x.2; rw [Submodule.mem_torsionBy_iff] at h; exact h
          rw [← map_zsmul, hx2, map_zero]⟩ := by
      intro n; induction n with
      | zero =>
        intro x; apply Subtype.ext
        change x.1 = Stacks.Picard.schemePullbackClass (𝟙 C) x.1
        rw [Stacks.Picard.schemePullbackClass_id C]
      | succ n ih =>
        intro x; apply Subtype.ext
        rw [pow_succ, Module.End.mul_apply, ih]
        change Stacks.Picard.schemePullbackClass (iterIso Ψ n).hom
            (Stacks.Picard.schemePullbackClass Ψ.hom x.1) =
          Stacks.Picard.schemePullbackClass (iterIso Ψ (n + 1)).hom x.1
        rw [Stacks.Picard.schemePullbackClass_comp]
        rfl
    ext x
    rw [hpow d x, hΨd]
    change Stacks.Picard.schemePullbackClass (𝟙 C) x.1 = x.1
    exact Stacks.Picard.schemePullbackClass_id C x.1
  have hTate_d : (picardTateRatMap (ℓ := 3) (Stacks.Picard.schemePullbackClassHom Ψ.hom)) ^ d = 1 := by
    have hpow : ∀ n : ℕ, (picardTateRatMap (ℓ := 3) (Stacks.Picard.schemePullbackClassHom Ψ.hom)) ^ n =
        picardTateRatMap (ℓ := 3) (Stacks.Picard.schemePullbackClassHom (iterIso Ψ n).hom) := by
      intro n; induction n with
      | zero =>
        refine LinearMap.ext fun v => ?_
        induction v using TensorProduct.inductionOn with
        | tmul a x =>
          simp only [pow_zero, Module.End.one_apply, picardTateRatMap, LinearMap.baseChange_tmul]
          congr 1; apply picardTateInt.ext; intro m; apply Subtype.ext
          exact (Stacks.Picard.schemePullbackClass_id C _).symm
        | add x y hx hy => rw [map_add, map_add, hx, hy]
      | succ n ih =>
        rw [pow_succ, ih]
        refine LinearMap.ext fun v => ?_
        induction v using TensorProduct.inductionOn with
        | tmul a x =>
          simp only [Module.End.mul_apply, picardTateRatMap, LinearMap.baseChange_tmul]
          congr 1; apply picardTateInt.ext; intro m; apply Subtype.ext
          change Stacks.Picard.schemePullbackClass (iterIso Ψ n).hom
              (Stacks.Picard.schemePullbackClass Ψ.hom (x.level m).1) =
            Stacks.Picard.schemePullbackClass (iterIso Ψ (n + 1)).hom (x.level m).1
          rw [Stacks.Picard.schemePullbackClass_comp]; rfl
        | add x y hx hy => rw [map_add, map_add, hx, hy]
    rw [hpow d, hΨd]
    refine LinearMap.ext fun v => ?_
    induction v using TensorProduct.inductionOn with
    | tmul a x =>
      simp only [Module.End.one_apply, picardTateRatMap, LinearMap.baseChange_tmul]
      congr 1; apply picardTateInt.ext; intro m; apply Subtype.ext
      exact Stacks.Picard.schemePullbackClass_id C _
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have hTPic_char : T_Pic.charpoly = (F.map (PadicInt.toZModPow 1)).map
      (ZMod.castHom (by norm_num : 3 ∣ 3 ^ 1) (ZMod 3)) := by
    let b := (Pi.basisFun (ZMod 3) (Fin (2 * genus gC))).map ePicL.symm
    rw [← LinearMap.charpoly_toMatrix T_Pic b, ← hF_mat 1 E₁]
    have hmat_eq : LinearMap.toMatrix b b T_Pic =
        (Stacks.Picard.levelMatrix u 1 E₁).map (ZMod.castHom (by norm_num : 3 ∣ 3 ^ 1) (ZMod 3)) := by
      ext i j
      rw [Matrix.map_apply, LinearMap.toMatrix_apply]
      have hcast_eq : (ZMod.castHom (by norm_num : 3 ∣ 3 ^ 1) (ZMod 3) : ZMod (3 ^ 1) →+* ZMod 3) =
          eCast.toRingHom := Subsingleton.elim _ _
      rw [hcast_eq]
      have hsingle : eCast.symm (1 : ZMod 3) = 1 := map_one eCast.symm
      have hker_eq : (E₁.symm (Pi.single j (1 : ZMod (3 ^ 1)))).1.1 =
          (ePic.symm (Pi.single j (1 : ZMod 3))).1 := by
        dsimp only [E₁, ePic]
        simp only [AddEquiv.symm_trans_apply]
        change ((E 1).symm (Pi.single j (1 : ZMod (3 ^ 1)))).1 =
          ((E 1).symm ((AddEquiv.piCongrRight fun _ => eCast.toAddEquiv).symm (Pi.single j (1 : ZMod 3)))).1
        refine congrArg (fun v => ((E 1).symm v).1) (funext fun m => ?_)
        change Pi.single (M := fun _ : Fin (2 * genus gC) => ZMod (3 ^ 1)) j (1 : ZMod (3 ^ 1)) m =
          eCast.symm (Pi.single (M := fun _ : Fin (2 * genus gC) => ZMod 3) j (1 : ZMod 3) m)
        by_cases hmj : m = j
        · subst hmj; rw [Pi.single_eq_same, hsingle]
        · rw [Pi.single_eq_of_ne hmj, map_zero]
      have hL : (b.repr (T_Pic (b j))) i = eCast (E 1 (T_Pic (ePic.symm (Pi.single j 1))) i) := by
        simp only [b, Module.Basis.map_repr, Module.Basis.map_apply, Pi.basisFun_apply,
          Pi.basisFun_repr, LinearEquiv.symm_symm, LinearEquiv.trans_apply,
          ePicL, addEquivToZMod3LinearEquiv]
        rfl
      have hR : eCast.toRingHom (Stacks.Picard.levelMatrix u 1 E₁ i j) =
          eCast (E 1 ((torsionByKerAddEquiv' (Stacks.Picard.picardDegree gC hdim) (by norm_num))
            (Stacks.Picard.torsionByRestrict u ((3 : ℤ) ^ 1) (E₁.symm (Pi.single j 1)))) i) := by
        simp only [Stacks.Picard.levelMatrix, E₁]
        rfl
      rw [hL, hR]
      refine congrArg eCast (congrFun (congrArg (E 1) (Subtype.ext ?_)) i)
      change Stacks.Picard.schemePullbackClass Ψ.hom (ePic.symm (Pi.single j 1)).1 =
        Stacks.Picard.schemePullbackClass Ψ.hom (E₁.symm (Pi.single j 1)).1.1
      rw [hker_eq]
    rw [hmat_eq, ← Matrix.charpoly_map]
  have hTPic_bc_d : (T_Pic.baseChange k) ^ d = 1 := by
    have hpow : ∀ n : ℕ, (T_Pic.baseChange k) ^ n = (T_Pic ^ n).baseChange k := by
      intro n; induction n with
      | zero =>
        refine LinearMap.ext fun z => ?_
        induction z using TensorProduct.inductionOn with
        | tmul a v => simp
        | add x y hx hy => rw [map_add, map_add, hx, hy]
      | succ n ih =>
        rw [pow_succ', pow_succ', ih]
        refine LinearMap.ext fun z => ?_
        induction z using TensorProduct.inductionOn with
        | tmul a v => simp [Module.End.mul_apply]
        | add x y hx hy => rw [map_add, map_add, hx, hy]
    rw [hpow d, hTPic_d]
    refine LinearMap.ext fun z => ?_
    induction z using TensorProduct.inductionOn with
    | tmul a v => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have hTate_bc_d : ((picardTateRatMap (ℓ := 3)
      (Stacks.Picard.schemePullbackClassHom Ψ.hom)).baseChange (AlgebraicClosure ℚ_[3])) ^ d = 1 := by
    have hpow : ∀ n : ℕ, ((picardTateRatMap (ℓ := 3)
        (Stacks.Picard.schemePullbackClassHom Ψ.hom)).baseChange (AlgebraicClosure ℚ_[3])) ^ n =
        ((picardTateRatMap (ℓ := 3) (Stacks.Picard.schemePullbackClassHom Ψ.hom)) ^ n).baseChange
          (AlgebraicClosure ℚ_[3]) := by
      intro n; induction n with
      | zero =>
        refine LinearMap.ext fun z => ?_
        induction z using TensorProduct.inductionOn with
        | tmul a v => simp
        | add x y hx hy => rw [map_add, map_add, hx, hy]
      | succ n ih =>
        rw [pow_succ', pow_succ', ih]
        refine LinearMap.ext fun z => ?_
        induction z using TensorProduct.inductionOn with
        | tmul a v => simp [Module.End.mul_apply]
        | add x y hx hy => rw [map_add, map_add, hx, hy]
    rw [hpow d, hTate_d]
    refine LinearMap.ext fun z => ?_
    induction z using TensorProduct.inductionOn with
    | tmul a v => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  refine ⟨hFinPic, hTPic_d, ?_⟩
  refine finrank_ker_sub_smul_eq_of_padic_rat_charpoly hd (algebraMap (ZMod 3) k)
    (algebraMap ℚ_[3] (AlgebraicClosure ℚ_[3])) hd_k (Nat.cast_ne_zero.mpr hd.ne')
    hχ_mon hF_rat (T_Pic.baseChange k)
    ((picardTateRatMap (ℓ := 3) (Stacks.Picard.schemePullbackClassHom Ψ.hom)).baseChange
      (AlgebraicClosure ℚ_[3]))
    hTPic_bc_d hTate_bc_d ?_ ?_ hω₁ hω₂
  · rw [LinearMap.charpoly_baseChange, hTPic_char, Polynomial.map_map]
  · rw [LinearMap.charpoly_baseChange, hTate_char inferInstance hFinTate]

/-- Eigenspace dimension equality between `(S → ZMod 3) / const` and `(S → ℚ_[3]) / const`
for a finite-order permutation `σ` of `S`. -/
private lemma pointSetQuot_mod3_eigenspace_eq_padic
    {S : Type} [Fintype S] [Nonempty S]
    (σ : Equiv.Perm S)
    {k : Type} [Field k] [CharP k 3]
    {d : ℕ} (hd : 0 < d) (hd_k : (d : k) ≠ 0) (hσd : σ ^ d = 1)
    {ω₁ : k} (hω₁ : IsPrimitiveRoot ω₁ d)
    {ω₂ : AlgebraicClosure ℚ_[3]} (hω₂ : IsPrimitiveRoot ω₂ d) :
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    letI : Algebra (ZMod 3) k := ZMod.algebra k 3
    let T_mod3 : (S → ZMod 3) →ₗ[ZMod 3] (S → ZMod 3) :=
      { toFun := fun f y => f (σ y), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    let T_q_mod3 : ((S → ZMod 3) ⧸ LinearMap.range (constPointMapMod3 S)) →ₗ[ZMod 3]
        ((S → ZMod 3) ⧸ LinearMap.range (constPointMapMod3 S)) :=
      Submodule.mapQ _ _ T_mod3 (by rintro _ ⟨c, rfl⟩; exact ⟨c, rfl⟩)
    let T_padic : (S → ℚ_[3]) →ₗ[ℚ_[3]] (S → ℚ_[3]) :=
      { toFun := fun f y => f (σ y), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    let constPadic : ℚ_[3] →ₗ[ℚ_[3]] (S → ℚ_[3]) :=
      { toFun := fun c _ => c, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    let T_q_padic : ((S → ℚ_[3]) ⧸ LinearMap.range constPadic) →ₗ[ℚ_[3]]
        ((S → ℚ_[3]) ⧸ LinearMap.range constPadic) :=
      Submodule.mapQ _ _ T_padic (by rintro _ ⟨c, rfl⟩; exact ⟨c, rfl⟩)
    T_q_mod3 ^ d = 1 ∧
    Module.finrank k (LinearMap.ker
        (T_q_mod3.baseChange k - ω₁ • (LinearMap.id :
          (k ⊗[ZMod 3] ((S → ZMod 3) ⧸ LinearMap.range (constPointMapMod3 S))) →ₗ[k] _))) =
      Module.finrank (AlgebraicClosure ℚ_[3]) (LinearMap.ker
        (T_q_padic.baseChange (AlgebraicClosure ℚ_[3]) - ω₂ • (LinearMap.id :
          (AlgebraicClosure ℚ_[3] ⊗[ℚ_[3]] ((S → ℚ_[3]) ⧸ LinearMap.range constPadic)) →ₗ[AlgebraicClosure ℚ_[3]] _))) := by
  intro _ T_mod3 T_q_mod3 T_padic constPadic T_q_padic
  let _ : Algebra (ZMod 3) k := ZMod.algebra k 3
  let K_big := AlgebraicClosure ℚ_[3]
  have hd_big : (d : K_big) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  -- Step 1: Permutation operator on `S → R` for any ring `R` has `T ^ d = 1` and charpoly from `ℤ`!
  have hperm_pow : ∀ {R : Type} [CommRing R] (T : (S → R) →ₗ[R] (S → R))
      (hT : ∀ f y, T f y = f (σ y)), T ^ d = 1 := by
    intro R _ T hT
    have hpow : ∀ n : ℕ, ∀ f y, (T ^ n) f y = f ((σ ^ n) y) := by
      intro n; induction n with
      | zero => intro f y; simp
      | succ n ih =>
        intro f y; rw [pow_succ', Module.End.mul_apply, hT, ih, pow_succ]; rfl
    refine LinearMap.ext fun f => funext fun y => ?_
    rw [hpow d f y, hσd]; rfl
  have hTm_d : T_mod3 ^ d = 1 := hperm_pow (R := ZMod 3) T_mod3 (fun _ _ => rfl)
  have hTp_d : T_padic ^ d = 1 := hperm_pow (R := ℚ_[3]) T_padic (fun _ _ => rfl)
  have hTqm_d : T_q_mod3 ^ d = 1 := by
    have hpow : ∀ n : ℕ, ∀ f, (T_q_mod3 ^ n) (Submodule.Quotient.mk f) =
        Submodule.Quotient.mk ((T_mod3 ^ n) f) := by
      intro n; induction n with
      | zero => intro f; rfl
      | succ n ih => intro f; rw [pow_succ', Module.End.mul_apply, ih, pow_succ']; rfl
    apply Submodule.linearMap_qext; refine LinearMap.ext fun f => ?_
    change (T_q_mod3 ^ d) (Submodule.Quotient.mk f) = Submodule.Quotient.mk f
    rw [hpow d f, hTm_d]; rfl
  have hTqp_d : T_q_padic ^ d = 1 := by
    have hpow : ∀ n : ℕ, ∀ f, (T_q_padic ^ n) (Submodule.Quotient.mk f) =
        Submodule.Quotient.mk ((T_padic ^ n) f) := by
      intro n; induction n with
      | zero => intro f; rfl
      | succ n ih => intro f; rw [pow_succ', Module.End.mul_apply, ih, pow_succ']; rfl
    apply Submodule.linearMap_qext; refine LinearMap.ext fun f => ?_
    change (T_q_padic ^ d) (Submodule.Quotient.mk f) = Submodule.Quotient.mk f
    rw [hpow d f, hTp_d]; rfl
  have hbc_pow : ∀ {R L : Type} [CommRing R] [CommRing L] [Algebra R L]
      {M : Type} [AddCommGroup M] [Module R M] (T : M →ₗ[R] M),
      T ^ d = 1 → (T.baseChange L) ^ d = 1 := by
    intro R L _ _ _ M _ _ T hTd
    have hpow : ∀ n : ℕ, (T.baseChange L) ^ n = (T ^ n).baseChange L := by
      intro n; induction n with
      | zero =>
        refine LinearMap.ext fun z => ?_
        induction z using TensorProduct.inductionOn with
        | tmul a v => simp
        | add x y hx hy => rw [map_add, map_add, hx, hy]
      | succ n ih =>
        rw [pow_succ', pow_succ', ih]
        refine LinearMap.ext fun z => ?_
        induction z using TensorProduct.inductionOn with
        | tmul a v => simp [Module.End.mul_apply]
        | add x y hx hy => rw [map_add, map_add, hx, hy]
    rw [hpow d, hTd]
    refine LinearMap.ext fun z => ?_
    induction z using TensorProduct.inductionOn with
    | tmul a v => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  -- Step 2: Integer permutation matrix gives equal eigenspace dim on `S → -`!
  let T_int : (S → ℤ) →ₗ[ℤ] (S → ℤ) :=
    { toFun := fun f y => f (σ y), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let M_int : Matrix S S ℤ := LinearMap.toMatrix (Pi.basisFun ℤ S) (Pi.basisFun ℤ S) T_int
  let P_int : ℤ[X] := M_int.charpoly
  have hP_monic : P_int.Monic := Matrix.charpoly_monic M_int
  have hmat_ring : ∀ {R : Type} [CommRing R] (T : (S → R) →ₗ[R] (S → R))
      (hT : ∀ f y, T f y = f (σ y)),
      T.charpoly = P_int.map (Int.castRingHom R) := by
    intro R _ T hT
    rw [← LinearMap.charpoly_toMatrix T (Pi.basisFun R S), ← Matrix.charpoly_map]
    congr 1; ext i j
    dsimp only [M_int]
    rw [Matrix.map_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
    simp only [Pi.basisFun_repr, Pi.basisFun_apply, hT, T_int, LinearMap.coe_mk, AddHom.coe_mk,
      Pi.single_apply]
    split_ifs <;> simp
  have hfull_eq : Module.finrank k (LinearMap.ker (T_mod3.baseChange k - ω₁ • LinearMap.id)) =
      Module.finrank K_big (LinearMap.ker (T_padic.baseChange K_big - ω₂ • LinearMap.id)) := by
    refine finrank_ker_sub_smul_eq_of_int_charpoly hd (algebraMap (ZMod 3) k)
      (algebraMap ℚ_[3] K_big) hd_k hd_big hP_monic (T_mod3.baseChange k)
      (T_padic.baseChange K_big) (hbc_pow T_mod3 hTm_d) (hbc_pow T_padic hTp_d) ?_ ?_ hω₁ hω₂
    · rw [LinearMap.charpoly_baseChange, hmat_ring T_mod3 (fun _ _ => rfl), Polynomial.map_map]
      exact congrArg (fun φ => P_int.map φ) (RingHom.ext_int _ _)
    · rw [LinearMap.charpoly_baseChange, hmat_ring T_padic (fun _ _ => rfl), Polynomial.map_map]
      exact congrArg (fun φ => P_int.map φ) (RingHom.ext_int _ _)
  -- Step 3: Exactness of `0 → L → (L ⊗ (S → R)) → (L ⊗ ((S → R) / const)) → 0` for `L = k` and `L = K_big`!
  have hses_eq : ∀ {R L : Type} [Field R] [Field L] [Algebra R L]
      (T : (S → R) →ₗ[R] (S → R)) (hT : ∀ f y, T f y = f (σ y)) (hTd : T ^ d = 1)
      (cMap : R →ₗ[R] (S → R)) (hc : ∀ c y, cMap c y = c)
      (Tq : ((S → R) ⧸ LinearMap.range cMap) →ₗ[R] ((S → R) ⧸ LinearMap.range cMap))
      (hTq : ∀ f, Tq (Submodule.Quotient.mk f) = Submodule.Quotient.mk (T f))
      (hTqd : Tq ^ d = 1) (hdL : (d : L) ≠ 0) (ω : L) (hω : IsPrimitiveRoot ω d),
      Module.finrank L (LinearMap.ker (T.baseChange L - ω • LinearMap.id)) =
        (if d = 1 then 1 else 0) +
          Module.finrank L (LinearMap.ker (Tq.baseChange L - ω • LinearMap.id)) := by
    intro R L _ _ _ T hT hTd cMap hc Tq hTq hTqd hdL ω hω
    let ω_u : Lˣ := (hω.isUnit hd.ne').unit
    have hω_d : ω_u ^ d = 1 := Units.ext (by simp [Units.val_pow_eq_pow_val, ω_u, hω.pow_eq_one])
    have hc_inj : Function.Injective cMap := fun a b hab => by
      have := congrFun hab (Classical.arbitrary S)
      rwa [hc, hc] at this
    let fL : (L ⊗[R] R) →ₗ[L] (L ⊗[R] (S → R)) := cMap.baseChange L
    let gL : (L ⊗[R] (S → R)) →ₗ[L] (L ⊗[R] ((S → R) ⧸ LinearMap.range cMap)) :=
      (LinearMap.range cMap).mkQ.baseChange L
    have hfL_inj : Function.Injective fL := by
      have : Module.Flat R L := Module.Flat.of_free
      exact Module.Flat.lTensor_preserves_injective_linearMap cMap hc_inj
    have hgL_surj : Function.Surjective gL := LinearMap.lTensor_surjective L (Submodule.mkQ_surjective _)
    have hexL : LinearMap.range fL = LinearMap.ker gL := by
      have hexR : Function.Exact cMap (LinearMap.range cMap).mkQ :=
        LinearMap.exact_iff.mpr (Submodule.ker_mkQ (LinearMap.range cMap))
      have hex_lT : LinearMap.range (LinearMap.lTensor L cMap) =
          LinearMap.ker (LinearMap.lTensor L (LinearMap.range cMap).mkQ) :=
        (LinearMap.exact_iff.mp (lTensor_exact L hexR (Submodule.mkQ_surjective _))).symm
      ext z
      exact SetLike.ext_iff.mp hex_lT z
    have hfT : fL ∘ₗ (LinearMap.id : (L ⊗[R] R) →ₗ[L] (L ⊗[R] R)) = (T.baseChange L) ∘ₗ fL := by
      refine LinearMap.ext fun z => ?_
      induction z using TensorProduct.inductionOn with
      | tmul a r =>
        simp only [fL, LinearMap.comp_apply, LinearMap.id_apply, LinearMap.baseChange_tmul]
        congr 1; ext y; rw [hT, hc, hc]
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    have hgT : gL ∘ₗ (T.baseChange L) = (Tq.baseChange L) ∘ₗ gL := by
      refine LinearMap.ext fun z => ?_
      induction z using TensorProduct.inductionOn with
      | tmul a f =>
        simp only [gL, LinearMap.comp_apply, LinearMap.baseChange_tmul]
        congr 1; exact (hTq f).symm
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    have hsplit := finrank_ker_sub_smul_of_equivariant_shortExact fL gL hfL_inj hgL_surj hexL
      LinearMap.id (T.baseChange L) (Tq.baseChange L) hfT hgT d hdL
      (hbc_pow T hTd) (hbc_pow Tq hTqd) ω_u hω_d
    have hconst_dim : Module.finrank L (LinearMap.ker ((LinearMap.id : (L ⊗[R] R) →ₗ[L] (L ⊗[R] R)) -
        (ω_u : L) • LinearMap.id)) = if d = 1 then 1 else 0 := by
      have hω1_iff : (ω_u : L) = 1 ↔ d = 1 := by
        change ω = 1 ↔ d = 1
        constructor
        · intro h1; exact Nat.dvd_one.mp (hω.dvd_of_pow_eq_one 1 (by simpa using h1))
        · intro hd1; subst hd1; simpa using hω.pow_eq_one
      have hdim1 : Module.finrank L (L ⊗[R] R) = 1 := by
        rw [(TensorProduct.AlgebraTensorModule.rid R L L).finrank_eq, Module.finrank_self]
      by_cases hd1 : d = 1
      · rw [ite_eq_left_iff.mpr (fun h => absurd hd1 h), hω1_iff.mpr hd1, one_smul, sub_self,
          LinearMap.ker_zero, finrank_top, hdim1]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hd1)]
        have hne : (1 : L) - (ω_u : L) ≠ 0 := sub_ne_zero.mpr (Ne.symm (mt hω1_iff.mp hd1))
        have hker : LinearMap.ker ((LinearMap.id : (L ⊗[R] R) →ₗ[L] (L ⊗[R] R)) -
            (ω_u : L) • LinearMap.id) = ⊥ := by
          ext v; simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
            LinearMap.smul_apply, Submodule.mem_bot]
          have hsub : v - (ω_u : L) • v = ((1 : L) - (ω_u : L)) • v := by rw [sub_smul, one_smul]
          rw [hsub, smul_eq_zero]
          exact ⟨fun h => h.resolve_left hne, fun hv => Or.inr hv⟩
        rw [hker, finrank_bot]
    rw [hconst_dim] at hsplit
    exact hsplit
  have h1 := hses_eq T_mod3 (fun _ _ => rfl) hTm_d (constPointMapMod3 S) (fun _ _ => rfl)
    T_q_mod3 (fun _ => rfl) hTqm_d hd_k ω₁ hω₁
  have h2 := hses_eq T_padic (fun _ _ => rfl) hTp_d constPadic (fun _ _ => rfl)
    T_q_padic (fun _ => rfl) hTqp_d hd_big ω₂ hω₂
  refine ⟨hTqm_d, ?_⟩
  dsimp only [K_big] at h2 hfull_eq
  omega

set_option maxHeartbeats 600000 in
/-- For any additive functor `F : EtaleModules (ZMod 3) U ⥤ ModuleCat.{1} (ZMod 3)`, the
`ZMod 3`-finrank of `F(D(Ind_J^H(μ)))` equals `finrank (ZMod 3) k` times the `k`-finrank of the
`μ(j₀)`-eigenspace of `(F(D(cosetRightShift))).baseChange k`. -/
private lemma descentSheaf_indFun_eigenspace_finrank
    {U : Scheme.{0}} {H : Type} [Group H] [Fintype H]
    (G : EtaleGaloisCovering U H)
    (F : EtaleModules.{0, 0} (ZMod 3) U ⥤ ModuleCat.{1} (ZMod 3))
    [F.Additive]
    (J : Subgroup H)
    {k : Type} [Field k] [Finite k] [CharP k 3]
    (μ : J →* kˣ)
    (j₀ : J) (d : ℕ) (_hd : 0 < d) (hd_k : (d : k) ≠ 0)
    (hprim : IsPrimitiveRoot (μ j₀ : k) d)
    (hj0_d : j₀ ^ d ∈ MonoidHom.ker μ)
    (hgen : ∀ j : J, ∃ (k' : MonoidHom.ker μ) (n : ℕ), j = k'.1 * j₀ ^ n)
    (hnorm : ∀ h : H, h ∈ (MonoidHom.ker μ).map J.subtype ↔
      j₀.1 * h * j₀.1⁻¹ ∈ (MonoidHom.ker μ).map J.subtype) :
    letI : Algebra (ZMod 3) k := ZMod.algebra k 3
    let K_sub : Subgroup H := (MonoidHom.ker μ).map J.subtype
    let N : Type 1 := ULift.{1} (Brauer.IndFun J (Brauer.ofOneDim k μ))
    letI : Module (ZMod 3) N := Module.compHom N (algebraMap (ZMod 3) k)
    let ρN : Representation (ZMod 3) H N :=
      { toFun := fun h =>
          { toFun := fun x => ULift.up (Brauer.indFun J (Brauer.ofOneDim k μ) h x.down)
            map_add' := fun _ _ => rfl
            map_smul' := fun r x => by
              apply ULift.ext
              exact map_smul (Brauer.indFun J (Brauer.ofOneDim k μ) h) (algebraMap (ZMod 3) k r) x.down }
        map_one' := by ext x g; change (Brauer.indFun J _ 1 x.down).1 g = x.down.1 g; rw [map_one]; rfl
        map_mul' := fun h₁ h₂ => by ext x g; change (Brauer.indFun J _ (h₁ * h₂) x.down).1 g = _; rw [map_mul]; rfl }
    let M_cos := ULift.{1} (H ⧸ K_sub → ZMod 3)
    let V := F.obj (descentSheafMod3 G M_cos (cosetMod3Rep K_sub))
    let T_V : V →ₗ[ZMod 3] V :=
      (F.map (G.descentSheafMap (ρ₁ := cosetMod3Rep K_sub) (ρ₂ := cosetMod3Rep K_sub)
        (cosetRightShift K_sub j₀.1 hnorm) (cosetRightShift_equivariant K_sub j₀.1 hnorm))).hom
    Module.Finite (ZMod 3) V →
    T_V ^ d = 1 →
    Module.Finite (ZMod 3) (F.obj (descentSheafMod3 G N ρN)) ∧
    Module.finrank (ZMod 3) (F.obj (descentSheafMod3 G N ρN)) =
      Module.finrank (ZMod 3) k *
        Module.finrank k (LinearMap.ker (T_V.baseChange k - (μ j₀ : k) • LinearMap.id)) := by
  let _ : Algebra (ZMod 3) k := ZMod.algebra k 3
  intro K_sub N ρN M_cos V T_V hFinV hTV_d
  let _ : Module (ZMod 3) N := Module.compHom N (algebraMap (ZMod 3) k)
  have hFinK : Module.Finite (ZMod 3) k := Module.Finite.of_finite
  let r_k : ℕ := Module.finrank (ZMod 3) k
  let b_k : Module.Basis (Fin r_k) (ZMod 3) k := Module.finBasis (ZMod 3) k
  let M_k : Type 1 := ULift.{1} (H ⧸ K_sub → k)
  let _ : Module (ZMod 3) M_k := Module.compHom M_k (algebraMap (ZMod 3) k)
  let ρ_k : Representation (ZMod 3) H M_k :=
    { toFun := fun h =>
        { toFun := fun f => ULift.up fun q => f.down (h⁻¹ • q)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_one' := by ext f q; change f.down ((1 : H)⁻¹ • q) = f.down q; rw [inv_one, one_smul]
      map_mul' := fun h₁ h₂ => by
        ext f q; change f.down ((h₁ * h₂)⁻¹ • q) = f.down (h₂⁻¹ • (h₁⁻¹ • q)); rw [mul_inv_rev, mul_smul] }
  let T_k : M_k →ₗ[k] M_k :=
    { toFun := fun f => ULift.up (Quotient.lift (fun g : H => f.down (QuotientGroup.mk (g * j₀.1⁻¹)))
        (fun g₁ g₂ hrel => by
          apply congrArg f.down
          have hrel' : g₁⁻¹ * g₂ ∈ K_sub := (QuotientGroup.leftRel_apply (s := K_sub)).mp hrel
          rw [QuotientGroup.eq]
          have hconj : (g₁ * j₀.1⁻¹)⁻¹ * (g₂ * j₀.1⁻¹) = j₀.1 * (g₁⁻¹ * g₂) * j₀.1⁻¹ := by group
          rw [hconj]; exact (hnorm _).mp hrel'))
      map_add' := fun _ _ => by
        apply ULift.ext; funext q; induction q using QuotientGroup.induction_on with | H g => rfl
      map_smul' := fun _ _ => by
        apply ULift.ext; funext q; induction q using QuotientGroup.induction_on with | H g => rfl }
  have hTk_pow : ∀ (n : ℕ) (f : M_k) (g : H),
      ((T_k ^ n) f).down (QuotientGroup.mk g) = f.down (QuotientGroup.mk (g * (j₀.1⁻¹) ^ n)) := by
    intro n; induction n with
    | zero => intro f g; simp
    | succ n ih =>
      intro f g; rw [pow_succ', Module.End.mul_apply, pow_succ']
      change ((T_k ^ n) f).down (QuotientGroup.mk (g * j₀.1⁻¹)) = _
      rw [ih, mul_assoc]
  have hTk_d : T_k ^ d = 1 := by
    ext f q
    induction q using QuotientGroup.induction_on with | H g =>
    rw [hTk_pow d f g]
    apply congrArg f.down
    rw [QuotientGroup.eq]
    have hmem : (j₀.1⁻¹) ^ d ∈ K_sub := by
      have hd_mem : j₀.1 ^ d ∈ K_sub := Subgroup.mem_map.mpr ⟨j₀ ^ d, hj0_d, by simp⟩
      rw [inv_pow]; exact K_sub.inv_mem hd_mem
    have hsimp : (g * (j₀.1⁻¹) ^ d)⁻¹ * g = ((j₀.1⁻¹) ^ d)⁻¹ := by group
    rw [hsimp]; exact K_sub.inv_mem hmem
  let α : kˣ := μ j₀
  have hαd : α ^ d = 1 := Units.ext (by simp [Units.val_pow_eq_pow_val, α, hprim.pow_eq_one])
  let P_k : M_k →ₗ[k] M_k :=
    (d : k)⁻¹ • ∑ t : Fin d, (((α⁻¹ : kˣ) ^ (t : ℕ) : kˣ) : k) • (T_k ^ (t : ℕ))
  obtain ⟨_, hTk_Pk, _, hPk_fix⟩ := eigenspace_projector_properties T_k d hd_k hTk_d α hαd
  let ι_N : N →ₗ[ZMod 3] M_k :=
    { toFun := fun x => ULift.up (Quotient.lift x.down.1 (fun g₁ g₂ hrel => by
        have hrel' : g₁⁻¹ * g₂ ∈ K_sub := (QuotientGroup.leftRel_apply (s := K_sub)).mp hrel
        obtain ⟨k', hk', hk'_eq⟩ := Subgroup.mem_map.mp hrel'
        have hg₂ : g₂ = g₁ * (k' : H) := by
          change (k' : H) = g₁⁻¹ * g₂ at hk'_eq
          rw [hk'_eq]; group
        rw [hg₂, x.down.2 g₁ k']
        change x.down.1 g₁ = ((μ k'⁻¹ : kˣ) : k) * x.down.1 g₁
        rw [map_inv, MonoidHom.mem_ker.mp hk', inv_one, Units.val_one, one_mul]))
      map_add' := fun _ _ => by
        apply ULift.ext; funext q; induction q using QuotientGroup.induction_on with | H g => rfl
      map_smul' := fun _ _ => by
        apply ULift.ext; funext q; induction q using QuotientGroup.induction_on with | H g => rfl }
  have hιN_eig : ∀ x : N, T_k (ι_N x) = (α : k) • ι_N x := by
    intro x; apply ULift.ext; funext q
    induction q using QuotientGroup.induction_on with | H g =>
    change x.down.1 (g * j₀.1⁻¹) = (α : k) * x.down.1 g
    simpa [Brauer.ofOneDim, α] using x.down.2 g j₀⁻¹
  let π_N : M_k →ₗ[ZMod 3] N :=
    { toFun := fun f => ULift.up ⟨fun g => (P_k f).down (QuotientGroup.mk g), fun g j => by
        obtain ⟨k', n, rfl⟩ := hgen j
        have hmul : g * ((k'.1 : J) * j₀ ^ n : J).1 =
            (g * j₀.1 ^ n) * ((j₀⁻¹ ^ n * k'.1 * j₀ ^ n : J) : H) := by
          simp only [Subgroup.coe_mul, InvMemClass.coe_inv, Subgroup.coe_pow]; group
        have hconj : (j₀⁻¹ ^ n * k'.1 * j₀ ^ n : J) ∈ MonoidHom.ker μ := by
          rw [MonoidHom.mem_ker, map_mul, map_mul, map_pow, map_pow, map_inv,
            MonoidHom.mem_ker.mp k'.2, mul_one, inv_pow, inv_mul_cancel]
        have hq_eq : (QuotientGroup.mk (g * ((k'.1 * j₀ ^ n : J) : H)) : H ⧸ K_sub) =
            QuotientGroup.mk (g * j₀.1 ^ n) := by
          rw [hmul, QuotientGroup.eq]
          have : (g * j₀.1 ^ n * ((j₀⁻¹ ^ n * k'.1 * j₀ ^ n : J) : H))⁻¹ * (g * j₀.1 ^ n) =
              ((j₀⁻¹ ^ n * k'.1 * j₀ ^ n : J) : H)⁻¹ := by group
          rw [this]; exact K_sub.inv_mem (Subgroup.mem_map.mpr ⟨_, hconj, rfl⟩)
        change (P_k f).down (QuotientGroup.mk (g * ((k'.1 * j₀ ^ n : J) : H))) = _
        rw [hq_eq]
        have hTk_pf : T_k (P_k f) = (α : k) • P_k f := LinearMap.congr_fun hTk_Pk f
        have hinv_step : ∀ m : ℕ, ∀ x : H,
            (P_k f).down (QuotientGroup.mk (x * j₀.1 ^ m)) =
              ((α : k)⁻¹ ^ m) * (P_k f).down (QuotientGroup.mk x) := by
          intro m; induction m with
          | zero => intro x; simp
          | succ m ih =>
            intro x
            have h1 := congrArg (fun u : M_k => u.down (QuotientGroup.mk (x * j₀.1 ^ (m + 1)))) hTk_pf
            change (P_k f).down (QuotientGroup.mk (x * j₀.1 ^ (m + 1) * j₀.1⁻¹)) =
              (α : k) * (P_k f).down (QuotientGroup.mk (x * j₀.1 ^ (m + 1))) at h1
            have hmul1 : x * j₀.1 ^ (m + 1) * j₀.1⁻¹ = x * j₀.1 ^ m := by
              rw [pow_succ, mul_assoc, mul_inv_cancel_right]
            rw [hmul1, ih x] at h1
            apply mul_left_cancel₀ α.ne_zero
            rw [← h1, ← mul_assoc, pow_succ', ← mul_assoc, mul_inv_cancel₀ α.ne_zero, one_mul]
        rw [hinv_step n g]
        change (α : k)⁻¹ ^ n * (P_k f).down (QuotientGroup.mk g) =
          ((μ (k'.1 * j₀ ^ n)⁻¹ : kˣ) : k) * (P_k f).down (QuotientGroup.mk g)
        rw [map_inv, map_mul, MonoidHom.mem_ker.mp k'.2, one_mul, map_pow, Units.val_inv_eq_inv_val,
          Units.val_pow_eq_pow_val, inv_pow]⟩
      map_add' := fun f₁ f₂ => by apply ULift.ext; ext g; change (P_k (f₁ + f₂)).down _ = _; rw [map_add]; rfl
      map_smul' := fun r f => by
        apply ULift.ext; ext g
        change (P_k ((algebraMap (ZMod 3) k r) • f)).down _ = (algebraMap (ZMod 3) k r) * (P_k f).down _
        rw [map_smul]; rfl }
  have hπ_ι : π_N.comp ι_N = LinearMap.id := by
    ext x g
    change (P_k (ι_N x)).down (QuotientGroup.mk g) = x.down.1 g
    rw [hPk_fix (ι_N x) (hιN_eig x)]; rfl
  have hι_π : ι_N.comp π_N = P_k.restrictScalars (ZMod 3) := by
    ext f q; induction q using QuotientGroup.induction_on with | H g => rfl
  have hι_eq : ∀ h x, ι_N (ρN h x) = ρ_k h (ι_N x) := fun h x => by
    apply ULift.ext; funext q; induction q using QuotientGroup.induction_on with | H g => rfl
  have hTk_eq : ∀ h f, (T_k.restrictScalars (ZMod 3)) (ρ_k h f) =
      ρ_k h ((T_k.restrictScalars (ZMod 3)) f) := fun h f => by
    apply ULift.ext; funext q
    induction q using QuotientGroup.induction_on with | H g =>
    change f.down (QuotientGroup.mk (h⁻¹ * (g * j₀.1⁻¹))) = f.down (QuotientGroup.mk ((h⁻¹ * g) * j₀.1⁻¹))
    rw [mul_assoc]
  have hTk_r_eq : ∀ (r : ℕ) (h : H) (f : M_k),
      ((T_k ^ r).restrictScalars (ZMod 3)) (ρ_k h f) = ρ_k h (((T_k ^ r).restrictScalars (ZMod 3)) f) := by
    intro r h f; induction r with
    | zero => rfl
    | succ r ih =>
      change (T_k ^ (r + 1)) (ρ_k h f) = ρ_k h ((T_k ^ (r + 1)) f)
      rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply]
      exact (congrArg T_k ih).trans (hTk_eq h _)
  have hPk_eq : ∀ h f, (P_k.restrictScalars (ZMod 3)) (ρ_k h f) =
      ρ_k h ((P_k.restrictScalars (ZMod 3)) f) := fun h f => by
    change P_k (ρ_k h f) = ρ_k h (P_k f)
    simp only [P_k, LinearMap.smul_apply, LinearMap.sum_apply]
    have hsmul : ∀ (c : k) (u : M_k), ρ_k h (c • u) = c • ρ_k h u := fun _ _ => rfl
    rw [hsmul, map_sum]
    congr 1; refine Finset.sum_congr rfl fun t _ => ?_
    rw [hsmul]; exact congrArg (_ • ·) (hTk_r_eq (t : ℕ) h f)
  have hπ_eq : ∀ h f, π_N (ρ_k h f) = ρN h (π_N f) := fun h f => by
    apply ULift.ext; ext g
    change ((P_k.restrictScalars (ZMod 3)) (ρ_k h f)).down (QuotientGroup.mk g) =
      (P_k f).down (QuotientGroup.mk (h⁻¹ * g))
    rw [hPk_eq]; rfl
  let proj_k (i : Fin r_k) : M_k →ₗ[ZMod 3] M_cos :=
    { toFun := fun f => ULift.up fun q => b_k.repr (f.down q) i
      map_add' := fun x y => by
        apply ULift.ext; funext q
        change b_k.repr (x.down q + y.down q) i = b_k.repr (x.down q) i + b_k.repr (y.down q) i
        exact congrArg (fun u => u i) (map_add b_k.repr (x.down q) (y.down q))
      map_smul' := fun r f => by
        apply ULift.ext; funext q
        change b_k.repr (algebraMap (ZMod 3) k r * f.down q) i = r * b_k.repr (f.down q) i
        rw [← Algebra.smul_def, map_smul]; rfl }
  let inj_k (i : Fin r_k) : M_cos →ₗ[ZMod 3] M_k :=
    { toFun := fun f => ULift.up fun q => f.down q • b_k i
      map_add' := fun x y => by
        apply ULift.ext; funext q
        change (x.down q + y.down q) • b_k i = x.down q • b_k i + y.down q • b_k i
        exact add_smul _ _ _
      map_smul' := fun r f => by
        apply ULift.ext; funext q
        change (r * f.down q) • b_k i = algebraMap (ZMod 3) k r * (f.down q • b_k i)
        rw [← Algebra.smul_def, mul_smul] }
  have hproj_eq : ∀ i h f, proj_k i (ρ_k h f) = cosetMod3Rep K_sub h (proj_k i f) := fun _ _ _ => rfl
  have hinj_eq : ∀ i h f, inj_k i (cosetMod3Rep K_sub h f) = ρ_k h (inj_k i f) := fun _ _ _ => rfl
  have hproj_inj : ∀ i j, (proj_k i).comp (inj_k j) = if i = j then LinearMap.id else 0 := by
    intro i j; ext f q
    change b_k.repr (f.down q • b_k j) i = _
    rw [map_smul, b_k.repr_self]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Finsupp.single_eq_of_ne hij]
  have hinj_proj_sum : ∑ i : Fin r_k, (inj_k i).comp (proj_k i) = LinearMap.id := by
    let ev_q (q : H ⧸ K_sub) : M_k →ₗ[ZMod 3] k :=
      { toFun := fun f => f.down q, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    refine LinearMap.ext fun f => ULift.ext (funext fun q => ?_)
    change ev_q q ((∑ i : Fin r_k, (inj_k i).comp (proj_k i)) f) = f.down q
    rw [LinearMap.sum_apply, map_sum]
    exact b_k.sum_repr (f.down q)
  let smul_k (c : k) : M_k →ₗ[ZMod 3] M_k :=
    { toFun := fun f => c • f
      map_add' := fun _ _ => smul_add c _ _
      map_smul' := fun r f => by
        change c • (algebraMap (ZMod 3) k r • f) = algebraMap (ZMod 3) k r • (c • f)
        rw [smul_comm] }
  have hsmul_eq : ∀ c h f, smul_k c (ρ_k h f) = ρ_k h (smul_k c f) := fun _ _ _ => rfl
  have hsmul_coord : ∀ (c : k) (i j : Fin r_k),
      (proj_k i).comp ((smul_k c).comp (inj_k j)) = (b_k.repr (c * b_k j) i) • LinearMap.id := by
    intro c i j; ext f q
    change b_k.repr (c * (f.down q • b_k j)) i = b_k.repr (c * b_k j) i * f.down q
    rw [Algebra.smul_def, ← mul_assoc, mul_comm c, mul_assoc, ← Algebra.smul_def, map_smul]
    simp [mul_comm]
  have hTk_coord : ∀ i : Fin r_k,
      (proj_k i).comp (T_k.restrictScalars (ZMod 3)) =
        (cosetRightShift K_sub j₀.1 hnorm).comp (proj_k i) := by
    intro i; ext f q; induction q using QuotientGroup.induction_on with | H g => rfl
  let M_F := F.obj (descentSheafMod3 G M_k ρ_k)
  let pF (i : Fin r_k) : M_F →ₗ[ZMod 3] V :=
    (F.map (G.descentSheafMap (ρ₁ := ρ_k) (ρ₂ := cosetMod3Rep K_sub) (proj_k i) (hproj_eq i))).hom
  let jF (i : Fin r_k) : V →ₗ[ZMod 3] M_F :=
    (F.map (G.descentSheafMap (ρ₁ := cosetMod3Rep K_sub) (ρ₂ := ρ_k) (inj_k i) (hinj_eq i))).hom
  have hpj_F : ∀ i j, (pF i).comp (jF j) = if i = j then LinearMap.id else 0 := by
    intro i j
    have heq : (pF i).comp (jF j) =
        (F.map (G.descentSheafMap ((proj_k i).comp (inj_k j))
          (fun h x => by rw [LinearMap.comp_apply, LinearMap.comp_apply, hinj_eq, hproj_eq]))).hom := by
      change (F.map _ ≫ F.map _).hom = _
      rw [← F.map_comp, G.descentSheafMap_comp]
    rw [heq]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      have h1 : G.descentSheafMap (ρ₁ := cosetMod3Rep K_sub) (ρ₂ := cosetMod3Rep K_sub)
          ((proj_k i).comp (inj_k i))
          (fun h x => by rw [LinearMap.comp_apply, LinearMap.comp_apply, hinj_eq, hproj_eq]) = 𝟙 _ := by
        apply Sheaf.hom_ext; ext W t; apply Subtype.ext; refine LocallyConstant.ext fun z => ?_
        exact LinearMap.congr_fun (by simpa using hproj_inj i i) (t.1 z)
      rw [h1, F.map_id]; rfl
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hij)]
      have h0 : G.descentSheafMap (ρ₁ := cosetMod3Rep K_sub) (ρ₂ := cosetMod3Rep K_sub)
          ((proj_k i).comp (inj_k j))
          (fun h x => by rw [LinearMap.comp_apply, LinearMap.comp_apply, hinj_eq, hproj_eq]) = 0 := by
        apply Sheaf.hom_ext; ext W t; apply Subtype.ext; refine LocallyConstant.ext fun z => ?_
        exact LinearMap.congr_fun (by simpa [hij] using hproj_inj i j) (t.1 z)
      rw [h0, F.map_zero]; rfl
  have hsum_F : ∑ i : Fin r_k, (jF i).comp (pF i) = LinearMap.id := by
    have hcomp_eq : ∀ i h x, ((inj_k i).comp (proj_k i)) (ρ_k h x) =
        ρ_k h (((inj_k i).comp (proj_k i)) x) := fun i h x => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hproj_eq, hinj_eq]
    have hterm : ∀ i : Fin r_k, (jF i).comp (pF i) =
        (F.map (G.descentSheafMap ((inj_k i).comp (proj_k i)) (hcomp_eq i))).hom := fun i => by
      change (F.map _ ≫ F.map _).hom = _
      rw [← F.map_comp, G.descentSheafMap_comp]
    simp_rw [hterm]
    have hsum_map : (∑ i : Fin r_k, (F.map (G.descentSheafMap ((inj_k i).comp (proj_k i)) (hcomp_eq i))).hom) =
        (F.map (∑ i : Fin r_k, G.descentSheafMap ((inj_k i).comp (proj_k i)) (hcomp_eq i))).hom := by
      rw [Functor.map_sum, ModuleCat.hom_sum]
    rw [hsum_map, ← descentSheafMap_sum G Finset.univ (fun i => (inj_k i).comp (proj_k i)) hcomp_eq]
    have h1 : G.descentSheafMap (ρ₁ := ρ_k) (ρ₂ := ρ_k)
        (∑ i : Fin r_k, (inj_k i).comp (proj_k i))
        (fun h x => by
          rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
          exact Finset.sum_congr rfl fun i _ => hcomp_eq i h x) = 𝟙 _ := by
      apply Sheaf.hom_ext; ext W t; apply Subtype.ext; refine LocallyConstant.ext fun z => ?_
      exact LinearMap.congr_fun hinj_proj_sum (t.1 z)
    rw [h1, F.map_id]; rfl
  let eMV : M_F ≃ₗ[ZMod 3] (k ⊗[ZMod 3] V) :=
    { toFun := fun x => ∑ i : Fin r_k, b_k i ⊗ₜ[ZMod 3] pF i x
      map_add' := fun x y => by simp [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
      map_smul' := fun r x => by simp [map_smul, TensorProduct.tmul_smul, Finset.smul_sum]
      invFun := TensorProduct.lift
        { toFun := fun c => ∑ i : Fin r_k, (b_k.repr c i) • jF i
          map_add' := fun c₁ c₂ => by
            ext v
            simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.add_apply, map_add,
              Finsupp.add_apply, add_smul, Finset.sum_add_distrib]
          map_smul' := fun r c => by
            ext v
            simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_smul, Finsupp.smul_apply,
              smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
      left_inv := fun x => by
        simp only [map_sum, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.sum_apply, LinearMap.smul_apply, b_k.repr_self]
        have hterm : ∀ i : Fin r_k,
            ∑ j : Fin r_k, (Finsupp.single i (1 : ZMod 3)) j • jF j (pF i x) = jF i (pF i x) := fun i => by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [Finsupp.single_eq_of_ne hji]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        simp_rw [hterm]
        simpa [LinearMap.sum_apply, LinearMap.comp_apply] using LinearMap.congr_fun hsum_F x
      right_inv := fun z => by
        induction z using TensorProduct.inductionOn with
        | tmul c v =>
          simp only [TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply,
            LinearMap.smul_apply, map_sum, map_smul]
          have hterm : ∀ i : Fin r_k,
              ∑ j : Fin r_k, b_k.repr c j • pF i (jF j v) = b_k.repr c i • v := fun i => by
            rw [Finset.sum_eq_single i]
            · have h := LinearMap.congr_fun (hpj_F i i) v
              simpa [LinearMap.comp_apply] using congrArg (b_k.repr c i • ·) h
            · intro j _ hji
              have h := LinearMap.congr_fun (hpj_F i j) v
              have hij : i ≠ j := Ne.symm hji
              simp only [LinearMap.comp_apply, ite_eq_right_iff.mpr (fun h' => absurd h' hij),
                LinearMap.zero_apply] at h
              rw [h, smul_zero]
            · intro hi; exact absurd (Finset.mem_univ i) hi
          simp_rw [hterm, ← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul, b_k.sum_repr]
        | add x y hx hy =>
          simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
          exact congrArg₂ (· + ·) hx hy }
  have heMV_smul : ∀ (c : k) (x : M_F),
      eMV ((F.map (G.descentSheafMap (ρ₁ := ρ_k) (ρ₂ := ρ_k) (smul_k c) (hsmul_eq c))).hom x) =
        c • eMV x := by
    intro c x
    have hx : x = ∑ j : Fin r_k, jF j (pF j x) :=
      Eq.symm (by simpa [LinearMap.sum_apply, LinearMap.comp_apply] using LinearMap.congr_fun hsum_F x)
    have hcomp_ij : ∀ i j : Fin r_k,
        pF i ((F.map (G.descentSheafMap (smul_k c) (hsmul_eq c))).hom (jF j (pF j x))) =
          b_k.repr (c * b_k j) i • pF j x := fun i j => by
      change (F.map (G.descentSheafMap (inj_k j) (hinj_eq j)) ≫
        F.map (G.descentSheafMap (smul_k c) (hsmul_eq c)) ≫
        F.map (G.descentSheafMap (proj_k i) (hproj_eq i))).hom (pF j x) = _
      rw [← F.map_comp, ← F.map_comp, ← Category.assoc, G.descentSheafMap_comp, G.descentSheafMap_comp]
      have hcomp_eq : ∀ h v, ((proj_k i).comp ((smul_k c).comp (inj_k j))) (cosetMod3Rep K_sub h v) =
          cosetMod3Rep K_sub h (((proj_k i).comp ((smul_k c).comp (inj_k j))) v) := fun h v => by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
          hinj_eq, hsmul_eq, hproj_eq]
      have h1 : G.descentSheafMap (ρ₁ := cosetMod3Rep K_sub) (ρ₂ := cosetMod3Rep K_sub)
          ((proj_k i).comp ((smul_k c).comp (inj_k j))) hcomp_eq =
          (b_k.repr (c * b_k j) i).val • 𝟙 _ := by
        apply Sheaf.hom_ext; ext W t; apply Subtype.ext; refine LocallyConstant.ext fun z => ?_
        change (proj_k i) ((smul_k c) ((inj_k j) (t.1 z))) = (b_k.repr (c * b_k j) i).val • t.1 z
        rw [← Nat.cast_smul_eq_nsmul (ZMod 3), ZMod.natCast_zmod_val]
        exact LinearMap.congr_fun (hsmul_coord c i j) (t.1 z)
      rw [h1, Functor.map_nsmul, F.map_id]
      change ((b_k.repr (c * b_k j) i).val • (LinearMap.id : V →ₗ[ZMod 3] V)) (pF j x) = _
      rw [LinearMap.smul_apply, LinearMap.id_apply, ← Nat.cast_smul_eq_nsmul (ZMod 3),
        ZMod.natCast_zmod_val]
    change ∑ i : Fin r_k, b_k i ⊗ₜ[ZMod 3]
        pF i ((F.map (G.descentSheafMap (smul_k c) (hsmul_eq c))).hom x) =
      c • ∑ j : Fin r_k, b_k j ⊗ₜ[ZMod 3] pF j x
    conv_lhs => rw [hx]
    simp_rw [map_sum, hcomp_ij, TensorProduct.tmul_sum, ← TensorProduct.smul_tmul]
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← TensorProduct.sum_tmul, b_k.sum_repr, TensorProduct.smul_tmul']
    rfl
  have heMV_Tk : ∀ x : M_F,
      eMV ((F.map (G.descentSheafMap (ρ₁ := ρ_k) (ρ₂ := ρ_k)
          (T_k.restrictScalars (ZMod 3)) hTk_eq)).hom x) =
        (T_V.baseChange k) (eMV x) := by
    intro x
    change ∑ i : Fin r_k, b_k i ⊗ₜ[ZMod 3]
        pF i ((F.map (G.descentSheafMap (T_k.restrictScalars (ZMod 3)) hTk_eq)).hom x) =
      (T_V.baseChange k) (∑ i : Fin r_k, b_k i ⊗ₜ[ZMod 3] pF i x)
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.baseChange_tmul]
    congr 1
    change (F.map (G.descentSheafMap (T_k.restrictScalars (ZMod 3)) hTk_eq) ≫
      F.map (G.descentSheafMap (proj_k i) (hproj_eq i))).hom x =
      (F.map (G.descentSheafMap (proj_k i) (hproj_eq i)) ≫
      F.map (G.descentSheafMap (cosetRightShift K_sub j₀.1 hnorm) _)).hom x
    rw [← F.map_comp, ← F.map_comp, G.descentSheafMap_comp, G.descentSheafMap_comp]
    have hsheaf_eq :
        G.descentSheafMap ((proj_k i).comp (T_k.restrictScalars (ZMod 3)))
          (fun h v => by rw [LinearMap.comp_apply, LinearMap.comp_apply, hTk_eq, hproj_eq]) =
        G.descentSheafMap ((cosetRightShift K_sub j₀.1 hnorm).comp (proj_k i))
          (fun h v => by rw [LinearMap.comp_apply, LinearMap.comp_apply, hproj_eq, cosetRightShift_equivariant]) := by
      apply Sheaf.hom_ext; ext W t; apply Subtype.ext; refine LocallyConstant.ext fun z => ?_
      exact LinearMap.congr_fun (hTk_coord i) (t.1 z)
    rw [hsheaf_eq]
  let T_Vk : (k ⊗[ZMod 3] V) →ₗ[k] (k ⊗[ZMod 3] V) := T_V.baseChange k
  let P_V : (k ⊗[ZMod 3] V) →ₗ[k] (k ⊗[ZMod 3] V) :=
    (d : k)⁻¹ • ∑ t : Fin d, (((α⁻¹ : kˣ) ^ (t : ℕ) : kˣ) : k) • (T_Vk ^ (t : ℕ))
  have heMV_Pk : ∀ x : M_F,
      eMV ((F.map (G.descentSheafMap (ρ₁ := ρ_k) (ρ₂ := ρ_k)
          (P_k.restrictScalars (ZMod 3)) hPk_eq)).hom x) = P_V (eMV x) := by
    intro x
    have hPk_decomp : P_k.restrictScalars (ZMod 3) =
        (smul_k (d : k)⁻¹).comp (∑ t : Fin d,
          (smul_k (((α⁻¹ : kˣ) ^ (t : ℕ) : kˣ) : k)).comp
            ((T_k ^ (t : ℕ)).restrictScalars (ZMod 3))) := by
      ext f q; simp [P_k, smul_k]
    have hTk_r_eMV : ∀ (r : ℕ) (y : M_F),
        eMV ((F.map (G.descentSheafMap ((T_k ^ r).restrictScalars (ZMod 3)) (hTk_r_eq r))).hom y) =
          (T_Vk ^ r) (eMV y) := by
      intro r; induction r with
      | zero =>
        intro y
        have h1 : G.descentSheafMap ((T_k ^ 0).restrictScalars (ZMod 3)) (hTk_r_eq 0) = 𝟙 _ := by
          apply Sheaf.hom_ext; ext W t; apply Subtype.ext; refine LocallyConstant.ext fun z => ?_; rfl
        rw [h1, F.map_id]; simp
      | succ r ih =>
        intro y
        have hcomp : G.descentSheafMap ((T_k ^ (r + 1)).restrictScalars (ZMod 3)) (hTk_r_eq (r + 1)) =
            G.descentSheafMap ((T_k ^ r).restrictScalars (ZMod 3)) (hTk_r_eq r) ≫
            G.descentSheafMap (T_k.restrictScalars (ZMod 3)) hTk_eq := by
          rw [G.descentSheafMap_comp]
          apply Sheaf.hom_ext; ext W t; apply Subtype.ext; refine LocallyConstant.ext fun z => ?_
          change (T_k ^ (r + 1)) (t.1 z) = T_k ((T_k ^ r) (t.1 z))
          rw [pow_succ', Module.End.mul_apply]
        rw [hcomp, F.map_comp]
        change eMV ((F.map (G.descentSheafMap (T_k.restrictScalars (ZMod 3)) hTk_eq)).hom
          ((F.map (G.descentSheafMap ((T_k ^ r).restrictScalars (ZMod 3)) (hTk_r_eq r))).hom y)) = _
        rw [heMV_Tk, ih, pow_succ', Module.End.mul_apply]
    have hterm_eq : ∀ (t : Fin d) (h : H) (f : M_k),
        ((smul_k (((α⁻¹ : kˣ) ^ (t : ℕ) : kˣ) : k)).comp
          ((T_k ^ (t : ℕ)).restrictScalars (ZMod 3))) (ρ_k h f) =
        ρ_k h (((smul_k (((α⁻¹ : kˣ) ^ (t : ℕ) : kˣ) : k)).comp
          ((T_k ^ (t : ℕ)).restrictScalars (ZMod 3))) f) := fun t h f => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hTk_r_eq, hsmul_eq]
    let term_ds (t : Fin d) :
        descentSheafMod3 G M_k ρ_k ⟶ descentSheafMod3 G M_k ρ_k :=
      G.descentSheafMap ((T_k ^ (t : ℕ)).restrictScalars (ZMod 3)) (hTk_r_eq (t : ℕ)) ≫
        G.descentSheafMap (smul_k (((α⁻¹ : kˣ) ^ (t : ℕ) : kˣ) : k))
          (hsmul_eq (((α⁻¹ : kˣ) ^ (t : ℕ) : kˣ) : k))
    let sum_ds : descentSheafMod3 G M_k ρ_k ⟶ descentSheafMod3 G M_k ρ_k :=
      ∑ t : Fin d, term_ds t
    have hds_Pk : G.descentSheafMap (P_k.restrictScalars (ZMod 3)) hPk_eq =
        sum_ds ≫ G.descentSheafMap (smul_k (d : k)⁻¹) (hsmul_eq (d : k)⁻¹) := by
      have hterm : ∀ t : Fin d,
          term_ds t = G.descentSheafMap ((smul_k (((α⁻¹ : kˣ) ^ (t : ℕ) : kˣ) : k)).comp
            ((T_k ^ (t : ℕ)).restrictScalars (ZMod 3))) (hterm_eq t) :=
        fun t => G.descentSheafMap_comp _ _ _ _
      dsimp only [sum_ds]
      simp_rw [hterm]
      rw [← descentSheafMap_sum G Finset.univ _ hterm_eq, G.descentSheafMap_comp]
      apply Sheaf.hom_ext; ext W t; apply Subtype.ext; refine LocallyConstant.ext fun z => ?_
      exact LinearMap.congr_fun hPk_decomp (t.1 z)
    rw [hds_Pk, F.map_comp]
    change eMV ((F.map (G.descentSheafMap (smul_k (d : k)⁻¹) (hsmul_eq (d : k)⁻¹))).hom
      ((F.map sum_ds).hom x)) = _
    rw [heMV_smul]
    have hsum_F_apply : (F.map sum_ds).hom x = ∑ t : Fin d, (F.map (term_ds t)).hom x := by
      have hmap : F.map sum_ds = ∑ t : Fin d, F.map (term_ds t) := F.map_sum _ _
      rw [hmap, ModuleCat.hom_sum, LinearMap.sum_apply]
    rw [hsum_F_apply, map_sum]
    simp only [P_V, LinearMap.smul_apply, LinearMap.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    dsimp only [term_ds]
    rw [F.map_comp]
    change eMV ((F.map (G.descentSheafMap (smul_k (((α⁻¹ : kˣ) ^ (t : ℕ) : kˣ) : k)) _)).hom
      ((F.map (G.descentSheafMap ((T_k ^ (t : ℕ)).restrictScalars (ZMod 3)) (hTk_r_eq (t : ℕ)))).hom x)) = _
    rw [heMV_smul, hTk_r_eMV]
  have hTVk_d : T_Vk ^ d = 1 := by
    have hpow : ∀ n : ℕ, T_Vk ^ n = (T_V ^ n).baseChange k := by
      intro n; induction n with
      | zero =>
        refine LinearMap.ext fun z => ?_
        induction z using TensorProduct.inductionOn with
        | tmul c v => rw [pow_zero, pow_zero, Module.End.one_apply, LinearMap.baseChange_tmul, Module.End.one_apply]
        | add x y hx hy => rw [map_add, map_add, hx, hy]
      | succ n ih =>
        rw [pow_succ', pow_succ', ih]
        refine LinearMap.ext fun z => ?_
        induction z using TensorProduct.inductionOn with
        | tmul c v =>
          rw [Module.End.mul_apply, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
            LinearMap.baseChange_tmul, Module.End.mul_apply]
        | add x y hx hy => rw [map_add, map_add, hx, hy]
    rw [hpow d, hTV_d]
    refine LinearMap.ext fun z => ?_
    induction z using TensorProduct.inductionOn with
    | tmul c v => rw [LinearMap.baseChange_tmul, Module.End.one_apply, Module.End.one_apply]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  obtain ⟨_, _, hPV_range, hPV_fix⟩ := eigenspace_projector_properties T_Vk d hd_k hTVk_d α hαd
  let ι_F : F.obj (descentSheafMod3 G N ρN) →ₗ[ZMod 3] M_F :=
    (F.map (G.descentSheafMap (ρ₁ := ρN) (ρ₂ := ρ_k) ι_N hι_eq)).hom
  let π_F : M_F →ₗ[ZMod 3] F.obj (descentSheafMod3 G N ρN) :=
    (F.map (G.descentSheafMap (ρ₁ := ρ_k) (ρ₂ := ρN) π_N hπ_eq)).hom
  have hπF_ιF : π_F.comp ι_F = LinearMap.id := by
    change (F.map _ ≫ F.map _).hom = _
    rw [← F.map_comp, G.descentSheafMap_comp]
    have h1 : G.descentSheafMap (ρ₁ := ρN) (ρ₂ := ρN) (π_N.comp ι_N)
        (fun h x => by rw [LinearMap.comp_apply, LinearMap.comp_apply, hι_eq, hπ_eq]) = 𝟙 _ := by
      apply Sheaf.hom_ext; ext W t; apply Subtype.ext; refine LocallyConstant.ext fun z => ?_
      exact LinearMap.congr_fun hπ_ι (t.1 z)
    rw [h1, F.map_id]; rfl
  have hιF_πF : ι_F.comp π_F =
      (F.map (G.descentSheafMap (ρ₁ := ρ_k) (ρ₂ := ρ_k) (P_k.restrictScalars (ZMod 3)) hPk_eq)).hom := by
    change (F.map _ ≫ F.map _).hom = _
    rw [← F.map_comp, G.descentSheafMap_comp]
    refine congrArg (fun f => (F.map f).hom) ?_
    apply Sheaf.hom_ext; ext W t; apply Subtype.ext; refine LocallyConstant.ext fun z => ?_
    exact LinearMap.congr_fun hι_π (t.1 z)
  let eEig : F.obj (descentSheafMod3 G N ρN) ≃ₗ[ZMod 3]
      LinearMap.ker (T_Vk - (α : k) • LinearMap.id) :=
    { toFun := fun x => ⟨eMV (ι_F x), by
        rw [← hPV_range]
        refine ⟨eMV (ι_F x), ?_⟩
        rw [← heMV_Pk, ← hιF_πF]
        change eMV (ι_F ((π_F.comp ι_F) x)) = eMV (ι_F x)
        rw [hπF_ιF]; rfl⟩
      map_add' := fun x y => Subtype.ext (by simp [map_add])
      map_smul' := fun r x => Subtype.ext (by simp [map_smul])
      invFun := fun z => π_F (eMV.symm z.1)
      left_inv := fun x => by
        simp only [LinearEquiv.symm_apply_apply]
        exact LinearMap.congr_fun hπF_ιF x
      right_inv := fun z => Subtype.ext (by
        change eMV ((ι_F.comp π_F) (eMV.symm z.1)) = z.1
        rw [hιF_πF, heMV_Pk, eMV.apply_symm_apply]
        have hz_eig : T_Vk z.1 = (α : k) • z.1 := by
          have := z.2
          simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
            LinearMap.id_apply, sub_eq_zero] at this
          exact this
        exact hPV_fix z.1 hz_eig) }
  have hFinTens : Module.Finite k (k ⊗[ZMod 3] V) := inferInstance
  have hFinEig_k : Module.Finite k (LinearMap.ker (T_Vk - (α : k) • LinearMap.id)) := inferInstance
  have hFinEig_z3 : Module.Finite (ZMod 3) (LinearMap.ker (T_Vk - (α : k) • LinearMap.id)) :=
    Module.Finite.trans k _
  refine ⟨Module.Finite.equiv eEig.symm, ?_⟩
  rw [eEig.finrank_eq]
  exact (Module.finrank_mul_finrank (ZMod 3) k (LinearMap.ker (T_Vk - (α : k) • LinearMap.id))).symm

set_option maxHeartbeats 1200000 in
/-- **Mod-3 GOS on Induced 1-Dimensional Characters**:
For any finite field `k` of characteristic `3`, subgroup `J ≤ H`, and character `μ : J →* kˣ`,
the `ZMod 3`-Euler characteristic of `D(Ind_J^H(μ))` equals `finrank (ZMod 3) k` times the
GOS right-hand side. -/
theorem eulerChar_HcMod3_indFun_oneDim_eq
    {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    {X U : Scheme.{0}} (gX : X ⟶ Spec (.of K))
    [IsCurve K gX] [Smooth gX] [IsProper gX]
    (jU : U ⟶ X) [IsOpenImmersion jU] [Nonempty U]
    {fU : U ⟶ Spec (.of K)} (hfU : jU ≫ gX = fU)
    [LocallyOfFiniteType fU] [QuasiCompact fU] [IsSeparated fU]
    (jU_comp : CompactificationOf (Over.mk fU))
    (B : Finset (Stacks.Zeta.ClosedPoint X))
    (hB : ∀ x : Stacks.Zeta.ClosedPoint X, x ∈ B ↔ x.1 ∉ Set.range jU.base)
    (hB_ne : B.Nonempty)
    {H : Type} [Group H] [Fintype H]
    (G : EtaleGaloisCovering U H) [IsFinite G.cover.hom] [ConnectedSpace G.cover.left]
    (C : CoverCompactification K gX jU G.cover.hom)
    (y_x : {x : Stacks.Zeta.ClosedPoint X // x ∈ B} → Stacks.Zeta.ClosedPoint C.Vb)
    (hy_x : ∀ x : {x : Stacks.Zeta.ClosedPoint X // x ∈ B}, C.fb.base (y_x x).1 = x.1.1)
    {k : Type} [Field k] [Finite k] [CharP k 3]
    (J : Subgroup H) (μ : J →* kˣ) :
    letI : Algebra (ZMod 3) k := ZMod.algebra k 3
    let act := etaleGaloisCurveAutAction gX jU hfU G C
    let N : Type 1 := ULift.{1} (Brauer.IndFun J (Brauer.ofOneDim k μ))
    letI : Module (ZMod 3) N := Module.compHom N (algebraMap (ZMod 3) k)
    let ρN : Representation (ZMod 3) H N :=
      { toFun := fun h =>
          { toFun := fun x => ULift.up (Brauer.indFun J (Brauer.ofOneDim k μ) h x.down)
            map_add' := fun _ _ => rfl
            map_smul' := fun r x => by
              apply ULift.ext
              exact map_smul (Brauer.indFun J (Brauer.ofOneDim k μ) h) (algebraMap (ZMod 3) k r) x.down }
        map_one' := by ext x g; change (Brauer.indFun J _ 1 x.down).1 g = x.down.1 g; rw [map_one]; rfl
        map_mul' := fun h₁ h₂ => by ext x g; change (Brauer.indFun J _ (h₁ * h₂) x.down).1 g = _; rw [map_mul]; rfl }
    ((Module.finrank (ZMod 3) ((HcMod3 fU jU_comp 0).obj (descentSheafMod3 G N ρN)) : ℚ) -
     (Module.finrank (ZMod 3) ((HcMod3 fU jU_comp 1).obj (descentSheafMod3 G N ρN)) : ℚ) +
     (Module.finrank (ZMod 3) ((HcMod3 fU jU_comp 2).obj (descentSheafMod3 G N ρN)) : ℚ)) =
      (Module.finrank (ZMod 3) k : ℚ) * (
        (Nat.card (H ⧸ J) : ℚ) * (2 - 2 * (genus gX : ℚ) - (B.card : ℚ)) -
        ∑ x ∈ B.attach, Swan.swanConductor (curveRamificationFiltration 2 C.q act (y_x x))
          ((Brauer.indFun J (Brauer.ofOneDim k μ)).comp (act.stabilizer (y_x x)).subtype)) := by
  let _ : Algebra (ZMod 3) k := ZMod.algebra k 3
  intro act N ρN
  let _ : Module (ZMod 3) N := Module.compHom N (algebraMap (ZMod 3) k)
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : IsCurve K fU := isCurve_of_open_immersion gX jU hfU
  have : Smooth fU := hfU ▸ inferInstance
  have : IsIntegral X := IsCurve.toIsVariety.toIsIntegral (k := K) (f := gX)
  have : IsIntegral U := isIntegral_of_isOpenImmersion jU
  have : ConnectedSpace U := inferInstance
  have : ConnectedSpace ((𝟭 Scheme).obj G.cover.left) := ‹ConnectedSpace G.cover.left›
  have hB_compl_ne : Nonempty ((Set.range jU.base)ᶜ : Set X) := by
    obtain ⟨x, hx⟩ := hB_ne
    exact ⟨⟨x.1, (hB x).mp hx⟩⟩
  -- Step 1: Extract cyclic generator `j₀`, order `d` coprime to `3`, and char-0 lift `μ₀`!
  obtain ⟨j₀, d, μ₀, hd_pos, hd_k, hd_z3, hd_big, hprim_k, hprim_big, hj0_d, hgen1, hgen2,
    hker_eq, hnorm⟩ := exists_charZero_character_lift_of_finiteField J μ
  let K_sub : Subgroup H := (MonoidHom.ker μ).map J.subtype
  let K_big := AlgebraicClosure ℚ_[3]
  -- Step 2: Intermediate quotient cover `I : V → Y_K → U` and compactification `C_K` with `q_C : C.Vb → C_K.Vb`!
  obtain ⟨I⟩ := nonempty_intermediateQuotientCover G K_sub j₀.1 hnorm
  obtain ⟨C_K⟩ := nonempty_coverCompactification K fU gX jU hfU I.hom
  let Ψ₀ := C_K.extendIso fU hfU I.a₀ I.a₀_comp_hom
  have hΨ₀_q : Ψ₀.hom ≫ C_K.q = C_K.q := C_K.extend_comp_q fU hfU I.a₀.hom I.a₀_comp_hom
  have sqΨ₀ : IsPullback I.a₀.hom C_K.j C_K.j Ψ₀.hom := C_K.isPullback_extend fU hfU I.a₀ I.a₀_comp_hom
  let Ψ₀W := C_K.boundaryExtend hfU I.a₀ I.a₀_comp_hom
  have hΨ₀W : Ψ₀W ≫ C_K.boundaryι = C_K.boundaryι ≫ Ψ₀.hom :=
    C_K.boundaryExtend_comp_ι hfU I.a₀ I.a₀_comp_hom
  obtain ⟨q_C, hfin_qC, hdom_qC, hpb_qC, hqC_j, hqC_fb, hqC_q, hK_inv, hj0_comm⟩ :=
    exists_intermediate_compactification_map gX jU hfU G.cover.hom I.hom I.q I.q_comp_hom
      I.surjective_q C C_K act K_sub j₀.1 I.a₀ I.a₀_comp_hom
      (fun k' => ⟨G.act k'.1, C.j_comp_extend fU hfU (G.act k'.1) (G.act_comp_hom k'.1), I.act_comp_q k'⟩)
      ⟨G.act j₀.1, C.j_comp_extend fU hfU (G.act j₀.1) (G.act_comp_hom j₀.1), I.act_j₀_comp_q⟩
  -- `iterIso Ψ₀ d = Iso.refl C_K.Vb`!
  have hΨ₀_d : iterIso Ψ₀ d = Iso.refl C_K.Vb := by
    have hiter_comm : ∀ n : ℕ, (act.iso (j₀.1 ^ n)).hom ≫ q_C = q_C ≫ (iterIso Ψ₀ n).hom := by
      intro n; induction n with
      | zero => rw [pow_zero, act.iso_one, iterIso_zero]; simp
      | succ n ih =>
        rw [pow_succ, act.iso_mul, Category.assoc, ih, ← Category.assoc, hj0_comm, Category.assoc]
        have hiter : (iterIso Ψ₀ (n + 1)).hom = Ψ₀.hom ≫ (iterIso Ψ₀ n).hom := by
          rw [iterIso_add_comm_hom Ψ₀ n 1, iterIso_one]
        rw [hiter]
    have hj0d_mem : j₀.1 ^ d ∈ K_sub := Subgroup.mem_map.mpr ⟨j₀ ^ d, hj0_d, by simp⟩
    have hq_eq : q_C ≫ (iterIso Ψ₀ d).hom = q_C ≫ 𝟙 C_K.Vb := by
      rw [← hiter_comm d, hK_inv ⟨j₀.1 ^ d, hj0d_mem⟩, Category.comp_id]
    have hhom_id : (iterIso Ψ₀ d).hom = 𝟙 C_K.Vb := by
      have : IsIntegral C_K.Vb := IsCurve.toIsVariety.toIsIntegral (k := K) (f := C_K.q)
      have : IsIntegral C.Vb := IsCurve.toIsVariety.toIsIntegral (k := K) (f := C.q)
      refine ext_of_isDominant_of_isSeparated C_K.q ?_ q_C hq_eq
      rw [iterIso_comp_struct hΨ₀_q d, Category.id_comp]
    exact Iso.ext hhom_id
  -- Package `C_q : CoverCompactification K C_K.q C_K.j I.q` to get `heL_K` from Chunk 1.5A!
  let C_q : CoverCompactification K C_K.q C_K.j I.q :=
    { Vb := C.Vb, q := C.q, j := C.j, isOpenImmersion := C.isOpenImmersion,
      fb := q_C, w := hqC_j, hq := hqC_q, isCurve := C.isCurve, smooth := C.smooth,
      isProper := C.isProper, isFinite := hfin_qC, isPullback := hpb_qC,
      finite_compl := C.finite_compl, isClosed_compl := C.isClosed_compl }
  have : IsFinite I.galoisCovering.cover.hom := I.isFinite_q
  have : ConnectedSpace I.galoisCovering.cover.left := ‹ConnectedSpace G.cover.left›
  have hact_K_eq : etaleGaloisCurveAutAction C_K.q C_K.j (C_K.j_comp_q fU hfU) I.galoisCovering C_q =
      act.restrict K_sub := by
    have h_iso : ∀ k' : K_sub,
        (etaleGaloisCurveAutAction C_K.q C_K.j (C_K.j_comp_q fU hfU) I.galoisCovering C_q).iso k' =
          (act.restrict K_sub).iso k' := fun k' => Iso.ext (by
      have h1 : C.j ≫ ((etaleGaloisCurveAutAction C_K.q C_K.j (C_K.j_comp_q fU hfU)
          I.galoisCovering C_q).iso k').hom = G.act k'.1 ≫ C.j :=
        C_q.j_comp_extend (I.hom ≫ fU) (C_K.j_comp_q fU hfU) (G.act k'.1) (I.act_comp_q k')
      have h2 : C.j ≫ ((act.restrict K_sub).iso k').hom = G.act k'.1 ≫ C.j :=
        C.j_comp_extend fU hfU (G.act k'.1) (G.act_comp_hom k'.1)
      have : IsIntegral C.Vb := IsCurve.toIsVariety.toIsIntegral (k := K) (f := C.q)
      refine ext_of_isDominant_of_isSeparated C.q ?_ C.j (h1.trans h2.symm)
      rw [(etaleGaloisCurveAutAction C_K.q C_K.j (C_K.j_comp_q fU hfU) I.galoisCovering C_q).comp_struct,
        (act.restrict K_sub).comp_struct])
    cases h : etaleGaloisCurveAutAction C_K.q C_K.j (C_K.j_comp_q fU hfU) I.galoisCovering C_q
    cases h' : act.restrict K_sub
    congr 1; funext k'
    have := h_iso k'
    rw [h, h'] at this
    exact this
  have hdom_C_fb : IsDominant C.fb := isDominant_coverCompactification_fb gX jU G C
  have heL_H := exists_functionField_equiv_fixedPoints_of_etaleGaloisCovering gX jU hfU G C
  have heL_K : letI : MulSemiringAction K_sub C.Vb.functionField :=
      (act.restrict K_sub).fieldMulSemiringAction
    ∃ eL : C_K.Vb.functionField ≃+* FixedPoints.subfield K_sub C.Vb.functionField,
      ∀ z : C_K.Vb.functionField,
        ((eL z : FixedPoints.subfield K_sub C.Vb.functionField) : C.Vb.functionField) =
          (Scheme.Hom.functionFieldMap q_C).hom z := by
    have : Nonempty I.Y := ConnectedSpace.toNonempty
    have h0 := exists_functionField_equiv_fixedPoints_of_etaleGaloisCovering C_K.q C_K.j
      (C_K.j_comp_q fU hfU) I.galoisCovering C_q
    rw [hact_K_eq] at h0
    exact h0
  -- Boundary sets `S ⊆ C.Vb` and `S_K ⊆ C_K.Vb`!
  let S : Finset (Stacks.Zeta.ClosedPoint C.Vb) :=
    (C.finite_compl.preimage (Subtype.val_injective.injOn)).toFinset
  have hS_iff : ∀ y : Stacks.Zeta.ClosedPoint C.Vb, y ∈ S ↔ y.1 ∉ Set.range C.j.base :=
    fun y => Set.Finite.mem_toFinset _
  let S_K : Finset (Stacks.Zeta.ClosedPoint C_K.Vb) :=
    (C_K.finite_compl.preimage (Subtype.val_injective.injOn)).toFinset
  have hSK_iff : ∀ y : Stacks.Zeta.ClosedPoint C_K.Vb, y ∈ S_K ↔ y.1 ∉ Set.range C_K.j.base :=
    fun y => Set.Finite.mem_toFinset _
  have hact_fb : ∀ h : H, (act.iso h).hom ≫ C.fb = C.fb :=
    fun h => C.extend_comp_fb fU hfU (G.act h) (G.act_comp_hom h)
  have hS_act : ∀ γ : H, ∀ y ∈ S, act.actPoint γ y ∈ S := fun γ y hy => by
    rw [hS_iff, mem_range_coverCompactification_j_iff] at hy ⊢
    change C.fb.base ((act.iso γ).hom.base y.1) ∉ Set.range jU.base
    rw [← Scheme.Hom.comp_apply, hact_fb γ]; exact hy
  have hS_B_iff : ∀ y : Stacks.Zeta.ClosedPoint C.Vb, y ∈ S ↔ mapClosedPointOfFinite C.fb y ∈ B :=
    fun y => by rw [hS_iff, mem_range_coverCompactification_j_iff, hB]; rfl
  have hSK_nonempty : Nonempty S_K := by
    obtain ⟨x, hx⟩ := hB_ne
    have hCK_fb_surj : Function.Surjective C_K.fb.base := by
      have hdenseU : Dense (Set.range jU.base) :=
        jU.isOpenEmbedding.isOpen_range.dense ⟨jU.base (Classical.arbitrary U), ⟨_, rfl⟩⟩
      have hdense_fb : Dense (Set.range C_K.fb.base) := hdenseU.mono (by
        rintro _ ⟨u, rfl⟩
        obtain ⟨v, hv⟩ := G.surjective u
        refine ⟨C_K.j.base (I.q.base v), ?_⟩
        rw [← Scheme.Hom.comp_apply, C_K.w, Scheme.Hom.comp_apply,
          ← Scheme.Hom.comp_apply I.q I.hom, I.q_comp_hom, hv])
      have hcl_eq : Set.range C_K.fb.base = Set.univ := by
        rw [← C_K.fb.isClosedMap.isClosed_range.closure_eq]
        exact hdense_fb.closure_eq
      intro z; exact (Set.ext_iff.mp hcl_eq z).mpr (Set.mem_univ z)
    obtain ⟨y, hy⟩ := hCK_fb_surj x.1
    have hy_not : y ∉ Set.range C_K.j.base := by
      rw [mem_range_coverCompactification_j_iff, hy]
      exact (hB x).mp hx
    exact ⟨⟨⟨y, C_K.isClosed_compl y hy_not⟩, (hSK_iff _).mpr hy_not⟩⟩
  have hWK_ne : Nonempty C_K.boundary := by
    obtain ⟨⟨y, hy⟩⟩ := hSK_nonempty
    obtain ⟨w, _⟩ := (C_K.range_boundaryι.symm ▸ (hSK_iff y).mp hy : y.1 ∈ Set.range C_K.boundaryι.base)
    exact ⟨w⟩
  -- Step 3: Unramifiedness outside `B`: if `γ ≠ 1` fixes `y`, then `C.fb y ∈ B`!
  have hunram : ∀ (y : Stacks.Zeta.ClosedPoint C.Vb) (γ : H),
      γ ≠ 1 → (act.iso γ).hom.base y.1 = y.1 → mapClosedPointOfFinite C.fb y ∈ B := by
    intro y γ hγ hfix
    rw [← hS_B_iff, hS_iff]
    rintro ⟨v, hv⟩
    let ψC := (act.iso γ).hom
    have hψC_q : ψC ≫ C.q = C.q := act.comp_struct γ
    have hψC_j : C.j ≫ ψC = G.act γ ≫ C.j :=
      C.j_comp_extend fU hfU (G.act γ) (G.act_comp_hom γ)
    have hfrom_ψ : C.Vb.fromSpecResidueField y.1 ≫ ψC = C.Vb.fromSpecResidueField y.1 := by
      have h1 : C.Vb.fromSpecResidueField y.1 ≫ ψC =
          Spec.map (ψC.residueFieldMap y.1) ≫ C.Vb.fromSpecResidueField (ψC.base y.1) :=
        (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField ψC y.1).symm
      have h2 : C.Vb.fromSpecResidueField (ψC.base y.1) =
          Spec.map (C.Vb.residueFieldCongr hfix.symm).hom ≫ C.Vb.fromSpecResidueField y.1 :=
        (C.Vb.residueFieldCongr_fromSpecResidueField hfix.symm).symm
      rw [h1, h2, ← Spec.map_comp_assoc]
      suffices hmap : (C.Vb.residueFieldCongr hfix.symm).hom ≫ ψC.residueFieldMap y.1 = 𝟙 _ by
        rw [hmap, Spec.map_id, Category.id_comp]
      let φK : CommRingCat.of K ⟶ C.Vb.residueField y.1 := fieldToResidue C.q y.1
      have hφK_surj : Function.Surjective φK.hom :=
        (Stacks.Zeta.bijective_fieldToResidue C.q y.2).2
      have hspec_φK : Spec.map φK = C.Vb.fromSpecResidueField y.1 ≫ C.q := by
        let f := C.Vb.fromSpecResidueField y.1 ≫ C.q
        change Spec.map φK = f
        rw [← Spec.map_preimage f]
        congr 1
        have hnat := Scheme.ΓSpecIso_naturality (Spec.preimage f)
        rw [Spec.map_preimage] at hnat
        have hpre : Spec.preimage f =
            (Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop ≫ (Scheme.ΓSpecIso (C.Vb.residueField y.1)).hom := by
          rw [hnat, Iso.inv_hom_id_assoc]
        rw [hpre]
        change (Scheme.ΓSpecIso (.of K)).inv ≫ C.q.appTop ≫ C.Vb.evaluation ⊤ y.1 (Set.mem_univ _) =
          (Scheme.ΓSpecIso (.of K)).inv ≫ (C.q.appTop ≫ (C.Vb.fromSpecResidueField y.1).appTop) ≫
            (Scheme.ΓSpecIso (C.Vb.residueField y.1)).hom
        rw [Scheme.fromSpecResidueField_appTop]
        simp [Category.assoc]
      have hφK_inv : φK ≫ ((C.Vb.residueFieldCongr hfix.symm).hom ≫ ψC.residueFieldMap y.1) = φK := by
        apply Spec.map_injective
        rw [Spec.map_comp, hspec_φK]
        calc Spec.map ((C.Vb.residueFieldCongr hfix.symm).hom ≫ ψC.residueFieldMap y.1) ≫
              C.Vb.fromSpecResidueField y.1 ≫ C.q
            = (C.Vb.fromSpecResidueField y.1 ≫ ψC) ≫ C.q := by
              rw [← Category.assoc, Spec.map_comp_assoc, C.Vb.residueFieldCongr_fromSpecResidueField hfix.symm,
                Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField ψC y.1]
          _ = C.Vb.fromSpecResidueField y.1 ≫ C.q := by rw [Category.assoc, hψC_q]
      apply CommRingCat.hom_ext; ext z
      obtain ⟨c, rfl⟩ := hφK_surj z
      exact congrArg (fun m => m.hom c) hφK_inv
    have hrange : Set.range (C.Vb.fromSpecResidueField y.1).base ⊆ Set.range C.j.base := by
      rintro _ ⟨t, rfl⟩
      rw [Scheme.fromSpecResidueField_apply]
      exact ⟨v, hv⟩
    let m : Spec (C.Vb.residueField y.1) ⟶ G.cover.left :=
      IsOpenImmersion.lift C.j (C.Vb.fromSpecResidueField y.1) hrange
    have hm_j : m ≫ C.j = C.Vb.fromSpecResidueField y.1 := IsOpenImmersion.lift_fac _ _ _
    have hm_act : m ≫ G.act γ = m ≫ G.act 1 := by
      rw [G.act_one, Category.comp_id]
      apply (cancel_mono C.j).mp
      rw [Category.assoc, ← hψC_j, ← Category.assoc, hm_j, hfrom_ψ]
    have : Nonempty (Spec (C.Vb.residueField y.1)) := inferInstance
    exact hγ (G.eq_of_comp_eq m hm_act)
  -- Step 4: Char-0 GOS on `K_big = AlgebraicClosure ℚ_[3]` with `ρ₀ := Brauer.indFun J (Brauer.ofOneDim K_big μ₀)`!
  let ρ₀ : Representation K_big H (Brauer.IndFun J (Brauer.ofOneDim K_big μ₀)) :=
    Brauer.indFun J (Brauer.ofOneDim K_big μ₀)
  have hGOS0 := gos_charZero_finite_galois_curve 2 3 (by decide) C.q gX C.fb C.hq act hact_fb
    heL_H B S hS_act hS_B_iff hunram y_x hy_x K_big ρ₀
  -- Step 5: Match Swan conductors between `k` and `K_big` via §0.1 (`swanConductor_restrict_indFun_oneDim_eq_of_ker_eq`)!
  have hSwan_eq : ∀ x : {x : Stacks.Zeta.ClosedPoint X // x ∈ B},
      Swan.swanConductor (curveRamificationFiltration 2 C.q act (y_x x))
        ((Brauer.indFun J (Brauer.ofOneDim k μ)).comp (act.stabilizer (y_x x)).subtype) =
      Swan.swanConductor (curveRamificationFiltration 2 C.q act (y_x x))
        (ρ₀.comp (act.stabilizer (y_x x)).subtype) := fun x =>
    swanConductor_restrict_indFun_oneDim_eq_of_ker_eq (curveRamificationFiltration 2 C.q act (y_x x))
      J μ μ₀ hker_eq.symm
  -- Step 6: Compute mod-3 `H_c^i(U, D(N))` for `i = 0, 1, 2` via Helper D4 + Chunk 1.5B + §1.3 + §1.4 + Helpers D2 & D3!
  let M_cos := ULift.{1} (H ⧸ K_sub → ZMod 3)
  obtain ⟨eSh, heSh⟩ := intermediateCoverPushforwardIsoDescentSheaf G K_sub j₀.1 hnorm I
  have hMod3_0 : Module.finrank (ZMod 3) ((HcMod3 fU jU_comp 0).obj (descentSheafMod3 G N ρN)) = 0 := by
    have hz := (module_finite_HcMod3_descentSheaf gX jU hB_compl_ne hfU jU_comp G ρN).1
    have h0 : (𝟙 ((HcMod3 fU jU_comp 0).obj (descentSheafMod3 G N ρN))) = 0 := hz.eq_of_src _ _
    have : Subsingleton ((HcMod3 fU jU_comp 0).obj (descentSheafMod3 G N ρN)) :=
      ⟨fun a b => (ConcreteCategory.congr_hom h0 a).trans (ConcreteCategory.congr_hom h0 b).symm⟩
    exact Module.finrank_zero_of_subsingleton
  have hChar0_0 : Module.finrank K_big
      (Swan.invariantsSubmodule (openCompactTensorRep act S hS_act 3 K_big ρ₀ 0) ⊤) = 0 := by
    have hS_ne : Nonempty S := by
      obtain ⟨x, hx⟩ := hB_ne
      refine ⟨⟨y_x ⟨x, hx⟩, (hS_B_iff _).mpr ?_⟩⟩
      have hmap : mapClosedPointOfFinite C.fb (y_x ⟨x, hx⟩) = x := Subtype.ext (hy_x ⟨x, hx⟩)
      rwa [hmap]
    have : Subsingleton (curveOpenCompactCohomologyRat C.Vb S 3 0) :=
      ⟨fun a b => by
        apply ULift.ext; apply Subtype.ext
        have ha : a.down.1 = 0 := congrFun a.down.2 (Classical.arbitrary S)
        have hb : b.down.1 = 0 := congrFun b.down.2 (Classical.arbitrary S)
        exact ha.trans hb.symm⟩
    have : Subsingleton ((K_big ⊗[ℚ_[3]] curveOpenCompactCohomologyRat C.Vb S 3 0) ⊗[K_big]
        Brauer.IndFun J (Brauer.ofOneDim K_big μ₀)) := inferInstance
    exact Module.finrank_zero_of_subsingleton
  -- `i = 2`: BOTH equal `if d = 1 then 1 else 0` (times `finrank (ZMod 3) k` on mod-3 side)!
  obtain ⟨eCov2, heCov2⟩ := coverOpenHcIso_intertwines_pushforward gX jU hfU jU_comp I.hom C_K I.a₀ I.a₀_comp_hom 2
  obtain ⟨eCov1, heCov1⟩ := coverOpenHcIso_intertwines_pushforward gX jU hfU jU_comp I.hom C_K I.a₀ I.a₀_comp_hom 1
  obtain ⟨_, ⟨e2_K, he2_K⟩, ⟨αK, βK, hαK_inj, hβK_surj, hexK, hαK_T, hβK_T⟩⟩ :=
    curve_open_closed_mod3_equivariant C_K.q C_K.j C_K.boundaryι C_K.range_j_eq_compl
      C_K.isClosed_compl S_K hSK_iff I.a₀ Ψ₀ hΨ₀_q sqΨ₀ Ψ₀W hΨ₀W
  -- Transport `H_c^2(U, D(M_cos))` to `ZMod 3` with `T = id`!
  let eAll2 : (HcMod3 fU jU_comp 2).obj (descentSheafMod3 G M_cos (cosetMod3Rep K_sub)) ≃ₗ[ZMod 3] ZMod 3 :=
    (((HcMod3 fU jU_comp 2).mapIso eSh.symm ≪≫ eCov2).toLinearEquiv).trans e2_K
  have heAll2_T : ∀ x, eAll2 (((HcMod3 fU jU_comp 2).map
      (G.descentSheafMap (ρ₁ := cosetMod3Rep K_sub) (ρ₂ := cosetMod3Rep K_sub)
        (cosetRightShift K_sub j₀.1 hnorm) (cosetRightShift_equivariant K_sub j₀.1 hnorm))).hom x) =
      eAll2 x := by
    intro x
    have h1 : (HcMod3 fU jU_comp 2).map
          (G.descentSheafMap (ρ₁ := cosetMod3Rep K_sub) (ρ₂ := cosetMod3Rep K_sub)
            (cosetRightShift K_sub j₀.1 hnorm) (cosetRightShift_equivariant K_sub j₀.1 hnorm)) ≫
        (HcMod3 fU jU_comp 2).map eSh.inv =
      (HcMod3 fU jU_comp 2).map eSh.inv ≫
        (HcMod3 fU jU_comp 2).map (locallyConstantPushforwardMap (ZMod 3) (ULift.{1} (ZMod 3))
          I.hom I.hom I.a₀.hom I.a₀_comp_hom) := by
      rw [← (HcMod3 fU jU_comp 2).map_comp, ← (HcMod3 fU jU_comp 2).map_comp]
      congr 1
      rw [Iso.comp_inv_eq, Category.assoc, heSh, Iso.inv_hom_id_assoc]
    have h2 := ConcreteCategory.congr_hom (by
      calc (HcMod3 fU jU_comp 2).map
              (G.descentSheafMap (ρ₁ := cosetMod3Rep K_sub) (ρ₂ := cosetMod3Rep K_sub)
                (cosetRightShift K_sub j₀.1 hnorm) (cosetRightShift_equivariant K_sub j₀.1 hnorm)) ≫
            ((HcMod3 fU jU_comp 2).map eSh.inv ≫ eCov2.hom)
          = ((HcMod3 fU jU_comp 2).map
                (G.descentSheafMap (ρ₁ := cosetMod3Rep K_sub) (ρ₂ := cosetMod3Rep K_sub)
                  (cosetRightShift K_sub j₀.1 hnorm) (cosetRightShift_equivariant K_sub j₀.1 hnorm)) ≫
              (HcMod3 fU jU_comp 2).map eSh.inv) ≫ eCov2.hom := (Category.assoc _ _ _).symm
        _ = (HcMod3 fU jU_comp 2).map eSh.inv ≫
              ((HcMod3 fU jU_comp 2).map (locallyConstantPushforwardMap _ _ I.hom I.hom I.a₀.hom I.a₀_comp_hom) ≫
                eCov2.hom) := by rw [h1, Category.assoc]
        _ = ((HcMod3 fU jU_comp 2).map eSh.inv ≫ eCov2.hom) ≫
              (DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} (ZMod 3)) 2).map
                (openCurveSelfMapEndo C_K.q C_K.j I.a₀ Ψ₀ hΨ₀_q sqΨ₀) := by rw [heCov2, Category.assoc]) x
    exact (congrArg e2_K h2).trans (he2_K _)
  have hT2_id : ((HcMod3 fU jU_comp 2).map
      (G.descentSheafMap (ρ₁ := cosetMod3Rep K_sub) (ρ₂ := cosetMod3Rep K_sub)
        (cosetRightShift K_sub j₀.1 hnorm) (cosetRightShift_equivariant K_sub j₀.1 hnorm))).hom =
      LinearMap.id := by
    ext x; exact eAll2.injective (heAll2_T x)
  have hMod3_2_step := descentSheaf_indFun_eigenspace_finrank G (HcMod3 fU jU_comp 2) J μ j₀ d
    hd_pos hd_k hprim_k hj0_d hgen1 hnorm (Module.Finite.equiv eAll2.symm)
    (by rw [hT2_id]; exact one_pow d)
  have hMod3_2_eq : Module.finrank (ZMod 3) ((HcMod3 fU jU_comp 2).obj (descentSheafMod3 G N ρN)) =
      Module.finrank (ZMod 3) k * (if d = 1 then 1 else 0) := by
    rw [hMod3_2_step.2]
    congr 1
    rw [hT2_id]
    have hω1_iff : (μ j₀ : k) = 1 ↔ d = 1 :=
      ⟨fun h1 => Nat.dvd_one.mp (hprim_k.dvd_of_pow_eq_one 1 (by simpa using h1)),
       fun hd1 => by subst hd1; simpa using hprim_k.pow_eq_one⟩
    have hbc_id : (LinearMap.id : (HcMod3 fU jU_comp 2).obj (descentSheafMod3 G M_cos (cosetMod3Rep K_sub)) →ₗ[ZMod 3] _).baseChange k =
        LinearMap.id := by
      refine LinearMap.ext fun z => ?_
      induction z using TensorProduct.inductionOn with
      | tmul c v => simp
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    rw [hbc_id]
    have hdim1 : Module.finrank k (k ⊗[ZMod 3] (HcMod3 fU jU_comp 2).obj (descentSheafMod3 G M_cos (cosetMod3Rep K_sub))) = 1 := by
      have hgen : ∀ {M : Type 1} [AddCommGroup M] [Module (ZMod 3) M] (e : M ≃ₗ[ZMod 3] ZMod 3),
          Module.finrank k (k ⊗[ZMod 3] M) = 1 := fun e => by
        rw [((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl k k) e).trans
          (TensorProduct.AlgebraTensorModule.rid (ZMod 3) k k)).finrank_eq, Module.finrank_self]
      exact hgen eAll2
    by_cases hd1 : d = 1
    · rw [ite_eq_left_iff.mpr (fun h => absurd hd1 h), hω1_iff.mpr hd1, one_smul, sub_self,
        LinearMap.ker_zero, finrank_top, hdim1]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hd1)]
      have hne : (1 : k) - (μ j₀ : k) ≠ 0 := sub_ne_zero.mpr (Ne.symm (mt hω1_iff.mp hd1))
      let V2 := k ⊗[ZMod 3] (HcMod3 fU jU_comp 2).obj (descentSheafMod3 G M_cos (cosetMod3Rep K_sub))
      have hker : LinearMap.ker ((LinearMap.id : V2 →ₗ[k] V2) - (μ j₀ : k) • LinearMap.id) = ⊥ := by
        ext v; simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
          LinearMap.smul_apply, Submodule.mem_bot]
        have hsub : v - (μ j₀ : k) • v = ((1 : k) - (μ j₀ : k)) • v := by rw [sub_smul, one_smul]
        rw [hsub, smul_eq_zero]; exact ⟨fun h => h.resolve_left hne, fun hv => Or.inr hv⟩
      rw [hker, finrank_bot]
  have hChar0_2_eq : Module.finrank K_big
      (Swan.invariantsSubmodule (openCompactTensorRep act S hS_act 3 K_big ρ₀ 2) ⊤) =
      if d = 1 then 1 else 0 := by
    -- `openCompactCohomologyRep ... 2` is trivial on `ℚ_[3]`, so `K_big ⊗ ℚ_[3] ≃ K_big` with trivial rep!
    let e2_rat : curveOpenCompactCohomologyRat C.Vb S 3 2 ≃ₗ[ℚ_[3]] ℚ_[3] :=
      { toFun := ULift.down
        invFun := ULift.up
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let eT2_left : (K_big ⊗[ℚ_[3]] curveOpenCompactCohomologyRat C.Vb S 3 2) ≃ₗ[K_big] K_big :=
      (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl K_big K_big) e2_rat).trans
        (TensorProduct.AlgebraTensorModule.rid ℚ_[3] K_big K_big)
    let eT2 : ((K_big ⊗[ℚ_[3]] curveOpenCompactCohomologyRat C.Vb S 3 2) ⊗[K_big]
        Brauer.IndFun J (Brauer.ofOneDim K_big μ₀)) ≃ₗ[K_big]
        Brauer.IndFun J (Brauer.ofOneDim K_big μ₀) :=
      (TensorProduct.congr eT2_left (LinearEquiv.refl K_big _)).trans (TensorProduct.lid K_big _)
    have heT2_eq : ∀ (h : H) (x), eT2 (openCompactTensorRep act S hS_act 3 K_big ρ₀ 2 h x) =
        ρ₀ h (eT2 x) := by
      intro h x
      induction x using TensorProduct.inductionOn with
      | tmul a v =>
        induction a using TensorProduct.inductionOn with
        | tmul c q =>
          simp only [eT2, eT2_left, e2_rat, openCompactTensorRep, openCompactCohomologyRep,
            Representation.trivial, LinearEquiv.trans_apply,
            TensorProduct.congr_tmul, TensorProduct.AlgebraTensorModule.congr_tmul,
            TensorProduct.AlgebraTensorModule.rid_tmul, LinearEquiv.refl_apply,
            TensorProduct.lid_tmul, MonoidHom.one_apply, map_smul]
          rfl
        | add a₁ a₂ ha₁ ha₂ =>
          simp only [TensorProduct.add_tmul, map_add, ha₁, ha₂]
      | add x y hx hy => simp only [map_add, hx, hy]
    let eInv2 : Swan.invariantsSubmodule (openCompactTensorRep act S hS_act 3 K_big ρ₀ 2) ⊤ ≃ₗ[K_big]
        Swan.invariantsSubmodule ρ₀ ⊤ :=
      { toFun := fun ⟨x, hx⟩ => ⟨eT2 x, fun h => by rw [← heT2_eq, hx h]⟩
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
        map_smul' := fun c _ => Subtype.ext (map_smul _ c _)
        invFun := fun ⟨y, hy⟩ => ⟨eT2.symm y, fun h => eT2.injective (by rw [heT2_eq, eT2.apply_symm_apply, hy h])⟩
        left_inv := fun _ => Subtype.ext (eT2.symm_apply_apply _)
        right_inv := fun _ => Subtype.ext (eT2.apply_symm_apply _) }
    rw [eInv2.finrank_eq]
    have hcard_inv := finrank_invariants_indFun_oneDim_eq_card (⊤ : Subgroup H) J μ₀
    have hμ₀_triv : (∀ j : J, μ₀ j = 1) ↔ d = 1 := by
      constructor
      · intro hall
        exact Nat.dvd_one.mp (hprim_big.dvd_of_pow_eq_one 1 (by simp [hall j₀]))
      · intro hd1 j
        obtain ⟨k', n, rfl⟩ := hgen1 j
        have hk0 : μ₀ k'.1 = 1 := MonoidHom.mem_ker.mp (hker_eq.symm ▸ k'.2)
        have hj0_1 : μ₀ j₀ = 1 := Units.ext (by subst hd1; simpa using hprim_big.pow_eq_one)
        rw [map_mul, map_pow, hk0, hj0_1, one_pow, mul_one]
    have htop_uniq : Unique (Quotient (doubleCosetSetoid (⊤ : Subgroup H) J)) :=
      ⟨⟨Quotient.mk _ 1⟩, fun q => by
        induction q using Quotient.inductionOn with | h g =>
        refine (@Quotient.sound _ (doubleCosetSetoid (⊤ : Subgroup H) J) 1 g ?_).symm
        exact ⟨g, Subgroup.mem_top g, 1, J.one_mem, by simp⟩⟩
    have hgood_iff : ∀ c : Quotient (doubleCosetSetoid (⊤ : Subgroup H) J),
        isGoodDoubleCosetRep (⊤ : Subgroup H) J (MonoidHom.ker μ₀) (Quotient.out c) ↔ d = 1 := by
      intro c; rw [← hμ₀_triv]
      exact ⟨fun h j => MonoidHom.mem_ker.mp (h j (Subgroup.mem_top _)),
        fun h j _ => MonoidHom.mem_ker.mpr (h j)⟩
    by_cases hd1 : d = 1
    · rw [ite_eq_left_iff.mpr (fun h => absurd hd1 h), hcard_inv]
      have : Unique { c : Quotient (doubleCosetSetoid (⊤ : Subgroup H) J) //
          isGoodDoubleCosetRep (⊤ : Subgroup H) J (MonoidHom.ker μ₀) (Quotient.out c) } :=
        ⟨⟨⟨htop_uniq.default, (hgood_iff _).mpr hd1⟩⟩,
          fun a => Subtype.ext (htop_uniq.uniq a.1)⟩
      exact Nat.card_unique
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hd1), hcard_inv]
      have hEmp : IsEmpty { c : Quotient (doubleCosetSetoid (⊤ : Subgroup H) J) //
          isGoodDoubleCosetRep (⊤ : Subgroup H) J (MonoidHom.ker μ₀) (Quotient.out c) } :=
        ⟨fun a => hd1 ((hgood_iff a.1).mp a.2)⟩
      exact Nat.card_eq_zero.mpr (Or.inl hEmp)
  -- Step 7: `i = 1`: match mod-3 `H_c^1(U, D(N))` with char-0 `(H_c^1(C \ S, K_big) ⊗ ρ₀)^H`!
  -- First build `σ_K : Equiv.Perm S_K` from `Ψ₀` and check `σ_K ^ d = 1`!
  have hSK_Ψ : ∀ y : S_K, ⟨Ψ₀.hom.base y.1.1, (Stacks.Zeta.closedPointPerm Ψ₀ y.1).2⟩ ∈ S_K := fun y => by
    rw [hSK_iff, mem_range_coverCompactification_j_iff]
    change C_K.fb.base ((C_K.extend fU hfU I.a₀.hom I.a₀_comp_hom).base y.1.1) ∉ Set.range jU.base
    rw [← Scheme.Hom.comp_apply, C_K.extend_comp_fb fU hfU I.a₀.hom I.a₀_comp_hom]
    exact (mem_range_coverCompactification_j_iff C_K y.1.1).not.mp ((hSK_iff y.1).mp y.2)
  have hSK_Ψinv : ∀ y : S_K, ⟨Ψ₀.inv.base y.1.1, (Stacks.Zeta.closedPointPerm Ψ₀.symm y.1).2⟩ ∈ S_K := fun y => by
    rw [hSK_iff, mem_range_coverCompactification_j_iff]
    have hfb_inv : Ψ₀.inv ≫ C_K.fb = C_K.fb := by
      rw [Iso.inv_comp_eq]; exact (C_K.extend_comp_fb fU hfU I.a₀.hom I.a₀_comp_hom).symm
    change C_K.fb.base (Ψ₀.inv.base y.1.1) ∉ Set.range jU.base
    rw [← Scheme.Hom.comp_apply, hfb_inv]
    exact (mem_range_coverCompactification_j_iff C_K y.1.1).not.mp ((hSK_iff y.1).mp y.2)
  let σ_K : Equiv.Perm S_K :=
    { toFun := fun y => ⟨⟨Ψ₀.hom.base y.1.1, (Stacks.Zeta.closedPointPerm Ψ₀ y.1).2⟩, hSK_Ψ y⟩
      invFun := fun y => ⟨⟨Ψ₀.inv.base y.1.1, (Stacks.Zeta.closedPointPerm Ψ₀.symm y.1).2⟩, hSK_Ψinv y⟩
      left_inv := fun y => Subtype.ext (Subtype.ext (by
        change (Ψ₀.hom ≫ Ψ₀.inv).base y.1.1 = y.1.1; rw [Ψ₀.hom_inv_id]; rfl))
      right_inv := fun y => Subtype.ext (Subtype.ext (by
        change (Ψ₀.inv ≫ Ψ₀.hom).base y.1.1 = y.1.1; rw [Ψ₀.inv_hom_id]; rfl)) }
  have hσK_d : σ_K ^ d = 1 := by
    have hpow : ∀ n : ℕ, ∀ y : S_K, ((σ_K ^ n) y).1.1 = (iterIso Ψ₀ n).hom.base y.1.1 := by
      intro n; induction n with
      | zero => intro y; rfl
      | succ n ih =>
        intro y
        rw [pow_succ', Equiv.Perm.mul_apply]
        change Ψ₀.hom.base ((σ_K ^ n) y).1.1 = (iterIso Ψ₀ (n + 1)).hom.base y.1.1
        rw [ih y, ← Scheme.Hom.comp_apply]
        rfl
    ext y; rw [hpow d y, hΨ₀_d]; rfl
  let _ : Module (ZMod 3) (Submodule.torsionBy ℤ (Stacks.Picard.ofScheme C_K.Vb) 3) :=
    torsionByZMod3Module (Stacks.Picard.ofScheme C_K.Vb)
  obtain ⟨hFinPic_K, hTPic_K_d, hPic_eig_eq⟩ :=
    picard_mod3_eigenspace_eq_padic C_K.q Ψ₀ hΨ₀_q hd_pos hd_k hΨ₀_d hprim_k hprim_big
  obtain ⟨hTSK_d, hS_eig_eq⟩ :=
    pointSetQuot_mod3_eigenspace_eq_padic σ_K hd_pos hd_k hσK_d hprim_k hprim_big
  -- Show `H_c^1(U, D(M_cos))` is finite-dim and `(T_H1)^d = 1`, then apply `finrank_ker_sub_smul_of_equivariant_shortExact`!
  let T_Mcos : (HcMod3 fU jU_comp 1).obj (descentSheafMod3 G M_cos (cosetMod3Rep K_sub)) →ₗ[ZMod 3]
      (HcMod3 fU jU_comp 1).obj (descentSheafMod3 G M_cos (cosetMod3Rep K_sub)) :=
    ((HcMod3 fU jU_comp 1).map (G.descentSheafMap (ρ₁ := cosetMod3Rep K_sub) (ρ₂ := cosetMod3Rep K_sub)
      (cosetRightShift K_sub j₀.1 hnorm) (cosetRightShift_equivariant K_sub j₀.1 hnorm))).hom
  have hT_Mcos_d : T_Mcos ^ d = 1 := by
    have hshift_d : (cosetRightShift K_sub j₀.1 hnorm) ^ d = 1 := by
      have hpow : ∀ n : ℕ, ∀ f g,
          (((cosetRightShift K_sub j₀.1 hnorm) ^ n) f).down (QuotientGroup.mk g) =
            f.down (QuotientGroup.mk (g * (j₀.1⁻¹) ^ n)) := by
        intro n; induction n with
        | zero => intro f g; simp
        | succ n ih =>
          intro f g; rw [pow_succ', Module.End.mul_apply, pow_succ']
          change (((cosetRightShift K_sub j₀.1 hnorm) ^ n) f).down (QuotientGroup.mk (g * j₀.1⁻¹)) = _
          rw [ih, mul_assoc]
      ext f q; induction q using QuotientGroup.induction_on with | H g =>
      rw [hpow d f g]; apply congrArg f.down; rw [QuotientGroup.eq]
      have hmem : (j₀.1⁻¹) ^ d ∈ K_sub := by
        rw [inv_pow]; exact K_sub.inv_mem (Subgroup.mem_map.mpr ⟨j₀ ^ d, hj0_d, by simp⟩)
      have hsimp : (g * (j₀.1⁻¹) ^ d)⁻¹ * g = ((j₀.1⁻¹) ^ d)⁻¹ := by group
      rw [hsimp]; exact K_sub.inv_mem hmem
    have hpow_sheaf : ∀ n : ℕ, T_Mcos ^ n = ((HcMod3 fU jU_comp 1).map (G.descentSheafMap
        ((cosetRightShift K_sub j₀.1 hnorm) ^ n) (fun h x => by
          induction n with
          | zero => rfl
          | succ m ih =>
            rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih,
              cosetRightShift_equivariant]))).hom := by
      intro n; induction n with
      | zero =>
        have h1 : G.descentSheafMap (ρ₁ := cosetMod3Rep K_sub) (ρ₂ := cosetMod3Rep K_sub)
            ((cosetRightShift K_sub j₀.1 hnorm) ^ 0) (fun _ _ => rfl) = 𝟙 _ := by
          apply Sheaf.hom_ext; ext W t; apply Subtype.ext; refine LocallyConstant.ext fun z => ?_; rfl
        rw [pow_zero, h1, (HcMod3 fU jU_comp 1).map_id]; rfl
      | succ n ih =>
        rw [pow_succ', ih]
        change ((HcMod3 fU jU_comp 1).map _ ≫ (HcMod3 fU jU_comp 1).map _).hom = _
        rw [← (HcMod3 fU jU_comp 1).map_comp, G.descentSheafMap_comp]
        congr 2; apply Sheaf.hom_ext; ext W t; apply Subtype.ext; refine LocallyConstant.ext fun z => ?_
        change (cosetRightShift K_sub j₀.1 hnorm) (((cosetRightShift K_sub j₀.1 hnorm) ^ n) (t.1 z)) =
          ((cosetRightShift K_sub j₀.1 hnorm) ^ (n + 1)) (t.1 z)
        rw [pow_succ']; rfl
    rw [hpow_sheaf d]
    have h1 : G.descentSheafMap (ρ₁ := cosetMod3Rep K_sub) (ρ₂ := cosetMod3Rep K_sub)
        ((cosetRightShift K_sub j₀.1 hnorm) ^ d) (fun _ _ => by rw [hshift_d]; rfl) = 𝟙 _ := by
      apply Sheaf.hom_ext; ext W t; apply Subtype.ext; refine LocallyConstant.ext fun z => ?_
      exact LinearMap.congr_fun hshift_d (t.1 z)
    rw [h1, (HcMod3 fU jU_comp 1).map_id]; rfl
  have hFin_Mcos_1 : Module.Finite (ZMod 3)
      ((HcMod3 fU jU_comp 1).obj (descentSheafMod3 G M_cos (cosetMod3Rep K_sub))) := by
    have : Module.Finite (ZMod 3) M_cos :=
      Module.Finite.equiv (ULift.moduleEquiv (R := ZMod 3)).symm
    exact (module_finite_HcMod3_descentSheaf gX jU hB_compl_ne hfU jU_comp G (cosetMod3Rep K_sub)).2 1
  have hMod3_1_step := descentSheaf_indFun_eigenspace_finrank G (HcMod3 fU jU_comp 1) J μ j₀ d
    hd_pos hd_k hprim_k hj0_d hgen1 hnorm hFin_Mcos_1 hT_Mcos_d
  -- Connect `T_Mcos` to `T_H1_K` (on `openCurveSelfMapCohomology C_K.q C_K.j` degree 1) via `eSh.symm ≪≫ eCov1`!
  let eAll1 : (HcMod3 fU jU_comp 1).obj (descentSheafMod3 G M_cos (cosetMod3Rep K_sub)) ≃ₗ[ZMod 3]
      (DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} (ZMod 3)) 1).obj
        (openCurveSelfMapCohomology C_K.q C_K.j) :=
    ((HcMod3 fU jU_comp 1).mapIso eSh.symm ≪≫ eCov1).toLinearEquiv
  let T_H1_K := ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} (ZMod 3)) 1).map
    (openCurveSelfMapEndo C_K.q C_K.j I.a₀ Ψ₀ hΨ₀_q sqΨ₀)).hom
  have heAll1_T : eAll1.toLinearMap ∘ₗ T_Mcos = T_H1_K ∘ₗ eAll1.toLinearMap := by
    let φ_sh := G.descentSheafMap (ρ₁ := cosetMod3Rep K_sub) (ρ₂ := cosetMod3Rep K_sub)
      (cosetRightShift K_sub j₀.1 hnorm) (cosetRightShift_equivariant K_sub j₀.1 hnorm)
    have h1 : (HcMod3 fU jU_comp 1).map φ_sh ≫ (HcMod3 fU jU_comp 1).map eSh.inv =
      (HcMod3 fU jU_comp 1).map eSh.inv ≫
        (HcMod3 fU jU_comp 1).map (locallyConstantPushforwardMap (ZMod 3) (ULift.{1} (ZMod 3))
          I.hom I.hom I.a₀.hom I.a₀_comp_hom) := by
      rw [← (HcMod3 fU jU_comp 1).map_comp, ← (HcMod3 fU jU_comp 1).map_comp]
      congr 1; dsimp only [φ_sh]; rw [Iso.comp_inv_eq, Category.assoc, heSh, Iso.inv_hom_id_assoc]
    ext x
    exact ConcreteCategory.congr_hom (by
      calc (HcMod3 fU jU_comp 1).map φ_sh ≫ ((HcMod3 fU jU_comp 1).map eSh.inv ≫ eCov1.hom)
          = ((HcMod3 fU jU_comp 1).map φ_sh ≫ (HcMod3 fU jU_comp 1).map eSh.inv) ≫ eCov1.hom :=
              (Category.assoc _ _ _).symm
        _ = (HcMod3 fU jU_comp 1).map eSh.inv ≫
              ((HcMod3 fU jU_comp 1).map (locallyConstantPushforwardMap _ _ I.hom I.hom I.a₀.hom I.a₀_comp_hom) ≫
                eCov1.hom) := by rw [h1, Category.assoc]
        _ = ((HcMod3 fU jU_comp 1).map eSh.inv ≫ eCov1.hom) ≫
              (DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} (ZMod 3)) 1).map
                (openCurveSelfMapEndo C_K.q C_K.j I.a₀ Ψ₀ hΨ₀_q sqΨ₀) := by rw [heCov1, Category.assoc]) x
  have hTH1_K_d : T_H1_K ^ d = 1 := by
    have hpow : ∀ n : ℕ, eAll1.toLinearMap ∘ₗ (T_Mcos ^ n) = (T_H1_K ^ n) ∘ₗ eAll1.toLinearMap := by
      intro n; induction n with
      | zero => ext x; rfl
      | succ n ih =>
        rw [pow_succ', pow_succ']
        change eAll1.toLinearMap ∘ₗ (T_Mcos ∘ₗ (T_Mcos ^ n)) = (T_H1_K ∘ₗ (T_H1_K ^ n)) ∘ₗ eAll1.toLinearMap
        rw [← LinearMap.comp_assoc, heAll1_T, LinearMap.comp_assoc, ih, ← LinearMap.comp_assoc]
    ext y
    obtain ⟨x, rfl⟩ := eAll1.surjective y
    have h1 := LinearMap.congr_fun (hpow d) x
    simp only [LinearMap.comp_apply, hT_Mcos_d, Module.End.one_apply] at h1
    exact h1.symm
  have hFin_H1K : Module.Finite (ZMod 3)
      ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} (ZMod 3)) 1).obj
        (openCurveSelfMapCohomology C_K.q C_K.j)) := Module.Finite.equiv eAll1
  have hbc_pow_k : ∀ {M : Type 1} [AddCommGroup M] [Module (ZMod 3) M] (T : M →ₗ[ZMod 3] M),
      T ^ d = 1 → (T.baseChange k) ^ d = 1 := by
    intro M _ _ T hTd
    have hpow : ∀ n : ℕ, (T.baseChange k) ^ n = (T ^ n).baseChange k := by
      intro n; induction n with
      | zero =>
        refine LinearMap.ext fun z => ?_
        induction z using TensorProduct.inductionOn with
        | tmul c v => simp
        | add x y hx hy => rw [map_add, map_add, hx, hy]
      | succ n ih =>
        rw [pow_succ', pow_succ', ih]
        refine LinearMap.ext fun z => ?_
        induction z using TensorProduct.inductionOn with
        | tmul c v => simp [Module.End.mul_apply]
        | add x y hx hy => rw [map_add, map_add, hx, hy]
    rw [hpow d, hTd]
    refine LinearMap.ext fun z => ?_
    induction z using TensorProduct.inductionOn with
    | tmul c v => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  -- Eigenspace of `T_Mcos.baseChange k` = eigenspace of `T_H1_K.baseChange k` = sum of `S_K` + `Pic(C_K)[3]` eigenspaces!
  have hMcos_eq_H1K : Module.finrank k (LinearMap.ker (T_Mcos.baseChange k - (μ j₀ : k) • LinearMap.id)) =
      Module.finrank k (LinearMap.ker (T_H1_K.baseChange k - (μ j₀ : k) • LinearMap.id)) := by
    let eK := TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl k k) eAll1
    have heK_comm : ∀ z, eK (T_Mcos.baseChange k z) = T_H1_K.baseChange k (eK z) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul c v =>
        simp only [eK, TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply,
          LinearMap.baseChange_tmul]
        congr 1; exact LinearMap.congr_fun heAll1_T v
      | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    let eKer : LinearMap.ker (T_Mcos.baseChange k - (μ j₀ : k) • LinearMap.id) ≃ₗ[k]
        LinearMap.ker (T_H1_K.baseChange k - (μ j₀ : k) • LinearMap.id) :=
      { toFun := fun ⟨z, hz⟩ => ⟨eK z, by
          simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
            LinearMap.id_apply, sub_eq_zero] at hz ⊢
          rw [← heK_comm, hz, map_smul]⟩
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
        map_smul' := fun c _ => Subtype.ext (map_smul _ c _)
        invFun := fun ⟨w, hw⟩ => ⟨eK.symm w, by
          simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
            LinearMap.id_apply, sub_eq_zero] at hw ⊢
          apply eK.injective
          rw [heK_comm, map_smul, eK.apply_symm_apply, hw]⟩
        left_inv := fun _ => Subtype.ext (eK.symm_apply_apply _)
        right_inv := fun _ => Subtype.ext (eK.apply_symm_apply _) }
    exact eKer.finrank_eq
  let T_SK_mod3 : (S_K → ZMod 3) →ₗ[ZMod 3] (S_K → ZMod 3) :=
    { toFun := fun f y => f (σ_K y), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let T_SKq_mod3 : ((S_K → ZMod 3) ⧸ LinearMap.range (constPointMapMod3 S_K)) →ₗ[ZMod 3]
      ((S_K → ZMod 3) ⧸ LinearMap.range (constPointMapMod3 S_K)) :=
    Submodule.mapQ _ _ T_SK_mod3 (by rintro _ ⟨c, rfl⟩; exact ⟨c, rfl⟩)
  let T_Pic_mod3 : Submodule.torsionBy ℤ (Stacks.Picard.ofScheme C_K.Vb) 3 →ₗ[ZMod 3]
      Submodule.torsionBy ℤ (Stacks.Picard.ofScheme C_K.Vb) 3 :=
    addMonoidHomToZMod3LinearMap
      (Stacks.Picard.torsionByRestrict (A := Stacks.Picard.ofScheme C_K.Vb)
        (Stacks.Picard.schemePullbackClassHom Ψ₀.hom) 3)
  have hH1K_split : Module.finrank k (LinearMap.ker (T_H1_K.baseChange k - (μ j₀ : k) • LinearMap.id)) =
      Module.finrank k (LinearMap.ker (T_SKq_mod3.baseChange k - (μ j₀ : k) • LinearMap.id)) +
      Module.finrank k (LinearMap.ker (T_Pic_mod3.baseChange k - (μ j₀ : k) • LinearMap.id)) := by
    have hFlat : Module.Flat (ZMod 3) k := Module.Flat.of_free
    have hf_inj : Function.Injective (αK.baseChange k) :=
      Module.Flat.lTensor_preserves_injective_linearMap αK hαK_inj
    have hg_surj : Function.Surjective (βK.baseChange k) := LinearMap.lTensor_surjective k hβK_surj
    have hex_k : LinearMap.range (αK.baseChange k) = LinearMap.ker (βK.baseChange k) := by
      have hlt : LinearMap.range (LinearMap.lTensor k αK) = LinearMap.ker (LinearMap.lTensor k βK) :=
        (LinearMap.exact_iff.mp (lTensor_exact k (LinearMap.exact_iff.mpr hexK.symm) hβK_surj)).symm
      exact Submodule.ext fun z => SetLike.ext_iff.mp hlt z
    have hα_bc : αK.baseChange k ∘ₗ T_SKq_mod3.baseChange k = T_H1_K.baseChange k ∘ₗ αK.baseChange k := by
      refine LinearMap.ext fun z => ?_
      induction z using TensorProduct.inductionOn with
      | tmul c v =>
        simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul]
        congr 1; exact LinearMap.congr_fun hαK_T v
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    have hβ_bc : βK.baseChange k ∘ₗ T_H1_K.baseChange k = T_Pic_mod3.baseChange k ∘ₗ βK.baseChange k := by
      refine LinearMap.ext fun z => ?_
      induction z using TensorProduct.inductionOn with
      | tmul c v =>
        simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul]
        congr 1; exact LinearMap.congr_fun hβK_T v
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    have hμd : (μ j₀) ^ d = 1 := Units.ext (by simp [Units.val_pow_eq_pow_val, hprim_k.pow_eq_one])
    have hTPic_bc_d : T_Pic_mod3.baseChange k ^ d = 1 := by
      have hpow : ∀ n : ℕ, T_Pic_mod3.baseChange k ^ n = (T_Pic_mod3 ^ n).baseChange k := by
        intro n; induction n with
        | zero =>
          refine LinearMap.ext fun z => ?_
          induction z using TensorProduct.inductionOn with
          | tmul c v => rw [pow_zero, pow_zero, Module.End.one_apply, LinearMap.baseChange_tmul, Module.End.one_apply]
          | add x y hx hy => rw [map_add, map_add, hx, hy]
        | succ n ih =>
          rw [pow_succ', pow_succ', ih]
          refine LinearMap.ext fun z => ?_
          induction z using TensorProduct.inductionOn with
          | tmul c v =>
            rw [Module.End.mul_apply, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
              LinearMap.baseChange_tmul, Module.End.mul_apply]
          | add x y hx hy => rw [map_add, map_add, hx, hy]
      rw [hpow d, hTPic_K_d]
      refine LinearMap.ext fun z => ?_
      induction z using TensorProduct.inductionOn with
      | tmul c v => rw [LinearMap.baseChange_tmul, Module.End.one_apply, Module.End.one_apply]
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    exact finrank_ker_sub_smul_of_equivariant_shortExact (αK.baseChange k) (βK.baseChange k)
      hf_inj hg_surj hex_k (T_SKq_mod3.baseChange k) (T_H1_K.baseChange k) (T_Pic_mod3.baseChange k)
      hα_bc hβ_bc d hd_k (hbc_pow_k T_H1_K hTH1_K_d) hTPic_bc_d (μ j₀) hμd
  -- Now compare char-0 `H_c^1(C \ S, K_big) ⊗ ρ₀` invariants via `finrank_invariants_tensor_indFun_oneDim_eq` + Chunk 1.5C!
  obtain ⟨⟨ePic_Q, hePic_Q⟩, ⟨eS_Q, heS_Q⟩⟩ :=
    intermediateCover_charZero_comparison gX jU hfU G.cover.hom I.hom C C_K q_C hqC_fb hqC_q
      act hact_fb K_sub j₀.1 hK_inv I.a₀ I.a₀_comp_hom hj0_comm heL_K S hS_iff S_K hSK_iff
  let T_SK_Q : (S_K → ℚ_[3]) →ₗ[ℚ_[3]] (S_K → ℚ_[3]) :=
    { toFun := fun f y => f (σ_K y), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let T_SKq_Q : ((S_K → ℚ_[3]) ⧸ LinearMap.range (constPointMap S_K 3)) →ₗ[ℚ_[3]]
      ((S_K → ℚ_[3]) ⧸ LinearMap.range (constPointMap S_K 3)) :=
    Submodule.mapQ _ _ T_SK_Q (by rintro _ ⟨c, rfl⟩; exact ⟨c, rfl⟩)
  have hChar0_1_eq : Module.finrank K_big
      (Swan.invariantsSubmodule (openCompactTensorRep act S hS_act 3 K_big ρ₀ 1) ⊤) =
      Module.finrank K_big (LinearMap.ker (T_SKq_Q.baseChange K_big - (μ₀ j₀ : K_big) • LinearMap.id)) +
      Module.finrank K_big (LinearMap.ker
        ((picardTateRatMap (ℓ := 3) (Stacks.Picard.schemePullbackClassHom Ψ₀.hom)).baseChange K_big -
          (μ₀ j₀ : K_big) • LinearMap.id)) := by
    have h3K : (3 : K) ≠ 0 := by
      have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
      intro h3
      have h1 : (1 : K) = 0 := by
        have : (3 : K) = (2 : K) + 1 := by norm_num
        rw [this, h2, zero_add] at h3; exact h3
      exact one_ne_zero h1
    have : Module.Finite ℚ_[3] (curveOpenCompactCohomologyRat C.Vb S 3 1) :=
      finiteDimensional_curveOpenCompactCohomologyRat 3 h3K C.q S 1
    have : Module.Finite K_big (K_big ⊗[ℚ_[3]] curveOpenCompactCohomologyRat C.Vb S 3 1) := inferInstance
    let ρH1 : Representation K_big H (K_big ⊗[ℚ_[3]] curveOpenCompactCohomologyRat C.Vb S 3 1) :=
      { toFun := fun h => (openCompactCohomologyRep act S hS_act 3 1 h).baseChange K_big
        map_one' := by
          refine LinearMap.ext fun z => ?_
          induction z using TensorProduct.inductionOn with
          | tmul c v => simp
          | add x y hx hy => rw [map_add, map_add, hx, hy]
        map_mul' := fun h₁ h₂ => by
          refine LinearMap.ext fun z => ?_
          induction z using TensorProduct.inductionOn with
          | tmul c v => simp [Module.End.mul_apply]
          | add x y hx hy => rw [map_add, map_add, hx, hy] }
    -- Apply `finrank_invariants_tensor_indFun_oneDim_eq` with generator `j₀⁻¹`!
    have hgen2_0 : ∀ j : J, ∃ (k' : MonoidHom.ker μ₀) (n : ℕ), j = k'.1 * (j₀⁻¹) ^ n := fun j => by
      obtain ⟨k', n, hj⟩ := hgen2 j
      exact ⟨⟨k'.1, hker_eq.symm ▸ k'.2⟩, n, hj⟩
    have hfrob := finrank_invariants_tensor_indFun_oneDim_eq ρH1 J μ₀ j₀⁻¹ hgen2_0
    have hrep_eq : ρH1.tprod ρ₀ = openCompactTensorRep act S hS_act 3 K_big ρ₀ 1 := rfl
    rw [← hrep_eq, hfrob]
    -- Now identify `(ρH1 j₀⁻¹)` on `Swan.invariantsSubmodule ρH1 ((ker μ₀).map J.subtype)`
    -- with `K_big ⊗ ((T_SKq_Q) × (picardTateRatMap Ψ₀))`!
    have hKsub_eq : (MonoidHom.ker μ₀).map J.subtype = K_sub := by rw [hker_eq]
    -- Transport `K_big ⊗ ((S_K → ℚ_[3])/const × picardTateRat C_K.Vb 3) ≃ₗ[K_big] Swan.invariantsSubmodule ρH1 K_sub`!
    let V_SK := (S_K → ℚ_[3]) ⧸ LinearMap.range (constPointMap S_K 3)
    let V_PicK := picardTateRat C_K.Vb 3
    let eQ_prod : (V_SK × V_PicK) ≃ₗ[ℚ_[3]]
        Swan.invariantsSubmodule (openCompactCohomologyRep act S hS_act 3 1) K_sub :=
      { toFun := fun p => ⟨(ULift.up (eS_Q p.1).1, (ePic_Q p.2).1), fun k' => by
          apply Prod.ext
          · apply ULift.ext; exact (eS_Q p.1).2 k'
          · exact (ePic_Q p.2).2 k'⟩
        map_add' := fun a b => Subtype.ext (Prod.ext (ULift.ext (congrArg Subtype.val (map_add eS_Q a.1 b.1)))
          (congrArg Subtype.val (map_add ePic_Q a.2 b.2)))
        map_smul' := fun c a => Subtype.ext (Prod.ext (ULift.ext (congrArg Subtype.val (map_smul eS_Q c a.1)))
          (congrArg Subtype.val (map_smul ePic_Q c a.2)))
        invFun := fun z => (eS_Q.symm ⟨z.1.1.down, fun k' => congrArg (fun p => p.1.down) (z.2 k')⟩,
          ePic_Q.symm ⟨z.1.2, fun k' => congrArg Prod.snd (z.2 k')⟩)
        left_inv := fun p => Prod.ext (eS_Q.symm_apply_apply p.1) (ePic_Q.symm_apply_apply p.2)
        right_inv := fun z => Subtype.ext (Prod.ext (ULift.ext (congrArg Subtype.val (eS_Q.apply_symm_apply _)))
          (congrArg Subtype.val (ePic_Q.apply_symm_apply _))) }
    -- Base-change `K_sub`-invariants from `ℚ_[3]` to `K_big` (`avgProj` commutes with `baseChange K_big`)!
    have hcardK_Q : (Nat.card K_sub : ℚ_[3]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos (α := K_sub)).ne'
    have hcardK_B : (Nat.card K_sub : K_big) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos (α := K_sub)).ne'
    let ιQ : (V_SK × V_PicK) →ₗ[ℚ_[3]] curveOpenCompactCohomologyRat C.Vb S 3 1 :=
      (Swan.invariantsSubmodule (openCompactCohomologyRep act S hS_act 3 1) K_sub).subtype.comp
        eQ_prod.toLinearMap
    let pQ : curveOpenCompactCohomologyRat C.Vb S 3 1 →ₗ[ℚ_[3]] (V_SK × V_PicK) :=
      eQ_prod.symm.toLinearMap.comp
        (LinearMap.codRestrict (Swan.invariantsSubmodule (openCompactCohomologyRep act S hS_act 3 1) K_sub)
          (Swan.avgProj (openCompactCohomologyRep act S hS_act 3 1) K_sub hcardK_Q)
          (fun v => (Swan.range_avgProj_eq_invariants (openCompactCohomologyRep act S hS_act 3 1) K_sub hcardK_Q) ▸ ⟨v, rfl⟩))
    have hpιQ : pQ.comp ιQ = LinearMap.id := by
      refine LinearMap.ext fun v => ?_
      simp only [pQ, ιQ, LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.coe_subtype,
        LinearMap.id_apply]
      have hfix : Swan.avgProj (openCompactCohomologyRep act S hS_act 3 1) K_sub hcardK_Q (eQ_prod v).1 =
          (eQ_prod v).1 := by
        have hmem : (eQ_prod v).1 ∈ LinearMap.range
            (Swan.avgProj (openCompactCohomologyRep act S hS_act 3 1) K_sub hcardK_Q) :=
          (Swan.range_avgProj_eq_invariants (openCompactCohomologyRep act S hS_act 3 1) K_sub hcardK_Q).symm ▸ (eQ_prod v).2
        obtain ⟨w, hw⟩ := hmem
        rw [← hw]
        exact LinearMap.congr_fun (Swan.avgProj_idempotent (openCompactCohomologyRep act S hS_act 3 1) K_sub hcardK_Q) w
      exact (congrArg eQ_prod.symm (Subtype.ext hfix)).trans (eQ_prod.symm_apply_apply v)
    have hιpQ : ιQ.comp pQ = Swan.avgProj (openCompactCohomologyRep act S hS_act 3 1) K_sub hcardK_Q := by
      refine LinearMap.ext fun v => ?_
      simp [ιQ, pQ]
    have havg_bc : (Swan.avgProj (openCompactCohomologyRep act S hS_act 3 1) K_sub hcardK_Q).baseChange K_big =
        Swan.avgProj ρH1 K_sub hcardK_B := by
      rw [Swan.avgProj_eq_sum, Swan.avgProj_eq_sum]
      refine LinearMap.ext fun z => ?_
      induction z using TensorProduct.inductionOn with
      | tmul c v =>
        simp only [LinearMap.baseChange_tmul, LinearMap.smul_apply, LinearMap.sum_apply,
          TensorProduct.tmul_smul, TensorProduct.tmul_sum]
        rw [← IsScalarTower.algebraMap_smul K_big (Nat.card K_sub : ℚ_[3])⁻¹, map_inv₀, map_natCast]
        rfl
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    let eK_inv : (K_big ⊗[ℚ_[3]] (V_SK × V_PicK)) ≃ₗ[K_big]
        Swan.invariantsSubmodule ρH1 ((MonoidHom.ker μ₀).map J.subtype) :=
      { toFun := fun z => ⟨ιQ.baseChange K_big z, by
          rw [hKsub_eq, ← Swan.range_avgProj_eq_invariants ρH1 K_sub hcardK_B, ← havg_bc, ← hιpQ]
          refine ⟨ιQ.baseChange K_big z, ?_⟩
          rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, LinearMap.comp_assoc, hpιQ,
            LinearMap.comp_id]⟩
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
        map_smul' := fun c _ => Subtype.ext (map_smul _ c _)
        invFun := fun w => pQ.baseChange K_big w.1
        left_inv := fun z => by
          dsimp only
          rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hpιQ, LinearMap.baseChange_id,
            LinearMap.id_apply]
        right_inv := fun w => Subtype.ext (by
          dsimp only
          rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hιpQ, havg_bc]
          have hw : w.1 ∈ LinearMap.range (Swan.avgProj ρH1 K_sub hcardK_B) :=
            (Swan.range_avgProj_eq_invariants ρH1 K_sub hcardK_B).symm ▸ (hKsub_eq ▸ w.2)
          obtain ⟨u, hu⟩ := hw
          rw [← hu]
          exact LinearMap.congr_fun (Swan.avgProj_idempotent ρH1 K_sub hcardK_B) u) }
    let T_PicK_Q : V_PicK →ₗ[ℚ_[3]] V_PicK :=
      picardTateRatMap (ℓ := 3) (Stacks.Picard.schemePullbackClassHom Ψ₀.hom)
    let T_prod : (V_SK × V_PicK) →ₗ[ℚ_[3]] (V_SK × V_PicK) := LinearMap.prodMap T_SKq_Q T_PicK_Q
    have hcomm_prod : ∀ z, (eK_inv (T_prod.baseChange K_big z)).1 = ρH1 (j₀⁻¹ : J).1 (eK_inv z).1 := by
      intro z
      rw [Subgroup.coe_inv]
      induction z using TensorProduct.inductionOn with
      | tmul c p =>
        simp only [eK_inv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.baseChange_tmul, ρH1]
        congr 1
        apply Prod.ext
        · apply ULift.ext; exact heS_Q p.1
        · exact hePic_Q p.2
      | add x y hx hy =>
        rw [map_add, map_add, map_add]
        change (eK_inv (T_prod.baseChange K_big x)).1 + (eK_inv (T_prod.baseChange K_big y)).1 =
          ρH1 j₀⁻¹ ((eK_inv x).1 + (eK_inv y).1)
        rw [map_add, hx, hy]
    -- Transport `ker (ρH1 (j₀⁻¹ : J) - (μ₀ (j₀⁻¹)⁻¹) • id)` across `eK_inv` and split product!
    have hinv_j0 : ∀ v ∈ Swan.invariantsSubmodule ρH1 ((MonoidHom.ker μ₀).map J.subtype),
        ρH1 (j₀⁻¹ : J).1 v ∈ Swan.invariantsSubmodule ρH1 ((MonoidHom.ker μ₀).map J.subtype) := fun v hv => by
      have heq : v = (eK_inv (eK_inv.symm ⟨v, hv⟩)).1 :=
        (congrArg Subtype.val (eK_inv.apply_symm_apply ⟨v, hv⟩)).symm
      rw [heq, ← hcomm_prod]
      exact (eK_inv _).2
    let eKerProd : LinearMap.ker (T_prod.baseChange K_big - (μ₀ j₀ : K_big) • LinearMap.id) ≃ₗ[K_big]
        LinearMap.ker ((ρH1 (j₀⁻¹ : J).1).restrict hinv_j0 - ((μ₀ (j₀⁻¹)⁻¹ : K_bigˣ) : K_big) • LinearMap.id) :=
      { toFun := fun ⟨z, hz⟩ => ⟨eK_inv z, by
          simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
            LinearMap.id_apply, sub_eq_zero, inv_inv] at hz ⊢
          apply Subtype.ext
          change ρH1 (j₀⁻¹ : J).1 (eK_inv z).1 = (μ₀ j₀ : K_big) • (eK_inv z).1
          rw [← hcomm_prod, hz, map_smul]; rfl⟩
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
        map_smul' := fun c _ => Subtype.ext (map_smul _ c _)
        invFun := fun ⟨w, hw⟩ => ⟨eK_inv.symm w, by
          simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
            LinearMap.id_apply, sub_eq_zero, inv_inv] at hw ⊢
          apply eK_inv.injective
          apply Subtype.ext
          rw [hcomm_prod, map_smul, eK_inv.apply_symm_apply]
          exact congrArg Subtype.val hw⟩
        left_inv := fun _ => Subtype.ext (eK_inv.symm_apply_apply _)
        right_inv := fun _ => Subtype.ext (eK_inv.apply_symm_apply _) }
    rw [← eKerProd.finrank_eq]
    -- Split `K_big ⊗ (V_SK × V_PicK) ≃ (K_big ⊗ V_SK) × (K_big ⊗ V_PicK)`!
    let eSplit : (K_big ⊗[ℚ_[3]] (V_SK × V_PicK)) ≃ₗ[K_big]
        ((K_big ⊗[ℚ_[3]] V_SK) × (K_big ⊗[ℚ_[3]] V_PicK)) :=
      TensorProduct.prodRight ℚ_[3] K_big K_big V_SK V_PicK
    have heSplit_T : ∀ z, eSplit (T_prod.baseChange K_big z) =
        (LinearMap.prodMap (T_SKq_Q.baseChange K_big) (T_PicK_Q.baseChange K_big)) (eSplit z) := by
      intro z; induction z using TensorProduct.inductionOn with
      | tmul c p => simp [eSplit, T_prod]
      | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    let eKerSplit : LinearMap.ker (T_prod.baseChange K_big - (μ₀ j₀ : K_big) • LinearMap.id) ≃ₗ[K_big]
        (LinearMap.ker (T_SKq_Q.baseChange K_big - (μ₀ j₀ : K_big) • LinearMap.id) ×
         LinearMap.ker (T_PicK_Q.baseChange K_big - (μ₀ j₀ : K_big) • LinearMap.id)) :=
      { toFun := fun ⟨z, hz⟩ =>
          (⟨(eSplit z).1, by
            simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
              LinearMap.id_apply, sub_eq_zero] at hz ⊢
            have h1 := congrArg Prod.fst ((heSplit_T z).symm.trans (by rw [hz, map_smul]))
            simpa using h1⟩,
           ⟨(eSplit z).2, by
            simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
              LinearMap.id_apply, sub_eq_zero] at hz ⊢
            have h2 := congrArg Prod.snd ((heSplit_T z).symm.trans (by rw [hz, map_smul]))
            simpa using h2⟩)
        map_add' := fun _ _ => Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp))
        map_smul' := fun c _ => Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp))
        invFun := fun p => ⟨eSplit.symm (p.1.1, p.2.1), by
          simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
            LinearMap.id_apply, sub_eq_zero]
          apply eSplit.injective
          rw [heSplit_T, map_smul, eSplit.apply_symm_apply]
          apply Prod.ext
          · have h1 := p.1.2
            simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
              LinearMap.id_apply, sub_eq_zero] at h1
            exact h1
          · have h2 := p.2.2
            simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
              LinearMap.id_apply, sub_eq_zero] at h2
            exact h2⟩
        left_inv := fun z => Subtype.ext (by simp)
        right_inv := fun p => Prod.ext (Subtype.ext (by simp))
          (Subtype.ext (by simp)) }
    have : Module.Finite ℚ_[3] (V_SK × V_PicK) :=
      Module.Finite.of_injective ιQ (fun a b hab => by
        have h := congrArg pQ hab
        change (pQ.comp ιQ) a = (pQ.comp ιQ) b at h
        rwa [hpιQ] at h)
    have : Module.Finite ℚ_[3] V_PicK :=
      Module.Finite.of_surjective (LinearMap.snd ℚ_[3] V_SK V_PicK) Prod.snd_surjective
    have : Module.Finite K_big (K_big ⊗[ℚ_[3]] V_PicK) := inferInstance
    rw [eKerSplit.finrank_eq, Module.finrank_prod]
  -- Combine `i = 0, 1, 2` with `hGOS0` (injective `ℤ → K_big`)!
  have hMod3_1_eq : Module.finrank (ZMod 3) ((HcMod3 fU jU_comp 1).obj (descentSheafMod3 G N ρN)) =
      Module.finrank (ZMod 3) k *
        Module.finrank K_big
          (Swan.invariantsSubmodule (openCompactTensorRep act S hS_act 3 K_big ρ₀ 1) ⊤) := by
    rw [hMod3_1_step.2, hMcos_eq_H1K, hH1K_split, hChar0_1_eq]
    congr 1
    exact congrArg₂ (· + ·) hS_eig_eq hPic_eig_eq
  have hfin_ρ₀ : Module.finrank K_big (Brauer.IndFun J (Brauer.ofOneDim K_big μ₀)) =
      Nat.card (H ⧸ J) := by
    rw [(Brauer.indFunLinearEquiv J (Brauer.ofOneDim K_big μ₀)).finrank_eq,
      Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Module.finrank_self,
      smul_eq_mul, mul_one, Nat.card_eq_fintype_card]
  have hChar0_rat :
      ((Module.finrank K_big (Swan.invariantsSubmodule (openCompactTensorRep act S hS_act 3 K_big ρ₀ 0) ⊤) : ℚ) -
       (Module.finrank K_big (Swan.invariantsSubmodule (openCompactTensorRep act S hS_act 3 K_big ρ₀ 1) ⊤) : ℚ) +
       (Module.finrank K_big (Swan.invariantsSubmodule (openCompactTensorRep act S hS_act 3 K_big ρ₀ 2) ⊤) : ℚ)) =
      (Nat.card (H ⧸ J) : ℚ) * (2 - 2 * (genus gX : ℚ) - (B.card : ℚ)) -
      ∑ x ∈ B.attach, Swan.swanConductor (curveRamificationFiltration 2 C.q act (y_x x))
        (ρ₀.comp (act.stabilizer (y_x x)).subtype) := by
    have : CharZero K_big := charZero_of_injective_algebraMap (algebraMap ℚ_[3] K_big).injective
    apply Rat.cast_injective (α := K_big)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      pow_one, one_mul, neg_one_mul, even_two, Even.neg_pow, one_pow, hfin_ρ₀] at hGOS0
    push_cast at hGOS0 ⊢
    linear_combination hGOS0
  rw [hMod3_0, hMod3_1_eq, hMod3_2_eq, ← hChar0_2_eq]
  simp_rw [hSwan_eq]
  rw [← hChar0_rat, hChar0_0]
  push_cast
  ring

set_option maxHeartbeats 600000 in
/-- **Mod-3 1D Grothendieck–Ogg–Shafarevich Formula for Descent Sheaves on Open Curves**:
For any smooth proper curve `gX : X ⟶ Spec K` (`CharP K 2`, `IsAlgClosed K`), nonempty open
`jU : U ⟶ X` with nonempty finite closed complement `B`, connected finite étale Galois cover
`G : EtaleGaloisCovering U H` with compactification `C`, and finite-dimensional
`ZMod 3[H]`-representation `(N, ρ)`:
`h_c^0(U, D(N)) - h_c^1(U, D(N)) + h_c^2(U, D(N)) = dim(N) * (2 - 2 g(X) - |B|) - ∑_{x ∈ B} Sw_x(ρ)`. -/
theorem gos_mod3_lisse_open_curve_descent
    {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    {X U : Scheme.{0}} (gX : X ⟶ Spec (.of K))
    [IsCurve K gX] [Smooth gX] [IsProper gX]
    (jU : U ⟶ X) [IsOpenImmersion jU] [Nonempty U]
    {fU : U ⟶ Spec (.of K)} (hfU : jU ≫ gX = fU)
    [LocallyOfFiniteType fU] [QuasiCompact fU] [IsSeparated fU]
    (jU_comp : CompactificationOf (Over.mk fU))
    (B : Finset (Stacks.Zeta.ClosedPoint X))
    (hB : ∀ x : Stacks.Zeta.ClosedPoint X, x ∈ B ↔ x.1 ∉ Set.range jU.base)
    (hB_ne : B.Nonempty)
    {H : Type} [Group H] [Fintype H]
    (G : EtaleGaloisCovering U H) [IsFinite G.cover.hom] [ConnectedSpace G.cover.left]
    (C : CoverCompactification K gX jU G.cover.hom)
    (y_x : {x : Stacks.Zeta.ClosedPoint X // x ∈ B} → Stacks.Zeta.ClosedPoint C.Vb)
    (hy_x : ∀ x : {x : Stacks.Zeta.ClosedPoint X // x ∈ B}, C.fb.base (y_x x).1 = x.1.1)
    {N : Type 1} [AddCommGroup N] [Module (ZMod 3) N] [Module.Finite (ZMod 3) N]
    (ρ : Representation (ZMod 3) H N) :
    let act := etaleGaloisCurveAutAction gX jU hfU G C
    IsZero ((HcMod3 fU jU_comp 0).obj (descentSheafMod3 G N ρ)) ∧
    (∀ i : ℤ, Module.Finite (ZMod 3) ((HcMod3 fU jU_comp i).obj (descentSheafMod3 G N ρ))) ∧
    Module.finrank (ZMod 3) ((HcMod3 fU jU_comp 2).obj (descentSheafMod3 G N ρ)) =
      Module.finrank (ZMod 3) (Swan.coinvQuot ρ) ∧
    ((Module.finrank (ZMod 3) ((HcMod3 fU jU_comp 0).obj (descentSheafMod3 G N ρ)) : ℚ) -
     (Module.finrank (ZMod 3) ((HcMod3 fU jU_comp 1).obj (descentSheafMod3 G N ρ)) : ℚ) +
     (Module.finrank (ZMod 3) ((HcMod3 fU jU_comp 2).obj (descentSheafMod3 G N ρ)) : ℚ) =
      (Module.finrank (ZMod 3) N : ℚ) * (2 - 2 * (genus gX : ℚ) - (B.card : ℚ)) -
      ∑ x ∈ B.attach, Swan.swanConductor (curveRamificationFiltration 2 C.q act (y_x x))
        (ρ.comp (act.stabilizer (y_x x)).subtype)) := by
  intro act
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hB_compl_ne : Nonempty ((Set.range jU.base)ᶜ : Set X) := by
    obtain ⟨x, hx⟩ := hB_ne; exact ⟨⟨x.1, (hB x).mp hx⟩⟩
  have hdimU : topologicalKrullDim U ≤ ((1 : ℕ) : WithBot ℕ∞) :=
    (topologicalKrullDim_le_of_etale jU).trans (Stacks.Zeta.topologicalKrullDim_le_one gX)
  obtain ⟨hZero0, hFinAll⟩ := module_finite_HcMod3_descentSheaf gX jU hB_compl_ne hfU jU_comp G ρ
  obtain ⟨_, hHc2⟩ := finrank_HcMod3_two_descentSheaf_eq_coinv gX jU hB_compl_ne hfU jU_comp G ρ
  refine ⟨hZero0, hFinAll, hHc2, ?_⟩
  -- Pick cyclotomic DVR `R` with finite residue field `k` of char `3` and primitive `|H|`-th root `ζ`!
  obtain ⟨R, _, _, _, _, _, _, ζ, hζ⟩ :=
    Brauer.exists_dvr_with_roots_of_unity 3 (Fintype.card H) Fintype.card_pos
  let k : Type := IsLocalRing.ResidueField R
  let _ : Algebra (ZMod 3) k := ZMod.algebra k 3
  have hFinK : Module.Finite (ZMod 3) k := Module.Finite.of_finite
  have hpos_k : 0 < Module.finrank (ZMod 3) k := Module.finrank_pos
  -- Restrict any `k[H]`-representation to `ZMod 3` (lifted to `Type 1`).
  let restrictRep : ∀ {V : Type} [AddCommGroup V] [Module k V],
      Representation k H V →
      letI : Module (ZMod 3) (ULift.{1} V) := Module.compHom (ULift.{1} V) (algebraMap (ZMod 3) k)
      Representation (ZMod 3) H (ULift.{1} V) := fun {V} _ _ σ =>
    letI : Module (ZMod 3) (ULift.{1} V) := Module.compHom (ULift.{1} V) (algebraMap (ZMod 3) k)
    { toFun := fun h =>
        { toFun := fun x => ULift.up (σ h x.down)
          map_add' := fun x y => by apply ULift.ext; exact map_add (σ h) x.down y.down
          map_smul' := fun r x => by apply ULift.ext; exact map_smul (σ h) (algebraMap (ZMod 3) k r) x.down }
      map_one' := by ext x; change σ 1 x.down = x.down; rw [map_one]; rfl
      map_mul' := fun h₁ h₂ => by ext x; change σ (h₁ * h₂) x.down = σ h₁ (σ h₂ x.down); rw [map_mul]; rfl }
  -- Define `Φ_LHS, Φ_RHS : Brauer.StdRep k H → ℚ` and lift to `Brauer.K0Rep k H →+ ℚ`!
  let Φ_LHS : Brauer.StdRep k H → ℚ := fun r =>
    letI : Module (ZMod 3) (ULift.{1} (Fin r.dim → k)) :=
      Module.compHom (ULift.{1} (Fin r.dim → k)) (algebraMap (ZMod 3) k)
    (Module.finrank (ZMod 3) ((HcMod3 fU jU_comp 0).obj (descentSheafMod3 G _ (restrictRep r.ρ))) : ℚ) -
    (Module.finrank (ZMod 3) ((HcMod3 fU jU_comp 1).obj (descentSheafMod3 G _ (restrictRep r.ρ))) : ℚ) +
    (Module.finrank (ZMod 3) ((HcMod3 fU jU_comp 2).obj (descentSheafMod3 G _ (restrictRep r.ρ))) : ℚ)
  let Φ_RHS : Brauer.StdRep k H → ℚ := fun r =>
    (Module.finrank (ZMod 3) k : ℚ) * (
      (r.dim : ℚ) * (2 - 2 * (genus gX : ℚ) - (B.card : ℚ)) -
      ∑ x ∈ B.attach, Swan.swanConductor (curveRamificationFiltration 2 C.q act (y_x x))
        (r.ρ.comp (act.stabilizer (y_x x)).subtype))
  have hLHS_equiv : ∀ {V₁ V₂ : Type} [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
      {σ₁ : Representation k H V₁} {σ₂ : Representation k H V₂}
      (e : σ₁.Equiv σ₂),
      letI : Module (ZMod 3) (ULift.{1} V₁) := Module.compHom _ (algebraMap (ZMod 3) k)
      letI : Module (ZMod 3) (ULift.{1} V₂) := Module.compHom _ (algebraMap (ZMod 3) k)
      ((Module.finrank (ZMod 3) ((HcMod3 fU jU_comp 0).obj (descentSheafMod3 G _ (restrictRep σ₁))) : ℚ) -
       (Module.finrank (ZMod 3) ((HcMod3 fU jU_comp 1).obj (descentSheafMod3 G _ (restrictRep σ₁))) : ℚ) +
       (Module.finrank (ZMod 3) ((HcMod3 fU jU_comp 2).obj (descentSheafMod3 G _ (restrictRep σ₁))) : ℚ)) =
      ((Module.finrank (ZMod 3) ((HcMod3 fU jU_comp 0).obj (descentSheafMod3 G _ (restrictRep σ₂))) : ℚ) -
       (Module.finrank (ZMod 3) ((HcMod3 fU jU_comp 1).obj (descentSheafMod3 G _ (restrictRep σ₂))) : ℚ) +
       (Module.finrank (ZMod 3) ((HcMod3 fU jU_comp 2).obj (descentSheafMod3 G _ (restrictRep σ₂))) : ℚ)) := by
    intro V₁ V₂ _ _ _ _ σ₁ σ₂ e
    let _ : Module (ZMod 3) (ULift.{1} V₁) := Module.compHom _ (algebraMap (ZMod 3) k)
    let _ : Module (ZMod 3) (ULift.{1} V₂) := Module.compHom _ (algebraMap (ZMod 3) k)
    let fZ : ULift.{1} V₁ →ₗ[ZMod 3] ULift.{1} V₂ :=
      { toFun := fun x => ULift.up (e.toLinearEquiv x.down)
        map_add' := fun _ _ => ULift.ext (map_add _ _ _)
        map_smul' := fun r x => ULift.ext (map_smul e.toLinearEquiv (algebraMap (ZMod 3) k r) x.down) }
    have hfZ_eq : ∀ h x, fZ (restrictRep σ₁ h x) = restrictRep σ₂ h (fZ x) := fun h x =>
      ULift.ext (LinearMap.congr_fun (e.isIntertwining' h) x.down)
    have hfZ_bij : Function.Bijective fZ :=
      ⟨fun a b h => ULift.ext (e.toLinearEquiv.injective (congrArg ULift.down h)),
       fun y => ⟨ULift.up (e.toLinearEquiv.symm y.down), ULift.ext (e.toLinearEquiv.apply_symm_apply _)⟩⟩
    have : IsIso (G.descentSheafMap (ρ₁ := restrictRep σ₁) (ρ₂ := restrictRep σ₂) fZ hfZ_eq) :=
      G.isIso_descentSheafMap fZ hfZ_eq hfZ_bij
    let eS := asIso (G.descentSheafMap (ρ₁ := restrictRep σ₁) (ρ₂ := restrictRep σ₂) fZ hfZ_eq)
    have hfin : ∀ i : ℤ,
        Module.finrank (ZMod 3) ((HcMod3 fU jU_comp i).obj (descentSheafMod3 G _ (restrictRep σ₁))) =
        Module.finrank (ZMod 3) ((HcMod3 fU jU_comp i).obj (descentSheafMod3 G _ (restrictRep σ₂))) :=
      fun i => ((HcMod3 fU jU_comp i).mapIso eS).toLinearEquiv.finrank_eq
    rw [hfin 0, hfin 1, hfin 2]
  let L_LHS : Brauer.K0Rep k H →+ ℚ :=
    Brauer.K0Rep.lift Φ_LHS
      (fun ⟨e⟩ => hLHS_equiv e)
      (fun {r₁ r₂ r₃} f g hf hg hex => by
        let _ : Module (ZMod 3) (ULift.{1} (Fin r₁.dim → k)) := Module.compHom _ (algebraMap (ZMod 3) k)
        let _ : Module (ZMod 3) (ULift.{1} (Fin r₂.dim → k)) := Module.compHom _ (algebraMap (ZMod 3) k)
        let _ : Module (ZMod 3) (ULift.{1} (Fin r₃.dim → k)) := Module.compHom _ (algebraMap (ZMod 3) k)
        have hF1 : Module.Finite (ZMod 3) (ULift.{1} (Fin r₁.dim → k)) := Module.Finite.of_finite
        have hF3 : Module.Finite (ZMod 3) (ULift.{1} (Fin r₃.dim → k)) := Module.Finite.of_finite
        have hFin1 := (module_finite_HcMod3_descentSheaf gX jU hB_compl_ne hfU jU_comp G (restrictRep r₁.ρ)).2
        have hFin3 := (module_finite_HcMod3_descentSheaf gX jU hB_compl_ne hfU jU_comp G (restrictRep r₃.ρ)).2
        let fZ : ULift.{1} (Fin r₁.dim → k) →ₗ[ZMod 3] ULift.{1} (Fin r₂.dim → k) :=
          { toFun := fun x => ULift.up (f x.down)
            map_add' := fun _ _ => ULift.ext (map_add _ _ _)
            map_smul' := fun r x => ULift.ext (map_smul f.toLinearMap (algebraMap (ZMod 3) k r) x.down) }
        let gZ : ULift.{1} (Fin r₂.dim → k) →ₗ[ZMod 3] ULift.{1} (Fin r₃.dim → k) :=
          { toFun := fun x => ULift.up (g x.down)
            map_add' := fun _ _ => ULift.ext (map_add _ _ _)
            map_smul' := fun r x => ULift.ext (map_smul g.toLinearMap (algebraMap (ZMod 3) k r) x.down) }
        have hfZ_eq : ∀ h x, fZ (restrictRep r₁.ρ h x) = restrictRep r₂.ρ h (fZ x) := fun h x =>
          ULift.ext (LinearMap.congr_fun (f.isIntertwining' h) x.down)
        have hgZ_eq : ∀ h x, gZ (restrictRep r₂.ρ h x) = restrictRep r₃.ρ h (gZ x) := fun h x =>
          ULift.ext (LinearMap.congr_fun (g.isIntertwining' h) x.down)
        have hgf0 : ∀ x, gZ (fZ x) = 0 := fun x => ULift.ext (by
          have : f.toLinearMap x.down ∈ LinearMap.ker g.toLinearMap := hex ▸ ⟨x.down, rfl⟩
          exact this)
        let SC : ShortComplex (EtaleModules.{0, 0} (ZMod 3) U) :=
          ShortComplex.mk (G.descentSheafMap fZ hfZ_eq) (G.descentSheafMap gZ hgZ_eq) (by
            rw [G.descentSheafMap_comp]
            apply Sheaf.hom_ext; ext W t; apply Subtype.ext; refine LocallyConstant.ext fun z => ?_
            exact hgf0 (t.1 z))
        have hfZ_inj : Function.Injective fZ := fun a b h => ULift.ext (hf (congrArg ULift.down h))
        have hgZ_surj : Function.Surjective gZ := fun y => by
          obtain ⟨x, hx⟩ := hg y.down; exact ⟨ULift.up x, ULift.ext hx⟩
        have : Mono SC.f := G.mono_descentSheafMap fZ hfZ_eq hfZ_inj
        have : Epi SC.g := G.epi_descentSheafMap gZ hgZ_eq hgZ_surj
        have hSC : SC.ShortExact := by
          have hlim := G.isLimitDescentSheafMap fZ hfZ_eq gZ hgZ_eq hfZ_inj (fun y hy => by
            have hy' : y.down ∈ LinearMap.range f.toLinearMap :=
              hex.symm ▸ (LinearMap.mem_ker.mpr (congrArg ULift.down hy))
            obtain ⟨x, hx⟩ := hy'; exact ⟨ULift.up x, ULift.ext hx⟩) hgf0
          exact ShortComplex.ShortExact.mk' (SC.exact_of_f_is_kernel hlim) inferInstance inferInstance
        have := hFin1 0; have := hFin1 1; have := hFin1 2
        have := hFin3 0; have := hFin3 1; have := hFin3 2
        have hZ := (module_finite_and_eulerChar_HcMod3_of_shortExact fU jU_comp hdimU SC hSC).2.2.2
        have hQ := congrArg (Int.cast (R := ℚ)) hZ
        simpa [Φ_LHS] using hQ)
  let L_RHS : Brauer.K0Rep k H →+ ℚ :=
    Brauer.K0Rep.lift Φ_RHS
      (fun {r₁ r₂} ⟨e⟩ => by
        have hdim_eq : r₁.dim = r₂.dim := by
          have h1 := e.toLinearEquiv.finrank_eq
          simpa [Module.finrank_fin_fun] using h1
        have hsw : ∀ x : {x : Stacks.Zeta.ClosedPoint X // x ∈ B},
            Swan.swanConductor (curveRamificationFiltration 2 C.q act (y_x x))
              (r₁.ρ.comp (act.stabilizer (y_x x)).subtype) =
            Swan.swanConductor (curveRamificationFiltration 2 C.q act (y_x x))
              (r₂.ρ.comp (act.stabilizer (y_x x)).subtype) := fun x =>
          Swan.swanConductor_congr _ e.toLinearEquiv (fun g v => LinearMap.congr_fun (e.isIntertwining' g.1) v)
        simp only [Φ_RHS, hdim_eq]
        congr 1; congr 1
        exact Finset.sum_congr rfl fun x _ => hsw x)
      (fun {r₁ r₂ r₃} f g hf hg hex => by
        have hdim_add : r₂.dim = r₁.dim + r₃.dim := by
          have h1 := LinearMap.finrank_range_add_finrank_ker g.toLinearMap
          rw [LinearMap.range_eq_top.mpr hg, finrank_top, ← hex,
            LinearMap.finrank_range_of_inj hf] at h1
          simpa [Module.finrank_fin_fun, add_comm] using h1.symm
        have h2k : (2 : k) ≠ 0 := by
          intro h2; have := CharP.cast_eq_zero_iff k 3 2 |>.mp h2; omega
        have hsw : ∀ x : {x : Stacks.Zeta.ClosedPoint X // x ∈ B},
            Swan.swanConductor (curveRamificationFiltration 2 C.q act (y_x x))
              (r₂.ρ.comp (act.stabilizer (y_x x)).subtype) =
            Swan.swanConductor (curveRamificationFiltration 2 C.q act (y_x x))
              (r₁.ρ.comp (act.stabilizer (y_x x)).subtype) +
            Swan.swanConductor (curveRamificationFiltration 2 C.q act (y_x x))
              (r₃.ρ.comp (act.stabilizer (y_x x)).subtype) := fun x =>
          Swan.swanConductor_add_of_shortExact h2k (curveRamificationFiltration 2 C.q act (y_x x))
            f.toLinearMap g.toLinearMap hf hg hex
            (fun γ v => LinearMap.congr_fun (f.isIntertwining' γ.1) v)
            (fun γ v => LinearMap.congr_fun (g.isIntertwining' γ.1) v)
        simp only [Φ_RHS, hdim_add, Nat.cast_add]
        simp_rw [hsw, Finset.sum_add_distrib]
        ring)
  -- Helper: evaluate `L_LHS` and `L_RHS` on `K0Rep.classOf σ` for ANY finite-dim `k[H]`-rep `σ`!
  have hL_LHS_classOf : ∀ {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (σ : Representation k H V),
      letI : Module (ZMod 3) (ULift.{1} V) := Module.compHom _ (algebraMap (ZMod 3) k)
      L_LHS (Brauer.K0Rep.classOf σ) =
        (Module.finrank (ZMod 3) ((HcMod3 fU jU_comp 0).obj (descentSheafMod3 G _ (restrictRep σ))) : ℚ) -
        (Module.finrank (ZMod 3) ((HcMod3 fU jU_comp 1).obj (descentSheafMod3 G _ (restrictRep σ))) : ℚ) +
        (Module.finrank (ZMod 3) ((HcMod3 fU jU_comp 2).obj (descentSheafMod3 G _ (restrictRep σ))) : ℚ) := by
    intro V _ _ _ σ
    let r := Brauer.K0Rep.toStdRep σ
    let e : σ.Equiv r.ρ := Brauer.K0Rep.equivToStdRep σ
    have hcl : Brauer.K0Rep.classOf σ = Brauer.K0Rep.ofStd r := rfl
    rw [hcl, Brauer.K0Rep.lift_ofStd]
    exact (hLHS_equiv e).symm
  have hL_RHS_classOf : ∀ {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (σ : Representation k H V),
      L_RHS (Brauer.K0Rep.classOf σ) =
        (Module.finrank (ZMod 3) k : ℚ) * (
          (Module.finrank k V : ℚ) * (2 - 2 * (genus gX : ℚ) - (B.card : ℚ)) -
          ∑ x ∈ B.attach, Swan.swanConductor (curveRamificationFiltration 2 C.q act (y_x x))
            (σ.comp (act.stabilizer (y_x x)).subtype)) := by
    intro V _ _ _ σ
    let r := Brauer.K0Rep.toStdRep σ
    let e : σ.Equiv r.ρ := Brauer.K0Rep.equivToStdRep σ
    have hcl : Brauer.K0Rep.classOf σ = Brauer.K0Rep.ofStd r := rfl
    rw [hcl, Brauer.K0Rep.lift_ofStd]
    have hdim_eq : r.dim = Module.finrank k V := by
      have h1 := e.toLinearEquiv.finrank_eq
      simpa [Module.finrank_fin_fun] using h1.symm
    have hsw : ∀ x : {x : Stacks.Zeta.ClosedPoint X // x ∈ B},
        Swan.swanConductor (curveRamificationFiltration 2 C.q act (y_x x))
          (r.ρ.comp (act.stabilizer (y_x x)).subtype) =
        Swan.swanConductor (curveRamificationFiltration 2 C.q act (y_x x))
          (σ.comp (act.stabilizer (y_x x)).subtype) := fun x =>
      Swan.swanConductor_congr _ e.toLinearEquiv.symm
        (fun g v => LinearMap.congr_fun (e.symm.isIntertwining' g.1) v)
    simp only [Φ_RHS, hdim_eq]
    congr 1; congr 1
    exact Finset.sum_congr rfl fun x _ => hsw x
  -- Base-change `(N, ρ)` (shrunk to `Type` via `Fin (finrank (ZMod 3) N) → ZMod 3`) to `k`!
  let rN := Module.finrank (ZMod 3) N
  let bN := Module.finBasis (ZMod 3) N
  let N₀ : Type := Fin rN → ZMod 3
  let eN₀ : N ≃ₗ[ZMod 3] N₀ := bN.equivFun
  let ρ₀ : Representation (ZMod 3) H N₀ :=
    { toFun := fun h => eN₀.toLinearMap.comp ((ρ h).comp eN₀.symm.toLinearMap)
      map_one' := by ext v i; simp
      map_mul' := fun h₁ h₂ => by ext v i; simp [Module.End.mul_apply] }
  let ρk : Representation k H (k ⊗[ZMod 3] N₀) := Brauer.repBaseChange k ρ₀
  -- Apply Brauer lifting over `k = ResidueField R`!
  obtain ⟨m, J, μR, c, hK0_sum⟩ := Brauer.k0_eq_sum_ind_oneDim_lift_residueField hζ ρk
  have hEq_k : L_LHS (Brauer.K0Rep.classOf ρk) = L_RHS (Brauer.K0Rep.classOf ρk) := by
    rw [hK0_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, map_zsmul]
    congr 1
    let μ_i : J i →* kˣ := (Units.map (IsLocalRing.residue R).toMonoidHom).comp (μR i)
    rw [hL_LHS_classOf (Brauer.indFun (J i) (Brauer.ofOneDim k μ_i)),
      hL_RHS_classOf (Brauer.indFun (J i) (Brauer.ofOneDim k μ_i))]
    have hfin_ind : Module.finrank k (Brauer.IndFun (J i) (Brauer.ofOneDim k μ_i)) =
        Nat.card (H ⧸ J i) := by
      rw [(Brauer.indFunLinearEquiv (J i) (Brauer.ofOneDim k μ_i)).finrank_eq,
        Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Module.finrank_self,
        smul_eq_mul, mul_one, Nat.card_eq_fintype_card]
    rw [hfin_ind]
    exact eulerChar_HcMod3_indFun_oneDim_eq gX jU hfU jU_comp B hB hB_ne G C y_x hy_x (J i) μ_i
  -- Compute `L_LHS (classOf ρk) = finrank (ZMod 3) k * χ_c(U, D(N))`!
  have hLHS_mul : L_LHS (Brauer.K0Rep.classOf ρk) =
      (Module.finrank (ZMod 3) k : ℚ) *
        ((Module.finrank (ZMod 3) ((HcMod3 fU jU_comp 0).obj (descentSheafMod3 G N ρ)) : ℚ) -
         (Module.finrank (ZMod 3) ((HcMod3 fU jU_comp 1).obj (descentSheafMod3 G N ρ)) : ℚ) +
         (Module.finrank (ZMod 3) ((HcMod3 fU jU_comp 2).obj (descentSheafMod3 G N ρ)) : ℚ)) := by
    rw [hL_LHS_classOf ρk]
    let _ : Module (ZMod 3) (ULift.{1} (k ⊗[ZMod 3] N₀)) :=
      Module.compHom _ (algebraMap (ZMod 3) k)
    let r_k := Module.finrank (ZMod 3) k
    let b_k := Module.finBasis (ZMod 3) k
    let M_pi : Type 1 := Fin r_k → N
    let ρ_pi : Representation (ZMod 3) H M_pi :=
      { toFun := fun h => LinearMap.pi fun j => (ρ h).comp (LinearMap.proj (R := ZMod 3) j)
        map_one' := by ext v j; simp
        map_mul' := fun h₁ h₂ => by ext v j; simp [Module.End.mul_apply] }
    -- `ULift (k ⊗[ZMod 3] N₀) ≃ₗ[ZMod 3] (Fin r_k → N)` equivariantly!
    let toPi : (k ⊗[ZMod 3] N₀) →ₗ[ZMod 3] M_pi :=
      TensorProduct.lift
        { toFun := fun c =>
            { toFun := fun v j => b_k.repr c j • eN₀.symm v
              map_add' := fun v₁ v₂ => funext fun j => by
                change b_k.repr c j • eN₀.symm (v₁ + v₂) = b_k.repr c j • eN₀.symm v₁ + b_k.repr c j • eN₀.symm v₂
                rw [map_add, smul_add]
              map_smul' := fun r v => funext fun j => by
                change b_k.repr c j • eN₀.symm (r • v) = r • (b_k.repr c j • eN₀.symm v)
                rw [map_smul, smul_comm] }
          map_add' := fun c₁ c₂ => LinearMap.ext fun v => funext fun j => by
            change b_k.repr (c₁ + c₂) j • eN₀.symm v = b_k.repr c₁ j • eN₀.symm v + b_k.repr c₂ j • eN₀.symm v
            rw [map_add, Finsupp.add_apply, add_smul]
          map_smul' := fun r c => LinearMap.ext fun v => funext fun j => by
            change b_k.repr (r • c) j • eN₀.symm v = r • (b_k.repr c j • eN₀.symm v)
            rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_smul] }
    let eBase : ULift.{1} (k ⊗[ZMod 3] N₀) ≃ₗ[ZMod 3] M_pi :=
      { toFun := fun x => toPi x.down
        map_add' := fun x y => map_add toPi x.down y.down
        map_smul' := fun r x => map_smul toPi r x.down
        invFun := fun f => ULift.up (∑ j : Fin r_k, b_k j ⊗ₜ[ZMod 3] eN₀ (f j))
        left_inv := fun x => by
          induction x using ULift.rec with | up z =>
          apply ULift.ext
          induction z using TensorProduct.inductionOn with
          | tmul c v =>
            change ∑ j : Fin r_k, b_k j ⊗ₜ[ZMod 3] eN₀ (b_k.repr c j • eN₀.symm v) = c ⊗ₜ[ZMod 3] v
            have hterm : ∀ j : Fin r_k, b_k j ⊗ₜ[ZMod 3] eN₀ (b_k.repr c j • eN₀.symm v) =
                (b_k.repr c j • b_k j) ⊗ₜ[ZMod 3] v := fun j => by
              rw [map_smul, eN₀.apply_symm_apply, ← TensorProduct.smul_tmul]
            rw [Finset.sum_congr rfl (fun j _ => hterm j), ← TensorProduct.sum_tmul, b_k.sum_repr]
          | add a b ha hb =>
            change ∑ j : Fin r_k, b_k j ⊗ₜ[ZMod 3] eN₀ ((toPi (a + b)) j) = a + b
            rw [map_add]
            have hsum : ∑ j : Fin r_k, b_k j ⊗ₜ[ZMod 3] eN₀ ((toPi a + toPi b) j) =
                (∑ j : Fin r_k, b_k j ⊗ₜ[ZMod 3] eN₀ (toPi a j)) +
                (∑ j : Fin r_k, b_k j ⊗ₜ[ZMod 3] eN₀ (toPi b j)) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Pi.add_apply, map_add, TensorProduct.tmul_add]
            rw [hsum]
            exact congrArg₂ (· + ·) ha hb
        right_inv := fun f => funext fun i => by
          change toPi (∑ j : Fin r_k, b_k j ⊗ₜ[ZMod 3] eN₀ (f j)) i = f i
          rw [map_sum, Finset.sum_apply, Finset.sum_eq_single i]
          · change b_k.repr (b_k i) i • eN₀.symm (eN₀ (f i)) = f i
            rw [b_k.repr_self, Finsupp.single_eq_same, one_smul, eN₀.symm_apply_apply]
          · intro j _ hji
            change b_k.repr (b_k j) i • eN₀.symm (eN₀ (f j)) = 0
            rw [b_k.repr_self, Finsupp.single_apply, ite_eq_right_iff.mpr (fun h => absurd h hji),
              zero_smul]
          · intro hi; exact absurd (Finset.mem_univ i) hi }
    have heBase_eq : ∀ h x, eBase (restrictRep ρk h x) = ρ_pi h (eBase x) := by
      intro h x
      induction x using ULift.rec with | up z =>
      induction z using TensorProduct.inductionOn with
      | tmul c v =>
        ext j
        change b_k.repr c j • eN₀.symm (ρ₀ h v) = ρ h (b_k.repr c j • eN₀.symm v)
        simp only [ρ₀, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.comp_apply,
          LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, map_smul]
      | add x y hx hy =>
        have hadd : ULift.up (x + y) = ULift.up x + ULift.up y := rfl
        rw [hadd, map_add, map_add, map_add, map_add, hx, hy]
    have : IsIso (G.descentSheafMap (ρ₁ := restrictRep ρk) (ρ₂ := ρ_pi) eBase.toLinearMap heBase_eq) :=
      G.isIso_descentSheafMap eBase.toLinearMap heBase_eq eBase.bijective
    let eShBase := asIso (G.descentSheafMap (ρ₁ := restrictRep ρk) (ρ₂ := ρ_pi) eBase.toLinearMap heBase_eq)
    have hfin_i : ∀ i : ℤ,
        Module.finrank (ZMod 3) ((HcMod3 fU jU_comp i).obj (descentSheafMod3 G _ (restrictRep ρk))) =
        r_k * Module.finrank (ZMod 3) ((HcMod3 fU jU_comp i).obj (descentSheafMod3 G N ρ)) := by
      intro i
      rw [((HcMod3 fU jU_comp i).mapIso eShBase).toLinearEquiv.finrank_eq]
      have hproj_eq : ∀ (j : Fin r_k) (h : H) (x : M_pi),
          (LinearMap.proj (R := ZMod 3) (φ := fun _ : Fin r_k => N) j) (ρ_pi h x) =
            ρ h ((LinearMap.proj (R := ZMod 3) j) x) := fun _ _ _ => rfl
      have hsingle_eq : ∀ (j : Fin r_k) (h : H) (x : N),
          (LinearMap.single (ZMod 3) (fun _ : Fin r_k => N) j) (ρ h x) =
            ρ_pi h ((LinearMap.single (ZMod 3) (fun _ : Fin r_k => N) j) x) := fun j h x => by
        ext l
        change Pi.single (M := fun _ : Fin r_k => N) j (ρ h x) l =
          ρ h (Pi.single (M := fun _ : Fin r_k => N) j x l)
        by_cases hlj : l = j
        · subst hlj; simp
        · simp [Pi.single_eq_of_ne hlj]
      have hsp_eq : ∀ (j : Fin r_k) (h : H) (x : M_pi),
          ((LinearMap.single (ZMod 3) (fun _ : Fin r_k => N) j).comp (LinearMap.proj (R := ZMod 3) j)) (ρ_pi h x) =
            ρ_pi h (((LinearMap.single (ZMod 3) (fun _ : Fin r_k => N) j).comp (LinearMap.proj (R := ZMod 3) j)) x) :=
        fun j h x => by rw [LinearMap.comp_apply, LinearMap.comp_apply, hproj_eq, hsingle_eq]
      let ePi : (HcMod3 fU jU_comp i).obj (descentSheafMod3 G M_pi ρ_pi) ≃ₗ[ZMod 3]
          (Fin r_k → (HcMod3 fU jU_comp i).obj (descentSheafMod3 G N ρ)) :=
        { toFun := fun x j => ((HcMod3 fU jU_comp i).map (G.descentSheafMap (ρ₁ := ρ_pi) (ρ₂ := ρ)
            (LinearMap.proj (R := ZMod 3) j) (hproj_eq j))).hom x
          map_add' := fun _ _ => by ext j; simp [map_add]
          map_smul' := fun _ _ => by ext j; simp [map_smul]
          invFun := fun f => ∑ j : Fin r_k, ((HcMod3 fU jU_comp i).map (G.descentSheafMap (ρ₁ := ρ) (ρ₂ := ρ_pi)
            (LinearMap.single (ZMod 3) (fun _ : Fin r_k => N) j) (hsingle_eq j))).hom (f j)
          left_inv := fun x => by
            have hid : ∑ j : Fin r_k, (LinearMap.single (ZMod 3) (fun _ : Fin r_k => N) j).comp
                (LinearMap.proj (R := ZMod 3) j) = LinearMap.id := by
              ext v l; simp [Finset.sum_apply, Pi.single_apply]
            have hsum_hc : ∑ j : Fin r_k,
                (HcMod3 fU jU_comp i).map (G.descentSheafMap (ρ₁ := ρ_pi) (ρ₂ := ρ)
                  (LinearMap.proj (R := ZMod 3) j) (hproj_eq j)) ≫
                (HcMod3 fU jU_comp i).map (G.descentSheafMap (ρ₁ := ρ) (ρ₂ := ρ_pi)
                  (LinearMap.single (ZMod 3) (fun _ : Fin r_k => N) j) (hsingle_eq j)) = 𝟙 _ := by
              have h1 : ∀ j : Fin r_k,
                  (HcMod3 fU jU_comp i).map (G.descentSheafMap (ρ₁ := ρ_pi) (ρ₂ := ρ)
                    (LinearMap.proj (R := ZMod 3) j) (hproj_eq j)) ≫
                  (HcMod3 fU jU_comp i).map (G.descentSheafMap (ρ₁ := ρ) (ρ₂ := ρ_pi)
                    (LinearMap.single (ZMod 3) (fun _ : Fin r_k => N) j) (hsingle_eq j)) =
                  (HcMod3 fU jU_comp i).map (G.descentSheafMap (ρ₁ := ρ_pi) (ρ₂ := ρ_pi)
                    ((LinearMap.single (ZMod 3) (fun _ : Fin r_k => N) j).comp
                      (LinearMap.proj (R := ZMod 3) j)) (hsp_eq j)) := fun j => by
                rw [← (HcMod3 fU jU_comp i).map_comp, G.descentSheafMap_comp]
              simp_rw [h1]
              rw [← Functor.map_sum, ← descentSheafMap_sum G Finset.univ _ hsp_eq,
                ← (HcMod3 fU jU_comp i).map_id, ← descentSheafMap_id G ρ_pi]
              congr 1; apply Sheaf.hom_ext; ext W f; apply Subtype.ext; refine LocallyConstant.ext fun z => ?_
              exact LinearMap.congr_fun hid (f.1 z)
            simpa [ModuleCat.hom_sum, LinearMap.sum_apply] using ConcreteCategory.congr_hom hsum_hc x
          right_inv := fun f => by
            ext l; dsimp only; rw [map_sum, Finset.sum_eq_single l]
            · have h1 : (LinearMap.proj (R := ZMod 3) (φ := fun _ : Fin r_k => N) l).comp
                  (LinearMap.single (ZMod 3) (fun _ : Fin r_k => N) l) = LinearMap.id := by ext v; simp
              have hm : (HcMod3 fU jU_comp i).map (G.descentSheafMap (ρ₁ := ρ) (ρ₂ := ρ_pi)
                    (LinearMap.single (ZMod 3) (fun _ : Fin r_k => N) l) (hsingle_eq l)) ≫
                  (HcMod3 fU jU_comp i).map (G.descentSheafMap (ρ₁ := ρ_pi) (ρ₂ := ρ)
                    (LinearMap.proj (R := ZMod 3) l) (hproj_eq l)) = 𝟙 _ := by
                rw [← (HcMod3 fU jU_comp i).map_comp, G.descentSheafMap_comp,
                  ← (HcMod3 fU jU_comp i).map_id, ← descentSheafMap_id G ρ]
                congr 1; apply Sheaf.hom_ext; ext W s; apply Subtype.ext; refine LocallyConstant.ext fun z => ?_
                exact LinearMap.congr_fun h1 (s.1 z)
              exact ConcreteCategory.congr_hom hm (f l)
            · intro j _ hjl
              have h0 : (LinearMap.proj (R := ZMod 3) (φ := fun _ : Fin r_k => N) l).comp
                  (LinearMap.single (ZMod 3) (fun _ : Fin r_k => N) j) = 0 := by
                ext v; simp [Pi.single_eq_of_ne (Ne.symm hjl)]
              have hm : (HcMod3 fU jU_comp i).map (G.descentSheafMap (ρ₁ := ρ) (ρ₂ := ρ_pi)
                    (LinearMap.single (ZMod 3) (fun _ : Fin r_k => N) j) (hsingle_eq j)) ≫
                  (HcMod3 fU jU_comp i).map (G.descentSheafMap (ρ₁ := ρ_pi) (ρ₂ := ρ)
                    (LinearMap.proj (R := ZMod 3) l) (hproj_eq l)) = 0 := by
                rw [← (HcMod3 fU jU_comp i).map_comp, G.descentSheafMap_comp,
                  ← (HcMod3 fU jU_comp i).map_zero, ← descentSheafMap_zero G ρ ρ]
                congr 1; apply Sheaf.hom_ext; ext W s; apply Subtype.ext; refine LocallyConstant.ext fun z => ?_
                exact LinearMap.congr_fun h0 (s.1 z)
              exact ConcreteCategory.congr_hom hm (f j)
            · intro hl; exact absurd (Finset.mem_univ l) hl }
      have := hFinAll i
      rw [ePi.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
    rw [hfin_i 0, hfin_i 1, hfin_i 2]
    push_cast; ring
  -- Compute `L_RHS (classOf ρk) = finrank (ZMod 3) k * RHS(N)` via `Swan.swanConductor_baseChange_eq`!
  have hRHS_mul : L_RHS (Brauer.K0Rep.classOf ρk) =
      (Module.finrank (ZMod 3) k : ℚ) *
        ((Module.finrank (ZMod 3) N : ℚ) * (2 - 2 * (genus gX : ℚ) - (B.card : ℚ)) -
         ∑ x ∈ B.attach, Swan.swanConductor (curveRamificationFiltration 2 C.q act (y_x x))
           (ρ.comp (act.stabilizer (y_x x)).subtype)) := by
    rw [hL_RHS_classOf ρk]
    have hdim_k : Module.finrank k (k ⊗[ZMod 3] N₀) = Module.finrank (ZMod 3) N := by
      rw [((TensorProduct.piRight (ZMod 3) k k (fun _ : Fin rN => ZMod 3)).trans
        (LinearEquiv.piCongrRight fun _ => TensorProduct.AlgebraTensorModule.rid (ZMod 3) k k)).finrank_eq,
        Module.finrank_fin_fun]
    have hsw_bc : ∀ x : {x : Stacks.Zeta.ClosedPoint X // x ∈ B},
        Swan.swanConductor (curveRamificationFiltration 2 C.q act (y_x x))
          (ρk.comp (act.stabilizer (y_x x)).subtype) =
        Swan.swanConductor (curveRamificationFiltration 2 C.q act (y_x x))
          (ρ.comp (act.stabilizer (y_x x)).subtype) := fun x => by
      have h2ne : (2 : ZMod 3) ≠ 0 := by
        intro h; have h' := congrArg ZMod.val h; change 2 = 0 at h'; omega
      have h2u : IsUnit (2 : ZMod 3) := isUnit_iff_ne_zero.mpr h2ne
      have h1 := Swan.swanConductor_baseChange_eq
        (curveRamificationFiltration 2 C.q act (y_x x))
        (ρ₀.comp (act.stabilizer (y_x x)).subtype) h2u k (ZMod 3)
      have h2 : Swan.swanConductor (curveRamificationFiltration 2 C.q act (y_x x))
          (Swan.baseChangeRep (ZMod 3) (ρ₀.comp (act.stabilizer (y_x x)).subtype)) =
        Swan.swanConductor (curveRamificationFiltration 2 C.q act (y_x x))
          (ρ.comp (act.stabilizer (y_x x)).subtype) :=
        Swan.swanConductor_congr _ ((TensorProduct.lid (ZMod 3) N₀).trans eN₀.symm) (fun g z => by
          induction z using TensorProduct.inductionOn with
          | tmul r v =>
            change eN₀.symm (TensorProduct.lid (ZMod 3) N₀
              ((ρ₀ g.1).baseChange (ZMod 3) (r ⊗ₜ[ZMod 3] v))) =
              ρ g.1 (eN₀.symm (r • v))
            rw [LinearMap.baseChange_tmul, TensorProduct.lid_tmul, map_smul, map_smul, map_smul]
            congr 1
            change eN₀.symm (eN₀ (ρ g.1 (eN₀.symm v))) = _
            rw [eN₀.symm_apply_apply]
          | add a b ha hb => simp only [map_add, ha, hb])
      exact h1.trans h2
    rw [hdim_k]
    congr 1; congr 1
    exact Finset.sum_congr rfl fun x _ => hsw_bc x
  rw [hLHS_mul, hRHS_mul] at hEq_k
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hpos_k.ne') hEq_k

/-- Every finite-type locally constant `ZMod 3`-sheaf `ℱ` on a nonempty open curve `U ⊆ X`
is trivialized by a connected finite étale Galois covering `G : EtaleGaloisCovering U H` with
smooth projective compactification `C`. -/
theorem exists_galois_curve_trivializing_lisse
    {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    {X U : Scheme.{0}} (gX : X ⟶ Spec (.of K))
    [IsCurve K gX] [Smooth gX] [IsProper gX]
    (jU : U ⟶ X) [IsOpenImmersion jU] [Nonempty U]
    {fU : U ⟶ Spec (.of K)} (hfU : jU ≫ gX = fU)
    (ℱ : EtaleModules.{0, 0} (ZMod 3) U)
    (hℱ : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (ZMod 3) U.smallEtaleTopology ℱ) :
    ∃ (H : Type) (_ : Group H) (_ : Fintype H)
      (G : EtaleGaloisCovering U H) (_ : IsFinite G.cover.hom) (_ : ConnectedSpace G.cover.left)
      (_ : CoverCompactification K gX jU G.cover.hom)
      (N : Type 1) (_ : AddCommGroup N) (_ : Module (ZMod 3) N) (_ : Module.Finite (ZMod 3) N)
      (ρ : Representation (ZMod 3) H N),
      Nonempty (ℱ ≅ descentSheafMod3 G N ρ) := by
  have : IsCurve K fU := isCurve_of_open_immersion gX jU hfU
  have : Smooth fU := hfU ▸ inferInstance
  have : IsIntegral X := IsCurve.toIsVariety.toIsIntegral (k := K) (f := gX)
  have : IsIntegral U := isIntegral_of_isOpenImmersion jU
  have : IsNormal (Spec (CommRingCat.of K)) :=
    isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed K)
  have : IsNormal U := isNormal_of_smooth fU
  have hU_unib : IsGeometricallyUnibranch U := isGeometricallyUnibranch_of_isNormal
  let x : GeometricPoint U := GeometricPoint.ofPoint U (Classical.arbitrary U)
  obtain ⟨H, _, _, G, N, _, _, ρ, hFin, hGfin, hGconn, ⟨e⟩⟩ :=
    exists_etaleGaloisCovering_iso_descentSheaf hU_unib x (Λ := ZMod 3) ℱ hℱ
  have : ConnectedSpace ((𝟭 Scheme).obj G.cover.left) := hGconn
  obtain ⟨C⟩ := nonempty_coverCompactification K fU gX jU hfU G.cover.hom
  exact ⟨H, inferInstance, inferInstance, G, hGfin, hGconn, C, N, inferInstance, inferInstance,
    hFin, ρ, ⟨e⟩⟩

/-- **Mod-3 1D Grothendieck–Ogg–Shafarevich Theorem for Finite-Type Locally Constant
`ZMod 3`-Sheaves on Open Curves (`gos_mod3_lisse_open_curve`)**:
Given a smooth proper curve `gX : X ⟶ Spec K` (`CharP K 2`, `IsAlgClosed K`), a nonempty open
`jU : U ⟶ X` with nonempty finite closed complement `B`, and a finite-type locally constant
`ZMod 3`-sheaf `ℱ` on `U`, there is a connected finite étale Galois cover `G : EtaleGaloisCovering U H`
with compactification `C` trivializing `ℱ ≅ descentSheafMod3 G N ρ`, and:
1. `H_c^0(U, ℱ) = 0`, `H_c^i(U, ℱ)` is finite-dimensional for all `i : ℤ`, and
   `finrank (H_c^2(U, ℱ)) = finrank (Swan.coinvQuot ρ)`.
2. For any choice of boundary lifts `y_x` above `x ∈ B`:
   `h_c^0(U, ℱ) - h_c^1(U, ℱ) + h_c^2(U, ℱ) = dim(N) * (2 - 2 g(X) - |B|) - ∑_{x ∈ B} Sw_x(ρ)`. -/
theorem gos_mod3_lisse_open_curve
    {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    {X U : Scheme.{0}} (gX : X ⟶ Spec (.of K))
    [IsCurve K gX] [Smooth gX] [IsProper gX]
    (jU : U ⟶ X) [IsOpenImmersion jU] [Nonempty U]
    {fU : U ⟶ Spec (.of K)} (hfU : jU ≫ gX = fU)
    [LocallyOfFiniteType fU] [QuasiCompact fU] [IsSeparated fU]
    (jU_comp : CompactificationOf (Over.mk fU))
    (B : Finset (Stacks.Zeta.ClosedPoint X))
    (hB : ∀ x : Stacks.Zeta.ClosedPoint X, x ∈ B ↔ x.1 ∉ Set.range jU.base)
    (hB_ne : B.Nonempty)
    (ℱ : EtaleModules.{0, 0} (ZMod 3) U)
    (hℱ : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (ZMod 3) U.smallEtaleTopology ℱ) :
    ∃ (H : Type) (_ : Group H) (_ : Fintype H)
      (G : EtaleGaloisCovering U H) (_ : IsFinite G.cover.hom) (_ : ConnectedSpace G.cover.left)
      (C : CoverCompactification K gX jU G.cover.hom)
      (N : Type 1) (_ : AddCommGroup N) (_ : Module (ZMod 3) N) (_ : Module.Finite (ZMod 3) N)
      (ρ : Representation (ZMod 3) H N),
      Nonempty (ℱ ≅ descentSheafMod3 G N ρ) ∧
      IsZero ((HcMod3 fU jU_comp 0).obj ℱ) ∧
      (∀ i : ℤ, Module.Finite (ZMod 3) ((HcMod3 fU jU_comp i).obj ℱ)) ∧
      Module.finrank (ZMod 3) ((HcMod3 fU jU_comp 2).obj ℱ) =
        Module.finrank (ZMod 3) (Swan.coinvQuot ρ) ∧
      ∀ (y_x : {x : Stacks.Zeta.ClosedPoint X // x ∈ B} → Stacks.Zeta.ClosedPoint C.Vb),
        (∀ x : {x : Stacks.Zeta.ClosedPoint X // x ∈ B}, C.fb.base (y_x x).1 = x.1.1) →
        let act := etaleGaloisCurveAutAction gX jU hfU G C
        ((Module.finrank (ZMod 3) ((HcMod3 fU jU_comp 0).obj ℱ) : ℚ) -
         (Module.finrank (ZMod 3) ((HcMod3 fU jU_comp 1).obj ℱ) : ℚ) +
         (Module.finrank (ZMod 3) ((HcMod3 fU jU_comp 2).obj ℱ) : ℚ) =
          (Module.finrank (ZMod 3) N : ℚ) * (2 - 2 * (genus gX : ℚ) - (B.card : ℚ)) -
          ∑ x ∈ B.attach, Swan.swanConductor (curveRamificationFiltration 2 C.q act (y_x x))
            (ρ.comp (act.stabilizer (y_x x)).subtype)) := by
  obtain ⟨H, _, _, G, hGfin, hGconn, C, N, _, _, hFin, ρ, ⟨e⟩⟩ :=
    exists_galois_curve_trivializing_lisse gX jU hfU ℱ hℱ
  have hB_compl_ne : Nonempty ((Set.range jU.base)ᶜ : Set X) := by
    obtain ⟨x, hx⟩ := hB_ne; exact ⟨⟨x.1, (hB x).mp hx⟩⟩
  obtain ⟨hZero0, hFinAll⟩ := module_finite_HcMod3_descentSheaf gX jU hB_compl_ne hfU jU_comp G ρ
  obtain ⟨_, hHc2⟩ := finrank_HcMod3_two_descentSheaf_eq_coinv gX jU hB_compl_ne hfU jU_comp G ρ
  have hfin_eq : ∀ i : ℤ,
      Module.finrank (ZMod 3) ((HcMod3 fU jU_comp i).obj ℱ) =
        Module.finrank (ZMod 3) ((HcMod3 fU jU_comp i).obj (descentSheafMod3 G N ρ)) :=
    fun i => ((HcMod3 fU jU_comp i).mapIso e).toLinearEquiv.finrank_eq
  refine ⟨H, inferInstance, inferInstance, G, hGfin, hGconn, C, N, inferInstance, inferInstance,
    hFin, ρ, ⟨e⟩, IsZero.of_iso hZero0 ((HcMod3 fU jU_comp 0).mapIso e),
    fun i => Module.Finite.equiv (((HcMod3 fU jU_comp i).mapIso e).toLinearEquiv.symm),
    (hfin_eq 2).trans hHc2, fun y_x hy_x => ?_⟩
  rw [hfin_eq 0, hfin_eq 1, hfin_eq 2]
  exact (gos_mod3_lisse_open_curve_descent gX jU hfU jU_comp B hB hB_ne G C y_x hy_x ρ).2.2.2

end Mod3GOSAssembly

end Mod3GOS

/-! ## §2. Artin–Schreier Twist on `𝔾_m = Spec K[t, t⁻¹]` and Local Ramification -/

section GmArtinSchreier

open MonoidalCategory Opposite New.Cohomology.AffineHyperplaneArrangement
open scoped Classical Polynomial TensorProduct

attribute [local instance] Sheaf.monoidalCategory isMonoidal_W_etaleModules
  etaleModuleInverseImageSheafPullbackMonoidal

/-! ### §2A. Geometry of `𝔾_m ↪ ℙ¹_K` and the Artin–Schreier Sheaf `ℒ_γ` -/

section GmGeometry

variable (K : Type) [Field K]

/-- Structure morphism `GmScheme K ⟶ Spec K`. -/
def gmToSpec : GmScheme K ⟶ Spec (.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K (GmRing K)))

/-- Open immersion `GmScheme K ⟶ 𝔸¹_K = Spec K[X]`. -/
def gmToAffineLine : GmScheme K ⟶ Spec (.of (Polynomial K)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (Polynomial K) (GmRing K)))

instance : IsOpenImmersion (gmToAffineLine K) :=
  IsOpenImmersion.of_isLocalization (Polynomial.X : Polynomial K)

/-- Open immersion `GmScheme K ⟶ ℙ¹_K`. -/
def gmToProjectiveLine : GmScheme K ⟶ projectiveLine K :=
  gmToAffineLine K ≫ projectiveLineXChart K

instance : IsOpenImmersion (gmToProjectiveLine K) := by
  dsimp only [gmToProjectiveLine]; infer_instance

lemma gmToAffineLine_comp_spec :
    gmToAffineLine K ≫ projectiveLineAffineStructureMorphism K = gmToSpec K := by
  dsimp only [gmToAffineLine, projectiveLineAffineStructureMorphism, gmToSpec]
  rw [← Spec.map_comp]; rfl

lemma gmToProjectiveLine_comp_structureMorphism :
    gmToProjectiveLine K ≫ (projectiveLine K ↘ Spec (.of K)) = gmToSpec K := by
  dsimp only [gmToProjectiveLine]
  rw [Category.assoc, projectiveLineXChart_comp_structureMorphism]
  exact gmToAffineLine_comp_spec K

instance : LocallyOfFiniteType (gmToSpec K) := by
  rw [← gmToProjectiveLine_comp_structureMorphism K]; infer_instance

instance : QuasiCompact (gmToSpec K) := by
  rw [← gmToProjectiveLine_comp_structureMorphism K]
  have : IsLocallyNoetherian (projectiveLine K) :=
    LocallyOfFiniteType.isLocallyNoetherian (projectiveLine K ↘ Spec (.of K))
  have : CompactSpace (projectiveLine K) :=
    QuasiCompact.compactSpace_of_compactSpace (projectiveLine K ↘ Spec (.of K))
  have : IsNoetherian (projectiveLine K) := ⟨⟩
  have : QuasiCompact (gmToProjectiveLine K) := inferInstance
  infer_instance

instance : IsSeparated (gmToSpec K) := by
  rw [← gmToProjectiveLine_comp_structureMorphism K]; infer_instance

instance : Smooth (gmToSpec K) := by
  rw [← gmToProjectiveLine_comp_structureMorphism K]; infer_instance

instance : IsDomain (GmRing K) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors (GmRing K)
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero (Polynomial.X_ne_zero (R := K))))

instance : Nonempty (GmScheme K) := ⟨⟨⊥, Ideal.isPrime_bot⟩⟩

instance : IsCurve K (gmToSpec K) :=
  isCurve_of_open_immersion (projectiveLine K ↘ Spec (.of K)) (gmToProjectiveLine K)
    (gmToProjectiveLine_comp_structureMorphism K)

/-- The canonical compactification `GmScheme K ↪ ℙ¹_K` over `Spec K`. -/
def gmCompactification : CompactificationOf (Over.mk (gmToSpec K)) :=
  CompactificationOf.ofFactor (X₀ := Over.mk (𝟙 (GmScheme K)))
    (gmToProjectiveLine K) (projectiveLine K ↘ Spec (.of K))
    (gmToSpec K) (gmToProjectiveLine_comp_structureMorphism K)

lemma mem_range_projectiveLineXChart_iff_ne_infinity (x : projectiveLine K) :
    x ∈ Set.range (projectiveLineXChart K).base ↔ x ≠ projectiveLineInfinity K := by
  constructor
  · rintro ⟨a, rfl⟩ h
    obtain ⟨w, -, hw⟩ := (projectiveLineXChart_base_eq_projectiveLineYChart_base_iff K a
      (AlgebraicGeometry.affineLineOrigin K)).mp h
    exact (mem_range_projectiveLineOverlapYInclusion_iff K _).mp ⟨w, hw⟩ (Ideal.subset_span rfl)
  · intro hne
    exact (mem_range_projectiveLineXChart_or_eq_infinity x).resolve_right hne

lemma mem_range_projectiveLineYChart_iff_ne_zero (x : projectiveLine K) :
    x ∈ Set.range (projectiveLineYChart K).base ↔ x ≠ projectiveLineZero K := by
  constructor
  · rintro ⟨a, rfl⟩ h
    obtain ⟨w, hw, -⟩ := (projectiveLineXChart_base_eq_projectiveLineYChart_base_iff K
      (AlgebraicGeometry.affineLineOrigin K) a).mp h.symm
    exact (mem_range_projectiveLinePuncturedChart_iff K _).mp ⟨w, hw⟩ (Ideal.subset_span rfl)
  · intro hne
    rcases mem_range_projectiveLineXChart_or_eq_infinity x with ⟨a, rfl⟩ | rfl
    · by_cases hX : (Polynomial.X : Polynomial K) ∈ a.asIdeal
      · exact absurd (congrArg (projectiveLineXChart K).base (eq_affineLineOrigin_of_X_mem a hX)) hne
      · obtain ⟨w, hw⟩ := (mem_range_projectiveLinePuncturedChart_iff K a).mpr hX
        refine ⟨(projectiveLineOverlapYInclusion K).base w, ?_⟩
        change (projectiveLineOverlapYInclusion K ≫ projectiveLineYChart K).base w = _
        rw [← (isPullback_projectiveLineCharts K).w, Scheme.Hom.comp_apply, hw]
    · exact ⟨AlgebraicGeometry.affineLineOrigin K, rfl⟩

lemma isClosed_projectiveLineInfinity :
    IsClosed ({projectiveLineInfinity K} : Set (projectiveLine K)) := by
  have heq : ({projectiveLineInfinity K} : Set (projectiveLine K)) =
      (Set.range (projectiveLineXChart K).base)ᶜ := by
    ext x
    simp only [Set.mem_singleton_iff, Set.mem_compl_iff,
      mem_range_projectiveLineXChart_iff_ne_infinity, not_not]
  rw [heq]
  exact isClosed_compl_iff.mpr (projectiveLineXChart K).isOpenEmbedding.isOpen_range

lemma isClosed_projectiveLineZero :
    IsClosed ({projectiveLineZero K} : Set (projectiveLine K)) := by
  have heq : ({projectiveLineZero K} : Set (projectiveLine K)) =
      (Set.range (projectiveLineYChart K).base)ᶜ := by
    ext x
    simp only [Set.mem_singleton_iff, Set.mem_compl_iff,
      mem_range_projectiveLineYChart_iff_ne_zero, not_not]
  rw [heq]
  exact isClosed_compl_iff.mpr (projectiveLineYChart K).isOpenEmbedding.isOpen_range

/-- The closed point `0 ∈ ℙ¹_K`. -/
def gmZeroPoint : Stacks.Zeta.ClosedPoint (projectiveLine K) :=
  ⟨projectiveLineZero K, isClosed_projectiveLineZero K⟩

/-- The closed point `∞ ∈ ℙ¹_K`. -/
def gmInfPoint : Stacks.Zeta.ClosedPoint (projectiveLine K) :=
  ⟨projectiveLineInfinity K, isClosed_projectiveLineInfinity K⟩

lemma mem_range_gmToAffineLine_iff (p : Spec (.of (Polynomial K))) :
    p ∈ Set.range (gmToAffineLine K).base ↔ p ≠ AlgebraicGeometry.affineLineOrigin K := by
  let p' : PrimeSpectrum (Polynomial K) := p
  have hD : p' ∈ Set.range (PrimeSpectrum.comap (algebraMap (Polynomial K) (GmRing K))) ↔
      p' ∈ (PrimeSpectrum.basicOpen (Polynomial.X : Polynomial K) : Set (PrimeSpectrum (Polynomial K))) :=
    Set.ext_iff.mp (PrimeSpectrum.localization_away_comap_range (GmRing K) (Polynomial.X : Polynomial K)) p'
  rw [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen] at hD
  have hmem : p ∈ Set.range (gmToAffineLine K).base ↔ (Polynomial.X : Polynomial K) ∉ p.asIdeal := hD
  rw [hmem]
  constructor
  · intro hX hp; rw [hp] at hX; exact hX (Ideal.subset_span rfl)
  · intro hne hX; exact hne (eq_affineLineOrigin_of_X_mem p hX)

lemma mem_range_gmToProjectiveLine_iff (x : projectiveLine K) :
    x ∈ Set.range (gmToProjectiveLine K).base ↔
      x ≠ projectiveLineZero K ∧ x ≠ projectiveLineInfinity K := by
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨?_, ?_⟩
    · intro h0
      have h1 : (gmToAffineLine K).base u = AlgebraicGeometry.affineLineOrigin K :=
        (projectiveLineXChart K).isOpenEmbedding.injective h0
      exact ((mem_range_gmToAffineLine_iff K _).mp ⟨u, rfl⟩) h1
    · exact (mem_range_projectiveLineXChart_iff_ne_infinity K _).mp ⟨(gmToAffineLine K).base u, rfl⟩
  · rintro ⟨h0, hinf⟩
    obtain ⟨a, rfl⟩ := (mem_range_projectiveLineXChart_iff_ne_infinity K x).mpr hinf
    have ha0 : a ≠ AlgebraicGeometry.affineLineOrigin K := fun h => h0 (congrArg _ h)
    obtain ⟨u, rfl⟩ := (mem_range_gmToAffineLine_iff K a).mpr ha0
    exact ⟨u, rfl⟩

/-- The finite boundary `{0, ∞} ⊆ ℙ¹_K` of `𝔾_m`. -/
def gmBoundaryPoints : Finset (Stacks.Zeta.ClosedPoint (projectiveLine K)) :=
  {gmZeroPoint K, gmInfPoint K}

lemma mem_gmBoundaryPoints_iff (x : Stacks.Zeta.ClosedPoint (projectiveLine K)) :
    x ∈ gmBoundaryPoints K ↔ x.1 ∉ Set.range (gmToProjectiveLine K).base := by
  rw [gmBoundaryPoints, Finset.mem_insert, Finset.mem_singleton, mem_range_gmToProjectiveLine_iff]
  constructor
  · rintro (rfl | rfl) ⟨h0, hinf⟩
    · exact h0 rfl
    · exact hinf rfl
  · intro h
    by_contra hne
    push Not at hne
    exact h ⟨fun h0 => hne.1 (Subtype.ext h0), fun hinf => hne.2 (Subtype.ext hinf)⟩

lemma card_gmBoundaryPoints : (gmBoundaryPoints K).card = 2 := by
  rw [gmBoundaryPoints, Finset.card_pair]
  intro h
  exact projectiveLineZero_ne_projectiveLineInfinity K (congrArg Subtype.val h)

lemma not_isClosed_range_gmToProjectiveLine :
    ¬ IsClosed (Set.range (gmToProjectiveLine K).base) := by
  intro hcl
  have : IsIntegral (projectiveLine K) :=
    IsCurve.toIsVariety.toIsIntegral (k := K) (f := projectiveLine K ↘ Spec (.of K))
  have hclopen : IsClopen (Set.range (gmToProjectiveLine K).base) :=
    ⟨hcl, (gmToProjectiveLine K).isOpenEmbedding.isOpen_range⟩
  have huniv : Set.range (gmToProjectiveLine K).base = Set.univ :=
    IsClopen.eq_univ hclopen (Set.range_nonempty _)
  have hmem : projectiveLineInfinity K ∈ Set.range (gmToProjectiveLine K).base :=
    huniv ▸ Set.mem_univ _
  exact ((mem_range_gmToProjectiveLine_iff K _).mp hmem).2 rfl

/-- The regular function `γ / t` on `𝔾_m = Spec K[t, t⁻¹]`. -/
def gmAsElem (γ : K) : GmRing K :=
  algebraMap K (GmRing K) γ *
    ((IsLocalization.Away.algebraMap_isUnit (S := GmRing K) (Polynomial.X : Polynomial K)).unit⁻¹ :
      (GmRing K)ˣ).val

/-- The degree-2 Artin–Schreier `ZMod 3`-sheaf `ℒ_γ` of `γ / t` on `GmScheme K`. -/
def gmAsSheaf [CharP K 2] (γ : K) : EtaleModules.{0, 0} (ZMod 3) (GmScheme K) :=
  letI : Algebra (ZMod 2) (GmRing K) := algebraZMod2OfChar2 K (GmRing K)
  asSheafModN 3 (gmAsElem K γ)

/-- Bundled ring equivalence `K[t, t⁻¹][T]/(T² - T - γ/t) ≃+* K[T, (T(T-1))⁻¹]` together with
its formulas on `K`, `T`, and `t`. -/
lemma exists_gmAsRingEquiv [CharP K 2] (γ : K) (hγ : γ ≠ 0) :
    letI : Algebra (ZMod 2) (GmRing K) := algebraZMod2OfChar2 K (GmRing K)
    ∃ e : Stacks.ArtinSchreier.Ring (ZMod 2) (gmAsElem K γ) ≃+*
      Localization.Away (Polynomial.X * (Polynomial.X - 1) : Polynomial K),
      (∀ c : K, e.symm (algebraMap K _ c) = algebraMap (GmRing K) _ (algebraMap K (GmRing K) c)) ∧
      e.symm (algebraMap (Polynomial K) _ Polynomial.X) =
        AdjoinRoot.root (Stacks.ArtinSchreier.poly (ZMod 2) (gmAsElem K γ)) ∧
      e (algebraMap (GmRing K) _ (algebraMap (Polynomial K) (GmRing K) Polynomial.X)) *
        algebraMap (Polynomial K) _ (Polynomial.X * (Polynomial.X - 1)) = algebraMap K _ γ := by
  let _ : Algebra (ZMod 2) (GmRing K) := algebraZMod2OfChar2 K (GmRing K)
  let R := Stacks.ArtinSchreier.Ring (ZMod 2) (gmAsElem K γ)
  let S := Localization.Away (Polynomial.X * (Polynomial.X - 1) : Polynomial K)
  let tUnit : (GmRing K)ˣ :=
    (IsLocalization.Away.algebraMap_isUnit (S := GmRing K) (Polynomial.X : Polynomial K)).unit
  have ht_mul_inv : algebraMap (Polynomial K) (GmRing K) Polynomial.X * (tUnit⁻¹ : (GmRing K)ˣ).val = 1 :=
    tUnit.mul_inv
  let u : Sˣ :=
    (IsLocalization.Away.algebraMap_isUnit (S := S) (Polynomial.X * (Polynomial.X - 1) : Polynomial K)).unit
  have hu_val : (u : S) = algebraMap (Polynomial K) S (Polynomial.X * (Polynomial.X - 1)) := rfl
  let xS : S := algebraMap (Polynomial K) S Polynomial.X
  have hxS_sq : xS ^ 2 - xS = (u : S) := by rw [hu_val, map_mul, map_sub, map_one]; ring
  let tImg : S := algebraMap K S γ * (u⁻¹ : Sˣ).val
  have htImg_unit : IsUnit tImg :=
    ((isUnit_iff_ne_zero.mpr hγ).map (algebraMap K S)).mul u⁻¹.isUnit
  let φ_base : GmRing K →ₐ[K] S :=
    IsLocalization.Away.liftAlgHom (S := GmRing K) (Polynomial.X : Polynomial K)
      (f := Polynomial.aeval tImg) (by simpa [Polynomial.aeval_X] using htImg_unit)
  have hφ_t : φ_base (algebraMap (Polynomial K) (GmRing K) Polynomial.X) = tImg := by
    simp [φ_base, Polynomial.aeval_X]
  have hφ_tinv : φ_base (tUnit⁻¹ : (GmRing K)ˣ).val = (algebraMap K S γ⁻¹) * (u : S) := by
    apply (htImg_unit.mul_right_inj).mp
    calc tImg * φ_base (tUnit⁻¹ : (GmRing K)ˣ).val
        = φ_base (algebraMap (Polynomial K) (GmRing K) Polynomial.X) * φ_base (tUnit⁻¹ : (GmRing K)ˣ).val := by rw [hφ_t]
      _ = φ_base (algebraMap (Polynomial K) (GmRing K) Polynomial.X * (tUnit⁻¹ : (GmRing K)ˣ).val) := (map_mul _ _ _).symm
      _ = 1 := by rw [ht_mul_inv, map_one]
      _ = tImg * (algebraMap K S γ⁻¹ * (u : S)) := by
          dsimp only [tImg]
          calc (1 : S) = (algebraMap K S γ * algebraMap K S γ⁻¹) * ((u⁻¹ : Sˣ).val * (u : S)) := by
                  rw [← map_mul, mul_inv_cancel₀ hγ, map_one, Units.inv_mul, mul_one]
            _ = (algebraMap K S γ * (u⁻¹ : Sˣ).val) * (algebraMap K S γ⁻¹ * (u : S)) := by ring
  have hφ_g : φ_base (gmAsElem K γ) = (u : S) := by
    dsimp only [gmAsElem]
    rw [map_mul, AlgHom.commutes, hφ_tinv, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hγ, map_one, one_mul]
  let _ : Algebra (GmRing K) S := φ_base.toRingHom.toAlgebra
  have hrel_S : Polynomial.eval₂ (algebraMap (GmRing K) S) xS
      (Stacks.ArtinSchreier.poly (ZMod 2) (gmAsElem K γ)) = 0 := by
    change Polynomial.eval₂ φ_base.toRingHom xS
      (Polynomial.X ^ Fintype.card (ZMod 2) - (Polynomial.X + Polynomial.C (gmAsElem K γ))) = 0
    rw [ZMod.card 2, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_add,
      Polynomial.eval₂_X, Polynomial.eval₂_C]
    change xS ^ 2 - (xS + φ_base (gmAsElem K γ)) = 0
    rw [hφ_g, ← hxS_sq]; ring
  let toS_alg : R →ₐ[GmRing K] S :=
    AdjoinRoot.liftAlgHom (Stacks.ArtinSchreier.poly (ZMod 2) (gmAsElem K γ))
      (Algebra.ofId (GmRing K) S) xS hrel_S
  let toS : R →+* S := toS_alg.toRingHom
  have htoS_base : ∀ a : GmRing K, toS (algebraMap (GmRing K) R a) = φ_base a :=
    fun a => toS_alg.commutes a
  let rootR : R := AdjoinRoot.root (Stacks.ArtinSchreier.poly (ZMod 2) (gmAsElem K γ))
  have hroot_sq : rootR ^ 2 = rootR + AdjoinRoot.of (Stacks.ArtinSchreier.poly (ZMod 2) (gmAsElem K γ)) (gmAsElem K γ) := by
    simpa [ZMod.card 2, rootR] using Stacks.ArtinSchreier.root_pow_card (ZMod 2) (gmAsElem K γ)
  have hprod_eq : rootR * (rootR - 1) = algebraMap (GmRing K) R (gmAsElem K γ) := by
    change rootR * (rootR - 1) = AdjoinRoot.of _ (gmAsElem K γ)
    linear_combination hroot_sq
  have hprod_unit : IsUnit (rootR * (rootR - 1)) := by
    rw [hprod_eq]
    have hg_unit : IsUnit (gmAsElem K γ) :=
      ((isUnit_iff_ne_zero.mpr hγ).map (algebraMap K (GmRing K))).mul tUnit⁻¹.isUnit
    exact hg_unit.map (algebraMap (GmRing K) R)
  let polyToR : Polynomial K →+* R :=
    Polynomial.eval₂RingHom ((algebraMap (GmRing K) R).comp (algebraMap K (GmRing K))) rootR
  have hpoly_unit : IsUnit (polyToR (Polynomial.X * (Polynomial.X - 1))) := by
    simpa [polyToR, Polynomial.coe_eval₂RingHom] using hprod_unit
  let toR : S →+* R :=
    IsLocalization.Away.lift (S := S) (Polynomial.X * (Polynomial.X - 1) : Polynomial K) hpoly_unit
  have htoR_X : toR xS = rootR := by
    change toR (algebraMap (Polynomial K) S Polynomial.X) = rootR
    rw [IsLocalization.Away.lift_eq]; simp [polyToR]
  have htoR_C : ∀ c : K, toR (algebraMap K S c) = algebraMap (GmRing K) R (algebraMap K (GmRing K) c) := by
    intro c
    change toR (algebraMap (Polynomial K) S (Polynomial.C c)) = _
    rw [IsLocalization.Away.lift_eq]; simp [polyToR]
  have hleft : toR.comp toS = RingHom.id R := by
    apply RingHom.ext; intro y
    have hcomp_base : (toR.comp toS).comp (algebraMap (GmRing K) R) = algebraMap (GmRing K) R := by
      apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial K))
      apply Polynomial.ringHom_ext
      · intro c
        change toR (toS (algebraMap (GmRing K) R (algebraMap K (GmRing K) c))) =
          algebraMap (GmRing K) R (algebraMap K (GmRing K) c)
        rw [htoS_base, φ_base.commutes c, htoR_C c]
      · change toR (toS (algebraMap (GmRing K) R (algebraMap (Polynomial K) (GmRing K) Polynomial.X))) =
          algebraMap (GmRing K) R (algebraMap (Polynomial K) (GmRing K) Polynomial.X)
        rw [htoS_base, hφ_t]
        have htoR_u : toR (u : S) = algebraMap (GmRing K) R (gmAsElem K γ) := by
          change toR (algebraMap (Polynomial K) S (Polynomial.X * (Polynomial.X - 1))) = _
          rw [IsLocalization.Away.lift_eq]; simpa [polyToR] using hprod_eq
        have htoR_uinv : toR (u⁻¹ : Sˣ).val =
            algebraMap (GmRing K) R (algebraMap K (GmRing K) γ⁻¹ *
              algebraMap (Polynomial K) (GmRing K) Polynomial.X) := by
          have hunit_g : IsUnit (algebraMap (GmRing K) R (gmAsElem K γ)) := hprod_eq ▸ hprod_unit
          apply (hunit_g.mul_right_inj).mp
          calc algebraMap (GmRing K) R (gmAsElem K γ) * toR (u⁻¹ : Sˣ).val
              = toR (u : S) * toR (u⁻¹ : Sˣ).val := by rw [htoR_u]
            _ = toR ((u : S) * (u⁻¹ : Sˣ).val) := (map_mul _ _ _).symm
            _ = 1 := by rw [Units.mul_inv, map_one]
            _ = algebraMap (GmRing K) R (gmAsElem K γ * (algebraMap K (GmRing K) γ⁻¹ *
                  algebraMap (Polynomial K) (GmRing K) Polynomial.X)) := by
                  dsimp only [gmAsElem]
                  have h1 : (algebraMap K (GmRing K) γ * (tUnit⁻¹ : (GmRing K)ˣ).val) *
                      (algebraMap K (GmRing K) γ⁻¹ * algebraMap (Polynomial K) (GmRing K) Polynomial.X) = 1 := by
                    calc _ = (algebraMap K (GmRing K) γ * algebraMap K (GmRing K) γ⁻¹) *
                            (algebraMap (Polynomial K) (GmRing K) Polynomial.X * (tUnit⁻¹ : (GmRing K)ˣ).val) := by ring
                      _ = 1 := by rw [← map_mul, mul_inv_cancel₀ hγ, map_one, ht_mul_inv, mul_one]
                  rw [h1, map_one]
            _ = algebraMap (GmRing K) R (gmAsElem K γ) *
                  algebraMap (GmRing K) R (algebraMap K (GmRing K) γ⁻¹ *
                    algebraMap (Polynomial K) (GmRing K) Polynomial.X) := map_mul _ _ _
        dsimp only [tImg]
        rw [map_mul, htoR_uinv, htoR_C γ, ← map_mul, ← mul_assoc, ← map_mul,
          mul_inv_cancel₀ hγ, map_one, one_mul]
    let g₁ : R →ₐ[GmRing K] R :=
      { toRingHom := toR.comp toS
        commutes' := fun a => RingHom.congr_fun hcomp_base a }
    have hg : g₁ = AlgHom.id (GmRing K) R := by
      apply AdjoinRoot.algHom_ext
      change toR (toS rootR) = rootR
      have h1 : toS rootR = xS := AdjoinRoot.liftAlgHom_root _ _ _ _
      rw [h1, htoR_X]
    exact AlgHom.congr_fun hg y
  have hright : toS.comp toR = RingHom.id S := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X * (Polynomial.X - 1) : Polynomial K))
    apply Polynomial.ringHom_ext
    · intro c
      change toS (toR (algebraMap K S c)) = algebraMap K S c
      rw [htoR_C c, htoS_base, φ_base.commutes c]
    · change toS (toR xS) = xS
      rw [htoR_X]
      exact AdjoinRoot.liftAlgHom_root _ _ _ _
  refine ⟨RingEquiv.ofRingHom toS toR hright hleft, htoR_C, htoR_X, ?_⟩
  change toS (algebraMap (GmRing K) R (algebraMap (Polynomial K) (GmRing K) Polynomial.X)) * (u : S) =
    algebraMap K S γ
  rw [htoS_base, hφ_t]
  dsimp only [tImg]
  rw [mul_assoc, Units.inv_mul, mul_one]

end GmGeometry

/-! ### §2B. Artin–Schreier Galois Covering & Explicit `ℙ¹_K` Compactification -/

section GmAsCover

/-- Any irreducible degree-2 Artin–Schreier cover `T² - T = g` is an `EtaleGaloisCovering`
with Galois group `Multiplicative (ZMod 2)`. -/
def asGaloisCovering {A : Type} [CommRing A] [Algebra (ZMod 2) A] (g : A)
    [IrreducibleSpace (Spec (.of (Stacks.ArtinSchreier.Ring (ZMod 2) g)))] :
    EtaleGaloisCovering (Spec (.of A)) (Multiplicative (ZMod 2)) where
  cover := Scheme.Etale.mk (asCoverHom g)
  act h := (Stacks.ArtinSchreier.coverTranslate (ZMod 2) A g (Multiplicative.toAdd h)).left
  act_comp_hom h := MorphismProperty.Over.w (Stacks.ArtinSchreier.coverTranslate (ZMod 2) A g (Multiplicative.toAdd h))
  act_one := congrArg (fun m => m.left) (Stacks.ArtinSchreier.coverTranslate_zero (ZMod 2) A g)
  act_mul h₁ h₂ := by
    have hcomm : Multiplicative.toAdd (h₁ * h₂) = Multiplicative.toAdd h₂ + Multiplicative.toAdd h₁ := by
      rw [toAdd_mul, add_comm]
    rw [hcomm]
    exact congrArg (fun m => m.left) (Stacks.ArtinSchreier.coverTranslate_add (ZMod 2) A g _ _)
  surjective := by
    intro u
    let κ : Type := (Spec (.of A)).residueField u
    let Ω : Type := AlgebraicClosure κ
    let ubar : Spec (.of Ω) ⟶ Spec (.of A) :=
      Spec.map (CommRingCat.ofHom (algebraMap κ Ω)) ≫ (Spec (.of A)).fromSpecResidueField u
    let φA : A →+* Ω := (Spec.preimage ubar).hom
    let P : Polynomial Ω := Polynomial.X ^ 2 - Polynomial.X - Polynomial.C (φA g)
    have hmon : P.Monic := by
      have h1 : (Polynomial.X ^ 2 - Polynomial.X : Polynomial Ω).Monic :=
        (Polynomial.monic_X_pow 2).sub_of_left (by simp)
      exact h1.sub_of_left (by
        have hd : (Polynomial.X ^ 2 - Polynomial.X : Polynomial Ω).natDegree = 2 := by
          rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp
        calc (Polynomial.C (φA g)).degree ≤ 0 := Polynomial.degree_C_le
          _ < 2 := by norm_num
          _ = (Polynomial.X ^ 2 - Polynomial.X : Polynomial Ω).degree := by
            rw [Polynomial.degree_eq_natDegree h1.ne_zero, hd]; norm_num)
    have hdeg_pos : 0 < P.degree := by
      have hd : P.natDegree = 2 := by
        have h1 : (Polynomial.X ^ 2 - Polynomial.X : Polynomial Ω).natDegree = 2 := by
          rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
        · exact h1
        · calc (Polynomial.C (φA g)).natDegree = 0 := Polynomial.natDegree_C _
            _ < 2 := by norm_num
            _ = _ := h1.symm
      rw [Polynomial.degree_eq_natDegree hmon.ne_zero, hd]; norm_num
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P hdeg_pos.ne'
    have hrel : Polynomial.eval₂ φA r (Stacks.ArtinSchreier.poly (ZMod 2) g) = 0 := by
      change Polynomial.eval₂ φA r (Polynomial.X ^ Fintype.card (ZMod 2) - (Polynomial.X + Polynomial.C g)) = 0
      rw [ZMod.card 2, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_add,
        Polynomial.eval₂_X, Polynomial.eval₂_C]
      have hr' : r ^ 2 - r - φA g = 0 := by
        simpa [P, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_C] using hr
      linear_combination hr'
    let φR : Stacks.ArtinSchreier.Ring (ZMod 2) g →+* Ω := AdjoinRoot.lift φA r hrel
    let pt : Spec (.of Ω) := default
    refine ⟨(Spec.map (CommRingCat.ofHom φR)).base pt, ?_⟩
    change (asCoverHom g).base ((Spec.map (CommRingCat.ofHom φR)).base pt) = u
    rw [← Scheme.Hom.comp_apply]
    have hfac : Spec.map (CommRingCat.ofHom φR) ≫ asCoverHom g = ubar := by
      change Spec.map (CommRingCat.ofHom φR) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A (Stacks.ArtinSchreier.Ring (ZMod 2) g))) = ubar
      rw [← Spec.map_comp]
      have hcomp : CommRingCat.ofHom (algebraMap A (Stacks.ArtinSchreier.Ring (ZMod 2) g)) ≫
          CommRingCat.ofHom φR = Spec.preimage ubar := by
        apply CommRingCat.hom_ext; apply RingHom.ext; intro a
        change AdjoinRoot.lift φA r hrel (AdjoinRoot.of (Stacks.ArtinSchreier.poly (ZMod 2) g) a) = φA a
        exact AdjoinRoot.lift_of (R := A) (S := Ω) (f := Stacks.ArtinSchreier.poly (ZMod 2) g)
          (i := φA) (a := r) (h := hrel) (x := a)
      rw [hcomp]
      exact Spec.map_preimage ubar
    rw [hfac]
    change ((Spec (.of A)).fromSpecResidueField u).base ((Spec.map (CommRingCat.ofHom (algebraMap κ Ω))).base pt) = u
    exact Scheme.fromSpecResidueField_apply u _
  irreducibleSpace := ‹IrreducibleSpace (Spec (.of (Stacks.ArtinSchreier.Ring (ZMod 2) g)))›
  exists_mem_agreeLocus := fun {W} a b hab w => by
    let κ : Type := W.residueField w
    let Ω : Type := AlgebraicClosure κ
    let wbar : Spec (.of Ω) ⟶ W :=
      Spec.map (CommRingCat.ofHom (algebraMap κ Ω)) ≫ W.fromSpecResidueField w
    let a' : W ⟶ Spec (.of (Stacks.ArtinSchreier.Ring (ZMod 2) g)) := a
    let b' : W ⟶ Spec (.of (Stacks.ArtinSchreier.Ring (ZMod 2) g)) := b
    have hab' : a' ≫ asCoverHom g = b' ≫ asCoverHom g := hab
    let s : GeometricPoint (Spec (.of A)) :=
      { residueField := Ω
        hom := wbar ≫ a' ≫ asCoverHom g }
    let p : (finiteEtaleFiberFunctor s).obj (Stacks.ArtinSchreier.cover (ZMod 2) A g) :=
      ⟨wbar ≫ a', Category.assoc wbar a' (asCoverHom g)⟩
    let q : (finiteEtaleFiberFunctor s).obj (Stacks.ArtinSchreier.cover (ZMod 2) A g) :=
      ⟨wbar ≫ b', by change (wbar ≫ b') ≫ asCoverHom g = wbar ≫ a' ≫ asCoverHom g; rw [Category.assoc, hab']⟩
    obtain ⟨c, hc, -⟩ := Stacks.ArtinSchreier.existsUnique_map_coverTranslate s p q
    let h : Multiplicative (ZMod 2) := Multiplicative.ofAdd c
    let tr : Spec (.of (Stacks.ArtinSchreier.Ring (ZMod 2) g)) ⟶ Spec (.of (Stacks.ArtinSchreier.Ring (ZMod 2) g)) :=
      (Stacks.ArtinSchreier.coverTranslate (ZMod 2) A g (Multiplicative.toAdd h)).left
    have htr_w : tr ≫ asCoverHom g = asCoverHom g :=
      MorphismProperty.Over.w (Stacks.ArtinSchreier.coverTranslate (ZMod 2) A g (Multiplicative.toAdd h))
    have hw_eq : (a' ≫ tr) ≫ asCoverHom g = b' ≫ asCoverHom g := by
      rw [Category.assoc, htr_w, hab']
    have hwbar_eq : wbar ≫ (a' ≫ tr) = wbar ≫ b' := by
      rw [← Category.assoc]
      exact congrArg Subtype.val hc
    have : Unramified (asCoverHom g) := inferInstance
    refine ⟨h, hw_eq, ?_⟩
    have hpt : wbar.base (default : Spec (.of Ω)) = w := by
      change (W.fromSpecResidueField w).base ((Spec.map (CommRingCat.ofHom (algebraMap κ Ω))).base default) = w
      exact Scheme.fromSpecResidueField_apply w _
    rw [← hpt]
    exact Scheme.Hom.mem_agreeLocus_of_comp_eq (asCoverHom g) (a' ≫ tr) b' hw_eq wbar hwbar_eq default
  eq_of_comp_eq := fun {V} _ c h₁ h₂ hc => by
    let v : V := Classical.arbitrary V
    let κ : Type := V.residueField v
    let Ω : Type := AlgebraicClosure κ
    let vbar : Spec (.of Ω) ⟶ V :=
      Spec.map (CommRingCat.ofHom (algebraMap κ Ω)) ≫ V.fromSpecResidueField v
    let c' : V ⟶ Spec (.of (Stacks.ArtinSchreier.Ring (ZMod 2) g)) := c
    let tr₁ : Spec (.of (Stacks.ArtinSchreier.Ring (ZMod 2) g)) ⟶ Spec (.of (Stacks.ArtinSchreier.Ring (ZMod 2) g)) :=
      (Stacks.ArtinSchreier.coverTranslate (ZMod 2) A g (Multiplicative.toAdd h₁)).left
    let tr₂ : Spec (.of (Stacks.ArtinSchreier.Ring (ZMod 2) g)) ⟶ Spec (.of (Stacks.ArtinSchreier.Ring (ZMod 2) g)) :=
      (Stacks.ArtinSchreier.coverTranslate (ZMod 2) A g (Multiplicative.toAdd h₂)).left
    have hc' : c' ≫ tr₁ = c' ≫ tr₂ := hc
    let s : GeometricPoint (Spec (.of A)) :=
      { residueField := Ω
        hom := vbar ≫ c' ≫ asCoverHom g }
    let p : (finiteEtaleFiberFunctor s).obj (Stacks.ArtinSchreier.cover (ZMod 2) A g) :=
      ⟨vbar ≫ c', Category.assoc vbar c' (asCoverHom g)⟩
    let q : (finiteEtaleFiberFunctor s).obj (Stacks.ArtinSchreier.cover (ZMod 2) A g) :=
      (finiteEtaleFiberFunctor s).map (Stacks.ArtinSchreier.coverTranslate (ZMod 2) A g (Multiplicative.toAdd h₁)) p
    obtain ⟨c₀, _, huniq⟩ := Stacks.ArtinSchreier.existsUnique_map_coverTranslate s p q
    have h1 : Multiplicative.toAdd h₁ = c₀ := huniq _ rfl
    have h2 : Multiplicative.toAdd h₂ = c₀ := huniq _ (Subtype.ext (by
      change (vbar ≫ c') ≫ tr₂ = (vbar ≫ c') ≫ tr₁
      calc (vbar ≫ c') ≫ tr₂ = vbar ≫ (c' ≫ tr₂) := Category.assoc _ _ _
        _ = vbar ≫ (c' ≫ tr₁) := by rw [← hc']
        _ = (vbar ≫ c') ≫ tr₁ := (Category.assoc _ _ _).symm))
    exact Multiplicative.toAdd.injective (h1.trans h2.symm)

private lemma prime_algebraMap_X_at_origin (K : Type) [Field K] :
    let o0 : PrimeSpectrum (Polynomial K) := AlgebraicGeometry.affineLineOrigin K
    have : o0.asIdeal.IsPrime := o0.isPrime
    Prime (algebraMap (Polynomial K) (Localization.AtPrime o0.asIdeal) Polynomial.X) := by
  let o0 : PrimeSpectrum (Polynomial K) := AlgebraicGeometry.affineLineOrigin K
  have : o0.asIdeal.IsPrime := o0.isPrime
  have hne0 : algebraMap (Polynomial K) (Localization.AtPrime o0.asIdeal) Polynomial.X ≠ 0 :=
    fun h => Polynomial.X_ne_zero (IsLocalization.injective (Localization.AtPrime o0.asIdeal)
      o0.asIdeal.primeCompl_le_nonZeroDivisors (h.trans (map_zero _).symm))
  have hspan : Ideal.span {algebraMap (Polynomial K) (Localization.AtPrime o0.asIdeal) Polynomial.X} =
      IsLocalRing.maximalIdeal (Localization.AtPrime o0.asIdeal) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    have hX : Ideal.map (algebraMap (Polynomial K) (Localization.AtPrime o0.asIdeal)) o0.asIdeal =
        Ideal.map (algebraMap (Polynomial K) (Localization.AtPrime o0.asIdeal)) (Ideal.span {Polynomial.X}) := rfl
    rw [hX, Ideal.map_span, Set.image_singleton]
  have hpr : (Ideal.span {algebraMap (Polynomial K) (Localization.AtPrime o0.asIdeal) Polynomial.X}).IsPrime := by
    rw [hspan]; exact (IsLocalRing.maximalIdeal.isMaximal _).isPrime
  exact (Ideal.span_singleton_prime hne0).mp hpr

private lemma irreducible_of_commRingCat_iso {R S : CommRingCat.{0}} (e : R ≅ S) {x : R}
    (hx : Irreducible x) : Irreducible (e.hom.hom x) :=
  (MulEquiv.irreducible_iff e.commRingCatIsoToRingEquiv.toMulEquiv).mpr hx

private lemma irreducible_germ_X_at_origin (K : Type) [Field K] :
    Irreducible (((Scheme.ΓSpecIso (.of (Polynomial K))).inv ≫
      (Spec (.of (Polynomial K))).presheaf.germ ⊤ (AlgebraicGeometry.affineLineOrigin K) (Set.mem_univ _)).hom
      Polynomial.X) := by
  let o0 : PrimeSpectrum (Polynomial K) := AlgebraicGeometry.affineLineOrigin K
  have h1 := Spec.algebraMap_stalkIso_inv (R := .of (Polynomial K)) (x := o0)
  rw [← ConcreteCategory.congr_hom h1 Polynomial.X]
  exact irreducible_of_commRingCat_iso (Spec.stalkIso (.of (Polynomial K)) o0).symm
    (prime_algebraMap_X_at_origin K).irreducible

private lemma isIso_functionFieldMap_of_isOpenImmersion {U X : Scheme.{0}} [IsIntegral U] [IsIntegral X]
    (j : U ⟶ X) [IsOpenImmersion j] [IsDominant j] : IsIso (Scheme.Hom.functionFieldMap j) := by
  have hη : j.base (genericPoint U) = genericPoint X := genericPoint_eq_of_isOpenImmersion j
  have hsp : X.presheaf.stalkSpecializes (specializes_genericPoint_of_isDominant j) =
      (X.presheaf.stalkCongr (Inseparable.of_eq hη.symm)).hom := rfl
  change IsIso (X.presheaf.stalkSpecializes (specializes_genericPoint_of_isDominant j) ≫
    j.stalkMap (genericPoint U))
  rw [hsp]
  have : IsIso (j.stalkMap (genericPoint U)) := (IsOpenImmersion.iff_isIso_stalkMap.mp inferInstance).2 _
  infer_instance

private lemma appTop_germToFunctionField {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [IsDominant f] :
    f.appTop ≫ X.germToFunctionField ⊤ =
      Y.germToFunctionField ⊤ ≫ Scheme.Hom.functionFieldMap f := by
  change f.appTop ≫ X.presheaf.germ ⊤ (genericPoint X) (Set.mem_univ _) =
    Y.presheaf.germ ⊤ (genericPoint Y) (Set.mem_univ _) ≫
      Y.presheaf.stalkSpecializes (specializes_genericPoint_of_isDominant f) ≫
      f.stalkMap (genericPoint X)
  rw [← Category.assoc, TopCat.Presheaf.germ_stalkSpecializes]
  exact (f.germ_stalkMap ⊤ (genericPoint X) (Set.mem_univ _)).symm

/-- Existence of a uniformizer `π ∈ 𝒪_{ℙ¹, ∞}` whose image in `K(ℙ¹)` equals `x⁻¹`. -/
lemma projectiveLine_infinity_uniformizer_eq_inv (K : Type) [Field K] :
    let gP := projectiveLine K ↘ Spec (.of K)
    let P := projectiveLine K
    let A1 := Spec (.of (Polynomial K))
    let o0 : A1 := AlgebraicGeometry.affineLineOrigin K
    have : IsIntegral P := IsCurve.toIsVariety.toIsIntegral (k := K) (f := gP)
    have : IsIntegral A1 := isIntegral_of_isOpenImmersion (projectiveLineXChart K)
    have : IsDominant (projectiveLineXChart K) :=
      ⟨(projectiveLineXChart K).isOpenEmbedding.isOpen_range.dense ⟨_, o0, rfl⟩⟩
    have : IsIso (Scheme.Hom.functionFieldMap (projectiveLineXChart K)) :=
      isIso_functionFieldMap_of_isOpenImmersion (projectiveLineXChart K)
    let toF_X : CommRingCat.of (Polynomial K) ⟶ P.functionField :=
      (Scheme.ΓSpecIso (.of (Polynomial K))).inv ≫ A1.germToFunctionField ⊤ ≫
        inv (Scheme.Hom.functionFieldMap (projectiveLineXChart K))
    ∃ π : P.presheaf.stalk (projectiveLineInfinity K),
      Irreducible π ∧
      (P.presheaf.stalkSpecializes ((genericPoint_spec P).specializes trivial)).hom π =
        (toF_X.hom Polynomial.X)⁻¹ := by
  let gP := projectiveLine K ↘ Spec (.of K)
  let P := projectiveLine K
  let A1 := Spec (.of (Polynomial K))
  let o0 : A1 := AlgebraicGeometry.affineLineOrigin K
  have : IsIntegral P := IsCurve.toIsVariety.toIsIntegral (k := K) (f := gP)
  have : IsIntegral A1 := isIntegral_of_isOpenImmersion (projectiveLineXChart K)
  have : IsDominant (projectiveLineXChart K) :=
    ⟨(projectiveLineXChart K).isOpenEmbedding.isOpen_range.dense ⟨_, o0, rfl⟩⟩
  have : IsDominant (projectiveLineYChart K) :=
    ⟨(projectiveLineYChart K).isOpenEmbedding.isOpen_range.dense ⟨_, o0, rfl⟩⟩
  have : IsIso (Scheme.Hom.functionFieldMap (projectiveLineXChart K)) :=
    isIso_functionFieldMap_of_isOpenImmersion (projectiveLineXChart K)
  have : IsIso (Scheme.Hom.functionFieldMap (projectiveLineYChart K)) :=
    isIso_functionFieldMap_of_isOpenImmersion (projectiveLineYChart K)
  have hIsoStalk : IsIso ((projectiveLineYChart K).stalkMap o0) :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp (inferInstance : IsOpenImmersion (projectiveLineYChart K))).2 o0
  let eY_stalk : P.presheaf.stalk (projectiveLineInfinity K) ≅ A1.presheaf.stalk o0 :=
    @asIso _ _ _ _ ((projectiveLineYChart K).stalkMap o0) hIsoStalk
  let g0 : CommRingCat.of (Polynomial K) ⟶ A1.presheaf.stalk o0 :=
    (Scheme.ΓSpecIso (.of (Polynomial K))).inv ≫ A1.presheaf.germ ⊤ o0 (Set.mem_univ _)
  let π : P.presheaf.stalk (projectiveLineInfinity K) := eY_stalk.inv.hom (g0.hom Polynomial.X)
  refine ⟨π, ?_, ?_⟩
  · exact irreducible_of_commRingCat_iso eY_stalk.symm (irreducible_germ_X_at_origin K)
  · let ι_inf : P.presheaf.stalk (projectiveLineInfinity K) ⟶ P.functionField :=
      P.presheaf.stalkSpecializes ((genericPoint_spec P).specializes trivial)
    let toF_X : CommRingCat.of (Polynomial K) ⟶ P.functionField :=
      (Scheme.ΓSpecIso (.of (Polynomial K))).inv ≫ A1.germToFunctionField ⊤ ≫
        inv (Scheme.Hom.functionFieldMap (projectiveLineXChart K))
    let toF_Y : CommRingCat.of (Polynomial K) ⟶ P.functionField :=
      (Scheme.ΓSpecIso (.of (Polynomial K))).inv ≫ A1.germToFunctionField ⊤ ≫
        inv (Scheme.Hom.functionFieldMap (projectiveLineYChart K))
    have htoF_Y_π : ι_inf.hom π = toF_Y.hom Polynomial.X := by
      suffices h : (g0 ≫ eY_stalk.inv) ≫ ι_inf = toF_Y from congrArg (fun m => m.hom Polynomial.X) h
      dsimp only [g0, toF_Y, ι_inf]
      rw [Category.assoc, Category.assoc]; congr 1
      rw [IsIso.eq_comp_inv, Category.assoc]
      have hff : eY_stalk.inv ≫ P.presheaf.stalkSpecializes ((genericPoint_spec P).specializes trivial) ≫
          Scheme.Hom.functionFieldMap (projectiveLineYChart K) =
          A1.presheaf.stalkSpecializes ((genericPoint_spec A1).specializes trivial) := by
        rw [Iso.inv_comp_eq]
        dsimp only [eY_stalk, asIso_hom, Scheme.Hom.functionFieldMap]
        rw [← Category.assoc, TopCat.Presheaf.stalkSpecializes_comp]
        exact (projectiveLineYChart K).stalkSpecializes_stalkMap (genericPoint A1) o0
          ((genericPoint_spec A1).specializes trivial)
      rw [Category.assoc, hff]
      exact TopCat.Presheaf.germ_stalkSpecializes A1.presheaf (Set.mem_univ o0)
        ((genericPoint_spec A1).specializes trivial)
    rw [htoF_Y_π]
    let Uxy := Spec (.of (LaurentPolynomial K))
    have : IsIntegral Uxy := isIntegral_of_isOpenImmersion (projectiveLinePuncturedChart K)
    have : Nonempty Uxy := inferInstance
    have : IsDominant (projectiveLinePuncturedChart K) :=
      ⟨(projectiveLinePuncturedChart K).isOpenEmbedding.isOpen_range.dense ⟨_, Classical.arbitrary _, rfl⟩⟩
    have : IsDominant (projectiveLineOverlapYInclusion K) :=
      ⟨(projectiveLineOverlapYInclusion K).isOpenEmbedding.isOpen_range.dense ⟨_, Classical.arbitrary _, rfl⟩⟩
    have : IsIso (Scheme.Hom.functionFieldMap (projectiveLinePuncturedChart K)) :=
      isIso_functionFieldMap_of_isOpenImmersion (projectiveLinePuncturedChart K)
    have : IsIso (Scheme.Hom.functionFieldMap (projectiveLineOverlapYInclusion K)) :=
      isIso_functionFieldMap_of_isOpenImmersion (projectiveLineOverlapYInclusion K)
    have hpb : projectiveLinePuncturedChart K ≫ projectiveLineXChart K =
        projectiveLineOverlapYInclusion K ≫ projectiveLineYChart K :=
      (isPullback_projectiveLineCharts K).w
    have hff_eq : Scheme.Hom.functionFieldMap (projectiveLineXChart K) ≫
          Scheme.Hom.functionFieldMap (projectiveLinePuncturedChart K) =
        Scheme.Hom.functionFieldMap (projectiveLineYChart K) ≫
          Scheme.Hom.functionFieldMap (projectiveLineOverlapYInclusion K) := by
      rw [← functionFieldMap_comp_eq (projectiveLinePuncturedChart K) (projectiveLineXChart K),
        ← functionFieldMap_comp_eq (projectiveLineOverlapYInclusion K) (projectiveLineYChart K)]
      exact functionFieldMap_congr hpb
    have htoF_comp : ∀ (p : Uxy ⟶ A1) (j : A1 ⟶ P) [IsDominant p] [IsDominant j]
        [IsIso (Scheme.Hom.functionFieldMap j)],
        ((Scheme.ΓSpecIso (.of (Polynomial K))).inv ≫ A1.germToFunctionField ⊤ ≫
          inv (Scheme.Hom.functionFieldMap j)) ≫
          (Scheme.Hom.functionFieldMap j ≫ Scheme.Hom.functionFieldMap p) =
        (Scheme.ΓSpecIso (.of (Polynomial K))).inv ≫ p.appTop ≫
          Uxy.germToFunctionField ⊤ := fun p j _ _ _ => by
      rw [Category.assoc, Category.assoc, IsIso.inv_hom_id_assoc]
      congr 1; exact (appTop_germToFunctionField p).symm
    have hX_U : (Scheme.Hom.functionFieldMap (projectiveLineXChart K) ≫
          Scheme.Hom.functionFieldMap (projectiveLinePuncturedChart K)).hom (toF_X.hom Polynomial.X) =
        (Uxy.germToFunctionField ⊤).hom ((Scheme.ΓSpecIso (.of (LaurentPolynomial K))).inv.hom (LaurentPolynomial.T 1)) := by
      have h1 := congrArg (fun m => m.hom Polynomial.X)
        (htoF_comp (projectiveLinePuncturedChart K) (projectiveLineXChart K))
      change (toF_X ≫ Scheme.Hom.functionFieldMap (projectiveLineXChart K) ≫
        Scheme.Hom.functionFieldMap (projectiveLinePuncturedChart K)).hom Polynomial.X = _
      rw [h1]
      have hnat := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (Polynomial.toLaurent (R := K)))
      have h2 := congrArg (fun m => m.hom Polynomial.X) hnat
      change (Uxy.germToFunctionField ⊤).hom (((Scheme.ΓSpecIso (.of (Polynomial K))).inv ≫
        (Spec.map (CommRingCat.ofHom (Polynomial.toLaurent (R := K)))).appTop).hom Polynomial.X) = _
      rw [← h2]
      exact congrArg (fun x => (Uxy.germToFunctionField ⊤).hom ((Scheme.ΓSpecIso (.of (LaurentPolynomial K))).inv.hom x))
        Polynomial.toLaurent_X
    have hY_U : (Scheme.Hom.functionFieldMap (projectiveLineYChart K) ≫
          Scheme.Hom.functionFieldMap (projectiveLineOverlapYInclusion K)).hom (toF_Y.hom Polynomial.X) =
        (Uxy.germToFunctionField ⊤).hom ((Scheme.ΓSpecIso (.of (LaurentPolynomial K))).inv.hom (LaurentPolynomial.T (-1))) := by
      have h1 := congrArg (fun m => m.hom Polynomial.X)
        (htoF_comp (projectiveLineOverlapYInclusion K) (projectiveLineYChart K))
      change (toF_Y ≫ Scheme.Hom.functionFieldMap (projectiveLineYChart K) ≫
        Scheme.Hom.functionFieldMap (projectiveLineOverlapYInclusion K)).hom Polynomial.X = _
      rw [h1]
      have hpY : projectiveLineOverlapYInclusion K =
          (projectiveLineInversionIso K).hom ≫ projectiveLinePuncturedChart K :=
        (projectiveLineInversionIso_hom_comp_puncturedChart K).symm
      rw [hpY]
      have hnat1 := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (Polynomial.toLaurent (R := K)))
      have h2 := congrArg (fun m => m.hom Polynomial.X) hnat1
      change (Uxy.germToFunctionField ⊤).hom
        ((projectiveLineInversionIso K).hom.appTop.hom
          (((Scheme.ΓSpecIso (.of (Polynomial K))).inv ≫
            (Spec.map (CommRingCat.ofHom (Polynomial.toLaurent (R := K)))).appTop).hom Polynomial.X)) = _
      rw [← h2]
      have hnat2 := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (LaurentPolynomial.invert (R := K)).toRingHom)
      have h3 := congrArg (fun m => m.hom (LaurentPolynomial.T 1)) hnat2
      have hinv_hom : (projectiveLineInversionIso K).hom =
          Spec.map (CommRingCat.ofHom (LaurentPolynomial.invert (R := K)).toRingHom) := rfl
      rw [hinv_hom]
      change (Uxy.germToFunctionField ⊤).hom
        (((Scheme.ΓSpecIso (.of (LaurentPolynomial K))).inv ≫
          (Spec.map (CommRingCat.ofHom (LaurentPolynomial.invert (R := K)).toRingHom)).appTop).hom
          (Polynomial.toLaurent (R := K) Polynomial.X)) = _
      rw [Polynomial.toLaurent_X, ← h3]
      exact congrArg (fun x => (Uxy.germToFunctionField ⊤).hom ((Scheme.ΓSpecIso (.of (LaurentPolynomial K))).inv.hom x))
        (LaurentPolynomial.invert_T 1)
    have hinj_U : Function.Injective (Scheme.Hom.functionFieldMap (projectiveLineXChart K) ≫
        Scheme.Hom.functionFieldMap (projectiveLinePuncturedChart K)).hom :=
      (asIso (Scheme.Hom.functionFieldMap (projectiveLineXChart K) ≫
        Scheme.Hom.functionFieldMap (projectiveLinePuncturedChart K))).commRingCatIsoToRingEquiv.injective
    have hmul1 : toF_X.hom Polynomial.X * toF_Y.hom Polynomial.X = 1 := by
      apply hinj_U
      rw [map_mul, map_one, hX_U, hff_eq, hY_U, ← map_mul, ← map_mul, ← LaurentPolynomial.T_add,
        add_neg_cancel, LaurentPolynomial.T_zero, map_one, map_one]
    exact eq_inv_of_mul_eq_one_right hmul1

/-- Any `K`-rational point on the `x`-chart of `ℙ¹_K` is closed in `ℙ¹_K`. -/
lemma isClosed_projectiveLineXChart_eval (K : Type) [Field K] (c : K) :
    let p : Spec (.of (Polynomial K)) := (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom c))).base default
    IsClosed ({(projectiveLineXChart K).base p} : Set (projectiveLine K)) := by
  let s : Spec (.of K) ⟶ projectiveLine K :=
    Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom c)) ≫ projectiveLineXChart K
  have hs_comp : s ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) := by
    dsimp only [s]
    rw [Category.assoc, projectiveLineXChart_comp_structureMorphism]
    dsimp only [projectiveLineAffineStructureMorphism]
    rw [← Spec.map_comp, ← Spec.map_id]; congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun x => Polynomial.eval_C)
  have : IsProper (s ≫ (projectiveLine K ↘ Spec (.of K))) := hs_comp ▸ inferInstance
  have : IsProper s := IsProper.of_comp s (projectiveLine K ↘ Spec (.of K))
  let p0 : projectiveLine K :=
    (projectiveLineXChart K).base ((Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom c))).base default)
  have hrange : Set.range s.base = {p0} := by
    ext x; constructor
    · rintro ⟨u, rfl⟩
      have hu : u = default := Subsingleton.elim u default
      rw [hu]; rfl
    · rintro rfl; exact ⟨default, rfl⟩
  change IsClosed ({p0} : Set (projectiveLine K))
  rw [← hrange]
  exact s.isClosedMap.isClosed_range

/-- The translation involution `T ↦ T + 1` on `ℙ¹_K` (in char `2`) has NO fixed closed points on
the `x`-chart and fixes `∞` with fixed-point multiplicity `2` (Artin–Schreier slope `1`). -/
lemma projectiveLine_add_one_fixedPointMult (K : Type) [Field K] [CharP K 2] [IsAlgClosed K]
    (Ψ : projectiveLine K ≅ projectiveLine K)
    (hΨ_q : Ψ.hom ≫ (projectiveLine K ↘ Spec (.of K)) = projectiveLine K ↘ Spec (.of K))
    (hΨ_X_hom : projectiveLineXChart K ≫ Ψ.hom =
      Spec.map (CommRingCat.ofHom (Polynomial.aeval (Polynomial.X + 1 : Polynomial K)).toRingHom) ≫
        projectiveLineXChart K) :
    (∀ a : Spec (.of (Polynomial K)),
      IsClosed ({(projectiveLineXChart K).base a} : Set (projectiveLine K)) →
      Ψ.hom.base ((projectiveLineXChart K).base a) ≠ (projectiveLineXChart K).base a) ∧
    (∃ hfix : Ψ.hom.base (projectiveLineInfinity K) = projectiveLineInfinity K,
      curveFixedPointMult (projectiveLine K ↘ Spec (.of K)) Ψ hΨ_q
        ⟨projectiveLineInfinity K, isClosed_projectiveLineInfinity K⟩
        hfix = 2) := by
  have h2K : (2 : K) = 0 := CharP.cast_eq_zero K 2
  let σ : Polynomial K →+* Polynomial K := (Polynomial.aeval (Polynomial.X + 1 : Polynomial K)).toRingHom
  have hσ_X : σ Polynomial.X = Polynomial.X + 1 := Polynomial.aeval_X _
  have hσ_C : ∀ c : K, σ (Polynomial.C c) = Polynomial.C c := fun c => Polynomial.aeval_C _ c
  have hΨ_X : ∀ x : Spec (.of (Polynomial K)),
      Ψ.hom.base ((projectiveLineXChart K).base x) =
        (projectiveLineXChart K).base ((Spec.map (CommRingCat.ofHom σ)).base x) := fun x => by
    change (projectiveLineXChart K ≫ Ψ.hom).base x = (Spec.map (CommRingCat.ofHom σ) ≫ projectiveLineXChart K).base x
    rw [hΨ_X_hom]
  have hno_fix_X : ∀ a : Spec (.of (Polynomial K)),
      IsClosed ({(projectiveLineXChart K).base a} : Set (projectiveLine K)) →
      Ψ.hom.base ((projectiveLineXChart K).base a) ≠ (projectiveLineXChart K).base a := by
    intro a hcl hfix
    have hfix_a : (Spec.map (CommRingCat.ofHom σ)).base a = a :=
      (projectiveLineXChart K).isOpenEmbedding.injective ((hΨ_X a).symm.trans hfix)
    have hcl_a : IsClosed ({a} : Set (Spec (.of (Polynomial K)))) := by
      have := hcl.preimage (projectiveLineXChart K).base.hom.continuous
      have hpre : (projectiveLineXChart K).base ⁻¹' {(projectiveLineXChart K).base a} = {a} := by
        ext z; exact (projectiveLineXChart K).isOpenEmbedding.injective.eq_iff
      rwa [hpre] at this
    have hmax : a.asIdeal.IsMaximal := PrimeSpectrum.isClosed_singleton_iff_isMaximal a |>.mp hcl_a
    have hne_bot : a.asIdeal ≠ ⊥ := by
      intro hbot
      have hnot : ¬ (⊥ : Ideal (Polynomial K)).IsMaximal := by
        intro hbotM
        have hlt : (⊥ : Ideal (Polynomial K)) < Ideal.span {Polynomial.X} :=
          bot_lt_iff_ne_bot.mpr (fun h => Polynomial.X_ne_zero (Ideal.span_singleton_eq_bot.mp h))
        have htop := hbotM.eq_of_le (Ideal.span_singleton_prime Polynomial.X_ne_zero |>.mpr Polynomial.prime_X).ne_top hlt.le
        exact hlt.ne htop
      exact hnot (hbot ▸ hmax)
    obtain ⟨p, hp_mon, hp_irr, hp_span⟩ := exists_monic_irreducible_asIdeal_eq_span a hne_bot
    have hdeg1 := IsAlgClosed.degree_eq_one_of_irreducible K hp_irr
    have hX := Polynomial.eq_X_add_C_of_degree_eq_one hdeg1
    rw [hp_mon.leadingCoeff, Polynomial.C_1, one_mul] at hX
    let c : K := p.coeff 0
    have hXc_mem : Polynomial.X + Polynomial.C c ∈ a.asIdeal := by
      rw [hp_span, hX]; exact Ideal.subset_span rfl
    have hcomap : Ideal.comap σ a.asIdeal = a.asIdeal := congrArg PrimeSpectrum.asIdeal hfix_a
    have hXc1_mem : Polynomial.X + 1 + Polynomial.C c ∈ a.asIdeal := by
      have : σ (Polynomial.X + Polynomial.C c) ∈ a.asIdeal := by
        change Polynomial.X + Polynomial.C c ∈ Ideal.comap σ a.asIdeal
        rw [hcomap]; exact hXc_mem
      simpa [map_add, hσ_X, hσ_C] using this
    have h1_mem : (1 : Polynomial K) ∈ a.asIdeal := by
      have hsub := a.asIdeal.sub_mem hXc1_mem hXc_mem
      have heq : (Polynomial.X + 1 + Polynomial.C c) - (Polynomial.X + Polynomial.C c) = 1 := by ring
      rwa [heq] at hsub
    exact a.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1_mem isUnit_one)
  have hfix_inf : Ψ.hom.base (projectiveLineInfinity K) = projectiveLineInfinity K := by
    rcases mem_range_projectiveLineXChart_or_eq_infinity (Ψ.hom.base (projectiveLineInfinity K)) with ⟨a, ha⟩ | hinf
    · exfalso
      have hinv_a : Ψ.inv.base ((projectiveLineXChart K).base a) = projectiveLineInfinity K := by
        rw [ha, ← Scheme.Hom.comp_apply, Ψ.hom_inv_id]; rfl
      have hσ_inv : σ.comp σ = RingHom.id (Polynomial K) := by
        apply Polynomial.ringHom_ext
        · intro c; simp
        · simp only [RingHom.comp_apply, hσ_X, map_add, map_one, RingHom.id_apply]
          have h2P : (2 : Polynomial K) = 0 := by
            rw [← map_ofNat (Polynomial.C : K →+* Polynomial K) 2, h2K, map_zero]
          linear_combination h2P
      have hΨ_inv_X : (projectiveLineXChart K).base ((Spec.map (CommRingCat.ofHom σ)).base a) =
          Ψ.inv.base ((projectiveLineXChart K).base a) := by
        apply (Scheme.homeoOfIso Ψ).injective
        change Ψ.hom.base ((projectiveLineXChart K).base ((Spec.map (CommRingCat.ofHom σ)).base a)) =
          Ψ.hom.base (Ψ.inv.base ((projectiveLineXChart K).base a))
        rw [hΨ_X, ← Scheme.Hom.comp_apply (Spec.map (CommRingCat.ofHom σ)) (Spec.map (CommRingCat.ofHom σ)),
          ← Spec.map_comp, ← Scheme.Hom.comp_apply Ψ.inv Ψ.hom, Ψ.inv_hom_id]
        have : CommRingCat.ofHom σ ≫ CommRingCat.ofHom σ = 𝟙 (CommRingCat.of (Polynomial K)) :=
          CommRingCat.hom_ext hσ_inv
        rw [this, Spec.map_id]; rfl
      rw [hinv_a] at hΨ_inv_X
      obtain ⟨w, -, hw⟩ := (projectiveLineXChart_base_eq_projectiveLineYChart_base_iff K _
        (AlgebraicGeometry.affineLineOrigin K)).mp hΨ_inv_X
      exact (mem_range_projectiveLineOverlapYInclusion_iff K _).mp ⟨w, hw⟩ (Ideal.subset_span rfl)
    · exact hinf
  refine ⟨hno_fix_X, hfix_inf, ?_⟩
  let gP := projectiveLine K ↘ Spec (.of K)
  let P := projectiveLine K
  let A1 := Spec (.of (Polynomial K))
  let o0 : A1 := AlgebraicGeometry.affineLineOrigin K
  let y_inf : Stacks.Zeta.ClosedPoint P := ⟨projectiveLineInfinity K, isClosed_projectiveLineInfinity K⟩
  let _ : Algebra K (P.presheaf.stalk y_inf.1) :=
    ((Scheme.ΓSpecIso (.of K)).inv ≫ gP.appTop ≫ P.presheaf.germ ⊤ y_inf.1 (Set.mem_univ _)).hom.toAlgebra
  have hDVR : IsDiscreteValuationRing (P.presheaf.stalk y_inf.1) :=
    IsCurve.isDiscreteValuationRing_stalk_of_isClosed K gP y_inf.2
  have : IsIntegral P := IsCurve.toIsVariety.toIsIntegral (k := K) (f := gP)
  have : IsIntegral A1 := isIntegral_of_isOpenImmersion (projectiveLineXChart K)
  have : IsDominant (projectiveLineXChart K) :=
    ⟨(projectiveLineXChart K).isOpenEmbedding.isOpen_range.dense ⟨_, o0, rfl⟩⟩
  have : IsIso (Scheme.Hom.functionFieldMap (projectiveLineXChart K)) :=
    isIso_functionFieldMap_of_isOpenImmersion (projectiveLineXChart K)
  obtain ⟨π, hπ_irr, hπ_eq_inv⟩ := projectiveLine_infinity_uniformizer_eq_inv K
  let ι_inf : P.presheaf.stalk y_inf.1 ⟶ P.functionField :=
    P.presheaf.stalkSpecializes ((genericPoint_spec P).specializes trivial)
  have hι_inf_eq : ∀ z : P.presheaf.stalk y_inf.1,
      ι_inf.hom z = algebraMap (P.presheaf.stalk y_inf.1) P.functionField z := fun _ => rfl
  have hι_inf_inj : Function.Injective ι_inf.hom :=
    IsFractionRing.injective (P.presheaf.stalk y_inf.1) P.functionField
  let toF_X : CommRingCat.of (Polynomial K) ⟶ P.functionField :=
    (Scheme.ΓSpecIso (.of (Polynomial K))).inv ≫ A1.germToFunctionField ⊤ ≫
      inv (Scheme.Hom.functionFieldMap (projectiveLineXChart K))
  let xF : P.functionField := toF_X.hom Polynomial.X
  have htoF_X_inj : Function.Injective toF_X.hom := by
    have h1 : Function.Injective ((Scheme.ΓSpecIso (.of (Polynomial K))).inv ≫ A1.germToFunctionField ⊤).hom :=
      (A1.germToFunctionField_injective ⊤).comp
        (Scheme.ΓSpecIso (.of (Polynomial K))).commRingCatIsoToRingEquiv.symm.injective
    exact (asIso (inv (Scheme.Hom.functionFieldMap (projectiveLineXChart K)))).commRingCatIsoToRingEquiv.injective.comp h1
  have hxF_ne : xF ≠ 0 := fun h0 => Polynomial.X_ne_zero (htoF_X_inj (h0.trans (map_zero _).symm))
  have hΨ_xF : (Scheme.Hom.functionFieldMap Ψ.hom).hom xF = xF + 1 := by
    have : IsDominant (Spec.map (CommRingCat.ofHom σ)) := by
      have hσ_inv : σ.comp σ = RingHom.id (Polynomial K) := by
        apply Polynomial.ringHom_ext
        · intro c; simp
        · simp only [RingHom.comp_apply, hσ_X, map_add, map_one, RingHom.id_apply]
          have h2P : (2 : Polynomial K) = 0 := by
            rw [← map_ofNat (Polynomial.C : K →+* Polynomial K) 2, h2K, map_zero]
          linear_combination h2P
      have hIso : IsIso (Spec.map (CommRingCat.ofHom σ)) :=
        ⟨⟨Spec.map (CommRingCat.ofHom σ), by rw [← Spec.map_comp]; exact (congrArg Spec.map (CommRingCat.hom_ext hσ_inv)).trans (Spec.map_id _),
          by rw [← Spec.map_comp]; exact (congrArg Spec.map (CommRingCat.hom_ext hσ_inv)).trans (Spec.map_id _)⟩⟩
      infer_instance
    have hff_X : Scheme.Hom.functionFieldMap Ψ.hom ≫ Scheme.Hom.functionFieldMap (projectiveLineXChart K) =
        Scheme.Hom.functionFieldMap (projectiveLineXChart K) ≫ Scheme.Hom.functionFieldMap (Spec.map (CommRingCat.ofHom σ)) := by
      rw [← functionFieldMap_comp_eq (projectiveLineXChart K) Ψ.hom,
        ← functionFieldMap_comp_eq (Spec.map (CommRingCat.ofHom σ)) (projectiveLineXChart K)]
      exact functionFieldMap_congr hΨ_X_hom
    have h1 : (Scheme.Hom.functionFieldMap (projectiveLineXChart K)).hom ((Scheme.Hom.functionFieldMap Ψ.hom).hom xF) =
        (Scheme.Hom.functionFieldMap (projectiveLineXChart K)).hom (xF + 1) := by
      change (Scheme.Hom.functionFieldMap Ψ.hom ≫ Scheme.Hom.functionFieldMap (projectiveLineXChart K)).hom xF = _
      rw [hff_X]
      change (Scheme.Hom.functionFieldMap (Spec.map (CommRingCat.ofHom σ))).hom
        ((Scheme.Hom.functionFieldMap (projectiveLineXChart K)).hom xF) = _
      have hjX_xF : (Scheme.Hom.functionFieldMap (projectiveLineXChart K)).hom xF =
          (A1.germToFunctionField ⊤).hom ((Scheme.ΓSpecIso (.of (Polynomial K))).inv.hom Polynomial.X) := by
        have hm : toF_X ≫ Scheme.Hom.functionFieldMap (projectiveLineXChart K) =
            (Scheme.ΓSpecIso (.of (Polynomial K))).inv ≫ A1.germToFunctionField ⊤ := by
          dsimp only [toF_X]
          rw [Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
        exact ConcreteCategory.congr_hom hm Polynomial.X
      rw [hjX_xF, map_add, map_one, hjX_xF]
      have h2 := ConcreteCategory.congr_hom (appTop_germToFunctionField (Spec.map (CommRingCat.ofHom σ)))
        ((Scheme.ΓSpecIso (.of (Polynomial K))).inv.hom Polynomial.X)
      change ((Spec (.of (Polynomial K))).germToFunctionField ⊤ ≫
        Scheme.Hom.functionFieldMap (Spec.map (CommRingCat.ofHom σ))).hom
        ((Scheme.ΓSpecIso (.of (Polynomial K))).inv.hom Polynomial.X) = _
      rw [← h2]
      have hnat := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom σ)
      have h3 : (Spec.map (CommRingCat.ofHom σ)).appTop.hom
          ((Scheme.ΓSpecIso (.of (Polynomial K))).inv.hom Polynomial.X) =
          (Scheme.ΓSpecIso (.of (Polynomial K))).inv.hom (σ Polynomial.X) :=
        ConcreteCategory.congr_hom hnat.symm Polynomial.X
      change (A1.germToFunctionField ⊤).hom ((Spec.map (CommRingCat.ofHom σ)).appTop.hom
        ((Scheme.ΓSpecIso (.of (Polynomial K))).inv.hom Polynomial.X)) = _
      rw [h3, hσ_X, map_add, map_one, map_add, map_one]
    exact (asIso (Scheme.Hom.functionFieldMap (projectiveLineXChart K))).commRingCatIsoToRingEquiv.injective h1
  let ψ_st := stalkAlgEquivOfIso gP Ψ hΨ_q y_inf hfix_inf
  have hι_ψ : ∀ z : P.presheaf.stalk y_inf.1,
      ι_inf.hom (ψ_st z) = (Scheme.Hom.functionFieldMap Ψ.hom).hom (ι_inf.hom z) := fun z => by
    rw [hι_inf_eq, hι_inf_eq, ← functionFieldAlgEquivOfIso_algebraMap_stalk gP Ψ hΨ_q y_inf hfix_inf z]
    exact functionFieldRingEquivOfIso_symm_apply Ψ _
  have hrel : (ψ_st π - π) * (1 + π) = -(π ^ 2) := by
    apply hι_inf_inj
    rw [map_mul, map_sub, map_add, map_one, map_neg, map_pow, hι_ψ π, hπ_eq_inv, map_inv₀, hΨ_xF]
    have hxF1_ne : xF + 1 ≠ 0 := by
      intro h0
      have hX1 : toF_X.hom (Polynomial.X + 1) = 0 := by rw [map_add, map_one]; exact h0
      have h0' : (Polynomial.X + 1 : Polynomial K) = 0 := htoF_X_inj (hX1.trans (map_zero _).symm)
      have hdeg := congrArg Polynomial.natDegree h0'
      simp at hdeg
    have hdenom_ne : (xF + 1) * xF * xF ≠ 0 := mul_ne_zero (mul_ne_zero hxF1_ne hxF_ne) hxF_ne
    apply mul_right_cancel₀ hdenom_ne
    have hA : ((xF + 1)⁻¹ - xF⁻¹) * ((xF + 1) * xF) = -1 := by
      have h1 : (xF + 1)⁻¹ * ((xF + 1) * xF) = xF := by
        rw [← mul_assoc, inv_mul_cancel₀ hxF1_ne, one_mul]
      have h2 : xF⁻¹ * ((xF + 1) * xF) = xF + 1 := by
        rw [mul_comm (xF + 1) xF, ← mul_assoc, inv_mul_cancel₀ hxF_ne, one_mul]
      rw [sub_mul, h1, h2]; ring
    have hB : (1 + xF⁻¹) * xF = xF + 1 := by
      rw [add_mul, one_mul, inv_mul_cancel₀ hxF_ne]
    have hLHS : ((xF + 1)⁻¹ - xF⁻¹) * (1 + xF⁻¹) * ((xF + 1) * xF * xF) = -(xF + 1) := by
      calc ((xF + 1)⁻¹ - xF⁻¹) * (1 + xF⁻¹) * ((xF + 1) * xF * xF)
          = (((xF + 1)⁻¹ - xF⁻¹) * ((xF + 1) * xF)) * ((1 + xF⁻¹) * xF) := by ring
        _ = (-1) * (xF + 1) := by rw [hA, hB]
        _ = -(xF + 1) := by ring
    have hRHS : -(xF⁻¹ ^ 2) * ((xF + 1) * xF * xF) = -(xF + 1) := by
      calc -(xF⁻¹ ^ 2) * ((xF + 1) * xF * xF)
          = -((xF⁻¹ * xF) * (xF⁻¹ * xF) * (xF + 1)) := by ring
        _ = -(xF + 1) := by rw [inv_mul_cancel₀ hxF_ne]; ring
    exact hLHS.trans hRHS.symm
  have hval_π : IsDiscreteValuationRing.addVal (P.presheaf.stalk y_inf.1) π = 1 :=
    IsDiscreteValuationRing.addVal_uniformizer hπ_irr
  have hunit_1π : IsUnit (1 + π) := by
    by_contra hnu
    have h1 : 1 + π ∈ IsLocalRing.maximalIdeal (P.presheaf.stalk y_inf.1) :=
      (IsLocalRing.mem_maximalIdeal _).mpr hnu
    have h2 : π ∈ IsLocalRing.maximalIdeal (P.presheaf.stalk y_inf.1) :=
      (IsLocalRing.mem_maximalIdeal _).mpr hπ_irr.not_isUnit
    have h3 : (1 : P.presheaf.stalk y_inf.1) ∈ IsLocalRing.maximalIdeal (P.presheaf.stalk y_inf.1) := by
      simpa using (IsLocalRing.maximalIdeal (P.presheaf.stalk y_inf.1)).sub_mem h1 h2
    exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top (Ideal.eq_top_of_isUnit_mem _ h3 isUnit_one)
  have hval_1π : IsDiscreteValuationRing.addVal (P.presheaf.stalk y_inf.1) (1 + π) = 0 := by
    obtain ⟨u, hu⟩ := hunit_1π
    rw [← hu]
    have h0 := congrArg (IsDiscreteValuationRing.addVal (P.presheaf.stalk y_inf.1)) u.mul_inv
    rw [AddValuation.map_mul, AddValuation.map_one] at h0
    exact (add_eq_zero.mp h0).1
  have hval_diff : IsDiscreteValuationRing.addVal (P.presheaf.stalk y_inf.1) (ψ_st π - π) = 2 := by
    have h1 := congrArg (IsDiscreteValuationRing.addVal (P.presheaf.stalk y_inf.1)) hrel
    rw [AddValuation.map_mul, hval_1π, add_zero, AddValuation.map_neg, sq, AddValuation.map_mul, hval_π] at h1
    exact h1
  have hmult := curveFixedPointMult_eq_addVal_toNat gP Ψ hΨ_q y_inf hfix_inf hπ_irr
  change curveFixedPointMult gP Ψ hΨ_q y_inf hfix_inf = 2
  rw [hmult, hval_diff]
  rfl

set_option maxHeartbeats 600000 in
/-- Explicit `ℙ¹_K`-compactification of the Artin–Schreier cover `T² - T = γ / t` on `𝔾_m`:
`Vb = ℙ¹_K`, `fb(∞) = 0`, and the deck involution acts as `T ↦ T + 1` on the `x`-chart. -/
lemma exists_gmAsCoverCompactification (K : Type) [Field K] [CharP K 2] [PerfectField K]
    (γ : K) (hγ : γ ≠ 0) :
    letI : Algebra (ZMod 2) (GmRing K) := algebraZMod2OfChar2 K (GmRing K)
    let R_AS := Stacks.ArtinSchreier.Ring (ZMod 2) (gmAsElem K γ)
    ∃ (hInt : IsIntegral (Spec (.of R_AS)))
      (jAS : Spec (.of R_AS) ⟶ projectiveLine K)
      (hjAS : IsOpenImmersion jAS)
      (fb : projectiveLine K ⟶ projectiveLine K)
      (hjfb : jAS ≫ fb = asCoverHom (gmAsElem K γ) ≫ gmToProjectiveLine K)
      (hfbq : fb ≫ (projectiveLine K ↘ Spec (.of K)) = (projectiveLine K ↘ Spec (.of K)))
      (hfb_fin : IsFinite fb)
      (hpb : IsPullback jAS (asCoverHom (gmAsElem K γ)) fb (gmToProjectiveLine K))
      (hfin : ((Set.range jAS.base)ᶜ).Finite)
      (hcl : ∀ y : projectiveLine K, y ∉ Set.range jAS.base → IsClosed ({y} : Set (projectiveLine K))),
      fb.base (projectiveLineInfinity K) = projectiveLineZero K ∧
      letI : IsIntegral (Spec (.of R_AS)) := hInt
      letI : IrreducibleSpace (Spec (.of R_AS)) := inferInstance
      letI : ConnectedSpace (Spec (.of R_AS)) := inferInstance
      let C : CoverCompactification K (projectiveLine K ↘ Spec (.of K)) (gmToProjectiveLine K)
          (asCoverHom (gmAsElem K γ)) :=
        ⟨projectiveLine K, projectiveLine K ↘ Spec (.of K), jAS, hjAS, fb, hjfb, hfbq,
          inferInstance, inferInstance, inferInstance, hfb_fin, hpb, hfin, hcl⟩
      let G_AS := asGaloisCovering (gmAsElem K γ)
      let e1 : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
      let Ψ := C.extend (gmToSpec K) (gmToProjectiveLine_comp_structureMorphism K)
        (G_AS.act e1) (G_AS.act_comp_hom e1)
      let σ : Polynomial K →+* Polynomial K := (Polynomial.aeval (Polynomial.X + 1 : Polynomial K)).toRingHom
      projectiveLineXChart K ≫ Ψ = Spec.map (CommRingCat.ofHom σ) ≫ projectiveLineXChart K := by
  let _ : Algebra (ZMod 2) (GmRing K) := algebraZMod2OfChar2 K (GmRing K)
  let R_AS := Stacks.ArtinSchreier.Ring (ZMod 2) (gmAsElem K γ)
  let S_AS := Localization.Away (Polynomial.X * (Polynomial.X - 1) : Polynomial K)
  obtain ⟨eAS, heC, heX, het⟩ := exists_gmAsRingEquiv K γ hγ
  let jS_aff : Spec (.of S_AS) ⟶ Spec (.of (Polynomial K)) :=
    Spec.map (CommRingCat.ofHom (algebraMap (Polynomial K) S_AS))
  have : IsOpenImmersion jS_aff :=
    IsOpenImmersion.of_isLocalization (Polynomial.X * (Polynomial.X - 1) : Polynomial K)
  let jS : Spec (.of S_AS) ⟶ projectiveLine K := jS_aff ≫ projectiveLineXChart K
  have : IsOpenImmersion jS := inferInstance
  let eSpecAS : Spec (.of R_AS) ≅ Spec (.of S_AS) :=
    { hom := Spec.map (CommRingCat.ofHom eAS.symm.toRingHom)
      inv := Spec.map (CommRingCat.ofHom eAS.toRingHom)
      hom_inv_id := by
        rw [← Spec.map_comp, ← Spec.map_id]; congr 1
        exact CommRingCat.hom_ext (RingHom.ext fun x => eAS.symm_apply_apply x)
      inv_hom_id := by
        rw [← Spec.map_comp, ← Spec.map_id]; congr 1
        exact CommRingCat.hom_ext (RingHom.ext fun x => eAS.apply_symm_apply x) }
  have : IsIso eSpecAS.hom := eSpecAS.isIso_hom
  have : IsOpenImmersion eSpecAS.hom := inferInstance
  let jAS : Spec (.of R_AS) ⟶ projectiveLine K := eSpecAS.hom ≫ jS
  have hjAS : IsOpenImmersion jAS := inferInstance
  have hP_int : IsIntegral (projectiveLine K) :=
    IsCurve.toIsVariety.toIsIntegral (k := K) (f := projectiveLine K ↘ Spec (.of K))
  have hXX1_ne : (Polynomial.X * (Polynomial.X - 1) : Polynomial K) ≠ 0 :=
    mul_ne_zero Polynomial.X_ne_zero (by
      intro h0; have := congrArg (Polynomial.eval 0) h0; simp at this)
  have hDomS : IsDomain S_AS :=
    IsLocalization.isDomain_of_le_nonZeroDivisors S_AS
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hXX1_ne))
  have : Nonempty (Spec (.of S_AS)) := ⟨⟨⊥, Ideal.isPrime_bot⟩⟩
  have hS_int : IsIntegral (Spec (.of S_AS)) := isIntegral_of_isOpenImmersion jS
  have : Nonempty (Spec (.of R_AS)) := ⟨eSpecAS.inv.base (Classical.arbitrary (Spec (.of S_AS)))⟩
  have hR_int : IsIntegral (Spec (.of R_AS)) := isIntegral_of_isOpenImmersion jAS
  have hIrr : IrreducibleSpace (Spec (.of R_AS)) := inferInstance
  have hConn : ConnectedSpace (Spec (.of R_AS)) := inferInstance
  have hNE : Nonempty (Spec (.of R_AS)) := inferInstance
  have hRange_jAS : Set.range jAS.base = Set.range jS.base := by
    change Set.range (eSpecAS.hom ≫ jS).base = Set.range jS.base
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, (eSpecAS.hom.surjective).range_comp]
  let p1_aff : Spec (.of (Polynomial K)) :=
    (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (1 : K)))).base default
  let p1_P : projectiveLine K := (projectiveLineXChart K).base p1_aff
  have hp1_ideal : p1_aff.asIdeal = Ideal.span {Polynomial.X - 1} := by
    ext f
    change f.eval 1 ∈ (⊥ : Ideal K) ↔ f ∈ Ideal.span {Polynomial.X - 1}
    rw [Ideal.mem_bot, Ideal.mem_span_singleton, ← Polynomial.C_1, Polynomial.dvd_iff_isRoot]; rfl
  have hcompl_sub : (Set.range jAS.base)ᶜ ⊆ {projectiveLineZero K, p1_P, projectiveLineInfinity K} := by
    intro x hx
    rw [Set.mem_compl_iff, hRange_jAS] at hx
    by_cases hinf : x = projectiveLineInfinity K
    · exact Or.inr (Or.inr hinf)
    · obtain ⟨a, rfl⟩ := (mem_range_projectiveLineXChart_iff_ne_infinity K x).mpr hinf
      have ha_not : a ∉ Set.range jS_aff.base := fun ⟨w, hw⟩ => hx ⟨w, congrArg (projectiveLineXChart K).base hw⟩
      have hD : a ∈ Set.range jS_aff.base ↔ (Polynomial.X * (Polynomial.X - 1) : Polynomial K) ∉ a.asIdeal := by
        let a' : PrimeSpectrum (Polynomial K) := a
        have h := Set.ext_iff.mp (PrimeSpectrum.localization_away_comap_range S_AS
          (Polynomial.X * (Polynomial.X - 1) : Polynomial K)) a'
        rw [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen] at h
        exact h
      have hmem : (Polynomial.X * (Polynomial.X - 1) : Polynomial K) ∈ a.asIdeal := by
        by_contra hnot; exact ha_not (hD.mpr hnot)
      rcases a.isPrime.mem_or_mem hmem with hX | hX1
      · left; exact congrArg (projectiveLineXChart K).base (eq_affineLineOrigin_of_X_mem a hX)
      · right; left
        have ha_eq : a = p1_aff := by
          refine PrimeSpectrum.ext ?_
          have hmax : (Ideal.span {(Polynomial.X - 1 : Polynomial K)}).IsMaximal := by
            have hirr : Irreducible (Polynomial.X - 1 : Polynomial K) := by
              simpa [Polynomial.C_1] using Polynomial.irreducible_X_sub_C (1 : K)
            simpa [← Ideal.submodule_span_eq] using PrincipalIdealRing.isMaximal_of_irreducible hirr
          have hle : Ideal.span {(Polynomial.X - 1 : Polynomial K)} ≤ a.asIdeal := by
            rw [Ideal.span_le]; simpa using hX1
          exact (hmax.eq_of_le a.isPrime.ne_top hle).symm.trans hp1_ideal.symm
        exact congrArg (projectiveLineXChart K).base ha_eq
  have hfin : ((Set.range jAS.base)ᶜ).Finite :=
    (Set.Finite.insert _ (Set.Finite.insert _ (Set.finite_singleton _))).subset hcompl_sub
  have hcl : ∀ y : projectiveLine K, y ∉ Set.range jAS.base → IsClosed ({y} : Set (projectiveLine K)) := by
    intro y hy
    rcases hcompl_sub hy with rfl | rfl | rfl
    · exact isClosed_projectiveLineZero K
    · exact isClosed_projectiveLineXChart_eval K 1
    · exact isClosed_projectiveLineInfinity K
  have hjAS_q : jAS ≫ (projectiveLine K ↘ Spec (.of K)) = asCoverHom (gmAsElem K γ) ≫ gmToSpec K := by
    dsimp only [jAS, jS]
    rw [Category.assoc, Category.assoc, projectiveLineXChart_comp_structureMorphism]
    dsimp only [eSpecAS, jS_aff, projectiveLineAffineStructureMorphism, asCoverHom, gmToSpec]
    rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]; congr 1
    apply CommRingCat.hom_ext; apply RingHom.ext; intro c
    exact heC c
  have hP_noeth : IsNoetherian (projectiveLine K) :=
    have : IsLocallyNoetherian (projectiveLine K) :=
      LocallyOfFiniteType.isLocallyNoetherian (projectiveLine K ↘ Spec (.of K))
    have : CompactSpace (projectiveLine K) :=
      QuasiCompact.compactSpace_of_compactSpace (projectiveLine K ↘ Spec (.of K))
    ⟨⟩
  have hdense : Dense ((jAS.opensRange : (projectiveLine K).Opens) : Set (projectiveLine K)) :=
    jAS.opensRange.isOpen.dense ⟨_, Classical.arbitrary _, rfl⟩
  have hfin' : (((jAS.opensRange : (projectiveLine K).Opens) : Set (projectiveLine K))ᶜ).Finite := by
    simpa [Scheme.Hom.coe_opensRange] using hfin
  have hstalk : ∀ z : projectiveLine K, z ∉ ((jAS.opensRange : (projectiveLine K).Opens) : Set (projectiveLine K)) →
      ∃ _ : IsDomain ((projectiveLine K).presheaf.stalk z), ValuationRing ((projectiveLine K).presheaf.stalk z) := by
    intro z hz
    have := IsCurve.isDiscreteValuationRing_stalk_of_isClosed K (projectiveLine K ↘ Spec (.of K))
      (hcl z (by simpa [Scheme.Hom.coe_opensRange] using hz))
    exact ⟨inferInstance, inferInstance⟩
  obtain ⟨fb, hfbq, hfb'⟩ := exists_extension_of_finite_compl_valuationRing_stalk
    (projectiveLine K ↘ Spec (.of K)) (projectiveLine K ↘ Spec (.of K)) jAS.opensRange
    hdense hfin' hstalk (jAS.isoOpensRange.inv ≫ asCoverHom (gmAsElem K γ) ≫ gmToProjectiveLine K) (by
      rw [Category.assoc, Category.assoc, gmToProjectiveLine_comp_structureMorphism, ← hjAS_q,
        ← Category.assoc, Scheme.Hom.isoOpensRange_inv_comp])
  have hjfb : jAS ≫ fb = asCoverHom (gmAsElem K γ) ≫ gmToProjectiveLine K := by
    calc jAS ≫ fb = jAS.isoOpensRange.hom ≫ (jAS.opensRange.ι ≫ fb) := by
          rw [← Category.assoc, Scheme.Hom.isoOpensRange_hom_ι]
      _ = asCoverHom (gmAsElem K γ) ≫ gmToProjectiveLine K := by rw [hfb', Iso.hom_inv_id_assoc]
  have hpre := preimage_opensRange_eq_of_comp_eq K (projectiveLine K ↘ Spec (.of K))
    (gmToProjectiveLine K) (asCoverHom (gmAsElem K γ)) (projectiveLine K ↘ Spec (.of K)) jAS fb hjfb hfbq
  have hpb : IsPullback jAS (asCoverHom (gmAsElem K γ)) fb (gmToProjectiveLine K) :=
    (IsOpenImmersion.isPullback (asCoverHom (gmAsElem K γ)) jAS (gmToProjectiveLine K) fb hjfb hpre).flip
  have hfb_prop : IsProper fb := by
    have : IsProper (fb ≫ (projectiveLine K ↘ Spec (.of K))) := by rw [hfbq]; infer_instance
    exact IsProper.of_comp fb (projectiveLine K ↘ Spec (.of K))
  have hfb_lqf : LocallyQuasiFinite fb := by
    refine (locallyQuasiFinite_iff_finite_preimage_singleton).2 fun x => ?_
    by_cases hx : x ∈ Set.range (gmToProjectiveLine K).base
    · obtain ⟨u, rfl⟩ := hx
      refine (((asCoverHom (gmAsElem K γ)).finite_preimage_singleton u).image jAS.base).subset ?_
      intro z hz
      have hz' : z ∈ (fb ⁻¹ᵁ (gmToProjectiveLine K).opensRange : Set (projectiveLine K)) := by
        change fb.base z ∈ Set.range (gmToProjectiveLine K).base
        rw [Set.mem_preimage.1 hz]; exact ⟨u, rfl⟩
      rw [hpre] at hz'
      obtain ⟨v, rfl⟩ := hz'
      refine ⟨v, ?_, rfl⟩
      apply (gmToProjectiveLine K).isOpenEmbedding.injective
      rw [← Scheme.Hom.comp_apply, ← hjfb, Scheme.Hom.comp_apply]
      exact Set.mem_preimage.1 hz
    · refine hfin.subset ?_
      rintro z hz ⟨v, rfl⟩
      apply hx
      rw [← Set.mem_preimage.1 hz, ← Scheme.Hom.comp_apply, hjfb, Scheme.Hom.comp_apply]
      exact ⟨_, rfl⟩
  have hfb_fin : IsFinite fb := IsFinite.of_isProper_of_locallyQuasiFinite fb
  refine ⟨hR_int, jAS, hjAS, fb, hjfb, hfbq, hfb_fin, hpb, hfin, hcl, ?_, ?_⟩
  · have hinf_not : projectiveLineInfinity K ∉ Set.range jAS.base := by
      rw [hRange_jAS]; rintro ⟨w, hw⟩
      exact (mem_range_projectiveLineXChart_iff_ne_infinity K _).mp ⟨jS_aff.base w, hw⟩ rfl
    have hfb_inf_not : fb.base (projectiveLineInfinity K) ∉ Set.range (gmToProjectiveLine K).base := by
      intro hmem
      have h1 : projectiveLineInfinity K ∈ (fb ⁻¹ᵁ (gmToProjectiveLine K).opensRange : Set (projectiveLine K)) := hmem
      rw [hpre] at h1
      exact hinf_not h1
    have hcases : fb.base (projectiveLineInfinity K) = projectiveLineZero K ∨
        fb.base (projectiveLineInfinity K) = projectiveLineInfinity K := by
      by_contra hneither
      push Not at hneither
      exact hfb_inf_not ((mem_range_gmToProjectiveLine_iff K _).mpr hneither)
    rcases hcases with h0 | hfix
    · exact h0
    · exfalso
      let P := projectiveLine K
      let A1 := Spec (.of (Polynomial K))
      let o0 : A1 := AlgebraicGeometry.affineLineOrigin K
      have : IsIntegral P := hP_int
      have : IsIntegral A1 := isIntegral_of_isOpenImmersion (projectiveLineXChart K)
      have : IsDominant (projectiveLineXChart K) :=
        ⟨(projectiveLineXChart K).isOpenEmbedding.isOpen_range.dense ⟨_, o0, rfl⟩⟩
      have : IsIso (Scheme.Hom.functionFieldMap (projectiveLineXChart K)) :=
        isIso_functionFieldMap_of_isOpenImmersion (projectiveLineXChart K)
      have : IsDominant jS := ⟨jS.isOpenEmbedding.isOpen_range.dense ⟨_, eSpecAS.hom.base (Classical.arbitrary _), rfl⟩⟩
      have : IsDominant jS_aff := ⟨jS_aff.isOpenEmbedding.isOpen_range.dense ⟨_, eSpecAS.hom.base (Classical.arbitrary _), rfl⟩⟩
      have : IsIso (Scheme.Hom.functionFieldMap jS) := isIso_functionFieldMap_of_isOpenImmersion jS
      have : IsDominant jAS := ⟨jAS.isOpenEmbedding.isOpen_range.dense ⟨_, Classical.arbitrary _, rfl⟩⟩
      have : IsIso (Scheme.Hom.functionFieldMap jAS) := isIso_functionFieldMap_of_isOpenImmersion jAS
      have : IsDominant (gmToProjectiveLine K) :=
        ⟨(gmToProjectiveLine K).isOpenEmbedding.isOpen_range.dense ⟨_, (asCoverHom (gmAsElem K γ)).base (Classical.arbitrary _), rfl⟩⟩
      have hsurj_as : Function.Surjective (asCoverHom (gmAsElem K γ)).base :=
        (asGaloisCovering (gmAsElem K γ)).surjective
      have : IsDominant (asCoverHom (gmAsElem K γ)) :=
        ⟨by change Dense (Set.range (asCoverHom (gmAsElem K γ)).base); rw [hsurj_as.range_eq]; exact dense_univ⟩
      have : IsDominant fb := by
        have hdense_comp : Dense (Set.range (jAS ≫ fb).base) := by
          rw [hjfb, Scheme.Hom.comp_base, TopCat.coe_comp, hsurj_as.range_comp]
          exact (gmToProjectiveLine K).isOpenEmbedding.isOpen_range.dense
            ⟨_, (asCoverHom (gmAsElem K γ)).base (Classical.arbitrary _), rfl⟩
        exact ⟨hdense_comp.mono (by rw [Scheme.Hom.comp_base, TopCat.coe_comp]; exact Set.range_comp_subset_range _ _)⟩
      obtain ⟨π, hπ_irr, hπ_inv⟩ := projectiveLine_infinity_uniformizer_eq_inv K
      let toF_X : CommRingCat.of (Polynomial K) ⟶ P.functionField :=
        (Scheme.ΓSpecIso (.of (Polynomial K))).inv ≫ A1.germToFunctionField ⊤ ≫
          inv (Scheme.Hom.functionFieldMap (projectiveLineXChart K))
      let ι_inf : P.presheaf.stalk (projectiveLineInfinity K) ⟶ P.functionField :=
        P.presheaf.stalkSpecializes ((genericPoint_spec P).specializes trivial)
      let xF : P.functionField := toF_X.hom Polynomial.X
      let cF : P.functionField := toF_X.hom (Polynomial.C γ)
      have hff_jS_toF : toF_X ≫ Scheme.Hom.functionFieldMap jS =
          CommRingCat.ofHom (algebraMap (Polynomial K) S_AS) ≫
            (Scheme.ΓSpecIso (.of S_AS)).inv ≫ (Spec (.of S_AS)).germToFunctionField ⊤ := by
        dsimp only [toF_X, jS]
        rw [functionFieldMap_comp_eq jS_aff (projectiveLineXChart K), Category.assoc, Category.assoc,
          IsIso.inv_hom_id_assoc]
        rw [← appTop_germToFunctionField jS_aff, ← Category.assoc,
          ← Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap (Polynomial K) S_AS)),
          Category.assoc]
      have hff_fb_xF : (Scheme.Hom.functionFieldMap fb).hom xF * (xF * (xF - 1)) = cF := by
        have hinj : Function.Injective (Scheme.Hom.functionFieldMap jAS).hom :=
          (asIso (Scheme.Hom.functionFieldMap jAS)).commRingCatIsoToRingEquiv.injective
        apply hinj
        have hcomp_jS : Scheme.Hom.functionFieldMap jAS =
            Scheme.Hom.functionFieldMap jS ≫ Scheme.Hom.functionFieldMap eSpecAS.hom :=
          functionFieldMap_comp_eq eSpecAS.hom jS
        have hL1 : (Scheme.Hom.functionFieldMap jAS).hom ((Scheme.Hom.functionFieldMap fb).hom xF) =
            ((Scheme.ΓSpecIso (.of R_AS)).inv ≫ (Spec (.of R_AS)).germToFunctionField ⊤).hom
              (algebraMap (GmRing K) R_AS (algebraMap (Polynomial K) (GmRing K) Polynomial.X)) := by
          have h1 : toF_X ≫ Scheme.Hom.functionFieldMap fb ≫ Scheme.Hom.functionFieldMap jAS =
              CommRingCat.ofHom ((algebraMap (GmRing K) R_AS).comp (algebraMap (Polynomial K) (GmRing K))) ≫
                (Scheme.ΓSpecIso (.of R_AS)).inv ≫ (Spec (.of R_AS)).germToFunctionField ⊤ := by
            have : IsIntegral (GmScheme K) := isIntegral_of_isOpenImmersion (gmToProjectiveLine K)
            have : IsDominant (gmToAffineLine K) :=
              ⟨(gmToAffineLine K).isOpenEmbedding.isOpen_range.dense
                ⟨_, (asCoverHom (gmAsElem K γ)).base (Classical.arbitrary _), rfl⟩⟩
            have : IsDominant (asCoverHom (gmAsElem K γ) ≫ gmToAffineLine K) := inferInstance
            have hjfb' : jAS ≫ fb = (asCoverHom (gmAsElem K γ) ≫ gmToAffineLine K) ≫ projectiveLineXChart K := by
              rw [hjfb]; rfl
            rw [← functionFieldMap_comp_eq jAS fb, functionFieldMap_congr hjfb',
              functionFieldMap_comp_eq (asCoverHom (gmAsElem K γ) ≫ gmToAffineLine K) (projectiveLineXChart K)]
            dsimp only [toF_X]
            rw [Category.assoc, Category.assoc, IsIso.inv_hom_id_assoc,
              ← appTop_germToFunctionField (asCoverHom (gmAsElem K γ) ≫ gmToAffineLine K), ← Category.assoc]
            have hring : asCoverHom (gmAsElem K γ) ≫ gmToAffineLine K =
                Spec.map (CommRingCat.ofHom ((algebraMap (GmRing K) R_AS).comp
                  (algebraMap (Polynomial K) (GmRing K)))) := by
              dsimp only [asCoverHom, gmToAffineLine]; rw [← Spec.map_comp]; rfl
            rw [hring, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]
          exact congrArg (fun m => m.hom Polynomial.X) h1
        have hL2 : ∀ p : Polynomial K, (Scheme.Hom.functionFieldMap jAS).hom (toF_X.hom p) =
            ((Scheme.ΓSpecIso (.of R_AS)).inv ≫ (Spec (.of R_AS)).germToFunctionField ⊤).hom
              (eAS.symm (algebraMap (Polynomial K) S_AS p)) := fun p => by
          have h1 : toF_X ≫ Scheme.Hom.functionFieldMap jAS =
              CommRingCat.ofHom (eAS.symm.toRingHom.comp (algebraMap (Polynomial K) S_AS)) ≫
                (Scheme.ΓSpecIso (.of R_AS)).inv ≫ (Spec (.of R_AS)).germToFunctionField ⊤ := by
            rw [hcomp_jS, ← Category.assoc, hff_jS_toF, Category.assoc, Category.assoc,
              ← appTop_germToFunctionField eSpecAS.hom, ← Category.assoc]
            have hnat := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom eAS.symm.toRingHom)
            change (CommRingCat.ofHom (algebraMap (Polynomial K) S_AS) ≫
              ((Scheme.ΓSpecIso (.of S_AS)).inv ≫ eSpecAS.hom.appTop)) ≫ _ = _
            rw [← hnat, ← Category.assoc]; rfl
          exact congrArg (fun m => m.hom p) h1
        rw [map_mul, map_mul, map_sub, map_one, hL1, hL2 Polynomial.X, hL2 (Polynomial.C γ)]
        rw [← map_one ((Scheme.ΓSpecIso (.of R_AS)).inv ≫ (Spec (.of R_AS)).germToFunctionField ⊤).hom,
          ← map_sub, ← map_mul, ← map_mul]
        congr 1
        apply eAS.injective
        rw [map_mul, map_mul, map_sub, map_one, eAS.apply_symm_apply, eAS.apply_symm_apply]
        rw [← map_one (algebraMap (Polynomial K) S_AS), ← map_sub, ← map_mul]
        exact het.trans (IsScalarTower.algebraMap_apply K (Polynomial K) S_AS γ)
      let eStalkFix : P.presheaf.stalk (projectiveLineInfinity K) ≅
          P.presheaf.stalk (fb.base (projectiveLineInfinity K)) :=
        P.presheaf.stalkCongr (Inseparable.of_eq hfix.symm)
      let u : P.presheaf.stalk (projectiveLineInfinity K) := (eStalkFix.hom ≫ fb.stalkMap (projectiveLineInfinity K)).hom π
      have hι_u : ι_inf.hom u = (Scheme.Hom.functionFieldMap fb).hom (ι_inf.hom π) := by
        have hcomp : (eStalkFix.hom ≫ fb.stalkMap (projectiveLineInfinity K)) ≫ ι_inf =
            ι_inf ≫ Scheme.Hom.functionFieldMap fb := by
          dsimp only [ι_inf, eStalkFix, Scheme.Hom.functionFieldMap, P]
          rw [Category.assoc, ← fb.stalkSpecializes_stalkMap (genericPoint (projectiveLine K))
            (projectiveLineInfinity K) ((genericPoint_spec (projectiveLine K)).specializes trivial),
            ← Category.assoc, ← Category.assoc]
          congr 1
          change (projectiveLine K).presheaf.stalkSpecializes (Inseparable.of_eq hfix.symm).symm.specializes ≫
            (projectiveLine K).presheaf.stalkSpecializes _ = _
          rw [TopCat.Presheaf.stalkSpecializes_comp, TopCat.Presheaf.stalkSpecializes_comp]
        exact congrArg (fun m => m.hom π) hcomp
      have hι_inj : Function.Injective ι_inf.hom :=
        IsFractionRing.injective (P.presheaf.stalk (projectiveLineInfinity K)) P.functionField
      let c_st : P.presheaf.stalk (projectiveLineInfinity K) :=
        ((Scheme.ΓSpecIso (.of K)).inv ≫ (projectiveLine K ↘ Spec (.of K)).appTop ≫
          P.presheaf.germ ⊤ (projectiveLineInfinity K) (Set.mem_univ _)).hom γ
      have hι_c : ι_inf.hom c_st = cF := by
        have h1 : ((Scheme.ΓSpecIso (.of K)).inv ≫ (projectiveLine K ↘ Spec (.of K)).appTop ≫
            P.presheaf.germ ⊤ (projectiveLineInfinity K) (Set.mem_univ _)) ≫ ι_inf =
            CommRingCat.ofHom Polynomial.C ≫ toF_X := by
          rw [Category.assoc, Category.assoc]
          have hgerm : P.presheaf.germ ⊤ (projectiveLineInfinity K) (Set.mem_univ _) ≫ ι_inf =
              P.germToFunctionField ⊤ :=
            TopCat.Presheaf.germ_stalkSpecializes P.presheaf (Set.mem_univ _) _
          rw [hgerm]
          dsimp only [toF_X]
          rw [← Category.assoc (CommRingCat.ofHom Polynomial.C),
            ← Category.assoc _ (A1.germToFunctionField ⊤), IsIso.eq_comp_inv]
          rw [Category.assoc, Category.assoc, ← appTop_germToFunctionField (projectiveLineXChart K)]
          rw [← Category.assoc ((projectiveLine K ↘ Spec (.of K)).appTop), ← Scheme.Hom.comp_appTop,
            projectiveLineXChart_comp_structureMorphism]
          dsimp only [projectiveLineAffineStructureMorphism]
          rw [← Category.assoc,
            ← Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap K (Polynomial K)))]
        exact congrArg (fun m => m.hom γ) h1
      have htoF_inj : Function.Injective toF_X.hom := by
        have hinj1 : Function.Injective (Scheme.ΓSpecIso (.of (Polynomial K))).inv.hom :=
          (Scheme.ΓSpecIso (.of (Polynomial K))).symm.commRingCatIsoToRingEquiv.injective
        have hinj2 : Function.Injective (A1.germToFunctionField ⊤).hom :=
          A1.germToFunctionField_injective ⊤
        exact (asIso (Scheme.Hom.functionFieldMap (projectiveLineXChart K))).symm.commRingCatIsoToRingEquiv.injective.comp
          (hinj2.comp hinj1)
      have hxF_ne : xF ≠ 0 := fun h0 => Polynomial.X_ne_zero (htoF_inj (h0.trans (map_zero _).symm))
      have hcF_ne : cF ≠ 0 := fun h0 => hγ ((Polynomial.C_eq_zero).mp (htoF_inj (h0.trans (map_zero _).symm)))
      have hfbx_ne : (Scheme.Hom.functionFieldMap fb).hom xF ≠ 0 := fun h0 => by
        rw [h0, zero_mul] at hff_fb_xF; exact hcF_ne hff_fb_xF.symm
      have hmul_stalk : c_st * u * π ^ 2 = 1 - π := by
        apply hι_inj
        rw [map_mul, map_mul, map_pow, map_sub, map_one, hι_c, hι_u, hπ_inv, map_inv₀]
        apply mul_right_cancel₀ (mul_ne_zero hfbx_ne (mul_ne_zero hxF_ne hxF_ne))
        have hLHS : cF * ((Scheme.Hom.functionFieldMap fb).hom xF)⁻¹ * xF⁻¹ ^ 2 *
            ((Scheme.Hom.functionFieldMap fb).hom xF * (xF * xF)) = cF := by
          calc _ = cF * (((Scheme.Hom.functionFieldMap fb).hom xF)⁻¹ * (Scheme.Hom.functionFieldMap fb).hom xF) *
                  ((xF⁻¹ * xF) * (xF⁻¹ * xF)) := by ring
            _ = cF := by rw [inv_mul_cancel₀ hfbx_ne, inv_mul_cancel₀ hxF_ne]; ring
        have hRHS : (1 - xF⁻¹) * ((Scheme.Hom.functionFieldMap fb).hom xF * (xF * xF)) =
            (Scheme.Hom.functionFieldMap fb).hom xF * (xF * (xF - 1)) := by
          have h1 : (1 - xF⁻¹) * xF = xF - 1 := by rw [sub_mul, one_mul, inv_mul_cancel₀ hxF_ne]
          calc _ = (Scheme.Hom.functionFieldMap fb).hom xF * (xF * ((1 - xF⁻¹) * xF)) := by ring
            _ = (Scheme.Hom.functionFieldMap fb).hom xF * (xF * (xF - 1)) := by rw [h1]
        rw [hLHS, hRHS, hff_fb_xF]
      have hunit_π : IsUnit π := IsUnit.of_mul_eq_one (1 + c_st * u * π) (by linear_combination hmul_stalk)
      exact hπ_irr.not_isUnit hunit_π
  · dsimp only
    let C : CoverCompactification K (projectiveLine K ↘ Spec (.of K)) (gmToProjectiveLine K)
        (asCoverHom (gmAsElem K γ)) :=
      ⟨projectiveLine K, projectiveLine K ↘ Spec (.of K), jAS, hjAS, fb, hjfb, hfbq,
        inferInstance, inferInstance, inferInstance, hfb_fin, hpb, hfin, hcl⟩
    let G_AS := asGaloisCovering (gmAsElem K γ)
    let e1 : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
    let σ : Polynomial K →+* Polynomial K := (Polynomial.aeval (Polynomial.X + 1 : Polynomial K)).toRingHom
    let Ψ_hom := C.extend (gmToSpec K) (gmToProjectiveLine_comp_structureMorphism K)
      (G_AS.act e1) (G_AS.act_comp_hom e1)
    have hcomp_S : jS ≫ Ψ_hom = jS_aff ≫ Spec.map (CommRingCat.ofHom σ) ≫ projectiveLineXChart K := by
      let aAS : Spec (.of R_AS) ⟶ Spec (.of R_AS) := G_AS.act e1
      have h1 : eSpecAS.hom ≫ jS ≫ Ψ_hom = aAS ≫ eSpecAS.hom ≫ jS := by
        rw [← Category.assoc]
        exact C.j_comp_extend (gmToSpec K) (gmToProjectiveLine_comp_structureMorphism K)
          (G_AS.act e1) (G_AS.act_comp_hom e1)
      have h2 : jS ≫ Ψ_hom = eSpecAS.inv ≫ aAS ≫ eSpecAS.hom ≫ jS := by
        calc jS ≫ Ψ_hom = (eSpecAS.inv ≫ eSpecAS.hom) ≫ jS ≫ Ψ_hom := by
              rw [eSpecAS.inv_hom_id, Category.id_comp]
          _ = eSpecAS.inv ≫ (eSpecAS.hom ≫ jS ≫ Ψ_hom) := Category.assoc _ _ _
          _ = eSpecAS.inv ≫ aAS ≫ eSpecAS.hom ≫ jS := congrArg (eSpecAS.inv ≫ ·) h1
      rw [h2]
      have haff : eSpecAS.inv ≫ aAS ≫ eSpecAS.hom ≫ jS_aff =
          jS_aff ≫ Spec.map (CommRingCat.ofHom σ) := by
        let tRing : R_AS →+* R_AS :=
          (Stacks.ArtinSchreier.translate (ZMod 2) (gmAsElem K γ) (1 : ZMod 2)).toRingHom
        have htr : aAS = Spec.map (CommRingCat.ofHom tRing) := rfl
        have he1 : eSpecAS.inv = Spec.map (CommRingCat.ofHom eAS.toRingHom) := rfl
        have he2 : eSpecAS.hom = Spec.map (CommRingCat.ofHom eAS.symm.toRingHom) := rfl
        have hj1 : jS_aff = Spec.map (CommRingCat.ofHom (algebraMap (Polynomial K) S_AS)) := rfl
        rw [htr, he1, he2, hj1, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
        congr 1
        apply CommRingCat.hom_ext
        apply Polynomial.ringHom_ext
        · intro c
          change eAS (Stacks.ArtinSchreier.translate (ZMod 2) (gmAsElem K γ) 1
            (eAS.symm (algebraMap K S_AS c))) = algebraMap (Polynomial K) S_AS (σ (Polynomial.C c))
          rw [heC c, AlgHom.commutes]
          have h1' : eAS (algebraMap (GmRing K) R_AS (algebraMap K (GmRing K) c)) = algebraMap K S_AS c := by
            rw [← heC c, eAS.apply_symm_apply]
          rw [h1', show σ (Polynomial.C c) = Polynomial.C c from Polynomial.aeval_C _ c]
          exact IsScalarTower.algebraMap_apply K (Polynomial K) S_AS c
        · change eAS (Stacks.ArtinSchreier.translate (ZMod 2) (gmAsElem K γ) 1
            (eAS.symm (algebraMap (Polynomial K) S_AS Polynomial.X))) =
            algebraMap (Polynomial K) S_AS (σ Polynomial.X)
          rw [heX, Stacks.ArtinSchreier.translate_root]
          have h1' : (algebraMap (ZMod 2) R_AS) (1 : ZMod 2) = 1 := map_one _
          rw [h1', map_add, map_one, ← heX, eAS.apply_symm_apply,
            show σ Polynomial.X = Polynomial.X + 1 from Polynomial.aeval_X _, map_add, map_one]
      calc eSpecAS.inv ≫ aAS ≫ eSpecAS.hom ≫ (jS_aff ≫ projectiveLineXChart K)
          = eSpecAS.inv ≫ aAS ≫ (eSpecAS.hom ≫ jS_aff) ≫ projectiveLineXChart K := by
            rw [Category.assoc eSpecAS.hom jS_aff (projectiveLineXChart K)]
        _ = eSpecAS.inv ≫ (aAS ≫ eSpecAS.hom ≫ jS_aff) ≫ projectiveLineXChart K := by
            rw [Category.assoc aAS (eSpecAS.hom ≫ jS_aff) (projectiveLineXChart K)]
        _ = (eSpecAS.inv ≫ aAS ≫ eSpecAS.hom ≫ jS_aff) ≫ projectiveLineXChart K := by
            rw [Category.assoc eSpecAS.inv (aAS ≫ eSpecAS.hom ≫ jS_aff) (projectiveLineXChart K)]
        _ = (jS_aff ≫ Spec.map (CommRingCat.ofHom σ)) ≫ projectiveLineXChart K := by rw [haff]
        _ = jS_aff ≫ Spec.map (CommRingCat.ofHom σ) ≫ projectiveLineXChart K := Category.assoc _ _ _
    have : IsIntegral (Spec (.of (Polynomial K))) := isIntegral_of_isOpenImmersion (projectiveLineXChart K)
    have : IsDominant jS_aff :=
      ⟨jS_aff.isOpenEmbedding.isOpen_range.dense ⟨_, eSpecAS.hom.base (Classical.arbitrary _), rfl⟩⟩
    have hΨ_q : Ψ_hom ≫ (projectiveLine K ↘ Spec (.of K)) = projectiveLine K ↘ Spec (.of K) :=
      C.extend_comp_q (gmToSpec K) (gmToProjectiveLine_comp_structureMorphism K)
        (G_AS.act e1) (G_AS.act_comp_hom e1)
    have hq_eq : (projectiveLineXChart K ≫ Ψ_hom) ≫ (projectiveLine K ↘ Spec (.of K)) =
        (Spec.map (CommRingCat.ofHom σ) ≫ projectiveLineXChart K) ≫ (projectiveLine K ↘ Spec (.of K)) := by
      rw [Category.assoc, hΨ_q, projectiveLineXChart_comp_structureMorphism,
        Category.assoc, projectiveLineXChart_comp_structureMorphism]
      dsimp only [projectiveLineAffineStructureMorphism]
      rw [← Spec.map_comp]; congr 1
      apply CommRingCat.hom_ext; apply RingHom.ext; intro c; simp [σ]
    exact ext_of_isDominant_of_isSeparated (projectiveLine K ↘ Spec (.of K)) hq_eq jS_aff (by
      rw [← Category.assoc]; exact hcomp_S)

end GmAsCover

/-! ### §2C. Descent Sheaf Tensor Products & `gmAsSheaf` Properties -/

section GmAsDescent

private lemma restrictGraph_extendFromGraph_eq
    {X : Scheme.{0}} {H : Type} [Group H] (G : EtaleGaloisCovering X H)
    {N : Type 1} [AddCommGroup N] [Module (ZMod 3) N]
    (ρ : Representation (ZMod 3) H N) (T : Over G.cover)
    (c : LocallyConstant T.left.left N) :
    G.restrictGraph.{0, 0, 0, 1} (ZMod 3) N ρ T
      (G.extendFromGraph.{0, 0, 0, 1} (ZMod 3) N ρ T c) = c := by
  refine LocallyConstant.ext fun y => ?_
  change ρ (G.sheetIndex T ((G.graph T).base y))
    (c ((pullback.fst T.left.hom G.cover.hom).base ((G.graph T).base y))) = c y
  rw [G.sheetIndex_eq (G.graph_mem_sheet_one T y), map_one, ← Scheme.Hom.comp_apply, G.graph_fst]
  rfl

private lemma isIso_of_trivialization_of_isIso_app_cover
    {X : Scheme.{0}} {H : Type} [Group H] (G : EtaleGaloisCovering X H)
    {M M' : ModuleCat.{1} (ZMod 3)} {F F' : EtaleModules.{0, 0} (ZMod 3) X}
    (e : (constantSheaf ((Scheme.smallEtaleTopology X).over G.cover) (ModuleCat.{1} (ZMod 3))).obj M ≅
      ((Scheme.smallEtaleTopology X).overPullback _ G.cover).obj F)
    (e' : (constantSheaf ((Scheme.smallEtaleTopology X).over G.cover) (ModuleCat.{1} (ZMod 3))).obj M' ≅
      ((Scheme.smallEtaleTopology X).overPullback _ G.cover).obj F')
    (φ : F ⟶ F') (hφ : IsIso (φ.hom.app (op G.cover))) : IsIso φ := by
  have hinv_eq : ∀ h : H, F'.obj.map (G.actHom h).op ≫ inv (φ.hom.app (op G.cover)) =
      inv (φ.hom.app (op G.cover)) ≫ F.obj.map (G.actHom h).op := by
    intro h
    rw [IsIso.comp_inv_eq, Category.assoc, φ.hom.naturality (G.actHom h).op,
      IsIso.inv_hom_id_assoc]
  obtain ⟨ψ, hψ⟩ := G.exists_hom_app_cover_eq e' (inv (φ.hom.app (op G.cover))) hinv_eq
  refine ⟨⟨ψ, ?_, ?_⟩⟩
  · apply G.hom_ext e
    change φ.hom.app (op G.cover) ≫ ψ.hom.app (op G.cover) = 𝟙 _
    rw [hψ, IsIso.hom_inv_id]
  · apply G.hom_ext e'
    change ψ.hom.app (op G.cover) ≫ φ.hom.app (op G.cover) = 𝟙 _
    rw [hψ, IsIso.inv_hom_id]

private def appCoverEquivOfTrivialization
    {X : Scheme.{0}} {H : Type} [Group H] (G : EtaleGaloisCovering X H)
    {M : ModuleCat.{1} (ZMod 3)} {F : EtaleModules.{0, 0} (ZMod 3) X}
    (e : (constantSheaf ((Scheme.smallEtaleTopology X).over G.cover) (ModuleCat.{1} (ZMod 3))).obj M ≅
      ((Scheme.smallEtaleTopology X).overPullback _ G.cover).obj F) :
    M ≃ₗ[ZMod 3] F.obj.obj (op G.cover) :=
  (LinearEquiv.ofBijective
    ((constantSheafAdj (X.smallEtaleTopology.over G.cover) (ModuleCat.{1} (ZMod 3))
      Over.mkIdTerminal).unit.app M).hom
    (G.bijective_unit_constantSheafAdj M)).trans
    (((sheafToPresheaf _ _).mapIso e).app (op (Over.mk (𝟙 G.cover)))).toLinearEquiv

/-- Tensor product of Galois descent sheaves corresponds to tensor product of representations. -/
def descentSheafTensorIso
    {X : Scheme.{0}} {H : Type} [Group H] (G : EtaleGaloisCovering X H)
    {N₁ N₂ : Type 1} [AddCommGroup N₁] [Module (ZMod 3) N₁] [Module.Finite (ZMod 3) N₁]
    [AddCommGroup N₂] [Module (ZMod 3) N₂] [Module.Finite (ZMod 3) N₂]
    (ρ₁ : Representation (ZMod 3) H N₁) (ρ₂ : Representation (ZMod 3) H N₂) :
    descentSheafMod3 G N₁ ρ₁ ⊗ descentSheafMod3 G N₂ ρ₂ ≅
      descentSheafMod3 G (N₁ ⊗[ZMod 3] N₂) (ρ₁.tprod ρ₂) := by
  let D₁ := descentSheafMod3 G N₁ ρ₁
  let D₂ := descentSheafMod3 G N₂ ρ₂
  let D₁₂ := descentSheafMod3 G (N₁ ⊗[ZMod 3] N₂) (ρ₁.tprod ρ₂)
  let μ_app (W : X.Etaleᵒᵖ) :
      ModuleCat.of (ZMod 3) ((D₁.obj.obj W : Type 1) ⊗[ZMod 3] (D₂.obj.obj W : Type 1)) ⟶
        D₁₂.obj.obj W :=
    ModuleCat.ofHom (TensorProduct.lift
      { toFun := fun s₁ =>
          { toFun := fun s₂ =>
              ⟨{ toFun := fun z => s₁.1 z ⊗ₜ[ZMod 3] s₂.1 z
                 isLocallyConstant := by
                   rw [IsLocallyConstant.iff_isOpen_fiber]
                   intro v
                   have hopen : ∀ z ∈ (fun z => s₁.1 z ⊗ₜ[ZMod 3] s₂.1 z) ⁻¹' {v},
                       ∃ U, IsOpen U ∧ z ∈ U ∧ U ⊆ (fun z => s₁.1 z ⊗ₜ[ZMod 3] s₂.1 z) ⁻¹' {v} := by
                     intro z hz
                     refine ⟨(s₁.1 ⁻¹' {s₁.1 z}) ∩ (s₂.1 ⁻¹' {s₂.1 z}),
                       ((IsLocallyConstant.iff_isOpen_fiber.mp s₁.1.isLocallyConstant) _).inter
                         ((IsLocallyConstant.iff_isOpen_fiber.mp s₂.1.isLocallyConstant) _),
                       ⟨rfl, rfl⟩, ?_⟩
                     rintro w ⟨hw₁, hw₂⟩
                     simp only [Set.mem_preimage, Set.mem_singleton_iff] at hw₁ hw₂ hz ⊢
                     rw [hw₁, hw₂]; exact hz
                   exact isOpen_iff_mem_nhds.mpr fun z hz => by
                     obtain ⟨U, hU, hzU, hUsub⟩ := hopen z hz
                     exact Filter.mem_of_superset (hU.mem_nhds hzU) hUsub },
               fun h z => by
                 change s₁.1 ((G.pullbackAct W.unop h).base z) ⊗ₜ[ZMod 3]
                   s₂.1 ((G.pullbackAct W.unop h).base z) =
                   TensorProduct.map (ρ₁ h) (ρ₂ h) (s₁.1 z ⊗ₜ[ZMod 3] s₂.1 z)
                 rw [TensorProduct.map_tmul, s₁.2 h z, s₂.2 h z]⟩
            map_add' := fun a b => Subtype.ext (LocallyConstant.ext fun z => TensorProduct.tmul_add _ _ _)
            map_smul' := fun r a => Subtype.ext (LocallyConstant.ext fun z => TensorProduct.tmul_smul r _ _) }
        map_add' := fun a b => LinearMap.ext fun s₂ =>
          Subtype.ext (LocallyConstant.ext fun z => TensorProduct.add_tmul _ _ _)
        map_smul' := fun r a => LinearMap.ext fun s₂ =>
          Subtype.ext (LocallyConstant.ext fun z => TensorProduct.smul_tmul' r _ _) })
  let μ_pre : D₁.obj ⊗ D₂.obj ⟶ D₁₂.obj :=
    { app := μ_app
      naturality := fun W W' g => by
        apply ModuleCat.hom_ext
        refine TensorProduct.ext' fun s₁ s₂ => ?_
        apply Subtype.ext; refine LocallyConstant.ext fun z => ?_
        rfl }
  let J := X.smallEtaleTopology
  let eC₁ : (presheafToSheaf J (ModuleCat.{1} (ZMod 3))).obj D₁.obj ≅ D₁ :=
    asIso ((sheafificationAdjunction J (ModuleCat.{1} (ZMod 3))).counit.app D₁)
  let eC₂ : (presheafToSheaf J (ModuleCat.{1} (ZMod 3))).obj D₂.obj ≅ D₂ :=
    asIso ((sheafificationAdjunction J (ModuleCat.{1} (ZMod 3))).counit.app D₂)
  let ePre : (presheafToSheaf J (ModuleCat.{1} (ZMod 3))).obj (D₁.obj ⊗ D₂.obj) ≅ D₁ ⊗ D₂ :=
    (Functor.Monoidal.μIso (presheafToSheaf J (ModuleCat.{1} (ZMod 3))) D₁.obj D₂.obj).symm ≪≫
      MonoidalCategory.tensorIso eC₁ eC₂
  let φ₀ : (presheafToSheaf J (ModuleCat.{1} (ZMod 3))).obj (D₁.obj ⊗ D₂.obj) ⟶ D₁₂ :=
    ((sheafificationAdjunction J (ModuleCat.{1} (ZMod 3))).homEquiv (D₁.obj ⊗ D₂.obj) D₁₂).symm μ_pre
  let φ : D₁ ⊗ D₂ ⟶ D₁₂ := ePre.inv ≫ φ₀
  have hφ₀_comp : toSheafify J (D₁.obj ⊗ D₂.obj) ≫ φ₀.hom = μ_pre := by
    have h := ((sheafificationAdjunction J (ModuleCat.{1} (ZMod 3))).homEquiv
      (D₁.obj ⊗ D₂.obj) D₁₂).apply_symm_apply μ_pre
    rw [Adjunction.homEquiv_unit] at h
    exact h
  have hφ_comp : toSheafify J (D₁.obj ⊗ D₂.obj) ≫ ePre.hom.hom ≫ φ.hom = μ_pre := by
    have h1 : ePre.hom.hom ≫ φ.hom = φ₀.hom := by
      change (ePre.hom ≫ ePre.inv ≫ φ₀).hom = φ₀.hom
      rw [Iso.hom_inv_id_assoc]
    rw [h1]
    exact hφ₀_comp
  let i₁ := etaleModuleInverseImageIsoConstantOfOverPullback G.cover (ZMod 3) D₁ (ModuleCat.of (ZMod 3) N₁)
    (G.trivialization.{0, 0, 0, 1} (ZMod 3) N₁ ρ₁)
  let i₂ := etaleModuleInverseImageIsoConstantOfOverPullback G.cover (ZMod 3) D₂ (ModuleCat.of (ZMod 3) N₂)
    (G.trivialization.{0, 0, 0, 1} (ZMod 3) N₂ ρ₂)
  let eTenInv : (etaleModuleInverseImage.{0, 0} (ZMod 3) G.cover.hom).obj (D₁ ⊗ D₂) ≅
      (constantSheaf G.cover.left.smallEtaleTopology (ModuleCat.{1} (ZMod 3))).obj
        (ModuleCat.of (ZMod 3) (N₁ ⊗[ZMod 3] N₂)) :=
    (Functor.Monoidal.μIso (etaleModuleInverseImage.{0, 0} (ZMod 3) G.cover.hom) D₁ D₂).symm ≪≫
      MonoidalCategory.tensorIso i₁ i₂ ≪≫
      etaleModuleConstantTensorIso (ZMod 3) G.cover.left (ModuleCat.of (ZMod 3) N₁) (ModuleCat.of (ZMod 3) N₂)
  let eTen : (constantSheaf (J.over G.cover) (ModuleCat.{1} (ZMod 3))).obj
      (ModuleCat.of (ZMod 3) (N₁ ⊗[ZMod 3] N₂)) ≅
      (J.overPullback (ModuleCat.{1} (ZMod 3)) G.cover).obj (D₁ ⊗ D₂) :=
    overPullbackIsoConstantOfEtaleModuleInverseImage (ZMod 3) G.cover (D₁ ⊗ D₂)
      (ModuleCat.of (ZMod 3) (N₁ ⊗[ZMod 3] N₂)) eTenInv
  have hsurj : Function.Surjective (φ.hom.app (op G.cover)).hom := by
    have hμ_surj : Function.Surjective (μ_pre.app (op G.cover)).hom := by
      intro s
      let c_s : LocallyConstant G.cover.left (N₁ ⊗[ZMod 3] N₂) :=
        G.restrictGraph.{0, 0, 0, 1} (ZMod 3) (N₁ ⊗[ZMod 3] N₂) (ρ₁.tprod ρ₂) (Over.mk (𝟙 G.cover)) s
      have hconn : ConnectedSpace G.cover.left := @IrreducibleSpace.connectedSpace _ _ G.irreducibleSpace
      have hconst : ∀ y₁ y₂ : G.cover.left, c_s y₁ = c_s y₂ := fun y₁ y₂ =>
        c_s.isLocallyConstant.apply_eq_of_isPreconnected isPreconnected_univ (Set.mem_univ y₁) (Set.mem_univ y₂)
      have : Nonempty G.cover.left := G.irreducibleSpace.toNonempty
      let y₀ : G.cover.left := Classical.arbitrary G.cover.left
      have hcs_eq : c_s = LocallyConstant.const G.cover.left (c_s y₀) :=
        LocallyConstant.ext fun y => hconst y y₀
      suffices hall : ∀ v : N₁ ⊗[ZMod 3] N₂,
          ∃ t, (μ_pre.app (op G.cover)).hom t =
            G.extendFromGraph.{0, 0, 0, 1} (ZMod 3) (N₁ ⊗[ZMod 3] N₂) (ρ₁.tprod ρ₂) (Over.mk (𝟙 G.cover))
              (LocallyConstant.const G.cover.left v) by
        obtain ⟨t, ht⟩ := hall (c_s y₀)
        refine ⟨t, ht.trans ?_⟩
        rw [← hcs_eq]
        exact (G.bijective_restrictGraph.{0, 0, 0, 1} (ZMod 3) (N₁ ⊗[ZMod 3] N₂) (ρ₁.tprod ρ₂) (Over.mk (𝟙 G.cover))).1
          (restrictGraph_extendFromGraph_eq G (ρ₁.tprod ρ₂) (Over.mk (𝟙 G.cover)) c_s)
      intro v
      induction v using TensorProduct.inductionOn with
      | tmul v₁ v₂ =>
        let s₁ := G.extendFromGraph.{0, 0, 0, 1} (ZMod 3) N₁ ρ₁ (Over.mk (𝟙 G.cover)) (LocallyConstant.const G.cover.left v₁)
        let s₂ := G.extendFromGraph.{0, 0, 0, 1} (ZMod 3) N₂ ρ₂ (Over.mk (𝟙 G.cover)) (LocallyConstant.const G.cover.left v₂)
        refine ⟨s₁ ⊗ₜ[ZMod 3] s₂, ?_⟩
        apply Subtype.ext; refine LocallyConstant.ext fun z => ?_
        change (ρ₁ _ v₁) ⊗ₜ[ZMod 3] (ρ₂ _ v₂) = (ρ₁.tprod ρ₂) _ (v₁ ⊗ₜ[ZMod 3] v₂)
        rfl
      | add x y hx hy =>
        obtain ⟨tx, htx⟩ := hx
        obtain ⟨ty, hty⟩ := hy
        refine ⟨tx + ty, ?_⟩
        rw [map_add, htx, hty]
        apply Subtype.ext; refine LocallyConstant.ext fun z => ?_
        change (ρ₁.tprod ρ₂) _ x + (ρ₁.tprod ρ₂) _ y = (ρ₁.tprod ρ₂) _ (x + y)
        rw [map_add]
    intro s
    obtain ⟨t, ht⟩ := hμ_surj s
    refine ⟨((toSheafify J (D₁.obj ⊗ D₂.obj) ≫ ePre.hom.hom).app (op G.cover)).hom t, ?_⟩
    have hcomp := ConcreteCategory.congr_hom (congrArg (fun η => η.app (op G.cover)) hφ_comp) t
    exact hcomp.trans ht
  have he1 : (ModuleCat.of (ZMod 3) (N₁ ⊗[ZMod 3] N₂)) ≃ₗ[ZMod 3] (D₁ ⊗ D₂).obj.obj (op G.cover) :=
    appCoverEquivOfTrivialization G eTen
  have he2 : (ModuleCat.of (ZMod 3) (N₁ ⊗[ZMod 3] N₂)) ≃ₗ[ZMod 3] D₁₂.obj.obj (op G.cover) :=
    appCoverEquivOfTrivialization G (G.trivialization.{0, 0, 0, 1} (ZMod 3) (N₁ ⊗[ZMod 3] N₂) (ρ₁.tprod ρ₂))
  have : Module.Finite (ZMod 3) ((D₁ ⊗ D₂).obj.obj (op G.cover)) := Module.Finite.equiv he1
  have : Module.Finite (ZMod 3) (D₁₂.obj.obj (op G.cover)) := Module.Finite.equiv he2
  have hfin_eq : Module.finrank (ZMod 3) ((D₁ ⊗ D₂).obj.obj (op G.cover)) =
      Module.finrank (ZMod 3) (D₁₂.obj.obj (op G.cover)) :=
    he1.symm.finrank_eq.trans he2.finrank_eq
  have hbij : Function.Bijective (φ.hom.app (op G.cover)).hom :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mpr hsurj, hsurj⟩
  have hIsoApp : IsIso (φ.hom.app (op G.cover)) :=
    (LinearEquiv.ofBijective (φ.hom.app (op G.cover)).hom hbij).toModuleIso.isIso_hom
  have : IsIso φ := isIso_of_trivialization_of_isIso_app_cover G eTen
    (G.trivialization.{0, 0, 0, 1} (ZMod 3) (N₁ ⊗[ZMod 3] N₂) (ρ₁.tprod ρ₂)) φ hIsoApp
  exact asIso φ

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

/-- The nontrivial sign character `Multiplicative (ZMod 2) →* (ZMod 3)ˣ`. -/
def asSignChar : Multiplicative (ZMod 2) →* (ZMod 3)ˣ where
  toFun h := if Multiplicative.toAdd h = 0 then 1 else -1
  map_one' := by simp
  map_mul' h₁ h₂ := by
    have h1 := toAdd_mul h₁ h₂
    rcases zmod2_eq_zero_or_one (Multiplicative.toAdd h₁) with ha | ha <;>
    rcases zmod2_eq_zero_or_one (Multiplicative.toAdd h₂) with hb | hb <;>
    simp [h1, ha, hb]
    decide

/-- The 1-dimensional sign representation of `Multiplicative (ZMod 2)` over `ZMod 3`. -/
def asSignRep : Representation (ZMod 3) (Multiplicative (ZMod 2)) (ULift.{1} (ZMod 3)) where
  toFun h := (asSignChar h : ZMod 3) • LinearMap.id
  map_one' := by ext x; simp
  map_mul' h₁ h₂ := by
    refine LinearMap.ext fun x => ULift.ext ?_
    change ((asSignChar (h₁ * h₂) : ZMod 3) * x.down) = (asSignChar h₁ : ZMod 3) * ((asSignChar h₂ : ZMod 3) * x.down)
    rw [map_mul, Units.val_mul, mul_assoc]

/-- The 1-dimensional trivial representation over `ZMod 3`. -/
def trivMod3Rep (H : Type) [Group H] : Representation (ZMod 3) H (ULift.{1} (ZMod 3)) :=
  Representation.trivial (ZMod 3) H (ULift.{1} (ZMod 3))

/-- The constant sheaf `ZMod 3` on `X` is canonically isomorphic to the descent sheaf of the
trivial 1-dimensional representation along any Galois covering `G`. -/
def constSheafMod3IsoDescentTriv {X : Scheme.{0}} {H : Type} [Group H]
    (G : EtaleGaloisCovering X H) :
    constSheafModN 3 X ≅ descentSheafMod3 G (ULift.{1} (ZMod 3)) (trivMod3Rep H) := by
  let M : ModuleCat.{1} (ZMod 3) := ModuleCat.of (ZMod 3) (ULift.{1} (ZMod 3))
  let Dtriv := descentSheafMod3 G (ULift.{1} (ZMod 3)) (trivMod3Rep H)
  let eLC : constSheafModN 3 X ≅ smallEtaleLocallyConstantMapsModuleSheaf.{0, 0} (ZMod 3) X M :=
    smallEtaleConstantSheafIsoLocallyConstantMapsModule.{0, 0} (ZMod 3) X M
  let φ : smallEtaleLocallyConstantMapsModuleSheaf.{0, 0} (ZMod 3) X M ⟶ Dtriv :=
    ObjectProperty.homMk
      { app := fun W => ModuleCat.ofHom
          (X := (smallEtaleLocallyConstantMapsModuleSheaf.{0, 0} (ZMod 3) X M).obj.obj W)
          (Y := Dtriv.obj.obj W)
          { toFun := fun f =>
              let f' : LocallyConstant W.unop.left (ULift.{1} (ZMod 3)) := f
              ⟨f'.comap (pullback.fst W.unop.hom G.cover.hom).base.hom,
               fun h z => by
                 change f' ((pullback.fst W.unop.hom G.cover.hom).base ((G.pullbackAct W.unop h).base z)) = f' _
                 rw [← Scheme.Hom.comp_apply, G.pullbackAct_fst]⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        naturality := fun W W' g => by
          apply ModuleCat.hom_ext
          refine LinearMap.ext fun f => Subtype.ext (LocallyConstant.ext fun z => ?_)
          let f' : LocallyConstant W.unop.left (ULift.{1} (ZMod 3)) := f
          change f' ((g.unop.left).base ((pullback.fst W'.unop.hom G.cover.hom).base z)) =
            f' ((pullback.fst W.unop.hom G.cover.hom).base ((G.pullbackMap g.unop).base z))
          rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, G.pullbackMap_fst] }
  have hIso : IsIso φ := by
    let e1 : (constantSheaf (X.smallEtaleTopology.over G.cover) (ModuleCat.{1} (ZMod 3))).obj M ≅
        (X.smallEtaleTopology.overPullback _ G.cover).obj (smallEtaleLocallyConstantMapsModuleSheaf.{0, 0} (ZMod 3) X M) :=
      (Stacks.ConstantSheaf.overPullbackConstantSheafIso X.smallEtaleTopology _ G.cover).app M ≪≫
        (X.smallEtaleTopology.overPullback _ G.cover).mapIso eLC
    let e2 := G.trivialization.{0, 0, 0, 1} (ZMod 3) (ULift.{1} (ZMod 3)) (trivMod3Rep H)
    have hgf : G.graph (Over.mk (𝟙 G.cover)) ≫ pullback.fst G.cover.hom G.cover.hom = 𝟙 _ :=
      G.graph_fst (Over.mk (𝟙 G.cover))
    have hbij : Function.Bijective (φ.hom.app (op G.cover)).hom := by
      constructor
      · intro f₁ f₂ heq
        let f₁' : LocallyConstant G.cover.left (ULift.{1} (ZMod 3)) := f₁
        let f₂' : LocallyConstant G.cover.left (ULift.{1} (ZMod 3)) := f₂
        change f₁' = f₂'
        refine LocallyConstant.ext fun y => ?_
        have h1 : (φ.hom.app (op G.cover)).hom f₁ = (φ.hom.app (op G.cover)).hom f₂ := heq
        have h2 := congrArg (fun s => (G.restrictGraph.{0, 0, 0, 1} (ZMod 3) (ULift.{1} (ZMod 3)) (trivMod3Rep H)
            (Over.mk (𝟙 G.cover)) s) y) h1
        change f₁' ((G.graph (Over.mk (𝟙 G.cover)) ≫ pullback.fst G.cover.hom G.cover.hom).base y) =
          f₂' ((G.graph (Over.mk (𝟙 G.cover)) ≫ pullback.fst G.cover.hom G.cover.hom).base y) at h2
        rw [hgf] at h2
        exact h2
      · intro s
        let c_s := G.restrictGraph.{0, 0, 0, 1} (ZMod 3) (ULift.{1} (ZMod 3)) (trivMod3Rep H) (Over.mk (𝟙 G.cover)) s
        refine ⟨c_s, ?_⟩
        exact (G.bijective_restrictGraph.{0, 0, 0, 1} (ZMod 3) (ULift.{1} (ZMod 3)) (trivMod3Rep H) (Over.mk (𝟙 G.cover))).1
          (LocallyConstant.ext fun y => by
            change c_s ((G.graph (Over.mk (𝟙 G.cover)) ≫ pullback.fst G.cover.hom G.cover.hom).base y) = c_s y
            rw [hgf]; rfl)
    have hIsoApp : IsIso (φ.hom.app (op G.cover)) :=
      (LinearEquiv.ofBijective (φ.hom.app (op G.cover)).hom hbij).toModuleIso.isIso_hom
    exact isIso_of_trivialization_of_isIso_app_cover G e1 e2 φ hIsoApp
  exact eLC ≪≫ @asIso _ _ _ _ φ hIso

/-- The Artin–Schreier sheaf `asSheafModN 3 g` is isomorphic to the descent sheaf of the
nontrivial sign representation `asSignRep` along `asGaloisCovering g`. -/
lemma nonempty_asSheafModN_iso_descentSheaf
    {A : Type} [CommRing A] [Algebra (ZMod 2) A] (g : A)
    [IrreducibleSpace (Spec (.of (Stacks.ArtinSchreier.Ring (ZMod 2) g)))] :
    Nonempty (asSheafModN 3 g ≅
      descentSheafMod3 (asGaloisCovering g) (ULift.{1} (ZMod 3)) asSignRep) := by
  let H := Multiplicative (ZMod 2)
  let G := asGaloisCovering g
  let M_1 : Type 1 := ULift.{1} (ZMod 3)
  let R_H : Type 1 := ULift.{1} (MonoidAlgebra (ZMod 3) H)
  let e0 : H := 1
  let e1 : H := Multiplicative.ofAdd (1 : ZMod 2)
  have hH_cases : ∀ h : H, h = e0 ∨ h = e1 := fun h => by
    rcases zmod2_eq_zero_or_one (Multiplicative.toAdd h) with ha | ha
    · left; exact Multiplicative.toAdd.injective ha
    · right; exact Multiplicative.toAdd.injective ha
  have hne01 : e0 ≠ e1 := fun h => by
    have := congrArg Multiplicative.toAdd h; exact absurd this (by decide)
  let ι : M_1 →ₗ[ZMod 3] R_H :=
    { toFun := fun c => ULift.up (MonoidAlgebra.single e0 c.down + MonoidAlgebra.single e1 c.down)
      map_add' := fun a b => by
        apply ULift.ext
        change MonoidAlgebra.single e0 (a.down + b.down) + MonoidAlgebra.single e1 (a.down + b.down) =
          (MonoidAlgebra.single e0 a.down + MonoidAlgebra.single e1 a.down) +
          (MonoidAlgebra.single e0 b.down + MonoidAlgebra.single e1 b.down)
        simp only [MonoidAlgebra.single_add]; abel
      map_smul' := fun r a => by
        apply ULift.ext
        ext h
        change (MonoidAlgebra.single e0 (r * a.down) + MonoidAlgebra.single e1 (r * a.down)).coeff h =
          (r • (MonoidAlgebra.single e0 a.down + MonoidAlgebra.single e1 a.down)).coeff h
        simp only [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_smul, MonoidAlgebra.single,
          Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
        split_ifs <;> ring }
  let π : R_H →ₗ[ZMod 3] M_1 :=
    { toFun := fun x => ULift.up (x.down.coeff e0 - x.down.coeff e1)
      map_add' := fun a b => by
        apply ULift.ext
        change (a.down + b.down).coeff e0 - (a.down + b.down).coeff e1 =
          (a.down.coeff e0 - a.down.coeff e1) + (b.down.coeff e0 - b.down.coeff e1)
        simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply]; ring
      map_smul' := fun r a => by
        apply ULift.ext
        change (r • a.down).coeff e0 - (r • a.down).coeff e1 =
          r * (a.down.coeff e0 - a.down.coeff e1)
        simp only [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]; ring }
  have hι_eq : ∀ (h : H) (c : M_1), ι (trivMod3Rep H h c) = regMod3Rep H h (ι c) := fun h c => by
    apply ULift.ext
    rcases hH_cases h with rfl | rfl
    · change MonoidAlgebra.single e0 c.down + MonoidAlgebra.single e1 c.down =
        (MonoidAlgebra.single e0 c.down + MonoidAlgebra.single e1 c.down) * MonoidAlgebra.single (1 : H)⁻¹ 1
      rw [inv_one, ← MonoidAlgebra.one_def, mul_one]
    · have he1_inv : e1⁻¹ = e1 := Multiplicative.toAdd.injective (by decide)
      have he1_mul : e1 * e1 = e0 := Multiplicative.toAdd.injective (by decide)
      change MonoidAlgebra.single e0 c.down + MonoidAlgebra.single e1 c.down =
        (MonoidAlgebra.single e0 c.down + MonoidAlgebra.single e1 c.down) * MonoidAlgebra.single e1⁻¹ 1
      rw [he1_inv, add_mul, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
        one_mul, he1_mul, mul_one, add_comm]
  have hπ_eq : ∀ (h : H) (x : R_H), π (regMod3Rep H h x) = asSignRep h (π x) := fun h x => by
    apply ULift.ext
    rcases hH_cases h with rfl | rfl
    · change (x.down * MonoidAlgebra.single (1 : H)⁻¹ 1).coeff e0 - (x.down * MonoidAlgebra.single (1 : H)⁻¹ 1).coeff e1 =
        (asSignChar e0 : ZMod 3) * (x.down.coeff e0 - x.down.coeff e1)
      rw [inv_one, ← MonoidAlgebra.one_def, mul_one]
      simp [asSignChar, e0]
    · have he1_inv : e1⁻¹ = e1 := Multiplicative.toAdd.injective (by decide)
      have he1_mul : e1 * e1 = e0 := Multiplicative.toAdd.injective (by decide)
      change (x.down * MonoidAlgebra.single e1⁻¹ 1).coeff e0 - (x.down * MonoidAlgebra.single e1⁻¹ 1).coeff e1 =
        (asSignChar e1 : ZMod 3) * (x.down.coeff e0 - x.down.coeff e1)
      rw [he1_inv, MonoidAlgebra.coeff_mul_single_apply, MonoidAlgebra.coeff_mul_single_apply,
        he1_inv, mul_one, mul_one, one_mul, he1_mul]
      have hsign : (asSignChar e1 : ZMod 3) = -1 := by decide
      rw [hsign]; ring
  have hπ_surj : Function.Surjective π := fun c =>
    ⟨ULift.up (MonoidAlgebra.single e0 c.down), by
      apply ULift.ext
      change Finsupp.single e0 c.down e0 - Finsupp.single e0 c.down e1 = c.down
      rw [Finsupp.single_eq_same, Finsupp.single_apply, ite_eq_right_iff.mpr (fun h => absurd h hne01), sub_zero]⟩
  have hker_π : ∀ x : R_H, π x = 0 → ∃ c : M_1, ι c = x := fun x hx => by
    have heq : x.down.coeff e0 = x.down.coeff e1 := sub_eq_zero.mp (congrArg ULift.down hx)
    refine ⟨ULift.up (x.down.coeff e0), ?_⟩
    apply ULift.ext; ext h
    change (MonoidAlgebra.single e0 (x.down.coeff e0) + MonoidAlgebra.single e1 (x.down.coeff e0)).coeff h = x.down.coeff h
    rcases hH_cases h with rfl | rfl
    · change Finsupp.single e0 (x.down.coeff e0) e0 + Finsupp.single e1 (x.down.coeff e0) e0 = x.down.coeff e0
      rw [Finsupp.single_eq_same, Finsupp.single_apply, ite_eq_right_iff.mpr (fun h => absurd h hne01.symm), add_zero]
    · change Finsupp.single e0 (x.down.coeff e0) e1 + Finsupp.single e1 (x.down.coeff e0) e1 = x.down.coeff e1
      rw [Finsupp.single_eq_same, Finsupp.single_apply, ite_eq_right_iff.mpr (fun h => absurd h hne01), zero_add, heq]
  have hπι0 : ∀ c : M_1, π (ι c) = 0 := fun c => by
    apply ULift.ext
    change (Finsupp.single e0 c.down e0 + Finsupp.single e1 c.down e0) -
      (Finsupp.single e0 c.down e1 + Finsupp.single e1 c.down e1) = 0
    rw [Finsupp.single_eq_same, Finsupp.single_eq_same, Finsupp.single_apply, Finsupp.single_apply,
      ite_eq_right_iff.mpr (fun h => absurd h hne01.symm), ite_eq_right_iff.mpr (fun h => absurd h hne01)]
    ring
  have hι_inj : Function.Injective ι := fun a b hab => by
    apply ULift.ext
    have h0 := congrArg (fun x : R_H => x.down.coeff e0) hab
    change Finsupp.single e0 a.down e0 + Finsupp.single e1 a.down e0 =
      Finsupp.single e0 b.down e0 + Finsupp.single e1 b.down e0 at h0
    simp only [Finsupp.single_eq_same, Finsupp.single_apply,
      ite_eq_right_iff.mpr (fun h => absurd h hne01.symm), add_zero] at h0
    exact h0
  let SC : ShortComplex (EtaleModules.{0, 0} (ZMod 3) (Spec (.of A))) :=
    ShortComplex.mk (G.descentSheafMap ι hι_eq) (G.descentSheafMap π hπ_eq) (by
      rw [G.descentSheafMap_comp]
      apply Sheaf.hom_ext; ext W f; apply Subtype.ext; refine LocallyConstant.ext fun z => ?_
      exact hπι0 (f.1 z))
  have hSC : SC.ShortExact := by
    have : Mono SC.f := G.mono_descentSheafMap ι hι_eq hι_inj
    have : Epi SC.g := G.epi_descentSheafMap π hπ_eq hπ_surj
    have hlim := G.isLimitDescentSheafMap ι hι_eq π hπ_eq hι_inj hker_π hπι0
    exact ShortComplex.ShortExact.mk' (SC.exact_of_f_is_kernel hlim) inferInstance inferInstance
  let eCokD : Limits.cokernel (G.descentSheafMap ι hι_eq) ≅
      descentSheafMod3 G M_1 asSignRep :=
    (hSC.gIsCokernel.coconePointUniqueUpToIso (colimit.isColimit _)).symm
  let eConst0 : constSheafModN 3 (Spec (.of A)) ≅ descentSheafMod3 G M_1 (trivMod3Rep H) :=
    constSheafMod3IsoDescentTriv G
  let eReg1 : descentSheafMod3 G R_H (regMod3Rep H) ≅
      G.regularDescentRestrictScalars (A := ZMod 3) :=
    { hom := ObjectProperty.homMk
        { app := fun W => ModuleCat.ofHom
            (X := (descentSheafMod3 G R_H (regMod3Rep H)).obj.obj W)
            (Y := (G.regularDescentRestrictScalars (A := ZMod 3)).obj.obj W)
            { toFun := fun f => (⟨f.1, fun h z => f.2 h z⟩ :
                G.equivariantMaps (MonoidAlgebra (ZMod 3) H) R_H
                  (EtaleGaloisCovering.rightRegularRepULift.{0} (ZMod 3) H) W.unop)
              map_add' := fun _ _ => rfl
              map_smul' := fun c f => by
                apply Subtype.ext; refine LocallyConstant.ext fun z => ?_; apply ULift.ext; ext k
                change c * (f.1 z).down.coeff k = (MonoidAlgebra.single 1 c * (f.1 z).down).coeff k
                rw [MonoidAlgebra.coeff_single_mul_apply, inv_one, one_mul] }
          naturality := fun _ _ _ => rfl }
      inv := ObjectProperty.homMk
        { app := fun W => ModuleCat.ofHom
            (X := (G.regularDescentRestrictScalars (A := ZMod 3)).obj.obj W)
            (Y := (descentSheafMod3 G R_H (regMod3Rep H)).obj.obj W)
            { toFun := fun f =>
                let f' : G.equivariantMaps (MonoidAlgebra (ZMod 3) H) R_H
                    (EtaleGaloisCovering.rightRegularRepULift.{0} (ZMod 3) H) W.unop := f
                ⟨f'.1, fun h z => f'.2 h z⟩
              map_add' := fun _ _ => rfl
              map_smul' := fun c f => by
                apply Subtype.ext; refine LocallyConstant.ext fun z => ?_; apply ULift.ext; ext k
                change (MonoidAlgebra.single 1 c * (f.1 z).down).coeff k = c * (f.1 z).down.coeff k
                rw [MonoidAlgebra.coeff_single_mul_apply, inv_one, one_mul] }
          naturality := fun _ _ _ => rfl }
      hom_inv_id := rfl
      inv_hom_id := rfl }
  let eDir : (etaleModuleDirectImage.{0, 0} (ZMod 3) (asCoverHom g)).obj
      ((etaleModuleInverseImage.{0, 0} (ZMod 3) (asCoverHom g)).obj (constSheafModN 3 (Spec (.of A)))) ≅
      descentSheafMod3 G R_H (regMod3Rep H) :=
    (etaleModuleDirectImage.{0, 0} (ZMod 3) G.cover.hom).mapIso
      ((etaleModuleInverseImageConstantIso.{0, 0} (ZMod 3) G.cover.hom).app (ModuleCat.of (ZMod 3) M_1) ≪≫
       smallEtaleConstantSheafIsoLocallyConstantMapsModule.{0, 0} (ZMod 3) G.cover.left (ModuleCat.of (ZMod 3) M_1)) ≪≫
    (G.regularDescentRestrictScalarsIso (A := ZMod 3)).symm ≪≫ eReg1.symm
  let u : descentSheafMod3 G M_1 (trivMod3Rep H) ⟶ descentSheafMod3 G R_H (regMod3Rep H) :=
    eConst0.inv ≫ (etaleModuleInverseImageAdj.{0, 0} (ZMod 3) (asCoverHom g)).unit.app
      (constSheafModN 3 (Spec (.of A))) ≫ eDir.hom
  have hne : Nonempty G.cover.left := G.irreducibleSpace.toNonempty
  have hconn : ConnectedSpace G.cover.left := @IrreducibleSpace.connectedSpace _ _ G.irreducibleSpace
  have hpre : PreconnectedSpace G.cover.left := hconn.toPreconnectedSpace
  let y₀ : G.cover.left := Classical.arbitrary G.cover.left
  let s1 : (descentSheafMod3 G M_1 (trivMod3Rep H)).obj.obj (op G.cover) :=
    G.extendFromGraph.{0, 0, 0, 1} (ZMod 3) M_1 (trivMod3Rep H) (Over.mk (𝟙 G.cover))
      (LocallyConstant.const G.cover.left (ULift.up (1 : ZMod 3)))
  let v0 : R_H :=
    G.restrictGraph.{0, 0, 0, 1} (ZMod 3) R_H (regMod3Rep H) (Over.mk (𝟙 G.cover))
      ((u.hom.app (op G.cover)).hom s1) y₀
  have hv0_inv : regMod3Rep H e1 v0 = v0 := by
    have hnat := ConcreteCategory.congr_hom (u.hom.naturality (G.actHom e1).op) s1
    have hs1_fix : ((descentSheafMod3 G M_1 (trivMod3Rep H)).obj.map (G.actHom e1).op).hom s1 = s1 := by
      apply Subtype.ext; refine LocallyConstant.ext fun z => ?_; rfl
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hs1_fix] at hnat
    have he1_inv : e1⁻¹ = e1 := Multiplicative.toAdd.injective (by decide)
    let t := (u.hom.app (op G.cover)).hom s1
    have hpt := congrArg (fun f => f.1 ((G.graph (Over.mk (𝟙 G.cover))).base y₀)) hnat.symm
    have hsch : G.graph (Over.mk (𝟙 G.cover)) ≫ G.pullbackMap (G.actHom e1) =
        G.act e1 ≫ G.graph (Over.mk (𝟙 G.cover)) ≫ G.pullbackAct G.cover e1⁻¹ := by
      let fG : G.cover.left ⟶ Spec (.of A) := G.cover.hom
      let p1 : pullback fG fG ⟶ G.cover.left := pullback.fst fG fG
      let p2 : pullback fG fG ⟶ G.cover.left := pullback.snd fG fG
      let g0 : G.cover.left ⟶ pullback fG fG := G.graph (Over.mk (𝟙 G.cover))
      have hgf : g0 ≫ p1 = 𝟙 G.cover.left := G.graph_fst (Over.mk (𝟙 G.cover))
      have hgs : g0 ≫ p2 = 𝟙 G.cover.left := G.graph_snd (Over.mk (𝟙 G.cover))
      have hmf : G.pullbackMap (G.actHom e1) ≫ p1 = p1 ≫ G.act e1 := G.pullbackMap_fst (G.actHom e1)
      have hms : G.pullbackMap (G.actHom e1) ≫ p2 = p2 := G.pullbackMap_snd (G.actHom e1)
      have haf : G.pullbackAct G.cover e1⁻¹ ≫ p1 = p1 := G.pullbackAct_fst G.cover e1⁻¹
      have has : G.pullbackAct G.cover e1⁻¹ ≫ p2 = p2 ≫ G.act e1⁻¹ := G.pullbackAct_snd G.cover e1⁻¹
      apply pullback.hom_ext
      · change (g0 ≫ G.pullbackMap (G.actHom e1)) ≫ p1 =
          (G.act e1 ≫ g0 ≫ G.pullbackAct G.cover e1⁻¹) ≫ p1
        calc (g0 ≫ G.pullbackMap (G.actHom e1)) ≫ p1
            = g0 ≫ (G.pullbackMap (G.actHom e1) ≫ p1) := Category.assoc _ _ _
          _ = g0 ≫ (p1 ≫ G.act e1) := by rw [hmf]
          _ = (g0 ≫ p1) ≫ G.act e1 := (Category.assoc _ _ _).symm
          _ = G.act e1 := by rw [hgf, Category.id_comp]
          _ = G.act e1 ≫ 𝟙 G.cover.left := (Category.comp_id _).symm
          _ = G.act e1 ≫ (g0 ≫ p1) := by rw [hgf]
          _ = G.act e1 ≫ (g0 ≫ (G.pullbackAct G.cover e1⁻¹ ≫ p1)) := by rw [haf]
          _ = (G.act e1 ≫ g0 ≫ G.pullbackAct G.cover e1⁻¹) ≫ p1 := by simp only [Category.assoc]
      · change (g0 ≫ G.pullbackMap (G.actHom e1)) ≫ p2 =
          (G.act e1 ≫ g0 ≫ G.pullbackAct G.cover e1⁻¹) ≫ p2
        calc (g0 ≫ G.pullbackMap (G.actHom e1)) ≫ p2
            = g0 ≫ (G.pullbackMap (G.actHom e1) ≫ p2) := Category.assoc _ _ _
          _ = g0 ≫ p2 := by rw [hms]
          _ = 𝟙 G.cover.left := hgs
          _ = G.act (e1⁻¹ * e1) := by rw [inv_mul_cancel, G.act_one]
          _ = G.act e1 ≫ G.act e1⁻¹ := G.act_mul e1⁻¹ e1
          _ = G.act e1 ≫ (𝟙 G.cover.left ≫ G.act e1⁻¹) := by rw [Category.id_comp]
          _ = G.act e1 ≫ ((g0 ≫ p2) ≫ G.act e1⁻¹) := by rw [hgs]
          _ = G.act e1 ≫ (g0 ≫ (p2 ≫ G.act e1⁻¹)) := by rw [Category.assoc]
          _ = G.act e1 ≫ (g0 ≫ (G.pullbackAct G.cover e1⁻¹ ≫ p2)) := by rw [has]
          _ = (G.act e1 ≫ g0 ≫ G.pullbackAct G.cover e1⁻¹) ≫ p2 := by simp only [Category.assoc]
    have hmap_graph : (G.pullbackMap (G.actHom e1)).base ((G.graph (Over.mk (𝟙 G.cover))).base y₀) =
        (G.pullbackAct G.cover e1⁻¹).base ((G.graph (Over.mk (𝟙 G.cover))).base ((G.act e1).base y₀)) := by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hsch]
    change t.1 ((G.pullbackMap (G.actHom e1)).base ((G.graph (Over.mk (𝟙 G.cover))).base y₀)) =
      t.1 ((G.graph (Over.mk (𝟙 G.cover))).base y₀) at hpt
    rw [hmap_graph, t.2 e1⁻¹] at hpt
    let rg_t : LocallyConstant G.cover.left R_H :=
      G.restrictGraph.{0, 0, 0, 1} (ZMod 3) R_H (regMod3Rep H) (Over.mk (𝟙 G.cover)) t
    have hconst_y : t.1 ((G.graph (Over.mk (𝟙 G.cover))).base ((G.act e1).base y₀)) = v0 :=
      rg_t.isLocallyConstant.apply_eq_of_isPreconnected isPreconnected_univ (Set.mem_univ _) (Set.mem_univ y₀)
    rw [hconst_y, he1_inv] at hpt
    exact hpt
  let c : ZMod 3 := v0.down.coeff e0
  have hv0_eq : v0 = ι (ULift.up c) := by
    have he1_inv : e1⁻¹ = e1 := Multiplicative.toAdd.injective (by decide)
    have hcoeff : v0.down.coeff e1 = c := by
      have h := congrArg (fun x : R_H => x.down.coeff e0) hv0_inv
      change (v0.down * MonoidAlgebra.single e1⁻¹ 1).coeff e0 = v0.down.coeff e0 at h
      rw [he1_inv, MonoidAlgebra.coeff_mul_single_apply, he1_inv, one_mul, mul_one] at h
      exact h
    apply ULift.ext; ext h
    rcases hH_cases h with rfl | rfl
    · change v0.down.coeff e0 = Finsupp.single e0 c e0 + Finsupp.single e1 c e0
      rw [Finsupp.single_eq_same, Finsupp.single_apply, ite_eq_right_iff.mpr (fun h => absurd h hne01.symm), add_zero]
    · change v0.down.coeff e1 = Finsupp.single e0 c e1 + Finsupp.single e1 c e1
      rw [Finsupp.single_eq_same, Finsupp.single_apply, ite_eq_right_iff.mpr (fun h => absurd h hne01), zero_add, hcoeff]
  have hc_ne : c ≠ 0 := by
    intro hc0
    have hv0_zero : v0 = 0 := by
      rw [hv0_eq, hc0]; apply ULift.ext; simp [ι]
    have hu_zero : u = 0 := by
      apply G.hom_ext (G.trivialization.{0, 0, 0, 1} (ZMod 3) M_1 (trivMod3Rep H))
      apply ModuleCat.hom_ext; refine LinearMap.ext fun f => ?_
      have hconst_f : ∃ a : ZMod 3, f = a • s1 := by
        let cf : LocallyConstant G.cover.left M_1 :=
          G.restrictGraph.{0, 0, 0, 1} (ZMod 3) M_1 (trivMod3Rep H) (Over.mk (𝟙 G.cover)) f
        refine ⟨(cf y₀).down, ?_⟩
        exact (G.bijective_restrictGraph.{0, 0, 0, 1} (ZMod 3) M_1 (trivMod3Rep H) (Over.mk (𝟙 G.cover))).1 (by
          refine LocallyConstant.ext fun y => ?_
          have h1 : cf y = cf y₀ := cf.isLocallyConstant.apply_eq_of_isPreconnected isPreconnected_univ
            (Set.mem_univ y) (Set.mem_univ y₀)
          have h2 : (G.restrictGraph.{0, 0, 0, 1} (ZMod 3) M_1 (trivMod3Rep H) (Over.mk (𝟙 G.cover)) s1) y =
              ULift.up (1 : ZMod 3) :=
            congrArg (fun k : LocallyConstant G.cover.left M_1 => k y)
              (restrictGraph_extendFromGraph_eq G (trivMod3Rep H) (Over.mk (𝟙 G.cover)) _)
          change cf y = (cf y₀).down • (G.restrictGraph.{0, 0, 0, 1} (ZMod 3) M_1 (trivMod3Rep H)
            (Over.mk (𝟙 G.cover)) s1) y
          rw [h1, h2]; apply ULift.ext; exact (mul_one _).symm)
      obtain ⟨a, rfl⟩ := hconst_f
      rw [map_smul]
      have ht0 : (u.hom.app (op G.cover)).hom s1 = 0 := by
        exact (G.bijective_restrictGraph.{0, 0, 0, 1} (ZMod 3) R_H (regMod3Rep H) (Over.mk (𝟙 G.cover))).1 (by
          refine LocallyConstant.ext fun y => ?_
          let rgu : LocallyConstant G.cover.left R_H :=
            G.restrictGraph.{0, 0, 0, 1} (ZMod 3) R_H (regMod3Rep H) (Over.mk (𝟙 G.cover))
              ((u.hom.app (op G.cover)).hom s1)
          have h1 := rgu.isLocallyConstant.apply_eq_of_isPreconnected isPreconnected_univ
            (Set.mem_univ y) (Set.mem_univ y₀)
          exact h1.trans hv0_zero)
      rw [ht0, smul_zero]; rfl
    have hunit_zero : (etaleModuleInverseImageAdj.{0, 0} (ZMod 3) (asCoverHom g)).unit.app
        (constSheafModN 3 (Spec (.of A))) = 0 := by
      have : eConst0.inv ≫ (etaleModuleInverseImageAdj.{0, 0} (ZMod 3) (asCoverHom g)).unit.app
          (constSheafModN 3 (Spec (.of A))) ≫ eDir.hom = 0 := hu_zero
      have h1 := congrArg (fun f => eConst0.hom ≫ f ≫ eDir.inv) this
      simpa [Category.assoc] using h1
    have htri := (etaleModuleInverseImageAdj.{0, 0} (ZMod 3) (asCoverHom g)).left_triangle_components
      (constSheafModN 3 (Spec (.of A)))
    rw [hunit_zero, Functor.map_zero, zero_comp] at htri
    have h1_eq_0 : (𝟙 ((etaleModuleInverseImage.{0, 0} (ZMod 3) (asCoverHom g)).obj (constSheafModN 3 (Spec (.of A))))) = 0 :=
      htri.symm
    let ePull := (etaleModuleInverseImageConstantIso.{0, 0} (ZMod 3) (asCoverHom g)).app (ModuleCat.of (ZMod 3) M_1) ≪≫
      smallEtaleConstantSheafIsoLocallyConstantMapsModule.{0, 0} (ZMod 3)
        (Spec (.of (Stacks.ArtinSchreier.Ring (ZMod 2) g))) (ModuleCat.of (ZMod 3) M_1)
    let F_lc := smallEtaleLocallyConstantMapsModuleSheaf.{0, 0} (ZMod 3)
      (Spec (.of (Stacks.ArtinSchreier.Ring (ZMod 2) g))) (ModuleCat.of (ZMod 3) M_1)
    let X_pull := (constantSheaf (Spec (.of A)).smallEtaleTopology (ModuleCat.{1} (ZMod 3)) ⋙
      etaleModuleInverseImage.{0, 0} (ZMod 3) (asCoverHom g)).obj (ModuleCat.of (ZMod 3) M_1)
    have h1_eq_0' : (𝟙 X_pull : X_pull ⟶ X_pull) = 0 := h1_eq_0
    have hid0 : (𝟙 F_lc : F_lc ⟶ F_lc) = 0 := by
      calc (𝟙 F_lc : F_lc ⟶ F_lc) = ePull.inv ≫ 𝟙 X_pull ≫ ePull.hom := by
            rw [Category.id_comp]; exact ePull.inv_hom_id.symm
        _ = ePull.inv ≫ (0 : X_pull ⟶ X_pull) ≫ ePull.hom :=
            congrArg (fun f => ePull.inv ≫ f ≫ ePull.hom) h1_eq_0'
        _ = 0 := by simp
    let topV : (Spec (.of (Stacks.ArtinSchreier.Ring (ZMod 2) g))).Etale := Scheme.Etale.mk (𝟙 _)
    have hval : ((𝟙 F_lc : F_lc ⟶ F_lc).hom.app (op topV)).hom
        (LocallyConstant.const (topV.left : Type) (ULift.up (1 : ZMod 3))) =
        ((0 : F_lc ⟶ F_lc).hom.app (op topV)).hom
          (LocallyConstant.const (topV.left : Type) (ULift.up (1 : ZMod 3))) :=
      congrArg (fun η : F_lc ⟶ F_lc => (η.hom.app (op topV)).hom
        (LocallyConstant.const (topV.left : Type) (ULift.up (1 : ZMod 3)))) hid0
    have h10 : (1 : ZMod 3) = 0 :=
      congrArg (fun f : LocallyConstant (topV.left : Type) M_1 => (f y₀).down) hval
    exact one_ne_zero h10
  have hcIso_inst : IsIso (G.descentSheafMap (ρ₁ := trivMod3Rep H) (ρ₂ := trivMod3Rep H)
      (c⁻¹ • (LinearMap.id : M_1 →ₗ[ZMod 3] M_1)) (fun _ _ => rfl)) :=
    G.isIso_descentSheafMap (c⁻¹ • (LinearMap.id : M_1 →ₗ[ZMod 3] M_1)) (fun _ _ => rfl)
      ⟨fun x y hxy => by
          have h := congrArg (c • ·) hxy
          change c • (c⁻¹ • x) = c • (c⁻¹ • y) at h
          rwa [smul_smul, smul_smul, mul_inv_cancel₀ hc_ne, one_smul, one_smul] at h,
       fun y => ⟨c • y, by
          change c⁻¹ • (c • y) = y
          rw [smul_smul, inv_mul_cancel₀ hc_ne, one_smul]⟩⟩
  let cIso : descentSheafMod3 G M_1 (trivMod3Rep H) ≅ descentSheafMod3 G M_1 (trivMod3Rep H) :=
    @asIso _ _ _ _ (G.descentSheafMap (ρ₁ := trivMod3Rep H) (ρ₂ := trivMod3Rep H)
      (c⁻¹ • (LinearMap.id : M_1 →ₗ[ZMod 3] M_1)) (fun _ _ => rfl)) hcIso_inst
  have hsq : (etaleModuleInverseImageAdj.{0, 0} (ZMod 3) (asCoverHom g)).unit.app
        (constSheafModN 3 (Spec (.of A))) ≫ eDir.hom =
      (eConst0 ≪≫ cIso.symm).hom ≫ G.descentSheafMap ι hι_eq := by
    rw [Iso.trans_hom, Category.assoc]
    have h1 : cIso.hom ≫ u = G.descentSheafMap ι hι_eq := by
      apply G.hom_ext (G.trivialization.{0, 0, 0, 1} (ZMod 3) M_1 (trivMod3Rep H))
      apply ModuleCat.hom_ext; refine LinearMap.ext fun f => ?_
      have hconst_f : ∃ a : ZMod 3, f = a • s1 := by
        let cf : LocallyConstant G.cover.left M_1 :=
          G.restrictGraph.{0, 0, 0, 1} (ZMod 3) M_1 (trivMod3Rep H) (Over.mk (𝟙 G.cover)) f
        refine ⟨(cf y₀).down, ?_⟩
        exact (G.bijective_restrictGraph.{0, 0, 0, 1} (ZMod 3) M_1 (trivMod3Rep H) (Over.mk (𝟙 G.cover))).1 (by
          refine LocallyConstant.ext fun y => ?_
          have h1 : cf y = cf y₀ := cf.isLocallyConstant.apply_eq_of_isPreconnected isPreconnected_univ
            (Set.mem_univ y) (Set.mem_univ y₀)
          have h2 : (G.restrictGraph.{0, 0, 0, 1} (ZMod 3) M_1 (trivMod3Rep H) (Over.mk (𝟙 G.cover)) s1) y =
              ULift.up (1 : ZMod 3) :=
            congrArg (fun k : LocallyConstant G.cover.left M_1 => k y)
              (restrictGraph_extendFromGraph_eq G (trivMod3Rep H) (Over.mk (𝟙 G.cover)) _)
          change cf y = (cf y₀).down • (G.restrictGraph.{0, 0, 0, 1} (ZMod 3) M_1 (trivMod3Rep H)
            (Over.mk (𝟙 G.cover)) s1) y
          rw [h1, h2]; apply ULift.ext; exact (mul_one _).symm)
      obtain ⟨a, rfl⟩ := hconst_f
      rw [map_smul, map_smul]; congr 1
      exact (G.bijective_restrictGraph.{0, 0, 0, 1} (ZMod 3) R_H (regMod3Rep H) (Over.mk (𝟙 G.cover))).1 (by
        refine LocallyConstant.ext fun y => ?_
        have hLHS : G.restrictGraph.{0, 0, 0, 1} (ZMod 3) R_H (regMod3Rep H) (Over.mk (𝟙 G.cover))
            ((cIso.hom ≫ u).hom.app (op G.cover) |>.hom s1) y = c⁻¹ • v0 := by
          have hcIso_s1 : (cIso.hom.hom.app (op G.cover)).hom s1 = c⁻¹ • s1 := by
            apply Subtype.ext; refine LocallyConstant.ext fun z => ?_; rfl
          change G.restrictGraph.{0, 0, 0, 1} (ZMod 3) R_H (regMod3Rep H) (Over.mk (𝟙 G.cover))
            ((u.hom.app (op G.cover)).hom ((cIso.hom.hom.app (op G.cover)).hom s1)) y = _
          rw [hcIso_s1, map_smul]
          change c⁻¹ • (G.restrictGraph.{0, 0, 0, 1} (ZMod 3) R_H (regMod3Rep H) (Over.mk (𝟙 G.cover))
            ((u.hom.app (op G.cover)).hom s1) y) = c⁻¹ • v0
          congr 1
          let rgu : LocallyConstant G.cover.left R_H :=
            G.restrictGraph.{0, 0, 0, 1} (ZMod 3) R_H (regMod3Rep H) (Over.mk (𝟙 G.cover))
              ((u.hom.app (op G.cover)).hom s1)
          exact rgu.isLocallyConstant.apply_eq_of_isPreconnected isPreconnected_univ
            (Set.mem_univ y) (Set.mem_univ y₀)
        rw [hLHS, hv0_eq, ← map_smul]
        have hc1 : c⁻¹ • ULift.up c = ULift.up (1 : ZMod 3) := by
          apply ULift.ext; exact inv_mul_cancel₀ hc_ne
        rw [hc1]
        have h2 : (G.restrictGraph.{0, 0, 0, 1} (ZMod 3) M_1 (trivMod3Rep H) (Over.mk (𝟙 G.cover)) s1) y =
            ULift.up (1 : ZMod 3) :=
          congrArg (fun k : LocallyConstant G.cover.left M_1 => k y)
            (restrictGraph_extendFromGraph_eq G (trivMod3Rep H) (Over.mk (𝟙 G.cover)) _)
        change ι (ULift.up 1) = ι ((G.restrictGraph.{0, 0, 0, 1} (ZMod 3) M_1 (trivMod3Rep H) (Over.mk (𝟙 G.cover)) s1) y)
        rw [h2])
    calc (etaleModuleInverseImageAdj.{0, 0} (ZMod 3) (asCoverHom g)).unit.app
            (constSheafModN 3 (Spec (.of A))) ≫ eDir.hom
        = eConst0.hom ≫ u := by simp [u]
      _ = eConst0.hom ≫ cIso.inv ≫ cIso.hom ≫ u := by simp
      _ = eConst0.hom ≫ cIso.inv ≫ G.descentSheafMap ι hι_eq := by rw [h1]
  exact ⟨Limits.cokernel.mapIso _ _ (eConst0 ≪≫ cIso.symm) eDir hsq ≪≫ eCokD⟩

/-- The constant sheaf `ZMod 3` is canonically isomorphic to the tensor unit `𝟙_ (EtaleModules (ZMod 3) Z)`. -/
def constSheafMod3IsoTensorUnit (Z : Scheme.{0}) :
    constSheafModN 3 Z ≅ 𝟙_ (EtaleModules.{0, 0} (ZMod 3) Z) :=
  (Functor.Monoidal.εIso (presheafToSheaf Z.smallEtaleTopology (ModuleCat.{1} (ZMod 3)))).symm

private lemma isLocallyConstantWith_of_iso {X : Scheme.{0}}
    {Q : ModuleCat.{1} (ZMod 3) → Prop} {ℱ 𝒢 : EtaleModules.{0, 0} (ZMod 3) X}
    (hℱ : Stacks.ConstantSheaf.IsLocallyConstantWith (ZMod 3) X.smallEtaleTopology Q ℱ)
    (e : ℱ ≅ 𝒢) :
    Stacks.ConstantSheaf.IsLocallyConstantWith (ZMod 3) X.smallEtaleTopology Q 𝒢 := by
  intro W
  obtain ⟨I, V, f, hcov, htriv⟩ := hℱ W
  refine ⟨I, V, f, hcov, fun i => ?_⟩
  obtain ⟨M, hM, ⟨eM⟩⟩ := htriv i
  exact ⟨M, hM, ⟨eM ≪≫ (X.smallEtaleTopology.overPullback _ (V i)).mapIso e⟩⟩

/-- Any descent sheaf `descentSheafMod3 G N ρ` is locally constant with local fiber `N`. -/
lemma isLocallyConstantWith_descentSheaf {X : Scheme.{0}} {H : Type} [Group H]
    (G : EtaleGaloisCovering X H) (N : Type 1) [AddCommGroup N] [Module (ZMod 3) N]
    (ρ : Representation (ZMod 3) H N)
    {Q : ModuleCat.{1} (ZMod 3) → Prop} (hQN : Q (ModuleCat.of (ZMod 3) N)) :
    Stacks.ConstantSheaf.IsLocallyConstantWith (ZMod 3) X.smallEtaleTopology Q
      (descentSheafMod3 G N ρ) := by
  intro W
  refine ⟨PUnit.{2}, fun _ => G.fiberObj W, fun _ => G.fiberObjFst W,
    G.ofArrows_fiberObjFst_mem W, fun _ => ⟨ModuleCat.of (ZMod 3) N, hQN, ⟨?_⟩⟩⟩
  exact Stacks.ConstantSheaf.Localization.overPullbackIsoOfMap X.smallEtaleTopology
    (ModuleCat.{1} (ZMod 3)) (G.fiberObjSnd W) (descentSheafMod3 G N ρ) _
    (G.trivialization.{0, 0, 0, 1} (ZMod 3) N ρ)

/-- For `γ ≠ 0`, `gmAsSheaf K γ` is locally constant of rank `1` on all of `GmScheme K`. -/
lemma isLocallyConstantWith_rank_one_gmAsSheaf (K : Type) [Field K] [CharP K 2] [PerfectField K]
    (γ : K) (hγ : γ ≠ 0) :
    Stacks.ConstantSheaf.IsLocallyConstantWith (ZMod 3) (GmScheme K).smallEtaleTopology
      (fun M => Module.Finite (ZMod 3) M ∧ Module.finrank (ZMod 3) M = 1) (gmAsSheaf K γ) := by
  let _ : Algebra (ZMod 2) (GmRing K) := algebraZMod2OfChar2 K (GmRing K)
  obtain ⟨hInt, -, -, -, -, -, -, -, -, -, -, -⟩ := exists_gmAsCoverCompactification K γ hγ
  have : IrreducibleSpace (Spec (.of (Stacks.ArtinSchreier.Ring (ZMod 2) (gmAsElem K γ)))) := inferInstance
  let G := asGaloisCovering (gmAsElem K γ)
  obtain ⟨e⟩ := nonempty_asSheafModN_iso_descentSheaf (gmAsElem K γ)
  have hQ : Module.Finite (ZMod 3) (ModuleCat.of (ZMod 3) (ULift.{1} (ZMod 3))) ∧
      Module.finrank (ZMod 3) (ModuleCat.of (ZMod 3) (ULift.{1} (ZMod 3))) = 1 :=
    ⟨inferInstance, by
      change Module.finrank (ZMod 3) (ULift.{1} (ZMod 3)) = 1
      rw [ULift.moduleEquiv.finrank_eq, Module.finrank_self]⟩
  exact isLocallyConstantWith_of_iso (isLocallyConstantWith_descentSheaf G _ asSignRep hQ) e.symm

/-- For `γ ≠ 0`, `gmAsSheaf K γ` is finite-type locally constant on `GmScheme K`. -/
lemma isFiniteTypeLocallyConstant_gmAsSheaf (K : Type) [Field K] [CharP K 2] [PerfectField K]
    (γ : K) (hγ : γ ≠ 0) :
    Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (ZMod 3) (GmScheme K).smallEtaleTopology
      (gmAsSheaf K γ) := by
  let _ : Algebra (ZMod 2) (GmRing K) := algebraZMod2OfChar2 K (GmRing K)
  obtain ⟨hInt, -, -, -, -, -, -, -, -, -, -, -⟩ := exists_gmAsCoverCompactification K γ hγ
  have : IrreducibleSpace (Spec (.of (Stacks.ArtinSchreier.Ring (ZMod 2) (gmAsElem K γ)))) := inferInstance
  let G := asGaloisCovering (gmAsElem K γ)
  obtain ⟨e⟩ := nonempty_asSheafModN_iso_descentSheaf (gmAsElem K γ)
  exact isLocallyConstantWith_of_iso
    (isLocallyConstantWith_descentSheaf G (ULift.{1} (ZMod 3)) asSignRep
      (inferInstanceAs (Module.Finite (ZMod 3) (ULift.{1} (ZMod 3))))) e.symm

/-- For `γ ≠ 0`, `gmAsSheaf K γ` is étale-locally free of finite rank on `GmScheme K`. -/
lemma isLocallyFreeEtaleModule_gmAsSheaf (K : Type) [Field K] [CharP K 2] [PerfectField K]
    (γ : K) (hγ : γ ≠ 0) :
    IsLocallyFreeEtaleModule (ZMod 3) (gmAsSheaf K γ) := by
  let _ : Algebra (ZMod 2) (GmRing K) := algebraZMod2OfChar2 K (GmRing K)
  obtain ⟨hInt, -, -, -, -, -, -, -, -, -, -, -⟩ := exists_gmAsCoverCompactification K γ hγ
  have : IrreducibleSpace (Spec (.of (Stacks.ArtinSchreier.Ring (ZMod 2) (gmAsElem K γ)))) := inferInstance
  let G := asGaloisCovering (gmAsElem K γ)
  obtain ⟨e⟩ := nonempty_asSheafModN_iso_descentSheaf (gmAsElem K γ)
  have hQ : Module.Free (ZMod 3) (ModuleCat.of (ZMod 3) (ULift.{1} (ZMod 3))) ∧
      Module.Finite (ZMod 3) (ModuleCat.of (ZMod 3) (ULift.{1} (ZMod 3))) :=
    ⟨inferInstance, inferInstance⟩
  exact isLocallyConstantWith_of_iso (isLocallyConstantWith_descentSheaf G _ asSignRep hQ) e.symm

/-- For `γ ≠ 0`, `gmAsSheaf K γ ⊗ gmAsSheaf K γ ≅ 𝟙_ (EtaleModules (ZMod 3) (GmScheme K))`. -/
lemma nonempty_gmAsSheaf_tensor_self_iso (K : Type) [Field K] [CharP K 2] [PerfectField K]
    (γ : K) (hγ : γ ≠ 0) :
    Nonempty (gmAsSheaf K γ ⊗ gmAsSheaf K γ ≅ 𝟙_ (EtaleModules.{0, 0} (ZMod 3) (GmScheme K))) := by
  let _ : Algebra (ZMod 2) (GmRing K) := algebraZMod2OfChar2 K (GmRing K)
  obtain ⟨hInt, -, -, -, -, -, -, -, -, -, -, -⟩ := exists_gmAsCoverCompactification K γ hγ
  have : IrreducibleSpace (Spec (.of (Stacks.ArtinSchreier.Ring (ZMod 2) (gmAsElem K γ)))) := inferInstance
  let G := asGaloisCovering (gmAsElem K γ)
  obtain ⟨e⟩ := nonempty_asSheafModN_iso_descentSheaf (gmAsElem K γ)
  let M_1 : Type 1 := ULift.{1} (ZMod 3)
  let eMul : (M_1 ⊗[ZMod 3] M_1) ≃ₗ[ZMod 3] M_1 :=
    (TensorProduct.congr ULift.moduleEquiv ULift.moduleEquiv).trans
      ((TensorProduct.lid (ZMod 3) (ZMod 3)).trans ULift.moduleEquiv.symm)
  have hMul_eq : ∀ (h : Multiplicative (ZMod 2)) (x : M_1 ⊗[ZMod 3] M_1),
      eMul ((asSignRep.tprod asSignRep) h x) = trivMod3Rep _ h (eMul x) := fun h x => by
    have hsq : (asSignChar h : ZMod 3) * (asSignChar h : ZMod 3) = 1 := by
      by_cases h1 : h = 1 <;> simp [asSignChar, h1]
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      change ULift.up (((asSignChar h : ZMod 3) * a.down) * ((asSignChar h : ZMod 3) * b.down)) =
        ULift.up (a.down * b.down)
      apply ULift.ext
      calc ((asSignChar h : ZMod 3) * a.down) * ((asSignChar h : ZMod 3) * b.down)
          = ((asSignChar h : ZMod 3) * (asSignChar h : ZMod 3)) * (a.down * b.down) := by ring
        _ = 1 * (a.down * b.down) := by rw [hsq]
        _ = a.down * b.down := one_mul _
    | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]
  have hIsoMul : IsIso (G.descentSheafMap (ρ₁ := asSignRep.tprod asSignRep)
      (ρ₂ := trivMod3Rep _) eMul.toLinearMap hMul_eq) :=
    G.isIso_descentSheafMap eMul.toLinearMap hMul_eq eMul.bijective
  exact ⟨tensorIso e e ≪≫ descentSheafTensorIso G asSignRep asSignRep ≪≫
    @asIso _ _ _ _ _ hIsoMul ≪≫ (constSheafMod3IsoDescentTriv G).symm ≪≫
    constSheafMod3IsoTensorUnit (GmScheme K)⟩

end GmAsDescent

/-! ### §2D. Common Galois Cover, Local Ramification Comparison, and Lisse Twist Inequality on Open `U ⊆ 𝔾_m` -/

section GmAsTwistLisse

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Sheaf.monoidalCategory isMonoidal_W_etaleModules
  etaleModuleInverseImageSheafPullbackMonoidal

private def restrictCoverAct {U X : Scheme.{0}} (jU : U ⟶ X)
    {H : Type} [Group H] (G₀ : EtaleGaloisCovering X H) (h : H) :
    (pullback jU G₀.cover.hom : Scheme.{0}) ⟶ (pullback jU G₀.cover.hom : Scheme.{0}) :=
  let f₀ : G₀.cover.left ⟶ X := G₀.cover.hom
  pullback.lift (pullback.fst jU f₀) (pullback.snd jU f₀ ≫ G₀.act h)
    (by
      have hact : G₀.act h ≫ f₀ = f₀ := G₀.act_comp_hom h
      calc pullback.fst jU f₀ ≫ jU = pullback.snd jU f₀ ≫ f₀ := pullback.condition
        _ = pullback.snd jU f₀ ≫ (G₀.act h ≫ f₀) := by rw [hact]
        _ = (pullback.snd jU f₀ ≫ G₀.act h) ≫ f₀ := (Category.assoc _ _ _).symm)

private lemma restrictCoverAct_fst {U X : Scheme.{0}} (jU : U ⟶ X)
    {H : Type} [Group H] (G₀ : EtaleGaloisCovering X H) (h : H) :
    restrictCoverAct jU G₀ h ≫ pullback.fst jU G₀.cover.hom = pullback.fst jU G₀.cover.hom :=
  pullback.lift_fst _ _ _

private lemma restrictCoverAct_snd {U X : Scheme.{0}} (jU : U ⟶ X)
    {H : Type} [Group H] (G₀ : EtaleGaloisCovering X H) (h : H) :
    restrictCoverAct jU G₀ h ≫ pullback.snd jU G₀.cover.hom =
      pullback.snd jU G₀.cover.hom ≫ G₀.act h :=
  pullback.lift_snd _ _ _

private lemma restrictEtaleGaloisCovering_surj {U X : Scheme.{0}} (jU : U ⟶ X)
    {H : Type} [Group H] (G₀ : EtaleGaloisCovering X H) :
    Function.Surjective (pullback.fst jU G₀.cover.hom).base := by
  intro u
  obtain ⟨v, hv⟩ := G₀.surjective (jU.base u)
  obtain ⟨z, hz1, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := jU) (g := G₀.cover.hom) u v hv.symm
  exact ⟨z, hz1⟩

private lemma restrictEtaleGaloisCovering_irr {U X : Scheme.{0}} (jU : U ⟶ X) [IsOpenImmersion jU]
    [Nonempty U] {H : Type} [Group H] (G₀ : EtaleGaloisCovering X H) [IsIntegral G₀.cover.left] :
    IrreducibleSpace (pullback jU G₀.cover.hom : Scheme.{0}) := by
  have : Nonempty (pullback jU G₀.cover.hom : Scheme.{0}) := by
    obtain ⟨z, _⟩ := restrictEtaleGaloisCovering_surj jU G₀ (Classical.arbitrary U)
    exact ⟨z⟩
  have : IsIntegral (pullback jU G₀.cover.hom : Scheme.{0}) :=
    isIntegral_of_isOpenImmersion (pullback.snd jU G₀.cover.hom)
  exact inferInstance

/-- Base-change restriction of a connected finite étale Galois covering along an open immersion
`jU : U ⟶ X` (`U` nonempty). Defined in term mode so `cover.hom` reduces directly to `pullback.fst`. -/
def restrictEtaleGaloisCovering {U X : Scheme.{0}} (jU : U ⟶ X) [IsOpenImmersion jU] [Nonempty U]
    {H : Type} [Group H] (G₀ : EtaleGaloisCovering X H) [IsFinite G₀.cover.hom]
    [IsIntegral G₀.cover.left] :
    EtaleGaloisCovering U H :=
  letI : Etale G₀.cover.hom := G₀.cover.prop
  { cover := Scheme.Etale.mk (pullback.fst jU G₀.cover.hom)
    act := restrictCoverAct jU G₀
    act_comp_hom := restrictCoverAct_fst jU G₀
    act_one := by
      let f₀ : G₀.cover.left ⟶ X := G₀.cover.hom
      let f₂ : pullback jU f₀ ⟶ U := pullback.fst jU f₀
      let qV₂ : pullback jU f₀ ⟶ G₀.cover.left := pullback.snd jU f₀
      have hfst : restrictCoverAct jU G₀ 1 ≫ f₂ = f₂ := restrictCoverAct_fst jU G₀ 1
      have hsnd : restrictCoverAct jU G₀ 1 ≫ qV₂ = qV₂ ≫ G₀.act 1 := restrictCoverAct_snd jU G₀ 1
      apply pullback.hom_ext
      · change restrictCoverAct jU G₀ 1 ≫ f₂ = 𝟙 _ ≫ f₂
        rw [hfst, Category.id_comp]
      · change restrictCoverAct jU G₀ 1 ≫ qV₂ = 𝟙 _ ≫ qV₂
        rw [hsnd, G₀.act_one, Category.comp_id, Category.id_comp]
    act_mul := fun h₁ h₂ => by
      let f₀ : G₀.cover.left ⟶ X := G₀.cover.hom
      let f₂ : pullback jU f₀ ⟶ U := pullback.fst jU f₀
      let qV₂ : pullback jU f₀ ⟶ G₀.cover.left := pullback.snd jU f₀
      have hfst : ∀ h, restrictCoverAct jU G₀ h ≫ f₂ = f₂ := restrictCoverAct_fst jU G₀
      have hsnd : ∀ h, restrictCoverAct jU G₀ h ≫ qV₂ = qV₂ ≫ G₀.act h := restrictCoverAct_snd jU G₀
      apply pullback.hom_ext
      · change restrictCoverAct jU G₀ (h₁ * h₂) ≫ f₂ =
          (restrictCoverAct jU G₀ h₂ ≫ restrictCoverAct jU G₀ h₁) ≫ f₂
        rw [hfst, Category.assoc, hfst, hfst]
      · change restrictCoverAct jU G₀ (h₁ * h₂) ≫ qV₂ =
          (restrictCoverAct jU G₀ h₂ ≫ restrictCoverAct jU G₀ h₁) ≫ qV₂
        rw [hsnd, Category.assoc, hsnd, ← Category.assoc, hsnd, Category.assoc, G₀.act_mul]
    surjective := restrictEtaleGaloisCovering_surj jU G₀
    irreducibleSpace := restrictEtaleGaloisCovering_irr jU G₀
    exists_mem_agreeLocus := fun {W} a b hab w => by
      let f₀ : G₀.cover.left ⟶ X := G₀.cover.hom
      let f₂ : pullback jU f₀ ⟶ U := pullback.fst jU f₀
      let qV₂ : pullback jU f₀ ⟶ G₀.cover.left := pullback.snd jU f₀
      let a' : W ⟶ pullback jU f₀ := a
      let b' : W ⟶ pullback jU f₀ := b
      have hab_f₂ : a' ≫ f₂ = b' ≫ f₂ := hab
      have hab' : (a' ≫ qV₂) ≫ f₀ = (b' ≫ qV₂) ≫ f₀ := by
        calc (a' ≫ qV₂) ≫ f₀ = a' ≫ (qV₂ ≫ f₀) := Category.assoc _ _ _
          _ = a' ≫ (f₂ ≫ jU) := by rw [pullback.condition]
          _ = (a' ≫ f₂) ≫ jU := (Category.assoc _ _ _).symm
          _ = (b' ≫ f₂) ≫ jU := by rw [hab_f₂]
          _ = b' ≫ (f₂ ≫ jU) := Category.assoc _ _ _
          _ = b' ≫ (qV₂ ≫ f₀) := by rw [pullback.condition]
          _ = (b' ≫ qV₂) ≫ f₀ := (Category.assoc _ _ _).symm
      obtain ⟨h, hw₀, hmem⟩ := G₀.exists_mem_agreeLocus (a' ≫ qV₂) (b' ≫ qV₂) hab' w
      have hfst_h : restrictCoverAct jU G₀ h ≫ f₂ = f₂ := restrictCoverAct_fst jU G₀ h
      have hsnd_h : restrictCoverAct jU G₀ h ≫ qV₂ = qV₂ ≫ G₀.act h := restrictCoverAct_snd jU G₀ h
      have hw : (a' ≫ restrictCoverAct jU G₀ h) ≫ f₂ = b' ≫ f₂ := by
        rw [Category.assoc, hfst_h, hab_f₂]
      refine ⟨h, hw, ?_⟩
      let U₀ := Scheme.Hom.agreeLocus f₀ ((a' ≫ qV₂) ≫ G₀.act h) (b' ≫ qV₂) hw₀
      have hcomp_U₀ : U₀.ι ≫ (a' ≫ restrictCoverAct jU G₀ h) = U₀.ι ≫ b' := by
        apply pullback.hom_ext
        · change (U₀.ι ≫ (a' ≫ restrictCoverAct jU G₀ h)) ≫ f₂ = (U₀.ι ≫ b') ≫ f₂
          rw [Category.assoc, hw, Category.assoc]
        · change (U₀.ι ≫ (a' ≫ restrictCoverAct jU G₀ h)) ≫ qV₂ = (U₀.ι ≫ b') ≫ qV₂
          calc (U₀.ι ≫ (a' ≫ restrictCoverAct jU G₀ h)) ≫ qV₂
              = U₀.ι ≫ (a' ≫ (restrictCoverAct jU G₀ h ≫ qV₂)) := by rw [Category.assoc, Category.assoc]
            _ = U₀.ι ≫ ((a' ≫ qV₂) ≫ G₀.act h) := by rw [hsnd_h, Category.assoc]
            _ = U₀.ι ≫ (b' ≫ qV₂) := Scheme.Hom.agreeLocus_ι_comp f₀ _ _ hw₀
            _ = (U₀.ι ≫ b') ≫ qV₂ := (Category.assoc _ _ _).symm
      exact Scheme.Hom.mem_agreeLocus_of_comp_eq f₂ (a' ≫ restrictCoverAct jU G₀ h) b' hw U₀.ι hcomp_U₀ ⟨w, hmem⟩
    eq_of_comp_eq := fun {V} _ c h₁ h₂ hc => by
      let f₀ : G₀.cover.left ⟶ X := G₀.cover.hom
      let qV₂ : pullback jU f₀ ⟶ G₀.cover.left := pullback.snd jU f₀
      let c' : V ⟶ pullback jU f₀ := c
      have hsnd₁ : restrictCoverAct jU G₀ h₁ ≫ qV₂ = qV₂ ≫ G₀.act h₁ := restrictCoverAct_snd jU G₀ h₁
      have hsnd₂ : restrictCoverAct jU G₀ h₂ ≫ qV₂ = qV₂ ≫ G₀.act h₂ := restrictCoverAct_snd jU G₀ h₂
      have hc' : c' ≫ restrictCoverAct jU G₀ h₁ = c' ≫ restrictCoverAct jU G₀ h₂ := hc
      have h' : (c' ≫ qV₂) ≫ G₀.act h₁ = (c' ≫ qV₂) ≫ G₀.act h₂ := by
        calc (c' ≫ qV₂) ≫ G₀.act h₁ = c' ≫ (qV₂ ≫ G₀.act h₁) := Category.assoc _ _ _
          _ = c' ≫ (restrictCoverAct jU G₀ h₁ ≫ qV₂) := by rw [hsnd₁]
          _ = (c' ≫ restrictCoverAct jU G₀ h₁) ≫ qV₂ := (Category.assoc _ _ _).symm
          _ = (c' ≫ restrictCoverAct jU G₀ h₂) ≫ qV₂ := by rw [hc']
          _ = c' ≫ (restrictCoverAct jU G₀ h₂ ≫ qV₂) := Category.assoc _ _ _
          _ = c' ≫ (qV₂ ≫ G₀.act h₂) := by rw [hsnd₂]
          _ = (c' ≫ qV₂) ≫ G₀.act h₂ := (Category.assoc _ _ _).symm
      exact G₀.eq_of_comp_eq (c' ≫ qV₂) h' }

private def pullbackComposeIso {U X V W : Scheme.{0}} (jU : U ⟶ X) (f₀ : V ⟶ X) (gW : W ⟶ U) :
    pullback gW (pullback.fst jU f₀) ≅ pullback (gW ≫ jU) f₀ := by
  let f₂ : pullback jU f₀ ⟶ U := pullback.fst jU f₀
  let qV₂ : pullback jU f₀ ⟶ V := pullback.snd jU f₀
  let hom_m : pullback gW f₂ ⟶ pullback (gW ≫ jU) f₀ :=
    pullback.lift (pullback.fst gW f₂) (pullback.snd gW f₂ ≫ qV₂) (by
      rw [← Category.assoc, pullback.condition, Category.assoc, pullback.condition, ← Category.assoc])
  let inv_m : pullback (gW ≫ jU) f₀ ⟶ pullback gW f₂ :=
    pullback.lift (pullback.fst (gW ≫ jU) f₀)
      (pullback.lift (pullback.fst (gW ≫ jU) f₀ ≫ gW) (pullback.snd (gW ≫ jU) f₀)
        (by rw [Category.assoc]; exact pullback.condition))
      (by rw [pullback.lift_fst])
  refine { hom := hom_m, inv := inv_m, hom_inv_id := ?_, inv_hom_id := ?_ }
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst, pullback.condition]
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.id_comp]

/-- Pulling back a descent sheaf along an open immersion `jU : U ⟶ X` coincides with the descent
sheaf along the restricted Galois covering `restrictEtaleGaloisCovering jU G₀`. -/
def inverseImageDescentSheafRestrictIso {U X : Scheme.{0}} (jU : U ⟶ X) [IsOpenImmersion jU]
    [Nonempty U] {H : Type} [Group H] (G₀ : EtaleGaloisCovering X H) [IsFinite G₀.cover.hom]
    [IsIntegral G₀.cover.left]
    {N : Type 1} [AddCommGroup N] [Module (ZMod 3) N]
    (ρ : Representation (ZMod 3) H N) :
    (etaleModuleInverseImage.{0, 0} (ZMod 3) jU).obj (descentSheafMod3 G₀ N ρ) ≅
      descentSheafMod3 (restrictEtaleGaloisCovering jU G₀) N ρ := by
  let f₀ : G₀.cover.left ⟶ X := G₀.cover.hom
  let G₂ := restrictEtaleGaloisCovering jU G₀
  let qV₂ : pullback jU f₀ ⟶ G₀.cover.left := pullback.snd jU f₀
  let eRestr : (etaleModuleInverseImage.{0, 0} (ZMod 3) jU).obj (descentSheafMod3 G₀ N ρ) ≅
      (etaleModuleRestriction.{0, 0} (ZMod 3) jU).obj (descentSheafMod3 G₀ N ρ) :=
    (etaleModuleInverseImageRestrictionIso.{0, 0} (ZMod 3) jU).app _
  let pbIso (W : U.Etale) :
      G₂.fiberProd W ≅ G₀.fiberProd ((Scheme.Etale.smallEtaleCompose jU).obj W) :=
    pullbackComposeIso jU f₀ W.hom
  have hpb_act : ∀ (W : U.Etale) (h : H),
      G₂.pullbackAct W h ≫ (pbIso W).hom =
        (pbIso W).hom ≫ G₀.pullbackAct ((Scheme.Etale.smallEtaleCompose jU).obj W) h := by
    intro W h
    let a₂ : pullback jU f₀ ⟶ pullback jU f₀ := restrictCoverAct jU G₀ h
    have hact_q : a₂ ≫ qV₂ = qV₂ ≫ G₀.act h := restrictCoverAct_snd jU G₀ h
    let p1 : G₂.fiberProd W ⟶ W.left := pullback.fst _ _
    let p2 : G₂.fiberProd W ⟶ pullback jU f₀ := pullback.snd _ _
    let q1 : G₀.fiberProd ((Scheme.Etale.smallEtaleCompose jU).obj W) ⟶ W.left := pullback.fst _ _
    let q2 : G₀.fiberProd ((Scheme.Etale.smallEtaleCompose jU).obj W) ⟶ G₀.cover.left := pullback.snd _ _
    have hfst_iso : (pbIso W).hom ≫ q1 = p1 := pullback.lift_fst _ _ _
    have hsnd_iso : (pbIso W).hom ≫ q2 = p2 ≫ qV₂ := pullback.lift_snd _ _ _
    have hG₂_fst : G₂.pullbackAct W h ≫ p1 = p1 := G₂.pullbackAct_fst W h
    have hG₂_snd : G₂.pullbackAct W h ≫ p2 = p2 ≫ a₂ := G₂.pullbackAct_snd W h
    have hG₀_fst : G₀.pullbackAct _ h ≫ q1 = q1 := G₀.pullbackAct_fst _ h
    have hG₀_snd : G₀.pullbackAct _ h ≫ q2 = q2 ≫ G₀.act h := G₀.pullbackAct_snd _ h
    apply pullback.hom_ext
    · change (G₂.pullbackAct W h ≫ (pbIso W).hom) ≫ q1 = ((pbIso W).hom ≫ G₀.pullbackAct _ h) ≫ q1
      rw [Category.assoc, hfst_iso, hG₂_fst, Category.assoc, hG₀_fst, hfst_iso]
    · change (G₂.pullbackAct W h ≫ (pbIso W).hom) ≫ q2 = ((pbIso W).hom ≫ G₀.pullbackAct _ h) ≫ q2
      calc (G₂.pullbackAct W h ≫ (pbIso W).hom) ≫ q2
          = G₂.pullbackAct W h ≫ ((pbIso W).hom ≫ q2) := Category.assoc _ _ _
        _ = G₂.pullbackAct W h ≫ (p2 ≫ qV₂) := by rw [hsnd_iso]
        _ = (G₂.pullbackAct W h ≫ p2) ≫ qV₂ := (Category.assoc _ _ _).symm
        _ = (p2 ≫ a₂) ≫ qV₂ := by rw [hG₂_snd]
        _ = p2 ≫ (a₂ ≫ qV₂) := Category.assoc _ _ _
        _ = p2 ≫ (qV₂ ≫ G₀.act h) := by rw [hact_q]
        _ = (p2 ≫ qV₂) ≫ G₀.act h := (Category.assoc _ _ _).symm
        _ = ((pbIso W).hom ≫ q2) ≫ G₀.act h := by rw [hsnd_iso]
        _ = (pbIso W).hom ≫ (q2 ≫ G₀.act h) := Category.assoc _ _ _
        _ = (pbIso W).hom ≫ (G₀.pullbackAct _ h ≫ q2) := by rw [hG₀_snd]
        _ = ((pbIso W).hom ≫ G₀.pullbackAct _ h) ≫ q2 := (Category.assoc _ _ _).symm
  have hpb_nat : ∀ {W₁ W₂ : U.Etale} (g : W₁ ⟶ W₂),
      G₂.pullbackMap g ≫ (pbIso W₂).hom =
        (pbIso W₁).hom ≫ G₀.pullbackMap ((Scheme.Etale.smallEtaleCompose jU).map g) := by
    intro W₁ W₂ g
    let p1 : G₂.fiberProd W₁ ⟶ W₁.left := pullback.fst _ _
    let p2 : G₂.fiberProd W₁ ⟶ pullback jU f₀ := pullback.snd _ _
    let p1' : G₂.fiberProd W₂ ⟶ W₂.left := pullback.fst _ _
    let p2' : G₂.fiberProd W₂ ⟶ pullback jU f₀ := pullback.snd _ _
    let q1 : G₀.fiberProd ((Scheme.Etale.smallEtaleCompose jU).obj W₁) ⟶ W₁.left := pullback.fst _ _
    let q2 : G₀.fiberProd ((Scheme.Etale.smallEtaleCompose jU).obj W₁) ⟶ G₀.cover.left := pullback.snd _ _
    let q1' : G₀.fiberProd ((Scheme.Etale.smallEtaleCompose jU).obj W₂) ⟶ W₂.left := pullback.fst _ _
    let q2' : G₀.fiberProd ((Scheme.Etale.smallEtaleCompose jU).obj W₂) ⟶ G₀.cover.left := pullback.snd _ _
    have hfst1 : (pbIso W₁).hom ≫ q1 = p1 := pullback.lift_fst _ _ _
    have hsnd1 : (pbIso W₁).hom ≫ q2 = p2 ≫ qV₂ := pullback.lift_snd _ _ _
    have hfst2 : (pbIso W₂).hom ≫ q1' = p1' := pullback.lift_fst _ _ _
    have hsnd2 : (pbIso W₂).hom ≫ q2' = p2' ≫ qV₂ := pullback.lift_snd _ _ _
    have hmap₂_fst : G₂.pullbackMap g ≫ p1' = p1 ≫ g.left := G₂.pullbackMap_fst g
    have hmap₂_snd : G₂.pullbackMap g ≫ p2' = p2 := G₂.pullbackMap_snd g
    have hmap₀_fst : G₀.pullbackMap ((Scheme.Etale.smallEtaleCompose jU).map g) ≫ q1' = q1 ≫ g.left :=
      G₀.pullbackMap_fst _
    have hmap₀_snd : G₀.pullbackMap ((Scheme.Etale.smallEtaleCompose jU).map g) ≫ q2' = q2 :=
      G₀.pullbackMap_snd _
    apply pullback.hom_ext
    · change (G₂.pullbackMap g ≫ (pbIso W₂).hom) ≫ q1' =
        ((pbIso W₁).hom ≫ G₀.pullbackMap ((Scheme.Etale.smallEtaleCompose jU).map g)) ≫ q1'
      rw [Category.assoc, hfst2, hmap₂_fst, Category.assoc, hmap₀_fst, ← Category.assoc, hfst1]
    · change (G₂.pullbackMap g ≫ (pbIso W₂).hom) ≫ q2' =
        ((pbIso W₁).hom ≫ G₀.pullbackMap ((Scheme.Etale.smallEtaleCompose jU).map g)) ≫ q2'
      rw [Category.assoc, hsnd2, ← Category.assoc, hmap₂_snd, Category.assoc, hmap₀_snd, hsnd1]
  have hpb_act_inv : ∀ (W : U.Etale) (h : H),
      G₀.pullbackAct ((Scheme.Etale.smallEtaleCompose jU).obj W) h ≫ (pbIso W).inv =
        (pbIso W).inv ≫ G₂.pullbackAct W h := fun W h => by
    calc G₀.pullbackAct _ h ≫ (pbIso W).inv
        = ((pbIso W).inv ≫ (pbIso W).hom) ≫ G₀.pullbackAct _ h ≫ (pbIso W).inv := by
            rw [(pbIso W).inv_hom_id, Category.id_comp]
      _ = (pbIso W).inv ≫ ((pbIso W).hom ≫ G₀.pullbackAct _ h) ≫ (pbIso W).inv := by
            simp only [Category.assoc]
      _ = (pbIso W).inv ≫ (G₂.pullbackAct W h ≫ (pbIso W).hom) ≫ (pbIso W).inv := by
            rw [← hpb_act W h]
      _ = (pbIso W).inv ≫ G₂.pullbackAct W h := by
            rw [Category.assoc, (pbIso W).hom_inv_id, Category.comp_id]
  let ePre : ((etaleModuleRestriction.{0, 0} (ZMod 3) jU).obj (descentSheafMod3 G₀ N ρ)).obj ≅
      (descentSheafMod3 G₂ N ρ).obj :=
    NatIso.ofComponents (fun W =>
      LinearEquiv.toModuleIso
        { toFun := fun f =>
            ⟨f.1.comap (pbIso W.unop).hom.base.hom, fun h z => by
              change f.1 ((pbIso W.unop).hom.base ((G₂.pullbackAct W.unop h).base z)) =
                ρ h (f.1 ((pbIso W.unop).hom.base z))
              rw [← Scheme.Hom.comp_apply, hpb_act, Scheme.Hom.comp_apply]
              exact f.2 h _⟩
          invFun := fun g =>
            ⟨g.1.comap (pbIso W.unop).inv.base.hom, fun h z => by
              change g.1 ((pbIso W.unop).inv.base ((G₀.pullbackAct _ h).base z)) =
                ρ h (g.1 ((pbIso W.unop).inv.base z))
              rw [← Scheme.Hom.comp_apply, hpb_act_inv, Scheme.Hom.comp_apply]
              exact g.2 h _⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun f => Subtype.ext (LocallyConstant.ext fun z => by
            change f.1 (((pbIso W.unop).inv ≫ (pbIso W.unop).hom).base z) = f.1 z
            rw [(pbIso W.unop).inv_hom_id]; rfl)
          right_inv := fun g => Subtype.ext (LocallyConstant.ext fun z => by
            change g.1 (((pbIso W.unop).hom ≫ (pbIso W.unop).inv).base z) = g.1 z
            rw [(pbIso W.unop).hom_inv_id]; rfl) })
      (fun {W₁ W₂} g => by
        apply ModuleCat.hom_ext; refine LinearMap.ext fun f => Subtype.ext (LocallyConstant.ext fun z => ?_)
        change f.1 ((G₀.pullbackMap ((Scheme.Etale.smallEtaleCompose jU).map g.unop)).base
          ((pbIso W₂.unop).hom.base z)) =
          f.1 ((pbIso W₁.unop).hom.base ((G₂.pullbackMap g.unop).base z))
        rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hpb_nat])
  exact eRestr ≪≫ (fullyFaithfulSheafToPresheaf _ _).preimageIso ePre

/-- Inflation of a descent sheaf along an equivariant morphism `q : G₁.cover.left ⟶ G₂.cover.left`
between Galois coverings over `U`. -/
def descentSheafPullbackCoverIso {U : Scheme.{0}}
    {H₁ H₂ : Type} [Group H₁] [Group H₂]
    (G₁ : EtaleGaloisCovering U H₁) (G₂ : EtaleGaloisCovering U H₂)
    (q : G₁.cover.left ⟶ G₂.cover.left) (hq : q ≫ G₂.cover.hom = G₁.cover.hom)
    (π : H₁ →* H₂) (hπ : ∀ h : H₁, G₁.act h ≫ q = q ≫ G₂.act (π h))
    {N : Type 1} [AddCommGroup N] [Module (ZMod 3) N]
    (ρ₂ : Representation (ZMod 3) H₂ N) :
    descentSheafMod3 G₂ N ρ₂ ≅ descentSheafMod3 G₁ N (ρ₂.comp π) := by
  let pbQ (W : U.Etale) : pullback W.hom G₁.cover.hom ⟶ pullback W.hom G₂.cover.hom :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ q)
      (by rw [Category.assoc, hq, pullback.condition])
  have hpbQ_act : ∀ (W : U.Etale) (h : H₁),
      G₁.pullbackAct W h ≫ pbQ W = pbQ W ≫ G₂.pullbackAct W (π h) := by
    intro W h
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, G₁.pullbackAct_fst, Category.assoc, G₂.pullbackAct_fst, pullback.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, G₁.pullbackAct_snd_assoc, Category.assoc, G₂.pullbackAct_snd,
        reassoc_of% (pullback.lift_snd _ _ _), hπ h, Category.assoc]
  have hpbQ_nat : ∀ {W₁ W₂ : U.Etale} (g : W₁ ⟶ W₂),
      G₁.pullbackMap g ≫ pbQ W₂ = pbQ W₁ ≫ G₂.pullbackMap g := by
    intro W₁ W₂ g
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, G₁.pullbackMap_fst, Category.assoc, G₂.pullbackMap_fst,
        pullback.lift_fst_assoc]
    · rw [Category.assoc, pullback.lift_snd, G₁.pullbackMap_snd_assoc, Category.assoc, G₂.pullbackMap_snd,
        pullback.lift_snd]
  let φ : descentSheafMod3 G₂ N ρ₂ ⟶ descentSheafMod3 G₁ N (ρ₂.comp π) :=
    ObjectProperty.homMk
      { app := fun W => ModuleCat.ofHom
          { toFun := fun f =>
              ⟨f.1.comap (pbQ W.unop).base.hom, fun h z => by
                change f.1 ((pbQ W.unop).base ((G₁.pullbackAct W.unop h).base z)) =
                  ρ₂ (π h) (f.1 ((pbQ W.unop).base z))
                rw [← Scheme.Hom.comp_apply, hpbQ_act, Scheme.Hom.comp_apply]
                exact f.2 (π h) _⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        naturality := fun {W₁ W₂} g => by
          apply ModuleCat.hom_ext; refine LinearMap.ext fun f => Subtype.ext (LocallyConstant.ext fun z => ?_)
          change f.1 ((G₂.pullbackMap g.unop).base ((pbQ W₂.unop).base z)) =
            f.1 ((pbQ W₁.unop).base ((G₁.pullbackMap g.unop).base z))
          rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hpbQ_nat] }
  let qEt : G₁.cover ⟶ G₂.cover := MorphismProperty.Over.homMk q hq
  have hbij_T : ∀ T : Over G₁.cover, Function.Bijective (φ.hom.app (op T.left)) := fun T => by
    let T₂ : Over G₂.cover := Over.mk (T.hom ≫ qEt)
    have hgraph : G₁.graph T ≫ pbQ T.left = G₂.graph T₂ := by
      let fT : T.left.left ⟶ U := T.left.hom
      let f₁ : G₁.cover.left ⟶ U := G₁.cover.hom
      let f₂ : G₂.cover.left ⟶ U := G₂.cover.hom
      let p1 : pullback fT f₁ ⟶ T.left.left := pullback.fst fT f₁
      let p2 : pullback fT f₁ ⟶ G₁.cover.left := pullback.snd fT f₁
      let r1 : pullback fT f₂ ⟶ T.left.left := pullback.fst fT f₂
      let r2 : pullback fT f₂ ⟶ G₂.cover.left := pullback.snd fT f₂
      have h1f : G₁.graph T ≫ p1 = 𝟙 T.left.left := G₁.graph_fst T
      have h1s : G₁.graph T ≫ p2 = T.hom.left := G₁.graph_snd T
      have h2f : G₂.graph T₂ ≫ r1 = 𝟙 T.left.left := G₂.graph_fst T₂
      have h2s : G₂.graph T₂ ≫ r2 = T.hom.left ≫ q := G₂.graph_snd T₂
      have hqf : pbQ T.left ≫ r1 = p1 := pullback.lift_fst _ _ _
      have hqs : pbQ T.left ≫ r2 = p2 ≫ q := pullback.lift_snd _ _ _
      apply pullback.hom_ext
      · change (G₁.graph T ≫ pbQ T.left) ≫ r1 = G₂.graph T₂ ≫ r1
        rw [Category.assoc, hqf, h1f, h2f]
      · change (G₁.graph T ≫ pbQ T.left) ≫ r2 = G₂.graph T₂ ≫ r2
        rw [Category.assoc, hqs, ← Category.assoc, h1s, h2s]
    have hcomp : G₁.restrictGraph.{0, 0, 0, 1} (ZMod 3) N (ρ₂.comp π) T ∘ (φ.hom.app (op T.left)).hom =
        G₂.restrictGraph.{0, 0, 0, 1} (ZMod 3) N ρ₂ T₂ := by
      funext f; refine LocallyConstant.ext fun y => ?_
      change f.1 ((pbQ T.left).base ((G₁.graph T).base y)) = f.1 ((G₂.graph T₂).base y)
      rw [← Scheme.Hom.comp_apply, hgraph]
    exact (Function.Bijective.of_comp_iff'
      (G₁.bijective_restrictGraph.{0, 0, 0, 1} (ZMod 3) N (ρ₂.comp π) T) _).mp
      (hcomp ▸ G₂.bijective_restrictGraph.{0, 0, 0, 1} (ZMod 3) N ρ₂ T₂)
  have hIsoOver : IsIso (((U.smallEtaleTopology.overPullback (ModuleCat.{1} (ZMod 3)) G₁.cover).map φ)) := by
    have : ∀ T : (Over G₁.cover)ᵒᵖ,
        IsIso (((sheafToPresheaf (U.smallEtaleTopology.over G₁.cover) (ModuleCat.{1} (ZMod 3))).map
          ((U.smallEtaleTopology.overPullback (ModuleCat.{1} (ZMod 3)) G₁.cover).map φ)).app T) :=
      fun T => (ConcreteCategory.isIso_iff_bijective _).mpr (hbij_T T.unop)
    have : IsIso ((sheafToPresheaf (U.smallEtaleTopology.over G₁.cover) (ModuleCat.{1} (ZMod 3))).map
        ((U.smallEtaleTopology.overPullback (ModuleCat.{1} (ZMod 3)) G₁.cover).map φ)) :=
      NatIso.isIso_of_isIso_app _
    exact isIso_of_reflects_iso _ (sheafToPresheaf _ _)
  let eDom := G₁.trivialization.{0, 0, 0, 1} (ZMod 3) N (ρ₂.comp π) ≪≫
    (@asIso _ _ _ _ _ hIsoOver).symm
  have hIsoApp : IsIso (φ.hom.app (op G₁.cover)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (hbij_T (Over.mk (𝟙 G₁.cover)))
  have hIsoφ : IsIso φ :=
    isIso_of_trivialization_of_isIso_app_cover G₁ eDom
      (G₁.trivialization.{0, 0, 0, 1} (ZMod 3) N (ρ₂.comp π)) φ hIsoApp
  exact @asIso _ _ _ _ φ hIsoφ

/-- Any `U`-morphism between Galois coverings `G₁.cover.left ⟶ G₂.cover.left` (`G₁.cover.left`
integral, `G₂.cover.hom` finite) induces a covariant group homomorphism `π : H₁ →* H₂`. -/
lemma groupHom_of_cover_hom {U : Scheme.{0}}
    {H₁ H₂ : Type} [Group H₁] [Group H₂]
    (G₁ : EtaleGaloisCovering U H₁) [IsIntegral G₁.cover.left]
    (G₂ : EtaleGaloisCovering U H₂) [IsFinite G₂.cover.hom]
    (q : G₁.cover.left ⟶ G₂.cover.left) (hq : q ≫ G₂.cover.hom = G₁.cover.hom) :
    ∃ π : H₁ →* H₂, ∀ h : H₁, G₁.act h ≫ q = q ≫ G₂.act (π h) := by
  have hNE : Nonempty G₁.cover.left := G₁.irreducibleSpace.toNonempty
  have hex : ∀ h : H₁, ∃ h₂ : H₂, G₁.act h ≫ q = q ≫ G₂.act h₂ := fun h => by
    have hab : q ≫ G₂.cover.hom = (G₁.act h ≫ q) ≫ G₂.cover.hom := by
      rw [Category.assoc, hq, G₁.act_comp_hom]
    obtain ⟨h₂, hw, hmem⟩ := G₂.exists_mem_agreeLocus q (G₁.act h ≫ q) hab (Classical.arbitrary _)
    let O := Scheme.Hom.agreeLocus G₂.cover.hom (q ≫ G₂.act h₂) (G₁.act h ≫ q) hw
    have : IsDominant O.ι := ⟨by
      change Dense (Set.range O.ι.base)
      rw [Scheme.Opens.range_ι]
      exact O.isOpen.dense ⟨_, hmem⟩⟩
    have : IsSeparated G₂.cover.hom := inferInstance
    have heq : q ≫ G₂.act h₂ = G₁.act h ≫ q :=
      ext_of_isDominant_of_isSeparated G₂.cover.hom hw O.ι
        (Scheme.Hom.agreeLocus_ι_comp G₂.cover.hom _ _ hw)
    exact ⟨h₂, heq.symm⟩
  choose π hπ using hex
  refine ⟨{
    toFun := π
    map_one' := by
      apply G₂.eq_of_comp_eq q
      rw [← hπ 1, G₁.act_one, Category.id_comp, G₂.act_one, Category.comp_id]
    map_mul' := fun a b => by
      apply G₂.eq_of_comp_eq q
      calc q ≫ G₂.act (π (a * b)) = G₁.act (a * b) ≫ q := (hπ (a * b)).symm
        _ = G₁.act b ≫ G₁.act a ≫ q := by rw [G₁.act_mul, Category.assoc]
        _ = G₁.act b ≫ q ≫ G₂.act (π a) := by rw [hπ a]
        _ = (q ≫ G₂.act (π b)) ≫ G₂.act (π a) := by rw [← Category.assoc, hπ b]
        _ = q ≫ G₂.act (π a * π b) := by rw [Category.assoc, G₂.act_mul] }, hπ⟩

/-- Any two connected finite étale Galois coverings of a geometrically unibranch integral scheme `U`
are dominated by a common connected finite étale Galois covering `G : EtaleGaloisCovering U H`. -/
lemma exists_common_galois_cover {U : Scheme.{0}} [IsIntegral U]
    (hU : IsGeometricallyUnibranch U)
    {H₁ H₂ : Type} [Group H₁] [Group H₂]
    (G₁ : EtaleGaloisCovering U H₁) [IsFinite G₁.cover.hom] [ConnectedSpace G₁.cover.left]
    (G₂ : EtaleGaloisCovering U H₂) [IsFinite G₂.cover.hom] [ConnectedSpace G₂.cover.left] :
    ∃ (H : Type) (_ : Group H) (_ : Fintype H)
      (G : EtaleGaloisCovering U H) (_ : IsFinite G.cover.hom) (_ : ConnectedSpace G.cover.left)
      (q₁ : G.cover.left ⟶ G₁.cover.left) (_ : q₁ ≫ G₁.cover.hom = G.cover.hom)
      (π₁ : H →* H₁) (q₂ : G.cover.left ⟶ G₂.cover.left) (_ : q₂ ≫ G₂.cover.hom = G.cover.hom)
      (π₂ : H →* H₂),
      (∀ h : H, G.act h ≫ q₁ = q₁ ≫ G₁.act (π₁ h)) ∧
      (∀ h : H, G.act h ≫ q₂ = q₂ ≫ G₂.act (π₂ h)) := by
  have : Etale G₁.cover.hom := G₁.cover.prop
  have : Etale G₂.cover.hom := G₂.cover.prop
  let Y₁ : FiniteEtaleOver U := MorphismProperty.Over.mk ⊤ G₁.cover.hom ⟨inferInstance, inferInstance⟩
  let Y₂ : FiniteEtaleOver U := MorphismProperty.Over.mk ⊤ G₂.cover.hom ⟨inferInstance, inferInstance⟩
  let P₁₂ : Scheme.{0} := pullback Y₁.hom Y₂.hom
  have hNE_pb : Nonempty P₁₂ := by
    obtain ⟨v₁, hv₁⟩ := G₁.surjective (Classical.arbitrary U)
    obtain ⟨v₂, hv₂⟩ := G₂.surjective (Classical.arbitrary U)
    obtain ⟨w, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := Y₁.hom) (g := Y₂.hom) v₁ v₂ (hv₁.trans hv₂.symm)
    exact ⟨w⟩
  let w : P₁₂ := Classical.arbitrary P₁₂
  let x : GeometricPoint U :=
    (P₁₂.algClosedPoint w).map (pullback.fst Y₁.hom Y₂.hom ≫ Y₁.hom)
  let p₁ : (finiteEtaleFiberFintypeFunctor U x).obj Y₁ :=
    fiberPointOfComp w (pullback.fst Y₁.hom Y₂.hom)
  let p₂ : (finiteEtaleFiberFintypeFunctor U x).obj Y₂ :=
    (⟨(P₁₂.algClosedPoint w).hom ≫ pullback.snd Y₁.hom Y₂.hom, by
      change ((P₁₂.algClosedPoint w).hom ≫ pullback.snd Y₁.hom Y₂.hom) ≫ Y₂.hom =
        (P₁₂.algClosedPoint w).hom ≫ pullback.fst Y₁.hom Y₂.hom ≫ Y₁.hom
      rw [Category.assoc, ← pullback.condition]⟩ : finiteEtaleFiber x Y₂)
  obtain ⟨A₁obj, f₁, a₁, hA₁gal, -⟩ := CategoryTheory.PreGaloisCategory.exists_hom_from_galois_of_fiber
    (finiteEtaleFiberFintypeFunctor U x) Y₁ p₁
  obtain ⟨A₂obj, f₂, a₂, hA₂gal, -⟩ := CategoryTheory.PreGaloisCategory.exists_hom_from_galois_of_fiber
    (finiteEtaleFiberFintypeFunctor U x) Y₂ p₂
  let A₁ : PointedGaloisCover x := ⟨A₁obj, a₁, hA₁gal⟩
  let A₂ : PointedGaloisCover x := ⟨A₂obj, a₂, hA₂gal⟩
  let A : PointedGaloisCover x := IsCofiltered.min A₁ A₂
  let q₁m : A.obj ⟶ Y₁ := (IsCofiltered.minToLeft A₁ A₂).val ≫ f₁
  let q₂m : A.obj ⟶ Y₂ := (IsCofiltered.minToRight A₁ A₂).val ≫ f₂
  let G₀ := A.etaleGaloisCovering hU
  have : Finite (Aut A.obj) := inferInstance
  let e : Shrink.{0} (Aut A.obj) ≃* Aut A.obj := Shrink.mulEquiv
  have : Fintype (Shrink.{0} (Aut A.obj)) := Fintype.ofFinite _
  let G := G₀.comapMulEquiv e
  have hG_fin : IsFinite G.cover.hom := inferInstanceAs (IsFinite A.obj.hom)
  have hG_conn : ConnectedSpace G.cover.left := A.connectedSpace
  have hA_int : IsIntegral A.obj.left := by
    let fA : A.obj.left ⟶ U := A.obj.hom
    have : Etale fA := A.obj.prop.2
    have : IrreducibleSpace A.obj.left := G₀.irreducibleSpace
    have : IsReduced A.obj.left := isReduced_of_etale fA
    exact isIntegral_of_irreducibleSpace_of_isReduced A.obj.left
  have hG_int : IsIntegral G.cover.left := hA_int
  let q₁ : G.cover.left ⟶ G₁.cover.left := q₁m.left
  let q₂ : G.cover.left ⟶ G₂.cover.left := q₂m.left
  have hq₁ : q₁ ≫ G₁.cover.hom = G.cover.hom := MorphismProperty.Over.w q₁m
  have hq₂ : q₂ ≫ G₂.cover.hom = G.cover.hom := MorphismProperty.Over.w q₂m
  obtain ⟨π₁, hπ₁⟩ := groupHom_of_cover_hom G G₁ q₁ hq₁
  obtain ⟨π₂, hπ₂⟩ := groupHom_of_cover_hom G G₂ q₂ hq₂
  exact ⟨Shrink.{0} (Aut A.obj), inferInstance, inferInstance, G, hG_fin, hG_conn,
    q₁, hq₁, π₁, q₂, hq₂, π₂, hπ₁, hπ₂⟩

/-- The complement of any nonempty open subscheme `jU : U ⟶ X` of a smooth proper curve `X`
is finite and consists of closed points. -/
lemma exists_boundary_finset_open_curve
    {K : Type} [Field K] [PerfectField K]
    {X U : Scheme.{0}} (gX : X ⟶ Spec (.of K)) [IsCurve K gX] [Smooth gX] [IsProper gX]
    (jU : U ⟶ X) [IsOpenImmersion jU] [Nonempty U] :
    ((Set.range jU.base)ᶜ).Finite ∧
    ∀ x : X, x ∉ Set.range jU.base → IsClosed ({x} : Set X) := by
  let fU : U ⟶ Spec (.of K) := jU ≫ gX
  have : IsCurve K fU := isCurve_of_open_immersion gX jU rfl
  have : Smooth fU := inferInstance
  have : IsIntegral X := IsCurve.toIsVariety.toIsIntegral (k := K) (f := gX)
  have : IsIntegral U := isIntegral_of_isOpenImmersion jU
  have : ConnectedSpace ((𝟭 Scheme).obj U) := inferInstance
  obtain ⟨C⟩ := nonempty_coverCompactification K fU gX jU rfl (𝟙 U)
  have hC_fb_surj : Function.Surjective C.fb.base := by
    have hdenseU : Dense (Set.range jU.base) :=
      jU.isOpenEmbedding.isOpen_range.dense ⟨jU.base (Classical.arbitrary U), ⟨_, rfl⟩⟩
    have hdense_fb : Dense (Set.range C.fb.base) := hdenseU.mono (by
      rintro _ ⟨u, rfl⟩
      refine ⟨C.j.base u, ?_⟩
      rw [← Scheme.Hom.comp_apply, C.w, Category.id_comp])
    have hcl_eq : Set.range C.fb.base = Set.univ := by
      rw [← C.fb.isClosedMap.isClosed_range.closure_eq]
      exact hdense_fb.closure_eq
    intro x
    exact (Set.ext_iff.mp hcl_eq x).mpr (Set.mem_univ x)
  have hrange_eq : (Set.range jU.base)ᶜ = C.fb.base '' (Set.range C.j.base)ᶜ := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := hC_fb_surj x
      refine ⟨y, fun hyr => hx ?_, hy⟩
      obtain ⟨u, rfl⟩ := hyr
      rw [← hy, ← Scheme.Hom.comp_apply, C.w, Category.id_comp]
      exact ⟨u, rfl⟩
    · rintro ⟨y, hy, rfl⟩ hx
      obtain ⟨u, hu⟩ := hx
      obtain ⟨z, hz1, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := C.fb) (g := jU) y u hu.symm
      have hpb : IsPullback C.j (𝟙 U) C.fb jU := C.isPullback
      let e := hpb.isoPullback
      have hy_mem : y ∈ Set.range C.j.base := by
        refine ⟨e.inv.base z, ?_⟩
        have hcomp : e.inv ≫ C.j = pullback.fst C.fb jU := by
          rw [IsPullback.isoPullback_inv_fst]
        rw [← Scheme.Hom.comp_apply, hcomp, hz1]
      exact hy hy_mem
  refine ⟨hrange_eq ▸ C.finite_compl.image C.fb.base, fun x hx => ?_⟩
  have hx' : x ∈ (Set.range jU.base)ᶜ := hx
  rw [hrange_eq] at hx'
  obtain ⟨y, hy, rfl⟩ := hx'
  have hcl_y : IsClosed ({y} : Set C.Vb) := C.isClosed_compl y hy
  have himg : C.fb.base '' ({y} : Set C.Vb) = {C.fb.base y} := Set.image_singleton
  rw [← himg]
  exact C.fb.isClosedMap _ hcl_y

/-- Restricting a smooth projective compactification `C₀` of `G₀` along a nonempty open immersion
`jU : U ⟶ X` preserves `Vb`, `q`, and `fb` definitionally! -/
def restrictCoverCompactification {K : Type} [Field K] [PerfectField K]
    {U X Xb : Scheme.{0}} (gX : Xb ⟶ Spec (.of K)) [IsCurve K gX] [IsProper gX]
    (jX : X ⟶ Xb) [IsOpenImmersion jX] (jU : U ⟶ X) [IsOpenImmersion jU] [Nonempty U]
    {H : Type} [Group H] (G₀ : EtaleGaloisCovering X H) [IsFinite G₀.cover.hom]
    [IsIntegral G₀.cover.left]
    (C₀ : CoverCompactification K gX jX G₀.cover.hom) :
    CoverCompactification K gX (jU ≫ jX) (restrictEtaleGaloisCovering jU G₀).cover.hom := by
  let f₀ : G₀.cover.left ⟶ X := G₀.cover.hom
  have : IsFinite f₀ := ‹IsFinite G₀.cover.hom›
  let V₂ : Scheme.{0} := pullback jU f₀
  let f₂ : V₂ ⟶ U := pullback.fst jU f₀
  let qV₂ : V₂ ⟶ G₀.cover.left := pullback.snd jU f₀
  have : IsFinite f₂ := inferInstance
  have : IsOpenImmersion qV₂ := inferInstance
  have : IsOpenImmersion C₀.j := C₀.isOpenImmersion
  have hqC : IsOpenImmersion (qV₂ ≫ C₀.j) := inferInstance
  have : IsCurve K C₀.q := C₀.isCurve
  have : Smooth C₀.q := C₀.smooth
  have : IsProper C₀.q := C₀.isProper
  have : IsFinite C₀.fb := C₀.isFinite
  have : IsIntegral C₀.Vb := IsCurve.toIsVariety.toIsIntegral (k := K) (f := C₀.q)
  have hIrr₂ : IrreducibleSpace V₂ := restrictEtaleGaloisCovering_irr jU G₀
  have hNE₂ : Nonempty V₂ := hIrr₂.toNonempty
  have : ConnectedSpace V₂ := hIrr₂.connectedSpace
  have hcond : f₂ ≫ jU = qV₂ ≫ f₀ := pullback.condition
  have hw : (qV₂ ≫ C₀.j) ≫ C₀.fb = f₂ ≫ (jU ≫ jX) := by
    calc (qV₂ ≫ C₀.j) ≫ C₀.fb = qV₂ ≫ (C₀.j ≫ C₀.fb) := Category.assoc _ _ _
      _ = qV₂ ≫ (f₀ ≫ jX) := by rw [C₀.w]
      _ = (qV₂ ≫ f₀) ≫ jX := (Category.assoc _ _ _).symm
      _ = (f₂ ≫ jU) ≫ jX := by rw [hcond]
      _ = f₂ ≫ (jU ≫ jX) := Category.assoc _ _ _
  have hpre : C₀.fb ⁻¹ᵁ (jU ≫ jX).opensRange = (qV₂ ≫ C₀.j).opensRange :=
    preimage_opensRange_eq_of_comp_eq K gX (jU ≫ jX) f₂ C₀.q (qV₂ ≫ C₀.j) C₀.fb hw C₀.hq
  have hpb : IsPullback (qV₂ ≫ C₀.j) f₂ C₀.fb (jU ≫ jX) :=
    (IsOpenImmersion.isPullback f₂ (qV₂ ≫ C₀.j) (jU ≫ jX) C₀.fb hw hpre).flip
  obtain ⟨hfin, hcl⟩ := exists_boundary_finset_open_curve C₀.q (qV₂ ≫ C₀.j)
  exact
    { Vb := C₀.Vb
      q := C₀.q
      j := qV₂ ≫ C₀.j
      isOpenImmersion := hqC
      fb := C₀.fb
      w := hw
      hq := C₀.hq
      isCurve := C₀.isCurve
      smooth := C₀.smooth
      isProper := C₀.isProper
      isFinite := C₀.isFinite
      isPullback := hpb
      finite_compl := hfin
      isClosed_compl := hcl }

/-- If a locally constant sheaf of rank `r` on a nonempty scheme `U` is isomorphic to
`descentSheafMod3 G N ρ`, then `finrank (ZMod 3) N = r`. -/
lemma finrank_eq_of_isLocallyConstantWith_iso_descentSheaf
    {U : Scheme.{0}} [Nonempty U]
    {H : Type} [Group H] (G : EtaleGaloisCovering U H)
    {N : Type 1} [AddCommGroup N] [Module (ZMod 3) N]
    (ρ : Representation (ZMod 3) H N)
    (r : ℕ) (ℱ : EtaleModules.{0, 0} (ZMod 3) U)
    (hℱ : Stacks.ConstantSheaf.IsLocallyConstantWith (ZMod 3) U.smallEtaleTopology
      (fun M => Module.Finite (ZMod 3) M ∧ Module.finrank (ZMod 3) M = r) ℱ)
    (eF : ℱ ≅ descentSheafMod3 G N ρ) :
    Module.finrank (ZMod 3) N = r := by
  obtain ⟨I, V, f, hcov, hloc⟩ := hℱ (Scheme.Etale.mk (𝟙 U))
  have hNE_some : ∃ i : I, Nonempty (V i).left := by
    let u₀ : U := Classical.arbitrary U
    let Ω : Type := AlgebraicClosure (U.residueField u₀)
    let xbar : Spec (.of Ω) ⟶ U :=
      Spec.map (CommRingCat.ofHom (algebraMap (U.residueField u₀) Ω)) ≫ U.fromSpecResidueField u₀
    let x₀ : (Scheme.pointSmallEtale xbar).fiber.obj (Scheme.Etale.mk (𝟙 U)) :=
      Over.homMk xbar (by change xbar ≫ 𝟙 U = xbar; rw [Category.comp_id])
    obtain ⟨W, g, hg, yW, -⟩ := (Scheme.pointSmallEtale xbar).jointly_surjective _ hcov x₀
    obtain ⟨_, α, β, ⟨i⟩, -⟩ := hg
    exact ⟨i, ⟨α.left (yW.left (default : Spec (.of Ω)))⟩⟩
  obtain ⟨i, hNE_i⟩ := hNE_some
  obtain ⟨M, ⟨_, hMr⟩, ⟨eVi⟩⟩ := hloc i
  let fV : (V i).left ⟶ U := (V i).hom
  let fG : G.cover.left ⟶ U := G.cover.hom
  let W : Scheme.{0} := pullback fV fG
  have hNE_W : Nonempty W := by
    obtain ⟨v⟩ := hNE_i
    obtain ⟨g, hg⟩ := G.surjective (fV.base v)
    obtain ⟨w, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := fV) (g := fG) v g hg.symm
    exact ⟨w⟩
  let w : W := Classical.arbitrary W
  let Ω : Type := AlgebraicClosure (W.residueField w)
  let sW : Spec (.of Ω) ⟶ W :=
    Spec.map (CommRingCat.ofHom (algebraMap (W.residueField w) Ω)) ≫ W.fromSpecResidueField w
  let sV : Spec (.of Ω) ⟶ (V i).left := sW ≫ pullback.fst fV fG
  let sG : Spec (.of Ω) ⟶ G.cover.left := sW ≫ pullback.snd fV fG
  let sU : Spec (.of Ω) ⟶ U := sV ≫ fV
  have hsG : sG ≫ fG = sU := by
    calc sG ≫ fG = sW ≫ (pullback.snd fV fG ≫ fG) := Category.assoc _ _ _
      _ = sW ≫ (pullback.fst fV fG ≫ fV) := by rw [pullback.condition]
      _ = sU := (Category.assoc _ _ _).symm
  have eV_inv : (etaleModuleInverseImage.{0, 0} (ZMod 3) fV).obj ℱ ≅
      (constantSheaf (V i).left.smallEtaleTopology (ModuleCat.{1} (ZMod 3))).obj M :=
    etaleModuleInverseImageIsoConstantOfOverPullback (V i) (ZMod 3) ℱ M eVi
  have eG_inv : (etaleModuleInverseImage.{0, 0} (ZMod 3) fG).obj ℱ ≅
      (constantSheaf G.cover.left.smallEtaleTopology (ModuleCat.{1} (ZMod 3))).obj (ModuleCat.of (ZMod 3) N) :=
    (etaleModuleInverseImage.{0, 0} (ZMod 3) fG).mapIso eF ≪≫
      etaleModuleInverseImageIsoConstantOfOverPullback G.cover (ZMod 3) _ (ModuleCat.of (ZMod 3) N)
        (G.trivialization.{0, 0, 0, 1} (ZMod 3) N ρ)
  let e1 : (etaleModuleInverseImage.{0, 0} (ZMod 3) sU).obj ℱ ≅
      (constantSheaf (Spec (.of Ω)).smallEtaleTopology (ModuleCat.{1} (ZMod 3))).obj M :=
    (etaleModuleInverseImageCompIso'.{0, 0} (ZMod 3) sV fV sU rfl).app ℱ ≪≫
      (etaleModuleInverseImage.{0, 0} (ZMod 3) sV).mapIso eV_inv ≪≫
      (etaleModuleInverseImageConstantIso.{0, 0} (ZMod 3) sV).app M
  let e2 : (etaleModuleInverseImage.{0, 0} (ZMod 3) sU).obj ℱ ≅
      (constantSheaf (Spec (.of Ω)).smallEtaleTopology (ModuleCat.{1} (ZMod 3))).obj (ModuleCat.of (ZMod 3) N) :=
    (etaleModuleInverseImageCompIso'.{0, 0} (ZMod 3) sG fG sU hsG.symm).app ℱ ≪≫
      (etaleModuleInverseImage.{0, 0} (ZMod 3) sG).mapIso eG_inv ≪≫
      (etaleModuleInverseImageConstantIso.{0, 0} (ZMod 3) sG).app (ModuleCat.of (ZMod 3) N)
  let eConst := e2.symm ≪≫ e1
  let eLC_N := smallEtaleConstantSheafIsoLocallyConstantMapsModule.{0, 0} (ZMod 3) (Spec (.of Ω)) (ModuleCat.of (ZMod 3) N)
  let eLC_M := smallEtaleConstantSheafIsoLocallyConstantMapsModule.{0, 0} (ZMod 3) (Spec (.of Ω)) M
  let topΩ : (Spec (.of Ω)).Etale := Scheme.Etale.mk (𝟙 _)
  let eSec : LocallyConstant (Spec (.of Ω)) N ≃ₗ[ZMod 3] LocallyConstant (Spec (.of Ω)) M :=
    (((sheafToPresheaf _ _).mapIso (eLC_N.symm ≪≫ eConst ≪≫ eLC_M)).app (op topΩ)).toLinearEquiv
  let eEvalN : N ≃ₗ[ZMod 3] LocallyConstant (Spec (.of Ω)) N :=
    { toFun := fun n => LocallyConstant.const _ n
      invFun := fun f => f default
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun f => LocallyConstant.ext fun x => congrArg f (Subsingleton.elim default x) }
  let eEvalM : LocallyConstant (Spec (.of Ω)) M ≃ₗ[ZMod 3] M :=
    { toFun := fun f => f default
      invFun := fun m => LocallyConstant.const _ m
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun f => LocallyConstant.ext fun x => congrArg f (Subsingleton.elim default x)
      right_inv := fun _ => rfl }
  exact ((eEvalN.trans eSec).trans eEvalM).finrank_eq.trans hMr

/-- At a wild fixed point of multiplicity `2` for a `ZMod 2`-action in characteristic `2`,
the Swan conductor of the sign representation `asSignRep` equals `1`. -/
lemma swanConductor_asSignRep_eq_one_of_fixedPointMult_two
    {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    {C : Scheme.{0}} (gC : C ⟶ Spec (.of K))
    [IsCurve K gC] [Smooth gC] [IsProper gC]
    (act : CurveAutAction gC (Multiplicative (ZMod 2)))
    (y : Stacks.Zeta.ClosedPoint C)
    (hfix : (act.iso (Multiplicative.ofAdd (1 : ZMod 2))).hom.base y.1 = y.1)
    (hmult : curveFixedPointMult gC (act.iso (Multiplicative.ofAdd (1 : ZMod 2)))
      (act.comp_struct (Multiplicative.ofAdd (1 : ZMod 2))) y hfix = 2) :
    Swan.swanConductor (curveRamificationFiltration 2 gC act y)
      (asSignRep.comp (act.stabilizer y).subtype) = 1 := by
  let e1 : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  let I := act.stabilizer y
  let F := curveRamificationFiltration 2 gC act y
  let χI : I →* (ZMod 3)ˣ := asSignChar.comp I.subtype
  have he1_mem : e1 ∈ I := hfix
  have he1_ne : (⟨e1, he1_mem⟩ : I) ≠ 1 := fun h => by
    have h1 : (1 : ZMod 2) = 0 := congrArg (fun x : I => Multiplicative.toAdd x.1) h
    exact absurd h1 (by decide)
  have hwd : Swan.wildDepth F ⟨e1, he1_mem⟩ = 1 := by
    rw [wildDepth_curveRamificationFiltration 2 gC act y he1_ne, hmult]
  have hχ_ne : χI ⟨e1, he1_mem⟩ ≠ 1 := by
    intro h
    have hv := congrArg (fun u : (ZMod 3)ˣ => (u : ZMod 3)) h
    change (-1 : ZMod 3) = 1 at hv
    exact absurd hv (by decide)
  have hcongr : Swan.swanConductor F (asSignRep.comp I.subtype) =
      Swan.swanConductor F (Swan.oneDimRep χI) :=
    Swan.swanConductor_congr F ULift.moduleEquiv fun _ _ => rfl
  rw [hcongr, Swan.swanConductor_oneDimRep_eq_sum]
  have hI_cases : ∀ g : I, g = 1 ∨ g = ⟨e1, he1_mem⟩ := fun ⟨g, _⟩ => by
    rcases zmod2_eq_zero_or_one (Multiplicative.toAdd g) with h0 | h1
    · left; apply Subtype.ext; exact Multiplicative.toAdd.injective h0
    · right; apply Subtype.ext; exact Multiplicative.toAdd.injective h1
  have he1_in_1 : (⟨e1, he1_mem⟩ : I) ∈ F.G_sub 1 :=
    (Swan.mem_G_sub_iff_le_wildDepth F he1_ne le_rfl).mpr (by rw [hwd])
  have hG1_top : F.G_sub 1 = ⊤ := by
    ext g; simp only [Subgroup.mem_top, iff_true]
    rcases hI_cases g with rfl | rfl
    · exact (F.G_sub 1).one_mem
    · exact he1_in_1
  have hG0_top : F.G_sub 0 = ⊤ := curveRamificationFiltration_zero 2 gC act y
  have hcb : Swan.charBreak F χI = 1 := by
    have ⟨hnt, htr⟩ := Swan.charBreak_spec F χI
    have hle : Swan.charBreak F χI ≤ 1 := by
      by_contra hgt
      obtain ⟨g, hg2, hgne⟩ := hnt 2 (by omega) (by omega)
      rcases hI_cases g with rfl | rfl
      · exact hgne (map_one χI)
      · have hle2 : 2 ≤ Swan.wildDepth F ⟨e1, he1_mem⟩ :=
          (Swan.mem_G_sub_iff_le_wildDepth F he1_ne (by omega)).mp hg2
        omega
    have hge : 1 ≤ Swan.charBreak F χI := by
      by_contra hlt
      have h0 : Swan.charBreak F χI = 0 := by omega
      exact hχ_ne (htr 1 (by omega) ⟨e1, he1_mem⟩ he1_in_1)
    omega
  rw [hcb, Finset.Icc_self, Finset.sum_singleton, hG1_top, hG0_top]
  have hcard_pos : (Nat.card (⊤ : Subgroup I) : ℚ) ≠ 0 := by
    have : 0 < Nat.card (⊤ : Subgroup I) := Nat.card_pos
    positivity
  exact div_self hcard_pos

/-- The translation automorphism `z ↦ z + 1` on `ℙ¹_K` (`K` algebraically closed) fixes NO closed
point other than `∞`. -/
lemma projectiveLine_add_one_no_fixed_point_ne_infinity
    (K : Type) [Field K] [IsAlgClosed K]
    (Ψ : projectiveLine K ⟶ projectiveLine K)
    (hΨ : projectiveLineXChart K ≫ Ψ =
      Spec.map (CommRingCat.ofHom (Polynomial.aeval (Polynomial.X + 1 : Polynomial K)).toRingHom) ≫
        projectiveLineXChart K)
    (y : Stacks.Zeta.ClosedPoint (projectiveLine K))
    (hy_ne : y.1 ≠ projectiveLineInfinity K) :
    Ψ.base y.1 ≠ y.1 := by
  intro hfix
  let σ : Polynomial K →+* Polynomial K := (Polynomial.aeval (Polynomial.X + 1 : Polynomial K)).toRingHom
  obtain ⟨a, ha⟩ := (mem_range_projectiveLineXChart_iff_ne_infinity K y.1).mpr hy_ne
  have ha_cl : IsClosed ({a} : Set (Spec (.of (Polynomial K)))) := by
    have hpre : (projectiveLineXChart K).base ⁻¹' ({y.1} : Set (projectiveLine K)) = {a} := by
      ext b; simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun hb => (projectiveLineXChart K).isOpenEmbedding.injective (hb.trans ha.symm),
        fun hb => hb ▸ ha⟩
    rw [← hpre]
    exact y.2.preimage (projectiveLineXChart K).base.hom.continuous
  have hmax : a.asIdeal.IsMaximal :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal a).mp ha_cl
  have hne_bot : a.asIdeal ≠ ⊥ := by
    intro hbot
    have hX_ne : Ideal.span {(Polynomial.X : Polynomial K)} ≠ ⊤ := by
      intro htop
      exact Polynomial.not_isUnit_X (Ideal.span_singleton_eq_top.mp htop)
    have hX_le : a.asIdeal ≤ Ideal.span {(Polynomial.X : Polynomial K)} := hbot ▸ bot_le
    have hEq := hmax.eq_of_le hX_ne hX_le
    have hX_mem : (Polynomial.X : Polynomial K) ∈ (⊥ : Ideal (Polynomial K)) :=
      hbot ▸ hEq ▸ Ideal.subset_span rfl
    exact Polynomial.X_ne_zero (Ideal.mem_bot.mp hX_mem)
  obtain ⟨p, hp⟩ := (IsPrincipalIdealRing.principal a.asIdeal).principal
  have hp_ne : p ≠ 0 := by
    intro h0; rw [h0, Submodule.span_zero_singleton] at hp; exact hne_bot hp
  have hp_irr : Irreducible p :=
    irreducible_iff_prime.mpr
      ((Ideal.span_singleton_prime hp_ne).mp (by simpa [Ideal.submodule_span_eq, ← hp] using hmax.isPrime))
  have hdeg1 : p.degree = 1 := IsAlgClosed.degree_eq_one_of_irreducible K hp_irr
  let lc : K := p.leadingCoeff
  let c0 : K := p.coeff 0
  have hX : p = Polynomial.C lc * Polynomial.X + Polynomial.C c0 :=
    Polynomial.eq_X_add_C_of_degree_eq_one hdeg1
  have hlc_ne : lc ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp_ne
  let c : K := -c0 * lc⁻¹
  have hXc_mem : Polynomial.X - Polynomial.C c ∈ a.asIdeal := by
    have hp_mem : p ∈ a.asIdeal := hp ▸ Submodule.subset_span (Set.mem_singleton p)
    have hmul : Polynomial.C lc⁻¹ * p = Polynomial.X - Polynomial.C c := by
      rw [hX, mul_add, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hlc_ne, map_one, one_mul, ← map_mul]
      simp [c, sub_eq_add_neg, mul_comm]
    rw [← hmul]
    exact a.asIdeal.mul_mem_left _ hp_mem
  have ha_fix : (Spec.map (CommRingCat.ofHom σ)).base a = a := by
    apply (projectiveLineXChart K).isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply, ← hΨ, Scheme.Hom.comp_apply, ha, hfix]
  have hcomap : Ideal.comap σ a.asIdeal = a.asIdeal :=
    congrArg PrimeSpectrum.asIdeal ha_fix
  have hX1c_mem : Polynomial.X + 1 - Polynomial.C c ∈ a.asIdeal := by
    have h1 : Polynomial.X - Polynomial.C c ∈ Ideal.comap σ a.asIdeal := hcomap.symm ▸ hXc_mem
    have h2 : σ (Polynomial.X - Polynomial.C c) ∈ a.asIdeal := h1
    simpa [σ, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] using h2
  have h1_mem : (1 : Polynomial K) ∈ a.asIdeal := by
    have hsub : (Polynomial.X + 1 - Polynomial.C c) - (Polynomial.X - Polynomial.C c) ∈ a.asIdeal :=
      a.asIdeal.sub_mem hX1c_mem hXc_mem
    have heq : (Polynomial.X + 1 - Polynomial.C c) - (Polynomial.X - Polynomial.C c) = (1 : Polynomial K) := by
      ring
    exact heq ▸ hsub
  exact a.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1_mem isUnit_one)

/-- Any open immersion `jU : U ⟶ GmScheme K` is quasi-compact (since `GmRing K` is Noetherian). -/
lemma quasiCompact_of_isOpenImmersion_gm {K : Type} [Field K]
    {U : Scheme.{0}} (jU : U ⟶ GmScheme K) [IsOpenImmersion jU] :
    QuasiCompact jU := by
  have : IsNoetherianRing (GmRing K) :=
    IsLocalization.isNoetherianRing (Submonoid.powers (Polynomial.X : Polynomial K)) (GmRing K) inferInstance
  have : TopologicalSpace.NoetherianSpace (GmScheme K) :=
    inferInstanceAs (TopologicalSpace.NoetherianSpace (PrimeSpectrum (GmRing K)))
  refine ⟨fun V _ _ => ?_⟩
  exact jU.isOpenEmbedding.isInducing.isCompact_iff.mpr (TopologicalSpace.NoetherianSpace.isCompact _)

/-- Extending an equivariant morphism `q : G.cover.left ⟶ G₂.cover.left` between Galois coverings
of `U ⊆ X` to their smooth projective compactifications `C.Vb ⟶ C₂.Vb`. -/
lemma extend_cover_hom_to_compactification
    {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    {X U : Scheme.{0}} (gX : X ⟶ Spec (.of K)) [IsCurve K gX] [Smooth gX] [IsProper gX]
    (jU : U ⟶ X) [IsOpenImmersion jU] [Nonempty U]
    {fU : U ⟶ Spec (.of K)} (hfU : jU ≫ gX = fU)
    {H H₂ : Type} [Group H] [Group H₂]
    (G : EtaleGaloisCovering U H) [IsFinite G.cover.hom] [ConnectedSpace G.cover.left]
    (C : CoverCompactification K gX jU G.cover.hom)
    (G₂ : EtaleGaloisCovering U H₂) [IsFinite G₂.cover.hom] [ConnectedSpace G₂.cover.left]
    (C₂ : CoverCompactification K gX jU G₂.cover.hom)
    (q : G.cover.left ⟶ G₂.cover.left) (hq : q ≫ G₂.cover.hom = G.cover.hom)
    (π : H →* H₂) (hπ : ∀ h : H, G.act h ≫ q = q ≫ G₂.act (π h)) :
    let act := etaleGaloisCurveAutAction gX jU hfU G C
    let act₂ := etaleGaloisCurveAutAction gX jU hfU G₂ C₂
    ∃ q_C : C.Vb ⟶ C₂.Vb,
      C.j ≫ q_C = q ≫ C₂.j ∧
      q_C ≫ C₂.fb = C.fb ∧
      q_C ≫ C₂.q = C.q ∧
      IsFinite q_C ∧
      ∀ h : H, (act.iso h).hom ≫ q_C = q_C ≫ (act₂.iso (π h)).hom := by
  intro act act₂
  have : ConnectedSpace ((𝟭 Scheme).obj G.cover.left) := ‹ConnectedSpace G.cover.left›
  have : ConnectedSpace ((𝟭 Scheme).obj G₂.cover.left) := ‹ConnectedSpace G₂.cover.left›
  have : Nonempty G.cover.left := ConnectedSpace.toNonempty
  have : IsCurve K C.q := C.isCurve
  have : Smooth C.q := C.smooth
  have : IsProper C.q := C.isProper
  have : IsOpenImmersion C.j := C.isOpenImmersion
  have : IsCurve K C₂.q := C₂.isCurve
  have : Smooth C₂.q := C₂.smooth
  have : IsProper C₂.q := C₂.isProper
  have : IsOpenImmersion C₂.j := C₂.isOpenImmersion
  have : IsIntegral C.Vb := IsCurve.toIsVariety.toIsIntegral (k := K) (f := C.q)
  have : IsIntegral C₂.Vb := IsCurve.toIsVariety.toIsIntegral (k := K) (f := C₂.q)
  have hdense : Dense ((C.j.opensRange : C.Vb.Opens) : Set C.Vb) :=
    C.j.opensRange.isOpen.dense ⟨_, Classical.arbitrary G.cover.left, rfl⟩
  have hfin' : (((C.j.opensRange : C.Vb.Opens) : Set C.Vb)ᶜ).Finite := by
    simpa [Scheme.Hom.coe_opensRange] using C.finite_compl
  have hstalk : ∀ z : C.Vb, z ∉ ((C.j.opensRange : C.Vb.Opens) : Set C.Vb) →
      ∃ _ : IsDomain (C.Vb.presheaf.stalk z), ValuationRing (C.Vb.presheaf.stalk z) := by
    intro z hz
    have := IsCurve.isDiscreteValuationRing_stalk_of_isClosed K C.q
      (C.isClosed_compl z (by simpa [Scheme.Hom.coe_opensRange] using hz))
    exact ⟨inferInstance, inferInstance⟩
  have hq_comp_q : (q ≫ C₂.j) ≫ C₂.q = C.j ≫ C.q := by
    rw [Category.assoc, C₂.j_comp_q fU hfU, ← Category.assoc, hq, C.j_comp_q fU hfU]
  obtain ⟨q_C, hqC_q, hqC_open⟩ := exists_extension_of_finite_compl_valuationRing_stalk
    C.q C₂.q C.j.opensRange hdense hfin' hstalk (C.j.isoOpensRange.inv ≫ q ≫ C₂.j) (by
      rw [Category.assoc, hq_comp_q, ← Category.assoc, Scheme.Hom.isoOpensRange_inv_comp])
  have hqC_j : C.j ≫ q_C = q ≫ C₂.j := by
    calc C.j ≫ q_C = C.j.isoOpensRange.hom ≫ (C.j.opensRange.ι ≫ q_C) := by
          rw [← Category.assoc, Scheme.Hom.isoOpensRange_hom_ι]
      _ = q ≫ C₂.j := by rw [hqC_open, Iso.hom_inv_id_assoc]
  have : IsDominant C.j :=
    ⟨C.j.isOpenEmbedding.isOpen_range.dense ⟨C.j.base (Classical.arbitrary G.cover.left), ⟨_, rfl⟩⟩⟩
  have hqC_fb : q_C ≫ C₂.fb = C.fb := by
    refine ext_of_isDominant_of_isSeparated gX (by rw [Category.assoc, C₂.hq, hqC_q, C.hq]) C.j ?_
    rw [← Category.assoc, hqC_j, Category.assoc, C₂.w, ← Category.assoc, hq, C.w]
  have hfin_qC : IsFinite q_C := by
    have : IsFinite (q_C ≫ C₂.fb) := hqC_fb ▸ C.isFinite
    have : IsFinite C₂.fb := C₂.isFinite
    exact IsFinite.of_comp q_C C₂.fb
  have hcomm : ∀ h : H, (act.iso h).hom ≫ q_C = q_C ≫ (act₂.iso (π h)).hom := fun h => by
    have hact_j : C.j ≫ (act.iso h).hom = G.act h ≫ C.j :=
      C.j_comp_extend fU hfU (G.act h) (G.act_comp_hom h)
    have hact₂_j : C₂.j ≫ (act₂.iso (π h)).hom = G₂.act (π h) ≫ C₂.j :=
      C₂.j_comp_extend fU hfU (G₂.act (π h)) (G₂.act_comp_hom (π h))
    refine ext_of_isDominant_of_isSeparated C₂.q
      (by rw [Category.assoc, hqC_q, act.comp_struct h, Category.assoc, act₂.comp_struct (π h), hqC_q])
      C.j ?_
    calc C.j ≫ (act.iso h).hom ≫ q_C = (C.j ≫ (act.iso h).hom) ≫ q_C := (Category.assoc _ _ _).symm
      _ = (G.act h ≫ C.j) ≫ q_C := by rw [hact_j]
      _ = G.act h ≫ (C.j ≫ q_C) := Category.assoc _ _ _
      _ = G.act h ≫ (q ≫ C₂.j) := by rw [hqC_j]
      _ = (G.act h ≫ q) ≫ C₂.j := (Category.assoc _ _ _).symm
      _ = (q ≫ G₂.act (π h)) ≫ C₂.j := by rw [hπ h]
      _ = q ≫ (G₂.act (π h) ≫ C₂.j) := Category.assoc _ _ _
      _ = q ≫ (C₂.j ≫ (act₂.iso (π h)).hom) := by rw [hact₂_j]
      _ = (q ≫ C₂.j) ≫ (act₂.iso (π h)).hom := (Category.assoc _ _ _).symm
      _ = (C.j ≫ q_C) ≫ (act₂.iso (π h)).hom := by rw [hqC_j]
      _ = C.j ≫ q_C ≫ (act₂.iso (π h)).hom := Category.assoc _ _ _
  exact ⟨q_C, hqC_j, hqC_fb, hqC_q, hfin_qC, hcomm⟩

/-- **Local Swan–Coinvariant Twist Inequality at `t = 0`** for a rank-`r` locally constant
`ZMod 3`-sheaf `ℱ` on a nonempty open `U ⊆ 𝔾_m`, twisted by the Artin–Schreier sheaf `ℒ_γ`
(`γ ≠ 0`) of `γ / t`:
on a common connected finite étale Galois cover `G` trivializing both `ℱ` and `ℒ_γ|_U`,
`Sw_0(χ) = 1`, `Sw_x(ρ ⊗ χ) = Sw_x(ρ)` at every `x ∈ B \ {0}`, and
`2 * h_c^2(U, ℱ ⊗ ℒ_γ|_U) + Sw_0(ρ ⊗ χ) - Sw_0(ρ) ≤ r`. -/
theorem two_mul_finrank_Hc2_add_swan_diff_le
    {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    (γ : K) (hγ : γ ≠ 0)
    {U : Scheme.{0}} (jU : U ⟶ GmScheme K) [IsOpenImmersion jU] [Nonempty U]
    (jU_comp : CompactificationOf (Over.mk (jU ≫ gmToSpec K)))
    (r : ℕ) (ℱ : EtaleModules.{0, 0} (ZMod 3) U)
    (hℱ : Stacks.ConstantSheaf.IsLocallyConstantWith (ZMod 3) U.smallEtaleTopology
      (fun M => Module.Finite (ZMod 3) M ∧ Module.finrank (ZMod 3) M = r) ℱ) :
    let fU : U ⟶ Spec (.of K) := jU ≫ gmToSpec K
    haveI : QuasiCompact jU := quasiCompact_of_isOpenImmersion_gm jU
    let jUP : U ⟶ projectiveLine K := jU ≫ gmToProjectiveLine K
    let ℒU := (etaleModuleInverseImage.{0, 0} (ZMod 3) jU).obj (gmAsSheaf K γ)
    ∃ (B : Finset (Stacks.Zeta.ClosedPoint (projectiveLine K)))
      (_ : ∀ x : Stacks.Zeta.ClosedPoint (projectiveLine K), x ∈ B ↔ x.1 ∉ Set.range jUP.base)
      (h0_mem : gmZeroPoint K ∈ B)
      (H : Type) (_ : Group H) (_ : Fintype H)
      (G : EtaleGaloisCovering U H) (_ : IsFinite G.cover.hom) (_ : ConnectedSpace G.cover.left)
      (C : CoverCompactification K (projectiveLine K ↘ Spec (.of K)) jUP G.cover.hom)
      (y_x : {x : Stacks.Zeta.ClosedPoint (projectiveLine K) // x ∈ B} → Stacks.Zeta.ClosedPoint C.Vb)
      (_ : ∀ x : {x : Stacks.Zeta.ClosedPoint (projectiveLine K) // x ∈ B}, C.fb.base (y_x x).1 = x.1.1)
      (N : Type 1) (_ : AddCommGroup N) (_ : Module (ZMod 3) N) (_ : Module.Finite (ZMod 3) N)
      (ρ : Representation (ZMod 3) H N) (χ : H →* (ZMod 3)ˣ),
      Module.finrank (ZMod 3) N = r ∧
      Nonempty (ℱ ≅ descentSheafMod3 G N ρ) ∧
      Nonempty (ℱ ⊗ ℒU ≅ descentSheafMod3 G N (Swan.twistRep ρ χ)) ∧
      let act := etaleGaloisCurveAutAction (projectiveLine K ↘ Spec (.of K)) jUP
        (by rw [Category.assoc, gmToProjectiveLine_comp_structureMorphism]) G C
      (∀ x : {x : Stacks.Zeta.ClosedPoint (projectiveLine K) // x ∈ B}, x.1 ≠ gmZeroPoint K →
        Swan.swanConductor (curveRamificationFiltration 2 C.q act (y_x x))
          ((Swan.twistRep ρ χ).comp (act.stabilizer (y_x x)).subtype) =
        Swan.swanConductor (curveRamificationFiltration 2 C.q act (y_x x))
          (ρ.comp (act.stabilizer (y_x x)).subtype)) ∧
      Swan.swanConductor (curveRamificationFiltration 2 C.q act (y_x ⟨gmZeroPoint K, h0_mem⟩))
        (Swan.oneDimRep (χ.comp (act.stabilizer (y_x ⟨gmZeroPoint K, h0_mem⟩)).subtype)) = 1 ∧
      2 * (Module.finrank (ZMod 3) ((HcMod3 fU jU_comp 2).obj (ℱ ⊗ ℒU)) : ℚ) +
        Swan.swanConductor (curveRamificationFiltration 2 C.q act (y_x ⟨gmZeroPoint K, h0_mem⟩))
          ((Swan.twistRep ρ χ).comp (act.stabilizer (y_x ⟨gmZeroPoint K, h0_mem⟩)).subtype) -
        Swan.swanConductor (curveRamificationFiltration 2 C.q act (y_x ⟨gmZeroPoint K, h0_mem⟩))
          (ρ.comp (act.stabilizer (y_x ⟨gmZeroPoint K, h0_mem⟩)).subtype) ≤ (r : ℚ) := by
  let _ : Algebra (ZMod 2) (GmRing K) := algebraZMod2OfChar2 K (GmRing K)
  let fU : U ⟶ Spec (.of K) := jU ≫ gmToSpec K
  have : QuasiCompact jU := quasiCompact_of_isOpenImmersion_gm jU
  have : LocallyOfFiniteType fU := inferInstance
  have : QuasiCompact fU := inferInstance
  have : IsSeparated fU := inferInstance
  let gP : projectiveLine K ⟶ Spec (.of K) := projectiveLine K ↘ Spec (.of K)
  let jUP : U ⟶ projectiveLine K := jU ≫ gmToProjectiveLine K
  have hfU : jUP ≫ gP = fU := by
    dsimp only [jUP, gP, fU]; rw [Category.assoc, gmToProjectiveLine_comp_structureMorphism]
  let ℒU := (etaleModuleInverseImage.{0, 0} (ZMod 3) jU).obj (gmAsSheaf K γ)
  have hℱ_ftlc : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (ZMod 3) U.smallEtaleTopology ℱ := by
    intro W
    obtain ⟨I, V, f, hcov, hloc⟩ := hℱ W
    exact ⟨I, V, f, hcov, fun i => let ⟨M, hM, eM⟩ := hloc i; ⟨M, hM.1, eM⟩⟩
  -- 1. Boundary finset `B` of `U ⊆ ℙ¹_K`
  obtain ⟨hfin_U, hcl_U⟩ := exists_boundary_finset_open_curve gP jUP
  let B : Finset (Stacks.Zeta.ClosedPoint (projectiveLine K)) :=
    (hfin_U.preimage (Subtype.val_injective.injOn)).toFinset
  have hB : ∀ x : Stacks.Zeta.ClosedPoint (projectiveLine K), x ∈ B ↔ x.1 ∉ Set.range jUP.base :=
    fun x => Set.Finite.mem_toFinset _
  have h0_mem : gmZeroPoint K ∈ B := by
    rw [hB]; rintro ⟨u, hu⟩
    exact ((mem_range_gmToProjectiveLine_iff K _).mp ⟨jU.base u, hu⟩).1 rfl
  have hB_ne : B.Nonempty := ⟨gmZeroPoint K, h0_mem⟩
  -- 2. Galois cover `G₁` trivializing `ℱ`
  obtain ⟨H₁, _, _, G₁, hG₁_fin, hG₁_conn, _, N, _, _, hN_fin, ρ₁, ⟨e₁⟩⟩ :=
    exists_galois_curve_trivializing_lisse gP jUP hfU ℱ hℱ_ftlc
  have hdimN : Module.finrank (ZMod 3) N = r :=
    finrank_eq_of_isLocallyConstantWith_iso_descentSheaf G₁ ρ₁ r ℱ hℱ e₁
  -- 3. Artin–Schreier Galois cover `G_AS` on `𝔾_m` with `ℙ¹_K`-compactification `C_AS`, restricted to `U`
  obtain ⟨hAS_int, jAS, hjAS, fb_AS, hjfb_AS, hfbq_AS, hfb_fin_AS, hpb_AS, hfin_AS, hcl_AS,
      hfb_inf, hΨ_chart⟩ := exists_gmAsCoverCompactification K γ hγ
  have : IsIntegral (Spec (.of (Stacks.ArtinSchreier.Ring (ZMod 2) (gmAsElem K γ)))) := hAS_int
  have : IrreducibleSpace (Spec (.of (Stacks.ArtinSchreier.Ring (ZMod 2) (gmAsElem K γ)))) := inferInstance
  have : ConnectedSpace (Spec (.of (Stacks.ArtinSchreier.Ring (ZMod 2) (gmAsElem K γ)))) := inferInstance
  let G_AS := asGaloisCovering (gmAsElem K γ)
  let C_AS : CoverCompactification K gP (gmToProjectiveLine K) G_AS.cover.hom :=
    ⟨projectiveLine K, gP, jAS, hjAS, fb_AS, hjfb_AS, hfbq_AS,
      inferInstance, inferInstance, inferInstance, hfb_fin_AS, hpb_AS, hfin_AS, hcl_AS⟩
  have : IsFinite G_AS.cover.hom := inferInstanceAs (IsFinite (asCoverHom (gmAsElem K γ)))
  have : IsIntegral G_AS.cover.left := hAS_int
  let G₂ := restrictEtaleGaloisCovering jU G_AS
  have : IsFinite G₂.cover.hom := inferInstanceAs (IsFinite (pullback.fst jU G_AS.cover.hom))
  have : ConnectedSpace G₂.cover.left := G₂.irreducibleSpace.connectedSpace
  let C₂ : CoverCompactification K gP jUP G₂.cover.hom :=
    restrictCoverCompactification gP (gmToProjectiveLine K) jU G_AS C_AS
  obtain ⟨eAS_desc⟩ := nonempty_asSheafModN_iso_descentSheaf (gmAsElem K γ)
  let eℒU_G₂ : ℒU ≅ descentSheafMod3 G₂ (ULift.{1} (ZMod 3)) asSignRep :=
    (etaleModuleInverseImage.{0, 0} (ZMod 3) jU).mapIso eAS_desc ≪≫
      inverseImageDescentSheafRestrictIso jU G_AS asSignRep
  -- 4. Common dominating Galois cover `G` of `G₁` and `G₂`, with compactification `C`
  have : IsIntegral (projectiveLine K) := IsCurve.toIsVariety.toIsIntegral (k := K) (f := gP)
  have : IsIntegral U := isIntegral_of_isOpenImmersion jUP
  have : IsCurve K fU := isCurve_of_open_immersion gP jUP hfU
  have : Smooth fU := hfU ▸ inferInstance
  have : IsNormal (Spec (.of K)) := isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed K)
  have : IsNormal U := isNormal_of_smooth fU
  have hU_unib : IsGeometricallyUnibranch U := isGeometricallyUnibranch_of_isNormal
  obtain ⟨H, _, _, G, hG_fin, hG_conn, q₁, hq₁, π₁, q₂, hq₂, π₂, hπ₁, hπ₂⟩ :=
    exists_common_galois_cover hU_unib G₁ G₂
  have : ConnectedSpace ((𝟭 Scheme).obj G.cover.left) := hG_conn
  obtain ⟨C⟩ := nonempty_coverCompactification K fU gP jUP hfU G.cover.hom
  let act := etaleGaloisCurveAutAction gP jUP hfU G C
  let act₂ := etaleGaloisCurveAutAction gP jUP hfU G₂ C₂
  obtain ⟨q₂b, hq₂b_j, hq₂b_fb, _, _, hq₂b_comm⟩ :=
    extend_cover_hom_to_compactification gP jUP hfU G C G₂ C₂ q₂ hq₂ π₂ hπ₂
  -- 5. Representations `ρ = ρ₁ ∘ π₁`, `χ = asSignChar ∘ π₂`, and descent sheaf isos on `G`
  let ρ : Representation (ZMod 3) H N := ρ₁.comp π₁
  let χ : H →* (ZMod 3)ˣ := asSignChar.comp π₂
  let eℱ_G : ℱ ≅ descentSheafMod3 G N ρ :=
    e₁ ≪≫ descentSheafPullbackCoverIso G G₁ q₁ hq₁ π₁ hπ₁ ρ₁
  let eℒU_G : ℒU ≅ descentSheafMod3 G (ULift.{1} (ZMod 3)) (asSignRep.comp π₂) :=
    eℒU_G₂ ≪≫ descentSheafPullbackCoverIso G G₂ q₂ hq₂ π₂ hπ₂ asSignRep
  let eTw_lin : (N ⊗[ZMod 3] ULift.{1} (ZMod 3)) ≃ₗ[ZMod 3] N :=
    (TensorProduct.congr (LinearEquiv.refl (ZMod 3) N) ULift.moduleEquiv).trans
      (TensorProduct.rid (ZMod 3) N)
  have hTw_eq : ∀ (h : H) (x : N ⊗[ZMod 3] ULift.{1} (ZMod 3)),
      eTw_lin ((ρ.tprod (asSignRep.comp π₂)) h x) = Swan.twistRep ρ χ h (eTw_lin x) := fun h x => by
    induction x using TensorProduct.inductionOn with
    | tmul v a =>
      change ((asSignChar (π₂ h) : ZMod 3) * a.down) • ρ h v =
        (asSignChar (π₂ h) : ZMod 3) • ρ h (a.down • v)
      rw [map_smul, smul_smul]
    | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]
  have hIsoTw : IsIso (G.descentSheafMap (ρ₁ := ρ.tprod (asSignRep.comp π₂))
      (ρ₂ := Swan.twistRep ρ χ) eTw_lin.toLinearMap hTw_eq) :=
    G.isIso_descentSheafMap eTw_lin.toLinearMap hTw_eq eTw_lin.bijective
  let eℱℒ_G : ℱ ⊗ ℒU ≅ descentSheafMod3 G N (Swan.twistRep ρ χ) :=
    tensorIso eℱ_G eℒU_G ≪≫ descentSheafTensorIso G ρ (asSignRep.comp π₂) ≪≫
      @asIso _ _ _ _ _ hIsoTw
  -- 6. Identify `(act₂.iso e1).hom` with `Ψ` on `ℙ¹_K`
  let e1 : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  let Ψ := C_AS.extend (gmToSpec K) (gmToProjectiveLine_comp_structureMorphism K)
    (G_AS.act e1) (G_AS.act_comp_hom e1)
  have hact₂_eq_Ψ : (act₂.iso e1).hom = Ψ := by
    have : ConnectedSpace ((𝟭 Scheme).obj G₂.cover.left) := ‹ConnectedSpace G₂.cover.left›
    have : ConnectedSpace ((𝟭 Scheme).obj G_AS.cover.left) := ‹ConnectedSpace G_AS.cover.left›
    have : IsOpenImmersion C₂.j := C₂.isOpenImmersion
    have : IsIntegral C₂.Vb := IsCurve.toIsVariety.toIsIntegral (k := K) (f := C₂.q)
    have : Nonempty G₂.cover.left := ConnectedSpace.toNonempty
    have : IsDominant C₂.j :=
      ⟨C₂.j.isOpenEmbedding.isOpen_range.dense ⟨C₂.j.base (Classical.arbitrary G₂.cover.left), ⟨_, rfl⟩⟩⟩
    have : IsProper C₂.q := C₂.isProper
    have : IsSeparated C₂.q := inferInstance
    have hΨ_q : Ψ ≫ C₂.q = C₂.q :=
      C_AS.extend_comp_q (gmToSpec K) (gmToProjectiveLine_comp_structureMorphism K)
        (G_AS.act e1) (G_AS.act_comp_hom e1)
    have hact₂_q : (act₂.iso e1).hom ≫ C₂.q = C₂.q := act₂.comp_struct e1
    refine ext_of_isDominant_of_isSeparated C₂.q (hact₂_q.trans hΨ_q.symm) C₂.j ?_
    have h1 : C₂.j ≫ (act₂.iso e1).hom = G₂.act e1 ≫ C₂.j :=
      C₂.j_comp_extend fU hfU (G₂.act e1) (G₂.act_comp_hom e1)
    have h2 : jAS ≫ Ψ = G_AS.act e1 ≫ jAS :=
      C_AS.j_comp_extend (gmToSpec K) (gmToProjectiveLine_comp_structureMorphism K)
        (G_AS.act e1) (G_AS.act_comp_hom e1)
    have hq_act : G₂.act e1 ≫ pullback.snd jU G_AS.cover.hom =
        pullback.snd jU G_AS.cover.hom ≫ G_AS.act e1 := restrictCoverAct_snd jU G_AS e1
    let a₂ : G₂.cover.left ⟶ G₂.cover.left := G₂.act e1
    let s₂ : G₂.cover.left ⟶ G_AS.cover.left := pullback.snd jU G_AS.cover.hom
    let aAS : G_AS.cover.left ⟶ G_AS.cover.left := G_AS.act e1
    let jAS' : G_AS.cover.left ⟶ projectiveLine K := jAS
    have hq_act' : a₂ ≫ s₂ = s₂ ≫ aAS := hq_act
    have h2' : jAS' ≫ Ψ = aAS ≫ jAS' := h2
    rw [h1]
    calc a₂ ≫ (s₂ ≫ jAS')
        = (a₂ ≫ s₂) ≫ jAS' := (Category.assoc a₂ s₂ jAS').symm
      _ = (s₂ ≫ aAS) ≫ jAS' := congrArg (· ≫ jAS') hq_act'
      _ = s₂ ≫ (aAS ≫ jAS') := Category.assoc s₂ aAS jAS'
      _ = s₂ ≫ (jAS' ≫ Ψ) := congrArg (s₂ ≫ ·) h2'.symm
      _ = (s₂ ≫ jAS') ≫ Ψ := (Category.assoc s₂ jAS' Ψ).symm
  -- 7. Pick boundary lifts `y_x` in `C.Vb` above every `x ∈ B`
  have hC_fb_surj : Function.Surjective C.fb.base := by
    have hdenseU : Dense (Set.range jUP.base) :=
      jUP.isOpenEmbedding.isOpen_range.dense ⟨jUP.base (Classical.arbitrary U), ⟨_, rfl⟩⟩
    have hdense_fb : Dense (Set.range C.fb.base) := hdenseU.mono (by
      rintro _ ⟨u, rfl⟩
      obtain ⟨v, hv⟩ := G.surjective u
      refine ⟨C.j.base v, ?_⟩
      rw [← Scheme.Hom.comp_apply, C.w, Scheme.Hom.comp_apply, hv])
    have hcl_eq : Set.range C.fb.base = Set.univ := by
      rw [← C.fb.isClosedMap.isClosed_range.closure_eq]
      exact hdense_fb.closure_eq
    intro x
    exact (Set.ext_iff.mp hcl_eq x).mpr (Set.mem_univ x)
  have hex_y : ∀ x : {x : Stacks.Zeta.ClosedPoint (projectiveLine K) // x ∈ B},
      ∃ y : Stacks.Zeta.ClosedPoint C.Vb, C.fb.base y.1 = x.1.1 := fun x => by
    obtain ⟨y, hy⟩ := hC_fb_surj x.1.1
    have hy_not : y ∉ Set.range C.j.base := by
      rintro ⟨v, rfl⟩
      apply (hB x.1).mp x.2
      rw [← hy, ← Scheme.Hom.comp_apply, C.w, Scheme.Hom.comp_apply]
      exact ⟨G.cover.hom.base v, rfl⟩
    exact ⟨⟨y, C.isClosed_compl y hy_not⟩, hy⟩
  choose y_x hy_x using hex_y
  -- 8. At every `x ∈ B` with `x ≠ 0`, `π₂` is trivial on `act.stabilizer (y_x x)`!
  have hπ₂_triv_ne0 : ∀ (x : {x : Stacks.Zeta.ClosedPoint (projectiveLine K) // x ∈ B}),
      x.1 ≠ gmZeroPoint K → ∀ h : act.stabilizer (y_x x), π₂ h.1 = 1 := by
    intro x hx_ne h
    let y₂_pt : projectiveLine K := q₂b.base (y_x x).1
    have hy₂_fb : fb_AS.base y₂_pt = x.1.1 := by
      change (q₂b ≫ C₂.fb).base (y_x x).1 = x.1.1
      rw [hq₂b_fb]; exact hy_x x
    have hy₂_ne_inf : y₂_pt ≠ projectiveLineInfinity K := by
      intro hinf
      apply hx_ne; apply Subtype.ext
      rw [← hy₂_fb, hinf, hfb_inf]; rfl
    have hy₂_cl : IsClosed ({y₂_pt} : Set (projectiveLine K)) := by
      have : C₂.fb.base y₂_pt ∉ Set.range jUP.base := hy₂_fb.symm ▸ (hB x.1).mp x.2
      have hy₂_not : y₂_pt ∉ Set.range C₂.j.base := by
        rintro ⟨v, hv⟩; apply this
        rw [← hv, ← Scheme.Hom.comp_apply, C₂.w, Scheme.Hom.comp_apply]
        exact ⟨G₂.cover.hom.base v, rfl⟩
      exact C₂.isClosed_compl y₂_pt hy₂_not
    have hfix_y₂ : (act₂.iso (π₂ h.1)).hom.base y₂_pt = y₂_pt := by
      change (q₂b ≫ (act₂.iso (π₂ h.1)).hom).base (y_x x).1 = q₂b.base (y_x x).1
      rw [← hq₂b_comm h.1, Scheme.Hom.comp_apply]
      exact congrArg q₂b.base h.2
    rcases zmod2_eq_zero_or_one (Multiplicative.toAdd (π₂ h.1)) with h0 | h1
    · exact Multiplicative.toAdd.injective h0
    · exfalso
      have heq1 : π₂ h.1 = e1 := Multiplicative.toAdd.injective h1
      rw [heq1, hact₂_eq_Ψ] at hfix_y₂
      exact projectiveLine_add_one_no_fixed_point_ne_infinity K Ψ hΨ_chart
        ⟨y₂_pt, hy₂_cl⟩ hy₂_ne_inf hfix_y₂
  have hSw_tw_eq_ne0 : ∀ x : {x : Stacks.Zeta.ClosedPoint (projectiveLine K) // x ∈ B},
      x.1 ≠ gmZeroPoint K →
      Swan.swanConductor (curveRamificationFiltration 2 C.q act (y_x x))
        ((Swan.twistRep ρ χ).comp (act.stabilizer (y_x x)).subtype) =
      Swan.swanConductor (curveRamificationFiltration 2 C.q act (y_x x))
        (ρ.comp (act.stabilizer (y_x x)).subtype) := fun x hx =>
    Swan.swanConductor_congr _ (LinearEquiv.refl (ZMod 3) N) (fun g v => by
      change (asSignChar (π₂ g.1) : ZMod 3) • ρ g.1 v = ρ g.1 v
      rw [hπ₂_triv_ne0 x hx g, map_one, Units.val_one, one_smul])
  have hSw_χ_zero_ne0 : ∀ x : {x : Stacks.Zeta.ClosedPoint (projectiveLine K) // x ∈ B},
      x.1 ≠ gmZeroPoint K →
      Swan.swanConductor (curveRamificationFiltration 2 C.q act (y_x x))
        ((asSignRep.comp π₂).comp (act.stabilizer (y_x x)).subtype) = 0 := fun x hx => by
    have hcongr : Swan.swanConductor (curveRamificationFiltration 2 C.q act (y_x x))
        ((asSignRep.comp π₂).comp (act.stabilizer (y_x x)).subtype) =
        Swan.swanConductor (curveRamificationFiltration 2 C.q act (y_x x))
          (Swan.oneDimRep (χ.comp (act.stabilizer (y_x x)).subtype)) :=
      Swan.swanConductor_congr _ ULift.moduleEquiv (fun _ _ => rfl)
    rw [hcongr, Swan.swanConductor_oneDimRep_eq_sum]
    have hcb0 : Swan.charBreak (curveRamificationFiltration 2 C.q act (y_x x))
        (χ.comp (act.stabilizer (y_x x)).subtype) = 0 := by
      by_contra hne0
      obtain ⟨g, -, hgne⟩ := (Swan.charBreak_spec _ _).1 1 le_rfl (Nat.one_le_iff_ne_zero.mpr hne0)
      exact hgne (by change asSignChar (π₂ g.1) = 1; rw [hπ₂_triv_ne0 x hx g, map_one])
    rw [hcb0]; simp
  -- 9. Double-GOS on `ℒU` (comparing `G₂, C₂` vs `G, C`) proves `Sw_0(G, χ) = 1`!
  have hSw0_χ : Swan.swanConductor
      (curveRamificationFiltration 2 C.q act (y_x ⟨gmZeroPoint K, h0_mem⟩))
      (Swan.oneDimRep (χ.comp (act.stabilizer (y_x ⟨gmZeroPoint K, h0_mem⟩)).subtype)) = 1 := by
    -- Pick boundary lifts `y₂_x` in `C₂.Vb = ℙ¹_K`, with `y₂_x ⟨0, _⟩ = ∞`!
    have hC₂_fb_surj : Function.Surjective C₂.fb.base := by
      have hdenseU : Dense (Set.range jUP.base) :=
        jUP.isOpenEmbedding.isOpen_range.dense ⟨jUP.base (Classical.arbitrary U), ⟨_, rfl⟩⟩
      have hdense_fb : Dense (Set.range C₂.fb.base) := hdenseU.mono (by
        rintro _ ⟨u, rfl⟩
        obtain ⟨v, hv⟩ := G₂.surjective u
        refine ⟨C₂.j.base v, ?_⟩
        rw [← Scheme.Hom.comp_apply, C₂.w, Scheme.Hom.comp_apply, hv])
      have hcl_eq : Set.range C₂.fb.base = Set.univ := by
        rw [← C₂.fb.isClosedMap.isClosed_range.closure_eq]
        exact hdense_fb.closure_eq
      intro x
      exact (Set.ext_iff.mp hcl_eq x).mpr (Set.mem_univ x)
    have hex_y₂ : ∀ x : {x : Stacks.Zeta.ClosedPoint (projectiveLine K) // x ∈ B},
        ∃ y : Stacks.Zeta.ClosedPoint C₂.Vb, C₂.fb.base y.1 = x.1.1 ∧
          (x.1 = gmZeroPoint K → y = gmInfPoint K) := fun x => by
      by_cases hx0 : x.1 = gmZeroPoint K
      · refine ⟨gmInfPoint K, ?_, fun _ => rfl⟩
        change fb_AS.base (projectiveLineInfinity K) = x.1.1
        rw [hfb_inf, hx0]; rfl
      · obtain ⟨y, hy⟩ := hC₂_fb_surj x.1.1
        have hy_not : y ∉ Set.range C₂.j.base := by
          rintro ⟨v, rfl⟩
          apply (hB x.1).mp x.2
          rw [← hy, ← Scheme.Hom.comp_apply, C₂.w, Scheme.Hom.comp_apply]
          exact ⟨G₂.cover.hom.base v, rfl⟩
        exact ⟨⟨y, C₂.isClosed_compl y hy_not⟩, hy, fun h => absurd h hx0⟩
    choose y₂_x hy₂_x hy₂_0 using hex_y₂
    have hGOS_G₂ := (gos_mod3_lisse_open_curve_descent gP jUP hfU jU_comp B hB hB_ne G₂ C₂ y₂_x hy₂_x
      asSignRep).2.2.2
    have hGOS_G := (gos_mod3_lisse_open_curve_descent gP jUP hfU jU_comp B hB hB_ne G C y_x hy_x
      (asSignRep.comp π₂)).2.2.2
    have hHc_eq : ∀ i : ℤ,
        Module.finrank (ZMod 3) ((HcMod3 fU jU_comp i).obj (descentSheafMod3 G₂ (ULift.{1} (ZMod 3)) asSignRep)) =
        Module.finrank (ZMod 3) ((HcMod3 fU jU_comp i).obj (descentSheafMod3 G (ULift.{1} (ZMod 3)) (asSignRep.comp π₂))) :=
      fun i => ((HcMod3 fU jU_comp i).mapIso (eℒU_G₂.symm ≪≫ eℒU_G)).toLinearEquiv.finrank_eq
    rw [hHc_eq 0, hHc_eq 1, hHc_eq 2] at hGOS_G₂
    have hsum_eq :
        ∑ x ∈ B.attach, Swan.swanConductor (curveRamificationFiltration 2 C.q act (y_x x))
          ((asSignRep.comp π₂).comp (act.stabilizer (y_x x)).subtype) =
        ∑ x ∈ B.attach, Swan.swanConductor (curveRamificationFiltration 2 C₂.q act₂ (y₂_x x))
          (asSignRep.comp (act₂.stabilizer (y₂_x x)).subtype) := by
      linarith
    -- Evaluate LHS sum: only `x = ⟨0, h0_mem⟩` survives!
    have hLHS : ∑ x ∈ B.attach, Swan.swanConductor (curveRamificationFiltration 2 C.q act (y_x x))
          ((asSignRep.comp π₂).comp (act.stabilizer (y_x x)).subtype) =
        Swan.swanConductor (curveRamificationFiltration 2 C.q act (y_x ⟨gmZeroPoint K, h0_mem⟩))
          (Swan.oneDimRep (χ.comp (act.stabilizer (y_x ⟨gmZeroPoint K, h0_mem⟩)).subtype)) := by
      rw [Finset.sum_eq_single ⟨gmZeroPoint K, h0_mem⟩]
      · exact Swan.swanConductor_congr _ ULift.moduleEquiv (fun _ _ => rfl)
      · intro x _ hxne
        exact hSw_χ_zero_ne0 x (fun h => hxne (Subtype.ext h))
      · intro hnot; exact absurd (Finset.mem_attach B ⟨gmZeroPoint K, h0_mem⟩) hnot
    -- Evaluate RHS sum: at `x ≠ 0`, `act₂.stabilizer (y₂_x x) = ⊥`; at `x = 0`, `y₂_x = ∞` has Swan = 1!
    have hRHS : ∑ x ∈ B.attach, Swan.swanConductor (curveRamificationFiltration 2 C₂.q act₂ (y₂_x x))
          (asSignRep.comp (act₂.stabilizer (y₂_x x)).subtype) = 1 := by
      rw [Finset.sum_eq_single ⟨gmZeroPoint K, h0_mem⟩]
      · have hy2eq : y₂_x ⟨gmZeroPoint K, h0_mem⟩ = gmInfPoint K := hy₂_0 ⟨gmZeroPoint K, h0_mem⟩ rfl
        rw [hy2eq]
        have h1 : projectiveLineXChart K ≫ (act₂.iso e1).hom =
            Spec.map (CommRingCat.ofHom (Polynomial.aeval (Polynomial.X + 1 : Polynomial K)).toRingHom) ≫
              projectiveLineXChart K := by
          rw [hact₂_eq_Ψ]; exact hΨ_chart
        obtain ⟨-, hfix_inf, hmult_inf⟩ :=
          projectiveLine_add_one_fixedPointMult K (act₂.iso e1) (act₂.comp_struct e1) h1
        exact swanConductor_asSignRep_eq_one_of_fixedPointMult_two C₂.q act₂ (gmInfPoint K) hfix_inf hmult_inf
      · intro x _ hxne
        have hx_ne0 : x.1 ≠ gmZeroPoint K := fun h => hxne (Subtype.ext h)
        have hy₂_ne_inf : (y₂_x x).1 ≠ projectiveLineInfinity K := by
          intro hinf
          apply hx_ne0; apply Subtype.ext
          have := hy₂_x x; rw [hinf] at this
          exact this.symm.trans hfb_inf
        have hstab_triv : ∀ g : act₂.stabilizer (y₂_x x), g.1 = 1 := fun g => by
          rcases zmod2_eq_zero_or_one (Multiplicative.toAdd g.1) with h0 | h1
          · exact Multiplicative.toAdd.injective h0
          · exfalso
            have heq1 : g.1 = e1 := Multiplicative.toAdd.injective h1
            have hfix : (act₂.iso g.1).hom.base (y₂_x x).1 = (y₂_x x).1 := g.2
            rw [heq1, hact₂_eq_Ψ] at hfix
            exact projectiveLine_add_one_no_fixed_point_ne_infinity K Ψ hΨ_chart
              (y₂_x x) hy₂_ne_inf hfix
        have hcongr : Swan.swanConductor (curveRamificationFiltration 2 C₂.q act₂ (y₂_x x))
            (asSignRep.comp (act₂.stabilizer (y₂_x x)).subtype) =
            Swan.swanConductor (curveRamificationFiltration 2 C₂.q act₂ (y₂_x x))
              (Swan.oneDimRep (asSignChar.comp (act₂.stabilizer (y₂_x x)).subtype)) :=
          Swan.swanConductor_congr _ ULift.moduleEquiv (fun _ _ => rfl)
        rw [hcongr, Swan.swanConductor_oneDimRep_eq_sum]
        have hcb0 : Swan.charBreak (curveRamificationFiltration 2 C₂.q act₂ (y₂_x x))
            (asSignChar.comp (act₂.stabilizer (y₂_x x)).subtype) = 0 := by
          by_contra hne0
          obtain ⟨g, -, hgne⟩ := (Swan.charBreak_spec _ _).1 1 le_rfl (Nat.one_le_iff_ne_zero.mpr hne0)
          exact hgne (by change asSignChar g.1 = 1; rw [hstab_triv g, map_one])
        rw [hcb0]; simp
      · intro hnot; exact absurd (Finset.mem_attach B ⟨gmZeroPoint K, h0_mem⟩) hnot
    linarith
  -- 10. Apply `Swan.two_mul_coinv_add_swan_diff_le` at `x = 0`!
  have h2ne3 : ((2 : ℕ) : ZMod 3) ≠ 0 := by decide
  have hHc2_tw : Module.finrank (ZMod 3) ((HcMod3 fU jU_comp 2).obj (ℱ ⊗ ℒU)) =
      Module.finrank (ZMod 3) (Swan.coinvQuot (Swan.twistRep ρ χ)) := by
    have h1 := ((HcMod3 fU jU_comp 2).mapIso eℱℒ_G).toLinearEquiv.finrank_eq
    have h2 := (gos_mod3_lisse_open_curve_descent gP jUP hfU jU_comp B hB hB_ne G C y_x hy_x
      (Swan.twistRep ρ χ)).2.2.1
    exact h1.trans h2
  have hIneq := Swan.two_mul_coinv_add_swan_diff_le h2ne3
    (curveRamificationFiltration 2 C.q act (y_x ⟨gmZeroPoint K, h0_mem⟩))
    ρ χ (by rw [hSw0_χ])
  rw [hSw0_χ, one_mul, hdimN, ← hHc2_tw] at hIneq
  exact ⟨B, hB, h0_mem, H, inferInstance, inferInstance, G, hG_fin, hG_conn, C, y_x, hy_x,
    N, inferInstance, inferInstance, hN_fin, ρ, χ, hdimN, ⟨eℱ_G⟩, ⟨eℱℒ_G⟩,
    hSw_tw_eq_ne0, hSw0_χ, hIneq⟩

/-- **Master 1D Lisse Twist Inequality on Open Curves `U ⊆ 𝔾_m`**:
For any nonempty open `jU : U ⟶ GmScheme K`, any `γ ≠ 0`, and any locally constant `ZMod 3`-sheaf
`ℱ` of rank `r` on `U`:
`h_c^1(U, ℱ ⊗ ℒ_γ|_U) + h_c^2(U, ℱ ⊗ ℒ_γ|_U) + h_c^2(U, ℱ) ≤ h_c^1(U, ℱ) + r`. -/
theorem lisse_open_gm_as_twist_betti_ineq
    {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    (γ : K) (hγ : γ ≠ 0)
    {U : Scheme.{0}} (jU : U ⟶ GmScheme K) [IsOpenImmersion jU] [Nonempty U]
    (jU_comp : CompactificationOf (Over.mk (jU ≫ gmToSpec K)))
    (r : ℕ) (ℱ : EtaleModules.{0, 0} (ZMod 3) U)
    (hℱ : Stacks.ConstantSheaf.IsLocallyConstantWith (ZMod 3) U.smallEtaleTopology
      (fun M => Module.Finite (ZMod 3) M ∧ Module.finrank (ZMod 3) M = r) ℱ) :
    let fU : U ⟶ Spec (.of K) := jU ≫ gmToSpec K
    haveI : QuasiCompact jU := quasiCompact_of_isOpenImmersion_gm jU
    let ℒU := (etaleModuleInverseImage.{0, 0} (ZMod 3) jU).obj (gmAsSheaf K γ)
    IsZero ((HcMod3 fU jU_comp 0).obj ℱ) ∧
    IsZero ((HcMod3 fU jU_comp 0).obj (ℱ ⊗ ℒU)) ∧
    (∀ i : ℤ, Module.Finite (ZMod 3) ((HcMod3 fU jU_comp i).obj ℱ)) ∧
    (∀ i : ℤ, Module.Finite (ZMod 3) ((HcMod3 fU jU_comp i).obj (ℱ ⊗ ℒU))) ∧
    Module.finrank (ZMod 3) ((HcMod3 fU jU_comp 1).obj (ℱ ⊗ ℒU)) +
      Module.finrank (ZMod 3) ((HcMod3 fU jU_comp 2).obj (ℱ ⊗ ℒU)) +
      Module.finrank (ZMod 3) ((HcMod3 fU jU_comp 2).obj ℱ) ≤
      Module.finrank (ZMod 3) ((HcMod3 fU jU_comp 1).obj ℱ) + r := by
  let fU : U ⟶ Spec (.of K) := jU ≫ gmToSpec K
  have : QuasiCompact jU := quasiCompact_of_isOpenImmersion_gm jU
  have : LocallyOfFiniteType fU := inferInstance
  have : QuasiCompact fU := inferInstance
  have : IsSeparated fU := inferInstance
  let gP : projectiveLine K ⟶ Spec (.of K) := projectiveLine K ↘ Spec (.of K)
  let jUP : U ⟶ projectiveLine K := jU ≫ gmToProjectiveLine K
  have hfU : jUP ≫ gP = fU := by
    dsimp only [jUP, gP, fU]; rw [Category.assoc, gmToProjectiveLine_comp_structureMorphism]
  let ℒU := (etaleModuleInverseImage.{0, 0} (ZMod 3) jU).obj (gmAsSheaf K γ)
  obtain ⟨B, hB, h0_mem, H, _, _, G, hG_fin, hG_conn, C, y_x, hy_x,
    N, _, _, hN_fin, ρ, χ, hdimN, ⟨eℱ_G⟩, ⟨eℱℒ_G⟩, hSw_ne0, _, hIneq⟩ :=
    two_mul_finrank_Hc2_add_swan_diff_le γ hγ jU jU_comp r ℱ hℱ
  have hB_ne : B.Nonempty := ⟨gmZeroPoint K, h0_mem⟩
  obtain ⟨hZero0_ρ, hFin_ρ, _, hGOS_ρ⟩ :=
    gos_mod3_lisse_open_curve_descent gP jUP hfU jU_comp B hB hB_ne G C y_x hy_x ρ
  obtain ⟨hZero0_tw, hFin_tw, _, hGOS_tw⟩ :=
    gos_mod3_lisse_open_curve_descent gP jUP hfU jU_comp B hB hB_ne G C y_x hy_x (Swan.twistRep ρ χ)
  have hfin_ℱ : ∀ i : ℤ,
      Module.finrank (ZMod 3) ((HcMod3 fU jU_comp i).obj ℱ) =
        Module.finrank (ZMod 3) ((HcMod3 fU jU_comp i).obj (descentSheafMod3 G N ρ)) :=
    fun i => ((HcMod3 fU jU_comp i).mapIso eℱ_G).toLinearEquiv.finrank_eq
  have hfin_ℱℒ : ∀ i : ℤ,
      Module.finrank (ZMod 3) ((HcMod3 fU jU_comp i).obj (ℱ ⊗ ℒU)) =
        Module.finrank (ZMod 3) ((HcMod3 fU jU_comp i).obj (descentSheafMod3 G N (Swan.twistRep ρ χ))) :=
    fun i => ((HcMod3 fU jU_comp i).mapIso eℱℒ_G).toLinearEquiv.finrank_eq
  have hZero0_ℱ : IsZero ((HcMod3 fU jU_comp 0).obj ℱ) :=
    hZero0_ρ.of_iso ((HcMod3 fU jU_comp 0).mapIso eℱ_G)
  have hZero0_ℱℒ : IsZero ((HcMod3 fU jU_comp 0).obj (ℱ ⊗ ℒU)) :=
    hZero0_tw.of_iso ((HcMod3 fU jU_comp 0).mapIso eℱℒ_G)
  have h0_ρ : Module.finrank (ZMod 3) ((HcMod3 fU jU_comp 0).obj (descentSheafMod3 G N ρ)) = 0 := by
    have : Subsingleton ((HcMod3 fU jU_comp 0).obj (descentSheafMod3 G N ρ)) :=
      ⟨fun a b =>
        (ConcreteCategory.congr_hom (hZero0_ρ.eq_of_src (𝟙 _) 0) a).trans
          (ConcreteCategory.congr_hom (hZero0_ρ.eq_of_src (𝟙 _) 0) b).symm⟩
    exact Module.finrank_zero_of_subsingleton
  have h0_tw : Module.finrank (ZMod 3) ((HcMod3 fU jU_comp 0).obj (descentSheafMod3 G N (Swan.twistRep ρ χ))) = 0 := by
    have : Subsingleton ((HcMod3 fU jU_comp 0).obj (descentSheafMod3 G N (Swan.twistRep ρ χ))) :=
      ⟨fun a b =>
        (ConcreteCategory.congr_hom (hZero0_tw.eq_of_src (𝟙 _) 0) a).trans
          (ConcreteCategory.congr_hom (hZero0_tw.eq_of_src (𝟙 _) 0) b).symm⟩
    exact Module.finrank_zero_of_subsingleton
  -- Subtract the two GOS formulas: all boundary Swan terms except `x = 0` cancel!
  let act := etaleGaloisCurveAutAction gP jUP hfU G C
  have hsum_diff :
      (∑ x ∈ B.attach, Swan.swanConductor (curveRamificationFiltration 2 C.q act (y_x x))
        ((Swan.twistRep ρ χ).comp (act.stabilizer (y_x x)).subtype)) -
      (∑ x ∈ B.attach, Swan.swanConductor (curveRamificationFiltration 2 C.q act (y_x x))
        (ρ.comp (act.stabilizer (y_x x)).subtype)) =
      Swan.swanConductor (curveRamificationFiltration 2 C.q act (y_x ⟨gmZeroPoint K, h0_mem⟩))
        ((Swan.twistRep ρ χ).comp (act.stabilizer (y_x ⟨gmZeroPoint K, h0_mem⟩)).subtype) -
      Swan.swanConductor (curveRamificationFiltration 2 C.q act (y_x ⟨gmZeroPoint K, h0_mem⟩))
        (ρ.comp (act.stabilizer (y_x ⟨gmZeroPoint K, h0_mem⟩)).subtype) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single ⟨gmZeroPoint K, h0_mem⟩]
    · intro x _ hxne
      rw [hSw_ne0 x (fun h => hxne (Subtype.ext h)), sub_self]
    · intro hnot; exact absurd (Finset.mem_attach B ⟨gmZeroPoint K, h0_mem⟩) hnot
  rw [h0_ρ, Nat.cast_zero, zero_sub, ← hfin_ℱ 1, ← hfin_ℱ 2] at hGOS_ρ
  rw [h0_tw, Nat.cast_zero, zero_sub, ← hfin_ℱℒ 1, ← hfin_ℱℒ 2] at hGOS_tw
  have hineq_Q :
      (Module.finrank (ZMod 3) ((HcMod3 fU jU_comp 1).obj (ℱ ⊗ ℒU)) : ℚ) +
      (Module.finrank (ZMod 3) ((HcMod3 fU jU_comp 2).obj (ℱ ⊗ ℒU)) : ℚ) +
      (Module.finrank (ZMod 3) ((HcMod3 fU jU_comp 2).obj ℱ) : ℚ) ≤
      (Module.finrank (ZMod 3) ((HcMod3 fU jU_comp 1).obj ℱ) : ℚ) + (r : ℚ) := by
    linarith
  refine ⟨hZero0_ℱ, hZero0_ℱℒ,
    fun i => Module.Finite.equiv ((HcMod3 fU jU_comp i).mapIso eℱ_G).toLinearEquiv.symm,
    fun i => Module.Finite.equiv ((HcMod3 fU jU_comp i).mapIso eℱℒ_G).toLinearEquiv.symm, ?_⟩
  exact_mod_cast hineq_Q

end GmAsTwistLisse

end GmArtinSchreier

/-! ## §3. Master 1D Twist Inequality for Constructible `ZMod 3`-Sheaves on `𝔾_m` -/

section GmConstructibleTwist

open MonoidalCategory Opposite CategoryTheory.Pretriangulated New.Cohomology.AffineHyperplaneArrangement
open scoped Polynomial

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Sheaf.monoidalCategory isMonoidal_W_etaleModules
  etaleModuleInverseImageSheafPullbackMonoidal
  etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits
  etaleModuleRestriction_preservesFiniteLimits
  etaleModuleRestriction_preservesFiniteColimits

/-! ### §3A. Triviality of Artin–Schreier Sheaves on Finite `K`-Schemes (`K` Algebraically Closed) -/

/-- If `r² = r + g` has a root in `A`, then `asSheafModN 3 g` is isomorphic to the constant sheaf
`constSheafModN 3 (Spec (.of A))`. -/
lemma nonempty_asSheafModN_iso_const_of_root
    {A : Type} [CommRing A] [Algebra (ZMod 2) A] (g r : A) (hr : r ^ 2 = r + g) :
    Nonempty (asSheafModN 3 g ≅ constSheafModN 3 (Spec (.of A))) := by
  let eRing := asRingEquivProdOfRoot g r hr
  let eSpec : Spec (.of (A × A)) ≅ Spec (.of (Stacks.ArtinSchreier.Ring (ZMod 2) g)) :=
    { hom := Spec.map (CommRingCat.ofHom eRing.toRingHom)
      inv := Spec.map (CommRingCat.ofHom eRing.symm.toRingHom)
      hom_inv_id := by
        rw [← Spec.map_comp, ← Spec.map_id]; congr 1
        exact CommRingCat.hom_ext (RingHom.ext fun x => eRing.apply_symm_apply x)
      inv_hom_id := by
        rw [← Spec.map_comp, ← Spec.map_id]; congr 1
        exact CommRingCat.hom_ext (RingHom.ext fun x => eRing.symm_apply_apply x) }
  let diag : Spec (.of (A × A)) ⟶ Spec (.of A) :=
    Spec.map (CommRingCat.ofHom (algebraMap A (A × A)))
  have hdiag : eSpec.hom ≫ asCoverHom g = diag := by
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun a => eRing.commutes a)
  have : IsIso eSpec.hom := eSpec.isIso_hom
  have hsq : IsPullback diag eSpec.hom (𝟙 (Spec (.of A))) (asCoverHom g) :=
    (IsPullback.of_horiz_isIso (f := asCoverHom g) (g := 𝟙 (Spec (.of A)))
      ⟨by rw [Category.comp_id, hdiag]⟩).flip
  have : IsIntegralHom (asCoverHom g) :=
    ((IsFinite.iff_isIntegralHom_and_locallyOfFiniteType (asCoverHom g)).1 inferInstance).1
  obtain ⟨eBC⟩ := nonempty_inverseImage_cokernel_unit_iso (ZMod 3) (asCoverHom g) (𝟙 (Spec (.of A)))
    eSpec.hom diag hsq (constSheafModN 3 (Spec (.of A)))
  let eId := (etaleModuleInverseImageIdIso.{0, 0} (ZMod 3) (Spec (.of A))).app
    (constSheafModN 3 (Spec (.of A)))
  let eIdCok := (etaleModuleInverseImageIdIso.{0, 0} (ZMod 3) (Spec (.of A))).app
    (asSheafModN 3 g)
  let eTransfer : asSheafModN 3 g ≅
      Limits.cokernel ((etaleModuleInverseImageAdj.{0, 0} (ZMod 3) diag).unit.app
        (constSheafModN 3 (Spec (.of A)))) :=
    eIdCok.symm ≪≫ eBC ≪≫ Limits.cokernel.mapIso _ _ eId
      ((etaleModuleInverseImage.{0, 0} (ZMod 3) diag ⋙
        etaleModuleDirectImage.{0, 0} (ZMod 3) diag).mapIso eId)
      ((etaleModuleInverseImageAdj.{0, 0} (ZMod 3) diag).unit.naturality eId.hom).symm
  obtain ⟨eProd⟩ := nonempty_cokernel_unit_prod_iso (ZMod 3) (constSheafModN 3 (Spec (.of A)))
  exact ⟨eTransfer ≪≫ eProd⟩

/-- Every finite-dimensional commutative algebra `A` over an algebraically closed field `K` of
characteristic `2` solves `r² = r + g` for every `g : A` (Artinian splitting + nilpotent lift). -/
theorem exists_as_root_of_module_finite_algClosed
    {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    {A : Type} [CommRing A] [Algebra K A] [Module.Finite K A] (g : A) :
    ∃ r : A, r ^ 2 = r + g := by
  classical
  have h2K : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have h2A : (2 : A) = 0 := by rw [← map_ofNat (algebraMap K A) 2, h2K, map_zero]
  have hadd_sq : ∀ a b : A, (a + b) ^ 2 = a ^ 2 + b ^ 2 := fun a b => by
    linear_combination a * b * h2A
  have hsum_sq : ∀ (s : Finset ℕ) (f : ℕ → A), (∑ k ∈ s, f k) ^ 2 = ∑ k ∈ s, (f k) ^ 2 := by
    intro s f; induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd_sq, ih]
  have : IsArtinian K A := isArtinian_of_tower K (inferInstance : IsArtinian K A)
  have : IsArtinianRing A := isArtinian_of_tower K (inferInstance : IsArtinian K A)
  let J : Ideal A := (⊥ : Ideal A).jacobson
  obtain ⟨N, hJN⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := A)
  let A_red := A ⧸ J
  have : Module.Finite K A_red := Module.Finite.of_surjective
    (IsScalarTower.toAlgHom K A A_red).toLinearMap Ideal.Quotient.mk_surjective
  have : IsArtinianRing A_red := isArtinian_of_tower K (inferInstance : IsArtinian K A_red)
  have hred : IsReduced A_red := by
    refine ⟨fun x hx => ?_⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.eq_zero_iff_mem]
    change a ∈ sInf {I : Ideal A | ⊥ ≤ I ∧ I.IsMaximal}
    rw [Ideal.mem_sInf]
    rintro M ⟨_, hM⟩
    obtain ⟨m, hm⟩ := hx
    have hpow : a ^ m ∈ J := by rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow]; exact hm
    exact hM.isPrime.mem_of_pow_mem m ((sInf_le ⟨bot_le, hM⟩ : J ≤ M) hpow)
  let ePi := IsArtinianRing.equivPi A_red
  have hfield_root : ∀ I : MaximalSpectrum A_red,
      ∃ r : A_red ⧸ I.asIdeal, r ^ 2 = r + ePi (Ideal.Quotient.mk J g) I := by
    intro I
    let _ : Field (A_red ⧸ I.asIdeal) := Ideal.Quotient.field I.asIdeal
    have : Module.Finite K (A_red ⧸ I.asIdeal) :=
      Module.Finite.of_surjective (IsScalarTower.toAlgHom K A_red (A_red ⧸ I.asIdeal)).toLinearMap
        Ideal.Quotient.mk_surjective
    have hsurj : Function.Surjective (algebraMap K (A_red ⧸ I.asIdeal)) := fun z => by
      have hint : IsIntegral K z := Algebra.IsIntegral.isIntegral z
      have hirr : Irreducible (minpoly K z) := minpoly.irreducible hint
      have hmon : (minpoly K z).Monic := minpoly.monic hint
      have hdeg1 := IsAlgClosed.degree_eq_one_of_irreducible K hirr
      have hX := Polynomial.eq_X_add_C_of_degree_eq_one hdeg1
      rw [hmon.leadingCoeff, Polynomial.C_1, one_mul] at hX
      have haev : Polynomial.aeval z (minpoly K z) = 0 := minpoly.aeval K z
      rw [hX, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at haev
      exact ⟨-(minpoly K z).coeff 0, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left haev).symm⟩
    obtain ⟨c, hc⟩ := hsurj (ePi (Ideal.Quotient.mk J g) I)
    let P : Polynomial K := Polynomial.X ^ 2 - Polynomial.X - Polynomial.C c
    have hdeg : P.degree ≠ 0 := by
      have h1 : (Polynomial.X ^ 2 - Polynomial.X : Polynomial K).natDegree = 2 := by
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp
      have h2 : P.natDegree = 2 := by
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
        · exact h1
        · rw [h1, Polynomial.natDegree_C]; norm_num
      have hne : P ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at h2; omega
      rw [Polynomial.degree_eq_natDegree hne, h2]; norm_num
    obtain ⟨rK, hrK⟩ := IsAlgClosed.exists_root P hdeg
    have hrK' : rK ^ 2 = rK + c := by
      have h0 : rK ^ 2 - rK - c = 0 := by
        simpa [P, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_C] using hrK
      linear_combination h0
    exact ⟨algebraMap K (A_red ⧸ I.asIdeal) rK, by rw [← map_pow, hrK', map_add, hc]⟩
  choose r_comp hr_comp using hfield_root
  obtain ⟨r₀, hr₀⟩ := Ideal.Quotient.mk_surjective (ePi.symm r_comp)
  have hb_mem : r₀ ^ 2 - r₀ - g ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sub, map_pow, hr₀]
    apply ePi.injective; rw [map_zero, map_sub, map_sub, map_pow]
    ext I; simp only [Pi.sub_apply, Pi.pow_apply, Pi.zero_apply, AlgEquiv.apply_symm_apply]
    rw [hr_comp I]; ring
  let b : A := r₀ ^ 2 - r₀ - g
  have hb_nil : b ^ (2 ^ N) = 0 := by
    have hpow_le : b ^ N = 0 := by
      have hmem : b ^ N ∈ J ^ N := Ideal.pow_mem_pow hb_mem N
      rw [hJN, Ideal.zero_eq_bot, Ideal.mem_bot] at hmem; exact hmem
    have hle : N ≤ 2 ^ N := Nat.le_of_lt Nat.lt_two_pow_self
    rw [← Nat.add_sub_of_le hle, pow_add, hpow_le, zero_mul]
  let x : A := ∑ k ∈ Finset.range N, b ^ (2 ^ k)
  have hx_sq : x ^ 2 - x = b := by
    have h1 : x ^ 2 = ∑ k ∈ Finset.range N, b ^ (2 ^ (k + 1)) := by
      dsimp only [x]; rw [hsum_sq]
      exact Finset.sum_congr rfl fun k _ => by rw [← pow_mul, pow_succ]
    have h2 : ∑ k ∈ Finset.range N, (b ^ (2 ^ (k + 1)) - b ^ (2 ^ k)) = b ^ (2 ^ N) - b ^ (2 ^ 0) :=
      Finset.sum_range_sub (fun k => b ^ (2 ^ k)) N
    have hneg : -b = b := by linear_combination -b * h2A
    rw [h1, ← Finset.sum_sub_distrib, h2, hb_nil, pow_zero, pow_one, zero_sub, hneg]
  refine ⟨r₀ + x, ?_⟩
  rw [hadd_sq]
  linear_combination hx_sq + b * h2A

/-- The pullback of ANY Artin–Schreier sheaf `asSheafModN 3 g` to a finite scheme `Z` over an
algebraically closed field `K` of characteristic `2` is trivial (isomorphic to the tensor unit). -/
lemma nonempty_inverseImage_asSheafModN_iso_unit_of_isFinite
    {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    {A : Type} [CommRing A] [Algebra K A]
    {Z : Scheme.{0}} (iZ : Z ⟶ Spec (.of A))
    (fZ : Z ⟶ Spec (.of K)) [IsFinite fZ] :
    letI : Algebra (ZMod 2) A := algebraZMod2OfChar2 K A
    ∀ g : A, Nonempty ((etaleModuleInverseImage.{0, 0} (ZMod 3) iZ).obj (asSheafModN 3 g) ≅
      𝟙_ (EtaleModules.{0, 0} (ZMod 3) Z)) := by
  let _ : Algebra (ZMod 2) A := algebraZMod2OfChar2 K A
  intro g
  have : IsAffineHom fZ := inferInstance
  have : IsAffine Z := isAffine_of_isAffineHom fZ
  let AZ : Type := Γ(Z, ⊤)
  let eZ : Z ≅ Spec (.of AZ) := Z.isoSpec
  let φK : K →+* AZ := (Spec.preimage (eZ.inv ≫ fZ)).hom
  let _ : Algebra K AZ := φK.toAlgebra
  have hfin_map : IsFinite (Spec.map (Spec.preimage (eZ.inv ≫ fZ))) := by
    rw [Spec.map_preimage]; infer_instance
  have hfin_hom : φK.Finite := (IsFinite.SpecMap_iff _).mp hfin_map
  have : Module.Finite K AZ := hfin_hom
  let φA : A →+* AZ := (Spec.preimage (eZ.inv ≫ iZ)).hom
  let _ : Algebra (ZMod 2) AZ := algebraZMod2OfChar2 K AZ
  obtain ⟨r, hr⟩ := exists_as_root_of_module_finite_algClosed (K := K) (A := AZ) (φA g)
  obtain ⟨eRoot⟩ := nonempty_asSheafModN_iso_const_of_root (φA g) r hr
  obtain ⟨eInv⟩ := nonempty_inverseImage_asSheafModN_iso 3 φA g (φA g) rfl
  have hfac : eZ.inv ≫ iZ = Spec.map (CommRingCat.ofHom φA) :=
    (Spec.map_preimage (eZ.inv ≫ iZ)).symm
  have hfac' : eZ.hom ≫ Spec.map (CommRingCat.ofHom φA) = iZ := by
    rw [← hfac, Iso.hom_inv_id_assoc]
  let e1 : (etaleModuleInverseImage.{0, 0} (ZMod 3) iZ).obj (asSheafModN 3 g) ≅
      (etaleModuleInverseImage.{0, 0} (ZMod 3) eZ.hom).obj
        ((etaleModuleInverseImage.{0, 0} (ZMod 3) (Spec.map (CommRingCat.ofHom φA))).obj (asSheafModN 3 g)) :=
    (etaleModuleInverseImageCompIso'.{0, 0} (ZMod 3) eZ.hom
      (Spec.map (CommRingCat.ofHom φA)) iZ hfac'.symm).app (asSheafModN 3 g)
  let e2 : (etaleModuleInverseImage.{0, 0} (ZMod 3) eZ.hom).obj (constSheafModN 3 (Spec (.of AZ))) ≅
      constSheafModN 3 Z :=
    (etaleModuleInverseImageConstantIso.{0, 0} (ZMod 3) eZ.hom).app _
  exact ⟨e1 ≪≫ (etaleModuleInverseImage.{0, 0} (ZMod 3) eZ.hom).mapIso (eInv ≪≫ eRoot) ≪≫
    e2 ≪≫ constSheafMod3IsoTensorUnit Z⟩

/-- The pullback of `gmAsSheaf K γ` to any finite `K`-subscheme `iZ : Z ⟶ GmScheme K` is trivial. -/
lemma nonempty_inverseImage_gmAsSheaf_iso_unit_of_isFinite
    {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    (γ : K) {Z : Scheme.{0}} (iZ : Z ⟶ GmScheme K) [IsFinite (iZ ≫ gmToSpec K)] :
    Nonempty ((etaleModuleInverseImage.{0, 0} (ZMod 3) iZ).obj (gmAsSheaf K γ) ≅
      𝟙_ (EtaleModules.{0, 0} (ZMod 3) Z)) :=
  nonempty_inverseImage_asSheafModN_iso_unit_of_isFinite iZ (iZ ≫ gmToSpec K) (gmAsElem K γ)

/-! ### §3B. Constructible `ZMod 3`-Sheaves on `𝔾_m` -/

private lemma isLocallyConstantWith_mono {X : Scheme.{0}}
    {Q₁ Q₂ : ModuleCat.{1} (ZMod 3) → Prop} (hQ : ∀ M, Q₁ M → Q₂ M)
    {ℱ : EtaleModules.{0, 0} (ZMod 3) X}
    (hℱ : Stacks.ConstantSheaf.IsLocallyConstantWith (ZMod 3) X.smallEtaleTopology Q₁ ℱ) :
    Stacks.ConstantSheaf.IsLocallyConstantWith (ZMod 3) X.smallEtaleTopology Q₂ ℱ := by
  intro W
  obtain ⟨I, V, f, hcov, hloc⟩ := hℱ W
  exact ⟨I, V, f, hcov, fun i => let ⟨M, hM, eM⟩ := hloc i; ⟨M, hQ M hM, eM⟩⟩

/-- A `ZMod 3`-sheaf `ℳ` on `𝔾_m = Spec K[t, t⁻¹]` is curve-constructible of generic rank `r`
if there is a nonempty open `jU : U ⟶ 𝔾_m` with complementary finite closed subscheme
`iZ : Z ⟶ 𝔾_m` (`IsFinite (iZ ≫ gmToSpec K)`) such that `jU⁻¹ ℳ` is locally constant of rank `r`
and `Γ(Z, iZ⁻¹ ℳ)` is finite-dimensional over `ZMod 3`. -/
def IsGmConstructible (K : Type) [Field K]
    (ℳ : EtaleModules.{0, 0} (ZMod 3) (GmScheme K)) (r : ℕ) : Prop :=
  ∃ (U Z : Scheme.{0}) (jU : U ⟶ GmScheme K) (iZ : Z ⟶ GmScheme K)
    (_ : IsOpenImmersion jU) (_ : Nonempty U) (_ : IsClosedImmersion iZ),
    Set.range jU.base = (Set.range iZ.base)ᶜ ∧
    IsFinite (iZ ≫ gmToSpec K) ∧
    Stacks.ConstantSheaf.IsLocallyConstantWith (ZMod 3) U.smallEtaleTopology
      (fun M => Module.Finite (ZMod 3) M ∧ Module.finrank (ZMod 3) M = r)
      ((etaleModuleInverseImage.{0, 0} (ZMod 3) jU).obj ℳ) ∧
    Module.Finite (ZMod 3)
      ((etaleModuleGlobalSections.{0, 0} (ZMod 3) Z).obj
        ((etaleModuleInverseImage.{0, 0} (ZMod 3) iZ).obj ℳ))

/-- Standard open-closed decomposition of `𝔾_m` defined by a nonzero polynomial `f : K[t]`:
`U = D(f) = Spec (Localization.Away fGm)` and `Z = V(f) = Spec (GmRing K ⧸ span {fGm})`. -/
lemma gm_awayPoly_openClosed (K : Type) [Field K] (f : Polynomial K) (hf : f ≠ 0) :
    let fGm : GmRing K := algebraMap (Polynomial K) (GmRing K) f
    let U : Scheme.{0} := Spec (.of (Localization.Away fGm))
    let Z : Scheme.{0} := Spec (.of (GmRing K ⧸ Ideal.span {fGm}))
    let jU : U ⟶ GmScheme K := Spec.map (CommRingCat.ofHom (algebraMap (GmRing K) (Localization.Away fGm)))
    let iZ : Z ⟶ GmScheme K := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {fGm})))
    IsOpenImmersion jU ∧ Nonempty U ∧ IsClosedImmersion iZ ∧
    Set.range jU.base = (Set.range iZ.base)ᶜ ∧
    IsFinite (iZ ≫ gmToSpec K) := by
  intro fGm U Z jU iZ
  have hjU : IsOpenImmersion jU := IsOpenImmersion.of_isLocalization fGm
  have hiZ : IsClosedImmersion iZ :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have hfGm_ne : fGm ≠ 0 := by
    intro h0
    exact hf (IsLocalization.injective (GmRing K)
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero Polynomial.X_ne_zero))
      (h0.trans (map_zero _).symm))
  have hDomU : IsDomain (Localization.Away fGm) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (Localization.Away fGm)
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hfGm_ne))
  have hNE_U : Nonempty U := ⟨⟨⊥, Ideal.isPrime_bot⟩⟩
  have hcompl : Set.range jU.base = (Set.range iZ.base)ᶜ := by
    ext p
    have hD : p ∈ Set.range jU.base ↔ fGm ∉ p.asIdeal := by
      let p' : PrimeSpectrum (GmRing K) := p
      have h := Set.ext_iff.mp (PrimeSpectrum.localization_away_comap_range (Localization.Away fGm) fGm) p'
      rw [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen] at h
      exact h
    have hZ : p ∈ Set.range iZ.base ↔ fGm ∈ p.asIdeal := by
      constructor
      · rintro ⟨q, rfl⟩
        let q' : PrimeSpectrum (GmRing K ⧸ Ideal.span {fGm}) := q
        change Ideal.Quotient.mk (Ideal.span {fGm}) fGm ∈ q'.asIdeal
        have h0 : Ideal.Quotient.mk (Ideal.span {fGm}) fGm = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
        rw [h0]
        exact q'.asIdeal.zero_mem
      · intro hfmem
        have hle : Ideal.span {fGm} ≤ p.asIdeal := by rw [Ideal.span_le]; simpa using hfmem
        have hker : RingHom.ker (Ideal.Quotient.mk (Ideal.span {fGm})) ≤ p.asIdeal := by
          rw [Ideal.mk_ker]; exact hle
        have : p.asIdeal.IsPrime := p.isPrime
        have : (Ideal.map (Ideal.Quotient.mk (Ideal.span {fGm})) p.asIdeal).IsPrime :=
          Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
        refine ⟨⟨Ideal.map (Ideal.Quotient.mk (Ideal.span {fGm})) p.asIdeal, inferInstance⟩, ?_⟩
        apply PrimeSpectrum.ext
        change Ideal.comap (Ideal.Quotient.mk (Ideal.span {fGm}))
          (Ideal.map (Ideal.Quotient.mk (Ideal.span {fGm})) p.asIdeal) = p.asIdeal
        rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, sup_eq_left]
        exact hker
    rw [hD, Set.mem_compl_iff, hZ]
  have hfinZ : IsFinite (iZ ≫ gmToSpec K) := by
    have hcomp : iZ ≫ gmToSpec K =
        Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mk (Ideal.span {fGm})).comp (algebraMap K (GmRing K)))) := by
      dsimp only [iZ, gmToSpec]; rw [← Spec.map_comp]; rfl
    rw [hcomp, IsFinite.SpecMap_iff]
    let A := Polynomial K ⧸ Ideal.span {f}
    let B := GmRing K ⧸ Ideal.span {fGm}
    let φ : A →ₐ[K] B :=
      Ideal.Quotient.liftₐ (Ideal.span {f})
        ((Ideal.Quotient.mkₐ K (Ideal.span {fGm})).comp (IsScalarTower.toAlgHom K (Polynomial K) (GmRing K)))
        (fun a ha => by
          rw [Ideal.mem_span_singleton] at ha
          obtain ⟨q, rfl⟩ := ha
          change Ideal.Quotient.mk (Ideal.span {fGm}) (algebraMap (Polynomial K) (GmRing K) (f * q)) = 0
          rw [map_mul, Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
    have : Module.Finite K A := (AdjoinRoot.powerBasis hf).finite
    let xB : B := Ideal.Quotient.mk (Ideal.span {fGm}) (algebraMap (Polynomial K) (GmRing K) Polynomial.X)
    have hxB_unit : IsUnit xB :=
      (IsLocalization.Away.algebraMap_isUnit (S := GmRing K) (Polynomial.X : Polynomial K)).map
        (Ideal.Quotient.mk (Ideal.span {fGm}))
    have hsurj : Function.Surjective φ := by
      intro b
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective b
      obtain ⟨n, p, hr⟩ := IsLocalization.Away.surj (Polynomial.X : Polynomial K) r
      have hxB_inv_mem : (hxB_unit.unit⁻¹ : Bˣ).val ∈ Set.range φ := by
        let xA : A := Ideal.Quotient.mk (Ideal.span {f}) Polynomial.X
        have hint : IsIntegral K xA := Algebra.IsIntegral.isIntegral xA
        let P : Polynomial K := minpoly K xA
        have hP_ne : P ≠ 0 := minpoly.ne_zero hint
        have hP_eval : Polynomial.aeval xB P = 0 := by
          have h1 : Polynomial.aeval xA P = 0 := minpoly.aeval K xA
          have h2 : Polynomial.aeval (φ xA) P = φ (Polynomial.aeval xA P) := Polynomial.aeval_algHom_apply φ xA P
          change Polynomial.aeval (φ xA) P = 0
          rw [h2, h1, map_zero]
        let m := P.rootMultiplicity 0
        have hdvd : Polynomial.X ^ m ∣ P := by simpa using Polynomial.pow_rootMultiplicity_dvd P 0
        obtain ⟨Q, hPQ⟩ := hdvd
        have hQ0 : Q.coeff 0 ≠ 0 := by
          intro hc0
          have hX_dvd : Polynomial.X ∣ Q := by rw [Polynomial.X_dvd_iff]; exact hc0
          obtain ⟨Q', rfl⟩ := hX_dvd
          have hpow1 : Polynomial.X ^ (m + 1) ∣ P := ⟨Q', by rw [hPQ, pow_succ]; ring⟩
          have hle : m + 1 ≤ P.rootMultiplicity 0 :=
            (Polynomial.le_rootMultiplicity_iff hP_ne).mpr (by simpa using hpow1)
          omega
        have hQ_eval : Polynomial.aeval xB Q = 0 := by
          have h1 : xB ^ m * Polynomial.aeval xB Q = 0 := by
            have hXm : Polynomial.aeval xB ((Polynomial.X : Polynomial K) ^ m) = xB ^ m := by
              rw [map_pow, Polynomial.aeval_X]
            rw [← hXm, ← map_mul, ← hPQ]; exact hP_eval
          exact (hxB_unit.pow m).mul_right_eq_zero.mp h1
        have hQ_split : Q = Polynomial.C (Q.coeff 0) + Polynomial.X * Q.divX := by
          rw [add_comm, Polynomial.X_mul_divX_add]
        let inv_poly : Polynomial K := -(Polynomial.C (Q.coeff 0)⁻¹) * Q.divX
        have hmul1 : xB * Polynomial.aeval xB inv_poly = 1 := by
          have h1 := hQ_eval
          rw [hQ_split, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at h1
          have h2 : Polynomial.aeval xB inv_poly = -(algebraMap K B (Q.coeff 0)⁻¹) * Polynomial.aeval xB Q.divX := by
            simp [inv_poly]; ring
          rw [h2]
          have h3 : algebraMap K B (Q.coeff 0) * (xB * (-(algebraMap K B (Q.coeff 0)⁻¹) * Polynomial.aeval xB Q.divX)) =
              algebraMap K B (Q.coeff 0) * 1 := by
            calc _ = -(algebraMap K B (Q.coeff 0) * algebraMap K B (Q.coeff 0)⁻¹) * (xB * Polynomial.aeval xB Q.divX) := by ring
              _ = -(1 : B) * (xB * Polynomial.aeval xB Q.divX) := by rw [← map_mul, mul_inv_cancel₀ hQ0, map_one]
              _ = algebraMap K B (Q.coeff 0) * 1 := by linear_combination -h1
          exact ((isUnit_iff_ne_zero.mpr hQ0).map (algebraMap K B)).mul_left_cancel h3
        have hinv_eq : (hxB_unit.unit⁻¹ : Bˣ).val = Polynomial.aeval xB inv_poly :=
          hxB_unit.mul_left_cancel (hxB_unit.unit.mul_inv.trans hmul1.symm)
        refine ⟨Polynomial.aeval xA inv_poly, ?_⟩
        rw [hinv_eq]
        exact (Polynomial.aeval_algHom_apply φ xA inv_poly).symm
      obtain ⟨y, hy⟩ := hxB_inv_mem
      refine ⟨Ideal.Quotient.mk (Ideal.span {f}) p * y ^ n, ?_⟩
      rw [map_mul, map_pow, hy]
      have hr' : Ideal.Quotient.mk (Ideal.span {fGm}) r * xB ^ n =
          φ (Ideal.Quotient.mk (Ideal.span {f}) p) := by
        have h := congrArg (Ideal.Quotient.mk (Ideal.span {fGm})) hr
        rw [map_mul, map_pow] at h
        exact h
      have hxb1 : xB * (hxB_unit.unit⁻¹ : Bˣ).val = 1 := hxB_unit.unit.mul_inv
      calc φ (Ideal.Quotient.mk (Ideal.span {f}) p) * ((hxB_unit.unit⁻¹ : Bˣ).val) ^ n
          = (Ideal.Quotient.mk (Ideal.span {fGm}) r * xB ^ n) * ((hxB_unit.unit⁻¹ : Bˣ).val) ^ n := by rw [hr']
        _ = Ideal.Quotient.mk (Ideal.span {fGm}) r * (xB * (hxB_unit.unit⁻¹ : Bˣ).val) ^ n := by rw [mul_assoc, ← mul_pow]
        _ = Ideal.Quotient.mk (Ideal.span {fGm}) r := by rw [hxb1, one_pow, mul_one]
    have hfinB : Module.Finite K B := Module.Finite.of_surjective φ.toLinearMap hsurj
    exact RingHom.finite_algebraMap.mpr hfinB
  exact ⟨hjU, hNE_U, hiZ, hcompl, hfinZ⟩

/-- Convenient constructor for `IsGmConstructible` from a nonzero polynomial `f : K[t]` giving the
lisse locus `D(f) ⊆ 𝔾_m`. -/
lemma isGmConstructible_of_awayPoly {K : Type} [Field K]
    (ℳ : EtaleModules.{0, 0} (ZMod 3) (GmScheme K)) (r : ℕ)
    (f : Polynomial K) (hf : f ≠ 0)
    (hU : Stacks.ConstantSheaf.IsLocallyConstantWith (ZMod 3)
      (Spec (.of (Localization.Away (algebraMap (Polynomial K) (GmRing K) f)))).smallEtaleTopology
      (fun M => Module.Finite (ZMod 3) M ∧ Module.finrank (ZMod 3) M = r)
      ((etaleModuleInverseImage.{0, 0} (ZMod 3)
        (Spec.map (CommRingCat.ofHom (algebraMap (GmRing K) (Localization.Away (algebraMap (Polynomial K) (GmRing K) f)))))).obj ℳ))
    (hZ : Module.Finite (ZMod 3)
      ((etaleModuleGlobalSections.{0, 0} (ZMod 3)
        (Spec (.of (GmRing K ⧸ Ideal.span {algebraMap (Polynomial K) (GmRing K) f})))).obj
        ((etaleModuleInverseImage.{0, 0} (ZMod 3)
          (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {algebraMap (Polynomial K) (GmRing K) f}))))).obj ℳ))) :
    IsGmConstructible K ℳ r := by
  obtain ⟨hjU, hNE, hiZ, hcompl, hfinZ⟩ := gm_awayPoly_openClosed K f hf
  exact ⟨_, _, _, _, hjU, hNE, hiZ, hcompl, hfinZ, hU, hZ⟩

/-- Constructibility of generic rank `r` on `𝔾_m` is preserved by tensoring with `gmAsSheaf K γ`
(`γ ≠ 0`). -/
lemma IsGmConstructible.tensor_gmAsSheaf
    {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    {ℳ : EtaleModules.{0, 0} (ZMod 3) (GmScheme K)} {r : ℕ}
    (hℳ : IsGmConstructible K ℳ r) (γ : K) (hγ : γ ≠ 0) :
    IsGmConstructible K (ℳ ⊗ gmAsSheaf K γ) r := by
  obtain ⟨U, Z, jU, iZ, hjU, hNE, hiZ, hcompl, hfinZ, hlocU, hfinΓZ⟩ := hℳ
  refine ⟨U, Z, jU, iZ, hjU, hNE, hiZ, hcompl, hfinZ, ?_, ?_⟩
  · have hℒU : Stacks.ConstantSheaf.IsLocallyConstantWith (ZMod 3) U.smallEtaleTopology
        (fun M => Module.Finite (ZMod 3) M ∧ Module.finrank (ZMod 3) M = 1)
        ((etaleModuleInverseImage.{0, 0} (ZMod 3) jU).obj (gmAsSheaf K γ)) :=
      isLocallyConstantWith_inverseImage (ZMod 3) _ jU (isLocallyConstantWith_rank_one_gmAsSheaf K γ hγ)
    have hTen := isLocallyConstantWith_tensor (ZMod 3) _ _ hlocU hℒU
    have hTen' : Stacks.ConstantSheaf.IsLocallyConstantWith (ZMod 3) U.smallEtaleTopology
        (fun M => Module.Finite (ZMod 3) M ∧ Module.finrank (ZMod 3) M = r)
        ((etaleModuleInverseImage.{0, 0} (ZMod 3) jU).obj ℳ ⊗
          (etaleModuleInverseImage.{0, 0} (ZMod 3) jU).obj (gmAsSheaf K γ)) :=
      isLocallyConstantWith_mono (fun M ⟨E₁, E₂, ⟨hF₁, hD₁⟩, ⟨hF₂, hD₂⟩, hEq⟩ => by
        subst hEq
        refine ⟨inferInstanceAs (Module.Finite (ZMod 3) (TensorProduct (ZMod 3) E₁ E₂)), ?_⟩
        change Module.finrank (ZMod 3) (TensorProduct (ZMod 3) E₁ E₂) = r
        rw [Module.finrank_tensorProduct, hD₁, hD₂, mul_one]) hTen
    exact isLocallyConstantWith_of_iso hTen'
      (Functor.Monoidal.μIso (etaleModuleInverseImage.{0, 0} (ZMod 3) jU) ℳ (gmAsSheaf K γ))
  · obtain ⟨eTriv⟩ := nonempty_inverseImage_gmAsSheaf_iso_unit_of_isFinite γ iZ
    let eZ : (etaleModuleInverseImage.{0, 0} (ZMod 3) iZ).obj (ℳ ⊗ gmAsSheaf K γ) ≅
        (etaleModuleInverseImage.{0, 0} (ZMod 3) iZ).obj ℳ :=
      (Functor.Monoidal.μIso (etaleModuleInverseImage.{0, 0} (ZMod 3) iZ) ℳ (gmAsSheaf K γ)).symm ≪≫
        whiskerLeftIso _ eTriv ≪≫ ρ_ _
    exact Module.Finite.equiv ((etaleModuleGlobalSections.{0, 0} (ZMod 3) Z).mapIso eZ).toLinearEquiv.symm

/-! ### §3C. Punctual Decomposition, Open–Closed Exact Sequences, and Master 1D Twist Inequality -/

private lemma shortExact_cokernel_of_mono {C : Type*} [Category* C] [Abelian C]
    {A B : C} (φ : A ⟶ B) [Mono φ] :
    (ShortComplex.mk φ (Limits.cokernel.π φ) (Limits.cokernel.condition φ)).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel φ) inferInstance inferInstance

private lemma mono_cokernel_desc_of_kernel {C : Type*} [Category* C] [Abelian C]
    {A B : C} (η : A ⟶ B) :
    Mono (Limits.cokernel.desc (Limits.kernel.ι η) η (Limits.kernel.condition η)) := by
  have hm_eq : Limits.cokernel.desc (Limits.kernel.ι η) η (Limits.kernel.condition η) =
      Abelian.coimageImageComparison η ≫ Abelian.image.ι η := by
    rw [← cancel_epi (Limits.cokernel.π (Limits.kernel.ι η)), Limits.cokernel.π_desc]
    exact (Abelian.coimage_image_factorisation η).symm
  rw [hm_eq]; infer_instance

private lemma mono_comp_of_epi_factor {C : Type*} [Category* C]
    {A B D E : C} (π : A ⟶ B) [Epi π] (m : B ⟶ D) [Mono m] (e : D ≅ E) (u : B ⟶ E)
    (h : π ≫ u = π ≫ m ≫ e.hom) : Mono u := by
  have hu : u = m ≫ e.hom := (cancel_epi π).mp h
  rw [hu]; exact mono_comp m e.hom

/-- Canonical punctual-vs-no-punctual-sections short exact sequence `0 → M₀ → ℳ → Q → 0`
relative to an open immersion `jU : U ⟶ X`, compatible with any self-dual locally free twist `ℒ`. -/
lemma exists_punctual_quotient_decomp
    {X U : Scheme.{0}} (jU : U ⟶ X) [IsOpenImmersion jU]
    (ℳ ℒ : EtaleModules.{0, 0} (ZMod 3) X)
    (hℒ_lf : IsLocallyFreeEtaleModule (ZMod 3) ℒ)
    (eSelf : ℒ ⊗ ℒ ≅ 𝟙_ (EtaleModules.{0, 0} (ZMod 3) X)) :
    ∃ (M₀ Q : EtaleModules.{0, 0} (ZMod 3) X)
      (S : ShortComplex (EtaleModules.{0, 0} (ZMod 3) X)),
      S.X₁ = M₀ ∧ S.X₂ = ℳ ∧ S.X₃ = Q ∧ S.ShortExact ∧
      IsZero ((etaleModuleInverseImage.{0, 0} (ZMod 3) jU).obj M₀) ∧
      Nonempty ((etaleModuleInverseImage.{0, 0} (ZMod 3) jU).obj ℳ ≅
        (etaleModuleInverseImage.{0, 0} (ZMod 3) jU).obj Q) ∧
      Mono ((etaleModuleInverseImageAdj.{0, 0} (ZMod 3) jU).unit.app Q) ∧
      (S.map (MonoidalCategory.tensorRight ℒ)).ShortExact ∧
      IsZero ((etaleModuleInverseImage.{0, 0} (ZMod 3) jU).obj (M₀ ⊗ ℒ)) ∧
      Nonempty ((etaleModuleInverseImage.{0, 0} (ZMod 3) jU).obj (ℳ ⊗ ℒ) ≅
        (etaleModuleInverseImage.{0, 0} (ZMod 3) jU).obj (Q ⊗ ℒ)) ∧
      Mono ((etaleModuleInverseImageAdj.{0, 0} (ZMod 3) jU).unit.app (Q ⊗ ℒ)) := by
  let adj := etaleModuleInverseImageAdj.{0, 0} (ZMod 3) jU
  let I := etaleModuleInverseImage.{0, 0} (ZMod 3) jU
  let η : ℳ ⟶ (etaleModuleDirectImage.{0, 0} (ZMod 3) jU).obj (I.obj ℳ) := adj.unit.app ℳ
  let M₀ := Limits.kernel η
  let Q := Limits.cokernel (Limits.kernel.ι η)
  let S : ShortComplex (EtaleModules.{0, 0} (ZMod 3) X) :=
    ShortComplex.mk (Limits.kernel.ι η) (Limits.cokernel.π (Limits.kernel.ι η))
      (Limits.cokernel.condition _)
  have hS : S.ShortExact := shortExact_cokernel_of_mono (Limits.kernel.ι η)
  have hm : Mono (I.map η) := @IsSplitMono.mono _ _ _ _ _
    (IsSplitMono.mk' ⟨adj.counit.app (I.obj ℳ), adj.left_triangle_components ℳ⟩)
  have hM₀_zero : IsZero (I.obj M₀) :=
    (@isZero_kernel_of_mono _ _ _ _ _ _ hm _).of_iso (PreservesKernel.iso I η)
  have hSI : (S.map I).ShortExact := hS.map_of_exact I
  have hIso_IQ : IsIso (I.map (Limits.cokernel.π (Limits.kernel.ι η))) :=
    hSI.isIso_g_iff.mpr hM₀_zero
  let eIQ : I.obj ℳ ≅ I.obj Q := @asIso _ _ _ _ _ hIso_IQ
  have hQ_mono : Mono (adj.unit.app Q) := by
    let m : Q ⟶ (etaleModuleDirectImage.{0, 0} (ZMod 3) jU).obj (I.obj ℳ) :=
      Limits.cokernel.desc (Limits.kernel.ι η) η (Limits.kernel.condition η)
    have : Mono m := mono_cokernel_desc_of_kernel η
    have : Epi (Limits.cokernel.π (Limits.kernel.ι η)) := hS.epi_g
    refine mono_comp_of_epi_factor (Limits.cokernel.π (Limits.kernel.ι η)) m
      ((etaleModuleDirectImage.{0, 0} (ZMod 3) jU).mapIso eIQ) (adj.unit.app Q) ?_
    rw [← Category.assoc, Limits.cokernel.π_desc]
    exact adj.unit.naturality (Limits.cokernel.π (Limits.kernel.ι η))
  have hExactT := additive_preservesFiniteLimits_preservesFiniteColimits_tensorRight_of_isLocallyConstantWith ℒ hℒ_lf
  have : (MonoidalCategory.tensorRight ℒ).Additive := hExactT.1
  have : PreservesFiniteLimits (MonoidalCategory.tensorRight ℒ) := hExactT.2.1
  have : PreservesFiniteColimits (MonoidalCategory.tensorRight ℒ) := hExactT.2.2
  have hST : (S.map (MonoidalCategory.tensorRight ℒ)).ShortExact :=
    hS.map_of_exact (MonoidalCategory.tensorRight ℒ)
  have hExactIT :=
    additive_preservesFiniteLimits_preservesFiniteColimits_tensorRight_of_isLocallyConstantWith
      (I.obj ℒ) (isLocallyFreeEtaleModule_inverseImage (ZMod 3) jU hℒ_lf)
  have : (MonoidalCategory.tensorRight (I.obj ℒ)).Additive := hExactIT.1
  have hM₀L_zero : IsZero (I.obj (M₀ ⊗ ℒ)) :=
    IsZero.of_iso (Functor.map_isZero (MonoidalCategory.tensorRight (I.obj ℒ)) hM₀_zero)
      (Functor.Monoidal.μIso I M₀ ℒ).symm
  have hIso_IQL : IsIso (I.map ((Limits.cokernel.π (Limits.kernel.ι η)) ▷ ℒ)) :=
    (hST.map_of_exact I).isIso_g_iff.mpr hM₀L_zero
  let eIQL : I.obj (ℳ ⊗ ℒ) ≅ I.obj (Q ⊗ ℒ) := @asIso _ _ _ _ _ hIso_IQL
  let eQLL : (Q ⊗ ℒ) ⊗ ℒ ≅ Q := (α_ Q ℒ ℒ) ≪≫ whiskerLeftIso Q eSelf ≪≫ ρ_ Q
  have hQL_mono : Mono (adj.unit.app (Q ⊗ ℒ)) :=
    mono_etaleModuleInverseImageAdj_unit_app_of_tensor_iso (ZMod 3) jU hℒ_lf hℒ_lf eSelf eQLL hQ_mono
  exact ⟨M₀, Q, S, rfl, rfl, rfl, hS, hM₀_zero, ⟨eIQ⟩, hQ_mono, hST, hM₀L_zero, ⟨eIQL⟩, hQL_mono⟩

/-- Vanishing of `H_c^0(X, G)` for a sheaf `G` with no sections supported off a connected dense
open `V₀ ⊆ X` on which `G` is locally constant, when `jX.immersion` does not have closed image. -/
lemma isZero_HcMod3_zero_of_mono_unit
    (Q : ModuleCat.{1} (ZMod 3) → Prop)
    {K : Type} [Field K] [IsSepClosed K]
    {X V₀ : Scheme.{0}}
    (fX : X ⟶ Spec (.of K)) [LocallyOfFiniteType fX] [QuasiCompact fX] [IsSeparated fX]
    (jX : CompactificationOf (Over.mk fX))
    (hjX : ¬ IsClosed (Set.range jX.immersion))
    (i : V₀ ⟶ X) [IsOpenImmersion i] [ConnectedSpace V₀] (hd : Dense (Set.range i))
    (G : EtaleModules.{0, 0} (ZMod 3) X)
    (hG : Stacks.ConstantSheaf.IsLocallyConstantWith (ZMod 3) V₀.smallEtaleTopology Q
      ((etaleModuleInverseImage.{0, 0} (ZMod 3) i).obj G))
    (hη : Mono ((etaleModuleInverseImageAdj.{0, 0} (ZMod 3) i).unit.app G)) :
    IsZero ((HcMod3 fX jX 0).obj G) := by
  have hH0 : IsZero ((DerivedCategory.Plus.homologyFunctor _ 0).obj
      ((derivedLowerShriek.{0, 0} fX jX (ZMod 3)).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj G))) :=
    isZero_homology_zero_derivedLowerShriek_of_mono_unit (ZMod 3) Q K fX jX hjX i hd G hG hη
  let Γ := etaleModuleGlobalSections.{0, 0} (ZMod 3) (Spec (.of K))
  have hIso := (Stacks.DerivedFunctor.exactRightDerivedPlusHomologyIso Γ 0).app
    ((derivedLowerShriek.{0, 0} fX jX (ZMod 3)).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj G))
  exact (Functor.map_isZero Γ hH0).of_iso hIso

/-- The open–closed distinguished triangle in `DerivedCategory (ModuleCat (ZMod 3))` for `RΓ_c`. -/
lemma exists_distTriang_HcMod3_openClosed
    {K : Type} [Field K] {X U Z : Scheme.{0}}
    (fX : X ⟶ Spec (.of K)) [LocallyOfFiniteType fX] [QuasiCompact fX] [IsSeparated fX]
    (jX : CompactificationOf (Over.mk fX))
    (jU : U ⟶ X) [IsOpenImmersion jU]
    (iZ : Z ⟶ X) [IsClosedImmersion iZ]
    (hij : Set.range jU.base = (Set.range iZ.base)ᶜ)
    [LocallyOfFiniteType (jU ≫ fX)] [QuasiCompact (jU ≫ fX)] [IsSeparated (jU ≫ fX)]
    [LocallyOfFiniteType (iZ ≫ fX)] [QuasiCompact (iZ ≫ fX)] [IsSeparated (iZ ≫ fX)]
    (ℳ : EtaleModules.{0, 0} (ZMod 3) X) :
    let TU := (compactlySupportedCohomology.{0, 0} K (jU ≫ fX) (jX.restrictOpen jU) (ZMod 3) ⋙
      DerivedCategory.Plus.ι).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj ((etaleModuleInverseImage.{0, 0} (ZMod 3) jU).obj ℳ))
    let TX := (compactlySupportedCohomology.{0, 0} K fX jX (ZMod 3) ⋙
      DerivedCategory.Plus.ι).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj ℳ)
    let TZ := (compactlySupportedCohomology.{0, 0} K (iZ ≫ fX) (jX.restrictClosed iZ) (ZMod 3) ⋙
      DerivedCategory.Plus.ι).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj ((etaleModuleInverseImage.{0, 0} (ZMod 3) iZ).obj ℳ))
    ∃ (a : TU ⟶ TX) (b : TX ⟶ TZ) (c : TZ ⟶ TU⟦(1 : ℤ)⟧),
      Triangle.mk a b c ∈ distTriang (DerivedCategory (ModuleCat.{1} (ZMod 3))) := by
  intro TU TX TZ
  let K0 := (DerivedCategory.Plus.singleFunctor (EtaleModules.{0, 0} (ZMod 3) X) 0).obj ℳ
  obtain ⟨a₀, b₀, c₀, hT₀⟩ := exists_distTriang_derivedLowerShriek_openClosed_plus (ZMod 3) jX jU iZ hij K0
  let RΓ : DerivedCategory.Plus (EtaleModules.{0, 0} (ZMod 3) (Spec (.of K))) ⥤
      DerivedCategory (ModuleCat.{1} (ZMod 3)) :=
    etaleModuleDerivedGlobalSections.{0, 0} (ZMod 3) (Spec (.of K)) ⋙ DerivedCategory.Plus.ι
  have hT₁ := RΓ.map_distinguished _ hT₀
  let eU_single : (etaleModuleRestriction.{0, 0} (ZMod 3) jU).mapDerivedCategoryPlus.obj K0 ≅
      (DerivedCategory.Plus.singleFunctor _ 0).obj ((etaleModuleInverseImage.{0, 0} (ZMod 3) jU).obj ℳ) :=
    (Functor.mapDerivedCategoryPlusObjSingleIso (etaleModuleRestriction.{0, 0} (ZMod 3) jU) ℳ) ≪≫
      (DerivedCategory.Plus.singleFunctor _ 0).mapIso
        ((etaleModuleInverseImageRestrictionIso.{0, 0} (ZMod 3) jU).symm.app ℳ)
  let eZ_single : (etaleModuleInverseImage.{0, 0} (ZMod 3) iZ).mapDerivedCategoryPlus.obj K0 ≅
      (DerivedCategory.Plus.singleFunctor _ 0).obj ((etaleModuleInverseImage.{0, 0} (ZMod 3) iZ).obj ℳ) :=
    Functor.mapDerivedCategoryPlusObjSingleIso (etaleModuleInverseImage.{0, 0} (ZMod 3) iZ) ℳ
  let eU : RΓ.obj ((derivedLowerShriek.{0, 0} (jU ≫ fX) (jX.restrictOpen jU) (ZMod 3)).obj
      ((etaleModuleRestriction.{0, 0} (ZMod 3) jU).mapDerivedCategoryPlus.obj K0)) ≅ TU :=
    (derivedLowerShriek.{0, 0} (jU ≫ fX) (jX.restrictOpen jU) (ZMod 3) ⋙ RΓ).mapIso eU_single
  let eZ : RΓ.obj ((derivedLowerShriek.{0, 0} (iZ ≫ fX) (jX.restrictClosed iZ) (ZMod 3)).obj
      ((etaleModuleInverseImage.{0, 0} (ZMod 3) iZ).mapDerivedCategoryPlus.obj K0)) ≅ TZ :=
    (derivedLowerShriek.{0, 0} (iZ ≫ fX) (jX.restrictClosed iZ) (ZMod 3) ⋙ RΓ).mapIso eZ_single
  exact exists_distinguished_of_objIso _ hT₁ TU TX TZ eU.symm (Iso.refl _) eZ.symm

/-- If `jU⁻¹ M₀ = 0` for complementary open-closed `U ↪ 𝔾_m ← Z` (`Z` finite over `K`), then
`H_c^0(𝔾_m, M₀) ≅ Γ(Z, iZ⁻¹ M₀)`. -/
private lemma nonempty_HcMod3_zero_iso_globalSections_of_isZero_open
    {K : Type} [Field K] [IsSepClosed K]
    (jGm : CompactificationOf (Over.mk (gmToSpec K)))
    {U Z : Scheme.{0}} (jU : U ⟶ GmScheme K) [IsOpenImmersion jU]
    (iZ : Z ⟶ GmScheme K) [IsClosedImmersion iZ]
    (hij : Set.range jU.base = (Set.range iZ.base)ᶜ)
    [IsFinite (iZ ≫ gmToSpec K)]
    (M₀ : EtaleModules.{0, 0} (ZMod 3) (GmScheme K))
    (hM₀ : IsZero ((etaleModuleInverseImage.{0, 0} (ZMod 3) jU).obj M₀)) :
    Nonempty ((HcMod3 (gmToSpec K) jGm 0).obj M₀ ≅
      (etaleModuleGlobalSections.{0, 0} (ZMod 3) Z).obj
        ((etaleModuleInverseImage.{0, 0} (ZMod 3) iZ).obj M₀)) := by
  have : QuasiCompact jU := quasiCompact_of_isOpenImmersion_gm jU
  have : LocallyOfFiniteType (jU ≫ gmToSpec K) := inferInstance
  have : QuasiCompact (jU ≫ gmToSpec K) := inferInstance
  have : IsSeparated (jU ≫ gmToSpec K) := inferInstance
  have : LocallyOfFiniteType (iZ ≫ gmToSpec K) :=
    ((IsFinite.iff_isIntegralHom_and_locallyOfFiniteType _).1 inferInstance).2
  have : QuasiCompact (iZ ≫ gmToSpec K) := inferInstance
  have : IsSeparated (iZ ≫ gmToSpec K) := inferInstance
  have : IsAffineHom (iZ ≫ gmToSpec K) := inferInstance
  have : IsAffine Z := isAffine_of_isAffineHom (iZ ≫ gmToSpec K)
  obtain ⟨a, b, c, hT⟩ := exists_distTriang_HcMod3_openClosed (gmToSpec K) jGm jU iZ hij M₀
  let T := Triangle.mk a b c
  let H (i : ℤ) := DerivedCategory.homologyFunctor (ModuleCat.{1} (ZMod 3)) i
  have hU_zero : ∀ i : ℤ, IsZero ((H i).obj T.obj₁) := fun i =>
    Functor.map_isZero (HcMod3 (jU ≫ gmToSpec K) (jGm.restrictOpen jU) i) hM₀
  have hmono : Mono ((H 0).map T.mor₂) :=
    (DerivedCategory.HomologySequence.mono_homologyMap_mor₂_iff T hT 0).mpr
      ((hU_zero 0).eq_of_src _ _)
  have hepi : Epi ((H 0).map T.mor₂) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff T hT 0 1 rfl).mpr
      ((hU_zero 1).eq_of_tgt _ _)
  have hIso0 : IsIso ((H 0).map T.mor₂) := isIso_of_mono_of_epi _
  let e0 : (HcMod3 (gmToSpec K) jGm 0).obj M₀ ≅
      (HcMod3 (iZ ≫ gmToSpec K) (jGm.restrictClosed iZ) 0).obj
        ((etaleModuleInverseImage.{0, 0} (ZMod 3) iZ).obj M₀) := @asIso _ _ _ _ _ hIso0
  let eComp : (HcMod3 (iZ ≫ gmToSpec K) (jGm.restrictClosed iZ) 0).obj
      ((etaleModuleInverseImage.{0, 0} (ZMod 3) iZ).obj M₀) ≅
      (HcMod3 (iZ ≫ gmToSpec K) (CompactificationOf.ofProper (iZ ≫ gmToSpec K)) 0).obj
        ((etaleModuleInverseImage.{0, 0} (ZMod 3) iZ).obj M₀) :=
    (HcMod3_compactificationIso (iZ ≫ gmToSpec K) (jGm.restrictClosed iZ)
      (CompactificationOf.ofProper (iZ ≫ gmToSpec K)) 0).app _
  exact ⟨e0 ≪≫ eComp ≪≫ HcMod3_zero_iso_globalSections_of_isFinite (iZ ≫ gmToSpec K) _⟩

/-- Exact comparison between `H_c^i(𝔾_m, ℳ)`, `H_c^i(U, jU⁻¹ ℳ)`, and `Γ(Z, iZ⁻¹ ℳ)` for any
complementary open–closed `U ↪ 𝔾_m ← Z` (`Z` finite over `K`). -/
private lemma HcMod3_openClosed_exact_data
    {K : Type} [Field K] [IsSepClosed K]
    (jGm : CompactificationOf (Over.mk (gmToSpec K)))
    {U Z : Scheme.{0}} (jU : U ⟶ GmScheme K) [IsOpenImmersion jU] [QuasiCompact jU]
    (iZ : Z ⟶ GmScheme K) [IsClosedImmersion iZ]
    (hij : Set.range jU.base = (Set.range iZ.base)ᶜ)
    [IsFinite (iZ ≫ gmToSpec K)]
    (ℳ : EtaleModules.{0, 0} (ZMod 3) (GmScheme K))
    (hU0 : IsZero ((HcMod3 (jU ≫ gmToSpec K) (jGm.restrictOpen jU) 0).obj
      ((etaleModuleInverseImage.{0, 0} (ZMod 3) jU).obj ℳ)))
    (hUfin : ∀ i : ℤ, Module.Finite (ZMod 3)
      ((HcMod3 (jU ≫ gmToSpec K) (jGm.restrictOpen jU) i).obj
        ((etaleModuleInverseImage.{0, 0} (ZMod 3) jU).obj ℳ)))
    (hZfin : Module.Finite (ZMod 3)
      ((etaleModuleGlobalSections.{0, 0} (ZMod 3) Z).obj
        ((etaleModuleInverseImage.{0, 0} (ZMod 3) iZ).obj ℳ))) :
    (∀ i : ℤ, i < 0 ∨ 2 < i → IsZero ((HcMod3 (gmToSpec K) jGm i).obj ℳ)) ∧
    (∀ i : ℤ, Module.Finite (ZMod 3) ((HcMod3 (gmToSpec K) jGm i).obj ℳ)) ∧
    Module.finrank (ZMod 3) ((HcMod3 (gmToSpec K) jGm 2).obj ℳ) =
      Module.finrank (ZMod 3) ((HcMod3 (jU ≫ gmToSpec K) (jGm.restrictOpen jU) 2).obj
        ((etaleModuleInverseImage.{0, 0} (ZMod 3) jU).obj ℳ)) ∧
    Module.finrank (ZMod 3) ((HcMod3 (gmToSpec K) jGm 1).obj ℳ) +
      Module.finrank (ZMod 3) ((etaleModuleGlobalSections.{0, 0} (ZMod 3) Z).obj
        ((etaleModuleInverseImage.{0, 0} (ZMod 3) iZ).obj ℳ)) =
      Module.finrank (ZMod 3) ((HcMod3 (jU ≫ gmToSpec K) (jGm.restrictOpen jU) 1).obj
        ((etaleModuleInverseImage.{0, 0} (ZMod 3) jU).obj ℳ)) +
      Module.finrank (ZMod 3) ((HcMod3 (gmToSpec K) jGm 0).obj ℳ) := by
  have : LocallyOfFiniteType (jU ≫ gmToSpec K) := inferInstance
  have : QuasiCompact (jU ≫ gmToSpec K) := inferInstance
  have : IsSeparated (jU ≫ gmToSpec K) := inferInstance
  have : LocallyOfFiniteType (iZ ≫ gmToSpec K) :=
    ((IsFinite.iff_isIntegralHom_and_locallyOfFiniteType _).1 inferInstance).2
  have : QuasiCompact (iZ ≫ gmToSpec K) := inferInstance
  have : IsSeparated (iZ ≫ gmToSpec K) := inferInstance
  have : IsAffineHom (iZ ≫ gmToSpec K) := inferInstance
  have : IsAffine Z := isAffine_of_isAffineHom (iZ ≫ gmToSpec K)
  have hdimGm : topologicalKrullDim (GmScheme K) ≤ ((1 : ℕ) : WithBot ℕ∞) :=
    Stacks.Zeta.topologicalKrullDim_le_one (gmToSpec K)
  have hvanGm : ∀ i : ℤ, i < 0 ∨ 2 < i → IsZero ((HcMod3 (gmToSpec K) jGm i).obj ℳ) :=
    fun i hi => isZero_HcMod3_of_not_mem (gmToSpec K) jGm hdimGm ℳ hi
  obtain ⟨a, b, c, hT⟩ := exists_distTriang_HcMod3_openClosed (gmToSpec K) jGm jU iZ hij ℳ
  let T := Triangle.mk a b c
  let H (i : ℤ) := DerivedCategory.homologyFunctor (ModuleCat.{1} (ZMod 3)) i
  have : Module.Finite (ZMod 3) ((H 1).obj T.obj₁) := hUfin 1
  have : Module.Finite (ZMod 3) ((H 2).obj T.obj₁) := hUfin 2
  have hZ_ne0 : ∀ i : ℤ, i ≠ 0 → IsZero ((H i).obj T.obj₃) := fun i hi =>
    (isZero_HcMod3_of_isFinite_ne_zero (iZ ≫ gmToSpec K) _ hi).of_iso
      ((HcMod3_compactificationIso (iZ ≫ gmToSpec K) (jGm.restrictClosed iZ)
        (CompactificationOf.ofProper (iZ ≫ gmToSpec K)) i).app _)
  let eZ0 : (H 0).obj T.obj₃ ≅ (etaleModuleGlobalSections.{0, 0} (ZMod 3) Z).obj
      ((etaleModuleInverseImage.{0, 0} (ZMod 3) iZ).obj ℳ) :=
    (HcMod3_compactificationIso (iZ ≫ gmToSpec K) (jGm.restrictClosed iZ)
      (CompactificationOf.ofProper (iZ ≫ gmToSpec K)) 0).app _ ≪≫
    HcMod3_zero_iso_globalSections_of_isFinite (iZ ≫ gmToSpec K) _
  have : Module.Finite (ZMod 3) ((H 0).obj T.obj₃) := Module.Finite.equiv eZ0.toLinearEquiv.symm
  have hZ0_finrank : Module.finrank (ZMod 3) ((H 0).obj T.obj₃) =
      Module.finrank (ZMod 3) ((etaleModuleGlobalSections.{0, 0} (ZMod 3) Z).obj
        ((etaleModuleInverseImage.{0, 0} (ZMod 3) iZ).obj ℳ)) := eZ0.toLinearEquiv.finrank_eq
  -- Degree 2: `H^1(T₃) = 0`, `H^2(T₃) = 0` ⇒ `H^2(T₁) ≅ H^2(T₂)`
  have hmono2 : Mono ((H 2).map T.mor₁) :=
    (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff T hT 1 2 rfl).mpr
      ((hZ_ne0 1 (by norm_num)).eq_of_src _ _)
  have hepi2 : Epi ((H 2).map T.mor₁) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff T hT 2).mpr
      ((hZ_ne0 2 (by norm_num)).eq_of_tgt _ _)
  have hIso2 : IsIso ((H 2).map T.mor₁) := isIso_of_mono_of_epi _
  let e2 : (H 2).obj T.obj₁ ≅ (H 2).obj T.obj₂ := @asIso _ _ _ _ _ hIso2
  -- Exact 4-term sequence: `0 → H^0(T₂) → H^0(T₃) → H^1(T₁) → H^1(T₂) → 0`
  have hmono0 : Mono ((H 0).map T.mor₂) :=
    (DerivedCategory.HomologySequence.mono_homologyMap_mor₂_iff T hT 0).mpr (hU0.eq_of_src _ _)
  have hepi1 : Epi ((H 1).map T.mor₁) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff T hT 1).mpr
      ((hZ_ne0 1 (by norm_num)).eq_of_tgt _ _)
  have h_ex_Z0 : LinearMap.range ((H 0).map T.mor₂).hom =
      LinearMap.ker (DerivedCategory.HomologySequence.δ T 0 1 rfl).hom :=
    (DerivedCategory.HomologySequence.exact₃ T hT 0 1 rfl).moduleCat_range_eq_ker
  have h_ex_U1 : LinearMap.range (DerivedCategory.HomologySequence.δ T 0 1 rfl).hom =
      LinearMap.ker ((H 1).map T.mor₁).hom :=
    (DerivedCategory.HomologySequence.exact₁ T hT 0 1 rfl).moduleCat_range_eq_ker
  have hfin_Gm0 : Module.Finite (ZMod 3) ((H 0).obj T.obj₂) :=
    Module.Finite.of_injective ((H 0).map T.mor₂).hom ((ModuleCat.mono_iff_injective _).mp hmono0)
  have hfin_Gm1 : Module.Finite (ZMod 3) ((H 1).obj T.obj₂) :=
    Module.Finite.of_surjective ((H 1).map T.mor₁).hom ((ModuleCat.epi_iff_surjective _).mp hepi1)
  have hfin_Gm2 : Module.Finite (ZMod 3) ((H 2).obj T.obj₂) :=
    Module.Finite.equiv e2.toLinearEquiv
  have hfin_all : ∀ i : ℤ, Module.Finite (ZMod 3) ((HcMod3 (gmToSpec K) jGm i).obj ℳ) := fun i => by
    by_cases h0 : i = 0
    · subst h0; exact hfin_Gm0
    · by_cases h1 : i = 1
      · subst h1; exact hfin_Gm1
      · by_cases h2 : i = 2
        · subst h2; exact hfin_Gm2
        · have hz := hvanGm i (by omega)
          have : Subsingleton ((HcMod3 (gmToSpec K) jGm i).obj ℳ) :=
            ⟨fun x y =>
              (ConcreteCategory.congr_hom (hz.eq_of_src (𝟙 _) 0) x).trans
                (ConcreteCategory.congr_hom (hz.eq_of_src (𝟙 _) 0) y).symm⟩
          exact Module.Finite.of_finite
  have hfin_Z0 := finrank_eq_finrank_range_add_finrank_range ((H 0).map T.mor₂).hom
    (DerivedCategory.HomologySequence.δ T 0 1 rfl).hom h_ex_Z0
  have hfin_U1 := finrank_eq_finrank_range_add_finrank_range
    (DerivedCategory.HomologySequence.δ T 0 1 rfl).hom ((H 1).map T.mor₁).hom h_ex_U1
  have hr_m0 : Module.finrank (ZMod 3) (LinearMap.range ((H 0).map T.mor₂).hom) =
      Module.finrank (ZMod 3) ((H 0).obj T.obj₂) :=
    LinearMap.finrank_range_of_inj ((ModuleCat.mono_iff_injective _).mp hmono0)
  have hr_e1 : Module.finrank (ZMod 3) (LinearMap.range ((H 1).map T.mor₁).hom) =
      Module.finrank (ZMod 3) ((H 1).obj T.obj₂) := by
    rw [LinearMap.range_eq_top.mpr ((ModuleCat.epi_iff_surjective _).mp hepi1), finrank_top]
  refine ⟨hvanGm, hfin_all, e2.toLinearEquiv.symm.finrank_eq, ?_⟩
  change Module.finrank (ZMod 3) ((H 1).obj T.obj₂) + _ =
    Module.finrank (ZMod 3) ((H 1).obj T.obj₁) + Module.finrank (ZMod 3) ((H 0).obj T.obj₂)
  rw [← hZ0_finrank]
  dsimp only [H] at hfin_Z0 hfin_U1 hr_m0 hr_e1 ⊢
  omega

/-- **Exact `H_c^0` Invariance Under Artin–Schreier Twist on `𝔾_m`**:
For any constructible `ZMod 3`-sheaf `ℳ` on `𝔾_m` and any `γ ≠ 0`,
`H_c^0(𝔾_m, ℳ ⊗ ℒ_γ) ≅ H_c^0(𝔾_m, ℳ)`. -/
theorem nonempty_Hc_zero_gm_tensor_asSheaf_iso
    {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    (γ : K) (hγ : γ ≠ 0)
    (jGm : CompactificationOf (Over.mk (gmToSpec K)))
    {ℳ : EtaleModules.{0, 0} (ZMod 3) (GmScheme K)} {r : ℕ}
    (hℳ : IsGmConstructible K ℳ r) :
    Nonempty ((HcMod3 (gmToSpec K) jGm 0).obj (ℳ ⊗ gmAsSheaf K γ) ≅
      (HcMod3 (gmToSpec K) jGm 0).obj ℳ) := by
  let j0 := gmCompactification K
  suffices h0 : Nonempty ((HcMod3 (gmToSpec K) j0 0).obj (ℳ ⊗ gmAsSheaf K γ) ≅
      (HcMod3 (gmToSpec K) j0 0).obj ℳ) by
    obtain ⟨e⟩ := h0
    exact ⟨(HcMod3_compactificationIso (gmToSpec K) jGm j0 0).app _ ≪≫ e ≪≫
      ((HcMod3_compactificationIso (gmToSpec K) jGm j0 0).app _).symm⟩
  obtain ⟨U, Z, jU, iZ, hjU, hNE, hiZ, hcompl, hfinZ, hlocU, _⟩ := hℳ
  have hℒ_lf := isLocallyFreeEtaleModule_gmAsSheaf K γ hγ
  obtain ⟨eSelf⟩ := nonempty_gmAsSheaf_tensor_self_iso K γ hγ
  obtain ⟨M₀, Q, S, hS1, hS2, hS3, hS, hM₀_zero, ⟨eIQ⟩, hQ_mono, hST, hM₀L_zero, ⟨eIQL⟩, hQL_mono⟩ :=
    exists_punctual_quotient_decomp jU ℳ (gmAsSheaf K γ) hℒ_lf eSelf
  have : IsIntegral (GmScheme K) := inferInstance
  have : IsIntegral U := isIntegral_of_isOpenImmersion jU
  have : ConnectedSpace U := inferInstance
  have hdenseU : Dense (Set.range jU) :=
    jU.isOpenEmbedding.isOpen_range.dense ⟨jU.base (Classical.arbitrary U), ⟨_, rfl⟩⟩
  have hnotcl : ¬ IsClosed (Set.range j0.immersion) := not_isClosed_range_gmToProjectiveLine K
  -- `Q|_U ≅ ℳ|_U` is locally constant, and `(Q ⊗ ℒ_γ)|_U ≅ (ℳ ⊗ ℒ_γ)|_U` is locally constant!
  have hQ_lc : Stacks.ConstantSheaf.IsLocallyConstantWith (ZMod 3) U.smallEtaleTopology
      (fun M => Module.Finite (ZMod 3) M ∧ Module.finrank (ZMod 3) M = r)
      ((etaleModuleInverseImage.{0, 0} (ZMod 3) jU).obj Q) :=
    isLocallyConstantWith_of_iso hlocU eIQ
  have hQL_lc : Stacks.ConstantSheaf.IsLocallyConstantWith (ZMod 3) U.smallEtaleTopology
      (fun M => Module.Finite (ZMod 3) M ∧ Module.finrank (ZMod 3) M = r)
      ((etaleModuleInverseImage.{0, 0} (ZMod 3) jU).obj (Q ⊗ gmAsSheaf K γ)) := by
    have hℒU := isLocallyConstantWith_inverseImage (ZMod 3) _ jU
      (isLocallyConstantWith_rank_one_gmAsSheaf K γ hγ)
    have hTen : Stacks.ConstantSheaf.IsLocallyConstantWith (ZMod 3) U.smallEtaleTopology
        (fun M => Module.Finite (ZMod 3) M ∧ Module.finrank (ZMod 3) M = r)
        ((etaleModuleInverseImage.{0, 0} (ZMod 3) jU).obj ℳ ⊗
          (etaleModuleInverseImage.{0, 0} (ZMod 3) jU).obj (gmAsSheaf K γ)) :=
      isLocallyConstantWith_mono (fun M ⟨E₁, E₂, ⟨hF₁, hD₁⟩, ⟨hF₂, hD₂⟩, hEq⟩ => by
        subst hEq
        refine ⟨inferInstanceAs (Module.Finite (ZMod 3) (TensorProduct (ZMod 3) E₁ E₂)), ?_⟩
        change Module.finrank (ZMod 3) (TensorProduct (ZMod 3) E₁ E₂) = r
        rw [Module.finrank_tensorProduct, hD₁, hD₂, mul_one])
        (isLocallyConstantWith_tensor (ZMod 3) _ _ hlocU hℒU)
    exact isLocallyConstantWith_of_iso hTen
      (Functor.Monoidal.μIso (etaleModuleInverseImage.{0, 0} (ZMod 3) jU) ℳ (gmAsSheaf K γ) ≪≫ eIQL)
  have hQ0 : IsZero ((HcMod3 (gmToSpec K) j0 0).obj Q) :=
    isZero_HcMod3_zero_of_mono_unit _ (gmToSpec K) j0 hnotcl jU hdenseU Q hQ_lc hQ_mono
  have hQL0 : IsZero ((HcMod3 (gmToSpec K) j0 0).obj (Q ⊗ gmAsSheaf K γ)) :=
    isZero_HcMod3_zero_of_mono_unit _ (gmToSpec K) j0 hnotcl jU hdenseU (Q ⊗ gmAsSheaf K γ) hQL_lc hQL_mono
  have hdimGm : topologicalKrullDim (GmScheme K) ≤ ((1 : ℕ) : WithBot ℕ∞) :=
    Stacks.Zeta.topologicalKrullDim_le_one (gmToSpec K)
  have hQ_neg : IsZero ((HcMod3 (gmToSpec K) j0 (-1)).obj Q) :=
    isZero_HcMod3_of_not_mem (gmToSpec K) j0 hdimGm Q (Or.inl (by omega))
  have hQL_neg : IsZero ((HcMod3 (gmToSpec K) j0 (-1)).obj (Q ⊗ gmAsSheaf K γ)) :=
    isZero_HcMod3_of_not_mem (gmToSpec K) j0 hdimGm (Q ⊗ gmAsSheaf K γ) (Or.inl (by omega))
  -- From `S`: `H_c^0(𝔾_m, M₀) ≅ H_c^0(𝔾_m, ℳ)`
  have eM₀_ℳ : Nonempty ((HcMod3 (gmToSpec K) j0 0).obj M₀ ≅ (HcMod3 (gmToSpec K) j0 0).obj ℳ) := by
    let RF := compactlySupportedCohomology.{0, 0} K (gmToSpec K) j0 (ZMod 3) ⋙ DerivedCategory.Plus.ι
    obtain ⟨δ, hT⟩ := exists_distTriang_HcMod3_of_shortExact (gmToSpec K) j0 S hS
    set T := RF.mapTriangle.obj (Triangle.mk ((DerivedCategory.Plus.singleFunctor _ 0).map S.f)
      ((DerivedCategory.Plus.singleFunctor _ 0).map S.g) δ)
    let H (i : ℤ) := DerivedCategory.homologyFunctor (ModuleCat.{1} (ZMod 3)) i
    have hz_neg : IsZero ((H (-1)).obj T.obj₃) := by
      change IsZero ((HcMod3 (gmToSpec K) j0 (-1)).obj S.X₃)
      rw [hS3]; exact hQ_neg
    have hz_0 : IsZero ((H 0).obj T.obj₃) := by
      change IsZero ((HcMod3 (gmToSpec K) j0 0).obj S.X₃)
      rw [hS3]; exact hQ0
    have hmono : Mono ((H 0).map T.mor₁) :=
      (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff T hT (-1) 0 (by omega)).mpr
        (hz_neg.eq_of_src _ _)
    have hepi : Epi ((H 0).map T.mor₁) :=
      (DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff T hT 0).mpr (hz_0.eq_of_tgt _ _)
    have hIso : IsIso ((H 0).map T.mor₁) := isIso_of_mono_of_epi _
    exact ⟨eqToIso (congrArg (fun X => (HcMod3 (gmToSpec K) j0 0).obj X) hS1.symm) ≪≫
      @asIso _ _ _ _ _ hIso ≪≫
      eqToIso (congrArg (fun X => (HcMod3 (gmToSpec K) j0 0).obj X) hS2)⟩
  -- From `S ⊗ ℒ_γ`: `H_c^0(𝔾_m, M₀ ⊗ ℒ_γ) ≅ H_c^0(𝔾_m, ℳ ⊗ ℒ_γ)`
  have eM₀L_ℳL : Nonempty ((HcMod3 (gmToSpec K) j0 0).obj (M₀ ⊗ gmAsSheaf K γ) ≅
      (HcMod3 (gmToSpec K) j0 0).obj (ℳ ⊗ gmAsSheaf K γ)) := by
    let RF := compactlySupportedCohomology.{0, 0} K (gmToSpec K) j0 (ZMod 3) ⋙ DerivedCategory.Plus.ι
    obtain ⟨δ, hT⟩ := exists_distTriang_HcMod3_of_shortExact (gmToSpec K) j0
      (S.map (MonoidalCategory.tensorRight (gmAsSheaf K γ))) hST
    set T := RF.mapTriangle.obj
      (Triangle.mk ((DerivedCategory.Plus.singleFunctor _ 0).map (S.f ▷ gmAsSheaf K γ))
        ((DerivedCategory.Plus.singleFunctor _ 0).map (S.g ▷ gmAsSheaf K γ)) δ)
    let H (i : ℤ) := DerivedCategory.homologyFunctor (ModuleCat.{1} (ZMod 3)) i
    have hz_neg : IsZero ((H (-1)).obj T.obj₃) := by
      change IsZero ((HcMod3 (gmToSpec K) j0 (-1)).obj (S.X₃ ⊗ gmAsSheaf K γ))
      rw [hS3]; exact hQL_neg
    have hz_0 : IsZero ((H 0).obj T.obj₃) := by
      change IsZero ((HcMod3 (gmToSpec K) j0 0).obj (S.X₃ ⊗ gmAsSheaf K γ))
      rw [hS3]; exact hQL0
    have hmono : Mono ((H 0).map T.mor₁) :=
      (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff T hT (-1) 0 (by omega)).mpr
        (hz_neg.eq_of_src _ _)
    have hepi : Epi ((H 0).map T.mor₁) :=
      (DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff T hT 0).mpr (hz_0.eq_of_tgt _ _)
    have hIso : IsIso ((H 0).map T.mor₁) := isIso_of_mono_of_epi _
    exact ⟨eqToIso (congrArg (fun X => (HcMod3 (gmToSpec K) j0 0).obj (X ⊗ gmAsSheaf K γ)) hS1.symm) ≪≫
      @asIso _ _ _ _ _ hIso ≪≫
      eqToIso (congrArg (fun X => (HcMod3 (gmToSpec K) j0 0).obj (X ⊗ gmAsSheaf K γ)) hS2)⟩
  -- Compare `M₀` and `M₀ ⊗ ℒ_γ` on `Z` using `iZ⁻¹ ℒ_γ ≅ 𝟙`!
  obtain ⟨eM₀_Z⟩ := nonempty_HcMod3_zero_iso_globalSections_of_isZero_open j0 jU iZ hcompl M₀ hM₀_zero
  obtain ⟨eM₀L_Z⟩ := nonempty_HcMod3_zero_iso_globalSections_of_isZero_open j0 jU iZ hcompl
    (M₀ ⊗ gmAsSheaf K γ) hM₀L_zero
  obtain ⟨eTrivZ⟩ := nonempty_inverseImage_gmAsSheaf_iso_unit_of_isFinite γ iZ
  let eZ_tw : (etaleModuleInverseImage.{0, 0} (ZMod 3) iZ).obj (M₀ ⊗ gmAsSheaf K γ) ≅
      (etaleModuleInverseImage.{0, 0} (ZMod 3) iZ).obj M₀ :=
    (Functor.Monoidal.μIso (etaleModuleInverseImage.{0, 0} (ZMod 3) iZ) M₀ (gmAsSheaf K γ)).symm ≪≫
      whiskerLeftIso _ eTrivZ ≪≫ ρ_ _
  obtain ⟨e1⟩ := eM₀_ℳ
  obtain ⟨e2⟩ := eM₀L_ℳL
  exact ⟨e2.symm ≪≫ eM₀L_Z ≪≫ (etaleModuleGlobalSections.{0, 0} (ZMod 3) Z).mapIso eZ_tw ≪≫
    eM₀_Z.symm ≪≫ e1⟩

/-- **Exact `h_c^0` Equality Under Artin–Schreier Twist on `𝔾_m`**:
`finrank (H_c^0(𝔾_m, ℳ ⊗ ℒ_γ)) = finrank (H_c^0(𝔾_m, ℳ))`. -/
theorem finrank_Hc_zero_gm_tensor_asSheaf_eq
    {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    (γ : K) (hγ : γ ≠ 0)
    (jGm : CompactificationOf (Over.mk (gmToSpec K)))
    {ℳ : EtaleModules.{0, 0} (ZMod 3) (GmScheme K)} {r : ℕ}
    (hℳ : IsGmConstructible K ℳ r) :
    Module.finrank (ZMod 3) ((HcMod3 (gmToSpec K) jGm 0).obj (ℳ ⊗ gmAsSheaf K γ)) =
      Module.finrank (ZMod 3) ((HcMod3 (gmToSpec K) jGm 0).obj ℳ) := by
  obtain ⟨e⟩ := nonempty_Hc_zero_gm_tensor_asSheaf_iso γ hγ jGm hℳ
  exact e.toLinearEquiv.finrank_eq

/-- **Master 1D Twist Inequality for Constructible `ZMod 3`-Sheaves on `𝔾_m`**
(`curve_gm_as_twist_betti_ineq`):
For any algebraically closed field `K` of characteristic `2`, any `γ ≠ 0`, any compactification
`jGm` of `𝔾_m = Spec K[t, t⁻¹]`, and any constructible `ZMod 3`-sheaf `ℳ` of generic rank `r`
on `𝔾_m`:
1. `H_c^i(𝔾_m, ℳ) = 0` and `H_c^i(𝔾_m, ℳ ⊗ ℒ_γ) = 0` for `i ∉ {0, 1, 2}`.
2. `H_c^i(𝔾_m, ℳ)` and `H_c^i(𝔾_m, ℳ ⊗ ℒ_γ)` are finite-dimensional over `ZMod 3` for all `i : ℤ`.
3. `h_c^0(𝔾_m, ℳ ⊗ ℒ_γ) = h_c^0(𝔾_m, ℳ)`.
4. `h_c^1(𝔾_m, ℳ ⊗ ℒ_γ) + h_c^2(𝔾_m, ℳ ⊗ ℒ_γ) + h_c^2(𝔾_m, ℳ) ≤ h_c^1(𝔾_m, ℳ) + r`.
5. `h_c^0(𝔾_m, ℳ ⊗ ℒ_γ) + h_c^1(𝔾_m, ℳ ⊗ ℒ_γ) + h_c^2(𝔾_m, ℳ ⊗ ℒ_γ) ≤ h_c^0(𝔾_m, ℳ) + h_c^1(𝔾_m, ℳ) + r`. -/
theorem curve_gm_as_twist_betti_ineq
    {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    (γ : K) (hγ : γ ≠ 0)
    (jGm : CompactificationOf (Over.mk (gmToSpec K)))
    {ℳ : EtaleModules.{0, 0} (ZMod 3) (GmScheme K)} {r : ℕ}
    (hℳ : IsGmConstructible K ℳ r) :
    (∀ i : ℤ, i < 0 ∨ 2 < i → IsZero ((HcMod3 (gmToSpec K) jGm i).obj ℳ)) ∧
    (∀ i : ℤ, i < 0 ∨ 2 < i → IsZero ((HcMod3 (gmToSpec K) jGm i).obj (ℳ ⊗ gmAsSheaf K γ))) ∧
    (∀ i : ℤ, Module.Finite (ZMod 3) ((HcMod3 (gmToSpec K) jGm i).obj ℳ)) ∧
    (∀ i : ℤ, Module.Finite (ZMod 3) ((HcMod3 (gmToSpec K) jGm i).obj (ℳ ⊗ gmAsSheaf K γ))) ∧
    Module.finrank (ZMod 3) ((HcMod3 (gmToSpec K) jGm 0).obj (ℳ ⊗ gmAsSheaf K γ)) =
      Module.finrank (ZMod 3) ((HcMod3 (gmToSpec K) jGm 0).obj ℳ) ∧
    Module.finrank (ZMod 3) ((HcMod3 (gmToSpec K) jGm 1).obj (ℳ ⊗ gmAsSheaf K γ)) +
      Module.finrank (ZMod 3) ((HcMod3 (gmToSpec K) jGm 2).obj (ℳ ⊗ gmAsSheaf K γ)) +
      Module.finrank (ZMod 3) ((HcMod3 (gmToSpec K) jGm 2).obj ℳ) ≤
      Module.finrank (ZMod 3) ((HcMod3 (gmToSpec K) jGm 1).obj ℳ) + r ∧
    Module.finrank (ZMod 3) ((HcMod3 (gmToSpec K) jGm 0).obj (ℳ ⊗ gmAsSheaf K γ)) +
      Module.finrank (ZMod 3) ((HcMod3 (gmToSpec K) jGm 1).obj (ℳ ⊗ gmAsSheaf K γ)) +
      Module.finrank (ZMod 3) ((HcMod3 (gmToSpec K) jGm 2).obj (ℳ ⊗ gmAsSheaf K γ)) ≤
      Module.finrank (ZMod 3) ((HcMod3 (gmToSpec K) jGm 0).obj ℳ) +
      Module.finrank (ZMod 3) ((HcMod3 (gmToSpec K) jGm 1).obj ℳ) + r := by
  have h0_eq : Module.finrank (ZMod 3) ((HcMod3 (gmToSpec K) jGm 0).obj (ℳ ⊗ gmAsSheaf K γ)) =
      Module.finrank (ZMod 3) ((HcMod3 (gmToSpec K) jGm 0).obj ℳ) :=
    finrank_Hc_zero_gm_tensor_asSheaf_eq γ hγ jGm hℳ
  obtain ⟨U, Z, jU, iZ, hjU, hNE, hiZ, hcompl, hfinZ, hlocU, hfinΓZ⟩ := hℳ
  have : QuasiCompact jU := quasiCompact_of_isOpenImmersion_gm jU
  have : LocallyOfFiniteType (jU ≫ gmToSpec K) := inferInstance
  have : QuasiCompact (jU ≫ gmToSpec K) := inferInstance
  have : IsSeparated (jU ≫ gmToSpec K) := inferInstance
  let ℱ := (etaleModuleInverseImage.{0, 0} (ZMod 3) jU).obj ℳ
  let ℒU := (etaleModuleInverseImage.{0, 0} (ZMod 3) jU).obj (gmAsSheaf K γ)
  let jU_comp := jGm.restrictOpen jU
  obtain ⟨hU0_ℱ, hU0_ℱℒ, hUfin_ℱ, hUfin_ℱℒ, hLisseIneq⟩ :=
    lisse_open_gm_as_twist_betti_ineq γ hγ jU jU_comp r ℱ hlocU
  -- Transport lisse data from `ℱ ⊗ ℒU` to `jU⁻¹ (ℳ ⊗ ℒ_γ)` via monoidal iso
  let ePullU : (etaleModuleInverseImage.{0, 0} (ZMod 3) jU).obj (ℳ ⊗ gmAsSheaf K γ) ≅ ℱ ⊗ ℒU :=
    (Functor.Monoidal.μIso (etaleModuleInverseImage.{0, 0} (ZMod 3) jU) ℳ (gmAsSheaf K γ)).symm
  have hU0_tw : IsZero ((HcMod3 (jU ≫ gmToSpec K) jU_comp 0).obj
      ((etaleModuleInverseImage.{0, 0} (ZMod 3) jU).obj (ℳ ⊗ gmAsSheaf K γ))) :=
    hU0_ℱℒ.of_iso ((HcMod3 (jU ≫ gmToSpec K) jU_comp 0).mapIso ePullU)
  have hUfin_tw : ∀ i : ℤ, Module.Finite (ZMod 3) ((HcMod3 (jU ≫ gmToSpec K) jU_comp i).obj
      ((etaleModuleInverseImage.{0, 0} (ZMod 3) jU).obj (ℳ ⊗ gmAsSheaf K γ))) :=
    fun i => Module.Finite.equiv ((HcMod3 (jU ≫ gmToSpec K) jU_comp i).mapIso ePullU).toLinearEquiv.symm
  -- On `Z`, `iZ⁻¹ (ℳ ⊗ ℒ_γ) ≅ iZ⁻¹ ℳ`
  obtain ⟨eTrivZ⟩ := nonempty_inverseImage_gmAsSheaf_iso_unit_of_isFinite γ iZ
  let ePullZ : (etaleModuleInverseImage.{0, 0} (ZMod 3) iZ).obj (ℳ ⊗ gmAsSheaf K γ) ≅
      (etaleModuleInverseImage.{0, 0} (ZMod 3) iZ).obj ℳ :=
    (Functor.Monoidal.μIso (etaleModuleInverseImage.{0, 0} (ZMod 3) iZ) ℳ (gmAsSheaf K γ)).symm ≪≫
      whiskerLeftIso _ eTrivZ ≪≫ ρ_ _
  have hfinΓZ_tw : Module.Finite (ZMod 3)
      ((etaleModuleGlobalSections.{0, 0} (ZMod 3) Z).obj
        ((etaleModuleInverseImage.{0, 0} (ZMod 3) iZ).obj (ℳ ⊗ gmAsSheaf K γ))) :=
    Module.Finite.equiv ((etaleModuleGlobalSections.{0, 0} (ZMod 3) Z).mapIso ePullZ).toLinearEquiv.symm
  have hZ_eq : Module.finrank (ZMod 3)
      ((etaleModuleGlobalSections.{0, 0} (ZMod 3) Z).obj
        ((etaleModuleInverseImage.{0, 0} (ZMod 3) iZ).obj (ℳ ⊗ gmAsSheaf K γ))) =
      Module.finrank (ZMod 3)
      ((etaleModuleGlobalSections.{0, 0} (ZMod 3) Z).obj
        ((etaleModuleInverseImage.{0, 0} (ZMod 3) iZ).obj ℳ)) :=
    ((etaleModuleGlobalSections.{0, 0} (ZMod 3) Z).mapIso ePullZ).toLinearEquiv.finrank_eq
  -- Apply open–closed exact data to `ℳ` and to `ℳ ⊗ ℒ_γ`
  obtain ⟨hvan_ℳ, hfin_ℳ, h2_ℳ, h1_ℳ⟩ :=
    HcMod3_openClosed_exact_data jGm jU iZ hcompl ℳ hU0_ℱ hUfin_ℱ hfinΓZ
  obtain ⟨hvan_tw, hfin_tw, h2_tw, h1_tw⟩ :=
    HcMod3_openClosed_exact_data jGm jU iZ hcompl (ℳ ⊗ gmAsSheaf K γ) hU0_tw hUfin_tw hfinΓZ_tw
  have hU_tw_eq : ∀ i : ℤ,
      Module.finrank (ZMod 3) ((HcMod3 (jU ≫ gmToSpec K) jU_comp i).obj
        ((etaleModuleInverseImage.{0, 0} (ZMod 3) jU).obj (ℳ ⊗ gmAsSheaf K γ))) =
      Module.finrank (ZMod 3) ((HcMod3 (jU ≫ gmToSpec K) jU_comp i).obj (ℱ ⊗ ℒU)) :=
    fun i => ((HcMod3 (jU ≫ gmToSpec K) jU_comp i).mapIso ePullU).toLinearEquiv.finrank_eq
  rw [hU_tw_eq 2] at h2_tw
  rw [hU_tw_eq 1, hZ_eq, h0_eq] at h1_tw
  dsimp only [jU_comp, ℱ, ℒU] at hLisseIneq h2_tw h1_tw
  have hmain :
      Module.finrank (ZMod 3) ((HcMod3 (gmToSpec K) jGm 1).obj (ℳ ⊗ gmAsSheaf K γ)) +
      Module.finrank (ZMod 3) ((HcMod3 (gmToSpec K) jGm 2).obj (ℳ ⊗ gmAsSheaf K γ)) +
      Module.finrank (ZMod 3) ((HcMod3 (gmToSpec K) jGm 2).obj ℳ) ≤
      Module.finrank (ZMod 3) ((HcMod3 (gmToSpec K) jGm 1).obj ℳ) + r := by
    omega
  refine ⟨hvan_ℳ, hvan_tw, hfin_ℳ, hfin_tw, h0_eq, hmain, by omega⟩

end GmConstructibleTwist

end ChowlaAndTwinPrimeOverFqT
