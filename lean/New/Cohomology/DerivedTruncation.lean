import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Data.ZMod.Basic
import StacksFrontier.Algebra.Homology.DerivedCategory.BoundedBelowTruncation
import StacksFrontier.Algebra.Homology.DerivedCategory.BoundedCohomologicalDimensionPlus
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.CompactSupportLeray
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.FourierTransformAmplitude
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.ProperFrobeniusLeray

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-!
# 3-Column Derived-Category Truncation Inequalities

This module develops a self-contained replacement for the Leray spectral sequence for any
triangulated functor `F : DerivedCategory.Plus 𝒜 ⥤ DerivedCategory ℬ` of cohomological amplitude
`[0, 2]`, and instantiates it for compactly supported étale cohomology `RΓ_c(C, -)` on a
one-dimensional curve `C` over a separably closed field (and for its Leray composition
`RΓ_c(U, -) ≅ RΓ_c(C, Rf_!(-))` along a morphism `f : U ⟶ C`).

## Main definitions and results

* `ChowlaAndTwinPrimeOverFqT.derivedHomology`, `HasAmplitude02`, `singleBetti`.
* **Amplitude & single-degree preservation**:
  `isZero_HF_of_gt`, `isZero_HF_of_lt`, `derivedHomologyTopIsoOfIsLE`,
  `derivedHomologyTruncLETopIso`, `isZero_derivedHomology_truncLE_of_gt`.
* **Two-degree vanishing (for `MDSVanishing` / Theorem B1)**:
  `isZero_HF_of_two_degree_vanishing`, `isZero_HF_of_two_degree_vanishing'`.
* **3-column Betti sum sandwich (for `LerayGOSBetti` / Theorem C1)**:
  `module_finite_HF_of_bounded`, `isZero_HF_outside_Icc`, `sum_finrank_HF_le`,
  `sum_singleBetti_add_top_h2_le_sum_finrank_HF_add_h2`,
  `sum_singleBetti_le_sum_finrank_HF_add_h2`, `betti_sandwich_three_column`.
* **Curve & Leray instantiations**:
  `hasAmplitude02_compactlySupportedCohomology_curve`,
  `compactlySupportedCohomology_curve_two_degree_vanishing`,
  `compactlySupportedCohomology_curve_betti_sandwich`,
  `compactlySupportedCohomology_leray_curve_two_degree_vanishing`,
  `compactlySupportedCohomology_leray_curve_betti_sandwich`,
  and their `ZMod 3` specializations.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry Stacks.EtaleCohomology

namespace ChowlaAndTwinPrimeOverFqT

/-! ## §1. Linear Algebra for 3-Term and 6-Term Exact Sequences -/

section LinearAlgebra

universe r v

variable {k : Type r} [Field k]

/-- In an exact sequence `A →[f] B →[g] C` of `k`-vector spaces, if `A` and `C` are
finite-dimensional then so is `B`. -/
lemma module_finite_of_exact {A B C : Type v}
    [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C]
    (f : A →ₗ[k] B) (g : B →ₗ[k] C) (hex : LinearMap.range f = LinearMap.ker g)
    [Module.Finite k A] [Module.Finite k C] :
    Module.Finite k B := by
  have hker : Module.Finite k (LinearMap.ker g) := by
    rw [← hex]
    exact Module.Finite.range f
  have hrange : Module.Finite k (LinearMap.range g) := inferInstance
  have hquot : Module.Finite k (B ⧸ LinearMap.ker g) :=
    Module.Finite.equiv g.quotKerEquivRange.symm
  exact Module.Finite.of_submodule_quotient (LinearMap.ker g)

/-- In an exact sequence `A →[f] B →[g] C` with `B` finite-dimensional over `k`,
`dim B = dim (range f) + dim (range g)`. -/
lemma finrank_eq_finrank_range_add_finrank_range {A B C : Type v}
    [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C]
    (f : A →ₗ[k] B) (g : B →ₗ[k] C) (hex : LinearMap.range f = LinearMap.ker g)
    [Module.Finite k B] :
    Module.finrank k B =
      Module.finrank k (LinearMap.range f) + Module.finrank k (LinearMap.range g) := by
  have h := LinearMap.finrank_range_add_finrank_ker g
  rw [← hex] at h
  omega

/-- Dimension identity and finiteness for a 6-term exact sequence
`0 → A₀ →[f₀] B₀ →[g₀] C₀ →[δ] A₁ →[f₁] B₁ →[g₁] C₁ → 0` of `k`-vector spaces. -/
lemma finrank_six_term_exact {A₀ B₀ C₀ A₁ B₁ C₁ : Type v}
    [AddCommGroup A₀] [Module k A₀] [AddCommGroup B₀] [Module k B₀]
    [AddCommGroup C₀] [Module k C₀] [AddCommGroup A₁] [Module k A₁]
    [AddCommGroup B₁] [Module k B₁] [AddCommGroup C₁] [Module k C₁]
    (f₀ : A₀ →ₗ[k] B₀) (g₀ : B₀ →ₗ[k] C₀) (δ : C₀ →ₗ[k] A₁)
    (f₁ : A₁ →ₗ[k] B₁) (g₁ : B₁ →ₗ[k] C₁)
    (hf₀ : Function.Injective f₀)
    (hexB₀ : LinearMap.range f₀ = LinearMap.ker g₀)
    (hexC₀ : LinearMap.range g₀ = LinearMap.ker δ)
    (hexA₁ : LinearMap.range δ = LinearMap.ker f₁)
    (hexB₁ : LinearMap.range f₁ = LinearMap.ker g₁)
    (hg₁ : Function.Surjective g₁)
    [Module.Finite k A₀] [Module.Finite k C₀] [Module.Finite k A₁] [Module.Finite k C₁] :
    Module.Finite k B₀ ∧ Module.Finite k B₁ ∧
      Module.finrank k (LinearMap.range δ) ≤ Module.finrank k A₁ ∧
      Module.finrank k B₀ + Module.finrank k B₁ + 2 * Module.finrank k (LinearMap.range δ) =
        Module.finrank k A₀ + Module.finrank k A₁ +
          Module.finrank k C₀ + Module.finrank k C₁ := by
  have : Module.Finite k B₀ := module_finite_of_exact f₀ g₀ hexB₀
  have : Module.Finite k B₁ := module_finite_of_exact f₁ g₁ hexB₁
  have hB₀ := finrank_eq_finrank_range_add_finrank_range f₀ g₀ hexB₀
  have hB₁ := finrank_eq_finrank_range_add_finrank_range f₁ g₁ hexB₁
  have hf₀_rank : Module.finrank k (LinearMap.range f₀) = Module.finrank k A₀ :=
    LinearMap.finrank_range_of_inj hf₀
  have hg₁_rank : Module.finrank k (LinearMap.range g₁) = Module.finrank k C₁ := by
    rw [LinearMap.range_eq_top.mpr hg₁, finrank_top]
  have hδ_rank :
      Module.finrank k (LinearMap.range δ) + Module.finrank k (LinearMap.range g₀) =
        Module.finrank k C₀ := by
    rw [hexC₀]
    exact LinearMap.finrank_range_add_finrank_ker δ
  have hf₁_rank :
      Module.finrank k (LinearMap.range f₁) + Module.finrank k (LinearMap.range δ) =
        Module.finrank k A₁ := by
    rw [hexA₁]
    exact LinearMap.finrank_range_add_finrank_ker f₁
  have hr_le : Module.finrank k (LinearMap.range δ) ≤ Module.finrank k A₁ :=
    Submodule.finrank_le (LinearMap.range δ)
  refine ⟨inferInstance, inferInstance, hr_le, ?_⟩
  omega

/-- A zero object in `ModuleCat.{v} k` is subsingleton. -/
lemma subsingleton_of_isZero_moduleCat {M : ModuleCat.{v} k} (hM : IsZero M) :
    Subsingleton M := by
  refine ⟨fun x y => ?_⟩
  have hid : (𝟙 M : M ⟶ M) = 0 := hM.eq_of_src _ _
  have happly : ∀ z : M, z = 0 := fun z => by
    have := congrArg (fun φ : M ⟶ M => φ z) hid
    simpa using this
  rw [happly x, happly y]

/-- A zero object in `ModuleCat.{v} k` is finite-dimensional. -/
lemma module_finite_of_isZero_moduleCat {M : ModuleCat.{v} k} (hM : IsZero M) :
    Module.Finite k M := by
  have : Subsingleton M := subsingleton_of_isZero_moduleCat hM
  infer_instance

/-- A zero object in `ModuleCat.{v} k` has finrank `0`. -/
lemma finrank_eq_zero_of_isZero_moduleCat {M : ModuleCat.{v} k} (hM : IsZero M) :
    Module.finrank k M = 0 := by
  have : Subsingleton M := subsingleton_of_isZero_moduleCat hM
  exact Module.finrank_zero_of_subsingleton

/-- Isomorphic objects of `ModuleCat.{v} k` have equal finrank. -/
lemma finrank_eq_of_iso_moduleCat {M N : ModuleCat.{v} k} (e : M ≅ N) :
    Module.finrank k M = Module.finrank k N :=
  e.toLinearEquiv.finrank_eq

/-- Finite-dimensionality transfers across isomorphisms in `ModuleCat.{v} k`. -/
lemma module_finite_of_iso_moduleCat {M N : ModuleCat.{v} k} (e : M ≅ N) [Module.Finite k M] :
    Module.Finite k N :=
  Module.Finite.equiv e.toLinearEquiv

end LinearAlgebra

/-! ## §2. Abstract Triangulated Functors of Amplitude `[0, 2]` -/

section AbstractAmplitude

universe u₁ v₁ w₁ u₂ v₂ w₂

variable {𝒜 : Type u₁} [Category.{v₁} 𝒜] [Abelian 𝒜] [HasDerivedCategory.{w₁} 𝒜]
  {ℬ : Type u₂} [Category.{v₂} ℬ] [Abelian ℬ] [HasDerivedCategory.{w₂} ℬ]

/-- Cohomology of `F(X)` in degree `i`: `H^i(F(X))`. -/
abbrev derivedHomology (F : DerivedCategory.Plus 𝒜 ⥤ DerivedCategory ℬ)
    (X : DerivedCategory.Plus 𝒜) (i : ℤ) : ℬ :=
  (DerivedCategory.homologyFunctor ℬ i).obj (F.obj X)

/-- A functor `F : D⁺(𝒜) ⥤ D(ℬ)` has cohomological amplitude `[0, 2]` if `H^p(F(M[0])) = 0`
for every object `M : 𝒜` and every `p < 0` or `p > 2`. -/
def HasAmplitude02 (F : DerivedCategory.Plus 𝒜 ⥤ DerivedCategory ℬ) : Prop :=
  ∀ (M : 𝒜) (p : ℤ), p < 0 ∨ 2 < p →
    IsZero (derivedHomology F ((DerivedCategory.Plus.singleFunctor 𝒜 0).obj M) p)

/-- Moving the degree of a single complex across a shift-commuting functor `F : D⁺(𝒜) ⥤ D(ℬ)`:
when `p + q = r`, `H^r(F(M[-q])) ≅ H^p(F(M[0]))`. -/
def singleFunctorCompHomologyShiftIso (F : DerivedCategory.Plus 𝒜 ⥤ DerivedCategory ℬ)
    [F.CommShift ℤ] (p q r : ℤ) (hr : p + q = r) :
    DerivedCategory.Plus.singleFunctor 𝒜 q ⋙ F ⋙ DerivedCategory.homologyFunctor ℬ r ≅
      DerivedCategory.Plus.singleFunctor 𝒜 0 ⋙ F ⋙ DerivedCategory.homologyFunctor ℬ p :=
  Functor.isoWhiskerRight
      ((DerivedCategory.Plus.singleFunctors 𝒜).shiftIso (-q) q 0 (by omega)).symm
      (F ⋙ DerivedCategory.homologyFunctor ℬ r) ≪≫
    Functor.isoWhiskerLeft (DerivedCategory.Plus.singleFunctor 𝒜 0)
      (Functor.isoWhiskerRight (F.commShiftIso (-q)) (DerivedCategory.homologyFunctor ℬ r)) ≪≫
    Functor.isoWhiskerLeft (DerivedCategory.Plus.singleFunctor 𝒜 0)
      (Functor.isoWhiskerLeft F
        ((DerivedCategory.homologyFunctor ℬ 0).shiftIso (-q) r p (by omega)))

/-- For `X : D⁺(𝒜)` with `X.IsLE b`, `τ_{≥ b} X` is canonically isomorphic to `(H^b X)[-b]`. -/
def truncGEObjIsoSingleOfIsLE (X : DerivedCategory.Plus 𝒜) (b : ℤ) [X.IsLE b] :
    (DerivedCategory.Plus.TStructure.t.truncGE b).obj X ≅
      (DerivedCategory.Plus.singleFunctor 𝒜 b).obj
        ((DerivedCategory.Plus.homologyFunctor 𝒜 b).obj X) :=
  ((DerivedCategory.Plus.TStructure.t.truncGE b).mapIso
    (asIso ((DerivedCategory.Plus.TStructure.t.truncLEι b).app X))).symm ≪≫
    (DerivedCategory.Plus.truncGELTIsoHomologyFunctorCompSingleFunctor b).app X

/-- For `X : D⁺(𝒜)` concentrated in a single degree `q`, `X` is canonically isomorphic to
`(H^q X)[-q]`. -/
def isoSingleOfIsGEOfIsLE (X : DerivedCategory.Plus 𝒜) (q : ℤ) [X.IsGE q] [X.IsLE q] :
    X ≅ (DerivedCategory.Plus.singleFunctor 𝒜 q).obj
      ((DerivedCategory.Plus.homologyFunctor 𝒜 q).obj X) :=
  asIso ((DerivedCategory.Plus.TStructure.t.truncGEπ q).app X) ≪≫
    truncGEObjIsoSingleOfIsLE X q

/-- An object of `D⁺(𝒜)` whose cohomology vanishes in every degree is zero. -/
lemma isZero_of_forall_isZero_homology (X : DerivedCategory.Plus 𝒜)
    (h : ∀ q : ℤ, IsZero ((DerivedCategory.Plus.homologyFunctor 𝒜 q).obj X)) :
    IsZero X := by
  have : IsIso (0 : X ⟶ X) := by
    rw [DerivedCategory.Plus.isIso_iff]
    intro q
    rw [Functor.map_zero]
    exact ⟨0, (h q).eq_of_src _ _, (h q).eq_of_src _ _⟩
  rw [IsZero.iff_id_eq_zero, ← IsIso.inv_hom_id (0 : X ⟶ X), Limits.comp_zero]

/-- In a distinguished triangle `T` of `D(ℬ)`, if `H^{i-1}(T₃) = 0` and `H^i(T₃) = 0` then
`H^i(T₁) ⟶ H^i(T₂)` is an isomorphism. -/
lemma isIso_homologyMap_mor₁_of_isZero₃ (T : Triangle (DerivedCategory ℬ))
    (hT : T ∈ distTriang (DerivedCategory ℬ)) (i : ℤ)
    (h₁ : IsZero ((DerivedCategory.homologyFunctor ℬ (i - 1)).obj T.obj₃))
    (h₂ : IsZero ((DerivedCategory.homologyFunctor ℬ i).obj T.obj₃)) :
    IsIso ((DerivedCategory.homologyFunctor ℬ i).map T.mor₁) := by
  have : Epi ((DerivedCategory.homologyFunctor ℬ i).map T.mor₁) := by
    rw [DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff T hT i]
    exact h₂.eq_of_tgt _ _
  have : Mono ((DerivedCategory.homologyFunctor ℬ i).map T.mor₁) := by
    rw [DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff T hT (i - 1) i (by omega)]
    exact h₁.eq_of_src _ _
  exact isIso_of_mono_of_epi _

/-- In a distinguished triangle `T` of `D(ℬ)`, if `H^i(T₁) = 0` and `H^{i+1}(T₁) = 0` then
`H^i(T₂) ⟶ H^i(T₃)` is an isomorphism. -/
lemma isIso_homologyMap_mor₂_of_isZero₁ (T : Triangle (DerivedCategory ℬ))
    (hT : T ∈ distTriang (DerivedCategory ℬ)) (i : ℤ)
    (h₁ : IsZero ((DerivedCategory.homologyFunctor ℬ i).obj T.obj₁))
    (h₂ : IsZero ((DerivedCategory.homologyFunctor ℬ (i + 1)).obj T.obj₁)) :
    IsIso ((DerivedCategory.homologyFunctor ℬ i).map T.mor₂) := by
  have : Epi ((DerivedCategory.homologyFunctor ℬ i).map T.mor₂) := by
    rw [DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff T hT i (i + 1) rfl]
    exact h₂.eq_of_tgt _ _
  have : Mono ((DerivedCategory.homologyFunctor ℬ i).map T.mor₂) := by
    rw [DerivedCategory.HomologySequence.mono_homologyMap_mor₂_iff T hT i]
    exact h₁.eq_of_src _ _
  exact isIso_of_mono_of_epi _

variable (F : DerivedCategory.Plus 𝒜 ⥤ DerivedCategory ℬ) [F.CommShift ℤ]

/-- On a single object `M[-q]`, a functor of amplitude `[0, 2]` lands in degrees `≤ q + 2`. -/
lemma isLE_map_single_of_hasAmplitude02 (hAmp : HasAmplitude02 F) (q : ℤ) (M : 𝒜) :
    (F.obj ((DerivedCategory.Plus.singleFunctor 𝒜 q).obj M)).IsLE (q + 2) := by
  rw [DerivedCategory.isLE_iff]
  intro i hi
  exact (hAmp M (i - q) (Or.inr (by omega))).of_iso
    ((singleFunctorCompHomologyShiftIso F (i - q) q i (by omega)).app M)

/-- On a single object `M[-q]`, a functor of amplitude `[0, 2]` lands in degrees `≥ q`. -/
lemma isGE_map_single_of_hasAmplitude02 (hAmp : HasAmplitude02 F) (q : ℤ) (M : 𝒜) :
    (F.obj ((DerivedCategory.Plus.singleFunctor 𝒜 q).obj M)).IsGE q := by
  rw [DerivedCategory.isGE_iff]
  intro i hi
  exact (hAmp M (i - q) (Or.inl (by omega))).of_iso
    ((singleFunctorCompHomologyShiftIso F (i - q) q i (by omega)).app M)

variable [F.IsTriangulated]

/-- **Upper amplitude preservation (`IsLE` form)**: if `F` has amplitude `[0, 2]` and `X ∈ D⁺(𝒜)`
is bounded above by `b`, then `F(X)` is bounded above by `b + 2`. -/
theorem isLE_map_obj_of_isLE (hAmp : HasAmplitude02 F)
    (X : DerivedCategory.Plus 𝒜) (b : ℤ) [X.IsLE b] :
    (F.obj X).IsLE (b + 2) := by
  obtain ⟨a₀, ha₀⟩ := X.property
  have hXge : X.IsGE a₀ := (DerivedCategory.Plus.isGE_ι_obj_iff X a₀).1 ha₀
  by_cases hab : a₀ ≤ b
  · have hlen : a₀ + ((b - a₀).toNat : ℤ) = b := by
      rw [Int.toNat_of_nonneg (by omega)]
      omega
    have hXle : X.IsLE (a₀ + ((b - a₀).toNat : ℤ)) := by
      rw [hlen]
      infer_instance
    have h := Stacks.BoundedCohomologicalDimension.isLE_map_obj_of_cohomology_mem
      F ⊤ inferInstance 2
      (fun q M _ => isLE_map_single_of_hasAmplitude02 F hAmp q M)
      a₀ (b - a₀).toNat X hXge hXle (fun _ _ _ => trivial)
    rwa [hlen] at h
  · have hXzero : IsZero X := by
      refine isZero_of_forall_isZero_homology X fun q => ?_
      by_cases hqa : q < a₀
      · exact DerivedCategory.Plus.isZero_homology_of_isGE X a₀ q hqa
      · exact DerivedCategory.Plus.isZero_homology_of_isLE X b q (by omega)
    rw [DerivedCategory.isLE_iff]
    intro i _
    exact (DerivedCategory.homologyFunctor ℬ i).map_isZero (F.map_isZero hXzero)

/-- **Upper amplitude vanishing (`isZero_HF_of_gt`)**: if `H^q(X) = 0` for all `q > b`, then
`H^i(F(X)) = 0` for all `i > b + 2`. -/
theorem isZero_HF_of_gt (hAmp : HasAmplitude02 F)
    (X : DerivedCategory.Plus 𝒜) (b : ℤ)
    (hb : ∀ q : ℤ, b < q → IsZero ((DerivedCategory.Plus.homologyFunctor 𝒜 q).obj X)) :
    ∀ i : ℤ, b + 2 < i → IsZero (derivedHomology F X i) := by
  have : X.IsLE b := (DerivedCategory.Plus.isLE_iff X b).2 hb
  have : (F.obj X).IsLE (b + 2) := isLE_map_obj_of_isLE F hAmp X b
  intro i hi
  exact DerivedCategory.isZero_of_isLE (F.obj X) (b + 2) i hi

/-- **Lower amplitude preservation on bounded objects**: if `F` has amplitude `[0, 2]` and
`X ∈ D⁺(𝒜)` has cohomology in `[a, a + n]`, then `F(X)` is bounded below by `a`. -/
private theorem isGE_map_obj_of_isGE_of_isLE_add (hAmp : HasAmplitude02 F) (a : ℤ) :
    ∀ (n : ℕ) (X : DerivedCategory.Plus 𝒜), X.IsGE a → X.IsLE (a + (n : ℤ)) →
      (F.obj X).IsGE a := by
  intro n
  induction n with
  | zero =>
    intro X hGE hLE
    have : X.IsGE a := hGE
    have : X.IsLE a := by simpa using hLE
    have : (F.obj ((DerivedCategory.Plus.singleFunctor 𝒜 a).obj
        ((DerivedCategory.Plus.homologyFunctor 𝒜 a).obj X))).IsGE a :=
      isGE_map_single_of_hasAmplitude02 F hAmp a _
    exact DerivedCategory.TStructure.t.isGE_of_iso
      (F.mapIso (isoSingleOfIsGEOfIsLE X a)).symm a
  | succ n ih =>
    intro X hGE hLE
    let b' : ℤ := a + (n : ℤ)
    let b : ℤ := b' + 1
    have : X.IsGE a := hGE
    have : X.IsLE b := by simpa [b, b', Nat.cast_succ, add_assoc] using hLE
    let t := DerivedCategory.Plus.TStructure.t (C := 𝒜)
    let T := (t.triangleLEGE b' b rfl).obj X
    have hFT : F.mapTriangle.obj T ∈ distTriang (DerivedCategory ℬ) :=
      F.map_distinguished T (t.triangleLEGE_distinguished b' b rfl X)
    have h₁ : (F.mapTriangle.obj T).obj₁.IsGE a := by
      change (F.obj ((t.truncLE b').obj X)).IsGE a
      exact ih ((t.truncLE b').obj X) inferInstance inferInstance
    have h₃ : (F.mapTriangle.obj T).obj₃.IsGE a := by
      change (F.obj ((t.truncGE b).obj X)).IsGE a
      have : (F.obj ((DerivedCategory.Plus.singleFunctor 𝒜 b).obj
          ((DerivedCategory.Plus.homologyFunctor 𝒜 b).obj X))).IsGE b :=
        isGE_map_single_of_hasAmplitude02 F hAmp b _
      have h₃b : (F.obj ((t.truncGE b).obj X)).IsGE b :=
        DerivedCategory.TStructure.t.isGE_of_iso
          (F.mapIso (truncGEObjIsoSingleOfIsLE X b)).symm b
      exact DerivedCategory.TStructure.t.isGE_of_ge _ a b (by omega)
    exact DerivedCategory.TStructure.t.isGE₂ (F.mapTriangle.obj T) hFT a h₁ h₃

/-- **Lower amplitude preservation (`IsGE` form on bounded objects)**: if `F` has amplitude `[0, 2]`
and `X ∈ D⁺(𝒜)` has cohomology in `[a, b]`, then `F(X)` is bounded below by `a`. -/
theorem isGE_map_obj_of_isGE_of_isLE (hAmp : HasAmplitude02 F)
    (X : DerivedCategory.Plus 𝒜) (a b : ℤ) [X.IsGE a] [X.IsLE b] :
    (F.obj X).IsGE a := by
  by_cases hab : a ≤ b
  · have hlen : a + ((b - a).toNat : ℤ) = b := by
      rw [Int.toNat_of_nonneg (by omega)]
      omega
    have hXle : X.IsLE (a + ((b - a).toNat : ℤ)) := by
      rw [hlen]
      infer_instance
    exact isGE_map_obj_of_isGE_of_isLE_add F hAmp a (b - a).toNat X inferInstance hXle
  · have hXzero : IsZero X := by
      refine isZero_of_forall_isZero_homology X fun q => ?_
      by_cases hqa : q < a
      · exact DerivedCategory.Plus.isZero_homology_of_isGE X a q hqa
      · exact DerivedCategory.Plus.isZero_homology_of_isLE X b q (by omega)
    rw [DerivedCategory.isGE_iff]
    intro i _
    exact (DerivedCategory.homologyFunctor ℬ i).map_isZero (F.map_isZero hXzero)

/-- **Lower amplitude vanishing (`isZero_HF_of_lt`)**: for a bounded complex `X ∈ D⁺(𝒜)` whose
cohomology vanishes below `a` and above `b`, `H^i(F(X)) = 0` for all `i < a`. -/
theorem isZero_HF_of_lt (hAmp : HasAmplitude02 F)
    (X : DerivedCategory.Plus 𝒜) (a b : ℤ)
    (ha : ∀ q : ℤ, q < a → IsZero ((DerivedCategory.Plus.homologyFunctor 𝒜 q).obj X))
    (hb : ∀ q : ℤ, b < q → IsZero ((DerivedCategory.Plus.homologyFunctor 𝒜 q).obj X)) :
    ∀ i : ℤ, i < a → IsZero (derivedHomology F X i) := by
  have : X.IsGE a := (DerivedCategory.Plus.isGE_iff X a).2 ha
  have : X.IsLE b := (DerivedCategory.Plus.isLE_iff X b).2 hb
  have : (F.obj X).IsGE a := isGE_map_obj_of_isGE_of_isLE F hAmp X a b
  intro i hi
  exact DerivedCategory.isZero_of_isGE (F.obj X) a i hi

omit [F.CommShift ℤ] [F.IsTriangulated] in
/-- **Lower amplitude vanishing for left t-exact functors (no upper bound needed)**: if `F`
preserves `IsGE`, then `H^q(X) = 0` for all `q < a` implies `H^i(F(X)) = 0` for all `i < a`. -/
theorem isZero_HF_of_lt_of_preserves_isGE
    (hGE : ∀ (Y : DerivedCategory.Plus 𝒜) (a : ℤ), Y.IsGE a → (F.obj Y).IsGE a)
    (X : DerivedCategory.Plus 𝒜) (a : ℤ)
    (ha : ∀ q : ℤ, q < a → IsZero ((DerivedCategory.Plus.homologyFunctor 𝒜 q).obj X)) :
    ∀ i : ℤ, i < a → IsZero (derivedHomology F X i) := by
  have hXge : X.IsGE a := (DerivedCategory.Plus.isGE_iff X a).2 ha
  have : (F.obj X).IsGE a := hGE X a hXge
  intro i hi
  exact DerivedCategory.isZero_of_isGE (F.obj X) a i hi

/-- **Top-degree isomorphism for a bounded-above object**: if `F` has amplitude `[0, 2]` and
`X.IsLE q`, then `H^{q+2}(F(X)) ≅ H^2(F((H^q X)[0]))`. -/
def derivedHomologyTopIsoOfIsLE (hAmp : HasAmplitude02 F)
    (X : DerivedCategory.Plus 𝒜) (q : ℤ) [X.IsLE q] :
    derivedHomology F X (q + 2) ≅
      derivedHomology F
        ((DerivedCategory.Plus.singleFunctor 𝒜 0).obj
          ((DerivedCategory.Plus.homologyFunctor 𝒜 q).obj X)) 2 := by
  let t := DerivedCategory.Plus.TStructure.t (C := 𝒜)
  let T := (t.triangleLEGE (q - 1) q (by omega)).obj X
  have hFT : F.mapTriangle.obj T ∈ distTriang (DerivedCategory ℬ) :=
    F.map_distinguished T (t.triangleLEGE_distinguished (q - 1) q (by omega) X)
  haveI hLE₁ : (F.mapTriangle.obj T).obj₁.IsLE (q - 1 + 2) :=
    isLE_map_obj_of_isLE F hAmp ((t.truncLE (q - 1)).obj X) (q - 1)
  have hzero₁ : IsZero ((DerivedCategory.homologyFunctor ℬ (q + 2)).obj
      (F.mapTriangle.obj T).obj₁) :=
    DerivedCategory.isZero_of_isLE (F.mapTriangle.obj T).obj₁ (q - 1 + 2) (q + 2) (by omega)
  have hzero₂ : IsZero ((DerivedCategory.homologyFunctor ℬ (q + 2 + 1)).obj
      (F.mapTriangle.obj T).obj₁) :=
    DerivedCategory.isZero_of_isLE (F.mapTriangle.obj T).obj₁ (q - 1 + 2) (q + 2 + 1) (by omega)
  let e₂ := @asIso _ _ _ _ _
    (isIso_homologyMap_mor₂_of_isZero₁ (F.mapTriangle.obj T) hFT (q + 2) hzero₁ hzero₂)
  exact e₂ ≪≫
    (DerivedCategory.homologyFunctor ℬ (q + 2)).mapIso
      (F.mapIso (truncGEObjIsoSingleOfIsLE X q)) ≪≫
    (singleFunctorCompHomologyShiftIso F 2 q (q + 2) (by omega)).app
      ((DerivedCategory.Plus.homologyFunctor 𝒜 q).obj X)

/-- **Top-degree isomorphism for a canonical truncation**: for any `K ∈ D⁺(𝒜)` and `q : ℤ`,
`H^{q+2}(F(τ_{≤ q} K)) ≅ H^2(F((H^q K)[0]))`. -/
def derivedHomologyTruncLETopIso (hAmp : HasAmplitude02 F)
    (K : DerivedCategory.Plus 𝒜) (q : ℤ) :
    derivedHomology F ((DerivedCategory.Plus.TStructure.t.truncLE q).obj K) (q + 2) ≅
      derivedHomology F
        ((DerivedCategory.Plus.singleFunctor 𝒜 0).obj
          ((DerivedCategory.Plus.homologyFunctor 𝒜 q).obj K)) 2 :=
  haveI : IsIso ((DerivedCategory.Plus.homologyFunctor 𝒜 q).map
      ((DerivedCategory.Plus.TStructure.t.truncLEι q).app K)) :=
    DerivedCategory.Plus.isIso_homologyMap_truncLEι_app K q q le_rfl
  derivedHomologyTopIsoOfIsLE F hAmp ((DerivedCategory.Plus.TStructure.t.truncLE q).obj K) q ≪≫
    (DerivedCategory.homologyFunctor ℬ 2).mapIso
      (F.mapIso ((DerivedCategory.Plus.singleFunctor 𝒜 0).mapIso
        (asIso ((DerivedCategory.Plus.homologyFunctor 𝒜 q).map
          ((DerivedCategory.Plus.TStructure.t.truncLEι q).app K)))))

/-- **Vanishing above `q + 2` for a canonical truncation**: for any `K ∈ D⁺(𝒜)` and `i > q + 2`,
`H^i(F(τ_{≤ q} K)) = 0`. -/
theorem isZero_derivedHomology_truncLE_of_gt (hAmp : HasAmplitude02 F)
    (K : DerivedCategory.Plus 𝒜) (q : ℤ) :
    ∀ i : ℤ, q + 2 < i →
      IsZero (derivedHomology F ((DerivedCategory.Plus.TStructure.t.truncLE q).obj K) i) := by
  refine isZero_HF_of_gt F hAmp ((DerivedCategory.Plus.TStructure.t.truncLE q).obj K) q ?_
  intro r hr
  exact DerivedCategory.Plus.isZero_homology_truncLE_obj K r q hr

/-! ### Two-Degree Vanishing Lemma (for `MDSVanishing` / Theorem B1) -/

/-- **Two-Degree Vanishing Lemma**: if `F` has amplitude `[0, 2]`, `X ∈ D⁺(𝒜)` has cohomology
concentrated in degrees `≤ m`, `H^p(F((H^m X)[0])) = 0` for all `p ≥ 1`, and
`H^2(F((H^{m-1} X)[0])) = 0`, then `H^i(F(X)) = 0` for all `i ≥ m + 1`. -/
theorem isZero_HF_of_two_degree_vanishing (hAmp : HasAmplitude02 F)
    (X : DerivedCategory.Plus 𝒜) (m : ℤ)
    (hLE : ∀ q : ℤ, m < q → IsZero ((DerivedCategory.Plus.homologyFunctor 𝒜 q).obj X))
    (hTop : ∀ p : ℤ, 1 ≤ p →
      IsZero (derivedHomology F
        ((DerivedCategory.Plus.singleFunctor 𝒜 0).obj
          ((DerivedCategory.Plus.homologyFunctor 𝒜 m).obj X)) p))
    (hSub : IsZero (derivedHomology F
      ((DerivedCategory.Plus.singleFunctor 𝒜 0).obj
        ((DerivedCategory.Plus.homologyFunctor 𝒜 (m - 1)).obj X)) 2)) :
    ∀ i : ℤ, m + 1 ≤ i → IsZero (derivedHomology F X i) := by
  have : X.IsLE m := (DerivedCategory.Plus.isLE_iff X m).2 hLE
  let t := DerivedCategory.Plus.TStructure.t (C := 𝒜)
  let T := (t.triangleLEGE (m - 1) m (by omega)).obj X
  have hFT : F.mapTriangle.obj T ∈ distTriang (DerivedCategory ℬ) :=
    F.map_distinguished T (t.triangleLEGE_distinguished (m - 1) m (by omega) X)
  intro i hi
  have h₁ : IsZero ((DerivedCategory.homologyFunctor ℬ i).obj (F.mapTriangle.obj T).obj₁) := by
    change IsZero (derivedHomology F ((t.truncLE (m - 1)).obj X) i)
    by_cases him : i = m + 1
    · subst him
      have heq : (m - 1) + 2 = m + 1 := by omega
      rw [← heq]
      exact hSub.of_iso (derivedHomologyTruncLETopIso F hAmp X (m - 1))
    · exact isZero_derivedHomology_truncLE_of_gt F hAmp X (m - 1) i (by omega)
  have h₃ : IsZero ((DerivedCategory.homologyFunctor ℬ i).obj (F.mapTriangle.obj T).obj₃) := by
    change IsZero (derivedHomology F ((t.truncGE m).obj X) i)
    have e : derivedHomology F ((t.truncGE m).obj X) i ≅
        derivedHomology F
          ((DerivedCategory.Plus.singleFunctor 𝒜 0).obj
            ((DerivedCategory.Plus.homologyFunctor 𝒜 m).obj X)) (i - m) :=
      (DerivedCategory.homologyFunctor ℬ i).mapIso
        (F.mapIso (truncGEObjIsoSingleOfIsLE X m)) ≪≫
      (singleFunctorCompHomologyShiftIso F (i - m) m i (by omega)).app
        ((DerivedCategory.Plus.homologyFunctor 𝒜 m).obj X)
    exact (hTop (i - m) (by omega)).of_iso e
  exact (DerivedCategory.HomologySequence.exact₂ (F.mapTriangle.obj T) hFT i).isZero_X₂
    (h₁.eq_of_src _ _) (h₃.eq_of_tgt _ _)

/-- Convenience form of `isZero_HF_of_two_degree_vanishing` asking only for vanishing at `p = 1`
and `p = 2` on `H^m(X)` (since `p > 2` vanishes automatically by amplitude `[0, 2]`). -/
theorem isZero_HF_of_two_degree_vanishing' (hAmp : HasAmplitude02 F)
    (X : DerivedCategory.Plus 𝒜) (m : ℤ)
    (hLE : ∀ q : ℤ, m < q → IsZero ((DerivedCategory.Plus.homologyFunctor 𝒜 q).obj X))
    (hTop1 : IsZero (derivedHomology F
      ((DerivedCategory.Plus.singleFunctor 𝒜 0).obj
        ((DerivedCategory.Plus.homologyFunctor 𝒜 m).obj X)) 1))
    (hTop2 : IsZero (derivedHomology F
      ((DerivedCategory.Plus.singleFunctor 𝒜 0).obj
        ((DerivedCategory.Plus.homologyFunctor 𝒜 m).obj X)) 2))
    (hSub : IsZero (derivedHomology F
      ((DerivedCategory.Plus.singleFunctor 𝒜 0).obj
        ((DerivedCategory.Plus.homologyFunctor 𝒜 (m - 1)).obj X)) 2)) :
    ∀ i : ℤ, m + 1 ≤ i → IsZero (derivedHomology F X i) := by
  refine isZero_HF_of_two_degree_vanishing F hAmp X m hLE (fun p hp => ?_) hSub
  by_cases hp1 : p = 1
  · subst hp1; exact hTop1
  · by_cases hp2 : p = 2
    · subst hp2; exact hTop2
    · exact hAmp _ p (Or.inr (by omega))

end AbstractAmplitude

/-! ## §3. 3-Column Betti Sum Sandwich Theorem (for `LerayGOSBetti` / Theorem C1) -/

section BettiSandwich

universe u₁ v₁ w₁ r v w

variable {k : Type r} [Field k]
  {𝒜 : Type u₁} [Category.{v₁} 𝒜] [Abelian 𝒜] [HasDerivedCategory.{w₁} 𝒜]
  [HasDerivedCategory.{w} (ModuleCat.{v} k)]

/-- The `p`-th Betti number `dim_k H^p(F(M[0]))` of a single object `M : 𝒜`. -/
abbrev singleBetti (F : DerivedCategory.Plus 𝒜 ⥤ DerivedCategory (ModuleCat.{v} k))
    (M : 𝒜) (p : ℤ) : ℕ :=
  Module.finrank k ↥(derivedHomology F ((DerivedCategory.Plus.singleFunctor 𝒜 0).obj M) p)

variable (F : DerivedCategory.Plus 𝒜 ⥤ DerivedCategory (ModuleCat.{v} k))

/-- `singleBetti` is invariant under isomorphism in `𝒜`. -/
lemma singleBetti_eq_of_iso {M N : 𝒜} (e : M ≅ N) (p : ℤ) :
    singleBetti F M p = singleBetti F N p :=
  finrank_eq_of_iso_moduleCat
    ((DerivedCategory.homologyFunctor (ModuleCat.{v} k) p).mapIso
      (F.mapIso ((DerivedCategory.Plus.singleFunctor 𝒜 0).mapIso e)))

/-- For a functor of amplitude `[0, 2]`, finite-dimensionality of `H^p(F(M[0]))` for `p ∈ {0, 1, 2}`
implies finite-dimensionality for all `p : ℤ`. -/
lemma module_finite_single_of_mem_012 (hAmp : HasAmplitude02 F) (M : 𝒜)
    (hFin : ∀ p ∈ ({0, 1, 2} : Finset ℤ),
      Module.Finite k ↥(derivedHomology F ((DerivedCategory.Plus.singleFunctor 𝒜 0).obj M) p)) :
    ∀ p : ℤ,
      Module.Finite k ↥(derivedHomology F ((DerivedCategory.Plus.singleFunctor 𝒜 0).obj M) p) := by
  intro p
  by_cases hp : p < 0 ∨ 2 < p
  · exact module_finite_of_isZero_moduleCat (hAmp M p hp)
  · have hmem : p ∈ ({0, 1, 2} : Finset ℤ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    exact hFin p hmem

variable [F.CommShift ℤ] [F.IsTriangulated]

/-- **One truncation step for the 3-column Betti sandwich**: given `a ≤ b'`, `b = b' + 1`, and
`X` bounded above by `b`, setting `Y = τ_{≤ b'} X`, if `H^i(F(Y))` is finite-dimensional for all
`i` and `H^p(F((H^b X)[0]))` is finite-dimensional for `p ∈ {0, 1, 2}`, then `H^i(F(X))` is
finite-dimensional for all `i`, and there exists `r ≤ singleBetti F (H^{b'} X) 2` such that
`(∑_{i ∈ [a, b+2]} dim H^i(F(X))) + 2r = (∑_{i ∈ [a, b'+2]} dim H^i(F(Y))) + h^0_b + h^1_b + h^2_b`. -/
private lemma betti_truncation_step (hAmp : HasAmplitude02 F)
    (X : DerivedCategory.Plus 𝒜) (a b' : ℤ) (hab' : a ≤ b')
    [X.IsLE (b' + 1)]
    (hFinY : ∀ i : ℤ, Module.Finite k
      ↥(derivedHomology F ((DerivedCategory.Plus.TStructure.t.truncLE b').obj X) i))
    (hFinTop : ∀ p ∈ ({0, 1, 2} : Finset ℤ),
      Module.Finite k ↥(derivedHomology F
        ((DerivedCategory.Plus.singleFunctor 𝒜 0).obj
          ((DerivedCategory.Plus.homologyFunctor 𝒜 (b' + 1)).obj X)) p)) :
    (∀ i : ℤ, Module.Finite k ↥(derivedHomology F X i)) ∧
    ∃ r : ℕ,
      r ≤ singleBetti F ((DerivedCategory.Plus.homologyFunctor 𝒜 b').obj X) 2 ∧
      (∑ i ∈ Finset.Icc a (b' + 1 + 2), Module.finrank k ↥(derivedHomology F X i)) + 2 * r =
        (∑ i ∈ Finset.Icc a (b' + 2),
          Module.finrank k
            ↥(derivedHomology F ((DerivedCategory.Plus.TStructure.t.truncLE b').obj X) i)) +
          singleBetti F ((DerivedCategory.Plus.homologyFunctor 𝒜 (b' + 1)).obj X) 0 +
          singleBetti F ((DerivedCategory.Plus.homologyFunctor 𝒜 (b' + 1)).obj X) 1 +
          singleBetti F ((DerivedCategory.Plus.homologyFunctor 𝒜 (b' + 1)).obj X) 2 := by
  let b : ℤ := b' + 1
  let t := DerivedCategory.Plus.TStructure.t (C := 𝒜)
  let Y := (t.truncLE b').obj X
  let Z := (t.truncGE b).obj X
  let M := (DerivedCategory.Plus.homologyFunctor 𝒜 b).obj X
  let T := (t.triangleLEGE b' b rfl).obj X
  let FT := F.mapTriangle.obj T
  have hFT : FT ∈ distTriang (DerivedCategory (ModuleCat.{v} k)) :=
    F.map_distinguished T (t.triangleLEGE_distinguished b' b rfl X)
  -- Identify `H^i(F(Z)) ≅ H^{i - b}(F(M[0]))`.
  have eZ : ∀ i : ℤ, derivedHomology F Z i ≅
      derivedHomology F ((DerivedCategory.Plus.singleFunctor 𝒜 0).obj M) (i - b) := fun i =>
    (DerivedCategory.homologyFunctor (ModuleCat.{v} k) i).mapIso
      (F.mapIso (truncGEObjIsoSingleOfIsLE X b)) ≪≫
    (singleFunctorCompHomologyShiftIso F (i - b) b i (by omega)).app M
  have hZ_zero_lt : ∀ i : ℤ, i < b → IsZero (derivedHomology F Z i) := fun i hi =>
    (hAmp M (i - b) (Or.inl (by omega))).of_iso (eZ i)
  have hZ_zero_gt : ∀ i : ℤ, b + 2 < i → IsZero (derivedHomology F Z i) := fun i hi =>
    (hAmp M (i - b) (Or.inr (by omega))).of_iso (eZ i)
  have hFinZ : ∀ i : ℤ, Module.Finite k ↥(derivedHomology F Z i) := fun i =>
    have : Module.Finite k
        ↥(derivedHomology F ((DerivedCategory.Plus.singleFunctor 𝒜 0).obj M) (i - b)) :=
      module_finite_single_of_mem_012 F hAmp M hFinTop (i - b)
    module_finite_of_iso_moduleCat (eZ i).symm
  have hY_zero_gt : ∀ i : ℤ, b' + 2 < i → IsZero (derivedHomology F Y i) :=
    isZero_derivedHomology_truncLE_of_gt F hAmp X b'
  -- For `i < b`, `H^i(F(Y)) ≅ H^i(F(X))`.
  have hiso_lt : ∀ i : ℤ, i < b →
      IsIso ((DerivedCategory.homologyFunctor (ModuleCat.{v} k) i).map FT.mor₁) := fun i hi =>
    isIso_homologyMap_mor₁_of_isZero₃ FT hFT i
      (hZ_zero_lt (i - 1) (by omega)) (hZ_zero_lt i hi)
  -- For `i = b + 2`, `H^{b+2}(F(X)) ≅ H^{b+2}(F(Z))`.
  have hiso_top :
      IsIso ((DerivedCategory.homologyFunctor (ModuleCat.{v} k) (b + 2)).map FT.mor₂) :=
    isIso_homologyMap_mor₂_of_isZero₁ FT hFT (b + 2)
      (hY_zero_gt (b + 2) (by omega)) (hY_zero_gt (b + 2 + 1) (by omega))
  -- Apply the 6-term exact sequence at degrees `b` and `b + 1`.
  let f₀ := (DerivedCategory.homologyFunctor (ModuleCat.{v} k) b).map FT.mor₁
  let g₀ := (DerivedCategory.homologyFunctor (ModuleCat.{v} k) b).map FT.mor₂
  let δ := DerivedCategory.HomologySequence.δ FT b (b + 1) rfl
  let f₁ := (DerivedCategory.homologyFunctor (ModuleCat.{v} k) (b + 1)).map FT.mor₁
  let g₁ := (DerivedCategory.homologyFunctor (ModuleCat.{v} k) (b + 1)).map FT.mor₂
  have hmono_f₀ : Mono f₀ := by
    rw [DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff FT hFT (b - 1) b (by omega)]
    exact (hZ_zero_lt (b - 1) (by omega)).eq_of_src _ _
  have hepi_g₁ : Epi g₁ := by
    rw [DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff FT hFT (b + 1) (b + 2) (by omega)]
    exact (hY_zero_gt (b + 2) (by omega)).eq_of_tgt _ _
  have : Module.Finite k ↥((DerivedCategory.homologyFunctor (ModuleCat.{v} k) b).obj FT.obj₁) :=
    hFinY b
  have : Module.Finite k ↥((DerivedCategory.homologyFunctor (ModuleCat.{v} k) (b + 1)).obj FT.obj₁) :=
    hFinY (b + 1)
  have : Module.Finite k ↥((DerivedCategory.homologyFunctor (ModuleCat.{v} k) b).obj FT.obj₃) :=
    hFinZ b
  have : Module.Finite k ↥((DerivedCategory.homologyFunctor (ModuleCat.{v} k) (b + 1)).obj FT.obj₃) :=
    hFinZ (b + 1)
  obtain ⟨hFinXb, hFinXb1, hr_le_Y, h6eq⟩ :=
    finrank_six_term_exact f₀.hom g₀.hom δ.hom f₁.hom g₁.hom
      ((ModuleCat.mono_iff_injective f₀).mp hmono_f₀)
      (DerivedCategory.HomologySequence.exact₂ FT hFT b).moduleCat_range_eq_ker
      (DerivedCategory.HomologySequence.exact₃ FT hFT b (b + 1) rfl).moduleCat_range_eq_ker
      (DerivedCategory.HomologySequence.exact₁ FT hFT b (b + 1) rfl).moduleCat_range_eq_ker
      (DerivedCategory.HomologySequence.exact₂ FT hFT (b + 1)).moduleCat_range_eq_ker
      ((ModuleCat.epi_iff_surjective g₁).mp hepi_g₁)
  -- Finiteness of `H^i(F(X))` for all `i : ℤ`.
  have hFinX : ∀ i : ℤ, Module.Finite k ↥(derivedHomology F X i) := fun i => by
    by_cases hlt : i < b
    · have : Module.Finite k ↥((DerivedCategory.homologyFunctor (ModuleCat.{v} k) i).obj FT.obj₁) :=
        hFinY i
      exact module_finite_of_iso_moduleCat (@asIso _ _ _ _ _ (hiso_lt i hlt))
    · by_cases hib : i = b
      · subst hib; exact hFinXb
      · by_cases hib1 : i = b + 1
        · subst hib1; exact hFinXb1
        · by_cases hib2 : i = b + 2
          · subst hib2
            have : Module.Finite k
                ↥((DerivedCategory.homologyFunctor (ModuleCat.{v} k) (b + 2)).obj FT.obj₃) :=
              hFinZ (b + 2)
            exact module_finite_of_iso_moduleCat (@asIso _ _ _ _ _ hiso_top).symm
          · exact module_finite_of_isZero_moduleCat
              (isZero_HF_of_gt F hAmp X b
                (fun q hq => DerivedCategory.Plus.isZero_homology_of_isLE X b q hq) i (by omega))
  -- Translate `finrank (H^{b+1}(F(Y)))` and `finrank (H^{b+p}(F(Z)))` to `singleBetti`.
  have hYb1 : Module.finrank k ↥(derivedHomology F Y (b + 1)) =
      singleBetti F ((DerivedCategory.Plus.homologyFunctor 𝒜 b').obj X) 2 := by
    have heq : b + 1 = b' + 2 := by omega
    rw [heq]
    exact finrank_eq_of_iso_moduleCat (derivedHomologyTruncLETopIso F hAmp X b')
  have hZb0 : Module.finrank k ↥(derivedHomology F Z b) = singleBetti F M 0 := by
    have e := eZ b
    rw [sub_self] at e
    exact finrank_eq_of_iso_moduleCat e
  have hZb1 : Module.finrank k ↥(derivedHomology F Z (b + 1)) = singleBetti F M 1 := by
    have e := eZ (b + 1)
    rw [show b + 1 - b = 1 by omega] at e
    exact finrank_eq_of_iso_moduleCat e
  have hXb2 : Module.finrank k ↥(derivedHomology F X (b + 2)) = singleBetti F M 2 := by
    have e := asIso ((DerivedCategory.homologyFunctor (ModuleCat.{v} k) (b + 2)).map FT.mor₂) ≪≫
      eZ (b + 2)
    rw [show b + 2 - b = 2 by omega] at e
    exact finrank_eq_of_iso_moduleCat e
  -- Compare sums over `Finset.Icc a b'`, where `H^i(F(X)) ≅ H^i(F(Y))`.
  have hsum_low :
      ∑ i ∈ Finset.Icc a b', Module.finrank k ↥(derivedHomology F X i) =
        ∑ i ∈ Finset.Icc a b', Module.finrank k ↥(derivedHomology F Y i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hib : i < b := by
      have := (Finset.mem_Icc.mp hi).2
      omega
    have := hiso_lt i hib
    exact (finrank_eq_of_iso_moduleCat
      (asIso ((DerivedCategory.homologyFunctor (ModuleCat.{v} k) i).map FT.mor₁))).symm
  -- Split `Icc a (b' + 2)` and `Icc a (b + 2)` into `Icc a b'` plus the top terms.
  have hIcc_Y :
      Finset.Icc a (b' + 2) = insert (b + 1) (insert b (Finset.Icc a b')) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hIcc_X :
      Finset.Icc a (b + 2) = insert (b + 2) (insert (b + 1) (insert b (Finset.Icc a b'))) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hsumY_split :
      ∑ i ∈ Finset.Icc a (b' + 2), Module.finrank k ↥(derivedHomology F Y i) =
        Module.finrank k ↥(derivedHomology F Y (b + 1)) +
          Module.finrank k ↥(derivedHomology F Y b) +
          ∑ i ∈ Finset.Icc a b', Module.finrank k ↥(derivedHomology F Y i) := by
    rw [hIcc_Y,
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    ring
  have hsumX_split :
      ∑ i ∈ Finset.Icc a (b + 2), Module.finrank k ↥(derivedHomology F X i) =
        Module.finrank k ↥(derivedHomology F X (b + 2)) +
          Module.finrank k ↥(derivedHomology F X (b + 1)) +
          Module.finrank k ↥(derivedHomology F X b) +
          ∑ i ∈ Finset.Icc a b', Module.finrank k ↥(derivedHomology F X i) := by
    rw [hIcc_X,
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    ring
  change Module.finrank k (LinearMap.range δ.hom) ≤
    Module.finrank k ↥(derivedHomology F Y (b + 1)) at hr_le_Y
  change Module.finrank k ↥(derivedHomology F X b) +
      Module.finrank k ↥(derivedHomology F X (b + 1)) +
      2 * Module.finrank k (LinearMap.range δ.hom) =
    Module.finrank k ↥(derivedHomology F Y b) +
      Module.finrank k ↥(derivedHomology F Y (b + 1)) +
      Module.finrank k ↥(derivedHomology F Z b) +
      Module.finrank k ↥(derivedHomology F Z (b + 1)) at h6eq
  refine ⟨hFinX, Module.finrank k (LinearMap.range δ.hom), ?_, ?_⟩
  · simpa [hYb1] using hr_le_Y
  · change (∑ i ∈ Finset.Icc a (b + 2), Module.finrank k ↥(derivedHomology F X i)) +
        2 * Module.finrank k (LinearMap.range δ.hom) =
      (∑ i ∈ Finset.Icc a (b' + 2), Module.finrank k ↥(derivedHomology F Y i)) +
        singleBetti F M 0 + singleBetti F M 1 + singleBetti F M 2
    rw [hsumX_split, hsumY_split, hsum_low, hXb2]
    rw [hZb0, hZb1] at h6eq
    omega

/-- Inductive core of the 3-column Betti sandwich theorem on a window `[a, a + n]`. -/
private lemma betti_sandwich_aux (hAmp : HasAmplitude02 F) (a : ℤ) :
    ∀ (n : ℕ) (X : DerivedCategory.Plus 𝒜),
      X.IsGE a → X.IsLE (a + (n : ℤ)) →
      (∀ q ∈ Finset.Icc a (a + (n : ℤ)), ∀ p ∈ ({0, 1, 2} : Finset ℤ),
        Module.Finite k ↥(derivedHomology F
          ((DerivedCategory.Plus.singleFunctor 𝒜 0).obj
            ((DerivedCategory.Plus.homologyFunctor 𝒜 q).obj X)) p)) →
      (∀ i : ℤ, Module.Finite k ↥(derivedHomology F X i)) ∧
      (∑ i ∈ Finset.Icc a (a + (n : ℤ) + 2), Module.finrank k ↥(derivedHomology F X i) ≤
        ∑ q ∈ Finset.Icc a (a + (n : ℤ)),
          (singleBetti F ((DerivedCategory.Plus.homologyFunctor 𝒜 q).obj X) 0 +
            singleBetti F ((DerivedCategory.Plus.homologyFunctor 𝒜 q).obj X) 1 +
            singleBetti F ((DerivedCategory.Plus.homologyFunctor 𝒜 q).obj X) 2)) ∧
      ((∑ q ∈ Finset.Icc a (a + (n : ℤ)),
          (singleBetti F ((DerivedCategory.Plus.homologyFunctor 𝒜 q).obj X) 0 +
            singleBetti F ((DerivedCategory.Plus.homologyFunctor 𝒜 q).obj X) 1)) +
          singleBetti F ((DerivedCategory.Plus.homologyFunctor 𝒜 (a + (n : ℤ))).obj X) 2 ≤
        (∑ i ∈ Finset.Icc a (a + (n : ℤ) + 2), Module.finrank k ↥(derivedHomology F X i)) +
          ∑ q ∈ Finset.Icc a (a + (n : ℤ) - 1),
            singleBetti F ((DerivedCategory.Plus.homologyFunctor 𝒜 q).obj X) 2) := by
  intro n
  induction n with
  | zero =>
    intro X hGE hLE hFin
    have : X.IsGE a := hGE
    have : X.IsLE a := by simpa using hLE
    let M := (DerivedCategory.Plus.homologyFunctor 𝒜 a).obj X
    have eX : ∀ i : ℤ, derivedHomology F X i ≅
        derivedHomology F ((DerivedCategory.Plus.singleFunctor 𝒜 0).obj M) (i - a) := fun i =>
      (DerivedCategory.homologyFunctor (ModuleCat.{v} k) i).mapIso
        (F.mapIso (isoSingleOfIsGEOfIsLE X a)) ≪≫
      (singleFunctorCompHomologyShiftIso F (i - a) a i (by omega)).app M
    have hFinM : ∀ p ∈ ({0, 1, 2} : Finset ℤ),
        Module.Finite k ↥(derivedHomology F ((DerivedCategory.Plus.singleFunctor 𝒜 0).obj M) p) :=
      hFin a (by simp)
    have hFinX : ∀ i : ℤ, Module.Finite k ↥(derivedHomology F X i) := fun i =>
      have := module_finite_single_of_mem_012 F hAmp M hFinM (i - a)
      module_finite_of_iso_moduleCat (eX i).symm
    have hIcc3 : Finset.Icc a (a + 2) = {a, a + 1, a + 2} := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      omega
    have hsumX : ∑ i ∈ Finset.Icc a (a + 2), Module.finrank k ↥(derivedHomology F X i) =
        singleBetti F M 0 + singleBetti F M 1 + singleBetti F M 2 := by
      rw [hIcc3,
        Finset.sum_insert (by simp),
        Finset.sum_insert (by simp),
        Finset.sum_singleton]
      have h0 : Module.finrank k ↥(derivedHomology F X a) = singleBetti F M 0 := by
        have e := eX a
        rw [sub_self] at e
        exact finrank_eq_of_iso_moduleCat e
      have h1 : Module.finrank k ↥(derivedHomology F X (a + 1)) = singleBetti F M 1 := by
        have e := eX (a + 1)
        rw [show a + 1 - a = 1 by omega] at e
        exact finrank_eq_of_iso_moduleCat e
      have h2 : Module.finrank k ↥(derivedHomology F X (a + 2)) = singleBetti F M 2 := by
        have e := eX (a + 2)
        rw [show a + 2 - a = 2 by omega] at e
        exact finrank_eq_of_iso_moduleCat e
      rw [h0, h1, h2]
      ring
    have hIccEmpty : Finset.Icc a (a - 1) = ∅ := by
      ext i
      simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]
      omega
    refine ⟨hFinX, ?_, ?_⟩
    · simp only [Nat.cast_zero, add_zero, Finset.Icc_self, Finset.sum_singleton, hsumX]
      exact le_rfl
    · simp only [Nat.cast_zero, add_zero, Finset.Icc_self, Finset.sum_singleton,
        hIccEmpty, Finset.sum_empty, hsumX]
      exact le_rfl
  | succ n ih =>
    intro X hGE hLE hFin
    let b' : ℤ := a + (n : ℤ)
    let b : ℤ := b' + 1
    have hb_eq : a + ((n + 1 : ℕ) : ℤ) = b := by
      dsimp [b, b']
      ring
    rw [hb_eq] at hLE hFin ⊢
    have : X.IsGE a := hGE
    have : X.IsLE b := hLE
    let t := DerivedCategory.Plus.TStructure.t (C := 𝒜)
    let Y := (t.truncLE b').obj X
    let hIsoY : ∀ q : ℤ, q ≤ b' →
        ((DerivedCategory.Plus.homologyFunctor 𝒜 q).obj Y ≅
          (DerivedCategory.Plus.homologyFunctor 𝒜 q).obj X) := fun q hq =>
      haveI := DerivedCategory.Plus.isIso_homologyMap_truncLEι_app X q b' hq
      asIso ((DerivedCategory.Plus.homologyFunctor 𝒜 q).map ((t.truncLEι b').app X))
    have hBettiY : ∀ q : ℤ, q ≤ b' → ∀ p : ℤ,
        singleBetti F ((DerivedCategory.Plus.homologyFunctor 𝒜 q).obj Y) p =
          singleBetti F ((DerivedCategory.Plus.homologyFunctor 𝒜 q).obj X) p := fun q hq p =>
      singleBetti_eq_of_iso F (hIsoY q hq) p
    have hFinY_hyp : ∀ q ∈ Finset.Icc a b', ∀ p ∈ ({0, 1, 2} : Finset ℤ),
        Module.Finite k ↥(derivedHomology F
          ((DerivedCategory.Plus.singleFunctor 𝒜 0).obj
            ((DerivedCategory.Plus.homologyFunctor 𝒜 q).obj Y)) p) := by
      intro q hq p hp
      have hqb' : q ≤ b' := (Finset.mem_Icc.mp hq).2
      have := hFin q (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hq).1, by omega⟩) p hp
      exact module_finite_of_iso_moduleCat
        ((DerivedCategory.homologyFunctor (ModuleCat.{v} k) p).mapIso
          (F.mapIso ((DerivedCategory.Plus.singleFunctor 𝒜 0).mapIso (hIsoY q hqb').symm)))
    obtain ⟨hFinY, hUpY, hLowY⟩ := ih Y inferInstance inferInstance hFinY_hyp
    obtain ⟨hFinX, r, hr_le, hstep⟩ :=
      betti_truncation_step F hAmp X a b' (by dsimp [b']; omega) hFinY
        (hFin b (Finset.mem_Icc.mpr ⟨by dsimp [b, b']; omega, le_rfl⟩))
    change (∑ i ∈ Finset.Icc a (b + 2), Module.finrank k ↥(derivedHomology F X i)) + 2 * r =
      (∑ i ∈ Finset.Icc a (b' + 2), Module.finrank k ↥(derivedHomology F Y i)) +
        singleBetti F ((DerivedCategory.Plus.homologyFunctor 𝒜 b).obj X) 0 +
        singleBetti F ((DerivedCategory.Plus.homologyFunctor 𝒜 b).obj X) 1 +
        singleBetti F ((DerivedCategory.Plus.homologyFunctor 𝒜 b).obj X) 2 at hstep
    -- Rewrite the IH sums from `Y` to `X`.
    have hUpY_X :
        ∑ i ∈ Finset.Icc a (b' + 2), Module.finrank k ↥(derivedHomology F Y i) ≤
          ∑ q ∈ Finset.Icc a b',
            (singleBetti F ((DerivedCategory.Plus.homologyFunctor 𝒜 q).obj X) 0 +
              singleBetti F ((DerivedCategory.Plus.homologyFunctor 𝒜 q).obj X) 1 +
              singleBetti F ((DerivedCategory.Plus.homologyFunctor 𝒜 q).obj X) 2) := by
      change ∑ i ∈ Finset.Icc a (b' + 2), Module.finrank k ↥(derivedHomology F Y i) ≤ _ at hUpY
      refine hUpY.trans_eq (Finset.sum_congr rfl fun q hq => ?_)
      have hqb' := (Finset.mem_Icc.mp hq).2
      rw [hBettiY q hqb' 0, hBettiY q hqb' 1, hBettiY q hqb' 2]
    have hLowY_X :
        (∑ q ∈ Finset.Icc a b',
            (singleBetti F ((DerivedCategory.Plus.homologyFunctor 𝒜 q).obj X) 0 +
              singleBetti F ((DerivedCategory.Plus.homologyFunctor 𝒜 q).obj X) 1)) +
            singleBetti F ((DerivedCategory.Plus.homologyFunctor 𝒜 b').obj X) 2 ≤
          (∑ i ∈ Finset.Icc a (b' + 2), Module.finrank k ↥(derivedHomology F Y i)) +
            ∑ q ∈ Finset.Icc a (b' - 1),
              singleBetti F ((DerivedCategory.Plus.homologyFunctor 𝒜 q).obj X) 2 := by
      change (∑ q ∈ Finset.Icc a b',
            (singleBetti F ((DerivedCategory.Plus.homologyFunctor 𝒜 q).obj Y) 0 +
              singleBetti F ((DerivedCategory.Plus.homologyFunctor 𝒜 q).obj Y) 1)) +
            singleBetti F ((DerivedCategory.Plus.homologyFunctor 𝒜 b').obj Y) 2 ≤
          (∑ i ∈ Finset.Icc a (b' + 2), Module.finrank k ↥(derivedHomology F Y i)) +
            ∑ q ∈ Finset.Icc a (b' - 1),
              singleBetti F ((DerivedCategory.Plus.homologyFunctor 𝒜 q).obj Y) 2 at hLowY
      have hL1 : ∑ q ∈ Finset.Icc a b',
            (singleBetti F ((DerivedCategory.Plus.homologyFunctor 𝒜 q).obj Y) 0 +
              singleBetti F ((DerivedCategory.Plus.homologyFunctor 𝒜 q).obj Y) 1) =
          ∑ q ∈ Finset.Icc a b',
            (singleBetti F ((DerivedCategory.Plus.homologyFunctor 𝒜 q).obj X) 0 +
              singleBetti F ((DerivedCategory.Plus.homologyFunctor 𝒜 q).obj X) 1) :=
        Finset.sum_congr rfl fun q hq => by
          have hqb' := (Finset.mem_Icc.mp hq).2
          rw [hBettiY q hqb' 0, hBettiY q hqb' 1]
      have hL2 : singleBetti F ((DerivedCategory.Plus.homologyFunctor 𝒜 b').obj Y) 2 =
          singleBetti F ((DerivedCategory.Plus.homologyFunctor 𝒜 b').obj X) 2 :=
        hBettiY b' le_rfl 2
      have hR2 : ∑ q ∈ Finset.Icc a (b' - 1),
            singleBetti F ((DerivedCategory.Plus.homologyFunctor 𝒜 q).obj Y) 2 =
          ∑ q ∈ Finset.Icc a (b' - 1),
            singleBetti F ((DerivedCategory.Plus.homologyFunctor 𝒜 q).obj X) 2 :=
        Finset.sum_congr rfl fun q hq => hBettiY q (by have := (Finset.mem_Icc.mp hq).2; omega) 2
      rwa [hL1, hL2, hR2] at hLowY
    -- Split `Finset.Icc a b = insert b (Finset.Icc a b')` and
    -- `Finset.Icc a b' = insert b' (Finset.Icc a (b' - 1))`.
    have hIcc_b : Finset.Icc a b = insert b (Finset.Icc a b') := by
      ext q
      simp only [Finset.mem_Icc, Finset.mem_insert]
      dsimp [b, b']
      omega
    have hb_not_mem : b ∉ Finset.Icc a b' := by
      simp only [Finset.mem_Icc]
      dsimp [b]
      omega
    have hIcc_b' : Finset.Icc a b' = insert b' (Finset.Icc a (b' - 1)) := by
      ext q
      simp only [Finset.mem_Icc, Finset.mem_insert]
      dsimp [b']
      omega
    have hb'_not_mem : b' ∉ Finset.Icc a (b' - 1) := by
      simp only [Finset.mem_Icc]
      omega
    have hR_split :
        ∑ q ∈ Finset.Icc a (b - 1),
            singleBetti F ((DerivedCategory.Plus.homologyFunctor 𝒜 q).obj X) 2 =
          singleBetti F ((DerivedCategory.Plus.homologyFunctor 𝒜 b').obj X) 2 +
            ∑ q ∈ Finset.Icc a (b' - 1),
              singleBetti F ((DerivedCategory.Plus.homologyFunctor 𝒜 q).obj X) 2 := by
      rw [show b - 1 = b' by dsimp [b]; omega, hIcc_b', Finset.sum_insert hb'_not_mem]
    refine ⟨hFinX, ?_, ?_⟩
    · -- Upper bound
      rw [hIcc_b, Finset.sum_insert hb_not_mem]
      omega
    · -- Sharp lower bound: `2 * r ≤ 2 * h^2_{b'}` cancels cleanly in `ℕ`!
      rw [hIcc_b, Finset.sum_insert hb_not_mem, hR_split]
      omega

/-- **Finiteness of `H^i(F(X))`** for a bounded complex `X` whose cohomology lies in `[a, b]`
and whose single-degree pieces have finite-dimensional `F`-cohomology in degrees `{0, 1, 2}`. -/
theorem module_finite_HF_of_bounded (hAmp : HasAmplitude02 F)
    (X : DerivedCategory.Plus 𝒜) (a b : ℤ)
    (hSupp : ∀ q : ℤ, q ∉ Finset.Icc a b →
      IsZero ((DerivedCategory.Plus.homologyFunctor 𝒜 q).obj X))
    (hFin : ∀ q ∈ Finset.Icc a b, ∀ p ∈ ({0, 1, 2} : Finset ℤ),
      Module.Finite k ↥(derivedHomology F
        ((DerivedCategory.Plus.singleFunctor 𝒜 0).obj
          ((DerivedCategory.Plus.homologyFunctor 𝒜 q).obj X)) p)) :
    ∀ i : ℤ, Module.Finite k ↥(derivedHomology F X i) := by
  by_cases hab : a ≤ b
  · have hGE : X.IsGE a := (DerivedCategory.Plus.isGE_iff X a).2 fun q hq =>
      hSupp q (by simp only [Finset.mem_Icc]; omega)
    have hLE : X.IsLE b := (DerivedCategory.Plus.isLE_iff X b).2 fun q hq =>
      hSupp q (by simp only [Finset.mem_Icc]; omega)
    have hlen : a + ((b - a).toNat : ℤ) = b := by
      rw [Int.toNat_of_nonneg (by omega)]; omega
    exact (betti_sandwich_aux F hAmp a (b - a).toNat X hGE
      (by rwa [hlen]) (by rwa [hlen])).1
  · have hXzero : IsZero X := isZero_of_forall_isZero_homology X fun q =>
      hSupp q (by simp only [Finset.mem_Icc]; omega)
    intro i
    exact module_finite_of_isZero_moduleCat
      ((DerivedCategory.homologyFunctor (ModuleCat.{v} k) i).map_isZero (F.map_isZero hXzero))

/-- **Support vanishing outside `[a, b + 2]`**: if `H^q(X) = 0` outside `[a, b]`, then
`H^i(F(X)) = 0` outside `[a, b + 2]`. -/
theorem isZero_HF_outside_Icc (hAmp : HasAmplitude02 F)
    (X : DerivedCategory.Plus 𝒜) (a b : ℤ)
    (hSupp : ∀ q : ℤ, q ∉ Finset.Icc a b →
      IsZero ((DerivedCategory.Plus.homologyFunctor 𝒜 q).obj X)) :
    ∀ i : ℤ, i ∉ Finset.Icc a (b + 2) → IsZero (derivedHomology F X i) := by
  have ha : ∀ q : ℤ, q < a → IsZero ((DerivedCategory.Plus.homologyFunctor 𝒜 q).obj X) :=
    fun q hq => hSupp q (by simp only [Finset.mem_Icc]; omega)
  have hb : ∀ q : ℤ, b < q → IsZero ((DerivedCategory.Plus.homologyFunctor 𝒜 q).obj X) :=
    fun q hq => hSupp q (by simp only [Finset.mem_Icc]; omega)
  intro i hi
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hi
  rcases hi with hlt | hgt
  · exact isZero_HF_of_lt F hAmp X a b ha hb i hlt
  · exact isZero_HF_of_gt F hAmp X b hb i hgt

/-- **3-Column Betti Sum Upper Bound**:
`∑_{i ∈ [a, b+2]} dim H^i(F(X)) ≤ ∑_{q ∈ [a, b]} (h^0(H^q X) + h^1(H^q X) + h^2(H^q X))`. -/
theorem sum_finrank_HF_le (hAmp : HasAmplitude02 F)
    (X : DerivedCategory.Plus 𝒜) (a b : ℤ)
    (hSupp : ∀ q : ℤ, q ∉ Finset.Icc a b →
      IsZero ((DerivedCategory.Plus.homologyFunctor 𝒜 q).obj X))
    (hFin : ∀ q ∈ Finset.Icc a b, ∀ p ∈ ({0, 1, 2} : Finset ℤ),
      Module.Finite k ↥(derivedHomology F
        ((DerivedCategory.Plus.singleFunctor 𝒜 0).obj
          ((DerivedCategory.Plus.homologyFunctor 𝒜 q).obj X)) p)) :
    ∑ i ∈ Finset.Icc a (b + 2), Module.finrank k ↥(derivedHomology F X i) ≤
      ∑ q ∈ Finset.Icc a b,
        (singleBetti F ((DerivedCategory.Plus.homologyFunctor 𝒜 q).obj X) 0 +
          singleBetti F ((DerivedCategory.Plus.homologyFunctor 𝒜 q).obj X) 1 +
          singleBetti F ((DerivedCategory.Plus.homologyFunctor 𝒜 q).obj X) 2) := by
  by_cases hab : a ≤ b
  · have hGE : X.IsGE a := (DerivedCategory.Plus.isGE_iff X a).2 fun q hq =>
      hSupp q (by simp only [Finset.mem_Icc]; omega)
    have hLE : X.IsLE b := (DerivedCategory.Plus.isLE_iff X b).2 fun q hq =>
      hSupp q (by simp only [Finset.mem_Icc]; omega)
    have hlen : a + ((b - a).toNat : ℤ) = b := by
      rw [Int.toNat_of_nonneg (by omega)]; omega
    have h := (betti_sandwich_aux F hAmp a (b - a).toNat X hGE
      (by rwa [hlen]) (by rwa [hlen])).2.1
    rwa [hlen] at h
  · have hXzero : IsZero X := isZero_of_forall_isZero_homology X fun q =>
      hSupp q (by simp only [Finset.mem_Icc]; omega)
    have hzero : ∀ i : ℤ, Module.finrank k ↥(derivedHomology F X i) = 0 := fun i =>
      finrank_eq_zero_of_isZero_moduleCat
        ((DerivedCategory.homologyFunctor (ModuleCat.{v} k) i).map_isZero (F.map_isZero hXzero))
    simp [hzero]

/-- **Sharp 3-Column Betti Sum Lower Bound (with top `h^2` term retained)** when `a ≤ b`:
`(∑_{q ∈ [a, b]} (h^0 + h^1)) + h^2(H^b X) ≤ (∑_{i ∈ [a, b+2]} dim H^i(F(X))) + ∑_{q ∈ [a, b-1]} h^2(H^q X)`. -/
theorem sum_singleBetti_add_top_h2_le_sum_finrank_HF_add_h2 (hAmp : HasAmplitude02 F)
    (X : DerivedCategory.Plus 𝒜) (a b : ℤ) (hab : a ≤ b)
    (hSupp : ∀ q : ℤ, q ∉ Finset.Icc a b →
      IsZero ((DerivedCategory.Plus.homologyFunctor 𝒜 q).obj X))
    (hFin : ∀ q ∈ Finset.Icc a b, ∀ p ∈ ({0, 1, 2} : Finset ℤ),
      Module.Finite k ↥(derivedHomology F
        ((DerivedCategory.Plus.singleFunctor 𝒜 0).obj
          ((DerivedCategory.Plus.homologyFunctor 𝒜 q).obj X)) p)) :
    (∑ q ∈ Finset.Icc a b,
        (singleBetti F ((DerivedCategory.Plus.homologyFunctor 𝒜 q).obj X) 0 +
          singleBetti F ((DerivedCategory.Plus.homologyFunctor 𝒜 q).obj X) 1)) +
        singleBetti F ((DerivedCategory.Plus.homologyFunctor 𝒜 b).obj X) 2 ≤
      (∑ i ∈ Finset.Icc a (b + 2), Module.finrank k ↥(derivedHomology F X i)) +
        ∑ q ∈ Finset.Icc a (b - 1),
          singleBetti F ((DerivedCategory.Plus.homologyFunctor 𝒜 q).obj X) 2 := by
  have hGE : X.IsGE a := (DerivedCategory.Plus.isGE_iff X a).2 fun q hq =>
    hSupp q (by simp only [Finset.mem_Icc]; omega)
  have hLE : X.IsLE b := (DerivedCategory.Plus.isLE_iff X b).2 fun q hq =>
    hSupp q (by simp only [Finset.mem_Icc]; omega)
  have hlen : a + ((b - a).toNat : ℤ) = b := by
    rw [Int.toNat_of_nonneg (by omega)]; omega
  have h := (betti_sandwich_aux F hAmp a (b - a).toNat X hGE
    (by rwa [hlen]) (by rwa [hlen])).2.2
  rwa [hlen] at h

/-- **3-Column Betti Sum Lower Bound (`d₂`-cancellation inequality)**:
`∑_{q ∈ [a, b]} (h^0(H^q X) + h^1(H^q X)) ≤ (∑_{i ∈ [a, b+2]} dim H^i(F(X))) + ∑_{q ∈ [a, b]} h^2(H^q X)`. -/
theorem sum_singleBetti_le_sum_finrank_HF_add_h2 (hAmp : HasAmplitude02 F)
    (X : DerivedCategory.Plus 𝒜) (a b : ℤ)
    (hSupp : ∀ q : ℤ, q ∉ Finset.Icc a b →
      IsZero ((DerivedCategory.Plus.homologyFunctor 𝒜 q).obj X))
    (hFin : ∀ q ∈ Finset.Icc a b, ∀ p ∈ ({0, 1, 2} : Finset ℤ),
      Module.Finite k ↥(derivedHomology F
        ((DerivedCategory.Plus.singleFunctor 𝒜 0).obj
          ((DerivedCategory.Plus.homologyFunctor 𝒜 q).obj X)) p)) :
    ∑ q ∈ Finset.Icc a b,
        (singleBetti F ((DerivedCategory.Plus.homologyFunctor 𝒜 q).obj X) 0 +
          singleBetti F ((DerivedCategory.Plus.homologyFunctor 𝒜 q).obj X) 1) ≤
      (∑ i ∈ Finset.Icc a (b + 2), Module.finrank k ↥(derivedHomology F X i)) +
        ∑ q ∈ Finset.Icc a b,
          singleBetti F ((DerivedCategory.Plus.homologyFunctor 𝒜 q).obj X) 2 := by
  by_cases hab : a ≤ b
  · have hsharp :=
      sum_singleBetti_add_top_h2_le_sum_finrank_HF_add_h2 F hAmp X a b hab hSupp hFin
    have hsub : Finset.Icc a (b - 1) ⊆ Finset.Icc a b :=
      Finset.Icc_subset_Icc_right (by omega)
    have hle := Finset.sum_le_sum_of_subset hsub
      (f := fun q => singleBetti F ((DerivedCategory.Plus.homologyFunctor 𝒜 q).obj X) 2)
    omega
  · have hEmpty : Finset.Icc a b = ∅ := by
      ext q; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    simp [hEmpty]

/-- **Bundled 3-Column Betti Sum Sandwich Theorem** for any triangulated functor of amplitude
`[0, 2]`: finite-dimensionality, support vanishing outside `[a, b + 2]`, upper bound, and
lower bound. -/
theorem betti_sandwich_three_column (hAmp : HasAmplitude02 F)
    (X : DerivedCategory.Plus 𝒜) (a b : ℤ)
    (hSupp : ∀ q : ℤ, q ∉ Finset.Icc a b →
      IsZero ((DerivedCategory.Plus.homologyFunctor 𝒜 q).obj X))
    (hFin : ∀ q ∈ Finset.Icc a b, ∀ p ∈ ({0, 1, 2} : Finset ℤ),
      Module.Finite k ↥(derivedHomology F
        ((DerivedCategory.Plus.singleFunctor 𝒜 0).obj
          ((DerivedCategory.Plus.homologyFunctor 𝒜 q).obj X)) p)) :
    (∀ i : ℤ, Module.Finite k ↥(derivedHomology F X i)) ∧
    (∀ i : ℤ, i ∉ Finset.Icc a (b + 2) → IsZero (derivedHomology F X i)) ∧
    (∑ i ∈ Finset.Icc a (b + 2), Module.finrank k ↥(derivedHomology F X i) ≤
      ∑ q ∈ Finset.Icc a b,
        (singleBetti F ((DerivedCategory.Plus.homologyFunctor 𝒜 q).obj X) 0 +
          singleBetti F ((DerivedCategory.Plus.homologyFunctor 𝒜 q).obj X) 1 +
          singleBetti F ((DerivedCategory.Plus.homologyFunctor 𝒜 q).obj X) 2)) ∧
    (∑ q ∈ Finset.Icc a b,
        (singleBetti F ((DerivedCategory.Plus.homologyFunctor 𝒜 q).obj X) 0 +
          singleBetti F ((DerivedCategory.Plus.homologyFunctor 𝒜 q).obj X) 1) ≤
      (∑ i ∈ Finset.Icc a (b + 2), Module.finrank k ↥(derivedHomology F X i)) +
        ∑ q ∈ Finset.Icc a b,
          singleBetti F ((DerivedCategory.Plus.homologyFunctor 𝒜 q).obj X) 2) :=
  ⟨module_finite_HF_of_bounded F hAmp X a b hSupp hFin,
   isZero_HF_outside_Icc F hAmp X a b hSupp,
   sum_finrank_HF_le F hAmp X a b hSupp hFin,
   sum_singleBetti_le_sum_finrank_HF_add_h2 F hAmp X a b hSupp hFin⟩

end BettiSandwich

/-! ## §4. Instantiation for `compactlySupportedCohomology` on a 1D Curve -/

section CurveInstantiation

attribute [local instance] HasDerivedCategory.standard

universe u

/-- `RΓ_c(C, -)` preserves `IsGE a` for any separated finite-type morphism `g : C ⟶ Spec K`. -/
lemma isGE_compactlySupportedCohomology_obj (Λ : Type) [Ring Λ]
    (K : Type u) [Field K] {C : Scheme.{u}} (g : C ⟶ Spec (.of K))
    [LocallyOfFiniteType g] [QuasiCompact g] [IsSeparated g]
    (jc : CompactificationOf (Over.mk g))
    (X : DerivedCategory.Plus (EtaleModules.{u, 0} Λ C)) (a : ℤ) [X.IsGE a] :
    ((compactlySupportedCohomology.{u, 0} K g jc Λ).obj X).IsGE a := by
  have : ((derivedLowerShriek.{u, 0} g jc Λ).obj X).IsGE a :=
    isGE_derivedLowerShriek_obj Λ g jc X a
  exact Functor.isGE_rightDerivedFunctorPlus_obj
    (etaleModuleGlobalSections.{u, 0} Λ (Spec (.of K))) _ a

/-- **Amplitude `[0, 2]` of `RΓ_c(C, -)` on a 1D curve over a separably closed field**:
for a separated finite-type scheme `C` over a separably closed field `K` with
`topologicalKrullDim C ≤ 1` and any finite commutative coefficient ring `Λ`, the triangulated
functor `compactlySupportedCohomology K g jc Λ ⋙ DerivedCategory.Plus.ι` has cohomological
amplitude `[0, 2]`. -/
theorem hasAmplitude02_compactlySupportedCohomology_curve (Λ : Type) [CommRing Λ] [Finite Λ]
    (K : Type u) [Field K] [IsSepClosed K] {C : Scheme.{u}} (g : C ⟶ Spec (.of K))
    [LocallyOfFiniteType g] [QuasiCompact g] [IsSeparated g]
    (jc : CompactificationOf (Over.mk g))
    (hC : topologicalKrullDim C ≤ ((1 : ℕ) : WithBot ℕ∞)) :
    HasAmplitude02
      (compactlySupportedCohomology.{u, 0} K g jc Λ ⋙ DerivedCategory.Plus.ι) := by
  intro M p hp
  rcases hp with hlt | hgt
  · have : ((compactlySupportedCohomology.{u, 0} K g jc Λ).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj M)).IsGE 0 :=
      isGE_compactlySupportedCohomology_obj Λ K g jc _ 0
    exact DerivedCategory.Plus.isZero_homology_of_isGE _ 0 p hlt
  · have hshriek : IsZero ((DerivedCategory.Plus.homologyFunctor _ p).obj
        ((derivedLowerShriek.{u, 0} g jc Λ).obj
          ((DerivedCategory.Plus.singleFunctor _ 0).obj M))) :=
      isZero_homology_derivedLowerShriek_of_two_mul_lt Λ K g jc 1 hC M p (by omega)
    have : HasLimitsOfSize.{0, u} (ModuleCat.{u + 1} Λ) :=
      ModuleCat.hasLimitsOfSize.{0, u, u + 1}
    have : HasSheafify (Spec (.of K)).smallEtaleTopology (ModuleCat.{u + 1} Λ) :=
      hasSheafifyEtale.{u, 0} (Spec (.of K)) Λ
    have := isEquivalence_globalSections_of_isSepClosed K (ModuleCat.{u + 1} Λ)
    let Γ := etaleModuleGlobalSections.{u, 0} Λ (Spec (.of K))
    exact (Γ.map_isZero hshriek).of_iso
      ((Stacks.DerivedFunctor.exactRightDerivedPlusHomologyIso Γ p).app
        ((derivedLowerShriek.{u, 0} g jc Λ).obj
          ((DerivedCategory.Plus.singleFunctor _ 0).obj M)))

/-- **Two-degree vanishing for `RΓ_c(C, X)` on a 1D curve over a separably closed field**. -/
theorem compactlySupportedCohomology_curve_two_degree_vanishing
    (Λ : Type) [CommRing Λ] [Finite Λ]
    (K : Type u) [Field K] [IsSepClosed K] {C : Scheme.{u}} (g : C ⟶ Spec (.of K))
    [LocallyOfFiniteType g] [QuasiCompact g] [IsSeparated g]
    (jc : CompactificationOf (Over.mk g))
    (hC : topologicalKrullDim C ≤ ((1 : ℕ) : WithBot ℕ∞))
    (X : DerivedCategory.Plus (EtaleModules.{u, 0} Λ C)) (m : ℤ)
    (hLE : ∀ q : ℤ, m < q →
      IsZero ((DerivedCategory.Plus.homologyFunctor (EtaleModules.{u, 0} Λ C) q).obj X))
    (hTop : ∀ p : ℤ, 1 ≤ p →
      IsZero ((compactlySupportedCohomologyGroup.{u, 0} K g jc Λ p).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj
          ((DerivedCategory.Plus.homologyFunctor (EtaleModules.{u, 0} Λ C) m).obj X))))
    (hSub : IsZero ((compactlySupportedCohomologyGroup.{u, 0} K g jc Λ 2).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj
        ((DerivedCategory.Plus.homologyFunctor (EtaleModules.{u, 0} Λ C) (m - 1)).obj X)))) :
    ∀ i : ℤ, m + 1 ≤ i →
      IsZero ((compactlySupportedCohomologyGroup.{u, 0} K g jc Λ i).obj X) :=
  isZero_HF_of_two_degree_vanishing
    (compactlySupportedCohomology.{u, 0} K g jc Λ ⋙ DerivedCategory.Plus.ι)
    (hasAmplitude02_compactlySupportedCohomology_curve Λ K g jc hC)
    X m hLE hTop hSub

/-- **3-Column Betti Sum Sandwich for `RΓ_c(C, X)` on a 1D curve over a separably closed field**. -/
theorem compactlySupportedCohomology_curve_betti_sandwich
    (Λ : Type) [Field Λ] [Finite Λ]
    (K : Type u) [Field K] [IsSepClosed K] {C : Scheme.{u}} (g : C ⟶ Spec (.of K))
    [LocallyOfFiniteType g] [QuasiCompact g] [IsSeparated g]
    (jc : CompactificationOf (Over.mk g))
    (hC : topologicalKrullDim C ≤ ((1 : ℕ) : WithBot ℕ∞))
    (X : DerivedCategory.Plus (EtaleModules.{u, 0} Λ C)) (a b : ℤ)
    (hSupp : ∀ q : ℤ, q ∉ Finset.Icc a b →
      IsZero ((DerivedCategory.Plus.homologyFunctor (EtaleModules.{u, 0} Λ C) q).obj X))
    (hFin : ∀ q ∈ Finset.Icc a b, ∀ p ∈ ({0, 1, 2} : Finset ℤ),
      Module.Finite Λ ((compactlySupportedCohomologyGroup.{u, 0} K g jc Λ p).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj
          ((DerivedCategory.Plus.homologyFunctor (EtaleModules.{u, 0} Λ C) q).obj X)))) :
    (∀ i : ℤ, Module.Finite Λ ((compactlySupportedCohomologyGroup.{u, 0} K g jc Λ i).obj X)) ∧
    (∀ i : ℤ, i ∉ Finset.Icc a (b + 2) →
      IsZero ((compactlySupportedCohomologyGroup.{u, 0} K g jc Λ i).obj X)) ∧
    (∑ i ∈ Finset.Icc a (b + 2),
        Module.finrank Λ ((compactlySupportedCohomologyGroup.{u, 0} K g jc Λ i).obj X) ≤
      ∑ q ∈ Finset.Icc a b,
        (Module.finrank Λ ((compactlySupportedCohomologyGroup.{u, 0} K g jc Λ 0).obj
            ((DerivedCategory.Plus.singleFunctor _ 0).obj
              ((DerivedCategory.Plus.homologyFunctor (EtaleModules.{u, 0} Λ C) q).obj X))) +
          Module.finrank Λ ((compactlySupportedCohomologyGroup.{u, 0} K g jc Λ 1).obj
            ((DerivedCategory.Plus.singleFunctor _ 0).obj
              ((DerivedCategory.Plus.homologyFunctor (EtaleModules.{u, 0} Λ C) q).obj X))) +
          Module.finrank Λ ((compactlySupportedCohomologyGroup.{u, 0} K g jc Λ 2).obj
            ((DerivedCategory.Plus.singleFunctor _ 0).obj
              ((DerivedCategory.Plus.homologyFunctor (EtaleModules.{u, 0} Λ C) q).obj X))))) ∧
    (∑ q ∈ Finset.Icc a b,
        (Module.finrank Λ ((compactlySupportedCohomologyGroup.{u, 0} K g jc Λ 0).obj
            ((DerivedCategory.Plus.singleFunctor _ 0).obj
              ((DerivedCategory.Plus.homologyFunctor (EtaleModules.{u, 0} Λ C) q).obj X))) +
          Module.finrank Λ ((compactlySupportedCohomologyGroup.{u, 0} K g jc Λ 1).obj
            ((DerivedCategory.Plus.singleFunctor _ 0).obj
              ((DerivedCategory.Plus.homologyFunctor (EtaleModules.{u, 0} Λ C) q).obj X)))) ≤
      (∑ i ∈ Finset.Icc a (b + 2),
        Module.finrank Λ ((compactlySupportedCohomologyGroup.{u, 0} K g jc Λ i).obj X)) +
        ∑ q ∈ Finset.Icc a b,
          Module.finrank Λ ((compactlySupportedCohomologyGroup.{u, 0} K g jc Λ 2).obj
            ((DerivedCategory.Plus.singleFunctor _ 0).obj
              ((DerivedCategory.Plus.homologyFunctor (EtaleModules.{u, 0} Λ C) q).obj X)))) :=
  betti_sandwich_three_column
    (compactlySupportedCohomology.{u, 0} K g jc Λ ⋙ DerivedCategory.Plus.ι)
    (hasAmplitude02_compactlySupportedCohomology_curve Λ K g jc hC)
    X a b hSupp hFin

/-! ### Leray Composition over a 1D Curve (via `CompactSupportLeray`) -/

/-- **Leray Two-Degree Vanishing over a 1D curve (for `MDSVanishing` / Theorem B1)**:
for a morphism `f : U ⟶ C` over a 1D curve `g : C ⟶ Spec K` (`K` separably closed) and any
complex `K_U ∈ D⁺(U_étale, Λ)` over a finite commutative ring `Λ`, if `R^q f_! K_U = 0` for
`q > m`, `H_c^p(C, R^m f_! K_U) = 0` for `p ≥ 1`, and `H_c^2(C, R^{m-1} f_! K_U) = 0`, then
`H_c^i(U, K_U) = 0` for all `i ≥ m + 1`. -/
theorem compactlySupportedCohomology_leray_curve_two_degree_vanishing
    (Λ : Type) [CommRing Λ] [Finite Λ]
    (K : Type u) [Field K] [IsSepClosed K]
    {U C : Scheme.{u}} (f : U ⟶ C) (g : C ⟶ Spec (.of K))
    [CompactSpace U] [QuasiSeparatedSpace U] [CompactSpace C] [QuasiSeparatedSpace C]
    [IsSeparated f] [LocallyOfFiniteType f]
    [LocallyOfFiniteType g] [QuasiCompact g] [IsSeparated g]
    [LocallyOfFiniteType (f ≫ g)] [QuasiCompact (f ≫ g)] [IsSeparated (f ≫ g)]
    (jf : CompactificationOf (Over.mk f)) (jc : CompactificationOf (Over.mk g))
    (j : CompactificationOf (Over.mk (f ≫ g)))
    (hC : topologicalKrullDim C ≤ ((1 : ℕ) : WithBot ℕ∞))
    (K_U : DerivedCategory.Plus (EtaleModules.{u, 0} Λ U)) (m : ℤ)
    (hLE : ∀ q : ℤ, m < q →
      IsZero ((DerivedCategory.Plus.homologyFunctor (EtaleModules.{u, 0} Λ C) q).obj
        ((derivedLowerShriek.{u, 0} f jf Λ).obj K_U)))
    (hTop : ∀ p : ℤ, 1 ≤ p →
      IsZero ((compactlySupportedCohomologyGroup.{u, 0} K g jc Λ p).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj
          ((DerivedCategory.Plus.homologyFunctor (EtaleModules.{u, 0} Λ C) m).obj
            ((derivedLowerShriek.{u, 0} f jf Λ).obj K_U)))))
    (hSub : IsZero ((compactlySupportedCohomologyGroup.{u, 0} K g jc Λ 2).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj
        ((DerivedCategory.Plus.homologyFunctor (EtaleModules.{u, 0} Λ C) (m - 1)).obj
          ((derivedLowerShriek.{u, 0} f jf Λ).obj K_U))))) :
    ∀ i : ℤ, m + 1 ≤ i →
      IsZero ((compactlySupportedCohomologyGroup.{u, 0} K (f ≫ g) j Λ i).obj K_U) := by
  intro i hi
  have hbase := compactlySupportedCohomology_curve_two_degree_vanishing Λ K g jc hC
    ((derivedLowerShriek.{u, 0} f jf Λ).obj K_U) m hLE hTop hSub i hi
  let K_Ut : (isTorsionPlus.{u, 0} Λ U).FullSubcategory := ⟨K_U, isTorsionPlus_of_finite Λ U K_U⟩
  exact hbase.of_iso ((compactlySupportedCohomologyGroupLerayIso K f g jf jc j Λ i).app K_Ut)

/-- **Leray 3-Column Betti Sum Sandwich over a 1D curve (for `LerayGOSBetti` / Theorem C1)**:
for a morphism `f : U ⟶ C` over a 1D curve `g : C ⟶ Spec K` (`K` separably closed) and any
complex `K_U ∈ D⁺(U_étale, Λ)` over a finite field `Λ`, relates `∑_{i ∈ [a, b+2]} dim H_c^i(U, K_U)`
to `∑_{q ∈ [a, b]} h_c^p(C, R^q f_! K_U)` via both upper and lower 3-column bounds. -/
theorem compactlySupportedCohomology_leray_curve_betti_sandwich
    (Λ : Type) [Field Λ] [Finite Λ]
    (K : Type u) [Field K] [IsSepClosed K]
    {U C : Scheme.{u}} (f : U ⟶ C) (g : C ⟶ Spec (.of K))
    [CompactSpace U] [QuasiSeparatedSpace U] [CompactSpace C] [QuasiSeparatedSpace C]
    [IsSeparated f] [LocallyOfFiniteType f]
    [LocallyOfFiniteType g] [QuasiCompact g] [IsSeparated g]
    [LocallyOfFiniteType (f ≫ g)] [QuasiCompact (f ≫ g)] [IsSeparated (f ≫ g)]
    (jf : CompactificationOf (Over.mk f)) (jc : CompactificationOf (Over.mk g))
    (j : CompactificationOf (Over.mk (f ≫ g)))
    (hC : topologicalKrullDim C ≤ ((1 : ℕ) : WithBot ℕ∞))
    (K_U : DerivedCategory.Plus (EtaleModules.{u, 0} Λ U)) (a b : ℤ)
    (hSupp : ∀ q : ℤ, q ∉ Finset.Icc a b →
      IsZero ((DerivedCategory.Plus.homologyFunctor (EtaleModules.{u, 0} Λ C) q).obj
        ((derivedLowerShriek.{u, 0} f jf Λ).obj K_U)))
    (hFin : ∀ q ∈ Finset.Icc a b, ∀ p ∈ ({0, 1, 2} : Finset ℤ),
      Module.Finite Λ ((compactlySupportedCohomologyGroup.{u, 0} K g jc Λ p).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj
          ((DerivedCategory.Plus.homologyFunctor (EtaleModules.{u, 0} Λ C) q).obj
            ((derivedLowerShriek.{u, 0} f jf Λ).obj K_U))))) :
    (∀ i : ℤ,
      Module.Finite Λ ((compactlySupportedCohomologyGroup.{u, 0} K (f ≫ g) j Λ i).obj K_U)) ∧
    (∀ i : ℤ, i ∉ Finset.Icc a (b + 2) →
      IsZero ((compactlySupportedCohomologyGroup.{u, 0} K (f ≫ g) j Λ i).obj K_U)) ∧
    (∑ i ∈ Finset.Icc a (b + 2),
        Module.finrank Λ ((compactlySupportedCohomologyGroup.{u, 0} K (f ≫ g) j Λ i).obj K_U) ≤
      ∑ q ∈ Finset.Icc a b,
        (Module.finrank Λ ((compactlySupportedCohomologyGroup.{u, 0} K g jc Λ 0).obj
            ((DerivedCategory.Plus.singleFunctor _ 0).obj
              ((DerivedCategory.Plus.homologyFunctor (EtaleModules.{u, 0} Λ C) q).obj
                ((derivedLowerShriek.{u, 0} f jf Λ).obj K_U)))) +
          Module.finrank Λ ((compactlySupportedCohomologyGroup.{u, 0} K g jc Λ 1).obj
            ((DerivedCategory.Plus.singleFunctor _ 0).obj
              ((DerivedCategory.Plus.homologyFunctor (EtaleModules.{u, 0} Λ C) q).obj
                ((derivedLowerShriek.{u, 0} f jf Λ).obj K_U)))) +
          Module.finrank Λ ((compactlySupportedCohomologyGroup.{u, 0} K g jc Λ 2).obj
            ((DerivedCategory.Plus.singleFunctor _ 0).obj
              ((DerivedCategory.Plus.homologyFunctor (EtaleModules.{u, 0} Λ C) q).obj
                ((derivedLowerShriek.{u, 0} f jf Λ).obj K_U)))))) ∧
    (∑ q ∈ Finset.Icc a b,
        (Module.finrank Λ ((compactlySupportedCohomologyGroup.{u, 0} K g jc Λ 0).obj
            ((DerivedCategory.Plus.singleFunctor _ 0).obj
              ((DerivedCategory.Plus.homologyFunctor (EtaleModules.{u, 0} Λ C) q).obj
                ((derivedLowerShriek.{u, 0} f jf Λ).obj K_U)))) +
          Module.finrank Λ ((compactlySupportedCohomologyGroup.{u, 0} K g jc Λ 1).obj
            ((DerivedCategory.Plus.singleFunctor _ 0).obj
              ((DerivedCategory.Plus.homologyFunctor (EtaleModules.{u, 0} Λ C) q).obj
                ((derivedLowerShriek.{u, 0} f jf Λ).obj K_U))))) ≤
      (∑ i ∈ Finset.Icc a (b + 2),
        Module.finrank Λ ((compactlySupportedCohomologyGroup.{u, 0} K (f ≫ g) j Λ i).obj K_U)) +
        ∑ q ∈ Finset.Icc a b,
          Module.finrank Λ ((compactlySupportedCohomologyGroup.{u, 0} K g jc Λ 2).obj
            ((DerivedCategory.Plus.singleFunctor _ 0).obj
              ((DerivedCategory.Plus.homologyFunctor (EtaleModules.{u, 0} Λ C) q).obj
                ((derivedLowerShriek.{u, 0} f jf Λ).obj K_U))))) := by
  let X := (derivedLowerShriek.{u, 0} f jf Λ).obj K_U
  obtain ⟨hFinX, hZeroX, hUpX, hLowX⟩ :=
    compactlySupportedCohomology_curve_betti_sandwich Λ K g jc hC X a b hSupp hFin
  let K_Ut : (isTorsionPlus.{u, 0} Λ U).FullSubcategory := ⟨K_U, isTorsionPlus_of_finite Λ U K_U⟩
  have eL : ∀ i : ℤ,
      (compactlySupportedCohomologyGroup.{u, 0} K (f ≫ g) j Λ i).obj K_U ≅
        (compactlySupportedCohomologyGroup.{u, 0} K g jc Λ i).obj X := fun i =>
    (compactlySupportedCohomologyGroupLerayIso K f g jf jc j Λ i).app K_Ut
  have hsum_eq :
      ∑ i ∈ Finset.Icc a (b + 2),
          Module.finrank Λ ((compactlySupportedCohomologyGroup.{u, 0} K (f ≫ g) j Λ i).obj K_U) =
        ∑ i ∈ Finset.Icc a (b + 2),
          Module.finrank Λ ((compactlySupportedCohomologyGroup.{u, 0} K g jc Λ i).obj X) :=
    Finset.sum_congr rfl fun i _ => finrank_eq_of_iso_moduleCat (eL i)
  refine ⟨fun i => ?_, fun i hi => (hZeroX i hi).of_iso (eL i), ?_, ?_⟩
  · have := hFinX i
    exact module_finite_of_iso_moduleCat (eL i).symm
  · rw [hsum_eq]; exact hUpX
  · rw [hsum_eq]; exact hLowX

/-! ### `ZMod 3` Specializations -/

/-- `ZMod 3` specialization of `compactlySupportedCohomology_curve_two_degree_vanishing`. -/
theorem compactlySupportedCohomology_curve_two_degree_vanishing_mod3
    (K : Type u) [Field K] [IsSepClosed K] {C : Scheme.{u}} (g : C ⟶ Spec (.of K))
    [LocallyOfFiniteType g] [QuasiCompact g] [IsSeparated g]
    (jc : CompactificationOf (Over.mk g))
    (hC : topologicalKrullDim C ≤ ((1 : ℕ) : WithBot ℕ∞))
    (X : DerivedCategory.Plus (EtaleModules.{u, 0} (ZMod 3) C)) (m : ℤ)
    (hLE : ∀ q : ℤ, m < q →
      IsZero ((DerivedCategory.Plus.homologyFunctor (EtaleModules.{u, 0} (ZMod 3) C) q).obj X))
    (hTop : ∀ p : ℤ, 1 ≤ p →
      IsZero ((compactlySupportedCohomologyGroup.{u, 0} K g jc (ZMod 3) p).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj
          ((DerivedCategory.Plus.homologyFunctor (EtaleModules.{u, 0} (ZMod 3) C) m).obj X))))
    (hSub : IsZero ((compactlySupportedCohomologyGroup.{u, 0} K g jc (ZMod 3) 2).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj
        ((DerivedCategory.Plus.homologyFunctor (EtaleModules.{u, 0} (ZMod 3) C) (m - 1)).obj X)))) :
    ∀ i : ℤ, m + 1 ≤ i →
      IsZero ((compactlySupportedCohomologyGroup.{u, 0} K g jc (ZMod 3) i).obj X) :=
  compactlySupportedCohomology_curve_two_degree_vanishing (ZMod 3) K g jc hC X m hLE hTop hSub

/-- `ZMod 3` specialization of `compactlySupportedCohomology_curve_betti_sandwich`. -/
theorem compactlySupportedCohomology_curve_betti_sandwich_mod3
    (K : Type u) [Field K] [IsSepClosed K] {C : Scheme.{u}} (g : C ⟶ Spec (.of K))
    [LocallyOfFiniteType g] [QuasiCompact g] [IsSeparated g]
    (jc : CompactificationOf (Over.mk g))
    (hC : topologicalKrullDim C ≤ ((1 : ℕ) : WithBot ℕ∞))
    (X : DerivedCategory.Plus (EtaleModules.{u, 0} (ZMod 3) C)) (a b : ℤ)
    (hSupp : ∀ q : ℤ, q ∉ Finset.Icc a b →
      IsZero ((DerivedCategory.Plus.homologyFunctor (EtaleModules.{u, 0} (ZMod 3) C) q).obj X))
    (hFin : ∀ q ∈ Finset.Icc a b, ∀ p ∈ ({0, 1, 2} : Finset ℤ),
      Module.Finite (ZMod 3) ((compactlySupportedCohomologyGroup.{u, 0} K g jc (ZMod 3) p).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj
          ((DerivedCategory.Plus.homologyFunctor (EtaleModules.{u, 0} (ZMod 3) C) q).obj X)))) :
    (∀ i : ℤ,
      Module.Finite (ZMod 3)
        ((compactlySupportedCohomologyGroup.{u, 0} K g jc (ZMod 3) i).obj X)) ∧
    (∀ i : ℤ, i ∉ Finset.Icc a (b + 2) →
      IsZero ((compactlySupportedCohomologyGroup.{u, 0} K g jc (ZMod 3) i).obj X)) ∧
    (∑ i ∈ Finset.Icc a (b + 2),
        Module.finrank (ZMod 3)
          ((compactlySupportedCohomologyGroup.{u, 0} K g jc (ZMod 3) i).obj X) ≤
      ∑ q ∈ Finset.Icc a b,
        (Module.finrank (ZMod 3) ((compactlySupportedCohomologyGroup.{u, 0} K g jc (ZMod 3) 0).obj
            ((DerivedCategory.Plus.singleFunctor _ 0).obj
              ((DerivedCategory.Plus.homologyFunctor (EtaleModules.{u, 0} (ZMod 3) C) q).obj X))) +
          Module.finrank (ZMod 3) ((compactlySupportedCohomologyGroup.{u, 0} K g jc (ZMod 3) 1).obj
            ((DerivedCategory.Plus.singleFunctor _ 0).obj
              ((DerivedCategory.Plus.homologyFunctor (EtaleModules.{u, 0} (ZMod 3) C) q).obj X))) +
          Module.finrank (ZMod 3) ((compactlySupportedCohomologyGroup.{u, 0} K g jc (ZMod 3) 2).obj
            ((DerivedCategory.Plus.singleFunctor _ 0).obj
              ((DerivedCategory.Plus.homologyFunctor (EtaleModules.{u, 0} (ZMod 3) C) q).obj X))))) ∧
    (∑ q ∈ Finset.Icc a b,
        (Module.finrank (ZMod 3) ((compactlySupportedCohomologyGroup.{u, 0} K g jc (ZMod 3) 0).obj
            ((DerivedCategory.Plus.singleFunctor _ 0).obj
              ((DerivedCategory.Plus.homologyFunctor (EtaleModules.{u, 0} (ZMod 3) C) q).obj X))) +
          Module.finrank (ZMod 3) ((compactlySupportedCohomologyGroup.{u, 0} K g jc (ZMod 3) 1).obj
            ((DerivedCategory.Plus.singleFunctor _ 0).obj
              ((DerivedCategory.Plus.homologyFunctor (EtaleModules.{u, 0} (ZMod 3) C) q).obj X)))) ≤
      (∑ i ∈ Finset.Icc a (b + 2),
        Module.finrank (ZMod 3)
          ((compactlySupportedCohomologyGroup.{u, 0} K g jc (ZMod 3) i).obj X)) +
        ∑ q ∈ Finset.Icc a b,
          Module.finrank (ZMod 3) ((compactlySupportedCohomologyGroup.{u, 0} K g jc (ZMod 3) 2).obj
            ((DerivedCategory.Plus.singleFunctor _ 0).obj
              ((DerivedCategory.Plus.homologyFunctor (EtaleModules.{u, 0} (ZMod 3) C) q).obj X)))) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact compactlySupportedCohomology_curve_betti_sandwich (ZMod 3) K g jc hC X a b hSupp hFin

/-- `ZMod 3` specialization of `compactlySupportedCohomology_leray_curve_two_degree_vanishing`. -/
theorem compactlySupportedCohomology_leray_curve_two_degree_vanishing_mod3
    (K : Type u) [Field K] [IsSepClosed K]
    {U C : Scheme.{u}} (f : U ⟶ C) (g : C ⟶ Spec (.of K))
    [CompactSpace U] [QuasiSeparatedSpace U] [CompactSpace C] [QuasiSeparatedSpace C]
    [IsSeparated f] [LocallyOfFiniteType f]
    [LocallyOfFiniteType g] [QuasiCompact g] [IsSeparated g]
    [LocallyOfFiniteType (f ≫ g)] [QuasiCompact (f ≫ g)] [IsSeparated (f ≫ g)]
    (jf : CompactificationOf (Over.mk f)) (jc : CompactificationOf (Over.mk g))
    (j : CompactificationOf (Over.mk (f ≫ g)))
    (hC : topologicalKrullDim C ≤ ((1 : ℕ) : WithBot ℕ∞))
    (K_U : DerivedCategory.Plus (EtaleModules.{u, 0} (ZMod 3) U)) (m : ℤ)
    (hLE : ∀ q : ℤ, m < q →
      IsZero ((DerivedCategory.Plus.homologyFunctor (EtaleModules.{u, 0} (ZMod 3) C) q).obj
        ((derivedLowerShriek.{u, 0} f jf (ZMod 3)).obj K_U)))
    (hTop : ∀ p : ℤ, 1 ≤ p →
      IsZero ((compactlySupportedCohomologyGroup.{u, 0} K g jc (ZMod 3) p).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj
          ((DerivedCategory.Plus.homologyFunctor (EtaleModules.{u, 0} (ZMod 3) C) m).obj
            ((derivedLowerShriek.{u, 0} f jf (ZMod 3)).obj K_U)))))
    (hSub : IsZero ((compactlySupportedCohomologyGroup.{u, 0} K g jc (ZMod 3) 2).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj
        ((DerivedCategory.Plus.homologyFunctor (EtaleModules.{u, 0} (ZMod 3) C) (m - 1)).obj
          ((derivedLowerShriek.{u, 0} f jf (ZMod 3)).obj K_U))))) :
    ∀ i : ℤ, m + 1 ≤ i →
      IsZero ((compactlySupportedCohomologyGroup.{u, 0} K (f ≫ g) j (ZMod 3) i).obj K_U) :=
  compactlySupportedCohomology_leray_curve_two_degree_vanishing
    (ZMod 3) K f g jf jc j hC K_U m hLE hTop hSub

/-- `ZMod 3` specialization of `compactlySupportedCohomology_leray_curve_betti_sandwich`. -/
theorem compactlySupportedCohomology_leray_curve_betti_sandwich_mod3
    (K : Type u) [Field K] [IsSepClosed K]
    {U C : Scheme.{u}} (f : U ⟶ C) (g : C ⟶ Spec (.of K))
    [CompactSpace U] [QuasiSeparatedSpace U] [CompactSpace C] [QuasiSeparatedSpace C]
    [IsSeparated f] [LocallyOfFiniteType f]
    [LocallyOfFiniteType g] [QuasiCompact g] [IsSeparated g]
    [LocallyOfFiniteType (f ≫ g)] [QuasiCompact (f ≫ g)] [IsSeparated (f ≫ g)]
    (jf : CompactificationOf (Over.mk f)) (jc : CompactificationOf (Over.mk g))
    (j : CompactificationOf (Over.mk (f ≫ g)))
    (hC : topologicalKrullDim C ≤ ((1 : ℕ) : WithBot ℕ∞))
    (K_U : DerivedCategory.Plus (EtaleModules.{u, 0} (ZMod 3) U)) (a b : ℤ)
    (hSupp : ∀ q : ℤ, q ∉ Finset.Icc a b →
      IsZero ((DerivedCategory.Plus.homologyFunctor (EtaleModules.{u, 0} (ZMod 3) C) q).obj
        ((derivedLowerShriek.{u, 0} f jf (ZMod 3)).obj K_U)))
    (hFin : ∀ q ∈ Finset.Icc a b, ∀ p ∈ ({0, 1, 2} : Finset ℤ),
      Module.Finite (ZMod 3) ((compactlySupportedCohomologyGroup.{u, 0} K g jc (ZMod 3) p).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj
          ((DerivedCategory.Plus.homologyFunctor (EtaleModules.{u, 0} (ZMod 3) C) q).obj
            ((derivedLowerShriek.{u, 0} f jf (ZMod 3)).obj K_U))))) :
    (∀ i : ℤ,
      Module.Finite (ZMod 3)
        ((compactlySupportedCohomologyGroup.{u, 0} K (f ≫ g) j (ZMod 3) i).obj K_U)) ∧
    (∀ i : ℤ, i ∉ Finset.Icc a (b + 2) →
      IsZero ((compactlySupportedCohomologyGroup.{u, 0} K (f ≫ g) j (ZMod 3) i).obj K_U)) ∧
    (∑ i ∈ Finset.Icc a (b + 2),
        Module.finrank (ZMod 3)
          ((compactlySupportedCohomologyGroup.{u, 0} K (f ≫ g) j (ZMod 3) i).obj K_U) ≤
      ∑ q ∈ Finset.Icc a b,
        (Module.finrank (ZMod 3) ((compactlySupportedCohomologyGroup.{u, 0} K g jc (ZMod 3) 0).obj
            ((DerivedCategory.Plus.singleFunctor _ 0).obj
              ((DerivedCategory.Plus.homologyFunctor (EtaleModules.{u, 0} (ZMod 3) C) q).obj
                ((derivedLowerShriek.{u, 0} f jf (ZMod 3)).obj K_U)))) +
          Module.finrank (ZMod 3) ((compactlySupportedCohomologyGroup.{u, 0} K g jc (ZMod 3) 1).obj
            ((DerivedCategory.Plus.singleFunctor _ 0).obj
              ((DerivedCategory.Plus.homologyFunctor (EtaleModules.{u, 0} (ZMod 3) C) q).obj
                ((derivedLowerShriek.{u, 0} f jf (ZMod 3)).obj K_U)))) +
          Module.finrank (ZMod 3) ((compactlySupportedCohomologyGroup.{u, 0} K g jc (ZMod 3) 2).obj
            ((DerivedCategory.Plus.singleFunctor _ 0).obj
              ((DerivedCategory.Plus.homologyFunctor (EtaleModules.{u, 0} (ZMod 3) C) q).obj
                ((derivedLowerShriek.{u, 0} f jf (ZMod 3)).obj K_U)))))) ∧
    (∑ q ∈ Finset.Icc a b,
        (Module.finrank (ZMod 3) ((compactlySupportedCohomologyGroup.{u, 0} K g jc (ZMod 3) 0).obj
            ((DerivedCategory.Plus.singleFunctor _ 0).obj
              ((DerivedCategory.Plus.homologyFunctor (EtaleModules.{u, 0} (ZMod 3) C) q).obj
                ((derivedLowerShriek.{u, 0} f jf (ZMod 3)).obj K_U)))) +
          Module.finrank (ZMod 3) ((compactlySupportedCohomologyGroup.{u, 0} K g jc (ZMod 3) 1).obj
            ((DerivedCategory.Plus.singleFunctor _ 0).obj
              ((DerivedCategory.Plus.homologyFunctor (EtaleModules.{u, 0} (ZMod 3) C) q).obj
                ((derivedLowerShriek.{u, 0} f jf (ZMod 3)).obj K_U))))) ≤
      (∑ i ∈ Finset.Icc a (b + 2),
        Module.finrank (ZMod 3)
          ((compactlySupportedCohomologyGroup.{u, 0} K (f ≫ g) j (ZMod 3) i).obj K_U)) +
        ∑ q ∈ Finset.Icc a b,
          Module.finrank (ZMod 3) ((compactlySupportedCohomologyGroup.{u, 0} K g jc (ZMod 3) 2).obj
            ((DerivedCategory.Plus.singleFunctor _ 0).obj
              ((DerivedCategory.Plus.homologyFunctor (EtaleModules.{u, 0} (ZMod 3) C) q).obj
                ((derivedLowerShriek.{u, 0} f jf (ZMod 3)).obj K_U))))) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact compactlySupportedCohomology_leray_curve_betti_sandwich
    (ZMod 3) K f g jf jc j hC K_U a b hSupp hFin

end CurveInstantiation

end ChowlaAndTwinPrimeOverFqT
