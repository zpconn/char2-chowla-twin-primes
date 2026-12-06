import Statements
import New.Algebra.BerlekampSwan
import Lib.Etale.SumBound
import Lib.Etale.DeligneQuadratic
import Lib.Etale.PadicComplexEmbedding
import Lib.Etale.AffineInstances
import Lib.Etale.AffinePoints
import Lib.Etale.AffineCompactification
import Lib.Etale.ModEllTransport
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ArtinSchreierSheaf.Cover
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ArtinSchreierSheaf.Algebra
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ArtinSchreierSheaf.Frobenius
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ArtinSchreierSheaf.Sheaf
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ArtinSchreierSheaf.BaseChange
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationDualCoefficients
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CanonicalCompactSupportComparison
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.IntegralModuleBaseChange
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.SelfMapCohomologyExt
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LisseTrivialConstant
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LissePermutationDirectImage
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.ProperFrobeniusLeray
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.ProperBaseChange
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactificationIndependence.Independence
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.DirectImageExcision
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.ModuleOpenClosedTriangle
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.EtaleModuleTorsionReduction
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.ConstantCohomology
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ModuleTensor.ProjectionFormulaBaseChange
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleComplexes.EtaleModulesCtfPullback
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.TorsorPermutationVanishing
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.LisseEtaleSheafScalarSplitting
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.TransitiveFiberConnected
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleEquivalence
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.RepresentationLevelPowExact

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-!
# Characteristic-2 Artin–Schreier Étale Cohomology Bridge

Builds the complete bridge from characteristic-2 additive character sums
`∑_{v : G(v) ≠ 0} ψ₂(g(v))` to mod-3 compactly supported étale cohomology `Hⁱ_c(U_{G_k̄}, ℒ_g)`:

1. **Artin–Schreier cover and mod-`N` sheaf (`asCoverHom`, `asSheafModN`, `asHcMod3`)**:
   the degree-2 finite étale Artin–Schreier cover `T² - T = g`, the sheaf
   `ℒ_g = coker(ℤ/N → π_* π⁻¹ ℤ/N)`, base-change compatibility
   (`nonempty_inverseImage_asSheafModN_iso`), and mod-3 compactly supported cohomology `asHcMod3`.
2. **The `ℚ_[3]`-representation (`psiZMod2`, `asCharQ3`, `hasDeligneConclusions_asCharQ3`)**
   and **Frobenius evaluation at rational points** (`asCharQ3_geometricFrobeniusFamily_apply`).
3. **Level-0 identification and mod-3 dimension transport (`finrank_asCohomology_le_finrank_asHcMod3`)**:
   identifies level 0 of `LAdicSheaf.representationSheaf` with `asSheafModN 3 g` (handling both
   the connected and split cover cases) and transports dimension bounds via `ModEllTransport`.
4. **Master Char-2 Artin–Schreier Trace Bound (`abs_sum_psi2_le_sum_finrank_asHcMod3`,
   `abs_sum_psi2_le_of_betti_bound`)**.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
open scoped TensorProduct

namespace ChowlaAndTwinPrimeOverFqT

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize

private lemma zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · exact Or.inl rfl
  · exact Or.inr rfl

/-! ## §1. Characteristic-2 Degree-2 Artin–Schreier Cover and `ZMod N`-Sheaf -/

section ArtinSchreierSheafModN

/-- Any `K`-algebra over a field `K` of characteristic `2` is canonically a `ZMod 2`-algebra. -/
@[instance_reducible]
def algebraZMod2OfChar2 (K : Type*) [Field K] [CharP K 2] (A : Type*) [CommRing A] [Algebra K A] :
    Algebra (ZMod 2) A :=
  letI : Algebra (ZMod 2) K := ZMod.algebra K 2
  Algebra.compHom A (algebraMap (ZMod 2) K)

/-- Any ring homomorphism between `ZMod 2`-algebras is automatically a `ZMod 2`-algebra
homomorphism. -/
def ringHomToAlgHomZMod2 {A A' : Type*} [CommRing A] [Algebra (ZMod 2) A]
    [CommRing A'] [Algebra (ZMod 2) A'] (φ : A →+* A') : A →ₐ[ZMod 2] A' where
  __ := φ
  commutes' c := by
    rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp

/-- The constant sheaf `ZMod N` on the small étale site of a scheme in universe `0`. -/
def constSheafModN (N : ℕ) (X : Scheme.{0}) : EtaleModules.{0, 0} (ZMod N) X :=
  etaleModuleConstantSheaf (ZMod N) (ModuleCat.of (ZMod N) (ULift.{1} (ZMod N))) X

/-- The degree-2 Artin–Schreier cover `Spec (A[T]/(T^2 - T - g)) ⟶ Spec A`. -/
abbrev asCoverHom {A : Type} [CommRing A] [Algebra (ZMod 2) A] (g : A) :
    Spec (.of (Stacks.ArtinSchreier.Ring (ZMod 2) g)) ⟶ Spec (.of A) :=
  Stacks.ArtinSchreier.coverHom (ZMod 2) A g

/-- The mod-`N` Artin–Schreier sheaf attached to `g : A`: the cokernel of the adjunction unit
`constSheafModN N (Spec A) ⟶ π_* π⁻¹ (constSheafModN N (Spec A))` along the degree-2 cover `π`. -/
def asSheafModN (N : ℕ) {A : Type} [CommRing A] [Algebra (ZMod 2) A] (g : A) :
    EtaleModules.{0, 0} (ZMod N) (Spec (.of A)) :=
  Limits.cokernel ((etaleModuleInverseImageAdj.{0, 0} (ZMod N) (asCoverHom g)).unit.app
    (constSheafModN N (Spec (.of A))))

private def asRingTensorMor {A A' : Type} [CommRing A] [Algebra (ZMod 2) A]
    [CommRing A'] [Algebra (ZMod 2) A'] (φ : A →+* A') (g : A) :
    letI : Algebra A A' := φ.toAlgebra
    CommRingCat.of (A' ⊗[A] Stacks.ArtinSchreier.Ring (ZMod 2) g) ⟶
      CommRingCat.of (Stacks.ArtinSchreier.Ring (ZMod 2) (φ g)) :=
  letI : Algebra A A' := φ.toAlgebra
  let φa : A →ₐ[ZMod 2] A' := ringHomToAlgHomZMod2 φ
  let rmap : Stacks.ArtinSchreier.Ring (ZMod 2) g →+*
      Stacks.ArtinSchreier.Ring (ZMod 2) (φ g) :=
    Stacks.ArtinSchreier.ringMap (ZMod 2) g φa
  (CommRingCat.isPushout_tensorProduct A A' (Stacks.ArtinSchreier.Ring (ZMod 2) g)).desc
    (CommRingCat.ofHom (algebraMap A' (Stacks.ArtinSchreier.Ring (ZMod 2) (φ g))))
    (CommRingCat.ofHom rmap)
    (CommRingCat.hom_ext (RingHom.ext fun a =>
      (Stacks.ArtinSchreier.ringMap_algebraMap (ZMod 2) g φa a).symm))

private lemma asRingTensorMor_tmul_one {A A' : Type} [CommRing A] [Algebra (ZMod 2) A]
    [CommRing A'] [Algebra (ZMod 2) A'] (φ : A →+* A') (g : A) (a' : A') :
    letI : Algebra A A' := φ.toAlgebra
    (asRingTensorMor φ g).hom (a' ⊗ₜ[A] 1) =
      algebraMap A' (Stacks.ArtinSchreier.Ring (ZMod 2) (φ g)) a' := by
  let : Algebra A A' := φ.toAlgebra
  have hmor : CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom
      (R := A) (A := A') (B := Stacks.ArtinSchreier.Ring (ZMod 2) g)) ≫
      asRingTensorMor φ g =
      CommRingCat.ofHom (algebraMap A' (Stacks.ArtinSchreier.Ring (ZMod 2) (φ g))) :=
    (CommRingCat.isPushout_tensorProduct A A' (Stacks.ArtinSchreier.Ring (ZMod 2) g)).inl_desc
      _ _ _
  exact congrArg (fun f => f.hom a') hmor

private lemma asRingTensorMor_one_tmul {A A' : Type} [CommRing A] [Algebra (ZMod 2) A]
    [CommRing A'] [Algebra (ZMod 2) A'] (φ : A →+* A') (g : A)
    (x : Stacks.ArtinSchreier.Ring (ZMod 2) g) :
    letI : Algebra A A' := φ.toAlgebra
    (asRingTensorMor φ g).hom ((1 : A') ⊗ₜ[A] x) =
      Stacks.ArtinSchreier.ringMap (ZMod 2) g (ringHomToAlgHomZMod2 φ) x := by
  let : Algebra A A' := φ.toAlgebra
  let φa : A →ₐ[ZMod 2] A' := ringHomToAlgHomZMod2 φ
  let rmap : Stacks.ArtinSchreier.Ring (ZMod 2) g →+*
      Stacks.ArtinSchreier.Ring (ZMod 2) (φ g) :=
    Stacks.ArtinSchreier.ringMap (ZMod 2) g φa
  have hmor : CommRingCat.ofHom (Algebra.TensorProduct.includeRight
      (R := A) (A := A') (B := Stacks.ArtinSchreier.Ring (ZMod 2) g)).toRingHom ≫
      asRingTensorMor φ g = CommRingCat.ofHom rmap :=
    (CommRingCat.isPushout_tensorProduct A A' (Stacks.ArtinSchreier.Ring (ZMod 2) g)).inr_desc
      _ _ _
  exact congrArg (fun f => f.hom x) hmor

/-- Base change of the Artin–Schreier algebra along a ring map `φ : A →+* A'`:
`A' ⊗_A (A[T]/(T^2 - T - g)) ≃+* A'[T]/(T^2 - T - φ g)`. -/
def asRingTensorEquiv {A A' : Type} [CommRing A] [Algebra (ZMod 2) A]
    [CommRing A'] [Algebra (ZMod 2) A'] (φ : A →+* A') (g : A) :
    letI : Algebra A A' := φ.toAlgebra
    (A' ⊗[A] Stacks.ArtinSchreier.Ring (ZMod 2) g) ≃+*
      Stacks.ArtinSchreier.Ring (ZMod 2) (φ g) := by
  letI : Algebra A A' := φ.toAlgebra
  let φa : A →ₐ[ZMod 2] A' := ringHomToAlgHomZMod2 φ
  let rmap : Stacks.ArtinSchreier.Ring (ZMod 2) g →+*
      Stacks.ArtinSchreier.Ring (ZMod 2) (φ g) :=
    Stacks.ArtinSchreier.ringMap (ZMod 2) g φa
  let hP := CommRingCat.isPushout_tensorProduct A A' (Stacks.ArtinSchreier.Ring (ZMod 2) g)
  let toMor := asRingTensorMor φ g
  let incL : A' →+* A' ⊗[A] Stacks.ArtinSchreier.Ring (ZMod 2) g :=
    Algebra.TensorProduct.includeLeftRingHom
  let t : A' ⊗[A] Stacks.ArtinSchreier.Ring (ZMod 2) g :=
    (1 : A') ⊗ₜ[A] AdjoinRoot.root (Stacks.ArtinSchreier.poly (ZMod 2) g)
  have ht : Polynomial.eval₂ incL t (Stacks.ArtinSchreier.poly (ZMod 2) (φ g)) = 0 := by
    change Polynomial.eval₂ incL t
      (Polynomial.X ^ Fintype.card (ZMod 2) - (Polynomial.X + Polynomial.C (φ g))) = 0
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_add,
      Polynomial.eval₂_X, Polynomial.eval₂_C]
    have hpow : t ^ Fintype.card (ZMod 2) =
        (1 : A') ⊗ₜ[A] ((AdjoinRoot.root (Stacks.ArtinSchreier.poly (ZMod 2) g)) ^
          Fintype.card (ZMod 2)) := by
      simp [t, Algebra.TensorProduct.tmul_pow]
    rw [hpow, Stacks.ArtinSchreier.root_pow_card, TensorProduct.tmul_add]
    have hg : incL (φ g) =
        (1 : A') ⊗ₜ[A] algebraMap A (Stacks.ArtinSchreier.Ring (ZMod 2) g) g := by
      change (φ g) ⊗ₜ[A] (1 : Stacks.ArtinSchreier.Ring (ZMod 2) g) = _
      have hsmul : φ g = g • (1 : A') := by
        change φ g = φ g * 1
        rw [mul_one]
      rw [hsmul, TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    rw [hg]
    change t + _ - (t + _) = 0
    ring
  let invHom : Stacks.ArtinSchreier.Ring (ZMod 2) (φ g) →+*
      A' ⊗[A] Stacks.ArtinSchreier.Ring (ZMod 2) g :=
    AdjoinRoot.lift incL t ht
  have hleft : toMor ≫ CommRingCat.ofHom invHom = 𝟙 _ := by
    apply hP.hom_ext
    · apply CommRingCat.hom_ext; ext a'
      change invHom (toMor.hom (a' ⊗ₜ[A] 1)) = a' ⊗ₜ[A] 1
      rw [asRingTensorMor_tmul_one]
      exact AdjoinRoot.lift_of ht
    · apply CommRingCat.hom_ext
      refine AdjoinRoot.ringHom_ext ?_ ?_
      · ext a
        change invHom (toMor.hom ((1 : A') ⊗ₜ[A] algebraMap A _ a)) = (1 : A') ⊗ₜ[A] algebraMap A _ a
        rw [asRingTensorMor_one_tmul]
        have h1 : rmap (algebraMap A _ a) = algebraMap A' _ (φ a) :=
          Stacks.ArtinSchreier.ringMap_algebraMap (ZMod 2) g φa a
        change invHom (rmap (algebraMap A _ a)) = _
        rw [h1]
        change invHom (AdjoinRoot.of _ (φ a)) = _
        rw [AdjoinRoot.lift_of]
        change (φ a) ⊗ₜ[A] (1 : Stacks.ArtinSchreier.Ring (ZMod 2) g) = _
        have hsmul : φ a = a • (1 : A') := by
          change φ a = φ a * 1
          rw [mul_one]
        rw [hsmul, TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
      · change invHom (toMor.hom t) = t
        rw [asRingTensorMor_one_tmul]
        have hroot : rmap (AdjoinRoot.root _) = AdjoinRoot.root _ :=
          Stacks.ArtinSchreier.ringMap_root (ZMod 2) g φa
        change invHom (rmap (AdjoinRoot.root _)) = t
        rw [hroot]
        exact AdjoinRoot.lift_root ht
  have hright : toMor.hom.comp invHom = RingHom.id _ := by
    refine AdjoinRoot.ringHom_ext ?_ ?_
    · ext a'
      change toMor.hom (invHom (AdjoinRoot.of _ a')) = _
      rw [AdjoinRoot.lift_of]
      exact asRingTensorMor_tmul_one φ g a'
    · change toMor.hom (invHom (AdjoinRoot.root _)) = AdjoinRoot.root _
      rw [AdjoinRoot.lift_root]
      exact (asRingTensorMor_one_tmul φ g _).trans (Stacks.ArtinSchreier.ringMap_root (ZMod 2) g φa)
  exact
    { toFun := toMor.hom
      invFun := invHom
      left_inv := fun z => congrArg (fun f => f.hom z) hleft
      right_inv := RingHom.congr_fun hright
      map_mul' := toMor.hom.map_mul'
      map_add' := toMor.hom.map_add' }

lemma asRingTensorEquiv_tmul_one {A A' : Type} [CommRing A] [Algebra (ZMod 2) A]
    [CommRing A'] [Algebra (ZMod 2) A'] (φ : A →+* A') (g : A) (a' : A') :
    letI : Algebra A A' := φ.toAlgebra
    asRingTensorEquiv φ g (a' ⊗ₜ[A] 1) = algebraMap A' (Stacks.ArtinSchreier.Ring (ZMod 2) (φ g)) a' :=
  asRingTensorMor_tmul_one φ g a'

lemma asRingTensorEquiv_one_tmul {A A' : Type} [CommRing A] [Algebra (ZMod 2) A]
    [CommRing A'] [Algebra (ZMod 2) A'] (φ : A →+* A') (g : A)
    (x : Stacks.ArtinSchreier.Ring (ZMod 2) g) :
    letI : Algebra A A' := φ.toAlgebra
    asRingTensorEquiv φ g ((1 : A') ⊗ₜ[A] x) =
      Stacks.ArtinSchreier.ringMap (ZMod 2) g (ringHomToAlgHomZMod2 φ) x :=
  asRingTensorMor_one_tmul φ g x

/-- The base-change square of degree-2 Artin–Schreier covers along any ring map `φ : A →+* A'`
is a pullback square of schemes. -/
theorem isPullback_asCoverHom {A A' : Type} [CommRing A] [Algebra (ZMod 2) A]
    [CommRing A'] [Algebra (ZMod 2) A'] (φ : A →+* A') (g : A) :
    IsPullback (asCoverHom (φ g))
      (Spec.map (CommRingCat.ofHom (Stacks.ArtinSchreier.ringMap (ZMod 2) g
        (ringHomToAlgHomZMod2 φ))))
      (Spec.map (CommRingCat.ofHom φ)) (asCoverHom g) := by
  let : Algebra A A' := φ.toAlgebra
  let φa : A →ₐ[ZMod 2] A' := ringHomToAlgHomZMod2 φ
  let eps := asRingTensorEquiv φ g
  have hP : IsPushout
      (CommRingCat.ofHom (algebraMap A (Stacks.ArtinSchreier.Ring (ZMod 2) g)))
      (CommRingCat.ofHom φ)
      (CommRingCat.ofHom (Stacks.ArtinSchreier.ringMap (ZMod 2) g φa))
      (CommRingCat.ofHom (algebraMap A' (Stacks.ArtinSchreier.Ring (ZMod 2) (φ g)))) := by
    refine (CommRingCat.isPushout_tensorProduct A A'
      (Stacks.ArtinSchreier.Ring (ZMod 2) g)).flip.of_iso
      (Iso.refl _) (Iso.refl _) (Iso.refl _) eps.toCommRingCatIso (by simp) (by simp) ?_ ?_
    · refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
      exact asRingTensorEquiv_one_tmul φ g x
    · refine CommRingCat.hom_ext (RingHom.ext fun a' => ?_)
      exact asRingTensorEquiv_tmul_one φ g a'
  exact (isPullback_SpecMap_of_isPushout _ _ _ _ hP).flip

private lemma unit_comp_baseChange_eq_unit {𝒞_X 𝒞_Z 𝒞_X' 𝒞_Z' : Type*}
    [Category 𝒞_X] [Category 𝒞_Z] [Category 𝒞_X'] [Category 𝒞_Z']
    {Lf : 𝒞_X ⥤ 𝒞_Z} {Rf : 𝒞_Z ⥤ 𝒞_X} (adjf : Lf ⊣ Rf)
    {Lf' : 𝒞_X' ⥤ 𝒞_Z'} {Rf' : 𝒞_Z' ⥤ 𝒞_X'} (adjf' : Lf' ⊣ Rf')
    {Lg : 𝒞_X ⥤ 𝒞_X'} {Lg' : 𝒞_Z ⥤ 𝒞_Z'} {Lfg : 𝒞_X ⥤ 𝒞_Z'}
    (c1 : Lfg ≅ Lg ⋙ Lf') (c2 : Lf ⋙ Lg' ≅ Lfg)
    (bc : Rf ⋙ Lg ⟶ Lg' ⋙ Rf')
    (hbc : ∀ N : 𝒞_Z, Lf'.map (bc.app N) ≫ adjf'.counit.app (Lg'.obj N) =
      c1.inv.app (Rf.obj N) ≫ c2.inv.app (Rf.obj N) ≫ Lg'.map (adjf.counit.app N))
    (M : 𝒞_X) :
    Lg.map (adjf.unit.app M) ≫ bc.app (Lf.obj M) ≫ Rf'.map ((c2.app M ≪≫ c1.app M).hom) =
      adjf'.unit.app (Lg.obj M) := by
  let eComp : Lg'.obj (Lf.obj M) ≅ Lf'.obj (Lg.obj M) := c2.app M ≪≫ c1.app M
  apply (adjf'.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_symm_apply, Adjunction.homEquiv_symm_apply]
  dsimp only [Functor.comp_obj]
  have htri' : Lf'.map (adjf'.unit.app (Lg.obj M)) ≫ adjf'.counit.app (Lf'.obj (Lg.obj M)) = 𝟙 _ :=
    adjf'.left_triangle_components (Lg.obj M)
  rw [htri']
  simp only [Functor.map_comp, Category.assoc]
  have hnat_c := adjf'.counit.naturality eComp.hom
  dsimp only [Functor.comp_map, Functor.id_map] at hnat_c
  rw [hnat_c, ← Category.assoc (Lf'.map (bc.app (Lf.obj M))), hbc (Lf.obj M)]
  have hnat1 := c1.inv.naturality (adjf.unit.app M)
  have hnat2 := c2.inv.naturality (adjf.unit.app M)
  dsimp only [Functor.comp_map] at hnat1 hnat2
  have htri := adjf.left_triangle_components M
  calc Lf'.map (Lg.map (adjf.unit.app M)) ≫
        (c1.inv.app (Rf.obj (Lf.obj M)) ≫ c2.inv.app (Rf.obj (Lf.obj M)) ≫
          Lg'.map (adjf.counit.app (Lf.obj M))) ≫ eComp.hom
      = c1.inv.app M ≫ c2.inv.app M ≫
          Lg'.map (Lf.map (adjf.unit.app M) ≫ adjf.counit.app (Lf.obj M)) ≫ eComp.hom := by
        simp only [Category.assoc, Functor.map_comp, reassoc_of% hnat1, reassoc_of% hnat2]
    _ = c1.inv.app M ≫ c2.inv.app M ≫ eComp.hom := by
        rw [htri, Lg'.map_id]
        simp only [Functor.comp_obj, Category.id_comp]
    _ = 𝟙 _ := by
        simp [eComp]

/-- **Unit cokernels commute with inverse image along integral morphisms**:
for a pullback square `f' ≫ g = g' ≫ f` with `f` integral,
`g⁻¹ (coker(M → f_* f⁻¹ M)) ≅ coker(g⁻¹ M → f'_* f'⁻¹ (g⁻¹ M))`. -/
theorem nonempty_inverseImage_cokernel_unit_iso (Λ : Type) [Ring Λ]
    {Z Z' X X' : Scheme.{0}} (f : Z ⟶ X) (g : X' ⟶ X) (g' : Z' ⟶ Z) (f' : Z' ⟶ X')
    [IsIntegralHom f] (sq : IsPullback f' g' g f) (M : EtaleModules.{0, 0} Λ X) :
    Nonempty ((etaleModuleInverseImage.{0, 0} Λ g).obj
        (Limits.cokernel ((etaleModuleInverseImageAdj.{0, 0} Λ f).unit.app M)) ≅
      Limits.cokernel ((etaleModuleInverseImageAdj.{0, 0} Λ f').unit.app
        ((etaleModuleInverseImage.{0, 0} Λ g).obj M))) := by
  have := etaleModuleInverseImage_preservesFiniteColimits.{0, 0} Λ g
  have := isIso_etaleModuleBaseChange_of_isIntegralHom Λ f f' g g' sq
  let adjf := etaleModuleInverseImageAdj.{0, 0} Λ f
  let adjf' := etaleModuleInverseImageAdj.{0, 0} Λ f'
  let bc := etaleModuleBaseChange.{0, 0} Λ f f' g g' sq.w
  have : IsIso (bc.app ((etaleModuleInverseImage.{0, 0} Λ f).obj M)) :=
    NatIso.isIso_app_of_isIso bc _
  let eComp : (etaleModuleInverseImage.{0, 0} Λ g').obj
        ((etaleModuleInverseImage.{0, 0} Λ f).obj M) ≅
      (etaleModuleInverseImage.{0, 0} Λ f').obj
        ((etaleModuleInverseImage.{0, 0} Λ g).obj M) :=
    (etaleModuleBaseChangeComparison.{0, 0} Λ f f' g g' sq.w).app M ≪≫
      (etaleModuleInverseImageCompIso.{0, 0} Λ f' g).app M
  let eR : (etaleModuleInverseImage.{0, 0} Λ g).obj
        ((etaleModuleDirectImage.{0, 0} Λ f).obj
          ((etaleModuleInverseImage.{0, 0} Λ f).obj M)) ≅
      (etaleModuleDirectImage.{0, 0} Λ f').obj
        ((etaleModuleInverseImage.{0, 0} Λ f').obj
          ((etaleModuleInverseImage.{0, 0} Λ g).obj M)) :=
    asIso (bc.app ((etaleModuleInverseImage.{0, 0} Λ f).obj M)) ≪≫
      (etaleModuleDirectImage.{0, 0} Λ f').mapIso eComp
  have hsq : (etaleModuleInverseImage.{0, 0} Λ g).map (adjf.unit.app M) ≫ eR.hom =
      adjf'.unit.app ((etaleModuleInverseImage.{0, 0} Λ g).obj M) :=
    unit_comp_baseChange_eq_unit adjf adjf'
      (etaleModuleInverseImageCompIso.{0, 0} Λ f' g)
      (etaleModuleBaseChangeComparison.{0, 0} Λ f f' g g' sq.w) bc
      (inverseImage_map_etaleModuleBaseChange_comp_counit Λ f f' g g' sq.w) M
  refine ⟨PreservesCokernel.iso (etaleModuleInverseImage.{0, 0} Λ g) (adjf.unit.app M) ≪≫
    Limits.cokernel.mapIso _ _ (Iso.refl _) eR ?_⟩
  simpa using hsq

/-- **Base-change compatibility of the Artin–Schreier sheaf**: for any ring map `φ : A →+* A'`
between `ZMod 2`-algebras with `φ g = g'`, pulling back `asSheafModN N g` along `Spec φ` yields
`asSheafModN N g'`. -/
theorem nonempty_inverseImage_asSheafModN_iso (N : ℕ) {A A' : Type} [CommRing A] [Algebra (ZMod 2) A]
    [CommRing A'] [Algebra (ZMod 2) A'] (φ : A →+* A') (g : A) (g' : A') (hg : φ g = g') :
    Nonempty ((etaleModuleInverseImage.{0, 0} (ZMod N)
      (Spec.map (CommRingCat.ofHom φ))).obj (asSheafModN N g) ≅ asSheafModN N g') := by
  subst hg
  have : IsIntegralHom (asCoverHom g) :=
    ((IsFinite.iff_isIntegralHom_and_locallyOfFiniteType (asCoverHom g)).1 inferInstance).1
  obtain ⟨e₁⟩ := nonempty_inverseImage_cokernel_unit_iso (ZMod N) (asCoverHom g)
    (Spec.map (CommRingCat.ofHom φ)) _ (asCoverHom (φ g)) (isPullback_asCoverHom φ g)
    (constSheafModN N (Spec (.of A)))
  let e₂ : (etaleModuleInverseImage.{0, 0} (ZMod N) (Spec.map (CommRingCat.ofHom φ))).obj
      (constSheafModN N (Spec (.of A))) ≅ constSheafModN N (Spec (.of A')) :=
    (etaleModuleInverseImageConstantIso.{0, 0} (ZMod N) (Spec.map (CommRingCat.ofHom φ))).app _
  exact ⟨e₁ ≪≫ Limits.cokernel.mapIso _ _ e₂
    ((etaleModuleInverseImage.{0, 0} (ZMod N) (asCoverHom (φ g)) ⋙
      etaleModuleDirectImage.{0, 0} (ZMod N) (asCoverHom (φ g))).mapIso e₂)
    ((etaleModuleInverseImageAdj.{0, 0} (ZMod N) (asCoverHom (φ g))).unit.naturality e₂.hom).symm⟩

/-- Mod-3 compactly supported étale cohomology `Hⁱ_c(U_G, ℒ_g)` of the Artin–Schreier sheaf
attached to `g ∈ K[x₁,…,x_D][1/G]` over a field `K` of characteristic `2`. -/
def asHcMod3 (K : Type) [Field K] [CharP K 2] (D : ℕ) (G : MvPolynomial (Fin D) K)
    (g : ChowlaDraft.PrincipalOpenRing K D G) (i : ℤ) : ModuleCat.{1} (ZMod 3) :=
  letI : Algebra (ZMod 2) (ChowlaDraft.PrincipalOpenRing K D G) :=
    algebraZMod2OfChar2 K (ChowlaDraft.PrincipalOpenRing K D G)
  (compactlySupportedCohomologyGroup K
    (ChowlaDraft.specStructureMap K (ChowlaDraft.PrincipalOpenRing K D G))
    (ChowlaDraft.principalOpenCompactification K D G) (ZMod 3) i).obj
    ((DerivedCategory.Plus.singleFunctor _ 0).obj (asSheafModN 3 g))

end ArtinSchreierSheafModN

/-! ## §2. The `ℚ_[3]`-Representation `asCharQ3`, Deligne Conclusions, and Frobenius Evaluation -/

section ArtinSchreierCharacter

/-- The nontrivial additive character `ψ : ZMod 2 → ℤ_[3]`, sending `0 ↦ 1`, `1 ↦ -1`. -/
def psiZMod2 : AddChar (ZMod 2) ℤ_[3] where
  toFun a := if a = 0 then 1 else -1
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> simp [h11]

@[simp]
lemma psiZMod2_zero : psiZMod2 0 = 1 := by
  change (if (0 : ZMod 2) = 0 then (1 : ℤ_[3]) else -1) = 1
  simp

@[simp]
lemma psiZMod2_one : psiZMod2 1 = -1 := by
  change (if (1 : ZMod 2) = 0 then (1 : ℤ_[3]) else -1) = -1
  simp

lemma psiZMod2_neg (a : ZMod 2) : psiZMod2 (-a) = psiZMod2 a := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl
  · simp
  · have h1 : -(1 : ZMod 2) = 1 := by decide
    rw [h1]

lemma psiZMod2_sq (a : ZMod 2) : psiZMod2 a ^ 2 = 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> simp

/-- The `ℤ_[3]`-valued rank-1 Artin–Schreier representation `π₁(Spec A, x) →* GL₁(ℤ_[3])`. -/
def asCharZ3 {A : Type} [CommRing A] [Algebra (ZMod 2) A] [ConnectedSpace (Spec (.of A))]
    (g : A) (x : GeometricPoint (Spec (.of A)))
    (p₀ : (finiteEtaleFiberFunctor x).obj (Stacks.ArtinSchreier.cover (ZMod 2) A g)) :
    EtaleFundamentalGroup (Spec (.of A)) x →* GL (Fin 1) ℤ_[3] :=
  (Units.map (Matrix.scalar (Fin 1)).toMonoidHom).comp
    (Stacks.ArtinSchreier.artinSchreierCharacter (ZMod 2) A g psiZMod2 x p₀)

/-- The `ℚ_[3]`-valued rank-1 Artin–Schreier representation `π₁(Spec A, x) →* GL₁(ℚ_[3])`. -/
def asCharQ3 {A : Type} [CommRing A] [Algebra (ZMod 2) A] [ConnectedSpace (Spec (.of A))]
    (g : A) (x : GeometricPoint (Spec (.of A)))
    (p₀ : (finiteEtaleFiberFunctor x).obj (Stacks.ArtinSchreier.cover (ZMod 2) A g)) :
    EtaleFundamentalGroup (Spec (.of A)) x →* GL (Fin 1) ℚ_[3] :=
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  (Matrix.GeneralLinearGroup.map (PadicInt.Coe.ringHom (p := 3))).comp (asCharZ3 g x p₀)

lemma asCharZ3_apply_val {A : Type} [CommRing A] [Algebra (ZMod 2) A]
    [ConnectedSpace (Spec (.of A))] (g : A) (x : GeometricPoint (Spec (.of A)))
    (p₀ : (finiteEtaleFiberFunctor x).obj (Stacks.ArtinSchreier.cover (ZMod 2) A g))
    (σ : EtaleFundamentalGroup (Spec (.of A)) x) :
    (asCharZ3 g x p₀ σ).val 0 0 =
      psiZMod2 (-Multiplicative.toAdd
        ((Stacks.ArtinSchreier.torsorCover (ZMod 2) A g).character x p₀ σ)) := by
  simp [asCharZ3, Stacks.ArtinSchreier.artinSchreierCharacter_apply]

lemma asCharQ3_apply_val {A : Type} [CommRing A] [Algebra (ZMod 2) A]
    [ConnectedSpace (Spec (.of A))] (g : A) (x : GeometricPoint (Spec (.of A)))
    (p₀ : (finiteEtaleFiberFunctor x).obj (Stacks.ArtinSchreier.cover (ZMod 2) A g))
    (σ : EtaleFundamentalGroup (Spec (.of A)) x) :
    (asCharQ3 g x p₀ σ).val 0 0 =
      ((psiZMod2 (-Multiplicative.toAdd
        ((Stacks.ArtinSchreier.torsorCover (ZMod 2) A g).character x p₀ σ)) : ℤ_[3]) : ℚ_[3]) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  simp [asCharQ3, Matrix.GeneralLinearGroup.map_apply, asCharZ3_apply_val]

theorem asCharZ3_sq {A : Type} [CommRing A] [Algebra (ZMod 2) A]
    [ConnectedSpace (Spec (.of A))] (g : A) (x : GeometricPoint (Spec (.of A)))
    (p₀ : (finiteEtaleFiberFunctor x).obj (Stacks.ArtinSchreier.cover (ZMod 2) A g))
    (σ : EtaleFundamentalGroup (Spec (.of A)) x) :
    asCharZ3 g x p₀ σ ^ 2 = 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  ext i j
  obtain rfl : i = 0 := Subsingleton.elim i 0
  obtain rfl : j = 0 := Subsingleton.elim j 0
  rw [Units.val_pow_eq_pow_val, Units.val_one, sq, Matrix.mul_apply]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
    Matrix.one_apply_eq, ← sq, asCharZ3_apply_val, psiZMod2_sq]

theorem asCharQ3_sq {A : Type} [CommRing A] [Algebra (ZMod 2) A]
    [ConnectedSpace (Spec (.of A))] (g : A) (x : GeometricPoint (Spec (.of A)))
    (p₀ : (finiteEtaleFiberFunctor x).obj (Stacks.ArtinSchreier.cover (ZMod 2) A g))
    (σ : EtaleFundamentalGroup (Spec (.of A)) x) :
    asCharQ3 g x p₀ σ ^ 2 = 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [asCharQ3, MonoidHom.comp_apply, ← map_pow, asCharZ3_sq, map_one]

theorem continuous_asCharZ3 {A : Type} [CommRing A] [Algebra (ZMod 2) A]
    [ConnectedSpace (Spec (.of A))] (g : A) (x : GeometricPoint (Spec (.of A)))
    (p₀ : (finiteEtaleFiberFunctor x).obj (Stacks.ArtinSchreier.cover (ZMod 2) A g)) :
    Continuous (asCharZ3 g x p₀) := by
  let : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
  have : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
  exact (continuous_of_discreteTopology (f := fun m : Multiplicative (ZMod 2) =>
      Units.map (Matrix.scalar (Fin 1)).toMonoidHom (psiZMod2.toMonoidHom.toHomUnits m⁻¹))).comp
    ((Stacks.ArtinSchreier.torsorCover (ZMod 2) A g).continuous_character x p₀)

theorem continuous_asCharQ3 {A : Type} [CommRing A] [Algebra (ZMod 2) A]
    [ConnectedSpace (Spec (.of A))] (g : A) (x : GeometricPoint (Spec (.of A)))
    (p₀ : (finiteEtaleFiberFunctor x).obj (Stacks.ArtinSchreier.cover (ZMod 2) A g)) :
    Continuous (asCharQ3 g x p₀) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
  have : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
  exact (continuous_of_discreteTopology (f := fun m : Multiplicative (ZMod 2) =>
      Matrix.GeneralLinearGroup.map (PadicInt.Coe.ringHom (p := 3))
        (Units.map (Matrix.scalar (Fin 1)).toMonoidHom
          (psiZMod2.toMonoidHom.toHomUnits m⁻¹)))).comp
    ((Stacks.ArtinSchreier.torsorCover (ZMod 2) A g).continuous_character x p₀)

theorem hasDeligneConclusions_asCharQ3 {A : Type} [CommRing A] [Algebra (ZMod 2) A]
    [ConnectedSpace (Spec (.of A))] (g : A) (x : GeometricPoint (Spec (.of A)))
    (p₀ : (finiteEtaleFiberFunctor x).obj (Stacks.ArtinSchreier.cover (ZMod 2) A g))
    {P : Type*} (Fr : P → EtaleFundamentalGroup (Spec (.of A)) x) (ι : ℚ_[3] →+* ℂ) :
    HasDeligneConclusions Fr 2 ι (asCharQ3 g x p₀) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact ChowlaDraft.hasDeligneConclusions_of_continuous_of_sq_eq_one Fr 2 (asCharQ3 g x p₀)
    (continuous_asCharQ3 g x p₀) (asCharQ3_sq g x p₀) ι

/-- Evaluate an element of `F[x₁,…,x_D][1/G]` at a point `v ∈ F^D` with `G(v) ≠ 0`. -/
def evalPrincipalOpen {F : Type*} [Field F] {D : ℕ} (G : MvPolynomial (Fin D) F)
    (v : {v : Fin D → F // MvPolynomial.eval v G ≠ 0})
    (g : ChowlaDraft.PrincipalOpenRing F D G) : F :=
  (ChowlaDraft.algHomAwayEquiv G).symm v g

@[simp]
lemma evalPrincipalOpen_algebraMap {F : Type*} [Field F] {D : ℕ} (G : MvPolynomial (Fin D) F)
    (v : {v : Fin D → F // MvPolynomial.eval v G ≠ 0}) (P : MvPolynomial (Fin D) F) :
    evalPrincipalOpen G v
      (algebraMap (MvPolynomial (Fin D) F) (ChowlaDraft.PrincipalOpenRing F D G) P) =
      MvPolynomial.eval v.1 P := by
  unfold evalPrincipalOpen
  have hu : IsUnit ((MvPolynomial.aeval v.1 : MvPolynomial (Fin D) F →ₐ[F] F).toRingHom G) := by
    simpa using isUnit_iff_ne_zero.2 v.2
  exact (IsLocalization.Away.lift_eq G hu P).trans (by simp)

/-- Over a finite field `F` of cardinality `2 ^ a`, the field trace `Algebra.trace (ZMod 2) F`
maps into `F` as `trace2 a`. -/
lemma algebraMap_trace_zmod2_eq_trace2 {F : Type} [Field F] [Fintype F] [CharP F 2] {a : ℕ}
    (hcard : Fintype.card F = 2 ^ a) (x : F) :
    letI : Algebra (ZMod 2) F := ZMod.algebra F 2
    algebraMap (ZMod 2) F (Algebra.trace (ZMod 2) F x) = trace2 a x := by
  let : Algebra (ZMod 2) F := ZMod.algebra F 2
  have hfin : Module.finrank (ZMod 2) F = a := by
    have h1 := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := F)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard, ZMod.card 2] at h1
    exact Nat.pow_right_injective (by norm_num : 1 < 2) h1.symm
  rw [FiniteField.algebraMap_trace_eq_sum_pow (ZMod 2) F x, hfin, Nat.card_eq_fintype_card,
    ZMod.card 2]
  rfl

/-- Over a finite field `F` of cardinality `2 ^ a`, `Algebra.trace (ZMod 2) F x = 0 ↔ trace2 a x = 0`. -/
lemma trace_zmod2_eq_zero_iff_trace2_eq_zero {F : Type} [Field F] [Fintype F] [CharP F 2] {a : ℕ}
    (hcard : Fintype.card F = 2 ^ a) (x : F) :
    letI : Algebra (ZMod 2) F := ZMod.algebra F 2
    Algebra.trace (ZMod 2) F x = 0 ↔ trace2 a x = 0 := by
  let : Algebra (ZMod 2) F := ZMod.algebra F 2
  rw [← algebraMap_trace_zmod2_eq_trace2 hcard x,
    map_eq_zero_iff (algebraMap (ZMod 2) F) (algebraMap (ZMod 2) F).injective]

/-- `psiZMod2 (Algebra.trace (ZMod 2) F x)` equals `psi2 a x` coerced to `ℚ_[3]`. -/
lemma psiZMod2_trace_eq_psi2 {F : Type} [Field F] [Fintype F] [CharP F 2] {a : ℕ}
    (hcard : Fintype.card F = 2 ^ a) (x : F) :
    letI : Algebra (ZMod 2) F := ZMod.algebra F 2
    ((psiZMod2 (Algebra.trace (ZMod 2) F x) : ℤ_[3]) : ℚ_[3]) = ((psi2 a x : ℤ) : ℚ_[3]) := by
  let : Algebra (ZMod 2) F := ZMod.algebra F 2
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  unfold psi2
  by_cases h : trace2 a x = 0
  · have htr : Algebra.trace (ZMod 2) F x = 0 :=
      (trace_zmod2_eq_zero_iff_trace2_eq_zero hcard x).2 h
    rw [htr, psiZMod2_zero]
    simp [h]
  · have htr : Algebra.trace (ZMod 2) F x ≠ 0 :=
      fun h0 => h ((trace_zmod2_eq_zero_iff_trace2_eq_zero hcard x).1 h0)
    have htr1 : Algebra.trace (ZMod 2) F x = 1 := by
      rcases zmod2_eq_zero_or_one (Algebra.trace (ZMod 2) F x) with h0 | h1
      · exact absurd h0 htr
      · exact h1
    rw [htr1, psiZMod2_one]
    simp [h]

/-- **Frobenius evaluation at rational points**: the `(0, 0)` entry of `asCharQ3` evaluated on
the geometric Frobenius at `ChowlaDraft.pointOf G v` equals `((psi2 a (evalPrincipalOpen G v g) : ℤ) : ℚ_[3])`. -/
theorem asCharQ3_geometricFrobeniusFamily_apply
    {F : Type} [Field F] [Fintype F] [CharP F 2] {a : ℕ} (hcard : Fintype.card F = 2 ^ a)
    {D : ℕ} (G : MvPolynomial (Fin D) F) (hG : G ≠ 0)
    (g : ChowlaDraft.PrincipalOpenRing F D G)
    (x : GeometricPoint (Spec (.of (ChowlaDraft.PrincipalOpenRing F D G))))
    (p₀ : letI := algebraZMod2OfChar2 F (ChowlaDraft.PrincipalOpenRing F D G)
      (finiteEtaleFiberFunctor x).obj
        (Stacks.ArtinSchreier.cover (ZMod 2) (ChowlaDraft.PrincipalOpenRing F D G) g))
    (v : {v : Fin D → F // MvPolynomial.eval v G ≠ 0}) :
    letI : ConnectedSpace (Spec (.of (ChowlaDraft.PrincipalOpenRing F D G))) :=
      ChowlaDraft.PrincipalOpenRing.connectedSpace hG
    letI : Algebra (ZMod 2) (ChowlaDraft.PrincipalOpenRing F D G) :=
      algebraZMod2OfChar2 F (ChowlaDraft.PrincipalOpenRing F D G)
    ((asCharQ3 g x p₀ (geometricFrobeniusFamily
        (ChowlaDraft.specStructureMap F (ChowlaDraft.PrincipalOpenRing F D G)) x
        (ChowlaDraft.pointOf G v)) : GL (Fin 1) ℚ_[3]) : Matrix (Fin 1) (Fin 1) ℚ_[3]) 0 0 =
      ((psi2 a (evalPrincipalOpen G v g) : ℤ) : ℚ_[3]) := by
  let : ConnectedSpace (Spec (.of (ChowlaDraft.PrincipalOpenRing F D G))) :=
    ChowlaDraft.PrincipalOpenRing.connectedSpace hG
  let : Algebra (ZMod 2) F := ZMod.algebra F 2
  let : Algebra (ZMod 2) (ChowlaDraft.PrincipalOpenRing F D G) :=
    algebraZMod2OfChar2 F (ChowlaDraft.PrincipalOpenRing F D G)
  let A := ChowlaDraft.PrincipalOpenRing F D G
  let y := ChowlaDraft.pointOf G v
  have : Finite ((Spec (.of A)).residueField y.1) :=
    finite_residueField (ChowlaDraft.specStructureMap F A) y.1 y.2
  let t := (nonempty_finiteEtaleFiberFunctorIso (Spec (.of A))
    (Stacks.Frobenius.geometricPointAt (Spec (.of A)) y.1) x).some
  let q₀ : (finiteEtaleFiberFunctor (Stacks.Frobenius.geometricPointAt (Spec (.of A)) y.1)).obj
      (Stacks.ArtinSchreier.torsorCover (ZMod 2) A g).cover :=
    (t.inv.app (Stacks.ArtinSchreier.torsorCover (ZMod 2) A g).cover) p₀
  have hchar : -Multiplicative.toAdd ((Stacks.ArtinSchreier.torsorCover (ZMod 2) A g).character x p₀
      (geometricFrobeniusFamily (ChowlaDraft.specStructureMap F A) x y)) =
      (letI := Stacks.ArtinSchreier.residueAlgebra (ZMod 2) A y.1;
        Algebra.trace (ZMod 2) ((Spec (.of A)).residueField y.1)
          (Stacks.ArtinSchreier.residueRingHom A y.1 g)) := by
    change -Multiplicative.toAdd ((Stacks.ArtinSchreier.torsorCover (ZMod 2) A g).character x p₀
      (frobeniusDataOfPath x y t).element⁻¹) = _
    let loc : EtaleFundamentalGroup (Spec (.of A))
        (Stacks.Frobenius.geometricPointAt (Spec (.of A)) y.1) :=
      (frobeniusDataOfPath x y t).localElement
    have h1 := (Stacks.ArtinSchreier.torsorCover (ZMod 2) A g).character_etaleFundamentalGroupMulEquiv
      t q₀ p₀ loc⁻¹
    have h2 := Stacks.ArtinSchreier.character_localElement (k := ZMod 2) (A := A) (g := g) y x t q₀
    have h3 : (frobeniusDataOfPath x y t).element⁻¹ =
        etaleFundamentalGroupMulEquiv t loc⁻¹ :=
      (MulEquiv.map_inv (etaleFundamentalGroupMulEquiv t) loc).symm
    rw [h3, h1, map_inv, toAdd_inv, neg_neg]
    exact h2
  rw [asCharQ3_apply_val, hchar]
  let : Algebra F ((Spec (.of A)).residueField y.1) :=
    Stacks.ArtinSchreier.residueAlgebra F A y.1
  let : Algebra (ZMod 2) ((Spec (.of A)).residueField y.1) :=
    Stacks.ArtinSchreier.residueAlgebra (ZMod 2) A y.1
  let eF := ChowlaDraft.residueEquivOf G v
  let eZ2 : ((Spec (.of A)).residueField y.1) ≃ₐ[ZMod 2] F :=
    { eF.toRingEquiv with
      commutes' := fun c => by
        rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp }
  have htr : Algebra.trace (ZMod 2) ((Spec (.of A)).residueField y.1)
        (Stacks.ArtinSchreier.residueRingHom A y.1 g) =
      Algebra.trace (ZMod 2) F (evalPrincipalOpen G v g) := by
    have heq := Algebra.trace_eq_of_algEquiv eZ2
      (Stacks.ArtinSchreier.residueRingHom A y.1 g)
    rw [← heq]
    congr 1
    exact ChowlaDraft.residueAlgEquiv_residueRingHom ((ChowlaDraft.algHomAwayEquiv G).symm v) g
  rw [htr]
  exact psiZMod2_trace_eq_psi2 hcard (evalPrincipalOpen G v g)

end ArtinSchreierCharacter

/-! ## §3. Level-0 Identification and Mod-3 Dimension Transport -/

section LevelZeroBridge

/-- For any rank-1 representation `ρ` coming from `ρ₀ : G →* GL₁(ℤ_[ℓ])`, its `integralModel`
is equal to `ρ₀` on the nose (since `GL₁(ℚ_[ℓ])` is commutative). -/
theorem integralModel_map_eq_self {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] {ℓ : ℕ} [Fact ℓ.Prime]
    (ρ₀ : G →* GL (Fin 1) ℤ_[ℓ])
    (hρ : Continuous ((Matrix.GeneralLinearGroup.map (PadicInt.Coe.ringHom (p := ℓ))).comp ρ₀)) :
    integralModel ((Matrix.GeneralLinearGroup.map (PadicInt.Coe.ringHom (p := ℓ))).comp ρ₀) hρ =
      ρ₀ := by
  ext σ i j
  have hmap := map_integralModel
    ((Matrix.GeneralLinearGroup.map (PadicInt.Coe.ringHom (p := ℓ))).comp ρ₀) hρ σ
  have hcomm : ∀ A B : GL (Fin 1) ℚ_[ℓ], A * B = B * A := by
    intro A B
    ext a b
    obtain rfl : a = 0 := Subsingleton.elim a 0
    obtain rfl : b = 0 := Subsingleton.elim b 0
    simp [Matrix.mul_apply, mul_comm]
  set P := (exists_conj_integral
    ((Matrix.GeneralLinearGroup.map (PadicInt.Coe.ringHom (p := ℓ))).comp ρ₀) hρ).choose
  have hconj : P⁻¹ * ((Matrix.GeneralLinearGroup.map (PadicInt.Coe.ringHom (p := ℓ))).comp ρ₀) σ *
      P = ((Matrix.GeneralLinearGroup.map (PadicInt.Coe.ringHom (p := ℓ))).comp ρ₀) σ := by
    rw [hcomm P⁻¹, mul_assoc, inv_mul_cancel, mul_one]
  rw [hconj] at hmap
  have hval := congrArg (fun M : GL (Fin 1) ℚ_[ℓ] => M.val i j) hmap
  simpa [Matrix.GeneralLinearGroup.map_apply] using hval

/-- In any preadditive category, a split short exact datum `f : A ⟶ B`, `g : B ⟶ C`,
`s : B ⟶ A`, `t : C ⟶ B` with `f ≫ g = 0`, `t ≫ g = 𝟙 C`,
`s ≫ f + g ≫ t = 𝟙 B` exhibits `C` as `cokernel f`. -/
def cokernelIsoOfSplit {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] {A B C : 𝒞}
    (f : A ⟶ B) (g : B ⟶ C) (s : B ⟶ A) (t : C ⟶ B) [HasCokernel f]
    (hfg : f ≫ g = 0) (htg : t ≫ g = 𝟙 C) (hsplit : s ≫ f + g ≫ t = 𝟙 B) :
    Limits.cokernel f ≅ C where
  hom := Limits.cokernel.desc f g hfg
  inv := t ≫ Limits.cokernel.π f
  hom_inv_id := by
    rw [← cancel_epi (Limits.cokernel.π f), ← Category.assoc, Limits.cokernel.π_desc,
      Category.comp_id]
    have h := congrArg (· ≫ Limits.cokernel.π f) hsplit
    rw [Preadditive.add_comp, Category.assoc, Limits.cokernel.condition, Limits.comp_zero,
      zero_add, Category.id_comp] at h
    simpa [Category.assoc] using h
  inv_hom_id := by
    rw [Category.assoc, Limits.cokernel.π_desc, htg]

/-- Transporting a split short exact datum along an additive functor `F` identifies
`cokernel (F.map f)` with `F.obj C`. -/
def cokernelMapIsoOfSplit {𝒞 𝒟 : Type*} [Category 𝒞] [Preadditive 𝒞]
    [Category 𝒟] [Preadditive 𝒟] (F : 𝒞 ⥤ 𝒟) [F.Additive]
    {A B C : 𝒞} (f : A ⟶ B) (g : B ⟶ C) (s : B ⟶ A) (t : C ⟶ B) [HasCokernel (F.map f)]
    (hfg : f ≫ g = 0) (htg : t ≫ g = 𝟙 C) (hsplit : s ≫ f + g ≫ t = 𝟙 B) :
    Limits.cokernel (F.map f) ≅ F.obj C :=
  cokernelIsoOfSplit (F.map f) (F.map g) (F.map s) (F.map t)
    (by rw [← F.map_comp, hfg, F.map_zero])
    (by rw [← F.map_comp, htg, F.map_id])
    (by rw [← F.map_comp, ← F.map_comp, ← F.map_add, hsplit, F.map_id])

private lemma map_zero_of_additive {𝒞 𝒟 : Type*} [Category 𝒞] [Preadditive 𝒞]
    [Category 𝒟] [Preadditive 𝒟] (F : 𝒞 ⥤ 𝒟) [F.Additive] {A B : 𝒞} :
    F.map (0 : A ⟶ B) = 0 :=
  F.map_zero A B

/-- Sign map `ZMod 2 → ZMod 3` sending `0 ↦ 1`, `1 ↦ -1`. -/
private def sgnZMod2To3 (a : ZMod 2) : ZMod 3 :=
  if a = 0 then 1 else -1

private lemma sgnZMod2To3_add (a b : ZMod 2) :
    sgnZMod2To3 (a + b) = sgnZMod2To3 a * sgnZMod2To3 b := by
  fin_cases a <;> fin_cases b <;> decide

private lemma sgnZMod2To3_neg (a : ZMod 2) : sgnZMod2To3 (-a) = sgnZMod2To3 a := by
  fin_cases a <;> decide

private lemma sgnZMod2To3_mul_self (a : ZMod 2) : sgnZMod2To3 a * sgnZMod2To3 a = 1 := by
  fin_cases a <;> decide

private lemma sum_sgnZMod2To3 : ∑ a : ZMod 2, sgnZMod2To3 a = 0 := by
  decide

private lemma two_mul_two_zmod3 : (2 : ZMod 3) * 2 = 1 := by
  decide

private lemma toZModPow_one_psiZMod2 (a : ZMod 2) :
    haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    PadicInt.toZModPow 1 (psiZMod2 a) = sgnZMod2To3 a := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rcases zmod2_eq_zero_or_one a with rfl | rfl
  · rw [psiZMod2_zero, map_one]; rfl
  · rw [psiZMod2_one, map_neg, map_one]; rfl

private lemma hom_trivial_perm_comm {G : Type 1} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Y : Type} [Fintype Y] [MulAction G Y] (hY : ∀ z : Y, IsOpen (MulAction.stabilizer G z : Set G))
    (φ : trivialContinuousModule (G := G) 3 ⟶ permModule (G := G) 3 PUnit.{2} hY)
    (σ : G) (z : Y) :
    (φ.hom.hom.hom.hom.hom ⟨1⟩).down z PUnit.unit =
      (φ.hom.hom.hom.hom.hom ⟨1⟩).down (σ⁻¹ • z) PUnit.unit :=
  congrArg (fun f => (f.hom ⟨1⟩).down z PUnit.unit) (φ.hom.hom.hom.comm σ)

/-- **Connected-cover case**: when the Artin–Schreier character `χ` is nontrivial,
`levelModule (asCharZ3 g x p₀) _ 1` pushes to `asSheafModN 3 g`. -/
theorem nonempty_lisseEtaleSheaf_asCharZ3_iso_asSheafModN_of_nontrivial
    (B : BigEtaleSite.{0}) {A : Type} [CommRing A] [Algebra (ZMod 2) A]
    [ConnectedSpace (Spec (.of A))]
    (hX : schemeSizeBelow B.cutoff (Spec (.of A)))
    (g : A) (x : GeometricPoint (Spec (.of A)))
    (p₀ : (finiteEtaleFiberFunctor x).obj (Stacks.ArtinSchreier.cover (ZMod 2) A g))
    (hnt : ∃ σ : EtaleFundamentalGroup (Spec (.of A)) x,
      (Stacks.ArtinSchreier.torsorCover (ZMod 2) A g).character x p₀ σ ≠ 1)
    [∀ (S T : B.Scheme) (f : T ⟶ S),
      ((AlgebraicGeometry.smallEtaleBaseChange B f).sheafPushforwardContinuous
        (ModuleCat.{1} (ZMod 3))
        (SmallEtale.topology B S.1 S.property)
        (SmallEtale.topology B T.1 T.property)).IsRightAdjoint]
    [∀ (T : B.Scheme) (V : SmallEtale B T.1 T.property),
      HasWeakSheafify ((SmallEtale.topology B T.1 T.property).over V) (ModuleCat.{1} (ZMod 3))] :
    haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    Nonempty ((lisseEtaleSheaf B ⟨Spec (.of A), hX⟩ x (ZMod 3)).obj
        (levelModule (asCharZ3 g x p₀) (continuous_asCharZ3 g x p₀) 1) ≅
      asSheafModN 3 g) := by
  classical
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let X : B.Scheme := ⟨Spec (.of A), hX⟩
  have hVsize : schemeSizeBelow B.cutoff (Spec (.of (Stacks.ArtinSchreier.Ring (ZMod 2) g))) :=
    Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact (asCoverHom g) hX
  let V : B.Scheme := ⟨Spec (.of (Stacks.ArtinSchreier.Ring (ZMod 2) g)), hVsize⟩
  let π : V ⟶ X := ObjectProperty.homMk (asCoverHom g)
  have : IsFinite π.hom := inferInstanceAs (IsFinite (asCoverHom g))
  have : Etale π.hom := inferInstanceAs (Etale (asCoverHom g))
  have : IsFinite (B.inclusion.map π) := inferInstanceAs (IsFinite (asCoverHom g))
  have : Etale (B.inclusion.map π) := inferInstanceAs (Etale (asCoverHom g))
  have hπ_fe : finiteEtale π.hom := ⟨inferInstance, inferInstance⟩
  let T := Stacks.ArtinSchreier.torsorCover (ZMod 2) A g
  let p₀T : (finiteEtaleFiberFunctor x).obj T.cover := p₀
  -- Transitivity of π₁ on the 2-element fibre forces `V` to be connected.
  have htrans : ∀ z : (finiteEtaleFiberFunctor x).obj T.cover,
      ∃ σ : EtaleFundamentalGroup (Spec (.of A)) x, σ • p₀T = z := by
    obtain ⟨σ₁, hσ₁⟩ := hnt
    have hσ₁_one : Multiplicative.toAdd (T.character x p₀T σ₁) = 1 := by
      have hne : Multiplicative.toAdd (T.character x p₀T σ₁) ≠ 0 := fun h0 =>
        hσ₁ (Multiplicative.toAdd.injective h0)
      rcases zmod2_eq_zero_or_one (Multiplicative.toAdd (T.character x p₀T σ₁)) with h0 | h1
      · exact absurd h0 hne
      · exact h1
    intro z
    rcases zmod2_eq_zero_or_one (T.fiberDiff p₀T z) with hd | hd
    · refine ⟨1, ?_⟩
      rw [one_smul]
      have hmap := T.map_τ_fiberDiff p₀T z
      rw [hd, T.τ_zero, (finiteEtaleFiberFunctor x).map_id] at hmap
      exact hmap
    · refine ⟨σ₁, ?_⟩
      rw [T.smul_eq_character x p₀T σ₁ p₀T, hσ₁_one, ← hd, T.map_τ_fiberDiff]
  have hVconn : ConnectedSpace V.1 :=
    AlgebraicGeometry.connectedSpace_left_of_exists_smul_eq
      (T := T.cover) (y := p₀T) htrans
  -- Lift `x` to a geometric point `y` of `V` with `y.map π.hom = x`.
  obtain ⟨y, hy⟩ : ∃ y : GeometricPoint V.1, y.map π.hom = x := by
    refine ⟨⟨x.residueField, p₀.1⟩, ?_⟩
    cases x
    simp only [GeometricPoint.map]
    congr 1
    exact p₀.2
  subst hy
  let G := EtaleFundamentalGroup X.1 (y.map π.hom)
  let Y := (finiteEtaleFiberFunctor (y.map π.hom)).obj (finiteEtaleOverSource hπ_fe)
  have : Finite Y := finite_finiteEtaleFiber _ _
  let : Fintype Y := Fintype.ofFinite Y
  have hY : ∀ z : Y, IsOpen (MulAction.stabilizer G z : Set G) := fun z =>
    EtaleFundamentalGroup.isOpen_coe_of_isOpenSubgroup ⟨_, z, rfl⟩
  let p₀' : Y := p₀
  have h2unit : IsUnit (Fintype.card (ZMod 2) : ZMod 3) := by
    rw [ZMod.card 2]
    exact ⟨⟨2, 2, two_mul_two_zmod3, two_mul_two_zmod3⟩, rfl⟩
  -- Build the splitting `permModule 3 PUnit hY ≅ trivial ⊕ levelModule` in `FiniteTypeContinuousModule`.
  let M := levelModule (asCharZ3 g (y.map π.hom) p₀) (continuous_asCharZ3 g (y.map π.hom) p₀) 1
  let δ : Y → ZMod 2 := fun z => T.fiberDiff p₀T z
  have hδ_smul : ∀ (σ : G) (z : Y),
      δ (σ • z) = Multiplicative.toAdd (T.character (y.map π.hom) p₀T σ) + δ z := by
    intro σ z
    let zT : (finiteEtaleFiberFunctor (y.map π.hom)).obj T.cover := z
    apply T.fiberDiff_eq
    change (finiteEtaleFiberFunctor (y.map π.hom)).map
        (T.τ (Multiplicative.toAdd (T.character (y.map π.hom) p₀T σ) +
            T.fiberDiff p₀T zT)) p₀T = σ • zT
    rw [add_comm, T.map_τ_add, T.map_τ_fiberDiff, ← T.smul_eq_character (y.map π.hom) p₀T σ zT]
  have hδ_bij : Function.Bijective δ := by
    refine ⟨fun z₁ z₂ h => ?_, fun a =>
      ⟨(finiteEtaleFiberFunctor _).map
          ((Stacks.ArtinSchreier.torsorCover (ZMod 2) A g).τ a) p₀,
        (Stacks.ArtinSchreier.torsorCover (ZMod 2) A g).fiberDiff_eq rfl⟩⟩
    have h1 := (Stacks.ArtinSchreier.torsorCover (ZMod 2) A g).map_τ_fiberDiff p₀ z₁
    have h2 := (Stacks.ArtinSchreier.torsorCover (ZMod 2) A g).map_τ_fiberDiff p₀ z₂
    change (finiteEtaleFiberFunctor (y.map π.hom)).map
      ((Stacks.ArtinSchreier.torsorCover (ZMod 2) A g).τ (δ z₁)) p₀ = z₁ at h1
    change (finiteEtaleFiberFunctor (y.map π.hom)).map
      ((Stacks.ArtinSchreier.torsorCover (ZMod 2) A g).τ (δ z₂)) p₀ = z₂ at h2
    rw [← h1, ← h2, h]
  have hM_action : ∀ (σ : G) (v : M.obj.obj.obj.V),
      ((M.obj.obj.obj.ρ σ).asHom.hom v).down 0 =
        sgnZMod2To3 (Multiplicative.toAdd
          ((Stacks.ArtinSchreier.torsorCover (ZMod 2) A g).character (y.map π.hom) p₀ σ)) *
          v.down 0 := by
    intro σ v
    change (Matrix.mulVec ((asCharZ3 g (y.map π.hom) p₀ σ).val.map (PadicInt.toZModPow 1)) v.down) 0 = _
    simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton, Matrix.map_apply, asCharZ3_apply_val, psiZMod2_neg,
      toZModPow_one_psiZMod2]
  let i₁ : trivialContinuousModule 3 ⟶ permModule 3 PUnit.{2} hY := permConst 3 hY
  let p₁ : permModule 3 PUnit.{2} hY ⟶ trivialContinuousModule 3 :=
    permAugment 3 hY (K := ZMod 2) h2unit
  let i₂ : M ⟶ permModule 3 PUnit.{2} hY :=
    finiteTypeContinuousModuleHomMk 3
      { toFun := fun v => ⟨fun z _ => sgnZMod2To3 (δ z) * v.down 0⟩
        map_add' := fun v w => by
          apply ULift.ext; funext z _
          change sgnZMod2To3 (δ z) * (v.down 0 + w.down 0) =
            sgnZMod2To3 (δ z) * v.down 0 + sgnZMod2To3 (δ z) * w.down 0
          ring
        map_smul' := fun c v => by
          apply ULift.ext; funext z _
          change sgnZMod2To3 (δ z) * (c * v.down 0) = c * (sgnZMod2To3 (δ z) * v.down 0)
          ring }
      (fun σ v => by
        apply ULift.ext; funext z _
        change sgnZMod2To3 (δ z) * ((M.obj.obj.obj.ρ σ).asHom.hom v).down 0 =
          sgnZMod2To3 (δ (σ⁻¹ • z)) * v.down 0
        rw [hM_action, hδ_smul, map_inv, toAdd_inv, sgnZMod2To3_add, sgnZMod2To3_neg]
        ring)
  let p₂ : permModule 3 PUnit.{2} hY ⟶ M :=
    finiteTypeContinuousModuleHomMk 3
      { toFun := fun φ => ⟨fun _ => (2 : ZMod 3) * ∑ z : Y, sgnZMod2To3 (δ z) * φ.down z PUnit.unit⟩
        map_add' := fun φ ψ => by
          apply ULift.ext; funext i
          change (2 : ZMod 3) * ∑ z : Y, sgnZMod2To3 (δ z) * (φ.down z _ + ψ.down z _) =
            (2 : ZMod 3) * ∑ z : Y, sgnZMod2To3 (δ z) * φ.down z _ +
              (2 : ZMod 3) * ∑ z : Y, sgnZMod2To3 (δ z) * ψ.down z _
          simp_rw [mul_add, Finset.sum_add_distrib, mul_add]
        map_smul' := fun c φ => by
          apply ULift.ext; funext i
          change (2 : ZMod 3) * ∑ z : Y, sgnZMod2To3 (δ z) * (c * φ.down z _) =
            c * ((2 : ZMod 3) * ∑ z : Y, sgnZMod2To3 (δ z) * φ.down z _)
          simp_rw [← mul_assoc, mul_comm (sgnZMod2To3 _) c, mul_assoc, ← Finset.mul_sum]
          ring }
      (fun σ φ => by
        apply ULift.ext; funext i
        obtain rfl : i = 0 := Subsingleton.elim i 0
        change (2 : ZMod 3) * ∑ z : Y, sgnZMod2To3 (δ z) * φ.down (σ⁻¹ • z) PUnit.unit =
          ((M.obj.obj.obj.ρ σ).asHom.hom
            ⟨fun _ => (2 : ZMod 3) * ∑ z : Y, sgnZMod2To3 (δ z) * φ.down z PUnit.unit⟩).down 0
        have hMa := hM_action σ
          ⟨fun _ => (2 : ZMod 3) * ∑ z : Y, sgnZMod2To3 (δ z) * φ.down z PUnit.unit⟩
        rw [hMa]
        change (2 : ZMod 3) * ∑ z : Y, sgnZMod2To3 (δ z) * φ.down (σ⁻¹ • z) PUnit.unit =
          sgnZMod2To3 (Multiplicative.toAdd
            ((Stacks.ArtinSchreier.torsorCover (ZMod 2) A g).character (y.map π.hom) p₀ σ)) *
            ((2 : ZMod 3) * ∑ z : Y, sgnZMod2To3 (δ z) * φ.down z PUnit.unit)
        conv_rhs => rw [mul_left_comm, Finset.mul_sum]
        congr 1
        refine Fintype.sum_equiv (MulAction.toPerm σ⁻¹) _ _ fun z => ?_
        change sgnZMod2To3 (δ z) * φ.down (σ⁻¹ • z) PUnit.unit =
          sgnZMod2To3 (Multiplicative.toAdd
            ((Stacks.ArtinSchreier.torsorCover (ZMod 2) A g).character (y.map π.hom) p₀ σ)) *
            (sgnZMod2To3 (δ (σ⁻¹ • z)) * φ.down (σ⁻¹ • z) PUnit.unit)
        rw [hδ_smul, map_inv, toAdd_inv, sgnZMod2To3_add, sgnZMod2To3_neg, ← mul_assoc,
          ← mul_assoc, sgnZMod2To3_mul_self, one_mul])
  have hsum_sgn : (∑ z : Y, sgnZMod2To3 (δ z)) = 0 := by
    rw [Fintype.sum_bijective δ hδ_bij _ _ fun _ => rfl]
    exact sum_sgnZMod2To3
  have hcardY : Fintype.card Y = 2 := by
    rw [Fintype.card_of_bijective hδ_bij, ZMod.card 2]
  have hi₁p₂ : i₁ ≫ p₂ = 0 := by
    apply finiteTypeContinuousModule_hom_ext 3
    intro c
    apply ULift.ext; funext i
    change (2 : ZMod 3) * ∑ z : Y, sgnZMod2To3 (δ z) * c.down = 0
    rw [← Finset.sum_mul, hsum_sgn, zero_mul, mul_zero]
  have hi₂p₂ : i₂ ≫ p₂ = 𝟙 M := by
    apply finiteTypeContinuousModule_hom_ext 3
    intro v
    apply ULift.ext; funext i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    change (2 : ZMod 3) * ∑ z : Y, sgnZMod2To3 (δ z) * (sgnZMod2To3 (δ z) * v.down 0) = v.down 0
    simp_rw [← mul_assoc, sgnZMod2To3_mul_self, one_mul, Finset.sum_const, Finset.card_univ,
      hcardY, nsmul_eq_mul]
    rw [← mul_assoc]
    change (2 : ZMod 3) * 2 * v.down 0 = v.down 0
    rw [two_mul_two_zmod3, one_mul]
  have hsplit : p₁ ≫ i₁ + p₂ ≫ i₂ = 𝟙 (permModule 3 PUnit.{2} hY) := by
    apply finiteTypeContinuousModule_hom_ext 3
    intro φ
    apply ULift.ext; funext z _
    change torsorCardInv 3 h2unit * (∑ w : Y, φ.down w PUnit.unit) +
        sgnZMod2To3 (δ z) * ((2 : ZMod 3) * ∑ w : Y, sgnZMod2To3 (δ w) * φ.down w PUnit.unit) =
      φ.down z PUnit.unit
    have hinv : torsorCardInv 3 h2unit = (2 : ZMod 3) := by
      have hm := torsorCardInv_mul 3 h2unit
      rw [ZMod.card 2] at hm
      have hmul := congrArg (· * (2 : ZMod 3)) hm
      simpa [mul_assoc, two_mul_two_zmod3] using hmul
    rw [hinv, mul_left_comm (sgnZMod2To3 (δ z)), ← mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    have hterm : ∀ w : Y, φ.down w PUnit.unit +
        sgnZMod2To3 (δ z) * (sgnZMod2To3 (δ w) * φ.down w PUnit.unit) =
        if w = z then (2 : ZMod 3) * φ.down z PUnit.unit else 0 := by
      intro w
      by_cases hw : w = z
      · subst hw
        simp only [↓reduceIte, ← mul_assoc, sgnZMod2To3_mul_self, one_mul]
        ring
      · simp only [hw, ↓reduceIte]
        have hne : δ w ≠ δ z := fun h => hw (hδ_bij.1 h)
        have hmul : sgnZMod2To3 (δ z) * sgnZMod2To3 (δ w) = -1 := by
          rcases zmod2_eq_zero_or_one (δ z) with hz0 | hz1 <;>
          rcases zmod2_eq_zero_or_one (δ w) with hw0 | hw1
          · exact absurd (hw0.trans hz0.symm) hne
          · rw [hz0, hw1]; rfl
          · rw [hz1, hw0]; rfl
          · exact absurd (hw1.trans hz1.symm) hne
        rw [← mul_assoc, hmul]
        ring
    simp_rw [hterm]
    simp [← mul_assoc, two_mul_two_zmod3]
  -- Transport along the additive functor `lisseEtaleSheaf`.
  let L := lisseEtaleSheaf B X (y.map π.hom) (ZMod 3)
  have : L.Additive := additive_lisseEtaleSheaf B X (y.map π.hom) (ZMod 3)
  let eCokL : Limits.cokernel (L.map i₁) ≅ L.obj M :=
    cokernelMapIsoOfSplit L i₁ p₂ p₁ i₂ hi₁p₂ hi₂p₂ hsplit
  -- Identify `L.obj trivial ≅ constSheafModN 3 X.1` and `L.obj perm ≅ π_* π⁻¹ constSheafModN`.
  obtain ⟨e₁'⟩ := nonempty_lisseEtaleSheaf_trivialContinuousModule_iso B X (y.map π.hom) 3
  let e₁ : L.obj (trivialContinuousModule 3) ≅ constSheafModN 3 X.1 := e₁'
  obtain ⟨eV⟩ := nonempty_lisseEtaleSheaf_trivialContinuousModule_iso B V y 3
  obtain ⟨ePerm⟩ := nonempty_lisseEtaleSheaf_permModule_iso B π y 3 hπ_fe hY
  let eInv : (etaleModuleInverseImage.{0, 0} (ZMod 3) π.hom).obj (constSheafModN 3 X.1) ≅
      constSheafModN 3 V.1 :=
    (etaleModuleInverseImageConstantIso.{0, 0} (ZMod 3) π.hom).app _
  let e₂ : L.obj (permModule 3 PUnit.{2} hY) ≅
      (etaleModuleDirectImage.{0, 0} (ZMod 3) π.hom).obj
        ((etaleModuleInverseImage.{0, 0} (ZMod 3) π.hom).obj (constSheafModN 3 X.1)) :=
    ePerm ≪≫ (etaleModuleDirectImage.{0, 0} (ZMod 3) π.hom).mapIso (eV ≪≫ eInv.symm)
  -- Pull the unit map back to `trivial ⟶ perm` via full faithfulness of `L`.
  let FX := lisseEtaleSheafFullyFaithful B X (y.map π.hom) (ZMod 3)
  let unitπ : constSheafModN 3 X.1 ⟶
      (etaleModuleDirectImage.{0, 0} (ZMod 3) π.hom).obj
        ((etaleModuleInverseImage.{0, 0} (ZMod 3) π.hom).obj (constSheafModN 3 X.1)) :=
    (etaleModuleInverseImageAdj.{0, 0} (ZMod 3) π.hom).unit.app (constSheafModN 3 X.1)
  let φ : trivialContinuousModule 3 ⟶ permModule 3 PUnit.{2} hY :=
    FX.preimage (e₁.hom ≫ unitπ ≫ e₂.inv)
  have hφ_map : L.map φ = e₁.hom ≫ unitπ ≫ e₂.inv := FX.map_preimage _
  -- By transitivity of `G` on `Y`, `φ = c • i₁` for some `c : ZMod 3`.
  let c : ZMod 3 := (φ.hom.hom.hom.hom.hom ⟨1⟩).down p₀' PUnit.unit
  have hφ_eq : φ = (c • 𝟙 (trivialContinuousModule 3)) ≫ i₁ := by
    apply finiteTypeContinuousModule_hom_ext 3
    intro v
    apply ULift.ext; funext z ⟨⟩
    obtain ⟨σ, hσ⟩ := htrans z
    have hσ' : σ • p₀' = z := hσ
    have hinv : σ⁻¹ • z = p₀' := by
      rw [← hσ', inv_smul_smul]
    have hconst : (φ.hom.hom.hom.hom.hom ⟨1⟩).down z PUnit.unit = c := by
      have h1 := hom_trivial_perm_comm hY φ σ z
      rw [hinv] at h1
      exact h1
    have hv : v = v.down • (⟨1⟩ : ULift.{1} (ZMod 3)) := by
      apply ULift.ext; simp
    have hsm : (φ.hom.hom.hom.hom.hom v).down z PUnit.unit =
        v.down * (φ.hom.hom.hom.hom.hom ⟨1⟩).down z PUnit.unit := by
      have h := congrArg (fun f : ULift.{1} (Y → PUnit.{2} → ZMod 3) => f.down z PUnit.unit)
        (map_smul φ.hom.hom.hom.hom.hom v.down ⟨1⟩)
      exact (congrArg (fun x => (φ.hom.hom.hom.hom.hom x).down z PUnit.unit) hv).trans h
    change (φ.hom.hom.hom.hom.hom v).down z PUnit.unit = c * v.down
    rw [hsm, hconst, mul_comm]
  -- Show `c ≠ 0` since `unitπ ≠ 0`.
  have hc_ne : c ≠ 0 := by
    intro hc0
    have hφ0 : φ = 0 := by rw [hφ_eq, hc0, zero_smul, Limits.zero_comp]
    have hu0 : unitπ = 0 := by
      have h1 : e₁.hom ≫ unitπ ≫ e₂.inv = 0 := by rw [← hφ_map, hφ0, map_zero_of_additive L]
      have h2 : e₁.inv ≫ (e₁.hom ≫ unitπ ≫ e₂.inv) ≫ e₂.hom = unitπ := by
        simp [Category.assoc]
      rw [← h2, h1, Limits.zero_comp, Limits.comp_zero]
    have hid0 : 𝟙 ((etaleModuleInverseImage.{0, 0} (ZMod 3) π.hom).obj (constSheafModN 3 X.1)) = 0 := by
      have htri := (etaleModuleInverseImageAdj.{0, 0} (ZMod 3) π.hom).left_triangle_components
        (constSheafModN 3 X.1)
      change (etaleModuleInverseImage.{0, 0} (ZMod 3) π.hom).map unitπ ≫ _ = _ at htri
      rw [hu0, Functor.map_zero, Limits.zero_comp] at htri
      exact htri.symm
    have hV0 : 𝟙 ((lisseEtaleSheaf B V y (ZMod 3)).obj (trivialContinuousModule 3)) = 0 := by
      have eIso := eV ≪≫ eInv.symm
      calc 𝟙 _ = eIso.hom ≫ 𝟙 _ ≫ eIso.inv := by simp
        _ = eIso.hom ≫ 0 ≫ eIso.inv := by rw [hid0]
        _ = 0 := by simp
    have hT0 : 𝟙 (trivialContinuousModule (G := EtaleFundamentalGroup V.1 y) 3) = 0 := by
      have : (lisseEtaleSheaf B V y (ZMod 3)).Additive := additive_lisseEtaleSheaf B V y (ZMod 3)
      apply (lisseEtaleSheafFullyFaithful B V y (ZMod 3)).map_injective
      rw [(lisseEtaleSheaf B V y (ZMod 3)).map_id,
        map_zero_of_additive (lisseEtaleSheaf B V y (ZMod 3))]
      exact hV0
    have h10 := congrArg (fun f => (f.hom.hom.hom.hom.hom ⟨1⟩).down) hT0
    exact one_ne_zero h10
  let u : (ZMod 3)ˣ := Units.mk0 c hc_ne
  let eC : trivialContinuousModule (G := G) 3 ≅ trivialContinuousModule (G := G) 3 :=
    { hom := c • 𝟙 (trivialContinuousModule (G := G) 3)
      inv := (u⁻¹ : (ZMod 3)ˣ).val • 𝟙 (trivialContinuousModule (G := G) 3)
      hom_inv_id := by
        apply finiteTypeContinuousModule_hom_ext 3
        intro v
        apply ULift.ext
        change (u⁻¹ : (ZMod 3)ˣ).val * (c * v.down) = v.down
        rw [← mul_assoc]
        have hmul : (u⁻¹ : (ZMod 3)ˣ).val * c = 1 := u.inv_mul
        rw [hmul, one_mul]
      inv_hom_id := by
        apply finiteTypeContinuousModule_hom_ext 3
        intro v
        apply ULift.ext
        change c * ((u⁻¹ : (ZMod 3)ˣ).val * v.down) = v.down
        rw [← mul_assoc]
        have hmul : c * (u⁻¹ : (ZMod 3)ˣ).val = 1 := u.mul_inv
        rw [hmul, one_mul] }
  have hsq : L.map i₁ ≫ e₂.hom = ((L.mapIso eC).symm ≪≫ e₁).hom ≫ unitπ := by
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv]
    have h1 : L.map eC.hom ≫ L.map i₁ = e₁.hom ≫ unitπ ≫ e₂.inv := by
      rw [← L.map_comp, ← hφ_eq, hφ_map]
    have h2 : L.map i₁ = L.map eC.inv ≫ e₁.hom ≫ unitπ ≫ e₂.inv := by
      calc L.map i₁ = L.map (eC.inv ≫ eC.hom) ≫ L.map i₁ := by
            rw [eC.inv_hom_id, L.map_id, Category.id_comp]
        _ = L.map eC.inv ≫ L.map eC.hom ≫ L.map i₁ := by rw [L.map_comp, Category.assoc]
        _ = L.map eC.inv ≫ e₁.hom ≫ unitπ ≫ e₂.inv := by rw [h1]
    rw [h2]
    simp [Category.assoc]
  exact ⟨eCokL.symm ≪≫ Limits.cokernel.mapIso (L.map i₁) unitπ ((L.mapIso eC).symm ≪≫ e₁) e₂ hsq⟩

/-- If `g = r^2 - r` in a `ZMod 2`-algebra `A`, then `A[T]/(T^2 - T - g) ≃ₐ[A] A × A`. -/
def asRingEquivProdOfRoot {A : Type} [CommRing A] [Algebra (ZMod 2) A] (g r : A)
    (hr : r ^ 2 = r + g) :
    Stacks.ArtinSchreier.Ring (ZMod 2) g ≃ₐ[A] A × A := by
  have h2 : (2 : A) = 0 := by
    simpa [ZMod.card 2] using Stacks.ArtinSchreier.card_cast_eq_zero (k := ZMod 2) (A := A)
  have hroot2 : (AdjoinRoot.root (Stacks.ArtinSchreier.poly (ZMod 2) g)) ^ 2 =
      AdjoinRoot.root (Stacks.ArtinSchreier.poly (ZMod 2) g) +
        algebraMap A (Stacks.ArtinSchreier.Ring (ZMod 2) g) g := by
    simpa [ZMod.card 2] using Stacks.ArtinSchreier.root_pow_card (ZMod 2) g
  let toAlg : Stacks.ArtinSchreier.Ring (ZMod 2) g →ₐ[A] A × A :=
    AdjoinRoot.liftAlgHom (Stacks.ArtinSchreier.poly (ZMod 2) g) (Algebra.ofId A (A × A)) (r, r + 1)
      (by
        change Polynomial.eval₂ _ _
          (Polynomial.X ^ Fintype.card (ZMod 2) - (Polynomial.X + Polynomial.C g)) = 0
        rw [ZMod.card 2, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_add,
          Polynomial.eval₂_X, Polynomial.eval₂_C]
        ext
        · change r ^ 2 - (r + g) = 0
          rw [hr]; ring
        · change (r + 1) ^ 2 - (r + 1 + g) = 0
          linear_combination hr + r * h2)
  let t : Stacks.ArtinSchreier.Ring (ZMod 2) g :=
    AdjoinRoot.root (Stacks.ArtinSchreier.poly (ZMod 2) g) -
      algebraMap A (Stacks.ArtinSchreier.Ring (ZMod 2) g) r
  have h2R : (2 : Stacks.ArtinSchreier.Ring (ZMod 2) g) = 0 := by
    rw [← map_ofNat (algebraMap A (Stacks.ArtinSchreier.Ring (ZMod 2) g)) 2, h2, map_zero]
  have ht2 : t * t = t := by
    have hhr : (algebraMap A (Stacks.ArtinSchreier.Ring (ZMod 2) g) r) ^ 2 =
        algebraMap A (Stacks.ArtinSchreier.Ring (ZMod 2) g) r +
          algebraMap A (Stacks.ArtinSchreier.Ring (ZMod 2) g) g := by
      rw [← map_pow, hr, map_add]
    dsimp only [t]
    linear_combination hroot2 + hhr +
      (-(AdjoinRoot.root (Stacks.ArtinSchreier.poly (ZMod 2) g) *
        algebraMap A (Stacks.ArtinSchreier.Ring (ZMod 2) g) r) +
        algebraMap A (Stacks.ArtinSchreier.Ring (ZMod 2) g) g +
        algebraMap A (Stacks.ArtinSchreier.Ring (ZMod 2) g) r) * h2R
  let invAlg : A × A →ₐ[A] Stacks.ArtinSchreier.Ring (ZMod 2) g :=
    { toFun := fun p => algebraMap A _ p.1 + algebraMap A _ (p.2 - p.1) * t
      map_one' := by simp
      map_mul' := fun p q => by
        simp only [Prod.fst_mul, Prod.snd_mul, map_mul, map_sub]
        linear_combination
          (algebraMap A (Stacks.ArtinSchreier.Ring (ZMod 2) g) p.2 -
            algebraMap A (Stacks.ArtinSchreier.Ring (ZMod 2) g) p.1) *
          (algebraMap A (Stacks.ArtinSchreier.Ring (ZMod 2) g) q.2 -
            algebraMap A (Stacks.ArtinSchreier.Ring (ZMod 2) g) q.1) * ht2.symm
      map_zero' := by simp
      map_add' := fun p q => by
        simp only [Prod.fst_add, Prod.snd_add, map_add, map_sub]
        ring
      commutes' := fun a => by simp }
  refine AlgEquiv.ofAlgHom toAlg invAlg ?_ ?_
  · ext p : 1
    · change toAlg (algebraMap A _ p.1 + algebraMap A _ (p.2 - p.1) * t) = p
      simp only [map_add, map_mul, map_sub, AlgHom.commutes, t, toAlg, AdjoinRoot.liftAlgHom_root]
      ext <;> simp
  · apply AdjoinRoot.algHom_ext
    simp only [AlgHom.comp_apply, AlgHom.id_apply, toAlg, AdjoinRoot.liftAlgHom_root]
    change algebraMap A _ r + algebraMap A _ (r + 1 - r) * t = _
    simp [t]

private def directImageSectionIso (Λ : Type) [Ring Λ] {X Y : Scheme.{0}}
    (i : X ⟶ Y) (d : Y ⟶ X) (hid : i ≫ d = 𝟙 X) :
    etaleModuleDirectImage.{0, 0} Λ i ⋙ etaleModuleDirectImage.{0, 0} Λ d ≅
      𝟭 (EtaleModules.{0, 0} Λ X) := by
  let : MorphismProperty.HasPullbacksAlong (@Etale : MorphismProperty Scheme.{0}) i :=
    ⟨fun _ _ ↦ inferInstance⟩
  let : MorphismProperty.HasPullbacksAlong (@Etale : MorphismProperty Scheme.{0}) d :=
    ⟨fun _ _ ↦ inferInstance⟩
  let : MorphismProperty.IsStableUnderBaseChangeAlong (@Etale : MorphismProperty Scheme.{0}) i :=
    ⟨fun pb hg ↦ MorphismProperty.IsStableUnderBaseChange.of_isPullback pb hg⟩
  let : MorphismProperty.IsStableUnderBaseChangeAlong (@Etale : MorphismProperty Scheme.{0}) d :=
    ⟨fun pb hg ↦ MorphismProperty.IsStableUnderBaseChange.of_isPullback pb hg⟩
  let e : smallEtaleBaseChange (i ≫ d) ≅ smallEtaleBaseChange d ⋙ smallEtaleBaseChange i :=
    MorphismProperty.Over.pullbackComp i d
  exact Functor.sheafPushforwardContinuousComp' e.symm (ModuleCat.{1} Λ)
      X.smallEtaleTopology Y.smallEtaleTopology X.smallEtaleTopology ≪≫
    eqToIso (by rw [hid]) ≪≫
    etaleModuleDirectImageIdIso.{0, 0} Λ X

private lemma exists_adj_comp_unit_iso {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟]
    {L₁ : 𝒞 ⥤ 𝒟} {R₁ : 𝒟 ⥤ 𝒞} (adj₁ : L₁ ⊣ R₁)
    {L₂ : 𝒟 ⥤ 𝒞} {R₂ : 𝒞 ⥤ 𝒟} (adj₂ : L₂ ⊣ R₂)
    (β : R₂ ⋙ R₁ ≅ 𝟭 𝒞) (C : 𝒞) :
    ∃ e : R₁.obj (R₂.obj (L₂.obj (L₁.obj C))) ≅ C,
      adj₁.unit.app C ≫ R₁.map (adj₂.unit.app (L₁.obj C)) ≫ e.hom = 𝟙 C := by
  let adjComp := adj₁.comp adj₂
  let adjId := Adjunction.id.ofNatIsoRight β.symm
  let α := adjComp.leftAdjointUniq adjId
  let e : R₁.obj (R₂.obj (L₂.obj (L₁.obj C))) ≅ C :=
    (R₂ ⋙ R₁).mapIso (α.app C) ≪≫ β.app C
  refine ⟨e, ?_⟩
  have hu := Adjunction.unit_leftAdjointUniq_hom_app adjComp adjId C
  calc adj₁.unit.app C ≫ R₁.map (adj₂.unit.app (L₁.obj C)) ≫ e.hom
      = (adjComp.unit.app C ≫ (R₂ ⋙ R₁).map (α.hom.app C)) ≫ β.hom.app C := by
        simp [adjComp, e, Category.assoc]
    _ = adjId.unit.app C ≫ β.hom.app C := by rw [hu]
    _ = 𝟙 C := by simp [adjId]

/-- The cokernel of the adjunction unit for the trivial double cover `Spec (A × A) ⟶ Spec A`
is isomorphic to the sheaf itself. -/
theorem nonempty_cokernel_unit_prod_iso (Λ : Type) [Ring Λ] {A : Type} [CommRing A]
    (C : EtaleModules.{0, 0} Λ (Spec (.of A))) :
    Nonempty (Limits.cokernel
        ((etaleModuleInverseImageAdj.{0, 0} Λ
          (Spec.map (CommRingCat.ofHom (algebraMap A (A × A))))).unit.app C) ≅ C) := by
  let diag : Spec (.of (A × A)) ⟶ Spec (.of A) :=
    Spec.map (CommRingCat.ofHom (algebraMap A (A × A)))
  let i₀ : Spec (.of A) ⟶ Spec (.of (A × A)) :=
    Spec.map (CommRingCat.ofHom (RingHom.fst A A))
  let i₁ : Spec (.of A) ⟶ Spec (.of (A × A)) :=
    Spec.map (CommRingCat.ofHom (RingHom.snd A A))
  have hi₀ : i₀ ≫ diag = 𝟙 (Spec (.of A)) := by
    rw [← Spec.map_comp, ← Spec.map_id]
    rfl
  have hi₁ : i₁ ≫ diag = 𝟙 (Spec (.of A)) := by
    rw [← Spec.map_comp, ← Spec.map_id]
    rfl
  have hsurj0 : Function.Surjective (RingHom.fst A A) := fun a => ⟨(a, 0), rfl⟩
  have hsurj1 : Function.Surjective (RingHom.snd A A) := fun a => ⟨(0, a), rfl⟩
  have : IsClosedImmersion i₀ := IsClosedImmersion.spec_of_surjective _ hsurj0
  have : IsClosedImmersion i₁ := IsClosedImmersion.spec_of_surjective _ hsurj1
  have : IsOpenImmersion i₀ := by
    rw [isOpenImmersion_SpecMap_iff_of_surjective (CommRingCat.ofHom (RingHom.fst A A)) hsurj0]
    refine ⟨((0, 1) : A × A), by simp [IsIdempotentElem], ?_⟩
    ext ⟨a, b⟩
    simp only [RingHom.mem_ker, Ideal.mem_span_singleton]
    constructor
    · rintro rfl
      exact ⟨(0, b), by ext <;> simp⟩
    · rintro ⟨⟨x, y⟩, h⟩
      simpa using congrArg Prod.fst h
  have : IsOpenImmersion i₁ := by
    rw [isOpenImmersion_SpecMap_iff_of_surjective (CommRingCat.ofHom (RingHom.snd A A)) hsurj1]
    refine ⟨((1, 0) : A × A), by simp [IsIdempotentElem], ?_⟩
    ext ⟨a, b⟩
    simp only [RingHom.mem_ker, Ideal.mem_span_singleton]
    constructor
    · rintro rfl
      exact ⟨(a, 0), by ext <;> simp⟩
    · rintro ⟨⟨x, y⟩, h⟩
      simpa using congrArg Prod.snd h
  have hrange0 : ∀ p : Spec (.of (A × A)), p ∈ Set.range i₀.base ↔ ((0, 1) : A × A) ∈ p.asIdeal := by
    intro p
    constructor
    · rintro ⟨q, rfl⟩
      change (RingHom.fst A A) (0, 1) ∈ q.asIdeal
      simp
    · intro hp
      let I : Ideal A :=
        { carrier := {a : A | (a, (0 : A)) ∈ p.asIdeal}
          add_mem' := fun {a b} ha hb => by
            show (a + b, (0 : A)) ∈ p.asIdeal
            simpa using p.asIdeal.add_mem ha hb
          zero_mem' := p.asIdeal.zero_mem
          smul_mem' := fun c {a} ha => by
            show (c * a, (0 : A)) ∈ p.asIdeal
            simpa using p.asIdeal.mul_mem_left (c, 0) ha }
      have hIprime : I.IsPrime := by
        refine ⟨?_, fun {a b} hab => ?_⟩
        · intro htop
          have h10 : ((1 : A), (0 : A)) ∈ p.asIdeal := by
            show (1 : A) ∈ I
            rw [htop]; trivial
          have h1 : (1 : A × A) ∈ p.asIdeal := by
            change ((1 : A), (1 : A)) ∈ p.asIdeal
            simpa using p.asIdeal.add_mem h10 hp
          exact p.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
        · have hab' : (a * b, (0 : A)) ∈ p.asIdeal := hab
          have hmul : ((a, (0 : A)) * (b, (0 : A))) ∈ p.asIdeal := by simpa using hab'
          exact p.isPrime.mem_or_mem hmul
      refine ⟨⟨I, hIprime⟩, ?_⟩
      apply PrimeSpectrum.ext
      ext ⟨a, b⟩
      change (a, (0 : A)) ∈ p.asIdeal ↔ (a, b) ∈ p.asIdeal
      have h0b : ((0 : A), b) ∈ p.asIdeal := by
        simpa using p.asIdeal.mul_mem_left ((0 : A), b) hp
      constructor
      · intro ha
        simpa using p.asIdeal.add_mem ha h0b
      · intro hab
        simpa using p.asIdeal.sub_mem hab h0b
  have hrange1 : ∀ p : Spec (.of (A × A)), p ∈ Set.range i₁.base ↔ ((1, 0) : A × A) ∈ p.asIdeal := by
    intro p
    constructor
    · rintro ⟨q, rfl⟩
      change (RingHom.snd A A) (1, 0) ∈ q.asIdeal
      simp
    · intro hp
      let I : Ideal A :=
        { carrier := {b : A | ((0 : A), b) ∈ p.asIdeal}
          add_mem' := fun {a b} ha hb => by
            show ((0 : A), a + b) ∈ p.asIdeal
            simpa using p.asIdeal.add_mem ha hb
          zero_mem' := p.asIdeal.zero_mem
          smul_mem' := fun c {b} hb => by
            show ((0 : A), c * b) ∈ p.asIdeal
            simpa using p.asIdeal.mul_mem_left (0, c) hb }
      have hIprime : I.IsPrime := by
        refine ⟨?_, fun {a b} hab => ?_⟩
        · intro htop
          have h01 : ((0 : A), (1 : A)) ∈ p.asIdeal := by
            show (1 : A) ∈ I
            rw [htop]; trivial
          have h1 : (1 : A × A) ∈ p.asIdeal := by
            change ((1 : A), (1 : A)) ∈ p.asIdeal
            simpa using p.asIdeal.add_mem hp h01
          exact p.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
        · have hab' : ((0 : A), a * b) ∈ p.asIdeal := hab
          have hmul : (((0 : A), a) * ((0 : A), b)) ∈ p.asIdeal := by simpa using hab'
          exact p.isPrime.mem_or_mem hmul
      refine ⟨⟨I, hIprime⟩, ?_⟩
      apply PrimeSpectrum.ext
      ext ⟨a, b⟩
      change ((0 : A), b) ∈ p.asIdeal ↔ (a, b) ∈ p.asIdeal
      have ha0 : (a, (0 : A)) ∈ p.asIdeal := by
        simpa using p.asIdeal.mul_mem_left (a, (0 : A)) hp
      constructor
      · intro hb
        simpa using p.asIdeal.add_mem ha0 hb
      · intro hab
        simpa using p.asIdeal.sub_mem hab ha0
  have hrange : Set.range i₁.base = (Set.range i₀.base)ᶜ := by
    ext p
    simp only [Set.mem_compl_iff, hrange0, hrange1]
    constructor
    · intro h10 h01
      have h1 : (1 : A × A) ∈ p.asIdeal := by
        change ((1 : A), (1 : A)) ∈ p.asIdeal
        simpa using p.asIdeal.add_mem h10 h01
      exact p.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
    · intro h01
      have h0 : ((1, 0) : A × A) * (0, 1) ∈ p.asIdeal := by
        have : ((1, 0) : A × A) * (0, 1) = 0 := by ext <;> simp
        rw [this]
        exact p.asIdeal.zero_mem
      exact (p.isPrime.mem_or_mem h0).resolve_right h01
  have hrange' : Set.range i₀.base = (Set.range i₁.base)ᶜ := by
    rw [hrange, compl_compl]
  -- Decompose `F = diag⁻¹ C` as `(i₀)_* (i₀)⁻¹ F ⊞ (i₁)_* (i₁)⁻¹ F`.
  let L₀ := etaleModuleInverseImage.{0, 0} Λ i₀
  let L₁ := etaleModuleInverseImage.{0, 0} Λ i₁
  let I₀ := etaleModuleDirectImage.{0, 0} Λ i₀
  let I₁ := etaleModuleDirectImage.{0, 0} Λ i₁
  let D := etaleModuleDirectImage.{0, 0} Λ diag
  let F := (etaleModuleInverseImage.{0, 0} Λ diag).obj C
  have := etaleModuleInverseImage_preservesFiniteLimits.{0, 0} Λ i₀
  have := etaleModuleInverseImage_preservesFiniteLimits.{0, 0} Λ i₁
  have : PreservesLimits D := (etaleModuleInverseImageAdj.{0, 0} Λ diag).rightAdjoint_preservesLimits
  have : L₀.Additive := Functor.additive_of_preserves_binary_products L₀
  have : L₁.Additive := Functor.additive_of_preserves_binary_products L₁
  have : D.Additive := Functor.additive_of_preserves_binary_products D
  let γ : F ⟶ I₀.obj (L₀.obj F) ⊞ I₁.obj (L₁.obj F) :=
    Limits.biprod.lift
      ((etaleModuleInverseImageAdj.{0, 0} Λ i₀).unit.app F)
      ((etaleModuleInverseImageAdj.{0, 0} Λ i₁).unit.app F)
  have hz1 : IsZero (L₀.obj (I₁.obj (L₁.obj F))) :=
    IsZero.of_iso (isZero_etaleModuleRestriction_etaleModuleDirectImage Λ i₁ i₀ hrange' (L₁.obj F))
      ((etaleModuleInverseImageRestrictionIso.{0, 0} Λ i₀).app _)
  have hz0 : IsZero (L₁.obj (I₀.obj (L₀.obj F))) :=
    IsZero.of_iso (isZero_etaleModuleRestriction_etaleModuleDirectImage Λ i₀ i₁ hrange (L₀.obj F))
      ((etaleModuleInverseImageRestrictionIso.{0, 0} Λ i₁).app _)
  have hIso0 : IsIso (L₀.map γ) := by
    have hfst : IsIso (L₀.map (Limits.biprod.fst (X := I₀.obj (L₀.obj F)) (Y := I₁.obj (L₁.obj F)))) :=
      ⟨⟨L₀.map Limits.biprod.inl, by
          have hz : L₀.map (Limits.biprod.snd (X := I₀.obj (L₀.obj F)) (Y := I₁.obj (L₁.obj F))) = 0 :=
            hz1.eq_of_tgt _ _
          calc L₀.map Limits.biprod.fst ≫ L₀.map Limits.biprod.inl
              = L₀.map Limits.biprod.fst ≫ L₀.map Limits.biprod.inl + 0 := (add_zero _).symm
            _ = L₀.map Limits.biprod.fst ≫ L₀.map Limits.biprod.inl +
                  L₀.map Limits.biprod.snd ≫ L₀.map Limits.biprod.inr := by rw [hz, Limits.zero_comp]
            _ = L₀.map (Limits.biprod.fst ≫ Limits.biprod.inl +
                  Limits.biprod.snd ≫ Limits.biprod.inr) := by
                  rw [← L₀.map_comp, ← L₀.map_comp, ← L₀.map_add]
            _ = L₀.map (𝟙 _) := by rw [Limits.biprod.total]
            _ = 𝟙 _ := L₀.map_id _,
        by rw [← L₀.map_comp, Limits.biprod.inl_fst, L₀.map_id]⟩⟩
    have hcomp : IsIso (L₀.map γ ≫
        L₀.map (Limits.biprod.fst (X := I₀.obj (L₀.obj F)) (Y := I₁.obj (L₁.obj F)))) := by
      rw [← L₀.map_comp, Limits.biprod.lift_fst]
      exact isIso_etaleModuleInverseImage_map_unit.{0, 0} Λ i₀ F
    exact IsIso.of_isIso_comp_right (L₀.map γ) (L₀.map Limits.biprod.fst)
  have hIso1 : IsIso (L₁.map γ) := by
    have hsnd : IsIso (L₁.map (Limits.biprod.snd (X := I₀.obj (L₀.obj F)) (Y := I₁.obj (L₁.obj F)))) :=
      ⟨⟨L₁.map Limits.biprod.inr, by
          have hz : L₁.map (Limits.biprod.fst (X := I₀.obj (L₀.obj F)) (Y := I₁.obj (L₁.obj F))) = 0 :=
            hz0.eq_of_tgt _ _
          calc L₁.map Limits.biprod.snd ≫ L₁.map Limits.biprod.inr
              = 0 + L₁.map Limits.biprod.snd ≫ L₁.map Limits.biprod.inr := (zero_add _).symm
            _ = L₁.map Limits.biprod.fst ≫ L₁.map Limits.biprod.inl +
                  L₁.map Limits.biprod.snd ≫ L₁.map Limits.biprod.inr := by rw [hz, Limits.zero_comp]
            _ = L₁.map (Limits.biprod.fst ≫ Limits.biprod.inl +
                  Limits.biprod.snd ≫ Limits.biprod.inr) := by
                  rw [← L₁.map_comp, ← L₁.map_comp, ← L₁.map_add]
            _ = L₁.map (𝟙 _) := by rw [Limits.biprod.total]
            _ = 𝟙 _ := L₁.map_id _,
        by rw [← L₁.map_comp, Limits.biprod.inr_snd, L₁.map_id]⟩⟩
    have hcomp : IsIso (L₁.map γ ≫
        L₁.map (Limits.biprod.snd (X := I₀.obj (L₀.obj F)) (Y := I₁.obj (L₁.obj F)))) := by
      rw [← L₁.map_comp, Limits.biprod.lift_snd]
      exact isIso_etaleModuleInverseImage_map_unit.{0, 0} Λ i₁ F
    exact IsIso.of_isIso_comp_right (L₁.map γ) (L₁.map Limits.biprod.snd)
  have : IsIso γ := isIso_of_isIso_etaleModuleInverseImage Λ i₀ i₁ hrange γ
  -- Push forward by `diag_*` and identify each summand with `C` compatibly with the unit.
  obtain ⟨e₀, he₀⟩ := exists_adj_comp_unit_iso
    (etaleModuleInverseImageAdj.{0, 0} Λ diag) (etaleModuleInverseImageAdj.{0, 0} Λ i₀)
    (directImageSectionIso Λ i₀ diag hi₀) C
  obtain ⟨e₁, he₁⟩ := exists_adj_comp_unit_iso
    (etaleModuleInverseImageAdj.{0, 0} Λ diag) (etaleModuleInverseImageAdj.{0, 0} Λ i₁)
    (directImageSectionIso Λ i₁ diag hi₁) C
  let eBiprod : D.obj (I₀.obj (L₀.obj F) ⊞ I₁.obj (L₁.obj F)) ≅
      D.obj (I₀.obj (L₀.obj F)) ⊞ D.obj (I₁.obj (L₁.obj F)) :=
    { hom := Limits.biprod.lift (D.map Limits.biprod.fst) (D.map Limits.biprod.snd)
      inv := Limits.biprod.desc (D.map Limits.biprod.inl) (D.map Limits.biprod.inr)
      hom_inv_id := by
        rw [Limits.biprod.lift_desc, ← D.map_comp, ← D.map_comp, ← D.map_add,
          Limits.biprod.total, D.map_id]
      inv_hom_id := by
        apply Limits.biprod.hom_ext'
        · apply Limits.biprod.hom_ext <;>
            simp [← D.map_comp, D.map_id, D.map_zero]
        · apply Limits.biprod.hom_ext <;>
            simp [← D.map_comp, D.map_id, D.map_zero] }
  let eTot : D.obj F ≅ C ⊞ C :=
    D.mapIso (asIso γ) ≪≫ eBiprod ≪≫ Limits.biprod.mapIso e₀ e₁
  have hunit : (etaleModuleInverseImageAdj.{0, 0} Λ diag).unit.app C ≫ eTot.hom =
      Limits.biprod.lift (𝟙 C) (𝟙 C) := by
    apply Limits.biprod.hom_ext
    · simp only [eTot, Iso.trans_hom, Functor.mapIso_hom, asIso_hom, eBiprod,
        Limits.biprod.mapIso_hom, Category.assoc, Limits.biprod.map_fst,
        Limits.biprod.lift_fst_assoc, Limits.biprod.lift_fst]
      rw [← D.map_comp_assoc, Limits.biprod.lift_fst]
      exact he₀
    · simp only [eTot, Iso.trans_hom, Functor.mapIso_hom, asIso_hom, eBiprod,
        Limits.biprod.mapIso_hom, Category.assoc, Limits.biprod.map_snd,
        Limits.biprod.lift_snd_assoc, Limits.biprod.lift_snd]
      rw [← D.map_comp_assoc, Limits.biprod.lift_snd]
      exact he₁
  let eCok1 : Limits.cokernel ((etaleModuleInverseImageAdj.{0, 0} Λ diag).unit.app C) ≅
      Limits.cokernel (Limits.biprod.lift (𝟙 C) (𝟙 C)) :=
    Limits.cokernel.mapIso _ _ (Iso.refl C) eTot (by simpa using hunit)
  let eCok2 : Limits.cokernel (Limits.biprod.lift (𝟙 C) (𝟙 C)) ≅ C :=
    cokernelIsoOfSplit
      (Limits.biprod.lift (𝟙 C) (𝟙 C))
      (Limits.biprod.desc (𝟙 C) (-𝟙 C))
      Limits.biprod.snd
      Limits.biprod.inl
      (by simp [Limits.biprod.lift_desc])
      (by simp)
      (by
        apply Limits.biprod.hom_ext'
        · apply Limits.biprod.hom_ext <;> simp [Preadditive.comp_add]
        · apply Limits.biprod.hom_ext <;> simp [Preadditive.comp_add, Preadditive.add_comp])
  exact ⟨eCok1 ≪≫ eCok2⟩

/-- **Split-cover case**: when the Artin–Schreier character `χ` is trivial,
`levelModule (asCharZ3 g x p₀) _ 1` is also isomorphic to `asSheafModN 3 g` (both are constant). -/
theorem nonempty_lisseEtaleSheaf_asCharZ3_iso_asSheafModN_of_trivial
    (B : BigEtaleSite.{0}) {A : Type} [CommRing A] [Algebra (ZMod 2) A]
    [ConnectedSpace (Spec (.of A))]
    (hX : schemeSizeBelow B.cutoff (Spec (.of A)))
    (g : A) (x : GeometricPoint (Spec (.of A)))
    (p₀ : (finiteEtaleFiberFunctor x).obj (Stacks.ArtinSchreier.cover (ZMod 2) A g))
    (htriv : ∀ σ : EtaleFundamentalGroup (Spec (.of A)) x,
      (Stacks.ArtinSchreier.torsorCover (ZMod 2) A g).character x p₀ σ = 1) :
    haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    Nonempty ((lisseEtaleSheaf B ⟨Spec (.of A), hX⟩ x (ZMod 3)).obj
        (levelModule (asCharZ3 g x p₀) (continuous_asCharZ3 g x p₀) 1) ≅
      asSheafModN 3 g) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let X : B.Scheme := ⟨Spec (.of A), hX⟩
  -- Step 1: `levelModule (asCharZ3 g x p₀) _ 1 ≅ trivialContinuousModule 3`.
  let M := levelModule (asCharZ3 g x p₀) (continuous_asCharZ3 g x p₀) 1
  have hM_triv : ∀ (σ : EtaleFundamentalGroup (Spec (.of A)) x) (v : M.obj.obj.obj.V),
      ((M.obj.obj.obj.ρ σ).asHom.hom v).down 0 = v.down 0 := by
    intro σ v
    change (Matrix.mulVec ((asCharZ3 g x p₀ σ).val.map (PadicInt.toZModPow 1)) v.down) 0 = _
    simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton, Matrix.map_apply, asCharZ3_apply_val, htriv σ, toAdd_one, neg_zero,
      psiZMod2_zero, map_one, one_mul]
  let eM : M ≅ trivialContinuousModule 3 :=
    { hom := finiteTypeContinuousModuleHomMk 3
        { toFun := fun v => ⟨v.down 0⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
        (fun σ v => by
          apply ULift.ext
          exact hM_triv σ v)
      inv := finiteTypeContinuousModuleHomMk 3
        { toFun := fun c => ⟨fun _ => c.down⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
        (fun σ c => by
          apply ULift.ext; funext i
          obtain rfl : i = 0 := Subsingleton.elim i 0
          exact (hM_triv σ ⟨fun _ => c.down⟩).symm)
      hom_inv_id := by
        apply finiteTypeContinuousModule_hom_ext 3
        intro v
        apply ULift.ext; funext i
        obtain rfl : i = 0 := Subsingleton.elim i 0
        rfl
      inv_hom_id := by
        apply finiteTypeContinuousModule_hom_ext 3
        intro c
        rfl }
  obtain ⟨eTriv⟩ := nonempty_lisseEtaleSheaf_trivialContinuousModule_iso B X x 3
  -- Step 2: `p₀` is fixed by `π₁`, so Galois equivalence gives a section `s : Spec A ⟶ Spec (Ring g)`.
  let T := Stacks.ArtinSchreier.torsorCover (ZMod 2) A g
  let p₀T : (finiteEtaleFiberFunctor x).obj T.cover := p₀
  have hfix : ∀ σ : EtaleFundamentalGroup (Spec (.of A)) x, σ • p₀T = p₀T := by
    intro σ
    rw [T.smul_eq_character x p₀T σ p₀T, htriv σ, toAdd_one, T.τ_zero,
      (finiteEtaleFiberFunctor x).map_id]
    rfl
  let : CategoryTheory.IsGaloisCategory (finiteEtaleFiberFunctor x) :=
    Stacks.FundamentalGroup.isGaloisCategory_finiteEtaleFiberFunctor x
  let E := AlgebraicGeometry.finiteEtaleEquivalenceOfIsGaloisCategory (Spec (.of A)) x
  let ψ : E.functor.obj (Stacks.FundamentalGroup.fEtTop (Spec (.of A))) ⟶
      E.functor.obj (Stacks.ArtinSchreier.cover (ZMod 2) A g) :=
    ObjectProperty.homMk
      { hom := FintypeCat.homMk (fun _ => p₀)
        comm := fun σ => by
          ext z
          simp only [FintypeCat.comp_apply]
          have hact := AlgebraicGeometry.finiteEtaleEquivalenceOfIsGaloisCategory_action
            (Spec (.of A)) x (Stacks.ArtinSchreier.cover (ZMod 2) A g) σ p₀
          change p₀T = _
          exact (hfix σ).symm.trans hact.symm }
  let sFE : Stacks.FundamentalGroup.fEtTop (Spec (.of A)) ⟶
      Stacks.ArtinSchreier.cover (ZMod 2) A g :=
    E.fullyFaithfulFunctor.preimage ψ
  let s : Spec (.of A) ⟶ Spec (.of (Stacks.ArtinSchreier.Ring (ZMod 2) g)) := sFE.left
  have hs : s ≫ asCoverHom g = 𝟙 (Spec (.of A)) := MorphismProperty.Over.w sFE
  let ρs : Stacks.ArtinSchreier.Ring (ZMod 2) g →+* A := (Spec.preimage s).hom
  have hρs_alg : ∀ a : A, ρs (algebraMap A (Stacks.ArtinSchreier.Ring (ZMod 2) g) a) = a := by
    intro a
    have h1 : CommRingCat.ofHom (algebraMap A (Stacks.ArtinSchreier.Ring (ZMod 2) g)) ≫
        Spec.preimage s = 𝟙 (CommRingCat.of A) := by
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_preimage, Spec.map_id]
      exact hs
    exact congrArg (fun f => f.hom a) h1
  let r : A := ρs (AdjoinRoot.root (Stacks.ArtinSchreier.poly (ZMod 2) g))
  have hr : r ^ 2 = r + g := by
    have hroot := congrArg ρs (Stacks.ArtinSchreier.root_pow_card (ZMod 2) g)
    rw [ZMod.card 2, map_pow, map_add, hρs_alg] at hroot
    exact hroot
  -- Step 3: `Ring (ZMod 2) g ≃ₐ[A] A × A`, so `asSheafModN 3 g ≅ constSheafModN 3 (Spec A)`.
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
  exact ⟨(lisseEtaleSheaf B X x (ZMod 3)).mapIso eM ≪≫ eTriv ≪≫ eProd.symm ≪≫ eTransfer.symm⟩

/-- **Level-0 identification**: for ANY `g : A`, the mod-3 lisse sheaf attached to `asCharZ3 g x p₀`
is isomorphic to `asSheafModN 3 g`. -/
theorem nonempty_lisseEtaleSheaf_asCharZ3_iso_asSheafModN
    (B : BigEtaleSite.{0}) {A : Type} [CommRing A] [Algebra (ZMod 2) A]
    [ConnectedSpace (Spec (.of A))]
    (hX : schemeSizeBelow B.cutoff (Spec (.of A)))
    (g : A) (x : GeometricPoint (Spec (.of A)))
    (p₀ : (finiteEtaleFiberFunctor x).obj (Stacks.ArtinSchreier.cover (ZMod 2) A g))
    [∀ (S T : B.Scheme) (f : T ⟶ S),
      ((AlgebraicGeometry.smallEtaleBaseChange B f).sheafPushforwardContinuous
        (ModuleCat.{1} (ZMod 3))
        (SmallEtale.topology B S.1 S.property)
        (SmallEtale.topology B T.1 T.property)).IsRightAdjoint]
    [∀ (T : B.Scheme) (V : SmallEtale B T.1 T.property),
      HasWeakSheafify ((SmallEtale.topology B T.1 T.property).over V) (ModuleCat.{1} (ZMod 3))] :
    haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    Nonempty ((lisseEtaleSheaf B ⟨Spec (.of A), hX⟩ x (ZMod 3)).obj
        (levelModule (asCharZ3 g x p₀) (continuous_asCharZ3 g x p₀) 1) ≅
      asSheafModN 3 g) := by
  by_cases hnt : ∃ σ : EtaleFundamentalGroup (Spec (.of A)) x,
      (Stacks.ArtinSchreier.torsorCover (ZMod 2) A g).character x p₀ σ ≠ 1
  · exact nonempty_lisseEtaleSheaf_asCharZ3_iso_asSheafModN_of_nontrivial B hX g x p₀ hnt
  · push Not at hnt
    exact nonempty_lisseEtaleSheaf_asCharZ3_iso_asSheafModN_of_trivial B hX g x p₀ hnt

/-- Canonical base-change homomorphism `F[x₁,…,x_D][1/G] →+* K[x₁,…,x_D][1/G_K]` for a field
extension `K / F`. -/
def baseChangePrincipalOpen (F K : Type*) [Field F] [Field K] [Algebra F K]
    (D : ℕ) (G : MvPolynomial (Fin D) F) :
    ChowlaDraft.PrincipalOpenRing F D G →+*
      ChowlaDraft.PrincipalOpenRing K D (MvPolynomial.map (algebraMap F K) G) :=
  IsLocalization.Away.lift G
    (g := (algebraMap (MvPolynomial (Fin D) K)
      (ChowlaDraft.PrincipalOpenRing K D (MvPolynomial.map (algebraMap F K) G))).comp
      (MvPolynomial.map (algebraMap F K)))
    (by
      change IsUnit (algebraMap (MvPolynomial (Fin D) K)
        (ChowlaDraft.PrincipalOpenRing K D (MvPolynomial.map (algebraMap F K) G))
        (MvPolynomial.map (algebraMap F K) G))
      exact IsLocalization.Away.algebraMap_isUnit _)

@[simp]
lemma baseChangePrincipalOpen_algebraMap (F K : Type*) [Field F] [Field K] [Algebra F K]
    (D : ℕ) (G : MvPolynomial (Fin D) F) (P : MvPolynomial (Fin D) F) :
    baseChangePrincipalOpen F K D G
      (algebraMap (MvPolynomial (Fin D) F) (ChowlaDraft.PrincipalOpenRing F D G) P) =
      algebraMap (MvPolynomial (Fin D) K)
        (ChowlaDraft.PrincipalOpenRing K D (MvPolynomial.map (algebraMap F K) G))
        (MvPolynomial.map (algebraMap F K) P) :=
  IsLocalization.Away.lift_eq G _ P

/-- Base change of the principal open `Spec F[v][1/G]` to `K` is `Spec K[v][1/G_K]`,
compatibly with `baseChangePrincipalOpen F K D G`. -/
theorem exists_isIso_baseChange_principalOpen (F K : Type) [Field F] [Field K] [Algebra F K]
    (D : ℕ) (G : MvPolynomial (Fin D) F) :
    ∃ σ : Spec (.of (ChowlaDraft.PrincipalOpenRing K D (MvPolynomial.map (algebraMap F K) G))) ⟶
        pullback (ChowlaDraft.specStructureMap F (ChowlaDraft.PrincipalOpenRing F D G))
          (Stacks.Frobenius.specAlgebraMap F K),
      IsIso σ ∧
      σ ≫ pullback.snd _ _ = ChowlaDraft.specStructureMap K
        (ChowlaDraft.PrincipalOpenRing K D (MvPolynomial.map (algebraMap F K) G)) ∧
      σ ≫ pullback.fst _ _ = Spec.map (CommRingCat.ofHom (baseChangePrincipalOpen F K D G)) := by
  classical
  let G' := MvPolynomial.map (algebraMap F K) G
  let e2 := MvPolynomial.algebraTensorAlgEquiv F K (σ := Fin D)
  let e1 := IsLocalization.Away.tensorProductEquivTMulRight F K G
    (ChowlaDraft.PrincipalOpenRing F D G)
  have he2 : e2 ((1 : K) ⊗ₜ[F] G) = G' := by simp [e2, G']
  let ε2 : Localization.Away ((1 : K) ⊗ₜ[F] G) ≃+* ChowlaDraft.PrincipalOpenRing K D G' :=
    IsLocalization.ringEquivOfRingEquiv (M := Submonoid.powers ((1 : K) ⊗ₜ[F] G))
      (T := Submonoid.powers G') (Localization.Away ((1 : K) ⊗ₜ[F] G))
      (ChowlaDraft.PrincipalOpenRing K D G') e2.toRingEquiv (by
        rw [← he2]
        exact Submonoid.map_powers e2.toRingEquiv.toMonoidHom _)
  let eps : K ⊗[F] ChowlaDraft.PrincipalOpenRing F D G ≃+* ChowlaDraft.PrincipalOpenRing K D G' :=
    e1.toRingEquiv.trans ε2
  have hεa : ∀ a : MvPolynomial (Fin D) F,
      eps ((1 : K) ⊗ₜ[F] algebraMap _ (ChowlaDraft.PrincipalOpenRing F D G) a) =
        algebraMap _ _ (MvPolynomial.map (algebraMap F K) a) := by
    intro a
    simp [eps, ε2, e1, e2]
  have hepsc : ∀ c : K,
      eps (c ⊗ₜ[F] 1) = algebraMap K (ChowlaDraft.PrincipalOpenRing K D G') c := by
    intro c
    have h2 := IsLocalization.Away.tensorProductEquivTMulRight_tmul (R := F) (S := K) (g := G)
      (B := ChowlaDraft.PrincipalOpenRing F D G) (x := c) (a := (1 : MvPolynomial (Fin D) F))
    rw [map_one] at h2
    show ε2 (e1 (c ⊗ₜ[F] 1)) = _
    rw [h2]
    refine (IsLocalization.ringEquivOfRingEquiv_eq (S := Localization.Away ((1 : K) ⊗ₜ[F] G))
      (Q := ChowlaDraft.PrincipalOpenRing K D G') (j := e2.toRingEquiv) _ _).trans ?_
    have h3 : e2 (c ⊗ₜ[F] (1 : MvPolynomial (Fin D) F)) =
        algebraMap K (MvPolynomial (Fin D) K) c := by
      simp [e2, MvPolynomial.smul_eq_C_mul]
    change algebraMap (MvPolynomial (Fin D) K) (ChowlaDraft.PrincipalOpenRing K D G')
      (e2 (c ⊗ₜ[F] 1)) = _
    rw [h3, ← IsScalarTower.algebraMap_apply]
  let φ : ChowlaDraft.PrincipalOpenRing F D G →+* ChowlaDraft.PrincipalOpenRing K D G' :=
    eps.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom
  have hφ_eq : φ = baseChangePrincipalOpen F K D G := by
    apply IsLocalization.ringHom_ext (Submonoid.powers G)
    exact RingHom.ext fun a => (hεa a).trans (baseChangePrincipalOpen_algebraMap F K D G a).symm
  have hP : IsPushout (CommRingCat.ofHom (algebraMap F (ChowlaDraft.PrincipalOpenRing F D G)))
      (CommRingCat.ofHom (algebraMap F K))
      (CommRingCat.ofHom (baseChangePrincipalOpen F K D G))
      (CommRingCat.ofHom (algebraMap K (ChowlaDraft.PrincipalOpenRing K D G'))) := by
    rw [← hφ_eq]
    refine (CommRingCat.isPushout_tensorProduct F K
      (ChowlaDraft.PrincipalOpenRing F D G)).flip.of_iso
      (Iso.refl _) (Iso.refl _) (Iso.refl _) eps.toCommRingCatIso (by simp) (by simp) ?_ ?_
    · refine CommRingCat.hom_ext (RingHom.ext fun c => ?_)
      simp [φ]
    · refine CommRingCat.hom_ext (RingHom.ext fun c => ?_)
      simpa using hepsc c
  have hpb := isPullback_SpecMap_of_isPushout _ _ _ _ hP
  exact ⟨hpb.isoPullback.hom, inferInstance, hpb.isoPullback_hom_snd, hpb.isoPullback_hom_fst⟩

/-- Invariance of `compactlySupportedCohomologyGroup` under a scheme isomorphism over `Spec k`
and change of compactification, for finite coefficient ring `ZMod N`. -/
theorem nonempty_compactlySupportedCohomologyGroup_iso_of_iso {k : Type} [Field k]
    (N : ℕ) [NeZero N] {X₁ X₂ : Scheme.{0}}
    (σ : X₂ ⟶ X₁) [IsIso σ] (f₁ : X₁ ⟶ Spec (.of k)) (f₂ : X₂ ⟶ Spec (.of k))
    [LocallyOfFiniteType f₁] [QuasiCompact f₁] [IsSeparated f₁]
    [LocallyOfFiniteType f₂] [QuasiCompact f₂] [IsSeparated f₂]
    (hσ : σ ≫ f₁ = f₂)
    (j₁ : CompactificationOf (Over.mk f₁)) (j₂ : CompactificationOf (Over.mk f₂))
    (F₁ : EtaleModules.{0, 0} (ZMod N) X₁) (F₂ : EtaleModules.{0, 0} (ZMod N) X₂)
    (eF : (etaleModuleInverseImage.{0, 0} (ZMod N) σ).obj F₁ ≅ F₂) (i : ℤ) :
    Nonempty ((compactlySupportedCohomologyGroup k f₁ j₁ (ZMod N) i).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj F₁) ≅
      (compactlySupportedCohomologyGroup k f₂ j₂ (ZMod N) i).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj F₂)) := by
  have sq : IsPullback σ f₂ f₁ (𝟙 (Spec (.of k))) :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, hσ]⟩
  let K₁ := (DerivedCategory.Plus.singleFunctor (EtaleModules.{0, 0} (ZMod N) X₁) 0).obj F₁
  have hK₁ : isTorsionPlus.{0, 0} (ZMod N) X₁ K₁ := isTorsionPlus_of_finite (ZMod N) X₁ K₁
  let eId : (etaleModuleDerivedInverseImagePlus.{0, 0} (ZMod N) (𝟙 (Spec (.of k)))).obj
        ((derivedLowerShriek.{0, 0} f₁ j₁ (ZMod N)).obj K₁) ≅
      (derivedLowerShriek.{0, 0} f₁ j₁ (ZMod N)).obj K₁ :=
    (Stacks.DerivedFunctor.mapDerivedCategoryPlusNatIso
      (etaleModuleInverseImageIdIso.{0, 0} (ZMod N) (Spec (.of k)))).app _
      ≪≫ (Functor.mapDerivedCategoryPlusIdIso).app _
  let e1 := ((etaleModuleDerivedGlobalSections.{0, 0} (ZMod N) (Spec (.of k)) ⋙
      DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} (ZMod N)) i).mapIso eId.symm) ≪≫
    compactlySupportedCohomologyGroupBaseChangeIso (ZMod N) sq j₁ K₁ hK₁ i
  let K₂ := (etaleModuleDerivedInverseImagePlus.{0, 0} (ZMod N) σ).obj K₁
  have hK₂ : isTorsionPlus.{0, 0} (ZMod N) X₂ K₂ := isTorsionPlus_of_finite (ZMod N) X₂ K₂
  let e2 := ((etaleModuleDerivedGlobalSections.{0, 0} (ZMod N) (Spec (.of k)) ⋙
      DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} (ZMod N)) i).mapIso
    ((derivedLowerShriekCompactificationIso f₂ (j₁.baseChange sq) j₂ (ZMod N)).app ⟨K₂, hK₂⟩))
  have := etaleModuleInverseImage_preservesFiniteLimits.{0, 0} (ZMod N) σ
  have := etaleModuleInverseImage_preservesFiniteColimits.{0, 0} (ZMod N) σ
  let eSingle : K₂ ≅ (DerivedCategory.Plus.singleFunctor _ 0).obj F₂ :=
    (etaleModuleInverseImage.{0, 0} (ZMod N) σ).mapDerivedCategoryPlusObjSingleIso F₁ ≪≫
    (DerivedCategory.Plus.singleFunctor _ 0).mapIso eF
  let e3 := (compactlySupportedCohomologyGroup k f₂ j₂ (ZMod N) i).mapIso eSingle
  exact ⟨e1 ≪≫ e2 ≪≫ e3⟩

/-- `H^i_c(X_k̄, M)` computed via `compactSupportFrobeniusCohomology` equals `H^i_c` via
`compactlySupportedCohomologyGroup` of `M|_{X_k̄}`. -/
theorem nonempty_homology_compactSupportFrobeniusCohomology_single_iso
    (Λ : Type) [CommRing Λ] {k : Type} [Field k] [Fintype k] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
    (j : CompactificationOf (Over.mk f)) (kbar : Type) [Field kbar] [Algebra k kbar]
    (M : EtaleModules.{0, 0} Λ X) (i : ℤ) :
    Nonempty ((DerivedCategory.homologyFunctor (ModuleCat.{1} Λ) i).obj
      (DerivedCategory.Plus.ι.obj (compactSupportFrobeniusCohomology.{0, 0} Λ f j kbar
        ⟨(CochainComplex.singleFunctor _ 0).obj M, CochainComplex.plus_singleFunctor_obj M⟩)) ≅
      (compactlySupportedCohomologyGroup kbar (pullback.snd f (Stacks.Frobenius.specAlgebraMap k kbar))
        (compactificationFieldBaseChange f j kbar) Λ i).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj
          ((etaleModuleInverseImage.{0, 0} Λ
            (pullback.fst f (Stacks.Frobenius.specAlgebraMap k kbar))).obj M))) := by
  refine ⟨(DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} Λ) i).mapIso ?_⟩
  exact (compactSupportFrobeniusCohomologyIso.{0, 0} Λ f j kbar _).symm ≪≫
    (geometricCompactSupportCohomology.{0, 0} f j kbar Λ).mapIso
      (fieldBaseChangeRestrictionSingleIso (Over.mk f) kbar M)

private lemma finite_support_finrank_of_isPerfect {R : Type} [Ring R] [Nontrivial R]
    (K : DerivedCategory (ModuleCat.{1} R)) (hK : StacksDraft.Perfect.IsPerfect K)
    (H : ℤ → ModuleCat.{1} R)
    (hH : ∀ i : ℤ, Nonempty ((DerivedCategory.homologyFunctor (ModuleCat.{1} R) i).obj K ≅ H i)) :
    Set.Finite (Function.support fun i : ℤ => Module.finrank R (H i)) := by
  obtain ⟨P, a, b, hGE, hLE, _, _, ⟨e⟩⟩ := hK
  refine (Set.finite_Icc a b).subset fun i hi => ?_
  by_contra hmem
  apply hi
  have hzeroX : IsZero (P.X i) := by
    simp only [Set.mem_Icc, not_and_or, not_le] at hmem
    rcases hmem with hlt | hgt
    · exact P.isZero_of_isStrictlyGE a i hlt
    · exact P.isZero_of_isStrictlyLE b i hgt
  have hzeroP : IsZero (P.homology i) :=
    ShortComplex.isZero_homology_of_isZero_X₂ (S := P.sc i) hzeroX
  obtain ⟨eH⟩ := hH i
  have hzeroH : IsZero (H i) :=
    IsZero.of_iso hzeroP
      (eH.symm ≪≫ (DerivedCategory.homologyFunctor (ModuleCat.{1} R) i).mapIso e ≪≫
        (DerivedCategory.homologyFunctorFactors (ModuleCat.{1} R) i).app P)
  have : Subsingleton (H i) := by
    refine ⟨fun x y => ?_⟩
    have hid0 : 𝟙 (H i) = 0 := hzeroH.eq_of_src _ _
    have hx : x = 0 := by
      have := ConcreteCategory.congr_hom hid0 x
      simpa using this
    have hy : y = 0 := by
      have := ConcreteCategory.congr_hom hid0 y
      simpa using this
    rw [hx, hy]
  exact Module.finrank_zero_of_subsingleton

private lemma asCharQ3_levelZero_data
    {F : Type} [Field F] [Fintype F] [CharP F 2] {a : ℕ} (hcard : Fintype.card F = 2 ^ a)
    {D : ℕ} (G : MvPolynomial (Fin D) F) (hG : G ≠ 0)
    (g : ChowlaDraft.PrincipalOpenRing F D G)
    (B : BigEtaleSite.{0})
    (hX : B.Contains (Spec (.of (ChowlaDraft.PrincipalOpenRing F D G))))
    [∀ (n : ℕ) (S T : B.Scheme) (f : T ⟶ S),
      ((AlgebraicGeometry.smallEtaleBaseChange B f).sheafPushforwardContinuous
        (ModuleCat.{1} (ZMod (3 ^ (n + 1))))
        (SmallEtale.topology B S.1 S.property)
        (SmallEtale.topology B T.1 T.property)).IsRightAdjoint]
    [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.1 T.property),
      HasWeakSheafify ((SmallEtale.topology B T.1 T.property).over V)
        (ModuleCat.{1} (ZMod (3 ^ (n + 1))))]
    [∀ n : ℕ, HasWeakSheafify
      (SmallEtale.topology B (Spec (.of (ChowlaDraft.PrincipalOpenRing F D G))) hX)
      (ModuleCat.{1} (ZMod (3 ^ (n + 1))))]
    (x : GeometricPoint (Spec (.of (ChowlaDraft.PrincipalOpenRing F D G))))
    (p₀ : letI := algebraZMod2OfChar2 F (ChowlaDraft.PrincipalOpenRing F D G)
      (finiteEtaleFiberFunctor x).obj
        (Stacks.ArtinSchreier.cover (ZMod 2) (ChowlaDraft.PrincipalOpenRing F D G) g))
    (j : CompactificationOf (Over.mk (ChowlaDraft.specStructureMap F
      (ChowlaDraft.PrincipalOpenRing F D G)))) :
    letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    letI : ConnectedSpace (Spec (.of (ChowlaDraft.PrincipalOpenRing F D G))) :=
      ChowlaDraft.PrincipalOpenRing.connectedSpace hG
    letI : Algebra (ZMod 2) (ChowlaDraft.PrincipalOpenRing F D G) :=
      algebraZMod2OfChar2 F (ChowlaDraft.PrincipalOpenRing F D G)
    letI : CharP (AlgebraicClosure F) 2 :=
      charP_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective 2
    let S := LAdicSheaf.representationSheaf B ⟨Spec (.of _), hX⟩ x
      (asCharQ3 g x p₀) (continuous_asCharQ3 g x p₀)
    (∀ n, CategoryTheory.Abelian.PowExact 3 (n + 1)
      (LAdicSheaf.etaleLevel B ⟨Spec (.of _), hX⟩ 3 S n)) ∧
    (∀ n, StacksDraft.Perfect.IsPerfect (DerivedCategory.Plus.ι.obj
      (compactSupportFrobeniusCohomology.{0, 0} (ZMod (3 ^ (n + 1)))
        (ChowlaDraft.specStructureMap F (ChowlaDraft.PrincipalOpenRing F D G)) j
        (AlgebraicClosure F) (LAdicSheaf.levelComplex B ⟨Spec (.of _), hX⟩ 3 S n)))) ∧
    (∀ i : ℤ, Nonempty (ChowlaDraft.LAdicSheaf.levelZeroCompactCohomology B ⟨Spec (.of _), hX⟩ 3
        (ChowlaDraft.specStructureMap F (ChowlaDraft.PrincipalOpenRing F D G)) j
        (AlgebraicClosure F) S i ≅
      asHcMod3 (AlgebraicClosure F) D
        (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) G)
        (baseChangePrincipalOpen F (AlgebraicClosure F) D G g) i)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : ConnectedSpace (Spec (.of (ChowlaDraft.PrincipalOpenRing F D G))) :=
    ChowlaDraft.PrincipalOpenRing.connectedSpace hG
  let : Algebra (ZMod 2) (ChowlaDraft.PrincipalOpenRing F D G) :=
    algebraZMod2OfChar2 F (ChowlaDraft.PrincipalOpenRing F D G)
  have : CharP (AlgebraicClosure F) 2 :=
    charP_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective 2
  let : Algebra (ZMod 2) (ChowlaDraft.PrincipalOpenRing (AlgebraicClosure F) D
      (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) G)) :=
    algebraZMod2OfChar2 (AlgebraicClosure F) _
  let A := ChowlaDraft.PrincipalOpenRing F D G
  let X : B.Scheme := ⟨Spec (.of A), hX⟩
  let f := ChowlaDraft.specStructureMap F A
  let kbar := AlgebraicClosure F
  let ρ₀ := asCharZ3 g x p₀
  have hρ₀ : Continuous ρ₀ := continuous_asCharZ3 g x p₀
  let ρ := asCharQ3 g x p₀
  have hρ : Continuous ρ := continuous_asCharQ3 g x p₀
  have := compactSpace_etaleFundamentalGroup X.1 x
  have := additive_canonicalFiniteLocallyConstantAbelianSheafEquivalence B X x
  have hInt : integralModel ρ hρ = ρ₀ := integralModel_map_eq_self ρ₀ hρ
  have hSheafEq : LAdicSheaf.representationSheaf B X x ρ hρ =
      representationLAdicSheaf B X x
        (canonicalFiniteLocallyConstantAbelianSheafEquivalence B X x) ρ₀ hρ₀ := by
    unfold LAdicSheaf.representationSheaf LAdicSheaf.ofRepresentation
    congr 1
  have hPow : ∀ n, CategoryTheory.Abelian.PowExact 3 (n + 1)
      (LAdicSheaf.etaleLevel B X 3 (LAdicSheaf.representationSheaf B X x ρ hρ) n) := by
    intro n
    rw [hSheafEq]
    exact powExact_etaleLevel_representationLAdicSheaf B X x ρ₀ hρ₀ n
  have hPerf : ∀ n, StacksDraft.Perfect.IsPerfect (DerivedCategory.Plus.ι.obj
      (compactSupportFrobeniusCohomology.{0, 0} (ZMod (3 ^ (n + 1))) f j kbar
        (LAdicSheaf.levelComplex B X 3 (LAdicSheaf.representationSheaf B X x ρ hρ) n))) := by
    intro n
    rw [hSheafEq]
    exact isPerfect_compactSupportFrobeniusCohomology_levelComplex_representationLAdicSheaf
      B X 3 x ρ₀ hρ₀ f j kbar 2 a hcard (by norm_num) n
  have hLevel0 : LAdicSheaf.etaleLevel B X 3 (LAdicSheaf.representationSheaf B X x ρ hρ) 0 =
      (lisseEtaleSheaf B X x (ZMod 3)).obj (levelModule ρ₀ hρ₀ 1) := by
    rw [hSheafEq]
    exact (congrArg (SmallEtale.sheafEquiv B X.1 X.2 (ModuleCat.{1} (ZMod 3))).functor.obj
      (lisseSheaf_obj_levelModule B X x ρ₀ hρ₀ 1)).symm
  obtain ⟨e₀⟩ := nonempty_lisseEtaleSheaf_asCharZ3_iso_asSheafModN B hX g x p₀
  have hM0 : Nonempty (LAdicSheaf.etaleLevel B X 3 (LAdicSheaf.representationSheaf B X x ρ hρ) 0 ≅
      asSheafModN 3 g) := by
    rw [hLevel0]
    exact ⟨e₀⟩
  obtain ⟨eL0⟩ := hM0
  obtain ⟨σ, hσ_iso, hσ₂, hσ₁⟩ := exists_isIso_baseChange_principalOpen F kbar D G
  obtain ⟨e2⟩ := nonempty_inverseImage_asSheafModN_iso 3 (baseChangePrincipalOpen F kbar D G) g
    (baseChangePrincipalOpen F kbar D G g) rfl
  let eF : (etaleModuleInverseImage.{0, 0} (ZMod 3) σ).obj
        ((etaleModuleInverseImage.{0, 0} (ZMod 3)
          (pullback.fst f (Stacks.Frobenius.specAlgebraMap F kbar))).obj
          (LAdicSheaf.etaleLevel B X 3 (LAdicSheaf.representationSheaf B X x ρ hρ) 0)) ≅
      asSheafModN 3 (baseChangePrincipalOpen F kbar D G g) :=
    ((etaleModuleInverseImageCompIso'.{0, 0} (ZMod 3) σ
      (pullback.fst f (Stacks.Frobenius.specAlgebraMap F kbar))
      (Spec.map (CommRingCat.ofHom (baseChangePrincipalOpen F kbar D G)))
      hσ₁.symm).app _).symm ≪≫
    (etaleModuleInverseImage.{0, 0} (ZMod 3)
      (Spec.map (CommRingCat.ofHom (baseChangePrincipalOpen F kbar D G)))).mapIso eL0 ≪≫ e2
  refine ⟨hPow, hPerf, fun i => ?_⟩
  obtain ⟨e1⟩ := nonempty_homology_compactSupportFrobeniusCohomology_single_iso (ZMod 3) f j kbar
    (LAdicSheaf.etaleLevel B X 3 (LAdicSheaf.representationSheaf B X x ρ hρ) 0) i
  obtain ⟨e3⟩ := nonempty_compactlySupportedCohomologyGroup_iso_of_iso (k := kbar) 3 σ
    (pullback.snd f (Stacks.Frobenius.specAlgebraMap F kbar))
    (ChowlaDraft.specStructureMap kbar (ChowlaDraft.PrincipalOpenRing kbar D
      (MvPolynomial.map (algebraMap F kbar) G))) hσ₂
    (compactificationFieldBaseChange f j kbar)
    (ChowlaDraft.principalOpenCompactification kbar D (MvPolynomial.map (algebraMap F kbar) G))
    ((etaleModuleInverseImage.{0, 0} (ZMod 3)
      (pullback.fst f (Stacks.Frobenius.specAlgebraMap F kbar))).obj
      (LAdicSheaf.etaleLevel B X 3 (LAdicSheaf.representationSheaf B X x ρ hρ) 0))
    (asSheafModN 3 (baseChangePrincipalOpen F kbar D G g)) eF i
  exact ⟨e1 ≪≫ e3⟩

/-- **Level-0 Dimension Transport**: the `ℚ_[3]`-dimension of the compactly supported cohomology
of `LAdicSheaf.representationSheaf` attached to `asCharQ3` is bounded by the `ZMod 3`-dimension
of `asHcMod3` over `AlgebraicClosure F`. -/
theorem finrank_asCohomology_le_finrank_asHcMod3
    {F : Type} [Field F] [Fintype F] [CharP F 2] {a : ℕ} (hcard : Fintype.card F = 2 ^ a)
    {D : ℕ} (G : MvPolynomial (Fin D) F) (hG : G ≠ 0)
    (g : ChowlaDraft.PrincipalOpenRing F D G)
    (B : BigEtaleSite.{0})
    (hX : B.Contains (Spec (.of (ChowlaDraft.PrincipalOpenRing F D G))))
    [∀ (n : ℕ) (S T : B.Scheme) (f : T ⟶ S),
      ((AlgebraicGeometry.smallEtaleBaseChange B f).sheafPushforwardContinuous
        (ModuleCat.{1} (ZMod (3 ^ (n + 1))))
        (SmallEtale.topology B S.1 S.property)
        (SmallEtale.topology B T.1 T.property)).IsRightAdjoint]
    [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.1 T.property),
      HasWeakSheafify ((SmallEtale.topology B T.1 T.property).over V)
        (ModuleCat.{1} (ZMod (3 ^ (n + 1))))]
    [∀ n : ℕ, HasWeakSheafify
      (SmallEtale.topology B (Spec (.of (ChowlaDraft.PrincipalOpenRing F D G))) hX)
      (ModuleCat.{1} (ZMod (3 ^ (n + 1))))]
    (x : GeometricPoint (Spec (.of (ChowlaDraft.PrincipalOpenRing F D G))))
    (p₀ : letI := algebraZMod2OfChar2 F (ChowlaDraft.PrincipalOpenRing F D G)
      (finiteEtaleFiberFunctor x).obj
        (Stacks.ArtinSchreier.cover (ZMod 2) (ChowlaDraft.PrincipalOpenRing F D G) g))
    (j : CompactificationOf (Over.mk (ChowlaDraft.specStructureMap F
      (ChowlaDraft.PrincipalOpenRing F D G))))
    (i : ℤ) :
    letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    letI : ConnectedSpace (Spec (.of (ChowlaDraft.PrincipalOpenRing F D G))) :=
      ChowlaDraft.PrincipalOpenRing.connectedSpace hG
    letI : Algebra (ZMod 2) (ChowlaDraft.PrincipalOpenRing F D G) :=
      algebraZMod2OfChar2 F (ChowlaDraft.PrincipalOpenRing F D G)
    letI : CharP (AlgebraicClosure F) 2 :=
      charP_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective 2
    Module.finrank ℚ_[3]
      (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B ⟨Spec (.of _), hX⟩ 3
        (ChowlaDraft.specStructureMap F (ChowlaDraft.PrincipalOpenRing F D G)) j
        (AlgebraicClosure F)
        (LAdicSheaf.representationSheaf B ⟨Spec (.of _), hX⟩ x
          (asCharQ3 g x p₀) (continuous_asCharQ3 g x p₀)) i) ≤
    Module.finrank (ZMod 3)
      (asHcMod3 (AlgebraicClosure F) D
        (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) G)
        (baseChangePrincipalOpen F (AlgebraicClosure F) D G g) i) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : ConnectedSpace (Spec (.of (ChowlaDraft.PrincipalOpenRing F D G))) :=
    ChowlaDraft.PrincipalOpenRing.connectedSpace hG
  let : Algebra (ZMod 2) (ChowlaDraft.PrincipalOpenRing F D G) :=
    algebraZMod2OfChar2 F (ChowlaDraft.PrincipalOpenRing F D G)
  have : CharP (AlgebraicClosure F) 2 :=
    charP_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective 2
  obtain ⟨hPow, hPerf, hIso⟩ := asCharQ3_levelZero_data hcard G hG g B hX x p₀ j
  have hLe := ChowlaDraft.LAdicSheaf.finrank_rationalGeometricCompactlySupportedCohomology_le
    B ⟨Spec (.of (ChowlaDraft.PrincipalOpenRing F D G)), hX⟩ 3
    (ChowlaDraft.specStructureMap F (ChowlaDraft.PrincipalOpenRing F D G)) j
    (AlgebraicClosure F) 2 a hcard
    (LAdicSheaf.representationSheaf B ⟨Spec (.of _), hX⟩ x
      (asCharQ3 g x p₀) (continuous_asCharQ3 g x p₀)) hPow hPerf i
  obtain ⟨e⟩ := hIso i
  exact hLe.trans_eq (LinearEquiv.finrank_eq e.toLinearEquiv)

end LevelZeroBridge

/-! ## §4. Master Char-2 Artin–Schreier Trace Bound -/

section TraceBound

open Classical

/-- **Master Char-2 Artin–Schreier Trace Bound**: for any finite field `F` with `|F| = 2^a`,
nonzero `G ∈ F[x₁,…,x_D]`, and `g ∈ F[x₁,…,x_D][1/G]`,
`|∑_{G(v) ≠ 0} ψ₂(g(v))| ≤ ∑ᵢ dim_{𝔽₃} Hⁱ_c(U_{G_k̄}, ℒ_g) · |F|^{i/2}`. -/
theorem abs_sum_psi2_le_sum_finrank_asHcMod3
    {F : Type} [Field F] [Fintype F] [CharP F 2] {a : ℕ} (hcard : Fintype.card F = 2 ^ a)
    {D : ℕ} (G : MvPolynomial (Fin D) F) (hG : G ≠ 0)
    (g : ChowlaDraft.PrincipalOpenRing F D G) :
    letI : CharP (AlgebraicClosure F) 2 :=
      charP_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective 2
    |((∑ v : {v : Fin D → F // MvPolynomial.eval v G ≠ 0},
        psi2 a (evalPrincipalOpen G v g) : ℤ) : ℝ)| ≤
      ∑ᶠ i : ℤ, (Module.finrank (ZMod 3)
        (asHcMod3 (AlgebraicClosure F) D
          (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) G)
          (baseChangePrincipalOpen F (AlgebraicClosure F) D G g) i) : ℝ) *
        (Fintype.card F : ℝ) ^ ((i : ℝ) / 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : ConnectedSpace (Spec (.of (ChowlaDraft.PrincipalOpenRing F D G))) :=
    ChowlaDraft.PrincipalOpenRing.connectedSpace hG
  let : Algebra (ZMod 2) (ChowlaDraft.PrincipalOpenRing F D G) :=
    algebraZMod2OfChar2 F (ChowlaDraft.PrincipalOpenRing F D G)
  have : CharP (AlgebraicClosure F) 2 :=
    charP_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective 2
  let A := ChowlaDraft.PrincipalOpenRing F D G
  have : IsDomain A := ChowlaDraft.PrincipalOpenRing.isDomain hG
  let B := AlgebraicGeometry.BigEtaleSite.containing (Spec (.of A))
  have hX : B.Contains (Spec (.of A)) := AlgebraicGeometry.BigEtaleSite.contains_containing _
  let X : B.Scheme := B.obj _ hX
  let f := ChowlaDraft.specStructureMap F A
  let j := ChowlaDraft.principalOpenCompactification F D G
  let kbar := AlgebraicClosure F
  obtain ⟨y0⟩ : Nonempty (Spec (.of A)) := (inferInstance : ConnectedSpace (Spec (.of A))).toNonempty
  let x : GeometricPoint (Spec (.of A)) := Stacks.Frobenius.geometricPointAt _ y0
  -- Choose a point `p₀` in the geometric fibre of the Artin–Schreier cover over `x`.
  have hp₀_ex : Nonempty ((finiteEtaleFiberFunctor x).obj (Stacks.ArtinSchreier.cover (ZMod 2) A g)) := by
    let : Algebra (ZMod 2) x.residueField :=
      (((Spec.preimage x.hom).hom).comp (algebraMap (ZMod 2) A)).toAlgebra
    let P : Polynomial x.residueField :=
      (Stacks.ArtinSchreier.poly (ZMod 2) g).map (Spec.preimage x.hom).hom
    have hP_deg : P.natDegree = 2 := by
      have hm := (Stacks.ArtinSchreier.monic_poly (ZMod 2) g).natDegree_map (Spec.preimage x.hom).hom
      rw [hm]
      change (Polynomial.X ^ Fintype.card (ZMod 2) - (Polynomial.X + Polynomial.C g)).natDegree = 2
      rw [ZMod.card 2, Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · simp
      · calc (Polynomial.X + Polynomial.C g : Polynomial A).natDegree ≤ max 1 0 :=
              Polynomial.natDegree_add_le _ _ |>.trans (max_le Polynomial.natDegree_X_le
                (by simp))
          _ < (Polynomial.X ^ 2 : Polynomial A).natDegree := by simp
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
  obtain ⟨p₀⟩ := hp₀_ex
  obtain ⟨ι⟩ := ChowlaDraft.nonempty_padic_ringHom_complex 3
  let ρ := asCharQ3 g x p₀
  have hρ : Continuous ρ := continuous_asCharQ3 g x p₀
  have hD : ∀ ι' : ℚ_[3] →+* ℂ,
      HasDeligneConclusions (geometricFrobeniusFamily f x) 2 ι' ρ := fun ι' =>
    hasDeligneConclusions_asCharQ3 g x p₀ (geometricFrobeniusFamily f x) ι'
  -- Step 1: Apply SumBound (`norm_sum_frobenius_le_sum_finrank`).
  have hBound := ChowlaDraft.norm_sum_frobenius_le_sum_finrank B 3 kbar 2 a hcard (by norm_num)
    X f j x ρ hρ hD ι
  -- Step 2: Evaluate the LHS as `|∑ v, psi2 a (evalPrincipalOpen G v g)|`.
  have hLHS : ‖ι (∑ᶠ (y : closedPoints (Spec (.of A))) (_ : residueDegree f y.1 = 1),
        ((ρ (geometricFrobeniusFamily f x y) : GL (Fin 1) ℚ_[3]) :
          Matrix (Fin 1) (Fin 1) ℚ_[3]) 0 0)‖ =
      |((∑ v : {v : Fin D → F // MvPolynomial.eval v G ≠ 0},
          psi2 a (evalPrincipalOpen G v g) : ℤ) : ℝ)| := by
    change ‖ι (∑ᶠ (y : closedPoints (Spec (.of (Localization.Away G))))
          (_ : residueDegree (ChowlaDraft.specStruct F (Localization.Away G)) y.1 = 1),
        ((ρ (geometricFrobeniusFamily f x y) : GL (Fin 1) ℚ_[3]) :
          Matrix (Fin 1) (Fin 1) ℚ_[3]) 0 0)‖ = _
    rw [ChowlaDraft.finsum_closedPoints_degOne_eq_sum G (fun y =>
      ((ρ (geometricFrobeniusFamily f x y) : GL (Fin 1) ℚ_[3]) :
        Matrix (Fin 1) (Fin 1) ℚ_[3]) 0 0)]
    have hsum_eq :
        (∑ v : {v : Fin D → F // MvPolynomial.eval v G ≠ 0},
          ((ρ (geometricFrobeniusFamily f x (ChowlaDraft.pointOf G v)) : GL (Fin 1) ℚ_[3]) :
            Matrix (Fin 1) (Fin 1) ℚ_[3]) 0 0) =
        ∑ v : {v : Fin D → F // MvPolynomial.eval v G ≠ 0},
          ((psi2 a (evalPrincipalOpen G v g) : ℤ) : ℚ_[3]) :=
      Finset.sum_congr rfl fun v _ =>
        asCharQ3_geometricFrobeniusFamily_apply hcard G hG g x p₀ v
    rw [hsum_eq, map_sum]
    simp only [map_intCast]
    rw [← Int.cast_sum, Complex.norm_intCast]
  -- Step 3: Compare RHS termwise via `finrank_asCohomology_le_finrank_asHcMod3` and finite support.
  rw [hLHS, ← hcard] at hBound
  refine hBound.trans ?_
  obtain ⟨_, hPerf, hIso⟩ := asCharQ3_levelZero_data hcard G hG g B hX x p₀ j
  have hsupp_dim : Set.Finite (Function.support fun i : ℤ =>
      Module.finrank (ZMod 3)
        (asHcMod3 kbar D (MvPolynomial.map (algebraMap F kbar) G)
          (baseChangePrincipalOpen F kbar D G g) i)) :=
    finite_support_finrank_of_isPerfect _ (hPerf 0) _ hIso
  have hsupp_RHS : Set.Finite (Function.support fun i : ℤ =>
      (Module.finrank (ZMod 3)
        (asHcMod3 kbar D (MvPolynomial.map (algebraMap F kbar) G)
          (baseChangePrincipalOpen F kbar D G g) i) : ℝ) *
        (Fintype.card F : ℝ) ^ ((i : ℝ) / 2)) := by
    refine hsupp_dim.subset fun i hi => ?_
    intro h0
    apply hi
    simp [h0]
  have hle_i : ∀ i : ℤ,
      (Module.finrank ℚ_[3]
        (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X 3 f j kbar
          (LAdicSheaf.representationSheaf B X x ρ hρ) i) : ℝ) *
        (Fintype.card F : ℝ) ^ ((i : ℝ) / 2) ≤
      (Module.finrank (ZMod 3)
        (asHcMod3 kbar D (MvPolynomial.map (algebraMap F kbar) G)
          (baseChangePrincipalOpen F kbar D G g) i) : ℝ) *
        (Fintype.card F : ℝ) ^ ((i : ℝ) / 2) := fun i => by
    have hrpow : 0 ≤ (Fintype.card F : ℝ) ^ ((i : ℝ) / 2) := by positivity
    have hfin := finrank_asCohomology_le_finrank_asHcMod3 hcard G hG g B hX x p₀ j i
    gcongr
  have hsupp_LHS : Set.Finite (Function.support fun i : ℤ =>
      (Module.finrank ℚ_[3]
        (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X 3 f j kbar
          (LAdicSheaf.representationSheaf B X x ρ hρ) i) : ℝ) *
        (Fintype.card F : ℝ) ^ ((i : ℝ) / 2)) := by
    refine hsupp_RHS.subset fun i hi => ?_
    intro h0
    apply hi
    have hge0 : 0 ≤ (Module.finrank ℚ_[3]
        (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X 3 f j kbar
          (LAdicSheaf.representationSheaf B X x ρ hρ) i) : ℝ) *
        (Fintype.card F : ℝ) ^ ((i : ℝ) / 2) := by positivity
    linarith [hle_i i]
  exact finsum_le_finsum hsupp_LHS hsupp_RHS hle_i

/-- **Convenient Betti-bound corollary**: if `asHcMod3` vanishes outside degrees `D` and `D + 1`
and `dim H^D_c + dim H^{D+1}_c ≤ B`, then `|∑_{G(v) ≠ 0} ψ₂(g(v))| ≤ B · |F|^{(D+1)/2}`. -/
theorem abs_sum_psi2_le_of_betti_bound
    {F : Type} [Field F] [Fintype F] [CharP F 2] {a : ℕ} (hcard : Fintype.card F = 2 ^ a)
    {D : ℕ} (G : MvPolynomial (Fin D) F) (hG : G ≠ 0)
    (g : ChowlaDraft.PrincipalOpenRing F D G) (B : ℕ)
    (hvanish : ∀ i : ℤ, i ≠ (D : ℤ) → i ≠ (D : ℤ) + 1 →
      letI : CharP (AlgebraicClosure F) 2 :=
        charP_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective 2
      Module.finrank (ZMod 3)
        (asHcMod3 (AlgebraicClosure F) D
          (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) G)
          (baseChangePrincipalOpen F (AlgebraicClosure F) D G g) i) = 0)
    (hsum : letI : CharP (AlgebraicClosure F) 2 :=
        charP_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective 2
      Module.finrank (ZMod 3)
        (asHcMod3 (AlgebraicClosure F) D
          (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) G)
          (baseChangePrincipalOpen F (AlgebraicClosure F) D G g) D) +
      Module.finrank (ZMod 3)
        (asHcMod3 (AlgebraicClosure F) D
          (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) G)
          (baseChangePrincipalOpen F (AlgebraicClosure F) D G g) ((D : ℤ) + 1)) ≤ B) :
    |((∑ v : {v : Fin D → F // MvPolynomial.eval v G ≠ 0},
        psi2 a (evalPrincipalOpen G v g) : ℤ) : ℝ)| ≤
      (B : ℝ) * (Fintype.card F : ℝ) ^ (((D : ℝ) + 1) / 2) := by
  have : CharP (AlgebraicClosure F) 2 :=
    charP_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective 2
  refine (abs_sum_psi2_le_sum_finrank_asHcMod3 hcard G hG g).trans ?_
  let β : ℤ → ℕ := fun i =>
    Module.finrank (ZMod 3)
      (asHcMod3 (AlgebraicClosure F) D
        (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) G)
        (baseChangePrincipalOpen F (AlgebraicClosure F) D G g) i)
  have hsupp : Function.support (fun i : ℤ => (β i : ℝ) * (Fintype.card F : ℝ) ^ ((i : ℝ) / 2)) ⊆
      ↑({(D : ℤ), (D : ℤ) + 1} : Finset ℤ) := by
    intro i hi
    by_contra hmem
    apply hi
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or] at hmem
    simp [β, hvanish i hmem.1 hmem.2]
  change ∑ᶠ i : ℤ, (β i : ℝ) * (Fintype.card F : ℝ) ^ ((i : ℝ) / 2) ≤ _
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_pair (by omega)]
  have hq1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := F)
  have hpow : (Fintype.card F : ℝ) ^ (((D : ℤ) : ℝ) / 2) ≤
      (Fintype.card F : ℝ) ^ (((D : ℝ) + 1) / 2) := by
    apply Real.rpow_le_rpow_of_exponent_le hq1
    push_cast
    linarith
  have hpow2 : (Fintype.card F : ℝ) ^ ((((D : ℤ) + 1 : ℤ) : ℝ) / 2) =
      (Fintype.card F : ℝ) ^ (((D : ℝ) + 1) / 2) := by
    congr 1; push_cast; ring
  calc (β D : ℝ) * (Fintype.card F : ℝ) ^ (((D : ℤ) : ℝ) / 2) +
        (β ((D : ℤ) + 1) : ℝ) * (Fintype.card F : ℝ) ^ ((((D : ℤ) + 1 : ℤ) : ℝ) / 2)
      ≤ (β D : ℝ) * (Fintype.card F : ℝ) ^ (((D : ℝ) + 1) / 2) +
        (β ((D : ℤ) + 1) : ℝ) * (Fintype.card F : ℝ) ^ (((D : ℝ) + 1) / 2) := by
        rw [hpow2]
        gcongr
    _ = ((β D + β ((D : ℤ) + 1) : ℕ) : ℝ) * (Fintype.card F : ℝ) ^ (((D : ℝ) + 1) / 2) := by
        push_cast; ring
    _ ≤ (B : ℝ) * (Fintype.card F : ℝ) ^ (((D : ℝ) + 1) / 2) := by
        gcongr

end TraceBound

end ChowlaAndTwinPrimeOverFqT
