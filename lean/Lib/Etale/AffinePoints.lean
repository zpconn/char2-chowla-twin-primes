/-
Adapted from AxiomMath/LeanEval-solutions (`stacks/LeanEval/Chowla/ChowlaDraft/Etale/`),
licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RationalPointsDegreeOne
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ArtinSchreierSheaf.Frobenius

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Closed points of degree one of an affine scheme over a finite field

For a finitely generated algebra `A` over a field `k` and the structure morphism
`specStruct k A : Spec A ⟶ Spec k`, the closed points `y` of `Spec A` with
`residueDegree (specStruct k A) y = 1` correspond to the `k`-algebra homomorphisms `A →ₐ[k] k`
(`closedPointsDegOneEquivAlgHom`), `y = ker φ`.  The residue field `κ(y)` is identified with
`k` compatibly with the evaluation `residueRingHom A y : A → κ(y)` of the Artin–Schreier
Frobenius computation.  We then specialise to `A = Localization.Away G` over
`MvPolynomial (Fin t) k`, where the degree-one closed points are the vectors `v` with
`G(v) ≠ 0`, and rewrite the sums over closed points occurring in the trace formula.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology Stacks.ArtinSchreier

universe u

namespace ChowlaDraft

section General

variable (k : Type u) [Field k] (A : Type u) [CommRing A] [Algebra k A]

/-- The structure morphism `Spec A ⟶ Spec k` of a `k`-algebra. -/
def specStruct : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k A))

/-- The structure map `specStruct k A : Spec A → Spec k` of a finite-type `k`-algebra is locally of finite type. -/
instance [Algebra.FiniteType k A] : LocallyOfFiniteType (specStruct k A) :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
    (RingHom.finiteType_algebraMap.2 ‹Algebra.FiniteType k A›)

/-- A section `g` of the structure map `Spec A → Spec k` induces a `k`-algebra map `A → k`, i.e. it is the identity on `k`. -/
theorem preimage_comp_algebraMap (g : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of A))
    (h : g ≫ specStruct k A = 𝟙 _) (c : k) : (Spec.preimage g).hom (algebraMap k A c) = c := by
  have h2 : g = Spec.map (Spec.preimage g) := (Spec.map_preimage _).symm
  change g ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)) = 𝟙 _ at h
  rw [h2, ← Spec.map_comp, ← Spec.map_id] at h
  have h3 := congrArg (fun φ => (Spec.preimage φ).hom c) h
  simpa using h3

/-- Rational points of `Spec A` over `k` are `k`-algebra maps `A → k`. -/
def rationalPointsEquivAlgHom : rationalPoints (specStruct k A) ≃ (A →ₐ[k] k) where
  toFun g :=
    { (Spec.preimage g.1).hom with
      commutes' := fun c => preimage_comp_algebraMap k A g.1 g.2 c }
  invFun φ := ⟨Spec.map (CommRingCat.ofHom φ.toRingHom), by
    change Spec.map _ ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)) = 𝟙 _
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext c
    exact φ.commutes c⟩
  left_inv g := by
    apply Subtype.ext
    exact Spec.map_preimage _
  right_inv φ := by
    refine AlgHom.ext fun a => ?_
    show (Spec.preimage (Spec.map (CommRingCat.ofHom φ.toRingHom))).hom a = φ a
    rw [Spec.preimage_map]
    rfl

/-- The underlying morphism of the rational point attached to `φ`. -/
theorem rationalPointsEquivAlgHom_symm_val (φ : A →ₐ[k] k) :
    ((rationalPointsEquivAlgHom k A).symm φ).1 = Spec.map (CommRingCat.ofHom φ.toRingHom) :=
  rfl

variable {k A}

/-- The point of `Spec A` (the prime ideal `ker φ`) attached to a `k`-algebra map `φ : A → k`. -/
def pointOfAlgHom (φ : A →ₐ[k] k) : Spec (CommRingCat.of A) :=
  (Scheme.SpecToEquivOfField k (Spec (CommRingCat.of A))
    (Spec.map (CommRingCat.ofHom φ.toRingHom))).1

/-- The residue-field embedding `κ(ker φ) → k` induced by `φ`. -/
def residueEmbOfAlgHom (φ : A →ₐ[k] k) :
    (Spec (CommRingCat.of A)).residueField (pointOfAlgHom φ) ⟶ CommRingCat.of k :=
  (Scheme.SpecToEquivOfField k (Spec (CommRingCat.of A))
    (Spec.map (CommRingCat.ofHom φ.toRingHom))).2

/-- The embedding `κ(ker φ) → k` composed with the evaluation `A → κ(ker φ)` is `φ`. -/
theorem residueEmbOfAlgHom_residueRingHom (φ : A →ₐ[k] k) (a : A) :
    (residueEmbOfAlgHom φ).hom (residueRingHom A (pointOfAlgHom φ) a) = φ a := by
  have h := (Scheme.SpecToEquivOfField k (Spec (CommRingCat.of A))).symm_apply_apply
    (Spec.map (CommRingCat.ofHom φ.toRingHom))
  simp only [Scheme.SpecToEquivOfField_symm_apply] at h
  have h2 : Spec.map (residueEmbOfAlgHom φ) ≫
      (Spec (CommRingCat.of A)).fromSpecResidueField (pointOfAlgHom φ) =
      Spec.map (CommRingCat.ofHom φ.toRingHom) := h
  rw [← Spec.map_preimage ((Spec (CommRingCat.of A)).fromSpecResidueField (pointOfAlgHom φ)),
    ← Spec.map_comp] at h2
  have h3 := Spec.map_injective h2
  exact congrArg (fun ψ => ψ.hom a) h3

/-- The prime ideal of the point attached to a `k`-algebra map `φ : A → k` is its kernel. -/
theorem asIdeal_pointOfAlgHom (φ : A →ₐ[k] k) :
    (pointOfAlgHom φ).asIdeal = RingHom.ker φ := by
  ext a
  simp [pointOfAlgHom]
  change a ∈ Ideal.comap φ.toRingHom (IsLocalRing.closedPoint k).asIdeal ↔ _
  simp [IsLocalRing.closedPoint]

/-- The residue field at `ker φ` is `k`, compatibly with evaluation `A → κ` and `φ`:
`k`-algebra structure on `κ` through `residueRingHom`. -/
def residueAlgEquiv (φ : A →ₐ[k] k) :
    letI := residueAlgebra k A (pointOfAlgHom φ)
    (Spec (CommRingCat.of A)).residueField (pointOfAlgHom φ) ≃ₐ[k] k :=
  letI := residueAlgebra k A (pointOfAlgHom φ)
  have key : ∀ c : k, (residueEmbOfAlgHom φ).hom
      (residueRingHom A (pointOfAlgHom φ) (algebraMap k A c)) = c := fun c =>
    (residueEmbOfAlgHom_residueRingHom φ (algebraMap k A c)).trans (φ.commutes c)
  AlgEquiv.ofBijective
    { (residueEmbOfAlgHom φ).hom with
      commutes' := fun c => key c }
    ⟨(residueEmbOfAlgHom φ).hom.injective, fun c => ⟨residueRingHom A (pointOfAlgHom φ)
      (algebraMap k A c), key c⟩⟩

/-- The residue field identification `residueAlgEquiv φ` sends the residue class of `a` at the point of `φ` to `φ a`. -/
theorem residueAlgEquiv_residueRingHom (φ : A →ₐ[k] k) (a : A) :
    residueAlgEquiv φ (residueRingHom A (pointOfAlgHom φ) a) = φ a :=
  residueEmbOfAlgHom_residueRingHom φ a

variable (k A) [Finite k] [Algebra.FiniteType k A]

/-- **Closed points of degree one of `Spec A` are the `k`-algebra maps `A → k`.** -/
def closedPointsDegOneEquivAlgHom :
    {y : closedPoints (Spec (CommRingCat.of A)) // residueDegree (specStruct k A) y.1 = 1} ≃
      (A →ₐ[k] k) :=
  (rationalPointsEquivDegreeOne (specStruct k A)).symm.trans (rationalPointsEquivAlgHom k A)

/-- The inverse of the equivalence `closedPointsDegOneEquivAlgHom` sends `φ` to the point `pointOfAlgHom φ`. -/
theorem closedPointsDegOneEquivAlgHom_symm_coe (φ : A →ₐ[k] k) :
    (((closedPointsDegOneEquivAlgHom k A).symm φ).1.1 : Spec (CommRingCat.of A)) =
      pointOfAlgHom φ := rfl

end General

section PrincipalOpen

variable {k : Type u} [Field k] {t : ℕ} (G : MvPolynomial (Fin t) k)

/-- The localization `k[x₁,…,x_t][1/G]` is a finitely generated `k`-algebra. -/
instance : Algebra.FiniteType k (Localization.Away G) :=
  Algebra.FiniteType.trans (S := MvPolynomial (Fin t) k) inferInstance
    (IsLocalization.finiteType_of_monoid_fg (Submonoid.powers G) _)

/-- `k`-algebra maps `k[x_1..x_t][1/G] → k` are the points `v ∈ k^t` with `G(v) ≠ 0`. -/
def algHomAwayEquiv : (Localization.Away G →ₐ[k] k) ≃ {v : Fin t → k // MvPolynomial.eval v G ≠ 0}
    where
  toFun φ := ⟨fun i => φ (algebraMap (MvPolynomial (Fin t) k) (Localization.Away G) (MvPolynomial.X i)), by
    have h : (φ.comp (IsScalarTower.toAlgHom k (MvPolynomial (Fin t) k) (Localization.Away G))) =
        MvPolynomial.aeval (fun i => φ (algebraMap (MvPolynomial (Fin t) k) (Localization.Away G) (MvPolynomial.X i))) :=
      MvPolynomial.algHom_ext fun i => by simp
    have h2 : MvPolynomial.eval (fun i => φ (algebraMap (MvPolynomial (Fin t) k) (Localization.Away G) (MvPolynomial.X i))) G =
        φ (algebraMap (MvPolynomial (Fin t) k) (Localization.Away G) G) := by
      have := congrArg (fun ψ => ψ G) h
      simpa [MvPolynomial.aeval_def, MvPolynomial.coe_eval₂Hom] using this.symm
    rw [h2]
    exact (isUnit_iff_ne_zero.1 ((IsLocalization.Away.algebraMap_isUnit G).map φ))⟩
  invFun v := IsLocalization.Away.liftAlgHom (S := Localization.Away G) G
    (f := MvPolynomial.aeval v.1) (by simpa using isUnit_iff_ne_zero.2 v.2)
  left_inv φ := by
    refine IsLocalization.algHom_ext (Submonoid.powers G) (MvPolynomial.algHom_ext fun i => ?_)
    simp
    exact (IsLocalization.Away.lift_eq G _ (MvPolynomial.X i)).trans (by simp; rfl)
  right_inv v := by
    refine Subtype.ext (funext fun i => ?_)
    simp

section Points

variable [Fintype k]

/-- **Closed points of degree one of `Spec k[x_1..x_t][1/G]` are the `v ∈ k^t` with `G(v) ≠ 0`.** -/
def closedPointsDegOneEquiv :
    {y : closedPoints (Spec (CommRingCat.of (Localization.Away G))) //
      residueDegree (specStruct k (Localization.Away G)) y.1 = 1} ≃
      {v : Fin t → k // MvPolynomial.eval v G ≠ 0} :=
  (closedPointsDegOneEquivAlgHom k (Localization.Away G)).trans (algHomAwayEquiv G)

/-- The closed point of `Spec k[x_1..x_t][1/G]` attached to `v` with `G(v) ≠ 0`
(the maximal ideal `ker (eval v)`). -/
def pointOf (v : {v : Fin t → k // MvPolynomial.eval v G ≠ 0}) :
    closedPoints (Spec (CommRingCat.of (Localization.Away G))) :=
  ((closedPointsDegOneEquiv G).symm v).1

/-- Points `pointOf G v` of the principal open `{G ≠ 0}` attached to `k`-rational points have residue degree one. -/
theorem residueDegree_pointOf (v : {v : Fin t → k // MvPolynomial.eval v G ≠ 0}) :
    residueDegree (specStruct k (Localization.Away G)) (pointOf G v).1 = 1 :=
  ((closedPointsDegOneEquiv G).symm v).2

/-- The map `pointOf G` from `{v ∈ k^t | G v ≠ 0}` to the scheme `Spec k[x][1/G]` is injective. -/
theorem pointOf_injective : Function.Injective (pointOf G) := fun v w h => by
  have := Subtype.ext (p := fun y : closedPoints (Spec (CommRingCat.of (Localization.Away G))) =>
    residueDegree (specStruct k (Localization.Away G)) y.1 = 1)
    (a1 := (closedPointsDegOneEquiv G).symm v) (a2 := (closedPointsDegOneEquiv G).symm w) h
  exact (closedPointsDegOneEquiv G).symm.injective this

/-- The prime ideal of `pointOf G v` is the kernel of the evaluation homomorphism at `v`. -/
theorem asIdeal_pointOf (v : {v : Fin t → k // MvPolynomial.eval v G ≠ 0}) :
    (pointOf G v).1.asIdeal = RingHom.ker ((algHomAwayEquiv G).symm v) :=
  asIdeal_pointOfAlgHom _

/-- The residue field at `pointOf G v` is `k`, as a `k`-algebra via `residueRingHom`
(the `k`-algebra structure `residueAlgebra` used in the Artin–Schreier Frobenius computation). -/
def residueEquivOf (v : {v : Fin t → k // MvPolynomial.eval v G ≠ 0}) :
    letI := residueAlgebra k (Localization.Away G) (pointOf G v).1
    (Spec (CommRingCat.of (Localization.Away G))).residueField (pointOf G v).1 ≃ₐ[k] k :=
  residueAlgEquiv ((algHomAwayEquiv G).symm v)

/-- **Residue-field compatibility**: the image of a polynomial `P` in `κ(pointOf G v)`
corresponds to `P(v)` under `κ(pointOf G v) ≃ k`. -/
theorem residueEquivOf_residueRingHom_algebraMap (v : {v : Fin t → k // MvPolynomial.eval v G ≠ 0})
    (P : MvPolynomial (Fin t) k) :
    residueEquivOf G v (residueRingHom (Localization.Away G) (pointOf G v).1
      (algebraMap (MvPolynomial (Fin t) k) (Localization.Away G) P)) = MvPolynomial.eval v.1 P := by
  refine (residueAlgEquiv_residueRingHom ((algHomAwayEquiv G).symm v) _).trans ?_
  have hu : IsUnit ((MvPolynomial.aeval v.1 : MvPolynomial (Fin t) k →ₐ[k] k).toRingHom G) := by
    simpa using isUnit_iff_ne_zero.2 v.2
  exact (IsLocalization.Away.lift_eq G hu P).trans (by
    simp [MvPolynomial.aeval_def, MvPolynomial.coe_eval₂Hom])

/-- **Residue-field compatibility for `G⁻¹`**: the image of `1/G` in `κ(pointOf G v)`
corresponds to `G(v)⁻¹`. -/
theorem residueEquivOf_residueRingHom_invSelf (v : {v : Fin t → k // MvPolynomial.eval v G ≠ 0}) :
    residueEquivOf G v (residueRingHom (Localization.Away G) (pointOf G v).1
      (IsLocalization.Away.invSelf (S := Localization.Away G) G)) =
        (MvPolynomial.eval v.1 G)⁻¹ := by
  have h := residueEquivOf_residueRingHom_algebraMap G v G
  have h2 : residueRingHom (Localization.Away G) (pointOf G v).1
      (IsLocalization.Away.invSelf (S := Localization.Away G) G) *
      residueRingHom (Localization.Away G) (pointOf G v).1
        (algebraMap (MvPolynomial (Fin t) k) (Localization.Away G) G) = 1 := by
    rw [← map_mul, mul_comm, IsLocalization.Away.mul_invSelf, map_one]
  have h3 := congrArg (residueEquivOf G v) h2
  rw [map_mul, h, map_one] at h3
  exact eq_inv_of_mul_eq_one_left h3

/-- **The sum over closed points of degree one of `Spec k[x_1..x_t][1/G]`** is the sum over
`{v ∈ k^t | G(v) ≠ 0}`. -/
theorem finsum_closedPoints_degOne_eq_sum {M : Type*} [AddCommMonoid M]
    [Fintype {v : Fin t → k // MvPolynomial.eval v G ≠ 0}]
    (φ : closedPoints (Spec (CommRingCat.of (Localization.Away G))) → M) :
    ∑ᶠ (y : closedPoints (Spec (CommRingCat.of (Localization.Away G))))
      (_ : residueDegree (specStruct k (Localization.Away G)) y.1 = 1), φ y =
    ∑ v : {v : Fin t → k // MvPolynomial.eval v G ≠ 0}, φ (pointOf G v) := by
  have : Fintype {y : closedPoints (Spec (CommRingCat.of (Localization.Away G))) //
      residueDegree (specStruct k (Localization.Away G)) y.1 = 1} :=
    Fintype.ofEquiv _ (closedPointsDegOneEquiv G).symm
  rw [← finsum_subtype_eq_finsum_cond, finsum_eq_sum_of_fintype]
  exact (Equiv.sum_comp (closedPointsDegOneEquiv G).symm (fun y => φ y.1)).symm

end Points

end PrincipalOpen

end ChowlaDraft

end
