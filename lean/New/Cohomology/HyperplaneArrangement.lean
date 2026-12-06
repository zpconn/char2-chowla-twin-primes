import Lib.Etale.AffineInstances
import Lib.Etale.AffinePoints

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-!
# Affine Hyperplane Arrangements with Rational Artin–Schreier Phase

This file builds the shared scheme-theoretic, algebraic, and linear-algebraic machinery for affine
hyperplane arrangements over a field `k` equipped with a rational Artin–Schreier phase function
`g(v) = ∑_j c_j / L_j(v)`:

1. **§1. `AffineHyperplaneArrangement k D K`**:
   coordinate ring `Localization.Away A.prodPoly`, complement scheme `A.complementScheme`,
   structural instances (`IsAffine`, `LocallyOfFiniteType`, `QuasiCompact`, `IsSeparated`,
   `TopologicalSpace.NoetherianSpace`, `IrreducibleSpace`, `SmoothOfRelativeDimension D`,
   `topologicalKrullDim ≤ D`), rational phase element `A.phaseElem`, field base change
   `A.baseChange`, and rational-point evaluation `A.evalPhase` / `A.evalAt`.
2. **§2. Vandermonde Arrangements & MDS Property**:
   `vandermondeArrangement`, evaluation identities, and `vandermonde_mds` via
   `Matrix.det_vandermonde`.
3. **§3. Coordinate Changes, Deletion, Closed Restriction, and Smooth Projection**:
   affine-linear coordinate changes on `MvPolynomial (Fin D) k` and `complementRing`,
   canonical open immersion `A.deleteLastOpenImmersion`, closed complement `A.restrictLast` with
   quotient isomorphism preserving `phaseElem`, phase splitting, smooth projection `A.projGm` to
   `𝔾_m = Spec k[t, t⁻¹]` of relative dimension `D - 1`, and explicit fibre identification.
4. **§4. Active-Cluster MDS Arrangements, Generic Transverse Slices, and Active-Cluster
   Projection**:
   `ClusterArrangement`, `IsMDS`, `clusterResidueAt`, `IsActiveCluster`, `activeClusters`,
   infinite-field finite-subspace avoidance (`exists_not_mem_finset_submodules`),
   generic transverse MDS hyperplane slice (`exists_transverse_mds_slice`) with local product
   coordinate change and phase splitting (`localProductSplit_of_transverse`), and active-cluster
   projection (`alignClusterToZero`, `clusterProj`, `clusterFibre`) preserving MDS and activity.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

namespace New.Cohomology

universe u v

/-! ## Auxiliary Unit-Inverse Preservation Lemma -/

/-- Any ring homomorphism sends the inverse of a unit to the inverse of its image unit. -/
lemma map_unit_inv_eq {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {x : R} {y : S} (hxy : f x = y) (hx : IsUnit x) (hy : IsUnit y) :
    f ↑hx.unit⁻¹ = ↑hy.unit⁻¹ := by
  have h1 : y * f ↑hx.unit⁻¹ = 1 := by
    rw [← hxy, ← map_mul, show x * (↑hx.unit⁻¹ : R) = 1 from hx.unit.mul_inv, map_one]
  have h2 : y * (↑hy.unit⁻¹ : S) = 1 := hy.unit.mul_inv
  exact hy.mul_left_cancel (h1.trans h2.symm)

/-! ## §1. `AffineHyperplaneArrangement k D K` -/

/-- An affine hyperplane arrangement of `K` hyperplanes in `𝔸^D_k` equipped with phase
coefficients `coeff : Fin K → k` for the rational function `∑ j, coeff j / (lin j · v + const j)`. -/
structure AffineHyperplaneArrangement (k : Type u) [Field k] (D K : ℕ) where
  lin : Fin K → (Fin D → k)
  const : Fin K → k
  coeff : Fin K → k

namespace AffineHyperplaneArrangement

section Basic

variable {k : Type u} [Field k] {D K : ℕ} (A : AffineHyperplaneArrangement k D K)

/-- The `j`-th affine-linear defining polynomial `L_j(X) = ∑ i, lin j i * X_i + const j`. -/
def linearPoly (j : Fin K) : MvPolynomial (Fin D) k :=
  (∑ i : Fin D, MvPolynomial.C (A.lin j i) * MvPolynomial.X i) + MvPolynomial.C (A.const j)

/-- The defining polynomial `G(X) = ∏ j, L_j(X)` of the arrangement union. -/
def prodPoly : MvPolynomial (Fin D) k :=
  ∏ j : Fin K, A.linearPoly j

@[simp]
lemma eval_linearPoly (v : Fin D → k) (j : Fin K) :
    MvPolynomial.eval v (A.linearPoly j) = (∑ i : Fin D, A.lin j i * v i) + A.const j := by
  simp [linearPoly, map_sum]

lemma aeval_linearPoly {R : Type*} [CommRing R] [Algebra k R] (v : Fin D → R) (j : Fin K) :
    MvPolynomial.aeval v (A.linearPoly j) =
      (∑ i : Fin D, algebraMap k R (A.lin j i) * v i) + algebraMap k R (A.const j) := by
  simp [linearPoly, map_sum]

@[simp]
lemma eval_prodPoly (v : Fin D → k) :
    MvPolynomial.eval v A.prodPoly = ∏ j : Fin K, ((∑ i : Fin D, A.lin j i * v i) + A.const j) := by
  simp [prodPoly, map_prod]

lemma eval_prodPoly_ne_zero_iff (v : Fin D → k) :
    MvPolynomial.eval v A.prodPoly ≠ 0 ↔ ∀ j : Fin K, MvPolynomial.eval v (A.linearPoly j) ≠ 0 := by
  simp [prodPoly, map_prod, Finset.prod_ne_zero_iff]

lemma linearPoly_dvd_prodPoly (j : Fin K) : A.linearPoly j ∣ A.prodPoly :=
  Finset.dvd_prod_of_mem _ (Finset.mem_univ j)

lemma coeff_single_linearPoly (j : Fin K) (i : Fin D) :
    (A.linearPoly j).coeff (Finsupp.single i 1) = A.lin j i := by
  simp only [linearPoly, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MvPolynomial.coeff_C_mul,
    MvPolynomial.coeff_X, MvPolynomial.coeff_C]
  have h0 : Finsupp.single i (1 : ℕ) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  rw [ite_eq_right (fun h => absurd h.symm h0), add_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro r _ hri
    have hne : Finsupp.single r (1 : ℕ) ≠ Finsupp.single i 1 := fun h =>
      hri ((Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0)).mp h)
    simp [hne]
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma coeff_zero_linearPoly (j : Fin K) :
    (A.linearPoly j).coeff 0 = A.const j := by
  simp only [linearPoly, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MvPolynomial.coeff_C_mul,
    MvPolynomial.coeff_X, MvPolynomial.coeff_C, ite_true]
  have hsum : ∑ i : Fin D, A.lin j i * (if Finsupp.single i (1 : ℕ) = 0 then (1 : k) else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [Finsupp.single_ne_zero.mpr one_ne_zero]
  rw [hsum, zero_add]

lemma linearPoly_eq_zero_iff (j : Fin K) :
    A.linearPoly j = 0 ↔ A.lin j = 0 ∧ A.const j = 0 := by
  constructor
  · intro h
    refine ⟨funext fun i => ?_, ?_⟩
    · rw [← A.coeff_single_linearPoly j i, h]; simp
    · rw [← A.coeff_zero_linearPoly j, h]; simp
  · rintro ⟨hl, hc⟩
    simp [linearPoly, hl, hc]

lemma linearPoly_ne_zero_of_lin_ne_zero {j : Fin K} (h : A.lin j ≠ 0) :
    A.linearPoly j ≠ 0 := by
  intro h0
  exact h ((A.linearPoly_eq_zero_iff j).mp h0).1

lemma prodPoly_ne_zero_iff : A.prodPoly ≠ 0 ↔ ∀ j : Fin K, A.linearPoly j ≠ 0 := by
  simp [prodPoly, Finset.prod_ne_zero_iff]

lemma prodPoly_ne_zero_of_lin_ne_zero (h : ∀ j : Fin K, A.lin j ≠ 0) : A.prodPoly ≠ 0 :=
  A.prodPoly_ne_zero_iff.mpr fun j => A.linearPoly_ne_zero_of_lin_ne_zero (h j)

/-- The coordinate ring `k[X₁, ..., X_D][1 / ∏_j L_j]` of the hyperplane arrangement complement. -/
abbrev complementRing : Type u :=
  Localization.Away A.prodPoly

/-- The complement scheme `U = Spec(k[X₁, ..., X_D][1 / ∏_j L_j])`. -/
abbrev complementScheme : Scheme.{u} :=
  Spec (.of A.complementRing)

/-- The structure morphism `A.complementScheme ⟶ Spec k`. -/
abbrev toSpec : A.complementScheme ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k A.complementRing))

instance instIsAffineComplementScheme : IsAffine A.complementScheme := inferInstance

instance instFiniteTypeComplementRing : Algebra.FiniteType k A.complementRing :=
  inferInstanceAs (Algebra.FiniteType k (ChowlaDraft.PrincipalOpenRing k D A.prodPoly))

instance instIsNoetherianRingComplementRing : IsNoetherianRing A.complementRing :=
  inferInstanceAs (IsNoetherianRing (ChowlaDraft.PrincipalOpenRing k D A.prodPoly))

instance instLocallyOfFiniteTypeToSpec : LocallyOfFiniteType A.toSpec :=
  inferInstanceAs (LocallyOfFiniteType (ChowlaDraft.specStructureMap k A.complementRing))

instance instIsAffineHomToSpec : IsAffineHom A.toSpec := inferInstance

instance instQuasiCompactToSpec : QuasiCompact A.toSpec := inferInstance

instance instIsSeparatedToSpec : IsSeparated A.toSpec := inferInstance

instance instNoetherianSpaceComplementScheme :
    TopologicalSpace.NoetherianSpace A.complementScheme :=
  inferInstanceAs (TopologicalSpace.NoetherianSpace (Spec (.of A.complementRing)))

lemma isDomain_complementRing (h : A.prodPoly ≠ 0) : IsDomain A.complementRing :=
  ChowlaDraft.PrincipalOpenRing.isDomain h

lemma irreducibleSpace_complementScheme (h : A.prodPoly ≠ 0) :
    IrreducibleSpace A.complementScheme :=
  ChowlaDraft.PrincipalOpenRing.irreducibleSpace h

lemma connectedSpace_complementScheme (h : A.prodPoly ≠ 0) :
    ConnectedSpace A.complementScheme :=
  ChowlaDraft.PrincipalOpenRing.connectedSpace h

instance isStandardSmoothOfRelativeDimension_complementRing :
    Algebra.IsStandardSmoothOfRelativeDimension D k A.complementRing := by
  have h1 : Algebra.IsStandardSmoothOfRelativeDimension D k (MvPolynomial (Fin D) k) :=
    inferInstance
  have h2 : Algebra.IsStandardSmoothOfRelativeDimension 0 (MvPolynomial (Fin D) k)
      A.complementRing :=
    Algebra.IsStandardSmoothOfRelativeDimension.localization_away A.prodPoly
  simpa using Algebra.IsStandardSmoothOfRelativeDimension.trans
    (R := k) (S := MvPolynomial (Fin D) k) (T := A.complementRing) (n := D) (m := 0)

instance instSmoothOfRelativeDimensionToSpec : SmoothOfRelativeDimension D A.toSpec := by
  refine (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension D)).mpr ?_
  refine RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _ ?_
  exact (RingHom.isStandardSmoothOfRelativeDimension_algebraMap (n := D)).mpr inferInstance

lemma smoothOfRelativeDimension_toSpec (_h : A.prodPoly ≠ 0) :
    SmoothOfRelativeDimension D A.toSpec :=
  inferInstance

/-- The topological Krull dimension of the hyperplane complement is at most `D`. -/
theorem topologicalKrullDim_complementScheme_le :
    topologicalKrullDim A.complementScheme ≤ (D : WithBot ℕ∞) := by
  let j : A.complementScheme ⟶ Spec (.of (MvPolynomial (Fin D) k)) :=
    Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin D) k) A.complementRing))
  have hle : topologicalKrullDim A.complementScheme ≤
      topologicalKrullDim (Spec (.of (MvPolynomial (Fin D) k))) :=
    j.isOpenEmbedding.isInducing.topologicalKrullDim_le
  refine hle.trans ?_
  have hspec : topologicalKrullDim (Spec (.of (MvPolynomial (Fin D) k))) =
      ringKrullDim (MvPolynomial (Fin D) k) :=
    PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (MvPolynomial (Fin D) k)
  rw [hspec, MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_isField (Field.toIsField k)]
  simp

/-- Each defining linear polynomial `L_j` becomes a unit in `A.complementRing`. -/
lemma linearPoly_isUnit (j : Fin K) :
    IsUnit (algebraMap (MvPolynomial (Fin D) k) A.complementRing (A.linearPoly j)) :=
  isUnit_of_dvd_unit (map_dvd _ (A.linearPoly_dvd_prodPoly j))
    (IsLocalization.Away.algebraMap_isUnit A.prodPoly)

/-- The rational Artin–Schreier phase element `∑ j, coeff j / L_j` in `A.complementRing`. -/
def phaseElem : A.complementRing :=
  ∑ j : Fin K,
    algebraMap (MvPolynomial (Fin D) k) A.complementRing (MvPolynomial.C (A.coeff j)) *
      ↑(A.linearPoly_isUnit j).unit⁻¹

/-- Base change of an affine hyperplane arrangement along a field homomorphism `φ : k →+* L`. -/
def baseChange {L : Type v} [Field L] (φ : k →+* L) : AffineHyperplaneArrangement L D K where
  lin j i := φ (A.lin j i)
  const j := φ (A.const j)
  coeff j := φ (A.coeff j)

@[simp]
lemma map_linearPoly {L : Type v} [Field L] (φ : k →+* L) (j : Fin K) :
    MvPolynomial.map φ (A.linearPoly j) = (A.baseChange φ).linearPoly j := by
  simp [linearPoly, baseChange, map_sum]

@[simp]
lemma map_prodPoly {L : Type v} [Field L] (φ : k →+* L) :
    MvPolynomial.map φ A.prodPoly = (A.baseChange φ).prodPoly := by
  simp [prodPoly, map_prod]

/-- The induced ring homomorphism `A.complementRing →+* (A.baseChange φ).complementRing`. -/
def baseChangeRingHom {L : Type v} [Field L] (φ : k →+* L) :
    A.complementRing →+* (A.baseChange φ).complementRing :=
  IsLocalization.Away.lift (S := A.complementRing) A.prodPoly
    (g := (algebraMap (MvPolynomial (Fin D) L) (A.baseChange φ).complementRing).comp
      (MvPolynomial.map φ))
    (by
      change IsUnit (algebraMap (MvPolynomial (Fin D) L) (A.baseChange φ).complementRing
        (MvPolynomial.map φ A.prodPoly))
      rw [A.map_prodPoly φ]
      exact IsLocalization.Away.algebraMap_isUnit (A.baseChange φ).prodPoly)

@[simp]
lemma baseChangeRingHom_algebraMap {L : Type v} [Field L] (φ : k →+* L)
    (P : MvPolynomial (Fin D) k) :
    A.baseChangeRingHom φ (algebraMap (MvPolynomial (Fin D) k) A.complementRing P) =
      algebraMap (MvPolynomial (Fin D) L) (A.baseChange φ).complementRing (MvPolynomial.map φ P) := by
  unfold baseChangeRingHom
  exact IsLocalization.Away.lift_eq A.prodPoly _ P

lemma baseChangeRingHom_algebraMap_field {L : Type v} [Field L] (φ : k →+* L) (c : k) :
    A.baseChangeRingHom φ (algebraMap k A.complementRing c) =
      algebraMap L (A.baseChange φ).complementRing (φ c) := by
  rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin D) k) A.complementRing,
    MvPolynomial.algebraMap_eq, A.baseChangeRingHom_algebraMap, MvPolynomial.map_C,
    ← MvPolynomial.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply L (MvPolynomial (Fin D) L) (A.baseChange φ).complementRing]

@[simp]
lemma baseChangeRingHom_phaseElem {L : Type v} [Field L] (φ : k →+* L) :
    A.baseChangeRingHom φ A.phaseElem = (A.baseChange φ).phaseElem := by
  unfold phaseElem
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, A.baseChangeRingHom_algebraMap, MvPolynomial.map_C]
  congr 1
  exact map_unit_inv_eq (A.baseChangeRingHom φ)
    (by rw [A.baseChangeRingHom_algebraMap, A.map_linearPoly φ j])
    (A.linearPoly_isUnit j) ((A.baseChange φ).linearPoly_isUnit j)

/-- Value of the rational phase function `∑ j, coeff j / (lin j · v + const j)` at `v : Fin D → k`. -/
def evalPhase (v : Fin D → k) : k :=
  ∑ j : Fin K, A.coeff j / ((∑ i : Fin D, A.lin j i * v i) + A.const j)

lemma evalPhase_baseChange {L : Type v} [Field L] (φ : k →+* L) (v : Fin D → k) :
    (A.baseChange φ).evalPhase (fun i => φ (v i)) = φ (A.evalPhase v) := by
  simp [evalPhase, baseChange, map_sum, map_div₀, map_add, map_mul]

/-- The `k`-algebra evaluation map `A.complementRing →ₐ[k] k` at a point `v ∈ k^D` outside every
hyperplane of `A`. -/
def evalAt (v : Fin D → k) (hv : ∀ j : Fin K, MvPolynomial.eval v (A.linearPoly j) ≠ 0) :
    A.complementRing →ₐ[k] k :=
  IsLocalization.Away.liftAlgHom (S := A.complementRing) A.prodPoly (f := MvPolynomial.aeval v)
    (by
      rw [show (MvPolynomial.aeval v : MvPolynomial (Fin D) k →ₐ[k] k) A.prodPoly =
          MvPolynomial.eval v A.prodPoly by simp [MvPolynomial.aeval_def]]
      exact isUnit_iff_ne_zero.mpr ((A.eval_prodPoly_ne_zero_iff v).mpr hv))

lemma evalAt_eq_algHomAwayEquiv_symm (v : Fin D → k)
    (hv : ∀ j : Fin K, MvPolynomial.eval v (A.linearPoly j) ≠ 0) :
    A.evalAt v hv =
      (ChowlaDraft.algHomAwayEquiv A.prodPoly).symm
        ⟨v, (A.eval_prodPoly_ne_zero_iff v).mpr hv⟩ :=
  rfl

@[simp]
lemma evalAt_algebraMap (v : Fin D → k)
    (hv : ∀ j : Fin K, MvPolynomial.eval v (A.linearPoly j) ≠ 0)
    (P : MvPolynomial (Fin D) k) :
    A.evalAt v hv (algebraMap (MvPolynomial (Fin D) k) A.complementRing P) =
      MvPolynomial.eval v P := by
  simp [evalAt]

/-- Evaluation of `A.phaseElem` at any point `v` outside the hyperplanes equals `A.evalPhase v`. -/
@[simp]
theorem evalAt_phaseElem (v : Fin D → k)
    (hv : ∀ j : Fin K, MvPolynomial.eval v (A.linearPoly j) ≠ 0) :
    A.evalAt v hv A.phaseElem = A.evalPhase v := by
  unfold phaseElem evalPhase
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, A.evalAt_algebraMap v hv (MvPolynomial.C (A.coeff j)), MvPolynomial.eval_C,
    div_eq_mul_inv]
  congr 1
  have hval : A.evalAt v hv
      (algebraMap (MvPolynomial (Fin D) k) A.complementRing (A.linearPoly j)) =
      (∑ i : Fin D, A.lin j i * v i) + A.const j := by
    rw [A.evalAt_algebraMap v hv (A.linearPoly j), A.eval_linearPoly]
  have hmul : ((∑ i : Fin D, A.lin j i * v i) + A.const j) *
      A.evalAt v hv ↑(A.linearPoly_isUnit j).unit⁻¹ = 1 := by
    rw [← hval, ← map_mul,
      show algebraMap (MvPolynomial (Fin D) k) A.complementRing (A.linearPoly j) *
        (↑(A.linearPoly_isUnit j).unit⁻¹ : A.complementRing) = 1 from
        (A.linearPoly_isUnit j).unit.mul_inv, map_one]
  exact eq_inv_of_mul_eq_one_right hmul

end Basic

end AffineHyperplaneArrangement

/-! ## §2. Vandermonde Arrangements & MDS Property -/

section Vandermonde

variable (k : Type u) [Field k] (D K : ℕ)

/-- The Vandermonde hyperplane arrangement with `lin j i = β j ^ i`, `const j = u j`,
`coeff j = γ j`. -/
def vandermondeArrangement (β u γ : Fin K → k) : AffineHyperplaneArrangement k D K where
  lin j i := β j ^ (i : ℕ)
  const j := u j
  coeff j := γ j

variable {k D K}

lemma vandermonde_linearPoly_eval (β u γ : Fin K → k) (v : Fin D → k) (j : Fin K) :
    MvPolynomial.eval v ((vandermondeArrangement k D K β u γ).linearPoly j) =
      (∑ i : Fin D, v i * β j ^ (i : ℕ)) + u j := by
  simp only [AffineHyperplaneArrangement.eval_linearPoly, vandermondeArrangement]
  congr 1
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma vandermonde_linearPoly_eval_poly (β u γ : Fin K → k) (v : Fin D → k) (j : Fin K) :
    MvPolynomial.eval v ((vandermondeArrangement k D K β u γ).linearPoly j) =
      Polynomial.eval (β j) (∑ i : Fin D, Polynomial.C (v i) * Polynomial.X ^ (i : ℕ)) + u j := by
  rw [vandermonde_linearPoly_eval]
  simp [Polynomial.eval_finsetSum]

lemma vandermonde_evalPhase (β u γ : Fin K → k) (v : Fin D → k) :
    (vandermondeArrangement k D K β u γ).evalPhase v =
      ∑ j : Fin K, γ j / ((∑ i : Fin D, v i * β j ^ (i : ℕ)) + u j) := by
  simp only [AffineHyperplaneArrangement.evalPhase, vandermondeArrangement]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- **Vandermonde MDS property**: if `S ⊆ Fin K` has cardinality at most `D` and `β` is injective
on `S`, then the linear forms `{lin j | j ∈ S}` of `vandermondeArrangement` are linearly
independent over `k`. -/
theorem vandermonde_mds (β u γ : Fin K → k) (S : Finset (Fin K)) (hS : S.card ≤ D)
    (hinj : Set.InjOn β (S : Set (Fin K))) :
    LinearIndependent k (fun j : S => (vandermondeArrangement k D K β u γ).lin j) := by
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  rw [← linearIndependent_equiv e]
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let v : Fin S.card → k := fun r => β (e r).1
  have hv_inj : Function.Injective v := by
    intro r₁ r₂ h
    exact e.injective (Subtype.ext (hinj (e r₁).2 (e r₂).2 h))
  have hvec : Matrix.vecMul c (Matrix.vandermonde v) = 0 := by
    ext col
    have hcol := congrFun hc ⟨col.1, lt_of_lt_of_le col.2 hS⟩
    simpa [Matrix.vecMul, dotProduct, Matrix.vandermonde, vandermondeArrangement, v] using hcol
  have hc0 : c = 0 :=
    Matrix.eq_zero_of_vecMul_eq_zero (Matrix.det_vandermonde_ne_zero_iff.mpr hv_inj) hvec
  intro r
  exact congrFun hc0 r

end Vandermonde

/-! ## §3. Coordinate Changes, Deletion, Closed Restriction, and Smooth Projection -/

section AffineCoordinateChange

variable {k : Type u} [Field k]

/-- Any `k`-linear map `(Fin D' → k) →ₗ[k] (Fin D → k)` expands in the standard basis as
`L w i = ∑ r, L (Pi.single r 1) i * w r`. -/
lemma linearMap_apply_eq_sum {D D' : ℕ} (L : (Fin D' → k) →ₗ[k] (Fin D → k))
    (w : Fin D' → k) (i : Fin D) :
    L w i = ∑ r : Fin D', L (Pi.single r 1) i * w r := by
  have hw : w = ∑ r : Fin D', w r • Pi.single r (1 : k) := by
    ext r
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hw]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun r _ => mul_comm _ _

/-- The `k`-algebra homomorphism `MvPolynomial (Fin D) k →ₐ[k] MvPolynomial (Fin D') k` pulling
back polynomials along the affine map `w ↦ L w + s`. -/
def mvPolyAffineHom {D D' : ℕ} (L : (Fin D' → k) →ₗ[k] (Fin D → k)) (s : Fin D → k) :
    MvPolynomial (Fin D) k →ₐ[k] MvPolynomial (Fin D') k :=
  MvPolynomial.aeval fun i =>
    (∑ r : Fin D', MvPolynomial.C (L (Pi.single r 1) i) * MvPolynomial.X r) + MvPolynomial.C (s i)

@[simp]
lemma mvPolyAffineHom_C {D D' : ℕ} (L : (Fin D' → k) →ₗ[k] (Fin D → k)) (s : Fin D → k)
    (c : k) :
    mvPolyAffineHom L s (MvPolynomial.C c) = MvPolynomial.C c :=
  MvPolynomial.aeval_C _ c

@[simp]
lemma mvPolyAffineHom_X {D D' : ℕ} (L : (Fin D' → k) →ₗ[k] (Fin D → k)) (s : Fin D → k)
    (i : Fin D) :
    mvPolyAffineHom L s (MvPolynomial.X i) =
      (∑ r : Fin D', MvPolynomial.C (L (Pi.single r 1) i) * MvPolynomial.X r) +
        MvPolynomial.C (s i) := by
  simp [mvPolyAffineHom]

@[simp]
lemma eval_mvPolyAffineHom {D D' : ℕ} (L : (Fin D' → k) →ₗ[k] (Fin D → k)) (s : Fin D → k)
    (w : Fin D' → k) (P : MvPolynomial (Fin D) k) :
    MvPolynomial.eval w (mvPolyAffineHom L s P) = MvPolynomial.eval (L w + s) P := by
  have h : (MvPolynomial.aeval w).comp (mvPolyAffineHom L s) = MvPolynomial.aeval (L w + s) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    simp [mvPolyAffineHom_X, linearMap_apply_eq_sum L w i]
  have hP := congrArg (fun φ => φ P) h
  simpa [MvPolynomial.aeval_def] using hP

lemma mvPolyAffineHom_id (D : ℕ) :
    mvPolyAffineHom (k := k) (LinearMap.id : (Fin D → k) →ₗ[k] (Fin D → k)) 0 =
      AlgHom.id k (MvPolynomial (Fin D) k) := by
  refine MvPolynomial.algHom_ext fun i => ?_
  simp only [mvPolyAffineHom_X, LinearMap.id_apply, Pi.zero_apply, map_zero, add_zero,
    AlgHom.id_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro r _ hri
    simp [Ne.symm hri]
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma mvPolyAffineHom_comp {D₁ D₂ D₃ : ℕ}
    (L₁ : (Fin D₁ → k) →ₗ[k] (Fin D₂ → k)) (s₁ : Fin D₂ → k)
    (L₂ : (Fin D₂ → k) →ₗ[k] (Fin D₃ → k)) (s₂ : Fin D₃ → k) :
    (mvPolyAffineHom L₁ s₁).comp (mvPolyAffineHom L₂ s₂) =
      mvPolyAffineHom (L₂.comp L₁) (L₂ s₁ + s₂) := by
  refine MvPolynomial.algHom_ext fun i => ?_
  simp only [AlgHom.comp_apply, mvPolyAffineHom_X, map_add, map_sum, map_mul,
    mvPolyAffineHom_C]
  have h1 :
      ∑ r : Fin D₂, MvPolynomial.C (L₂ (Pi.single r 1) i) *
        ((∑ j : Fin D₁, MvPolynomial.C (L₁ (Pi.single j 1) r) * MvPolynomial.X j) +
          MvPolynomial.C (s₁ r)) =
      (∑ j : Fin D₁, MvPolynomial.C (∑ r : Fin D₂, L₂ (Pi.single r 1) i * L₁ (Pi.single j 1) r) *
        MvPolynomial.X j) +
        MvPolynomial.C (∑ r : Fin D₂, L₂ (Pi.single r 1) i * s₁ r) := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, ← mul_assoc, ← map_mul,
      ← map_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, ← map_sum]
  rw [h1, add_assoc, ← map_add]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    congr 2
    exact (linearMap_apply_eq_sum L₂ (L₁ (Pi.single j 1)) i).symm
  · congr 1
    simp only [Pi.add_apply]
    rw [linearMap_apply_eq_sum L₂ s₁ i]

/-- The affine-linear `k`-algebra automorphism of `MvPolynomial (Fin D) k` induced by an invertible
linear map `T : (Fin D → k) ≃ₗ[k] (Fin D → k)` and shift `s : Fin D → k`. -/
def mvPolyAffineEquiv {D : ℕ} (T : (Fin D → k) ≃ₗ[k] (Fin D → k)) (s : Fin D → k) :
    MvPolynomial (Fin D) k ≃ₐ[k] MvPolynomial (Fin D) k :=
  AlgEquiv.ofAlgHom
    (mvPolyAffineHom T.toLinearMap s)
    (mvPolyAffineHom T.symm.toLinearMap (-T.symm s))
    (by
      rw [mvPolyAffineHom_comp]
      have hL : T.symm.toLinearMap.comp T.toLinearMap = LinearMap.id := by
        ext x i; simp
      have hs : T.symm s + (-T.symm s) = 0 := add_neg_cancel _
      rw [hL, show T.symm.toLinearMap s + -T.symm s = 0 from hs, mvPolyAffineHom_id])
    (by
      rw [mvPolyAffineHom_comp]
      have hL : T.toLinearMap.comp T.symm.toLinearMap = LinearMap.id := by
        ext x i; simp
      have hs : T (-T.symm s) + s = 0 := by simp
      rw [hL, show T.toLinearMap (-T.symm s) + s = 0 from hs, mvPolyAffineHom_id])

@[simp]
lemma mvPolyAffineEquiv_apply {D : ℕ} (T : (Fin D → k) ≃ₗ[k] (Fin D → k)) (s : Fin D → k)
    (P : MvPolynomial (Fin D) k) :
    mvPolyAffineEquiv T s P = mvPolyAffineHom T.toLinearMap s P :=
  rfl

@[simp]
lemma mvPolyAffineEquiv_symm_apply {D : ℕ} (T : (Fin D → k) ≃ₗ[k] (Fin D → k)) (s : Fin D → k)
    (P : MvPolynomial (Fin D) k) :
    (mvPolyAffineEquiv T s).symm P = mvPolyAffineHom T.symm.toLinearMap (-T.symm s) P :=
  rfl

/-- Pull back an affine hyperplane arrangement `A` along the affine map `w ↦ L w + s`. -/
def AffineHyperplaneArrangement.affinePullback {D D' K : ℕ}
    (A : AffineHyperplaneArrangement k D K)
    (L : (Fin D' → k) →ₗ[k] (Fin D → k)) (s : Fin D → k) :
    AffineHyperplaneArrangement k D' K where
  lin j r := ∑ i : Fin D, A.lin j i * L (Pi.single r 1) i
  const j := (∑ i : Fin D, A.lin j i * s i) + A.const j
  coeff j := A.coeff j

lemma AffineHyperplaneArrangement.mvPolyAffineHom_linearPoly {D D' K : ℕ}
    (A : AffineHyperplaneArrangement k D K)
    (L : (Fin D' → k) →ₗ[k] (Fin D → k)) (s : Fin D → k) (j : Fin K) :
    mvPolyAffineHom L s (A.linearPoly j) = (A.affinePullback L s).linearPoly j := by
  simp only [AffineHyperplaneArrangement.linearPoly, AffineHyperplaneArrangement.affinePullback,
    map_add, map_sum, map_mul, mvPolyAffineHom_C, mvPolyAffineHom_X]
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, ← mul_assoc, ← map_mul]
  rw [add_assoc, ← map_sum, ← map_add]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.sum_mul, ← map_sum]

lemma AffineHyperplaneArrangement.mvPolyAffineHom_prodPoly {D D' K : ℕ}
    (A : AffineHyperplaneArrangement k D K)
    (L : (Fin D' → k) →ₗ[k] (Fin D → k)) (s : Fin D → k) :
    mvPolyAffineHom L s A.prodPoly = (A.affinePullback L s).prodPoly := by
  simp [AffineHyperplaneArrangement.prodPoly, map_prod,
    AffineHyperplaneArrangement.mvPolyAffineHom_linearPoly]

lemma AffineHyperplaneArrangement.evalPhase_affinePullback {D D' K : ℕ}
    (A : AffineHyperplaneArrangement k D K)
    (L : (Fin D' → k) →ₗ[k] (Fin D → k)) (s : Fin D → k) (w : Fin D' → k) :
    (A.affinePullback L s).evalPhase w = A.evalPhase (L w + s) := by
  unfold AffineHyperplaneArrangement.evalPhase
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  have hsum : ∑ r : Fin D', (∑ i : Fin D, A.lin j i * L (Pi.single r 1) i) * w r =
      ∑ i : Fin D, A.lin j i * L w i := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [linearMap_apply_eq_sum L w i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  dsimp only [AffineHyperplaneArrangement.affinePullback]
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  rw [hsum, add_assoc]

lemma AffineHyperplaneArrangement.affinePullback_id {D K : ℕ}
    (A : AffineHyperplaneArrangement k D K) :
    A.affinePullback (LinearMap.id : (Fin D → k) →ₗ[k] (Fin D → k)) 0 = A := by
  cases A with
  | mk lin const coeff =>
    simp only [AffineHyperplaneArrangement.affinePullback, LinearMap.id_apply, Pi.zero_apply,
      mul_zero, Finset.sum_const_zero, zero_add]
    congr 1
    ext j r
    rw [Finset.sum_eq_single r]
    · simp
    · intro i _ hir
      simp [Pi.single_eq_of_ne hir]
    · intro hr; exact absurd (Finset.mem_univ r) hr

lemma AffineHyperplaneArrangement.affinePullback_comp {D₁ D₂ D₃ K : ℕ}
    (A : AffineHyperplaneArrangement k D₃ K)
    (L₁ : (Fin D₁ → k) →ₗ[k] (Fin D₂ → k)) (s₁ : Fin D₂ → k)
    (L₂ : (Fin D₂ → k) →ₗ[k] (Fin D₃ → k)) (s₂ : Fin D₃ → k) :
    (A.affinePullback L₂ s₂).affinePullback L₁ s₁ =
      A.affinePullback (L₂.comp L₁) (L₂ s₁ + s₂) := by
  cases A with
  | mk lin const coeff =>
    simp only [AffineHyperplaneArrangement.affinePullback, LinearMap.comp_apply, Pi.add_apply]
    congr 1
    · ext j r
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [linearMap_apply_eq_sum L₂ (L₁ (Pi.single r 1)) i, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => by ring
    · ext j
      simp only [Finset.sum_mul, mul_add, Finset.sum_add_distrib]
      rw [← add_assoc]
      congr 1
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [linearMap_apply_eq_sum L₂ s₁ i, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => by ring

/-- The induced `k`-algebra map `A.complementRing →ₐ[k] (A.affinePullback L s).complementRing`. -/
def AffineHyperplaneArrangement.affinePullbackAlgHom {D D' K : ℕ}
    (A : AffineHyperplaneArrangement k D K)
    (L : (Fin D' → k) →ₗ[k] (Fin D → k)) (s : Fin D → k) :
    A.complementRing →ₐ[k] (A.affinePullback L s).complementRing :=
  IsLocalization.Away.liftAlgHom (S := A.complementRing) A.prodPoly
    (f := (IsScalarTower.toAlgHom k (MvPolynomial (Fin D') k)
      (A.affinePullback L s).complementRing).comp (mvPolyAffineHom L s))
    (by
      change IsUnit (algebraMap (MvPolynomial (Fin D') k) (A.affinePullback L s).complementRing
        (mvPolyAffineHom L s A.prodPoly))
      rw [A.mvPolyAffineHom_prodPoly L s]
      exact IsLocalization.Away.algebraMap_isUnit (A.affinePullback L s).prodPoly)

@[simp]
lemma AffineHyperplaneArrangement.affinePullbackAlgHom_algebraMap {D D' K : ℕ}
    (A : AffineHyperplaneArrangement k D K)
    (L : (Fin D' → k) →ₗ[k] (Fin D → k)) (s : Fin D → k) (P : MvPolynomial (Fin D) k) :
    A.affinePullbackAlgHom L s (algebraMap (MvPolynomial (Fin D) k) A.complementRing P) =
      algebraMap (MvPolynomial (Fin D') k) (A.affinePullback L s).complementRing
        (mvPolyAffineHom L s P) := by
  simp [AffineHyperplaneArrangement.affinePullbackAlgHom]

@[simp]
lemma AffineHyperplaneArrangement.affinePullbackAlgHom_phaseElem {D D' K : ℕ}
    (A : AffineHyperplaneArrangement k D K)
    (L : (Fin D' → k) →ₗ[k] (Fin D → k)) (s : Fin D → k) :
    A.affinePullbackAlgHom L s A.phaseElem = (A.affinePullback L s).phaseElem := by
  unfold AffineHyperplaneArrangement.phaseElem
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, A.affinePullbackAlgHom_algebraMap]
  have hC : mvPolyAffineHom L s (MvPolynomial.C (A.coeff j)) =
      MvPolynomial.C ((A.affinePullback L s).coeff j) := by
    simp [mvPolyAffineHom, AffineHyperplaneArrangement.affinePullback]
  rw [hC]
  congr 1
  exact map_unit_inv_eq (A.affinePullbackAlgHom L s).toRingHom
    (by
      change A.affinePullbackAlgHom L s
          (algebraMap (MvPolynomial (Fin D) k) A.complementRing (A.linearPoly j)) = _
      rw [A.affinePullbackAlgHom_algebraMap, A.mvPolyAffineHom_linearPoly L s j])
    (A.linearPoly_isUnit j) ((A.affinePullback L s).linearPoly_isUnit j)

/-- An invertible affine-linear coordinate change `T, s` induces a `k`-algebra isomorphism
`A.complementRing ≃ₐ[k] (A.affinePullback T.toLinearMap s).complementRing` sending `A.phaseElem`
to `(A.affinePullback T.toLinearMap s).phaseElem`. -/
def AffineHyperplaneArrangement.affineTransformEquiv {D K : ℕ}
    (A : AffineHyperplaneArrangement k D K)
    (T : (Fin D → k) ≃ₗ[k] (Fin D → k)) (s : Fin D → k) :
    A.complementRing ≃ₐ[k] (A.affinePullback T.toLinearMap s).complementRing := by
  let A' := A.affinePullback T.toLinearMap s
  have hback : A'.affinePullback T.symm.toLinearMap (-T.symm s) = A := by
    rw [AffineHyperplaneArrangement.affinePullback_comp]
    have hL : T.toLinearMap.comp T.symm.toLinearMap = LinearMap.id := by
      ext x i; simp
    have hs : T (-T.symm s) + s = 0 := by simp
    rw [hL, show T.toLinearMap (-T.symm s) + s = 0 from hs,
      AffineHyperplaneArrangement.affinePullback_id]
  have hinvUnit : IsUnit
      (((IsScalarTower.toAlgHom k (MvPolynomial (Fin D) k) A.complementRing).comp
        (mvPolyAffineHom T.symm.toLinearMap (-T.symm s))).toRingHom A'.prodPoly) := by
    change IsUnit (algebraMap (MvPolynomial (Fin D) k) A.complementRing
      (mvPolyAffineHom T.symm.toLinearMap (-T.symm s) A'.prodPoly))
    rw [A'.mvPolyAffineHom_prodPoly, hback]
    exact IsLocalization.Away.algebraMap_isUnit A.prodPoly
  let invHom : A'.complementRing →ₐ[k] A.complementRing :=
    IsLocalization.Away.liftAlgHom (S := A'.complementRing) A'.prodPoly
      (f := (IsScalarTower.toAlgHom k (MvPolynomial (Fin D) k) A.complementRing).comp
        (mvPolyAffineHom T.symm.toLinearMap (-T.symm s)))
      hinvUnit
  have hinv_eq : ∀ P : MvPolynomial (Fin D) k,
      invHom (algebraMap (MvPolynomial (Fin D) k) A'.complementRing P) =
        algebraMap (MvPolynomial (Fin D) k) A.complementRing
          (mvPolyAffineHom T.symm.toLinearMap (-T.symm s) P) := fun P =>
    IsLocalization.Away.lift_eq A'.prodPoly hinvUnit P
  refine AlgEquiv.ofAlgHom (A.affinePullbackAlgHom T.toLinearMap s) invHom ?_ ?_
  · refine IsLocalization.algHom_ext (Submonoid.powers A'.prodPoly) ?_
    refine MvPolynomial.algHom_ext fun i => ?_
    change A.affinePullbackAlgHom T.toLinearMap s
      (invHom (algebraMap (MvPolynomial (Fin D) k) A'.complementRing (MvPolynomial.X i))) =
      algebraMap (MvPolynomial (Fin D) k) A'.complementRing (MvPolynomial.X i)
    rw [hinv_eq, A.affinePullbackAlgHom_algebraMap]
    have hcomp := congrArg (fun φ => φ (MvPolynomial.X i)) (mvPolyAffineHom_comp
      T.toLinearMap s T.symm.toLinearMap (-T.symm s))
    have hL : T.symm.toLinearMap.comp T.toLinearMap = LinearMap.id := by
      ext x j; simp
    have hs : T.symm.toLinearMap s + -T.symm s = 0 := add_neg_cancel _
    rw [hL, hs, mvPolyAffineHom_id] at hcomp
    simpa using congrArg (algebraMap (MvPolynomial (Fin D) k) A'.complementRing) hcomp
  · refine IsLocalization.algHom_ext (Submonoid.powers A.prodPoly) ?_
    refine MvPolynomial.algHom_ext fun i => ?_
    change invHom (A.affinePullbackAlgHom T.toLinearMap s
      (algebraMap (MvPolynomial (Fin D) k) A.complementRing (MvPolynomial.X i))) =
      algebraMap (MvPolynomial (Fin D) k) A.complementRing (MvPolynomial.X i)
    rw [A.affinePullbackAlgHom_algebraMap, hinv_eq]
    have hcomp := congrArg (fun φ => φ (MvPolynomial.X i)) (mvPolyAffineHom_comp
      T.symm.toLinearMap (-T.symm s) T.toLinearMap s)
    have hL : T.toLinearMap.comp T.symm.toLinearMap = LinearMap.id := by
      ext x j; simp
    have hs : T.toLinearMap (-T.symm s) + s = 0 := by simp
    rw [hL, hs, mvPolyAffineHom_id] at hcomp
    simpa using congrArg (algebraMap (MvPolynomial (Fin D) k) A.complementRing) hcomp

@[simp]
lemma AffineHyperplaneArrangement.affineTransformEquiv_algebraMap {D K : ℕ}
    (A : AffineHyperplaneArrangement k D K)
    (T : (Fin D → k) ≃ₗ[k] (Fin D → k)) (s : Fin D → k) (P : MvPolynomial (Fin D) k) :
    A.affineTransformEquiv T s (algebraMap (MvPolynomial (Fin D) k) A.complementRing P) =
      algebraMap (MvPolynomial (Fin D) k) (A.affinePullback T.toLinearMap s).complementRing
        (mvPolyAffineEquiv T s P) :=
  A.affinePullbackAlgHom_algebraMap T.toLinearMap s P

@[simp]
lemma AffineHyperplaneArrangement.affineTransformEquiv_phaseElem {D K : ℕ}
    (A : AffineHyperplaneArrangement k D K)
    (T : (Fin D → k) ≃ₗ[k] (Fin D → k)) (s : Fin D → k) :
    A.affineTransformEquiv T s A.phaseElem = (A.affinePullback T.toLinearMap s).phaseElem :=
  A.affinePullbackAlgHom_phaseElem T.toLinearMap s

/-- Given a nonzero covector `v : Fin (D' + 1) → k`, construct an explicit linear automorphism `T`
of `Fin (D' + 1) → k` such that `∑ i, v i * (T w) i = w 0` for all `w`. -/
def coordChangeToZero {D' : ℕ} (v : Fin (D' + 1) → k) (hv : v ≠ 0) :
    (Fin (D' + 1) → k) ≃ₗ[k] (Fin (D' + 1) → k) := by
  let i₀ : Fin (D' + 1) := (Function.ne_iff.mp hv).choose
  have hi₀ : v i₀ ≠ 0 := (Function.ne_iff.mp hv).choose_spec
  let toFun : (Fin (D' + 1) → k) → (Fin (D' + 1) → k) := fun w i =>
    match finSuccEquiv' i₀ i with
    | none => (v i₀)⁻¹ * (w 0 - ∑ r : Fin D', v (i₀.succAbove r) * w r.succ)
    | some r => w r.succ
  let invFun : (Fin (D' + 1) → k) → (Fin (D' + 1) → k) := fun x =>
    Fin.cons (∑ i : Fin (D' + 1), v i * x i) (fun r : Fin D' => x (i₀.succAbove r))
  refine
    { toFun := toFun
      invFun := invFun
      map_add' := fun w₁ w₂ => by
        ext i
        dsimp only [toFun, Pi.add_apply]
        cases finSuccEquiv' i₀ i with
        | none =>
          simp only [mul_add, Finset.sum_add_distrib]
          ring
        | some r => rfl
      map_smul' := fun c w => by
        ext i
        dsimp only [toFun, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        cases finSuccEquiv' i₀ i with
        | none =>
          have hsum : ∑ r : Fin D', v (i₀.succAbove r) * (c * w r.succ) =
              c * ∑ r : Fin D', v (i₀.succAbove r) * w r.succ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => by ring
          rw [hsum]
          ring
        | some r => rfl
      left_inv := fun w => by
        ext j
        refine Fin.cases ?_ (fun r => ?_) j
        · dsimp only [invFun, Fin.cons_zero]
          rw [Fin.sum_univ_succAbove _ i₀]
          have h0 : toFun w i₀ =
              (v i₀)⁻¹ * (w 0 - ∑ r : Fin D', v (i₀.succAbove r) * w r.succ) := by
            simp [toFun, finSuccEquiv']
          have hsucc : ∀ r : Fin D', toFun w (i₀.succAbove r) = w r.succ := fun r => by
            simp [toFun, finSuccEquiv']
          simp only [h0, hsucc]
          rw [← mul_assoc, mul_inv_cancel₀ hi₀, one_mul, sub_add_cancel]
          rfl
        · dsimp only [invFun, Fin.cons_succ]
          simp [toFun, finSuccEquiv']
      right_inv := fun x => by
        ext i
        refine Fin.succAboveCases i₀ ?_ (fun r => ?_) i
        · have h0 : toFun (invFun x) i₀ =
              (v i₀)⁻¹ * ((∑ j : Fin (D' + 1), v j * x j) -
                ∑ r : Fin D', v (i₀.succAbove r) * x (i₀.succAbove r)) := by
            simp [toFun, invFun, finSuccEquiv']
          rw [h0, Fin.sum_univ_succAbove _ i₀, add_sub_cancel_right, ← mul_assoc,
            inv_mul_cancel₀ hi₀, one_mul]
        · simp [toFun, invFun, finSuccEquiv'] }

lemma dot_coordChangeToZero {D' : ℕ} (v : Fin (D' + 1) → k) (hv : v ≠ 0) (w : Fin (D' + 1) → k) :
    ∑ i : Fin (D' + 1), v i * coordChangeToZero v hv w i = w 0 := by
  have h := congrFun ((coordChangeToZero v hv).symm_apply_apply w) 0
  simpa [coordChangeToZero] using h

/-- Explicit shift vector `s` satisfying `(∑ i, v i * s i) + c = 0`. -/
def coordChangeShift {D' : ℕ} (v : Fin (D' + 1) → k) (hv : v ≠ 0) (c : k) :
    Fin (D' + 1) → k :=
  coordChangeToZero v hv (Pi.single 0 (-c))

lemma dot_coordChangeShift {D' : ℕ} (v : Fin (D' + 1) → k) (hv : v ≠ 0) (c : k) :
    (∑ i : Fin (D' + 1), v i * coordChangeShift v hv c i) + c = 0 := by
  rw [coordChangeShift, dot_coordChangeToZero, Pi.single_eq_same, neg_add_cancel]

/-- Transforming `A` by `coordChangeToZero (A.lin j₀) hj₀` and `coordChangeShift` sends
`A.linearPoly j₀` to `MvPolynomial.X 0`. -/
lemma AffineHyperplaneArrangement.affinePullback_coordChangeToZero_linearPoly {D' K : ℕ}
    (A : AffineHyperplaneArrangement k (D' + 1) K) (j₀ : Fin K) (hj₀ : A.lin j₀ ≠ 0) :
    (A.affinePullback (coordChangeToZero (A.lin j₀) hj₀).toLinearMap
      (coordChangeShift (A.lin j₀) hj₀ (A.const j₀))).linearPoly j₀ = MvPolynomial.X 0 := by
  dsimp only [AffineHyperplaneArrangement.linearPoly, AffineHyperplaneArrangement.affinePullback]
  rw [dot_coordChangeShift (A.lin j₀) hj₀ (A.const j₀), map_zero, add_zero]
  rw [Finset.sum_eq_single (0 : Fin (D' + 1))]
  · have h0 : ∑ i : Fin (D' + 1),
        A.lin j₀ i * (coordChangeToZero (A.lin j₀) hj₀).toLinearMap (Pi.single 0 1) i = 1 := by
      simpa using dot_coordChangeToZero (A.lin j₀) hj₀ (Pi.single 0 1)
    rw [h0, map_one, one_mul]
  · intro r _ hr0
    have hr : ∑ i : Fin (D' + 1),
        A.lin j₀ i * (coordChangeToZero (A.lin j₀) hj₀).toLinearMap (Pi.single r 1) i = 0 := by
      simpa [Pi.single_eq_of_ne hr0.symm] using
        dot_coordChangeToZero (A.lin j₀) hj₀ (Pi.single r 1)
    rw [hr, map_zero, zero_mul]
  · intro h0; exact absurd (Finset.mem_univ 0) h0

/-- If hyperplane `j₀` has nonzero linear part (`A.lin j₀ ≠ 0`) in dimension `D' + 1`, an explicit
affine-linear coordinate change transforms `A` into an arrangement `A'` with
`A'.linearPoly j₀ = MvPolynomial.X 0` and an explicit isomorphism `A.complementRing ≃ₐ[k] A'.complementRing`
preserving `phaseElem`. -/
theorem exists_affineTransform_linearPoly_eq_X0 {D' K : ℕ}
    (A : AffineHyperplaneArrangement k (D' + 1) K) (j₀ : Fin K) (hj₀ : A.lin j₀ ≠ 0) :
    ∃ (T : (Fin (D' + 1) → k) ≃ₗ[k] (Fin (D' + 1) → k)) (s : Fin (D' + 1) → k),
      (A.affinePullback T.toLinearMap s).linearPoly j₀ = MvPolynomial.X 0 ∧
      A.affineTransformEquiv T s A.phaseElem = (A.affinePullback T.toLinearMap s).phaseElem :=
  ⟨coordChangeToZero (A.lin j₀) hj₀, coordChangeShift (A.lin j₀) hj₀ (A.const j₀),
    A.affinePullback_coordChangeToZero_linearPoly j₀ hj₀,
    A.affineTransformEquiv_phaseElem _ _⟩

end AffineCoordinateChange

/-! ### General First-Coordinate Substitution, Quotient-Localization, and Smooth Projection -/

section FirstCoordMachinery

variable {k : Type u} [Field k]

/-- Transport `Localization.Away f` across an equality `f = g`. -/
def localizationAwayCongr {R : Type u} [CommRing R] [Algebra k R] {f g : R} (h : f = g) :
    Localization.Away f ≃ₐ[k] Localization.Away g :=
  h ▸ AlgEquiv.refl

@[simp]
lemma localizationAwayCongr_algebraMap {R : Type u} [CommRing R] [Algebra k R]
    {f g : R} (h : f = g) (r : R) :
    localizationAwayCongr (k := k) h (algebraMap R (Localization.Away f) r) =
      algebraMap R (Localization.Away g) r := by
  subst h
  rfl

/-- Substitute `X 0 ↦ t₀` and `X (r.succ) ↦ X r` on `MvPolynomial (Fin (D' + 1)) k`. -/
def substFirstCoord {D' : ℕ} (t₀ : k) :
    MvPolynomial (Fin (D' + 1)) k →ₐ[k] MvPolynomial (Fin D') k :=
  MvPolynomial.aeval (Fin.cons (MvPolynomial.C t₀) MvPolynomial.X)

@[simp]
lemma substFirstCoord_C {D' : ℕ} (t₀ c : k) :
    substFirstCoord (D' := D') t₀ (MvPolynomial.C c) = MvPolynomial.C c :=
  MvPolynomial.aeval_C _ c

@[simp]
lemma substFirstCoord_X_zero {D' : ℕ} (t₀ : k) :
    substFirstCoord (D' := D') t₀ (MvPolynomial.X 0) = MvPolynomial.C t₀ := by
  simp [substFirstCoord]

@[simp]
lemma substFirstCoord_X_succ {D' : ℕ} (t₀ : k) (r : Fin D') :
    substFirstCoord (D' := D') t₀ (MvPolynomial.X r.succ) = MvPolynomial.X r := by
  simp [substFirstCoord]

lemma substFirstCoord_comp_rename_succ {D' : ℕ} (t₀ : k) :
    (substFirstCoord (D' := D') t₀).comp (MvPolynomial.rename Fin.succ) =
      AlgHom.id k (MvPolynomial (Fin D') k) := by
  refine MvPolynomial.algHom_ext fun r => ?_
  simp

lemma substFirstCoord_surjective {D' : ℕ} (t₀ : k) :
    Function.Surjective (substFirstCoord (k := k) (D' := D') t₀) := fun Q =>
  ⟨MvPolynomial.rename Fin.succ Q, by
    simpa using congrArg (fun φ => φ Q) (substFirstCoord_comp_rename_succ (k := k) (D' := D') t₀)⟩

lemma substFirstCoord_eq_eval_finSuccEquiv {D' : ℕ} (t₀ : k) (P : MvPolynomial (Fin (D' + 1)) k) :
    substFirstCoord t₀ P =
      Polynomial.eval (MvPolynomial.C t₀) (MvPolynomial.finSuccEquiv k D' P) := by
  let ev : Polynomial (MvPolynomial (Fin D') k) →ₐ[k] MvPolynomial (Fin D') k :=
    { Polynomial.evalRingHom (MvPolynomial.C t₀) with
      commutes' := fun c => by simp }
  have h : substFirstCoord (k := k) (D' := D') t₀ =
      ev.comp (MvPolynomial.finSuccEquiv k D').toAlgHom := by
    refine MvPolynomial.algHom_ext fun i => ?_
    refine Fin.cases ?_ (fun r => ?_) i
    · simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, substFirstCoord_X_zero,
        MvPolynomial.finSuccEquiv_X_zero]
      exact Polynomial.eval_X.symm
    · simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, substFirstCoord_X_succ,
        MvPolynomial.finSuccEquiv_X_succ]
      exact Polynomial.eval_C.symm
  exact congrArg (fun φ => φ P) h

/-- The kernel of `substFirstCoord t₀` is `Ideal.span {X 0 - C t₀}`. -/
theorem ker_substFirstCoord {D' : ℕ} (t₀ : k) :
    RingHom.ker (substFirstCoord (k := k) (D' := D') t₀).toRingHom =
      Ideal.span {MvPolynomial.X 0 - MvPolynomial.C t₀} := by
  ext P
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    substFirstCoord_eq_eval_finSuccEquiv, ← Polynomial.IsRoot.def,
    ← Polynomial.dvd_iff_isRoot, Ideal.mem_span_singleton]
  have hX : MvPolynomial.finSuccEquiv k D' (MvPolynomial.X 0 - MvPolynomial.C t₀) =
      Polynomial.X - Polynomial.C (MvPolynomial.C t₀) := by
    rw [map_sub, MvPolynomial.finSuccEquiv_X_zero, ← MvPolynomial.algebraMap_eq,
      AlgEquiv.commutes]
    rfl
  rw [← hX]
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨(MvPolynomial.finSuccEquiv k D').symm q, ?_⟩
    apply (MvPolynomial.finSuccEquiv k D').injective
    simp [hq]
  · rintro ⟨q, rfl⟩
    exact ⟨MvPolynomial.finSuccEquiv k D' q, by simp⟩

/-- Quotienting `Localization.Away G` by the image of `Ideal.span {L} = ker f` (for a surjective
`k`-algebra map `f : R →ₐ[k] R'`) gives `Localization.Away (f G)`. -/
def localizationQuotientAwayEquiv {R R' : Type u} [CommRing R] [CommRing R']
    [Algebra k R] [Algebra k R'] (f : R →ₐ[k] R') (hf : Function.Surjective f)
    (L G : R) (hker : RingHom.ker f.toRingHom = Ideal.span {L}) :
    (Localization.Away G ⧸ Ideal.span (Set.singleton (algebraMap R (Localization.Away G) L))) ≃ₐ[k]
      Localization.Away (f G) := by
  let I : Ideal (Localization.Away G) :=
    Ideal.span (Set.singleton (algebraMap R (Localization.Away G) L))
  let hmap : Localization.Away G →ₐ[k] Localization.Away (f G) :=
    IsLocalization.Away.liftAlgHom (S := Localization.Away G) G
      (f := (IsScalarTower.toAlgHom k R' (Localization.Away (f G))).comp f)
      (by
        change IsUnit (algebraMap R' (Localization.Away (f G)) (f G))
        exact IsLocalization.Away.algebraMap_isUnit (f G))
  have hmap_apply : ∀ r : R,
      hmap (algebraMap R (Localization.Away G) r) =
        algebraMap R' (Localization.Away (f G)) (f r) := fun r => by
    simp [hmap]
  have hI : ∀ x : Localization.Away G, x ∈ I → hmap x = 0 := by
    intro x hx
    change x ∈ Ideal.span {algebraMap R (Localization.Away G) L} at hx
    rw [Ideal.mem_span_singleton] at hx
    obtain ⟨q, rfl⟩ := hx
    have hL0 : f L = 0 := by
      have hmem : L ∈ RingHom.ker f.toRingHom := by
        rw [hker]
        exact Ideal.subset_span rfl
      simpa using hmem
    rw [map_mul, hmap_apply L, hL0, map_zero, zero_mul]
  let toAlg : (Localization.Away G ⧸ I) →ₐ[k] Localization.Away (f G) :=
    Ideal.Quotient.liftₐ I hmap hI
  let compMk : R →ₐ[k] (Localization.Away G ⧸ I) :=
    (Ideal.Quotient.mkₐ k I).comp (IsScalarTower.toAlgHom k R (Localization.Away G))
  have hcomp_ker : ∀ r : R, r ∈ RingHom.ker f.toRingHom → compMk r = 0 := by
    intro r hr
    rw [hker, Ideal.mem_span_singleton] at hr
    obtain ⟨q, rfl⟩ := hr
    change Ideal.Quotient.mk I (algebraMap R (Localization.Away G) (L * q)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, map_mul]
    exact Ideal.mul_mem_right _ I (Ideal.subset_span rfl)
  let baseToQuot : R' →ₐ[k] (Localization.Away G ⧸ I) :=
    f.liftOfSurjective hf compMk hcomp_ker
  have hbase_f : ∀ r : R, baseToQuot (f r) =
      Ideal.Quotient.mk I (algebraMap R (Localization.Away G) r) := fun r =>
    AlgHom.liftOfSurjective_apply f hf compMk hcomp_ker r
  let invAlg : Localization.Away (f G) →ₐ[k] (Localization.Away G ⧸ I) :=
    IsLocalization.Away.liftAlgHom (S := Localization.Away (f G)) (f G) (f := baseToQuot)
      (by
        rw [hbase_f G]
        exact (IsLocalization.Away.algebraMap_isUnit G).map (Ideal.Quotient.mk I))
  refine AlgEquiv.ofAlgHom toAlg invAlg ?_ ?_
  · refine IsLocalization.algHom_ext (Submonoid.powers (f G)) ?_
    refine AlgHom.ext fun r' => ?_
    obtain ⟨r, rfl⟩ := hf r'
    change toAlg (invAlg (algebraMap R' (Localization.Away (f G)) (f r))) =
      algebraMap R' (Localization.Away (f G)) (f r)
    have h1 : invAlg (algebraMap R' (Localization.Away (f G)) (f r)) =
        Ideal.Quotient.mk I (algebraMap R (Localization.Away G) r) := by
      simpa [invAlg] using hbase_f r
    rw [h1]
    exact hmap_apply r
  · refine Ideal.Quotient.algHom_ext k ?_
    refine IsLocalization.algHom_ext (Submonoid.powers G) ?_
    refine AlgHom.ext fun r => ?_
    change invAlg (toAlg (Ideal.Quotient.mk I (algebraMap R (Localization.Away G) r))) =
      Ideal.Quotient.mk I (algebraMap R (Localization.Away G) r)
    have h1 : toAlg (Ideal.Quotient.mk I (algebraMap R (Localization.Away G) r)) =
        algebraMap R' (Localization.Away (f G)) (f r) := hmap_apply r
    rw [h1]
    simpa [invAlg] using hbase_f r

@[simp]
lemma localizationQuotientAwayEquiv_mk_algebraMap {R R' : Type u} [CommRing R] [CommRing R']
    [Algebra k R] [Algebra k R'] (f : R →ₐ[k] R') (hf : Function.Surjective f)
    (L G : R) (hker : RingHom.ker f.toRingHom = Ideal.span {L}) (r : R) :
    localizationQuotientAwayEquiv f hf L G hker
        (Ideal.Quotient.mk _ (algebraMap R (Localization.Away G) r)) =
      algebraMap R' (Localization.Away (f G)) (f r) := by
  unfold localizationQuotientAwayEquiv
  dsimp only [AlgEquiv.ofAlgHom_apply, Ideal.Quotient.liftₐ_apply, Ideal.Quotient.lift_mk]
  exact IsLocalization.Away.lift_eq (S := Localization.Away G) G
    (g := ((IsScalarTower.toAlgHom k R' (Localization.Away (f G))).comp f).toRingHom)
    (by
      change IsUnit (algebraMap R' (Localization.Away (f G)) (f G))
      exact IsLocalization.Away.algebraMap_isUnit (f G)) r

/-- Split off the 0-th variable of `MvPolynomial (Fin (D' + 1)) k` into the coefficient polynomial
ring `Polynomial k`. -/
def mvPolySplitFirstEquiv (D' : ℕ) :
    MvPolynomial (Fin (D' + 1)) k ≃ₐ[k] MvPolynomial (Fin D') (Polynomial k) :=
  (MvPolynomial.renameEquiv k (finSuccEquiv D')).trans (MvPolynomial.optionEquivRight k (Fin D'))

@[simp]
lemma mvPolySplitFirstEquiv_X_zero (D' : ℕ) :
    mvPolySplitFirstEquiv (k := k) D' (MvPolynomial.X 0) = MvPolynomial.C Polynomial.X := by
  simp [mvPolySplitFirstEquiv]

@[simp]
lemma mvPolySplitFirstEquiv_X_succ (D' : ℕ) (r : Fin D') :
    mvPolySplitFirstEquiv (k := k) D' (MvPolynomial.X r.succ) = MvPolynomial.X r := by
  simp [mvPolySplitFirstEquiv]

@[simp]
lemma mvPolySplitFirstEquiv_aeval_X0 (D' : ℕ) (p : Polynomial k) :
    mvPolySplitFirstEquiv (k := k) D' (Polynomial.aeval (MvPolynomial.X 0) p) =
      MvPolynomial.C p := by
  let cHom : Polynomial k →ₐ[k] MvPolynomial (Fin D') (Polynomial k) :=
    { MvPolynomial.C with
      commutes' := fun c => by rfl }
  have h : (mvPolySplitFirstEquiv (k := k) D').toAlgHom.comp
      (Polynomial.aeval (MvPolynomial.X (0 : Fin (D' + 1)))) = cHom := by
    refine Polynomial.algHom_ext ?_
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Polynomial.aeval_X,
      mvPolySplitFirstEquiv_X_zero]
    rfl
  exact congrArg (fun φ => φ p) h

/-- `MvPolynomial (Fin D') (Localization.Away P)` is the localization of
`MvPolynomial (Fin D') (Polynomial k)` away from `MvPolynomial.C P`. -/
lemma isLocalization_mvPolynomial_away (D' : ℕ) (P : Polynomial k) :
    letI : Algebra (MvPolynomial (Fin D') (Polynomial k))
        (MvPolynomial (Fin D') (Localization.Away P)) :=
      (MvPolynomial.map (algebraMap (Polynomial k) (Localization.Away P))).toAlgebra
    IsLocalization.Away (MvPolynomial.C P : MvPolynomial (Fin D') (Polynomial k))
      (MvPolynomial (Fin D') (Localization.Away P)) := by
  let : Algebra (MvPolynomial (Fin D') (Polynomial k))
      (MvPolynomial (Fin D') (Localization.Away P)) :=
    (MvPolynomial.map (algebraMap (Polynomial k) (Localization.Away P))).toAlgebra
  refine IsLocalization.Away.mk (MvPolynomial.C P) ?_ ?_ ?_
  · change IsUnit (MvPolynomial.map (algebraMap (Polynomial k) (Localization.Away P))
      (MvPolynomial.C P))
    rw [MvPolynomial.map_C]
    exact (IsLocalization.Away.algebraMap_isUnit P).map MvPolynomial.C
  · intro z
    classical
    have hcoeff : ∀ m : Fin D' →₀ ℕ,
        ∃ n : ℕ, ∃ q : Polynomial k,
          z.coeff m * (algebraMap (Polynomial k) (Localization.Away P) P) ^ n =
            algebraMap (Polynomial k) (Localization.Away P) q := fun m => by
      obtain ⟨n, q, hq⟩ := IsLocalization.Away.surj P (z.coeff m)
      exact ⟨n, q, hq⟩
    let N : ℕ := z.support.sup fun m => (hcoeff m).choose
    let a : MvPolynomial (Fin D') (Polynomial k) :=
      ∑ m ∈ z.support, MvPolynomial.monomial m
        ((hcoeff m).choose_spec.choose * P ^ (N - (hcoeff m).choose))
    refine ⟨N, a, ?_⟩
    change z * (MvPolynomial.map (algebraMap (Polynomial k) (Localization.Away P))
        (MvPolynomial.C P)) ^ N =
      MvPolynomial.map (algebraMap (Polynomial k) (Localization.Away P)) a
    rw [MvPolynomial.map_C, ← map_pow]
    apply MvPolynomial.ext
    intro m
    rw [mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map,
      AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    by_cases hm : m ∈ z.support
    · rw [Finset.sum_eq_single m]
      · rw [MvPolynomial.coeff_monomial, ite_eq_left rfl, map_mul, map_pow]
        have hspec := (hcoeff m).choose_spec.choose_spec
        have hle : (hcoeff m).choose ≤ N := Finset.le_sup (f := fun m => (hcoeff m).choose) hm
        rw [← hspec, mul_comm (z.coeff m), mul_right_comm, ← pow_add, Nat.add_sub_cancel' hle]
      · intro m' _ hm'
        rw [MvPolynomial.coeff_monomial, ite_eq_right (fun h => absurd h hm')]
      · intro h; exact absurd hm h
    · have hz0 : z.coeff m = 0 := Finsupp.notMem_support_iff.mp hm
      rw [hz0, mul_zero]
      have hsum0 : ∑ x ∈ z.support,
          (MvPolynomial.monomial x ((hcoeff x).choose_spec.choose * P ^ (N - (hcoeff x).choose))).coeff m = 0 := by
        refine Finset.sum_eq_zero fun m' hm' => ?_
        rw [MvPolynomial.coeff_monomial, ite_eq_right (fun (h : m' = m) => hm (h ▸ hm'))]
      rw [hsum0, map_zero]
  · intro a b hab
    classical
    change MvPolynomial.map (algebraMap (Polynomial k) (Localization.Away P)) a =
      MvPolynomial.map (algebraMap (Polynomial k) (Localization.Away P)) b at hab
    have hcoeff : ∀ m : Fin D' →₀ ℕ,
        ∃ n : ℕ, P ^ n * a.coeff m = P ^ n * b.coeff m := fun m => by
      have hm := congrArg (fun p : MvPolynomial (Fin D') (Localization.Away P) => p.coeff m) hab
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map] at hm
      exact IsLocalization.Away.exists_of_eq P hm
    let S : Finset (Fin D' →₀ ℕ) := a.support ∪ b.support
    let N : ℕ := S.sup fun m => (hcoeff m).choose
    refine ⟨N, ?_⟩
    apply MvPolynomial.ext
    intro m
    rw [← map_pow, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul]
    by_cases hm : m ∈ S
    · have hle : (hcoeff m).choose ≤ N := Finset.le_sup (f := fun m => (hcoeff m).choose) hm
      have hspec := (hcoeff m).choose_spec
      calc P ^ N * a.coeff m
          = P ^ (N - (hcoeff m).choose) * (P ^ (hcoeff m).choose * a.coeff m) := by
            rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
        _ = P ^ (N - (hcoeff m).choose) * (P ^ (hcoeff m).choose * b.coeff m) := by rw [hspec]
        _ = P ^ N * b.coeff m := by
            rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
    · have ha0 : a.coeff m = 0 :=
        Finsupp.notMem_support_iff.mp (fun h => hm (Finset.mem_union_left _ h))
      have hb0 : b.coeff m = 0 :=
        Finsupp.notMem_support_iff.mp (fun h => hm (Finset.mem_union_right _ h))
      rw [ha0, hb0]

/-- Canonical `k`-algebra map `Localization.Away P →ₐ[k] Localization.Away (Q * P(X 0))` sending
`X ↦ X 0`. -/
def firstCoordProjAlgHom {D' : ℕ} (P : Polynomial k) (Q : MvPolynomial (Fin (D' + 1)) k) :
    Localization.Away P →ₐ[k] Localization.Away (Q * Polynomial.aeval (MvPolynomial.X 0) P) :=
  IsLocalization.Away.liftAlgHom (S := Localization.Away P) P
    (f := (IsScalarTower.toAlgHom k (MvPolynomial (Fin (D' + 1)) k)
      (Localization.Away (Q * Polynomial.aeval (MvPolynomial.X 0) P))).comp
      (Polynomial.aeval (MvPolynomial.X 0)))
    (by
      change IsUnit (algebraMap (MvPolynomial (Fin (D' + 1)) k)
        (Localization.Away (Q * Polynomial.aeval (MvPolynomial.X 0) P))
        (Polynomial.aeval (MvPolynomial.X 0) P))
      exact isUnit_of_dvd_unit (map_dvd _ (dvd_mul_left _ _))
        (IsLocalization.Away.algebraMap_isUnit (Q * Polynomial.aeval (MvPolynomial.X 0) P)))

@[simp]
lemma firstCoordProjAlgHom_algebraMap {D' : ℕ} (P : Polynomial k)
    (Q : MvPolynomial (Fin (D' + 1)) k) (p : Polynomial k) :
    firstCoordProjAlgHom P Q (algebraMap (Polynomial k) (Localization.Away P) p) =
      algebraMap (MvPolynomial (Fin (D' + 1)) k)
        (Localization.Away (Q * Polynomial.aeval (MvPolynomial.X 0) P))
        (Polynomial.aeval (MvPolynomial.X 0) p) := by
  simp [firstCoordProjAlgHom]

/-- `Localization.Away (Q * P(X 0))` is standard smooth of relative dimension `D'` over
`Localization.Away P` via `firstCoordProjAlgHom P Q`. -/
theorem isStandardSmooth_firstCoordProj {D' : ℕ} (P : Polynomial k)
    (Q : MvPolynomial (Fin (D' + 1)) k) :
    letI : Algebra (Localization.Away P)
        (Localization.Away (Q * Polynomial.aeval (MvPolynomial.X 0) P)) :=
      (firstCoordProjAlgHom P Q).toAlgebra
    Algebra.IsStandardSmoothOfRelativeDimension D' (Localization.Away P)
      (Localization.Away (Q * Polynomial.aeval (MvPolynomial.X 0) P)) := by
  let B := Localization.Away P
  let G : MvPolynomial (Fin (D' + 1)) k := Q * Polynomial.aeval (MvPolynomial.X 0) P
  let A := Localization.Away G
  let : Algebra B A := (firstCoordProjAlgHom P Q).toAlgebra
  let R := MvPolynomial (Fin D') (Polynomial k)
  let RB := MvPolynomial (Fin D') B
  let : Algebra R RB := (MvPolynomial.map (algebraMap (Polynomial k) B)).toAlgebra
  have : IsLocalization.Away (MvPolynomial.C P : R) RB := isLocalization_mvPolynomial_away D' P
  let Q_R : R := mvPolySplitFirstEquiv D' Q
  let Q_B : RB := MvPolynomial.map (algebraMap (Polynomial k) B) Q_R
  let T := Localization.Away Q_B
  have : IsScalarTower R RB T := IsScalarTower.of_algebraMap_eq' rfl
  have hlocT : IsLocalization.Away (Q_R * MvPolynomial.C P : R) T :=
    IsLocalization.Away.mul RB T (MvPolynomial.C P) Q_R
  have hG_split : mvPolySplitFirstEquiv D' G = Q_R * MvPolynomial.C P := by
    simp [G, Q_R, map_mul]
  let toT : A →+* T :=
    IsLocalization.Away.lift (S := A) G
      (g := (algebraMap R T).comp (mvPolySplitFirstEquiv D').toRingHom)
      (by
        change IsUnit (algebraMap R T (mvPolySplitFirstEquiv D' G))
        rw [hG_split]
        exact IsLocalization.Away.algebraMap_isUnit (S := T) (Q_R * MvPolynomial.C P))
  let fromT : T →+* A :=
    IsLocalization.Away.lift (S := T) (Q_R * MvPolynomial.C P)
      (g := (algebraMap (MvPolynomial (Fin (D' + 1)) k) A).comp
        (mvPolySplitFirstEquiv D').symm.toRingHom)
      (by
        change IsUnit (algebraMap (MvPolynomial (Fin (D' + 1)) k) A
          ((mvPolySplitFirstEquiv D').symm (Q_R * MvPolynomial.C P)))
        rw [← hG_split, AlgEquiv.symm_apply_apply]
        exact IsLocalization.Away.algebraMap_isUnit G)
  have htoT_eq : ∀ r : MvPolynomial (Fin (D' + 1)) k,
      toT (algebraMap (MvPolynomial (Fin (D' + 1)) k) A r) =
        algebraMap R T (mvPolySplitFirstEquiv D' r) := fun r =>
    IsLocalization.Away.lift_eq G _ r
  have hfromT_eq : ∀ r : R,
      fromT (algebraMap R T r) =
        algebraMap (MvPolynomial (Fin (D' + 1)) k) A ((mvPolySplitFirstEquiv D').symm r) := fun r =>
    IsLocalization.Away.lift_eq (Q_R * MvPolynomial.C P) _ r
  have hto_from : toT.comp fromT = RingHom.id T := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (Q_R * MvPolynomial.C P)) ?_
    refine RingHom.ext fun r => ?_
    simp only [RingHom.comp_apply, RingHom.id_apply, hfromT_eq, htoT_eq,
      AlgEquiv.apply_symm_apply]
  have hfrom_to : fromT.comp toT = RingHom.id A := by
    refine IsLocalization.ringHom_ext (Submonoid.powers G) ?_
    refine RingHom.ext fun r => ?_
    simp only [RingHom.comp_apply, RingHom.id_apply, htoT_eq, hfromT_eq,
      AlgEquiv.symm_apply_apply]
  have hB_comm : ∀ b : B, fromT (algebraMap B T b) = algebraMap B A b := by
    have hhom : fromT.comp (algebraMap B T) = (firstCoordProjAlgHom P Q).toRingHom := by
      refine IsLocalization.ringHom_ext (Submonoid.powers P) ?_
      refine Polynomial.ringHom_ext ?_ ?_
      · intro c
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply k (Polynomial k) B,
          (firstCoordProjAlgHom P Q).commutes,
          IsScalarTower.algebraMap_apply k (MvPolynomial (Fin (D' + 1)) k) A,
          MvPolynomial.algebraMap_eq]
        have h1 : algebraMap B T (algebraMap k B c) =
            algebraMap R T (MvPolynomial.C (Polynomial.C c)) := by
          rw [IsScalarTower.algebraMap_apply B RB T, IsScalarTower.algebraMap_apply R RB T]
          congr 1
          change MvPolynomial.C (algebraMap k B c) =
            MvPolynomial.map (algebraMap (Polynomial k) B) (MvPolynomial.C (Polynomial.C c))
          rw [MvPolynomial.map_C, IsScalarTower.algebraMap_apply k (Polynomial k) B]
          rfl
        rw [h1, hfromT_eq]
        congr 1
        apply (mvPolySplitFirstEquiv D').injective
        rw [AlgEquiv.apply_symm_apply]
        symm
        change mvPolySplitFirstEquiv D' (algebraMap k (MvPolynomial (Fin (D' + 1)) k) c) = _
        rw [AlgEquiv.commutes]
        rfl
      · change fromT (algebraMap B T (algebraMap (Polynomial k) B Polynomial.X)) =
          firstCoordProjAlgHom P Q (algebraMap (Polynomial k) (Localization.Away P) Polynomial.X)
        rw [firstCoordProjAlgHom_algebraMap, Polynomial.aeval_X]
        have h1 : algebraMap B T (algebraMap (Polynomial k) B Polynomial.X) =
            algebraMap R T (MvPolynomial.C Polynomial.X) := by
          rw [IsScalarTower.algebraMap_apply B RB T, IsScalarTower.algebraMap_apply R RB T]
          congr 1
          change MvPolynomial.C (algebraMap (Polynomial k) B Polynomial.X) =
            MvPolynomial.map (algebraMap (Polynomial k) B) (MvPolynomial.C Polynomial.X)
          rw [MvPolynomial.map_C]
        rw [h1, hfromT_eq]
        congr 1
        apply (mvPolySplitFirstEquiv D').injective
        rw [AlgEquiv.apply_symm_apply, mvPolySplitFirstEquiv_X_zero]
    intro b
    exact congrArg (fun φ => φ b) hhom
  let e_B : T ≃ₐ[B] A :=
    { toFun := fromT
      invFun := toT
      left_inv := RingHom.congr_fun hto_from
      right_inv := RingHom.congr_fun hfrom_to
      map_mul' := fromT.map_mul'
      map_add' := fromT.map_add'
      commutes' := hB_comm }
  have : Algebra.IsStandardSmoothOfRelativeDimension D' B RB := inferInstance
  have : Algebra.IsStandardSmoothOfRelativeDimension 0 RB T :=
    Algebra.IsStandardSmoothOfRelativeDimension.localization_away Q_B
  have : Algebra.IsStandardSmoothOfRelativeDimension D' B T := by
    simpa using Algebra.IsStandardSmoothOfRelativeDimension.trans
      (R := B) (S := RB) (T := T) (n := D') (m := 0)
  exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv D' e_B

/-- The scheme morphism `Spec (Localization.Away (Q * P(X 0))) ⟶ Spec (Localization.Away P)`
is smooth of relative dimension `D'`. -/
theorem smoothOfRelativeDimension_firstCoordProj {D' : ℕ} (P : Polynomial k)
    (Q : MvPolynomial (Fin (D' + 1)) k) :
    SmoothOfRelativeDimension D'
      (Spec.map (CommRingCat.ofHom (firstCoordProjAlgHom P Q).toRingHom)) := by
  let : Algebra (Localization.Away P)
      (Localization.Away (Q * Polynomial.aeval (MvPolynomial.X 0) P)) :=
    (firstCoordProjAlgHom P Q).toAlgebra
  have hstd := isStandardSmooth_firstCoordProj P Q
  refine (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension D')).mpr ?_
  refine RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _ ?_
  exact (RingHom.isStandardSmoothOfRelativeDimension_algebraMap (n := D')).mpr hstd

/-- Evaluation `Localization.Away P →ₐ[k] k` at `t₀ : k` with `P(t₀) ≠ 0`. -/
def evalPolyAway {P : Polynomial k} (t₀ : k) (ht₀ : Polynomial.eval t₀ P ≠ 0) :
    Localization.Away P →ₐ[k] k :=
  IsLocalization.Away.liftAlgHom (S := Localization.Away P) P (f := Polynomial.aeval t₀)
    (by
      rw [show (Polynomial.aeval t₀ : Polynomial k →ₐ[k] k) P = Polynomial.eval t₀ P by
        simp [Polynomial.aeval_def]]
      exact isUnit_iff_ne_zero.mpr ht₀)

@[simp]
lemma evalPolyAway_algebraMap {P : Polynomial k} (t₀ : k) (ht₀ : Polynomial.eval t₀ P ≠ 0)
    (p : Polynomial k) :
    evalPolyAway t₀ ht₀ (algebraMap (Polynomial k) (Localization.Away P) p) =
      Polynomial.eval t₀ p := by
  simp [evalPolyAway]

/-- Substitution map `Localization.Away (Q * P(X 0)) →ₐ[k] Localization.Away (substFirstCoord t₀ Q)`
for `P(t₀) ≠ 0`. -/
def firstCoordFibreAlgHom {D' : ℕ} (P : Polynomial k) (Q : MvPolynomial (Fin (D' + 1)) k)
    (t₀ : k) (ht₀ : Polynomial.eval t₀ P ≠ 0) :
    Localization.Away (Q * Polynomial.aeval (MvPolynomial.X 0) P) →ₐ[k]
      Localization.Away (substFirstCoord t₀ Q) :=
  IsLocalization.Away.liftAlgHom
    (S := Localization.Away (Q * Polynomial.aeval (MvPolynomial.X 0) P))
    (Q * Polynomial.aeval (MvPolynomial.X 0) P)
    (f := (IsScalarTower.toAlgHom k (MvPolynomial (Fin D') k)
      (Localization.Away (substFirstCoord t₀ Q))).comp (substFirstCoord t₀))
    (by
      have hP : substFirstCoord (D' := D') t₀ (Polynomial.aeval (MvPolynomial.X 0) P) =
          MvPolynomial.C (Polynomial.eval t₀ P) := by
        have h : (substFirstCoord (D' := D') t₀).comp
            (Polynomial.aeval (MvPolynomial.X (0 : Fin (D' + 1)))) =
            (Algebra.ofId k (MvPolynomial (Fin D') k)).comp (Polynomial.aeval t₀) := by
          refine Polynomial.algHom_ext ?_
          simp [MvPolynomial.algebraMap_eq]
        simpa [MvPolynomial.algebraMap_eq] using congrArg (fun φ => φ P) h
      change IsUnit (algebraMap (MvPolynomial (Fin D') k)
        (Localization.Away (substFirstCoord t₀ Q))
        (substFirstCoord t₀ (Q * Polynomial.aeval (MvPolynomial.X 0) P)))
      rw [map_mul, hP, map_mul]
      refine IsUnit.mul (IsLocalization.Away.algebraMap_isUnit _) ?_
      exact (isUnit_iff_ne_zero.mpr ht₀).map
        ((algebraMap (MvPolynomial (Fin D') k) _).comp MvPolynomial.C))

@[simp]
lemma firstCoordFibreAlgHom_algebraMap {D' : ℕ} (P : Polynomial k)
    (Q : MvPolynomial (Fin (D' + 1)) k) (t₀ : k) (ht₀ : Polynomial.eval t₀ P ≠ 0)
    (r : MvPolynomial (Fin (D' + 1)) k) :
    firstCoordFibreAlgHom P Q t₀ ht₀
        (algebraMap (MvPolynomial (Fin (D' + 1)) k) _ r) =
      algebraMap (MvPolynomial (Fin D') k) _ (substFirstCoord t₀ r) := by
  simp [firstCoordFibreAlgHom]

lemma firstCoordFibreAlgHom_comp_proj {D' : ℕ} (P : Polynomial k)
    (Q : MvPolynomial (Fin (D' + 1)) k) (t₀ : k) (ht₀ : Polynomial.eval t₀ P ≠ 0) :
    (firstCoordFibreAlgHom P Q t₀ ht₀).comp (firstCoordProjAlgHom P Q) =
      (Algebra.ofId k (Localization.Away (substFirstCoord t₀ Q))).comp (evalPolyAway t₀ ht₀) := by
  refine IsLocalization.algHom_ext (Submonoid.powers P) ?_
  refine Polynomial.algHom_ext ?_
  change firstCoordFibreAlgHom P Q t₀ ht₀
      (firstCoordProjAlgHom P Q (algebraMap (Polynomial k) (Localization.Away P) Polynomial.X)) =
    algebraMap k (Localization.Away (substFirstCoord t₀ Q))
      (evalPolyAway t₀ ht₀ (algebraMap (Polynomial k) (Localization.Away P) Polynomial.X))
  rw [firstCoordProjAlgHom_algebraMap, Polynomial.aeval_X, firstCoordFibreAlgHom_algebraMap,
    substFirstCoord_X_zero, evalPolyAway_algebraMap, Polynomial.eval_X,
    ← MvPolynomial.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply k (MvPolynomial (Fin D') k)]

/-- Abstract helper for the algebraic fibre `k ⊗[B] A ≃+* F` avoiding `OreLocalization` module
diamonds on `Localization.Away`. -/
def firstCoordFibreTensorEquivAux {D' : ℕ} (P : Polynomial k)
    (Q : MvPolynomial (Fin (D' + 1)) k) (t₀ : k)
    {B A F : Type u} [CommRing B] [CommRing A] [CommRing F]
    [Algebra (Polynomial k) B] [IsLocalization.Away P B]
    [Algebra (MvPolynomial (Fin (D' + 1)) k) A]
    [IsLocalization.Away (Q * Polynomial.aeval (MvPolynomial.X 0) P) A]
    [Algebra (MvPolynomial (Fin D') k) F] [IsLocalization.Away (substFirstCoord t₀ Q) F]
    [Algebra k F] [IsScalarTower k (MvPolynomial (Fin D') k) F]
    [Algebra B k] [Algebra B A]
    (hev_C : ∀ c : k, algebraMap B k (algebraMap (Polynomial k) B (Polynomial.C c)) = c)
    (hev_X : algebraMap B k (algebraMap (Polynomial k) B Polynomial.X) = t₀)
    (hproj_C : ∀ c : k, algebraMap B A (algebraMap (Polynomial k) B (Polynomial.C c)) =
      algebraMap (MvPolynomial (Fin (D' + 1)) k) A (MvPolynomial.C c))
    (hproj_X : algebraMap B A (algebraMap (Polynomial k) B Polynomial.X) =
      algebraMap (MvPolynomial (Fin (D' + 1)) k) A (MvPolynomial.X 0))
    (fA : A →+* F)
    (hfA_eq : ∀ r : MvPolynomial (Fin (D' + 1)) k,
      fA (algebraMap (MvPolynomial (Fin (D' + 1)) k) A r) =
        algebraMap (MvPolynomial (Fin D') k) F (substFirstCoord t₀ r))
    (hfA_comm : ∀ b : B, fA (algebraMap B A b) = algebraMap k F (algebraMap B k b)) :
    (k ⊗[B] A) ≃+* F := by
  letI : Algebra B F := ((algebraMap k F).comp (algebraMap B k)).toAlgebra
  haveI : IsScalarTower B B F := IsScalarTower.of_algebraMap_eq' rfl
  let leftB : k →ₐ[B] F :=
    { algebraMap k F with commutes' := fun _ => rfl }
  let rightB : A →ₐ[B] F :=
    { fA with commutes' := hfA_comm }
  let toF_B : k ⊗[B] A →ₐ[B] F :=
    Algebra.TensorProduct.lift leftB rightB (fun _ _ => mul_comm _ _)
  let toF : k ⊗[B] A →+* F := toF_B.toRingHom
  have htoF_tmul : ∀ (c : k) (a : A),
      toF (c ⊗ₜ[B] a) = algebraMap k F c * fA a := fun c a => by
    change toF_B (c ⊗ₜ[B] a) = _
    rw [show toF_B (c ⊗ₜ[B] a) = leftB c * rightB a from Algebra.TensorProduct.lift_tmul _ _ _ _ _]
    rfl
  let incR : A →+* k ⊗[B] A :=
    (Algebra.TensorProduct.includeRight (R := B) (A := k) (B := A)).toRingHom
  have hincR : ∀ a : A, incR a = (1 : k) ⊗ₜ[B] a := fun _ => rfl
  let gBase : MvPolynomial (Fin D') k →+* k ⊗[B] A :=
    (incR.comp (algebraMap (MvPolynomial (Fin (D' + 1)) k) A)).comp
      (MvPolynomial.rename Fin.succ).toRingHom
  have hgBase_subst : gBase.comp (substFirstCoord t₀).toRingHom =
      incR.comp (algebraMap (MvPolynomial (Fin (D' + 1)) k) A) := by
    refine MvPolynomial.ringHom_ext ?_ ?_
    · intro c
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        substFirstCoord_C, gBase, MvPolynomial.rename_C]
    · intro i
      refine Fin.cases ?_ (fun r => ?_) i
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          substFirstCoord_X_zero, gBase, MvPolynomial.rename_C, hincR]
        rw [← hproj_C t₀, ← hproj_X,
          ← mul_one (algebraMap B A (algebraMap (Polynomial k) B (Polynomial.C t₀))),
          ← mul_one (algebraMap B A (algebraMap (Polynomial k) B Polynomial.X)),
          ← Algebra.smul_def, ← Algebra.smul_def, ← TensorProduct.smul_tmul,
          ← TensorProduct.smul_tmul, Algebra.smul_def, Algebra.smul_def, hev_C, hev_X]
      · simp [gBase, hincR]
  have hunitQ : IsUnit (gBase (substFirstCoord t₀ Q)) := by
    have hq := congrArg (fun φ => φ Q) hgBase_subst
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hq
    rw [hq]
    have hQA : IsUnit (algebraMap (MvPolynomial (Fin (D' + 1)) k) A Q) :=
      isUnit_of_dvd_unit (map_dvd _ (dvd_mul_right Q _))
        (IsLocalization.Away.algebraMap_isUnit (S := A)
          (Q * Polynomial.aeval (MvPolynomial.X 0) P))
    exact hQA.map incR
  let fromF : F →+* k ⊗[B] A :=
    IsLocalization.Away.lift (S := F) (substFirstCoord t₀ Q) (g := gBase) hunitQ
  have hfromF_eq : ∀ p : MvPolynomial (Fin D') k,
      fromF (algebraMap (MvPolynomial (Fin D') k) F p) = gBase p := fun p =>
    IsLocalization.Away.lift_eq (substFirstCoord t₀ Q) hunitQ p
  have hleft : toF.comp fromF = RingHom.id F := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (substFirstCoord t₀ Q)) ?_
    refine MvPolynomial.ringHom_ext ?_ ?_
    · intro c
      simp only [RingHom.comp_apply, RingHom.id_apply, hfromF_eq, gBase, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, MvPolynomial.rename_C, hincR, htoF_tmul, map_one, one_mul, hfA_eq,
        substFirstCoord_C]
    · intro r
      simp only [RingHom.comp_apply, RingHom.id_apply, hfromF_eq, gBase, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, MvPolynomial.rename_X, hincR, htoF_tmul, map_one, one_mul, hfA_eq,
        substFirstCoord_X_succ]
  have hfrom_fa : fromF.comp fA = incR := by
    refine IsLocalization.ringHom_ext
      (Submonoid.powers (Q * Polynomial.aeval (MvPolynomial.X 0) P)) ?_
    refine RingHom.ext fun r => ?_
    simp only [RingHom.comp_apply, hfA_eq, hfromF_eq]
    exact congrArg (fun φ => φ r) hgBase_subst
  have hfrom_k : ∀ c : k, fromF (algebraMap k F c) = c ⊗ₜ[B] (1 : A) := fun c => by
    rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin D') k) F, MvPolynomial.algebraMap_eq,
      hfromF_eq]
    simp only [gBase, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.rename_C, hincR]
    rw [← hproj_C c, ← mul_one (algebraMap B A (algebraMap (Polynomial k) B (Polynomial.C c))),
      ← Algebra.smul_def, ← TensorProduct.smul_tmul, Algebra.smul_def, hev_C, mul_one]
  have hright : fromF.comp toF = RingHom.id (k ⊗[B] A) := by
    refine RingHom.ext fun z => ?_
    induction z using TensorProduct.inductionOn with
    | add x y hx hy =>
      simp only [RingHom.comp_apply, RingHom.id_apply, map_add] at hx hy ⊢
      rw [hx, hy]
    | tmul c a =>
      simp only [RingHom.comp_apply, RingHom.id_apply]
      have ha : fromF (fA a) = incR a := congrArg (fun φ => φ a) hfrom_fa
      rw [htoF_tmul, map_mul, hfrom_k c, ha, hincR]
      change (c ⊗ₜ[B] (1 : A)) * ((1 : k) ⊗ₜ[B] a) = c ⊗ₜ[B] a
      simp
  exact
    { toFun := toF
      invFun := fromF
      left_inv := RingHom.congr_fun hright
      right_inv := RingHom.congr_fun hleft
      map_mul' := toF.map_mul'
      map_add' := toF.map_add' }

lemma firstCoordFibreTensorEquivAux_tmul {D' : ℕ} (P : Polynomial k)
    (Q : MvPolynomial (Fin (D' + 1)) k) (t₀ : k)
    {B A F : Type u} [CommRing B] [CommRing A] [CommRing F]
    [Algebra (Polynomial k) B] [IsLocalization.Away P B]
    [Algebra (MvPolynomial (Fin (D' + 1)) k) A]
    [IsLocalization.Away (Q * Polynomial.aeval (MvPolynomial.X 0) P) A]
    [Algebra (MvPolynomial (Fin D') k) F] [IsLocalization.Away (substFirstCoord t₀ Q) F]
    [Algebra k F] [IsScalarTower k (MvPolynomial (Fin D') k) F]
    [Algebra B k] [Algebra B A]
    (hev_C : ∀ c : k, algebraMap B k (algebraMap (Polynomial k) B (Polynomial.C c)) = c)
    (hev_X : algebraMap B k (algebraMap (Polynomial k) B Polynomial.X) = t₀)
    (hproj_C : ∀ c : k, algebraMap B A (algebraMap (Polynomial k) B (Polynomial.C c)) =
      algebraMap (MvPolynomial (Fin (D' + 1)) k) A (MvPolynomial.C c))
    (hproj_X : algebraMap B A (algebraMap (Polynomial k) B Polynomial.X) =
      algebraMap (MvPolynomial (Fin (D' + 1)) k) A (MvPolynomial.X 0))
    (fA : A →+* F)
    (hfA_eq : ∀ r : MvPolynomial (Fin (D' + 1)) k,
      fA (algebraMap (MvPolynomial (Fin (D' + 1)) k) A r) =
        algebraMap (MvPolynomial (Fin D') k) F (substFirstCoord t₀ r))
    (hfA_comm : ∀ b : B, fA (algebraMap B A b) = algebraMap k F (algebraMap B k b))
    (c : k) (a : A) :
    firstCoordFibreTensorEquivAux P Q t₀ hev_C hev_X hproj_C hproj_X fA hfA_eq hfA_comm
        (c ⊗ₜ[B] a) =
      algebraMap k F c * fA a := by
  let : Algebra B F := ((algebraMap k F).comp (algebraMap B k)).toAlgebra
  have : IsScalarTower B B F := IsScalarTower.of_algebraMap_eq' rfl
  let leftB : k →ₐ[B] F := { algebraMap k F with commutes' := fun _ => rfl }
  let rightB : A →ₐ[B] F := { fA with commutes' := hfA_comm }
  exact Algebra.TensorProduct.lift_tmul leftB rightB (fun _ _ => mul_comm _ _) c a

/-- Abstract scheme pullback square for the fibre of `firstCoordProj` at `t₀` with `P(t₀) ≠ 0`. -/
lemma isPullback_firstCoordFibreAux {D' : ℕ} (P : Polynomial k)
    (Q : MvPolynomial (Fin (D' + 1)) k) (t₀ : k)
    {B A F : Type u} [CommRing B] [CommRing A] [CommRing F]
    [Algebra (Polynomial k) B] [IsLocalization.Away P B]
    [Algebra (MvPolynomial (Fin (D' + 1)) k) A]
    [IsLocalization.Away (Q * Polynomial.aeval (MvPolynomial.X 0) P) A]
    [Algebra (MvPolynomial (Fin D') k) F] [IsLocalization.Away (substFirstCoord t₀ Q) F]
    [Algebra k F] [IsScalarTower k (MvPolynomial (Fin D') k) F]
    [Algebra B k] [Algebra B A]
    (hev_C : ∀ c : k, algebraMap B k (algebraMap (Polynomial k) B (Polynomial.C c)) = c)
    (hev_X : algebraMap B k (algebraMap (Polynomial k) B Polynomial.X) = t₀)
    (hproj_C : ∀ c : k, algebraMap B A (algebraMap (Polynomial k) B (Polynomial.C c)) =
      algebraMap (MvPolynomial (Fin (D' + 1)) k) A (MvPolynomial.C c))
    (hproj_X : algebraMap B A (algebraMap (Polynomial k) B Polynomial.X) =
      algebraMap (MvPolynomial (Fin (D' + 1)) k) A (MvPolynomial.X 0))
    (fA : A →+* F)
    (hfA_eq : ∀ r : MvPolynomial (Fin (D' + 1)) k,
      fA (algebraMap (MvPolynomial (Fin (D' + 1)) k) A r) =
        algebraMap (MvPolynomial (Fin D') k) F (substFirstCoord t₀ r))
    (hfA_comm : ∀ b : B, fA (algebraMap B A b) = algebraMap k F (algebraMap B k b)) :
    IsPullback
      (Spec.map (CommRingCat.ofHom (algebraMap k F)))
      (Spec.map (CommRingCat.ofHom fA))
      (Spec.map (CommRingCat.ofHom (algebraMap B k)))
      (Spec.map (CommRingCat.ofHom (algebraMap B A))) := by
  let eps := firstCoordFibreTensorEquivAux P Q t₀ hev_C hev_X hproj_C hproj_X fA hfA_eq hfA_comm
  have hP : IsPushout
      (CommRingCat.ofHom (algebraMap B A))
      (CommRingCat.ofHom (algebraMap B k))
      (CommRingCat.ofHom fA)
      (CommRingCat.ofHom (algebraMap k F)) := by
    refine (CommRingCat.isPushout_tensorProduct B k A).flip.of_iso
      (Iso.refl _) (Iso.refl _) (Iso.refl _) eps.toCommRingCatIso
      (by simp) (by simp) ?_ ?_
    · refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
      change eps ((1 : k) ⊗ₜ[B] a) = fA a
      rw [firstCoordFibreTensorEquivAux_tmul, map_one, one_mul]
    · refine CommRingCat.hom_ext (RingHom.ext fun c => ?_)
      change eps (c ⊗ₜ[B] (1 : A)) = algebraMap k F c
      rw [firstCoordFibreTensorEquivAux_tmul, map_one, mul_one]
  exact (isPullback_SpecMap_of_isPushout _ _ _ _ hP).flip

/-- **Scheme pullback square for the fibre of `firstCoordProj` at `t₀` with `P(t₀) ≠ 0`**. -/
theorem isPullback_firstCoordFibre {D' : ℕ} (P : Polynomial k)
    (Q : MvPolynomial (Fin (D' + 1)) k) (t₀ : k) (ht₀ : Polynomial.eval t₀ P ≠ 0) :
    IsPullback
      (Spec.map (CommRingCat.ofHom (algebraMap k (Localization.Away (substFirstCoord t₀ Q)))))
      (Spec.map (CommRingCat.ofHom (firstCoordFibreAlgHom P Q t₀ ht₀).toRingHom))
      (Spec.map (CommRingCat.ofHom (evalPolyAway t₀ ht₀).toRingHom))
      (Spec.map (CommRingCat.ofHom (firstCoordProjAlgHom P Q).toRingHom)) := by
  let : Algebra (Localization.Away P) k := (evalPolyAway t₀ ht₀).toAlgebra
  let : Algebra (Localization.Away P)
      (Localization.Away (Q * Polynomial.aeval (MvPolynomial.X 0) P)) :=
    (firstCoordProjAlgHom P Q).toAlgebra
  exact isPullback_firstCoordFibreAux P Q t₀
    (B := Localization.Away P)
    (A := Localization.Away (Q * Polynomial.aeval (MvPolynomial.X 0) P))
    (F := Localization.Away (substFirstCoord t₀ Q))
    (fun c => by
      change evalPolyAway t₀ ht₀ (algebraMap (Polynomial k) (Localization.Away P) (Polynomial.C c)) = c
      simp)
    (by
      change evalPolyAway t₀ ht₀ (algebraMap (Polynomial k) (Localization.Away P) Polynomial.X) = t₀
      simp)
    (fun c => by
      change firstCoordProjAlgHom P Q
          (algebraMap (Polynomial k) (Localization.Away P) (Polynomial.C c)) = _
      simp [MvPolynomial.algebraMap_eq])
    (by
      change firstCoordProjAlgHom P Q
          (algebraMap (Polynomial k) (Localization.Away P) Polynomial.X) = _
      simp)
    (firstCoordFibreAlgHom P Q t₀ ht₀).toRingHom
    (fun r => firstCoordFibreAlgHom_algebraMap P Q t₀ ht₀ r)
    (fun b => congrArg (fun φ => φ b) (firstCoordFibreAlgHom_comp_proj P Q t₀ ht₀))

end FirstCoordMachinery

/-! ### Deletion of Last Hyperplane, Closed Complement, and Projection to `𝔾_m` -/

namespace AffineHyperplaneArrangement

section DeletionAndGm

variable {k : Type u} [Field k]

/-- Delete the last hyperplane (`Fin.last K`) from an arrangement of `K + 1` hyperplanes. -/
def deleteLast {D K : ℕ} (A : AffineHyperplaneArrangement k D (K + 1)) :
    AffineHyperplaneArrangement k D K where
  lin j := A.lin j.castSucc
  const j := A.const j.castSucc
  coeff j := A.coeff j.castSucc

@[simp]
lemma deleteLast_linearPoly {D K : ℕ} (A : AffineHyperplaneArrangement k D (K + 1)) (j : Fin K) :
    A.deleteLast.linearPoly j = A.linearPoly j.castSucc :=
  rfl

lemma prodPoly_eq_deleteLast_mul_last {D K : ℕ} (A : AffineHyperplaneArrangement k D (K + 1)) :
    A.prodPoly = A.deleteLast.prodPoly * A.linearPoly (Fin.last K) := by
  unfold prodPoly deleteLast
  exact Fin.prod_univ_castSucc (fun j : Fin (K + 1) => A.linearPoly j)

/-- The canonical localization map `A.deleteLast.complementRing →ₐ[k] A.complementRing` inverting
the last hyperplane `L_{last}`. -/
def deleteLastToComplAlgHom {D K : ℕ} (A : AffineHyperplaneArrangement k D (K + 1)) :
    A.deleteLast.complementRing →ₐ[k] A.complementRing :=
  IsLocalization.Away.liftAlgHom (S := A.deleteLast.complementRing) A.deleteLast.prodPoly
    (f := IsScalarTower.toAlgHom k (MvPolynomial (Fin D) k) A.complementRing)
    (by
      change IsUnit (algebraMap (MvPolynomial (Fin D) k) A.complementRing A.deleteLast.prodPoly)
      have hdvd : A.deleteLast.prodPoly ∣ A.prodPoly := by
        rw [A.prodPoly_eq_deleteLast_mul_last]
        exact dvd_mul_right _ _
      exact isUnit_of_dvd_unit (map_dvd _ hdvd)
        (IsLocalization.Away.algebraMap_isUnit A.prodPoly))

@[simp]
lemma deleteLastToComplAlgHom_algebraMap {D K : ℕ} (A : AffineHyperplaneArrangement k D (K + 1))
    (P : MvPolynomial (Fin D) k) :
    A.deleteLastToComplAlgHom
        (algebraMap (MvPolynomial (Fin D) k) A.deleteLast.complementRing P) =
      algebraMap (MvPolynomial (Fin D) k) A.complementRing P := by
  simp [deleteLastToComplAlgHom]

/-- `A.complementRing` is the localization of `A.deleteLast.complementRing` away from
`A.linearPoly (Fin.last K)`. -/
lemma isLocalization_away_last {D K : ℕ} (A : AffineHyperplaneArrangement k D (K + 1)) :
    letI : Algebra A.deleteLast.complementRing A.complementRing :=
      A.deleteLastToComplAlgHom.toAlgebra
    IsLocalization.Away
      (algebraMap (MvPolynomial (Fin D) k) A.deleteLast.complementRing (A.linearPoly (Fin.last K)))
      A.complementRing := by
  let R := MvPolynomial (Fin D) k
  let S := A.deleteLast.complementRing
  let T := A.complementRing
  let : Algebra S T := A.deleteLastToComplAlgHom.toAlgebra
  have : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq fun r =>
    (A.deleteLastToComplAlgHom_algebraMap r).symm
  let L := Localization.Away (algebraMap R S (A.linearPoly (Fin.last K)))
  have : IsLocalization.Away (A.deleteLast.prodPoly * A.linearPoly (Fin.last K)) L :=
    IsLocalization.Away.mul' S L A.deleteLast.prodPoly (A.linearPoly (Fin.last K))
  have : IsLocalization.Away (A.deleteLast.prodPoly * A.linearPoly (Fin.last K)) T := by
    rw [← A.prodPoly_eq_deleteLast_mul_last]
    infer_instance
  let eR : L ≃ₐ[R] T :=
    IsLocalization.algEquiv (Submonoid.powers (A.deleteLast.prodPoly * A.linearPoly (Fin.last K)))
      L T
  have heS : ∀ s : S, eR (algebraMap S L s) = algebraMap S T s := by
    have hhom : eR.toRingEquiv.toRingHom.comp (algebraMap S L) = algebraMap S T := by
      refine IsLocalization.ringHom_ext (Submonoid.powers A.deleteLast.prodPoly) ?_
      refine RingHom.ext fun r => ?_
      change eR (algebraMap S L (algebraMap R S r)) = algebraMap S T (algebraMap R S r)
      rw [← IsScalarTower.algebraMap_apply R S L, eR.commutes,
        ← IsScalarTower.algebraMap_apply R S T]
    intro s
    exact congrArg (fun φ => φ s) hhom
  let eS : L ≃ₐ[S] T := { eR.toRingEquiv with commutes' := heS }
  exact IsLocalization.isLocalization_of_algEquiv
    (Submonoid.powers (algebraMap R S (A.linearPoly (Fin.last K)))) eS

/-- The canonical open immersion `A.complementScheme ⟶ A.deleteLast.complementScheme`. -/
def deleteLastOpenImmersion {D K : ℕ} (A : AffineHyperplaneArrangement k D (K + 1)) :
    A.complementScheme ⟶ A.deleteLast.complementScheme :=
  Spec.map (CommRingCat.ofHom A.deleteLastToComplAlgHom.toRingHom)

instance isOpenImmersion_deleteLastOpenImmersion {D K : ℕ}
    (A : AffineHyperplaneArrangement k D (K + 1)) :
    IsOpenImmersion A.deleteLastOpenImmersion := by
  let : Algebra A.deleteLast.complementRing A.complementRing :=
    A.deleteLastToComplAlgHom.toAlgebra
  have := A.isLocalization_away_last
  exact AlgebraicGeometry.IsOpenImmersion.of_isLocalization
    (algebraMap (MvPolynomial (Fin D) k) A.deleteLast.complementRing (A.linearPoly (Fin.last K)))

lemma deleteLastOpenImmersion_comp_toSpec {D K : ℕ}
    (A : AffineHyperplaneArrangement k D (K + 1)) :
    A.deleteLastOpenImmersion ≫ A.deleteLast.toSpec = A.toSpec := by
  rw [deleteLastOpenImmersion, toSpec, toSpec, ← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun c => ?_)
  exact A.deleteLastToComplAlgHom.commutes c

lemma range_deleteLastOpenImmersion {D K : ℕ}
    (A : AffineHyperplaneArrangement k D (K + 1)) :
    Set.range A.deleteLastOpenImmersion =
      (PrimeSpectrum.basicOpen
        (algebraMap (MvPolynomial (Fin D) k) A.deleteLast.complementRing
          (A.linearPoly (Fin.last K)))).carrier := by
  let : Algebra A.deleteLast.complementRing A.complementRing :=
    A.deleteLastToComplAlgHom.toAlgebra
  have := A.isLocalization_away_last
  let f := algebraMap (MvPolynomial (Fin D) k) A.deleteLast.complementRing
    (A.linearPoly (Fin.last K))
  let e := IsLocalization.algEquiv (Submonoid.powers f) A.complementRing (Localization.Away f)
  have hcomp : A.deleteLastOpenImmersion =
      Spec.map e.toRingEquiv.toCommRingCatIso.inv ≫
        Spec.map (CommRingCat.ofHom (algebraMap A.deleteLast.complementRing (Localization.Away f))) := by
    rw [deleteLastOpenImmersion, ← Spec.map_comp]
    congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun s => ?_)
    exact (e.symm.commutes s).symm
  rw [hcomp, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
  have : IsIso (Spec.map e.toRingEquiv.toCommRingCatIso.inv) :=
    Functor.map_isIso Scheme.Spec e.toRingEquiv.toCommRingCatIso.inv.op
  have hsurj : Function.Surjective (Spec.map e.toRingEquiv.toCommRingCatIso.inv).base :=
    (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso
      (asIso (Spec.map e.toRingEquiv.toCommRingCatIso.inv)))).surjective
  rw [Set.range_eq_univ.mpr hsurj, Set.image_univ]
  exact PrimeSpectrum.localization_away_comap_range (Localization.Away f) f

lemma opensRange_deleteLastOpenImmersion {D K : ℕ}
    (A : AffineHyperplaneArrangement k D (K + 1)) :
    A.deleteLastOpenImmersion.opensRange =
      PrimeSpectrum.basicOpen
        (algebraMap (MvPolynomial (Fin D) k) A.deleteLast.complementRing
          (A.linearPoly (Fin.last K))) :=
  TopologicalSpace.Opens.ext A.range_deleteLastOpenImmersion

/-- **Phase splitting on `A.complementScheme`**: `A.phaseElem` splits into the pullback of
`A.deleteLast.phaseElem` plus the term for the last hyperplane. -/
theorem phaseElem_eq_deleteLast_add_last {D K : ℕ}
    (A : AffineHyperplaneArrangement k D (K + 1)) :
    A.phaseElem =
      A.deleteLastToComplAlgHom A.deleteLast.phaseElem +
        algebraMap (MvPolynomial (Fin D) k) A.complementRing
          (MvPolynomial.C (A.coeff (Fin.last K))) *
          ↑(A.linearPoly_isUnit (Fin.last K)).unit⁻¹ := by
  unfold phaseElem
  rw [Fin.sum_univ_castSucc, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, A.deleteLastToComplAlgHom_algebraMap]
  congr 1
  exact (map_unit_inv_eq A.deleteLastToComplAlgHom.toRingHom
    (by
      change A.deleteLastToComplAlgHom
          (algebraMap (MvPolynomial (Fin D) k) A.deleteLast.complementRing
            (A.deleteLast.linearPoly j)) = _
      rw [A.deleteLastToComplAlgHom_algebraMap, A.deleteLast_linearPoly])
    (A.deleteLast.linearPoly_isUnit j) (A.linearPoly_isUnit j.castSucc)).symm

/-- Linear injection `(Fin D' → k) →ₗ[k] (Fin (D' + 1) → k)` onto the kernel of `A.lin (Fin.last K)`. -/
def lastHyperplaneLin {D' K : ℕ} (A : AffineHyperplaneArrangement k (D' + 1) (K + 1))
    (hlast : A.lin (Fin.last K) ≠ 0) : (Fin D' → k) →ₗ[k] (Fin (D' + 1) → k) where
  toFun y := coordChangeToZero (A.lin (Fin.last K)) hlast (Fin.cons 0 y)
  map_add' y₁ y₂ := by
    rw [← map_add]
    congr 1
    ext i
    refine Fin.cases ?_ (fun r => ?_) i <;> simp
  map_smul' c y := by
    rw [← map_smul]
    congr 1
    ext i
    refine Fin.cases ?_ (fun r => ?_) i <;> simp

/-- The `D'`-dimensional arrangement obtained by restricting `A.deleteLast` to the hyperplane
`{A.linearPoly (Fin.last K) = 0}`. -/
def restrictLast {D' K : ℕ} (A : AffineHyperplaneArrangement k (D' + 1) (K + 1))
    (hlast : A.lin (Fin.last K) ≠ 0) : AffineHyperplaneArrangement k D' K :=
  A.deleteLast.affinePullback (A.lastHyperplaneLin hlast)
    (coordChangeShift (A.lin (Fin.last K)) hlast (A.const (Fin.last K)))

lemma mvPolyAffineHom_restrictLast_eq_comp {D' K : ℕ}
    (A : AffineHyperplaneArrangement k (D' + 1) (K + 1)) (hlast : A.lin (Fin.last K) ≠ 0) :
    mvPolyAffineHom (A.lastHyperplaneLin hlast)
      (coordChangeShift (A.lin (Fin.last K)) hlast (A.const (Fin.last K))) =
    (substFirstCoord (0 : k)).comp
      (mvPolyAffineEquiv (coordChangeToZero (A.lin (Fin.last K)) hlast)
        (coordChangeShift (A.lin (Fin.last K)) hlast (A.const (Fin.last K)))).toAlgHom := by
  let T := coordChangeToZero (A.lin (Fin.last K)) hlast
  let s := coordChangeShift (A.lin (Fin.last K)) hlast (A.const (Fin.last K))
  refine MvPolynomial.algHom_ext fun i => ?_
  simp only [mvPolyAffineHom_X, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, mvPolyAffineEquiv_apply,
    map_add, map_sum, map_mul, substFirstCoord_C]
  rw [Fin.sum_univ_succ, substFirstCoord_X_zero, map_zero, mul_zero, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [substFirstCoord_X_succ]
  congr 2
  exact congrArg (fun v => T v i) (by
    ext j
    refine Fin.cases ?_ (fun t => ?_) j
    · simp
    · simp [Pi.single_apply])

/-- **Closed complement isomorphism**: quotienting `A.deleteLast.complementRing` by
`A.linearPoly (Fin.last K)` is `k`-algebra isomorphic to `(A.restrictLast hlast).complementRing`,
sending `A.deleteLast.phaseElem` to `(A.restrictLast hlast).phaseElem`. -/
def restrictLastQuotientEquiv {D' K : ℕ}
    (A : AffineHyperplaneArrangement k (D' + 1) (K + 1)) (hlast : A.lin (Fin.last K) ≠ 0) :
    (A.deleteLast.complementRing ⧸
      Ideal.span (Set.singleton (algebraMap (MvPolynomial (Fin (D' + 1)) k)
        A.deleteLast.complementRing (A.linearPoly (Fin.last K))))) ≃ₐ[k]
      (A.restrictLast hlast).complementRing := by
  let T := coordChangeToZero (A.lin (Fin.last K)) hlast
  let s := coordChangeShift (A.lin (Fin.last K)) hlast (A.const (Fin.last K))
  let f : MvPolynomial (Fin (D' + 1)) k →ₐ[k] MvPolynomial (Fin D') k :=
    mvPolyAffineHom (A.lastHyperplaneLin hlast) s
  have hf_comp : f = (substFirstCoord (0 : k)).comp (mvPolyAffineEquiv T s).toAlgHom :=
    A.mvPolyAffineHom_restrictLast_eq_comp hlast
  have hf_surj : Function.Surjective f := by
    rw [hf_comp]
    exact (substFirstCoord_surjective (0 : k)).comp (mvPolyAffineEquiv T s).surjective
  have hL_eq : mvPolyAffineEquiv T s (A.linearPoly (Fin.last K)) = MvPolynomial.X 0 := by
    rw [mvPolyAffineEquiv_apply, A.mvPolyAffineHom_linearPoly]
    exact A.affinePullback_coordChangeToZero_linearPoly (Fin.last K) hlast
  have hker : RingHom.ker f.toRingHom = Ideal.span {A.linearPoly (Fin.last K)} := by
    ext P
    rw [hf_comp, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply,
      AlgEquiv.coe_toAlgHom]
    have hmem : substFirstCoord (0 : k) (mvPolyAffineEquiv T s P) = 0 ↔
        mvPolyAffineEquiv T s P ∈ RingHom.ker (substFirstCoord (k := k) (D' := D') 0).toRingHom :=
      Iff.rfl
    rw [hmem, ker_substFirstCoord, map_zero, sub_zero, Ideal.mem_span_singleton,
      Ideal.mem_span_singleton, ← hL_eq]
    constructor
    · rintro ⟨q, hq⟩
      refine ⟨(mvPolyAffineEquiv T s).symm q, ?_⟩
      apply (mvPolyAffineEquiv T s).injective
      rw [map_mul, AlgEquiv.apply_symm_apply, hq]
    · rintro ⟨q, rfl⟩
      exact ⟨mvPolyAffineEquiv T s q, by simp⟩
  have hprod : f A.deleteLast.prodPoly = (A.restrictLast hlast).prodPoly :=
    A.deleteLast.mvPolyAffineHom_prodPoly (A.lastHyperplaneLin hlast) s
  exact (localizationQuotientAwayEquiv f hf_surj (A.linearPoly (Fin.last K))
    A.deleteLast.prodPoly hker).trans (localizationAwayCongr hprod)

@[simp]
lemma restrictLastQuotientEquiv_mk_algebraMap {D' K : ℕ}
    (A : AffineHyperplaneArrangement k (D' + 1) (K + 1)) (hlast : A.lin (Fin.last K) ≠ 0)
    (P : MvPolynomial (Fin (D' + 1)) k) :
    A.restrictLastQuotientEquiv hlast
        (Ideal.Quotient.mk _
          (algebraMap (MvPolynomial (Fin (D' + 1)) k) A.deleteLast.complementRing P)) =
      algebraMap (MvPolynomial (Fin D') k) (A.restrictLast hlast).complementRing
        (mvPolyAffineHom (A.lastHyperplaneLin hlast)
          (coordChangeShift (A.lin (Fin.last K)) hlast (A.const (Fin.last K))) P) := by
  unfold restrictLastQuotientEquiv
  dsimp only [AlgEquiv.trans_apply]
  rw [localizationQuotientAwayEquiv_mk_algebraMap]
  exact localizationAwayCongr_algebraMap _ _

@[simp]
theorem restrictLastQuotientEquiv_mk_phaseElem {D' K : ℕ}
    (A : AffineHyperplaneArrangement k (D' + 1) (K + 1)) (hlast : A.lin (Fin.last K) ≠ 0) :
    A.restrictLastQuotientEquiv hlast (Ideal.Quotient.mk _ A.deleteLast.phaseElem) =
      (A.restrictLast hlast).phaseElem := by
  let qHom : A.deleteLast.complementRing →ₐ[k] (A.restrictLast hlast).complementRing :=
    (A.restrictLastQuotientEquiv hlast).toAlgHom.comp (Ideal.Quotient.mkₐ k _)
  change qHom A.deleteLast.phaseElem = (A.restrictLast hlast).phaseElem
  unfold phaseElem
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul]
  have hC : qHom (algebraMap (MvPolynomial (Fin (D' + 1)) k) A.deleteLast.complementRing
      (MvPolynomial.C (A.deleteLast.coeff j))) =
      algebraMap (MvPolynomial (Fin D') k) (A.restrictLast hlast).complementRing
        (MvPolynomial.C ((A.restrictLast hlast).coeff j)) := by
    change A.restrictLastQuotientEquiv hlast (Ideal.Quotient.mk _ _) = _
    rw [A.restrictLastQuotientEquiv_mk_algebraMap]
    simp [restrictLast, affinePullback]
  rw [hC]
  congr 1
  exact map_unit_inv_eq qHom.toRingHom
    (by
      change A.restrictLastQuotientEquiv hlast (Ideal.Quotient.mk _ _) = _
      rw [A.restrictLastQuotientEquiv_mk_algebraMap,
        A.deleteLast.mvPolyAffineHom_linearPoly]
      rfl)
    (A.deleteLast.linearPoly_isUnit j) ((A.restrictLast hlast).linearPoly_isUnit j)

/-- The closed immersion `(A.restrictLast hlast).complementScheme ⟶ A.deleteLast.complementScheme`
cutting out `{L_{last} = 0}`. -/
def restrictLastClosedImmersion {D' K : ℕ}
    (A : AffineHyperplaneArrangement k (D' + 1) (K + 1)) (hlast : A.lin (Fin.last K) ≠ 0) :
    (A.restrictLast hlast).complementScheme ⟶ A.deleteLast.complementScheme :=
  Spec.map (CommRingCat.ofHom
    ((A.restrictLastQuotientEquiv hlast).toAlgHom.comp (Ideal.Quotient.mkₐ k _)).toRingHom)

instance isClosedImmersion_restrictLastClosedImmersion {D' K : ℕ}
    (A : AffineHyperplaneArrangement k (D' + 1) (K + 1)) (hlast : A.lin (Fin.last K) ≠ 0) :
    IsClosedImmersion (A.restrictLastClosedImmersion hlast) := by
  refine IsClosedImmersion.spec_of_surjective _ ?_
  exact (A.restrictLastQuotientEquiv hlast).surjective.comp Ideal.Quotient.mk_surjective

lemma restrictLastClosedImmersion_comp_toSpec {D' K : ℕ}
    (A : AffineHyperplaneArrangement k (D' + 1) (K + 1)) (hlast : A.lin (Fin.last K) ≠ 0) :
    A.restrictLastClosedImmersion hlast ≫ A.deleteLast.toSpec = (A.restrictLast hlast).toSpec := by
  rw [restrictLastClosedImmersion, toSpec, toSpec, ← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun c => ?_)
  exact ((A.restrictLastQuotientEquiv hlast).toAlgHom.comp (Ideal.Quotient.mkₐ k _)).commutes c

theorem range_restrictLastClosedImmersion_eq_compl {D' K : ℕ}
    (A : AffineHyperplaneArrangement k (D' + 1) (K + 1)) (hlast : A.lin (Fin.last K) ≠ 0) :
    Set.range (A.restrictLastClosedImmersion hlast) =
      (Set.range A.deleteLastOpenImmersion)ᶜ := by
  let f := algebraMap (MvPolynomial (Fin (D' + 1)) k) A.deleteLast.complementRing
    (A.linearPoly (Fin.last K))
  rw [A.range_deleteLastOpenImmersion]
  let q := Ideal.Quotient.mk (Ideal.span ({f} : Set A.deleteLast.complementRing))
  have hfac : A.restrictLastClosedImmersion hlast =
      Spec.map (A.restrictLastQuotientEquiv hlast).toRingEquiv.toCommRingCatIso.hom ≫
        Spec.map (CommRingCat.ofHom q) := by
    rw [restrictLastClosedImmersion, ← Spec.map_comp]
    rfl
  rw [hfac, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
  have : IsIso (Spec.map (A.restrictLastQuotientEquiv hlast).toRingEquiv.toCommRingCatIso.hom) :=
    Functor.map_isIso Scheme.Spec
      (A.restrictLastQuotientEquiv hlast).toRingEquiv.toCommRingCatIso.hom.op
  have hsurj : Function.Surjective
      (Spec.map (A.restrictLastQuotientEquiv hlast).toRingEquiv.toCommRingCatIso.hom).base :=
    (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso
      (asIso (Spec.map
        (A.restrictLastQuotientEquiv hlast).toRingEquiv.toCommRingCatIso.hom)))).surjective
  rw [Set.range_eq_univ.mpr hsurj, Set.image_univ]
  ext p
  let p' : PrimeSpectrum A.deleteLast.complementRing := p
  change p' ∈ Set.range (PrimeSpectrum.comap q) ↔ p' ∉ PrimeSpectrum.basicOpen f
  rw [PrimeSpectrum.mem_basicOpen, not_not]
  constructor
  · rintro ⟨q', hq'⟩
    have hf0 : q f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [← hq']
    change q f ∈ q'.asIdeal
    rw [hf0]
    exact q'.asIdeal.zero_mem
  · intro hf
    have hle : RingHom.ker q ≤ p'.asIdeal := by
      rw [Ideal.mk_ker, Ideal.span_singleton_le_iff_mem]
      exact hf
    have hprime : (p'.asIdeal.map q).IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hle
    refine ⟨⟨p'.asIdeal.map q, hprime⟩, ?_⟩
    apply PrimeSpectrum.ext
    change Ideal.comap q (p'.asIdeal.map q) = p'.asIdeal
    rw [Ideal.comap_map_of_surjective q Ideal.Quotient.mk_surjective p'.asIdeal]
    exact sup_eq_left.mpr hle

/-- The coordinate ring `k[t, t⁻¹]` of the multiplicative group `𝔾_m`. -/
abbrev GmRing (k : Type u) [Field k] : Type u :=
  Localization.Away (Polynomial.X : Polynomial k)

/-- The multiplicative group scheme `𝔾_m = Spec k[t, t⁻¹]`. -/
abbrev GmScheme (k : Type u) [Field k] : Scheme.{u} :=
  Spec (.of (GmRing k))

/-- Evaluation of `k[t, t⁻¹]` at a nonzero point `t₀ : kˣ`. -/
def evalGm (t₀ : kˣ) : GmRing k →ₐ[k] k :=
  evalPolyAway (t₀ : k) (by simp)

@[simp]
lemma evalGm_X (t₀ : kˣ) :
    evalGm t₀ (algebraMap (Polynomial k) (GmRing k) Polynomial.X) = (t₀ : k) := by
  simp [evalGm]

/-- The `k`-algebra map `k[t, t⁻¹] →ₐ[k] A.complementRing` sending `t ↦ A.linearPoly (Fin.last K)`. -/
def gmToComplAlgHom {D K : ℕ} (A : AffineHyperplaneArrangement k D (K + 1)) :
    GmRing k →ₐ[k] A.complementRing :=
  IsLocalization.Away.liftAlgHom (S := GmRing k) (Polynomial.X : Polynomial k)
    (f := (IsScalarTower.toAlgHom k (MvPolynomial (Fin D) k) A.complementRing).comp
      (Polynomial.aeval (A.linearPoly (Fin.last K))))
    (by
      simpa using A.linearPoly_isUnit (Fin.last K))

@[simp]
lemma gmToComplAlgHom_X {D K : ℕ} (A : AffineHyperplaneArrangement k D (K + 1)) :
    A.gmToComplAlgHom (algebraMap (Polynomial k) (GmRing k) Polynomial.X) =
      algebraMap (MvPolynomial (Fin D) k) A.complementRing (A.linearPoly (Fin.last K)) := by
  simp [gmToComplAlgHom]

/-- The projection morphism `A.complementScheme ⟶ 𝔾_m` given by `v ↦ L_{last}(v)`. -/
def projGm {D K : ℕ} (A : AffineHyperplaneArrangement k D (K + 1)) :
    A.complementScheme ⟶ GmScheme k :=
  Spec.map (CommRingCat.ofHom A.gmToComplAlgHom.toRingHom)

lemma projGm_comp_toSpec {D K : ℕ} (A : AffineHyperplaneArrangement k D (K + 1)) :
    A.projGm ≫ Spec.map (CommRingCat.ofHom (algebraMap k (GmRing k))) = A.toSpec := by
  rw [projGm, toSpec, ← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun c => ?_)
  exact A.gmToComplAlgHom.commutes c

/-- Auxiliary arrangement obtained from `A` by aligning `A.linearPoly (Fin.last K)` to `X 0`. -/
def gmAlignArr {D' K : ℕ} (A : AffineHyperplaneArrangement k (D' + 1) (K + 1))
    (hlast : A.lin (Fin.last K) ≠ 0) : AffineHyperplaneArrangement k (D' + 1) (K + 1) :=
  A.affinePullback (coordChangeToZero (A.lin (Fin.last K)) hlast).toLinearMap
    (coordChangeShift (A.lin (Fin.last K)) hlast (A.const (Fin.last K)))

lemma gmAlignArr_prodPoly {D' K : ℕ} (A : AffineHyperplaneArrangement k (D' + 1) (K + 1))
    (hlast : A.lin (Fin.last K) ≠ 0) :
    (A.gmAlignArr hlast).prodPoly =
      (A.gmAlignArr hlast).deleteLast.prodPoly *
        Polynomial.aeval (MvPolynomial.X 0) (Polynomial.X : Polynomial k) := by
  rw [(A.gmAlignArr hlast).prodPoly_eq_deleteLast_mul_last, Polynomial.aeval_X]
  congr 1
  exact A.affinePullback_coordChangeToZero_linearPoly (Fin.last K) hlast

/-- Explicit `k`-algebra isomorphism identifying `A.complementRing` with the standard
first-coordinate localization `Localization.Away (Q * X 0)` aligned along `L_{last}`. -/
def gmAlignEquiv {D' K : ℕ} (A : AffineHyperplaneArrangement k (D' + 1) (K + 1))
    (hlast : A.lin (Fin.last K) ≠ 0) :
    A.complementRing ≃ₐ[k]
      Localization.Away ((A.gmAlignArr hlast).deleteLast.prodPoly *
        Polynomial.aeval (MvPolynomial.X 0) (Polynomial.X : Polynomial k)) :=
  (A.affineTransformEquiv (coordChangeToZero (A.lin (Fin.last K)) hlast)
    (coordChangeShift (A.lin (Fin.last K)) hlast (A.const (Fin.last K)))).trans
    (localizationAwayCongr (A.gmAlignArr_prodPoly hlast))

@[simp]
lemma gmAlignEquiv_algebraMap {D' K : ℕ} (A : AffineHyperplaneArrangement k (D' + 1) (K + 1))
    (hlast : A.lin (Fin.last K) ≠ 0) (P : MvPolynomial (Fin (D' + 1)) k) :
    A.gmAlignEquiv hlast (algebraMap (MvPolynomial (Fin (D' + 1)) k) A.complementRing P) =
      algebraMap (MvPolynomial (Fin (D' + 1)) k) _
        (mvPolyAffineEquiv (coordChangeToZero (A.lin (Fin.last K)) hlast)
          (coordChangeShift (A.lin (Fin.last K)) hlast (A.const (Fin.last K))) P) := by
  unfold gmAlignEquiv
  dsimp only [AlgEquiv.trans_apply]
  rw [A.affineTransformEquiv_algebraMap]
  exact localizationAwayCongr_algebraMap (A.gmAlignArr_prodPoly hlast) _

lemma gmAlignEquiv_comp_gmToComplAlgHom {D' K : ℕ}
    (A : AffineHyperplaneArrangement k (D' + 1) (K + 1)) (hlast : A.lin (Fin.last K) ≠ 0) :
    (A.gmAlignEquiv hlast).toAlgHom.comp A.gmToComplAlgHom =
      firstCoordProjAlgHom (Polynomial.X : Polynomial k) (A.gmAlignArr hlast).deleteLast.prodPoly := by
  refine IsLocalization.algHom_ext (Submonoid.powers (Polynomial.X : Polynomial k)) ?_
  refine Polynomial.algHom_ext ?_
  change A.gmAlignEquiv hlast (A.gmToComplAlgHom (algebraMap (Polynomial k) (GmRing k) Polynomial.X)) =
    firstCoordProjAlgHom (Polynomial.X : Polynomial k) (A.gmAlignArr hlast).deleteLast.prodPoly
      (algebraMap (Polynomial k) (GmRing k) Polynomial.X)
  rw [gmToComplAlgHom_X, firstCoordProjAlgHom_algebraMap, A.gmAlignEquiv_algebraMap,
    mvPolyAffineEquiv_apply, A.mvPolyAffineHom_linearPoly,
    A.affinePullback_coordChangeToZero_linearPoly (Fin.last K) hlast]
  congr 1
  exact (Polynomial.aeval_X _).symm

/-- **Smoothness of `projGm`**: when `A.lin (Fin.last K) ≠ 0` in dimension `D' + 1`, the projection
`A.projGm : A.complementScheme ⟶ 𝔾_m` is smooth of relative dimension `D'`. -/
theorem smoothOfRelativeDimension_projGm {D' K : ℕ}
    (A : AffineHyperplaneArrangement k (D' + 1) (K + 1)) (hlast : A.lin (Fin.last K) ≠ 0) :
    SmoothOfRelativeDimension D' A.projGm := by
  let e := A.gmAlignEquiv hlast
  have hcomm := A.gmAlignEquiv_comp_gmToComplAlgHom hlast
  have hfac : A.projGm =
      Spec.map e.toRingEquiv.toCommRingCatIso.inv ≫
        Spec.map (CommRingCat.ofHom
          (firstCoordProjAlgHom (Polynomial.X : Polynomial k)
            (A.gmAlignArr hlast).deleteLast.prodPoly).toRingHom) := by
    rw [projGm, ← Spec.map_comp]
    refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun b => ?_))
    have hb := congrArg (fun φ => φ b) hcomm
    apply e.injective
    change e (A.gmToComplAlgHom b) = e (e.symm _)
    rw [AlgEquiv.apply_symm_apply]
    exact hb
  rw [hfac]
  have : SmoothOfRelativeDimension D'
      (Spec.map (CommRingCat.ofHom
        (firstCoordProjAlgHom (Polynomial.X : Polynomial k)
          (A.gmAlignArr hlast).deleteLast.prodPoly).toRingHom)) :=
    smoothOfRelativeDimension_firstCoordProj (Polynomial.X : Polynomial k)
      (A.gmAlignArr hlast).deleteLast.prodPoly
  have : IsIso (Spec.map e.toRingEquiv.toCommRingCatIso.inv) :=
    Functor.map_isIso Scheme.Spec e.toRingEquiv.toCommRingCatIso.inv.op
  have : IsOpenImmersion (Spec.map e.toRingEquiv.toCommRingCatIso.inv) :=
    IsOpenImmersion.of_isIso _
  have : SmoothOfRelativeDimension 0 (Spec.map e.toRingEquiv.toCommRingCatIso.inv) :=
    inferInstance
  have hcomp : SmoothOfRelativeDimension (0 + D')
      (Spec.map e.toRingEquiv.toCommRingCatIso.inv ≫
        Spec.map (CommRingCat.ofHom
          (firstCoordProjAlgHom (Polynomial.X : Polynomial k)
            (A.gmAlignArr hlast).deleteLast.prodPoly).toRingHom)) :=
    inferInstance
  simpa only [zero_add] using hcomp

/-- The `D'`-dimensional arrangement of `K` hyperplanes on the fibre `{L_{last} = t₀}` over
`t₀ : kˣ`. -/
def gmFibre {D' K : ℕ} (A : AffineHyperplaneArrangement k (D' + 1) (K + 1))
    (hlast : A.lin (Fin.last K) ≠ 0) (t₀ : kˣ) : AffineHyperplaneArrangement k D' K :=
  A.deleteLast.affinePullback (A.lastHyperplaneLin hlast)
    (coordChangeToZero (A.lin (Fin.last K)) hlast (Pi.single 0 (t₀ : k)) +
      coordChangeShift (A.lin (Fin.last K)) hlast (A.const (Fin.last K)))

lemma mvPolyAffineHom_gmFibre_eq_comp {D' K : ℕ}
    (A : AffineHyperplaneArrangement k (D' + 1) (K + 1)) (hlast : A.lin (Fin.last K) ≠ 0)
    (t₀ : kˣ) :
    mvPolyAffineHom (A.lastHyperplaneLin hlast)
      (coordChangeToZero (A.lin (Fin.last K)) hlast (Pi.single 0 (t₀ : k)) +
        coordChangeShift (A.lin (Fin.last K)) hlast (A.const (Fin.last K))) =
    (substFirstCoord (t₀ : k)).comp
      (mvPolyAffineEquiv (coordChangeToZero (A.lin (Fin.last K)) hlast)
        (coordChangeShift (A.lin (Fin.last K)) hlast (A.const (Fin.last K)))).toAlgHom := by
  let T := coordChangeToZero (A.lin (Fin.last K)) hlast
  let s := coordChangeShift (A.lin (Fin.last K)) hlast (A.const (Fin.last K))
  refine MvPolynomial.algHom_ext fun i => ?_
  simp only [mvPolyAffineHom_X, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, mvPolyAffineEquiv_apply,
    map_add, map_sum, map_mul, substFirstCoord_C]
  rw [Fin.sum_univ_succ, substFirstCoord_X_zero]
  have h0 : MvPolynomial.C (T (Pi.single 0 1) i) * (MvPolynomial.C (t₀ : k) : MvPolynomial (Fin D') k) =
      MvPolynomial.C (T (Pi.single 0 (t₀ : k)) i) := by
    rw [← map_mul, show Pi.single (0 : Fin (D' + 1)) (t₀ : k) = (t₀ : k) • Pi.single 0 1 by
      ext j; simp [Pi.single_apply], map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [show (coordChangeToZero (A.lin (Fin.last K)) hlast).toLinearMap (Pi.single 0 1) i =
      T (Pi.single 0 1) i from rfl, h0, Pi.add_apply, map_add]
  have htail : ∑ r : Fin D', MvPolynomial.C (T (Pi.single r.succ 1) i) *
        substFirstCoord (t₀ : k) (MvPolynomial.X r.succ) =
      ∑ r : Fin D', MvPolynomial.C (A.lastHyperplaneLin hlast (Pi.single r 1) i) *
        MvPolynomial.X r := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [substFirstCoord_X_succ]
    congr 2
    exact congrArg (fun v => T v i) (by
      ext j
      refine Fin.cases ?_ (fun t => ?_) j <;> simp [Pi.single_apply])
  change (∑ r : Fin D', MvPolynomial.C (A.lastHyperplaneLin hlast (Pi.single r 1) i) *
      MvPolynomial.X r) + (MvPolynomial.C (T (Pi.single 0 (t₀ : k)) i) + MvPolynomial.C (s i)) =
    MvPolynomial.C (T (Pi.single 0 (t₀ : k)) i) +
      (∑ r : Fin D', MvPolynomial.C (T (Pi.single r.succ 1) i) *
        substFirstCoord (t₀ : k) (MvPolynomial.X r.succ)) + MvPolynomial.C (s i)
  rw [htail]
  ring

/-- The restriction `k`-algebra map `A.complementRing →ₐ[k] (A.gmFibre hlast t₀).complementRing`
to the fibre `{L_{last} = t₀}`. -/
def gmFibreAlgHom {D' K : ℕ} (A : AffineHyperplaneArrangement k (D' + 1) (K + 1))
    (hlast : A.lin (Fin.last K) ≠ 0) (t₀ : kˣ) :
    A.complementRing →ₐ[k] (A.gmFibre hlast t₀).complementRing :=
  IsLocalization.Away.liftAlgHom (S := A.complementRing) A.prodPoly
    (f := (IsScalarTower.toAlgHom k (MvPolynomial (Fin D') k)
      (A.gmFibre hlast t₀).complementRing).comp
      (mvPolyAffineHom (A.lastHyperplaneLin hlast)
        (coordChangeToZero (A.lin (Fin.last K)) hlast (Pi.single 0 (t₀ : k)) +
          coordChangeShift (A.lin (Fin.last K)) hlast (A.const (Fin.last K)))))
    (by
      change IsUnit (algebraMap (MvPolynomial (Fin D') k) (A.gmFibre hlast t₀).complementRing
        (mvPolyAffineHom _ _ A.prodPoly))
      rw [A.prodPoly_eq_deleteLast_mul_last, map_mul, map_mul]
      refine IsUnit.mul ?_ ?_
      · rw [A.deleteLast.mvPolyAffineHom_prodPoly]
        exact IsLocalization.Away.algebraMap_isUnit (A.gmFibre hlast t₀).prodPoly
      · rw [A.mvPolyAffineHom_gmFibre_eq_comp hlast t₀]
        have hL : mvPolyAffineEquiv (coordChangeToZero (A.lin (Fin.last K)) hlast)
            (coordChangeShift (A.lin (Fin.last K)) hlast (A.const (Fin.last K)))
            (A.linearPoly (Fin.last K)) = MvPolynomial.X 0 := by
          rw [mvPolyAffineEquiv_apply, A.mvPolyAffineHom_linearPoly]
          exact A.affinePullback_coordChangeToZero_linearPoly (Fin.last K) hlast
        simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hL, substFirstCoord_X_zero]
        exact t₀.isUnit.map ((algebraMap (MvPolynomial (Fin D') k) _).comp MvPolynomial.C))

@[simp]
lemma gmFibreAlgHom_algebraMap {D' K : ℕ} (A : AffineHyperplaneArrangement k (D' + 1) (K + 1))
    (hlast : A.lin (Fin.last K) ≠ 0) (t₀ : kˣ) (P : MvPolynomial (Fin (D' + 1)) k) :
    A.gmFibreAlgHom hlast t₀ (algebraMap (MvPolynomial (Fin (D' + 1)) k) A.complementRing P) =
      algebraMap (MvPolynomial (Fin D') k) (A.gmFibre hlast t₀).complementRing
        (mvPolyAffineHom (A.lastHyperplaneLin hlast)
          (coordChangeToZero (A.lin (Fin.last K)) hlast (Pi.single 0 (t₀ : k)) +
            coordChangeShift (A.lin (Fin.last K)) hlast (A.const (Fin.last K))) P) := by
  simp [gmFibreAlgHom]

lemma gmFibreAlgHom_linearPoly_last {D' K : ℕ}
    (A : AffineHyperplaneArrangement k (D' + 1) (K + 1)) (hlast : A.lin (Fin.last K) ≠ 0)
    (t₀ : kˣ) :
    A.gmFibreAlgHom hlast t₀
        (algebraMap (MvPolynomial (Fin (D' + 1)) k) A.complementRing (A.linearPoly (Fin.last K))) =
      algebraMap k (A.gmFibre hlast t₀).complementRing (t₀ : k) := by
  rw [A.gmFibreAlgHom_algebraMap, A.mvPolyAffineHom_gmFibre_eq_comp hlast t₀]
  have hL : mvPolyAffineEquiv (coordChangeToZero (A.lin (Fin.last K)) hlast)
      (coordChangeShift (A.lin (Fin.last K)) hlast (A.const (Fin.last K)))
      (A.linearPoly (Fin.last K)) = MvPolynomial.X 0 := by
    rw [mvPolyAffineEquiv_apply, A.mvPolyAffineHom_linearPoly]
    exact A.affinePullback_coordChangeToZero_linearPoly (Fin.last K) hlast
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hL, substFirstCoord_X_zero]
  rw [← MvPolynomial.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply k (MvPolynomial (Fin D') k)]

/-- On the fibre `{L_{last} = t₀}`, `A.phaseElem` restricts to `(A.gmFibre hlast t₀).phaseElem`
plus the constant scalar `A.coeff (Fin.last K) * t₀⁻¹`. -/
@[simp]
theorem gmFibreAlgHom_phaseElem {D' K : ℕ}
    (A : AffineHyperplaneArrangement k (D' + 1) (K + 1)) (hlast : A.lin (Fin.last K) ≠ 0)
    (t₀ : kˣ) :
    A.gmFibreAlgHom hlast t₀ A.phaseElem =
      (A.gmFibre hlast t₀).phaseElem +
        algebraMap k (A.gmFibre hlast t₀).complementRing
          (A.coeff (Fin.last K) * ((t₀⁻¹ : kˣ) : k)) := by
  unfold phaseElem
  rw [Fin.sum_univ_castSucc, map_add, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, A.gmFibreAlgHom_algebraMap]
    have hC : mvPolyAffineHom (A.lastHyperplaneLin hlast)
        (coordChangeToZero (A.lin (Fin.last K)) hlast (Pi.single 0 (t₀ : k)) +
          coordChangeShift (A.lin (Fin.last K)) hlast (A.const (Fin.last K)))
        (MvPolynomial.C (A.coeff j.castSucc)) =
        MvPolynomial.C ((A.gmFibre hlast t₀).coeff j) := by
      simp [gmFibre, deleteLast, affinePullback]
    rw [hC]
    congr 1
    exact map_unit_inv_eq (A.gmFibreAlgHom hlast t₀).toRingHom
      (by
        change A.gmFibreAlgHom hlast t₀
            (algebraMap (MvPolynomial (Fin (D' + 1)) k) A.complementRing
              (A.linearPoly j.castSucc)) = _
        rw [A.gmFibreAlgHom_algebraMap, ← A.deleteLast_linearPoly j,
          A.deleteLast.mvPolyAffineHom_linearPoly]
        rfl)
      (A.linearPoly_isUnit j.castSucc) ((A.gmFibre hlast t₀).linearPoly_isUnit j)
  · rw [map_mul, A.gmFibreAlgHom_algebraMap, map_mul, mvPolyAffineHom_C,
      ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply k (MvPolynomial (Fin D') k)]
    congr 1
    have hu : IsUnit (algebraMap k (A.gmFibre hlast t₀).complementRing (t₀ : k)) :=
      t₀.isUnit.map (algebraMap k _)
    have hinv := map_unit_inv_eq (A.gmFibreAlgHom hlast t₀).toRingHom
      (A.gmFibreAlgHom_linearPoly_last hlast t₀) (A.linearPoly_isUnit (Fin.last K)) hu
    change (A.gmFibreAlgHom hlast t₀).toRingHom ↑(A.linearPoly_isUnit (Fin.last K)).unit⁻¹ = _
    rw [hinv]
    refine hu.mul_left_cancel ?_
    rw [show algebraMap k (A.gmFibre hlast t₀).complementRing (t₀ : k) *
        (↑hu.unit⁻¹ : (A.gmFibre hlast t₀).complementRing) = 1 from hu.unit.mul_inv,
      ← map_mul, Units.mul_inv, map_one]

/-- **Fibre pullback square for `projGm`**: the scheme-theoretic fibre of `A.projGm` over
`t₀ : kˣ` is canonically isomorphic to `(A.gmFibre hlast t₀).complementScheme`. -/
theorem isPullback_gmFibre {D' K : ℕ}
    (A : AffineHyperplaneArrangement k (D' + 1) (K + 1)) (hlast : A.lin (Fin.last K) ≠ 0)
    (t₀ : kˣ) :
    IsPullback
      (A.gmFibre hlast t₀).toSpec
      (Spec.map (CommRingCat.ofHom (A.gmFibreAlgHom hlast t₀).toRingHom))
      (Spec.map (CommRingCat.ofHom (evalGm t₀).toRingHom))
      A.projGm := by
  let eA := A.gmAlignEquiv hlast
  have hfib_prod : substFirstCoord (t₀ : k) (A.gmAlignArr hlast).deleteLast.prodPoly =
      (A.gmFibre hlast t₀).prodPoly := by
    have hcomp := congrArg (fun φ => φ A.deleteLast.prodPoly)
      (A.mvPolyAffineHom_gmFibre_eq_comp hlast t₀)
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, mvPolyAffineEquiv_apply] at hcomp
    rw [A.deleteLast.mvPolyAffineHom_prodPoly, A.deleteLast.mvPolyAffineHom_prodPoly] at hcomp
    exact hcomp.symm
  let eF : Localization.Away (substFirstCoord (t₀ : k) (A.gmAlignArr hlast).deleteLast.prodPoly) ≃ₐ[k]
      (A.gmFibre hlast t₀).complementRing :=
    localizationAwayCongr hfib_prod
  have ht₀_ne : Polynomial.eval (t₀ : k) (Polynomial.X : Polynomial k) ≠ 0 := by simp
  have hbase := isPullback_firstCoordFibre (Polynomial.X : Polynomial k)
    (A.gmAlignArr hlast).deleteLast.prodPoly (t₀ : k) ht₀_ne
  refine hbase.of_iso
    (Scheme.Spec.mapIso eF.toRingEquiv.toCommRingCatIso.op).symm
    (Iso.refl _)
    (Scheme.Spec.mapIso eA.toRingEquiv.toCommRingCatIso.op)
    (Iso.refl _)
    ?_ ?_ ?_ ?_
  · simp only [Iso.refl_hom, Category.comp_id]
    change Spec.map _ = Spec.map eF.toRingEquiv.toCommRingCatIso.inv ≫ Spec.map _
    rw [← Spec.map_comp]
    congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun c => ?_)
    exact (eF.symm.commutes c).symm
  · change Spec.map _ ≫ Spec.map eA.toRingEquiv.toCommRingCatIso.hom =
      Spec.map eF.toRingEquiv.toCommRingCatIso.inv ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun r => ?_)
    have hcomp : eF.toAlgHom.comp
        ((firstCoordFibreAlgHom (Polynomial.X : Polynomial k)
          (A.gmAlignArr hlast).deleteLast.prodPoly (t₀ : k) ht₀_ne).comp eA.toAlgHom) =
        A.gmFibreAlgHom hlast t₀ := by
      refine IsLocalization.algHom_ext (Submonoid.powers A.prodPoly) ?_
      refine AlgHom.ext fun P => ?_
      change eF (firstCoordFibreAlgHom (Polynomial.X : Polynomial k)
          (A.gmAlignArr hlast).deleteLast.prodPoly (t₀ : k) ht₀_ne
          (eA (algebraMap (MvPolynomial (Fin (D' + 1)) k) A.complementRing P))) =
        A.gmFibreAlgHom hlast t₀ (algebraMap (MvPolynomial (Fin (D' + 1)) k) A.complementRing P)
      rw [gmFibreAlgHom_algebraMap, A.gmAlignEquiv_algebraMap, firstCoordFibreAlgHom_algebraMap,
        localizationAwayCongr_algebraMap]
      congr 1
      exact (congrArg (fun φ => φ P) (A.mvPolyAffineHom_gmFibre_eq_comp hlast t₀)).symm
    have hr := congrArg (fun φ => φ r) hcomp
    apply eF.injective
    change eF (firstCoordFibreAlgHom (Polynomial.X : Polynomial k)
        (A.gmAlignArr hlast).deleteLast.prodPoly (t₀ : k) ht₀_ne (eA r)) =
      eF (eF.symm (A.gmFibreAlgHom hlast t₀ r))
    rw [AlgEquiv.apply_symm_apply]
    exact hr
  · simp [evalGm]
  · have hring :
        CommRingCat.ofHom
          (firstCoordProjAlgHom (Polynomial.X : Polynomial k)
            (A.gmAlignArr hlast).deleteLast.prodPoly).toRingHom =
        CommRingCat.ofHom A.gmToComplAlgHom.toRingHom ≫
          eA.toRingEquiv.toCommRingCatIso.hom :=
      CommRingCat.hom_ext (RingHom.ext fun b =>
        (congrArg (fun φ => φ b) (A.gmAlignEquiv_comp_gmToComplAlgHom hlast)).symm)
    simp only [Iso.refl_hom, Category.comp_id]
    change Spec.map _ = Spec.map eA.toRingEquiv.toCommRingCatIso.hom ≫ Spec.map _
    rw [← Spec.map_comp, hring]

end DeletionAndGm

/-- Partial phase sum over a subset `S : Finset (Fin K)` of hyperplanes. -/
def phaseSubset {k : Type u} [Field k] {D K : ℕ} (A : AffineHyperplaneArrangement k D K)
    (S : Finset (Fin K)) : A.complementRing :=
  ∑ j ∈ S,
    algebraMap (MvPolynomial (Fin D) k) A.complementRing (MvPolynomial.C (A.coeff j)) *
      ↑(A.linearPoly_isUnit j).unit⁻¹

lemma phaseElem_eq_phaseSubset_add_compl {k : Type u} [Field k] {D K : ℕ}
    (A : AffineHyperplaneArrangement k D K) (S : Finset (Fin K)) :
    A.phaseElem = A.phaseSubset S + A.phaseSubset Sᶜ := by
  unfold phaseElem phaseSubset
  exact (Finset.sum_add_sum_compl S _).symm

end AffineHyperplaneArrangement

/-! ## §4. Active-Cluster MDS Arrangements, Generic Transverse Slices, & Active-Cluster Projection -/

section SubspaceAvoidance

/-- **Infinite-field finite-subspace avoidance**: over an infinite field `k`, a finite collection
of proper submodules of a `k`-vector space `V` cannot cover `V`. -/
theorem exists_not_mem_finset_submodules {k : Type*} [Field k] [Infinite k]
    {V : Type*} [AddCommGroup V] [Module k V]
    (S : Finset (Submodule k V)) (hS : ∀ W ∈ S, W ≠ ⊤) :
    ∃ v : V, ∀ W ∈ S, v ∉ W := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert W₀ S' hW₀ ih =>
    obtain ⟨v, hv⟩ := ih (fun W hW => hS W (Finset.mem_insert_of_mem hW))
    by_cases hv0 : v ∈ W₀
    · have hW₀_ne : W₀ ≠ ⊤ := hS W₀ (Finset.mem_insert_self W₀ S')
      obtain ⟨u, hu⟩ : ∃ u : V, u ∉ W₀ := by
        by_contra hall
        push Not at hall
        exact hW₀_ne (Submodule.eq_top_iff'.mpr hall)
      -- For each `W ∈ S'`, at most one scalar `t : k` satisfies `u + t • v ∈ W`.
      let bad : Set k := ⋃ W ∈ S', {t : k | u + t • v ∈ W}
      have hbad_fin : bad.Finite := by
        refine S'.finite_toSet.biUnion fun W hW => ?_
        refine Set.Subsingleton.finite fun t₁ ht₁ t₂ ht₂ => ?_
        by_contra hne
        have hsub : (t₁ - t₂) • v ∈ W := by
          have hdiff : (u + t₁ • v) - (u + t₂ • v) ∈ W := W.sub_mem ht₁ ht₂
          have heq : (u + t₁ • v) - (u + t₂ • v) = (t₁ - t₂) • v := by
            rw [sub_smul]
            abel
          rwa [heq] at hdiff
        have hvW : v ∈ W := by
          have h1 := W.smul_mem (t₁ - t₂)⁻¹ hsub
          rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at h1
        exact hv W hW hvW
      obtain ⟨t, ht⟩ := hbad_fin.exists_notMem
      refine ⟨u + t • v, fun W hW => ?_⟩
      rcases Finset.mem_insert.mp hW with rfl | hW'
      · intro hmem
        have huW : u ∈ W := by
          have hsub := W.sub_mem hmem (W.smul_mem t hv0)
          simpa using hsub
        exact hu huW
      · intro hmem
        exact ht (Set.mem_biUnion hW' hmem)
    · refine ⟨v, fun W hW => ?_⟩
      rcases Finset.mem_insert.mp hW with rfl | hW'
      · exact hv0
      · exact hv W hW'

/-- If `u ∉ W` in `Fin D → k`, there exists a vector `w : Fin D → k` pairing to `1` with `u` and
to `0` with every vector in `W`. -/
lemma exists_dot_eq_one_and_orth {k : Type u} [Field k] {D : ℕ}
    (W : Submodule k (Fin D → k)) (u : Fin D → k) (hu : u ∉ W) :
    ∃ w : Fin D → k, (∑ i : Fin D, u i * w i = 1) ∧ ∀ v ∈ W, ∑ i : Fin D, v i * w i = 0 := by
  obtain ⟨f, hfW, hfu⟩ := LinearMap.exists_extend_of_notMem (0 : W →ₗ[k] k) hu (1 : k)
  refine ⟨fun i => f (Pi.single i 1), ?_, ?_⟩
  · have hdot : ∀ v : Fin D → k, ∑ i : Fin D, v i * f (Pi.single i 1) = f v := fun v => by
      have hv : v = ∑ i : Fin D, v i • Pi.single i (1 : k) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hv]
      simp [map_sum, map_smul, smul_eq_mul]
    rw [hdot u, hfu]
  · intro v hv
    have hdot : ∑ i : Fin D, v i * f (Pi.single i 1) = f v := by
      have hv_eq : v = ∑ i : Fin D, v i • Pi.single i (1 : k) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hv_eq]
      simp [map_sum, map_smul, smul_eq_mul]
    rw [hdot]
    have hcomp := congrArg (fun φ : W →ₗ[k] k => φ ⟨v, hv⟩) hfW
    simpa using hcomp

end SubspaceAvoidance

/-- An affine hyperplane arrangement grouped into `M` parallel clusters with nonzero cluster
normals `normal : Fin M → (Fin D → k)`. -/
structure ClusterArrangement (k : Type u) [Field k] (D K M : ℕ) extends
    AffineHyperplaneArrangement k D K where
  cluster : Fin K → Fin M
  normal : Fin M → (Fin D → k)
  normal_ne_zero : ∀ m, normal m ≠ 0
  lin_eq_normal : ∀ j, lin j = normal (cluster j)

namespace ClusterArrangement

section Basic

variable {k : Type u} [Field k] {D K M : ℕ} (C : ClusterArrangement k D K M)

/-- **MDS condition**: every subset of at most `D` cluster normals is linearly independent over `k`. -/
def IsMDS : Prop :=
  ∀ S : Finset (Fin M), S.card ≤ D → LinearIndependent k (fun m : S => C.normal m)

/-- Sum of phase coefficients of all hyperplanes in cluster `m` with constant term `b`. -/
def clusterResidueAt (m : Fin M) (b : k) : k := by
  classical
  exact ∑ j ∈ Finset.univ.filter (fun j : Fin K => C.cluster j = m ∧ C.const j = b), C.coeff j

/-- Cluster `m` is active if it has nonzero total residue along at least one translate `b : k`. -/
def IsActiveCluster (m : Fin M) : Prop :=
  ∃ b : k, C.clusterResidueAt m b ≠ 0

/-- The finset of active clusters of `C`. -/
def activeClusters : Finset (Fin M) := by
  classical
  exact Finset.univ.filter C.IsActiveCluster

@[simp]
lemma mem_activeClusters (m : Fin M) : m ∈ C.activeClusters ↔ C.IsActiveCluster m := by
  classical
  simp [activeClusters]

lemma linearPoly_ne_zero (j : Fin K) : C.linearPoly j ≠ 0 :=
  C.toAffineHyperplaneArrangement.linearPoly_ne_zero_of_lin_ne_zero
    (by rw [C.lin_eq_normal j]; exact C.normal_ne_zero (C.cluster j))

lemma prodPoly_ne_zero : C.prodPoly ≠ 0 :=
  C.toAffineHyperplaneArrangement.prodPoly_ne_zero_iff.mpr C.linearPoly_ne_zero

lemma irreducibleSpace_complementScheme : IrreducibleSpace C.complementScheme :=
  C.toAffineHyperplaneArrangement.irreducibleSpace_complementScheme C.prodPoly_ne_zero

lemma connectedSpace_complementScheme : ConnectedSpace C.complementScheme :=
  C.toAffineHyperplaneArrangement.connectedSpace_complementScheme C.prodPoly_ne_zero

/-- Base change of a `ClusterArrangement` along a field homomorphism `φ : k →+* L`. -/
def baseChange {L : Type v} [Field L] (φ : k →+* L) : ClusterArrangement L D K M where
  toAffineHyperplaneArrangement := C.toAffineHyperplaneArrangement.baseChange φ
  cluster := C.cluster
  normal m i := φ (C.normal m i)
  normal_ne_zero m := by
    intro h0
    apply C.normal_ne_zero m
    ext i
    exact φ.injective (by simpa using congrFun h0 i)
  lin_eq_normal j := by
    ext i
    change φ (C.lin j i) = φ (C.normal (C.cluster j) i)
    rw [C.lin_eq_normal j]

/-- Field base change preserves the MDS property. -/
theorem baseChange_isMDS {L : Type v} [Field L] (φ : k →+* L) (hMDS : C.IsMDS) :
    (C.baseChange φ).IsMDS := by
  intro S hS
  have hlin : LinearIndependent k (fun m : S => C.normal m.1) := hMDS S hS
  let f : (S → k) →ₗ[k] (Fin D → k) :=
    Fintype.linearCombination k (fun m : S => C.normal m.1)
  have hf_inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot]
    exact LinearMap.ker_eq_bot.mpr (by
      intro c₁ c₂ h
      have h0 : f (c₁ - c₂) = 0 := by rw [map_sub, h, sub_self]
      have hsub := (Fintype.linearIndependent_iff.mp hlin) (c₁ - c₂) h0
      ext m
      exact sub_eq_zero.mp (hsub m))
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective f (LinearMap.ker_eq_bot.mpr hf_inj)
  have hB : ∀ m₁ m₂ : S, ∑ i : Fin D, g (Pi.single i 1) m₁ * C.normal m₂.1 i =
      if m₁ = m₂ then 1 else 0 := fun m₁ m₂ => by
    have hcomp := congrFun (congrArg (fun ψ : (S → k) →ₗ[k] (S → k) => ψ (Pi.single m₂ 1)) hg) m₁
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hcomp
    have hfm₂ : f (Pi.single m₂ 1) = C.normal m₂.1 := by
      simp only [f, Fintype.linearCombination_apply]
      rw [Finset.sum_eq_single m₂]
      · simp
      · intro m _ hm; simp [Pi.single_eq_of_ne hm]
      · intro hm; exact absurd (Finset.mem_univ m₂) hm
    have hg_sum : g (C.normal m₂.1) m₁ = ∑ i : Fin D, g (Pi.single i 1) m₁ * C.normal m₂.1 i := by
      have hv : C.normal m₂.1 = ∑ i : Fin D, C.normal m₂.1 i • Pi.single i (1 : k) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hfm₂, hg_sum] at hcomp
    simpa [Pi.single_apply, eq_comm] using hcomp
  rw [Fintype.linearIndependent_iff]
  intro c hc m₁
  have hzero : ∑ i : Fin D, φ (g (Pi.single i 1) m₁) *
      (∑ m₂ : S, c m₂ • (C.baseChange φ).normal m₂.1) i = 0 := by
    rw [hc]
    simp
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum] at hzero
  rw [Finset.sum_comm] at hzero
  have hterm : ∀ m₂ : S,
      ∑ i : Fin D, φ (g (Pi.single i 1) m₁) * (c m₂ * (C.baseChange φ).normal m₂.1 i) =
        c m₂ * (if m₁ = m₂ then 1 else 0) := fun m₂ => by
    have hrearr : ∑ i : Fin D, φ (g (Pi.single i 1) m₁) * (c m₂ * (C.baseChange φ).normal m₂.1 i) =
        c m₂ * φ (∑ i : Fin D, g (Pi.single i 1) m₁ * C.normal m₂.1 i) := by
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change φ (g (Pi.single i 1) m₁) * (c m₂ * φ (C.normal m₂.1 i)) =
        c m₂ * φ (g (Pi.single i 1) m₁ * C.normal m₂.1 i)
      rw [map_mul]
      ring
    rw [hrearr, hB m₁ m₂]
    split_ifs <;> simp
  simp only [hterm, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true] at hzero
  exact hzero

lemma baseChange_clusterResidueAt {L : Type v} [Field L] (φ : k →+* L) (m : Fin M) (b : k) :
    (C.baseChange φ).clusterResidueAt m (φ b) = φ (C.clusterResidueAt m b) := by
  classical
  unfold clusterResidueAt
  rw [map_sum]
  refine Finset.sum_congr ?_ fun j _ => rfl
  ext j
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  change (C.cluster j = m ∧ φ (C.const j) = φ b) ↔ (C.cluster j = m ∧ C.const j = b)
  exact and_congr_right fun _ => φ.injective.eq_iff

lemma baseChange_isActiveCluster_iff {L : Type v} [Field L] (φ : k →+* L) (m : Fin M) :
    (C.baseChange φ).IsActiveCluster m ↔ C.IsActiveCluster m := by
  classical
  constructor
  · rintro ⟨b', hb'⟩
    have hne : (Finset.univ.filter (fun j : Fin K =>
        (C.baseChange φ).cluster j = m ∧ (C.baseChange φ).const j = b')).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hb'
      unfold clusterResidueAt
      convert Finset.sum_empty
    obtain ⟨j₀, hj₀⟩ := hne
    have hj₀' := (Finset.mem_filter.mp hj₀).2
    have hconst_eq : φ (C.const j₀) = b' := hj₀'.2
    refine ⟨C.const j₀, ?_⟩
    rw [← hconst_eq, C.baseChange_clusterResidueAt φ m (C.const j₀)] at hb'
    intro h0
    rw [h0, map_zero] at hb'
    exact hb' rfl
  · rintro ⟨b, hb⟩
    refine ⟨φ b, ?_⟩
    rw [C.baseChange_clusterResidueAt φ m b]
    exact fun h0 => hb (φ.injective (h0.trans (map_zero φ).symm))

lemma baseChange_activeClusters {L : Type v} [Field L] (φ : k →+* L) :
    (C.baseChange φ).activeClusters = C.activeClusters := by
  ext m
  simp [C.baseChange_isActiveCluster_iff φ m]

/-- Affine-linear coordinate transform of a `ClusterArrangement` by an invertible linear map `T`
and shift `s`. -/
def affineTransform (T : (Fin D → k) ≃ₗ[k] (Fin D → k)) (s : Fin D → k) :
    ClusterArrangement k D K M where
  toAffineHyperplaneArrangement := C.toAffineHyperplaneArrangement.affinePullback T.toLinearMap s
  cluster := C.cluster
  normal m r := ∑ i : Fin D, C.normal m i * T (Pi.single r 1) i
  normal_ne_zero m := by
    intro h0
    apply C.normal_ne_zero m
    ext i
    have hdot : ∀ w : Fin D → k, ∑ j : Fin D, C.normal m j * T w j = 0 := fun w => by
      have h1 : ∑ r : Fin D, (∑ j : Fin D, C.normal m j * T (Pi.single r 1) j) * w r = 0 := by
        refine Finset.sum_eq_zero fun r _ => ?_
        have hr : ∑ j : Fin D, C.normal m j * T (Pi.single r 1) j = 0 := congrFun h0 r
        rw [hr, zero_mul]
      rw [← h1]
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      change C.normal m j * T.toLinearMap w j = _
      rw [linearMap_apply_eq_sum T.toLinearMap w j, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only [LinearEquiv.coe_coe]
      ring
    have hi := hdot (T.symm (Pi.single i 1))
    simp only [LinearEquiv.apply_symm_apply] at hi
    rw [Finset.sum_eq_single i] at hi
    · simpa using hi
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · intro hi'; exact absurd (Finset.mem_univ i) hi'
  lin_eq_normal j := by
    ext r
    dsimp only [AffineHyperplaneArrangement.affinePullback]
    simp [C.lin_eq_normal j]

theorem affineTransform_isMDS (T : (Fin D → k) ≃ₗ[k] (Fin D → k)) (s : Fin D → k)
    (hMDS : C.IsMDS) : (C.affineTransform T s).IsMDS := by
  intro S hS
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let v : Fin D → k := ∑ m : S, c m • C.normal m.1
  have hv_dot : ∀ w : Fin D → k, ∑ i : Fin D, v i * T w i = 0 := fun w => by
    have h1 : ∀ r : Fin D, ∑ i : Fin D, v i * T (Pi.single r 1) i = 0 := fun r => by
      have hr := congrFun hc r
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hr
      simp only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      convert hr using 2 with m _
      change ∑ x : Fin D, c m * C.normal m.1 x * T (Pi.single r 1) x =
        c m * ∑ x : Fin D, C.normal m.1 x * T (Pi.single r 1) x
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have h2 : ∑ r : Fin D, (∑ i : Fin D, v i * T (Pi.single r 1) i) * w r = 0 := by
      refine Finset.sum_eq_zero fun r _ => by rw [h1 r, zero_mul]
    rw [← h2]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    change v i * T.toLinearMap w i = _
    rw [linearMap_apply_eq_sum T.toLinearMap w i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [LinearEquiv.coe_coe]
    ring
  have hv0 : v = 0 := by
    ext i
    have hi := hv_dot (T.symm (Pi.single i 1))
    simp only [LinearEquiv.apply_symm_apply] at hi
    rw [Finset.sum_eq_single i] at hi
    · simpa using hi
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro hi'; exact absurd (Finset.mem_univ i) hi'
  exact Fintype.linearIndependent_iff.mp (hMDS S hS) c hv0

lemma affineTransform_clusterResidueAt (T : (Fin D → k) ≃ₗ[k] (Fin D → k)) (s : Fin D → k)
    (m : Fin M) (b : k) :
    (C.affineTransform T s).clusterResidueAt m ((∑ i : Fin D, C.normal m i * s i) + b) =
      C.clusterResidueAt m b := by
  classical
  unfold clusterResidueAt
  refine Finset.sum_congr ?_ fun j _ => rfl
  ext j
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  change (C.cluster j = m ∧ (∑ i : Fin D, C.lin j i * s i) + C.const j =
      (∑ i : Fin D, C.normal m i * s i) + b) ↔ (C.cluster j = m ∧ C.const j = b)
  refine and_congr_right fun hm => ?_
  rw [C.lin_eq_normal j, hm]
  exact add_right_inj _

lemma affineTransform_isActiveCluster_iff (T : (Fin D → k) ≃ₗ[k] (Fin D → k)) (s : Fin D → k)
    (m : Fin M) :
    (C.affineTransform T s).IsActiveCluster m ↔ C.IsActiveCluster m := by
  let δ := ∑ i : Fin D, C.normal m i * s i
  constructor
  · rintro ⟨b', hb'⟩
    refine ⟨b' - δ, ?_⟩
    have heq : δ + (b' - δ) = b' := add_sub_cancel _ _
    rwa [← C.affineTransform_clusterResidueAt T s m (b' - δ), heq]
  · rintro ⟨b, hb⟩
    refine ⟨δ + b, ?_⟩
    rwa [C.affineTransform_clusterResidueAt T s m b]

lemma affineTransform_activeClusters (T : (Fin D → k) ≃ₗ[k] (Fin D → k)) (s : Fin D → k) :
    (C.affineTransform T s).activeClusters = C.activeClusters := by
  ext m
  simp [C.affineTransform_isActiveCluster_iff T s m]

end Basic

/-! ### Generic Transverse MDS Hyperplane Slice & Local Product Splitting -/

section TransverseSlice

variable {k : Type u} [Field k]

/-- **Generic Transverse MDS Hyperplane Slice Theorem**:
Over an infinite field `k`, for any `D = D' + 1 ≥ 2` (`1 ≤ D'`) and any MDS cluster arrangement
`C : ClusterArrangement k (D' + 1) K M`, there exists an affine hyperplane
`H = {x | ∑ i, ℓ_lin i * x i + ℓ_const = 0}` with injective affine parameterization
`φ(y) = ι_H y + x₀` and restricted cluster arrangement `C_H : ClusterArrangement k D' K M`
satisfying:
1. `C_H.IsMDS`;
2. same-cluster shift & activity preservation (`C_H.const j₁ = C_H.const j₂ ↔ C.const j₁ = C.const j₂`
   whenever `C.cluster j₁ = C.cluster j₂`, and `C_H.activeClusters = C.activeClusters`);
3. **transversality at every `x ∈ H`**: there exists `w_x : Fin (D' + 1) → k` pairing to `1` with
   `ℓ_lin` and to `0` with every `C.lin j` vanishing at `x`. -/
theorem exists_transverse_mds_slice [Infinite k] {D' K M : ℕ} (hD' : 1 ≤ D')
    (C : ClusterArrangement k (D' + 1) K M) (hMDS : C.IsMDS) :
    ∃ (ℓ_lin : Fin (D' + 1) → k) (ℓ_const : k)
      (ι_H : (Fin D' → k) →ₗ[k] (Fin (D' + 1) → k)) (x₀ : Fin (D' + 1) → k)
      (C_H : ClusterArrangement k D' K M),
      ℓ_lin ≠ 0 ∧
      Function.Injective ι_H ∧
      (∀ y : Fin D' → k, ∑ i : Fin (D' + 1), ℓ_lin i * ι_H y i = 0) ∧
      (∑ i : Fin (D' + 1), ℓ_lin i * x₀ i) + ℓ_const = 0 ∧
      Set.range (fun y : Fin D' → k => ι_H y + x₀) =
        {x : Fin (D' + 1) → k | (∑ i : Fin (D' + 1), ℓ_lin i * x i) + ℓ_const = 0} ∧
      C_H.toAffineHyperplaneArrangement =
        C.toAffineHyperplaneArrangement.affinePullback ι_H x₀ ∧
      C_H.IsMDS ∧
      (∀ j₁ j₂ : Fin K, C.cluster j₁ = C.cluster j₂ →
        (C_H.const j₁ = C_H.const j₂ ↔ C.const j₁ = C.const j₂)) ∧
      (∀ m : Fin M, C_H.IsActiveCluster m ↔ C.IsActiveCluster m) ∧
      C_H.activeClusters = C.activeClusters ∧
      (∀ x : Fin (D' + 1) → k, (∑ i : Fin (D' + 1), ℓ_lin i * x i) + ℓ_const = 0 →
        ∃ w_x : Fin (D' + 1) → k,
          (∑ i : Fin (D' + 1), ℓ_lin i * w_x i = 1) ∧
          ∀ j : Fin K, (∑ i : Fin (D' + 1), C.lin j i * x i) + C.const j = 0 →
            ∑ i : Fin (D' + 1), C.lin j i * w_x i = 0) := by
  classical
  -- Step A: Choose `ℓ_lin` outside the span of every subset of `≤ D'` cluster normals.
  let smallSubsets : Finset (Finset (Fin M)) :=
    Finset.univ.powerset.filter (fun T : Finset (Fin M) => T.card ≤ D')
  let badSubmodules : Finset (Submodule k (Fin (D' + 1) → k)) :=
    smallSubsets.image (fun (T : Finset (Fin M)) => Submodule.span k (C.normal '' (T : Set (Fin M))))
  have hbad_proper : ∀ W ∈ badSubmodules, W ≠ ⊤ := by
    intro W hW
    rcases Finset.mem_image.mp hW with ⟨T, hT, rfl⟩
    have hTcard : T.card ≤ D' := (Finset.mem_filter.mp hT).2
    intro htop
    have hdim_top : Module.finrank k (Submodule.span k (C.normal '' (T : Set (Fin M)))) = D' + 1 := by
      rw [htop, finrank_top, Module.finrank_fin_fun]
    have hdim_le : Module.finrank k (Submodule.span k (C.normal '' (T : Set (Fin M)))) ≤ T.card := by
      have h1 : C.normal '' (T : Set (Fin M)) = ((T.image C.normal : Finset _) : Set _) := by
        ext v; simp
      rw [h1]
      exact (finrank_span_le_card _).trans (by simpa using Finset.card_image_le (f := C.normal) (s := T))
    omega
  obtain ⟨ℓ_lin, hℓ_avoid_fin⟩ := exists_not_mem_finset_submodules badSubmodules hbad_proper
  have hℓ_avoid : ∀ T : Finset (Fin M), T.card ≤ D' →
      ℓ_lin ∉ Submodule.span k (C.normal '' (T : Set (Fin M))) := by
    intro T hT
    apply hℓ_avoid_fin
    refine Finset.mem_image.mpr ⟨T, ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ T), hT⟩
  have hℓ_ne : ℓ_lin ≠ 0 := by
    intro h0
    have hmem : (0 : Fin (D' + 1) → k) ∈ Submodule.span k (C.normal '' ((∅ : Finset (Fin M)) : Set (Fin M))) :=
      Submodule.zero_mem _
    exact hℓ_avoid ∅ (Nat.zero_le D') (h0 ▸ hmem)
  -- Step B: Choose `ℓ_const` avoiding the 0-dimensional intersection points of `(D' + 1)`-subsets.
  let fullSubsets : Finset (Finset (Fin K)) :=
    Finset.univ.powerset.filter (fun T : Finset (Fin K) =>
      T.card = D' + 1 ∧ LinearIndependent k (fun j : T => C.lin j.1))
  let badVal (T : Finset (Fin K)) : Set k :=
    {c : k | ∃ x : Fin (D' + 1) → k,
      (∑ i : Fin (D' + 1), ℓ_lin i * x i) + c = 0 ∧
      ∀ j ∈ T, (∑ i : Fin (D' + 1), C.lin j i * x i) + C.const j = 0}
  have hbadVal_sub : ∀ T ∈ fullSubsets, (badVal T).Subsingleton := by
    intro T hT c₁ hc₁ c₂ hc₂
    obtain ⟨hTcard, hTlin⟩ := (Finset.mem_filter.mp hT).2
    obtain ⟨x₁, hx₁_ℓ, hx₁_T⟩ := hc₁
    obtain ⟨x₂, hx₂_ℓ, hx₂_T⟩ := hc₂
    have hspan_top : Submodule.span k (Set.range (fun j : T => C.lin j.1)) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_eq_card hTlin, Fintype.card_coe, hTcard, Module.finrank_fin_fun]
    have hx_eq : x₁ = x₂ := by
      let f : (Fin (D' + 1) → k) →ₗ[k] k :=
        { toFun := fun v => ∑ i : Fin (D' + 1), v i * (x₁ i - x₂ i)
          map_add' := fun v₁ v₂ => by simp [add_mul, Finset.sum_add_distrib]
          map_smul' := fun a v => by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum] }
      have hf_zero_on : ∀ v ∈ Set.range (fun j : T => C.lin j.1), f v = 0 := by
        rintro _ ⟨⟨j, hj⟩, rfl⟩
        change ∑ i : Fin (D' + 1), C.lin j i * (x₁ i - x₂ i) = 0
        have h1 := hx₁_T j hj
        have h2 := hx₂_T j hj
        have hsub : ((∑ i : Fin (D' + 1), C.lin j i * x₁ i) + C.const j) -
            ((∑ i : Fin (D' + 1), C.lin j i * x₂ i) + C.const j) = 0 := by
          rw [h1, h2, sub_self]
        simpa [mul_sub, Finset.sum_sub_distrib] using hsub
      have hker : Submodule.span k (Set.range (fun j : T => C.lin j.1)) ≤ LinearMap.ker f :=
        Submodule.span_le.mpr fun v hv => LinearMap.mem_ker.mpr (hf_zero_on v hv)
      rw [hspan_top] at hker
      ext i
      have hi : f (Pi.single i 1) = 0 := LinearMap.mem_ker.mp (hker Submodule.mem_top)
      have hi' : x₁ i - x₂ i = 0 := by
        change ∑ r : Fin (D' + 1),
            Pi.single (M := fun _ : Fin (D' + 1) => k) i (1 : k) r * (x₁ r - x₂ r) = 0 at hi
        rw [Finset.sum_eq_single i] at hi
        · simpa using hi
        · intro r _ hri; simp [Pi.single_eq_of_ne hri]
        · intro hi''; exact absurd (Finset.mem_univ i) hi''
      exact sub_eq_zero.mp hi'
    subst hx_eq
    have hdiff := congrArg (fun z => z - ∑ i : Fin (D' + 1), ℓ_lin i * x₁ i) (hx₁_ℓ.trans hx₂_ℓ.symm)
    simpa [add_sub_cancel_left] using hdiff
  have hbad_fin : (⋃ T ∈ fullSubsets, badVal T).Finite :=
    fullSubsets.finite_toSet.biUnion fun T hT => (hbadVal_sub T hT).finite
  obtain ⟨ℓ_const, hℓ_const_notMem⟩ := hbad_fin.exists_notMem
  -- Step C: Construct explicit hyperplane parameterization `φ(y) = ι_H y + x₀` and `C_H`.
  let T_H := coordChangeToZero ℓ_lin hℓ_ne
  let x₀ := coordChangeShift ℓ_lin hℓ_ne ℓ_const
  let ι_H : (Fin D' → k) →ₗ[k] (Fin (D' + 1) → k) :=
    { toFun := fun y => T_H (Fin.cons 0 y)
      map_add' := fun y₁ y₂ => by
        rw [← map_add]; congr 1; ext i; refine Fin.cases ?_ (fun r => ?_) i <;> simp
      map_smul' := fun a y => by
        rw [← map_smul]; congr 1; ext i; refine Fin.cases ?_ (fun r => ?_) i <;> simp }
  have hι_inj : Function.Injective ι_H := by
    intro y₁ y₂ h
    have hcons : Fin.cons (0 : k) y₁ = Fin.cons 0 y₂ := T_H.injective h
    ext r
    simpa using congrFun hcons r.succ
  have hι_orth : ∀ y : Fin D' → k, ∑ i : Fin (D' + 1), ℓ_lin i * ι_H y i = 0 := fun y => by
    simpa [ι_H, T_H] using dot_coordChangeToZero ℓ_lin hℓ_ne (Fin.cons 0 y)
  have hx₀_on : (∑ i : Fin (D' + 1), ℓ_lin i * x₀ i) + ℓ_const = 0 :=
    dot_coordChangeShift ℓ_lin hℓ_ne ℓ_const
  have hrange : Set.range (fun y : Fin D' → k => ι_H y + x₀) =
      {x : Fin (D' + 1) → k | (∑ i : Fin (D' + 1), ℓ_lin i * x i) + ℓ_const = 0} := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      simp only [Set.mem_ofPred_eq, Pi.add_apply, mul_add, Finset.sum_add_distrib,
        hι_orth y, zero_add, hx₀_on]
    · intro hx
      let w := T_H.symm (x - x₀)
      have hw0 : w 0 = 0 := by
        have hdot := dot_coordChangeToZero ℓ_lin hℓ_ne w
        simp only [w, T_H, LinearEquiv.apply_symm_apply, Pi.sub_apply, mul_sub,
          Finset.sum_sub_distrib] at hdot
        have hx' : ∑ i : Fin (D' + 1), ℓ_lin i * x i = -ℓ_const := eq_neg_of_add_eq_zero_left hx
        have hx₀' : ∑ i : Fin (D' + 1), ℓ_lin i * x₀ i = -ℓ_const := eq_neg_of_add_eq_zero_left hx₀_on
        rw [hx', hx₀', sub_self] at hdot
        exact hdot.symm
      refine ⟨Fin.tail w, ?_⟩
      have hcons : Fin.cons (0 : k) (Fin.tail w) = w := by
        ext i
        refine Fin.cases ?_ (fun r => ?_) i
        · simp [hw0]
        · simp [Fin.tail]
      change T_H (Fin.cons 0 (Fin.tail w)) + x₀ = x
      rw [hcons]
      simp [w]
  -- Prove restricted normals are MDS (which also yields `normal_ne_zero` since `1 ≤ D'`).
  let normal_H : Fin M → (Fin D' → k) := fun m r =>
    ∑ i : Fin (D' + 1), C.normal m i * ι_H (Pi.single r 1) i
  have hMDS_H : ∀ S : Finset (Fin M), S.card ≤ D' →
      LinearIndependent k (fun m : S => normal_H m.1) := by
    intro S hS
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let v : Fin (D' + 1) → k := ∑ m : S, c m • C.normal m.1
    have hv_orth : ∀ y : Fin D' → k, ∑ i : Fin (D' + 1), v i * ι_H y i = 0 := fun y => by
      have h1 : ∀ r : Fin D', ∑ i : Fin (D' + 1), v i * ι_H (Pi.single r 1) i = 0 := fun r => by
        have hr := congrFun hc r
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hr
        simp only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
        rw [Finset.sum_comm]
        convert hr using 2 with m _
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      have h2 : ∑ r : Fin D', (∑ i : Fin (D' + 1), v i * ι_H (Pi.single r 1) i) * y r = 0 :=
        Finset.sum_eq_zero fun r _ => by rw [h1 r, zero_mul]
      rw [← h2]
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [linearMap_apply_eq_sum ι_H y i, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    let α : k := ∑ i : Fin (D' + 1), v i * T_H (Pi.single 0 1) i
    have hv_eq : v = α • ℓ_lin := by
      have hpair : ∀ w : Fin (D' + 1) → k,
          ∑ i : Fin (D' + 1), v i * T_H w i = α * ∑ i : Fin (D' + 1), ℓ_lin i * T_H w i := fun w => by
        have hw : w = w 0 • Pi.single (0 : Fin (D' + 1)) 1 + Fin.cons 0 (Fin.tail w) := by
          ext i
          refine Fin.cases ?_ (fun r => ?_) i <;> simp [Fin.tail]
        have hTw : T_H w = w 0 • T_H (Pi.single 0 1) + ι_H (Fin.tail w) := by
          conv_lhs => rw [hw]
          rw [map_add, map_smul]
          rfl
        rw [dot_coordChangeToZero ℓ_lin hℓ_ne w, hTw]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
          hv_orth (Fin.tail w), add_zero]
        have hsum : ∑ i : Fin (D' + 1), v i * (w 0 * T_H (Pi.single 0 1) i) = α * w 0 := by
          simp only [α, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by ring
        exact hsum
      ext i
      have hi := hpair (T_H.symm (Pi.single i 1))
      simp only [LinearEquiv.apply_symm_apply] at hi
      rw [Finset.sum_eq_single i, Finset.sum_eq_single i] at hi
      · simpa using hi
      · intro r _ hri; simp [Pi.single_eq_of_ne hri]
      · intro hi'; exact absurd (Finset.mem_univ i) hi'
      · intro r _ hri; simp [Pi.single_eq_of_ne hri]
      · intro hi'; exact absurd (Finset.mem_univ i) hi'
    have hα0 : α = 0 := by
      by_contra hα
      have hv_mem : v ∈ Submodule.span k (C.normal '' (S : Set (Fin M))) := by
        refine Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ (c m) ?_
        exact Submodule.subset_span ⟨m.1, m.2, rfl⟩
      have hℓ_mem : ℓ_lin ∈ Submodule.span k (C.normal '' (S : Set (Fin M))) := by
        have h1 := Submodule.smul_mem _ α⁻¹ hv_mem
        rwa [hv_eq, smul_smul, inv_mul_cancel₀ hα, one_smul] at h1
      exact hℓ_avoid S hS hℓ_mem
    have hv0 : v = 0 := by rw [hv_eq, hα0, zero_smul]
    exact Fintype.linearIndependent_iff.mp (hMDS S (hS.trans (Nat.le_succ D'))) c hv0
  let C_H : ClusterArrangement k D' K M :=
    { toAffineHyperplaneArrangement := C.toAffineHyperplaneArrangement.affinePullback ι_H x₀
      cluster := C.cluster
      normal := normal_H
      normal_ne_zero := fun m => by
        have h1 : LinearIndependent k (fun x : ({m} : Finset (Fin M)) => normal_H x.1) :=
          hMDS_H {m} (by simpa using hD')
        exact h1.ne_zero ⟨m, Finset.mem_singleton_self m⟩
      lin_eq_normal := fun j => by
        ext r
        dsimp only [AffineHyperplaneArrangement.affinePullback, normal_H]
        simp [C.lin_eq_normal j] }
  have hconst_iff : ∀ j₁ j₂ : Fin K, C.cluster j₁ = C.cluster j₂ →
      (C_H.const j₁ = C_H.const j₂ ↔ C.const j₁ = C.const j₂) := by
    intro j₁ j₂ hcl
    dsimp only [C_H, AffineHyperplaneArrangement.affinePullback]
    rw [C.lin_eq_normal j₁, C.lin_eq_normal j₂, hcl]
    exact add_right_inj _
  have hres_eq : ∀ (m : Fin M) (b : k),
      C_H.clusterResidueAt m ((∑ i : Fin (D' + 1), C.normal m i * x₀ i) + b) =
        C.clusterResidueAt m b := by
    intro m b
    unfold clusterResidueAt
    refine Finset.sum_congr ?_ fun j _ => rfl
    ext j
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    change (C.cluster j = m ∧ (∑ i : Fin (D' + 1), C.lin j i * x₀ i) + C.const j =
        (∑ i : Fin (D' + 1), C.normal m i * x₀ i) + b) ↔ (C.cluster j = m ∧ C.const j = b)
    refine and_congr_right fun hm => ?_
    rw [C.lin_eq_normal j, hm]
    exact add_right_inj _
  have hact_iff : ∀ m : Fin M, C_H.IsActiveCluster m ↔ C.IsActiveCluster m := fun m => by
    let δ := ∑ i : Fin (D' + 1), C.normal m i * x₀ i
    constructor
    · rintro ⟨b', hb'⟩
      refine ⟨b' - δ, ?_⟩
      rwa [← hres_eq m (b' - δ), add_sub_cancel]
    · rintro ⟨b, hb⟩
      refine ⟨δ + b, ?_⟩
      rwa [hres_eq m b]
  have hact_eq : C_H.activeClusters = C.activeClusters := by
    ext m
    simp [hact_iff m]
  -- Step D: Transversality at every `x ∈ H`.
  have htrans : ∀ x : Fin (D' + 1) → k, (∑ i : Fin (D' + 1), ℓ_lin i * x i) + ℓ_const = 0 →
      ∃ w_x : Fin (D' + 1) → k,
        (∑ i : Fin (D' + 1), ℓ_lin i * w_x i = 1) ∧
        ∀ j : Fin K, (∑ i : Fin (D' + 1), C.lin j i * x i) + C.const j = 0 →
          ∑ i : Fin (D' + 1), C.lin j i * w_x i = 0 := by
    intro x hx
    let S_x : Finset (Fin K) :=
      Finset.univ.filter (fun j : Fin K => (∑ i : Fin (D' + 1), C.lin j i * x i) + C.const j = 0)
    let M_x : Finset (Fin M) := S_x.image C.cluster
    have hMx_card : M_x.card ≤ D' := by
      by_contra hgt
      push Not at hgt
      obtain ⟨M', hM'_sub, hM'_card⟩ := Finset.exists_subset_card_eq hgt
      have hpick : ∀ m : M', ∃ j ∈ S_x, C.cluster j = m.1 := fun m =>
        Finset.mem_image.mp (hM'_sub m.2)
      let f_pick : M' → Fin K := fun m => (hpick m).choose
      have hf_mem : ∀ m : M', f_pick m ∈ S_x := fun m => (hpick m).choose_spec.1
      have hf_cl : ∀ m : M', C.cluster (f_pick m) = m.1 := fun m => (hpick m).choose_spec.2
      have hf_inj : Function.Injective f_pick := fun m₁ m₂ h =>
        Subtype.ext ((hf_cl m₁).symm.trans (congrArg C.cluster h |>.trans (hf_cl m₂)))
      let T : Finset (Fin K) := Finset.univ.image f_pick
      have hT_card : T.card = D' + 1 := by
        rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_coe, hM'_card]
      have hT_lin : LinearIndependent k (fun j : T => C.lin j.1) := by
        let e : M' ≃ T :=
          { toFun := fun m => ⟨f_pick m, Finset.mem_image.mpr ⟨m, Finset.mem_univ m, rfl⟩⟩
            invFun := fun j =>
              ⟨C.cluster j.1, by
                rcases Finset.mem_image.mp j.2 with ⟨m, _, hm⟩
                rw [← hm, hf_cl m]
                exact m.2⟩
            left_inv := fun m => Subtype.ext (hf_cl m)
            right_inv := fun j => by
              rcases Finset.mem_image.mp j.2 with ⟨m, _, hm⟩
              apply Subtype.ext
              have hcl : (⟨C.cluster j.1, by rw [← hm, hf_cl m]; exact m.2⟩ : M') = m := by
                apply Subtype.ext
                change C.cluster j.1 = m.1
                rw [← hm, hf_cl m]
              simpa [hcl] using hm }
        rw [← linearIndependent_equiv e]
        have hfn : (fun m : M' => C.lin (e m).1) = (fun m : M' => C.normal m.1) := by
          ext m i
          change C.lin (f_pick m) i = C.normal m.1 i
          rw [C.lin_eq_normal, hf_cl m]
        change LinearIndependent k (fun m : M' => C.lin (e m).1)
        rw [hfn]
        exact hMDS M' hM'_card.le
      have hT_full : T ∈ fullSubsets :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ T), hT_card, hT_lin⟩
      have hT_bad : ℓ_const ∈ badVal T := by
        refine ⟨x, hx, fun j hj => ?_⟩
        rcases Finset.mem_image.mp hj with ⟨m, _, rfl⟩
        exact (Finset.mem_filter.mp (hf_mem m)).2
      exact hℓ_const_notMem (Set.mem_biUnion hT_full hT_bad)
    have hnotMem : ℓ_lin ∉ Submodule.span k (C.normal '' (M_x : Set (Fin M))) :=
      hℓ_avoid M_x hMx_card
    obtain ⟨w_x, hw1, hw_orth⟩ := exists_dot_eq_one_and_orth _ ℓ_lin hnotMem
    refine ⟨w_x, hw1, fun j hj => ?_⟩
    have hj_mem : j ∈ S_x := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    have hcl_mem : C.cluster j ∈ M_x := Finset.mem_image.mpr ⟨j, hj_mem, rfl⟩
    rw [C.lin_eq_normal j]
    exact hw_orth (C.normal (C.cluster j)) (Submodule.subset_span ⟨C.cluster j, hcl_mem, rfl⟩)
  exact ⟨ℓ_lin, ℓ_const, ι_H, x₀, C_H, hℓ_ne, hι_inj, hι_orth, hx₀_on, hrange, rfl,
    hMDS_H, hconst_iff, hact_iff, hact_eq, htrans⟩

/-- **Local product coordinate change and phase splitting at a transverse point `x ∈ H`**:
Given a point `x ∈ H` and a transverse direction `w_x` with `ℓ_lin · w_x = 1` and
`A.lin j · w_x = 0` for all `j ∈ S_x`, constructs an explicit invertible affine coordinate change
`(T_x, x)` such that:
1. `ℓ(v) = ∑ i, ℓ_lin i * v i + ℓ_const` becomes `X 0`;
2. every hyperplane `j ∈ S_x` becomes a polynomial in `X 1, ..., X D'` ONLY (in the image of
   `MvPolynomial.rename Fin.succ`);
3. every hyperplane `j ∉ S_x` is nonvanishing at `0` (`MvPolynomial.eval 0 ≠ 0`);
4. the transformed phase splits as `A_x.phaseElem = fromBad phaseBad_D' + fromGood phaseGood_V`,
   where `phaseBad_D'` lives in `Localization.Away badPoly_D'` (independent of `X 0`) and
   `phaseGood_V` lives in `Localization.Away goodPoly` (regular at `0`). -/
theorem localProductSplit_of_transverse {D' K : ℕ}
    (A : AffineHyperplaneArrangement k (D' + 1) K)
    (ℓ_lin : Fin (D' + 1) → k) (ℓ_const : k)
    (ι_H : (Fin D' → k) →ₗ[k] (Fin (D' + 1) → k))
    (hι_inj : Function.Injective ι_H)
    (hι_orth : ∀ y : Fin D' → k, ∑ i : Fin (D' + 1), ℓ_lin i * ι_H y i = 0)
    (x : Fin (D' + 1) → k) (hx : (∑ i : Fin (D' + 1), ℓ_lin i * x i) + ℓ_const = 0)
    (S_x : Finset (Fin K))
    (hS_in : ∀ j ∈ S_x, (∑ i : Fin (D' + 1), A.lin j i * x i) + A.const j = 0)
    (hS_out : ∀ j ∉ S_x, (∑ i : Fin (D' + 1), A.lin j i * x i) + A.const j ≠ 0)
    (w_x : Fin (D' + 1) → k) (hw1 : ∑ i : Fin (D' + 1), ℓ_lin i * w_x i = 1)
    (hw_orth : ∀ j ∈ S_x, ∑ i : Fin (D' + 1), A.lin j i * w_x i = 0) :
    ∃ (T_x : (Fin (D' + 1) → k) ≃ₗ[k] (Fin (D' + 1) → k)),
      let A_x := A.affinePullback T_x.toLinearMap x
      let badLin : Fin K → MvPolynomial (Fin D') k := fun j =>
        ∑ r : Fin D', MvPolynomial.C (∑ i : Fin (D' + 1), A.lin j i * ι_H (Pi.single r 1) i) *
          MvPolynomial.X r
      let badPoly : MvPolynomial (Fin D') k := ∏ j ∈ S_x, badLin j
      let goodPoly : MvPolynomial (Fin (D' + 1)) k := ∏ j ∈ S_xᶜ, A_x.linearPoly j
      mvPolyAffineEquiv T_x x
          ((∑ i : Fin (D' + 1), MvPolynomial.C (ℓ_lin i) * MvPolynomial.X i) +
            MvPolynomial.C ℓ_const) = MvPolynomial.X 0 ∧
      (∀ j ∈ S_x, A_x.linearPoly j = MvPolynomial.rename Fin.succ (badLin j)) ∧
      MvPolynomial.eval 0 goodPoly ≠ 0 ∧
      (∃ (fromBad : Localization.Away badPoly →ₐ[k] A_x.complementRing)
         (phaseBad : Localization.Away badPoly)
         (fromGood : Localization.Away goodPoly →ₐ[k] A_x.complementRing)
         (phaseGood : Localization.Away goodPoly),
        (∀ P : MvPolynomial (Fin D') k,
          fromBad (algebraMap (MvPolynomial (Fin D') k) _ P) =
            algebraMap (MvPolynomial (Fin (D' + 1)) k) A_x.complementRing
              (MvPolynomial.rename Fin.succ P)) ∧
        (∀ P : MvPolynomial (Fin (D' + 1)) k,
          fromGood (algebraMap (MvPolynomial (Fin (D' + 1)) k) _ P) =
            algebraMap (MvPolynomial (Fin (D' + 1)) k) A_x.complementRing P) ∧
        A_x.phaseElem = fromBad phaseBad + fromGood phaseGood ∧
        A.affineTransformEquiv T_x x A.phaseElem = A_x.phaseElem) := by
  let L_x : (Fin (D' + 1) → k) →ₗ[k] (Fin (D' + 1) → k) :=
    { toFun := fun u => u 0 • w_x + ι_H (Fin.tail u)
      map_add' := fun u₁ u₂ => by
        simp only [Pi.add_apply, add_smul]
        have ht : Fin.tail (u₁ + u₂) = Fin.tail u₁ + Fin.tail u₂ := rfl
        rw [ht, map_add]
        abel
      map_smul' := fun c u => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]
        have ht : Fin.tail (c • u) = c • Fin.tail u := rfl
        rw [ht, map_smul] }
  have hLx_inj : Function.Injective L_x := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have hdot : ∑ i : Fin (D' + 1), ℓ_lin i * L_x u i = 0 := by rw [hu]; simp
    have hu0 : u 0 = 0 := by
      simp only [L_x, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        mul_add, Finset.sum_add_distrib, hι_orth (Fin.tail u), add_zero] at hdot
      have hpull : ∑ i : Fin (D' + 1), ℓ_lin i * (u 0 * w_x i) =
          u 0 * ∑ i : Fin (D' + 1), ℓ_lin i * w_x i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hpull, hw1, mul_one] at hdot
      exact hdot
    have htail : Fin.tail u = 0 := by
      apply hι_inj
      have h0 : L_x u = 0 := hu
      simp only [L_x, LinearMap.coe_mk, AddHom.coe_mk, hu0, zero_smul, zero_add] at h0
      rw [h0, map_zero]
    ext i
    refine Fin.cases hu0 (fun r => congrFun htail r) i
  let T_x : (Fin (D' + 1) → k) ≃ₗ[k] (Fin (D' + 1) → k) :=
    LinearEquiv.ofInjectiveEndo L_x hLx_inj
  have hTx_single0 : T_x (Pi.single 0 1) = w_x := by
    let e0 : Fin (D' + 1) → k := Pi.single (M := fun _ : Fin (D' + 1) => k) 0 1
    change e0 0 • w_x + ι_H (Fin.tail e0) = w_x
    have ht : Fin.tail e0 = 0 := by
      ext r; simp [e0, Fin.tail]
    have h0 : e0 0 = 1 := by simp [e0]
    rw [h0, one_smul, ht, map_zero, add_zero]
  have hTx_single_succ : ∀ r : Fin D', T_x (Pi.single r.succ 1) = ι_H (Pi.single r 1) := fun r => by
    let er : Fin (D' + 1) → k := Pi.single (M := fun _ : Fin (D' + 1) => k) r.succ 1
    change er 0 • w_x + ι_H (Fin.tail er) = ι_H (Pi.single r 1)
    have h0 : er 0 = 0 := by simp [er]
    have ht : Fin.tail er = Pi.single r 1 := by
      ext t; simp [er, Fin.tail, Pi.single_apply]
    rw [h0, zero_smul, zero_add, ht]
  refine ⟨T_x, ?_, ?_, ?_, ?_⟩
  · -- (1) `ℓ(v)` transforms to `X 0`.
    let A_ℓ : AffineHyperplaneArrangement k (D' + 1) 1 :=
      ⟨fun _ => ℓ_lin, fun _ => ℓ_const, fun _ => 0⟩
    have h1 := A_ℓ.mvPolyAffineHom_linearPoly T_x.toLinearMap x 0
    change mvPolyAffineHom T_x.toLinearMap x (A_ℓ.linearPoly 0) = MvPolynomial.X 0
    rw [h1]
    dsimp only [AffineHyperplaneArrangement.linearPoly, AffineHyperplaneArrangement.affinePullback,
      A_ℓ]
    rw [hx, map_zero, add_zero, Fin.sum_univ_succ]
    change MvPolynomial.C (∑ i, ℓ_lin i * T_x (Pi.single 0 1) i) * MvPolynomial.X 0 +
        (∑ r : Fin D', MvPolynomial.C (∑ i, ℓ_lin i * T_x (Pi.single r.succ 1) i) *
          MvPolynomial.X r.succ) = MvPolynomial.X 0
    rw [hTx_single0, hw1, map_one, one_mul]
    have hsum0 : ∑ r : Fin D',
        MvPolynomial.C (∑ i : Fin (D' + 1), ℓ_lin i * T_x (Pi.single r.succ 1) i) *
          MvPolynomial.X r.succ = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [hTx_single_succ r, hι_orth, map_zero, zero_mul]
    rw [hsum0, add_zero]
  · -- (2) Every `j ∈ S_x` becomes `rename Fin.succ (badLin j)`.
    intro j hj
    dsimp only [AffineHyperplaneArrangement.linearPoly, AffineHyperplaneArrangement.affinePullback]
    rw [hS_in j hj, map_zero, add_zero, Fin.sum_univ_succ]
    change MvPolynomial.C (∑ i, A.lin j i * T_x (Pi.single 0 1) i) * MvPolynomial.X 0 +
        (∑ r : Fin D', MvPolynomial.C (∑ i, A.lin j i * T_x (Pi.single r.succ 1) i) *
          MvPolynomial.X r.succ) = _
    rw [hTx_single0, hw_orth j hj, map_zero, zero_mul, zero_add, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hTx_single_succ r, map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X]
  · -- (3) `goodPoly` is nonvanishing at `0`.
    rw [map_prod, Finset.prod_ne_zero_iff]
    intro j hj
    have hj_not : j ∉ S_x := Finset.mem_compl.mp hj
    rw [AffineHyperplaneArrangement.eval_linearPoly]
    dsimp only [AffineHyperplaneArrangement.affinePullback]
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
    exact hS_out j hj_not
  · -- (4) Local product splitting of `A_x.phaseElem`.
    let A_x := A.affinePullback T_x.toLinearMap x
    let badLin : Fin K → MvPolynomial (Fin D') k := fun j =>
      ∑ r : Fin D', MvPolynomial.C (∑ i : Fin (D' + 1), A.lin j i * ι_H (Pi.single r 1) i) *
        MvPolynomial.X r
    let badPoly : MvPolynomial (Fin D') k := ∏ j ∈ S_x, badLin j
    let goodPoly : MvPolynomial (Fin (D' + 1)) k := ∏ j ∈ S_xᶜ, A_x.linearPoly j
    have hbad_eq : ∀ j ∈ S_x, A_x.linearPoly j = MvPolynomial.rename Fin.succ (badLin j) := by
      intro j hj
      dsimp only [A_x, AffineHyperplaneArrangement.linearPoly,
        AffineHyperplaneArrangement.affinePullback, badLin]
      rw [hS_in j hj, map_zero, add_zero, Fin.sum_univ_succ]
      change MvPolynomial.C (∑ i, A.lin j i * T_x (Pi.single 0 1) i) * MvPolynomial.X 0 +
          (∑ r : Fin D', MvPolynomial.C (∑ i, A.lin j i * T_x (Pi.single r.succ 1) i) *
            MvPolynomial.X r.succ) = _
      rw [hTx_single0, hw_orth j hj, map_zero, zero_mul, zero_add, map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hTx_single_succ r, map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X]
    have hbad_dvd : MvPolynomial.rename Fin.succ badPoly ∣ A_x.prodPoly := by
      have hprod_eq : MvPolynomial.rename Fin.succ badPoly = ∏ j ∈ S_x, A_x.linearPoly j := by
        simp only [badPoly, map_prod]
        exact Finset.prod_congr rfl fun j hj => (hbad_eq j hj).symm
      rw [hprod_eq]
      exact Finset.prod_dvd_prod_of_subset S_x Finset.univ _ (Finset.subset_univ S_x)
    have hgood_dvd : goodPoly ∣ A_x.prodPoly :=
      Finset.prod_dvd_prod_of_subset S_xᶜ Finset.univ _ (Finset.subset_univ S_xᶜ)
    let fromBad : Localization.Away badPoly →ₐ[k] A_x.complementRing :=
      IsLocalization.Away.liftAlgHom (S := Localization.Away badPoly) badPoly
        (f := (IsScalarTower.toAlgHom k (MvPolynomial (Fin (D' + 1)) k) A_x.complementRing).comp
          (MvPolynomial.rename Fin.succ))
        (by
          change IsUnit (algebraMap (MvPolynomial (Fin (D' + 1)) k) A_x.complementRing
            (MvPolynomial.rename Fin.succ badPoly))
          exact isUnit_of_dvd_unit (map_dvd _ hbad_dvd)
            (IsLocalization.Away.algebraMap_isUnit A_x.prodPoly))
    let fromGood : Localization.Away goodPoly →ₐ[k] A_x.complementRing :=
      IsLocalization.Away.liftAlgHom (S := Localization.Away goodPoly) goodPoly
        (f := IsScalarTower.toAlgHom k (MvPolynomial (Fin (D' + 1)) k) A_x.complementRing)
        (by
          change IsUnit (algebraMap (MvPolynomial (Fin (D' + 1)) k) A_x.complementRing goodPoly)
          exact isUnit_of_dvd_unit (map_dvd _ hgood_dvd)
            (IsLocalization.Away.algebraMap_isUnit A_x.prodPoly))
    have hbad_unit : ∀ j ∈ S_x,
        IsUnit (algebraMap (MvPolynomial (Fin D') k) (Localization.Away badPoly) (badLin j)) :=
      fun j hj => isUnit_of_dvd_unit (map_dvd _ (Finset.dvd_prod_of_mem badLin hj))
        (IsLocalization.Away.algebraMap_isUnit badPoly)
    have hgood_unit : ∀ j ∈ S_xᶜ,
        IsUnit (algebraMap (MvPolynomial (Fin (D' + 1)) k) (Localization.Away goodPoly)
          (A_x.linearPoly j)) :=
      fun j hj => isUnit_of_dvd_unit (map_dvd _ (Finset.dvd_prod_of_mem A_x.linearPoly hj))
        (IsLocalization.Away.algebraMap_isUnit goodPoly)
    let phaseBad : Localization.Away badPoly :=
      ∑ j ∈ S_x.attach,
        algebraMap (MvPolynomial (Fin D') k) (Localization.Away badPoly)
          (MvPolynomial.C (A_x.coeff j.1)) * ↑(hbad_unit j.1 j.2).unit⁻¹
    let phaseGood : Localization.Away goodPoly :=
      ∑ j ∈ S_xᶜ.attach,
        algebraMap (MvPolynomial (Fin (D' + 1)) k) (Localization.Away goodPoly)
          (MvPolynomial.C (A_x.coeff j.1)) * ↑(hgood_unit j.1 j.2).unit⁻¹
    refine ⟨fromBad, phaseBad, fromGood, phaseGood, ?_, ?_, ?_, A.affineTransformEquiv_phaseElem T_x x⟩
    · intro P; simp [fromBad]; rfl
    · intro P; simp [fromGood]; rfl
    · rw [A_x.phaseElem_eq_phaseSubset_add_compl S_x]
      congr 1
      · unfold AffineHyperplaneArrangement.phaseSubset
        rw [← Finset.sum_attach S_x, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul]
        have hC : fromBad (algebraMap (MvPolynomial (Fin D') k) (Localization.Away badPoly)
            (MvPolynomial.C (A_x.coeff j.1))) =
            algebraMap (MvPolynomial (Fin (D' + 1)) k) A_x.complementRing
              (MvPolynomial.C (A_x.coeff j.1)) := by
          simp [fromBad, IsScalarTower.algebraMap_apply k (MvPolynomial (Fin (D' + 1)) k)
            A_x.complementRing, MvPolynomial.algebraMap_eq]
        rw [hC]
        congr 1
        exact (map_unit_inv_eq fromBad.toRingHom
          (by
            change fromBad (algebraMap (MvPolynomial (Fin D') k) (Localization.Away badPoly)
              (badLin j.1)) = _
            simp only [fromBad, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
            rw [hbad_eq j.1 j.2]
            rfl)
          (hbad_unit j.1 j.2) (A_x.linearPoly_isUnit j.1)).symm
      · unfold AffineHyperplaneArrangement.phaseSubset
        rw [← Finset.sum_attach S_xᶜ, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul]
        have hC : fromGood (algebraMap (MvPolynomial (Fin (D' + 1)) k) (Localization.Away goodPoly)
            (MvPolynomial.C (A_x.coeff j.1))) =
            algebraMap (MvPolynomial (Fin (D' + 1)) k) A_x.complementRing
              (MvPolynomial.C (A_x.coeff j.1)) := by
          simp [fromGood]
        rw [hC]
        congr 1
        exact (map_unit_inv_eq fromGood.toRingHom
          (by
            change fromGood (algebraMap (MvPolynomial (Fin (D' + 1)) k)
              (Localization.Away goodPoly) (A_x.linearPoly j.1)) = _
            simp [fromGood])
          (hgood_unit j.1 j.2) (A_x.linearPoly_isUnit j.1)).symm

end TransverseSlice

/-! ### Active-Cluster Projection Setup (for B1(`m`)) -/

section ActiveClusterProjection

variable {k : Type u} [Field k]

/-- Order-preserving embedding `Fin (M - 1) ↪ Fin M` whose image is `{m : Fin M | m ≠ m₀}`. -/
def otherClusterEmb {M : ℕ} (m₀ : Fin M) : Fin (M - 1) ↪ Fin M :=
  have hM : (M - 1) + 1 = M := Nat.succ_pred_eq_of_pos (Fin.pos m₀)
  (Fin.succAboveEmb (m₀.cast hM.symm)).trans (finCongr hM).toEmbedding

lemma otherClusterEmb_ne {M : ℕ} (m₀ : Fin M) (m' : Fin (M - 1)) :
    otherClusterEmb m₀ m' ≠ m₀ := by
  have hM : (M - 1) + 1 = M := Nat.succ_pred_eq_of_pos (Fin.pos m₀)
  intro h
  have hcast : (m₀.cast hM.symm).succAbove m' = m₀.cast hM.symm := by
    apply (finCongr hM).injective
    simpa [otherClusterEmb] using h
  exact Fin.succAbove_ne (m₀.cast hM.symm) m' hcast

lemma exists_otherClusterEmb_eq {M : ℕ} (m₀ m : Fin M) (hm : m ≠ m₀) :
    ∃ m' : Fin (M - 1), otherClusterEmb m₀ m' = m := by
  have hM : (M - 1) + 1 = M := Nat.succ_pred_eq_of_pos (Fin.pos m₀)
  have hne : m.cast hM.symm ≠ m₀.cast hM.symm := fun h =>
    hm (by simpa using congrArg (Fin.cast hM) h)
  obtain ⟨m', hm'⟩ := Fin.exists_succAbove_eq hne
  refine ⟨m', ?_⟩
  change (finCongr hM) ((m₀.cast hM.symm).succAbove m') = m
  rw [hm']
  ext
  rfl

/-- Align cluster `m₀` to the 0-th coordinate `X 0` via `coordChangeToZero (C.normal m₀)` with
zero shift. -/
def alignClusterToZero {D' K M : ℕ} (C : ClusterArrangement k (D' + 1) K M) (m₀ : Fin M) :
    ClusterArrangement k (D' + 1) K M :=
  C.affineTransform (coordChangeToZero (C.normal m₀) (C.normal_ne_zero m₀)) 0

lemma alignClusterToZero_normal_self {D' K M : ℕ}
    (C : ClusterArrangement k (D' + 1) K M) (m₀ : Fin M) :
    (C.alignClusterToZero m₀).normal m₀ = Pi.single 0 1 := by
  ext r
  change ∑ i : Fin (D' + 1),
      C.normal m₀ i * coordChangeToZero (C.normal m₀) (C.normal_ne_zero m₀) (Pi.single r 1) i =
    Pi.single (M := fun _ : Fin (D' + 1) => k) 0 1 r
  rw [dot_coordChangeToZero]
  simp [Pi.single_apply, eq_comm]

lemma alignClusterToZero_const {D' K M : ℕ}
    (C : ClusterArrangement k (D' + 1) K M) (m₀ : Fin M) (j : Fin K) :
    (C.alignClusterToZero m₀).const j = C.const j := by
  simp [alignClusterToZero, affineTransform, AffineHyperplaneArrangement.affinePullback]

lemma alignClusterToZero_linearPoly_eq {D' K M : ℕ}
    (C : ClusterArrangement k (D' + 1) K M) (m₀ : Fin M) {j : Fin K} (hj : C.cluster j = m₀) :
    (C.alignClusterToZero m₀).linearPoly j = MvPolynomial.X 0 + MvPolynomial.C (C.const j) := by
  unfold AffineHyperplaneArrangement.linearPoly
  rw [(C.alignClusterToZero m₀).lin_eq_normal j,
    show (C.alignClusterToZero m₀).cluster j = m₀ from hj,
    C.alignClusterToZero_normal_self m₀, C.alignClusterToZero_const m₀ j]
  congr 1
  rw [Finset.sum_eq_single (0 : Fin (D' + 1))]
  · simp
  · intro r _ hr0; simp [Pi.single_eq_of_ne hr0]
  · intro h0; exact absurd (Finset.mem_univ 0) h0

theorem alignClusterToZero_isMDS {D' K M : ℕ}
    (C : ClusterArrangement k (D' + 1) K M) (m₀ : Fin M) (hMDS : C.IsMDS) :
    (C.alignClusterToZero m₀).IsMDS :=
  C.affineTransform_isMDS _ _ hMDS

lemma alignClusterToZero_activeClusters {D' K M : ℕ}
    (C : ClusterArrangement k (D' + 1) K M) (m₀ : Fin M) :
    (C.alignClusterToZero m₀).activeClusters = C.activeClusters :=
  C.affineTransform_activeClusters _ _

/-- Explicit `k`-algebra isomorphism `C.complementRing ≃ₐ[k] (C.alignClusterToZero m₀).complementRing`
preserving `phaseElem`. -/
def alignClusterToZeroEquiv {D' K M : ℕ} (C : ClusterArrangement k (D' + 1) K M) (m₀ : Fin M) :
    C.complementRing ≃ₐ[k] (C.alignClusterToZero m₀).complementRing :=
  C.toAffineHyperplaneArrangement.affineTransformEquiv
    (coordChangeToZero (C.normal m₀) (C.normal_ne_zero m₀)) 0

@[simp]
lemma alignClusterToZeroEquiv_algebraMap {D' K M : ℕ}
    (C : ClusterArrangement k (D' + 1) K M) (m₀ : Fin M)
    (P : MvPolynomial (Fin (D' + 1)) k) :
    C.alignClusterToZeroEquiv m₀ (algebraMap (MvPolynomial (Fin (D' + 1)) k) C.complementRing P) =
      algebraMap (MvPolynomial (Fin (D' + 1)) k) (C.alignClusterToZero m₀).complementRing
        (mvPolyAffineEquiv (coordChangeToZero (C.normal m₀) (C.normal_ne_zero m₀)) 0 P) :=
  C.toAffineHyperplaneArrangement.affineTransformEquiv_algebraMap _ _ P

@[simp]
lemma alignClusterToZeroEquiv_phaseElem {D' K M : ℕ}
    (C : ClusterArrangement k (D' + 1) K M) (m₀ : Fin M) :
    C.alignClusterToZeroEquiv m₀ C.phaseElem = (C.alignClusterToZero m₀).phaseElem :=
  C.toAffineHyperplaneArrangement.affineTransformEquiv_phaseElem _ _

/-- The base polynomial `∏_{j : cluster j = m₀} (X + const j) ∈ k[X]` of cluster `m₀`. -/
def clusterBasePoly {D K M : ℕ} (C : ClusterArrangement k D K M) (m₀ : Fin M) : Polynomial k :=
  ∏ j ∈ Finset.univ.filter (fun j : Fin K => C.cluster j = m₀),
    (Polynomial.X + Polynomial.C (C.const j))

/-- The coordinate ring `k[X][1 / ∏_{j : cluster j = m₀} (X + const j)]` of the base curve for
cluster `m₀`. -/
abbrev clusterBaseRing {D K M : ℕ} (C : ClusterArrangement k D K M) (m₀ : Fin M) : Type u :=
  Localization.Away (C.clusterBasePoly m₀)

/-- The base rational phase `∑_{j : cluster j = m₀} coeff j / (X + const j)` on
`C.clusterBaseRing m₀`. -/
def clusterBasePhase {D K M : ℕ} (C : ClusterArrangement k D K M) (m₀ : Fin M) :
    C.clusterBaseRing m₀ :=
  let S := Finset.univ.filter (fun j : Fin K => C.cluster j = m₀)
  ∑ j ∈ S.attach,
    algebraMap (Polynomial k) (C.clusterBaseRing m₀) (Polynomial.C (C.coeff j.1)) *
      ↑(isUnit_of_dvd_unit
          (map_dvd (algebraMap (Polynomial k) (C.clusterBaseRing m₀))
            (Finset.dvd_prod_of_mem
              (fun r : Fin K => Polynomial.X + Polynomial.C (C.const r)) j.2))
          (IsLocalization.Away.algebraMap_isUnit (C.clusterBasePoly m₀))).unit⁻¹

/-- The linear form `∑ i, normal m₀ i * X_i` corresponding to cluster `m₀`. -/
def clusterNormalPoly {D K M : ℕ} (C : ClusterArrangement k D K M) (m₀ : Fin M) :
    MvPolynomial (Fin D) k :=
  ∑ i : Fin D, MvPolynomial.C (C.normal m₀ i) * MvPolynomial.X i

lemma aeval_clusterNormalPoly_linear {D K M : ℕ} (C : ClusterArrangement k D K M) (m₀ : Fin M)
    {j : Fin K} (hj : C.cluster j = m₀) :
    Polynomial.aeval (C.clusterNormalPoly m₀) (Polynomial.X + Polynomial.C (C.const j)) =
      C.linearPoly j := by
  simp only [map_add, Polynomial.aeval_X, Polynomial.aeval_C, MvPolynomial.algebraMap_eq,
    clusterNormalPoly, AffineHyperplaneArrangement.linearPoly, C.lin_eq_normal j, hj]

lemma aeval_clusterNormalPoly_basePoly {D K M : ℕ} (C : ClusterArrangement k D K M) (m₀ : Fin M) :
    Polynomial.aeval (C.clusterNormalPoly m₀) (C.clusterBasePoly m₀) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin K => C.cluster j = m₀), C.linearPoly j := by
  unfold clusterBasePoly
  rw [map_prod]
  refine Finset.prod_congr rfl fun j hj => ?_
  exact C.aeval_clusterNormalPoly_linear m₀ (Finset.mem_filter.mp hj).2

/-- The `k`-algebra map `C.clusterBaseRing m₀ →ₐ[k] C.complementRing` sending
`X ↦ ∑ i, normal m₀ i * X_i`. -/
def clusterProjAlgHom {D K M : ℕ} (C : ClusterArrangement k D K M) (m₀ : Fin M) :
    C.clusterBaseRing m₀ →ₐ[k] C.complementRing :=
  IsLocalization.Away.liftAlgHom (S := C.clusterBaseRing m₀) (C.clusterBasePoly m₀)
    (f := (IsScalarTower.toAlgHom k (MvPolynomial (Fin D) k) C.complementRing).comp
      (Polynomial.aeval (C.clusterNormalPoly m₀)))
    (by
      change IsUnit (algebraMap (MvPolynomial (Fin D) k) C.complementRing
        (Polynomial.aeval (C.clusterNormalPoly m₀) (C.clusterBasePoly m₀)))
      rw [C.aeval_clusterNormalPoly_basePoly m₀]
      exact isUnit_of_dvd_unit
        (map_dvd _ (Finset.prod_dvd_prod_of_subset _ Finset.univ _ (Finset.subset_univ _)))
        (IsLocalization.Away.algebraMap_isUnit C.prodPoly))

@[simp]
lemma clusterProjAlgHom_algebraMap {D K M : ℕ} (C : ClusterArrangement k D K M) (m₀ : Fin M)
    (p : Polynomial k) :
    C.clusterProjAlgHom m₀ (algebraMap (Polynomial k) (C.clusterBaseRing m₀) p) =
      algebraMap (MvPolynomial (Fin D) k) C.complementRing
        (Polynomial.aeval (C.clusterNormalPoly m₀) p) := by
  simp [clusterProjAlgHom]

/-- Phase splitting along the cluster `m₀` projection: `C.phaseElem` equals the pullback of the
base rational function `C.clusterBasePhase m₀` plus the remaining hyperplanes. -/
theorem phaseElem_eq_clusterBase_add_rem {D K M : ℕ} (C : ClusterArrangement k D K M) (m₀ : Fin M) :
    C.phaseElem =
      C.clusterProjAlgHom m₀ (C.clusterBasePhase m₀) +
        C.toAffineHyperplaneArrangement.phaseSubset
          (Finset.univ.filter (fun j : Fin K => C.cluster j ≠ m₀)) := by
  let S := Finset.univ.filter (fun j : Fin K => C.cluster j = m₀)
  have hSc : Sᶜ = Finset.univ.filter (fun j : Fin K => C.cluster j ≠ m₀) := by
    ext j; simp [S]
  rw [C.toAffineHyperplaneArrangement.phaseElem_eq_phaseSubset_add_compl S, hSc]
  congr 1
  unfold AffineHyperplaneArrangement.phaseSubset clusterBasePhase
  rw [← Finset.sum_attach S, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, C.clusterProjAlgHom_algebraMap, Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
  congr 1
  exact (map_unit_inv_eq (C.clusterProjAlgHom m₀).toRingHom
    (by
      change C.clusterProjAlgHom m₀ (algebraMap (Polynomial k) (C.clusterBaseRing m₀)
        (Polynomial.X + Polynomial.C (C.const j.1))) = _
      rw [C.clusterProjAlgHom_algebraMap,
        C.aeval_clusterNormalPoly_linear m₀ (Finset.mem_filter.mp j.2).2])
    _ (C.linearPoly_isUnit j.1)).symm

/-- The cluster-`m₀` projection morphism `C.complementScheme ⟶ Spec (C.clusterBaseRing m₀)`. -/
def clusterProj {D K M : ℕ} (C : ClusterArrangement k D K M) (m₀ : Fin M) :
    C.complementScheme ⟶ Spec (.of (C.clusterBaseRing m₀)) :=
  Spec.map (CommRingCat.ofHom (C.clusterProjAlgHom m₀).toRingHom)

/-- The finset of hyperplanes outside cluster `m₀`. -/
def remFinset {D K M : ℕ} (C : ClusterArrangement k D K M) (m₀ : Fin M) : Finset (Fin K) :=
  Finset.univ.filter (fun j : Fin K => C.cluster j ≠ m₀)

/-- Auxiliary remaining-hyperplane polynomial `Q_rem = ∏_{j : cluster j ≠ m₀} L'_j` after
aligning cluster `m₀` to `X 0`. -/
def alignedRemPoly {D' K M : ℕ} (C : ClusterArrangement k (D' + 1) K M) (m₀ : Fin M) :
    MvPolynomial (Fin (D' + 1)) k :=
  ∏ j ∈ C.remFinset m₀, (C.alignClusterToZero m₀).linearPoly j

lemma alignClusterToZero_prodPoly_eq {D' K M : ℕ}
    (C : ClusterArrangement k (D' + 1) K M) (m₀ : Fin M) :
    (C.alignClusterToZero m₀).prodPoly =
      C.alignedRemPoly m₀ * Polynomial.aeval (MvPolynomial.X 0) (C.clusterBasePoly m₀) := by
  let S := Finset.univ.filter (fun j : Fin K => C.cluster j = m₀)
  have hSc : Sᶜ = C.remFinset m₀ := by ext j; simp [S, remFinset]
  unfold AffineHyperplaneArrangement.prodPoly alignedRemPoly clusterBasePoly
  rw [← Finset.prod_mul_prod_compl S, hSc, mul_comm, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [C.alignClusterToZero_linearPoly_eq m₀ (Finset.mem_filter.mp hj).2]
  simp [MvPolynomial.algebraMap_eq]

/-- Explicit `k`-algebra isomorphism identifying `C.complementRing` with the standard
first-coordinate localization `Localization.Away (alignedRemPoly m₀ * clusterBasePoly m₀(X 0))`. -/
def clusterAlignEquiv {D' K M : ℕ} (C : ClusterArrangement k (D' + 1) K M) (m₀ : Fin M) :
    C.complementRing ≃ₐ[k]
      Localization.Away (C.alignedRemPoly m₀ *
        Polynomial.aeval (MvPolynomial.X 0) (C.clusterBasePoly m₀)) :=
  (C.alignClusterToZeroEquiv m₀).trans (localizationAwayCongr (C.alignClusterToZero_prodPoly_eq m₀))

@[simp]
lemma clusterAlignEquiv_algebraMap {D' K M : ℕ} (C : ClusterArrangement k (D' + 1) K M) (m₀ : Fin M)
    (P : MvPolynomial (Fin (D' + 1)) k) :
    C.clusterAlignEquiv m₀ (algebraMap (MvPolynomial (Fin (D' + 1)) k) C.complementRing P) =
      algebraMap (MvPolynomial (Fin (D' + 1)) k) _
        (mvPolyAffineEquiv (coordChangeToZero (C.normal m₀) (C.normal_ne_zero m₀)) 0 P) := by
  rw [clusterAlignEquiv, AlgEquiv.trans_apply, C.alignClusterToZeroEquiv_algebraMap,
    localizationAwayCongr_algebraMap]

lemma clusterAlignEquiv_comp_proj {D' K M : ℕ} (C : ClusterArrangement k (D' + 1) K M) (m₀ : Fin M) :
    (C.clusterAlignEquiv m₀).toAlgHom.comp (C.clusterProjAlgHom m₀) =
      firstCoordProjAlgHom (C.clusterBasePoly m₀) (C.alignedRemPoly m₀) := by
  refine IsLocalization.algHom_ext (Submonoid.powers (C.clusterBasePoly m₀)) ?_
  refine Polynomial.algHom_ext ?_
  change C.clusterAlignEquiv m₀
      (C.clusterProjAlgHom m₀ (algebraMap (Polynomial k) (C.clusterBaseRing m₀) Polynomial.X)) =
    firstCoordProjAlgHom (C.clusterBasePoly m₀) (C.alignedRemPoly m₀)
      (algebraMap (Polynomial k) (C.clusterBaseRing m₀) Polynomial.X)
  rw [C.clusterProjAlgHom_algebraMap, Polynomial.aeval_X, firstCoordProjAlgHom_algebraMap,
    C.clusterAlignEquiv_algebraMap, mvPolyAffineEquiv_apply]
  congr 1
  have hnorm : mvPolyAffineHom (coordChangeToZero (C.normal m₀) (C.normal_ne_zero m₀)).toLinearMap 0
      (C.clusterNormalPoly m₀) = MvPolynomial.X 0 := by
    let A_0 : AffineHyperplaneArrangement k (D' + 1) 1 :=
      ⟨fun _ => C.normal m₀, fun _ => 0, fun _ => 0⟩
    have h0 : A_0.linearPoly 0 = C.clusterNormalPoly m₀ := by
      simp [A_0, AffineHyperplaneArrangement.linearPoly, clusterNormalPoly]
    rw [← h0, A_0.mvPolyAffineHom_linearPoly]
    have hs0 : coordChangeShift (C.normal m₀) (C.normal_ne_zero m₀) 0 = 0 := by
      simp [coordChangeShift]
    rw [← hs0]
    exact A_0.affinePullback_coordChangeToZero_linearPoly 0 (C.normal_ne_zero m₀)
  rw [hnorm, Polynomial.aeval_X]

/-- **Smoothness of `clusterProj`**: for every cluster `m₀ : Fin M`, the projection
`C.clusterProj m₀ : C.complementScheme ⟶ Spec (C.clusterBaseRing m₀)` is smooth of relative
dimension `D'`. -/
theorem smoothOfRelativeDimension_clusterProj {D' K M : ℕ}
    (C : ClusterArrangement k (D' + 1) K M) (m₀ : Fin M) :
    SmoothOfRelativeDimension D' (C.clusterProj m₀) := by
  let e := C.clusterAlignEquiv m₀
  have hcomm := C.clusterAlignEquiv_comp_proj m₀
  have hfac : C.clusterProj m₀ =
      Spec.map e.toRingEquiv.toCommRingCatIso.inv ≫
        Spec.map (CommRingCat.ofHom
          (firstCoordProjAlgHom (C.clusterBasePoly m₀) (C.alignedRemPoly m₀)).toRingHom) := by
    rw [clusterProj, ← Spec.map_comp]
    refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun b => ?_))
    have hb := congrArg (fun φ => φ b) hcomm
    apply e.injective
    change e (C.clusterProjAlgHom m₀ b) = e (e.symm _)
    rw [AlgEquiv.apply_symm_apply]
    exact hb
  rw [hfac]
  have : SmoothOfRelativeDimension D'
      (Spec.map (CommRingCat.ofHom
        (firstCoordProjAlgHom (C.clusterBasePoly m₀) (C.alignedRemPoly m₀)).toRingHom)) :=
    smoothOfRelativeDimension_firstCoordProj (C.clusterBasePoly m₀) (C.alignedRemPoly m₀)
  have : IsIso (Spec.map e.toRingEquiv.toCommRingCatIso.inv) :=
    Functor.map_isIso Scheme.Spec e.toRingEquiv.toCommRingCatIso.inv.op
  have : IsOpenImmersion (Spec.map e.toRingEquiv.toCommRingCatIso.inv) :=
    IsOpenImmersion.of_isIso _
  have : SmoothOfRelativeDimension 0 (Spec.map e.toRingEquiv.toCommRingCatIso.inv) :=
    inferInstance
  have hcomp : SmoothOfRelativeDimension (0 + D')
      (Spec.map e.toRingEquiv.toCommRingCatIso.inv ≫
        Spec.map (CommRingCat.ofHom
          (firstCoordProjAlgHom (C.clusterBasePoly m₀) (C.alignedRemPoly m₀)).toRingHom)) :=
    inferInstance
  simpa only [zero_add] using hcomp

/-- Enumeration `Fin (C.remFinset m₀).card ≃ C.remFinset m₀` of hyperplanes outside cluster `m₀`. -/
def remEquiv {D K M : ℕ} (C : ClusterArrangement k D K M) (m₀ : Fin M) :
    Fin (C.remFinset m₀).card ≃ C.remFinset m₀ :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe (C.remFinset m₀))).symm

/-- **Active-cluster fibre MDS property**: restricting the cluster normals of `C.alignClusterToZero m₀`
for `m ≠ m₀` to coordinates `1, ..., D'` preserves linear independence for all subsets of size `≤ D'`. -/
lemma clusterFibre_normals_isMDS {D' K M : ℕ}
    (C : ClusterArrangement k (D' + 1) K M) (hMDS : C.IsMDS) (m₀ : Fin M) :
    ∀ S : Finset (Fin (M - 1)), S.card ≤ D' →
      LinearIndependent k (fun m' : S =>
        fun r : Fin D' => (C.alignClusterToZero m₀).normal (otherClusterEmb m₀ m'.1) r.succ) := by
  classical
  intro S hS
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let S_up : Finset (Fin M) := insert m₀ (S.image (otherClusterEmb m₀))
  have hm₀_notMem : m₀ ∉ S.image (otherClusterEmb m₀) := by
    intro h
    rcases Finset.mem_image.mp h with ⟨m', _, hm'⟩
    exact otherClusterEmb_ne m₀ m' hm'
  have hSup_card : S_up.card ≤ D' + 1 := by
    rw [Finset.card_insert_of_notMem hm₀_notMem,
      Finset.card_image_of_injective _ (otherClusterEmb m₀).injective]
    omega
  have hMDS' : (C.alignClusterToZero m₀).IsMDS := C.alignClusterToZero_isMDS m₀ hMDS
  let a₀ : k := -∑ m' : S, c m' * (C.alignClusterToZero m₀).normal (otherClusterEmb m₀ m'.1) 0
  let coeffUp : S_up → k := fun m =>
    if hm : m.1 = m₀ then a₀
    else
      let m' := (exists_otherClusterEmb_eq m₀ m.1 hm).choose
      if hm' : m' ∈ S then c ⟨m', hm'⟩ else 0
  have hsum_zero : ∑ m : S_up, coeffUp m • (C.alignClusterToZero m₀).normal m.1 = 0 := by
    have hsplit :
        ∑ m : S_up, coeffUp m • (C.alignClusterToZero m₀).normal m.1 =
          a₀ • (C.alignClusterToZero m₀).normal m₀ +
            ∑ m' : S, c m' • (C.alignClusterToZero m₀).normal (otherClusterEmb m₀ m'.1) := by
      rw [Finset.univ_eq_attach]
      have h1 :
          ∑ m ∈ S_up.attach, coeffUp m • (C.alignClusterToZero m₀).normal m.1 =
            ∑ m ∈ S_up,
              (if hm : m = m₀ then a₀
                else
                  let m' := (exists_otherClusterEmb_eq m₀ m hm).choose
                  if hm' : m' ∈ S then c ⟨m', hm'⟩ else 0) •
                (C.alignClusterToZero m₀).normal m :=
        Finset.sum_attach S_up (fun m =>
          (if hm : m = m₀ then a₀
            else
              let m' := (exists_otherClusterEmb_eq m₀ m hm).choose
              if hm' : m' ∈ S then c ⟨m', hm'⟩ else 0) •
            (C.alignClusterToZero m₀).normal m)
      rw [h1, Finset.sum_insert hm₀_notMem]
      simp only [dite_true]
      congr 1
      rw [Finset.sum_image (fun x _ y _ hxy => (otherClusterEmb m₀).injective hxy)]
      rw [← Finset.sum_attach S]
      refine Finset.sum_congr rfl fun m' _ => ?_
      have hne : otherClusterEmb m₀ m'.1 ≠ m₀ := otherClusterEmb_ne m₀ m'.1
      have hchoose : (exists_otherClusterEmb_eq m₀ (otherClusterEmb m₀ m'.1) hne).choose = m'.1 :=
        (otherClusterEmb m₀).injective
          (exists_otherClusterEmb_eq m₀ (otherClusterEmb m₀ m'.1) hne).choose_spec
      simp only [dite_eq_right (fun h => absurd h hne), hchoose, dite_eq_left m'.2]
    rw [hsplit]
    ext i
    refine Fin.cases ?_ (fun r => ?_) i
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.zero_apply,
        C.alignClusterToZero_normal_self m₀, Pi.single_eq_same, mul_one, a₀, neg_add_cancel]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.zero_apply,
        C.alignClusterToZero_normal_self m₀, Pi.single_eq_of_ne (Fin.succ_ne_zero r), mul_zero,
        zero_add]
      simpa [Finset.sum_apply] using congrFun hc r
  have hcoeff0 := Fintype.linearIndependent_iff.mp (hMDS' S_up hSup_card) coeffUp hsum_zero
  intro m'
  have hm_mem : otherClusterEmb m₀ m'.1 ∈ S_up :=
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨m'.1, m'.2, rfl⟩)
  have h0 := hcoeff0 ⟨otherClusterEmb m₀ m'.1, hm_mem⟩
  have hne : otherClusterEmb m₀ m'.1 ≠ m₀ := otherClusterEmb_ne m₀ m'.1
  have hchoose : (exists_otherClusterEmb_eq m₀ (otherClusterEmb m₀ m'.1) hne).choose = m'.1 :=
    (otherClusterEmb m₀).injective
      (exists_otherClusterEmb_eq m₀ (otherClusterEmb m₀ m'.1) hne).choose_spec
  simpa [coeffUp, dite_eq_right (fun h => absurd h hne), hchoose, dite_eq_left m'.2] using h0

/-- The explicit `D'`-dimensional cluster arrangement on the fibre `{X 0 = t₀}` (excluding cluster
`m₀`) of `C.alignClusterToZero m₀`. -/
def clusterFibre {D' K M : ℕ} (C : ClusterArrangement k (D' + 1) K M)
    (hD' : 1 ≤ D') (hMDS : C.IsMDS) (m₀ : Fin M) (t₀ : k) :
    ClusterArrangement k D' (C.remFinset m₀).card (M - 1) where
  lin j' r := (C.alignClusterToZero m₀).lin (C.remEquiv m₀ j').1 r.succ
  const j' := (C.alignClusterToZero m₀).lin (C.remEquiv m₀ j').1 0 * t₀ +
    C.const (C.remEquiv m₀ j').1
  coeff j' := C.coeff (C.remEquiv m₀ j').1
  cluster j' :=
    (exists_otherClusterEmb_eq m₀ (C.cluster (C.remEquiv m₀ j').1)
      (Finset.mem_filter.mp (C.remEquiv m₀ j').2).2).choose
  normal m' r := (C.alignClusterToZero m₀).normal (otherClusterEmb m₀ m') r.succ
  normal_ne_zero m' := by
    have h1 := C.clusterFibre_normals_isMDS hMDS m₀ {m'} (by simpa using hD')
    exact h1.ne_zero ⟨m', Finset.mem_singleton_self m'⟩
  lin_eq_normal j' := by
    ext r
    have hcl := (exists_otherClusterEmb_eq m₀ (C.cluster (C.remEquiv m₀ j').1)
      (Finset.mem_filter.mp (C.remEquiv m₀ j').2).2).choose_spec
    rw [hcl, (C.alignClusterToZero m₀).lin_eq_normal]
    rfl

/-- The fibre arrangement `C.clusterFibre hD' hMDS m₀ t₀` is STILL MDS! -/
theorem clusterFibre_isMDS {D' K M : ℕ} (C : ClusterArrangement k (D' + 1) K M)
    (hD' : 1 ≤ D') (hMDS : C.IsMDS) (m₀ : Fin M) (t₀ : k) :
    (C.clusterFibre hD' hMDS m₀ t₀).IsMDS :=
  C.clusterFibre_normals_isMDS hMDS m₀

lemma clusterFibre_clusterResidueAt {D' K M : ℕ} (C : ClusterArrangement k (D' + 1) K M)
    (hD' : 1 ≤ D') (hMDS : C.IsMDS) (m₀ : Fin M) (t₀ : k) (m' : Fin (M - 1)) (b : k) :
    (C.clusterFibre hD' hMDS m₀ t₀).clusterResidueAt m'
        ((C.alignClusterToZero m₀).normal (otherClusterEmb m₀ m') 0 * t₀ + b) =
      C.clusterResidueAt (otherClusterEmb m₀ m') b := by
  classical
  unfold clusterResidueAt
  refine Finset.sum_nbij (fun j' => (C.remEquiv m₀ j').1) ?_ ?_ ?_ ?_
  · intro j' hj'
    have hj'_cond := (Finset.mem_filter.mp hj').2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hspec := (exists_otherClusterEmb_eq m₀ (C.cluster (C.remEquiv m₀ j').1)
      (Finset.mem_filter.mp (C.remEquiv m₀ j').2).2).choose_spec
    have hcl : C.cluster (C.remEquiv m₀ j').1 = otherClusterEmb m₀ m' := by
      rw [← show (C.clusterFibre hD' hMDS m₀ t₀).cluster j' = m' from hj'_cond.1]
      exact hspec.symm
    refine ⟨hcl, ?_⟩
    have hlin0 : (C.alignClusterToZero m₀).lin (C.remEquiv m₀ j').1 0 =
        (C.alignClusterToZero m₀).normal (otherClusterEmb m₀ m') 0 := by
      rw [(C.alignClusterToZero m₀).lin_eq_normal, show (C.alignClusterToZero m₀).cluster _ =
        C.cluster _ from rfl, hcl]
    have hconst : (C.alignClusterToZero m₀).lin (C.remEquiv m₀ j').1 0 * t₀ +
        C.const (C.remEquiv m₀ j').1 =
        (C.alignClusterToZero m₀).normal (otherClusterEmb m₀ m') 0 * t₀ + b := hj'_cond.2
    rw [hlin0] at hconst
    exact add_left_cancel hconst
  · intro j₁ _ j₂ _ h
    exact (C.remEquiv m₀).injective (Subtype.ext h)
  · intro j hj
    have hj_cond := (Finset.mem_filter.mp hj).2
    have hj_rem : j ∈ C.remFinset m₀ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_cond.1.symm ▸ otherClusterEmb_ne m₀ m'⟩
    refine ⟨(C.remEquiv m₀).symm ⟨j, hj_rem⟩, ?_, by simp⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hcl_eq : (C.clusterFibre hD' hMDS m₀ t₀).cluster ((C.remEquiv m₀).symm ⟨j, hj_rem⟩) = m' := by
      let j' := (C.remEquiv m₀).symm ⟨j, hj_rem⟩
      apply (otherClusterEmb m₀).injective
      have hspec := (exists_otherClusterEmb_eq m₀ (C.cluster (C.remEquiv m₀ j').1)
        (Finset.mem_filter.mp (C.remEquiv m₀ j').2).2).choose_spec
      change otherClusterEmb m₀ (exists_otherClusterEmb_eq m₀ (C.cluster (C.remEquiv m₀ j').1)
        (Finset.mem_filter.mp (C.remEquiv m₀ j').2).2).choose = _
      rw [hspec]
      simpa [j'] using hj_cond.1
    refine ⟨hcl_eq, ?_⟩
    change (C.alignClusterToZero m₀).lin (C.remEquiv m₀ ((C.remEquiv m₀).symm ⟨j, hj_rem⟩)).1 0 * t₀ +
        C.const (C.remEquiv m₀ ((C.remEquiv m₀).symm ⟨j, hj_rem⟩)).1 = _
    rw [Equiv.apply_symm_apply]
    rw [(C.alignClusterToZero m₀).lin_eq_normal j,
      show (C.alignClusterToZero m₀).cluster j = C.cluster j from rfl, hj_cond.1, hj_cond.2]
  · intro j' _; rfl

/-- The fibre arrangement `C.clusterFibre hD' hMDS m₀ t₀` preserves activity of every cluster
`m ≠ m₀`. -/
theorem clusterFibre_isActiveCluster_iff {D' K M : ℕ} (C : ClusterArrangement k (D' + 1) K M)
    (hD' : 1 ≤ D') (hMDS : C.IsMDS) (m₀ : Fin M) (t₀ : k) (m' : Fin (M - 1)) :
    (C.clusterFibre hD' hMDS m₀ t₀).IsActiveCluster m' ↔
      C.IsActiveCluster (otherClusterEmb m₀ m') := by
  let δ := (C.alignClusterToZero m₀).normal (otherClusterEmb m₀ m') 0 * t₀
  constructor
  · rintro ⟨b', hb'⟩
    refine ⟨b' - δ, ?_⟩
    rwa [← C.clusterFibre_clusterResidueAt hD' hMDS m₀ t₀ m' (b' - δ), add_sub_cancel]
  · rintro ⟨b, hb⟩
    refine ⟨δ + b, ?_⟩
    rwa [C.clusterFibre_clusterResidueAt hD' hMDS m₀ t₀ m' b]

theorem clusterFibre_activeClusters_card {D' K M : ℕ} (C : ClusterArrangement k (D' + 1) K M)
    (hD' : 1 ≤ D') (hMDS : C.IsMDS) (m₀ : Fin M) (t₀ : k) :
    (C.clusterFibre hD' hMDS m₀ t₀).activeClusters.card = (C.activeClusters.erase m₀).card := by
  refine Finset.card_nbij (otherClusterEmb m₀) ?_ ?_ ?_
  · intro m' hm'
    rw [Finset.mem_coe, Finset.mem_erase, mem_activeClusters]
    exact ⟨otherClusterEmb_ne m₀ m',
      (C.clusterFibre_isActiveCluster_iff hD' hMDS m₀ t₀ m').mp
        ((mem_activeClusters _ _).mp (Finset.mem_coe.mp hm'))⟩
  · intro m₁ _ m₂ _ h; exact (otherClusterEmb m₀).injective h
  · intro m hm
    rw [Finset.mem_coe, Finset.mem_erase, mem_activeClusters] at hm
    obtain ⟨m', rfl⟩ := exists_otherClusterEmb_eq m₀ m hm.1
    exact ⟨m', Finset.mem_coe.mpr ((mem_activeClusters _ _).mpr
      ((C.clusterFibre_isActiveCluster_iff hD' hMDS m₀ t₀ m').mpr hm.2)), rfl⟩

lemma eval_clusterBasePoly_ne_zero {D K M : ℕ} (C : ClusterArrangement k D K M) (m₀ : Fin M)
    (t₀ : k) (ht₀ : ∀ j : Fin K, C.cluster j = m₀ → t₀ + C.const j ≠ 0) :
    Polynomial.eval t₀ (C.clusterBasePoly m₀) ≠ 0 := by
  unfold clusterBasePoly
  rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
  intro j hj
  simpa using ht₀ j (Finset.mem_filter.mp hj).2

lemma substFirstCoord_alignedRemPoly {D' K M : ℕ} (C : ClusterArrangement k (D' + 1) K M)
    (hD' : 1 ≤ D') (hMDS : C.IsMDS) (m₀ : Fin M) (t₀ : k) :
    substFirstCoord t₀ (C.alignedRemPoly m₀) = (C.clusterFibre hD' hMDS m₀ t₀).prodPoly := by
  unfold alignedRemPoly AffineHyperplaneArrangement.prodPoly
  rw [map_prod]
  symm
  refine Finset.prod_nbij (fun j' => (C.remEquiv m₀ j').1)
    (fun j' _ => (C.remEquiv m₀ j').2)
    (fun j₁ _ j₂ _ h => (C.remEquiv m₀).injective (Subtype.ext h))
    (fun j hj => ⟨(C.remEquiv m₀).symm ⟨j, hj⟩, Finset.mem_univ _, by simp⟩)
    (fun j' _ => ?_)
  dsimp only [AffineHyperplaneArrangement.linearPoly, clusterFibre]
  symm
  rw [map_add, map_sum, Fin.sum_univ_succ, map_mul, substFirstCoord_C, substFirstCoord_X_zero,
    substFirstCoord_C, C.alignClusterToZero_const m₀, ← map_mul, map_add MvPolynomial.C]
  have hsum : ∑ r : Fin D',
      substFirstCoord t₀ (MvPolynomial.C ((C.alignClusterToZero m₀).lin (C.remEquiv m₀ j').1 r.succ) *
        MvPolynomial.X r.succ) =
      ∑ r : Fin D',
        MvPolynomial.C ((C.alignClusterToZero m₀).lin (C.remEquiv m₀ j').1 r.succ) *
          MvPolynomial.X r := by
    refine Finset.sum_congr rfl fun r _ => by simp
  rw [hsum]
  ring

/-- The restriction `k`-algebra map from `C.complementRing` to the fibre
`(C.clusterFibre hD' hMDS m₀ t₀).complementRing` at `t₀` avoiding `-C.const j` (`C.cluster j = m₀`). -/
def clusterFibreAlgHom {D' K M : ℕ} (C : ClusterArrangement k (D' + 1) K M)
    (hD' : 1 ≤ D') (hMDS : C.IsMDS) (m₀ : Fin M) (t₀ : k)
    (ht₀ : ∀ j : Fin K, C.cluster j = m₀ → t₀ + C.const j ≠ 0) :
    C.complementRing →ₐ[k] (C.clusterFibre hD' hMDS m₀ t₀).complementRing :=
  ((localizationAwayCongr (C.substFirstCoord_alignedRemPoly hD' hMDS m₀ t₀)).toAlgHom.comp
    (firstCoordFibreAlgHom (C.clusterBasePoly m₀) (C.alignedRemPoly m₀) t₀
      (C.eval_clusterBasePoly_ne_zero m₀ t₀ ht₀))).comp
    (C.clusterAlignEquiv m₀).toAlgHom

@[simp]
lemma clusterFibreAlgHom_algebraMap {D' K M : ℕ} (C : ClusterArrangement k (D' + 1) K M)
    (hD' : 1 ≤ D') (hMDS : C.IsMDS) (m₀ : Fin M) (t₀ : k)
    (ht₀ : ∀ j : Fin K, C.cluster j = m₀ → t₀ + C.const j ≠ 0)
    (P : MvPolynomial (Fin (D' + 1)) k) :
    C.clusterFibreAlgHom hD' hMDS m₀ t₀ ht₀
        (algebraMap (MvPolynomial (Fin (D' + 1)) k) C.complementRing P) =
      algebraMap (MvPolynomial (Fin D') k) (C.clusterFibre hD' hMDS m₀ t₀).complementRing
        (substFirstCoord t₀
          (mvPolyAffineEquiv (coordChangeToZero (C.normal m₀) (C.normal_ne_zero m₀)) 0 P)) := by
  unfold clusterFibreAlgHom
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, C.clusterAlignEquiv_algebraMap,
    firstCoordFibreAlgHom_algebraMap, localizationAwayCongr_algebraMap]

/-- On the fibre at `t₀`, `C.phaseElem` restricts to `(C.clusterFibre ...).phaseElem` plus the
constant scalar `∑_{j : cluster j = m₀} coeff j / (t₀ + const j)`. -/
theorem clusterFibreAlgHom_phaseElem {D' K M : ℕ} (C : ClusterArrangement k (D' + 1) K M)
    (hD' : 1 ≤ D') (hMDS : C.IsMDS) (m₀ : Fin M) (t₀ : k)
    (ht₀ : ∀ j : Fin K, C.cluster j = m₀ → t₀ + C.const j ≠ 0) :
    C.clusterFibreAlgHom hD' hMDS m₀ t₀ ht₀ C.phaseElem =
      (C.clusterFibre hD' hMDS m₀ t₀).phaseElem +
        algebraMap k (C.clusterFibre hD' hMDS m₀ t₀).complementRing
          (∑ j ∈ Finset.univ.filter (fun j : Fin K => C.cluster j = m₀),
            C.coeff j / (t₀ + C.const j)) := by
  let S := Finset.univ.filter (fun j : Fin K => C.cluster j = m₀)
  have hSc : Sᶜ = C.remFinset m₀ := by ext j; simp [S, remFinset]
  have hsub_eq : C.toAffineHyperplaneArrangement.phaseSubset Sᶜ =
      C.toAffineHyperplaneArrangement.phaseSubset (C.remFinset m₀) := by rw [hSc]
  rw [C.toAffineHyperplaneArrangement.phaseElem_eq_phaseSubset_add_compl S, map_add,
    add_comm ((C.clusterFibreAlgHom hD' hMDS m₀ t₀ ht₀)
      (C.toAffineHyperplaneArrangement.phaseSubset S)),
    hsub_eq]
  congr 1
  · unfold AffineHyperplaneArrangement.phaseSubset AffineHyperplaneArrangement.phaseElem
    rw [map_sum]
    symm
    refine Finset.sum_nbij (fun j' => (C.remEquiv m₀ j').1)
      (fun j' _ => (C.remEquiv m₀ j').2)
      (fun j₁ _ j₂ _ h => (C.remEquiv m₀).injective (Subtype.ext h))
      (fun j hj => ⟨(C.remEquiv m₀).symm ⟨j, hj⟩, Finset.mem_univ _, by simp⟩)
      (fun j' _ => ?_)
    rw [map_mul, C.clusterFibreAlgHom_algebraMap, mvPolyAffineEquiv_apply, mvPolyAffineHom_C,
      substFirstCoord_C]
    congr 1
    refine (map_unit_inv_eq (C.clusterFibreAlgHom hD' hMDS m₀ t₀ ht₀).toRingHom ?_
      (C.linearPoly_isUnit (C.remEquiv m₀ j').1)
      ((C.clusterFibre hD' hMDS m₀ t₀).linearPoly_isUnit j')).symm
    change C.clusterFibreAlgHom hD' hMDS m₀ t₀ ht₀
        (algebraMap (MvPolynomial (Fin (D' + 1)) k) C.complementRing
          (C.linearPoly (C.remEquiv m₀ j').1)) = _
    rw [C.clusterFibreAlgHom_algebraMap, mvPolyAffineEquiv_apply,
      C.toAffineHyperplaneArrangement.mvPolyAffineHom_linearPoly]
    congr 1
    dsimp only [AffineHyperplaneArrangement.linearPoly, clusterFibre]
    change substFirstCoord t₀ ((C.alignClusterToZero m₀).linearPoly (C.remEquiv m₀ j').1) = _
    unfold AffineHyperplaneArrangement.linearPoly
    rw [map_add, map_sum, Fin.sum_univ_succ, map_mul, substFirstCoord_C, substFirstCoord_X_zero,
      substFirstCoord_C, C.alignClusterToZero_const m₀, ← map_mul, map_add MvPolynomial.C]
    have hsum : ∑ r : Fin D',
        substFirstCoord t₀ (MvPolynomial.C ((C.alignClusterToZero m₀).lin (C.remEquiv m₀ j').1 r.succ) *
          MvPolynomial.X r.succ) =
        ∑ r : Fin D',
          MvPolynomial.C ((C.alignClusterToZero m₀).lin (C.remEquiv m₀ j').1 r.succ) *
            MvPolynomial.X r := by
      refine Finset.sum_congr rfl fun r _ => by simp
    rw [hsum]
    ring
  · unfold AffineHyperplaneArrangement.phaseSubset
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_cl : C.cluster j = m₀ := (Finset.mem_filter.mp hj).2
    rw [map_mul, C.clusterFibreAlgHom_algebraMap, mvPolyAffineEquiv_apply, mvPolyAffineHom_C,
      substFirstCoord_C, ← MvPolynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply k (MvPolynomial (Fin D') k), div_eq_mul_inv, map_mul]
    congr 1
    have hne : t₀ + C.const j ≠ 0 := ht₀ j hj_cl
    have hu : IsUnit (algebraMap k (C.clusterFibre hD' hMDS m₀ t₀).complementRing
        (t₀ + C.const j)) := (isUnit_iff_ne_zero.mpr hne).map (algebraMap k _)
    have hval : C.clusterFibreAlgHom hD' hMDS m₀ t₀ ht₀
        (algebraMap (MvPolynomial (Fin (D' + 1)) k) C.complementRing (C.linearPoly j)) =
        algebraMap k (C.clusterFibre hD' hMDS m₀ t₀).complementRing (t₀ + C.const j) := by
      rw [C.clusterFibreAlgHom_algebraMap, mvPolyAffineEquiv_apply,
        C.toAffineHyperplaneArrangement.mvPolyAffineHom_linearPoly]
      change algebraMap (MvPolynomial (Fin D') k) _
          (substFirstCoord t₀ ((C.alignClusterToZero m₀).linearPoly j)) = _
      rw [C.alignClusterToZero_linearPoly_eq m₀ hj_cl, map_add, substFirstCoord_X_zero,
        substFirstCoord_C, ← map_add, ← MvPolynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply k (MvPolynomial (Fin D') k)]
    have hinv := map_unit_inv_eq (C.clusterFibreAlgHom hD' hMDS m₀ t₀ ht₀).toRingHom
      hval (C.linearPoly_isUnit j) hu
    change (C.clusterFibreAlgHom hD' hMDS m₀ t₀ ht₀).toRingHom ↑(C.linearPoly_isUnit j).unit⁻¹ = _
    rw [hinv]
    refine hu.mul_left_cancel ?_
    rw [show algebraMap k (C.clusterFibre hD' hMDS m₀ t₀).complementRing (t₀ + C.const j) *
        (↑hu.unit⁻¹ : (C.clusterFibre hD' hMDS m₀ t₀).complementRing) = 1 from hu.unit.mul_inv,
      ← map_mul, mul_inv_cancel₀ hne, map_one]

/-- **Scheme pullback square for the active-cluster fibre** of `C.clusterProj m₀` over `t₀`. -/
theorem isPullback_clusterFibre {D' K M : ℕ} (C : ClusterArrangement k (D' + 1) K M)
    (hD' : 1 ≤ D') (hMDS : C.IsMDS) (m₀ : Fin M) (t₀ : k)
    (ht₀ : ∀ j : Fin K, C.cluster j = m₀ → t₀ + C.const j ≠ 0) :
    IsPullback
      (C.clusterFibre hD' hMDS m₀ t₀).toSpec
      (Spec.map (CommRingCat.ofHom (C.clusterFibreAlgHom hD' hMDS m₀ t₀ ht₀).toRingHom))
      (Spec.map (CommRingCat.ofHom
        (evalPolyAway t₀ (C.eval_clusterBasePoly_ne_zero m₀ t₀ ht₀)).toRingHom))
      (C.clusterProj m₀) := by
  let eA := C.clusterAlignEquiv m₀
  let eF := localizationAwayCongr (k := k) (C.substFirstCoord_alignedRemPoly hD' hMDS m₀ t₀)
  have ht₀_P := C.eval_clusterBasePoly_ne_zero m₀ t₀ ht₀
  have hbase := isPullback_firstCoordFibre (C.clusterBasePoly m₀) (C.alignedRemPoly m₀) t₀ ht₀_P
  refine hbase.of_iso
    (Scheme.Spec.mapIso eF.toRingEquiv.toCommRingCatIso.op).symm
    (Iso.refl _)
    (Scheme.Spec.mapIso eA.toRingEquiv.toCommRingCatIso.op)
    (Iso.refl _)
    ?_ ?_ ?_ ?_
  · simp only [Iso.refl_hom, Category.comp_id]
    change Spec.map _ = Spec.map eF.toRingEquiv.toCommRingCatIso.inv ≫ Spec.map _
    rw [← Spec.map_comp]
    congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun c => ?_)
    exact (eF.symm.commutes c).symm
  · have hring :
        eA.toRingEquiv.toCommRingCatIso.hom ≫
          CommRingCat.ofHom
            (firstCoordFibreAlgHom (C.clusterBasePoly m₀) (C.alignedRemPoly m₀) t₀ ht₀_P).toRingHom =
        CommRingCat.ofHom (C.clusterFibreAlgHom hD' hMDS m₀ t₀ ht₀).toRingHom ≫
          eF.toRingEquiv.toCommRingCatIso.inv := by
      refine CommRingCat.hom_ext (RingHom.ext fun r => ?_)
      apply eF.injective
      change eF (firstCoordFibreAlgHom (C.clusterBasePoly m₀) (C.alignedRemPoly m₀) t₀ ht₀_P (eA r)) =
        eF (eF.symm (C.clusterFibreAlgHom hD' hMDS m₀ t₀ ht₀ r))
      rw [AlgEquiv.apply_symm_apply]
      rfl
    change Spec.map _ ≫ Spec.map eA.toRingEquiv.toCommRingCatIso.hom =
      Spec.map eF.toRingEquiv.toCommRingCatIso.inv ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp, hring]
  · simp
  · have hring :
        CommRingCat.ofHom
          (firstCoordProjAlgHom (C.clusterBasePoly m₀) (C.alignedRemPoly m₀)).toRingHom =
        CommRingCat.ofHom (C.clusterProjAlgHom m₀).toRingHom ≫
          eA.toRingEquiv.toCommRingCatIso.hom :=
      CommRingCat.hom_ext (RingHom.ext fun b =>
        (congrArg (fun φ => φ b) (C.clusterAlignEquiv_comp_proj m₀)).symm)
    simp only [Iso.refl_hom, Category.comp_id]
    change Spec.map _ = Spec.map eA.toRingEquiv.toCommRingCatIso.hom ≫ Spec.map _
    rw [← Spec.map_comp, hring]

end ActiveClusterProjection

end ClusterArrangement

end New.Cohomology
