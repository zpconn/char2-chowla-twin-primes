/-
Adapted from AxiomMath/LeanEval-solutions (`stacks/LeanEval/Chowla/ChowlaDraft/Etale/`),
licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib
public import StacksFrontier.AlgebraicGeometry.Topologies.Etale

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Scheme-theoretic hypotheses for a principal open of affine space

For a field `k`, `G : k[x₁,…,x_t]` nonzero and `A := k[x₁,…,x_t][1/G]`, the scheme `Spec A` is
noetherian and irreducible (hence connected), and the structure morphism `Spec A ⟶ Spec k` is of
finite type, quasi-compact and separated.  These are the hypotheses of the Weil II weight bound
and the trace formula for ℓ-adic sheaves.  We also package `Spec A` as an object of a big étale
site (pattern as in `Stacks.ArtinSchreier.specObject`).
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace ChowlaDraft

section General

variable (k : Type u) [Field k] (A : Type u) [CommRing A] [Algebra k A]

/-- The structure morphism `Spec A ⟶ Spec k`. -/
noncomputable abbrev specStructureMap : Spec (.of A) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k A))

/-- The structure map `Spec A → Spec k` of a finite-type `k`-algebra is locally of finite type. -/
instance [Algebra.FiniteType k A] : LocallyOfFiniteType (specStructureMap k A) :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
    (show (algebraMap k A).FiniteType from
      RingHom.finiteType_algebraMap.2 ‹_›)

/-- The structure map `Spec A → Spec k` is an affine morphism. -/
instance : IsAffineHom (specStructureMap k A) := inferInstance

/-- The structure map `Spec A → Spec k` is quasi-compact. -/
instance : QuasiCompact (specStructureMap k A) := inferInstance

/-- The structure map `Spec A → Spec k` is separated. -/
instance : IsSeparated (specStructureMap k A) := inferInstance

end General

section PrincipalOpen

variable (k : Type u) [Field k] (t : ℕ) (G : MvPolynomial (Fin t) k)

/-- The coordinate ring `k[x₁,…,x_t][1/G]` of a principal open of affine space. -/
abbrev PrincipalOpenRing : Type u := Localization.Away G

/-- The principal open ring `k[x₁,…,x_t][1/G]` is a finitely generated `k`-algebra. -/
instance : Algebra.FiniteType k (PrincipalOpenRing k t G) :=
  have : Algebra.FiniteType k (MvPolynomial (Fin t) k) := inferInstance
  have : Algebra.FiniteType (MvPolynomial (Fin t) k) (PrincipalOpenRing k t G) :=
    IsLocalization.finiteType_of_monoid_fg (Submonoid.powers G) _
  Algebra.FiniteType.trans (R := k) (S := MvPolynomial (Fin t) k) (A := PrincipalOpenRing k t G)
    inferInstance inferInstance

/-- The principal open ring `k[x₁,…,x_t][1/G]` is Noetherian (a localization of a polynomial ring). -/
instance : IsNoetherianRing (PrincipalOpenRing k t G) :=
  IsLocalization.isNoetherianRing (Submonoid.powers G) _ inferInstance

variable {k t G}

/-- For `G ≠ 0` the principal open ring `k[x₁,…,x_t][1/G]` is a domain. -/
theorem PrincipalOpenRing.isDomain (hG : G ≠ 0) : IsDomain (PrincipalOpenRing k t G) :=
  IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hG)

/-- The spectrum of the principal open ring is a Noetherian topological space. -/
instance : IsNoetherian (Spec (.of (PrincipalOpenRing k t G))) := inferInstance

/-- For `G ≠ 0`, `Spec k[x₁,…,x_t][1/G]` is irreducible. -/
theorem PrincipalOpenRing.irreducibleSpace (hG : G ≠ 0) :
    IrreducibleSpace (Spec (.of (PrincipalOpenRing k t G))) := by
  have := PrincipalOpenRing.isDomain hG
  infer_instance

/-- For `G ≠ 0`, `Spec k[x₁,…,x_t][1/G]` is connected. -/
theorem PrincipalOpenRing.connectedSpace (hG : G ≠ 0) :
    ConnectedSpace (Spec (.of (PrincipalOpenRing k t G))) := by
  have := PrincipalOpenRing.irreducibleSpace hG
  infer_instance

/-- `Spec k[x₁,…,x_t][1/G]` as an object of a big étale site `B` containing it. -/
noncomputable abbrev principalOpenAffineSpace (B : BigEtaleSite.{u})
    (hX : B.Contains (Spec (.of (PrincipalOpenRing k t G)))) : B.Scheme :=
  B.obj _ hX

end PrincipalOpen

end ChowlaDraft
