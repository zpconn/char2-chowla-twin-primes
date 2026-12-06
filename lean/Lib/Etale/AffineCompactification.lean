/-
Adapted from AxiomMath/LeanEval-solutions (`stacks/LeanEval/Chowla/ChowlaDraft/Etale/`),
licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib
public import StacksFrontier.AlgebraicGeometry.NagataCompactification.Basic
public import Lib.Etale.AffineInstances

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# A compactification of a principal open of affine space

For a field `k` and `G : k[x₁,…,x_t]`, the structure morphism `Spec k[x₁,…,x_t][1/G] ⟶ Spec k`
is of finite type between affine schemes, hence separated and quasi-compact, so Nagata's
compactification theorem (`hasCompactification_of_compactSpace_quasiSeparatedSpace`, from the
`Stacks` library) provides a `CompactificationOf`.  This is the input `j` of
`LAdicSheaf.traceFormula` and `LAdicSheaf.weightBound`.  The pattern follows
`ChowlaDraft.Etale.KummerSheaf`.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace ChowlaDraft

section General

variable (k : Type u) [Field k] (A : Type u) [CommRing A] [Algebra k A] [Algebra.FiniteType k A]

/-- A compactification of `Spec A ⟶ Spec k` for a finite type `k`-algebra `A`. -/
noncomputable def specCompactification : CompactificationOf (Over.mk (specStructureMap k A)) :=
  (hasCompactification_of_compactSpace_quasiSeparatedSpace (specStructureMap k A)).choose

end General

section PrincipalOpen

variable (k : Type u) [Field k] (t : ℕ) (G : MvPolynomial (Fin t) k)

/-- A compactification of `Spec k[x₁,…,x_t][1/G] ⟶ Spec k`. -/
noncomputable def principalOpenCompactification :
    CompactificationOf (Over.mk (specStructureMap k (PrincipalOpenRing k t G))) :=
  specCompactification k (PrincipalOpenRing k t G)

end PrincipalOpen

end ChowlaDraft
