/-
Adapted from AxiomMath/LeanEval-solutions (`stacks/LeanEval/Chowla/ChowlaDraft/Etale/`),
licensed under the Apache License, Version 2.0.
-/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.WeilIIWeightBound
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LAdicTraceFormulaFinal
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationSheafFrobenius
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationSheafTracePow

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# The cohomological bound for a rank-one character sum

Trace formula + Weil II give `‖ι (∑_y ρ(Frob_y))‖ ≤ ∑ᵢ dim Hⁱ_c * q^(i/2)` for a rank-one `ρ`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology

namespace ChowlaDraft

/-- The image of the trace of an endomorphism under `ι : K →+* ℂ` is bounded by `finrank * B` if
every complex root of the mapped characteristic polynomial has norm at most `B`. -/
theorem norm_map_trace_le {K : Type*} [Field K] (ι : K →+* ℂ) {V : Type*} [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (f : Module.End K V) {B : ℝ}
    (hB : ∀ z : ℂ, (f.charpoly.map ι).IsRoot z → ‖z‖ ≤ B) :
    ‖ι (LinearMap.trace K V f)‖ ≤ Module.finrank K V * B := by
  classical
  let b := Module.finBasis K V
  set M := LinearMap.toMatrix b b f with hM
  have h1 : ι (LinearMap.trace K V f) = (M.map ι).trace := by
    rw [LinearMap.trace_eq_matrix_trace K b f, ← hM]
    simp [Matrix.trace]
  have h2 : (M.map ι).charpoly = f.charpoly.map ι := by
    rw [Matrix.charpoly_map, hM, LinearMap.charpoly_toMatrix]
  have hsplit : ((M.map ι).charpoly).Splits := IsAlgClosed.splits _
  rw [h1, Matrix.trace_eq_sum_roots_charpoly_of_splits hsplit]
  have hcard : Multiset.card ((M.map ι).charpoly).roots = Module.finrank K V := by
    rw [Polynomial.splits_iff_card_roots.1 hsplit, Matrix.charpoly_natDegree_eq_dim]
    simp
  have hall : ∀ z ∈ ((M.map ι).charpoly).roots, ‖z‖ ≤ B := by
    intro z hz
    have := (Polynomial.mem_roots'.1 hz).2
    rw [h2] at this
    exact hB z this
  calc ‖((M.map ι).charpoly).roots.sum‖
      ≤ (((M.map ι).charpoly).roots.map (‖·‖)).sum := norm_multiset_sum_le _
    _ ≤ Multiset.card (((M.map ι).charpoly).roots.map (‖·‖)) • B := by
        apply Multiset.sum_le_card_nsmul
        intro r hr
        obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hr
        exact hall z hz
    _ = _ := by rw [Multiset.card_map, hcard, nsmul_eq_mul]


universe u

section Main

attribute [local instance] HasDerivedCategory.standard

variable (B : BigEtaleSite.{u}) (ℓ : ℕ) [Fact ℓ.Prime]
  [∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S),
    ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))
      (SmallEtale.topology B S.1 S.property)
      (SmallEtale.topology B T.1 T.property)).IsRightAdjoint]
  [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.1 T.property),
    HasWeakSheafify ((SmallEtale.topology B T.1 T.property).over V)
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
  [∀ (n : ℕ) (T : B.Scheme), HasWeakSheafify (SmallEtale.topology B T.1 T.property)
    (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]

/-- **The cohomological bound for a rank-one character sum.** For a continuous rank-one
`ρ` satisfying the Deligne conclusions, the sum over `k`-rational points of `ρ(Frob_y)` is bounded
by `∑ᵢ dim Hⁱ_c(X_k̄, ℱ_ρ) q^(i/2)` (trace formula + Weil II). The cohomology groups are
nonzero only for finitely many `i`, so the `finsum` is a finite sum. -/
theorem norm_sum_frobenius_le_sum_finrank
    {k : Type u} [Field k] [Fintype k] (kbar : Type u) [Field kbar] [Algebra k kbar]
    [IsAlgClosure k kbar] (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q)
    (hℓ : ℓ ≠ p) (X : B.Scheme) [IsNoetherian X.1] [ConnectedSpace X.1] (f : X.1 ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] (j : CompactificationOf (Over.mk f))
    (x : GeometricPoint X.1) (ρ : EtaleFundamentalGroup X.1 x →* GL (Fin 1) ℚ_[ℓ])
    (hρ : Continuous ρ)
    (hD : ∀ ι : ℚ_[ℓ] →+* ℂ, HasDeligneConclusions (geometricFrobeniusFamily f x) p ι ρ)
    (ι : ℚ_[ℓ] →+* ℂ) :
    ‖ι (∑ᶠ (y : closedPoints X.1) (_ : residueDegree f y.1 = 1),
        ((ρ (geometricFrobeniusFamily f x y) : GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0)‖
      ≤ ∑ᶠ i : ℤ, (Module.finrank ℚ_[ℓ] (LAdicSheaf.rationalGeometricCompactlySupportedCohomology
          B X ℓ f j kbar (LAdicSheaf.representationSheaf B X x ρ hρ) i) : ℝ) *
          ((p ^ q : ℕ) : ℝ) ^ ((i : ℝ) / 2) := by
  classical
  set F := LAdicSheaf.representationSheaf B X x ρ hρ with hF
  obtain ⟨hfin, hdeg, hTF⟩ := LAdicSheaf.traceFormula B X ℓ f j kbar p q hcard hℓ F
  have hW := (LAdicSheaf.weightBound B ℓ kbar p q hcard hℓ X f j x ρ hρ hD).1
  have hLHS : (∑ᶠ (y : closedPoints X.1) (_ : residueDegree f y.1 = 1),
        ((ρ (geometricFrobeniusFamily f x y) : GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0) =
      ∑ᶠ (y : closedPoints X.1) (_ : residueDegree f y.1 = 1), LinearMap.trace ℚ_[ℓ] _
          (LAdicSheaf.rationalStalkFrobenius B X ℓ F y.1 (finite_residueField f y.1 y.2)) := by
    refine finsum_congr fun y => finsum_congr fun _ => ?_
    have := trace_rationalStalkFrobenius_representationSheaf_pow B X x f ρ hρ y 1
    simpa [Matrix.trace_fin_one] using this.symm
  rw [hLHS, hTF]
  -- finiteness of the support
  have hT : {i : ℤ | Nontrivial
      (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j kbar F i)}.Finite := by
    by_cases h : ∃ i, Nontrivial
      (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j kbar F i)
    · obtain ⟨i0, hi0⟩ := h
      obtain ⟨_, d, hd, _⟩ := hdeg i0 hi0
      refine (Set.finite_Icc 0 (2 * (d : ℤ))).subset fun i hi => ?_
      obtain ⟨h0, d', hd', hle⟩ := hdeg i hi
      have : d' = d := by
        rw [hd] at hd'
        exact_mod_cast hd'.symm
      subst this
      exact ⟨h0, hle⟩
    · have h : ∀ i, ¬ Nontrivial
          (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j kbar F i) :=
        fun i hi => h ⟨i, hi⟩
      convert Set.finite_empty
      ext i
      simpa using h i
  have hsub : ∀ i, i ∉ hT.toFinset →
      Subsingleton (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j kbar F i) := by
    intro i hi
    rw [Set.Finite.mem_toFinset] at hi
    exact not_nontrivial_iff_subsingleton.1 hi
  have hsupp1 : Function.support (fun i : ℤ => (if Even i then (1 : ℚ_[ℓ]) else -1) *
      LinearMap.trace ℚ_[ℓ]
        (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j kbar F i)
        (LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B X ℓ f j kbar p q hcard F
          i).hom) ⊆ ↑hT.toFinset := by
    intro i hi
    by_contra hn
    apply hi
    haveI := hsub i hn
    simp [Subsingleton.elim (LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B X ℓ f j
      kbar p q hcard F i).hom 0]
  have hsupp2 : Function.support (fun i : ℤ => (Module.finrank ℚ_[ℓ]
      (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j kbar F i) : ℝ) *
          ((p ^ q : ℕ) : ℝ) ^ ((i : ℝ) / 2)) ⊆ ↑hT.toFinset := by
    intro i hi
    by_contra hn
    apply hi
    haveI := hsub i hn
    simp [Module.finrank_zero_of_subsingleton]
  rw [finsum_eq_sum_of_support_subset _ hsupp1, finsum_eq_sum_of_support_subset _ hsupp2,
    map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  haveI := hfin i
  have hq1 : (1 : ℝ) ≤ ((p ^ q : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have hbound : ‖ι (LinearMap.trace ℚ_[ℓ]
        (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j kbar F i)
        (LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B X ℓ f j kbar p q hcard F
          i).hom)‖ ≤ Module.finrank ℚ_[ℓ]
        (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j kbar F i) *
          ((p ^ q : ℕ) : ℝ) ^ ((i : ℝ) / 2) := by
    refine norm_map_trace_le ι _ fun z hz => ?_
    obtain ⟨w, hw, hwz⟩ := hW i ι z hz
    rw [hwz.norm_eq]
    exact Real.rpow_le_rpow_of_exponent_le hq1
      (by linarith [show (w : ℝ) ≤ i by exact_mod_cast hw])
  split_ifs
  · simpa using hbound
  · simpa using hbound

end Main

end ChowlaDraft
