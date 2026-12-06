/-
Adapted from AxiomMath/LeanEval-solutions (`stacks/LeanEval/Chowla/ChowlaDraft/Etale/`),
licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib
public import StacksFrontier.Homology.DerivedCategory.InverseSystem.PerfectTowerSystem
public import StacksFrontier.Homology.Perfect.BalancedDerivedTensor
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricLAdicTowerSystem
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricLAdicTorsionFree
public import StacksFrontier.Homology.DerivedCategory.InverseSystem.PerfectTowerReduction
public import Lib.Etale.PerfectTowerEuler

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# From mod-ℓ cohomology to ℓ-adic cohomology

Algebraic core (this part): let `M` be a finitely generated `ℤ_[ℓ]`-module and
`φ : M →ₛₗ[σ] H` a semilinear map to a finite-dimensional vector space over a field `k`
receiving `ℤ_[ℓ]` surjectively, with `ker φ ⊆ ℓ M`. Then `dim_{ℚ_ℓ} (ℚ_ℓ ⊗ M) ≤ dim_k H`,
and `φ = 0` forces `M = 0`.
-/

@[expose] public section

open scoped TensorProduct Pointwise

namespace ChowlaDraft

section Algebra

variable {ℓ : ℕ} [Fact ℓ.Prime]
variable {M : Type*} [AddCommGroup M] [Module ℤ_[ℓ] M]

/-- Nakayama: if `s` together with `ℓ M` generates `M`, then `s` generates `M`. -/
lemma span_eq_top_of_sup_ell_smul [Module.Finite ℤ_[ℓ] M] (s : Set M)
    (h : Submodule.span ℤ_[ℓ] s ⊔ ((ℓ : ℤ_[ℓ]) • (⊤ : Submodule ℤ_[ℓ] M)) = ⊤) :
    Submodule.span ℤ_[ℓ] s = ⊤ := by
  rw [← IsLocalRing.map_mkQ_eq_top, Submodule.map_mkQ_eq_top]
  have : (IsLocalRing.maximalIdeal ℤ_[ℓ]) • (⊤ : Submodule ℤ_[ℓ] M) =
      (ℓ : ℤ_[ℓ]) • (⊤ : Submodule ℤ_[ℓ] M) := by
    rw [PadicInt.maximalIdeal_eq_span_p, Submodule.ideal_span_singleton_smul]
  rw [this, sup_comm]; exact h

/-- The rationalisation of a module spanned by `b` is spanned by the `1 ⊗ b k`. -/
lemma span_rat_eq_top_of_span_eq_top {ι : Type*} (b : ι → M)
    (h : Submodule.span ℤ_[ℓ] (Set.range b) = ⊤) :
    Submodule.span ℚ_[ℓ] (Set.range fun k => (1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] b k) = ⊤ := by
  rw [eq_top_iff]
  intro x hx
  clear hx
  induction x using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | add x y hx hy => exact Submodule.add_mem _ hx hy
  | tmul q m =>
    have hm : m ∈ Submodule.span ℤ_[ℓ] (Set.range b) := by rw [h]; trivial
    induction hm using Submodule.span_induction generalizing q with
    | mem m hm =>
      obtain ⟨k, rfl⟩ := hm
      have : q ⊗ₜ[ℤ_[ℓ]] b k = q • ((1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] b k) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    | zero => simp
    | add m₁ m₂ _ _ h₁ h₂ =>
      rw [TensorProduct.tmul_add]; exact Submodule.add_mem _ (h₁ q) (h₂ q)
    | smul c m _ hm =>
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      exact hm _

/-- **Rank bound.** Let `M` be a finitely generated `ℤ_[ℓ]`-module, `k` a field receiving `ℤ_[ℓ]`
through a surjection `σ`, `H` a finite-dimensional `k`-space and `φ : M →ₛₗ[σ] H` with
`ker φ ⊆ ℓ M`. Then `dim_{ℚ_ℓ} (ℚ_ℓ ⊗ M) ≤ dim_k H`. -/
theorem finrank_rat_tensor_le [Module.Finite ℤ_[ℓ] M] {k : Type*} [Field k]
    {σ : ℤ_[ℓ] →+* k} (hσ : Function.Surjective σ)
    {H : Type*} [AddCommGroup H] [Module k H] [Module.Finite k H] (φ : M →ₛₗ[σ] H)
    (hφ : ∀ m, φ m = 0 → ∃ a, m = (ℓ : ℤ_[ℓ]) • a) :
    Module.finrank ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] M) ≤ Module.finrank k H := by
  let N : Submodule k H :=
    { carrier := Set.range φ
      add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, map_add φ a b⟩
      zero_mem' := ⟨0, map_zero φ⟩
      smul_mem' := by
        rintro c _ ⟨a, rfl⟩
        obtain ⟨c', rfl⟩ := hσ c
        exact ⟨c' • a, map_smulₛₗ φ c' a⟩ }
  let bs := Module.finBasis k N
  choose m hm using fun i => (bs i).2
  have hspan : Submodule.span ℤ_[ℓ] (Set.range m) = ⊤ := by
    apply span_eq_top_of_sup_ell_smul
    rw [eq_top_iff]
    intro x _
    have hx : (⟨φ x, x, rfl⟩ : N) = ∑ i, bs.repr ⟨φ x, x, rfl⟩ i • bs i := (bs.sum_repr _).symm
    choose c hc using fun i => hσ (bs.repr ⟨φ x, x, rfl⟩ i)
    have hsum : φ (∑ i, c i • m i) = φ x := by
      have h := congrArg Subtype.val hx
      rw [Submodule.coe_sum] at h
      simp only [Submodule.coe_smul] at h
      simp only [map_sum, map_smulₛₗ, hm, hc]
      exact h.symm
    obtain ⟨a, ha⟩ := hφ (x - ∑ i, c i • m i) (by rw [map_sub, hsum, sub_self])
    have : x = (∑ i, c i • m i) + (ℓ : ℤ_[ℓ]) • a := by
      rw [← ha]; abel
    rw [this]
    refine Submodule.add_mem_sup (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i, rfl⟩)) ?_
    exact Submodule.smul_mem_pointwise_smul _ _ _ trivial
  have h1 := span_rat_eq_top_of_span_eq_top m hspan
  have h3 : Module.finrank ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] M) ≤ Module.finrank k N := by
    have := finrank_range_le_card (R := ℚ_[ℓ]) (fun i => (1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] m i)
    rw [Set.finrank, h1, finrank_top] at this
    simpa using this
  exact h3.trans (Submodule.finrank_le N)

/-- If `φ` as above is zero, then `M = 0`. -/
theorem subsingleton_of_forall_eq_zero [Module.Finite ℤ_[ℓ] M] {H : Type*} [AddCommGroup H]
    [Module ℤ_[ℓ] H] (φ : M →ₗ[ℤ_[ℓ]] H) (h0 : ∀ m, φ m = 0)
    (hφ : ∀ m, φ m = 0 → ∃ a, m = (ℓ : ℤ_[ℓ]) • a) : Subsingleton M := by
  have h := span_eq_top_of_sup_ell_smul (ℓ := ℓ) (M := M) ∅ (by
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, rfl⟩ := hφ x (h0 x)
    exact Submodule.mem_sup_right (Submodule.smul_mem_pointwise_smul _ _ _ trivial))
  rw [Submodule.span_empty] at h
  refine ⟨fun a b => ?_⟩
  have ha : a ∈ (⊥ : Submodule ℤ_[ℓ] M) := by rw [h]; trivial
  have hb : b ∈ (⊥ : Submodule ℤ_[ℓ] M) := by rw [h]; trivial
  rw [Submodule.mem_bot] at ha hb
  rw [ha, hb]

end Algebra

section Tower

open CategoryTheory CategoryTheory.Limits Stacks.InverseSystem

universe v

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- The number `ℓ ^ (0 + 1)` is prime. -/
instance fact_prime_pow_zero_add_one : Fact (ℓ ^ (0 + 1)).Prime := ⟨by rw [zero_add, pow_one]; exact (Fact.out : ℓ.Prime)⟩

/-- The projection `lim S → Hⁱ(K₀)`, as a map semilinear over `ℤ_[ℓ] → ℤ/ℓ`. -/
noncomputable def levelZeroProj (T : PerfectTower.{v} ℓ) (i : ℤ) {S : ℕᵒᵖ ⥤ ModuleCat.{v} ℤ_[ℓ]}
    (e : S ≅ levelCohomologySystem T i) :
    (limit S : ModuleCat.{v} ℤ_[ℓ]) →ₛₗ[PadicInt.toZModPow (p := ℓ) (0 + 1)]
      levelCohomology T i 0 where
  toFun a := (e.hom.app (Opposite.op 0)).hom ((limit.π S (Opposite.op 0)).hom a)
  map_add' a b := by rw [map_add, map_add]; rfl
  map_smul' c a := by
    simp only [map_smul]
    rfl

/-- The reduction map `ℤ_[ℓ] → ℤ/ℓⁿ` is surjective. -/
lemma toZModPow_surjective' (n : ℕ) : Function.Surjective (PadicInt.toZModPow (p := ℓ) n) := by
  haveI : NeZero (ℓ ^ n) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  intro x
  exact ⟨(x.val : ℤ_[ℓ]), by simp⟩

/-- The level-zero cohomology `Hⁱ(K₀)` of a perfect tower is a finite `ℤ/ℓ`-module. -/
instance finite_levelCohomology_zero (T : PerfectTower.{v} ℓ) (i : ℤ) :
    Module.Finite (ZMod (ℓ ^ (0 + 1))) (levelCohomology T i 0) :=
  ((StacksDraft.Perfect.isPerfect_iff_hasFiniteTorDimension_balancedDerivedTensoring
    (ZMod (ℓ ^ (0 + 1))) (T.obj 0)).1 (T.isPerfect 0)).2 i

/-- If the level-zero projection of an element of the limit `lim S ≅ lim Hⁱ(Kₙ)` vanishes, the element is divisible by `ℓ`. -/
theorem levelZeroProj_ker (T : PerfectTower.{v} ℓ) (i : ℤ) {S : ℕᵒᵖ ⥤ ModuleCat.{v} ℤ_[ℓ]}
    (e : S ≅ levelCohomologySystem T i) (a : (limit S : ModuleCat.{v} ℤ_[ℓ]))
    (ha : levelZeroProj T i e a = 0) : ∃ a', a = (ℓ : ℤ_[ℓ]) • a' := by
  obtain ⟨c, hc⟩ := exists_eq_pow_smul_of_limit_π_eq_zero_and_pow_smul_mem_range T i e
  have h : (limit.π S (Opposite.op 0)).hom a = 0 := by
    have : (e.app (Opposite.op 0)).toLinearEquiv ((limit.π S (Opposite.op 0)).hom a) = 0 := ha
    exact (map_eq_zero_iff _ (e.app (Opposite.op 0)).toLinearEquiv.injective).1 this
  obtain ⟨a', ha'⟩ := (hc 0).1 a h
  exact ⟨a', by rw [ha', zero_add, pow_one, Nat.cast_smul_eq_nsmul]⟩

/-- **Mod-ℓ bound for a perfect tower.** If `S ≅ (n ↦ Hⁱ(Kₙ))`, then
`dim_{ℚ_ℓ} (ℚ_ℓ ⊗ lim S) ≤ dim_{ℤ/ℓ} Hⁱ(K₀)`. -/
theorem finrank_rational_limit_le (T : PerfectTower.{v} ℓ) (i : ℤ)
    {S : ℕᵒᵖ ⥤ ModuleCat.{v} ℤ_[ℓ]} (e : S ≅ levelCohomologySystem T i) :
    Module.finrank ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] (limit S : ModuleCat.{v} ℤ_[ℓ])) ≤
      Module.finrank (ZMod (ℓ ^ (0 + 1))) (levelCohomology T i 0) := by
  have := finite_limit_of_iso T i e
  exact finrank_rat_tensor_le (toZModPow_surjective' (0 + 1)) (levelZeroProj T i e)
    (levelZeroProj_ker T i e)

/-- **Vanishing transport for a perfect tower.** If `Hⁱ(K₀) = 0` then `ℚ_ℓ ⊗ lim S = 0`. -/
theorem subsingleton_rational_limit_of_subsingleton (T : PerfectTower.{v} ℓ) (i : ℤ)
    {S : ℕᵒᵖ ⥤ ModuleCat.{v} ℤ_[ℓ]} (e : S ≅ levelCohomologySystem T i)
    (h : Subsingleton (levelCohomology T i 0)) :
    Subsingleton (ℚ_[ℓ] ⊗[ℤ_[ℓ]] (limit S : ModuleCat.{v} ℤ_[ℓ])) := by
  have := finite_limit_of_iso T i e
  have hs : Subsingleton (limit S : ModuleCat.{v} ℤ_[ℓ]) := by
    exact subsingleton_of_forall_eq_zero (ℓ := ℓ)
      ((e.hom.app (Opposite.op 0)).hom ∘ₗ (limit.π S (Opposite.op 0)).hom : _ →ₗ[ℤ_[ℓ]]
        levelCohomology T i 0) (fun m => Subsingleton.elim _ _)
      (fun m hm => levelZeroProj_ker T i e m hm)
  infer_instance

/-- **Euler characteristic of a perfect tower** (sub-lemma): the `ℓ`-adic trace of the
identity of the tower is the integer `∑ (-1)ⁱ dim_{ℤ/ℓ} Hⁱ(K₀)`. (Mathematically: the traces at all
levels are `χ(Kₙ ⊗ᴸ 𝔽_ℓ) = χ(K₀)`, an integer independent of `n`, by the Euler characteristic of the
derived fibres `finsum_negOnePow_fibreBetti_eq_rankAtStalk` and `Kₙ ⊗ᴸ ℤ/ℓⁿ ≅ Kₙ₋₁`.) -/
theorem padicTrace_withIdEndo (T : PerfectTower.{v} ℓ) :
    (padicTrace T.withIdEndo : ℤ_[ℓ]) =
      ((∑ᶠ i : ℤ, (if Even i then (1 : ℤ) else -1) *
        (Module.finrank (ZMod (ℓ ^ (0 + 1))) (levelCohomology T i 0) : ℤ) : ℤ) : ℤ_[ℓ]) := by
  obtain ⟨N, hN, hNe⟩ := exists_traceAtLevel_withIdEndo T
  have hχ : N = ∑ᶠ i : ℤ, (if Even i then (1 : ℤ) else -1) *
      (Module.finrank (ZMod (ℓ ^ (0 + 1))) (levelCohomology T i 0) : ℤ) := by
    rw [hNe]
    refine finsum_congr fun i => ?_
    haveI : Module.Free (ZMod (ℓ ^ (0 + 1))) (levelCohomology T i 0) :=
      Module.Free.of_divisionRing _ _
    rw [cardVal_eq_of_free 0 (levelCohomology T i 0)]
    simp [sgn]
  rw [← hχ]
  refine PadicInt.ext_of_toZModPow.mp fun n => ?_
  cases n with
  | zero =>
    haveI : Subsingleton (ZMod (ℓ ^ 0)) := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim _ _
  | succ n =>
    rw [toZModPow_padicTrace, hN n, map_intCast]

/-- **Reverse dimension bound for a perfect tower under concentration.** If `Hⁱ(K₀) = 0` for
`i ≠ n`, then `dim_{ℤ/ℓ} Hⁿ(K₀) ≤ dim_{ℚ_ℓ} (ℚ_ℓ ⊗ lim S)` (in fact equality: the Euler
characteristics of the mod `ℓ` and the `ℓ`-adic fibre agree). -/
theorem finrank_levelCohomology_zero_le_finrank_rational_limit (T : PerfectTower.{v} ℓ) (n : ℤ)
    {S : ℤ → ℕᵒᵖ ⥤ ModuleCat.{v} ℤ_[ℓ]} (e : ∀ i, S i ≅ levelCohomologySystem T i)
    (hconc : ∀ i, i ≠ n → Subsingleton (levelCohomology T i 0)) :
    Module.finrank (ZMod (ℓ ^ (0 + 1))) (levelCohomology T n 0) ≤
      Module.finrank ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] (limit (S n) : ModuleCat.{v} ℤ_[ℓ])) := by
  have hid : ∀ i, levelCohomologyEndoSystem T.withIdEndo i = 𝟙 _ := fun i => by
    ext ⟨m⟩ x
    simp [levelCohomologyEndoₗ, levelCohomologyEndoHom, PerfectTower.withIdEndo]
    rfl
  have hT := alternating_trace_rational_limit_of_iso (ℓ := ℓ) (T := T.withIdEndo)
    (S := S) (fun i => 𝟙 _) e (fun i => by rw [hid i]; simp)
  rw [padicTrace_withIdEndo] at hT
  have hsub : ∀ i, i ≠ n → Subsingleton (ℚ_[ℓ] ⊗[ℤ_[ℓ]] (limit (S i) : ModuleCat.{v} ℤ_[ℓ])) :=
    fun i hi => subsingleton_rational_limit_of_subsingleton T i (e i) (hconc i hi)
  have h1 : ∀ i, i ≠ n →
      Module.finrank ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] (limit (S i) : ModuleCat.{v} ℤ_[ℓ])) = 0 :=
    fun i hi => by
      haveI := hsub i hi
      exact Module.finrank_zero_of_subsingleton
  have h2 : ∀ i, i ≠ n → Module.finrank (ZMod (ℓ ^ (0 + 1))) (levelCohomology T i 0) = 0 :=
    fun i hi => by
      haveI := hconc i hi
      exact Module.finrank_zero_of_subsingleton
  have hlim : ∀ i, (limMap (𝟙 (S i)) : limit (S i) ⟶ limit (S i)) = 𝟙 _ := fun i =>
    limit.hom_ext fun j => by simp
  have htr : ∀ i, LinearMap.trace ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] (limit (S i) : ModuleCat.{v} ℤ_[ℓ]))
      (LinearMap.baseChange ℚ_[ℓ] (limMap (𝟙 (S i))).hom) =
      (Module.finrank ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] (limit (S i) : ModuleCat.{v} ℤ_[ℓ])) : ℚ_[ℓ]) :=
    fun i => by
      haveI := finite_rational_limit_of_iso T i (e i)
      haveI : Module.Free ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] (limit (S i) : ModuleCat.{v} ℤ_[ℓ])) :=
        Module.Free.of_divisionRing _ _
      rw [hlim i, ModuleCat.hom_id, LinearMap.baseChange_id]
      exact LinearMap.trace_id _ _
  simp only [htr] at hT
  rw [finsum_eq_single _ n (fun i hi => by simp [h1 i hi]),
    finsum_eq_single _ n (fun i hi => by simp [h2 i hi])] at hT
  refine le_of_eq ?_
  by_cases hE : Even n <;> simp [hE] at hT <;> (symm; exact_mod_cast hT)

end Tower

section Geometric

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
  AlgebraicGeometry.Scheme
  AlgebraicGeometry.SmallEtale Stacks.EtaleCohomology Stacks.InverseSystem

universe u

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize

variable (B : BigEtaleSite.{u}) (X : B.Scheme) (ℓ : ℕ)

variable [∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S),
  ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous
    (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))
    (SmallEtale.topology B S.1 S.property)
    (SmallEtale.topology B T.1 T.property)).IsRightAdjoint]
variable [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.1 T.property),
  HasWeakSheafify ((SmallEtale.topology B T.1 T.property).over V)
    (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
variable [∀ n : ℕ, HasWeakSheafify
  (SmallEtale.topology B X.1 X.property)
  (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
variable [IsNoetherian X.1] [Fact ℓ.Prime]

variable {k : Type u} [Field k] [Fintype k] (f : X.1 ⟶ Spec (.of k))
  [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
  (j : CompactificationOf (Over.mk f)) (kbar : Type u) [Field kbar] [Algebra k kbar]
  (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q)

/-- **The mod-ℓ compactly supported cohomology `Hⁱ_c(X_k̄, F₀)`** of the level-zero sheaf `F₀`
(a sheaf of `ℤ/ℓ`-modules) of an ℓ-adic sheaf `F`: the `i`-th cohomology of the canonical
`RΓ_c(X_k̄, F₀)` with `ZMod (ℓ ^ (0 + 1))`-coefficients, exactly the object whose perfectness
(`hP` below) the library uses for the tower of levels. -/
noncomputable def LAdicSheaf.levelZeroCompactCohomology (F : LAdicSheaf B X ℓ) (i : ℤ) :
    ModuleCat.{u + 1} (ZMod (ℓ ^ (0 + 1))) :=
  (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (ZMod (ℓ ^ (0 + 1)))) i).obj
    (DerivedCategory.Plus.ι.obj
      (compactSupportFrobeniusCohomology.{u, 0} (ZMod (ℓ ^ (0 + 1))) f j kbar
        (LAdicSheaf.levelComplex B X ℓ F 0)))

include p q hcard in
/-- **Dimension transport.** For an ℓ-adic sheaf with flat levels and perfect `RΓ_c(X_k̄, Fₙ)`
(e.g. `representationLAdicSheaf` with `ℤ_ℓ`-valued `ρ`),
`dim_{ℚ_ℓ} Hⁱ_c(X_k̄, F ⊗ ℚ_ℓ) ≤ dim_{ℤ/ℓ} Hⁱ_c(X_k̄, F₀)`. -/
theorem LAdicSheaf.finrank_rationalGeometricCompactlySupportedCohomology_le
    (F : LAdicSheaf B X ℓ) (hF : ∀ n, PowExact ℓ (n + 1) (LAdicSheaf.etaleLevel B X ℓ F n))
    (hP : ∀ n, StacksDraft.Perfect.IsPerfect (DerivedCategory.Plus.ι.obj
      (compactSupportFrobeniusCohomology.{u, 0} (ZMod (ℓ ^ (n + 1))) f j kbar
        (LAdicSheaf.levelComplex B X ℓ F n)))) (i : ℤ) :
    Module.finrank ℚ_[ℓ]
        (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j kbar F i) ≤
      Module.finrank (ZMod (ℓ ^ (0 + 1)))
        (LAdicSheaf.levelZeroCompactCohomology B X ℓ f j kbar F i) :=
  finrank_rational_limit_le (LAdicSheaf.geometricPerfectTower B X ℓ f j kbar p q hcard F hF hP) i
    (LAdicSheaf.geometricLevelCohomologySystemIso B X ℓ f j kbar p q hcard F hF hP i)

include p q hcard in
/-- **Reverse dimension bound.** If `Hⁱ_c(X_k̄, F₀) = 0` for `i ≠ n`, then
`dim_{ℤ/ℓ} Hⁿ_c(X_k̄, F₀) ≤ dim_{ℚ_ℓ} Hⁿ_c(X_k̄, F ⊗ ℚ_ℓ)` (the Euler characteristics of the
mod `ℓ` and `ℚ_ℓ` fibres of the perfect `ℤ_ℓ`-complex agree). -/
theorem LAdicSheaf.finrank_levelZeroCompactCohomology_le_finrank_rational
    (F : LAdicSheaf B X ℓ) (hF : ∀ n, PowExact ℓ (n + 1) (LAdicSheaf.etaleLevel B X ℓ F n))
    (hP : ∀ n, StacksDraft.Perfect.IsPerfect (DerivedCategory.Plus.ι.obj
      (compactSupportFrobeniusCohomology.{u, 0} (ZMod (ℓ ^ (n + 1))) f j kbar
        (LAdicSheaf.levelComplex B X ℓ F n)))) (n : ℤ)
    (hconc : ∀ i : ℤ, i ≠ n →
      Subsingleton (LAdicSheaf.levelZeroCompactCohomology B X ℓ f j kbar F i)) :
    Module.finrank (ZMod (ℓ ^ (0 + 1)))
        (LAdicSheaf.levelZeroCompactCohomology B X ℓ f j kbar F n) ≤
      Module.finrank ℚ_[ℓ]
        (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j kbar F n) :=
  finrank_levelCohomology_zero_le_finrank_rational_limit
    (LAdicSheaf.geometricPerfectTower B X ℓ f j kbar p q hcard F hF hP) n
    (fun i => LAdicSheaf.geometricLevelCohomologySystemIso B X ℓ f j kbar p q hcard F hF hP i)
    hconc

include p q hcard in
/-- **Vanishing transport.** If `Hⁱ_c(X_k̄, F₀) = 0` then `Hⁱ_c(X_k̄, F ⊗ ℚ_ℓ) = 0`. -/
theorem LAdicSheaf.isZero_rationalGeometricCompactlySupportedCohomology_of_isZero_level
    (F : LAdicSheaf B X ℓ) (hF : ∀ n, PowExact ℓ (n + 1) (LAdicSheaf.etaleLevel B X ℓ F n))
    (hP : ∀ n, StacksDraft.Perfect.IsPerfect (DerivedCategory.Plus.ι.obj
      (compactSupportFrobeniusCohomology.{u, 0} (ZMod (ℓ ^ (n + 1))) f j kbar
        (LAdicSheaf.levelComplex B X ℓ F n)))) (i : ℤ)
    (h : IsZero (LAdicSheaf.levelZeroCompactCohomology B X ℓ f j kbar F i)) :
    IsZero (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j kbar F i) := by
  have hs := ModuleCat.subsingleton_of_isZero h
  have := subsingleton_rational_limit_of_subsingleton
    (LAdicSheaf.geometricPerfectTower B X ℓ f j kbar p q hcard F hF hP) i
    (LAdicSheaf.geometricLevelCohomologySystemIso B X ℓ f j kbar p q hcard F hF hP i) hs
  exact @ModuleCat.isZero_of_subsingleton _ _ _ this

/-- The isomorphism `Hⁱ_c(X_k̄, F ⊗ ℚ_ℓ) ≅ Hⁱ_c(X_k̄, F' ⊗ ℚ_ℓ)` for the torsion-free model `F'`. -/
noncomputable def LAdicSheaf.rationalCompactCohomologyTorsionFreeModelIso (F : LAdicSheaf B X ℓ)
    (i : ℤ) :
    LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j kbar F i ≅
      LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j kbar
        (LAdicSheaf.torsionFreeModel F (LAdicSheaf.torsionBound F)) i :=
  LAdicSheaf.rationalGeometricCompactlySupportedCohomologyIsogenyIso B X ℓ f j kbar
    (LAdicSheaf.toTorsionFreeModel F (LAdicSheaf.torsionBound F))
    (LAdicSheaf.fromTorsionFreeModel F (LAdicSheaf.torsionBound F)) (LAdicSheaf.torsionBound F)
    (LAdicSheaf.toTorsionFreeModel_comp_fromTorsionFreeModel F (LAdicSheaf.torsionBound F))
    (LAdicSheaf.fromTorsionFreeModel_comp_toTorsionFreeModel F (LAdicSheaf.torsionBound F)) i

include p q hcard in
/-- **Dimension transport for an arbitrary ℓ-adic sheaf**, through its torsion-free model `F'`:
`dim_{ℚ_ℓ} Hⁱ_c(X_k̄, F ⊗ ℚ_ℓ) ≤ dim_{ℤ/ℓ} Hⁱ_c(X_k̄, F'₀)`. -/
theorem LAdicSheaf.finrank_rationalGeometricCompactlySupportedCohomology_le_torsionFreeModel
    (F : LAdicSheaf B X ℓ)
    (hP : ∀ n, StacksDraft.Perfect.IsPerfect (DerivedCategory.Plus.ι.obj
      (compactSupportFrobeniusCohomology.{u, 0} (ZMod (ℓ ^ (n + 1))) f j kbar
        (LAdicSheaf.levelComplex B X ℓ
          (LAdicSheaf.torsionFreeModel F (LAdicSheaf.torsionBound F)) n)))) (i : ℤ) :
    Module.finrank ℚ_[ℓ]
        (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j kbar F i) ≤
      Module.finrank (ZMod (ℓ ^ (0 + 1)))
        (LAdicSheaf.levelZeroCompactCohomology B X ℓ f j kbar
          (LAdicSheaf.torsionFreeModel F (LAdicSheaf.torsionBound F)) i) := by
  rw [LinearEquiv.finrank_eq
    (LAdicSheaf.rationalCompactCohomologyTorsionFreeModelIso B X ℓ f j kbar F i).toLinearEquiv]
  exact LAdicSheaf.finrank_rationalGeometricCompactlySupportedCohomology_le B X ℓ f j kbar p q
    hcard _ (LAdicSheaf.powExact_etaleLevel_torsionFreeModel B X ℓ F (le_refl _)) hP i

include p q hcard in
/-- **Vanishing transport for an arbitrary ℓ-adic sheaf**, through its torsion-free model. -/
theorem LAdicSheaf.isZero_rationalGeometricCompactlySupportedCohomology_of_isZero_level_torsionFreeModel
    (F : LAdicSheaf B X ℓ)
    (hP : ∀ n, StacksDraft.Perfect.IsPerfect (DerivedCategory.Plus.ι.obj
      (compactSupportFrobeniusCohomology.{u, 0} (ZMod (ℓ ^ (n + 1))) f j kbar
        (LAdicSheaf.levelComplex B X ℓ
          (LAdicSheaf.torsionFreeModel F (LAdicSheaf.torsionBound F)) n)))) (i : ℤ)
    (h : IsZero (LAdicSheaf.levelZeroCompactCohomology B X ℓ f j kbar
      (LAdicSheaf.torsionFreeModel F (LAdicSheaf.torsionBound F)) i)) :
    IsZero (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j kbar F i) :=
  (LAdicSheaf.rationalCompactCohomologyTorsionFreeModelIso B X ℓ f j kbar F i).isZero_iff.2
    (LAdicSheaf.isZero_rationalGeometricCompactlySupportedCohomology_of_isZero_level B X ℓ f j
      kbar p q hcard _ (LAdicSheaf.powExact_etaleLevel_torsionFreeModel B X ℓ F (le_refl _)) hP
      i h)

end Geometric

end ChowlaDraft
