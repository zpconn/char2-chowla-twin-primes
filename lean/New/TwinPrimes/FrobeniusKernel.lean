import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Degree.CardPowDegree
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Statements

/-!
# Frobenius–semilinear kernel bounds and characteristic-2 Wronskian surjectivity

This file develops two self-contained algebraic tools over finite fields of characteristic `2`:

1. **Frobenius–semilinear kernel bound** (`card_ker_linear_add_semilinear_le`,
   `card_ker_linear_add_frob_semilinear_le`, `card_ker_linear_add_frobInv_semilinear_le`):
   For a finite field `F` of characteristic `2`, an automorphism `σ : F ≃+* F` with fixed field
   `𝔽₂` (including both `frobeniusEquiv F 2` and its inverse `(frobeniusEquiv F 2).symm`), an
   `F`-linear map `T₁ : V →ₗ[F] W`, and a `σ`-semilinear map `T₂ : V →ₛₗ[σ.toRingHom] W` between
   finite-dimensional `F`-vector spaces,
   `Nat.card {v : V // T₁ v + T₂ v = 0} ≤ |F|^(finrank (ker T₁)) * 2^(finrank (range T₁))`.

2. **Characteristic-2 polynomial square roots, Wronskian identities, and Ensemble A surjectivity**:
   * `polySqrt`, `wronskian`, `wronskianSqrt`, with `(wronskianSqrt M f) ^ 2 = wronskian M f`;
   * `wronskianSqrt_cross_identity`:
     `a * b + h = c * d → b * wronskianSqrt d a + d * wronskianSqrt b c = polySqrt ((b * d * h)')`;
   * `wronskian_factor_sq` and `derivative_mul_mod_eq_sq`: factoring out squares from `d` and
     the congruence `d_til ∣ d_til' * a - (wronskianSqrt d_til a) ^ 2`;
   * `card_fiber_wronskianSqrt` (and `card_fiber_wronskianSqrt_odd`,
     `card_fiber_wronskianSqrt_even`): exact linear surjectivity and uniform fiber counts for
     `f ↦ wronskianSqrt M f` on `monicOfDegree F n` when `M` is monic squarefree of degree
     `dM ≤ n`.
-/

set_option autoImplicit false

namespace ChowlaAndTwinPrimeOverFqT

open scoped Polynomial

/-! ## §1. Frobenius–semilinear kernel theorem -/

section FrobeniusKernel

/-- In a field of characteristic `2`, the fixed points of the Frobenius automorphism
`frobeniusEquiv F 2` are `0` and `1`. -/
theorem frobeniusEquiv_fixed_eq_zero_or_one
    {F : Type*} [Field F] [Finite F] [CharP F 2]
    (c : F) (hc : frobeniusEquiv F 2 c = c) : c = 0 ∨ c = 1 := by
  rw [frobeniusEquiv_apply, frobenius_def] at hc
  have hmul : c * (c - 1) = 0 := by
    calc c * (c - 1) = c ^ 2 - c := by ring
      _ = 0 := sub_eq_zero.mpr hc
  rcases mul_eq_zero.mp hmul with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

/-- In a finite field of characteristic `2`, the fixed points of the inverse Frobenius automorphism
`(frobeniusEquiv F 2).symm` are `0` and `1`. -/
theorem frobeniusEquiv_symm_fixed_eq_zero_or_one
    {F : Type*} [Field F] [Finite F] [CharP F 2]
    (c : F) (hc : (frobeniusEquiv F 2).symm c = c) : c = 0 ∨ c = 1 := by
  have hc' : frobeniusEquiv F 2 c = c := by
    have h := congrArg (frobeniusEquiv F 2) hc
    rw [(frobeniusEquiv F 2).apply_symm_apply] at h
    exact h.symm
  exact frobeniusEquiv_fixed_eq_zero_or_one c hc'

/-- **Injective case of the Frobenius–semilinear kernel bound:**
if `T₁ : U →ₗ[F] W` is injective and `T₂ : U →ₛₗ[σ.toRingHom] W` is `σ`-semilinear for an
automorphism `σ` of `F` with fixed field `{0, 1}`, then
`Nat.card {u : U // T₁ u + T₂ u = 0} ≤ 2 ^ Module.finrank F U`. -/
theorem card_ker_linear_add_semilinear_le_of_injective
    {F : Type*} [Field F] [Fintype F] [CharP F 2]
    {σ : F ≃+* F} (hσ : ∀ c : F, σ c = c → c = 0 ∨ c = 1)
    {U W : Type*} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    [AddCommGroup W] [Module F W]
    (T₁ : U →ₗ[F] W) (hT₁ : Function.Injective T₁) (T₂ : U →ₛₗ[σ.toRingHom] W) :
    Nat.card {u : U // T₁ u + T₂ u = 0} ≤ 2 ^ (Module.finrank F U) := by
  classical
  -- Package the kernel as an `AddSubgroup U` so it carries a clean `ZMod 2`-vector space structure.
  let φ : U →+ W := T₁.toAddMonoidHom + T₂.toAddMonoidHom
  let U₀ : AddSubgroup U := φ.ker
  have hmemU₀ : ∀ u : U, u ∈ U₀ ↔ T₁ u + T₂ u = 0 := fun _ ↦ Iff.rfl
  have hcard_eq : Nat.card {u : U // T₁ u + T₂ u = 0} = Nat.card U₀ := by
    refine Nat.card_congr ⟨fun x ↦ ⟨x.1, (hmemU₀ x.1).mpr x.2⟩,
      fun x ↦ ⟨x.1, (hmemU₀ x.1).mp x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [hcard_eq]
  -- `U` is finite because it is finite-dimensional over the finite field `F`.
  have hU_card_ne : Nat.card U ≠ 0 := by
    rw [Module.natCard_eq_pow_finrank (K := F) (V := U)]
    exact pow_ne_zero _ Nat.card_pos.ne'
  have : Finite U := Nat.finite_of_card_ne_zero hU_card_ne
  -- Every element of `U` (hence `U₀`) has order dividing `2` since `CharP F 2`.
  have hadd_self : ∀ x : U₀, x + x = 0 := by
    intro x
    apply Subtype.ext
    change (x : U) + (x : U) = 0
    have h2 : (1 : F) + 1 = 0 := CharTwo.add_self_eq_zero (1 : F)
    calc (x : U) + (x : U) = (1 : F) • (x : U) + (1 : F) • (x : U) := by simp
      _ = ((1 : F) + 1) • (x : U) := (add_smul (1 : F) 1 (x : U)).symm
      _ = 0 := by rw [h2, zero_smul]
  -- Equip `U₀` with its natural `ZMod 2`-module structure.
  have hZ2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  let : Module (ZMod 2) U₀ :=
    { smul := fun a x ↦ if a = 0 then 0 else x
      one_smul := fun x ↦ by
        change (if (1 : ZMod 2) = 0 then 0 else x) = x
        simp [h10]
      mul_smul := fun a b x ↦ by
        change (if a * b = 0 then 0 else x) = if a = 0 then 0 else if b = 0 then 0 else x
        rcases hZ2 a with rfl | rfl <;> rcases hZ2 b with rfl | rfl <;> simp
      smul_zero := fun a ↦ by
        change (if a = 0 then (0 : U₀) else 0) = 0
        rcases hZ2 a with rfl | rfl <;> simp
      smul_add := fun a x y ↦ by
        change (if a = 0 then 0 else x + y) = (if a = 0 then 0 else x) + (if a = 0 then 0 else y)
        rcases hZ2 a with rfl | rfl <;> simp
      add_smul := fun a b x ↦ by
        change (if a + b = 0 then 0 else x) = (if a = 0 then 0 else x) + (if b = 0 then 0 else x)
        rcases hZ2 a with rfl | rfl <;> rcases hZ2 b with rfl | rfl <;> simp [h11, hadd_self]
      zero_smul := fun x ↦ by
        change (if (0 : ZMod 2) = 0 then 0 else x) = 0
        simp }
  have : Module.Finite (ZMod 2) U₀ := Module.Finite.of_finite
  set m : ℕ := Module.finrank (ZMod 2) U₀
  have hcardU₀ : Nat.card U₀ = 2 ^ m := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := U₀)]
    simp [m]
  rw [hcardU₀]
  refine Nat.pow_le_pow_right (by decide : 1 ≤ 2) ?_
  -- Take a `ZMod 2`-basis `b` of `U₀`; its image `v : Fin m → U` is `F`-linearly independent.
  let b : Module.Basis (Fin m) (ZMod 2) U₀ := Module.finBasis (ZMod 2) U₀
  let v : Fin m → U := fun i ↦ (b i : U)
  have hno_rel : ∀ k : ℕ, ∀ (s : Finset (Fin m)), s.card = k → s.Nonempty →
      ∀ (g : Fin m → F), (∀ i ∈ s, g i ≠ 0) → ∑ i ∈ s, g i • v i = 0 → False := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro s hs hne g hg hsum
      obtain ⟨i₀, hi₀⟩ := hne
      have hgi₀ : g i₀ ≠ 0 := hg i₀ hi₀
      let c : Fin m → F := fun i ↦ (g i₀)⁻¹ * g i
      have hci₀ : c i₀ = 1 := inv_mul_cancel₀ hgi₀
      have hc_ne : ∀ i ∈ s, c i ≠ 0 := fun i hi ↦ mul_ne_zero (inv_ne_zero hgi₀) (hg i hi)
      have hsum_c : ∑ i ∈ s, c i • v i = 0 := by
        have h := congrArg ((g i₀)⁻¹ • ·) hsum
        rw [smul_zero, Finset.smul_sum] at h
        refine (Finset.sum_congr rfl fun i _ ↦ ?_).symm.trans h
        exact (mul_smul (g i₀)⁻¹ (g i) (v i)).symm
      -- Apply `T₁` and `T₂` to `∑ c i • v i = 0`.
      have hT₁_sum : ∑ i ∈ s, c i • T₁ (v i) = 0 := by
        have h := congrArg T₁ hsum_c
        rwa [map_zero, map_sum, Finset.sum_congr rfl fun i _ ↦ map_smul T₁ (c i) (v i)] at h
      have hT₂_sum : ∑ i ∈ s, σ (c i) • T₁ (v i) = 0 := by
        have h := congrArg T₂ hsum_c
        rw [map_zero, map_sum] at h
        have hEq : ∑ i ∈ s, T₂ (c i • v i) = - ∑ i ∈ s, σ (c i) • T₁ (v i) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smulₛₗ]
          have hvi : T₁ (v i) + T₂ (v i) = 0 := (hmemU₀ (v i)).mp (b i).2
          have hT₂_eq : T₂ (v i) = - T₁ (v i) := eq_neg_of_add_eq_zero_right hvi
          rw [hT₂_eq, smul_neg]
          rfl
        rw [hEq, neg_eq_zero] at h
        exact h
      -- Subtracting and using injectivity of `T₁` yields a strictly shorter relation.
      let d : Fin m → F := fun i ↦ c i - σ (c i)
      have hT₁_diff : T₁ (∑ i ∈ s, d i • v i) = 0 := by
        rw [map_sum]
        calc ∑ i ∈ s, T₁ (d i • v i)
            = ∑ i ∈ s, (c i • T₁ (v i) - σ (c i) • T₁ (v i)) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [map_smul, sub_smul]
          _ = (∑ i ∈ s, c i • T₁ (v i)) - (∑ i ∈ s, σ (c i) • T₁ (v i)) :=
              Finset.sum_sub_distrib _ _
          _ = 0 := by rw [hT₁_sum, hT₂_sum, sub_self]
      have hsum_d : ∑ i ∈ s, d i • v i = 0 := hT₁ (by rwa [map_zero])
      let s' : Finset (Fin m) := s.filter (fun i ↦ d i ≠ 0)
      have hdi₀ : d i₀ = 0 := by simp [d, hci₀]
      have hs'_ssub : s' ⊂ s := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
        intro heq
        have : i₀ ∈ s' := heq ▸ hi₀
        exact (Finset.mem_filter.mp this).2 hdi₀
      have hsum_s' : ∑ i ∈ s', d i • v i = 0 := by
        rw [← hsum_d]
        refine Finset.sum_subset (Finset.filter_subset _ _) ?_
        intro i hi hnot
        have hdi : d i = 0 := by
          by_contra hne'
          exact hnot (Finset.mem_filter.mpr ⟨hi, hne'⟩)
        rw [hdi, zero_smul]
      have hs'_empty : s' = ∅ := by
        by_contra hne'
        exact ih s'.card (hs ▸ Finset.card_lt_card hs'_ssub) s' rfl
          (Finset.nonempty_iff_ne_empty.mpr hne') d (fun i hi ↦ (Finset.mem_filter.mp hi).2)
          hsum_s'
      -- Hence every `c i` is fixed by `σ`, so `c i = 1` for all `i ∈ s`.
      have hc_eq_one : ∀ i ∈ s, c i = 1 := by
        intro i hi
        have hdi : d i = 0 := by
          by_contra hne'
          have : i ∈ s' := Finset.mem_filter.mpr ⟨hi, hne'⟩
          rw [hs'_empty] at this
          exact Finset.notMem_empty i this
        have hfix : σ (c i) = c i := (sub_eq_zero.mp hdi).symm
        rcases hσ (c i) hfix with h0 | h1
        · exact False.elim (hc_ne i hi h0)
        · exact h1
      -- Contradict `ZMod 2`-linear independence of `b`.
      have hsum_v : ∑ i ∈ s, v i = 0 := by
        rw [← hsum_c]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [hc_eq_one i hi, one_smul]
      have hsum_b : ∑ i ∈ s, (1 : ZMod 2) • b i = 0 := by
        apply Subtype.ext
        simpa [v] using hsum_v
      have h10 : (1 : ZMod 2) = 0 :=
        (linearIndependent_iff'.mp b.linearIndependent) s (fun _ ↦ (1 : ZMod 2)) hsum_b i₀ hi₀
      exact one_ne_zero h10
  have hv_indep : LinearIndependent F v := by
    rw [linearIndependent_iff']
    intro s g hsum i hi
    by_contra hgi
    let s' : Finset (Fin m) := s.filter (fun j ↦ g j ≠ 0)
    have his' : i ∈ s' := Finset.mem_filter.mpr ⟨hi, hgi⟩
    have hsum' : ∑ j ∈ s', g j • v j = 0 := by
      rw [← hsum]
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro j hj hnot
      have hgj : g j = 0 := by
        by_contra hne'
        exact hnot (Finset.mem_filter.mpr ⟨hj, hne'⟩)
      rw [hgj, zero_smul]
    exact hno_rel s'.card s' rfl ⟨i, his'⟩ g (fun j hj ↦ (Finset.mem_filter.mp hj).2) hsum'
  have hle := hv_indep.fintype_card_le_finrank
  simpa using hle

/-- **Frobenius–semilinear kernel theorem:**
for a finite field `F` of characteristic `2`, an automorphism `σ : F ≃+* F` with fixed field
`{0, 1}`, an `F`-linear map `T₁ : V →ₗ[F] W`, and a `σ`-semilinear map `T₂ : V →ₛₗ[σ.toRingHom] W`,
the kernel of `T₁ + T₂` has cardinality at most
`|F| ^ finrank (ker T₁) * 2 ^ finrank (range T₁)`. -/
theorem card_ker_linear_add_semilinear_le
    {F : Type*} [Field F] [Fintype F] [CharP F 2]
    {σ : F ≃+* F} (hσ : ∀ c : F, σ c = c → c = 0 ∨ c = 1)
    {V W : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (T₁ : V →ₗ[F] W) (T₂ : V →ₛₗ[σ.toRingHom] W) :
    Nat.card {v : V // T₁ v + T₂ v = 0} ≤
      (Fintype.card F) ^ (Module.finrank F (LinearMap.ker T₁)) *
        2 ^ (Module.finrank F (LinearMap.range T₁)) := by
  classical
  set K : Submodule F V := LinearMap.ker T₁
  obtain ⟨U, hKU⟩ := Submodule.exists_isCompl K
  let e : (↥K × ↥U) ≃ V := (Submodule.prodEquivOfIsCompl K U hKU).toEquiv
  have he_apply : ∀ (k : K) (u : U), e (k, u) = (k : V) + (u : V) := fun _ _ ↦ rfl
  -- Decompose `{v // T₁ v + T₂ v = 0}` into fibers over `k : K`.
  have hV_fin : Finite V := by
    refine Nat.finite_of_card_ne_zero ?_
    rw [Module.natCard_eq_pow_finrank (K := F) (V := V)]
    exact pow_ne_zero _ Nat.card_pos.ne'
  have : Fintype K := Fintype.ofFinite K
  let fiber : K → Type _ := fun k ↦ {u : U // T₁ (u : V) + T₂ (u : V) = - T₂ (k : V)}
  have hEquiv : {v : V // T₁ v + T₂ v = 0} ≃ Σ k : K, fiber k :=
    { toFun := fun ⟨v, hv⟩ ↦
        ⟨(e.symm v).1, ⟨(e.symm v).2, by
          have hv' : v = ((e.symm v).1 : V) + ((e.symm v).2 : V) := by
            simpa [he_apply] using (e.apply_symm_apply v).symm
          have hk0 : T₁ ((e.symm v).1 : V) = 0 := (e.symm v).1.2
          rw [hv', map_add, map_add, hk0, zero_add] at hv
          refine eq_neg_of_add_eq_zero_left ?_
          calc (T₁ ((e.symm v).2 : V) + T₂ ((e.symm v).2 : V)) + T₂ ((e.symm v).1 : V)
              = T₁ ((e.symm v).2 : V) + (T₂ ((e.symm v).1 : V) + T₂ ((e.symm v).2 : V)) := by abel
            _ = 0 := hv⟩⟩
      invFun := fun ⟨k, ⟨u, hu⟩⟩ ↦
        ⟨e (k, u), by
          have hk0 : T₁ (k : V) = 0 := k.2
          rw [he_apply, map_add, map_add, hk0, zero_add]
          calc T₁ (u : V) + (T₂ (k : V) + T₂ (u : V))
              = (T₁ (u : V) + T₂ (u : V)) + T₂ (k : V) := by abel
            _ = - T₂ (k : V) + T₂ (k : V) := by rw [hu]
            _ = 0 := neg_add_cancel _⟩
      left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (e.apply_symm_apply v)
      right_inv := fun ⟨k, ⟨u, _⟩⟩ ↦ by
        dsimp only
        generalize_proofs hp
        revert hp
        rw [e.symm_apply_apply]
        intro _
        rfl }
  -- Restrict `T₁` and `T₂` to `U`, where `T₁` is injective.
  let T₁U : U →ₗ[F] W := T₁.comp U.subtype
  let T₂U : U →ₛₗ[σ.toRingHom] W :=
    { toFun := fun u ↦ T₂ (u : V)
      map_add' := fun x y ↦ map_add T₂ (x : V) (y : V)
      map_smul' := fun c x ↦ map_smulₛₗ T₂ c (x : V) }
  have hT₁U_inj : Function.Injective T₁U := by
    intro u₁ u₂ h
    have hker : ((u₁ - u₂ : U) : V) ∈ K := by
      change T₁ ((u₁ : V) - (u₂ : V)) = 0
      rw [map_sub, sub_eq_zero]
      exact h
    have hbot : ((u₁ - u₂ : U) : V) ∈ K ⊓ U := ⟨hker, (u₁ - u₂).2⟩
    rw [hKU.inf_eq_bot, Submodule.mem_bot] at hbot
    exact sub_eq_zero.mp (Subtype.ext hbot)
  -- Each fiber over `k : K` is either empty or a coset of `{u : U // T₁U u + T₂U u = 0}`.
  have hfiber_le : ∀ k : K, Nat.card (fiber k) ≤ Nat.card {u : U // T₁U u + T₂U u = 0} := by
    intro k
    by_cases hne : Nonempty (fiber k)
    · obtain ⟨⟨u₀, hu₀⟩⟩ := hne
      have heq : fiber k ≃ {u : U // T₁U u + T₂U u = 0} :=
        { toFun := fun ⟨u, hu⟩ ↦ ⟨u - u₀, by
            change T₁ ((u : V) - (u₀ : V)) + T₂ ((u : V) - (u₀ : V)) = 0
            rw [map_sub, map_sub]
            calc T₁ (u : V) - T₁ (u₀ : V) + (T₂ (u : V) - T₂ (u₀ : V))
                = (T₁ (u : V) + T₂ (u : V)) - (T₁ (u₀ : V) + T₂ (u₀ : V)) := by abel
              _ = -T₂ (k : V) - (-T₂ (k : V)) := by rw [hu, hu₀]
              _ = 0 := sub_self _⟩
          invFun := fun ⟨d, hd⟩ ↦ ⟨d + u₀, by
            change T₁ ((d : V) + (u₀ : V)) + T₂ ((d : V) + (u₀ : V)) = - T₂ (k : V)
            have hd' : T₁ (d : V) + T₂ (d : V) = 0 := hd
            rw [map_add, map_add]
            calc T₁ (d : V) + T₁ (u₀ : V) + (T₂ (d : V) + T₂ (u₀ : V))
                = (T₁ (d : V) + T₂ (d : V)) + (T₁ (u₀ : V) + T₂ (u₀ : V)) := by abel
              _ = 0 + (- T₂ (k : V)) := by rw [hd', hu₀]
              _ = - T₂ (k : V) := zero_add _⟩
          left_inv := fun ⟨u, _⟩ ↦ Subtype.ext (sub_add_cancel u u₀)
          right_inv := fun ⟨d, _⟩ ↦ Subtype.ext (add_sub_cancel_right d u₀) }
      exact le_of_eq (Nat.card_congr heq)
    · have : IsEmpty (fiber k) := not_nonempty_iff.mp hne
      rw [Nat.card_of_isEmpty]
      exact Nat.zero_le _
  -- Sum the fiber bounds over `k : K`.
  have hsum_le : Nat.card {v : V // T₁ v + T₂ v = 0} ≤
      Nat.card K * Nat.card {u : U // T₁U u + T₂U u = 0} := by
    rw [Nat.card_congr hEquiv, Nat.card_sigma]
    calc ∑ k : K, Nat.card (fiber k)
        ≤ ∑ _k : K, Nat.card {u : U // T₁U u + T₂U u = 0} :=
          Finset.sum_le_sum fun k _ ↦ hfiber_le k
      _ = Fintype.card K * Nat.card {u : U // T₁U u + T₂U u = 0} := by simp
      _ = Nat.card K * Nat.card {u : U // T₁U u + T₂U u = 0} := by
            rw [Nat.card_eq_fintype_card (α := K)]
  have hU_bound : Nat.card {u : U // T₁U u + T₂U u = 0} ≤ 2 ^ (Module.finrank F U) :=
    card_ker_linear_add_semilinear_le_of_injective hσ T₁U hT₁U_inj T₂U
  have hfinrank_U : Module.finrank F U = Module.finrank F (LinearMap.range T₁) := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hKU
    have h2 := LinearMap.finrank_range_add_finrank_ker T₁
    change Module.finrank F (LinearMap.ker T₁) + Module.finrank F U = Module.finrank F V at h1
    omega
  have hcard_K : Nat.card K = (Fintype.card F) ^ (Module.finrank F K) := by
    rw [Module.natCard_eq_pow_finrank (K := F) (V := K), Nat.card_eq_fintype_card]
  calc Nat.card {v : V // T₁ v + T₂ v = 0}
      ≤ Nat.card K * Nat.card {u : U // T₁U u + T₂U u = 0} := hsum_le
    _ ≤ Nat.card K * 2 ^ (Module.finrank F U) := Nat.mul_le_mul_left _ hU_bound
    _ = (Fintype.card F) ^ (Module.finrank F (LinearMap.ker T₁)) *
          2 ^ (Module.finrank F (LinearMap.range T₁)) := by rw [hcard_K, hfinrank_U]

/-- Affine fiber corollary of `card_ker_linear_add_semilinear_le`: for any `w : W`, the solution
set `{v : V // T₁ v + T₂ v = w}` satisfies the same upper bound. -/
theorem card_fiber_linear_add_semilinear_le
    {F : Type*} [Field F] [Fintype F] [CharP F 2]
    {σ : F ≃+* F} (hσ : ∀ c : F, σ c = c → c = 0 ∨ c = 1)
    {V W : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (T₁ : V →ₗ[F] W) (T₂ : V →ₛₗ[σ.toRingHom] W) (w : W) :
    Nat.card {v : V // T₁ v + T₂ v = w} ≤
      (Fintype.card F) ^ (Module.finrank F (LinearMap.ker T₁)) *
        2 ^ (Module.finrank F (LinearMap.range T₁)) := by
  by_cases hne : Nonempty {v : V // T₁ v + T₂ v = w}
  · obtain ⟨⟨v₀, hv₀⟩⟩ := hne
    have heq : {v : V // T₁ v + T₂ v = w} ≃ {v : V // T₁ v + T₂ v = 0} :=
      { toFun := fun ⟨v, hv⟩ ↦ ⟨v - v₀, by
          rw [map_sub, map_sub]
          calc T₁ v - T₁ v₀ + (T₂ v - T₂ v₀)
              = (T₁ v + T₂ v) - (T₁ v₀ + T₂ v₀) := by abel
            _ = w - w := by rw [hv, hv₀]
            _ = 0 := sub_self w⟩
        invFun := fun ⟨d, hd⟩ ↦ ⟨d + v₀, by
          rw [map_add, map_add]
          calc T₁ d + T₁ v₀ + (T₂ d + T₂ v₀)
              = (T₁ d + T₂ d) + (T₁ v₀ + T₂ v₀) := by abel
            _ = 0 + w := by rw [hd, hv₀]
            _ = w := zero_add w⟩
        left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (sub_add_cancel v v₀)
        right_inv := fun ⟨d, _⟩ ↦ Subtype.ext (add_sub_cancel_right d v₀) }
    rw [Nat.card_congr heq]
    exact card_ker_linear_add_semilinear_le hσ T₁ T₂
  · have : IsEmpty {v : V // T₁ v + T₂ v = w} := not_nonempty_iff.mp hne
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _

/-- Specialization of `card_ker_linear_add_semilinear_le` to the Frobenius automorphism
`frobeniusEquiv F 2 : x ↦ x ^ 2`. -/
theorem card_ker_linear_add_frob_semilinear_le
    {F : Type*} [Field F] [Fintype F] [CharP F 2]
    {V W : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (T₁ : V →ₗ[F] W) (T₂ : V →ₛₗ[(frobeniusEquiv F 2).toRingHom] W) :
    Nat.card {v : V // T₁ v + T₂ v = 0} ≤
      (Fintype.card F) ^ (Module.finrank F (LinearMap.ker T₁)) *
        2 ^ (Module.finrank F (LinearMap.range T₁)) :=
  card_ker_linear_add_semilinear_le frobeniusEquiv_fixed_eq_zero_or_one T₁ T₂

/-- Specialization of `card_ker_linear_add_semilinear_le` to the inverse Frobenius automorphism
`(frobeniusEquiv F 2).symm : x ↦ x ^ (1/2)`. -/
theorem card_ker_linear_add_frobInv_semilinear_le
    {F : Type*} [Field F] [Fintype F] [CharP F 2]
    {V W : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (T₁ : V →ₗ[F] W) (T₂ : V →ₛₗ[(frobeniusEquiv F 2).symm.toRingHom] W) :
    Nat.card {v : V // T₁ v + T₂ v = 0} ≤
      (Fintype.card F) ^ (Module.finrank F (LinearMap.ker T₁)) *
        2 ^ (Module.finrank F (LinearMap.range T₁)) :=
  card_ker_linear_add_semilinear_le frobeniusEquiv_symm_fixed_eq_zero_or_one T₁ T₂

/-- Affine fiber specialization to `frobeniusEquiv F 2`. -/
theorem card_fiber_linear_add_frob_semilinear_le
    {F : Type*} [Field F] [Fintype F] [CharP F 2]
    {V W : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (T₁ : V →ₗ[F] W) (T₂ : V →ₛₗ[(frobeniusEquiv F 2).toRingHom] W) (w : W) :
    Nat.card {v : V // T₁ v + T₂ v = w} ≤
      (Fintype.card F) ^ (Module.finrank F (LinearMap.ker T₁)) *
        2 ^ (Module.finrank F (LinearMap.range T₁)) :=
  card_fiber_linear_add_semilinear_le frobeniusEquiv_fixed_eq_zero_or_one T₁ T₂ w

/-- Affine fiber specialization to `(frobeniusEquiv F 2).symm`. -/
theorem card_fiber_linear_add_frobInv_semilinear_le
    {F : Type*} [Field F] [Fintype F] [CharP F 2]
    {V W : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (T₁ : V →ₗ[F] W) (T₂ : V →ₛₗ[(frobeniusEquiv F 2).symm.toRingHom] W) (w : W) :
    Nat.card {v : V // T₁ v + T₂ v = w} ≤
      (Fintype.card F) ^ (Module.finrank F (LinearMap.ker T₁)) *
        2 ^ (Module.finrank F (LinearMap.range T₁)) :=
  card_fiber_linear_add_semilinear_le frobeniusEquiv_symm_fixed_eq_zero_or_one T₁ T₂ w

end FrobeniusKernel

/-! ## §2. Characteristic-2 polynomial square roots and Wronskian identities -/

section CharTwoWronskian

/-- In characteristic `2`, squaring is injective on `F[X]`. -/
theorem poly_sq_injective {F : Type*} [Field F] [CharP F 2] {p q : F[X]}
    (h : p ^ 2 = q ^ 2) : p = q := by
  have hsub : (p - q) ^ 2 = 0 := by
    rw [CharTwo.sub_eq_add, add_pow_char p q 2, h, CharTwo.add_self_eq_zero]
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)

/-- In characteristic `2`, the even-degree coefficients of `p ^ 2` are `(p.coeff j) ^ 2`. -/
theorem coeff_sq_even {F : Type*} [CommRing F] [CharP F 2] (p : F[X]) (j : ℕ) :
    (p ^ 2).coeff (2 * j) = (p.coeff j) ^ 2 := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [add_pow_char p₁ p₂ 2, Polynomial.coeff_add, ih₁, ih₂, Polynomial.coeff_add,
      add_pow_char (p₁.coeff j) (p₂.coeff j) 2]
  | monomial n a =>
    rw [pow_two, Polynomial.monomial_mul_monomial, Polynomial.coeff_monomial,
      Polynomial.coeff_monomial]
    split_ifs with h1 h2 h2
    · rw [pow_two]
    · omega
    · omega
    · simp

/-- In characteristic `2`, all odd-degree coefficients of `p ^ 2` vanish. -/
theorem coeff_sq_odd {F : Type*} [CommRing F] [CharP F 2] (p : F[X]) (j : ℕ) :
    (p ^ 2).coeff (2 * j + 1) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [add_pow_char p₁ p₂ 2, Polynomial.coeff_add, ih₁, ih₂, add_zero]
  | monomial n a =>
    rw [pow_two, Polynomial.monomial_mul_monomial, Polynomial.coeff_monomial]
    split_ifs with h
    · omega
    · rfl

/-- In characteristic `2`, the derivative of any square vanishes. -/
theorem derivative_sq_eq_zero {F : Type*} [CommRing F] [CharP F 2] (p : F[X]) :
    Polynomial.derivative (p ^ 2) = 0 := by
  rw [pow_two, Polynomial.derivative_mul]
  have hcomm : Polynomial.derivative p * p + p * Polynomial.derivative p =
      p * Polynomial.derivative p + p * Polynomial.derivative p := by
    rw [mul_comm (Polynomial.derivative p) p]
  rw [hcomm, CharTwo.add_self_eq_zero]

/-- In characteristic `2`, every odd-degree coefficient of `Polynomial.derivative g` vanishes. -/
theorem derivative_even {F : Type*} [CommRing F] [CharP F 2] (g : F[X]) (j : ℕ) :
    (Polynomial.derivative g).coeff (2 * j + 1) = 0 := by
  rw [Polynomial.coeff_derivative]
  have hcast : (((2 * j + 1 : ℕ) : F) + 1) = 0 := by
    push_cast
    have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
    calc (2 : F) * (j : F) + 1 + 1 = (2 : F) * (j : F) + (1 + 1) := by ring
      _ = 0 := by rw [h2, zero_mul, zero_add, CharTwo.add_self_eq_zero]
  rw [hcast, mul_zero]

/-- The characteristic-2 polynomial square root extracting the inverse Frobenius of even-degree
coefficients: `polySqrt p = ∑ j ≤ deg(p)/2, (frobInv (p.coeff (2*j))) X^j`. -/
noncomputable def polySqrt {F : Type*} [Field F] [Finite F] [CharP F 2] (p : F[X]) : F[X] :=
  ∑ j ∈ Finset.range (p.natDegree / 2 + 1),
    Polynomial.monomial j ((frobeniusEquiv F 2).symm (p.coeff (2 * j)))

/-- For every `j : ℕ`, `(polySqrt p).coeff j = (frobeniusEquiv F 2).symm (p.coeff (2 * j))`. -/
theorem coeff_polySqrt {F : Type*} [Field F] [Finite F] [CharP F 2] (p : F[X]) (j : ℕ) :
    (polySqrt p).coeff j = (frobeniusEquiv F 2).symm (p.coeff (2 * j)) := by
  unfold polySqrt
  rw [Polynomial.finsetSum_coeff]
  by_cases hj : j ∈ Finset.range (p.natDegree / 2 + 1)
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      simp [Polynomial.coeff_monomial, hkj]
    · intro hnot
      exact False.elim (hnot hj)
  · have hgt : p.natDegree < 2 * j := by
      rw [Finset.mem_range] at hj
      omega
    have hzero : p.coeff (2 * j) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hgt
    rw [hzero, map_zero]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkj : k ≠ j := fun heq ↦ hj (heq ▸ hk)
    simp [Polynomial.coeff_monomial, hkj]

theorem polySqrt_zero {F : Type*} [Field F] [Finite F] [CharP F 2] :
    polySqrt (0 : F[X]) = 0 := by
  ext j
  simp [coeff_polySqrt]

theorem polySqrt_add {F : Type*} [Field F] [Finite F] [CharP F 2] (p q : F[X]) :
    polySqrt (p + q) = polySqrt p + polySqrt q := by
  ext j
  simp [coeff_polySqrt]

theorem polySqrt_smul {F : Type*} [Field F] [Finite F] [CharP F 2] (c : F) (p : F[X]) :
    polySqrt (c • p) = (frobeniusEquiv F 2).symm c • polySqrt p := by
  ext j
  simp [coeff_polySqrt]

/-- Whenever `p` has only even-degree terms, `(polySqrt p) ^ 2 = p`. -/
theorem polySqrt_sq_eq {F : Type*} [Field F] [Finite F] [CharP F 2] {p : F[X]}
    (hp : ∀ j : ℕ, p.coeff (2 * j + 1) = 0) : (polySqrt p) ^ 2 = p := by
  ext k
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [← two_mul, coeff_sq_even, coeff_polySqrt]
    change (frobeniusEquiv F 2) ((frobeniusEquiv F 2).symm (p.coeff (2 * j))) = p.coeff (2 * j)
    exact (frobeniusEquiv F 2).apply_symm_apply _
  · rw [coeff_sq_odd, hp j]

/-- `polySqrt (q ^ 2) = q` for every polynomial `q : F[X]`. -/
theorem polySqrt_sq {F : Type*} [Field F] [Finite F] [CharP F 2] (q : F[X]) :
    polySqrt (q ^ 2) = q :=
  poly_sq_injective (polySqrt_sq_eq (coeff_sq_odd q))

/-- In characteristic `2`, `(polySqrt (Polynomial.derivative g)) ^ 2 = Polynomial.derivative g`. -/
theorem polySqrt_derivative_sq {F : Type*} [Field F] [Finite F] [CharP F 2] (g : F[X]) :
    (polySqrt (Polynomial.derivative g)) ^ 2 = Polynomial.derivative g :=
  polySqrt_sq_eq (derivative_even g)

/-- Factoring a square out of `polySqrt` when `p` has only even-degree terms. -/
theorem polySqrt_mul_sq {F : Type*} [Field F] [Finite F] [CharP F 2] (g p : F[X])
    (hp : ∀ j : ℕ, p.coeff (2 * j + 1) = 0) :
    polySqrt (g ^ 2 * p) = g * polySqrt p := by
  have heq : (g * polySqrt p) ^ 2 = g ^ 2 * p := by
    rw [mul_pow, polySqrt_sq_eq hp]
  rw [← heq, polySqrt_sq]

/-- Over a finite field of characteristic `2`, any polynomial with zero derivative is a square. -/
theorem eq_sq_of_derivative_eq_zero {F : Type*} [Field F] [Finite F] [CharP F 2] {p : F[X]}
    (hp : Polynomial.derivative p = 0) : p = (polySqrt p) ^ 2 := by
  symm
  refine polySqrt_sq_eq fun j ↦ ?_
  have h0 : (Polynomial.derivative p).coeff (2 * j) = 0 := by rw [hp]; rfl
  rw [Polynomial.coeff_derivative] at h0
  have hcast : (((2 * j : ℕ) : F) + 1) = 1 := by
    push_cast
    rw [CharTwo.two_eq_zero, zero_mul, zero_add]
  rw [hcast, mul_one] at h0
  exact h0

/-- The Wronskian `M * f' + M' * f` (which equals `(M * f)'` in any commutative semiring). -/
noncomputable def wronskian {F : Type*} [CommSemiring F] (M f : F[X]) : F[X] :=
  M * Polynomial.derivative f + Polynomial.derivative M * f

/-- The polynomial square root of the Wronskian in characteristic `2`. -/
noncomputable def wronskianSqrt {F : Type*} [Field F] [Finite F] [CharP F 2]
    (M f : F[X]) : F[X] :=
  polySqrt (wronskian M f)

/-- `wronskian M f = Polynomial.derivative (M * f)`. -/
theorem wronskian_eq_derivative_mul {F : Type*} [CommSemiring F] (M f : F[X]) :
    wronskian M f = Polynomial.derivative (M * f) := by
  rw [wronskian, Polynomial.derivative_mul, add_comm]

/-- In characteristic `2`, every odd-degree coefficient of `wronskian M f` vanishes. -/
theorem wronskian_even {F : Type*} [CommRing F] [CharP F 2] (M f : F[X]) (j : ℕ) :
    (wronskian M f).coeff (2 * j + 1) = 0 := by
  rw [wronskian_eq_derivative_mul]
  exact derivative_even (M * f) j

/-- `(wronskianSqrt M f) ^ 2 = wronskian M f`. -/
theorem wronskianSqrt_sq {F : Type*} [Field F] [Finite F] [CharP F 2] (M f : F[X]) :
    (wronskianSqrt M f) ^ 2 = wronskian M f :=
  polySqrt_sq_eq (wronskian_even M f)

theorem wronskianSqrt_zero {F : Type*} [Field F] [Finite F] [CharP F 2] (M : F[X]) :
    wronskianSqrt M 0 = 0 := by
  simp [wronskianSqrt, wronskian, polySqrt_zero]

theorem wronskianSqrt_add {F : Type*} [Field F] [Finite F] [CharP F 2] (M f g : F[X]) :
    wronskianSqrt M (f + g) = wronskianSqrt M f + wronskianSqrt M g := by
  unfold wronskianSqrt
  rw [wronskian_eq_derivative_mul, mul_add, map_add, ← wronskian_eq_derivative_mul,
    ← wronskian_eq_derivative_mul, polySqrt_add]

theorem wronskianSqrt_smul {F : Type*} [Field F] [Finite F] [CharP F 2]
    (M : F[X]) (c : F) (f : F[X]) :
    wronskianSqrt M (c • f) = (frobeniusEquiv F 2).symm c • wronskianSqrt M f := by
  unfold wronskianSqrt
  rw [wronskian_eq_derivative_mul, mul_smul_comm, map_smul, ← wronskian_eq_derivative_mul,
    polySqrt_smul]

/-- Bundled `(frobeniusEquiv F 2).symm`-semilinear map `f ↦ wronskianSqrt M f`. -/
noncomputable def wronskianSqrtSemilinear {F : Type*} [Field F] [Finite F] [CharP F 2]
    (M : F[X]) : F[X] →ₛₗ[(frobeniusEquiv F 2).symm.toRingHom] F[X] where
  toFun := wronskianSqrt M
  map_add' := wronskianSqrt_add M
  map_smul' := wronskianSqrt_smul M

/-- **Exact Wronskian cross-identity in characteristic `2`:**
if `a * b + h = c * d`, then
`b * wronskianSqrt d a + d * wronskianSqrt b c = polySqrt (Polynomial.derivative (b * d * h))`. -/
theorem wronskianSqrt_cross_identity {F : Type*} [Field F] [Finite F] [CharP F 2]
    {a b c d h : F[X]} (hab : a * b + h = c * d) :
    b * wronskianSqrt d a + d * wronskianSqrt b c =
      polySqrt (Polynomial.derivative (b * d * h)) := by
  have hh : h = a * b + c * d := by
    calc h = (a * b + a * b) + h := by rw [CharTwo.add_self_eq_zero, zero_add]
      _ = a * b + (a * b + h) := by rw [add_assoc]
      _ = a * b + c * d := by rw [hab]
  have hprod : b * d * h = b ^ 2 * (d * a) + d ^ 2 * (b * c) := by
    rw [hh]
    ring
  refine poly_sq_injective ?_
  rw [add_pow_char _ _ 2, mul_pow, mul_pow, wronskianSqrt_sq, wronskianSqrt_sq,
    polySqrt_derivative_sq, wronskian_eq_derivative_mul, wronskian_eq_derivative_mul, hprod,
    map_add]
  have h1 : Polynomial.derivative (b ^ 2 * (d * a)) = b ^ 2 * Polynomial.derivative (d * a) := by
    rw [Polynomial.derivative_mul, derivative_sq_eq_zero, zero_mul, zero_add]
  have h2 : Polynomial.derivative (d ^ 2 * (b * c)) = d ^ 2 * Polynomial.derivative (b * c) := by
    rw [Polynomial.derivative_mul, derivative_sq_eq_zero, zero_mul, zero_add]
  rw [h1, h2]

/-- Squares factor out of `wronskian` in characteristic `2`. -/
theorem wronskian_mul_sq {F : Type*} [CommRing F] [CharP F 2] (g d_til a : F[X]) :
    wronskian (g ^ 2 * d_til) a = g ^ 2 * wronskian d_til a := by
  rw [wronskian_eq_derivative_mul, wronskian_eq_derivative_mul, mul_assoc,
    Polynomial.derivative_mul, derivative_sq_eq_zero, zero_mul, zero_add]

/-- **Exact square factorization of `wronskianSqrt`:**
if `d = g_d ^ 2 * d_til`, then `wronskianSqrt d a = g_d * wronskianSqrt d_til a`. -/
theorem wronskian_factor_sq {F : Type*} [Field F] [Finite F] [CharP F 2]
    {d g_d d_til a : F[X]} (hd : d = g_d ^ 2 * d_til) :
    wronskianSqrt d a = g_d * wronskianSqrt d_til a := by
  refine poly_sq_injective ?_
  rw [wronskianSqrt_sq, mul_pow, wronskianSqrt_sq, hd, wronskian_mul_sq]

/-- **Exact mod-`d_til` congruence:**
`d_til ∣ d_til' * a - (wronskianSqrt d_til a) ^ 2`. -/
theorem derivative_mul_mod_eq_sq {F : Type*} [Field F] [Finite F] [CharP F 2]
    (d_til a : F[X]) :
    d_til ∣ (Polynomial.derivative d_til * a - (wronskianSqrt d_til a) ^ 2) := by
  refine ⟨-Polynomial.derivative a, ?_⟩
  rw [wronskianSqrt_sq, wronskian]
  ring

end CharTwoWronskian

/-! ## §3. Exact linear surjectivity (Ensemble A) -/

section EnsembleA

/-- Membership in `Polynomial.degreeLT F m` characterized by vanishing coefficients. -/
private lemma mem_degreeLT_iff_coeff_eq_zero {F : Type*} [Semiring F] {m : ℕ} {p : F[X]} :
    p ∈ Polynomial.degreeLT F m ↔ ∀ k : ℕ, m ≤ k → p.coeff k = 0 := by
  rw [Polynomial.mem_degreeLT]
  constructor
  · intro hdeg k hk
    by_cases hp : p = 0
    · simp [hp]
    · rw [Polynomial.degree_eq_natDegree hp] at hdeg
      have hlt : p.natDegree < m := WithBot.coe_lt_coe.mp hdeg
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hlt hk)
  · intro hcoeff
    by_cases hp : p = 0
    · simp [hp]
    · rw [Polynomial.degree_eq_natDegree hp]
      refine WithBot.coe_lt_coe.mpr ?_
      by_contra hle
      push Not at hle
      have hlc : p.leadingCoeff = 0 := hcoeff p.natDegree hle
      exact Polynomial.leadingCoeff_ne_zero.mpr hp hlc

/-- Membership in `monicOfDegree F m` characterized by coefficients. -/
private lemma mem_monicOfDegree_iff_coeff {F : Type*} [Field F] {m : ℕ} {p : F[X]} :
    p ∈ monicOfDegree F m ↔ p.coeff m = 1 ∧ ∀ k : ℕ, m < k → p.coeff k = 0 := by
  constructor
  · rintro ⟨hmon, hdeg⟩
    refine ⟨?_, fun k hk ↦ Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.symm ▸ hk)⟩
    rw [← hdeg]
    exact hmon.leadingCoeff
  · rintro ⟨hm, hgt⟩
    have hp : p ≠ 0 := fun h0 ↦ by simp [h0] at hm
    have hle : p.natDegree ≤ m := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hgt
    have hge : m ≤ p.natDegree := Polynomial.le_natDegree_of_ne_zero (by simp [hm])
    have hdeg : p.natDegree = m := le_antisymm hle hge
    exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hm], hdeg⟩

/-- If `M` is squarefree in `F[X]` and `M ∣ u ^ 2`, then `M ∣ u`. -/
theorem dvd_of_squarefree_dvd_sq {F : Type*} [Field F] {M u : F[X]}
    (hM : Squarefree M) (hdvd : M ∣ u ^ 2) : M ∣ u := by
  classical
  by_cases hu : u = 0
  · simp [hu]
  set d : F[X] := EuclideanDomain.gcd M u
  have hd_ne : d ≠ 0 := fun h0 ↦ hu (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
  have hd_dvd_M : d ∣ M := EuclideanDomain.gcd_dvd_left M u
  have hd_dvd_u : d ∣ u := EuclideanDomain.gcd_dvd_right M u
  have hM_eq : M = d * (M / d) := (EuclideanDomain.mul_div_cancel' hd_ne hd_dvd_M).symm
  have hu_eq : u = d * (u / d) := (EuclideanDomain.mul_div_cancel' hd_ne hd_dvd_u).symm
  have hcop : IsCoprime (M / d) (u / d) := by
    refine ⟨EuclideanDomain.gcdA M u, EuclideanDomain.gcdB M u, mul_left_cancel₀ hd_ne ?_⟩
    calc d * (EuclideanDomain.gcdA M u * (M / d) + EuclideanDomain.gcdB M u * (u / d))
        = (d * (M / d)) * EuclideanDomain.gcdA M u + (d * (u / d)) * EuclideanDomain.gcdB M u := by
            ring
      _ = M * EuclideanDomain.gcdA M u + u * EuclideanDomain.gcdB M u := by rw [← hM_eq, ← hu_eq]
      _ = d := (EuclideanDomain.gcd_eq_gcd_ab M u).symm
      _ = d * 1 := (mul_one d).symm
  have hmul_dvd : d * (M / d) ∣ d * (d * (u / d) ^ 2) := by
    have hsq : u ^ 2 = d * (d * (u / d) ^ 2) := by
      conv_lhs => rw [hu_eq]
      ring
    rwa [← hM_eq, ← hsq]
  have hdiv_dvd : M / d ∣ d * (u / d) ^ 2 := (mul_dvd_mul_iff_left hd_ne).mp hmul_dvd
  have hMd_dvd_d : M / d ∣ d := (hcop.pow_right (n := 2)).dvd_of_dvd_mul_right hdiv_dvd
  have hsq_dvd_M : (M / d) * (M / d) ∣ M := by
    conv_rhs => rw [hM_eq]
    exact mul_dvd_mul_right hMd_dvd_d (M / d)
  have hunit : IsUnit (M / d) := hM (M / d) hsq_dvd_M
  have hM_dvd_d : M ∣ d := by
    obtain ⟨v, hv⟩ := hunit
    refine ⟨(v⁻¹ : F[X]ˣ), ?_⟩
    rw [hM_eq, ← hv, mul_assoc, Units.mul_inv, mul_one]
  exact hM_dvd_d.trans hd_dvd_u

/-- Over a finite field of characteristic `2`, for a squarefree monic polynomial `M`,
`(M * g)' = 0` if and only if `g = M * s ^ 2` for some `s : F[X]`. -/
theorem derivative_mul_eq_zero_iff {F : Type*} [Field F] [Finite F] [CharP F 2]
    {M : F[X]} (hM_sqf : Squarefree M) (g : F[X]) :
    Polynomial.derivative (M * g) = 0 ↔ ∃ s : F[X], g = M * s ^ 2 := by
  constructor
  · intro hderiv
    have hsq : M * g = (polySqrt (M * g)) ^ 2 := eq_sq_of_derivative_eq_zero hderiv
    have hMdvd : M ∣ (polySqrt (M * g)) ^ 2 := ⟨g, hsq.symm⟩
    obtain ⟨s, hs⟩ := dvd_of_squarefree_dvd_sq hM_sqf hMdvd
    refine ⟨s, ?_⟩
    have hM_ne : M ≠ 0 := hM_sqf.ne_zero
    have heq : M * g = M * (M * s ^ 2) := by
      rw [hsq, hs]
      ring
    exact mul_left_cancel₀ hM_ne heq
  · rintro ⟨s, rfl⟩
    have h : M * (M * s ^ 2) = (M * s) ^ 2 := by ring
    rw [h]
    exact derivative_sq_eq_zero (M * s)

/-- `wronskianSqrt M` maps `Polynomial.degreeLT F n` into `Polynomial.degreeLT F ((n + dM) / 2)`. -/
theorem wronskianSqrt_mem_degreeLT {F : Type*} [Field F] [Finite F] [CharP F 2]
    {dM n : ℕ} {M g : F[X]}
    (hM : M ∈ monicOfDegree F dM) (hg : g ∈ Polynomial.degreeLT F n) :
    wronskianSqrt M g ∈ Polynomial.degreeLT F ((n + dM) / 2) := by
  rw [mem_degreeLT_iff_coeff_eq_zero]
  intro j hj
  rw [wronskianSqrt, coeff_polySqrt, wronskian_eq_derivative_mul, Polynomial.coeff_derivative]
  have hMg_zero : (M * g).coeff (2 * j + 1) = 0 := by
    by_cases hg0 : g = 0
    · simp [hg0]
    · have hdeg : (M * g).natDegree < n + dM := by
        rw [Polynomial.natDegree_mul hM.1.ne_zero hg0, hM.2]
        have hg_lt : g.natDegree < n := by
          rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hg0] at hg
          exact WithBot.coe_lt_coe.mp hg
        omega
      refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
      omega
  rw [hMg_zero, zero_mul, map_zero]

/-- In the odd parity case `Odd (n - dM)` with `dM ≤ n`, `wronskianSqrt M` maps
`monicOfDegree F n` into `monicOfDegree F ((n + dM - 1) / 2)`. -/
theorem wronskianSqrt_mem_monicOfDegree_of_odd {F : Type*} [Field F] [Finite F] [CharP F 2]
    {dM n : ℕ} {M f : F[X]}
    (hM : M ∈ monicOfDegree F dM) (hf : f ∈ monicOfDegree F n)
    (hn : dM ≤ n) (hodd : Odd (n - dM)) :
    wronskianSqrt M f ∈ monicOfDegree F ((n + dM - 1) / 2) := by
  have hMg_mon : (M * f).Monic := hM.1.mul hf.1
  have hMg_deg : (M * f).natDegree = dM + n := by
    rw [Polynomial.natDegree_mul hM.1.ne_zero hf.1.ne_zero, hM.2, hf.2]
  obtain ⟨r, hr⟩ := hodd
  set m : ℕ := (n + dM - 1) / 2
  have hm_eq : 2 * m + 1 = dM + n := by omega
  rw [mem_monicOfDegree_iff_coeff]
  refine ⟨?_, ?_⟩
  · rw [wronskianSqrt, coeff_polySqrt, wronskian_eq_derivative_mul, Polynomial.coeff_derivative,
      hm_eq, ← hMg_deg, Polynomial.coeff_natDegree, hMg_mon.leadingCoeff, one_mul]
    have hcast : (((2 * m : ℕ) : F) + 1) = 1 := by
      push_cast
      rw [CharTwo.two_eq_zero, zero_mul, zero_add]
    rw [hcast, map_one]
  · intro k hk
    rw [wronskianSqrt, coeff_polySqrt, wronskian_eq_derivative_mul, Polynomial.coeff_derivative]
    have hlt : (M * f).natDegree < 2 * k + 1 := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, zero_mul, map_zero]

/-- In the even parity case `Even (n - dM)` with `dM ≤ n`, `wronskianSqrt M` maps
`monicOfDegree F n` into polynomials of degree strictly less than `(n + dM) / 2`. -/
theorem wronskianSqrt_degree_lt_of_even {F : Type*} [Field F] [Finite F] [CharP F 2]
    {dM n : ℕ} {M f : F[X]}
    (hM : M ∈ monicOfDegree F dM) (hf : f ∈ monicOfDegree F n)
    (hn : dM ≤ n) (heven : Even (n - dM)) :
    (wronskianSqrt M f).degree < (((n + dM) / 2 : ℕ) : WithBot ℕ) := by
  rw [← Polynomial.mem_degreeLT, mem_degreeLT_iff_coeff_eq_zero]
  have hMg_deg : (M * f).natDegree = dM + n := by
    rw [Polynomial.natDegree_mul hM.1.ne_zero hf.1.ne_zero, hM.2, hf.2]
  obtain ⟨r, hr⟩ := heven
  intro k hk
  rw [wronskianSqrt, coeff_polySqrt, wronskian_eq_derivative_mul, Polynomial.coeff_derivative]
  have hlt : (M * f).natDegree < 2 * k + 1 := by omega
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, zero_mul, map_zero]

/-- **Core linear surjectivity on `degreeLT F n`:**
for squarefree monic `M` of degree `dM ≤ n` and any `Q ∈ Polynomial.degreeLT F ((n + dM) / 2)`,
the fiber `{g : Polynomial.degreeLT F n // wronskianSqrt M g = Q}` has exact cardinality
`|F| ^ (n - (n + dM) / 2)`. -/
theorem card_fiber_wronskianSqrt_degreeLT {F : Type*} [Field F] [Finite F] [CharP F 2]
    {dM n : ℕ} {M : F[X]}
    (hM : M ∈ monicOfDegree F dM) (hM_sqf : Squarefree M) (hn : dM ≤ n)
    {Q : F[X]} (hQ : Q ∈ Polynomial.degreeLT F ((n + dM) / 2)) :
    Nat.card {g : Polynomial.degreeLT F n // wronskianSqrt M (g : F[X]) = Q} =
      (Nat.card F) ^ (n - (n + dM) / 2) := by
  set m : ℕ := (n + dM) / 2
  have hm_le : m ≤ n := by omega
  -- Consider the `F`-linear map `T : degreeLT F n →ₗ[F] (Fin m → F)` extracting even coefficients
  -- of `wronskian M g`.
  let T : Polynomial.degreeLT F n →ₗ[F] (Fin m → F) :=
    { toFun := fun g j ↦ (wronskian M (g : F[X])).coeff (2 * j.val)
      map_add' := fun g₁ g₂ ↦ by
        ext j
        change (wronskian M ((g₁ : F[X]) + (g₂ : F[X]))).coeff (2 * j.val) = _
        rw [wronskian_eq_derivative_mul, mul_add, map_add, ← wronskian_eq_derivative_mul,
          ← wronskian_eq_derivative_mul, Polynomial.coeff_add]
        rfl
      map_smul' := fun c g ↦ by
        ext j
        change (wronskian M (c • (g : F[X]))).coeff (2 * j.val) = _
        rw [wronskian_eq_derivative_mul, mul_smul_comm, map_smul, ← wronskian_eq_derivative_mul,
          Polynomial.coeff_smul]
        rfl }
  -- Characterize `ker T` as `{g : degreeLT F n | (M * g)' = 0}`.
  have hker_iff : ∀ g : Polynomial.degreeLT F n,
      g ∈ LinearMap.ker T ↔ Polynomial.derivative (M * (g : F[X])) = 0 := by
    intro g
    rw [LinearMap.mem_ker, ← wronskian_eq_derivative_mul]
    constructor
    · intro hT
      ext k
      rw [Polynomial.coeff_zero]
      rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [← two_mul]
        by_cases hj : j < m
        · exact congrFun hT ⟨j, hj⟩
        · have hmem := wronskianSqrt_mem_degreeLT hM g.2
          have h0 : (wronskianSqrt M (g : F[X])).coeff j = 0 :=
            mem_degreeLT_iff_coeff_eq_zero.mp hmem j (not_lt.mp hj)
          rw [wronskianSqrt, coeff_polySqrt, map_eq_zero_iff _ (frobeniusEquiv F 2).symm.injective]
            at h0
          exact h0
      · exact wronskian_even M (g : F[X]) j
    · intro hw
      ext j
      change (wronskian M (g : F[X])).coeff (2 * j.val) = 0
      rw [hw, Polynomial.coeff_zero]
  -- Bijection `degreeLT F (n - m) ≃ LinearMap.ker T` given by `s ↦ M * s ^ 2`.
  have hs_mem_deg : ∀ s : Polynomial.degreeLT F (n - m),
      M * (s : F[X]) ^ 2 ∈ Polynomial.degreeLT F n := by
    intro s
    by_cases hs0 : (s : F[X]) = 0
    · rw [hs0, zero_pow (by decide : 2 ≠ 0), mul_zero]
      exact (Polynomial.degreeLT F n).zero_mem
    · rw [Polynomial.mem_degreeLT]
      have hs_lt : (s : F[X]).natDegree < n - m := by
        have h := s.2
        rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hs0] at h
        exact WithBot.coe_lt_coe.mp h
      have hne : M * (s : F[X]) ^ 2 ≠ 0 := mul_ne_zero hM.1.ne_zero (pow_ne_zero 2 hs0)
      rw [Polynomial.degree_eq_natDegree hne, Polynomial.natDegree_mul hM.1.ne_zero
        (pow_ne_zero 2 hs0), Polynomial.natDegree_pow, hM.2]
      have hlt : dM + 2 * (s : F[X]).natDegree < n := by omega
      exact WithBot.coe_lt_coe.mpr hlt
  have heKer_bijective : Function.Bijective (fun s : Polynomial.degreeLT F (n - m) ↦
      (⟨⟨M * (s : F[X]) ^ 2, hs_mem_deg s⟩,
        (hker_iff _).mpr ((derivative_mul_eq_zero_iff hM_sqf _).mpr ⟨s, rfl⟩)⟩ :
        LinearMap.ker T)) := by
    constructor
    · intro s₁ s₂ h
      have hval : M * (s₁ : F[X]) ^ 2 = M * (s₂ : F[X]) ^ 2 :=
        congrArg (fun x : LinearMap.ker T ↦ (x.1 : F[X])) h
      exact Subtype.ext (poly_sq_injective (mul_left_cancel₀ hM.1.ne_zero hval))
    · rintro ⟨g, hg⟩
      obtain ⟨s, hs⟩ := (derivative_mul_eq_zero_iff hM_sqf (g : F[X])).mp ((hker_iff g).mp hg)
      have hs_mem : s ∈ Polynomial.degreeLT F (n - m) := by
        by_cases hs0 : s = 0
        · rw [hs0]
          exact (Polynomial.degreeLT F (n - m)).zero_mem
        · rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hs0]
          have hg0 : (g : F[X]) ≠ 0 := by
            rw [hs]
            exact mul_ne_zero hM.1.ne_zero (pow_ne_zero 2 hs0)
          have hg_lt : (g : F[X]).natDegree < n := by
            have h := g.2
            rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hg0] at h
            exact WithBot.coe_lt_coe.mp h
          have hdeg : (g : F[X]).natDegree = dM + 2 * s.natDegree := by
            rw [hs, Polynomial.natDegree_mul hM.1.ne_zero (pow_ne_zero 2 hs0),
              Polynomial.natDegree_pow, hM.2]
          have hlt : s.natDegree < n - m := by omega
          exact WithBot.coe_lt_coe.mpr hlt
      refine ⟨⟨s, hs_mem⟩, ?_⟩
      exact Subtype.ext (Subtype.ext hs.symm)
  let eKer : Polynomial.degreeLT F (n - m) ≃ LinearMap.ker T :=
    Equiv.ofBijective _ heKer_bijective
  -- Compute `Nat.card (ker T)` and `finrank (ker T)`, then deduce surjectivity of `T`.
  have hcard_degLT : ∀ k : ℕ, Nat.card (Polynomial.degreeLT F k) = Nat.card F ^ k := fun k ↦ by
    rw [Nat.card_congr (Polynomial.degreeLTEquiv F k).toEquiv, Nat.card_pi]
    simp
  have hcard_ker : Nat.card (LinearMap.ker T) = Nat.card F ^ (n - m) := by
    rw [← Nat.card_congr eKer, hcard_degLT]
  have : FiniteDimensional F (Polynomial.degreeLT F n) :=
    (Polynomial.degreeLTEquiv F n).symm.finiteDimensional
  have hfinrank_dom : Module.finrank F (Polynomial.degreeLT F n) = n := by
    rw [(Polynomial.degreeLTEquiv F n).finrank_eq, Module.finrank_fin_fun]
  have hfinrank_ker : Module.finrank F (LinearMap.ker T) = n - m := by
    have hpow : Nat.card F ^ Module.finrank F (LinearMap.ker T) = Nat.card F ^ (n - m) := by
      rw [← Module.natCard_eq_pow_finrank (K := F) (V := LinearMap.ker T), hcard_ker]
    exact Nat.pow_right_injective (Finite.one_lt_card : 1 < Nat.card F) hpow
  have hfinrank_range : Module.finrank F (LinearMap.range T) = m := by
    have hrn := LinearMap.finrank_range_add_finrank_ker T
    rw [hfinrank_dom, hfinrank_ker] at hrn
    omega
  have hrange_top : LinearMap.range T = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hfinrank_range, Module.finrank_fin_fun])
  have hT_surj : Function.Surjective T := LinearMap.range_eq_top.mp hrange_top
  -- Translate the target `Q ∈ degreeLT F m` into a target `yQ : Fin m → F` for `T`.
  let yQ : Fin m → F := fun j ↦ (frobeniusEquiv F 2) (Q.coeff j.val)
  have hfib_iff : ∀ g : Polynomial.degreeLT F n,
      wronskianSqrt M (g : F[X]) = Q ↔ T g = yQ := by
    intro g
    constructor
    · intro hEq
      ext j
      have hc : (wronskianSqrt M (g : F[X])).coeff j.val = Q.coeff j.val :=
        congrArg (fun p : F[X] ↦ p.coeff j.val) hEq
      rw [wronskianSqrt, coeff_polySqrt] at hc
      have h := congrArg (frobeniusEquiv F 2) hc
      rwa [(frobeniusEquiv F 2).apply_symm_apply] at h
    · intro hTg
      ext k
      by_cases hk : k < m
      · rw [wronskianSqrt, coeff_polySqrt]
        have h : (wronskian M (g : F[X])).coeff (2 * k) =
            (frobeniusEquiv F 2) (Q.coeff k) := congrFun hTg ⟨k, hk⟩
        rw [h, (frobeniusEquiv F 2).symm_apply_apply]
      · have h1 : (wronskianSqrt M (g : F[X])).coeff k = 0 :=
          mem_degreeLT_iff_coeff_eq_zero.mp (wronskianSqrt_mem_degreeLT hM g.2) k (not_lt.mp hk)
        have h2 : Q.coeff k = 0 :=
          mem_degreeLT_iff_coeff_eq_zero.mp hQ k (not_lt.mp hk)
        rw [h1, h2]
  obtain ⟨g₀, hg₀⟩ := hT_surj yQ
  have hfib_equiv : {g : Polynomial.degreeLT F n // wronskianSqrt M (g : F[X]) = Q} ≃
      LinearMap.ker T :=
    { toFun := fun ⟨g, hg⟩ ↦ ⟨g - g₀, by
        rw [LinearMap.mem_ker, map_sub, (hfib_iff g).mp hg, hg₀, sub_self]⟩
      invFun := fun ⟨d, hd⟩ ↦ ⟨d + g₀, (hfib_iff _).mpr (by
        rw [map_add, LinearMap.mem_ker.mp hd, zero_add, hg₀])⟩
      left_inv := fun ⟨g, _⟩ ↦ Subtype.ext (sub_add_cancel g g₀)
      right_inv := fun ⟨d, _⟩ ↦ Subtype.ext (add_sub_cancel_right d g₀) }
  rw [Nat.card_congr hfib_equiv, hcard_ker]

/-- **Ensemble A (odd parity):**
for squarefree monic `M` of degree `dM ≤ n` with `Odd (n - dM)` and any
`Q ∈ monicOfDegree F ((n + dM - 1) / 2)`, the fiber of `f ↦ wronskianSqrt M f` in
`monicOfDegree F n` over `Q` has exact cardinality `|F| ^ ((n - dM + 1) / 2)`. -/
theorem card_fiber_wronskianSqrt_odd {F : Type*} [Field F] [Finite F] [CharP F 2]
    {dM n : ℕ} {M : F[X]}
    (hM : M ∈ monicOfDegree F dM) (hM_sqf : Squarefree M)
    (hn : dM ≤ n) (hodd : Odd (n - dM))
    {Q : F[X]} (hQ : Q ∈ monicOfDegree F ((n + dM - 1) / 2)) :
    Nat.card {f : monicOfDegree F n // wronskianSqrt M (f : F[X]) = Q} =
      (Nat.card F) ^ ((n - dM + 1) / 2) := by
  obtain ⟨r, hr⟩ := hodd
  have hm_eq : (n + dM - 1) / 2 = (n + dM) / 2 := by omega
  have hexp_eq : n - (n + dM) / 2 = (n - dM + 1) / 2 := by omega
  have hXn_mem : (Polynomial.X : F[X]) ^ n ∈ monicOfDegree F n :=
    ⟨Polynomial.monic_X_pow n, Polynomial.natDegree_X_pow n⟩
  have hQ₀ : wronskianSqrt M ((Polynomial.X : F[X]) ^ n) ∈
      monicOfDegree F ((n + dM - 1) / 2) :=
    wronskianSqrt_mem_monicOfDegree_of_odd hM hXn_mem hn ⟨r, hr⟩
  have hQdiff : Q - wronskianSqrt M ((Polynomial.X : F[X]) ^ n) ∈
      Polynomial.degreeLT F ((n + dM) / 2) := by
    rw [← hm_eq, mem_degreeLT_iff_coeff_eq_zero]
    intro k hk
    rw [Polynomial.coeff_sub]
    rcases eq_or_lt_of_le hk with rfl | hgt
    · rw [(mem_monicOfDegree_iff_coeff.mp hQ).1, (mem_monicOfDegree_iff_coeff.mp hQ₀).1, sub_self]
    · rw [(mem_monicOfDegree_iff_coeff.mp hQ).2 k hgt,
        (mem_monicOfDegree_iff_coeff.mp hQ₀).2 k hgt, sub_self]
  -- Parametrize `f ∈ monicOfDegree F n` as `X ^ n + g` with `g ∈ degreeLT F n`.
  have hXadd : ∀ g : Polynomial.degreeLT F n,
      (Polynomial.X : F[X]) ^ n + (g : F[X]) ∈ monicOfDegree F n := by
    intro g
    rw [mem_monicOfDegree_iff_coeff]
    refine ⟨?_, ?_⟩
    · rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_self,
        mem_degreeLT_iff_coeff_eq_zero.mp g.2 n le_rfl, add_zero]
    · intro k hk
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow,
        ite_eq_right_iff.mpr (fun h ↦ (ne_of_gt hk h).elim),
        mem_degreeLT_iff_coeff_eq_zero.mp g.2 k (le_of_lt hk), add_zero]
  have hfsub : ∀ f : monicOfDegree F n,
      (f : F[X]) - (Polynomial.X : F[X]) ^ n ∈ Polynomial.degreeLT F n := by
    intro f
    rw [mem_degreeLT_iff_coeff_eq_zero]
    intro k hk
    rw [Polynomial.coeff_sub]
    rcases eq_or_lt_of_le hk with rfl | hgt
    · rw [(mem_monicOfDegree_iff_coeff.mp f.2).1, Polynomial.coeff_X_pow_self, sub_self]
    · rw [(mem_monicOfDegree_iff_coeff.mp f.2).2 k hgt,
        Polynomial.coeff_X_pow, ite_eq_right_iff.mpr (fun h ↦ (ne_of_gt hgt h).elim),
        sub_self]
  have hEquiv : {f : monicOfDegree F n // wronskianSqrt M (f : F[X]) = Q} ≃
      {g : Polynomial.degreeLT F n //
        wronskianSqrt M (g : F[X]) = Q - wronskianSqrt M ((Polynomial.X : F[X]) ^ n)} :=
    { toFun := fun ⟨f, hf⟩ ↦ ⟨⟨(f : F[X]) - (Polynomial.X : F[X]) ^ n, hfsub f⟩, by
        change wronskianSqrt M ((f : F[X]) - (Polynomial.X : F[X]) ^ n) = _
        rw [CharTwo.sub_eq_add, wronskianSqrt_add, hf, CharTwo.sub_eq_add]⟩
      invFun := fun ⟨g, hg⟩ ↦ ⟨⟨(Polynomial.X : F[X]) ^ n + (g : F[X]), hXadd g⟩, by
        change wronskianSqrt M ((Polynomial.X : F[X]) ^ n + (g : F[X])) = Q
        rw [wronskianSqrt_add, hg, add_sub_cancel]⟩
      left_inv := fun ⟨f, _⟩ ↦ Subtype.ext (Subtype.ext (add_sub_cancel _ _))
      right_inv := fun ⟨g, _⟩ ↦ Subtype.ext (Subtype.ext (add_sub_cancel_left _ _)) }
  rw [Nat.card_congr hEquiv, card_fiber_wronskianSqrt_degreeLT hM hM_sqf hn hQdiff, hexp_eq]

/-- **Ensemble A (even parity):**
for squarefree monic `M` of degree `dM ≤ n` with `Even (n - dM)` and any `Q : F[X]` with
`Q.degree < (n + dM) / 2`, the fiber of `f ↦ wronskianSqrt M f` in `monicOfDegree F n` over `Q`
has exact cardinality `|F| ^ ((n - dM) / 2)`. -/
theorem card_fiber_wronskianSqrt_even {F : Type*} [Field F] [Finite F] [CharP F 2]
    {dM n : ℕ} {M : F[X]}
    (hM : M ∈ monicOfDegree F dM) (hM_sqf : Squarefree M)
    (hn : dM ≤ n) (heven : Even (n - dM))
    {Q : F[X]} (hQ : Q.degree < (((n + dM) / 2 : ℕ) : WithBot ℕ)) :
    Nat.card {f : monicOfDegree F n // wronskianSqrt M (f : F[X]) = Q} =
      (Nat.card F) ^ ((n - dM) / 2) := by
  obtain ⟨r, hr⟩ := heven
  have hexp_eq : n - (n + dM) / 2 = (n - dM) / 2 := by omega
  have hXn_mem : (Polynomial.X : F[X]) ^ n ∈ monicOfDegree F n :=
    ⟨Polynomial.monic_X_pow n, Polynomial.natDegree_X_pow n⟩
  have hQ₀ : wronskianSqrt M ((Polynomial.X : F[X]) ^ n) ∈
      Polynomial.degreeLT F ((n + dM) / 2) :=
    Polynomial.mem_degreeLT.mpr (wronskianSqrt_degree_lt_of_even hM hXn_mem hn ⟨r, hr⟩)
  have hQdiff : Q - wronskianSqrt M ((Polynomial.X : F[X]) ^ n) ∈
      Polynomial.degreeLT F ((n + dM) / 2) :=
    (Polynomial.degreeLT F ((n + dM) / 2)).sub_mem (Polynomial.mem_degreeLT.mpr hQ) hQ₀
  have hXadd : ∀ g : Polynomial.degreeLT F n,
      (Polynomial.X : F[X]) ^ n + (g : F[X]) ∈ monicOfDegree F n := by
    intro g
    rw [mem_monicOfDegree_iff_coeff]
    refine ⟨?_, ?_⟩
    · rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_self,
        mem_degreeLT_iff_coeff_eq_zero.mp g.2 n le_rfl, add_zero]
    · intro k hk
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow,
        ite_eq_right_iff.mpr (fun h ↦ (ne_of_gt hk h).elim),
        mem_degreeLT_iff_coeff_eq_zero.mp g.2 k (le_of_lt hk), add_zero]
  have hfsub : ∀ f : monicOfDegree F n,
      (f : F[X]) - (Polynomial.X : F[X]) ^ n ∈ Polynomial.degreeLT F n := by
    intro f
    rw [mem_degreeLT_iff_coeff_eq_zero]
    intro k hk
    rw [Polynomial.coeff_sub]
    rcases eq_or_lt_of_le hk with rfl | hgt
    · rw [(mem_monicOfDegree_iff_coeff.mp f.2).1, Polynomial.coeff_X_pow_self, sub_self]
    · rw [(mem_monicOfDegree_iff_coeff.mp f.2).2 k hgt,
        Polynomial.coeff_X_pow, ite_eq_right_iff.mpr (fun h ↦ (ne_of_gt hgt h).elim),
        sub_self]
  have hEquiv : {f : monicOfDegree F n // wronskianSqrt M (f : F[X]) = Q} ≃
      {g : Polynomial.degreeLT F n //
        wronskianSqrt M (g : F[X]) = Q - wronskianSqrt M ((Polynomial.X : F[X]) ^ n)} :=
    { toFun := fun ⟨f, hf⟩ ↦ ⟨⟨(f : F[X]) - (Polynomial.X : F[X]) ^ n, hfsub f⟩, by
        change wronskianSqrt M ((f : F[X]) - (Polynomial.X : F[X]) ^ n) = _
        rw [CharTwo.sub_eq_add, wronskianSqrt_add, hf, CharTwo.sub_eq_add]⟩
      invFun := fun ⟨g, hg⟩ ↦ ⟨⟨(Polynomial.X : F[X]) ^ n + (g : F[X]), hXadd g⟩, by
        change wronskianSqrt M ((Polynomial.X : F[X]) ^ n + (g : F[X])) = Q
        rw [wronskianSqrt_add, hg, add_sub_cancel]⟩
      left_inv := fun ⟨f, _⟩ ↦ Subtype.ext (Subtype.ext (add_sub_cancel _ _))
      right_inv := fun ⟨g, _⟩ ↦ Subtype.ext (Subtype.ext (add_sub_cancel_left _ _)) }
  rw [Nat.card_congr hEquiv, card_fiber_wronskianSqrt_degreeLT hM hM_sqf hn hQdiff, hexp_eq]

/-- **Combined exact linear surjectivity theorem (`Ensemble A`):**
characterizes both the image and exact uniform fiber sizes of `f ↦ wronskianSqrt M f` on
`monicOfDegree F n` for squarefree monic `M` of degree `dM ≤ n`. -/
theorem card_fiber_wronskianSqrt {F : Type*} [Field F] [Finite F] [CharP F 2]
    {dM n : ℕ} {M : F[X]}
    (hM : M ∈ monicOfDegree F dM) (hM_sqf : Squarefree M) (hn : dM ≤ n) :
    (Odd (n - dM) →
      (∀ f ∈ monicOfDegree F n, wronskianSqrt M f ∈ monicOfDegree F ((n + dM - 1) / 2)) ∧
      (∀ Q ∈ monicOfDegree F ((n + dM - 1) / 2),
        Nat.card {f : monicOfDegree F n // wronskianSqrt M f = Q} =
          (Nat.card F) ^ ((n - dM + 1) / 2))) ∧
    (Even (n - dM) →
      (∀ f ∈ monicOfDegree F n,
        (wronskianSqrt M f).degree < (((n + dM) / 2 : ℕ) : WithBot ℕ)) ∧
      (∀ Q : F[X], Q.degree < (((n + dM) / 2 : ℕ) : WithBot ℕ) →
        Nat.card {f : monicOfDegree F n // wronskianSqrt M f = Q} =
          (Nat.card F) ^ ((n - dM) / 2))) :=
  ⟨fun hodd ↦
    ⟨fun _ hf ↦ wronskianSqrt_mem_monicOfDegree_of_odd hM hf hn hodd,
     fun _ hQ ↦ card_fiber_wronskianSqrt_odd hM hM_sqf hn hodd hQ⟩,
   fun heven ↦
    ⟨fun _ hf ↦ wronskianSqrt_degree_lt_of_even hM hf hn heven,
     fun _ hQ ↦ card_fiber_wronskianSqrt_even hM hM_sqf hn heven hQ⟩⟩

/-- `Set.ncard` form of `card_fiber_wronskianSqrt_odd`. -/
theorem ncard_fiber_wronskianSqrt_odd {F : Type*} [Field F] [Finite F] [CharP F 2]
    {dM n : ℕ} {M : F[X]}
    (hM : M ∈ monicOfDegree F dM) (hM_sqf : Squarefree M)
    (hn : dM ≤ n) (hodd : Odd (n - dM))
    {Q : F[X]} (hQ : Q ∈ monicOfDegree F ((n + dM - 1) / 2)) :
    Set.ncard {f ∈ monicOfDegree F n | wronskianSqrt M f = Q} =
      (Nat.card F) ^ ((n - dM + 1) / 2) := by
  rw [← Nat.card_coe_set_eq]
  have heq : ↑{f ∈ monicOfDegree F n | wronskianSqrt M f = Q} ≃
      {f : monicOfDegree F n // wronskianSqrt M (f : F[X]) = Q} :=
    { toFun := fun ⟨f, hf, hQ'⟩ ↦ ⟨⟨f, hf⟩, hQ'⟩
      invFun := fun ⟨⟨f, hf⟩, hQ'⟩ ↦ ⟨f, hf, hQ'⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr heq]
  exact card_fiber_wronskianSqrt_odd hM hM_sqf hn hodd hQ

/-- `Set.ncard` form of `card_fiber_wronskianSqrt_even`. -/
theorem ncard_fiber_wronskianSqrt_even {F : Type*} [Field F] [Finite F] [CharP F 2]
    {dM n : ℕ} {M : F[X]}
    (hM : M ∈ monicOfDegree F dM) (hM_sqf : Squarefree M)
    (hn : dM ≤ n) (heven : Even (n - dM))
    {Q : F[X]} (hQ : Q.degree < (((n + dM) / 2 : ℕ) : WithBot ℕ)) :
    Set.ncard {f ∈ monicOfDegree F n | wronskianSqrt M f = Q} =
      (Nat.card F) ^ ((n - dM) / 2) := by
  rw [← Nat.card_coe_set_eq]
  have heq : ↑{f ∈ monicOfDegree F n | wronskianSqrt M f = Q} ≃
      {f : monicOfDegree F n // wronskianSqrt M (f : F[X]) = Q} :=
    { toFun := fun ⟨f, hf, hQ'⟩ ↦ ⟨⟨f, hf⟩, hQ'⟩
      invFun := fun ⟨⟨f, hf⟩, hQ'⟩ ↦ ⟨f, hf, hQ'⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr heq]
  exact card_fiber_wronskianSqrt_even hM hM_sqf hn heven hQ

end EnsembleA

end ChowlaAndTwinPrimeOverFqT
