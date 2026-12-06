import New.Cohomology.SwanAlgebra
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.Nakayama
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.FieldTheory.Fixed
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import StacksFrontier.AlgebraicGeometry.Curves.RiemannHurwitzFormula
import StacksFrontier.AlgebraicGeometry.Curves.FunctionFieldCategories
import StacksFrontier.AlgebraicGeometry.Curves.ZetaFunction.FrobeniusKernelCount
import StacksFrontier.AlgebraicGeometry.Curves.ZetaFunction.PrincipalDivisorClass
import StacksFrontier.AlgebraicGeometry.Curves.ZetaFunction.FrobeniusTwist
import StacksFrontier.AlgebraicGeometry.Picard.TorsionCharpolyRat
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CurvePullbackTraces
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.ConstantCurveCohomology
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.SelfMapOpenClosedTrace
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.OpenClosedTriangle

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

-- Disable global `RegularModelSituation` structure-projection instances (just like
-- `ConstantCurveCohomology.lean`) which otherwise match every goal and slow down synthesis.
attribute [-instance] Stacks.Models.RegularModelSituation.commRingR
  Stacks.Models.RegularModelSituation.isDomainR
  Stacks.Models.RegularModelSituation.isDiscreteValuationRingR
  Stacks.Models.RegularModelSituation.fieldK Stacks.Models.RegularModelSituation.algebraRK
  Stacks.Models.RegularModelSituation.isFractionRingRK Stacks.Models.RegularModelSituation.fieldk
  Stacks.Models.RegularModelSituation.algebraRk Stacks.Models.RegularModelSituation.isCurve
  Stacks.Models.RegularModelSituation.smooth Stacks.Models.RegularModelSituation.flat
  Stacks.Models.RegularModelSituation.locallyOfFiniteType
  Stacks.Models.RegularModelSituation.quasiCompact

/-!
# Curve Lefschetz Fixed-Point Formula and Characteristic-0 1D Grothendieck–Ogg–Shafarevich

This file proves:

1. **DVR Fixed-Point Multiplicity, Lower Ramification Filtration, and Hilbert's Different Formula**
   for finite-order automorphisms and Galois extensions of curve local rings over an algebraically
   closed field `k` of characteristic `p`.
2. **Rationality of the `ℓ`-adic Characteristic Polynomial** of any finite-order automorphism of a
   smooth proper curve `C` over `k` (`CharP k p`, `p ≠ ℓ`) on `Pic⁰(C)[ℓⁿ]` and `T_ℓ(Pic⁰(C))`.
3. **Quotient Curves `C / H`, Divisor Pushforward, and `dim_{ℚ_ℓ} H¹(C, ℚ_ℓ)^H = 2 g(C / H)`**.
4. **Curve Lefschetz Fixed-Point Formula** at every level `ZMod (ℓ ^ (n + 1))` and in `ℚ_[ℓ]`,
   together with its **Open-Curve Excision Version** (`lefschetz_trace_open_curve_eq_sum_wildDepth`).
5. **Identity Trace (`eulerChar_galois_cover_eq`)** and **Characteristic-0 1D
   Grothendieck–Ogg–Shafarevich (`gos_charZero_finite_galois_curve`)** for arbitrary
   finite-dimensional `K[G]`-representations (`[Algebra ℚ_[ℓ] K]`).
-/

noncomputable section

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial

/-! ## Section 1: DVR Fixed-Point Multiplicity, Ramification Filtration, and Hilbert's Different -/

section DVRFixedPoint

variable {k B : Type*} [Field k] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Algebra k B]

/-- Basic `addVal` helper: valuation of a uniformizer is `1`. -/
lemma dvr_addVal_uniformizer {π : B} (hπ : Irreducible π) :
    IsDiscreteValuationRing.addVal B π = 1 := by
  have h := hπ.addVal_pow (n := 1)
  rw [pow_one, Nat.cast_one] at h
  exact h

/-- Basic `addVal` helper: `addVal B (-x) = addVal B x`. -/
lemma dvr_addVal_neg (x : B) :
    IsDiscreteValuationRing.addVal B (-x) = IsDiscreteValuationRing.addVal B x := by
  rw [neg_eq_neg_one_mul, IsDiscreteValuationRing.addVal_mul]
  have hu : IsDiscreteValuationRing.addVal B (-1 : B) = 0 := by
    have h := IsDiscreteValuationRing.addVal_eq_zero_of_unit (-1 : Bˣ)
    exact h
  rw [hu, zero_add]

/-- Basic `addVal` helper: `addVal` of a finite product is the sum of `addVal`s. -/
lemma dvr_addVal_prod {ι : Type*} (s : Finset ι) (f : ι → B) :
    IsDiscreteValuationRing.addVal B (∏ i ∈ s, f i) =
      ∑ i ∈ s, IsDiscreteValuationRing.addVal B (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, IsDiscreteValuationRing.addVal_mul, ih]

/-- Basic `addVal` helper: if every summand has `addVal ≥ m`, so does the sum. -/
lemma dvr_addVal_sum_ge {ι : Type*} (s : Finset ι) (f : ι → B) (m : ℕ∞)
    (hf : ∀ i ∈ s, m ≤ IsDiscreteValuationRing.addVal B (f i)) :
    m ≤ IsDiscreteValuationRing.addVal B (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, IsDiscreteValuationRing.addVal_zero]
    exact le_top
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine le_trans (le_min (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))
      IsDiscreteValuationRing.addVal_add

/-- Basic `addVal` helper: strict ultrametric triangle equality. -/
lemma dvr_addVal_add_eq_left_of_lt {x y : B}
    (h : IsDiscreteValuationRing.addVal B x < IsDiscreteValuationRing.addVal B y) :
    IsDiscreteValuationRing.addVal B (x + y) = IsDiscreteValuationRing.addVal B x := by
  refine le_antisymm ?_ ?_
  · by_contra hgt
    push Not at hgt
    have h1 : IsDiscreteValuationRing.addVal B x =
        IsDiscreteValuationRing.addVal B ((x + y) + (-y)) := by rw [add_neg_cancel_right]
    have hle : min (IsDiscreteValuationRing.addVal B (x + y))
        (IsDiscreteValuationRing.addVal B (-y)) ≤ IsDiscreteValuationRing.addVal B x := by
      rw [h1]
      exact IsDiscreteValuationRing.addVal_add
    rw [dvr_addVal_neg] at hle
    exact not_lt_of_ge hle (lt_min hgt h)
  · exact le_trans (le_min le_rfl h.le) IsDiscreteValuationRing.addVal_add

/-- If `k → ResidueField B` is surjective and `π` is a uniformizer of the DVR `B`, every `a : B`
can be written as `algebraMap k B c + π * a'`. -/
lemma dvr_exists_const_add_mul_uniformizer
    (hres : Function.Surjective (algebraMap k (IsLocalRing.ResidueField B)))
    {π : B} (hπ : Irreducible π) (a : B) :
    ∃ (c : k) (a' : B), a = algebraMap k B c + π * a' := by
  obtain ⟨c, hc⟩ := hres (IsLocalRing.residue B a)
  have hmem : a - algebraMap k B c ∈ IsLocalRing.maximalIdeal B := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub]
    have hcomp : IsLocalRing.residue B (algebraMap k B c) =
        algebraMap k (IsLocalRing.ResidueField B) c := rfl
    rw [hcomp, hc, sub_self]
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ,
    Ideal.mem_span_singleton] at hmem
  obtain ⟨a', ha'⟩ := hmem
  exact ⟨c, a', by rw [← ha']; ring⟩

/-- Iterating `dvr_exists_const_add_mul_uniformizer`: for any `n : ℕ` and `a : B`,
`a = P(π) + π^n * b` for some `P : k[X]` and `b : B`. -/
lemma dvr_exists_poly_add_pow
    (hres : Function.Surjective (algebraMap k (IsLocalRing.ResidueField B)))
    {π : B} (hπ : Irreducible π) (n : ℕ) (a : B) :
    ∃ (P : k[X]) (b : B), a = Polynomial.aeval π P + π ^ n * b := by
  induction n generalizing a with
  | zero =>
    exact ⟨0, a, by simp⟩
  | succ n ih =>
    obtain ⟨c, a', ha'⟩ := dvr_exists_const_add_mul_uniformizer hres hπ a
    obtain ⟨Q, b, hb⟩ := ih a'
    refine ⟨Polynomial.C c + Polynomial.X * Q, b, ?_⟩
    rw [ha', hb, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    ring

/-- For a nonzero element `x` of a DVR `B` with uniformizer `π` and `addVal B x = n`,
`Ideal.span {x} = Ideal.span {π ^ n}`. -/
lemma dvr_ideal_span_eq_span_pow {π : B} (hπ : Irreducible π) {x : B} {n : ℕ}
    (hx : IsDiscreteValuationRing.addVal B x = (n : ℕ∞)) :
    Ideal.span ({x} : Set B) = Ideal.span ({π ^ n} : Set B) := by
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, IsDiscreteValuationRing.addVal_zero] at hx
    exact ENat.top_ne_natCast n hx
  obtain ⟨m, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx0 hπ
  have hm : m = n := by
    rw [IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_eq_zero_of_unit u,
      zero_add, hπ.addVal_pow] at hx
    exact Nat.cast_injective hx
  subst hm
  rw [mul_comm, Ideal.span_singleton_mul_right_unit u.isUnit]

/-- A principal ideal generated by `π^n` in a DVR equals `(maximalIdeal B)^n`. -/
lemma dvr_ideal_span_pow_eq_maximalIdeal_pow {π : B} (hπ : Irreducible π) (n : ℕ) :
    Ideal.span ({π ^ n} : Set B) = IsLocalRing.maximalIdeal B ^ n := by
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ,
    Ideal.span_singleton_pow]

/-- In a DVR `B` with uniformizer `π`, the `B`-module `B ⧸ (π^n)` has length `n`. -/
lemma dvr_length_quotient_span_pow {π : B} (hπ : Irreducible π) (n : ℕ) :
    Module.length B (B ⧸ Ideal.span ({π ^ n} : Set B)) = (n : ℕ∞) := by
  induction n with
  | zero =>
    rw [pow_zero, Ideal.span_singleton_one, Nat.cast_zero]
    exact Module.length_eq_zero_iff.mpr (Ideal.Quotient.subsingleton_iff.mpr rfl)
  | succ n ih =>
    have hle : Ideal.span ({π ^ (n + 1)} : Set B) ≤ Ideal.span ({π ^ n} : Set B) := by
      rw [Ideal.span_singleton_le_span_singleton, pow_succ]
      exact dvd_mul_right _ _
    let I : Ideal B := Ideal.span ({π ^ (n + 1)} : Set B)
    let J : Ideal B := Ideal.span ({π ^ n} : Set B)
    let subJ : Submodule B (B ⧸ I) := Submodule.map I.mkQ J
    -- Quotient `(B ⧸ I) ⧸ subJ ≃ₗ[B] B ⧸ J`
    have hq_iso : ((B ⧸ I) ⧸ subJ) ≃ₗ[B] (B ⧸ J) :=
      Submodule.quotientQuotientEquivQuotient I J hle
    -- Kernel `subJ ≃ₗ[B] B ⧸ maximalIdeal B`
    let f : B →ₗ[B] (B ⧸ I) :=
      { toFun := fun b => I.mkQ (π ^ n * b)
        map_add' := fun a b => by rw [mul_add, map_add]
        map_smul' := fun r a => by
          simp only [RingHom.id_apply, smul_eq_mul]
          rw [show π ^ n * (r * a) = r • (π ^ n * a) by simp [smul_eq_mul]; ring, map_smul] }
    have hker : LinearMap.ker f = IsLocalRing.maximalIdeal B := by
      ext b
      simp only [LinearMap.mem_ker, f, LinearMap.coe_mk, AddHom.coe_mk, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, I, Ideal.mem_span_singleton,
        (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ]
      rw [pow_succ]
      exact mul_dvd_mul_iff_left (pow_ne_zero n hπ.ne_zero)
    have hrange : LinearMap.range f = subJ := by
      ext y
      simp only [LinearMap.mem_range, f, LinearMap.coe_mk, AddHom.coe_mk, subJ, Submodule.mem_map,
        J, Ideal.mem_span_singleton]
      constructor
      · rintro ⟨b, rfl⟩
        exact ⟨π ^ n * b, ⟨b, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
        exact ⟨b, rfl⟩
    have hsub_iso : (B ⧸ IsLocalRing.maximalIdeal B) ≃ₗ[B] subJ :=
      (Submodule.quotEquivOfEq _ _ hker.symm).trans
        ((f.quotKerEquivRange).trans (LinearEquiv.ofEq _ _ hrange))
    have hsimple : IsSimpleModule B (B ⧸ IsLocalRing.maximalIdeal B) := by
      rw [isSimpleModule_iff_quot_maximal]
      exact ⟨IsLocalRing.maximalIdeal B, inferInstance, Nonempty.intro (LinearEquiv.refl B _)⟩
    have hlen_sub : Module.length B subJ = 1 := by
      rw [← hsub_iso.length_eq]
      exact Module.length_eq_one_iff.mpr hsimple
    have hexact : Function.Exact subJ.subtype subJ.mkQ := by
      rw [LinearMap.exact_iff, Submodule.ker_mkQ, Submodule.range_subtype]
    have hadd := Module.length_eq_add_of_exact subJ.subtype subJ.mkQ
      Subtype.val_injective (Submodule.mkQ_surjective subJ) hexact
    rw [hadd, hlen_sub, hq_iso.length_eq, ih, Nat.cast_succ, add_comm]

/-- For any nonzero element `x` of a DVR `B`, `Module.length B (B ⧸ Ideal.span {x}) = addVal B x`. -/
lemma dvr_length_quotient_span {x : B} (hx : x ≠ 0) :
    Module.length B (B ⧸ Ideal.span ({x} : Set B)) = IsDiscreteValuationRing.addVal B x := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible B
  have hv : IsDiscreteValuationRing.addVal B x ≠ ⊤ := by
    rw [ne_eq, IsDiscreteValuationRing.addVal_eq_top_iff]
    exact hx
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hv
  rw [← hn, dvr_ideal_span_eq_span_pow hπ hn.symm, dvr_length_quotient_span_pow hπ n]

omit [IsDomain B] [IsDiscreteValuationRing B] in
/-- Any ring automorphism of a DVR preserves irreducibles. -/
lemma dvr_irreducible_map_ringEquiv (e : B ≃+* B) {π : B} (hπ : Irreducible π) :
    Irreducible (e π) := by
  refine ⟨fun hu => hπ.not_isUnit ?_, fun a b hab => ?_⟩
  · have h := hu.map e.symm.toRingHom
    simpa using h
  · have h1 : π = e.symm a * e.symm b := by
      rw [← map_mul, ← hab, RingEquiv.symm_apply_apply]
    rcases hπ.isUnit_or_isUnit h1 with ha | hb
    · left; simpa using ha.map e.toRingHom
    · right; simpa using hb.map e.toRingHom

/-- Any ring automorphism of a DVR preserves `addVal`. -/
lemma dvr_addVal_map_ringEquiv (e : B ≃+* B) (x : B) :
    IsDiscreteValuationRing.addVal B (e x) = IsDiscreteValuationRing.addVal B x := by
  by_cases hx : x = 0
  · simp [hx]
  · obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible B
    obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx hπ
    have heπ : Irreducible (e π) := dvr_irreducible_map_ringEquiv e hπ
    have heu : IsUnit (e u) := u.isUnit.map e.toRingHom
    have heu0 : IsDiscreteValuationRing.addVal B (e u) = 0 := by
      simpa using IsDiscreteValuationRing.addVal_eq_zero_of_unit heu.unit
    rw [map_mul, map_pow, IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_mul,
      heu0, IsDiscreteValuationRing.addVal_eq_zero_of_unit u, zero_add, zero_add,
      heπ.addVal_pow, hπ.addVal_pow]

/-- Any `k`-algebra automorphism of `B` preserves `addVal`. -/
lemma dvr_addVal_map_algEquiv (σ : B ≃ₐ[k] B) (x : B) :
    IsDiscreteValuationRing.addVal B (σ x) = IsDiscreteValuationRing.addVal B x :=
  dvr_addVal_map_ringEquiv σ.toRingEquiv x

/-- For any `k`-algebra automorphism `σ : B ≃ₐ[k] B` of a DVR `B` with `k ↠ ResidueField B` and
any uniformizer `π`, every element `a : B` satisfies `σ a - a ∈ Ideal.span {σ π - π}`. -/
lemma dvr_sub_mem_span_uniformizer
    (hres : Function.Surjective (algebraMap k (IsLocalRing.ResidueField B)))
    (σ : B ≃ₐ[k] B) {π : B} (hπ : Irreducible π) (a : B) :
    σ a - a ∈ Ideal.span ({σ π - π} : Set B) := by
  by_cases hfix : σ π - π = 0
  · have hσπ : σ π = π := sub_eq_zero.mp hfix
    have hall : ∀ n : ℕ, σ a - a ∈ Ideal.span ({π ^ n} : Set B) := by
      intro n
      obtain ⟨P, b, rfl⟩ := dvr_exists_poly_add_pow hres hπ n a
      have hP : σ (Polynomial.aeval π P) = Polynomial.aeval π P := by
        rw [← Polynomial.aeval_algHom_apply, hσπ]
      rw [map_add, map_mul, map_pow, hP, hσπ]
      have hsub : Polynomial.aeval π P + π ^ n * σ b - (Polynomial.aeval π P + π ^ n * b) =
          π ^ n * (σ b - b) := by ring
      rw [hsub]
      exact Ideal.mem_span_singleton.mpr ⟨σ b - b, rfl⟩
    have ha0 : σ a - a = 0 := by
      by_contra hne
      have hv : IsDiscreteValuationRing.addVal B (σ a - a) ≠ ⊤ := by
        rw [ne_eq, IsDiscreteValuationRing.addVal_eq_top_iff]; exact hne
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hv
      have hmem := hall (m + 1)
      rw [Ideal.mem_span_singleton] at hmem
      obtain ⟨r, hr⟩ := hmem
      have hge : ((m + 1 : ℕ) : ℕ∞) ≤ IsDiscreteValuationRing.addVal B (σ a - a) := by
        rw [hr, IsDiscreteValuationRing.addVal_mul, hπ.addVal_pow]
        exact le_self_add
      rw [← hm] at hge
      have hle : m + 1 ≤ m := Nat.cast_le.mp hge
      omega
    rw [ha0]
    exact Ideal.zero_mem _
  · have hv : IsDiscreteValuationRing.addVal B (σ π - π) ≠ ⊤ := by
      rw [ne_eq, IsDiscreteValuationRing.addVal_eq_top_iff]; exact hfix
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hv
    have hspan : Ideal.span ({σ π - π} : Set B) = Ideal.span ({π ^ n} : Set B) :=
      dvr_ideal_span_eq_span_pow hπ hn.symm
    obtain ⟨P, b, rfl⟩ := dvr_exists_poly_add_pow hres hπ n a
    let I : Ideal B := Ideal.span ({σ π - π} : Set B)
    let q : B →+* B ⧸ I := Ideal.Quotient.mk I
    have hqπ : q (σ π) = q π := by
      rw [← sub_eq_zero, ← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    have hqP : q (σ (Polynomial.aeval π P)) = q (Polynomial.aeval π P) := by
      rw [← Polynomial.aeval_algHom_apply]
      induction P using Polynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
      | monomial m c =>
        simp only [Polynomial.aeval_monomial, map_mul, map_pow, hqπ]
    have hσb : σ (π ^ n * b) ∈ I := by
      rw [map_mul, map_pow]
      have hσπn : (σ π) ^ n ∈ I := by
        change (σ π) ^ n ∈ Ideal.span ({σ π - π} : Set B)
        rw [hspan, dvr_ideal_span_pow_eq_maximalIdeal_pow hπ n]
        have hmem_m : σ π ∈ IsLocalRing.maximalIdeal B :=
          (IsLocalRing.mem_maximalIdeal (σ π)).mpr
            (dvr_irreducible_map_ringEquiv σ.toRingEquiv hπ).not_isUnit
        exact Ideal.pow_mem_pow hmem_m n
      exact Ideal.mul_mem_right _ I hσπn
    have hπb : π ^ n * b ∈ I := by
      change π ^ n * b ∈ Ideal.span ({σ π - π} : Set B)
      rw [hspan]
      exact Ideal.mem_span_singleton.mpr ⟨b, rfl⟩
    have hqσb : q (σ (π ^ n * b)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hσb
    have hqπb : q (π ^ n * b) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hπb
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change q (σ (Polynomial.aeval π P + π ^ n * b) - (Polynomial.aeval π P + π ^ n * b)) = 0
    rw [map_sub, map_add, map_add, map_add, hqP, hqσb, hqπb, add_zero, sub_self]

/-- For any `k`-algebra automorphism `σ` of `B` and uniformizer `π`,
`addVal B (σ π - π) ≤ addVal B (σ a - a)` for all `a : B`. -/
lemma dvr_addVal_sub_le
    (hres : Function.Surjective (algebraMap k (IsLocalRing.ResidueField B)))
    (σ : B ≃ₐ[k] B) {π : B} (hπ : Irreducible π) (a : B) :
    IsDiscreteValuationRing.addVal B (σ π - π) ≤ IsDiscreteValuationRing.addVal B (σ a - a) := by
  have hmem := dvr_sub_mem_span_uniformizer hres σ hπ a
  rw [Ideal.mem_span_singleton] at hmem
  obtain ⟨r, hr⟩ := hmem
  rw [hr, IsDiscreteValuationRing.addVal_mul]
  exact le_self_add

/-- A non-identity `k`-algebra automorphism of `B` moves every uniformizer `π`. -/
lemma dvr_sub_uniformizer_ne_zero
    (hres : Function.Surjective (algebraMap k (IsLocalRing.ResidueField B)))
    {σ : B ≃ₐ[k] B} (hσ : σ ≠ AlgEquiv.refl) {π : B} (hπ : Irreducible π) :
    σ π - π ≠ 0 := by
  intro h0
  apply hσ
  ext a
  have hmem := dvr_sub_mem_span_uniformizer hres σ hπ a
  rw [h0, Ideal.span_singleton_zero, Ideal.mem_bot, sub_eq_zero] at hmem
  exact hmem

/-- `addVal B (σ π - π)` is independent of the choice of uniformizer `π`. -/
lemma dvr_addVal_sub_uniformizer_eq
    (hres : Function.Surjective (algebraMap k (IsLocalRing.ResidueField B)))
    (σ : B ≃ₐ[k] B) {π₁ π₂ : B} (hπ₁ : Irreducible π₁) (hπ₂ : Irreducible π₂) :
    IsDiscreteValuationRing.addVal B (σ π₁ - π₁) =
      IsDiscreteValuationRing.addVal B (σ π₂ - π₂) :=
  le_antisymm (dvr_addVal_sub_le hres σ hπ₁ π₂) (dvr_addVal_sub_le hres σ hπ₂ π₁)

/-- The **fixed-point multiplicity** `i(σ) = v_B(σ(π) - π)` of a `k`-algebra automorphism `σ`
of a DVR `B` (returns `0` when `σ = 1` via `ENat.toNat ⊤ = 0`, and `≥ 1` when `σ ≠ 1`). -/
def dvrFixedPointMult (σ : B ≃ₐ[k] B) : ℕ :=
  (IsDiscreteValuationRing.addVal B
    (σ (IsDiscreteValuationRing.exists_irreducible B).choose -
      (IsDiscreteValuationRing.exists_irreducible B).choose)).toNat

/-- Computing `dvrFixedPointMult σ` using any uniformizer `π`. -/
lemma dvrFixedPointMult_eq_addVal_toNat
    (hres : Function.Surjective (algebraMap k (IsLocalRing.ResidueField B)))
    (σ : B ≃ₐ[k] B) {π : B} (hπ : Irreducible π) :
    dvrFixedPointMult σ = (IsDiscreteValuationRing.addVal B (σ π - π)).toNat := by
  unfold dvrFixedPointMult
  rw [dvr_addVal_sub_uniformizer_eq hres σ (IsDiscreteValuationRing.exists_irreducible B).choose_spec hπ]

/-- For `σ ≠ 1`, `addVal B (σ π - π)` equals `(dvrFixedPointMult σ : ℕ∞)`. -/
lemma dvr_addVal_sub_eq_fixedPointMult
    (hres : Function.Surjective (algebraMap k (IsLocalRing.ResidueField B)))
    {σ : B ≃ₐ[k] B} (hσ : σ ≠ AlgEquiv.refl) {π : B} (hπ : Irreducible π) :
    IsDiscreteValuationRing.addVal B (σ π - π) = (dvrFixedPointMult σ : ℕ∞) := by
  rw [dvrFixedPointMult_eq_addVal_toNat hres σ hπ, ENat.natCast_toNat]
  rw [ne_eq, IsDiscreteValuationRing.addVal_eq_top_iff]
  exact dvr_sub_uniformizer_ne_zero hres hσ hπ

/-- Every non-identity `k`-automorphism of `B` has fixed-point multiplicity `≥ 1`. -/
lemma dvrFixedPointMult_pos
    (hres : Function.Surjective (algebraMap k (IsLocalRing.ResidueField B)))
    {σ : B ≃ₐ[k] B} (hσ : σ ≠ AlgEquiv.refl) :
    1 ≤ dvrFixedPointMult σ := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible B
  have hv_eq := dvr_addVal_sub_eq_fixedPointMult hres hσ hπ
  have hmem : σ π - π ∈ IsLocalRing.maximalIdeal B := by
    refine Ideal.sub_mem _ ?_ ?_
    · exact (IsLocalRing.mem_maximalIdeal (σ π)).mpr
        (dvr_irreducible_map_ringEquiv σ.toRingEquiv hπ).not_isUnit
    · exact (IsLocalRing.mem_maximalIdeal π).mpr hπ.not_isUnit
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ, Ideal.mem_span_singleton] at hmem
  obtain ⟨r, hr⟩ := hmem
  have hge : (1 : ℕ∞) ≤ IsDiscreteValuationRing.addVal B (σ π - π) := by
    rw [hr, IsDiscreteValuationRing.addVal_mul, dvr_addVal_uniformizer hπ]
    exact le_self_add
  rw [hv_eq] at hge
  exact Nat.cast_le.mp hge

/-- `dvrFixedPointMult σ.symm = dvrFixedPointMult σ`. -/
lemma dvrFixedPointMult_symm
    (hres : Function.Surjective (algebraMap k (IsLocalRing.ResidueField B)))
    (σ : B ≃ₐ[k] B) :
    dvrFixedPointMult σ.symm = dvrFixedPointMult σ := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible B
  rw [dvrFixedPointMult_eq_addVal_toNat hres σ.symm hπ,
    dvrFixedPointMult_eq_addVal_toNat hres σ hπ]
  congr 1
  have h1 : IsDiscreteValuationRing.addVal B (σ.symm π - π) =
      IsDiscreteValuationRing.addVal B (σ (σ.symm π - π)) :=
    (dvr_addVal_map_algEquiv σ _).symm
  rw [h1, map_sub, AlgEquiv.apply_symm_apply, ← neg_sub, dvr_addVal_neg]

/-- Conjugation preserves `dvrFixedPointMult`. -/
lemma dvrFixedPointMult_conj
    (hres : Function.Surjective (algebraMap k (IsLocalRing.ResidueField B)))
    (σ τ : B ≃ₐ[k] B) :
    dvrFixedPointMult (τ.symm.trans (σ.trans τ)) = dvrFixedPointMult σ := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible B
  have hπ' : Irreducible (τ.symm π) := dvr_irreducible_map_ringEquiv τ.symm.toRingEquiv hπ
  rw [dvrFixedPointMult_eq_addVal_toNat hres _ hπ,
    dvrFixedPointMult_eq_addVal_toNat hres σ hπ']
  congr 1
  have h1 : (τ.symm.trans (σ.trans τ)) π - π = τ (σ (τ.symm π) - τ.symm π) := by
    simp [map_sub]
  rw [h1, dvr_addVal_map_algEquiv]

/-- The fixed-point multiplicity equals the module length `length_B (B ⧸ (σ π - π))`. -/
lemma dvr_length_quotient_sub_eq_fixedPointMult
    (hres : Function.Surjective (algebraMap k (IsLocalRing.ResidueField B)))
    {σ : B ≃ₐ[k] B} (hσ : σ ≠ AlgEquiv.refl) {π : B} (hπ : Irreducible π) :
    (Module.length B (B ⧸ Ideal.span ({σ π - π} : Set B))).toNat = dvrFixedPointMult σ := by
  rw [dvr_length_quotient_span (dvr_sub_uniformizer_ne_zero hres hσ hπ),
    dvrFixedPointMult_eq_addVal_toNat hres σ hπ]

/-- The `i`-th lower ramification subgroup of a finite group `G` acting on a DVR `B`
over `k`: `g ∈ G_i ↔ ∀ a : B, i + 1 ≤ addVal B (act g a - a)`. -/
def dvrLowerRamificationSubgroup
    {G : Type*} [Group G] (act : G →* (B ≃ₐ[k] B)) (i : ℕ) : Subgroup G where
  carrier := {g : G | ∀ a : B, ((i + 1 : ℕ) : ℕ∞) ≤ IsDiscreteValuationRing.addVal B (act g a - a)}
  one_mem' := fun a => by
    simp only [map_one, AlgEquiv.one_apply, sub_self, IsDiscreteValuationRing.addVal_zero, le_top]
  mul_mem' := fun {g₁ g₂} hg₁ hg₂ a => by
    have hsplit : act (g₁ * g₂) a - a = act g₁ (act g₂ a - a) + (act g₁ a - a) := by
      simp only [map_mul, AlgEquiv.mul_apply, map_sub]
      ring
    rw [hsplit]
    refine le_trans (le_min ?_ (hg₁ a)) IsDiscreteValuationRing.addVal_add
    rw [dvr_addVal_map_algEquiv]
    exact hg₂ a
  inv_mem' := fun {g} hg a => by
    have h1 : IsDiscreteValuationRing.addVal B (act g⁻¹ a - a) =
        IsDiscreteValuationRing.addVal B (act g (act g⁻¹ a - a)) :=
      (dvr_addVal_map_algEquiv (act g) _).symm
    rw [h1, map_sub, ← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      AlgEquiv.one_apply, ← neg_sub, dvr_addVal_neg]
    exact hg a

/-- Membership in `dvrLowerRamificationSubgroup` expressed via `dvrFixedPointMult`. -/
lemma mem_dvrLowerRamificationSubgroup_iff
    (hres : Function.Surjective (algebraMap k (IsLocalRing.ResidueField B)))
    {G : Type*} [Group G] (act : G →* (B ≃ₐ[k] B)) (hfaith : Function.Injective act)
    (i : ℕ) (g : G) :
    g ∈ dvrLowerRamificationSubgroup act i ↔
      g = 1 ∨ i + 1 ≤ dvrFixedPointMult (act g) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible B
  constructor
  · intro hg
    by_cases h1 : g = 1
    · exact Or.inl h1
    · right
      have hne : act g ≠ AlgEquiv.refl := fun heq => h1 (hfaith (heq.trans (map_one act).symm))
      have hge := hg π
      rw [dvr_addVal_sub_eq_fixedPointMult hres hne hπ] at hge
      exact Nat.cast_le.mp hge
  · rintro (rfl | hle) a
    · simp only [map_one, AlgEquiv.one_apply, sub_self, IsDiscreteValuationRing.addVal_zero, le_top]
    · by_cases h1 : g = 1
      · subst h1
        simp only [map_one, AlgEquiv.one_apply, sub_self, IsDiscreteValuationRing.addVal_zero, le_top]
      · have hne : act g ≠ AlgEquiv.refl := fun heq => h1 (hfaith (heq.trans (map_one act).symm))
        refine le_trans ?_ (dvr_addVal_sub_le hres (act g) hπ a)
        rw [dvr_addVal_sub_eq_fixedPointMult hres hne hπ]
        exact Nat.cast_le.mpr hle

/-- Each lower ramification subgroup is normal in `G`. -/
lemma dvrLowerRamificationSubgroup_normal
    {G : Type*} [Group G] (act : G →* (B ≃ₐ[k] B)) (i : ℕ) :
    (dvrLowerRamificationSubgroup act i).Normal where
  conj_mem g hg h := by
    intro a
    have hsplit : act (h * g * h⁻¹) a - a = act h (act g (act h⁻¹ a) - act h⁻¹ a) := by
      have hhh : act h (act h⁻¹ a) = a := by
        rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply]
      rw [map_sub, hhh, map_mul, map_mul, AlgEquiv.mul_apply, AlgEquiv.mul_apply]
    rw [hsplit, dvr_addVal_map_algEquiv]
    exact hg (act h⁻¹ a)

/-- Helper for the wild inertia `p`-group property: if `σ : B ≃ₐ[k] B` has
`addVal B (σ π - π) ≥ m` with `m ≥ 2`, then `Δ := σ - id` raises valuation by at least `m - 1`. -/
private lemma dvr_sub_addVal_ge_add
    (hres : Function.Surjective (algebraMap k (IsLocalRing.ResidueField B)))
    (σ : B ≃ₐ[k] B) {π : B} (hπ : Irreducible π) {m : ℕ} (hm : 2 ≤ m)
    (hσm : (m : ℕ∞) ≤ IsDiscreteValuationRing.addVal B (σ π - π)) (x : B) :
    IsDiscreteValuationRing.addVal B x + ((m - 1 : ℕ) : ℕ∞) ≤
      IsDiscreteValuationRing.addVal B (σ x - x) := by
  by_cases hx : x = 0
  · simp [hx]
  · obtain ⟨r, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx hπ
    have hvx : IsDiscreteValuationRing.addVal B ((u : B) * π ^ r) = (r : ℕ∞) := by
      rw [IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_eq_zero_of_unit u,
        zero_add, hπ.addVal_pow]
    rw [hvx]
    have hsplit : σ ((u : B) * π ^ r) - (u : B) * π ^ r =
        (σ (u : B) - (u : B)) * σ (π ^ r) + (u : B) * (σ (π ^ r) - π ^ r) := by
      rw [map_mul]; ring
    rw [hsplit]
    refine le_trans (le_min ?_ ?_) IsDiscreteValuationRing.addVal_add
    · rw [IsDiscreteValuationRing.addVal_mul, dvr_addVal_map_algEquiv, hπ.addVal_pow]
      have h1 : (m : ℕ∞) ≤ IsDiscreteValuationRing.addVal B (σ (u : B) - (u : B)) :=
        hσm.trans (dvr_addVal_sub_le hres σ hπ (u : B))
      have hm1 : ((m - 1 : ℕ) : ℕ∞) ≤ (m : ℕ∞) := Nat.cast_le.mpr (Nat.sub_le m 1)
      calc (r : ℕ∞) + ((m - 1 : ℕ) : ℕ∞)
          = ((m - 1 : ℕ) : ℕ∞) + (r : ℕ∞) := add_comm _ _
        _ ≤ (m : ℕ∞) + (r : ℕ∞) := add_le_add hm1 le_rfl
        _ ≤ IsDiscreteValuationRing.addVal B (σ (u : B) - (u : B)) + (r : ℕ∞) :=
            add_le_add h1 le_rfl
    · rw [IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_eq_zero_of_unit u,
        zero_add]
      rcases r with _ | r
      · simp
      · have hfac : σ (π ^ (r + 1)) - π ^ (r + 1) =
            (σ π - π) * ∑ j ∈ Finset.range (r + 1), (σ π) ^ j * π ^ (r - j) := by
          rw [map_pow]
          have h := geom_sum₂_mul (σ π) π (r + 1)
          rw [mul_comm] at h
          rw [← h]
          simp only [Nat.add_sub_cancel]
        rw [hfac, IsDiscreteValuationRing.addVal_mul]
        have hsum_ge : (r : ℕ∞) ≤
            IsDiscreteValuationRing.addVal B (∑ j ∈ Finset.range (r + 1), (σ π) ^ j * π ^ (r - j)) := by
          refine dvr_addVal_sum_ge _ _ (r : ℕ∞) fun j hj => ?_
          have hj' : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have h1 : IsDiscreteValuationRing.addVal B ((σ π) ^ j) = (j : ℕ∞) :=
            (dvr_irreducible_map_ringEquiv σ.toRingEquiv hπ).addVal_pow (n := j)
          have h2 : IsDiscreteValuationRing.addVal B (π ^ (r - j)) = ((r - j : ℕ) : ℕ∞) :=
            hπ.addVal_pow (n := r - j)
          rw [IsDiscreteValuationRing.addVal_mul, h1, h2, ← Nat.cast_add, Nat.add_sub_of_le hj']
        have hcast : ((r + 1 : ℕ) : ℕ∞) + ((m - 1 : ℕ) : ℕ∞) = (m : ℕ∞) + (r : ℕ∞) := by
          norm_cast
          omega
        rw [hcast]
        exact add_le_add hσm hsum_ge

/-- Iterating `Δ = σ - id` in `Module.End k B` raises valuation by at least `j * (m - 1)`. -/
private lemma dvr_iter_sub_addVal_ge
    (hres : Function.Surjective (algebraMap k (IsLocalRing.ResidueField B)))
    (σ : B ≃ₐ[k] B) {π : B} (hπ : Irreducible π) {m : ℕ} (hm : 2 ≤ m)
    (hσm : (m : ℕ∞) ≤ IsDiscreteValuationRing.addVal B (σ π - π)) :
    ∀ (j : ℕ) (x : B),
      IsDiscreteValuationRing.addVal B x + ((j * (m - 1) : ℕ) : ℕ∞) ≤
        IsDiscreteValuationRing.addVal B ((((σ.toLinearMap - (1 : Module.End k B)) ^ j : Module.End k B) x)) := by
  let Δ : Module.End k B := σ.toLinearMap - 1
  intro j
  induction j with
  | zero =>
    intro x
    change IsDiscreteValuationRing.addVal B x + ((0 * (m - 1) : ℕ) : ℕ∞) ≤
      IsDiscreteValuationRing.addVal B ((Δ ^ 0) x)
    simp
  | succ j ih =>
    intro x
    change IsDiscreteValuationRing.addVal B x + (((j + 1) * (m - 1) : ℕ) : ℕ∞) ≤
      IsDiscreteValuationRing.addVal B ((Δ ^ (j + 1)) x)
    rw [pow_succ', Module.End.mul_apply]
    have hstep := dvr_sub_addVal_ge_add hres σ hπ hm hσm ((Δ ^ j) x)
    have hgoal : Δ ((Δ ^ j) x) = σ ((Δ ^ j) x) - (Δ ^ j) x := rfl
    rw [hgoal]
    have hmul : (((j + 1) * (m - 1) : ℕ) : ℕ∞) =
        ((j * (m - 1) : ℕ) : ℕ∞) + ((m - 1 : ℕ) : ℕ∞) := by
      rw [Nat.add_mul, one_mul, Nat.cast_add]
    rw [hmul, ← add_assoc]
    exact (add_le_add (ih x) le_rfl).trans hstep

/-- In characteristic `p`, if `σ ∈ G_1 \ {1}`, then `addVal B (σ^p(π) - π) > addVal B (σ(π) - π)`. -/
private lemma dvr_pow_prime_addVal_gt
    {p : ℕ} [hp : Fact p.Prime] [CharP k p]
    (hres : Function.Surjective (algebraMap k (IsLocalRing.ResidueField B)))
    (σ : B ≃ₐ[k] B) {π : B} (hπ : Irreducible π) {m : ℕ} (hm : 2 ≤ m)
    (hσm : (m : ℕ∞) ≤ IsDiscreteValuationRing.addVal B (σ π - π)) :
    ((m + 1 : ℕ) : ℕ∞) ≤ IsDiscreteValuationRing.addVal B ((σ ^ p) π - π) := by
  let S : Module.End k B := σ.toLinearMap
  let Δ : Module.End k B := S - 1
  have hS_eq : S = 1 + Δ := by
    ext x; simp [S, Δ]
  have hcomm : Commute (1 : Module.End k B) Δ := Commute.one_left Δ
  have hpow_alg : ∀ n : ℕ, (σ ^ n).toLinearMap = S ^ n := by
    intro n
    induction n with
    | zero => ext x; rfl
    | succ n ih =>
      rw [pow_succ, pow_succ]
      ext x
      change (σ ^ n) (σ x) = (S ^ n) (S x)
      rw [← ih]
      rfl
  have hbinom : S ^ p = 1 + Δ ^ p := by
    rw [hS_eq, hcomm.add_pow]
    have hrange : Finset.range (p + 1) = insert p (insert 0 (Finset.Ioo 0 p)) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]
      have hp0 := hp.out.pos
      omega
    have hp_not : p ∉ insert 0 (Finset.Ioo 0 p) := by
      simp only [Finset.mem_insert, Finset.mem_Ioo]
      have hp0 := hp.out.pos
      omega
    have h0_not : (0 : ℕ) ∉ Finset.Ioo 0 p := by simp
    rw [hrange, Finset.sum_insert hp_not, Finset.sum_insert h0_not]
    have hmid : ∑ j ∈ Finset.Ioo 0 p,
        (1 : Module.End k B) ^ j * Δ ^ (p - j) * (p.choose j : Module.End k B) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      obtain ⟨hj0, hjp⟩ := Finset.mem_Ioo.mp hj
      have hdvd : p ∣ p.choose j := hp.out.dvd_choose_self hj0.ne' hjp
      ext x
      simp only [Module.End.mul_apply, LinearMap.zero_apply]
      have hcast : ((p.choose j : Module.End k B) x) = ((p.choose j : k) • x) := by
        rw [← nsmul_one, LinearMap.smul_apply, Module.End.one_apply, Nat.cast_smul_eq_nsmul]
      rw [hcast, (CharP.cast_eq_zero_iff k p _).mpr hdvd, zero_smul, map_zero, map_zero]
    rw [hmid, add_zero, Nat.choose_self, Nat.choose_zero_right, Nat.sub_self, Nat.sub_zero,
      pow_zero, one_pow, pow_zero, Nat.cast_one, mul_one, mul_one, one_mul, mul_one, add_comm]
  have hdiff : (σ ^ p) π - π = (Δ ^ p) π := by
    have h2 : (σ ^ p) π = (1 + Δ ^ p) π := by
      change (σ ^ p).toLinearMap π = _
      rw [hpow_alg, hbinom]
    rw [h2, LinearMap.add_apply, Module.End.one_apply, add_sub_cancel_left]
  rw [hdiff]
  have hge := dvr_iter_sub_addVal_ge hres σ hπ hm hσm p π
  rw [dvr_addVal_uniformizer hπ] at hge
  have hlt : ((m + 1 : ℕ) : ℕ∞) ≤ (1 : ℕ∞) + ((p * (m - 1) : ℕ) : ℕ∞) := by
    have hp2 : 2 ≤ p := hp.out.two_le
    have hmul2 : 2 * (m - 1) ≤ p * (m - 1) := Nat.mul_le_mul_right (m - 1) hp2
    norm_cast
    omega
  exact hlt.trans hge

/-- In characteristic `p`, the first ramification subgroup `G_1` is a `p`-group. -/
lemma dvrLowerRamificationSubgroup_one_isPGroup
    {p : ℕ} [hp : Fact p.Prime] [CharP k p]
    (hres : Function.Surjective (algebraMap k (IsLocalRing.ResidueField B)))
    {G : Type*} [Group G] [Finite G] (act : G →* (B ≃ₐ[k] B)) (hfaith : Function.Injective act) :
    IsPGroup p (dvrLowerRamificationSubgroup act 1) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible B
  let M : ℕ := Finset.univ.sup (fun g : G => dvrFixedPointMult (act g))
  have hleM : ∀ g : G, dvrFixedPointMult (act g) ≤ M := fun g =>
    Finset.le_sup (f := fun g : G => dvrFixedPointMult (act g)) (Finset.mem_univ g)
  have hpow_one : ∀ (d : ℕ) (g : G), g ∈ dvrLowerRamificationSubgroup act 1 →
      (g = 1 ∨ M + 1 - dvrFixedPointMult (act g) ≤ d) → ∃ n : ℕ, g ^ (p ^ n) = 1 := by
    intro d
    induction d with
    | zero =>
      intro g _ hcase
      rcases hcase with rfl | hle
      · exact ⟨0, by simp⟩
      · exfalso
        have := hleM g
        omega
    | succ d ih =>
      intro g hg hcase
      by_cases h1 : g = 1
      · exact ⟨0, by simp [h1]⟩
      · have h2 : 2 ≤ dvrFixedPointMult (act g) := by
          have := (mem_dvrLowerRamificationSubgroup_iff hres act hfaith 1 g).mp hg
          exact this.resolve_left h1
        have hne : act g ≠ AlgEquiv.refl := fun heq => h1 (hfaith (heq.trans (map_one act).symm))
        have hσm : (dvrFixedPointMult (act g) : ℕ∞) ≤
            IsDiscreteValuationRing.addVal B (act g π - π) := by
          rw [dvr_addVal_sub_eq_fixedPointMult hres hne hπ]
        have hgp_val := dvr_pow_prime_addVal_gt (p := p) hres (act g) hπ h2 hσm
        have hgp_mem : g ^ p ∈ dvrLowerRamificationSubgroup act 1 :=
          Subgroup.pow_mem _ hg p
        have hgp_case : g ^ p = 1 ∨ M + 1 - dvrFixedPointMult (act (g ^ p)) ≤ d := by
          by_cases hgp1 : g ^ p = 1
          · exact Or.inl hgp1
          · right
            have hne' : act (g ^ p) ≠ AlgEquiv.refl :=
              fun heq => hgp1 (hfaith (heq.trans (map_one act).symm))
            rw [← map_pow act g p, dvr_addVal_sub_eq_fixedPointMult hres hne' hπ] at hgp_val
            have hgt : dvrFixedPointMult (act g) + 1 ≤ dvrFixedPointMult (act (g ^ p)) :=
              Nat.cast_le.mp hgp_val
            have hbound := hcase.resolve_left h1
            have := hleM g
            omega
        obtain ⟨n, hn⟩ := ih (g ^ p) hgp_mem hgp_case
        refine ⟨n + 1, ?_⟩
        rw [pow_succ', pow_mul, hn]
  intro x
  obtain ⟨n, hn⟩ := hpow_one (M + 1) x.1 x.2 (Or.inr (Nat.sub_le _ _))
  exact ⟨n, Subtype.ext (by simpa using hn)⟩

/-- Package the lower ramification filtration of a finite faithful `k`-automorphism group `G`
of a DVR `B` (over a field `k` of characteristic `p` with `k ↠ ResidueField B`) into a
`Swan.RamificationFiltration G p`. -/
def dvrRamificationFiltration
    {p : ℕ} [hp : Fact p.Prime] [CharP k p]
    (hres : Function.Surjective (algebraMap k (IsLocalRing.ResidueField B)))
    {G : Type*} [Group G] [Finite G]
    (act : G →* (B ≃ₐ[k] B)) (hfaith : Function.Injective act) :
    Swan.RamificationFiltration G p where
  G_sub i := dvrLowerRamificationSubgroup act i
  antitone := fun {i j} hij g hg => by
    rw [mem_dvrLowerRamificationSubgroup_iff hres act hfaith] at hg ⊢
    rcases hg with rfl | hle
    · exact Or.inl rfl
    · exact Or.inr (by omega)
  wild_pGroup := dvrLowerRamificationSubgroup_one_isPGroup hres act hfaith
  bound :=
    letI : Fintype G := Fintype.ofFinite G
    Finset.univ.sup (fun g : G => dvrFixedPointMult (act g))
  vanish i hi := by
    classical
    let _ : Fintype G := Fintype.ofFinite G
    ext g
    simp only [Subgroup.mem_bot]
    rw [mem_dvrLowerRamificationSubgroup_iff hres act hfaith]
    constructor
    · rintro (rfl | hle)
      · rfl
      · exfalso
        have hleM : dvrFixedPointMult (act g) ≤
            Finset.univ.sup (fun g : G => dvrFixedPointMult (act g)) :=
          Finset.le_sup (f := fun g : G => dvrFixedPointMult (act g)) (Finset.mem_univ g)
        omega
    · rintro rfl; exact Or.inl rfl

/-- The `0`-th ramification subgroup of `dvrRamificationFiltration` is the whole group `G`. -/
lemma dvrRamificationFiltration_zero
    {p : ℕ} [Fact p.Prime] [CharP k p]
    (hres : Function.Surjective (algebraMap k (IsLocalRing.ResidueField B)))
    {G : Type*} [Group G] [Finite G]
    (act : G →* (B ≃ₐ[k] B)) (hfaith : Function.Injective act) :
    (dvrRamificationFiltration (p := p) hres act hfaith).G_sub 0 = ⊤ := by
  ext g
  simp only [Subgroup.mem_top, iff_true]
  change g ∈ dvrLowerRamificationSubgroup act 0
  rw [mem_dvrLowerRamificationSubgroup_iff hres act hfaith]
  by_cases h1 : g = 1
  · exact Or.inl h1
  · right
    have hne : act g ≠ AlgEquiv.refl := fun heq => h1 (hfaith (heq.trans (map_one act).symm))
    exact dvrFixedPointMult_pos hres hne

/-- For every non-identity `g : G`, `wildDepth` in `dvrRamificationFiltration` equals
`dvrFixedPointMult (act g) - 1`. -/
lemma wildDepth_dvrRamificationFiltration
    {p : ℕ} [Fact p.Prime] [CharP k p]
    (hres : Function.Surjective (algebraMap k (IsLocalRing.ResidueField B)))
    {G : Type*} [Group G] [Finite G]
    (act : G →* (B ≃ₐ[k] B)) (hfaith : Function.Injective act)
    {g : G} (hg : g ≠ 1) :
    Swan.wildDepth (dvrRamificationFiltration (p := p) hres act hfaith) g =
      dvrFixedPointMult (act g) - 1 := by
  classical
  let F := dvrRamificationFiltration (p := p) hres act hfaith
  have hne : act g ≠ AlgEquiv.refl := fun heq => hg (hfaith (heq.trans (map_one act).symm))
  have hpos : 1 ≤ dvrFixedPointMult (act g) := dvrFixedPointMult_pos hres hne
  have hle_bound : dvrFixedPointMult (act g) ≤ F.bound := by
    let _ : Fintype G := Fintype.ofFinite G
    change dvrFixedPointMult (act g) ≤
      Finset.univ.sup (fun g : G => dvrFixedPointMult (act g))
    exact Finset.le_sup (f := fun g : G => dvrFixedPointMult (act g)) (Finset.mem_univ g)
  have hset : (Finset.Icc 1 F.bound).filter (fun i => g ∈ F.G_sub i) =
      Finset.Icc 1 (dvrFixedPointMult (act g) - 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc]
    change (1 ≤ i ∧ i ≤ F.bound) ∧ g ∈ dvrLowerRamificationSubgroup act i ↔ _
    rw [mem_dvrLowerRamificationSubgroup_iff hres act hfaith]
    constructor
    · rintro ⟨⟨hi1, _⟩, h1 | hle⟩
      · exact absurd h1 hg
      · omega
    · rintro ⟨hi1, hle⟩
      exact ⟨⟨hi1, by omega⟩, Or.inr (by omega)⟩
  change ((Finset.Icc 1 F.bound).filter (fun i => g ∈ F.G_sub i)).card = _
  rw [hset, Nat.card_Icc]
  omega

/-- The sum of `dvrFixedPointMult (act g)` over `g ∈ G \ {1}` equals
`∑ i ∈ Icc 0 F.bound, (|G_i| - 1)`. -/
lemma sum_dvrFixedPointMult_eq_sum_ramification_subgroups
    {p : ℕ} [Fact p.Prime] [CharP k p]
    (hres : Function.Surjective (algebraMap k (IsLocalRing.ResidueField B)))
    {G : Type*} [Group G] [Fintype G]
    (act : G →* (B ≃ₐ[k] B)) (hfaith : Function.Injective act) :
    letI := Classical.decEq G
    let F := dvrRamificationFiltration (p := p) hres act hfaith
    ∑ g ∈ Finset.univ.filter (fun g : G => g ≠ 1), dvrFixedPointMult (act g) =
      ∑ i ∈ Finset.Icc 0 F.bound, (Nat.card (F.G_sub i) - 1) := by
  classical
  dsimp only
  set F := dvrRamificationFiltration (p := p) hres act hfaith
  have hIcc : Finset.Icc 0 F.bound = insert 0 (Finset.Icc 1 F.bound) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have h0not : (0 : ℕ) ∉ Finset.Icc 1 F.bound := by simp
  rw [hIcc, Finset.sum_insert h0not]
  have hG0 : Nat.card (F.G_sub 0) - 1 = (Finset.univ.filter (fun g : G => g ≠ 1)).card := by
    rw [dvrRamificationFiltration_zero (p := p) hres act hfaith]
    have hcard_top : Nat.card (⊤ : Subgroup G) = Fintype.card G := by
      rw [Nat.card_eq_fintype_card, Fintype.card_congr Subgroup.topEquiv.toEquiv]
    rw [hcard_top]
    have hsplit : (Finset.univ : Finset G) = insert 1 (Finset.univ.filter (fun g : G => g ≠ 1)) := by
      ext g; by_cases hg : g = 1 <;> simp [hg]
    have h1not : (1 : G) ∉ Finset.univ.filter (fun g : G => g ≠ 1) := by simp
    have hc := congrArg Finset.card hsplit
    rw [Finset.card_univ, Finset.card_insert_of_notMem h1not] at hc
    omega
  rw [hG0, Swan.sum_card_sub_one_eq_sum_wildDepth F]
  have hwild_sum :
      ∑ g ∈ Finset.univ.filter (fun g : G => g ≠ 1 ∧ g ∈ F.G_sub 1), Swan.wildDepth F g =
      ∑ g ∈ Finset.univ.filter (fun g : G => g ≠ 1), (dvrFixedPointMult (act g) - 1) := by
    have hcongr :
        ∑ g ∈ Finset.univ.filter (fun g : G => g ≠ 1 ∧ g ∈ F.G_sub 1), Swan.wildDepth F g =
        ∑ g ∈ Finset.univ.filter (fun g : G => g ≠ 1 ∧ g ∈ F.G_sub 1),
          (dvrFixedPointMult (act g) - 1) :=
      Finset.sum_congr rfl fun g hg =>
        wildDepth_dvrRamificationFiltration (p := p) hres act hfaith (Finset.mem_filter.mp hg).2.1
    rw [hcongr]
    refine Finset.sum_subset (fun g hg => ?_) (fun g hg hnot => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      exact hg.1
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg hnot
      push Not at hnot
      have hnot1 : g ∉ F.G_sub 1 := hnot hg
      change g ∉ dvrLowerRamificationSubgroup act 1 at hnot1
      rw [mem_dvrLowerRamificationSubgroup_iff hres act hfaith] at hnot1
      push Not at hnot1
      omega
  have hrewrite :
      ∑ g ∈ Finset.univ.filter (fun g : G => g ≠ 1), dvrFixedPointMult (act g) =
      ∑ g ∈ Finset.univ.filter (fun g : G => g ≠ 1), (1 + (dvrFixedPointMult (act g) - 1)) := by
    refine Finset.sum_congr rfl fun g hg => ?_
    have hg1 : g ≠ 1 := (Finset.mem_filter.mp hg).2
    have hne : act g ≠ AlgEquiv.refl := fun heq => hg1 (hfaith (heq.trans (map_one act).symm))
    have hpos := dvrFixedPointMult_pos hres hne
    omega
  rw [hrewrite, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hwild_sum]

/-! ### Kähler Differentials and Hilbert's Different Formula -/

/-- If `B₀ → B` is a monogenic extension `B ≃ₐ[B₀] AdjoinRoot P` for a polynomial `P : B₀[X]`
with generator `π = e (AdjoinRoot.root P)`, then `Ω[B⁄B₀] ≃ₗ[B] B ⧸ Ideal.span {aeval π P'}`. -/
def kaehlerDifferentialEquivQuotDerivative
    {B₀ B : Type*} [CommRing B₀] [CommRing B] [Algebra B₀ B]
    (P : B₀[X]) (π : B) (e : AdjoinRoot P ≃ₐ[B₀] B) (hπ : e (AdjoinRoot.root P) = π) :
    Ω[B⁄B₀] ≃ₗ[B] B ⧸ Ideal.span ({Polynomial.aeval π P.derivative} : Set B) := by
  let I : Ideal B := Ideal.span ({Polynomial.aeval π P.derivative} : Set B)
  have he_comp : ∀ f : B₀[X], e (AdjoinRoot.mk P f) = Polynomial.aeval π f := by
    intro f
    induction f using Polynomial.induction_on' with
    | add f₁ f₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | monomial n r =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
        map_mul, map_pow]
      change e (algebraMap B₀ (AdjoinRoot P) r) * e (AdjoinRoot.root P) ^ n = _
      rw [AlgEquiv.commutes, hπ, Polynomial.aeval_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow]
  have hP_eval : Polynomial.aeval π P = 0 := by
    rw [← he_comp P, AdjoinRoot.mk_self, map_zero]
  have hvanish : ∀ f ∈ Ideal.span ({P} : Set B₀[X]),
      Ideal.Quotient.mk I (Polynomial.aeval π f.derivative) = 0 := by
    intro f hf
    rw [Ideal.mem_span_singleton] at hf
    obtain ⟨q, rfl⟩ := hf
    rw [Polynomial.derivative_mul, map_add, map_mul, map_mul, hP_eval, zero_mul, add_zero,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right _ I (Ideal.subset_span rfl)
  -- Choose polynomial lift for every `b : B`
  have hlift : ∀ b : B, ∃ f : B₀[X], Polynomial.aeval π f = b := fun b => by
    obtain ⟨f, hf⟩ := AdjoinRoot.mk_surjective (e.symm b)
    exact ⟨f, by rw [← he_comp f, hf, AlgEquiv.apply_symm_apply]⟩
  choose liftF hliftF using hlift
  have hmem_ideal : ∀ f g : B₀[X], Polynomial.aeval π f = Polynomial.aeval π g →
      f - g ∈ Ideal.span ({P} : Set B₀[X]) := by
    intro f g hfg
    rw [Ideal.mem_span_singleton, ← AdjoinRoot.mk_eq_zero, map_sub, sub_eq_zero]
    exact e.injective (by rw [he_comp, he_comp, hfg])
  have hderiv_eq_of_aeval_eq : ∀ f g : B₀[X], Polynomial.aeval π f = Polynomial.aeval π g →
      Ideal.Quotient.mk I (Polynomial.aeval π f.derivative) =
        Ideal.Quotient.mk I (Polynomial.aeval π g.derivative) := by
    intro f g hfg
    have h0 := hvanish (f - g) (hmem_ideal f g hfg)
    rw [Polynomial.derivative_sub, map_sub, map_sub, sub_eq_zero] at h0
    exact h0
  let derivB : Derivation B₀ B (B ⧸ I) :=
    { toFun := fun b => Ideal.Quotient.mk I (Polynomial.aeval π (liftF b).derivative)
      map_add' := fun b₁ b₂ => by
        rw [hderiv_eq_of_aeval_eq (liftF (b₁ + b₂)) (liftF b₁ + liftF b₂)
          (by rw [map_add, hliftF, hliftF, hliftF]),
          Polynomial.derivative_add, map_add, map_add]
      map_smul' := fun r b => by
        rw [hderiv_eq_of_aeval_eq (liftF (r • b)) (r • liftF b)
          (by rw [map_smul, hliftF, hliftF]),
          Polynomial.derivative_smul, map_smul, RingHom.id_apply,
          Algebra.smul_def, Algebra.smul_def, map_mul]
        rfl
      map_one_eq_zero' := by
        change Ideal.Quotient.mk I (Polynomial.aeval π (liftF 1).derivative) = 0
        rw [hderiv_eq_of_aeval_eq (liftF 1) 1 (by rw [map_one, hliftF]),
          Polynomial.derivative_one, map_zero, map_zero]
      leibniz' := fun b₁ b₂ => by
        change Ideal.Quotient.mk I (Polynomial.aeval π (liftF (b₁ * b₂)).derivative) =
          b₁ • Ideal.Quotient.mk I (Polynomial.aeval π (liftF b₂).derivative) +
            b₂ • Ideal.Quotient.mk I (Polynomial.aeval π (liftF b₁).derivative)
        rw [hderiv_eq_of_aeval_eq (liftF (b₁ * b₂)) (liftF b₁ * liftF b₂)
          (by rw [map_mul, hliftF, hliftF, hliftF]),
          Polynomial.derivative_mul, map_add, map_mul, map_mul, hliftF, hliftF]
        rw [map_add, add_comm, mul_comm (Polynomial.aeval π (liftF b₁).derivative) b₂]
        rfl }
  have hderivB_aeval : ∀ f : B₀[X],
      derivB (Polynomial.aeval π f) = Ideal.Quotient.mk I (Polynomial.aeval π f.derivative) :=
    fun f => hderiv_eq_of_aeval_eq (liftF (Polynomial.aeval π f)) f (hliftF _)
  have hchain : ∀ f : B₀[X],
      KaehlerDifferential.D B₀ B (Polynomial.aeval π f) =
        Polynomial.aeval π f.derivative • KaehlerDifferential.D B₀ B π := by
    intro f
    induction f using Polynomial.induction_on' with
    | add f₁ f₂ h₁ h₂ =>
      rw [map_add, map_add, Polynomial.derivative_add, map_add, add_smul, h₁, h₂]
    | monomial n r =>
      rw [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Polynomial.aeval_monomial]
      rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, Derivation.leibniz_pow]
      cases n with
      | zero => simp
      | succ n =>
        simp only [Nat.add_sub_cancel, Nat.cast_succ, map_mul, map_add, map_natCast, map_one]
        rw [← Nat.cast_smul_eq_nsmul B, smul_smul, smul_smul]
        congr 1
        rw [Nat.cast_succ]
  let toFun : Ω[B⁄B₀] →ₗ[B] (B ⧸ I) := derivB.liftKaehlerDifferential
  have hD_P : Polynomial.aeval π P.derivative • KaehlerDifferential.D B₀ B π = 0 := by
    rw [← hchain P, hP_eval, map_zero]
  let rawInv : B →ₗ[B] Ω[B⁄B₀] :=
    { toFun := fun b => b • KaehlerDifferential.D B₀ B π
      map_add' := fun a b => add_smul a b _
      map_smul' := fun r a => by simp [smul_smul] }
  have hI_le_ker : I ≤ LinearMap.ker rawInv := by
    rw [Ideal.span_singleton_le_iff_mem]
    exact hD_P
  let invFun : (B ⧸ I) →ₗ[B] Ω[B⁄B₀] := I.liftQ rawInv hI_le_ker
  refine LinearEquiv.ofLinearMap toFun invFun ?_ ?_
  · apply Submodule.linearMap_qext I
    ext
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    change toFun (invFun (I.mkQ 1)) = I.mkQ 1
    dsimp only [invFun]
    rw [Submodule.mkQ_apply, Submodule.liftQ_apply]
    dsimp only [rawInv, LinearMap.coe_mk, AddHom.coe_mk]
    rw [one_smul]
    change toFun (KaehlerDifferential.D B₀ B π) = Ideal.Quotient.mk I 1
    rw [Derivation.liftKaehlerDifferential_comp_D]
    have hπ_aeval : π = Polynomial.aeval π (Polynomial.X : B₀[X]) := by simp
    rw [hπ_aeval, hderivB_aeval, Polynomial.derivative_X, map_one]
  · refine (KaehlerDifferential.linearMapEquivDerivation (R := B₀) (S := B)).injective ?_
    ext b
    change invFun (toFun (KaehlerDifferential.D B₀ B b)) = KaehlerDifferential.D B₀ B b
    rw [Derivation.liftKaehlerDifferential_comp_D]
    rw [← hliftF b, hderivB_aeval]
    change rawInv (Polynomial.aeval π (liftF b).derivative) =
      KaehlerDifferential.D B₀ B (Polynomial.aeval π (liftF b))
    exact (hchain (liftF b)).symm

/-- Unramified base step: if `A → B₀` is a local homomorphism of DVRs over `k` with `B₀`
having `Ω[B₀⁄A]` finitely generated over `B₀`, `k ↠ ResidueField B₀`, and `algebraMap A B₀ π_A`
irreducible in `B₀`, then `Ω[B₀⁄A] = 0`. -/
lemma subsingleton_kaehlerDifferential_of_unramified_dvr
    {A B₀ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing B₀] [IsDomain B₀] [IsDiscreteValuationRing B₀]
    [Algebra k A] [Algebra k B₀] [Algebra A B₀] [IsScalarTower k A B₀]
    [Module.Finite B₀ Ω[B₀⁄A]]
    (hres₀ : Function.Surjective (algebraMap k (IsLocalRing.ResidueField B₀)))
    {π_A : A} (hπ_B₀ : Irreducible (algebraMap A B₀ π_A)) :
    Subsingleton Ω[B₀⁄A] := by
  have htop : (⊤ : Submodule B₀ Ω[B₀⁄A]) ≤ IsLocalRing.maximalIdeal B₀ • ⊤ := by
    conv_lhs => rw [← KaehlerDifferential.span_range_derivation]
    rw [Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    obtain ⟨c, b', hb'⟩ := dvr_exists_const_add_mul_uniformizer hres₀ hπ_B₀ b
    have hD : KaehlerDifferential.D A B₀ b = algebraMap A B₀ π_A • KaehlerDifferential.D A B₀ b' := by
      rw [hb', map_add, IsScalarTower.algebraMap_apply k A B₀ c, Derivation.map_algebraMap, zero_add,
        Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero]
    rw [SetLike.mem_coe, hD]
    exact Submodule.smul_mem_smul
      ((IsLocalRing.mem_maximalIdeal _).mpr hπ_B₀.not_isUnit) Submodule.mem_top
  have hbot : (⊤ : Submodule B₀ Ω[B₀⁄A]) = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (IsLocalRing.maximalIdeal B₀) ⊤
      (Module.Finite.fg_top (R := B₀)) htop (IsLocalRing.maximalIdeal_le_jacobson ⊥)
  refine ⟨fun x y => ?_⟩
  have hx : x ∈ (⊥ : Submodule B₀ Ω[B₀⁄A]) := by rw [← hbot]; trivial
  have hy : y ∈ (⊥ : Submodule B₀ Ω[B₀⁄A]) := by rw [← hbot]; trivial
  rw [Submodule.mem_bot] at hx hy
  rw [hx, hy]

/-- If `Ω[B₀⁄A]` vanishes, then `Ω[B⁄A] ≃ₗ[B] Ω[B⁄B₀]`. -/
def kaehlerDifferentialEquivOfSubsingletonBase
    {A B₀ B : Type*} [CommRing A] [CommRing B₀] [CommRing B]
    [Algebra A B₀] [Algebra B₀ B] [Algebra A B] [IsScalarTower A B₀ B]
    (hsub : Subsingleton Ω[B₀⁄A]) :
    Ω[B⁄A] ≃ₗ[B] Ω[B⁄B₀] := by
  let f := KaehlerDifferential.map A B₀ B B
  have hsurj : Function.Surjective f := KaehlerDifferential.map_surjective A B₀ B
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    have hex := KaehlerDifferential.exact_mapBaseChange_map A B₀ B
    have hmem : x ∈ LinearMap.range (KaehlerDifferential.mapBaseChange A B₀ B) := by
      rw [hex.linearMap_ker_eq] at hx
      exact hx
    obtain ⟨t, rfl⟩ := hmem
    have ht : t = 0 := Subsingleton.elim t 0
    rw [ht, map_zero]
    exact Submodule.zero_mem _
  exact LinearEquiv.ofBijective f ⟨hinj, hsurj⟩

/-- **Hilbert's Different Formula for a Galois Extension of DVRs**:
Let `B₀ ⊆ B` be an extension of DVRs over `k` (`k ↠ ResidueField B`) with `B` finite over `B₀`,
a finite group `G` acting faithfully on `B` by `B₀`-algebra automorphisms such that
`B₀ = B^G`, and `v_B(π₀) = |G|` for a uniformizer `π₀` of `B₀`.
Then `B ≃ₐ[B₀] AdjoinRoot P` for `P(T) = ∏_{g ∈ G} (T - act g π) ∈ B₀[T]`,
`Ω[B⁄B₀] ≃ₗ[B] B ⧸ (P'(π))`, and
`(Module.length B Ω[B⁄B₀]).toNat = ∑_{g ∈ G \ {1}} dvrFixedPointMult (act g)`. -/
theorem dvr_hilbert_different_formula_base
    {B₀ : Type*} [CommRing B₀] [IsDomain B₀] [IsDiscreteValuationRing B₀]
    [Algebra k B₀] [Algebra B₀ B] [IsScalarTower k B₀ B]
    [Module.Finite B₀ B]
    (hres : Function.Surjective (algebraMap k (IsLocalRing.ResidueField B)))
    {G : Type*} [Group G] [Fintype G]
    (act : G →* (B ≃ₐ[B₀] B)) (hfaith : Function.Injective act)
    (hinj : Function.Injective (algebraMap B₀ B))
    (hfixed : ∀ b : B, (∀ g : G, act g b = b) → ∃ a : B₀, algebraMap B₀ B a = b)
    {π₀ : B₀} (hπ₀ : Irreducible π₀)
    (hram : IsDiscreteValuationRing.addVal B (algebraMap B₀ B π₀) = (Fintype.card G : ℕ∞)) :
    letI := Classical.decEq G
    let actK : G →* (B ≃ₐ[k] B) :=
      { toFun := fun g => (act g).restrictScalars k
        map_one' := by ext x; simp
        map_mul' := fun g₁ g₂ => by ext x; simp }
    (Module.length B Ω[B⁄B₀]).toNat =
      ∑ g ∈ Finset.univ.filter (fun g : G => g ≠ 1), dvrFixedPointMult (actK g) := by
  classical
  dsimp only
  set actK : G →* (B ≃ₐ[k] B) :=
    { toFun := fun g => (act g).restrictScalars k
      map_one' := by ext x; simp
      map_mul' := fun g₁ g₂ => by ext x; simp }
  have hfaithK : Function.Injective actK := fun g₁ g₂ h =>
    hfaith (AlgEquiv.ext fun x => congrArg (fun e : B ≃ₐ[k] B => e x) h)
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible B
  set e : ℕ := Fintype.card G
  let PB : B[X] := ∏ g : G, (Polynomial.X - Polynomial.C (act g π))
  have hPB_monic : PB.Monic := Polynomial.monic_prod_of_monic _ _ fun g _ => Polynomial.monic_X_sub_C _
  have hPB_deg : PB.natDegree = e := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun g _ => Polynomial.monic_X_sub_C _)]
    simp [e]
  have hPB_inv : ∀ (g : G) (j : ℕ), act g (PB.coeff j) = PB.coeff j := by
    intro g j
    have hmap : PB.map (act g).toRingHom = PB := by
      change (∏ h : G, (Polynomial.X - Polynomial.C (act h π))).map (act g).toRingHom =
        ∏ h : G, (Polynomial.X - Polynomial.C (act h π))
      rw [Polynomial.map_prod]
      refine Fintype.prod_equiv (Equiv.mulLeft g) _ _ fun h => ?_
      simp [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    have hc := congrArg (fun Q : B[X] => Q.coeff j) hmap
    simpa [Polynomial.coeff_map] using hc
  choose c hc using fun j : ℕ => hfixed (PB.coeff j) (fun g => hPB_inv g j)
  let P : B₀[X] := ∑ j ∈ Finset.range (e + 1), Polynomial.monomial j (c j)
  have hP_map : P.map (algebraMap B₀ B) = PB := by
    ext j
    rw [Polynomial.coeff_map]
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
      Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_iff]
    split_ifs with hj
    · exact hc j
    · rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hPB_deg]; omega)]
  have hP_deg : P.natDegree = e := by
    rw [← Polynomial.natDegree_map_eq_of_injective hinj, hP_map, hPB_deg]
  have hP_monic : P.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hP_deg]
    apply hinj
    rw [← Polynomial.coeff_map, hP_map, map_one, ← hPB_deg]
    exact hPB_monic.leadingCoeff
  have hP_root : Polynomial.aeval π P = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hP_map]
    change (∏ g : G, (Polynomial.X - Polynomial.C (act g π))).eval π = 0
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ (1 : G)) (by simp)
  -- Show `B = B₀[π]` via Nakayama's lemma on `B` over `B₀`.
  let S_sub : Submodule B₀ B := Submodule.span B₀ (Set.range fun j : Fin e => π ^ (j : ℕ))
  have hπe_mem : ∀ r : B, π ^ e * r ∈ IsLocalRing.maximalIdeal B₀ • (⊤ : Submodule B₀ B) := by
    intro r
    have hspan_eq : Ideal.span ({algebraMap B₀ B π₀} : Set B) = Ideal.span ({π ^ e} : Set B) :=
      dvr_ideal_span_eq_span_pow hπ hram
    have hmem : π ^ e ∈ Ideal.span ({algebraMap B₀ B π₀} : Set B) := by
      rw [hspan_eq]
      exact Ideal.subset_span rfl
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨u, hu⟩ := hmem
    have hmul : π ^ e * r = π₀ • (u * r) := by
      rw [Algebra.smul_def, ← mul_assoc, ← hu]
    rw [hmul]
    exact Submodule.smul_mem_smul ((IsLocalRing.mem_maximalIdeal π₀).mpr hπ₀.not_isUnit) Submodule.mem_top
  have hS_sup : S_sub ⊔ (IsLocalRing.maximalIdeal B₀ • (⊤ : Submodule B₀ B)) = ⊤ := by
    rw [eq_top_iff]
    intro b _
    obtain ⟨Q, r, rfl⟩ := dvr_exists_poly_add_pow hres hπ e b
    refine Submodule.add_mem _ ?_ (Submodule.mem_sup_right (hπe_mem r))
    rw [Q.as_sum_range_C_mul_X_pow, map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow]
    by_cases hj : j < e
    · refine Submodule.mem_sup_left ?_
      rw [IsScalarTower.algebraMap_apply k B₀ B, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)
    · refine Submodule.mem_sup_right ?_
      have hj' : e ≤ j := not_lt.mp hj
      have hpow : algebraMap k B (Q.coeff j) * π ^ j =
          π ^ e * (algebraMap k B (Q.coeff j) * π ^ (j - e)) := by
        rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le hj']
      rw [hpow]
      exact hπe_mem _
  have hS_top : S_sub = ⊤ := by
    have hq_le : (⊤ : Submodule B₀ (B ⧸ S_sub)) ≤
        IsLocalRing.maximalIdeal B₀ • (⊤ : Submodule B₀ (B ⧸ S_sub)) := by
      intro x _
      obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective S_sub x
      have hb : b ∈ S_sub ⊔ (IsLocalRing.maximalIdeal B₀ • (⊤ : Submodule B₀ B)) := by
        rw [hS_sup]; trivial
      obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.mp hb
      have hs0 : S_sub.mkQ s = 0 := (Submodule.Quotient.mk_eq_zero S_sub).mpr hs
      rw [map_add, hs0, zero_add]
      have hmap : S_sub.mkQ t ∈
          Submodule.map S_sub.mkQ (IsLocalRing.maximalIdeal B₀ • (⊤ : Submodule B₀ B)) :=
        Submodule.mem_map_of_mem ht
      rwa [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ] at hmap
    have hbot : (⊤ : Submodule B₀ (B ⧸ S_sub)) = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (IsLocalRing.maximalIdeal B₀) ⊤
        (Module.Finite.fg_top (R := B₀)) hq_le (IsLocalRing.maximalIdeal_le_jacobson ⊥)
    rw [eq_top_iff]
    intro b _
    have hb : S_sub.mkQ b ∈ (⊥ : Submodule B₀ (B ⧸ S_sub)) := by rw [← hbot]; trivial
    rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hb
    exact hb
  -- Valuation compatibility `addVal B (algebraMap B₀ B a) = e * addVal B₀ a`
  have hval_base : ∀ a : B₀, a ≠ 0 →
      IsDiscreteValuationRing.addVal B (algebraMap B₀ B a) =
        ((e * (IsDiscreteValuationRing.addVal B₀ a).toNat : ℕ) : ℕ∞) := by
    intro a ha
    obtain ⟨m, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hπ₀
    have hva : IsDiscreteValuationRing.addVal B₀ ((u : B₀) * π₀ ^ m) = (m : ℕ∞) := by
      rw [IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_eq_zero_of_unit u,
        zero_add, hπ₀.addVal_pow]
    have hu0 : IsDiscreteValuationRing.addVal B (algebraMap B₀ B (u : B₀)) = 0 := by
      simpa using IsDiscreteValuationRing.addVal_eq_zero_of_unit
        (u.isUnit.map (algebraMap B₀ B)).unit
    rw [hva, ENat.toNat_natCast, map_mul, map_pow, IsDiscreteValuationRing.addVal_mul, hu0,
      zero_add, IsDiscreteValuationRing.addVal_pow, hram, nsmul_eq_mul, ← Nat.cast_mul, mul_comm]
  -- `AdjoinRoot.liftAlgHom (Algebra.ofId B₀ B) π ... : AdjoinRoot P →ₐ[B₀] B` is bijective!
  let φ : AdjoinRoot P →ₐ[B₀] B :=
    AdjoinRoot.liftAlgHom P (Algebra.ofId B₀ B) π (by simpa [Polynomial.aeval_def] using hP_root)
  have hφ_root : φ (AdjoinRoot.root P) = π := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hφ_mk : ∀ f : B₀[X], φ (AdjoinRoot.mk P f) = Polynomial.aeval π f := by
    intro f
    simp [φ, Polynomial.aeval_def]
  have hφ_surj : Function.Surjective φ := by
    intro b
    have hb : b ∈ S_sub := by rw [hS_top]; trivial
    induction hb using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact ⟨(AdjoinRoot.root P) ^ (j : ℕ), by rw [map_pow, hφ_root]⟩
    | zero => exact ⟨0, map_zero φ⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨c', rfl⟩ := hy
      exact ⟨a + c', map_add φ a c'⟩
    | smul r x _ hx =>
      obtain ⟨a, rfl⟩ := hx
      exact ⟨r • a, map_smul φ r a⟩
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective x
    have hfeval : Polynomial.aeval π f = 0 := (hφ_mk f).symm.trans hx
    let r := f %ₘ P
    have hr_eval : Polynomial.aeval π r = 0 := by
      have hdiv := Polynomial.modByMonic_add_div f P
      have h0 := congrArg (Polynomial.aeval π) hdiv
      rw [map_add, map_mul, hP_root, zero_mul, add_zero, hfeval] at h0
      exact h0
    have hr_zero : r = 0 := by
      by_contra hr0
      have hne : r.support.Nonempty := Polynomial.support_nonempty.mpr hr0
      have hlt_e : ∀ j ∈ r.support, j < e := by
        intro j hj
        have h1 : (j : WithBot ℕ) ≤ r.degree := Polynomial.le_degree_of_mem_supp j hj
        have h2 : r.degree < P.degree := Polynomial.degree_modByMonic_lt f hP_monic
        rw [Polynomial.degree_eq_natDegree hP_monic.ne_zero, hP_deg] at h2
        exact WithBot.coe_lt_coe.mp (h1.trans_lt h2)
      let wt : ℕ → ℕ := fun j => e * (IsDiscreteValuationRing.addVal B₀ (r.coeff j)).toNat + j
      obtain ⟨j₀, hj₀, hj₀_min⟩ := Finset.exists_min_image r.support wt hne
      have hterm_val : ∀ j ∈ r.support,
          IsDiscreteValuationRing.addVal B (algebraMap B₀ B (r.coeff j) * π ^ j) = (wt j : ℕ∞) := by
        intro j hj
        have hcj : r.coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj
        rw [IsDiscreteValuationRing.addVal_mul, hval_base (r.coeff j) hcj, hπ.addVal_pow,
          ← Nat.cast_add]
      have hstrict : ∀ j ∈ r.support.erase j₀, wt j₀ < wt j := by
        intro j hj
        have hj_mem : j ∈ r.support := Finset.mem_of_mem_erase hj
        have hj_ne : j ≠ j₀ := Finset.ne_of_mem_erase hj
        have hle := hj₀_min j hj_mem
        refine lt_of_le_of_ne hle ?_
        intro heq
        have hmod : (e * (IsDiscreteValuationRing.addVal B₀ (r.coeff j₀)).toNat + j₀) % e =
            (e * (IsDiscreteValuationRing.addVal B₀ (r.coeff j)).toNat + j) % e :=
          congrArg (· % e) heq
        rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt (hlt_e j₀ hj₀),
          Nat.mod_eq_of_lt (hlt_e j hj_mem)] at hmod
        exact hj_ne hmod.symm
      have hrest_ge : ((wt j₀ + 1 : ℕ) : ℕ∞) ≤
          IsDiscreteValuationRing.addVal B
            (∑ j ∈ r.support.erase j₀, algebraMap B₀ B (r.coeff j) * π ^ j) := by
        refine dvr_addVal_sum_ge _ _ ((wt j₀ + 1 : ℕ) : ℕ∞) fun j hj => ?_
        rw [hterm_val j (Finset.mem_of_mem_erase hj)]
        exact Nat.cast_le.mpr (hstrict j hj)
      have hsum_eq : Polynomial.aeval π r =
          algebraMap B₀ B (r.coeff j₀) * π ^ j₀ +
            ∑ j ∈ r.support.erase j₀, algebraMap B₀ B (r.coeff j) * π ^ j := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
        change ∑ j ∈ r.support, algebraMap B₀ B (r.coeff j) * π ^ j = _
        rw [← Finset.add_sum_erase _ _ hj₀]
      have hlt_rest : IsDiscreteValuationRing.addVal B (algebraMap B₀ B (r.coeff j₀) * π ^ j₀) <
          IsDiscreteValuationRing.addVal B
            (∑ j ∈ r.support.erase j₀, algebraMap B₀ B (r.coeff j) * π ^ j) := by
        rw [hterm_val j₀ hj₀]
        exact (Nat.cast_lt.mpr (Nat.lt_succ_self (wt j₀))).trans_le hrest_ge
      have hval_eval := dvr_addVal_add_eq_left_of_lt hlt_rest
      rw [← hsum_eq, hr_eval, IsDiscreteValuationRing.addVal_zero, hterm_val j₀ hj₀] at hval_eval
      exact ENat.top_ne_natCast (wt j₀) hval_eval
    have hdvd : P ∣ f := by
      have hdiv := Polynomial.modByMonic_add_div f P
      rw [show f %ₘ P = 0 from hr_zero, zero_add] at hdiv
      exact ⟨f /ₘ P, hdiv.symm⟩
    rw [AdjoinRoot.mk_eq_zero]
    exact hdvd
  let eIso : AdjoinRoot P ≃ₐ[B₀] B := AlgEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
  have heIso_root : eIso (AdjoinRoot.root P) = π := hφ_root
  let Ωiso := kaehlerDifferentialEquivQuotDerivative P π eIso heIso_root
  have hderiv_eq : Polynomial.aeval π P.derivative =
      ∏ g ∈ Finset.univ.filter (fun g : G => g ≠ 1), (π - act g π) := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, ← Polynomial.derivative_map, hP_map]
    have hsplit_PB : PB = (Polynomial.X - Polynomial.C π) *
        ∏ g ∈ Finset.univ.filter (fun g : G => g ≠ 1), (Polynomial.X - Polynomial.C (act g π)) := by
      have huniv : (Finset.univ : Finset G) = insert 1 (Finset.univ.filter (fun g : G => g ≠ 1)) := by
        ext g; by_cases hg : g = 1 <;> simp [hg]
      have h1not : (1 : G) ∉ Finset.univ.filter (fun g : G => g ≠ 1) := by simp
      change (∏ g : G, (Polynomial.X - Polynomial.C (act g π))) = _
      conv_lhs => rw [huniv]
      rw [Finset.prod_insert h1not, map_one, AlgEquiv.one_apply]
    rw [hsplit_PB, Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_self, zero_mul, add_zero, Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun g _ => by simp
  have hderiv_ne : Polynomial.aeval π P.derivative ≠ 0 := by
    rw [hderiv_eq, Finset.prod_ne_zero_iff]
    intro g hg
    have hg1 : g ≠ 1 := (Finset.mem_filter.mp hg).2
    have hne : actK g ≠ AlgEquiv.refl := fun heq => hg1 (hfaithK (heq.trans (map_one actK).symm))
    have hsub := dvr_sub_uniformizer_ne_zero hres hne hπ
    intro h0
    apply hsub
    change act g π - π = 0
    rw [← neg_eq_zero, neg_sub]
    exact h0
  rw [Ωiso.length_eq, dvr_length_quotient_span hderiv_ne, hderiv_eq, dvr_addVal_prod]
  have hval_sum :
      ∑ g ∈ Finset.univ.filter (fun g : G => g ≠ 1), IsDiscreteValuationRing.addVal B (π - act g π) =
        ((∑ g ∈ Finset.univ.filter (fun g : G => g ≠ 1), dvrFixedPointMult (actK g) : ℕ) : ℕ∞) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun g hg => ?_
    have hg1 : g ≠ 1 := (Finset.mem_filter.mp hg).2
    have hne : actK g ≠ AlgEquiv.refl := fun heq => hg1 (hfaithK (heq.trans (map_one actK).symm))
    rw [← dvr_addVal_neg, neg_sub]
    exact dvr_addVal_sub_eq_fixedPointMult hres hne hπ
  rw [hval_sum, ENat.toNat_natCast]

/-- **Hilbert's Different Formula over an Unramified Base Step `A → B₀ → B`**:
combining `subsingleton_kaehlerDifferential_of_unramified_dvr` and
`dvr_hilbert_different_formula_base`. -/
theorem dvr_hilbert_different_formula
    {A B₀ : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing B₀] [IsDomain B₀] [IsDiscreteValuationRing B₀]
    [Algebra k A] [Algebra k B₀] [Algebra A B₀] [Algebra B₀ B] [Algebra A B]
    [IsScalarTower k A B₀] [IsScalarTower k B₀ B] [IsScalarTower A B₀ B]
    [Module.Finite B₀ Ω[B₀⁄A]] [Module.Finite B₀ B]
    (hres : Function.Surjective (algebraMap k (IsLocalRing.ResidueField B)))
    (hres₀ : Function.Surjective (algebraMap k (IsLocalRing.ResidueField B₀)))
    {π_A : A} (hπ_B₀ : Irreducible (algebraMap A B₀ π_A))
    {G : Type*} [Group G] [Fintype G]
    (act : G →* (B ≃ₐ[B₀] B)) (hfaith : Function.Injective act)
    (hinj : Function.Injective (algebraMap B₀ B))
    (hfixed : ∀ b : B, (∀ g : G, act g b = b) → ∃ a : B₀, algebraMap B₀ B a = b)
    (hram : IsDiscreteValuationRing.addVal B (algebraMap B₀ B (algebraMap A B₀ π_A)) =
      (Fintype.card G : ℕ∞)) :
    letI := Classical.decEq G
    let actK : G →* (B ≃ₐ[k] B) :=
      { toFun := fun g => (act g).restrictScalars k
        map_one' := by ext x; simp
        map_mul' := fun g₁ g₂ => by ext x; simp }
    (Module.length B Ω[B⁄A]).toNat =
      ∑ g ∈ Finset.univ.filter (fun g : G => g ≠ 1), dvrFixedPointMult (actK g) := by
  have hsub := subsingleton_kaehlerDifferential_of_unramified_dvr hres₀ hπ_B₀
  rw [(kaehlerDifferentialEquivOfSubsingletonBase hsub).length_eq]
  exact dvr_hilbert_different_formula_base hres act hfaith hinj hfixed hπ_B₀ hram

end DVRFixedPoint

/-! ## Section 2: Rational Characteristic Polynomial on the Jacobian & Tate Module -/

section PadicResultantModP

open Filter Topology

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

/-- **CRT integer polynomial approximation**: for distinct primes `p ≠ ℓ`, `S ∈ ℤ_ℓ[X]` of degree `d`,
and `N : ℕ`, there is `R ∈ ℤ[X]` of degree `d` with `p ∤ R(0)`, `p ∣ R.coeff j` for all `j ≥ 1`,
and `R ≡ S (mod ℓ^N)`. -/
theorem exists_intPoly_map_toZModPow_eq_mod_p (p : ℕ) (hp : p.Prime) (hpℓ : p ≠ ℓ)
    (S : ℤ_[ℓ][X]) (N : ℕ) :
    ∃ R : ℤ[X], R.natDegree = S.natDegree ∧
      ¬ (p : ℤ) ∣ R.coeff 0 ∧
      (∀ j, 1 ≤ j → (p : ℤ) ∣ R.coeff j) ∧
      (R.map (Int.castRingHom ℤ_[ℓ])).map (PadicInt.toZModPow N) =
        S.map (PadicInt.toZModPow N) := by
  classical
  set d := S.natDegree
  let a : ℕ → ℤ := fun k => ((PadicInt.toZModPow N (S.coeff k)).val : ℤ)
  have hcop : Nat.Coprime (ℓ ^ N) p :=
    (Nat.coprime_primes hℓ.out hp |>.mpr hpℓ.symm).pow_left N
  have hbez : (ℓ ^ N : ℕ) * Int.gcdA (ℓ ^ N) p + (p : ℕ) * Int.gcdB (ℓ ^ N) p = 1 := by
    have h := Int.gcd_eq_gcd_ab ((ℓ ^ N : ℕ) : ℤ) (p : ℤ)
    have hgcd : Int.gcd ((ℓ ^ N : ℕ) : ℤ) (p : ℤ) = 1 := by
      rw [Int.gcd_natCast_natCast]
      exact hcop.gcd_eq_one
    rw [hgcd, Nat.cast_one] at h
    exact h.symm
  let u : ℤ := Int.gcdA (ℓ ^ N) p
  let v : ℤ := Int.gcdB (ℓ ^ N) p
  have huv : ((ℓ : ℤ) ^ N) * u + (p : ℤ) * v = 1 := by
    simpa [u, v, Nat.cast_pow] using hbez
  have hℓN_ndvd : ¬ (p : ℤ) ∣ (ℓ : ℤ) ^ N := by
    intro h
    have h' : p ∣ ℓ ^ N := by exact_mod_cast h
    exact hpℓ ((Nat.prime_dvd_prime_iff_eq hp hℓ.out).1 (hp.dvd_of_dvd_pow h'))
  let b0 : ℕ → ℤ := fun k =>
    if k = 0 then a 0 + (ℓ : ℤ) ^ N * (if (p : ℤ) ∣ a 0 then 1 else 0)
    else a k - (ℓ : ℤ) ^ N * (u * a k)
  let b : ℕ → ℤ := fun k =>
    if k = d ∧ 1 ≤ d ∧ b0 d = 0 then b0 k + (ℓ : ℤ) ^ N * (p : ℤ) else b0 k
  have hℓN_zmod : (((ℓ : ℤ) ^ N : ℤ) : ZMod (ℓ ^ N)) = 0 := by
    push_cast
    exact_mod_cast ZMod.natCast_self (ℓ ^ N)
  have hb0_mod : ∀ k, ((b0 k : ℤ) : ZMod (ℓ ^ N)) = ((a k : ℤ) : ZMod (ℓ ^ N)) := fun k => by
    by_cases hk : k = 0
    · simp only [b0, hk, ite_true, Int.cast_add, Int.cast_mul, hℓN_zmod, zero_mul, add_zero]
    · simp only [b0, hk, ite_false, Int.cast_sub, Int.cast_mul, hℓN_zmod, zero_mul, sub_zero]
  have hb_mod : ∀ k, ((b k : ℤ) : ZMod (ℓ ^ N)) = ((a k : ℤ) : ZMod (ℓ ^ N)) := fun k => by
    by_cases hcond : k = d ∧ 1 ≤ d ∧ b0 d = 0
    · dsimp only [b]
      rw [ite_eq_left hcond, Int.cast_add, Int.cast_mul, hℓN_zmod, zero_mul, add_zero, hb0_mod]
    · dsimp only [b]
      rw [ite_eq_right hcond, hb0_mod]
  have hb_zero_ndvd : ¬ (p : ℤ) ∣ b 0 := by
    have hcond : ¬ ((0 : ℕ) = d ∧ 1 ≤ d ∧ b0 d = 0) := by omega
    dsimp only [b]
    rw [ite_eq_right hcond]
    dsimp only [b0]
    rw [ite_eq_left rfl]
    by_cases h : (p : ℤ) ∣ a 0
    · intro h'
      rw [ite_eq_left h, mul_one] at h'
      exact hℓN_ndvd ((Int.dvd_add_right h).1 h')
    · rw [ite_eq_right h, mul_zero, add_zero]
      exact h
  have hb_pos_dvd : ∀ k, 1 ≤ k → (p : ℤ) ∣ b k := by
    intro k hk
    have hk0 : k ≠ 0 := by omega
    have hb0_eq : b0 k = (p : ℤ) * (v * a k) := by
      dsimp only [b0]
      rw [ite_eq_right hk0]
      have h1 : 1 - (ℓ : ℤ) ^ N * u = (p : ℤ) * v := by linarith
      calc a k - (ℓ : ℤ) ^ N * (u * a k)
          = (1 - (ℓ : ℤ) ^ N * u) * a k := by ring
        _ = (p : ℤ) * v * a k := by rw [h1]
        _ = (p : ℤ) * (v * a k) := by ring
    by_cases hcond : k = d ∧ 1 ≤ d ∧ b0 d = 0
    · dsimp only [b]
      rw [ite_eq_left hcond, hb0_eq]
      exact dvd_add (dvd_mul_right _ _) (dvd_mul_left _ _)
    · dsimp only [b]
      rw [ite_eq_right hcond, hb0_eq]
      exact dvd_mul_right _ _
  have hbd_ne : b d ≠ 0 := by
    by_cases hd : d = 0
    · intro h0
      apply hb_zero_ndvd
      rw [← hd, h0]
      exact dvd_zero _
    · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd
      by_cases h0 : b0 d = 0
      · dsimp only [b]
        rw [ite_eq_left ⟨rfl, hd1, h0⟩, h0, zero_add]
        exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hℓ.out.ne_zero))
          (by exact_mod_cast hp.ne_zero)
      · dsimp only [b]
        rw [ite_eq_right (by tauto)]
        exact h0
  let R : ℤ[X] := ∑ k ∈ Finset.range (d + 1), Polynomial.monomial k (b k)
  have hRc : ∀ j, R.coeff j = if j ≤ d then b j else 0 := fun j => by
    simp only [R, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
      Finset.mem_range, Nat.lt_succ_iff]
  have hRdeg : R.natDegree = d := by
    refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun j hj => ?_) ?_
    · rw [hRc, ite_eq_right (not_le.2 hj)]
    · exact Polynomial.le_natDegree_of_ne_zero (by rwa [hRc, ite_eq_left le_rfl])
  refine ⟨R, hRdeg, by rwa [hRc, ite_eq_left (Nat.zero_le _)], fun j hj => ?_, ?_⟩
  · rw [hRc]
    split_ifs with hjd
    · exact hb_pos_dvd j hj
    · exact dvd_zero _
  · ext j
    rw [Polynomial.coeff_map, Polynomial.coeff_map, Polynomial.coeff_map, hRc]
    split_ifs with hj
    · rw [eq_intCast, map_intCast, hb_mod]
      simp [a]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.1 hj)]
      simp

/-- Passage from integer polynomials satisfying `R ≡ R(0) (mod p)` (`p ∤ R(0)`) to `ℤ_ℓ`-polynomials
for resultant norms. -/
theorem norm_resultant_eq_of_intPoly_mod_p (p : ℕ) (hp : p.Prime) (hpℓ : p ≠ ℓ)
    (P T Q : ℚ_[ℓ][X])
    (H : ∀ R : ℤ[X], ¬ (p : ℤ) ∣ R.coeff 0 → (∀ j, 1 ≤ j → (p : ℤ) ∣ R.coeff j) →
      Q.resultant (R.map (Int.castRingHom ℚ_[ℓ])) ≠ 0 →
      ‖P.resultant (R.map (Int.castRingHom ℚ_[ℓ]))‖ =
        ‖T.resultant (R.map (Int.castRingHom ℚ_[ℓ]))‖)
    (S : ℤ_[ℓ][X]) (hS : Q.resultant (S.map PadicInt.Coe.ringHom) ≠ 0) :
    ‖P.resultant (S.map PadicInt.Coe.ringHom)‖ = ‖T.resultant (S.map PadicInt.Coe.ringHom)‖ := by
  set n := S.natDegree
  choose R hRdeg hR0 hRpos hRS using fun N : ℕ =>
    exists_intPoly_map_toZModPow_eq_mod_p (ℓ := ℓ) p hp hpℓ S N
  set S' := S.map PadicInt.Coe.ringHom
  have hS'deg : S'.natDegree = n :=
    Polynomial.natDegree_map_eq_of_injective Subtype.val_injective S
  set R' : ℕ → ℚ_[ℓ][X] := fun N => (R N).map (Int.castRingHom ℚ_[ℓ])
  have hR'deg : ∀ N, (R' N).natDegree = n := fun N =>
    (Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _) _).trans (hRdeg N)
  have hconv : Tendsto (fun N => fun k : Fin (n + 1) => (R' N).coeff k) atTop
      (𝓝 fun k : Fin (n + 1) => S'.coeff k) := by
    refine tendsto_pi_nhds.2 fun k => ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_)
      (g := fun N => ‖(ℓ : ℚ_[ℓ]) ^ N‖) (by
        simpa only [norm_zero] using
          (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := ℓ))).norm)
    have hc := congrArg (fun F => F.coeff k) (hRS N)
    simp only [Polynomial.coeff_map] at hc
    have hmem : (Int.castRingHom ℤ_[ℓ] ((R N).coeff k) - S.coeff k) ∈
        RingHom.ker (PadicInt.toZModPow (p := ℓ) N) := by
      rw [RingHom.mem_ker, map_sub, hc, sub_self]
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hmem
    obtain ⟨y, hy⟩ := hmem
    have : (R' N).coeff k - S'.coeff k = ((ℓ : ℚ_[ℓ]) ^ N) * PadicInt.Coe.ringHom y := by
      have := congrArg PadicInt.Coe.ringHom hy
      simp only [map_sub, map_mul, map_pow, map_natCast, eq_intCast, map_intCast] at this
      simp only [R', S', Polynomial.coeff_map, eq_intCast]
      exact this
    rw [this, norm_mul]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    exact (PadicInt.norm_coe y).trans_le (PadicInt.norm_le_one y)
  have hlim : ∀ F : ℚ_[ℓ][X], Tendsto (fun N => F.resultant (R' N)) atTop
      (𝓝 (F.resultant S')) := fun F => by
    have := ((Stacks.Polynomial.continuous_resultant_sum_C_mul_X_pow F F.natDegree n).tendsto _).comp
      hconv
    simp only [Function.comp_def] at this
    rw [Stacks.Polynomial.sum_fin_C_coeff_mul_X_pow S' hS'deg.le] at this
    rw [hS'deg]
    exact this.congr fun N => by
      rw [Stacks.Polynomial.sum_fin_C_coeff_mul_X_pow _ (hR'deg N).le, hR'deg N]
  have hev : ∀ᶠ N in atTop, Q.resultant (R' N) ≠ 0 :=
    (hlim Q).eventually (isOpen_ne.mem_nhds hS)
  exact tendsto_nhds_unique
    ((hlim P).norm.congr' (hev.mono fun N hN => H (R N) (hR0 N) (hRpos N) hN))
    (hlim T).norm

/-- Mumford's resultant lemma over `ℚ_ℓ` restricted to integer polynomials `R ≡ R(0) (mod p)`
with `p ∤ R(0)`. -/
theorem eq_of_norm_resultant_intPoly_eq_mod_p (p : ℕ) (hp : p.Prime) (hpℓ : p ≠ ℓ)
    (χ P D : ℚ_[ℓ][X]) (hχ : χ.Monic) (hP : P.Monic)
    (hdeg : P.natDegree = χ.natDegree) (hD : D ≠ 0)
    (H : ∀ R : ℤ[X], ¬ (p : ℤ) ∣ R.coeff 0 → (∀ j, 1 ≤ j → (p : ℤ) ∣ R.coeff j) →
      (D * χ).resultant (R.map (Int.castRingHom ℚ_[ℓ])) ≠ 0 →
      ‖P.resultant (R.map (Int.castRingHom ℚ_[ℓ]))‖ =
        ‖χ.resultant (R.map (Int.castRingHom ℚ_[ℓ]))‖) :
    P = χ := by
  refine Stacks.Polynomial.eq_of_norm_resultant_eq χ P D hχ hP hdeg hD fun S hS hres => ?_
  obtain ⟨S', rfl⟩ : S ∈ Polynomial.lifts (PadicInt.Coe.ringHom (p := ℓ)) :=
    (Polynomial.lifts_iff_coeff_lifts S).2 fun k => ⟨⟨S.coeff k, hS k⟩, rfl⟩
  exact norm_resultant_eq_of_intPoly_mod_p p hp hpℓ P χ (D * χ) H S' hres

end PadicResultantModP

section TorsionCharpolyModP

open Stacks.TorsionCount Stacks.Picard

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {P : Type*} [AddCommGroup P] (u : P →+ P) {r : ℕ}
  [∀ n : ℕ, Module (ZMod (ℓ ^ n)) (Submodule.torsionBy ℤ P ((ℓ : ℤ) ^ n))]

private lemma coeff_eq_one_of_map_toZModPow_eq_charpoly' {F : ℤ_[ℓ][X]}
    {A : ∀ N : ℕ, Matrix (Fin r) (Fin r) (ZMod (ℓ ^ N))}
    (hF : ∀ N, F.map (PadicInt.toZModPow N) = (A N).charpoly) : F.coeff r = 1 := by
  refine PadicInt.ext_of_toZModPow.1 fun N => ?_
  rw [map_one, ← Polynomial.coeff_map, hF N]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have : Subsingleton (ZMod (ℓ ^ 0)) := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim _ _
  · have : Fact (1 < ℓ ^ N) := ⟨Nat.one_lt_pow hN.ne' hℓ.out.one_lt⟩
    have := (A N).charpoly_monic.coeff_natDegree
    rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at this

omit hℓ in
private lemma natCard_ker_mulVecMod_eq_natCard_tors' {N : ℕ}
    (E : Submodule.torsionBy ℤ P ((ℓ : ℤ) ^ N) ≃+ (Fin r → ZMod (ℓ ^ N))) (R : ℤ[X])
    {B : Matrix (Fin r) (Fin r) ℤ}
    (hB : (Int.castRingHom (ZMod (ℓ ^ N))).mapMatrix B = Polynomial.aeval (levelMatrix u N E) R) :
    Nat.card (mulVecMod (ℓ := ℓ) B N).ker = Nat.card (tors (Polynomial.aeval (asEnd u) R).ker (ℓ ^ N)) :=
  Nat.card_congr
    { toFun := fun z => ⟨⟨E.symm z.1, by
        change (Polynomial.aeval (asEnd u) R) _ = 0
        rw [← aeval_levelMatrix_mulVec]
        have hz := z.2
        rw [AddMonoidHom.mem_ker] at hz
        change (B.map (Int.castRingHom (ZMod (ℓ ^ N)))).mulVec z.1 = 0 at hz
        rw [← RingHom.mapMatrix_apply, hB] at hz
        rw [hz, map_zero]
        rfl⟩, by
          rw [mem_tors]
          apply Subtype.ext
          have := (E.symm z.1).2
          rw [Submodule.mem_torsionBy_iff] at this
          rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero, ← natCast_zsmul]
          push_cast
          exact this⟩
      invFun := fun x => ⟨E ⟨x.1.1, by
          rw [Submodule.mem_torsionBy_iff]
          have h' := congrArg Subtype.val (mem_tors.1 x.2)
          rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero, ← natCast_zsmul] at h'
          push_cast at h'
          exact h'⟩, by
          rw [AddMonoidHom.mem_ker]
          change (B.map (Int.castRingHom (ZMod (ℓ ^ N)))).mulVec _ = 0
          rw [← RingHom.mapMatrix_apply, hB]
          refine E.symm.injective (Subtype.ext ?_)
          rw [map_zero, Submodule.coe_zero, aeval_levelMatrix_mulVec, AddEquiv.symm_apply_apply]
          exact x.1.2⟩
      left_inv := fun z => by
        apply Subtype.ext
        simp only
        rw [show (⟨(E.symm z.1 : P), _⟩ : Submodule.torsionBy ℤ P ((ℓ : ℤ) ^ N)) =
          E.symm z.1 from rfl, AddEquiv.apply_symm_apply]
      right_inv := fun x => by
        apply Subtype.ext
        apply Subtype.ext
        simp only [AddEquiv.symm_apply_apply] }

private lemma norm_resultant_eq_norm_natCard_ker'
    (E : ∀ N, Submodule.torsionBy ℤ P ((ℓ : ℤ) ^ N) ≃+ (Fin r → ZMod (ℓ ^ N))) {F : ℤ_[ℓ][X]}
    (hF : ∀ N, F.map (PadicInt.toZModPow N) = (levelMatrix u N (E N)).charpoly) {R : ℤ[X]}
    (hR : Nat.card (Polynomial.aeval (asEnd u) R).ker ≠ 0) :
    ‖F.resultant (R.map (Int.castRingHom ℤ_[ℓ])) r R.natDegree‖ =
      ‖(((Nat.card (Polynomial.aeval (asEnd u) R).ker : ℕ) : ℤ) : ℤ_[ℓ])‖ := by
  have : Finite (Polynomial.aeval (asEnd u) R).ker := Nat.finite_of_card_ne_zero hR
  set d : ℤ := ((Nat.card (Polynomial.aeval (asEnd u) R).ker : ℕ) : ℤ)
  have hK : Nat.card (Polynomial.aeval (asEnd u) R).ker = d.natAbs := (Int.natAbs_natCast _).symm
  have hres : d ≠ 0 := Int.natCast_ne_zero.2 hR
  set e := d.natAbs.factorization ℓ
  set N := e + 1
  set A := levelMatrix u N (E N)
  set B : Matrix (Fin r) (Fin r) ℤ := A.map fun x => ((x.val : ℕ) : ℤ)
  have hB : B.map (Int.castRingHom (ZMod (ℓ ^ N))) = A := by
    ext i j
    simp [B]
  set BR := Polynomial.aeval B R
  have hBR : (Int.castRingHom (ZMod (ℓ ^ N))).mapMatrix BR = Polynomial.aeval A R := by
    rw [Stacks.Polynomial.mapMatrix_aeval, RingHom.mapMatrix_apply, hB,
      show Int.castRingHom (ZMod (ℓ ^ N)) = algebraMap ℤ (ZMod (ℓ ^ N)) from RingHom.ext_int _ _,
      Polynomial.aeval_map_algebraMap]
  have hcard : Nat.card (mulVecMod (ℓ := ℓ) BR N).ker = ℓ ^ e := by
    rw [natCard_ker_mulVecMod_eq_natCard_tors' u (E N) R hBR,
      natCard_tors_pow_eq N (by rw [hK]; omega), hK]
  have hlt : Nat.card (mulVecMod (ℓ := ℓ) BR N).ker < ℓ ^ N := by
    rw [hcard]
    exact Nat.pow_lt_pow_right hℓ.out.one_lt (Nat.lt_succ_self e)
  obtain ⟨hdet0, -, hdetcard⟩ := natCard_ker_mulVecMod_of_lt BR N hlt
  have hv : BR.det.natAbs.factorization ℓ = e :=
    Nat.pow_right_injective hℓ.out.two_le (hdetcard.symm.trans hcard)
  have hmod : PadicInt.toZModPow N (F.resultant (R.map (Int.castRingHom ℤ_[ℓ])) r R.natDegree) =
      PadicInt.toZModPow N (BR.det : ℤ_[ℓ]) := by
    rw [← Polynomial.resultant_map_map, hF N, Polynomial.map_map, map_intCast,
      Stacks.Polynomial.det_aeval_eq_resultant_charpoly_int,
      show (PadicInt.toZModPow N).comp (Int.castRingHom ℤ_[ℓ]) =
        Int.castRingHom (ZMod (ℓ ^ N)) from RingHom.ext_int _ _]
    change A.charpoly.resultant _ r R.natDegree = _
    rw [← hB, Matrix.charpoly_map, Polynomial.resultant_map_map, eq_intCast]
  have hsub : ‖F.resultant (R.map (Int.castRingHom ℤ_[ℓ])) r R.natDegree - (BR.det : ℤ_[ℓ])‖ ≤
      (ℓ : ℝ) ^ (-(N : ℤ)) := by
    rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
      map_sub, hmod, sub_self]
  have hDnorm : (ℓ : ℝ) ^ (-(N : ℤ)) < ‖(BR.det : ℤ_[ℓ])‖ := by
    refine lt_of_not_ge fun hle => ?_
    have hdvd : ℓ ^ (e + 1) ∣ BR.det.natAbs := by
      rw [← Int.natCast_dvd_natCast, Int.natCast_natAbs, dvd_abs]
      exact_mod_cast PadicInt.norm_int_le_pow_iff_dvd.1 hle
    exact Nat.pow_succ_factorization_not_dvd (Int.natAbs_ne_zero.2 hdet0) hℓ.out (hv ▸ hdvd)
  rw [padicInt_norm_eq_of_norm_sub_lt (hsub.trans_lt hDnorm),
    padicInt_norm_intCast_eq hdet0 hres hv]

/-- Variant of `Stacks.Picard.exists_charpoly_levelMatrix_eq_of_normForm` requiring the kernel count
identity only for `R ∈ ℤ[X]` satisfying `p ∤ R(0)` and `p ∣ R.coeff j` for all `j ≥ 1`. -/
theorem exists_charpoly_levelMatrix_eq_of_normForm_mod_p (p : ℕ) (hp : p.Prime) (hpℓ : p ≠ ℓ)
    (hP : ∀ N, Nonempty (Submodule.torsionBy ℤ P ((ℓ : ℤ) ^ N) ≃+ (Fin r → ZMod (ℓ ^ N))))
    (χ : ℚ[X]) (hχ : χ.Monic) (hχr : χ.natDegree = r)
    (hker : ∀ R : ℤ[X], ¬ (p : ℤ) ∣ R.coeff 0 → (∀ j, 1 ≤ j → (p : ℤ) ∣ R.coeff j) →
      (Nat.card (Polynomial.aeval (asEnd u) R).ker : ℚ) = Stacks.Polynomial.normForm χ R) :
    ∃ F : ℤ_[ℓ][X], F.map PadicInt.Coe.ringHom = χ.map (algebraMap ℚ ℚ_[ℓ]) ∧
      ∀ (n : ℕ) (E : Submodule.torsionBy ℤ P ((ℓ : ℤ) ^ n) ≃+ (Fin r → ZMod (ℓ ^ n))),
        (levelMatrix u n E).charpoly = F.map (PadicInt.toZModPow n) := by
  classical
  have E' : ∀ N, Submodule.torsionBy ℤ P ((ℓ : ℤ) ^ N) ≃+ (Fin r → ZMod (ℓ ^ N)) :=
    fun N => (hP N).some
  set c : ∀ N : ℕ, (ZMod (ℓ ^ N))[X] := fun N => (levelMatrix u N (E' N)).charpoly
  obtain ⟨F, hFdeg, hF⟩ := exists_map_toZModPow_eq (ℓ := ℓ) c r
    (fun N => natDegree_charpoly_le _)
    (fun n N h => charpoly_levelMatrix_map u N (E' N) h (E' n))
  have hFr : F.coeff r = 1 :=
    coeff_eq_one_of_map_toZModPow_eq_charpoly' (A := fun N => levelMatrix u N (E' N)) hF
  have hFm : F.Monic := Polynomial.monic_of_natDegree_le_of_coeff_eq_one r hFdeg hFr
  have hFn : F.natDegree = r := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hFdeg (by simp [hFr])
  set ιQ := algebraMap ℚ ℚ_[ℓ]
  have hinj : Function.Injective (PadicInt.Coe.ringHom (p := ℓ)) := Subtype.val_injective
  have hQinj : Function.Injective ιQ := ιQ.injective
  refine ⟨F, ?_, fun n E => ?_⟩
  · refine eq_of_norm_resultant_intPoly_eq_mod_p p hp hpℓ (χ.map ιQ)
      (F.map PadicInt.Coe.ringHom) 1 (hχ.map _) (hFm.map _) ?_ one_ne_zero
      fun R hR0 hRpos hres => ?_
    · rw [Polynomial.natDegree_map_eq_of_injective hinj,
        Polynomial.natDegree_map_eq_of_injective hQinj, hFn, hχr]
    have hRQ : R.map (Int.castRingHom ℚ_[ℓ]) =
        (R.map (Int.castRingHom ℤ_[ℓ])).map PadicInt.Coe.ringHom := by
      rw [Polynomial.map_map, show (PadicInt.Coe.ringHom (p := ℓ)).comp (Int.castRingHom ℤ_[ℓ]) =
        Int.castRingHom ℚ_[ℓ] from RingHom.ext_int _ _]
    have hRQ' : R.map (Int.castRingHom ℚ_[ℓ]) = (R.map (Int.castRingHom ℚ)).map ιQ := by
      rw [Polynomial.map_map]
      congr 1
    have hχres : (χ.map ιQ).resultant (R.map (Int.castRingHom ℚ_[ℓ])) =
        ιQ (Stacks.Polynomial.normForm χ R) := by
      rw [Stacks.Polynomial.normForm_eq_resultant hχ, hRQ',
        Polynomial.natDegree_map_eq_of_injective hQinj,
        Polynomial.natDegree_map_eq_of_injective hQinj, Polynomial.resultant_map_map]
    have hFres : (F.map PadicInt.Coe.ringHom).resultant (R.map (Int.castRingHom ℚ_[ℓ])) =
        PadicInt.Coe.ringHom (F.resultant (R.map (Int.castRingHom ℤ_[ℓ])) r R.natDegree) := by
      rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _) R,
        Polynomial.natDegree_map_eq_of_injective hinj, hFn, hRQ, Polynomial.resultant_map_map]
    rw [one_mul, hχres] at hres
    have hR : Nat.card (Polynomial.aeval (asEnd u) R).ker ≠ 0 := fun h0 =>
      hres (by rw [← hker R hR0 hRpos, h0, Nat.cast_zero, map_zero])
    rw [hχres, hFres, ← hker R hR0 hRpos]
    change ‖((F.resultant (R.map (Int.castRingHom ℤ_[ℓ])) r R.natDegree : ℤ_[ℓ]) : ℚ_[ℓ])‖ =
      ‖ιQ ((Nat.card (Polynomial.aeval (asEnd u) R).ker : ℕ) : ℚ)‖
    rw [PadicInt.norm_coe, norm_resultant_eq_norm_natCard_ker' u E' hF hR,
      ← PadicInt.norm_coe, PadicInt.coe_intCast, map_natCast]
    norm_cast
  · rw [← charpoly_levelMatrix_map u n (E' n) le_rfl E, ZMod.castHom_self, Polynomial.map_id]
    exact (hF n).symm

end TorsionCharpolyModP

section JacobianCharpoly

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Stacks.Frobenius
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

universe u

/-- **Char-`p` tangent identity for ANY endomorphism `F` of an abelian variety `A`**:
for any polynomial `R ∈ ℤ[X]` with `p ∣ R.coeff j` for all `j ≥ 1`, `R(F)` acts on every
tangent vector `v` at the identity of `A` as `v ^ R.coeff 0`. -/
theorem comp_endPolyEval_eq_zpow_coeff_zero_of_charP
    {k : Type u} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (A : Over (Spec (.of k))) [GrpObj A] [IsCommMonObj A] [IsAbelianVariety k A]
    (F : A ⟶ A) [IsMonHom F]
    (R : ℤ[X]) (hRpos : ∀ j, 1 ≤ j → (p : ℤ) ∣ R.coeff j)
    (s : Spec (.of k)) (v : DottedTangentArrow A.hom ((η[A]).left s)) :
    (Over.homMk v.val v.property.2 :
      Over.mk (dualNumberBasePoint A.hom ((η[A]).left s)) ⟶ A) ≫
      Stacks.Groupoids.endPolyEval F R =
      (Over.homMk v.val v.property.2) ^ R.coeff 0 := by
  let Q : ℤ[X] := ∑ j ∈ Finset.range R.natDegree,
    Polynomial.monomial (j + 1) (R.coeff (j + 1) / (p : ℤ))
  have hRQ : R = Polynomial.C (R.coeff 0) + Polynomial.C (p : ℤ) * Q := by
    ext j
    rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul]
    cases j with
    | zero =>
      simp only [ite_true, Q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      have h0 : ∀ i ∈ Finset.range R.natDegree, (if i + 1 = 0 then R.coeff (i + 1) / (p : ℤ) else 0) = 0 :=
        fun _ _ => by simp
      rw [Finset.sum_eq_zero h0, mul_zero, add_zero]
    | succ j =>
      simp only [Nat.succ_ne_zero, ite_false, zero_add, Q, Polynomial.finsetSum_coeff,
        Polynomial.coeff_monomial]
      by_cases hj : j < R.natDegree
      · have hsum : (∑ i ∈ Finset.range R.natDegree,
            if i + 1 = j + 1 then R.coeff (i + 1) / (p : ℤ) else 0) =
            R.coeff (j + 1) / (p : ℤ) := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro i _ hij; simp [hij]
          · intro hnot; exact absurd (Finset.mem_range.mpr hj) hnot
        rw [hsum, Int.mul_ediv_cancel' (hRpos (j + 1) (Nat.succ_pos j))]
      · have hsum : (∑ i ∈ Finset.range R.natDegree,
            if i + 1 = j + 1 then R.coeff (i + 1) / (p : ℤ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have hne : i ≠ j := by
            have := Finset.mem_range.mp hi; omega
          simp [hne]
        rw [hsum, mul_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  let β : A ⟶ A := Stacks.Groupoids.endPolyEval F Q
  have : IsMonHom β := Stacks.Groupoids.isMonHom_endPolyEval F Q
  let vh : Over.mk (dualNumberBasePoint A.hom ((η[A]).left s)) ⟶ A :=
    Over.homMk v.val v.property.2
  -- Show `(vh ≫ β) ^ (p : ℤ) = 1` using `tangentMap_fixed_apply` + `tangentArrow_zsmul_val`
  have hcharK : CharP (A.left.residueField ((η[A]).left s)) p :=
    charP_of_injective_ringHom
      ((Scheme.ΓSpecIso (.of k)).inv ≫ A.hom.appTop ≫
        A.left.Γevaluation ((η[A]).left s)).hom.injective p
  have : IsIso (A.hom.residueFieldMap ((η[A]).left s)) :=
    AlgebraicGeometry.isIso_residueFieldMap_of_mem_range_section A.hom (η[A]).left (η[A]).w s
  have : IsIso (β.left.residueFieldMap ((η[A]).left s)) :=
    Stacks.Groupoids.isIso_residueFieldMap_unit_of_isMonHom A β s
  let w : DottedTangentArrow A.hom ((η[A]).left s) :=
    Stacks.Groupoids.left_unit_apply_of_isMonHom A β s ▸
      tangentMap β.left A.hom A.hom β.w ((η[A]).left s) v
  have hw_val : w.val = v.val ≫ β.left :=
    tangentMap_fixed_apply A.hom β.left β.w ((η[A]).left s)
      (Stacks.Groupoids.left_unit_apply_of_isMonHom A β s) v
  have hw_hom : (Over.homMk w.val w.property.2 :
      Over.mk (dualNumberBasePoint A.hom ((η[A]).left s)) ⟶ A) = vh ≫ β :=
    Over.OverMorphism.ext hw_val
  have hpw_zero : ((p : ℤ) • w) = ((0 : ℤ) • w) := by
    rw [← Int.cast_smul_eq_zsmul (A.left.residueField ((η[A]).left s)),
      ← Int.cast_smul_eq_zsmul (A.left.residueField ((η[A]).left s)),
      Int.cast_natCast, CharP.cast_eq_zero, Int.cast_zero]
  have hpow_one : (vh ≫ β) ^ (p : ℤ) = 1 := by
    apply Over.OverMorphism.ext
    rw [← hw_hom]
    have h1 := Stacks.Groupoids.tangentArrow_zsmul_val A s w (p : ℤ)
    have h0 := Stacks.Groupoids.tangentArrow_zsmul_val A s w 0
    rw [← h1, hpw_zero, h0, zpow_zero]
  -- Evaluate `vh ≫ endPolyEval F R`
  conv_lhs => rw [hRQ]
  rw [Stacks.Groupoids.endPolyEval_add, MonObj.comp_mul,
    Stacks.Groupoids.endPolyEval_C, Stacks.Groupoids.endPolyEval_mul,
    Stacks.Groupoids.endPolyEval_C, GrpObj.comp_zpow, Category.comp_id,
    ← Category.assoc, GrpObj.comp_zpow, Category.comp_id]
  change vh ^ R.coeff 0 * (vh ≫ β) ^ (p : ℤ) = vh ^ R.coeff 0
  rw [hpow_one, mul_one]

/-- **Jacobian endomorphism for ANY `k`-endomorphism `Ψ : C ⟶ C` of a smooth proper curve**:
instantiates `Stacks.PicardFunctor.jacobianFrobenius` at `n = 0`. -/
theorem exists_jacobianEndo_data
    {k : Type u} [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]
    {X : Scheme.{u}} (g : X ⟶ Spec (.of k)) [IsCurve k g] [Smooth g] [IsProper g]
    (hdim : topologicalKrullDim X ≤ 1)
    (Ψ : X ⟶ X) (hΨ : Ψ ≫ g = g) :
    ∃ (A : Over (Spec (.of k))) (_ : GrpObj A) (_ : IsAbelianVariety k A)
      (E : Additive (𝟙_ (Over (Spec (.of k))) ⟶ A) ≃+ picardDegreeZero k g hdim)
      (F : A ⟶ A) (_ : IsMonHom F),
      Stacks.Groupoids.abelianVarietyDimension A = genus g ∧
      (∀ x : 𝟙_ (Over (Spec (.of k))) ⟶ A,
        (Stacks.GluePicard.picardModelAddEquiv X.toRingedSpace).symm
            (E (Additive.ofMul (x ≫ F))).1 =
          Stacks.Picard.schemePullbackClass Ψ
            ((Stacks.GluePicard.picardModelAddEquiv X.toRingedSpace).symm
              (E (Additive.ofMul x)).1)) := by
  let S₀ : Set Scheme.{u} := {X, Spec (.of k)}
  have : Small.{u} S₀ := by dsimp [S₀]; infer_instance
  obtain ⟨B, hB⟩ := BigFppfSite.exists_containing S₀
  have hX : B.Contains X := hB X (by simp [S₀])
  have hk : B.Contains (Spec (.of k)) := hB _ (by simp [S₀])
  let f : B.obj hX ⟶ B.obj hk := ObjectProperty.homMk g
  have : IsCurve k (B.inclusion.map f) := ‹IsCurve k g›
  have : Smooth (B.inclusion.map f) := ‹Smooth g›
  have : IsProper (B.inclusion.map f) := ‹IsProper g›
  have : IrreducibleSpace X := inferInstance
  have : GeometricallyIrreducible (B.inclusion.map f) :=
    geometricallyIrreducible_of_irreducibleSpace_of_isSepClosed k X g
  have hproj : IsProjective (B.inclusion.map f) :=
    (isProjectiveVariety_iff_isProjective k g).1
      ((isProjectiveVariety_iff_isProjectiveMorphism k g).2
        (isProjectiveMorphism_of_isProper_of_isCurve k g))
  have : IsProjectiveVariety k (B.inclusion.map f) :=
    (isProjectiveVariety_iff_isProjective k g).2 hproj
  have : Nonempty X := inferInstance
  obtain ⟨σ, hσ⟩ := Stacks.RigidifiedPicard.exists_section_of_smooth_of_isSepClosed k g
  have := Stacks.RigidifiedPicard.isRepresentable_picardFunctor_of_isSepClosed k B hX hk f
    (isProjectiveMorphism_of_isProper_of_isCurve k g)
  have := Stacks.PicardFunctor.isAbelianVariety_jacobian B hX hk f σ hσ
  have hS : IsInCharacteristic (Spec (.of k)) p :=
    isInCharacteristic_spec k p (CharP.cast_eq_zero k p)
  have hΨ' : Ψ ≫ B.inclusion.map f =
      B.inclusion.map f ≫ absoluteFrobeniusPow (Spec (.of k)) p hS 0 := by
    change Ψ ≫ g = g ≫ 𝟙 (Spec (.of k))
    rw [Category.comp_id, hΨ]
  set A := (Stacks.PicardFunctor.jacobianGrp B hX hk f σ hσ).X
  have : SmoothOfRelativeDimension (genus (B.inclusion.map f)) A.hom :=
    Stacks.PicardFunctor.smoothOfRelativeDimension_picardSchemeDegreeComponent B hX hk f σ hσ 0
  have : Nonempty A.left := ⟨(η[A]).left (IsLocalRing.closedPoint k)⟩
  have hdimA : Stacks.Groupoids.abelianVarietyDimension A = genus g := by
    have h1 := topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field
      (genus (B.inclusion.map f)) A.hom
    have h2 := Stacks.Groupoids.topologicalKrullDim_eq_abelianVarietyDimension A
    rw [h1] at h2
    exact_mod_cast h2.symm
  exact ⟨A, inferInstance, inferInstance,
    Stacks.PicardFunctor.jacobianPointsAddEquiv B hX hk f σ hσ hdim,
    Stacks.PicardFunctor.jacobianFrobenius B hX hk f p hS 0 Ψ hΨ' σ hσ, inferInstance, hdimA,
    Stacks.PicardFunctor.jacobianPointsAddEquiv_comp_jacobianFrobenius B hX hk f p hS 0 Ψ hΨ'
      σ hσ hdim⟩

/-- Canonical `ZMod (ℓ ^ n)`-module structure on `Submodule.torsionBy ℤ P ((ℓ : ℤ) ^ n)`. -/
@[instance_reducible]
def torsionByZModPowModule {P : Type*} [AddCommGroup P] (ℓ n : ℕ) :
    Module (ZMod (ℓ ^ n)) (Submodule.torsionBy ℤ P ((ℓ : ℤ) ^ n)) :=
  AddCommGroup.zmodModule fun x => by
    ext1
    have hx := (Submodule.mem_torsionBy_iff _ _).mp x.2
    rw [← natCast_zsmul, Nat.cast_pow]
    exact hx

/-- **Rationality of the `ℓ`-adic characteristic polynomial of ANY `k`-endomorphism `Ψ : C ⟶ C`**
preserving `Pic⁰(C)` (e.g., any `k`-automorphism) on `Pic⁰(C)[ℓ^n]`, in characteristic `p ≠ ℓ`. -/
theorem exists_rat_charpoly_picard_endo
    {k : Type u} [Field k] [IsAlgClosed k] (p ℓ : ℕ) [hp : Fact p.Prime] [hℓ : Fact ℓ.Prime]
    [CharP k p] (hpℓ : p ≠ ℓ)
    {C : Scheme.{u}} (g : C ⟶ Spec (.of k)) [IsCurve k g] [Smooth g] [IsProper g]
    (Ψ : C ⟶ C) (hΨ : Ψ ≫ g = g)
    (u : (Stacks.Picard.picardDegree g (Stacks.Zeta.topologicalKrullDim_le_one g)).ker →+
      (Stacks.Picard.picardDegree g (Stacks.Zeta.topologicalKrullDim_le_one g)).ker)
    (hu : ∀ c, (u c : Stacks.Picard.ofScheme C) = Stacks.Picard.schemePullbackClass Ψ c) :
    letI : ∀ n : ℕ, Module (ZMod (ℓ ^ n))
        (Submodule.torsionBy ℤ
          (Stacks.Picard.picardDegree g (Stacks.Zeta.topologicalKrullDim_le_one g)).ker
          ((ℓ : ℤ) ^ n)) := fun n => torsionByZModPowModule ℓ n
    ∃ (χ : ℚ[X]) (F : ℤ_[ℓ][X]),
      χ.Monic ∧ χ.natDegree = 2 * genus g ∧
      F.map PadicInt.Coe.ringHom = χ.map (algebraMap ℚ ℚ_[ℓ]) ∧
      ∀ (n : ℕ) (E : Submodule.torsionBy ℤ
          (Stacks.Picard.picardDegree g (Stacks.Zeta.topologicalKrullDim_le_one g)).ker
          ((ℓ : ℤ) ^ n) ≃+ (Fin (2 * genus g) → ZMod (ℓ ^ n))),
        (Stacks.Picard.levelMatrix u n E).charpoly = F.map (PadicInt.toZModPow n) := by
  let _ : ∀ n : ℕ, Module (ZMod (ℓ ^ n))
      (Submodule.torsionBy ℤ
        (Stacks.Picard.picardDegree g (Stacks.Zeta.topologicalKrullDim_le_one g)).ker
        ((ℓ : ℤ) ^ n)) := fun n => torsionByZModPowModule ℓ n
  have hdim : topologicalKrullDim C ≤ 1 := Stacks.Zeta.topologicalKrullDim_le_one g
  obtain ⟨A, _, _, E, F_J, _, hdimA, hpts⟩ := exists_jacobianEndo_data p g hdim Ψ hΨ
  have : IsCommMonObj A := isCommMonObj_of_isProper_of_geometricallyIntegral A
  let E' : Additive (𝟙_ (Over (Spec (.of k))) ⟶ A) ≃+
      (Stacks.Picard.picardDegree g hdim).ker :=
    E.trans (Stacks.Zeta.picardDegreeZeroModelAddEquiv g hdim).symm
  have hE'v : ∀ y, ((E' y : (Stacks.Picard.picardDegree g hdim).ker) : Stacks.Picard.ofScheme C) =
      (Stacks.GluePicard.picardModelAddEquiv C.toRingedSpace).symm (E y).1 := fun y =>
    Stacks.Zeta.coe_picardDegreeZeroModelAddEquiv_symm g hdim (E y)
  have hE' : ∀ x, E' (Additive.ofMul (x ≫ F_J)) = u (E' (Additive.ofMul x)) := by
    intro x
    apply Subtype.ext
    rw [hu, hE'v, hE'v]
    exact hpts x
  obtain ⟨χ, hmon, hdeg, -, hR⟩ := Stacks.Groupoids.exists_endDegree_endPolyEval_eq_normForm A F_J
  have hℓk : (ℓ : k) ≠ 0 := by
    intro h0
    have hdvd : p ∣ ℓ := (CharP.cast_eq_zero_iff k p ℓ).mp h0
    exact hpℓ ((Nat.prime_dvd_prime_iff_eq hp.out hℓ.out).mp hdvd)
  have hP : ∀ N, Nonempty (Submodule.torsionBy ℤ (Stacks.Picard.picardDegree g hdim).ker
      ((ℓ : ℤ) ^ N) ≃+ (Fin (2 * genus g) → ZMod (ℓ ^ N))) := by
    intro N
    have hunit : IsUnit ((ℓ ^ N : ℕ) : k) := by
      rw [Nat.cast_pow]
      exact (isUnit_iff_ne_zero.mpr hℓk).pow N
    obtain ⟨e⟩ := Stacks.Groupoids.nonempty_torsionBy_addEquiv_of_isUnit k A (ℓ ^ N) hunit
    rw [hdimA] at e
    refine ⟨AddEquiv.trans ?_ e⟩
    exact
      { toFun := fun c => ⟨E'.symm c.1, by
          have hc := (Submodule.mem_torsionBy_iff _ _).mp c.2
          change (((ℓ ^ N : ℕ) : ℤ)) • E'.symm c.1 = 0
          rw [← map_zsmul, Nat.cast_pow, hc, map_zero]⟩
        invFun := fun x => ⟨E' x.1, by
          have hx : (((ℓ ^ N : ℕ) : ℤ)) • x.1 = 0 := x.2
          have hx' : ((ℓ : ℤ) ^ N) • x.1 = 0 := by exact_mod_cast hx
          rw [Submodule.mem_torsionBy_iff, ← map_zsmul, hx', map_zero]⟩
        left_inv := fun c => Subtype.ext (E'.apply_symm_apply c.1)
        right_inv := fun x => Subtype.ext (E'.symm_apply_apply x.1)
        map_add' := fun a b => Subtype.ext (map_add E'.symm a.1 b.1) }
  have hker : ∀ R : ℤ[X], ¬ (p : ℤ) ∣ R.coeff 0 → (∀ j, 1 ≤ j → (p : ℤ) ∣ R.coeff j) →
      (Nat.card (Polynomial.aeval (Stacks.Picard.asEnd u) R).ker : ℚ) =
        Stacks.Polynomial.normForm χ R := by
    intro R hR0 hRpos
    have := Stacks.Groupoids.isMonHom_endPolyEval F_J R
    have hd : IsUnit ((R.coeff 0 : ℤ) : k) :=
      isUnit_iff_ne_zero.mpr fun h => hR0 ((CharP.intCast_eq_zero_iff k p _).mp h)
    have hcount := Stacks.Groupoids.natCard_comp_eq_one_eq_endDegree k A
      (Stacks.Groupoids.endPolyEval F_J R) (R.coeff 0) hd
      (fun s v => comp_endPolyEval_eq_zpow_coeff_zero_of_charP p A F_J R hRpos s v)
    have hequiv : {x : 𝟙_ (Over (Spec (.of k))) ⟶ A //
        x ≫ Stacks.Groupoids.endPolyEval F_J R = 1} ≃
        (Polynomial.aeval (Stacks.Picard.asEnd u) R).ker :=
      Equiv.subtypeEquiv (Additive.ofMul.trans E'.toEquiv) fun x => by
        change _ ↔ Polynomial.aeval (Stacks.Picard.asEnd u) R (E' (Additive.ofMul x)) = 0
        rw [← Stacks.Zeta.endPolyEval_comp_eq_aeval F_J E' u hE' R x, AddEquiv.map_eq_zero_iff]
        exact ⟨fun h => by rw [h]; rfl, fun h => Additive.ofMul.injective h⟩
    rw [← Nat.card_congr hequiv, hcount]
    exact hR R
  obtain ⟨F, hFχ, hFlev⟩ := exists_charpoly_levelMatrix_eq_of_normForm_mod_p (ℓ := ℓ) u p hp.out hpℓ
    hP χ hmon (by rw [hdeg, hdimA]) hker
  exact ⟨χ, F, hmon, by rw [hdeg, hdimA], hFχ, hFlev⟩

end JacobianCharpoly

section TateModule

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct CategoryTheory.MonObj

universe u

/-- For a homomorphism `d : A →+ ℤ` and `m ≠ 0`, `ker(d)[m] ≃+ A[m]`. -/
def torsionByKerAddEquiv' {A : Type*} [AddCommGroup A] (d : A →+ ℤ) {m : ℤ} (hm : m ≠ 0) :
    Submodule.torsionBy ℤ d.ker m ≃+ Submodule.torsionBy ℤ A m where
  toFun x := ⟨x.1.1, (Submodule.mem_torsionBy_iff _ _).mpr
    (congrArg Subtype.val ((Submodule.mem_torsionBy_iff _ _).mp x.2))⟩
  invFun y := ⟨⟨y.1, by
      have h : m • d y.1 = 0 := by
        rw [← map_zsmul, (Submodule.mem_torsionBy_iff _ _).mp y.2, map_zero]
      rw [AddMonoidHom.mem_ker]
      exact (smul_eq_zero.mp h).resolve_left hm⟩,
    (Submodule.mem_torsionBy_iff _ _).mpr (Subtype.ext ((Submodule.mem_torsionBy_iff _ _).mp y.2))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- The integral `ℓ`-adic Tate module `T_ℓ(Pic(C)) = lim_n Pic(C)[ℓ^n]`. -/
structure picardTateInt (C : Scheme.{u}) (ℓ : ℕ) : Type (u + 1) where
  level : ∀ n : ℕ, Submodule.torsionBy ℤ (Stacks.Picard.ofScheme C) ((ℓ : ℤ) ^ n)
  compat : ∀ n : ℕ, (ℓ : ℤ) • (level (n + 1)).1 = (level n).1

namespace picardTateInt

variable {C : Scheme.{u}} {ℓ : ℕ}

@[ext]
lemma ext {x y : picardTateInt C ℓ} (h : ∀ n : ℕ, x.level n = y.level n) : x = y := by
  cases x; cases y; congr; exact _root_.funext h

instance : AddCommGroup (picardTateInt C ℓ) where
  add x y := ⟨fun n => x.level n + y.level n, fun n => by
    change (ℓ : ℤ) • ((x.level (n + 1)).1 + (y.level (n + 1)).1) = (x.level n).1 + (y.level n).1
    rw [smul_add, x.compat n, y.compat n]⟩
  zero := ⟨fun _ => 0, fun _ => smul_zero _⟩
  neg x := ⟨fun n => -(x.level n), fun n => by
    change (ℓ : ℤ) • (-(x.level (n + 1)).1) = -(x.level n).1
    rw [smul_neg, x.compat n]⟩
  nsmul n x := ⟨fun k => n • x.level k, fun k => by
    change (ℓ : ℤ) • (n • (x.level (k + 1)).1) = n • (x.level k).1
    rw [smul_comm, x.compat k]⟩
  zsmul n x := ⟨fun k => n • x.level k, fun k => by
    change (ℓ : ℤ) • (n • (x.level (k + 1)).1) = n • (x.level k).1
    rw [smul_comm, x.compat k]⟩
  add_assoc x y z := ext fun n => add_assoc (x.level n) (y.level n) (z.level n)
  zero_add x := ext fun n => zero_add (x.level n)
  add_zero x := ext fun n => add_zero (x.level n)
  nsmul_zero x := ext fun n => zero_nsmul (x.level n)
  nsmul_succ k x := ext fun n => succ_nsmul (x.level n) k
  zsmul_zero' x := ext fun n => zero_zsmul (x.level n)
  zsmul_succ' n x := ext fun k => Subtype.ext (by
    change ((n + 1 : ℕ) : ℤ) • (x.level k).1 = (n : ℤ) • (x.level k).1 + (x.level k).1
    rw [Nat.cast_succ, add_smul, one_smul])
  zsmul_neg' n x := ext fun k => Subtype.ext (by
    change (Int.negSucc n) • (x.level k).1 = -(((n + 1 : ℕ) : ℤ) • (x.level k).1)
    rw [Int.negSucc_eq, neg_smul, Nat.cast_succ])
  neg_add_cancel x := ext fun n => neg_add_cancel (x.level n)
  add_comm x y := ext fun n => add_comm (x.level n) (y.level n)

@[simp] lemma add_level (x y : picardTateInt C ℓ) (n : ℕ) :
    (x + y).level n = x.level n + y.level n := rfl

@[simp] lemma zero_level (n : ℕ) : (0 : picardTateInt C ℓ).level n = 0 := rfl

@[simp] lemma neg_level (x : picardTateInt C ℓ) (n : ℕ) : (-x).level n = -(x.level n) := rfl

/-- `ℤ_[ℓ]`-module structure on `picardTateInt C ℓ`, acting at level `n` via `PadicInt.toZModPow n`. -/
instance [hℓ : Fact ℓ.Prime] : Module ℤ_[ℓ] (picardTateInt C ℓ) where
  smul a x :=
    ⟨fun n =>
        ⟨((PadicInt.toZModPow n a).val : ℤ) • (x.level n).1, by
          rw [Submodule.mem_torsionBy_iff, smul_comm,
            (Submodule.mem_torsionBy_iff _ _).mp (x.level n).2, smul_zero]⟩,
      fun n => by
        dsimp only
        have hcast : ((PadicInt.toZModPow (n + 1) a).val : ZMod (ℓ ^ n)) =
            PadicInt.toZModPow n a := by
          have hcomp := PadicInt.cast_toZModPow (p := ℓ) n (n + 1) (Nat.le_succ n) a
          rw [← hcomp, ZMod.cast_eq_val]
        have hdvd : ((ℓ ^ n : ℕ) : ℤ) ∣
            ((PadicInt.toZModPow (n + 1) a).val : ℤ) - ((PadicInt.toZModPow n a).val : ℤ) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          rw [hcast, ZMod.natCast_zmod_val, sub_self]
        obtain ⟨q, hq⟩ := hdvd
        have hstep : (ℓ : ℤ) • (((PadicInt.toZModPow (n + 1) a).val : ℤ) • (x.level (n + 1)).1) =
            ((PadicInt.toZModPow (n + 1) a).val : ℤ) • (x.level n).1 := by
          rw [smul_comm, x.compat n]
        rw [Nat.cast_pow] at hq
        rw [hstep, show ((PadicInt.toZModPow (n + 1) a).val : ℤ) =
            ((PadicInt.toZModPow n a).val : ℤ) + (ℓ : ℤ) ^ n * q by linarith,
          add_smul, mul_comm, mul_smul, (Submodule.mem_torsionBy_iff _ _).mp (x.level n).2,
          smul_zero, add_zero]⟩
  one_smul x := ext fun n => Subtype.ext <| by
    change ((PadicInt.toZModPow n 1).val : ℤ) • (x.level n).1 = (x.level n).1
    rcases n with _ | n
    · have h0 : (x.level 0).1 = 0 := by
        have h := (Submodule.mem_torsionBy_iff _ _).mp (x.level 0).2
        change (1 : ℤ) • (x.level 0).1 = 0 at h
        rw [one_smul] at h
        exact h
      rw [h0, smul_zero]
    · have hlt : 1 < ℓ ^ (n + 1) := Nat.one_lt_pow (Nat.succ_ne_zero n) hℓ.out.one_lt
      have : Fact (1 < ℓ ^ (n + 1)) := ⟨hlt⟩
      rw [map_one, ZMod.val_one, Nat.cast_one, one_smul]
  mul_smul a b x := ext fun n => Subtype.ext <| by
    change ((PadicInt.toZModPow n (a * b)).val : ℤ) • (x.level n).1 =
      ((PadicInt.toZModPow n a).val : ℤ) • ((PadicInt.toZModPow n b).val : ℤ) • (x.level n).1
    rw [smul_smul, ← sub_eq_zero, ← sub_smul]
    have hdvd : ((ℓ ^ n : ℕ) : ℤ) ∣
        (((PadicInt.toZModPow n (a * b)).val : ℤ) -
          ((PadicInt.toZModPow n a).val : ℤ) * ((PadicInt.toZModPow n b).val : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [map_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_self]
    obtain ⟨q, hq⟩ := hdvd
    rw [Nat.cast_pow] at hq
    rw [hq, mul_comm, mul_smul, (Submodule.mem_torsionBy_iff _ _).mp (x.level n).2, smul_zero]
  smul_zero a := ext fun n => Subtype.ext (smul_zero _)
  smul_add a x y := ext fun n => Subtype.ext (smul_add _ _ _)
  add_smul a b x := ext fun n => Subtype.ext <| by
    change ((PadicInt.toZModPow n (a + b)).val : ℤ) • (x.level n).1 =
      ((PadicInt.toZModPow n a).val : ℤ) • (x.level n).1 +
        ((PadicInt.toZModPow n b).val : ℤ) • (x.level n).1
    rw [← sub_eq_zero]
    have hdiff : ((PadicInt.toZModPow n (a + b)).val : ℤ) • (x.level n).1 -
        (((PadicInt.toZModPow n a).val : ℤ) • (x.level n).1 +
          ((PadicInt.toZModPow n b).val : ℤ) • (x.level n).1) =
        (((PadicInt.toZModPow n (a + b)).val : ℤ) -
          ((PadicInt.toZModPow n a).val : ℤ) - ((PadicInt.toZModPow n b).val : ℤ)) • (x.level n).1 := by
      rw [sub_smul, sub_smul, sub_add_eq_sub_sub]
    rw [hdiff]
    have hdvd : ((ℓ ^ n : ℕ) : ℤ) ∣
        ((PadicInt.toZModPow n (a + b)).val : ℤ) -
          ((PadicInt.toZModPow n a).val : ℤ) - ((PadicInt.toZModPow n b).val : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [map_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      ring
    obtain ⟨q, hq⟩ := hdvd
    rw [Nat.cast_pow] at hq
    rw [hq, mul_comm, mul_smul, (Submodule.mem_torsionBy_iff _ _).mp (x.level n).2, smul_zero]
  zero_smul x := ext fun n => Subtype.ext (by
    change ((PadicInt.toZModPow n 0).val : ℤ) • (x.level n).1 = 0
    rw [map_zero, ZMod.val_zero, Nat.cast_zero, zero_smul])

/-- Functorial `ℤ_[ℓ]`-linear map on `picardTateInt` induced by any additive map `Pic(C) →+ Pic(C')`. -/
def map [Fact ℓ.Prime] {C₁ C₂ : Scheme.{u}}
    (f : Stacks.Picard.ofScheme C₁ →+ Stacks.Picard.ofScheme C₂) :
    picardTateInt C₁ ℓ →ₗ[ℤ_[ℓ]] picardTateInt C₂ ℓ where
  toFun x :=
    ⟨fun n => ⟨f (x.level n).1, by
        rw [Submodule.mem_torsionBy_iff, ← map_zsmul,
          (Submodule.mem_torsionBy_iff _ _).mp (x.level n).2, map_zero]⟩,
      fun n => by
        change (ℓ : ℤ) • f (x.level (n + 1)).1 = f (x.level n).1
        rw [← map_zsmul, x.compat n]⟩
  map_add' _ _ := ext fun _ => Subtype.ext (map_add f _ _)
  map_smul' a x := ext fun n => Subtype.ext (by
    change f (((PadicInt.toZModPow n a).val : ℤ) • (x.level n).1) =
      ((PadicInt.toZModPow n a).val : ℤ) • f (x.level n).1
    exact map_zsmul f _ _)

lemma map_id [Fact ℓ.Prime] :
    picardTateInt.map (C₁ := C) (C₂ := C) (ℓ := ℓ) (AddMonoidHom.id _) = LinearMap.id :=
  LinearMap.ext fun _ => ext fun _ => Subtype.ext rfl

lemma map_comp [Fact ℓ.Prime] {C₁ C₂ C₃ : Scheme.{u}}
    (f : Stacks.Picard.ofScheme C₂ →+ Stacks.Picard.ofScheme C₃)
    (g : Stacks.Picard.ofScheme C₁ →+ Stacks.Picard.ofScheme C₂) :
    picardTateInt.map (ℓ := ℓ) (f.comp g) =
      (picardTateInt.map (ℓ := ℓ) f).comp (picardTateInt.map (ℓ := ℓ) g) :=
  LinearMap.ext fun _ => ext fun _ => Subtype.ext rfl

lemma map_add_hom [Fact ℓ.Prime] {C₁ C₂ : Scheme.{u}}
    (f₁ f₂ : Stacks.Picard.ofScheme C₁ →+ Stacks.Picard.ofScheme C₂) :
    picardTateInt.map (ℓ := ℓ) (f₁ + f₂) =
      picardTateInt.map (ℓ := ℓ) f₁ + picardTateInt.map (ℓ := ℓ) f₂ :=
  LinearMap.ext fun _ => ext fun _ => Subtype.ext rfl

lemma map_nsmul_hom [Fact ℓ.Prime] {C₁ C₂ : Scheme.{u}} (m : ℕ)
    (f : Stacks.Picard.ofScheme C₁ →+ Stacks.Picard.ofScheme C₂) :
    picardTateInt.map (ℓ := ℓ) (m • f) = m • picardTateInt.map (ℓ := ℓ) f :=
  LinearMap.ext fun _ => ext fun _ => Subtype.ext rfl

end picardTateInt

/-- The rational `ℓ`-adic Tate module `V_ℓ(Pic(C)) = ℚ_[ℓ] ⊗_{ℤ_[ℓ]} T_ℓ(Pic(C))`. -/
abbrev picardTateRat (C : Scheme.{u}) (ℓ : ℕ) [Fact ℓ.Prime] : Type (u + 1) :=
  ℚ_[ℓ] ⊗[ℤ_[ℓ]] picardTateInt C ℓ

/-- Functorial `ℚ_[ℓ]`-linear map on `picardTateRat` induced by any additive map `Pic(C) →+ Pic(C')`. -/
def picardTateRatMap {C₁ C₂ : Scheme.{u}} {ℓ : ℕ} [Fact ℓ.Prime]
    (f : Stacks.Picard.ofScheme C₁ →+ Stacks.Picard.ofScheme C₂) :
    picardTateRat C₁ ℓ →ₗ[ℚ_[ℓ]] picardTateRat C₂ ℓ :=
  (picardTateInt.map (ℓ := ℓ) f).baseChange ℚ_[ℓ]

/-- For a smooth proper curve `C` over algebraically closed `k` and prime `ℓ` invertible in `k`,
`picardTateInt C ℓ` is a free `ℤ_[ℓ]`-module of rank `2 * genus g`, compatibly with
`Pic(C)[ℓ^n] ≃+ (Fin (2 * genus g) → ZMod (ℓ ^ n))` at every level `n`. -/
theorem exists_picardTateInt_equiv_fin
    {k : Type u} [Field k] [IsAlgClosed k] (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (hℓk : (ℓ : k) ≠ 0)
    {C : Scheme.{u}} (g : C ⟶ Spec (.of k)) [IsCurve k g] [Smooth g] [IsProper g] :
    ∃ (Φ : (Fin (2 * genus g) → ℤ_[ℓ]) ≃ₗ[ℤ_[ℓ]] picardTateInt C ℓ)
      (E : ∀ n : ℕ, Submodule.torsionBy ℤ (Stacks.Picard.ofScheme C) ((ℓ : ℤ) ^ n) ≃+
        (Fin (2 * genus g) → ZMod (ℓ ^ n))),
      ∀ (n : ℕ) (c : Fin (2 * genus g) → ℤ_[ℓ]),
        E n ((Φ c).level n) = fun i => PadicInt.toZModPow n (c i) := by
  classical
  have hdim : topologicalKrullDim C ≤ 1 := Stacks.Zeta.topologicalKrullDim_le_one g
  have hℓ_unit : IsUnit (ℓ : k) := isUnit_iff_ne_zero.mpr hℓk
  have hℓpow_unit : ∀ n : ℕ, IsUnit ((ℓ ^ n : ℕ) : k) := fun n => by
    rw [Nat.cast_pow]; exact hℓ_unit.pow n
  have hJac : ∃ (A : Over (Spec (.of k))) (_ : GrpObj A) (_ : IsAbelianVariety k A)
      (_ : Additive (𝟙_ (Over (Spec (.of k))) ⟶ A) ≃+ picardDegreeZero k g hdim),
      Stacks.Groupoids.abelianVarietyDimension A = genus g := by
    let S₀ : Set Scheme.{u} := {C, Spec (.of k)}
    have : Small.{u} S₀ := by dsimp [S₀]; infer_instance
    obtain ⟨B, hB⟩ := BigFppfSite.exists_containing S₀
    have hX : B.Contains C := hB C (by simp [S₀])
    have hk : B.Contains (Spec (.of k)) := hB _ (by simp [S₀])
    let f : B.obj hX ⟶ B.obj hk := ObjectProperty.homMk g
    have : IsCurve k (B.inclusion.map f) := ‹IsCurve k g›
    have : Smooth (B.inclusion.map f) := ‹Smooth g›
    have : IsProper (B.inclusion.map f) := ‹IsProper g›
    have : IrreducibleSpace C := inferInstance
    have : GeometricallyIrreducible (B.inclusion.map f) :=
      geometricallyIrreducible_of_irreducibleSpace_of_isSepClosed k C g
    have hproj : IsProjective (B.inclusion.map f) :=
      (isProjectiveVariety_iff_isProjective k g).1
        ((isProjectiveVariety_iff_isProjectiveMorphism k g).2
          (isProjectiveMorphism_of_isProper_of_isCurve k g))
    have : IsProjectiveVariety k (B.inclusion.map f) :=
      (isProjectiveVariety_iff_isProjective k g).2 hproj
    have : Nonempty C := inferInstance
    obtain ⟨σ, hσ⟩ := Stacks.RigidifiedPicard.exists_section_of_smooth_of_isSepClosed k g
    have := Stacks.RigidifiedPicard.isRepresentable_picardFunctor_of_isSepClosed k B hX hk f
      (isProjectiveMorphism_of_isProper_of_isCurve k g)
    have := Stacks.PicardFunctor.isAbelianVariety_jacobian B hX hk f σ hσ
    set A := (Stacks.PicardFunctor.jacobianGrp B hX hk f σ hσ).X
    have : SmoothOfRelativeDimension (genus (B.inclusion.map f)) A.hom :=
      Stacks.PicardFunctor.smoothOfRelativeDimension_picardSchemeDegreeComponent B hX hk f σ hσ 0
    have : Nonempty A.left := ⟨(η[A]).left (IsLocalRing.closedPoint k)⟩
    have hdimA : Stacks.Groupoids.abelianVarietyDimension A = genus g := by
      have h1 := topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field
        (genus (B.inclusion.map f)) A.hom
      have h2 := Stacks.Groupoids.topologicalKrullDim_eq_abelianVarietyDimension A
      rw [h1] at h2
      exact_mod_cast h2.symm
    exact ⟨A, inferInstance, inferInstance,
      Stacks.PicardFunctor.jacobianPointsAddEquiv B hX hk f σ hσ hdim, hdimA⟩
  obtain ⟨A, _, _, E_J, hdimA⟩ := hJac
  have hPic_tors : ∀ n : ℕ,
      Nonempty (Submodule.torsionBy ℤ (Stacks.Picard.ofScheme C) ((ℓ : ℤ) ^ n) ≃+
        (Fin (2 * genus g) → ZMod (ℓ ^ n))) := by
    intro n
    obtain ⟨eA⟩ := Stacks.Groupoids.nonempty_torsionBy_addEquiv_of_isUnit k A (ℓ ^ n) (hℓpow_unit n)
    rw [hdimA] at eA
    let M := Stacks.GluePicard.picardModelAddEquiv C.toRingedSpace
    have hℓn0 : ℓ ^ n ≠ 0 := pow_ne_zero n hℓ.out.ne_zero
    have hdeg : ∀ x : Submodule.torsionBy ℤ (Stacks.Picard.ofScheme C) ((ℓ : ℤ) ^ n),
        M x.1 ∈ picardDegreeZero k g hdim := fun x =>
      mem_picardDegreeZero_of_nsmul_eq_zero k g hdim hℓn0 _ (by
        rw [← map_nsmul, ← natCast_zsmul, Nat.cast_pow,
          (Submodule.mem_torsionBy_iff _ _).1 x.2, map_zero])
    let F : Submodule.torsionBy ℤ (Stacks.Picard.ofScheme C) ((ℓ : ℤ) ^ n) ≃+
        AddSubgroup.torsionBy (Additive (𝟙_ (Over (Spec (.of k))) ⟶ A)) (ℓ ^ n) :=
      { toFun := fun x => ⟨E_J.symm ⟨M x.1, hdeg x⟩, by
          change _ ∈ Submodule.torsionBy ℤ _ _
          rw [Submodule.mem_torsionBy_iff, ← map_zsmul, AddEquiv.map_eq_zero_iff]
          apply Subtype.ext
          change (((ℓ ^ n : ℕ) : ℤ)) • M x.1 = 0
          rw [Nat.cast_pow, ← map_zsmul, (Submodule.mem_torsionBy_iff _ _).1 x.2, map_zero]⟩
        invFun := fun y => ⟨M.symm (E_J y.1).1, by
          rw [Submodule.mem_torsionBy_iff, ← map_zsmul, AddEquiv.map_eq_zero_iff]
          change ((ℓ : ℤ) ^ n • E_J y.1).1 = 0
          have hy := (Submodule.mem_torsionBy_iff _ _).1 y.2
          have hy' : ((ℓ : ℤ) ^ n) • y.1 = 0 := by exact_mod_cast hy
          rw [← map_zsmul, hy', map_zero]
          rfl⟩
        left_inv := fun x => Subtype.ext (by
          change M.symm (E_J (E_J.symm _)).1 = x.1
          rw [AddEquiv.apply_symm_apply, AddEquiv.symm_apply_apply])
        right_inv := fun y => Subtype.ext (by
          change E_J.symm ⟨M (M.symm (E_J y.1).1), _⟩ = y.1
          simp only [AddEquiv.apply_symm_apply, Subtype.coe_eta, AddEquiv.symm_apply_apply])
        map_add' := fun a b => Subtype.ext (by
          change E_J.symm ⟨M (a.1 + b.1), _⟩ = E_J.symm ⟨M a.1, _⟩ + E_J.symm ⟨M b.1, _⟩
          rw [← map_add]
          congr 1
          exact Subtype.ext (map_add M a.1 b.1)) }
    exact ⟨F.trans eA⟩
  have hdiv : ∀ (n : ℕ) (y : Submodule.torsionBy ℤ (Stacks.Picard.ofScheme C) ((ℓ : ℤ) ^ n)),
      ∃ z : Submodule.torsionBy ℤ (Stacks.Picard.ofScheme C) ((ℓ : ℤ) ^ (n + 1)),
        (ℓ : ℤ) • z.1 = y.1 := by
    intro n y
    have hy_deg : Stacks.Picard.picardDegree g hdim y.1 = 0 := by
      have h0 : ((ℓ : ℤ) ^ n) • Stacks.Picard.picardDegree g hdim y.1 = 0 := by
        rw [← map_zsmul, (Submodule.mem_torsionBy_iff _ _).mp y.2, map_zero]
      exact (smul_eq_zero.mp h0).resolve_left (pow_ne_zero n (by exact_mod_cast hℓ.out.ne_zero))
    obtain ⟨z, hz⟩ := Stacks.Picard.exists_nsmul_eq_of_picardDegree_eq_zero g hdim hℓ_unit y.1 hy_deg
    have hz_zsmul : (ℓ : ℤ) • z = y.1 := by
      rw [← natCast_zsmul] at hz
      exact hz
    refine ⟨⟨z, ?_⟩, hz_zsmul⟩
    rw [Submodule.mem_torsionBy_iff, pow_succ, mul_smul, hz_zsmul]
    exact (Submodule.mem_torsionBy_iff _ _).mp y.2
  obtain ⟨e₁⟩ := hPic_tors 1
  let b₁ : Fin (2 * genus g) → Submodule.torsionBy ℤ (Stacks.Picard.ofScheme C) ((ℓ : ℤ) ^ 1) :=
    fun i => e₁.symm (Pi.single i 1)
  have hlift : ∀ i : Fin (2 * genus g), ∃ x : picardTateInt C ℓ, x.level 1 = b₁ i := by
    intro i
    let seqSucc : ∀ n : ℕ, Submodule.torsionBy ℤ (Stacks.Picard.ofScheme C) ((ℓ : ℤ) ^ (n + 1)) :=
      Nat.rec (b₁ i) (fun n prev => (hdiv (n + 1) prev).choose)
    let seq : ∀ n : ℕ, Submodule.torsionBy ℤ (Stacks.Picard.ofScheme C) ((ℓ : ℤ) ^ n) :=
      fun n => match n with
        | 0 => 0
        | k + 1 => seqSucc k
    refine ⟨⟨seq, fun n => ?_⟩, rfl⟩
    cases n with
    | zero =>
      change (ℓ : ℤ) • (b₁ i).1 = 0
      have h := (Submodule.mem_torsionBy_iff _ _).mp (b₁ i).2
      set y : Stacks.Picard.ofScheme C := (b₁ i).1
      rw [pow_one] at h
      exact h
    | succ n =>
      exact (hdiv (n + 1) (seqSucc n)).choose_spec
  choose x hx using hlift
  let Φ_lin : (Fin (2 * genus g) → ℤ_[ℓ]) →ₗ[ℤ_[ℓ]] picardTateInt C ℓ :=
    { toFun := fun c => ∑ i : Fin (2 * genus g), c i • x i
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  let ψ : ∀ n : ℕ, (Fin (2 * genus g) → ZMod (ℓ ^ n)) →+
      Submodule.torsionBy ℤ (Stacks.Picard.ofScheme C) ((ℓ : ℤ) ^ n) := fun n =>
    { toFun := fun v => ∑ i : Fin (2 * genus g), ((v i).val : ℤ) • (x i).level n
      map_zero' := by
        refine Finset.sum_eq_zero fun i _ => ?_
        simp only [Pi.zero_apply, ZMod.val_zero, Nat.cast_zero]
        exact zero_smul ℤ _
      map_add' := fun v w => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Subtype.ext ?_
        change (((v i + w i).val : ℤ)) • ((x i).level n).1 =
          ((v i).val : ℤ) • ((x i).level n).1 + ((w i).val : ℤ) • ((x i).level n).1
        rw [← add_smul, ← sub_eq_zero, ← sub_smul]
        have hdvd : ((ℓ ^ n : ℕ) : ℤ) ∣
            ((v i + w i).val : ℤ) - (((v i).val : ℤ) + ((w i).val : ℤ)) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_self]
        obtain ⟨q, hq⟩ := hdvd
        rw [Nat.cast_pow] at hq
        rw [hq, mul_comm, mul_smul, (Submodule.mem_torsionBy_iff _ _).mp ((x i).level n).2, smul_zero] }
  have hΦ_level : ∀ (n : ℕ) (c : Fin (2 * genus g) → ℤ_[ℓ]),
      (Φ_lin c).level n = ψ n (fun i => PadicInt.toZModPow n (c i)) := by
    intro n c
    change (∑ i : Fin (2 * genus g), c i • x i).level n = _
    have hsum_eval : ∀ (s : Finset (Fin (2 * genus g))) (f : Fin (2 * genus g) → picardTateInt C ℓ),
        (∑ i ∈ s, f i).level n = ∑ i ∈ s, (f i).level n := by
      intro s f
      induction s using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, picardTateInt.add_level, ih]
    rw [hsum_eval]
    rfl
  have hψ_inj : ∀ n : ℕ, Function.Injective (ψ n) := by
    intro n
    induction n with
    | zero =>
      intro v w _
      ext i
      have : Subsingleton (ZMod (ℓ ^ 0)) := by rw [pow_zero]; infer_instance
      exact Subsingleton.elim _ _
    | succ n ih =>
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hℓ_iter : ∀ (k m : ℕ) (y : picardTateInt C ℓ),
          ((ℓ : ℤ) ^ k) • (y.level (m + k)).1 = (y.level m).1 := by
        intro k
        induction k with
        | zero =>
          intro m y
          rw [pow_zero, Nat.add_zero, one_smul]
        | succ k ihk =>
          intro m y
          rw [pow_succ, mul_smul, show m + (k + 1) = (m + k) + 1 by omega, y.compat (m + k), ihk m y]
      have hψ_val : ∀ (m : ℕ) (u : Fin (2 * genus g) → ZMod (ℓ ^ m)),
          (ψ m u).1 = ∑ i : Fin (2 * genus g), ((u i).val : ℤ) • ((x i).level m).1 := by
        intro m u
        change (∑ i : Fin (2 * genus g), ((u i).val : ℤ) • (x i).level m).1 = _
        rw [AddSubmonoidClass.coe_finsetSum]
        rfl
      have hv_mod_ℓ : ∀ i : Fin (2 * genus g), ((v i).val : ZMod (ℓ ^ 1)) = 0 := by
        have h1 : (ℓ : ℤ) ^ n • (ψ (n + 1) v).1 = 0 := by
          rw [hv]; exact smul_zero _
        have h2 : (ℓ : ℤ) ^ n • (ψ (n + 1) v).1 =
            ∑ i : Fin (2 * genus g), ((v i).val : ℤ) • (b₁ i).1 := by
          rw [hψ_val, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_comm]
          have h1n : (ℓ : ℤ) ^ n • ((x i).level (n + 1)).1 = (b₁ i).1 := by
            have h := hℓ_iter n 1 (x i)
            rw [show 1 + n = n + 1 by omega] at h
            rw [h, hx i]
          rw [h1n]
        have h3 : (∑ i : Fin (2 * genus g), ((v i).val : ℤ) • b₁ i) = 0 := by
          apply Subtype.ext
          rw [AddSubmonoidClass.coe_finsetSum]
          change (∑ i : Fin (2 * genus g), ((v i).val : ℤ) • (b₁ i).1) = 0
          rw [← h2, h1]
        have h4 : ∑ c : Fin (2 * genus g), ((v c).val : ℤ) • (Pi.single c (1 : ZMod (ℓ ^ 1))) = 0 := by
          have h := congrArg e₁ h3
          rw [map_sum, map_zero] at h
          refine (Finset.sum_congr rfl fun c _ => ?_).symm.trans h
          rw [map_zsmul]
          exact congrArg (((v c).val : ℤ) • ·) (e₁.apply_symm_apply _)
        intro i
        have hi := congrFun h4 i
        rw [Finset.sum_apply, Pi.zero_apply, Finset.sum_eq_single i] at hi
        · simpa only [Pi.smul_apply, Pi.single_eq_same, zsmul_eq_mul, mul_one,
            Int.cast_natCast] using hi
        · intro j _ hji
          simp only [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hji), smul_zero]
        · intro hnot; exact absurd (Finset.mem_univ i) hnot
      have hdvd_val : ∀ i : Fin (2 * genus g), ℓ ∣ (v i).val := by
        intro i
        have h := hv_mod_ℓ i
        rw [pow_one, ZMod.natCast_eq_zero_iff] at h
        exact h
      choose q hq using hdvd_val
      let w : Fin (2 * genus g) → ZMod (ℓ ^ n) := fun i => (q i : ZMod (ℓ ^ n))
      have hw0 : ψ n w = 0 := by
        apply Subtype.ext
        have hv0 : (ψ (n + 1) v).1 = 0 := congrArg Subtype.val hv
        rw [hψ_val]
        have hstep : ∑ i : Fin (2 * genus g), ((v i).val : ℤ) • ((x i).level (n + 1)).1 =
            ∑ i : Fin (2 * genus g), ((q i : ℤ)) • ((x i).level n).1 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hq i, Nat.cast_mul, mul_comm, mul_smul, (x i).compat n]
        have hmod : ∀ i : Fin (2 * genus g),
            ((w i).val : ℤ) • ((x i).level n).1 = (q i : ℤ) • ((x i).level n).1 := by
          intro i
          rw [← sub_eq_zero, ← sub_smul]
          have hd : ((ℓ ^ n : ℕ) : ℤ) ∣ ((w i).val : ℤ) - (q i : ℤ) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            push_cast
            simp [w]
          obtain ⟨t, ht⟩ := hd
          rw [Nat.cast_pow] at ht
          rw [ht, mul_comm, mul_smul, (Submodule.mem_torsionBy_iff _ _).mp ((x i).level n).2, smul_zero]
        have hsum_eq : ∑ i : Fin (2 * genus g), ((w i).val : ℤ) • ((x i).level n).1 =
            ∑ i : Fin (2 * genus g), (q i : ℤ) • ((x i).level n).1 :=
          Finset.sum_congr rfl fun i _ => hmod i
        rw [hsum_eq, ← hstep, ← hψ_val, hv0]
        rfl
      have hw_zero : w = 0 := ih (hw0.trans (map_zero (ψ n)).symm)
      ext i
      have hqi : ℓ ^ n ∣ q i := by
        have h := congrFun hw_zero i
        simp only [w, Pi.zero_apply, ZMod.natCast_eq_zero_iff] at h
        exact h
      have hvi : ℓ ^ (n + 1) ∣ (v i).val := by
        rw [hq i, pow_succ']
        exact mul_dvd_mul_left ℓ hqi
      have hv_cast : ((v i).val : ZMod (ℓ ^ (n + 1))) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr hvi
      simpa using hv_cast
  have hψ_bij : ∀ n : ℕ, Function.Bijective (ψ n) := by
    intro n
    obtain ⟨en⟩ := hPic_tors n
    have : NeZero (ℓ ^ n) := ⟨pow_ne_zero n hℓ.out.ne_zero⟩
    let _ : Fintype (Submodule.torsionBy ℤ (Stacks.Picard.ofScheme C) ((ℓ : ℤ) ^ n)) :=
      Fintype.ofEquiv _ en.symm.toEquiv
    exact (Fintype.bijective_iff_injective_and_card (ψ n)).mpr
      ⟨hψ_inj n, Fintype.card_congr en.symm.toEquiv⟩
  let E : ∀ n : ℕ, Submodule.torsionBy ℤ (Stacks.Picard.ofScheme C) ((ℓ : ℤ) ^ n) ≃+
      (Fin (2 * genus g) → ZMod (ℓ ^ n)) :=
    fun n => (AddEquiv.ofBijective (ψ n) (hψ_bij n)).symm
  have hE_compat : ∀ (n : ℕ) (y : picardTateInt C ℓ) (i : Fin (2 * genus g)),
      ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ ^ n)) (E (n + 1) (y.level (n + 1)) i) =
        E n (y.level n) i := by
    intro n y i
    set v := E (n + 1) (y.level (n + 1))
    have hv : ψ (n + 1) v = y.level (n + 1) :=
      (AddEquiv.ofBijective (ψ (n + 1)) (hψ_bij (n + 1))).apply_symm_apply _
    let v' : Fin (2 * genus g) → ZMod (ℓ ^ n) :=
      fun j => ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ ^ n)) (v j)
    have hv' : ψ n v' = y.level n := by
      apply Subtype.ext
      have h1 : (ℓ : ℤ) • (ψ (n + 1) v).1 = (y.level n).1 := by rw [hv]; exact y.compat n
      rw [← h1]
      have hψ_val : ∀ (m : ℕ) (u : Fin (2 * genus g) → ZMod (ℓ ^ m)),
          (ψ m u).1 = ∑ j : Fin (2 * genus g), ((u j).val : ℤ) • ((x j).level m).1 := by
        intro m u
        change (∑ j : Fin (2 * genus g), ((u j).val : ℤ) • (x j).level m).1 = _
        rw [AddSubmonoidClass.coe_finsetSum]
        rfl
      rw [hψ_val, hψ_val, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_comm, (x j).compat n, ← sub_eq_zero, ← sub_smul]
      have hd : ((ℓ ^ n : ℕ) : ℤ) ∣ ((v' j).val : ℤ) - ((v j).val : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [ZMod.natCast_zmod_val]
        have hcast : ((v j).val : ZMod (ℓ ^ n)) = v' j := by
          change ((v j).val : ZMod (ℓ ^ n)) =
            ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ ^ n)) (v j)
          rw [ZMod.castHom_apply, ZMod.cast_eq_val]
        rw [hcast, sub_self]
      obtain ⟨t, ht⟩ := hd
      rw [Nat.cast_pow] at ht
      rw [ht, mul_comm, mul_smul, (Submodule.mem_torsionBy_iff _ _).mp ((x j).level n).2, smul_zero]
    have heq : E n (y.level n) = v' := by
      rw [← hv']
      exact (AddEquiv.ofBijective (ψ n) (hψ_bij n)).symm_apply_apply v'
    exact (congrFun heq i).symm
  have hΦ_bij : Function.Bijective Φ_lin := by
    constructor
    · intro c₁ c₂ hc
      funext i
      refine PadicInt.ext_of_toZModPow.mp fun n => ?_
      have h1 := congrArg (fun y : picardTateInt C ℓ => E n (y.level n) i) hc
      rw [hΦ_level n c₁, hΦ_level n c₂] at h1
      have hEψ : ∀ (v : Fin (2 * genus g) → ZMod (ℓ ^ n)), E n (ψ n v) = v :=
        fun v => (AddEquiv.ofBijective (ψ n) (hψ_bij n)).symm_apply_apply v
      simpa only [hEψ] using h1
    · intro y
      have hdvd_seq : ∀ (i : Fin (2 * genus g)) (n : ℕ),
          (ℓ : ℤ) ^ n ∣
            (((E (n + 1) (y.level (n + 1)) i).val : ℤ) - ((E n (y.level n) i).val : ℤ)) := by
        intro i n
        have h1 : ((ℓ ^ n : ℕ) : ℤ) ∣
            (((E (n + 1) (y.level (n + 1)) i).val : ℤ) - ((E n (y.level n) i).val : ℤ)) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          have hcomp := hE_compat n y i
          have hcast : ((E (n + 1) (y.level (n + 1)) i).val : ZMod (ℓ ^ n)) = E n (y.level n) i := by
            rw [← hcomp, ZMod.castHom_apply, ZMod.cast_eq_val]
          rw [hcast, ZMod.natCast_zmod_val, sub_self]
        simpa only [Nat.cast_pow] using h1
      let c : Fin (2 * genus g) → ℤ_[ℓ] := fun i =>
        PadicInt.ofIntSeq (fun n => ((E n (y.level n) i).val : ℤ))
          (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub (fun n => ((E n (y.level n) i).val : ℤ)) ℓ
            (fun n => by simpa [sub_eq_add_neg] using hdvd_seq i n))
      refine ⟨c, picardTateInt.ext fun n => ?_⟩
      rw [hΦ_level n c]
      apply (E n).injective
      have hEψ : E n (ψ n (fun i => PadicInt.toZModPow n (c i))) =
          fun i => PadicInt.toZModPow n (c i) :=
        (AddEquiv.ofBijective (ψ n) (hψ_bij n)).symm_apply_apply _
      rw [hEψ]
      ext i
      have hto := PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub
        (f := fun m => ((E m (y.level m) i).val : ℤ)) (p := ℓ)
        (hi := fun m => by simpa [sub_eq_add_neg] using hdvd_seq i m) n
      change PadicInt.toZModPow n (c i) = E n (y.level n) i
      rw [show c i = PadicInt.ofIntSeq _ _ from rfl, hto, Int.cast_natCast]
      exact ZMod.natCast_zmod_val _
  refine ⟨LinearEquiv.ofBijective Φ_lin hΦ_bij, E, fun n c => ?_⟩
  change E n ((Φ_lin c).level n) = _
  rw [hΦ_level n c]
  exact (AddEquiv.ofBijective (ψ n) (hψ_bij n)).symm_apply_apply _

/-- `picardTateRat C ℓ` is a `2g`-dimensional `ℚ_[ℓ]`-vector space. -/
theorem finrank_picardTateRat
    {k : Type u} [Field k] [IsAlgClosed k] (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (hℓk : (ℓ : k) ≠ 0)
    {C : Scheme.{u}} (g : C ⟶ Spec (.of k)) [IsCurve k g] [Smooth g] [IsProper g] :
    Module.Finite ℚ_[ℓ] (picardTateRat C ℓ) ∧
      Module.finrank ℚ_[ℓ] (picardTateRat C ℓ) = 2 * genus g := by
  obtain ⟨Φ, -, -⟩ := exists_picardTateInt_equiv_fin ℓ hℓk g
  let b : Module.Basis (Fin (2 * genus g)) ℤ_[ℓ] (picardTateInt C ℓ) :=
    (Pi.basisFun ℤ_[ℓ] (Fin (2 * genus g))).map Φ
  let eRat : (Fin (2 * genus g) → ℚ_[ℓ]) ≃ₗ[ℚ_[ℓ]] picardTateRat C ℓ :=
    (b.baseChange ℚ_[ℓ]).equivFun.symm
  exact ⟨Module.Finite.equiv eRat, by rw [← eRat.finrank_eq, Module.finrank_fin_fun]⟩

/-- The matrix of `picardTateInt.map f` in the basis `Φ` reduces mod `ℓ^n` to `levelMatrix`
on `Pic⁰(C)[ℓ^n]`, and `picardTateRatMap f` has the same characteristic polynomial and trace! -/
theorem charpoly_and_trace_picardTateRatMap
    {k : Type u} [Field k] [IsAlgClosed k] (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (hℓk : (ℓ : k) ≠ 0)
    {C : Scheme.{u}} (g : C ⟶ Spec (.of k)) [IsCurve k g] [Smooth g] [IsProper g]
    (f : Stacks.Picard.ofScheme C →+ Stacks.Picard.ofScheme C)
    (u : (Stacks.Picard.picardDegree g (Stacks.Zeta.topologicalKrullDim_le_one g)).ker →+
      (Stacks.Picard.picardDegree g (Stacks.Zeta.topologicalKrullDim_le_one g)).ker)
    (hu : ∀ c, (u c : Stacks.Picard.ofScheme C) = f c.1)
    {F : ℤ_[ℓ][X]}
    (hF :
      letI : ∀ n : ℕ, Module (ZMod (ℓ ^ n))
          (Submodule.torsionBy ℤ
            (Stacks.Picard.picardDegree g (Stacks.Zeta.topologicalKrullDim_le_one g)).ker
            ((ℓ : ℤ) ^ n)) := fun n => torsionByZModPowModule ℓ n
      ∀ (n : ℕ) (E : Submodule.torsionBy ℤ
          (Stacks.Picard.picardDegree g (Stacks.Zeta.topologicalKrullDim_le_one g)).ker
          ((ℓ : ℤ) ^ n) ≃+ (Fin (2 * genus g) → ZMod (ℓ ^ n))),
        (Stacks.Picard.levelMatrix u n E).charpoly = F.map (PadicInt.toZModPow n)) :
    (∀ (_ : Module.Free ℚ_[ℓ] (picardTateRat C ℓ)) (_ : Module.Finite ℚ_[ℓ] (picardTateRat C ℓ)),
      (picardTateRatMap (ℓ := ℓ) f).charpoly = F.map PadicInt.Coe.ringHom) ∧
    (∃ t : ℤ_[ℓ], LinearMap.trace ℚ_[ℓ] (picardTateRat C ℓ) (picardTateRatMap (ℓ := ℓ) f) =
        (t : ℚ_[ℓ]) ∧
      ∀ n : ℕ, PadicInt.toZModPow n t = Stacks.EtaleCohomology.picardTorsionTrace C f ℓ n) := by
  classical
  let _ : ∀ n : ℕ, Module (ZMod (ℓ ^ n))
      (Submodule.torsionBy ℤ
        (Stacks.Picard.picardDegree g (Stacks.Zeta.topologicalKrullDim_le_one g)).ker
        ((ℓ : ℤ) ^ n)) := fun n => torsionByZModPowModule ℓ n
  have hdim : topologicalKrullDim C ≤ 1 := Stacks.Zeta.topologicalKrullDim_le_one g
  obtain ⟨Φ, E, hΦE⟩ := exists_picardTateInt_equiv_fin ℓ hℓk g
  let bInt : Module.Basis (Fin (2 * genus g)) ℤ_[ℓ] (picardTateInt C ℓ) :=
    (Pi.basisFun ℤ_[ℓ] (Fin (2 * genus g))).map Φ
  let MInt : Matrix (Fin (2 * genus g)) (Fin (2 * genus g)) ℤ_[ℓ] :=
    LinearMap.toMatrix bInt bInt (picardTateInt.map (ℓ := ℓ) f)
  let hE0 : ∀ n : ℕ,
      Submodule.torsionBy ℤ (Stacks.Picard.picardDegree.{u} g hdim).ker ((ℓ : ℤ) ^ n) ≃+
        (Fin (2 * genus g) → ZMod (ℓ ^ n)) := fun n =>
    (torsionByKerAddEquiv' (Stacks.Picard.picardDegree.{u} g hdim)
      (pow_ne_zero n (Int.natCast_ne_zero.mpr hℓ.out.ne_zero))).trans (E n)
  have hM_mod : ∀ n : ℕ,
      MInt.map (PadicInt.toZModPow n) = Stacks.Picard.levelMatrix u n (hE0 n) := by
    intro n
    ext i j
    simp only [Matrix.map_apply, MInt, LinearMap.toMatrix_apply]
    have hbj : bInt j = Φ (Pi.single j 1) := by
      rw [Module.Basis.map_apply, Pi.basisFun_apply]
    have hrepr : ∀ y : picardTateInt C ℓ, bInt.repr y i = Φ.symm y i := fun y => by
      change (Pi.basisFun ℤ_[ℓ] (Fin (2 * genus g))).repr (Φ.symm y) i = Φ.symm y i
      rfl
    rw [hrepr]
    have hE_img := hΦE n (Φ.symm (picardTateInt.map (ℓ := ℓ) f (bInt j)))
    rw [Φ.apply_symm_apply] at hE_img
    have h1 := (congrFun hE_img i).symm
    rw [h1]
    have hE_bj : E n ((bInt j).level n) = Pi.single j 1 := by
      rw [hbj, hΦE n (Pi.single j 1)]
      ext k
      by_cases hkj : k = j
      · subst hkj; rw [Pi.single_eq_same, Pi.single_eq_same, map_one]
      · rw [Pi.single_eq_of_ne hkj, Pi.single_eq_of_ne hkj, map_zero]
    have hsymm_eq : ((hE0 n).symm (Pi.single j 1)).1.1 = ((bInt j).level n).1 := by
      have h := (E n).symm_apply_eq.mpr hE_bj.symm
      exact congrArg Subtype.val h
    have hlev : (Stacks.Picard.levelMatrix u n (hE0 n)) i j =
        hE0 n (Stacks.Picard.torsionByRestrict u ((ℓ : ℤ) ^ n) ((hE0 n).symm (Pi.single j 1))) i := by
      rw [Stacks.Picard.levelMatrix, LinearMap.toMatrix_apply, Stacks.Picard.levelBasis,
        Module.Basis.map_repr, Module.Basis.map_apply, Pi.basisFun_apply]
      rfl
    rw [hlev]
    refine congrFun (congrArg (E n) (Subtype.ext ?_)) i
    change f ((bInt j).level n).1 = (u ((hE0 n).symm (Pi.single j 1)).1).1
    rw [hu, hsymm_eq]
  have hM_char : MInt.charpoly = F := by
    refine Polynomial.ext fun j => PadicInt.ext_of_toZModPow.mp fun n => ?_
    rw [← Polynomial.coeff_map, ← Polynomial.coeff_map, ← Matrix.charpoly_map, hM_mod n, hF n (hE0 n)]
  let bRat : Module.Basis (Fin (2 * genus g)) ℚ_[ℓ] (picardTateRat C ℓ) := bInt.baseChange ℚ_[ℓ]
  have hM_rat : LinearMap.toMatrix bRat bRat (picardTateRatMap (ℓ := ℓ) f) =
      MInt.map PadicInt.Coe.ringHom := by
    ext i j
    rw [Matrix.map_apply, LinearMap.toMatrix_apply]
    have hbase_j : bRat j = (1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] bInt j := bInt.baseChange_apply ℚ_[ℓ] j
    rw [hbase_j]
    change bRat.repr ((picardTateInt.map (ℓ := ℓ) f).baseChange ℚ_[ℓ]
      ((1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] bInt j)) i = _
    rw [LinearMap.baseChange_tmul]
    have hsum := bInt.sum_repr (picardTateInt.map (ℓ := ℓ) f (bInt j))
    conv_lhs => rw [← hsum]
    rw [TensorProduct.tmul_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    rw [Finset.sum_eq_single i]
    · rw [TensorProduct.tmul_smul, ← algebraMap_smul ℚ_[ℓ],
        map_smul, Finsupp.coe_smul, Pi.smul_apply, ← bInt.baseChange_apply ℚ_[ℓ] i,
        bRat.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
      change (algebraMap ℤ_[ℓ] ℚ_[ℓ]) ((bInt.repr ((picardTateInt.map f) (bInt j))) i) =
        PadicInt.Coe.ringHom (LinearMap.toMatrix bInt bInt (picardTateInt.map f) i j)
      rw [LinearMap.toMatrix_apply]
      rfl
    · intro k _ hki
      rw [TensorProduct.tmul_smul, ← algebraMap_smul ℚ_[ℓ],
        map_smul, Finsupp.coe_smul, Pi.smul_apply, ← bInt.baseChange_apply ℚ_[ℓ] k,
        bRat.repr_self, Finsupp.single_eq_of_ne hki.symm, smul_zero]
    · intro hnot; exact absurd (Finset.mem_univ i) hnot
  constructor
  · intro _ _
    rw [← LinearMap.charpoly_toMatrix (picardTateRatMap (ℓ := ℓ) f) bRat, hM_rat,
      Matrix.charpoly_map, hM_char]
  · refine ⟨MInt.trace, ?_, fun n => ?_⟩
    · rw [LinearMap.trace_eq_matrix_trace ℚ_[ℓ] bRat, hM_rat, Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.map_apply, ← map_sum]
      rfl
    · have htr_mod : PadicInt.toZModPow n MInt.trace =
          (Stacks.Picard.levelMatrix u n (hE0 n)).trace := by
        rw [← hM_mod n, Matrix.trace, Matrix.trace, map_sum]
        rfl
      rw [htr_mod]
      have : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
      rw [Stacks.EtaleCohomology.picardTorsionTrace]
      let _ : Module (ZMod (ℓ ^ n))
          (Submodule.torsionBy ℤ (Stacks.Picard.ofScheme C) ((ℓ : ℤ) ^ n)) :=
        torsionByZModPowModule ℓ n
      let b_n : Module.Basis (Fin (2 * genus g)) (ZMod (ℓ ^ n))
          (Submodule.torsionBy ℤ (Stacks.Picard.ofScheme C) ((ℓ : ℤ) ^ n)) :=
        (Pi.basisFun (ZMod (ℓ ^ n)) (Fin (2 * genus g))).map
          (Stacks.Picard.zmodLinearEquiv (ℓ ^ n) (E n).symm)
      rw [LinearMap.trace_eq_matrix_trace (ZMod (ℓ ^ n)) b_n]
      congr 1
      ext i j
      rw [LinearMap.toMatrix_apply, Stacks.Picard.levelMatrix, LinearMap.toMatrix_apply,
        Stacks.Picard.levelBasis, Module.Basis.map_repr, Module.Basis.map_apply,
        Module.Basis.map_repr, Module.Basis.map_apply, Pi.basisFun_apply]
      refine congrFun (congrArg (E n) (Subtype.ext ?_)) i
      change (u ((hE0 n).symm (Pi.single j 1)).1).1 = f ((E n).symm (Pi.single j 1)).1
      rw [hu]
      rfl

end TateModule

section CyclotomicTraceInvariance

open scoped TensorProduct

/-- **Cyclotomic Galois Trace Invariance**:
If `V` is a finite-dimensional `ℚ_[ℓ]`-vector space, `T : V →ₗ[ℚ_[ℓ]] V` has finite order
dividing `m ≥ 1` (`T ^ m = 1`), and `T.charpoly = χ.map (algebraMap ℚ ℚ_[ℓ])` for a monic
polynomial `χ ∈ ℚ[X]`, then for every `k' : ℕ` coprime to `m`,
`Tr(T ^ k') = Tr(T)`. -/
theorem trace_pow_eq_of_coprime_of_rat_charpoly
    {ℓ : ℕ} [Fact ℓ.Prime] {V : Type*} [AddCommGroup V] [Module ℚ_[ℓ] V] [Module.Finite ℚ_[ℓ] V]
    (T : Module.End ℚ_[ℓ] V) {m : ℕ} (hm : 0 < m) (hTm : T ^ m = 1)
    {χ : ℚ[X]} (hχ : T.charpoly = χ.map (algebraMap ℚ ℚ_[ℓ]))
    {k' : ℕ} (hcop : Nat.Coprime k' m) :
    LinearMap.trace ℚ_[ℓ] V (T ^ k') = LinearMap.trace ℚ_[ℓ] V T := by
  classical
  let Ω := AlgebraicClosure ℚ_[ℓ]
  let VΩ := Ω ⊗[ℚ_[ℓ]] V
  let TΩ : Module.End Ω VΩ := T.baseChange Ω
  have hTΩm : TΩ ^ m = 1 := by
    have hpow : ∀ r : ℕ, TΩ ^ r = (T ^ r).baseChange Ω := by
      intro r
      induction r with
      | zero => exact (LinearMap.baseChange_one ℚ_[ℓ] V).symm
      | succ r ih =>
        rw [pow_succ, pow_succ, ih]
        exact (LinearMap.baseChange_comp _ _).symm
    rw [hpow m, hTm]
    exact LinearMap.baseChange_one ℚ_[ℓ] V
  have htr_base : ∀ r : ℕ,
      LinearMap.trace Ω VΩ (TΩ ^ r) = algebraMap ℚ_[ℓ] Ω (LinearMap.trace ℚ_[ℓ] V (T ^ r)) := by
    intro r
    have hpow : TΩ ^ r = (T ^ r).baseChange Ω := by
      induction r with
      | zero => exact (LinearMap.baseChange_one ℚ_[ℓ] V).symm
      | succ r ih =>
        rw [pow_succ, pow_succ, ih]
        exact (LinearMap.baseChange_comp _ _).symm
    rw [hpow, LinearMap.trace_baseChange]
  -- Pick a primitive `m`-th root of unity `ζ : Ω`
  have : NeZero (m : Ω) := ⟨Nat.cast_ne_zero.mpr hm.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω m
  have hζ_ne : ζ ≠ 0 := hζ.ne_zero hm.ne'
  -- Discrete Fourier projections `P j = m⁻¹ • ∑ a : Fin m, (ζ^a)⁻¹^j • TΩ^a`
  let P : Fin m → Module.End Ω VΩ := fun j =>
    ((m : Ω)⁻¹) • ∑ a : Fin m, (ζ ^ (a : ℕ))⁻¹ ^ (j : ℕ) • TΩ ^ (a : ℕ)
  -- Helper: orthogonality of roots of unity `∑ a : Fin m, (ζ ^ r) ^ a = if m ∣ r then m else 0`
  have hgeom : ∀ z : Ω, z ^ m = 1 →
      ∑ a : Fin m, z ^ (a : ℕ) = if z = 1 then (m : Ω) else 0 := by
    intro z hz
    split_ifs with hz1
    · subst hz1; simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    · have h1 : (z - 1) * ∑ a : Fin m, z ^ (a : ℕ) = 0 := by
        rw [Fin.sum_univ_eq_sum_range (fun a => z ^ a) m, mul_comm, geom_sum_mul, hz, sub_self]
      exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hz1)
  have hTΩ_mod : ∀ n : ℕ, TΩ ^ n = TΩ ^ (n % m) := by
    intro n
    conv_lhs => rw [← Nat.div_add_mod n m]
    rw [pow_add, pow_mul, hTΩm, one_pow, one_mul]
  have hζ_mod : ∀ n : ℕ, ζ ^ n = ζ ^ (n % m) := by
    intro n
    conv_lhs => rw [← Nat.div_add_mod n m]
    rw [pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  -- `TΩ * P j = (ζ ^ j) • P j`
  have : NeZero m := ⟨hm.ne'⟩
  have hTP : ∀ j : Fin m, TΩ * P j = (ζ ^ (j : ℕ)) • P j := by
    intro j
    simp only [P, mul_smul_comm, smul_smul, Finset.mul_sum]
    rw [mul_comm (ζ ^ (j : ℕ)) ((m : Ω)⁻¹), ← smul_smul]
    congr 1
    rw [Finset.smul_sum]
    let eShift : Fin m ≃ Fin m := Equiv.addRight (⟨1 % m, Nat.mod_lt 1 hm⟩ : Fin m)
    refine Fintype.sum_equiv eShift _ _ fun a => ?_
    simp only [smul_smul, ← pow_succ']
    have ha_val : ((eShift a : Fin m) : ℕ) = (a.1 + 1) % m := by
      change (a.1 + 1 % m) % m = (a.1 + 1) % m
      exact Nat.add_mod_mod a.1 1 m
    rw [ha_val, ← hTΩ_mod (a.1 + 1)]
    congr 1
    -- Check `(ζ ^ a)⁻¹ ^ j = ζ ^ j * (ζ ^ ((a + 1) % m))⁻¹ ^ j`
    rw [← hζ_mod (a.1 + 1), pow_succ, mul_inv, mul_pow, mul_comm (ζ ^ (j : ℕ)), mul_assoc,
      ← mul_pow, inv_mul_cancel₀ hζ_ne, one_pow, mul_one]
  -- `TΩ ^ r * P j = (ζ ^ j) ^ r • P j`
  have hTpowP : ∀ (r : ℕ) (j : Fin m), TΩ ^ r * P j = (ζ ^ (j : ℕ)) ^ r • P j := by
    intro r j
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', mul_assoc, ih, mul_smul_comm, hTP j, smul_smul, pow_succ', mul_comm]
  -- `P j` is idempotent: `P j * P j = P j`
  have hP_idem : ∀ j : Fin m, P j * P j = P j := by
    intro j
    calc P j * P j
        = ((m : Ω)⁻¹ • ∑ a : Fin m, (ζ ^ (a : ℕ))⁻¹ ^ (j : ℕ) • TΩ ^ (a : ℕ)) * P j := rfl
      _ = (m : Ω)⁻¹ • ∑ a : Fin m, ((ζ ^ (a : ℕ))⁻¹ ^ (j : ℕ) • TΩ ^ (a : ℕ)) * P j := by
          rw [smul_mul_assoc, Finset.sum_mul]
      _ = (m : Ω)⁻¹ • ∑ a : Fin m, P j := by
          congr 1
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [smul_mul_assoc, hTpowP a j, smul_smul, inv_pow, ← pow_mul, ← pow_mul,
            mul_comm (a : ℕ) (j : ℕ), inv_mul_cancel₀ (pow_ne_zero _ hζ_ne), one_smul]
      _ = P j := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul Ω,
            smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'), one_smul]
  -- `∑ j : Fin m, P j = 1`
  have hP_sum : ∑ j : Fin m, P j = 1 := by
    simp only [P, ← Finset.smul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ a : Fin m,
        ∑ j : Fin m, (ζ ^ (a : ℕ))⁻¹ ^ (j : ℕ) • TΩ ^ (a : ℕ) =
          if a = ⟨0, hm⟩ then (m : Ω) • (1 : Module.End Ω VΩ) else 0 := by
      intro a
      rw [← Finset.sum_smul]
      have hz_pow : ((ζ ^ (a : ℕ))⁻¹) ^ m = 1 := by
        rw [inv_pow, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, inv_one]
      rw [hgeom _ hz_pow]
      split_ifs with h1 h2 h2
      · subst h2; simp
      · exfalso
        have hζa : ζ ^ (a : ℕ) = 1 := inv_eq_one.mp h1
        have hdvd : m ∣ (a : ℕ) := hζ.dvd_of_pow_eq_one a hζa
        have ha0 : (a : ℕ) = 0 := Nat.eq_zero_of_dvd_of_lt hdvd a.2
        exact h2 (Fin.ext ha0)
      · exfalso
        apply h1
        rw [h2]; simp
      · simp
    simp_rw [hinner]
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'), one_smul]
  -- Trace formula: `Tr(TΩ ^ r) = ∑ j : Fin m, (d j : Ω) * (ζ ^ j) ^ r`
  let d : Fin m → ℕ := fun j => Module.finrank Ω (LinearMap.range (P j))
  have htr_dft : ∀ r : ℕ,
      LinearMap.trace Ω VΩ (TΩ ^ r) = ∑ j : Fin m, (d j : Ω) * (ζ ^ (j : ℕ)) ^ r := by
    intro r
    have hdecomp : TΩ ^ r = ∑ j : Fin m, (ζ ^ (j : ℕ)) ^ r • P j := by
      calc TΩ ^ r = TΩ ^ r * 1 := (mul_one _).symm
        _ = TΩ ^ r * ∑ j : Fin m, P j := by rw [hP_sum]
        _ = ∑ j : Fin m, TΩ ^ r * P j := Finset.mul_sum _ _ _
        _ = ∑ j : Fin m, (ζ ^ (j : ℕ)) ^ r • P j :=
            Finset.sum_congr rfl fun j _ => hTpowP r j
    rw [hdecomp, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, Swan.trace_idempotent (P j) (hP_idem j), mul_comm]
  -- Now work in the cyclotomic intermediate field `L = ℚ(ζ) ⊆ Ω`
  let L := IntermediateField.adjoin ℚ ({ζ} : Set Ω)
  let ζL : L := ⟨ζ, IntermediateField.subset_adjoin ℚ {ζ} (Set.mem_singleton ζ)⟩
  have hζL_prim : IsPrimitiveRoot ζL m := by
    rw [IsPrimitiveRoot.iff_def]
    constructor
    · exact Subtype.ext hζ.pow_eq_one
    · intro l hl
      exact hζ.dvd_of_pow_eq_one l (congrArg Subtype.val hl)
  have hζLk_prim : IsPrimitiveRoot (ζL ^ k') m := hζL_prim.pow_of_coprime k' hcop
  have hirr : Irreducible (Polynomial.cyclotomic m ℚ) := Polynomial.cyclotomic.irreducible_rat hm
  have : NeZero (m : L) := ⟨Nat.cast_ne_zero.mpr hm.ne'⟩
  have hmin1 : minpoly ℚ ζL = Polynomial.cyclotomic m ℚ :=
    (hζL_prim.minpoly_eq_cyclotomic_of_irreducible hirr).symm
  have hmin2 : minpoly ℚ (ζL ^ k') = Polynomial.cyclotomic m ℚ :=
    (hζLk_prim.minpoly_eq_cyclotomic_of_irreducible hirr).symm
  -- Build a `ℚ`-algebra homomorphism `σ : L →ₐ[ℚ] L` sending `ζL ↦ ζL ^ k'`
  have hpb_gen : IntermediateField.adjoin ℚ ({ζL} : Set L) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ _
    have hmem : x ∈ (IntermediateField.adjoin ℚ ({ζL} : Set L)).map L.val := by
      have hmap : (IntermediateField.adjoin ℚ ({ζL} : Set L)).map L.val = L := by
        rw [IntermediateField.adjoin_map]
        simp [L, ζL]
      rw [hmap]
      exact hx
    obtain ⟨y, hy, hyx⟩ := hmem
    have hy_eq : y = ⟨x, hx⟩ := Subtype.ext hyx
    exact hy_eq ▸ hy
  have hint_ζL : IsIntegral ℚ ζL :=
    ⟨Polynomial.X ^ m - 1, Polynomial.monic_X_pow_sub_C 1 hm.ne', by
      simp [hζL_prim.pow_eq_one]⟩
  let pb : PowerBasis ℚ L :=
    (IntermediateField.adjoin.powerBasis hint_ζL).map
      (IntermediateField.equivOfEq hpb_gen |>.trans IntermediateField.topEquiv)
  have hpb_gen_eq : pb.gen = ζL := by
    simp [pb]
  have hroot : Polynomial.aeval (ζL ^ k') (minpoly ℚ pb.gen) = 0 := by
    rw [hpb_gen_eq, hmin1, ← hmin2]
    exact minpoly.aeval ℚ (ζL ^ k')
  let σ : L →ₐ[ℚ] L := pb.lift (ζL ^ k') hroot
  have hσ_ζ : σ ζL = ζL ^ k' := by
    rw [← hpb_gen_eq]
    exact pb.lift_gen (ζL ^ k') hroot
  -- Express `Tr(T) = -χ.nextCoeff` in `ℚ`, lift to `L`, and apply `σ`!
  have htr_rat : LinearMap.trace ℚ_[ℓ] V T = algebraMap ℚ ℚ_[ℓ] (-χ.nextCoeff) := by
    let b := Module.finBasis ℚ_[ℓ] V
    rw [LinearMap.trace_eq_matrix_trace ℚ_[ℓ] b, Matrix.trace_eq_neg_charpoly_nextCoeff,
      LinearMap.charpoly_toMatrix T b, hχ, Polynomial.nextCoeff_map (algebraMap ℚ ℚ_[ℓ]).injective,
      map_neg]
  have h_alg_eq : ∀ q : ℚ, L.val (algebraMap ℚ L q) = algebraMap ℚ_[ℓ] Ω (algebraMap ℚ ℚ_[ℓ] q) := by
    intro q
    exact congrFun (congrArg DFunLike.coe
      (Subsingleton.elim (L.val.toRingHom.comp (algebraMap ℚ L))
        ((algebraMap ℚ_[ℓ] Ω).comp (algebraMap ℚ ℚ_[ℓ])))) q
  have hEq_L : algebraMap ℚ L (-χ.nextCoeff) = ∑ j : Fin m, (d j : L) * ζL ^ (j : ℕ) := by
    apply L.val.injective
    rw [map_sum]
    change L.val (algebraMap ℚ L (-χ.nextCoeff)) = _
    rw [h_alg_eq]
    have h1 := htr_dft 1
    rw [htr_base 1, pow_one, htr_rat] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun j _ => by simp [ζL]
  have hσ_eq := congrArg σ hEq_L
  rw [AlgHom.commutes, map_sum] at hσ_eq
  have hTΩ1 : LinearMap.trace Ω VΩ TΩ =
      algebraMap ℚ_[ℓ] Ω (algebraMap ℚ ℚ_[ℓ] (-χ.nextCoeff)) := by
    have h1 := htr_base 1
    rw [pow_one, pow_one, htr_rat] at h1
    exact h1
  have hΩ_eq : LinearMap.trace Ω VΩ (TΩ ^ k') = LinearMap.trace Ω VΩ TΩ := by
    rw [htr_dft k', hTΩ1]
    have hval := congrArg L.val hσ_eq
    rw [h_alg_eq, map_sum] at hval
    rw [hval]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_natCast, map_pow, hσ_ζ, map_mul, map_natCast, map_pow, map_pow,
      ← pow_mul, ← pow_mul, mul_comm (j : ℕ) k']
    rfl
  apply (algebraMap ℚ_[ℓ] Ω).injective
  have h1 := htr_base 1
  rw [pow_one, pow_one] at h1
  rw [← htr_base k', ← h1]
  exact hΩ_eq

end CyclotomicTraceInvariance

/-! ## Section 3: Curve Automorphisms, Quotient Curves `C / H`, Local Fibers, and `dim H¹(C)^H = 2g(C/H)` -/

section CurveAutomorphismsAndQuotient

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace

universe u

/-- For any smooth proper curve `g : C ⟶ Spec (.of k)` over an algebraically closed field `k`,
the global sections ring `Γ(C, ⊤)` is canonically isomorphic to `k`. -/
theorem isIso_globalSections_of_smoothProperCurve
    {k : Type u} [Field k] [IsAlgClosed k] {C : Scheme.{u}} (g : C ⟶ Spec (.of k))
    [IsCurve k g] [Smooth g] [IsProper g] :
    IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop) := by
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian g
  let _ : Nonempty (⊤ : C.Opens) := ⟨⟨genericPoint C, trivial⟩⟩
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · exact RingHom.injective ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop).hom
  · intro s
    let _ := Stacks.Zeta.ffAlg g
    set f : C.functionField := C.germToFunctionField ⊤ s
    by_cases hf0 : f = 0
    · refine ⟨0, ?_⟩
      apply C.germToFunctionField_injective ⊤
      change C.germToFunctionField ⊤ (((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop).hom 0) =
        C.germToFunctionField ⊤ s
      rw [map_zero, map_zero]
      exact hf0.symm
    · have hnonneg : ∀ x : Stacks.Zeta.ClosedPoint C, 0 ≤ C.ord f x.1 := by
        intro x
        have hx1 : Order.coheight x.1 = 1 := Stacks.Zeta.coheight_eq_one_of_isClosed g x.2
        have hf_eq : f = algebraMap (C.presheaf.stalk x.1) C.functionField
            (C.presheaf.germ ⊤ x.1 (Set.mem_univ x.1) s) := by
          change C.germToFunctionField ⊤ s =
            (C.presheaf.stalkSpecializes ((genericPoint_spec C).specializes trivial))
              (C.presheaf.germ ⊤ x.1 (Set.mem_univ x.1) s)
          rw [← CommRingCat.comp_apply]
          exact congrArg (fun m : Γ(C, ⊤) ⟶ C.functionField => m s)
            (TopCat.Presheaf.germ_stalkSpecializes C.presheaf (U := ⊤) (Set.mem_univ x.1)
              ((genericPoint_spec C).specializes trivial)).symm
        have hne : C.presheaf.germ ⊤ x.1 (Set.mem_univ x.1) s ≠ 0 := by
          intro h0
          apply hf0
          rw [hf_eq, h0, map_zero]
        rw [hf_eq]
        exact Stacks.BombieriStepanov.ord_algebraMap_nonneg hx1 hne
      obtain ⟨c, -, hfc⟩ := Stacks.Zeta.exists_eq_algebraMap_of_ord_nonneg g hf0 hnonneg
      refine ⟨c, ?_⟩
      apply C.germToFunctionField_injective ⊤
      change C.germToFunctionField ⊤ (((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop).hom c) = f
      rw [hfc]
      have hff : algebraMap k C.functionField c =
          C.germToFunctionField ⊤ (((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop).hom c) := by
        have h1 := Stacks.BombieriStepanov.algebraMap_functionFieldAlgebra g (genericPoint C) c
        rw [h1]
        change (C.presheaf.stalkSpecializes ((genericPoint_spec C).specializes trivial))
          ((C.presheaf.germ ⊤ (genericPoint C) (Set.mem_univ _))
            (((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop).hom c)) = _
        rw [← CommRingCat.comp_apply]
        exact congrArg (fun m : Γ(C, ⊤) ⟶ C.functionField =>
            m (((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop).hom c))
          (TopCat.Presheaf.germ_stalkSpecializes C.presheaf (U := ⊤) (Set.mem_univ _)
            ((genericPoint_spec C).specializes trivial))
      exact hff.symm

/-- At any closed point `y` of a curve over an algebraically closed field `k`, the structure map
`k → ResidueField (𝒪_{C, y})` is bijective. -/
theorem bijective_algebraMap_residueField_of_isClosed
    {k : Type u} [Field k] [IsAlgClosed k] {C : Scheme.{u}} (g : C ⟶ Spec (.of k))
    [IsCurve k g] [Smooth g]
    (y : Stacks.Zeta.ClosedPoint C) :
    letI : Algebra k (C.presheaf.stalk y.1) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop ≫ C.presheaf.germ ⊤ y.1 trivial).hom.toAlgebra
    Function.Bijective (algebraMap k (IsLocalRing.ResidueField (C.presheaf.stalk y.1))) := by
  let _ : Algebra k (C.presheaf.stalk y.1) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop ≫ C.presheaf.germ ⊤ y.1 trivial).hom.toAlgebra
  have hbij := Stacks.Zeta.bijective_fieldToResidue g y.2
  have heq : (algebraMap k (IsLocalRing.ResidueField (C.presheaf.stalk y.1)) :
      k → IsLocalRing.ResidueField (C.presheaf.stalk y.1)) =
      (fieldToResidue g y.1).hom := by
    ext c
    rfl
  rw [heq]
  exact hbij

/-- At any closed point `y` of a curve over an algebraically closed field `k`,
`Module.finrank k (IsLocalRing.ResidueField (C.presheaf.stalk y.1)) = 1`. -/
theorem finrank_residueField_of_isClosed
    {k : Type u} [Field k] [IsAlgClosed k] {C : Scheme.{u}} (g : C ⟶ Spec (.of k))
    [IsCurve k g] [Smooth g]
    (y : Stacks.Zeta.ClosedPoint C) :
    letI : Algebra k (C.presheaf.stalk y.1) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop ≫ C.presheaf.germ ⊤ y.1 trivial).hom.toAlgebra
    Module.finrank k (IsLocalRing.ResidueField (C.presheaf.stalk y.1)) = 1 := by
  let _ : Algebra k (C.presheaf.stalk y.1) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop ≫ C.presheaf.germ ⊤ y.1 trivial).hom.toAlgebra
  have hbij := bijective_algebraMap_residueField_of_isClosed g y
  rw [← (LinearEquiv.ofBijective
    (Algebra.linearMap k (IsLocalRing.ResidueField (C.presheaf.stalk y.1))) hbij).finrank_eq,
    Module.finrank_self]

/-- On a smooth curve, for a nonzero element `a ∈ 𝒪_{C, y}` at a closed point `y`, its scheme
order `C.ord (algebraMap _ C.functionField a) y` equals `(addVal 𝒪_{C, y} a).toNat`. -/
theorem scheme_ord_algebraMap_eq_addVal
    {k : Type u} [Field k] {C : Scheme.{u}} (g : C ⟶ Spec (.of k))
    [IsCurve k g] [Smooth g]
    (y : Stacks.Zeta.ClosedPoint C)
    {a : C.presheaf.stalk y.1} (ha : a ≠ 0) :
    haveI : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian g
    haveI : IsDiscreteValuationRing (C.presheaf.stalk y.1) :=
      IsCurve.isDiscreteValuationRing_stalk_of_isClosed k g y.2
    C.ord (algebraMap (C.presheaf.stalk y.1) C.functionField a) y.1 =
      ((IsDiscreteValuationRing.addVal (C.presheaf.stalk y.1) a).toNat : ℤ) := by
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian g
  have : IsDiscreteValuationRing (C.presheaf.stalk y.1) :=
    IsCurve.isDiscreteValuationRing_stalk_of_isClosed k g y.2
  have hy1 : Order.coheight y.1 = 1 := Stacks.Zeta.coheight_eq_one_of_isClosed g y.2
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (C.presheaf.stalk y.1)
  obtain ⟨m, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hϖ
  have hu0 : algebraMap (C.presheaf.stalk y.1) C.functionField (u : C.presheaf.stalk y.1) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr u.ne_zero
  have hϖ0 : algebraMap (C.presheaf.stalk y.1) C.functionField ϖ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hϖ.ne_zero
  have hord_pow : ∀ n : ℕ, C.ord (algebraMap (C.presheaf.stalk y.1) C.functionField (ϖ ^ n)) y.1 =
      (n : ℤ) := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, RingHom.map_one, Stacks.BombieriStepanov.scheme_ord_one]
      rfl
    | succ n ih =>
      rw [pow_succ, RingHom.map_mul,
        Scheme.ord_mul (by rw [RingHom.map_pow]; exact pow_ne_zero _ hϖ0) hϖ0,
        ih, Stacks.BombieriStepanov.ord_algebraMap_irreducible hy1 hϖ]
      omega
  rw [RingHom.map_mul, Scheme.ord_mul hu0 (by rw [RingHom.map_pow]; exact pow_ne_zero _ hϖ0),
    Stacks.Zeta.ord_algebraMap_isUnit hy1 u.isUnit, zero_add, hord_pow m]
  have hval : IsDiscreteValuationRing.addVal (C.presheaf.stalk y.1) ((u : C.presheaf.stalk y.1) * ϖ ^ m) =
      (m : ℕ∞) := by
    rw [IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_eq_zero_of_unit u,
      zero_add, hϖ.addVal_pow]
  rw [hval, ENat.toNat_natCast]

/-- Pullback of valuations along a dominant morphism `π : C ⟶ X` of smooth curves:
`C.ord (π^* f) y = e(y / π(y)) * X.ord f (π y)` where `e = v_y(π^♯ ϖ_x)`. -/
theorem ord_functionFieldMap_eq_mul
    {k : Type u} [Field k] {C X : Scheme.{u}}
    (gC : C ⟶ Spec (.of k)) (gX : X ⟶ Spec (.of k))
    [IsCurve k gC] [Smooth gC] [IsCurve k gX] [Smooth gX]
    (π : C ⟶ X) [IsDominant π]
    (y : Stacks.Zeta.ClosedPoint C) (x : Stacks.Zeta.ClosedPoint X) (hxy : π.base y.1 = x.1)
    {ϖ_x : X.presheaf.stalk x.1} (hϖ_x : Irreducible ϖ_x)
    {f : X.functionField} (hf : f ≠ 0) :
    haveI : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian gC
    haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian gX
    haveI : IsDiscreteValuationRing (C.presheaf.stalk y.1) :=
      IsCurve.isDiscreteValuationRing_stalk_of_isClosed k gC y.2
    C.ord ((Scheme.Hom.functionFieldMap π).hom f) y.1 =
      ((IsDiscreteValuationRing.addVal (C.presheaf.stalk y.1)
        (((X.presheaf.stalkCongr (Inseparable.of_eq hxy.symm)).hom ≫ π.stalkMap y.1).hom ϖ_x)).toNat : ℤ) *
        X.ord f x.1 := by
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian gC
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian gX
  have : IsDiscreteValuationRing (C.presheaf.stalk y.1) :=
    IsCurve.isDiscreteValuationRing_stalk_of_isClosed k gC y.2
  have : IsDiscreteValuationRing (X.presheaf.stalk x.1) :=
    IsCurve.isDiscreteValuationRing_stalk_of_isClosed k gX x.2
  set ψ : X.presheaf.stalk x.1 ⟶ C.presheaf.stalk y.1 :=
    (X.presheaf.stalkCongr (Inseparable.of_eq hxy.symm)).hom ≫ π.stalkMap y.1
  have hcomm : ∀ a : X.presheaf.stalk x.1,
      (Scheme.Hom.functionFieldMap π).hom (algebraMap (X.presheaf.stalk x.1) X.functionField a) =
        algebraMap (C.presheaf.stalk y.1) C.functionField (ψ.hom a) := by
    intro a
    change (Scheme.Hom.functionFieldMap π)
      (X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes trivial) a) =
      C.presheaf.stalkSpecializes ((genericPoint_spec C).specializes trivial) (ψ a)
    rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply]
    have h1 : X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes trivial) ≫
          Scheme.Hom.functionFieldMap π =
        ψ ≫ C.presheaf.stalkSpecializes ((genericPoint_spec C).specializes trivial) := by
      simp only [Scheme.Hom.functionFieldMap, ψ, Category.assoc]
      rw [← Scheme.Hom.stalkSpecializes_stalkMap π (genericPoint C) y.1
        ((genericPoint_spec C).specializes trivial)]
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      have hsp1 : (X.presheaf.stalkCongr (Inseparable.of_eq hxy.symm)).hom =
          X.presheaf.stalkSpecializes (Inseparable.of_eq hxy).specializes := rfl
      rw [hsp1, TopCat.Presheaf.stalkSpecializes_comp, TopCat.Presheaf.stalkSpecializes_comp]
    exact congrArg (fun m => m a) h1
  have hψ_inj : Function.Injective ψ.hom := by
    intro a b hab
    apply IsFractionRing.injective (X.presheaf.stalk x.1) X.functionField
    apply RingHom.injective (Scheme.Hom.functionFieldMap π).hom
    rw [hcomm a, hcomm b, hab]
  have hord_stalk : ∀ {a : X.presheaf.stalk x.1}, a ≠ 0 →
      C.ord ((Scheme.Hom.functionFieldMap π).hom
        (algebraMap (X.presheaf.stalk x.1) X.functionField a)) y.1 =
      ((IsDiscreteValuationRing.addVal (C.presheaf.stalk y.1) (ψ.hom ϖ_x)).toNat : ℤ) *
        X.ord (algebraMap (X.presheaf.stalk x.1) X.functionField a) x.1 := by
    intro a ha
    rw [hcomm a, scheme_ord_algebraMap_eq_addVal gC y (by intro h0; exact ha (hψ_inj (by rw [h0, map_zero]))),
      scheme_ord_algebraMap_eq_addVal gX x ha]
    obtain ⟨m, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hϖ_x
    have hvalX : IsDiscreteValuationRing.addVal (X.presheaf.stalk x.1)
        ((u : X.presheaf.stalk x.1) * ϖ_x ^ m) = (m : ℕ∞) := by
      rw [IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_eq_zero_of_unit u,
        zero_add, hϖ_x.addVal_pow]
    have hψϖ_ne : ψ.hom ϖ_x ≠ 0 := fun h0 => hϖ_x.ne_zero (hψ_inj (by rw [h0, map_zero]))
    have hval_u : IsDiscreteValuationRing.addVal (C.presheaf.stalk y.1) (ψ.hom (u : X.presheaf.stalk x.1)) = 0 := by
      have hu' : ψ.hom (u : X.presheaf.stalk x.1) = ((Units.map ψ.hom.toMonoidHom u : (C.presheaf.stalk y.1)ˣ) :
          C.presheaf.stalk y.1) := rfl
      rw [hu', IsDiscreteValuationRing.addVal_eq_zero_of_unit]
    have hvalC : IsDiscreteValuationRing.addVal (C.presheaf.stalk y.1)
        (ψ.hom ((u : X.presheaf.stalk x.1) * ϖ_x ^ m)) =
        (m : ℕ) • IsDiscreteValuationRing.addVal (C.presheaf.stalk y.1) (ψ.hom ϖ_x) := by
      rw [RingHom.map_mul, RingHom.map_pow, IsDiscreteValuationRing.addVal_mul, hval_u, zero_add,
        IsDiscreteValuationRing.addVal_pow]
    rw [hvalX, hvalC, ENat.toNat_natCast, nsmul_eq_mul, ENat.toNat_mul, ENat.toNat_natCast,
      Nat.cast_mul, mul_comm]
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors (X.presheaf.stalk x.1)) f
  dsimp only at hab
  have hb0 : (b : X.presheaf.stalk x.1) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.2
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0, RingHom.map_zero] at hab
    exact (mul_ne_zero hf ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hb0)) hab
  have hbF : algebraMap (X.presheaf.stalk x.1) X.functionField b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hb0
  have h1 := congrArg (fun z => X.ord z x.1) hab
  rw [Scheme.ord_mul hf hbF] at h1
  have h2 := congrArg (fun z => C.ord ((Scheme.Hom.functionFieldMap π).hom z) y.1) hab
  rw [RingHom.map_mul, Scheme.ord_mul ((map_ne_zero_iff _ (RingHom.injective _)).mpr hf)
    ((map_ne_zero_iff _ (RingHom.injective _)).mpr hbF)] at h2
  rw [hord_stalk ha0, hord_stalk hb0] at h2
  set e : ℤ := ((IsDiscreteValuationRing.addVal (C.presheaf.stalk y.1) (ψ.hom ϖ_x)).toNat : ℤ)
  set cf : ℤ := C.ord ((Scheme.Hom.functionFieldMap π).hom f) y.1
  set xf : ℤ := X.ord f x.1
  set xb : ℤ := X.ord (algebraMap (X.presheaf.stalk x.1) X.functionField b) x.1
  set xa : ℤ := X.ord (algebraMap (X.presheaf.stalk x.1) X.functionField a) x.1
  linear_combination h2 - e * h1

/-- For a dominant morphism `m : Over.mk V.structureMap ⟶ Over.mk W.structureMap` of varieties
over `k`, `fieldHomOfRationalMap V W ⟨m.left.toRationalMap⟩` agrees with
`Scheme.Hom.functionFieldMap m.left`. -/
lemma fieldHomOfRationalMap_toRationalMap_eq_functionFieldMap
    {k : Type u} [Field k] (V W : Variety k)
    (m : Over.mk V.structureMap ⟶ Over.mk W.structureMap) [IsDominant m.left] :
    (fieldHomOfRationalMap V W ⟨m.left.toRationalMap⟩).toRingHom =
      (Scheme.Hom.functionFieldMap m.left).hom := by
  suffices h : CommRingCat.ofHom (fieldHomOfRationalMap V W ⟨m.left.toRationalMap⟩).toRingHom =
      Scheme.Hom.functionFieldMap m.left from congrArg CommRingCat.Hom.hom h
  apply Spec.map_injective
  apply (cancel_mono (W.toScheme.fromSpecStalk (genericPoint W.toScheme))).mp
  rw [fieldHomOfRationalMap_specMap]
  have hLHS : (⟨m.left.toRationalMap⟩ : V.Hom W).toRationalMap.fromFunctionField =
      V.toScheme.fromSpecStalk (genericPoint V.toScheme) ≫ m.left := by
    let z0 : (⊤ : V.toScheme.Opens).toScheme := ⟨genericPoint V.toScheme, Set.mem_univ _⟩
    have : IsIso ((⊤ : V.toScheme.Opens).ι.stalkMap z0) :=
      (IsOpenImmersion.iff_isIso_stalkMap.mp inferInstance).2 z0
    change m.left.toPartialMap.toRationalMap.fromFunctionField = _
    rw [Scheme.RationalMap.fromFunctionField_toRationalMap]
    change Spec.map (inv ((⊤ : V.toScheme.Opens).ι.stalkMap z0)) ≫
        (⊤ : V.toScheme.Opens).toScheme.fromSpecStalk z0 ≫
        ((⊤ : V.toScheme.Opens).ι ≫ m.left) = _
    have hι : Spec.map (inv ((⊤ : V.toScheme.Opens).ι.stalkMap z0)) ≫
          ((⊤ : V.toScheme.Opens).toScheme.fromSpecStalk z0 ≫
          (⊤ : V.toScheme.Opens).ι) =
        V.toScheme.fromSpecStalk (genericPoint V.toScheme) := by
      have hst := Scheme.SpecMap_stalkMap_fromSpecStalk (⊤ : V.toScheme.Opens).ι (x := z0)
      rw [← hst, ← Spec.map_comp_assoc, IsIso.hom_inv_id, Spec.map_id, Category.id_comp]
      rfl
    rw [← Category.assoc ((⊤ : V.toScheme.Opens).toScheme.fromSpecStalk z0), ← Category.assoc, hι]
    rfl
  have hRHS : Spec.map (Scheme.Hom.functionFieldMap m.left) ≫
        W.toScheme.fromSpecStalk (genericPoint W.toScheme) =
      V.toScheme.fromSpecStalk (genericPoint V.toScheme) ≫ m.left := by
    have haux : ∀ (f : V.toScheme ⟶ W.toScheme) [IsDominant f],
        Spec.map (Scheme.Hom.functionFieldMap f) ≫
          W.toScheme.fromSpecStalk (genericPoint W.toScheme) =
        V.toScheme.fromSpecStalk (genericPoint V.toScheme) ≫ f := by
      intro f _
      rw [Scheme.Hom.functionFieldMap, Spec.map_comp, Category.assoc,
        Scheme.SpecMap_stalkSpecializes_fromSpecStalk (X := W.toScheme)
          (specializes_genericPoint_of_isDominant f),
        Scheme.SpecMap_stalkMap_fromSpecStalk f]
    exact haux m.left
  exact hLHS.trans hRHS.symm

/-- Functoriality of `Scheme.Hom.functionFieldMap` on dominant morphisms of integral schemes. -/
lemma functionFieldMap_congr {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    {f₁ f₂ : X ⟶ Y} [IsDominant f₁] [IsDominant f₂] (h : f₁ = f₂) :
    Scheme.Hom.functionFieldMap f₁ = Scheme.Hom.functionFieldMap f₂ := by
  subst h; rfl

lemma functionFieldMap_id_apply {C : Scheme.{u}} [IsIntegral C] (z : C.functionField) :
    (Scheme.Hom.functionFieldMap (𝟙 C)).hom z = z := by
  change ((C.presheaf.stalkSpecializes (specializes_genericPoint_of_isDominant (𝟙 C))) ≫
    (𝟙 C : C ⟶ C).stalkMap (genericPoint C)) z = z
  simp

lemma functionFieldMap_comp_eq {X Y Z : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsIntegral Z]
    (f : X ⟶ Y) (h : Y ⟶ Z) [IsDominant f] [IsDominant h] :
    Scheme.Hom.functionFieldMap (f ≫ h) =
      Scheme.Hom.functionFieldMap h ≫ Scheme.Hom.functionFieldMap f := by
  simp only [Scheme.Hom.functionFieldMap, Scheme.Hom.stalkMap_comp, Category.assoc]
  rw [← Category.assoc (h.stalkMap (genericPoint Y)),
    ← Scheme.Hom.stalkSpecializes_stalkMap h (f.base (genericPoint X)) (genericPoint Y)
      (specializes_genericPoint_of_isDominant f),
    ← Category.assoc, ← Category.assoc, TopCat.Presheaf.stalkSpecializes_comp, Category.assoc]
  rfl

/-- For an automorphism `φ : C ≅ C` of an integral scheme, the pullback ring equivalence
`(Stacks.Chow.functionFieldRingEquivOfIso φ).symm` equals `(Scheme.Hom.functionFieldMap φ.hom).hom`. -/
lemma functionFieldRingEquivOfIso_symm_apply
    {C : Scheme.{u}} [IsIntegral C] (φ : C ≅ C) (z : C.functionField) :
    (Stacks.Chow.functionFieldRingEquivOfIso φ).symm z =
      (Scheme.Hom.functionFieldMap φ.hom).hom z := by
  change ((Stacks.Chow.functionFieldIsoOfIso φ).inv : C.functionField ⟶ C.functionField) z =
    (Scheme.Hom.functionFieldMap φ.hom) z
  rw [Stacks.Chow.functionFieldIsoOfIso, Iso.trans_inv, Stacks.Chow.stalkIsoOfIso, Iso.symm_inv,
    asIso_hom, Scheme.Hom.functionFieldMap]
  rfl

/-- For a `k`-automorphism `φ : C ≅ C` over `k` (`φ.hom ≫ g = g`), the pullback `φ^*` is a
`k`-algebra automorphism of `C.functionField` (with the `Stacks.Zeta.ffAlg g` algebra structure). -/
noncomputable def functionFieldAlgEquivOfIso
    {k : Type u} [Field k] {C : Scheme.{u}} (g : C ⟶ Spec (.of k)) [IsCurve k g]
    (φ : C ≅ C) (hφ : φ.hom ≫ g = g) :
    letI := Stacks.Zeta.ffAlg g
    C.functionField ≃ₐ[k] C.functionField :=
  letI := Stacks.Zeta.ffAlg g
  AlgEquiv.ofRingEquiv (R := k) (f := (Stacks.Chow.functionFieldRingEquivOfIso φ).symm)
    fun c => by
      have hφ' : φ.hom ≫ g = g ≫ Spec.map (CommRingCat.ofHom (RingHom.id k)) := by
        rw [hφ, show CommRingCat.ofHom (RingHom.id k) = 𝟙 _ from rfl, Spec.map_id, Category.comp_id]
      exact Stacks.Zeta.functionFieldRingEquivOfIso_symm_algebraMap g φ (RingHom.id k) hφ' c

private lemma stalkCongr_hom_fieldToStalk {k : Type u} [Field k] {C : Scheme.{u}}
    (g : C ⟶ Spec (.of k)) {x y : C} (h : x = y) (c : k) :
    (C.presheaf.stalkCongr (Inseparable.of_eq h)).hom (fieldToStalk g x c) = fieldToStalk g y c := by
  subst h; simp

private lemma functionFieldRingEquivOfIso_symm_algebraMap_stalk
    {C : Scheme.{u}} [IsIntegral C] (φ : C ≅ C) {y z : C} (hy : φ.hom.base y = z)
    (a : C.presheaf.stalk z) :
    (Stacks.Chow.functionFieldRingEquivOfIso φ).symm
        (algebraMap (C.presheaf.stalk z) C.functionField a) =
      algebraMap (C.presheaf.stalk y) C.functionField
        (φ.hom.stalkMap y ((C.presheaf.stalkCongr (Inseparable.of_eq hy.symm)).hom a)) := by
  subst hy
  apply (Stacks.Chow.functionFieldRingEquivOfIso φ).injective
  rw [RingEquiv.apply_symm_apply, Stacks.Chow.functionFieldRingEquivOfIso_algebraMap,
    Stacks.Chow.stalkRingEquivOfIso_apply, Stacks.Chow.stalkIsoOfIso_hom_stalkMap_apply]
  simp

/-- For a `k`-automorphism `φ : C ≅ C` over `k` fixing a closed point `y` (`φ.hom.base y.1 = y.1`),
the pullback on the stalk `𝒪_{C, y}` is a `k`-algebra automorphism. -/
noncomputable def stalkAlgEquivOfIso
    {k : Type u} [Field k] {C : Scheme.{u}} (g : C ⟶ Spec (.of k))
    (φ : C ≅ C) (hφ : φ.hom ≫ g = g)
    (y : Stacks.Zeta.ClosedPoint C) (hy : φ.hom.base y.1 = y.1) :
    letI : Algebra k (C.presheaf.stalk y.1) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop ≫ C.presheaf.germ ⊤ y.1 (Set.mem_univ _)).hom.toAlgebra
    C.presheaf.stalk y.1 ≃ₐ[k] C.presheaf.stalk y.1 :=
  letI : Algebra k (C.presheaf.stalk y.1) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop ≫ C.presheaf.germ ⊤ y.1 (Set.mem_univ _)).hom.toAlgebra
  let isoStalk : C.presheaf.stalk y.1 ≅ C.presheaf.stalk y.1 :=
    C.presheaf.stalkCongr (Inseparable.of_eq hy.symm) ≪≫ (Stacks.Chow.stalkIsoOfIso φ y.1).symm
  AlgEquiv.ofRingEquiv (R := k) (f := isoStalk.commRingCatIsoToRingEquiv) fun c => by
    change φ.hom.stalkMap y.1 ((C.presheaf.stalkCongr (Inseparable.of_eq hy.symm)).hom
        (fieldToStalk g y.1 c)) = fieldToStalk g y.1 c
    rw [stalkCongr_hom_fieldToStalk g hy.symm c, ← CommRingCat.comp_apply,
      Stacks.Zeta.fieldToStalk_comp_stalkMap, hφ]

/-- Compatibility of `stalkAlgEquivOfIso` with the embedding `𝒪_{C, y} ↪ K(C)` and
`functionFieldAlgEquivOfIso`. -/
lemma functionFieldAlgEquivOfIso_algebraMap_stalk
    {k : Type u} [Field k] {C : Scheme.{u}} (g : C ⟶ Spec (.of k)) [IsCurve k g]
    (φ : C ≅ C) (hφ : φ.hom ≫ g = g)
    (y : Stacks.Zeta.ClosedPoint C) (hy : φ.hom.base y.1 = y.1)
    (a : C.presheaf.stalk y.1) :
    functionFieldAlgEquivOfIso g φ hφ (algebraMap (C.presheaf.stalk y.1) C.functionField a) =
      algebraMap (C.presheaf.stalk y.1) C.functionField (stalkAlgEquivOfIso g φ hφ y hy a) :=
  functionFieldRingEquivOfIso_symm_algebraMap_stalk φ hy a

/-- Two dominant morphisms `f₁, f₂ : C ⟶ X` of smooth proper curves over `k` inducing the same map
on function fields are equal. -/
theorem hom_eq_of_functionFieldMap_eq
    {k : Type u} [Field k] {C X : Scheme.{u}}
    (gC : C ⟶ Spec (.of k)) (gX : X ⟶ Spec (.of k))
    [IsCurve k gC] [Smooth gC] [IsProper gC]
    [IsCurve k gX] [Smooth gX] [IsProper gX]
    (f₁ f₂ : C ⟶ X) [IsDominant f₁] [IsDominant f₂]
    (hf₁ : f₁ ≫ gX = gC) (hf₂ : f₂ ≫ gX = gC)
    (heq : Scheme.Hom.functionFieldMap f₁ = Scheme.Hom.functionFieldMap f₂) :
    f₁ = f₂ := by
  have hgen : ∀ (f : C ⟶ X) [IsDominant f],
      C.fromSpecStalk (genericPoint C) ≫ f =
        Spec.map (Scheme.Hom.functionFieldMap f) ≫ X.fromSpecStalk (genericPoint X) := by
    intro f _
    rw [Scheme.Hom.functionFieldMap, Spec.map_comp, Category.assoc,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk (X := X)
        (specializes_genericPoint_of_isDominant f),
      Scheme.SpecMap_stalkMap_fromSpecStalk f]
  have hgeneric : C.fromSpecStalk (genericPoint C) ≫ f₁ =
      C.fromSpecStalk (genericPoint C) ≫ f₂ := by
    rw [hgen f₁, hgen f₂, heq]
  have hrat : f₁.toRationalMap = f₂.toRationalMap := by
    refine Scheme.RationalMap.eq_of_fromFunctionField_eq _ _ ?_
    simpa only [Scheme.RationalMap.fromFunctionField_toRationalMap,
      Scheme.PartialMap.fromSpecStalkOfMem_toPartialMap] using hgeneric
  obtain ⟨U, hU, hUl, hUr, hEq⟩ := Scheme.PartialMap.toRationalMap_eq_iff.mp hrat
  change C.homOfLE hUl ≫ f₁.toPartialMap.hom = C.homOfLE hUr ≫ f₂.toPartialMap.hom at hEq
  have key (h : C ⟶ X) (hU : U ≤ h.toPartialMap.domain) :
      U.ι ≫ h = C.homOfLE hU ≫ h.toPartialMap.hom := by
    simp [Scheme.Hom.toPartialMap, Scheme.topIso_hom, ← Scheme.homOfLE_ι C hU]
  have hfgU : U.ι ≫ f₁ = U.ι ≫ f₂ :=
    (key f₁ hUl).trans (hEq.trans (key f₂ hUr).symm)
  let o₁ : Over.mk gC ⟶ Over.mk gX := Over.homMk f₁ hf₁
  let o₂ : Over.mk gC ⟶ Over.mk gX := Over.homMk f₂ hf₂
  have ho : o₁ = o₂ :=
    eq_of_isSchemeTheoreticallyDense o₁ o₂ U (((dense_open_tfae U).out 1 3).mp hU) hfgU
  exact congrArg Over.Hom.left ho

/-- A non-identity `k`-automorphism of a smooth proper curve acts nontrivially on its function field. -/
lemma functionFieldAlgEquivOfIso_ne_refl
    {k : Type u} [Field k] {C : Scheme.{u}} (g : C ⟶ Spec (.of k))
    [IsCurve k g] [Smooth g] [IsProper g]
    (φ : C ≅ C) (hφ : φ.hom ≫ g = g) (hφ_ne : φ ≠ Iso.refl C) :
    letI := Stacks.Zeta.ffAlg g
    functionFieldAlgEquivOfIso g φ hφ ≠ AlgEquiv.refl := by
  let _ := Stacks.Zeta.ffAlg g
  intro heq
  apply hφ_ne
  apply Iso.ext
  apply hom_eq_of_functionFieldMap_eq g g φ.hom (𝟙 C) hφ (Category.id_comp g)
  apply ConcreteCategory.hom_ext
  intro z
  have h1 : (Scheme.Hom.functionFieldMap φ.hom).hom z = z := by
    rw [← functionFieldRingEquivOfIso_symm_apply]
    exact congrArg (fun (e : C.functionField ≃ₐ[k] C.functionField) => e z) heq
  exact h1.trans (functionFieldMap_id_apply z).symm

/-- A non-identity `k`-automorphism fixing a closed point `y` acts nontrivially on `𝒪_{C, y}`. -/
lemma stalkAlgEquivOfIso_ne_refl
    {k : Type u} [Field k] {C : Scheme.{u}} (g : C ⟶ Spec (.of k))
    [IsCurve k g] [Smooth g] [IsProper g]
    (φ : C ≅ C) (hφ : φ.hom ≫ g = g) (hφ_ne : φ ≠ Iso.refl C)
    (y : Stacks.Zeta.ClosedPoint C) (hy : φ.hom.base y.1 = y.1) :
    letI : Algebra k (C.presheaf.stalk y.1) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop ≫ C.presheaf.germ ⊤ y.1 (Set.mem_univ _)).hom.toAlgebra
    stalkAlgEquivOfIso g φ hφ y hy ≠ AlgEquiv.refl := by
  let _ : Algebra k (C.presheaf.stalk y.1) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop ≫ C.presheaf.germ ⊤ y.1 (Set.mem_univ _)).hom.toAlgebra
  let _ := Stacks.Zeta.ffAlg g
  intro hst
  apply functionFieldAlgEquivOfIso_ne_refl g φ hφ hφ_ne
  ext z
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors (C.presheaf.stalk y.1)) z
  dsimp only at hab
  have hb0 : algebraMap (C.presheaf.stalk y.1) C.functionField b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (mem_nonZeroDivisors_iff_ne_zero.mp b.2)
  have hfix : ∀ c : C.presheaf.stalk y.1,
      functionFieldAlgEquivOfIso g φ hφ (algebraMap (C.presheaf.stalk y.1) C.functionField c) =
        algebraMap (C.presheaf.stalk y.1) C.functionField c := fun c => by
    rw [functionFieldAlgEquivOfIso_algebraMap_stalk g φ hφ y hy c, hst]
    rfl
  have hmul : functionFieldAlgEquivOfIso g φ hφ z *
        algebraMap (C.presheaf.stalk y.1) C.functionField b =
      z * algebraMap (C.presheaf.stalk y.1) C.functionField b := by
    calc functionFieldAlgEquivOfIso g φ hφ z *
            algebraMap (C.presheaf.stalk y.1) C.functionField b
        = functionFieldAlgEquivOfIso g φ hφ z *
            functionFieldAlgEquivOfIso g φ hφ (algebraMap (C.presheaf.stalk y.1) C.functionField b) := by
          rw [hfix b]
      _ = functionFieldAlgEquivOfIso g φ hφ
            (z * algebraMap (C.presheaf.stalk y.1) C.functionField b) :=
          (RingHom.map_mul (functionFieldAlgEquivOfIso g φ hφ).toRingHom _ _).symm
      _ = functionFieldAlgEquivOfIso g φ hφ
            (algebraMap (C.presheaf.stalk y.1) C.functionField a) := by rw [hab]
      _ = algebraMap (C.presheaf.stalk y.1) C.functionField a := hfix a
      _ = z * algebraMap (C.presheaf.stalk y.1) C.functionField b := hab.symm
  exact mul_right_cancel₀ hb0 hmul

/-- **Fixed-point multiplicity `i_y(φ)`** of a non-identity `k`-automorphism `φ : C ≅ C` at a
fixed closed point `y` of a smooth proper curve `C` over an algebraically closed field `k`:
`i_y(φ) = v_y(φ^♯(π_y) - π_y) = length_{𝒪_{C, y}}(𝒪_{C, y} / (φ^♯(π_y) - π_y)) ≥ 1`. -/
noncomputable def curveFixedPointMult
    {k : Type u} [Field k] [IsAlgClosed k] {C : Scheme.{u}} (g : C ⟶ Spec (.of k))
    [IsCurve k g] [Smooth g] [IsProper g]
    (φ : C ≅ C) (hφ : φ.hom ≫ g = g)
    (y : Stacks.Zeta.ClosedPoint C) (hy : φ.hom.base y.1 = y.1) : ℕ :=
  letI : Algebra k (C.presheaf.stalk y.1) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop ≫ C.presheaf.germ ⊤ y.1 (Set.mem_univ _)).hom.toAlgebra
  haveI : IsDiscreteValuationRing (C.presheaf.stalk y.1) :=
    IsCurve.isDiscreteValuationRing_stalk_of_isClosed k g y.2
  dvrFixedPointMult (k := k) (stalkAlgEquivOfIso g φ hφ y hy)

/-- `curveFixedPointMult` equals `(addVal 𝒪_{C,y} (φ^♯(π) - π)).toNat` for ANY uniformizer `π`. -/
theorem curveFixedPointMult_eq_addVal_toNat
    {k : Type u} [Field k] [IsAlgClosed k] {C : Scheme.{u}} (g : C ⟶ Spec (.of k))
    [IsCurve k g] [Smooth g] [IsProper g]
    (φ : C ≅ C) (hφ : φ.hom ≫ g = g)
    (y : Stacks.Zeta.ClosedPoint C) (hy : φ.hom.base y.1 = y.1)
    {π : C.presheaf.stalk y.1} (hπ : Irreducible π) :
    letI : Algebra k (C.presheaf.stalk y.1) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop ≫ C.presheaf.germ ⊤ y.1 (Set.mem_univ _)).hom.toAlgebra
    haveI : IsDiscreteValuationRing (C.presheaf.stalk y.1) :=
      IsCurve.isDiscreteValuationRing_stalk_of_isClosed k g y.2
    curveFixedPointMult g φ hφ y hy =
      (IsDiscreteValuationRing.addVal (C.presheaf.stalk y.1)
        (stalkAlgEquivOfIso g φ hφ y hy π - π)).toNat := by
  let _ : Algebra k (C.presheaf.stalk y.1) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop ≫ C.presheaf.germ ⊤ y.1 (Set.mem_univ _)).hom.toAlgebra
  have : IsDiscreteValuationRing (C.presheaf.stalk y.1) :=
    IsCurve.isDiscreteValuationRing_stalk_of_isClosed k g y.2
  exact dvrFixedPointMult_eq_addVal_toNat (bijective_algebraMap_residueField_of_isClosed g y).2
    (stalkAlgEquivOfIso g φ hφ y hy) hπ

/-- `curveFixedPointMult` is always at least `1` for non-identity `φ`. -/
theorem curveFixedPointMult_pos
    {k : Type u} [Field k] [IsAlgClosed k] {C : Scheme.{u}} (g : C ⟶ Spec (.of k))
    [IsCurve k g] [Smooth g] [IsProper g]
    (φ : C ≅ C) (hφ : φ.hom ≫ g = g) (hφ_ne : φ ≠ Iso.refl C)
    (y : Stacks.Zeta.ClosedPoint C) (hy : φ.hom.base y.1 = y.1) :
    1 ≤ curveFixedPointMult g φ hφ y hy := by
  let _ : Algebra k (C.presheaf.stalk y.1) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop ≫ C.presheaf.germ ⊤ y.1 (Set.mem_univ _)).hom.toAlgebra
  have : IsDiscreteValuationRing (C.presheaf.stalk y.1) :=
    IsCurve.isDiscreteValuationRing_stalk_of_isClosed k g y.2
  exact dvrFixedPointMult_pos (bijective_algebraMap_residueField_of_isClosed g y).2
    (stalkAlgEquivOfIso_ne_refl g φ hφ hφ_ne y hy)

/-- `curveFixedPointMult` equals the stalk length of `𝒪_{C,y} / (φ^♯(π) - π)`. -/
theorem curveFixedPointMult_eq_length_quotient
    {k : Type u} [Field k] [IsAlgClosed k] {C : Scheme.{u}} (g : C ⟶ Spec (.of k))
    [IsCurve k g] [Smooth g] [IsProper g]
    (φ : C ≅ C) (hφ : φ.hom ≫ g = g) (hφ_ne : φ ≠ Iso.refl C)
    (y : Stacks.Zeta.ClosedPoint C) (hy : φ.hom.base y.1 = y.1)
    {π : C.presheaf.stalk y.1} (hπ : Irreducible π) :
    letI : Algebra k (C.presheaf.stalk y.1) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop ≫ C.presheaf.germ ⊤ y.1 (Set.mem_univ _)).hom.toAlgebra
    (Module.length (C.presheaf.stalk y.1)
        (C.presheaf.stalk y.1 ⧸ Ideal.span {stalkAlgEquivOfIso g φ hφ y hy π - π})).toNat =
      curveFixedPointMult g φ hφ y hy := by
  let _ : Algebra k (C.presheaf.stalk y.1) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop ≫ C.presheaf.germ ⊤ y.1 (Set.mem_univ _)).hom.toAlgebra
  have : IsDiscreteValuationRing (C.presheaf.stalk y.1) :=
    IsCurve.isDiscreteValuationRing_stalk_of_isClosed k g y.2
  exact dvr_length_quotient_sub_eq_fixedPointMult (bijective_algebraMap_residueField_of_isClosed g y).2
    (stalkAlgEquivOfIso_ne_refl g φ hφ hφ_ne y hy) hπ

/-- Every non-identity `k`-automorphism of a smooth proper curve over an algebraically closed field
has only finitely many fixed closed points. -/
theorem finite_fixedClosedPoints
    {k : Type u} [Field k] [IsAlgClosed k] {C : Scheme.{u}} (g : C ⟶ Spec (.of k))
    [IsCurve k g] [Smooth g] [IsProper g]
    (φ : C ≅ C) (hφ : φ.hom ≫ g = g) (hφ_ne : φ ≠ Iso.refl C) :
    {y : Stacks.Zeta.ClosedPoint C | φ.hom.base y.1 = y.1}.Finite := by
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian g
  let _ := Stacks.Zeta.ffAlg g
  have hne := functionFieldAlgEquivOfIso_ne_refl g φ hφ hφ_ne
  have hex : ∃ f : C.functionField, functionFieldAlgEquivOfIso g φ hφ f ≠ f := by
    by_contra hall
    push Not at hall
    exact hne (AlgEquiv.ext hall)
  obtain ⟨f, hf⟩ := hex
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact hf (map_zero _)
  set h : C.functionField := functionFieldAlgEquivOfIso g φ hφ f - f
  have hh0 : h ≠ 0 := sub_ne_zero.mpr hf
  refine ((Stacks.Zeta.finite_setOf_ord_ne_zero g hf0).union
    (Stacks.Zeta.finite_setOf_ord_ne_zero g hh0)).subset ?_
  intro y hy
  by_cases hfy : C.ord f y.1 ≠ 0
  · exact Or.inl hfy
  · right
    push Not at hfy
    -- Since `C.ord f y.1 = 0 ≥ 0`, `f` comes from `a ∈ 𝒪_{C, y}`!
    have : IsDiscreteValuationRing (C.presheaf.stalk y.1) :=
      IsCurve.isDiscreteValuationRing_stalk_of_isClosed k g y.2
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors (C.presheaf.stalk y.1)) f
    have hb0 : (b : C.presheaf.stalk y.1) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.2
    have ha0 : a ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hab
      exact (mul_ne_zero hf0 ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hb0)) hab
    have hord_ab := congrArg (fun z => C.ord z y.1) hab
    rw [Scheme.ord_mul hf0 ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hb0),
      hfy, zero_add, scheme_ord_algebraMap_eq_addVal g y hb0,
      scheme_ord_algebraMap_eq_addVal g y ha0] at hord_ab
    have hv_eq : IsDiscreteValuationRing.addVal (C.presheaf.stalk y.1) a =
        IsDiscreteValuationRing.addVal (C.presheaf.stalk y.1) (b : C.presheaf.stalk y.1) := by
      have ha_fin : IsDiscreteValuationRing.addVal (C.presheaf.stalk y.1) a ≠ ⊤ :=
        IsDiscreteValuationRing.addVal_eq_top_iff.not.mpr ha0
      have hb_fin : IsDiscreteValuationRing.addVal (C.presheaf.stalk y.1) (b : C.presheaf.stalk y.1) ≠ ⊤ :=
        IsDiscreteValuationRing.addVal_eq_top_iff.not.mpr hb0
      rw [← ENat.natCast_toNat ha_fin, ← ENat.natCast_toNat hb_fin]
      exact_mod_cast hord_ab.symm
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (C.presheaf.stalk y.1)
    obtain ⟨m, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha0 hϖ
    obtain ⟨n, v, hv⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb0 hϖ
    have hmn : m = n := by
      rw [hu, hv, IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_mul,
        IsDiscreteValuationRing.addVal_eq_zero_of_unit u,
        IsDiscreteValuationRing.addVal_eq_zero_of_unit v, zero_add, zero_add,
        hϖ.addVal_pow, hϖ.addVal_pow] at hv_eq
      exact_mod_cast hv_eq
    subst hmn
    set c : C.presheaf.stalk y.1 := (u : C.presheaf.stalk y.1) * ((v⁻¹ : (C.presheaf.stalk y.1)ˣ) : C.presheaf.stalk y.1)
    have hf_eq : f = algebraMap (C.presheaf.stalk y.1) C.functionField c := by
      apply mul_right_cancel₀ ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hb0)
      rw [hab, ← RingHom.map_mul]
      congr 1
      rw [hu, hv]
      simp only [c]
      calc (u : C.presheaf.stalk y.1) * ϖ ^ m
          = (u : C.presheaf.stalk y.1) * ((v⁻¹ : (C.presheaf.stalk y.1)ˣ) * (v : C.presheaf.stalk y.1)) * ϖ ^ m := by
            rw [Units.inv_mul, mul_one]
        _ = (u : C.presheaf.stalk y.1) * (v⁻¹ : (C.presheaf.stalk y.1)ˣ) * ((v : C.presheaf.stalk y.1) * ϖ ^ m) := by
            ring
    let _ : Algebra k (C.presheaf.stalk y.1) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop ≫ C.presheaf.germ ⊤ y.1 (Set.mem_univ _)).hom.toAlgebra
    have hh_eq : h = algebraMap (C.presheaf.stalk y.1) C.functionField
        (stalkAlgEquivOfIso g φ hφ y hy c - c) := by
      simp only [h, hf_eq]
      rw [RingHom.map_sub, functionFieldAlgEquivOfIso_algebraMap_stalk g φ hφ y hy c]
    have hsub_ne : stalkAlgEquivOfIso g φ hφ y hy c - c ≠ 0 := by
      intro h0
      apply hh0
      rw [hh_eq, h0, map_zero]
    have hmem1 : stalkAlgEquivOfIso g φ hφ y hy c - c ∈
        Ideal.span {stalkAlgEquivOfIso g φ hφ y hy ϖ - ϖ} :=
      dvr_sub_mem_span_uniformizer (bijective_algebraMap_residueField_of_isClosed g y).2
        (stalkAlgEquivOfIso g φ hφ y hy) hϖ c
    have hsub_ϖ : stalkAlgEquivOfIso g φ hφ y hy ϖ - ϖ ∈ Ideal.span {ϖ} := by
      rw [← (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ]
      refine sub_mem ?_ ((IsLocalRing.mem_maximalIdeal _).mpr hϖ.not_isUnit)
      exact (IsLocalRing.mem_maximalIdeal _).mpr
        (dvr_irreducible_map_ringEquiv (stalkAlgEquivOfIso g φ hφ y hy).toRingEquiv hϖ).not_isUnit
    have hmem : stalkAlgEquivOfIso g φ hφ y hy c - c ∈ Ideal.span {ϖ} :=
      (Ideal.span_singleton_le_iff_mem _).mpr hsub_ϖ hmem1
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hmem
    have hr0 : r ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hr
      exact hsub_ne hr
    have hv_pos : 1 ≤ (IsDiscreteValuationRing.addVal (C.presheaf.stalk y.1)
        (stalkAlgEquivOfIso g φ hφ y hy c - c)).toNat := by
      rw [hr, IsDiscreteValuationRing.addVal_mul, dvr_addVal_uniformizer hϖ]
      have hfin : IsDiscreteValuationRing.addVal (C.presheaf.stalk y.1) r ≠ ⊤ :=
        IsDiscreteValuationRing.addVal_eq_top_iff.not.mpr hr0
      rw [← ENat.natCast_toNat hfin, ← Nat.cast_one (R := ℕ∞), ← Nat.cast_add, ENat.toNat_natCast]
      omega
    change C.ord h y.1 ≠ 0
    rw [hh_eq, scheme_ord_algebraMap_eq_addVal g y hsub_ne]
    exact_mod_cast (by omega : (IsDiscreteValuationRing.addVal (C.presheaf.stalk y.1)
      (stalkAlgEquivOfIso g φ hφ y hy c - c)).toNat ≠ 0)

/-- The finite set of closed fixed points of a non-identity `k`-automorphism `φ : C ≅ C`. -/
noncomputable def fixedClosedPoints
    {k : Type u} [Field k] [IsAlgClosed k] {C : Scheme.{u}} (g : C ⟶ Spec (.of k))
    [IsCurve k g] [Smooth g] [IsProper g]
    (φ : C ≅ C) (hφ : φ.hom ≫ g = g) (hφ_ne : φ ≠ Iso.refl C) :
    Finset (Stacks.Zeta.ClosedPoint C) :=
  (finite_fixedClosedPoints g φ hφ hφ_ne).toFinset

@[simp]
lemma mem_fixedClosedPoints
    {k : Type u} [Field k] [IsAlgClosed k] {C : Scheme.{u}} (g : C ⟶ Spec (.of k))
    [IsCurve k g] [Smooth g] [IsProper g]
    (φ : C ≅ C) (hφ : φ.hom ≫ g = g) (hφ_ne : φ ≠ Iso.refl C)
    (y : Stacks.Zeta.ClosedPoint C) :
    y ∈ fixedClosedPoints g φ hφ hφ_ne ↔ φ.hom.base y.1 = y.1 :=
  Set.Finite.mem_toFinset _

/-- A faithful action of a group `G` by `k`-automorphisms on a curve `g : C ⟶ Spec (.of k)`.
Convention: `(iso (γ₁ * γ₂)).hom = (iso γ₂).hom ≫ (iso γ₁).hom`, so `γ ↦ (iso γ).hom.base` is a
LEFT action on points `C`, and `γ ↦ ((iso γ⁻¹).hom)^*` is a LEFT action on `K(C)`, `Pic(C)`,
and `H^*(C, ℚ_[ℓ])`. -/
structure CurveAutAction {k : Type u} [Field k] {C : Scheme.{u}} (g : C ⟶ Spec (.of k))
    (G : Type*) [Group G] where
  iso : G → (C ≅ C)
  comp_struct : ∀ γ : G, (iso γ).hom ≫ g = g
  iso_one : iso 1 = Iso.refl C
  iso_mul : ∀ γ₁ γ₂ : G, (iso (γ₁ * γ₂)).hom = (iso γ₂).hom ≫ (iso γ₁).hom
  faithful : Function.Injective iso

namespace CurveAutAction

variable {k : Type u} [Field k] {C : Scheme.{u}} {g : C ⟶ Spec (.of k)}
  {G : Type*} [Group G] (act : CurveAutAction g G)

lemma iso_inv_hom (γ : G) : (act.iso γ⁻¹).hom = (act.iso γ).inv := by
  have h1 : (act.iso γ).hom ≫ (act.iso γ⁻¹).hom = 𝟙 C := by
    rw [← act.iso_mul, inv_mul_cancel, act.iso_one]; rfl
  rw [← Category.id_comp (act.iso γ⁻¹).hom, ← (act.iso γ).inv_hom_id, Category.assoc, h1,
    Category.comp_id]

lemma iso_inv_eq_symm (γ : G) : act.iso γ⁻¹ = (act.iso γ).symm :=
  Iso.ext (act.iso_inv_hom γ)

/-- Restrict a `CurveAutAction` to a subgroup `H ≤ G`. -/
def restrict (H : Subgroup G) : CurveAutAction g H where
  iso h := act.iso h.1
  comp_struct h := act.comp_struct h.1
  iso_one := act.iso_one
  iso_mul h₁ h₂ := act.iso_mul h₁.1 h₂.1
  faithful _ _ h := Subtype.ext (act.faithful h)

/-- Left action of `G` on `ClosedPoint C` via `γ • y = (act.iso γ).hom.base y`. -/
noncomputable def actPoint : G →* Equiv.Perm (Stacks.Zeta.ClosedPoint C) where
  toFun γ := Stacks.Zeta.closedPointPerm (act.iso γ)
  map_one' := by
    ext y
    change (act.iso 1).hom.base y.1 = y.1
    rw [act.iso_one]; rfl
  map_mul' γ₁ γ₂ := by
    ext y
    change (act.iso (γ₁ * γ₂)).hom.base y.1 = (act.iso γ₁).hom.base ((act.iso γ₂).hom.base y.1)
    rw [act.iso_mul]; rfl

/-- The stabilizer (decomposition / inertia) subgroup `G_y ≤ G` of a closed point `y`. -/
def stabilizer (y : Stacks.Zeta.ClosedPoint C) : Subgroup G where
  carrier := {γ : G | (act.iso γ).hom.base y.1 = y.1}
  mul_mem' {a b} ha hb := by
    change (act.iso (a * b)).hom.base y.1 = y.1
    rw [act.iso_mul]
    change (act.iso a).hom.base ((act.iso b).hom.base y.1) = y.1
    rw [hb, ha]
  one_mem' := by
    change (act.iso 1).hom.base y.1 = y.1
    rw [act.iso_one]; rfl
  inv_mem' {a} ha := by
    change (act.iso a⁻¹).hom.base y.1 = y.1
    rw [act.iso_inv_hom]
    have h := congrArg (act.iso a).inv.base ha.symm
    change (act.iso a).inv.base y.1 = ((act.iso a).hom ≫ (act.iso a).inv).base y.1 at h
    rw [(act.iso a).hom_inv_id] at h
    exact h

@[simp]
lemma mem_stabilizer (y : Stacks.Zeta.ClosedPoint C) (γ : G) :
    γ ∈ act.stabilizer y ↔ (act.iso γ).hom.base y.1 = y.1 := Iff.rfl

/-- Left action of `G` on `C.functionField` by `k`-algebra automorphisms:
`actField γ = (act.iso γ⁻¹)^*`. -/
noncomputable def actField [IsCurve k g] :
    letI := Stacks.Zeta.ffAlg g
    G →* (C.functionField ≃ₐ[k] C.functionField) :=
  letI := Stacks.Zeta.ffAlg g
  { toFun := fun γ => functionFieldAlgEquivOfIso g (act.iso γ⁻¹) (act.comp_struct γ⁻¹)
    map_one' := by
      ext z
      change (Stacks.Chow.functionFieldRingEquivOfIso (act.iso 1⁻¹)).symm z = z
      rw [functionFieldRingEquivOfIso_symm_apply,
        functionFieldMap_congr (by rw [inv_one, act.iso_one])]
      exact functionFieldMap_id_apply z
    map_mul' := fun γ₁ γ₂ => by
      ext z
      change (Stacks.Chow.functionFieldRingEquivOfIso (act.iso (γ₁ * γ₂)⁻¹)).symm z =
        (Stacks.Chow.functionFieldRingEquivOfIso (act.iso γ₁⁻¹)).symm
          ((Stacks.Chow.functionFieldRingEquivOfIso (act.iso γ₂⁻¹)).symm z)
      rw [functionFieldRingEquivOfIso_symm_apply,
        functionFieldRingEquivOfIso_symm_apply,
        functionFieldRingEquivOfIso_symm_apply,
        functionFieldMap_congr (by rw [mul_inv_rev, act.iso_mul]), functionFieldMap_comp_eq]
      rfl }

/-- Left action of `G` on `C.functionField` as a `MulSemiringAction`. -/
@[instance_reducible]
noncomputable def fieldMulSemiringAction [IsCurve k g] :
    MulSemiringAction G C.functionField :=
  letI := Stacks.Zeta.ffAlg g
  MulSemiringAction.compHom C.functionField
    { toFun := fun γ => (act.actField γ).toRingEquiv
      map_one' := by ext z; change act.actField 1 z = z; rw [map_one]; rfl
      map_mul' := fun γ₁ γ₂ => by
        ext z; change act.actField (γ₁ * γ₂) z = act.actField γ₁ (act.actField γ₂ z)
        rw [map_mul]; rfl }

lemma actField_injective [IsCurve k g] [Smooth g] [IsProper g] :
    Function.Injective (act.actField) := by
  let _ := Stacks.Zeta.ffAlg g
  intro γ₁ γ₂ h
  have h1 : act.actField (γ₁ * γ₂⁻¹) = 1 := by
    rw [map_mul, map_inv, h, mul_inv_cancel]
  have hne : γ₁ * γ₂⁻¹ = 1 := by
    by_contra hne
    have hiso : act.iso (γ₁ * γ₂⁻¹)⁻¹ ≠ Iso.refl C := by
      intro heq
      apply hne
      have := act.faithful (heq.trans act.iso_one.symm)
      exact inv_eq_one.mp this
    exact functionFieldAlgEquivOfIso_ne_refl g (act.iso (γ₁ * γ₂⁻¹)⁻¹) (act.comp_struct _) hiso h1
  exact mul_inv_eq_one.mp hne

/-- Left action of the stabilizer `G_y` on the stalk `𝒪_{C, y}` by `k`-algebra automorphisms:
`actStalk y γ = stalkAlgEquivOfIso (act.iso γ⁻¹)`. -/
noncomputable def actStalk [IsCurve k g] (y : Stacks.Zeta.ClosedPoint C) :
    letI : Algebra k (C.presheaf.stalk y.1) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop ≫ C.presheaf.germ ⊤ y.1 (Set.mem_univ _)).hom.toAlgebra
    act.stabilizer y →* (C.presheaf.stalk y.1 ≃ₐ[k] C.presheaf.stalk y.1) :=
  letI : Algebra k (C.presheaf.stalk y.1) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop ≫ C.presheaf.germ ⊤ y.1 (Set.mem_univ _)).hom.toAlgebra
  letI := Stacks.Zeta.ffAlg g
  { toFun := fun γ =>
      stalkAlgEquivOfIso g (act.iso γ.1⁻¹) (act.comp_struct γ.1⁻¹) y ((act.stabilizer y).inv_mem γ.2)
    map_one' := by
      ext a
      apply IsFractionRing.injective (C.presheaf.stalk y.1) C.functionField
      have h1 := functionFieldAlgEquivOfIso_algebraMap_stalk g (act.iso (1 : G)⁻¹)
        (act.comp_struct _) y ((act.stabilizer y).inv_mem (1 : act.stabilizer y).2) a
      refine h1.symm.trans ?_
      change act.actField 1 _ = _
      rw [map_one]; rfl
    map_mul' := fun γ₁ γ₂ => by
      ext a
      apply IsFractionRing.injective (C.presheaf.stalk y.1) C.functionField
      have h0 := functionFieldAlgEquivOfIso_algebraMap_stalk g (act.iso (γ₁.1 * γ₂.1)⁻¹)
        (act.comp_struct _) y ((act.stabilizer y).inv_mem (γ₁ * γ₂).2) a
      have h2 := functionFieldAlgEquivOfIso_algebraMap_stalk g (act.iso γ₂.1⁻¹)
        (act.comp_struct _) y ((act.stabilizer y).inv_mem γ₂.2) a
      have h1 := functionFieldAlgEquivOfIso_algebraMap_stalk g (act.iso γ₁.1⁻¹)
        (act.comp_struct _) y ((act.stabilizer y).inv_mem γ₁.2)
        (stalkAlgEquivOfIso g (act.iso γ₂.1⁻¹) (act.comp_struct _) y ((act.stabilizer y).inv_mem γ₂.2) a)
      change algebraMap (C.presheaf.stalk y.1) C.functionField
          (stalkAlgEquivOfIso g (act.iso (γ₁.1 * γ₂.1)⁻¹) (act.comp_struct _) y
            ((act.stabilizer y).inv_mem (γ₁ * γ₂).2) a) =
        algebraMap (C.presheaf.stalk y.1) C.functionField
          (stalkAlgEquivOfIso g (act.iso γ₁.1⁻¹) (act.comp_struct _) y
            ((act.stabilizer y).inv_mem γ₁.2)
            (stalkAlgEquivOfIso g (act.iso γ₂.1⁻¹) (act.comp_struct _) y
              ((act.stabilizer y).inv_mem γ₂.2) a))
      rw [← h0, ← h1, ← h2]
      change act.actField (γ₁.1 * γ₂.1) _ = act.actField γ₁.1 (act.actField γ₂.1 _)
      rw [map_mul]; rfl }

lemma actStalk_injective [IsCurve k g] [Smooth g] [IsProper g]
    (y : Stacks.Zeta.ClosedPoint C) :
    Function.Injective (act.actStalk y) := by
  let _ : Algebra k (C.presheaf.stalk y.1) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop ≫ C.presheaf.germ ⊤ y.1 (Set.mem_univ _)).hom.toAlgebra
  intro γ₁ γ₂ h
  have h1 : act.actStalk y (γ₁ * γ₂⁻¹) = 1 := by
    rw [map_mul, map_inv, h, mul_inv_cancel]
  have hne : γ₁ * γ₂⁻¹ = 1 := by
    by_contra hne
    have hiso : act.iso (γ₁ * γ₂⁻¹).1⁻¹ ≠ Iso.refl C := by
      intro heq
      apply hne
      apply Subtype.ext
      exact inv_eq_one.mp (act.faithful (heq.trans act.iso_one.symm))
    exact stalkAlgEquivOfIso_ne_refl g (act.iso (γ₁ * γ₂⁻¹).1⁻¹) (act.comp_struct _) hiso y
      ((act.stabilizer y).inv_mem (γ₁ * γ₂⁻¹).2) h1
  exact mul_inv_eq_one.mp hne

/-- The left `G`-representation on `picardTateRat C ℓ`: `γ` acts as `((act.iso γ⁻¹).hom)^*`. -/
noncomputable def picardTateRatRep (ℓ : ℕ) [Fact ℓ.Prime] :
    Representation ℚ_[ℓ] G (picardTateRat C ℓ) where
  toFun γ := picardTateRatMap (ℓ := ℓ) (Stacks.Picard.schemePullbackClassHom (act.iso γ⁻¹).hom)
  map_one' := by
    change picardTateRatMap (ℓ := ℓ) (Stacks.Picard.schemePullbackClassHom (act.iso 1⁻¹).hom) = 1
    rw [inv_one, act.iso_one, Iso.refl_hom]
    have hid : Stacks.Picard.schemePullbackClassHom (𝟙 C) = AddMonoidHom.id _ := by
      ext c
      exact Stacks.Picard.schemePullbackClass_id C c
    rw [hid, picardTateRatMap, picardTateInt.map_id]
    apply LinearMap.ext
    intro x
    refine TensorProduct.inductionOn x (fun r m => by simp) (fun a b ha hb => by
      change (LinearMap.baseChange ℚ_[ℓ] LinearMap.id) (a + b) = a + b
      rw [map_add]
      exact congrArg₂ (· + ·) ha hb)
  map_mul' γ₁ γ₂ := by
    change picardTateRatMap (ℓ := ℓ) (Stacks.Picard.schemePullbackClassHom (act.iso (γ₁ * γ₂)⁻¹).hom) =
      (picardTateRatMap (ℓ := ℓ) (Stacks.Picard.schemePullbackClassHom (act.iso γ₁⁻¹).hom)).comp
        (picardTateRatMap (ℓ := ℓ) (Stacks.Picard.schemePullbackClassHom (act.iso γ₂⁻¹).hom))
    have hcomp : Stacks.Picard.schemePullbackClassHom (act.iso (γ₁ * γ₂)⁻¹).hom =
        (Stacks.Picard.schemePullbackClassHom (act.iso γ₁⁻¹).hom).comp
          (Stacks.Picard.schemePullbackClassHom (act.iso γ₂⁻¹).hom) := by
      ext c
      rw [mul_inv_rev, act.iso_mul]
      exact (Stacks.Picard.schemePullbackClass_comp (act.iso γ₁⁻¹).hom (act.iso γ₂⁻¹).hom c).symm
    rw [hcomp, picardTateRatMap, picardTateInt.map_comp]
    exact LinearMap.baseChange_comp _ _

end CurveAutAction

/-- Pure field-theory helper: if `k ⊆ L ⊆ K` with `K / L` finite, `trdeg_k K = 1`, and `K`
essentially of finite type over `k`, then `trdeg_k L = 1` and `L` is essentially of finite type
over `k`. -/
private lemma trdeg_and_essFiniteType_of_finite_subfield
    {k K : Type u} [Field k] [Field K] [Algebra k K]
    (L : Subfield K) [Algebra k L] [IsScalarTower k L K]
    [Module.Finite L K]
    (htrK : Algebra.trdeg k K = 1) (hEssK : Algebra.EssFiniteType k K) :
    Algebra.trdeg k L = 1 ∧ Algebra.EssFiniteType k L := by
  classical
  have : Algebra.IsAlgebraic L K := Algebra.IsAlgebraic.of_finite L K
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k L
  have hsK := IsTranscendenceBasis.algebraMap_comp (A := K) hs
  have htrL : Algebra.trdeg k L = 1 := by
    have h1 := hs.cardinalMk_eq_trdeg
    have h2 := hsK.cardinalMk_eq_trdeg
    rw [← h1, h2, htrK]
  refine ⟨htrL, ?_⟩
  have hcard : Cardinal.mk s = 1 := by rw [hs.cardinalMk_eq_trdeg, htrL]
  have hne : Nonempty s := by
    rw [← Cardinal.mk_ne_zero_iff, hcard]
    exact one_ne_zero
  obtain ⟨t₀⟩ := hne
  have hsub : Subsingleton s := by
    rw [← Cardinal.le_one_iff_subsingleton, hcard]
  have hrangeK : Set.range (algebraMap L K ∘ ((↑) : s → L)) = {(t₀.1 : K)} := by
    ext z
    simp only [Set.mem_range, Function.comp_apply, Set.mem_singleton_iff]
    exact ⟨fun ⟨x, hx⟩ => by rw [← hx, Subsingleton.elim x t₀]; rfl,
      fun hz => ⟨t₀, hz.symm⟩⟩
  let F₀ : IntermediateField k L := IntermediateField.adjoin k {t₀.1}
  let FK : IntermediateField k K := IntermediateField.adjoin k {(t₀.1 : K)}
  have halg_FKK : Algebra.IsAlgebraic FK K := by
    have h := hsK.isAlgebraic_field
    rwa [hrangeK] at h
  obtain ⟨σ, hσ⟩ := (Algebra.essFiniteType_iff k K).mp hEssK
  have htop_FK : IntermediateField.adjoin FK (σ : Set K) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨w, hw_mem, hw_unit, hzw_mem⟩ := hσ z
    have hsub_adjoin : ∀ y ∈ Algebra.adjoin k (σ : Set K),
        y ∈ IntermediateField.adjoin FK (σ : Set K) := by
      intro y hy
      refine Algebra.adjoin_induction (fun x hx => IntermediateField.subset_adjoin FK _ hx)
        (fun c => by
          have : algebraMap k K c = algebraMap FK K (algebraMap k FK c) := rfl
          rw [this]
          exact IntermediateField.algebraMap_mem _ _)
        (fun _ _ _ _ ha hb => add_mem ha hb)
        (fun _ _ _ _ ha hb => mul_mem ha hb) hy
    have hw_in : w ∈ IntermediateField.adjoin FK (σ : Set K) := hsub_adjoin w hw_mem
    have hzw_in : z * w ∈ IntermediateField.adjoin FK (σ : Set K) :=
      hsub_adjoin (z * w) hzw_mem
    have hw0 : w ≠ 0 := hw_unit.ne_zero
    have hdiv : z = (z * w) * w⁻¹ := by field_simp
    rw [hdiv]
    exact mul_mem hzw_in (inv_mem hw_in)
  have hfin_FKK : Module.Finite FK K := by
    have hfin_adj : FiniteDimensional FK (IntermediateField.adjoin FK (σ : Set K)) :=
      IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
    exact Module.Finite.equiv ((IntermediateField.equivOfEq htop_FK).trans
      IntermediateField.topEquiv).toLinearEquiv
  let ιLK : L →ₐ[k] K := IsScalarTower.toAlgHom k L K
  have hF0_map : F₀.map ιLK = FK := by
    change (IntermediateField.adjoin k {t₀.1}).map ιLK = IntermediateField.adjoin k {(t₀.1 : K)}
    rw [IntermediateField.adjoin_map]
    simp only [Set.image_singleton]
    rfl
  let fF : F₀ →ₐ[k] FK :=
    { toFun := fun x => ⟨ιLK x.1, hF0_map ▸ ⟨x.1, x.2, rfl⟩⟩
      map_one' := Subtype.ext (map_one ιLK)
      map_mul' := fun a b => Subtype.ext (map_mul ιLK a.1 b.1)
      map_zero' := Subtype.ext (map_zero ιLK)
      map_add' := fun a b => Subtype.ext (map_add ιLK a.1 b.1)
      commutes' := fun c => Subtype.ext (AlgHom.commutes ιLK c) }
  let eF : F₀ ≃ₐ[k] FK :=
    AlgEquiv.ofBijective fF
      ⟨fun a b h => Subtype.ext (Subtype.val_injective (by
          have h1 : (fF a).1 = (fF b).1 := congrArg Subtype.val h
          exact h1)),
       fun ⟨y, hy⟩ => by
         rw [← hF0_map] at hy
         rcases hy with ⟨x, hx, rfl⟩
         exact ⟨⟨x, hx⟩, rfl⟩⟩
  have hfin_F0K : Module.Finite F₀ K := by
    let _ : Algebra F₀ FK := eF.toAlgHom.toRingHom.toAlgebra
    have : IsScalarTower F₀ FK K :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    let eF_lin : F₀ ≃ₗ[F₀] FK :=
      { toFun := eF
        invFun := eF.symm
        left_inv := eF.symm_apply_apply
        right_inv := eF.apply_symm_apply
        map_add' := map_add eF
        map_smul' := fun r x => by
          change eF (r * x) = eF r * eF x
          exact map_mul eF r x }
    have : Module.Finite F₀ FK := Module.Finite.equiv eF_lin
    exact Module.Finite.trans FK K
  have hfin_F0L : Module.Finite F₀ L := by
    let subL : Submodule F₀ K :=
      { carrier := Set.range (algebraMap L K)
        add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, map_add _ _ _⟩
        zero_mem' := ⟨0, map_zero _⟩
        smul_mem' := by rintro c _ ⟨a, rfl⟩; exact ⟨c.1 * a, by rfl⟩ }
    have hsub_fin : Module.Finite F₀ subL := inferInstance
    let fSub : L →ₗ[F₀] subL :=
      { toFun := fun x => ⟨x.1, ⟨x, rfl⟩⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let eSub : L ≃ₗ[F₀] subL :=
      LinearEquiv.ofBijective fSub
        ⟨fun a b h => Subtype.ext (by
            have h1 : (fSub a).1 = (fSub b).1 := congrArg Subtype.val h
            exact h1),
         fun ⟨_, a, ha⟩ => ⟨a, Subtype.ext ha⟩⟩
    exact Module.Finite.equiv eSub.symm
  have hF0_ratio : ∀ c : F₀, ∃ p q : L, p ∈ Algebra.adjoin k ({t₀.1} : Set L) ∧
      q ∈ Algebra.adjoin k ({t₀.1} : Set L) ∧ q ≠ 0 ∧ c.1 * q = p := by
    intro c
    let S₀ : IntermediateField k L :=
      { carrier := {x : L | ∃ p q : L, p ∈ Algebra.adjoin k ({t₀.1} : Set L) ∧
          q ∈ Algebra.adjoin k ({t₀.1} : Set L) ∧ q ≠ 0 ∧ x * q = p}
        mul_mem' := by
          rintro x y ⟨p₁, q₁, hp₁, hq₁, hq₁0, h₁⟩ ⟨p₂, q₂, hp₂, hq₂, hq₂0, h₂⟩
          exact ⟨p₁ * p₂, q₁ * q₂, mul_mem hp₁ hp₂, mul_mem hq₁ hq₂, mul_ne_zero hq₁0 hq₂0,
            by linear_combination y * q₂ * h₁ + p₁ * h₂⟩
        one_mem' := ⟨1, 1, one_mem _, one_mem _, one_ne_zero, mul_one 1⟩
        add_mem' := by
          rintro x y ⟨p₁, q₁, hp₁, hq₁, hq₁0, h₁⟩ ⟨p₂, q₂, hp₂, hq₂, hq₂0, h₂⟩
          exact ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂,
            add_mem (mul_mem hp₁ hq₂) (mul_mem hp₂ hq₁), mul_mem hq₁ hq₂, mul_ne_zero hq₁0 hq₂0,
            by linear_combination q₂ * h₁ + q₁ * h₂⟩
        zero_mem' := ⟨0, 1, zero_mem _, one_mem _, one_ne_zero, zero_mul 1⟩
        inv_mem' := by
          rintro x ⟨p, q, hp, hq, hq0, h⟩
          by_cases hx0 : x = 0
          · rw [hx0, inv_zero]
            exact ⟨0, 1, zero_mem _, one_mem _, one_ne_zero, zero_mul 1⟩
          · have hp0 : p ≠ 0 := by rw [← h]; exact mul_ne_zero hx0 hq0
            exact ⟨q, p, hq, hp, hp0, by rw [← h, ← mul_assoc, inv_mul_cancel₀ hx0, one_mul]⟩
        algebraMap_mem' := fun r => ⟨algebraMap k L r, 1, algebraMap_mem _ r, one_mem _,
          one_ne_zero, mul_one _⟩ }
    have hle : F₀ ≤ S₀ := by
      rw [IntermediateField.adjoin_le_iff]
      rintro x rfl
      exact ⟨t₀.1, 1, Algebra.subset_adjoin (Set.mem_singleton _), one_mem _, one_ne_zero, mul_one _⟩
    exact hle c.2
  obtain ⟨τ, hτ⟩ := (Module.finite_def.mp hfin_F0L)
  rw [Algebra.essFiniteType_iff]
  refine ⟨insert t₀.1 τ, fun x => ?_⟩
  have hx_span : x ∈ Submodule.span F₀ (τ : Set L) := by rw [hτ]; trivial
  rw [Finsupp.mem_span_iff_linearCombination] at hx_span
  obtain ⟨c, hc⟩ := hx_span
  have hratios : ∀ u : (τ : Set L), ∃ pq : L × L, pq.1 ∈ Algebra.adjoin k ({t₀.1} : Set L) ∧
      pq.2 ∈ Algebra.adjoin k ({t₀.1} : Set L) ∧ pq.2 ≠ 0 ∧ (c u : F₀).1 * pq.2 = pq.1 :=
    fun u => let ⟨p, q, hp, hq, hq0, heq⟩ := hF0_ratio (c u); ⟨(p, q), hp, hq, hq0, heq⟩
  choose pq hpq using hratios
  let Q : L := ∏ u : (τ : Set L), (pq u).2
  have hsub_ins : Algebra.adjoin k ({t₀.1} : Set L) ≤
      Algebra.adjoin k ((insert t₀.1 τ : Finset L) : Set L) :=
    Algebra.adjoin_mono (by simp)
  have hQ_mem : Q ∈ Algebra.adjoin k ((insert t₀.1 τ : Finset L) : Set L) :=
    prod_mem fun u _ => hsub_ins (hpq u).2.1
  have hQ_ne : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun u _ => (hpq u).2.2.1
  refine ⟨Q, hQ_mem, isUnit_iff_ne_zero.mpr hQ_ne, ?_⟩
  have hx_sum : x = ∑ u : (τ : Set L), (c u : F₀).1 * u.1 := by
    rw [← hc, Finsupp.linearCombination_apply]
    rw [Finsupp.sum_fintype c (fun (i : (τ : Set L)) (a : F₀) => a • i.1) (fun _ => zero_smul F₀ _)]
    rfl
  rw [hx_sum, Finset.sum_mul]
  refine sum_mem fun u hu => ?_
  have hQ_split : Q = (pq u).2 * ∏ v ∈ (Finset.univ : Finset (τ : Set L)).erase u, (pq v).2 :=
    (Finset.mul_prod_erase Finset.univ (fun v => (pq v).2) hu).symm
  rw [hQ_split]
  have hterm : (c u : F₀).1 * u.1 * ((pq u).2 * ∏ v ∈ (Finset.univ : Finset (τ : Set L)).erase u, (pq v).2) =
      (pq u).1 * u.1 * ∏ v ∈ (Finset.univ : Finset (τ : Set L)).erase u, (pq v).2 := by
    rw [← (hpq u).2.2.2]
    ring
  rw [hterm]
  refine mul_mem (mul_mem (hsub_ins (hpq u).1) ?_)
    (prod_mem fun v _ => hsub_ins (hpq v).2.1)
  exact Algebra.subset_adjoin (by simp)

private lemma dominantFunctionFieldMap_eq_functionFieldMap {C X : Scheme.{u}}
    [IsIntegral C] [IsIntegral X] (π : C ⟶ X) [IsDominant π] :
    dominantFunctionFieldMap π = (Scheme.Hom.functionFieldMap π).hom := by
  have hgen : π (genericPoint C) = genericPoint X := map_genericPoint_of_isDominant π
  have haux : ∀ {x₀ : X} (f : X.presheaf.stalk x₀ ⟶ C.functionField) (h : x₀ = genericPoint X)
      (sp : x₀ ⤳ genericPoint X),
      (h ▸ f).hom = (X.presheaf.stalkSpecializes sp ≫ f).hom := by
    rintro x₀ f rfl sp
    rw [TopCat.Presheaf.stalkSpecializes_refl, Category.id_comp]
  exact haux (π.stalkMap (genericPoint C)) hgen (specializes_genericPoint_of_isDominant π)

private lemma finrank_eq_of_ringEquiv {K₁ K₂ L : Type*} [Field K₁] [Field K₂] [Field L]
    [Algebra K₁ L] [Algebra K₂ L] [Module.Finite K₂ L] (e : K₁ ≃+* K₂)
    (he : ∀ x : K₁, algebraMap K₁ L x = algebraMap K₂ L (e x)) :
    Module.finrank K₁ L = Module.finrank K₂ L := by
  classical
  let b := Module.finBasis K₂ L
  have hli : LinearIndependent K₁ b := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg2 : ∑ i, e (g i) • b i = 0 := by
      refine (Finset.sum_congr rfl fun i _ => ?_).symm.trans hg
      rw [Algebra.smul_def, Algebra.smul_def, he]
    have h0 := (Fintype.linearIndependent_iff.mp b.linearIndependent) (fun i => e (g i)) hg2
    intro i
    exact e.injective (by rw [map_zero]; exact h0 i)
  have hsp : ⊤ ≤ Submodule.span K₁ (Set.range b) := by
    intro v _
    rw [← b.sum_repr v]
    refine Submodule.sum_mem _ fun i _ => ?_
    have hsmul : b.repr v i • b i = e.symm (b.repr v i) • b i := by
      rw [Algebra.smul_def, Algebra.smul_def, he, e.apply_symm_apply]
    rw [hsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let b₁ : Module.Basis (Fin (Module.finrank K₂ L)) K₁ L := Module.Basis.mk hli hsp
  rw [Module.finrank_eq_card_basis b₁, Fintype.card_fin]

private lemma finite_and_separableExtension_of_ringEquiv
    {K₁ K₂ L₁ L₂ : Type*} [Field K₁] [Field K₂] [Field L₁] [Field L₂]
    [Algebra K₁ L₁] [Algebra K₂ L₂] [Module.Finite K₁ L₁] [Algebra.IsSeparable K₁ L₁]
    (eK : K₁ ≃+* K₂) (eL : L₁ ≃+* L₂)
    (hcomm : (algebraMap K₂ L₂).comp eK.toRingHom = eL.toRingHom.comp (algebraMap K₁ L₁)) :
    Module.Finite K₂ L₂ ∧ Algebra.IsSeparableExtension K₂ L₂ := by
  classical
  have hfin : Module.Finite K₂ L₂ := by
    obtain ⟨s, hs⟩ := Module.finite_def.mp (inferInstance : Module.Finite K₁ L₁)
    rw [Module.finite_def]
    refine ⟨s.image eL, ?_⟩
    rw [eq_top_iff]
    intro y _
    obtain ⟨x, rfl⟩ := eL.surjective y
    have hx : x ∈ Submodule.span K₁ (s : Set L₁) := by rw [hs]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · intro a ha
      exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem eL ha))
    · rw [map_zero]; exact zero_mem _
    · intro a b _ _ ha hb; rw [map_add]; exact add_mem ha hb
    · intro r a _ ha
      have hsmul : eL (r • a) = eK r • eL a := by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul]
        congr 1
        exact (RingHom.congr_fun hcomm r).symm
      rw [hsmul]
      exact Submodule.smul_mem _ _ ha
  have hsep : Algebra.IsSeparable K₂ L₂ :=
    Algebra.IsSeparable.of_equiv_equiv eK eL hcomm
  have hsepExt : Algebra.IsSeparableExtension K₂ L₂ := by
    constructor
    intro K' _
    have : Algebra.IsSeparable K₂ K' := Algebra.IsSeparable.of_algHom _ _ K'.val
    obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K₂ K'
    exact ⟨s, hs, Algebra.isSeparable_tower_top_of_isSeparable K₂ _ _⟩
  exact ⟨hfin, hsepExt⟩

/-- **Existence of the Galois quotient curve `C / H`**:
For any faithful action of a finite group `H` by `k`-automorphisms on a smooth proper curve
`g : C ⟶ Spec (.of k)` over an algebraically closed field `k`, there exists a smooth proper
curve `gX : X ⟶ Spec (.of k)` and a finite dominant morphism `π : C ⟶ X` over `k` such that:
- `π ≫ gX = g` and `∀ h : H, (act.iso h).hom ≫ π = π`;
- `X.functionField ≃+* FixedPoints.subfield H C.functionField` compatibly with `functionFieldMap π`;
- `degreeOver π = Fintype.card H`;
- `Scheme.Hom.relativeDifferentialsMap π gX g (𝟙 _) _ ≠ 0` (generically étale!). -/
theorem exists_quotient_curve
    {k : Type u} [Field k] [IsAlgClosed k] {C : Scheme.{u}} (g : C ⟶ Spec (.of k))
    [IsCurve k g] [Smooth g] [IsProper g]
    {H : Type*} [Group H] [Fintype H] (act : CurveAutAction g H) :
    letI : MulSemiringAction H C.functionField := act.fieldMulSemiringAction
    ∃ (X : Scheme.{u}) (gX : X ⟶ Spec (.of k)) (_ : IsCurve k gX) (_ : Smooth gX)
      (_ : IsProper gX) (π : C ⟶ X) (_ : IsDominant π) (_ : IsFinite π)
      (hπ : π ≫ gX = g),
      (∀ h : H, (act.iso h).hom ≫ π = π) ∧
      (haveI : LocallyOfFiniteType π := locallyOfFiniteType_of_isCurve_comp k g gX π hπ
       degreeOver π = Fintype.card H) ∧
      (Scheme.Hom.relativeDifferentialsMap π gX g (𝟙 (Spec (.of k)))
        (by simpa using hπ) ≠ 0) ∧
      (∃ eL : X.functionField ≃+* FixedPoints.subfield H C.functionField,
        ∀ z : X.functionField, ((eL z : FixedPoints.subfield H C.functionField) : C.functionField) =
          (Scheme.Hom.functionFieldMap π).hom z) := by
  classical
  -- Step 1: Fixed field `Lsub = K^H` and Artin's theorem
  let VC : Variety k := { toScheme := C, structureMap := g }
  let _ : MulSemiringAction H C.functionField := act.fieldMulSemiringAction
  have : FaithfulSMul H C.functionField := ⟨fun {h₁ h₂} h => by
    let _ := Stacks.Zeta.ffAlg g
    apply act.actField_injective
    apply AlgEquiv.ext
    intro z
    exact h z⟩
  let Lsub : Subfield C.functionField := FixedPoints.subfield H C.functionField
  have hfin_LK : Module.Finite Lsub C.functionField := inferInstance
  -- Step 2: Align `Stacks.Zeta.ffAlg g` with `varietyFunctionFieldAlgebra VC` and equip `Lsub` with `Algebra k`
  let _ : Algebra k C.functionField := varietyFunctionFieldAlgebra VC
  have hAlg_eq : Stacks.Zeta.ffAlg g = varietyFunctionFieldAlgebra VC := by
    rw [varietyFunctionFieldAlgebra_eq_germToFunctionField VC]
    apply Algebra.algebra_ext
    intro c
    have h1 := Stacks.BombieriStepanov.algebraMap_functionFieldAlgebra g (genericPoint C) c
    refine h1.trans ?_
    change (C.presheaf.stalkSpecializes ((genericPoint_spec C).specializes trivial))
      ((C.presheaf.germ ⊤ (genericPoint C) (Set.mem_univ _))
        (((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop).hom c)) = _
    rw [← CommRingCat.comp_apply]
    exact congrArg (fun m : Γ(C, ⊤) ⟶ C.functionField =>
        m (((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop).hom c))
      (TopCat.Presheaf.germ_stalkSpecializes C.presheaf (U := ⊤) (Set.mem_univ _)
        ((genericPoint_spec C).specializes trivial))
  have hact_alg : ∀ (h : H) (c : k),
      h • (algebraMap k VC.toScheme.functionField c) =
        algebraMap k VC.toScheme.functionField c := fun h c => by
    have hc : algebraMap k VC.toScheme.functionField c =
        (@algebraMap k C.functionField _ _ (Stacks.Zeta.ffAlg g)) c := by rw [hAlg_eq]
    rw [hc]
    exact @AlgEquiv.commutes k C.functionField C.functionField _ _ _
      (Stacks.Zeta.ffAlg g) (Stacks.Zeta.ffAlg g) (act.actField h) c
  let _ : Algebra k Lsub :=
    { smul := fun c x => ⟨algebraMap k VC.toScheme.functionField c * x.1, fun h => by
        change h • (algebraMap k VC.toScheme.functionField c * x.1) = _
        rw [smul_mul', hact_alg h c]
        exact congrArg (algebraMap k VC.toScheme.functionField c * ·) (x.2 h)⟩
      algebraMap :=
        { toFun := fun c => ⟨algebraMap k VC.toScheme.functionField c, fun h => hact_alg h c⟩
          map_one' := Subtype.ext (RingHom.map_one _)
          map_mul' := fun a b => Subtype.ext (RingHom.map_mul _ a b)
          map_zero' := Subtype.ext (RingHom.map_zero _)
          map_add' := fun a b => Subtype.ext (RingHom.map_add _ a b) }
      commutes' := fun _ _ => Subtype.ext (mul_comm _ _)
      smul_def' := fun _ _ => rfl }
  have : IsScalarTower k Lsub VC.toScheme.functionField :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  -- Step 3: `trdeg k Lsub = 1` and `EssFiniteType k Lsub`
  obtain ⟨htrL, hEssL⟩ := trdeg_and_essFiniteType_of_finite_subfield (K := VC.toScheme.functionField)
    Lsub ((isCurve_iff_trdeg_functionField_eq_one VC).mp inferInstance)
    (varietyFunctionField_essFiniteType VC)
  -- Step 4: Build the smooth proper model `X` of `Lsub` via `affineModelOfFieldExtension` +
  -- `normalProjectiveCurveToCurve.objPreimage` (avoiding unfolding `Equivalence.inverse`),
  -- and lift `X.functionField ≃ Lsub ↪ C.functionField` via `fieldHomOfRationalMap_surjective`
  -- + `toRationalMap_bijective`!
  let KObj : FinitelyGeneratedFieldExtension k :=
    ⟨CommAlgCat.of k Lsub, ⟨Field.toIsField Lsub, hEssL⟩⟩
  let V₀ : Variety k := affineModelOfFieldExtension KObj
  let e₀ : V₀.toScheme.functionField ≃ₐ[k] Lsub := affineModelFunctionFieldAlgEquivOver KObj
  have hcurve0 : IsCurve k V₀.structureMap := by
    rwa [isCurve_iff_trdeg_functionField_eq_one V₀, e₀.trdeg_eq]
  let P := (normalProjectiveCurveToCurve k).objPreimage ⟨V₀, hcurve0⟩
  let β : ((normalProjectiveCurveToCurve k).obj P).obj ≅ V₀ :=
    (ObjectProperty.ι (Variety.IsCurveProperty k)).mapIso
      ((normalProjectiveCurveToCurve k).objObjPreimageIso ⟨V₀, hcurve0⟩)
  let VX : Variety k := ((normalProjectiveCurveToCurve k).obj P).obj
  let X : Scheme.{u} := VX.toScheme
  let gX : X ⟶ Spec (.of k) := VX.structureMap
  have : IsCurve k gX := P.property.1
  have hprojX : IsProjectiveMorphism gX := P.property.2.1
  have : IsNormal X := P.property.2.2
  have : IsProper gX := isProper_of_isProjectiveMorphism gX hprojX
  have hregX : IsRegular X := (isRegular_iff_isNormal_of_isCurve (k := k) (f := gX)).mpr inferInstance
  have : Smooth gX := smooth_of_isRegular_of_perfectField k gX hregX
  let _ : Algebra k X.functionField := varietyFunctionFieldAlgebra VX
  let eβ : V₀.toScheme.functionField ≃ₐ[k] VX.toScheme.functionField :=
    CommAlgCat.algEquivOfIso ((ObjectProperty.ι _).mapIso ((functionFieldFunctor k).mapIso β).unop)
  let eL_var : X.functionField ≃ₐ[k] Lsub := eβ.symm.trans e₀
  let ιLK_var : Lsub →ₐ[k] C.functionField :=
    { toFun := fun x => x.1
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  obtain ⟨fRat, hfRat⟩ := fieldHomOfRationalMap_surjective VC VX (ιLK_var.comp eL_var.toAlgHom)
  have hnormC : IsNormal C := isNormal_of_isRegular C (isRegular_of_smooth_over_field g)
  have : IsCurve k (Over.mk VC.structureMap).hom := ‹IsCurve k g›
  have : IsNormal (Over.mk VC.structureMap).left := hnormC
  have : IsVariety k (Over.mk VX.structureMap).hom := VX.isVariety
  have : IsProper (Over.mk VX.structureMap).hom := ‹IsProper gX›
  have : IsProperVariety k (Over.mk VX.structureMap).hom := IsProperVariety.mk
  obtain ⟨mπ, hmπ⟩ := (toRationalMap_bijective k (Over.mk VC.structureMap)
    (Over.mk VX.structureMap)).surjective ⟨fRat.toRationalMap, fRat.isOver⟩
  let π : C ⟶ X := mπ.left
  have hπ : π ≫ gX = g := mπ.w
  have hrat : π.toRationalMap = fRat.toRationalMap := congrArg Subtype.val hmπ
  have hdomR : π.toPartialMap.toRationalMap.IsDominant := by
    change π.toRationalMap.IsDominant
    rw [hrat]
    exact fRat.isDominant
  have : IsDominant π := by
    have hdomP : IsDominant π.toPartialMap.hom :=
      (Scheme.PartialMap.isDominant_toRationalMap_iff _).mp hdomR
    change IsDominant (C.topIso.hom ≫ π) at hdomP
    exact IsDominant.of_comp C.topIso.hom π
  have : LocallyOfFiniteType π := locallyOfFiniteType_of_isCurve_comp k g gX π hπ
  have hnc : ¬ ∃ y : X, ∀ x : C, π.base x = y := not_constant_of_isDominant g gX π hπ
  have : IsFinite π := isFinite_of_not_constant k g gX π hπ hnc
  -- Check `functionFieldMap π` agrees with `ιLK_var ∘ eL_var`
  have hff_eq : ∀ z : X.functionField,
      (Scheme.Hom.functionFieldMap π).hom z = (eL_var z : C.functionField) := by
    intro z
    have hring := fieldHomOfRationalMap_toRationalMap_eq_functionFieldMap VC VX mπ
    have hvf : (⟨mπ.left.toRationalMap⟩ : VC.Hom VX) = fRat := Variety.Hom.ext _ _ hrat
    have h2 : (fieldHomOfRationalMap VC VX ⟨mπ.left.toRationalMap⟩).toRingHom =
        (ιLK_var.comp eL_var.toAlgHom).toRingHom := by
      rw [hvf, hfRat]
    exact RingHom.congr_fun (hring.symm.trans h2) z
  -- `H`-invariance of `π`
  have hinv : ∀ h : H, (act.iso h).hom ≫ π = π := by
    intro h
    apply hom_eq_of_functionFieldMap_eq g gX ((act.iso h).hom ≫ π) π
      (by rw [Category.assoc, hπ, act.comp_struct h]) hπ
    apply ConcreteCategory.hom_ext
    intro z
    rw [functionFieldMap_comp_eq]
    change (Scheme.Hom.functionFieldMap (act.iso h).hom).hom
      ((Scheme.Hom.functionFieldMap π).hom z) = (Scheme.Hom.functionFieldMap π).hom z
    rw [hff_eq z, ← functionFieldRingEquivOfIso_symm_apply]
    have hinv_mem := (eL_var z).2 h⁻¹
    change (Stacks.Chow.functionFieldRingEquivOfIso (act.iso (h⁻¹)⁻¹)).symm
        (eL_var z : C.functionField) = (eL_var z : C.functionField) at hinv_mem
    rwa [inv_inv] at hinv_mem
  -- `degreeOver π = Fintype.card H`
  have hdeg : degreeOver π = Fintype.card H := by
    let _ : Algebra X.functionField C.functionField := (Scheme.Hom.functionFieldMap π).hom.toAlgebra
    have hdom_eq : algebraMap X.functionField C.functionField = dominantFunctionFieldMap π :=
      (dominantFunctionFieldMap_eq_functionFieldMap π).symm
    rw [degreeOver_eq_finrank π hdom_eq,
      finrank_eq_of_ringEquiv eL_var.toRingEquiv (fun z => hff_eq z),
      FixedPoints.finrank_eq_card H C.functionField]
  -- Generic étaleness (`relativeDifferentialsMap ≠ 0`) via `genericallyEtale_tfae` (1) ↔ (5)
  have hdf : Scheme.Hom.relativeDifferentialsMap π gX g (𝟙 (Spec (.of k)))
      (by simpa using hπ) ≠ 0 := by
    refine ((genericallyEtale_tfae g gX π hπ).out 1 5).mpr ?_
    let _ : Algebra (X.residueField (π (genericPoint C))) (C.residueField (genericPoint C)) :=
      (π.residueFieldMap (genericPoint C)).hom.toAlgebra
    have hgen : π (genericPoint C) = genericPoint X := map_genericPoint_of_isDominant π
    let eResC : C.functionField ≃+* C.residueField (genericPoint C) :=
      RingEquiv.ofBijective (C.residue (genericPoint C)).hom
        ⟨RingHom.injective (C.residue (genericPoint C)).hom, C.residue_surjective _⟩
    let eStalkX : X.functionField ≃+* X.presheaf.stalk (π (genericPoint C)) :=
      (X.presheaf.stalkCongr (Inseparable.of_eq hgen.symm)).commRingCatIsoToRingEquiv
    have hinj_resX : Function.Injective (X.residue (π (genericPoint C))).hom := by
      have h1 : ∀ {x₀ : X} (h : x₀ = genericPoint X),
          Function.Injective (X.residue x₀).hom := by
        rintro x₀ rfl
        exact RingHom.injective (X.residue (genericPoint X)).hom
      exact h1 hgen
    let eResX : X.presheaf.stalk (π (genericPoint C)) ≃+* X.residueField (π (genericPoint C)) :=
      RingEquiv.ofBijective (X.residue (π (genericPoint C))).hom
        ⟨hinj_resX, X.residue_surjective _⟩
    let e1 : Lsub ≃+* X.residueField (π (genericPoint C)) :=
      eL_var.toRingEquiv.symm.trans (eStalkX.trans eResX)
    have hcomm_res : (algebraMap (X.residueField (π (genericPoint C)))
          (C.residueField (genericPoint C))).comp e1.toRingHom =
        eResC.toRingHom.comp (algebraMap Lsub C.functionField) := by
      ext z
      change (π.residueFieldMap (genericPoint C)).hom
          ((X.residue (π (genericPoint C))).hom
            ((X.presheaf.stalkCongr (Inseparable.of_eq hgen.symm)).hom (eL_var.symm z))) =
        (C.residue (genericPoint C)).hom (z : C.functionField)
      have hres := Scheme.residue_residueFieldMap π (genericPoint C)
      have hres_app := congrArg (fun m => m ((X.presheaf.stalkCongr (Inseparable.of_eq hgen.symm)).hom
        (eL_var.symm z))) hres
      change (π.residueFieldMap (genericPoint C)).hom
          ((X.residue (π (genericPoint C))).hom
            ((X.presheaf.stalkCongr (Inseparable.of_eq hgen.symm)).hom (eL_var.symm z))) =
        (C.residue (genericPoint C)).hom
          ((π.stalkMap (genericPoint C)).hom
            ((X.presheaf.stalkCongr (Inseparable.of_eq hgen.symm)).hom (eL_var.symm z))) at hres_app
      rw [hres_app]
      congr 1
      have hffz := hff_eq (eL_var.symm z)
      rw [AlgEquiv.apply_symm_apply] at hffz
      exact hffz
    have : Algebra.IsSeparable Lsub C.functionField := FixedPoints.isSeparable H C.functionField
    obtain ⟨hfin_res, hsepExt⟩ := finite_and_separableExtension_of_ringEquiv e1 eResC hcomm_res
    exact ⟨inferInstance, hfin_res, hsepExt⟩
  exact ⟨X, gX, inferInstance, inferInstance, inferInstance, π, inferInstance, inferInstance,
    hπ, hinv, hdeg, hdf, ⟨eL_var.toRingEquiv, fun z => (hff_eq z).symm⟩⟩

end CurveAutomorphismsAndQuotient

/-! ## Section 3B: Pure-Algebra Galois Fiber Structure & Local Hilbert Different -/

section GaloisLocalAlgebra

universe u

open Polynomial CategoryTheory AlgebraicGeometry

/-- Helper: `MulSemiringAction` distributes over `Finset.prod`. -/
private lemma mulSemiringAction_smul_prod {H S ι : Type*} [Monoid H] [CommSemiring S]
    [MulSemiringAction H S] (g : H) (s : Finset ι) (f : ι → S) :
    g • (∏ i ∈ s, f i) = ∏ i ∈ s, g • f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [smul_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, smul_mul', ih]

/-- The subring of `I`-fixed elements of a commutative ring `B` with a `MulSemiringAction`. -/
def fixedSubring (I : Type*) (B : Type*) [Monoid I] [CommRing B] [MulSemiringAction I B] :
    Subring B where
  carrier := {b : B | ∀ g : I, g • b = b}
  mul_mem' ha hb g := by rw [smul_mul', ha g, hb g]
  one_mem' g := smul_one g
  add_mem' ha hb g := by rw [smul_add, ha g, hb g]
  zero_mem' g := smul_zero g
  neg_mem' ha g := by rw [smul_neg, ha g]

/-- If `r` is coprime to `orderOf g`, then `g ^ r` has the same DVR fixed-point multiplicity as `g`. -/
theorem dvrFixedPointMult_pow_of_coprime
    {k B : Type*} [Field k] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Algebra k B]
    (hres : Function.Surjective (algebraMap k (IsLocalRing.ResidueField B)))
    {G : Type*} [Group G] [Finite G] (act : G →* (B ≃ₐ[k] B)) (hfaith : Function.Injective act)
    (g : G) (r : ℕ) (hcop : Nat.Coprime r (orderOf g)) :
    dvrFixedPointMult (act (g ^ r)) = dvrFixedPointMult (act g) := by
  by_cases hg1 : g = 1
  · subst hg1; simp
  · have hord_gt1 : 1 < orderOf g := by
      have hpos : 0 < orderOf g := orderOf_pos g
      have hne1 : orderOf g ≠ 1 := fun h => hg1 (orderOf_eq_one_iff.mp h)
      omega
    have : NeZero (orderOf g) := ⟨by omega⟩
    have : Fact (1 < orderOf g) := ⟨hord_gt1⟩
    let u : (ZMod (orderOf g))ˣ := ZMod.unitOfCoprime r hcop
    let s : ℕ := ((u⁻¹ : (ZMod (orderOf g))ˣ) : ZMod (orderOf g)).val
    have hs : (r * s) % orderOf g = 1 := by
      have hmul : ((r * s : ℕ) : ZMod (orderOf g)) = 1 := by
        rw [Nat.cast_mul]
        change (u : ZMod (orderOf g)) * ((u⁻¹ : (ZMod (orderOf g))ˣ) : ZMod (orderOf g)).val = 1
        rw [ZMod.natCast_zmod_val, Units.mul_inv]
      have hval := congrArg ZMod.val hmul
      rw [ZMod.val_natCast, ZMod.val_one] at hval
      exact hval
    have hpow_back : (g ^ r) ^ s = g := by
      rw [← pow_mul, ← pow_mod_orderOf, hs, pow_one]
    have hgr1 : g ^ r ≠ 1 := by
      intro h0
      rw [h0, one_pow] at hpow_back
      exact hg1 hpow_back.symm
    have hmem_iff : ∀ i : ℕ,
        g ^ r ∈ dvrLowerRamificationSubgroup act i ↔ g ∈ dvrLowerRamificationSubgroup act i := by
      intro i
      constructor
      · intro h
        rw [← hpow_back]
        exact Subgroup.pow_mem _ h s
      · intro h
        exact Subgroup.pow_mem _ h r
    have hle_iff : ∀ i : ℕ,
        i + 1 ≤ dvrFixedPointMult (act (g ^ r)) ↔ i + 1 ≤ dvrFixedPointMult (act g) := by
      intro i
      have h1 : g ^ r ∈ dvrLowerRamificationSubgroup act i ↔ i + 1 ≤ dvrFixedPointMult (act (g ^ r)) := by
        rw [mem_dvrLowerRamificationSubgroup_iff hres act hfaith i (g ^ r)]
        simp only [hgr1, false_or]
      have h2 : g ∈ dvrLowerRamificationSubgroup act i ↔ i + 1 ≤ dvrFixedPointMult (act g) := by
        rw [mem_dvrLowerRamificationSubgroup_iff hres act hfaith i g]
        simp only [hg1, false_or]
      exact h1.symm.trans ((hmem_iff i).trans h2)
    have hpos_g : 1 ≤ dvrFixedPointMult (act g) :=
      dvrFixedPointMult_pos hres (fun h => hg1 (hfaith (h.trans (map_one act).symm)))
    have hpos_gr : 1 ≤ dvrFixedPointMult (act (g ^ r)) :=
      dvrFixedPointMult_pos hres (fun h => hgr1 (hfaith (h.trans (map_one act).symm)))
    have h1 : dvrFixedPointMult (act g) ≤ dvrFixedPointMult (act (g ^ r)) := by
      have := (hle_iff (dvrFixedPointMult (act g) - 1)).mpr (by omega)
      omega
    have h2 : dvrFixedPointMult (act (g ^ r)) ≤ dvrFixedPointMult (act g) := by
      have := (hle_iff (dvrFixedPointMult (act (g ^ r)) - 1)).mp (by omega)
      omega
    exact le_antisymm h2 h1

/-- `curveFixedPointMult` is invariant under replacing `φ` by `φ.symm`. -/
theorem curveFixedPointMult_symm
    {k : Type u} [Field k] [IsAlgClosed k] {C : Scheme.{u}} (g : C ⟶ Spec (.of k))
    [IsCurve k g] [Smooth g] [IsProper g]
    (φ : C ≅ C) (hφ : φ.hom ≫ g = g)
    (y : Stacks.Zeta.ClosedPoint C) (hy : φ.hom.base y.1 = y.1)
    (hφ_symm : φ.symm.hom ≫ g = g) (hy_symm : φ.symm.hom.base y.1 = y.1) :
    curveFixedPointMult g φ.symm hφ_symm y hy_symm = curveFixedPointMult g φ hφ y hy := by
  let _ : Algebra k (C.presheaf.stalk y.1) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop ≫ C.presheaf.germ ⊤ y.1 (Set.mem_univ _)).hom.toAlgebra
  have : IsDiscreteValuationRing (C.presheaf.stalk y.1) :=
    IsCurve.isDiscreteValuationRing_stalk_of_isClosed k g y.2
  have hst_eq : stalkAlgEquivOfIso g φ.symm hφ_symm y hy_symm =
      (stalkAlgEquivOfIso g φ hφ y hy).symm := by
    let _ := Stacks.Zeta.ffAlg g
    apply AlgEquiv.ext
    intro a
    apply IsFractionRing.injective (C.presheaf.stalk y.1) C.functionField
    rw [← functionFieldAlgEquivOfIso_algebraMap_stalk g φ.symm hφ_symm y hy_symm a]
    apply (functionFieldAlgEquivOfIso g φ hφ).injective
    rw [functionFieldAlgEquivOfIso_algebraMap_stalk g φ hφ y hy, AlgEquiv.apply_symm_apply]
    change (Stacks.Chow.functionFieldRingEquivOfIso φ).symm
        ((Stacks.Chow.functionFieldRingEquivOfIso φ.symm).symm _) = _
    have hid : φ.hom ≫ φ.symm.hom = 𝟙 C := φ.hom_inv_id
    rw [functionFieldRingEquivOfIso_symm_apply, functionFieldRingEquivOfIso_symm_apply,
      ← RingHom.comp_apply, ← CommRingCat.hom_comp, ← functionFieldMap_comp_eq,
      functionFieldMap_congr hid]
    exact functionFieldMap_id_apply _
  unfold curveFixedPointMult
  rw [hst_eq]
  exact dvrFixedPointMult_symm (bijective_algebraMap_residueField_of_isClosed g y).2 _

/-- **Transitivity of a finite group on maximal ideals lying over a fixed prime**:
if `H` is a finite group acting on an integral extension `R → S` with `S^H ⊆ range (algebraMap R S)`,
then `H` acts transitively on the maximal ideals of `S` lying over a given ideal of `R`. -/
theorem exists_group_smul_eq_of_comap_eq
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {H : Type*} [Group H] [Fintype H] [MulSemiringAction H S] [SMulCommClass H R S]
    (hfix : ∀ s : S, (∀ h : H, h • s = s) → ∃ r : R, algebraMap R S r = s)
    (𝔮₁ 𝔮₂ : Ideal S) [𝔮₁.IsMaximal] [𝔮₂.IsMaximal]
    (hover : 𝔮₁.comap (algebraMap R S) = 𝔮₂.comap (algebraMap R S)) :
    ∃ h : H, 𝔮₂.comap (MulSemiringAction.toRingEquiv H S h).toRingHom = 𝔮₁ := by
  classical
  by_contra hnone
  push Not at hnone
  let f : H → Ideal S := fun h => 𝔮₂.comap (MulSemiringAction.toRingEquiv H S h).toRingHom
  have hprime : ∀ h : H, (f h).IsPrime := fun h => Ideal.comap_isPrime _ 𝔮₂
  have hnot_le : ∀ h : H, ¬ (𝔮₁ ≤ f h) := by
    intro h hle
    have hne_top : f h ≠ ⊤ := (hprime h).ne_top
    exact hnone h (Ideal.IsMaximal.eq_of_le inferInstance hne_top hle).symm
  have hnot_sub : ¬ ((𝔮₁ : Set S) ⊆ ⋃ h ∈ (Finset.univ : Finset H), (f h : Set S)) := by
    intro hsub
    have hprime' : ∀ h ∈ (Finset.univ : Finset H), h ≠ (1 : H) → h ≠ (1 : H) → (f h).IsPrime :=
      fun h _ _ _ => hprime h
    obtain ⟨h, _, hle⟩ := (Ideal.subset_union_prime (1 : H) (1 : H) hprime').mp hsub
    exact hnot_le h hle
  rw [Set.not_subset] at hnot_sub
  obtain ⟨x, hx₁, hx_not⟩ := hnot_sub
  have hx_not' : ∀ h : H, h • x ∉ 𝔮₂ := by
    intro h hmem
    apply hx_not
    exact Set.mem_biUnion (Finset.mem_univ h) hmem
  let n : S := ∏ h : H, h • x
  have hn_inv : ∀ g : H, g • n = n := by
    intro g
    change g • (∏ h : H, h • x) = ∏ h : H, h • x
    rw [mulSemiringAction_smul_prod]
    refine Fintype.prod_equiv (Equiv.mulLeft g) _ _ fun h => ?_
    simp [mul_smul]
  obtain ⟨r, hr⟩ := hfix n hn_inv
  have hn_mem₁ : n ∈ 𝔮₁ := by
    have hsplit : n = (1 : H) • x * ∏ h ∈ (Finset.univ : Finset H).erase 1, h • x :=
      (Finset.mul_prod_erase Finset.univ (fun h : H => h • x) (Finset.mem_univ 1)).symm
    rw [hsplit, one_smul]
    exact Ideal.mul_mem_right _ 𝔮₁ hx₁
  have hr_mem₂ : r ∈ 𝔮₂.comap (algebraMap R S) := by
    rw [← hover, Ideal.mem_comap, hr]
    exact hn_mem₁
  have hn_mem₂ : n ∈ 𝔮₂ := by
    rw [← hr]
    exact hr_mem₂
  have hprod_mem : ∃ h ∈ (Finset.univ : Finset H), h • x ∈ 𝔮₂ := by
    have hP : 𝔮₂.IsPrime := inferInstance
    exact hP.prod_mem_iff.mp hn_mem₂
  obtain ⟨h, _, hh⟩ := hprod_mem
  exact hx_not' h hh

/-- **Fixed subring of a DVR under a finite group of ring automorphisms is a DVR.** -/
theorem isDiscreteValuationRing_fixedSubring_dvr
    {B : Type*} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    {I : Type*} [Group I] [Fintype I] [MulSemiringAction I B] :
    IsDiscreteValuationRing (fixedSubring I B) := by
  classical
  let B₀ := fixedSubring I B
  have hdvd_iff : ∀ a b : B₀, a ∣ b ↔ (a : B) ∣ (b : B) := by
    intro a b
    constructor
    · rintro ⟨c, rfl⟩; exact ⟨c.1, rfl⟩
    · rintro ⟨c, hc⟩
      by_cases ha : a = 0
      · subst ha
        have hb0 : (b : B) = 0 := by simpa using hc
        exact ⟨0, Subtype.ext (by simpa using hb0)⟩
      · have ha' : (a : B) ≠ 0 := fun h => ha (Subtype.ext h)
        have hc_inv : ∀ g : I, g • c = c := fun g => by
          have h1 := congrArg (fun z : B => g • z) hc
          rw [smul_mul', a.2 g, b.2 g] at h1
          exact mul_left_cancel₀ ha' (h1.symm.trans hc)
        exact ⟨⟨c, hc_inv⟩, Subtype.ext hc⟩
  have hisUnit_iff : ∀ a : B₀, IsUnit a ↔ IsUnit (a : B) := fun a => by
    rw [isUnit_iff_dvd_one, isUnit_iff_dvd_one]
    exact hdvd_iff a 1
  -- `B₀` is a PID: every nonzero ideal is generated by an element minimizing `addVal B`.
  have hPID : IsPrincipalIdealRing B₀ := by
    constructor
    intro J
    by_cases hJ : J = ⊥
    · subst hJ; exact ⟨0, by simp⟩
    · have hex : ∃ n : ℕ, ∃ a ∈ J, a ≠ 0 ∧ (IsDiscreteValuationRing.addVal B (a : B)).toNat = n := by
        have hne : ∃ a ∈ J, a ≠ 0 := by
          by_contra h
          push Not at h
          apply hJ
          rw [eq_bot_iff]
          intro a ha
          exact Ideal.mem_bot.mpr (h a ha)
        obtain ⟨a, haJ, ha0⟩ := hne
        exact ⟨_, a, haJ, ha0, rfl⟩
      let n₀ := Nat.find hex
      obtain ⟨a₀, ha₀J, ha₀0, ha₀val⟩ := Nat.find_spec hex
      have ha₀B : (a₀ : B) ≠ 0 := fun h => ha₀0 (Subtype.ext h)
      refine ⟨a₀, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem J).mpr ha₀J)⟩
      intro b hbJ
      rw [Ideal.mem_span_singleton, hdvd_iff]
      by_cases hb0 : b = 0
      · subst hb0; exact dvd_zero _
      · have hbB : (b : B) ≠ 0 := fun h => hb0 (Subtype.ext h)
        have hle_nat : n₀ ≤ (IsDiscreteValuationRing.addVal B (b : B)).toNat :=
          Nat.find_min' hex ⟨b, hbJ, hb0, rfl⟩
        have hle_enat : IsDiscreteValuationRing.addVal B (a₀ : B) ≤
            IsDiscreteValuationRing.addVal B (b : B) := by
          have ha_ntop : IsDiscreteValuationRing.addVal B (a₀ : B) ≠ ⊤ :=
            fun h => ha₀B (IsDiscreteValuationRing.addVal_eq_top_iff.mp h)
          have hb_ntop : IsDiscreteValuationRing.addVal B (b : B) ≠ ⊤ :=
            fun h => hbB (IsDiscreteValuationRing.addVal_eq_top_iff.mp h)
          rw [← ENat.natCast_toNat ha_ntop, ← ENat.natCast_toNat hb_ntop, ha₀val]
          exact Nat.cast_le.mpr hle_nat
        obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible B
        obtain ⟨ma, ua, hua⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha₀B hπ
        obtain ⟨mb, ub, hub⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hbB hπ
        have hva : IsDiscreteValuationRing.addVal B (a₀ : B) = (ma : ℕ∞) := by
          rw [hua, IsDiscreteValuationRing.addVal_mul,
            IsDiscreteValuationRing.addVal_eq_zero_of_unit ua, zero_add, hπ.addVal_pow]
        have hvb : IsDiscreteValuationRing.addVal B (b : B) = (mb : ℕ∞) := by
          rw [hub, IsDiscreteValuationRing.addVal_mul,
            IsDiscreteValuationRing.addVal_eq_zero_of_unit ub, zero_add, hπ.addVal_pow]
        rw [hva, hvb] at hle_enat
        have hle_m : ma ≤ mb := Nat.cast_le.mp hle_enat
        refine ⟨(ub : B) * (ua⁻¹ : Bˣ) * π ^ (mb - ma), ?_⟩
        rw [hua, hub]
        have hpow : π ^ ma * π ^ (mb - ma) = π ^ mb := by rw [← pow_add, Nat.add_sub_of_le hle_m]
        calc (ub : B) * π ^ mb
            = (ub : B) * (π ^ ma * π ^ (mb - ma)) := by rw [hpow]
          _ = ((ua : B) * (ua⁻¹ : Bˣ)) * ((ub : B) * (π ^ ma * π ^ (mb - ma))) := by
              rw [Units.mul_inv, one_mul]
          _ = (ua : B) * π ^ ma * ((ub : B) * (ua⁻¹ : Bˣ) * π ^ (mb - ma)) := by ring
  -- `B₀` is a local ring.
  have hLoc : IsLocalRing B₀ := IsLocalRing.of_nonunits_add fun {a b} ha hb => by
    simp only [mem_nonunits_iff, hisUnit_iff] at ha hb ⊢
    exact IsLocalRing.nonunits_add ha hb
  -- `B₀` is not a field: `N = ∏ h : I, h • π` is a nonzero nonunit.
  have hNotField : ¬ IsField B₀ := by
    intro hF
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible B
    let N : B₀ := ⟨∏ g : I, g • π, fun h => by
      change h • (∏ g : I, g • π) = ∏ g : I, g • π
      rw [mulSemiringAction_smul_prod]
      refine Fintype.prod_equiv (Equiv.mulLeft h) _ _ fun g => ?_
      simp [mul_smul]⟩
    have hN0 : N ≠ 0 := by
      intro h0
      have h1 : (∏ g : I, g • π) = 0 := congrArg Subtype.val h0
      rw [Finset.prod_eq_zero_iff] at h1
      obtain ⟨g, _, hg⟩ := h1
      have hπ0 : π = 0 := by
        have := congrArg (fun z : B => g⁻¹ • z) hg
        simpa [smul_zero] using this
      exact hπ.ne_zero hπ0
    have hNu : IsUnit N := isUnit_iff_exists_inv.mpr (hF.mul_inv_cancel hN0)
    have hNuB : IsUnit (N : B) := (hisUnit_iff N).mp hNu
    have hval0 : IsDiscreteValuationRing.addVal B (N : B) = 0 :=
      IsDiscreteValuationRing.addVal_eq_zero_of_unit hNuB.unit
    have hval_card : IsDiscreteValuationRing.addVal B (N : B) = (Fintype.card I : ℕ∞) := by
      change IsDiscreteValuationRing.addVal B (∏ g : I, g • π) = _
      rw [dvr_addVal_prod]
      have hterm : ∀ g : I, IsDiscreteValuationRing.addVal B (g • π) = 1 := fun g => by
        have hirr : Irreducible (g • π) :=
          dvr_irreducible_map_ringEquiv (MulSemiringAction.toRingEquiv I B g) hπ
        exact dvr_addVal_uniformizer hirr
      simp [hterm]
    rw [hval_card] at hval0
    have hpos : 0 < Fintype.card I := Fintype.card_pos
    exact hpos.ne' (Nat.cast_eq_zero.mp hval0)
  exact ⟨fun hbot => hNotField ((IsLocalRing.isField_iff_maximalIdeal_eq).mpr hbot)⟩

/-- For a DVR `B` over a field `k` with `k ↠ ResidueField B` and `a ≠ 0` in `B`,
`Module.finrank k (B ⧸ Ideal.span {a}) = (addVal B a).toNat`. -/
lemma dvr_finrank_quotient_span_eq_addVal
    {k B : Type u} [Field k] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Algebra k B]
    (hres : Function.Surjective (algebraMap k (IsLocalRing.ResidueField B)))
    {a : B} (ha : a ≠ 0) :
    Module.finrank k (B ⧸ Ideal.span ({a} : Set B)) =
      (IsDiscreteValuationRing.addVal B a).toNat := by
  have h1 := AlgebraicGeometry.finrank_eq_length_mul_finrank_residueField_of_isLocalRing k B
    (B ⧸ Ideal.span ({a} : Set B))
  have hbij : Function.Bijective (algebraMap k (IsLocalRing.ResidueField B)) :=
    ⟨RingHom.injective _, hres⟩
  have hfr_res : Module.finrank k (IsLocalRing.ResidueField B) = 1 := by
    rw [← (LinearEquiv.ofBijective (Algebra.linearMap k (IsLocalRing.ResidueField B)) hbij).finrank_eq,
      Module.finrank_self]
  rw [h1, hfr_res, mul_one, dvr_length_quotient_span ha]

/-- If `S ≃ₗ[A] (Fin n → A)` over a DVR `A` with `k ↠ ResidueField A` and uniformizer `ϖ`,
then `Module.finrank k (S ⧸ Ideal.span {algebraMap A S ϖ}) = n`. -/
lemma finrank_quotient_span_of_free_over_dvr
    {k A S : Type u} [Field k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing S] [Algebra k A] [Algebra k S] [Algebra A S] [IsScalarTower k A S]
    (hres : Function.Surjective (algebraMap k (IsLocalRing.ResidueField A)))
    {ϖ : A} (hϖ : Irreducible ϖ) {n : ℕ} (e : S ≃ₗ[A] (Fin n → A)) :
    Module.finrank k (S ⧸ Ideal.span ({algebraMap A S ϖ} : Set S)) = n := by
  let I : Ideal S := Ideal.span ({algebraMap A S ϖ} : Set S)
  let q : A →+* IsLocalRing.ResidueField A := IsLocalRing.residue A
  have hker_q : RingHom.ker q = Ideal.span ({ϖ} : Set A) := by
    rw [IsLocalRing.ker_residue, (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ]
  let f : S →ₗ[k] (Fin n → IsLocalRing.ResidueField A) :=
    { toFun := fun s i => q (e s i)
      map_add' := fun s₁ s₂ => funext fun i => by simp [map_add]
      map_smul' := fun c s => funext fun i => by
        simp only [RingHom.id_apply, Pi.smul_apply]
        rw [Algebra.smul_def, IsScalarTower.algebraMap_apply k A S, ← Algebra.smul_def,
          LinearEquiv.map_smul, Pi.smul_apply, smul_eq_mul, map_mul, Algebra.smul_def,
          IsScalarTower.algebraMap_apply k A (IsLocalRing.ResidueField A)]
        rfl }
  have hf_surj : Function.Surjective f := by
    intro v
    choose a ha using fun i => IsLocalRing.residue_surjective (v i)
    refine ⟨e.symm a, funext fun i => ?_⟩
    change q (e (e.symm a) i) = v i
    rw [e.apply_symm_apply]
    exact ha i
  have hf_ker : LinearMap.ker f = I.restrictScalars k := by
    ext s
    change f s = 0 ↔ s ∈ I
    rw [Ideal.mem_span_singleton]
    constructor
    · intro hs
      have hdiv : ∀ i : Fin n, ϖ ∣ e s i := fun i => by
        have hi : q (e s i) = 0 := congrFun hs i
        have hmem : e s i ∈ Ideal.span ({ϖ} : Set A) := by
          rw [← hker_q]; exact hi
        exact Ideal.mem_span_singleton.mp hmem
      choose b hb using hdiv
      refine ⟨e.symm b, ?_⟩
      apply e.injective
      rw [← Algebra.smul_def, LinearEquiv.map_smul, e.apply_symm_apply]
      funext i
      exact hb i
    · rintro ⟨t, rfl⟩
      funext i
      change q (e (algebraMap A S ϖ * t) i) = 0
      rw [← Algebra.smul_def, LinearEquiv.map_smul]
      change q (ϖ * e t i) = 0
      rw [map_mul]
      have hq0 : q ϖ = 0 := by
        rw [← RingHom.mem_ker, hker_q]
        exact Ideal.subset_span rfl
      rw [hq0, zero_mul]
  let eQuot : (S ⧸ I) ≃ₗ[k] (Fin n → IsLocalRing.ResidueField A) :=
    (Submodule.quotEquivOfEq (I.restrictScalars k) (LinearMap.ker f) hf_ker.symm).trans
      (LinearMap.quotKerEquivOfSurjective f hf_surj)
  have hbij : Function.Bijective (algebraMap k (IsLocalRing.ResidueField A)) :=
    ⟨RingHom.injective _, hres⟩
  have hfin_res : Module.Finite k (IsLocalRing.ResidueField A) :=
    Module.Finite.equiv (LinearEquiv.ofBijective (Algebra.linearMap k (IsLocalRing.ResidueField A)) hbij)
  have hfr_res : Module.finrank k (IsLocalRing.ResidueField A) = 1 := by
    rw [← (LinearEquiv.ofBijective (Algebra.linearMap k (IsLocalRing.ResidueField A)) hbij).finrank_eq,
      Module.finrank_self]
  rw [eQuot.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, hfr_res, mul_one]

/-- The fiber of primes of `T` lying over a prime `𝔭` of `R`. -/
abbrev GaloisFiber {R T : Type u} [CommRing R] [CommRing T] [Algebra R T]
    (𝔭 : PrimeSpectrum R) : Type u :=
  {𝔮 : PrimeSpectrum T // 𝔮.asIdeal.comap (algebraMap R T) = 𝔭.asIdeal}

/-- Left action of `H` on `GaloisFiber 𝔭`: `h` sends `𝔮` to `h • 𝔮 = comap (h⁻¹ • ·) 𝔮`. -/
def galoisFiberAct {R T : Type u} [CommRing R] [CommRing T] [Algebra R T]
    {H : Type*} [Group H] [MulSemiringAction H T] [SMulCommClass H R T]
    {𝔭 : PrimeSpectrum R} (h : H) (𝔮 : GaloisFiber (T := T) 𝔭) :
    GaloisFiber (T := T) 𝔭 :=
  ⟨⟨𝔮.1.asIdeal.comap (MulSemiringAction.toRingEquiv H T h⁻¹).toRingHom,
    Ideal.comap_isPrime _ _⟩, by
    ext r
    simp only [Ideal.mem_comap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    change h⁻¹ • algebraMap R T r ∈ 𝔮.1.asIdeal ↔ r ∈ 𝔭.asIdeal
    have hsmul : h⁻¹ • algebraMap R T r = algebraMap R T r := by
      rw [Algebra.algebraMap_eq_smul_one, smul_comm, smul_one]
    rw [hsmul]
    exact (congrArg (r ∈ ·) 𝔮.2).to_iff⟩

/-- Stabilizer subgroup `I_𝔮 ≤ H` of a prime `𝔮` in `GaloisFiber 𝔭`. -/
def galoisFiberStab {R T : Type u} [CommRing R] [CommRing T] [Algebra R T]
    {H : Type*} [Group H] [MulSemiringAction H T] [SMulCommClass H R T]
    {𝔭 : PrimeSpectrum R} (𝔮 : GaloisFiber (T := T) 𝔭) : Subgroup H where
  carrier := {h : H | galoisFiberAct h 𝔮 = 𝔮}
  one_mem' := Subtype.ext (PrimeSpectrum.ext (by ext t; simp [galoisFiberAct]))
  mul_mem' {h₁ h₂} hh₁ hh₂ := Subtype.ext (PrimeSpectrum.ext (by
    ext t
    have h1 : h₁⁻¹ • t ∈ 𝔮.1.asIdeal ↔ t ∈ 𝔮.1.asIdeal :=
      (congrArg (fun z : GaloisFiber (T := T) 𝔭 => t ∈ z.1.asIdeal) hh₁).to_iff
    have h2 : h₂⁻¹ • (h₁⁻¹ • t) ∈ 𝔮.1.asIdeal ↔ h₁⁻¹ • t ∈ 𝔮.1.asIdeal :=
      (congrArg (fun z : GaloisFiber (T := T) 𝔭 => h₁⁻¹ • t ∈ z.1.asIdeal) hh₂).to_iff
    change (h₁ * h₂)⁻¹ • t ∈ 𝔮.1.asIdeal ↔ t ∈ 𝔮.1.asIdeal
    rw [mul_inv_rev, mul_smul]
    exact h2.trans h1))
  inv_mem' {h} hh := Subtype.ext (PrimeSpectrum.ext (by
    ext t
    have h1 : h⁻¹ • (h • t) ∈ 𝔮.1.asIdeal ↔ h • t ∈ 𝔮.1.asIdeal :=
      (congrArg (fun z : GaloisFiber (T := T) 𝔭 => h • t ∈ z.1.asIdeal) hh).to_iff
    rw [inv_smul_smul] at h1
    change (h⁻¹)⁻¹ • t ∈ 𝔮.1.asIdeal ↔ t ∈ 𝔮.1.asIdeal
    rw [inv_inv]
    exact h1.symm))

/-- The canonical local ring homomorphism `R_𝔭 →+* T_𝔮` for `𝔮 ∈ GaloisFiber 𝔭`. -/
noncomputable def galoisFiberLocMap {R T : Type u} [CommRing R] [CommRing T] [Algebra R T]
    {𝔭 : PrimeSpectrum R} (𝔮 : GaloisFiber (T := T) 𝔭) :
    Localization.AtPrime 𝔭.asIdeal →+* Localization.AtPrime 𝔮.1.asIdeal :=
  IsLocalization.map (Localization.AtPrime 𝔮.1.asIdeal) (algebraMap R T)
    (show 𝔭.asIdeal.primeCompl ≤ 𝔮.1.asIdeal.primeCompl.comap (algebraMap R T) from
      fun r hr hmem => hr ((congrArg (r ∈ ·) 𝔮.2).mp hmem))

/-- The action of the stabilizer `I_𝔮` on the local ring `T_𝔮` by `k`-algebra automorphisms. -/
noncomputable def galoisFiberActLoc {k R T : Type u} [Field k]
    [CommRing R] [Algebra k R] [CommRing T] [Algebra k T] [Algebra R T] [IsScalarTower k R T]
    {H : Type*} [Group H] [MulSemiringAction H T] [SMulCommClass H R T] [SMulCommClass H k T]
    {𝔭 : PrimeSpectrum R} (𝔮 : GaloisFiber (T := T) 𝔭) :
    galoisFiberStab (H := H) 𝔮 →*
      (Localization.AtPrime 𝔮.1.asIdeal ≃ₐ[k] Localization.AtPrime 𝔮.1.asIdeal) := by
  let B := Localization.AtPrime 𝔮.1.asIdeal
  have hmem : ∀ h : galoisFiberStab (H := H) 𝔮,
      𝔮.1.asIdeal.primeCompl ≤
        𝔮.1.asIdeal.primeCompl.comap (MulSemiringAction.toRingEquiv H T h.1).toRingHom := by
    intro h s hs hbad
    have hinv : h.1⁻¹ ∈ galoisFiberStab (H := H) 𝔮 := (galoisFiberStab (H := H) 𝔮).inv_mem h.2
    have h1 : (h.1⁻¹)⁻¹ • s ∈ 𝔮.1.asIdeal ↔ s ∈ 𝔮.1.asIdeal :=
      (congrArg (fun z : GaloisFiber (T := T) 𝔭 => s ∈ z.1.asIdeal) hinv).to_iff
    rw [inv_inv] at h1
    exact hs (h1.mp hbad)
  have hmem_inv : ∀ h : galoisFiberStab (H := H) 𝔮,
      𝔮.1.asIdeal.primeCompl ≤
        𝔮.1.asIdeal.primeCompl.comap (MulSemiringAction.toRingEquiv H T h.1).symm.toRingHom := by
    intro h s hs hbad
    have h1 : h.1⁻¹ • s ∈ 𝔮.1.asIdeal ↔ s ∈ 𝔮.1.asIdeal :=
      (congrArg (fun z : GaloisFiber (T := T) 𝔭 => s ∈ z.1.asIdeal) h.2).to_iff
    exact hs (h1.mp hbad)
  refine
    { toFun := fun h =>
        let eT := MulSemiringAction.toRingEquiv H T h.1
        let f1 : B →+* B := IsLocalization.map B eT.toRingHom (hmem h)
        let f2 : B →+* B := IsLocalization.map B eT.symm.toRingHom (hmem_inv h)
        AlgEquiv.ofRingEquiv (R := k)
          (f := RingEquiv.ofRingHom f1 f2
            (by
              apply IsLocalization.ringHom_ext 𝔮.1.asIdeal.primeCompl
              ext t
              simp only [RingHom.comp_apply, RingHom.id_apply, f1, f2]
              rw [IsLocalization.map_eq (hmem_inv h), IsLocalization.map_eq (hmem h)]
              change algebraMap T B (h.1 • (h.1⁻¹ • t)) = algebraMap T B t
              rw [smul_inv_smul])
            (by
              apply IsLocalization.ringHom_ext 𝔮.1.asIdeal.primeCompl
              ext t
              simp only [RingHom.comp_apply, RingHom.id_apply, f1, f2]
              rw [IsLocalization.map_eq (hmem h), IsLocalization.map_eq (hmem_inv h)]
              change algebraMap T B (h.1⁻¹ • (h.1 • t)) = algebraMap T B t
              rw [inv_smul_smul]))
          (fun c => by
            change f1 (algebraMap T B (algebraMap k T c)) = algebraMap T B (algebraMap k T c)
            dsimp only [f1]
            rw [IsLocalization.map_eq (hmem h)]
            congr 1
            change h.1 • algebraMap k T c = algebraMap k T c
            rw [Algebra.algebraMap_eq_smul_one, smul_comm, smul_one])
      map_one' := by
        apply AlgEquiv.ext; intro x
        obtain ⟨⟨t, s⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔮.1.asIdeal.primeCompl x
        change IsLocalization.map B (MulSemiringAction.toRingEquiv H T (1 : H)).toRingHom
            (hmem 1) (IsLocalization.mk' B t s) = IsLocalization.mk' B t s
        rw [IsLocalization.map_mk']
        congr 1
        · exact one_smul H t
        · exact Subtype.ext (one_smul H s.1)
      map_mul' := fun h₁ h₂ => by
        apply AlgEquiv.ext; intro x
        obtain ⟨⟨t, s⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔮.1.asIdeal.primeCompl x
        change IsLocalization.map B (MulSemiringAction.toRingEquiv H T (h₁.1 * h₂.1)).toRingHom
            (hmem (h₁ * h₂)) (IsLocalization.mk' B t s) =
          IsLocalization.map B (MulSemiringAction.toRingEquiv H T h₁.1).toRingHom (hmem h₁)
            (IsLocalization.map B (MulSemiringAction.toRingEquiv H T h₂.1).toRingHom (hmem h₂)
              (IsLocalization.mk' B t s))
        rw [IsLocalization.map_mk', IsLocalization.map_mk', IsLocalization.map_mk']
        congr 1
        · exact mul_smul h₁.1 h₂.1 t
        · exact Subtype.ext (mul_smul h₁.1 h₂.1 s.1) }

/-- **Free rank of a finite Galois extension of a PID**:
If `A ↪ S` is a finite injective extension of domains with `A` a PID, and `H` is a finite group
acting faithfully on `S` over `A` with `S^H = A`, then `S` is a free `A`-module of rank `|H|`. -/
theorem galois_free_rank_eq_card
    {A S : Type u} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A]
    [CommRing S] [IsDomain S] [Algebra A S] [Module.Finite A S]
    (hinj : Function.Injective (algebraMap A S))
    {H : Type*} [Group H] [Fintype H]
    [MulSemiringAction H S] [SMulCommClass H A S] [FaithfulSMul H S]
    (hfix : ∀ s : S, (∀ h : H, h • s = s) → ∃ a : A, algebraMap A S a = s) :
    Nonempty (S ≃ₗ[A] (Fin (Fintype.card H) → A)) := by
  classical
  have hTF : Module.IsTorsionFree A S := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro a s has
    rw [Algebra.smul_def, mul_eq_zero] at has
    rcases has with ha | hs
    · exact Or.inl (hinj (ha.trans (map_zero _).symm))
    · exact Or.inr hs
  have hFree : Module.Free A S := Module.free_of_finite_type_torsion_free' (R := A) (M := S)
  let KA := FractionRing A
  let KS := FractionRing S
  have hKA_KS : nonZeroDivisors A ≤ (nonZeroDivisors S).comap (algebraMap A S) :=
    fun a ha => mem_nonZeroDivisors_iff_ne_zero.mpr fun h0 =>
      mem_nonZeroDivisors_iff_ne_zero.mp ha (hinj (h0.trans (map_zero _).symm))
  let _ : Algebra KA KS := (IsLocalization.map KS (algebraMap A S) hKA_KS).toAlgebra
  have hScalar_AKS : IsScalarTower A KA KS := IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap S KS (algebraMap A S a) = _
    exact (IsLocalization.map_eq hKA_KS a).symm
  have hKS_inj : Function.Injective (algebraMap S KS) := IsFractionRing.injective S KS
  have hH_nzd : ∀ h : H, nonZeroDivisors S ≤
      (nonZeroDivisors S).comap (MulSemiringAction.toRingEquiv H S h).toRingHom := by
    intro h s hs
    rw [Submonoid.mem_comap]
    rw [mem_nonZeroDivisors_iff_ne_zero] at hs ⊢
    intro h0
    apply hs
    have := congrArg (fun z : S => h⁻¹ • z) h0
    simpa [smul_zero] using this
  let actKS : H →* (KS ≃+* KS) :=
    { toFun := fun h =>
        RingEquiv.ofRingHom
          (IsLocalization.map KS (MulSemiringAction.toRingEquiv H S h).toRingHom (hH_nzd h))
          (IsLocalization.map KS (MulSemiringAction.toRingEquiv H S h⁻¹).toRingHom (hH_nzd h⁻¹))
          (by
            apply IsLocalization.ringHom_ext (nonZeroDivisors S)
            ext s
            simp only [RingHom.comp_apply, RingHom.id_apply]
            rw [IsLocalization.map_eq (hH_nzd h⁻¹), IsLocalization.map_eq (hH_nzd h)]
            change algebraMap S KS (h • (h⁻¹ • s)) = algebraMap S KS s
            rw [smul_inv_smul])
          (by
            apply IsLocalization.ringHom_ext (nonZeroDivisors S)
            ext s
            simp only [RingHom.comp_apply, RingHom.id_apply]
            rw [IsLocalization.map_eq (hH_nzd h), IsLocalization.map_eq (hH_nzd h⁻¹)]
            change algebraMap S KS (h⁻¹ • (h • s)) = algebraMap S KS s
            rw [inv_smul_smul])
      map_one' := by
        apply RingEquiv.ext; intro x
        obtain ⟨⟨s, u⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors S) x
        dsimp only
        change IsLocalization.map KS (MulSemiringAction.toRingEquiv H S (1 : H)).toRingHom
            (hH_nzd 1) (IsLocalization.mk' KS s u) = IsLocalization.mk' KS s u
        rw [IsLocalization.map_mk']
        congr 1
        · exact one_smul H s
        · exact Subtype.ext (one_smul H u.1)
      map_mul' := fun h₁ h₂ => by
        apply RingEquiv.ext; intro x
        obtain ⟨⟨s, u⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors S) x
        dsimp only
        change IsLocalization.map KS (MulSemiringAction.toRingEquiv H S (h₁ * h₂)).toRingHom
            (hH_nzd (h₁ * h₂)) (IsLocalization.mk' KS s u) =
          IsLocalization.map KS (MulSemiringAction.toRingEquiv H S h₁).toRingHom (hH_nzd h₁)
            (IsLocalization.map KS (MulSemiringAction.toRingEquiv H S h₂).toRingHom (hH_nzd h₂)
              (IsLocalization.mk' KS s u))
        rw [IsLocalization.map_mk', IsLocalization.map_mk', IsLocalization.map_mk']
        congr 1
        · exact mul_smul h₁ h₂ s
        · exact Subtype.ext (mul_smul h₁ h₂ u.1) }
  let _ : MulSemiringAction H KS :=
    { smul := fun h z => actKS h z
      one_smul := fun z => by change actKS 1 z = z; rw [map_one]; rfl
      mul_smul := fun h₁ h₂ z => by change actKS (h₁ * h₂) z = actKS h₁ (actKS h₂ z); rw [map_mul]; rfl
      smul_zero := fun h => map_zero (actKS h)
      smul_add := fun h a b => map_add (actKS h) a b
      smul_one := fun h => map_one (actKS h)
      smul_mul := fun h a b => map_mul (actKS h) a b }
  have hactKS_S : ∀ (h : H) (s : S), h • algebraMap S KS s = algebraMap S KS (h • s) := fun h s =>
    IsLocalization.map_eq (hH_nzd h) s
  have : FaithfulSMul H KS := ⟨fun {h₁ h₂} heq => by
    apply eq_of_smul_eq_smul (α := S)
    intro s
    apply hKS_inj
    rw [← hactKS_S h₁ s, ← hactKS_S h₂ s]
    exact heq (algebraMap S KS s)⟩
  have hKA_eq_fix : ∀ z : KS, (∀ h : H, h • z = z) ↔ ∃ w : KA, algebraMap KA KS w = z := by
    intro z
    constructor
    · intro hz
      obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors S) z
      dsimp only at hab
      let rest : S := ∏ h ∈ (Finset.univ : Finset H).erase 1, h • (b : S)
      let N : S := ∏ h : H, h • (b : S)
      have hN_split : N = (b : S) * rest := by
        have h1 := (Finset.mul_prod_erase Finset.univ (fun h : H => h • (b : S)) (Finset.mem_univ 1)).symm
        simpa [N, rest] using h1
      have hN_inv : ∀ g : H, g • N = N := fun g => by
        change g • (∏ h : H, h • (b : S)) = ∏ h : H, h • (b : S)
        rw [mulSemiringAction_smul_prod]
        refine Fintype.prod_equiv (Equiv.mulLeft g) _ _ fun h => by simp [mul_smul]
      obtain ⟨aN, haN⟩ := hfix N hN_inv
      have hN_ne : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun h _ =>
        mem_nonZeroDivisors_iff_ne_zero.mp (hH_nzd h b.2)
      have haN_nzd : aN ∈ nonZeroDivisors A := mem_nonZeroDivisors_iff_ne_zero.mpr fun h0 =>
        hN_ne (by rw [← haN, h0, map_zero])
      let num : S := a * rest
      have hnum_eq : z * algebraMap S KS N = algebraMap S KS num := by
        rw [hN_split, map_mul, ← mul_assoc, hab, ← map_mul]
      have hnum_inv : ∀ g : H, g • num = num := fun g => by
        apply hKS_inj
        rw [← hactKS_S g num, ← hnum_eq, smul_mul', hz g, hactKS_S g N, hN_inv g]
      obtain ⟨aA, haA⟩ := hfix num hnum_inv
      refine ⟨IsLocalization.mk' KA aA ⟨aN, haN_nzd⟩, ?_⟩
      have hN_KS_ne : algebraMap S KS N ≠ 0 := (map_ne_zero_iff _ hKS_inj).mpr hN_ne
      apply mul_right_cancel₀ hN_KS_ne
      rw [hnum_eq, ← haA, ← haN]
      change IsLocalization.map KS (algebraMap A S) hKA_KS (IsLocalization.mk' KA aA ⟨aN, haN_nzd⟩) *
          algebraMap S KS (algebraMap A S aN) = algebraMap S KS (algebraMap A S aA)
      rw [IsLocalization.map_mk' hKA_KS aA ⟨aN, haN_nzd⟩]
      exact IsLocalization.mk'_spec KS (algebraMap A S aA) ⟨algebraMap A S aN, hKA_KS haN_nzd⟩
    · rintro ⟨w, rfl⟩ h
      obtain ⟨⟨a, u⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) w
      dsimp only
      have hu : algebraMap A S u.1 ∈ nonZeroDivisors S := hKA_KS u.2
      have h1 : algebraMap KA KS (IsLocalization.mk' KA a u) =
          IsLocalization.mk' KS (algebraMap A S a) ⟨algebraMap A S u.1, hu⟩ :=
        IsLocalization.map_mk' hKA_KS a u
      rw [h1]
      have hfixA : ∀ c : A, h • algebraMap A S c = algebraMap A S c := fun c => by
        rw [Algebra.algebraMap_eq_smul_one, smul_comm, smul_one]
      have hmul := IsLocalization.mk'_spec KS (algebraMap A S a) ⟨algebraMap A S u.1, hu⟩
      have hsm := congrArg (fun z : KS => h • z) hmul
      rw [smul_mul', hactKS_S, hactKS_S, hfixA, hfixA] at hsm
      have hu_ne : algebraMap S KS (algebraMap A S u.1) ≠ 0 :=
        (map_ne_zero_iff _ hKS_inj).mpr (mem_nonZeroDivisors_iff_ne_zero.mp hu)
      exact mul_right_cancel₀ hu_ne (hsm.trans hmul.symm)
  let eKA_fix : KA ≃+* FixedPoints.subfield H KS :=
    RingEquiv.ofBijective
      ({ toFun := fun w => ⟨algebraMap KA KS w, (hKA_eq_fix _).mpr ⟨w, rfl⟩⟩
         map_one' := Subtype.ext (map_one _)
         map_mul' := fun a b => Subtype.ext (map_mul _ a b)
         map_zero' := Subtype.ext (map_zero _)
         map_add' := fun a b => Subtype.ext (map_add _ a b) } : KA →+* FixedPoints.subfield H KS)
      ⟨fun a b h => RingHom.injective (algebraMap KA KS) (congrArg Subtype.val h),
       fun ⟨z, hz⟩ => let ⟨w, hw⟩ := (hKA_eq_fix z).mp hz; ⟨w, Subtype.ext hw⟩⟩
  have hfr_KAKS : Module.finrank KA KS = Fintype.card H := by
    rw [finrank_eq_of_ringEquiv eKA_fix (fun _ => rfl), FixedPoints.finrank_eq_card H KS]
  let bS := Module.Free.chooseBasis A S
  have : Fintype (Module.Free.ChooseBasisIndex A S) := Fintype.ofFinite _
  have hli : LinearIndependent KA (fun i => algebraMap S KS (bS i)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    choose ru hru using fun i => IsLocalization.mk'_surjective (nonZeroDivisors A) (c i)
    let r := fun i => (ru i).1
    let u := fun i => (ru i).2
    let D : A := ∏ i, (u i : A)
    have hD_nzd : D ∈ nonZeroDivisors A := prod_mem fun i _ => (u i).2
    have hD_ne : algebraMap A KA D ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective A KA)).mpr (mem_nonZeroDivisors_iff_ne_zero.mp hD_nzd)
    have hci : ∀ i, ∃ num_i : A, algebraMap A KA D * c i = algebraMap A KA num_i := fun i => by
      let rest_i : A := ∏ j ∈ Finset.univ.erase i, (u j : A)
      refine ⟨r i * rest_i, ?_⟩
      have hD_split : D = (u i : A) * rest_i :=
        (Finset.mul_prod_erase Finset.univ (fun j => (u j : A)) (Finset.mem_univ i)).symm
      rw [hD_split, map_mul, mul_comm (algebraMap A KA (u i : A)), mul_assoc, ← hru i]
      dsimp only [r, u]
      rw [IsLocalization.mk'_spec', ← map_mul, mul_comm]
    choose num hnum using hci
    have hsum0 : ∑ i, num i • bS i = 0 := by
      apply hKS_inj
      rw [map_zero, map_sum]
      have h1 : algebraMap KA KS (algebraMap A KA D) * ∑ i, c i • algebraMap S KS (bS i) = 0 := by
        rw [hc, mul_zero]
      rw [Finset.mul_sum] at h1
      refine (Finset.sum_congr rfl fun i _ => ?_).symm.trans h1
      rw [Algebra.smul_def, Algebra.smul_def, ← mul_assoc, ← map_mul, hnum i, map_mul]
      congr 1
      exact IsLocalization.map_eq hKA_KS (num i)
    have h0 := (Fintype.linearIndependent_iff.mp bS.linearIndependent) num hsum0
    intro i
    have hDc0 : algebraMap A KA D * c i = 0 := by rw [hnum i, h0 i, map_zero]
    exact (mul_eq_zero.mp hDc0).resolve_left hD_ne
  have hsp : ⊤ ≤ Submodule.span KA (Set.range (fun i => algebraMap S KS (bS i))) := by
    intro z _
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors S) z
    dsimp only at hab
    let rest : S := ∏ h ∈ (Finset.univ : Finset H).erase 1, h • (b : S)
    let N : S := ∏ h : H, h • (b : S)
    have hN_split : N = (b : S) * rest := by
      have h1 := (Finset.mul_prod_erase Finset.univ (fun h : H => h • (b : S)) (Finset.mem_univ 1)).symm
      simpa [N, rest] using h1
    have hN_inv : ∀ g : H, g • N = N := fun g => by
      change g • (∏ h : H, h • (b : S)) = ∏ h : H, h • (b : S)
      rw [mulSemiringAction_smul_prod]
      refine Fintype.prod_equiv (Equiv.mulLeft g) _ _ fun h => by simp [mul_smul]
    obtain ⟨aN, haN⟩ := hfix N hN_inv
    have hN_ne : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun h _ =>
      mem_nonZeroDivisors_iff_ne_zero.mp (hH_nzd h b.2)
    have haN_ne : algebraMap A KA aN ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective A KA)).mpr fun h0 =>
        hN_ne (by rw [← haN, h0, map_zero])
    have hz_eq : z = (algebraMap A KA aN)⁻¹ • algebraMap S KS (a * rest) := by
      have hN_KS_ne : algebraMap S KS N ≠ 0 := (map_ne_zero_iff _ hKS_inj).mpr hN_ne
      apply mul_right_cancel₀ hN_KS_ne
      have haN_KS : algebraMap KA KS (algebraMap A KA aN) = algebraMap S KS N := by
        rw [← haN]
        exact IsLocalization.map_eq hKA_KS aN
      calc z * algebraMap S KS N
          = z * (algebraMap S KS (b : S) * algebraMap S KS rest) := by rw [hN_split, map_mul]
        _ = (z * algebraMap S KS (b : S)) * algebraMap S KS rest := (mul_assoc _ _ _).symm
        _ = algebraMap S KS a * algebraMap S KS rest := by rw [hab]
        _ = algebraMap S KS (a * rest) := (map_mul _ _ _).symm
        _ = (algebraMap KA KS (algebraMap A KA aN)⁻¹ * algebraMap KA KS (algebraMap A KA aN)) *
              algebraMap S KS (a * rest) := by
            rw [← map_mul, inv_mul_cancel₀ haN_ne, map_one, one_mul]
        _ = ((algebraMap A KA aN)⁻¹ • algebraMap S KS (a * rest)) * algebraMap S KS N := by
            rw [Algebra.smul_def, haN_KS]; ring
    rw [hz_eq]
    refine Submodule.smul_mem _ _ ?_
    rw [← bS.sum_repr (a * rest), map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    have hKA : algebraMap KA KS (algebraMap A KA ((bS.repr (a * rest)) i)) =
        algebraMap S KS (algebraMap A S ((bS.repr (a * rest)) i)) :=
      IsLocalization.map_eq hKA_KS _
    rw [Algebra.smul_def, map_mul, ← hKA, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let bKS : Module.Basis (Module.Free.ChooseBasisIndex A S) KA KS := Module.Basis.mk hli hsp
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex A S) = Fintype.card H := by
    rw [← Module.finrank_eq_card_basis bKS, hfr_KAKS]
  exact ⟨bS.equivFun.trans (LinearEquiv.funCongrLeft A A (Fintype.equivFinOfCardEq hcard).symm)⟩

set_option maxHeartbeats 600000 in
/-- **Part 1 of pure-algebra Galois fiber structure**: nonemptiness, finiteness, transitivity,
flatness, and ramification index `addVal (T_𝔮) (ϖ_p) = |I_𝔮|`. -/
theorem galois_ring_fiber_flat_and_ram
    {k R T : Type u} [Field k]
    [CommRing R] [IsDomain R] [IsNoetherianRing R] [Algebra k R]
    [CommRing T] [IsDomain T] [Algebra k T] [Algebra R T] [IsScalarTower k R T]
    [Module.Finite R T] (hinj : Function.Injective (algebraMap R T))
    {H : Type*} [Group H] [Fintype H]
    [MulSemiringAction H T] [SMulCommClass H R T] [SMulCommClass H k T] [FaithfulSMul H T]
    (hfix : ∀ t : T, (∀ h : H, h • t = t) → ∃ r : R, algebraMap R T r = t)
    (𝔭 : PrimeSpectrum R) [𝔭.asIdeal.IsMaximal]
    [IsDiscreteValuationRing (Localization.AtPrime 𝔭.asIdeal)]
    (hres_p : Function.Surjective (algebraMap k (IsLocalRing.ResidueField (Localization.AtPrime 𝔭.asIdeal))))
    (hDVR_q : ∀ 𝔮 : PrimeSpectrum T, 𝔮.asIdeal.comap (algebraMap R T) = 𝔭.asIdeal →
      IsDiscreteValuationRing (Localization.AtPrime 𝔮.asIdeal))
    (hres_q : ∀ 𝔮 : PrimeSpectrum T, 𝔮.asIdeal.comap (algebraMap R T) = 𝔭.asIdeal →
      Function.Surjective (algebraMap k (IsLocalRing.ResidueField (Localization.AtPrime 𝔮.asIdeal)))) :
    Nonempty (GaloisFiber (T := T) 𝔭) ∧
    Finite (GaloisFiber (T := T) 𝔭) ∧
    (∀ 𝔮₁ 𝔮₂ : GaloisFiber (T := T) 𝔭, ∃ h : H, galoisFiberAct h 𝔮₁ = 𝔮₂) ∧
    (∀ 𝔮 : GaloisFiber (T := T) 𝔭,
      letI : Algebra (Localization.AtPrime 𝔭.asIdeal) (Localization.AtPrime 𝔮.1.asIdeal) :=
        (galoisFiberLocMap 𝔮).toAlgebra
      letI : IsDiscreteValuationRing (Localization.AtPrime 𝔮.1.asIdeal) := hDVR_q 𝔮.1 𝔮.2
      letI : Fintype (galoisFiberStab (H := H) 𝔮) := Fintype.ofFinite _
      Module.Flat (Localization.AtPrime 𝔭.asIdeal) (Localization.AtPrime 𝔮.1.asIdeal) ∧
      (∀ ϖ_p : Localization.AtPrime 𝔭.asIdeal, Irreducible ϖ_p →
        IsDiscreteValuationRing.addVal (Localization.AtPrime 𝔮.1.asIdeal)
          (galoisFiberLocMap 𝔮 ϖ_p) = (Fintype.card (galoisFiberStab (H := H) 𝔮) : ℕ∞))) := by
  classical
  let Fiber := GaloisFiber (T := T) 𝔭
  let actFiber : H → Fiber → Fiber := galoisFiberAct
  have hIntRT : Algebra.IsIntegral R T := Algebra.IsIntegral.of_finite R T
  have hmax_of_fiber : ∀ 𝔮 : Fiber, 𝔮.1.asIdeal.IsMaximal := fun 𝔮 => by
    exact Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (algebraMap R T)
      (fun t => hIntRT.isIntegral t) 𝔮.1.asIdeal (by rw [𝔮.2]; exact inferInstance)
  -- Step 1: Nonemptiness, transitivity, finiteness of `Fiber`.
  have hNonempty : Nonempty Fiber := by
    obtain ⟨Q, hQmax, hQover⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral
      (R := R) (S := T) 𝔭.asIdeal (fun r hr => by
        rw [RingHom.mem_ker] at hr
        have h0 : r = 0 := hinj (hr.trans (map_zero _).symm)
        rw [h0]
        exact 𝔭.asIdeal.zero_mem)
    exact ⟨⟨⟨Q, hQmax.isPrime⟩, hQover⟩⟩
  have hTrans : ∀ 𝔮₁ 𝔮₂ : Fiber, ∃ h : H, actFiber h 𝔮₁ = 𝔮₂ := by
    intro 𝔮₁ 𝔮₂
    have := hmax_of_fiber 𝔮₁
    have := hmax_of_fiber 𝔮₂
    obtain ⟨h, hh⟩ := exists_group_smul_eq_of_comap_eq hfix 𝔮₂.1.asIdeal 𝔮₁.1.asIdeal
      (𝔮₂.2.trans 𝔮₁.2.symm)
    refine ⟨h⁻¹, Subtype.ext (PrimeSpectrum.ext ?_)⟩
    change 𝔮₁.1.asIdeal.comap (MulSemiringAction.toRingEquiv H T (h⁻¹)⁻¹).toRingHom = 𝔮₂.1.asIdeal
    rw [inv_inv]
    exact hh
  obtain ⟨𝔮_base⟩ := hNonempty
  have hSurj_orbit : Function.Surjective (fun h : H => actFiber h 𝔮_base) := fun 𝔮 =>
    hTrans 𝔮_base 𝔮
  have hFinite : Finite Fiber := Finite.of_surjective _ hSurj_orbit
  let _ : Fintype Fiber := Fintype.ofFinite Fiber
  -- Step 2: Build the semi-local ring `S = T_{R \ 𝔭}` over `A = R_𝔭`, free of rank `|H|`.
  let A := Localization.AtPrime 𝔭.asIdeal
  have : IsLocalization 𝔭.asIdeal.primeCompl A :=
    Localization.isLocalization (M := 𝔭.asIdeal.primeCompl)
  let M_S : Submonoid T := Algebra.algebraMapSubmonoid T 𝔭.asIdeal.primeCompl
  let S := Localization M_S
  have hM_le_nzd : M_S ≤ nonZeroDivisors T := by
    rintro _ ⟨r, hr, rfl⟩
    rw [mem_nonZeroDivisors_iff_ne_zero]
    intro h0
    have hr0 : r = 0 := hinj (h0.trans (map_zero _).symm)
    exact hr (hr0 ▸ 𝔭.asIdeal.zero_mem)
  have hM_le_nzd_c : M_S ≤ (nonZeroDivisors T).comap (RingHom.id T) := hM_le_nzd
  have hS_dom : IsDomain S := IsLocalization.isDomain_of_le_nonZeroDivisors S hM_le_nzd
  have hA_to_S_map : 𝔭.asIdeal.primeCompl ≤ M_S.comap (algebraMap R T) :=
    fun r hr => ⟨r, hr, rfl⟩
  let φAS : A →+* S := IsLocalization.map S (algebraMap R T) hA_to_S_map
  let _ : Algebra A S := φAS.toAlgebra
  have hScalar_RAS : IsScalarTower R A S := IsScalarTower.of_algebraMap_eq fun r => by
    change algebraMap T S (algebraMap R T r) = φAS (algebraMap R A r)
    exact (IsLocalization.map_eq hA_to_S_map r).symm
  have hScalar_kAS : IsScalarTower k A S := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap T S (algebraMap k T c) = φAS (algebraMap R A (algebraMap k R c))
    rw [IsScalarTower.algebraMap_apply k R T, IsLocalization.map_eq hA_to_S_map]
  have hφAS_inj : Function.Injective φAS := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨⟨r, u⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔭.asIdeal.primeCompl a
    dsimp only at ha ⊢
    have hmul : φAS (algebraMap R A r) = 0 := by
      have h1 := congrArg (fun x : S => x * φAS (algebraMap R A u.1)) ha
      rw [← map_mul, IsLocalization.mk'_spec, zero_mul] at h1
      exact h1
    rw [IsLocalization.map_eq hA_to_S_map r] at hmul
    have hinjTS : Function.Injective (algebraMap T S) := IsLocalization.injective S hM_le_nzd
    have hr0 : r = 0 := hinj (hinjTS (hmul.trans (map_zero (algebraMap T S)).symm) |>.trans
      (map_zero (algebraMap R T)).symm)
    rw [hr0, IsLocalization.mk'_zero]
  have hFin_AS : Module.Finite A S := by
    obtain ⟨s, hs⟩ := Module.finite_def.mp (inferInstance : Module.Finite R T)
    rw [Module.finite_def]
    refine ⟨s.image (algebraMap T S), ?_⟩
    rw [eq_top_iff]
    intro x _
    induction x using Localization.induction_on with
    | H p =>
      rcases p with ⟨t, ⟨_, ⟨r, hr, rfl⟩⟩⟩
      let uM : M_S := ⟨algebraMap R T r, ⟨r, hr, rfl⟩⟩
      have hmk : (Localization.mk t uM : S) =
          (Localization.mk 1 ⟨r, hr⟩ : A) • (algebraMap T S t) := by
        rw [Algebra.smul_def]
        change (Localization.mk t uM : S) =
          φAS (Localization.mk 1 ⟨r, hr⟩) * (Localization.mk t 1 : S)
        have h1 : φAS (Localization.mk 1 ⟨r, hr⟩) = (Localization.mk 1 uM : S) := by
          have hu_ne : algebraMap T S (algebraMap R T r) ≠ 0 :=
            (map_ne_zero_iff _ (IsLocalization.injective S hM_le_nzd)).mpr
              (mem_nonZeroDivisors_iff_ne_zero.mp (hM_le_nzd uM.2))
          apply mul_right_cancel₀ hu_ne
          have hL : φAS (Localization.mk 1 ⟨r, hr⟩) * algebraMap T S (algebraMap R T r) = 1 := by
            have hmap : φAS (algebraMap R A r) = algebraMap T S (algebraMap R T r) :=
              IsLocalization.map_eq hA_to_S_map r
            have hsp : (Localization.mk 1 ⟨r, hr⟩ : A) * algebraMap R A r = 1 := by
              change Localization.mk 1 ⟨r, hr⟩ * Localization.mk r 1 = 1
              rw [Localization.mk_mul, one_mul, mul_one]
              exact Localization.mk_self ⟨r, hr⟩
            rw [← hmap, ← map_mul, hsp, map_one]
          have hR : (Localization.mk 1 uM : S) * algebraMap T S (algebraMap R T r) = 1 := by
            rw [Localization.mk_eq_mk']
            exact (IsLocalization.mk'_spec S 1 uM).trans (map_one _)
          exact hL.trans hR.symm
        rw [h1, Localization.mk_mul, one_mul, mul_one]
      change (Localization.mk t uM : S) ∈ _
      rw [hmk]
      refine Submodule.smul_mem _ _ ?_
      have ht : t ∈ Submodule.span R (s : Set T) := by rw [hs]; trivial
      refine Submodule.span_induction ?_ ?_ ?_ ?_ ht
      · intro a ha
        exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ha))
      · rw [map_zero]; exact zero_mem _
      · intro a b _ _ ha hb; rw [map_add]; exact add_mem ha hb
      · intro c a _ ha
        have hsm : algebraMap T S (c • a) = (algebraMap R A c) • algebraMap T S a := by
          rw [Algebra.smul_def, Algebra.smul_def, map_mul]
          congr 1
          exact (IsLocalization.map_eq hA_to_S_map c).symm
        rw [hsm]
        exact Submodule.smul_mem _ _ ha
  -- Extend `H`-action from `T` to `S = T_{R \ 𝔭}` fixing `A`, and apply `galois_free_rank_eq_card`!
  have hH_MS : ∀ h : H, M_S ≤ M_S.comap (MulSemiringAction.toRingEquiv H T h).toRingHom := by
    rintro h _ ⟨r, hr, rfl⟩
    change h • algebraMap R T r ∈ M_S
    have hfixR : h • algebraMap R T r = algebraMap R T r := by
      rw [Algebra.algebraMap_eq_smul_one, smul_comm, smul_one]
    rw [hfixR]
    exact ⟨r, hr, rfl⟩
  let actS : H →* (S ≃+* S) :=
    { toFun := fun h =>
        RingEquiv.ofRingHom
          (IsLocalization.map S (MulSemiringAction.toRingEquiv H T h).toRingHom (hH_MS h))
          (IsLocalization.map S (MulSemiringAction.toRingEquiv H T h⁻¹).toRingHom (hH_MS h⁻¹))
          (by
            apply IsLocalization.ringHom_ext M_S
            ext t
            simp only [RingHom.comp_apply, RingHom.id_apply]
            rw [IsLocalization.map_eq (hH_MS h⁻¹), IsLocalization.map_eq (hH_MS h)]
            change algebraMap T S (h • (h⁻¹ • t)) = algebraMap T S t
            rw [smul_inv_smul])
          (by
            apply IsLocalization.ringHom_ext M_S
            ext t
            simp only [RingHom.comp_apply, RingHom.id_apply]
            rw [IsLocalization.map_eq (hH_MS h), IsLocalization.map_eq (hH_MS h⁻¹)]
            change algebraMap T S (h⁻¹ • (h • t)) = algebraMap T S t
            rw [inv_smul_smul])
      map_one' := by
        apply RingEquiv.ext; intro x
        obtain ⟨⟨t, u⟩, rfl⟩ := IsLocalization.mk'_surjective M_S x
        dsimp only
        change IsLocalization.map S (MulSemiringAction.toRingEquiv H T (1 : H)).toRingHom
            (hH_MS 1) (IsLocalization.mk' S t u) = IsLocalization.mk' S t u
        rw [IsLocalization.map_mk']
        congr 1
        · exact one_smul H t
        · exact Subtype.ext (one_smul H u.1)
      map_mul' := fun h₁ h₂ => by
        apply RingEquiv.ext; intro x
        obtain ⟨⟨t, u⟩, rfl⟩ := IsLocalization.mk'_surjective M_S x
        dsimp only
        change IsLocalization.map S (MulSemiringAction.toRingEquiv H T (h₁ * h₂)).toRingHom
            (hH_MS (h₁ * h₂)) (IsLocalization.mk' S t u) =
          IsLocalization.map S (MulSemiringAction.toRingEquiv H T h₁).toRingHom (hH_MS h₁)
            (IsLocalization.map S (MulSemiringAction.toRingEquiv H T h₂).toRingHom (hH_MS h₂)
              (IsLocalization.mk' S t u))
        rw [IsLocalization.map_mk', IsLocalization.map_mk', IsLocalization.map_mk']
        congr 1
        · exact mul_smul h₁ h₂ t
        · exact Subtype.ext (mul_smul h₁ h₂ u.1) }
  let _ : MulSemiringAction H S :=
    { smul := fun h s => actS h s
      one_smul := fun s => by change actS 1 s = s; rw [map_one]; rfl
      mul_smul := fun h₁ h₂ s => by change actS (h₁ * h₂) s = actS h₁ (actS h₂ s); rw [map_mul]; rfl
      smul_zero := fun h => map_zero (actS h)
      smul_add := fun h a b => map_add (actS h) a b
      smul_one := fun h => map_one (actS h)
      smul_mul := fun h a b => map_mul (actS h) a b }
  have hactS_T : ∀ (h : H) (t : T), h • algebraMap T S t = algebraMap T S (h • t) := fun h t =>
    IsLocalization.map_eq (hH_MS h) t
  have hactS_A : ∀ (h : H) (a : A), h • φAS a = φAS a := fun h a => by
    obtain ⟨⟨r, u⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔭.asIdeal.primeCompl a
    dsimp only
    have hmul := IsLocalization.mk'_spec A r u
    have h1 := congrArg (fun x : A => φAS x) hmul
    rw [map_mul, IsLocalization.map_eq hA_to_S_map, IsLocalization.map_eq hA_to_S_map] at h1
    have hfixR : ∀ c : R, h • algebraMap R T c = algebraMap R T c := fun c => by
      rw [Algebra.algebraMap_eq_smul_one, smul_comm, smul_one]
    have hsm := congrArg (fun s : S => h • s) h1
    rw [smul_mul', hactS_T, hactS_T, hfixR, hfixR] at hsm
    have hu_ne : algebraMap T S (algebraMap R T u.1) ≠ 0 :=
      (map_ne_zero_iff _ (IsLocalization.injective S hM_le_nzd)).mpr
        (mem_nonZeroDivisors_iff_ne_zero.mp (hM_le_nzd ⟨u.1, u.2, rfl⟩))
    exact mul_right_cancel₀ hu_ne (hsm.trans h1.symm)
  have : SMulCommClass H A S := ⟨fun h a s => by
    rw [Algebra.smul_def, Algebra.smul_def, smul_mul']
    change h • φAS a * h • s = φAS a * h • s
    rw [hactS_A h a]⟩
  have : FaithfulSMul H S := ⟨fun {h₁ h₂} heq => by
    apply eq_of_smul_eq_smul (α := T)
    intro t
    apply IsLocalization.injective S hM_le_nzd
    rw [← hactS_T h₁ t, ← hactS_T h₂ t]
    exact heq (algebraMap T S t)⟩
  have hfixS : ∀ s : S, (∀ h : H, h • s = s) → ∃ a : A, algebraMap A S a = s := by
    intro s hs
    obtain ⟨⟨t, ⟨_, ⟨r, hr, rfl⟩⟩⟩, htr⟩ := IsLocalization.surj M_S s
    dsimp only at htr
    have ht_inv : ∀ h : H, h • t = t := fun h => by
      apply IsLocalization.injective S hM_le_nzd
      have hfixR : h • algebraMap R T r = algebraMap R T r := by
        rw [Algebra.algebraMap_eq_smul_one, smul_comm, smul_one]
      rw [← hactS_T h t, ← htr, smul_mul', hs h, hactS_T h, hfixR]
    obtain ⟨r₀, hr₀⟩ := hfix t ht_inv
    refine ⟨Localization.mk r₀ ⟨r, hr⟩, ?_⟩
    have hr_ne : algebraMap T S (algebraMap R T r) ≠ 0 :=
      (map_ne_zero_iff _ (IsLocalization.injective S hM_le_nzd)).mpr
        (mem_nonZeroDivisors_iff_ne_zero.mp (hM_le_nzd ⟨r, hr, rfl⟩))
    apply mul_right_cancel₀ hr_ne
    rw [htr, ← hr₀]
    change φAS (Localization.mk r₀ ⟨r, hr⟩) * algebraMap T S (algebraMap R T r) = _
    have hmap : φAS (algebraMap R A r) = algebraMap T S (algebraMap R T r) :=
      IsLocalization.map_eq hA_to_S_map r
    have hsp : (Localization.mk r₀ ⟨r, hr⟩ : A) * algebraMap R A r = algebraMap R A r₀ := by
      change Localization.mk r₀ ⟨r, hr⟩ * Localization.mk r 1 = Localization.mk r₀ 1
      rw [Localization.mk_mul, mul_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨1, by simp [mul_comm]⟩
    rw [← hmap, ← map_mul, hsp, IsLocalization.map_eq hA_to_S_map]
  obtain ⟨eS_free⟩ := galois_free_rank_eq_card (A := A) (S := S) (H := H) hφAS_inj hfixS
  have : Module.Free A S := Module.Free.of_equiv eS_free.symm
  -- Step 3: Localizations `S → T_𝔮` and CRT for `S ⧸ ϖ_p S`!
  have hM_le_q : ∀ 𝔮 : Fiber, M_S ≤ 𝔮.1.asIdeal.primeCompl.comap (RingHom.id T) := by
    rintro 𝔮 _ ⟨r, hr, rfl⟩ hmem
    exact hr ((congrArg (r ∈ ·) 𝔮.2).mp hmem)
  let φSq : ∀ 𝔮 : Fiber, S →+* Localization.AtPrime 𝔮.1.asIdeal := fun 𝔮 =>
    IsLocalization.map (Localization.AtPrime 𝔮.1.asIdeal) (RingHom.id T) (hM_le_q 𝔮)
  have hφSq_inj : ∀ 𝔮 : Fiber, Function.Injective (φSq 𝔮) := fun 𝔮 => by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨⟨t, u⟩, rfl⟩ := IsLocalization.mk'_surjective M_S x
    dsimp only at hx
    have hmul : φSq 𝔮 (algebraMap T S t) = 0 := by
      have h1 := congrArg (fun z => z * φSq 𝔮 (algebraMap T S u.1)) hx
      rw [← map_mul, IsLocalization.mk'_spec, zero_mul] at h1
      exact h1
    have ht0 : algebraMap T (Localization.AtPrime 𝔮.1.asIdeal) t = 0 := by
      simpa [φSq, IsLocalization.map_eq (hM_le_q 𝔮)] using hmul
    have ht : t = 0 := IsLocalization.injective (M := 𝔮.1.asIdeal.primeCompl)
      (Localization.AtPrime 𝔮.1.asIdeal)
      (fun w hw => mem_nonZeroDivisors_iff_ne_zero.mpr fun h0 => hw (h0 ▸ 𝔮.1.asIdeal.zero_mem))
      (ht0.trans (map_zero _).symm)
    dsimp only
    rw [ht, IsLocalization.mk'_zero]
  have hφSq_isLoc : ∀ 𝔮 : Fiber,
      letI : Algebra S (Localization.AtPrime 𝔮.1.asIdeal) := (φSq 𝔮).toAlgebra
      IsLocalization (𝔮.1.asIdeal.primeCompl.map (algebraMap T S))
        (Localization.AtPrime 𝔮.1.asIdeal) := by
    intro 𝔮
    let _ : Algebra S (Localization.AtPrime 𝔮.1.asIdeal) := (φSq 𝔮).toAlgebra
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, s, hs, rfl⟩
      change IsUnit (φSq 𝔮 (algebraMap T S s))
      dsimp only [φSq]
      rw [IsLocalization.map_eq (hM_le_q 𝔮)]
      exact IsLocalization.map_units (Localization.AtPrime 𝔮.1.asIdeal) ⟨s, hs⟩
    · intro z
      obtain ⟨⟨t, s⟩, hts⟩ := IsLocalization.surj 𝔮.1.asIdeal.primeCompl z
      dsimp only at hts
      refine ⟨⟨algebraMap T S t, ⟨algebraMap T S s.1, s.1, s.2, rfl⟩⟩, ?_⟩
      change z * φSq 𝔮 (algebraMap T S s.1) = φSq 𝔮 (algebraMap T S t)
      dsimp only [φSq]
      rw [IsLocalization.map_eq (hM_le_q 𝔮), IsLocalization.map_eq (hM_le_q 𝔮)]
      exact hts
    · intro x y hxy
      exact ⟨1, by simp [hφSq_inj 𝔮 hxy]⟩
  have hcomp_loc : ∀ 𝔮 : Fiber, (φSq 𝔮).comp φAS = galoisFiberLocMap 𝔮 := fun 𝔮 => by
    apply IsLocalization.ringHom_ext 𝔭.asIdeal.primeCompl
    ext r
    simp only [RingHom.comp_apply, φSq, φAS, galoisFiberLocMap]
    rw [IsLocalization.map_eq hA_to_S_map, IsLocalization.map_eq (hM_le_q 𝔮), IsLocalization.map_eq]
    rfl
  -- Flatness of `A → T_𝔮` for every `𝔮 : Fiber`!
  have hFlat_all : ∀ 𝔮 : Fiber,
      letI : Algebra A (Localization.AtPrime 𝔮.1.asIdeal) := (galoisFiberLocMap 𝔮).toAlgebra
      Module.Flat A (Localization.AtPrime 𝔮.1.asIdeal) := by
    intro 𝔮
    let _ : Algebra A (Localization.AtPrime 𝔮.1.asIdeal) := (galoisFiberLocMap 𝔮).toAlgebra
    let _ : Algebra S (Localization.AtPrime 𝔮.1.asIdeal) := (φSq 𝔮).toAlgebra
    have : IsScalarTower A S (Localization.AtPrime 𝔮.1.asIdeal) :=
      IsScalarTower.of_algebraMap_eq fun a => (RingHom.congr_fun (hcomp_loc 𝔮) a).symm
    have hloc := hφSq_isLoc 𝔮
    have : Module.Flat S (Localization.AtPrime 𝔮.1.asIdeal) :=
      IsLocalization.flat (Localization.AtPrime 𝔮.1.asIdeal)
        (𝔮.1.asIdeal.primeCompl.map (algebraMap T S))
    exact Module.Flat.trans A S (Localization.AtPrime 𝔮.1.asIdeal)
  -- Classify maximal ideals of `S`: every maximal ideal `𝔪` of `S` contracts to a `𝔮 : Fiber`.
  have hmaxS_over : ∀ 𝔪 : Ideal S, 𝔪.IsMaximal →
      (𝔪.comap (algebraMap T S)).comap (algebraMap R T) = 𝔭.asIdeal := by
    intro 𝔪 h𝔪
    have hIntAS : Algebra.IsIntegral A S := Algebra.IsIntegral.of_finite A S
    have hmaxA : (𝔪.comap φAS).IsMaximal :=
      Ideal.isMaximal_comap_of_isIntegral_of_isMaximal φAS (fun s => hIntAS.isIntegral s) 𝔪
    have hA_eq : 𝔪.comap φAS = IsLocalRing.maximalIdeal A :=
      IsLocalRing.eq_maximalIdeal hmaxA
    have hcomap_R : (IsLocalRing.maximalIdeal A).comap (algebraMap R A) = 𝔭.asIdeal :=
      IsLocalization.AtPrime.under_maximalIdeal A 𝔭.asIdeal
    have hmap_comp : (algebraMap T S).comp (algebraMap R T) = φAS.comp (algebraMap R A) := by
      ext r
      rw [RingHom.comp_apply, RingHom.comp_apply]
      exact (IsLocalization.map_eq hA_to_S_map r).symm
    rw [← hcomap_R, ← hA_eq, Ideal.comap_comap, Ideal.comap_comap, hmap_comp]
  -- Step 4: CRT on `S ⧸ ϖ_p S` to compute ramification index `e = |I_𝔮|`!
  have hRam_all : ∀ 𝔮 : Fiber,
      letI : IsDiscreteValuationRing (Localization.AtPrime 𝔮.1.asIdeal) := hDVR_q 𝔮.1 𝔮.2
      ∀ ϖ_p : A, Irreducible ϖ_p →
        IsDiscreteValuationRing.addVal (Localization.AtPrime 𝔮.1.asIdeal)
          (galoisFiberLocMap 𝔮 ϖ_p) =
          (Nat.card (galoisFiberStab (H := H) 𝔮) : ℕ∞) := by
    -- First show `addVal` of `ϖ_p` is independent of `𝔮 : Fiber` (by `H`-transitivity).
    intro 𝔮₀ ϖ_p hϖ_p
    have hvarpi_eq_all : ∀ 𝔮 : Fiber,
        letI : IsDiscreteValuationRing (Localization.AtPrime 𝔮.1.asIdeal) := hDVR_q 𝔮.1 𝔮.2
        letI : IsDiscreteValuationRing (Localization.AtPrime 𝔮₀.1.asIdeal) := hDVR_q 𝔮₀.1 𝔮₀.2
        IsDiscreteValuationRing.addVal (Localization.AtPrime 𝔮.1.asIdeal) (φSq 𝔮 (φAS ϖ_p)) =
          IsDiscreteValuationRing.addVal (Localization.AtPrime 𝔮₀.1.asIdeal) (φSq 𝔮₀ (φAS ϖ_p)) := by
      intro 𝔮
      obtain ⟨h, hh⟩ := hTrans 𝔮₀ 𝔮
      let eT : T ≃+* T := MulSemiringAction.toRingEquiv H T h
      have hmem : 𝔮₀.1.asIdeal.primeCompl ≤ 𝔮.1.asIdeal.primeCompl.comap eT.toRingHom := by
        intro s hs hbad
        have h1 : h⁻¹ • (h • s) ∈ 𝔮₀.1.asIdeal ↔ eT s ∈ 𝔮.1.asIdeal :=
          (congrArg (fun z : Fiber => eT s ∈ z.1.asIdeal) hh).to_iff
        rw [inv_smul_smul] at h1
        exact hs (h1.mpr hbad)
      have hmem_inv : 𝔮.1.asIdeal.primeCompl ≤ 𝔮₀.1.asIdeal.primeCompl.comap eT.symm.toRingHom := by
        intro s hs hbad
        have h1 : h⁻¹ • s ∈ 𝔮₀.1.asIdeal ↔ s ∈ 𝔮.1.asIdeal :=
          (congrArg (fun z : Fiber => s ∈ z.1.asIdeal) hh).to_iff
        exact hs (h1.mp hbad)
      let eLoc : Localization.AtPrime 𝔮₀.1.asIdeal ≃+* Localization.AtPrime 𝔮.1.asIdeal :=
        RingEquiv.ofRingHom
          (IsLocalization.map (Localization.AtPrime 𝔮.1.asIdeal) eT.toRingHom hmem)
          (IsLocalization.map (Localization.AtPrime 𝔮₀.1.asIdeal) eT.symm.toRingHom hmem_inv)
          (by apply IsLocalization.ringHom_ext 𝔮.1.asIdeal.primeCompl; ext t; simp [eT])
          (by apply IsLocalization.ringHom_ext 𝔮₀.1.asIdeal.primeCompl; ext t; simp [eT])
      have heLoc_eq : (eLoc.toRingHom.comp (φSq 𝔮₀)).comp φAS = (φSq 𝔮).comp φAS := by
        apply IsLocalization.ringHom_ext 𝔭.asIdeal.primeCompl
        ext r
        simp only [RingHom.comp_apply, eLoc, φAS, φSq]
        rw [IsLocalization.map_eq hA_to_S_map, IsLocalization.map_eq (hM_le_q 𝔮₀),
          IsLocalization.map_eq (hM_le_q 𝔮)]
        change IsLocalization.map (Localization.AtPrime 𝔮.1.asIdeal) eT.toRingHom hmem
            (algebraMap T _ (algebraMap R T r)) = algebraMap T _ (algebraMap R T r)
        rw [IsLocalization.map_eq hmem]
        change algebraMap T _ (h • algebraMap R T r) = algebraMap T _ (algebraMap R T r)
        have hfixR : h • algebraMap R T r = algebraMap R T r := by
          rw [Algebra.algebraMap_eq_smul_one, smul_comm, smul_one]
        rw [hfixR]
      have heLoc_A : ∀ a : A, eLoc (φSq 𝔮₀ (φAS a)) = φSq 𝔮 (φAS a) := fun a =>
        RingHom.congr_fun heLoc_eq a
      let _ : IsDiscreteValuationRing (Localization.AtPrime 𝔮.1.asIdeal) := hDVR_q 𝔮.1 𝔮.2
      let _ : IsDiscreteValuationRing (Localization.AtPrime 𝔮₀.1.asIdeal) := hDVR_q 𝔮₀.1 𝔮₀.2
      rw [← heLoc_A ϖ_p]
      -- Ring equivalences between DVRs preserve `addVal`!
      obtain ⟨π₀, hπ₀⟩ := IsDiscreteValuationRing.exists_irreducible (Localization.AtPrime 𝔮₀.1.asIdeal)
      have hπ₁ : Irreducible (eLoc π₀) := by
        refine ⟨fun hu => hπ₀.not_isUnit (by simpa using hu.map eLoc.symm.toRingHom), fun a b hab => ?_⟩
        have h0 : π₀ = eLoc.symm a * eLoc.symm b := by
          apply eLoc.injective
          rw [map_mul, eLoc.apply_symm_apply, eLoc.apply_symm_apply, hab]
        rcases hπ₀.isUnit_or_isUnit h0 with ha | hb
        · left; simpa using ha.map eLoc.toRingHom
        · right; simpa using hb.map eLoc.toRingHom
      by_cases h0 : φSq 𝔮₀ (φAS ϖ_p) = 0
      · rw [h0, map_zero, IsDiscreteValuationRing.addVal_zero, IsDiscreteValuationRing.addVal_zero]
      · obtain ⟨m, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h0 hπ₀
        have hu_val : IsDiscreteValuationRing.addVal (Localization.AtPrime 𝔮.1.asIdeal) (eLoc u) = 0 := by
          simpa using IsDiscreteValuationRing.addVal_eq_zero_of_unit (u.isUnit.map eLoc.toRingHom).unit
        rw [hu, map_mul, map_pow, IsDiscreteValuationRing.addVal_mul,
          IsDiscreteValuationRing.addVal_mul,
          IsDiscreteValuationRing.addVal_eq_zero_of_unit u, hu_val,
          zero_add, zero_add, hπ₀.addVal_pow, hπ₁.addVal_pow]
    -- Define the ideals `J 𝔮 = comap (φSq 𝔮) (span {φSq 𝔮 (φAS ϖ_p)})` in `S`.
    let J : Fiber → Ideal S := fun 𝔮 =>
      (Ideal.span ({φSq 𝔮 (φAS ϖ_p)} : Set (Localization.AtPrime 𝔮.1.asIdeal))).comap (φSq 𝔮)
    have hϖ_ne : ∀ 𝔮 : Fiber, φSq 𝔮 (φAS ϖ_p) ≠ 0 := fun 𝔮 h0 =>
      hϖ_p.ne_zero (hφAS_inj ((hφSq_inj 𝔮 (h0.trans (map_zero _).symm)).trans (map_zero _).symm))
    -- Key fact: if `J 𝔮 ≤ 𝔪` for a maximal ideal `𝔪` of `S`, then `𝔪 ∩ T = 𝔮`.
    have hJ_le_max : ∀ (𝔮 : Fiber) (𝔪 : Ideal S), 𝔪.IsMaximal → J 𝔮 ≤ 𝔪 →
        𝔪.comap (algebraMap T S) = 𝔮.1.asIdeal := by
      intro 𝔮 𝔪 h𝔪 hle
      let _ : IsDiscreteValuationRing (Localization.AtPrime 𝔮.1.asIdeal) := hDVR_q 𝔮.1 𝔮.2
      have hntop : IsDiscreteValuationRing.addVal (Localization.AtPrime 𝔮.1.asIdeal)
          (φSq 𝔮 (φAS ϖ_p)) ≠ ⊤ := fun h =>
        hϖ_ne 𝔮 (IsDiscreteValuationRing.addVal_eq_top_iff.mp h)
      let e_q := (IsDiscreteValuationRing.addVal (Localization.AtPrime 𝔮.1.asIdeal)
        (φSq 𝔮 (φAS ϖ_p))).toNat
      have hq_le : 𝔮.1.asIdeal ≤ 𝔪.comap (algebraMap T S) := by
        intro t ht
        have hmem_m : algebraMap T (Localization.AtPrime 𝔮.1.asIdeal) t ∈
            IsLocalRing.maximalIdeal (Localization.AtPrime 𝔮.1.asIdeal) := by
          rw [← IsLocalization.AtPrime.under_maximalIdeal (Localization.AtPrime 𝔮.1.asIdeal) 𝔮.1.asIdeal] at ht
          exact ht
        obtain ⟨π_q, hπ_q⟩ := IsDiscreteValuationRing.exists_irreducible (Localization.AtPrime 𝔮.1.asIdeal)
        have hval_t : (1 : ℕ∞) ≤ IsDiscreteValuationRing.addVal (Localization.AtPrime 𝔮.1.asIdeal)
            (algebraMap T (Localization.AtPrime 𝔮.1.asIdeal) t) := by
          rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer π_q).mp hπ_q,
            Ideal.mem_span_singleton] at hmem_m
          obtain ⟨c, hc⟩ := hmem_m
          rw [hc, IsDiscreteValuationRing.addVal_mul, dvr_addVal_uniformizer hπ_q]
          exact le_self_add
        have hval_te : IsDiscreteValuationRing.addVal (Localization.AtPrime 𝔮.1.asIdeal)
            (φSq 𝔮 (φAS ϖ_p)) ≤
            IsDiscreteValuationRing.addVal (Localization.AtPrime 𝔮.1.asIdeal)
              (φSq 𝔮 (algebraMap T S (t ^ e_q))) := by
          rw [map_pow, map_pow, IsLocalization.map_eq (hM_le_q 𝔮), RingHom.id_apply,
            IsDiscreteValuationRing.addVal_pow, ← ENat.natCast_toNat hntop]
          calc (e_q : ℕ∞) = e_q • (1 : ℕ∞) := by simp [nsmul_eq_mul]
            _ ≤ e_q • IsDiscreteValuationRing.addVal (Localization.AtPrime 𝔮.1.asIdeal)
                  (algebraMap T (Localization.AtPrime 𝔮.1.asIdeal) t) :=
                nsmul_le_nsmul_right hval_t e_q
        have hte_in_J : algebraMap T S (t ^ e_q) ∈ J 𝔮 := by
          change φSq 𝔮 (algebraMap T S (t ^ e_q)) ∈ Ideal.span ({φSq 𝔮 (φAS ϖ_p)} : Set _)
          rw [Ideal.mem_span_singleton]
          by_cases ht0 : φSq 𝔮 (algebraMap T S (t ^ e_q)) = 0
          · rw [ht0]; exact dvd_zero _
          · obtain ⟨m1, u1, hu1⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (hϖ_ne 𝔮) hπ_q
            obtain ⟨m2, u2, hu2⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ht0 hπ_q
            have hv1 : IsDiscreteValuationRing.addVal _ (φSq 𝔮 (φAS ϖ_p)) = (m1 : ℕ∞) := by
              rw [hu1, IsDiscreteValuationRing.addVal_mul,
                IsDiscreteValuationRing.addVal_eq_zero_of_unit u1, zero_add, hπ_q.addVal_pow]
            have hv2 : IsDiscreteValuationRing.addVal _ (φSq 𝔮 (algebraMap T S (t ^ e_q))) = (m2 : ℕ∞) := by
              rw [hu2, IsDiscreteValuationRing.addVal_mul,
                IsDiscreteValuationRing.addVal_eq_zero_of_unit u2, zero_add, hπ_q.addVal_pow]
            rw [hv1, hv2] at hval_te
            have hm12 : m1 ≤ m2 := Nat.cast_le.mp hval_te
            refine ⟨(u2 : _) * (u1⁻¹ : _ˣ) * π_q ^ (m2 - m1), ?_⟩
            rw [hu1, hu2]
            have hp : π_q ^ m1 * π_q ^ (m2 - m1) = π_q ^ m2 := by
              rw [← pow_add, Nat.add_sub_of_le hm12]
            calc (u2 : _) * π_q ^ m2 = (u2 : _) * (π_q ^ m1 * π_q ^ (m2 - m1)) := by rw [hp]
              _ = ((u1 : _) * (u1⁻¹ : _ˣ)) * ((u2 : _) * (π_q ^ m1 * π_q ^ (m2 - m1))) := by
                  rw [Units.mul_inv, one_mul]
              _ = (u1 : _) * π_q ^ m1 * ((u2 : _) * (u1⁻¹ : _ˣ) * π_q ^ (m2 - m1)) := by ring
        have hte_m : algebraMap T S t ^ e_q ∈ 𝔪 := by
          rw [← map_pow]; exact hle hte_in_J
        exact h𝔪.isPrime.mem_of_pow_mem e_q hte_m
      have := hmax_of_fiber 𝔮
      have hne_top : 𝔪.comap (algebraMap T S) ≠ ⊤ := h𝔪.isPrime.comap (algebraMap T S) |>.ne_top
      exact (Ideal.IsMaximal.eq_of_le inferInstance hne_top hq_le).symm
    -- Pairwise coprimality of `J 𝔮`.
    have hCoprime : Pairwise fun 𝔮₁ 𝔮₂ : Fiber => IsCoprime (J 𝔮₁) (J 𝔮₂) := by
      intro 𝔮₁ 𝔮₂ hne
      rw [Ideal.isCoprime_iff_sup_eq]
      by_contra hntop
      obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal _ hntop
      have h1 := hJ_le_max 𝔮₁ 𝔪 h𝔪 (le_sup_left.trans hle)
      have h2 := hJ_le_max 𝔮₂ 𝔪 h𝔪 (le_sup_right.trans hle)
      exact hne (Subtype.ext (PrimeSpectrum.ext (h1.symm.trans h2)))
    -- `⨅ 𝔮 : Fiber, J 𝔮 = Ideal.span {φAS ϖ_p}` by the colon-ideal argument!
    have hiInf : (⨅ 𝔮 : Fiber, J 𝔮) = Ideal.span ({φAS ϖ_p} : Set S) := by
      refine le_antisymm ?_ (le_iInf fun 𝔮 => ?_)
      · intro x hx
        rw [Submodule.mem_iInf] at hx
        let K : Ideal S := (Ideal.span ({φAS ϖ_p} : Set S)).colon {x}
        by_cases hK : K = ⊤
        · have h1 : (1 : S) ∈ K := by rw [hK]; trivial
          rw [Submodule.mem_colon_singleton, one_smul] at h1
          exact h1
        · exfalso
          obtain ⟨𝔪, h𝔪, hKle⟩ := Ideal.exists_le_maximal K hK
          let 𝔮_m : Fiber := ⟨⟨𝔪.comap (algebraMap T S), h𝔪.isPrime.comap _⟩, hmaxS_over 𝔪 h𝔪⟩
          have hxm : φSq 𝔮_m x ∈ Ideal.span ({φSq 𝔮_m (φAS ϖ_p)} : Set _) := hx 𝔮_m
          rw [Ideal.mem_span_singleton] at hxm
          obtain ⟨z, hz⟩ := hxm
          obtain ⟨⟨t, u⟩, htu⟩ := IsLocalization.surj 𝔮_m.1.asIdeal.primeCompl z
          dsimp only at htu
          have hmul_q : φSq 𝔮_m (algebraMap T S u.1 * x) =
              φSq 𝔮_m (φAS ϖ_p * algebraMap T S t) := by
            rw [map_mul, map_mul, hz, IsLocalization.map_eq, IsLocalization.map_eq,
              RingHom.id_apply, RingHom.id_apply]
            calc algebraMap T _ u.1 * (φSq 𝔮_m (φAS ϖ_p) * z)
                = φSq 𝔮_m (φAS ϖ_p) * (z * algebraMap T _ u.1) := by ring
              _ = φSq 𝔮_m (φAS ϖ_p) * algebraMap T _ t := by rw [htu]
          have hmul_S : algebraMap T S u.1 * x = φAS ϖ_p * algebraMap T S t :=
            hφSq_inj 𝔮_m hmul_q
          have hu_in_K : algebraMap T S u.1 ∈ K := by
            rw [Submodule.mem_colon_singleton, smul_eq_mul, hmul_S]
            exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
          have hu_in_q : u.1 ∈ 𝔮_m.1.asIdeal := hKle hu_in_K
          exact u.2 hu_in_q
      · rw [Ideal.span_singleton_le_iff_mem]
        exact Ideal.subset_span rfl
    -- For each `𝔮 : Fiber`, `S ⧸ J 𝔮 ≃+* T_𝔮 ⧸ span {φSq 𝔮 (φAS ϖ_p)}` (as `k`-algebras!).
    have hQuot_iso : ∀ 𝔮 : Fiber,
        Nonempty ((S ⧸ J 𝔮) ≃ₗ[k]
          (Localization.AtPrime 𝔮.1.asIdeal ⧸
            Ideal.span ({φSq 𝔮 (φAS ϖ_p)} : Set (Localization.AtPrime 𝔮.1.asIdeal)))) := by
      intro 𝔮
      let I_q := Ideal.span ({φSq 𝔮 (φAS ϖ_p)} : Set (Localization.AtPrime 𝔮.1.asIdeal))
      let ψ : S →+* Localization.AtPrime 𝔮.1.asIdeal ⧸ I_q :=
        (Ideal.Quotient.mk I_q).comp (φSq 𝔮)
      have hker_ψ : RingHom.ker ψ = J 𝔮 := by
        ext s
        simp only [ψ, J, I_q, RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem,
          Ideal.mem_comap]
      have hsurj_ψ : Function.Surjective ψ := by
        intro w
        obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective w
        obtain ⟨⟨t, u⟩, htu⟩ := IsLocalization.surj 𝔮.1.asIdeal.primeCompl z
        dsimp only at htu
        -- Show `J 𝔮 ⊔ span {algebraMap T S u.1} = ⊤`.
        have hsup : J 𝔮 ⊔ Ideal.span ({algebraMap T S u.1} : Set S) = ⊤ := by
          by_contra hntop
          obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal _ hntop
          have hm_eq := hJ_le_max 𝔮 𝔪 h𝔪 (le_sup_left.trans hle)
          have hu_m : algebraMap T S u.1 ∈ 𝔪 := (le_sup_right.trans hle) (Ideal.subset_span rfl)
          have hu_q : u.1 ∈ 𝔮.1.asIdeal := (SetLike.ext_iff.mp hm_eq u.1).mp hu_m
          exact u.2 hu_q
        have h1mem : (1 : S) ∈ J 𝔮 ⊔ Ideal.span ({algebraMap T S u.1} : Set S) := by
          rw [hsup]; trivial
        obtain ⟨j, hj, b, hb, hjb⟩ := Submodule.mem_sup.mp h1mem
        rw [Ideal.mem_span_singleton] at hb
        obtain ⟨c, rfl⟩ := hb
        refine ⟨c * algebraMap T S t, ?_⟩
        change Ideal.Quotient.mk I_q (φSq 𝔮 (c * algebraMap T S t)) = Ideal.Quotient.mk I_q z
        rw [Ideal.Quotient.eq]
        have hj1 : φSq 𝔮 j + φSq 𝔮 (algebraMap T S u.1) * φSq 𝔮 c = 1 := by
          rw [← map_mul, ← map_add, hjb, map_one]
        have hdiff : φSq 𝔮 (c * algebraMap T S t) - z = -(z * φSq 𝔮 j) := by
          rw [map_mul, IsLocalization.map_eq, RingHom.id_apply, ← htu]
          have : φSq 𝔮 c * (z * algebraMap T (Localization.AtPrime 𝔮.1.asIdeal) u.1) - z =
              z * (φSq 𝔮 (algebraMap T S u.1) * φSq 𝔮 c - 1) := by
            rw [IsLocalization.map_eq, RingHom.id_apply]; ring
          rw [this]
          have hsub : φSq 𝔮 (algebraMap T S u.1) * φSq 𝔮 c - 1 = -φSq 𝔮 j := by
            linear_combination hj1
          rw [hsub, mul_neg]
        rw [hdiff]
        exact Submodule.neg_mem _ (Ideal.mul_mem_left _ _ hj)
      let eR : (S ⧸ J 𝔮) ≃+* (Localization.AtPrime 𝔮.1.asIdeal ⧸ I_q) :=
        (Ideal.quotEquivOfEq hker_ψ.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj_ψ)
      have heR_k : ∀ (c : k) (x : S ⧸ J 𝔮), eR (c • x) = c • eR x := fun c x => by
        obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
        rw [Algebra.smul_def, Algebra.smul_def, map_mul]
        congr 1
        change Ideal.Quotient.mk I_q (φSq 𝔮 (algebraMap T S (algebraMap k T c))) =
          Ideal.Quotient.mk I_q (algebraMap T (Localization.AtPrime 𝔮.1.asIdeal) (algebraMap k T c))
        rw [IsLocalization.map_eq, RingHom.id_apply]
      exact ⟨{ eR.toAddEquiv with map_smul' := heR_k }⟩
    -- Combine via CRT!
    let eCRT : (S ⧸ Ideal.span ({φAS ϖ_p} : Set S)) ≃+* (∀ 𝔮 : Fiber, S ⧸ J 𝔮) :=
      (Ideal.quotEquivOfEq hiInf.symm).trans (Ideal.quotientInfRingEquivPiQuotient J hCoprime)
    let eCRT_k : (S ⧸ Ideal.span ({φAS ϖ_p} : Set S)) ≃ₗ[k] (∀ 𝔮 : Fiber, S ⧸ J 𝔮) :=
      { eCRT.toAddEquiv with
        map_smul' := fun c x => by
          obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
          rw [Algebra.smul_def]
          change eCRT (Ideal.Quotient.mk _ (algebraMap k S c) * Ideal.Quotient.mk _ s) = _
          rw [map_mul]
          funext 𝔮
          change Ideal.Quotient.mk (J 𝔮) (algebraMap k S c) * Ideal.Quotient.mk (J 𝔮) s =
            c • Ideal.Quotient.mk (J 𝔮) s
          rw [Algebra.smul_def]
          rfl }
    have hLHS : Module.finrank k (S ⧸ Ideal.span ({φAS ϖ_p} : Set S)) = Fintype.card H :=
      finrank_quotient_span_of_free_over_dvr hres_p hϖ_p eS_free
    have hfin_tot : Module.Finite k (S ⧸ Ideal.span ({φAS ϖ_p} : Set S)) :=
      Module.finite_of_finrank_pos (hLHS ▸ Fintype.card_pos)
    have hRHS : Module.finrank k (∀ 𝔮 : Fiber, S ⧸ J 𝔮) =
        ∑ 𝔮 : Fiber,
          (haveI : IsDiscreteValuationRing (Localization.AtPrime 𝔮.1.asIdeal) := hDVR_q 𝔮.1 𝔮.2
           (IsDiscreteValuationRing.addVal (Localization.AtPrime 𝔮.1.asIdeal) (φSq 𝔮 (φAS ϖ_p))).toNat) := by
      have hfin_pi : Module.Finite k (∀ 𝔮 : Fiber, S ⧸ J 𝔮) := Module.Finite.equiv eCRT_k
      have hfin_each : ∀ 𝔮 : Fiber, FiniteDimensional k (S ⧸ J 𝔮) := fun 𝔮 =>
        Module.Finite.of_surjective
          (LinearMap.proj (R := k) (φ := fun 𝔮' : Fiber => S ⧸ J 𝔮') 𝔮)
          (Function.surjective_eval 𝔮)
      rw [Module.finrank_pi_fintype]
      refine Finset.sum_congr rfl fun 𝔮 _ => ?_
      obtain ⟨eQ⟩ := hQuot_iso 𝔮
      let _ : IsDiscreteValuationRing (Localization.AtPrime 𝔮.1.asIdeal) := hDVR_q 𝔮.1 𝔮.2
      rw [eQ.finrank_eq]
      exact dvr_finrank_quotient_span_eq_addVal (hres_q 𝔮.1 𝔮.2) (hϖ_ne 𝔮)
    have hCard_eq : Fintype.card H =
        Fintype.card Fiber *
          (haveI : IsDiscreteValuationRing (Localization.AtPrime 𝔮₀.1.asIdeal) := hDVR_q 𝔮₀.1 𝔮₀.2
           (IsDiscreteValuationRing.addVal (Localization.AtPrime 𝔮₀.1.asIdeal)
             (φSq 𝔮₀ (φAS ϖ_p))).toNat) := by
      have h1 : Fintype.card H = Module.finrank k (∀ 𝔮 : Fiber, S ⧸ J 𝔮) := by
        rw [← hLHS, eCRT_k.finrank_eq]
      rw [h1, hRHS]
      have hconst : ∀ 𝔮 : Fiber,
          (haveI : IsDiscreteValuationRing (Localization.AtPrime 𝔮.1.asIdeal) := hDVR_q 𝔮.1 𝔮.2
           (IsDiscreteValuationRing.addVal (Localization.AtPrime 𝔮.1.asIdeal)
             (φSq 𝔮 (φAS ϖ_p))).toNat) =
          (haveI : IsDiscreteValuationRing (Localization.AtPrime 𝔮₀.1.asIdeal) := hDVR_q 𝔮₀.1 𝔮₀.2
           (IsDiscreteValuationRing.addVal (Localization.AtPrime 𝔮₀.1.asIdeal)
             (φSq 𝔮₀ (φAS ϖ_p))).toNat) := fun 𝔮 => congrArg ENat.toNat (hvarpi_eq_all 𝔮)
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    -- Orbit-stabilizer: `Fintype.card Fiber * Nat.card (galoisFiberStab 𝔮₀) = Fintype.card H`.
    let I₀ : Subgroup H := galoisFiberStab (H := H) 𝔮₀
    have hOrbit : Fintype.card H = Fintype.card Fiber * Nat.card I₀ := by
      let fQ : H ⧸ I₀ → Fiber := Quotient.lift (fun h : H => actFiber h 𝔮₀) fun h₁ h₂ hrel => by
        have hmem : h₁⁻¹ * h₂ ∈ I₀ := (QuotientGroup.leftRel_apply).mp hrel
        apply Subtype.ext; apply PrimeSpectrum.ext; ext t
        have h1 : (h₁⁻¹ * h₂)⁻¹ • (h₁⁻¹ • t) ∈ 𝔮₀.1.asIdeal ↔ h₁⁻¹ • t ∈ 𝔮₀.1.asIdeal :=
          (congrArg (fun z : Fiber => h₁⁻¹ • t ∈ z.1.asIdeal) hmem).to_iff
        rw [mul_inv_rev, inv_inv, mul_smul, smul_inv_smul] at h1
        exact h1.symm
      have hfQ_bij : Function.Bijective fQ := by
        refine ⟨fun q₁ q₂ hq => ?_, fun 𝔮 => ?_⟩
        · obtain ⟨h₁, rfl⟩ := Quotient.exists_rep q₁
          obtain ⟨h₂, rfl⟩ := Quotient.exists_rep q₂
          apply Quotient.sound
          change QuotientGroup.leftRel I₀ h₁ h₂
          rw [QuotientGroup.leftRel_apply]
          apply Subtype.ext; apply PrimeSpectrum.ext; ext t
          have h1 : h₁⁻¹ • (h₁ • t) ∈ 𝔮₀.1.asIdeal ↔ h₂⁻¹ • (h₁ • t) ∈ 𝔮₀.1.asIdeal :=
            (congrArg (fun z : Fiber => h₁ • t ∈ z.1.asIdeal) hq).to_iff
          rw [inv_smul_smul] at h1
          change (h₁⁻¹ * h₂)⁻¹ • t ∈ 𝔮₀.1.asIdeal ↔ t ∈ 𝔮₀.1.asIdeal
          rw [mul_inv_rev, inv_inv, mul_smul]
          exact h1.symm
        · obtain ⟨h, hh⟩ := hTrans 𝔮₀ 𝔮
          exact ⟨QuotientGroup.mk h, hh⟩
      have hcard_Q : Fintype.card (H ⧸ I₀) = Fintype.card Fiber :=
        Fintype.card_of_bijective hfQ_bij
      have hLag := Subgroup.card_eq_card_quotient_mul_card_subgroup I₀
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard_Q] at hLag
      exact hLag
    have hFib_pos : 0 < Fintype.card Fiber := Fintype.card_pos_iff.mpr ⟨𝔮_base⟩
    let _ : IsDiscreteValuationRing (Localization.AtPrime 𝔮₀.1.asIdeal) := hDVR_q 𝔮₀.1 𝔮₀.2
    have he_eq : (IsDiscreteValuationRing.addVal (Localization.AtPrime 𝔮₀.1.asIdeal)
        (φSq 𝔮₀ (φAS ϖ_p))).toNat = Nat.card I₀ :=
      Nat.eq_of_mul_eq_mul_left hFib_pos (hCard_eq.symm.trans hOrbit)
    have hntop : IsDiscreteValuationRing.addVal (Localization.AtPrime 𝔮₀.1.asIdeal)
        (φSq 𝔮₀ (φAS ϖ_p)) ≠ ⊤ := fun h =>
      hϖ_ne 𝔮₀ (IsDiscreteValuationRing.addVal_eq_top_iff.mp h)
    have hmap_eq : galoisFiberLocMap 𝔮₀ ϖ_p = φSq 𝔮₀ (φAS ϖ_p) :=
      (RingHom.congr_fun (hcomp_loc 𝔮₀) ϖ_p).symm
    rw [hmap_eq, ← ENat.natCast_toNat hntop, he_eq]
  exact ⟨⟨𝔮_base⟩, hFinite, hTrans, fun 𝔮 => ⟨hFlat_all 𝔮, fun ϖ_p hϖ_p => by
    have h := hRam_all 𝔮 ϖ_p hϖ_p
    rw [Nat.card_eq_fintype_card (α := galoisFiberStab (H := H) 𝔮)] at h
    convert h⟩⟩

set_option maxHeartbeats 600000 in
/-- **Part 2 of pure-algebra Galois fiber structure (Hilbert's different formula)**:
Given `hram : ∀ ϖ_p, Irreducible ϖ_p → addVal (T_𝔮) (ϖ_p) = |I_𝔮|`, proves
`(Module.length T_𝔮 Ω[T_𝔮⁄A]).toNat = ∑_{h ∈ I_𝔮 \ {1}} dvrFixedPointMult (galoisFiberActLoc 𝔮 h)`. -/
theorem galois_ring_fiber_different
    {k R T : Type u} [Field k]
    [CommRing R] [IsDomain R] [IsNoetherianRing R] [Algebra k R]
    [CommRing T] [IsDomain T] [Algebra k T] [Algebra R T] [IsScalarTower k R T]
    [Module.Finite R T]
    {H : Type*} [Group H] [Fintype H]
    [MulSemiringAction H T] [SMulCommClass H R T] [SMulCommClass H k T] [FaithfulSMul H T]
    (𝔭 : PrimeSpectrum R) [𝔭.asIdeal.IsMaximal]
    [IsDiscreteValuationRing (Localization.AtPrime 𝔭.asIdeal)]
    (𝔮 : GaloisFiber (T := T) 𝔭)
    [IsDiscreteValuationRing (Localization.AtPrime 𝔮.1.asIdeal)]
    (hres_q : Function.Surjective (algebraMap k (IsLocalRing.ResidueField (Localization.AtPrime 𝔮.1.asIdeal))))
    (hram :
      letI : Fintype (galoisFiberStab (H := H) 𝔮) := Fintype.ofFinite _
      ∀ ϖ_p : Localization.AtPrime 𝔭.asIdeal, Irreducible ϖ_p →
        IsDiscreteValuationRing.addVal (Localization.AtPrime 𝔮.1.asIdeal)
          (galoisFiberLocMap 𝔮 ϖ_p) = (Fintype.card (galoisFiberStab (H := H) 𝔮) : ℕ∞)) :
    letI : Algebra (Localization.AtPrime 𝔭.asIdeal) (Localization.AtPrime 𝔮.1.asIdeal) :=
      (galoisFiberLocMap 𝔮).toAlgebra
    letI : Fintype (galoisFiberStab (H := H) 𝔮) := Fintype.ofFinite _
    letI := Classical.decEq (galoisFiberStab (H := H) 𝔮)
    (Module.length (Localization.AtPrime 𝔮.1.asIdeal)
        Ω[Localization.AtPrime 𝔮.1.asIdeal⁄Localization.AtPrime 𝔭.asIdeal]).toNat =
      ∑ h ∈ Finset.univ.filter (fun h : galoisFiberStab (H := H) 𝔮 => h ≠ 1),
        dvrFixedPointMult (galoisFiberActLoc (k := k) (H := H) 𝔮 h) := by
  classical
  let A := Localization.AtPrime 𝔭.asIdeal
  let B := Localization.AtPrime 𝔮.1.asIdeal
  let φAB : A →+* B := galoisFiberLocMap 𝔮
  let _ : Algebra A B := φAB.toAlgebra
  let I_q : Subgroup H := galoisFiberStab (H := H) 𝔮
  let _ : Fintype I_q := Fintype.ofFinite I_q
  have hq_stab : ∀ h : I_q,
      𝔮.1.asIdeal.primeCompl ≤
        𝔮.1.asIdeal.primeCompl.comap (MulSemiringAction.toRingEquiv H T h.1).toRingHom := by
    intro h s hs hbad
    have hinv : h.1⁻¹ ∈ I_q := I_q.inv_mem h.2
    have h1 : (h.1⁻¹)⁻¹ • s ∈ 𝔮.1.asIdeal ↔ s ∈ 𝔮.1.asIdeal :=
      (congrArg (fun z : GaloisFiber (T := T) 𝔭 => s ∈ z.1.asIdeal) hinv).to_iff
    rw [inv_inv] at h1
    exact hs (h1.mp hbad)
  have hq_stab_inv : ∀ h : I_q,
      𝔮.1.asIdeal.primeCompl ≤
        𝔮.1.asIdeal.primeCompl.comap (MulSemiringAction.toRingEquiv H T h.1⁻¹).toRingHom := by
    intro h s hs hbad
    have h1 : h.1⁻¹ • s ∈ 𝔮.1.asIdeal ↔ s ∈ 𝔮.1.asIdeal :=
      (congrArg (fun z : GaloisFiber (T := T) 𝔭 => s ∈ z.1.asIdeal) h.2).to_iff
    exact hs (h1.mp hbad)
  let actB : I_q →* (B ≃+* B) :=
    { toFun := fun h =>
        RingEquiv.ofRingHom
          (IsLocalization.map B (MulSemiringAction.toRingEquiv H T h.1).toRingHom (hq_stab h))
          (IsLocalization.map B (MulSemiringAction.toRingEquiv H T h.1⁻¹).toRingHom (hq_stab_inv h))
          (by
            apply IsLocalization.ringHom_ext 𝔮.1.asIdeal.primeCompl
            ext t
            simp only [RingHom.comp_apply, RingHom.id_apply]
            rw [IsLocalization.map_eq (hq_stab_inv h), IsLocalization.map_eq (hq_stab h)]
            change algebraMap T B (h.1 • (h.1⁻¹ • t)) = algebraMap T B t
            rw [smul_inv_smul])
          (by
            apply IsLocalization.ringHom_ext 𝔮.1.asIdeal.primeCompl
            ext t
            simp only [RingHom.comp_apply, RingHom.id_apply]
            rw [IsLocalization.map_eq (hq_stab h), IsLocalization.map_eq (hq_stab_inv h)]
            change algebraMap T B (h.1⁻¹ • (h.1 • t)) = algebraMap T B t
            rw [inv_smul_smul])
      map_one' := by
        apply RingEquiv.ext; intro x
        obtain ⟨⟨t, s⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔮.1.asIdeal.primeCompl x
        dsimp only
        change IsLocalization.map B (MulSemiringAction.toRingEquiv H T (1 : H)).toRingHom
            (hq_stab 1) (IsLocalization.mk' B t s) = IsLocalization.mk' B t s
        rw [IsLocalization.map_mk']
        congr 1
        · exact one_smul H t
        · exact Subtype.ext (one_smul H s.1)
      map_mul' := fun h₁ h₂ => by
        apply RingEquiv.ext; intro x
        obtain ⟨⟨t, s⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔮.1.asIdeal.primeCompl x
        dsimp only
        change IsLocalization.map B (MulSemiringAction.toRingEquiv H T (h₁.1 * h₂.1)).toRingHom
            (hq_stab (h₁ * h₂)) (IsLocalization.mk' B t s) =
          IsLocalization.map B (MulSemiringAction.toRingEquiv H T h₁.1).toRingHom (hq_stab h₁)
            (IsLocalization.map B (MulSemiringAction.toRingEquiv H T h₂.1).toRingHom (hq_stab h₂)
              (IsLocalization.mk' B t s))
        rw [IsLocalization.map_mk', IsLocalization.map_mk', IsLocalization.map_mk']
        congr 1
        · exact mul_smul h₁.1 h₂.1 t
        · exact Subtype.ext (mul_smul h₁.1 h₂.1 s.1) }
  let _ : MulSemiringAction I_q B :=
    { smul := fun h b => actB h b
      one_smul := fun b => by change actB 1 b = b; rw [map_one]; rfl
      mul_smul := fun h₁ h₂ b => by change actB (h₁ * h₂) b = actB h₁ (actB h₂ b); rw [map_mul]; rfl
      smul_zero := fun h => map_zero (actB h)
      smul_add := fun h a b => map_add (actB h) a b
      smul_one := fun h => map_one (actB h)
      smul_mul := fun h a b => map_mul (actB h) a b }
  have hactB_T : ∀ (h : I_q) (t : T), h • algebraMap T B t = algebraMap T B (h.1 • t) :=
    fun h t => IsLocalization.map_eq (hq_stab h) t
  have hactB_A : ∀ (h : I_q) (a : A), h • φAB a = φAB a := fun h a => by
    obtain ⟨⟨r, u⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔭.asIdeal.primeCompl a
    dsimp only
    have hmul := IsLocalization.mk'_spec A r u
    have h1 := congrArg (fun x : A => φAB x) hmul
    rw [map_mul] at h1
    have hφ_r : φAB (algebraMap R A r) = algebraMap T B (algebraMap R T r) :=
      IsLocalization.map_eq _ r
    have hφ_u : φAB (algebraMap R A u.1) = algebraMap T B (algebraMap R T u.1) :=
      IsLocalization.map_eq _ u.1
    rw [hφ_r, hφ_u] at h1
    have hfixR : ∀ c : R, h.1 • algebraMap R T c = algebraMap R T c := fun c => by
      rw [Algebra.algebraMap_eq_smul_one, smul_comm, smul_one]
    have hsm := congrArg (fun b : B => h • b) h1
    rw [smul_mul', hactB_T, hactB_T, hfixR, hfixR] at hsm
    have hu_ne : algebraMap T B (algebraMap R T u.1) ≠ 0 := by
      have hu_q : algebraMap R T u.1 ∈ 𝔮.1.asIdeal.primeCompl := fun hmem =>
        u.2 ((congrArg (u.1 ∈ ·) 𝔮.2).mp hmem)
      exact (IsLocalization.map_units B ⟨algebraMap R T u.1, hu_q⟩).ne_zero
    exact mul_right_cancel₀ hu_ne (hsm.trans h1.symm)
  have hB_inj_T : Function.Injective (algebraMap T B) :=
    IsLocalization.injective (M := 𝔮.1.asIdeal.primeCompl) B (fun s hs =>
      mem_nonZeroDivisors_iff_ne_zero.mpr fun h0 => hs (h0 ▸ 𝔮.1.asIdeal.zero_mem))
  have hactB_faith : Function.Injective actB := fun h₁ h₂ heq => by
    apply Subtype.ext
    apply eq_of_smul_eq_smul (α := T)
    intro t
    apply hB_inj_T
    rw [← hactB_T h₁ t, ← hactB_T h₂ t]
    exact congrArg (fun e : B ≃+* B => e (algebraMap T B t)) heq
  have : FaithfulSMul I_q B := ⟨fun {h₁ h₂} heq => hactB_faith (RingEquiv.ext heq)⟩
  let B₀ := fixedSubring I_q B
  have : IsDiscreteValuationRing B₀ := isDiscreteValuationRing_fixedSubring_dvr (B := B) (I := I_q)
  have hactB_k : ∀ (h : I_q) (c : k), h • algebraMap k B c = algebraMap k B c := fun h c => by
    rw [IsScalarTower.algebraMap_apply k T B, hactB_T]
    congr 1
    rw [Algebra.algebraMap_eq_smul_one, smul_comm, smul_one]
  let _ : Algebra k B₀ :=
    { smul := fun c x => ⟨algebraMap k B c * x.1, fun h => by rw [smul_mul', hactB_k h c, x.2 h]⟩
      algebraMap :=
        { toFun := fun c => ⟨algebraMap k B c, fun h => hactB_k h c⟩
          map_one' := Subtype.ext (map_one _)
          map_mul' := fun a b => Subtype.ext (map_mul _ a b)
          map_zero' := Subtype.ext (map_zero _)
          map_add' := fun a b => Subtype.ext (map_add _ a b) }
      commutes' := fun _ _ => Subtype.ext (mul_comm _ _)
      smul_def' := fun _ _ => rfl }
  let _ : Algebra A B₀ :=
    { smul := fun a x => ⟨φAB a * x.1, fun h => by rw [smul_mul', hactB_A h a, x.2 h]⟩
      algebraMap :=
        { toFun := fun a => ⟨φAB a, fun h => hactB_A h a⟩
          map_one' := Subtype.ext (map_one _)
          map_mul' := fun a b => Subtype.ext (map_mul _ a b)
          map_zero' := Subtype.ext (map_zero _)
          map_add' := fun a b => Subtype.ext (map_add _ a b) }
      commutes' := fun _ _ => Subtype.ext (mul_comm _ _)
      smul_def' := fun _ _ => rfl }
  have : IsScalarTower k A B₀ := IsScalarTower.of_algebraMap_eq fun c => Subtype.ext (by
    change algebraMap k B c = φAB (algebraMap k A c)
    rw [IsScalarTower.algebraMap_apply k R A, IsScalarTower.algebraMap_apply k T B,
      IsScalarTower.algebraMap_apply k R T]
    exact (IsLocalization.map_eq _ (algebraMap k R c)).symm)
  have : IsScalarTower k B₀ B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A B₀ B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun c =>
    congrArg Subtype.val (IsScalarTower.algebraMap_apply k A B₀ c)
  have : SMulCommClass I_q B₀ B := ⟨fun h a b => by
    change h • (a.1 * b) = a.1 * (h • b)
    rw [smul_mul', a.2 h]⟩
  have hres_B₀ : Function.Surjective (algebraMap k (IsLocalRing.ResidueField B₀)) := by
    have hloc_B0B : IsLocalHom (algebraMap B₀ B) := ⟨fun x hx => by
      rw [isUnit_iff_dvd_one] at hx ⊢
      obtain ⟨c, hc⟩ := hx
      have hc' : x.1 * c = 1 := hc.symm
      have hx0 : x.1 ≠ 0 := fun h => by simp [h] at hc'
      have hc_inv : ∀ h : I_q, h • c = c := fun h => by
        have h1 := congrArg (fun z : B => h • z) hc'
        rw [smul_one, smul_mul', x.2 h] at h1
        exact mul_left_cancel₀ hx0 (h1.trans hc'.symm)
      exact ⟨⟨c, hc_inv⟩, Subtype.ext hc'.symm⟩⟩
    let mapRes : IsLocalRing.ResidueField B₀ →+* IsLocalRing.ResidueField B :=
      IsLocalRing.ResidueField.map (algebraMap B₀ B)
    intro y
    obtain ⟨c, hc⟩ := hres_q (mapRes y)
    refine ⟨c, RingHom.injective mapRes ?_⟩
    have hcomp : mapRes (algebraMap k (IsLocalRing.ResidueField B₀) c) =
        algebraMap k (IsLocalRing.ResidueField B) c := by
      rw [IsScalarTower.algebraMap_apply k B₀ (IsLocalRing.ResidueField B₀)]
      change IsLocalRing.ResidueField.map (algebraMap B₀ B) (IsLocalRing.residue B₀ (algebraMap k B₀ c)) = _
      rw [IsLocalRing.ResidueField.map_residue]
      rfl
    exact hcomp.trans hc
  -- `T₀ = T^{I_q}` over `R` gives `IsLocalization 𝔮₀.primeCompl B₀` and `Module.Finite B₀ B`.
  let _ : MulSemiringAction I_q T := MulSemiringAction.compHom T I_q.subtype
  let T₀ := fixedSubring I_q T
  let _ : Algebra R T₀ :=
    { smul := fun r x => ⟨algebraMap R T r * x.1, fun h => by
        change h.1 • (algebraMap R T r * x.1) = _
        rw [smul_mul']
        have hfixR : h.1 • algebraMap R T r = algebraMap R T r := by
          rw [Algebra.algebraMap_eq_smul_one, smul_comm, smul_one]
        rw [hfixR]
        exact congrArg (algebraMap R T r * ·) (x.2 h)⟩
      algebraMap :=
        { toFun := fun r => ⟨algebraMap R T r, fun h => by
            change h.1 • algebraMap R T r = algebraMap R T r
            rw [Algebra.algebraMap_eq_smul_one, smul_comm, smul_one]⟩
          map_one' := Subtype.ext (map_one _)
          map_mul' := fun a b => Subtype.ext (map_mul _ a b)
          map_zero' := Subtype.ext (map_zero _)
          map_add' := fun a b => Subtype.ext (map_add _ a b) }
      commutes' := fun _ _ => Subtype.ext (mul_comm _ _)
      smul_def' := fun _ _ => rfl }
  have hFin_RT0 : Module.Finite R T₀ := by
    let subT0 : Submodule R T :=
      { carrier := (T₀ : Set T)
        add_mem' := fun ha hb => T₀.add_mem ha hb
        zero_mem' := T₀.zero_mem
        smul_mem' := fun r t ht h => by
          change h.1 • (r • t) = r • t
          have ht' : h.1 • t = t := ht h
          rw [smul_comm, ht'] }
    have hfin_sub : Module.Finite R subT0 := inferInstance
    let eT0 : T₀ ≃ₗ[R] subT0 :=
      { toFun := fun x => ⟨x.1, x.2⟩
        invFun := fun x => ⟨x.1, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun r x => Subtype.ext (by
          change algebraMap R T r * x.1 = r • x.1
          rw [Algebra.smul_def]) }
    exact Module.Finite.equiv eT0.symm
  let 𝔮₀ : Ideal T₀ := 𝔮.1.asIdeal.comap T₀.subtype
  have h𝔮₀_prime : 𝔮₀.IsPrime := Ideal.comap_isPrime _ _
  let _ : Algebra T₀ B₀ :=
    { smul := fun x y => ⟨algebraMap T B x.1 * y.1, fun h => by
        have hx : h.1 • x.1 = x.1 := x.2 h
        rw [smul_mul', hactB_T h x.1, hx, y.2 h]⟩
      algebraMap :=
        { toFun := fun x => ⟨algebraMap T B x.1, fun h => by
            have hx : h.1 • x.1 = x.1 := x.2 h
            rw [hactB_T h x.1, hx]⟩
          map_one' := Subtype.ext (map_one (algebraMap T B))
          map_mul' := fun a b => Subtype.ext (map_mul (algebraMap T B) a.1 b.1)
          map_zero' := Subtype.ext (map_zero (algebraMap T B))
          map_add' := fun a b => Subtype.ext (map_add (algebraMap T B) a.1 b.1) }
      commutes' := fun _ _ => Subtype.ext (mul_comm _ _)
      smul_def' := fun _ _ => rfl }
  let _ : Algebra R B₀ := ((algebraMap A B₀).comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A B₀ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower R T₀ B₀ := IsScalarTower.of_algebraMap_eq fun r => Subtype.ext (by
    change φAB (algebraMap R A r) = algebraMap T B (algebraMap R T r)
    exact IsLocalization.map_eq _ r)
  have hLoc_T0B0 : IsLocalization 𝔮₀.primeCompl B₀ := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨s, hs⟩
      have hsB : IsUnit (algebraMap T B s.1) :=
        IsLocalization.map_units (M := 𝔮.1.asIdeal.primeCompl) B ⟨s.1, hs⟩
      obtain ⟨u, hu⟩ := hsB.exists_right_inv
      have hs0 : algebraMap T B s.1 ≠ 0 := hsB.ne_zero
      have hu_inv : ∀ h : I_q, h • u = u := fun h => by
        have h1 := congrArg (fun z : B => h • z) hu
        have hs' : h.1 • s.1 = s.1 := s.2 h
        rw [smul_mul', smul_one, hactB_T h s.1, hs'] at h1
        exact mul_left_cancel₀ hs0 (h1.trans hu.symm)
      exact isUnit_iff_exists_inv.mpr ⟨⟨u, hu_inv⟩, Subtype.ext hu⟩
    · intro b
      obtain ⟨⟨a, u⟩, hau⟩ := IsLocalization.surj 𝔮.1.asIdeal.primeCompl b.1
      dsimp only at hau
      let rest : T := ∏ h ∈ (Finset.univ : Finset I_q).erase 1, h.1 • u.1
      let N : T := ∏ h : I_q, h.1 • u.1
      have hN_split : N = u.1 * rest := by
        have h1 := (Finset.mul_prod_erase Finset.univ (fun h : I_q => h.1 • u.1) (Finset.mem_univ 1)).symm
        simpa [N, rest] using h1
      have hN_inv : ∀ g : I_q, g.1 • N = N := fun g => by
        change g.1 • (∏ h : I_q, h.1 • u.1) = ∏ h : I_q, h.1 • u.1
        rw [mulSemiringAction_smul_prod]
        refine Fintype.prod_equiv (Equiv.mulLeft g) _ _ fun h => by simp [mul_smul]
      have hN_not_q : N ∉ 𝔮.1.asIdeal := by
        intro hbad
        have hP : 𝔮.1.asIdeal.IsPrime := 𝔮.1.isPrime
        obtain ⟨h, _, hh⟩ := hP.prod_mem_iff.mp hbad
        exact hq_stab h u.2 hh
      let N₀ : T₀ := ⟨N, hN_inv⟩
      let num : T := a * rest
      have hnum_eq : b.1 * algebraMap T B N = algebraMap T B num := by
        rw [hN_split, map_mul, ← mul_assoc, hau, ← map_mul]
      have hnum_inv : ∀ g : I_q, g.1 • num = num := fun g => by
        apply hB_inj_T
        rw [← hactB_T g num, ← hnum_eq, smul_mul', b.2 g, hactB_T g N, hN_inv g]
      exact ⟨⟨⟨num, hnum_inv⟩, ⟨N₀, hN_not_q⟩⟩, Subtype.ext hnum_eq⟩
    · intro x y hxy
      exact ⟨1, by
        simp only [OneMemClass.coe_one, one_mul]
        exact Subtype.ext (hB_inj_T (congrArg Subtype.val hxy))⟩
  have : Algebra.FiniteType R T₀ := inferInstance
  have : Algebra.EssFiniteType R T₀ := inferInstance
  have : Algebra.EssFiniteType T₀ B₀ := Algebra.EssFiniteType.of_isLocalization B₀ 𝔮₀.primeCompl
  have : Algebra.EssFiniteType R B₀ := Algebra.EssFiniteType.comp R T₀ B₀
  have : Algebra.EssFiniteType A B₀ := Algebra.EssFiniteType.of_comp R A B₀
  have : Module.Finite B₀ Ω[B₀⁄A] := inferInstance
  have hFin_B0B : Module.Finite B₀ B := by
    obtain ⟨s, hs⟩ := Module.finite_def.mp (inferInstance : Module.Finite R T)
    rw [Module.finite_def]
    refine ⟨s.image (algebraMap T B), ?_⟩
    rw [eq_top_iff]
    intro b _
    obtain ⟨⟨a, u⟩, hau⟩ := IsLocalization.surj 𝔮.1.asIdeal.primeCompl b
    dsimp only at hau
    let rest : T := ∏ h ∈ (Finset.univ : Finset I_q).erase 1, h.1 • u.1
    let N : T := ∏ h : I_q, h.1 • u.1
    have hN_split : N = u.1 * rest := by
      have h1 := (Finset.mul_prod_erase Finset.univ (fun h : I_q => h.1 • u.1) (Finset.mem_univ 1)).symm
      simpa [N, rest] using h1
    have hN_inv : ∀ g : I_q, g.1 • N = N := fun g => by
      change g.1 • (∏ h : I_q, h.1 • u.1) = ∏ h : I_q, h.1 • u.1
      rw [mulSemiringAction_smul_prod]
      refine Fintype.prod_equiv (Equiv.mulLeft g) _ _ fun h => by simp [mul_smul]
    have hN_not_q : N ∉ 𝔮.1.asIdeal := by
      intro hbad
      have hP : 𝔮.1.asIdeal.IsPrime := 𝔮.1.isPrime
      obtain ⟨h, _, hh⟩ := hP.prod_mem_iff.mp hbad
      exact hq_stab h u.2 hh
    let N₀ : T₀ := ⟨N, hN_inv⟩
    have hNu : IsUnit (algebraMap T₀ B₀ N₀) :=
      IsLocalization.map_units (M := 𝔮₀.primeCompl) B₀ ⟨N₀, hN_not_q⟩
    have hb_eq : b = ((hNu.unit⁻¹ : B₀ˣ) : B₀) • algebraMap T B (a * rest) := by
      rw [Algebra.smul_def]
      have hmul : algebraMap T B N * b = algebraMap T B (a * rest) := by
        rw [mul_comm, hN_split, map_mul, ← mul_assoc, hau, ← map_mul]
      have hinv_eq : algebraMap B₀ B ((hNu.unit⁻¹ : B₀ˣ) : B₀) * algebraMap T B N = 1 := by
        change algebraMap B₀ B ((hNu.unit⁻¹ : B₀ˣ) : B₀) * algebraMap B₀ B (algebraMap T₀ B₀ N₀) = 1
        rw [← map_mul]
        have : ((hNu.unit⁻¹ : B₀ˣ) : B₀) * algebraMap T₀ B₀ N₀ = 1 := by
          simp
        rw [this, map_one]
      calc b = 1 * b := (one_mul b).symm
        _ = (algebraMap B₀ B ((hNu.unit⁻¹ : B₀ˣ) : B₀) * algebraMap T B N) * b := by rw [hinv_eq]
        _ = algebraMap B₀ B ((hNu.unit⁻¹ : B₀ˣ) : B₀) * (algebraMap T B N * b) := by ring
        _ = algebraMap B₀ B ((hNu.unit⁻¹ : B₀ˣ) : B₀) * algebraMap T B (a * rest) := by rw [hmul]
    rw [hb_eq]
    refine Submodule.smul_mem (Submodule.span B₀ ((s.image (algebraMap T B) : Finset B) : Set B))
      ((hNu.unit⁻¹ : B₀ˣ) : B₀) ?_
    have ht : a * rest ∈ Submodule.span R (s : Set T) := by rw [hs]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ht
    · intro x hx
      exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
    · rw [map_zero]; exact zero_mem _
    · intro x y _ _ hx hy; rw [map_add]; exact add_mem hx hy
    · intro r x _ hx
      have hsm : algebraMap T B (r • x) = algebraMap R B₀ r • algebraMap T B x := by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul]
        congr 1
        change algebraMap T B (algebraMap R T r) = φAB (algebraMap R A r)
        exact (IsLocalization.map_eq _ r).symm
      rw [hsm]
      exact Submodule.smul_mem (Submodule.span B₀ ((s.image (algebraMap T B) : Finset B) : Set B))
        (algebraMap R B₀ r) hx
  -- Use `galois_free_rank_eq_card` on `(B₀, B, I_q)` to get `Irreducible (algebraMap A B₀ ϖ_p)`!
  obtain ⟨eB_free⟩ := galois_free_rank_eq_card (A := B₀) (S := B) (H := I_q) Subtype.val_injective
    (fun b hb => ⟨⟨b, hb⟩, rfl⟩)
  obtain ⟨ϖ_p, hϖ_p⟩ := IsDiscreteValuationRing.exists_irreducible A
  have hram_p : IsDiscreteValuationRing.addVal B (algebraMap B₀ B (algebraMap A B₀ ϖ_p)) =
      (Fintype.card I_q : ℕ∞) := hram ϖ_p hϖ_p
  obtain ⟨ϖ₀, hϖ₀⟩ := IsDiscreteValuationRing.exists_irreducible B₀
  have hfr_q0 : Module.finrank k (B ⧸ Ideal.span ({algebraMap B₀ B ϖ₀} : Set B)) = Fintype.card I_q :=
    finrank_quotient_span_of_free_over_dvr hres_B₀ hϖ₀ eB_free
  have hϖ₀_B_ne : algebraMap B₀ B ϖ₀ ≠ 0 := fun h0 => hϖ₀.ne_zero (Subtype.ext h0)
  have hval_ϖ₀ : (IsDiscreteValuationRing.addVal B (algebraMap B₀ B ϖ₀)).toNat = Fintype.card I_q := by
    rw [← dvr_finrank_quotient_span_eq_addVal hres_q hϖ₀_B_ne, hfr_q0]
  have hval_ϖ₀_enat : IsDiscreteValuationRing.addVal B (algebraMap B₀ B ϖ₀) = (Fintype.card I_q : ℕ∞) := by
    have hnt : IsDiscreteValuationRing.addVal B (algebraMap B₀ B ϖ₀) ≠ ⊤ := fun h =>
      hϖ₀_B_ne (IsDiscreteValuationRing.addVal_eq_top_iff.mp h)
    rw [← ENat.natCast_toNat hnt, hval_ϖ₀]
  have hϖ_p_B0_ne : algebraMap A B₀ ϖ_p ≠ 0 := fun h0 => by
    have h1 : algebraMap B₀ B (algebraMap A B₀ ϖ_p) = 0 := by rw [h0, map_zero]
    rw [h1, IsDiscreteValuationRing.addVal_zero] at hram_p
    exact ENat.top_ne_natCast (Fintype.card I_q) hram_p
  obtain ⟨m_p, u_p, hu_p⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hϖ_p_B0_ne hϖ₀
  have hm_eq : m_p = 1 := by
    have hval := congrArg (fun z : B₀ => IsDiscreteValuationRing.addVal B (algebraMap B₀ B z)) hu_p
    have hup_val : IsDiscreteValuationRing.addVal B (algebraMap B₀ B u_p) = 0 := by
      simpa using IsDiscreteValuationRing.addVal_eq_zero_of_unit (u_p.isUnit.map (algebraMap B₀ B)).unit
    rw [hram_p, map_mul, map_pow, IsDiscreteValuationRing.addVal_mul, hup_val,
      zero_add, IsDiscreteValuationRing.addVal_pow, hval_ϖ₀_enat, nsmul_eq_mul, ← Nat.cast_mul] at hval
    have hnat : Fintype.card I_q = m_p * Fintype.card I_q := Nat.cast_injective hval
    have hpos : 0 < Fintype.card I_q := Fintype.card_pos
    have hmul1 : 1 * Fintype.card I_q = m_p * Fintype.card I_q := by rwa [one_mul]
    exact (Nat.eq_of_mul_eq_mul_right hpos hmul1).symm
  have hϖ_p_irr : Irreducible (algebraMap A B₀ ϖ_p) := by
    rw [hu_p, hm_eq, pow_one]
    exact (Associated.irreducible_iff ⟨u_p, mul_comm _ _⟩).mp hϖ₀
  let actB₀ : I_q →* (B ≃ₐ[B₀] B) :=
    { toFun := fun h => AlgEquiv.ofRingEquiv (R := B₀) (f := actB h) (fun x => x.2 h)
      map_one' := by apply AlgEquiv.ext; intro b; change actB 1 b = b; rw [map_one]; rfl
      map_mul' := fun h₁ h₂ => by
        apply AlgEquiv.ext; intro b; change actB (h₁ * h₂) b = actB h₁ (actB h₂ b); rw [map_mul]; rfl }
  have hfaithB₀ : Function.Injective actB₀ := fun h₁ h₂ heq =>
    hactB_faith (RingEquiv.ext fun b => congrArg (fun e : B ≃ₐ[B₀] B => e b) heq)
  have hdiff := dvr_hilbert_different_formula (k := k) (A := A) (B₀ := B₀) (B := B)
    hres_q hres_B₀ hϖ_p_irr actB₀ hfaithB₀ Subtype.val_injective
    (fun b hb => ⟨⟨b, hb⟩, rfl⟩) hram_p
  refine hdiff.trans (Finset.sum_congr rfl fun h _ => ?_)
  congr 1

/-- **Pure-algebra Galois fiber structure theorem** (combining `galois_ring_fiber_flat_and_ram`
and `galois_ring_fiber_different`). -/
theorem galois_ring_fiber_structure
    {k R T : Type u} [Field k]
    [CommRing R] [IsDomain R] [IsNoetherianRing R] [Algebra k R]
    [CommRing T] [IsDomain T] [Algebra k T] [Algebra R T] [IsScalarTower k R T]
    [Module.Finite R T] (hinj : Function.Injective (algebraMap R T))
    {H : Type*} [Group H] [Fintype H]
    [MulSemiringAction H T] [SMulCommClass H R T] [SMulCommClass H k T] [FaithfulSMul H T]
    (hfix : ∀ t : T, (∀ h : H, h • t = t) → ∃ r : R, algebraMap R T r = t)
    (𝔭 : PrimeSpectrum R) [𝔭.asIdeal.IsMaximal]
    [IsDiscreteValuationRing (Localization.AtPrime 𝔭.asIdeal)]
    (hres_p : Function.Surjective (algebraMap k (IsLocalRing.ResidueField (Localization.AtPrime 𝔭.asIdeal))))
    (hDVR_q : ∀ 𝔮 : PrimeSpectrum T, 𝔮.asIdeal.comap (algebraMap R T) = 𝔭.asIdeal →
      IsDiscreteValuationRing (Localization.AtPrime 𝔮.asIdeal))
    (hres_q : ∀ 𝔮 : PrimeSpectrum T, 𝔮.asIdeal.comap (algebraMap R T) = 𝔭.asIdeal →
      Function.Surjective (algebraMap k (IsLocalRing.ResidueField (Localization.AtPrime 𝔮.asIdeal)))) :
    Nonempty (GaloisFiber (T := T) 𝔭) ∧
    Finite (GaloisFiber (T := T) 𝔭) ∧
    (∀ 𝔮₁ 𝔮₂ : GaloisFiber (T := T) 𝔭, ∃ h : H, galoisFiberAct h 𝔮₁ = 𝔮₂) ∧
    (∀ 𝔮 : GaloisFiber (T := T) 𝔭,
      letI : Algebra (Localization.AtPrime 𝔭.asIdeal) (Localization.AtPrime 𝔮.1.asIdeal) :=
        (galoisFiberLocMap 𝔮).toAlgebra
      letI : IsDiscreteValuationRing (Localization.AtPrime 𝔮.1.asIdeal) := hDVR_q 𝔮.1 𝔮.2
      letI : Fintype (galoisFiberStab (H := H) 𝔮) := Fintype.ofFinite _
      Module.Flat (Localization.AtPrime 𝔭.asIdeal) (Localization.AtPrime 𝔮.1.asIdeal) ∧
      (∀ ϖ_p : Localization.AtPrime 𝔭.asIdeal, Irreducible ϖ_p →
        IsDiscreteValuationRing.addVal (Localization.AtPrime 𝔮.1.asIdeal)
          (galoisFiberLocMap 𝔮 ϖ_p) = (Fintype.card (galoisFiberStab (H := H) 𝔮) : ℕ∞)) ∧
      ((Module.length (Localization.AtPrime 𝔮.1.asIdeal)
          Ω[Localization.AtPrime 𝔮.1.asIdeal⁄Localization.AtPrime 𝔭.asIdeal]).toNat =
        letI := Classical.decEq (galoisFiberStab (H := H) 𝔮)
        ∑ h ∈ Finset.univ.filter (fun h : galoisFiberStab (H := H) 𝔮 => h ≠ 1),
          dvrFixedPointMult (galoisFiberActLoc (k := k) (H := H) 𝔮 h))) := by
  obtain ⟨hNe, hFin, hTr, hFR⟩ :=
    galois_ring_fiber_flat_and_ram hinj hfix 𝔭 hres_p hDVR_q hres_q
  refine ⟨hNe, hFin, hTr, fun 𝔮 => ?_⟩
  have : IsDiscreteValuationRing (Localization.AtPrime 𝔮.1.asIdeal) := hDVR_q 𝔮.1 𝔮.2
  obtain ⟨hFl, hRm⟩ := hFR 𝔮
  exact ⟨hFl, hRm, galois_ring_fiber_different 𝔭 𝔮 (hres_q 𝔮.1 𝔮.2) hRm⟩

end GaloisLocalAlgebra

/-! ### Part B.2: Geometric Galois Fiber Structure, Divisor Pushforward, and `dim H¹(C)^H = 2 g(C/H)` -/

section GaloisGeometryAndInvariants

universe u

open CategoryTheory AlgebraicGeometry

/-- A ring isomorphic to a discrete valuation ring is a discrete valuation ring. -/
private lemma isDiscreteValuationRing_of_ringEquiv
    {R S : Type u} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    [IsDiscreteValuationRing S] (e : S ≃+* R) :
    IsDiscreteValuationRing R := by
  have : IsPrincipalIdealRing R := IsPrincipalIdealRing.of_surjective e.toRingHom e.surjective
  have : IsLocalRing R := IsLocalRing.of_surjective' e.toRingHom e.surjective
  refine ⟨?_⟩
  intro hbot
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible S
  have hmem : e π ∈ IsLocalRing.maximalIdeal R := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    exact hπ.not_isUnit (by simpa using hu.map e.symm.toRingHom)
  rw [hbot, Ideal.mem_bot] at hmem
  exact hπ.ne_zero (e.injective (hmem.trans (map_zero e).symm))

/-- An additive equivalence that is semilinear over a ring isomorphism preserves `Module.length`. -/
private lemma module_length_eq_of_semilinearEquiv
    {R₁ R₂ : Type u} [CommRing R₁] [CommRing R₂]
    {M₁ M₂ : Type u} [AddCommGroup M₁] [Module R₁ M₁] [AddCommGroup M₂] [Module R₂ M₂]
    (σ : R₁ ≃+* R₂) (e : M₁ ≃+ M₂) (he : ∀ (r : R₁) (m : M₁), e (r • m) = σ r • e m) :
    Module.length R₁ M₁ = Module.length R₂ M₂ := by
  have he_symm : ∀ (r : R₂) (m : M₂), e.symm (r • m) = σ.symm r • e.symm m := fun r m => by
    apply e.injective
    rw [e.apply_symm_apply, he, σ.apply_symm_apply, e.apply_symm_apply]
  let mapSub : Submodule R₁ M₁ → Submodule R₂ M₂ := fun N =>
    { carrier := e '' (N : Set M₁)
      add_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨x + y, N.add_mem hx hy, map_add e x y⟩
      zero_mem' := ⟨0, N.zero_mem, map_zero e⟩
      smul_mem' := by
        rintro r _ ⟨x, hx, rfl⟩
        exact ⟨σ.symm r • x, N.smul_mem (σ.symm r) hx, by rw [he, σ.apply_symm_apply]⟩ }
  let invSub : Submodule R₂ M₂ → Submodule R₁ M₁ := fun P =>
    { carrier := e.symm '' (P : Set M₂)
      add_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨x + y, P.add_mem hx hy, map_add e.symm x y⟩
      zero_mem' := ⟨0, P.zero_mem, map_zero e.symm⟩
      smul_mem' := by
        rintro r _ ⟨x, hx, rfl⟩
        exact ⟨σ r • x, P.smul_mem (σ r) hx, by rw [he_symm, σ.symm_apply_apply]⟩ }
  let isoSub : Submodule R₁ M₁ ≃o Submodule R₂ M₂ :=
    { toFun := mapSub
      invFun := invSub
      left_inv := fun N => by
        ext x
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          simpa using hy
        · intro hx
          exact ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
      right_inv := fun P => by
        ext y
        constructor
        · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
          simpa using hz
        · intro hy
          exact ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩
      map_rel_iff' := fun {N₁ N₂} => by
        constructor
        · intro h x hx
          rcases h ⟨x, hx, rfl⟩ with ⟨y, hy, hexy⟩
          exact (e.injective hexy) ▸ hy
        · intro h
          rintro _ ⟨x, hx, rfl⟩
          exact ⟨x, h hx, rfl⟩ }
  apply WithBot.coe_injective
  rw [Module.coe_length, Module.coe_length]
  exact Order.krullDim_eq_of_orderIso isoSub

/-- Transporting Kähler differentials across commuting ring isomorphisms preserves `Module.length`. -/
private lemma kaehlerDifferential_length_congr
    {A₁ A₂ B₁ B₂ : Type u} [CommRing A₁] [CommRing A₂] [CommRing B₁] [CommRing B₂]
    [Algebra A₁ B₁] [Algebra A₂ B₂]
    (eA : A₁ ≃+* A₂) (eB : B₁ ≃+* B₂)
    (hcomm : ∀ a : A₁, eB (algebraMap A₁ B₁ a) = algebraMap A₂ B₂ (eA a)) :
    Module.length B₁ Ω[B₁⁄A₁] = Module.length B₂ Ω[B₂⁄A₂] := by
  let _ : Algebra A₁ A₂ := eA.toRingHom.toAlgebra
  let _ : Algebra B₁ B₂ := eB.toRingHom.toAlgebra
  let _ : Algebra A₁ B₂ := (eB.toRingHom.comp (algebraMap A₁ B₁)).toAlgebra
  have : IsScalarTower A₁ A₂ B₂ := IsScalarTower.of_algebraMap_eq fun a => hcomm a
  have : IsScalarTower A₁ B₁ B₂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : Module B₁ Ω[B₂⁄A₂] := Module.compHom Ω[B₂⁄A₂] eB.toRingHom
  have : IsScalarTower B₁ B₂ Ω[B₂⁄A₂] := ⟨fun b₁ b₂ ω => by
    change (eB b₁ * b₂) • ω = eB b₁ • (b₂ • ω)
    rw [mul_smul]⟩
  let f : Ω[B₁⁄A₁] →ₗ[B₁] Ω[B₂⁄A₂] := KaehlerDifferential.map A₁ A₂ B₁ B₂
  let _ : Algebra A₂ A₁ := eA.symm.toRingHom.toAlgebra
  let _ : Algebra B₂ B₁ := eB.symm.toRingHom.toAlgebra
  let _ : Algebra A₂ B₁ := (eB.symm.toRingHom.comp (algebraMap A₂ B₂)).toAlgebra
  have hcomm_symm : ∀ a : A₂, eB.symm (algebraMap A₂ B₂ a) = algebraMap A₁ B₁ (eA.symm a) :=
    fun a => by
      apply eB.injective
      rw [eB.apply_symm_apply, hcomm, eA.apply_symm_apply]
  have : IsScalarTower A₂ A₁ B₁ := IsScalarTower.of_algebraMap_eq fun a => hcomm_symm a
  have : IsScalarTower A₂ B₂ B₁ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : Module B₂ Ω[B₁⁄A₁] := Module.compHom Ω[B₁⁄A₁] eB.symm.toRingHom
  have : IsScalarTower B₂ B₁ Ω[B₁⁄A₁] := ⟨fun b₂ b₁ ω => by
    change (eB.symm b₂ * b₁) • ω = eB.symm b₂ • (b₁ • ω)
    rw [mul_smul]⟩
  let g : Ω[B₂⁄A₂] →ₗ[B₂] Ω[B₁⁄A₁] := KaehlerDifferential.map A₂ A₁ B₂ B₁
  have hf_smul : ∀ (b : B₁) (x : Ω[B₁⁄A₁]), f (b • x) = eB b • f x := fun b x => f.map_smul b x
  have hg_smul : ∀ (b : B₂) (y : Ω[B₂⁄A₂]), g (b • y) = eB.symm b • g y := fun b y => g.map_smul b y
  have hgf : ∀ x : Ω[B₁⁄A₁], g (f x) = x := by
    intro x
    have hx : x ∈ Submodule.span B₁ (Set.range (KaehlerDifferential.D A₁ B₁)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨b, rfl⟩
      have hfD : f (KaehlerDifferential.D A₁ B₁ b) = KaehlerDifferential.D A₂ B₂ (eB b) :=
        KaehlerDifferential.map_D A₁ A₂ B₁ B₂ b
      have hgD : g (KaehlerDifferential.D A₂ B₂ (eB b)) = KaehlerDifferential.D A₁ B₁ (eB.symm (eB b)) :=
        KaehlerDifferential.map_D A₂ A₁ B₂ B₁ (eB b)
      rw [hfD, hgD, eB.symm_apply_apply]
    · rw [map_zero, map_zero]
    · intro x y _ _ hx hy; rw [map_add, map_add, hx, hy]
    · intro b x _ hx; rw [hf_smul, hg_smul, eB.symm_apply_apply, hx]
  have hfg : ∀ y : Ω[B₂⁄A₂], f (g y) = y := by
    intro y
    have hy : y ∈ Submodule.span B₂ (Set.range (KaehlerDifferential.D A₂ B₂)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨b, rfl⟩
      have hgD : g (KaehlerDifferential.D A₂ B₂ b) = KaehlerDifferential.D A₁ B₁ (eB.symm b) :=
        KaehlerDifferential.map_D A₂ A₁ B₂ B₁ b
      have hfD : f (KaehlerDifferential.D A₁ B₁ (eB.symm b)) = KaehlerDifferential.D A₂ B₂ (eB (eB.symm b)) :=
        KaehlerDifferential.map_D A₁ A₂ B₁ B₂ (eB.symm b)
      rw [hgD, hfD, eB.apply_symm_apply]
    · rw [map_zero, map_zero]
    · intro x y _ _ hx hy; rw [map_add, map_add, hx, hy]
    · intro b y _ hy; rw [hg_smul, hf_smul, eB.apply_symm_apply, hy]
  let eAdd : Ω[B₁⁄A₁] ≃+ Ω[B₂⁄A₂] :=
    { toFun := f
      invFun := g
      left_inv := hgf
      right_inv := hfg
      map_add' := f.map_add }
  exact module_length_eq_of_semilinearEquiv eB eAdd hf_smul

/-- `dvrFixedPointMult` is invariant under conjugation by a `k`-algebra isomorphism `B₁ ≃ₐ[k] B₂`. -/
private lemma dvrFixedPointMult_congr
    {k B₁ B₂ : Type u} [Field k]
    [CommRing B₁] [IsDomain B₁] [IsDiscreteValuationRing B₁] [Algebra k B₁]
    [CommRing B₂] [IsDomain B₂] [IsDiscreteValuationRing B₂] [Algebra k B₂]
    (hres₁ : Function.Surjective (algebraMap k (IsLocalRing.ResidueField B₁)))
    (hres₂ : Function.Surjective (algebraMap k (IsLocalRing.ResidueField B₂)))
    (e : B₁ ≃ₐ[k] B₂) (σ₁ : B₁ ≃ₐ[k] B₁) (σ₂ : B₂ ≃ₐ[k] B₂)
    (hcomm : ∀ b : B₁, e (σ₁ b) = σ₂ (e b)) :
    dvrFixedPointMult σ₁ = dvrFixedPointMult σ₂ := by
  obtain ⟨π₁, hπ₁⟩ := IsDiscreteValuationRing.exists_irreducible B₁
  have hπ₂ : Irreducible (e π₁) := by
    refine ⟨fun hu => hπ₁.not_isUnit (by simpa using hu.map e.symm.toRingHom), fun a b hab => ?_⟩
    have h0 : π₁ = e.symm a * e.symm b := by
      apply e.injective
      rw [map_mul, e.apply_symm_apply, e.apply_symm_apply, hab]
    rcases hπ₁.isUnit_or_isUnit h0 with ha | hb
    · left; simpa using ha.map e.toRingHom
    · right; simpa using hb.map e.toRingHom
  rw [dvrFixedPointMult_eq_addVal_toNat hres₁ σ₁ hπ₁,
    dvrFixedPointMult_eq_addVal_toNat hres₂ σ₂ hπ₂]
  congr 1
  rw [← hcomm π₁, ← map_sub]
  by_cases h0 : σ₁ π₁ - π₁ = 0
  · rw [h0, map_zero e, IsDiscreteValuationRing.addVal_zero, IsDiscreteValuationRing.addVal_zero]
  · obtain ⟨m, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h0 hπ₁
    have hu_val : IsDiscreteValuationRing.addVal B₂ (e u) = 0 := by
      simpa using IsDiscreteValuationRing.addVal_eq_zero_of_unit (u.isUnit.map e.toRingHom).unit
    rw [hu, map_mul e, map_pow e, IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_mul,
      IsDiscreteValuationRing.addVal_eq_zero_of_unit u, hu_val, zero_add, zero_add,
      hπ₁.addVal_pow, hπ₂.addVal_pow]

/-- For ANY finite dominant morphism `π : C ⟶ X` of smooth proper curves over `k` with Galois group
`H` (`eL : X.functionField ≃+* FixedPoints.subfield H C.functionField` intertwining
`functionFieldMap π`), we have `degreeOver π = Fintype.card H` and `π` is generically étale
(`relativeDifferentialsMap ≠ 0`). -/
theorem galois_degreeOver_and_genericallyEtale
    {k : Type u} [Field k] [IsAlgClosed k] {C X : Scheme.{u}}
    (g : C ⟶ Spec (.of k)) (gX : X ⟶ Spec (.of k))
    [IsCurve k g] [Smooth g] [IsProper g]
    [IsCurve k gX] [Smooth gX] [IsProper gX]
    (π : C ⟶ X) [IsDominant π] (hπ : π ≫ gX = g)
    {H : Type*} [Group H] [Fintype H] (act : CurveAutAction g H)
    (heL : letI : MulSemiringAction H C.functionField := act.fieldMulSemiringAction
      ∃ eL : X.functionField ≃+* FixedPoints.subfield H C.functionField,
        ∀ z : X.functionField,
          ((eL z : FixedPoints.subfield H C.functionField) : C.functionField) =
            (Scheme.Hom.functionFieldMap π).hom z) :
    (letI := locallyOfFiniteType_of_isCurve_comp k g gX π hπ
     degreeOver π = Fintype.card H) ∧
    (Scheme.Hom.relativeDifferentialsMap π gX g (𝟙 (Spec (.of k)))
      (by simpa using hπ) ≠ 0) := by
  let _ := locallyOfFiniteType_of_isCurve_comp k g gX π hπ
  let _ : MulSemiringAction H C.functionField := act.fieldMulSemiringAction
  obtain ⟨eL, hff⟩ := heL
  have : FaithfulSMul H C.functionField := ⟨fun {h₁ h₂} h => by
    let _ := Stacks.Zeta.ffAlg g
    apply act.actField_injective
    apply AlgEquiv.ext
    intro z
    exact h z⟩
  let _ : Algebra X.functionField C.functionField := (Scheme.Hom.functionFieldMap π).hom.toAlgebra
  have hdom_eq : algebraMap X.functionField C.functionField = dominantFunctionFieldMap π :=
    (dominantFunctionFieldMap_eq_functionFieldMap π).symm
  have hdeg : degreeOver π = Fintype.card H := by
    rw [degreeOver_eq_finrank π hdom_eq,
      finrank_eq_of_ringEquiv eL (fun z => (hff z).symm),
      FixedPoints.finrank_eq_card H C.functionField]
  have hdiff_ne : Scheme.Hom.relativeDifferentialsMap π gX g (𝟙 (Spec (.of k)))
      (by simpa using hπ) ≠ 0 := by
    refine ((genericallyEtale_tfae g gX π hπ).out 1 5).mpr ?_
    let _ : Algebra (X.residueField (π (genericPoint C))) (C.residueField (genericPoint C)) :=
      (π.residueFieldMap (genericPoint C)).hom.toAlgebra
    have hgen : π (genericPoint C) = genericPoint X := map_genericPoint_of_isDominant π
    let eResC : C.functionField ≃+* C.residueField (genericPoint C) :=
      RingEquiv.ofBijective (C.residue (genericPoint C)).hom
        ⟨RingHom.injective (C.residue (genericPoint C)).hom, C.residue_surjective _⟩
    let eStalkX : X.functionField ≃+* X.presheaf.stalk (π (genericPoint C)) :=
      (X.presheaf.stalkCongr (Inseparable.of_eq hgen.symm)).commRingCatIsoToRingEquiv
    have hinj_resX : Function.Injective (X.residue (π (genericPoint C))).hom := by
      have h1 : ∀ {x₀ : X} (h : x₀ = genericPoint X), Function.Injective (X.residue x₀).hom := by
        rintro x₀ rfl
        exact RingHom.injective (X.residue (genericPoint X)).hom
      exact h1 hgen
    let eResX : X.presheaf.stalk (π (genericPoint C)) ≃+* X.residueField (π (genericPoint C)) :=
      RingEquiv.ofBijective (X.residue (π (genericPoint C))).hom
        ⟨hinj_resX, X.residue_surjective _⟩
    let e1 : FixedPoints.subfield H C.functionField ≃+* X.residueField (π (genericPoint C)) :=
      eL.symm.trans (eStalkX.trans eResX)
    have hcomm_res : (algebraMap (X.residueField (π (genericPoint C)))
          (C.residueField (genericPoint C))).comp e1.toRingHom =
        eResC.toRingHom.comp (algebraMap (FixedPoints.subfield H C.functionField) C.functionField) := by
      ext z
      change (π.residueFieldMap (genericPoint C)).hom
          ((X.residue (π (genericPoint C))).hom
            ((X.presheaf.stalkCongr (Inseparable.of_eq hgen.symm)).hom (eL.symm z))) =
        (C.residue (genericPoint C)).hom (z : C.functionField)
      have hres := Scheme.residue_residueFieldMap π (genericPoint C)
      have hres_app := congrArg (fun m => m ((X.presheaf.stalkCongr (Inseparable.of_eq hgen.symm)).hom
        (eL.symm z))) hres
      change (π.residueFieldMap (genericPoint C)).hom
          ((X.residue (π (genericPoint C))).hom
            ((X.presheaf.stalkCongr (Inseparable.of_eq hgen.symm)).hom (eL.symm z))) =
        (C.residue (genericPoint C)).hom
          ((π.stalkMap (genericPoint C)).hom
            ((X.presheaf.stalkCongr (Inseparable.of_eq hgen.symm)).hom (eL.symm z))) at hres_app
      rw [hres_app]
      congr 1
      have hffz := hff (eL.symm z)
      rw [eL.apply_symm_apply] at hffz
      exact hffz.symm
    have : Algebra.IsSeparable (FixedPoints.subfield H C.functionField) C.functionField :=
      FixedPoints.isSeparable H C.functionField
    obtain ⟨hfin_res, hsepExt⟩ := finite_and_separableExtension_of_ringEquiv e1 eResC hcomm_res
    exact ⟨inferInstance, hfin_res, hsepExt⟩
  exact ⟨hdeg, hdiff_ne⟩

set_option maxHeartbeats 800000 in
/-- **Geometric Galois fiber structure theorem for smooth proper curves**:
Let `π : C ⟶ X` be a finite dominant Galois morphism of smooth proper curves over an algebraically
closed field `k` with finite Galois group `H` (`act : CurveAutAction g H`). Then:
1. `π` is flat (`Flat π`);
2. For every closed point `x` of `X`, the fiber `{y : ClosedPoint C // π.base y.1 = x.1}` is
   nonempty, finite, and `H` acts transitively on it;
3. For every closed point `y` of `C`, `π.base y.1` is closed, the ramification index of `π` at `y`
   equals `Nat.card (act.stabilizer y)`, and the stalk length of the Kähler different
   `Stacks.Discriminant.kaehlerDifferent π` at `y` equals
   `∑_{h ∈ act.stabilizer y \ {1}} curveFixedPointMult ... y`. -/
theorem galois_fiber_structure
    {k : Type u} [Field k] [IsAlgClosed k] {C X : Scheme.{u}}
    (g : C ⟶ Spec (.of k)) (gX : X ⟶ Spec (.of k))
    [IsCurve k g] [Smooth g] [IsProper g]
    [IsCurve k gX] [Smooth gX] [IsProper gX]
    (π : C ⟶ X) [IsDominant π] [IsFinite π] (hπ : π ≫ gX = g)
    {H : Type*} [Group H] [Fintype H] (act : CurveAutAction g H)
    (hinv : ∀ h : H, (act.iso h).hom ≫ π = π)
    (heL : letI : MulSemiringAction H C.functionField := act.fieldMulSemiringAction
      ∃ eL : X.functionField ≃+* FixedPoints.subfield H C.functionField,
        ∀ z : X.functionField,
          ((eL z : FixedPoints.subfield H C.functionField) : C.functionField) =
            (Scheme.Hom.functionFieldMap π).hom z) :
    Flat π ∧
    (∀ x : Stacks.Zeta.ClosedPoint X,
      Nonempty {y : Stacks.Zeta.ClosedPoint C // π.base y.1 = x.1} ∧
      Finite {y : Stacks.Zeta.ClosedPoint C // π.base y.1 = x.1} ∧
      (∀ y₁ y₂ : {y : Stacks.Zeta.ClosedPoint C // π.base y.1 = x.1},
        ∃ h : H, act.actPoint h y₁.1 = y₂.1)) ∧
    (∀ y : Stacks.Zeta.ClosedPoint C,
      letI : IsDiscreteValuationRing (C.presheaf.stalk y.1) :=
        IsCurve.isDiscreteValuationRing_stalk_of_isClosed k g y.2
      letI : IsDiscreteValuationRing (X.presheaf.stalk (π.base y.1)) :=
        IsCurve.isDiscreteValuationRing_stalk_of_isClosed k gX
          (by have h := π.isClosedMap {y.1} y.2; rwa [Set.image_singleton] at h)
      letI := locallyOfFiniteType_of_isCurve_comp k g gX π hπ
      letI : Fintype (act.stabilizer y) := Fintype.ofFinite _
      (∀ ϖ_x : X.presheaf.stalk (π.base y.1), Irreducible ϖ_x →
        IsDiscreteValuationRing.addVal (C.presheaf.stalk y.1) ((π.stalkMap y.1).hom ϖ_x) =
          (Nat.card (act.stabilizer y) : ℕ∞)) ∧
      ((Module.length (C.presheaf.stalk y.1)
          (C.presheaf.stalk y.1 ⧸
            IdealSheafData.stalk (Stacks.Discriminant.kaehlerDifferent π) y.1)).toNat =
        letI := Classical.decEq (act.stabilizer y)
        ∑ h ∈ (Finset.univ : Finset (act.stabilizer y)).filter (fun h => h ≠ 1),
          curveFixedPointMult g (act.iso h.1) (act.comp_struct h.1) y h.2)) := by
  classical
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian g
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian gX
  have : IsNormal X := Stacks.Zeta.isNormal_of_curve gX
  let _ : MulSemiringAction H C.functionField := act.fieldMulSemiringAction
  obtain ⟨eL, hff⟩ := heL
  let _ := locallyOfFiniteType_of_isCurve_comp k g gX π hπ
  have hclosed_img : ∀ y : Stacks.Zeta.ClosedPoint C, IsClosed ({π.base y.1} : Set X) := fun y => by
    have h := π.isClosedMap {y.1} y.2
    rwa [Set.image_singleton] at h
  -- Local affine-chart Galois structure over any closed point `x : ClosedPoint X`!
  have hAtPoint : ∀ x : Stacks.Zeta.ClosedPoint X,
      Nonempty {y : Stacks.Zeta.ClosedPoint C // π.base y.1 = x.1} ∧
      Finite {y : Stacks.Zeta.ClosedPoint C // π.base y.1 = x.1} ∧
      (∀ y₁ y₂ : {y : Stacks.Zeta.ClosedPoint C // π.base y.1 = x.1},
        ∃ h : H, act.actPoint h y₁.1 = y₂.1) ∧
      (∀ y : Stacks.Zeta.ClosedPoint C, (hyx : π.base y.1 = x.1) →
        letI : IsDiscreteValuationRing (C.presheaf.stalk y.1) :=
          IsCurve.isDiscreteValuationRing_stalk_of_isClosed k g y.2
        letI : IsDiscreteValuationRing (X.presheaf.stalk (π.base y.1)) :=
          IsCurve.isDiscreteValuationRing_stalk_of_isClosed k gX (hclosed_img y)
        letI : Fintype (act.stabilizer y) := Fintype.ofFinite _
        (π.stalkMap y.1).hom.Flat ∧
        (∀ ϖ_x : X.presheaf.stalk (π.base y.1), Irreducible ϖ_x →
          IsDiscreteValuationRing.addVal (C.presheaf.stalk y.1) ((π.stalkMap y.1).hom ϖ_x) =
            (Nat.card (act.stabilizer y) : ℕ∞)) ∧
        ((Module.length (C.presheaf.stalk y.1)
            (C.presheaf.stalk y.1 ⧸
              IdealSheafData.stalk (Stacks.Discriminant.kaehlerDifferent π) y.1)).toNat =
          letI := Classical.decEq (act.stabilizer y)
          ∑ h ∈ (Finset.univ : Finset (act.stabilizer y)).filter (fun h => h ≠ 1),
            curveFixedPointMult g (act.iso h.1) (act.comp_struct h.1) y h.2)) := by
    intro x
    let V : X.affineOpens := ⟨(X.affineCover.f (X.affineCover.idx x.1)).opensRange,
      isAffineOpen_opensRange _⟩
    have hxV : x.1 ∈ V.1 := X.affineCover.covers x.1
    have hV : IsAffineOpen V.1 := V.2
    let U : C.Opens := π ⁻¹ᵁ V.1
    have hU : IsAffineOpen U := hV.preimage π
    have : Nonempty V.1 := ⟨⟨x.1, hxV⟩⟩
    have hηX_V : genericPoint X ∈ V.1 :=
      ((genericPoint_spec X).mem_open_set_iff V.1.isOpen).mpr ⟨x.1, trivial, hxV⟩
    have hπ_η : π.base (genericPoint C) = genericPoint X :=
      map_genericPoint_of_isDominant π
    have hηC_U : genericPoint C ∈ U := by
      show π.base (genericPoint C) ∈ V.1
      rw [hπ_η]; exact hηX_V
    have : Nonempty U := ⟨⟨genericPoint C, hηC_U⟩⟩
    let R := Γ(X, V.1)
    let T := Γ(C, U)
    have : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian V
    have : IsIntegrallyClosed R :=
      (isNormal_iff_forall_affineOpen_normal X).mp inferInstance V inferInstance
    let _ : Algebra k R :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ gX.appTop ≫ X.presheaf.map (homOfLE le_top).op).hom.toAlgebra
    let _ : Algebra k T :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop ≫ C.presheaf.map (homOfLE le_top).op).hom.toAlgebra
    let _ : Algebra R T := (π.app V.1).hom.toAlgebra
    have : IsScalarTower k R T := IsScalarTower.of_algebraMap_eq fun c => by
      change (((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop ≫
          C.presheaf.map (homOfLE le_top).op).hom c) =
        (((Scheme.ΓSpecIso (.of k)).inv ≫ gX.appTop ≫
          X.presheaf.map (homOfLE le_top).op ≫ π.app V.1).hom c)
      refine congrArg (fun f : CommRingCat.of k ⟶ Γ(C, U) => f.hom c) ?_
      have hL : g.appTop ≫ C.presheaf.map (homOfLE le_top).op =
          g.appLE ⊤ U (show U ≤ g ⁻¹ᵁ ⊤ from fun _ _ => trivial) := rfl
      have hR : gX.appTop ≫ X.presheaf.map (homOfLE le_top).op ≫ π.app V.1 =
          (π ≫ gX).appLE ⊤ U (show U ≤ (π ≫ gX) ⁻¹ᵁ ⊤ from fun _ _ => trivial) := by
        rw [← Category.assoc]
        change gX.appLE ⊤ V.1 (show V.1 ≤ gX ⁻¹ᵁ ⊤ from fun _ _ => trivial) ≫
            π.app V.1 = _
        rw [← π.appLE_eq_app (U := V.1)]
        exact Scheme.Hom.appLE_comp_appLE π gX ⊤ V.1 U
          (show V.1 ≤ gX ⁻¹ᵁ ⊤ from fun _ _ => trivial) le_rfl
      rw [hL, hR]
      congr 1
      have hcongr : ∀ {f₁ f₂ : C ⟶ Spec (.of k)} (_ : f₁ = f₂) h₁ h₂,
          f₁.appLE ⊤ U h₁ = f₂.appLE ⊤ U h₂ := by rintro f _ rfl _ _; rfl
      exact hcongr hπ.symm _ _
    have : Module.Finite R T := IsFinite.finite_app π V.1 hV
    have hFracR : IsFractionRing R X.functionField :=
      functionField_isFractionRing_of_isAffineOpen X V.1 hV
    have hFracT : IsFractionRing T C.functionField :=
      functionField_isFractionRing_of_isAffineOpen C U hU
    have hGermR_inj : Function.Injective (X.presheaf.germ V.1 (genericPoint X) hηX_V).hom :=
      IsFractionRing.injective R X.functionField
    have hGermT_inj : Function.Injective (C.presheaf.germ U (genericPoint C) hηC_U).hom :=
      IsFractionRing.injective T C.functionField
    have hGerm_comm : ∀ r : R,
        (C.presheaf.germ U (genericPoint C) hηC_U).hom (algebraMap R T r) =
          (Scheme.Hom.functionFieldMap π).hom ((X.presheaf.germ V.1 (genericPoint X) hηX_V).hom r) := by
      intro r
      have h1 := π.germ_stalkMap V.1 (genericPoint C) hηC_U
      have h2 : (X.presheaf.germ V.1 (π.base (genericPoint C)) hηC_U ≫ π.stalkMap (genericPoint C)).hom r =
          (Scheme.Hom.functionFieldMap π).hom ((X.presheaf.germ V.1 (genericPoint X) hηX_V).hom r) := by
        dsimp only [Scheme.Hom.functionFieldMap]
        rw [CommRingCat.hom_comp, CommRingCat.hom_comp, RingHom.comp_apply, RingHom.comp_apply]
        congr 1
        have hsp := TopCat.Presheaf.germ_stalkSpecializes X.presheaf hηX_V
          (specializes_genericPoint_of_isDominant π)
        exact (congrArg (fun f : Γ(X, V.1) ⟶ X.presheaf.stalk (π.base (genericPoint C)) => f.hom r) hsp).symm
      rw [← h2, h1]
      rfl
    have hinj : Function.Injective (algebraMap R T) := by
      intro r₁ r₂ hr
      apply hGermR_inj
      apply RingHom.injective (Scheme.Hom.functionFieldMap π).hom
      rw [← hGerm_comm r₁, ← hGerm_comm r₂, hr]
    -- Define the left `H`-action on `T = Γ(C, U)` via `h ↦ ((act.iso h⁻¹).hom.appLE U U _).hom`!
    have hpre_U : ∀ h : H, U ≤ (act.iso h).hom ⁻¹ᵁ U := fun h y hy => by
      show π.base ((act.iso h).hom.base y) ∈ V.1
      have hcomp : ((act.iso h).hom ≫ π).base y = π.base y := by rw [hinv h]
      exact hcomp.symm ▸ hy
    have happ_congr_U : ∀ {f₁ f₂ : C ⟶ C} (_ : f₁ = f₂) h₁ h₂,
        f₁.appLE U U h₁ = f₂.appLE U U h₂ := by rintro f _ rfl _ _; rfl
    have happ_congr_VU : ∀ {f₁ f₂ : C ⟶ X} (_ : f₁ = f₂) h₁ h₂,
        f₁.appLE V.1 U h₁ = f₂.appLE V.1 U h₂ := by rintro f _ rfl _ _; rfl
    let actT_hom : H →* (T ≃+* T) :=
      { toFun := fun h =>
          RingEquiv.ofRingHom
            ((act.iso h⁻¹).hom.appLE U U (hpre_U h⁻¹)).hom
            ((act.iso h).hom.appLE U U (hpre_U h)).hom
            (by
              ext t
              change ((act.iso h).hom.appLE U U (hpre_U h) ≫
                (act.iso h⁻¹).hom.appLE U U (hpre_U h⁻¹)).hom t = t
              have hid : (act.iso h⁻¹).hom ≫ (act.iso h).hom = 𝟙 C := by
                rw [act.iso_inv_hom, Iso.inv_hom_id]
              have hcomp_eq : (act.iso h).hom.appLE U U (hpre_U h) ≫
                  (act.iso h⁻¹).hom.appLE U U (hpre_U h⁻¹) = 𝟙 Γ(C, U) := by
                rw [Scheme.Hom.appLE_comp_appLE, happ_congr_U hid _ le_rfl]
                change 𝟙 Γ(C, U) ≫ C.presheaf.map (homOfLE le_rfl).op = 𝟙 Γ(C, U)
                rw [Category.id_comp]
                exact C.presheaf.map_id (Opposite.op U)
              exact congrArg (fun f => f.hom t) hcomp_eq)
            (by
              ext t
              change ((act.iso h⁻¹).hom.appLE U U (hpre_U h⁻¹) ≫
                (act.iso h).hom.appLE U U (hpre_U h)).hom t = t
              have hid : (act.iso h).hom ≫ (act.iso h⁻¹).hom = 𝟙 C := by
                rw [act.iso_inv_hom, Iso.hom_inv_id]
              have hcomp_eq : (act.iso h⁻¹).hom.appLE U U (hpre_U h⁻¹) ≫
                  (act.iso h).hom.appLE U U (hpre_U h) = 𝟙 Γ(C, U) := by
                rw [Scheme.Hom.appLE_comp_appLE, happ_congr_U hid _ le_rfl]
                change 𝟙 Γ(C, U) ≫ C.presheaf.map (homOfLE le_rfl).op = 𝟙 Γ(C, U)
                rw [Category.id_comp]
                exact C.presheaf.map_id (Opposite.op U)
              exact congrArg (fun f => f.hom t) hcomp_eq)
        map_one' := by
          apply RingEquiv.ext; intro t
          change ((act.iso (1 : H)⁻¹).hom.appLE U U (hpre_U 1⁻¹)).hom t = t
          have hid : (act.iso (1 : H)⁻¹).hom = 𝟙 C := by rw [inv_one, act.iso_one]; rfl
          have hcomp_eq : (act.iso (1 : H)⁻¹).hom.appLE U U (hpre_U 1⁻¹) = 𝟙 Γ(C, U) := by
            rw [happ_congr_U hid _ le_rfl]
            change 𝟙 Γ(C, U) ≫ C.presheaf.map (homOfLE le_rfl).op = 𝟙 Γ(C, U)
            rw [Category.id_comp]
            exact C.presheaf.map_id (Opposite.op U)
          exact congrArg (fun f => f.hom t) hcomp_eq
        map_mul' := fun h₁ h₂ => by
          apply RingEquiv.ext; intro t
          change ((act.iso (h₁ * h₂)⁻¹).hom.appLE U U (hpre_U (h₁ * h₂)⁻¹)).hom t =
            ((act.iso h₂⁻¹).hom.appLE U U (hpre_U h₂⁻¹) ≫
              (act.iso h₁⁻¹).hom.appLE U U (hpre_U h₁⁻¹)).hom t
          have hmul : (act.iso (h₁ * h₂)⁻¹).hom = (act.iso h₁⁻¹).hom ≫ (act.iso h₂⁻¹).hom := by
            rw [mul_inv_rev, act.iso_mul]
          have hcomp_eq : (act.iso (h₁ * h₂)⁻¹).hom.appLE U U (hpre_U (h₁ * h₂)⁻¹) =
              (act.iso h₂⁻¹).hom.appLE U U (hpre_U h₂⁻¹) ≫
                (act.iso h₁⁻¹).hom.appLE U U (hpre_U h₁⁻¹) := by
            rw [Scheme.Hom.appLE_comp_appLE, happ_congr_U hmul]
          exact congrArg (fun f => f.hom t) hcomp_eq }
    let _ : MulSemiringAction H T := MulSemiringAction.compHom T actT_hom
    have hactT_R : ∀ (h : H) (r : R), h • algebraMap R T r = algebraMap R T r := fun h r => by
      change (π.app V.1 ≫ (act.iso h⁻¹).hom.appLE U U (hpre_U h⁻¹)).hom r = (π.app V.1).hom r
      refine congrArg (fun f : Γ(X, V.1) ⟶ Γ(C, U) => f.hom r) ?_
      have h1 : π.app V.1 ≫ (act.iso h⁻¹).hom.appLE U U (hpre_U h⁻¹) =
          ((act.iso h⁻¹).hom ≫ π).appLE V.1 U (fun y hy => hpre_U h⁻¹ hy) := by
        rw [← π.appLE_eq_app (U := V.1)]
        exact Scheme.Hom.appLE_comp_appLE (act.iso h⁻¹).hom π V.1 U U le_rfl (hpre_U h⁻¹)
      exact h1.trans ((happ_congr_VU (hinv h⁻¹) _ le_rfl).trans (π.appLE_eq_app))
    have hactT_k : ∀ (h : H) (c : k), h • algebraMap k T c = algebraMap k T c := fun h c => by
      rw [IsScalarTower.algebraMap_apply k R T, hactT_R h]
    have : SMulCommClass H R T := ⟨fun h r t => by
      rw [Algebra.smul_def, Algebra.smul_def, smul_mul', hactT_R h r]⟩
    have : SMulCommClass H k T := ⟨fun h c t => by
      rw [Algebra.smul_def, Algebra.smul_def, smul_mul', hactT_k h c]⟩
    -- Intertwining `T → C.functionField` with `act.fieldMulSemiringAction`!
    have hGermT_act : ∀ (h : H) (t : T),
        (C.presheaf.germ U (genericPoint C) hηC_U).hom (h • t) =
          h • (C.presheaf.germ U (genericPoint C) hηC_U).hom t := fun h t => by
      change ((act.iso h⁻¹).hom.appLE U U (hpre_U h⁻¹) ≫
          C.presheaf.germ U (genericPoint C) hηC_U).hom t =
        (Stacks.Chow.functionFieldRingEquivOfIso (act.iso h⁻¹)).symm
          ((C.presheaf.germ U (genericPoint C) hηC_U).hom t)
      rw [functionFieldRingEquivOfIso_symm_apply]
      have hη_eq : (act.iso h⁻¹).hom.base (genericPoint C) = genericPoint C :=
        map_genericPoint_of_isDominant (act.iso h⁻¹).hom
      have h1 : (act.iso h⁻¹).hom.appLE U U (hpre_U h⁻¹) ≫ C.presheaf.germ U (genericPoint C) hηC_U =
          C.presheaf.germ U ((act.iso h⁻¹).hom.base (genericPoint C)) (hpre_U h⁻¹ hηC_U) ≫
            (act.iso h⁻¹).hom.stalkMap (genericPoint C) := by
        rw [Scheme.Hom.appLE, Category.assoc, C.presheaf.germ_res]
        exact ((act.iso h⁻¹).hom.germ_stalkMap U (genericPoint C) (hpre_U h⁻¹ hηC_U)).symm
      rw [h1]
      dsimp only [Scheme.Hom.functionFieldMap]
      rw [CommRingCat.hom_comp, CommRingCat.hom_comp, RingHom.comp_apply, RingHom.comp_apply]
      congr 1
      have hsp := TopCat.Presheaf.germ_stalkSpecializes C.presheaf hηC_U
        (specializes_genericPoint_of_isDominant (act.iso h⁻¹).hom)
      exact (congrArg (fun f => f.hom t) hsp).symm
    have : FaithfulSMul H T := ⟨fun {h₁ h₂} heq => by
      let _ := Stacks.Zeta.ffAlg g
      apply act.actField_injective
      apply AlgEquiv.ext; intro z
      obtain ⟨⟨t, s⟩, hts⟩ := IsLocalization.surj (nonZeroDivisors T) z
      dsimp only at hts
      have hs_ne : (C.presheaf.germ U (genericPoint C) hηC_U).hom s.1 ≠ 0 :=
        (map_ne_zero_iff _ hGermT_inj).mpr (mem_nonZeroDivisors_iff_ne_zero.mp s.2)
      have hs1_ne : h₁ • (C.presheaf.germ U (genericPoint C) hηC_U).hom s.1 ≠ 0 := by
        rw [← hGermT_act h₁ s.1]
        exact (map_ne_zero_iff _ hGermT_inj).mpr (by
          rw [heq s.1]
          intro h0
          have := congrArg (fun w => h₂⁻¹ • w) h0
          rw [inv_smul_smul, smul_zero] at this
          exact mem_nonZeroDivisors_iff_ne_zero.mp s.2 this)
      apply mul_right_cancel₀ hs1_ne
      change (h₁ • z) * (h₁ • (C.presheaf.germ U (genericPoint C) hηC_U).hom s.1) =
        (h₂ • z) * (h₁ • (C.presheaf.germ U (genericPoint C) hηC_U).hom s.1)
      have hs_eq : h₁ • (C.presheaf.germ U (genericPoint C) hηC_U).hom s.1 =
          h₂ • (C.presheaf.germ U (genericPoint C) hηC_U).hom s.1 := by
        rw [← hGermT_act h₁ s.1, ← hGermT_act h₂ s.1, heq s.1]
      rw [← smul_mul', hs_eq, ← smul_mul']
      have hts' : z * (C.presheaf.germ U (genericPoint C) hηC_U).hom s.1 =
          (C.presheaf.germ U (genericPoint C) hηC_U).hom t := hts
      rw [hts', ← hGermT_act h₁ t, ← hGermT_act h₂ t, heq t]⟩
    -- Fixed subring `T^H = R` (using `IsIntegrallyClosed R` + `eL`)!
    have hfix : ∀ t : T, (∀ h : H, h • t = t) → ∃ r : R, algebraMap R T r = t := by
      intro t ht
      have hinv_K : (C.presheaf.germ U (genericPoint C) hηC_U).hom t ∈
          FixedPoints.subfield H C.functionField := fun h => by
        rw [← hGermT_act h t, ht h]
      let z : X.functionField := eL.symm ⟨_, hinv_K⟩
      have hz_eq : (Scheme.Hom.functionFieldMap π).hom z =
          (C.presheaf.germ U (genericPoint C) hηC_U).hom t := by
        rw [← hff z, eL.apply_symm_apply]
      -- `t` is integral over `R`, hence `z ∈ X.functionField = FractionRing R` is integral over `R`!
      have ht_int : IsIntegral R t := (Algebra.IsIntegral.of_finite R T).isIntegral t
      obtain ⟨P, hP_monic, hP_eval⟩ := ht_int
      have hz_int : IsIntegral R z := by
        refine ⟨P, hP_monic, ?_⟩
        apply RingHom.injective (Scheme.Hom.functionFieldMap π).hom
        rw [map_zero, Polynomial.hom_eval₂, hz_eq]
        have h1 := congrArg (C.presheaf.germ U (genericPoint C) hηC_U).hom hP_eval
        rw [map_zero, Polynomial.hom_eval₂] at h1
        convert h1 using 1
        congr 1
        ext r
        exact (hGerm_comm r).symm
      obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp hz_int
      refine ⟨r, hGermT_inj ?_⟩
      rw [hGerm_comm r, ← hz_eq]
      exact congrArg (Scheme.Hom.functionFieldMap π).hom hr
    -- Now invoke `galois_ring_fiber_structure` at `𝔭 = hV.primeIdealOf ⟨x.1, hxV⟩`!
    let 𝔭 : PrimeSpectrum R := hV.primeIdealOf ⟨x.1, hxV⟩
    have : 𝔭.asIdeal.IsMaximal := hV.primeIdealOf_isMaximal_of_isClosed ⟨x.1, hxV⟩ x.2
    let _ : Algebra R (X.presheaf.stalk x.1) := X.presheaf.algebra_section_stalk ⟨x.1, hxV⟩
    have hLoc_x : IsLocalization.AtPrime (X.presheaf.stalk x.1) 𝔭.asIdeal :=
      hV.isLocalization_stalk ⟨x.1, hxV⟩
    let eA_alg : Localization.AtPrime 𝔭.asIdeal ≃ₐ[R] X.presheaf.stalk x.1 :=
      IsLocalization.algEquiv 𝔭.asIdeal.primeCompl _ _
    let eA : Localization.AtPrime 𝔭.asIdeal ≃+* X.presheaf.stalk x.1 := eA_alg.toRingEquiv
    have hDVR_x : IsDiscreteValuationRing (X.presheaf.stalk x.1) :=
      IsCurve.isDiscreteValuationRing_stalk_of_isClosed k gX x.2
    have : IsDiscreteValuationRing (Localization.AtPrime 𝔭.asIdeal) :=
      isDiscreteValuationRing_of_ringEquiv eA.symm
    have heA_k : ∀ c : k, eA (algebraMap k (Localization.AtPrime 𝔭.asIdeal) c) =
        ((Scheme.ΓSpecIso (.of k)).inv ≫ gX.appTop ≫
          X.presheaf.germ ⊤ x.1 (Set.mem_univ _)).hom c := fun c => by
      rw [IsScalarTower.algebraMap_apply k R (Localization.AtPrime 𝔭.asIdeal)]
      change (eA_alg (algebraMap R _ (algebraMap k R c))) = _
      rw [AlgEquiv.commutes]
      change ((Scheme.ΓSpecIso (.of k)).inv ≫ gX.appTop ≫
          X.presheaf.map (homOfLE le_top).op ≫ X.presheaf.germ V.1 x.1 hxV).hom c = _
      rw [X.presheaf.germ_res]
    have hres_p : Function.Surjective
        (algebraMap k (IsLocalRing.ResidueField (Localization.AtPrime 𝔭.asIdeal))) := by
      let _ : Algebra k (X.presheaf.stalk x.1) :=
        ((Scheme.ΓSpecIso (.of k)).inv ≫ gX.appTop ≫
          X.presheaf.germ ⊤ x.1 (Set.mem_univ _)).hom.toAlgebra
      have hres_x : Function.Surjective (algebraMap k (IsLocalRing.ResidueField (X.presheaf.stalk x.1))) :=
        (bijective_algebraMap_residueField_of_isClosed gX x).2
      have : IsLocalHom eA.toRingHom :=
        ⟨fun a ha => by simpa using ha.map eA.symm.toRingHom⟩
      let mapRes : IsLocalRing.ResidueField (Localization.AtPrime 𝔭.asIdeal) ≃+*
          IsLocalRing.ResidueField (X.presheaf.stalk x.1) :=
        IsLocalRing.ResidueField.mapEquiv eA
      intro w
      obtain ⟨c, hc⟩ := hres_x (mapRes w)
      refine ⟨c, mapRes.injective ?_⟩
      refine (?_ : mapRes (algebraMap k _ c) = algebraMap k _ c).trans hc
      change IsLocalRing.ResidueField.map eA.toRingHom (IsLocalRing.residue _ (algebraMap k _ c)) = _
      rw [IsLocalRing.ResidueField.map_residue]
      exact congrArg (IsLocalRing.residue _) (heA_k c)
    -- Bijection between `GaloisFiber 𝔭` and `{y : ClosedPoint C // π.base y.1 = x.1}`!
    have hfrom_fiber : ∀ 𝔮 : PrimeSpectrum T, 𝔮.asIdeal.comap (algebraMap R T) = 𝔭.asIdeal →
        hU.fromSpec 𝔮 ∈ U ∧ π.base (hU.fromSpec 𝔮) = x.1 ∧ IsClosed ({hU.fromSpec 𝔮} : Set C) := by
      intro 𝔮 h𝔮
      have hyU : hU.fromSpec 𝔮 ∈ U := (hU.isoSpec.inv 𝔮).2
      have hπy : π.base (hU.fromSpec 𝔮) = x.1 := by
        have hcom := IsAffineOpen.comap_primeIdealOf_appLE (f := π) V.1 hV U hU le_rfl hyU
        rw [π.appLE_eq_app] at hcom
        have hq_eq : hU.primeIdealOf ⟨hU.fromSpec 𝔮, hyU⟩ = 𝔮 := by
          dsimp only [IsAffineOpen.primeIdealOf, IsAffineOpen.fromSpec]
          change (hU.isoSpec.inv ≫ hU.isoSpec.hom) 𝔮 = 𝔮
          rw [Iso.inv_hom_id]; rfl
        have hcom' : hV.primeIdealOf ⟨π.base (hU.fromSpec 𝔮), hyU⟩ = 𝔭 := by
          rw [← hcom, hq_eq]
          exact PrimeSpectrum.ext h𝔮
        have h1 := congrArg hV.fromSpec hcom'
        rw [hV.fromSpec_primeIdealOf, hV.fromSpec_primeIdealOf] at h1
        exact h1
      have hy_cl : IsClosed ({hU.fromSpec 𝔮} : Set C) := by
        apply Stacks.AlgebraicGeometry.AmpleDimensionOne.isClosed_singleton_of_ne_genericPoint
          C (IsCurve.topologicalKrullDim_eq_one (k := k) (f := g))
        intro hη
        have hηx : genericPoint X = x.1 := by rw [← hπ_η, ← hη, hπy]
        have hnot : ¬ IsClosed ({genericPoint X} : Set X) := by
          intro hcl
          have htop_carrier : ∀ z : X, z = genericPoint X := fun z => by
            have hmem : z ∈ closure ({genericPoint X} : Set X) := by
              rw [genericPoint_spec X]; trivial
            rwa [hcl.closure_eq, Set.mem_singleton_iff] at hmem
          have hsub : Subsingleton (TopologicalSpace.IrreducibleCloseds X) := ⟨fun A B => by
            ext z
            obtain ⟨a, ha⟩ := A.isIrreducible.nonempty
            obtain ⟨b, hb⟩ := B.isIrreducible.nonempty
            rw [htop_carrier z, ← htop_carrier a]
            have hab : a = b := (htop_carrier a).trans (htop_carrier b).symm
            exact ⟨fun _ => hab ▸ hb, fun _ => ha⟩⟩
          have hdim := Order.krullDim_nonpos_of_subsingleton (α := TopologicalSpace.IrreducibleCloseds X)
          change topologicalKrullDim X ≤ 0 at hdim
          rw [IsCurve.topologicalKrullDim_eq_one gX] at hdim
          norm_num at hdim
        exact hnot (hηx.symm ▸ x.2)
      exact ⟨hyU, hπy, hy_cl⟩
    have hDVR_q : ∀ 𝔮 : PrimeSpectrum T, 𝔮.asIdeal.comap (algebraMap R T) = 𝔭.asIdeal →
        IsDiscreteValuationRing (Localization.AtPrime 𝔮.asIdeal) := fun 𝔮 h𝔮 => by
      obtain ⟨hyU, _, hy_cl⟩ := hfrom_fiber 𝔮 h𝔮
      let _ : Algebra T (C.presheaf.stalk (hU.fromSpec 𝔮)) :=
        C.presheaf.algebra_section_stalk ⟨hU.fromSpec 𝔮, hyU⟩
      have hLoc_y : IsLocalization.AtPrime (C.presheaf.stalk (hU.fromSpec 𝔮)) 𝔮.asIdeal :=
        hU.isLocalization_stalk' 𝔮 hyU
      let eB := (IsLocalization.algEquiv 𝔮.asIdeal.primeCompl
        (Localization.AtPrime 𝔮.asIdeal) (C.presheaf.stalk (hU.fromSpec 𝔮))).toRingEquiv
      have : IsDiscreteValuationRing (C.presheaf.stalk (hU.fromSpec 𝔮)) :=
        IsCurve.isDiscreteValuationRing_stalk_of_isClosed k g hy_cl
      exact isDiscreteValuationRing_of_ringEquiv eB.symm
    have hres_q : ∀ 𝔮 : PrimeSpectrum T, 𝔮.asIdeal.comap (algebraMap R T) = 𝔭.asIdeal →
        Function.Surjective (algebraMap k (IsLocalRing.ResidueField (Localization.AtPrime 𝔮.asIdeal))) :=
      fun 𝔮 h𝔮 => by
        obtain ⟨hyU, _, hy_cl⟩ := hfrom_fiber 𝔮 h𝔮
        let _ : Algebra T (C.presheaf.stalk (hU.fromSpec 𝔮)) :=
          C.presheaf.algebra_section_stalk ⟨hU.fromSpec 𝔮, hyU⟩
        have hLoc_y : IsLocalization.AtPrime (C.presheaf.stalk (hU.fromSpec 𝔮)) 𝔮.asIdeal :=
          hU.isLocalization_stalk' 𝔮 hyU
        let eB_alg : Localization.AtPrime 𝔮.asIdeal ≃ₐ[T] C.presheaf.stalk (hU.fromSpec 𝔮) :=
          IsLocalization.algEquiv 𝔮.asIdeal.primeCompl _ _
        let eB := eB_alg.toRingEquiv
        let _ : Algebra k (C.presheaf.stalk (hU.fromSpec 𝔮)) :=
          ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop ≫
            C.presheaf.germ ⊤ (hU.fromSpec 𝔮) (Set.mem_univ _)).hom.toAlgebra
        have hres_y : Function.Surjective
            (algebraMap k (IsLocalRing.ResidueField (C.presheaf.stalk (hU.fromSpec 𝔮)))) :=
          (bijective_algebraMap_residueField_of_isClosed g ⟨hU.fromSpec 𝔮, hy_cl⟩).2
        have heB_k : ∀ c : k, eB (algebraMap k (Localization.AtPrime 𝔮.asIdeal) c) =
            algebraMap k (C.presheaf.stalk (hU.fromSpec 𝔮)) c := fun c => by
          rw [IsScalarTower.algebraMap_apply k T (Localization.AtPrime 𝔮.asIdeal)]
          change eB_alg (algebraMap T _ (algebraMap k T c)) = _
          rw [AlgEquiv.commutes]
          change ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop ≫
              C.presheaf.map (homOfLE le_top).op ≫ C.presheaf.germ U (hU.fromSpec 𝔮) hyU).hom c = _
          rw [C.presheaf.germ_res]
          rfl
        have : IsLocalHom eB.toRingHom :=
          ⟨fun a ha => by simpa using ha.map eB.symm.toRingHom⟩
        let mapRes := IsLocalRing.ResidueField.mapEquiv eB
        intro w
        obtain ⟨c, hc⟩ := hres_y (mapRes w)
        refine ⟨c, mapRes.injective ?_⟩
        refine (?_ : mapRes (algebraMap k _ c) = algebraMap k _ c).trans hc
        change IsLocalRing.ResidueField.map eB.toRingHom (IsLocalRing.residue _ (algebraMap k _ c)) = _
        rw [IsLocalRing.ResidueField.map_residue]
        exact congrArg (IsLocalRing.residue _) (heB_k c)
    obtain ⟨hNeR, hFinR, hTrR, hLocR⟩ :=
      galois_ring_fiber_structure (k := k) (R := R) (T := T) (H := H)
        hinj hfix 𝔭 hres_p hDVR_q hres_q
    -- Explicit equivalence `GaloisFiber 𝔭 ≃ {y : ClosedPoint C // π.base y.1 = x.1}`!
    let eFib : GaloisFiber (T := T) 𝔭 ≃ {y : Stacks.Zeta.ClosedPoint C // π.base y.1 = x.1} :=
      { toFun := fun 𝔮 => ⟨⟨hU.fromSpec 𝔮.1, (hfrom_fiber 𝔮.1 𝔮.2).2.2⟩, (hfrom_fiber 𝔮.1 𝔮.2).2.1⟩
        invFun := fun y =>
          have hyU : y.1.1 ∈ U := show π.base y.1.1 ∈ V.1 by rw [y.2]; exact hxV
          ⟨hU.primeIdealOf ⟨y.1.1, hyU⟩, by
            have hcom := IsAffineOpen.comap_primeIdealOf_appLE (f := π) V.1 hV U hU le_rfl hyU
            rw [π.appLE_eq_app] at hcom
            have hx_eq : (⟨π.base y.1.1, hyU⟩ : V.1) = ⟨x.1, hxV⟩ := Subtype.ext y.2
            rw [hx_eq] at hcom
            exact congrArg PrimeSpectrum.asIdeal hcom⟩
        left_inv := fun 𝔮 => Subtype.ext (by
          dsimp only [IsAffineOpen.primeIdealOf, IsAffineOpen.fromSpec]
          change (hU.isoSpec.inv ≫ hU.isoSpec.hom) 𝔮.1 = 𝔮.1
          rw [Iso.inv_hom_id]; rfl)
        right_inv := fun y => Subtype.ext (Subtype.ext (by
          have hyU : y.1.1 ∈ U := show π.base y.1.1 ∈ V.1 by rw [y.2]; exact hxV
          exact hU.fromSpec_primeIdealOf ⟨y.1.1, hyU⟩)) }
    -- `eFib` is `H`-equivariant!
    have heFib_act : ∀ (h : H) (y : {y : Stacks.Zeta.ClosedPoint C // π.base y.1 = x.1}),
        galoisFiberAct h (eFib.symm y) =
          eFib.symm ⟨act.actPoint h y.1, by
            change ((act.iso h).hom ≫ π).base y.1.1 = x.1
            rw [hinv h]; exact y.2⟩ := fun h y => by
      have hyU : y.1.1 ∈ U := show π.base y.1.1 ∈ V.1 by rw [y.2]; exact hxV
      have hhyU : (act.iso h).hom.base y.1.1 ∈ U := hpre_U h hyU
      apply Subtype.ext; apply PrimeSpectrum.ext
      have hcom := IsAffineOpen.comap_primeIdealOf_appLE (f := (act.iso h).hom) U hU U hU (hpre_U h) hyU
      change (hU.primeIdealOf ⟨y.1.1, hyU⟩).asIdeal.comap
          ((act.iso h⁻¹⁻¹).hom.appLE U U (hpre_U h⁻¹⁻¹)).hom =
        (hU.primeIdealOf ⟨(act.iso h).hom.base y.1.1, hhyU⟩).asIdeal
      have h1 : (act.iso h⁻¹⁻¹).hom.appLE U U (hpre_U h⁻¹⁻¹) =
          (act.iso h).hom.appLE U U (hpre_U h) := happ_congr_U (by rw [inv_inv]) _ _
      rw [h1]
      exact congrArg PrimeSpectrum.asIdeal hcom
    -- Transport nonemptiness, finiteness, and transitivity along `eFib`!
    have hNe_x : Nonempty {y : Stacks.Zeta.ClosedPoint C // π.base y.1 = x.1} :=
      ⟨eFib (Classical.choice hNeR)⟩
    have hFin_x : Finite {y : Stacks.Zeta.ClosedPoint C // π.base y.1 = x.1} :=
      Finite.of_equiv _ eFib
    have hTr_x : ∀ y₁ y₂ : {y : Stacks.Zeta.ClosedPoint C // π.base y.1 = x.1},
        ∃ h : H, act.actPoint h y₁.1 = y₂.1 := fun y₁ y₂ => by
      obtain ⟨h, hh⟩ := hTrR (eFib.symm y₁) (eFib.symm y₂)
      refine ⟨h, ?_⟩
      rw [heFib_act h y₁] at hh
      exact congrArg Subtype.val (eFib.symm.injective hh)
    -- Transport flatness, ramification index, and different stalk length at any `y` over `x`!
    refine ⟨hNe_x, hFin_x, hTr_x, fun y hyx => ?_⟩
    let _ : IsDiscreteValuationRing (C.presheaf.stalk y.1) :=
      IsCurve.isDiscreteValuationRing_stalk_of_isClosed k g y.2
    let _ : IsDiscreteValuationRing (X.presheaf.stalk (π.base y.1)) :=
      IsCurve.isDiscreteValuationRing_stalk_of_isClosed k gX (hclosed_img y)
    have hyU : y.1 ∈ U := show π.base y.1 ∈ V.1 by rw [hyx]; exact hxV
    let 𝔮 : GaloisFiber (T := T) 𝔭 := eFib.symm ⟨y, hyx⟩
    let _ : Algebra T (C.presheaf.stalk y.1) := C.presheaf.algebra_section_stalk ⟨y.1, hyU⟩
    have hLoc_y : IsLocalization.AtPrime (C.presheaf.stalk y.1) 𝔮.1.asIdeal :=
      hU.isLocalization_stalk ⟨y.1, hyU⟩
    let eB_alg : Localization.AtPrime 𝔮.1.asIdeal ≃ₐ[T] C.presheaf.stalk y.1 :=
      IsLocalization.algEquiv 𝔮.1.asIdeal.primeCompl _ _
    let eB : Localization.AtPrime 𝔮.1.asIdeal ≃+* C.presheaf.stalk y.1 := eB_alg.toRingEquiv
    let eA_y : Localization.AtPrime 𝔭.asIdeal ≃+* X.presheaf.stalk (π.base y.1) :=
      eA.trans (X.presheaf.stalkCongr (Inseparable.of_eq hyx.symm)).commRingCatIsoToRingEquiv
    have hcomm_AB : ∀ a : Localization.AtPrime 𝔭.asIdeal,
        eB (galoisFiberLocMap 𝔮 a) = (π.stalkMap y.1).hom (eA_y a) := by
      have hring : eB.toRingHom.comp (galoisFiberLocMap 𝔮) = (π.stalkMap y.1).hom.comp eA_y.toRingHom := by
        apply IsLocalization.ringHom_ext 𝔭.asIdeal.primeCompl
        ext r
        simp only [RingHom.comp_apply, galoisFiberLocMap, eA_y]
        rw [IsLocalization.map_eq]
        change eB_alg (algebraMap T _ ((π.app V.1).hom r)) =
          (π.stalkMap y.1).hom ((X.presheaf.stalkCongr (Inseparable.of_eq hyx.symm)).hom
            (eA_alg (algebraMap R _ r)))
        rw [AlgEquiv.commutes, AlgEquiv.commutes]
        change (π.app V.1 ≫ C.presheaf.germ U y.1 hyU).hom r =
          (X.presheaf.germ V.1 x.1 hxV ≫ (X.presheaf.stalkCongr (Inseparable.of_eq hyx.symm)).hom ≫
            π.stalkMap y.1).hom r
        have hgerm_eq : X.presheaf.germ V.1 x.1 hxV ≫
            (X.presheaf.stalkCongr (Inseparable.of_eq hyx.symm)).hom =
            X.presheaf.germ V.1 (π.base y.1) hyU := by
          rw [TopCat.Presheaf.stalkCongr_hom]
          exact TopCat.Presheaf.germ_stalkSpecializes X.presheaf hxV
            (Inseparable.of_eq hyx.symm).symm.specializes
        rw [← Category.assoc, hgerm_eq]
        exact congrArg (fun f : Γ(X, V.1) ⟶ C.presheaf.stalk y.1 => f.hom r)
          (π.germ_stalkMap V.1 y.1 hyU).symm
      exact fun a => RingHom.congr_fun hring a
    let _ : Algebra (Localization.AtPrime 𝔭.asIdeal) (Localization.AtPrime 𝔮.1.asIdeal) :=
      (galoisFiberLocMap 𝔮).toAlgebra
    let _ : IsDiscreteValuationRing (Localization.AtPrime 𝔮.1.asIdeal) := hDVR_q 𝔮.1 𝔮.2
    let _ : Fintype (galoisFiberStab (H := H) 𝔮) := Fintype.ofFinite _
    obtain ⟨hFlat_q, hRam_q, hDiff_q⟩ := hLocR 𝔮
    -- Stabilizer equality `galoisFiberStab 𝔮 = act.stabilizer y`!
    have hStab_eq : galoisFiberStab (H := H) 𝔮 = act.stabilizer y := by
      ext h
      change galoisFiberAct h 𝔮 = 𝔮 ↔ (act.iso h).hom.base y.1 = y.1
      rw [heFib_act h ⟨y, hyx⟩]
      constructor
      · intro heq
        exact congrArg (fun z : {z : Stacks.Zeta.ClosedPoint C // π.base z.1 = x.1} => z.1.1)
          (eFib.symm.injective heq)
      · intro heq
        exact congrArg eFib.symm (Subtype.ext (Subtype.ext heq))
    -- (a) Flatness of `(π.stalkMap y.1).hom`:
    have hFlat_y : (π.stalkMap y.1).hom.Flat := by
      have h1 : ((π.stalkMap y.1).hom.comp eA_y.toRingHom).Flat := by
        have heq : (π.stalkMap y.1).hom.comp eA_y.toRingHom =
            eB.toRingHom.comp (galoisFiberLocMap 𝔮) := RingHom.ext fun a => (hcomm_AB a).symm
        rw [heq]
        exact RingHom.Flat.comp hFlat_q (RingHom.Flat.of_bijective eB.bijective)
      have h2 : (π.stalkMap y.1).hom = ((π.stalkMap y.1).hom.comp eA_y.toRingHom).comp eA_y.symm.toRingHom := by
        ext z; simp
      rw [h2]
      exact RingHom.Flat.comp (RingHom.Flat.of_bijective eA_y.symm.bijective) h1
    -- (b) Ramification index:
    have hRam_y : ∀ ϖ_x : X.presheaf.stalk (π.base y.1), Irreducible ϖ_x →
        IsDiscreteValuationRing.addVal (C.presheaf.stalk y.1) ((π.stalkMap y.1).hom ϖ_x) =
          (Nat.card (act.stabilizer y) : ℕ∞) := by
      intro ϖ_x hϖ_x
      let ϖ_p : Localization.AtPrime 𝔭.asIdeal := eA_y.symm ϖ_x
      have hϖ_p : Irreducible ϖ_p := by
        refine ⟨fun hu => hϖ_x.not_isUnit (by simpa [ϖ_p] using hu.map eA_y.toRingHom), fun a b hab => ?_⟩
        have h0 : ϖ_x = eA_y a * eA_y b := by
          rw [← eA_y.apply_symm_apply ϖ_x, ← map_mul]; exact congrArg eA_y hab
        rcases hϖ_x.isUnit_or_isUnit h0 with ha | hb
        · left; simpa using ha.map eA_y.symm.toRingHom
        · right; simpa using hb.map eA_y.symm.toRingHom
      have hval_q : IsDiscreteValuationRing.addVal (Localization.AtPrime 𝔮.1.asIdeal)
          (galoisFiberLocMap 𝔮 ϖ_p) = (Nat.card (act.stabilizer y) : ℕ∞) := by
        rw [hRam_q ϖ_p hϖ_p, ← Nat.card_eq_fintype_card, hStab_eq]
      have hmap_eq : (π.stalkMap y.1).hom ϖ_x = eB (galoisFiberLocMap 𝔮 ϖ_p) := by
        rw [hcomm_AB ϖ_p, eA_y.apply_symm_apply]
      rw [hmap_eq, ← hval_q]
      -- `eB` is a ring equiv between DVRs so it preserves `addVal`!
      obtain ⟨π_q, hπ_q⟩ := IsDiscreteValuationRing.exists_irreducible (Localization.AtPrime 𝔮.1.asIdeal)
      have hπ_y : Irreducible (eB π_q) := by
        refine ⟨fun hu => hπ_q.not_isUnit (by simpa using hu.map eB.symm.toRingHom), fun a b hab => ?_⟩
        have h0 : π_q = eB.symm a * eB.symm b := by
          apply eB.injective
          rw [map_mul, eB.apply_symm_apply, eB.apply_symm_apply, hab]
        rcases hπ_q.isUnit_or_isUnit h0 with ha | hb
        · left; simpa using ha.map eB.toRingHom
        · right; simpa using hb.map eB.toRingHom
      by_cases h0 : galoisFiberLocMap 𝔮 ϖ_p = 0
      · rw [h0, map_zero eB, IsDiscreteValuationRing.addVal_zero, IsDiscreteValuationRing.addVal_zero]
      · obtain ⟨m, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h0 hπ_q
        have hu_val : IsDiscreteValuationRing.addVal (C.presheaf.stalk y.1) (eB u) = 0 := by
          simpa using IsDiscreteValuationRing.addVal_eq_zero_of_unit (u.isUnit.map eB.toRingHom).unit
        rw [hu, map_mul eB, map_pow eB, IsDiscreteValuationRing.addVal_mul,
          IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_eq_zero_of_unit u,
          hu_val, zero_add, zero_add, hπ_q.addVal_pow, hπ_y.addVal_pow]
    -- (c) Different stalk length:
    have hDiff_y : (Module.length (C.presheaf.stalk y.1)
          (C.presheaf.stalk y.1 ⧸
            IdealSheafData.stalk (Stacks.Discriminant.kaehlerDifferent π) y.1)).toNat =
        ∑ h ∈ (Finset.univ : Finset (act.stabilizer y)).filter (fun h => h ≠ 1),
          curveFixedPointMult g (act.iso h.1) (act.comp_struct h.1) y h.2 := by
      let _ : Algebra (X.presheaf.stalk (π.base y.1)) (C.presheaf.stalk y.1) :=
        (π.stalkMap y.1).hom.toAlgebra
      have : Algebra.EssFiniteType (X.presheaf.stalk (π.base y.1)) (C.presheaf.stalk y.1) :=
        essFiniteType_stalkMap π y.1
      have hlen1 : Module.length (C.presheaf.stalk y.1)
          (C.presheaf.stalk y.1 ⧸
            IdealSheafData.stalk (Stacks.Discriminant.kaehlerDifferent π) y.1) =
          Module.length (C.presheaf.stalk y.1) Ω[C.presheaf.stalk y.1⁄X.presheaf.stalk (π.base y.1)] := by
        rw [stalk_kaehlerDifferent_eq_fittingIdeal π y.1,
          Stacks.Discriminant.length_quotient_fittingIdeal_zero_eq_length]
      have hlen2 : Module.length (Localization.AtPrime 𝔮.1.asIdeal)
          Ω[Localization.AtPrime 𝔮.1.asIdeal⁄Localization.AtPrime 𝔭.asIdeal] =
          Module.length (C.presheaf.stalk y.1) Ω[C.presheaf.stalk y.1⁄X.presheaf.stalk (π.base y.1)] :=
        kaehlerDifferential_length_congr eA_y eB hcomm_AB
      rw [hlen1, ← hlen2, hDiff_q]
      -- Identify `galoisFiberActLoc 𝔮 h` with `act.actStalk y h'` via `eB`!
      let _ : Algebra k (C.presheaf.stalk y.1) :=
        ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop ≫
          C.presheaf.germ ⊤ y.1 (Set.mem_univ _)).hom.toAlgebra
      let eB_k : Localization.AtPrime 𝔮.1.asIdeal ≃ₐ[k] C.presheaf.stalk y.1 :=
        AlgEquiv.ofRingEquiv (R := k) (f := eB) fun c => by
          rw [IsScalarTower.algebraMap_apply k T (Localization.AtPrime 𝔮.1.asIdeal)]
          change eB_alg (algebraMap T _ (algebraMap k T c)) = _
          rw [AlgEquiv.commutes]
          change ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop ≫
              C.presheaf.map (homOfLE le_top).op ≫ C.presheaf.germ U y.1 hyU).hom c = _
          rw [C.presheaf.germ_res]
          rfl
      have hres_y : Function.Surjective
          (algebraMap k (IsLocalRing.ResidueField (C.presheaf.stalk y.1))) :=
        (bijective_algebraMap_residueField_of_isClosed g y).2
      -- Reindex the sum from `galoisFiberStab 𝔮` to `act.stabilizer y` using `hStab_eq`!
      let eS : galoisFiberStab (H := H) 𝔮 ≃ act.stabilizer y :=
        Equiv.subtypeEquivRight fun h => (SetLike.ext_iff.mp hStab_eq h)
      have heS_one : ∀ h : galoisFiberStab (H := H) 𝔮, eS h = 1 ↔ h = 1 := fun h => by
        constructor
        · intro h1; exact Subtype.ext (congrArg (Subtype.val : act.stabilizer y → H) h1)
        · intro h1; exact Subtype.ext (congrArg (Subtype.val : galoisFiberStab (H := H) 𝔮 → H) h1)
      have hsum_eq :
          ∑ h ∈ (Finset.univ : Finset (galoisFiberStab (H := H) 𝔮)).filter (fun h => h ≠ 1),
            dvrFixedPointMult (galoisFiberActLoc (k := k) (H := H) 𝔮 h) =
          ∑ h ∈ (Finset.univ : Finset (act.stabilizer y)).filter (fun h => h ≠ 1),
            curveFixedPointMult g (act.iso h.1) (act.comp_struct h.1) y h.2 := by
        refine Finset.sum_bij (fun h _ => eS h) ?_ ?_ ?_ ?_
        · intro h hh
          rw [Finset.mem_filter] at hh ⊢
          exact ⟨Finset.mem_univ _, fun h1 => hh.2 ((heS_one h).mp h1)⟩
        · intro h₁ _ h₂ _ heq
          exact eS.injective heq
        · intro h hh
          rw [Finset.mem_filter] at hh
          refine ⟨eS.symm h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h1 =>
            hh.2 (by rw [← eS.apply_symm_apply h]; exact (heS_one _).mpr h1)⟩, eS.apply_symm_apply h⟩
        · intro h _
          have hcomm_h : ∀ b : Localization.AtPrime 𝔮.1.asIdeal,
              eB_k (galoisFiberActLoc (k := k) (H := H) 𝔮 h b) = act.actStalk y (eS h) (eB_k b) := by
            have hring : eB.toRingHom.comp (galoisFiberActLoc (k := k) (H := H) 𝔮 h).toRingHom =
                (act.actStalk y (eS h)).toRingHom.comp eB.toRingHom := by
              apply IsLocalization.ringHom_ext 𝔮.1.asIdeal.primeCompl
              ext t
              simp only [RingHom.comp_apply]
              have hmap_t : galoisFiberActLoc (k := k) (H := H) 𝔮 h
                  (algebraMap T (Localization.AtPrime 𝔮.1.asIdeal) t) =
                  algebraMap T (Localization.AtPrime 𝔮.1.asIdeal) (h.1 • t) := by
                have hmem : 𝔮.1.asIdeal.primeCompl ≤
                    𝔮.1.asIdeal.primeCompl.comap (MulSemiringAction.toRingEquiv H T h.1).toRingHom := by
                  intro s hs hbad
                  have hinv' : h.1⁻¹ ∈ galoisFiberStab (H := H) 𝔮 :=
                    (galoisFiberStab (H := H) 𝔮).inv_mem h.2
                  have h1' : (h.1⁻¹)⁻¹ • s ∈ 𝔮.1.asIdeal ↔ s ∈ 𝔮.1.asIdeal :=
                    (congrArg (fun z : GaloisFiber (T := T) 𝔭 => s ∈ z.1.asIdeal) hinv').to_iff
                  rw [inv_inv] at h1'
                  exact hs (h1'.mp hbad)
                exact IsLocalization.map_eq hmem t
              change eB_alg (galoisFiberActLoc (k := k) (H := H) 𝔮 h
                  (algebraMap T (Localization.AtPrime 𝔮.1.asIdeal) t)) =
                act.actStalk y (eS h) (eB_alg (algebraMap T _ t))
              rw [hmap_t, AlgEquiv.commutes, AlgEquiv.commutes]
              apply IsFractionRing.injective (C.presheaf.stalk y.1) C.functionField
              have h1 := functionFieldAlgEquivOfIso_algebraMap_stalk g (act.iso (eS h).1⁻¹)
                (act.comp_struct _) y ((act.stabilizer y).inv_mem (eS h).2)
                ((C.presheaf.germ U y.1 hyU).hom t)
              change algebraMap (C.presheaf.stalk y.1) C.functionField
                  ((C.presheaf.germ U y.1 hyU).hom (h.1 • t)) =
                algebraMap (C.presheaf.stalk y.1) C.functionField
                  (stalkAlgEquivOfIso g (act.iso (eS h).1⁻¹) (act.comp_struct _) y
                    ((act.stabilizer y).inv_mem (eS h).2) ((C.presheaf.germ U y.1 hyU).hom t))
              rw [← h1]
              have hspec : ∀ w : T, algebraMap (C.presheaf.stalk y.1) C.functionField
                  ((C.presheaf.germ U y.1 hyU).hom w) =
                  (C.presheaf.germ U (genericPoint C) hηC_U).hom w := fun w => by
                change (C.presheaf.germ U y.1 hyU ≫
                  C.presheaf.stalkSpecializes ((genericPoint_spec C).specializes trivial)).hom w = _
                rw [C.presheaf.germ_stalkSpecializes]
              rw [hspec (h.1 • t), hspec t, hGermT_act h.1 t]
              rfl
            exact fun b => RingHom.congr_fun hring b
          have hmult := dvrFixedPointMult_congr (hres_q 𝔮.1 𝔮.2) hres_y eB_k
            (galoisFiberActLoc (k := k) (H := H) 𝔮 h) (act.actStalk y (eS h)) hcomm_h
          rw [hmult]
          have hφ_symm : (act.iso (eS h).1).symm.hom ≫ g = g := by
            rw [← act.iso_inv_eq_symm]; exact act.comp_struct (eS h).1⁻¹
          have hy_symm : (act.iso (eS h).1).symm.hom.base y.1 = y.1 := by
            rw [← act.iso_inv_eq_symm]; exact (act.stabilizer y).inv_mem (eS h).2
          have hy_inv : (act.iso (eS h).1⁻¹).hom.base y.1 = y.1 := (act.stabilizer y).inv_mem (eS h).2
          rw [← curveFixedPointMult_symm g (act.iso (eS h).1) (act.comp_struct (eS h).1)
            y (eS h).2 hφ_symm hy_symm]
          change dvrFixedPointMult (stalkAlgEquivOfIso g (act.iso (eS h).1⁻¹)
              (act.comp_struct (eS h).1⁻¹) y hy_inv) =
            dvrFixedPointMult (stalkAlgEquivOfIso g (act.iso (eS h).1).symm hφ_symm y hy_symm)
          congr 1
          apply AlgEquiv.ext; intro a
          apply IsFractionRing.injective (C.presheaf.stalk y.1) C.functionField
          rw [← functionFieldAlgEquivOfIso_algebraMap_stalk g (act.iso (eS h).1⁻¹)
              (act.comp_struct (eS h).1⁻¹) y hy_inv a,
            ← functionFieldAlgEquivOfIso_algebraMap_stalk g (act.iso (eS h).1).symm
              hφ_symm y hy_symm a]
          change (Stacks.Chow.functionFieldRingEquivOfIso (act.iso (eS h).1⁻¹)).symm _ =
            (Stacks.Chow.functionFieldRingEquivOfIso (act.iso (eS h).1).symm).symm _
          rw [act.iso_inv_eq_symm]
      convert hsum_eq
    exact ⟨hFlat_y, hRam_y, by convert hDiff_y⟩
  -- Assemble global `Flat π` and point/fiber assertions!
  have hFlat : Flat π := by
    rw [AlgebraicGeometry.Flat.iff_flat_stalkMap]
    intro y
    by_cases hyη : y = genericPoint C
    · have hπy : π.base y = genericPoint X := by rw [hyη]; exact map_genericPoint_of_isDominant π
      exact RingHom.Flat.of_isField
        (AlgebraicGeometry.isField_stalk_of_closure_mem_irreducibleComponents X (π.base y)
          (by rw [hπy, irreducibleComponents_eq_singleton, genericPoint_spec X]
              exact Set.mem_singleton _)) _
    · have hy_cl : IsClosed ({y} : Set C) :=
        Stacks.AlgebraicGeometry.AmpleDimensionOne.isClosed_singleton_of_ne_genericPoint
          C (IsCurve.topologicalKrullDim_eq_one (k := k) (f := g)) hyη
      let y' : Stacks.Zeta.ClosedPoint C := ⟨y, hy_cl⟩
      exact ((hAtPoint ⟨π.base y, hclosed_img y'⟩).2.2.2 y' rfl).1
  refine ⟨hFlat, fun x => ⟨(hAtPoint x).1, (hAtPoint x).2.1, (hAtPoint x).2.2.1⟩, fun y => ?_⟩
  have h := (hAtPoint ⟨π.base y.1, hclosed_img y⟩).2.2.2 y rfl
  exact ⟨h.2.1, h.2.2⟩

/-- Image of a closed point under a finite morphism of smooth proper curves is closed. -/
noncomputable def mapClosedPointOfFinite
    {C X : Scheme.{u}} (π : C ⟶ X) [IsFinite π]
    (y : Stacks.Zeta.ClosedPoint C) : Stacks.Zeta.ClosedPoint X :=
  ⟨π.base y.1, by have h := π.isClosedMap {y.1} y.2; rwa [Set.image_singleton] at h⟩

/-- Orbit-stabilizer sum identity over a Galois fiber: for any `y₀` in the fiber over `x` and
any function `F : ClosedPoint C → M` into an additive commutative monoid,
`∑ h : H, F (act.actPoint h y₀) = Nat.card (act.stabilizer y₀) • ∑ y ∈ fiber, F y`. -/
lemma galois_orbit_sum_eq_stabilizer_smul
    {k : Type u} [Field k] {C X : Scheme.{u}}
    {g : C ⟶ Spec (.of k)} {π : C ⟶ X}
    {H : Type*} [Group H] [Fintype H] (act : CurveAutAction g H)
    (hinv : ∀ h : H, (act.iso h).hom ≫ π = π)
    (x : Stacks.Zeta.ClosedPoint X)
    (fib : Finset (Stacks.Zeta.ClosedPoint C))
    (hfib_mem : ∀ y : Stacks.Zeta.ClosedPoint C, y ∈ fib ↔ π.base y.1 = x.1)
    (htrans : ∀ y₁ y₂ : {y : Stacks.Zeta.ClosedPoint C // π.base y.1 = x.1},
      ∃ h : H, act.actPoint h y₁.1 = y₂.1)
    (y₀ : Stacks.Zeta.ClosedPoint C) (hy₀ : π.base y₀.1 = x.1)
    {M : Type*} [AddCommMonoid M] (F : Stacks.Zeta.ClosedPoint C → M) :
    ∑ h : H, F (act.actPoint h y₀) =
      Nat.card (act.stabilizer y₀) • ∑ y ∈ fib, F y := by
  classical
  have hmaps : ∀ h ∈ (Finset.univ : Finset H), act.actPoint h y₀ ∈ fib := fun h _ => by
    rw [hfib_mem]
    change ((act.iso h).hom ≫ π).base y₀.1 = x.1
    rw [hinv h, hy₀]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hyx : π.base y.1 = x.1 := (hfib_mem y).mp hy
  obtain ⟨h₀, hh₀⟩ := htrans ⟨y₀, hy₀⟩ ⟨y, hyx⟩
  have hh₀' : act.actPoint h₀ y₀ = y := hh₀
  have hconst : ∑ h ∈ Finset.univ.filter (fun h : H => act.actPoint h y₀ = y),
      F (act.actPoint h y₀) =
      (Finset.univ.filter (fun h : H => act.actPoint h y₀ = y)).card • F y := by
    rw [Finset.sum_congr rfl fun h hh => by rw [(Finset.mem_filter.mp hh).2], Finset.sum_const]
  rw [hconst]
  congr 1
  -- Bijection between `act.stabilizer y₀` and `{h : H | act.actPoint h y₀ = y}` via `s ↦ h₀ * s`!
  let e : act.stabilizer y₀ ≃ {h : H // h ∈ Finset.univ.filter (fun h : H => act.actPoint h y₀ = y)} :=
    { toFun := fun s => ⟨h₀ * s.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [map_mul, Equiv.Perm.mul_apply]
        have hs : act.actPoint s.1 y₀ = y₀ := Subtype.ext s.2
        rw [hs, hh₀']⟩⟩
      invFun := fun h => ⟨h₀⁻¹ * h.1, by
        have hh := (Finset.mem_filter.mp h.2).2
        have hact : act.actPoint (h₀⁻¹ * h.1) y₀ = y₀ := by
          rw [map_mul, Equiv.Perm.mul_apply, hh, ← hh₀', ← Equiv.Perm.mul_apply, ← map_mul,
            inv_mul_cancel, map_one, Equiv.Perm.one_apply]
        exact congrArg Subtype.val hact⟩
      left_inv := fun s => Subtype.ext (by simp)
      right_inv := fun h => Subtype.ext (by simp) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- In a Galois fiber, all points have conjugate stabilizers, hence identical stabilizer cardinalities. -/
lemma galois_card_stabilizer_eq_of_fiber
    {k : Type u} [Field k] {C X : Scheme.{u}}
    {g : C ⟶ Spec (.of k)} {π : C ⟶ X}
    {H : Type*} [Group H] [Fintype H] (act : CurveAutAction g H)
    (x : Stacks.Zeta.ClosedPoint X)
    (htrans : ∀ a b : {y : Stacks.Zeta.ClosedPoint C // π.base y.1 = x.1},
      ∃ h : H, act.actPoint h a.1 = b.1)
    {y₁ y₂ : Stacks.Zeta.ClosedPoint C} (hy₁ : π.base y₁.1 = x.1) (hy₂ : π.base y₂.1 = x.1) :
    Nat.card (act.stabilizer y₁) = Nat.card (act.stabilizer y₂) := by
  obtain ⟨h, hh⟩ := htrans ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩
  have hh' : act.actPoint h y₁ = y₂ := hh
  let e : act.stabilizer y₁ ≃ act.stabilizer y₂ :=
    { toFun := fun s => ⟨h * s.1 * h⁻¹, by
        have hact : act.actPoint (h * s.1 * h⁻¹) y₂ = y₂ := by
          rw [← hh', ← Equiv.Perm.mul_apply, ← map_mul,
            show h * s.1 * h⁻¹ * h = h * s.1 by group, map_mul, Equiv.Perm.mul_apply]
          have hs : act.actPoint s.1 y₁ = y₁ := Subtype.ext s.2
          rw [hs]
        exact congrArg Subtype.val hact⟩
      invFun := fun s => ⟨h⁻¹ * s.1 * h, by
        have hact : act.actPoint (h⁻¹ * s.1 * h) y₁ = y₁ := by
          rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hh']
          have hs : act.actPoint s.1 y₂ = y₂ := Subtype.ext s.2
          rw [hs, ← hh', ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply]
        exact congrArg Subtype.val hact⟩
      left_inv := fun s => Subtype.ext (by group)
      right_inv := fun s => Subtype.ext (by group) }
  exact Nat.card_congr e

/-- **Pullback of a point class along a finite Galois cover of smooth proper curves**:
`π^* [x] = ∑_{y ∈ π⁻¹(x)} |H_y| • [y]`. -/
theorem schemePullbackClass_pointClass_galois
    {k : Type u} [Field k] [IsAlgClosed k] {C X : Scheme.{u}}
    (g : C ⟶ Spec (.of k)) (gX : X ⟶ Spec (.of k))
    [IsCurve k g] [Smooth g] [IsProper g]
    [IsCurve k gX] [Smooth gX] [IsProper gX]
    (π : C ⟶ X) [IsDominant π] [IsFinite π] (hπ : π ≫ gX = g)
    {H : Type*} [Group H] [Fintype H] (act : CurveAutAction g H)
    (hinv : ∀ h : H, (act.iso h).hom ≫ π = π)
    (heL : letI : MulSemiringAction H C.functionField := act.fieldMulSemiringAction
      ∃ eL : X.functionField ≃+* FixedPoints.subfield H C.functionField,
        ∀ z : X.functionField,
          ((eL z : FixedPoints.subfield H C.functionField) : C.functionField) =
            (Scheme.Hom.functionFieldMap π).hom z)
    (x : Stacks.Zeta.ClosedPoint X)
    (fib : Finset (Stacks.Zeta.ClosedPoint C))
    (hfib : ∀ y : Stacks.Zeta.ClosedPoint C, y ∈ fib ↔ π.base y.1 = x.1) :
    Stacks.Picard.schemePullbackClassHom π (Stacks.Zeta.pointClass gX x) =
      ∑ y ∈ fib, (Nat.card (act.stabilizer y) : ℤ) • Stacks.Zeta.pointClass g y := by
  classical
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian g
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian gX
  have : IsNormal C := Stacks.Zeta.isNormal_of_curve g
  obtain ⟨hFlat, _, hLoc⟩ := galois_fiber_structure g gX π hπ act hinv heL
  have : Flat π := hFlat
  have : Stacks.Divisors.IsEffectiveCartierDivisor (Stacks.Zeta.pointIdeal x) :=
    Stacks.Zeta.isEffectiveCartierDivisor_pointIdeal gX x
  have hD : Stacks.Divisors.IsPullbackDefined π (Stacks.Zeta.pointIdeal x) :=
    Stacks.Divisors.isPullbackDefined_of_flat π (Stacks.Zeta.pointIdeal x) inferInstance
  have hpb := Stacks.Zeta.schemePullbackClass_picardClass_comap π (Stacks.Zeta.pointIdeal x) hD
  let D : Stacks.Zeta.ClosedPoint C →₀ ℤ :=
    ∑ y ∈ fib, Finsupp.single y (Nat.card (act.stabilizer y) : ℤ)
  have hdiv_eq : Stacks.Zeta.divisorClass g D =
      ∑ y ∈ fib, (Nat.card (act.stabilizer y) : ℤ) • Stacks.Zeta.pointClass g y := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun y _ => Stacks.Zeta.divisorClass_single g y _
  rw [← hdiv_eq]
  apply picardToWeilDivisorClassGroup_injective C
  change Stacks.Zeta.firstChern C (Stacks.Picard.schemePullbackClass π (Stacks.Zeta.pointClass gX x)) =
    Stacks.Zeta.firstChern C (Stacks.Zeta.divisorClass g D)
  rw [Stacks.Zeta.firstChern_divisorClass]
  change Stacks.Zeta.firstChern C (Stacks.Picard.schemePullbackClass π
      (Stacks.Divisors.picardClass (Stacks.Zeta.pointIdeal x))) = _
  rw [hpb]
  have : Stacks.Divisors.IsEffectiveCartierDivisor ((Stacks.Zeta.pointIdeal x).comap π) := hD
  refine (weilDivisorClassOfPicardClass_picardClass C _).trans ?_
  refine weilDivisorClassOfInvertibleSheaf_eq_of_forall_ord ((Stacks.Zeta.pointIdeal x).comap π) _
    fun Z c hc => ?_
  have hZ1 := PrimeDivisor.coheight_genericPoint Z
  let y : Stacks.Zeta.ClosedPoint C := Stacks.Zeta.closedPointOfPrimeDivisor g Z
  have hy_val : y.1 = Z.genericPoint := rfl
  have : IsDiscreteValuationRing (C.presheaf.stalk Z.genericPoint) :=
    Stacks.BombieriStepanov.isDiscreteValuationRing_stalk_of_coheight_eq_one g _ hZ1
  rw [Stacks.Zeta.toWeil_val_apply]
  have hD_apply : D y = if y ∈ fib then (Nat.card (act.stabilizer y) : ℤ) else 0 := by
    simp only [D, Finsupp.finsetSum_apply, Finsupp.single_apply]
    by_cases hy : y ∈ fib
    · simp only [hy, ↓reduceIte]
      rw [Finset.sum_eq_single y (fun z _ hzy => ite_eq_right_iff.mpr fun h => absurd h hzy)
        (fun h => absurd hy h)]
      simp only [↓reduceIte]
    · simp only [hy, ↓reduceIte]
      refine Finset.sum_eq_zero fun z hz => ite_eq_right_iff.mpr fun h => ?_
      exact absurd (h ▸ hz) hy
  rw [hD_apply]
  have hcomap_stalk := AlgebraicGeometry.IdealSheafData.stalk_comap (Stacks.Zeta.pointIdeal x) π Z.genericPoint
  rw [hcomap_stalk] at hc
  by_cases hy : y ∈ fib
  · simp only [hy, ↓reduceIte]
    have hyx : π.base Z.genericPoint = x.1 := (hfib y).mp hy
    have hmax_x : IdealSheafData.stalk (Stacks.Zeta.pointIdeal x) x.1 =
        IsLocalRing.maximalIdeal (X.presheaf.stalk x.1) :=
      Stacks.Divisors.stalk_vanishingIdeal_singleton_of_isClosed _ x.2
    have hmax_π : IdealSheafData.stalk (Stacks.Zeta.pointIdeal x) (π.base Z.genericPoint) =
        IsLocalRing.maximalIdeal (X.presheaf.stalk (π.base Z.genericPoint)) := by
      have : ∀ {x' : X} (hx' : x' = x.1),
          IdealSheafData.stalk (Stacks.Zeta.pointIdeal x) x' =
            IsLocalRing.maximalIdeal (X.presheaf.stalk x') := by
        rintro x' rfl; exact hmax_x
      exact this hyx
    have : IsDiscreteValuationRing (X.presheaf.stalk (π.base Z.genericPoint)) :=
      IsCurve.isDiscreteValuationRing_stalk_of_isClosed k gX
        (by have h := π.isClosedMap {Z.genericPoint} y.2; rwa [Set.image_singleton] at h)
    obtain ⟨ϖ_x, hϖ_x⟩ := IsDiscreteValuationRing.exists_irreducible (X.presheaf.stalk (π.base Z.genericPoint))
    rw [hmax_π, (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ_x).mp hϖ_x,
      Ideal.map_span, Set.image_singleton] at hc
    have hram : IsDiscreteValuationRing.addVal (C.presheaf.stalk Z.genericPoint)
        ((π.stalkMap Z.genericPoint).hom ϖ_x) = (Nat.card (act.stabilizer y) : ℕ∞) :=
      (hLoc y).1 ϖ_x hϖ_x
    have hassoc : Associated c ((π.stalkMap Z.genericPoint).hom ϖ_x) :=
      Ideal.span_singleton_eq_span_singleton.mp hc.symm
    obtain ⟨u, hu⟩ := hassoc
    have hval_c : IsDiscreteValuationRing.addVal (C.presheaf.stalk Z.genericPoint) c =
        (Nat.card (act.stabilizer y) : ℕ∞) := by
      rw [← hram, ← hu, IsDiscreteValuationRing.addVal_mul,
        IsDiscreteValuationRing.addVal_eq_zero_of_unit u, add_zero]
    have hc_ne : c ≠ 0 := by
      intro h0
      rw [h0, IsDiscreteValuationRing.addVal_zero] at hval_c
      exact ENat.top_ne_natCast _ hval_c
    have : IsDiscreteValuationRing (C.presheaf.stalk y.1) :=
      IsCurve.isDiscreteValuationRing_stalk_of_isClosed k g y.2
    have hord := scheme_ord_algebraMap_eq_addVal g y hc_ne
    have hval_c' : IsDiscreteValuationRing.addVal (C.presheaf.stalk y.1) c =
        (Nat.card (act.stabilizer y) : ℕ∞) := by
      have heq : IsDiscreteValuationRing.addVal (C.presheaf.stalk y.1) c =
          IsDiscreteValuationRing.addVal (C.presheaf.stalk Z.genericPoint) c := rfl
      exact heq.trans hval_c
    change (Nat.card (act.stabilizer y) : ℤ) =
      C.ord (algebraMap (C.presheaf.stalk y.1) C.functionField c) y.1
    rw [hord, hval_c', ENat.toNat_natCast]
  · simp only [hy, ↓reduceIte]
    have hne : π.base Z.genericPoint ≠ x.1 := fun h => hy ((hfib y).mpr h)
    have hnot : π.base Z.genericPoint ∉ (Stacks.Zeta.pointIdeal x).support := by
      intro hmem
      have h' : π.base Z.genericPoint ∈ ((Stacks.Zeta.pointIdeal x).support : Set X) := hmem
      rw [Stacks.Zeta.pointIdeal, Scheme.IdealSheafData.coe_support_vanishingIdeal] at h'
      exact hne h'
    have htop := (Stacks.Divisors.stalk_eq_top_iff_notMem_support (Stacks.Zeta.pointIdeal x)
      (π.base Z.genericPoint)).2 hnot
    rw [htop, Ideal.map_top, eq_comm, Ideal.span_singleton_eq_top] at hc
    exact (Stacks.Zeta.ord_algebraMap_isUnit hZ1 hc).symm

/-- Pushforward of divisors along a finite morphism `π : C ⟶ X` of smooth proper curves:
`π_*(∑ n_y y) = ∑ n_y π(y)`. -/
noncomputable def divPushforward
    {C X : Scheme.{u}} (π : C ⟶ X) [IsFinite π] :
    (Stacks.Zeta.ClosedPoint C →₀ ℤ) →+ (Stacks.Zeta.ClosedPoint X →₀ ℤ) :=
  Finsupp.mapDomain.addMonoidHom (mapClosedPointOfFinite π)

@[simp]
lemma divPushforward_single
    {C X : Scheme.{u}} (π : C ⟶ X) [IsFinite π]
    (y : Stacks.Zeta.ClosedPoint C) (n : ℤ) :
    divPushforward π (Finsupp.single y n) = Finsupp.single (mapClosedPointOfFinite π y) n :=
  Finsupp.mapDomain_single

/-- For a finite Galois cover `π : C ⟶ X` of smooth proper curves, pushing forward a principal
divisor `divOf f` equals the principal divisor of the Galois norm `N_{K(C)/K(X)}(f)`. -/
theorem divPushforward_divOf_eq_divOf_norm
    {k : Type u} [Field k] [IsAlgClosed k] {C X : Scheme.{u}}
    (g : C ⟶ Spec (.of k)) (gX : X ⟶ Spec (.of k))
    [IsCurve k g] [Smooth g] [IsProper g]
    [IsCurve k gX] [Smooth gX] [IsProper gX]
    (π : C ⟶ X) [IsDominant π] [IsFinite π] (hπ : π ≫ gX = g)
    {H : Type*} [Group H] [Fintype H] (act : CurveAutAction g H)
    (hinv : ∀ h : H, (act.iso h).hom ≫ π = π)
    (heL : letI : MulSemiringAction H C.functionField := act.fieldMulSemiringAction
      ∃ eL : X.functionField ≃+* FixedPoints.subfield H C.functionField,
        ∀ z : X.functionField,
          ((eL z : FixedPoints.subfield H C.functionField) : C.functionField) =
            (Scheme.Hom.functionFieldMap π).hom z)
    {f : C.functionField} (hf : f ≠ 0) :
    haveI : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian g
    haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian gX
    ∃ (N_X : X.functionField) (hN : N_X ≠ 0),
      divPushforward π (Stacks.Zeta.divOf g hf) = Stacks.Zeta.divOf gX hN := by
  classical
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian g
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian gX
  let _ : MulSemiringAction H C.functionField := act.fieldMulSemiringAction
  obtain ⟨eL, hff⟩ := heL
  obtain ⟨_, hFib, hLoc⟩ := galois_fiber_structure g gX π hπ act hinv ⟨eL, hff⟩
  let N : C.functionField := ∏ h : H, h • f
  have hN_inv : ∀ h : H, h • N = N := fun h => by
    change h • (∏ γ : H, γ • f) = ∏ γ : H, γ • f
    rw [mulSemiringAction_smul_prod]
    refine Fintype.prod_equiv (Equiv.mulLeft h) _ _ fun γ => by simp [mul_smul]
  have hN_ne : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun h _ => by
    intro h0
    have := congrArg (fun z : C.functionField => h⁻¹ • z) h0
    rw [inv_smul_smul, smul_zero] at this
    exact hf this
  let N_X : X.functionField := eL.symm ⟨N, hN_inv⟩
  have hN_X_map : (Scheme.Hom.functionFieldMap π).hom N_X = N := by
    rw [← hff N_X, eL.apply_symm_apply]
  have hN_X_ne : N_X ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hN_X_map
    exact hN_ne hN_X_map.symm
  refine ⟨N_X, hN_X_ne, Finsupp.ext fun x => ?_⟩
  obtain ⟨hNe_x, hFin_x, hTr_x⟩ := hFib x
  let _ : Fintype {y : Stacks.Zeta.ClosedPoint C // π.base y.1 = x.1} := Fintype.ofFinite _
  let fib : Finset (Stacks.Zeta.ClosedPoint C) :=
    (Finset.univ : Finset {y : Stacks.Zeta.ClosedPoint C // π.base y.1 = x.1}).image Subtype.val
  have hfib : ∀ y : Stacks.Zeta.ClosedPoint C, y ∈ fib ↔ π.base y.1 = x.1 := fun y => by
    simp only [fib, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨z, hz⟩ => hz ▸ z.2, fun hy => ⟨⟨y, hy⟩, rfl⟩⟩
  obtain ⟨⟨y₀, hy₀⟩⟩ := hNe_x
  -- LHS: `divPushforward π (divOf g hf) x = ∑ y ∈ fib, C.ord f y.1`.
  have hLHS : divPushforward π (Stacks.Zeta.divOf g hf) x = ∑ y ∈ fib, C.ord f y.1 := by
    change Finsupp.mapDomain (mapClosedPointOfFinite π) (Stacks.Zeta.divOf g hf) x = _
    rw [Finsupp.mapDomain, Finsupp.sum_apply]
    simp only [Finsupp.single_apply]
    -- Compare sum over `(divOf g hf).support` with sum over `fib`!
    have h1 : (Stacks.Zeta.divOf g hf).sum (fun y a => if mapClosedPointOfFinite π y = x then a else 0) =
        ∑ y ∈ (Stacks.Zeta.divOf g hf).support ∩ fib, C.ord f y.1 := by
      rw [Finsupp.sum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext y
      simp only [Finset.mem_filter, Finset.mem_inter, hfib, Subtype.ext_iff, mapClosedPointOfFinite]
    rw [h1]
    refine Finset.sum_subset Finset.inter_subset_right fun y hyFib hyNot => ?_
    have hnsup : y ∉ (Stacks.Zeta.divOf g hf).support := fun hs =>
      hyNot (Finset.mem_inter.mpr ⟨hs, hyFib⟩)
    rw [Finsupp.notMem_support_iff] at hnsup
    exact hnsup
  -- RHS: multiply `X.ord N_X x.1` by `e = Nat.card (act.stabilizer y₀)` via `ord_functionFieldMap_eq_mul`!
  have : IsDiscreteValuationRing (C.presheaf.stalk y₀.1) :=
    IsCurve.isDiscreteValuationRing_stalk_of_isClosed k g y₀.2
  have : IsDiscreteValuationRing (X.presheaf.stalk x.1) :=
    IsCurve.isDiscreteValuationRing_stalk_of_isClosed k gX x.2
  obtain ⟨ϖ_x, hϖ_x⟩ := IsDiscreteValuationRing.exists_irreducible (X.presheaf.stalk x.1)
  have hord_mul := ord_functionFieldMap_eq_mul g gX π y₀ x hy₀ hϖ_x hN_X_ne
  let eStalk : X.presheaf.stalk x.1 ≃+* X.presheaf.stalk (π.base y₀.1) :=
    (X.presheaf.stalkCongr (Inseparable.of_eq hy₀.symm)).commRingCatIsoToRingEquiv
  have hϖ_y₀ : Irreducible (eStalk ϖ_x) := by
    refine ⟨fun hu => hϖ_x.not_isUnit (by simpa using hu.map eStalk.symm.toRingHom), fun a b hab => ?_⟩
    have h0 : ϖ_x = eStalk.symm a * eStalk.symm b := by
      apply eStalk.injective; rw [map_mul, eStalk.apply_symm_apply, eStalk.apply_symm_apply, hab]
    rcases hϖ_x.isUnit_or_isUnit h0 with ha | hb
    · left; simpa using ha.map eStalk.toRingHom
    · right; simpa using hb.map eStalk.toRingHom
  have hram_y₀ : IsDiscreteValuationRing.addVal (C.presheaf.stalk y₀.1)
      (((X.presheaf.stalkCongr (Inseparable.of_eq hy₀.symm)).hom ≫ π.stalkMap y₀.1).hom ϖ_x) =
      (Nat.card (act.stabilizer y₀) : ℕ∞) := (hLoc y₀).1 (eStalk ϖ_x) hϖ_y₀
  rw [hram_y₀, ENat.toNat_natCast, hN_X_map] at hord_mul
  -- Expand `C.ord N y₀.1 = ∑ h : H, C.ord (h • f) y₀.1 = ∑ h : H, C.ord f (act.actPoint h⁻¹ y₀).1`!
  have hord_prod : ∀ (s : Finset H), C.ord (∏ h ∈ s, h • f) y₀.1 = ∑ h ∈ s, C.ord (h • f) y₀.1 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Finset.sum_empty]
      exact Stacks.BombieriStepanov.scheme_ord_one y₀.1
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have ha_ne : a • f ≠ 0 := fun h0 => by
        have := congrArg (fun z : C.functionField => a⁻¹ • z) h0
        rw [inv_smul_smul, smul_zero] at this; exact hf this
      have hs_ne : ∏ h ∈ s, h • f ≠ 0 := Finset.prod_ne_zero_iff.mpr fun h _ h0 => by
        have := congrArg (fun z : C.functionField => h⁻¹ • z) h0
        rw [inv_smul_smul, smul_zero] at this; exact hf this
      rw [Scheme.ord_mul ha_ne hs_ne, ih]
  have hord_smul : ∀ h : H, C.ord (h • f) y₀.1 = C.ord f (act.actPoint h⁻¹ y₀).1 := fun h => by
    change C.ord ((Stacks.Chow.functionFieldRingEquivOfIso (act.iso h⁻¹)).symm f) y₀.1 =
      C.ord f ((act.iso h⁻¹).hom.base y₀.1)
    rw [functionFieldRingEquivOfIso_symm_apply]
    let y₁ := act.actPoint h⁻¹ y₀
    have hhy : (act.iso h⁻¹).hom.base y₀.1 = y₁.1 := rfl
    have : IsDiscreteValuationRing (C.presheaf.stalk y₁.1) :=
      IsCurve.isDiscreteValuationRing_stalk_of_isClosed k g y₁.2
    obtain ⟨ϖ₁, hϖ₁⟩ := IsDiscreteValuationRing.exists_irreducible (C.presheaf.stalk y₁.1)
    have hmul := ord_functionFieldMap_eq_mul g g (act.iso h⁻¹).hom y₀ y₁ hhy hϖ₁ hf
    let eSt : C.presheaf.stalk y₁.1 ≃+* C.presheaf.stalk y₀.1 :=
      ((C.presheaf.stalkCongr (Inseparable.of_eq hhy.symm)).trans
        (asIso ((act.iso h⁻¹).hom.stalkMap y₀.1))).commRingCatIsoToRingEquiv
    have hirr : Irreducible (eSt ϖ₁) := by
      refine ⟨fun hu => hϖ₁.not_isUnit (by simpa using hu.map eSt.symm.toRingHom), fun a b hab => ?_⟩
      have h0 : ϖ₁ = eSt.symm a * eSt.symm b := by
        apply eSt.injective; rw [map_mul, eSt.apply_symm_apply, eSt.apply_symm_apply, hab]
      rcases hϖ₁.isUnit_or_isUnit h0 with ha | hb
      · left; simpa using ha.map eSt.toRingHom
      · right; simpa using hb.map eSt.toRingHom
    have hval1 : IsDiscreteValuationRing.addVal (C.presheaf.stalk y₀.1)
        (((C.presheaf.stalkCongr (Inseparable.of_eq hhy.symm)).hom ≫
          (act.iso h⁻¹).hom.stalkMap y₀.1).hom ϖ₁) = 1 :=
      dvr_addVal_uniformizer hirr
    rw [hval1, ENat.toNat_one, Nat.cast_one, one_mul] at hmul
    exact hmul
  have hsum_N : C.ord N y₀.1 = (Nat.card (act.stabilizer y₀) : ℤ) * ∑ y ∈ fib, C.ord f y.1 := by
    rw [hord_prod Finset.univ]
    simp_rw [hord_smul]
    have hinv_sum : ∑ h : H, C.ord f (act.actPoint h⁻¹ y₀).1 = ∑ h : H, C.ord f (act.actPoint h y₀).1 :=
      Fintype.sum_equiv (Equiv.inv H) _ _ fun _ => rfl
    rw [hinv_sum, galois_orbit_sum_eq_stabilizer_smul act hinv x fib hfib hTr_x y₀ hy₀
      (fun y => C.ord f y.1), nsmul_eq_mul]
  have hpos : (Nat.card (act.stabilizer y₀) : ℤ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := act.stabilizer y₀)).ne'
  rw [hLHS, Stacks.Zeta.divOf_apply]
  exact mul_left_cancel₀ hpos (hsum_N.symm.trans hord_mul)

/-- **Pushforward homomorphism `π_* : Pic(C) →+ Pic(X)`** for a finite Galois cover `π : C ⟶ X`
of smooth proper curves over `k`, characterized by `picPushforward (divisorClass D) = divisorClass (divPushforward D)`. -/
noncomputable def picPushforward
    {k : Type u} [Field k] [IsAlgClosed k] {C X : Scheme.{u}}
    (g : C ⟶ Spec (.of k)) (gX : X ⟶ Spec (.of k))
    [IsCurve k g] [Smooth g] [IsProper g]
    [IsCurve k gX] [Smooth gX] [IsProper gX]
    (π : C ⟶ X) [IsDominant π] [IsFinite π] (hπ : π ≫ gX = g)
    {H : Type*} [Group H] [Fintype H] (act : CurveAutAction g H)
    (hinv : ∀ h : H, (act.iso h).hom ≫ π = π)
    (heL : letI : MulSemiringAction H C.functionField := act.fieldMulSemiringAction
      ∃ eL : X.functionField ≃+* FixedPoints.subfield H C.functionField,
        ∀ z : X.functionField,
          ((eL z : FixedPoints.subfield H C.functionField) : C.functionField) =
            (Scheme.Hom.functionFieldMap π).hom z) :
    Stacks.Picard.ofScheme C →+ Stacks.Picard.ofScheme X :=
  haveI : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian g
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian gX
  have hwell : ∀ D : Stacks.Zeta.ClosedPoint C →₀ ℤ,
      Stacks.Zeta.divisorClass g D = 0 →
        Stacks.Zeta.divisorClass gX (divPushforward π D) = 0 := fun D hD => by
    obtain ⟨f, hf, rfl⟩ := Stacks.Zeta.exists_divOf_eq_of_divisorClass_eq_zero g hD
    obtain ⟨N_X, hN, hpush⟩ := divPushforward_divOf_eq_divOf_norm g gX π hπ act hinv heL hf
    rw [hpush]
    exact Stacks.Zeta.divisorClass_divOf gX hN
  { toFun := fun c =>
      Stacks.Zeta.divisorClass gX (divPushforward π (Classical.choose (Stacks.Zeta.exists_divisorClass_eq g c)))
    map_zero' := by
      exact hwell _ (Classical.choose_spec (Stacks.Zeta.exists_divisorClass_eq g 0))
    map_add' := fun c₁ c₂ => by
      let D₁ := Classical.choose (Stacks.Zeta.exists_divisorClass_eq g c₁)
      let D₂ := Classical.choose (Stacks.Zeta.exists_divisorClass_eq g c₂)
      let D₁₂ := Classical.choose (Stacks.Zeta.exists_divisorClass_eq g (c₁ + c₂))
      have hdiff : Stacks.Zeta.divisorClass g (D₁₂ - (D₁ + D₂)) = 0 := by
        rw [map_sub, map_add,
          Classical.choose_spec (Stacks.Zeta.exists_divisorClass_eq g (c₁ + c₂)),
          Classical.choose_spec (Stacks.Zeta.exists_divisorClass_eq g c₁),
          Classical.choose_spec (Stacks.Zeta.exists_divisorClass_eq g c₂), sub_self]
      have h0 := hwell _ hdiff
      rw [map_sub, map_add, map_sub, map_add, sub_eq_zero] at h0
      exact h0 }

lemma picPushforward_divisorClass
    {k : Type u} [Field k] [IsAlgClosed k] {C X : Scheme.{u}}
    (g : C ⟶ Spec (.of k)) (gX : X ⟶ Spec (.of k))
    [IsCurve k g] [Smooth g] [IsProper g]
    [IsCurve k gX] [Smooth gX] [IsProper gX]
    (π : C ⟶ X) [IsDominant π] [IsFinite π] (hπ : π ≫ gX = g)
    {H : Type*} [Group H] [Fintype H] (act : CurveAutAction g H)
    (hinv : ∀ h : H, (act.iso h).hom ≫ π = π)
    (heL : letI : MulSemiringAction H C.functionField := act.fieldMulSemiringAction
      ∃ eL : X.functionField ≃+* FixedPoints.subfield H C.functionField,
        ∀ z : X.functionField,
          ((eL z : FixedPoints.subfield H C.functionField) : C.functionField) =
            (Scheme.Hom.functionFieldMap π).hom z)
    (D : Stacks.Zeta.ClosedPoint C →₀ ℤ) :
    picPushforward g gX π hπ act hinv heL (Stacks.Zeta.divisorClass g D) =
      Stacks.Zeta.divisorClass gX (divPushforward π D) := by
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian g
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian gX
  let D' := Classical.choose (Stacks.Zeta.exists_divisorClass_eq g (Stacks.Zeta.divisorClass g D))
  have hdiff : Stacks.Zeta.divisorClass g (D' - D) = 0 := by
    rw [map_sub, Classical.choose_spec (Stacks.Zeta.exists_divisorClass_eq g _), sub_self]
  obtain ⟨f, hf, hEq⟩ := Stacks.Zeta.exists_divOf_eq_of_divisorClass_eq_zero g hdiff
  obtain ⟨N_X, hN, hpush⟩ := divPushforward_divOf_eq_divOf_norm g gX π hπ act hinv heL hf
  have h0 : Stacks.Zeta.divisorClass gX (divPushforward π (D' - D)) = 0 := by
    rw [← hEq, hpush]
    exact Stacks.Zeta.divisorClass_divOf gX hN
  rw [map_sub, map_sub, sub_eq_zero] at h0
  exact h0

lemma picPushforward_pointClass
    {k : Type u} [Field k] [IsAlgClosed k] {C X : Scheme.{u}}
    (g : C ⟶ Spec (.of k)) (gX : X ⟶ Spec (.of k))
    [IsCurve k g] [Smooth g] [IsProper g]
    [IsCurve k gX] [Smooth gX] [IsProper gX]
    (π : C ⟶ X) [IsDominant π] [IsFinite π] (hπ : π ≫ gX = g)
    {H : Type*} [Group H] [Fintype H] (act : CurveAutAction g H)
    (hinv : ∀ h : H, (act.iso h).hom ≫ π = π)
    (heL : letI : MulSemiringAction H C.functionField := act.fieldMulSemiringAction
      ∃ eL : X.functionField ≃+* FixedPoints.subfield H C.functionField,
        ∀ z : X.functionField,
          ((eL z : FixedPoints.subfield H C.functionField) : C.functionField) =
            (Scheme.Hom.functionFieldMap π).hom z)
    (y : Stacks.Zeta.ClosedPoint C) :
    picPushforward g gX π hπ act hinv heL (Stacks.Zeta.pointClass g y) =
      Stacks.Zeta.pointClass gX (mapClosedPointOfFinite π y) := by
  have h1 := picPushforward_divisorClass g gX π hπ act hinv heL (Finsupp.single y 1)
  rw [Stacks.Zeta.divisorClass_single, one_zsmul, divPushforward_single,
    Stacks.Zeta.divisorClass_single, one_zsmul] at h1
  exact h1

/-- Projection formula on Picard groups: `π_* ∘ π^* = |H| • id` on `Pic(X)`. -/
theorem picPushforward_comp_pullback
    {k : Type u} [Field k] [IsAlgClosed k] {C X : Scheme.{u}}
    (g : C ⟶ Spec (.of k)) (gX : X ⟶ Spec (.of k))
    [IsCurve k g] [Smooth g] [IsProper g]
    [IsCurve k gX] [Smooth gX] [IsProper gX]
    (π : C ⟶ X) [IsDominant π] [IsFinite π] (hπ : π ≫ gX = g)
    {H : Type*} [Group H] [Fintype H] (act : CurveAutAction g H)
    (hinv : ∀ h : H, (act.iso h).hom ≫ π = π)
    (heL : letI : MulSemiringAction H C.functionField := act.fieldMulSemiringAction
      ∃ eL : X.functionField ≃+* FixedPoints.subfield H C.functionField,
        ∀ z : X.functionField,
          ((eL z : FixedPoints.subfield H C.functionField) : C.functionField) =
            (Scheme.Hom.functionFieldMap π).hom z) :
    (picPushforward g gX π hπ act hinv heL).comp (Stacks.Picard.schemePullbackClassHom π) =
      Fintype.card H • AddMonoidHom.id (Stacks.Picard.ofScheme X) := by
  classical
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian gX
  obtain ⟨_, hFib, _⟩ := galois_fiber_structure g gX π hπ act hinv heL
  have hdiv : ∀ D : Stacks.Zeta.ClosedPoint X →₀ ℤ,
      picPushforward g gX π hπ act hinv heL
        (Stacks.Picard.schemePullbackClassHom π (Stacks.Zeta.divisorClass gX D)) =
      Fintype.card H • Stacks.Zeta.divisorClass gX D := by
    intro D
    induction D using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero, map_zero, smul_zero]
    | add D₁ D₂ h₁ h₂ =>
      rw [map_add, map_add, map_add, smul_add, h₁, h₂]
    | single x n =>
      rw [Stacks.Zeta.divisorClass_single, map_zsmul, map_zsmul, smul_comm]
      congr 1
      obtain ⟨hNe_x, hFin_x, hTr_x⟩ := hFib x
      let _ : Fintype {y : Stacks.Zeta.ClosedPoint C // π.base y.1 = x.1} := Fintype.ofFinite _
      let fib : Finset (Stacks.Zeta.ClosedPoint C) :=
        (Finset.univ : Finset {y : Stacks.Zeta.ClosedPoint C // π.base y.1 = x.1}).image Subtype.val
      have hfib : ∀ y : Stacks.Zeta.ClosedPoint C, y ∈ fib ↔ π.base y.1 = x.1 := fun y => by
        simp only [fib, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨z, hz⟩ => hz ▸ z.2, fun hy => ⟨⟨y, hy⟩, rfl⟩⟩
      rw [schemePullbackClass_pointClass_galois g gX π hπ act hinv heL x fib hfib, map_sum]
      have hterm : ∀ y ∈ fib,
          picPushforward g gX π hπ act hinv heL
            ((Nat.card (act.stabilizer y) : ℤ) • Stacks.Zeta.pointClass g y) =
          (Nat.card (act.stabilizer y) : ℤ) • Stacks.Zeta.pointClass gX x := fun y hy => by
        rw [map_zsmul, picPushforward_pointClass]
        have hmx : mapClosedPointOfFinite π y = x := Subtype.ext ((hfib y).mp hy)
        rw [hmx]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul]
      obtain ⟨⟨y₀, hy₀⟩⟩ := hNe_x
      have hcard_eq : ∀ y ∈ fib, Nat.card (act.stabilizer y) = Nat.card (act.stabilizer y₀) := fun y hy =>
        (galois_card_stabilizer_eq_of_fiber act x hTr_x hy₀ ((hfib y).mp hy)).symm
      have hsum_card : (∑ y ∈ fib, (Nat.card (act.stabilizer y) : ℤ)) = (Fintype.card H : ℤ) := by
        have h1 := galois_orbit_sum_eq_stabilizer_smul act hinv x fib hfib hTr_x y₀ hy₀ (fun _ => (1 : ℕ))
        simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h1
        have h2 : ∑ y ∈ fib, Nat.card (act.stabilizer y) = Fintype.card H := by
          rw [Finset.sum_congr rfl fun y hy => hcard_eq y hy, Finset.sum_const, smul_eq_mul, mul_comm, ← h1]
        exact_mod_cast h2
      rw [hsum_card, natCast_zsmul]
  ext c
  obtain ⟨D, rfl⟩ := Stacks.Zeta.exists_divisorClass_eq gX c
  exact hdiv D

/-- Trace formula on Picard groups: `π^* ∘ π_* = ∑_{h : H} ((act.iso h⁻¹).hom)^*` on `Pic(C)`. -/
theorem pullback_comp_picPushforward
    {k : Type u} [Field k] [IsAlgClosed k] {C X : Scheme.{u}}
    (g : C ⟶ Spec (.of k)) (gX : X ⟶ Spec (.of k))
    [IsCurve k g] [Smooth g] [IsProper g]
    [IsCurve k gX] [Smooth gX] [IsProper gX]
    (π : C ⟶ X) [IsDominant π] [IsFinite π] (hπ : π ≫ gX = g)
    {H : Type*} [Group H] [Fintype H] (act : CurveAutAction g H)
    (hinv : ∀ h : H, (act.iso h).hom ≫ π = π)
    (heL : letI : MulSemiringAction H C.functionField := act.fieldMulSemiringAction
      ∃ eL : X.functionField ≃+* FixedPoints.subfield H C.functionField,
        ∀ z : X.functionField,
          ((eL z : FixedPoints.subfield H C.functionField) : C.functionField) =
            (Scheme.Hom.functionFieldMap π).hom z) :
    (Stacks.Picard.schemePullbackClassHom π).comp (picPushforward g gX π hπ act hinv heL) =
      ∑ h : H, Stacks.Picard.schemePullbackClassHom (act.iso h⁻¹).hom := by
  classical
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian g
  obtain ⟨_, hFib, _⟩ := galois_fiber_structure g gX π hπ act hinv heL
  have hdiv : ∀ D : Stacks.Zeta.ClosedPoint C →₀ ℤ,
      Stacks.Picard.schemePullbackClassHom π
        (picPushforward g gX π hπ act hinv heL (Stacks.Zeta.divisorClass g D)) =
      ∑ h : H, Stacks.Picard.schemePullbackClassHom (act.iso h⁻¹).hom (Stacks.Zeta.divisorClass g D) := by
    intro D
    induction D using Finsupp.induction_linear with
    | zero =>
      rw [map_zero, map_zero, map_zero]
      exact (Finset.sum_eq_zero fun h _ => map_zero _).symm
    | add D₁ D₂ h₁ h₂ =>
      rw [map_add, map_add, map_add, h₁, h₂, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun h _ => (map_add _ _ _).symm
    | single y₀ n =>
      rw [Stacks.Zeta.divisorClass_single, map_zsmul, map_zsmul]
      rw [Finset.sum_congr rfl fun h _ =>
        map_zsmul (Stacks.Picard.schemePullbackClassHom (act.iso h⁻¹).hom) _ _]
      rw [← Finset.smul_sum]
      congr 1
      rw [picPushforward_pointClass]
      let x := mapClosedPointOfFinite π y₀
      obtain ⟨_, hFin_x, hTr_x⟩ := hFib x
      let _ : Fintype {y : Stacks.Zeta.ClosedPoint C // π.base y.1 = x.1} := Fintype.ofFinite _
      let fib : Finset (Stacks.Zeta.ClosedPoint C) :=
        (Finset.univ : Finset {y : Stacks.Zeta.ClosedPoint C // π.base y.1 = x.1}).image Subtype.val
      have hfib : ∀ y : Stacks.Zeta.ClosedPoint C, y ∈ fib ↔ π.base y.1 = x.1 := fun y => by
        simp only [fib, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨z, hz⟩ => hz ▸ z.2, fun hy => ⟨⟨y, hy⟩, rfl⟩⟩
      rw [schemePullbackClass_pointClass_galois g gX π hπ act hinv heL x fib hfib]
      have hcard_eq : ∀ y ∈ fib, Nat.card (act.stabilizer y) = Nat.card (act.stabilizer y₀) := fun y hy =>
        (galois_card_stabilizer_eq_of_fiber act x hTr_x rfl ((hfib y).mp hy)).symm
      have hLHS : ∑ y ∈ fib, (Nat.card (act.stabilizer y) : ℤ) • Stacks.Zeta.pointClass g y =
          Nat.card (act.stabilizer y₀) • ∑ y ∈ fib, Stacks.Zeta.pointClass g y := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun y hy => ?_
        rw [hcard_eq y hy, natCast_zsmul]
      rw [hLHS, ← galois_orbit_sum_eq_stabilizer_smul act hinv x fib hfib hTr_x y₀ rfl
        (fun y => Stacks.Zeta.pointClass g y)]
      refine Finset.sum_congr rfl fun h _ => ?_
      change Stacks.Zeta.pointClass g (act.actPoint h y₀) =
        Stacks.Picard.schemePullbackClass (act.iso h⁻¹).hom (Stacks.Zeta.pointClass g y₀)
      rw [Stacks.Zeta.schemePullbackClass_pointClass g (act.iso h⁻¹) y₀]
      congr 1
      apply Subtype.ext
      change (act.iso h).hom.base y₀.1 = (act.iso h⁻¹).inv.base y₀.1
      rw [act.iso_inv_eq_symm]; rfl
  ext c
  obtain ⟨D, rfl⟩ := Stacks.Zeta.exists_divisorClass_eq g c
  change Stacks.Picard.schemePullbackClassHom π
      (picPushforward g gX π hπ act hinv heL (Stacks.Zeta.divisorClass g D)) =
    (∑ h : H, Stacks.Picard.schemePullbackClassHom (act.iso h⁻¹).hom) (Stacks.Zeta.divisorClass g D)
  rw [AddMonoidHom.finsetSum_apply]
  exact hdiv D

/-- **Invariants of `H¹(C, ℚ_[ℓ])` equal `H¹(C/H, ℚ_[ℓ])`**:
for a finite Galois cover `π : C ⟶ X` of smooth proper curves over `k` with group `H` and
prime `ℓ` invertible in `k`, `Module.finrank ℚ_[ℓ] (invariantsSubmodule (act.picardTateRatRep ℓ) ⊤) = 2 * genus gX`. -/
theorem finrank_invariants_picardTateRat_eq_two_mul_genus
    {k : Type u} [Field k] [IsAlgClosed k] (ℓ : ℕ) [Fact ℓ.Prime] (hℓk : (ℓ : k) ≠ 0)
    {C X : Scheme.{u}}
    (g : C ⟶ Spec (.of k)) (gX : X ⟶ Spec (.of k))
    [IsCurve k g] [Smooth g] [IsProper g]
    [IsCurve k gX] [Smooth gX] [IsProper gX]
    (π : C ⟶ X) [IsDominant π] [IsFinite π] (hπ : π ≫ gX = g)
    {H : Type*} [Group H] [Fintype H] (act : CurveAutAction g H)
    (hinv : ∀ h : H, (act.iso h).hom ≫ π = π)
    (heL : letI : MulSemiringAction H C.functionField := act.fieldMulSemiringAction
      ∃ eL : X.functionField ≃+* FixedPoints.subfield H C.functionField,
        ∀ z : X.functionField,
          ((eL z : FixedPoints.subfield H C.functionField) : C.functionField) =
            (Scheme.Hom.functionFieldMap π).hom z) :
    Module.finrank ℚ_[ℓ] (Swan.invariantsSubmodule (act.picardTateRatRep ℓ) ⊤) = 2 * genus gX := by
  classical
  let ι : picardTateRat X ℓ →ₗ[ℚ_[ℓ]] picardTateRat C ℓ :=
    picardTateRatMap (Stacks.Picard.schemePullbackClassHom π)
  let p : picardTateRat C ℓ →ₗ[ℚ_[ℓ]] picardTateRat X ℓ :=
    picardTateRatMap (picPushforward g gX π hπ act hinv heL)
  have hpi : p.comp ι = (Fintype.card H : ℚ_[ℓ]) • LinearMap.id := by
    have hInt : (picardTateInt.map (ℓ := ℓ) (picPushforward g gX π hπ act hinv heL)).comp
        (picardTateInt.map (ℓ := ℓ) (Stacks.Picard.schemePullbackClassHom π)) =
        Fintype.card H • LinearMap.id := by
      rw [← picardTateInt.map_comp, picPushforward_comp_pullback g gX π hπ act hinv heL,
        picardTateInt.map_nsmul_hom, picardTateInt.map_id]
    refine LinearMap.ext fun v => ?_
    induction v using TensorProduct.inductionOn with
    | tmul a x =>
      simp only [p, ι, picardTateRatMap, LinearMap.comp_apply, LinearMap.baseChange_tmul,
        LinearMap.smul_apply, LinearMap.id_apply]
      have hx := LinearMap.congr_fun hInt x
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at hx
      rw [hx, TensorProduct.tmul_smul, Nat.cast_smul_eq_nsmul]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have hip : ι.comp p = ∑ h : H, act.picardTateRatRep ℓ h := by
    have hInt : (picardTateInt.map (ℓ := ℓ) (Stacks.Picard.schemePullbackClassHom π)).comp
        (picardTateInt.map (ℓ := ℓ) (picPushforward g gX π hπ act hinv heL)) =
        ∑ h : H, picardTateInt.map (ℓ := ℓ) (Stacks.Picard.schemePullbackClassHom (act.iso h⁻¹).hom) := by
      rw [← picardTateInt.map_comp, pullback_comp_picPushforward g gX π hπ act hinv heL]
      have hsum : ∀ (s : Finset H),
          picardTateInt.map (ℓ := ℓ) (∑ h ∈ s, Stacks.Picard.schemePullbackClassHom (act.iso h⁻¹).hom) =
          ∑ h ∈ s, picardTateInt.map (ℓ := ℓ) (Stacks.Picard.schemePullbackClassHom (act.iso h⁻¹).hom) := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          rw [Finset.sum_empty, Finset.sum_empty]
          exact LinearMap.ext fun _ => picardTateInt.ext fun _ => Subtype.ext rfl
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, picardTateInt.map_add_hom, ih]
      exact hsum Finset.univ
    refine LinearMap.ext fun v => ?_
    induction v using TensorProduct.inductionOn with
    | tmul a x =>
      simp only [p, ι, picardTateRatMap, LinearMap.comp_apply, LinearMap.baseChange_tmul,
        LinearMap.sum_apply, CurveAutAction.picardTateRatRep]
      have hx := LinearMap.congr_fun hInt x
      simp only [LinearMap.comp_apply, LinearMap.sum_apply] at hx
      rw [hx, TensorProduct.tmul_sum]
      rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have hcard_ne : (Nat.card (⊤ : Subgroup H) : ℚ_[ℓ]) ≠ 0 := by
    have hpos : 0 < Nat.card (⊤ : Subgroup H) := Nat.card_pos
    exact Nat.cast_ne_zero.mpr hpos.ne'
  have hcardH_ne : (Fintype.card H : ℚ_[ℓ]) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  let p' : picardTateRat C ℓ →ₗ[ℚ_[ℓ]] picardTateRat X ℓ := (Fintype.card H : ℚ_[ℓ])⁻¹ • p
  have hp'i : p'.comp ι = LinearMap.id := by
    refine LinearMap.ext fun v => ?_
    simp only [p', LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply]
    have h1 := LinearMap.congr_fun hpi v
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at h1
    rw [h1, smul_smul, inv_mul_cancel₀ hcardH_ne, one_smul]
  have hι_inj : Function.Injective ι := Function.LeftInverse.injective fun v => by
    simpa [LinearMap.comp_apply] using LinearMap.congr_fun hp'i v
  have havg_eq : ι.comp p' = Swan.avgProj (act.picardTateRatRep ℓ) ⊤ hcard_ne := by
    rw [Swan.avgProj_eq_sum]
    have hcard_top : Nat.card (⊤ : Subgroup H) = Fintype.card H := by
      rw [Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card]
    rw [hcard_top]
    have hsum_top : ∑ h : (⊤ : Subgroup H), act.picardTateRatRep ℓ h =
        ∑ h : H, act.picardTateRatRep ℓ h :=
      Fintype.sum_equiv Subgroup.topEquiv.toEquiv _ _ fun _ => rfl
    rw [hsum_top, ← hip, LinearMap.comp_smul]
  have hrange : LinearMap.range ι = Swan.invariantsSubmodule (act.picardTateRatRep ℓ) ⊤ := by
    rw [← Swan.range_avgProj_eq_invariants (act.picardTateRatRep ℓ) ⊤ hcard_ne, ← havg_eq]
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact ⟨ι x, by
        have h1 := LinearMap.congr_fun hp'i x
        simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1 ⊢
        rw [h1]⟩
    · rintro _ ⟨v, rfl⟩
      exact ⟨p' v, rfl⟩
  let e : picardTateRat X ℓ ≃ₗ[ℚ_[ℓ]] Swan.invariantsSubmodule (act.picardTateRatRep ℓ) ⊤ :=
    (LinearEquiv.ofInjective ι hι_inj).trans (LinearEquiv.ofEq _ _ hrange)
  rw [← e.finrank_eq]
  exact (finrank_picardTateRat ℓ hℓk gX).2

/-- **Galois-averaged Lefschetz sum over any finite group `H` of automorphisms of a smooth proper curve**:
`∑_{h ≠ 1} (2 - Tr(h | picardTateRat C ℓ)) = ∑_{h ≠ 1} ∑_{y ∈ fixedClosedPoints h} i_y(h)`. -/
theorem sum_two_sub_trace_picardTateRat_eq_sum_fixedPointMult
    {k : Type u} [Field k] [IsAlgClosed k] (ℓ : ℕ) [Fact ℓ.Prime] (hℓk : (ℓ : k) ≠ 0)
    {C : Scheme.{u}} (g : C ⟶ Spec (.of k)) [IsCurve k g] [Smooth g] [IsProper g]
    {H : Type*} [Group H] [Fintype H] (act : CurveAutAction g H) :
    letI := Classical.decEq H
    ∑ h ∈ (Finset.univ : Finset H).erase 1,
      ((2 : ℚ_[ℓ]) - LinearMap.trace ℚ_[ℓ] (picardTateRat C ℓ) (act.picardTateRatRep ℓ h)) =
    ∑ h ∈ (Finset.univ : Finset H).erase 1,
      if hh : h = 1 then (0 : ℚ_[ℓ]) else
        ((∑ y ∈ (fixedClosedPoints g (act.iso h) (act.comp_struct h)
              (fun heq => hh (act.faithful (heq.trans act.iso_one.symm)))).attach,
            curveFixedPointMult g (act.iso h) (act.comp_struct h) y.1
              ((mem_fixedClosedPoints g (act.iso h) (act.comp_struct h) _ y.1).mp y.2) : ℕ) : ℚ_[ℓ]) := by
  classical
  -- Construct the quotient curve `π : C ⟶ X = C / H`!
  obtain ⟨X, gX, hC_X, hS_X, hP_X, π, hDom, hFin, hπ, hinv, hdeg, hdf, heL⟩ :=
    exists_quotient_curve g act
  let _ : IsCurve k gX := hC_X
  let _ : Smooth gX := hS_X
  let _ : IsProper gX := hP_X
  let _ : IsDominant π := hDom
  let _ : IsFinite π := hFin
  let _ := locallyOfFiniteType_of_isCurve_comp k g gX π hπ
  have : Module.Finite ℚ_[ℓ] (picardTateRat C ℓ) := (finrank_picardTateRat ℓ hℓk g).1
  -- Step 1: Compute the LHS via `Swan.trace_idempotent` + `finrank_invariants_picardTateRat_eq_two_mul_genus`!
  have hcard_top : Nat.card (⊤ : Subgroup H) = Fintype.card H := by
    rw [Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card]
  have hcard_ne : (Nat.card (⊤ : Subgroup H) : ℚ_[ℓ]) ≠ 0 := by
    rw [hcard_top]; exact Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have htr_avg := Swan.trace_idempotent
    (Swan.avgProj (act.picardTateRatRep ℓ) ⊤ hcard_ne)
    (Swan.avgProj_idempotent (act.picardTateRatRep ℓ) ⊤ hcard_ne)
  rw [Swan.range_avgProj_eq_invariants,
    finrank_invariants_picardTateRat_eq_two_mul_genus ℓ hℓk g gX π hπ act hinv heL,
    Swan.avgProj_eq_sum, LinearMap.map_smul, map_sum, smul_eq_mul, hcard_top] at htr_avg
  have hsum_tr : ∑ h : H, LinearMap.trace ℚ_[ℓ] (picardTateRat C ℓ) (act.picardTateRatRep ℓ h) =
      (Fintype.card H : ℚ_[ℓ]) * (2 * genus gX : ℚ_[ℓ]) := by
    have hsum_top : ∑ h : (⊤ : Subgroup H),
        LinearMap.trace ℚ_[ℓ] (picardTateRat C ℓ) (act.picardTateRatRep ℓ h) =
        ∑ h : H, LinearMap.trace ℚ_[ℓ] (picardTateRat C ℓ) (act.picardTateRatRep ℓ h) :=
      Fintype.sum_equiv Subgroup.topEquiv.toEquiv _ _ fun _ => rfl
    rw [hsum_top] at htr_avg
    have hcardH_ne : (Fintype.card H : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    calc ∑ h : H, LinearMap.trace ℚ_[ℓ] (picardTateRat C ℓ) (act.picardTateRatRep ℓ h)
        = (Fintype.card H : ℚ_[ℓ]) * ((Fintype.card H : ℚ_[ℓ])⁻¹ *
            ∑ h : H, LinearMap.trace ℚ_[ℓ] (picardTateRat C ℓ) (act.picardTateRatRep ℓ h)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hcardH_ne, one_mul]
      _ = (Fintype.card H : ℚ_[ℓ]) * (2 * genus gX : ℚ_[ℓ]) := by rw [htr_avg]; push_cast; ring
  have htr_one : LinearMap.trace ℚ_[ℓ] (picardTateRat C ℓ) (act.picardTateRatRep ℓ 1) =
      (2 * genus g : ℚ_[ℓ]) := by
    rw [map_one, LinearMap.trace_one, (finrank_picardTateRat ℓ hℓk g).2]
    push_cast; ring
  have hsplit_tr : ∑ h ∈ (Finset.univ : Finset H).erase 1,
      LinearMap.trace ℚ_[ℓ] (picardTateRat C ℓ) (act.picardTateRatRep ℓ h) =
      (Fintype.card H : ℚ_[ℓ]) * (2 * genus gX : ℚ_[ℓ]) - (2 * genus g : ℚ_[ℓ]) := by
    have h1 := Finset.add_sum_erase Finset.univ
      (fun h : H => LinearMap.trace ℚ_[ℓ] (picardTateRat C ℓ) (act.picardTateRatRep ℓ h))
      (Finset.mem_univ 1)
    rw [htr_one, hsum_tr] at h1
    linear_combination h1
  have hLHS_eq : ∑ h ∈ (Finset.univ : Finset H).erase 1,
      ((2 : ℚ_[ℓ]) - LinearMap.trace ℚ_[ℓ] (picardTateRat C ℓ) (act.picardTateRatRep ℓ h)) =
      (((2 * (genus g : ℤ) - 2) - (2 * (genus gX : ℤ) - 2) * (Fintype.card H : ℤ)) : ℚ_[ℓ]) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 1),
      Finset.card_univ, nsmul_eq_mul, hsplit_tr]
    have hpos : 1 ≤ Fintype.card H := Fintype.card_pos
    rw [Nat.cast_sub hpos, Nat.cast_one]
    push_cast
    ring
  -- Step 2: Apply Riemann–Hurwitz + `galois_fiber_structure`!
  have : IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop) :=
    isIso_globalSections_of_smoothProperCurve g
  have : IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ gX.appTop) :=
    isIso_globalSections_of_smoothProperCurve gX
  have hRH := two_mul_genus_sub_two_eq_degreeOver_mul_add_finsum g gX π hπ hdf
  rw [hdeg] at hRH
  obtain ⟨_, _, hLoc⟩ := galois_fiber_structure g gX π hπ act hinv heL
  have hRH_diff : (2 * (genus g : ℤ) - 2) - (2 * (genus gX : ℤ) - 2) * (Fintype.card H : ℤ) =
      ((∑ᶠ y : Stacks.Zeta.ClosedPoint C,
        ∑ h ∈ (Finset.univ : Finset (act.stabilizer y)).filter (fun h => h ≠ 1),
          curveFixedPointMult g (act.iso h.1) (act.comp_struct h.1) y h.2 : ℕ) : ℤ) := by
    have hsub : (2 * (genus g : ℤ) - 2) - (2 * (genus gX : ℤ) - 2) * (Fintype.card H : ℤ) = _ :=
      sub_eq_of_eq_add' hRH
    rw [hsub]
    congr 1
    refine finsum_congr fun y => ?_
    rw [finrank_residueField_of_isClosed g y, mul_one]
    convert (hLoc y).2
  -- Step 3: Swap the double sum over `y : ClosedPoint C` and `h ∈ H \ {1}`!
  let F : H → Finset (Stacks.Zeta.ClosedPoint C) := fun h =>
    if hh : h = 1 then ∅ else
      fixedClosedPoints g (act.iso h) (act.comp_struct h)
        (fun heq => hh (act.faithful (heq.trans act.iso_one.symm)))
  let allFix : Finset (Stacks.Zeta.ClosedPoint C) :=
    ((Finset.univ : Finset H).erase 1).biUnion F
  have hmem_F : ∀ (h : H) (hh : h ≠ 1) (y : Stacks.Zeta.ClosedPoint C),
      y ∈ F h ↔ (act.iso h).hom.base y.1 = y.1 := fun h hh y => by
    simp only [F, hh, ↓reduceDIte]
    exact mem_fixedClosedPoints g (act.iso h) (act.comp_struct h) _ y
  have hterm_y : ∀ y : Stacks.Zeta.ClosedPoint C,
      ∑ h ∈ (Finset.univ : Finset (act.stabilizer y)).filter (fun h => h ≠ 1),
        curveFixedPointMult g (act.iso h.1) (act.comp_struct h.1) y h.2 =
      ∑ h ∈ (Finset.univ : Finset H).erase 1,
        if hy : (act.iso h).hom.base y.1 = y.1 then
          curveFixedPointMult g (act.iso h) (act.comp_struct h) y hy
        else 0 := fun y => by
    have hfilt : ∑ h ∈ (Finset.univ : Finset H).erase 1,
          (if hy : (act.iso h).hom.base y.1 = y.1 then
            curveFixedPointMult g (act.iso h) (act.comp_struct h) y hy
          else 0) =
        ∑ h ∈ ((Finset.univ : Finset H).erase 1).filter (fun h => (act.iso h).hom.base y.1 = y.1),
          (if hy : (act.iso h).hom.base y.1 = y.1 then
            curveFixedPointMult g (act.iso h) (act.comp_struct h) y hy
          else 0) := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun h hh hnot => ?_).symm
      exact dite_eq_right_iff.mpr fun hfix => absurd (Finset.mem_filter.mpr ⟨hh, hfix⟩) hnot
    rw [hfilt]
    refine Finset.sum_bij (fun h _ => h.1) ?_ ?_ ?_ ?_
    · intro h hh
      rw [Finset.mem_filter] at hh ⊢
      exact ⟨Finset.mem_erase.mpr ⟨fun h1 => hh.2 (Subtype.ext h1), Finset.mem_univ _⟩, h.2⟩
    · intro h₁ _ h₂ _ heq; exact Subtype.ext heq
    · intro h hh
      rw [Finset.mem_filter, Finset.mem_erase] at hh
      exact ⟨⟨h, hh.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h1 =>
        hh.1.1 (congrArg Subtype.val h1)⟩, rfl⟩
    · intro h _
      exact (dite_eq_left_iff.mpr fun hbad => absurd h.2 hbad).symm
  have hsupp_allFix : ∀ y : Stacks.Zeta.ClosedPoint C,
      y ∉ allFix →
      (∑ h ∈ (Finset.univ : Finset H).erase 1,
        if hy : (act.iso h).hom.base y.1 = y.1 then
          curveFixedPointMult g (act.iso h) (act.comp_struct h) y hy
        else 0) = 0 := fun y hy => by
    refine Finset.sum_eq_zero fun h hh => ?_
    have hh1 : h ≠ 1 := (Finset.mem_erase.mp hh).1
    exact dite_eq_right_iff.mpr fun hfix =>
      absurd (Finset.mem_biUnion.mpr ⟨h, hh, (hmem_F h hh1 y).mpr hfix⟩) hy
  have hfinsum_eq :
      (∑ᶠ y : Stacks.Zeta.ClosedPoint C,
        ∑ h ∈ (Finset.univ : Finset (act.stabilizer y)).filter (fun h => h ≠ 1),
          curveFixedPointMult g (act.iso h.1) (act.comp_struct h.1) y h.2) =
      ∑ h ∈ (Finset.univ : Finset H).erase 1,
        ∑ y ∈ F h,
          if hy : (act.iso h).hom.base y.1 = y.1 then
            curveFixedPointMult g (act.iso h) (act.comp_struct h) y hy
          else 0 := by
    simp_rw [hterm_y]
    rw [finsum_eq_sum_of_support_subset _ (s := allFix) (fun y hy => by
      by_contra hnot
      exact hy (hsupp_allFix y hnot))]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h hh => ?_
    have hh1 : h ≠ 1 := (Finset.mem_erase.mp hh).1
    refine (Finset.sum_subset (Finset.subset_biUnion_of_mem F hh) fun y _ hyF => ?_).symm
    exact dite_eq_right_iff.mpr fun hfix => absurd ((hmem_F h hh1 y).mpr hfix) hyF
  have hcast :
      (((2 * (genus g : ℤ) - 2) - (2 * (genus gX : ℤ) - 2) * (Fintype.card H : ℤ)) : ℚ_[ℓ]) =
      ((∑ h ∈ (Finset.univ : Finset H).erase 1,
          ∑ y ∈ F h,
            if hy : (act.iso h).hom.base y.1 = y.1 then
              curveFixedPointMult g (act.iso h) (act.comp_struct h) y hy
            else 0 : ℕ) : ℚ_[ℓ]) := by
    have hZ : (2 * (genus g : ℤ) - 2) - (2 * (genus gX : ℤ) - 2) * (Fintype.card H : ℤ) =
        ((∑ h ∈ (Finset.univ : Finset H).erase 1,
            ∑ y ∈ F h,
              if hy : (act.iso h).hom.base y.1 = y.1 then
                curveFixedPointMult g (act.iso h) (act.comp_struct h) y hy
              else 0 : ℕ) : ℤ) :=
      hRH_diff.trans (congrArg Nat.cast hfinsum_eq)
    exact_mod_cast hZ
  rw [hLHS_eq, hcast, Nat.cast_sum]
  refine Finset.sum_congr rfl fun h hh => ?_
  have hh1 : h ≠ 1 := (Finset.mem_erase.mp hh).1
  simp only [hh1, ↓reduceDIte]
  congr 1
  have hF_eq : F h = fixedClosedPoints g (act.iso h) (act.comp_struct h)
      (fun heq => hh1 (act.faithful (heq.trans act.iso_one.symm))) := by
    simp only [F, hh1, ↓reduceDIte]
  rw [hF_eq]
  refine (Finset.sum_attach _ _).symm.trans ?_
  refine Finset.sum_congr rfl fun y _ => ?_
  have hy := (mem_fixedClosedPoints g (act.iso h) (act.comp_struct h) _ y.1).mp y.2
  simp only [hy, ↓reduceDIte]

end GaloisGeometryAndInvariants

/-! ## Section 4: Curve Lefschetz Fixed-Point Formula (Proper and Open Excision) -/

section CurveLefschetzFormula

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open scoped TensorProduct

universe u

/-- Iterated composition of a scheme automorphism: `iterIso φ n = φ^n`. -/
def iterIso {C : Scheme.{u}} (φ : C ≅ C) : ℕ → (C ≅ C)
  | 0 => Iso.refl C
  | n + 1 => iterIso φ n ≪≫ φ

@[simp]
lemma iterIso_zero {C : Scheme.{u}} (φ : C ≅ C) : iterIso φ 0 = Iso.refl C := rfl

lemma iterIso_one {C : Scheme.{u}} (φ : C ≅ C) : iterIso φ 1 = φ :=
  Iso.ext (Category.id_comp φ.hom)

lemma iterIso_succ {C : Scheme.{u}} (φ : C ≅ C) (n : ℕ) :
    iterIso φ (n + 1) = iterIso φ n ≪≫ φ := rfl

lemma iterIso_add {C : Scheme.{u}} (φ : C ≅ C) (a b : ℕ) :
    iterIso φ (a + b) = iterIso φ a ≪≫ iterIso φ b := by
  induction b with
  | zero => exact Iso.ext (Category.comp_id _).symm
  | succ b ih =>
    rw [Nat.add_succ, iterIso_succ, iterIso_succ, ih]
    exact Iso.ext (Category.assoc _ _ _)

lemma iterIso_add_comm_hom {C : Scheme.{u}} (φ : C ≅ C) (a b : ℕ) :
    (iterIso φ (a + b)).hom = (iterIso φ b).hom ≫ (iterIso φ a).hom := by
  rw [add_comm, iterIso_add]; rfl

lemma iterIso_refl {C : Scheme.{u}} (n : ℕ) : iterIso (Iso.refl C) n = Iso.refl C := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterIso_succ, ih]; exact Iso.ext (Category.id_comp _)

lemma iterIso_mul {C : Scheme.{u}} (φ : C ≅ C) (a b : ℕ) :
    iterIso φ (a * b) = iterIso (iterIso φ a) b := by
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.mul_succ, iterIso_add, iterIso_succ, ih]

lemma iterIso_mod {C : Scheme.{u}} {φ : C ≅ C} {m : ℕ} (hm : iterIso φ m = Iso.refl C) (r : ℕ) :
    iterIso φ (r % m) = iterIso φ r := by
  conv_rhs => rw [← Nat.div_add_mod r m]
  rw [iterIso_add, iterIso_mul, hm, iterIso_refl]
  exact Iso.ext (Category.id_comp _).symm

lemma iterIso_comp_struct {k : Type u} [Field k] {C : Scheme.{u}} {g : C ⟶ Spec (.of k)}
    {φ : C ≅ C} (hφ : φ.hom ≫ g = g) (n : ℕ) :
    (iterIso φ n).hom ≫ g = g := by
  induction n with
  | zero => exact Category.id_comp g
  | succ n ih =>
    change (iterIso φ n).hom ≫ φ.hom ≫ g = g
    rw [hφ, ih]

lemma iterIso_pred_eq_symm {C : Scheme.{u}} {φ : C ≅ C} {m : ℕ} (hm : 0 < m)
    (hord : iterIso φ m = Iso.refl C) :
    iterIso φ (m - 1) = φ.symm := by
  have h1 : iterIso φ (m - 1) ≪≫ φ = Iso.refl C := by
    rw [← iterIso_succ, Nat.sub_add_cancel hm, hord]
  apply Iso.ext
  have hhom : (iterIso φ (m - 1)).hom ≫ φ.hom = 𝟙 C := congrArg Iso.hom h1
  rw [← Category.comp_id (iterIso φ (m - 1)).hom, ← φ.hom_inv_id, ← Category.assoc, hhom,
    Category.id_comp]
  rfl

/-- Cyclic faithful `CurveAutAction` generated by an automorphism `φ` of minimal order `n > 0`. -/
def cyclicAutAction {k : Type u} [Field k] {C : Scheme.{u}} (g : C ⟶ Spec (.of k))
    (φ : C ≅ C) (hφ : φ.hom ≫ g = g) {n : ℕ} (hn : 0 < n)
    (hord : iterIso φ n = Iso.refl C)
    (hmin : ∀ r : ℕ, 0 < r → r < n → iterIso φ r ≠ Iso.refl C) :
    CurveAutAction g (Multiplicative (ZMod n)) :=
  haveI : NeZero n := ⟨hn.ne'⟩
  { iso := fun x => iterIso φ (Multiplicative.toAdd x).val
    comp_struct := fun x => iterIso_comp_struct hφ _
    iso_one := by
      change iterIso φ (0 : ZMod n).val = Iso.refl C
      rw [ZMod.val_zero]; rfl
    iso_mul := fun x y => by
      change (iterIso φ (Multiplicative.toAdd x + Multiplicative.toAdd y).val).hom =
        (iterIso φ (Multiplicative.toAdd y).val).hom ≫ (iterIso φ (Multiplicative.toAdd x).val).hom
      rw [ZMod.val_add, iterIso_mod hord, iterIso_add_comm_hom]
    faithful := fun x y heq => by
      have : NeZero n := ⟨hn.ne'⟩
      dsimp only at heq
      set a := Multiplicative.toAdd x
      set b := Multiplicative.toAdd y
      have hval : a.val = b.val := by
        rcases le_total a.val b.val with hab | hba
        · have hsub : iterIso φ (b.val - a.val) = Iso.refl C := by
            have h1 : iterIso φ a.val ≪≫ iterIso φ (b.val - a.val) = iterIso φ a.val := by
              rw [← iterIso_add, Nat.add_sub_of_le hab, ← heq]
            apply Iso.ext
            have hhom := congrArg Iso.hom h1
            exact (cancel_epi (iterIso φ a.val).hom).mp (hhom.trans (Category.comp_id _).symm)
          by_contra hne
          exact hmin (b.val - a.val) (by omega) (by have := b.val_lt; omega) hsub
        · have hsub : iterIso φ (a.val - b.val) = Iso.refl C := by
            have h1 : iterIso φ b.val ≪≫ iterIso φ (a.val - b.val) = iterIso φ b.val := by
              rw [← iterIso_add, Nat.add_sub_of_le hba, heq]
            apply Iso.ext
            have hhom := congrArg Iso.hom h1
            exact (cancel_epi (iterIso φ b.val).hom).mp (hhom.trans (Category.comp_id _).symm)
          by_contra hne
          exact hmin (a.val - b.val) (by omega) (by have := a.val_lt; omega) hsub
      exact Multiplicative.toAdd.injective (ZMod.val_injective n hval) }

/-- Pullback along any `k`-automorphism preserves the Picard degree of every line bundle. -/
lemma picardDegree_schemePullbackClass_iso
    {k : Type u} [Field k] [IsAlgClosed k] {C : Scheme.{u}} (g : C ⟶ Spec (.of k))
    [IsCurve k g] [Smooth g] [IsProper g]
    (φ : C ≅ C) (c : Stacks.Picard.ofScheme C) :
    Stacks.Picard.picardDegree g (Stacks.Zeta.topologicalKrullDim_le_one g)
      (Stacks.Picard.schemePullbackClass φ.hom c) =
      Stacks.Picard.picardDegree g (Stacks.Zeta.topologicalKrullDim_le_one g) c := by
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian g
  obtain ⟨D, rfl⟩ := Stacks.Zeta.exists_divisorClass_eq g c
  change Stacks.Picard.picardDegree g (Stacks.Zeta.topologicalKrullDim_le_one g)
      (Stacks.Picard.schemePullbackClassHom φ.hom (Stacks.Zeta.divisorClass g D)) = _
  induction D using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero]
  | add D₁ D₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
  | single y n =>
    rw [Stacks.Zeta.divisorClass_single, map_zsmul, map_zsmul, map_zsmul]
    congr 1
    change Stacks.Picard.picardDegree g (Stacks.Zeta.topologicalKrullDim_le_one g)
        (Stacks.Picard.schemePullbackClass φ.hom (Stacks.Zeta.pointClass g y)) = _
    rw [Stacks.Zeta.schemePullbackClass_pointClass g φ y,
      Stacks.Zeta.picardDegree_pointClass, Stacks.Zeta.picardDegree_pointClass]

/-- Functoriality of `picardTateRatMap` on iterated automorphisms: `(φ^r)^* = (φ^*)^r`. -/
lemma picardTateRatMap_iterIso
    {C : Scheme.{u}} (ℓ : ℕ) [Fact ℓ.Prime] (φ : C ≅ C) (r : ℕ) :
    picardTateRatMap (ℓ := ℓ) (Stacks.Picard.schemePullbackClassHom (iterIso φ r).hom) =
      (picardTateRatMap (ℓ := ℓ) (Stacks.Picard.schemePullbackClassHom φ.hom)) ^ r := by
  induction r with
  | zero =>
    change picardTateRatMap (ℓ := ℓ) (Stacks.Picard.schemePullbackClassHom (𝟙 C)) = 1
    have hid : Stacks.Picard.schemePullbackClassHom (𝟙 C) = AddMonoidHom.id _ := by
      ext c; exact Stacks.Picard.schemePullbackClass_id C c
    rw [hid, picardTateRatMap, picardTateInt.map_id]
    refine LinearMap.ext fun x => TensorProduct.inductionOn x (fun r m => by simp)
      (fun a b ha hb => by
        change (LinearMap.baseChange ℚ_[ℓ] LinearMap.id) (a + b) = a + b
        rw [map_add]
        exact congrArg₂ (· + ·) ha hb)
  | succ r ih =>
    rw [iterIso_succ, pow_succ, ← ih]
    have hcomp : Stacks.Picard.schemePullbackClassHom ((iterIso φ r).hom ≫ φ.hom) =
        (Stacks.Picard.schemePullbackClassHom (iterIso φ r).hom).comp
          (Stacks.Picard.schemePullbackClassHom φ.hom) := by
      ext c
      exact (Stacks.Picard.schemePullbackClass_comp (iterIso φ r).hom φ.hom c).symm
    change picardTateRatMap (ℓ := ℓ) (Stacks.Picard.schemePullbackClassHom ((iterIso φ r).hom ≫ φ.hom)) = _
    rw [hcomp, picardTateRatMap, picardTateInt.map_comp]
    exact LinearMap.baseChange_comp _ _

/-- **Cyclotomic Galois Invariance of the Trace on `T_ℓ(Pic⁰(C))`**:
if `φ^m = id` (`m > 0`) and `Nat.Coprime r m`, then `Tr((φ^r)^* | H¹) = Tr(φ^* | H¹)`. -/
theorem trace_iterIso_eq_of_coprime
    {k : Type u} [Field k] [IsAlgClosed k] (p ℓ : ℕ) [hp : Fact p.Prime] [hℓ : Fact ℓ.Prime]
    [CharP k p] (hpℓ : p ≠ ℓ)
    {C : Scheme.{u}} (g : C ⟶ Spec (.of k)) [IsCurve k g] [Smooth g] [IsProper g]
    (φ : C ≅ C) (hφ : φ.hom ≫ g = g) {m : ℕ} (hm : 0 < m)
    (hord : iterIso φ m = Iso.refl C) {r : ℕ} (hcop : Nat.Coprime r m) :
    LinearMap.trace ℚ_[ℓ] (picardTateRat C ℓ)
        (picardTateRatMap (ℓ := ℓ) (Stacks.Picard.schemePullbackClassHom (iterIso φ r).hom)) =
      LinearMap.trace ℚ_[ℓ] (picardTateRat C ℓ)
        (picardTateRatMap (ℓ := ℓ) (Stacks.Picard.schemePullbackClassHom φ.hom)) := by
  have hℓk : (ℓ : k) ≠ 0 := by
    intro h0
    exact hpℓ ((Nat.prime_dvd_prime_iff_eq hp.out hℓ.out).mp ((CharP.cast_eq_zero_iff k p ℓ).mp h0))
  have : Module.Finite ℚ_[ℓ] (picardTateRat C ℓ) := (finrank_picardTateRat ℓ hℓk g).1
  let u : (Stacks.Picard.picardDegree g (Stacks.Zeta.topologicalKrullDim_le_one g)).ker →+
      (Stacks.Picard.picardDegree g (Stacks.Zeta.topologicalKrullDim_le_one g)).ker :=
    { toFun := fun c => ⟨Stacks.Picard.schemePullbackClass φ.hom c.1, by
        rw [AddMonoidHom.mem_ker, picardDegree_schemePullbackClass_iso g φ c.1]
        exact c.2⟩
      map_zero' := Subtype.ext (map_zero (Stacks.Picard.schemePullbackClassHom φ.hom))
      map_add' := fun a b => Subtype.ext (map_add (Stacks.Picard.schemePullbackClassHom φ.hom) a.1 b.1) }
  have hu : ∀ c, (u c : Stacks.Picard.ofScheme C) = Stacks.Picard.schemePullbackClass φ.hom c.1 :=
    fun _ => rfl
  obtain ⟨χ, F, _, _, hFχ, hFlev⟩ := exists_rat_charpoly_picard_endo p ℓ hpℓ g φ.hom hφ u hu
  obtain ⟨hchar, _⟩ := charpoly_and_trace_picardTateRatMap ℓ hℓk g
    (Stacks.Picard.schemePullbackClassHom φ.hom) u hu hFlev
  let T : Module.End ℚ_[ℓ] (picardTateRat C ℓ) :=
    picardTateRatMap (ℓ := ℓ) (Stacks.Picard.schemePullbackClassHom φ.hom)
  have hTm : T ^ m = 1 := by
    rw [← picardTateRatMap_iterIso ℓ φ m, hord]
    exact picardTateRatMap_iterIso ℓ φ 0
  have hTchar : T.charpoly = χ.map (algebraMap ℚ ℚ_[ℓ]) := by
    rw [hchar inferInstance inferInstance, hFχ]
  rw [picardTateRatMap_iterIso ℓ φ r]
  exact trace_pow_eq_of_coprime_of_rat_charpoly T hm hTm hTchar hcop

/-- For any finite-order automorphism `φ`, `Tr((φ⁻¹)^* | H¹) = Tr(φ^* | H¹)`. -/
lemma trace_symm_eq_of_finite_order
    {k : Type u} [Field k] [IsAlgClosed k] (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime]
    [CharP k p] (hpℓ : p ≠ ℓ)
    {C : Scheme.{u}} (g : C ⟶ Spec (.of k)) [IsCurve k g] [Smooth g] [IsProper g]
    (φ : C ≅ C) (hφ : φ.hom ≫ g = g) {m : ℕ} (hm : 0 < m)
    (hord : iterIso φ m = Iso.refl C) :
    LinearMap.trace ℚ_[ℓ] (picardTateRat C ℓ)
        (picardTateRatMap (ℓ := ℓ) (Stacks.Picard.schemePullbackClassHom φ.symm.hom)) =
      LinearMap.trace ℚ_[ℓ] (picardTateRat C ℓ)
        (picardTateRatMap (ℓ := ℓ) (Stacks.Picard.schemePullbackClassHom φ.hom)) := by
  have hcop : Nat.Coprime (m - 1) m := by
    rcases m with _ | m
    · omega
    · simp only [Nat.add_sub_cancel]
      exact (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right m))
  rw [← iterIso_pred_eq_symm hm hord]
  exact trace_iterIso_eq_of_coprime p ℓ hpℓ g φ hφ hm hord hcop

/-- Fixed points of `φ^r` coincide with fixed points of `φ` whenever `φ^m = id` and `gcd(r, m) = 1`. -/
lemma fixedPoint_iterIso_iff_of_coprime
    {C : Scheme.{u}} (φ : C ≅ C) {m : ℕ} (hm : 0 < m)
    (hord : iterIso φ m = Iso.refl C) {r : ℕ} (hcop : Nat.Coprime r m) (x : C) :
    (iterIso φ r).hom.base x = x ↔ φ.hom.base x = x := by
  have hiter_fix : ∀ (ψ : C ≅ C) (k : ℕ), ψ.hom.base x = x → (iterIso ψ k).hom.base x = x := by
    intro ψ k hfix
    induction k with
    | zero => rfl
    | succ k ih =>
      change ψ.hom.base ((iterIso ψ k).hom.base x) = x
      rw [ih, hfix]
  constructor
  · intro hfix_r
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | hm1
    · have hφ1 : φ = Iso.refl C := by rw [← iterIso_one φ, hord]
      rw [hφ1]; rfl
    · have : NeZero m := ⟨hm.ne'⟩
      have : Fact (1 < m) := ⟨hm1⟩
      let u : (ZMod m)ˣ := ZMod.unitOfCoprime r hcop
      let s : ℕ := ((u⁻¹ : (ZMod m)ˣ) : ZMod m).val
      have hs : (r * s) % m = 1 := by
        have hmul : ((r * s : ℕ) : ZMod m) = 1 := by
          rw [Nat.cast_mul]
          change (u : ZMod m) * ((u⁻¹ : (ZMod m)ˣ) : ZMod m).val = 1
          rw [ZMod.natCast_zmod_val, Units.mul_inv]
        have hval := congrArg ZMod.val hmul
        rw [ZMod.val_natCast, ZMod.val_one] at hval
        exact hval
      have hback : iterIso (iterIso φ r) s = φ := by
        rw [← iterIso_mul, ← iterIso_mod hord (r * s), hs, iterIso_one]
      have h := hiter_fix (iterIso φ r) s hfix_r
      rw [hback] at h
      exact h
  · exact hiter_fix φ r

/-- Fixed-point multiplicity of `φ^r` equals that of `φ` whenever `φ` has minimal order `n ≥ 2`
and `Nat.Coprime r n`. -/
lemma curveFixedPointMult_iterIso_eq_of_coprime
    {k : Type u} [Field k] [IsAlgClosed k] {C : Scheme.{u}} (g : C ⟶ Spec (.of k))
    [IsCurve k g] [Smooth g] [IsProper g]
    (φ : C ≅ C) (hφ : φ.hom ≫ g = g) {n : ℕ} (hn : 1 < n)
    (hord : iterIso φ n = Iso.refl C)
    (hmin : ∀ r : ℕ, 0 < r → r < n → iterIso φ r ≠ Iso.refl C)
    {r : ℕ} (hcop : Nat.Coprime r n)
    (y : Stacks.Zeta.ClosedPoint C) (hy : φ.hom.base y.1 = y.1)
    (hyr : (iterIso φ r).hom.base y.1 = y.1) :
    curveFixedPointMult g (iterIso φ r) (iterIso_comp_struct hφ r) y hyr =
      curveFixedPointMult g φ hφ y hy := by
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨hn⟩
  let act := cyclicAutAction g φ hφ (by omega) hord hmin
  let gen : Multiplicative (ZMod n) := Multiplicative.ofAdd (1 : ZMod n)
  have hiso_gen : act.iso gen = φ := by
    change iterIso φ (1 : ZMod n).val = φ
    rw [ZMod.val_one, iterIso_one]
  have hiso_gen_pow : act.iso (gen ^ r) = iterIso φ r := by
    change iterIso φ (r • (1 : ZMod n)).val = iterIso φ r
    rw [nsmul_eq_mul, mul_one, ZMod.val_natCast, iterIso_mod hord]
  have hgen_mem : gen ∈ act.stabilizer y := by
    change (act.iso gen).hom.base y.1 = y.1
    rw [hiso_gen]; exact hy
  let g₀ : act.stabilizer y := ⟨gen, hgen_mem⟩
  have hord_g₀ : orderOf g₀ = n := by
    have h1 : orderOf g₀ = orderOf gen := (Subgroup.orderOf_coe g₀).symm
    rw [h1]
    change orderOf (Multiplicative.ofAdd (1 : ZMod n)) = n
    rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  let _ : Algebra k (C.presheaf.stalk y.1) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop ≫ C.presheaf.germ ⊤ y.1 (Set.mem_univ _)).hom.toAlgebra
  have : IsDiscreteValuationRing (C.presheaf.stalk y.1) :=
    IsCurve.isDiscreteValuationRing_stalk_of_isClosed k g y.2
  have hmult := dvrFixedPointMult_pow_of_coprime
    (bijective_algebraMap_residueField_of_isClosed g y).2
    (act.actStalk y) (act.actStalk_injective y) g₀ r (hord_g₀.symm ▸ hcop)
  -- Relate `dvrFixedPointMult (act.actStalk y s)` to `curveFixedPointMult g (act.iso s.1)`!
  have hrel : ∀ (s : act.stabilizer y) (ψ : C ≅ C) (hψ : ψ.hom ≫ g = g)
      (hyψ : ψ.hom.base y.1 = y.1), act.iso s.1 = ψ →
      dvrFixedPointMult (act.actStalk y s) = curveFixedPointMult g ψ hψ y hyψ := by
    intro s ψ hψ hyψ hseq
    have hψ_symm : ψ.symm.hom ≫ g = g := by
      rw [← hseq, ← act.iso_inv_eq_symm]; exact act.comp_struct s.1⁻¹
    have hy_symm : ψ.symm.hom.base y.1 = y.1 := by
      rw [← hseq, ← act.iso_inv_eq_symm]; exact (act.stabilizer y).inv_mem s.2
    rw [← curveFixedPointMult_symm g ψ hψ y hyψ hψ_symm hy_symm]
    have hy_inv : (act.iso s.1⁻¹).hom.base y.1 = y.1 := (act.stabilizer y).inv_mem s.2
    change dvrFixedPointMult (stalkAlgEquivOfIso g (act.iso s.1⁻¹) (act.comp_struct s.1⁻¹) y hy_inv) =
      dvrFixedPointMult (stalkAlgEquivOfIso g ψ.symm hψ_symm y hy_symm)
    congr 1
    let _ := Stacks.Zeta.ffAlg g
    apply AlgEquiv.ext; intro a
    apply IsFractionRing.injective (C.presheaf.stalk y.1) C.functionField
    rw [← functionFieldAlgEquivOfIso_algebraMap_stalk g (act.iso s.1⁻¹) (act.comp_struct s.1⁻¹) y hy_inv a,
      ← functionFieldAlgEquivOfIso_algebraMap_stalk g ψ.symm hψ_symm y hy_symm a]
    change (Stacks.Chow.functionFieldRingEquivOfIso (act.iso s.1⁻¹)).symm _ =
      (Stacks.Chow.functionFieldRingEquivOfIso ψ.symm).symm _
    rw [act.iso_inv_eq_symm, hseq]
  rw [hrel (g₀ ^ r) (iterIso φ r) (iterIso_comp_struct hφ r) hyr hiso_gen_pow,
    hrel g₀ φ hφ hy hiso_gen] at hmult
  exact hmult

/-- **Curve Lefschetz Fixed-Point Formula in `ℚ_[ℓ]` for Finite-Order Automorphisms**:
For any non-identity finite-order `k`-automorphism `φ` of a smooth proper curve `C` over an
algebraically closed field `k` of characteristic `p ≠ ℓ`:
`2 - Tr(φ^* | H¹(C, ℚ_[ℓ])) = ∑_{y ∈ C^φ} i_y(φ)`. -/
theorem curve_lefschetz_fixed_point_rat
    {k : Type u} [Field k] [IsAlgClosed k] (p ℓ : ℕ) [hp : Fact p.Prime] [hℓ : Fact ℓ.Prime]
    [CharP k p] (hpℓ : p ≠ ℓ)
    {C : Scheme.{u}} (g : C ⟶ Spec (.of k)) [IsCurve k g] [Smooth g] [IsProper g]
    (φ : C ≅ C) (hφ : φ.hom ≫ g = g) (hφ_ne : φ ≠ Iso.refl C)
    (hfin : ∃ m : ℕ, 0 < m ∧ iterIso φ m = Iso.refl C) :
    (2 : ℚ_[ℓ]) - LinearMap.trace ℚ_[ℓ] (picardTateRat C ℓ)
        (picardTateRatMap (ℓ := ℓ) (Stacks.Picard.schemePullbackClassHom φ.hom)) =
      ((∑ y ∈ (fixedClosedPoints g φ hφ hφ_ne).attach,
          curveFixedPointMult g φ hφ y.1
            ((mem_fixedClosedPoints g φ hφ hφ_ne y.1).mp y.2) : ℕ) : ℚ_[ℓ]) := by
  classical
  have hℓk : (ℓ : k) ≠ 0 := by
    intro h0
    exact hpℓ ((Nat.prime_dvd_prime_iff_eq hp.out hℓ.out).mp ((CharP.cast_eq_zero_iff k p ℓ).mp h0))
  -- Strong induction on the minimal positive order `n` of `φ`!
  suffices hInd : ∀ (n : ℕ) (ψ : C ≅ C) (hψ : ψ.hom ≫ g = g) (hψ_ne : ψ ≠ Iso.refl C),
      0 < n → iterIso ψ n = Iso.refl C →
      (∀ r : ℕ, 0 < r → r < n → iterIso ψ r ≠ Iso.refl C) →
      (2 : ℚ_[ℓ]) - LinearMap.trace ℚ_[ℓ] (picardTateRat C ℓ)
          (picardTateRatMap (ℓ := ℓ) (Stacks.Picard.schemePullbackClassHom ψ.hom)) =
        ((∑ y ∈ (fixedClosedPoints g ψ hψ hψ_ne).attach,
            curveFixedPointMult g ψ hψ y.1
              ((mem_fixedClosedPoints g ψ hψ hψ_ne y.1).mp y.2) : ℕ) : ℚ_[ℓ]) by
    let n₀ := Nat.find hfin
    have hn₀_spec := Nat.find_spec hfin
    have hmin : ∀ r : ℕ, 0 < r → r < n₀ → iterIso φ r ≠ Iso.refl C := fun r hr hlt heq =>
      Nat.find_min hfin hlt ⟨hr, heq⟩
    exact hInd n₀ φ hφ hφ_ne hn₀_spec.1 hn₀_spec.2 hmin
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro ψ hψ hψ_ne hn_pos hord hmin
    have hn1 : 1 < n := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn_pos) with rfl | hgt
      · exfalso; exact hψ_ne ((iterIso_one ψ).symm.trans hord)
      · exact hgt
    have : NeZero n := ⟨hn_pos.ne'⟩
    have : Fact (1 < n) := ⟨hn1⟩
    let act := cyclicAutAction g ψ hψ hn_pos hord hmin
    have hsum := sum_two_sub_trace_picardTateRat_eq_sum_fixedPointMult ℓ hℓk g act
    let U : Finset (Multiplicative (ZMod n)) := (Finset.univ : Finset (Multiplicative (ZMod n))).erase 1
    let S_gen : Finset (Multiplicative (ZMod n)) :=
      U.filter (fun h => Nat.Coprime (Multiplicative.toAdd h).val n)
    let S_non : Finset (Multiplicative (ZMod n)) :=
      U.filter (fun h => ¬ Nat.Coprime (Multiplicative.toAdd h).val n)
    have hsplit_L := (Finset.sum_filter_add_sum_filter_not U
      (fun h => Nat.Coprime (Multiplicative.toAdd h).val n)
      (fun h => (2 : ℚ_[ℓ]) - LinearMap.trace ℚ_[ℓ] (picardTateRat C ℓ) (act.picardTateRatRep ℓ h))).symm
    have hsplit_R := (Finset.sum_filter_add_sum_filter_not U
      (fun h => Nat.Coprime (Multiplicative.toAdd h).val n)
      (fun h => if hh : h = 1 then (0 : ℚ_[ℓ]) else
        ((∑ y ∈ (fixedClosedPoints g (act.iso h) (act.comp_struct h)
            (fun heq => hh (act.faithful (heq.trans act.iso_one.symm)))).attach,
          curveFixedPointMult g (act.iso h) (act.comp_struct h) y.1
            ((mem_fixedClosedPoints g (act.iso h) (act.comp_struct h) _ y.1).mp y.2) : ℕ) : ℚ_[ℓ]))).symm
    -- Every non-generator `h ∈ S_non` has strictly smaller order `< n`, hence LHS = RHS by `ih`!
    have hnon_eq :
        ∑ h ∈ S_non, ((2 : ℚ_[ℓ]) - LinearMap.trace ℚ_[ℓ] (picardTateRat C ℓ) (act.picardTateRatRep ℓ h)) =
        ∑ h ∈ S_non, (if hh : h = 1 then (0 : ℚ_[ℓ]) else
          ((∑ y ∈ (fixedClosedPoints g (act.iso h) (act.comp_struct h)
              (fun heq => hh (act.faithful (heq.trans act.iso_one.symm)))).attach,
            curveFixedPointMult g (act.iso h) (act.comp_struct h) y.1
              ((mem_fixedClosedPoints g (act.iso h) (act.comp_struct h) _ y.1).mp y.2) : ℕ) : ℚ_[ℓ])) := by
      refine Finset.sum_congr rfl fun h hh => ?_
      have hhU : h ∈ U := (Finset.mem_filter.mp hh).1
      have hncop : ¬ Nat.Coprime (Multiplicative.toAdd h).val n := (Finset.mem_filter.mp hh).2
      have hh1 : h ≠ 1 := (Finset.mem_erase.mp hhU).1
      simp only [hh1, ↓reduceDIte]
      let a : ℕ := (Multiplicative.toAdd h).val
      have ha_lt : a < n := ZMod.val_lt _
      have ha_pos : 0 < a := by
        by_contra h0
        have ha0 : a = 0 := by omega
        apply hh1
        exact Multiplicative.toAdd.injective (ZMod.val_injective n (ha0.trans ZMod.val_zero.symm))
      let d := Nat.gcd a n
      have hd_gt1 : 1 < d := by
        have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right a hn_pos
        have hd_ne1 : d ≠ 1 := hncop
        omega
      let m' := n / d
      have hm'_pos : 0 < m' := Nat.div_pos (Nat.le_of_dvd hn_pos (Nat.gcd_dvd_right a n)) (by omega)
      have hm'_lt : m' < n := Nat.div_lt_self hn_pos hd_gt1
      have hord_h : iterIso (act.iso h) m' = Iso.refl C := by
        change iterIso (iterIso ψ a) m' = Iso.refl C
        rw [← iterIso_mul]
        have hmul_eq : a * m' = n * (a / d) := by
          have hd1 : d ∣ a := Nat.gcd_dvd_left a n
          have hd2 : d ∣ n := Nat.gcd_dvd_right a n
          calc a * (n / d) = (d * (a / d)) * (n / d) := by rw [Nat.mul_div_cancel' hd1]
            _ = (d * (n / d)) * (a / d) := by ring
            _ = n * (a / d) := by rw [Nat.mul_div_cancel' hd2]
        rw [hmul_eq, iterIso_mul, hord, iterIso_refl]
      have hfin_h : ∃ m : ℕ, 0 < m ∧ iterIso (act.iso h) m = Iso.refl C := ⟨m', hm'_pos, hord_h⟩
      let n' := Nat.find hfin_h
      have hn'_spec := Nat.find_spec hfin_h
      have hn'_lt : n' < n := (Nat.find_min' hfin_h ⟨hm'_pos, hord_h⟩).trans_lt hm'_lt
      have hmin' : ∀ r : ℕ, 0 < r → r < n' → iterIso (act.iso h) r ≠ Iso.refl C :=
        fun r hr hlt heq => Nat.find_min hfin_h hlt ⟨hr, heq⟩
      have hne_h : act.iso h ≠ Iso.refl C := fun heq => hh1 (act.faithful (heq.trans act.iso_one.symm))
      have hih := ih n' hn'_lt (act.iso h) (act.comp_struct h) hne_h hn'_spec.1 hn'_spec.2 hmin'
      have htr_symm : LinearMap.trace ℚ_[ℓ] (picardTateRat C ℓ) (act.picardTateRatRep ℓ h) =
          LinearMap.trace ℚ_[ℓ] (picardTateRat C ℓ)
            (picardTateRatMap (ℓ := ℓ) (Stacks.Picard.schemePullbackClassHom (act.iso h).hom)) := by
        change LinearMap.trace ℚ_[ℓ] (picardTateRat C ℓ)
            (picardTateRatMap (ℓ := ℓ) (Stacks.Picard.schemePullbackClassHom (act.iso h⁻¹).hom)) = _
        rw [act.iso_inv_eq_symm]
        exact trace_symm_eq_of_finite_order p ℓ hpℓ g (act.iso h) (act.comp_struct h) hn'_spec.1 hn'_spec.2
      rw [htr_symm]
      exact hih
    -- Cancel `S_non` from `hsum`!
    have hgen_eq :
        ∑ h ∈ S_gen, ((2 : ℚ_[ℓ]) - LinearMap.trace ℚ_[ℓ] (picardTateRat C ℓ) (act.picardTateRatRep ℓ h)) =
        ∑ h ∈ S_gen, (if hh : h = 1 then (0 : ℚ_[ℓ]) else
          ((∑ y ∈ (fixedClosedPoints g (act.iso h) (act.comp_struct h)
              (fun heq => hh (act.faithful (heq.trans act.iso_one.symm)))).attach,
            curveFixedPointMult g (act.iso h) (act.comp_struct h) y.1
              ((mem_fixedClosedPoints g (act.iso h) (act.comp_struct h) _ y.1).mp y.2) : ℕ) : ℚ_[ℓ])) := by
      have hsumU : ∑ h ∈ U,
            ((2 : ℚ_[ℓ]) - LinearMap.trace ℚ_[ℓ] (picardTateRat C ℓ) (act.picardTateRatRep ℓ h)) =
          ∑ h ∈ U, (if hh : h = 1 then (0 : ℚ_[ℓ]) else
            ((∑ y ∈ (fixedClosedPoints g (act.iso h) (act.comp_struct h)
                (fun heq => hh (act.faithful (heq.trans act.iso_one.symm)))).attach,
              curveFixedPointMult g (act.iso h) (act.comp_struct h) y.1
                ((mem_fixedClosedPoints g (act.iso h) (act.comp_struct h) _ y.1).mp y.2) : ℕ) : ℚ_[ℓ])) := by
        convert hsum
      have h1 := hsplit_L.symm.trans (hsumU.trans hsplit_R)
      change (∑ h ∈ S_gen, _) + (∑ h ∈ S_non, _) = (∑ h ∈ S_gen, _) + (∑ h ∈ S_non, _) at h1
      rw [hnon_eq] at h1
      exact add_right_cancel h1
    -- Every generator `h ∈ S_gen` has the SAME trace and SAME fixed-point multiplicity sum as `ψ`!
    have hL_const :
        ∑ h ∈ S_gen, ((2 : ℚ_[ℓ]) - LinearMap.trace ℚ_[ℓ] (picardTateRat C ℓ) (act.picardTateRatRep ℓ h)) =
        (S_gen.card : ℚ_[ℓ]) *
          ((2 : ℚ_[ℓ]) - LinearMap.trace ℚ_[ℓ] (picardTateRat C ℓ)
            (picardTateRatMap (ℓ := ℓ) (Stacks.Picard.schemePullbackClassHom ψ.hom))) := by
      have hterm : ∀ h ∈ S_gen,
          LinearMap.trace ℚ_[ℓ] (picardTateRat C ℓ) (act.picardTateRatRep ℓ h) =
          LinearMap.trace ℚ_[ℓ] (picardTateRat C ℓ)
            (picardTateRatMap (ℓ := ℓ) (Stacks.Picard.schemePullbackClassHom ψ.hom)) := by
        intro h hh
        have hcop : Nat.Coprime (Multiplicative.toAdd h).val n := (Finset.mem_filter.mp hh).2
        have htr1 : LinearMap.trace ℚ_[ℓ] (picardTateRat C ℓ) (act.picardTateRatRep ℓ h) =
            LinearMap.trace ℚ_[ℓ] (picardTateRat C ℓ)
              (picardTateRatMap (ℓ := ℓ) (Stacks.Picard.schemePullbackClassHom (act.iso h).hom)) := by
          change LinearMap.trace ℚ_[ℓ] (picardTateRat C ℓ)
              (picardTateRatMap (ℓ := ℓ) (Stacks.Picard.schemePullbackClassHom (act.iso h⁻¹).hom)) = _
          rw [act.iso_inv_eq_symm]
          have hord_h : iterIso (act.iso h) n = Iso.refl C := by
            change iterIso (iterIso ψ (Multiplicative.toAdd h).val) n = Iso.refl C
            rw [← iterIso_mul, mul_comm, iterIso_mul, hord, iterIso_refl]
          exact trace_symm_eq_of_finite_order p ℓ hpℓ g (act.iso h) (act.comp_struct h) hn_pos hord_h
        rw [htr1]
        exact trace_iterIso_eq_of_coprime p ℓ hpℓ g ψ hψ hn_pos hord hcop
      rw [Finset.sum_congr rfl fun h hh => by rw [hterm h hh], Finset.sum_const, nsmul_eq_mul]
    have hR_const :
        ∑ h ∈ S_gen, (if hh : h = 1 then (0 : ℚ_[ℓ]) else
          ((∑ y ∈ (fixedClosedPoints g (act.iso h) (act.comp_struct h)
              (fun heq => hh (act.faithful (heq.trans act.iso_one.symm)))).attach,
            curveFixedPointMult g (act.iso h) (act.comp_struct h) y.1
              ((mem_fixedClosedPoints g (act.iso h) (act.comp_struct h) _ y.1).mp y.2) : ℕ) : ℚ_[ℓ])) =
        (S_gen.card : ℚ_[ℓ]) *
          ((∑ y ∈ (fixedClosedPoints g ψ hψ hψ_ne).attach,
              curveFixedPointMult g ψ hψ y.1
                ((mem_fixedClosedPoints g ψ hψ hψ_ne y.1).mp y.2) : ℕ) : ℚ_[ℓ]) := by
      have hterm : ∀ h ∈ S_gen,
          (if hh : h = 1 then (0 : ℚ_[ℓ]) else
            ((∑ y ∈ (fixedClosedPoints g (act.iso h) (act.comp_struct h)
                (fun heq => hh (act.faithful (heq.trans act.iso_one.symm)))).attach,
              curveFixedPointMult g (act.iso h) (act.comp_struct h) y.1
                ((mem_fixedClosedPoints g (act.iso h) (act.comp_struct h) _ y.1).mp y.2) : ℕ) : ℚ_[ℓ])) =
          ((∑ y ∈ (fixedClosedPoints g ψ hψ hψ_ne).attach,
              curveFixedPointMult g ψ hψ y.1
                ((mem_fixedClosedPoints g ψ hψ hψ_ne y.1).mp y.2) : ℕ) : ℚ_[ℓ]) := by
        intro h hh
        have hh1 : h ≠ 1 := (Finset.mem_erase.mp (Finset.mem_filter.mp hh).1).1
        have hcop : Nat.Coprime (Multiplicative.toAdd h).val n := (Finset.mem_filter.mp hh).2
        simp only [hh1, ↓reduceDIte]
        congr 1
        have hfp_eq : fixedClosedPoints g (act.iso h) (act.comp_struct h)
            (fun heq => hh1 (act.faithful (heq.trans act.iso_one.symm))) =
            fixedClosedPoints g ψ hψ hψ_ne := by
          ext y
          rw [mem_fixedClosedPoints, mem_fixedClosedPoints]
          exact fixedPoint_iterIso_iff_of_coprime ψ hn_pos hord hcop y.1
        refine Finset.sum_bij (fun y _ => ⟨y.1, hfp_eq ▸ y.2⟩)
          (fun _ _ => Finset.mem_attach _ _)
          (fun a _ b _ heq => Subtype.ext (congrArg
            (Subtype.val : {y : Stacks.Zeta.ClosedPoint C // y ∈ fixedClosedPoints g ψ hψ hψ_ne} →
              Stacks.Zeta.ClosedPoint C) heq))
          (fun y _ => ⟨⟨y.1, hfp_eq.symm ▸ y.2⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩)
          fun y _ => ?_
        have hy_h := (mem_fixedClosedPoints g (act.iso h) (act.comp_struct h) _ y.1).mp y.2
        have hy_ψ := (mem_fixedClosedPoints g ψ hψ hψ_ne y.1).mp (hfp_eq ▸ y.2)
        exact curveFixedPointMult_iterIso_eq_of_coprime g ψ hψ hn1 hord hmin hcop y.1 hy_ψ hy_h
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    rw [hL_const, hR_const] at hgen_eq
    have hSgen_ne : (S_gen.card : ℚ_[ℓ]) ≠ 0 := by
      have hmem : Multiplicative.ofAdd (1 : ZMod n) ∈ S_gen := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
        · intro h1
          have h1' : (1 : ZMod n) = 0 := Multiplicative.ofAdd.injective h1
          have hval := congrArg ZMod.val h1'
          rw [ZMod.val_one, ZMod.val_zero] at hval
          omega
        · change Nat.Coprime (1 : ZMod n).val n
          rw [ZMod.val_one]
          exact Nat.coprime_one_left n
      exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨_, hmem⟩).ne'
    exact mul_left_cancel₀ hSgen_ne hgen_eq

/-- Action-form corollary of `curve_lefschetz_fixed_point_rat` for any finite faithful group action. -/
theorem curve_lefschetz_fixed_point_rat_action
    {k : Type u} [Field k] [IsAlgClosed k] (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime]
    [CharP k p] (hpℓ : p ≠ ℓ)
    {C : Scheme.{u}} (g : C ⟶ Spec (.of k)) [IsCurve k g] [Smooth g] [IsProper g]
    {G : Type*} [Group G] [Finite G] (act : CurveAutAction g G)
    {γ : G} (hγ : γ ≠ 1) :
    (2 : ℚ_[ℓ]) - LinearMap.trace ℚ_[ℓ] (picardTateRat C ℓ) (act.picardTateRatRep ℓ γ) =
      ((∑ y ∈ (fixedClosedPoints g (act.iso γ) (act.comp_struct γ)
            (fun heq => hγ (act.faithful (heq.trans act.iso_one.symm)))).attach,
          curveFixedPointMult g (act.iso γ) (act.comp_struct γ) y.1
            ((mem_fixedClosedPoints g (act.iso γ) (act.comp_struct γ) _ y.1).mp y.2) : ℕ) : ℚ_[ℓ]) := by
  have hord_pos : 0 < orderOf γ := orderOf_pos γ
  have hiter_pow : ∀ r : ℕ, iterIso (act.iso γ) r = act.iso (γ ^ r) := by
    intro r
    induction r with
    | zero => rw [iterIso_zero, pow_zero, act.iso_one]
    | succ r ih =>
      apply Iso.ext
      rw [iterIso_succ, pow_succ', act.iso_mul, ih]; rfl
  have hord : iterIso (act.iso γ) (orderOf γ) = Iso.refl C := by
    rw [hiter_pow, pow_orderOf_eq_one, act.iso_one]
  have htr_symm : LinearMap.trace ℚ_[ℓ] (picardTateRat C ℓ) (act.picardTateRatRep ℓ γ) =
      LinearMap.trace ℚ_[ℓ] (picardTateRat C ℓ)
        (picardTateRatMap (ℓ := ℓ) (Stacks.Picard.schemePullbackClassHom (act.iso γ).hom)) := by
    change LinearMap.trace ℚ_[ℓ] (picardTateRat C ℓ)
        (picardTateRatMap (ℓ := ℓ) (Stacks.Picard.schemePullbackClassHom (act.iso γ⁻¹).hom)) = _
    rw [act.iso_inv_eq_symm]
    exact trace_symm_eq_of_finite_order p ℓ hpℓ g (act.iso γ) (act.comp_struct γ) hord_pos hord
  rw [htr_symm]
  exact curve_lefschetz_fixed_point_rat p ℓ hpℓ g (act.iso γ) (act.comp_struct γ)
    (fun heq => hγ (act.faithful (heq.trans act.iso_one.symm))) ⟨orderOf γ, hord_pos, hord⟩

/-- **Curve Lefschetz Fixed-Point Formula at every finite level `ZMod (ℓ ^ (n + 1))`**
(using `Stacks.EtaleCohomology.picardTorsionTrace`). -/
theorem curve_lefschetz_fixed_point_zmod
    {k : Type u} [Field k] [IsAlgClosed k] (p ℓ : ℕ) [hp : Fact p.Prime] [hℓ : Fact ℓ.Prime]
    [CharP k p] (hpℓ : p ≠ ℓ)
    {C : Scheme.{u}} (g : C ⟶ Spec (.of k)) [IsCurve k g] [Smooth g] [IsProper g]
    (φ : C ≅ C) (hφ : φ.hom ≫ g = g) (hφ_ne : φ ≠ Iso.refl C)
    (hfin : ∃ m : ℕ, 0 < m ∧ iterIso φ m = Iso.refl C) (n : ℕ) :
    haveI : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
    (1 : ZMod (ℓ ^ (n + 1))) -
      Stacks.EtaleCohomology.picardTorsionTrace C
        (Stacks.Picard.schemePullbackClassHom φ.hom) ℓ (n + 1) + 1 =
      ((∑ y ∈ (fixedClosedPoints g φ hφ hφ_ne).attach,
          curveFixedPointMult g φ hφ y.1
            ((mem_fixedClosedPoints g φ hφ hφ_ne y.1).mp y.2) : ℕ) : ZMod (ℓ ^ (n + 1))) := by
  have : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
  have hℓk : (ℓ : k) ≠ 0 := by
    intro h0
    exact hpℓ ((Nat.prime_dvd_prime_iff_eq hp.out hℓ.out).mp ((CharP.cast_eq_zero_iff k p ℓ).mp h0))
  let u : (Stacks.Picard.picardDegree g (Stacks.Zeta.topologicalKrullDim_le_one g)).ker →+
      (Stacks.Picard.picardDegree g (Stacks.Zeta.topologicalKrullDim_le_one g)).ker :=
    { toFun := fun c => ⟨Stacks.Picard.schemePullbackClass φ.hom c.1, by
        rw [AddMonoidHom.mem_ker, picardDegree_schemePullbackClass_iso g φ c.1]
        exact c.2⟩
      map_zero' := Subtype.ext (map_zero (Stacks.Picard.schemePullbackClassHom φ.hom))
      map_add' := fun a b => Subtype.ext (map_add (Stacks.Picard.schemePullbackClassHom φ.hom) a.1 b.1) }
  have hu : ∀ c, (u c : Stacks.Picard.ofScheme C) = Stacks.Picard.schemePullbackClass φ.hom c.1 :=
    fun _ => rfl
  obtain ⟨_, _, _, _, _, hFlev⟩ := exists_rat_charpoly_picard_endo p ℓ hpℓ g φ.hom hφ u hu
  obtain ⟨_, t, ht_rat, ht_mod⟩ := charpoly_and_trace_picardTateRatMap ℓ hℓk g
    (Stacks.Picard.schemePullbackClassHom φ.hom) u hu hFlev
  have hrat := curve_lefschetz_fixed_point_rat p ℓ hpℓ g φ hφ hφ_ne hfin
  set M : ℕ := ∑ y ∈ (fixedClosedPoints g φ hφ hφ_ne).attach,
    curveFixedPointMult g φ hφ y.1 ((mem_fixedClosedPoints g φ hφ hφ_ne y.1).mp y.2)
  rw [ht_rat] at hrat
  have ht_eq : t = ((2 - (M : ℤ) : ℤ) : ℤ_[ℓ]) := by
    apply PadicInt.coe_inj.mp
    change (t : ℚ_[ℓ]) = PadicInt.Coe.ringHom ((2 - (M : ℤ) : ℤ) : ℤ_[ℓ])
    rw [map_intCast]
    push_cast
    linear_combination -hrat
  have hmod := ht_mod (n + 1)
  rw [ht_eq, map_intCast] at hmod
  rw [← hmod]
  have h2 : ((2 : ℤ) : ZMod (ℓ ^ (n + 1))) = 2 := Int.cast_ofNat 2
  rw [Int.cast_sub, h2, Int.cast_natCast]
  ring

/-- Every automorphism of a curve is non-constant (since a curve has Krull dimension `1`, hence
at least two distinct points). -/
lemma not_constant_of_iso
    {k : Type u} [Field k] {C : Scheme.{u}} (g : C ⟶ Spec (.of k)) [IsCurve k g]
    (φ : C ≅ C) : ¬ ∃ y : C, ∀ x : C, φ.hom.base x = y := by
  rintro ⟨y, hy⟩
  have hsub : Subsingleton C := ⟨fun a b => by
    have h1 := congrArg φ.inv.base ((hy a).trans (hy b).symm)
    change (φ.hom ≫ φ.inv).base a = (φ.hom ≫ φ.inv).base b at h1
    rw [φ.hom_inv_id] at h1
    exact h1⟩
  have hle : topologicalKrullDim C ≤ 0 := by
    rw [topologicalKrullDim]
    refine iSup_le fun s => ?_
    have hlen : s.length = 0 := by
      by_contra h0
      have hlt : s.head < s.last :=
        s.strictMono (show (⟨0, Nat.zero_lt_succ s.length⟩ : Fin (s.length + 1)) <
          ⟨s.length, Nat.lt_succ_self s.length⟩ from Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero h0))
      have hne : s.head.1 ≠ s.last.1 := fun h => hlt.ne (SetLike.ext' h)
      have hEq : s.head.1 = s.last.1 := Set.ext fun z => by
        obtain ⟨a, ha⟩ := s.head.2.nonempty
        obtain ⟨b, hb⟩ := s.last.2.nonempty
        have hza : z = a := Subsingleton.elim z a
        have hzb : z = b := Subsingleton.elim z b
        exact ⟨fun _ => hzb ▸ hb, fun _ => hza ▸ ha⟩
      exact hne hEq
    simp [hlen]
  have heq1 : topologicalKrullDim C = 1 := IsCurve.topologicalKrullDim_eq_one (k := k) (f := g)
  rw [heq1] at hle
  exact absurd hle (by decide)

/-- Every `k`-automorphism of a curve has `degreeOver = 1`. -/
lemma degreeOver_iso_eq_one
    {k : Type u} [Field k] {C : Scheme.{u}} (g : C ⟶ Spec (.of k)) [IsCurve k g]
    (φ : C ≅ C) (hφ : φ.hom ≫ g = g) :
    haveI : LocallyOfFiniteType φ.hom := locallyOfFiniteType_of_isCurve_comp k g g φ.hom hφ
    haveI : IsDominant φ.hom := isDominant_of_not_constant k g g φ.hom (not_constant_of_iso g φ)
    degreeOver φ.hom = 1 := by
  let _ : LocallyOfFiniteType φ.hom := locallyOfFiniteType_of_isCurve_comp k g g φ.hom hφ
  let _ : IsDominant φ.hom := isDominant_of_not_constant k g g φ.hom (not_constant_of_iso g φ)
  let alg₁ : Algebra C.functionField C.functionField := (Scheme.Hom.functionFieldMap φ.hom).hom.toAlgebra
  have hdom_eq : @algebraMap C.functionField C.functionField _ _ alg₁ = dominantFunctionFieldMap φ.hom :=
    (dominantFunctionFieldMap_eq_functionFieldMap φ.hom).symm
  rw [@degreeOver_eq_finrank C C φ.hom _ _ _ _ alg₁ hdom_eq]
  rw [@finrank_eq_of_ringEquiv C.functionField C.functionField C.functionField _ _ _ alg₁
    (Algebra.id C.functionField) inferInstance
    (Stacks.Chow.functionFieldRingEquivOfIso φ).symm
    (fun z => (functionFieldRingEquivOfIso_symm_apply φ z).symm)]
  exact Module.finrank_self C.functionField

/-- **Étale Cohomology Curve Lefschetz Fixed-Point Formula at every level `ZMod (ℓ ^ (n + 1))`**:
using Stacks's `Stacks.EtaleCohomology.curvePullbackTraceValue` (the traces of `φ^*` on
`H^i_ét(C, μ_{ℓ^{n+1}})` witnessed by `Stacks.EtaleCohomology.exists_curveModel`). -/
theorem curve_lefschetz_fixed_point_etale
    {k : Type u} [Field k] [IsAlgClosed k] (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime]
    [CharP k p] (hpℓ : p ≠ ℓ)
    {C : Scheme.{u}} (g : C ⟶ Spec (.of k)) [IsCurve k g] [Smooth g] [IsProper g]
    (φ : C ≅ C) (hφ : φ.hom ≫ g = g) (hφ_ne : φ ≠ Iso.refl C)
    (hfin : ∃ m : ℕ, 0 < m ∧ iterIso φ m = Iso.refl C) (n : ℕ) :
    let hnc := not_constant_of_iso g φ
    Stacks.EtaleCohomology.curvePullbackTraceValue g ℓ (n + 1) φ.hom hφ hnc 0 -
      Stacks.EtaleCohomology.curvePullbackTraceValue g ℓ (n + 1) φ.hom hφ hnc 1 +
      Stacks.EtaleCohomology.curvePullbackTraceValue g ℓ (n + 1) φ.hom hφ hnc 2 =
      ((∑ y ∈ (fixedClosedPoints g φ hφ hφ_ne).attach,
          curveFixedPointMult g φ hφ y.1
            ((mem_fixedClosedPoints g φ hφ hφ_ne y.1).mp y.2) : ℕ) : ZMod (ℓ ^ (n + 1))) := by
  dsimp only [Stacks.EtaleCohomology.curvePullbackTraceValue]
  rw [degreeOver_iso_eq_one g φ hφ, Nat.cast_one]
  exact curve_lefschetz_fixed_point_zmod p ℓ hpℓ g φ hφ hφ_ne hfin n

/-! ### Open-Curve Compactly Supported Cohomology, Ramification Filtration, and Excision -/

/-- The constant-function map `ℚ_[ℓ] →ₗ[ℚ_[ℓ]] (S → ℚ_[ℓ])` on a finite set of closed points `S`. -/
def constPointMap {C : Scheme.{u}} (S : Finset (Stacks.Zeta.ClosedPoint C)) (ℓ : ℕ) [Fact ℓ.Prime] :
    ℚ_[ℓ] →ₗ[ℚ_[ℓ]] (S → ℚ_[ℓ]) where
  toFun c _ := c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Compactly supported `ℚ_[ℓ]`-cohomology `H_c^i(C \ S, ℚ_[ℓ])` of the open curve `U = C \ S`,
realized canonically from the excision exact sequence
`0 → H_c^0(U) → H^0(C) → H^0(S) → H_c^1(U) → H^1(C) → 0` and `H_c^2(U) ≅ H^2(C) ≅ ℚ_[ℓ]`. -/
def curveOpenCompactCohomologyRat (C : Scheme.{u}) (S : Finset (Stacks.Zeta.ClosedPoint C))
    (ℓ : ℕ) [Fact ℓ.Prime] : ℕ → Type (u + 1)
  | 0 => ULift.{u + 1} (LinearMap.ker (constPointMap S ℓ))
  | 1 => ULift.{u + 1} ((S → ℚ_[ℓ]) ⧸ LinearMap.range (constPointMap S ℓ)) × picardTateRat C ℓ
  | 2 => ULift.{u + 1} ℚ_[ℓ]
  | _ + 3 => PUnit.{u + 2}

instance curveOpenCompactCohomologyRat.addCommGroup (C : Scheme.{u})
    (S : Finset (Stacks.Zeta.ClosedPoint C)) (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ) :
    AddCommGroup (curveOpenCompactCohomologyRat C S ℓ i) :=
  match i with
  | 0 => inferInstanceAs (AddCommGroup (ULift.{u + 1} _))
  | 1 => inferInstanceAs (AddCommGroup (_ × _))
  | 2 => inferInstanceAs (AddCommGroup (ULift.{u + 1} ℚ_[ℓ]))
  | _ + 3 => inferInstanceAs (AddCommGroup PUnit.{u + 2})

instance curveOpenCompactCohomologyRat.module (C : Scheme.{u})
    (S : Finset (Stacks.Zeta.ClosedPoint C)) (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ) :
    Module ℚ_[ℓ] (curveOpenCompactCohomologyRat C S ℓ i) :=
  match i with
  | 0 => inferInstanceAs (Module ℚ_[ℓ] (ULift.{u + 1} _))
  | 1 => inferInstanceAs (Module ℚ_[ℓ] (_ × _))
  | 2 => inferInstanceAs (Module ℚ_[ℓ] (ULift.{u + 1} ℚ_[ℓ]))
  | _ + 3 => inferInstanceAs (Module ℚ_[ℓ] PUnit.{u + 2})

lemma finiteDimensional_curveOpenCompactCohomologyRat
    {k : Type u} [Field k] [IsAlgClosed k] (ℓ : ℕ) [Fact ℓ.Prime] (hℓk : (ℓ : k) ≠ 0)
    {C : Scheme.{u}} (g : C ⟶ Spec (.of k)) [IsCurve k g] [Smooth g] [IsProper g]
    (S : Finset (Stacks.Zeta.ClosedPoint C)) (i : ℕ) :
    Module.Finite ℚ_[ℓ] (curveOpenCompactCohomologyRat C S ℓ i) := by
  match i with
  | 0 =>
    exact Module.Finite.equiv (ULift.moduleEquiv (R := ℚ_[ℓ])).symm
  | 1 =>
    exact @Module.Finite.prod ℚ_[ℓ]
      (ULift.{u + 1} ((S → ℚ_[ℓ]) ⧸ LinearMap.range (constPointMap S ℓ))) (picardTateRat C ℓ)
      _ _ _ _ _ (Module.Finite.equiv (ULift.moduleEquiv (R := ℚ_[ℓ])).symm)
      (finrank_picardTateRat ℓ hℓk g).1
  | 2 =>
    exact Module.Finite.equiv (ULift.moduleEquiv (R := ℚ_[ℓ])).symm
  | k + 3 =>
    have : Finite (curveOpenCompactCohomologyRat C S ℓ (k + 3)) := inferInstanceAs (Finite PUnit.{u + 2})
    exact Module.Finite.of_finite

/-- Permutation representation of `G` on `H^0(S, ℚ_[ℓ]) = (S → ℚ_[ℓ])`: `(γ • f)(y) = f(γ⁻¹ • y)`. -/
def pointSetRep {k : Type u} [Field k] {C : Scheme.{u}} {g : C ⟶ Spec (.of k)}
    {G : Type*} [Group G] (act : CurveAutAction g G)
    (S : Finset (Stacks.Zeta.ClosedPoint C)) (hS : ∀ γ : G, ∀ y ∈ S, act.actPoint γ y ∈ S)
    (ℓ : ℕ) [Fact ℓ.Prime] : Representation ℚ_[ℓ] G (S → ℚ_[ℓ]) where
  toFun γ :=
    { toFun := fun f y => f ⟨act.actPoint γ⁻¹ y.1, hS γ⁻¹ y.1 y.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    ext f y
    change f ⟨act.actPoint 1⁻¹ y.1, _⟩ = f y
    congr 1; apply Subtype.ext; simp
  map_mul' γ₁ γ₂ := by
    ext f y
    change f ⟨act.actPoint (γ₁ * γ₂)⁻¹ y.1, _⟩ =
      f ⟨act.actPoint γ₂⁻¹ (act.actPoint γ₁⁻¹ y.1), _⟩
    congr 1; apply Subtype.ext
    change act.actPoint (γ₁ * γ₂)⁻¹ y.1 = act.actPoint γ₂⁻¹ (act.actPoint γ₁⁻¹ y.1)
    rw [mul_inv_rev, map_mul]; rfl

open scoped Classical in
/-- The trace of `pointSetRep` at `γ` is the number of points in `S` fixed by `γ`. -/
lemma trace_pointSetRep
    {k : Type u} [Field k] {C : Scheme.{u}} {g : C ⟶ Spec (.of k)}
    {G : Type*} [Group G] (act : CurveAutAction g G)
    (S : Finset (Stacks.Zeta.ClosedPoint C)) (hS : ∀ γ : G, ∀ y ∈ S, act.actPoint γ y ∈ S)
    (ℓ : ℕ) [Fact ℓ.Prime] (γ : G) :
    LinearMap.trace ℚ_[ℓ] (S → ℚ_[ℓ]) (pointSetRep act S hS ℓ γ) =
      ((S.filter (fun y : Stacks.Zeta.ClosedPoint C => (act.iso γ).hom.base y.1 = y.1)).card : ℚ_[ℓ]) := by
  classical
  let b := Pi.basisFun ℚ_[ℓ] S
  rw [LinearMap.trace_eq_matrix_trace ℚ_[ℓ] b, Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
  have hdiag : ∀ y : S,
      b.repr (pointSetRep act S hS ℓ γ (b y)) y =
        if (act.iso γ).hom.base y.1.1 = y.1.1 then (1 : ℚ_[ℓ]) else 0 := fun y => by
    rw [Pi.basisFun_repr, Pi.basisFun_apply]
    change Pi.single (M := fun _ : S => ℚ_[ℓ]) y (1 : ℚ_[ℓ]) ⟨act.actPoint γ⁻¹ y.1, hS γ⁻¹ y.1 y.2⟩ = _
    rw [Pi.single_apply]
    have hiff : (⟨act.actPoint γ⁻¹ y.1, hS γ⁻¹ y.1 y.2⟩ : S) = y ↔
        (act.iso γ).hom.base y.1.1 = y.1.1 := by
      rw [Subtype.ext_iff]
      constructor
      · intro h
        have h1 := congrArg (act.actPoint γ) h
        rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply] at h1
        exact (congrArg Subtype.val h1).symm
      · intro h
        have hy : act.actPoint γ y.1 = y.1 := Subtype.ext h
        have h1 := congrArg (act.actPoint γ⁻¹) hy
        rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply] at h1
        exact h1.symm
    by_cases hfix : (act.iso γ).hom.base y.1.1 = y.1.1
    · rw [ite_eq_left_iff.mpr (fun h => absurd (hiff.mpr hfix) h), ite_eq_left_iff.mpr (fun h => absurd hfix h)]
    · rw [ite_eq_right_iff.mpr (fun h => absurd (hiff.mp h) hfix), ite_eq_right_iff.mpr (fun h => absurd h hfix)]
  simp_rw [hdiag]
  rw [Finset.sum_boole]
  congr 1
  refine Finset.card_bij (fun (y : S) _ => y.1)
    (fun y hy => Finset.mem_filter.mpr ⟨y.2, (Finset.mem_filter.mp hy).2⟩)
    (fun a _ b _ heq => Subtype.ext heq)
    (fun y hy => ⟨⟨y, (Finset.mem_filter.mp hy).1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩, rfl⟩)

/-- Induced representation of `G` on `H^0(S, ℚ_[ℓ]) ⧸ Im(H^0(C, ℚ_[ℓ]))`. -/
def pointSetQuotRep {k : Type u} [Field k] {C : Scheme.{u}} {g : C ⟶ Spec (.of k)}
    {G : Type*} [Group G] (act : CurveAutAction g G)
    (S : Finset (Stacks.Zeta.ClosedPoint C)) (hS : ∀ γ : G, ∀ y ∈ S, act.actPoint γ y ∈ S)
    (ℓ : ℕ) [Fact ℓ.Prime] :
    Representation ℚ_[ℓ] G ((S → ℚ_[ℓ]) ⧸ LinearMap.range (constPointMap S ℓ)) where
  toFun γ :=
    Submodule.mapQ (LinearMap.range (constPointMap S ℓ)) (LinearMap.range (constPointMap S ℓ))
      (pointSetRep act S hS ℓ γ) (by
        rintro _ ⟨c, rfl⟩
        exact ⟨c, rfl⟩)
  map_one' := by
    apply Submodule.linearMap_qext
    ext f
    change Submodule.Quotient.mk (pointSetRep act S hS ℓ 1 f) = Submodule.Quotient.mk f
    rw [map_one]; rfl
  map_mul' γ₁ γ₂ := by
    apply Submodule.linearMap_qext
    ext f
    change Submodule.Quotient.mk (pointSetRep act S hS ℓ (γ₁ * γ₂) f) =
      Submodule.Quotient.mk (pointSetRep act S hS ℓ γ₁ (pointSetRep act S hS ℓ γ₂ f))
    rw [map_mul]; rfl

/-- The `G`-representation on compactly supported cohomology `H_c^i(C \ S, ℚ_[ℓ])`. -/
noncomputable def openCompactCohomologyRep
    {k : Type u} [Field k] {C : Scheme.{u}} {g : C ⟶ Spec (.of k)}
    {G : Type*} [Group G] (act : CurveAutAction g G)
    (S : Finset (Stacks.Zeta.ClosedPoint C)) (hS : ∀ γ : G, ∀ y ∈ S, act.actPoint γ y ∈ S)
    (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ) :
    Representation ℚ_[ℓ] G (curveOpenCompactCohomologyRat C S ℓ i) :=
  match i with
  | 0 => Representation.trivial ℚ_[ℓ] G _
  | 1 =>
    { toFun := fun γ =>
        LinearMap.prodMap
          ((ULift.moduleEquiv (R := ℚ_[ℓ])).symm.toLinearMap.comp
            ((pointSetQuotRep act S hS ℓ γ).comp (ULift.moduleEquiv (R := ℚ_[ℓ])).toLinearMap))
          (act.picardTateRatRep ℓ γ)
      map_one' := by
        ext ⟨q, v⟩
        · change pointSetQuotRep act S hS ℓ 1 q.down = q.down
          rw [map_one]; rfl
        · change act.picardTateRatRep ℓ 1 v = v
          rw [map_one]; rfl
      map_mul' := fun γ₁ γ₂ => by
        ext ⟨q, v⟩
        · change pointSetQuotRep act S hS ℓ (γ₁ * γ₂) q.down =
            pointSetQuotRep act S hS ℓ γ₁ (pointSetQuotRep act S hS ℓ γ₂ q.down)
          rw [map_mul]; rfl
        · change act.picardTateRatRep ℓ (γ₁ * γ₂) v =
            act.picardTateRatRep ℓ γ₁ (act.picardTateRatRep ℓ γ₂ v)
          rw [map_mul]; rfl }
  | 2 => Representation.trivial ℚ_[ℓ] G _
  | _ + 3 => Representation.trivial ℚ_[ℓ] G _

open scoped Classical in
/-- **Open-Curve Trace Excision Formula** (holds for EVERY `γ : G`, including `γ = 1`!):
`∑_{i=0}^2 (-1)^i Tr(γ | H_c^i(C \ S, ℚ_[ℓ])) = (2 - Tr(γ | H^1(C, ℚ_[ℓ]))) - #{y ∈ S | γ y = y}`. -/
theorem alt_trace_openCompactCohomologyRep
    {k : Type u} [Field k] [IsAlgClosed k] (ℓ : ℕ) [Fact ℓ.Prime] (hℓk : (ℓ : k) ≠ 0)
    {C : Scheme.{u}} (g : C ⟶ Spec (.of k)) [IsCurve k g] [Smooth g] [IsProper g]
    {G : Type*} [Group G] (act : CurveAutAction g G)
    (S : Finset (Stacks.Zeta.ClosedPoint C)) (hS : ∀ γ : G, ∀ y ∈ S, act.actPoint γ y ∈ S)
    (γ : G) :
    ∑ i ∈ Finset.range 3, (-1 : ℚ_[ℓ]) ^ i *
      LinearMap.trace ℚ_[ℓ] (curveOpenCompactCohomologyRat C S ℓ i)
        (openCompactCohomologyRep act S hS ℓ i γ) =
      ((2 : ℚ_[ℓ]) - LinearMap.trace ℚ_[ℓ] (picardTateRat C ℓ) (act.picardTateRatRep ℓ γ)) -
        ((S.filter (fun y : Stacks.Zeta.ClosedPoint C => (act.iso γ).hom.base y.1 = y.1)).card : ℚ_[ℓ]) := by
  classical
  have : Module.Finite ℚ_[ℓ] (picardTateRat C ℓ) := (finrank_picardTateRat ℓ hℓk g).1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  -- Simplify signs: `(-1)^0 = 1`, `(-1)^1 = -1`, `(-1)^2 = 1`.
  simp only [pow_zero, one_mul, pow_one, neg_one_mul, even_two, Even.neg_pow, one_pow]
  -- Compute trace on degree 2 (`ULift ℚ_[ℓ]` with trivial action): `= 1`!
  have htr2 : LinearMap.trace ℚ_[ℓ] (curveOpenCompactCohomologyRat C S ℓ 2)
      (openCompactCohomologyRep act S hS ℓ 2 γ) = 1 := by
    change LinearMap.trace ℚ_[ℓ] (ULift.{u + 1} ℚ_[ℓ]) LinearMap.id = 1
    rw [LinearMap.trace_id, (ULift.moduleEquiv (R := ℚ_[ℓ]) (M := ℚ_[ℓ])).finrank_eq,
      Module.finrank_self, Nat.cast_one]
  -- Compute trace on degree 1 (`ULift Q × picardTateRat`): `= Tr(pointSetQuotRep) + Tr(picardTateRatRep)`!
  have htr1 : LinearMap.trace ℚ_[ℓ] (curveOpenCompactCohomologyRat C S ℓ 1)
      (openCompactCohomologyRep act S hS ℓ 1 γ) =
      LinearMap.trace ℚ_[ℓ] ((S → ℚ_[ℓ]) ⧸ LinearMap.range (constPointMap S ℓ))
        (pointSetQuotRep act S hS ℓ γ) +
      LinearMap.trace ℚ_[ℓ] (picardTateRat C ℓ) (act.picardTateRatRep ℓ γ) := by
    let Q := (S → ℚ_[ℓ]) ⧸ LinearMap.range (constPointMap S ℓ)
    let f₁ : ULift.{u + 1} Q →ₗ[ℚ_[ℓ]] ULift.{u + 1} Q :=
      (ULift.moduleEquiv (R := ℚ_[ℓ])).symm.toLinearMap.comp
        ((pointSetQuotRep act S hS ℓ γ).comp (ULift.moduleEquiv (R := ℚ_[ℓ])).toLinearMap)
    let f₂ : picardTateRat C ℓ →ₗ[ℚ_[ℓ]] picardTateRat C ℓ := act.picardTateRatRep ℓ γ
    have : Module.Finite ℚ_[ℓ] (ULift.{u + 1} Q) :=
      Module.Finite.equiv (ULift.moduleEquiv (R := ℚ_[ℓ])).symm
    change LinearMap.trace ℚ_[ℓ] (ULift.{u + 1} Q × picardTateRat C ℓ) (LinearMap.prodMap f₁ f₂) = _
    let b₁ := Module.finBasis ℚ_[ℓ] (ULift.{u + 1} Q)
    let b₂ := Module.finBasis ℚ_[ℓ] (picardTateRat C ℓ)
    have htr_f1 : ∑ i, (LinearMap.toMatrix b₁ b₁ f₁) i i =
        LinearMap.trace ℚ_[ℓ] Q (pointSetQuotRep act S hS ℓ γ) := by
      have h1 := LinearMap.trace_eq_matrix_trace ℚ_[ℓ] b₁ f₁
      rw [Matrix.trace] at h1
      simp only [Matrix.diag_apply] at h1
      rw [← h1]
      exact LinearMap.trace_conj' (pointSetQuotRep act S hS ℓ γ) (ULift.moduleEquiv (R := ℚ_[ℓ])).symm
    rw [LinearMap.trace_eq_matrix_trace ℚ_[ℓ] (b₁.prod b₂),
      LinearMap.trace_eq_matrix_trace ℚ_[ℓ] b₂, Matrix.trace, Matrix.trace, Fintype.sum_sum_type]
    have hsum1 : ∑ i, (LinearMap.toMatrix (b₁.prod b₂) (b₁.prod b₂) (LinearMap.prodMap f₁ f₂)).diag (Sum.inl i) =
        ∑ i, (LinearMap.toMatrix b₁ b₁ f₁) i i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Matrix.diag_apply, LinearMap.toMatrix_apply, Module.Basis.prod_apply, Module.Basis.prod_repr_inl]
    have hsum2 : ∑ j, (LinearMap.toMatrix (b₁.prod b₂) (b₁.prod b₂) (LinearMap.prodMap f₁ f₂)).diag (Sum.inr j) =
        ∑ j, (LinearMap.toMatrix b₂ b₂ f₂) j j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Matrix.diag_apply, LinearMap.toMatrix_apply, Module.Basis.prod_apply, Module.Basis.prod_repr_inr]
    rw [hsum1, hsum2, htr_f1]
    rfl
  -- Compute `Tr(H_c^0) - Tr(pointSetQuotRep)` = `1 - #{y ∈ S | γ y = y}` by splitting `S = ∅` vs `S.Nonempty`!
  have hdiff0 :
      LinearMap.trace ℚ_[ℓ] (curveOpenCompactCohomologyRat C S ℓ 0)
        (openCompactCohomologyRep act S hS ℓ 0 γ) -
      LinearMap.trace ℚ_[ℓ] ((S → ℚ_[ℓ]) ⧸ LinearMap.range (constPointMap S ℓ))
        (pointSetQuotRep act S hS ℓ γ) =
      1 - ((S.filter (fun y : Stacks.Zeta.ClosedPoint C => (act.iso γ).hom.base y.1 = y.1)).card : ℚ_[ℓ]) := by
    by_cases hSne : S.Nonempty
    · obtain ⟨y₀, hy₀⟩ := hSne
      -- `constPointMap S ℓ` is injective, so `ker = ⊥` and `Tr(H_c^0) = 0`.
      have hker_bot : LinearMap.ker (constPointMap S ℓ) = ⊥ := by
        rw [eq_bot_iff]
        intro c hc
        have h0 : constPointMap S ℓ c ⟨y₀, hy₀⟩ = 0 := congrFun hc ⟨y₀, hy₀⟩
        exact (Submodule.mem_bot ℚ_[ℓ]).mpr h0
      have htr0 : LinearMap.trace ℚ_[ℓ] (curveOpenCompactCohomologyRat C S ℓ 0)
          (openCompactCohomologyRep act S hS ℓ 0 γ) = 0 := by
        change LinearMap.trace ℚ_[ℓ] (ULift.{u + 1} (LinearMap.ker (constPointMap S ℓ))) LinearMap.id = 0
        have : Subsingleton (ULift.{u + 1} (LinearMap.ker (constPointMap S ℓ))) :=
          ⟨fun a b => congrArg ULift.up (Subtype.ext (by
            have ha0 : a.down.1 = 0 := (Submodule.mem_bot ℚ_[ℓ]).mp (hker_bot ▸ a.down.2)
            have hb0 : b.down.1 = 0 := (Submodule.mem_bot ℚ_[ℓ]).mp (hker_bot ▸ b.down.2)
            exact ha0.trans hb0.symm))⟩
        rw [LinearMap.trace_id, Module.finrank_zero_of_subsingleton, Nat.cast_zero]
      -- Block upper-triangular decomposition `(S → ℚ_[ℓ]) ≃ₗ ℚ_[ℓ] × Q` using evaluation at `y₀`!
      let Q := (S → ℚ_[ℓ]) ⧸ LinearMap.range (constPointMap S ℓ)
      let eSplit : (S → ℚ_[ℓ]) ≃ₗ[ℚ_[ℓ]] (ℚ_[ℓ] × Q) :=
        { toFun := fun f => (f ⟨y₀, hy₀⟩, Submodule.Quotient.mk f)
          invFun := fun p =>
            constPointMap S ℓ p.1 +
              (Quotient.liftOn' p.2 (fun f => f - constPointMap S ℓ (f ⟨y₀, hy₀⟩)) fun f₁ f₂ hrel => by
                rw [Submodule.quotientRel_def] at hrel
                obtain ⟨c, hc⟩ := hrel
                funext y
                have hcy : f₁ y - f₂ y = c := congrFun hc.symm y
                have hcy0 : f₁ ⟨y₀, hy₀⟩ - f₂ ⟨y₀, hy₀⟩ = c := congrFun hc.symm ⟨y₀, hy₀⟩
                change f₁ y - f₁ ⟨y₀, hy₀⟩ = f₂ y - f₂ ⟨y₀, hy₀⟩
                linear_combination hcy - hcy0)
          map_add' := fun f₁ f₂ => Prod.ext rfl rfl
          map_smul' := fun c f => Prod.ext rfl rfl
          left_inv := fun f => by
            funext y
            change f ⟨y₀, hy₀⟩ + (f y - f ⟨y₀, hy₀⟩) = f y
            ring
          right_inv := fun ⟨c, q⟩ => by
            refine Quotient.inductionOn' q fun f => ?_
            refine Prod.ext ?_ ?_
            · change c + (f ⟨y₀, hy₀⟩ - f ⟨y₀, hy₀⟩) = c; ring
            · change Submodule.Quotient.mk (constPointMap S ℓ c + (f - constPointMap S ℓ (f ⟨y₀, hy₀⟩))) =
                Submodule.Quotient.mk f
              rw [Submodule.Quotient.eq]
              refine ⟨c - f ⟨y₀, hy₀⟩, ?_⟩
              funext y
              change c - f ⟨y₀, hy₀⟩ = (c + (f y - f ⟨y₀, hy₀⟩)) - f y
              ring }
      let T : (ℚ_[ℓ] × Q) →ₗ[ℚ_[ℓ]] (ℚ_[ℓ] × Q) :=
        eSplit.toLinearMap.comp ((pointSetRep act S hS ℓ γ).comp eSplit.symm.toLinearMap)
      have hT_tr : LinearMap.trace ℚ_[ℓ] (ℚ_[ℓ] × Q) T =
          LinearMap.trace ℚ_[ℓ] (S → ℚ_[ℓ]) (pointSetRep act S hS ℓ γ) :=
        LinearMap.trace_conj' (pointSetRep act S hS ℓ γ) eSplit
      have hT_inl : T (1, 0) = (1, 0) := by
        have hsymm : eSplit.symm (1, 0) = constPointMap S ℓ 1 := by
          apply eSplit.injective
          rw [eSplit.apply_symm_apply]
          refine Prod.ext rfl ?_
          symm
          change Submodule.Quotient.mk (constPointMap S ℓ 1) = 0
          rw [Submodule.Quotient.mk_eq_zero]
          exact ⟨1, rfl⟩
        change eSplit (pointSetRep act S hS ℓ γ (eSplit.symm (1, 0))) = (1, 0)
        rw [hsymm]
        have hfix : pointSetRep act S hS ℓ γ (constPointMap S ℓ 1) = constPointMap S ℓ 1 := rfl
        rw [hfix, ← hsymm, eSplit.apply_symm_apply]
      have hT_inr_snd : ∀ q : Q, (T (0, q)).2 = pointSetQuotRep act S hS ℓ γ q := fun q => by
        refine Quotient.inductionOn' q fun f => ?_
        change Submodule.Quotient.mk
            (pointSetRep act S hS ℓ γ (constPointMap S ℓ 0 + (f - constPointMap S ℓ (f ⟨y₀, hy₀⟩)))) =
          Submodule.Quotient.mk (pointSetRep act S hS ℓ γ f)
        rw [Submodule.Quotient.eq]
        refine ⟨-(f ⟨y₀, hy₀⟩), ?_⟩
        funext y
        change -(f ⟨y₀, hy₀⟩) =
          (0 + (f ⟨act.actPoint γ⁻¹ y.1, _⟩ - f ⟨y₀, hy₀⟩)) - f ⟨act.actPoint γ⁻¹ y.1, _⟩
        ring
      let bK := Module.Basis.singleton Unit ℚ_[ℓ]
      let bQ := Module.finBasis ℚ_[ℓ] Q
      have hT_calc : LinearMap.trace ℚ_[ℓ] (ℚ_[ℓ] × Q) T =
          1 + LinearMap.trace ℚ_[ℓ] Q (pointSetQuotRep act S hS ℓ γ) := by
        rw [LinearMap.trace_eq_matrix_trace ℚ_[ℓ] (bK.prod bQ),
          LinearMap.trace_eq_matrix_trace ℚ_[ℓ] bQ, Matrix.trace, Matrix.trace, Fintype.sum_sum_type]
        have h1 : ∑ i : Unit, (LinearMap.toMatrix (bK.prod bQ) (bK.prod bQ) T).diag (Sum.inl i) = 1 := by
          rw [Fintype.sum_unique]
          simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Module.Basis.prod_apply,
            Module.Basis.prod_repr_inl, bK, Module.Basis.singleton_apply, Module.Basis.singleton_repr,
            Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply]
          rw [hT_inl]
        have h2 : ∑ j, (LinearMap.toMatrix (bK.prod bQ) (bK.prod bQ) T).diag (Sum.inr j) =
            ∑ j, (LinearMap.toMatrix bQ bQ (pointSetQuotRep act S hS ℓ γ)).diag j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Module.Basis.prod_apply,
            Module.Basis.prod_repr_inr, Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply]
          rw [hT_inr_snd]
        rw [h1, h2]
      rw [hT_tr, trace_pointSetRep] at hT_calc
      rw [htr0]
      linear_combination hT_calc
    · rw [Finset.not_nonempty_iff_eq_empty] at hSne
      subst hSne
      have hker_top : LinearMap.ker (constPointMap (∅ : Finset (Stacks.Zeta.ClosedPoint C)) ℓ) = ⊤ := by
        rw [eq_top_iff]
        intro c _
        ext ⟨y, hy⟩
        exact absurd hy (Finset.notMem_empty y)
      have htr0 : LinearMap.trace ℚ_[ℓ] (curveOpenCompactCohomologyRat C ∅ ℓ 0)
          (openCompactCohomologyRep act ∅ hS ℓ 0 γ) = 1 := by
        change LinearMap.trace ℚ_[ℓ] (ULift.{u + 1} (LinearMap.ker (constPointMap ∅ ℓ))) LinearMap.id = 1
        rw [LinearMap.trace_id, (ULift.moduleEquiv (R := ℚ_[ℓ])).finrank_eq, hker_top,
          finrank_top, Module.finrank_self, Nat.cast_one]
      have hsubQ : Subsingleton (((∅ : Finset (Stacks.Zeta.ClosedPoint C)) → ℚ_[ℓ]) ⧸
          LinearMap.range (constPointMap ∅ ℓ)) := by
        refine ⟨fun a b => Quotient.inductionOn₂' a b fun f g => ?_⟩
        congr 1
        ext ⟨y, hy⟩
        exact absurd hy (Finset.notMem_empty y)
      have htrQ : LinearMap.trace ℚ_[ℓ] (((∅ : Finset (Stacks.Zeta.ClosedPoint C)) → ℚ_[ℓ]) ⧸
          LinearMap.range (constPointMap ∅ ℓ)) (pointSetQuotRep act ∅ hS ℓ γ) = 0 := by
        have hzero : pointSetQuotRep act ∅ hS ℓ γ = 0 := LinearMap.ext fun x => Subsingleton.elim _ _
        rw [hzero, map_zero]
      rw [htr0, htrQ, Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
  rw [htr2, htr1]
  linear_combination hdiff0

/-- The lower ramification filtration `G_y = G_{y,0} ≥ G_{y,1} ≥ ⋯` at a closed point `y` of a
smooth proper curve `C` in characteristic `p`, packaged as a `Swan.RamificationFiltration`. -/
noncomputable def curveRamificationFiltration
    {k : Type u} [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]
    {C : Scheme.{u}} (g : C ⟶ Spec (.of k)) [IsCurve k g] [Smooth g] [IsProper g]
    {G : Type*} [Group G] [Finite G] (act : CurveAutAction g G)
    (y : Stacks.Zeta.ClosedPoint C) :
    Swan.RamificationFiltration (act.stabilizer y) p :=
  letI : Algebra k (C.presheaf.stalk y.1) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop ≫ C.presheaf.germ ⊤ y.1 (Set.mem_univ _)).hom.toAlgebra
  haveI : IsDiscreteValuationRing (C.presheaf.stalk y.1) :=
    IsCurve.isDiscreteValuationRing_stalk_of_isClosed k g y.2
  dvrRamificationFiltration (p := p) (bijective_algebraMap_residueField_of_isClosed g y).2
    (act.actStalk y) (act.actStalk_injective y)

lemma curveRamificationFiltration_zero
    {k : Type u} [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]
    {C : Scheme.{u}} (g : C ⟶ Spec (.of k)) [IsCurve k g] [Smooth g] [IsProper g]
    {G : Type*} [Group G] [Finite G] (act : CurveAutAction g G)
    (y : Stacks.Zeta.ClosedPoint C) :
    (curveRamificationFiltration p g act y).G_sub 0 = ⊤ := by
  let _ : Algebra k (C.presheaf.stalk y.1) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop ≫ C.presheaf.germ ⊤ y.1 (Set.mem_univ _)).hom.toAlgebra
  have : IsDiscreteValuationRing (C.presheaf.stalk y.1) :=
    IsCurve.isDiscreteValuationRing_stalk_of_isClosed k g y.2
  exact dvrRamificationFiltration_zero (p := p)
    (bijective_algebraMap_residueField_of_isClosed g y).2 (act.actStalk y) (act.actStalk_injective y)

/-- For every non-identity `γ ∈ G_y`, `wildDepth` in `curveRamificationFiltration` equals
`curveFixedPointMult g (act.iso γ) _ y _ - 1`. -/
lemma wildDepth_curveRamificationFiltration
    {k : Type u} [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]
    {C : Scheme.{u}} (g : C ⟶ Spec (.of k)) [IsCurve k g] [Smooth g] [IsProper g]
    {G : Type*} [Group G] [Finite G] (act : CurveAutAction g G)
    (y : Stacks.Zeta.ClosedPoint C) {γ : act.stabilizer y} (hγ : γ ≠ 1) :
    Swan.wildDepth (curveRamificationFiltration p g act y) γ =
      curveFixedPointMult g (act.iso γ.1) (act.comp_struct γ.1) y γ.2 - 1 := by
  let _ : Algebra k (C.presheaf.stalk y.1) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop ≫ C.presheaf.germ ⊤ y.1 (Set.mem_univ _)).hom.toAlgebra
  have : IsDiscreteValuationRing (C.presheaf.stalk y.1) :=
    IsCurve.isDiscreteValuationRing_stalk_of_isClosed k g y.2
  have h1 := wildDepth_dvrRamificationFiltration (p := p)
    (bijective_algebraMap_residueField_of_isClosed g y).2
    (act.actStalk y) (act.actStalk_injective y) hγ
  change Swan.wildDepth (curveRamificationFiltration p g act y) γ = _ at h1
  rw [h1]
  congr 1
  have hφ_symm : (act.iso γ.1).symm.hom ≫ g = g := by
    rw [← act.iso_inv_eq_symm]; exact act.comp_struct γ.1⁻¹
  have hy_symm : (act.iso γ.1).symm.hom.base y.1 = y.1 := by
    rw [← act.iso_inv_eq_symm]; exact (act.stabilizer y).inv_mem γ.2
  rw [← curveFixedPointMult_symm g (act.iso γ.1) (act.comp_struct γ.1) y γ.2 hφ_symm hy_symm]
  have hy_inv : (act.iso γ.1⁻¹).hom.base y.1 = y.1 := (act.stabilizer y).inv_mem γ.2
  change dvrFixedPointMult (stalkAlgEquivOfIso g (act.iso γ.1⁻¹) (act.comp_struct γ.1⁻¹) y hy_inv) =
    dvrFixedPointMult (stalkAlgEquivOfIso g (act.iso γ.1).symm hφ_symm y hy_symm)
  congr 1
  let _ := Stacks.Zeta.ffAlg g
  apply AlgEquiv.ext; intro a
  apply IsFractionRing.injective (C.presheaf.stalk y.1) C.functionField
  rw [← functionFieldAlgEquivOfIso_algebraMap_stalk g (act.iso γ.1⁻¹) (act.comp_struct γ.1⁻¹) y hy_inv a,
    ← functionFieldAlgEquivOfIso_algebraMap_stalk g (act.iso γ.1).symm hφ_symm y hy_symm a]
  change (Stacks.Chow.functionFieldRingEquivOfIso (act.iso γ.1⁻¹)).symm _ =
    (Stacks.Chow.functionFieldRingEquivOfIso (act.iso γ.1).symm).symm _
  rw [act.iso_inv_eq_symm]

open scoped Classical in
/-- **Open-Curve Lefschetz Fixed-Point Formula (`lefschetz_trace_open_curve_eq_sum_wildDepth`)**:
If `γ ≠ 1` in a finite faithful `k`-automorphism group `G` fixes no points outside the `G`-invariant
finite set `S ⊆ C`, then the alternating trace of `γ` on `H_c^*(C \ S, ℚ_[ℓ])` equals the sum of
wild depths over fixed points in `S` (every tame fixed point `i_y(γ) = 1` contributes `0`!):
`∑_{i=0}^2 (-1)^i Tr(γ | H_c^i(C \ S, ℚ_[ℓ])) = ∑_{y ∈ S, γ y = y} (i_y(γ) - 1) = ∑_{y ∈ S, γ y = y} wildDepth(F_y, γ)`. -/
theorem lefschetz_trace_open_curve_eq_sum_wildDepth
    {k : Type u} [Field k] [IsAlgClosed k] (p ℓ : ℕ) [hp : Fact p.Prime] [hℓ : Fact ℓ.Prime]
    [CharP k p] (hpℓ : p ≠ ℓ)
    {C : Scheme.{u}} (g : C ⟶ Spec (.of k)) [IsCurve k g] [Smooth g] [IsProper g]
    {G : Type*} [Group G] [Finite G] (act : CurveAutAction g G)
    (S : Finset (Stacks.Zeta.ClosedPoint C)) (hS : ∀ γ : G, ∀ y ∈ S, act.actPoint γ y ∈ S)
    {γ : G} (hγ : γ ≠ 1)
    (hfix_sub : ∀ y : Stacks.Zeta.ClosedPoint C, (act.iso γ).hom.base y.1 = y.1 → y ∈ S) :
    ∑ i ∈ Finset.range 3, (-1 : ℚ_[ℓ]) ^ i *
      LinearMap.trace ℚ_[ℓ] (curveOpenCompactCohomologyRat C S ℓ i)
        (openCompactCohomologyRep act S hS ℓ i γ) =
      ∑ y ∈ (S.filter (fun y : Stacks.Zeta.ClosedPoint C => (act.iso γ).hom.base y.1 = y.1)).attach,
        (Swan.wildDepth (curveRamificationFiltration p g act y.1)
          ⟨γ, (Finset.mem_filter.mp y.2).2⟩ : ℚ_[ℓ]) := by
  classical
  have hℓk : (ℓ : k) ≠ 0 := by
    intro h0
    exact hpℓ ((Nat.prime_dvd_prime_iff_eq hp.out hℓ.out).mp ((CharP.cast_eq_zero_iff k p ℓ).mp h0))
  rw [alt_trace_openCompactCohomologyRep ℓ hℓk g act S hS γ,
    curve_lefschetz_fixed_point_rat_action p ℓ hpℓ g act hγ]
  have hfp_eq : fixedClosedPoints g (act.iso γ) (act.comp_struct γ)
      (fun heq => hγ (act.faithful (heq.trans act.iso_one.symm))) =
      S.filter (fun y : Stacks.Zeta.ClosedPoint C => (act.iso γ).hom.base y.1 = y.1) := by
    ext y
    rw [mem_fixedClosedPoints, Finset.mem_filter]
    exact ⟨fun h => ⟨hfix_sub y h, h⟩, fun h => h.2⟩
  have hsum_nat :
      (∑ y ∈ (fixedClosedPoints g (act.iso γ) (act.comp_struct γ)
          (fun heq => hγ (act.faithful (heq.trans act.iso_one.symm)))).attach,
        curveFixedPointMult g (act.iso γ) (act.comp_struct γ) y.1
          ((mem_fixedClosedPoints g (act.iso γ) (act.comp_struct γ) _ y.1).mp y.2)) =
      (S.filter (fun y : Stacks.Zeta.ClosedPoint C => (act.iso γ).hom.base y.1 = y.1)).card +
      ∑ y ∈ (S.filter (fun y : Stacks.Zeta.ClosedPoint C => (act.iso γ).hom.base y.1 = y.1)).attach,
        Swan.wildDepth (curveRamificationFiltration p g act y.1)
          ⟨γ, (Finset.mem_filter.mp y.2).2⟩ := by
    have hcard : (S.filter (fun y : Stacks.Zeta.ClosedPoint C => (act.iso γ).hom.base y.1 = y.1)).card =
        ∑ _y ∈ (S.filter (fun y : Stacks.Zeta.ClosedPoint C => (act.iso γ).hom.base y.1 = y.1)).attach, 1 := by
      rw [Finset.sum_const, Finset.card_attach, smul_eq_mul, mul_one]
    rw [hcard, ← Finset.sum_add_distrib]
    refine Finset.sum_bij (fun y _ => ⟨y.1, hfp_eq ▸ y.2⟩)
      (fun _ _ => Finset.mem_attach _ _)
      (fun a _ b _ heq => Subtype.ext (congrArg
        (Subtype.val : {y : Stacks.Zeta.ClosedPoint C //
          y ∈ S.filter (fun y : Stacks.Zeta.ClosedPoint C => (act.iso γ).hom.base y.1 = y.1)} →
          Stacks.Zeta.ClosedPoint C) heq))
      (fun y _ => ⟨⟨y.1, hfp_eq.symm ▸ y.2⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩)
      fun y _ => ?_
    have hy_fix : (act.iso γ).hom.base y.1.1 = y.1.1 :=
      (mem_fixedClosedPoints g (act.iso γ) (act.comp_struct γ) _ y.1).mp y.2
    have hγ_sub : (⟨γ, hy_fix⟩ : act.stabilizer y.1) ≠ 1 :=
      fun h1 => hγ (congrArg Subtype.val h1)
    have hwd := wildDepth_curveRamificationFiltration p g act y.1 hγ_sub
    dsimp only at hwd
    have hpos := curveFixedPointMult_pos g (act.iso γ) (act.comp_struct γ)
      (fun heq => hγ (act.faithful (heq.trans act.iso_one.symm))) y.1 hy_fix
    change curveFixedPointMult g (act.iso γ) (act.comp_struct γ) y.1 hy_fix =
      1 + Swan.wildDepth (curveRamificationFiltration p g act y.1) ⟨γ, hy_fix⟩
    rw [hwd]
    omega
  rw [hsum_nat, Nat.cast_add, Nat.cast_sum]
  ring

end CurveLefschetzFormula

/-! ## Section 5: Identity Trace via Riemann–Hurwitz and Characteristic-0 1D GOS -/

section GaloisEulerAndGOS

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open scoped TensorProduct

universe u

/-- **Conjugation invariance of `curveFixedPointMult`**: for `y' = h • y` and `γ' = h * γ * h⁻¹`,
`i_{y'}(γ') = i_y(γ)`. -/
lemma curveFixedPointMult_conj
    {k : Type u} [Field k] [IsAlgClosed k] {C : Scheme.{u}} (g : C ⟶ Spec (.of k))
    [IsCurve k g] [Smooth g] [IsProper g]
    {G : Type*} [Group G] (act : CurveAutAction g G)
    (h : G) (y : Stacks.Zeta.ClosedPoint C) (γ : G) (hy : (act.iso γ).hom.base y.1 = y.1) :
    have hy' : (act.iso (h * γ * h⁻¹)).hom.base (act.actPoint h y).1 = (act.actPoint h y).1 := by
      have hact : act.actPoint (h * γ * h⁻¹) (act.actPoint h y) = act.actPoint h y := by
        rw [← Equiv.Perm.mul_apply, ← map_mul, show h * γ * h⁻¹ * h = h * γ by group,
          map_mul, Equiv.Perm.mul_apply]
        have hfix : act.actPoint γ y = y := Subtype.ext hy
        rw [hfix]
      exact congrArg Subtype.val hact
    curveFixedPointMult g (act.iso (h * γ * h⁻¹)) (act.comp_struct (h * γ * h⁻¹))
        (act.actPoint h y) hy' =
      curveFixedPointMult g (act.iso γ) (act.comp_struct γ) y hy := by
  intro hy'
  let y' := act.actPoint h y
  have hh_base : (act.iso h⁻¹).hom.base y'.1 = y.1 := by
    have hact : act.actPoint h⁻¹ y' = y := by
      change act.actPoint h⁻¹ (act.actPoint h y) = y
      rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply]
    exact congrArg Subtype.val hact
  let _ : Algebra k (C.presheaf.stalk y.1) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop ≫ C.presheaf.germ ⊤ y.1 (Set.mem_univ _)).hom.toAlgebra
  let _ : Algebra k (C.presheaf.stalk y'.1) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop ≫ C.presheaf.germ ⊤ y'.1 (Set.mem_univ _)).hom.toAlgebra
  have : IsDiscreteValuationRing (C.presheaf.stalk y.1) :=
    IsCurve.isDiscreteValuationRing_stalk_of_isClosed k g y.2
  have : IsDiscreteValuationRing (C.presheaf.stalk y'.1) :=
    IsCurve.isDiscreteValuationRing_stalk_of_isClosed k g y'.2
  let ψ_iso : C.presheaf.stalk y.1 ≅ C.presheaf.stalk y'.1 :=
    (C.presheaf.stalkCongr (Inseparable.of_eq hh_base.symm)).trans
      (asIso ((act.iso h⁻¹).hom.stalkMap y'.1))
  let eStalk : C.presheaf.stalk y.1 ≃ₐ[k] C.presheaf.stalk y'.1 :=
    AlgEquiv.ofRingEquiv (R := k) (f := ψ_iso.commRingCatIsoToRingEquiv) fun c => by
      change ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop ≫
          C.presheaf.germ ⊤ y.1 (Set.mem_univ _) ≫
          (C.presheaf.stalkCongr (Inseparable.of_eq hh_base.symm)).hom ≫
          (act.iso h⁻¹).hom.stalkMap y'.1).hom c =
        ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop ≫ C.presheaf.germ ⊤ y'.1 (Set.mem_univ _)).hom c
      have hgerm_congr : C.presheaf.germ ⊤ y.1 (Set.mem_univ _) ≫
          (C.presheaf.stalkCongr (Inseparable.of_eq hh_base.symm)).hom =
          C.presheaf.germ ⊤ ((act.iso h⁻¹).hom.base y'.1) (Set.mem_univ _) := by
        change C.presheaf.germ ⊤ y.1 (Set.mem_univ _) ≫
          C.presheaf.stalkSpecializes (Inseparable.of_eq hh_base).specializes = _
        exact C.presheaf.germ_stalkSpecializes (Set.mem_univ _) _
      have hstalk_germ : C.presheaf.germ ⊤ ((act.iso h⁻¹).hom.base y'.1) (Set.mem_univ _) ≫
          (act.iso h⁻¹).hom.stalkMap y'.1 =
          (act.iso h⁻¹).hom.appTop ≫ C.presheaf.germ ⊤ y'.1 (Set.mem_univ _) := by
        simp [Scheme.Hom.appTop]
      have hstruct : g.appTop ≫ (act.iso h⁻¹).hom.appTop = g.appTop := by
        rw [← Scheme.Hom.comp_appTop, act.comp_struct h⁻¹]
      have hcomp : g.appTop ≫ C.presheaf.germ ⊤ y.1 (Set.mem_univ _) ≫
          (C.presheaf.stalkCongr (Inseparable.of_eq hh_base.symm)).hom ≫
          (act.iso h⁻¹).hom.stalkMap y'.1 =
          g.appTop ≫ C.presheaf.germ ⊤ y'.1 (Set.mem_univ _) := by
        rw [← Category.assoc (C.presheaf.germ ⊤ y.1 _), hgerm_congr, hstalk_germ,
          ← Category.assoc g.appTop, hstruct]
      exact congrArg (fun m => ((Scheme.ΓSpecIso (.of k)).inv ≫ m).hom c) hcomp
  have hcomm_ff : ∀ a : C.presheaf.stalk y.1,
      algebraMap (C.presheaf.stalk y'.1) C.functionField (eStalk a) =
        (Scheme.Hom.functionFieldMap (act.iso h⁻¹).hom).hom
          (algebraMap (C.presheaf.stalk y.1) C.functionField a) := by
    intro a
    change (ψ_iso.hom ≫ C.presheaf.stalkSpecializes ((genericPoint_spec C).specializes trivial)).hom a =
      (C.presheaf.stalkSpecializes ((genericPoint_spec C).specializes trivial) ≫
        Scheme.Hom.functionFieldMap (act.iso h⁻¹).hom).hom a
    congr 1
    simp only [Scheme.Hom.functionFieldMap, ψ_iso, Iso.trans_hom, asIso_hom, Category.assoc]
    rw [← Scheme.Hom.stalkSpecializes_stalkMap (act.iso h⁻¹).hom (genericPoint C) y'.1
      ((genericPoint_spec C).specializes trivial), ← Category.assoc, ← Category.assoc]
    congr 1
    congr 1
    change C.presheaf.stalkSpecializes (Inseparable.of_eq hh_base).specializes ≫
        C.presheaf.stalkSpecializes _ =
      C.presheaf.stalkSpecializes _ ≫ C.presheaf.stalkSpecializes _
    rw [TopCat.Presheaf.stalkSpecializes_comp, TopCat.Presheaf.stalkSpecializes_comp]
  have hcomm : ∀ a : C.presheaf.stalk y.1,
      eStalk (stalkAlgEquivOfIso g (act.iso γ) (act.comp_struct γ) y hy a) =
        stalkAlgEquivOfIso g (act.iso (h * γ * h⁻¹)) (act.comp_struct (h * γ * h⁻¹)) y' hy'
          (eStalk a) := by
    intro a
    let _ := Stacks.Zeta.ffAlg g
    apply IsFractionRing.injective (C.presheaf.stalk y'.1) C.functionField
    rw [hcomm_ff,
      ← functionFieldAlgEquivOfIso_algebraMap_stalk g (act.iso γ) (act.comp_struct γ) y hy a,
      ← functionFieldAlgEquivOfIso_algebraMap_stalk g (act.iso (h * γ * h⁻¹))
        (act.comp_struct (h * γ * h⁻¹)) y' hy' (eStalk a),
      hcomm_ff]
    change (Scheme.Hom.functionFieldMap (act.iso h⁻¹).hom).hom
        ((Stacks.Chow.functionFieldRingEquivOfIso (act.iso γ)).symm _) =
      (Stacks.Chow.functionFieldRingEquivOfIso (act.iso (h * γ * h⁻¹))).symm
        ((Scheme.Hom.functionFieldMap (act.iso h⁻¹).hom).hom _)
    rw [functionFieldRingEquivOfIso_symm_apply, functionFieldRingEquivOfIso_symm_apply]
    have hff_eq : Scheme.Hom.functionFieldMap (act.iso γ).hom ≫
        Scheme.Hom.functionFieldMap (act.iso h⁻¹).hom =
      Scheme.Hom.functionFieldMap (act.iso h⁻¹).hom ≫
        Scheme.Hom.functionFieldMap (act.iso (h * γ * h⁻¹)).hom := by
      rw [← functionFieldMap_comp_eq, ← functionFieldMap_comp_eq]
      have hEq : (act.iso h⁻¹).hom ≫ (act.iso γ).hom =
          (act.iso (h * γ * h⁻¹)).hom ≫ (act.iso h⁻¹).hom := by
        rw [← act.iso_mul, ← act.iso_mul]
        congr 2
        group
      exact functionFieldMap_congr hEq
    exact congrArg (fun m => m.hom (algebraMap (C.presheaf.stalk y.1) C.functionField a)) hff_eq
  exact (dvrFixedPointMult_congr
    (bijective_algebraMap_residueField_of_isClosed g y).2
    (bijective_algebraMap_residueField_of_isClosed g y').2
    eStalk
    (stalkAlgEquivOfIso g (act.iso γ) (act.comp_struct γ) y hy)
    (stalkAlgEquivOfIso g (act.iso (h * γ * h⁻¹)) (act.comp_struct (h * γ * h⁻¹)) y' hy')
    hcomm).symm

/-- Conjugation invariance of `wildDepth` along an orbit: `wildDepth(F_{h • y}, h γ h⁻¹) = wildDepth(F_y, γ)`. -/
lemma wildDepth_curveRamificationFiltration_conj
    {k : Type u} [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]
    {C : Scheme.{u}} (g : C ⟶ Spec (.of k)) [IsCurve k g] [Smooth g] [IsProper g]
    {G : Type*} [Group G] [Finite G] (act : CurveAutAction g G)
    (h : G) (y : Stacks.Zeta.ClosedPoint C) (γ : act.stabilizer y) (hγ : γ ≠ 1)
    (hy' : (act.iso (h * γ.1 * h⁻¹)).hom.base (act.actPoint h y).1 = (act.actPoint h y).1) :
    Swan.wildDepth (curveRamificationFiltration p g act (act.actPoint h y)) ⟨h * γ.1 * h⁻¹, hy'⟩ =
      Swan.wildDepth (curveRamificationFiltration p g act y) γ := by
  have hγ' : (⟨h * γ.1 * h⁻¹, hy'⟩ : act.stabilizer (act.actPoint h y)) ≠ 1 := by
    intro h1
    apply hγ
    apply Subtype.ext
    have hval : h * γ.1 * h⁻¹ = 1 := congrArg Subtype.val h1
    have h2 : γ.1 = h⁻¹ * (h * γ.1 * h⁻¹) * h := by group
    rw [h2, hval, mul_one, inv_mul_cancel]; rfl
  rw [wildDepth_curveRamificationFiltration p g act (act.actPoint h y) hγ',
    wildDepth_curveRamificationFiltration p g act y hγ]
  congr 1
  exact curveFixedPointMult_conj g act h y γ.1 γ.2

/-- Inversion invariance of `wildDepth`: `wildDepth(F_y, γ⁻¹) = wildDepth(F_y, γ)`. -/
lemma wildDepth_curveRamificationFiltration_inv
    {k : Type u} [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]
    {C : Scheme.{u}} (g : C ⟶ Spec (.of k)) [IsCurve k g] [Smooth g] [IsProper g]
    {G : Type*} [Group G] [Finite G] (act : CurveAutAction g G)
    (y : Stacks.Zeta.ClosedPoint C) (γ : act.stabilizer y) (hγ : γ ≠ 1) :
    Swan.wildDepth (curveRamificationFiltration p g act y) γ⁻¹ =
      Swan.wildDepth (curveRamificationFiltration p g act y) γ := by
  have hγinv : γ⁻¹ ≠ 1 := inv_ne_one.mpr hγ
  rw [wildDepth_curveRamificationFiltration p g act y hγinv,
    wildDepth_curveRamificationFiltration p g act y hγ]
  congr 1
  have hφ_symm : (act.iso γ.1).symm.hom ≫ g = g := by
    rw [← act.iso_inv_eq_symm]; exact act.comp_struct γ.1⁻¹
  have hy_symm : (act.iso γ.1).symm.hom.base y.1 = y.1 := by
    rw [← act.iso_inv_eq_symm]; exact (act.stabilizer y).inv_mem γ.2
  rw [← curveFixedPointMult_symm g (act.iso γ.1) (act.comp_struct γ.1) y γ.2 hφ_symm hy_symm]
  let _ : Algebra k (C.presheaf.stalk y.1) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop ≫ C.presheaf.germ ⊤ y.1 (Set.mem_univ _)).hom.toAlgebra
  have : IsDiscreteValuationRing (C.presheaf.stalk y.1) :=
    IsCurve.isDiscreteValuationRing_stalk_of_isClosed k g y.2
  have hy_inv : (act.iso γ.1⁻¹).hom.base y.1 = y.1 := (act.stabilizer y).inv_mem γ.2
  change dvrFixedPointMult (stalkAlgEquivOfIso g (act.iso γ.1⁻¹) (act.comp_struct γ.1⁻¹) y hy_inv) =
    dvrFixedPointMult (stalkAlgEquivOfIso g (act.iso γ.1).symm hφ_symm y hy_symm)
  congr 1
  let _ := Stacks.Zeta.ffAlg g
  apply AlgEquiv.ext; intro a
  apply IsFractionRing.injective (C.presheaf.stalk y.1) C.functionField
  rw [← functionFieldAlgEquivOfIso_algebraMap_stalk g (act.iso γ.1⁻¹) (act.comp_struct γ.1⁻¹) y hy_inv a,
    ← functionFieldAlgEquivOfIso_algebraMap_stalk g (act.iso γ.1).symm hφ_symm y hy_symm a]
  change (Stacks.Chow.functionFieldRingEquivOfIso (act.iso γ.1⁻¹)).symm _ =
    (Stacks.Chow.functionFieldRingEquivOfIso (act.iso γ.1).symm).symm _
  rw [act.iso_inv_eq_symm]

open scoped Classical in
/-- Local Hilbert different sum at a closed point `y` expressed via `curveRamificationFiltration`:
`∑_{γ ∈ G_y \ {1}} i_y(γ) = (|G_{y, 0}| - 1) + ∑_{i = 1}^{bound} (|G_{y, i}| - 1)`. -/
lemma sum_curveFixedPointMult_eq_ramification_subgroups
    {k : Type u} [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]
    {C : Scheme.{u}} (g : C ⟶ Spec (.of k)) [IsCurve k g] [Smooth g] [IsProper g]
    {G : Type*} [Group G] [Fintype G] (act : CurveAutAction g G)
    (y : Stacks.Zeta.ClosedPoint C) :
    let F := curveRamificationFiltration p g act y
    ∑ γ ∈ (Finset.univ : Finset (act.stabilizer y)).filter (fun γ => γ ≠ 1),
        curveFixedPointMult g (act.iso γ.1) (act.comp_struct γ.1) y γ.2 =
      (Nat.card (F.G_sub 0) - 1) +
        ∑ i ∈ Finset.Icc 1 F.bound, (Nat.card (F.G_sub i) - 1) := by
  classical
  dsimp only
  let _ : Algebra k (C.presheaf.stalk y.1) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop ≫ C.presheaf.germ ⊤ y.1 (Set.mem_univ _)).hom.toAlgebra
  have : IsDiscreteValuationRing (C.presheaf.stalk y.1) :=
    IsCurve.isDiscreteValuationRing_stalk_of_isClosed k g y.2
  have h1 := sum_dvrFixedPointMult_eq_sum_ramification_subgroups (p := p)
    (bijective_algebraMap_residueField_of_isClosed g y).2
    (act.actStalk y) (act.actStalk_injective y)
  have hIcc : Finset.Icc 0 (curveRamificationFiltration p g act y).bound =
      insert 0 (Finset.Icc 1 (curveRamificationFiltration p g act y).bound) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have h0not : (0 : ℕ) ∉ Finset.Icc 1 (curveRamificationFiltration p g act y).bound := by simp
  have hsum_eq :
      ∑ γ ∈ (Finset.univ : Finset (act.stabilizer y)).filter (fun γ => γ ≠ 1),
        curveFixedPointMult g (act.iso γ.1) (act.comp_struct γ.1) y γ.2 =
      ∑ γ ∈ (Finset.univ : Finset (act.stabilizer y)).filter (fun γ => γ ≠ 1),
        dvrFixedPointMult (act.actStalk y γ) := by
    refine Finset.sum_congr rfl fun γ _ => ?_
    have hφ_symm : (act.iso γ.1).symm.hom ≫ g = g := by
      rw [← act.iso_inv_eq_symm]; exact act.comp_struct γ.1⁻¹
    have hy_symm : (act.iso γ.1).symm.hom.base y.1 = y.1 := by
      rw [← act.iso_inv_eq_symm]; exact (act.stabilizer y).inv_mem γ.2
    rw [← curveFixedPointMult_symm g (act.iso γ.1) (act.comp_struct γ.1) y γ.2 hφ_symm hy_symm]
    have hy_inv : (act.iso γ.1⁻¹).hom.base y.1 = y.1 := (act.stabilizer y).inv_mem γ.2
    change dvrFixedPointMult (stalkAlgEquivOfIso g (act.iso γ.1).symm hφ_symm y hy_symm) =
      dvrFixedPointMult (stalkAlgEquivOfIso g (act.iso γ.1⁻¹) (act.comp_struct γ.1⁻¹) y hy_inv)
    congr 1
    let _ := Stacks.Zeta.ffAlg g
    apply AlgEquiv.ext; intro a
    apply IsFractionRing.injective (C.presheaf.stalk y.1) C.functionField
    rw [← functionFieldAlgEquivOfIso_algebraMap_stalk g (act.iso γ.1).symm hφ_symm y hy_symm a,
      ← functionFieldAlgEquivOfIso_algebraMap_stalk g (act.iso γ.1⁻¹) (act.comp_struct γ.1⁻¹) y hy_inv a]
    change (Stacks.Chow.functionFieldRingEquivOfIso (act.iso γ.1).symm).symm _ =
      (Stacks.Chow.functionFieldRingEquivOfIso (act.iso γ.1⁻¹)).symm _
    rw [act.iso_inv_eq_symm]
  rw [hsum_eq]
  have h1' : ∑ γ ∈ (Finset.univ : Finset (act.stabilizer y)).filter (fun γ => γ ≠ 1),
        dvrFixedPointMult (act.actStalk y γ) =
      ∑ i ∈ Finset.Icc 0 (curveRamificationFiltration p g act y).bound,
        (Nat.card ((curveRamificationFiltration p g act y).G_sub i) - 1) := by
    convert h1 <;> rfl
  rw [h1', hIcc, Finset.sum_insert h0not]

/-- **Identity Trace (`g = 1`) / Open-Curve Riemann–Hurwitz Formula (`eulerChar_galois_cover_eq`)**:
For a finite Galois cover `π : C ⟶ X` of smooth proper curves over `k` (`CharP k p`) with Galois
group `G`, unramified outside `B ⊆ X` (`S = π⁻¹(B) ⊆ C`):
`χ_c(C \ S) = |G| * χ_c(X \ B) - ∑_{x ∈ B} (|G| / |G_{x, 0}|) * ∑_{i=1}^{bound} (|G_{x, i}| - 1)`. -/
theorem eulerChar_galois_cover_eq
    {k : Type u} [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]
    {C X : Scheme.{u}}
    (g : C ⟶ Spec (.of k)) (gX : X ⟶ Spec (.of k))
    [IsCurve k g] [Smooth g] [IsProper g]
    [IsCurve k gX] [Smooth gX] [IsProper gX]
    (π : C ⟶ X) [IsDominant π] [IsFinite π] (hπ : π ≫ gX = g)
    {G : Type*} [Group G] [Fintype G] (act : CurveAutAction g G)
    (hinv : ∀ γ : G, (act.iso γ).hom ≫ π = π)
    (heL : letI : MulSemiringAction G C.functionField := act.fieldMulSemiringAction
      ∃ eL : X.functionField ≃+* FixedPoints.subfield G C.functionField,
        ∀ z : X.functionField,
          ((eL z : FixedPoints.subfield G C.functionField) : C.functionField) =
            (Scheme.Hom.functionFieldMap π).hom z)
    (B : Finset (Stacks.Zeta.ClosedPoint X))
    (S : Finset (Stacks.Zeta.ClosedPoint C))
    (hS_iff : ∀ y : Stacks.Zeta.ClosedPoint C, y ∈ S ↔ mapClosedPointOfFinite π y ∈ B)
    (hunram : ∀ (y : Stacks.Zeta.ClosedPoint C) (γ : G),
      γ ≠ 1 → (act.iso γ).hom.base y.1 = y.1 → mapClosedPointOfFinite π y ∈ B)
    (y_x : (x : {x : Stacks.Zeta.ClosedPoint X // x ∈ B}) → Stacks.Zeta.ClosedPoint C)
    (hy_x : ∀ x : {x : Stacks.Zeta.ClosedPoint X // x ∈ B}, π.base (y_x x).1 = x.1.1) :
    (((2 : ℤ) - 2 * (genus g : ℤ) - (S.card : ℤ)) : ℚ) =
      (Nat.card G : ℚ) * (((2 : ℤ) - 2 * (genus gX : ℤ) - (B.card : ℤ)) : ℚ) -
      ∑ x ∈ B.attach,
        ((Nat.card G : ℚ) / (Nat.card ((curveRamificationFiltration p g act (y_x x)).G_sub 0) : ℚ)) *
          ∑ i ∈ Finset.Icc 1 (curveRamificationFiltration p g act (y_x x)).bound,
            ((Nat.card ((curveRamificationFiltration p g act (y_x x)).G_sub i) - 1 : ℕ) : ℚ) := by
  classical
  let _ := locallyOfFiniteType_of_isCurve_comp k g gX π hπ
  have : IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop) :=
    isIso_globalSections_of_smoothProperCurve g
  have : IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ gX.appTop) :=
    isIso_globalSections_of_smoothProperCurve gX
  obtain ⟨hdeg, hdf⟩ := galois_degreeOver_and_genericallyEtale g gX π hπ act heL
  obtain ⟨_, hFib, hLoc⟩ := galois_fiber_structure g gX π hπ act hinv heL
  have hRH := two_mul_genus_sub_two_eq_degreeOver_mul_add_finsum g gX π hπ hdf
  rw [hdeg] at hRH
  -- Express the Riemann–Hurwitz different finsum as a finite sum over `S`!
  let d_pt : Stacks.Zeta.ClosedPoint C → ℕ := fun y =>
    ∑ γ ∈ (Finset.univ : Finset (act.stabilizer y)).filter (fun γ => γ ≠ 1),
      curveFixedPointMult g (act.iso γ.1) (act.comp_struct γ.1) y γ.2
  have hRH_S : 2 * (genus g : ℤ) - 2 = (2 * (genus gX : ℤ) - 2) * (Fintype.card G : ℤ) +
      ((∑ y ∈ S, d_pt y : ℕ) : ℤ) := by
    rw [hRH]
    congr 2
    refine (finsum_congr (g := d_pt) fun y => ?_).trans ?_
    · rw [finrank_residueField_of_isClosed g y, mul_one]
      convert (hLoc y).2
    · refine finsum_eq_sum_of_support_subset _ (s := S) fun y hy => ?_
      by_contra hnotS
      apply hy
      refine Finset.sum_eq_zero fun γ hγ => ?_
      exfalso
      have hγ1 : γ.1 ≠ 1 := fun h1 => (Finset.mem_filter.mp hγ).2 (Subtype.ext h1)
      exact hnotS ((hS_iff y).mpr (hunram y γ.1 hγ1 γ.2))
  -- Partition `S` into fibers over `B`!
  have hmaps : ∀ y ∈ S, mapClosedPointOfFinite π y ∈ B := fun y hy => (hS_iff y).mp hy
  have hsum_S_plus_d :
      ((S.card + ∑ y ∈ S, d_pt y : ℕ) : ℚ) =
      (Nat.card G : ℚ) * (B.card : ℚ) +
      ∑ x ∈ B.attach,
        ((Nat.card G : ℚ) / (Nat.card ((curveRamificationFiltration p g act (y_x x)).G_sub 0) : ℚ)) *
          ∑ i ∈ Finset.Icc 1 (curveRamificationFiltration p g act (y_x x)).bound,
            ((Nat.card ((curveRamificationFiltration p g act (y_x x)).G_sub i) - 1 : ℕ) : ℚ) := by
    have hLHS_comb : S.card + ∑ y ∈ S, d_pt y = ∑ y ∈ S, (1 + d_pt y) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hLHS_comb, ← Finset.sum_fiberwise_of_maps_to hmaps, Nat.cast_sum,
      ← Finset.sum_attach B (fun x => ((∑ y ∈ S.filter (fun y => mapClosedPointOfFinite π y = x),
        (1 + d_pt y) : ℕ) : ℚ))]
    have hRHS_comb :
        (Nat.card G : ℚ) * (B.card : ℚ) +
          ∑ x ∈ B.attach,
            ((Nat.card G : ℚ) / (Nat.card ((curveRamificationFiltration p g act (y_x x)).G_sub 0) : ℚ)) *
              ∑ i ∈ Finset.Icc 1 (curveRamificationFiltration p g act (y_x x)).bound,
                ((Nat.card ((curveRamificationFiltration p g act (y_x x)).G_sub i) - 1 : ℕ) : ℚ) =
        ∑ x ∈ B.attach,
          ((Nat.card G : ℚ) +
            ((Nat.card G : ℚ) / (Nat.card ((curveRamificationFiltration p g act (y_x x)).G_sub 0) : ℚ)) *
              ∑ i ∈ Finset.Icc 1 (curveRamificationFiltration p g act (y_x x)).bound,
                ((Nat.card ((curveRamificationFiltration p g act (y_x x)).G_sub i) - 1 : ℕ) : ℚ)) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_attach, nsmul_eq_mul, mul_comm]
    rw [hRHS_comb]
    refine Finset.sum_congr rfl fun x _ => ?_
    let fib := S.filter (fun y => mapClosedPointOfFinite π y = x.1)
    have hfib : ∀ y : Stacks.Zeta.ClosedPoint C, y ∈ fib ↔ π.base y.1 = x.1.1 := fun y => by
      simp only [fib, Finset.mem_filter, hS_iff]
      constructor
      · rintro ⟨_, hEq⟩; exact congrArg Subtype.val hEq
      · intro hy
        have hEq : mapClosedPointOfFinite π y = x.1 := Subtype.ext hy
        exact ⟨hEq ▸ x.2, hEq⟩
    -- Every `y ∈ fib` has the same `d_pt y = d_pt (y_x x)` by conjugation invariance!
    have hd_const : ∀ y ∈ fib, d_pt y = d_pt (y_x x) := fun y hy => by
      obtain ⟨h, hh⟩ := (hFib x.1).2.2 ⟨y_x x, hy_x x⟩ ⟨y, (hfib y).mp hy⟩
      have hh' : act.actPoint h (y_x x) = y := hh
      dsimp only [d_pt]
      symm
      refine Finset.sum_bij (fun (γ : act.stabilizer (y_x x)) _ =>
          (⟨h * γ.1 * h⁻¹, by
            rw [← hh']
            have hact : act.actPoint (h * γ.1 * h⁻¹) (act.actPoint h (y_x x)) =
                act.actPoint h (y_x x) := by
              rw [← Equiv.Perm.mul_apply, ← map_mul, show h * γ.1 * h⁻¹ * h = h * γ.1 by group,
                map_mul, Equiv.Perm.mul_apply]
              have hs : act.actPoint γ.1 (y_x x) = y_x x := Subtype.ext γ.2
              rw [hs]
            exact congrArg Subtype.val hact⟩ : act.stabilizer y))
        ?_ ?_ ?_ ?_
      · intro γ hγ
        rw [Finset.mem_filter] at hγ ⊢
        refine ⟨Finset.mem_univ _, fun h1 => hγ.2 (Subtype.ext ?_)⟩
        have hval : h * γ.1 * h⁻¹ = 1 := congrArg Subtype.val h1
        have h2 : γ.1 = h⁻¹ * (h * γ.1 * h⁻¹) * h := by group
        rw [h2, hval, mul_one, inv_mul_cancel]; rfl
      · intro γ₁ _ γ₂ _ heq
        apply Subtype.ext
        have hval : h * γ₁.1 * h⁻¹ = h * γ₂.1 * h⁻¹ := congrArg Subtype.val heq
        have h1 : γ₁.1 = h⁻¹ * (h * γ₁.1 * h⁻¹) * h := by group
        have h2 : γ₂.1 = h⁻¹ * (h * γ₂.1 * h⁻¹) * h := by group
        rw [h1, hval, ← h2]
      · intro γ hγ
        rw [Finset.mem_filter] at hγ
        let γ' : act.stabilizer (y_x x) := ⟨h⁻¹ * γ.1 * h, by
          have hact : act.actPoint (h⁻¹ * γ.1 * h) (y_x x) = y_x x := by
            rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hh']
            have hs : act.actPoint γ.1 y = y := Subtype.ext γ.2
            rw [hs, ← hh', ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one,
              Equiv.Perm.one_apply]
          exact congrArg Subtype.val hact⟩
        refine ⟨γ', Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h1 => hγ.2 (Subtype.ext ?_)⟩,
          Subtype.ext (by dsimp only [γ']; group)⟩
        have hval : h⁻¹ * γ.1 * h = 1 := congrArg Subtype.val h1
        have h2 : γ.1 = h * (h⁻¹ * γ.1 * h) * h⁻¹ := by group
        rw [h2, hval, mul_one, mul_inv_cancel]; rfl
      · intro γ _
        have hconj := curveFixedPointMult_conj g act h (y_x x) γ.1 γ.2
        subst hh'
        exact hconj.symm
    -- Orbit-stabilizer cardinality: `|fib| * |I_{y_x}| = |G|`!
    have hcard_fib : (fib.card : ℚ) =
        (Nat.card G : ℚ) / (Nat.card ((curveRamificationFiltration p g act (y_x x)).G_sub 0) : ℚ) := by
      have horb := galois_orbit_sum_eq_stabilizer_smul act hinv x.1 fib hfib (hFib x.1).2.2
        (y_x x) (hy_x x) (fun _ => (1 : ℕ))
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at horb
      have hG0 : Nat.card ((curveRamificationFiltration p g act (y_x x)).G_sub 0) =
          Nat.card (act.stabilizer (y_x x)) := by
        rw [curveRamificationFiltration_zero, Nat.card_congr Subgroup.topEquiv.toEquiv]
      rw [hG0, Nat.card_eq_fintype_card, horb]
      have hstab_ne : (Nat.card (act.stabilizer (y_x x)) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.card_pos (α := act.stabilizer (y_x x))).ne'
      push_cast
      field_simp [hstab_ne]
    -- Compute `∑ y ∈ fib, (1 + d_pt y) = fib.card * (|G_{x, 0}| + ∑_{i=1}^B (|G_{x,i}| - 1))`!
    have hsum_fib : ∑ y ∈ fib, (1 + d_pt y) = fib.card * (1 + d_pt (y_x x)) := by
      rw [Finset.sum_congr rfl fun y hy => by rw [hd_const y hy], Finset.sum_const, smul_eq_mul]
    have hd_yx := sum_curveFixedPointMult_eq_ramification_subgroups p g act (y_x x)
    have hG0_pos : 1 ≤ Nat.card ((curveRamificationFiltration p g act (y_x x)).G_sub 0) :=
      Nat.card_pos
    have h1_add_d : 1 + d_pt (y_x x) =
        Nat.card ((curveRamificationFiltration p g act (y_x x)).G_sub 0) +
          ∑ i ∈ Finset.Icc 1 (curveRamificationFiltration p g act (y_x x)).bound,
            (Nat.card ((curveRamificationFiltration p g act (y_x x)).G_sub i) - 1) := by
      dsimp only [d_pt]
      rw [hd_yx]
      omega
    have hG0_ne : (Nat.card ((curveRamificationFiltration p g act (y_x x)).G_sub 0) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by omega)
    change ((∑ y ∈ fib, (1 + d_pt y) : ℕ) : ℚ) = _
    rw [hsum_fib, h1_add_d, Nat.cast_mul, hcard_fib, Nat.cast_add, Nat.cast_sum, mul_add]
    congr 1
    field_simp [hG0_ne]
  have hRH_Q : ((2 * (genus g : ℤ) - 2 : ℤ) : ℚ) =
      ((2 * (genus gX : ℤ) - 2 : ℤ) : ℚ) * (Nat.card G : ℚ) + ((∑ y ∈ S, d_pt y : ℕ) : ℚ) := by
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast hRH_S
  push_cast at hsum_S_plus_d hRH_Q ⊢
  linear_combination -hRH_Q - hsum_S_plus_d

/-- The diagonal `K[G]`-representation on `(K ⊗_{ℚ_[ℓ]} H_c^i(C \ S, ℚ_[ℓ])) ⊗_K V`
for ANY field extension `K / ℚ_[ℓ]` and ANY `K[G]`-representation `ρ : Representation K G V`. -/
noncomputable def openCompactTensorRep
    {k : Type u} [Field k] {C : Scheme.{u}} {g : C ⟶ Spec (.of k)}
    {G : Type*} [Group G] (act : CurveAutAction g G)
    (S : Finset (Stacks.Zeta.ClosedPoint C)) (hS : ∀ γ : G, ∀ y ∈ S, act.actPoint γ y ∈ S)
    (ℓ : ℕ) [Fact ℓ.Prime]
    (K : Type*) [Field K] [Algebra ℚ_[ℓ] K]
    {V : Type*} [AddCommGroup V] [Module K V]
    (ρ : Representation K G V) (i : ℕ) :
    Representation K G ((K ⊗[ℚ_[ℓ]] curveOpenCompactCohomologyRat C S ℓ i) ⊗[K] V) where
  toFun γ := TensorProduct.map
    ((openCompactCohomologyRep act S hS ℓ i γ).baseChange K) (ρ γ)
  map_one' := by
    refine LinearMap.ext fun x => ?_
    induction x using TensorProduct.inductionOn with
    | tmul a v =>
      simp only [TensorProduct.map_tmul, map_one, Module.End.one_apply]
      congr 1
      induction a using TensorProduct.inductionOn with
      | tmul c h => simp
      | add a₁ a₂ ha₁ ha₂ =>
        change ((1 : Module.End ℚ_[ℓ] _).baseChange K) (a₁ + a₂) = a₁ + a₂
        rw [map_add, ha₁, ha₂]
    | add x y hx hy => rw [map_add, hx, hy]; rfl
  map_mul' γ₁ γ₂ := by
    refine LinearMap.ext fun x => ?_
    induction x using TensorProduct.inductionOn with
    | tmul a v =>
      simp only [TensorProduct.map_tmul, map_mul, Module.End.mul_apply]
      congr 1
      exact LinearMap.congr_fun (LinearMap.baseChange_comp _ _) a
    | add x y hx hy => rw [map_add, map_add, hx, hy]

set_option maxHeartbeats 600000 in
/-- **Characteristic-0 1D Grothendieck–Ogg–Shafarevich Formula for Finite Galois Covers of Curves**:
Let `π : C ⟶ X` be a finite Galois cover of connected smooth proper curves over an algebraically
closed field `k` of characteristic `p ≠ ℓ` with finite Galois group `G`, étale outside a finite
branch locus `B ⊆ X` (`S = π⁻¹(B) ⊆ C`, `U = C \ S`, `U₀ = X \ B`).
For ANY field `K` with `[Algebra ℚ_[ℓ] K]` and ANY finite-dimensional `K[G]`-representation
`ρ : Representation K G V`:
`∑_{i=0}^2 (-1)^i dim_K (H_c^i(U, K) ⊗_K V)^G = dim_K(V) * χ_c(U₀) - ∑_{x ∈ B} swanConductor(F_x, ρ|_{I_x})`. -/
theorem gos_charZero_finite_galois_curve
    {k : Type u} [Field k] [IsAlgClosed k] (p ℓ : ℕ) [hp : Fact p.Prime] [hℓ : Fact ℓ.Prime]
    [CharP k p] (hpℓ : p ≠ ℓ)
    {C X : Scheme.{u}}
    (g : C ⟶ Spec (.of k)) (gX : X ⟶ Spec (.of k))
    [IsCurve k g] [Smooth g] [IsProper g]
    [IsCurve k gX] [Smooth gX] [IsProper gX]
    (π : C ⟶ X) [IsDominant π] [IsFinite π] (hπ : π ≫ gX = g)
    {G : Type*} [Group G] [Fintype G] (act : CurveAutAction g G)
    (hinv : ∀ γ : G, (act.iso γ).hom ≫ π = π)
    (heL : letI : MulSemiringAction G C.functionField := act.fieldMulSemiringAction
      ∃ eL : X.functionField ≃+* FixedPoints.subfield G C.functionField,
        ∀ z : X.functionField,
          ((eL z : FixedPoints.subfield G C.functionField) : C.functionField) =
            (Scheme.Hom.functionFieldMap π).hom z)
    (B : Finset (Stacks.Zeta.ClosedPoint X))
    (S : Finset (Stacks.Zeta.ClosedPoint C))
    (hS : ∀ γ : G, ∀ y ∈ S, act.actPoint γ y ∈ S)
    (hS_iff : ∀ y : Stacks.Zeta.ClosedPoint C, y ∈ S ↔ mapClosedPointOfFinite π y ∈ B)
    (hunram : ∀ (y : Stacks.Zeta.ClosedPoint C) (γ : G),
      γ ≠ 1 → (act.iso γ).hom.base y.1 = y.1 → mapClosedPointOfFinite π y ∈ B)
    (y_x : (x : {x : Stacks.Zeta.ClosedPoint X // x ∈ B}) → Stacks.Zeta.ClosedPoint C)
    (hy_x : ∀ x : {x : Stacks.Zeta.ClosedPoint X // x ∈ B}, π.base (y_x x).1 = x.1.1)
    (K : Type*) [Field K] [Algebra ℚ_[ℓ] K]
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρ : Representation K G V) :
    ∑ i ∈ Finset.range 3, (-1 : K) ^ i *
        (Module.finrank K
          (Swan.invariantsSubmodule (openCompactTensorRep act S hS ℓ K ρ i) ⊤) : K) =
      (Module.finrank K V : K) * (((2 : ℤ) - 2 * (genus gX : ℤ) - (B.card : ℤ)) : K) -
      ∑ x ∈ B.attach,
        (Swan.swanConductor (curveRamificationFiltration p g act (y_x x))
          (ρ.comp (act.stabilizer (y_x x)).subtype) : K) := by
  classical
  have hℓk : (ℓ : k) ≠ 0 := by
    intro h0
    exact hpℓ ((Nat.prime_dvd_prime_iff_eq hp.out hℓ.out).mp ((CharP.cast_eq_zero_iff k p ℓ).mp h0))
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[ℓ] K).injective
  obtain ⟨_, hFib, _⟩ := galois_fiber_structure g gX π hπ act hinv heL
  have hcardG_ne : (Nat.card G : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos (α := G)).ne'
  have hcard_top : Nat.card (⊤ : Subgroup G) = Nat.card G :=
    Nat.card_congr Subgroup.topEquiv.toEquiv
  have hcard_top_ne : (Nat.card (⊤ : Subgroup G) : K) ≠ 0 := hcard_top ▸ hcardG_ne
  -- Step 1: Express each invariant dimension as `(1/|G|) ∑_{γ : G} Tr(H_c^i(γ)) * Tr(ρ γ)`!
  have hfin_i : ∀ i : ℕ,
      (Module.finrank K
          (Swan.invariantsSubmodule (openCompactTensorRep act S hS ℓ K ρ i) ⊤) : K) =
        (Nat.card G : K)⁻¹ * ∑ γ : G,
          algebraMap ℚ_[ℓ] K
            (LinearMap.trace ℚ_[ℓ] (curveOpenCompactCohomologyRat C S ℓ i)
              (openCompactCohomologyRep act S hS ℓ i γ)) *
          LinearMap.trace K V (ρ γ) := by
    intro i
    have : Module.Finite ℚ_[ℓ] (curveOpenCompactCohomologyRat C S ℓ i) :=
      finiteDimensional_curveOpenCompactCohomologyRat ℓ hℓk g S i
    have htr := Swan.trace_idempotent
      (Swan.avgProj (openCompactTensorRep act S hS ℓ K ρ i) ⊤ hcard_top_ne)
      (Swan.avgProj_idempotent (openCompactTensorRep act S hS ℓ K ρ i) ⊤ hcard_top_ne)
    rw [Swan.range_avgProj_eq_invariants, Swan.avgProj_eq_sum, LinearMap.map_smul, map_sum,
      smul_eq_mul, hcard_top] at htr
    rw [← htr]
    congr 1
    refine (Fintype.sum_equiv (Subgroup.topEquiv (G := G)).toEquiv
        (fun γ : (⊤ : Subgroup G) =>
          LinearMap.trace K _ (openCompactTensorRep act S hS ℓ K ρ i γ.1))
        (fun γ : G =>
          LinearMap.trace K _ (openCompactTensorRep act S hS ℓ K ρ i γ))
        fun _ => rfl).trans ?_
    refine Finset.sum_congr rfl fun γ _ => ?_
    change LinearMap.trace K _
        (TensorProduct.map ((openCompactCohomologyRep act S hS ℓ i γ).baseChange K) (ρ γ)) = _
    rw [LinearMap.trace_tensorProduct', LinearMap.trace_baseChange]
  -- Step 2: Take alternating sum over `i ∈ range 3` and swap with `∑ γ : G`!
  have hLHS_swap :
      ∑ i ∈ Finset.range 3, (-1 : K) ^ i *
          (Module.finrank K
            (Swan.invariantsSubmodule (openCompactTensorRep act S hS ℓ K ρ i) ⊤) : K) =
        (Nat.card G : K)⁻¹ *
          ∑ γ : G,
            algebraMap ℚ_[ℓ] K
              (∑ i ∈ Finset.range 3, (-1 : ℚ_[ℓ]) ^ i *
                LinearMap.trace ℚ_[ℓ] (curveOpenCompactCohomologyRat C S ℓ i)
                  (openCompactCohomologyRep act S hS ℓ i γ)) *
            LinearMap.trace K V (ρ γ) := by
    simp_rw [hfin_i]
    rw [Finset.sum_congr rfl fun i _ => by
      rw [← mul_assoc, mul_comm ((-1 : K) ^ i) ((Nat.card G : K)⁻¹), mul_assoc],
      ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, map_neg, map_one, mul_assoc]
  rw [hLHS_swap, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : G)), mul_add]
  -- Step 3: Evaluate the `γ = 1` term via `eulerChar_galois_cover_eq`!
  have htr_id :
      algebraMap ℚ_[ℓ] K
        (∑ i ∈ Finset.range 3, (-1 : ℚ_[ℓ]) ^ i *
          LinearMap.trace ℚ_[ℓ] (curveOpenCompactCohomologyRat C S ℓ i)
            (openCompactCohomologyRep act S hS ℓ i 1)) =
      (((2 : ℤ) - 2 * (genus g : ℤ) - (S.card : ℤ)) : K) := by
    rw [alt_trace_openCompactCohomologyRep ℓ hℓk g act S hS 1]
    have htr_pic : LinearMap.trace ℚ_[ℓ] (picardTateRat C ℓ) (act.picardTateRatRep ℓ 1) =
        (2 * genus g : ℚ_[ℓ]) := by
      have : Module.Finite ℚ_[ℓ] (picardTateRat C ℓ) := (finrank_picardTateRat ℓ hℓk g).1
      rw [map_one, LinearMap.trace_one, (finrank_picardTateRat ℓ hℓk g).2]
      push_cast; ring
    have hfilt_id : S.filter (fun y : Stacks.Zeta.ClosedPoint C => (act.iso 1).hom.base y.1 = y.1) = S := by
      rw [Finset.filter_eq_self]
      intro y _
      rw [act.iso_one]; rfl
    rw [htr_pic, hfilt_id]
    simp only [map_sub, map_ofNat, map_mul, map_natCast, Int.cast_ofNat, Int.cast_natCast]
  have hEuK :
      (((2 : ℤ) - 2 * (genus g : ℤ) - (S.card : ℤ)) : K) =
      (Nat.card G : K) * (((2 : ℤ) - 2 * (genus gX : ℤ) - (B.card : ℤ)) : K) -
      ∑ x ∈ B.attach,
        ((Nat.card G : K) / (Nat.card ((curveRamificationFiltration p g act (y_x x)).G_sub 0) : K)) *
          ∑ i ∈ Finset.Icc 1 (curveRamificationFiltration p g act (y_x x)).bound,
            ((Nat.card ((curveRamificationFiltration p g act (y_x x)).G_sub i) - 1 : ℕ) : K) := by
    have hQ := eulerChar_galois_cover_eq p g gX π hπ act hinv heL B S hS_iff hunram y_x hy_x
    have hmap := congrArg (Rat.castHom K) hQ
    simp only [map_sub, map_mul, map_div₀, map_sum, map_intCast, map_natCast, map_ofNat] at hmap
    exact hmap
  have hterm_one :
      (Nat.card G : K)⁻¹ *
        (algebraMap ℚ_[ℓ] K
          (∑ i ∈ Finset.range 3, (-1 : ℚ_[ℓ]) ^ i *
            LinearMap.trace ℚ_[ℓ] (curveOpenCompactCohomologyRat C S ℓ i)
              (openCompactCohomologyRep act S hS ℓ i 1)) *
          LinearMap.trace K V (ρ 1)) =
      (Module.finrank K V : K) * (((2 : ℤ) - 2 * (genus gX : ℤ) - (B.card : ℤ)) : K) -
      ∑ x ∈ B.attach,
        (Nat.card ((curveRamificationFiltration p g act (y_x x)).G_sub 0) : K)⁻¹ *
          ((∑ i ∈ Finset.Icc 1 (curveRamificationFiltration p g act (y_x x)).bound,
              ((Nat.card ((curveRamificationFiltration p g act (y_x x)).G_sub i) - 1 : ℕ) : K)) *
            (Module.finrank K V : K)) := by
    rw [htr_id, map_one, LinearMap.trace_one, hEuK, sub_mul, mul_sub]
    congr 1
    · rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hcardG_ne, one_mul, mul_comm]
    · rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [div_eq_mul_inv]
      have hG0_ne : (Nat.card ((curveRamificationFiltration p g act (y_x x)).G_sub 0) : K) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.card_pos).ne'
      field_simp [hcardG_ne, hG0_ne]
  -- Step 4: Evaluate the `γ ≠ 1` sum via `lefschetz_trace_open_curve_eq_sum_wildDepth`!
  have hterm_ne :
      (Nat.card G : K)⁻¹ *
        ∑ γ ∈ (Finset.univ : Finset G).erase 1,
          algebraMap ℚ_[ℓ] K
            (∑ i ∈ Finset.range 3, (-1 : ℚ_[ℓ]) ^ i *
              LinearMap.trace ℚ_[ℓ] (curveOpenCompactCohomologyRat C S ℓ i)
                (openCompactCohomologyRep act S hS ℓ i γ)) *
            LinearMap.trace K V (ρ γ) =
      ∑ x ∈ B.attach,
        (Nat.card ((curveRamificationFiltration p g act (y_x x)).G_sub 0) : K)⁻¹ *
          ∑ γ ∈ Finset.univ.filter (fun γ : act.stabilizer (y_x x) =>
              γ ≠ 1 ∧ γ ∈ (curveRamificationFiltration p g act (y_x x)).G_sub 1),
            (Swan.wildDepth (curveRamificationFiltration p g act (y_x x)) γ : K) *
              LinearMap.trace K V (ρ (γ.1)⁻¹) := by
    -- Rewrite each `γ ≠ 1` term as a sum over `y ∈ S`!
    have hgamma_sum :
        ∑ γ ∈ (Finset.univ : Finset G).erase 1,
          algebraMap ℚ_[ℓ] K
            (∑ i ∈ Finset.range 3, (-1 : ℚ_[ℓ]) ^ i *
              LinearMap.trace ℚ_[ℓ] (curveOpenCompactCohomologyRat C S ℓ i)
                (openCompactCohomologyRep act S hS ℓ i γ)) *
            LinearMap.trace K V (ρ γ) =
        ∑ γ ∈ (Finset.univ : Finset G).erase 1,
          ∑ y ∈ S,
            (if hy : (act.iso γ).hom.base y.1 = y.1 then
              (Swan.wildDepth (curveRamificationFiltration p g act y) ⟨γ, hy⟩ : K) *
                LinearMap.trace K V (ρ γ)
            else 0) := by
      refine Finset.sum_congr rfl fun γ hγ => ?_
      have hγ1 : γ ≠ 1 := (Finset.mem_erase.mp hγ).1
      rw [lefschetz_trace_open_curve_eq_sum_wildDepth p ℓ hpℓ g act S hS hγ1
        (fun y hy => (hS_iff y).mpr (hunram y γ hγ1 hy)),
        map_sum, Finset.sum_mul]
      have hfilt :
          ∑ y ∈ S,
            (if hy : (act.iso γ).hom.base y.1 = y.1 then
              (Swan.wildDepth (curveRamificationFiltration p g act y) ⟨γ, hy⟩ : K) *
                LinearMap.trace K V (ρ γ)
            else 0) =
          ∑ y ∈ S.filter (fun y : Stacks.Zeta.ClosedPoint C => (act.iso γ).hom.base y.1 = y.1),
            (if hy : (act.iso γ).hom.base y.1 = y.1 then
              (Swan.wildDepth (curveRamificationFiltration p g act y) ⟨γ, hy⟩ : K) *
                LinearMap.trace K V (ρ γ)
            else 0) := by
        refine (Finset.sum_subset (Finset.filter_subset _ _) fun y hyS hnot => ?_).symm
        exact dite_eq_right_iff.mpr fun hfix => absurd (Finset.mem_filter.mpr ⟨hyS, hfix⟩) hnot
      rw [hfilt, ← Finset.sum_attach (S.filter _)]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hy := (Finset.mem_filter.mp y.2).2
      simp only [hy, ↓reduceDIte, map_natCast]
    rw [hgamma_sum, Finset.sum_comm]
    -- For each `y ∈ S`, rewrite the inner sum over `γ ∈ G \ {1}` as a sum over `γ ∈ I_y \ {1}`!
    have hinner_y : ∀ y : Stacks.Zeta.ClosedPoint C,
        ∑ γ ∈ (Finset.univ : Finset G).erase 1,
          (if hy : (act.iso γ).hom.base y.1 = y.1 then
            (Swan.wildDepth (curveRamificationFiltration p g act y) ⟨γ, hy⟩ : K) *
              LinearMap.trace K V (ρ γ)
          else 0) =
        ∑ γ ∈ (Finset.univ : Finset (act.stabilizer y)).filter (fun γ => γ ≠ 1),
          (Swan.wildDepth (curveRamificationFiltration p g act y) γ : K) *
            LinearMap.trace K V (ρ γ.1) := by
      intro y
      have hfilt :
          ∑ γ ∈ (Finset.univ : Finset G).erase 1,
            (if hy : (act.iso γ).hom.base y.1 = y.1 then
              (Swan.wildDepth (curveRamificationFiltration p g act y) ⟨γ, hy⟩ : K) *
                LinearMap.trace K V (ρ γ)
            else 0) =
          ∑ γ ∈ ((Finset.univ : Finset G).erase 1).filter (fun γ => (act.iso γ).hom.base y.1 = y.1),
            (if hy : (act.iso γ).hom.base y.1 = y.1 then
              (Swan.wildDepth (curveRamificationFiltration p g act y) ⟨γ, hy⟩ : K) *
                LinearMap.trace K V (ρ γ)
            else 0) := by
        refine (Finset.sum_subset (Finset.filter_subset _ _) fun γ hγ hnot => ?_).symm
        exact dite_eq_right_iff.mpr fun hfix => absurd (Finset.mem_filter.mpr ⟨hγ, hfix⟩) hnot
      rw [hfilt]
      symm
      refine Finset.sum_bij (fun (γ : act.stabilizer y) _ => γ.1)
        (fun γ hγ => Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
          ⟨fun h1 => (Finset.mem_filter.mp hγ).2 (Subtype.ext h1), Finset.mem_univ _⟩, γ.2⟩)
        (fun _ _ _ _ heq => Subtype.ext heq)
        (fun γ hγ => by
          rw [Finset.mem_filter, Finset.mem_erase] at hγ
          exact ⟨⟨γ, hγ.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun h1 => hγ.1.1 (congrArg Subtype.val h1)⟩, rfl⟩)
        (fun γ _ => by
          have hγ2 : (act.iso γ.1).hom.base y.1 = y.1 := γ.2
          simp only [hγ2, ↓reduceDIte])
    simp_rw [hinner_y]
    -- Partition `S` by fibers over `B`!
    have hmaps : ∀ y ∈ S, mapClosedPointOfFinite π y ∈ B := fun y hy => (hS_iff y).mp hy
    rw [← Finset.sum_fiberwise_of_maps_to hmaps,
      ← Finset.sum_attach B (fun x =>
        ∑ y ∈ S.filter (fun y => mapClosedPointOfFinite π y = x),
          ∑ γ ∈ (Finset.univ : Finset (act.stabilizer y)).filter (fun γ => γ ≠ 1),
            (Swan.wildDepth (curveRamificationFiltration p g act y) γ : K) *
              LinearMap.trace K V (ρ γ.1)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    let fib := S.filter (fun y => mapClosedPointOfFinite π y = x.1)
    have hfib : ∀ y : Stacks.Zeta.ClosedPoint C, y ∈ fib ↔ π.base y.1 = x.1.1 := fun y => by
      simp only [fib, Finset.mem_filter, hS_iff]
      constructor
      · rintro ⟨_, hEq⟩; exact congrArg Subtype.val hEq
      · intro hy
        have hEq : mapClosedPointOfFinite π y = x.1 := Subtype.ext hy
        exact ⟨hEq ▸ x.2, hEq⟩
    -- Every `y ∈ fib` gives the same inner sum as `y_x x` (by conjugation invariance of `wildDepth` and `Tr(ρ)`)!
    have hconst_y : ∀ y ∈ fib,
        (∑ γ ∈ (Finset.univ : Finset (act.stabilizer y)).filter (fun γ => γ ≠ 1),
          (Swan.wildDepth (curveRamificationFiltration p g act y) γ : K) *
            LinearMap.trace K V (ρ γ.1)) =
        ∑ γ ∈ (Finset.univ : Finset (act.stabilizer (y_x x))).filter (fun γ => γ ≠ 1),
          (Swan.wildDepth (curveRamificationFiltration p g act (y_x x)) γ : K) *
            LinearMap.trace K V (ρ γ.1) := by
      intro y hy
      obtain ⟨h, hh⟩ := (hFib x.1).2.2 ⟨y_x x, hy_x x⟩ ⟨y, (hfib y).mp hy⟩
      have hh' : act.actPoint h (y_x x) = y := hh
      symm
      refine Finset.sum_bij (fun (γ : act.stabilizer (y_x x)) _ =>
          (⟨h * γ.1 * h⁻¹, by
            rw [← hh']
            have hact : act.actPoint (h * γ.1 * h⁻¹) (act.actPoint h (y_x x)) =
                act.actPoint h (y_x x) := by
              rw [← Equiv.Perm.mul_apply, ← map_mul, show h * γ.1 * h⁻¹ * h = h * γ.1 by group,
                map_mul, Equiv.Perm.mul_apply]
              have hs : act.actPoint γ.1 (y_x x) = y_x x := Subtype.ext γ.2
              rw [hs]
            exact congrArg Subtype.val hact⟩ : act.stabilizer y))
        ?_ ?_ ?_ ?_
      · intro γ hγ
        rw [Finset.mem_filter] at hγ ⊢
        refine ⟨Finset.mem_univ _, fun h1 => hγ.2 (Subtype.ext ?_)⟩
        have hval : h * γ.1 * h⁻¹ = 1 := congrArg Subtype.val h1
        have h2 : γ.1 = h⁻¹ * (h * γ.1 * h⁻¹) * h := by group
        rw [h2, hval, mul_one, inv_mul_cancel]; rfl
      · intro γ₁ _ γ₂ _ heq
        apply Subtype.ext
        have hval : h * γ₁.1 * h⁻¹ = h * γ₂.1 * h⁻¹ := congrArg Subtype.val heq
        have h1 : γ₁.1 = h⁻¹ * (h * γ₁.1 * h⁻¹) * h := by group
        have h2 : γ₂.1 = h⁻¹ * (h * γ₂.1 * h⁻¹) * h := by group
        rw [h1, hval, ← h2]
      · intro γ hγ
        rw [Finset.mem_filter] at hγ
        let γ' : act.stabilizer (y_x x) := ⟨h⁻¹ * γ.1 * h, by
          have hact : act.actPoint (h⁻¹ * γ.1 * h) (y_x x) = y_x x := by
            rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hh']
            have hs : act.actPoint γ.1 y = y := Subtype.ext γ.2
            rw [hs, ← hh', ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one,
              Equiv.Perm.one_apply]
          exact congrArg Subtype.val hact⟩
        refine ⟨γ', Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h1 => hγ.2 (Subtype.ext ?_)⟩,
          Subtype.ext (by dsimp only [γ']; group)⟩
        have hval : h⁻¹ * γ.1 * h = 1 := congrArg Subtype.val h1
        have h2 : γ.1 = h * (h⁻¹ * γ.1 * h) * h⁻¹ := by group
        rw [h2, hval, mul_one, mul_inv_cancel]; rfl
      · intro γ hγ
        have hγ1 : γ ≠ 1 := (Finset.mem_filter.mp hγ).2
        have htr_conj : LinearMap.trace K V (ρ (h * γ.1 * h⁻¹)) = LinearMap.trace K V (ρ γ.1) := by
          rw [ρ.map_mul, ρ.map_mul, mul_assoc, LinearMap.trace_mul_comm, mul_assoc,
            ← ρ.map_mul, inv_mul_cancel, ρ.map_one, mul_one]
        rw [htr_conj]
        congr 2
        subst hh'
        exact (wildDepth_curveRamificationFiltration_conj p g act h (y_x x) γ hγ1 _).symm
    -- Orbit-stabilizer: `(|G|⁻¹) * |fib| = |G_{x, 0}|⁻¹`!
    have hcard_fib : (Nat.card G : K)⁻¹ * (fib.card : K) =
        (Nat.card ((curveRamificationFiltration p g act (y_x x)).G_sub 0) : K)⁻¹ := by
      have horb := galois_orbit_sum_eq_stabilizer_smul act hinv x.1 fib hfib (hFib x.1).2.2
        (y_x x) (hy_x x) (fun _ => (1 : ℕ))
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at horb
      have hG0 : Nat.card ((curveRamificationFiltration p g act (y_x x)).G_sub 0) =
          Nat.card (act.stabilizer (y_x x)) := by
        rw [curveRamificationFiltration_zero, Nat.card_congr Subgroup.topEquiv.toEquiv]
      rw [hG0, Nat.card_eq_fintype_card, horb]
      have hstab_ne : (Nat.card (act.stabilizer (y_x x)) : K) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.card_pos).ne'
      have hfib_ne : (fib.card : K) ≠ 0 := by
        have hpos : 0 < fib.card := Finset.card_pos.mpr ⟨y_x x, (hfib (y_x x)).mpr (hy_x x)⟩
        exact Nat.cast_ne_zero.mpr hpos.ne'
      push_cast
      field_simp [hstab_ne, hfib_ne]
    -- Reindex `γ ↦ γ⁻¹` and restrict from `γ ≠ 1` to `γ ≠ 1 ∧ γ ∈ G_1`!
    have hinv_and_filt :
        (∑ γ ∈ (Finset.univ : Finset (act.stabilizer (y_x x))).filter (fun γ => γ ≠ 1),
          (Swan.wildDepth (curveRamificationFiltration p g act (y_x x)) γ : K) *
            LinearMap.trace K V (ρ γ.1)) =
        ∑ γ ∈ Finset.univ.filter (fun γ : act.stabilizer (y_x x) =>
            γ ≠ 1 ∧ γ ∈ (curveRamificationFiltration p g act (y_x x)).G_sub 1),
          (Swan.wildDepth (curveRamificationFiltration p g act (y_x x)) γ : K) *
            LinearMap.trace K V (ρ (γ.1)⁻¹) := by
      have hinv_eq :
          (∑ γ ∈ (Finset.univ : Finset (act.stabilizer (y_x x))).filter (fun γ => γ ≠ 1),
            (Swan.wildDepth (curveRamificationFiltration p g act (y_x x)) γ : K) *
              LinearMap.trace K V (ρ γ.1)) =
          ∑ γ ∈ (Finset.univ : Finset (act.stabilizer (y_x x))).filter (fun γ => γ ≠ 1),
            (Swan.wildDepth (curveRamificationFiltration p g act (y_x x)) γ : K) *
              LinearMap.trace K V (ρ (γ.1)⁻¹) := by
        refine Finset.sum_bij (fun (γ : act.stabilizer (y_x x)) _ => γ⁻¹)
          (fun γ hγ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, inv_ne_one.mpr (Finset.mem_filter.mp hγ).2⟩)
          (fun _ _ _ _ heq => inv_injective heq)
          (fun γ hγ => ⟨γ⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            inv_ne_one.mpr (Finset.mem_filter.mp hγ).2⟩, inv_inv γ⟩)
          fun γ hγ => ?_
        have hγ1 : γ ≠ 1 := (Finset.mem_filter.mp hγ).2
        rw [wildDepth_curveRamificationFiltration_inv p g act (y_x x) γ hγ1]
        change _ = (Swan.wildDepth (curveRamificationFiltration p g act (y_x x)) γ : K) *
          LinearMap.trace K V (ρ (γ.1⁻¹)⁻¹)
        rw [inv_inv]
      rw [hinv_eq]
      refine (Finset.sum_subset (fun γ hγ => ?_) fun γ hγ hnot => ?_).symm
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ ⊢
        exact hγ.1
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ hnot
        push Not at hnot
        have hnot1 : γ ∉ (curveRamificationFiltration p g act (y_x x)).G_sub 1 := hnot hγ
        have hwd0 : Swan.wildDepth (curveRamificationFiltration p g act (y_x x)) γ = 0 := by
          by_contra hne0
          have h1le : 1 ≤ Swan.wildDepth (curveRamificationFiltration p g act (y_x x)) γ := by omega
          exact hnot1 ((Swan.mem_G_sub_iff_le_wildDepth _ hγ le_rfl).mpr h1le)
        rw [hwd0, Nat.cast_zero, zero_mul]
    change (Nat.card G : K)⁻¹ *
        (∑ y ∈ fib, ∑ γ ∈ (Finset.univ : Finset (act.stabilizer y)).filter (fun γ => γ ≠ 1),
          (Swan.wildDepth (curveRamificationFiltration p g act y) γ : K) *
            LinearMap.trace K V (ρ γ.1)) = _
    rw [Finset.sum_congr rfl hconst_y, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
      hcard_fib, hinv_and_filt]
  -- Step 5: Combine `γ = 1` and `γ ≠ 1` terms and recognize `Swan.swanConductor` via `swanConductor_eq_char_sum`!
  have hsub_add : ∀ a b c : K, a - b + c = a - (b - c) := fun a b c => by ring
  rw [hterm_one, hterm_ne, hsub_add, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_sub, Swan.swanConductor_eq_char_sum]
  congr 2
  refine Finset.sum_congr (by congr 1) fun _ _ => rfl

end GaloisEulerAndGOS

end ChowlaAndTwinPrimeOverFqT

