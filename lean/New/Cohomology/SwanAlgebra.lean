import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.Trace
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic Theory of the Swan Conductor, Break-Free Twist Bound, and Herbrand Compatibility

This file implements the pure-Mathlib algebraic core of 1-dimensional wild ramification theory
and the coinvariant–break-decomposition cancellation inequality used for Grothendieck–Ogg–Shafarevich
bounds in characteristic `p` (in particular `p = 2` with coefficient fields `k` of characteristic `≠ 2`,
such as `ZMod 3`, `ℚ_[3]`, or `ℂ`):

## Contents

1. **§1. Finite-group averaging & exactness of invariants**:
   * `invariantsSubmodule`: `V^H = {v ∈ V | ∀ h : H, ρ h v = v}`.
   * `avgProj`: Reynolds averaging projector `|H|⁻¹ ∑_{h ∈ H} ρ h` when `(|H| : k) ≠ 0`, with
     `avgProj_idempotent` and `range_avgProj_eq_invariants`.
   * `finrank_invariants_add_of_shortExact` and `finrank_codim_invariants_add_of_shortExact`:
     exactness of `H`-invariants on `G`-equivariant short exact sequences.

2. **§2. Abstract ramification filtration, Swan conductor, & break-free cancellation**:
   * `RamificationFiltration G p`: antitone subgroup filtration `G_0 ≥ G_1 ≥ ⋯`, vanishing above
     `bound`, with `G_1` a finite `p`-group.
   * `swanConductor`: `∑_{i=1}^{bound} (|G_i| / |G_0|) * (dim V - dim V^{G_i}) ∈ ℚ`, proved
     independent of `bound` (`swanConductor_indep_of_bound`), zero on tamely ramified representations
     (`swanConductor_trivial`), and additive on short exact sequences
     (`swanConductor_add_of_shortExact`).
   * `oneDimRep`, `twistRep`, `charBreak`, and the unconditional break-free Swan-drop inequality
     `swanConductor_twist_sub_le` (`swanConductor_tensor_oneDim_le`).
   * `coinvQuot` and the coinvariant–break-decomposition cancellation lemma
     `two_mul_coinv_add_swan_diff_le`: for `s = Sw_I(χ) ≥ 1`,
     `2 * dim((V ⊗ χ)_{G_tot}) + Sw_I(V ⊗ χ) - Sw_I(V) ≤ s * dim V`.

3. **§3. Characteristic-0 character-sum formula, mod-`ℓ` invariance, & Herbrand compatibility**:
   * `trace_idempotent` and `swanConductor_eq_char_sum`: Lefschetz character-sum formula in
     characteristic `0`.
   * `baseChangeRep`, `swanConductor_baseChange_eq`, `swanConductor_padicInt_mod_eq_charZero`,
     and `swanConductor_mod_eq_charZero`: invariance of the Swan conductor under reduction modulo
     `ℓ` (`ℓ ∤ p`) for representations stabilizing a finite free `ℤ_[ℓ]`-lattice.
   * `serreI`, `HerbrandCompatible`, `swanConductor_inflate_eq` (`herbrand_swanConductor_quotient`),
     `swanConductor_inflate_artinSchreier`, `artinSchreierFiltration`, and the direct discrete
     valuation ring Herbrand identity `dvr_herbrand_addVal_identity` /
     `dvr_herbrand_ramification_identity` (Serre, *Local Fields*, Ch. IV, Prop. 3).
-/

set_option autoImplicit false

namespace ChowlaAndTwinPrimeOverFqT.Swan

open scoped TensorProduct

/-! ## §1. Finite-Group Averaging & Exactness of Invariants -/

section Averaging

variable {G : Type*} [Group G]
variable {k : Type*} [Field k]
variable {V : Type*} [AddCommGroup V] [Module k V]

/-- The submodule of `H`-invariant vectors `V^H = {v ∈ V | ∀ h : H, ρ h v = v}`
for a representation `ρ : Representation k G V` and a subgroup `H : Subgroup G`. -/
def invariantsSubmodule (ρ : Representation k G V) (H : Subgroup G) : Submodule k V where
  carrier := {v | ∀ h : H, ρ h v = v}
  add_mem' {u v} hu hv h := by
    rw [map_add, hu h, hv h]
  zero_mem' h := by
    rw [map_zero]
  smul_mem' c {v} hv h := by
    rw [LinearMap.map_smul, hv h]

@[simp]
lemma mem_invariantsSubmodule {ρ : Representation k G V} {H : Subgroup G} {v : V} :
    v ∈ invariantsSubmodule ρ H ↔ ∀ h : H, ρ h v = v :=
  Iff.rfl

lemma invariantsSubmodule_bot (ρ : Representation k G V) :
    invariantsSubmodule ρ ⊥ = ⊤ := by
  ext v
  simp only [mem_invariantsSubmodule, Submodule.mem_top, iff_true]
  intro ⟨h, hh⟩
  change ρ h v = v
  rw [Subgroup.mem_bot.mp hh, map_one, Module.End.one_apply]

lemma invariantsSubmodule_eq_top_of_trivial {ρ : Representation k G V} {H : Subgroup G}
    (hH : ∀ g ∈ H, ρ g = 1) :
    invariantsSubmodule ρ H = ⊤ := by
  ext v
  simp only [mem_invariantsSubmodule, Submodule.mem_top, iff_true]
  intro ⟨h, hh⟩
  rw [hH h hh, Module.End.one_apply]

/-- For a finite `p`-group `H` and a commutative ring `R` in which `p` is a unit,
`|H|` is a unit in `R`. -/
lemma isUnit_card_of_isPGroup {H : Type*} [Group H] [Finite H] {p : ℕ}
    {R : Type*} [CommRing R] (hH : IsPGroup p H) (hp : IsUnit (p : R)) :
    IsUnit (Nat.card H : R) := by
  obtain ⟨n, hn⟩ := isPGroup_iff_card_dvd_pow.mp hH
  have hdvd : (Nat.card H : R) ∣ (p : R) ^ n := by
    rw [← Nat.cast_pow]
    exact Nat.cast_dvd_cast hn
  exact isUnit_of_dvd_unit hdvd (hp.pow n)

/-- For a finite `p`-group `H` and a field `k` with `(p : k) ≠ 0`, `(|H| : k) ≠ 0`. -/
lemma card_ne_zero_of_isPGroup {H : Type*} [Group H] [Finite H] {p : ℕ}
    (hH : IsPGroup p H) (hp : (p : k) ≠ 0) :
    (Nat.card H : k) ≠ 0 :=
  (isUnit_card_of_isPGroup hH (isUnit_iff_ne_zero.mpr hp)).ne_zero

/-- The Reynolds averaging operator `|H|⁻¹ • ∑ h : H, ρ h` on `V`, defined whenever `G` is finite
and `(|H| : k) ≠ 0`. -/
noncomputable def avgProj [Finite G] (ρ : Representation k G V) (H : Subgroup G)
    (_hH : (Nat.card H : k) ≠ 0) : V →ₗ[k] V :=
  letI : Fintype H := Fintype.ofFinite H
  (Nat.card H : k)⁻¹ • ∑ h : H, ρ h

lemma avgProj_apply [Finite G] (ρ : Representation k G V) (H : Subgroup G)
    (hH : (Nat.card H : k) ≠ 0) (v : V) :
    letI : Fintype H := Fintype.ofFinite H
    avgProj ρ H hH v = (Nat.card H : k)⁻¹ • ∑ h : H, ρ h v := by
  let : Fintype H := Fintype.ofFinite H
  simp [avgProj, LinearMap.smul_apply, LinearMap.sum_apply]

/-- For any `Fintype H` instance, `avgProj` agrees with the sum over `Finset.univ : Finset H`. -/
lemma avgProj_eq_sum [Finite G] (ρ : Representation k G V) (H : Subgroup G)
    (hH : (Nat.card H : k) ≠ 0) [Fintype H] :
    avgProj ρ H hH = (Nat.card H : k)⁻¹ • ∑ h : H, ρ h := by
  unfold avgProj
  congr 1
  exact Finset.sum_congr (by congr 1; exact Subsingleton.elim _ _) (fun _ _ => rfl)

/-- Every `H`-invariant vector is fixed by `avgProj`. -/
lemma avgProj_apply_of_mem_invariants [Finite G] (ρ : Representation k G V) (H : Subgroup G)
    (hH : (Nat.card H : k) ≠ 0) {v : V} (hv : v ∈ invariantsSubmodule ρ H) :
    avgProj ρ H hH v = v := by
  let : Fintype H := Fintype.ofFinite H
  rw [avgProj_apply]
  have hsum : (∑ h : H, ρ h v) = (Fintype.card H : k) • v := by
    calc
      (∑ h : H, ρ h v) = ∑ _h : H, v := Finset.sum_congr rfl fun h _ => hv h
      _ = Fintype.card H • v := by simp
      _ = (Fintype.card H : k) • v := (Nat.cast_smul_eq_nsmul k _ v).symm
  rw [hsum, ← Nat.card_eq_fintype_card, smul_smul, inv_mul_cancel₀ hH, one_smul]

/-- The image of any vector under `avgProj` is `H`-invariant. -/
lemma avgProj_mem_invariants [Finite G] (ρ : Representation k G V) (H : Subgroup G)
    (hH : (Nat.card H : k) ≠ 0) (v : V) :
    avgProj ρ H hH v ∈ invariantsSubmodule ρ H := by
  let : Fintype H := Fintype.ofFinite H
  intro g
  rw [avgProj_apply, LinearMap.map_smul, map_sum]
  congr 1
  have hmul : ∀ h : H, ρ g (ρ h v) = ρ (g * h : H) v := fun h => by
    change ρ (g : G) (ρ (h : G) v) = ρ ((g : G) * (h : G)) v
    rw [map_mul, Module.End.mul_apply]
  simp_rw [hmul]
  exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)

/-- `avgProj` is idempotent: `avgProj ∘ₗ avgProj = avgProj`. -/
theorem avgProj_idempotent [Finite G] (ρ : Representation k G V) (H : Subgroup G)
    (hH : (Nat.card H : k) ≠ 0) :
    avgProj ρ H hH ∘ₗ avgProj ρ H hH = avgProj ρ H hH := by
  ext v
  simp only [LinearMap.comp_apply]
  exact avgProj_apply_of_mem_invariants ρ H hH (avgProj_mem_invariants ρ H hH v)

/-- The range of `avgProj` is precisely `invariantsSubmodule ρ H`. -/
theorem range_avgProj_eq_invariants [Finite G] (ρ : Representation k G V) (H : Subgroup G)
    (hH : (Nat.card H : k) ≠ 0) :
    LinearMap.range (avgProj ρ H hH) = invariantsSubmodule ρ H := by
  ext v
  constructor
  · rintro ⟨w, rfl⟩
    exact avgProj_mem_invariants ρ H hH w
  · intro hv
    exact ⟨v, avgProj_apply_of_mem_invariants ρ H hH hv⟩

/-- Any `G`-equivariant linear map intertwines the averaging projectors. -/
lemma avgProj_comp_equivariant [Finite G]
    {A B : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    {ρA : Representation k G A} {ρB : Representation k G B}
    (H : Subgroup G) (hH : (Nat.card H : k) ≠ 0)
    (f : A →ₗ[k] B) (hf : ∀ g : G, ∀ v : A, f (ρA g v) = ρB g (f v)) :
    f ∘ₗ avgProj ρA H hH = avgProj ρB H hH ∘ₗ f := by
  let : Fintype H := Fintype.ofFinite H
  ext v
  simp only [LinearMap.comp_apply, avgProj_apply, LinearMap.map_smul, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun h _ => hf h v

/-- Exactness of `H`-invariants on a `G`-equivariant short exact sequence
`0 → A →f B →g C → 0` when `(|H| : k) ≠ 0`. -/
theorem finrank_invariants_add_of_shortExact [Finite G]
    {A B C : Type*}
    [AddCommGroup A] [Module k A] [FiniteDimensional k A]
    [AddCommGroup B] [Module k B] [FiniteDimensional k B]
    [AddCommGroup C] [Module k C] [FiniteDimensional k C]
    {ρA : Representation k G A} {ρB : Representation k G B} {ρC : Representation k G C}
    (H : Subgroup G) (hH : (Nat.card H : k) ≠ 0)
    (f : A →ₗ[k] B) (g : B →ₗ[k] C)
    (hf_inj : Function.Injective f)
    (hg_surj : Function.Surjective g)
    (hexact : LinearMap.range f = LinearMap.ker g)
    (hf_eq : ∀ x : G, ∀ a : A, f (ρA x a) = ρB x (f a))
    (hg_eq : ∀ x : G, ∀ b : B, g (ρB x b) = ρC x (g b)) :
    Module.finrank k (invariantsSubmodule ρB H) =
      Module.finrank k (invariantsSubmodule ρA H) +
        Module.finrank k (invariantsSubmodule ρC H) := by
  let fH : invariantsSubmodule ρA H →ₗ[k] invariantsSubmodule ρB H :=
    f.restrict fun a ha h => by
      rw [← hf_eq h a, ha h]
  let gH : invariantsSubmodule ρB H →ₗ[k] invariantsSubmodule ρC H :=
    g.restrict fun b hb h => by
      rw [← hg_eq h b, hb h]
  have hfH_inj : Function.Injective fH := by
    intro a₁ a₂ h
    ext
    exact hf_inj (congrArg Subtype.val h)
  have hgH_surj : Function.Surjective gH := by
    intro ⟨c, hc⟩
    obtain ⟨b, hb⟩ := hg_surj c
    refine ⟨⟨avgProj ρB H hH b, avgProj_mem_invariants ρB H hH b⟩, ?_⟩
    ext
    change g (avgProj ρB H hH b) = c
    have hcomm := LinearMap.congr_fun (avgProj_comp_equivariant H hH g hg_eq) b
    simp only [LinearMap.comp_apply] at hcomm
    rw [hcomm, hb, avgProj_apply_of_mem_invariants ρC H hH hc]
  have hker_eq : LinearMap.ker gH = LinearMap.range fH := by
    ext ⟨b, hb⟩
    constructor
    · intro hbg
      have hgb : g b = 0 := congrArg Subtype.val hbg
      have hb_range : b ∈ LinearMap.range f := by
        rw [hexact]
        exact hgb
      obtain ⟨a, ha⟩ := hb_range
      have ha_inv : a ∈ invariantsSubmodule ρA H := fun h => by
        apply hf_inj
        rw [hf_eq h a, ha, hb h]
      exact ⟨⟨a, ha_inv⟩, Subtype.ext ha⟩
    · rintro ⟨⟨a, _⟩, hab⟩
      have hfa : f a = b := congrArg Subtype.val hab
      change gH ⟨b, hb⟩ = 0
      apply Subtype.ext
      change g b = 0
      rw [← hfa]
      have hmem : f a ∈ LinearMap.ker g := by
        rw [← hexact]
        exact ⟨a, rfl⟩
      exact hmem
  have hrn := LinearMap.finrank_range_add_finrank_ker gH
  have hrange_gH : LinearMap.range gH = ⊤ := LinearMap.range_eq_top.mpr hgH_surj
  have hfin_range_gH :
      Module.finrank k (LinearMap.range gH) = Module.finrank k (invariantsSubmodule ρC H) := by
    rw [hrange_gH, finrank_top]
  have hfin_ker_gH :
      Module.finrank k (LinearMap.ker gH) = Module.finrank k (invariantsSubmodule ρA H) := by
    rw [hker_eq, LinearMap.finrank_range_of_inj hfH_inj]
  rw [hfin_range_gH, hfin_ker_gH] at hrn
  omega

/-- Additivity of the invariant codimension `finrank V - finrank (V^H)` on a `G`-equivariant
short exact sequence when `(|H| : k) ≠ 0`. -/
theorem finrank_codim_invariants_add_of_shortExact [Finite G]
    {A B C : Type*}
    [AddCommGroup A] [Module k A] [FiniteDimensional k A]
    [AddCommGroup B] [Module k B] [FiniteDimensional k B]
    [AddCommGroup C] [Module k C] [FiniteDimensional k C]
    {ρA : Representation k G A} {ρB : Representation k G B} {ρC : Representation k G C}
    (H : Subgroup G) (hH : (Nat.card H : k) ≠ 0)
    (f : A →ₗ[k] B) (g : B →ₗ[k] C)
    (hf_inj : Function.Injective f)
    (hg_surj : Function.Surjective g)
    (hexact : LinearMap.range f = LinearMap.ker g)
    (hf_eq : ∀ x : G, ∀ a : A, f (ρA x a) = ρB x (f a))
    (hg_eq : ∀ x : G, ∀ b : B, g (ρB x b) = ρC x (g b)) :
    (Module.finrank k B - Module.finrank k (invariantsSubmodule ρB H)) =
      (Module.finrank k A - Module.finrank k (invariantsSubmodule ρA H)) +
        (Module.finrank k C - Module.finrank k (invariantsSubmodule ρC H)) := by
  have hinv := finrank_invariants_add_of_shortExact H hH f g hf_inj hg_surj hexact hf_eq hg_eq
  have htot : Module.finrank k B = Module.finrank k A + Module.finrank k C := by
    have hrn := LinearMap.finrank_range_add_finrank_ker g
    rw [LinearMap.range_eq_top.mpr hg_surj, finrank_top, ← hexact,
      LinearMap.finrank_range_of_inj hf_inj] at hrn
    omega
  have hleA : Module.finrank k (invariantsSubmodule ρA H) ≤ Module.finrank k A :=
    Submodule.finrank_le _
  have hleB : Module.finrank k (invariantsSubmodule ρB H) ≤ Module.finrank k B :=
    Submodule.finrank_le _
  have hleC : Module.finrank k (invariantsSubmodule ρC H) ≤ Module.finrank k C :=
    Submodule.finrank_le _
  omega

end Averaging

/-! ## §2. Abstract Ramification Filtration, Swan Conductor, & Break-Free Cancellation -/

section RamificationAndSwan

/-- An abstract lower-numbering ramification filtration `G_0 ≥ G_1 ≥ G_2 ≥ ⋯` on a finite group `G`,
vanishing above `bound`, whose wild inertia subgroup `G_1` is a finite `p`-group. -/
structure RamificationFiltration (G : Type*) [Group G] [Finite G] (p : ℕ) where
  G_sub : ℕ → Subgroup G
  antitone : Antitone G_sub
  bound : ℕ
  vanish : ∀ i > bound, G_sub i = ⊥
  wild_pGroup : IsPGroup p (G_sub 1)

namespace RamificationFiltration

variable {G : Type*} [Group G] [Finite G] {p : ℕ}

/-- Every higher ramification subgroup `G_i` (`i ≥ 1`) is a `p`-group. -/
lemma isPGroup_of_pos (F : RamificationFiltration G p) {i : ℕ} (hi : 1 ≤ i) :
    IsPGroup p (F.G_sub i) := by
  have hle : F.G_sub i ≤ F.G_sub 1 := F.antitone hi
  have hinj : Function.Injective (Subgroup.inclusion hle) := Subgroup.inclusion_injective hle
  exact F.wild_pGroup.of_injective (Subgroup.inclusion hle) hinj

/-- If `p` is a unit in `R`, then `(|G_i| : R)` is a unit for every `i ≥ 1`. -/
lemma isUnit_card_of_pos (F : RamificationFiltration G p) {R : Type*} [CommRing R]
    (hp : IsUnit (p : R)) {i : ℕ} (hi : 1 ≤ i) :
    IsUnit (Nat.card (F.G_sub i) : R) :=
  isUnit_card_of_isPGroup (F.isPGroup_of_pos hi) hp

/-- If `(p : k) ≠ 0` in a field `k`, then `(|G_i| : k) ≠ 0` for every `i ≥ 1`. -/
lemma card_ne_zero_of_pos (F : RamificationFiltration G p) {k : Type*} [Field k]
    (hp : (p : k) ≠ 0) {i : ℕ} (hi : 1 ≤ i) :
    (Nat.card (F.G_sub i) : k) ≠ 0 :=
  card_ne_zero_of_isPGroup (F.isPGroup_of_pos hi) hp

end RamificationFiltration

variable {G : Type*} [Group G] [Finite G] {p : ℕ}
variable {k : Type*} [Field k]

/-- The Swan conductor of a representation `ρ : Representation k G V` with respect to a
ramification filtration `F`:
`Sw(F, ρ) = ∑_{i=1}^{F.bound} (|G_i| / |G_0|) * (finrank V - finrank V^{G_i})`. -/
noncomputable def swanConductor {V : Type*} [AddCommGroup V] [Module k V]
    (F : RamificationFiltration G p) (ρ : Representation k G V) : ℚ :=
  ∑ i ∈ Finset.Icc 1 F.bound,
    ((Nat.card (F.G_sub i) : ℚ) / (Nat.card (F.G_sub 0) : ℚ)) *
      ((Module.finrank k V - Module.finrank k (invariantsSubmodule ρ (F.G_sub i)) : ℕ) : ℚ)

/-- The Swan conductor is always nonnegative. -/
lemma swanConductor_nonneg {V : Type*} [AddCommGroup V] [Module k V]
    (F : RamificationFiltration G p) (ρ : Representation k G V) :
    0 ≤ swanConductor F ρ := by
  unfold swanConductor
  refine Finset.sum_nonneg fun i _ => ?_
  positivity

/-- Equivariantly isomorphic representations have equal Swan conductors. -/
theorem swanConductor_congr {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
    (F : RamificationFiltration G p)
    {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂}
    (e : V₁ ≃ₗ[k] V₂) (he : ∀ g : G, ∀ v : V₁, e (ρ₁ g v) = ρ₂ g (e v)) :
    swanConductor F ρ₁ = swanConductor F ρ₂ := by
  unfold swanConductor
  refine Finset.sum_congr rfl fun i _ => ?_
  have hfin : Module.finrank k V₁ = Module.finrank k V₂ := e.finrank_eq
  have hinv_eq :
      Module.finrank k (invariantsSubmodule ρ₁ (F.G_sub i)) =
        Module.finrank k (invariantsSubmodule ρ₂ (F.G_sub i)) := by
    let eH : invariantsSubmodule ρ₁ (F.G_sub i) ≃ₗ[k] invariantsSubmodule ρ₂ (F.G_sub i) :=
      { toFun := fun ⟨v, hv⟩ => ⟨e v, fun h => by rw [← he h v, hv h]⟩
        invFun := fun ⟨w, hw⟩ =>
          ⟨e.symm w, fun h => by
            apply e.injective
            rw [he h, e.apply_symm_apply, hw h]⟩
        left_inv := fun ⟨v, _⟩ => Subtype.ext (e.symm_apply_apply v)
        right_inv := fun ⟨w, _⟩ => Subtype.ext (e.apply_symm_apply w)
        map_add' := fun _ _ => Subtype.ext (map_add e _ _)
        map_smul' := fun _ _ => Subtype.ext (LinearEquiv.map_smul e _ _) }
    exact eH.finrank_eq
  rw [hfin, hinv_eq]

/-- The Swan conductor is independent of the choice of upper truncation bound `N` as long as
`F.G_sub i = ⊥` for all `i > N`. -/
theorem swanConductor_indep_of_bound {V : Type*} [AddCommGroup V] [Module k V]
    (F : RamificationFiltration G p) (ρ : Representation k G V)
    (N : ℕ) (hN : ∀ i > N, F.G_sub i = ⊥) :
    swanConductor F ρ =
      ∑ i ∈ Finset.Icc 1 N,
        ((Nat.card (F.G_sub i) : ℚ) / (Nat.card (F.G_sub 0) : ℚ)) *
          ((Module.finrank k V - Module.finrank k (invariantsSubmodule ρ (F.G_sub i)) : ℕ) : ℚ) := by
  unfold swanConductor
  have hterm_zero : ∀ i, F.G_sub i = ⊥ →
      ((Nat.card (F.G_sub i) : ℚ) / (Nat.card (F.G_sub 0) : ℚ)) *
        ((Module.finrank k V - Module.finrank k (invariantsSubmodule ρ (F.G_sub i)) : ℕ) : ℚ) = 0 := by
    intro i hi
    rw [hi, invariantsSubmodule_bot, finrank_top, Nat.sub_self, Nat.cast_zero, mul_zero]
  refine Finset.sum_subset_zero_on_sdiff (Finset.Icc_subset_Icc_right (le_max_left F.bound N))
    ?_ (fun _ _ => rfl) |>.trans ?_
  · intro i hi
    rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hi
    exact hterm_zero i (F.vanish i (by omega))
  · symm
    refine Finset.sum_subset_zero_on_sdiff (Finset.Icc_subset_Icc_right (le_max_right F.bound N))
      ?_ (fun _ _ => rfl)
    intro i hi
    rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hi
    exact hterm_zero i (hN i (by omega))

/-- A tamely ramified representation (trivial on `G_1`) has Swan conductor `0`. -/
theorem swanConductor_trivial {V : Type*} [AddCommGroup V] [Module k V]
    (F : RamificationFiltration G p) (ρ : Representation k G V)
    (hρ : ∀ g ∈ F.G_sub 1, ρ g = 1) :
    swanConductor F ρ = 0 := by
  unfold swanConductor
  refine Finset.sum_eq_zero fun i hi => ?_
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  have htriv : ∀ g ∈ F.G_sub i, ρ g = 1 := fun g hg => hρ g (F.antitone hi1 hg)
  rw [invariantsSubmodule_eq_top_of_trivial htriv, finrank_top, Nat.sub_self, Nat.cast_zero, mul_zero]

/-- Additivity of the Swan conductor on a `G`-equivariant short exact sequence
`0 → A →f B →g C → 0` when `(p : k) ≠ 0`. -/
theorem swanConductor_add_of_shortExact (hp : (p : k) ≠ 0)
    {A B C : Type*}
    [AddCommGroup A] [Module k A] [FiniteDimensional k A]
    [AddCommGroup B] [Module k B] [FiniteDimensional k B]
    [AddCommGroup C] [Module k C] [FiniteDimensional k C]
    (F : RamificationFiltration G p)
    {ρA : Representation k G A} {ρB : Representation k G B} {ρC : Representation k G C}
    (f : A →ₗ[k] B) (g : B →ₗ[k] C)
    (hf_inj : Function.Injective f)
    (hg_surj : Function.Surjective g)
    (hexact : LinearMap.range f = LinearMap.ker g)
    (hf_eq : ∀ x : G, ∀ a : A, f (ρA x a) = ρB x (f a))
    (hg_eq : ∀ x : G, ∀ b : B, g (ρB x b) = ρC x (g b)) :
    swanConductor F ρB = swanConductor F ρA + swanConductor F ρC := by
  unfold swanConductor
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  have hcard : (Nat.card (F.G_sub i) : k) ≠ 0 := F.card_ne_zero_of_pos hp hi1
  have hcodim :=
    finrank_codim_invariants_add_of_shortExact (F.G_sub i) hcard f g hf_inj hg_surj hexact
      hf_eq hg_eq
  rw [hcodim, Nat.cast_add, mul_add]

/-! ### 1-Dimensional Characters, Twisting, and the Break-Free Swan-Drop Lemma -/

/-- The 1-dimensional representation of `G` on `k` induced by a character `χ : G →* kˣ`. -/
def oneDimRep {G : Type*} [Group G] (χ : G →* kˣ) : Representation k G k where
  toFun g := LinearMap.mulLeft k (χ g : k)
  map_one' := by
    ext
    simp
  map_mul' g₁ g₂ := by
    ext
    simp

@[simp]
lemma oneDimRep_apply {G : Type*} [Group G] (χ : G →* kˣ) (g : G) (x : k) :
    oneDimRep χ g x = (χ g : k) * x :=
  rfl

/-- Twisting a representation `ρ : Representation k G V` by a 1-dimensional character
`χ : G →* kˣ`: `(twistRep ρ χ g) v = (χ g : k) • ρ g v`. -/
def twistRep {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (χ : G →* kˣ) : Representation k G V where
  toFun g := (χ g : k) • ρ g
  map_one' := by
    ext v
    simp
  map_mul' g₁ g₂ := by
    ext v
    simp [LinearMap.smul_apply, Module.End.mul_apply, map_mul, smul_smul, mul_comm]

@[simp]
lemma twistRep_apply {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (χ : G →* kˣ) (g : G) (v : V) :
    twistRep ρ χ g v = (χ g : k) • ρ g v :=
  rfl

lemma twistRep_twistRep {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (χ₁ χ₂ : G →* kˣ) :
    twistRep (twistRep ρ χ₁) χ₂ = twistRep ρ (χ₂ * χ₁) := by
  ext g v
  simp [smul_smul]

lemma twistRep_inv_cancel {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (χ : G →* kˣ) :
    twistRep (twistRep ρ χ) χ⁻¹ = ρ := by
  ext g v
  simp [smul_smul]

lemma twistRep_comp {G₁ G₂ : Type*} [Group G₁] [Group G₂] {V : Type*} [AddCommGroup V] [Module k V]
    (ρ : Representation k G₂ V) (χ : G₂ →* kˣ) (φ : G₁ →* G₂) :
    (twistRep ρ χ).comp φ = twistRep (ρ.comp φ) (χ.comp φ) := by
  ext g v
  rfl

open scoped Classical in
/-- The largest ramification index `k₀ ∈ [1, F.bound]` on which `χ` is nontrivial (or `0` if `χ`
is trivial on `G_1`). -/
noncomputable def charBreak (F : RamificationFiltration G p) (χ : G →* kˣ) : ℕ :=
  ((Finset.Icc 1 F.bound).filter (fun i => ∃ g ∈ F.G_sub i, χ g ≠ 1)).sup id

lemma charBreak_le_bound (F : RamificationFiltration G p) (χ : G →* kˣ) :
    charBreak F χ ≤ F.bound := by
  classical
  unfold charBreak
  refine Finset.sup_le fun i hi => ?_
  exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).2

/-- Automatic break characterization for EVERY 1-dimensional character `χ : G →* kˣ`:
`χ` is nontrivial on `G_i` for `1 ≤ i ≤ charBreak F χ` and trivial on `G_i` for `i > charBreak F χ`. -/
theorem charBreak_spec (F : RamificationFiltration G p) (χ : G →* kˣ) :
    (∀ i, 1 ≤ i → i ≤ charBreak F χ → ∃ g ∈ F.G_sub i, χ g ≠ 1) ∧
      (∀ i > charBreak F χ, ∀ g ∈ F.G_sub i, χ g = 1) := by
  classical
  set S := (Finset.Icc 1 F.bound).filter (fun i => ∃ g ∈ F.G_sub i, χ g ≠ 1)
  have hk0 : charBreak F χ = S.sup id := rfl
  constructor
  · intro i hi1 hik
    have hne : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hk0, hempty, Finset.sup_empty, bot_eq_zero] at hik
      omega
    obtain ⟨j, hjS, hjeq⟩ := Finset.exists_mem_eq_sup S hne id
    rw [← hk0] at hjeq
    obtain ⟨g, hgj, hgne⟩ := (Finset.mem_filter.mp hjS).2
    refine ⟨g, F.antitone ?_ hgj, hgne⟩
    simpa [id] using hik.trans hjeq.le
  · intro i hi g hgi
    by_contra hne
    have hile : i ≤ F.bound := by
      by_contra hgt
      have hbot := F.vanish i (by omega)
      rw [hbot, Subgroup.mem_bot] at hgi
      exact hne (by rw [hgi, map_one])
    have hiS : i ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hile⟩, ⟨g, hgi, hne⟩⟩
    have hle : i ≤ charBreak F χ := Finset.le_sup (f := id) hiS
    omega

omit [Finite G] in
lemma invariantsSubmodule_oneDimRep_eq_bot_of_nontrivial {H : Subgroup G} {χ : G →* kˣ}
    (hχ : ∃ g ∈ H, χ g ≠ 1) :
    invariantsSubmodule (oneDimRep χ) H = ⊥ := by
  obtain ⟨g, hgH, hgne⟩ := hχ
  ext x
  simp only [mem_invariantsSubmodule, Submodule.mem_bot]
  constructor
  · intro hx
    have hgx : (χ g : k) * x = x := hx ⟨g, hgH⟩
    have hsub : ((χ g : k) - 1) * x = 0 := by
      rw [sub_mul, one_mul, hgx, sub_self]
    have hne : (χ g : k) - 1 ≠ 0 := by
      intro h0
      apply hgne
      apply Units.ext
      exact sub_eq_zero.mp h0
    exact (mul_eq_zero.mp hsub).resolve_left hne
  · rintro rfl h
    simp

omit [Finite G] in
lemma invariantsSubmodule_oneDimRep_eq_top_of_trivial {H : Subgroup G} {χ : G →* kˣ}
    (hχ : ∀ g ∈ H, χ g = 1) :
    invariantsSubmodule (oneDimRep χ) H = ⊤ := by
  ext x
  simp only [mem_invariantsSubmodule, Submodule.mem_top, iff_true]
  intro ⟨g, hgH⟩
  simp [hχ g hgH]

/-- Explicit formula for the Swan conductor of a 1-dimensional character `χ`:
`Sw(F, χ) = ∑_{i=1}^{charBreak F χ} |G_i| / |G_0|`. -/
theorem swanConductor_oneDimRep_eq_sum (F : RamificationFiltration G p) (χ : G →* kˣ) :
    swanConductor F (oneDimRep χ) =
      ∑ i ∈ Finset.Icc 1 (charBreak F χ),
        (Nat.card (F.G_sub i) : ℚ) / (Nat.card (F.G_sub 0) : ℚ) := by
  have ⟨hnt, htr⟩ := charBreak_spec F χ
  unfold swanConductor
  have hsub : Finset.Icc 1 (charBreak F χ) ⊆ Finset.Icc 1 F.bound :=
    Finset.Icc_subset_Icc_right (charBreak_le_bound F χ)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hi1, hik⟩ := Finset.mem_Icc.mp hi
    rw [invariantsSubmodule_oneDimRep_eq_bot_of_nontrivial (hnt i hi1 hik),
      finrank_bot, Module.finrank_self, Nat.sub_zero, Nat.cast_one, mul_one]
  · intro i hi hni
    obtain ⟨hi1, _⟩ := Finset.mem_Icc.mp hi
    have hgt : i > charBreak F χ := by
      rw [Finset.mem_Icc] at hni
      omega
    rw [invariantsSubmodule_oneDimRep_eq_top_of_trivial (htr i hgt),
      finrank_top, Nat.sub_self, Nat.cast_zero, mul_zero]

/-- A 1-dimensional character and its inverse have the same Swan conductor. -/
theorem swanConductor_oneDimRep_inv (F : RamificationFiltration G p) (χ : G →* kˣ) :
    swanConductor F (oneDimRep χ⁻¹) = swanConductor F (oneDimRep χ) := by
  have hcb : charBreak F χ⁻¹ = charBreak F χ := by
    classical
    unfold charBreak
    congr 1
    ext i
    simp only [Finset.mem_filter, MonoidHom.inv_apply, inv_ne_one]
  rw [swanConductor_oneDimRep_eq_sum, swanConductor_oneDimRep_eq_sum, hcb]

/-- If `ρ` is trivial on `G_1`, then twisting `ρ` by `χ` scales the Swan conductor of `χ` by
`finrank k V`. -/
theorem swanConductor_twist_of_trivial {V : Type*} [AddCommGroup V] [Module k V]
    (F : RamificationFiltration G p) (ρ : Representation k G V) (χ : G →* kˣ)
    (hρ : ∀ g ∈ F.G_sub 1, ρ g = 1) :
    swanConductor F (twistRep ρ χ) =
      swanConductor F (oneDimRep χ) * (Module.finrank k V : ℚ) := by
  have ⟨hnt, htr⟩ := charBreak_spec F χ
  rw [swanConductor_oneDimRep_eq_sum, Finset.sum_mul]
  unfold swanConductor
  have hsub : Finset.Icc 1 (charBreak F χ) ⊆ Finset.Icc 1 F.bound :=
    Finset.Icc_subset_Icc_right (charBreak_le_bound F χ)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hi1, hik⟩ := Finset.mem_Icc.mp hi
    obtain ⟨g, hgi, hgne⟩ := hnt i hi1 hik
    have hinv_bot : invariantsSubmodule (twistRep ρ χ) (F.G_sub i) = ⊥ := by
      ext v
      simp only [mem_invariantsSubmodule, Submodule.mem_bot]
      constructor
      · intro hv
        have hgv : (χ g : k) • ρ g v = v := hv ⟨g, hgi⟩
        rw [hρ g (F.antitone hi1 hgi), Module.End.one_apply] at hgv
        have hsubv : ((χ g : k) - 1) • v = 0 := by
          rw [sub_smul, one_smul, hgv, sub_self]
        have hne : (χ g : k) - 1 ≠ 0 := by
          intro h0
          apply hgne
          apply Units.ext
          exact sub_eq_zero.mp h0
        exact (smul_eq_zero.mp hsubv).resolve_left hne
      · rintro rfl h
        simp
    rw [hinv_bot, finrank_bot, Nat.sub_zero]
  · intro i hi hni
    obtain ⟨hi1, _⟩ := Finset.mem_Icc.mp hi
    have hgt : i > charBreak F χ := by
      rw [Finset.mem_Icc] at hni
      omega
    have hinv_top : invariantsSubmodule (twistRep ρ χ) (F.G_sub i) = ⊤ := by
      ext v
      simp only [mem_invariantsSubmodule, Submodule.mem_top, iff_true]
      intro ⟨g, hgi⟩
      simp [htr i hgt g hgi, hρ g (F.antitone hi1 hgi)]
    rw [hinv_top, finrank_top, Nat.sub_self, Nat.cast_zero, mul_zero]

/-- **Unconditional 3-Line Break-Free Swan-Drop Lemma**:
For EVERY finite-dimensional representation `ρ` and EVERY 1-dimensional character `χ`,
`Sw(F, ρ ⊗ χ) - Sw(F, ρ) ≤ Sw(F, χ) * dim V`. -/
theorem swanConductor_twist_sub_le {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V]
    (F : RamificationFiltration G p) (ρ : Representation k G V) (χ : G →* kˣ) :
    swanConductor F (twistRep ρ χ) - swanConductor F ρ ≤
      swanConductor F (oneDimRep χ) * (Module.finrank k V : ℚ) := by
  have ⟨hnt, htr⟩ := charBreak_spec F χ
  unfold swanConductor
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  obtain ⟨hi1, _⟩ := Finset.mem_Icc.mp hi
  have hwt : 0 ≤ (Nat.card (F.G_sub i) : ℚ) / (Nat.card (F.G_sub 0) : ℚ) := by positivity
  by_cases hik : i ≤ charBreak F χ
  · rw [invariantsSubmodule_oneDimRep_eq_bot_of_nontrivial (hnt i hi1 hik),
      finrank_bot, Module.finrank_self, Nat.sub_zero, Nat.cast_one, mul_one]
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ hwt
    have hle1 : Module.finrank k (invariantsSubmodule (twistRep ρ χ) (F.G_sub i)) ≤
        Module.finrank k V := Submodule.finrank_le _
    have hle2 : Module.finrank k (invariantsSubmodule ρ (F.G_sub i)) ≤
        Module.finrank k V := Submodule.finrank_le _
    have hsub1 :
        ((Module.finrank k V -
            Module.finrank k (invariantsSubmodule (twistRep ρ χ) (F.G_sub i)) : ℕ) : ℚ) =
          (Module.finrank k V : ℚ) -
            (Module.finrank k (invariantsSubmodule (twistRep ρ χ) (F.G_sub i)) : ℚ) :=
      Nat.cast_sub hle1
    have hsub2 :
        ((Module.finrank k V -
            Module.finrank k (invariantsSubmodule ρ (F.G_sub i)) : ℕ) : ℚ) =
          (Module.finrank k V : ℚ) -
            (Module.finrank k (invariantsSubmodule ρ (F.G_sub i)) : ℚ) :=
      Nat.cast_sub hle2
    rw [hsub1, hsub2]
    have hle2q : (Module.finrank k (invariantsSubmodule ρ (F.G_sub i)) : ℚ) ≤
        (Module.finrank k V : ℚ) := by exact_mod_cast hle2
    have hnonneg : (0 : ℚ) ≤
        (Module.finrank k (invariantsSubmodule (twistRep ρ χ) (F.G_sub i)) : ℚ) := by
      exact_mod_cast Nat.zero_le _
    linarith
  · have hgt : i > charBreak F χ := by omega
    have htriv : ∀ g ∈ F.G_sub i, χ g = 1 := htr i hgt
    have heq_inv :
        invariantsSubmodule (twistRep ρ χ) (F.G_sub i) = invariantsSubmodule ρ (F.G_sub i) := by
      ext v
      simp only [mem_invariantsSubmodule, twistRep_apply]
      refine forall_congr' fun ⟨g, hgi⟩ => ?_
      simp [htriv g hgi]
    rw [heq_inv, sub_self, invariantsSubmodule_oneDimRep_eq_top_of_trivial htriv,
      finrank_top, Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul]

/-- Alias for `swanConductor_twist_sub_le`. -/
alias swanConductor_tensor_oneDim_le := swanConductor_twist_sub_le

/-! ### Coinvariants and the Coinvariant–Break-Decomposition Cancellation Lemma -/

/-- The augmentation submodule `span_k {ρ g v - v | g : G, v : V}` of a representation `ρ`. -/
def coinvSubmodule {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) : Submodule k V :=
  Submodule.span k {w | ∃ g : G, ∃ v : V, w = ρ g v - v}

/-- The coinvariants quotient `V_G = V ⧸ span_k {ρ g v - v}` of a representation `ρ`. -/
abbrev coinvQuot {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) : Type _ :=
  V ⧸ coinvSubmodule ρ

lemma coinvSubmodule_invariant {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (h : G) {w : V} (hw : w ∈ coinvSubmodule ρ) :
    ρ h w ∈ coinvSubmodule ρ := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨g, v, rfl⟩
    have h1 : ρ (h * g) v - v ∈ coinvSubmodule ρ :=
      Submodule.subset_span ⟨h * g, v, rfl⟩
    have h2 : ρ h v - v ∈ coinvSubmodule ρ :=
      Submodule.subset_span ⟨h, v, rfl⟩
    have heq : ρ h (ρ g v - v) = (ρ (h * g) v - v) - (ρ h v - v) := by
      rw [map_sub, map_mul, Module.End.mul_apply]
      abel
    rw [heq]
    exact Submodule.sub_mem _ h1 h2
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [LinearMap.map_smul]
    exact Submodule.smul_mem _ c hx

/-- The restricted subrepresentation on `coinvSubmodule ρ`. -/
def coinvSubRep {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) : Representation k G (coinvSubmodule ρ) where
  toFun g := (ρ g).restrict fun _ hv => coinvSubmodule_invariant ρ g hv
  map_one' := by
    ext ⟨v, _⟩
    simp
  map_mul' g₁ g₂ := by
    ext ⟨v, _⟩
    simp [Module.End.mul_apply]

/-- **Coinvariant–Break-Decomposition Cancellation Lemma**:
Let `I ≤ G_tot` carry a ramification filtration `F`, let `ρ` be a finite-dimensional `G_tot`-rep,
and let `χ : G_tot →* kˣ` be a character with `s := Sw_I(χ) ≥ 1`.
Then
`2 * finrank((V ⊗ χ)_{G_tot}) + Sw_I(V ⊗ χ) - Sw_I(V) ≤ Sw_I(χ) * finrank V`. -/
theorem two_mul_coinv_add_swan_diff_le (hp : (p : k) ≠ 0)
    {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {G_tot : Type*} [Group G_tot] [Finite G_tot]
    {I : Subgroup G_tot} (F : RamificationFiltration I p)
    (ρ : Representation k G_tot V) (χ : G_tot →* kˣ)
    (hs : 1 ≤ swanConductor F (oneDimRep (χ.comp I.subtype))) :
    2 * (Module.finrank k (coinvQuot (twistRep ρ χ)) : ℚ) +
      swanConductor F (twistRep (ρ.comp I.subtype) (χ.comp I.subtype)) -
      swanConductor F (ρ.comp I.subtype) ≤
      swanConductor F (oneDimRep (χ.comp I.subtype)) * (Module.finrank k V : ℚ) := by
  let τ : Representation k G_tot V := twistRep ρ χ
  let K : Submodule k V := coinvSubmodule τ
  let W := coinvQuot τ
  let ρK : Representation k G_tot K := coinvSubRep τ
  let ρW : Representation k G_tot W := Representation.trivial k G_tot W
  have hf_inj : Function.Injective K.subtype := Subtype.val_injective
  have hg_surj : Function.Surjective K.mkQ := Submodule.mkQ_surjective K
  have hexact : LinearMap.range K.subtype = LinearMap.ker K.mkQ := by
    rw [Submodule.range_subtype, Submodule.ker_mkQ]
  have hf_eq : ∀ x : G_tot, ∀ a : K, K.subtype (ρK x a) = τ x (K.subtype a) := fun _ _ => rfl
  have hg_eq : ∀ x : G_tot, ∀ b : V, K.mkQ (τ x b) = ρW x (K.mkQ b) := fun x b => by
    change K.mkQ (τ x b) = K.mkQ b
    rw [← sub_eq_zero, ← map_sub]
    exact (Submodule.Quotient.mk_eq_zero K).mpr (Submodule.subset_span ⟨x, b, rfl⟩)
  -- Sequence 1 restricted to `I`: `0 → K → V ⊗ χ → W → 0`
  have hsw1 :
      swanConductor F (τ.comp I.subtype) =
        swanConductor F (ρK.comp I.subtype) + swanConductor F (ρW.comp I.subtype) :=
    swanConductor_add_of_shortExact hp F K.subtype K.mkQ hf_inj hg_surj hexact
      (fun x a => hf_eq x a) (fun x b => hg_eq x b)
  have hswW : swanConductor F (ρW.comp I.subtype) = 0 :=
    swanConductor_trivial F (ρW.comp I.subtype) (fun _ _ => rfl)
  rw [hswW, add_zero] at hsw1
  -- Sequence 2: twist by `χ⁻¹` and restrict to `I`: `0 → K ⊗ χ⁻¹ → V → W ⊗ χ⁻¹ → 0`
  have hf_eq' : ∀ x : I, ∀ a : K,
      K.subtype ((twistRep ρK χ⁻¹).comp I.subtype x a) = (ρ.comp I.subtype) x (K.subtype a) := by
    intro x a
    change K.subtype ((χ⁻¹ (x : G_tot) : k) • ρK (x : G_tot) a) = ρ (x : G_tot) (K.subtype a)
    rw [LinearMap.map_smul, hf_eq]
    change (χ⁻¹ (x : G_tot) : k) • ((χ (x : G_tot) : k) • ρ (x : G_tot) (K.subtype a)) = _
    rw [smul_smul]
    simp
  have hg_eq' : ∀ x : I, ∀ b : V,
      K.mkQ ((ρ.comp I.subtype) x b) = ((twistRep ρW χ⁻¹).comp I.subtype) x (K.mkQ b) := by
    intro x b
    have h1 : (χ⁻¹ (x : G_tot) : k) • τ (x : G_tot) b = ρ (x : G_tot) b := by
      change (χ⁻¹ (x : G_tot) : k) • ((χ (x : G_tot) : k) • ρ (x : G_tot) b) = _
      rw [smul_smul]
      simp
    change K.mkQ (ρ (x : G_tot) b) = _
    rw [← h1, LinearMap.map_smul, hg_eq]
    rfl
  have hsw2 :
      swanConductor F (ρ.comp I.subtype) =
        swanConductor F ((twistRep ρK χ⁻¹).comp I.subtype) +
          swanConductor F ((twistRep ρW χ⁻¹).comp I.subtype) :=
    swanConductor_add_of_shortExact hp F K.subtype K.mkQ hf_inj hg_surj hexact hf_eq' hg_eq'
  have hswW_inv :
      swanConductor F ((twistRep ρW χ⁻¹).comp I.subtype) =
        swanConductor F (oneDimRep (χ.comp I.subtype)) * (Module.finrank k W : ℚ) := by
    rw [twistRep_comp, swanConductor_twist_of_trivial F (ρW.comp I.subtype) (χ⁻¹.comp I.subtype)
      (fun _ _ => rfl)]
    have hcomp_inv : χ⁻¹.comp I.subtype = (χ.comp I.subtype)⁻¹ := by
      ext g
      rfl
    rw [hcomp_inv, swanConductor_oneDimRep_inv]
  -- Apply the break-free Swan-drop lemma to `M = (K ⊗ χ⁻¹)|_I` twisted by `χ|_I`
  have hdrop :=
    swanConductor_twist_sub_le F ((twistRep ρK χ⁻¹).comp I.subtype) (χ.comp I.subtype)
  have htwist_back :
      twistRep ((twistRep ρK χ⁻¹).comp I.subtype) (χ.comp I.subtype) = ρK.comp I.subtype := by
    ext x a
    simp [twistRep, smul_smul]
  rw [htwist_back] at hdrop
  -- Dimension identity `finrank K + finrank W = finrank V`
  have hdim : Module.finrank k W + Module.finrank k K = Module.finrank k V :=
    Submodule.finrank_quotient_add_finrank K
  have hdim_q : (Module.finrank k K : ℚ) = (Module.finrank k V : ℚ) - (Module.finrank k W : ℚ) := by
    have : (Module.finrank k W : ℚ) + (Module.finrank k K : ℚ) = (Module.finrank k V : ℚ) := by
      exact_mod_cast hdim
    linarith
  have hc'_nonneg : (0 : ℚ) ≤ (Module.finrank k W : ℚ) := by exact_mod_cast Nat.zero_le _
  have htau_comp : τ.comp I.subtype = twistRep (ρ.comp I.subtype) (χ.comp I.subtype) :=
    twistRep_comp ρ χ I.subtype
  rw [htau_comp] at hsw1
  rw [hswW_inv] at hsw2
  nlinarith

end RamificationAndSwan

/-! ## §3. Characteristic-0 Character-Sum Formula, Mod-`ℓ` Invariance, & Herbrand Compatibility -/

section CharZeroFormula

/-- An idempotent endomorphism `e : V →ₗ[R] V` splits `V ≃ₗ[R] range e × ker e`. -/
def idempotentEquiv {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]
    (e : V →ₗ[R] V) (he : e ∘ₗ e = e) :
    V ≃ₗ[R] LinearMap.range e × LinearMap.ker e where
  toFun v :=
    (⟨e v, ⟨v, rfl⟩⟩, ⟨v - e v, by
      change e (v - e v) = 0
      have h : e (e v) = e v := LinearMap.congr_fun he v
      rw [map_sub, h, sub_self]⟩)
  invFun p := p.1.1 + p.2.1
  left_inv v := by
    dsimp
    abel
  right_inv p := by
    rcases p with ⟨⟨x, ⟨v, rfl⟩⟩, ⟨y, hy⟩⟩
    have hy0 : e y = 0 := hy
    have hev : e (e v) = e v := LinearMap.congr_fun he v
    apply Prod.ext
    · apply Subtype.ext
      change e (e v + y) = e v
      rw [map_add, hev, hy0, add_zero]
    · apply Subtype.ext
      change (e v + y) - e (e v + y) = y
      rw [map_add, hev, hy0, add_zero]
      abel
  map_add' u v := by
    apply Prod.ext
    · apply Subtype.ext
      change e (u + v) = e u + e v
      exact map_add e u v
    · apply Subtype.ext
      change (u + v) - e (u + v) = (u - e u) + (v - e v)
      rw [map_add]
      abel
  map_smul' c v := by
    apply Prod.ext
    · apply Subtype.ext
      simp
    · apply Subtype.ext
      simp [smul_sub]

/-- The trace of an idempotent linear operator on a finite-dimensional vector space equals the
dimension of its range. -/
theorem trace_idempotent {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (e : V →ₗ[k] V) (he : e ∘ₗ e = e) :
    LinearMap.trace k V e = (Module.finrank k (LinearMap.range e) : k) := by
  let b₁ := Module.finBasis k (LinearMap.range e)
  let b₂ := Module.finBasis k (LinearMap.ker e)
  let eqv := idempotentEquiv e he
  let b := (b₁.prod b₂).map eqv.symm
  rw [LinearMap.trace_eq_matrix_trace k b e, Matrix.trace]
  simp only [Matrix.diag_apply, Fintype.sum_sum_type]
  have h1 : ∀ i, LinearMap.toMatrix b b e (Sum.inl i) (Sum.inl i) = 1 := fun i => by
    rw [LinearMap.toMatrix_apply]
    have hbi : e (b (Sum.inl i)) = b (Sum.inl i) := by
      simp only [b, Module.Basis.map_apply, Module.Basis.prod_apply,
        eqv, idempotentEquiv, LinearEquiv.coe_symm_mk]
      change e ((b₁ i).1 + 0) = (b₁ i).1 + 0
      rw [add_zero]
      rcases (b₁ i).2 with ⟨v, hv⟩
      rw [← hv]
      exact LinearMap.congr_fun he v
    rw [hbi, b.repr_self, Finsupp.single_eq_same]
  have h2 : ∀ j, LinearMap.toMatrix b b e (Sum.inr j) (Sum.inr j) = 0 := fun j => by
    rw [LinearMap.toMatrix_apply]
    have hbj : e (b (Sum.inr j)) = 0 := by
      simp only [b, Module.Basis.map_apply, Module.Basis.prod_apply,
        eqv, idempotentEquiv, LinearEquiv.coe_symm_mk]
      change e (0 + (b₂ j).1) = 0
      rw [zero_add]
      exact (b₂ j).2
    rw [hbj, map_zero, Finsupp.zero_apply]
  simp_rw [h1, h2]
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]

open scoped Classical in
/-- The wild depth of `g : G`: the number of positive indices `i ∈ [1, F.bound]` with `g ∈ G_i`. -/
noncomputable def wildDepth {G : Type*} [Group G] [Finite G] {p : ℕ}
    (F : RamificationFiltration G p) (g : G) : ℕ :=
  ((Finset.Icc 1 F.bound).filter (fun i => g ∈ F.G_sub i)).card

lemma mem_G_sub_iff_le_wildDepth {G : Type*} [Group G] [Finite G] {p : ℕ}
    (F : RamificationFiltration G p) {g : G} (hg : g ≠ 1) {m : ℕ} (hm : 1 ≤ m) :
    g ∈ F.G_sub m ↔ m ≤ wildDepth F g := by
  classical
  set S := (Finset.Icc 1 F.bound).filter (fun i => g ∈ F.G_sub i)
  have hdown : ∀ a b, 1 ≤ a → a ≤ b → b ∈ S → a ∈ S := by
    intro a b ha hab hbS
    obtain ⟨hbI, hbg⟩ := Finset.mem_filter.mp hbS
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha, hab.trans (Finset.mem_Icc.mp hbI).2⟩,
      F.antitone hab hbg⟩
  have hS_eq : S = Finset.Icc 1 S.card := by
    by_cases hne : S.Nonempty
    · let M := S.max' hne
      have hMS : M ∈ S := Finset.max'_mem S hne
      have hS_Icc : S = Finset.Icc 1 M := by
        ext x
        constructor
        · intro hx
          exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).1,
            Finset.le_max' S x hx⟩
        · intro hx
          obtain ⟨hx1, hxM⟩ := Finset.mem_Icc.mp hx
          exact hdown x M hx1 hxM hMS
      have hcard : S.card = M := by
        rw [hS_Icc, Nat.card_Icc]
        omega
      rw [hcard]
      exact hS_Icc
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp [hne]
  change g ∈ F.G_sub m ↔ m ≤ S.card
  constructor
  · intro hgm
    have hm_le : m ≤ F.bound := by
      by_contra hgt
      have hbot := F.vanish m (by omega)
      rw [hbot, Subgroup.mem_bot] at hgm
      exact hg hgm
    have hmS : m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm, hm_le⟩, hgm⟩
    rw [hS_eq, Finset.mem_Icc] at hmS
    exact hmS.2
  · intro hmle
    have hmS : m ∈ S := by
      rw [hS_eq, Finset.mem_Icc]
      exact ⟨hm, hmle⟩
    exact (Finset.mem_filter.mp hmS).2

/-- Sum of `|G_i| - 1` over `i ∈ [1, F.bound]` equals the sum of `wildDepth F g` over
non-identity wild elements `g ∈ G_1 \ {1}`. -/
lemma sum_card_sub_one_eq_sum_wildDepth {G : Type*} [Group G] [Fintype G] {p : ℕ}
    (F : RamificationFiltration G p) :
    letI := Classical.decEq G
    letI := Classical.decPred (· ∈ F.G_sub 1)
    ∑ i ∈ Finset.Icc 1 F.bound, (Nat.card (F.G_sub i) - 1) =
      ∑ g ∈ (Finset.univ.filter fun g : G => g ≠ 1 ∧ g ∈ F.G_sub 1), wildDepth F g := by
  classical
  have hcard_i : ∀ i ∈ Finset.Icc 1 F.bound,
      Nat.card (F.G_sub i) - 1 =
        (Finset.univ.filter (fun g : G => g ≠ 1 ∧ g ∈ F.G_sub i)).card := by
    intro i _
    have h1 : Nat.card (F.G_sub i) = (Finset.univ.filter (fun g : G => g ∈ F.G_sub i)).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hsplit : (Finset.univ.filter (fun g : G => g ∈ F.G_sub i)) =
        insert 1 (Finset.univ.filter (fun g : G => g ≠ 1 ∧ g ∈ F.G_sub i)) := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hg : g = 1
      · subst hg
        simp [(F.G_sub i).one_mem]
      · simp [hg]
    have hnot : (1 : G) ∉ Finset.univ.filter (fun g : G => g ≠ 1 ∧ g ∈ F.G_sub i) := by
      simp
    rw [h1, hsplit, Finset.card_insert_of_notMem hnot, Nat.add_sub_cancel]
  rw [Finset.sum_congr rfl hcard_i]
  simp_rw [Finset.card_eq_sum_ones]
  have hrewrite :
      ∑ i ∈ Finset.Icc 1 F.bound,
        ∑ _g ∈ Finset.univ.filter (fun g : G => g ≠ 1 ∧ g ∈ F.G_sub i), (1 : ℕ) =
      ∑ i ∈ Finset.Icc 1 F.bound,
        ∑ g ∈ Finset.univ.filter (fun g : G => g ≠ 1 ∧ g ∈ F.G_sub 1),
          if g ∈ F.G_sub i then 1 else 0 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, F.antitone hi1 h2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
  rw [hrewrite, Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  rfl

open scoped Classical in
/-- **Characteristic-0 Lefschetz Character-Sum Formula** for the Swan conductor:
`Sw(F, ρ) = |G_0|⁻¹ * ((∑_{i=1}^B (|G_i| - 1)) * dim V - ∑_{g ∈ G_1 \ {1}} wildDepth(g) * Tr(ρ(g⁻¹)))`. -/
theorem swanConductor_eq_char_sum {G : Type*} [Group G] [Fintype G] {p : ℕ}
    {K : Type*} [Field K] [CharZero K] {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V]
    (F : RamificationFiltration G p) (ρ : Representation K G V) :
    (swanConductor F ρ : K) =
      ((Nat.card (F.G_sub 0) : K)⁻¹) *
        ((∑ i ∈ Finset.Icc 1 F.bound, ((Nat.card (F.G_sub i) - 1 : ℕ) : K)) *
           (Module.finrank K V : K) -
         ∑ g ∈ (Finset.univ.filter fun g : G => g ≠ 1 ∧ g ∈ F.G_sub 1),
           (wildDepth F g : K) * LinearMap.trace K V (ρ g⁻¹)) := by
  classical
  unfold swanConductor
  push_cast
  have hterm : ∀ i ∈ Finset.Icc 1 F.bound,
      ((Nat.card (F.G_sub i) : K) / (Nat.card (F.G_sub 0) : K)) *
        ((Module.finrank K V - Module.finrank K (invariantsSubmodule ρ (F.G_sub i)) : ℕ) : K) =
      ((Nat.card (F.G_sub 0) : K)⁻¹) *
        (((Nat.card (F.G_sub i) - 1 : ℕ) : K) * (Module.finrank K V : K) -
          ∑ g ∈ Finset.univ.filter (fun g : G => g ≠ 1 ∧ g ∈ F.G_sub i),
            LinearMap.trace K V (ρ g⁻¹)) := by
    intro i _
    have hcard_pos : 0 < Nat.card (F.G_sub i) := Nat.card_pos
    have hcard_ne : (Nat.card (F.G_sub i) : K) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
    have hle : Module.finrank K (invariantsSubmodule ρ (F.G_sub i)) ≤ Module.finrank K V :=
      Submodule.finrank_le _
    rw [Nat.cast_sub hle, div_eq_inv_mul, mul_assoc]
    congr 1
    -- Compute `|G_i| * finrank(V^{G_i}) = ∑_{h ∈ G_i} trace(ρ h⁻¹)`
    have htrace_inv :
        (Nat.card (F.G_sub i) : K) * (Module.finrank K (invariantsSubmodule ρ (F.G_sub i)) : K) =
          ∑ h : F.G_sub i, LinearMap.trace K V (ρ (h : G)⁻¹) := by
      have htr := trace_idempotent (avgProj ρ (F.G_sub i) hcard_ne)
        (avgProj_idempotent ρ (F.G_sub i) hcard_ne)
      rw [range_avgProj_eq_invariants] at htr
      rw [← htr, avgProj_eq_sum, LinearMap.map_smul, map_sum, smul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ hcard_ne, one_mul]
      exact Fintype.sum_equiv (Equiv.inv (F.G_sub i)) _ _ (fun h => by simp)
    -- Split off `h = 1` from `∑_{h ∈ G_i} trace(ρ h⁻¹)`
    have hsplit :
        (∑ h : F.G_sub i, LinearMap.trace K V (ρ (h : G)⁻¹)) =
          (Module.finrank K V : K) +
            ∑ g ∈ Finset.univ.filter (fun g : G => g ≠ 1 ∧ g ∈ F.G_sub i),
              LinearMap.trace K V (ρ g⁻¹) := by
      have hsub_sum :
          (∑ h : F.G_sub i, LinearMap.trace K V (ρ (h : G)⁻¹)) =
            ∑ g ∈ Finset.univ.filter (fun g : G => g ∈ F.G_sub i),
              LinearMap.trace K V (ρ g⁻¹) := by
        refine Finset.sum_bij (fun (h : F.G_sub i) _ => (h : G))
          (fun h _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩)
          (fun _ _ _ _ heq => Subtype.ext heq)
          (fun g hg => ⟨⟨g, (Finset.mem_filter.mp hg).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      rw [hsub_sum]
      have hset : (Finset.univ.filter (fun g : G => g ∈ F.G_sub i)) =
          insert 1 (Finset.univ.filter (fun g : G => g ≠ 1 ∧ g ∈ F.G_sub i)) := by
        ext g
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hg : g = 1
        · subst hg
          simp [(F.G_sub i).one_mem]
        · simp [hg]
      have hnot : (1 : G) ∉ Finset.univ.filter (fun g : G => g ≠ 1 ∧ g ∈ F.G_sub i) := by
        simp
      rw [hset, Finset.sum_insert hnot, inv_one, map_one, LinearMap.trace_one]
    have hsub1 : ((Nat.card (F.G_sub i) - 1 : ℕ) : K) = (Nat.card (F.G_sub i) : K) - 1 := by
      simpa using Nat.cast_sub (R := K) hcard_pos
    rw [mul_sub, htrace_inv, hsplit, hsub1]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul]
  congr 1
  congr 1
  -- Swap the double sum over `i ∈ Icc 1 F.bound` and `g ∈ G_i \ {1}`
  have hrewrite :
      ∑ i ∈ Finset.Icc 1 F.bound,
        ∑ g ∈ Finset.univ.filter (fun g : G => g ≠ 1 ∧ g ∈ F.G_sub i),
          LinearMap.trace K V (ρ g⁻¹) =
      ∑ i ∈ Finset.Icc 1 F.bound,
        ∑ g ∈ Finset.univ.filter (fun g : G => g ≠ 1 ∧ g ∈ F.G_sub 1),
          if g ∈ F.G_sub i then LinearMap.trace K V (ρ g⁻¹) else 0 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, F.antitone hi1 h2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
  rw [hrewrite, Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rfl

open scoped Classical in
/-- Unified character-sum form in characteristic `0`:
`Sw(F, ρ) = |G_0|⁻¹ * ∑_{g ∈ G_1 \ {1}} wildDepth(g) * (dim V - Tr(ρ(g⁻¹)))`. -/
theorem swanConductor_eq_char_sum_sub {G : Type*} [Group G] [Fintype G] {p : ℕ}
    {K : Type*} [Field K] [CharZero K] {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V]
    (F : RamificationFiltration G p) (ρ : Representation K G V) :
    (swanConductor F ρ : K) =
      ((Nat.card (F.G_sub 0) : K)⁻¹) *
        ∑ g ∈ (Finset.univ.filter fun g : G => g ≠ 1 ∧ g ∈ F.G_sub 1),
          (wildDepth F g : K) * ((Module.finrank K V : K) - LinearMap.trace K V (ρ g⁻¹)) := by
  classical
  rw [swanConductor_eq_char_sum]
  congr 1
  have hsum :
      (∑ i ∈ Finset.Icc 1 F.bound, ((Nat.card (F.G_sub i) - 1 : ℕ) : K)) =
        ∑ g ∈ (Finset.univ.filter fun g : G => g ≠ 1 ∧ g ∈ F.G_sub 1), (wildDepth F g : K) := by
    exact_mod_cast sum_card_sub_one_eq_sum_wildDepth F
  rw [hsum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun g _ => by ring

end CharZeroFormula

/-! ### §3.2. Base Change over a PID and Mod-`ℓ` vs Char-0 Invariance -/

section ModEllInvariance

/-- Base change of an `R`-linear representation `ρ : Representation R G M` to an `R`-algebra `L`,
acting on `L ⊗[R] M`. -/
noncomputable def baseChangeRep {R : Type*} [CommRing R] (L : Type*) [CommRing L] [Algebra R L]
    {G : Type*} [Monoid G] {M : Type*} [AddCommGroup M] [Module R M]
    (ρ : Representation R G M) : Representation L G (L ⊗[R] M) :=
  (Module.End.baseChangeHom R L M).toMonoidHom.comp ρ

@[simp]
lemma baseChangeRep_apply {R : Type*} [CommRing R] (L : Type*) [CommRing L] [Algebra R L]
    {G : Type*} [Monoid G] {M : Type*} [AddCommGroup M] [Module R M]
    (ρ : Representation R G M) (g : G) :
    baseChangeRep L ρ g = (ρ g).baseChange L :=
  rfl

/-- For an idempotent `e : M →ₗ[R] M` on a finite free module `M` over a PID `R`, the dimension
of `range (e.baseChange L)` over ANY field `L` with `[Algebra R L]` equals `finrank R (range e)`,
independently of `L`. -/
lemma finrank_range_baseChange_idempotent
    {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {M : Type*} [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    (e : M →ₗ[R] M) (he : e ∘ₗ e = e)
    (L : Type*) [Field L] [Algebra R L] :
    Module.finrank L (LinearMap.range (e.baseChange L)) =
      (Submodule.basisOfPid (Module.Free.chooseBasis R M) (LinearMap.range e)).1 := by
  let bM := Module.Free.chooseBasis R M
  let P₁ := Submodule.basisOfPid bM (LinearMap.range e)
  let P₂ := Submodule.basisOfPid bM (LinearMap.ker e)
  let b₁ : Module.Basis (Fin P₁.1) R (LinearMap.range e) := P₁.2
  let b₂ : Module.Basis (Fin P₂.1) R (LinearMap.ker e) := P₂.2
  let eqv := idempotentEquiv e he
  let b : Module.Basis (Fin P₁.1 ⊕ Fin P₂.1) R M := (b₁.prod b₂).map eqv.symm
  let bL : Module.Basis (Fin P₁.1 ⊕ Fin P₂.1) L (L ⊗[R] M) := b.baseChange L
  have he_inl : ∀ i : Fin P₁.1, e.baseChange L (bL (Sum.inl i)) = bL (Sum.inl i) := fun i => by
    rw [Module.Basis.baseChange_apply, LinearMap.baseChange_tmul]
    congr 1
    simp only [b, Module.Basis.map_apply, Module.Basis.prod_apply,
      eqv, idempotentEquiv, LinearEquiv.coe_symm_mk]
    change e ((b₁ i).1 + 0) = (b₁ i).1 + 0
    rw [add_zero]
    rcases (b₁ i).2 with ⟨m, hm⟩
    rw [← hm]
    exact LinearMap.congr_fun he m
  have he_inr : ∀ j : Fin P₂.1, e.baseChange L (bL (Sum.inr j)) = 0 := fun j => by
    rw [Module.Basis.baseChange_apply, LinearMap.baseChange_tmul]
    have h0 : e (b (Sum.inr j)) = 0 := by
      simp only [b, Module.Basis.map_apply, Module.Basis.prod_apply,
        eqv, idempotentEquiv, LinearEquiv.coe_symm_mk]
      change e (0 + (b₂ j).1) = 0
      rw [zero_add]
      exact (b₂ j).2
    rw [h0, TensorProduct.tmul_zero]
  have hrange : LinearMap.range (e.baseChange L) =
      Submodule.span L (Set.range fun i : Fin P₁.1 => bL (Sum.inl i)) := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      rw [← bL.sum_repr x, map_sum]
      refine Submodule.sum_mem _ fun idx _ => ?_
      rw [LinearMap.map_smul]
      rcases idx with i | j
      · rw [he_inl i]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      · rw [he_inr j, smul_zero]
        exact Submodule.zero_mem _
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨bL (Sum.inl i), he_inl i⟩
  have hli : LinearIndependent L (fun i : Fin P₁.1 => bL (Sum.inl i)) :=
    bL.linearIndependent.comp Sum.inl Sum.inl_injective
  let bRange : Module.Basis (Fin P₁.1) L (LinearMap.range (e.baseChange L)) :=
    (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ hrange.symm)
  rw [Module.finrank_eq_card_basis bRange, Fintype.card_fin]

private lemma finrank_baseChange_free
    {R : Type*} [CommRing R] [StrongRankCondition R]
    {M : Type*} [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    (L : Type*) [Field L] [Algebra R L] :
    Module.finrank L (L ⊗[R] M) = Module.finrank R M := by
  let bM := Module.Free.chooseBasis R M
  have : Fintype (Module.Free.ChooseBasisIndex R M) := Fintype.ofFinite _
  rw [Module.finrank_eq_card_basis (bM.baseChange L), Module.finrank_eq_card_basis bM]

private lemma finrank_invariants_baseChange_eq_pid
    {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {G : Type*} [Group G] [Finite G]
    {M : Type*} [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    (ρR : Representation R G M) (H : Subgroup G) [Fintype H]
    (u : Rˣ) (hu_eq : (u : R) = (Nat.card H : R))
    (L : Type*) [Field L] [Algebra R L] :
    Module.finrank L (invariantsSubmodule (baseChangeRep L ρR) H) =
      (Submodule.basisOfPid (Module.Free.chooseBasis R M)
        (LinearMap.range (((u⁻¹ : Rˣ) : R) • ∑ h : H, ρR h))).1 := by
  let eR : M →ₗ[R] M := ((u⁻¹ : Rˣ) : R) • ∑ h : H, ρR h
  have heR : eR ∘ₗ eR = eR := by
    have hmul_sum : ∀ g : H, (ρR g) ∘ₗ (∑ h : H, ρR h) = ∑ h : H, ρR h := fun g => by
      ext m
      simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
      have hstep : ∀ h : H, ρR (g : G) (ρR (h : G) m) = ρR ((g * h : H) : G) m := fun h => by
        change (ρR (g : G) * ρR (h : G)) m = ρR ((g : G) * (h : G)) m
        rw [map_mul]
      simp_rw [hstep]
      exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)
    have hsum_sq : (∑ g : H, ρR g) ∘ₗ (∑ h : H, ρR h) =
        (Nat.card H : R) • ∑ h : H, ρR h := by
      ext m
      simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply]
      have hstep : ∀ g : H, ρR (g : G) (∑ h : H, ρR (h : G) m) = ∑ h : H, ρR (h : G) m :=
        fun g => by
          have := LinearMap.congr_fun (hmul_sum g) m
          simpa [LinearMap.comp_apply, LinearMap.sum_apply] using this
      simp_rw [hstep]
      rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
        ← Nat.cast_smul_eq_nsmul R]
    change (((u⁻¹ : Rˣ) : R) • ∑ g : H, ρR g) ∘ₗ (((u⁻¹ : Rˣ) : R) • ∑ h : H, ρR h) = _
    rw [LinearMap.smul_comp, LinearMap.comp_smul, hsum_sq, smul_smul, smul_smul, ← hu_eq]
    have hcalc : ((u⁻¹ : Rˣ) : R) * ((u⁻¹ : Rˣ) : R) * (u : R) = ((u⁻¹ : Rˣ) : R) := by
      rw [mul_assoc, Units.inv_mul, mul_one]
    rw [hcalc]
  have hneL : (Nat.card H : L) ≠ 0 := by
    have hunitL : IsUnit (algebraMap R L (Nat.card H : R)) :=
      (hu_eq ▸ u.isUnit).map (algebraMap R L)
    simpa [map_natCast] using hunitL.ne_zero
  have hinvL : algebraMap R L ((u⁻¹ : Rˣ) : R) = (Nat.card H : L)⁻¹ := by
    apply mul_left_cancel₀ hneL
    rw [mul_inv_cancel₀ hneL]
    have hmul1 : (Nat.card H : L) = algebraMap R L (u : R) := by
      rw [hu_eq, map_natCast]
    rw [hmul1, ← map_mul, Units.mul_inv, map_one]
  have heL_eq : eR.baseChange L = avgProj (baseChangeRep L ρR) H hneL := by
    rw [avgProj_eq_sum]
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul a m =>
      simp only [eR, LinearMap.baseChange_tmul, LinearMap.smul_apply, LinearMap.sum_apply,
        TensorProduct.tmul_smul, TensorProduct.tmul_sum, baseChangeRep_apply]
      rw [← hinvL, algebra_compatible_smul L ((u⁻¹ : Rˣ) : R)]
    | add x y hx hy =>
      rw [map_add, map_add, hx, hy]
  rw [← range_avgProj_eq_invariants (baseChangeRep L ρR) H hneL, ← heL_eq]
  exact finrank_range_baseChange_idempotent eR heR L

/-- **General PID Base-Change Invariance of the Swan Conductor**:
If `ρR : Representation R G M` is a representation on a finite free module `M` over a PID `R`
in which `p` is a unit, then `swanConductor F (baseChangeRep L ρR)` is identical for ALL fields `L`
equipped with an `R`-algebra structure (e.g. `L₁ = ZMod ℓ` and `L₂ = ℚ_[ℓ]` for `R = ℤ_[ℓ]`). -/
theorem swanConductor_baseChange_eq
    {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {G : Type*} [Group G] [Finite G] {p : ℕ}
    {M : Type*} [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    (F : RamificationFiltration G p) (ρR : Representation R G M)
    (hp : IsUnit (p : R))
    (L₁ : Type*) [Field L₁] [Algebra R L₁]
    (L₂ : Type*) [Field L₂] [Algebra R L₂] :
    swanConductor F (baseChangeRep L₁ ρR) = swanConductor F (baseChangeRep L₂ ρR) := by
  unfold swanConductor
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  obtain ⟨u, hu_eq⟩ := F.isUnit_card_of_pos hp hi1
  let : Fintype (F.G_sub i) := Fintype.ofFinite (F.G_sub i)
  rw [finrank_baseChange_free L₁, finrank_baseChange_free L₂,
    finrank_invariants_baseChange_eq_pid ρR (F.G_sub i) u hu_eq L₁,
    finrank_invariants_baseChange_eq_pid ρR (F.G_sub i) u hu_eq L₂]

/-- If `ℓ` is prime and `¬ ℓ ∣ p`, then `(p : ℤ_[ℓ])` is a unit in `ℤ_[ℓ]`. -/
lemma isUnit_natCast_padicInt_of_not_dvd {ℓ : ℕ} [Fact ℓ.Prime] {p : ℕ} (h : ¬ ℓ ∣ p) :
    IsUnit (p : ℤ_[ℓ]) := by
  by_contra hnot
  have hmem : (p : ℤ_[ℓ]) ∈ IsLocalRing.maximalIdeal ℤ_[ℓ] :=
    (IsLocalRing.mem_maximalIdeal _).mpr hnot
  rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_natCast] at hmem
  exact h ((ZMod.natCast_eq_zero_iff p ℓ).mp hmem)

/-- **Mod-`ℓ` vs Char-0 Swan Conductor Invariance for a `ℤ_[ℓ]`-Representation**:
For prime `ℓ` with `¬ ℓ ∣ p` and a representation `ρR` on a finite free `ℤ_[ℓ]`-module `M`,
reducing modulo `ℓ` (to `ZMod ℓ`) preserves the Swan conductor relative to `ℚ_[ℓ]`. -/
theorem swanConductor_padicInt_mod_eq_charZero
    {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G] [Finite G] {p : ℕ}
    {M : Type*} [AddCommGroup M] [Module ℤ_[ℓ] M] [Module.Free ℤ_[ℓ] M] [Module.Finite ℤ_[ℓ] M]
    (F : RamificationFiltration G p) (ρR : Representation ℤ_[ℓ] G M) (hℓp : ¬ ℓ ∣ p) :
    letI : Algebra ℤ_[ℓ] (ZMod ℓ) := PadicInt.toZMod.toAlgebra
    swanConductor F (baseChangeRep (ZMod ℓ) ρR) = swanConductor F (baseChangeRep ℚ_[ℓ] ρR) := by
  let : Algebra ℤ_[ℓ] (ZMod ℓ) := PadicInt.toZMod.toAlgebra
  exact swanConductor_baseChange_eq F ρR (isUnit_natCast_padicInt_of_not_dvd hℓp) (ZMod ℓ) ℚ_[ℓ]

/-- **Mod-`ℓ` vs Char-0 Swan Conductor Invariance for a `ℚ_[ℓ]`-Representation with Integral Lattice**:
If a `ℚ_[ℓ]`-representation `ρ` on `V` (`ℓ ∤ p`) stabilizes a finite free `ℤ_[ℓ]`-lattice `M`
(witnessed by a `G`-equivariant isomorphism `ℚ_[ℓ] ⊗[ℤ_[ℓ]] M ≃ₗ[ℚ_[ℓ]] V`), then
`swanConductor F (ρ mod ℓ) = swanConductor F ρ`. -/
theorem swanConductor_mod_eq_charZero
    {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G] [Finite G] {p : ℕ}
    {V : Type*} [AddCommGroup V] [Module ℚ_[ℓ] V]
    {M : Type*} [AddCommGroup M] [Module ℤ_[ℓ] M] [Module.Free ℤ_[ℓ] M] [Module.Finite ℤ_[ℓ] M]
    (F : RamificationFiltration G p)
    (ρ : Representation ℚ_[ℓ] G V)
    (ρ_lat : Representation ℤ_[ℓ] G M)
    (e : ℚ_[ℓ] ⊗[ℤ_[ℓ]] M ≃ₗ[ℚ_[ℓ]] V)
    (he : ∀ g : G, ∀ x : ℚ_[ℓ] ⊗[ℤ_[ℓ]] M, e (baseChangeRep ℚ_[ℓ] ρ_lat g x) = ρ g (e x))
    (hℓp : ¬ ℓ ∣ p) :
    letI : Algebra ℤ_[ℓ] (ZMod ℓ) := PadicInt.toZMod.toAlgebra
    swanConductor F (baseChangeRep (ZMod ℓ) ρ_lat) = swanConductor F ρ := by
  let : Algebra ℤ_[ℓ] (ZMod ℓ) := PadicInt.toZMod.toAlgebra
  rw [swanConductor_padicInt_mod_eq_charZero F ρ_lat hℓp]
  exact swanConductor_congr F e he

end ModEllInvariance

/-! ### §3.3. Herbrand Quotient Compatibility, Inflation Invariance, and Direct DVR Identity -/

section HerbrandQuotient

open scoped Classical in
/-- Serre's ramification function `i_G(g) = #{j ∈ [0, F.bound] | g ∈ G_j}`.
When `F.G_sub 0 = ⊤`, `serreI F g = 1 + wildDepth F g`. -/
noncomputable def serreI {G : Type*} [Group G] [Finite G] {p : ℕ}
    (F : RamificationFiltration G p) (g : G) : ℕ :=
  ((Finset.Icc 0 F.bound).filter (fun i => g ∈ F.G_sub i)).card

lemma serreI_eq_one_add_wildDepth {G : Type*} [Group G] [Finite G] {p : ℕ}
    (F : RamificationFiltration G p) (h0 : F.G_sub 0 = ⊤) (g : G) :
    serreI F g = 1 + wildDepth F g := by
  classical
  unfold serreI wildDepth
  have hIcc : Finset.Icc 0 F.bound = insert 0 (Finset.Icc 1 F.bound) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : (0 : ℕ) ∉ (Finset.Icc 1 F.bound).filter (fun i => g ∈ F.G_sub i) := by
    simp
  have h0mem : g ∈ F.G_sub 0 := by
    rw [h0]
    trivial
  rw [hIcc, Finset.filter_insert]
  simp [h0mem, Finset.card_insert_of_notMem hnot, add_comm]

open scoped Classical in
/-- Herbrand compatibility between lower ramification filtrations `F_G` on a finite inertia group
`G` and `F_Q` on a quotient `Q = G ⧸ H` (`H ⊴ G`), stating Serre's formula
`|H| * i_Q(σ) = ∑_{mk g = σ} i_G(g)` for every `σ ≠ 1` in `G ⧸ H`
(Serre, *Local Fields*, Ch. IV, Prop. 3). -/
structure HerbrandCompatible {G : Type*} [Group G] [Fintype G] {p : ℕ}
    (H : Subgroup G) [H.Normal]
    (F_G : RamificationFiltration G p)
    (F_Q : RamificationFiltration (G ⧸ H) p) : Prop where
  inertia_G : F_G.G_sub 0 = ⊤
  inertia_Q : F_Q.G_sub 0 = ⊤
  herbrand_sum :
    ∀ σ : G ⧸ H, σ ≠ 1 →
      (Nat.card H : ℚ) * (serreI F_Q σ : ℚ) =
        ∑ g ∈ Finset.univ.filter (fun g : G => (QuotientGroup.mk g : G ⧸ H) = σ),
          (serreI F_G g : ℚ)

/-- The Herbrand piecewise-linear function `φ_H(v) = (1 / |H|) * ∑_{m=1}^v |G_m ∩ H|`. -/
noncomputable def herbrandPhi {G : Type*} [Group G] [Finite G] {p : ℕ}
    (F_G : RamificationFiltration G p) (H : Subgroup G) (v : ℕ) : ℚ :=
  (∑ m ∈ Finset.Icc 1 v, (Nat.card ((F_G.G_sub m).comap H.subtype) : ℚ)) / (Nat.card H : ℚ)

lemma herbrandPhi_zero {G : Type*} [Group G] [Finite G] {p : ℕ}
    (F_G : RamificationFiltration G p) (H : Subgroup G) :
    herbrandPhi F_G H 0 = 0 := by
  simp [herbrandPhi]

lemma herbrandPhi_succ {G : Type*} [Group G] [Finite G] {p : ℕ}
    (F_G : RamificationFiltration G p) (H : Subgroup G) (v : ℕ) :
    herbrandPhi F_G H (v + 1) =
      herbrandPhi F_G H v +
        (Nat.card ((F_G.G_sub (v + 1)).comap H.subtype) : ℚ) / (Nat.card H : ℚ) := by
  unfold herbrandPhi
  have hIcc : Finset.Icc 1 (v + 1) = insert (v + 1) (Finset.Icc 1 v) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : v + 1 ∉ Finset.Icc 1 v := by simp
  rw [hIcc, Finset.sum_insert hnot, add_div, add_comm]

lemma herbrandPhi_strictMono {G : Type*} [Group G] [Finite G] {p : ℕ}
    (F_G : RamificationFiltration G p) (H : Subgroup G) :
    StrictMono (herbrandPhi F_G H) := by
  refine strictMono_nat_of_lt_succ fun v => ?_
  rw [herbrandPhi_succ]
  have hpos1 : (0 : ℚ) < (Nat.card ((F_G.G_sub (v + 1)).comap H.subtype) : ℚ) := by
    exact_mod_cast (Nat.card_pos (α := (F_G.G_sub (v + 1)).comap H.subtype))
  have hpos2 : (0 : ℚ) < (Nat.card H : ℚ) := by
    exact_mod_cast (Nat.card_pos (α := H))
  have hdiv : 0 < (Nat.card ((F_G.G_sub (v + 1)).comap H.subtype) : ℚ) / (Nat.card H : ℚ) :=
    div_pos hpos1 hpos2
  linarith

/-- Interval-overlap partition identity: for any monotone sequence `b : ℕ → ℚ` with `b 0 = 0`
and `0 ≤ x ≤ y ≤ b m`, the sum of overlaps of `[x, y]` with `[b (j - 1), b j]` (`1 ≤ j ≤ m`)
equals `y - x`. -/
lemma sum_intervalOverlap (b : ℕ → ℚ) (hb : Monotone b) (hb0 : b 0 = 0) :
    ∀ (m : ℕ) (x y : ℚ), 0 ≤ x → x ≤ y → y ≤ b m →
      ∑ j ∈ Finset.Icc 1 m, max 0 (min y (b j) - max x (b (j - 1))) = y - x := by
  intro m
  induction m with
  | zero =>
    intro x y hx hxy hy
    rw [hb0] at hy
    simp only [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty]
    linarith
  | succ m ih =>
    intro x y hx hxy hy
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hIcc, Finset.sum_insert hnot]
    have hbm_nonneg : 0 ≤ b m := hb0 ▸ hb (Nat.zero_le m)
    let x' := min x (b m)
    let y' := min y (b m)
    have hterm : ∀ j ∈ Finset.Icc 1 m,
        max 0 (min y (b j) - max x (b (j - 1))) =
          max 0 (min y' (b j) - max x' (b (j - 1))) := by
      intro j hj
      obtain ⟨_, hjm⟩ := Finset.mem_Icc.mp hj
      have hbj : b j ≤ b m := hb hjm
      have hbj1 : b (j - 1) ≤ b j := hb (Nat.sub_le j 1)
      have hmin_y : min y (b j) = min y' (b j) := by
        dsimp [y']
        rw [min_assoc, min_eq_right hbj]
      by_cases hxbm : x ≤ b m
      · have hx' : x' = x := min_eq_left hxbm
        rw [hmin_y, hx']
      · push Not at hxbm
        have hx' : x' = b m := min_eq_right hxbm.le
        have hy' : y' = b m := min_eq_right (hxbm.le.trans hxy)
        have hLHS : min y (b j) - max x (b (j - 1)) ≤ 0 := by
          have : min y (b j) ≤ b j := min_le_right _ _
          have : x ≤ max x (b (j - 1)) := le_max_left _ _
          linarith
        have hRHS : min y' (b j) - max x' (b (j - 1)) ≤ 0 := by
          rw [hx', hy']
          have : min (b m) (b j) ≤ b j := min_le_right _ _
          have : b m ≤ max (b m) (b (j - 1)) := le_max_left _ _
          linarith
        rw [max_eq_left hLHS, max_eq_left hRHS]
    rw [Finset.sum_congr rfl hterm]
    have hsum_ih : ∑ j ∈ Finset.Icc 1 m, max 0 (min y' (b j) - max x' (b (j - 1))) = y' - x' :=
      ih x' y' (le_min hx hbm_nonneg) (min_le_min_right _ hxy) (min_le_right _ _)
    rw [hsum_ih]
    have hlast : min y (b (m + 1)) = y := min_eq_left hy
    rw [Nat.add_sub_cancel, hlast]
    -- Verify `max 0 (y - max x (b m)) + (min y (b m) - min x (b m)) = y - x`
    dsimp [x', y']
    rcases le_total y (b m) with hybm | hbmy
    · have hxbm : x ≤ b m := hxy.trans hybm
      rw [min_eq_left hybm, min_eq_left hxbm, max_eq_right hxbm,
        max_eq_left (by linarith : y - b m ≤ 0)]
      ring
    · rcases le_total x (b m) with hxbm | hbmx
      · rw [min_eq_right hbmy, min_eq_left hxbm, max_eq_right hxbm,
          max_eq_right (by linarith : 0 ≤ y - b m)]
        ring
      · rw [min_eq_right hbmy, min_eq_right hbmx, max_eq_left hbmx,
          max_eq_right (by linarith : 0 ≤ y - x)]
        ring

open scoped Classical in
/-- For `σ ≠ 1` in `G ⧸ H`, the fiber sum of `wildDepth F_G` equals
`|H| * herbrandPhi F_G H v_σ`, where `v_σ` is the maximal `wildDepth` of a lift of `σ`. -/
lemma fiber_sum_wildDepth_eq_herbrandPhi {G : Type*} [Group G] [Fintype G] {p : ℕ}
    (H : Subgroup G) [H.Normal] (F_G : RamificationFiltration G p)
    {σ : G ⧸ H} (hσ : σ ≠ 1) :
    let fiber := Finset.univ.filter (fun g : G => (QuotientGroup.mk g : G ⧸ H) = σ)
    let vσ := fiber.sup (wildDepth F_G)
    (∑ g ∈ fiber, (wildDepth F_G g : ℚ)) = (Nat.card H : ℚ) * herbrandPhi F_G H vσ := by
  intro fiber vσ
  have hne : fiber.Nonempty := by
    obtain ⟨g₀, hg₀⟩ := QuotientGroup.mk_surjective (s := H) σ
    exact ⟨g₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg₀⟩⟩
  obtain ⟨g₀, hg₀_mem, hg₀_eq⟩ := Finset.exists_mem_eq_sup fiber hne (wildDepth F_G)
  have hg₀_mk : (QuotientGroup.mk g₀ : G ⧸ H) = σ := (Finset.mem_filter.mp hg₀_mem).2
  have hvσ_eq : wildDepth F_G g₀ = vσ := hg₀_eq.symm
  have hmk_mul_mem : ∀ h : H, (QuotientGroup.mk (g₀ * (h : G)) : G ⧸ H) = σ := fun h => by
    rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff (h : G)).mpr h.2, mul_one, hg₀_mk]
  -- Bijection `h : H ↦ g₀ * h` onto `fiber`
  have hsum_eq : (∑ g ∈ fiber, wildDepth F_G g) = ∑ h : H, wildDepth F_G (g₀ * (h : G)) := by
    symm
    refine Finset.sum_bij (fun (h : H) _ => g₀ * (h : G)) ?_ ?_ ?_ ?_
    · intro h _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk_mul_mem h⟩
    · intro h₁ _ h₂ _ heq
      exact Subtype.ext (mul_left_cancel heq)
    · intro g hg
      have hmk : (QuotientGroup.mk g : G ⧸ H) = σ := (Finset.mem_filter.mp hg).2
      have hmemH : g₀⁻¹ * g ∈ H := by
        rw [← QuotientGroup.eq]
        exact hg₀_mk.trans hmk.symm
      exact ⟨⟨g₀⁻¹ * g, hmemH⟩, Finset.mem_univ _, by simp⟩
    · intro _ _
      rfl
  -- For every `h : H`, `wildDepth F_G (g₀ * h) = #{m ∈ Icc 1 vσ | h ∈ G_m ∩ H}`
  have hwd_eq : ∀ h : H,
      wildDepth F_G (g₀ * (h : G)) =
        ((Finset.Icc 1 vσ).filter (fun m => h ∈ (F_G.G_sub m).comap H.subtype)).card := by
    intro h
    have hgh_mem : g₀ * (h : G) ∈ fiber := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk_mul_mem h⟩
    have hgh_ne : g₀ * (h : G) ≠ 1 := by
      intro h1
      have := hmk_mul_mem h
      rw [h1, QuotientGroup.mk_one] at this
      exact hσ this.symm
    have hg₀_ne : g₀ ≠ 1 := by
      intro h1
      rw [h1, QuotientGroup.mk_one] at hg₀_mk
      exact hσ hg₀_mk.symm
    have hle_vσ : wildDepth F_G (g₀ * (h : G)) ≤ vσ := Finset.le_sup hgh_mem
    have hwd_le_bound : vσ ≤ F_G.bound := by
      rw [← hvσ_eq]
      calc
        wildDepth F_G g₀ ≤ (Finset.Icc 1 F_G.bound).card := Finset.card_filter_le _ _
        _ = F_G.bound := by rw [Nat.card_Icc]; omega
    unfold wildDepth
    congr 1
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Subgroup.mem_comap, Subgroup.coe_subtype]
    constructor
    · rintro ⟨⟨hm1, _⟩, hgh_in⟩
      have hm_le_wd : m ≤ wildDepth F_G (g₀ * (h : G)) :=
        (mem_G_sub_iff_le_wildDepth F_G hgh_ne hm1).mp hgh_in
      have hm_le : m ≤ vσ := hm_le_wd.trans hle_vσ
      have hg₀_in : g₀ ∈ F_G.G_sub m :=
        (mem_G_sub_iff_le_wildDepth F_G hg₀_ne hm1).mpr (hvσ_eq.symm ▸ hm_le)
      refine ⟨⟨hm1, hm_le⟩, ?_⟩
      have := (F_G.G_sub m).mul_mem ((F_G.G_sub m).inv_mem hg₀_in) hgh_in
      simpa using this
    · rintro ⟨⟨hm1, hm_le⟩, hh_in⟩
      have hg₀_in : g₀ ∈ F_G.G_sub m :=
        (mem_G_sub_iff_le_wildDepth F_G hg₀_ne hm1).mpr (hvσ_eq.symm ▸ hm_le)
      exact ⟨⟨hm1, hm_le.trans hwd_le_bound⟩, (F_G.G_sub m).mul_mem hg₀_in hh_in⟩
  have hsum_nat :
      (∑ g ∈ fiber, wildDepth F_G g) =
        ∑ m ∈ Finset.Icc 1 vσ, Nat.card ((F_G.G_sub m).comap H.subtype) := by
    rw [hsum_eq]
    simp_rw [hwd_eq, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hH_ne : (Nat.card H : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := H)).ne'
  unfold herbrandPhi
  rw [mul_div_cancel₀ _ hH_ne]
  exact_mod_cast hsum_nat

open scoped Classical in
/-- Under `HerbrandCompatible`, `herbrandPhi F_G H v_σ = wildDepth F_Q σ` for every `σ ≠ 1`. -/
lemma HerbrandCompatible.phi_maxLift_eq_wildDepth {G : Type*} [Group G] [Fintype G] {p : ℕ}
    {H : Subgroup G} [H.Normal]
    {F_G : RamificationFiltration G p} {F_Q : RamificationFiltration (G ⧸ H) p}
    (hH : HerbrandCompatible H F_G F_Q) {σ : G ⧸ H} (hσ : σ ≠ 1) :
    let fiber := Finset.univ.filter (fun g : G => (QuotientGroup.mk g : G ⧸ H) = σ)
    herbrandPhi F_G H (fiber.sup (wildDepth F_G)) = (wildDepth F_Q σ : ℚ) := by
  intro fiber
  have hsum := hH.herbrand_sum σ hσ
  change (Nat.card H : ℚ) * (serreI F_Q σ : ℚ) = ∑ g ∈ fiber, (serreI F_G g : ℚ) at hsum
  rw [serreI_eq_one_add_wildDepth F_Q hH.inertia_Q σ] at hsum
  simp_rw [serreI_eq_one_add_wildDepth F_G hH.inertia_G] at hsum
  push_cast at hsum
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  have hfiber_card : fiber.card = Nat.card H := by
    obtain ⟨g₀, hg₀⟩ := QuotientGroup.mk_surjective (s := H) σ
    have hmk_mul : ∀ h : H, (QuotientGroup.mk (g₀ * (h : G)) : G ⧸ H) = σ := fun h => by
      rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff (h : G)).mpr h.2, mul_one, hg₀]
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    symm
    refine Fintype.card_of_bijective (f := fun (h : H) => (⟨g₀ * (h : G),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk_mul h⟩⟩ : fiber)) ⟨?_, ?_⟩
    · intro h₁ h₂ heq
      exact Subtype.ext (mul_left_cancel (congrArg Subtype.val heq))
    · rintro ⟨g, hg⟩
      have hmk : (QuotientGroup.mk g : G ⧸ H) = σ := (Finset.mem_filter.mp hg).2
      have hmemH : g₀⁻¹ * g ∈ H := by
        rw [← QuotientGroup.eq]
        exact hg₀.trans hmk.symm
      exact ⟨⟨g₀⁻¹ * g, hmemH⟩, Subtype.ext (by simp)⟩
  rw [hfiber_card] at hsum
  have hwd_sum : (∑ g ∈ fiber, (wildDepth F_G g : ℚ)) = (Nat.card H : ℚ) * (wildDepth F_Q σ : ℚ) := by
    linarith
  have hphi := fiber_sum_wildDepth_eq_herbrandPhi H F_G hσ
  have hH_ne : (Nat.card H : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := H)).ne'
  apply mul_left_cancel₀ hH_ne
  exact hphi.symm.trans hwd_sum

/-- **Inflation Invariance of the Swan Conductor** (over ANY field `k`, of ANY characteristic!):
If `F_G` on `G` and `F_Q` on `G ⧸ H` are Herbrand-compatible, then for every representation
`ρ_Q : Representation k (G ⧸ H) V`, its inflation `ρ_Q.comp (QuotientGroup.mk' H)` has the
exact same Swan conductor:
`swanConductor F_G (ρ_Q.comp (QuotientGroup.mk' H)) = swanConductor F_Q ρ_Q`. -/
theorem swanConductor_inflate_eq {G : Type*} [Group G] [Fintype G] {p : ℕ}
    {H : Subgroup G} [H.Normal]
    {F_G : RamificationFiltration G p} {F_Q : RamificationFiltration (G ⧸ H) p}
    (hH : HerbrandCompatible H F_G F_Q)
    {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
    (ρ_Q : Representation k (G ⧸ H) V) :
    swanConductor F_G (ρ_Q.comp (QuotientGroup.mk' H)) = swanConductor F_Q ρ_Q := by
  classical
  let φ := herbrandPhi F_G H
  have hφ_strict : StrictMono φ := herbrandPhi_strictMono F_G H
  have hφ_mono : Monotone φ := hφ_strict.monotone
  have hφ0 : φ 0 = 0 := herbrandPhi_zero F_G H
  -- Choose `n ≥ F_G.bound` and `m ≥ F_Q.bound` with `φ n = m`
  let S_B : ℕ := ∑ i ∈ Finset.Icc 1 F_G.bound, Nat.card ((F_G.G_sub i).comap H.subtype)
  let m : ℕ := S_B + F_Q.bound + 1
  have hm_ge : F_Q.bound ≤ m := by omega
  have hmH_ge : S_B ≤ m * Nat.card H := by
    have hH_ge1 : 1 ≤ Nat.card H := Nat.card_pos
    calc
      S_B ≤ m := by omega
      _ = m * 1 := (mul_one m).symm
      _ ≤ m * Nat.card H := Nat.mul_le_mul_left m hH_ge1
  let t : ℕ := m * Nat.card H - S_B
  let n : ℕ := F_G.bound + t
  have hn_ge : F_G.bound ≤ n := Nat.le_add_right _ _
  have hS_n :
      (∑ i ∈ Finset.Icc 1 n, Nat.card ((F_G.G_sub i).comap H.subtype)) = m * Nat.card H := by
    have hsplit : Finset.Icc 1 n =
        Finset.Icc 1 F_G.bound ∪ Finset.Icc (F_G.bound + 1) n := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Icc 1 F_G.bound) (Finset.Icc (F_G.bound + 1) n) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [Finset.mem_Icc] at h1 h2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have htail :
        (∑ i ∈ Finset.Icc (F_G.bound + 1) n, Nat.card ((F_G.G_sub i).comap H.subtype)) = t := by
      have h1 : ∀ i ∈ Finset.Icc (F_G.bound + 1) n,
          Nat.card ((F_G.G_sub i).comap H.subtype) = 1 := by
        intro i hi
        have hgt : i > F_G.bound := by
          have := (Finset.mem_Icc.mp hi).1
          omega
        have hbot : (F_G.G_sub i).comap H.subtype = ⊥ := by
          ext x
          simp [F_G.vanish i hgt]
        rw [hbot]
        exact Nat.card_unique
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Icc]
      omega
    rw [htail]
    change S_B + t = m * Nat.card H
    omega
  have hφ_n : φ n = (m : ℚ) := by
    have hH_ne : (Nat.card H : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.card_pos (α := H)).ne'
    change (∑ i ∈ Finset.Icc 1 n, (Nat.card ((F_G.G_sub i).comap H.subtype) : ℚ)) /
      (Nat.card H : ℚ) = (m : ℚ)
    have hcast :
        (∑ i ∈ Finset.Icc 1 n, (Nat.card ((F_G.G_sub i).comap H.subtype) : ℚ)) =
          (m : ℚ) * (Nat.card H : ℚ) := by
      exact_mod_cast hS_n
    rw [hcast, mul_div_cancel_right₀ _ hH_ne]
  -- Define quotient images `K v := (F_G.G_sub v).map (QuotientGroup.mk' H)`
  let K : ℕ → Subgroup (G ⧸ H) := fun v => (F_G.G_sub v).map (QuotientGroup.mk' H)
  -- Key overlap equality: whenever `overlap(v, j) > 0`, `K v = F_Q.G_sub j`!
  let overlap : ℕ → ℕ → ℚ := fun v j =>
    max 0 (min (φ v) (j : ℚ) - max (φ (v - 1)) ((j - 1 : ℕ) : ℚ))
  have hoverlap_eq_sub : ∀ v ∈ Finset.Icc 1 n, ∀ j ∈ Finset.Icc 1 m,
      overlap v j ≠ 0 → K v = F_Q.G_sub j := by
    intro v hv j hj hne0
    have hv1 : 1 ≤ v := (Finset.mem_Icc.mp hv).1
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hlt : max (φ (v - 1)) ((j - 1 : ℕ) : ℚ) < min (φ v) (j : ℚ) := by
      by_contra hle
      push Not at hle
      have : overlap v j = 0 := max_eq_left (sub_nonpos.mpr hle)
      exact hne0 this
    let u : ℚ := (max (φ (v - 1)) ((j - 1 : ℕ) : ℚ) + min (φ v) (j : ℚ)) / 2
    have hu_low : max (φ (v - 1)) ((j - 1 : ℕ) : ℚ) < u := by
      dsimp [u]
      linarith
    have hu_high : u < min (φ v) (j : ℚ) := by
      dsimp [u]
      linarith
    have hu1 : φ (v - 1) < u :=
      lt_of_le_of_lt (le_max_left (φ (v - 1)) ((j - 1 : ℕ) : ℚ)) hu_low
    have hu2 : u < φ v :=
      lt_of_lt_of_le hu_high (min_le_left (φ v) (j : ℚ))
    have hu3 : ((j - 1 : ℕ) : ℚ) < u :=
      lt_of_le_of_lt (le_max_right (φ (v - 1)) ((j - 1 : ℕ) : ℚ)) hu_low
    have hu4 : u < (j : ℚ) :=
      lt_of_lt_of_le hu_high (min_le_right (φ v) (j : ℚ))
    ext σ
    by_cases hσ : σ = 1
    · subst hσ
      simp [(K v).one_mem, (F_Q.G_sub j).one_mem]
    · let fiber := Finset.univ.filter (fun g : G => (QuotientGroup.mk g : G ⧸ H) = σ)
      let vσ := fiber.sup (wildDepth F_G)
      have hphi_vσ : φ vσ = (wildDepth F_Q σ : ℚ) := hH.phi_maxLift_eq_wildDepth hσ
      -- First: `σ ∈ K v ↔ v ≤ vσ`
      have hmemK : σ ∈ K v ↔ v ≤ vσ := by
        constructor
        · rintro ⟨g, hgv, hgmk⟩
          have hg_ne : g ≠ 1 := by
            intro h1
            subst h1
            exact hσ (by simpa using hgmk.symm)
          have hgv_le : v ≤ wildDepth F_G g := (mem_G_sub_iff_le_wildDepth F_G hg_ne hv1).mp hgv
          have hg_fib : g ∈ fiber := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgmk⟩
          exact hgv_le.trans (Finset.le_sup hg_fib)
        · intro hv_le
          have hfib_ne : fiber.Nonempty := by
            obtain ⟨g₀, hg₀⟩ := QuotientGroup.mk_surjective (s := H) σ
            exact ⟨g₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg₀⟩⟩
          obtain ⟨g₀, hg₀_fib, hg₀_sup⟩ := Finset.exists_mem_eq_sup fiber hfib_ne (wildDepth F_G)
          have hg₀_mk : QuotientGroup.mk' H g₀ = σ := (Finset.mem_filter.mp hg₀_fib).2
          have hg₀_ne : g₀ ≠ 1 := by
            intro h1
            subst h1
            exact hσ (by simpa using hg₀_mk.symm)
          have hv_le_wd : v ≤ wildDepth F_G g₀ := hv_le.trans hg₀_sup.le
          exact ⟨g₀, (mem_G_sub_iff_le_wildDepth F_G hg₀_ne hv1).mpr hv_le_wd, hg₀_mk⟩
      -- Second: `v ≤ vσ ↔ u < wildDepth F_Q σ`
      have hK_iff_u : σ ∈ K v ↔ u < (wildDepth F_Q σ : ℚ) := by
        rw [hmemK, ← hphi_vσ]
        constructor
        · intro hle
          exact hu2.trans_le (hφ_mono hle)
        · intro hult
          by_contra hnot
          have hle1 : vσ ≤ v - 1 := by omega
          have : φ vσ ≤ φ (v - 1) := hφ_mono hle1
          linarith
      -- Third: `σ ∈ F_Q.G_sub j ↔ u < wildDepth F_Q σ`
      have hQ_iff_u : σ ∈ F_Q.G_sub j ↔ u < (wildDepth F_Q σ : ℚ) := by
        rw [mem_G_sub_iff_le_wildDepth F_Q hσ hj1]
        constructor
        · intro hle
          exact hu4.trans_le (by exact_mod_cast hle)
        · intro hult
          by_contra hnot
          have hle1 : wildDepth F_Q σ ≤ j - 1 := by omega
          have : (wildDepth F_Q σ : ℚ) ≤ ((j - 1 : ℕ) : ℚ) := by exact_mod_cast hle1
          linarith
      exact hK_iff_u.trans hQ_iff_u.symm
  -- Rewrite both Swan conductors using the enlarged bounds `n` and `m`
  rw [swanConductor_indep_of_bound F_G _ n (fun i hi => F_G.vanish i (by omega))]
  rw [swanConductor_indep_of_bound F_Q _ m (fun j hj => F_Q.vanish j (by omega))]
  -- Define the subgroup weight function `f(L) := (|L| / |G ⧸ H|) * (finrank V - finrank V^L)`
  let f : Subgroup (G ⧸ H) → ℚ := fun L =>
    ((Nat.card L : ℚ) / (Nat.card (G ⧸ H) : ℚ)) *
      ((Module.finrank k V - Module.finrank k (invariantsSubmodule ρ_Q L) : ℕ) : ℚ)
  -- Check that the `v`-th term of `Sw(F_G, inflate ρ_Q)` is `(φ v - φ (v - 1)) * f (K v)`
  have hG_term : ∀ v ∈ Finset.Icc 1 n,
      ((Nat.card (F_G.G_sub v) : ℚ) / (Nat.card (F_G.G_sub 0) : ℚ)) *
        ((Module.finrank k V -
            Module.finrank k (invariantsSubmodule (ρ_Q.comp (QuotientGroup.mk' H)) (F_G.G_sub v)) :
              ℕ) : ℚ) =
      (φ v - φ (v - 1)) * f (K v) := by
    intro v hv
    have hv1 : 1 ≤ v := (Finset.mem_Icc.mp hv).1
    have hinv_eq :
        invariantsSubmodule (ρ_Q.comp (QuotientGroup.mk' H)) (F_G.G_sub v) =
          invariantsSubmodule ρ_Q (K v) := by
      ext x
      simp only [mem_invariantsSubmodule, MonoidHom.comp_apply]
      constructor
      · intro hx ⟨σ, hσ⟩
        rcases hσ with ⟨g, hgv, rfl⟩
        exact hx ⟨g, hgv⟩
      · intro hx ⟨g, hgv⟩
        exact hx ⟨QuotientGroup.mk' H g, ⟨g, hgv, rfl⟩⟩
    rw [hinv_eq]
    have hφ_diff : φ v - φ (v - 1) =
        (Nat.card ((F_G.G_sub v).comap H.subtype) : ℚ) / (Nat.card H : ℚ) := by
      have hv_eq : v = (v - 1) + 1 := by omega
      conv_lhs => rw [hv_eq]
      change herbrandPhi F_G H ((v - 1) + 1) - herbrandPhi F_G H (v - 1) = _
      rw [herbrandPhi_succ, add_sub_cancel_left, ← hv_eq]
    -- Cardinality factorizations: `|G_v| = |G_v ∩ H| * |K v|` and `|G| = |H| * |G ⧸ H|`
    have hcard_Gv :
        Nat.card (F_G.G_sub v) =
          Nat.card ((F_G.G_sub v).comap H.subtype) * Nat.card (K v) := by
      let ψ : F_G.G_sub v →* K v :=
        (QuotientGroup.mk' H).subgroupMap (F_G.G_sub v)
      have hψ_surj : Function.Surjective ψ := by
        rintro ⟨σ, ⟨g, hgv, rfl⟩⟩
        exact ⟨⟨g, hgv⟩, rfl⟩
      have hker_card :
          Nat.card (MonoidHom.ker ψ) = Nat.card ((F_G.G_sub v).comap H.subtype) := by
        refine Nat.card_congr
          { toFun := fun ⟨⟨g, hgv⟩, hker⟩ =>
              ⟨⟨g, by
                have h1 : QuotientGroup.mk' H g = 1 := congrArg Subtype.val hker
                exact (QuotientGroup.eq_one_iff g).mp h1⟩, hgv⟩
            invFun := fun ⟨⟨g, hgH⟩, hgv⟩ =>
              ⟨⟨g, hgv⟩, Subtype.ext ((QuotientGroup.eq_one_iff g).mpr hgH)⟩
            left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
            right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
      have h1 := Subgroup.card_mul_index (MonoidHom.ker ψ)
      have hquot_equiv : (F_G.G_sub v) ⧸ MonoidHom.ker ψ ≃* K v :=
        QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj
      have hidx : (MonoidHom.ker ψ).index = Nat.card (K v) := by
        rw [Subgroup.index_eq_card]
        exact Nat.card_congr hquot_equiv.toEquiv
      rw [hker_card, hidx] at h1
      exact h1.symm
    have hcard_G0 : Nat.card (F_G.G_sub 0) = Nat.card H * Nat.card (G ⧸ H) := by
      rw [hH.inertia_G, Nat.card_congr (Subgroup.topEquiv (G := G)).toEquiv]
      rw [← Subgroup.index_eq_card H]
      exact (Subgroup.card_mul_index H).symm
    rw [hφ_diff]
    dsimp only [f, Subgroup.subgroupOf] at hcard_Gv ⊢
    rw [hcard_Gv, hcard_G0]
    push_cast
    ring
  -- Check that the `j`-th term of `Sw(F_Q, ρ_Q)` is `f (F_Q.G_sub j)`
  have hQ_term : ∀ j ∈ Finset.Icc 1 m,
      ((Nat.card (F_Q.G_sub j) : ℚ) / (Nat.card (F_Q.G_sub 0) : ℚ)) *
        ((Module.finrank k V - Module.finrank k (invariantsSubmodule ρ_Q (F_Q.G_sub j)) : ℕ) : ℚ) =
      f (F_Q.G_sub j) := by
    intro j _
    dsimp [f]
    rw [hH.inertia_Q, Nat.card_congr (Subgroup.topEquiv (G := G ⧸ H)).toEquiv]
  rw [Finset.sum_congr rfl hG_term, Finset.sum_congr rfl hQ_term]
  -- Marginal sums of `overlap v j`
  have hmarg_j : ∀ v ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 m, overlap v j = φ v - φ (v - 1) := by
    intro v hv
    obtain ⟨hv1, hvn⟩ := Finset.mem_Icc.mp hv
    have h0le : 0 ≤ φ (v - 1) := hφ0 ▸ hφ_mono (Nat.zero_le _)
    have hle1 : φ (v - 1) ≤ φ v := hφ_mono (Nat.sub_le v 1)
    have hle2 : φ v ≤ (m : ℚ) := hφ_n ▸ hφ_mono hvn
    exact sum_intervalOverlap (fun j : ℕ => (j : ℚ)) (fun _ _ h => Nat.cast_le.mpr h)
      (by simp) m (φ (v - 1)) (φ v) h0le hle1 hle2
  have hmarg_v : ∀ j ∈ Finset.Icc 1 m, ∑ v ∈ Finset.Icc 1 n, overlap v j = 1 := by
    intro j hj
    obtain ⟨hj1, hjm⟩ := Finset.mem_Icc.mp hj
    have h0le : (0 : ℚ) ≤ ((j - 1 : ℕ) : ℚ) := by exact_mod_cast Nat.zero_le _
    have hle1 : ((j - 1 : ℕ) : ℚ) ≤ (j : ℚ) := by exact_mod_cast Nat.sub_le j 1
    have hle2 : (j : ℚ) ≤ φ n := hφ_n.symm ▸ (by exact_mod_cast hjm)
    have hsum := sum_intervalOverlap φ hφ_mono hφ0 n ((j - 1 : ℕ) : ℚ) (j : ℚ) h0le hle1 hle2
    have hsymm : ∀ v ∈ Finset.Icc 1 n,
        overlap v j = max 0 (min (j : ℚ) (φ v) - max ((j - 1 : ℕ) : ℚ) (φ (v - 1))) := by
      intro v _
      dsimp [overlap]
      rw [min_comm (φ v) (j : ℚ), max_comm (φ (v - 1)) ((j - 1 : ℕ) : ℚ)]
    rw [Finset.sum_congr rfl hsymm, hsum, Nat.cast_sub hj1, Nat.cast_one]
    ring
  calc
    ∑ v ∈ Finset.Icc 1 n, (φ v - φ (v - 1)) * f (K v)
      = ∑ v ∈ Finset.Icc 1 n, (∑ j ∈ Finset.Icc 1 m, overlap v j) * f (K v) := by
          refine Finset.sum_congr rfl fun v hv => by rw [hmarg_j v hv]
    _ = ∑ v ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 m, overlap v j * f (K v) := by
          refine Finset.sum_congr rfl fun v _ => Finset.sum_mul _ _ _
    _ = ∑ v ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 m, overlap v j * f (F_Q.G_sub j) := by
          refine Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun j hj => ?_
          by_cases h0 : overlap v j = 0
          · simp [h0]
          · rw [hoverlap_eq_sub v hv j hj h0]
    _ = ∑ j ∈ Finset.Icc 1 m, ∑ v ∈ Finset.Icc 1 n, overlap v j * f (F_Q.G_sub j) :=
          Finset.sum_comm
    _ = ∑ j ∈ Finset.Icc 1 m, (∑ v ∈ Finset.Icc 1 n, overlap v j) * f (F_Q.G_sub j) := by
          refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
    _ = ∑ j ∈ Finset.Icc 1 m, f (F_Q.G_sub j) := by
          refine Finset.sum_congr rfl fun j hj => by rw [hmarg_v j hj, one_mul]

/-- Alias for `swanConductor_inflate_eq`. -/
alias herbrand_swanConductor_quotient := swanConductor_inflate_eq

/-! ### Artin–Schreier Double Cover Example -/

/-- A quadratic Artin–Schreier quotient `Q = G ⧸ H` with `Q_0 = Q_1 = ⊤` and `Q_i = ⊥` for `i > 1`
gives Swan conductor `1` for every nontrivial character `χ_Q : Q →* kˣ`, and hence also for its
inflation to `G` under any Herbrand-compatible filtration `F_G`. -/
theorem swanConductor_inflate_artinSchreier {G : Type*} [Group G] [Fintype G] {p : ℕ}
    {H : Subgroup G} [H.Normal]
    {F_G : RamificationFiltration G p} {F_Q : RamificationFiltration (G ⧸ H) p}
    (hH : HerbrandCompatible H F_G F_Q)
    (hQ1 : F_Q.G_sub 1 = ⊤)
    (hQ2 : ∀ i > 1, F_Q.G_sub i = ⊥)
    {k : Type*} [Field k] (χ_Q : (G ⧸ H) →* kˣ) (hχ : χ_Q ≠ 1) :
    swanConductor F_G (oneDimRep (χ_Q.comp (QuotientGroup.mk' H))) = 1 := by
  have hcomp : oneDimRep (χ_Q.comp (QuotientGroup.mk' H)) =
      (oneDimRep χ_Q).comp (QuotientGroup.mk' H) := by
    ext g
    rfl
  rw [hcomp, swanConductor_inflate_eq hH (oneDimRep χ_Q)]
  rw [swanConductor_indep_of_bound F_Q (oneDimRep χ_Q) 1 hQ2]
  have hIcc : Finset.Icc 1 1 = {1} := by simp
  rw [hIcc, Finset.sum_singleton, hQ1, hH.inertia_Q]
  have hcard_ne : (Nat.card (⊤ : Subgroup (G ⧸ H)) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := (⊤ : Subgroup (G ⧸ H)))).ne'
  have hnt : ∃ σ ∈ (⊤ : Subgroup (G ⧸ H)), χ_Q σ ≠ 1 := by
    by_contra hall
    push Not at hall
    apply hχ
    exact MonoidHom.ext fun σ => hall σ trivial
  rw [div_self hcard_ne, one_mul, invariantsSubmodule_oneDimRep_eq_bot_of_nontrivial hnt,
    finrank_bot, Module.finrank_self, Nat.sub_zero, Nat.cast_one]

/-- The standard Artin–Schreier filtration on `Q = Multiplicative (ZMod 2)` with
`Q_0 = Q_1 = ⊤` and `Q_i = ⊥` for `i ≥ 2` (`i_Q(1) = 2`). -/
def artinSchreierFiltration : RamificationFiltration (Multiplicative (ZMod 2)) 2 where
  G_sub i := if i ≤ 1 then (⊤ : Subgroup (Multiplicative (ZMod 2))) else ⊥
  antitone := by
    intro a b hab
    dsimp only
    split_ifs with hb ha ha
    · exact le_rfl
    · omega
    · exact bot_le
    · exact le_rfl
  bound := 1
  vanish i hi := by simp [show ¬ i ≤ 1 by omega]
  wild_pGroup := by
    rw [isPGroup_iff_card_dvd_pow]
    refine ⟨1, ?_⟩
    simp only [le_refl, ↓reduceIte, pow_one]
    have hcard : Nat.card (⊤ : Subgroup (Multiplicative (ZMod 2))) = 2 := by
      rw [Nat.card_congr (Subgroup.topEquiv (G := Multiplicative (ZMod 2))).toEquiv,
        Nat.card_eq_fintype_card]
      exact ZMod.card 2
    rw [hcard]

lemma swanConductor_artinSchreierFiltration {k : Type*} [Field k]
    (χ : Multiplicative (ZMod 2) →* kˣ) (hχ : χ ≠ 1) :
    swanConductor artinSchreierFiltration (oneDimRep χ) = 1 := by
  unfold swanConductor
  have hIcc : Finset.Icc 1 artinSchreierFiltration.bound = {1} := by
    simp [artinSchreierFiltration]
  rw [hIcc, Finset.sum_singleton]
  have h0 : artinSchreierFiltration.G_sub 0 = ⊤ := by simp [artinSchreierFiltration]
  have h1 : artinSchreierFiltration.G_sub 1 = ⊤ := by simp [artinSchreierFiltration]
  rw [h0, h1]
  have hcard_ne : (Nat.card (⊤ : Subgroup (Multiplicative (ZMod 2))) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := (⊤ : Subgroup (Multiplicative (ZMod 2))))).ne'
  have hnt : ∃ σ ∈ (⊤ : Subgroup (Multiplicative (ZMod 2))), χ σ ≠ 1 := by
    by_contra hall
    push Not at hall
    apply hχ
    exact MonoidHom.ext fun σ => hall σ trivial
  rw [div_self hcard_ne, one_mul, invariantsSubmodule_oneDimRep_eq_bot_of_nontrivial hnt,
    finrank_bot, Module.finrank_self, Nat.sub_zero, Nat.cast_one]

/-! ### Direct DVR Herbrand Identity (Serre, *Local Fields*, Ch. IV, Prop. 3) -/

section DirectDVRHerbrand

private lemma addVal_neg {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    (x : A) :
    IsDiscreteValuationRing.addVal A (-x) = IsDiscreteValuationRing.addVal A x := by
  have h : -x = ((-1 : Aˣ) : A) * x := by simp
  rw [h, IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_eq_zero_of_unit,
    zero_add]

private lemma addVal_add_eq_left_of_lt {A : Type*} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] {x y : A}
    (hlt : IsDiscreteValuationRing.addVal A x < IsDiscreteValuationRing.addVal A y) :
    IsDiscreteValuationRing.addVal A (x + y) = IsDiscreteValuationRing.addVal A x := by
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    have h1 : x = (x + y) + (-y) := by abel
    have h2 := IsDiscreteValuationRing.addVal_add (R := A) (a := x + y) (b := -y)
    rw [← h1, addVal_neg] at h2
    have hlt_min : IsDiscreteValuationRing.addVal A x <
        min (IsDiscreteValuationRing.addVal A (x + y)) (IsDiscreteValuationRing.addVal A y) :=
      lt_min hgt hlt
    exact (not_le_of_gt hlt_min) h2
  · calc
      IsDiscreteValuationRing.addVal A x =
          min (IsDiscreteValuationRing.addVal A x) (IsDiscreteValuationRing.addVal A y) :=
        (min_eq_left hlt.le).symm
      _ ≤ IsDiscreteValuationRing.addVal A (x + y) := IsDiscreteValuationRing.addVal_add

private lemma addVal_sum_ge_of_forall_ge {A ι : Type*} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] (s : Finset ι) (f : ι → A) (m : ℕ∞)
    (h : ∀ i ∈ s, m ≤ IsDiscreteValuationRing.addVal A (f i)) :
    m ≤ IsDiscreteValuationRing.addVal A (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have ha' := h a (Finset.mem_insert_self a s)
    have hs' := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact (le_min ha' hs').trans IsDiscreteValuationRing.addVal_add

private lemma addVal_prod {A ι : Type*} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] (s : Finset ι) (f : ι → A) :
    IsDiscreteValuationRing.addVal A (∏ i ∈ s, f i) =
      ∑ i ∈ s, IsDiscreteValuationRing.addVal A (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, IsDiscreteValuationRing.addVal_mul, ih]

/-- **Direct DVR Herbrand Identity** (Serre, *Local Fields*, Ch. IV, Prop. 3):
Let `A` be a discrete valuation ring with uniformizer `π_L`, `G` a finite group acting on `A` by
ring automorphisms, `H ≤ G`, and let `f(X) = ∏_{h ∈ H} (X - h • π_L) ∈ A[X]` be the norm
polynomial with constant term `c₀ = f.coeff 0`.
If `g : G` satisfies `g • c₀ ≠ c₀` and `v_L(g • c₀ - c₀) ≤ v_L(g • f.coeff i - f.coeff i)` for all
`1 ≤ i < |H|`, then
`v_L(g • c₀ - c₀) = ∑_{h ∈ H} v_L((g * h) • π_L - π_L)`. -/
theorem dvr_herbrand_addVal_identity
    {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    {G : Type*} [Group G] [Finite G] [MulSemiringAction G A]
    (H : Subgroup G) [Fintype H]
    (π_L : A) (hπ : Irreducible π_L)
    (g : G)
    (hg_ne : g • (∏ h : H, (Polynomial.X - Polynomial.C ((h : G) • π_L))).coeff 0 ≠
      (∏ h : H, (Polynomial.X - Polynomial.C ((h : G) • π_L))).coeff 0)
    (hdom : ∀ i, 1 ≤ i → i < Nat.card H →
      IsDiscreteValuationRing.addVal A
          (g • (∏ h : H, (Polynomial.X - Polynomial.C ((h : G) • π_L))).coeff 0 -
            (∏ h : H, (Polynomial.X - Polynomial.C ((h : G) • π_L))).coeff 0) ≤
        IsDiscreteValuationRing.addVal A
          (g • (∏ h : H, (Polynomial.X - Polynomial.C ((h : G) • π_L))).coeff i -
            (∏ h : H, (Polynomial.X - Polynomial.C ((h : G) • π_L))).coeff i)) :
    IsDiscreteValuationRing.addVal A
        (g • (∏ h : H, (Polynomial.X - Polynomial.C ((h : G) • π_L))).coeff 0 -
          (∏ h : H, (Polynomial.X - Polynomial.C ((h : G) • π_L))).coeff 0) =
      ∑ h : H, IsDiscreteValuationRing.addVal A ((g * (h : G)) • π_L - π_L) := by
  let v := IsDiscreteValuationRing.addVal A
  let f : Polynomial A := ∏ h : H, (Polynomial.X - Polynomial.C ((h : G) • π_L))
  let φ_g : A →+* A := (MulSemiringAction.toRingAut G A g).toRingHom
  have hφ_apply : ∀ a : A, φ_g a = g • a := fun _ => rfl
  let e : ℕ := Nat.card H
  have he_card : Fintype.card H = e := (Nat.card_eq_fintype_card (α := H)).symm
  have hmonic : f.Monic := Polynomial.monic_prod_of_monic _ _ fun h _ => Polynomial.monic_X_sub_C _
  have hdeg : f.natDegree = e := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun h _ => Polynomial.monic_X_sub_C _)]
    simp [he_card]
  have hcoeff_e : f.coeff e = 1 := by
    rw [← hdeg]
    exact hmonic.leadingCoeff
  have heval_zero : f.eval π_L = 0 := by
    rw [Polynomial.eval_prod]
    refine Finset.prod_eq_zero (i := (1 : H)) (Finset.mem_univ _) ?_
    simp
  -- Compute `(f.map φ_g).eval π_L` in two ways:
  -- Way 1: product over `h : H`
  have hprod_eval : (f.map φ_g).eval π_L = ∏ h : H, (π_L - (g * (h : G)) • π_L) := by
    rw [Polynomial.map_prod, Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun h _ => ?_
    simp [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hφ_apply, mul_smul]
  -- Way 2: coefficient expansion of `(f.map φ_g - f).eval π_L`
  have hdiff_deg : (f.map φ_g - f).natDegree ≤ e := by
    calc
      (f.map φ_g - f).natDegree ≤ max (f.map φ_g).natDegree f.natDegree :=
        Polynomial.natDegree_sub_le _ _
      _ ≤ max f.natDegree f.natDegree := max_le_max (Polynomial.natDegree_map_le) le_rfl
      _ = e := by rw [max_self, hdeg]
  have hdiff_eval : (f.map φ_g).eval π_L =
      (g • f.coeff 0 - f.coeff 0) +
        ∑ i ∈ Finset.Ico 1 e, (g • f.coeff i - f.coeff i) * π_L ^ i := by
    have h1 : (f.map φ_g).eval π_L = (f.map φ_g - f).eval π_L := by
      rw [Polynomial.eval_sub, heval_zero, sub_zero]
    rw [h1, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdiff_deg)]
    rw [Finset.sum_range_succ]
    have htop_zero : (f.map φ_g - f).coeff e = 0 := by
      rw [Polynomial.coeff_sub, Polynomial.coeff_map, hcoeff_e, map_one, sub_self]
    rw [htop_zero, zero_mul, add_zero]
    have he_pos : 0 < e := Nat.card_pos
    have hrange : Finset.range e = insert 0 (Finset.Ico 1 e) := by
      ext i
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    have h0not : (0 : ℕ) ∉ Finset.Ico 1 e := by simp
    rw [hrange, Finset.sum_insert h0not, pow_zero, mul_one]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_map, hφ_apply]
  -- Valuation of the constant term is finite (`< ⊤`)
  have hv0_ne_top : v (g • f.coeff 0 - f.coeff 0) ≠ ⊤ := by
    rw [ne_eq, IsDiscreteValuationRing.addVal_eq_top_iff, sub_eq_zero]
    exact hg_ne
  obtain ⟨m₀, hm₀⟩ := ENat.ne_top_iff_exists.mp hv0_ne_top
  -- Every higher term `1 ≤ i < e` has valuation `≥ m₀ + 1`
  have htail_ge : (m₀ + 1 : ℕ∞) ≤
      v (∑ i ∈ Finset.Ico 1 e, (g • f.coeff i - f.coeff i) * π_L ^ i) := by
    refine addVal_sum_ge_of_forall_ge _ _ (m₀ + 1) fun i hi => ?_
    obtain ⟨hi1, hie⟩ := Finset.mem_Ico.mp hi
    rw [IsDiscreteValuationRing.addVal_mul, hπ.addVal_pow]
    have hle_i : (m₀ : ℕ∞) ≤ v (g • f.coeff i - f.coeff i) := hm₀ ▸ hdom i hi1 hie
    have hi1_enat : (1 : ℕ∞) ≤ (i : ℕ∞) := by exact_mod_cast hi1
    exact add_le_add hle_i hi1_enat
  have hlt_tail : v (g • f.coeff 0 - f.coeff 0) <
      v (∑ i ∈ Finset.Ico 1 e, (g • f.coeff i - f.coeff i) * π_L ^ i) := by
    rw [← hm₀]
    have hlt_succ : (m₀ : ℕ∞) < (m₀ : ℕ∞) + 1 := by
      exact_mod_cast Nat.lt_succ_self m₀
    exact hlt_succ.trans_le htail_ge
  -- Combine both valuations of `(f.map φ_g).eval π_L`
  have hv_lhs : v ((f.map φ_g).eval π_L) = v (g • f.coeff 0 - f.coeff 0) := by
    rw [hdiff_eval]
    exact addVal_add_eq_left_of_lt hlt_tail
  have hv_rhs : v ((f.map φ_g).eval π_L) = ∑ h : H, v ((g * (h : G)) • π_L - π_L) := by
    rw [hprod_eval, addVal_prod]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← addVal_neg, neg_sub]
  exact hv_lhs.symm.trans hv_rhs

/-- **Ramification-Index Form of Serre's DVR Herbrand Identity**:
In the setting of `dvr_herbrand_addVal_identity`, if `A'` is a sub-DVR embedded via `ι : A' →+* A`
with ramification index `e = |H|` (`v_L(ι x) = e * v_{K'}(x)`) and `f.coeff 0 = ι π'` with
`σ : A' →+* A'` satisfying `ι (σ x) = g • ι x`, then
`|H| * v_{K'}(σ π' - π') = ∑_{h ∈ H} v_L((g * h) • π_L - π_L)`. -/
theorem dvr_herbrand_ramification_identity
    {A' A : Type*}
    [CommRing A'] [IsDomain A'] [IsDiscreteValuationRing A']
    [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    {G : Type*} [Group G] [Finite G] [MulSemiringAction G A]
    (H : Subgroup G) [Fintype H]
    (ι : A' →+* A)
    (he_ram : ∀ x : A',
      IsDiscreteValuationRing.addVal A (ι x) =
        (Nat.card H : ℕ∞) * IsDiscreteValuationRing.addVal A' x)
    (π_L : A) (hπ : Irreducible π_L)
    (π' : A')
    (hπ'_eq : (∏ h : H, (Polynomial.X - Polynomial.C ((h : G) • π_L))).coeff 0 = ι π')
    (g : G) (σ : A' →+* A')
    (hcompat : ∀ x : A', g • ι x = ι (σ x))
    (hσ_ne : σ π' ≠ π')
    (hι_inj : Function.Injective ι)
    (hdom : ∀ i, 1 ≤ i → i < Nat.card H →
      ∃ c_i : A',
        (∏ h : H, (Polynomial.X - Polynomial.C ((h : G) • π_L))).coeff i = ι c_i ∧
          IsDiscreteValuationRing.addVal A' (σ π' - π') ≤
            IsDiscreteValuationRing.addVal A' (σ c_i - c_i)) :
    (Nat.card H : ℕ∞) * IsDiscreteValuationRing.addVal A' (σ π' - π') =
      ∑ h : H, IsDiscreteValuationRing.addVal A ((g * (h : G)) • π_L - π_L) := by
  have hg_ne : g • (∏ h : H, (Polynomial.X - Polynomial.C ((h : G) • π_L))).coeff 0 ≠
      (∏ h : H, (Polynomial.X - Polynomial.C ((h : G) • π_L))).coeff 0 := by
    rw [hπ'_eq, hcompat]
    intro heq
    exact hσ_ne (hι_inj heq)
  have hdomA : ∀ i, 1 ≤ i → i < Nat.card H →
      IsDiscreteValuationRing.addVal A
          (g • (∏ h : H, (Polynomial.X - Polynomial.C ((h : G) • π_L))).coeff 0 -
            (∏ h : H, (Polynomial.X - Polynomial.C ((h : G) • π_L))).coeff 0) ≤
        IsDiscreteValuationRing.addVal A
          (g • (∏ h : H, (Polynomial.X - Polynomial.C ((h : G) • π_L))).coeff i -
            (∏ h : H, (Polynomial.X - Polynomial.C ((h : G) • π_L))).coeff i) := by
    intro i hi1 hie
    obtain ⟨c_i, hci_eq, hci_le⟩ := hdom i hi1 hie
    rw [hπ'_eq, hci_eq, hcompat, hcompat, ← map_sub, ← map_sub, he_ram, he_ram]
    exact mul_le_mul_right hci_le _
  have hid := dvr_herbrand_addVal_identity H π_L hπ g hg_ne hdomA
  rw [hπ'_eq, hcompat, ← map_sub, he_ram] at hid
  exact hid

end DirectDVRHerbrand

end HerbrandQuotient

end ChowlaAndTwinPrimeOverFqT.Swan
