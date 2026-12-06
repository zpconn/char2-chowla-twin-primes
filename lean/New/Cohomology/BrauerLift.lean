import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Algebra.Module.SpanRankOperations
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RepresentationTheory.Character
import Mathlib.RepresentationTheory.Induced
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RepresentationTheory.Semisimple
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.IsAdjoinRoot
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# Modular Brauer Induction and Lifting Theorem

This file proves the Modular Brauer Induction / Lifting Theorem for representations of a finite
group `G` over fields of positive characteristic `ℓ`, using pure Mathlib:

* **§0 (`ofOneDim`, `IndFun`, `indFun`, `inducedChar`)**: A concrete function-space model of induced
  representations `Ind_H^G(ρ)` over any commutative ring `R`, canonically equivalent to
  `Representation.ind H.subtype ρ` for finite `G`, together with base change, exactness,
  Frobenius reciprocity (projection formula), transitivity, inflation compatibility, and the
  induced character formula.
* **§1 (`K0Rep`, `k0_reduction_eq_of_frac_iso`)**: The Grothendieck group `K0Rep k G` of
  finite-dimensional `k[G]`-modules (universe-polymorphic via standard coordinates `Fin n → k`),
  its universal property for additive invariants, and the **Brauer–Nesbitt lattice reduction lemma**
  over any discrete valuation ring `R`.
* **§2 (`brauer_trivial_char_eq_sum_ind_elementary`)**: Brauer's induction theorem for the trivial
  character `1_G` over any field `K` of characteristic `0` containing a primitive `|G|`-th root of
  unity (Serre Ch. 10, §10.5), together with character-uniqueness over characteristic-0 fields.
* **§3 (`trivial_action_of_normal_pGroup_on_simple`, `nilpotent_simple_is_induced_oneDim`,
  `k0_eq_sum_ind_oneDim_lift`, `exists_dvr_with_roots_of_unity`,
  `k0_eq_sum_ind_oneDim_lift_of_isAlgClosed`)**: Triviality of normal `ℓ`-groups on simple
  characteristic-`ℓ` modules, Blichfeldt's monomial theorem for finite nilpotent groups, and the
  full Modular Brauer Lifting Theorem lifting every class `[V] ∈ K0Rep k₀ G` to a `ℤ`-linear
  combination of induced 1-dimensional characters lifted to `Rˣ`.
-/

set_option autoImplicit false

namespace ChowlaAndTwinPrimeOverFqT.Brauer

open scoped TensorProduct Pointwise BigOperators
open Representation

/-! ## §0. Base Change, One-Dimensional Characters, and Concrete Induced Representations -/

section PiRep

variable {R G : Type*} [CommRing R] [Monoid G]

/-- Finite product representation on `∀ i, V i`. -/
def repPi {ι : Type*} {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    (ρ : ∀ i, Representation R G (V i)) : Representation R G (∀ i, V i) where
  toFun g := LinearMap.pi fun i => (ρ i g).comp (LinearMap.proj i)
  map_one' := by ext f i; simp
  map_mul' g₁ g₂ := by ext f i; simp

@[simp]
lemma repPi_apply {ι : Type*} {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    (ρ : ∀ i, Representation R G (V i)) (g : G) (f : ∀ i, V i) (i : ι) :
    repPi ρ g f i = ρ i g (f i) := rfl

end PiRep

section BaseChange

variable {R S G M N : Type*} [CommRing R] [CommRing S] [Algebra R S] [Monoid G]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Base change of an `R`-linear representation `ρ : Representation R G M` to `S ⊗[R] M`. -/
noncomputable def repBaseChange (S : Type*) [CommRing S] [Algebra R S]
    (ρ : Representation R G M) : Representation S G (S ⊗[R] M) where
  toFun g := (ρ g).baseChange S
  map_one' := by
    ext m
    simp
  map_mul' g₁ g₂ := by
    ext m
    simp [LinearMap.baseChange_mul]

@[simp]
lemma repBaseChange_apply_tmul (ρ : Representation R G M) (g : G) (s : S) (m : M) :
    repBaseChange S ρ g (s ⊗ₜ[R] m) = s ⊗ₜ[R] (ρ g m) := rfl

/-- Base change of an intertwining map. -/
noncomputable def repBaseChangeMap {ρ : Representation R G M} {σ : Representation R G N}
    (f : IntertwiningMap ρ σ) : IntertwiningMap (repBaseChange S ρ) (repBaseChange S σ) where
  toLinearMap := f.toLinearMap.baseChange S
  isIntertwining' g := by
    ext m
    have h := congrArg (fun l => l m) (f.isIntertwining' g)
    simp only [LinearMap.comp_apply, IntertwiningMap.coe_toLinearMap] at h ⊢
    simp [h]

/-- Base change of a representation equivalence. -/
noncomputable def repBaseChangeEquiv {ρ : Representation R G M} {σ : Representation R G N}
    (e : ρ.Equiv σ) : (repBaseChange S ρ).Equiv (repBaseChange S σ) :=
  Representation.Equiv.mk (e.toLinearEquiv.baseChange R S M N) fun g => by
    ext m
    have h := congrArg (fun l => l m) (e.toIntertwiningMap.isIntertwining' g)
    simp only [LinearMap.comp_apply, IntertwiningMap.coe_toLinearMap] at h ⊢
    change (1 : S) ⊗ₜ[R] e (ρ g m) = (1 : S) ⊗ₜ[R] σ g (e m)
    exact congrArg (fun x => (1 : S) ⊗ₜ[R] x) h

/-- Base change of the trivial representation on `R` is equivalent to the trivial representation
on `S`. -/
noncomputable def repBaseChangeTrivialEquiv :
    (repBaseChange S (Representation.trivial R G R)).Equiv (Representation.trivial S G S) :=
  Representation.Equiv.mk (Algebra.TensorProduct.rid R S S).toLinearEquiv fun g => by
    ext
    simp

/-- Base change preserves binary products of representations. -/
noncomputable def repBaseChangeProdEquiv (ρ : Representation R G M) (σ : Representation R G N) :
    (repBaseChange S (ρ.prod σ)).Equiv ((repBaseChange S ρ).prod (repBaseChange S σ)) := by
  let fwd : S ⊗[R] (M × N) →ₗ[S] (S ⊗[R] M) × (S ⊗[R] N) :=
    LinearMap.prod ((LinearMap.fst R M N).baseChange S) ((LinearMap.snd R M N).baseChange S)
  let inv : (S ⊗[R] M) × (S ⊗[R] N) →ₗ[S] S ⊗[R] (M × N) :=
    ((LinearMap.inl R M N).baseChange S).coprod ((LinearMap.inr R M N).baseChange S)
  have hlr : fwd.comp inv = LinearMap.id := by
    ext x <;> simp [fwd, inv]
  have hrl : inv.comp fwd = LinearMap.id := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    induction x using TensorProduct.inductionOn with
    | tmul s p =>
      rcases p with ⟨m, n⟩
      simp [fwd, inv, ← TensorProduct.tmul_add]
    | add x y hx hy => simp [map_add, hx, hy]
  refine Representation.Equiv.mk (LinearEquiv.ofLinearMap fwd inv hlr hrl) fun g => ?_
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  induction x using TensorProduct.inductionOn with
  | tmul s p =>
    rcases p with ⟨m, n⟩
    ext <;> simp [fwd]
  | add x y hx hy => simp [map_add, hx, hy]

/-- Helper linear equivalence `S ⊗[R] (∀ i, V i) ≃ₗ[S] (∀ i, S ⊗[R] V i)` for finite `ι`. -/
noncomputable def tensorPiLinearEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : ι → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)] :
    S ⊗[R] (∀ i, V i) ≃ₗ[S] (∀ i, S ⊗[R] V i) := by
  let fwd : S ⊗[R] (∀ i, V i) →ₗ[S] (∀ i, S ⊗[R] V i) :=
    LinearMap.pi fun i => (LinearMap.proj (R := R) i).baseChange S
  let inv : (∀ i, S ⊗[R] V i) →ₗ[S] S ⊗[R] (∀ i, V i) :=
    ∑ i : ι, ((LinearMap.single R V i).baseChange S).comp (LinearMap.proj i)
  have hrl : inv.comp fwd = LinearMap.id := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    induction x using TensorProduct.inductionOn with
    | tmul s f =>
      simp only [fwd, inv, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.pi_apply,
        LinearMap.proj_apply, LinearMap.baseChange_tmul]
      rw [← TensorProduct.tmul_sum]
      congr 1
      ext j
      simp
    | add x y hx hy => simp [map_add, hx, hy]
  have hlr : fwd.comp inv = LinearMap.id := by
    apply LinearMap.ext
    intro ψ
    ext j
    simp only [LinearMap.comp_apply, LinearMap.id_apply, fwd, inv, LinearMap.sum_apply,
      LinearMap.pi_apply, LinearMap.proj_apply, map_sum]
    rw [Finset.sum_eq_single j]
    · induction ψ j using TensorProduct.inductionOn with
      | tmul s v => simp
      | add x y hx hy => simp [map_add, hx, hy]
    · intro i _ hij
      induction ψ i using TensorProduct.inductionOn with
      | tmul s v => simp [Pi.single_eq_of_ne (Ne.symm hij)]
      | add x y hx hy => simp [map_add, hx, hy]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  exact LinearEquiv.ofLinearMap fwd inv hlr hrl

@[simp]
lemma tensorPiLinearEquiv_tmul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : ι → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    (s : S) (f : ∀ i, V i) (i : ι) :
    tensorPiLinearEquiv (R := R) (S := S) V (s ⊗ₜ[R] f) i = s ⊗ₜ[R] f i := rfl

/-- Base change of a finite indexed product of representations. -/
noncomputable def repBaseChangePiEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    (ρ : ∀ i, Representation R G (V i)) :
    (repBaseChange S (repPi ρ)).Equiv (repPi fun i => repBaseChange S (ρ i)) :=
  Representation.Equiv.mk (tensorPiLinearEquiv (R := R) (S := S) V) fun g => by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    induction x using TensorProduct.inductionOn with
    | tmul s f =>
      ext i
      rfl
    | add x y hx hy => simp [map_add, hx, hy]

end BaseChange

section OneDim

variable (R : Type*) [CommRing R] {H : Type*} [Monoid H]

/-- The 1-dimensional `R`-linear representation of `H` attached to a character `χ : H →* Rˣ`. -/
def ofOneDim (χ : H →* Rˣ) : Representation R H R where
  toFun h := (χ h : R) • LinearMap.id
  map_one' := by ext; simp
  map_mul' h₁ h₂ := by ext; simp [mul_comm]

@[simp]
lemma ofOneDim_apply (χ : H →* Rˣ) (h : H) (r : R) :
    ofOneDim R χ h r = (χ h : R) * r := rfl

/-- Base change of a 1-dimensional character representation along an algebra map. -/
noncomputable def repBaseChangeOfOneDimEquiv {R S H : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Monoid H] (χ : H →* Rˣ) :
    (repBaseChange S (ofOneDim R χ)).Equiv
      (ofOneDim S ((Units.map (algebraMap R S).toMonoidHom).comp χ)) :=
  Representation.Equiv.mk (Algebra.TensorProduct.rid R S S).toLinearEquiv fun h => by
    ext
    simp [Algebra.smul_def, mul_comm]

lemma character_ofOneDim {K H : Type*} [Field K] [Monoid H] (χ : H →* Kˣ) (h : H) :
    (ofOneDim K χ).character h = (χ h : K) := by
  simp [Representation.character, ofOneDim]

end OneDim

section IndFun

variable {R G V W : Type*} [CommRing R] [Group G] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

/-- Concrete function-space carrier of the induced representation `Ind_H^G(ρ)`:
functions `f : G → V` satisfying `f (g * h) = ρ h⁻¹ (f g)` for all `g : G` and `h : H`. -/
def IndFun (H : Subgroup G) (ρ : Representation R H V) : Submodule R (G → V) where
  carrier := { f : G → V | ∀ (g : G) (h : H), f (g * h) = ρ h⁻¹ (f g) }
  add_mem' {f₁ f₂} hf₁ hf₂ g h := by simp [hf₁ g h, hf₂ g h]
  zero_mem' g h := by simp
  smul_mem' r {f} hf g h := by simp [hf g h]

@[simp]
lemma mem_IndFun {H : Subgroup G} {ρ : Representation R H V} {f : G → V} :
    f ∈ IndFun H ρ ↔ ∀ (g : G) (h : H), f (g * h) = ρ h⁻¹ (f g) := Iff.rfl

/-- Concrete induced representation `Ind_H^G(ρ)` on `IndFun H ρ`, acting by
`(g₀ • f)(g) = f (g₀⁻¹ * g)`. -/
def indFun (H : Subgroup G) (ρ : Representation R H V) : Representation R G (IndFun H ρ) where
  toFun g₀ :=
    { toFun := fun f =>
        ⟨fun g => f.1 (g₀⁻¹ * g), fun g h => by
          simpa [mul_assoc] using f.2 (g₀⁻¹ * g) h⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by ext f g; simp
  map_mul' g₁ g₂ := by ext f g; simp [mul_assoc]

@[simp]
lemma indFun_apply_val (H : Subgroup G) (ρ : Representation R H V)
    (g₀ : G) (f : IndFun H ρ) (g : G) :
    (indFun H ρ g₀ f).1 g = f.1 (g₀⁻¹ * g) := rfl

/-- Picking left-coset representatives `Quotient.out : G ⧸ H → G` gives an `R`-linear equivalence
`IndFun H ρ ≃ₗ[R] (G ⧸ H → V)`. -/
noncomputable def indFunLinearEquiv (H : Subgroup G) (ρ : Representation R H V) :
    IndFun H ρ ≃ₗ[R] (G ⧸ H → V) where
  toFun f q := f.1 (Quotient.out q)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun φ :=
    ⟨fun g =>
      let q : G ⧸ H := (g : G ⧸ H)
      have hmem : (Quotient.out q)⁻¹ * g ∈ H := by
        rw [← QuotientGroup.eq]
        exact Quotient.out_eq q
      ρ ⟨(Quotient.out q)⁻¹ * g, hmem⟩⁻¹ (φ q),
    fun g h => by
      have hq : ((g * (h : G) : G) : G ⧸ H) = (g : G ⧸ H) := by
        rw [QuotientGroup.eq]
        simp
      simp only [hq]
      have h1 : (Quotient.out (g : G ⧸ H))⁻¹ * (g * h) ∈ H := by
        rw [← QuotientGroup.eq]
        exact (Quotient.out_eq (g : G ⧸ H)).trans hq.symm
      have h2 : (Quotient.out (g : G ⧸ H))⁻¹ * g ∈ H := by
        rw [← QuotientGroup.eq]
        exact Quotient.out_eq (g : G ⧸ H)
      have heq : (⟨(Quotient.out (g : G ⧸ H))⁻¹ * (g * h), h1⟩ : H) =
          ⟨(Quotient.out (g : G ⧸ H))⁻¹ * g, h2⟩ * h := by
        ext; simp [mul_assoc]
      rw [heq, mul_inv_rev, map_mul]
      rfl⟩
  left_inv f := by
    ext g
    simp only
    have hmem : (Quotient.out (g : G ⧸ H))⁻¹ * g ∈ H := by
      rw [← QuotientGroup.eq]
      exact Quotient.out_eq (g : G ⧸ H)
    have hf := f.2 (Quotient.out (g : G ⧸ H)) ⟨(Quotient.out (g : G ⧸ H))⁻¹ * g, hmem⟩
    simpa [mul_inv_cancel_left] using hf.symm
  right_inv φ := by
    ext q
    simp only [Quotient.out_eq]
    have h1 : (⟨(Quotient.out q)⁻¹ * Quotient.out q, by simp⟩ : H) = 1 := by
      ext; simp
    rw [h1, inv_one, map_one]
    rfl

instance instModuleFiniteIndFun [Finite G] (H : Subgroup G) (ρ : Representation R H V)
    [Module.Finite R V] : Module.Finite R (IndFun H ρ) :=
  Module.Finite.equiv (indFunLinearEquiv H ρ).symm

instance instModuleFreeIndFun [Finite G] (H : Subgroup G) (ρ : Representation R H V)
    [Module.Free R V] : Module.Free R (IndFun H ρ) :=
  Module.Free.of_equiv (indFunLinearEquiv H ρ).symm

/-- Functoriality of `indFun` on intertwining maps. -/
def indFunMap {H : Subgroup G} {ρ : Representation R H V} {σ : Representation R H W}
    (f : IntertwiningMap ρ σ) : IntertwiningMap (indFun H ρ) (indFun H σ) where
  toLinearMap :=
    { toFun := fun φ =>
        ⟨fun g => f (φ.1 g), fun g h => by
          change f (φ.1 (g * h)) = σ h⁻¹ (f (φ.1 g))
          rw [φ.2 g h]
          exact congrArg (fun l => l (φ.1 g)) (f.isIntertwining' h⁻¹)⟩
      map_add' := fun _ _ => by ext g; exact map_add f _ _
      map_smul' := fun r _ => by ext g; exact map_smul f r _ }
  isIntertwining' g₀ := by ext φ g; rfl

@[simp]
lemma indFunMap_apply_val {H : Subgroup G} {ρ : Representation R H V} {σ : Representation R H W}
    (f : IntertwiningMap ρ σ) (φ : IndFun H ρ) (g : G) :
    (indFunMap f φ).1 g = f (φ.1 g) := rfl

/-- Functoriality of `indFun` on representation equivalences. -/
def indFunEquiv {H : Subgroup G} {ρ : Representation R H V} {σ : Representation R H W}
    (e : ρ.Equiv σ) : (indFun H ρ).Equiv (indFun H σ) :=
  Representation.Equiv.mk
    (LinearEquiv.ofLinearMap
      (indFunMap e.toIntertwiningMap).toLinearMap
      (indFunMap e.symm.toIntertwiningMap).toLinearMap
      (by ext φ g; exact e.toLinearEquiv.right_inv (φ.1 g))
      (by ext φ g; exact e.toLinearEquiv.left_inv (φ.1 g)))
    (indFunMap e.toIntertwiningMap).isIntertwining'

/-- `indFun H` preserves injectivity. -/
lemma indFunMap_injective {H : Subgroup G} {ρ : Representation R H V} {σ : Representation R H W}
    {f : IntertwiningMap ρ σ} (hf : Function.Injective f) :
    Function.Injective (indFunMap f) := by
  intro φ₁ φ₂ h
  ext g
  exact hf (congrArg (fun ψ : IndFun H σ => ψ.1 g) h)

/-- `indFun H` preserves surjectivity. -/
lemma indFunMap_surjective {H : Subgroup G} {ρ : Representation R H V} {σ : Representation R H W}
    {f : IntertwiningMap ρ σ} (hf : Function.Surjective f) :
    Function.Surjective (indFunMap f) := by
  intro ψ
  choose pre hpre using fun q : G ⧸ H => hf (ψ.1 (Quotient.out q))
  refine ⟨(indFunLinearEquiv H ρ).symm pre, ?_⟩
  apply (indFunLinearEquiv H σ).injective
  ext q
  change f (((indFunLinearEquiv H ρ).symm pre).1 (Quotient.out q)) = ψ.1 (Quotient.out q)
  have h0 : ((indFunLinearEquiv H ρ).symm pre).1 (Quotient.out q) = pre q := by
    have := (indFunLinearEquiv H ρ).apply_symm_apply pre
    exact congrFun this q
  rw [h0, hpre q]

/-- `indFun H` preserves exactness (`range f = ker g`). -/
lemma indFunMap_exact {H : Subgroup G} {U : Type*} [AddCommGroup U] [Module R U]
    {ρ : Representation R H U} {σ : Representation R H V} {τ : Representation R H W}
    {f : IntertwiningMap ρ σ} {g : IntertwiningMap σ τ}
    (hex : LinearMap.range f.toLinearMap = LinearMap.ker g.toLinearMap) :
    LinearMap.range (indFunMap f).toLinearMap = LinearMap.ker (indFunMap g).toLinearMap := by
  ext φ
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨ψ, rfl⟩
    ext x
    change g (f (ψ.1 x)) = 0
    have : f (ψ.1 x) ∈ LinearMap.ker g.toLinearMap := hex ▸ ⟨ψ.1 x, rfl⟩
    exact this
  · intro hφ
    have hmem : ∀ q : G ⧸ H, φ.1 (Quotient.out q) ∈ LinearMap.range f.toLinearMap := fun q => by
      rw [hex]
      exact congrArg (fun ψ : IndFun H τ => ψ.1 (Quotient.out q)) hφ
    choose pre hpre using hmem
    refine ⟨(indFunLinearEquiv H ρ).symm pre, ?_⟩
    apply (indFunLinearEquiv H σ).injective
    ext q
    change f (((indFunLinearEquiv H ρ).symm pre).1 (Quotient.out q)) = φ.1 (Quotient.out q)
    have h0 : ((indFunLinearEquiv H ρ).symm pre).1 (Quotient.out q) = pre q :=
      congrFun ((indFunLinearEquiv H ρ).apply_symm_apply pre) q
    rw [h0]
    exact hpre q

/-- Base change commutes with `indFun` for finite groups. -/
noncomputable def indFunBaseChangeEquiv [Finite G] (S : Type*) [CommRing S] [Algebra R S]
    (H : Subgroup G) (ρ : Representation R H V) :
    (repBaseChange S (indFun H ρ)).Equiv (indFun H (repBaseChange S ρ)) := by
  classical
  haveI : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  let fwd : S ⊗[R] IndFun H ρ →ₗ[S] IndFun H (repBaseChange S ρ) :=
    TensorProduct.AlgebraTensorModule.lift
      { toFun := fun s =>
          { toFun := fun f =>
              ⟨fun g => s ⊗ₜ[R] f.1 g, fun g h => by simp [f.2 g h]⟩
            map_add' := fun f₁ f₂ => by ext g; simp [TensorProduct.tmul_add]
            map_smul' := fun r f => by ext g; simp [TensorProduct.tmul_smul] }
        map_add' := fun s₁ s₂ => by ext f g; simp [TensorProduct.add_tmul]
        map_smul' := fun s₁ s₂ => by ext f g; simp [TensorProduct.smul_tmul'] }
  let e1 : S ⊗[R] IndFun H ρ ≃ₗ[S] (G ⧸ H → S ⊗[R] V) :=
    (indFunLinearEquiv H ρ).baseChange R S _ _ ≪≫ₗ
      tensorPiLinearEquiv (R := R) (S := S) (fun _ : G ⧸ H => V)
  let e2 : IndFun H (repBaseChange S ρ) ≃ₗ[S] (G ⧸ H → S ⊗[R] V) :=
    indFunLinearEquiv H (repBaseChange S ρ)
  have hcomp : e2.toLinearMap.comp fwd = e1.toLinearMap := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply]
    induction x using TensorProduct.inductionOn with
    | tmul s f =>
      ext q
      rfl
    | add x y hx hy => simp [map_add, hx, hy]
  have hbij : Function.Bijective fwd := by
    have hcomp_bij : Function.Bijective (e2 ∘ fwd) := by
      change Function.Bijective (e2.toLinearMap.comp fwd)
      rw [hcomp]
      exact e1.bijective
    exact (e2.bijective.of_comp_iff' fwd).mp hcomp_bij
  refine Representation.Equiv.mk (LinearEquiv.ofBijective fwd hbij) fun g₀ => ?_
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.ofBijective_apply]
  induction x using TensorProduct.inductionOn with
  | tmul s f =>
    ext g
    rfl
  | add x y hx hy => simp [map_add, hx, hy]

/-- Projection formula (Frobenius reciprocity):
`Ind_H^G(ρ) ⊗ σ ≃ Ind_H^G(ρ ⊗ Res_H^G(σ))`. -/
noncomputable def indFunTprodEquiv [Finite G] (H : Subgroup G)
    (ρ : Representation R H V) (σ : Representation R G W) :
    ((indFun H ρ).tprod σ).Equiv (indFun H (ρ.tprod (σ.comp H.subtype))) := by
  classical
  haveI : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  let fwd : IndFun H ρ ⊗[R] W →ₗ[R] IndFun H (ρ.tprod (σ.comp H.subtype)) :=
    TensorProduct.lift
      { toFun := fun f =>
          { toFun := fun w =>
              ⟨fun g => f.1 g ⊗ₜ[R] σ g⁻¹ w, fun g h => by
                simp only [f.2 g h, mul_inv_rev, map_mul, Module.End.mul_apply, tprod_apply,
                  MonoidHom.comp_apply, Subgroup.coe_subtype, TensorProduct.map_tmul]
                rfl⟩
            map_add' := fun w₁ w₂ => by ext g; simp [TensorProduct.tmul_add]
            map_smul' := fun r w => by ext g; simp [TensorProduct.tmul_smul] }
        map_add' := fun f₁ f₂ => by ext w g; simp [TensorProduct.add_tmul]
        map_smul' := fun r f => by ext w g; simp [TensorProduct.smul_tmul] }
  let inv : IndFun H (ρ.tprod (σ.comp H.subtype)) →ₗ[R] IndFun H ρ ⊗[R] W :=
    { toFun := fun F =>
        ∑ q : G ⧸ H,
          TensorProduct.map
            ((indFunLinearEquiv H ρ).symm.toLinearMap.comp
              (LinearMap.single R (fun _ : G ⧸ H => V) q))
            (σ (Quotient.out q))
            (F.1 (Quotient.out q))
      map_add' := fun F₁ F₂ => by simp [Finset.sum_add_distrib]
      map_smul' := fun r F => by simp [Finset.smul_sum] }
  have hleft : inv.comp fwd = LinearMap.id := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    induction x using TensorProduct.inductionOn with
    | tmul f w =>
      simp only [fwd, inv, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
        TensorProduct.map_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe]
      have hσ : ∀ q : G ⧸ H, σ (Quotient.out q) (σ (Quotient.out q)⁻¹ w) = w := fun q => by
        rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
      simp_rw [hσ, ← TensorProduct.sum_tmul]
      congr 1
      apply (indFunLinearEquiv H ρ).injective
      ext q'
      simp only [map_sum, LinearEquiv.apply_symm_apply, Finset.sum_apply, LinearMap.single_apply]
      rw [Finset.sum_eq_single q']
      · simp [indFunLinearEquiv]
      · intro q _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
      · intro hq'; exact absurd (Finset.mem_univ q') hq'
    | add x y hx hy => simp [map_add, hx, hy]
  have hright : fwd.comp inv = LinearMap.id := by
    apply LinearMap.ext
    intro F
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    apply (indFunLinearEquiv H (ρ.tprod (σ.comp H.subtype))).injective
    ext q'
    simp only [inv, LinearMap.coe_mk, AddHom.coe_mk, map_sum, Finset.sum_apply]
    change (∑ q : G ⧸ H, (fwd (TensorProduct.map
      ((indFunLinearEquiv H ρ).symm.toLinearMap.comp
        (LinearMap.single R (fun _ : G ⧸ H => V) q))
      (σ (Quotient.out q))
      (F.1 (Quotient.out q)))).1 (Quotient.out q')) = F.1 (Quotient.out q')
    rw [Finset.sum_eq_single q']
    · induction F.1 (Quotient.out q') using TensorProduct.inductionOn with
      | tmul v w =>
        simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe, fwd,
          TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk]
        have h1 : ((indFunLinearEquiv H ρ).symm
            (LinearMap.single R (fun _ : G ⧸ H => V) q' v)).1 (Quotient.out q') = v := by
          have := congrFun ((indFunLinearEquiv H ρ).apply_symm_apply
            (LinearMap.single R (fun _ : G ⧸ H => V) q' v)) q'
          simpa [indFunLinearEquiv] using this
        rw [h1, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
      | add x y hx hy => simp [map_add, hx, hy]
    · intro q _ hne
      induction F.1 (Quotient.out q) using TensorProduct.inductionOn with
      | tmul v w =>
        simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe, fwd,
          TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk]
        have h0 : ((indFunLinearEquiv H ρ).symm
            (LinearMap.single R (fun _ : G ⧸ H => V) q v)).1 (Quotient.out q') = 0 := by
          have := congrFun ((indFunLinearEquiv H ρ).apply_symm_apply
            (LinearMap.single R (fun _ : G ⧸ H => V) q v)) q'
          simp [indFunLinearEquiv, Pi.single_eq_of_ne (Ne.symm hne)] at this ⊢
        rw [h0, TensorProduct.zero_tmul]
      | add x y hx hy => simp [map_add, hx, hy]
    · intro hq'; exact absurd (Finset.mem_univ q') hq'
  refine Representation.Equiv.mk (LinearEquiv.ofLinearMap fwd inv hright hleft) fun g₀ => ?_
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  induction x using TensorProduct.inductionOn with
  | tmul f w =>
    ext g
    change f.1 (g₀⁻¹ * g) ⊗ₜ[R] σ g⁻¹ (σ g₀ w) = f.1 (g₀⁻¹ * g) ⊗ₜ[R] σ (g₀⁻¹ * g)⁻¹ w
    congr 1
    rw [mul_inv_rev, inv_inv, map_mul, Module.End.mul_apply]
  | add x y hx hy =>
    rw [map_add, map_add, map_add, map_add, hx, hy]

/-- Canonical monoid homomorphism `J.subgroupOf H →* J`. -/
def subgroupOfToSubgroup {J H : Subgroup G} : J.subgroupOf H →* J where
  toFun x := ⟨x.1.1, x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Transitivity of induction: for `J ≤ H ≤ G`, `Ind_H^G (Ind_{J.subgroupOf H}^H ρ) ≃ Ind_J^G ρ`. -/
def indFunTransEquiv {J H : Subgroup G} (hJH : J ≤ H)
    (ρ : Representation R J V) :
    (indFun H (indFun (J.subgroupOf H) (ρ.comp subgroupOfToSubgroup))).Equiv (indFun J ρ) := by
  let fwd : IndFun H (indFun (J.subgroupOf H) (ρ.comp subgroupOfToSubgroup)) →ₗ[R] IndFun J ρ :=
    { toFun := fun F =>
        ⟨fun g => (F.1 g).1 1, fun g j => by
          have hjH : (j : G) ∈ H := hJH j.2
          have h1 := F.2 g ⟨j.1, hjH⟩
          have h2 := congrArg (fun f => f.1 1) h1
          simp only [indFun_apply_val, inv_inv, mul_one] at h2
          change (F.1 (g * j.1)).1 1 = ρ j⁻¹ ((F.1 g).1 1)
          rw [h2]
          have h3 := (F.1 g).2 1 ⟨⟨j.1, hjH⟩, j.2⟩
          simp only [one_mul, MonoidHom.comp_apply] at h3
          rw [h3]
          congr 2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let inv : IndFun J ρ →ₗ[R] IndFun H (indFun (J.subgroupOf H) (ρ.comp subgroupOfToSubgroup)) :=
    { toFun := fun f =>
        ⟨fun g =>
          ⟨fun h => f.1 (g * h), fun h j => by
            have h1 := f.2 (g * h.1) (subgroupOfToSubgroup j)
            change f.1 (g * (h.1 * j.1.1)) = ρ (subgroupOfToSubgroup j⁻¹) (f.1 (g * h.1))
            rw [← mul_assoc]
            change f.1 (g * h.1 * (subgroupOfToSubgroup j : G)) = _
            rw [h1]
            exact congrArg (fun x => ρ x (f.1 (g * h.1)))
              (map_inv (subgroupOfToSubgroup (J := J) (H := H)) j).symm⟩,
        fun g h => by
          ext k
          simp [mul_assoc]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine Representation.Equiv.mk
    (LinearEquiv.ofLinearMap fwd inv
      (by ext f g; simp [fwd, inv])
      (by
        ext F g h
        simp only [LinearMap.comp_apply, LinearMap.id_apply, inv, fwd, LinearMap.coe_mk,
          AddHom.coe_mk]
        have := congrArg (fun f => f.1 1) (F.2 g h)
        simpa [indFun_apply_val] using this)) ?_
  intro g₀
  ext F g
  rfl

/-- Restriction of `π : H →* H'` to `J'.comap π →* J'`. -/
def comapRestrictHom {H H' : Type*} [Group H] [Group H'] (π : H →* H') (J' : Subgroup H') :
    J'.comap π →* J' where
  toFun x := ⟨π x.1, x.2⟩
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp

/-- Inflation commutes with induction: if `π : H →* H'` is surjective and `J' ≤ H'`, then
inflating `Ind_{J'}^{H'}(ρ')` along `π` is equivalent to `Ind_{π⁻¹(J')}^H(ρ' ∘ π)`. -/
noncomputable def indFunInflateEquiv {H H' : Type*} [Group H] [Group H']
    (π : H →* H') (hπ : Function.Surjective π)
    (J' : Subgroup H') (ρ' : Representation R J' V) :
    Representation.Equiv ((indFun J' ρ').comp π)
      (indFun (J'.comap π) (ρ'.comp (comapRestrictHom π J'))) := by
  let fwd : IndFun J' ρ' →ₗ[R] IndFun (J'.comap π) (ρ'.comp (comapRestrictHom π J')) :=
    { toFun := fun f =>
        ⟨fun h => f.1 (π h), fun h j => by
          have h1 := f.2 (π h) (comapRestrictHom π J' j)
          change f.1 (π (h * j.1)) = ρ' (comapRestrictHom π J' j⁻¹) (f.1 (π h))
          rw [map_mul, map_inv]
          exact h1⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hfwd_bij : Function.Bijective fwd := by
    constructor
    · intro f₁ f₂ heq
      ext y
      obtain ⟨h, rfl⟩ := hπ y
      exact congrArg (fun φ => φ.1 h) heq
    · intro φ
      choose sec hsec using hπ
      have hwelldef : ∀ h₁ h₂ : H, π h₁ = π h₂ → φ.1 h₁ = φ.1 h₂ := by
        intro h₁ h₂ heq
        have hker : h₁⁻¹ * h₂ ∈ J'.comap π := by
          change π (h₁⁻¹ * h₂) ∈ J'
          rw [map_mul, map_inv, heq, inv_mul_cancel]
          exact J'.one_mem
        have h2 := φ.2 h₁ ⟨h₁⁻¹ * h₂, hker⟩
        have htriv : comapRestrictHom π J' ⟨h₁⁻¹ * h₂, hker⟩ = 1 := by
          ext; change π (h₁⁻¹ * h₂) = 1; rw [map_mul, map_inv, heq, inv_mul_cancel]
        rw [mul_inv_cancel_left] at h2
        rw [h2, MonoidHom.comp_apply, map_inv, htriv, inv_one, map_one, Module.End.one_apply]
      refine ⟨⟨fun y => φ.1 (sec y), fun y j => ?_⟩, ?_⟩
      · have hy := hsec y
        have hj := hsec j.1
        have hkJ : sec j.1 ∈ J'.comap π := by change π (sec j.1) ∈ J'; rw [hj]; exact j.2
        have heq1 : sec (y * j.1) = sec (π (sec y * sec j.1)) := by rw [map_mul, hy, hj]
        change φ.1 (sec (y * j.1)) = ρ' j⁻¹ (φ.1 (sec y))
        rw [heq1, hwelldef (sec (π (sec y * sec j.1))) (sec y * sec j.1) (hsec _)]
        have h2 := φ.2 (sec y) ⟨sec j.1, hkJ⟩
        rw [h2]
        simp only [MonoidHom.comp_apply]
        congr 2
        rw [map_inv]
        congr 1
        ext
        exact hj
      · ext h
        exact hwelldef (sec (π h)) h (hsec _)
  exact Representation.Equiv.mk (LinearEquiv.ofBijective fwd hfwd_bij) fun h₀ => by
    ext f h
    simp [fwd, map_mul, map_inv]

/-- Equivalence between our concrete `indFun H ρ` and Mathlib's `Representation.ind H.subtype ρ`
for a finite group `G`. -/
noncomputable def indFunEquivInd [Fintype G] (H : Subgroup G) (ρ : Representation R H V) :
    (indFun H ρ).Equiv (Representation.ind H.subtype ρ) := by
  classical
  haveI : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  let mkElem : G → V →ₗ[R] IndFun H ρ := fun g =>
    { toFun := fun v =>
        ⟨fun x => if hx : g * x ∈ H then ρ ⟨g * x, hx⟩⁻¹ v else 0,
         fun x h => by
          by_cases hx : g * x ∈ H
          · have hxh : g * (x * (h : G)) ∈ H := by
              rw [← mul_assoc]; exact H.mul_mem hx h.2
            change (if hx' : g * (x * h.1) ∈ H then ρ ⟨g * (x * h.1), hx'⟩⁻¹ v else 0) =
              ρ h⁻¹ (if hx' : g * x ∈ H then ρ ⟨g * x, hx'⟩⁻¹ v else 0)
            simp only [hxh, hx, ↓reduceDIte]
            have heq : (⟨g * (x * (h : G)), hxh⟩ : H) = ⟨g * x, hx⟩ * h := by
              ext; simp [mul_assoc]
            rw [heq, mul_inv_rev, map_mul, Module.End.mul_apply]
          · have hxh : ¬ g * (x * (h : G)) ∈ H := fun hc => hx <| by
              have := H.mul_mem hc (H.inv_mem h.2)
              simpa [mul_assoc] using this
            change (if hx' : g * (x * h.1) ∈ H then ρ ⟨g * (x * h.1), hx'⟩⁻¹ v else 0) =
              ρ h⁻¹ (if hx' : g * x ∈ H then ρ ⟨g * x, hx'⟩⁻¹ v else 0)
            simp [hxh, hx]⟩
      map_add' := fun v₁ v₂ => by
        ext x
        change (if hx : g * x ∈ H then ρ ⟨g * x, hx⟩⁻¹ (v₁ + v₂) else 0) =
          (if hx : g * x ∈ H then ρ ⟨g * x, hx⟩⁻¹ v₁ else 0) +
          (if hx : g * x ∈ H then ρ ⟨g * x, hx⟩⁻¹ v₂ else 0)
        by_cases hx : g * x ∈ H <;> simp [hx]
      map_smul' := fun r v => by
        ext x
        change (if hx : g * x ∈ H then ρ ⟨g * x, hx⟩⁻¹ (r • v) else 0) =
          r • (if hx : g * x ∈ H then ρ ⟨g * x, hx⟩⁻¹ v else 0)
        by_cases hx : g * x ∈ H <;> simp [hx] }
  let bwdPre : MonoidAlgebra R G ⊗[R] V →ₗ[R] IndFun H ρ :=
    TensorProduct.lift ((Finsupp.lift _ _ _ mkElem) ∘ₗ (MonoidAlgebra.coeffLinearEquiv R).toLinearMap)
  have hbwdPre_tmul : ∀ (g : G) (v : V),
      bwdPre (MonoidAlgebra.single g (1 : R) ⊗ₜ[R] v) = mkElem g v := by
    intro g v
    simp [bwdPre]
  let bwd : Representation.IndV H.subtype ρ →ₗ[R] IndFun H ρ :=
    Representation.Coinvariants.lift _ bwdPre fun h => by
      apply TensorProduct.ext
      apply MonoidAlgebra.lhom_ext'
      intro g
      apply LinearMap.ext_ring
      ext v x
      simp only [LinearMap.coe_comp, Function.comp_apply, MonoidAlgebra.lsingle_apply,
        LinearMap.compr₂ₛₗ_apply, TensorProduct.mk_apply, tprod_apply, TensorProduct.map_tmul,
        MonoidHom.comp_apply, Subgroup.coe_subtype]
      have hreg : leftRegular R G (h : G) (MonoidAlgebra.single g (1 : R)) =
          MonoidAlgebra.single ((h : G) * g) (1 : R) := by
        simp [leftRegular]
      rw [hreg, hbwdPre_tmul, hbwdPre_tmul]
      change (if hx : (h.1 * g) * x ∈ H then ρ ⟨(h.1 * g) * x, hx⟩⁻¹ (ρ h v) else 0) =
        (if hx : g * x ∈ H then ρ ⟨g * x, hx⟩⁻¹ v else 0)
      by_cases hx : g * x ∈ H
      · have hhx : (h.1 * g) * x ∈ H := by rw [mul_assoc]; exact H.mul_mem h.2 hx
        simp only [hhx, hx, ↓reduceDIte]
        have heq : (⟨(h.1 * g) * x, hhx⟩ : H) = h * ⟨g * x, hx⟩ := by ext; simp [mul_assoc]
        rw [heq, mul_inv_rev, map_mul, Module.End.mul_apply]
        have hv : ρ h⁻¹ (ρ h v) = v := by
          rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
        rw [hv]
      · have hhx : ¬ (h.1 * g) * x ∈ H := fun hc => hx <| by
          have := H.mul_mem (H.inv_mem h.2) hc
          simpa [mul_assoc] using this
        simp [hhx, hx]
  let fwd : IndFun H ρ →ₗ[R] Representation.IndV H.subtype ρ :=
    { toFun := fun f => ∑ q : G ⧸ H, IndV.mk H.subtype ρ (Quotient.out q)⁻¹ (f.1 (Quotient.out q))
      map_add' := fun _ _ => by simp only [Submodule.coe_add, Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by simp only [Submodule.coe_smul, Pi.smul_apply, map_smul, Finset.smul_sum]; rfl }
  have hbwd_mk : ∀ (g : G) (v : V) (x : G),
      (bwd (IndV.mk H.subtype ρ g v)).1 x =
        if hx : g * x ∈ H then ρ ⟨g * x, hx⟩⁻¹ v else 0 := by
    intro g v x
    change (bwdPre (MonoidAlgebra.single g (1 : R) ⊗ₜ[R] v)).1 x = _
    rw [hbwdPre_tmul]
    rfl
  have hleft : bwd.comp fwd = LinearMap.id := by
    apply LinearMap.ext
    intro f
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    apply (indFunLinearEquiv H ρ).injective
    ext q'
    simp only [fwd, LinearMap.coe_mk, AddHom.coe_mk, map_sum, Finset.sum_apply]
    change (∑ q : G ⧸ H, (bwd (IndV.mk H.subtype ρ (Quotient.out q)⁻¹
      (f.1 (Quotient.out q)))).1 (Quotient.out q')) = f.1 (Quotient.out q')
    rw [Finset.sum_eq_single q']
    · rw [hbwd_mk]
      have hself : (Quotient.out q')⁻¹ * Quotient.out q' ∈ H := by simp
      simp only [hself, ↓reduceDIte]
      have h1 : (⟨(Quotient.out q')⁻¹ * Quotient.out q', hself⟩ : H) = 1 := by ext; simp
      rw [h1, inv_one, map_one, Module.End.one_apply]
    · intro q _ hne
      rw [hbwd_mk]
      have hnot : ¬ (Quotient.out q)⁻¹ * Quotient.out q' ∈ H := by
        intro hmem
        apply hne
        rw [← Quotient.out_eq q, ← Quotient.out_eq q', QuotientGroup.eq]
        exact hmem
      simp [hnot]
    · intro hq'; exact absurd (Finset.mem_univ q') hq'
  have hright : fwd.comp bwd = LinearMap.id := by
    apply IndV.hom_ext
    intro g
    ext v
    change ∑ q : G ⧸ H, IndV.mk H.subtype ρ (Quotient.out q)⁻¹
        ((bwd (IndV.mk H.subtype ρ g v)).1 (Quotient.out q)) =
      IndV.mk H.subtype ρ g v
    let q₀ : G ⧸ H := QuotientGroup.mk g⁻¹
    rw [Finset.sum_eq_single q₀]
    · have hmem : g * Quotient.out q₀ ∈ H := by
        have hq0 : QuotientGroup.mk (s := H) (Quotient.out q₀) = QuotientGroup.mk g⁻¹ :=
          Quotient.out_eq q₀
        rw [QuotientGroup.eq] at hq0
        simpa using H.inv_mem hq0
      rw [hbwd_mk]
      simp only [hmem, ↓reduceDIte]
      let h : H := ⟨g * Quotient.out q₀, hmem⟩
      have hg : (h : G) * (Quotient.out q₀)⁻¹ = g := by simp [h, mul_assoc]
      have hcoinv := Representation.Coinvariants.mk_tmul_inv
        ((leftRegular R G).comp H.subtype) ρ
        (MonoidAlgebra.single (Quotient.out q₀)⁻¹ (1 : R)) v h
      simp only [MonoidHom.comp_apply, Subgroup.coe_subtype] at hcoinv
      have hreg : leftRegular R G (h : G) (.single (Quotient.out q₀)⁻¹ (1 : R)) =
          .single ((h : G) * (Quotient.out q₀)⁻¹) 1 := by
        simp [leftRegular]
      rw [hreg, hg] at hcoinv
      exact hcoinv
    · intro q _ hne
      rw [hbwd_mk]
      have hnot : ¬ g * Quotient.out q ∈ H := by
        intro hmem
        apply hne
        change q = QuotientGroup.mk g⁻¹
        rw [← Quotient.out_eq q, QuotientGroup.eq]
        simpa using H.inv_mem hmem
      simp [hnot]
    · intro hq₀; exact absurd (Finset.mem_univ q₀) hq₀
  refine (Representation.Equiv.mk (LinearEquiv.ofLinearMap bwd fwd hleft hright) ?_).symm
  intro g₀
  apply IndV.hom_ext
  intro g
  ext v x
  change (bwd (ind H.subtype ρ g₀ (IndV.mk H.subtype ρ g v))).1 x =
    (indFun H ρ g₀ (bwd (IndV.mk H.subtype ρ g v))).1 x
  rw [ind_mk, indFun_apply_val, hbwd_mk, hbwd_mk, mul_assoc]

end IndFun

section InducedChar

variable {K G : Type*} [Field K] [Group G] [Fintype G]

/-- Algebraic formula for the induced class function of a function `χ : H → K` from `H ≤ G`:
`inducedChar H χ g = |H|⁻¹ * ∑_{x : G, x * g * x⁻¹ ∈ H} χ (x * g * x⁻¹)`. -/
noncomputable def inducedChar (H : Subgroup G) (χ : H → K) (g : G) : K := by
  classical
  exact (Nat.card H : K)⁻¹ * ∑ x : G, if hx : x * g * x⁻¹ ∈ H then χ ⟨x * g * x⁻¹, hx⟩ else 0

/-- The induced character of a 1-dimensional character `χ : H →* Kˣ`. -/
noncomputable def inducedOneDimChar (H : Subgroup G) (χ : H →* Kˣ) (g : G) : K :=
  inducedChar H (fun h => (χ h : K)) g

lemma inducedChar_conj (H : Subgroup G) (χ : H → K) (g y : G) :
    inducedChar H χ (y * g * y⁻¹) = inducedChar H χ g := by
  classical
  unfold inducedChar
  congr 1
  refine Fintype.sum_equiv (_root_.Equiv.mulRight y) _ _ fun x => ?_
  have heq : x * (y * g * y⁻¹) * x⁻¹ = (x * y) * g * (x * y)⁻¹ := by group
  change (if hx : x * (y * g * y⁻¹) * x⁻¹ ∈ H then χ ⟨x * (y * g * y⁻¹) * x⁻¹, hx⟩ else 0) =
    if hx : (x * y) * g * (x * y)⁻¹ ∈ H then χ ⟨(x * y) * g * (x * y)⁻¹, hx⟩ else 0
  simp only [heq]

/-- The character of `indFun H ρ` equals `inducedChar H ρ.character` (when `|H|` is nonzero in `K`). -/
theorem character_indFun_eq_inducedChar [NeZero (Nat.card G : K)]
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (H : Subgroup G) (ρ : Representation K H V) (g : G) :
    (indFun H ρ).character g = inducedChar H ρ.character g := by
  classical
  have : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  have : Fintype H := Fintype.ofFinite H
  have hHne : (Nat.card H : K) ≠ 0 := by
    have hdvd : Nat.card H ∣ Nat.card G := Subgroup.card_subgroup_dvd_card H
    intro h0
    apply NeZero.ne (Nat.card G : K)
    obtain ⟨k, hk⟩ := hdvd
    rw [hk, Nat.cast_mul, h0, zero_mul]
  let e := indFunLinearEquiv H ρ
  have htr : (indFun H ρ).character g =
      LinearMap.trace K (G ⧸ H → V) (e.conj (indFun H ρ g)) := by
    rw [Representation.character, LinearMap.trace_conj']
  rw [htr]
  let b := Module.finBasis K V
  let B : Module.Basis (Σ _ : G ⧸ H, Fin (Module.finrank K V)) K (G ⧸ H → V) :=
    Pi.basis (fun _ : G ⧸ H => b)
  rw [LinearMap.trace_eq_matrix_trace K B, Matrix.trace, Fintype.sum_sigma]
  simp only [Matrix.diag]
  have hblock : ∀ q : G ⧸ H,
      (∑ i : Fin (Module.finrank K V),
        LinearMap.toMatrix B B (e.conj (indFun H ρ g)) ⟨q, i⟩ ⟨q, i⟩) =
      if hq : (Quotient.out q)⁻¹ * g * Quotient.out q ∈ H then
        ρ.character ⟨(Quotient.out q)⁻¹ * g * Quotient.out q, hq⟩
      else 0 := by
    intro q
    have hdiag : ∀ i : Fin (Module.finrank K V),
        LinearMap.toMatrix B B (e.conj (indFun H ρ g)) ⟨q, i⟩ ⟨q, i⟩ =
        b.repr (((e.conj (indFun H ρ g)) (B ⟨q, i⟩)) q) i := by
      intro i
      rw [LinearMap.toMatrix_apply]
      simp [B]
    simp_rw [hdiag]
    have heval : ∀ i : Fin (Module.finrank K V),
        ((e.conj (indFun H ρ g)) (B ⟨q, i⟩)) q =
        if hq : (Quotient.out q)⁻¹ * g * Quotient.out q ∈ H then
          ρ ⟨(Quotient.out q)⁻¹ * g * Quotient.out q, hq⟩ (b i)
        else 0 := by
      intro i
      change ((indFun H ρ g) (e.symm (B ⟨q, i⟩))).1 (Quotient.out q) = _
      simp only [indFun_apply_val]
      let x := g⁻¹ * Quotient.out q
      let qx : G ⧸ H := QuotientGroup.mk x
      have hxval : (e.symm (B ⟨q, i⟩)).1 x =
          ρ ⟨(Quotient.out qx)⁻¹ * x, by
            rw [← QuotientGroup.eq]; exact Quotient.out_eq qx⟩⁻¹ (B ⟨q, i⟩ qx) := rfl
      rw [hxval]
      have hB : B ⟨q, i⟩ qx = if qx = q then b i else 0 := by
        simp [B, Pi.basis_apply, Pi.single_apply, eq_comm]
      rw [hB]
      have hiff : qx = q ↔ (Quotient.out q)⁻¹ * g * Quotient.out q ∈ H := by
        have h1 : qx = q ↔ QuotientGroup.mk (s := H) (g⁻¹ * Quotient.out q) =
            QuotientGroup.mk (s := H) (Quotient.out q) := by
          simp only [qx, x, Quotient.out_eq]
        rw [h1, QuotientGroup.eq]
        have hgrp : (g⁻¹ * Quotient.out q)⁻¹ * Quotient.out q =
            (Quotient.out q)⁻¹ * g * Quotient.out q := by group
        rw [hgrp]
      by_cases hq : (Quotient.out q)⁻¹ * g * Quotient.out q ∈ H
      · have hqx : qx = q := hiff.mpr hq
        simp only [hqx, hq, ↓reduceIte, ↓reduceDIte]
        have hinv : (⟨(Quotient.out q)⁻¹ * x, by
            have := Quotient.out_eq qx
            rw [hqx] at this
            rw [← QuotientGroup.eq, ← hqx]
            exact Quotient.out_eq qx⟩ : H)⁻¹ =
            ⟨(Quotient.out q)⁻¹ * g * Quotient.out q, hq⟩ := by
          ext
          simp only [Subgroup.coe_inv, x]
          group
        rw [hinv]
      · have hqx : qx ≠ q := mt hiff.mp hq
        simp [hqx, hq]
    simp_rw [heval]
    by_cases hq : (Quotient.out q)⁻¹ * g * Quotient.out q ∈ H
    · simp only [hq, ↓reduceDIte]
      rw [Representation.character, LinearMap.trace_eq_matrix_trace K b, Matrix.trace]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Matrix.diag, LinearMap.toMatrix_apply]
    · rw [dite_eq_right_iff.mpr (fun hc => absurd hc hq)]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [dite_eq_right_iff.mpr (fun hc => absurd hc hq), map_zero]
      rfl
  simp_rw [hblock]
  unfold inducedChar
  rw [eq_inv_mul_iff_mul_eq₀ hHne]
  let eqv : G ≃ (G ⧸ H) × H :=
    { toFun := fun x =>
        let q : G ⧸ H := QuotientGroup.mk x⁻¹
        (q, ⟨x * Quotient.out q, by
          have hq : QuotientGroup.mk (s := H) (Quotient.out q) = QuotientGroup.mk x⁻¹ :=
            Quotient.out_eq q
          rw [QuotientGroup.eq] at hq
          simpa using H.inv_mem hq⟩)
      invFun := fun p => (p.2 : G) * (Quotient.out p.1)⁻¹
      left_inv := fun x => by simp [mul_assoc]
      right_inv := fun ⟨q, h⟩ => by
        have hq : QuotientGroup.mk (s := H) ((h : G) * (Quotient.out q)⁻¹)⁻¹ = q := by
          have hqout : QuotientGroup.mk (s := H) (Quotient.out q) = q := Quotient.out_eq q
          rw [mul_inv_rev, inv_inv, ← hqout, QuotientGroup.eq]
          simp
        ext
        · exact hq
        · simp [mul_assoc] }
  rw [Fintype.sum_equiv eqv _ (fun p : (G ⧸ H) × H =>
      if hp : (Quotient.out p.1)⁻¹ * g * Quotient.out p.1 ∈ H then
        ρ.character ⟨(Quotient.out p.1)⁻¹ * g * Quotient.out p.1, hp⟩
      else 0)]
  · rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq : (Quotient.out q)⁻¹ * g * Quotient.out q ∈ H
    · simp only [hq, ↓reduceDIte]
      trans ∑ _ : H, ρ.character ⟨(Quotient.out q)⁻¹ * g * Quotient.out q, hq⟩
      · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
      · exact Finset.sum_congr rfl fun _ _ => rfl
    · simp [hq]
  · intro x
    let q : G ⧸ H := QuotientGroup.mk x⁻¹
    have hmem : x * Quotient.out q ∈ H := by
      have hq : QuotientGroup.mk (s := H) (Quotient.out q) = QuotientGroup.mk x⁻¹ :=
        Quotient.out_eq q
      rw [QuotientGroup.eq] at hq
      simpa using H.inv_mem hq
    let h : H := ⟨x * Quotient.out q, hmem⟩
    have hx : x = (h : G) * (Quotient.out q)⁻¹ := by simp [h, mul_assoc]
    have hconj : x * g * x⁻¹ = (h : G) * ((Quotient.out q)⁻¹ * g * Quotient.out q) * (h : G)⁻¹ := by
      rw [hx]; group
    have hiff : x * g * x⁻¹ ∈ H ↔ (Quotient.out q)⁻¹ * g * Quotient.out q ∈ H := by
      rw [hconj]
      constructor
      · intro hm
        have := H.mul_mem (H.mul_mem (H.inv_mem h.2) hm) h.2
        simpa [mul_assoc] using this
      · intro hm
        exact H.mul_mem (H.mul_mem h.2 hm) (H.inv_mem h.2)
    have hqeq : (eqv x).1 = q := rfl
    by_cases h1 : x * g * x⁻¹ ∈ H
    · have h2 : (Quotient.out q)⁻¹ * g * Quotient.out q ∈ H := hiff.mp h1
      simp only [hqeq, h1, h2, ↓reduceDIte]
      have heq : (⟨x * g * x⁻¹, h1⟩ : H) =
          h * ⟨(Quotient.out q)⁻¹ * g * Quotient.out q, h2⟩ * h⁻¹ := by
        ext; exact hconj
      rw [heq, ρ.char_conj]
    · have h2 : ¬ (Quotient.out q)⁻¹ * g * Quotient.out q ∈ H := mt hiff.mpr h1
      simp only [hqeq, h1, h2, ↓reduceDIte]

end InducedChar

/-! ## §1. Grothendieck Group `K0Rep k G` and Brauer–Nesbitt Lattice Reduction -/

section GrothendieckGroup

universe u v w

/-- Standard coordinate finite-dimensional representation of `G` over `k` on `Fin dim → k`. -/
structure StdRep (k : Type u) (G : Type v) [Field k] [Monoid G] where
  dim : ℕ
  ρ : Representation k G (Fin dim → k)

/-- The generating relations of `K0Rep k G` inside `FreeAbelianGroup (StdRep k G)`:
* isomorphism invariance `[r₁] = [r₂]` when `r₁ ≃ r₂`, and
* short exact sequence additivity `[r₂] = [r₁] + [r₃]` for every exact `0 → r₁ → r₂ → r₃ → 0`. -/
inductive K0Rel (k : Type u) (G : Type v) [Field k] [Monoid G] :
    FreeAbelianGroup (StdRep k G) → Prop
  | of_equiv {r₁ r₂ : StdRep k G} : Nonempty (r₁.ρ.Equiv r₂.ρ) →
      K0Rel k G (FreeAbelianGroup.of r₁ - FreeAbelianGroup.of r₂)
  | of_ses {r₁ r₂ r₃ : StdRep k G}
      (f : IntertwiningMap r₁.ρ r₂.ρ) (g : IntertwiningMap r₂.ρ r₃.ρ)
      (hf : Function.Injective f) (hg : Function.Surjective g)
      (hex : LinearMap.range f.toLinearMap = LinearMap.ker g.toLinearMap) :
      K0Rel k G (FreeAbelianGroup.of r₂ - FreeAbelianGroup.of r₁ - FreeAbelianGroup.of r₃)

/-- The Grothendieck group `K₀(Rep_k(G))` of finite-dimensional `k`-linear representations of `G`. -/
def K0Rep (k : Type u) (G : Type v) [Field k] [Monoid G] : Type (max u v) :=
  FreeAbelianGroup (StdRep k G) ⧸ AddSubgroup.closure { x | K0Rel k G x }

instance instAddCommGroupK0Rep (k : Type u) (G : Type v) [Field k] [Monoid G] :
    AddCommGroup (K0Rep k G) :=
  QuotientAddGroup.Quotient.addCommGroup _

namespace K0Rep

variable {k : Type u} {G : Type v} [Field k] [Monoid G]

/-- Quotient map from `FreeAbelianGroup (StdRep k G)` to `K0Rep k G`. -/
def mkQ : FreeAbelianGroup (StdRep k G) →+ K0Rep k G :=
  QuotientAddGroup.mk' _

/-- Class of a standard representation in `K0Rep k G`. -/
def ofStd (r : StdRep k G) : K0Rep k G :=
  mkQ (FreeAbelianGroup.of r)

lemma ofStd_eq_of_equiv {r₁ r₂ : StdRep k G} (e : r₁.ρ.Equiv r₂.ρ) :
    ofStd r₁ = ofStd r₂ := by
  apply sub_eq_zero.mp
  rw [ofStd, ofStd, ← map_sub]
  exact (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure (K0Rel.of_equiv ⟨e⟩))

lemma ofStd_eq_add_of_ses {r₁ r₂ r₃ : StdRep k G}
    (f : IntertwiningMap r₁.ρ r₂.ρ) (g : IntertwiningMap r₂.ρ r₃.ρ)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hex : LinearMap.range f.toLinearMap = LinearMap.ker g.toLinearMap) :
    ofStd r₂ = ofStd r₁ + ofStd r₃ := by
  have h0 : ofStd r₂ - ofStd r₁ - ofStd r₃ = 0 := by
    rw [ofStd, ofStd, ofStd, ← map_sub, ← map_sub]
    exact (QuotientAddGroup.eq_zero_iff _).mpr
      (AddSubgroup.subset_closure (K0Rel.of_ses f g hf hg hex))
  rw [sub_sub] at h0
  exact sub_eq_zero.mp h0

/-- Transport any finite-dimensional representation `(V, ρ)` to a `StdRep k G` using `finBasis`. -/
noncomputable def toStdRep {V : Type w} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V) : StdRep k G where
  dim := Module.finrank k V
  ρ :=
    let e := (Module.finBasis k V).equivFun
    { toFun := fun g => e.conj (ρ g)
      map_one' := by ext f i; simp [LinearEquiv.conj_apply]
      map_mul' := fun g₁ g₂ => by ext f i; simp [LinearEquiv.conj_apply] }

/-- Canonical equivalence between `ρ` and `(toStdRep ρ).ρ`. -/
noncomputable def equivToStdRep {V : Type w} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V) : ρ.Equiv (toStdRep ρ).ρ :=
  Representation.Equiv.mk (Module.finBasis k V).equivFun fun g => by
    apply LinearMap.ext
    intro v
    change (Module.finBasis k V).equivFun (ρ g v) =
      (Module.finBasis k V).equivFun (ρ g ((Module.finBasis k V).equivFun.symm
        ((Module.finBasis k V).equivFun v)))
    rw [(Module.finBasis k V).equivFun.symm_apply_apply]

/-- The class `[ρ] ∈ K0Rep k G` of ANY finite-dimensional `k`-linear representation `(V, ρ)`
(universe-polymorphic in `V`). -/
noncomputable def classOf {V : Type w} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V) : K0Rep k G :=
  ofStd (toStdRep ρ)

lemma classOf_ofStd (r : StdRep k G) : classOf r.ρ = ofStd r :=
  ofStd_eq_of_equiv (equivToStdRep r.ρ).symm

/-- Isomorphic representations have the same class in `K0Rep k G`. -/
theorem classOf_eq_of_equiv {V : Type*} {W : Type*}
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    {ρ : Representation k G V} {σ : Representation k G W}
    (e : ρ.Equiv σ) : classOf ρ = classOf σ :=
  ofStd_eq_of_equiv ((equivToStdRep ρ).symm.trans (e.trans (equivToStdRep σ)))

/-- Short exact sequences `0 → A → B → C → 0` give `[B] = [A] + [C]` in `K0Rep k G`. -/
theorem classOf_eq_add_of_ses {A B C : Type*}
    [AddCommGroup A] [Module k A] [FiniteDimensional k A]
    [AddCommGroup B] [Module k B] [FiniteDimensional k B]
    [AddCommGroup C] [Module k C] [FiniteDimensional k C]
    {ρA : Representation k G A} {ρB : Representation k G B} {ρC : Representation k G C}
    (f : IntertwiningMap ρA ρB) (g : IntertwiningMap ρB ρC)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hex : LinearMap.range f.toLinearMap = LinearMap.ker g.toLinearMap) :
    classOf ρB = classOf ρA + classOf ρC := by
  let eA := equivToStdRep ρA
  let eB := equivToStdRep ρB
  let eC := equivToStdRep ρC
  let f' : IntertwiningMap (toStdRep ρA).ρ (toStdRep ρB).ρ :=
    eB.toIntertwiningMap.comp (f.comp eA.symm.toIntertwiningMap)
  let g' : IntertwiningMap (toStdRep ρB).ρ (toStdRep ρC).ρ :=
    eC.toIntertwiningMap.comp (g.comp eB.symm.toIntertwiningMap)
  have hf' : Function.Injective f' :=
    eB.toLinearEquiv.injective.comp (hf.comp eA.symm.toLinearEquiv.injective)
  have hg' : Function.Surjective g' :=
    eC.toLinearEquiv.surjective.comp (hg.comp eB.symm.toLinearEquiv.surjective)
  have hex' : LinearMap.range f'.toLinearMap = LinearMap.ker g'.toLinearMap := by
    ext y
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨x, rfl⟩
      change eC (g (eB.symm (eB (f (eA.symm x))))) = 0
      have hBB : eB.symm (eB (f (eA.symm x))) = f (eA.symm x) := eB.toLinearEquiv.symm_apply_apply _
      rw [hBB]
      have : f (eA.symm x) ∈ LinearMap.ker g.toLinearMap := hex ▸ ⟨eA.symm x, rfl⟩
      rw [LinearMap.mem_ker] at this
      rw [show g (f (eA.symm x)) = 0 from this, map_zero]
    · intro hy
      change eC (g (eB.symm y)) = 0 at hy
      have hker : eB.symm y ∈ LinearMap.ker g.toLinearMap := by
        rw [LinearMap.mem_ker]
        exact eC.toLinearEquiv.injective (by simpa using hy)
      rw [← hex, LinearMap.mem_range] at hker
      obtain ⟨a, ha⟩ := hker
      refine ⟨eA a, ?_⟩
      change eB (f (eA.symm (eA a))) = y
      have hAA : eA.symm (eA a) = a := eA.toLinearEquiv.symm_apply_apply a
      rw [hAA, show f a = eB.symm y from ha]
      exact eB.toLinearEquiv.apply_symm_apply y
  exact ofStd_eq_add_of_ses f' g' hf' hg' hex'

/-- Zero (subsingleton) representations have class `0` in `K0Rep k G`. -/
theorem classOf_of_subsingleton {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [Subsingleton V] (ρ : Representation k G V) :
    classOf ρ = 0 := by
  have h := classOf_eq_add_of_ses (0 : IntertwiningMap ρ ρ) (0 : IntertwiningMap ρ ρ)
    (fun _ _ _ => Subsingleton.elim _ _)
    (fun _ => ⟨0, Subsingleton.elim _ _⟩)
    (by ext x; simp [Subsingleton.elim x 0])
  exact left_eq_add.mp h

/-- For any subrepresentation `S` of `ρ`, `[ρ] = [S] + [ρ / S]` in `K0Rep k G`. -/
theorem classOf_eq_sub_add_quot {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {ρ : Representation k G V} (S : Subrepresentation ρ) :
    classOf ρ = classOf S.toRepresentation + classOf S.quotient := by
  let f : IntertwiningMap S.toRepresentation ρ :=
    { toLinearMap := S.toSubmodule.subtype
      isIntertwining' := fun _ => by ext; rfl }
  let g : IntertwiningMap ρ S.quotient :=
    { toLinearMap := S.toSubmodule.mkQ
      isIntertwining' := fun _ => by ext; rfl }
  exact classOf_eq_add_of_ses f g Subtype.val_injective S.toSubmodule.mkQ_surjective
    (by simp [f, g, Submodule.range_subtype, Submodule.ker_mkQ])

/-- Binary product representation gives sum in `K0Rep k G`. -/
theorem classOf_prod {V W : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (ρ : Representation k G V) (σ : Representation k G W) :
    classOf (ρ.prod σ) = classOf ρ + classOf σ := by
  let f : IntertwiningMap ρ (ρ.prod σ) :=
    { toLinearMap := LinearMap.inl k V W
      isIntertwining' := fun g => by
        apply LinearMap.ext; intro v
        exact Prod.ext rfl (map_zero (σ g)).symm }
  let g : IntertwiningMap (ρ.prod σ) σ :=
    { toLinearMap := LinearMap.snd k V W
      isIntertwining' := fun _ => by apply LinearMap.ext; intro p; rfl }
  exact classOf_eq_add_of_ses f g LinearMap.inl_injective LinearMap.snd_surjective
    (by ext ⟨v, w⟩; simp [f, g, eq_comm])

/-- Finite product representation gives finite sum in `K0Rep k G`. -/
theorem classOf_repPi {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, FiniteDimensional k (V i)]
    (ρ : ∀ i, Representation k G (V i)) :
    classOf (repPi ρ) = ∑ i : ι, classOf (ρ i) := by
  classical
  suffices ∀ (s : Finset ι),
      classOf (repPi (fun i : s => ρ i.1)) = ∑ i ∈ s, classOf (ρ i) by
    have e : (repPi ρ).Equiv (repPi (fun i : (Finset.univ : Finset ι) => ρ i.1)) :=
      Representation.Equiv.mk
        { toFun := fun f i => f i.1
          invFun := fun f i => f ⟨i, Finset.mem_univ i⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
        fun _ => by ext; rfl
    rw [classOf_eq_of_equiv e, this Finset.univ]
  intro s
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sum_empty]
    exact classOf_of_subsingleton _
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ← ih]
    let toF : (∀ i : (insert a s : Finset ι), V i.1) →ₗ[k] V a × (∀ i : s, V i.1) :=
      { toFun := fun f => (f ⟨a, Finset.mem_insert_self a s⟩,
          fun i => f ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hbij : Function.Bijective toF := by
      constructor
      · intro f₁ f₂ h
        ext ⟨i, hi⟩
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact congrArg Prod.fst h
        · exact congrFun (congrArg Prod.snd h) ⟨i, his⟩
      · rintro ⟨va, fs⟩
        refine ⟨fun i =>
          if h : i.1 = a then cast (congrArg V h.symm) va
          else fs ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩, ?_⟩
        ext
        · simp [toF]
        · rename_i i
          have hne : i.1 ≠ a := fun h => ha (h ▸ i.2)
          simp [toF, hne]
    let e : (repPi (fun i : (insert a s : Finset ι) => ρ i.1)).Equiv
        ((ρ a).prod (repPi (fun i : s => ρ i.1))) :=
      Representation.Equiv.mk (LinearEquiv.ofBijective toF hbij) fun g => by
        apply LinearMap.ext; intro f; rfl
    rw [classOf_eq_of_equiv e, classOf_prod]

/-- Universal property of `K0Rep k G`: any additive invariant on `StdRep k G` (invariant under
isomorphism and additive on short exact sequences) descends uniquely to a group homomorphism
`K0Rep k G →+ A`. -/
def lift {A : Type*} [AddCommGroup A] (Φ : StdRep k G → A)
    (hequiv : ∀ {r₁ r₂ : StdRep k G}, Nonempty (r₁.ρ.Equiv r₂.ρ) → Φ r₁ = Φ r₂)
    (hses : ∀ {r₁ r₂ r₃ : StdRep k G} (f : IntertwiningMap r₁.ρ r₂.ρ)
      (g : IntertwiningMap r₂.ρ r₃.ρ),
      Function.Injective f → Function.Surjective g →
      LinearMap.range f.toLinearMap = LinearMap.ker g.toLinearMap →
      Φ r₂ = Φ r₁ + Φ r₃) : K0Rep k G →+ A :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift Φ) fun x hx => by
    induction hx using AddSubgroup.closure_induction with
    | mem y hy =>
      cases hy with
      | of_equiv h =>
        simp [hequiv h]
      | of_ses f g hf hg hex =>
        simp [hses f g hf hg hex]
    | zero => simp
    | add _ _ _ _ hx hy =>
      rw [AddMonoidHom.mem_ker] at hx hy ⊢
      simp [hx, hy]
    | neg _ _ hx =>
      rw [AddMonoidHom.mem_ker] at hx ⊢
      simp [hx]

@[simp]
lemma lift_ofStd {A : Type*} [AddCommGroup A] (Φ : StdRep k G → A)
    (hequiv : ∀ {r₁ r₂ : StdRep k G}, Nonempty (r₁.ρ.Equiv r₂.ρ) → Φ r₁ = Φ r₂)
    (hses : ∀ {r₁ r₂ r₃ : StdRep k G} (f : IntertwiningMap r₁.ρ r₂.ρ)
      (g : IntertwiningMap r₂.ρ r₃.ρ),
      Function.Injective f → Function.Surjective g →
      LinearMap.range f.toLinearMap = LinearMap.ker g.toLinearMap →
      Φ r₂ = Φ r₁ + Φ r₃) (r : StdRep k G) :
    lift Φ hequiv hses (ofStd r) = Φ r := by
  change FreeAbelianGroup.lift Φ (FreeAbelianGroup.of r) = Φ r
  exact FreeAbelianGroup.lift_apply_of Φ r

/-- Helper: `- ⊗_k W` is exact on short exact sequences over a field `k`. -/
lemma rTensor_ses_of_field {A B C W : Type*}
    [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B]
    [AddCommGroup C] [Module k C]
    [AddCommGroup W] [Module k W]
    {f : A →ₗ[k] B} {g : B →ₗ[k] C}
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hex : LinearMap.range f = LinearMap.ker g) :
    Function.Injective (f.rTensor W) ∧ Function.Surjective (g.rTensor W) ∧
      LinearMap.range (f.rTensor W) = LinearMap.ker (g.rTensor W) := by
  refine ⟨Module.Flat.rTensor_preserves_injective_linearMap f hf,
    LinearMap.rTensor_surjective W hg, ?_⟩
  have h1 : Function.Exact f g := LinearMap.exact_iff.mpr hex.symm
  exact (LinearMap.exact_iff.mp (rTensor_exact W h1 hg)).symm

/-- Tensoring on the right with a fixed finite-dimensional `k[G]`-module induces a group
endomorphism of `K0Rep k G`. -/
noncomputable def tensorRight {W : Type*} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (σ : Representation k G W) : K0Rep k G →+ K0Rep k G :=
  lift (fun r => classOf (r.ρ.tprod σ))
    (fun {r₁ r₂} ⟨e⟩ => classOf_eq_of_equiv
      (Representation.Equiv.mk (TensorProduct.congr e.toLinearEquiv (LinearEquiv.refl k W))
        fun g => by
          apply LinearMap.ext
          intro x
          simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
          induction x using TensorProduct.inductionOn with
          | tmul v w =>
            have h : e (r₁.ρ g v) = r₂.ρ g (e v) :=
              congrArg (fun l => l v) (e.toIntertwiningMap.isIntertwining' g)
            change e (r₁.ρ g v) ⊗ₜ[k] σ g w = r₂.ρ g (e v) ⊗ₜ[k] σ g w
            rw [h]
          | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]))
    (fun {r₁ r₂ r₃} f g hf hg hex => by
      let f' : IntertwiningMap (r₁.ρ.tprod σ) (r₂.ρ.tprod σ) :=
        { toLinearMap := f.toLinearMap.rTensor W
          isIntertwining' := fun x => by
            apply LinearMap.ext
            intro t
            simp only [LinearMap.comp_apply]
            induction t using TensorProduct.inductionOn with
            | tmul v w =>
              have h : f (r₁.ρ x v) = r₂.ρ x (f v) :=
                congrArg (fun l => l v) (f.isIntertwining' x)
              change f (r₁.ρ x v) ⊗ₜ[k] σ x w = r₂.ρ x (f v) ⊗ₜ[k] σ x w
              rw [h]
            | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb] }
      let g' : IntertwiningMap (r₂.ρ.tprod σ) (r₃.ρ.tprod σ) :=
        { toLinearMap := g.toLinearMap.rTensor W
          isIntertwining' := fun x => by
            apply LinearMap.ext
            intro t
            simp only [LinearMap.comp_apply]
            induction t using TensorProduct.inductionOn with
            | tmul v w =>
              have h : g (r₂.ρ x v) = r₃.ρ x (g v) :=
                congrArg (fun l => l v) (g.isIntertwining' x)
              change g (r₂.ρ x v) ⊗ₜ[k] σ x w = r₃.ρ x (g v) ⊗ₜ[k] σ x w
              rw [h]
            | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb] }
      obtain ⟨hf', hg', hex'⟩ := rTensor_ses_of_field (W := W) hf hg hex
      exact classOf_eq_add_of_ses f' g' hf' hg' hex')

@[simp]
lemma tensorRight_classOf {V W : Type*}
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (ρ : Representation k G V) (σ : Representation k G W) :
    tensorRight σ (classOf ρ) = classOf (ρ.tprod σ) := by
  change classOf ((toStdRep ρ).ρ.tprod σ) = classOf (ρ.tprod σ)
  refine classOf_eq_of_equiv
    (Representation.Equiv.mk
      (TensorProduct.congr (equivToStdRep ρ).symm.toLinearEquiv (LinearEquiv.refl k W))
      fun g => ?_)
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  induction x using TensorProduct.inductionOn with
  | tmul v w =>
    have h : (equivToStdRep ρ).symm ((toStdRep ρ).ρ g v) = ρ g ((equivToStdRep ρ).symm v) :=
      congrArg (fun l => l v) ((equivToStdRep ρ).symm.toIntertwiningMap.isIntertwining' g)
    change (equivToStdRep ρ).symm ((toStdRep ρ).ρ g v) ⊗ₜ[k] σ g w =
      ρ g ((equivToStdRep ρ).symm v) ⊗ₜ[k] σ g w
    rw [h]
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]

/-- Base change along a field homomorphism `φ : k →+* k₀` induces a group homomorphism
`K0Rep k G →+ K0Rep k₀ G`. -/
noncomputable def baseChange {k₀ : Type*} [Field k₀] (φ : k →+* k₀) :
    K0Rep k G →+ K0Rep k₀ G := by
  letI : Algebra k k₀ := φ.toAlgebra
  refine lift (fun r => classOf (repBaseChange k₀ r.ρ))
    (fun ⟨e⟩ => classOf_eq_of_equiv (repBaseChangeEquiv e))
    (fun f g hf hg hex => ?_)
  let f' := repBaseChangeMap (S := k₀) f
  let g' := repBaseChangeMap (S := k₀) g
  have hf' : Function.Injective f' :=
    Module.Flat.lTensor_preserves_injective_linearMap f.toLinearMap hf
  have hg' : Function.Surjective g' :=
    LinearMap.lTensor_surjective k₀ hg
  have hex' : LinearMap.range f'.toLinearMap = LinearMap.ker g'.toLinearMap := by
    have h1 : Function.Exact f.toLinearMap g.toLinearMap := LinearMap.exact_iff.mpr hex.symm
    have h2 : LinearMap.range (f.toLinearMap.lTensor k₀) =
        LinearMap.ker (g.toLinearMap.lTensor k₀) :=
      (LinearMap.exact_iff.mp (lTensor_exact k₀ h1 hg)).symm
    ext x
    change x ∈ LinearMap.range (f.toLinearMap.lTensor k₀) ↔
      x ∈ LinearMap.ker (g.toLinearMap.lTensor k₀)
    rw [h2]
  exact classOf_eq_add_of_ses f' g' hf' hg' hex'

@[simp]
lemma baseChange_classOf {k₀ : Type*} [Field k₀] (φ : k →+* k₀)
    {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V) :
    letI : Algebra k k₀ := φ.toAlgebra
    baseChange φ (classOf ρ) = classOf (repBaseChange k₀ ρ) := by
  let _ : Algebra k k₀ := φ.toAlgebra
  change classOf (repBaseChange k₀ (toStdRep ρ).ρ) = classOf (repBaseChange k₀ ρ)
  exact classOf_eq_of_equiv (repBaseChangeEquiv (equivToStdRep ρ).symm)

/-- Induction along a subgroup `H ≤ G` of a finite group `G` induces a group homomorphism
`K0Rep k H →+ K0Rep k G`. -/
noncomputable def ind {G : Type v} [Group G] [Finite G] (H : Subgroup G) :
    K0Rep k H →+ K0Rep k G :=
  lift (fun r => classOf (indFun H r.ρ))
    (fun ⟨e⟩ => classOf_eq_of_equiv (indFunEquiv e))
    (fun f g hf hg hex =>
      classOf_eq_add_of_ses (indFunMap f) (indFunMap g)
        (indFunMap_injective hf) (indFunMap_surjective hg) (indFunMap_exact hex))

@[simp]
lemma ind_classOf {G : Type v} [Group G] [Finite G] (H : Subgroup G)
    {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k H V) :
    ind H (classOf ρ) = classOf (indFun H ρ) := by
  change classOf (indFun H (toStdRep ρ).ρ) = classOf (indFun H ρ)
  exact classOf_eq_of_equiv (indFunEquiv (equivToStdRep ρ).symm)

/-- Every finite-dimensional representation decomposes in `K0Rep k G` as a finite sum of
irreducible standard representations (existence of a composition series). -/
theorem exists_eq_sum_irreducible {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (ρ : Representation k G V) :
    ∃ (l : List (StdRep k G)),
      (∀ r ∈ l, IsIrreducible r.ρ) ∧
      classOf ρ = (l.map ofStd).sum := by
  suffices ∀ (n : ℕ) (r : StdRep k G), r.dim = n →
      ∃ (l : List (StdRep k G)), (∀ s ∈ l, IsIrreducible s.ρ) ∧ ofStd r = (l.map ofStd).sum by
    obtain ⟨l, hl, hsum⟩ := this (Module.finrank k V) (toStdRep ρ) rfl
    exact ⟨l, hl, hsum⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro r hr
    by_cases h0 : n = 0
    · refine ⟨[], by simp, ?_⟩
      subst h0
      have : Subsingleton (Fin r.dim → k) := by rw [hr]; infer_instance
      simpa [classOf_ofStd] using classOf_of_subsingleton r.ρ
    · by_cases hirr : IsIrreducible r.ρ
      · exact ⟨[r], by simpa using hirr, by simp⟩
      · have hdim : Module.finrank k (Fin r.dim → k) = n := by
          rw [Module.finrank_fin_fun, hr]
        have : Nontrivial (Subrepresentation r.ρ) := by
          refine ⟨⊥, ⊤, ?_⟩
          intro heq
          have hfin : Module.finrank k (Fin r.dim → k) = 0 := by
            have htop : (⊤ : Submodule k (Fin r.dim → k)) = ⊥ :=
              congrArg Subrepresentation.toSubmodule heq.symm
            rw [← finrank_top, htop, finrank_bot]
          exact h0 (hdim.symm.trans hfin)
        have hexists : ∃ S : Subrepresentation r.ρ, S ≠ ⊥ ∧ S ≠ ⊤ := by
          by_contra hall
          push Not at hall
          exact hirr ⟨fun S => by
            by_cases hbot : S = ⊥
            · exact Or.inl hbot
            · exact Or.inr (hall S hbot)⟩
        obtain ⟨S, hSbot, hStop⟩ := hexists
        have hSpos : 0 < Module.finrank k S.toSubmodule := by
          by_contra hle
          have hfin0 : Module.finrank k S.toSubmodule = 0 := Nat.eq_zero_of_not_pos hle
          have : S.toSubmodule = ⊥ := Submodule.finrank_eq_zero.mp hfin0
          exact hSbot (Subrepresentation.toSubmodule_injective this)
        have hSlt : Module.finrank k S.toSubmodule < n := by
          have hle : Module.finrank k S.toSubmodule ≤ n := by
            rw [← hdim]
            exact Submodule.finrank_le S.toSubmodule
          refine lt_of_le_of_ne hle ?_
          intro heq
          have : S.toSubmodule = ⊤ :=
            Submodule.eq_top_of_finrank_eq (heq.trans hdim.symm)
          exact hStop (Subrepresentation.toSubmodule_injective this)
        have hQlt : Module.finrank k ((Fin r.dim → k) ⧸ S.toSubmodule) < n := by
          have hadd := Submodule.finrank_quotient_add_finrank S.toSubmodule
          rw [hdim] at hadd
          omega
        obtain ⟨l₁, hl₁, hs₁⟩ := ih _ hSlt (toStdRep S.toRepresentation) rfl
        obtain ⟨l₂, hl₂, hs₂⟩ := ih _ hQlt (toStdRep S.quotient) rfl
        refine ⟨l₁ ++ l₂, fun s hs => (List.mem_append.mp hs).elim (hl₁ s) (hl₂ s), ?_⟩
        rw [List.map_append, List.sum_append, ← hs₁, ← hs₂, ← classOf_ofStd,
          classOf_eq_sub_add_quot S]
        rfl

end K0Rep

end GrothendieckGroup

/-! ### Brauer–Nesbitt Lattice Reduction Lemma over a DVR -/

section BrauerNesbittHelpers

variable {R G W : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Group G]
  [AddCommGroup W] [Module R W]

/-- Wrapper type for the quotient `L ⧸ N` of two `G`-invariant `R`-submodules of `W` with
`π • L ≤ N`, giving fast O(1) typeclass synthesis for its `IsLocalRing.ResidueField R`-module
structure. -/
private def LatticeQuot {ρW : Representation R G W} {π : R} (_hπ : Irreducible π)
    (L N : Subrepresentation ρW) (_hπL : π • L.toSubmodule ≤ N.toSubmodule) :=
  L.toSubmodule ⧸ N.toSubmodule.comap L.toSubmodule.subtype

private instance instAddCommGroupLatticeQuot {ρW : Representation R G W} {π : R}
    (hπ : Irreducible π) (L N : Subrepresentation ρW) (hπL : π • L.toSubmodule ≤ N.toSubmodule) :
    AddCommGroup (LatticeQuot hπ L N hπL) :=
  Submodule.Quotient.addCommGroup _

private instance instModuleRLatticeQuot {ρW : Representation R G W} {π : R}
    (hπ : Irreducible π) (L N : Subrepresentation ρW) (hπL : π • L.toSubmodule ≤ N.toSubmodule) :
    Module R (LatticeQuot hπ L N hπL) :=
  Submodule.Quotient.module _

/-- For `N ≤ L` `G`-invariant `R`-submodules of `W` with `π • L ≤ N` (where `π` is a uniformizer
of the DVR `R`), `LatticeQuot hπ L N hπL` carries a canonical `IsLocalRing.ResidueField R`-module
structure. -/
private noncomputable instance instModuleResidueLatticeQuot {ρW : Representation R G W} {π : R}
    (hπ : Irreducible π) (L N : Subrepresentation ρW) (hπL : π • L.toSubmodule ≤ N.toSubmodule) :
    Module (IsLocalRing.ResidueField R) (LatticeQuot hπ L N hπL) := by
  have hann : ∀ x ∈ IsLocalRing.maximalIdeal R, ∀ q : LatticeQuot hπ L N hπL, x • q = 0 := by
    intro x hx q
    rw [hπ.maximalIdeal_eq, Ideal.mem_span_singleton] at hx
    obtain ⟨c, rfl⟩ := hx
    induction q using Submodule.Quotient.induction_on with
    | H v =>
      change (π * c) • (Submodule.Quotient.mk v :
        L.toSubmodule ⧸ N.toSubmodule.comap L.toSubmodule.subtype) = 0
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      change (π * c) • (v : W) ∈ N.toSubmodule
      rw [mul_smul]
      exact hπL (Submodule.smul_mem_pointwise_smul (c • (v : W)) π L.toSubmodule
        (L.toSubmodule.smul_mem c v.2))
  exact {
    smul := fun c q => Quotient.liftOn' c (fun r => r • q) fun r₁ r₂ hrel => by
      rw [Submodule.quotientRel_def] at hrel
      have h0 := hann (r₁ - r₂) hrel q
      rw [sub_smul] at h0
      exact eq_of_sub_eq_zero h0
    one_smul := fun q => one_smul R q
    mul_smul := fun c₁ c₂ q => by
      obtain ⟨r₁, rfl⟩ := IsLocalRing.residue_surjective c₁
      obtain ⟨r₂, rfl⟩ := IsLocalRing.residue_surjective c₂
      exact mul_smul r₁ r₂ q
    smul_zero := fun c => by
      obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective c
      exact smul_zero r
    smul_add := fun c q₁ q₂ => by
      obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective c
      exact smul_add r q₁ q₂
    add_smul := fun c₁ c₂ q => by
      obtain ⟨r₁, rfl⟩ := IsLocalRing.residue_surjective c₁
      obtain ⟨r₂, rfl⟩ := IsLocalRing.residue_surjective c₂
      exact add_smul r₁ r₂ q
    zero_smul := fun q => zero_smul R q }

private instance instFiniteDimensionalLatticeQuot {ρW : Representation R G W} {π : R}
    (hπ : Irreducible π) (L N : Subrepresentation ρW) (hπL : π • L.toSubmodule ≤ N.toSubmodule)
    [Module.Finite R L.toSubmodule] :
    FiniteDimensional (IsLocalRing.ResidueField R) (LatticeQuot hπ L N hπL) := by
  have : Module.Finite R (LatticeQuot hπ L N hπL) :=
    Module.Finite.of_surjective (N.toSubmodule.comap L.toSubmodule.subtype).mkQ
      (Submodule.mkQ_surjective _)
  have : IsScalarTower R (IsLocalRing.ResidueField R) (LatticeQuot hπ L N hπL) :=
    ⟨fun r c q => by
      obtain ⟨r', rfl⟩ := IsLocalRing.residue_surjective c
      exact mul_smul r r' q⟩
  exact Module.Finite.of_restrictScalars_finite R (IsLocalRing.ResidueField R) _

private noncomputable def latticeQuotRep {ρW : Representation R G W} {π : R} (hπ : Irreducible π)
    (L N : Subrepresentation ρW) (hπL : π • L.toSubmodule ≤ N.toSubmodule) :
    Representation (IsLocalRing.ResidueField R) G (LatticeQuot hπ L N hπL) where
  toFun g :=
    { toFun := Submodule.mapQ (N.toSubmodule.comap L.toSubmodule.subtype)
        (N.toSubmodule.comap L.toSubmodule.subtype) (L.toRepresentation g)
        (fun v hv => N.apply_mem_toSubmodule g hv)
      map_add' := fun _ _ => map_add _ _ _
      map_smul' := fun c q => by
        obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective c
        exact map_smul _ r q }
  map_one' := by
    apply LinearMap.ext; intro q
    induction q using Submodule.Quotient.induction_on with
    | H v =>
      change Submodule.Quotient.mk (L.toRepresentation 1 v) = Submodule.Quotient.mk v
      rw [map_one]; rfl
  map_mul' g₁ g₂ := by
    apply LinearMap.ext; intro q
    induction q using Submodule.Quotient.induction_on with
    | H v =>
      change Submodule.Quotient.mk (L.toRepresentation (g₁ * g₂) v) =
        Submodule.Quotient.mk (L.toRepresentation g₁ (L.toRepresentation g₂ v))
      rw [map_mul]; rfl

/-- Scale a subrepresentation `L` by `π^n`. -/
private def smulSubrep {ρW : Representation R G W} (π : R) (n : ℕ) (L : Subrepresentation ρW) :
    Subrepresentation ρW where
  toSubmodule := (π ^ n) • L.toSubmodule
  apply_mem_toSubmodule g v hv := by
    rw [Submodule.mem_smul_pointwise_iff_exists] at hv ⊢
    obtain ⟨u, hu, rfl⟩ := hv
    exact ⟨ρW g u, L.apply_mem_toSubmodule g hu, (map_smul (ρW g) (π ^ n) u).symm⟩

omit [IsDomain R] [IsDiscreteValuationRing R] in
private lemma smulSubrep_finite {ρW : Representation R G W} (π : R) (n : ℕ)
    (L : Subrepresentation ρW) [Module.Finite R L.toSubmodule] :
    Module.Finite R (smulSubrep π n L).toSubmodule := by
  let f : L.toSubmodule →ₗ[R] (smulSubrep π n L).toSubmodule :=
    { toFun := fun v =>
        ⟨(π ^ n) • v.1, Submodule.smul_mem_pointwise_smul v.1 (π ^ n) L.toSubmodule v.2⟩
      map_add' := fun _ _ => by ext; exact smul_add _ _ _
      map_smul' := fun r v => by ext; exact smul_comm (π ^ n) r v.1 }
  have hsurj : Function.Surjective f := by
    rintro ⟨v, hv⟩
    change v ∈ (π ^ n) • L.toSubmodule at hv
    rw [Submodule.mem_smul_pointwise_iff_exists] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    exact ⟨⟨u, hu⟩, rfl⟩
  exact Module.Finite.of_surjective f hsurj

omit [IsDomain R] [IsDiscreteValuationRing R] in
private lemma sup_subrep_finite {ρW : Representation R G W} (L₁ L₂ : Subrepresentation ρW)
    [Module.Finite R L₁.toSubmodule] [Module.Finite R L₂.toSubmodule] :
    Module.Finite R (L₁ ⊔ L₂).toSubmodule := by
  let f : (L₁.toSubmodule × L₂.toSubmodule) →ₗ[R] (L₁ ⊔ L₂).toSubmodule :=
    { toFun := fun p => ⟨p.1.1 + p.2.1, Submodule.add_mem_sup p.1.2 p.2.2⟩
      map_add' := fun _ _ => by ext; exact add_add_add_comm _ _ _ _
      map_smul' := fun c _ => by ext; exact (smul_add c _ _).symm }
  have hsurj : Function.Surjective f := by
    rintro ⟨v, hv⟩
    change v ∈ L₁.toSubmodule ⊔ L₂.toSubmodule at hv
    rw [Submodule.mem_sup] at hv
    obtain ⟨a, ha, b, hb, rfl⟩ := hv
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  exact Module.Finite.of_surjective f hsurj

/-- The `K0Rep`-class of `L / N` whenever `π • L ≤ N`. -/
private noncomputable def latticeQuotClass {ρW : Representation R G W} {π : R} (hπ : Irreducible π)
    (L N : Subrepresentation ρW) [Module.Finite R L.toSubmodule]
    (hπL : π • L.toSubmodule ≤ N.toSubmodule) :
    K0Rep (IsLocalRing.ResidueField R) G :=
  K0Rep.classOf (latticeQuotRep hπ L N hπL)

/-- The `K0Rep`-class of `L / π L` for a finite `G`-invariant `R`-submodule `L` of `W`. -/
private noncomputable def latticeClass {ρW : Representation R G W} {π : R} (hπ : Irreducible π)
    (L : Subrepresentation ρW) [Module.Finite R L.toSubmodule] :
    K0Rep (IsLocalRing.ResidueField R) G :=
  latticeQuotClass hπ L (smulSubrep π 1 L) (by simp [smulSubrep])

/-- Third isomorphism SES in `K0Rep k G`: for `K ≤ N ≤ L` with `π • L ≤ K`,
`[L / K] = [N / K] + [L / N]`. -/
private lemma latticeQuotClass_add {ρW : Representation R G W} {π : R} (hπ : Irreducible π)
    (L N K : Subrepresentation ρW)
    [Module.Finite R L.toSubmodule] [Module.Finite R N.toSubmodule]
    (hKN : K ≤ N) (hNL : N ≤ L) (hπLK : π • L.toSubmodule ≤ K.toSubmodule) :
    have hπNK : π • N.toSubmodule ≤ K.toSubmodule := fun v hv => by
      rw [Submodule.mem_smul_pointwise_iff_exists] at hv
      obtain ⟨u, hu, rfl⟩ := hv
      exact hπLK (Submodule.smul_mem_pointwise_smul u π L.toSubmodule (hNL hu))
    have hπLN : π • L.toSubmodule ≤ N.toSubmodule := le_trans hπLK hKN
    latticeQuotClass hπ L K hπLK =
      latticeQuotClass hπ N K hπNK + latticeQuotClass hπ L N hπLN := by
  intro hπNK hπLN
  let incl : IntertwiningMap (latticeQuotRep hπ N K hπNK) (latticeQuotRep hπ L K hπLK) :=
    { toLinearMap :=
        { toFun := Submodule.mapQ (K.toSubmodule.comap N.toSubmodule.subtype)
            (K.toSubmodule.comap L.toSubmodule.subtype) (Submodule.inclusion hNL) (fun _ hx => hx)
          map_add' := fun _ _ => map_add _ _ _
          map_smul' := fun c q => by
            obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective c
            exact map_smul _ r q }
      isIntertwining' := fun g => by
        apply LinearMap.ext; intro q
        induction q using Submodule.Quotient.induction_on with
        | H v => rfl }
  let proj : IntertwiningMap (latticeQuotRep hπ L K hπLK) (latticeQuotRep hπ L N hπLN) :=
    { toLinearMap :=
        { toFun := Submodule.mapQ (K.toSubmodule.comap L.toSubmodule.subtype)
            (N.toSubmodule.comap L.toSubmodule.subtype) LinearMap.id (fun _ hx => hKN hx)
          map_add' := fun _ _ => map_add _ _ _
          map_smul' := fun c q => by
            obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective c
            exact map_smul _ r q }
      isIntertwining' := fun g => by
        apply LinearMap.ext; intro q
        induction q using Submodule.Quotient.induction_on with
        | H v => rfl }
  refine K0Rep.classOf_eq_add_of_ses incl proj ?_ ?_ ?_
  · intro q₁ q₂ hq
    induction q₁ using Submodule.Quotient.induction_on with
    | H v₁ =>
      induction q₂ using Submodule.Quotient.induction_on with
      | H v₂ =>
        change (Submodule.Quotient.mk (⟨v₁.1, hNL v₁.2⟩ : L.toSubmodule) :
            L.toSubmodule ⧸ K.toSubmodule.comap L.toSubmodule.subtype) =
          Submodule.Quotient.mk (⟨v₂.1, hNL v₂.2⟩ : L.toSubmodule) at hq
        change (Submodule.Quotient.mk v₁ :
            N.toSubmodule ⧸ K.toSubmodule.comap N.toSubmodule.subtype) =
          Submodule.Quotient.mk v₂
        rw [Submodule.Quotient.eq] at hq ⊢
        exact hq
  · intro q
    induction q using Submodule.Quotient.induction_on with
    | H v => exact ⟨Submodule.Quotient.mk v, rfl⟩
  · ext q
    induction q using Submodule.Quotient.induction_on with
    | H v =>
      constructor
      · rintro ⟨q', hq'⟩
        induction q' using Submodule.Quotient.induction_on with
        | H u =>
          change (Submodule.Quotient.mk (⟨u.1, hNL u.2⟩ : L.toSubmodule) :
              L.toSubmodule ⧸ K.toSubmodule.comap L.toSubmodule.subtype) =
            Submodule.Quotient.mk v at hq'
          rw [Submodule.Quotient.eq] at hq'
          change (Submodule.Quotient.mk v :
              L.toSubmodule ⧸ N.toSubmodule.comap L.toSubmodule.subtype) = 0
          rw [Submodule.Quotient.mk_eq_zero]
          have hv : v.1 = u.1 - (u.1 - v.1) := by abel
          change v.1 ∈ N.toSubmodule
          rw [hv]
          exact N.toSubmodule.sub_mem u.2 (hKN hq')
      · intro hv
        change (Submodule.Quotient.mk v :
            L.toSubmodule ⧸ N.toSubmodule.comap L.toSubmodule.subtype) = 0 at hv
        rw [Submodule.Quotient.mk_eq_zero] at hv
        exact ⟨Submodule.Quotient.mk ⟨v.1, hv⟩, rfl⟩

/-- Multiplication by `π` gives `[L / N] = [π L / π N]` whenever `π • L ≤ N` and `π • -` is injective. -/
private lemma latticeQuotClass_mulPi {ρW : Representation R G W} {π : R} (hπ : Irreducible π)
    (hπ_inj : ∀ x y : W, π • x = π • y → x = y)
    (L N : Subrepresentation ρW) [Module.Finite R L.toSubmodule]
    (hπLN : π • L.toSubmodule ≤ N.toSubmodule) :
    haveI : Module.Finite R (smulSubrep π 1 L).toSubmodule := smulSubrep_finite π 1 L
    have hπ_πL : π • (smulSubrep π 1 L).toSubmodule ≤ (smulSubrep π 1 N).toSubmodule := by
      intro v hv
      rw [Submodule.mem_smul_pointwise_iff_exists] at hv
      obtain ⟨u, hu, rfl⟩ := hv
      change π • u ∈ (π ^ 1) • N.toSubmodule
      rw [pow_one]
      exact Submodule.smul_mem_pointwise_smul u π N.toSubmodule (hπLN (by
        change u ∈ (π ^ 1) • L.toSubmodule at hu; rwa [pow_one] at hu))
    latticeQuotClass hπ L N hπLN =
      latticeQuotClass hπ (smulSubrep π 1 L) (smulSubrep π 1 N) hπ_πL := by
  intro hπ_πL
  have : Module.Finite R (smulSubrep π 1 L).toSubmodule := smulSubrep_finite π 1 L
  let mulPiMap : L.toSubmodule →ₗ[R] (smulSubrep π 1 L).toSubmodule :=
    { toFun := fun v => ⟨π • v.1, by
        change π • v.1 ∈ (π ^ 1) • L.toSubmodule
        rw [pow_one]
        exact Submodule.smul_mem_pointwise_smul v.1 π L.toSubmodule v.2⟩
      map_add' := fun _ _ => by ext; exact smul_add _ _ _
      map_smul' := fun r v => by ext; exact smul_comm π r v.1 }
  let mulPiQ : LatticeQuot hπ L N hπLN →ₗ[IsLocalRing.ResidueField R]
      LatticeQuot hπ (smulSubrep π 1 L) (smulSubrep π 1 N) hπ_πL :=
    { toFun := Submodule.mapQ (N.toSubmodule.comap L.toSubmodule.subtype)
        ((smulSubrep π 1 N).toSubmodule.comap (smulSubrep π 1 L).toSubmodule.subtype) mulPiMap
        (fun v hv => by
          change π • v.1 ∈ (π ^ 1) • N.toSubmodule
          rw [pow_one]
          exact Submodule.smul_mem_pointwise_smul v.1 π N.toSubmodule hv)
      map_add' := fun _ _ => map_add _ _ _
      map_smul' := fun c q => by
        obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective c
        exact map_smul _ r q }
  have hmulPi_bij : Function.Bijective mulPiQ := by
    constructor
    · intro q₁ q₂ hq
      induction q₁ using Submodule.Quotient.induction_on with
      | H v₁ =>
        induction q₂ using Submodule.Quotient.induction_on with
        | H v₂ =>
          change (Submodule.Quotient.mk (mulPiMap v₁) :
              (smulSubrep π 1 L).toSubmodule ⧸
                (smulSubrep π 1 N).toSubmodule.comap (smulSubrep π 1 L).toSubmodule.subtype) =
            Submodule.Quotient.mk (mulPiMap v₂) at hq
          change (Submodule.Quotient.mk v₁ :
              L.toSubmodule ⧸ N.toSubmodule.comap L.toSubmodule.subtype) =
            Submodule.Quotient.mk v₂
          rw [Submodule.Quotient.eq] at hq ⊢
          change π • v₁.1 - π • v₂.1 ∈ (π ^ 1) • N.toSubmodule at hq
          rw [pow_one, Submodule.mem_smul_pointwise_iff_exists] at hq
          obtain ⟨u, hu, hu_eq⟩ := hq
          rw [← smul_sub] at hu_eq
          have := hπ_inj u (v₁.1 - v₂.1) hu_eq
          change v₁.1 - v₂.1 ∈ N.toSubmodule
          rwa [← this]
    · intro q
      induction q using Submodule.Quotient.induction_on with
      | H v =>
        have hv : v.1 ∈ (π ^ 1) • L.toSubmodule := v.2
        rw [pow_one, Submodule.mem_smul_pointwise_iff_exists] at hv
        obtain ⟨u, hu, hu_eq⟩ := hv
        refine ⟨Submodule.Quotient.mk ⟨u, hu⟩, ?_⟩
        change Submodule.Quotient.mk (mulPiMap ⟨u, hu⟩) = Submodule.Quotient.mk v
        congr 1; ext; exact hu_eq
  refine K0Rep.classOf_eq_of_equiv
    (Representation.Equiv.mk (LinearEquiv.ofBijective mulPiQ hmulPi_bij) fun g => ?_)
  apply LinearMap.ext; intro q
  induction q using Submodule.Quotient.induction_on with
  | H v =>
    change Submodule.Quotient.mk (mulPiMap (L.toRepresentation g v)) =
      Submodule.Quotient.mk ((smulSubrep π 1 L).toRepresentation g (mulPiMap v))
    congr 1; ext
    exact (map_smul (ρW g) π v.1).symm

/-- Step 1 of Brauer–Nesbitt: if `π • L ≤ N ≤ L` and `π • -` is injective on `W`,
then `[L / π L] = [N / π N]` in `K0Rep k G`. -/
private lemma latticeClass_eq_of_smul_le {ρW : Representation R G W} {π : R} (hπ : Irreducible π)
    (hπ_inj : ∀ x y : W, π • x = π • y → x = y)
    (L N : Subrepresentation ρW) [Module.Finite R L.toSubmodule] [Module.Finite R N.toSubmodule]
    (hNL : N ≤ L) (hπLN : smulSubrep π 1 L ≤ N) :
    latticeClass hπ L = latticeClass hπ N := by
  have : Module.Finite R (smulSubrep π 1 L).toSubmodule := smulSubrep_finite π 1 L
  have hπN_le_πL : smulSubrep π 1 N ≤ smulSubrep π 1 L := fun v hv => by
    change v ∈ (π ^ 1) • N.toSubmodule at hv
    change v ∈ (π ^ 1) • L.toSubmodule
    rw [Submodule.mem_smul_pointwise_iff_exists] at hv ⊢
    obtain ⟨u, hu, rfl⟩ := hv
    exact ⟨u, hNL hu, rfl⟩
  have h1 := latticeQuotClass_add hπ L N (smulSubrep π 1 L) hπLN hNL (by simp [smulSubrep])
  have h2 := latticeQuotClass_add hπ N (smulSubrep π 1 L) (smulSubrep π 1 N)
    hπN_le_πL hπLN (by simp [smulSubrep])
  have h3 := latticeQuotClass_mulPi hπ hπ_inj L N (le_trans (by simp [smulSubrep]) hπLN)
  change latticeQuotClass hπ L (smulSubrep π 1 L) _ = latticeQuotClass hπ N (smulSubrep π 1 N) _
  rw [h1, h2, h3, add_comm]

/-- Induction on `r`: if `π^r • L ≤ N ≤ L`, then `[L / π L] = [N / π N]` in `K0Rep k G`. -/
private lemma latticeClass_eq_of_pow_smul_le {ρW : Representation R G W} {π : R} (hπ : Irreducible π)
    (hπ_inj : ∀ x y : W, π • x = π • y → x = y) :
    ∀ (r : ℕ) (L N : Subrepresentation ρW) [Module.Finite R L.toSubmodule]
      [Module.Finite R N.toSubmodule],
      N ≤ L → smulSubrep π r L ≤ N → latticeClass hπ L = latticeClass hπ N := by
  intro r
  induction r with
  | zero =>
    intro L N _ _ hNL h1
    have hLN : L ≤ N := fun v hv => h1 (by
      change v ∈ (π ^ 0) • L.toSubmodule
      rw [pow_zero, one_smul]
      exact hv)
    have hEq : L = N := le_antisymm hLN hNL
    subst hEq
    rfl
  | succ r ih =>
    intro L N _ _ hNL hr1
    let M' : Subrepresentation ρW := N ⊔ smulSubrep π 1 L
    have : Module.Finite R (smulSubrep π 1 L).toSubmodule := smulSubrep_finite π 1 L
    have : Module.Finite R M'.toSubmodule := sup_subrep_finite N (smulSubrep π 1 L)
    have hM'L : M' ≤ L := sup_le hNL fun v hv => by
      change v ∈ (π ^ 1) • L.toSubmodule at hv
      rw [Submodule.mem_smul_pointwise_iff_exists] at hv
      obtain ⟨u, hu, rfl⟩ := hv
      exact L.toSubmodule.smul_mem _ hu
    have hπLM' : smulSubrep π 1 L ≤ M' := le_sup_right
    have hNM' : N ≤ M' := le_sup_left
    have hπrM' : smulSubrep π r M' ≤ N := by
      intro v hv
      change v ∈ (π ^ r) • M'.toSubmodule at hv
      rw [Submodule.mem_smul_pointwise_iff_exists] at hv
      obtain ⟨u, hu, rfl⟩ := hv
      change u ∈ N.toSubmodule ⊔ (smulSubrep π 1 L).toSubmodule at hu
      rw [Submodule.mem_sup] at hu
      obtain ⟨a, ha, b, hb, rfl⟩ := hu
      rw [smul_add]
      apply N.toSubmodule.add_mem
      · exact N.toSubmodule.smul_mem _ ha
      · change b ∈ (π ^ 1) • L.toSubmodule at hb
        rw [pow_one, Submodule.mem_smul_pointwise_iff_exists] at hb
        obtain ⟨c, hc, rfl⟩ := hb
        rw [← mul_smul, ← pow_succ]
        exact hr1 (Submodule.smul_mem_pointwise_smul c (π ^ (r + 1)) L.toSubmodule hc)
    exact (latticeClass_eq_of_smul_le hπ hπ_inj L M' hM'L hπLM').trans
      (ih M' N hNM' hπrM')

/-- Relate `[k ⊗[R] L]` to `latticeClass hπ L` for any finite `G`-invariant `R`-submodule `L` of `W`. -/
private lemma latticeClass_eq_baseChange {ρW : Representation R G W} {π : R}
    (hπ : Irreducible π) (L : Subrepresentation ρW) [Module.Finite R L.toSubmodule] :
    K0Rep.classOf (repBaseChange (IsLocalRing.ResidueField R) L.toRepresentation) =
      latticeClass hπ L := by
  have hπle : π • L.toSubmodule ≤ (smulSubrep π 1 L).toSubmodule := by simp [smulSubrep]
  have hsub_eq : (IsLocalRing.maximalIdeal R • (⊤ : Submodule R L.toSubmodule)) =
      (smulSubrep π 1 L).toSubmodule.comap L.toSubmodule.subtype := by
    ext ⟨v, hv⟩
    rw [hπ.maximalIdeal_eq, Submodule.ideal_span_singleton_smul]
    simp only [Submodule.mem_comap, Submodule.coe_subtype, smulSubrep, pow_one,
      Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and]
    constructor
    · rintro ⟨⟨u, hu⟩, h⟩
      exact ⟨u, hu, congrArg Subtype.val h⟩
    · rintro ⟨u, hu, heq⟩
      exact ⟨⟨u, hu⟩, Subtype.ext heq⟩
  let e1 : IsLocalRing.ResidueField R ⊗[R] L.toSubmodule ≃ₗ[R]
      L.toSubmodule ⧸ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R L.toSubmodule)) :=
    TensorProduct.quotTensorEquivQuotSMul L.toSubmodule (IsLocalRing.maximalIdeal R)
  let e2 : (L.toSubmodule ⧸ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R L.toSubmodule))) ≃ₗ[R]
      LatticeQuot hπ L (smulSubrep π 1 L) hπle :=
    Submodule.quotEquivOfEq _ _ hsub_eq
  let eR : IsLocalRing.ResidueField R ⊗[R] L.toSubmodule ≃ₗ[R]
      LatticeQuot hπ L (smulSubrep π 1 L) hπle :=
    e1.trans e2
  let ek : IsLocalRing.ResidueField R ⊗[R] L.toSubmodule ≃ₗ[IsLocalRing.ResidueField R]
      LatticeQuot hπ L (smulSubrep π 1 L) hπle :=
    { eR with
      map_smul' := fun c x => by
        obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective c
        change eR (r • x) = r • eR x
        exact eR.map_smul r x }
  have hiso : (repBaseChange (IsLocalRing.ResidueField R) L.toRepresentation).Equiv
      (latticeQuotRep hπ L (smulSubrep π 1 L) hπle) :=
    Representation.Equiv.mk ek fun g => by
      apply LinearMap.ext
      intro x
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      induction x using TensorProduct.inductionOn with
      | tmul c v =>
        obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective c
        have h1 : e1 ((IsLocalRing.residue R r) ⊗ₜ[R] L.toRepresentation g v) =
            Submodule.Quotient.mk (r • L.toRepresentation g v) :=
          TensorProduct.quotTensorEquivQuotSMul_mk_tmul (M := L.toSubmodule)
            (IsLocalRing.maximalIdeal R) r (L.toRepresentation g v)
        have h2 : e1 ((IsLocalRing.residue R r) ⊗ₜ[R] v) =
            Submodule.Quotient.mk (r • v) :=
          TensorProduct.quotTensorEquivQuotSMul_mk_tmul (M := L.toSubmodule)
            (IsLocalRing.maximalIdeal R) r v
        change e2 (e1 ((IsLocalRing.residue R r) ⊗ₜ[R] L.toRepresentation g v)) =
          latticeQuotRep hπ L (smulSubrep π 1 L) hπle g
            (e2 (e1 ((IsLocalRing.residue R r) ⊗ₜ[R] v)))
        rw [h1, h2]
        change Submodule.Quotient.mk (r • L.toRepresentation g v) =
          Submodule.Quotient.mk (L.toRepresentation g (r • v))
        rw [map_smul]
      | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  exact K0Rep.classOf_eq_of_equiv hiso

/-- Relate `[k ⊗[R] M]` to `latticeClass` of the range of an injective `R[G]`-embedding `M ↪ W`. -/
private lemma classOf_baseChange_eq_latticeClass {ρW : Representation R G W} {π : R}
    (hπ : Irreducible π) {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (ρM : Representation R G M) (ι : IntertwiningMap ρM ρW) (hι : Function.Injective ι) :
    letI : Module.Finite R ι.range.toSubmodule :=
      Module.Finite.equiv (LinearEquiv.ofInjective ι.toLinearMap hι)
    K0Rep.classOf (repBaseChange (IsLocalRing.ResidueField R) ρM) =
      latticeClass hπ ι.range := by
  let L := ι.range
  have : Module.Finite R L.toSubmodule :=
    Module.Finite.equiv (LinearEquiv.ofInjective ι.toLinearMap hι)
  let eML : ρM.Equiv L.toRepresentation :=
    Representation.Equiv.mk (LinearEquiv.ofInjective ι.toLinearMap hι) fun g => by
      ext m
      exact congrArg (fun l => l m) (ι.isIntertwining' g)
  rw [K0Rep.classOf_eq_of_equiv (repBaseChangeEquiv (S := IsLocalRing.ResidueField R) eML)]
  exact latticeClass_eq_baseChange hπ L

end BrauerNesbittHelpers

section BrauerNesbitt

variable {R G : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Group G]

omit [IsDomain R] [IsDiscreteValuationRing R] in
/-- For a free `R`-module `M`, the canonical map `m ↦ 1 ⊗ₜ m : M → FractionRing R ⊗[R] M` is
injective. -/
private lemma mk_one_injective_of_free {M : Type*} [AddCommGroup M] [Module R M] [Module.Free R M] :
    Function.Injective (TensorProduct.mk R (FractionRing R) M 1) := by
  let b := Module.Free.chooseBasis R M
  intro m₁ m₂ h
  apply b.repr.injective
  ext i
  let f : FractionRing R ⊗[R] M →ₗ[R] FractionRing R :=
    (TensorProduct.rid R (FractionRing R)).toLinearMap.comp
      (((b.coord i).baseChange (FractionRing R)).restrictScalars R)
  have hi' := congrArg f h
  simp only [f, LinearMap.comp_apply, TensorProduct.mk_apply, LinearMap.coe_restrictScalars,
    LinearMap.baseChange_tmul, LinearEquiv.coe_coe, TensorProduct.rid_tmul,
    Algebra.smul_def, mul_one] at hi'
  exact IsFractionRing.injective R (FractionRing R) hi'

/-- **Brauer–Nesbitt Lattice Reduction Lemma:**
Let `R` be a discrete valuation ring with fraction field `K := FractionRing R` and residue field
`k := IsLocalRing.ResidueField R`. Let `M₁, M₂` be finite free `R`-modules equipped with
`R`-linear `G`-representations `ρ₁, ρ₂`. If `K ⊗[R] M₁ ≃_{K[G]} K ⊗[R] M₂`, then
`[k ⊗[R] M₁] = [k ⊗[R] M₂]` in `K0Rep k G`. -/
theorem k0_reduction_eq_of_frac_iso
    {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module R M₁] [Module.Finite R M₁] [Module.Free R M₁]
    [AddCommGroup M₂] [Module R M₂] [Module.Finite R M₂] [Module.Free R M₂]
    (ρ₁ : Representation R G M₁) (ρ₂ : Representation R G M₂)
    (eK : (repBaseChange (FractionRing R) ρ₁).Equiv (repBaseChange (FractionRing R) ρ₂)) :
    K0Rep.classOf (repBaseChange (IsLocalRing.ResidueField R) ρ₁) =
      K0Rep.classOf (repBaseChange (IsLocalRing.ResidueField R) ρ₂) := by
  classical
  let ρWR : Representation R G (FractionRing R ⊗[R] M₁) :=
    { toFun := fun g => (repBaseChange (FractionRing R) ρ₁ g).restrictScalars R
      map_one' := by ext x; simp
      map_mul' := fun g₁ g₂ => by ext x; simp }
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hπne : π ≠ 0 := hπ.ne_zero
  have hπ_inj : ∀ x y : FractionRing R ⊗[R] M₁, π • x = π • y → x = y := by
    intro x y hxy
    have hK : (algebraMap R (FractionRing R) π) ≠ 0 := fun h0 =>
      hπne (IsFractionRing.injective R (FractionRing R) (by simpa using h0))
    have hxyK : (algebraMap R (FractionRing R) π) • x =
        (algebraMap R (FractionRing R) π) • y := by
      simpa [algebraMap_smul] using hxy
    exact smul_right_injective (FractionRing R ⊗[R] M₁) hK hxyK
  let ι₁ : IntertwiningMap ρ₁ ρWR :=
    { toLinearMap := TensorProduct.mk R (FractionRing R) M₁ 1
      isIntertwining' := fun _ => by ext m; rfl }
  let ι₂ : IntertwiningMap ρ₂ ρWR :=
    { toLinearMap := (eK.symm.toLinearMap.restrictScalars R).comp
        (TensorProduct.mk R (FractionRing R) M₂ 1)
      isIntertwining' := fun g => by
        ext m
        exact congrArg (fun l => l ((1 : FractionRing R) ⊗ₜ[R] m))
          (eK.symm.toIntertwiningMap.isIntertwining' g) }
  have hι₁ : Function.Injective ι₁ := mk_one_injective_of_free (R := R) (M := M₁)
  have hι₂ : Function.Injective ι₂ :=
    eK.symm.toLinearEquiv.injective.comp (mk_one_injective_of_free (R := R) (M := M₂))
  let L₁ := ι₁.range
  let L₂ := ι₂.range
  have : Module.Finite R L₁.toSubmodule :=
    Module.Finite.equiv (LinearEquiv.ofInjective ι₁.toLinearMap hι₁)
  have : Module.Finite R L₂.toSubmodule :=
    Module.Finite.equiv (LinearEquiv.ofInjective ι₂.toLinearMap hι₂)
  rw [classOf_baseChange_eq_latticeClass hπ ρ₁ ι₁ hι₁,
    classOf_baseChange_eq_latticeClass hπ ρ₂ ι₂ hι₂]
  have hex_pow : ∀ (L : Submodule R (FractionRing R ⊗[R] M₁))
      (_hspan : Submodule.span (FractionRing R) (L : Set (FractionRing R ⊗[R] M₁)) = ⊤)
      (w : FractionRing R ⊗[R] M₁),
      ∃ n : ℕ, (π ^ n) • w ∈ L := by
    intro L hspan w
    have hw : w ∈ Submodule.span (FractionRing R) (L : Set (FractionRing R ⊗[R] M₁)) := by
      rw [hspan]; trivial
    induction hw using Submodule.span_induction with
    | mem x hx => exact ⟨0, by simpa using hx⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨n₁, hn₁⟩ := hx
      obtain ⟨n₂, hn₂⟩ := hy
      refine ⟨max n₁ n₂, ?_⟩
      rw [smul_add]
      apply L.add_mem
      · rw [show π ^ max n₁ n₂ = π ^ (max n₁ n₂ - n₁) * π ^ n₁ by
          rw [← pow_add, Nat.sub_add_cancel (le_max_left _ _)], mul_smul]
        exact L.smul_mem _ hn₁
      · rw [show π ^ max n₁ n₂ = π ^ (max n₁ n₂ - n₂) * π ^ n₂ by
          rw [← pow_add, Nat.sub_add_cancel (le_max_right _ _)], mul_smul]
        exact L.smul_mem _ hn₂
    | smul c x _ hx =>
      obtain ⟨n, hn⟩ := hx
      obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors R) c
      have hbne : (b : R) ≠ 0 := nonZeroDivisors.ne_zero b.2
      obtain ⟨m, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hbne hπ
      refine ⟨m + n, ?_⟩
      have hcK : algebraMap R (FractionRing R) (π ^ m) * c =
          algebraMap R (FractionRing R) ((u⁻¹ : Rˣ) * a) := by
        have h1 : c * algebraMap R (FractionRing R) (b : R) =
            algebraMap R (FractionRing R) a := hab
        have h2 : algebraMap R (FractionRing R) (b : R) =
            algebraMap R (FractionRing R) (u : R) * algebraMap R (FractionRing R) (π ^ m) := by
          rw [hu, map_mul]
        rw [h2] at h1
        have huK : algebraMap R (FractionRing R) (u : R) *
            algebraMap R (FractionRing R) (u⁻¹ : Rˣ) = 1 := by
          rw [← map_mul, Units.mul_inv, map_one]
        calc algebraMap R (FractionRing R) (π ^ m) * c
            = algebraMap R (FractionRing R) (u⁻¹ : Rˣ) *
                (c * (algebraMap R (FractionRing R) (u : R) *
                  algebraMap R (FractionRing R) (π ^ m))) := by
              calc algebraMap R (FractionRing R) (π ^ m) * c
                  = 1 * (algebraMap R (FractionRing R) (π ^ m) * c) := (one_mul _).symm
                _ = (algebraMap R (FractionRing R) (u : R) *
                      algebraMap R (FractionRing R) (u⁻¹ : Rˣ)) *
                      (algebraMap R (FractionRing R) (π ^ m) * c) := by rw [huK]
                _ = _ := by ring
          _ = algebraMap R (FractionRing R) (u⁻¹ : Rˣ) * algebraMap R (FractionRing R) a := by
              rw [h1]
          _ = algebraMap R (FractionRing R) ((u⁻¹ : Rˣ) * a) := by rw [map_mul]
      have hsmul : (π ^ (m + n)) • (c • x) = ((u⁻¹ : Rˣ) * a) • ((π ^ n) • x) := by
        calc (π ^ (m + n)) • (c • x)
            = (π ^ n) • ((π ^ m) • (c • x)) := by rw [pow_add, mul_comm, mul_smul]
          _ = (π ^ n) • ((algebraMap R (FractionRing R) (π ^ m) * c) • x) := by
              rw [← algebraMap_smul (FractionRing R) (π ^ m), smul_smul]
          _ = (π ^ n) • (((u⁻¹ : Rˣ) * a) • x) := by rw [hcK, algebraMap_smul]
          _ = ((u⁻¹ : Rˣ) * a) • ((π ^ n) • x) := smul_comm _ _ _
      rw [hsmul]
      exact L.smul_mem _ hn
  have hspan₁ : Submodule.span (FractionRing R) (L₁.toSubmodule : Set (FractionRing R ⊗[R] M₁)) = ⊤ := by
    rw [eq_top_iff]
    intro w _
    clear ‹w ∈ ⊤›
    induction w using TensorProduct.inductionOn with
    | tmul c m =>
      have : c ⊗ₜ[R] m = c • ((1 : FractionRing R) ⊗ₜ[R] m) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [this]
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨m, rfl⟩)
    | add x y hx hy => exact Submodule.add_mem _ hx hy
  have hspan₂ : Submodule.span (FractionRing R) (L₂.toSubmodule : Set (FractionRing R ⊗[R] M₁)) = ⊤ := by
    rw [eq_top_iff]
    intro w _
    clear ‹w ∈ ⊤›
    have hw : w = eK.symm (eK w) := (eK.toLinearEquiv.symm_apply_apply w).symm
    rw [hw]
    induction eK w using TensorProduct.inductionOn with
    | tmul c m =>
      have : eK.symm (c ⊗ₜ[R] m) = c • eK.symm ((1 : FractionRing R) ⊗ₜ[R] m) := by
        rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [this]
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨m, rfl⟩)
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  have hex_sub : ∀ (A B : Submodule R (FractionRing R ⊗[R] M₁)) [Module.Finite R A],
      Submodule.span (FractionRing R) (B : Set (FractionRing R ⊗[R] M₁)) = ⊤ →
      ∃ n : ℕ, (π ^ n) • A ≤ B := by
    intro A B _ hspanB
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := A)
    choose n hn using fun x : s => hex_pow B hspanB x.1.1
    refine ⟨s.attach.sup n, ?_⟩
    intro v hv
    rw [Submodule.mem_smul_pointwise_iff_exists] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    have hmem_span : ∀ u' : A, u' ∈ Submodule.span R (s : Set A) →
        (π ^ s.attach.sup n) • u'.1 ∈ B := by
      intro u' hu'
      induction hu' using Submodule.span_induction with
      | mem x hx =>
        have hle : n ⟨x, hx⟩ ≤ s.attach.sup n := Finset.le_sup (Finset.mem_attach _ ⟨x, hx⟩)
        rw [show π ^ (s.attach.sup n) = π ^ (s.attach.sup n - n ⟨x, hx⟩) * π ^ (n ⟨x, hx⟩) by
          rw [← pow_add, Nat.sub_add_cancel hle], mul_smul]
        exact B.smul_mem _ (hn ⟨x, hx⟩)
      | zero => simp
      | add x y _ _ hx hy =>
        change (π ^ s.attach.sup n) • (x.1 + y.1) ∈ B
        rw [smul_add]; exact B.add_mem hx hy
      | smul r x _ hx =>
        change (π ^ s.attach.sup n) • (r • x.1) ∈ B
        rw [smul_comm]; exact B.smul_mem r hx
    exact hmem_span ⟨u, hu⟩ (by rw [hs]; trivial)
  obtain ⟨b, hb⟩ := hex_sub L₂.toSubmodule L₁.toSubmodule hspan₁
  obtain ⟨a, ha⟩ := hex_sub L₁.toSubmodule L₂.toSubmodule hspan₂
  let L₂' : Subrepresentation ρWR := smulSubrep π b L₂
  have hπb_inj : Function.Injective (fun v : L₂.toSubmodule =>
      (⟨(π ^ b) • v.1, Submodule.smul_mem_pointwise_smul v.1 (π ^ b) L₂.toSubmodule v.2⟩ :
        L₂'.toSubmodule)) := by
    intro v₁ v₂ h
    ext
    have hK : (algebraMap R (FractionRing R) (π ^ b)) ≠ 0 := by
      rw [map_pow]
      exact pow_ne_zero b fun h0 =>
        hπne (IsFractionRing.injective R (FractionRing R) (by simpa using h0))
    have h1 : (algebraMap R (FractionRing R) (π ^ b)) • v₁.1 =
        (algebraMap R (FractionRing R) (π ^ b)) • v₂.1 := by
      rw [algebraMap_smul, algebraMap_smul]
      exact congrArg Subtype.val h
    exact smul_right_injective (FractionRing R ⊗[R] M₁) hK h1
  have hπb_surj : Function.Surjective (fun v : L₂.toSubmodule =>
      (⟨(π ^ b) • v.1, Submodule.smul_mem_pointwise_smul v.1 (π ^ b) L₂.toSubmodule v.2⟩ :
        L₂'.toSubmodule)) := by
    rintro ⟨v, hv⟩
    change v ∈ (π ^ b) • L₂.toSubmodule at hv
    rw [Submodule.mem_smul_pointwise_iff_exists] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    exact ⟨⟨u, hu⟩, rfl⟩
  let scaleEquiv : L₂.toRepresentation.Equiv L₂'.toRepresentation :=
    Representation.Equiv.mk
      (LinearEquiv.ofBijective
        { toFun := fun v : L₂.toSubmodule =>
            ⟨(π ^ b) • v.1, Submodule.smul_mem_pointwise_smul v.1 (π ^ b) L₂.toSubmodule v.2⟩
          map_add' := fun _ _ => by ext; exact smul_add _ _ _
          map_smul' := fun r v => by ext; exact smul_comm (π ^ b) r v.1 }
        ⟨hπb_inj, hπb_surj⟩)
      fun g => by ext v; exact (map_smul (ρWR g) (π ^ b) v.1).symm
  have : Module.Finite R L₂'.toSubmodule :=
    Module.Finite.equiv scaleEquiv.toLinearEquiv
  have hqL₂ : latticeClass hπ L₂ = latticeClass hπ L₂' := by
    rw [← latticeClass_eq_baseChange hπ L₂, ← latticeClass_eq_baseChange hπ L₂']
    exact K0Rep.classOf_eq_of_equiv
      (repBaseChangeEquiv (S := IsLocalRing.ResidueField R) scaleEquiv)
  have hL₂'L₁ : L₂' ≤ L₁ := hb
  have habL₁ : smulSubrep π (a + b) L₁ ≤ L₂' := by
    intro v hv
    change v ∈ (π ^ (a + b)) • L₁.toSubmodule at hv
    rw [Submodule.mem_smul_pointwise_iff_exists] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    rw [pow_add, mul_comm, mul_smul]
    exact Submodule.smul_mem_pointwise_smul _ (π ^ b) L₂.toSubmodule
      (ha (Submodule.smul_mem_pointwise_smul u (π ^ a) L₁.toSubmodule hu))
  exact (latticeClass_eq_of_pow_smul_le hπ hπ_inj (a + b) L₁ L₂' hL₂'L₁ habL₁).trans hqL₂.symm

end BrauerNesbitt

/-! ## §2. Brauer's Induction Theorem for the Trivial Character `1_G` -/

section ElementaryAndPParts

variable {G : Type*} [Group G]

/-- A subgroup `H ≤ G` is `p`-elementary if `p` is prime and `H` is an internal direct product
`C × P` of a cyclic `p'`-subgroup `C` and a `p`-subgroup `P`. -/
def IsElementary (p : ℕ) (H : Subgroup G) : Prop :=
  p.Prime ∧ ∃ (C P : Subgroup H), C.Normal ∧ P.Normal ∧ IsCyclic C ∧ IsPGroup p P ∧
    C ⊓ P = ⊥ ∧ C ⊔ P = ⊤ ∧ Nat.Coprime (Nat.card C) p

/-- A subgroup `H ≤ G` is elementary if it is `p`-elementary for some prime `p`. -/
def IsAnyElementary (H : Subgroup G) : Prop :=
  ∃ p : ℕ, IsElementary p H

/-- Elements of two normal subgroups with trivial intersection commute. -/
private lemma commute_of_normal_inf_eq_bot {H : Type*} [Group H] {A B : Subgroup H}
    (hA : A.Normal) (hB : B.Normal) (hAB : A ⊓ B = ⊥) {a b : H} (ha : a ∈ A) (hb : b ∈ B) :
    Commute a b := by
  have h1 : a * b * a⁻¹ * b⁻¹ ∈ A := by
    have hba : b * a⁻¹ * b⁻¹ ∈ A := hA.conj_mem a⁻¹ (A.inv_mem ha) b
    simpa [mul_assoc] using A.mul_mem ha hba
  have h2 : a * b * a⁻¹ * b⁻¹ ∈ B := by
    have hab : a * b * a⁻¹ ∈ B := hB.conj_mem b hb a
    exact B.mul_mem hab (B.inv_mem hb)
  have hbot : a * b * a⁻¹ * b⁻¹ ∈ (⊥ : Subgroup H) := hAB ▸ ⟨h1, h2⟩
  rw [Subgroup.mem_bot] at hbot
  change a * b = b * a
  calc a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
    _ = 1 * (b * a) := by rw [hbot]
    _ = b * a := one_mul _

/-- In a product `A ⊔ B = ⊤` with `A` normal, every `h : H` decomposes as `h = a * b` with
`a ∈ A` and `b ∈ B`. -/
private lemma exists_mul_of_normal_sup_eq_top {H : Type*} [Group H] {A B : Subgroup H}
    (hA : A.Normal) (hsup : A ⊔ B = ⊤) (h : H) :
    ∃ a ∈ A, ∃ b ∈ B, h = a * b := by
  have hmem : h ∈ ((A ⊔ B : Subgroup H) : Set H) := hsup ▸ Subgroup.mem_top h
  have : A.Normal := hA
  rw [Subgroup.normal_mul A B] at hmem
  rcases hmem with ⟨a, ha, b, hb, rfl⟩
  exact ⟨a, ha, b, hb, rfl⟩

/-- Decomposition of an element `g` of a finite group into commuting `p`-regular part and `p`-part,
both lying in `Subgroup.zpowers g`. -/
private lemma exists_pReg_mul_pPart [Finite G] (p : ℕ) (hp : p.Prime) (g : G) :
    ∃ (gReg gP : G),
      g = gReg * gP ∧ Commute gReg gP ∧
      gReg ∈ Subgroup.zpowers g ∧ gP ∈ Subgroup.zpowers g ∧
      Nat.Coprime (orderOf gReg) p ∧ ∃ k : ℕ, gP ^ (p ^ k) = 1 := by
  have hord_pos : 0 < orderOf g := orderOf_pos g
  let a := (orderOf g).factorization p
  let m := orderOf g / p ^ a
  have hdvd : p ^ a ∣ orderOf g := Nat.ordProj_dvd (orderOf g) p
  have hmul : p ^ a * m = orderOf g := Nat.mul_div_cancel' hdvd
  have hm_not_dvd : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hord_pos.ne'
  have hcop : Nat.Coprime (p ^ a) m :=
    (hp.coprime_iff_not_dvd.mpr hm_not_dvd).pow_left a
  let u : ℤ := Nat.gcdA (p ^ a) m
  let v : ℤ := Nat.gcdB (p ^ a) m
  have hbez : (p ^ a : ℤ) * u + (m : ℤ) * v = 1 := by
    have := Nat.gcd_eq_gcd_ab (p ^ a) m
    rw [hcop.gcd_eq_one] at this
    simpa [u, v] using this.symm
  let gReg : G := g ^ ((p ^ a : ℤ) * u)
  let gP : G := g ^ ((m : ℤ) * v)
  refine ⟨gReg, gP, ?_, ?_, ⟨_, rfl⟩, ⟨_, rfl⟩, ?_, a, ?_⟩
  · change g = g ^ ((p ^ a : ℤ) * u) * g ^ ((m : ℤ) * v)
    rw [← zpow_add, hbez, zpow_one]
  · exact (Commute.refl g).zpow_zpow _ _
  · have hpow : gReg ^ m = 1 := by
      change (g ^ ((p ^ a : ℤ) * u)) ^ m = 1
      rw [← zpow_natCast, ← zpow_mul]
      have : (p ^ a : ℤ) * u * (m : ℤ) = ((orderOf g : ℤ)) * u := by
        rw [← hmul]; push_cast; ring
      rw [this, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]
    have hd : orderOf gReg ∣ m := orderOf_dvd_of_pow_eq_one hpow
    exact (hp.coprime_iff_not_dvd.mpr fun h => hm_not_dvd (h.trans hd)).symm
  · change (g ^ ((m : ℤ) * v)) ^ (p ^ a) = 1
    rw [← zpow_natCast, ← zpow_mul]
    have : (m : ℤ) * v * ((p ^ a : ℕ) : ℤ) = ((orderOf g : ℤ)) * v := by
      rw [← hmul]; push_cast; ring
    rw [this, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]

/-- Uniqueness of the commuting `p`-regular / `p`-part decomposition of `g`. -/
private lemma pReg_pPart_unique [Finite G] {p : ℕ} (_hp : p.Prime) {g c₁ y₁ c₂ y₂ : G}
    (h1 : g = c₁ * y₁) (hc1 : Commute c₁ y₁)
    (hreg1 : Nat.Coprime (orderOf c₁) p) (hp1 : ∃ k₁ : ℕ, y₁ ^ (p ^ k₁) = 1)
    (h2 : g = c₂ * y₂) (hc2 : Commute c₂ y₂)
    (hreg2 : Nat.Coprime (orderOf c₂) p) (hp2 : ∃ k₂ : ℕ, y₂ ^ (p ^ k₂) = 1) :
    c₁ = c₂ ∧ y₁ = y₂ := by
  obtain ⟨k₁, hk₁⟩ := hp1
  obtain ⟨k₂, hk₂⟩ := hp2
  have hmem : ∀ (c y : G) (k : ℕ), g = c * y → Commute c y →
      Nat.Coprime (orderOf c) p → y ^ (p ^ k) = 1 →
      c ∈ Subgroup.zpowers g ∧ y ∈ Subgroup.zpowers g := by
    intro c y k hgy hcy hreg hyk
    have hcop : Nat.Coprime (p ^ k) (orderOf c) := hreg.symm.pow_left k
    let u : ℤ := Nat.gcdA (p ^ k) (orderOf c)
    let v : ℤ := Nat.gcdB (p ^ k) (orderOf c)
    have hbez : ((p ^ k : ℕ) : ℤ) * u + (orderOf c : ℤ) * v = 1 := by
      have := Nat.gcd_eq_gcd_ab (p ^ k) (orderOf c)
      rw [hcop.gcd_eq_one] at this
      simpa [u, v] using this.symm
    have hgk : g ^ (p ^ k) = c ^ (p ^ k) := by
      rw [hgy, hcy.mul_pow, hyk, mul_one]
    have hgo : g ^ (orderOf c) = y ^ (orderOf c) := by
      rw [hgy, hcy.mul_pow, pow_orderOf_eq_one, one_mul]
    have hc_eq : g ^ (((p ^ k : ℕ) : ℤ) * u) = c := by
      rw [zpow_mul, zpow_natCast, hgk, ← zpow_natCast, ← zpow_mul]
      have h1' : ((p ^ k : ℕ) : ℤ) * u = 1 - (orderOf c : ℤ) * v := by linarith
      rw [h1', zpow_sub, zpow_one, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, inv_one,
        mul_one]
    have hy_eq : g ^ ((orderOf c : ℤ) * v) = y := by
      rw [zpow_mul, zpow_natCast, hgo, ← zpow_natCast, ← zpow_mul]
      have h1' : (orderOf c : ℤ) * v = 1 - ((p ^ k : ℕ) : ℤ) * u := by linarith
      rw [h1', zpow_sub, zpow_one, zpow_mul, zpow_natCast, hyk, one_zpow, inv_one, mul_one]
    exact ⟨⟨_, hc_eq⟩, ⟨_, hy_eq⟩⟩
  obtain ⟨hc1z, hy1z⟩ := hmem c₁ y₁ k₁ h1 hc1 hreg1 hk₁
  obtain ⟨hc2z, hy2z⟩ := hmem c₂ y₂ k₂ h2 hc2 hreg2 hk₂
  have hcomm_c : Commute c₁ c₂⁻¹ := by
    rcases hc1z with ⟨n₁, rfl⟩
    rcases hc2z with ⟨n₂, rfl⟩
    rw [← zpow_neg]
    exact (Commute.refl g).zpow_zpow _ _
  have hcomm_y : Commute y₂ y₁⁻¹ := by
    rcases hy1z with ⟨n₁, rfl⟩
    rcases hy2z with ⟨n₂, rfl⟩
    rw [← zpow_neg]
    exact (Commute.refl g).zpow_zpow _ _
  have heq : c₁ * c₂⁻¹ = y₂ * y₁⁻¹ := by
    have : c₁ * y₁ = c₂ * y₂ := h1.symm.trans h2
    have hcomm12 : Commute c₂ y₁ := by
      rcases hc2z with ⟨n₂, rfl⟩
      rcases hy1z with ⟨n₁, rfl⟩
      exact (Commute.refl g).zpow_zpow _ _
    calc c₁ * c₂⁻¹ = (c₁ * y₁) * y₁⁻¹ * c₂⁻¹ := by group
      _ = (c₂ * y₂) * y₁⁻¹ * c₂⁻¹ := by rw [this]
      _ = y₂ * y₁⁻¹ := by
        have hcomm_c2_y1inv : Commute c₂ y₁⁻¹ := hcomm12.inv_right
        calc c₂ * y₂ * y₁⁻¹ * c₂⁻¹ = c₂ * (y₂ * y₁⁻¹) * c₂⁻¹ := by group
          _ = (y₂ * y₁⁻¹) * c₂ * c₂⁻¹ := by rw [(hc2.mul_right hcomm_c2_y1inv).eq]
          _ = y₂ * y₁⁻¹ := by group
  have hpow_reg : (c₁ * c₂⁻¹) ^ (orderOf c₁ * orderOf c₂) = 1 := by
    rw [hcomm_c.mul_pow, pow_mul, pow_orderOf_eq_one, one_pow, one_mul,
      mul_comm, pow_mul, inv_pow, pow_orderOf_eq_one, inv_one, one_pow]
  have hpow_p : (y₂ * y₁⁻¹) ^ (p ^ (k₁ + k₂)) = 1 := by
    rw [hcomm_y.mul_pow, pow_add]
    have h2' : y₂ ^ (p ^ k₁ * p ^ k₂) = 1 := by
      rw [mul_comm, pow_mul, hk₂, one_pow]
    have h1' : (y₁⁻¹) ^ (p ^ k₁ * p ^ k₂) = 1 := by
      rw [inv_pow, pow_mul, hk₁, one_pow, inv_one]
    rw [h2', h1', mul_one]
  rw [← heq] at hpow_p
  have hd1 : orderOf (c₁ * c₂⁻¹) ∣ orderOf c₁ * orderOf c₂ := orderOf_dvd_of_pow_eq_one hpow_reg
  have hd2 : orderOf (c₁ * c₂⁻¹) ∣ p ^ (k₁ + k₂) := orderOf_dvd_of_pow_eq_one hpow_p
  have hcop12 : Nat.Coprime (orderOf c₁ * orderOf c₂) (p ^ (k₁ + k₂)) :=
    (hreg1.mul_left hreg2).pow_right _
  have hord1 : orderOf (c₁ * c₂⁻¹) = 1 := Nat.eq_one_of_dvd_coprimes hcop12 hd1 hd2
  have hc_eq : c₁ * c₂⁻¹ = 1 := orderOf_eq_one_iff.mp hord1
  have hc : c₁ = c₂ := eq_of_mul_inv_eq_one hc_eq
  refine ⟨hc, ?_⟩
  rw [hc] at h1
  exact mul_left_cancel (h1.symm.trans h2)

/-- The `p`-regular part of `g` in a finite group `G`. -/
noncomputable def pRegPart [Finite G] (p : ℕ) (hp : p.Prime) (g : G) : G :=
  (exists_pReg_mul_pPart p hp g).choose

/-- The `p`-part of `g` in a finite group `G`. -/
noncomputable def pPart [Finite G] (p : ℕ) (hp : p.Prime) (g : G) : G :=
  (exists_pReg_mul_pPart p hp g).choose_spec.choose

lemma pRegPart_mul_pPart [Finite G] (p : ℕ) (hp : p.Prime) (g : G) :
    pRegPart p hp g * pPart p hp g = g :=
  (exists_pReg_mul_pPart p hp g).choose_spec.choose_spec.1.symm

lemma commute_pRegPart_pPart [Finite G] (p : ℕ) (hp : p.Prime) (g : G) :
    Commute (pRegPart p hp g) (pPart p hp g) :=
  (exists_pReg_mul_pPart p hp g).choose_spec.choose_spec.2.1

lemma pRegPart_mem_zpowers [Finite G] (p : ℕ) (hp : p.Prime) (g : G) :
    pRegPart p hp g ∈ Subgroup.zpowers g :=
  (exists_pReg_mul_pPart p hp g).choose_spec.choose_spec.2.2.1

lemma pPart_mem_zpowers [Finite G] (p : ℕ) (hp : p.Prime) (g : G) :
    pPart p hp g ∈ Subgroup.zpowers g :=
  (exists_pReg_mul_pPart p hp g).choose_spec.choose_spec.2.2.2.1

lemma coprime_orderOf_pRegPart [Finite G] (p : ℕ) (hp : p.Prime) (g : G) :
    Nat.Coprime (orderOf (pRegPart p hp g)) p :=
  (exists_pReg_mul_pPart p hp g).choose_spec.choose_spec.2.2.2.2.1

lemma exists_pPart_pow_eq_one [Finite G] (p : ℕ) (hp : p.Prime) (g : G) :
    ∃ k : ℕ, (pPart p hp g) ^ (p ^ k) = 1 :=
  (exists_pReg_mul_pPart p hp g).choose_spec.choose_spec.2.2.2.2.2

private lemma orderOf_conj_eq (x g : G) : orderOf (x * g * x⁻¹) = orderOf g :=
  (MulAut.conj x).orderOf_eq g

lemma pRegPart_conj [Finite G] (p : ℕ) (hp : p.Prime) (x g : G) :
    pRegPart p hp (x * g * x⁻¹) = x * pRegPart p hp g * x⁻¹ := by
  have hdec : x * g * x⁻¹ = (x * pRegPart p hp g * x⁻¹) * (x * pPart p hp g * x⁻¹) := by
    calc x * g * x⁻¹ = x * (pRegPart p hp g * pPart p hp g) * x⁻¹ := by
          rw [pRegPart_mul_pPart]
      _ = (x * pRegPart p hp g * x⁻¹) * (x * pPart p hp g * x⁻¹) := by group
  refine (pReg_pPart_unique hp
    (pRegPart_mul_pPart p hp (x * g * x⁻¹)).symm
    (commute_pRegPart_pPart p hp (x * g * x⁻¹))
    (coprime_orderOf_pRegPart p hp (x * g * x⁻¹))
    (exists_pPart_pow_eq_one p hp (x * g * x⁻¹))
    hdec
    (by
      change (x * pRegPart p hp g * x⁻¹) * (x * pPart p hp g * x⁻¹) =
        (x * pPart p hp g * x⁻¹) * (x * pRegPart p hp g * x⁻¹)
      have hc := (commute_pRegPart_pPart p hp g).eq
      calc (x * pRegPart p hp g * x⁻¹) * (x * pPart p hp g * x⁻¹)
          = x * (pRegPart p hp g * pPart p hp g) * x⁻¹ := by group
        _ = x * (pPart p hp g * pRegPart p hp g) * x⁻¹ := by rw [hc]
        _ = (x * pPart p hp g * x⁻¹) * (x * pRegPart p hp g * x⁻¹) := by group)
    (by rw [orderOf_conj_eq]; exact coprime_orderOf_pRegPart p hp g)
    (by
      obtain ⟨k, hk⟩ := exists_pPart_pow_eq_one p hp g
      exact ⟨k, by rw [conj_pow, hk, mul_one, mul_inv_cancel]⟩)).1

lemma pPart_conj [Finite G] (p : ℕ) (hp : p.Prime) (x g : G) :
    pPart p hp (x * g * x⁻¹) = x * pPart p hp g * x⁻¹ := by
  have h1 := pRegPart_mul_pPart p hp (x * g * x⁻¹)
  rw [pRegPart_conj] at h1
  have h2 : (x * pRegPart p hp g * x⁻¹) * (x * pPart p hp g * x⁻¹) = x * g * x⁻¹ := by
    calc (x * pRegPart p hp g * x⁻¹) * (x * pPart p hp g * x⁻¹)
        = x * (pRegPart p hp g * pPart p hp g) * x⁻¹ := by group
      _ = x * g * x⁻¹ := by rw [pRegPart_mul_pPart]
  exact mul_left_cancel (h1.trans h2.symm)

lemma pRegPart_eq_self [Finite G] (p : ℕ) (hp : p.Prime) {s : G} (hs : Nat.Coprime (orderOf s) p) :
    pRegPart p hp s = s :=
  (pReg_pPart_unique hp
    (pRegPart_mul_pPart p hp s).symm (commute_pRegPart_pPart p hp s)
    (coprime_orderOf_pRegPart p hp s) (exists_pPart_pow_eq_one p hp s)
    (mul_one s).symm (Commute.one_right s) hs ⟨0, by simp⟩).1

lemma pPart_eq_one [Finite G] (p : ℕ) (hp : p.Prime) {s : G} (hs : Nat.Coprime (orderOf s) p) :
    pPart p hp s = 1 :=
  (pReg_pPart_unique hp
    (pRegPart_mul_pPart p hp s).symm (commute_pRegPart_pPart p hp s)
    (coprime_orderOf_pRegPart p hp s) (exists_pPart_pow_eq_one p hp s)
    (mul_one s).symm (Commute.one_right s) hs ⟨0, by simp⟩).2

/-- Every subgroup of a `p`-elementary subgroup is `p`-elementary. -/
lemma IsElementary.subgroup [Finite G] {p : ℕ} {H L : Subgroup G}
    (hH : IsElementary p H) (hLH : L ≤ H) : IsElementary p L := by
  rcases hH with ⟨hp, C, P, hCn, hPn, hCcyc, hPp, hinf, hsup, hCcop⟩
  let incl : L →* H := Subgroup.inclusion hLH
  let CL : Subgroup L := C.comap incl
  let PL : Subgroup L := P.comap incl
  refine ⟨hp, CL, PL, hCn.comap incl, hPn.comap incl, ?_, ?_, ?_, ?_, ?_⟩
  · let φ : CL →* C :=
      { toFun := fun x => ⟨incl x.1, x.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have hinj : Function.Injective φ := fun x y h => by
      ext; exact congrArg (fun z : C => (z.1 : G)) h
    exact isCyclic_of_injective φ hinj
  · let φ : PL →* P :=
      { toFun := fun x => ⟨incl x.1, x.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have hinj : Function.Injective φ := fun x y h => by
      ext; exact congrArg (fun z : P => (z.1 : G)) h
    exact hPp.of_injective φ hinj
  · rw [eq_bot_iff]
    intro x ⟨hxC, hxP⟩
    have : incl x ∈ C ⊓ P := ⟨hxC, hxP⟩
    rw [hinf, Subgroup.mem_bot] at this
    exact Subgroup.mem_bot.mpr (Subgroup.inclusion_injective hLH this)
  · rw [eq_top_iff]
    intro x _
    obtain ⟨c, hcC, y, hyP, hxy⟩ := exists_mul_of_normal_sup_eq_top hCn hsup (incl x)
    have hcomm : Commute c y := commute_of_normal_inf_eq_bot hCn hPn hinf hcC hyP
    have hc_cop : Nat.Coprime (orderOf c) p := by
      have hdvd : orderOf c ∣ Nat.card C := by
        have hord_sub : orderOf c = orderOf (⟨c, hcC⟩ : C) := Subgroup.orderOf_coe (⟨c, hcC⟩ : C)
        rw [hord_sub]
        exact orderOf_dvd_natCard _
      exact (hp.coprime_iff_not_dvd.mpr fun h =>
        (hp.coprime_iff_not_dvd.mp hCcop.symm) (h.trans hdvd)).symm
    have hy_pow : ∃ k : ℕ, y ^ (p ^ k) = 1 := by
      obtain ⟨k, hk⟩ := hPp ⟨y, hyP⟩
      refine ⟨k, ?_⟩
      have := congrArg (fun z : P => (z : H)) hk
      simpa using this
    obtain ⟨hc_eq, hy_eq⟩ := pReg_pPart_unique hp hxy hcomm hc_cop hy_pow
      (pRegPart_mul_pPart p hp (incl x)).symm (commute_pRegPart_pPart p hp (incl x))
      (coprime_orderOf_pRegPart p hp (incl x)) (exists_pPart_pow_eq_one p hp (incl x))
    obtain ⟨n₁, hn₁⟩ := Subgroup.mem_zpowers_iff.mp (hc_eq ▸ pRegPart_mem_zpowers p hp (incl x))
    obtain ⟨n₂, hn₂⟩ := Subgroup.mem_zpowers_iff.mp (hy_eq ▸ pPart_mem_zpowers p hp (incl x))
    have hx1 : x ^ n₁ ∈ CL := by
      change incl (x ^ n₁) ∈ C
      rw [map_zpow, hn₁]
      exact hcC
    have hx2 : x ^ n₂ ∈ PL := by
      change incl (x ^ n₂) ∈ P
      rw [map_zpow, hn₂]
      exact hyP
    have hx_eq : x = x ^ n₁ * x ^ n₂ := Subgroup.inclusion_injective hLH <| by
      change incl x = incl (x ^ n₁ * x ^ n₂)
      rw [map_mul, map_zpow, map_zpow, hn₁, hn₂, hxy]
    rw [hx_eq]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hx1) (Subgroup.mem_sup_right hx2)
  · let φ : CL →* C :=
      { toFun := fun x => ⟨incl x.1, x.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have hinj : Function.Injective φ := fun x y h => by
      ext; exact congrArg (fun z : C => (z.1 : G)) h
    have hcard_eq : Nat.card CL = Nat.card φ.range :=
      Nat.card_congr (_root_.Equiv.ofInjective φ hinj)
    have hdvd : Nat.card CL ∣ Nat.card C := by
      rw [hcard_eq]
      exact Subgroup.card_subgroup_dvd_card φ.range
    exact (hp.coprime_iff_not_dvd.mpr fun h =>
      (hp.coprime_iff_not_dvd.mp hCcop.symm) (h.trans hdvd)).symm

/-- Every finite cyclic subgroup `C ≤ G` is `2`-elementary (hence elementary). -/
lemma isElementary_two_of_isCyclic [Finite G] (H : Subgroup G) [IsCyclic H] :
    IsElementary 2 H := by
  have : IsMulCommutative H := inferInstance
  have hcommH : ∀ x y : H, Commute x y := fun x y => IsMulCommutative.is_comm.comm x y
  have hp : Nat.Prime 2 := Nat.prime_two
  let a := (Nat.card H).factorization 2
  let b := Nat.card H / 2 ^ a
  have hdvd : 2 ^ a ∣ Nat.card H := Nat.ordProj_dvd (Nat.card H) 2
  have hmul : 2 ^ a * b = Nat.card H := Nat.mul_div_cancel' hdvd
  have hb_odd : ¬ 2 ∣ b := Nat.not_dvd_ordCompl hp Nat.card_pos.ne'
  have hcop : Nat.Coprime (2 ^ a) b :=
    (hp.coprime_iff_not_dvd.mpr hb_odd).pow_left a
  let C : Subgroup H :=
    { carrier := { x : H | x ^ b = 1 }
      mul_mem' := fun {x y} hx hy => by
        change x ^ b = 1 at hx; change y ^ b = 1 at hy
        change (x * y) ^ b = 1
        rw [(hcommH x y).mul_pow, hx, hy, one_mul]
      one_mem' := by simp
      inv_mem' := fun {x} hx => by
        change x ^ b = 1 at hx; change x⁻¹ ^ b = 1
        rw [inv_pow, hx, inv_one] }
  let P : Subgroup H :=
    { carrier := { x : H | x ^ (2 ^ a) = 1 }
      mul_mem' := fun {x y} hx hy => by
        change x ^ (2 ^ a) = 1 at hx; change y ^ (2 ^ a) = 1 at hy
        change (x * y) ^ (2 ^ a) = 1
        rw [(hcommH x y).mul_pow, hx, hy, one_mul]
      one_mem' := by simp
      inv_mem' := fun {x} hx => by
        change x ^ (2 ^ a) = 1 at hx; change x⁻¹ ^ (2 ^ a) = 1
        rw [inv_pow, hx, inv_one] }
  refine ⟨hp, C, P, Subgroup.normal_of_isMulCommutative C, Subgroup.normal_of_isMulCommutative P,
    inferInstance, ?_, ?_, ?_, ?_⟩
  · intro ⟨x, hx⟩
    refine ⟨a, ?_⟩
    apply Subtype.ext
    exact hx
  · rw [eq_bot_iff]
    intro x ⟨hxC, hxP⟩
    have hd1 : orderOf x ∣ b := orderOf_dvd_of_pow_eq_one hxC
    have hd2 : orderOf x ∣ 2 ^ a := orderOf_dvd_of_pow_eq_one hxP
    exact Subgroup.mem_bot.mpr (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop hd2 hd1))
  · rw [eq_top_iff]
    intro x _
    have hpowH : x ^ Nat.card H = 1 := by
      have : Fintype H := Fintype.ofFinite H
      rw [Nat.card_eq_fintype_card]
      exact pow_card_eq_one
    let u : ℤ := Nat.gcdA (2 ^ a) b
    let v : ℤ := Nat.gcdB (2 ^ a) b
    have hbez : ((2 ^ a : ℕ) : ℤ) * u + (b : ℤ) * v = 1 := by
      have := Nat.gcd_eq_gcd_ab (2 ^ a) b
      rw [hcop.gcd_eq_one] at this
      simpa [u, v] using this.symm
    have hxC : x ^ (((2 ^ a : ℕ) : ℤ) * u) ∈ C := by
      change (x ^ (((2 ^ a : ℕ) : ℤ) * u)) ^ b = 1
      rw [← zpow_natCast, ← zpow_mul]
      have : ((2 ^ a : ℕ) : ℤ) * u * (b : ℤ) = (Nat.card H : ℤ) * u := by
        rw [← hmul]; push_cast; ring
      rw [this, zpow_mul, zpow_natCast, hpowH, one_zpow]
    have hxP : x ^ ((b : ℤ) * v) ∈ P := by
      change (x ^ ((b : ℤ) * v)) ^ (2 ^ a) = 1
      rw [← zpow_natCast, ← zpow_mul]
      have : (b : ℤ) * v * ((2 ^ a : ℕ) : ℤ) = (Nat.card H : ℤ) * v := by
        rw [← hmul]; push_cast; ring
      rw [this, zpow_mul, zpow_natCast, hpowH, one_zpow]
    have hx : x = x ^ (((2 ^ a : ℕ) : ℤ) * u) * x ^ ((b : ℤ) * v) := by
      rw [← zpow_add, hbez, zpow_one]
    rw [hx]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hxC) (Subgroup.mem_sup_right hxP)
  · rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro h2dvd
    have : Fact (Nat.Prime 2) := ⟨hp⟩
    have : Fintype C := Fintype.ofFinite C
    rw [Nat.card_eq_fintype_card] at h2dvd
    obtain ⟨⟨x, hxC⟩, hxord⟩ := exists_prime_orderOf_dvd_card 2 h2dvd
    have hord2 : orderOf x = 2 := by simpa [Subgroup.orderOf_coe] using hxord
    have hd : 2 ∣ b := hord2 ▸ orderOf_dvd_of_pow_eq_one hxC
    exact hb_odd hd

end ElementaryAndPParts

section BrauerInduction

variable {K G : Type*} [Field K] [CharZero K] [Group G] [Fintype G]

omit [CharZero K] [Fintype G] in
/-- Character of `repPi` over a finite index type `ι` is the sum of characters. -/
private lemma character_repPi {ι : Type*} [Fintype ι] {U : ι → Type*}
    [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)] [∀ i, FiniteDimensional K (U i)]
    (τ : ∀ i, Representation K G (U i)) (g : G) :
    (repPi τ).character g = ∑ i : ι, (τ i).character g := by
  classical
  let b : ∀ i, Module.Basis (Fin (Module.finrank K (U i))) K (U i) :=
    fun i => Module.finBasis K (U i)
  let B := Pi.basis b
  rw [Representation.character, LinearMap.trace_eq_matrix_trace K B, Matrix.trace,
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Representation.character, LinearMap.trace_eq_matrix_trace K (b i), Matrix.trace]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Matrix.diag, LinearMap.toMatrix_apply, B]

omit [CharZero K] [Fintype G] in
/-- Character of binary product `τ₁.prod τ₂` is the sum of characters. -/
private lemma character_prod {U₁ U₂ : Type*}
    [AddCommGroup U₁] [Module K U₁] [FiniteDimensional K U₁]
    [AddCommGroup U₂] [Module K U₂] [FiniteDimensional K U₂]
    (τ₁ : Representation K G U₁) (τ₂ : Representation K G U₂) (g : G) :
    (τ₁.prod τ₂).character g = τ₁.character g + τ₂.character g := by
  let b₁ := Module.finBasis K U₁
  let b₂ := Module.finBasis K U₂
  let B := b₁.prod b₂
  rw [Representation.character, LinearMap.trace_eq_matrix_trace K B, Matrix.trace,
    Fintype.sum_sum_type]
  congr 1
  · rw [Representation.character, LinearMap.trace_eq_matrix_trace K b₁, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.diag, LinearMap.toMatrix_apply, B]
  · rw [Representation.character, LinearMap.trace_eq_matrix_trace K b₂, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.diag, LinearMap.toMatrix_apply, B]

/-- Helper: complementary subrepresentations give a product decomposition. -/
private noncomputable def equivProdOfIsCompl {U : Type*} [AddCommGroup U] [Module K U]
    {τ : Representation K G U} {A B : Subrepresentation τ} (hAB : IsCompl A B) :
    τ.Equiv (A.toRepresentation.prod B.toRepresentation) := by
  have hABm : IsCompl A.toSubmodule B.toSubmodule :=
    ⟨by rw [disjoint_iff]; exact congrArg Subrepresentation.toSubmodule hAB.disjoint.eq_bot,
     by rw [codisjoint_iff]; exact congrArg Subrepresentation.toSubmodule hAB.codisjoint.eq_top⟩
  let eLin : (A.toSubmodule × B.toSubmodule) ≃ₗ[K] U :=
    Submodule.prodEquivOfIsCompl A.toSubmodule B.toSubmodule hABm
  refine (Representation.Equiv.mk eLin fun g => ?_).symm
  apply LinearMap.ext
  rintro ⟨a, b⟩
  change τ g a.1 + τ g b.1 = τ g (a.1 + b.1)
  exact (map_add (τ g) a.1 b.1).symm

omit [CharZero K] [Fintype G] in
/-- Helper: `finrank K (IntertwiningMap σ -)` is additive under products and invariant under iso. -/
private lemma finrank_intertwining_prod {W X Y : Type*}
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
    (σ : Representation K G W) (α : Representation K G X) (β : Representation K G Y) :
    Module.finrank K (IntertwiningMap σ (α.prod β)) =
      Module.finrank K (IntertwiningMap σ α) + Module.finrank K (IntertwiningMap σ β) := by
  let eProd : IntertwiningMap σ (α.prod β) ≃ₗ[K]
      (IntertwiningMap σ α × IntertwiningMap σ β) :=
    { toFun := fun l =>
        ({ toLinearMap := (LinearMap.fst K X Y).comp l.toLinearMap
           isIntertwining' := fun g => by
            apply LinearMap.ext; intro v
            exact congrArg Prod.fst (congrArg (fun t => t v) (l.isIntertwining' g)) },
         { toLinearMap := (LinearMap.snd K X Y).comp l.toLinearMap
           isIntertwining' := fun g => by
            apply LinearMap.ext; intro v
            exact congrArg Prod.snd (congrArg (fun t => t v) (l.isIntertwining' g)) })
      invFun := fun p =>
        { toLinearMap := LinearMap.prod p.1.toLinearMap p.2.toLinearMap
          isIntertwining' := fun g => by
            apply LinearMap.ext; intro v
            exact Prod.ext (congrArg (fun t => t v) (p.1.isIntertwining' g))
              (congrArg (fun t => t v) (p.2.isIntertwining' g)) }
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => by ext v <;> rfl
      right_inv := fun _ => by ext v <;> rfl }
  rw [eProd.finrank_eq, Module.finrank_prod]

omit [CharZero K] [Fintype G] in
private lemma finrank_intertwining_congr_right {W X Y : Type*}
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
    (σ : Representation K G W) {α : Representation K G X} {β : Representation K G Y}
    (e : α.Equiv β) :
    Module.finrank K (IntertwiningMap σ α) = Module.finrank K (IntertwiningMap σ β) := by
  let eHom : IntertwiningMap σ α ≃ₗ[K] IntertwiningMap σ β :=
    { toFun := fun l => e.toIntertwiningMap.comp l
      invFun := fun l => e.symm.toIntertwiningMap.comp l
      map_add' := fun _ _ => by ext v; exact map_add e _ _
      map_smul' := fun _ _ => by ext v; exact map_smul e _ _
      left_inv := fun l => by ext v; exact e.toLinearEquiv.symm_apply_apply (l v)
      right_inv := fun l => by ext v; exact e.toLinearEquiv.apply_symm_apply (l v) }
  exact eHom.finrank_eq

/-- Standard-representation induction core for Maschke isomorphism criterion. -/
private theorem equiv_of_finrank_intertwining_eq_std :
    ∀ (m : ℕ) (r₁ r₂ : StdRep K G),
      r₁.dim = m →
      (∀ (d : ℕ) (σ : Representation K G (Fin d → K)),
        Module.finrank K (IntertwiningMap σ r₁.ρ) = Module.finrank K (IntertwiningMap σ r₂.ρ)) →
      Nonempty (r₁.ρ.Equiv r₂.ρ) := by
  classical
  have : NeZero (Nat.card G : K) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro r₁ r₂ hm hfin
    by_cases hm0 : m = 0
    · subst hm0
      have hdim1 : r₁.dim = 0 := hm
      have : Subsingleton (Fin r₁.dim → K) := by rw [hdim1]; infer_instance
      have h2zero : r₂.dim = 0 := by
        by_contra h2ne
        have hpos : 0 < Module.finrank K (Fin r₂.dim → K) := by
          rw [Module.finrank_fin_fun]; exact Nat.pos_of_ne_zero h2ne
        have : Nontrivial (Fin r₂.dim → K) := Module.nontrivial_of_finrank_pos hpos
        have h10 : Module.finrank K (IntertwiningMap r₂.ρ r₁.ρ) = 0 := by
          have : Subsingleton (IntertwiningMap r₂.ρ r₁.ρ) :=
            ⟨fun f g => by apply IntertwiningMap.ext; apply LinearMap.ext; intro x; exact Subsingleton.elim _ _⟩
          exact Module.finrank_zero_of_subsingleton
        have h2pos : 0 < Module.finrank K (IntertwiningMap r₂.ρ r₂.ρ) := by
          let idMap : IntertwiningMap r₂.ρ r₂.ρ :=
            { toLinearMap := LinearMap.id, isIntertwining' := fun _ => rfl }
          have hne0 : idMap ≠ 0 := by
            intro h0
            obtain ⟨u, hu⟩ := exists_ne (0 : Fin r₂.dim → K)
            have := congrArg (fun f => f u) h0
            exact hu this
          have : Nontrivial (IntertwiningMap r₂.ρ r₂.ρ) := ⟨⟨idMap, 0, hne0⟩⟩
          exact Module.finrank_pos
        have heq := hfin r₂.dim r₂.ρ
        omega
      have : Subsingleton (Fin r₂.dim → K) := by rw [h2zero]; infer_instance
      exact ⟨Representation.Equiv.mk
        { toFun := fun _ => 0, invFun := fun _ => 0,
          map_add' := fun _ _ => Subsingleton.elim _ _,
          map_smul' := fun _ _ => Subsingleton.elim _ _,
          left_inv := fun _ => Subsingleton.elim _ _,
          right_inv := fun _ => Subsingleton.elim _ _ }
        fun _ => by apply LinearMap.ext; intro _; exact Subsingleton.elim _ _⟩
    · have hdim1 : Module.finrank K (Fin r₁.dim → K) = m := by rw [Module.finrank_fin_fun, hm]
      have hpos : 0 < Module.finrank K (Fin r₁.dim → K) := hdim1 ▸ Nat.pos_of_ne_zero hm0
      have hex_min : ∃ S : Subrepresentation r₁.ρ, S ≠ ⊥ ∧
          ∀ T : Subrepresentation r₁.ρ, T < S → T = ⊥ := by
        let P : ℕ → Prop := fun d => ∃ S : Subrepresentation r₁.ρ, S ≠ ⊥ ∧ Module.finrank K S.toSubmodule = d
        have hP : ∃ d, P d := ⟨m, ⊤, fun h => by
          have htop : (⊤ : Submodule K (Fin r₁.dim → K)) = ⊥ :=
            congrArg Subrepresentation.toSubmodule h
          have : Module.finrank K (Fin r₁.dim → K) = 0 := by rw [← finrank_top, htop, finrank_bot]
          omega, by rw [show (⊤ : Subrepresentation r₁.ρ).toSubmodule = ⊤ from rfl, finrank_top, hdim1]⟩
        obtain ⟨S, hSbot, hSdim⟩ := Nat.find_spec hP
        refine ⟨S, hSbot, fun T hTS => ?_⟩
        by_contra hTbot
        have hTlt : Module.finrank K T.toSubmodule < Nat.find hP := by
          rw [← hSdim]
          have hsub : T.toSubmodule < S.toSubmodule := lt_of_le_of_ne hTS.le fun heq =>
            hTS.ne (Subrepresentation.toSubmodule_injective heq)
          exact Submodule.finrank_lt_finrank_of_lt hsub
        exact Nat.find_min hP hTlt ⟨T, hTbot, rfl⟩
      obtain ⟨S, hSbot, hSmin⟩ := hex_min
      have hS_nt : Nontrivial (Subrepresentation S.toRepresentation) := by
        refine ⟨⊥, ⊤, fun h => hSbot ?_⟩
        have htop : (⊤ : Submodule K S.toSubmodule) = ⊥ :=
          congrArg Subrepresentation.toSubmodule h.symm
        have hfin0 : Module.finrank K S.toSubmodule = 0 := by
          rw [← finrank_top, htop, finrank_bot]
        exact Subrepresentation.toSubmodule_injective (Submodule.finrank_eq_zero.mp hfin0)
      have : IsIrreducible S.toRepresentation := by
        refine ⟨fun T => ?_⟩
        let T' : Subrepresentation r₁.ρ :=
          { toSubmodule := T.toSubmodule.map S.toSubmodule.subtype
            apply_mem_toSubmodule := fun g v hv => by
              rcases hv with ⟨u, hu, rfl⟩
              exact ⟨S.toRepresentation g u, T.apply_mem_toSubmodule g hu, rfl⟩ }
        have hT'le : T' ≤ S := fun v hv => by rcases hv with ⟨u, _, rfl⟩; exact u.2
        rcases eq_or_lt_of_le hT'le with heq | hlt
        · right
          apply Subrepresentation.toSubmodule_injective
          change T.toSubmodule = ⊤
          rw [eq_top_iff]
          intro u _
          have hu : u.1 ∈ T'.toSubmodule := by rw [heq]; exact u.2
          rcases hu with ⟨w, hw, hwu⟩
          have hwu' : w = u := Subtype.ext hwu
          exact hwu' ▸ hw
        · left
          have hT'bot := hSmin T' hlt
          apply Subrepresentation.toSubmodule_injective
          change T.toSubmodule = ⊥
          rw [eq_bot_iff]
          intro u hu
          have hT'sub : T'.toSubmodule = ⊥ := congrArg Subrepresentation.toSubmodule hT'bot
          have hu' : u.1 ∈ (⊥ : Submodule K (Fin r₁.dim → K)) := hT'sub ▸ ⟨u, hu, rfl⟩
          exact (Submodule.mem_bot K).mpr (Subtype.ext ((Submodule.mem_bot K).mp hu'))
      obtain ⟨Sc, hSc⟩ := exists_isCompl S
      let sS := K0Rep.toStdRep S.toRepresentation
      let eS := K0Rep.equivToStdRep S.toRepresentation
      have hSpos : 0 < Module.finrank K S.toSubmodule := by
        by_contra hle
        exact hSbot (Subrepresentation.toSubmodule_injective
          (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_not_pos hle)))
      have hHom1_pos : 0 < Module.finrank K (IntertwiningMap sS.ρ r₁.ρ) := by
        let inclS : IntertwiningMap sS.ρ r₁.ρ :=
          { toLinearMap := S.toSubmodule.subtype.comp eS.symm.toLinearMap
            isIntertwining' := fun g => by
              apply LinearMap.ext; intro x
              exact congrArg Subtype.val
                (congrArg (fun l => l x) (eS.symm.toIntertwiningMap.isIntertwining' g)) }
        have hincl_ne : inclS ≠ 0 := by
          intro h0
          have : Nontrivial S.toSubmodule := Module.nontrivial_of_finrank_pos hSpos
          obtain ⟨u, hu⟩ := exists_ne (0 : S.toSubmodule)
          have h1 := congrArg (fun f => f (eS u)) h0
          change (eS.symm (eS u) : Fin r₁.dim → K) = 0 at h1
          have h2 : eS.symm (eS u) = u := eS.toLinearEquiv.symm_apply_apply u
          rw [h2] at h1
          exact hu (Subtype.ext h1)
        have : Nontrivial (IntertwiningMap sS.ρ r₁.ρ) := ⟨⟨inclS, 0, hincl_ne⟩⟩
        exact Module.finrank_pos
      have hHom2_pos : 0 < Module.finrank K (IntertwiningMap sS.ρ r₂.ρ) := by
        rw [← hfin sS.dim sS.ρ]; exact hHom1_pos
      have : Nontrivial (IntertwiningMap sS.ρ r₂.ρ) := Module.nontrivial_of_finrank_pos hHom2_pos
      obtain ⟨f₀, hf₀⟩ := exists_ne (0 : IntertwiningMap sS.ρ r₂.ρ)
      let f : IntertwiningMap S.toRepresentation r₂.ρ := f₀.comp eS.toIntertwiningMap
      have hf_ne : f ≠ 0 := by
        intro h0
        apply hf₀
        apply IntertwiningMap.ext; apply LinearMap.ext; intro x
        have h1 := congrArg (fun l => l (eS.symm x)) h0
        change f₀ (eS (eS.symm x)) = 0 at h1
        have h2 : eS (eS.symm x) = x := eS.toLinearEquiv.apply_symm_apply x
        rwa [h2] at h1
      have hf_inj : Function.Injective f :=
        (IsIrreducible.injective_or_eq_zero f).resolve_right hf_ne
      let S₂ : Subrepresentation r₂.ρ := f.range
      let eSS₂ : S.toRepresentation.Equiv S₂.toRepresentation :=
        Representation.Equiv.mk (LinearEquiv.ofInjective f.toLinearMap hf_inj) fun g => by
          apply LinearMap.ext; intro u
          apply Subtype.ext
          exact congrArg (fun l => l u) (f.isIntertwining' g)
      obtain ⟨Sc₂, hSc₂⟩ := exists_isCompl S₂
      let eSplit₁ := equivProdOfIsCompl hSc
      let eSplit₂ := equivProdOfIsCompl hSc₂
      let sSc := K0Rep.toStdRep Sc.toRepresentation
      let eSc_std := K0Rep.equivToStdRep Sc.toRepresentation
      let sSc₂ := K0Rep.toStdRep Sc₂.toRepresentation
      let eSc₂_std := K0Rep.equivToStdRep Sc₂.toRepresentation
      have hfinSc : ∀ (d : ℕ) (σ : Representation K G (Fin d → K)),
          Module.finrank K (IntertwiningMap σ sSc.ρ) =
            Module.finrank K (IntertwiningMap σ sSc₂.ρ) := by
        intro d σ
        have h1 := (finrank_intertwining_congr_right σ eSplit₁).trans
          (finrank_intertwining_prod σ S.toRepresentation Sc.toRepresentation)
        have h2 := (finrank_intertwining_congr_right σ eSplit₂).trans
          (finrank_intertwining_prod σ S₂.toRepresentation Sc₂.toRepresentation)
        have hS := finrank_intertwining_congr_right σ eSS₂
        have hc1 : Module.finrank K (IntertwiningMap σ Sc.toRepresentation) =
            Module.finrank K (IntertwiningMap σ sSc.ρ) :=
          finrank_intertwining_congr_right σ eSc_std
        have hc2 : Module.finrank K (IntertwiningMap σ Sc₂.toRepresentation) =
            Module.finrank K (IntertwiningMap σ sSc₂.ρ) :=
          finrank_intertwining_congr_right σ eSc₂_std
        have htot := hfin d σ
        omega
      have hSc_lt : sSc.dim < m := by
        have hdim : m = Module.finrank K S.toSubmodule + Module.finrank K Sc.toSubmodule := by
          rw [← hdim1, eSplit₁.toLinearEquiv.finrank_eq, Module.finrank_prod]
        change Module.finrank K Sc.toSubmodule < m
        omega
      obtain ⟨eSc_inner⟩ := ih sSc.dim hSc_lt sSc sSc₂ rfl hfinSc
      let eSc : Sc.toRepresentation.Equiv Sc₂.toRepresentation :=
        eSc_std.trans (eSc_inner.trans eSc₂_std.symm)
      let eProd : (S.toRepresentation.prod Sc.toRepresentation).Equiv
          (S₂.toRepresentation.prod Sc₂.toRepresentation) :=
        Representation.Equiv.mk (eSS₂.toLinearEquiv.prodCongr eSc.toLinearEquiv) fun g => by
          apply LinearMap.ext; rintro ⟨a, b⟩
          exact Prod.ext
            (congrArg (fun l => l a) (eSS₂.toIntertwiningMap.isIntertwining' g))
            (congrArg (fun l => l b) (eSc.toIntertwiningMap.isIntertwining' g))
      exact ⟨eSplit₁.trans (eProd.trans eSplit₂.symm)⟩

/-- Character-based Maschke isomorphism criterion over ANY characteristic-0 field `K`:
if `finrank K (IntertwiningMap σ ρ₁) = finrank K (IntertwiningMap σ ρ₂)` for every standard
representation `σ`, then `ρ₁ ≃ ρ₂`. -/
theorem equiv_of_finrank_intertwining_eq
    {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    (ρ₁ : Representation K G V₁) (ρ₂ : Representation K G V₂)
    (h : ∀ (n : ℕ) (σ : Representation K G (Fin n → K)),
      Module.finrank K (IntertwiningMap σ ρ₁) = Module.finrank K (IntertwiningMap σ ρ₂)) :
    Nonempty (ρ₁.Equiv ρ₂) := by
  let e₁ := K0Rep.equivToStdRep ρ₁
  let e₂ := K0Rep.equivToStdRep ρ₂
  have hstd : ∀ (d : ℕ) (σ : Representation K G (Fin d → K)),
      Module.finrank K (IntertwiningMap σ (K0Rep.toStdRep ρ₁).ρ) =
        Module.finrank K (IntertwiningMap σ (K0Rep.toStdRep ρ₂).ρ) := fun d σ => by
    rw [← finrank_intertwining_congr_right σ e₁, ← finrank_intertwining_congr_right σ e₂]
    exact h d σ
  obtain ⟨e⟩ := equiv_of_finrank_intertwining_eq_std _ (K0Rep.toStdRep ρ₁) (K0Rep.toStdRep ρ₂) rfl hstd
  exact ⟨e₁.trans (e.trans e₂.symm)⟩

/-- Over ANY field `K` of characteristic `0`, two finite-dimensional `K[G]`-representations with
the same character are isomorphic. -/
theorem equiv_of_character_eq
    {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    (ρ₁ : Representation K G V₁) (ρ₂ : Representation K G V₂)
    (hchar : ρ₁.character = ρ₂.character) :
    Nonempty (ρ₁.Equiv ρ₂) := by
  have : Invertible (Nat.card G : K) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  refine equiv_of_finrank_intertwining_eq ρ₁ ρ₂ fun d σ => ?_
  apply Nat.cast_injective (R := K)
  rw [← Representation.card_inv_mul_sum_char_mul_char_eq_finrank σ ρ₁,
    ← Representation.card_inv_mul_sum_char_mul_char_eq_finrank σ ρ₂, hchar]

/-- **Mackey's double-coset formula** for the pointwise product of two induced 1-dimensional
characters `inducedOneDimChar H₁ χ₁ * inducedOneDimChar H₂ χ₂`. -/
lemma inducedOneDimChar_mul (H₁ H₂ : Subgroup G) (χ₁ : H₁ →* Kˣ) (χ₂ : H₂ →* Kˣ) :
    ∃ (ι : Type) (_ : Fintype ι) (L : ι → Subgroup G) (μ : ∀ i, L i →* Kˣ),
      (∀ i, L i ≤ H₁) ∧
      (fun g => inducedOneDimChar H₁ χ₁ g * inducedOneDimChar H₂ χ₂ g) =
        fun g => ∑ i : ι, inducedOneDimChar (L i) (μ i) g := by
  classical
  let act : MulAction (H₁ × H₂) G :=
    { smul := fun h s => (h.1 : G) * s * (h.2 : G)⁻¹
      one_smul := fun s => by change (1 : G) * s * (1 : G)⁻¹ = s; group
      mul_smul := fun h k s => by
        change ((h.1 * k.1 : H₁) : G) * s * ((h.2 * k.2 : H₂) : G)⁻¹ =
          (h.1 : G) * ((k.1 : G) * s * (k.2 : G)⁻¹) * (h.2 : G)⁻¹
        simp only [Subgroup.coe_mul, mul_inv_rev]
        group }
  let rel := MulAction.orbitRel (H₁ × H₂) G
  let Q := Quotient rel
  have : Fintype Q := Fintype.ofFinite Q
  let Ls : G → Subgroup G := fun s => H₁ ⊓ H₂.map (MulAut.conj s).toMonoidHom
  have hLs_le : ∀ s : G, Ls s ≤ H₁ := fun _ => inf_le_left
  have hconj_mem : ∀ (s : G) (x : Ls s), s⁻¹ * x.1 * s ∈ H₂ := fun s x => by
    rcases x.2.2 with ⟨y, hy, hyx⟩
    have : s⁻¹ * x.1 * s = y := by
      rw [← hyx]; change s⁻¹ * (s * y * s⁻¹) * s = y; group
    rwa [this]
  let μs : ∀ s : G, Ls s →* Kˣ := fun s =>
    { toFun := fun x => χ₁ ⟨x.1, x.2.1⟩ * χ₂ ⟨s⁻¹ * x.1 * s, hconj_mem s x⟩
      map_one' := by
        have h1 : (⟨(1 : G), (Ls s).one_mem.1⟩ : H₁) = 1 := rfl
        have h2 : (⟨s⁻¹ * 1 * s, hconj_mem s 1⟩ : H₂) = 1 := by ext; simp
        change χ₁ ⟨(1 : G), (Ls s).one_mem.1⟩ * χ₂ ⟨s⁻¹ * 1 * s, hconj_mem s 1⟩ = 1
        rw [h1, h2, map_one, map_one, mul_one]
      map_mul' := fun a b => by
        have h1 : (⟨(a * b : Ls s).1, (a * b).2.1⟩ : H₁) = ⟨a.1, a.2.1⟩ * ⟨b.1, b.2.1⟩ := rfl
        have h2 : (⟨s⁻¹ * (a * b : Ls s).1 * s, hconj_mem s (a * b)⟩ : H₂) =
            ⟨s⁻¹ * a.1 * s, hconj_mem s a⟩ * ⟨s⁻¹ * b.1 * s, hconj_mem s b⟩ := by
          ext; change s⁻¹ * (a.1 * b.1) * s = (s⁻¹ * a.1 * s) * (s⁻¹ * b.1 * s); group
        change χ₁ ⟨(a * b : Ls s).1, (a * b).2.1⟩ * χ₂ ⟨s⁻¹ * (a * b : Ls s).1 * s, hconj_mem s (a * b)⟩ = _
        rw [h1, h2, map_mul, map_mul]
        exact mul_mul_mul_comm _ _ _ _ }
  have hconst : ∀ (h : H₁ × H₂) (s : G) (g : G),
      inducedOneDimChar (Ls (h • s)) (μs (h • s)) g = inducedOneDimChar (Ls s) (μs s) g := by
    intro ⟨h₁, h₂⟩ s g
    have hL_eq : Ls ((h₁, h₂) • s) = (Ls s).map (MulAut.conj (h₁ : G)).toMonoidHom := by
      ext z
      change (z ∈ H₁ ∧ z ∈ H₂.map (MulAut.conj ((h₁ : G) * s * (h₂ : G)⁻¹)).toMonoidHom) ↔
        z ∈ (Ls s).map (MulAut.conj (h₁ : G)).toMonoidHom
      constructor
      · rintro ⟨hz1, ⟨y, hy, rfl⟩⟩
        refine ⟨s * ((h₂ : G)⁻¹ * y * h₂) * s⁻¹, ⟨?_, ?_⟩, ?_⟩
        · have hmem : (h₁ : G)⁻¹ * ((MulAut.conj ((h₁ : G) * s * (h₂ : G)⁻¹)) y) * h₁ ∈ H₁ :=
            H₁.mul_mem (H₁.mul_mem (H₁.inv_mem h₁.2) hz1) h₁.2
          have heq : (h₁ : G)⁻¹ * ((MulAut.conj ((h₁ : G) * s * (h₂ : G)⁻¹)) y) * h₁ =
              s * ((h₂ : G)⁻¹ * y * h₂) * s⁻¹ := by
            change (h₁ : G)⁻¹ * (((h₁ : G) * s * (h₂ : G)⁻¹) * y * ((h₁ : G) * s * (h₂ : G)⁻¹)⁻¹) * h₁ = _
            group
          rwa [← heq]
        · exact ⟨(h₂ : G)⁻¹ * y * h₂, H₂.mul_mem (H₂.mul_mem (H₂.inv_mem h₂.2) hy) h₂.2, rfl⟩
        · change (h₁ : G) * (s * ((h₂ : G)⁻¹ * y * h₂) * s⁻¹) * (h₁ : G)⁻¹ =
            ((h₁ : G) * s * (h₂ : G)⁻¹) * y * ((h₁ : G) * s * (h₂ : G)⁻¹)⁻¹
          group
      · rintro ⟨w, ⟨hw1, ⟨y, hy, rfl⟩⟩, rfl⟩
        refine ⟨H₁.mul_mem (H₁.mul_mem h₁.2 hw1) (H₁.inv_mem h₁.2),
          ⟨(h₂ : G) * y * (h₂ : G)⁻¹, H₂.mul_mem (H₂.mul_mem h₂.2 hy) (H₂.inv_mem h₂.2), ?_⟩⟩
        change ((h₁ : G) * s * (h₂ : G)⁻¹) * ((h₂ : G) * y * (h₂ : G)⁻¹) * ((h₁ : G) * s * (h₂ : G)⁻¹)⁻¹ =
          (h₁ : G) * (s * y * s⁻¹) * (h₁ : G)⁻¹
        group
    have hcard : Nat.card (Ls ((h₁, h₂) • s)) = Nat.card (Ls s) := by
      rw [hL_eq]
      exact Nat.card_congr
        { toFun := fun z =>
            ⟨(h₁ : G)⁻¹ * z.1 * h₁, by
              rcases z.2 with ⟨w, hw, hwz⟩
              have : (h₁ : G)⁻¹ * z.1 * h₁ = w := by
                rw [← hwz]; change (h₁ : G)⁻¹ * ((h₁ : G) * w * (h₁ : G)⁻¹) * h₁ = w; group
              rwa [this]⟩
          invFun := fun w => ⟨MulAut.conj (h₁ : G) w.1, ⟨w.1, w.2, rfl⟩⟩
          left_inv := fun z => by
            ext; change (h₁ : G) * ((h₁ : G)⁻¹ * z.1 * h₁) * (h₁ : G)⁻¹ = z.1; group
          right_inv := fun w => by
            ext; change (h₁ : G)⁻¹ * ((h₁ : G) * w.1 * (h₁ : G)⁻¹) * h₁ = w.1; group }
    unfold inducedOneDimChar inducedChar
    rw [hcard]
    congr 1
    refine Fintype.sum_equiv (_root_.Equiv.mulLeft (h₁ : G)⁻¹) _ _ fun x => ?_
    have hconj : ((h₁ : G)⁻¹ * x) * g * ((h₁ : G)⁻¹ * x)⁻¹ = (h₁ : G)⁻¹ * (x * g * x⁻¹) * h₁ := by
      group
    have hiff : x * g * x⁻¹ ∈ Ls ((h₁, h₂) • s) ↔
        ((h₁ : G)⁻¹ * x) * g * ((h₁ : G)⁻¹ * x)⁻¹ ∈ Ls s := by
      rw [hL_eq, hconj]
      constructor
      · rintro ⟨w, hw, hwz⟩
        have : (h₁ : G)⁻¹ * (x * g * x⁻¹) * h₁ = w := by
          rw [← hwz]; change (h₁ : G)⁻¹ * ((h₁ : G) * w * (h₁ : G)⁻¹) * h₁ = w; group
        rwa [this]
      · intro hw
        refine ⟨_, hw, ?_⟩
        change (h₁ : G) * ((h₁ : G)⁻¹ * (x * g * x⁻¹) * h₁) * (h₁ : G)⁻¹ = x * g * x⁻¹
        group
    change (if hx : x * g * x⁻¹ ∈ Ls ((h₁, h₂) • s) then
        ((μs ((h₁, h₂) • s) ⟨x * g * x⁻¹, hx⟩ : Kˣ) : K) else 0) =
      if hx' : ((h₁ : G)⁻¹ * x) * g * ((h₁ : G)⁻¹ * x)⁻¹ ∈ Ls s then
        ((μs s ⟨((h₁ : G)⁻¹ * x) * g * ((h₁ : G)⁻¹ * x)⁻¹, hx'⟩ : Kˣ) : K) else 0
    by_cases hx : x * g * x⁻¹ ∈ Ls ((h₁, h₂) • s)
    · have hx' : ((h₁ : G)⁻¹ * x) * g * ((h₁ : G)⁻¹ * x)⁻¹ ∈ Ls s := hiff.mp hx
      simp only [hx, hx', ↓reduceDIte]
      congr 1
      simp only [μs, MonoidHom.coe_mk, OneHom.coe_mk]
      have hχ₁ : χ₁ ⟨x * g * x⁻¹, hx.1⟩ =
          χ₁ ⟨((h₁ : G)⁻¹ * x) * g * ((h₁ : G)⁻¹ * x)⁻¹, hx'.1⟩ := by
        have heq : (⟨((h₁ : G)⁻¹ * x) * g * ((h₁ : G)⁻¹ * x)⁻¹, hx'.1⟩ : H₁) =
            h₁⁻¹ * ⟨x * g * x⁻¹, hx.1⟩ * h₁ := by
          ext
          change ((h₁ : G)⁻¹ * x) * g * ((h₁ : G)⁻¹ * x)⁻¹ = (h₁ : G)⁻¹ * (x * g * x⁻¹) * h₁
          group
        rw [heq, map_mul, map_mul, map_inv]
        symm
        rw [mul_right_comm, inv_mul_cancel, one_mul]
      have hχ₂ : χ₂ ⟨(((h₁, h₂) • s)⁻¹ * (x * g * x⁻¹) * ((h₁, h₂) • s)), hconj_mem _ ⟨_, hx⟩⟩ =
          χ₂ ⟨s⁻¹ * (((h₁ : G)⁻¹ * x) * g * ((h₁ : G)⁻¹ * x)⁻¹) * s, hconj_mem _ ⟨_, hx'⟩⟩ := by
        have heq : (⟨(((h₁, h₂) • s)⁻¹ * (x * g * x⁻¹) * ((h₁, h₂) • s)), hconj_mem _ ⟨_, hx⟩⟩ : H₂) =
            h₂ * ⟨s⁻¹ * (((h₁ : G)⁻¹ * x) * g * ((h₁ : G)⁻¹ * x)⁻¹) * s, hconj_mem _ ⟨_, hx'⟩⟩ * h₂⁻¹ := by
          ext
          change ((h₁ : G) * s * (h₂ : G)⁻¹)⁻¹ * (x * g * x⁻¹) * ((h₁ : G) * s * (h₂ : G)⁻¹) =
            (h₂ : G) * (s⁻¹ * (((h₁ : G)⁻¹ * x) * g * ((h₁ : G)⁻¹ * x)⁻¹) * s) * (h₂ : G)⁻¹
          group
        rw [heq, map_mul, map_mul, map_inv]
        rw [mul_right_comm, mul_inv_cancel, one_mul]
      rw [hχ₁, hχ₂]
    · have hx' : ¬ ((h₁ : G)⁻¹ * x) * g * ((h₁ : G)⁻¹ * x)⁻¹ ∈ Ls s := mt hiff.mpr hx
      simp only [hx, hx', ↓reduceDIte]
  have horbit_card : ∀ s : G,
      (Nat.card (MulAction.orbit (H₁ × H₂) s) : K) * (Nat.card (Ls s) : K) =
        (Nat.card H₁ : K) * (Nat.card H₂ : K) := by
    intro s
    have hstab : Nat.card (MulAction.stabilizer (H₁ × H₂) s) = Nat.card (Ls s) := by
      refine Nat.card_congr
        { toFun := fun p => ⟨p.1.1.1, ⟨p.1.1.2, ⟨p.1.2.1, p.1.2.2, by
            have hp : (p.1.1 : G) * s * (p.1.2 : G)⁻¹ = s := p.2
            change s * (p.1.2 : G) * s⁻¹ = (p.1.1 : G)
            have h1 : (p.1.1 : G) * s = s * (p.1.2 : G) := by
              calc (p.1.1 : G) * s = ((p.1.1 : G) * s * (p.1.2 : G)⁻¹) * (p.1.2 : G) := by group
                _ = s * (p.1.2 : G) := by rw [hp]
            rw [← h1]; group⟩⟩⟩
          invFun := fun z =>
            ⟨(⟨z.1, z.2.1⟩, ⟨s⁻¹ * z.1 * s, hconj_mem s z⟩), by
              change z.1 * s * (s⁻¹ * z.1 * s)⁻¹ = s; group⟩
          left_inv := fun p => by
            ext
            · rfl
            · change s⁻¹ * (p.1.1 : G) * s = (p.1.2 : G)
              have hp : (p.1.1 : G) * s * (p.1.2 : G)⁻¹ = s := p.2
              calc s⁻¹ * (p.1.1 : G) * s = s⁻¹ * ((p.1.1 : G) * s * (p.1.2 : G)⁻¹) * (p.1.2 : G) := by
                    group
                _ = s⁻¹ * s * (p.1.2 : G) := by rw [hp]
                _ = (p.1.2 : G) := by group
          right_inv := fun z => by ext; rfl }
    have horb := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (H₁ × H₂) s
    simp_rw [← Nat.card_eq_fintype_card] at horb
    rw [hstab, Nat.card_prod] at horb
    exact_mod_cast horb
  let eqQ : Fin (Fintype.card Q) ≃ Q := (Fintype.equivFin Q).symm
  refine ⟨Fin (Fintype.card Q), inferInstance,
    fun i => Ls (Quotient.out (eqQ i)),
    fun i => μs (Quotient.out (eqQ i)),
    fun i => hLs_le _, ?_⟩
  ext g
  have hH₁_ne : (Nat.card H₁ : K) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hH₂_ne : (Nat.card H₂ : K) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hprod : inducedOneDimChar H₁ χ₁ g * inducedOneDimChar H₂ χ₂ g =
      ((Nat.card H₁ : K) * (Nat.card H₂ : K))⁻¹ *
        ∑ s : G, (Nat.card (Ls s) : K) * inducedOneDimChar (Ls s) (μs s) g := by
    unfold inducedOneDimChar inducedChar
    have hL_ne : ∀ s : G, (Nat.card (Ls s) : K) ≠ 0 := fun _ =>
      Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    simp_rw [mul_inv_cancel_left₀ (hL_ne _)]
    rw [mul_mul_mul_comm, ← mul_inv, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    congr 1
    let chg : G × G ≃ G × G :=
      { toFun := fun p => (p.1 * p.2⁻¹, p.1)
        invFun := fun p => (p.2, p.1⁻¹ * p.2)
        left_inv := fun ⟨x, y⟩ => by ext <;> simp
        right_inv := fun ⟨s, x⟩ => by ext <;> simp }
    rw [Fintype.sum_equiv chg _ (fun p : G × G =>
      if hx : p.2 * g * p.2⁻¹ ∈ Ls p.1 then ((μs p.1 ⟨p.2 * g * p.2⁻¹, hx⟩ : Kˣ) : K) else 0)]
    · rw [Fintype.sum_prod_type]
    · rintro ⟨x, y⟩
      have hiff : (x * g * x⁻¹ ∈ H₁ ∧ y * g * y⁻¹ ∈ H₂) ↔
          x * g * x⁻¹ ∈ Ls (x * y⁻¹) := by
        constructor
        · rintro ⟨hx1, hy2⟩
          refine ⟨hx1, ⟨y * g * y⁻¹, hy2, ?_⟩⟩
          change (x * y⁻¹) * (y * g * y⁻¹) * (x * y⁻¹)⁻¹ = x * g * x⁻¹; group
        · rintro ⟨hx1, ⟨w, hw, hwx⟩⟩
          refine ⟨hx1, ?_⟩
          have hwx' : (x * y⁻¹) * w * (x * y⁻¹)⁻¹ = x * g * x⁻¹ := hwx
          have : y * g * y⁻¹ = w := by
            calc y * g * y⁻¹ = (x * y⁻¹)⁻¹ * (x * g * x⁻¹) * (x * y⁻¹) := by group
              _ = (x * y⁻¹)⁻¹ * ((x * y⁻¹) * w * (x * y⁻¹)⁻¹) * (x * y⁻¹) := by rw [← hwx']
              _ = w := by group
          rwa [this]
      change (if hx : x * g * x⁻¹ ∈ H₁ then ((χ₁ ⟨x * g * x⁻¹, hx⟩ : Kˣ) : K) else 0) *
          (if hy : y * g * y⁻¹ ∈ H₂ then ((χ₂ ⟨y * g * y⁻¹, hy⟩ : Kˣ) : K) else 0) =
        if h : x * g * x⁻¹ ∈ Ls (x * y⁻¹) then
          ((μs (x * y⁻¹) ⟨x * g * x⁻¹, h⟩ : Kˣ) : K) else 0
      by_cases hx : x * g * x⁻¹ ∈ H₁
      · by_cases hy : y * g * y⁻¹ ∈ H₂
        · have hL : x * g * x⁻¹ ∈ Ls (x * y⁻¹) := hiff.mp ⟨hx, hy⟩
          simp only [hx, hy, hL, ↓reduceDIte]
          change ((χ₁ ⟨x * g * x⁻¹, hx⟩ : Kˣ) : K) * ((χ₂ ⟨y * g * y⁻¹, hy⟩ : Kˣ) : K) =
            ((χ₁ ⟨x * g * x⁻¹, hL.1⟩ * χ₂ ⟨(x * y⁻¹)⁻¹ * (x * g * x⁻¹) * (x * y⁻¹), hconj_mem _ ⟨_, hL⟩⟩ : Kˣ) : K)
          rw [Units.val_mul]
          congr 2
          ext; group
        · have hL : ¬ x * g * x⁻¹ ∈ Ls (x * y⁻¹) := fun h => hy (hiff.mpr h).2
          simp [hx, hy, hL]
      · have hL : ¬ x * g * x⁻¹ ∈ Ls (x * y⁻¹) := fun h => hx (hiff.mpr h).1
        simp [hx, hL]
  rw [hprod]
  rw [Fintype.sum_equiv eqQ _ (fun q : Q =>
    inducedOneDimChar (Ls (Quotient.out q)) (μs (Quotient.out q)) g) (fun _ => rfl)]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun s : G => (Quotient.mk rel s : Q))
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hfib : ∀ s ∈ Finset.univ.filter (fun s : G => Quotient.mk rel s = q),
      (Nat.card (Ls s) : K) * inducedOneDimChar (Ls s) (μs s) g =
      (Nat.card (Ls (Quotient.out q)) : K) *
        inducedOneDimChar (Ls (Quotient.out q)) (μs (Quotient.out q)) g := by
    intro s hs
    rw [Finset.mem_filter] at hs
    have hrel : rel.r s (Quotient.out q) := Quotient.exact (hs.2.trans (Quotient.out_eq q).symm)
    obtain ⟨h, hh⟩ := hrel
    have hcard_eq : Nat.card (Ls s) = Nat.card (Ls (Quotient.out q)) := by
      rw [← hh]
      have horb1 := horbit_card (h • Quotient.out q)
      have horb2 := horbit_card (Quotient.out q)
      have heq_orb : MulAction.orbit (H₁ × H₂) (h • Quotient.out q) =
          MulAction.orbit (H₁ × H₂) (Quotient.out q) := MulAction.orbit_smul h _
      rw [heq_orb] at horb1
      have : Nonempty (MulAction.orbit (H₁ × H₂) (Quotient.out q)) :=
        ⟨⟨Quotient.out q, MulAction.mem_orbit_self _⟩⟩
      have hne : (Nat.card (MulAction.orbit (H₁ × H₂) (Quotient.out q)) : K) ≠ 0 :=
        Nat.cast_ne_zero.mpr Nat.card_pos.ne'
      exact Nat.cast_injective (R := K) (mul_left_cancel₀ hne (horb1.trans horb2.symm))
    rw [hcard_eq, ← hh, hconst]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, nsmul_eq_mul]
  have hfib_card : ((Finset.univ.filter (fun s : G => Quotient.mk rel s = q)).card : K) =
      (Nat.card (MulAction.orbit (H₁ × H₂) (Quotient.out q)) : K) := by
    congr 1
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    refine Finset.card_bij (fun s hs => ⟨s, ?_⟩) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h) ?_
    · rw [Finset.mem_filter] at hs
      exact Quotient.exact (hs.2.trans (Quotient.out_eq q).symm)
    · rintro ⟨s, hs⟩ _
      refine ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      exact (Quotient.sound hs).trans (Quotient.out_eq q)
  rw [hfib_card, ← mul_assoc (Nat.card (MulAction.orbit (H₁ × H₂) (Quotient.out q)) : K),
    horbit_card (Quotient.out q), ← mul_assoc,
    inv_mul_cancel₀ (mul_ne_zero hH₁_ne hH₂_ne), one_mul]

omit [CharZero K] in
open scoped Classical in
/-- Character orthogonality on a cyclic subgroup `C ≤ G` when `K` contains a primitive
`|G|`-th root of unity `ζ`. -/
private lemma cyclic_char_orthogonality {ζ : K} (hζ : IsPrimitiveRoot ζ (Fintype.card G))
    (C : Subgroup G) [IsCyclic C] :
    ∃ (χ : Fin (Nat.card C) → (C →* Kˣ)),
      (∀ j c, ((χ j c : Kˣ) : K) ∈ Algebra.adjoin ℤ ({ζ} : Set K)) ∧
      (∀ s c : C,
        (∑ j : Fin (Nat.card C), ((χ j s⁻¹ : Kˣ) : K) * ((χ j c : Kˣ) : K)) =
          if c = s then (Nat.card C : K) else 0) := by
  let d := Nat.card C
  have hd_pos : 0 < d := Nat.card_pos
  have hd_dvd : d ∣ Fintype.card G := by
    rw [Fintype.card_eq_nat_card]; exact Subgroup.card_subgroup_dvd_card C
  let m := Fintype.card G / d
  have hm_mul : m * d = Fintype.card G := Nat.div_mul_cancel hd_dvd
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_mul] at hm_mul; exact Fintype.card_ne_zero hm_mul.symm
  let ω : K := ζ ^ m
  have hω : IsPrimitiveRoot ω d :=
    ⟨by rw [← pow_mul, hm_mul, hζ.pow_eq_one], fun l hl => by
      rw [← pow_mul] at hl
      have hdvd' := hζ.dvd_of_pow_eq_one (m * l) hl
      rw [← hm_mul] at hdvd'
      exact (Nat.mul_dvd_mul_iff_left hm_pos).mp hdvd'⟩
  have hω_ne : ω ≠ 0 := hω.ne_zero hd_pos.ne'
  let ωu : Kˣ := Units.mk0 ω hω_ne
  have hωu_pow : ωu ^ d = 1 := by ext; exact hω.pow_eq_one
  obtain ⟨c₀, hc₀⟩ := IsCyclic.exists_generator (α := C)
  have hord_c₀ : orderOf c₀ = d := by
    rw [← Nat.card_zpowers, show Subgroup.zpowers c₀ = ⊤ from eq_top_iff.mpr fun x _ => hc₀ x,
      Nat.card_congr Subgroup.topEquiv.toEquiv]
  have hex_exp : ∀ c : C, ∃ k : ℕ, k < d ∧ c₀ ^ k = c := by
    intro c
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hc₀ c)
    refine ⟨(n % (d : ℤ)).toNat, ?_, ?_⟩
    · have hmod := Int.emod_lt_of_pos n (Int.natCast_pos.mpr hd_pos)
      have hnn := Int.emod_nonneg n (Int.natCast_ne_zero.mpr hd_pos.ne')
      omega
    · have hnn := Int.emod_nonneg n (Int.natCast_ne_zero.mpr hd_pos.ne')
      rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
      have hdiv : n = n % (d : ℤ) + (d : ℤ) * (n / (d : ℤ)) := by
        linarith [Int.emod_add_mul_ediv n (d : ℤ)]
      rw [← hn]
      conv_rhs => rw [hdiv]
      rw [zpow_add, zpow_mul, zpow_natCast, ← hord_c₀, pow_orderOf_eq_one, one_zpow, mul_one]
  let expOf : C → ℕ := fun c => (hex_exp c).choose
  have hexp_spec : ∀ c : C, expOf c < d ∧ c₀ ^ expOf c = c := fun c => (hex_exp c).choose_spec
  have hexp_unique : ∀ {k₁ k₂ : ℕ}, c₀ ^ k₁ = c₀ ^ k₂ → k₁ ≡ k₂ [MOD d] := by
    intro k₁ k₂ h
    rwa [← hord_c₀, ← pow_eq_pow_iff_modEq]
  have hpow_mod : ∀ {n₁ n₂ : ℕ}, n₁ ≡ n₂ [MOD d] → ωu ^ n₁ = ωu ^ n₂ := fun {n₁ n₂} hm => by
    rw [← Nat.div_add_mod n₁ d, ← Nat.div_add_mod n₂ d, hm, pow_add, pow_add,
      pow_mul, pow_mul, hωu_pow]
    simp only [one_pow, one_mul]
  let χ : Fin d → (C →* Kˣ) := fun j =>
    { toFun := fun c => ωu ^ (j.1 * expOf c)
      map_one' := by
        have h1 : expOf 1 ≡ 0 [MOD d] := hexp_unique (by rw [(hexp_spec 1).2, pow_zero])
        exact (hpow_mod (Nat.ModEq.mul_left j.1 h1)).trans (by simp)
      map_mul' := fun a b => by
        have hmod : expOf (a * b) ≡ expOf a + expOf b [MOD d] :=
          hexp_unique (by rw [(hexp_spec _).2, pow_add, (hexp_spec a).2, (hexp_spec b).2])
        rw [← pow_add, ← mul_add]
        exact hpow_mod (Nat.ModEq.mul_left j.1 hmod) }
  refine ⟨χ, ?_, ?_⟩
  · intro j c
    change ω ^ (j.1 * expOf c) ∈ Algebra.adjoin ℤ ({ζ} : Set K)
    have hζA : ζ ∈ Algebra.adjoin ℤ ({ζ} : Set K) := Algebra.subset_adjoin rfl
    have hωA : ω ∈ Algebra.adjoin ℤ ({ζ} : Set K) := Subalgebra.pow_mem _ hζA m
    exact Subalgebra.pow_mem _ hωA (j.1 * expOf c)
  · intro s c
    have hprod : ∀ j : Fin d,
        ((χ j s⁻¹ : Kˣ) : K) * ((χ j c : Kˣ) : K) = (ω ^ expOf (s⁻¹ * c)) ^ j.1 := by
      intro j
      rw [← Units.val_mul, ← map_mul]
      change ω ^ (j.1 * expOf (s⁻¹ * c)) = (ω ^ expOf (s⁻¹ * c)) ^ j.1
      rw [mul_comm, pow_mul]
    simp_rw [hprod]
    rw [Fin.sum_univ_eq_sum_range (fun j => (ω ^ expOf (s⁻¹ * c)) ^ j) d]
    by_cases hcs : c = s
    · subst hcs
      have h0 : expOf (c⁻¹ * c) = 0 := by
        rw [inv_mul_cancel]
        have h1 : expOf 1 ≡ 0 [MOD d] := hexp_unique (by rw [(hexp_spec 1).2, pow_zero])
        exact Nat.eq_zero_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero h1) (hexp_spec 1).1
      rw [h0]
      simp [d]
    · simp only [hcs, ↓reduceIte]
      have hne0 : expOf (s⁻¹ * c) ≠ 0 := by
        intro h0
        have := (hexp_spec (s⁻¹ * c)).2
        rw [h0, pow_zero] at this
        exact hcs (inv_mul_eq_one.mp this.symm).symm
      have hne1 : ω ^ expOf (s⁻¹ * c) ≠ 1 := by
        intro h1
        have hdvd' := hω.dvd_of_pow_eq_one _ h1
        exact Nat.not_lt.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hne0) hdvd') (hexp_spec _).1
      have hgeom := geom_sum_mul (ω ^ expOf (s⁻¹ * c)) d
      have hpow1 : (ω ^ expOf (s⁻¹ * c)) ^ d = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
      rw [hpow1, sub_self] at hgeom
      exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hne1)

/-- Elementary lifting-the-exponent congruence in `ℤ`: if `p` is prime and `z ≡ 1 [ZMOD p]`, then
`z ^ (p ^ a) ≡ 1 [ZMOD p ^ a]` for every `a : ℕ`. -/
private lemma int_pow_prime_pow_modEq_one {p : ℕ} (hp : p.Prime) {z : ℤ}
    (hz : z ≡ 1 [ZMOD (p : ℤ)]) :
    ∀ a : ℕ, z ^ (p ^ a) ≡ 1 [ZMOD ((p : ℤ) ^ a)] := by
  suffices ∀ a : ℕ, ((p : ℤ) ^ (a + 1)) ∣ (z ^ (p ^ a) - 1) by
    intro a
    rw [Int.modEq_iff_dvd]
    have hle : ((p : ℤ) ^ a) ∣ ((p : ℤ) ^ (a + 1)) := ⟨(p : ℤ), by rw [pow_succ]⟩
    have hd := hle.trans (this a)
    rwa [← dvd_neg, neg_sub] at hd
  intro a
  induction a with
  | zero =>
    simpa [pow_zero, pow_one] using Int.modEq_iff_dvd.mp hz.symm
  | succ a ih =>
    obtain ⟨t, ht⟩ := ih
    have hza : z ^ (p ^ a) = 1 + t * (p : ℤ) ^ (a + 1) := by linarith
    have hpow : z ^ (p ^ (a + 1)) = (1 + t * (p : ℤ) ^ (a + 1)) ^ p := by
      rw [pow_succ, pow_mul, hza]
    rw [hpow, add_pow]
    have hsplit : (∑ m ∈ Finset.range (p + 1),
        (1 : ℤ) ^ m * (t * (p : ℤ) ^ (a + 1)) ^ (p - m) * (p.choose m : ℤ)) - 1 =
        ∑ m ∈ Finset.range p, (t * (p : ℤ) ^ (a + 1)) ^ (p - m) * (p.choose m : ℤ) := by
      rw [Finset.sum_range_succ]
      simp
    rw [hsplit]
    refine Finset.dvd_sum fun m hm => ?_
    rw [Finset.mem_range] at hm
    by_cases hm0 : m = 0
    · subst hm0
      simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, mul_pow]
      have hle : a + 2 ≤ (a + 1) * p := by
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
      rw [← pow_mul]
      exact dvd_mul_of_dvd_right (pow_dvd_pow (p : ℤ) hle) _
    · have hpm : 1 ≤ p - m := by omega
      have hp_dvd_choose : (p : ℤ) ∣ (p.choose m : ℤ) :=
        Int.natCast_dvd_natCast.mpr (hp.dvd_choose_self hm0 hm)
      have hpow_dvd : ((p : ℤ) ^ (a + 1)) ∣ (t * (p : ℤ) ^ (a + 1)) ^ (p - m) := by
        rw [mul_pow, ← pow_mul]
        exact dvd_mul_of_dvd_right (pow_dvd_pow (p : ℤ) (Nat.le_mul_of_pos_right (a + 1) hpm)) _
      rw [pow_succ]
      exact mul_dvd_mul hpow_dvd hp_dvd_choose

/-- The `ℤ[ζ]`-submodule of class functions `G → K` spanned by induced 1-dimensional characters of
elementary subgroups of `G`. -/
private noncomputable def brauerVA (ζ : K) : Submodule (Algebra.adjoin ℤ ({ζ} : Set K)) (G → K) :=
  Submodule.span (Algebra.adjoin ℤ ({ζ} : Set K))
    { f : G → K | ∃ (H : Subgroup G) (_ : IsAnyElementary H) (χ : H →* Kˣ),
      f = inducedOneDimChar H χ }

private lemma brauerVA_mul (ζ : K) {f h : G → K}
    (hf : f ∈ brauerVA (G := G) ζ) (hh : h ∈ brauerVA (G := G) ζ) :
    f * h ∈ brauerVA (G := G) ζ := by
  induction hf using Submodule.span_induction with
  | mem f₀ hf₀ =>
    induction hh using Submodule.span_induction with
    | mem h₀ hh₀ =>
      rcases hf₀ with ⟨H₁, ⟨p, hH₁⟩, χ₁, rfl⟩
      rcases hh₀ with ⟨H₂, _, χ₂, rfl⟩
      obtain ⟨ι, _, L, μ, hLle, hmul⟩ := inducedOneDimChar_mul H₁ H₂ χ₁ χ₂
      have heq : inducedOneDimChar H₁ χ₁ * inducedOneDimChar H₂ χ₂ =
          ∑ i : ι, inducedOneDimChar (L i) (μ i) := by
        ext g
        simp only [Pi.mul_apply, Finset.sum_apply]
        exact congrFun hmul g
      rw [heq]
      refine Submodule.sum_mem _ fun i _ => Submodule.subset_span ?_
      exact ⟨L i, ⟨p, hH₁.subgroup (hLle i)⟩, μ i, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx =>
      have : f₀ * (a • x) = a • (f₀ * x) := by ext g; exact (mul_left_comm _ _ _).symm
      rw [this]; exact Submodule.smul_mem _ a hx
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    have : (a • x) * h = a • (x * h) := by ext g; exact mul_assoc _ _ _
    rw [this]; exact Submodule.smul_mem _ a hx

private lemma brauerVA_pow (ζ : K) {f : G → K} (hf : f ∈ brauerVA (G := G) ζ) :
    ∀ n : ℕ, 0 < n → f ^ n ∈ brauerVA (G := G) ζ := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  clear hn
  induction k with
  | zero => simpa using hf
  | succ k ih => rw [pow_succ]; exact brauerVA_mul ζ ih hf

/-- For any `ℤ[ζ]`-valued class function `f : G → ℤ[ζ]`, `|G| • f ∈ brauerVA ζ`. -/
private lemma brauerVA_card_smul {ζ : K} (hζ : IsPrimitiveRoot ζ (Fintype.card G))
    (f : G → Algebra.adjoin ℤ ({ζ} : Set K)) (hf_conj : ∀ x g : G, f (x * g * x⁻¹) = f g) :
    (fun g : G => (Fintype.card G : K) * (f g : K)) ∈ brauerVA (G := G) ζ := by
  classical
  have hΦ : ∀ x : G, ∃ Φ : G → K, Φ ∈ brauerVA (G := G) ζ ∧
      ∀ g : G, Φ g = ((Finset.univ.filter fun y : G => y * g * y⁻¹ = x).card : K) := by
    intro x
    let Cx : Subgroup G := Subgroup.zpowers x
    have : IsCyclic Cx := inferInstance
    have hCx_elem : IsAnyElementary Cx := ⟨2, isElementary_two_of_isCyclic Cx⟩
    obtain ⟨χ, hχA, horth⟩ := cyclic_char_orthogonality hζ Cx
    let xC : Cx := ⟨x, Subgroup.mem_zpowers x⟩
    let Φ : G → K := ∑ j : Fin (Nat.card Cx),
      (⟨((χ j xC⁻¹ : Kˣ) : K), hχA j xC⁻¹⟩ : Algebra.adjoin ℤ ({ζ} : Set K)) •
        inducedOneDimChar Cx (χ j)
    refine ⟨Φ, Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨Cx, hCx_elem, χ j, rfl⟩), fun g => ?_⟩
    simp only [Φ, Finset.sum_apply, Pi.smul_apply, Subalgebra.smul_def, smul_eq_mul,
      inducedOneDimChar, inducedChar]
    simp_rw [mul_left_comm _ ((Nat.card Cx : K)⁻¹)]
    rw [← Finset.mul_sum, Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _, Finset.sum_comm]
    have hinner : ∀ y : G,
        (∑ j : Fin (Nat.card Cx), ((χ j xC⁻¹ : Kˣ) : K) *
          if hy : y * g * y⁻¹ ∈ Cx then ((χ j ⟨y * g * y⁻¹, hy⟩ : Kˣ) : K) else 0) =
        if y * g * y⁻¹ = x then (Nat.card Cx : K) else 0 := by
      intro y
      by_cases hy : y * g * y⁻¹ ∈ Cx
      · simp only [hy, ↓reduceDIte]
        rw [horth xC ⟨y * g * y⁻¹, hy⟩]
        by_cases heq : y * g * y⁻¹ = x
        · have hsub : (⟨y * g * y⁻¹, hy⟩ : Cx) = xC := Subtype.ext heq
          rw [hsub]
          simp only [heq, ↓reduceIte]
        · have hsub : (⟨y * g * y⁻¹, hy⟩ : Cx) ≠ xC := fun h => heq (congrArg Subtype.val h)
          simp only [hsub, heq, ↓reduceIte]
      · have hne : y * g * y⁻¹ ≠ x := fun h => hy (h ▸ Subgroup.mem_zpowers x)
        simp [hy, hne]
    simp_rw [hinner]
    have hCx_ne : (Nat.card Cx : K) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      mul_left_comm, inv_mul_cancel₀ hCx_ne, mul_one]
  choose Φ hΦ_mem hΦ_val using hΦ
  have heq : (fun g : G => (Fintype.card G : K) * (f g : K)) =
      ∑ x : G, f x • Φ x := by
    ext g
    simp only [Finset.sum_apply, Pi.smul_apply, Subalgebra.smul_def, smul_eq_mul, hΦ_val]
    have hsum : (∑ x : G, (f x : K) *
        ((Finset.univ.filter fun y : G => y * g * y⁻¹ = x).card : K)) =
        ∑ y : G, (f (y * g * y⁻¹) : K) := by
      have h1 : ∀ x : G, (f x : K) *
          ((Finset.univ.filter fun y : G => y * g * y⁻¹ = x).card : K) =
          ∑ y ∈ Finset.univ.filter (fun y : G => y * g * y⁻¹ = x), (f (y * g * y⁻¹) : K) := by
        intro x
        rw [Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.mp hy).2]]
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      simp_rw [h1]
      exact Finset.sum_fiberwise_of_maps_to (g := fun y : G => y * g * y⁻¹)
        (fun _ _ => Finset.mem_univ _) _
    rw [hsum]
    simp_rw [hf_conj _ g, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [heq]
  exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (hΦ_mem x)

/-- Serre §10.5 Lemma 17: for a prime `p` and a `p`-regular element `s : G`, there exists a
`ℕ`-valued class function `ψ` in `brauerVA ζ` vanishing outside `{ g | pRegPart g ~ s }` and
congruent mod `p` to `d = [C_G(s) : P]` (with `p ∤ d`) whenever `pRegPart g ~ s`. -/
private lemma brauerVA_local_p_reg {ζ : K} (hζ : IsPrimitiveRoot ζ (Fintype.card G))
    (p : ℕ) (hp : p.Prime) (s : G) (hs : Nat.Coprime (orderOf s) p) :
    ∃ (ψ : G → ℕ) (d : ℕ),
      ¬ p ∣ d ∧
      (fun g => (ψ g : K)) ∈ brauerVA (G := G) ζ ∧
      (∀ g : G, (¬ ∃ y : G, y * pRegPart p hp g * y⁻¹ = s) → ψ g = 0) ∧
      (∀ g : G, (∃ y : G, y * pRegPart p hp g * y⁻¹ = s) → ψ g ≡ d [MOD p]) ∧
      (∀ x g : G, ψ (x * g * x⁻¹) = ψ g) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let CGs : Subgroup G := Subgroup.centralizer ({s} : Set G)
  let P : Sylow p CGs := Classical.arbitrary (Sylow p CGs)
  let PG : Subgroup G := P.toSubgroup.map CGs.subtype
  let C : Subgroup G := Subgroup.zpowers s
  have hC_le : C ≤ CGs := by
    rw [Subgroup.zpowers_le]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx; rfl
  have hPG_le : PG ≤ CGs := fun x hx => by
    rcases hx with ⟨y, _, rfl⟩; exact y.2
  let H : Subgroup G := C ⊔ PG
  have hH_le : H ≤ CGs := sup_le hC_le hPG_le
  let CH : Subgroup H := C.subgroupOf H
  let PH : Subgroup H := PG.subgroupOf H
  have hcomm_CH : ∀ c : H, c ∈ CH → ∀ h : H, Commute c.1 h.1 := by
    intro c hc h
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hc
    have hs_comm : s * h.1 = h.1 * s := hH_le h.2 s (Set.mem_singleton s)
    have hc_eq : c.1 = s ^ n := hn.symm
    change c.1 * h.1 = h.1 * c.1
    rw [hc_eq]
    exact (show Commute s h.1 from hs_comm).zpow_left n
  have hcomm_CP : ∀ c ∈ C, ∀ y ∈ PG, Commute c y := fun c hc y hy =>
    hcomm_CH ⟨c, Subgroup.mem_sup_left hc⟩ hc ⟨y, Subgroup.mem_sup_right hy⟩
  have hCH_norm : CH.Normal :=
    ⟨fun c hc h => by
      change (h.1 * c.1 * h.1⁻¹) ∈ C
      have hcomm := (hcomm_CH c hc h).eq
      have : h.1 * c.1 * h.1⁻¹ = c.1 := by rw [← hcomm]; group
      rw [this]; exact hc⟩
  have hsup : CH ⊔ PH = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hle : H ≤ (CH ⊔ PH).map H.subtype := sup_le
      (fun c hc => ⟨⟨c, Subgroup.mem_sup_left hc⟩, Subgroup.mem_sup_left hc, rfl⟩)
      (fun y hy => ⟨⟨y, Subgroup.mem_sup_right hy⟩, Subgroup.mem_sup_right hy, rfl⟩)
    obtain ⟨x', hx', hxx'⟩ := hle x.2
    have : x = x' := Subtype.ext hxx'.symm
    rwa [this]
  have hPH_norm : PH.Normal :=
    ⟨fun y hy h => by
      change (h.1 * y.1 * h.1⁻¹) ∈ PG
      obtain ⟨c, hc, q, hq, hEq⟩ := exists_mul_of_normal_sup_eq_top hCH_norm hsup h
      have hconj : h.1 * y.1 * h.1⁻¹ = q.1 * y.1 * q.1⁻¹ := by
        have hval : h.1 = c.1 * q.1 := congrArg Subtype.val hEq
        rw [hval]
        have hcomm := (hcomm_CP c.1 hc (q.1 * y.1 * q.1⁻¹)
          (PG.mul_mem (PG.mul_mem hq hy) (PG.inv_mem hq))).eq
        calc c.1 * q.1 * y.1 * (c.1 * q.1)⁻¹ = c.1 * (q.1 * y.1 * q.1⁻¹) * c.1⁻¹ := by group
          _ = (q.1 * y.1 * q.1⁻¹) * c.1 * c.1⁻¹ := by rw [hcomm]
          _ = q.1 * y.1 * q.1⁻¹ := by group
      rw [hconj]
      exact PG.mul_mem (PG.mul_mem hq hy) (PG.inv_mem hq)⟩
  have hCH_cyc : IsCyclic CH := by
    let φ : CH →* C := { toFun := fun x => ⟨x.1.1, x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
    exact isCyclic_of_injective φ (fun x y h => by ext; exact congrArg (fun z : C => (z : G)) h)
  have hPH_pg : IsPGroup p PH := by
    let φ : PH →* P.toSubgroup :=
      { toFun := fun x => ⟨⟨x.1.1, hPG_le x.2⟩, by
          rcases x.2 with ⟨y, hy, hyx⟩
          have : (⟨x.1.1, hPG_le x.2⟩ : CGs) = y := Subtype.ext hyx.symm
          rwa [this]⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    exact P.isPGroup'.of_injective φ (fun x y h => by
      ext; exact congrArg (fun z : P.toSubgroup => (z.1 : G)) h)
  have hCH_card : Nat.card CH = orderOf s := by
    rw [← Nat.card_zpowers]
    exact Nat.card_congr
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun x => ⟨⟨x.1, Subgroup.mem_sup_left x.2⟩, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hCH_cop : Nat.Coprime (Nat.card CH) p := hCH_card ▸ hs
  have hinf : CH ⊓ PH = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxC, hxP⟩
    have hd1 : orderOf x ∣ Nat.card CH := by
      have hord_sub : orderOf x = orderOf (⟨x, hxC⟩ : CH) := Subgroup.orderOf_coe (⟨x, hxC⟩ : CH)
      rw [hord_sub]
      exact orderOf_dvd_natCard _
    obtain ⟨k, hk⟩ := hPH_pg ⟨x, hxP⟩
    have hxk : x ^ (p ^ k) = 1 := congrArg Subtype.val hk
    have hd2 : orderOf x ∣ p ^ k := orderOf_dvd_of_pow_eq_one hxk
    exact Subgroup.mem_bot.mpr (orderOf_eq_one_iff.mp
      (Nat.eq_one_of_dvd_coprimes (hCH_cop.pow_right k) hd1 hd2))
  have hH_elem : IsAnyElementary H :=
    ⟨p, hp, CH, PH, hCH_norm, hPH_norm, hCH_cyc, hPH_pg, hinf, hsup, hCH_cop⟩
  have hproj_mem : ∀ h : H, pRegPart p hp h.1 ∈ C ∧ pPart p hp h.1 ∈ PG := by
    intro h
    obtain ⟨c', hc', y', hy', hEq⟩ := exists_mul_of_normal_sup_eq_top hCH_norm hsup h
    have hcomm' : Commute c'.1 y'.1 := hcomm_CP c'.1 hc' y'.1 hy'
    have hc'_cop : Nat.Coprime (orderOf c'.1) p := by
      have hd : orderOf c'.1 ∣ Nat.card CH := by
        rw [Subgroup.orderOf_coe c',
          show orderOf c' = orderOf (⟨c', hc'⟩ : CH) from Subgroup.orderOf_coe (⟨c', hc'⟩ : CH)]
        exact orderOf_dvd_natCard _
      exact (hp.coprime_iff_not_dvd.mpr fun h =>
        (hp.coprime_iff_not_dvd.mp hCH_cop.symm) (h.trans hd)).symm
    have hy'_p : ∃ k, y'.1 ^ (p ^ k) = 1 := by
      obtain ⟨k, hk⟩ := hPH_pg ⟨y', hy'⟩
      exact ⟨k, congrArg (fun z : PH => (z.1 : G)) hk⟩
    have huniq := pReg_pPart_unique hp
      (pRegPart_mul_pPart p hp h.1).symm (commute_pRegPart_pPart p hp h.1)
      (coprime_orderOf_pRegPart p hp h.1) (exists_pPart_pow_eq_one p hp h.1)
      (congrArg Subtype.val hEq) hcomm' hc'_cop hy'_p
    exact ⟨huniq.1.symm ▸ hc', huniq.2.symm ▸ hy'⟩
  have hH_card : Nat.card H = Nat.card C * Nat.card P.toSubgroup := by
    let eqCP : C × P.toSubgroup ≃ H :=
      { toFun := fun q => ⟨q.1.1 * q.2.1.1,
          H.mul_mem (Subgroup.mem_sup_left q.1.2)
            (Subgroup.mem_sup_right ⟨q.2.1, q.2.2, rfl⟩)⟩
        invFun := fun h =>
          (⟨pRegPart p hp h.1, (hproj_mem h).1⟩,
           ⟨⟨pPart p hp h.1, hPG_le (hproj_mem h).2⟩, by
            rcases (hproj_mem h).2 with ⟨w, hw, hwy⟩
            have : (⟨pPart p hp h.1, hPG_le (hproj_mem h).2⟩ : CGs) = w := Subtype.ext hwy.symm
            rwa [this]⟩)
        left_inv := fun ⟨c, y⟩ => by
          have hcomm' : Commute c.1 y.1.1 := hcomm_CP c.1 c.2 y.1.1 ⟨y.1, y.2, rfl⟩
          have hc_cop : Nat.Coprime (orderOf c.1) p := by
            have hd : orderOf c.1 ∣ Nat.card C := by
              rw [Subgroup.orderOf_coe c]; exact orderOf_dvd_natCard c
            rw [Nat.card_zpowers] at hd
            exact (hp.coprime_iff_not_dvd.mpr fun h =>
              (hp.coprime_iff_not_dvd.mp hs.symm) (h.trans hd)).symm
          have hy_p : ∃ k, y.1.1 ^ (p ^ k) = 1 := by
            obtain ⟨k, hk⟩ := P.isPGroup' y
            exact ⟨k, congrArg (fun z : P.toSubgroup => (z.1 : G)) hk⟩
          have huniq := pReg_pPart_unique hp
            (pRegPart_mul_pPart p hp (c.1 * y.1.1)).symm (commute_pRegPart_pPart p hp _)
            (coprime_orderOf_pRegPart p hp _) (exists_pPart_pow_eq_one p hp _)
            rfl hcomm' hc_cop hy_p
          ext
          · exact huniq.1
          · exact huniq.2
        right_inv := fun h => by
          ext; exact pRegPart_mul_pPart p hp h.1 }
    rw [← Nat.card_prod]
    exact (Nat.card_congr eqCP).symm
  let projC : H →* C :=
    { toFun := fun h => ⟨pRegPart p hp h.1, (hproj_mem h).1⟩
      map_one' := by ext; exact pRegPart_eq_self p hp (by simp)
      map_mul' := fun h₁ h₂ => by
        ext
        change pRegPart p hp (h₁.1 * h₂.1) = pRegPart p hp h₁.1 * pRegPart p hp h₂.1
        have hc1 := (hproj_mem h₁).1
        have hy1 := (hproj_mem h₁).2
        have hc2 := (hproj_mem h₂).1
        have hy2 := (hproj_mem h₂).2
        have hmul_eq : h₁.1 * h₂.1 =
            (pRegPart p hp h₁.1 * pRegPart p hp h₂.1) * (pPart p hp h₁.1 * pPart p hp h₂.1) := by
          have h1 := (pRegPart_mul_pPart p hp h₁.1).symm
          have h2 := (pRegPart_mul_pPart p hp h₂.1).symm
          have hcomm12 := (hcomm_CP _ hc2 _ hy1).eq
          calc h₁.1 * h₂.1 = (pRegPart p hp h₁.1 * pPart p hp h₁.1) *
                (pRegPart p hp h₂.1 * pPart p hp h₂.1) := by rw [← h1, ← h2]
            _ = pRegPart p hp h₁.1 * (pPart p hp h₁.1 * pRegPart p hp h₂.1) * pPart p hp h₂.1 := by
                group
            _ = pRegPart p hp h₁.1 * (pRegPart p hp h₂.1 * pPart p hp h₁.1) * pPart p hp h₂.1 := by
                rw [← hcomm12]
            _ = _ := by group
        have hcomm_prod : Commute (pRegPart p hp h₁.1 * pRegPart p hp h₂.1)
            (pPart p hp h₁.1 * pPart p hp h₂.1) :=
          hcomm_CP _ (C.mul_mem hc1 hc2) _ (PG.mul_mem hy1 hy2)
        have hreg_prod : Nat.Coprime (orderOf (pRegPart p hp h₁.1 * pRegPart p hp h₂.1)) p := by
          have hd : orderOf (pRegPart p hp h₁.1 * pRegPart p hp h₂.1) ∣ Nat.card C := by
            have hord_sub : orderOf (pRegPart p hp h₁.1 * pRegPart p hp h₂.1) =
                orderOf (⟨_, C.mul_mem hc1 hc2⟩ : C) :=
              Subgroup.orderOf_coe (⟨_, C.mul_mem hc1 hc2⟩ : C)
            rw [hord_sub]
            exact orderOf_dvd_natCard _
          rw [Nat.card_zpowers] at hd
          exact (hp.coprime_iff_not_dvd.mpr fun h =>
            (hp.coprime_iff_not_dvd.mp hs.symm) (h.trans hd)).symm
        have hp_prod : ∃ k, (pPart p hp h₁.1 * pPart p hp h₂.1) ^ (p ^ k) = 1 := by
          have hmemP : ⟨pPart p hp h₁.1 * pPart p hp h₂.1,
              Subgroup.mem_sup_right (PG.mul_mem hy1 hy2)⟩ ∈ PH := PG.mul_mem hy1 hy2
          obtain ⟨k, hk⟩ := hPH_pg ⟨_, hmemP⟩
          exact ⟨k, congrArg (fun z : PH => (z.1 : G)) hk⟩
        exact (pReg_pPart_unique hp
          (pRegPart_mul_pPart p hp _).symm (commute_pRegPart_pPart p hp _)
          (coprime_orderOf_pRegPart p hp _) (exists_pPart_pow_eq_one p hp _)
          hmul_eq hcomm_prod hreg_prod hp_prod).1 }
  obtain ⟨χ, hχA, horth⟩ := cyclic_char_orthogonality hζ C
  let sC : C := ⟨s, Subgroup.mem_zpowers s⟩
  let ψK : G → K := ∑ j : Fin (Nat.card C),
    (⟨((χ j sC⁻¹ : Kˣ) : K), hχA j sC⁻¹⟩ : Algebra.adjoin ℤ ({ζ} : Set K)) •
      inducedOneDimChar H ((χ j).comp projC)
  have hψK_mem : ψK ∈ brauerVA (G := G) ζ :=
    Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨H, hH_elem, (χ j).comp projC, rfl⟩)
  have hψK_eval : ∀ g : G, ψK g = (Nat.card P.toSubgroup : K)⁻¹ *
      ((Finset.univ.filter fun x : G =>
        x * pRegPart p hp g * x⁻¹ = s ∧ x * pPart p hp g * x⁻¹ ∈ PG).card : K) := by
    intro g
    simp only [ψK, Finset.sum_apply, Pi.smul_apply, Subalgebra.smul_def, smul_eq_mul,
      inducedOneDimChar, inducedChar, MonoidHom.comp_apply]
    simp_rw [mul_left_comm _ ((Nat.card H : K)⁻¹)]
    rw [← Finset.mul_sum, Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _, Finset.sum_comm]
    have hinner : ∀ x : G,
        (∑ j : Fin (Nat.card C), ((χ j sC⁻¹ : Kˣ) : K) *
          if hx : x * g * x⁻¹ ∈ H then ((χ j (projC ⟨x * g * x⁻¹, hx⟩) : Kˣ) : K) else 0) =
        if x * pRegPart p hp g * x⁻¹ = s ∧ x * pPart p hp g * x⁻¹ ∈ PG then
          (Nat.card C : K) else 0 := by
      intro x
      have hiff : (x * g * x⁻¹ ∈ H ∧ pRegPart p hp (x * g * x⁻¹) = s) ↔
          (x * pRegPart p hp g * x⁻¹ = s ∧ x * pPart p hp g * x⁻¹ ∈ PG) := by
        rw [pRegPart_conj]
        constructor
        · rintro ⟨hxH, hreg⟩
          refine ⟨hreg, ?_⟩
          have := (hproj_mem ⟨x * g * x⁻¹, hxH⟩).2
          rwa [pPart_conj] at this
        · rintro ⟨hreg, hpPG⟩
          refine ⟨?_, hreg⟩
          have hdec : x * g * x⁻¹ = (x * pRegPart p hp g * x⁻¹) * (x * pPart p hp g * x⁻¹) := by
            calc x * g * x⁻¹ = x * (pRegPart p hp g * pPart p hp g) * x⁻¹ := by
                  rw [pRegPart_mul_pPart]
              _ = _ := by group
          rw [hdec, hreg]
          exact H.mul_mem (Subgroup.mem_sup_left (Subgroup.mem_zpowers s))
            (Subgroup.mem_sup_right hpPG)
      by_cases hx : x * g * x⁻¹ ∈ H
      · simp only [hx, ↓reduceDIte]
        rw [horth sC (projC ⟨x * g * x⁻¹, hx⟩)]
        by_cases hcond : x * pRegPart p hp g * x⁻¹ = s ∧ x * pPart p hp g * x⁻¹ ∈ PG
        · have hreg : pRegPart p hp (x * g * x⁻¹) = s := (hiff.mpr hcond).2
          have hsub : projC ⟨x * g * x⁻¹, hx⟩ = sC := Subtype.ext hreg
          rw [hsub]
          simp only [hcond, and_self, ↓reduceIte]
        · have hne : projC ⟨x * g * x⁻¹, hx⟩ ≠ sC := fun h =>
            hcond (hiff.mp ⟨hx, congrArg Subtype.val h⟩)
          simp only [hne, hcond, ↓reduceIte]
      · have hnot : ¬ (x * pRegPart p hp g * x⁻¹ = s ∧ x * pPart p hp g * x⁻¹ ∈ PG) :=
          fun hc => hx (hiff.mpr hc).1
        simp [hx, hnot]
    simp_rw [hinner]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      hH_card, Nat.cast_mul, mul_inv]
    have hC_ne : (Nat.card C : K) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    calc ((Nat.card C : K)⁻¹ * (Nat.card P.toSubgroup : K)⁻¹) *
          (((Finset.univ.filter fun x : G =>
            x * pRegPart p hp g * x⁻¹ = s ∧ x * pPart p hp g * x⁻¹ ∈ PG).card : K) * (Nat.card C : K))
        = ((Nat.card C : K)⁻¹ * (Nat.card C : K)) * ((Nat.card P.toSubgroup : K)⁻¹ *
          ((Finset.univ.filter fun x : G =>
            x * pRegPart p hp g * x⁻¹ = s ∧ x * pPart p hp g * x⁻¹ ∈ PG).card : K)) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hC_ne, one_mul]
  let ψ : G → ℕ := fun g =>
    (Finset.univ.filter fun x : G =>
      x * pRegPart p hp g * x⁻¹ = s ∧ x * pPart p hp g * x⁻¹ ∈ PG).card / Nat.card P.toSubgroup
  have hdiv_and_mod : ∀ g : G,
      Nat.card P.toSubgroup ∣
        (Finset.univ.filter fun x : G =>
          x * pRegPart p hp g * x⁻¹ = s ∧ x * pPart p hp g * x⁻¹ ∈ PG).card ∧
      ((∃ y : G, y * pRegPart p hp g * y⁻¹ = s) → ψ g ≡ P.toSubgroup.index [MOD p]) := by
    intro g
    by_cases hconj : ∃ y : G, y * pRegPart p hp g * y⁻¹ = s
    · obtain ⟨y, hy⟩ := hconj
      let u : G := y * pPart p hp g * y⁻¹
      have hu_comm : u * s = s * u := by
        have hc := (commute_pRegPart_pPart p hp g).eq
        calc u * s = (y * pPart p hp g * y⁻¹) * (y * pRegPart p hp g * y⁻¹) := by rw [hy]
          _ = y * (pPart p hp g * pRegPart p hp g) * y⁻¹ := by group
          _ = y * (pRegPart p hp g * pPart p hp g) * y⁻¹ := by rw [← hc]
          _ = (y * pRegPart p hp g * y⁻¹) * (y * pPart p hp g * y⁻¹) := by group
          _ = s * u := by rw [hy]
      have hu_mem : u ∈ CGs := by
        intro z hz
        rw [Set.mem_singleton_iff] at hz
        rw [hz]; exact hu_comm.symm
      let uC : CGs := ⟨u, hu_mem⟩
      let U : Subgroup CGs := Subgroup.zpowers uC
      have hU_pg : IsPGroup p U := by
        obtain ⟨k, hk⟩ := exists_pPart_pow_eq_one p hp g
        have hu_pow : uC ^ (p ^ k) = 1 := by
          ext; change u ^ (p ^ k) = 1
          simp only [u, conj_pow, hk, mul_one, mul_inv_cancel]
        intro ⟨w, hw⟩
        obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hw
        refine ⟨k, ?_⟩
        apply Subtype.ext
        change w ^ (p ^ k) = 1
        rw [← hn, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hu_pow, one_zpow]
      have hcard_eq : (Finset.univ.filter fun x : G =>
          x * pRegPart p hp g * x⁻¹ = s ∧ x * pPart p hp g * x⁻¹ ∈ PG).card =
          Nat.card P.toSubgroup * Nat.card (MulAction.fixedPoints U (CGs ⧸ P.toSubgroup)) := by
        have hcond : ∀ x : G,
            (x * pRegPart p hp g * x⁻¹ = s ∧ x * pPart p hp g * x⁻¹ ∈ PG) ↔
            ∃ z : CGs, x = z.1⁻¹ * y ∧
              (QuotientGroup.mk z : CGs ⧸ P.toSubgroup) ∈
                MulAction.fixedPoints U (CGs ⧸ P.toSubgroup) := by
          intro x
          constructor
          · rintro ⟨hxreg, hxp⟩
            have hz_mem : (x * y⁻¹)⁻¹ ∈ CGs := by
              intro w hw
              rw [Set.mem_singleton_iff] at hw
              rw [hw]
              have h1 : (x * y⁻¹) * s = s * (x * y⁻¹) := by
                calc (x * y⁻¹) * s = (x * y⁻¹) * (y * pRegPart p hp g * y⁻¹) := by rw [hy]
                  _ = (x * pRegPart p hp g * x⁻¹) * (x * y⁻¹) := by group
                  _ = s * (x * y⁻¹) := by rw [hxreg]
              calc s * (x * y⁻¹)⁻¹ = (x * y⁻¹)⁻¹ * ((x * y⁻¹) * s) * (x * y⁻¹)⁻¹ := by group
                _ = (x * y⁻¹)⁻¹ * (s * (x * y⁻¹)) * (x * y⁻¹)⁻¹ := by rw [h1]
                _ = (x * y⁻¹)⁻¹ * s := by group
            let z : CGs := ⟨(x * y⁻¹)⁻¹, hz_mem⟩
            refine ⟨z, by simp [z], ?_⟩
            have hfix_u : uC • (QuotientGroup.mk z : CGs ⧸ P.toSubgroup) = QuotientGroup.mk z := by
              change QuotientGroup.mk (uC * z) = QuotientGroup.mk z
              rw [QuotientGroup.eq]
              have hgrp : (uC * z)⁻¹ * z = z⁻¹ * uC⁻¹ * z := by group
              rw [hgrp]
              apply P.toSubgroup.inv_mem_iff.mp
              have hinv : (z⁻¹ * uC⁻¹ * z)⁻¹ = z⁻¹ * uC * z := by group
              rw [hinv]
              have hval : (z⁻¹ * uC * z : CGs).1 = x * pPart p hp g * x⁻¹ := by
                change ((x * y⁻¹)⁻¹)⁻¹ * (y * pPart p hp g * y⁻¹) * (x * y⁻¹)⁻¹ = _
                group
              rcases hxp with ⟨w, hw, hwx⟩
              have : z⁻¹ * uC * z = w := Subtype.ext (hval.trans hwx.symm)
              rwa [this]
            intro ⟨w, hw⟩
            obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hw
            change w • (QuotientGroup.mk z : CGs ⧸ P.toSubgroup) = QuotientGroup.mk z
            rw [← hn]
            have hzpow_fix : ∀ k : ℤ,
                (uC ^ k) • (QuotientGroup.mk z : CGs ⧸ P.toSubgroup) = QuotientGroup.mk z := by
              intro k
              induction k using Int.induction_on with
              | zero => simp
              | succ n ih =>
                rw [zpow_add, zpow_one, mul_smul, hfix_u, ih]
              | pred n ih =>
                rw [zpow_sub, zpow_one, mul_smul]
                have hinv_fix : uC⁻¹ • (QuotientGroup.mk z : CGs ⧸ P.toSubgroup) =
                    QuotientGroup.mk z := by
                  rw [inv_smul_eq_iff]; exact hfix_u.symm
                rw [hinv_fix, ih]
            exact hzpow_fix n
          · rintro ⟨z, rfl, hfix⟩
            have hfix_u : uC • (QuotientGroup.mk z : CGs ⧸ P.toSubgroup) = QuotientGroup.mk z :=
              hfix ⟨uC, Subgroup.mem_zpowers uC⟩
            change QuotientGroup.mk (uC * z) = QuotientGroup.mk z at hfix_u
            rw [QuotientGroup.eq] at hfix_u
            have hPmem : z⁻¹ * uC * z ∈ P.toSubgroup := by
              have h1 := P.toSubgroup.inv_mem hfix_u
              have h2 : ((uC * z)⁻¹ * z)⁻¹ = z⁻¹ * uC * z := by group
              rwa [h2] at h1
            refine ⟨?_, ⟨z⁻¹ * uC * z, hPmem, ?_⟩⟩
            · have hzs : z.1⁻¹ * s * z.1 = s := by
                have := (z.2 s (Set.mem_singleton s))
                calc z.1⁻¹ * s * z.1 = z.1⁻¹ * (s * z.1) := by group
                  _ = z.1⁻¹ * (z.1 * s) := by rw [this]
                  _ = s := by group
              calc z.1⁻¹ * y * pRegPart p hp g * (z.1⁻¹ * y)⁻¹
                  = z.1⁻¹ * (y * pRegPart p hp g * y⁻¹) * z.1 := by group
                _ = z.1⁻¹ * s * z.1 := by rw [hy]
                _ = s := hzs
            · change z.1⁻¹ * (y * pPart p hp g * y⁻¹) * z.1 =
                (z.1⁻¹ * y) * pPart p hp g * (z.1⁻¹ * y)⁻¹
              group
        have : Fintype (MulAction.fixedPoints U (CGs ⧸ P.toSubgroup)) := Fintype.ofFinite _
        have : Fintype P.toSubgroup := Fintype.ofFinite _
        let eqF : { x : G // x * pRegPart p hp g * x⁻¹ = s ∧ x * pPart p hp g * x⁻¹ ∈ PG } ≃
            P.toSubgroup × MulAction.fixedPoints U (CGs ⧸ P.toSubgroup) :=
          { toFun := fun ⟨x, hx⟩ =>
              let z : CGs := ⟨(x * y⁻¹)⁻¹, by
                obtain ⟨z₀, hz₀, _⟩ := (hcond x).mp hx
                have : (x * y⁻¹)⁻¹ = z₀.1 := by rw [hz₀]; group
                rw [this]; exact z₀.2⟩
              let q : CGs ⧸ P.toSubgroup := QuotientGroup.mk z
              have hq : q ∈ MulAction.fixedPoints U (CGs ⧸ P.toSubgroup) := by
                obtain ⟨z₀, hz₀, hfix⟩ := (hcond x).mp hx
                have hzz₀ : z = z₀ := Subtype.ext (by change (x * y⁻¹)⁻¹ = z₀.1; rw [hz₀]; group)
                rwa [show q = QuotientGroup.mk z₀ from congrArg QuotientGroup.mk hzz₀]
              (⟨(Quotient.out q)⁻¹ * z, by
                rw [← QuotientGroup.eq]; exact Quotient.out_eq q⟩, ⟨q, hq⟩)
            invFun := fun ⟨r, ⟨q, hq⟩⟩ =>
              let z : CGs := Quotient.out q * r.1
              ⟨z.1⁻¹ * y, (hcond (z.1⁻¹ * y)).mpr ⟨z, rfl, by
                have hqz : QuotientGroup.mk (s := P.toSubgroup) z = q := by
                  have h1 : QuotientGroup.mk (s := P.toSubgroup) (Quotient.out q * r.1) =
                      QuotientGroup.mk (Quotient.out q) := by
                    rw [QuotientGroup.eq]; simp [r.2]
                  exact h1.trans (Quotient.out_eq q)
                rwa [hqz]⟩⟩
            left_inv := fun ⟨x, hx⟩ => by
              apply Subtype.ext
              simp only [mul_inv_cancel_left]
              group
            right_inv := fun ⟨r, ⟨q, hq⟩⟩ => by
              have hz_eq : ((((Quotient.out q * r.1 : CGs).1⁻¹ * y) * y⁻¹)⁻¹ : G) =
                  (Quotient.out q * r.1 : CGs).1 := by group
              have hqz : QuotientGroup.mk (s := P.toSubgroup) (Quotient.out q * r.1) = q := by
                have h1 : QuotientGroup.mk (s := P.toSubgroup) (Quotient.out q * r.1) =
                    QuotientGroup.mk (Quotient.out q) := by
                  rw [QuotientGroup.eq]; simp [r.2]
                exact h1.trans (Quotient.out_eq q)
              apply Prod.ext
              · apply Subtype.ext
                have hstep : ∀ z' : CGs, z' = Quotient.out q * r.1 →
                    (Quotient.out (QuotientGroup.mk (s := P.toSubgroup) z'))⁻¹ * z' = r.1 :=
                  fun z' hz' => by rw [hz', hqz, inv_mul_cancel_left]
                exact hstep _ (Subtype.ext hz_eq)
              · apply Subtype.ext
                exact (congrArg (QuotientGroup.mk (s := P.toSubgroup)) (Subtype.ext hz_eq)).trans
                  hqz }
        rw [← Fintype.card_subtype, Fintype.card_congr eqF, Fintype.card_prod,
          Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      rw [hcard_eq]
      refine ⟨dvd_mul_right _ _, fun _ => ?_⟩
      have hψ_val : ψ g = Nat.card (MulAction.fixedPoints U (CGs ⧸ P.toSubgroup)) := by
        simp only [ψ, hcard_eq, Nat.mul_div_cancel_left _ Nat.card_pos]
      rw [hψ_val]
      have hmod := (hU_pg.card_modEq_card_fixedPoints (CGs ⧸ P.toSubgroup)).symm
      rwa [Subgroup.index_eq_card]
    · have hempty : (Finset.univ.filter fun x : G =>
          x * pRegPart p hp g * x⁻¹ = s ∧ x * pPart p hp g * x⁻¹ ∈ PG) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x _ hc
        exact hconj ⟨x, hc.1⟩
      rw [hempty, Finset.card_empty]
      exact ⟨dvd_zero _, fun h => absurd h hconj⟩
  refine ⟨ψ, P.toSubgroup.index, P.not_dvd_index, ?_, ?_, fun g hg => (hdiv_and_mod g).2 hg, ?_⟩
  · have heq : (fun g => (ψ g : K)) = ψK := by
      ext g
      rw [hψK_eval g]
      have hdvd := (hdiv_and_mod g).1
      have hPne : (Nat.card P.toSubgroup : K) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
      rw [eq_inv_mul_iff_mul_eq₀ hPne, ← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
    rw [heq]; exact hψK_mem
  · intro g hnot
    have hempty : (Finset.univ.filter fun x : G =>
        x * pRegPart p hp g * x⁻¹ = s ∧ x * pPart p hp g * x⁻¹ ∈ PG) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x _ hc; exact hnot ⟨x, hc.1⟩
    simp [ψ, hempty]
  · intro x g
    apply congrArg (· / Nat.card P.toSubgroup)
    refine Finset.card_bij (fun w _ => w * x) ?_ (fun _ _ _ _ h => mul_right_cancel h) ?_
    · intro w hw
      rw [Finset.mem_filter] at hw ⊢
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [pRegPart_conj] at hw
        simpa [mul_inv_rev, mul_assoc] using hw.2.1
      · rw [pPart_conj] at hw
        simpa [mul_inv_rev, mul_assoc] using hw.2.2
    · intro w hw
      rw [Finset.mem_filter] at hw
      refine ⟨w * x⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, by simp⟩
      · rw [pRegPart_conj]
        simpa [mul_inv_rev, mul_assoc] using hw.2.1
      · rw [pPart_conj]
        simpa [mul_inv_rev, mul_assoc] using hw.2.2

/-- Serre §10.5 Lemma 18: for every prime `p`, there exists `m : ℕ` with `¬ p ∣ m` such that
`(fun _ : G => (m : K)) ∈ brauerVA ζ`. -/
private lemma brauerVA_local_coprime_one {ζ : K} (hζ : IsPrimitiveRoot ζ (Fintype.card G))
    (p : ℕ) (hp : p.Prime) :
    ∃ m : ℕ, ¬ p ∣ m ∧ (fun _ : G => (m : K)) ∈ brauerVA (G := G) ζ := by
  classical
  let A := Algebra.adjoin ℤ ({ζ} : Set K)
  let conjAct : MulAction G G :=
    { smul := fun x g => x * g * x⁻¹
      one_smul := fun g => by change 1 * g * 1⁻¹ = g; simp
      mul_smul := fun x y g => by change (x * y) * g * (x * y)⁻¹ = x * (y * g * y⁻¹) * x⁻¹; group }
  let crel := MulAction.orbitRel G G
  let CQuot := Quotient crel
  have : Fintype CQuot := Fintype.ofFinite CQuot
  let regClasses : Finset CQuot :=
    Finset.univ.filter fun q : CQuot => Nat.Coprime (orderOf (Quotient.out q)) p
  have hreg_out : ∀ q ∈ regClasses, Nat.Coprime (orderOf (Quotient.out q)) p := fun q hq =>
    (Finset.mem_filter.mp hq).2
  choose ψF dF hdF_ndvd hψF_mem hψF_zero hψF_mod hψF_conj using
    fun q : regClasses => brauerVA_local_p_reg hζ p hp (Quotient.out q.1) (hreg_out q.1 q.2)
  have hc_ex : ∀ q : regClasses, ∃ c : ℤ, c * (dF q : ℤ) ≡ 1 [ZMOD (p : ℤ)] := by
    intro q
    have hcop : Nat.Coprime (dF q) p := (hp.coprime_iff_not_dvd.mpr (hdF_ndvd q)).symm
    refine ⟨Nat.gcdA (dF q) p, ?_⟩
    have hbez := Nat.gcd_eq_gcd_ab (dF q) p
    rw [hcop.gcd_eq_one] at hbez
    rw [Int.modEq_iff_dvd]
    refine ⟨Nat.gcdB (dF q) p, ?_⟩
    have hbez' : (1 : ℤ) = (dF q : ℤ) * Nat.gcdA (dF q) p + (p : ℤ) * Nat.gcdB (dF q) p := by
      simpa using hbez
    linear_combination hbez'
  choose cF hcF using hc_ex
  let Ψ : G → ℤ := fun g => ∑ q : regClasses, cF q * (ψF q g : ℤ)
  have hΨ_mem : (fun g : G => (Ψ g : K)) ∈ brauerVA (G := G) ζ := by
    have heq : (fun g : G => (Ψ g : K)) =
        ∑ q : regClasses, ((cF q : A)) • (fun g => (ψF q g : K)) := by
      ext g
      simp [Ψ, Subalgebra.smul_def]
    rw [heq]
    exact Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (hψF_mem q)
  have hΨ_conj : ∀ x g : G, Ψ (x * g * x⁻¹) = Ψ g := by
    intro x g
    simp only [Ψ, hψF_conj]
  have hΨ_mod : ∀ g : G, Ψ g ≡ 1 [ZMOD (p : ℤ)] := by
    intro g
    let q₀ : CQuot := Quotient.mk crel (pRegPart p hp g)
    have hq₀_mem : q₀ ∈ regClasses := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hrel : crel.r (Quotient.out q₀) (pRegPart p hp g) :=
        Quotient.exact (Quotient.out_eq q₀)
      obtain ⟨y, hy⟩ := hrel
      change y * pRegPart p hp g * y⁻¹ = Quotient.out q₀ at hy
      rw [← hy, orderOf_conj_eq]
      exact coprime_orderOf_pRegPart p hp g
    let q₀' : regClasses := ⟨q₀, hq₀_mem⟩
    have hq₀_conj : ∃ y : G, y * pRegPart p hp g * y⁻¹ = Quotient.out q₀ :=
      Quotient.exact (Quotient.out_eq q₀)
    have hval : Ψ g = cF q₀' * (ψF q₀' g : ℤ) := by
      simp only [Ψ]
      rw [Finset.sum_eq_single q₀']
      · intro q _ hne
        have hnot : ¬ ∃ y : G, y * pRegPart p hp g * y⁻¹ = Quotient.out q.1 := by
          rintro ⟨y, hy⟩
          apply hne
          apply Subtype.ext
          have : crel.r (Quotient.out q.1) (pRegPart p hp g) := ⟨y, hy⟩
          exact (Quotient.out_eq q.1).symm.trans (Quotient.sound this)
        rw [hψF_zero q g hnot, Nat.cast_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ q₀') h
    rw [hval]
    have h1 : (ψF q₀' g : ℤ) ≡ (dF q₀' : ℤ) [ZMOD (p : ℤ)] :=
      Int.natCast_modEq_iff.mpr (hψF_mod q₀' g hq₀_conj)
    exact (Int.ModEq.mul_left (cF q₀') h1).trans (hcF q₀')
  let a := (Fintype.card G).factorization p
  let m := Fintype.card G / p ^ a
  have hdvd : p ^ a ∣ Fintype.card G := Nat.ordProj_dvd (Fintype.card G) p
  have hmul : p ^ a * m = Fintype.card G := Nat.mul_div_cancel' hdvd
  have hm_ndvd : ¬ p ∣ m := Nat.not_dvd_ordCompl hp Fintype.card_pos.ne'
  have hpow_mod : ∀ g : G, ((p : ℤ) ^ a) ∣ (Ψ g ^ (p ^ a) - 1) := fun g => by
    have := Int.modEq_iff_dvd.mp (int_pow_prime_pow_modEq_one hp (hΨ_mod g) a).symm
    simpa using this
  let hZ : G → ℤ := fun g => (Ψ g ^ (p ^ a) - 1) / ((p : ℤ) ^ a)
  have hhZ_eq : ∀ g : G, ((p : ℤ) ^ a) * hZ g = Ψ g ^ (p ^ a) - 1 := fun g =>
    Int.mul_ediv_cancel' (hpow_mod g)
  have hhZ_conj : ∀ x g : G, hZ (x * g * x⁻¹) = hZ g := fun x g => by
    simp only [hZ, hΨ_conj]
  have hpow_mem : (fun g : G => (Ψ g ^ (p ^ a) : K)) ∈ brauerVA (G := G) ζ := by
    have heq : (fun g : G => (Ψ g ^ (p ^ a) : K)) = (fun g : G => (Ψ g : K)) ^ (p ^ a) := by
      ext g; simp
    rw [heq]
    exact brauerVA_pow ζ hΨ_mem (p ^ a) (pow_pos hp.pos a)
  have hm_pow_mem : (fun g : G => (m : K) * (Ψ g ^ (p ^ a) : K)) ∈ brauerVA (G := G) ζ := by
    have : (fun g : G => (m : K) * (Ψ g ^ (p ^ a) : K)) =
        ((m : A)) • (fun g : G => (Ψ g ^ (p ^ a) : K)) := by
      ext g; simp [Subalgebra.smul_def]
    rw [this]; exact Submodule.smul_mem _ _ hpow_mem
  have hGh_mem : (fun g : G => (Fintype.card G : K) * ((hZ g : A) : K)) ∈ brauerVA (G := G) ζ :=
    brauerVA_card_smul hζ (fun g => (hZ g : A)) (fun x g => by simp [hhZ_conj])
  refine ⟨m, hm_ndvd, ?_⟩
  have hfinal : (fun _ : G => (m : K)) =
      (fun g : G => (m : K) * (Ψ g ^ (p ^ a) : K)) -
      (fun g : G => (Fintype.card G : K) * ((hZ g : A) : K)) := by
    ext g
    simp only [Pi.sub_apply]
    have hhZ_coe : ((hZ g : A) : K) = (hZ g : K) := map_intCast A.val (hZ g)
    have hmulK : (Fintype.card G : K) = (m : K) * (p : K) ^ a := by
      rw [← hmul]; push_cast; ring
    have hhK : ((p : K) ^ a) * (hZ g : K) = (Ψ g : K) ^ (p ^ a) - 1 := by
      have := congrArg (Int.cast (R := K)) (hhZ_eq g)
      simpa using this
    rw [hhZ_coe, hmulK, mul_assoc, hhK]
    ring
  rw [hfinal]
  exact Submodule.sub_mem _ hm_pow_mem hGh_mem

/-- The trivial class function `1_G` lies in `brauerVA ζ`. -/
private lemma brauerVA_one_mem {ζ : K} (hζ : IsPrimitiveRoot ζ (Fintype.card G)) :
    (fun _ : G => (1 : K)) ∈ brauerVA (G := G) ζ := by
  let A := Algebra.adjoin ℤ ({ζ} : Set K)
  let I : Ideal ℤ :=
    { carrier := { z : ℤ | (fun _ : G => (z : K)) ∈ brauerVA (G := G) ζ }
      add_mem' := fun {a b} ha hb => by
        change (fun _ : G => ((a + b : ℤ) : K)) ∈ brauerVA (G := G) ζ
        have : (fun _ : G => ((a + b : ℤ) : K)) =
            (fun _ : G => (a : K)) + (fun _ : G => (b : K)) := by ext; push_cast; rfl
        rw [this]; exact Submodule.add_mem _ ha hb
      zero_mem' := by
        change (fun _ : G => ((0 : ℤ) : K)) ∈ brauerVA (G := G) ζ
        have : (fun _ : G => ((0 : ℤ) : K)) = 0 := by ext; simp
        rw [this]; exact Submodule.zero_mem _
      smul_mem' := fun r {a} ha => by
        change (fun _ : G => ((r * a : ℤ) : K)) ∈ brauerVA (G := G) ζ
        have : (fun _ : G => ((r * a : ℤ) : K)) =
            ((r : A)) • (fun _ : G => (a : K)) := by ext; simp [Subalgebra.smul_def]
        rw [this]; exact Submodule.smul_mem _ _ ha }
  obtain ⟨d, hd⟩ := IsPrincipalIdealRing.principal I
  have hI_ne : I ≠ ⊥ := by
    obtain ⟨m₂, hm₂_ndvd, hm₂_mem⟩ := brauerVA_local_coprime_one hζ 2 Nat.prime_two
    intro hbot
    have hm₂0 : (m₂ : ℤ) = 0 := by
      have : (m₂ : ℤ) ∈ (⊥ : Ideal ℤ) := hbot ▸ (show (m₂ : ℤ) ∈ I by simpa [I] using hm₂_mem)
      exact Ideal.mem_bot.mp this
    exact hm₂_ndvd (by rw [Int.natCast_eq_zero.mp hm₂0]; exact dvd_zero 2)
  have hd_ne : d ≠ 0 := fun h0 => hI_ne (by rw [hd, h0, Ideal.span_singleton_eq_bot])
  have hnat_eq1 : d.natAbs = 1 := by
    by_contra hne1
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne1
    obtain ⟨m, hm_ndvd, hm_mem⟩ := brauerVA_local_coprime_one hζ p hp
    have hmI : (m : ℤ) ∈ Ideal.span {d} := by
      have : (m : ℤ) ∈ I := by simpa [I] using hm_mem
      rwa [hd] at this
    rw [Ideal.mem_span_singleton] at hmI
    have hdm : d.natAbs ∣ m := Int.natAbs_dvd_natAbs.mpr hmI
    exact hm_ndvd (hpdvd.trans hdm)
  have h1_mem : (1 : ℤ) ∈ I := by
    rw [hd, Ideal.mem_span_singleton]
    rcases Int.natAbs_eq_iff.mp hnat_eq1 with rfl | rfl
    · exact dvd_refl 1
    · exact ⟨-1, by norm_num⟩
  simpa [I] using h1_mem

/-- **Brauer's Induction Theorem (Representation Level, Serre Ch. 10, Thm. 19):**
For any finite group `G` and any field `K` of characteristic `0` containing a primitive `|G|`-th
root of unity, there exist finite lists `L_pos, L_neg` of pairs `(H, χ)` with `H ≤ G` elementary
and `χ : H →* Kˣ` such that
`K_triv × (∏_{(H, χ) ∈ L_neg} Ind_H^G(χ)) ≃_{K[G]} (∏_{(H, χ) ∈ L_pos} Ind_H^G(χ))`. -/
theorem brauer_trivial_rep_iso {ζ : K} (hζ : IsPrimitiveRoot ζ (Fintype.card G)) :
    ∃ (L_pos L_neg : List (Σ H : Subgroup G, H →* Kˣ)),
      (∀ x ∈ L_pos, IsAnyElementary x.1) ∧
      (∀ x ∈ L_neg, IsAnyElementary x.1) ∧
      Nonempty (((Representation.trivial K G K).prod
          (repPi fun i : Fin L_neg.length => indFun (L_neg.get i).1 (ofOneDim K (L_neg.get i).2))).Equiv
          (repPi fun i : Fin L_pos.length => indFun (L_pos.get i).1 (ofOneDim K (L_pos.get i).2))) := by
  classical
  let A := Algebra.adjoin ℤ ({ζ} : Set K)
  have hone_mem := brauerVA_one_mem hζ
  rw [brauerVA, Submodule.mem_span_set] at hone_mem
  obtain ⟨c, hc_supp, hc_sum⟩ := hone_mem
  have hζ_int : IsIntegral ℤ ζ :=
    IsIntegral.of_pow Fintype.card_pos (by rw [hζ.pow_eq_one]; exact isIntegral_one)
  let pb : PowerBasis ℤ A := Algebra.adjoin.powerBasis' hζ_int
  have hpb_pos : 0 < pb.dim := by
    by_contra h0
    have hdim0 : pb.dim = 0 := Nat.eq_zero_of_not_pos h0
    have : Subsingleton (Fin pb.dim → ℤ) := by rw [hdim0]; infer_instance
    have : Subsingleton A := pb.basis.equivFun.subsingleton_congr.mpr ‹_›
    have : (0 : K) = 1 := congrArg Subtype.val (Subsingleton.elim (0 : A) 1)
    exact zero_ne_one this
  let idx0 : Fin pb.dim := ⟨0, hpb_pos⟩
  let π : A →+ ℤ :=
    { toFun := fun a => pb.basis.repr a idx0
      map_zero' := by simp
      map_add' := fun a b => by simp }
  have hπ1 : π 1 = 1 := by
    have h1 : (1 : A) = pb.basis idx0 := by rw [pb.basis_eq_pow]; simp [idx0]
    change pb.basis.repr 1 idx0 = 1
    rw [h1, pb.basis.repr_self, Finsupp.single_eq_same]
  have hπ_int : ∀ z : ℤ, π (z : A) = z := fun z => by
    have : (z : A) = z • (1 : A) := by rw [zsmul_eq_mul, mul_one]
    rw [this, map_zsmul, hπ1, zsmul_eq_mul, mul_one, Int.cast_id]
  have hsupp_ex : ∀ f ∈ c.support,
      ∃ (H : Subgroup G) (_ : IsAnyElementary H) (χ : H →* Kˣ), f = inducedOneDimChar H χ :=
    fun f hf => hc_supp hf
  choose Hf hHf_elem χf hχf_eq using fun f : c.support => hsupp_ex f.1 f.2
  let nOf : c.support → ℤ := fun f => π (c f.1)
  let L_pos : List (Σ H : Subgroup G, H →* Kˣ) :=
    c.support.attach.toList.flatMap fun f =>
      List.replicate (nOf f).toNat ⟨Hf f, χf f⟩
  let L_neg : List (Σ H : Subgroup G, H →* Kˣ) :=
    c.support.attach.toList.flatMap fun f =>
      List.replicate (-nOf f).toNat ⟨Hf f, χf f⟩
  have hL_pos_elem : ∀ x ∈ L_pos, IsAnyElementary x.1 := by
    intro x hx
    rw [List.mem_flatMap] at hx
    obtain ⟨f, _, hfx⟩ := hx
    rw [List.mem_replicate] at hfx
    rw [hfx.2]; exact hHf_elem f
  have hL_neg_elem : ∀ x ∈ L_neg, IsAnyElementary x.1 := by
    intro x hx
    rw [List.mem_flatMap] at hx
    obtain ⟨f, _, hfx⟩ := hx
    rw [List.mem_replicate] at hfx
    rw [hfx.2]; exact hHf_elem f
  refine ⟨L_pos, L_neg, hL_pos_elem, hL_neg_elem, ?_⟩
  have : Invertible (Nat.card G : K) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have : NeZero (Nat.card G : K) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  have hsum_list : ∀ (L : List (Σ H : Subgroup G, H →* Kˣ))
      (F : (Σ H : Subgroup G, H →* Kˣ) → K),
      (∑ i : Fin L.length, F (L.get i)) = (L.map F).sum := by
    intro L F
    induction L with
    | nil => simp
    | cons a t ih =>
      rw [List.map_cons, List.sum_cons, ← ih]
      change (∑ i : Fin (t.length + 1), F ((a :: t).get i)) = F a + ∑ i : Fin t.length, F (t.get i)
      rw [Fin.sum_univ_succ]
      rfl
  refine equiv_of_finrank_intertwining_eq _ _ fun d σ => ?_
  apply Nat.cast_injective (R := K)
  rw [← Representation.card_inv_mul_sum_char_mul_char_eq_finrank σ,
    ← Representation.card_inv_mul_sum_char_mul_char_eq_finrank σ]
  let ip : (G → K) → K := fun φ => (Nat.card G : K)⁻¹ * ∑ g : G, φ g * σ.character g⁻¹
  have hip_add : ∀ φ₁ φ₂, ip (φ₁ + φ₂) = ip φ₁ + ip φ₂ := fun φ₁ φ₂ => by
    simp only [ip, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
  have hip_sum : ∀ (s : Finset c.support) (φ : c.support → G → K),
      ip (fun g => ∑ i ∈ s, φ i g) = ∑ i ∈ s, ip (φ i) := by
    intro s φ
    simp only [ip, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
  have hip_smul : ∀ (a : K) (φ : G → K), ip (fun g => a * φ g) = a * ip φ := fun a φ => by
    simp only [ip, mul_assoc, ← Finset.mul_sum, mul_left_comm]
  have hchar_ind : ∀ x : (Σ H : Subgroup G, H →* Kˣ),
      (indFun x.1 (ofOneDim K x.2)).character = inducedOneDimChar x.1 x.2 := by
    intro ⟨H, χ⟩
    ext g
    rw [character_indFun_eq_inducedChar H (ofOneDim K χ) g]
    unfold inducedOneDimChar
    congr 1; ext h; exact character_ofOneDim χ h
  have hchar_triv : (Representation.trivial K G K).character = fun _ => (1 : K) := by
    ext g; simp [Representation.character, Representation.trivial]
  have hsum_flatMap : ∀ (l : List c.support) (n : c.support → ℕ) (v : c.support → K),
      (l.flatMap fun f => List.replicate (n f) (v f)).sum =
        (l.map fun f => (n f : K) * v f).sum := by
    intro l n v
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.flatMap_cons, List.sum_append, List.sum_replicate, nsmul_eq_mul,
        List.map_cons, List.sum_cons, ih]
  have hLHS : (Nat.card G : K)⁻¹ * ∑ g : G,
      ((Representation.trivial K G K).prod
        (repPi fun i : Fin L_neg.length => indFun (L_neg.get i).1 (ofOneDim K (L_neg.get i).2))).character g *
      σ.character g⁻¹ =
      ip (fun _ => 1) + ∑ f ∈ c.support.attach,
        ((-nOf f).toNat : K) * ip (inducedOneDimChar (Hf f) (χf f)) := by
    change ip _ = _
    have hfun : ((Representation.trivial K G K).prod
        (repPi fun i : Fin L_neg.length => indFun (L_neg.get i).1 (ofOneDim K (L_neg.get i).2))).character =
        (fun _ => (1 : K)) +
          (fun g => ∑ f ∈ c.support.attach, ((-nOf f).toNat : K) * inducedOneDimChar (Hf f) (χf f) g) := by
      ext g
      rw [character_prod, character_repPi, hchar_triv]
      simp only [Pi.add_apply, hchar_ind]
      congr 1
      rw [hsum_list L_neg (fun x => inducedOneDimChar x.1 x.2 g)]
      simp only [L_neg, List.map_flatMap, List.map_replicate]
      rw [hsum_flatMap]
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
      rfl
    rw [hfun, hip_add, hip_sum]
    congr 1
    refine Finset.sum_congr rfl fun f _ => hip_smul _ _
  have hRHS : (Nat.card G : K)⁻¹ * ∑ g : G,
      (repPi fun i : Fin L_pos.length => indFun (L_pos.get i).1 (ofOneDim K (L_pos.get i).2)).character g *
      σ.character g⁻¹ =
      ∑ f ∈ c.support.attach,
        ((nOf f).toNat : K) * ip (inducedOneDimChar (Hf f) (χf f)) := by
    change ip _ = _
    have hfun : (repPi fun i : Fin L_pos.length => indFun (L_pos.get i).1 (ofOneDim K (L_pos.get i).2)).character =
        fun g => ∑ f ∈ c.support.attach, ((nOf f).toNat : K) * inducedOneDimChar (Hf f) (χf f) g := by
      ext g
      rw [character_repPi]
      simp only [hchar_ind]
      rw [hsum_list L_pos (fun x => inducedOneDimChar x.1 x.2 g)]
      simp only [L_pos, List.map_flatMap, List.map_replicate]
      rw [hsum_flatMap]
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
      rfl
    rw [hfun, hip_sum]
    refine Finset.sum_congr rfl fun f _ => hip_smul _ _
  rw [hLHS, hRHS]
  have hip_rel : ip (fun _ => 1) =
      ∑ f ∈ c.support.attach, (c f.1 : K) * ip (inducedOneDimChar (Hf f) (χf f)) := by
    have h1 : (fun _ : G => (1 : K)) =
        fun g => ∑ f ∈ c.support.attach, (c f.1 : K) * inducedOneDimChar (Hf f) (χf f) g := by
      ext g
      have hcg := congrFun hc_sum g
      rw [Finsupp.sum, Finset.sum_apply] at hcg
      rw [← hcg, ← Finset.sum_attach c.support]
      refine Finset.sum_congr rfl fun f _ => ?_
      simp only [Pi.smul_apply, Subalgebra.smul_def, smul_eq_mul]
      rw [hχf_eq f]
    conv_lhs => rw [h1]
    rw [hip_sum]
    refine Finset.sum_congr rfl fun f _ => hip_smul _ _
  have hip_one_nat : ip (fun _ => 1) =
      (Module.finrank K (IntertwiningMap σ (Representation.trivial K G K)) : K) := by
    rw [← hchar_triv]
    exact Representation.card_inv_mul_sum_char_mul_char_eq_finrank σ (Representation.trivial K G K)
  have hip_ind_nat : ∀ f : c.support, ip (inducedOneDimChar (Hf f) (χf f)) =
      (Module.finrank K (IntertwiningMap σ (indFun (Hf f) (ofOneDim K (χf f)))) : K) := fun f => by
    rw [← hchar_ind ⟨Hf f, χf f⟩]
    exact Representation.card_inv_mul_sum_char_mul_char_eq_finrank σ _
  let m0 : ℕ := Module.finrank K (IntertwiningMap σ (Representation.trivial K G K))
  let mF : c.support → ℕ := fun f =>
    Module.finrank K (IntertwiningMap σ (indFun (Hf f) (ofOneDim K (χf f))))
  have hrelA : (m0 : A) = ∑ f ∈ c.support.attach, c f.1 * (mF f : A) := by
    apply Subtype.ext
    change A.val (m0 : A) = A.val (∑ f ∈ c.support.attach, c f.1 * (mF f : A))
    simp only [map_natCast, map_sum, map_mul]
    change (m0 : K) = ∑ f ∈ c.support.attach, (c f.1 : K) * (mF f : K)
    rw [← hip_one_nat, hip_rel]
    refine Finset.sum_congr rfl fun f _ => by rw [hip_ind_nat f]
  have hrelZ : (m0 : ℤ) = ∑ f ∈ c.support.attach, nOf f * (mF f : ℤ) := by
    have hπ_eq := congrArg π hrelA
    rw [map_sum] at hπ_eq
    have hlhs : π (m0 : A) = (m0 : ℤ) := by
      have : (m0 : A) = ((m0 : ℤ) : A) := by simp
      rw [this, hπ_int]
    have hrhs : ∀ f : c.support, π (c f.1 * (mF f : A)) = nOf f * (mF f : ℤ) := fun f => by
      have : c f.1 * (mF f : A) = (mF f : ℤ) • c f.1 := by simp [mul_comm]
      rw [this, map_zsmul, smul_eq_mul, mul_comm]
    rw [hlhs] at hπ_eq
    simpa only [hrhs] using hπ_eq
  have hsplit : ∀ f : c.support, (nOf f : K) = ((nOf f).toNat : K) - ((-nOf f).toNat : K) := by
    intro f
    have hZ : nOf f = ((nOf f).toNat : ℤ) - ((-nOf f).toNat : ℤ) := by omega
    exact_mod_cast hZ
  have hK : (m0 : K) = ∑ f ∈ c.support.attach,
      (((nOf f).toNat : K) - ((-nOf f).toNat : K)) * (mF f : K) := by
    have h1 : (m0 : K) = ∑ f ∈ c.support.attach, (nOf f : K) * (mF f : K) := by
      exact_mod_cast hrelZ
    simpa only [hsplit] using h1
  rw [hip_one_nat]
  simp_rw [hip_ind_nat]
  change (m0 : K) + ∑ f ∈ c.support.attach, ((-nOf f).toNat : K) * (mF f : K) =
    ∑ f ∈ c.support.attach, ((nOf f).toNat : K) * (mF f : K)
  rw [hK]
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  ring

/-- **Brauer's Induction Theorem for the Trivial Character `1_G` (Serre Ch. 10, Thm. 19):**
For any finite group `G` and any field `K` of characteristic `0` containing a primitive `|G|`-th
root of unity, there exist finitely many elementary subgroups `H_i ≤ G`, 1-dimensional characters
`χ_i : H_i →* Kˣ`, and integers `n_i : ℤ` such that as class functions `G → K`,
`1 = ∑ i, (n_i : K) * inducedOneDimChar (H_i) (χ_i)`. -/
theorem brauer_trivial_char_eq_sum_ind_elementary {ζ : K}
    (hζ : IsPrimitiveRoot ζ (Fintype.card G)) :
    ∃ (m : ℕ) (H : Fin m → Subgroup G) (χ : ∀ i, H i →* Kˣ) (n : Fin m → ℤ),
      (∀ i, IsAnyElementary (H i)) ∧
      ∀ g : G, (1 : K) = ∑ i : Fin m, (n i : K) * inducedOneDimChar (H i) (χ i) g := by
  classical
  have : NeZero (Nat.card G : K) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  obtain ⟨L_pos, L_neg, hpos_e, hneg_e, ⟨e⟩⟩ := brauer_trivial_rep_iso hζ
  let L := L_pos ++ L_neg
  let H : Fin L.length → Subgroup G := fun i => (L.get i).1
  let χ : ∀ i : Fin L.length, H i →* Kˣ := fun i => (L.get i).2
  let n : Fin L.length → ℤ := fun i => if i.1 < L_pos.length then 1 else -1
  refine ⟨L.length, H, χ, n, ?_, ?_⟩
  · intro i
    rcases List.mem_append.mp (List.get_mem L i) with hp | hn
    · exact hpos_e _ hp
    · exact hneg_e _ hn
  · intro g
    have hce := congrFun (Representation.char_iso e) g
    have hchar_ind : ∀ x : (Σ H : Subgroup G, H →* Kˣ),
        (indFun x.1 (ofOneDim K x.2)).character g = inducedOneDimChar x.1 x.2 g := by
      intro ⟨H₀, χ₀⟩
      rw [character_indFun_eq_inducedChar H₀ (ofOneDim K χ₀) g]
      unfold inducedOneDimChar
      congr 1; ext h; exact character_ofOneDim χ₀ h
    rw [character_prod, character_repPi, character_repPi] at hce
    simp_rw [hchar_ind] at hce
    simp only [Representation.character, Representation.trivial, MonoidHom.one_apply,
      LinearMap.trace_one, Module.finrank_self, Nat.cast_one] at hce
    have hlen : L.length = L_pos.length + L_neg.length := List.length_append
    let eqF : Fin (L_pos.length + L_neg.length) ≃ Fin L.length := finCongr hlen.symm
    rw [← Fintype.sum_equiv eqF
      (fun j => (n (eqF j) : K) * inducedOneDimChar (H (eqF j)) (χ (eqF j)) g)
      (fun i => (n i : K) * inducedOneDimChar (H i) (χ i) g) (fun _ => rfl)]
    rw [Fin.sum_univ_add]
    have hsum1 : (∑ i : Fin L_pos.length,
        (n (eqF (Fin.castAdd L_neg.length i)) : K) *
          inducedOneDimChar (H (eqF (Fin.castAdd L_neg.length i)))
            (χ (eqF (Fin.castAdd L_neg.length i))) g) =
        ∑ i : Fin L_pos.length, inducedOneDimChar (L_pos.get i).1 (L_pos.get i).2 g := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : (eqF (Fin.castAdd L_neg.length i)).1 = i.1 := rfl
      have hget : L.get (eqF (Fin.castAdd L_neg.length i)) = L_pos.get i := by
        simp [L, eqF, List.get_eq_getElem, List.getElem_append_left i.2]
      have hn1 : n (eqF (Fin.castAdd L_neg.length i)) = 1 := by simp [n, hi, i.2]
      rw [hn1, Int.cast_one, one_mul]
      change inducedOneDimChar (L.get (eqF (Fin.castAdd L_neg.length i))).1
        (L.get (eqF (Fin.castAdd L_neg.length i))).2 g = _
      rw [hget]
    have hsum2 : (∑ j : Fin L_neg.length,
        (n (eqF (Fin.natAdd L_pos.length j)) : K) *
          inducedOneDimChar (H (eqF (Fin.natAdd L_pos.length j)))
            (χ (eqF (Fin.natAdd L_pos.length j))) g) =
        -(∑ j : Fin L_neg.length, inducedOneDimChar (L_neg.get j).1 (L_neg.get j).2 g) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj : (eqF (Fin.natAdd L_pos.length j)).1 = L_pos.length + j.1 := rfl
      have hnot : ¬ (L_pos.length + j.1 < L_pos.length) := by omega
      have hget : L.get (eqF (Fin.natAdd L_pos.length j)) = L_neg.get j := by
        simp [L, eqF, List.get_eq_getElem, List.getElem_append_right (Nat.le_add_right _ _)]
      have hn1 : n (eqF (Fin.natAdd L_pos.length j)) = -1 := by simp [n, hj, hnot]
      rw [hn1, Int.cast_neg, Int.cast_one, neg_one_mul]
      congr 1
      change inducedOneDimChar (L.get (eqF (Fin.natAdd L_pos.length j))).1
        (L.get (eqF (Fin.natAdd L_pos.length j))).2 g = _
      rw [hget]
    rw [hsum1, hsum2]
    exact eq_add_neg_iff_add_eq.mpr hce

end BrauerInduction

/-! ## §3. Normal `ℓ`-Groups, Blichfeldt's Monomial Theorem, and Modular Brauer Lifting -/

section NormalPGroupTrivial

/-- If a linear endomorphism `T` of a nontrivial vector space satisfies `T ^ n = 0`, then `T` has a
nonzero vector in its kernel. -/
private lemma exists_nonzero_ker_of_pow_eq_zero {k V : Type*} [Field k]
    [AddCommGroup V] [Module k V] [Nontrivial V] {T : Module.End k V} {n : ℕ}
    (hT : T ^ n = 0) : ∃ v : V, v ≠ 0 ∧ T v = 0 := by
  induction n with
  | zero =>
    rw [pow_zero] at hT
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have h1 := congrArg (fun f : Module.End k V => f v) hT
    simp only [Module.End.one_apply, LinearMap.zero_apply] at h1
    exact absurd h1 hv
  | succ m ih =>
    by_cases hm : T ^ m = 0
    · exact ih hm
    · have hex : ∃ u : V, (T ^ m) u ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hm (LinearMap.ext hall)
      obtain ⟨u, hu⟩ := hex
      refine ⟨(T ^ m) u, hu, ?_⟩
      have h1 := congrArg (fun f : Module.End k V => f u) hT
      rw [pow_succ', Module.End.mul_apply, LinearMap.zero_apply] at h1
      exact h1

/-- Auxiliary universe-fixed strong induction for `exists_nonzero_fixed_of_isPGroup`. -/
private lemma exists_nonzero_fixed_of_isPGroup_aux.{u, v, w}
    {k : Type u} [Field k] {ℓ : ℕ} [Fact ℓ.Prime] [CharP k ℓ]
    (n : ℕ) :
    ∀ (P : Type v) [Group P] [Finite P], Nat.card P = n → IsPGroup ℓ P →
      ∀ (V : Type w) [AddCommGroup V] [Module k V] [Nontrivial V] (ρ : Representation k P V),
        ∃ v : V, v ≠ 0 ∧ ∀ g : P, ρ g v = v := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro P _ _ hcard hP V _ _ _ ρ
    by_cases hsub : Subsingleton P
    · obtain ⟨v, hv⟩ := exists_ne (0 : V)
      refine ⟨v, hv, fun g => ?_⟩
      rw [Subsingleton.elim g 1, map_one, Module.End.one_apply]
    · have : Nontrivial P := not_subsingleton_iff_nontrivial.mp hsub
      have hZ_nt : Nontrivial (Subgroup.center P) := hP.center_nontrivial
      obtain ⟨⟨z, hz_mem⟩, hz_ne⟩ := exists_ne (1 : Subgroup.center P)
      have hz_ne1 : z ≠ 1 := fun h => hz_ne (Subtype.ext h)
      obtain ⟨m, hm⟩ := hP z
      have hpow0 : (ρ z - 1) ^ (ℓ ^ m) = 0 := by
        have hpoly : (Polynomial.X - 1 : Polynomial k) ^ (ℓ ^ m) =
            Polynomial.X ^ (ℓ ^ m) - 1 := by
          rw [sub_pow_char_pow, one_pow]
        have hev := congrArg (Polynomial.aeval (ρ z)) hpoly
        simp only [map_pow, map_sub, Polynomial.aeval_X, map_one] at hev
        rw [hev, ← map_pow, hm, map_one, sub_self]
      obtain ⟨w₀, hw₀_ne, hw₀_ker⟩ := exists_nonzero_ker_of_pow_eq_zero hpow0
      have hw₀_fix : ρ z w₀ = w₀ := by
        have h1 : ρ z w₀ - w₀ = 0 := by
          simpa [LinearMap.sub_apply, Module.End.one_apply] using hw₀_ker
        exact sub_eq_zero.mp h1
      let W : Subrepresentation ρ :=
        { toSubmodule := LinearMap.ker (ρ z - 1)
          apply_mem_toSubmodule := fun g v hv => by
            rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at hv ⊢
            have hcomm : z * g = g * z := (Subgroup.mem_center_iff.mp hz_mem g).symm
            calc ρ z (ρ g v) = ρ (z * g) v := by rw [map_mul, Module.End.mul_apply]
              _ = ρ (g * z) v := by rw [hcomm]
              _ = ρ g (ρ z v) := by rw [map_mul, Module.End.mul_apply]
              _ = ρ g v := by rw [hv] }
      have hW_nt : Nontrivial W.toSubmodule :=
        ⟨⟨⟨w₀, by
            rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, hw₀_fix, sub_self]⟩,
          0, fun h => hw₀_ne (congrArg Subtype.val h)⟩⟩
      let Z : Subgroup P := Subgroup.zpowers z
      have hZ_norm : Z.Normal :=
        ⟨fun a ha g => by
          obtain ⟨r, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
          have hcomm : g * z ^ r = z ^ r * g :=
            (Commute.zpow_right (Subgroup.mem_center_iff.mp hz_mem g) r).eq
          have : g * z ^ r * g⁻¹ = z ^ r := by rw [hcomm]; group
          rw [this]; exact Subgroup.mem_zpowers_iff.mpr ⟨r, rfl⟩⟩
      have hW_triv_Z : ∀ a ∈ Z, W.toRepresentation a = 1 := by
        intro a ha
        obtain ⟨r, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
        have hfix1 : W.toRepresentation z = 1 := by
          apply LinearMap.ext; intro u
          apply Subtype.ext
          change ρ z u.1 = u.1
          exact sub_eq_zero.mp u.2
        have hfix_inv : W.toRepresentation z⁻¹ = 1 := by
          have h1 : W.toRepresentation z⁻¹ * W.toRepresentation z = 1 := by
            rw [← map_mul, inv_mul_cancel, map_one]
          rwa [hfix1, mul_one] at h1
        clear ha
        induction r using Int.induction_on with
        | zero => simp
        | succ k ihk =>
          rw [zpow_add, zpow_one, map_mul, ihk, hfix1, mul_one]
        | pred k ihk =>
          rw [zpow_sub, zpow_one, map_mul, ihk, hfix_inv, mul_one]
      let ρQ : Representation k (P ⧸ Z) W.toSubmodule :=
        QuotientGroup.lift Z W.toRepresentation hW_triv_Z
      have hPQ_pg : IsPGroup ℓ (P ⧸ Z) := hP.to_quotient Z
      have hZ_gt1 : 1 < Nat.card Z := by
        have hZ_nt' : Nontrivial Z :=
          ⟨⟨⟨z, Subgroup.mem_zpowers z⟩, 1, fun h => hz_ne1 (congrArg Subtype.val h)⟩⟩
        exact Finite.one_lt_card
      have hcard_lt : Nat.card (P ⧸ Z) < n := by
        rw [← hcard]
        have hmul := Subgroup.card_mul_index Z
        rw [Subgroup.index_eq_card] at hmul
        have hpos : 0 < Nat.card (P ⧸ Z) := Nat.card_pos
        nlinarith
      obtain ⟨u, hu_ne, hu_fix⟩ := ih (Nat.card (P ⧸ Z)) hcard_lt (P ⧸ Z) rfl hPQ_pg
        W.toSubmodule ρQ
      refine ⟨u.1, fun h => hu_ne (Subtype.ext h), fun g => ?_⟩
      have h1 := hu_fix (QuotientGroup.mk g)
      exact congrArg Subtype.val h1

/-- Every representation of a finite `ℓ`-group over a field of characteristic `ℓ` on a nontrivial
vector space has a nonzero fixed vector. -/
theorem exists_nonzero_fixed_of_isPGroup {k P V : Type*} [Field k] {ℓ : ℕ} [Fact ℓ.Prime]
    [CharP k ℓ] [Group P] [Finite P] [AddCommGroup V] [Module k V] [Nontrivial V]
    (hP : IsPGroup ℓ P) (ρ : Representation k P V) :
    ∃ v : V, v ≠ 0 ∧ ∀ g : P, ρ g v = v :=
  exists_nonzero_fixed_of_isPGroup_aux (Nat.card P) P rfl hP V ρ

/-- **Normal `ℓ`-groups act trivially on simple characteristic-`ℓ` modules:**
If `Q ⊴ H` is a normal finite `ℓ`-group and `ρ` is an irreducible `k[H]`-module over a field `k`
of characteristic `ℓ`, then `Q` acts trivially on `V`. -/
theorem trivial_action_of_normal_pGroup_on_simple {k H V : Type*} [Field k] {ℓ : ℕ} [Fact ℓ.Prime]
    [CharP k ℓ] [Group H] [Finite H] [AddCommGroup V] [Module k V]
    (Q : Subgroup H) [Q.Normal] (hQ : IsPGroup ℓ Q)
    (ρ : Representation k H V) [IsIrreducible ρ] :
    ∀ q ∈ Q, ∀ v : V, ρ q v = v := by
  have hV_nt : Nontrivial V := by
    by_contra hnot
    have hsub : Subsingleton V := not_nontrivial_iff_subsingleton.mp hnot
    have htop_bot : (⊤ : Subrepresentation ρ) = ⊥ :=
      Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _)
    obtain ⟨S, T, hST⟩ := exists_pair_ne (Subrepresentation ρ)
    exact hST (by
      rcases eq_bot_or_eq_top S with rfl | rfl <;> rcases eq_bot_or_eq_top T with rfl | rfl <;>
        first | rfl | exact htop_bot | exact htop_bot.symm)
  obtain ⟨v₀, hv₀_ne, hv₀_fix⟩ := exists_nonzero_fixed_of_isPGroup hQ (ρ.comp Q.subtype)
  let Vfix : Subrepresentation ρ :=
    { toSubmodule :=
        { carrier := { v : V | ∀ q ∈ Q, ρ q v = v }
          add_mem' := fun {a b} ha hb q hq => by rw [map_add, ha q hq, hb q hq]
          zero_mem' := fun q _ => map_zero (ρ q)
          smul_mem' := fun c {v} hv q hq => by rw [map_smul, hv q hq] }
      apply_mem_toSubmodule := fun h v hv q hq => by
        have hconj_mem : h⁻¹ * q * h ∈ Q := by
          have := Subgroup.Normal.conj_mem' ‹Q.Normal› q hq h
          simpa using this
        have hgrp : q * h = h * (h⁻¹ * q * h) := by group
        calc ρ q (ρ h v) = ρ (q * h) v := by rw [map_mul, Module.End.mul_apply]
          _ = ρ (h * (h⁻¹ * q * h)) v := by rw [hgrp]
          _ = ρ h (ρ (h⁻¹ * q * h) v) := by rw [map_mul, Module.End.mul_apply]
          _ = ρ h v := by rw [hv _ hconj_mem] }
  have hVfix_ne : Vfix ≠ ⊥ := by
    intro hbot
    have hv₀_mem : v₀ ∈ Vfix.toSubmodule := fun q hq => hv₀_fix ⟨q, hq⟩
    have hsub : Vfix.toSubmodule = ⊥ := congrArg Subrepresentation.toSubmodule hbot
    exact hv₀_ne ((Submodule.mem_bot k).mp (hsub ▸ hv₀_mem))
  have hVfix_top : Vfix = ⊤ := (eq_bot_or_eq_top Vfix).resolve_left hVfix_ne
  intro q hq v
  have hv_mem : v ∈ Vfix.toSubmodule := by
    rw [congrArg Subrepresentation.toSubmodule hVfix_top]
    trivial
  exact hv_mem q hq

end NormalPGroupTrivial

/-! ### Blichfeldt's Monomial Theorem for Finite Nilpotent Groups -/

section Blichfeldt

/-- Over any field `F`, if `ω` is a primitive `n`-th root of unity (`0 < n`), then
`X ^ n - 1 = ∏ i ∈ range n, (X - C (ω ^ i))`. -/
private lemma X_pow_sub_one_eq_prod_of_isPrimitiveRoot {F : Type*} [Field F]
    {n : ℕ} (hn : 0 < n) {ω : F} (hω : IsPrimitiveRoot ω n) :
    (Polynomial.X : Polynomial F) ^ n - 1 =
      ∏ i ∈ Finset.range n, (Polynomial.X - Polynomial.C (ω ^ i)) := by
  classical
  let p : Polynomial F := Polynomial.X ^ n - 1
  let q : Polynomial F := ∏ i ∈ Finset.range n, (Polynomial.X - Polynomial.C (ω ^ i))
  have hp_monic : p.Monic := Polynomial.monic_X_pow_sub_C (1 : F) hn.ne'
  have hq_monic : q.Monic := Polynomial.monic_prod_of_monic _ _ fun i _ =>
    Polynomial.monic_X_sub_C (ω ^ i)
  have hp_deg : p.natDegree = n := Polynomial.natDegree_X_pow_sub_C
  have hq_deg : q.natDegree = n := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (ω ^ i)]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul,
      mul_one]
  by_contra hne
  have hsub_ne : p - q ≠ 0 := sub_ne_zero.mpr hne
  have hsub_deg : (p - q).natDegree < n := by
    have hdeg_lt : (p - q).degree < p.degree := by
      refine Polynomial.degree_sub_lt_left ?_ hp_monic.ne_zero ?_
      · rw [Polynomial.degree_eq_natDegree hp_monic.ne_zero,
          Polynomial.degree_eq_natDegree hq_monic.ne_zero, hp_deg, hq_deg]
      · rw [hp_monic.leadingCoeff, hq_monic.leadingCoeff]
    rw [Polynomial.degree_eq_natDegree hp_monic.ne_zero, hp_deg] at hdeg_lt
    exact (Polynomial.natDegree_lt_iff_degree_lt hsub_ne).mpr hdeg_lt
  let S : Finset F := (Finset.range n).image (fun i => ω ^ i)
  have hS_card : S.card = n := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    exact hω.injOn_pow hi hj hij
  have hS_sub : S ⊆ (p - q).roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne, Polynomial.IsRoot.def,
      Polynomial.eval_sub]
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    have hp_ev : p.eval (ω ^ i) = 0 := by
      simp only [p, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
      rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow, sub_self]
    have hq_ev : q.eval (ω ^ i) = 0 := by
      simp only [q, Polynomial.eval_prod]
      exact Finset.prod_eq_zero hi (by simp)
    rw [hp_ev, hq_ev, sub_self]
  have hle1 : S.card ≤ (p - q).roots.card :=
    (Finset.card_le_card hS_sub).trans (Multiset.toFinset_card_le _)
  have hle2 : (p - q).roots.card ≤ (p - q).natDegree := Polynomial.card_roots' (p - q)
  omega

/-- If `T : Module.End k V` on a nontrivial `k`-vector space satisfies `T ^ n = 1` and `ω : k` is
a primitive `n`-th root of unity (`0 < n`), then `T` has an eigenvector in `V` with eigenvalue
`ω ^ i` for some `i < n`. -/
private lemma exists_eigenvector_of_pow_eq_one {k V : Type*} [Field k]
    [AddCommGroup V] [Module k V] [Nontrivial V] {n : ℕ} (hn : 0 < n) {ω : k}
    (hω : IsPrimitiveRoot ω n) (T : Module.End k V) (hT : T ^ n = 1) :
    ∃ (i : ℕ), i < n ∧ ∃ v : V, v ≠ 0 ∧ T v = (ω ^ i) • v := by
  have hpoly_list : (Polynomial.X : Polynomial k) ^ n - 1 =
      ((List.range n).map fun i => (Polynomial.X - Polynomial.C (ω ^ i))).prod := by
    rw [X_pow_sub_one_eq_prod_of_isPrimitiveRoot hn hω]
    clear hn hω hT
    induction n with
    | zero => simp
    | succ m ihm =>
      rw [Finset.prod_range_succ, List.range_succ, List.map_append, List.prod_append,
        List.map_singleton, List.prod_singleton, ihm]
  have hlist_prod : ((List.range n).map fun i => T - (ω ^ i) • (1 : Module.End k V)).prod = 0 := by
    have hev := congrArg (Polynomial.aeval T) hpoly_list
    rw [map_sub, map_pow, Polynomial.aeval_X, map_one, hT, sub_self, map_list_prod,
      List.map_map] at hev
    have hfun : (fun i => Polynomial.aeval T (Polynomial.X - Polynomial.C (ω ^ i))) =
        (fun i => T - (ω ^ i) • (1 : Module.End k V)) := by
      ext i v
      simp [Algebra.algebraMap_eq_smul_one, smul_pow]
    have hev' : ((List.range n).map fun i =>
        Polynomial.aeval T (Polynomial.X - Polynomial.C (ω ^ i))).prod = 0 := hev.symm
    rwa [hfun] at hev'
  have hlist : ∀ (l : List ℕ) (v : V), v ≠ 0 →
      ((l.map fun i => T - (ω ^ i) • (1 : Module.End k V)).prod) v = 0 →
      ∃ i ∈ l, ∃ w : V, w ≠ 0 ∧ (T - (ω ^ i) • (1 : Module.End k V)) w = 0 := by
    intro l
    induction l with
    | nil =>
      intro v hv h0
      simp only [List.map_nil, List.prod_nil, Module.End.one_apply] at h0
      exact absurd h0 hv
    | cons a t ih =>
      intro v hv h0
      simp only [List.map_cons, List.prod_cons, Module.End.mul_apply] at h0
      by_cases ht : ((t.map fun i => T - (ω ^ i) • (1 : Module.End k V)).prod) v = 0
      · obtain ⟨i, hi, w, hw, hTw⟩ := ih v hv ht
        exact ⟨i, List.mem_cons_of_mem a hi, w, hw, hTw⟩
      · exact ⟨a, List.mem_cons_self, _, ht, h0⟩
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  obtain ⟨i, hi, w, hw, hTw⟩ := hlist (List.range n) v₀ hv₀ (by rw [hlist_prod]; rfl)
  refine ⟨i, List.mem_range.mp hi, w, hw, ?_⟩
  have h1 : T w - (ω ^ i) • w = 0 := by
    simpa [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply] using hTw
  exact sub_eq_zero.mp h1

/-- Schur's lemma for finite abelian groups over a field containing a primitive `|A|`-th root of
unity: every irreducible representation of `A` is equivalent to a 1-dimensional character. -/
private lemma isIrreducible_of_comm_equiv_ofOneDim {k A V : Type*} [Field k]
    [Group A] [Finite A] [IsMulCommutative A] [AddCommGroup V] [Module k V]
    (ρ : Representation k A V) [IsIrreducible ρ]
    {ω : k} (hω : IsPrimitiveRoot ω (Nat.card A)) :
    ∃ μ : A →* kˣ, Nonempty (ρ.Equiv (ofOneDim k μ)) := by
  have hV_nt : Nontrivial V := by
    by_contra hnot
    have hsub : Subsingleton V := not_nontrivial_iff_subsingleton.mp hnot
    have htop_bot : (⊤ : Subrepresentation ρ) = ⊥ :=
      Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _)
    obtain ⟨S, T, hST⟩ := exists_pair_ne (Subrepresentation ρ)
    exact hST (by
      rcases eq_bot_or_eq_top S with rfl | rfl <;> rcases eq_bot_or_eq_top T with rfl | rfl <;>
        first | rfl | exact htop_bot | exact htop_bot.symm)
  have hcard_pos : 0 < Nat.card A := Nat.card_pos
  have hpowA : ∀ a : A, a ^ Nat.card A = 1 := by
    intro a
    have : Fintype A := Fintype.ofFinite A
    rw [Nat.card_eq_fintype_card]
    exact pow_card_eq_one
  have hscalar : ∀ a : A, ∃ c : kˣ, ∀ v : V, ρ a v = (c : k) • v := by
    intro a
    have hTa : (ρ a) ^ Nat.card A = 1 := by rw [← map_pow, hpowA a, map_one]
    obtain ⟨i, _, v₀, hv₀_ne, hv₀_eig⟩ := exists_eigenvector_of_pow_eq_one hcard_pos hω (ρ a) hTa
    let E : Subrepresentation ρ :=
      { toSubmodule := LinearMap.ker (ρ a - (ω ^ i) • (1 : Module.End k V))
        apply_mem_toSubmodule := fun b v hv => by
          rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
            sub_eq_zero] at hv ⊢
          have hcomm : a * b = b * a := IsMulCommutative.is_comm.comm a b
          calc ρ a (ρ b v) = ρ (a * b) v := by rw [map_mul, Module.End.mul_apply]
            _ = ρ (b * a) v := by rw [hcomm]
            _ = ρ b (ρ a v) := by rw [map_mul, Module.End.mul_apply]
            _ = ρ b ((ω ^ i) • v) := by rw [hv]
            _ = (ω ^ i) • (ρ b v) := map_smul (ρ b) _ _ }
    have hE_ne : E ≠ ⊥ := by
      intro hbot
      have hv₀_mem : v₀ ∈ E.toSubmodule := by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
          hv₀_eig, sub_self]
      have hsub : E.toSubmodule = ⊥ := congrArg Subrepresentation.toSubmodule hbot
      exact hv₀_ne ((Submodule.mem_bot k).mp (hsub ▸ hv₀_mem))
    have hE_top : E = ⊤ := (eq_bot_or_eq_top E).resolve_left hE_ne
    have hωi_ne : ω ^ i ≠ 0 := pow_ne_zero i (hω.ne_zero hcard_pos.ne')
    refine ⟨Units.mk0 (ω ^ i) hωi_ne, fun v => ?_⟩
    have hv_mem : v ∈ E.toSubmodule := by
      rw [congrArg Subrepresentation.toSubmodule hE_top]
      trivial
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
      sub_eq_zero] at hv_mem
    exact hv_mem
  choose μFun hμFun using hscalar
  obtain ⟨v₀, hv₀_ne⟩ := exists_ne (0 : V)
  let μ : A →* kˣ :=
    { toFun := μFun
      map_one' := by
        apply Units.ext
        have h1 : (μFun 1 : k) • v₀ = (1 : k) • v₀ := by
          rw [← hμFun 1 v₀, map_one, Module.End.one_apply, one_smul]
        exact smul_left_injective k hv₀_ne h1
      map_mul' := fun a b => by
        apply Units.ext
        have h1 : (μFun (a * b) : k) • v₀ = ((μFun a : k) * (μFun b : k)) • v₀ := by
          rw [← hμFun (a * b) v₀, map_mul, Module.End.mul_apply, hμFun b v₀, map_smul,
            hμFun a v₀, smul_smul, mul_comm]
        exact smul_left_injective k hv₀_ne h1 }
  let L : Subrepresentation ρ :=
    { toSubmodule := Submodule.span k {v₀}
      apply_mem_toSubmodule := fun a v hv => by
        rw [Submodule.mem_span_singleton] at hv ⊢
        obtain ⟨c, rfl⟩ := hv
        refine ⟨c * (μ a : k), ?_⟩
        rw [map_smul, hμFun a v₀, smul_smul]; rfl }
  have hL_ne : L ≠ ⊥ := by
    intro hbot
    have hv₀_mem : v₀ ∈ L.toSubmodule := Submodule.subset_span rfl
    have hsub : L.toSubmodule = ⊥ := congrArg Subrepresentation.toSubmodule hbot
    exact hv₀_ne ((Submodule.mem_bot k).mp (hsub ▸ hv₀_mem))
  have hL_top : L = ⊤ := (eq_bot_or_eq_top L).resolve_left hL_ne
  let f : k →ₗ[k] V := LinearMap.toSpanSingleton k V v₀
  have hf_bij : Function.Bijective f := by
    constructor
    · intro c₁ c₂ h
      exact smul_left_injective k hv₀_ne h
    · intro v
      have hv_mem : v ∈ L.toSubmodule := by
        rw [congrArg Subrepresentation.toSubmodule hL_top]
        trivial
      exact Submodule.mem_span_singleton.mp hv_mem
  refine ⟨μ, ⟨(Representation.Equiv.mk (LinearEquiv.ofBijective f hf_bij) fun a => ?_).symm⟩⟩
  apply LinearMap.ext; intro c
  change ((μ a : k) * c) • v₀ = ρ a (c • v₀)
  rw [map_smul, hμFun a v₀, smul_smul, mul_comm]; rfl

/-- Every non-abelian nilpotent group contains a normal abelian subgroup not contained in its
center. -/
private lemma exists_normal_abelian_not_le_center {H : Type*} [Group H] [Group.IsNilpotent H]
    (hnc : ¬ ∀ a b : H, a * b = b * a) :
    ∃ A : Subgroup H, A.Normal ∧ IsMulCommutative A ∧ ¬ A ≤ Subgroup.center H := by
  let Z : Subgroup H := Subgroup.center H
  have hZ_ne_top : Z ≠ ⊤ := by
    intro htop
    apply hnc
    intro a b
    have ha : a ∈ Z := htop ▸ Subgroup.mem_top a
    exact (Subgroup.mem_center_iff.mp ha b).symm
  have hQ_nt : Nontrivial (H ⧸ Z) := by
    have hex : ∃ x : H, x ∉ Z := by
      by_contra hall
      push Not at hall
      exact hZ_ne_top (eq_top_iff.mpr fun x _ => hall x)
    obtain ⟨x, hx⟩ := hex
    refine ⟨⟨QuotientGroup.mk x, 1, fun h => hx ?_⟩⟩
    exact (QuotientGroup.eq_one_iff x).mp h
  have hQZ_ne : Subgroup.center (H ⧸ Z) ≠ ⊥ := Group.IsNilpotent.center_ne_bot (H ⧸ Z)
  have hex_q : ∃ q₀ : H ⧸ Z, q₀ ∈ Subgroup.center (H ⧸ Z) ∧ q₀ ≠ 1 := by
    by_contra hall
    push Not at hall
    apply hQZ_ne
    rw [eq_bot_iff]
    intro q hq
    exact Subgroup.mem_bot.mpr (hall q hq)
  obtain ⟨q₀, hq₀_mem, hq₀_ne1⟩ := hex_q
  obtain ⟨x, hx_eq⟩ := QuotientGroup.mk_surjective q₀
  have hx_notZ : x ∉ Z := fun hxZ => hq₀_ne1 (hx_eq ▸ (QuotientGroup.eq_one_iff x).mpr hxZ)
  let Cz : Subgroup (H ⧸ Z) := Subgroup.zpowers q₀
  have hCz_norm : Cz.Normal :=
    ⟨fun a ha q => by
      obtain ⟨r, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
      have hcomm : q * q₀ ^ r = q₀ ^ r * q :=
        (Commute.zpow_right (Subgroup.mem_center_iff.mp hq₀_mem q) r).eq
      have : q * q₀ ^ r * q⁻¹ = q₀ ^ r := by rw [hcomm]; group
      rw [this]; exact Subgroup.mem_zpowers_iff.mpr ⟨r, rfl⟩⟩
  let A : Subgroup H := Cz.comap (QuotientGroup.mk' Z)
  refine ⟨A, hCz_norm.comap (QuotientGroup.mk' Z), ?_, ?_⟩
  · refine ⟨⟨fun a b => ?_⟩⟩
    obtain ⟨r₁, hr₁⟩ := Subgroup.mem_zpowers_iff.mp a.2
    obtain ⟨r₂, hr₂⟩ := Subgroup.mem_zpowers_iff.mp b.2
    have hq1 : QuotientGroup.mk (s := Z) (x ^ r₁) = QuotientGroup.mk a.1 := by
      rw [QuotientGroup.mk_zpow, hx_eq, hr₁]; rfl
    have hq2 : QuotientGroup.mk (s := Z) (x ^ r₂) = QuotientGroup.mk b.1 := by
      rw [QuotientGroup.mk_zpow, hx_eq, hr₂]; rfl
    have hz1 : (x ^ r₁)⁻¹ * a.1 ∈ Z := QuotientGroup.eq.mp hq1
    have hz2 : (x ^ r₂)⁻¹ * b.1 ∈ Z := QuotientGroup.eq.mp hq2
    let z₁ : H := (x ^ r₁)⁻¹ * a.1
    let z₂ : H := (x ^ r₂)⁻¹ * b.1
    have ha_eq : a.1 = x ^ r₁ * z₁ := by simp [z₁]
    have hb_eq : b.1 = x ^ r₂ * z₂ := by simp [z₂]
    apply Subtype.ext
    change a.1 * b.1 = b.1 * a.1
    rw [ha_eq, hb_eq]
    have hc1 : ∀ g : H, g * z₁ = z₁ * g := Subgroup.mem_center_iff.mp hz1
    have hc2 : ∀ g : H, g * z₂ = z₂ * g := Subgroup.mem_center_iff.mp hz2
    have hcx : x ^ r₁ * x ^ r₂ = x ^ r₂ * x ^ r₁ := by
      rw [← zpow_add, add_comm, zpow_add]
    calc (x ^ r₁ * z₁) * (x ^ r₂ * z₂) = x ^ r₁ * (z₁ * x ^ r₂) * z₂ := by group
      _ = x ^ r₁ * (x ^ r₂ * z₁) * z₂ := by rw [← hc1 (x ^ r₂)]
      _ = (x ^ r₁ * x ^ r₂) * (z₁ * z₂) := by group
      _ = (x ^ r₂ * x ^ r₁) * (z₂ * z₁) := by rw [hcx, hc1 z₂]
      _ = x ^ r₂ * (x ^ r₁ * z₂) * z₁ := by group
      _ = x ^ r₂ * (z₂ * x ^ r₁) * z₁ := by rw [hc2 (x ^ r₁)]
      _ = (x ^ r₂ * z₂) * (x ^ r₁ * z₁) := by group
  · intro hle
    have hxA : x ∈ A := by
      change QuotientGroup.mk x ∈ Cz
      rw [hx_eq]
      exact Subgroup.mem_zpowers q₀
    exact hx_notZ (hle hxA)

/-- Character eigenspace `E_ψ = { v ∈ V | ∀ a : A, ρA a v = ψ(a) • v }`. -/
private def charEigenspace {k A V : Type*} [Field k] [Group A] [AddCommGroup V] [Module k V]
    (ρA : Representation k A V) (ψ : A →* kˣ) : Submodule k V where
  carrier := { v : V | ∀ a : A, ρA a v = (ψ a : k) • v }
  add_mem' {u v} hu hv a := by rw [map_add, hu a, hv a, smul_add]
  zero_mem' a := by rw [map_zero, smul_zero]
  smul_mem' c {v} hv a := by rw [map_smul, hv a, smul_comm]

/-- Eigenspaces for pairwise distinct 1-dimensional characters of `A` are linearly independent:
a finite sum of eigenvectors for distinct characters vanishes only if every summand vanishes. -/
private lemma charEigenspace_sum_eq_zero {k A V ι : Type*} [Field k] [Group A]
    [AddCommGroup V] [Module k V] (ρA : Representation k A V)
    (ψ : ι → (A →* kˣ)) (hψ_inj : Function.Injective ψ)
    (s : Finset ι) (f : ι → V) (hf_mem : ∀ i ∈ s, f i ∈ charEigenspace ρA (ψ i))
    (hf_sum : (∑ i ∈ s, f i) = 0) : ∀ i ∈ s, f i = 0 := by
  classical
  suffices ∀ (n : ℕ) (s : Finset ι), s.card = n →
      ∀ (f : ι → V), (∀ i ∈ s, f i ∈ charEigenspace ρA (ψ i)) →
      (∑ i ∈ s, f i) = 0 → ∀ i ∈ s, f i = 0 from
    this s.card s rfl f hf_mem hf_sum
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s hs f hf_mem hf_sum
    by_cases h0 : n = 0
    · subst h0
      have : s = ∅ := Finset.card_eq_zero.mp hs
      subst this; simp
    · by_cases h1 : n = 1
      · subst h1
        obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp hs
        intro i hi
        rw [Finset.mem_singleton] at hi
        subst hi
        simpa using hf_sum
      · intro i hi
        obtain ⟨j, hj, hji⟩ : ∃ j ∈ s, j ≠ i := by
          obtain ⟨j, hj⟩ := Finset.exists_mem_ne (by omega : 1 < s.card) i
          exact ⟨j, hj.1, hj.2⟩
        have hψ_ne : ψ i ≠ ψ j := fun h => hji (hψ_inj h).symm
        have hex_a : ∃ a : A, (ψ i a : k) ≠ (ψ j a : k) := by
          by_contra hall
          push Not at hall
          apply hψ_ne
          ext a; exact hall a
        obtain ⟨a, ha⟩ := hex_a
        let s' : Finset ι := s.erase j
        let f' : ι → V := fun r => ((ψ r a : k) - (ψ j a : k)) • f r
        have hf'_mem : ∀ r ∈ s', f' r ∈ charEigenspace ρA (ψ r) := fun r hr =>
          (charEigenspace ρA (ψ r)).smul_mem _ (hf_mem r (Finset.mem_of_mem_erase hr))
        have hf'_sum : (∑ r ∈ s', f' r) = 0 := by
          have hact : (∑ r ∈ s, ρA a (f r)) = 0 := by
            rw [← map_sum, hf_sum, map_zero]
          have hsub : (∑ r ∈ s, (ρA a (f r) - (ψ j a : k) • f r)) = 0 := by
            rw [Finset.sum_sub_distrib, hact, ← Finset.smul_sum, hf_sum, smul_zero, sub_zero]
          have hterm : ∀ r ∈ s, ρA a (f r) - (ψ j a : k) • f r = f' r := fun r hr => by
            rw [hf_mem r hr a, ← sub_smul]
          rw [Finset.sum_congr rfl hterm] at hsub
          rw [← Finset.add_sum_erase s f' hj] at hsub
          have hfj : f' j = 0 := by simp [f']
          rwa [hfj, zero_add] at hsub
        have hs'_lt : s'.card < n := by
          rw [← hs]
          exact Finset.card_erase_lt_of_mem hj
        have hfi' := ih s'.card hs'_lt s' rfl f' hf'_mem hf'_sum i
          (Finset.mem_erase.mpr ⟨hji.symm, hi⟩)
        exact (smul_eq_zero.mp hfi').resolve_left (sub_ne_zero.mpr ha)

/-- Universe-fixed strong induction for Blichfeldt's monomial theorem over finite nilpotent groups. -/
private lemma nilpotent_simple_is_induced_oneDim_aux.{u, v, w}
    {k : Type u} [Field k] (n : ℕ) :
    ∀ (H' : Type v) [Group H'] [Finite H'] [Group.IsNilpotent H'],
      Nat.card H' = n →
      ∀ (V : Type w) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
        (ρ : Representation k H' V) [IsIrreducible ρ]
        {ω : k} (_ : IsPrimitiveRoot ω (Nat.card H')),
        ∃ (J : Subgroup H') (μ : J →* kˣ), Nonempty (ρ.Equiv (indFun J (ofOneDim k μ))) := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro H' _ _ _ hcard V _ _ _ ρ _ ω hω
    -- Helper: given a divisor `d ∣ Nat.card H'`, construct a primitive `d`-th root of unity.
    have mkPrim : ∀ {d : ℕ}, d ∣ Nat.card H' → 0 < d →
        ∃ η : k, IsPrimitiveRoot η d := fun {d} hdvd hdpos => by
      let m := Nat.card H' / d
      have hm_mul : m * d = Nat.card H' := Nat.div_mul_cancel hdvd
      have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 => by
        rw [h0, zero_mul] at hm_mul; exact (Nat.card_pos (α := H')).ne' hm_mul.symm
      refine ⟨ω ^ m, ⟨by rw [← pow_mul, hm_mul, hω.pow_eq_one], fun l hl => ?_⟩⟩
      rw [← pow_mul] at hl
      exact (Nat.mul_dvd_mul_iff_left hm_pos).mp (hm_mul ▸ hω.dvd_of_pow_eq_one (m * l) hl)
    by_cases hcomm : ∀ a b : H', a * b = b * a
    · -- Case 1: H' is abelian → Schur's lemma gives 1D character; induce from ⊤.
      have : IsMulCommutative H' := ⟨⟨hcomm⟩⟩
      obtain ⟨μ, ⟨e⟩⟩ := isIrreducible_of_comm_equiv_ofOneDim ρ hω
      let μT : (⊤ : Subgroup H') →* kˣ := μ.comp (⊤ : Subgroup H').subtype
      let eTop : (ofOneDim k μ).Equiv (indFun (⊤ : Subgroup H') (ofOneDim k μT)) :=
        Representation.Equiv.mk
          { toFun := fun c =>
              ⟨fun g => (μ g⁻¹ : k) * c, fun g h => by
                change (μ (g * h.1)⁻¹ : k) * c = (μ h.1⁻¹ : k) * ((μ g⁻¹ : k) * c)
                rw [mul_inv_rev, map_mul, Units.val_mul, mul_assoc]⟩
            invFun := fun f => f.1 1
            map_add' := fun c₁ c₂ => by ext g; exact mul_add _ _ _
            map_smul' := fun r c => by ext g; change _ = r * _; ring
            left_inv := fun c => by simp
            right_inv := fun f => by
              ext g
              have h1 := f.2 1 ⟨g, Subgroup.mem_top g⟩
              change f.1 (1 * g) = (μ g⁻¹ : k) * f.1 1 at h1
              simpa [one_mul] using h1.symm }
          fun g₀ => by
            apply LinearMap.ext; intro c; ext g
            change (μ g⁻¹ : k) * ((μ g₀ : k) * c) = (μ (g₀⁻¹ * g)⁻¹ : k) * c
            rw [mul_inv_rev, inv_inv, map_mul, Units.val_mul, mul_assoc]
      exact ⟨⊤, μT, ⟨e.trans eTop⟩⟩
    · by_cases hker : MonoidHom.ker ρ ≠ ⊥
      · -- Case 2: ρ is not faithful → pass to H' ⧸ ker ρ and inflate back.
        let K : Subgroup H' := MonoidHom.ker ρ
        have : K.Normal := MonoidHom.normal_ker ρ
        let ρQ : Representation k (H' ⧸ K) V :=
          QuotientGroup.lift K ρ fun x hx => hx
        have hρQ_irr : IsIrreducible ρQ := by
          have : Nontrivial (Subrepresentation ρQ) := by
            obtain ⟨S, T, hST⟩ := exists_pair_ne (Subrepresentation ρ)
            refine ⟨⟨{ toSubmodule := S.toSubmodule
                       apply_mem_toSubmodule := fun q v hv => by
                         obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
                         exact S.apply_mem_toSubmodule g hv },
                     { toSubmodule := T.toSubmodule
                       apply_mem_toSubmodule := fun q v hv => by
                         obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
                         exact T.apply_mem_toSubmodule g hv },
                     fun h => by
                       have hsub : S.toSubmodule = T.toSubmodule :=
                         congrArg (fun X : Subrepresentation ρQ => X.toSubmodule) h
                       exact hST (Subrepresentation.toSubmodule_injective hsub)⟩⟩
          refine ⟨fun S => ?_⟩
          let S' : Subrepresentation ρ :=
            { toSubmodule := S.toSubmodule
              apply_mem_toSubmodule := fun g v hv => S.apply_mem_toSubmodule (QuotientGroup.mk g) hv }
          rcases eq_bot_or_eq_top S' with hbot | htop
          · left
            have hsub : S.toSubmodule = ⊥ := congrArg Subrepresentation.toSubmodule hbot
            exact Subrepresentation.toSubmodule_injective hsub
          · right
            have hsub : S.toSubmodule = ⊤ := congrArg Subrepresentation.toSubmodule htop
            exact Subrepresentation.toSubmodule_injective hsub
        have hK_gt1 : 1 < Nat.card K := by
          have hex : ∃ x : H', x ∈ K ∧ x ≠ 1 := by
            by_contra hall; push Not at hall
            exact hker (eq_bot_iff.mpr fun x hx => Subgroup.mem_bot.mpr (hall x hx))
          obtain ⟨x, hxK, hx1⟩ := hex
          have : Nontrivial K := ⟨⟨⟨x, hxK⟩, 1, fun h => hx1 (congrArg Subtype.val h)⟩⟩
          exact Finite.one_lt_card
        have hmul := Subgroup.card_mul_index K
        rw [Subgroup.index_eq_card] at hmul
        have hQ_lt : Nat.card (H' ⧸ K) < n := by
          rw [← hcard]; have hpos : 0 < Nat.card (H' ⧸ K) := Nat.card_pos; nlinarith
        have hQ_dvd : Nat.card (H' ⧸ K) ∣ Nat.card H' := ⟨Nat.card K, by linarith⟩
        obtain ⟨ωQ, hωQ⟩ := mkPrim hQ_dvd Nat.card_pos
        obtain ⟨J', μ', ⟨e'⟩⟩ := ih (Nat.card (H' ⧸ K)) hQ_lt (H' ⧸ K) rfl V ρQ hωQ
        let π := QuotientGroup.mk' K
        have hcomp : ρQ.comp π = ρ := by ext g v; rfl
        let e1 : ρ.Equiv ((indFun J' (ofOneDim k μ')).comp π) :=
          Representation.Equiv.mk e'.toLinearEquiv fun g => by
            have := e'.toIntertwiningMap.isIntertwining' (π g)
            simpa [ρQ, π] using this
        let e2 := indFunInflateEquiv π QuotientGroup.mk_surjective J' (ofOneDim k μ')
        refine ⟨J'.comap π, μ'.comp (comapRestrictHom π J'), ⟨e1.trans e2⟩⟩
      · -- Case 3: H' non-abelian and ρ faithful → Clifford induction from stabilizer T < H'.
        push Not at hker
        obtain ⟨A, hAnorm, hAcomm, hAnotZ⟩ := exists_normal_abelian_not_le_center hcomm
        have hV_nt : Nontrivial V := by
          by_contra hnot
          have hsub : Subsingleton V := not_nontrivial_iff_subsingleton.mp hnot
          have htop_bot : (⊤ : Subrepresentation ρ) = ⊥ :=
            Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _)
          obtain ⟨S, T, hST⟩ := exists_pair_ne (Subrepresentation ρ)
          exact hST (by
            rcases eq_bot_or_eq_top S with rfl | rfl <;> rcases eq_bot_or_eq_top T with rfl | rfl <;>
              first | rfl | exact htop_bot | exact htop_bot.symm)
        let ρA : Representation k A V := ρ.comp A.subtype
        -- Find a minimal nonzero A-subrepresentation W₀ of V.
        have hex_W0 : ∃ W₀ : Subrepresentation ρA, W₀ ≠ ⊥ ∧ ∀ U < W₀, U = ⊥ := by
          have hne_set : { d : ℕ | ∃ W : Subrepresentation ρA, W ≠ ⊥ ∧
              Module.finrank k W.toSubmodule = d }.Nonempty := by
            refine ⟨Module.finrank k V, ⊤, ?_, finrank_top k V⟩
            intro htop
            have htop' : (⊤ : Submodule k V) = ⊥ := congrArg Subrepresentation.toSubmodule htop
            have h0 : Module.finrank k V = 0 := by
              rw [← finrank_top k V, htop', finrank_bot]
            exact (Module.finrank_pos (R := k) (M := V)).ne' h0
          let d₀ := Nat.find hne_set
          obtain ⟨W₀, hW₀_ne, hW₀_dim⟩ := Nat.find_spec hne_set
          refine ⟨W₀, hW₀_ne, fun U hU => ?_⟩
          by_contra hUne
          have hUlt : Module.finrank k U.toSubmodule < Nat.find hne_set := by
            rw [← hW₀_dim]
            exact Submodule.finrank_lt_finrank_of_lt
              (lt_of_le_of_ne hU.le fun heq => hU.ne (Subrepresentation.toSubmodule_injective heq))
          exact Nat.find_min hne_set hUlt ⟨U, hUne, rfl⟩
        obtain ⟨W₀, hW₀_ne, hW₀_min⟩ := hex_W0
        have hW₀_nt : Nontrivial (Subrepresentation W₀.toRepresentation) := by
          refine ⟨⟨⊥, ⊤, fun h => hW₀_ne ?_⟩⟩
          have htop : (⊤ : Submodule k W₀.toSubmodule) = ⊥ :=
            congrArg Subrepresentation.toSubmodule h.symm
          have hfin0 : Module.finrank k W₀.toSubmodule = 0 := by
            rw [← finrank_top, htop, finrank_bot]
          exact Subrepresentation.toSubmodule_injective (Submodule.finrank_eq_zero.mp hfin0)
        have : IsIrreducible W₀.toRepresentation := by
          refine ⟨fun U => ?_⟩
          let U' : Subrepresentation ρA :=
            { toSubmodule := U.toSubmodule.map W₀.toSubmodule.subtype
              apply_mem_toSubmodule := fun a v hv => by
                rcases hv with ⟨u, hu, rfl⟩
                exact ⟨W₀.toRepresentation a u, U.apply_mem_toSubmodule a hu, rfl⟩ }
          have hU'le : U' ≤ W₀ := fun v hv => by rcases hv with ⟨u, _, rfl⟩; exact u.2
          rcases eq_or_lt_of_le hU'le with heq | hlt
          · right
            apply Subrepresentation.toSubmodule_injective
            change U.toSubmodule = ⊤
            rw [eq_top_iff]
            intro u _
            have hu : u.1 ∈ U'.toSubmodule := by rw [heq]; exact u.2
            rcases hu with ⟨w, hw, hwu⟩
            exact (Subtype.ext hwu) ▸ hw
          · left
            have hU'bot := hW₀_min U' hlt
            apply Subrepresentation.toSubmodule_injective
            change U.toSubmodule = ⊥
            rw [eq_bot_iff]
            intro u hu
            have hU'sub : U'.toSubmodule = ⊥ := congrArg Subrepresentation.toSubmodule hU'bot
            have hu' : u.1 ∈ (⊥ : Submodule k V) := hU'sub ▸ ⟨u, hu, rfl⟩
            exact (Submodule.mem_bot k).mpr (Subtype.ext ((Submodule.mem_bot k).mp hu'))
        obtain ⟨ωA, hωA⟩ := mkPrim (Subgroup.card_subgroup_dvd_card A) Nat.card_pos
        obtain ⟨χ₀, ⟨eW₀⟩⟩ := isIrreducible_of_comm_equiv_ofOneDim W₀.toRepresentation hωA
        let v₀ : V := (eW₀.symm 1).1
        have hv₀_ne : v₀ ≠ 0 := by
          intro h0
          have : eW₀.symm (1 : k) = 0 := Subtype.ext h0
          have h1 : (1 : k) = 0 := by
            have := congrArg eW₀ this
            simp at this
          exact one_ne_zero h1
        have hv₀_mem : v₀ ∈ charEigenspace ρA χ₀ := by
          intro a
          have h1 := congrArg (fun l => l (1 : k)) (eW₀.symm.toIntertwiningMap.isIntertwining' a)
          have h2 := congrArg Subtype.val h1
          change (eW₀.symm ((χ₀ a : k) * 1)).1 = ρ a.1 v₀ at h2
          rw [mul_one, show (χ₀ a : k) = (χ₀ a : k) • (1 : k) from by simp, map_smul] at h2
          exact h2.symm
        -- Define conjugate characters `conjChar g χ` and inertia subgroup `T`.
        let conjChar : H' → (A →* kˣ) → (A →* kˣ) := fun g ψ =>
          { toFun := fun a => ψ ⟨g⁻¹ * a.1 * g, by
              have := Subgroup.Normal.conj_mem' hAnorm a.1 a.2 g
              simpa using this⟩
            map_one' := by
              have : (⟨g⁻¹ * (1 : A).1 * g, by
                have := Subgroup.Normal.conj_mem' hAnorm (1 : A).1 (1 : A).2 g
                simp⟩ : A) = 1 := by ext; simp
              rw [this, map_one]
            map_mul' := fun a b => by
              have : (⟨g⁻¹ * (a * b).1 * g, by
                have := Subgroup.Normal.conj_mem' hAnorm (a * b).1 (a * b).2 g
                simpa using this⟩ : A) =
                  ⟨g⁻¹ * a.1 * g, by
                    have := Subgroup.Normal.conj_mem' hAnorm a.1 a.2 g; simpa using this⟩ *
                  ⟨g⁻¹ * b.1 * g, by
                    have := Subgroup.Normal.conj_mem' hAnorm b.1 b.2 g; simpa using this⟩ := by
                ext; change g⁻¹ * (a.1 * b.1) * g = (g⁻¹ * a.1 * g) * (g⁻¹ * b.1 * g); group
              rw [this, map_mul] }
        have hconj_one : ∀ ψ, conjChar 1 ψ = ψ := fun ψ => by
          ext a; simp [conjChar]
        have hconj_mul : ∀ g₁ g₂ ψ, conjChar (g₁ * g₂) ψ = conjChar g₁ (conjChar g₂ ψ) :=
          fun g₁ g₂ ψ => by
            ext a
            change (ψ ⟨(g₁ * g₂)⁻¹ * a.1 * (g₁ * g₂), _⟩ : k) =
              (ψ ⟨g₂⁻¹ * (g₁⁻¹ * a.1 * g₁) * g₂, _⟩ : k)
            congr 2; ext; group
        have hact_eig : ∀ (g : H') (ψ : A →* kˣ) {v : V},
            v ∈ charEigenspace ρA ψ → ρ g v ∈ charEigenspace ρA (conjChar g ψ) := by
          intro g ψ v hv a
          have hmem : g⁻¹ * a.1 * g ∈ A := by
            have := Subgroup.Normal.conj_mem' hAnorm a.1 a.2 g; simpa using this
          have hgrp : a.1 * g = g * (g⁻¹ * a.1 * g) := by group
          change ρ a.1 (ρ g v) = (ψ ⟨g⁻¹ * a.1 * g, hmem⟩ : k) • (ρ g v)
          calc ρ a.1 (ρ g v) = ρ (a.1 * g) v := by rw [map_mul, Module.End.mul_apply]
            _ = ρ (g * (g⁻¹ * a.1 * g)) v := by rw [hgrp]
            _ = ρ g (ρ (g⁻¹ * a.1 * g) v) := by rw [map_mul, Module.End.mul_apply]
            _ = ρ g ((ψ ⟨g⁻¹ * a.1 * g, hmem⟩ : k) • v) := by
                rw [show ρ (g⁻¹ * a.1 * g) v = ρA ⟨g⁻¹ * a.1 * g, hmem⟩ v from rfl, hv]
            _ = (ψ ⟨g⁻¹ * a.1 * g, hmem⟩ : k) • (ρ g v) := map_smul (ρ g) _ _
        let T : Subgroup H' :=
          { carrier := { g : H' | conjChar g χ₀ = χ₀ }
            mul_mem' := fun {g₁ g₂} h₁ h₂ => by
              change conjChar (g₁ * g₂) χ₀ = χ₀
              rw [hconj_mul, h₂, h₁]
            one_mem' := hconj_one χ₀
            inv_mem' := fun {g} hg => by
              change conjChar g⁻¹ χ₀ = χ₀
              have h1 := hconj_mul g⁻¹ g χ₀
              rw [inv_mul_cancel, hconj_one, hg] at h1
              exact h1.symm }
        have hT_ne_top : T ≠ ⊤ := by
          intro htop
          let E₀ : Subrepresentation ρ :=
            { toSubmodule := charEigenspace ρA χ₀
              apply_mem_toSubmodule := fun g v hv => by
                have hg : g ∈ T := htop ▸ Subgroup.mem_top g
                have hmem := hact_eig g χ₀ hv
                rwa [hg] at hmem }
          have hE₀_ne : E₀ ≠ ⊥ := by
            intro hbot
            have hsub : E₀.toSubmodule = ⊥ := congrArg Subrepresentation.toSubmodule hbot
            exact hv₀_ne ((Submodule.mem_bot k).mp (hsub ▸ hv₀_mem))
          have hE₀_top : E₀ = ⊤ := (eq_bot_or_eq_top E₀).resolve_left hE₀_ne
          apply hAnotZ
          intro a ha
          rw [Subgroup.mem_center_iff]
          intro h
          have hinj : Function.Injective ρ := fun g₁ g₂ heq => by
            have h1 : g₁⁻¹ * g₂ ∈ MonoidHom.ker ρ := by
              change ρ (g₁⁻¹ * g₂) = 1
              rw [map_mul, ← heq, ← map_mul, inv_mul_cancel, map_one]
            rw [hker, Subgroup.mem_bot] at h1
            exact inv_mul_eq_one.mp h1
          apply hinj
          apply LinearMap.ext; intro v
          have hv_mem : v ∈ charEigenspace ρA χ₀ := by
            rw [show charEigenspace ρA χ₀ = E₀.toSubmodule from rfl,
              congrArg Subrepresentation.toSubmodule hE₀_top]
            trivial
          have hhv_mem : ρ h v ∈ charEigenspace ρA χ₀ := by
            rw [show charEigenspace ρA χ₀ = E₀.toSubmodule from rfl,
              congrArg Subrepresentation.toSubmodule hE₀_top]
            trivial
          calc ρ (h * a) v = ρ h (ρ a v) := by rw [map_mul, Module.End.mul_apply]
            _ = ρ h ((χ₀ ⟨a, ha⟩ : k) • v) := by rw [show ρ a v = ρA ⟨a, ha⟩ v from rfl, hv_mem]
            _ = (χ₀ ⟨a, ha⟩ : k) • ρ h v := map_smul (ρ h) _ _
            _ = ρ a (ρ h v) := (hhv_mem ⟨a, ha⟩).symm
            _ = ρ (a * h) v := by rw [map_mul, Module.End.mul_apply]
        have hT_lt : Nat.card T < n := by
          rw [← hcard]
          have hmul := Subgroup.card_mul_index T
          have hidx_pos : 0 < T.index := by rw [Subgroup.index_eq_card]; exact Nat.card_pos
          have hidx_gt1 : 1 < T.index := by
            by_contra hle
            have hidx1 : T.index = 1 := le_antisymm (not_lt.mp hle) hidx_pos
            exact hT_ne_top (Subgroup.index_eq_one.mp hidx1)
          have hpos : 0 < Nat.card T := Nat.card_pos
          nlinarith
        -- Define the T-representation `ρT` on `E χ₀`.
        let ρT : Representation k T (charEigenspace ρA χ₀) :=
          { toFun := fun t =>
              { toFun := fun v => ⟨ρ t.1 v.1, by
                  have h1 := hact_eig t.1 χ₀ v.2
                  rwa [show conjChar t.1 χ₀ = χ₀ from t.2] at h1⟩
                map_add' := fun _ _ => by ext; exact map_add (ρ t.1) _ _
                map_smul' := fun c _ => by ext; exact map_smul (ρ t.1) c _ }
            map_one' := by ext v; simp
            map_mul' := fun t₁ t₂ => by ext v; simp [map_mul] }
        -- Construct the Clifford isomorphism `Φ : IndFun T ρT → V`.
        have : Fintype (H' ⧸ T) := Fintype.ofFinite (H' ⧸ T)
        let ψQ : (H' ⧸ T) → (A →* kˣ) := fun q => conjChar (Quotient.out q) χ₀
        have hψQ_inj : Function.Injective ψQ := by
          intro q₁ q₂ heq
          have hmem : (Quotient.out q₁)⁻¹ * Quotient.out q₂ ∈ T := by
            change conjChar ((Quotient.out q₁)⁻¹ * Quotient.out q₂) χ₀ = χ₀
            rw [hconj_mul]
            change conjChar (Quotient.out q₁)⁻¹ (ψQ q₂) = χ₀
            rw [← heq]
            change conjChar (Quotient.out q₁)⁻¹ (conjChar (Quotient.out q₁) χ₀) = χ₀
            rw [← hconj_mul, inv_mul_cancel, hconj_one]
          rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂, QuotientGroup.eq]
          exact hmem
        have hψQ_mk : ∀ g : H', conjChar g χ₀ = ψQ (QuotientGroup.mk g) := by
          intro g
          have hmem : (Quotient.out (QuotientGroup.mk (s := T) g))⁻¹ * g ∈ T := by
            rw [← QuotientGroup.eq]; exact Quotient.out_eq (QuotientGroup.mk (s := T) g)
          have h1 : g = Quotient.out (QuotientGroup.mk (s := T) g) *
              ((Quotient.out (QuotientGroup.mk (s := T) g))⁻¹ * g) := by group
          conv_lhs => rw [h1]
          rw [hconj_mul, show conjChar _ χ₀ = χ₀ from hmem]
        have hsup_top : (⨆ q : H' ⧸ T, charEigenspace ρA (ψQ q)) = ⊤ := by
          let Ssum : Subrepresentation ρ :=
            { toSubmodule := ⨆ q : H' ⧸ T, charEigenspace ρA (ψQ q)
              apply_mem_toSubmodule := fun g v hv => by
                have hle : (⨆ q : H' ⧸ T, charEigenspace ρA (ψQ q)).map (ρ g) ≤
                    ⨆ q : H' ⧸ T, charEigenspace ρA (ψQ q) := by
                  rw [Submodule.map_iSup, iSup_le_iff]
                  intro q
                  refine le_trans ?_ (le_iSup (fun q' : H' ⧸ T => charEigenspace ρA (ψQ q'))
                    (QuotientGroup.mk (g * Quotient.out q)))
                  rintro _ ⟨u, hu, rfl⟩
                  have h1 := hact_eig g (ψQ q) hu
                  rwa [← hconj_mul, hψQ_mk] at h1
                exact hle ⟨v, hv, rfl⟩ }
          have hSsum_ne : Ssum ≠ ⊥ := by
            intro hbot
            have hv₀_in : v₀ ∈ Ssum.toSubmodule := by
              have hle := le_iSup (fun q : H' ⧸ T => charEigenspace ρA (ψQ q))
                (QuotientGroup.mk (s := T) 1)
              have hψ1 : ψQ (QuotientGroup.mk (s := T) 1) = χ₀ := by
                rw [← hψQ_mk 1, hconj_one]
              exact hle (hψ1.symm ▸ hv₀_mem)
            have hsub : Ssum.toSubmodule = ⊥ := congrArg Subrepresentation.toSubmodule hbot
            exact hv₀_ne ((Submodule.mem_bot k).mp (hsub ▸ hv₀_in))
          exact congrArg Subrepresentation.toSubmodule
            ((eq_bot_or_eq_top Ssum).resolve_left hSsum_ne)
        let Φ : IndFun T ρT →ₗ[k] V :=
          { toFun := fun f => ∑ q : H' ⧸ T, ρ (Quotient.out q) (f.1 (Quotient.out q)).1
            map_add' := fun f₁ f₂ => by simp [map_add, Finset.sum_add_distrib]
            map_smul' := fun c f => by simp [map_smul, Finset.smul_sum] }
        have hΦ_coset : ∀ (f : IndFun T ρT) (g : H'),
            ρ g (f.1 g).1 =
              ρ (Quotient.out (QuotientGroup.mk (s := T) g))
                (f.1 (Quotient.out (QuotientGroup.mk (s := T) g))).1 := by
          intro f g
          let q : H' ⧸ T := QuotientGroup.mk g
          have hmem : (Quotient.out q)⁻¹ * g ∈ T := by
            rw [← QuotientGroup.eq]; exact Quotient.out_eq q
          let t : T := ⟨(Quotient.out q)⁻¹ * g, hmem⟩
          have hg : g = Quotient.out q * t.1 := by simp [t]
          have hf := f.2 (Quotient.out q) t
          have hfval := congrArg Subtype.val hf
          change (f.1 (Quotient.out q * t.1)).1 = ρ t.1⁻¹ (f.1 (Quotient.out q)).1 at hfval
          conv_lhs => rw [hg, hfval]
          rw [← Module.End.mul_apply, ← map_mul, mul_assoc, mul_inv_cancel, mul_one]
        have hΦ_inter : ∀ g₀ : H', Φ.comp (indFun T ρT g₀) = (ρ g₀).comp Φ := by
          intro g₀
          apply LinearMap.ext; intro f
          simp only [LinearMap.comp_apply, Φ, LinearMap.coe_mk, AddHom.coe_mk, indFun_apply_val,
            map_sum]
          let eqQ : (H' ⧸ T) ≃ (H' ⧸ T) :=
            { toFun := fun q => g₀⁻¹ • q
              invFun := fun q => g₀ • q
              left_inv := fun q => by simp
              right_inv := fun q => by simp }
          rw [Fintype.sum_equiv eqQ _ (fun q' => ρ g₀ (ρ (Quotient.out q') (f.1 (Quotient.out q')).1))]
          intro q
          have h1 : ρ (Quotient.out q) (f.1 (g₀⁻¹ * Quotient.out q)).1 =
              ρ g₀ (ρ (g₀⁻¹ * Quotient.out q) (f.1 (g₀⁻¹ * Quotient.out q)).1) := by
            rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
          rw [h1, hΦ_coset f (g₀⁻¹ * Quotient.out q)]
          have hq : QuotientGroup.mk (s := T) (g₀⁻¹ * Quotient.out q) = eqQ q := by
            change g₀⁻¹ • QuotientGroup.mk (s := T) (Quotient.out q) = g₀⁻¹ • q
            exact congrArg (g₀⁻¹ • ·) (Quotient.out_eq q)
          rw [hq]
        have hΦ_bij : Function.Bijective Φ := by
          constructor
          · intro f₁ f₂ heq
            have h0 : Φ (f₁ - f₂) = 0 := by rw [map_sub, heq, sub_self]
            have hterm_mem : ∀ q : H' ⧸ T,
                ρ (Quotient.out q) ((f₁ - f₂).1 (Quotient.out q)).1 ∈
                  charEigenspace ρA (ψQ q) := fun q =>
              hact_eig (Quotient.out q) χ₀ ((f₁ - f₂).1 (Quotient.out q)).2
            have hall0 : ∀ q : H' ⧸ T,
                ρ (Quotient.out q) ((f₁ - f₂).1 (Quotient.out q)).1 = 0 := fun q =>
              charEigenspace_sum_eq_zero ρA ψQ hψQ_inj Finset.univ
                (fun q' => ρ (Quotient.out q') ((f₁ - f₂).1 (Quotient.out q')).1)
                (fun q' _ => hterm_mem q') h0 q (Finset.mem_univ q)
            apply sub_eq_zero.mp
            apply (indFunLinearEquiv T ρT).injective
            ext q
            have hq0 := hall0 q
            have hinv := congrArg (ρ (Quotient.out q)⁻¹) hq0
            rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
              Module.End.one_apply, map_zero] at hinv
            exact hinv
          · rw [← LinearMap.range_eq_top]
            have hle : (⨆ q : H' ⧸ T, charEigenspace ρA (ψQ q)) ≤ LinearMap.range Φ := by
              rw [iSup_le_iff]
              intro q w hw
              have hv_mem : ρ (Quotient.out q)⁻¹ w ∈ charEigenspace ρA χ₀ := by
                have h1 := hact_eig (Quotient.out q)⁻¹ (ψQ q) hw
                rwa [← hconj_mul, inv_mul_cancel, hconj_one] at h1
              let v : charEigenspace ρA χ₀ := ⟨ρ (Quotient.out q)⁻¹ w, hv_mem⟩
              let φ : (H' ⧸ T) → charEigenspace ρA χ₀ := Pi.single q v
              let f : IndFun T ρT := (indFunLinearEquiv T ρT).symm φ
              refine ⟨f, ?_⟩
              change ∑ q' : H' ⧸ T, ρ (Quotient.out q') (f.1 (Quotient.out q')).1 = w
              have hf_eval : ∀ q' : H' ⧸ T, f.1 (Quotient.out q') = φ q' := fun q' =>
                congrFun ((indFunLinearEquiv T ρT).apply_symm_apply φ) q'
              simp_rw [hf_eval]
              rw [Finset.sum_eq_single q]
              · simp only [φ, Pi.single_eq_same, v]
                rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
                  Module.End.one_apply]
              · intro q' _ hne
                simp [φ, Pi.single_eq_of_ne hne]
              · intro h; exact absurd (Finset.mem_univ q) h
            exact eq_top_iff.mpr (hsup_top ▸ hle)
        let eCliff : (indFun T ρT).Equiv ρ :=
          Representation.Equiv.mk (LinearEquiv.ofBijective Φ hΦ_bij) hΦ_inter
        -- Show `ρT` is irreducible.
        have hρT_irr : IsIrreducible ρT := by
          have hE_nt : Nontrivial (charEigenspace ρA χ₀) :=
            ⟨⟨⟨v₀, hv₀_mem⟩, 0, fun h => hv₀_ne (congrArg Subtype.val h)⟩⟩
          have : Nontrivial (Subrepresentation ρT) := by
            refine ⟨⟨⊥, ⊤, fun h => ?_⟩⟩
            have htop : (⊤ : Submodule k (charEigenspace ρA χ₀)) = ⊥ :=
              congrArg Subrepresentation.toSubmodule h.symm
            obtain ⟨u, hu⟩ := exists_ne (0 : charEigenspace ρA χ₀)
            have : u ∈ (⊥ : Submodule k (charEigenspace ρA χ₀)) := htop ▸ trivial
            exact hu ((Submodule.mem_bot k).mp this)
          refine ⟨fun U => ?_⟩
          by_cases hUbot : U = ⊥
          · exact Or.inl hUbot
          · right
            let inclU : IntertwiningMap U.toRepresentation ρT :=
              { toLinearMap := U.toSubmodule.subtype
                isIntertwining' := fun _ => rfl }
            let mapU : IntertwiningMap (indFun T U.toRepresentation) ρ :=
              eCliff.toIntertwiningMap.comp (indFunMap inclU)
            have hU_ne0 : ∃ u : charEigenspace ρA χ₀, u ∈ U.toSubmodule ∧ u ≠ 0 := by
              by_contra hall; push Not at hall
              apply hUbot
              apply Subrepresentation.toSubmodule_injective
              change U.toSubmodule = ⊥
              rw [eq_bot_iff]
              exact fun u hu => (Submodule.mem_bot k).mpr (hall u hu)
            obtain ⟨u, huU, hu_ne⟩ := hU_ne0
            have hmapU_ne : mapU.range ≠ ⊥ := by
              intro hbot
              let q₁ : H' ⧸ T := QuotientGroup.mk 1
              let uU : U.toSubmodule := ⟨u, huU⟩
              let φU : (H' ⧸ T) → U.toSubmodule := Pi.single q₁ uU
              let fU : IndFun T U.toRepresentation :=
                (indFunLinearEquiv T U.toRepresentation).symm φU
              have hfU_eval : ∀ q' : H' ⧸ T, fU.1 (Quotient.out q') = φU q' :=
                fun q' => congrFun ((indFunLinearEquiv T U.toRepresentation).apply_symm_apply φU) q'
              have hval : mapU fU = ρ (Quotient.out q₁) u.1 := by
                change ∑ q' : H' ⧸ T, ρ (Quotient.out q') (fU.1 (Quotient.out q')).1.1 = _
                simp_rw [hfU_eval]
                rw [Finset.sum_eq_single q₁]
                · simp [φU, uU]
                · intro q' _ hne; simp [φU, Pi.single_eq_of_ne hne]
                · intro h; exact absurd (Finset.mem_univ q₁) h
              have hsub : mapU.range.toSubmodule = ⊥ := congrArg Subrepresentation.toSubmodule hbot
              have hmem : mapU fU ∈ (⊥ : Submodule k V) := hsub ▸ ⟨fU, rfl⟩
              have h0 : ρ (Quotient.out q₁) u.1 = 0 := hval ▸ (Submodule.mem_bot k).mp hmem
              have h1 := congrArg (ρ (Quotient.out q₁)⁻¹) h0
              rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
                Module.End.one_apply, map_zero] at h1
              exact hu_ne (Subtype.ext h1)
            have hmapU_top : mapU.range = ⊤ :=
              (eq_bot_or_eq_top mapU.range).resolve_left hmapU_ne
            apply Subrepresentation.toSubmodule_injective
            change U.toSubmodule = ⊤
            rw [eq_top_iff]
            intro v _
            let q₁ : H' ⧸ T := QuotientGroup.mk 1
            let fV : IndFun T ρT := (indFunLinearEquiv T ρT).symm (Pi.single q₁ v)
            have hmem_range : Φ fV ∈ mapU.range.toSubmodule := by
              rw [congrArg Subrepresentation.toSubmodule hmapU_top]; trivial
            obtain ⟨fU, hfU⟩ := hmem_range
            have heq_f : indFunMap inclU fU = fV := hΦ_bij.1 hfU
            have heval := congrArg (fun φ : IndFun T ρT => φ.1 (Quotient.out q₁)) heq_f
            have hfV_q1 : fV.1 (Quotient.out q₁) = v := by
              change (indFunLinearEquiv T ρT) fV q₁ = v
              rw [show (indFunLinearEquiv T ρT) fV = Pi.single q₁ v from
                (indFunLinearEquiv T ρT).apply_symm_apply _, Pi.single_eq_same]
            rw [hfV_q1] at heval
            exact heval ▸ (fU.1 (Quotient.out q₁)).2
        -- Apply induction hypothesis to `T` and combine via `indFunTransEquiv`.
        obtain ⟨ωT, hωT⟩ := mkPrim (Subgroup.card_subgroup_dvd_card T) Nat.card_pos
        obtain ⟨J₀, μ₀, ⟨eT⟩⟩ := ih (Nat.card T) hT_lt T rfl (charEigenspace ρA χ₀) ρT hωT
        let J : Subgroup H' := J₀.map T.subtype
        have hJT : J ≤ T := fun x hx => by rcases hx with ⟨y, _, rfl⟩; exact y.2
        let eqJ : J ≃* J₀ :=
          { toFun := fun x => ⟨⟨x.1, hJT x.2⟩, by
              rcases x.2 with ⟨y, hy, hyx⟩
              have : (⟨x.1, hJT x.2⟩ : T) = y := Subtype.ext hyx.symm
              rwa [this]⟩
            invFun := fun y => ⟨y.1.1, ⟨y.1, y.2, rfl⟩⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_mul' := fun _ _ => rfl }
        let μ : J →* kˣ := μ₀.comp eqJ.toMonoidHom
        have hJ₀_eq : J.subgroupOf T = J₀ := by
          ext t
          change t.1 ∈ J₀.map T.subtype ↔ t ∈ J₀
          constructor
          · rintro ⟨y, hy, hyx⟩; exact Subtype.ext hyx ▸ hy
          · intro ht; exact ⟨t, ht, rfl⟩
        let eqSub : J.subgroupOf T ≃* J₀ := MulEquiv.subgroupCongr hJ₀_eq
        let eInd0 : (indFun J₀ (ofOneDim k μ₀)).Equiv
            (indFun (J.subgroupOf T) ((ofOneDim k μ).comp subgroupOfToSubgroup)) :=
          Representation.Equiv.mk
            { toFun := fun f =>
                ⟨f.1, fun t j => by
                  have h1 := f.2 t (eqSub j)
                  exact h1⟩
              invFun := fun f =>
                ⟨f.1, fun t j => by
                  have h1 := f.2 t (eqSub.symm j)
                  exact h1⟩
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
            fun _ => rfl
        let eTrans := indFunTransEquiv (R := k) hJT (ofOneDim k μ)
        exact ⟨J, μ, ⟨eCliff.symm.trans ((indFunEquiv (eT.trans eInd0)).trans eTrans)⟩⟩

/-- **Blichfeldt's Monomial Theorem for Finite Nilpotent Groups:**
If `H'` is a finite nilpotent group and `k` is a field containing a primitive `|H'|`-th root of
unity, then every finite-dimensional irreducible `k[H']`-module is induced from a 1-dimensional
character of some subgroup `J ≤ H'`. -/
theorem nilpotent_simple_is_induced_oneDim {k H' V : Type*} [Field k]
    [Group H'] [Finite H'] [Group.IsNilpotent H']
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k H' V) [IsIrreducible ρ]
    {ω : k} (hω : IsPrimitiveRoot ω (Nat.card H')) :
    ∃ (J : Subgroup H') (μ : J →* kˣ), Nonempty (ρ.Equiv (indFun J (ofOneDim k μ))) :=
  nilpotent_simple_is_induced_oneDim_aux (Nat.card H') H' rfl V ρ hω

end Blichfeldt

/-! ### Elementary Group Splitting, Root-of-Unity Reduction, and Character Lifting -/

section ElementarySplitAndLift

/-- Every elementary subgroup of a finite group is nilpotent. -/
lemma IsAnyElementary.isNilpotent {G : Type*} [Group G] [Finite G] {H : Subgroup G}
    (hH : IsAnyElementary H) : Group.IsNilpotent H := by
  rcases hH with ⟨p, hp, C, P, hCn, hPn, hCcyc, hPp, hinf, hsup, _⟩
  have : Fact p.Prime := ⟨hp⟩
  have : Group.IsNilpotent C := inferInstance
  have : Group.IsNilpotent P := hPp.isNilpotent
  let e : (C × P) ≃* H :=
    { toFun := fun x => x.1.1 * x.2.1
      invFun := fun h =>
        let hEx := exists_mul_of_normal_sup_eq_top hCn hsup h
        (⟨hEx.choose, hEx.choose_spec.1⟩, ⟨hEx.choose_spec.2.choose, hEx.choose_spec.2.choose_spec.1⟩)
      left_inv := fun ⟨c, y⟩ => by
        have hEx := exists_mul_of_normal_sup_eq_top hCn hsup (c.1 * y.1)
        let c' := hEx.choose
        have hc' : c' ∈ C := hEx.choose_spec.1
        let y' := hEx.choose_spec.2.choose
        have hy' : y' ∈ P := hEx.choose_spec.2.choose_spec.1
        have heq : c.1 * y.1 = c' * y' := hEx.choose_spec.2.choose_spec.2
        have hmem : c'⁻¹ * c.1 ∈ C ⊓ P := by
          refine ⟨C.mul_mem (C.inv_mem hc') c.2, ?_⟩
          have h1 : c'⁻¹ * c.1 = y' * y.1⁻¹ := by
            calc c'⁻¹ * c.1 = c'⁻¹ * (c.1 * y.1) * y.1⁻¹ := by group
              _ = c'⁻¹ * (c' * y') * y.1⁻¹ := by rw [heq]
              _ = y' * y.1⁻¹ := by group
          rw [h1]
          exact P.mul_mem hy' (P.inv_mem y.2)
        rw [hinf, Subgroup.mem_bot] at hmem
        have hc_eq : c' = c.1 := (inv_mul_eq_one.mp hmem)
        have hy_eq : y' = y.1 := mul_left_cancel (hc_eq ▸ heq.symm)
        exact Prod.ext (Subtype.ext hc_eq) (Subtype.ext hy_eq)
      right_inv := fun h => by
        have hEx := exists_mul_of_normal_sup_eq_top hCn hsup h
        exact hEx.choose_spec.2.choose_spec.2.symm
      map_mul' := fun ⟨c₁, y₁⟩ ⟨c₂, y₂⟩ => by
        have hcomm := (commute_of_normal_inf_eq_bot hCn hPn hinf c₂.2 y₁.2).eq
        change (c₁.1 * c₂.1) * (y₁.1 * y₂.1) = (c₁.1 * y₁.1) * (c₂.1 * y₂.1)
        calc (c₁.1 * c₂.1) * (y₁.1 * y₂.1) = c₁.1 * (c₂.1 * y₁.1) * y₂.1 := by group
          _ = c₁.1 * (y₁.1 * c₂.1) * y₂.1 := by rw [hcomm]
          _ = (c₁.1 * y₁.1) * (c₂.1 * y₂.1) := by group }
  exact (Group.isNilpotent_congr e).mp inferInstance

/-- Every elementary subgroup `H` of a finite group has a normal Sylow `ℓ`-subgroup `Q ⊴ H` whose
quotient `H ⧸ Q` is nilpotent of order coprime to `ℓ`. -/
lemma elementary_split_pGroup_coprime {G : Type*} [Group G] [Finite G] {H : Subgroup G}
    (hH : IsAnyElementary H) (ℓ : ℕ) (hℓ : ℓ.Prime) :
    ∃ (Q : Subgroup H), Q.Normal ∧ IsPGroup ℓ Q ∧
      ∃ (_ : Q.Normal), Group.IsNilpotent (H ⧸ Q) ∧ Nat.Coprime (Nat.card (H ⧸ Q)) ℓ := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have : Group.IsNilpotent H := hH.isNilpotent
  let Q : Sylow ℓ H := Classical.arbitrary (Sylow ℓ H)
  have hQn : Q.toSubgroup.Normal := inferInstance
  refine ⟨Q.toSubgroup, hQn, Q.isPGroup', hQn, inferInstance, ?_⟩
  rw [← Subgroup.index_eq_card]
  exact (hℓ.coprime_iff_not_dvd.mpr Q.not_dvd_index).symm

/-- If `ζ` is a primitive `m`-th root of unity (`0 < m`) in a DVR `R` of residue characteristic
`ℓ` (`[Fact ℓ.Prime]`), and `e = m / ℓ ^ (m.factorization ℓ)` is the `ℓ'`-part of `m`, then
`η = ζ ^ (ℓ ^ (m.factorization ℓ))` is a primitive `e`-th root of unity in `R` AND its image in
`IsLocalRing.ResidueField R` is a primitive `e`-th root of unity. -/
lemma isPrimitiveRoot_residue_ordCompl {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {ℓ : ℕ} [Fact ℓ.Prime]
    [CharP (IsLocalRing.ResidueField R) ℓ] {m : ℕ} (hm : 0 < m)
    {ζ : R} (hζ : IsPrimitiveRoot ζ m) :
    let a := m.factorization ℓ
    let e := m / ℓ ^ a
    IsPrimitiveRoot (ζ ^ (ℓ ^ a)) e ∧
      IsPrimitiveRoot (IsLocalRing.residue R (ζ ^ (ℓ ^ a))) e := by
  intro a e
  have hℓ : ℓ.Prime := Fact.out
  have hdvd : ℓ ^ a ∣ m := Nat.ordProj_dvd m ℓ
  have hmul : ℓ ^ a * e = m := Nat.mul_div_cancel' hdvd
  have hℓa_pos : 0 < ℓ ^ a := pow_pos hℓ.pos a
  have he_not_dvd : ¬ ℓ ∣ e := Nat.not_dvd_ordCompl hℓ hm.ne'
  have he_pos : 0 < e := Nat.pos_of_ne_zero fun h0 => he_not_dvd (h0 ▸ dvd_zero ℓ)
  let η : R := ζ ^ (ℓ ^ a)
  have hηR : IsPrimitiveRoot η e :=
    ⟨by change (ζ ^ (ℓ ^ a)) ^ e = 1; rw [← pow_mul, hmul, hζ.pow_eq_one],
     fun l hl => by
      change (ζ ^ (ℓ ^ a)) ^ l = 1 at hl
      rw [← pow_mul] at hl
      exact (Nat.mul_dvd_mul_iff_left hℓa_pos).mp (hmul ▸ hζ.dvd_of_pow_eq_one _ hl)⟩
  refine ⟨hηR, ?_⟩
  -- Prove `(e : R) = ∏ i ∈ Ico 1 e, (1 - η ^ i)` via `FractionRing R`.
  have hprod_R : (e : R) = ∏ i ∈ Finset.Ico 1 e, (1 - η ^ i) := by
    let K := FractionRing R
    have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
    apply hinj
    rw [map_natCast, map_prod]
    let ηK : K := algebraMap R K η
    have hηK : IsPrimitiveRoot ηK e :=
      ⟨by rw [← map_pow, hηR.pow_eq_one, map_one],
       fun l hl => hηR.dvd_of_pow_eq_one l (hinj (by rw [map_pow, map_one]; exact hl))⟩
    have hpoly := X_pow_sub_one_eq_prod_of_isPrimitiveRoot he_pos hηK
    have hsplit_lhs : (Polynomial.X : Polynomial K) ^ e - 1 =
        (Polynomial.X - 1) * ∑ i ∈ Finset.range e, (Polynomial.X : Polynomial K) ^ i := by
      rw [mul_comm, geom_sum_mul]
    have hsplit_rhs : (∏ i ∈ Finset.range e, (Polynomial.X - Polynomial.C (ηK ^ i))) =
        (Polynomial.X - 1) * ∏ i ∈ Finset.Ico 1 e, (Polynomial.X - Polynomial.C (ηK ^ i)) := by
      have hrange : Finset.range e = insert 0 (Finset.Ico 1 e) := by
        ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hrange, Finset.prod_insert (by simp)]
      simp
    rw [hsplit_lhs, hsplit_rhs] at hpoly
    have hX1_ne : (Polynomial.X - 1 : Polynomial K) ≠ 0 := Polynomial.X_sub_C_ne_zero 1
    have hcancel := mul_left_cancel₀ hX1_ne hpoly
    have heval := congrArg (Polynomial.eval (1 : K)) hcancel
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_C] at heval
    rw [heval]
    refine Finset.prod_congr rfl fun i _ => by simp [ηK]
  have hprod_k : (e : IsLocalRing.ResidueField R) =
      ∏ i ∈ Finset.Ico 1 e, (1 - (IsLocalRing.residue R η) ^ i) := by
    have := congrArg (IsLocalRing.residue R) hprod_R
    simpa [map_prod, map_sub, map_pow, map_one] using this
  have he_ne_k : (e : IsLocalRing.ResidueField R) ≠ 0 := by
    intro h0
    exact he_not_dvd ((CharP.cast_eq_zero_iff (IsLocalRing.ResidueField R) ℓ e).mp h0)
  refine ⟨by rw [← map_pow, hηR.pow_eq_one, map_one], fun l hl => ?_⟩
  by_contra hndvd
  have hmod_pos : 0 < l % e := Nat.pos_of_ne_zero fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0)
  have hmod_lt : l % e < e := Nat.mod_lt l he_pos
  have hpow_mod : (IsLocalRing.residue R η) ^ (l % e) = 1 := by
    have hdiv := Nat.div_add_mod l e
    have h1 : (IsLocalRing.residue R η) ^ (e * (l / e) + l % e) = 1 := by rwa [hdiv]
    rw [pow_add, pow_mul, ← map_pow, hηR.pow_eq_one, map_one, one_pow, one_mul] at h1
    exact h1
  have h0 : (e : IsLocalRing.ResidueField R) = 0 := by
    rw [hprod_k]
    exact Finset.prod_eq_zero (Finset.mem_Ico.mpr ⟨hmod_pos, hmod_lt⟩) (by rw [hpow_mod, sub_self])
  exact he_ne_k h0

/-- Every 1-dimensional character `χ : H →* (FractionRing R)ˣ` of a finite group `H` lifts to
`Rˣ` when `R` is a domain containing a primitive `m`-th root of unity with `|H| ∣ m`. -/
private lemma lift_char_from_frac_to_dvr {R H : Type*} [CommRing R] [IsDomain R]
    [Group H] [Finite H] {m : ℕ} (hm : 0 < m) (hdvd : Nat.card H ∣ m)
    {ζ : R} (hζ : IsPrimitiveRoot ζ m) (χ : H →* (FractionRing R)ˣ) :
    ∃ χR : H →* Rˣ, ∀ h : H, algebraMap R (FractionRing R) (χR h : R) = (χ h : FractionRing R) := by
  let K := FractionRing R
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  have hζK : IsPrimitiveRoot (algebraMap R K ζ) m :=
    ⟨by rw [← map_pow, hζ.pow_eq_one, map_one],
     fun l hl => hζ.dvd_of_pow_eq_one l (hinj (by rw [map_pow, map_one]; exact hl))⟩
  let ζu : Rˣ :=
    let m' := m - 1
    have hm' : m' + 1 = m := Nat.sub_add_cancel hm
    ⟨ζ, ζ ^ m', by rw [← pow_succ', hm', hζ.pow_eq_one], by rw [← pow_succ, hm', hζ.pow_eq_one]⟩
  have hpoly := X_pow_sub_one_eq_prod_of_isPrimitiveRoot hm hζK
  have hex : ∀ h : H, ∃ u : Rˣ, algebraMap R K (u : R) = (χ h : K) := by
    intro h
    have hpowH : h ^ Nat.card H = 1 := by
      have : Fintype H := Fintype.ofFinite H
      rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one
    obtain ⟨q, hq⟩ := hdvd
    have hpow : (χ h : K) ^ m = 1 := by
      rw [← Units.val_pow_eq_pow_val, hq, pow_mul, ← map_pow, hpowH, map_one, one_pow,
        Units.val_one]
    have hev := congrArg (Polynomial.eval (χ h : K)) hpoly
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      hpow, sub_self, Polynomial.eval_prod, Polynomial.eval_C] at hev
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hev.symm
    refine ⟨ζu ^ i, ?_⟩
    have hval : (χ h : K) = (algebraMap R K ζ) ^ i := sub_eq_zero.mp hi
    rw [hval, ← map_pow]
    rfl
  choose χFun hχFun using hex
  refine ⟨{
    toFun := χFun
    map_one' := by
      apply Units.ext; apply hinj
      rw [hχFun 1, map_one, Units.val_one, Units.val_one, map_one]
    map_mul' := fun h₁ h₂ => by
      apply Units.ext; apply hinj
      rw [hχFun (h₁ * h₂), map_mul, Units.val_mul, Units.val_mul, map_mul, hχFun h₁, hχFun h₂] },
    hχFun⟩

/-- Every 1-dimensional character `μ : J →* k₀ˣ` of exponent dividing `e` lifts to `Rˣ` when
`φ : ResidueField R →+* k₀` and `η : R` is a primitive `e`-th root of unity whose residue is also
a primitive `e`-th root of unity. -/
private lemma lift_char_from_field_to_dvr {R k₀ J : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field k₀] (φ : IsLocalRing.ResidueField R →+* k₀)
    {e : ℕ} (he : 0 < e) {η : R} (hηR : IsPrimitiveRoot η e)
    (hηk : IsPrimitiveRoot (IsLocalRing.residue R η) e)
    [Group J] (μ : J →* k₀ˣ) (hμ_pow : ∀ j : J, μ j ^ e = 1) :
    ∃ μR : J →* Rˣ, ∀ j : J, φ (IsLocalRing.residue R (μR j : R)) = (μ j : k₀) := by
  let ψ : R →+* k₀ := φ.comp (IsLocalRing.residue R)
  have hφ_inj : Function.Injective φ := φ.injective
  let ω : k₀ := ψ η
  have hω : IsPrimitiveRoot ω e :=
    ⟨by change φ (IsLocalRing.residue R η) ^ e = 1
        rw [← map_pow, hηk.pow_eq_one, map_one],
     fun l hl => hηk.dvd_of_pow_eq_one l
       (hφ_inj (by rw [map_pow, map_one]; exact hl))⟩
  let ηu : Rˣ :=
    let e' := e - 1
    have he' : e' + 1 = e := Nat.sub_add_cancel he
    ⟨η, η ^ e', by rw [← pow_succ', he', hηR.pow_eq_one], by rw [← pow_succ, he', hηR.pow_eq_one]⟩
  have hηu_pow : ηu ^ e = 1 := by apply Units.ext; exact hηR.pow_eq_one
  have hpoly := X_pow_sub_one_eq_prod_of_isPrimitiveRoot he hω
  have hex : ∀ j : J, ∃ i : ℕ, i < e ∧ (μ j : k₀) = ω ^ i := by
    intro j
    have hpow : (μ j : k₀) ^ e = 1 := by
      rw [← Units.val_pow_eq_pow_val, hμ_pow j, Units.val_one]
    have hev := congrArg (Polynomial.eval (μ j : k₀)) hpoly
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      hpow, sub_self, Polynomial.eval_prod, Polynomial.eval_C] at hev
    obtain ⟨i, hi, hzi⟩ := Finset.prod_eq_zero_iff.mp hev.symm
    exact ⟨i, Finset.mem_range.mp hi, sub_eq_zero.mp hzi⟩
  choose expOf hexp using hex
  have hpow_eq : ∀ {a b : ℕ}, ω ^ a = ω ^ b → ηu ^ a = ηu ^ b := by
    intro a b hab
    have hmod : a ≡ b [MOD e] := by
      have ha : ω ^ (a % e) = ω ^ a := by
        conv_rhs => rw [← Nat.div_add_mod a e]
        rw [pow_add, pow_mul, hω.pow_eq_one, one_pow, one_mul]
      have hb : ω ^ (b % e) = ω ^ b := by
        conv_rhs => rw [← Nat.div_add_mod b e]
        rw [pow_add, pow_mul, hω.pow_eq_one, one_pow, one_mul]
      exact hω.injOn_pow
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt a he)))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt b he)))
        (ha.trans (hab.trans hb.symm))
    rw [← Nat.div_add_mod a e, ← Nat.div_add_mod b e, hmod, pow_add, pow_add,
      pow_mul, pow_mul, hηu_pow]
    simp only [one_pow, one_mul]
  refine ⟨{
    toFun := fun j => ηu ^ expOf j
    map_one' := by
      have h1 : ω ^ expOf 1 = ω ^ 0 := by rw [← (hexp 1).2, map_one, Units.val_one, pow_zero]
      exact (hpow_eq h1).trans (pow_zero ηu)
    map_mul' := fun j₁ j₂ => by
      rw [← pow_add]
      apply hpow_eq
      rw [← (hexp (j₁ * j₂)).2, map_mul, Units.val_mul, (hexp j₁).2, (hexp j₂).2, ← pow_add] },
    fun j => by
      change ψ (η ^ expOf j) = (μ j : k₀)
      rw [map_pow, (hexp j).2]⟩

end ElementarySplitAndLift

/-! ### Modular Brauer Lifting Main Theorems -/

section ModularBrauerLift

/-- Helper: every element of `AddSubgroup.closure S` in an abelian group is a finite `ℤ`-linear
combination of elements of `S`. -/
private lemma mem_addSubgroup_closure_iff_fin_zsmul {A : Type*} [AddCommGroup A]
    {S : Set A} {x : A} (hx : x ∈ AddSubgroup.closure S) :
    ∃ (m : ℕ) (s : Fin m → A) (c : Fin m → ℤ),
      (∀ i, s i ∈ S) ∧ x = ∑ i : Fin m, c i • s i := by
  induction hx using AddSubgroup.closure_induction with
  | mem y hy =>
    exact ⟨1, fun _ => y, fun _ => 1, fun _ => hy, by simp⟩
  | zero =>
    exact ⟨0, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, by simp⟩
  | add x₁ x₂ _ _ ih₁ ih₂ =>
    obtain ⟨m₁, s₁, c₁, hs₁, hx₁⟩ := ih₁
    obtain ⟨m₂, s₂, c₂, hs₂, hx₂⟩ := ih₂
    refine ⟨m₁ + m₂, Fin.append s₁ s₂, Fin.append c₁ c₂, fun i => ?_, ?_⟩
    · refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
      · simpa [Fin.append_left] using hs₁ i₁
      · simpa [Fin.append_right] using hs₂ i₂
    · rw [Fin.sum_univ_add, hx₁, hx₂]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => by simp [Fin.append_left]
      · refine Finset.sum_congr rfl fun i _ => by simp [Fin.append_right]
  | neg y _ ihy =>
    obtain ⟨m, s, c, hs, hy⟩ := ihy
    refine ⟨m, s, fun i => -c i, hs, ?_⟩
    rw [hy, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => by rw [neg_zsmul]

/-- Helper: base change commutes with finite products of induced 1-dimensional characters. -/
private noncomputable def repBaseChangePiIndEquiv {R S G : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Group G] [Finite G] {m : ℕ}
    (Hs : Fin m → Subgroup G) (χs : ∀ i, Hs i →* Rˣ) :
    (repBaseChange S (repPi fun i => indFun (Hs i) (ofOneDim R (χs i)))).Equiv
      (repPi fun i => indFun (Hs i)
        (ofOneDim S ((Units.map (algebraMap R S).toMonoidHom).comp (χs i)))) := by
  let e1 := repBaseChangePiEquiv (R := R) (S := S)
    (fun i => indFun (Hs i) (ofOneDim R (χs i)))
  let eComp : ∀ i : Fin m,
      (repBaseChange S (indFun (Hs i) (ofOneDim R (χs i)))).Equiv
        (indFun (Hs i) (ofOneDim S ((Units.map (algebraMap R S).toMonoidHom).comp (χs i)))) :=
    fun i => (indFunBaseChangeEquiv S (Hs i) (ofOneDim R (χs i))).trans
      (indFunEquiv (repBaseChangeOfOneDimEquiv (S := S) (χs i)))
  let e2 : (repPi fun i => repBaseChange S (indFun (Hs i) (ofOneDim R (χs i)))).Equiv
      (repPi fun i => indFun (Hs i)
        (ofOneDim S ((Units.map (algebraMap R S).toMonoidHom).comp (χs i)))) :=
    Representation.Equiv.mk
      (LinearEquiv.piCongrRight fun i => (eComp i).toLinearEquiv) fun g => by
        apply LinearMap.ext; intro f; funext i
        exact congrArg (fun l => l (f i)) ((eComp i).toIntertwiningMap.isIntertwining' g)
  exact e1.trans e2

/-- **Modular Brauer Lifting Theorem (General DVR + Field Embedding Form):**
Let `R` be a discrete valuation ring with fraction field of characteristic `0` and residue field
`k` of prime characteristic `ℓ`, let `φ : k →+* k₀` be any field homomorphism, and let `G` be a
finite group such that `R` contains a primitive `|G|`-th root of unity.
Then for EVERY finite-dimensional `k₀[G]`-module `(V, ρ)`, its class `[ρ]` in `K0Rep k₀ G` is a
`ℤ`-linear combination of classes `[Ind_{J_i}^G(red ∘ μ_i)]` where `J_i ≤ G` and `μ_i : J_i →* Rˣ`
are 1-dimensional characters taking values in `Rˣ`! -/
theorem k0_eq_sum_ind_oneDim_lift
    {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {ℓ : ℕ} [Fact ℓ.Prime]
    [CharZero (FractionRing R)] [CharP (IsLocalRing.ResidueField R) ℓ]
    {k₀ : Type*} [Field k₀] (φ : IsLocalRing.ResidueField R →+* k₀)
    {G : Type*} [Group G] [Fintype G]
    {ζ : R} (hζ : IsPrimitiveRoot ζ (Fintype.card G))
    {V : Type*} [AddCommGroup V] [Module k₀ V] [FiniteDimensional k₀ V]
    (ρ : Representation k₀ G V) :
    ∃ (m : ℕ) (J : Fin m → Subgroup G) (μ : ∀ i, J i →* Rˣ) (c : Fin m → ℤ),
      K0Rep.classOf ρ =
        ∑ i : Fin m, c i • K0Rep.classOf
          (indFun (J i) (ofOneDim k₀
            ((Units.map (φ.comp (IsLocalRing.residue R)).toMonoidHom).comp (μ i)))) := by
  classical
  let K := FractionRing R
  let k := IsLocalRing.ResidueField R
  let ψ : R →+* k₀ := φ.comp (IsLocalRing.residue R)
  have hCharP_k₀ : CharP k₀ ℓ := (RingHom.charP_iff_charP φ ℓ).mp inferInstance
  -- Step 1: Apply Brauer's induction theorem for `1_G` over `K = FractionRing R`.
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  have hζK : IsPrimitiveRoot (algebraMap R K ζ) (Fintype.card G) :=
    ⟨by rw [← map_pow, hζ.pow_eq_one, map_one],
     fun l hl => hζ.dvd_of_pow_eq_one l (hinj (by rw [map_pow, map_one]; exact hl))⟩
  obtain ⟨L_pos, L_neg, hpos_e, hneg_e, ⟨eK⟩⟩ := brauer_trivial_rep_iso hζK
  -- Step 2: Lift every character in `L_pos` and `L_neg` from `Kˣ` to `Rˣ`.
  have hlift_pos : ∀ i : Fin L_pos.length, ∃ χR : (L_pos.get i).1 →* Rˣ,
      ∀ h, algebraMap R K (χR h : R) = ((L_pos.get i).2 h : K) := fun i =>
    lift_char_from_frac_to_dvr Fintype.card_pos
      (by rw [Fintype.card_eq_nat_card]; exact Subgroup.card_subgroup_dvd_card _) hζ (L_pos.get i).2
  have hlift_neg : ∀ i : Fin L_neg.length, ∃ χR : (L_neg.get i).1 →* Rˣ,
      ∀ h, algebraMap R K (χR h : R) = ((L_neg.get i).2 h : K) := fun i =>
    lift_char_from_frac_to_dvr Fintype.card_pos
      (by rw [Fintype.card_eq_nat_card]; exact Subgroup.card_subgroup_dvd_card _) hζ (L_neg.get i).2
  choose χR_pos hχR_pos using hlift_pos
  choose χR_neg hχR_neg using hlift_neg
  -- Step 3: Build finite free `R`-lattices `ρR₁, ρR₂` with `K ⊗_R ρR₁ ≃ K ⊗_R ρR₂`.
  let ρR₁ := (Representation.trivial R G R).prod
    (repPi fun i : Fin L_neg.length => indFun (L_neg.get i).1 (ofOneDim R (χR_neg i)))
  let ρR₂ := repPi fun i : Fin L_pos.length => indFun (L_pos.get i).1 (ofOneDim R (χR_pos i))
  have hchar_pos_eq : ∀ i : Fin L_pos.length,
      (Units.map (algebraMap R K).toMonoidHom).comp (χR_pos i) = (L_pos.get i).2 := fun i => by
    ext h; exact hχR_pos i h
  have hchar_neg_eq : ∀ i : Fin L_neg.length,
      (Units.map (algebraMap R K).toMonoidHom).comp (χR_neg i) = (L_neg.get i).2 := fun i => by
    ext h; exact hχR_neg i h
  let eK_neg := repBaseChangePiIndEquiv (S := K) (fun i : Fin L_neg.length => (L_neg.get i).1) χR_neg
  let eK_pos := repBaseChangePiIndEquiv (S := K) (fun i : Fin L_pos.length => (L_pos.get i).1) χR_pos
  have heK_R : Nonempty ((repBaseChange K ρR₁).Equiv (repBaseChange K ρR₂)) := by
    let e1 := repBaseChangeProdEquiv (R := R) (S := K)
      (Representation.trivial R G R)
      (repPi fun i : Fin L_neg.length => indFun (L_neg.get i).1 (ofOneDim R (χR_neg i)))
    let eTriv := repBaseChangeTrivialEquiv (R := R) (S := K) (G := G)
    let eNegCast : (repPi fun i : Fin L_neg.length => indFun (L_neg.get i).1
          (ofOneDim K ((Units.map (algebraMap R K).toMonoidHom).comp (χR_neg i)))).Equiv
        (repPi fun i : Fin L_neg.length => indFun (L_neg.get i).1 (ofOneDim K (L_neg.get i).2)) :=
      Representation.Equiv.mk
        (LinearEquiv.piCongrRight fun i =>
          (indFunEquiv (Representation.Equiv.mk (LinearEquiv.refl K K) fun h => by
            apply LinearMap.ext; intro x
            change (algebraMap R K (χR_neg i h : R)) * x = ((L_neg.get i).2 h : K) * x
            rw [hχR_neg i h])).toLinearEquiv)
        fun g => by
          apply LinearMap.ext; intro f; ext i x; rfl
    let ePosCast : (repPi fun i : Fin L_pos.length => indFun (L_pos.get i).1 (ofOneDim K (L_pos.get i).2)).Equiv
        (repPi fun i : Fin L_pos.length => indFun (L_pos.get i).1
          (ofOneDim K ((Units.map (algebraMap R K).toMonoidHom).comp (χR_pos i)))) :=
      Representation.Equiv.mk
        (LinearEquiv.piCongrRight fun i =>
          (indFunEquiv (Representation.Equiv.mk (LinearEquiv.refl K K) fun h => by
            apply LinearMap.ext; intro x
            change ((L_pos.get i).2 h : K) * x = (algebraMap R K (χR_pos i h : R)) * x
            rw [hχR_pos i h])).toLinearEquiv)
        fun g => by
          apply LinearMap.ext; intro f; ext i x; rfl
    let eLHS : ((repBaseChange K (Representation.trivial R G R)).prod
          (repBaseChange K (repPi fun i : Fin L_neg.length =>
            indFun (L_neg.get i).1 (ofOneDim R (χR_neg i))))).Equiv
        ((Representation.trivial K G K).prod
          (repPi fun i : Fin L_neg.length => indFun (L_neg.get i).1 (ofOneDim K (L_neg.get i).2))) :=
      Representation.Equiv.mk
        (eTriv.toLinearEquiv.prodCongr (eK_neg.trans eNegCast).toLinearEquiv) fun g => by
          apply LinearMap.ext; rintro ⟨a, b⟩
          exact Prod.ext
            (congrArg (fun l => l a) (eTriv.toIntertwiningMap.isIntertwining' g))
            (congrArg (fun l => l b) ((eK_neg.trans eNegCast).toIntertwiningMap.isIntertwining' g))
    exact ⟨e1.trans (eLHS.trans (eK.trans (ePosCast.trans eK_pos.symm)))⟩
  -- Step 4: Brauer–Nesbitt reduction to `K0Rep k G`, then base change along `φ` to `K0Rep k₀ G`.
  obtain ⟨eK_R⟩ := heK_R
  have hk_eq := k0_reduction_eq_of_frac_iso ρR₁ ρR₂ eK_R
  let ek_neg := repBaseChangePiIndEquiv (S := k) (fun i : Fin L_neg.length => (L_neg.get i).1) χR_neg
  let ek_pos := repBaseChangePiIndEquiv (S := k) (fun i : Fin L_pos.length => (L_pos.get i).1) χR_pos
  have hk_lhs : K0Rep.classOf (repBaseChange k ρR₁) =
      K0Rep.classOf (Representation.trivial k G k) +
        ∑ i : Fin L_neg.length, K0Rep.classOf (indFun (L_neg.get i).1
          (ofOneDim k ((Units.map (IsLocalRing.residue R).toMonoidHom).comp (χR_neg i)))) := by
    let e1 := repBaseChangeProdEquiv (R := R) (S := k)
      (Representation.trivial R G R)
      (repPi fun i : Fin L_neg.length => indFun (L_neg.get i).1 (ofOneDim R (χR_neg i)))
    rw [K0Rep.classOf_eq_of_equiv e1, K0Rep.classOf_prod,
      K0Rep.classOf_eq_of_equiv (repBaseChangeTrivialEquiv (R := R) (S := k) (G := G)),
      K0Rep.classOf_eq_of_equiv ek_neg, K0Rep.classOf_repPi]
    rfl
  have hk_rhs : K0Rep.classOf (repBaseChange k ρR₂) =
      ∑ i : Fin L_pos.length, K0Rep.classOf (indFun (L_pos.get i).1
        (ofOneDim k ((Units.map (IsLocalRing.residue R).toMonoidHom).comp (χR_pos i)))) := by
    rw [K0Rep.classOf_eq_of_equiv ek_pos, K0Rep.classOf_repPi]
    rfl
  rw [hk_lhs, hk_rhs] at hk_eq
  -- Push the `K0Rep k G` identity to `K0Rep k₀ G` via `K0Rep.baseChange φ`.
  have hk₀_triv :
      K0Rep.classOf (Representation.trivial k₀ G k₀) +
        ∑ i : Fin L_neg.length, K0Rep.classOf (indFun (L_neg.get i).1
          (ofOneDim k₀ ((Units.map ψ.toMonoidHom).comp (χR_neg i)))) =
      ∑ i : Fin L_pos.length, K0Rep.classOf (indFun (L_pos.get i).1
        (ofOneDim k₀ ((Units.map ψ.toMonoidHom).comp (χR_pos i)))) := by
    let : Algebra k k₀ := φ.toAlgebra
    have hbc_apply := congrArg (K0Rep.baseChange φ) hk_eq
    rw [map_add, map_sum, map_sum] at hbc_apply
    have htriv_bc : K0Rep.baseChange φ (K0Rep.classOf (Representation.trivial k G k)) =
        K0Rep.classOf (Representation.trivial k₀ G k₀) := by
      rw [K0Rep.baseChange_classOf]
      exact K0Rep.classOf_eq_of_equiv (repBaseChangeTrivialEquiv (R := k) (S := k₀) (G := G))
    have hind_bc : ∀ (H : Subgroup G) (χR : H →* Rˣ),
        K0Rep.baseChange φ (K0Rep.classOf (indFun H
          (ofOneDim k ((Units.map (IsLocalRing.residue R).toMonoidHom).comp χR)))) =
        K0Rep.classOf (indFun H (ofOneDim k₀ ((Units.map ψ.toMonoidHom).comp χR))) := by
      intro H χR
      rw [K0Rep.baseChange_classOf]
      let e1 := indFunBaseChangeEquiv (R := k) (S := k₀) H
        (ofOneDim k ((Units.map (IsLocalRing.residue R).toMonoidHom).comp χR))
      let e2 := indFunEquiv (repBaseChangeOfOneDimEquiv (R := k) (S := k₀)
        ((Units.map (IsLocalRing.residue R).toMonoidHom).comp χR))
      let e3 : (indFun H (ofOneDim k₀ ((Units.map (algebraMap k k₀).toMonoidHom).comp
          ((Units.map (IsLocalRing.residue R).toMonoidHom).comp χR)))).Equiv
          (indFun H (ofOneDim k₀ ((Units.map ψ.toMonoidHom).comp χR))) :=
        indFunEquiv (Representation.Equiv.mk (LinearEquiv.refl k₀ k₀) fun h => by
          apply LinearMap.ext; intro x; rfl)
      exact K0Rep.classOf_eq_of_equiv (e1.trans (e2.trans e3))
    rw [htriv_bc] at hbc_apply
    simp_rw [hind_bc] at hbc_apply
    exact hbc_apply
  -- Step 5: Define the target subgroup `S_lift ≤ K0Rep k₀ G` of lifted induced 1D characters.
  let genSet : Set (K0Rep k₀ G) :=
    { x | ∃ (J : Subgroup G) (μ : J →* Rˣ),
      x = K0Rep.classOf (indFun J (ofOneDim k₀ ((Units.map ψ.toMonoidHom).comp μ))) }
  let S_lift : AddSubgroup (K0Rep k₀ G) := AddSubgroup.closure genSet
  -- Step 6: Show every `Ind_H^G(σ)` with `H` elementary lies in `S_lift`.
  have hPrimRes := isPrimitiveRoot_residue_ordCompl (R := R) (ℓ := ℓ) Fintype.card_pos hζ
  let a := (Fintype.card G).factorization ℓ
  let e := Fintype.card G / ℓ ^ a
  have hℓ : ℓ.Prime := Fact.out
  have hdvd_card : ℓ ^ a ∣ Fintype.card G := Nat.ordProj_dvd (Fintype.card G) ℓ
  have hmul_card : ℓ ^ a * e = Fintype.card G := Nat.mul_div_cancel' hdvd_card
  have he_ndvd : ¬ ℓ ∣ e := Nat.not_dvd_ordCompl hℓ Fintype.card_pos.ne'
  have he_pos : 0 < e := Nat.pos_of_ne_zero fun h0 => he_ndvd (h0 ▸ dvd_zero ℓ)
  let η : R := ζ ^ (ℓ ^ a)
  have hηR : IsPrimitiveRoot η e := hPrimRes.1
  have hηk : IsPrimitiveRoot (IsLocalRing.residue R η) e := hPrimRes.2
  have hω₀ : IsPrimitiveRoot (ψ η) e :=
    ⟨by change φ (IsLocalRing.residue R η) ^ e = 1; rw [← map_pow, hηk.pow_eq_one, map_one],
     fun l hl => hηk.dvd_of_pow_eq_one l (φ.injective (by rw [map_pow, map_one]; exact hl))⟩
  have helem_mem : ∀ (H : Subgroup G), IsAnyElementary H →
      ∀ (σ : Representation k₀ H V),
        K0Rep.classOf (indFun H σ) ∈ S_lift := by
    intro H hH σ
    obtain ⟨l, hl_irr, hσ_sum⟩ := K0Rep.exists_eq_sum_irreducible σ
    have hind_sum : K0Rep.classOf (indFun H σ) =
        (l.map fun r => K0Rep.classOf (indFun H r.ρ)).sum := by
      have h1 := congrArg (K0Rep.ind H) hσ_sum
      rw [K0Rep.ind_classOf] at h1
      rw [h1]
      clear h1 hσ_sum hl_irr
      induction l with
      | nil => simp
      | cons r t ih =>
        simp only [List.map_cons, List.sum_cons, map_add, ih]
        congr 1
    rw [hind_sum]
    have hmem_list : ∀ (L : List (K0Rep k₀ G)), (∀ x ∈ L, x ∈ S_lift) → L.sum ∈ S_lift := by
      intro L hL
      induction L with
      | nil => exact S_lift.zero_mem
      | cons x t ih =>
        exact S_lift.add_mem (hL x List.mem_cons_self)
          (ih fun y hy => hL y (List.mem_cons_of_mem x hy))
    refine hmem_list _ fun x hx => ?_
    rcases List.mem_map.mp hx with ⟨r, hr, rfl⟩
    have hirr : IsIrreducible r.ρ := hl_irr r hr
    -- Split elementary `H` by its normal Sylow `ℓ`-subgroup `Q`.
    obtain ⟨Q, hQ_norm, hQ_pg, _, hHQ_nilp, hHQ_cop⟩ := elementary_split_pGroup_coprime hH ℓ hℓ
    have hQ_triv : ∀ q ∈ Q, r.ρ q = 1 := fun q hq =>
      LinearMap.ext fun v => trivial_action_of_normal_pGroup_on_simple Q hQ_pg r.ρ q hq v
    let ρQ : Representation k₀ (H ⧸ Q) (Fin r.dim → k₀) :=
      QuotientGroup.lift Q r.ρ hQ_triv
    have hρQ_irr : IsIrreducible ρQ := by
      have : Nontrivial (Subrepresentation ρQ) := by
        obtain ⟨S, T, hST⟩ := exists_pair_ne (Subrepresentation r.ρ)
        refine ⟨⟨{ toSubmodule := S.toSubmodule
                   apply_mem_toSubmodule := fun q v hv => by
                     obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
                     exact S.apply_mem_toSubmodule h hv },
                 { toSubmodule := T.toSubmodule
                   apply_mem_toSubmodule := fun q v hv => by
                     obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
                     exact T.apply_mem_toSubmodule h hv },
                 fun h => by
                   have hsub : S.toSubmodule = T.toSubmodule :=
                     congrArg (fun X : Subrepresentation ρQ => X.toSubmodule) h
                   exact hST (Subrepresentation.toSubmodule_injective hsub)⟩⟩
      refine ⟨fun S => ?_⟩
      let S' : Subrepresentation r.ρ :=
        { toSubmodule := S.toSubmodule
          apply_mem_toSubmodule := fun h v hv => S.apply_mem_toSubmodule (QuotientGroup.mk h) hv }
      rcases eq_bot_or_eq_top S' with hbot | htop
      · left
        have hsub : S.toSubmodule = ⊥ := congrArg Subrepresentation.toSubmodule hbot
        exact Subrepresentation.toSubmodule_injective hsub
      · right
        have hsub : S.toSubmodule = ⊤ := congrArg Subrepresentation.toSubmodule htop
        exact Subrepresentation.toSubmodule_injective hsub
    -- Show `Nat.card (H ⧸ Q) ∣ e` so `k₀` contains a primitive `|H ⧸ Q|`-th root of unity.
    have hHQ_dvd_G : Nat.card (H ⧸ Q) ∣ Fintype.card G := by
      have h1 : Nat.card (H ⧸ Q) ∣ Nat.card H := by
        have hmul := Subgroup.card_mul_index Q
        rw [Subgroup.index_eq_card] at hmul
        exact ⟨Nat.card Q, by linarith⟩
      have h2 : Nat.card H ∣ Fintype.card G := by
        rw [Fintype.card_eq_nat_card]; exact Subgroup.card_subgroup_dvd_card H
      exact h1.trans h2
    have hHQ_dvd_e : Nat.card (H ⧸ Q) ∣ e := by
      rw [← hmul_card] at hHQ_dvd_G
      exact (hHQ_cop.pow_right a).dvd_of_dvd_mul_left hHQ_dvd_G
    let d := e / Nat.card (H ⧸ Q)
    have hd_mul : d * Nat.card (H ⧸ Q) = e := Nat.div_mul_cancel hHQ_dvd_e
    have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, zero_mul] at hd_mul; exact he_pos.ne' hd_mul.symm
    have hωQ : IsPrimitiveRoot ((ψ η) ^ d) (Nat.card (H ⧸ Q)) :=
      ⟨by rw [← pow_mul, hd_mul, hω₀.pow_eq_one], fun l hl => by
        rw [← pow_mul] at hl
        exact (Nat.mul_dvd_mul_iff_left hd_pos).mp (hd_mul ▸ hω₀.dvd_of_pow_eq_one _ hl)⟩
    -- Apply Blichfeldt's theorem to `ρQ`.
    obtain ⟨J', μ', ⟨eB⟩⟩ := nilpotent_simple_is_induced_oneDim ρQ hωQ
    let π := QuotientGroup.mk' Q
    let J_H : Subgroup H := J'.comap π
    let μ_H : J_H →* k₀ˣ := μ'.comp (comapRestrictHom π J')
    let eInf : r.ρ.Equiv (indFun J_H (ofOneDim k₀ μ_H)) :=
      (Representation.Equiv.mk eB.toLinearEquiv fun h => by
        have h1 := eB.toIntertwiningMap.isIntertwining' (π h)
        change eB.toLinearMap.comp (ρQ (QuotientGroup.mk h)) = _ at h1
        rwa [show ρQ (QuotientGroup.mk h) = r.ρ h from QuotientGroup.lift_mk Q hQ_triv h] at h1).trans
        (indFunInflateEquiv π QuotientGroup.mk_surjective J' (ofOneDim k₀ μ'))
    -- Push `J_H ≤ H` to `J ≤ G` via `indFunTransEquiv`.
    let J : Subgroup G := J_H.map H.subtype
    have hJH : J ≤ H := fun g hg => by rcases hg with ⟨y, _, rfl⟩; exact y.2
    let eqJ : J ≃* J_H :=
      { toFun := fun x => ⟨⟨x.1, hJH x.2⟩, by
          rcases x.2 with ⟨y, hy, hyx⟩
          have : (⟨x.1, hJH x.2⟩ : H) = y := Subtype.ext hyx.symm
          rwa [this]⟩
        invFun := fun y => ⟨y.1.1, ⟨y.1, y.2, rfl⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl }
    let μG : J →* k₀ˣ := μ_H.comp eqJ.toMonoidHom
    have hμG_pow : ∀ j : J, μG j ^ e = 1 := fun j => by
      let y : J' := comapRestrictHom π J' (eqJ j)
      have hy_pow : y ^ Nat.card J' = 1 := by
        have : Fintype J' := Fintype.ofFinite J'
        rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one
      have hJ'_dvd : Nat.card J' ∣ e :=
        (Subgroup.card_subgroup_dvd_card J').trans hHQ_dvd_e
      obtain ⟨q, hq⟩ := hJ'_dvd
      change (μ' y) ^ e = 1
      rw [hq, pow_mul, ← map_pow, hy_pow, map_one, one_pow]
    obtain ⟨μR, hμR⟩ := lift_char_from_field_to_dvr φ he_pos hηR hηk μG hμG_pow
    have hJ_H_eq : J.subgroupOf H = J_H := by
      ext h
      change h.1 ∈ J_H.map H.subtype ↔ h ∈ J_H
      constructor
      · rintro ⟨y, hy, hyx⟩; exact Subtype.ext hyx ▸ hy
      · intro hh; exact ⟨h, hh, rfl⟩
    let eqSub : J.subgroupOf H ≃* J_H := MulEquiv.subgroupCongr hJ_H_eq
    let eSub : (indFun J_H (ofOneDim k₀ μ_H)).Equiv
        (indFun (J.subgroupOf H) ((ofOneDim k₀ μG).comp subgroupOfToSubgroup)) :=
      Representation.Equiv.mk
        { toFun := fun f => ⟨f.1, fun h j => f.2 h (eqSub j)⟩
          invFun := fun f => ⟨f.1, fun h j => f.2 h (eqSub.symm j)⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
        fun _ => rfl
    let eLift : (ofOneDim k₀ μG).Equiv (ofOneDim k₀ ((Units.map ψ.toMonoidHom).comp μR)) :=
      Representation.Equiv.mk (LinearEquiv.refl k₀ k₀) fun j => by
        apply LinearMap.ext; intro c
        change (μG j : k₀) * c = φ (IsLocalRing.residue R (μR j : R)) * c
        rw [hμR j]
    let eFull : (indFun H r.ρ).Equiv
        (indFun J (ofOneDim k₀ ((Units.map ψ.toMonoidHom).comp μR))) :=
      (indFunEquiv (eInf.trans eSub)).trans
        ((indFunTransEquiv hJH (ofOneDim k₀ μG)).trans (indFunEquiv eLift))
    rw [K0Rep.classOf_eq_of_equiv eFull]
    exact AddSubgroup.subset_closure ⟨J, μR, rfl⟩
  -- Step 7: Tensor the trivial-rep identity with `ρ` using Frobenius reciprocity!
  have hρ_mem : K0Rep.classOf ρ ∈ S_lift := by
    have hten := congrArg (K0Rep.tensorRight ρ) hk₀_triv
    rw [map_add, map_sum, map_sum, K0Rep.tensorRight_classOf] at hten
    have htriv_tprod : K0Rep.classOf ((Representation.trivial k₀ G k₀).tprod ρ) =
        K0Rep.classOf ρ := by
      refine K0Rep.classOf_eq_of_equiv
        (Representation.Equiv.mk (TensorProduct.lid k₀ V) fun g => ?_)
      apply LinearMap.ext; intro x
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      induction x using TensorProduct.inductionOn with
      | tmul c v => simp [map_smul]
      | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    rw [htriv_tprod] at hten
    have hterm_mem : ∀ (H : Subgroup G) (hH : IsAnyElementary H) (χR : H →* Rˣ),
        K0Rep.tensorRight ρ (K0Rep.classOf (indFun H
          (ofOneDim k₀ ((Units.map ψ.toMonoidHom).comp χR)))) ∈ S_lift := by
      intro H hH χR
      let χk : H →* k₀ˣ := (Units.map ψ.toMonoidHom).comp χR
      let σH : Representation k₀ H V :=
        { toFun := fun h => (χk h : k₀) • ρ h.1
          map_one' := by ext v; simp
          map_mul' := fun h₁ h₂ => by
            ext v; simp [map_mul, smul_smul, mul_comm] }
      let eTwist : ((ofOneDim k₀ χk).tprod (ρ.comp H.subtype)).Equiv σH :=
        Representation.Equiv.mk (TensorProduct.lid k₀ V) fun h => by
          apply LinearMap.ext; intro x
          simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
          induction x using TensorProduct.inductionOn with
          | tmul c v =>
            change ((χk h : k₀) * c) • ρ h.1 v = (χk h : k₀) • ρ h.1 (c • v)
            rw [map_smul, smul_smul]
          | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
      have htp_eq : K0Rep.classOf (V := IndFun H (ofOneDim k₀ χk) ⊗[k₀] V)
            ((indFun H (ofOneDim k₀ χk)).tprod ρ) =
          K0Rep.classOf (indFun H σH) :=
        K0Rep.classOf_eq_of_equiv
          (V := IndFun H (ofOneDim k₀ χk) ⊗[k₀] V) (W := IndFun H σH)
          ((indFunTprodEquiv H (ofOneDim k₀ χk) ρ).trans (indFunEquiv eTwist))
      rw [K0Rep.tensorRight_classOf, htp_eq]
      exact helem_mem H hH σH
    have hsum_pos : (∑ i : Fin L_pos.length, K0Rep.tensorRight ρ (K0Rep.classOf
        (indFun (L_pos.get i).1
          (ofOneDim k₀ ((Units.map ψ.toMonoidHom).comp (χR_pos i)))))) ∈ S_lift :=
      S_lift.sum_mem fun i _ => hterm_mem _ (hpos_e _ (List.get_mem L_pos i)) (χR_pos i)
    have hsum_neg : (∑ i : Fin L_neg.length, K0Rep.tensorRight ρ (K0Rep.classOf
        (indFun (L_neg.get i).1
          (ofOneDim k₀ ((Units.map ψ.toMonoidHom).comp (χR_neg i)))))) ∈ S_lift :=
      S_lift.sum_mem fun i _ => hterm_mem _ (hneg_e _ (List.get_mem L_neg i)) (χR_neg i)
    have heq_sub : K0Rep.classOf ρ =
        (∑ i : Fin L_pos.length, K0Rep.tensorRight ρ (K0Rep.classOf
          (indFun (L_pos.get i).1
            (ofOneDim k₀ ((Units.map ψ.toMonoidHom).comp (χR_pos i)))))) -
        (∑ i : Fin L_neg.length, K0Rep.tensorRight ρ (K0Rep.classOf
          (indFun (L_neg.get i).1
            (ofOneDim k₀ ((Units.map ψ.toMonoidHom).comp (χR_neg i)))))) :=
      eq_sub_of_add_eq hten
    rw [heq_sub]
    exact S_lift.sub_mem hsum_pos hsum_neg
  -- Step 8: Extract explicit finite `ℤ`-linear combination.
  obtain ⟨m, s, c, hs, hsum⟩ := mem_addSubgroup_closure_iff_fin_zsmul hρ_mem
  choose J μ hJμ using hs
  refine ⟨m, J, μ, c, ?_⟩
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ => by rw [hJμ i]

/-- **Modular Brauer Lifting Theorem (Mathlib `Representation.ind` version):**
Same statement as `k0_eq_sum_ind_oneDim_lift`, expressed using Mathlib's `Representation.ind`. -/
theorem k0_eq_sum_ind_oneDim_lift_repInd
    {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {ℓ : ℕ} [Fact ℓ.Prime]
    [CharZero (FractionRing R)] [CharP (IsLocalRing.ResidueField R) ℓ]
    {k₀ : Type*} [Field k₀] (φ : IsLocalRing.ResidueField R →+* k₀)
    {G : Type*} [Group G] [Fintype G]
    {ζ : R} (hζ : IsPrimitiveRoot ζ (Fintype.card G))
    {V : Type*} [AddCommGroup V] [Module k₀ V] [FiniteDimensional k₀ V]
    (ρ : Representation k₀ G V) :
    ∃ (m : ℕ) (J : Fin m → Subgroup G) (μ : ∀ i, J i →* Rˣ) (c : Fin m → ℤ),
      K0Rep.classOf ρ =
        ∑ i : Fin m, c i • K0Rep.classOf
          (Representation.ind (J i).subtype (ofOneDim k₀
            ((Units.map (φ.comp (IsLocalRing.residue R)).toMonoidHom).comp (μ i)))) := by
  obtain ⟨m, J, μ, c, hsum⟩ := k0_eq_sum_ind_oneDim_lift φ hζ ρ
  refine ⟨m, J, μ, c, ?_⟩
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  exact K0Rep.classOf_eq_of_equiv (indFunEquivInd (J i) _)

/-- **Modular Brauer Lifting Theorem directly over the residue field `k = ResidueField R`:** -/
theorem k0_eq_sum_ind_oneDim_lift_residueField
    {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {ℓ : ℕ} [Fact ℓ.Prime]
    [CharZero (FractionRing R)] [CharP (IsLocalRing.ResidueField R) ℓ]
    {G : Type*} [Group G] [Fintype G]
    {ζ : R} (hζ : IsPrimitiveRoot ζ (Fintype.card G))
    {V : Type*} [AddCommGroup V] [Module (IsLocalRing.ResidueField R) V]
    [FiniteDimensional (IsLocalRing.ResidueField R) V]
    (ρ : Representation (IsLocalRing.ResidueField R) G V) :
    ∃ (m : ℕ) (J : Fin m → Subgroup G) (μ : ∀ i, J i →* Rˣ) (c : Fin m → ℤ),
      K0Rep.classOf ρ =
        ∑ i : Fin m, c i • K0Rep.classOf
          (indFun (J i) (ofOneDim (IsLocalRing.ResidueField R)
            ((Units.map (IsLocalRing.residue R).toMonoidHom).comp (μ i)))) := by
    obtain ⟨m, J, μ, c, hsum⟩ :=
      k0_eq_sum_ind_oneDim_lift (RingHom.id (IsLocalRing.ResidueField R)) hζ ρ
    rw [RingHom.id_comp] at hsum
    exact ⟨m, J, μ, c, hsum⟩

end ModularBrauerLift

/-! ### Concrete Existence of a Cyclotomic DVR and Algebraically Closed Corollary -/

section ConcreteDVR

/-- **Existence of a Cyclotomic DVR:**
For every prime `ℓ` and every positive integer `m`, there exists a discrete valuation ring `R`
(the localization of the ring of integers of `ℚ(ζ_m)` at a maximal ideal above `(ℓ)`) whose
fraction field has characteristic `0`, whose residue field is finite of characteristic `ℓ`, and
which contains a primitive `m`-th root of unity. -/
theorem exists_dvr_with_roots_of_unity (ℓ m : ℕ) [Fact ℓ.Prime] (hm : 0 < m) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : IsDiscreteValuationRing R),
      CharZero (FractionRing R) ∧
      CharP (IsLocalRing.ResidueField R) ℓ ∧
      Finite (IsLocalRing.ResidueField R) ∧
      ∃ ζ : R, IsPrimitiveRoot ζ m := by
  have hℓ : ℓ.Prime := Fact.out
  have : NeZero m := ⟨hm.ne'⟩
  -- `(ℓ : 𝓞 (CyclotomicField.{0} m ℚ))` is not a unit (otherwise `1 / ℓ ∈ ℚ` is integral over `ℤ`).
  have hℓ_not_unit : ¬ IsUnit (ℓ : NumberField.RingOfIntegers (CyclotomicField.{0} m ℚ)) := by
    intro hu
    obtain ⟨u, hu_eq⟩ := hu
    let v : NumberField.RingOfIntegers (CyclotomicField.{0} m ℚ) := (u⁻¹ : (NumberField.RingOfIntegers (CyclotomicField.{0} m ℚ))ˣ)
    have hinv_int : IsIntegral ℤ (v : CyclotomicField.{0} m ℚ) := v.2
    have hval : (v : CyclotomicField.{0} m ℚ) = algebraMap ℚ (CyclotomicField.{0} m ℚ) ((ℓ : ℚ)⁻¹) := by
      have hmul : (ℓ : CyclotomicField.{0} m ℚ) * (v : CyclotomicField.{0} m ℚ) = 1 := by
        have h1 : (ℓ : NumberField.RingOfIntegers (CyclotomicField.{0} m ℚ)) * v = 1 := by
          rw [← hu_eq]; exact Units.mul_inv u
        simpa using congrArg (algebraMap (NumberField.RingOfIntegers (CyclotomicField.{0} m ℚ))
          (CyclotomicField.{0} m ℚ)) h1
      have hℓK_ne : (ℓ : CyclotomicField.{0} m ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
      apply mul_left_cancel₀ hℓK_ne
      rw [hmul, show (ℓ : CyclotomicField.{0} m ℚ) =
        algebraMap ℚ (CyclotomicField.{0} m ℚ) (ℓ : ℚ) from by simp, ← map_mul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hℓ.ne_zero), map_one]
    rw [hval] at hinv_int
    obtain ⟨p, hp_monic, hp_eval⟩ := hinv_int
    have hq_eval : Polynomial.aeval ((ℓ : ℚ)⁻¹) p = 0 := by
      apply (algebraMap ℚ (CyclotomicField.{0} m ℚ)).injective
      rw [map_zero, ← Polynomial.aeval_algebraMap_apply, Polynomial.aeval_def, hp_eval]
    -- Multiply `p(1 / ℓ) = 0` by `ℓ ^ p.natDegree` to get `ℓ ∣ 1` in `ℤ`.
    have hsum : (∑ i ∈ Finset.range (p.natDegree + 1),
        (p.coeff i : ℚ) * ((ℓ : ℚ)⁻¹) ^ i) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range] at hq_eval
      simpa using hq_eval
    have hmul_sum : (∑ i ∈ Finset.range (p.natDegree + 1),
        (p.coeff i : ℚ) * (ℓ : ℚ) ^ (p.natDegree - i)) = 0 := by
      have h1 := congrArg (fun x : ℚ => x * (ℓ : ℚ) ^ p.natDegree) hsum
      rw [zero_mul, Finset.sum_mul] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi_le : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [mul_assoc, inv_pow]
      congr 1
      have hℓq_ne : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
      rw [eq_inv_mul_iff_mul_eq₀ (pow_ne_zero i hℓq_ne), ← pow_add, Nat.add_sub_cancel' hi_le]
    have hZ_sum : (∑ i ∈ Finset.range (p.natDegree + 1),
        p.coeff i * (ℓ : ℤ) ^ (p.natDegree - i)) = 0 := by
      apply Int.cast_injective (α := ℚ)
      simpa using hmul_sum
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, hp_monic.coeff_natDegree] at hZ_sum
    have hℓ_dvd_sum : (ℓ : ℤ) ∣ ∑ i ∈ Finset.range p.natDegree,
        p.coeff i * (ℓ : ℤ) ^ (p.natDegree - i) := by
      refine Finset.dvd_sum fun i hi => ?_
      have hpos : 1 ≤ p.natDegree - i := by have := Finset.mem_range.mp hi; omega
      exact dvd_mul_of_dvd_right (dvd_pow_self (ℓ : ℤ) (by omega)) _
    have hℓ_dvd_1 : (ℓ : ℤ) ∣ 1 := by
      have h1 : (1 : ℤ) = -(∑ i ∈ Finset.range p.natDegree,
          p.coeff i * (ℓ : ℤ) ^ (p.natDegree - i)) := by linarith
      rw [h1]
      exact dvd_neg.mpr hℓ_dvd_sum
    exact hℓ.not_dvd_one (Int.natCast_dvd_natCast.mp hℓ_dvd_1)
  have hspan_ne : Ideal.span {(ℓ : NumberField.RingOfIntegers (CyclotomicField.{0} m ℚ))} ≠ ⊤ :=
    (Ideal.span_singleton_eq_top).not.mpr hℓ_not_unit
  obtain ⟨P, hP_max, hℓ_le_P⟩ := Ideal.exists_le_maximal
    (Ideal.span {(ℓ : NumberField.RingOfIntegers (CyclotomicField.{0} m ℚ))}) hspan_ne
  have hℓ_mem_P : (ℓ : NumberField.RingOfIntegers (CyclotomicField.{0} m ℚ)) ∈ P :=
    hℓ_le_P (Ideal.subset_span rfl)
  have hP_ne_bot : P ≠ ⊥ := by
    intro hbot
    have h0 : (ℓ : NumberField.RingOfIntegers (CyclotomicField.{0} m ℚ)) = 0 :=
      Ideal.mem_bot.mp (hbot ▸ hℓ_mem_P)
    exact (Nat.cast_ne_zero.mpr hℓ.ne_zero) h0
  have hR_dvr : IsDiscreteValuationRing (Localization.AtPrime P) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain
      (NumberField.RingOfIntegers (CyclotomicField.{0} m ℚ)) hP_ne_bot (Localization.AtPrime P)
  have hO_to_R_inj : Function.Injective
      (algebraMap (NumberField.RingOfIntegers (CyclotomicField.{0} m ℚ)) (Localization.AtPrime P)) :=
    IsLocalization.injective (Localization.AtPrime P) P.primeCompl_le_nonZeroDivisors
  have hmem_max : ∀ a : NumberField.RingOfIntegers (CyclotomicField.{0} m ℚ),
      algebraMap _ (Localization.AtPrime P) a ∈ IsLocalRing.maximalIdeal (Localization.AtPrime P) ↔
        a ∈ P := fun a => by
    have hunder : (IsLocalRing.maximalIdeal (Localization.AtPrime P)).under
        (NumberField.RingOfIntegers (CyclotomicField.{0} m ℚ)) = P :=
      IsLocalization.AtPrime.under_maximalIdeal (Localization.AtPrime P) P
    exact SetLike.ext_iff.mp hunder a
  have hCharZero_frac : CharZero (FractionRing (Localization.AtPrime P)) := by
    have hinj_tot : Function.Injective
        ((algebraMap (Localization.AtPrime P) (FractionRing (Localization.AtPrime P))).comp
          (algebraMap (NumberField.RingOfIntegers (CyclotomicField.{0} m ℚ))
            (Localization.AtPrime P))) :=
      (IsFractionRing.injective (Localization.AtPrime P)
        (FractionRing (Localization.AtPrime P))).comp hO_to_R_inj
    exact charZero_of_injective_algebraMap
      (R := NumberField.RingOfIntegers (CyclotomicField.{0} m ℚ))
      (A := FractionRing (Localization.AtPrime P))
      (by
        have hcomp : algebraMap (NumberField.RingOfIntegers (CyclotomicField.{0} m ℚ))
              (FractionRing (Localization.AtPrime P)) =
            (algebraMap (Localization.AtPrime P) (FractionRing (Localization.AtPrime P))).comp
              (algebraMap (NumberField.RingOfIntegers (CyclotomicField.{0} m ℚ))
                (Localization.AtPrime P)) :=
          IsScalarTower.algebraMap_eq _ _ _
        rw [hcomp]; exact hinj_tot)
  have hCharP_res : CharP (IsLocalRing.ResidueField (Localization.AtPrime P)) ℓ := by
    have hℓ_mem_max : (ℓ : Localization.AtPrime P) ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime P) := by
      rw [show (ℓ : Localization.AtPrime P) =
        algebraMap (NumberField.RingOfIntegers (CyclotomicField.{0} m ℚ))
          (Localization.AtPrime P) (ℓ : NumberField.RingOfIntegers (CyclotomicField.{0} m ℚ)) from
        (map_natCast (algebraMap _ _) ℓ).symm]
      exact (hmem_max _).mpr hℓ_mem_P
    have hℓ_res0 : (ℓ : IsLocalRing.ResidueField (Localization.AtPrime P)) = 0 := by
      rw [show (ℓ : IsLocalRing.ResidueField (Localization.AtPrime P)) =
        IsLocalRing.residue (Localization.AtPrime P) (ℓ : Localization.AtPrime P) from
        (map_natCast (IsLocalRing.residue _) ℓ).symm]
      exact (IsLocalRing.residue_eq_zero_iff _).mpr hℓ_mem_max
    have hrc_dvd : ringChar (IsLocalRing.ResidueField (Localization.AtPrime P)) ∣ ℓ :=
      ringChar.dvd hℓ_res0
    have hrc_ne1 : ringChar (IsLocalRing.ResidueField (Localization.AtPrime P)) ≠ 1 :=
      CharP.ringChar_ne_one
    have hrc_eq : ringChar (IsLocalRing.ResidueField (Localization.AtPrime P)) = ℓ :=
      (hℓ.eq_one_or_self_of_dvd _ hrc_dvd).resolve_left hrc_ne1
    rw [← hrc_eq]
    exact ringChar.charP (IsLocalRing.ResidueField (Localization.AtPrime P))
  -- Residue field `ResidueField (Localization.AtPrime P)` is a quotient of the finite ring `O ⧸ P`.
  have hFinite_res : Finite (IsLocalRing.ResidueField (Localization.AtPrime P)) := by
    have hOP_fin : Finite (NumberField.RingOfIntegers (CyclotomicField.{0} m ℚ) ⧸ P) :=
      Ring.HasFiniteQuotients.finiteQuotient hP_ne_bot
    let toRes : (NumberField.RingOfIntegers (CyclotomicField.{0} m ℚ) ⧸ P) →+*
        IsLocalRing.ResidueField (Localization.AtPrime P) :=
      Ideal.Quotient.lift P
        ((IsLocalRing.residue (Localization.AtPrime P)).comp
          (algebraMap (NumberField.RingOfIntegers (CyclotomicField.{0} m ℚ))
            (Localization.AtPrime P)))
        fun a ha => by
          simp only [RingHom.comp_apply]
          exact (IsLocalRing.residue_eq_zero_iff _).mpr ((hmem_max a).mpr ha)
    have hsurj : Function.Surjective toRes := by
      intro x
      obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective x
      obtain ⟨⟨a, s⟩, hr⟩ := IsLocalization.surj P.primeCompl r
      have hs_notP : (s : NumberField.RingOfIntegers (CyclotomicField.{0} m ℚ)) ∉ P := s.2
      obtain ⟨t, i, hiP, hti⟩ := hP_max.exists_inv hs_notP
      have hst_mem : (s : NumberField.RingOfIntegers (CyclotomicField.{0} m ℚ)) * t - 1 ∈ P := by
        have h1 : (s : NumberField.RingOfIntegers (CyclotomicField.{0} m ℚ)) * t - 1 = -i := by
          linear_combination hti
        rw [h1]
        exact P.neg_mem hiP
      refine ⟨Ideal.Quotient.mk P (a * t), ?_⟩
      change IsLocalRing.residue (Localization.AtPrime P)
          (algebraMap _ (Localization.AtPrime P) (a * t)) =
        IsLocalRing.residue (Localization.AtPrime P) r
      have hmul_eq : IsLocalRing.residue (Localization.AtPrime P)
            (algebraMap _ (Localization.AtPrime P) (s : NumberField.RingOfIntegers (CyclotomicField.{0} m ℚ))) *
          IsLocalRing.residue (Localization.AtPrime P)
            (algebraMap _ (Localization.AtPrime P) (a * t)) =
          IsLocalRing.residue (Localization.AtPrime P)
            (algebraMap _ (Localization.AtPrime P) (s : NumberField.RingOfIntegers (CyclotomicField.{0} m ℚ))) *
          IsLocalRing.residue (Localization.AtPrime P) r := by
        rw [← map_mul, ← map_mul, ← map_mul,
          mul_comm (algebraMap _ (Localization.AtPrime P) (s : NumberField.RingOfIntegers (CyclotomicField.{0} m ℚ))) r,
          hr]
        rw [show (s : NumberField.RingOfIntegers (CyclotomicField.{0} m ℚ)) * (a * t) =
            a * ((s : NumberField.RingOfIntegers (CyclotomicField.{0} m ℚ)) * t) by ring,
          map_mul, map_mul]
        have hst1 : IsLocalRing.residue (Localization.AtPrime P)
            (algebraMap _ (Localization.AtPrime P)
              ((s : NumberField.RingOfIntegers (CyclotomicField.{0} m ℚ)) * t)) = 1 := by
          have h0 : IsLocalRing.residue (Localization.AtPrime P)
              (algebraMap _ (Localization.AtPrime P)
                ((s : NumberField.RingOfIntegers (CyclotomicField.{0} m ℚ)) * t - 1)) = 0 :=
            (IsLocalRing.residue_eq_zero_iff _).mpr ((hmem_max _).mpr hst_mem)
          rw [map_sub, map_one, map_sub, map_one, sub_eq_zero] at h0
          exact h0
        rw [hst1, mul_one]
      have hs_res_ne : IsLocalRing.residue (Localization.AtPrime P)
          (algebraMap _ (Localization.AtPrime P)
            (s : NumberField.RingOfIntegers (CyclotomicField.{0} m ℚ))) ≠ 0 := by
        intro h0
        exact hs_notP ((hmem_max _).mp ((IsLocalRing.residue_eq_zero_iff _).mp h0))
      exact mul_left_cancel₀ hs_res_ne hmul_eq
    exact Finite.of_surjective toRes hsurj
  -- Obtain a primitive `m`-th root of unity in `CyclotomicField.{0} m ℚ`, descend to `O`, then push to `R`.
  have : NeZero (m : ℚ) := ⟨Nat.cast_ne_zero.mpr hm.ne'⟩
  have : IsCyclotomicExtension {m} ℚ (CyclotomicField.{0} m ℚ) :=
    CyclotomicField.isCyclotomicExtension m ℚ
  obtain ⟨ζK, hζK⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot (S := {m}) ℚ
    (CyclotomicField.{0} m ℚ) (Set.mem_singleton m) hm.ne'
  have hζK_int : IsIntegral ℤ ζK :=
    IsIntegral.of_pow hm (by rw [hζK.pow_eq_one]; exact isIntegral_one)
  let ζO : NumberField.RingOfIntegers (CyclotomicField.{0} m ℚ) := ⟨ζK, hζK_int⟩
  have hζO : IsPrimitiveRoot ζO m :=
    (IsPrimitiveRoot.coe_submonoidClass_iff (ζ := ζO) (k := m)).mp hζK
  let ζR : Localization.AtPrime P := algebraMap _ (Localization.AtPrime P) ζO
  have hζR : IsPrimitiveRoot ζR m :=
    ⟨by rw [← map_pow, hζO.pow_eq_one, map_one],
     fun l hl => hζO.dvd_of_pow_eq_one l (hO_to_R_inj (by rw [map_pow, map_one]; exact hl))⟩
  exact ⟨Localization.AtPrime P, inferInstance, inferInstance, hR_dvr, hCharZero_frac, hCharP_res,
    hFinite_res, ζR, hζR⟩

/-- **Modular Brauer Lifting Theorem over any Algebraically Closed Field `k₀` of characteristic `ℓ`:**
For any prime `ℓ`, any algebraically closed field `k₀` of characteristic `ℓ`, any finite group `G`,
and any finite-dimensional `k₀[G]`-module `ρ`, there exists a discrete valuation ring `R` of mixed
characteristic `(0, ℓ)` with a residue-field embedding `φ : ResidueField R →+* k₀` such that `[ρ]`
in `K0Rep k₀ G` is a `ℤ`-linear combination of induced 1-dimensional characters lifted to `Rˣ`. -/
theorem k0_eq_sum_ind_oneDim_lift_of_isAlgClosed
    {ℓ : ℕ} [Fact ℓ.Prime]
    {k₀ : Type*} [Field k₀] [CharP k₀ ℓ] [IsAlgClosed k₀]
    {G : Type*} [Group G] [Fintype G]
    {V : Type*} [AddCommGroup V] [Module k₀ V] [FiniteDimensional k₀ V]
    (ρ : Representation k₀ G V) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : IsDiscreteValuationRing R)
      (φ : IsLocalRing.ResidueField R →+* k₀)
      (m : ℕ) (J : Fin m → Subgroup G) (μ : ∀ i, J i →* Rˣ) (c : Fin m → ℤ),
      CharZero (FractionRing R) ∧
      CharP (IsLocalRing.ResidueField R) ℓ ∧
      K0Rep.classOf ρ =
        ∑ i : Fin m, c i • K0Rep.classOf
          (indFun (J i) (ofOneDim k₀
            ((Units.map (φ.comp (IsLocalRing.residue R)).toMonoidHom).comp (μ i)))) := by
  obtain ⟨R, hCR, hDom, hDVR, hCZ, hCP, hFin, ζ, hζ⟩ :=
    exists_dvr_with_roots_of_unity ℓ (Fintype.card G) Fintype.card_pos
  let k := IsLocalRing.ResidueField R
  let : Algebra (ZMod ℓ) k := (ZMod.castHom (dvd_refl ℓ) k).toAlgebra
  let : Algebra (ZMod ℓ) k₀ := (ZMod.castHom (dvd_refl ℓ) k₀).toAlgebra
  have : Module.Finite (ZMod ℓ) k := Module.Finite.of_finite
  have : Algebra.IsIntegral (ZMod ℓ) k := Algebra.IsIntegral.of_finite (ZMod ℓ) k
  have : Algebra.IsAlgebraic (ZMod ℓ) k := Algebra.IsIntegral.isAlgebraic
  let φ : k →+* k₀ := (IsAlgClosed.lift (R := ZMod ℓ) (S := k) (M := k₀)).toRingHom
  obtain ⟨m, J, μ, c, hsum⟩ := k0_eq_sum_ind_oneDim_lift φ hζ ρ
  exact ⟨R, hCR, hDom, hDVR, φ, m, J, μ, c, hCZ, hCP, hsum⟩

end ConcreteDVR

end ChowlaAndTwinPrimeOverFqT.Brauer
