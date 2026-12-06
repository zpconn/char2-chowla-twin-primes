import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Statements

/-!
# Universal Vandermonde / MDS inactive-pole bounds and Chowla threshold balance

This file develops two self-contained toolkits used in the characteristic-2 Chowla and
twin-prime proofs:

1. **Universal Vandermonde / MDS inactive-pole count bounds** over any finite field `F` and
   any field extension `L / F` (without assuming Galois closure of the evaluation set `S ⊆ L`):
   * `eq_of_eval_eq_on_finset`: interpolation uniqueness for polynomials of degree `< d`
     agreeing on at least `d` points of `L`.
   * `finrank_vanishingSubmodule_le`: `dim_F {g ∈ degreeLT F d | ∀ β ∈ T, g(β) = 0} ≤ d - |T|`,
     proved by base-changing an `F`-left-inverse matrix to `L` and factoring out
     `∏_{β ∈ T} (X - β)` in `L[X]`.
   * `ncard_degreeLT_eval_eq_on_finset_le`: fiber bound `≤ |F| ^ (d - |T|)` for fixed `T`.
   * `ncard_degreeLT_multi_hits_le`: multi-forbidden-value MDS bound
     `≤ |F| ^ (d - m) * b ^ m * Nat.choose |S| m` when each `β ∈ S` has at most `b` forbidden
     values (handles `b = 1` for Chowla / Sum 3 and `b = 3` for Twin Primes Sum 2).
   * `ncard_degreeLT_many_hits_le`: single-target MDS bound `≤ |F| ^ (d - m) * Nat.choose |S| m`.
   * `ncard_degreeLT_many_hits_comp_le`, `ncard_degreeLT_multi_hits_comp_le`: post-composition
     by any injective map `φ : L → L`.
   * `ncard_degreeLT_many_hits_pow_le`, `ncard_degreeLT_many_hits_sq_le`,
     `ncard_degreeLT_many_hits_pow_four_le`, `ncard_degreeLT_multi_hits_pow_le`:
     characteristic-2 Frobenius power variants `(p(β)) ^ (2 ^ r) = c β` (including `^ 2` and `^ 4`).
   * `ncard_monicOfDegree_multi_hits_le`, `ncard_monicOfDegree_many_hits_le`:
     monic degree-`d` polynomial variants obtained by subtracting `X ^ d`.

2. **Chowla threshold exponential balance** converting `q > chowlaThreshold k` (`k ≥ 1`) into
   strict exponential decay parameters `η ∈ (0, 1 / 4)` and `δ > 0`:
   * `chowlaBeta α := 2 * α ^ α / (α - 1) ^ (α - 1)`: strict monotonicity and continuity on
     `(1, ∞)`, with `chowlaBeta (2 * k) ^ 2 = chowlaThreshold k` and `64 ≤ chowlaThreshold k`.
   * `sum_two_pow_mul_choose_le`: sharp binomial-sum bound
     `∑ r ≤ D, 2 ^ r * choose K r ≤ (D + 1) * 2 ^ D * choose K D` for `2 * D ≤ K`.
   * `two_pow_mul_choose_le_chowlaBeta_pow` and `sum_two_pow_mul_choose_le_chowlaBeta_pow`:
     elementary Chernoff / entropy upper bound in terms of `chowlaBeta`.
   * `exists_chowla_slack` and `chowla_threshold_balance`: simultaneous strict exponential
     decay for both the active-pole binomial sum and the inactive-pole MDS bound.
-/

set_option autoImplicit false

namespace ChowlaAndTwinPrimeOverFqT

open scoped Polynomial

/-! ## §1. Universal Vandermonde / MDS inactive-pole count bounds -/

section VandermondeMDS

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-- **Interpolation uniqueness:** two polynomials in `F[X]` of degree `< d` that agree on a
finite subset `S ⊆ L` of cardinality `≥ d` are equal. -/
theorem eq_of_eval_eq_on_finset {p₁ p₂ : F[X]} {d : ℕ} {S : Finset L}
    (hp₁ : p₁.degree < (d : ℕ)) (hp₂ : p₂.degree < (d : ℕ))
    (hd : d ≤ S.card)
    (heq : ∀ β ∈ S, p₁.eval₂ (algebraMap F L) β = p₂.eval₂ (algebraMap F L) β) :
    p₁ = p₂ := by
  classical
  by_contra hne
  have hg_ne : p₁ - p₂ ≠ 0 := sub_ne_zero.mpr hne
  have hdeg_lt : (p₁ - p₂).degree < (d : ℕ) :=
    lt_of_le_of_lt (Polynomial.degree_sub_le p₁ p₂) (max_lt hp₁ hp₂)
  have hnatDeg_lt : (p₁ - p₂).natDegree < d := by
    rwa [Polynomial.degree_eq_natDegree hg_ne, Nat.cast_lt] at hdeg_lt
  set gL : L[X] := (p₁ - p₂).map (algebraMap F L)
  have hgL_ne : gL ≠ 0 := by
    intro h0
    apply hg_ne
    exact Polynomial.map_injective (algebraMap F L) (algebraMap F L).injective (by simpa [gL] using h0)
  have hgL_deg : gL.natDegree = (p₁ - p₂).natDegree :=
    Polynomial.natDegree_map_eq_of_injective (algebraMap F L).injective (p₁ - p₂)
  have hsub : S ⊆ gL.roots.toFinset := by
    intro β hβ
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hgL_ne, Polynomial.IsRoot.def,
      Polynomial.eval_map, Polynomial.eval₂_sub, heq β hβ, sub_self]
  have hcard1 : S.card ≤ gL.roots.toFinset.card := Finset.card_le_card hsub
  have hcard2 : gL.roots.toFinset.card ≤ gL.roots.card := Multiset.toFinset_card_le gL.roots
  have hcard3 : gL.roots.card ≤ gL.natDegree := Polynomial.card_roots' gL
  omega

/-- The `F`-subspace of polynomials of degree `< d` in `F[X]` vanishing at every point of
`T ⊆ L`. -/
def vanishingSubmodule (F L : Type*) [Field F] [Field L] [Algebra F L]
    (d : ℕ) (T : Finset L) : Submodule F F[X] where
  carrier := {p : F[X] | p.degree < (d : ℕ) ∧ ∀ β ∈ T, p.eval₂ (algebraMap F L) β = 0}
  add_mem' {p q} hp hq :=
    ⟨lt_of_le_of_lt (Polynomial.degree_add_le p q) (max_lt hp.1 hq.1),
      fun β hβ ↦ by rw [Polynomial.eval₂_add, hp.2 β hβ, hq.2 β hβ, add_zero]⟩
  zero_mem' := ⟨by simp, fun _ _ ↦ by simp⟩
  smul_mem' c p hp :=
    ⟨lt_of_le_of_lt (Polynomial.degree_smul_le c p) hp.1,
      fun β hβ ↦ by rw [Polynomial.smul_eq_C_mul, Polynomial.eval₂_mul, hp.2 β hβ, mul_zero]⟩

lemma vanishingSubmodule_le_degreeLT (d : ℕ) (T : Finset L) :
    vanishingSubmodule F L d T ≤ Polynomial.degreeLT F d :=
  fun _ hp ↦ Polynomial.mem_degreeLT.mpr hp.1

private lemma prod_X_sub_C_monic (T : Finset L) :
    (∏ β ∈ T, (Polynomial.X - Polynomial.C β)).Monic :=
  Polynomial.monic_prod_of_monic T _ fun β _ ↦ Polynomial.monic_X_sub_C β

private lemma prod_X_sub_C_natDegree (T : Finset L) :
    (∏ β ∈ T, (Polynomial.X - Polynomial.C β)).natDegree = T.card := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hm1 : (Polynomial.X - Polynomial.C a).Monic := Polynomial.monic_X_sub_C a
    have hm2 : (∏ β ∈ s, (Polynomial.X - Polynomial.C β)).Monic := prod_X_sub_C_monic s
    rw [Polynomial.natDegree_mul hm1.ne_zero hm2.ne_zero, Polynomial.natDegree_X_sub_C, ih]
    omega

private lemma prod_X_sub_C_dvd_of_isRoot {T : Finset L} {g : L[X]}
    (hg : ∀ β ∈ T, g.IsRoot β) :
    (∏ β ∈ T, (Polynomial.X - Polynomial.C β)) ∣ g := by
  refine Finset.prod_dvd_of_coprime ?_ fun β hβ ↦ Polynomial.dvd_iff_isRoot.mpr (hg β hβ)
  intro a _ b _ hab
  refine ⟨Polynomial.C (b - a)⁻¹, -Polynomial.C (b - a)⁻¹, ?_⟩
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  calc
    Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C a) +
        -Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C b)
      = Polynomial.C (b - a)⁻¹ * ((Polynomial.X - Polynomial.C a) - (Polynomial.X - Polynomial.C b)) := by
          ring
    _ = Polynomial.C (b - a)⁻¹ * Polynomial.C (b - a) := by
          congr 1
          rw [map_sub]
          ring
    _ = Polynomial.C ((b - a)⁻¹ * (b - a)) := by rw [← map_mul]
    _ = 1 := by rw [inv_mul_cancel₀ hne, map_one]

private lemma card_le_of_basis_vanishingSubmodule {d r : ℕ} {T : Finset L}
    (hTd : T.card ≤ d)
    (b : Module.Basis (Fin r) F (vanishingSubmodule F L d T)) :
    r ≤ d - T.card := by
  classical
  let ι : F →+* L := algebraMap F L
  let M : Matrix (Fin d) (Fin r) F := fun j i ↦ (b i).1.coeff j
  have hM_ker : LinearMap.ker M.mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    have hpoly_zero : (∑ i : Fin r, c i • (b i).1) = 0 := by
      ext k
      rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero]
      by_cases hk : k < d
      · have hcj : (M.mulVec c) ⟨k, hk⟩ = 0 := congrFun hc ⟨k, hk⟩
        simpa [M, Matrix.mulVec, dotProduct, mul_comm] using hcj
      · refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hbi_deg : (b i).1.degree < (d : ℕ) := (b i).2.1
        have hlt : (b i).1.degree < (k : ℕ) :=
          lt_of_lt_of_le hbi_deg (Nat.cast_le.mpr (Nat.le_of_not_lt hk))
        rw [Polynomial.coeff_smul, smul_eq_mul, Polynomial.coeff_eq_zero_of_degree_lt hlt, mul_zero]
    have hsum_zero : (∑ i : Fin r, c i • b i) = 0 := by
      apply Subtype.ext
      simpa using hpoly_zero
    exact funext fun i ↦ Fintype.linearIndependent_iff.mp b.linearIndependent c hsum_zero i
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective M.mulVecLin hM_ker
  let N : Matrix (Fin r) (Fin d) F := LinearMap.toMatrix' g
  have hNM : N * M = 1 := by
    apply Matrix.toLin'.injective
    change (N * M).mulVecLin = (1 : Matrix (Fin r) (Fin r) F).mulVecLin
    rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_one]
    have hN : N.mulVecLin = g := Matrix.toLin'_toMatrix' g
    rw [hN]
    exact hg
  have hNM_L : N.map ι * M.map ι = 1 := by
    rw [← Matrix.map_mul, hNM, Matrix.map_one ι (map_zero ι) (map_one ι)]
  have hML_inj : ∀ c : Fin r → L, (M.map ι).mulVec c = 0 → c = 0 := by
    intro c hc
    calc
      c = (1 : Matrix (Fin r) (Fin r) L).mulVec c := (Matrix.one_mulVec c).symm
      _ = (N.map ι * M.map ι).mulVec c := by rw [hNM_L]
      _ = (N.map ι).mulVec ((M.map ι).mulVec c) := (Matrix.mulVec_mulVec c _ _).symm
      _ = 0 := by rw [hc, Matrix.mulVec_zero]
  set P : L[X] := ∏ β ∈ T, (Polynomial.X - Polynomial.C β)
  have hP_monic : P.Monic := prod_X_sub_C_monic T
  have hP_ne : P ≠ 0 := hP_monic.ne_zero
  have hP_deg : P.natDegree = T.card := prod_X_sub_C_natDegree T
  have hdvd : ∀ i : Fin r, P ∣ (b i).1.map ι := fun i ↦ by
    apply prod_X_sub_C_dvd_of_isRoot
    intro β hβ
    rw [Polynomial.IsRoot.def, Polynomial.eval_map]
    exact (b i).2.2 β hβ
  choose q hq using hdvd
  have hq_mem : ∀ i : Fin r, q i ∈ Polynomial.degreeLT L (d - T.card) := by
    intro i
    rw [Polynomial.mem_degreeLT]
    by_cases hqi : q i = 0
    · simp [hqi]
    · have hw_ne : (b i).1.map ι ≠ 0 := by
        rw [hq i]
        exact mul_ne_zero hP_ne hqi
      have hbi_deg : (b i).1.degree < (d : ℕ) := (b i).2.1
      have hw_deg : ((b i).1.map ι).degree < (d : ℕ) :=
        lt_of_le_of_lt Polynomial.degree_map_le hbi_deg
      have hw_natDeg : ((b i).1.map ι).natDegree < d := by
        rwa [Polynomial.degree_eq_natDegree hw_ne, Nat.cast_lt] at hw_deg
      have hmul_deg : ((b i).1.map ι).natDegree = T.card + (q i).natDegree := by
        rw [hq i, Polynomial.natDegree_mul hP_ne hqi, hP_deg]
      rw [Polynomial.degree_eq_natDegree hqi, Nat.cast_lt]
      omega
  let q' : Fin r → Polynomial.degreeLT L (d - T.card) := fun i ↦ ⟨q i, hq_mem i⟩
  have hq'_li : LinearIndependent L q' := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum_q : (∑ i : Fin r, c i • q i) = 0 := by
      simpa [q'] using congrArg Subtype.val hc
    have hsum_w : (∑ i : Fin r, c i • (b i).1.map ι) = 0 := by
      calc
        ∑ i : Fin r, c i • (b i).1.map ι
          = ∑ i : Fin r, c i • (P * q i) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [hq i]
        _ = P * ∑ i : Fin r, c i • q i := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Algebra.mul_smul_comm]
        _ = 0 := by rw [hsum_q, mul_zero]
    have hmulVec : (M.map ι).mulVec c = 0 := by
      ext j
      have hcoeff := congrArg (fun p : L[X] ↦ p.coeff j) hsum_w
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_smul, smul_eq_mul,
        Polynomial.coeff_map, Polynomial.coeff_zero] at hcoeff
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
      simpa [M, mul_comm] using hcoeff
    exact fun i ↦ congrFun (hML_inj c hmulVec) i
  have : Module.Finite L (Polynomial.degreeLT L (d - T.card)) :=
    (Polynomial.degreeLTEquiv L (d - T.card)).symm.finiteDimensional
  have hcard_le : Fintype.card (Fin r) ≤ Module.finrank L (Polynomial.degreeLT L (d - T.card)) :=
    hq'_li.fintype_card_le_finrank
  have hfinrank_deg : Module.finrank L (Polynomial.degreeLT L (d - T.card)) = d - T.card := by
    rw [(Polynomial.degreeLTEquiv L (d - T.card)).finrank_eq, Module.finrank_fin_fun]
  simpa [Fintype.card_fin, hfinrank_deg] using hcard_le

/-- Over any field extension `L / F`, the `F`-dimension of the space of polynomials of degree
`< d` vanishing on a finite set `T ⊆ L` is at most `d - T.card`. -/
theorem finrank_vanishingSubmodule_le (d : ℕ) (T : Finset L) :
    Module.finrank F (vanishingSubmodule F L d T) ≤ d - T.card := by
  have : FiniteDimensional F (Polynomial.degreeLT F d) :=
    (Polynomial.degreeLTEquiv F d).symm.finiteDimensional
  have : FiniteDimensional F (vanishingSubmodule F L d T) :=
    Submodule.finiteDimensional_of_le (vanishingSubmodule_le_degreeLT d T)
  have : Module.Free F (vanishingSubmodule F L d T) :=
    Module.Free.of_divisionRing F (vanishingSubmodule F L d T)
  by_cases hTd : T.card ≤ d
  · exact card_le_of_basis_vanishingSubmodule hTd (Module.finBasis F (vanishingSubmodule F L d T))
  · have hbot : vanishingSubmodule F L d T = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro p hp
      exact eq_of_eval_eq_on_finset (S := T) hp.1 (by simp) (by omega) fun β hβ ↦ by
        simpa using hp.2 β hβ
    rw [hbot, finrank_bot]
    exact Nat.zero_le _

/-- The set `{p : F[X] | p.degree < d}` is finite when `F` is finite. -/
lemma finite_degreeLT [Finite F] (d : ℕ) :
    {p : F[X] | p.degree < (d : ℕ)}.Finite := by
  have : Finite (Polynomial.degreeLT F d) :=
    Finite.of_equiv _ (Polynomial.degreeLTEquiv F d).symm.toEquiv
  have hsub : {p : F[X] | p.degree < (d : ℕ)} = (Polynomial.degreeLT F d : Set F[X]) := by
    ext p
    exact (Polynomial.mem_degreeLT).symm
  rw [hsub]
  exact Set.toFinite _

/-- **Fiber bound:** for any fixed finite subset `T ⊆ L` and target function `f : L → L`,
there are at most `|F| ^ (d - T.card)` polynomials `p ∈ F[X]` of degree `< d` satisfying
`p(β) = f β` for all `β ∈ T`. -/
theorem ncard_degreeLT_eval_eq_on_finset_le [Finite F]
    (T : Finset L) (f : L → L) (d : ℕ) :
    Set.ncard {p : F[X] | p.degree < (d : ℕ) ∧
        ∀ β ∈ T, p.eval₂ (algebraMap F L) β = f β} ≤
      Nat.card F ^ (d - T.card) := by
  set A : Set F[X] :=
    {p : F[X] | p.degree < (d : ℕ) ∧ ∀ β ∈ T, p.eval₂ (algebraMap F L) β = f β}
  by_cases hA : A.Nonempty
  · obtain ⟨p₀, hp₀_deg, hp₀_eq⟩ := hA
    set K := vanishingSubmodule F L d T
    have hK_fin_set : (K : Set F[X]).Finite :=
      (finite_degreeLT (F := F) d).subset fun _ hp ↦ hp.1
    have : Finite K := hK_fin_set.to_subtype
    let φ : A → K := fun p ↦
      ⟨p.1 - p₀,
        lt_of_le_of_lt (Polynomial.degree_sub_le p.1 p₀) (max_lt p.2.1 hp₀_deg),
        fun β hβ ↦ by
          rw [Polynomial.eval₂_sub, p.2.2 β hβ, hp₀_eq β hβ, sub_self]⟩
    have hφ_inj : Function.Injective φ := by
      intro p₁ p₂ h
      apply Subtype.ext
      have hsub : p₁.1 - p₀ = p₂.1 - p₀ := congrArg Subtype.val h
      exact sub_left_inj.mp hsub
    have hcard_le : Nat.card A ≤ Nat.card K := Nat.card_le_card_of_injective φ hφ_inj
    have hncard_le : A.ncard ≤ Nat.card K := by
      rw [← Nat.card_coe_set_eq]
      exact hcard_le
    have : FiniteDimensional F (Polynomial.degreeLT F d) :=
      (Polynomial.degreeLTEquiv F d).symm.finiteDimensional
    have hfinK : Module.Finite F K :=
      Submodule.finiteDimensional_of_le (vanishingSubmodule_le_degreeLT d T)
    have hK_card : Nat.card K = Nat.card F ^ Module.finrank F K :=
      @Module.natCard_eq_pow_finrank F K _ _ _ hfinK
    calc
      A.ncard ≤ Nat.card K := hncard_le
      _ = Nat.card F ^ Module.finrank F K := hK_card
      _ ≤ Nat.card F ^ (d - T.card) :=
          Nat.pow_le_pow_right Nat.card_pos (finrank_vanishingSubmodule_le d T)
  · rw [Set.not_nonempty_iff_eq_empty.mp hA, Set.ncard_empty]
    exact Nat.zero_le _

private lemma ncard_biUnion_finset_le {α β : Type*} [DecidableEq α]
    (s : Finset α) (f : α → Set β) :
    (⋃ a ∈ s, f a).ncard ≤ ∑ a ∈ s, (f a).ncard := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)

/-- **Multi-forbidden-value MDS bound:** given a finite set `S ⊆ L` and a family of forbidden
value sets `forb : L → Finset L` each of size `≤ b` on `S`, the number of polynomials
`p ∈ F[X]` of degree `< d` hitting `forb β` at least `m` times on `S` is at most
`|F| ^ (d - m) * b ^ m * Nat.choose S.card m`. -/
theorem ncard_degreeLT_multi_hits_le [Finite F] [DecidableEq L]
    (S : Finset L) (forb : L → Finset L) (b d m : ℕ)
    (hb : ∀ β ∈ S, (forb β).card ≤ b) :
    Set.ncard {p : F[X] | p.degree < (d : ℕ) ∧
        m ≤ (S.filter fun β ↦ p.eval₂ (algebraMap F L) β ∈ forb β).card} ≤
      Nat.card F ^ (d - m) * b ^ m * Nat.choose S.card m := by
  classical
  set E : Set F[X] :=
    {p : F[X] | p.degree < (d : ℕ) ∧
      m ≤ (S.filter fun β ↦ p.eval₂ (algebraMap F L) β ∈ forb β).card}
  let fiber (T : Finset L) (g : T → L) : Set F[X] :=
    {p : F[X] | p.degree < (d : ℕ) ∧
      ∀ β ∈ T, p.eval₂ (algebraMap F L) β = if h : β ∈ T then g ⟨β, h⟩ else 0}
  let choiceSet (T : Finset L) : Finset (T → L) := Fintype.piFinset fun β : T ↦ forb β.1
  have hcover : E ⊆ ⋃ T ∈ S.powersetCard m, ⋃ g ∈ choiceSet T, fiber T g := by
    intro p ⟨hp_deg, hp_card⟩
    obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hp_card
    have hTS : T ⊆ S := hT_sub.trans (Finset.filter_subset _ S)
    have hT_mem : T ∈ S.powersetCard m := Finset.mem_powersetCard.mpr ⟨hTS, hT_card⟩
    let g : T → L := fun β ↦ p.eval₂ (algebraMap F L) β.1
    have hg_mem : g ∈ choiceSet T := by
      rw [Fintype.mem_piFinset]
      intro β
      exact (Finset.mem_filter.mp (hT_sub β.2)).2
    refine Set.mem_biUnion hT_mem (Set.mem_biUnion hg_mem ⟨hp_deg, ?_⟩)
    intro β hβ
    simp [g, hβ]
  have hfin_fiber : ∀ (T : Finset L) (g : T → L), (fiber T g).Finite := fun T g ↦
    (finite_degreeLT (F := F) d).subset fun p hp ↦ hp.1
  have hfin_union : (⋃ T ∈ S.powersetCard m, ⋃ g ∈ choiceSet T, fiber T g).Finite :=
    (S.powersetCard m).finite_toSet.biUnion fun T _ ↦
      (choiceSet T).finite_toSet.biUnion fun g _ ↦ hfin_fiber T g
  calc
    E.ncard ≤ (⋃ T ∈ S.powersetCard m, ⋃ g ∈ choiceSet T, fiber T g).ncard :=
      Set.ncard_le_ncard hcover hfin_union
    _ ≤ ∑ T ∈ S.powersetCard m, (⋃ g ∈ choiceSet T, fiber T g).ncard :=
      ncard_biUnion_finset_le _ _
    _ ≤ ∑ T ∈ S.powersetCard m, (Nat.card F ^ (d - m) * b ^ m) := by
      refine Finset.sum_le_sum fun T hT ↦ ?_
      have hTS : T ⊆ S := (Finset.mem_powersetCard.mp hT).1
      have hTm : T.card = m := (Finset.mem_powersetCard.mp hT).2
      have hchoice_card : (choiceSet T).card ≤ b ^ m := by
        rw [Fintype.card_piFinset]
        calc
          ∏ β : T, (forb β.1).card ≤ ∏ _β : T, b :=
            Finset.prod_le_prod fun β _ ↦ hb β.1 (hTS β.2)
          _ = b ^ Fintype.card T := by simp
          _ = b ^ m := by rw [Fintype.card_coe, hTm]
      calc
        (⋃ g ∈ choiceSet T, fiber T g).ncard
          ≤ ∑ g ∈ choiceSet T, (fiber T g).ncard := ncard_biUnion_finset_le _ _
        _ ≤ ∑ _g ∈ choiceSet T, Nat.card F ^ (d - m) := by
            refine Finset.sum_le_sum fun g _ ↦ ?_
            rw [← hTm]
            exact ncard_degreeLT_eval_eq_on_finset_le T (fun β ↦ if h : β ∈ T then g ⟨β, h⟩ else 0) d
        _ = (choiceSet T).card * Nat.card F ^ (d - m) := by simp
        _ ≤ b ^ m * Nat.card F ^ (d - m) := Nat.mul_le_mul_right _ hchoice_card
        _ = Nat.card F ^ (d - m) * b ^ m := mul_comm _ _
    _ = (S.powersetCard m).card * (Nat.card F ^ (d - m) * b ^ m) := by simp
    _ = Nat.card F ^ (d - m) * b ^ m * Nat.choose S.card m := by
      rw [Finset.card_powersetCard, mul_comm]

/-- **Core MDS count bound:** given a finite set `S ⊆ L` and a target function `c : L → L`,
the number of polynomials `p ∈ F[X]` of degree `< d` hitting `c β` at least `m` times on `S`
is at most `|F| ^ (d - m) * Nat.choose S.card m`. -/
theorem ncard_degreeLT_many_hits_le [Finite F] [DecidableEq L]
    (S : Finset L) (c : L → L) (d m : ℕ) :
    Set.ncard {p : F[X] | p.degree < (d : ℕ) ∧
        m ≤ (S.filter fun β ↦ p.eval₂ (algebraMap F L) β = c β).card} ≤
      Nat.card F ^ (d - m) * Nat.choose S.card m := by
  have h := ncard_degreeLT_multi_hits_le (F := F) S (fun β ↦ {c β}) 1 d m (fun _ _ ↦ by simp)
  simpa using h

/-- **Injective post-composition multi-hit MDS bound:** post-composing evaluation with any
injective map `φ : L → L` preserves the multi-forbidden-value MDS bound. -/
theorem ncard_degreeLT_multi_hits_comp_le [Finite F] [DecidableEq L]
    {φ : L → L} (hφ : Function.Injective φ)
    (S : Finset L) (forb : L → Finset L) (b d m : ℕ)
    (hb : ∀ β ∈ S, (forb β).card ≤ b) :
    Set.ncard {p : F[X] | p.degree < (d : ℕ) ∧
        m ≤ (S.filter fun β ↦ φ (p.eval₂ (algebraMap F L) β) ∈ forb β).card} ≤
      Nat.card F ^ (d - m) * b ^ m * Nat.choose S.card m := by
  classical
  let preimg (y : L) : Finset L := if h : ∃ a : L, φ a = y then {h.choose} else ∅
  let forb' (β : L) : Finset L := (forb β).biUnion preimg
  have hpre_card : ∀ y : L, (preimg y).card ≤ 1 := by
    intro y
    dsimp [preimg]
    split_ifs <;> simp
  have hforb'_card : ∀ β ∈ S, (forb' β).card ≤ b := by
    intro β hβ
    calc
      (forb' β).card ≤ ∑ y ∈ forb β, (preimg y).card := Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ forb β, 1 := Finset.sum_le_sum fun y _ ↦ hpre_card y
      _ = (forb β).card := by simp
      _ ≤ b := hb β hβ
  have hmem_iff : ∀ (x β : L), φ x ∈ forb β ↔ x ∈ forb' β := by
    intro x β
    simp only [forb', Finset.mem_biUnion]
    constructor
    · intro hx
      refine ⟨φ x, hx, ?_⟩
      have hex : ∃ a : L, φ a = φ x := ⟨x, rfl⟩
      simp only [preimg, hex, ↓reduceDIte, Finset.mem_singleton]
      exact hφ hex.choose_spec.symm
    · rintro ⟨y, hy, hx⟩
      dsimp [preimg] at hx
      split_ifs at hx with hex
      · rw [Finset.mem_singleton] at hx
        rwa [hx, hex.choose_spec]
      · simp at hx
  have hset :
      {p : F[X] | p.degree < (d : ℕ) ∧
          m ≤ (S.filter fun β ↦ φ (p.eval₂ (algebraMap F L) β) ∈ forb β).card} =
        {p : F[X] | p.degree < (d : ℕ) ∧
          m ≤ (S.filter fun β ↦ p.eval₂ (algebraMap F L) β ∈ forb' β).card} := by
    ext p
    refine and_congr_right fun _ ↦ ?_
    rw [Finset.filter_congr fun β _ ↦ hmem_iff (p.eval₂ (algebraMap F L) β) β]
  rw [hset]
  exact ncard_degreeLT_multi_hits_le (F := F) S forb' b d m hforb'_card

/-- **Injective post-composition single-target MDS bound:** post-composing evaluation with any
injective map `φ : L → L` preserves the MDS bound `|F| ^ (d - m) * Nat.choose S.card m`. -/
theorem ncard_degreeLT_many_hits_comp_le [Finite F] [DecidableEq L]
    {φ : L → L} (hφ : Function.Injective φ)
    (S : Finset L) (c : L → L) (d m : ℕ) :
    Set.ncard {p : F[X] | p.degree < (d : ℕ) ∧
        m ≤ (S.filter fun β ↦ φ (p.eval₂ (algebraMap F L) β) = c β).card} ≤
      Nat.card F ^ (d - m) * Nat.choose S.card m := by
  have h := ncard_degreeLT_multi_hits_comp_le (F := F) hφ S (fun β ↦ {c β}) 1 d m
    (fun _ _ ↦ by simp)
  simpa using h

/-- In characteristic 2, raising to the `2 ^ r`-th power is injective on any field extension `L / F`. -/
lemma pow_two_pow_injective_of_charTwo [CharP F 2] (r : ℕ) :
    Function.Injective (fun x : L ↦ x ^ (2 ^ r)) := by
  have hcharL : CharP L 2 :=
    (RingHom.charP_iff_charP (algebraMap F L) 2).mp inferInstance
  have htwo : (2 : L) = 0 := CharP.cast_eq_zero L 2
  have hsq : Function.Injective (fun x : L ↦ x ^ 2) := by
    intro x y hxy
    dsimp only at hxy
    have hdiff : (x - y) ^ 2 = 0 := by
      have : (x - y) ^ 2 = x ^ 2 - 2 * x * y + y ^ 2 := by ring
      rw [this, htwo, zero_mul, zero_mul, sub_zero, hxy]
      have : y ^ 2 + y ^ 2 = 2 * y ^ 2 := by ring
      rw [this, htwo, zero_mul]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hdiff)
  induction r with
  | zero =>
    intro x y hxy
    simpa using hxy
  | succ r ih =>
    have heq : (fun x : L ↦ x ^ (2 ^ (r + 1))) = (fun y : L ↦ y ^ 2) ∘ (fun x : L ↦ x ^ (2 ^ r)) := by
      funext x
      simp [pow_succ, pow_mul]
    rw [heq]
    exact hsq.comp ih

/-- **Characteristic-2 Frobenius-power MDS bound:** over a finite field `F` of characteristic 2,
for any `r : ℕ`, the number of `p ∈ F[X]` of degree `< d` satisfying `(p(β)) ^ (2 ^ r) = c β`
at least `m` times on `S` is at most `|F| ^ (d - m) * Nat.choose S.card m`. -/
theorem ncard_degreeLT_many_hits_pow_le [Finite F] [CharP F 2] [DecidableEq L]
    (r : ℕ) (S : Finset L) (c : L → L) (d m : ℕ) :
    Set.ncard {p : F[X] | p.degree < (d : ℕ) ∧
        m ≤ (S.filter fun β ↦ (p.eval₂ (algebraMap F L) β) ^ (2 ^ r) = c β).card} ≤
      Nat.card F ^ (d - m) * Nat.choose S.card m :=
  ncard_degreeLT_many_hits_comp_le (F := F) (pow_two_pow_injective_of_charTwo (F := F) (L := L) r)
    S c d m

/-- **Characteristic-2 square MDS bound:** the `r = 1` (`^ 2`) specialization of
`ncard_degreeLT_many_hits_pow_le`. -/
theorem ncard_degreeLT_many_hits_sq_le [Finite F] [CharP F 2] [DecidableEq L]
    (S : Finset L) (c : L → L) (d m : ℕ) :
    Set.ncard {p : F[X] | p.degree < (d : ℕ) ∧
        m ≤ (S.filter fun β ↦ (p.eval₂ (algebraMap F L) β) ^ 2 = c β).card} ≤
      Nat.card F ^ (d - m) * Nat.choose S.card m := by
  simpa using ncard_degreeLT_many_hits_pow_le (F := F) 1 S c d m

/-- **Characteristic-2 fourth-power MDS bound:** the `r = 2` (`^ 4`) specialization of
`ncard_degreeLT_many_hits_pow_le`. -/
theorem ncard_degreeLT_many_hits_pow_four_le [Finite F] [CharP F 2] [DecidableEq L]
    (S : Finset L) (c : L → L) (d m : ℕ) :
    Set.ncard {p : F[X] | p.degree < (d : ℕ) ∧
        m ≤ (S.filter fun β ↦ (p.eval₂ (algebraMap F L) β) ^ 4 = c β).card} ≤
      Nat.card F ^ (d - m) * Nat.choose S.card m := by
  simpa using ncard_degreeLT_many_hits_pow_le (F := F) 2 S c d m

/-- **Characteristic-2 Frobenius-power multi-hit MDS bound:** for any `r : ℕ`, the number of
`p ∈ F[X]` of degree `< d` satisfying `(p(β)) ^ (2 ^ r) ∈ forb β` at least `m` times on `S`
is at most `|F| ^ (d - m) * b ^ m * Nat.choose S.card m`. -/
theorem ncard_degreeLT_multi_hits_pow_le [Finite F] [CharP F 2] [DecidableEq L]
    (r : ℕ) (S : Finset L) (forb : L → Finset L) (b d m : ℕ)
    (hb : ∀ β ∈ S, (forb β).card ≤ b) :
    Set.ncard {p : F[X] | p.degree < (d : ℕ) ∧
        m ≤ (S.filter fun β ↦ (p.eval₂ (algebraMap F L) β) ^ (2 ^ r) ∈ forb β).card} ≤
      Nat.card F ^ (d - m) * b ^ m * Nat.choose S.card m :=
  ncard_degreeLT_multi_hits_comp_le (F := F) (pow_two_pow_injective_of_charTwo (F := F) (L := L) r)
    S forb b d m hb

/-- **Monic-polynomial multi-hit MDS bound:** for monic polynomials `f ∈ monicOfDegree F d`,
shifting by `X ^ d` reduces to `degreeLT F d`, yielding the same bound
`|F| ^ (d - m) * b ^ m * Nat.choose S.card m`. -/
theorem ncard_monicOfDegree_multi_hits_le [Finite F] [DecidableEq L]
    (S : Finset L) (forb : L → Finset L) (b d m : ℕ)
    (hb : ∀ β ∈ S, (forb β).card ≤ b) :
    Set.ncard {f : F[X] | f ∈ monicOfDegree F d ∧
        m ≤ (S.filter fun β ↦ f.eval₂ (algebraMap F L) β ∈ forb β).card} ≤
      Nat.card F ^ (d - m) * b ^ m * Nat.choose S.card m := by
  let forb' (β : L) : Finset L := (forb β).image (fun y ↦ y - β ^ d)
  have hforb'_card : ∀ β ∈ S, (forb' β).card ≤ b := fun β hβ ↦
    Finset.card_image_le.trans (hb β hβ)
  set A : Set F[X] :=
    {f : F[X] | f ∈ monicOfDegree F d ∧
      m ≤ (S.filter fun β ↦ f.eval₂ (algebraMap F L) β ∈ forb β).card}
  set B : Set F[X] :=
    {p : F[X] | p.degree < (d : ℕ) ∧
      m ≤ (S.filter fun β ↦ p.eval₂ (algebraMap F L) β ∈ forb' β).card}
  have hB_fin : B.Finite := (finite_degreeLT (F := F) d).subset fun _ hp ↦ hp.1
  have hmaps : Set.MapsTo (fun f : F[X] ↦ f - Polynomial.X ^ d) A B := by
    intro f ⟨hf_monic, hf_card⟩
    refine ⟨?_, ?_⟩
    · have hdeg_f : f.degree = (d : ℕ) := by
        rw [Polynomial.degree_eq_natDegree hf_monic.1.ne_zero, hf_monic.2]
      have hdeg_X : (Polynomial.X ^ d : F[X]).degree = (d : ℕ) := Polynomial.degree_X_pow d
      rw [← hdeg_f]
      exact Polynomial.degree_sub_lt_left (hdeg_f.trans hdeg_X.symm) hf_monic.1.ne_zero
        (by rw [hf_monic.1.leadingCoeff, (Polynomial.monic_X_pow d).leadingCoeff])
    · have hfilt :
          (S.filter fun β ↦ f.eval₂ (algebraMap F L) β ∈ forb β) =
            (S.filter fun β ↦ (f - Polynomial.X ^ d).eval₂ (algebraMap F L) β ∈ forb' β) := by
        refine Finset.filter_congr fun β _ ↦ ?_
        rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow]
        simp only [forb', Finset.mem_image]
        constructor
        · intro hy
          exact ⟨f.eval₂ (algebraMap F L) β, hy, rfl⟩
        · rintro ⟨y, hy, heq⟩
          rwa [sub_left_inj.mp heq] at hy
      rwa [← hfilt]
  have hinj : Set.InjOn (fun f : F[X] ↦ f - Polynomial.X ^ d) A := fun f₁ _ f₂ _ h ↦
    sub_left_inj.mp h
  calc
    A.ncard ≤ B.ncard := Set.ncard_le_ncard_of_injOn _ hmaps hinj hB_fin
    _ ≤ Nat.card F ^ (d - m) * b ^ m * Nat.choose S.card m :=
        ncard_degreeLT_multi_hits_le (F := F) S forb' b d m hforb'_card

/-- **Monic-polynomial single-target MDS bound:** the `b = 1` specialization of
`ncard_monicOfDegree_multi_hits_le`. -/
theorem ncard_monicOfDegree_many_hits_le [Finite F] [DecidableEq L]
    (S : Finset L) (c : L → L) (d m : ℕ) :
    Set.ncard {f : F[X] | f ∈ monicOfDegree F d ∧
        m ≤ (S.filter fun β ↦ f.eval₂ (algebraMap F L) β = c β).card} ≤
      Nat.card F ^ (d - m) * Nat.choose S.card m := by
  have h := ncard_monicOfDegree_multi_hits_le (F := F) S (fun β ↦ {c β}) 1 d m
    (fun _ _ ↦ by simp)
  simpa using h

end VandermondeMDS

/-! ## §2. Chowla threshold exponential balance -/

section ChowlaThresholdBalance

/-- The continuous exponential base `β(α) = 2 * α ^ α / (α - 1) ^ (α - 1)` for `α > 1`,
satisfying `chowlaBeta (2 * k) ^ 2 = chowlaThreshold k` for every `k ≥ 1`. -/
noncomputable def chowlaBeta (α : ℝ) : ℝ :=
  2 * α ^ α / (α - 1) ^ (α - 1)

lemma chowlaBeta_pos {α : ℝ} (hα : 1 < α) : 0 < chowlaBeta α := by
  unfold chowlaBeta
  have h0 : 0 < α := by linarith
  have h1 : 0 < α - 1 := by linarith
  positivity

lemma chowlaBeta_eq_two_mul_exp {α : ℝ} (hα : 1 < α) :
    chowlaBeta α = 2 * Real.exp (α * Real.log α - (α - 1) * Real.log (α - 1)) := by
  unfold chowlaBeta
  have h0 : 0 < α := by linarith
  have h1 : 0 < α - 1 := by linarith
  rw [Real.rpow_def_of_pos h0, Real.rpow_def_of_pos h1, mul_div_assoc, ← Real.exp_sub,
    mul_comm (Real.log α) α, mul_comm (Real.log (α - 1)) (α - 1)]

lemma chowlaBeta_two : chowlaBeta 2 = 8 := by
  unfold chowlaBeta
  norm_num

/-- `chowlaBeta (2 * k) ^ 2 = chowlaThreshold k` for every `k ≥ 1`. -/
theorem chowlaBeta_two_mul_sq {k : ℕ} (hk : 1 ≤ k) :
    chowlaBeta (2 * (k : ℝ)) ^ 2 = chowlaThreshold k := by
  unfold chowlaBeta chowlaThreshold
  have hk0 : (0 : ℝ) < 2 * (k : ℝ) := by positivity
  have hk1 : (0 : ℝ) < 2 * (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hexp1 : (2 * (k : ℝ)) ^ (2 * (k : ℝ)) = (2 * (k : ℝ)) ^ (2 * k) := by
    rw [← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  have hexp2 : (2 * (k : ℝ) - 1) ^ (2 * (k : ℝ) - 1) = (2 * (k : ℝ) - 1) ^ (2 * k - 1) := by
    rw [← Real.rpow_natCast]
    congr 1
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hexp1, hexp2, div_pow, mul_pow, ← pow_mul, ← pow_mul]
  have h4k1 : (2 * k) * 2 = 4 * k := by omega
  have h4k2 : (2 * k - 1) * 2 = 4 * k - 2 := by omega
  rw [h4k1, h4k2]
  norm_num

/-- `chowlaBeta` is strictly increasing on `(1, ∞)`. -/
theorem chowlaBeta_strictMonoOn : StrictMonoOn chowlaBeta (Set.Ioi (1 : ℝ)) := by
  let g : ℝ → ℝ := fun x ↦ x * Real.log x - (x - 1) * Real.log (x - 1)
  have hg_deriv : ∀ x ∈ Set.Ioi (1 : ℝ), HasDerivAt g (Real.log x - Real.log (x - 1)) x := by
    intro x hx
    have hx0 : x ≠ 0 := by linarith [Set.mem_Ioi.mp hx]
    have hx1 : x - 1 ≠ 0 := by linarith [Set.mem_Ioi.mp hx]
    have h1 : HasDerivAt (fun t : ℝ ↦ t * Real.log t) (1 * Real.log x + x * x⁻¹) x :=
      (hasDerivAt_id x).mul (Real.hasDerivAt_log hx0)
    have hsub : HasDerivAt (fun t : ℝ ↦ t - 1) 1 x := (hasDerivAt_id x).sub_const 1
    have h2 : HasDerivAt (fun t : ℝ ↦ (t - 1) * Real.log (t - 1))
        (1 * Real.log (x - 1) + (x - 1) * (1 / (x - 1))) x :=
      hsub.mul (hsub.log hx1)
    have hdiff := h1.sub h2
    convert hdiff using 1
    rw [one_div, mul_inv_cancel₀ hx0, mul_inv_cancel₀ hx1]
    ring
  have hg_cont : ContinuousOn g (Set.Ioi (1 : ℝ)) := fun x hx ↦
    (hg_deriv x hx).continuousAt.continuousWithinAt
  have hg_mono : StrictMonoOn g (Set.Ioi (1 : ℝ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi (1 : ℝ)) hg_cont fun x hx ↦ ?_
    rw [interior_Ioi] at hx
    rw [(hg_deriv x hx).deriv]
    have h0 : 0 < x - 1 := by linarith [Set.mem_Ioi.mp hx]
    have hlt : x - 1 < x := by linarith
    exact sub_pos.mpr (Real.log_lt_log h0 hlt)
  intro x hx y hy hxy
  rw [chowlaBeta_eq_two_mul_exp hx, chowlaBeta_eq_two_mul_exp hy]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (hg_mono hx hy hxy)) (by norm_num)

/-- `chowlaBeta` is continuous on `(1, ∞)`. -/
theorem chowlaBeta_continuousOn : ContinuousOn chowlaBeta (Set.Ioi (1 : ℝ)) := by
  have h1 : ContinuousOn (fun x : ℝ ↦ 2 * Real.exp (x * Real.log x - (x - 1) * Real.log (x - 1)))
      (Set.Ioi (1 : ℝ)) := by
    refine continuousOn_const.mul (Real.continuous_exp.comp_continuousOn ?_)
    have hx_ne : ∀ x ∈ Set.Ioi (1 : ℝ), x ≠ 0 := fun x hx ↦ by linarith [Set.mem_Ioi.mp hx]
    have hx1_ne : ∀ x ∈ Set.Ioi (1 : ℝ), x - 1 ≠ 0 := fun x hx ↦ by linarith [Set.mem_Ioi.mp hx]
    refine (continuousOn_id.mul (Real.continuousOn_log.mono fun x hx ↦ hx_ne x hx)).sub ?_
    exact (continuousOn_id.sub continuousOn_const).mul
      (Real.continuousOn_log.comp (continuousOn_id.sub continuousOn_const) fun x hx ↦ hx1_ne x hx)
  exact h1.congr fun x hx ↦ chowlaBeta_eq_two_mul_exp hx

/-- For every `k ≥ 1`, `chowlaThreshold k ≥ 64`. -/
theorem sixty_four_le_chowlaThreshold {k : ℕ} (hk : 1 ≤ k) :
    (64 : ℝ) ≤ chowlaThreshold k := by
  rw [← chowlaBeta_two_mul_sq hk]
  have h2le : (2 : ℝ) ≤ 2 * (k : ℝ) := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hβ : (8 : ℝ) ≤ chowlaBeta (2 * (k : ℝ)) := by
    rw [← chowlaBeta_two]
    exact chowlaBeta_strictMonoOn.monotoneOn (show (1 : ℝ) < 2 by norm_num)
      (show (1 : ℝ) < 2 * (k : ℝ) by linarith) h2le
  nlinarith

/-- For every `k ≥ 1`, `4 < chowlaThreshold k`. -/
theorem four_lt_chowlaThreshold {k : ℕ} (hk : 1 ≤ k) :
    (4 : ℝ) < chowlaThreshold k :=
  lt_of_lt_of_le (by norm_num) (sixty_four_le_chowlaThreshold hk)

/-- For `k ≥ 1` and `q > chowlaThreshold k`, `chowlaBeta (2 * k) < √q`. -/
theorem chowlaBeta_lt_sqrt {k : ℕ} (hk : 1 ≤ k) {q : ℝ} (hq : chowlaThreshold k < q) :
    chowlaBeta (2 * (k : ℝ)) < Real.sqrt q := by
  have hpos : 0 < chowlaBeta (2 * (k : ℝ)) := by
    apply chowlaBeta_pos
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  rw [Real.lt_sqrt hpos.le, chowlaBeta_two_mul_sq hk]
  exact hq

/-- Monotonicity step for `r ↦ 2 ^ r * Nat.choose K r` when `3 * r + 1 ≤ 2 * K` (in particular
for `r < D` and `2 * D ≤ K`). -/
lemma two_pow_mul_choose_le_succ {K r : ℕ} (h : 3 * r + 1 ≤ 2 * K) :
    2 ^ r * Nat.choose K r ≤ 2 ^ (r + 1) * Nat.choose K (r + 1) := by
  have hmul : (2 ^ r * Nat.choose K r) * (r + 1) ≤ (2 ^ (r + 1) * Nat.choose K (r + 1)) * (r + 1) := by
    have hrec : Nat.choose K (r + 1) * (r + 1) = Nat.choose K r * (K - r) := by
      simpa [mul_comm] using Nat.choose_succ_right_eq K r
    calc
      (2 ^ r * Nat.choose K r) * (r + 1)
        = 2 ^ r * Nat.choose K r * (r + 1) := rfl
      _ ≤ 2 ^ r * Nat.choose K r * (2 * (K - r)) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = 2 ^ (r + 1) * (Nat.choose K r * (K - r)) := by ring
      _ = 2 ^ (r + 1) * (Nat.choose K (r + 1) * (r + 1)) := by rw [← hrec]
      _ = (2 ^ (r + 1) * Nat.choose K (r + 1)) * (r + 1) := by ring
  exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos r)

/-- **Sharp binomial-sum bound (in `ℕ`):** when `2 * D ≤ K`, the `r = D` term is the largest
term of `∑ r ≤ D, 2 ^ r * choose K r`. -/
lemma sum_two_pow_mul_choose_le_nat {K D : ℕ} (hKD : 2 * D ≤ K) :
    ∑ r ∈ Finset.range (D + 1), 2 ^ r * Nat.choose K r ≤
      (D + 1) * 2 ^ D * Nat.choose K D := by
  have hmono : ∀ r ≤ D, 2 ^ r * Nat.choose K r ≤ 2 ^ D * Nat.choose K D := by
    intro r hr
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hr
    induction t with
    | zero => simp
    | succ t ih =>
      have hle : r + t ≤ r + (t + 1) := by omega
      have h1 : 2 ^ r * Nat.choose K r ≤ 2 ^ (r + t) * Nat.choose K (r + t) :=
        ih (by omega) (by omega)
      have h2 : 2 ^ (r + t) * Nat.choose K (r + t) ≤
          2 ^ (r + t + 1) * Nat.choose K (r + t + 1) :=
        two_pow_mul_choose_le_succ (by omega)
      simpa [Nat.add_assoc] using h1.trans h2
  calc
    ∑ r ∈ Finset.range (D + 1), 2 ^ r * Nat.choose K r
      ≤ ∑ _r ∈ Finset.range (D + 1), 2 ^ D * Nat.choose K D :=
        Finset.sum_le_sum fun r hr ↦ hmono r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
    _ = (D + 1) * (2 ^ D * Nat.choose K D) := by simp
    _ = (D + 1) * 2 ^ D * Nat.choose K D := by ring

/-- **Sharp binomial-sum bound (in `ℝ`):** for `2 * D ≤ K`,
`∑ r ∈ Finset.range (D + 1), 2 ^ r * choose K r ≤ (D + 1) * 2 ^ D * choose K D`. -/
theorem sum_two_pow_mul_choose_le {K D : ℕ} (hKD : 2 * D ≤ K) :
    ∑ r ∈ Finset.range (D + 1), (2 : ℝ) ^ r * (Nat.choose K r : ℝ) ≤
      (D + 1 : ℝ) * (2 : ℝ) ^ D * (Nat.choose K D : ℝ) := by
  exact_mod_cast sum_two_pow_mul_choose_le_nat hKD

/-- Elementary Chernoff / binomial bound: for `D ≤ K` and `x ∈ [0, 1]`,
`choose K D * x ^ D * (1 - x) ^ (K - D) ≤ 1`. -/
theorem choose_mul_pow_le_one (K D : ℕ) (hD : D ≤ K) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (Nat.choose K D : ℝ) * x ^ D * (1 - x) ^ (K - D) ≤ 1 := by
  have hmem : D ∈ Finset.range (K + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hD)
  calc
    (Nat.choose K D : ℝ) * x ^ D * (1 - x) ^ (K - D)
      = x ^ D * (1 - x) ^ (K - D) * (Nat.choose K D : ℝ) := by ring
    _ ≤ ∑ r ∈ Finset.range (K + 1), x ^ r * (1 - x) ^ (K - r) * (Nat.choose K r : ℝ) :=
        Finset.single_le_sum (f := fun r ↦ x ^ r * (1 - x) ^ (K - r) * (Nat.choose K r : ℝ))
          (fun r _ ↦ by
            have : 0 ≤ 1 - x := sub_nonneg.mpr hx1
            positivity) hmem
    _ = (x + (1 - x)) ^ K := (add_pow x (1 - x) K).symm
    _ = 1 := by ring

/-- Optimal-parameter binomial bound: for `1 ≤ D < K`,
`choose K D ≤ (K / D) ^ D * (K / (K - D)) ^ (K - D)`. -/
theorem choose_le_ratio_pow {K D : ℕ} (hD : 1 ≤ D) (hDK : D < K) :
    (Nat.choose K D : ℝ) ≤
      ((K : ℝ) / D) ^ D * ((K : ℝ) / ((K - D : ℕ) : ℝ)) ^ (K - D) := by
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hKDpos : (0 : ℝ) < ((K - D : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt hDK
  set x : ℝ := (D : ℝ) / (K : ℝ)
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := (div_le_one hKpos).mpr (by exact_mod_cast hDK.le)
  have h1mx : 1 - x = ((K - D : ℕ) : ℝ) / (K : ℝ) := by
    rw [Nat.cast_sub hDK.le]
    dsimp [x]
    field_simp [hKpos.ne']
  have hchern := choose_mul_pow_le_one K D hDK.le hx0 hx1
  rw [h1mx] at hchern
  have hprod_pos : 0 < x ^ D * (((K - D : ℕ) : ℝ) / (K : ℝ)) ^ (K - D) := by positivity
  have hinv : (x ^ D * (((K - D : ℕ) : ℝ) / (K : ℝ)) ^ (K - D))⁻¹ =
      ((K : ℝ) / D) ^ D * ((K : ℝ) / ((K - D : ℕ) : ℝ)) ^ (K - D) := by
    rw [mul_inv, ← inv_pow, ← inv_pow, inv_div, inv_div]
  calc
    (Nat.choose K D : ℝ)
      = ((Nat.choose K D : ℝ) * x ^ D * (((K - D : ℕ) : ℝ) / (K : ℝ)) ^ (K - D)) *
          (x ^ D * (((K - D : ℕ) : ℝ) / (K : ℝ)) ^ (K - D))⁻¹ := by
        rw [mul_assoc (Nat.choose K D : ℝ), mul_assoc, mul_inv_cancel₀ hprod_pos.ne', mul_one]
    _ ≤ 1 * (x ^ D * (((K - D : ℕ) : ℝ) / (K : ℝ)) ^ (K - D))⁻¹ :=
        mul_le_mul_of_nonneg_right hchern (inv_nonneg.mpr hprod_pos.le)
    _ = ((K : ℝ) / D) ^ D * ((K : ℝ) / ((K - D : ℕ) : ℝ)) ^ (K - D) := by
        rw [one_mul, hinv]

/-- Entropy bound in terms of `chowlaBeta`: if `1 < α`, `D = 0 ∨ D < K`, and `K ≤ α * D`, then
`2 ^ D * choose K D ≤ chowlaBeta α ^ D`. -/
theorem two_pow_mul_choose_le_chowlaBeta_pow {K D : ℕ} {α : ℝ}
    (hα : 1 < α) (hDK : D = 0 ∨ D < K) (hK : (K : ℝ) ≤ α * D) :
    (2 : ℝ) ^ D * (Nat.choose K D : ℝ) ≤ chowlaBeta α ^ D := by
  rcases hDK with rfl | hDK
  · simp
  · have hD : 1 ≤ D := by
      by_contra h
      have hD0 : D = 0 := by omega
      subst hD0
      simp only [Nat.cast_zero, mul_zero] at hK
      have hKpos : (0 : ℝ) < K := by exact_mod_cast hDK
      linarith
    have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
    set γ : ℝ := (K : ℝ) / (D : ℝ)
    have hγ1 : 1 < γ := (one_lt_div hDpos).mpr (by exact_mod_cast hDK)
    have hγ_le : γ ≤ α := (div_le_iff₀ hDpos).mpr hK
    have hγ0 : 0 < γ := by linarith
    have hγm1 : 0 < γ - 1 := by linarith
    have hKD_cast : ((K - D : ℕ) : ℝ) = (γ - 1) * D := by
      rw [Nat.cast_sub hDK.le]
      dsimp [γ]
      field_simp [hDpos.ne']
    have hratio : ((K : ℝ) / ((K - D : ℕ) : ℝ)) = γ / (γ - 1) := by
      rw [hKD_cast]
      dsimp [γ]
      field_simp [hDpos.ne', hγm1.ne']
    have hpow_eq :
        ((K : ℝ) / D) ^ D * ((K : ℝ) / ((K - D : ℕ) : ℝ)) ^ (K - D) =
          (γ ^ γ / (γ - 1) ^ (γ - 1)) ^ D := by
      rw [hratio, ← Real.rpow_natCast γ D, ← Real.rpow_natCast (γ / (γ - 1)) (K - D),
        hKD_cast, Real.rpow_mul (div_nonneg hγ0.le hγm1.le),
        ← Real.mul_rpow hγ0.le (Real.rpow_nonneg (div_nonneg hγ0.le hγm1.le) _),
        Real.rpow_natCast]
      congr 1
      rw [Real.div_rpow hγ0.le hγm1.le, mul_div_assoc', ← Real.rpow_one_add' hγ0.le (by linarith)]
      ring_nf
    have hstep1 : (2 : ℝ) ^ D * (Nat.choose K D : ℝ) ≤ chowlaBeta γ ^ D := by
      calc
        (2 : ℝ) ^ D * (Nat.choose K D : ℝ)
          ≤ (2 : ℝ) ^ D * (((K : ℝ) / D) ^ D * ((K : ℝ) / ((K - D : ℕ) : ℝ)) ^ (K - D)) :=
            mul_le_mul_of_nonneg_left (choose_le_ratio_pow hD hDK) (by positivity)
        _ = (2 : ℝ) ^ D * (γ ^ γ / (γ - 1) ^ (γ - 1)) ^ D := by rw [hpow_eq]
        _ = (2 * (γ ^ γ / (γ - 1) ^ (γ - 1))) ^ D := by rw [← mul_pow]
        _ = chowlaBeta γ ^ D := by rw [chowlaBeta, mul_div_assoc]
    have hβ_le : chowlaBeta γ ≤ chowlaBeta α :=
      chowlaBeta_strictMonoOn.monotoneOn hγ1 hα hγ_le
    exact hstep1.trans (pow_le_pow_left₀ (chowlaBeta_pos hγ1).le hβ_le D)

/-- Combined binomial-sum + `chowlaBeta` upper bound: for `1 < α`, `2 * D ≤ K`, and `K ≤ α * D`,
`∑ r ∈ Finset.range (D + 1), 2 ^ r * choose K r ≤ (D + 1) * chowlaBeta α ^ D`. -/
theorem sum_two_pow_mul_choose_le_chowlaBeta_pow {K D : ℕ} {α : ℝ}
    (hα : 1 < α) (hKD : 2 * D ≤ K) (hK : (K : ℝ) ≤ α * D) :
    ∑ r ∈ Finset.range (D + 1), (2 : ℝ) ^ r * (Nat.choose K r : ℝ) ≤
      (D + 1 : ℝ) * chowlaBeta α ^ D := by
  have hDK : D = 0 ∨ D < K := by omega
  calc
    ∑ r ∈ Finset.range (D + 1), (2 : ℝ) ^ r * (Nat.choose K r : ℝ)
      ≤ (D + 1 : ℝ) * (2 : ℝ) ^ D * (Nat.choose K D : ℝ) := sum_two_pow_mul_choose_le hKD
    _ = (D + 1 : ℝ) * ((2 : ℝ) ^ D * (Nat.choose K D : ℝ)) := by ring
    _ ≤ (D + 1 : ℝ) * chowlaBeta α ^ D :=
      mul_le_mul_of_nonneg_left (two_pow_mul_choose_le_chowlaBeta_pow hα hDK hK) (by positivity)

/-- **Chowla slack parameter extraction:** from `q > chowlaThreshold k` (`k ≥ 1`), produce
explicit positive parameters `η ∈ (0, 1 / 4)` and `δ > 0` (`4 * δ < η`) such that:
1. `chowlaBeta (2 * k / (1 - η)) < q ^ ((1 - η) / 2 - 8 * δ)`,
2. `chowlaBeta (2 * k / (1 - η)) ^ (1 - η) * q ^ (-(1 - η) / 2) < q ^ (-4 * δ)`,
3. `(4 : ℝ) < q ^ (1 - η - 4 * δ)`. -/
theorem exists_chowla_slack (k : ℕ) (hk : 1 ≤ k) {q : ℝ} (hq : chowlaThreshold k < q) :
    ∃ η : ℝ, 0 < η ∧ η < 1 / 4 ∧
      ∃ δ : ℝ, 0 < δ ∧ 4 * δ < η ∧
        chowlaBeta (2 * (k : ℝ) / (1 - η)) < q ^ ((1 - η) / 2 - 8 * δ) ∧
        chowlaBeta (2 * (k : ℝ) / (1 - η)) ^ (1 - η) * q ^ (-(1 - η) / 2) < q ^ (-4 * δ) ∧
        (4 : ℝ) < q ^ (1 - η - 4 * δ) := by
  have h64 : (64 : ℝ) < q := lt_of_le_of_lt (sixty_four_le_chowlaThreshold hk) hq
  have hq1 : (1 : ℝ) < q := by linarith
  have hq0 : (0 : ℝ) < q := by linarith
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  -- Define `f η := chowlaBeta (2 * k / (1 - η)) - q ^ ((1 - η) / 2)`; at `η = 0`, `f 0 < 0`.
  let f : ℝ → ℝ := fun η ↦ chowlaBeta (2 * (k : ℝ) / (1 - η)) - q ^ ((1 - η) / 2)
  have hf0 : f 0 < 0 := by
    dsimp [f]
    rw [sub_zero, div_one, ← Real.sqrt_eq_rpow]
    exact sub_neg.mpr (chowlaBeta_lt_sqrt hk hq)
  have hf_cont : ContinuousAt f 0 := by
    have hdiv_cont : ContinuousAt (fun η : ℝ ↦ 2 * (k : ℝ) / (1 - η)) 0 :=
      continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by norm_num)
    have hdiv0 : (1 : ℝ) < 2 * (k : ℝ) / (1 - (0 : ℝ)) := by linarith
    have hβ_cont : ContinuousAt (fun η : ℝ ↦ chowlaBeta (2 * (k : ℝ) / (1 - η))) 0 :=
      ContinuousAt.comp (g := chowlaBeta) (f := fun η : ℝ ↦ 2 * (k : ℝ) / (1 - η))
        (chowlaBeta_continuousOn.continuousAt (Ioi_mem_nhds hdiv0)) hdiv_cont
    have hpow_cont : ContinuousAt (fun η : ℝ ↦ q ^ ((1 - η) / 2)) 0 :=
      (Real.continuousAt_const_rpow hq0.ne').comp
        ((continuousAt_const.sub continuousAt_id).div_const 2)
    exact hβ_cont.sub hpow_cont
  have hnhds : {η : ℝ | f η < 0} ∈ nhds (0 : ℝ) :=
    hf_cont.preimage_mem_nhds (Iio_mem_nhds hf0)
  rw [Metric.mem_nhds_iff] at hnhds
  obtain ⟨ε, hε_pos, hε_sub⟩ := hnhds
  set η : ℝ := min (1 / 8) (ε / 2)
  have hη_pos : 0 < η := lt_min (by norm_num) (half_pos hε_pos)
  have hη_lt : η < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hη_ball : η ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hη_pos]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε_pos)
  have hfη : f η < 0 := hε_sub hη_ball
  have hβ_lt : chowlaBeta (2 * (k : ℝ) / (1 - η)) < q ^ ((1 - η) / 2) := sub_neg.mp hfη
  have hα_gt : (1 : ℝ) < 2 * (k : ℝ) / (1 - η) := by
    have h1m : 0 < 1 - η := by linarith
    rw [one_lt_div h1m]
    linarith
  have hβ_pos : 0 < chowlaBeta (2 * (k : ℝ) / (1 - η)) := chowlaBeta_pos hα_gt
  -- Now choose `δ > 0` small enough by continuity of `δ ↦ q ^ ((1 - η) / 2 - 8 * δ)` at `0`.
  let g : ℝ → ℝ := fun δ ↦ q ^ ((1 - η) / 2 - 8 * δ)
  have hg_cont : ContinuousAt g 0 :=
    (Real.continuousAt_const_rpow hq0.ne').comp
      (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
  have hg0 : chowlaBeta (2 * (k : ℝ) / (1 - η)) < g 0 := by
    simpa [g] using hβ_lt
  have hg_nhds : {δ : ℝ | chowlaBeta (2 * (k : ℝ) / (1 - η)) < g δ} ∈ nhds (0 : ℝ) :=
    hg_cont.preimage_mem_nhds (Ioi_mem_nhds hg0)
  rw [Metric.mem_nhds_iff] at hg_nhds
  obtain ⟨r, hr_pos, hr_sub⟩ := hg_nhds
  set δ : ℝ := min (min (r / 2) (η / 8)) (1 / 16)
  have hδ_pos : 0 < δ := lt_min (lt_min (half_pos hr_pos) (by linarith)) (by norm_num)
  have h4δ_lt_η : 4 * δ < η := by
    have h1 : δ ≤ η / 8 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hδ_ball : δ ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
    exact lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hr_pos)
  have hineq1 : chowlaBeta (2 * (k : ℝ) / (1 - η)) < q ^ ((1 - η) / 2 - 8 * δ) :=
    hr_sub hδ_ball
  have hineq2 : chowlaBeta (2 * (k : ℝ) / (1 - η)) ^ (1 - η) * q ^ (-(1 - η) / 2) <
      q ^ (-4 * δ) := by
    have h1m_pos : 0 < 1 - η := by linarith
    have h1m_gt : (1 / 2 : ℝ) < 1 - η := by linarith
    have hbase_lt : chowlaBeta (2 * (k : ℝ) / (1 - η)) * q ^ (-(1 / 2 : ℝ)) < q ^ (-8 * δ) := by
      have hpow_le : q ^ ((1 - η) / 2 - 8 * δ) < q ^ ((1 / 2 : ℝ) - 8 * δ) :=
        Real.rpow_lt_rpow_of_exponent_lt hq1 (by linarith)
      have hlt' : chowlaBeta (2 * (k : ℝ) / (1 - η)) < q ^ ((1 / 2 : ℝ) - 8 * δ) :=
        hineq1.trans hpow_le
      calc
        chowlaBeta (2 * (k : ℝ) / (1 - η)) * q ^ (-(1 / 2 : ℝ))
          < q ^ ((1 / 2 : ℝ) - 8 * δ) * q ^ (-(1 / 2 : ℝ)) :=
            mul_lt_mul_of_pos_right hlt' (Real.rpow_pos_of_pos hq0 _)
        _ = q ^ (((1 / 2 : ℝ) - 8 * δ) + -(1 / 2 : ℝ)) := (Real.rpow_add hq0 _ _).symm
        _ = q ^ (-8 * δ) := by ring_nf
    calc
      chowlaBeta (2 * (k : ℝ) / (1 - η)) ^ (1 - η) * q ^ (-(1 - η) / 2)
        = chowlaBeta (2 * (k : ℝ) / (1 - η)) ^ (1 - η) * (q ^ (-(1 / 2 : ℝ))) ^ (1 - η) := by
            rw [← Real.rpow_mul hq0.le, show -(1 / 2 : ℝ) * (1 - η) = -(1 - η) / 2 by ring]
      _ = (chowlaBeta (2 * (k : ℝ) / (1 - η)) * q ^ (-(1 / 2 : ℝ))) ^ (1 - η) :=
            (Real.mul_rpow hβ_pos.le (Real.rpow_pos_of_pos hq0 _).le).symm
      _ < (q ^ (-8 * δ)) ^ (1 - η) :=
            Real.rpow_lt_rpow (by positivity) hbase_lt h1m_pos
      _ = q ^ (-8 * δ * (1 - η)) := (Real.rpow_mul hq0.le _ _).symm
      _ < q ^ (-4 * δ) :=
            Real.rpow_lt_rpow_of_exponent_lt hq1 (by nlinarith)
  have hineq3 : (4 : ℝ) < q ^ (1 - η - 4 * δ) := by
    have hδ_le : δ ≤ 1 / 16 := min_le_right _ _
    have hexp_ge : (1 / 2 : ℝ) ≤ 1 - η - 4 * δ := by linarith
    have h8_lt : (8 : ℝ) < q ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, Real.lt_sqrt (by norm_num)]
      linarith
    have hle : q ^ (1 / 2 : ℝ) ≤ q ^ (1 - η - 4 * δ) :=
      Real.rpow_le_rpow_of_exponent_le hq1.le hexp_ge
    linarith
  exact ⟨η, hη_pos, hη_lt, δ, hδ_pos, h4δ_lt_η, hineq1, hineq2, hineq3⟩

/-- **Chowla threshold exponential balance:** from `q > chowlaThreshold k` (`k ≥ 1`), produce
explicit positive parameters `η ∈ (0, 1 / 4)` and `δ > 0` (`4 * δ < η`) yielding exponential
decay `q ^ (-4 * δ * D)` simultaneously for:
1. the active-pole binomial sum `(∑ r ≤ D', 2 ^ r * choose K r) * q ^ (-D' / 2)` whenever
   `2 * D' ≤ K`, `K ≤ 2 * k * D`, and `(1 - η) * D ≤ D'`;
2. the inactive-pole MDS fraction `2 ^ N * q ^ (-m)` (and hence `choose N m * q ^ (-m)`)
   whenever `N ≤ 2 * D` and `(1 - η) * D ≤ m`. -/
theorem chowla_threshold_balance (k : ℕ) (hk : 1 ≤ k) {q : ℝ} (hq : chowlaThreshold k < q) :
    ∃ η : ℝ, 0 < η ∧ η < 1 / 4 ∧
      ∃ δ : ℝ, 0 < δ ∧ 4 * δ < η ∧
        (∀ D D' K : ℕ, 2 * D' ≤ K → (K : ℝ) ≤ 2 * (k : ℝ) * D → (1 - η) * D ≤ D' →
          (∑ r ∈ Finset.range (D' + 1), (2 : ℝ) ^ r * (Nat.choose K r : ℝ)) *
              q ^ (-(D' : ℝ) / 2) ≤
            (D' + 1 : ℝ) * q ^ (-4 * δ * D)) ∧
        (∀ D N m : ℕ, N ≤ 2 * D → (1 - η) * D ≤ m →
          (2 : ℝ) ^ N * q ^ (-(m : ℝ)) ≤ q ^ (-4 * δ * D)) := by
  obtain ⟨η, hη_pos, hη_lt, δ, hδ_pos, h4δ_lt_η, hineq1, _, hineq3⟩ :=
    exists_chowla_slack k hk hq
  have h64 : (64 : ℝ) < q := lt_of_le_of_lt (sixty_four_le_chowlaThreshold hk) hq
  have hq1 : (1 : ℝ) < q := by linarith
  have hq0 : (0 : ℝ) < q := by linarith
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h1m_pos : 0 < 1 - η := by linarith
  refine ⟨η, hη_pos, hη_lt, δ, hδ_pos, h4δ_lt_η, ?_, ?_⟩
  · intro D D' K hD'K hK hD'
    set α : ℝ := 2 * (k : ℝ) / (1 - η)
    have hα_gt : 1 < α := by
      dsimp [α]
      rw [one_lt_div h1m_pos]
      linarith
    have hK_le : (K : ℝ) ≤ α * D' := by
      calc
        (K : ℝ) ≤ 2 * (k : ℝ) * D := hK
        _ = (2 * (k : ℝ) / (1 - η)) * ((1 - η) * D) := by field_simp [h1m_pos.ne']
        _ ≤ α * D' := mul_le_mul_of_nonneg_left hD' (by positivity)
    have hsum := sum_two_pow_mul_choose_le_chowlaBeta_pow hα_gt hD'K hK_le
    have hbase_lt : chowlaBeta α * q ^ (-(1 / 2 : ℝ)) < q ^ (-8 * δ) := by
      have hlt' : chowlaBeta α < q ^ ((1 / 2 : ℝ) - 8 * δ) :=
        hineq1.trans (Real.rpow_lt_rpow_of_exponent_lt hq1 (by linarith))
      calc
        chowlaBeta α * q ^ (-(1 / 2 : ℝ))
          < q ^ ((1 / 2 : ℝ) - 8 * δ) * q ^ (-(1 / 2 : ℝ)) :=
            mul_lt_mul_of_pos_right hlt' (Real.rpow_pos_of_pos hq0 _)
        _ = q ^ (((1 / 2 : ℝ) - 8 * δ) + -(1 / 2 : ℝ)) := (Real.rpow_add hq0 _ _).symm
        _ = q ^ (-8 * δ) := by ring_nf
    have hpow_le : chowlaBeta α ^ D' * q ^ (-(D' : ℝ) / 2) ≤ q ^ (-4 * δ * D) := by
      calc
        chowlaBeta α ^ D' * q ^ (-(D' : ℝ) / 2)
          = chowlaBeta α ^ (D' : ℝ) * (q ^ (-(1 / 2 : ℝ))) ^ (D' : ℝ) := by
              rw [Real.rpow_natCast, ← Real.rpow_mul hq0.le,
                show -(1 / 2 : ℝ) * (D' : ℝ) = -(D' : ℝ) / 2 by ring]
        _ = (chowlaBeta α * q ^ (-(1 / 2 : ℝ))) ^ (D' : ℝ) :=
              (Real.mul_rpow (chowlaBeta_pos hα_gt).le (Real.rpow_pos_of_pos hq0 _).le).symm
        _ ≤ (q ^ (-8 * δ)) ^ (D' : ℝ) :=
              Real.rpow_le_rpow
                (mul_nonneg (chowlaBeta_pos hα_gt).le (Real.rpow_pos_of_pos hq0 _).le)
                hbase_lt.le (Nat.cast_nonneg D')
        _ = q ^ (-8 * δ * D') := (Real.rpow_mul hq0.le _ _).symm
        _ ≤ q ^ (-4 * δ * D) := by
              apply Real.rpow_le_rpow_of_exponent_le hq1.le
              have hhalf : (1 / 2 : ℝ) * D ≤ D' := by nlinarith
              nlinarith
    calc
      (∑ r ∈ Finset.range (D' + 1), (2 : ℝ) ^ r * (Nat.choose K r : ℝ)) * q ^ (-(D' : ℝ) / 2)
        ≤ ((D' + 1 : ℝ) * chowlaBeta α ^ D') * q ^ (-(D' : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right hsum (Real.rpow_pos_of_pos hq0 _).le
      _ = (D' + 1 : ℝ) * (chowlaBeta α ^ D' * q ^ (-(D' : ℝ) / 2)) := by ring
      _ ≤ (D' + 1 : ℝ) * q ^ (-4 * δ * D) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
  · intro D N m hN hm
    have h2N : (2 : ℝ) ^ N ≤ (4 : ℝ) ^ D := by
      calc
        (2 : ℝ) ^ N ≤ (2 : ℝ) ^ (2 * D) :=
          pow_le_pow_right₀ (by norm_num) hN
        _ = ((2 : ℝ) ^ 2) ^ D := pow_mul 2 2 D
        _ = (4 : ℝ) ^ D := by norm_num
    have hqm : q ^ (-(m : ℝ)) ≤ q ^ (-((1 - η) * D)) :=
      Real.rpow_le_rpow_of_exponent_le hq1.le (by linarith)
    have h4_lt : (4 : ℝ) * q ^ (-(1 - η)) < q ^ (-4 * δ) := by
      calc
        (4 : ℝ) * q ^ (-(1 - η))
          < q ^ (1 - η - 4 * δ) * q ^ (-(1 - η)) :=
            mul_lt_mul_of_pos_right hineq3 (Real.rpow_pos_of_pos hq0 _)
        _ = q ^ ((1 - η - 4 * δ) + -(1 - η)) := (Real.rpow_add hq0 _ _).symm
        _ = q ^ (-4 * δ) := by ring_nf
    calc
      (2 : ℝ) ^ N * q ^ (-(m : ℝ))
        ≤ (4 : ℝ) ^ D * q ^ (-((1 - η) * D)) :=
          mul_le_mul h2N hqm (Real.rpow_pos_of_pos hq0 _).le (by positivity)
      _ = (4 : ℝ) ^ (D : ℝ) * (q ^ (-(1 - η))) ^ (D : ℝ) := by
          rw [Real.rpow_natCast, ← Real.rpow_mul hq0.le,
            show -(1 - η) * (D : ℝ) = -((1 - η) * (D : ℝ)) by ring]
      _ = ((4 : ℝ) * q ^ (-(1 - η))) ^ (D : ℝ) :=
          (Real.mul_rpow (by norm_num) (Real.rpow_pos_of_pos hq0 _).le).symm
      _ ≤ (q ^ (-4 * δ)) ^ (D : ℝ) :=
          Real.rpow_le_rpow
            (mul_nonneg (by norm_num) (Real.rpow_pos_of_pos hq0 _).le)
            h4_lt.le (Nat.cast_nonneg D)
      _ = q ^ (-4 * δ * D) := (Real.rpow_mul hq0.le _ _).symm

end ChowlaThresholdBalance

end ChowlaAndTwinPrimeOverFqT
