import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Base
import New.TwinPrimes.SingularSeries

/-!
# Analytic reductions for quantitative twin primes in characteristic 2

Proves unconditionally (pure Mathlib, zero sorry, zero extra axioms):
* `twin_primes_count_of_vonMangoldt`: `twin_primes_char_two → twin_primes_count_char_two`;
* `twin_primes_infinite_of_count`: `twin_primes_count_char_two ∧ 𝔖_q h > 0 → twin_primes_infinite_char_two`.
-/

set_option autoImplicit false

namespace ChowlaAndTwinPrimeOverFqT

open Filter Submonoid UniqueFactorizationMonoid
open scoped Asymptotics Polynomial Topology

@[inherit_doc] local notation "Λ" => vonMangoldt

section Reductions

variable {F : Type*} [Field F] [Finite F]

omit [Finite F] in
/-- If `f ∈ monicOfDegree F n` and `h.degree < n`, then `f + h ∈ monicOfDegree F n`. -/
lemma add_mem_monicOfDegree {n : ℕ} {f h : F[X]} (hf : f ∈ monicOfDegree F n)
    (hh : h.degree < n) : f + h ∈ monicOfDegree F n := by
  have hdegf : f.degree = (n : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hf.1.ne_zero, hf.2]
  have hlt : h.degree < f.degree := by rwa [hdegf]
  refine ⟨hf.1.add_of_left hlt, ?_⟩
  have hdeg_add : (f + h).degree = (n : WithBot ℕ) := by
    rw [Polynomial.degree_add_eq_left_of_degree_lt hlt, hdegf]
  have hne : f + h ≠ 0 := (hf.1.add_of_left hlt).ne_zero
  have hnat : ((f + h).natDegree : WithBot ℕ) = (n : WithBot ℕ) := by
    rw [← Polynomial.degree_eq_natDegree hne, hdeg_add]
  exact WithBot.coe_injective hnat

omit [Finite F] in
/-- For any nonzero polynomial `f`, `vonMangoldt f ≤ f.natDegree`. -/
lemma vonMangoldt_le_natDegree {f : F[X]} (hf : f ≠ 0) : Λ f ≤ f.natDegree := by
  classical
  by_cases h : ∃ P ∈ primes F, ∃ m : ℕ, 1 ≤ m ∧ f = P ^ m
  · obtain ⟨P, hP, m, hm, rfl⟩ := h
    rw [vonMangoldt_prime_pow hP hm, Polynomial.natDegree_pow]
    exact Nat.le_mul_of_pos_left _ hm
  · rw [vonMangoldt_eq_zero h]
    exact Nat.zero_le _

omit [Finite F] in
/-- If `f ∈ primes F`, then `vonMangoldt f = f.natDegree`. -/
lemma vonMangoldt_of_mem_primes {f : F[X]} (hf : f ∈ primes F) : Λ f = f.natDegree := by
  have := vonMangoldt_prime_pow hf (m := 1) le_rfl
  simpa using this

/-- Proper prime powers in `monicOfDegree F n`. -/
def properPrimePowers (F : Type*) [Field F] (n : ℕ) : Set F[X] :=
  {f ∈ monicOfDegree F n | ∃ P ∈ primes F, ∃ m : ℕ, 2 ≤ m ∧ f = P ^ m}

omit [Finite F] in
/-- Every monic polynomial of degree `n` with `Λ f ≠ 0` is either prime or a proper prime power. -/
lemma mem_primes_or_properPrimePowers {n : ℕ} {f : F[X]} (hf : f ∈ monicOfDegree F n)
    (hΛ : Λ f ≠ 0) : f ∈ primes F ∨ f ∈ properPrimePowers F n := by
  classical
  by_contra hnot
  push Not at hnot
  by_cases hex : ∃ P ∈ primes F, ∃ m : ℕ, 1 ≤ m ∧ f = P ^ m
  · obtain ⟨P, hP, m, hm, rfl⟩ := hex
    rcases eq_or_lt_of_le hm with rfl | hgt
    · exact hnot.1 (by simpa using hP)
    · exact hnot.2 ⟨hf, P, hP, m, hgt, rfl⟩
  · exact hΛ (vonMangoldt_eq_zero hex)

/-- The set of proper prime powers of degree `n` has cardinality at most `2 * |F| ^ (n / 2)`. -/
lemma ncard_properPrimePowers_le (n : ℕ) :
    (Set.ncard (properPrimePowers F n) : ℝ) ≤ 2 * (Nat.card F : ℝ) ^ (n / 2) := by
  classical
  set q : ℕ := Nat.card F
  have hq2 : 2 ≤ q := Finite.one_lt_card
  -- Map `P : {P : F[X] | P.Monic ∧ 1 ≤ P.natDegree ∧ P.natDegree ≤ n / 2}` to `P ^ (n / P.natDegree)`
  set S : Set F[X] := ⋃ d ∈ Finset.Icc 1 (n / 2), monicOfDegree F d
  have hSfin : S.Finite :=
    (Finset.Icc 1 (n / 2)).finite_toSet.biUnion fun d _ ↦ monicOfDegree_finite d
  let g : F[X] → F[X] := fun P ↦ P ^ (n / P.natDegree)
  have hsub : properPrimePowers F n ⊆ g '' S := by
    intro f ⟨hf, P, hP, m, hm, hfeq⟩
    subst hfeq
    have hdegP_pos : 0 < P.natDegree := hP.2.natDegree_pos
    have hmul : m * P.natDegree = n := by
      have := hf.2
      rwa [Polynomial.natDegree_pow] at this
    have hdiv : n / P.natDegree = m := by
      rw [← hmul, Nat.mul_div_cancel _ hdegP_pos]
    have hdegP_le : P.natDegree ≤ n / 2 := by
      rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
      nlinarith
    refine ⟨P, ?_, ?_⟩
    · exact Set.mem_iUnion₂.mpr ⟨P.natDegree, Finset.mem_Icc.mpr ⟨hdegP_pos, hdegP_le⟩, hP.1, rfl⟩
    · simp only [g, hdiv]
  have hncard_le : Set.ncard (properPrimePowers F n) ≤ Set.ncard S :=
    (Set.ncard_le_ncard hsub (hSfin.image g)).trans (Set.ncard_image_le hSfin)
  have hS_card : Set.ncard S ≤ ∑ d ∈ Finset.Icc 1 (n / 2), q ^ d := by
    have hfin_eq : S = ↑((Finset.Icc 1 (n / 2)).biUnion fun d ↦
        (monicOfDegree_finite (F := F) d).toFinset) := by
      ext x
      simp [S]
    rw [hfin_eq, Set.ncard_coe_finset]
    calc ((Finset.Icc 1 (n / 2)).biUnion fun d ↦ (monicOfDegree_finite (F := F) d).toFinset).card
        ≤ ∑ d ∈ Finset.Icc 1 (n / 2), (monicOfDegree_finite (F := F) d).toFinset.card :=
          Finset.card_biUnion_le
      _ = ∑ d ∈ Finset.Icc 1 (n / 2), q ^ d := by
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, Set.ncard_def]
          exact card_monicOfDegree_eq d
  have hgeom_real : ((∑ d ∈ Finset.Icc 1 (n / 2), q ^ d : ℕ) : ℝ) ≤ 2 * (q : ℝ) ^ (n / 2) := by
    have hqR2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
    have hsub_range : ∑ d ∈ Finset.Icc 1 (n / 2), (q : ℝ) ^ d ≤
        ∑ d ∈ Finset.range (n / 2 + 1), (q : ℝ) ^ d := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun d hd ↦ ?_) (fun _ _ _ ↦ by positivity)
      rw [Finset.mem_Icc] at hd
      rw [Finset.mem_range]
      omega
    have hmul : (∑ d ∈ Finset.range (n / 2 + 1), (q : ℝ) ^ d) * ((q : ℝ) - 1) =
        (q : ℝ) ^ (n / 2 + 1) - 1 := geom_sum_mul (q : ℝ) (n / 2 + 1)
    have hq_sub_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
    have h3 : (∑ d ∈ Finset.range (n / 2 + 1), (q : ℝ) ^ d) * ((q : ℝ) - 1) ≤
        (2 * (q : ℝ) ^ (n / 2)) * ((q : ℝ) - 1) := by
      rw [hmul]
      have hpow : (q : ℝ) ^ (n / 2 + 1) = (q : ℝ) * (q : ℝ) ^ (n / 2) := by rw [pow_succ']
      rw [hpow]
      have hpow_nonneg : (0 : ℝ) ≤ (q : ℝ) ^ (n / 2) := by positivity
      nlinarith
    have h4 : ∑ d ∈ Finset.range (n / 2 + 1), (q : ℝ) ^ d ≤ 2 * (q : ℝ) ^ (n / 2) :=
      le_of_mul_le_mul_right h3 hq_sub_pos
    push_cast
    exact hsub_range.trans h4
  have hcast : (Set.ncard (properPrimePowers F n) : ℝ) ≤ ((∑ d ∈ Finset.Icc 1 (n / 2), q ^ d : ℕ) : ℝ) := by
    exact_mod_cast (hncard_le.trans hS_card)
  exact hcast.trans hgeom_real

/-- Core prime-power comparison between `Ψ₂(n)` and `n^2 * π₂(n)`. -/
lemma abs_vonMangoldt_sub_twinPrimes_le {n : ℕ} {h : F[X]} (hn : 1 ≤ n) (hh : h.degree < n) :
    |(∑' f : monicOfDegree F n, (Λ (f : F[X]) : ℝ) * (Λ (f + h : F[X]) : ℝ)) -
      (n : ℝ) ^ 2 * (Set.ncard {f : F[X] | f ∈ monicOfDegree F n ∧ f ∈ primes F ∧ f + h ∈ primes F} : ℝ)| ≤
      4 * (n : ℝ) ^ 2 * (Nat.card F : ℝ) ^ (n / 2) := by
  classical
  have hfinM : (monicOfDegree F n).Finite := monicOfDegree_finite n
  let finM : Finset F[X] := hfinM.toFinset
  have htsum : (∑' f : monicOfDegree F n, (Λ (f : F[X]) : ℝ) * (Λ (f + h : F[X]) : ℝ)) =
      ∑ f ∈ finM, (Λ f : ℝ) * (Λ (f + h) : ℝ) := by
    let emb : {x // x ∈ finM} ↪ monicOfDegree F n :=
      ⟨fun x ↦ ⟨x.1, hfinM.mem_toFinset.mp x.2⟩,
       fun a b hab ↦ Subtype.ext (congrArg (Subtype.val : monicOfDegree F n → F[X]) hab)⟩
    rw [tsum_eq_sum (s := finM.attach.map emb)]
    · rw [Finset.sum_map]
      exact Finset.sum_attach finM (fun f ↦ (Λ f : ℝ) * (Λ (f + h) : ℝ))
    · intro x hx
      exfalso
      apply hx
      rw [Finset.mem_map]
      exact ⟨⟨x.1, hfinM.mem_toFinset.mpr x.2⟩, Finset.mem_attach _ _, rfl⟩
  let Pset : Finset F[X] := finM.filter fun f ↦ f ∈ primes F ∧ f + h ∈ primes F
  let Rset : Finset F[X] := finM.filter fun f ↦ ¬ (f ∈ primes F ∧ f + h ∈ primes F)
  have hsplit : ∑ f ∈ finM, (Λ f : ℝ) * (Λ (f + h) : ℝ) =
      (∑ f ∈ Pset, (Λ f : ℝ) * (Λ (f + h) : ℝ)) +
      (∑ f ∈ Rset, (Λ f : ℝ) * (Λ (f + h) : ℝ)) :=
    (Finset.sum_filter_add_sum_filter_not finM _ _).symm
  have hPsum : ∑ f ∈ Pset, (Λ f : ℝ) * (Λ (f + h) : ℝ) =
      (n : ℝ) ^ 2 * (Set.ncard {f : F[X] | f ∈ monicOfDegree F n ∧ f ∈ primes F ∧ f + h ∈ primes F} : ℝ) := by
    have hterm : ∀ f ∈ Pset, (Λ f : ℝ) * (Λ (f + h) : ℝ) = (n : ℝ) ^ 2 := by
      intro f hf
      rw [Finset.mem_filter] at hf
      have hfM : f ∈ monicOfDegree F n := hfinM.mem_toFinset.mp hf.1
      have hfhM : f + h ∈ monicOfDegree F n := add_mem_monicOfDegree hfM hh
      rw [vonMangoldt_of_mem_primes hf.2.1, vonMangoldt_of_mem_primes hf.2.2, hfM.2, hfhM.2]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    have hcoe : (↑Pset : Set F[X]) = {f : F[X] | f ∈ monicOfDegree F n ∧ f ∈ primes F ∧ f + h ∈ primes F} := by
      ext f
      simp [Pset, finM, hfinM.mem_toFinset]
    rw [← hcoe, Set.ncard_coe_finset]
  rw [htsum, hsplit, hPsum, add_sub_cancel_left]
  have hRnonneg : 0 ≤ ∑ f ∈ Rset, (Λ f : ℝ) * (Λ (f + h) : ℝ) :=
    Finset.sum_nonneg fun f _ ↦ by positivity
  rw [abs_of_nonneg hRnonneg]
  -- Every nonzero term in `Rset` lies in `properPrimePowers F n ∪ ((· - h) '' properPrimePowers F n)`
  let E₁ : Finset F[X] := Rset.filter fun f ↦ f ∈ properPrimePowers F n
  let E₂ : Finset F[X] := Rset.filter fun f ↦ f + h ∈ properPrimePowers F n
  have hRle : ∑ f ∈ Rset, (Λ f : ℝ) * (Λ (f + h) : ℝ) ≤
      ∑ f ∈ E₁ ∪ E₂, (n : ℝ) ^ 2 := by
    have hsub : Rset.filter (fun f ↦ (Λ f : ℝ) * (Λ (f + h) : ℝ) ≠ 0) ⊆ E₁ ∪ E₂ := by
      intro f hf
      rw [Finset.mem_filter] at hf
      obtain ⟨hfR, hne⟩ := hf
      have hfM : f ∈ monicOfDegree F n := hfinM.mem_toFinset.mp (Finset.mem_filter.mp hfR).1
      have hfhM : f + h ∈ monicOfDegree F n := add_mem_monicOfDegree hfM hh
      have hnot : ¬ (f ∈ primes F ∧ f + h ∈ primes F) := (Finset.mem_filter.mp hfR).2
      have hΛ1 : Λ f ≠ 0 := by
        intro h0
        apply hne
        simp [h0]
      have hΛ2 : Λ (f + h) ≠ 0 := by
        intro h0
        apply hne
        simp [h0]
      rcases mem_primes_or_properPrimePowers hfM hΛ1 with hp1 | hpp1
      · rcases mem_primes_or_properPrimePowers hfhM hΛ2 with hp2 | hpp2
        · exact (hnot ⟨hp1, hp2⟩).elim
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hfR, hpp2⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hfR, hpp1⟩)
    calc ∑ f ∈ Rset, (Λ f : ℝ) * (Λ (f + h) : ℝ)
        = ∑ f ∈ Rset.filter (fun f ↦ (Λ f : ℝ) * (Λ (f + h) : ℝ) ≠ 0),
            (Λ f : ℝ) * (Λ (f + h) : ℝ) := by
          rw [Finset.sum_filter_ne_zero]
      _ ≤ ∑ f ∈ Rset.filter (fun f ↦ (Λ f : ℝ) * (Λ (f + h) : ℝ) ≠ 0), (n : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun f hf ↦ ?_
          have hfR : f ∈ Rset := (Finset.mem_filter.mp hf).1
          have hfM : f ∈ monicOfDegree F n := hfinM.mem_toFinset.mp (Finset.mem_filter.mp hfR).1
          have hfhM : f + h ∈ monicOfDegree F n := add_mem_monicOfDegree hfM hh
          have h1 : (Λ f : ℝ) ≤ n := by
            exact_mod_cast (vonMangoldt_le_natDegree hfM.1.ne_zero).trans_eq hfM.2
          have h2 : (Λ (f + h) : ℝ) ≤ n := by
            exact_mod_cast (vonMangoldt_le_natDegree hfhM.1.ne_zero).trans_eq hfhM.2
          have hsq : (Λ f : ℝ) * (Λ (f + h) : ℝ) ≤ (n : ℝ) * (n : ℝ) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
          simpa [sq] using hsq
      _ ≤ ∑ f ∈ E₁ ∪ E₂, (n : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  have hE1 : (E₁.card : ℝ) ≤ 2 * (Nat.card F : ℝ) ^ (n / 2) := by
    have hsub : (↑E₁ : Set F[X]) ⊆ properPrimePowers F n := by
      intro f hf
      exact (Finset.mem_filter.mp (Finset.mem_coe.mp hf)).2
    have hfinPP : (properPrimePowers F n).Finite :=
      hfinM.subset fun _ hx ↦ hx.1
    calc (E₁.card : ℝ) = (Set.ncard (↑E₁ : Set F[X]) : ℝ) := by rw [Set.ncard_coe_finset]
      _ ≤ (Set.ncard (properPrimePowers F n) : ℝ) := by
          exact_mod_cast Set.ncard_le_ncard hsub hfinPP
      _ ≤ 2 * (Nat.card F : ℝ) ^ (n / 2) := ncard_properPrimePowers_le n
  have hE2 : (E₂.card : ℝ) ≤ 2 * (Nat.card F : ℝ) ^ (n / 2) := by
    have hsub : ((· + h) '' (↑E₂ : Set F[X])) ⊆ properPrimePowers F n := by
      rintro _ ⟨f, hf, rfl⟩
      exact (Finset.mem_filter.mp (Finset.mem_coe.mp hf)).2
    have hinj : Function.Injective (fun f : F[X] ↦ f + h) := fun a b hab ↦ add_right_cancel hab
    have hfinPP : (properPrimePowers F n).Finite :=
      hfinM.subset fun _ hx ↦ hx.1
    calc (E₂.card : ℝ) = (Set.ncard (↑E₂ : Set F[X]) : ℝ) := by rw [Set.ncard_coe_finset]
      _ = (Set.ncard ((· + h) '' (↑E₂ : Set F[X])) : ℝ) := by
          rw [Set.ncard_image_of_injective _ hinj]
      _ ≤ (Set.ncard (properPrimePowers F n) : ℝ) := by
          exact_mod_cast Set.ncard_le_ncard hsub hfinPP
      _ ≤ 2 * (Nat.card F : ℝ) ^ (n / 2) := ncard_properPrimePowers_le n
  have hunion : ((E₁ ∪ E₂).card : ℝ) ≤ 4 * (Nat.card F : ℝ) ^ (n / 2) := by
    have hle : ((E₁ ∪ E₂).card : ℝ) ≤ (E₁.card : ℝ) + (E₂.card : ℝ) := by
      exact_mod_cast Finset.card_union_le E₁ E₂
    linarith
  calc ∑ f ∈ Rset, (Λ f : ℝ) * (Λ (f + h) : ℝ)
      ≤ ∑ f ∈ E₁ ∪ E₂, (n : ℝ) ^ 2 := hRle
    _ = ((E₁ ∪ E₂).card : ℝ) * (n : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (4 * (Nat.card F : ℝ) ^ (n / 2)) * (n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hunion (by positivity)
    _ = 4 * (n : ℝ) ^ 2 * (Nat.card F : ℝ) ^ (n / 2) := by ring

end Reductions

section CharTwoReductions

variable {a : ℕ}

local notation "q" => (2 : ℕ) ^ a
local notation "𝔽_q" => GaloisField 2 a

private lemma natCard_galoisField_two (hq : q ≥ 2 ^ 19) : Nat.card 𝔽_q = q := by
  have ha : a ≠ 0 := by
    intro h0
    subst h0
    norm_num at hq
  exact GaloisField.card 2 a ha

/-- **Reduction 1**: `twin_primes_char_two` implies `twin_primes_count_char_two`. -/
theorem twin_primes_count_of_vonMangoldt (hq : q ≥ 2 ^ 19)
    (hVM : ∃ δ > (0 : ℝ),
      ∀ h : 𝔽_q[X], h ≠ 0 →
        ∃ C > (0 : ℝ),
          ∀ n : ℕ, h.degree < n →
            |(∑' f : monicOfDegree 𝔽_q n, (Λ (f : 𝔽_q[X]) : ℝ) * (Λ (f + h : 𝔽_q[X]) : ℝ)) -
                𝔖_q h * (q : ℝ) ^ n| ≤
              C * (q : ℝ) ^ ((1 - δ) * n)) :
    ∃ ε > (0 : ℝ),
      ∀ h ≠ 0, (fun X : powers q ↦ Set.ncard {f | ‖f‖ = X ∧ f ∈ primes 𝔽_q ∧ f + h ∈ primes 𝔽_q} -
        𝔖_q h * X / (Real.logb q X) ^ 2) =O[Filter.atTop] (fun X : powers q ↦ (X : ℝ) ^ (1 - ε)) := by
  obtain ⟨δ, hδpos, hδ⟩ := hVM
  refine ⟨min δ (1 / 2), lt_min hδpos (by norm_num), fun h hh ↦ ?_⟩
  obtain ⟨C, hCpos, hC⟩ := hδ h hh
  have hcard : Nat.card 𝔽_q = q := natCard_galoisField_two hq
  have hq_gt1 : 1 < q := by omega
  have hqR_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq_gt1
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by linarith
  set ε : ℝ := min δ (1 / 2)
  have hε_le_δ : ε ≤ δ := min_le_left _ _
  have hε_le_half : ε ≤ 1 / 2 := min_le_right _ _
  rw [Asymptotics.isBigO_iff]
  refine ⟨C + 4, ?_⟩
  set N₀ : ℕ := max 1 (h.natDegree + 1)
  let X₀ : powers q := ⟨q ^ N₀, ⟨N₀, rfl⟩⟩
  rw [Filter.eventually_atTop]
  refine ⟨X₀, fun X hX ↦ ?_⟩
  obtain ⟨n, hn_eq⟩ := X.2
  have hXval : (X : ℕ) = q ^ n := hn_eq.symm
  have hN₀_le_n : N₀ ≤ n := by
    have hle : q ^ N₀ ≤ q ^ n := by
      have hsub : (X₀ : ℕ) ≤ (X : ℕ) := hX
      simpa [X₀, hXval] using hsub
    exact (Nat.pow_le_pow_iff_right hq_gt1).mp hle
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hN₀_le_n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hdeg_lt : h.degree < (n : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hh]
    have : h.natDegree < n := by
      have : h.natDegree + 1 ≤ n := (le_max_right _ _).trans hN₀_le_n
      omega
    exact_mod_cast this
  -- Rewrite `(X : ℝ)` and `Real.logb q X`
  have hXR : ((X : ℕ) : ℝ) = (q : ℝ) ^ n := by rw [hXval]; push_cast; rfl
  have hlog : Real.logb (q : ℝ) ((X : ℕ) : ℝ) = (n : ℝ) := by
    rw [hXR, Real.logb_pow, Real.logb_self_eq_one hqR_gt1, mul_one]
  -- Identify the twin-prime set at norm `X = q^n` with degree `n`
  have hset : {f : 𝔽_q[X] | ‖f‖ = ((X : ℕ) : ℝ) ∧ f ∈ primes 𝔽_q ∧ f + h ∈ primes 𝔽_q} =
      {f : 𝔽_q[X] | f ∈ monicOfDegree 𝔽_q n ∧ f ∈ primes 𝔽_q ∧ f + h ∈ primes 𝔽_q} := by
    ext f
    constructor
    · rintro ⟨hnorm, hfp, hfhp⟩
      have hfne : f ≠ 0 := hfp.1.ne_zero
      rw [norm_eq_pow_natDegree hfne, hcard, hXR] at hnorm
      have hdeg : f.natDegree = n := by
        have hnat : q ^ f.natDegree = q ^ n := by
          have : ((q ^ f.natDegree : ℕ) : ℝ) = ((q ^ n : ℕ) : ℝ) := by
            push_cast
            simpa using hnorm
          exact_mod_cast this
        exact Nat.pow_right_injective (by omega : 2 ≤ q) hnat
      exact ⟨⟨hfp.1, hdeg⟩, hfp, hfhp⟩
    · rintro ⟨hfM, hfp, hfhp⟩
      refine ⟨?_, hfp, hfhp⟩
      rw [norm_eq_pow_natDegree hfM.1.ne_zero, hcard, hfM.2, hXR]
      push_cast
      rfl
  -- Apply both `hC n hdeg_lt` and `abs_vonMangoldt_sub_twinPrimes_le`
  have h1 := hC n hdeg_lt
  have h2 := abs_vonMangoldt_sub_twinPrimes_le (F := 𝔽_q) hn1 hdeg_lt
  rw [hcard] at h2
  have h2' : |(∑' f : monicOfDegree 𝔽_q n, (Λ (f : 𝔽_q[X]) : ℝ) * (Λ (f + h : 𝔽_q[X]) : ℝ)) -
      (n : ℝ) ^ 2 * (Set.ncard {f : 𝔽_q[X] | f ∈ monicOfDegree 𝔽_q n ∧ f ∈ primes 𝔽_q ∧ f + h ∈ primes 𝔽_q} : ℝ)| ≤
      4 * (n : ℝ) ^ 2 * (q : ℝ) ^ (n / 2) := by
    push_cast at h2 ⊢
    exact h2
  set Ψ : ℝ := ∑' f : monicOfDegree 𝔽_q n, (Λ (f : 𝔽_q[X]) : ℝ) * (Λ (f + h : 𝔽_q[X]) : ℝ)
  set π : ℝ := (Set.ncard {f : 𝔽_q[X] | f ∈ monicOfDegree 𝔽_q n ∧ f ∈ primes 𝔽_q ∧ f + h ∈ primes 𝔽_q} : ℝ)
  have htri : |(n : ℝ) ^ 2 * π - 𝔖_q h * (q : ℝ) ^ n| ≤
      C * (q : ℝ) ^ ((1 - δ) * n) + 4 * (n : ℝ) ^ 2 * (q : ℝ) ^ (n / 2) := by
    have hrew : (n : ℝ) ^ 2 * π - 𝔖_q h * (q : ℝ) ^ n =
        (Ψ - 𝔖_q h * (q : ℝ) ^ n) - (Ψ - (n : ℝ) ^ 2 * π) := by ring
    rw [hrew]
    calc |(Ψ - 𝔖_q h * (q : ℝ) ^ n) - (Ψ - (n : ℝ) ^ 2 * π)|
        ≤ |Ψ - 𝔖_q h * (q : ℝ) ^ n| + |Ψ - (n : ℝ) ^ 2 * π| := abs_sub _ _
      _ ≤ C * (q : ℝ) ^ ((1 - δ) * n) + 4 * (n : ℝ) ^ 2 * (q : ℝ) ^ (n / 2) := add_le_add h1 h2'
  have hn2_pos : 0 < (n : ℝ) ^ 2 := sq_pos_of_pos hn_pos
  have hn2_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    nlinarith
  have hdiv : |π - 𝔖_q h * (q : ℝ) ^ n / (n : ℝ) ^ 2| ≤
      C * (q : ℝ) ^ ((1 - δ) * n) + 4 * (q : ℝ) ^ (n / 2) := by
    have hfac : |(n : ℝ) ^ 2 * π - 𝔖_q h * (q : ℝ) ^ n| / (n : ℝ) ^ 2 =
        |π - 𝔖_q h * (q : ℝ) ^ n / (n : ℝ) ^ 2| := by
      rw [show |(n : ℝ) ^ 2 * π - 𝔖_q h * (q : ℝ) ^ n| / (n : ℝ) ^ 2 =
          |((n : ℝ) ^ 2 * π - 𝔖_q h * (q : ℝ) ^ n) / (n : ℝ) ^ 2| by
        rw [abs_div, abs_of_pos hn2_pos]]
      congr 1
      field_simp [hn2_pos.ne']
    rw [← hfac]
    calc |(n : ℝ) ^ 2 * π - 𝔖_q h * (q : ℝ) ^ n| / (n : ℝ) ^ 2
        ≤ (C * (q : ℝ) ^ ((1 - δ) * n) + 4 * (n : ℝ) ^ 2 * (q : ℝ) ^ (n / 2)) / (n : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right htri hn2_pos.le
      _ = C * (q : ℝ) ^ ((1 - δ) * n) / (n : ℝ) ^ 2 + 4 * (q : ℝ) ^ (n / 2) := by
          field_simp [hn2_pos.ne']
      _ ≤ C * (q : ℝ) ^ ((1 - δ) * n) + 4 * (q : ℝ) ^ (n / 2) := by
          gcongr
          exact div_le_self (by positivity) hn2_ge1
  -- Compare both powers to `((X : ℝ)) ^ (1 - ε) = (q : ℝ) ^ ((1 - ε) * n)`
  have hXpow : ((X : ℕ) : ℝ) ^ (1 - ε) = (q : ℝ) ^ ((1 - ε) * n) := by
    rw [hXR, ← Real.rpow_natCast, ← Real.rpow_mul hqR_pos.le, mul_comm]
  have hpow1 : (q : ℝ) ^ ((1 - δ) * n) ≤ (q : ℝ) ^ ((1 - ε) * n) := by
    apply Real.rpow_le_rpow_of_exponent_le hqR_gt1.le
    nlinarith
  have hpow2 : (q : ℝ) ^ (n / 2) ≤ (q : ℝ) ^ ((1 - ε) * n) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hqR_gt1.le
    have hhalf : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
      have : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
      have : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    nlinarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    hset, hlog, hXR]
  calc |π - 𝔖_q h * (q : ℝ) ^ n / (n : ℝ) ^ 2|
      ≤ C * (q : ℝ) ^ ((1 - δ) * n) + 4 * (q : ℝ) ^ (n / 2) := hdiv
    _ ≤ C * (q : ℝ) ^ ((1 - ε) * n) + 4 * (q : ℝ) ^ ((1 - ε) * n) := by
        gcongr
    _ = (C + 4) * ((q : ℝ) ^ n) ^ (1 - ε) := by rw [← hXR, ← hXpow]; ring

/-- **Reduction 2**: `twin_primes_count_char_two` + `𝔖_q h > 0` implies `twin_primes_infinite_char_two`. -/
theorem twin_primes_infinite_of_count (hq : q ≥ 2 ^ 19) (h : 𝔽_q[X]) (hh : h ≠ 0)
    (hS : 𝔖_q h > 0)
    (hCount : ∃ ε > (0 : ℝ),
      ∀ h' ≠ 0, (fun X : powers q ↦ Set.ncard {f | ‖f‖ = X ∧ f ∈ primes 𝔽_q ∧ f + h' ∈ primes 𝔽_q} -
        𝔖_q h' * X / (Real.logb q X) ^ 2) =O[Filter.atTop] (fun X : powers q ↦ (X : ℝ) ^ (1 - ε))) :
    {P : 𝔽_q[X] | P ∈ primes 𝔽_q ∧ P + h ∈ primes 𝔽_q}.Infinite ∧
      ∃ N : ℕ, ∀ n ≥ N, ∃ P : 𝔽_q[X], P.natDegree = n ∧ P ∈ primes 𝔽_q ∧ P + h ∈ primes 𝔽_q := by
  obtain ⟨ε, hεpos, hε⟩ := hCount
  have hbigO := hε h hh
  rw [Asymptotics.isBigO_iff] at hbigO
  obtain ⟨C, hEv⟩ := hbigO
  rw [Filter.eventually_atTop] at hEv
  obtain ⟨X₀, hX₀⟩ := hEv
  obtain ⟨N₀, hN₀_eq⟩ := X₀.2
  have hcard : Nat.card 𝔽_q = q := natCard_galoisField_two hq
  have hq_gt1 : 1 < q := by omega
  have hqR_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq_gt1
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos hqR_gt1
  -- Show `(n : ℝ)^2 * (q : ℝ)^(-ε * n) → 0` so eventually `|C| * n^2 < 𝔖_q h * q^(ε * n)`
  have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * Real.exp (-(ε * Real.log (q : ℝ)) * (n : ℝ)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ x ^ 2 * Real.exp (-x)) atTop (𝓝 0) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
    have hscale : Tendsto (fun n : ℕ ↦ (ε * Real.log (q : ℝ)) * (n : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop (mul_pos hεpos hlogq_pos) tendsto_natCast_atTop_atTop
    have hcomp := h1.comp hscale
    have hdiv := hcomp.div_const ((ε * Real.log (q : ℝ)) ^ 2)
    rw [zero_div] at hdiv
    refine hdiv.congr fun n ↦ ?_
    simp only [Function.comp_apply]
    have hne : (ε * Real.log (q : ℝ)) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_pos hεpos hlogq_pos).ne'
    have hexp_eq : -((ε * Real.log (q : ℝ)) * (n : ℝ)) = -(ε * Real.log (q : ℝ)) * (n : ℝ) := by ring
    rw [hexp_eq, mul_pow]
    field_simp [hne]
  have hsmall : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ 2 * Real.exp (-(ε * Real.log (q : ℝ)) * (n : ℝ)) < 𝔖_q h / (|C| + 1) :=
    htend.eventually (gt_mem_nhds (div_pos hS (by positivity)))
  rw [Filter.eventually_atTop] at hsmall
  obtain ⟨N₁, hN₁⟩ := hsmall
  set N : ℕ := max (max N₀ N₁) 1
  have hexists : ∀ n ≥ N, ∃ P : 𝔽_q[X], P.natDegree = n ∧ P ∈ primes 𝔽_q ∧ P + h ∈ primes 𝔽_q := by
    intro n hn
    have hnN₀ : N₀ ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
    have hnN₁ : N₁ ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
    have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    let X : powers q := ⟨q ^ n, ⟨n, rfl⟩⟩
    have hX_ge : X₀ ≤ X := by
      change (X₀ : ℕ) ≤ q ^ n
      rw [← hN₀_eq]
      exact Nat.pow_le_pow_right (by omega : 0 < q) hnN₀
    have hbound := hX₀ X hX_ge
    have hXR : ((X : ℕ) : ℝ) = (q : ℝ) ^ n := by
      change ((q ^ n : ℕ) : ℝ) = (q : ℝ) ^ n
      push_cast
      rfl
    have hlog : Real.logb (q : ℝ) ((X : ℕ) : ℝ) = (n : ℝ) := by
      rw [hXR, Real.logb_pow, Real.logb_self_eq_one hqR_gt1, mul_one]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      hlog, hXR] at hbound
    -- Show the error `C * (q^n)^(1 - ε)` is strictly less than `𝔖_q h * q^n / n^2`
    have hstrict : C * ((q : ℝ) ^ n) ^ (1 - ε) < 𝔖_q h * (q : ℝ) ^ n / (n : ℝ) ^ 2 := by
      have hsmall_n := hN₁ n hnN₁
      have hpow_pos : 0 < (q : ℝ) ^ n := pow_pos hqR_pos n
      have hexp_rpow : ((q : ℝ) ^ n) ^ (1 - ε) =
          (q : ℝ) ^ n * Real.exp (-(ε * Real.log (q : ℝ)) * (n : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hqR_pos.le, Real.rpow_def_of_pos hqR_pos,
          Real.rpow_def_of_pos hqR_pos, ← Real.exp_add]
        congr 1
        ring
      rw [hexp_rpow]
      have hC_lt : C ≤ |C| + 1 := by linarith [le_abs_self C]
      have h1 : (|C| + 1) * ((n : ℝ) ^ 2 * Real.exp (-(ε * Real.log (q : ℝ)) * (n : ℝ))) < 𝔖_q h := by
        have hpos : 0 < |C| + 1 := by positivity
        exact (lt_div_iff₀' hpos).mp hsmall_n
      have h2 : C * ((q : ℝ) ^ n * Real.exp (-(ε * Real.log (q : ℝ)) * (n : ℝ))) * (n : ℝ) ^ 2 <
          𝔖_q h * (q : ℝ) ^ n := by
        have hnonneg : 0 ≤ (q : ℝ) ^ n * ((n : ℝ) ^ 2 * Real.exp (-(ε * Real.log (q : ℝ)) * (n : ℝ))) :=
          by positivity
        calc C * ((q : ℝ) ^ n * Real.exp (-(ε * Real.log (q : ℝ)) * (n : ℝ))) * (n : ℝ) ^ 2
            = C * ((q : ℝ) ^ n * ((n : ℝ) ^ 2 * Real.exp (-(ε * Real.log (q : ℝ)) * (n : ℝ)))) := by ring
          _ ≤ (|C| + 1) * ((q : ℝ) ^ n * ((n : ℝ) ^ 2 * Real.exp (-(ε * Real.log (q : ℝ)) * (n : ℝ)))) :=
              mul_le_mul_of_nonneg_right hC_lt hnonneg
          _ = (q : ℝ) ^ n * ((|C| + 1) * ((n : ℝ) ^ 2 * Real.exp (-(ε * Real.log (q : ℝ)) * (n : ℝ)))) := by ring
          _ < (q : ℝ) ^ n * 𝔖_q h := mul_lt_mul_of_pos_left h1 hpow_pos
          _ = 𝔖_q h * (q : ℝ) ^ n := by ring
      exact (lt_div_iff₀ (sq_pos_of_pos hn_pos)).mpr h2
    have hncard_pos : 0 < Set.ncard {f : 𝔽_q[X] | ‖f‖ = (q : ℝ) ^ n ∧ f ∈ primes 𝔽_q ∧ f + h ∈ primes 𝔽_q} := by
      have hRpos : (0 : ℝ) < (Set.ncard {f : 𝔽_q[X] | ‖f‖ = (q : ℝ) ^ n ∧ f ∈ primes 𝔽_q ∧ f + h ∈ primes 𝔽_q} : ℝ) := by
        have hle := (abs_le.mp hbound).1
        push_cast at hstrict hle ⊢
        linarith
      exact_mod_cast hRpos
    obtain ⟨P, hPnorm, hPp, hPhp⟩ := Set.nonempty_of_ncard_ne_zero hncard_pos.ne'
    have hdeg : P.natDegree = n := by
      rw [norm_eq_pow_natDegree hPp.1.ne_zero, hcard] at hPnorm
      have hnat : q ^ P.natDegree = q ^ n := by
        have : ((q ^ P.natDegree : ℕ) : ℝ) = ((q ^ n : ℕ) : ℝ) := by
          push_cast
          simpa using hPnorm
        exact_mod_cast this
      exact Nat.pow_right_injective (by omega : 2 ≤ q) hnat
    exact ⟨P, hdeg, hPp, hPhp⟩
  refine ⟨?_, N, hexists⟩
  choose f hfdeg hfp hfhp using fun k : ℕ ↦ hexists (k + N) (Nat.le_add_left N k)
  refine Set.infinite_of_injective_forall_mem (f := f) ?_ fun k ↦ ⟨hfp k, hfhp k⟩
  intro k₁ k₂ hEq
  have hd : k₁ + N = k₂ + N := by rw [← hfdeg k₁, ← hfdeg k₂, hEq]
  exact Nat.add_right_cancel hd

end CharTwoReductions

end ChowlaAndTwinPrimeOverFqT
