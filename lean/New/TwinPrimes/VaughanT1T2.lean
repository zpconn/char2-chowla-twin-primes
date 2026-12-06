import Statements
import New.TwinPrimes.SymmetricVaughan
import New.Cohomology.DirichletAP

/-!
# Type-I Vaughan sums (`T₁`, `T₂`) and master Symmetric Vaughan reduction

Discharges unconditionally the main-term, Type-I (`T₁`, `T₂`), and Region-4A parts of the
Symmetric Vaughan identity over any finite field `F` (`4 ≤ |F|`), combining:
* `New.TwinPrimes.SymmetricVaughan` (`symmetric_vaughan_identity`, `T4_eq_region4A_add_region4B`,
  `main_term_sub_singularSeries_le`, `region4A_bound_nine_twentieths`), and
* `New.Cohomology.DirichletAP` (`abs_sum_vonMangoldt_ap_sub_le`,
  `sum_vonMangoldt_ap_of_not_isCoprime_le`).

## Main results

* `ChowlaAndTwinPrimeOverFqT.T1_sub_M1Term_le`:
  `|T₁ - M₁| ≤ (n + 1)^3 * |F|^(n/2 + L)` for `1 ≤ n`, `L ≤ n`, `h.degree < n`.
* `ChowlaAndTwinPrimeOverFqT.T2_sub_M1Term_le`:
  `|T₂ - M₁| ≤ (n + 1)^3 * |F|^(n/2 + L)` for `1 ≤ n`, `L ≤ n`, `h.degree < n`.
* `ChowlaAndTwinPrimeOverFqT.twin_primes_vaughan_reduction`:
  reduces `∑_{ℳ_n} Λ(f) Λ(f + h) - 𝔖_q(h) |F|^n` at cutoff `L = 9 * n / 20` to
  `region4BTerm (9 * n / 20) n h` up to `O(|F|^((1 - 1/25) * n))`.
* `ChowlaAndTwinPrimeOverFqT.twin_primes_of_region4B_bound`:
  deduces the exact statement of `twin_primes_char_two` from any uniform power-saving bound
  on `region4BTerm (9 * n / 20) n h` over `GaloisField 2 a` (`2^a ≥ 2^19`).
-/

set_option autoImplicit false

namespace ChowlaAndTwinPrimeOverFqT

open Submonoid UniqueFactorizationMonoid
open scoped Classical Polynomial

@[inherit_doc] local notation "Λ" => vonMangoldt

/-! ## §1. Type-I sums `T₁` and `T₂` versus `M₁` -/

section TypeISums

private lemma abs_moebius_le_one {F : Type*} [Field F] {a : F[X]} (ha : a.Monic) :
    |(moebius a : ℝ)| ≤ 1 := by
  by_cases h : ∃ s : Finset (primes F), a = ∏ P ∈ s, (P : F[X])
  · obtain ⟨s, rfl⟩ := h
    rw [moebius_prod_primes s]
    push_cast
    rw [abs_pow, abs_neg, abs_one, one_pow]
  · rw [moebius_eq_zero_of_not_prod_primes ha h, Int.cast_zero, abs_zero]
    exact zero_le_one

/-- Reindexing `T₁`: swapping summation over `f ∈ ℳ_n` and low-degree divisors `a ∣ f`
(`deg a ≤ L`), then shifting `g = f + h`. -/
private lemma T1_eq_sum_ap {F : Type*} [Field F] [Finite F]
    {h : F[X]} {n L : ℕ} (hh : h.degree < n) :
    ∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
        vonMangoldtLe L f * (Λ (f + h) : ℤ) =
      ∑ da ∈ Finset.range (L + 1),
        ∑ a ∈ (monicOfDegree_finite (F := F) da).toFinset,
          moebius a * ((n - da : ℕ) : ℤ) *
            ∑ g ∈ (monicOfDegree_finite (F := F) n).toFinset.filter (fun g ↦ a ∣ (g - h)),
              (Λ g : ℤ) := by
  have h1 : ∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
        vonMangoldtLe L f * (Λ (f + h) : ℤ) =
      ∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
        ∑ da ∈ Finset.range (L + 1),
          ∑ a ∈ (monicOfDegree_finite (F := F) da).toFinset.filter (fun a ↦ a ∣ f),
            moebius a * ((n - da : ℕ) : ℤ) * (Λ (f + h) : ℤ) := by
    refine Finset.sum_congr rfl fun f hf ↦ ?_
    rw [Set.Finite.mem_toFinset] at hf
    rw [vonMangoldtLe, Finset.sum_mul]
    have hbiU : (monicDivisors f).filter (fun a ↦ a.natDegree ≤ L) =
        (Finset.range (L + 1)).biUnion
          (fun da ↦ (monicOfDegree_finite (F := F) da).toFinset.filter (fun a ↦ a ∣ f)) := by
      ext a
      simp only [Finset.mem_filter, mem_monicDivisors hf.1.ne_zero, Finset.mem_biUnion,
        Finset.mem_range, Set.Finite.mem_toFinset, monicOfDegree, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨ha_m, ha_dvd⟩, ha_le⟩
        exact ⟨a.natDegree, Nat.lt_succ_of_le ha_le, ⟨ha_m, rfl⟩, ha_dvd⟩
      · rintro ⟨da, hda, ⟨ha_m, rfl⟩, ha_dvd⟩
        exact ⟨⟨ha_m, ha_dvd⟩, Nat.lt_succ_iff.mp hda⟩
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range (L + 1)) : Set ℕ)
        (fun da ↦ (monicOfDegree_finite (F := F) da).toFinset.filter (fun a ↦ a ∣ f)) := by
      intro d₁ _ d₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro a ha₁ ha₂
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, monicOfDegree,
        Set.mem_ofPred_eq] at ha₁ ha₂
      exact hne (ha₁.1.2.symm.trans ha₂.1.2)
    rw [hbiU, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun da _ ↦ Finset.sum_congr rfl fun a ha ↦ ?_
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, monicOfDegree, Set.mem_ofPred_eq] at ha
    rw [natDegree_div_of_dvd hf.1.ne_zero ha.1.1.ne_zero ha.2, hf.2, ha.1.2]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun da _ ↦ ?_
  have hswap : ∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
        ∑ a ∈ (monicOfDegree_finite (F := F) da).toFinset.filter (fun a ↦ a ∣ f),
          moebius a * ((n - da : ℕ) : ℤ) * (Λ (f + h) : ℤ) =
      ∑ a ∈ (monicOfDegree_finite (F := F) da).toFinset,
        ∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset.filter (fun f ↦ a ∣ f),
          moebius a * ((n - da : ℕ) : ℤ) * (Λ (f + h) : ℤ) := by
    simp_rw [Finset.sum_filter]
    exact Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.mul_sum]
  congr 1
  refine Finset.sum_nbij (fun f ↦ f + h) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro f hf
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset] at hf ⊢
    exact ⟨add_mem_monicOfDegree_aux hf.1 hh, by simpa using hf.2⟩
  · intro f₁ _ f₂ _ hEq
    exact add_right_cancel hEq
  · intro g hg
    simp only [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset] at hg
    have hneg : (-h).degree < n := by rwa [Polynomial.degree_neg]
    refine ⟨g - h, ?_, sub_add_cancel g h⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset]
    rw [sub_eq_add_neg]
    exact ⟨add_mem_monicOfDegree_aux hg.1 hneg, by rw [← sub_eq_add_neg]; exact hg.2⟩

/-- **Type-I bound for `T₁`**: for any finite field `F`, any `h : F[X]`, and any `n, L : ℕ` with
`1 ≤ n`, `L ≤ n`, and `h.degree < n`,
`|T₁ - M₁| ≤ (n + 1)^3 * |F|^(n / 2 + L)`. -/
theorem T1_sub_M1Term_le {F : Type} [Field F] [Fintype F]
    {h : F[X]} {n L : ℕ} (hn : 1 ≤ n) (hL : L ≤ n) (hh : h.degree < n) :
    |((∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
        vonMangoldtLe L f * (Λ (f + h) : ℤ) : ℤ) : ℝ) -
      M1Term (F := F) L n h| ≤
      ((n + 1 : ℕ) : ℝ) ^ 3 * (Fintype.card F : ℝ) ^ ((n : ℝ) / 2 + (L : ℝ)) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hq_ge1 : (1 : ℝ) ≤ q := by
    simp only [q]
    exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos (α := F)) : 1 ≤ Fintype.card F)
  have hq_rpow_ge1 : (1 : ℝ) ≤ q ^ ((n : ℝ) / 2) :=
    Real.one_le_rpow hq_ge1 (by positivity)
  have hT1_cast : ((∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
        vonMangoldtLe L f * (Λ (f + h) : ℤ) : ℤ) : ℝ) =
      ∑ da ∈ Finset.range (L + 1),
        ∑ a ∈ (monicOfDegree_finite (F := F) da).toFinset,
          (moebius a : ℝ) * ((n : ℝ) - (da : ℝ)) *
            ∑ g ∈ (monicOfDegree_finite (F := F) n).toFinset.filter (fun g ↦ a ∣ (g - h)),
              (Λ g : ℝ) := by
    rw [T1_eq_sum_ap hh, Int.cast_sum]
    refine Finset.sum_congr rfl fun da hda ↦ ?_
    have hda_le : da ≤ n := by
      have := Finset.mem_range.mp hda
      omega
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [Int.cast_mul, Int.cast_natCast, Int.cast_sum]
    rw [Nat.cast_sub hda_le]
  rw [hT1_cast, M1Term, ← Finset.sum_sub_distrib]
  have hdiff_eq :
      ∑ da ∈ Finset.range (L + 1),
        ((∑ a ∈ (monicOfDegree_finite (F := F) da).toFinset,
            (moebius a : ℝ) * ((n : ℝ) - (da : ℝ)) *
              ∑ g ∈ (monicOfDegree_finite (F := F) n).toFinset.filter (fun g ↦ a ∣ (g - h)),
                (Λ g : ℝ)) -
         (∑ a ∈ (monicOfDegree_finite (F := F) da).toFinset,
            if IsCoprime a h then
              (moebius a : ℝ) * ((n : ℝ) - (da : ℝ)) / (polyTotient a : ℝ) * (Nat.card F : ℝ) ^ n
            else 0)) =
      ∑ da ∈ Finset.range (L + 1),
        ∑ a ∈ (monicOfDegree_finite (F := F) da).toFinset,
          (moebius a : ℝ) * ((n : ℝ) - (da : ℝ)) *
            ((∑ g ∈ (monicOfDegree_finite (F := F) n).toFinset.filter (fun g ↦ a ∣ (g - h)),
                (Λ g : ℝ)) -
              if IsCoprime a h then q ^ n / (polyTotient a : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun da _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hcardF : (Nat.card F : ℝ) = q := by
      simp only [q, Nat.card_eq_fintype_card]
    rw [hcardF]
    split_ifs <;> ring
  rw [hdiff_eq]
  have hterm_le : ∀ da ∈ Finset.range (L + 1),
      ∀ a ∈ (monicOfDegree_finite (F := F) da).toFinset,
        |(moebius a : ℝ) * ((n : ℝ) - (da : ℝ)) *
            ((∑ g ∈ (monicOfDegree_finite (F := F) n).toFinset.filter (fun g ↦ a ∣ (g - h)),
                (Λ g : ℝ)) -
              if IsCoprime a h then q ^ n / (polyTotient a : ℝ) else 0)| ≤
          (n : ℝ) ^ 2 * q ^ ((n : ℝ) / 2) := by
    intro da hda a ha
    rw [Finset.mem_range] at hda
    rw [Set.Finite.mem_toFinset] at ha
    by_cases hsq : Squarefree a
    · have hmu : |(moebius a : ℝ)| ≤ 1 := abs_moebius_le_one ha.1
      have hnda_nn : (0 : ℝ) ≤ (n : ℝ) - (da : ℝ) := by
        have : (da : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : da ≤ n)
        linarith
      have hnda_le : |(n : ℝ) - (da : ℝ)| ≤ (n : ℝ) := by
        rw [abs_of_nonneg hnda_nn]
        linarith [Nat.cast_nonneg (α := ℝ) da]
      have hinner :
          |(∑ g ∈ (monicOfDegree_finite (F := F) n).toFinset.filter (fun g ↦ a ∣ (g - h)),
              (Λ g : ℝ)) -
            if IsCoprime a h then q ^ n / (polyTotient a : ℝ) else 0| ≤
          (n : ℝ) * q ^ ((n : ℝ) / 2) := by
        by_cases hcop : IsCoprime a h
        · simp only [hcop, ↓reduceIte]
          have hweil := abs_sum_vonMangoldt_ap_sub_le (F := F) ha.1 hsq hcop n hn
          have hda_le_n : (a.natDegree : ℝ) ≤ (n : ℝ) := by
            rw [ha.2]
            exact_mod_cast (by omega : da ≤ n)
          refine hweil.trans ?_
          exact mul_le_mul_of_nonneg_right hda_le_n (Real.rpow_nonneg hq_pos.le _)
        · simp only [hcop, ↓reduceIte, sub_zero]
          have hsum_nn : 0 ≤ ∑ g ∈ (monicOfDegree_finite (F := F) n).toFinset.filter
              (fun g ↦ a ∣ (g - h)), (Λ g : ℝ) :=
            Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
          rw [abs_of_nonneg hsum_nn]
          have hnc := sum_vonMangoldt_ap_of_not_isCoprime_le (F := F) ha.1 hcop n hn
          calc ∑ g ∈ (monicOfDegree_finite (F := F) n).toFinset.filter (fun g ↦ a ∣ (g - h)),
                (Λ g : ℝ)
              ≤ min (a.natDegree : ℝ) (n : ℝ) := hnc
            _ ≤ (n : ℝ) := min_le_right _ _
            _ = (n : ℝ) * 1 := (mul_one _).symm
            _ ≤ (n : ℝ) * q ^ ((n : ℝ) / 2) :=
                mul_le_mul_of_nonneg_left hq_rpow_ge1 (Nat.cast_nonneg _)
      rw [abs_mul, abs_mul]
      calc |(moebius a : ℝ)| * |(n : ℝ) - (da : ℝ)| *
              |(∑ g ∈ (monicOfDegree_finite (F := F) n).toFinset.filter (fun g ↦ a ∣ (g - h)),
                  (Λ g : ℝ)) -
                if IsCoprime a h then q ^ n / (polyTotient a : ℝ) else 0|
          ≤ 1 * (n : ℝ) * ((n : ℝ) * q ^ ((n : ℝ) / 2)) := by
            have h1 : |(moebius a : ℝ)| * |(n : ℝ) - (da : ℝ)| ≤ 1 * (n : ℝ) :=
              mul_le_mul hmu hnda_le (abs_nonneg _) zero_le_one
            exact mul_le_mul h1 hinner (abs_nonneg _) (by positivity)
        _ = (n : ℝ) ^ 2 * q ^ ((n : ℝ) / 2) := by ring
    · rw [moebius_of_not_squarefree hsq, Int.cast_zero, zero_mul, zero_mul, abs_zero]
      positivity
  calc |∑ da ∈ Finset.range (L + 1),
          ∑ a ∈ (monicOfDegree_finite (F := F) da).toFinset,
            (moebius a : ℝ) * ((n : ℝ) - (da : ℝ)) *
              ((∑ g ∈ (monicOfDegree_finite (F := F) n).toFinset.filter (fun g ↦ a ∣ (g - h)),
                  (Λ g : ℝ)) -
                if IsCoprime a h then q ^ n / (polyTotient a : ℝ) else 0)|
      ≤ ∑ da ∈ Finset.range (L + 1),
          |∑ a ∈ (monicOfDegree_finite (F := F) da).toFinset,
            (moebius a : ℝ) * ((n : ℝ) - (da : ℝ)) *
              ((∑ g ∈ (monicOfDegree_finite (F := F) n).toFinset.filter (fun g ↦ a ∣ (g - h)),
                  (Λ g : ℝ)) -
                if IsCoprime a h then q ^ n / (polyTotient a : ℝ) else 0)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ da ∈ Finset.range (L + 1),
          ∑ a ∈ (monicOfDegree_finite (F := F) da).toFinset,
            |(moebius a : ℝ) * ((n : ℝ) - (da : ℝ)) *
              ((∑ g ∈ (monicOfDegree_finite (F := F) n).toFinset.filter (fun g ↦ a ∣ (g - h)),
                  (Λ g : ℝ)) -
                if IsCoprime a h then q ^ n / (polyTotient a : ℝ) else 0)| :=
        Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ da ∈ Finset.range (L + 1),
          ∑ _a ∈ (monicOfDegree_finite (F := F) da).toFinset,
            (n : ℝ) ^ 2 * q ^ ((n : ℝ) / 2) :=
        Finset.sum_le_sum fun da hda ↦ Finset.sum_le_sum fun a ha ↦ hterm_le da hda a ha
    _ ≤ ∑ _da ∈ Finset.range (L + 1), q ^ L * ((n : ℝ) ^ 2 * q ^ ((n : ℝ) / 2)) := by
        refine Finset.sum_le_sum fun da hda ↦ ?_
        rw [Finset.sum_const, nsmul_eq_mul, card_monicOfDegree_toFinset,
          Nat.card_eq_fintype_card, Nat.cast_pow]
        have hda_le : da ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hda)
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq_ge1 hda_le) (by positivity)
    _ = ((L + 1 : ℕ) : ℝ) * (q ^ L * ((n : ℝ) ^ 2 * q ^ ((n : ℝ) / 2))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ((n + 1 : ℕ) : ℝ) ^ 3 * q ^ ((n : ℝ) / 2 + (L : ℝ)) := by
        have hpow_eq : q ^ ((n : ℝ) / 2) * q ^ L = q ^ ((n : ℝ) / 2 + (L : ℝ)) := by
          rw [← Real.rpow_natCast q L, ← Real.rpow_add hq_pos]
        have hL1_le : ((L + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : L + 1 ≤ n + 1)
        have hn_le : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.le_succ n)
        have hpoly : ((L + 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 ≤ ((n + 1 : ℕ) : ℝ) ^ 3 := by
          have hsq : (n : ℝ) ^ 2 ≤ ((n + 1 : ℕ) : ℝ) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hn_le 2
          calc ((L + 1 : ℕ) : ℝ) * (n : ℝ) ^ 2
              ≤ ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2 :=
                mul_le_mul hL1_le hsq (sq_nonneg _) (Nat.cast_nonneg _)
            _ = ((n + 1 : ℕ) : ℝ) ^ 3 := by ring
        calc ((L + 1 : ℕ) : ℝ) * (q ^ L * ((n : ℝ) ^ 2 * q ^ ((n : ℝ) / 2)))
            = (((L + 1 : ℕ) : ℝ) * (n : ℝ) ^ 2) * (q ^ ((n : ℝ) / 2) * q ^ L) := by ring
          _ = (((L + 1 : ℕ) : ℝ) * (n : ℝ) ^ 2) * q ^ ((n : ℝ) / 2 + (L : ℝ)) := by rw [hpow_eq]
          _ ≤ ((n + 1 : ℕ) : ℝ) ^ 3 * q ^ ((n : ℝ) / 2 + (L : ℝ)) :=
              mul_le_mul_of_nonneg_right hpoly (Real.rpow_nonneg hq_pos.le _)

/-- Symmetry between `T₂(h)` and `T₁(-h)` via the bijection `g = f + h` on `ℳ_n`. -/
lemma T2_eq_T1_neg {F : Type*} [Field F] [Finite F]
    (L n : ℕ) {h : F[X]} (hh : h.degree < n) :
    ∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
        (Λ f : ℤ) * vonMangoldtLe L (f + h) =
      ∑ g ∈ (monicOfDegree_finite (F := F) n).toFinset,
        vonMangoldtLe L g * (Λ (g + (-h)) : ℤ) := by
  refine Finset.sum_nbij (fun f ↦ f + h) ?_ ?_ ?_ ?_
  · intro f hf
    rw [Set.Finite.mem_toFinset] at hf ⊢
    exact add_mem_monicOfDegree_aux hf hh
  · intro f₁ _ f₂ _ hEq
    exact add_right_cancel hEq
  · intro g hg
    simp only [Finset.mem_coe, Set.Finite.mem_toFinset] at hg
    have hneg : (-h).degree < n := by rwa [Polynomial.degree_neg]
    refine ⟨g + (-h), ?_, neg_add_cancel_right g h⟩
    simp only [Finset.mem_coe, Set.Finite.mem_toFinset]
    exact add_mem_monicOfDegree_aux hg hneg
  · intro f _
    rw [add_neg_cancel_right, mul_comm]

/-- Sign invariance of `M1Term`: `M1Term L n (-h) = M1Term L n h`. -/
lemma M1Term_neg {F : Type*} [Field F] [Finite F] (L n : ℕ) (h : F[X]) :
    M1Term (F := F) L n (-h) = M1Term (F := F) L n h := by
  unfold M1Term
  refine Finset.sum_congr rfl fun da _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  have hiff : IsCoprime a (-h) ↔ IsCoprime a h :=
    ⟨fun ⟨s, t, hst⟩ ↦ ⟨s, -t, by linear_combination hst⟩,
     fun ⟨s, t, hst⟩ ↦ ⟨s, -t, by linear_combination hst⟩⟩
  simp only [hiff]

/-- **Type-I bound for `T₂`**: for any finite field `F`, any `h : F[X]`, and any `n, L : ℕ` with
`1 ≤ n`, `L ≤ n`, and `h.degree < n`,
`|T₂ - M₁| ≤ (n + 1)^3 * |F|^(n / 2 + L)`. -/
theorem T2_sub_M1Term_le {F : Type} [Field F] [Fintype F]
    {h : F[X]} {n L : ℕ} (hn : 1 ≤ n) (hL : L ≤ n) (hh : h.degree < n) :
    |((∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
        (Λ f : ℤ) * vonMangoldtLe L (f + h) : ℤ) : ℝ) -
      M1Term (F := F) L n h| ≤
      ((n + 1 : ℕ) : ℝ) ^ 3 * (Fintype.card F : ℝ) ^ ((n : ℝ) / 2 + (L : ℝ)) := by
  rw [T2_eq_T1_neg L n hh, ← M1Term_neg L n h]
  exact T1_sub_M1Term_le hn hL (by rwa [Polynomial.degree_neg])

end TypeISums

/-! ## §2. Master Symmetric Vaughan reduction at `L = 9 * n / 20` -/

section VaughanReduction

/-- For any `b > 1`, there exists `C ≥ 0` such that `(n + 1)^3 ≤ C * b^n` for all `n : ℕ`. -/
private lemma exists_cube_le_mul_pow {b : ℝ} (hb : 1 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 3 ≤ C * b ^ n := by
  have hb0 : 0 ≤ b := by linarith
  have hsqrt_gt : 1 < Real.sqrt b := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hb
  obtain ⟨C₀, hC₀, hpow⟩ := exists_sq_le_mul_pow hsqrt_gt
  refine ⟨C₀ ^ 2, sq_nonneg C₀, fun n ↦ ?_⟩
  have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
  rw [hcast]
  have hpow_sq : ((Real.sqrt b) ^ n) ^ 2 = b ^ n := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hb0]
  calc ((n : ℝ) + 1) ^ 3
      ≤ ((n : ℝ) + 1) ^ 4 := pow_le_pow_right₀ h1 (by decide : 3 ≤ 4)
    _ = (((n : ℝ) + 1) ^ 2) ^ 2 := by ring
    _ ≤ (C₀ * (Real.sqrt b) ^ n) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) (hpow n) 2
    _ = C₀ ^ 2 * ((Real.sqrt b) ^ n) ^ 2 := mul_pow _ _ 2
    _ = C₀ ^ 2 * b ^ n := by rw [hpow_sq]

/-- At `L = 9 * n / 20`, `(n + 1)^3 * q^(n / 2 + L) ≤ C * q^((1 - 1 / 25) * n)` for `q > 1`. -/
private lemma cube_mul_rpow_nine_twentieths_le {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ((n + 1 : ℕ) : ℝ) ^ 3 * q ^ ((n : ℝ) / 2 + ((9 * n / 20 : ℕ) : ℝ)) ≤
        C * q ^ ((1 - (1 / 25 : ℝ)) * (n : ℝ)) := by
  have hqpos : 0 < q := by linarith
  have hb : 1 < q ^ (1 / 100 : ℝ) := Real.one_lt_rpow hq (by norm_num)
  obtain ⟨C₀, hC₀, hcube⟩ := exists_cube_le_mul_pow hb
  refine ⟨C₀, hC₀, fun n ↦ ?_⟩
  have hdiv_le : ((9 * n / 20 : ℕ) : ℝ) ≤ (9 * (n : ℝ)) / 20 := by
    have hnat : 20 * (9 * n / 20) ≤ 9 * n := Nat.mul_div_le (9 * n) 20
    have hreal : 20 * ((9 * n / 20 : ℕ) : ℝ) ≤ 9 * (n : ℝ) := by exact_mod_cast hnat
    linarith
  have hexp_le : (n : ℝ) / 2 + ((9 * n / 20 : ℕ) : ℝ) ≤
      (1 - (1 / 25 : ℝ)) * (n : ℝ) - (1 / 100 : ℝ) * (n : ℝ) := by
    linarith
  have hrpow_le : q ^ ((n : ℝ) / 2 + ((9 * n / 20 : ℕ) : ℝ)) ≤
      q ^ ((1 - (1 / 25 : ℝ)) * (n : ℝ) - (1 / 100 : ℝ) * (n : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hq.le hexp_le
  have hsplit : q ^ ((1 - (1 / 25 : ℝ)) * (n : ℝ) - (1 / 100 : ℝ) * (n : ℝ)) =
      q ^ ((1 - (1 / 25 : ℝ)) * (n : ℝ)) * q ^ (-(1 / 100 : ℝ) * (n : ℝ)) := by
    rw [sub_eq_add_neg, Real.rpow_add hqpos, neg_mul]
  have hcancel : (q ^ (1 / 100 : ℝ)) ^ n * q ^ (-(1 / 100 : ℝ) * (n : ℝ)) = 1 := by
    rw [← Real.rpow_natCast (q ^ (1 / 100 : ℝ)) n, ← Real.rpow_mul hqpos.le,
      ← Real.rpow_add hqpos]
    have : (1 / 100 : ℝ) * (n : ℝ) + -(1 / 100 : ℝ) * (n : ℝ) = 0 := by ring
    rw [this, Real.rpow_zero]
  calc ((n + 1 : ℕ) : ℝ) ^ 3 * q ^ ((n : ℝ) / 2 + ((9 * n / 20 : ℕ) : ℝ))
      ≤ (C₀ * (q ^ (1 / 100 : ℝ)) ^ n) *
          (q ^ ((1 - (1 / 25 : ℝ)) * (n : ℝ)) * q ^ (-(1 / 100 : ℝ) * (n : ℝ))) :=
        mul_le_mul (hcube n) (hsplit ▸ hrpow_le) (Real.rpow_nonneg hqpos.le _) (by positivity)
    _ = C₀ * q ^ ((1 - (1 / 25 : ℝ)) * (n : ℝ)) *
          ((q ^ (1 / 100 : ℝ)) ^ n * q ^ (-(1 / 100 : ℝ) * (n : ℝ))) := by ring
    _ = C₀ * q ^ ((1 - (1 / 25 : ℝ)) * (n : ℝ)) := by rw [hcancel, mul_one]

/-- **Master Symmetric Vaughan Reduction**: for any finite field `F` with `4 ≤ |F|` and any nonzero
`h : F[X]`, the twin-prime correlation minus its Hardy–Littlewood main term equals
`region4BTerm (9 * n / 20) n h` up to `O(|F|^((1 - 1 / 25) * n))`. -/
theorem twin_primes_vaughan_reduction {F : Type} [Field F] [Fintype F]
    (hq : 4 ≤ Fintype.card F) {h : F[X]} (hh : h ≠ 0) :
    ∃ C > (0 : ℝ), ∀ n : ℕ, h.degree < n →
      |((∑' f : monicOfDegree F n,
            (Λ (f : F[X]) : ℝ) * (Λ ((f : F[X]) + h) : ℝ)) -
          𝔖_q h * (Fintype.card F : ℝ) ^ n) -
        (region4BTerm (F := F) (9 * n / 20) n h : ℝ)| ≤
        C * (Fintype.card F : ℝ) ^ ((1 - (1 / 25 : ℝ)) * (n : ℝ)) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_gt1 : (1 : ℝ) < q := by
    simp only [q]
    exact_mod_cast (by omega : 1 < Fintype.card F)
  have hq_pos : 0 < q := by linarith
  have hcard_eq : (Nat.card F : ℝ) = q := by
    simp only [q, Nat.card_eq_fintype_card]
  obtain ⟨C₁, hC₁, hcube⟩ := cube_mul_rpow_nine_twentieths_le hq_gt1
  obtain ⟨C₂, hC₂, hmain⟩ := main_term_sub_singularSeries_le (F := F) hh
  obtain ⟨C₃, hC₃, h4A⟩ := region4A_bound_nine_twentieths (F := F) hh
  refine ⟨2 * C₁ + C₂ + C₃ + 1, by linarith, fun n hhdeg ↦ ?_⟩
  have hn1 : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    have h0le : (0 : WithBot ℕ) ≤ h.degree := Polynomial.zero_le_degree_iff.mpr hh
    exact not_lt_of_ge h0le hhdeg
  have hL : 9 * n / 20 ≤ n := by omega
  -- Rewrite the `tsum` over `monicOfDegree F n` as the finite sum over `.toFinset`.
  have htsum : (∑' f : monicOfDegree F n, (Λ (f : F[X]) : ℝ) * (Λ ((f : F[X]) + h) : ℝ)) =
      ((∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
          (Λ f : ℤ) * (Λ (f + h) : ℤ) : ℤ) : ℝ) := by
    let : Fintype (monicOfDegree F n) := (monicOfDegree_finite (F := F) n).fintype
    rw [tsum_fintype]
    have hfin : (∑ f : monicOfDegree F n, (Λ (f : F[X]) : ℝ) * (Λ ((f : F[X]) + h) : ℝ)) =
        ∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset, (Λ f : ℝ) * (Λ (f + h) : ℝ) := by
      refine Finset.sum_nbij (fun f : monicOfDegree F n ↦ (f : F[X])) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro f _; exact (Set.Finite.mem_toFinset _).mpr f.2
      · intro f₁ _ f₂ _ hEq; exact Subtype.ext hEq
      · intro f hf
        exact ⟨⟨f, (Set.Finite.mem_toFinset _).mp hf⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
    rw [hfin]
    push_cast
    rfl
  -- Apply the Symmetric Vaughan identity and split `T₄ = region4ATerm + region4BTerm`.
  have hvaughan := symmetric_vaughan_identity (F := F) n (9 * n / 20) hhdeg
  rw [T4_eq_region4A_add_region4B (F := F) n (9 * n / 20) h] at hvaughan
  have hvaughanR :
      ((∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
          (Λ f : ℤ) * (Λ (f + h) : ℤ) : ℤ) : ℝ) =
        ((∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
            vonMangoldtLe (9 * n / 20) f * (Λ (f + h) : ℤ) : ℤ) : ℝ) +
        ((∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
            (Λ f : ℤ) * vonMangoldtLe (9 * n / 20) (f + h) : ℤ) : ℝ) -
        (∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
            (vonMangoldtLe (9 * n / 20) f : ℝ) * (vonMangoldtLe (9 * n / 20) (f + h) : ℝ)) +
        (region4ATerm (F := F) (9 * n / 20) n h : ℝ) +
        (region4BTerm (F := F) (9 * n / 20) n h : ℝ) := by
    have hc := congrArg (Int.cast (R := ℝ)) hvaughan
    simp only [Int.cast_add, Int.cast_sub] at hc
    rw [hc]
    have hT3cast : ((∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
        vonMangoldtLe (9 * n / 20) f * vonMangoldtLe (9 * n / 20) (f + h) : ℤ) : ℝ) =
        ∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
          (vonMangoldtLe (9 * n / 20) f : ℝ) * (vonMangoldtLe (9 * n / 20) (f + h) : ℝ) := by
      push_cast; rfl
    rw [hT3cast]
    ring
  -- Regroup into the four bounded pieces: `(T₁ - M₁) + (T₂ - M₁) + ((2 M₁ - T₃) - 𝔖_q q^n) + 4A`.
  set E₁ : ℝ := ((∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
      vonMangoldtLe (9 * n / 20) f * (Λ (f + h) : ℤ) : ℤ) : ℝ) -
    M1Term (F := F) (9 * n / 20) n h
  set E₂ : ℝ := ((∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
      (Λ f : ℤ) * vonMangoldtLe (9 * n / 20) (f + h) : ℤ) : ℝ) -
    M1Term (F := F) (9 * n / 20) n h
  set E₃ : ℝ := (2 * M1Term (F := F) (9 * n / 20) n h -
      ∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
        (vonMangoldtLe (9 * n / 20) f : ℝ) * (vonMangoldtLe (9 * n / 20) (f + h) : ℝ)) -
    𝔖_q h * (Nat.card F : ℝ) ^ n
  set E₄ : ℝ := (region4ATerm (F := F) (9 * n / 20) n h : ℝ)
  have hregroup :
      ((∑' f : monicOfDegree F n, (Λ (f : F[X]) : ℝ) * (Λ ((f : F[X]) + h) : ℝ)) -
          𝔖_q h * q ^ n) - (region4BTerm (F := F) (9 * n / 20) n h : ℝ) =
        E₁ + E₂ + E₃ + E₄ := by
    rw [htsum, hvaughanR]
    simp only [E₁, E₂, E₃, E₄, hcard_eq]
    ring
  rw [hregroup]
  have hrpow_mono : q ^ ((1 - 1 / 10 : ℝ) * (n : ℝ)) ≤ q ^ ((1 - (1 / 25 : ℝ)) * (n : ℝ)) := by
    refine Real.rpow_le_rpow_of_exponent_le hq_gt1.le ?_
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hE₁ : |E₁| ≤ C₁ * q ^ ((1 - (1 / 25 : ℝ)) * (n : ℝ)) :=
    (T1_sub_M1Term_le hn1 hL hhdeg).trans (hcube n)
  have hE₂ : |E₂| ≤ C₁ * q ^ ((1 - (1 / 25 : ℝ)) * (n : ℝ)) :=
    (T2_sub_M1Term_le hn1 hL hhdeg).trans (hcube n)
  have hE₃ : |E₃| ≤ C₂ * q ^ ((1 - (1 / 25 : ℝ)) * (n : ℝ)) := by
    have h := hmain n hhdeg
    rw [hcard_eq] at h
    simpa only [E₃, hcard_eq] using h.trans (mul_le_mul_of_nonneg_left hrpow_mono hC₂)
  have hE₄ : |E₄| ≤ C₃ * q ^ ((1 - (1 / 25 : ℝ)) * (n : ℝ)) := by
    have h := h4A n hhdeg
    rw [hcard_eq] at h
    exact h.trans (mul_le_mul_of_nonneg_left hrpow_mono hC₃)
  have htri : |E₁ + E₂ + E₃ + E₄| ≤ |E₁| + |E₂| + |E₃| + |E₄| := by
    have h1 := abs_add_le (E₁ + E₂ + E₃) E₄
    have h2 := abs_add_le (E₁ + E₂) E₃
    have h3 := abs_add_le E₁ E₂
    linarith
  have hrpow_nn : 0 ≤ q ^ ((1 - (1 / 25 : ℝ)) * (n : ℝ)) := Real.rpow_nonneg hq_pos.le _
  nlinarith

end VaughanReduction

/-! ## §3. Corollaries from a Region-4B power saving -/

section Region4BCorollaries

/-- General finite-field deduction of quantitative twin primes from a uniform power-saving bound
on `region4BTerm (9 * n / 20) n h`. -/
theorem twin_primes_of_region4B_bound_general {F : Type} [Field F] [Fintype F]
    (hq : 4 ≤ Fintype.card F)
    {δ_4B : ℝ} (hδ_4B : 0 < δ_4B)
    (h4B : ∀ h : F[X], h ≠ 0 →
      ∃ C_4B > (0 : ℝ), ∀ n : ℕ, h.degree < n →
        |(region4BTerm (F := F) (9 * n / 20) n h : ℝ)| ≤
          C_4B * (Fintype.card F : ℝ) ^ ((1 - δ_4B) * (n : ℝ))) :
    ∃ δ > (0 : ℝ),
      ∀ h : F[X], h ≠ 0 →
        ∃ C > (0 : ℝ),
          ∀ n : ℕ, h.degree < n →
            |(∑' f : monicOfDegree F n,
                (Λ (f : F[X]) : ℝ) * (Λ ((f : F[X]) + h) : ℝ)) -
              𝔖_q h * (Fintype.card F : ℝ) ^ n| ≤
            C * (Fintype.card F : ℝ) ^ ((1 - δ) * (n : ℝ)) := by
  set δ : ℝ := min (1 / 25 : ℝ) δ_4B
  have hδ_pos : 0 < δ := lt_min (by norm_num) hδ_4B
  have hq_ge1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast (by omega : 1 ≤ Fintype.card F)
  refine ⟨δ, hδ_pos, fun h hh ↦ ?_⟩
  obtain ⟨C₁, hC₁, hred⟩ := twin_primes_vaughan_reduction hq hh
  obtain ⟨C₂, hC₂, hB⟩ := h4B h hh
  refine ⟨C₁ + C₂, by linarith, fun n hhdeg ↦ ?_⟩
  have hsplit :
      (∑' f : monicOfDegree F n, (Λ (f : F[X]) : ℝ) * (Λ ((f : F[X]) + h) : ℝ)) -
        𝔖_q h * (Fintype.card F : ℝ) ^ n =
      (((∑' f : monicOfDegree F n, (Λ (f : F[X]) : ℝ) * (Λ ((f : F[X]) + h) : ℝ)) -
          𝔖_q h * (Fintype.card F : ℝ) ^ n) -
        (region4BTerm (F := F) (9 * n / 20) n h : ℝ)) +
      (region4BTerm (F := F) (9 * n / 20) n h : ℝ) := by ring
  rw [hsplit]
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hexp₁ : (1 - (1 / 25 : ℝ)) * (n : ℝ) ≤ (1 - δ) * (n : ℝ) := by
    have : δ ≤ (1 / 25 : ℝ) := min_le_left _ _
    nlinarith
  have hexp₂ : (1 - δ_4B) * (n : ℝ) ≤ (1 - δ) * (n : ℝ) := by
    have : δ ≤ δ_4B := min_le_right _ _
    nlinarith
  have h1 := (hred n hhdeg).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq_ge1 hexp₁) hC₁.le)
  have h2 := (hB n hhdeg).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq_ge1 hexp₂) hC₂.le)
  calc |(((∑' f : monicOfDegree F n, (Λ (f : F[X]) : ℝ) * (Λ ((f : F[X]) + h) : ℝ)) -
            𝔖_q h * (Fintype.card F : ℝ) ^ n) -
          (region4BTerm (F := F) (9 * n / 20) n h : ℝ)) +
        (region4BTerm (F := F) (9 * n / 20) n h : ℝ)|
      ≤ |((∑' f : monicOfDegree F n, (Λ (f : F[X]) : ℝ) * (Λ ((f : F[X]) + h) : ℝ)) -
            𝔖_q h * (Fintype.card F : ℝ) ^ n) -
          (region4BTerm (F := F) (9 * n / 20) n h : ℝ)| +
        |(region4BTerm (F := F) (9 * n / 20) n h : ℝ)| := abs_add_le _ _
    _ ≤ C₁ * (Fintype.card F : ℝ) ^ ((1 - δ) * (n : ℝ)) +
        C₂ * (Fintype.card F : ℝ) ^ ((1 - δ) * (n : ℝ)) := add_le_add h1 h2
    _ = (C₁ + C₂) * (Fintype.card F : ℝ) ^ ((1 - δ) * (n : ℝ)) := by ring

section CharTwoCorollary

variable {a : ℕ}

local notation "q" => (2 : ℕ) ^ a
local notation "𝔽_q" => GaloisField 2 a

/-- **Characteristic-2 twin primes from a Region-4B saving**:
given `q = 2 ^ a ≥ 2 ^ 19` and a uniform power saving `δ_4B > 0` for
`region4BTerm (9 * n / 20) n h` over `𝔽_q = GaloisField 2 a`, deduces the exact statement
of `twin_primes_char_two` (with `δ = min (1 / 25) δ_4B > 0`). -/
theorem twin_primes_of_region4B_bound (hq : q ≥ 2 ^ 19)
    {δ_4B : ℝ} (hδ_4B : 0 < δ_4B)
    (h4B : ∀ h : 𝔽_q[X], h ≠ 0 →
      ∃ C_4B > (0 : ℝ), ∀ n : ℕ, h.degree < n →
        |(region4BTerm (F := 𝔽_q) (9 * n / 20) n h : ℝ)| ≤
          C_4B * (q : ℝ) ^ ((1 - δ_4B) * n)) :
    ∃ δ > (0 : ℝ),
      ∀ h : 𝔽_q[X], h ≠ 0 →
        ∃ C > (0 : ℝ),
          ∀ n : ℕ, h.degree < n →
            |(∑' f : monicOfDegree 𝔽_q n,
                (Λ (f : 𝔽_q[X]) : ℝ) * (Λ (f + h : 𝔽_q[X]) : ℝ)) -
              𝔖_q h * (q : ℝ) ^ n| ≤
            C * (q : ℝ) ^ ((1 - δ) * n) := by
  let : Fintype 𝔽_q := Fintype.ofFinite 𝔽_q
  have ha : a ≠ 0 := by
    intro h0
    subst h0
    norm_num at hq
  have hcard : Fintype.card 𝔽_q = q := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 a ha
  have hcardR : (Fintype.card 𝔽_q : ℝ) = (q : ℝ) := by
    rw [hcard]
    push_cast
    rfl
  have hq4 : 4 ≤ Fintype.card 𝔽_q := by
    rw [hcard]
    omega
  have h4B' : ∀ h : 𝔽_q[X], h ≠ 0 →
      ∃ C_4B > (0 : ℝ), ∀ n : ℕ, h.degree < n →
        |(region4BTerm (F := 𝔽_q) (9 * n / 20) n h : ℝ)| ≤
          C_4B * (Fintype.card 𝔽_q : ℝ) ^ ((1 - δ_4B) * (n : ℝ)) := by
    simpa only [hcardR] using h4B
  simpa only [hcardR] using twin_primes_of_region4B_bound_general hq4 hδ_4B h4B'

end CharTwoCorollary

end Region4BCorollaries

end ChowlaAndTwinPrimeOverFqT
