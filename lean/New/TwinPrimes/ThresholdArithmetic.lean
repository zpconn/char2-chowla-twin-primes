import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Statements

/-!
# Real-analytic and combinatorial threshold arithmetic for characteristic-2 twin primes

This file proves unconditionally (pure Mathlib + `Statements`, zero `sorry`, zero extra axioms)
all real-analytic and combinatorial threshold inequalities required for `twin_primes_char_two`
at the explicit threshold `q = 2 ^ a ≥ 2 ^ 19 = 524288`:

1. **The binary entropy / `c = 2` Betti growth function `betaTwo`:**
   * `betaTwo α := 2 * α ^ α / (α - 1) ^ (α - 1)`
   * `betaTwo_pos`, `betaTwo_strictMono`, `betaTwo_mono`, `betaTwo_lt_two_mul_exp`
   * `two_pow_mul_choose_le_betaTwo_pow`, `sum_two_pow_mul_choose_le_betaTwo`, and the
     monotonic corollary `sum_two_pow_mul_choose_le_betaTwo_of_le`.

2. **Exact numerical certification of `q ≥ 2 ^ 19` (`s* = 969 / 1000`, `η₃ = 1 / 500`):**
   * **Sum 2 rate** (`betaTwo_six_lt_two_pow_19_rpow`, `sum2_rate_le`, `sum2_rate_of_le`,
     `sum2_rate_lt_one`) at `α₂ ≤ 6`, `t_cut = 969 / 2000`, `E₂ ≥ 535 / 2062`.
   * **Sum 3 rate** (`betaTwo_alpha3_sq_lt_two_pow_19`, `sum3_rate_le`, `sum3_rate_of_le`,
     `sum3_rate_lt_one`) at `α₃ = 4 / ((1 - 1 / 500) * (1 - 969 / 1000)) = 2000000 / 15469`.

3. **3-Regime, 5-Bound large-prime exceptional-measure exponent closure:**
   * Exact piecewise-linear / Deligne exponent functions `boundI`, `boundIIStar`, `boundIV`,
     `boundVI`, `dStar`, `boundVII` matching the 5-bound Lemma 1 covering on
     `0 ≤ α_b ≤ α_d ≤ 55 / 100`, `α_b + α_d ≤ 969 / 1000`, `aBits ≥ 19`.
   * `lemma1_five_bound_cases` (with explicit geometric side conditions on every branch) and
     `lemma1_five_bound_closure` (uniform negative exponent margin `≤ -3 / 1000`).
-/

set_option autoImplicit false

namespace ChowlaAndTwinPrimeOverFqT

/-! ## §1. The binary entropy / `c = 2` Betti growth function `betaTwo` -/

section BetaTwo

/-- The `c = 2` Betti growth rate `β₂(α) = 2 * α^α / (α - 1)^(α - 1)` for `α > 1`. -/
noncomputable def betaTwo (α : ℝ) : ℝ :=
  2 * α ^ α / (α - 1) ^ (α - 1)

/-- `betaTwo α > 0` for all `α > 1`. -/
theorem betaTwo_pos {α : ℝ} (hα : 1 < α) : 0 < betaTwo α := by
  unfold betaTwo
  have h1 : 0 < α := by linarith
  have h2 : 0 < α - 1 := by linarith
  positivity

/-- Logarithmic representation `betaTwo α = exp (log 2 + α log α - (α - 1) log (α - 1))`
for `α > 1`. -/
lemma betaTwo_eq_exp {α : ℝ} (hα : 1 < α) :
    betaTwo α = Real.exp (Real.log 2 + α * Real.log α - (α - 1) * Real.log (α - 1)) := by
  have h0 : 0 < α := by linarith
  have h1 : 0 < α - 1 := by linarith
  unfold betaTwo
  rw [Real.exp_sub, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2),
    Real.rpow_def_of_pos h0, Real.rpow_def_of_pos h1, mul_comm (Real.log α) α,
    mul_comm (Real.log (α - 1)) (α - 1)]

/-- `betaTwo α = 2 * α * (1 + 1 / (α - 1)) ^ (α - 1)` for `α > 1`. -/
lemma betaTwo_eq_mul_one_add_inv {α : ℝ} (hα : 1 < α) :
    betaTwo α = 2 * α * (1 + 1 / (α - 1)) ^ (α - 1) := by
  have h0 : 0 < α := by linarith
  have h1 : 0 < α - 1 := by linarith
  have hfrac : 1 + 1 / (α - 1) = α / (α - 1) := by
    field_simp [h1.ne']
    ring
  rw [hfrac, Real.div_rpow h0.le h1.le]
  unfold betaTwo
  have hpow : α ^ α = α * α ^ (α - 1) := by
    calc α ^ α = α ^ (1 + (α - 1)) := by congr 1; ring
      _ = α ^ (1 : ℝ) * α ^ (α - 1) := Real.rpow_add h0 1 (α - 1)
      _ = α * α ^ (α - 1) := by rw [Real.rpow_one]
  rw [hpow]
  ring

/-- `betaTwo α > 2 * α` for all `α > 1` (in particular `betaTwo α > 2 > 1`). -/
lemma two_mul_lt_betaTwo {α : ℝ} (hα : 1 < α) : 2 * α < betaTwo α := by
  rw [betaTwo_eq_mul_one_add_inv hα]
  have h0 : 0 < α := by linarith
  have h1 : 0 < α - 1 := by linarith
  have hbase : 1 < 1 + 1 / (α - 1) := by
    have : 0 < 1 / (α - 1) := by positivity
    linarith
  have hpow : 1 < (1 + 1 / (α - 1)) ^ (α - 1) := Real.one_lt_rpow hbase h1
  nlinarith

/-- Sharp elementary upper bound `betaTwo α < 2 * α * exp 1` for all `α > 1`. -/
theorem betaTwo_lt_two_mul_exp {α : ℝ} (hα : 1 < α) :
    betaTwo α < 2 * α * Real.exp 1 := by
  rw [betaTwo_eq_mul_one_add_inv hα]
  have h0 : 0 < α := by linarith
  have h1 : 0 < α - 1 := by linarith
  have hinv_pos : 0 < 1 / (α - 1) := by positivity
  have hbase_pos : 0 < 1 + 1 / (α - 1) := by linarith
  have hbase_ne : 1 + 1 / (α - 1) ≠ 1 := by linarith
  have hlog : Real.log (1 + 1 / (α - 1)) < 1 / (α - 1) := by
    have h := Real.log_lt_sub_one_of_pos hbase_pos hbase_ne
    linarith
  have hmul : Real.log (1 + 1 / (α - 1)) * (α - 1) < 1 := by
    have h := mul_lt_mul_of_pos_right hlog h1
    rwa [one_div_mul_cancel h1.ne'] at h
  have hpow : (1 + 1 / (α - 1)) ^ (α - 1) < Real.exp 1 := by
    rw [Real.rpow_def_of_pos hbase_pos]
    exact Real.exp_lt_exp.mpr hmul
  exact mul_lt_mul_of_pos_left hpow (by linarith)

/-- The logarithmic derivative of `betaTwo` on `(1, ∞)`. -/
private lemma hasDerivAt_log_betaTwo {x : ℝ} (hx : 1 < x) :
    HasDerivAt (fun t : ℝ ↦ Real.log 2 + t * Real.log t - (t - 1) * Real.log (t - 1))
      (Real.log x - Real.log (x - 1)) x := by
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x - 1 ≠ 0 := by linarith
  have hA : HasDerivAt (fun t : ℝ ↦ t * Real.log t) (1 * Real.log x + x * x⁻¹) x :=
    (hasDerivAt_id x).mul (Real.hasDerivAt_log hx0)
  have hsub : HasDerivAt (fun t : ℝ ↦ t - 1) 1 x := (hasDerivAt_id x).sub_const 1
  have hlog_sub : HasDerivAt (fun t : ℝ ↦ Real.log (t - 1)) (1 / (x - 1)) x :=
    hsub.log hx1
  have hB : HasDerivAt (fun t : ℝ ↦ (t - 1) * Real.log (t - 1))
      (1 * Real.log (x - 1) + (x - 1) * (1 / (x - 1))) x :=
    hsub.mul hlog_sub
  have hC := ((hasDerivAt_const x (Real.log 2)).add hA).sub hB
  convert hC using 1
  field_simp [hx0, hx1]
  ring

/-- `betaTwo` is continuous on `(1, ∞)`. -/
theorem betaTwo_continuousOn : ContinuousOn betaTwo (Set.Ioi 1) := by
  let g : ℝ → ℝ := fun t ↦ Real.log 2 + t * Real.log t - (t - 1) * Real.log (t - 1)
  have hg_cont : ContinuousOn g (Set.Ioi 1) := fun x hx ↦
    (hasDerivAt_log_betaTwo hx).continuousAt.continuousWithinAt
  exact (Real.continuous_exp.comp_continuousOn hg_cont).congr fun x hx ↦ betaTwo_eq_exp hx

/-- `betaTwo` is strictly increasing on `(1, ∞)`. -/
theorem betaTwo_strictMono : StrictMonoOn betaTwo (Set.Ioi 1) := by
  let g : ℝ → ℝ := fun x ↦ Real.log 2 + x * Real.log x - (x - 1) * Real.log (x - 1)
  have hg_cont : ContinuousOn g (Set.Ioi 1) := fun x hx ↦
    (hasDerivAt_log_betaTwo hx).continuousAt.continuousWithinAt
  have hg_pos : ∀ x ∈ interior (Set.Ioi 1), 0 < deriv g x := by
    rw [isOpen_Ioi.interior_eq]
    intro x hx
    rw [(hasDerivAt_log_betaTwo hx).deriv]
    rw [Set.mem_Ioi] at hx
    have hlt : Real.log (x - 1) < Real.log x := Real.log_lt_log (by linarith) (by linarith)
    linarith
  have hg_mono : StrictMonoOn g (Set.Ioi 1) :=
    strictMonoOn_of_deriv_pos (convex_Ioi 1) hg_cont hg_pos
  intro x hx y hy hxy
  rw [betaTwo_eq_exp hx, betaTwo_eq_exp hy]
  exact Real.exp_lt_exp.mpr (hg_mono hx hy hxy)

/-- `betaTwo` is monotone on `(1, ∞)`. -/
theorem betaTwo_mono : MonotoneOn betaTwo (Set.Ioi 1) :=
  betaTwo_strictMono.monotoneOn

/-- Monotonicity of `r ↦ 2 ^ r * choose K r` for `0 ≤ r ≤ D` when `2 * D ≤ K`. -/
lemma two_pow_mul_choose_le_of_le {D K : ℕ} (hK : 2 * D ≤ K) {r : ℕ} (hr : r ≤ D) :
    2 ^ r * Nat.choose K r ≤ 2 ^ D * Nat.choose K D := by
  have hstep : ∀ j : ℕ, j < D →
      2 ^ j * Nat.choose K j ≤ 2 ^ (j + 1) * Nat.choose K (j + 1) := by
    intro j hj
    have hrel : Nat.choose K (j + 1) * (j + 1) = Nat.choose K j * (K - j) :=
      Nat.choose_succ_right_eq K j
    have hle : j + 1 ≤ 2 * (K - j) := by omega
    have hmul : (2 ^ j * Nat.choose K j) * (j + 1) ≤
        (2 ^ (j + 1) * Nat.choose K (j + 1)) * (j + 1) := by
      calc (2 ^ j * Nat.choose K j) * (j + 1)
          ≤ (2 ^ j * Nat.choose K j) * (2 * (K - j)) := Nat.mul_le_mul_left _ hle
        _ = 2 ^ (j + 1) * (Nat.choose K j * (K - j)) := by ring
        _ = 2 ^ (j + 1) * (Nat.choose K (j + 1) * (j + 1)) := by rw [← hrel]
        _ = (2 ^ (j + 1) * Nat.choose K (j + 1)) * (j + 1) := by ring
    exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos j)
  have hiter : ∀ t : ℕ, r + t ≤ D →
      2 ^ r * Nat.choose K r ≤ 2 ^ (r + t) * Nat.choose K (r + t) := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      have h1 : r + t < D := by omega
      exact (ih (by omega)).trans (hstep (r + t) h1)
  have hres := hiter (D - r) (by omega)
  rwa [Nat.add_sub_of_le hr] at hres

/-- Single binomial term bound: for `1 ≤ D < K`,
`2 ^ D * choose K D ≤ (betaTwo (K / D)) ^ D`. -/
theorem two_pow_mul_choose_le_betaTwo_pow {D K : ℕ} (hD : 1 ≤ D) (hDK : D < K) :
    (2 : ℝ) ^ D * (Nat.choose K D : ℝ) ≤ (betaTwo ((K : ℝ) / (D : ℝ))) ^ D := by
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hDK_R : (D : ℝ) < (K : ℝ) := by exact_mod_cast hDK
  set α : ℝ := (K : ℝ) / (D : ℝ)
  have hα1 : 1 < α := (one_lt_div hDpos).mpr hDK_R
  have hα0 : 0 < α := by linarith
  have hα_sub : 0 < α - 1 := by linarith
  set x : ℝ := (D : ℝ) / (K : ℝ)
  have hx_pos : 0 < x := div_pos hDpos hKpos
  have h1x_pos : 0 < 1 - x := by
    have : x < 1 := (div_lt_one hKpos).mpr hDK_R
    linarith
  have hbinom : x ^ D * (1 - x) ^ (K - D) * (Nat.choose K D : ℝ) ≤ 1 := by
    have hsum : ∑ r ∈ Finset.range (K + 1),
        x ^ r * (1 - x) ^ (K - r) * (Nat.choose K r : ℝ) = 1 := by
      have h := add_pow x (1 - x) K
      rw [add_sub_cancel, one_pow] at h
      exact h.symm
    calc x ^ D * (1 - x) ^ (K - D) * (Nat.choose K D : ℝ)
        ≤ ∑ r ∈ Finset.range (K + 1), x ^ r * (1 - x) ^ (K - r) * (Nat.choose K r : ℝ) :=
          Finset.single_le_sum (f := fun r ↦ x ^ r * (1 - x) ^ (K - r) * (Nat.choose K r : ℝ))
            (fun r _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_lt hDK))
      _ = 1 := hsum
  -- Express `x` and `1 - x` in terms of `α` to match `(betaTwo α) ^ D`.
  have hx_eq : x = α⁻¹ := by
    simp only [x, α, inv_div]
  have h1x_eq : 1 - x = (α - 1) / α := by
    rw [hx_eq]
    field_simp [hα0.ne']
  have hαD : α * (D : ℝ) = (K : ℝ) := by
    simp only [α]
    field_simp [hDpos.ne']
  have hα1D : (α - 1) * (D : ℝ) = ((K - D : ℕ) : ℝ) := by
    rw [Nat.cast_sub (le_of_lt hDK)]
    simp only [α]
    field_simp [hDpos.ne']
  have hbeta_pow : (betaTwo α) ^ D = 2 ^ D * α ^ K / (α - 1) ^ (K - D) := by
    unfold betaTwo
    rw [div_pow, mul_pow]
    have hnum : (α ^ α) ^ D = α ^ K := by
      rw [← Real.rpow_natCast (α ^ α) D, ← Real.rpow_mul hα0.le, hαD, Real.rpow_natCast]
    have hden : ((α - 1) ^ (α - 1)) ^ D = (α - 1) ^ (K - D) := by
      rw [← Real.rpow_natCast ((α - 1) ^ (α - 1)) D, ← Real.rpow_mul hα_sub.le, hα1D,
        Real.rpow_natCast]
    rw [hnum, hden]
  have hprod_eq : x ^ D * (1 - x) ^ (K - D) * (betaTwo α) ^ D = (2 : ℝ) ^ D := by
    rw [h1x_eq, hx_eq, hbeta_pow, inv_pow, div_pow (α - 1) α]
    have hpow_add : α ^ D * α ^ (K - D) = α ^ K := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hDK)]
    have hαK_ne : α ^ K ≠ 0 := pow_ne_zero K hα0.ne'
    have hα1_ne : (α - 1) ^ (K - D) ≠ 0 := pow_ne_zero (K - D) hα_sub.ne'
    calc (α ^ D)⁻¹ * ((α - 1) ^ (K - D) / α ^ (K - D)) * (2 ^ D * α ^ K / (α - 1) ^ (K - D))
        = (2 : ℝ) ^ D * (α ^ K / (α ^ D * α ^ (K - D))) *
            ((α - 1) ^ (K - D) / (α - 1) ^ (K - D)) := by ring
      _ = (2 : ℝ) ^ D * 1 * 1 := by
          rw [hpow_add, div_self hαK_ne, div_self hα1_ne]
      _ = (2 : ℝ) ^ D := by ring
  have hweight_pos : 0 < x ^ D * (1 - x) ^ (K - D) := by positivity
  have hmul : x ^ D * (1 - x) ^ (K - D) * ((2 : ℝ) ^ D * (Nat.choose K D : ℝ)) ≤
      x ^ D * (1 - x) ^ (K - D) * (betaTwo α) ^ D := by
    rw [hprod_eq]
    have h1 := mul_le_mul_of_nonneg_left hbinom (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ D)
    linarith
  exact le_of_mul_le_mul_left hmul hweight_pos

/-- **Binomial Sum Upper Bound:**
For integers `D ≥ 1` and `K ≥ 2 * D`,
`∑ r ∈ Finset.range (D + 1), 2 ^ r * choose K r ≤ (D + 1) * (betaTwo (K / D)) ^ D`. -/
theorem sum_two_pow_mul_choose_le_betaTwo {D K : ℕ} (hD : 1 ≤ D) (hK : 2 * D ≤ K) :
    ∑ r ∈ Finset.range (D + 1), (2 : ℝ) ^ r * (Nat.choose K r : ℝ) ≤
      (D + 1 : ℝ) * (betaTwo ((K : ℝ) / (D : ℝ))) ^ D := by
  have hDK : D < K := by omega
  calc ∑ r ∈ Finset.range (D + 1), (2 : ℝ) ^ r * (Nat.choose K r : ℝ)
      ≤ ∑ _r ∈ Finset.range (D + 1), (2 : ℝ) ^ D * (Nat.choose K D : ℝ) := by
        refine Finset.sum_le_sum fun r hr ↦ ?_
        have hrD : r ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        exact_mod_cast two_pow_mul_choose_le_of_le hK hrD
    _ = (D + 1 : ℝ) * ((2 : ℝ) ^ D * (Nat.choose K D : ℝ)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    _ ≤ (D + 1 : ℝ) * (betaTwo ((K : ℝ) / (D : ℝ))) ^ D := by
        exact mul_le_mul_of_nonneg_left (two_pow_mul_choose_le_betaTwo_pow hD hDK) (by positivity)

/-- **Monotonic Binomial Sum Upper Bound:**
For any `D ≥ 1`, any `K : ℕ`, and any `α ≥ 2` with `(K : ℝ) / (D : ℝ) ≤ α`,
`∑ r ∈ Finset.range (D + 1), 2 ^ r * choose K r ≤ (D + 1) * (betaTwo α) ^ D`.
(No lower bound on `K` is needed: when `K < 2 * D`, monotonicity of `choose` in `K`
reduces directly to `K' = 2 * D`.) -/
theorem sum_two_pow_mul_choose_le_betaTwo_of_le {D K : ℕ} {α : ℝ}
    (hD : 1 ≤ D) (hα : 2 ≤ α) (hKD : (K : ℝ) / (D : ℝ) ≤ α) :
    ∑ r ∈ Finset.range (D + 1), (2 : ℝ) ^ r * (Nat.choose K r : ℝ) ≤
      (D + 1 : ℝ) * (betaTwo α) ^ D := by
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  by_cases hK : 2 * D ≤ K
  · have hratio_gt : 1 < (K : ℝ) / (D : ℝ) := by
      have hK_R : (2 : ℝ) * (D : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      have : (2 : ℝ) ≤ (K : ℝ) / (D : ℝ) := (le_div_iff₀ hDpos).mpr hK_R
      linarith
    have hbeta_le : betaTwo ((K : ℝ) / (D : ℝ)) ≤ betaTwo α :=
      betaTwo_mono hratio_gt (by linarith : (1 : ℝ) < α) hKD
    have hpow_le : (betaTwo ((K : ℝ) / (D : ℝ))) ^ D ≤ (betaTwo α) ^ D :=
      pow_le_pow_left₀ (betaTwo_pos hratio_gt).le hbeta_le D
    exact (sum_two_pow_mul_choose_le_betaTwo hD hK).trans
      (mul_le_mul_of_nonneg_left hpow_le (by positivity))
  · have hK_le : K ≤ 2 * D := by omega
    have hsum_le : ∑ r ∈ Finset.range (D + 1), (2 : ℝ) ^ r * (Nat.choose K r : ℝ) ≤
        ∑ r ∈ Finset.range (D + 1), (2 : ℝ) ^ r * (Nat.choose (2 * D) r : ℝ) := by
      refine Finset.sum_le_sum fun r _ ↦ ?_
      have hch : Nat.choose K r ≤ Nat.choose (2 * D) r := Nat.choose_le_choose r hK_le
      have hchR : (Nat.choose K r : ℝ) ≤ (Nat.choose (2 * D) r : ℝ) := by exact_mod_cast hch
      exact mul_le_mul_of_nonneg_left hchR (by positivity)
    have hratio2 : ((2 * D : ℕ) : ℝ) / (D : ℝ) = 2 := by
      push_cast
      field_simp [hDpos.ne']
    have hbeta_le : betaTwo 2 ≤ betaTwo α :=
      betaTwo_mono (by norm_num : (1 : ℝ) < 2) (by linarith : (1 : ℝ) < α) hα
    have hpow_le : (betaTwo 2) ^ D ≤ (betaTwo α) ^ D :=
      pow_le_pow_left₀ (betaTwo_pos (by norm_num : (1 : ℝ) < 2)).le hbeta_le D
    calc ∑ r ∈ Finset.range (D + 1), (2 : ℝ) ^ r * (Nat.choose K r : ℝ)
        ≤ ∑ r ∈ Finset.range (D + 1), (2 : ℝ) ^ r * (Nat.choose (2 * D) r : ℝ) := hsum_le
      _ ≤ (D + 1 : ℝ) * (betaTwo (((2 * D : ℕ) : ℝ) / (D : ℝ))) ^ D :=
          sum_two_pow_mul_choose_le_betaTwo hD le_rfl
      _ = (D + 1 : ℝ) * (betaTwo 2) ^ D := by rw [hratio2]
      _ ≤ (D + 1 : ℝ) * (betaTwo α) ^ D := mul_le_mul_of_nonneg_left hpow_le (by positivity)

end BetaTwo

/-! ## §2. Exact numerical certification of `q ≥ 2 ^ 19` for Sum 2 and Sum 3 -/

section NumericalThreshold

/-- Exact rational value of `betaTwo 6`. -/
lemma betaTwo_six_eq : betaTwo 6 = 93312 / 3125 := by
  unfold betaTwo
  have h5 : (6 : ℝ) - 1 = 5 := by norm_num
  have h6 : (6 : ℝ) ^ (6 : ℝ) = (6 : ℝ) ^ (6 : ℕ) := by simp
  have h5p : (5 : ℝ) ^ (5 : ℝ) = (5 : ℝ) ^ (5 : ℕ) := by simp
  rw [h5, h6, h5p]
  norm_num

/-- Sharp rational upper bound `betaTwo 6 < 2 ^ (54 / 11)` via `betaTwo 6 < 30` and `30 ^ 11 < 2 ^ 54`. -/
lemma thirty_lt_two_rpow : (30 : ℝ) < (2 : ℝ) ^ (54 / 11 : ℝ) := by
  have hpow : ((30 : ℝ)) ^ (11 : ℕ) < ((2 : ℝ) ^ (54 / 11 : ℝ)) ^ (11 : ℕ) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (54 / 11 : ℝ)) 11,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  by_contra hge
  push Not at hge
  have hle : ((2 : ℝ) ^ (54 / 11 : ℝ)) ^ (11 : ℕ) ≤ (30 : ℝ) ^ (11 : ℕ) :=
    pow_le_pow_left₀ (by positivity) hge 11
  linarith

/-- Slack-tolerant upper bound `betaTwo (601 / 100) < 30` (handles `O(1/n)` integer-rounding slack
in Sum 2 for large `n`). -/
lemma betaTwo_six_add_slack_lt_30 : betaTwo (601 / 100) < 30 := by
  let g : ℝ → ℝ := fun t ↦ Real.log 2 + t * Real.log t - (t - 1) * Real.log (t - 1)
  have hg_cont : ContinuousOn g (Set.Icc 6 (601 / 100)) := fun x hx ↦
    (hasDerivAt_log_betaTwo (by linarith [hx.1])).continuousAt.continuousWithinAt
  have hg_deriv : ∀ x ∈ Set.Ioo (6 : ℝ) (601 / 100),
      HasDerivAt g (Real.log x - Real.log (x - 1)) x := fun x hx ↦
    hasDerivAt_log_betaTwo (by linarith [hx.1])
  obtain ⟨c, hc, hslope⟩ :=
    exists_hasDerivAt_eq_slope g (fun x ↦ Real.log x - Real.log (x - 1))
      (by norm_num : (6 : ℝ) < 601 / 100) hg_cont hg_deriv
  have hc0 : 0 < c := by linarith [hc.1]
  have hc1 : 0 < c - 1 := by linarith [hc.1]
  have hlog_le : Real.log c - Real.log (c - 1) < 1 / 5 := by
    rw [← Real.log_div hc0.ne' hc1.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos hc0 hc1)
    have h2 : c / (c - 1) - 1 = 1 / (c - 1) := by
      field_simp [hc1.ne']
      ring
    have h3 : 1 / (c - 1) < 1 / 5 := one_div_lt_one_div_of_lt (by norm_num) (by linarith [hc.1])
    linarith
  have hdiff_lt : g (601 / 100) - g 6 < 1 / 500 := by
    have hsub_pos : (0 : ℝ) < 601 / 100 - 6 := by norm_num
    have hmul : g (601 / 100) - g 6 = (Real.log c - Real.log (c - 1)) * (601 / 100 - 6) := by
      rw [hslope, div_mul_cancel₀ _ hsub_pos.ne']
    rw [hmul]
    nlinarith
  have hexp_le : Real.exp (1 / 500 : ℝ) ≤ 500 / 499 := by
    have h1 : (499 / 500 : ℝ) ≤ Real.exp (-(1 / 500 : ℝ)) := by
      have h := Real.add_one_le_exp (-(1 / 500 : ℝ))
      linarith
    rw [Real.exp_neg] at h1
    have h2 := inv_anti₀ (by norm_num : (0 : ℝ) < 499 / 500) h1
    rw [inv_inv] at h2
    linarith
  have hbeta_eq : betaTwo (601 / 100) = betaTwo 6 * Real.exp (g (601 / 100) - g 6) := by
    rw [betaTwo_eq_exp (by norm_num), betaTwo_eq_exp (by norm_num), ← Real.exp_add]
    congr 1
    ring
  rw [hbeta_eq, betaTwo_six_eq]
  have hexp_lt : Real.exp (g (601 / 100) - g 6) < 500 / 499 :=
    (Real.exp_lt_exp.mpr hdiff_lt).trans_le hexp_le
  nlinarith

/-- Sharp rational upper bound `betaTwo 6 < 2 ^ (54 / 11)` via `betaTwo 6 < 30` and `30 ^ 11 < 2 ^ 54`. -/
lemma betaTwo_six_lt_two_rpow : betaTwo 6 < (2 : ℝ) ^ (54 / 11 : ℝ) := by
  have h1 : betaTwo 6 < 30 := by
    rw [betaTwo_six_eq]
    norm_num
  exact h1.trans thirty_lt_two_rpow

/-- Exact Sum 2 threshold inequality at `α₂ = 6`, `t_cut = 969 / 2000`, `E₂ = 535 / 2062`:
`betaTwo 6 < (2 ^ 19) ^ (535 / 2062)`. -/
theorem betaTwo_six_lt_two_pow_19_rpow :
    betaTwo 6 < ((2 : ℝ) ^ (19 : ℕ)) ^ (535 / 2062 : ℝ) := by
  calc betaTwo 6
      < (2 : ℝ) ^ (54 / 11 : ℝ) := betaTwo_six_lt_two_rpow
    _ < (2 : ℝ) ^ (19 * (535 / 2062) : ℝ) := by
        refine Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) ?_
        norm_num
    _ = ((2 : ℝ) ^ (19 : ℕ)) ^ (535 / 2062 : ℝ) := by
        rw [← Real.rpow_natCast (2 : ℝ) 19, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num

/-- Explicit exponential decay rate for Sum 2 at the worst-case corner `(α₂ = 6, E₂ = 535 / 2062)`:
for all `q ≥ 2 ^ 19`, `betaTwo 6 * q ^ (-(535 / 2062)) ≤ q ^ (-(1 / 1000))`. -/
theorem sum2_rate_le {q : ℝ} (hq : ((2 : ℝ) ^ (19 : ℕ)) ≤ q) :
    betaTwo 6 * q ^ (-(535 / 2062 : ℝ)) ≤ q ^ (-(1 / 1000 : ℝ)) := by
  have hq_pos : 0 < q := by
    have : (0 : ℝ) < (2 : ℝ) ^ (19 : ℕ) := by positivity
    linarith
  have hq1 : 1 ≤ q := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (19 : ℕ) := by norm_num
    linarith
  have h2_le : (2 : ℝ) ≤ q ^ ((1 : ℝ) / 19) := by
    have h := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (19 : ℕ)) hq
      (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 19)
    rwa [← Real.rpow_natCast (2 : ℝ) 19, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show (19 : ℕ) * ((1 : ℝ) / 19) = 1 by norm_num, Real.rpow_one] at h
  have hbeta_le : betaTwo 6 ≤ q ^ (54 / 209 : ℝ) := by
    calc betaTwo 6
        ≤ (2 : ℝ) ^ (54 / 11 : ℝ) := betaTwo_six_lt_two_rpow.le
      _ ≤ (q ^ ((1 : ℝ) / 19)) ^ (54 / 11 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) h2_le (by norm_num)
      _ = q ^ (54 / 209 : ℝ) := by
          rw [← Real.rpow_mul hq_pos.le]
          norm_num
  calc betaTwo 6 * q ^ (-(535 / 2062 : ℝ))
      ≤ q ^ (54 / 209 : ℝ) * q ^ (-(535 / 2062 : ℝ)) :=
        mul_le_mul_of_nonneg_right hbeta_le (by positivity)
    _ = q ^ ((54 / 209 : ℝ) + -(535 / 2062 : ℝ)) := (Real.rpow_add hq_pos _ _).symm
    _ ≤ q ^ (-(1 / 1000 : ℝ)) := by
        refine Real.rpow_le_rpow_of_exponent_le hq1 ?_
        norm_num

/-- Monotonic Sum 2 rate bound for any `1 < α ≤ 6`, `E₂ ≥ 535 / 2062`, and `q ≥ 2 ^ 19`. -/
theorem sum2_rate_of_le {q α E₂ : ℝ} (hq : ((2 : ℝ) ^ (19 : ℕ)) ≤ q)
    (hα1 : 1 < α) (hα6 : α ≤ 6) (hE₂ : 535 / 2062 ≤ E₂) :
    betaTwo α * q ^ (-E₂) ≤ q ^ (-(1 / 1000 : ℝ)) := by
  have hq1 : 1 ≤ q := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (19 : ℕ) := by norm_num
    linarith
  have hbeta_le : betaTwo α ≤ betaTwo 6 :=
    betaTwo_mono hα1 (by norm_num : (1 : ℝ) < 6) hα6
  have hqpow_le : q ^ (-E₂) ≤ q ^ (-(535 / 2062 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
  calc betaTwo α * q ^ (-E₂)
      ≤ betaTwo 6 * q ^ (-(535 / 2062 : ℝ)) :=
        mul_le_mul hbeta_le hqpow_le (by positivity) (betaTwo_pos (by norm_num)).le
    _ ≤ q ^ (-(1 / 1000 : ℝ)) := sum2_rate_le hq

/-- Slack-tolerant Sum 2 rate bound for integer-rounding error: for any `q ≥ 2 ^ 19`,
`1 < α ≤ 601 / 100`, and `E₂ ≥ 535 / 2062 - 1 / 2000`,
`betaTwo α * q ^ (-E₂) ≤ q ^ (-(1 / 2000))`. -/
theorem sum2_rate_of_le_slack {q α E₂ : ℝ} (hq : ((2 : ℝ) ^ (19 : ℕ)) ≤ q)
    (hα1 : 1 < α) (hα : α ≤ 601 / 100) (hE₂ : 535 / 2062 - 1 / 2000 ≤ E₂) :
    betaTwo α * q ^ (-E₂) ≤ q ^ (-(1 / 2000 : ℝ)) := by
  have hq_pos : 0 < q := by
    have : (0 : ℝ) < (2 : ℝ) ^ (19 : ℕ) := by positivity
    linarith
  have hq1 : 1 ≤ q := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (19 : ℕ) := by norm_num
    linarith
  have h2_le : (2 : ℝ) ≤ q ^ ((1 : ℝ) / 19) := by
    have h := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (19 : ℕ)) hq
      (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 19)
    rwa [← Real.rpow_natCast (2 : ℝ) 19, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show (19 : ℕ) * ((1 : ℝ) / 19) = 1 by norm_num, Real.rpow_one] at h
  have hbeta_le : betaTwo α ≤ q ^ (54 / 209 : ℝ) := by
    calc betaTwo α
        ≤ betaTwo (601 / 100) := betaTwo_mono hα1 (by norm_num : (1 : ℝ) < 601 / 100) hα
      _ ≤ 30 := betaTwo_six_add_slack_lt_30.le
      _ ≤ (2 : ℝ) ^ (54 / 11 : ℝ) := thirty_lt_two_rpow.le
      _ ≤ (q ^ ((1 : ℝ) / 19)) ^ (54 / 11 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) h2_le (by norm_num)
      _ = q ^ (54 / 209 : ℝ) := by
          rw [← Real.rpow_mul hq_pos.le]
          norm_num
  have hqpow_le : q ^ (-E₂) ≤ q ^ (-(535 / 2062 - 1 / 2000 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
  calc betaTwo α * q ^ (-E₂)
      ≤ q ^ (54 / 209 : ℝ) * q ^ (-(535 / 2062 - 1 / 2000 : ℝ)) :=
        mul_le_mul hbeta_le hqpow_le (by positivity) (by positivity)
    _ = q ^ ((54 / 209 : ℝ) + -(535 / 2062 - 1 / 2000 : ℝ)) := (Real.rpow_add hq_pos _ _).symm
    _ ≤ q ^ (-(1 / 2000 : ℝ)) := by
        refine Real.rpow_le_rpow_of_exponent_le hq1 ?_
        norm_num

/-- In the Region 4B Sum 2 domain (`0 ≤ d_frac ≤ b_frac`, `969 / 1000 ≤ b_frac + d_frac ≤ 1`,
corresponding to `d_b ≥ d_d`, `d_a = n - d_b ≤ d_c = n - d_d`, `s* n ≤ d_b + d_d ≤ n`),
the pole-to-dimension ratio satisfies `2 ≤ α₂ ≤ 6` and the saving exponent satisfies
`E₂ = 4 * (b_frac / (1 - d_frac) - 1) + 1 / 2 ≥ 535 / 2062`. -/
lemma sum2_region_bounds {b_frac d_frac : ℝ}
    (hd0 : 0 ≤ d_frac) (hdb : d_frac ≤ b_frac)
    (hsum_lo : 969 / 1000 ≤ b_frac + d_frac) (hsum_hi : b_frac + d_frac ≤ 1) :
    1 / 2 ≤ 1 - d_frac ∧
    2 ≤ 2 + 4 * ((1 - b_frac) / (1 - d_frac)) ∧
    2 + 4 * ((1 - b_frac) / (1 - d_frac)) ≤ 6 ∧
    535 / 2062 ≤ 4 * (b_frac / (1 - d_frac) - 1) + 1 / 2 := by
  have hd_half : d_frac ≤ 1 / 2 := by linarith
  have h1d_ge : 1 / 2 ≤ 1 - d_frac := by linarith
  have h1d_pos : 0 < 1 - d_frac := by linarith
  have h1b_nonneg : 0 ≤ 1 - b_frac := by linarith
  have hratio_nonneg : 0 ≤ (1 - b_frac) / (1 - d_frac) := div_nonneg h1b_nonneg h1d_pos.le
  have hratio_le_one : (1 - b_frac) / (1 - d_frac) ≤ 1 :=
    (div_le_one h1d_pos).mpr (by linarith)
  have hbd_ratio : 969 / 1031 ≤ b_frac / (1 - d_frac) := by
    rw [le_div_iff₀ h1d_pos]
    -- `(1 - t) * b + t * d = t * (b + d) + (1 - 2t) * b ≥ t * 2t + (1 - 2t) * t = t` at `t = 969/2000`.
    have hb_ge : 969 / 2000 ≤ b_frac := by linarith
    linarith
  refine ⟨h1d_ge, by linarith, by linarith, by linarith⟩

/-- **Sum 2 Rate Certification (`sum2_rate_lt_one`):**
There exists a uniform `δ₂ > 0` (explicitly `δ₂ = 1 / 1000`) such that for every `q ≥ 2 ^ 19`
and every `(b_frac, d_frac)` in the Region 4B Sum 2 domain
(`0 ≤ d_frac ≤ b_frac`, `969 / 1000 ≤ b_frac + d_frac ≤ 1`),
`betaTwo (2 + 4 * ((1 - b_frac) / (1 - d_frac))) * q ^ (-(4 * (b_frac / (1 - d_frac) - 1) + 1 / 2)) ≤ q ^ (-δ₂)`. -/
theorem sum2_rate_lt_one :
    ∃ δ₂ > (0 : ℝ), ∀ q : ℝ, ((2 : ℝ) ^ (19 : ℕ)) ≤ q →
      ∀ b_frac d_frac : ℝ, 0 ≤ d_frac → d_frac ≤ b_frac →
        969 / 1000 ≤ b_frac + d_frac → b_frac + d_frac ≤ 1 →
          betaTwo (2 + 4 * ((1 - b_frac) / (1 - d_frac))) *
            q ^ (-(4 * (b_frac / (1 - d_frac) - 1) + 1 / 2)) ≤ q ^ (-δ₂) := by
  refine ⟨1 / 1000, by norm_num, fun q hq b_frac d_frac hd0 hdb hlo hhi ↦ ?_⟩
  obtain ⟨_, hα_lo, hα_hi, hE_lo⟩ := sum2_region_bounds hd0 hdb hlo hhi
  exact sum2_rate_of_le hq (by linarith) hα_hi hE_lo

/-- Exact rational simplification of the Sum 3 ratio `α₃` at `η₃ = 1 / 500`, `s* = 969 / 1000`. -/
lemma alpha3_eq : (4 : ℝ) / ((1 - 1 / 500) * (1 - 969 / 1000)) = 2000000 / 15469 := by
  norm_num

/-- Slack-tolerant upper bound `betaTwo (1294 / 10) < 704` (handles `O(1/n)` integer-rounding
slack in Sum 3 since `2000000 / 15469 ≈ 129.291 < 129.4 = 1294 / 10`). -/
lemma betaTwo_alpha3_slack_lt_704 : betaTwo (1294 / 10) < 704 := by
  have h1 : betaTwo (1294 / 10) < 2 * (1294 / 10) * Real.exp 1 :=
    betaTwo_lt_two_mul_exp (by norm_num)
  have h2 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h3 : 2 * (1294 / 10 : ℝ) * Real.exp 1 < 2 * (1294 / 10 : ℝ) * 2.7182818286 :=
    mul_lt_mul_of_pos_left h2 (by norm_num)
  linarith

/-- Sharp upper bound `betaTwo (2000000 / 15469) < 704` via `betaTwo_lt_two_mul_exp` and
`Real.exp_one_lt_d9`. -/
lemma betaTwo_alpha3_lt_704 : betaTwo (2000000 / 15469) < 704 :=
  (betaTwo_strictMono (by norm_num : (1 : ℝ) < 2000000 / 15469)
    (by norm_num : (1 : ℝ) < 1294 / 10) (by norm_num)).trans betaTwo_alpha3_slack_lt_704

/-- Exact Sum 3 threshold inequality at `α₃ = 2000000 / 15469`:
`betaTwo (2000000 / 15469) ^ 2 < 2 ^ 19`. -/
theorem betaTwo_alpha3_sq_lt_two_pow_19 :
    betaTwo (2000000 / 15469) ^ 2 < (2 : ℝ) ^ (19 : ℕ) := by
  have hpos : 0 < betaTwo (2000000 / 15469) := betaTwo_pos (by norm_num)
  have hlt : betaTwo (2000000 / 15469) < 704 := betaTwo_alpha3_lt_704
  nlinarith

/-- Sharp dyadic bound `704 < 2 ^ (199 / 21)` via `704 = 11 * 2 ^ 6` and `11 ^ 21 < 2 ^ 73`. -/
lemma sevenZeroFour_lt_two_rpow : (704 : ℝ) < (2 : ℝ) ^ (199 / 21 : ℝ) := by
  have hpow : (704 : ℝ) ^ (21 : ℕ) < ((2 : ℝ) ^ (199 / 21 : ℝ)) ^ (21 : ℕ) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (199 / 21 : ℝ)) 21,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  by_contra hge
  push Not at hge
  have hle : ((2 : ℝ) ^ (199 / 21 : ℝ)) ^ (21 : ℕ) ≤ (704 : ℝ) ^ (21 : ℕ) :=
    pow_le_pow_left₀ (by positivity) hge 21
  linarith

/-- Slack-tolerant Sum 3 rate bound for any `1 < α ≤ 1294 / 10` and `q ≥ 2 ^ 19`. -/
theorem sum3_rate_of_le_slack {q α : ℝ} (hq : ((2 : ℝ) ^ (19 : ℕ)) ≤ q)
    (hα1 : 1 < α) (hα3 : α ≤ 1294 / 10) :
    betaTwo α * q ^ (-(1 / 2 : ℝ)) ≤ q ^ (-(1 / 1000 : ℝ)) := by
  have hq_pos : 0 < q := by
    have : (0 : ℝ) < (2 : ℝ) ^ (19 : ℕ) := by positivity
    linarith
  have hq1 : 1 ≤ q := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (19 : ℕ) := by norm_num
    linarith
  have h2_le : (2 : ℝ) ≤ q ^ ((1 : ℝ) / 19) := by
    have h := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (19 : ℕ)) hq
      (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 19)
    rwa [← Real.rpow_natCast (2 : ℝ) 19, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show (19 : ℕ) * ((1 : ℝ) / 19) = 1 by norm_num, Real.rpow_one] at h
  have hbeta_le : betaTwo α ≤ q ^ (199 / 399 : ℝ) := by
    calc betaTwo α
        ≤ betaTwo (1294 / 10) := betaTwo_mono hα1 (by norm_num : (1 : ℝ) < 1294 / 10) hα3
      _ ≤ 704 := betaTwo_alpha3_slack_lt_704.le
      _ ≤ (2 : ℝ) ^ (199 / 21 : ℝ) := sevenZeroFour_lt_two_rpow.le
      _ ≤ (q ^ ((1 : ℝ) / 19)) ^ (199 / 21 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) h2_le (by norm_num)
      _ = q ^ (199 / 399 : ℝ) := by
          rw [← Real.rpow_mul hq_pos.le]
          norm_num
  calc betaTwo α * q ^ (-(1 / 2 : ℝ))
      ≤ q ^ (199 / 399 : ℝ) * q ^ (-(1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hbeta_le (by positivity)
    _ = q ^ ((199 / 399 : ℝ) + -(1 / 2 : ℝ)) := (Real.rpow_add hq_pos _ _).symm
    _ ≤ q ^ (-(1 / 1000 : ℝ)) := by
        refine Real.rpow_le_rpow_of_exponent_le hq1 ?_
        norm_num

/-- Explicit exponential decay rate for Sum 3:
for all `q ≥ 2 ^ 19`, `betaTwo (2000000 / 15469) * q ^ (-(1 / 2)) ≤ q ^ (-(1 / 1000))`. -/
theorem sum3_rate_le {q : ℝ} (hq : ((2 : ℝ) ^ (19 : ℕ)) ≤ q) :
    betaTwo (2000000 / 15469) * q ^ (-(1 / 2 : ℝ)) ≤ q ^ (-(1 / 1000 : ℝ)) :=
  sum3_rate_of_le_slack hq (by norm_num) (by norm_num)

/-- Monotonic Sum 3 rate bound for any `1 < α ≤ 2000000 / 15469` and `q ≥ 2 ^ 19`. -/
theorem sum3_rate_of_le {q α : ℝ} (hq : ((2 : ℝ) ^ (19 : ℕ)) ≤ q)
    (hα1 : 1 < α) (hα3 : α ≤ 2000000 / 15469) :
    betaTwo α * q ^ (-(1 / 2 : ℝ)) ≤ q ^ (-(1 / 1000 : ℝ)) :=
  sum3_rate_of_le_slack hq hα1 (hα3.trans (by norm_num))

/-- **Sum 3 Rate Certification (`sum3_rate_lt_one`):**
There exists a uniform `δ₃ > 0` (explicitly `δ₃ = 1 / 1000`) such that for every `q ≥ 2 ^ 19`,
`betaTwo (2000000 / 15469) * q ^ (-(1 / 2)) ≤ q ^ (-δ₃)`. -/
theorem sum3_rate_lt_one :
    ∃ δ₃ > (0 : ℝ), ∀ q : ℝ, ((2 : ℝ) ^ (19 : ℕ)) ≤ q →
      betaTwo (2000000 / 15469) * q ^ (-(1 / 2 : ℝ)) ≤ q ^ (-δ₃) :=
  ⟨1 / 1000, by norm_num, fun _ hq ↦ sum3_rate_le hq⟩

end NumericalThreshold

/-! ## §3. 3-Regime, 5-Bound large-prime exponent closure (`Lemma 1`) -/

section FiveBoundClosure

/-- Exact value check `betaTwo 8 < 64 = 2 ^ 6`. -/
lemma betaTwo_eight_lt_64 : betaTwo 8 < 64 := by
  unfold betaTwo
  have h7 : (8 : ℝ) - 1 = 7 := by norm_num
  have h8 : (8 : ℝ) ^ (8 : ℝ) = (8 : ℝ) ^ (8 : ℕ) := by simp
  have h7p : (7 : ℝ) ^ (7 : ℝ) = (7 : ℝ) ^ (7 : ℕ) := by simp
  rw [h7, h8, h7p]
  norm_num

/-- `log₂ (betaTwo 8) < 6`. -/
lemma logb_two_betaTwo_eight_lt_six : Real.logb 2 (betaTwo 8) < 6 := by
  have h1 : Real.logb 2 (betaTwo 8) < Real.logb 2 ((2 : ℝ) ^ (6 : ℕ)) := by
    refine Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (betaTwo_pos (by norm_num)) ?_
    have h64 : (2 : ℝ) ^ (6 : ℕ) = 64 := by norm_num
    rw [h64]
    exact betaTwo_eight_lt_64
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h1
  exact h1

/-- If `2 ^ 19 ≤ q`, then `19 ≤ log₂ q`. -/
lemma nineteen_le_logb_two {q : ℝ} (hq : ((2 : ℝ) ^ (19 : ℕ)) ≤ q) :
    (19 : ℝ) ≤ Real.logb 2 q := by
  have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hq
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h

/-- **Bound I** large-prime exceptional exponent (`max (-x) (x - m / 2)` where `m = 1 - ab - ad`). -/
noncomputable def boundI (ab ad x : ℝ) : ℝ :=
  max (-x) (x - (1 - ab - ad) / 2)

/-- **Bound II*** large-prime exceptional exponent (`max (x - du, -x, x - K₂)` where
`du = ad - ab` and `K₂ = (1 - du) / 2`). -/
noncomputable def boundIIStar (ab ad x : ℝ) : ℝ :=
  max (x - (ad - ab)) (max (-x) (x - (1 - (ad - ab)) / 2))

/-- **Bound IV** large-prime exceptional exponent (`du - x` where `du = ad - ab`). -/
noncomputable def boundIV (ab ad x : ℝ) : ℝ :=
  (ad - ab) - x

/-- **Bound VI** large-prime exceptional exponent (Frobenius–semilinear kernel bound)
at bit-length `aBits = log₂ q ≥ 19`. -/
noncomputable def boundVI (aBits ab ad x : ℝ) : ℝ :=
  let K2 := (1 - (ad - ab)) / 2
  let delta0 := max 0 (ad - 1 / 2)
  max (K2 - 2 * x) (-x) + (min x K2 + delta0) / aBits

/-- Free dimension fraction `D* = K₁ - 2 * x - 1 / 1000` used in **Bound VII**, where
`K₁ = (1 + (ad - ab)) / 2`. -/
noncomputable def dStar (ab ad x : ℝ) : ℝ :=
  (1 + (ad - ab)) / 2 - 2 * x - 1 / 1000

/-- **Bound VII** large-prime exceptional exponent (middle-window Deligne cancellation bound)
at bit-length `aBits = log₂ q ≥ 19`. -/
noncomputable def boundVII (aBits ab ad x : ℝ) : ℝ :=
  let D := dStar ab ad x
  let saveDel := D * (1 / 2 - Real.logb 2 (betaTwo (ad / D)) / aBits)
  max (-x) (max (D - ab - x) ((ad - ab) - x - saveDel))

/-- **3-Regime, 5-Bound Large-Prime Exponent Closure (with geometric side conditions):**
For any `aBits ≥ 19` and any `(ab, ad, x)` in the continuous Lemma 1 domain
`0 ≤ ab ≤ ad ≤ 55 / 100`, `ab + ad ≤ 969 / 1000`, `3 / 1000 ≤ x`,
at least one of Bounds I, II*, IV, VI, VII holds with its geometric side conditions
and gives an exponent `≤ -3 / 1000`. -/
theorem lemma1_five_bound_cases {aBits ab ad x : ℝ}
    (ha : 19 ≤ aBits)
    (hab0 : 0 ≤ ab) (habd : ab ≤ ad) (had : ad ≤ 55 / 100)
    (hsum : ab + ad ≤ 969 / 1000) (hx : 3 / 1000 ≤ x) :
    (x ≤ (1 - ab - ad) / 2 ∧ boundI ab ad x ≤ -(3 / 1000)) ∨
    (x ≤ ad - ab ∧ x ≤ (1 - (ad - ab)) / 2 ∧ boundIIStar ab ad x ≤ -(3 / 1000)) ∨
    (ad - ab ≤ x ∧ boundIV ab ad x ≤ -(3 / 1000)) ∨
    (28 / 100 ≤ ad - ab ∧ 21 / 100 ≤ x ∧ boundVI aBits ab ad x ≤ -(3 / 1000)) ∨
    (73 / 1000 < dStar ab ad x ∧ 21 / 2000 < ad - dStar ab ad x ∧
      boundVII aBits ab ad x ≤ -(3 / 1000)) := by
  set m : ℝ := 1 - ab - ad
  set du : ℝ := ad - ab
  set K2 : ℝ := (1 - du) / 2
  have hK2_def : K2 = (1 - du) / 2 := rfl
  have hm : 31 / 1000 ≤ m := by linarith
  have hdu0 : 0 ≤ du := by linarith
  have hdu_hi : du ≤ 55 / 100 := by linarith
  have hK2_lo : 225 / 1000 ≤ K2 := by linarith
  have ha_pos : 0 < aBits := by linarith
  by_cases hRegA : 28 / 100 ≤ du
  · -- Regime A: `du ≥ 0.28`
    by_cases hx21 : x ≤ 21 / 100
    · -- Regime A1: Bound II*
      right; left
      refine ⟨by linarith, by linarith, ?_⟩
      unfold boundIIStar
      exact max_le (by linarith) (max_le (by linarith) (by linarith))
    · -- Regime A2: Bound VI
      right; right; right; left
      have hx_ge : 21 / 100 ≤ x := le_of_not_ge hx21
      refine ⟨hRegA, hx_ge, ?_⟩
      unfold boundVI
      have hK2_le : K2 ≤ 36 / 100 := by linarith
      have hK2_nonneg : 0 ≤ K2 := by linarith
      have hmin_le : min x K2 ≤ 36 / 100 := (min_le_right x K2).trans hK2_le
      have hmin_nonneg : 0 ≤ min x K2 := le_min (by linarith) hK2_nonneg
      have hdelta0_le : max 0 (ad - 1 / 2) ≤ 5 / 100 := max_le (by norm_num) (by linarith)
      have hdelta0_nonneg : 0 ≤ max 0 (ad - 1 / 2) := le_max_left 0 _
      have hnum_le : min x K2 + max 0 (ad - 1 / 2) ≤ 41 / 100 := by linarith
      have hnum_nonneg : 0 ≤ min x K2 + max 0 (ad - 1 / 2) := by linarith
      have hdiv_le : (min x K2 + max 0 (ad - 1 / 2)) / aBits ≤ (41 / 100) / 19 := by
        calc (min x K2 + max 0 (ad - 1 / 2)) / aBits
            ≤ (min x K2 + max 0 (ad - 1 / 2)) / 19 :=
              div_le_div_of_nonneg_left hnum_nonneg (by norm_num) ha
          _ ≤ (41 / 100) / 19 := div_le_div_of_nonneg_right hnum_le (by norm_num)
      have hmax_le : max (K2 - 2 * x) (-x) ≤ -(6 / 100) := max_le (by linarith) (by linarith)
      dsimp only
      linarith
  · push Not at hRegA
    by_cases hRegB : du ≤ m / 2 - 6 / 1000
    · -- Regime B: `du ≤ m / 2 - 0.006`
      by_cases hx_m : x ≤ m / 2 - 3 / 1000
      · -- Regime B1: Bound I
        left
        refine ⟨by linarith, ?_⟩
        unfold boundI
        exact max_le (by linarith) (by linarith)
      · -- Regime B2: Bound IV
        right; right; left
        push Not at hx_m
        unfold boundIV
        exact ⟨by linarith, by linarith⟩
    · -- Regime C: `m / 2 - 0.006 < du < 0.28`
      push Not at hRegB
      by_cases hx_c1 : x ≤ m / 2 - 3 / 1000
      · -- Regime C1: Bound I
        left
        refine ⟨by linarith, ?_⟩
        unfold boundI
        exact max_le (by linarith) (by linarith)
      · push Not at hx_c1
        by_cases hx_c2 : x ≤ du - 3 / 1000
        · -- Regime C2: Bound II*
          right; left
          refine ⟨by linarith, by linarith, ?_⟩
          unfold boundIIStar
          exact max_le (by linarith) (max_le (by linarith) (by linarith))
        · push Not at hx_c2
          by_cases hx_c3 : du + 3 / 1000 ≤ x
          · -- Regime C3: Bound IV
            right; right; left
            unfold boundIV
            exact ⟨by linarith, by linarith⟩
          · -- Regime C4: Bound VII (middle window `du - 0.003 < x < du + 0.003`)
            push Not at hx_c3
            right; right; right; right
            set D : ℝ := dStar ab ad x
            have hD_lo : 73 / 1000 < D := by
              change 73 / 1000 < (1 + (ad - ab)) / 2 - 2 * x - 1 / 1000
              linarith
            have hD_pos : 0 < D := by linarith
            have had_sub_D : 21 / 2000 < ad - D := by
              change 21 / 2000 < ad - ((1 + (ad - ab)) / 2 - 2 * x - 1 / 1000)
              linarith
            have hD_lt_ad : D < ad := by linarith
            have hratio_gt1 : 1 < ad / D := (one_lt_div hD_pos).mpr hD_lt_ad
            have hratio_lt8 : ad / D < 8 := by
              rw [div_lt_iff₀ hD_pos]
              linarith
            have hbeta_lt : betaTwo (ad / D) < betaTwo 8 :=
              betaTwo_strictMono hratio_gt1 (by norm_num : (1 : ℝ) < 8) hratio_lt8
            have hlogb_lt : Real.logb 2 (betaTwo (ad / D)) < 6 :=
              (Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (betaTwo_pos hratio_gt1) hbeta_lt).trans
                logb_two_betaTwo_eight_lt_six
            have hlogb_pos : 0 < Real.logb 2 (betaTwo (ad / D)) := by
              have hgt1 : 1 < betaTwo (ad / D) := by
                have := two_mul_lt_betaTwo hratio_gt1
                linarith
              exact Real.logb_pos (by norm_num : (1 : ℝ) < 2) hgt1
            have hdiv_lt : Real.logb 2 (betaTwo (ad / D)) / aBits < 6 / 19 := by
              calc Real.logb 2 (betaTwo (ad / D)) / aBits
                  ≤ Real.logb 2 (betaTwo (ad / D)) / 19 :=
                    div_le_div_of_nonneg_left hlogb_pos.le (by norm_num) ha
                _ < 6 / 19 := div_lt_div_of_pos_right hlogb_lt (by norm_num)
            have hsave_ge : (73 / 1000) * (7 / 38 : ℝ) <
                D * (1 / 2 - Real.logb 2 (betaTwo (ad / D)) / aBits) := by
              have hfac : (7 / 38 : ℝ) < 1 / 2 - Real.logb 2 (betaTwo (ad / D)) / aBits := by
                linarith
              nlinarith
            refine ⟨hD_lo, had_sub_D, ?_⟩
            unfold boundVII
            dsimp only
            have hv1 : -x ≤ -(3 / 1000) := by linarith
            have hv2 : D - ab - x ≤ -(3 / 1000) := by
              change ((1 + (ad - ab)) / 2 - 2 * x - 1 / 1000) - ab - x ≤ -(3 / 1000)
              linarith
            have hv3 : ad - ab - x - D * (1 / 2 - Real.logb 2 (betaTwo (ad / D)) / aBits) ≤
                -(3 / 1000) := by
              linarith
            exact max_le hv1 (max_le hv2 hv3)

/-- **3-Regime, 5-Bound Large-Prime Exponent Closure (`lemma1_five_bound_closure`):**
For every `aBits ≥ 19` and every `(ab, ad, x)` with `0 ≤ ab ≤ ad ≤ 55 / 100`,
`ab + ad ≤ 969 / 1000`, and `3 / 1000 ≤ x`, the minimum of the five Lemma 1 exponent
bounds is at most `-3 / 1000`. -/
theorem lemma1_five_bound_closure {aBits ab ad x : ℝ}
    (ha : 19 ≤ aBits)
    (hab0 : 0 ≤ ab) (habd : ab ≤ ad) (had : ad ≤ 55 / 100)
    (hsum : ab + ad ≤ 969 / 1000) (hx : 3 / 1000 ≤ x) :
    min (boundI ab ad x)
      (min (boundIIStar ab ad x)
        (min (boundIV ab ad x)
          (min (boundVI aBits ab ad x) (boundVII aBits ab ad x)))) ≤ -(3 / 1000) := by
  rcases lemma1_five_bound_cases ha hab0 habd had hsum hx with
    ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
  · exact (min_le_left _ _).trans h
  · exact ((min_le_right _ _).trans (min_le_left _ _)).trans h
  · exact ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))).trans h
  · exact ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))).trans h
  · exact ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))).trans h

/-- Corollary on the exact `probe10a` large-prime window `(1 - ab - ad) / 6 ≤ x`:
since `1 - ab - ad ≥ 31 / 1000`, we automatically have `3 / 1000 ≤ x`. -/
theorem lemma1_five_bound_closure_of_ge_m_div_six {aBits ab ad x : ℝ}
    (ha : 19 ≤ aBits)
    (hab0 : 0 ≤ ab) (habd : ab ≤ ad) (had : ad ≤ 55 / 100)
    (hsum : ab + ad ≤ 969 / 1000) (hx : (1 - ab - ad) / 6 ≤ x) :
    min (boundI ab ad x)
      (min (boundIIStar ab ad x)
        (min (boundIV ab ad x)
          (min (boundVI aBits ab ad x) (boundVII aBits ab ad x)))) ≤ -(3 / 1000) :=
  lemma1_five_bound_closure ha hab0 habd had hsum (by linarith)

/-- Full positive-`x` corollary: for EVERY `x > 0` (including the small-prime range
`0 < x < 3 / 1000`, where Bound I directly gives `-x`), the 5-bound minimum is
at most `max (-x) (-3 / 1000) < 0`. -/
theorem lemma1_five_bound_closure_pos {aBits ab ad x : ℝ}
    (ha : 19 ≤ aBits)
    (hab0 : 0 ≤ ab) (habd : ab ≤ ad) (had : ad ≤ 55 / 100)
    (hsum : ab + ad ≤ 969 / 1000) (hx : 0 < x) :
    min (boundI ab ad x)
      (min (boundIIStar ab ad x)
        (min (boundIV ab ad x)
          (min (boundVI aBits ab ad x) (boundVII aBits ab ad x)))) ≤ max (-x) (-(3 / 1000)) := by
  by_cases hx3 : 3 / 1000 ≤ x
  · exact (lemma1_five_bound_closure ha hab0 habd had hsum hx3).trans (le_max_right _ _)
  · push Not at hx3
    have hI : boundI ab ad x ≤ -x := by
      unfold boundI
      exact max_le le_rfl (by linarith)
    exact ((min_le_left _ _).trans hI).trans (le_max_left _ _)

end FiveBoundClosure

end ChowlaAndTwinPrimeOverFqT
