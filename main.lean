import Statements
import external
import New.TwinPrimes.SingularSeries
import New.TwinPrimes.Reductions
import New.Chowla.Assembly
import New.TwinPrimes.Assembly
import New.Cohomology.LerayGOSBetti

/-!
# Public theorem statements: Fixed-`q` Chowla and quantitative twin primes over `𝔽_q[T]` in characteristic 2

Public theorem declarations for the characteristic-2 `k`-point Chowla conjecture and quantitative
twin primes over `𝔽_q[T]` (`q = 2^a`), built on the definitions in `lean/Statements.lean`.
-/

set_option autoImplicit false

namespace ChowlaAndTwinPrimeOverFqT

open Submonoid UniqueFactorizationMonoid

open scoped Asymptotics Polynomial

@[inherit_doc] local notation "Λ" => vonMangoldt

/-! ## §2. The statements -/

section Statements

attribute [-instance] IsDomain.of_isSimpleRing IsPrincipalIdealRing.of_isSimpleRing

variable {a : ℕ}

/-- The cardinality of the finite field `𝔽_q`. -/
local notation "q" => (2 : ℕ) ^ a
/-- The finite field of cardinality `q`. -/
local notation "𝔽_q" => GaloisField 2 a

/--
**Part 1** (`k`-point Chowla conjecture in characteristic 2).

Let `k ≥ 1` be an integer, and suppose that `q = 2 ^ a` satisfies
`q > 4 * (2k)^(4k) / (2k - 1)^(4k - 2)`. Then for any `k` pairwise distinct polynomials
`h₁, ..., hₖ ∈ 𝔽_q[T]`, there exist constants `δ = δ(k, q) > 0` and `C = C(q, h₁, ..., hₖ) > 0`
such that for every integer `n > max deg(hᵢ)`,
`|∑ (f ∈ ℳ_n), μ(f + h₁) μ(f + h₂) ... μ(f + hₖ)| ≤ C * q ^ ((1 - δ) * n)`.
-/
theorem chowla_char_two (k : ℕ) (hk : k ≥ 1) (hq : (q : ℝ) > chowlaThreshold k) :
    ∃ δ > (0 : ℝ), -- `δ = δ(k, q)`: chosen before the shifts
      ∀ h : Fin k → 𝔽_q[X], Function.Injective h →
        ∃ C > (0 : ℝ), -- `C = C(q, h₁, ..., hₖ)`
          ∀ n : ℕ, (∀ i, (h i).degree < n) →
            |((∑' f : monicOfDegree 𝔽_q n, ∏ i, moebius (f + h i) : ℤ) : ℝ)| ≤
              C * (q : ℝ) ^ ((1 - δ) * n) := by
  have ha : a ≠ 0 := by
    rintro rfl
    have h64 := sixty_four_le_chowlaThreshold hk
    norm_num at hq
    linarith
  simpa only [Nat.cast_pow] using
    chowla_char_two_of_vandermonde_bound (vandermondeASBound_char_two a ha) k hk
      (by exact_mod_cast hq)

/--
**Part 2, the singular series is strictly positive.**

Suppose that `q = 2 ^ a` satisfies `q ≥ 2 ^ 19`, and let `h ∈ 𝔽_q[T]` be any nonzero polynomial.
Then `𝔖_q(h) > 0`.
-/
theorem singularSeries_pos_char_two (hq : q ≥ 2 ^ 19) (h : 𝔽_q[X]) (hh : h ≠ 0) : 𝔖_q h > 0 :=
  singularSeries_pos_char_two_proof hq h hh

/--
**Part 2** (quantitative twin primes conjecture in characteristic 2).

Suppose that `q = 2 ^ a` satisfies `q ≥ 2 ^ 19`, and let `h ∈ 𝔽_q[T]` be any nonzero polynomial.
Then there exist constants `δ = δ(q) > 0` and `C = C(q, h) > 0` such that for every integer
`n > deg(h)`,
`|∑ (f ∈ ℳ_n), Λ(f) Λ(f + h) - 𝔖_q(h) * q ^ n| ≤ C * q ^ ((1 - δ) * n)`.
-/
theorem twin_primes_char_two (hq : q ≥ 2 ^ 19) :
    ∃ δ > (0 : ℝ), -- `δ = δ(q)`: chosen before the shift
      ∀ h : 𝔽_q[X], h ≠ 0 →
        ∃ C > (0 : ℝ), -- `C = C(q, h)`
          ∀ n : ℕ, h.degree < n →
            |(∑' f : monicOfDegree 𝔽_q n, (Λ (f : 𝔽_q[X]) : ℝ) * (Λ (f + h : 𝔽_q[X]) : ℝ)) -
                𝔖_q h * (q : ℝ) ^ n| ≤
              C * (q : ℝ) ^ ((1 - δ) * n) := by
  have ha : a ≠ 0 := by
    rintro rfl
    norm_num at hq
  exact twin_primes_char_two_of_vandermonde_bound hq (vandermondeASBound_char_two a ha)

/--
**Part 2, "in particular"** (the number of twin prime pairs), stated with the conclusion of
LeanEval's `theorem_1_1` (Sawin–Shusterman, Theorem 1.1).

Suppose that `q = 2 ^ a` satisfies `q ≥ 2 ^ 19`. For any nonzero `h ∈ 𝔽_q[T]`, we have
`#{f ∈ 𝔽_q[T] : |f| = X, f and f + h are prime} ∼ 𝔖_q(h) X / log_q^2 (X)`
as `X → ∞` through the powers of `q`.

Moreover, we have a power saving (depending on q) in the asymptotic above.

At `X = q ^ n` this reads `π₂(q, n; h) = 𝔖_q(h) q^n / n^2 + O_{q,h}(q^((1 - ε) n))` as `n → ∞`.
-/
theorem twin_primes_count_char_two (hq : q ≥ 2 ^ 19) :
    ∃ ε > (0 : ℝ), -- there exists a power saving such that ...
      ∀ h ≠ 0, (fun X : powers q ↦ Set.ncard {f | ‖f‖ = X ∧ f ∈ primes 𝔽_q ∧ f + h ∈ primes 𝔽_q} -
        𝔖_q h * X / (Real.logb q X) ^ 2) =O[Filter.atTop] (fun X : powers q ↦ (X : ℝ) ^ (1 - ε)) :=
  twin_primes_count_of_vonMangoldt hq (twin_primes_char_two hq)

/--
**Part 2, "and hence"** (infinitely many twin prime pairs).

Suppose that `q = 2 ^ a` satisfies `q ≥ 2 ^ 19`, and let `h ∈ 𝔽_q[T]` be any nonzero polynomial.
Then `𝔽_q[T]` contains infinitely many pairs `(P, P + h)` of monic irreducible polynomials; indeed,
it contains such pairs of every sufficiently large degree `n`.
-/
theorem twin_primes_infinite_char_two (hq : q ≥ 2 ^ 19) (h : 𝔽_q[X]) (hh : h ≠ 0) :
    {P : 𝔽_q[X] | P ∈ primes 𝔽_q ∧ P + h ∈ primes 𝔽_q}.Infinite ∧
      ∃ N : ℕ, ∀ n ≥ N, ∃ P : 𝔽_q[X], P.natDegree = n ∧ P ∈ primes 𝔽_q ∧ P + h ∈ primes 𝔽_q :=
  twin_primes_infinite_of_count hq h hh (singularSeries_pos_char_two hq h hh)
    (twin_primes_count_char_two hq)

end Statements

section Checks

variable {F : Type*} [Field F] [Finite F]

/-- The product defining `𝔖_q(h)` converges for `h ≠ 0`. -/
theorem 𝔖_q_multipliable {h : F[X]} (hh : h ≠ 0) :
    Multipliable fun P : primes F ↦
      (1 - ‖P‖⁻¹ - ‖P‖⁻¹ * indicator (¬ (P : F[X]) ∣ h)) / (1 - ‖P‖⁻¹) ^ 2 :=
  𝔖_q_multipliable_proof hh

end Checks

end ChowlaAndTwinPrimeOverFqT
