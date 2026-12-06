import main

/-!
# Control checks (not part of `defaultTargets`)

`theorem_1_1` below is LeanEval's statement, copied verbatim (lines 107–123 and 125–129 of
`LeanEval/NumberTheory/ChowlaAndTwinPrimeOverFqT.lean`, commit 063acb7).
The check verifies that its conclusion at `p = 2` is, as a Lean term, syntactically equal
to the conclusion of `twin_primes_count_char_two`, and prints axioms of the checked lemmas
and public theorems.
-/

set_option autoImplicit false

namespace ChowlaAndTwinPrimeOverFqT

open Submonoid UniqueFactorizationMonoid

open scoped Asymptotics Polynomial

section LeanEvalTheorem

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

/-- The cardinality of the finite field `𝔽_q`. -/
local notation "q" => p ^ n
/-- The finite field of cardinality `q`. -/
local notation "𝔽_q" => GaloisField p n

/--
Statement of Theorem 1.1:

For an odd prime number `p`, and a power `q` of `p` satisfying
`q > 685090 * p ^ 2`, the following holds. For any nonzero `h ∈ 𝔽_q[T]`, we have
`#{f ∈ 𝔽_q[T] : |f| = X, f and f + h are prime} ∼ 𝔖_q(h) X / log_q^2 (X)`
as `X → ∞` through the powers of `q`.

Moreover, we have a power saving (depending on q) in the asymptotic above.
-/
theorem theorem_1_1 (hp : Odd p) (hq : q > 685090 * p ^ 2) :
    ∃ ε > (0 : ℝ), -- there exists a power saving such that ...
      ∀ h ≠ 0, (fun X : powers q ↦ Set.ncard {f | ‖f‖ = X ∧ f ∈ primes 𝔽_q ∧ f + h ∈ primes 𝔽_q} -
        𝔖_q h * X / (Real.logb q X) ^ 2) =O[Filter.atTop] (fun X : powers q ↦ (X : ℝ) ^ (1 - ε)) :=
  sorry

end LeanEvalTheorem

section Control

open Lean Elab Tactic Meta in
/-- Reports whether the types of two hypotheses are the same term. -/
elab "compare_types " x:ident y:ident : tactic => withMainContext do
  let tx ← instantiateMVars (← inferType (← getLocalDeclFromUserName x.getId).toExpr)
  let ty ← instantiateMVars (← inferType (← getLocalDeclFromUserName y.getId).toExpr)
  if tx == ty then logInfo "CONTROL: types are syntactically equal"
  else logInfo m!"CONTROL: types differ\n{tx}\n---\n{ty}"

set_option linter.unusedTactic false in
example {a : ℕ} (hp : Odd 2) (hq' : 2 ^ a > 685090 * 2 ^ 2) (hq : 2 ^ a ≥ 2 ^ 19) : True := by
  have h1 := @theorem_1_1 2 _ a hp hq'
  have h2 := @twin_primes_count_char_two a hq
  compare_types h1 h2
  have h3 : type_of% h2 := h1
  trivial

#print axioms 𝔖_q_eq
#print axioms 𝔖_q_multipliable
#print axioms moebius_prod_primes
#print axioms moebius_eq_zero_of_not_prod_primes
#print axioms vonMangoldt_prime_pow
#print axioms vonMangoldt_eq_zero
#print axioms monicOfDegree_finite
#print axioms eulerFactor_of_dvd
#print axioms eulerFactor_of_not_dvd
#print axioms chowla_char_two
#print axioms singularSeries_pos_char_two
#print axioms twin_primes_char_two
#print axioms twin_primes_count_char_two
#print axioms twin_primes_infinite_char_two

end Control

end ChowlaAndTwinPrimeOverFqT
