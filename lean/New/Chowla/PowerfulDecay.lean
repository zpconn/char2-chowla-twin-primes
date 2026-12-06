import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Statements
import New.TwinPrimes.SingularSeries

/-!
# Squarefree–powerful factorization and powerful-part decay bounds in `F[T]`

This file develops:

1. **Squarefree–powerful factorization** of monic polynomials over any field `F`:
   * `IsPowerful P`: `P` is monic and every prime `Q ∣ P` satisfies `Q ^ 2 ∣ P`.
   * `sqfPart B`, `powPart B`: the squarefree and powerful parts of `B`, with
     `sqfPart B * powPart B = B` for monic `B`, coprimality, uniqueness, and the
     representation `P = A ^ 2 * C ^ 3` of every powerful monic polynomial.
2. **Cardinality decay bounds** over a finite field `F` with `4 ≤ |F|`:
   * `ncard_powerful_of_degree_le`: at most `2 * |F|^(m/2)` powerful monic polynomials of degree `m`.
   * `ncard_monic_powPart_ge_le`: at most `4 * |F|^(d - t/2)` monic polynomials of degree `d`
     whose powerful part has degree at least `t`.
   * `ncard_degreeLT_deficitPow_ge_le`: at most `10 * |F|^(d + 1 - t/2)` polynomials of
     degree `< d + 1` with `deficitPow d B ≥ t`.
   * `ncard_monic_shifts_deficitPow_ge_le`: the `k`-shift union bound for
     `∑ i : Fin k, deficitPow ((n - 1) / 2) (oddPart (f + h i)) ≥ t`.
-/

set_option autoImplicit false

namespace ChowlaAndTwinPrimeOverFqT

open Submonoid UniqueFactorizationMonoid
open scoped Polynomial

section SquarefreePowerful

variable {F : Type*} [Field F]

/-- A polynomial `P ∈ F[T]` is *powerful* (squarefull) if it is monic and every monic irreducible
`Q ∈ primes F` dividing `P` satisfies `Q ^ 2 ∣ P`. -/
def IsPowerful (P : F[X]) : Prop :=
  P.Monic ∧ ∀ Q ∈ primes F, Q ∣ P → Q ^ 2 ∣ P

open Classical in
/-- The squarefree part of `B ∈ F[T]`: product of all monic irreducible factors appearing with
multiplicity `1` in `normalizedFactors B`. For `B = 0`, this equals `1`. -/
noncomputable def sqfPart (B : F[X]) : F[X] :=
  ∏ Q ∈ (normalizedFactors B).toFinset.filter (fun Q ↦ (normalizedFactors B).count Q = 1), Q

open Classical in
/-- The powerful part of `B ∈ F[T]`: product of `Q ^ e` over all monic irreducible factors
appearing with multiplicity `e ≥ 2` in `normalizedFactors B`. For `B = 0`, this equals `1`. -/
noncomputable def powPart (B : F[X]) : F[X] :=
  ∏ Q ∈ (normalizedFactors B).toFinset.filter (fun Q ↦ 2 ≤ (normalizedFactors B).count Q),
    Q ^ (normalizedFactors B).count Q

@[simp]
lemma sqfPart_zero : sqfPart (0 : F[X]) = 1 := by
  classical
  simp [sqfPart]

@[simp]
lemma powPart_zero : powPart (0 : F[X]) = 1 := by
  classical
  simp [powPart]

open Classical in
/-- Every element of `normalizedFactors B` lies in `primes F`. -/
private lemma mem_primes_of_mem_normalizedFactors {B Q : F[X]} (hQ : Q ∈ normalizedFactors B) :
    Q ∈ primes F := by
  refine ⟨?_, irreducible_of_normalized_factor Q hQ⟩
  rw [← normalize_normalized_factor Q hQ]
  exact Polynomial.monic_normalize (irreducible_of_normalized_factor Q hQ).ne_zero

open Classical in
/-- For a monic irreducible `Q ∈ primes F`, `normalizedFactors Q = {Q}`. -/
private lemma normalizedFactors_of_mem_primes {Q : F[X]} (hQ : Q ∈ primes F) :
    normalizedFactors Q = {Q} := by
  rw [normalizedFactors_irreducible hQ.2, hQ.1.normalize_eq_self]

open Classical in
/-- For `Q ∈ primes F` and nonzero `B`, `Q ^ m ∣ B` iff `m ≤ (normalizedFactors B).count Q`. -/
private lemma pow_dvd_iff_le_count_normalizedFactors {Q B : F[X]} (hQ : Q ∈ primes F) (hB : B ≠ 0)
    (m : ℕ) : Q ^ m ∣ B ↔ m ≤ (normalizedFactors B).count Q := by
  have hQpow : Q ^ m ≠ 0 := pow_ne_zero m hQ.1.ne_zero
  rw [dvd_iff_normalizedFactors_le_normalizedFactors hQpow hB,
    normalizedFactors_pow, normalizedFactors_of_mem_primes hQ, Multiset.nsmul_singleton,
    Multiset.le_iff_count]
  constructor
  · intro h
    simpa [Multiset.count_replicate_self] using h Q
  · intro hm R
    by_cases hRQ : R = Q
    · subst hRQ
      simpa [Multiset.count_replicate_self] using hm
    · simp [Multiset.count_replicate, Ne.symm hRQ]

open Classical in
/-- For `Q ∈ primes F` and nonzero `B`, `Q ∣ B` iff `Q ∈ normalizedFactors B`. -/
private lemma dvd_iff_mem_normalizedFactors_of_mem_primes {Q B : F[X]} (hQ : Q ∈ primes F)
    (hB : B ≠ 0) : Q ∣ B ↔ Q ∈ normalizedFactors B := by
  have h := pow_dvd_iff_le_count_normalizedFactors hQ hB 1
  rw [pow_one, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, Multiset.count_pos] at h
  exact h

/-- Distinct elements of `primes F` are coprime. -/
lemma isCoprime_of_mem_primes_ne {P Q : F[X]} (hP : P ∈ primes F) (hQ : Q ∈ primes F)
    (hne : P ≠ Q) : IsCoprime P Q := by
  classical
  set g := EuclideanDomain.gcd P Q
  have hdvdP : g ∣ P := EuclideanDomain.gcd_dvd_left P Q
  have hdvdQ : g ∣ Q := EuclideanDomain.gcd_dvd_right P Q
  obtain ⟨c, hc⟩ := hdvdP
  rcases hP.2.isUnit_or_isUnit hc with hg | hc_unit
  · obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp hg
    refine ⟨EuclideanDomain.gcdA P Q * u, EuclideanDomain.gcdB P Q * u, ?_⟩
    have hab : g = P * EuclideanDomain.gcdA P Q + Q * EuclideanDomain.gcdB P Q :=
      EuclideanDomain.gcd_eq_gcd_ab P Q
    linear_combination u * hab.symm + hu
  · exfalso
    obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hc_unit
    have hPg : P ∣ g := ⟨v, by rw [hc, mul_assoc, hv, mul_one]⟩
    have hPQ : P ∣ Q := hPg.trans hdvdQ
    exact hne (Polynomial.eq_of_monic_of_associated hP.1 hQ.1 (hP.2.associated_of_dvd hQ.2 hPQ))

open Classical in
/-- The `normalizedFactors` of a product `∏ Q ∈ s, Q ^ e Q` of powers of distinct monic
irreducibles is `∑ Q ∈ s, Multiset.replicate (e Q) Q`. -/
private lemma normalizedFactors_prod_pow_primes {s : Finset F[X]} (hs : ∀ Q ∈ s, Q ∈ primes F)
    (e : F[X] → ℕ) :
    normalizedFactors (∏ Q ∈ s, Q ^ e Q) = ∑ Q ∈ s, Multiset.replicate (e Q) Q := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert Q s hQs ih =>
    have hQ : Q ∈ primes F := hs Q (Finset.mem_insert_self Q s)
    have hs' : ∀ R ∈ s, R ∈ primes F := fun R hR ↦ hs R (Finset.mem_insert_of_mem hR)
    have h1 : Q ^ e Q ≠ 0 := pow_ne_zero _ hQ.1.ne_zero
    have h2 : (∏ R ∈ s, R ^ e R) ≠ 0 :=
      (Polynomial.monic_prod_of_monic s _ fun R hR ↦ (hs' R hR).1.pow _).ne_zero
    rw [Finset.prod_insert hQs, Finset.sum_insert hQs, normalizedFactors_mul h1 h2,
      normalizedFactors_pow, normalizedFactors_of_mem_primes hQ, Multiset.nsmul_singleton,
      ih hs']

open Classical in
/-- Multiplicity of `R` in `∏ Q ∈ s, Q ^ e Q` for a finite set `s ⊆ primes F`. -/
private lemma count_normalizedFactors_prod_pow_primes {s : Finset F[X]} (hs : ∀ Q ∈ s, Q ∈ primes F)
    (e : F[X] → ℕ) (R : F[X]) :
    (normalizedFactors (∏ Q ∈ s, Q ^ e Q)).count R = if R ∈ s then e R else 0 := by
  rw [normalizedFactors_prod_pow_primes hs e]
  induction s using Finset.induction_on with
  | empty => simp
  | insert Q s hQs ih =>
    rw [Finset.sum_insert hQs, Multiset.count_add, ih (fun P hP ↦ hs P (Finset.mem_insert_of_mem hP))]
    by_cases hRQ : R = Q
    · subst hRQ
      simp [hQs, Multiset.count_replicate_self]
    · simp [hRQ, Ne.symm hRQ, Multiset.count_replicate]

open Classical in
/-- Every nonzero polynomial `B` equals `∏ Q ∈ (normalizedFactors B).toFinset, Q ^ count Q` up to
normalization. -/
private lemma prod_normalizedFactors_toFinset_eq_normalize {B : F[X]} (hB : B ≠ 0) :
    ∏ Q ∈ (normalizedFactors B).toFinset, Q ^ (normalizedFactors B).count Q = normalize B := by
  rw [← Finset.prod_multiset_count, prod_normalizedFactors_eq hB]

lemma sqfPart_monic (B : F[X]) : (sqfPart B).Monic := by
  classical
  refine Polynomial.monic_prod_of_monic _ _ fun Q hQ ↦ ?_
  rw [Finset.mem_filter, Multiset.mem_toFinset] at hQ
  exact (mem_primes_of_mem_normalizedFactors hQ.1).1

lemma powPart_monic (B : F[X]) : (powPart B).Monic := by
  classical
  refine Polynomial.monic_prod_of_monic _ _ fun Q hQ ↦ ?_
  rw [Finset.mem_filter, Multiset.mem_toFinset] at hQ
  exact (mem_primes_of_mem_normalizedFactors hQ.1).1.pow _

open Classical in
private lemma sqfPart_mul_powPart_eq_normalize {B : F[X]} (hB : B ≠ 0) :
    sqfPart B * powPart B = normalize B := by
  let s := (normalizedFactors B).toFinset
  let s1 := s.filter (fun Q ↦ (normalizedFactors B).count Q = 1)
  let s2 := s.filter (fun Q ↦ 2 ≤ (normalizedFactors B).count Q)
  have hdisj : Disjoint s1 s2 := by
    rw [Finset.disjoint_filter]
    intro Q _ h1 h2
    omega
  have hunion : s1 ∪ s2 = s := by
    ext Q
    simp only [s1, s2, Finset.mem_union, Finset.mem_filter, s, Multiset.mem_toFinset]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      have hc : 1 ≤ (normalizedFactors B).count Q := Multiset.count_pos.mpr h
      rcases eq_or_lt_of_le hc with heq | hlt
      · exact Or.inl ⟨h, heq.symm⟩
      · exact Or.inr ⟨h, hlt⟩
  have hsqf : sqfPart B = ∏ Q ∈ s1, Q ^ (normalizedFactors B).count Q := by
    unfold sqfPart
    refine Finset.prod_congr rfl fun Q hQ ↦ ?_
    rw [(Finset.mem_filter.mp hQ).2, pow_one]
  rw [hsqf, show powPart B = ∏ Q ∈ s2, Q ^ (normalizedFactors B).count Q from rfl,
    ← Finset.prod_union hdisj, hunion]
  exact prod_normalizedFactors_toFinset_eq_normalize hB

lemma sqfPart_mul_powPart {B : F[X]} (hB : B.Monic) : sqfPart B * powPart B = B := by
  classical
  rw [sqfPart_mul_powPart_eq_normalize hB.ne_zero, hB.normalize_eq_self]

lemma sqfPart_squarefree (B : F[X]) : Squarefree (sqfPart B) := by
  classical
  rw [squarefree_iff_nodup_normalizedFactors (sqfPart_monic B).ne_zero, Multiset.nodup_iff_count_le_one]
  intro R
  let s1 := (normalizedFactors B).toFinset.filter (fun Q ↦ (normalizedFactors B).count Q = 1)
  have hs1 : ∀ Q ∈ s1, Q ∈ primes F := fun Q hQ ↦
    mem_primes_of_mem_normalizedFactors (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hQ).1)
  have hsq : sqfPart B = ∏ Q ∈ s1, Q ^ (1 : ℕ) := by
    simp [sqfPart, s1]
  rw [hsq, count_normalizedFactors_prod_pow_primes hs1 (fun _ ↦ 1) R]
  split_ifs <;> omega

lemma powPart_isPowerful (B : F[X]) : IsPowerful (powPart B) := by
  classical
  refine ⟨powPart_monic B, fun Q hQ hdvd ↦ ?_⟩
  let s2 := (normalizedFactors B).toFinset.filter (fun R ↦ 2 ≤ (normalizedFactors B).count R)
  have hs2 : ∀ R ∈ s2, R ∈ primes F := fun R hR ↦
    mem_primes_of_mem_normalizedFactors (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hR).1)
  have hne : powPart B ≠ 0 := (powPart_monic B).ne_zero
  rw [pow_dvd_iff_le_count_normalizedFactors hQ hne 2]
  have h1 : 1 ≤ (normalizedFactors (powPart B)).count Q :=
    (pow_dvd_iff_le_count_normalizedFactors hQ hne 1).mp (by simpa using hdvd)
  have hcnt : (normalizedFactors (powPart B)).count Q =
      if Q ∈ s2 then (normalizedFactors B).count Q else 0 :=
    count_normalizedFactors_prod_pow_primes hs2 (fun R ↦ (normalizedFactors B).count R) Q
  rw [hcnt] at h1 ⊢
  split_ifs at h1 ⊢ with hQs2
  · exact (Finset.mem_filter.mp hQs2).2
  · omega

lemma isCoprime_sqfPart_powPart (B : F[X]) : IsCoprime (sqfPart B) (powPart B) := by
  classical
  unfold sqfPart powPart
  refine IsCoprime.prod_left fun P hP ↦ IsCoprime.prod_right fun Q hQ ↦ ?_
  have hP' : P ∈ primes F :=
    mem_primes_of_mem_normalizedFactors (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hP).1)
  have hQ' : Q ∈ primes F :=
    mem_primes_of_mem_normalizedFactors (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hQ).1)
  have hne : P ≠ Q := by
    intro heq
    subst heq
    have h1 := (Finset.mem_filter.mp hP).2
    have h2 := (Finset.mem_filter.mp hQ).2
    omega
  exact (isCoprime_of_mem_primes_ne hP' hQ' hne).pow_right

lemma natDegree_sqfPart_add_powPart {B : F[X]} (hB : B.Monic) :
    (sqfPart B).natDegree + (powPart B).natDegree = B.natDegree := by
  rw [← Polynomial.natDegree_mul (sqfPart_monic B).ne_zero (powPart_monic B).ne_zero,
    sqfPart_mul_powPart hB]

open Classical in
/-- Two monic polynomials with the same `normalizedFactors` are equal. -/
private lemma eq_of_monic_of_normalizedFactors_eq {A B : F[X]} (hA : A.Monic) (hB : B.Monic)
    (heq : normalizedFactors A = normalizedFactors B) : A = B := by
  rw [← hA.normalize_eq_self, ← hB.normalize_eq_self,
    ← prod_normalizedFactors_eq hA.ne_zero, ← prod_normalizedFactors_eq hB.ne_zero, heq]

/-- Uniqueness of the squarefree–powerful factorization `B = S * P`. -/
lemma sqfPart_powPart_unique {B S P : F[X]} (hB : B = S * P) (hS : S.Monic) (hSsq : Squarefree S)
    (hP : IsPowerful P) (hcop : IsCoprime S P) : S = sqfPart B ∧ P = powPart B := by
  classical
  have hnfB : normalizedFactors B = normalizedFactors S + normalizedFactors P := by
    rw [hB, normalizedFactors_mul hS.ne_zero hP.1.ne_zero]
  have hdisj : ∀ Q : F[X], (normalizedFactors S).count Q = 0 ∨ (normalizedFactors P).count Q = 0 := by
    intro Q
    by_contra h
    push Not at h
    have hQS : Q ∈ normalizedFactors S := Multiset.count_pos.mp (Nat.pos_of_ne_zero h.1)
    have hQP : Q ∈ normalizedFactors P := Multiset.count_pos.mp (Nat.pos_of_ne_zero h.2)
    have hQpr : Q ∈ primes F := mem_primes_of_mem_normalizedFactors hQS
    have hdS : Q ∣ S := (dvd_iff_mem_normalizedFactors_of_mem_primes hQpr hS.ne_zero).mpr hQS
    have hdP : Q ∣ P := (dvd_iff_mem_normalizedFactors_of_mem_primes hQpr hP.1.ne_zero).mpr hQP
    exact hQpr.2.not_isUnit (hcop.isUnit_of_dvd' hdS hdP)
  have hS_cnt : ∀ Q : F[X], (normalizedFactors S).count Q ≤ 1 :=
    Multiset.nodup_iff_count_le_one.mp ((squarefree_iff_nodup_normalizedFactors hS.ne_zero).mp hSsq)
  have hP_cnt : ∀ Q : F[X],
      (normalizedFactors P).count Q = 0 ∨ 2 ≤ (normalizedFactors P).count Q := by
    intro Q
    by_cases h0 : (normalizedFactors P).count Q = 0
    · exact Or.inl h0
    · right
      have hQP : Q ∈ normalizedFactors P := Multiset.count_pos.mp (Nat.pos_of_ne_zero h0)
      have hQpr : Q ∈ primes F := mem_primes_of_mem_normalizedFactors hQP
      have hdP : Q ∣ P := (dvd_iff_mem_normalizedFactors_of_mem_primes hQpr hP.1.ne_zero).mpr hQP
      exact (pow_dvd_iff_le_count_normalizedFactors hQpr hP.1.ne_zero 2).mp (hP.2 Q hQpr hdP)
  let s1 := (normalizedFactors B).toFinset.filter (fun Q ↦ (normalizedFactors B).count Q = 1)
  let s2 := (normalizedFactors B).toFinset.filter (fun Q ↦ 2 ≤ (normalizedFactors B).count Q)
  have hs1 : ∀ Q ∈ s1, Q ∈ primes F := fun Q hQ ↦
    mem_primes_of_mem_normalizedFactors (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hQ).1)
  have hs2 : ∀ Q ∈ s2, Q ∈ primes F := fun Q hQ ↦
    mem_primes_of_mem_normalizedFactors (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hQ).1)
  constructor
  · refine eq_of_monic_of_normalizedFactors_eq hS (sqfPart_monic B) ?_
    ext Q
    have hsq : sqfPart B = ∏ R ∈ s1, R ^ (1 : ℕ) := by simp [sqfPart, s1]
    rw [hsq, count_normalizedFactors_prod_pow_primes hs1 (fun _ ↦ 1) Q]
    have hcntB : (normalizedFactors B).count Q =
        (normalizedFactors S).count Q + (normalizedFactors P).count Q := by
      rw [hnfB, Multiset.count_add]
    have h1 := hS_cnt Q
    have h2 := hP_cnt Q
    have h3 := hdisj Q
    simp only [s1, Finset.mem_filter, Multiset.mem_toFinset, ← Multiset.count_pos]
    split_ifs with h
    · omega
    · omega
  · refine eq_of_monic_of_normalizedFactors_eq hP.1 (powPart_monic B) ?_
    ext Q
    rw [show powPart B = ∏ R ∈ s2, R ^ (normalizedFactors B).count R from rfl,
      count_normalizedFactors_prod_pow_primes hs2 (fun R ↦ (normalizedFactors B).count R) Q]
    have hcntB : (normalizedFactors B).count Q =
        (normalizedFactors S).count Q + (normalizedFactors P).count Q := by
      rw [hnfB, Multiset.count_add]
    have h1 := hS_cnt Q
    have h2 := hP_cnt Q
    have h3 := hdisj Q
    simp only [s2, Finset.mem_filter, Multiset.mem_toFinset, ← Multiset.count_pos]
    split_ifs with h
    · omega
    · omega

/-- Every powerful monic polynomial `P ∈ F[T]` can be written as `A ^ 2 * C ^ 3` with `A, C` monic. -/
lemma exists_sq_mul_cube_of_isPowerful {P : F[X]} (hP : IsPowerful P) :
    ∃ A C : F[X], A.Monic ∧ C.Monic ∧ P = A ^ 2 * C ^ 3 := by
  classical
  let s := (normalizedFactors P).toFinset
  let e : F[X] → ℕ := fun Q ↦ (normalizedFactors P).count Q
  let c : F[X] → ℕ := fun Q ↦ e Q % 2
  let a : F[X] → ℕ := fun Q ↦ (e Q - 3 * c Q) / 2
  let A : F[X] := ∏ Q ∈ s, Q ^ a Q
  let C : F[X] := ∏ Q ∈ s, Q ^ c Q
  have hs_mon : ∀ Q ∈ s, Q.Monic := fun Q hQ ↦
    (mem_primes_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hQ)).1
  have hA : A.Monic := Polynomial.monic_prod_of_monic s _ fun Q hQ ↦ (hs_mon Q hQ).pow _
  have hC : C.Monic := Polynomial.monic_prod_of_monic s _ fun Q hQ ↦ (hs_mon Q hQ).pow _
  refine ⟨A, C, hA, hC, ?_⟩
  have hPeq : P = ∏ Q ∈ s, Q ^ e Q := by
    rw [prod_normalizedFactors_toFinset_eq_normalize hP.1.ne_zero, hP.1.normalize_eq_self]
  rw [hPeq]
  simp only [A, C, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun Q hQ ↦ ?_
  rw [← pow_mul, ← pow_mul, ← pow_add]
  have hQmem : Q ∈ normalizedFactors P := Multiset.mem_toFinset.mp hQ
  have hQpr : Q ∈ primes F := mem_primes_of_mem_normalizedFactors hQmem
  have hdvd : Q ∣ P := (dvd_iff_mem_normalizedFactors_of_mem_primes hQpr hP.1.ne_zero).mpr hQmem
  have he2 : 2 ≤ e Q :=
    (pow_dvd_iff_le_count_normalizedFactors hQpr hP.1.ne_zero 2).mp (hP.2 Q hQpr hdvd)
  congr 1
  dsimp only [a, c]
  omega

end SquarefreePowerful

section OddEvenPart

variable {F : Type*} [Field F]

/-- The odd-indexed part `B(u)` in the decomposition `g(T) = A(T^2) + T * B(T^2)`. -/
noncomputable def oddPart (g : F[X]) : F[X] :=
  ∑ j ∈ Finset.range ((g.natDegree + 1) / 2), Polynomial.monomial j (g.coeff (2 * j + 1))

/-- The even-indexed part `A(u)` in the decomposition `g(T) = A(T^2) + T * B(T^2)`. -/
noncomputable def evenPart (g : F[X]) : F[X] :=
  ∑ j ∈ Finset.range (g.natDegree / 2 + 1), Polynomial.monomial j (g.coeff (2 * j))

@[simp]
lemma coeff_oddPart (g : F[X]) (j : ℕ) : (oddPart g).coeff j = g.coeff (2 * j + 1) := by
  unfold oddPart
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hj
  · rfl
  · rw [Finset.mem_range, not_lt] at hj
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

@[simp]
lemma coeff_evenPart (g : F[X]) (j : ℕ) : (evenPart g).coeff j = g.coeff (2 * j) := by
  unfold evenPart
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hj
  · rfl
  · rw [Finset.mem_range, not_lt] at hj
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

@[simp]
lemma oddPart_add (f g : F[X]) : oddPart (f + g) = oddPart f + oddPart g := by
  ext j
  simp [coeff_oddPart]

@[simp]
lemma evenPart_add (f g : F[X]) : evenPart (f + g) = evenPart f + evenPart g := by
  ext j
  simp [coeff_evenPart]

lemma evenPart_oddPart_injective :
    Function.Injective (fun g : F[X] ↦ (evenPart g, oddPart g)) := by
  intro f g hfg
  have he : evenPart f = evenPart g := congrArg Prod.fst hfg
  have ho : oddPart f = oddPart g := congrArg Prod.snd hfg
  ext k
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · simpa [coeff_evenPart] using congrArg (fun p : F[X] ↦ p.coeff j) he
  · simpa [coeff_oddPart] using congrArg (fun p : F[X] ↦ p.coeff j) ho

/-- Coefficient formula for `p.comp (X ^ 2)`. -/
lemma coeff_comp_X_sq (p : F[X]) (k : ℕ) :
    (p.comp (Polynomial.X ^ 2)).coeff k = if Even k then p.coeff (k / 2) else 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, hp, hq]
    split_ifs <;> simp
  | monomial n a =>
    rw [Polynomial.monomial_comp, ← pow_mul, Polynomial.coeff_C_mul_X_pow]
    split_ifs with h1 h2 h3
    · subst h1
      simp
    · exfalso
      exact h2 ⟨n, by omega⟩
    · rcases h3 with ⟨m, rfl⟩
      have hne : n ≠ m := by omega
      have hdiv : (m + m) / 2 = m := by omega
      simp [hdiv, Polynomial.coeff_monomial, hne]
    · rfl

/-- Every polynomial decomposes as `g(T) = (evenPart g)(T^2) + T * (oddPart g)(T^2)`. -/
lemma eq_evenPart_add_X_mul_oddPart (g : F[X]) :
    g = (evenPart g).comp (Polynomial.X ^ 2) + Polynomial.X * (oddPart g).comp (Polynomial.X ^ 2) := by
  ext k
  rw [Polynomial.coeff_add, coeff_comp_X_sq]
  rcases k with _ | k
  · simp [coeff_evenPart]
  · rw [Polynomial.coeff_X_mul, coeff_comp_X_sq]
    rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · have h1 : ¬ Even (2 * j + 1) := by
        rintro ⟨m, hm⟩
        omega
      have h2 : Even (2 * j) := ⟨j, by omega⟩
      simp [h1, h2, coeff_oddPart]
    · have h1 : Even (2 * j + 1 + 1) := ⟨j + 1, by omega⟩
      have h2 : ¬ Even (2 * j + 1) := by
        rintro ⟨m, hm⟩
        omega
      have hdiv : (2 * j + 1 + 1) / 2 = j + 1 := by omega
      simp only [h1, h2, ↓reduceIte, add_zero, hdiv, coeff_evenPart]
      have : 2 * (j + 1) = 2 * j + 1 + 1 := by omega
      rw [this]

/-- In characteristic 2, `g'(T) = (oddPart g)(T^2)`. -/
lemma derivative_eq_oddPart_comp_sq [CharP F 2] (g : F[X]) :
    Polynomial.derivative g = (oddPart g).comp (Polynomial.X ^ 2) := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  ext k
  rw [Polynomial.coeff_derivative, coeff_comp_X_sq]
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · have he : Even (2 * j) := ⟨j, by omega⟩
    simp [he, h2, coeff_oddPart]
  · have ho : ¬ Even (2 * j + 1) := by
      rintro ⟨m, hm⟩
      omega
    have h11 : ((2 * j + 1 : ℕ) : F) + 1 = 0 := by
      have hmul : ((2 * j + 1 + 1 : ℕ) : F) = 0 := by
        rw [show 2 * j + 1 + 1 = 2 * (j + 1) by omega, Nat.cast_mul, Nat.cast_ofNat, h2, zero_mul]
      simpa [Nat.cast_add] using hmul
    simp only [ho, ↓reduceIte, h11, mul_zero]

open Classical in
/-- Degree deficit plus powerful-part degree for a polynomial `B` relative to degree cap `d`. -/
noncomputable def deficitPow (d : ℕ) (B : F[X]) : ℕ :=
  if B = 0 then d + 1
  else (d - B.natDegree) + (powPart (Polynomial.C B.leadingCoeff⁻¹ * B)).natDegree

@[simp]
lemma deficitPow_zero (d : ℕ) : deficitPow d (0 : F[X]) = d + 1 := by
  classical
  simp [deficitPow]

lemma deficitPow_of_mem_monicOfDegree {d : ℕ} {B : F[X]} (hB : B ∈ monicOfDegree F d) :
    deficitPow d B = (powPart B).natDegree := by
  classical
  simp [deficitPow, hB.1.ne_zero, hB.1.leadingCoeff, hB.2]

lemma deficitPow_le_of_degree_lt {d : ℕ} {B : F[X]} (hB : B.degree < (d + 1 : ℕ)) :
    deficitPow d B ≤ d + 1 := by
  classical
  by_cases h0 : B = 0
  · simp [deficitPow, h0]
  · simp only [deficitPow, h0, ↓reduceIte]
    have hM : (Polynomial.C B.leadingCoeff⁻¹ * B).Monic := by
      rw [mul_comm]
      exact Polynomial.monic_mul_leadingCoeff_inv h0
    have hdegM : (Polynomial.C B.leadingCoeff⁻¹ * B).natDegree = B.natDegree := by
      rw [Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr h0))]
    have hpow_le : (powPart (Polynomial.C B.leadingCoeff⁻¹ * B)).natDegree ≤ B.natDegree := by
      rw [← hdegM, ← natDegree_sqfPart_add_powPart hM]
      exact Nat.le_add_left _ _
    have hBdeg : B.natDegree ≤ d := by
      have hlt : (B.natDegree : WithBot ℕ) < ((d + 1 : ℕ) : WithBot ℕ) := by
        rwa [← Polynomial.degree_eq_natDegree h0]
      exact Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hlt)
    omega

end OddEvenPart

section CardinalityBounds

variable {F : Type*} [Field F] [Finite F]

/-- Finite-union upper bound for `Set.ncard`. -/
private lemma ncard_biUnion_finset_le {ι α : Type*} (s : Finset ι) (f : ι → Set α)
    (hfin : ∀ i ∈ s, (f i).Finite) :
    Set.ncard (⋃ i ∈ (s : Set ι), f i) ≤ ∑ i ∈ s, Set.ncard (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfin_s : ∀ i ∈ s, (f i).Finite := fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi)
    have hEq : (⋃ i ∈ ((insert a s : Finset ι) : Set ι), f i) =
        f a ∪ (⋃ i ∈ (s : Set ι), f i) := by
      ext x
      simp
    rw [hEq, Finset.sum_insert ha]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left (ih hfin_s) _)

/-- Exact sum of `(1/2)^i` for `i < N`. -/
private lemma sum_range_half_pow (N : ℕ) :
    ∑ i ∈ Finset.range N, ((1 / 2 : ℝ) ^ i) = 2 - 2 * (1 / 2 : ℝ) ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- Geometric sum bound `∑_{i < N} (q^(-1/2))^i ≤ 2` when `4 ≤ q`. -/
private lemma sum_range_rpow_neg_half_le {q : ℝ} (hq : 4 ≤ q) (N : ℕ) :
    ∑ i ∈ Finset.range N, (q ^ (-(1 / 2 : ℝ))) ^ i ≤ 2 := by
  have hqpos : 0 < q := by linarith
  have hr_nonneg : 0 ≤ q ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hqpos.le _
  have hr_le : q ^ (-(1 / 2 : ℝ)) ≤ 1 / 2 := by
    have hsq : (2 : ℝ) ≤ q ^ ((1 / 2 : ℝ)) := by
      have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      calc (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := h4.symm
        _ ≤ q ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) hq (by norm_num)
    rw [Real.rpow_neg hqpos.le, one_div]
    have hsq' : (2 : ℝ) ≤ q ^ (2⁻¹ : ℝ) := by
      simpa only [one_div] using hsq
    exact inv_anti₀ (by norm_num) hsq'
  calc ∑ i ∈ Finset.range N, (q ^ (-(1 / 2 : ℝ))) ^ i
      ≤ ∑ i ∈ Finset.range N, (1 / 2 : ℝ) ^ i :=
        Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ hr_nonneg hr_le i
    _ = 2 - 2 * (1 / 2 : ℝ) ^ N := sum_range_half_pow N
    _ ≤ 2 := by
        have : 0 ≤ 2 * (1 / 2 : ℝ) ^ N := by positivity
        linarith

/-- Shifted geometric sum bound `∑_{m ∈ Icc a b} (q^(-1/2))^m ≤ 2 * q^(-a/2)` when `4 ≤ q`. -/
private lemma sum_Icc_rpow_neg_half_le {q : ℝ} (hq : 4 ≤ q) (a b : ℕ) :
    ∑ m ∈ Finset.Icc a b, (q ^ (-(1 / 2 : ℝ))) ^ m ≤ 2 * (q ^ (-(1 / 2 : ℝ))) ^ a := by
  have hqpos : 0 < q := by linarith
  have hr_nonneg : 0 ≤ q ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hqpos.le _
  by_cases hab : a ≤ b
  · let r := q ^ (-(1 / 2 : ℝ))
    have hsum : ∑ m ∈ Finset.Icc a b, r ^ m =
        ∑ j ∈ Finset.range (b + 1 - a), r ^ (a + j) := by
      refine Finset.sum_bij (fun m _ ↦ m - a) ?_ ?_ ?_ ?_
      · intro m hm
        rw [Finset.mem_Icc] at hm
        rw [Finset.mem_range]
        omega
      · intro m₁ hm₁ m₂ hm₂ heq
        rw [Finset.mem_Icc] at hm₁ hm₂
        omega
      · intro j hj
        rw [Finset.mem_range] at hj
        exact ⟨a + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro m hm
        rw [Finset.mem_Icc] at hm
        congr 1
        omega
    change ∑ m ∈ Finset.Icc a b, r ^ m ≤ 2 * r ^ a
    rw [hsum]
    calc ∑ j ∈ Finset.range (b + 1 - a), r ^ (a + j)
        = r ^ a * ∑ j ∈ Finset.range (b + 1 - a), r ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [pow_add]
      _ ≤ r ^ a * 2 :=
          mul_le_mul_of_nonneg_left (sum_range_rpow_neg_half_le hq _) (pow_nonneg hr_nonneg a)
      _ = 2 * r ^ a := mul_comm _ _
  · have hempty : Finset.Icc a b = ∅ := Finset.Icc_eq_empty hab
    rw [hempty, Finset.sum_empty]
    positivity

/-- Cardinality of `{p : F[X] | p.degree < n}` is `(Nat.card F) ^ n`. -/
lemma finite_degree_lt (n : ℕ) : ({p : F[X] | p.degree < (n : ℕ)}).Finite := by
  have hEq : {p : F[X] | p.degree < (n : ℕ)} = (Polynomial.degreeLT F n : Set F[X]) := by
    ext p
    exact (Polynomial.mem_degreeLT).symm
  rw [hEq]
  have hfin : Finite (Polynomial.degreeLT F n) :=
    Finite.of_equiv _ (Polynomial.degreeLTEquiv F n).symm.toEquiv
  exact Set.finite_coe_iff.mp hfin

omit [Finite F] in
lemma ncard_degree_lt (n : ℕ) :
    Set.ncard {p : F[X] | p.degree < (n : ℕ)} = Nat.card F ^ n := by
  have hEq : {p : F[X] | p.degree < (n : ℕ)} = (Polynomial.degreeLT F n : Set F[X]) := by
    ext p
    exact (Polynomial.mem_degreeLT).symm
  rw [hEq, ← Nat.card_coe_set_eq]
  have e : (Polynomial.degreeLT F n : Set F[X]) ≃ (Fin n → F) :=
    (Polynomial.degreeLTEquiv F n).toEquiv
  rw [Nat.card_congr e, Nat.card_pi]
  simp

omit [Finite F] in
lemma ncard_monicOfDegree (n : ℕ) :
    Set.ncard (monicOfDegree F n) = Nat.card F ^ n := by
  rw [← Nat.card_coe_set_eq, card_monicOfDegree_eq]

/-- Helper: `(q ^ (-(1/2))) ^ m = q ^ (-(m : ℝ) / 2)`. -/
private lemma rpow_neg_half_pow {q : ℝ} (hq : 0 < q) (m : ℕ) :
    (q ^ (-(1 / 2 : ℝ))) ^ m = q ^ (-(m : ℝ) / 2) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]
  congr 1
  ring

/-- The number of powerful monic polynomials of degree `m` over `F` (`4 ≤ |F|`) is at most
`2 * |F| ^ (m / 2)`. -/
lemma ncard_powerful_of_degree_le (hq : 4 ≤ Nat.card F) (m : ℕ) :
    (Set.ncard {P : F[X] | P ∈ monicOfDegree F m ∧ IsPowerful P} : ℝ) ≤
      2 * (Nat.card F : ℝ) ^ ((m : ℝ) / 2) := by
  set q : ℝ := (Nat.card F : ℝ)
  have hq4 : (4 : ℝ) ≤ q := by simp only [q]; exact_mod_cast hq
  have hqpos : 0 < q := by linarith
  let S : Set F[X] := {P : F[X] | P ∈ monicOfDegree F m ∧ IsPowerful P}
  let g : F[X] × F[X] → F[X] := fun p ↦ p.1 ^ 2 * p.2 ^ 3
  let T : ℕ → Set F[X] := fun c ↦ g '' (monicOfDegree F ((m - 3 * c) / 2) ×ˢ monicOfDegree F c)
  have hTfin : ∀ c ∈ Finset.range (m / 3 + 1), (T c).Finite := fun c _ ↦
    ((monicOfDegree_finite _).prod (monicOfDegree_finite _)).image g
  have hsub : S ⊆ ⋃ c ∈ (Finset.range (m / 3 + 1) : Set ℕ), T c := by
    intro P ⟨hPm, hPpow⟩
    obtain ⟨A, C, hA, hC, hPeq⟩ := exists_sq_mul_cube_of_isPowerful hPpow
    have hdeg : m = 2 * A.natDegree + 3 * C.natDegree := by
      have hm := hPm.2
      rw [hPeq, Polynomial.natDegree_mul (hA.pow 2).ne_zero (hC.pow 3).ne_zero,
        Polynomial.natDegree_pow, Polynomial.natDegree_pow] at hm
      omega
    have hc_mem : C.natDegree ∈ Finset.range (m / 3 + 1) := by
      rw [Finset.mem_range]
      omega
    have hAdeg : A.natDegree = (m - 3 * C.natDegree) / 2 := by omega
    refine Set.mem_iUnion₂.mpr ⟨C.natDegree, hc_mem, (A, C), ⟨⟨hA, hAdeg⟩, ⟨hC, rfl⟩⟩, hPeq.symm⟩
  have hUfin : (⋃ c ∈ (Finset.range (m / 3 + 1) : Set ℕ), T c).Finite :=
    (Finset.range (m / 3 + 1)).finite_toSet.biUnion hTfin
  have hcard_nat : Set.ncard S ≤ ∑ c ∈ Finset.range (m / 3 + 1), Nat.card F ^ ((m - 3 * c) / 2 + c) := by
    calc Set.ncard S
        ≤ Set.ncard (⋃ c ∈ (Finset.range (m / 3 + 1) : Set ℕ), T c) :=
          Set.ncard_le_ncard hsub hUfin
      _ ≤ ∑ c ∈ Finset.range (m / 3 + 1), Set.ncard (T c) :=
          ncard_biUnion_finset_le _ _ hTfin
      _ ≤ ∑ c ∈ Finset.range (m / 3 + 1), Nat.card F ^ ((m - 3 * c) / 2 + c) := by
          refine Finset.sum_le_sum fun c _ ↦ ?_
          have hprod_fin : (monicOfDegree F ((m - 3 * c) / 2) ×ˢ monicOfDegree F c).Finite :=
            (monicOfDegree_finite _).prod (monicOfDegree_finite _)
          calc Set.ncard (T c)
              ≤ Set.ncard (monicOfDegree F ((m - 3 * c) / 2) ×ˢ monicOfDegree F c) :=
                Set.ncard_image_le hprod_fin
            _ = Set.ncard (monicOfDegree F ((m - 3 * c) / 2)) * Set.ncard (monicOfDegree F c) :=
                Set.ncard_prod
            _ = Nat.card F ^ ((m - 3 * c) / 2) * Nat.card F ^ c := by
                rw [ncard_monicOfDegree, ncard_monicOfDegree]
            _ = Nat.card F ^ ((m - 3 * c) / 2 + c) := (pow_add _ _ _).symm
  have hcard_real : (Set.ncard S : ℝ) ≤
      ∑ c ∈ Finset.range (m / 3 + 1), q ^ ((m - 3 * c) / 2 + c) := by
    simp only [q]
    exact_mod_cast hcard_nat
  calc (Set.ncard S : ℝ)
      ≤ ∑ c ∈ Finset.range (m / 3 + 1), q ^ ((m - 3 * c) / 2 + c) := hcard_real
    _ ≤ ∑ c ∈ Finset.range (m / 3 + 1), q ^ ((m : ℝ) / 2) * (q ^ (-(1 / 2 : ℝ))) ^ c := by
        refine Finset.sum_le_sum fun c hc ↦ ?_
        rw [Finset.mem_range] at hc
        have h3c : 3 * c ≤ m := by omega
        have hexp_nat : 2 * ((m - 3 * c) / 2 + c) ≤ m - c := by omega
        have hexp_real : (((m - 3 * c) / 2 + c : ℕ) : ℝ) ≤ (m : ℝ) / 2 - (c : ℝ) / 2 := by
          have h1 : (2 : ℝ) * (((m - 3 * c) / 2 + c : ℕ) : ℝ) ≤ ((m - c : ℕ) : ℝ) := by
            exact_mod_cast hexp_nat
          have hcm : c ≤ m := by omega
          rw [Nat.cast_sub hcm] at h1
          linarith
        rw [rpow_neg_half_pow hqpos c, ← Real.rpow_add hqpos, ← Real.rpow_natCast]
        have heq : (m : ℝ) / 2 + -(c : ℝ) / 2 = (m : ℝ) / 2 - (c : ℝ) / 2 := by ring
        rw [heq]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_real
    _ = q ^ ((m : ℝ) / 2) * ∑ c ∈ Finset.range (m / 3 + 1), (q ^ (-(1 / 2 : ℝ))) ^ c := by
        rw [← Finset.mul_sum]
    _ ≤ q ^ ((m : ℝ) / 2) * 2 :=
        mul_le_mul_of_nonneg_left (sum_range_rpow_neg_half_le hq4 _) (Real.rpow_nonneg hqpos.le _)
    _ = 2 * q ^ ((m : ℝ) / 2) := mul_comm _ _

/-- The number of monic polynomials of degree `d` over `F` (`4 ≤ |F|`) whose powerful part has
degree at least `t` is at most `4 * |F| ^ (d - t / 2)`. -/
lemma ncard_monic_powPart_ge_le (hq : 4 ≤ Nat.card F) (d t : ℕ) :
    (Set.ncard {B : F[X] | B ∈ monicOfDegree F d ∧ t ≤ (powPart B).natDegree} : ℝ) ≤
      4 * (Nat.card F : ℝ) ^ ((d : ℝ) - (t : ℝ) / 2) := by
  set q : ℝ := (Nat.card F : ℝ)
  have hq4 : (4 : ℝ) ≤ q := by simp only [q]; exact_mod_cast hq
  have hqpos : 0 < q := by linarith
  let S : Set F[X] := {B : F[X] | B ∈ monicOfDegree F d ∧ t ≤ (powPart B).natDegree}
  let mulPair : F[X] × F[X] → F[X] := fun p ↦ p.1 * p.2
  let Pow : ℕ → Set F[X] := fun m ↦ {P : F[X] | P ∈ monicOfDegree F m ∧ IsPowerful P}
  let T : ℕ → Set F[X] := fun m ↦ mulPair '' (monicOfDegree F (d - m) ×ˢ Pow m)
  have hPowFin : ∀ m, (Pow m).Finite := fun m ↦
    (monicOfDegree_finite m).subset fun _ h ↦ h.1
  have hTfin : ∀ m ∈ Finset.Icc t d, (T m).Finite := fun m _ ↦
    ((monicOfDegree_finite _).prod (hPowFin m)).image mulPair
  have hsub : S ⊆ ⋃ m ∈ (Finset.Icc t d : Set ℕ), T m := by
    intro B ⟨hBd, ht⟩
    have hsum : (sqfPart B).natDegree + (powPart B).natDegree = d := by
      rw [natDegree_sqfPart_add_powPart hBd.1, hBd.2]
    have hm_le : (powPart B).natDegree ≤ d := by omega
    have hsqf_deg : (sqfPart B).natDegree = d - (powPart B).natDegree := by omega
    refine Set.mem_iUnion₂.mpr ⟨(powPart B).natDegree, Finset.mem_Icc.mpr ⟨ht, hm_le⟩,
      (sqfPart B, powPart B),
      ⟨⟨sqfPart_monic B, hsqf_deg⟩, ⟨⟨powPart_monic B, rfl⟩, powPart_isPowerful B⟩⟩,
      sqfPart_mul_powPart hBd.1⟩
  have hUfin : (⋃ m ∈ (Finset.Icc t d : Set ℕ), T m).Finite :=
    (Finset.Icc t d).finite_toSet.biUnion hTfin
  have hcard_nat : Set.ncard S ≤
      ∑ m ∈ Finset.Icc t d, Nat.card F ^ (d - m) * Set.ncard (Pow m) := by
    calc Set.ncard S
        ≤ Set.ncard (⋃ m ∈ (Finset.Icc t d : Set ℕ), T m) :=
          Set.ncard_le_ncard hsub hUfin
      _ ≤ ∑ m ∈ Finset.Icc t d, Set.ncard (T m) :=
          ncard_biUnion_finset_le _ _ hTfin
      _ ≤ ∑ m ∈ Finset.Icc t d, Nat.card F ^ (d - m) * Set.ncard (Pow m) := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          have hpf : (monicOfDegree F (d - m) ×ˢ Pow m).Finite :=
            (monicOfDegree_finite _).prod (hPowFin m)
          calc Set.ncard (T m)
              ≤ Set.ncard (monicOfDegree F (d - m) ×ˢ Pow m) := Set.ncard_image_le hpf
            _ = Set.ncard (monicOfDegree F (d - m)) * Set.ncard (Pow m) := Set.ncard_prod
            _ = Nat.card F ^ (d - m) * Set.ncard (Pow m) := by rw [ncard_monicOfDegree]
  have hcard_real : (Set.ncard S : ℝ) ≤
      ∑ m ∈ Finset.Icc t d, q ^ (d - m) * (Set.ncard (Pow m) : ℝ) := by
    simp only [q]
    exact_mod_cast hcard_nat
  calc (Set.ncard S : ℝ)
      ≤ ∑ m ∈ Finset.Icc t d, q ^ (d - m) * (Set.ncard (Pow m) : ℝ) := hcard_real
    _ ≤ ∑ m ∈ Finset.Icc t d, q ^ (d - m) * (2 * q ^ ((m : ℝ) / 2)) :=
        Finset.sum_le_sum fun m _ ↦
          mul_le_mul_of_nonneg_left (ncard_powerful_of_degree_le hq m) (by positivity)
    _ = 2 * q ^ (d : ℝ) * ∑ m ∈ Finset.Icc t d, (q ^ (-(1 / 2 : ℝ))) ^ m := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hmd : m ≤ d := (Finset.mem_Icc.mp hm).2
        rw [rpow_neg_half_pow hqpos m, ← Real.rpow_natCast q (d - m), Nat.cast_sub hmd]
        calc q ^ ((d : ℝ) - (m : ℝ)) * (2 * q ^ ((m : ℝ) / 2))
            = 2 * (q ^ ((d : ℝ) - (m : ℝ)) * q ^ ((m : ℝ) / 2)) := by ring
          _ = 2 * q ^ (((d : ℝ) - (m : ℝ)) + (m : ℝ) / 2) := by rw [← Real.rpow_add hqpos]
          _ = 2 * q ^ ((d : ℝ) + -(m : ℝ) / 2) := by congr 2; ring
          _ = 2 * (q ^ (d : ℝ) * q ^ (-(m : ℝ) / 2)) := by rw [Real.rpow_add hqpos]
          _ = 2 * q ^ (d : ℝ) * q ^ (-(m : ℝ) / 2) := by ring
    _ ≤ 2 * q ^ (d : ℝ) * (2 * (q ^ (-(1 / 2 : ℝ))) ^ t) :=
        mul_le_mul_of_nonneg_left (sum_Icc_rpow_neg_half_le hq4 t d) (by positivity)
    _ = 4 * q ^ ((d : ℝ) - (t : ℝ) / 2) := by
        rw [rpow_neg_half_pow hqpos t]
        have heq : (d : ℝ) - (t : ℝ) / 2 = (d : ℝ) + -(t : ℝ) / 2 := by ring
        rw [heq, Real.rpow_add hqpos]
        ring

/-- Cardinality bound for polynomials of degree `< d + 1` with `deficitPow d B ≥ t`. -/
lemma ncard_degreeLT_deficitPow_ge_le (hq : 4 ≤ Nat.card F) (d t : ℕ) :
    (Set.ncard {B : F[X] | B.degree < (d + 1 : ℕ) ∧ t ≤ deficitPow d B} : ℝ) ≤
      10 * (Nat.card F : ℝ) ^ ((d + 1 : ℝ) - (t : ℝ) / 2) := by
  classical
  set q : ℝ := (Nat.card F : ℝ)
  have hq4 : (4 : ℝ) ≤ q := by simp only [q]; exact_mod_cast hq
  have hqpos : 0 < q := by linarith
  set S : Set F[X] := {B : F[X] | B.degree < (d + 1 : ℕ) ∧ t ≤ deficitPow d B}
  by_cases ht_gt : d + 1 < t
  · have hSempty : S = ∅ := by
      ext B
      simp only [S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hdeg htle
      have hle := deficitPow_le_of_degree_lt hdeg
      omega
    rw [hSempty, Set.ncard_empty, Nat.cast_zero]
    positivity
  · have ht_le : t ≤ d + 1 := Nat.le_of_not_lt ht_gt
    let scale : F × F[X] → F[X] := fun p ↦ Polynomial.C p.1 * p.2
    let Mset : ℕ → Set F[X] := fun g ↦
      {M : F[X] | M ∈ monicOfDegree F (d - g) ∧ t - g ≤ (powPart M).natDegree}
    let T : ℕ → Set F[X] := fun g ↦ scale '' ((Set.univ : Set F) ×ˢ Mset g)
    have hMfin : ∀ g, (Mset g).Finite := fun g ↦
      (monicOfDegree_finite _).subset fun _ h ↦ h.1
    have hTfin : ∀ g ∈ Finset.range (d + 1), (T g).Finite := fun g _ ↦
      (Set.finite_univ.prod (hMfin g)).image scale
    have hUfin : (⋃ g ∈ (Finset.range (d + 1) : Set ℕ), T g).Finite :=
      (Finset.range (d + 1)).finite_toSet.biUnion hTfin
    have hsub : S ⊆ ({0} : Set F[X]) ∪ (⋃ g ∈ (Finset.range (d + 1) : Set ℕ), T g) := by
      intro B ⟨hdeg, htle⟩
      by_cases h0 : B = 0
      · exact Or.inl h0
      · right
        have hBdeg : B.natDegree ≤ d := by
          have hlt : (B.natDegree : WithBot ℕ) < ((d + 1 : ℕ) : WithBot ℕ) := by
            rwa [← Polynomial.degree_eq_natDegree h0]
          exact Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hlt)
        let g := d - B.natDegree
        have hg_mem : g ∈ Finset.range (d + 1) := by
          rw [Finset.mem_range]
          omega
        let M := Polynomial.C B.leadingCoeff⁻¹ * B
        have hMmon : M.Monic := by
          rw [show M = B * Polynomial.C B.leadingCoeff⁻¹ from mul_comm _ _]
          exact Polynomial.monic_mul_leadingCoeff_inv h0
        have hMdeg : M.natDegree = d - g := by
          have h1 : M.natDegree = B.natDegree :=
            Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr h0))
          omega
        have hMpow : t - g ≤ (powPart M).natDegree := by
          simp only [deficitPow, h0, ↓reduceIte] at htle
          change t ≤ g + (powPart M).natDegree at htle
          omega
        have hBeq : Polynomial.C B.leadingCoeff * M = B := by
          dsimp only [M]
          rw [← mul_assoc, ← map_mul,
            mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr h0), map_one, one_mul]
        exact Set.mem_iUnion₂.mpr ⟨g, hg_mem, (B.leadingCoeff, M),
          ⟨Set.mem_univ _, ⟨hMmon, hMdeg⟩, hMpow⟩, hBeq⟩
    have hcard_nat : Set.ncard S ≤
        1 + ∑ g ∈ Finset.range (d + 1), Nat.card F * Set.ncard (Mset g) := by
      calc Set.ncard S
          ≤ Set.ncard (({0} : Set F[X]) ∪ (⋃ g ∈ (Finset.range (d + 1) : Set ℕ), T g)) :=
            Set.ncard_le_ncard hsub ((Set.finite_singleton 0).union hUfin)
        _ ≤ Set.ncard ({0} : Set F[X]) + Set.ncard (⋃ g ∈ (Finset.range (d + 1) : Set ℕ), T g) :=
            Set.ncard_union_le _ _
        _ ≤ 1 + ∑ g ∈ Finset.range (d + 1), Set.ncard (T g) := by
            rw [Set.ncard_singleton]
            exact Nat.add_le_add_left (ncard_biUnion_finset_le _ _ hTfin) 1
        _ ≤ 1 + ∑ g ∈ Finset.range (d + 1), Nat.card F * Set.ncard (Mset g) := by
            refine Nat.add_le_add_left (Finset.sum_le_sum fun g _ ↦ ?_) 1
            calc Set.ncard (T g)
                ≤ Set.ncard ((Set.univ : Set F) ×ˢ Mset g) :=
                  Set.ncard_image_le (Set.finite_univ.prod (hMfin g))
              _ = Set.ncard (Set.univ : Set F) * Set.ncard (Mset g) := Set.ncard_prod
              _ = Nat.card F * Set.ncard (Mset g) := by rw [Set.ncard_univ]
    have hcard_real : (Set.ncard S : ℝ) ≤
        1 + ∑ g ∈ Finset.range (d + 1), q * (Set.ncard (Mset g) : ℝ) := by
      simp only [q]
      exact_mod_cast hcard_nat
    have hsum_le : ∑ g ∈ Finset.range (d + 1), q * (Set.ncard (Mset g) : ℝ) ≤
        8 * q ^ ((d + 1 : ℝ) - (t : ℝ) / 2) := by
      calc ∑ g ∈ Finset.range (d + 1), q * (Set.ncard (Mset g) : ℝ)
          ≤ ∑ g ∈ Finset.range (d + 1),
              q * (4 * q ^ (((d - g : ℕ) : ℝ) - ((t - g : ℕ) : ℝ) / 2)) :=
            Finset.sum_le_sum fun g _ ↦
              mul_le_mul_of_nonneg_left (ncard_monic_powPart_ge_le hq (d - g) (t - g)) hqpos.le
        _ ≤ ∑ g ∈ Finset.range (d + 1),
              4 * q ^ ((d + 1 : ℝ) - (t : ℝ) / 2) * (q ^ (-(1 / 2 : ℝ))) ^ g := by
            refine Finset.sum_le_sum fun g hg ↦ ?_
            have hgd : g ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hg)
            have htg : (t : ℝ) - (g : ℝ) ≤ ((t - g : ℕ) : ℝ) := by
              by_cases h : g ≤ t
              · rw [Nat.cast_sub h]
              · have h0 : t - g = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_le h)
                rw [h0, Nat.cast_zero]
                have hlt : (t : ℝ) < (g : ℝ) := by exact_mod_cast Nat.lt_of_not_le h
                linarith
            have hexp : 1 + (((d - g : ℕ) : ℝ) - ((t - g : ℕ) : ℝ) / 2) ≤
                ((d + 1 : ℝ) - (t : ℝ) / 2) + -(g : ℝ) / 2 := by
              rw [Nat.cast_sub hgd]
              linarith
            rw [rpow_neg_half_pow hqpos g]
            calc q * (4 * q ^ (((d - g : ℕ) : ℝ) - ((t - g : ℕ) : ℝ) / 2))
                = 4 * (q ^ (1 : ℝ) * q ^ (((d - g : ℕ) : ℝ) - ((t - g : ℕ) : ℝ) / 2)) := by
                  rw [Real.rpow_one]; ring
              _ = 4 * q ^ (1 + (((d - g : ℕ) : ℝ) - ((t - g : ℕ) : ℝ) / 2)) := by
                  rw [← Real.rpow_add hqpos]
              _ ≤ 4 * q ^ (((d + 1 : ℝ) - (t : ℝ) / 2) + -(g : ℝ) / 2) :=
                  mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow_of_exponent_le (by linarith) hexp) (by norm_num)
              _ = 4 * q ^ ((d + 1 : ℝ) - (t : ℝ) / 2) * q ^ (-(g : ℝ) / 2) := by
                  rw [Real.rpow_add hqpos]; ring
        _ = 4 * q ^ ((d + 1 : ℝ) - (t : ℝ) / 2) *
              ∑ g ∈ Finset.range (d + 1), (q ^ (-(1 / 2 : ℝ))) ^ g := by
            rw [← Finset.mul_sum]
        _ ≤ 4 * q ^ ((d + 1 : ℝ) - (t : ℝ) / 2) * 2 :=
            mul_le_mul_of_nonneg_left (sum_range_rpow_neg_half_le hq4 _) (by positivity)
        _ = 8 * q ^ ((d + 1 : ℝ) - (t : ℝ) / 2) := by ring
    have hone_le : (1 : ℝ) ≤ q ^ ((d + 1 : ℝ) - (t : ℝ) / 2) := by
      have hexp_nonneg : (0 : ℝ) ≤ (d + 1 : ℝ) - (t : ℝ) / 2 := by
        have ht_real : (t : ℝ) ≤ (d + 1 : ℝ) := by exact_mod_cast ht_le
        linarith
      calc (1 : ℝ) = q ^ (0 : ℝ) := (Real.rpow_zero q).symm
        _ ≤ q ^ ((d + 1 : ℝ) - (t : ℝ) / 2) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_nonneg
    linarith

/-- Nonzero polynomial version of `ncard_degreeLT_deficitPow_ge_le`. -/
lemma ncard_poly_powPart_ge_le (hq : 4 ≤ Nat.card F) (d t : ℕ) :
    (Set.ncard {B : F[X] | B ≠ 0 ∧ B.natDegree ≤ d ∧
        t ≤ (powPart (Polynomial.C B.leadingCoeff⁻¹ * B)).natDegree} : ℝ) ≤
      10 * (Nat.card F : ℝ) ^ ((d + 1 : ℝ) - (t : ℝ) / 2) := by
  classical
  have hsub : {B : F[X] | B ≠ 0 ∧ B.natDegree ≤ d ∧
        t ≤ (powPart (Polynomial.C B.leadingCoeff⁻¹ * B)).natDegree} ⊆
      {B : F[X] | B.degree < (d + 1 : ℕ) ∧ t ≤ deficitPow d B} := by
    intro B ⟨h0, hdeg, hpow⟩
    refine ⟨?_, ?_⟩
    · rw [Polynomial.degree_eq_natDegree h0]
      exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hdeg)
    · simp only [deficitPow, h0, ↓reduceIte]
      omega
  have hfin : ({B : F[X] | B.degree < (d + 1 : ℕ) ∧ t ≤ deficitPow d B}).Finite :=
    (finite_degree_lt (d + 1)).subset fun _ h ↦ h.1
  have hle : (Set.ncard {B : F[X] | B ≠ 0 ∧ B.natDegree ≤ d ∧
        t ≤ (powPart (Polynomial.C B.leadingCoeff⁻¹ * B)).natDegree} : ℝ) ≤
      (Set.ncard {B : F[X] | B.degree < (d + 1 : ℕ) ∧ t ≤ deficitPow d B} : ℝ) := by
    exact_mod_cast Set.ncard_le_ncard hsub hfin
  exact hle.trans (ncard_degreeLT_deficitPow_ge_le hq d t)

omit [Finite F] in
/-- Characterization of `monicOfDegree F m` in terms of coefficients. -/
private lemma mem_monicOfDegree_of_coeff {p : F[X]} {m : ℕ} (h1 : p.coeff m = 1)
    (h0 : ∀ j, m < j → p.coeff j = 0) : p ∈ monicOfDegree F m := by
  have hpne : p ≠ 0 := by
    intro hp0
    simp [hp0] at h1
  have hle : p.natDegree ≤ m := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr h0
  have hge : m ≤ p.natDegree := Polynomial.le_natDegree_of_ne_zero (by simp [h1])
  have hdeg : p.natDegree = m := le_antisymm hle hge
  refine ⟨?_, hdeg⟩
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, h1]

/-- Single-polynomial bound on `deficitPow ((n - 1) / 2) (oddPart g)` for `g ∈ monicOfDegree F n`. -/
lemma ncard_monic_oddPart_deficitPow_ge_le (hq : 4 ≤ Nat.card F) {n : ℕ} (hn : 1 ≤ n) (t : ℕ) :
    (Set.ncard {g : F[X] | g ∈ monicOfDegree F n ∧
        t ≤ deficitPow ((n - 1) / 2) (oddPart g)} : ℝ) ≤
      10 * (Nat.card F : ℝ) ^ ((n : ℝ) - (t : ℝ) / 2) := by
  set q : ℝ := (Nat.card F : ℝ)
  have hq4 : (4 : ℝ) ≤ q := by simp only [q]; exact_mod_cast hq
  have hqpos : 0 < q := by linarith
  let d := (n - 1) / 2
  let S : Set F[X] := {g : F[X] | g ∈ monicOfDegree F n ∧ t ≤ deficitPow d (oddPart g)}
  let Φ : F[X] → F[X] × F[X] := fun g ↦ (evenPart g, oddPart g)
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · -- Even case: `n = 2 * m` (`m ≥ 1`), `d = m - 1`, `d + 1 = m`.
    have hm : 1 ≤ m := by omega
    have hd1 : d + 1 = m := by dsimp [d]; omega
    let Bset : Set F[X] := {B : F[X] | B.degree < (d + 1 : ℕ) ∧ t ≤ deficitPow d B}
    have hBfin : Bset.Finite := (finite_degree_lt (d + 1)).subset fun _ h ↦ h.1
    have hsub : Φ '' S ⊆ monicOfDegree F m ×ˢ Bset := by
      rintro _ ⟨g, ⟨hg, ht⟩, rfl⟩
      refine ⟨?_, ?_, ht⟩
      · refine mem_monicOfDegree_of_coeff ?_ ?_
        · rw [coeff_evenPart, ← hg.2]
          exact hg.1.leadingCoeff
        · intro j hj
          rw [coeff_evenPart]
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hg.2]; omega)
      · rw [Polynomial.degree_lt_iff_coeff_zero]
        intro j hj
        rw [coeff_oddPart]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hg.2]; omega)
    have hcard_nat : Set.ncard S ≤ Nat.card F ^ m * Set.ncard Bset := by
      calc Set.ncard S
          = Set.ncard (Φ '' S) := (Set.ncard_image_of_injective S evenPart_oddPart_injective).symm
        _ ≤ Set.ncard (monicOfDegree F m ×ˢ Bset) :=
            Set.ncard_le_ncard hsub ((monicOfDegree_finite m).prod hBfin)
        _ = Set.ncard (monicOfDegree F m) * Set.ncard Bset := Set.ncard_prod
        _ = Nat.card F ^ m * Set.ncard Bset := by rw [ncard_monicOfDegree]
    have hcard_real : (Set.ncard S : ℝ) ≤ q ^ m * (Set.ncard Bset : ℝ) := by
      simp only [q]
      exact_mod_cast hcard_nat
    calc (Set.ncard S : ℝ)
        ≤ q ^ m * (Set.ncard Bset : ℝ) := hcard_real
      _ ≤ q ^ m * (10 * q ^ ((d + 1 : ℝ) - (t : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left (ncard_degreeLT_deficitPow_ge_le hq d t) (by positivity)
      _ = 10 * q ^ (((2 * m : ℕ) : ℝ) - (t : ℝ) / 2) := by
          have hd1_real : (d + 1 : ℝ) = (m : ℝ) := by exact_mod_cast hd1
          rw [hd1_real, ← Real.rpow_natCast q m]
          calc q ^ (m : ℝ) * (10 * q ^ ((m : ℝ) - (t : ℝ) / 2))
              = 10 * (q ^ (m : ℝ) * q ^ ((m : ℝ) - (t : ℝ) / 2)) := by ring
            _ = 10 * q ^ ((m : ℝ) + ((m : ℝ) - (t : ℝ) / 2)) := by rw [← Real.rpow_add hqpos]
            _ = 10 * q ^ (((2 * m : ℕ) : ℝ) - (t : ℝ) / 2) := by
                congr 2
                push_cast
                ring
  · -- Odd case: `n = 2 * m + 1`, `d = m`.
    have hdm : d = m := by dsimp [d]; omega
    let Aset : Set F[X] := {A : F[X] | A.degree < (m + 1 : ℕ)}
    let Bset : Set F[X] := {B : F[X] | B ∈ monicOfDegree F m ∧ t ≤ (powPart B).natDegree}
    have hBfin : Bset.Finite := (monicOfDegree_finite m).subset fun _ h ↦ h.1
    have hsub : Φ '' S ⊆ Aset ×ˢ Bset := by
      rintro _ ⟨g, ⟨hg, ht⟩, rfl⟩
      have hodd : oddPart g ∈ monicOfDegree F m := by
        refine mem_monicOfDegree_of_coeff ?_ ?_
        · rw [coeff_oddPart, ← hg.2]
          exact hg.1.leadingCoeff
        · intro j hj
          rw [coeff_oddPart]
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hg.2]; omega)
      refine ⟨?_, hodd, ?_⟩
      · change (evenPart g).degree < ((m + 1 : ℕ) : WithBot ℕ)
        rw [Polynomial.degree_lt_iff_coeff_zero]
        intro j hj
        rw [coeff_evenPart]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hg.2]; omega)
      · rw [hdm, deficitPow_of_mem_monicOfDegree hodd] at ht
        exact ht
    have hcard_nat : Set.ncard S ≤ Nat.card F ^ (m + 1) * Set.ncard Bset := by
      calc Set.ncard S
          = Set.ncard (Φ '' S) := (Set.ncard_image_of_injective S evenPart_oddPart_injective).symm
        _ ≤ Set.ncard (Aset ×ˢ Bset) :=
            Set.ncard_le_ncard hsub ((finite_degree_lt (m + 1)).prod hBfin)
        _ = Set.ncard Aset * Set.ncard Bset := Set.ncard_prod
        _ = Nat.card F ^ (m + 1) * Set.ncard Bset := by rw [ncard_degree_lt]
    have hcard_real : (Set.ncard S : ℝ) ≤ q ^ (m + 1) * (Set.ncard Bset : ℝ) := by
      simp only [q]
      exact_mod_cast hcard_nat
    calc (Set.ncard S : ℝ)
        ≤ q ^ (m + 1) * (Set.ncard Bset : ℝ) := hcard_real
      _ ≤ q ^ (m + 1) * (4 * q ^ ((m : ℝ) - (t : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left (ncard_monic_powPart_ge_le hq m t) (by positivity)
      _ = 4 * q ^ (((2 * m + 1 : ℕ) : ℝ) - (t : ℝ) / 2) := by
          rw [← Real.rpow_natCast q (m + 1)]
          calc q ^ ((m + 1 : ℕ) : ℝ) * (4 * q ^ ((m : ℝ) - (t : ℝ) / 2))
              = 4 * (q ^ ((m + 1 : ℕ) : ℝ) * q ^ ((m : ℝ) - (t : ℝ) / 2)) := by ring
            _ = 4 * q ^ (((m + 1 : ℕ) : ℝ) + ((m : ℝ) - (t : ℝ) / 2)) := by
                rw [← Real.rpow_add hqpos]
            _ = 4 * q ^ (((2 * m + 1 : ℕ) : ℝ) - (t : ℝ) / 2) := by
                congr 2
                push_cast
                ring
      _ ≤ 10 * q ^ (((2 * m + 1 : ℕ) : ℝ) - (t : ℝ) / 2) := by
          have : 0 ≤ q ^ (((2 * m + 1 : ℕ) : ℝ) - (t : ℝ) / 2) := Real.rpow_nonneg hqpos.le _
          linarith

/-- Single-shift bound: if `h₀.degree < n`, shifting by `h₀` preserves `monicOfDegree F n`. -/
lemma ncard_monic_shift_deficitPow_ge_le (hq : 4 ≤ Nat.card F) {n : ℕ} (hn : 1 ≤ n)
    {h₀ : F[X]} (hh₀ : h₀.degree < n) (t : ℕ) :
    (Set.ncard {f : F[X] | f ∈ monicOfDegree F n ∧
        t ≤ deficitPow ((n - 1) / 2) (oddPart (f + h₀))} : ℝ) ≤
      10 * (Nat.card F : ℝ) ^ ((n : ℝ) - (t : ℝ) / 2) := by
  let S := {f : F[X] | f ∈ monicOfDegree F n ∧ t ≤ deficitPow ((n - 1) / 2) (oddPart (f + h₀))}
  let T := {g : F[X] | g ∈ monicOfDegree F n ∧ t ≤ deficitPow ((n - 1) / 2) (oddPart g)}
  have hsub : (· + h₀) '' S ⊆ T := by
    rintro _ ⟨f, ⟨hf, ht⟩, rfl⟩
    have hdegf : f.degree = (n : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree hf.1.ne_zero, hf.2]
    have hlt : h₀.degree < f.degree := by rwa [hdegf]
    have hmon : (f + h₀).Monic := hf.1.add_of_left hlt
    have hdeg_add : (f + h₀).natDegree = n := by
      have h1 : ((f + h₀).natDegree : WithBot ℕ) = (n : WithBot ℕ) := by
        rw [← Polynomial.degree_eq_natDegree hmon.ne_zero,
          Polynomial.degree_add_eq_left_of_degree_lt hlt, hdegf]
      exact WithBot.coe_injective h1
    exact ⟨⟨hmon, hdeg_add⟩, ht⟩
  have hTfin : T.Finite := (monicOfDegree_finite n).subset fun _ h ↦ h.1
  have hle : Set.ncard S ≤ Set.ncard T := by
    rw [← Set.ncard_image_of_injective S (add_left_injective h₀)]
    exact Set.ncard_le_ncard hsub hTfin
  have hle_real : (Set.ncard S : ℝ) ≤ (Set.ncard T : ℝ) := by exact_mod_cast hle
  exact hle_real.trans (ncard_monic_oddPart_deficitPow_ge_le hq hn t)

/-- The `k`-shift union bound: for `k ≥ 1`, `n ≥ 1`, shifts `h : Fin k → F[X]` of degree `< n`,
and `4 ≤ |F|`, the number of `f ∈ monicOfDegree F n` with
`∑ i, deficitPow ((n - 1) / 2) (oddPart (f + h i)) ≥ t` is at most
`10 * k * |F| ^ (n - t / (2 * k))`. -/
lemma ncard_monic_shifts_deficitPow_ge_le (hq : 4 ≤ Nat.card F)
    {k : ℕ} (hk : 1 ≤ k) (h : Fin k → F[X]) {n : ℕ} (hn : 1 ≤ n)
    (hh : ∀ i : Fin k, (h i).degree < n) (t : ℕ) :
    (Set.ncard {f : F[X] | f ∈ monicOfDegree F n ∧
        t ≤ ∑ i : Fin k, deficitPow ((n - 1) / 2) (oddPart (f + h i))} : ℝ) ≤
      10 * (k : ℝ) * (Nat.card F : ℝ) ^ ((n : ℝ) - (t : ℝ) / (2 * (k : ℝ))) := by
  set q : ℝ := (Nat.card F : ℝ)
  have hq4 : (4 : ℝ) ≤ q := by simp only [q]; exact_mod_cast hq
  have hqpos : 0 < q := by linarith
  let d := (n - 1) / 2
  let m := (t + k - 1) / k
  have hk_pos : 0 < k := hk
  have htm : t ≤ k * m := by
    have hdiv := Nat.div_add_mod (t + k - 1) k
    have hmod := Nat.mod_lt (t + k - 1) hk_pos
    change k * m + (t + k - 1) % k = t + k - 1 at hdiv
    omega
  let S : Set F[X] :=
    {f : F[X] | f ∈ monicOfDegree F n ∧ t ≤ ∑ i : Fin k, deficitPow d (oddPart (f + h i))}
  let T : Fin k → Set F[X] := fun i ↦
    {f : F[X] | f ∈ monicOfDegree F n ∧ m ≤ deficitPow d (oddPart (f + h i))}
  have hTfin : ∀ i ∈ (Finset.univ : Finset (Fin k)), (T i).Finite := fun i _ ↦
    (monicOfDegree_finite n).subset fun _ h ↦ h.1
  have hsub : S ⊆ ⋃ i ∈ ((Finset.univ : Finset (Fin k)) : Set (Fin k)), T i := by
    intro f ⟨hf, hsum⟩
    have hex : ∃ i : Fin k, m ≤ deficitPow d (oddPart (f + h i)) := by
      rcases Nat.eq_zero_or_pos t with rfl | ht_pos
      · refine ⟨⟨0, hk_pos⟩, ?_⟩
        have hm0 : m = 0 := Nat.div_eq_of_lt (by omega)
        rw [hm0]
        exact Nat.zero_le _
      · by_contra hnot
        push Not at hnot
        have hm_pos : 1 ≤ m := by
          dsimp only [m]
          exact Nat.div_pos (by omega) hk_pos
        have hlt : k * (m - 1) < t := by
          have hdiv := Nat.div_add_mod (t + k - 1) k
          change k * m + (t + k - 1) % k = t + k - 1 at hdiv
          have hmul : k * (m - 1) + k = k * m := by
            rw [← Nat.mul_add_one, Nat.sub_add_cancel hm_pos]
          omega
        have hle_sum : ∑ i : Fin k, deficitPow d (oddPart (f + h i)) ≤ k * (m - 1) := by
          calc ∑ i : Fin k, deficitPow d (oddPart (f + h i))
              ≤ ∑ _i : Fin k, (m - 1) :=
                Finset.sum_le_sum fun i _ ↦ by
                  have := hnot i
                  omega
            _ = k * (m - 1) := by simp
        omega
    obtain ⟨i, hi⟩ := hex
    exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, hf, hi⟩
  have hUfin : (⋃ i ∈ ((Finset.univ : Finset (Fin k)) : Set (Fin k)), T i).Finite :=
    (Finset.univ : Finset (Fin k)).finite_toSet.biUnion hTfin
  have hcard_nat : Set.ncard S ≤ ∑ i : Fin k, Set.ncard (T i) := by
    calc Set.ncard S
        ≤ Set.ncard (⋃ i ∈ ((Finset.univ : Finset (Fin k)) : Set (Fin k)), T i) :=
          Set.ncard_le_ncard hsub hUfin
      _ ≤ ∑ i ∈ (Finset.univ : Finset (Fin k)), Set.ncard (T i) :=
          ncard_biUnion_finset_le _ _ hTfin
  have hcard_real : (Set.ncard S : ℝ) ≤ ∑ i : Fin k, (Set.ncard (T i) : ℝ) := by
    exact_mod_cast hcard_nat
  have hexp : (n : ℝ) - (m : ℝ) / 2 ≤ (n : ℝ) - (t : ℝ) / (2 * (k : ℝ)) := by
    have hk_real : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
    have htm_real : (t : ℝ) ≤ (k : ℝ) * (m : ℝ) := by exact_mod_cast htm
    have hdiv : (t : ℝ) / (2 * (k : ℝ)) ≤ (m : ℝ) / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  calc (Set.ncard S : ℝ)
      ≤ ∑ i : Fin k, (Set.ncard (T i) : ℝ) := hcard_real
    _ ≤ ∑ _i : Fin k, 10 * q ^ ((n : ℝ) - (m : ℝ) / 2) :=
        Finset.sum_le_sum fun i _ ↦ ncard_monic_shift_deficitPow_ge_le hq hn (hh i) m
    _ = 10 * (k : ℝ) * q ^ ((n : ℝ) - (m : ℝ) / 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ 10 * (k : ℝ) * q ^ ((n : ℝ) - (t : ℝ) / (2 * (k : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by linarith) hexp) (by positivity)

end CardinalityBounds

end ChowlaAndTwinPrimeOverFqT
