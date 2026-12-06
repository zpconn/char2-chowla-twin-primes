import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Statements
import New.TwinPrimes.SingularSeries

/-!
# Symmetric Vaughan identity and main-term reduction over `𝔽_q[T]`

Proves unconditionally (pure Mathlib, zero `sorry`, zero extra axioms):
1. Fundamental polynomial arithmetic-function identities (`monicDivisors`,
   `sum_vonMangoldt_monicDivisors`, `sum_moebius_monicDivisors`,
   `vonMangoldt_eq_sum_moebius_mul_natDegree`, exact polynomial Möbius cancellation
   `sum_moebius_monicOfDegree`, and exact polynomial PNT `sum_vonMangoldt_monicOfDegree`).
2. Symmetric Vaughan decomposition at cutoff `L` (`vonMangoldtLe`, `vonMangoldtGt`,
   `symmetric_vaughan_identity`, and splitting `T₄ = region4ATerm + region4BTerm`).
3. Polynomial Euler totient `polyTotient`, exact CRT counting (`card_monic_dvd_and_add_dvd`),
   and exact CRT formulas for `T₃` and Region 4A (`T3_eq_crt_sum`, `region4A_eq_crt_sum`).
4. General Euler-product identity on `primes F →₀ α` and exponential convergence of `M₁`, `T₃`,
   `2 * M₁ - T₃`, and Region 4A to the Hardy–Littlewood singular series `𝔖_q h * q ^ n`.
-/

set_option autoImplicit false

namespace ChowlaAndTwinPrimeOverFqT

open Filter Submonoid UniqueFactorizationMonoid
open scoped Classical Polynomial

@[inherit_doc] local notation "Λ" => vonMangoldt

/-! ## §1. Monic divisors and fundamental polynomial arithmetic-function identities -/

section ArithmeticIdentities

variable {F : Type*} [Field F]

/-- The finite set of monic divisors of a nonzero polynomial `f : F[X]` (empty if `f = 0`). -/
noncomputable def monicDivisors (f : F[X]) : Finset F[X] :=
  if f = 0 then ∅ else ((normalizedFactors f).powerset.map Multiset.prod).toFinset

lemma monic_of_mem_normalizedFactors {f p : F[X]} (hp : p ∈ normalizedFactors f) : p.Monic := by
  rw [← normalize_normalized_factor p hp]
  exact Polynomial.monic_normalize (irreducible_of_normalized_factor p hp).ne_zero

lemma mem_primes_of_mem_normalizedFactors {f p : F[X]} (hp : p ∈ normalizedFactors f) :
    p ∈ primes F :=
  ⟨monic_of_mem_normalizedFactors hp, irreducible_of_normalized_factor p hp⟩

lemma mem_monicDivisors {f : F[X]} (hf : f ≠ 0) {d : F[X]} :
    d ∈ monicDivisors f ↔ d.Monic ∧ d ∣ f := by
  simp only [monicDivisors, hf, ↓reduceIte, Multiset.mem_toFinset, Multiset.mem_map,
    Multiset.mem_powerset]
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨by simpa using Polynomial.monic_multiset_prod_of_monic s id fun p hp ↦
      monic_of_mem_normalizedFactors (Multiset.mem_of_le hs hp), ?_⟩
    have hdvd : s.prod ∣ (normalizedFactors f).prod := Multiset.prod_dvd_prod_of_le hs
    rw [prod_normalizedFactors_eq hf] at hdvd
    exact hdvd.trans (normalize_associated f).dvd
  · rintro ⟨hd_monic, hd_dvd⟩
    refine ⟨normalizedFactors d, ?_, ?_⟩
    · exact (dvd_iff_normalizedFactors_le_normalizedFactors hd_monic.ne_zero hf).mp hd_dvd
    · rw [prod_normalizedFactors_eq hd_monic.ne_zero, hd_monic.normalize_eq_self]

lemma mem_monicDivisors_of_monic {f : F[X]} (hf : f.Monic) {d : F[X]} :
    d ∈ monicDivisors f ↔ d.Monic ∧ d ∣ f :=
  mem_monicDivisors hf.ne_zero

lemma monicDivisors_one : monicDivisors (1 : F[X]) = {1} := by
  ext d
  rw [mem_monicDivisors one_ne_zero, Finset.mem_singleton]
  constructor
  · rintro ⟨hd, hd1⟩
    have hdeg : d.natDegree ≤ 0 := by
      simpa using Polynomial.natDegree_le_of_dvd hd1 one_ne_zero
    exact Polynomial.eq_one_of_monic_natDegree_zero hd (Nat.eq_zero_of_le_zero hdeg)
  · rintro rfl
    exact ⟨Polynomial.monic_one, dvd_refl 1⟩

lemma monic_div_of_dvd {f d : F[X]} (hf : f.Monic) (hd : d.Monic) (hdvd : d ∣ f) :
    (f / d).Monic := by
  have hmul : d * (f / d) = f := EuclideanDomain.mul_div_cancel' hd.ne_zero hdvd
  have hlc : d.leadingCoeff * (f / d).leadingCoeff = f.leadingCoeff := by
    rw [← Polynomial.leadingCoeff_mul, hmul]
  rw [hd.leadingCoeff, one_mul, hf.leadingCoeff] at hlc
  exact hlc

lemma natDegree_div_of_dvd {f d : F[X]} (hf : f ≠ 0) (hd : d ≠ 0) (hdvd : d ∣ f) :
    (f / d).natDegree = f.natDegree - d.natDegree := by
  have hmul : d * (f / d) = f := EuclideanDomain.mul_div_cancel' hd hdvd
  have hne : f / d ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul
    exact hf hmul.symm
  have hdeg : d.natDegree + (f / d).natDegree = f.natDegree := by
    rw [← Polynomial.natDegree_mul hd hne, hmul]
  omega

lemma monicDivisors_prime_pow {P : F[X]} (hP : P ∈ primes F) (e : ℕ) :
    monicDivisors (P ^ e) = (Finset.range (e + 1)).image (P ^ ·) := by
  ext d
  rw [mem_monicDivisors (hP.1.pow e).ne_zero, Finset.mem_image]
  constructor
  · rintro ⟨hd_monic, hd_dvd⟩
    obtain ⟨k, hke, hassoc⟩ := (dvd_prime_pow hP.2.prime e).mp hd_dvd
    refine ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hke), ?_⟩
    exact Polynomial.eq_of_monic_of_associated (hP.1.pow k) hd_monic hassoc.symm
  · rintro ⟨k, hk, rfl⟩
    exact ⟨hP.1.pow k, pow_dvd_pow P (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))⟩

lemma pow_injOn_primes {P : F[X]} (hP : P ∈ primes F) :
    Function.Injective (fun k : ℕ ↦ P ^ k) := by
  intro a b hab
  have hdeg : a * P.natDegree = b * P.natDegree := by
    simpa only [Polynomial.natDegree_pow] using congrArg Polynomial.natDegree hab
  exact Nat.eq_of_mul_eq_mul_right hP.2.natDegree_pos hdeg

lemma isCoprime_iff_isRelPrime_poly {a b : F[X]} : IsCoprime a b ↔ IsRelPrime a b := by
  refine ⟨IsCoprime.isRelPrime, fun h ↦ ?_⟩
  have hg : IsUnit (EuclideanDomain.gcd a b) :=
    h (EuclideanDomain.gcd_dvd_left a b) (EuclideanDomain.gcd_dvd_right a b)
  obtain ⟨u, hu⟩ := hg.exists_left_inv
  refine ⟨u * EuclideanDomain.gcdA a b, u * EuclideanDomain.gcdB a b, ?_⟩
  have hab := EuclideanDomain.gcd_eq_gcd_ab a b
  calc (u * EuclideanDomain.gcdA a b) * a + (u * EuclideanDomain.gcdB a b) * b
      = u * (a * EuclideanDomain.gcdA a b + b * EuclideanDomain.gcdB a b) := by ring
    _ = u * EuclideanDomain.gcd a b := by rw [← hab]
    _ = 1 := hu

lemma isRelPrime_div_gcd {d a : F[X]} (ha : a ≠ 0) :
    IsRelPrime (d / normalize (EuclideanDomain.gcd d a))
      (a / normalize (EuclideanDomain.gcd d a)) := by
  set u := normalize (EuclideanDomain.gcd d a)
  have hgne : EuclideanDomain.gcd d a ≠ 0 := fun h0 ↦
    ha (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_right d a))
  have hune : u ≠ 0 := by simpa [u] using hgne
  have hu_dvd_d : u ∣ d := (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_left d a)
  have hu_dvd_a : u ∣ a := (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_right d a)
  intro x hxd hxa
  have huxd : u * x ∣ d := by
    rw [← EuclideanDomain.mul_div_cancel' hune hu_dvd_d]
    exact mul_dvd_mul_left u hxd
  have huxa : u * x ∣ a := by
    rw [← EuclideanDomain.mul_div_cancel' hune hu_dvd_a]
    exact mul_dvd_mul_left u hxa
  have hux_dvd_u : u * x ∣ u :=
    (EuclideanDomain.dvd_gcd huxd huxa).trans (normalize_associated _).symm.dvd
  obtain ⟨y, hy⟩ := hux_dvd_u
  have hxy : x * y = 1 := mul_left_cancel₀ hune (by rw [mul_one, ← mul_assoc, ← hy])
  exact isUnit_iff_exists_inv.mpr ⟨y, hxy⟩

lemma sum_monicDivisors_mul_of_isRelPrime {M : Type*} [AddCommMonoid M]
    {a b : F[X]} (ha : a.Monic) (hb : b.Monic) (hab : IsRelPrime a b)
    (g : F[X] → M) :
    ∑ d ∈ monicDivisors (a * b), g d =
      ∑ u ∈ monicDivisors a, ∑ v ∈ monicDivisors b, g (u * v) := by
  rw [← Finset.sum_product']
  refine (Finset.sum_nbij (fun p : F[X] × F[X] ↦ p.1 * p.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
  · intro ⟨u, v⟩ hp
    rw [Finset.mem_product, mem_monicDivisors ha.ne_zero, mem_monicDivisors hb.ne_zero] at hp
    rw [mem_monicDivisors (ha.mul hb).ne_zero]
    exact ⟨hp.1.1.mul hp.2.1, mul_dvd_mul hp.1.2 hp.2.2⟩
  · intro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ hEq
    dsimp only at hEq
    rw [Finset.mem_coe, Finset.mem_product, mem_monicDivisors ha.ne_zero,
      mem_monicDivisors hb.ne_zero] at h₁ h₂
    have hcop1 : IsRelPrime u₁ v₂ := (hab.of_dvd_left h₁.1.2).of_dvd_right h₂.2.2
    have hcop2 : IsRelPrime u₂ v₁ := (hab.of_dvd_left h₂.1.2).of_dvd_right h₁.2.2
    have hdvd1 : u₁ ∣ u₂ := hcop1.dvd_of_dvd_mul_right (hEq ▸ dvd_mul_right u₁ v₁)
    have hdvd2 : u₂ ∣ u₁ := hcop2.dvd_of_dvd_mul_right (hEq.symm ▸ dvd_mul_right u₂ v₂)
    have hu : u₁ = u₂ := Polynomial.eq_of_monic_of_associated h₁.1.1 h₂.1.1
      (associated_of_dvd_dvd hdvd1 hdvd2)
    subst hu
    have hv : v₁ = v₂ := mul_left_cancel₀ h₁.1.1.ne_zero hEq
    exact Prod.ext rfl hv
  · intro d hd
    rw [Finset.mem_coe, mem_monicDivisors (ha.mul hb).ne_zero] at hd
    let u := normalize (EuclideanDomain.gcd d a)
    let v := normalize (EuclideanDomain.gcd d b)
    have hda_ne : EuclideanDomain.gcd d a ≠ 0 := fun h0 ↦
      ha.ne_zero (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_right d a))
    have hdb_ne : EuclideanDomain.gcd d b ≠ 0 := fun h0 ↦
      hb.ne_zero (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_right d b))
    have hu_monic : u.Monic := Polynomial.monic_normalize hda_ne
    have hv_monic : v.Monic := Polynomial.monic_normalize hdb_ne
    have hu_dvd_d : u ∣ d := (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_left d a)
    have hu_dvd_a : u ∣ a := (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_right d a)
    have hv_dvd_d : v ∣ d := (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_left d b)
    have hv_dvd_b : v ∣ b := (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_right d b)
    have huv_rel : IsRelPrime u v := (hab.of_dvd_left hu_dvd_a).of_dvd_right hv_dvd_b
    have huv_dvd_d : u * v ∣ d :=
      (isCoprime_iff_isRelPrime_poly.mpr huv_rel).mul_dvd hu_dvd_d hv_dvd_d
    have hd_dvd_uv : d ∣ u * v := by
      have ha_eq : u * (a / u) = a := EuclideanDomain.mul_div_cancel' hu_monic.ne_zero hu_dvd_a
      have hd_eq : u * (d / u) = d := EuclideanDomain.mul_div_cancel' hu_monic.ne_zero hu_dvd_d
      have hdiv_dvd : d / u ∣ (a / u) * b := by
        have h1 : u * (d / u) ∣ u * ((a / u) * b) := by
          rw [hd_eq, ← mul_assoc, ha_eq]
          exact hd.2
        exact (mul_dvd_mul_iff_left hu_monic.ne_zero).mp h1
      have hrel_du : IsRelPrime (d / u) (a / u) := isRelPrime_div_gcd ha.ne_zero
      have hdu_dvd_b : d / u ∣ b := hrel_du.dvd_of_dvd_mul_left hdiv_dvd
      have hdu_dvd_d : d / u ∣ d := ⟨u, by rw [mul_comm, hd_eq]⟩
      have hdu_dvd_v : d / u ∣ v :=
        (EuclideanDomain.dvd_gcd hdu_dvd_d hdu_dvd_b).trans (normalize_associated _).symm.dvd
      rw [← hd_eq]
      exact mul_dvd_mul_left u hdu_dvd_v
    refine ⟨(u, v), ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_product, mem_monicDivisors ha.ne_zero,
        mem_monicDivisors hb.ne_zero]
      exact ⟨⟨hu_monic, hu_dvd_a⟩, ⟨hv_monic, hv_dvd_b⟩⟩
    · exact Polynomial.eq_of_monic_of_associated (hu_monic.mul hv_monic) hd.1
        (associated_of_dvd_dvd huv_dvd_d hd_dvd_uv)

/-- Every monic polynomial `f ≠ 1` factors as `f = P ^ e * g` with `P ∈ primes F`, `1 ≤ e`,
`g.Monic`, `IsRelPrime (P ^ e) g`, and `g.natDegree < f.natDegree`. -/
lemma exists_prime_pow_mul_of_monic_ne_one {f : F[X]} (hf : f.Monic) (hf1 : f ≠ 1) :
    ∃ P ∈ primes F, ∃ e : ℕ, 1 ≤ e ∧ ∃ g : F[X],
      g.Monic ∧ IsRelPrime (P ^ e) g ∧ f = P ^ e * g ∧ g.natDegree < f.natDegree := by
  have hnf_ne : normalizedFactors f ≠ 0 := by
    intro h0
    have hprod := prod_normalizedFactors_eq hf.ne_zero
    rw [h0, Multiset.prod_zero, hf.normalize_eq_self] at hprod
    exact hf1 hprod.symm
  obtain ⟨P, hPmem⟩ := Multiset.exists_mem_of_ne_zero hnf_ne
  have hP : P ∈ primes F := mem_primes_of_mem_normalizedFactors hPmem
  set e := (normalizedFactors f).count P
  have he : 1 ≤ e := Multiset.count_pos.mpr hPmem
  have hPe_dvd : P ^ e ∣ f := by
    have hle : Multiset.replicate e P ≤ normalizedFactors f :=
      Multiset.le_count_iff_replicate_le.mp le_rfl
    have h1 : (Multiset.replicate e P).prod ∣ (normalizedFactors f).prod :=
      Multiset.prod_dvd_prod_of_le hle
    rw [Multiset.prod_replicate, prod_normalizedFactors_eq hf.ne_zero, hf.normalize_eq_self] at h1
    exact h1
  set g := f / P ^ e
  have hPe_monic : (P ^ e).Monic := hP.1.pow e
  have hg_monic : g.Monic := monic_div_of_dvd hf hPe_monic hPe_dvd
  have hfg : f = P ^ e * g := (EuclideanDomain.mul_div_cancel' hPe_monic.ne_zero hPe_dvd).symm
  have hP_ndvd_g : ¬ P ∣ g := by
    intro hPg
    have hPe1_dvd : P ^ (e + 1) ∣ f := by
      rw [hfg, pow_succ]
      exact mul_dvd_mul_left (P ^ e) hPg
    have hle : normalizedFactors (P ^ (e + 1)) ≤ normalizedFactors f :=
      (dvd_iff_normalizedFactors_le_normalizedFactors
        (hP.1.pow (e + 1)).ne_zero hf.ne_zero).mp hPe1_dvd
    have hcnt : (normalizedFactors (P ^ (e + 1))).count P ≤ e :=
      Multiset.count_le_of_le P hle
    have hnfP : normalizedFactors (P ^ (e + 1)) = Multiset.replicate (e + 1) P := by
      rw [normalizedFactors_pow, normalizedFactors_irreducible hP.2, hP.1.normalize_eq_self]
      simp [Multiset.nsmul_singleton]
    rw [hnfP, Multiset.count_replicate_self] at hcnt
    omega
  have hrel : IsRelPrime (P ^ e) g :=
    (hP.2.isRelPrime_iff_not_dvd.mpr hP_ndvd_g).pow_left
  have hdeg_lt : g.natDegree < f.natDegree := by
    have hdeg : f.natDegree = e * P.natDegree + g.natDegree := by
      rw [hfg, Polynomial.natDegree_mul hPe_monic.ne_zero hg_monic.ne_zero,
        Polynomial.natDegree_pow]
    have hpos : 0 < e * P.natDegree := Nat.mul_pos (by omega) hP.2.natDegree_pos
    omega
  exact ⟨P, hP, e, he, g, hg_monic, hrel, hfg, hdeg_lt⟩

lemma vonMangoldt_one : Λ (1 : F[X]) = 0 := by
  apply vonMangoldt_eq_zero
  rintro ⟨P, hP, m, hm, h1⟩
  have hdeg := congrArg Polynomial.natDegree h1
  rw [Polynomial.natDegree_one, Polynomial.natDegree_pow] at hdeg
  have hpos : 0 < m * P.natDegree := Nat.mul_pos (by omega) hP.2.natDegree_pos
  omega

/-- `∑_{d ∣ f, d monic} Λ(d) = deg(f)` for every monic `f : F[X]`. -/
theorem sum_vonMangoldt_monicDivisors {f : F[X]} (hf : f.Monic) :
    ∑ d ∈ monicDivisors f, Λ d = f.natDegree := by
  induction hn : f.natDegree using Nat.strong_induction_on generalizing f with
  | h n ih =>
    by_cases hf1 : f = 1
    · subst hf1
      rw [monicDivisors_one, Finset.sum_singleton, vonMangoldt_one, ← hn, Polynomial.natDegree_one]
    · obtain ⟨P, hP, e, he, g, hg_monic, hrel, rfl, hdeg_lt⟩ :=
        exists_prime_pow_mul_of_monic_ne_one hf hf1
      rw [sum_monicDivisors_mul_of_isRelPrime (hP.1.pow e) hg_monic hrel]
      have hPe_sum : ∑ u ∈ monicDivisors (P ^ e), Λ u = (P ^ e).natDegree := by
        rw [monicDivisors_prime_pow hP e,
          Finset.sum_image (fun _ _ _ _ h ↦ pow_injOn_primes hP h),
          Finset.sum_range_succ', pow_zero, vonMangoldt_one, add_zero]
        have hterm : ∀ k ∈ Finset.range e, Λ (P ^ (k + 1)) = P.natDegree :=
          fun k _ ↦ vonMangoldt_prime_pow hP (Nat.succ_le_succ (Nat.zero_le k))
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul,
          Polynomial.natDegree_pow]
      have hzero : ∀ u ∈ monicDivisors (P ^ e), ∀ v ∈ monicDivisors g,
          u ≠ 1 → v ≠ 1 → Λ (u * v) = 0 := by
        intro u hu v hv hu1 hv1
        rw [mem_monicDivisors (hP.1.pow e).ne_zero] at hu
        rw [mem_monicDivisors hg_monic.ne_zero] at hv
        apply vonMangoldt_eq_zero
        rintro ⟨Q, hQ, m, hm, huv⟩
        have hP_dvd_u : P ∣ u := by
          obtain ⟨k, _, hassoc⟩ := (dvd_prime_pow hP.2.prime e).mp hu.2
          have hk0 : k ≠ 0 := by
            intro hk
            subst hk
            rw [pow_zero] at hassoc
            exact hu1 (Polynomial.eq_of_monic_of_associated hu.1 Polynomial.monic_one hassoc)
          exact (dvd_pow_self P hk0).trans hassoc.symm.dvd
        have hPQ : P = Q := by
          have hP_dvd_Qm : P ∣ Q ^ m := hP_dvd_u.trans ((dvd_mul_right u v).trans (dvd_of_eq huv))
          exact Polynomial.eq_of_monic_of_associated hP.1 hQ.1
            (hP.2.associated_of_dvd hQ.2 (hP.2.prime.dvd_of_dvd_pow hP_dvd_Qm))
        subst hPQ
        have hP_dvd_v : P ∣ v := by
          have hv_dvd_Pm : v ∣ P ^ m := (dvd_mul_left v u).trans (dvd_of_eq huv)
          obtain ⟨k, _, hassoc⟩ := (dvd_prime_pow hP.2.prime m).mp hv_dvd_Pm
          have hk0 : k ≠ 0 := by
            intro hk
            subst hk
            rw [pow_zero] at hassoc
            exact hv1 (Polynomial.eq_of_monic_of_associated hv.1 Polynomial.monic_one hassoc)
          exact (dvd_pow_self P hk0).trans hassoc.symm.dvd
        have hP_dvd_Pe : P ∣ P ^ e := dvd_pow_self P (by omega)
        exact hP.2.not_isUnit (hrel hP_dvd_Pe (hP_dvd_v.trans hv.2))
      have h1Pe : (1 : F[X]) ∈ monicDivisors (P ^ e) := by
        rw [mem_monicDivisors (hP.1.pow e).ne_zero]; exact ⟨Polynomial.monic_one, one_dvd _⟩
      have h1g : (1 : F[X]) ∈ monicDivisors g := by
        rw [mem_monicDivisors hg_monic.ne_zero]; exact ⟨Polynomial.monic_one, one_dvd _⟩
      have hsplit : ∑ u ∈ monicDivisors (P ^ e), ∑ v ∈ monicDivisors g, Λ (u * v) =
          (∑ u ∈ monicDivisors (P ^ e), Λ u) + (∑ v ∈ monicDivisors g, Λ v) := by
        rw [← Finset.add_sum_erase _ _ h1Pe]
        simp only [one_mul]
        have hinner : ∀ u ∈ (monicDivisors (P ^ e)).erase 1,
            ∑ v ∈ monicDivisors g, Λ (u * v) = Λ u := by
          intro u hu
          rw [← Finset.add_sum_erase _ _ h1g, mul_one]
          have h0 : ∑ v ∈ (monicDivisors g).erase 1, Λ (u * v) = 0 :=
            Finset.sum_eq_zero fun v hv ↦
              hzero u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv)
                (Finset.ne_of_mem_erase hu) (Finset.ne_of_mem_erase hv)
          rw [h0, add_zero]
        rw [Finset.sum_congr rfl hinner]
        have hPe_eq : ∑ u ∈ monicDivisors (P ^ e), Λ u =
            ∑ u ∈ (monicDivisors (P ^ e)).erase 1, Λ u := by
          rw [← Finset.add_sum_erase _ _ h1Pe, vonMangoldt_one, zero_add]
        rw [hPe_eq, add_comm]
      rw [hsplit, hPe_sum, ih g.natDegree (hn ▸ hdeg_lt) hg_monic rfl,
        ← Polynomial.natDegree_mul (hP.1.pow e).ne_zero hg_monic.ne_zero, hn]

/-- `∑_{d ∣ f, d monic} μ(d) = 1` if `f = 1` and `0` otherwise, for every monic `f : F[X]`. -/
theorem sum_moebius_monicDivisors {f : F[X]} (hf : f.Monic) :
    ∑ d ∈ monicDivisors f, moebius d = if f = 1 then 1 else 0 := by
  by_cases hf1 : f = 1
  · subst hf1
    simp [monicDivisors_one]
  · simp only [hf1, ↓reduceIte]
    obtain ⟨P, hP, e, he, g, hg_monic, hrel, rfl, _⟩ :=
      exists_prime_pow_mul_of_monic_ne_one hf hf1
    rw [sum_monicDivisors_mul_of_isRelPrime (hP.1.pow e) hg_monic hrel]
    have hmul : ∀ u ∈ monicDivisors (P ^ e), ∀ v ∈ monicDivisors g,
        moebius (u * v) = moebius u * moebius v := by
      intro u hu v hv
      rw [mem_monicDivisors (hP.1.pow e).ne_zero] at hu
      rw [mem_monicDivisors hg_monic.ne_zero] at hv
      exact ((hrel.of_dvd_left hu.2).of_dvd_right hv.2).moebius_mul
    have hfact : ∑ u ∈ monicDivisors (P ^ e), ∑ v ∈ monicDivisors g, moebius (u * v) =
        (∑ u ∈ monicDivisors (P ^ e), moebius u) * (∑ v ∈ monicDivisors g, moebius v) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v hv ↦ hmul u hu v hv
    rw [hfact]
    have hPe_zero : ∑ u ∈ monicDivisors (P ^ e), moebius u = 0 := by
      rw [monicDivisors_prime_pow hP e,
        Finset.sum_image (fun _ _ _ _ h ↦ pow_injOn_primes hP h)]
      obtain ⟨e', rfl⟩ := Nat.exists_eq_add_of_le' he
      rw [Finset.sum_range_succ', Finset.sum_range_succ', pow_zero, pow_one,
        moebius_one, hP.2.moebius_eq]
      have hrest : ∑ k ∈ Finset.range e', moebius (P ^ (k + 1 + 1)) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ moebius_of_not_squarefree fun hsq ↦ ?_
        have hP2 : P * P ∣ P ^ (k + 1 + 1) := by
          rw [← sq]
          exact pow_dvd_pow P (by omega)
        exact hP.2.not_isUnit (hsq P hP2)
      rw [hrest]
      ring
    rw [hPe_zero, zero_mul]

/-- Möbius inversion for the polynomial von Mangoldt function:
`Λ(f) = ∑_{a ∣ f, a monic} μ(a) deg(f / a)` for every monic `f : F[X]`. -/
theorem vonMangoldt_eq_sum_moebius_mul_natDegree {f : F[X]} (hf : f.Monic) :
    (Λ f : ℤ) = ∑ a ∈ monicDivisors f, moebius a * ((f / a).natDegree : ℤ) := by
  have h1 : ∑ a ∈ monicDivisors f, moebius a * ((f / a).natDegree : ℤ) =
      ∑ a ∈ monicDivisors f, ∑ c ∈ monicDivisors (f / a), moebius a * (Λ c : ℤ) := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [mem_monicDivisors hf.ne_zero] at ha
    have hfa : (f / a).Monic := monic_div_of_dvd hf ha.1 ha.2
    rw [← sum_vonMangoldt_monicDivisors hfa, Nat.cast_sum, Finset.mul_sum]
  rw [h1]
  have hswap : ∑ a ∈ monicDivisors f, ∑ c ∈ monicDivisors (f / a), moebius a * (Λ c : ℤ) =
      ∑ c ∈ monicDivisors f, ∑ a ∈ monicDivisors (f / c), moebius a * (Λ c : ℤ) := by
    rw [← Finset.sum_sigma (monicDivisors f) (fun a ↦ monicDivisors (f / a))
        (fun p ↦ moebius p.1 * (Λ p.2 : ℤ)),
      ← Finset.sum_sigma (monicDivisors f) (fun c ↦ monicDivisors (f / c))
        (fun p ↦ moebius p.2 * (Λ p.1 : ℤ))]
    refine Finset.sum_nbij (fun p : Σ _ : F[X], F[X] ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro ⟨a, c⟩ hp
      simp only [Finset.mem_sigma] at hp ⊢
      obtain ⟨ha, hc⟩ := hp
      rw [mem_monicDivisors hf.ne_zero] at ha
      have hfa : (f / a).Monic := monic_div_of_dvd hf ha.1 ha.2
      rw [mem_monicDivisors hfa.ne_zero] at hc
      have hac : a * c ∣ f := by
        rw [← EuclideanDomain.mul_div_cancel' ha.1.ne_zero ha.2]
        exact mul_dvd_mul_left a hc.2
      have hc_dvd_f : c ∣ f := (dvd_mul_left c a).trans hac
      have hfc : (f / c).Monic := monic_div_of_dvd hf hc.1 hc_dvd_f
      refine ⟨(mem_monicDivisors hf.ne_zero).mpr ⟨hc.1, hc_dvd_f⟩,
        (mem_monicDivisors hfc.ne_zero).mpr ⟨ha.1, ?_⟩⟩
      have hmul : c * a ∣ c * (f / c) := by
        rw [mul_comm, EuclideanDomain.mul_div_cancel' hc.1.ne_zero hc_dvd_f]
        exact hac
      exact (mul_dvd_mul_iff_left hc.1.ne_zero).mp hmul
    · intro ⟨a₁, c₁⟩ _ ⟨a₂, c₂⟩ _ hEq
      cases hEq
      rfl
    · intro ⟨c, a⟩ hp
      simp only [Finset.mem_coe, Finset.mem_sigma] at hp
      obtain ⟨hc, ha⟩ := hp
      rw [mem_monicDivisors hf.ne_zero] at hc
      have hfc : (f / c).Monic := monic_div_of_dvd hf hc.1 hc.2
      rw [mem_monicDivisors hfc.ne_zero] at ha
      have hca : c * a ∣ f := by
        rw [← EuclideanDomain.mul_div_cancel' hc.1.ne_zero hc.2]
        exact mul_dvd_mul_left c ha.2
      have ha_dvd_f : a ∣ f := (dvd_mul_left a c).trans hca
      have hfa : (f / a).Monic := monic_div_of_dvd hf ha.1 ha_dvd_f
      refine ⟨⟨a, c⟩, ?_, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_sigma]
      refine ⟨(mem_monicDivisors hf.ne_zero).mpr ⟨ha.1, ha_dvd_f⟩,
        (mem_monicDivisors hfa.ne_zero).mpr ⟨hc.1, ?_⟩⟩
      have hmul : a * c ∣ a * (f / a) := by
        rw [mul_comm, EuclideanDomain.mul_div_cancel' ha.1.ne_zero ha_dvd_f]
        exact hca
      exact (mul_dvd_mul_iff_left ha.1.ne_zero).mp hmul
  rw [hswap]
  have h2 : ∑ c ∈ monicDivisors f, ∑ a ∈ monicDivisors (f / c), moebius a * (Λ c : ℤ) =
      ∑ c ∈ monicDivisors f, if c = f then (Λ c : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    rw [mem_monicDivisors hf.ne_zero] at hc
    have hfc : (f / c).Monic := monic_div_of_dvd hf hc.1 hc.2
    rw [← Finset.sum_mul, sum_moebius_monicDivisors hfc]
    have hiff : f / c = 1 ↔ c = f := by
      constructor
      · intro h1
        have := EuclideanDomain.mul_div_cancel' hc.1.ne_zero hc.2
        rwa [h1, mul_one] at this
      · rintro rfl
        exact EuclideanDomain.div_self hc.1.ne_zero
    by_cases hcf : c = f
    · subst hcf
      simp [EuclideanDomain.div_self hc.1.ne_zero]
    · have hne : f / c ≠ 1 := mt hiff.mp hcf
      simp [hcf, hne]
  rw [h2, Finset.sum_ite_eq']
  simp [(mem_monicDivisors hf.ne_zero).mpr ⟨hf, dvd_refl f⟩]

end ArithmeticIdentities

section ExactPNT

variable {F : Type*} [Field F] [Finite F]

lemma card_monicOfDegree_toFinset (n : ℕ) :
    (monicOfDegree_finite (F := F) n).toFinset.card = Nat.card F ^ n := by
  rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, Set.ncard_def]
  exact card_monicOfDegree_eq n

/-- Convolution reindexing: summing `Φ a (f / a)` over `f ∈ ℳ_n` and `a ∈ monicDivisors f`
equals summing `Φ a b` over `k ≤ n`, `a ∈ ℳ_k`, `b ∈ ℳ_{n - k}`. -/
lemma sum_monicOfDegree_sum_monicDivisors {M : Type*} [AddCommMonoid M]
    (n : ℕ) (Φ : F[X] → F[X] → M) :
    ∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
      ∑ a ∈ monicDivisors f, Φ a (f / a) =
    ∑ k ∈ Finset.range (n + 1),
      ∑ a ∈ (monicOfDegree_finite (F := F) k).toFinset,
        ∑ b ∈ (monicOfDegree_finite (F := F) (n - k)).toFinset, Φ a b := by
  rw [← Finset.sum_sigma ((monicOfDegree_finite (F := F) n).toFinset)
      (fun f ↦ monicDivisors f) (fun p ↦ Φ p.2 (p.1 / p.2))]
  have hrhs : ∑ k ∈ Finset.range (n + 1),
      ∑ a ∈ (monicOfDegree_finite (F := F) k).toFinset,
        ∑ b ∈ (monicOfDegree_finite (F := F) (n - k)).toFinset, Φ a b =
      ∑ p ∈ (Finset.range (n + 1)).sigma (fun k ↦
        (monicOfDegree_finite (F := F) k).toFinset ×ˢ
          (monicOfDegree_finite (F := F) (n - k)).toFinset), Φ p.2.1 p.2.2 := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_product']
  rw [hrhs]
  refine Finset.sum_nbij
    (fun p : Σ _ : F[X], F[X] ↦ (⟨p.2.natDegree, (p.2, p.1 / p.2)⟩ : Σ _ : ℕ, F[X] × F[X]))
    ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro ⟨f, a⟩ hp
    simp only [Finset.mem_sigma, Set.Finite.mem_toFinset, Finset.mem_range,
      Finset.mem_product] at hp ⊢
    obtain ⟨hf, ha⟩ := hp
    rw [mem_monicDivisors hf.1.ne_zero] at ha
    have hdeg_le : a.natDegree ≤ n := hf.2 ▸ Polynomial.natDegree_le_of_dvd ha.2 hf.1.ne_zero
    refine ⟨Nat.lt_succ_of_le hdeg_le, ⟨ha.1, rfl⟩,
      ⟨monic_div_of_dvd hf.1 ha.1 ha.2, ?_⟩⟩
    rw [natDegree_div_of_dvd hf.1.ne_zero ha.1.ne_zero ha.2, hf.2]
  · intro ⟨f₁, a₁⟩ h₁ ⟨f₂, a₂⟩ h₂ hEq
    simp only [Finset.mem_coe, Finset.mem_sigma, Set.Finite.mem_toFinset] at h₁ h₂
    have ha₁ := (mem_monicDivisors h₁.1.1.ne_zero).mp h₁.2
    have ha₂ := (mem_monicDivisors h₂.1.1.ne_zero).mp h₂.2
    have hEq2 : (a₁, f₁ / a₁) = (a₂, f₂ / a₂) := by
      simpa using (Sigma.mk.inj_iff.mp hEq).2
    have ha_eq : a₁ = a₂ := congrArg Prod.fst hEq2
    have hdiv_eq : f₁ / a₁ = f₂ / a₂ := congrArg Prod.snd hEq2
    have hf_eq : f₁ = f₂ := by
      rw [← EuclideanDomain.mul_div_cancel' ha₁.1.ne_zero ha₁.2,
        ← EuclideanDomain.mul_div_cancel' ha₂.1.ne_zero ha₂.2, hdiv_eq, ha_eq]
    subst ha_eq hf_eq
    rfl
  · intro ⟨k, ⟨a, b⟩⟩ hp
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Finset.mem_product,
      Set.Finite.mem_toFinset] at hp
    obtain ⟨hk, ha, hb⟩ := hp
    have hkn : k ≤ n := Nat.lt_succ_iff.mp hk
    have hab_mem : a * b ∈ monicOfDegree F n := by
      refine ⟨ha.1.mul hb.1, ?_⟩
      rw [Polynomial.natDegree_mul ha.1.ne_zero hb.1.ne_zero, ha.2, hb.2]
      omega
    refine ⟨⟨a * b, a⟩, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_sigma, Set.Finite.mem_toFinset]
      exact ⟨hab_mem, (mem_monicDivisors hab_mem.1.ne_zero).mpr ⟨ha.1, dvd_mul_right a b⟩⟩
    · have hdiv : a * b / a = b :=
        mul_left_cancel₀ ha.1.ne_zero
          (EuclideanDomain.mul_div_cancel' ha.1.ne_zero (dvd_mul_right a b))
      refine Sigma.ext ha.2 ?_
      dsimp only
      rw [hdiv]

lemma sum_moebius_conv_monicOfDegree (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
      (∑ a ∈ (monicOfDegree_finite (F := F) k).toFinset, moebius a) *
        (Nat.card F : ℤ) ^ (n - k) =
    if n = 0 then 1 else 0 := by
  have h1 : ∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
      (if f = 1 then (1 : ℤ) else 0) =
      ∑ k ∈ Finset.range (n + 1),
        (∑ a ∈ (monicOfDegree_finite (F := F) k).toFinset, moebius a) *
          (Nat.card F : ℤ) ^ (n - k) := by
    have hstep1 : ∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
        (if f = 1 then (1 : ℤ) else 0) =
        ∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
          ∑ a ∈ monicDivisors f, moebius a := by
      refine Finset.sum_congr rfl fun f hf ↦ ?_
      rw [Set.Finite.mem_toFinset] at hf
      exact (sum_moebius_monicDivisors hf.1).symm
    rw [hstep1, sum_monicOfDegree_sum_monicDivisors n (fun a _ ↦ moebius a)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_const, nsmul_eq_mul, card_monicOfDegree_toFinset, Nat.cast_pow, mul_comm]
  rw [← h1, Finset.sum_ite_eq']
  have hmem : (1 : F[X]) ∈ (monicOfDegree_finite (F := F) n).toFinset ↔ n = 0 := by
    rw [Set.Finite.mem_toFinset]
    simp [monicOfDegree, Polynomial.monic_one, eq_comm]
  by_cases hn : n = 0
  · subst hn
    simp [monicOfDegree, Polynomial.monic_one]
  · simp [hn, mt hmem.mp hn]

/-- Exact Möbius cancellation over `ℳ_n`:
`∑_{f ∈ ℳ_n} μ(f) = 1` for `n = 0`, `-|F|` for `n = 1`, and `0` for `n ≥ 2`. -/
theorem sum_moebius_monicOfDegree (n : ℕ) :
    ∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset, moebius f =
      if n = 0 then 1 else if n = 1 then -(Nat.card F : ℤ) else 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hconv := sum_moebius_conv_monicOfDegree (F := F) n
    match n with
    | 0 =>
      simpa using hconv
    | 1 =>
      rw [Finset.sum_range_succ, Finset.sum_range_one] at hconv
      have h0 : ∑ f ∈ (monicOfDegree_finite (F := F) 0).toFinset, moebius f = 1 := by
        simpa using ih 0 (by omega)
      simp only [Nat.sub_zero, pow_one, Nat.sub_self, pow_zero, mul_one, h0, one_mul,
        one_ne_zero, ↓reduceIte] at hconv ⊢
      linarith
    | m + 2 =>
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one] at hconv
      have hinit : ∑ k ∈ Finset.range (m + 2),
          (∑ a ∈ (monicOfDegree_finite (F := F) k).toFinset, moebius a) *
            (Nat.card F : ℤ) ^ (m + 2 - k) = 0 := by
        have hterm : ∀ k ∈ Finset.range (m + 2),
            (∑ a ∈ (monicOfDegree_finite (F := F) k).toFinset, moebius a) *
              (Nat.card F : ℤ) ^ (m + 2 - k) =
            (if k = 0 then (Nat.card F : ℤ) ^ (m + 2)
             else if k = 1 then -((Nat.card F : ℤ) ^ (m + 2)) else 0) := by
          intro k hk
          rw [Finset.mem_range] at hk
          rw [ih k (by omega)]
          split_ifs with h0 h1
          · subst h0; simp
          · subst h1
            have hexp : m + 2 - 1 = m + 1 := by omega
            rw [hexp, neg_mul, ← pow_succ']
          · simp
        rw [Finset.sum_congr rfl hterm]
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        have hrest : ∑ k ∈ Finset.range m,
            (if k + 1 + 1 = 0 then (Nat.card F : ℤ) ^ (m + 2)
             else if k + 1 + 1 = 1 then -((Nat.card F : ℤ) ^ (m + 2)) else 0) = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by simp
        rw [hrest]
        simp
      rw [hinit, zero_add] at hconv
      simpa using hconv

/-- Exact polynomial Prime Number Theorem:
`∑_{f ∈ ℳ_n} Λ(f) = |F| ^ n` for every `n ≥ 1`. -/
theorem sum_vonMangoldt_monicOfDegree (n : ℕ) (hn : 1 ≤ n) :
    ∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset, (Λ f : ℤ) = (Nat.card F : ℤ) ^ n := by
  have h1 : ∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset, (Λ f : ℤ) =
      ∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
        ∑ a ∈ monicDivisors f, moebius a * ((f / a).natDegree : ℤ) := by
    refine Finset.sum_congr rfl fun f hf ↦ ?_
    rw [Set.Finite.mem_toFinset] at hf
    exact vonMangoldt_eq_sum_moebius_mul_natDegree hf.1
  rw [h1, sum_monicOfDegree_sum_monicDivisors n (fun a b ↦ moebius a * (b.natDegree : ℤ))]
  have h2 : ∑ k ∈ Finset.range (n + 1),
      ∑ a ∈ (monicOfDegree_finite (F := F) k).toFinset,
        ∑ b ∈ (monicOfDegree_finite (F := F) (n - k)).toFinset,
          moebius a * (b.natDegree : ℤ) =
      ∑ k ∈ Finset.range (n + 1),
        (∑ a ∈ (monicOfDegree_finite (F := F) k).toFinset, moebius a) *
          (((n - k : ℕ) : ℤ) * (Nat.card F : ℤ) ^ (n - k)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hb : ∀ b ∈ (monicOfDegree_finite (F := F) (n - k)).toFinset,
        moebius a * (b.natDegree : ℤ) = moebius a * ((n - k : ℕ) : ℤ) := by
      intro b hb
      rw [Set.Finite.mem_toFinset] at hb
      rw [hb.2]
    rw [Finset.sum_congr rfl hb, Finset.sum_const, nsmul_eq_mul, card_monicOfDegree_toFinset,
      Nat.cast_pow]
    ring
  rw [h2]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have hrest : ∑ k ∈ Finset.range m,
      (∑ a ∈ (monicOfDegree_finite (F := F) (k + 1 + 1)).toFinset, moebius a) *
        (((m + 1 - (k + 1 + 1) : ℕ) : ℤ) * (Nat.card F : ℤ) ^ (m + 1 - (k + 1 + 1))) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [sum_moebius_monicOfDegree]
    simp
  rw [hrest, zero_add, sum_moebius_monicOfDegree 1, sum_moebius_monicOfDegree 0]
  simp only [Nat.sub_zero, one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, one_mul]
  have hpow : (Nat.card F : ℤ) ^ (m + 1) = (Nat.card F : ℤ) * (Nat.card F : ℤ) ^ m := pow_succ' _ _
  rw [hpow]
  push_cast
  ring

end ExactPNT

/-! ## §2. Symmetric Vaughan decomposition at cutoff `L` -/

section SymmetricVaughan

variable {F : Type*} [Field F]

/-- Low-divisor part `Λ_{≤ L}(f) = ∑_{a ∣ f, deg a ≤ L} μ(a) deg(f / a)` of `Λ(f)`. -/
noncomputable def vonMangoldtLe (L : ℕ) (f : F[X]) : ℤ :=
  ∑ a ∈ (monicDivisors f).filter (fun a ↦ a.natDegree ≤ L),
    moebius a * ((f / a).natDegree : ℤ)

/-- High-divisor part `Λ_{> L}(f) = ∑_{a ∣ f, deg a > L} μ(a) deg(f / a)` of `Λ(f)`. -/
noncomputable def vonMangoldtGt (L : ℕ) (f : F[X]) : ℤ :=
  ∑ a ∈ (monicDivisors f).filter (fun a ↦ L < a.natDegree),
    moebius a * ((f / a).natDegree : ℤ)

/-- For every monic `f : F[X]` and cutoff `L`, `Λ_{≤ L}(f) + Λ_{> L}(f) = Λ(f)`. -/
theorem vonMangoldtLe_add_gt {f : F[X]} (hf : f.Monic) (L : ℕ) :
    vonMangoldtLe L f + vonMangoldtGt L f = (Λ f : ℤ) := by
  rw [vonMangoldtLe, vonMangoldtGt, vonMangoldt_eq_sum_moebius_mul_natDegree hf]
  have hfilt : (monicDivisors f).filter (fun a ↦ L < a.natDegree) =
      (monicDivisors f).filter (fun a ↦ ¬ a.natDegree ≤ L) := by
    ext a
    simp [not_le]
  rw [hfilt, Finset.sum_filter_add_sum_filter_not]

lemma add_mem_monicOfDegree_aux {n : ℕ} {f h : F[X]} (hf : f ∈ monicOfDegree F n)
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

variable [Finite F]

/-- **4-Term Symmetric Vaughan Identity**: for any `n L : ℕ` and `h : F[X]` with `h.degree < n`,
`∑ Λ(f) Λ(f + h) = T₁ + T₂ - T₃ + T₄`. -/
theorem symmetric_vaughan_identity (n L : ℕ) {h : F[X]} (hh : h.degree < n) :
    ∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset, (Λ f : ℤ) * (Λ (f + h) : ℤ) =
      (∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
        vonMangoldtLe L f * (Λ (f + h) : ℤ)) +
      (∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
        (Λ f : ℤ) * vonMangoldtLe L (f + h)) -
      (∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
        vonMangoldtLe L f * vonMangoldtLe L (f + h)) +
      (∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
        vonMangoldtGt L f * vonMangoldtGt L (f + h)) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f hf ↦ ?_
  rw [Set.Finite.mem_toFinset] at hf
  have hfh : f + h ∈ monicOfDegree F n := add_mem_monicOfDegree_aux hf hh
  have h1 := (vonMangoldtLe_add_gt hf.1 L).symm
  have h2 := (vonMangoldtLe_add_gt hfh.1 L).symm
  rw [h1, h2]
  ring

/-- Region 4A of `T₄`: pairs `(a, c)` with `L < deg a`, `L < deg c`, and `deg a + deg c ≤ n`. -/
noncomputable def region4ATerm (L n : ℕ) (h : F[X]) : ℤ :=
  ∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
    ∑ a ∈ (monicDivisors f).filter (fun a ↦ L < a.natDegree),
      ∑ c ∈ (monicDivisors (f + h)).filter
          (fun c ↦ L < c.natDegree ∧ a.natDegree + c.natDegree ≤ n),
        moebius a * ((f / a).natDegree : ℤ) * (moebius c * (((f + h) / c).natDegree : ℤ))

/-- Region 4B of `T₄`: pairs `(a, c)` with `L < deg a`, `L < deg c`, and `n < deg a + deg c`. -/
noncomputable def region4BTerm (L n : ℕ) (h : F[X]) : ℤ :=
  ∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
    ∑ a ∈ (monicDivisors f).filter (fun a ↦ L < a.natDegree),
      ∑ c ∈ (monicDivisors (f + h)).filter
          (fun c ↦ L < c.natDegree ∧ n < a.natDegree + c.natDegree),
        moebius a * ((f / a).natDegree : ℤ) * (moebius c * (((f + h) / c).natDegree : ℤ))

/-- Splitting `T₄ = region4ATerm + region4BTerm`. -/
theorem T4_eq_region4A_add_region4B (n L : ℕ) (h : F[X]) :
    ∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
      vonMangoldtGt L f * vonMangoldtGt L (f + h) =
    region4ATerm (F := F) L n h + region4BTerm (F := F) L n h := by
  rw [region4ATerm, region4BTerm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [vonMangoldtGt, vonMangoldtGt, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  have hA : (monicDivisors (f + h)).filter
      (fun c ↦ L < c.natDegree ∧ a.natDegree + c.natDegree ≤ n) =
      ((monicDivisors (f + h)).filter (fun c ↦ L < c.natDegree)).filter
        (fun c ↦ a.natDegree + c.natDegree ≤ n) := by
    ext c; simp [and_assoc]
  have hB : (monicDivisors (f + h)).filter
      (fun c ↦ L < c.natDegree ∧ n < a.natDegree + c.natDegree) =
      ((monicDivisors (f + h)).filter (fun c ↦ L < c.natDegree)).filter
        (fun c ↦ ¬ a.natDegree + c.natDegree ≤ n) := by
    ext c; simp [not_le, and_assoc]
  rw [hA, hB, Finset.sum_filter_add_sum_filter_not]

end SymmetricVaughan

/-! ## §3. Polynomial Euler totient and exact CRT counting -/

section TotientAndCRT

variable {F : Type*} [Field F] [Finite F]

/-- Euler's polynomial totient `φ(a) = |(F[X] / (a))ˣ|`. -/
noncomputable def polyTotient (a : F[X]) : ℕ :=
  Nat.card (F[X] ⧸ Ideal.span {a})ˣ

lemma finite_quotient_span {a : F[X]} (ha : a ≠ 0) :
    Finite (F[X] ⧸ Ideal.span {a}) :=
  have : FiniteDimensional F (F[X] ⧸ Ideal.span {a}) := (AdjoinRoot.powerBasis ha).finite
  Module.finite_of_finite F

lemma polyTotient_pos {a : F[X]} (ha : a ≠ 0) : 0 < polyTotient a := by
  have : Finite (F[X] ⧸ Ideal.span {a}) := finite_quotient_span ha
  exact Nat.card_pos

omit [Finite F] in
lemma polyTotient_one : polyTotient (1 : F[X]) = 1 := by
  unfold polyTotient
  have htop : Ideal.span {(1 : F[X])} = ⊤ := Ideal.span_singleton_one
  rw [htop]
  have : Subsingleton (F[X] ⧸ (⊤ : Ideal F[X])) := Ideal.Quotient.subsingleton_iff.mpr rfl
  exact Nat.card_unique

lemma polyTotient_prime {P : F[X]} (hP : P ∈ primes F) :
    polyTotient P = Nat.card F ^ P.natDegree - 1 := by
  unfold polyTotient
  have : (Ideal.span {P}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hP.2
  have : Finite (F[X] ⧸ Ideal.span {P}) := finite_quotient_span hP.1.ne_zero
  let : Field (F[X] ⧸ Ideal.span {P}) := Ideal.Quotient.field (Ideal.span {P})
  let : Fintype (F[X] ⧸ Ideal.span {P}) := Fintype.ofFinite (F[X] ⧸ Ideal.span {P})
  have hcard_units : Nat.card (F[X] ⧸ Ideal.span {P})ˣ =
      Nat.card (F[X] ⧸ Ideal.span {P}) - 1 := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_units]
  rw [hcard_units]
  have hq : Nat.card (F[X] ⧸ Ideal.span {P}) = (Ideal.span {P}).cardQuot := rfl
  rw [hq, cardQuot_span_eq_pow_natDegree hP.1.ne_zero]

omit [Finite F] in
lemma polyTotient_mul_of_isCoprime {a b : F[X]} (hab : IsCoprime a b) :
    polyTotient (a * b) = polyTotient a * polyTotient b := by
  unfold polyTotient
  have hcop : IsCoprime (Ideal.span {a}) (Ideal.span {b}) := by
    rw [Ideal.isCoprime_iff_exists]
    obtain ⟨s, t, hst⟩ := hab
    exact ⟨s * a, Ideal.mem_span_singleton.mpr (dvd_mul_left a s),
      t * b, Ideal.mem_span_singleton.mpr (dvd_mul_left b t), hst⟩
  have hspan : Ideal.span {a * b} = Ideal.span {a} ⊓ Ideal.span {b} := by
    rw [← Ideal.span_singleton_mul_span_singleton, Ideal.mul_eq_inf_of_isCoprime hcop]
  rw [hspan]
  let e1 : (F[X] ⧸ (Ideal.span {a} ⊓ Ideal.span {b})) ≃+*
      (F[X] ⧸ Ideal.span {a}) × (F[X] ⧸ Ideal.span {b}) :=
    Ideal.quotientInfEquivQuotientProd (Ideal.span {a}) (Ideal.span {b}) hcop
  let e : (F[X] ⧸ (Ideal.span {a} ⊓ Ideal.span {b}))ˣ ≃*
      (F[X] ⧸ Ideal.span {a})ˣ × (F[X] ⧸ Ideal.span {b})ˣ :=
    (Units.mapEquiv e1.toMulEquiv).trans MulEquiv.prodUnits
  rw [Nat.card_congr e.toEquiv, Nat.card_prod]

lemma polyTotient_prod_primes (s : Finset (primes F)) :
    polyTotient (∏ P ∈ s, (P : F[X])) =
      ∏ P ∈ s, (Nat.card F ^ (P : F[X]).natDegree - 1) := by
  induction s using Finset.induction_on with
  | empty => simp [polyTotient_one]
  | insert Q s hQ ih =>
    have hrel : IsRelPrime (Q : F[X]) (∏ P ∈ s, (P : F[X])) := by
      refine Q.2.2.isRelPrime_iff_not_dvd.mpr fun hdvd ↦ hQ ?_
      obtain ⟨P, hPs, hQP⟩ := Q.2.2.prime.exists_mem_finset_dvd hdvd
      have hEq : (Q : F[X]) = P :=
        Polynomial.eq_of_monic_of_associated Q.2.1 P.2.1 (Q.2.2.associated_of_dvd P.2.2 hQP)
      rwa [Subtype.ext hEq]
    rw [Finset.prod_insert hQ, Finset.prod_insert hQ,
      polyTotient_mul_of_isCoprime (isCoprime_iff_isRelPrime_poly.mpr hrel),
      polyTotient_prime Q.2, ih]

/-- **Exact CRT counting lemma**: for monic `a, c : F[X]` with `a.natDegree + c.natDegree ≤ n`
and any `h : F[X]`, the number of `f ∈ ℳ_n` with `a ∣ f` and `c ∣ (f + h)` is
`|F| ^ (n - deg a - deg c + deg(gcd(a, c)))` if `gcd(a, c) ∣ h` and `0` otherwise. -/
theorem card_monic_dvd_and_add_dvd {n : ℕ} {a c h : F[X]}
    (ha : a.Monic) (hc : c.Monic) (hdeg : a.natDegree + c.natDegree ≤ n) :
    Set.ncard {f ∈ monicOfDegree F n | a ∣ f ∧ c ∣ (f + h)} =
      if EuclideanDomain.gcd a c ∣ h then
        Nat.card F ^ (n - a.natDegree - c.natDegree + (EuclideanDomain.gcd a c).natDegree)
      else 0 := by
  set g₀ := EuclideanDomain.gcd a c
  set g := normalize g₀
  have hg₀_ne : g₀ ≠ 0 := fun h0 ↦
    ha.ne_zero (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left a c))
  have hg_monic : g.Monic := Polynomial.monic_normalize hg₀_ne
  have hg_assoc : Associated g g₀ := normalize_associated g₀
  have hg_dvd_a : g ∣ a := hg_assoc.dvd.trans (EuclideanDomain.gcd_dvd_left a c)
  have hg_dvd_c : g ∣ c := hg_assoc.dvd.trans (EuclideanDomain.gcd_dvd_right a c)
  have hg_natDeg : g.natDegree = g₀.natDegree :=
    le_antisymm (Polynomial.natDegree_le_of_dvd hg_assoc.dvd hg₀_ne)
      (Polynomial.natDegree_le_of_dvd hg_assoc.symm.dvd hg_monic.ne_zero)
  by_cases hgh : g₀ ∣ h
  · simp only [hgh, ↓reduceIte]
    have hg_dvd_h : g ∣ h := hg_assoc.dvd.trans hgh
    set a' := a / g
    set c' := c / g
    set h' := h / g
    have ha'_monic : a'.Monic := monic_div_of_dvd ha hg_monic hg_dvd_a
    have hc'_monic : c'.Monic := monic_div_of_dvd hc hg_monic hg_dvd_c
    have ha_eq : g * a' = a := EuclideanDomain.mul_div_cancel' hg_monic.ne_zero hg_dvd_a
    have hc_eq : g * c' = c := EuclideanDomain.mul_div_cancel' hg_monic.ne_zero hg_dvd_c
    have hh_eq : g * h' = h := EuclideanDomain.mul_div_cancel' hg_monic.ne_zero hg_dvd_h
    have hcop : IsCoprime a' c' :=
      isCoprime_iff_isRelPrime_poly.mpr (isRelPrime_div_gcd hc.ne_zero)
    obtain ⟨s, t, hst⟩ := hcop
    set m := a * c'
    have hm_monic : m.Monic := ha.mul hc'_monic
    have hm_deg : m.natDegree = a.natDegree + c.natDegree - g₀.natDegree := by
      rw [Polynomial.natDegree_mul ha.ne_zero hc'_monic.ne_zero,
        natDegree_div_of_dvd hc.ne_zero hg_monic.ne_zero hg_dvd_c, hg_natDeg]
      have hgc_le : g₀.natDegree ≤ c.natDegree :=
        Polynomial.natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_right a c) hc.ne_zero
      omega
    have hm_le_n : m.natDegree ≤ n := by omega
    have hexp_eq : n - m.natDegree = n - a.natDegree - c.natDegree + g₀.natDegree := by
      have hgc_le : g₀.natDegree ≤ c.natDegree :=
        Polynomial.natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_right a c) hc.ne_zero
      omega
    set u₀ := (- (s * h')) %ₘ c'
    set r := a * u₀
    have hr_deg_lt : r.degree < m.degree := by
      by_cases hu₀ : u₀ = 0
      · rw [show r = 0 by simp [r, hu₀], Polynomial.degree_zero,
          Polynomial.degree_eq_natDegree hm_monic.ne_zero]
        exact WithBot.bot_lt_coe _
      · have hmod : u₀.degree < c'.degree := Polynomial.degree_modByMonic_lt _ hc'_monic
        rw [Polynomial.degree_mul, Polynomial.degree_mul]
        rw [Polynomial.degree_eq_natDegree ha.ne_zero]
        exact WithBot.add_lt_add_left WithBot.coe_ne_bot hmod
    have hr_lt_n : r.degree < (n : WithBot ℕ) :=
      hr_deg_lt.trans_le (by
        rw [Polynomial.degree_eq_natDegree hm_monic.ne_zero]
        exact_mod_cast hm_le_n)
    have hset_eq : {f ∈ monicOfDegree F n | a ∣ f ∧ c ∣ (f + h)} =
        (fun q ↦ r + m * q) '' monicOfDegree F (n - m.natDegree) := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ⟨hfM, haf, hcfh⟩
        obtain ⟨u, rfl⟩ := haf
        have hc'_dvd : c' ∣ a' * u + h' := by
          have h1 : g * c' ∣ g * (a' * u + h') := by
            rw [hc_eq, mul_add, ← mul_assoc, ha_eq, hh_eq]
            exact hcfh
          exact (mul_dvd_mul_iff_left hg_monic.ne_zero).mp h1
        have hc'_dvd_u : c' ∣ u - u₀ := by
          have h1 : c' ∣ s * (a' * u + h') := dvd_mul_of_dvd_right hc'_dvd s
          have h2 : s * (a' * u + h') = (1 - t * c') * u + s * h' := by
            linear_combination u * hst
          have h3 : c' ∣ u + s * h' := by
            have : u + s * h' = s * (a' * u + h') + c' * (t * u) := by
              rw [h2]; ring
            rw [this]
            exact dvd_add h1 (dvd_mul_right c' _)
          have hmod_eq : u₀ + c' * ((-(s * h')) /ₘ c') = -(s * h') :=
            Polynomial.modByMonic_add_div (-(s * h')) c'
          have h4 : u - u₀ = (u + s * h') + c' * ((-(s * h')) /ₘ c') := by
            linear_combination -hmod_eq
          rw [h4]
          exact dvd_add h3 (dvd_mul_right c' _)
        obtain ⟨q, hq⟩ := hc'_dvd_u
        have hfeq : a * u = r + m * q := by
          have hu : u = u₀ + c' * q := eq_add_of_sub_eq' hq
          rw [hu, mul_add, ← mul_assoc]
        have hmq_eq : m * q = a * u - r := by
          rw [hfeq]; ring
        have hmq_monic : (m * q).Monic := by
          rw [hmq_eq, sub_eq_add_neg]
          have hneg : (-r).degree < (a * u).degree := by
            rw [Polynomial.degree_neg, Polynomial.degree_eq_natDegree hfM.1.ne_zero, hfM.2]
            exact hr_lt_n
          exact hfM.1.add_of_left hneg
        have hmq_deg : (m * q).natDegree = n := by
          rw [hmq_eq, sub_eq_add_neg]
          have hneg : (-r).degree < (a * u).degree := by
            rw [Polynomial.degree_neg, Polynomial.degree_eq_natDegree hfM.1.ne_zero, hfM.2]
            exact hr_lt_n
          have hdeg_add : (a * u + -r).degree = (n : WithBot ℕ) := by
            rw [Polynomial.degree_add_eq_left_of_degree_lt hneg,
              Polynomial.degree_eq_natDegree hfM.1.ne_zero, hfM.2]
          exact Polynomial.natDegree_eq_of_degree_eq_some hdeg_add
        have hq_ne : q ≠ 0 := by
          intro hq0
          rw [hq0, mul_zero] at hmq_monic
          exact hmq_monic.ne_zero rfl
        have hq_monic : q.Monic := by
          have hlc := Polynomial.leadingCoeff_mul m q
          rw [hm_monic.leadingCoeff, one_mul, hmq_monic.leadingCoeff] at hlc
          exact hlc.symm
        have hq_deg : q.natDegree = n - m.natDegree := by
          have := Polynomial.natDegree_mul hm_monic.ne_zero hq_ne
          omega
        exact ⟨q, ⟨hq_monic, hq_deg⟩, hfeq.symm⟩
      · rintro ⟨q, hqM, rfl⟩
        have hmq_monic : (m * q).Monic := hm_monic.mul hqM.1
        have hmq_deg : (m * q).natDegree = n := by
          rw [Polynomial.natDegree_mul hm_monic.ne_zero hqM.1.ne_zero, hqM.2]
          omega
        have hr_lt_mq : r.degree < (m * q).degree := by
          rw [Polynomial.degree_eq_natDegree hmq_monic.ne_zero, hmq_deg]
          exact hr_lt_n
        have hrf_monic : (r + m * q).Monic := by
          rw [add_comm]
          exact hmq_monic.add_of_left hr_lt_mq
        have hrf_deg : (r + m * q).natDegree = n := by
          have hdeg_add : (r + m * q).degree = (n : WithBot ℕ) := by
            rw [add_comm, Polynomial.degree_add_eq_left_of_degree_lt hr_lt_mq,
              Polynomial.degree_eq_natDegree hmq_monic.ne_zero, hmq_deg]
          exact Polynomial.natDegree_eq_of_degree_eq_some hdeg_add
        refine ⟨⟨hrf_monic, hrf_deg⟩, ?_, ?_⟩
        · exact ⟨u₀ + c' * q, by simp [r, m, mul_add, mul_assoc]⟩
        · have hmod_eq : u₀ + c' * ((-(s * h')) /ₘ c') = -(s * h') :=
            Polynomial.modByMonic_add_div (-(s * h')) c'
          have ha'u0 : c' ∣ a' * u₀ + h' := by
            have : a' * u₀ + h' = c' * (t * h' - a' * ((-(s * h')) /ₘ c')) := by
              linear_combination a' * hmod_eq - h' * hst
            exact ⟨t * h' - a' * ((-(s * h')) /ₘ c'), this⟩
          have hc'_dvd : c' ∣ a' * (u₀ + c' * q) + h' := by
            have : a' * (u₀ + c' * q) + h' = (a' * u₀ + h') + c' * (a' * q) := by ring
            rw [this]
            exact dvd_add ha'u0 (dvd_mul_right c' _)
          have h1 : g * c' ∣ g * (a' * (u₀ + c' * q) + h') := mul_dvd_mul_left g hc'_dvd
          rw [hc_eq] at h1
          have h2 : g * (a' * (u₀ + c' * q) + h') = r + m * q + h := by
            calc g * (a' * (u₀ + c' * q) + h')
                = (g * a') * (u₀ + c' * q) + g * h' := by ring
              _ = a * (u₀ + c' * q) + h := by rw [ha_eq, hh_eq]
              _ = r + m * q + h := by simp [r, m, mul_add, mul_assoc]
          rwa [h2] at h1
    rw [hset_eq, Set.ncard_image_of_injective]
    · rw [← (monicOfDegree_finite (F := F) (n - m.natDegree)).coe_toFinset,
        Set.ncard_coe_finset, card_monicOfDegree_toFinset, hexp_eq]
    · intro q₁ q₂ hEq
      exact mul_left_cancel₀ hm_monic.ne_zero (add_left_cancel hEq)
  · simp only [hgh, ↓reduceIte]
    have hempty : {f ∈ monicOfDegree F n | a ∣ f ∧ c ∣ (f + h)} = ∅ := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ haf hcfh
      have h1 : g₀ ∣ f := (EuclideanDomain.gcd_dvd_left a c).trans haf
      have h2 : g₀ ∣ f + h := (EuclideanDomain.gcd_dvd_right a c).trans hcfh
      have h3 : g₀ ∣ h := by
        have := dvd_sub h2 h1
        simpa using this
      exact hgh h3
    rw [hempty, Set.ncard_empty]

/-- Exact CRT formula for `T₃` when `2 * L ≤ n` and `h.degree < n`. -/
theorem T3_eq_crt_sum {n L : ℕ} {h : F[X]} (hL : 2 * L ≤ n) (hh : h.degree < n) :
    ∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
      vonMangoldtLe L f * vonMangoldtLe L (f + h) =
    ∑ da ∈ Finset.range (L + 1), ∑ dc ∈ Finset.range (L + 1),
      ∑ a ∈ (monicOfDegree_finite (F := F) da).toFinset,
      ∑ c ∈ (monicOfDegree_finite (F := F) dc).toFinset,
        if EuclideanDomain.gcd a c ∣ h then
          moebius a * moebius c * ((n - da : ℕ) : ℤ) * ((n - dc : ℕ) : ℤ) *
            (Nat.card F : ℤ) ^ (n - da - dc + (EuclideanDomain.gcd a c).natDegree)
        else 0 := by
  set finM := (monicOfDegree_finite (F := F) n).toFinset
  have h1 : ∑ f ∈ finM, vonMangoldtLe L f * vonMangoldtLe L (f + h) =
      ∑ f ∈ finM,
        ∑ da ∈ Finset.range (L + 1), ∑ dc ∈ Finset.range (L + 1),
          ∑ a ∈ (monicOfDegree_finite (F := F) da).toFinset,
          ∑ c ∈ (monicOfDegree_finite (F := F) dc).toFinset,
            if a ∣ f ∧ c ∣ (f + h) then
              moebius a * moebius c * ((n - da : ℕ) : ℤ) * ((n - dc : ℕ) : ℤ)
            else 0 := by
    refine Finset.sum_congr rfl fun f hf ↦ ?_
    have hfM : f ∈ monicOfDegree F n := (monicOfDegree_finite n).mem_toFinset.mp hf
    have hfhM : f + h ∈ monicOfDegree F n := add_mem_monicOfDegree_aux hfM hh
    have hle_eq : ∀ g ∈ monicOfDegree F n,
        vonMangoldtLe L g =
          ∑ d ∈ Finset.range (L + 1),
            ∑ a ∈ (monicOfDegree_finite (F := F) d).toFinset,
              if a ∣ g then moebius a * ((n - d : ℕ) : ℤ) else 0 := by
      intro g hg
      rw [vonMangoldtLe]
      have hfilt_eq : ∑ d ∈ Finset.range (L + 1),
          ∑ a ∈ (monicOfDegree_finite (F := F) d).toFinset,
            (if a ∣ g then moebius a * ((n - d : ℕ) : ℤ) else 0) =
          ∑ d ∈ Finset.range (L + 1),
            ∑ a ∈ ((monicDivisors g).filter (fun a ↦ a.natDegree ≤ L)).filter
              (fun a ↦ a.natDegree = d),
              moebius a * ((g / a).natDegree : ℤ) := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        rw [Finset.mem_range] at hd
        rw [← Finset.sum_filter (s := (monicOfDegree_finite (F := F) d).toFinset)
          (p := fun a ↦ a ∣ g)]
        refine Finset.sum_congr ?_ fun a ha ↦ ?_
        · ext a
          simp only [Finset.mem_filter, Set.Finite.mem_toFinset, monicOfDegree,
            mem_monicDivisors hg.1.ne_zero]
          constructor
          · rintro ⟨⟨haM, had⟩, hadvd⟩
            exact ⟨⟨⟨haM, hadvd⟩, by omega⟩, had⟩
          · rintro ⟨⟨⟨haM, hadvd⟩, _⟩, had⟩
            exact ⟨⟨haM, had⟩, hadvd⟩
        · rw [Finset.mem_filter, Finset.mem_filter, mem_monicDivisors hg.1.ne_zero] at ha
          rw [natDegree_div_of_dvd hg.1.ne_zero ha.1.1.1.ne_zero ha.1.1.2, hg.2, ha.2]
      rw [hfilt_eq]
      exact (Finset.sum_fiberwise_of_maps_to (g := Polynomial.natDegree)
        (fun a ha ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp ha).2)) _).symm
    rw [hle_eq f hfM, hle_eq (f + h) hfhM]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun da _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun dc _ ↦ ?_
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    by_cases haf : a ∣ f <;> by_cases hcf : c ∣ f + h
    · simp only [haf, hcf, and_self, ↓reduceIte]; ring
    · simp [haf, hcf]
    · simp [haf, hcf]
    · simp [haf, hcf]
  rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun da hda ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun dc hdc ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  rw [Finset.mem_range] at hda hdc
  rw [Set.Finite.mem_toFinset] at ha hc
  have hsum_f : ∑ f ∈ finM,
      (if a ∣ f ∧ c ∣ (f + h) then
        moebius a * moebius c * ((n - da : ℕ) : ℤ) * ((n - dc : ℕ) : ℤ)
      else 0) =
      moebius a * moebius c * ((n - da : ℕ) : ℤ) * ((n - dc : ℕ) : ℤ) *
        (Set.ncard {f ∈ monicOfDegree F n | a ∣ f ∧ c ∣ (f + h)} : ℤ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    have hcoe : (↑(finM.filter fun f ↦ a ∣ f ∧ c ∣ (f + h)) : Set F[X]) =
        {f ∈ monicOfDegree F n | a ∣ f ∧ c ∣ (f + h)} := by
      ext f
      simp [finM]
    rw [← hcoe, Set.ncard_coe_finset]
  have hdeg_le : a.natDegree + c.natDegree ≤ n := by
    have := ha.2; have := hc.2; omega
  rw [hsum_f, card_monic_dvd_and_add_dvd ha.1 hc.1 hdeg_le, ha.2, hc.2]
  split_ifs <;> simp

/-- Exact CRT formula for Region 4A (`L < deg a`, `L < deg c`, `deg a + deg c ≤ n`)
when `h.degree < n`. -/
theorem region4A_eq_crt_sum {n L : ℕ} {h : F[X]} (hh : h.degree < n) :
    region4ATerm (F := F) L n h =
    ∑ da ∈ Finset.Ioc L n, ∑ dc ∈ Finset.Ioc L (n - da),
      ∑ a ∈ (monicOfDegree_finite (F := F) da).toFinset,
      ∑ c ∈ (monicOfDegree_finite (F := F) dc).toFinset,
        if EuclideanDomain.gcd a c ∣ h then
          moebius a * moebius c * ((n - da : ℕ) : ℤ) * ((n - dc : ℕ) : ℤ) *
            (Nat.card F : ℤ) ^ (n - da - dc + (EuclideanDomain.gcd a c).natDegree)
        else 0 := by
  set finM := (monicOfDegree_finite (F := F) n).toFinset
  have h1 : region4ATerm (F := F) L n h =
      ∑ f ∈ finM,
        ∑ da ∈ Finset.Ioc L n, ∑ dc ∈ Finset.Ioc L (n - da),
          ∑ a ∈ (monicOfDegree_finite (F := F) da).toFinset,
          ∑ c ∈ (monicOfDegree_finite (F := F) dc).toFinset,
            if a ∣ f ∧ c ∣ (f + h) then
              moebius a * moebius c * ((n - da : ℕ) : ℤ) * ((n - dc : ℕ) : ℤ)
            else 0 := by
    rw [region4ATerm]
    refine Finset.sum_congr rfl fun f hf ↦ ?_
    have hfM : f ∈ monicOfDegree F n := (monicOfDegree_finite n).mem_toFinset.mp hf
    have hfhM : f + h ∈ monicOfDegree F n := add_mem_monicOfDegree_aux hfM hh
    have hfib_a : ∑ a ∈ (monicDivisors f).filter (fun a ↦ L < a.natDegree),
        ∑ c ∈ (monicDivisors (f + h)).filter
            (fun c ↦ L < c.natDegree ∧ a.natDegree + c.natDegree ≤ n),
          moebius a * ((f / a).natDegree : ℤ) * (moebius c * (((f + h) / c).natDegree : ℤ)) =
        ∑ da ∈ Finset.Ioc L n,
          ∑ a ∈ ((monicDivisors f).filter (fun a ↦ L < a.natDegree)).filter
            (fun a ↦ a.natDegree = da),
            ∑ c ∈ (monicDivisors (f + h)).filter
                (fun c ↦ L < c.natDegree ∧ a.natDegree + c.natDegree ≤ n),
              moebius a * ((f / a).natDegree : ℤ) * (moebius c * (((f + h) / c).natDegree : ℤ)) :=
      (Finset.sum_fiberwise_of_maps_to (g := Polynomial.natDegree) (fun a ha ↦ by
        rw [Finset.mem_filter, mem_monicDivisors hfM.1.ne_zero] at ha
        exact Finset.mem_Ioc.mpr ⟨ha.2, hfM.2 ▸ Polynomial.natDegree_le_of_dvd ha.1.2 hfM.1.ne_zero⟩)
        _).symm
    rw [hfib_a]
    refine Finset.sum_congr rfl fun da hda ↦ ?_
    rw [Finset.mem_Ioc] at hda
    have ha_set : ((monicDivisors f).filter (fun a ↦ L < a.natDegree)).filter
        (fun a ↦ a.natDegree = da) =
        (monicOfDegree_finite (F := F) da).toFinset.filter (fun a ↦ a ∣ f) := by
      ext a
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, monicOfDegree,
        mem_monicDivisors hfM.1.ne_zero]
      constructor
      · rintro ⟨⟨⟨haM, hadvd⟩, _⟩, had⟩; exact ⟨⟨haM, had⟩, hadvd⟩
      · rintro ⟨⟨haM, had⟩, hadvd⟩; exact ⟨⟨⟨haM, hadvd⟩, by omega⟩, had⟩
    rw [ha_set, Finset.sum_filter]
    have hinner : ∀ a ∈ (monicOfDegree_finite (F := F) da).toFinset,
        (if a ∣ f then
          ∑ c ∈ (monicDivisors (f + h)).filter
              (fun c ↦ L < c.natDegree ∧ a.natDegree + c.natDegree ≤ n),
            moebius a * ((f / a).natDegree : ℤ) * (moebius c * (((f + h) / c).natDegree : ℤ))
        else 0) =
        ∑ dc ∈ Finset.Ioc L (n - da),
          ∑ c ∈ (monicOfDegree_finite (F := F) dc).toFinset,
            if a ∣ f ∧ c ∣ (f + h) then
              moebius a * moebius c * ((n - da : ℕ) : ℤ) * ((n - dc : ℕ) : ℤ)
            else 0 := by
      intro a ha
      rw [Set.Finite.mem_toFinset] at ha
      have ha_deg : a.natDegree = da := ha.2
      by_cases haf : a ∣ f
      · simp only [haf, ↓reduceIte, true_and]
        have hfib_c : ∑ c ∈ (monicDivisors (f + h)).filter
              (fun c ↦ L < c.natDegree ∧ a.natDegree + c.natDegree ≤ n),
            moebius a * ((f / a).natDegree : ℤ) * (moebius c * (((f + h) / c).natDegree : ℤ)) =
            ∑ dc ∈ Finset.Ioc L (n - da),
              ∑ c ∈ ((monicDivisors (f + h)).filter
                (fun c ↦ L < c.natDegree ∧ a.natDegree + c.natDegree ≤ n)).filter
                  (fun c ↦ c.natDegree = dc),
                moebius a * ((f / a).natDegree : ℤ) *
                  (moebius c * (((f + h) / c).natDegree : ℤ)) :=
          (Finset.sum_fiberwise_of_maps_to (g := Polynomial.natDegree) (fun c hc ↦ by
            rw [Finset.mem_filter] at hc
            rw [Finset.mem_Ioc]
            omega) _).symm
        rw [hfib_c]
        refine Finset.sum_congr rfl fun dc hdc ↦ ?_
        rw [Finset.mem_Ioc] at hdc
        have hc_set : ((monicDivisors (f + h)).filter
            (fun c ↦ L < c.natDegree ∧ a.natDegree + c.natDegree ≤ n)).filter
              (fun c ↦ c.natDegree = dc) =
            (monicOfDegree_finite (F := F) dc).toFinset.filter (fun c ↦ c ∣ (f + h)) := by
          ext c
          simp only [Finset.mem_filter, Set.Finite.mem_toFinset, monicOfDegree,
            mem_monicDivisors hfhM.1.ne_zero]
          constructor
          · rintro ⟨⟨⟨hcM, hcdvd⟩, _⟩, hcd⟩; exact ⟨⟨hcM, hcd⟩, hcdvd⟩
          · rintro ⟨⟨hcM, hcd⟩, hcdvd⟩; exact ⟨⟨⟨hcM, hcdvd⟩, by omega, by omega⟩, hcd⟩
        rw [hc_set, Finset.sum_filter]
        refine Finset.sum_congr rfl fun c hc ↦ ?_
        rw [Set.Finite.mem_toFinset] at hc
        split_ifs with hcfh
        · rw [natDegree_div_of_dvd hfM.1.ne_zero ha.1.ne_zero haf,
            natDegree_div_of_dvd hfhM.1.ne_zero hc.1.ne_zero hcfh, hfM.2, hfhM.2, ha.2, hc.2]
          ring
        · rfl
      · simp [haf]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun da hda ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun dc hdc ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  rw [Finset.mem_Ioc] at hda hdc
  rw [Set.Finite.mem_toFinset] at ha hc
  have hsum_f : ∑ f ∈ finM,
      (if a ∣ f ∧ c ∣ (f + h) then
        moebius a * moebius c * ((n - da : ℕ) : ℤ) * ((n - dc : ℕ) : ℤ)
      else 0) =
      moebius a * moebius c * ((n - da : ℕ) : ℤ) * ((n - dc : ℕ) : ℤ) *
        (Set.ncard {f ∈ monicOfDegree F n | a ∣ f ∧ c ∣ (f + h)} : ℤ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    have hcoe : (↑(finM.filter fun f ↦ a ∣ f ∧ c ∣ (f + h)) : Set F[X]) =
        {f ∈ monicOfDegree F n | a ∣ f ∧ c ∣ (f + h)} := by
      ext f
      simp [finM]
    rw [← hcoe, Set.ncard_coe_finset]
  have hdeg_le : a.natDegree + c.natDegree ≤ n := by
    have := ha.2; have := hc.2; omega
  rw [hsum_f, card_monic_dvd_and_add_dvd ha.1 hc.1 hdeg_le, ha.2, hc.2]
  split_ifs <;> simp

end TotientAndCRT

/-! ## §4. Monic factorization equivalence and general Euler-product theorem -/

section EulerProduct

section MonicFactorization

variable {F : Type*} [Field F]

/-- Monic polynomials in `F[X]` correspond bijectively to finitely supported exponent vectors
`primes F →₀ ℕ`. -/
noncomputable def monicEquivFinsupp : {m : F[X] // m.Monic} ≃ (primes F →₀ ℕ) where
  toFun m :=
    Finsupp.onFinset ((normalizedFactors m.1).toFinset.subtype (· ∈ primes F))
      (fun P ↦ (normalizedFactors m.1).count (P : F[X]))
      (fun P hP ↦ by
        rw [Finset.mem_subtype, Multiset.mem_toFinset]
        exact Multiset.count_ne_zero.mp hP)
  invFun e :=
    ⟨e.prod fun P k ↦ (P : F[X]) ^ k,
      Polynomial.monic_prod_of_monic _ _ fun P _ ↦ P.2.1.pow (e P)⟩
  left_inv m := by
    apply Subtype.ext
    dsimp only
    set s : Finset (primes F) := (normalizedFactors m.1).toFinset.subtype (· ∈ primes F)
    have hsub : (Finsupp.onFinset s (fun P ↦ (normalizedFactors m.1).count (P : F[X]))
        (fun P hP ↦ by
          rw [Finset.mem_subtype, Multiset.mem_toFinset]
          exact Multiset.count_ne_zero.mp hP)).support ⊆ s :=
      Finsupp.support_onFinset_subset
    rw [Finsupp.prod_of_support_subset _ hsub _ (fun P _ ↦ pow_zero _)]
    simp only [Finsupp.onFinset_apply]
    have hmem : ∀ p ∈ (normalizedFactors m.1).toFinset, p ∈ primes F := fun p hp ↦
      mem_primes_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hp)
    rw [Finset.prod_subtype_eq_prod_filter (fun p ↦ p ^ (normalizedFactors m.1).count p),
      Finset.filter_true_of_mem hmem, ← Finset.prod_multiset_count,
      prod_normalizedFactors_eq m.2.ne_zero, m.2.normalize_eq_self]
  right_inv e := by
    ext Q
    dsimp only
    simp only [Finsupp.onFinset_apply]
    have hnf : ∀ s : Finset (primes F),
        normalizedFactors (∏ P ∈ s, (P : F[X]) ^ e P) =
          ∑ P ∈ s, Multiset.replicate (e P) (P : F[X]) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert P s hP ih =>
        have hPne : (P : F[X]) ^ e P ≠ 0 := (P.2.1.pow (e P)).ne_zero
        have hsne : (∏ Q ∈ s, (Q : F[X]) ^ e Q) ≠ 0 :=
          (Polynomial.monic_prod_of_monic _ _ fun Q _ ↦ Q.2.1.pow (e Q)).ne_zero
        rw [Finset.prod_insert hP, Finset.sum_insert hP,
          normalizedFactors_mul hPne hsne, ih, normalizedFactors_pow,
          normalizedFactors_irreducible P.2.2, P.2.1.normalize_eq_self]
        simp [Multiset.nsmul_singleton]
    rw [Finsupp.prod, hnf e.support, Multiset.count_sum']
    have hterm : ∀ P ∈ e.support,
        Multiset.count (Q : F[X]) (Multiset.replicate (e P) (P : F[X])) =
          if P = Q then e P else 0 := by
      intro P _
      rw [Multiset.count_replicate]
      by_cases hPQ : P = Q
      · subst hPQ; simp
      · have hval : (P : F[X]) ≠ (Q : F[X]) := fun h ↦ hPQ (Subtype.ext h)
        simp [hPQ, hval]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    by_cases hQ : Q ∈ e.support
    · simp [hQ]
    · simp [hQ, Finsupp.notMem_support_iff.mp hQ]

/-- Pairs of finitely supported functions `ι →₀ ℕ` correspond bijectively to `ι →₀ (ℕ × ℕ)`. -/
noncomputable def finsuppProdEquiv (ι : Type*) :
    ((ι →₀ ℕ) × (ι →₀ ℕ)) ≃ (ι →₀ (ℕ × ℕ)) where
  toFun p :=
    Finsupp.onFinset (p.1.support ∪ p.2.support) (fun i ↦ (p.1 i, p.2 i)) fun i hi ↦ by
      rw [Finset.mem_union, Finsupp.mem_support_iff, Finsupp.mem_support_iff]
      by_contra h
      push Not at h
      exact hi (Prod.ext h.1 h.2)
  invFun e := (e.mapRange Prod.fst rfl, e.mapRange Prod.snd rfl)
  left_inv := fun ⟨e₁, e₂⟩ ↦ by
    apply Prod.ext <;> (ext i; simp)
  right_inv e := by
    ext i <;> simp

/-- Pairs of monic polynomials correspond bijectively to `primes F →₀ (ℕ × ℕ)`. -/
noncomputable def monicProdEquivFinsupp :
    ({m : F[X] // m.Monic} × {m : F[X] // m.Monic}) ≃ (primes F →₀ (ℕ × ℕ)) :=
  (monicEquivFinsupp.prodCongr monicEquivFinsupp).trans (finsuppProdEquiv (primes F))

lemma monicEquivFinsupp_symm_apply (e : primes F →₀ ℕ) :
    (monicEquivFinsupp.symm e).1 = e.prod fun P k ↦ (P : F[X]) ^ k := rfl

lemma monicEquivFinsupp_symm_natDegree (e : primes F →₀ ℕ) :
    (monicEquivFinsupp.symm e).1.natDegree = e.sum fun P k ↦ k * (P : F[X]).natDegree := by
  rw [monicEquivFinsupp_symm_apply, Finsupp.prod, Finsupp.sum,
    Polynomial.natDegree_prod_of_monic _ _ (fun P _ ↦ P.2.1.pow (e P))]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [Polynomial.natDegree_pow]

end MonicFactorization

section GeneralEulerProduct

variable {ι α : Type*} [Zero α]

/-- Product of local factors `φ i (e i)` over `i ∈ e.support`. -/
noncomputable def finsuppProd (φ : ι → α → ℝ) (e : ι →₀ α) : ℝ :=
  e.prod fun i a ↦ φ i a

lemma finsuppProd_zero (φ : ι → α → ℝ) : finsuppProd φ (0 : ι →₀ α) = 1 := by
  simp [finsuppProd]

lemma finsuppProd_eq_prod_of_support_subset {φ : ι → α → ℝ} (h0 : ∀ i, φ i 0 = 1)
    {e : ι →₀ α} {S : Finset ι} (hS : e.support ⊆ S) :
    finsuppProd φ e = ∏ i ∈ S, φ i (e i) :=
  Finsupp.prod_of_support_subset e hS (fun i a ↦ φ i a) (fun i _ ↦ h0 i)

lemma abs_finsuppProd_eq_prod_of_support_subset {φ : ι → α → ℝ} (h0 : ∀ i, φ i 0 = 1)
    {e : ι →₀ α} {S : Finset ι} (hS : e.support ⊆ S) :
    |finsuppProd φ e| = ∏ i ∈ S, |φ i (e i)| := by
  rw [finsuppProd_eq_prod_of_support_subset h0 hS, Finset.abs_prod]

/-- **General absolute summability for Euler products** on `ι →₀ α`:
if `φ i 0 = 1`, each local series `∑' a, |φ i a|` converges, and `∑' i, ((∑' a, |φ i a|) - 1)`
converges, then `∑' e : ι →₀ α, |∏_i φ i (e i)|` converges and is bounded by
`exp (∑' i, ((∑' a, |φ i a|) - 1))`. -/
lemma summable_abs_finsuppProd {φ : ι → α → ℝ}
    (h0 : ∀ i, φ i 0 = 1)
    (habs : ∀ i, Summable fun a : α ↦ |φ i a|)
    (htail : Summable fun i : ι ↦ (∑' a : α, |φ i a|) - 1) :
    Summable (fun e : ι →₀ α ↦ |finsuppProd φ e|) := by
  have hge1 : ∀ i : ι, 1 ≤ ∑' a : α, |φ i a| := fun i ↦ by
    have h1 : |φ i 0| ≤ ∑' a : α, |φ i a| :=
      (habs i).le_tsum 0 (fun _ _ ↦ abs_nonneg _)
    simpa [h0 i] using h1
  refine summable_of_sum_le
    (c := Real.exp (∑' i : ι, ((∑' a : α, |φ i a|) - 1)))
    (fun _ ↦ abs_nonneg _) fun T ↦ ?_
  set S : Finset ι := T.biUnion Finsupp.support
  set B : S → Finset α := fun i ↦ T.image fun e ↦ e i.1
  let PType := ∀ i : S, {a : α // a ∈ B i}
  let f : {e // e ∈ T} → PType := fun e i ↦
    ⟨e.1 i.1, Finset.mem_image_of_mem (fun e' : ι →₀ α ↦ e' i.1) e.2⟩
  have hf_inj : Function.Injective f := by
    intro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hEq
    apply Subtype.ext
    ext j
    by_cases hj : j ∈ S
    · have := congrArg (fun g : PType ↦ (g ⟨j, hj⟩).1) hEq
      exact this
    · have hj1 : j ∉ e₁.support := fun h ↦ hj (Finset.mem_biUnion.mpr ⟨e₁, he₁, h⟩)
      have hj2 : j ∉ e₂.support := fun h ↦ hj (Finset.mem_biUnion.mpr ⟨e₂, he₂, h⟩)
      rw [Finsupp.notMem_support_iff.mp hj1, Finsupp.notMem_support_iff.mp hj2]
  have hsum_eq : ∑ e ∈ T, |finsuppProd φ e| =
      ∑ e ∈ T.attach, ∏ i : S, |φ i.1 (f e i).1| := by
    rw [← Finset.sum_attach T (fun e ↦ |finsuppProd φ e|)]
    refine Finset.sum_congr rfl fun ⟨e, he⟩ _ ↦ ?_
    have hsub : e.support ⊆ S := Finset.subset_biUnion_of_mem Finsupp.support he
    rw [abs_finsuppProd_eq_prod_of_support_subset h0 hsub, ← Finset.prod_coe_sort S]
  rw [hsum_eq]
  have hle_univ : ∑ e ∈ T.attach, ∏ i : S, |φ i.1 (f e i).1| ≤
      ∑ g : PType, ∏ i : S, |φ i.1 (g i).1| := by
    rw [← Finset.sum_image (f := fun g : PType ↦ ∏ i : S, |φ i.1 (g i).1|) (g := f)
      (fun _ _ _ _ h ↦ hf_inj h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
  have hprod_sum : ∑ g : PType, ∏ i : S, |φ i.1 (g i).1| =
      ∏ i : S, ∑ a ∈ B i, |φ i.1 a| := by
    rw [← Fintype.prod_sum (fun (i : S) (a : {a : α // a ∈ B i}) ↦ |φ i.1 a.1|)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact Finset.sum_coe_sort (B i) (fun a ↦ |φ i.1 a|)
  have hle_A : ∏ i : S, ∑ a ∈ B i, |φ i.1 a| ≤ ∏ i ∈ S, ∑' a : α, |φ i a| := by
    rw [← Finset.prod_coe_sort S (fun i ↦ ∑' a : α, |φ i a|)]
    exact Finset.prod_le_prod₀ (fun i _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (fun i _ ↦ (habs i.1).sum_le_tsum (B i) (fun _ _ ↦ abs_nonneg _))
  have hle_exp : ∏ i ∈ S, ∑' a : α, |φ i a| ≤
      Real.exp (∑ i ∈ S, ((∑' a : α, |φ i a|) - 1)) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun i _ ↦ by linarith [hge1 i]) fun i _ ↦ ?_
    have := Real.add_one_le_exp ((∑' a : α, |φ i a|) - 1)
    linarith
  have hexp_le : Real.exp (∑ i ∈ S, ((∑' a : α, |φ i a|) - 1)) ≤
      Real.exp (∑' i : ι, ((∑' a : α, |φ i a|) - 1)) :=
    Real.exp_le_exp.mpr (htail.sum_le_tsum S fun i _ ↦ by linarith [hge1 i])
  exact hle_univ.trans (hprod_sum ▸ hle_A.trans (hle_exp.trans hexp_le))

/-- Partial Euler product over a finite set `S : Finset ι`. -/
lemma tsum_finsuppProd_subtype_support_subset {φ : ι → α → ℝ}
    (h0 : ∀ i, φ i 0 = 1)
    (habs : ∀ i, Summable fun a : α ↦ |φ i a|)
    (htail : Summable fun i : ι ↦ (∑' a : α, |φ i a|) - 1)
    (S : Finset ι) :
    ∑' e : {e : ι →₀ α // e.support ⊆ S}, finsuppProd φ e.1 =
      ∏ i ∈ S, ∑' a : α, φ i a := by
  have hsum_all : Summable (fun e : ι →₀ α ↦ finsuppProd φ e) :=
    (summable_abs_finsuppProd h0 habs htail).of_abs
  induction S using Finset.induction_on with
  | empty =>
    let _huniq : Unique {e : ι →₀ α // e.support ⊆ ∅} :=
      { default := ⟨0, by simp⟩
        uniq := fun ⟨e, he⟩ ↦ Subtype.ext (Finsupp.support_eq_empty.mp (Finset.subset_empty.mp he)) }
    rw [Finset.prod_empty, tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
    exact finsuppProd_zero φ
  | insert q S hq ih =>
    let eEquiv : {e : ι →₀ α // e.support ⊆ insert q S} ≃
        α × {e : ι →₀ α // e.support ⊆ S} :=
      { toFun := fun ⟨e, he⟩ ↦
          (e q, ⟨e.erase q, by
            intro i hi
            rw [Finsupp.mem_support_iff, Finsupp.erase_apply] at hi
            split_ifs at hi with hiq
            · exact absurd rfl hi
            · exact (Finset.mem_insert.mp (he (Finsupp.mem_support_iff.mpr hi))).resolve_left hiq⟩)
        invFun := fun ⟨a, ⟨e', he'⟩⟩ ↦
          ⟨e'.update q a, by
            intro i hi
            rw [Finsupp.mem_support_iff, Finsupp.update_apply] at hi
            split_ifs at hi with hiq
            · subst hiq; exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (he' (Finsupp.mem_support_iff.mpr hi))⟩
        left_inv := fun ⟨e, _⟩ ↦ by
          apply Subtype.ext
          ext i
          simp only [Finsupp.update_apply, Finsupp.erase_apply]
          split_ifs with h <;> simp [h]
        right_inv := fun ⟨a, ⟨e', he'⟩⟩ ↦ by
          apply Prod.ext
          · simp [Finsupp.update_apply]
          · apply Subtype.ext
            ext i
            simp only [Finsupp.erase_apply, Finsupp.update_apply]
            split_ifs with h
            · subst h
              exact (Finsupp.notMem_support_iff.mp (fun hmem ↦ hq (he' hmem))).symm
            · rfl }
    have hfactor : ∀ p : α × {e : ι →₀ α // e.support ⊆ S},
        finsuppProd φ (eEquiv.symm p).1 = φ q p.1 * finsuppProd φ p.2.1 := by
      rintro ⟨a, ⟨e', he'⟩⟩
      change finsuppProd φ (e'.update q a) = φ q a * finsuppProd φ e'
      have hsub1 : (e'.update q a).support ⊆ insert q S := (eEquiv.symm ⟨a, ⟨e', he'⟩⟩).2
      rw [finsuppProd_eq_prod_of_support_subset h0 hsub1, Finset.prod_insert hq,
        Finsupp.update_apply, finsuppProd_eq_prod_of_support_subset h0 he']
      simp only [↓reduceIte]
      congr 1
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hiq : i ≠ q := fun h ↦ hq (h ▸ hi)
      simp only [Finsupp.update_apply, hiq, ↓reduceIte]
    have hsum_ins : Summable fun e : {e : ι →₀ α // e.support ⊆ insert q S} ↦ finsuppProd φ e.1 :=
      hsum_all.subtype _
    have hsum_prod : Summable fun p : α × {e : ι →₀ α // e.support ⊆ S} ↦
        φ q p.1 * finsuppProd φ p.2.1 := by
      have h1 : Summable fun p : α × {e : ι →₀ α // e.support ⊆ S} ↦
          finsuppProd φ (eEquiv.symm p).1 := hsum_ins.comp_injective eEquiv.symm.injective
      exact h1.congr fun p ↦ hfactor p
    have hsum_q : Summable fun a : α ↦ φ q a := (habs q).of_abs
    have hsum_S : Summable fun e' : {e : ι →₀ α // e.support ⊆ S} ↦ finsuppProd φ e'.1 :=
      hsum_all.subtype _
    calc ∑' e : {e : ι →₀ α // e.support ⊆ insert q S}, finsuppProd φ e.1
        = ∑' p : α × {e : ι →₀ α // e.support ⊆ S}, finsuppProd φ (eEquiv.symm p).1 :=
          (Equiv.tsum_eq eEquiv.symm _).symm
      _ = ∑' p : α × {e : ι →₀ α // e.support ⊆ S}, φ q p.1 * finsuppProd φ p.2.1 :=
          tsum_congr hfactor
      _ = (∑' a : α, φ q a) * (∑' e' : {e : ι →₀ α // e.support ⊆ S}, finsuppProd φ e'.1) :=
          (hsum_q.tsum_mul_tsum hsum_S hsum_prod).symm
      _ = (∑' a : α, φ q a) * ∏ i ∈ S, ∑' a : α, φ i a := by rw [ih]
      _ = ∏ i ∈ insert q S, ∑' a : α, φ i a := (Finset.prod_insert (f := fun i ↦ ∑' a : α, φ i a) hq).symm

lemma abs_tsum_le_tsum_abs {β : Type*} {f : β → ℝ} (hf : Summable fun x ↦ |f x|) :
    |∑' x, f x| ≤ ∑' x, |f x| := by
  have h1 : Summable fun x ↦ ‖f x‖ := hf.congr fun x ↦ (Real.norm_eq_abs (f x)).symm
  simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm h1

lemma tsum_subtype_eq_tsum_indicator' {β : Type*} {f : β → ℝ} (hf : Summable f) (S : Set β) :
    ∑' x : S, f x.1 = ∑' x : β, S.indicator f x :=
  ((hasSum_subtype_iff_indicator (s := S) (f := f)).mp (hf.subtype S).hasSum).tsum_eq.symm

lemma tsum_subtype_le_tsum_of_nonneg {β : Type*} {f : β → ℝ} (hf : Summable f)
    (hnn : ∀ x, 0 ≤ f x) (S : Set β) :
    ∑' x : S, f x.1 ≤ ∑' x, f x := by
  rw [tsum_subtype_eq_tsum_indicator' hf S]
  exact Summable.tsum_le_tsum (fun x ↦ by by_cases hx : x ∈ S <;> simp [hx, hnn x])
    (hf.indicator S) hf

/-- **General Euler-product convergence theorem**:
`∏' i, (∑' a, φ i a) = ∑' e : ι →₀ α, ∏_i φ i (e i)`. -/
lemma hasProd_finsuppProd {φ : ι → α → ℝ}
    (h0 : ∀ i, φ i 0 = 1)
    (habs : ∀ i, Summable fun a : α ↦ |φ i a|)
    (htail : Summable fun i : ι ↦ (∑' a : α, |φ i a|) - 1) :
    HasProd (fun i : ι ↦ ∑' a : α, φ i a) (∑' e : ι →₀ α, finsuppProd φ e) := by
  have hsum_abs : Summable (fun e : ι →₀ α ↦ |finsuppProd φ e|) :=
    summable_abs_finsuppProd h0 habs htail
  have hsum : Summable (fun e : ι →₀ α ↦ finsuppProd φ e) := hsum_abs.of_abs
  rw [HasProd, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hsum_abs.hasSum ε hε
  refine ⟨T.biUnion Finsupp.support, fun S hS ↦ ?_⟩
  rw [← tsum_finsuppProd_subtype_support_subset h0 habs htail S]
  set A : Set (ι →₀ α) := {e | e.support ⊆ S}
  set Ac : Set (ι →₀ α) := Aᶜ
  set Tset : Set (ι →₀ α) := (T : Set (ι →₀ α))
  set Tc : Set (ι →₀ α) := Tsetᶜ
  have hsplit := hsum.tsum_subtype_add_tsum_subtype_compl A
  rw [Real.dist_eq]
  have hdiff : (∑' e : A, finsuppProd φ e.1) - (∑' e : ι →₀ α, finsuppProd φ e) =
      -(∑' e : Ac, finsuppProd φ e.1) := by linarith
  change |(∑' e : A, finsuppProd φ e.1) - (∑' e : ι →₀ α, finsuppProd φ e)| < ε
  rw [hdiff, abs_neg]
  have hle1 : |∑' e : Ac, finsuppProd φ e.1| ≤ ∑' e : Ac, |finsuppProd φ e.1| :=
    abs_tsum_le_tsum_abs (hsum_abs.subtype Ac)
  have hsubT : Tset ⊆ A := fun e he ↦
    (Finset.subset_biUnion_of_mem Finsupp.support (Finset.mem_coe.mp he)).trans hS
  have hsubAc : Ac ⊆ Tc := Set.compl_subset_compl.mpr hsubT
  have hle2 : ∑' e : Ac, |finsuppProd φ e.1| ≤ ∑' e : Tc, |finsuppProd φ e.1| := by
    rw [tsum_subtype_eq_tsum_indicator' hsum_abs Ac, tsum_subtype_eq_tsum_indicator' hsum_abs Tc]
    exact Summable.tsum_le_tsum
      (fun e ↦ Set.indicator_le_indicator_of_subset hsubAc (fun _ ↦ abs_nonneg _) e)
      (hsum_abs.indicator Ac) (hsum_abs.indicator Tc)
  have hsplit_abs := hsum_abs.tsum_subtype_add_tsum_subtype_compl Tset
  have hT_eq : ∑' e : Tset, |finsuppProd φ e.1| = ∑ e ∈ T, |finsuppProd φ e| := by
    rw [tsum_fintype]
    exact Finset.sum_coe_sort T (fun e ↦ |finsuppProd φ e|)
  have hrem_eq : ∑' e : Tc, |finsuppProd φ e.1| =
      (∑' e : ι →₀ α, |finsuppProd φ e|) - ∑ e ∈ T, |finsuppProd φ e| := by
    linarith
  have hlt : (∑' e : ι →₀ α, |finsuppProd φ e|) - ∑ e ∈ T, |finsuppProd φ e| < ε := by
    have hdist := hT T le_rfl
    rw [Real.dist_eq] at hdist
    have hnonneg : 0 ≤ (∑' e : ι →₀ α, |finsuppProd φ e|) - ∑ e ∈ T, |finsuppProd φ e| := by
      linarith [hsum_abs.sum_le_tsum T (fun _ _ ↦ abs_nonneg _)]
    have habs_eq : |(∑ e ∈ T, |finsuppProd φ e|) - (∑' e : ι →₀ α, |finsuppProd φ e|)| =
        (∑' e : ι →₀ α, |finsuppProd φ e|) - ∑ e ∈ T, |finsuppProd φ e| := by
      rw [abs_sub_comm, abs_of_nonneg hnonneg]
    linarith
  linarith

lemma tsum_finsuppProd_eq_tprod {φ : ι → α → ℝ}
    (h0 : ∀ i, φ i 0 = 1)
    (habs : ∀ i, Summable fun a : α ↦ |φ i a|)
    (htail : Summable fun i : ι ↦ (∑' a : α, |φ i a|) - 1) :
    ∑' e : ι →₀ α, finsuppProd φ e = ∏' i : ι, ∑' a : α, φ i a :=
  (hasProd_finsuppProd h0 habs htail).tprod_eq.symm

end GeneralEulerProduct

section DegreeFiberAndTail

variable {F : Type*} [Field F] [Finite F]

/-- Grouping a `tsum` over monic polynomials by degree `d : ℕ`. -/
lemma summable_and_tsum_monicPoly_by_degree {f : F[X] → ℝ}
    (hf : Summable fun m : {m : F[X] // m.Monic} ↦ f m.1) :
    Summable (fun d : ℕ ↦ ∑ m ∈ (monicOfDegree_finite (F := F) d).toFinset, f m) ∧
    (∑' d : ℕ, ∑ m ∈ (monicOfDegree_finite (F := F) d).toFinset, f m) =
      ∑' m : {m : F[X] // m.Monic}, f m.1 := by
  let e : (Σ d : ℕ, {m : {m : F[X] // m.Monic} // m.1.natDegree = d}) ≃
      {m : F[X] // m.Monic} :=
    Equiv.sigmaFiberEquiv (fun m : {m : F[X] // m.Monic} ↦ m.1.natDegree)
  have hsig : Summable fun p : Σ d : ℕ, {m : {m : F[X] // m.Monic} // m.1.natDegree = d} ↦
      f (e p).1 := hf.comp_injective e.injective
  have hfiber : ∀ d : ℕ,
      (∑' m : {m : {m : F[X] // m.Monic} // m.1.natDegree = d}, f m.1.1) =
        ∑ m ∈ (monicOfDegree_finite (F := F) d).toFinset, f m := by
    intro d
    let e_d : {m : {m : F[X] // m.Monic} // m.1.natDegree = d} ≃
        {m : F[X] // m ∈ (monicOfDegree_finite (F := F) d).toFinset} :=
      { toFun := fun ⟨⟨m, hm⟩, hd⟩ ↦ ⟨m, (monicOfDegree_finite d).mem_toFinset.mpr ⟨hm, hd⟩⟩
        invFun := fun ⟨m, hm⟩ ↦
          let hm' := (monicOfDegree_finite d).mem_toFinset.mp hm
          ⟨⟨m, hm'.1⟩, hm'.2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    let : Fintype {m : {m : F[X] // m.Monic} // m.1.natDegree = d} :=
      Fintype.ofEquiv _ e_d.symm
    rw [tsum_fintype]
    calc ∑ m : {m : {m : F[X] // m.Monic} // m.1.natDegree = d}, f m.1.1
        = ∑ m : {m : F[X] // m ∈ (monicOfDegree_finite (F := F) d).toFinset}, f m.1 :=
          Fintype.sum_equiv e_d _ _ (fun _ ↦ rfl)
      _ = ∑ m ∈ (monicOfDegree_finite (F := F) d).toFinset, f m :=
          Finset.sum_coe_sort _ f
  have hsum_deg : Summable fun d : ℕ ↦
      ∑' m : {m : {m : F[X] // m.Monic} // m.1.natDegree = d}, f m.1.1 :=
    hsig.sigma
  have htsum_eq : (∑' d : ℕ, ∑' m : {m : {m : F[X] // m.Monic} // m.1.natDegree = d}, f m.1.1) =
      ∑' m : {m : F[X] // m.Monic}, f m.1 := by
    change (∑' (d : ℕ) (m : {m : {m : F[X] // m.Monic} // m.1.natDegree = d}),
        f (e ⟨d, m⟩).1) = _
    rw [← hsig.tsum_sigma' hsig.sigma_factor]
    exact Equiv.tsum_eq e (fun m ↦ f m.1)
  refine ⟨hsum_deg.congr hfiber, ?_⟩
  rw [← htsum_eq]
  exact tsum_congr (fun d ↦ (hfiber d).symm)

/-- Grouping a `tsum` over pairs of monic polynomials by degree pair `(d₁, d₂) : ℕ × ℕ`. -/
lemma summable_and_tsum_monicPoly_prod_by_degree {f : F[X] → F[X] → ℝ}
    (hf : Summable fun p : {m : F[X] // m.Monic} × {m : F[X] // m.Monic} ↦ f p.1.1 p.2.1) :
    Summable (fun d : ℕ × ℕ ↦
      ∑ m₁ ∈ (monicOfDegree_finite (F := F) d.1).toFinset,
        ∑ m₂ ∈ (monicOfDegree_finite (F := F) d.2).toFinset, f m₁ m₂) ∧
    (∑' d : ℕ × ℕ,
      ∑ m₁ ∈ (monicOfDegree_finite (F := F) d.1).toFinset,
        ∑ m₂ ∈ (monicOfDegree_finite (F := F) d.2).toFinset, f m₁ m₂) =
      ∑' p : {m : F[X] // m.Monic} × {m : F[X] // m.Monic}, f p.1.1 p.2.1 := by
  let deg : {m : F[X] // m.Monic} × {m : F[X] // m.Monic} → ℕ × ℕ :=
    fun p ↦ (p.1.1.natDegree, p.2.1.natDegree)
  let e : (Σ d : ℕ × ℕ, {p : {m : F[X] // m.Monic} × {m : F[X] // m.Monic} // deg p = d}) ≃
      {m : F[X] // m.Monic} × {m : F[X] // m.Monic} :=
    Equiv.sigmaFiberEquiv deg
  have hsig : Summable fun q :
      Σ d : ℕ × ℕ, {p : {m : F[X] // m.Monic} × {m : F[X] // m.Monic} // deg p = d} ↦
      f (e q).1.1 (e q).2.1 := hf.comp_injective e.injective
  have hfiber : ∀ d : ℕ × ℕ,
      (∑' p : {p : {m : F[X] // m.Monic} × {m : F[X] // m.Monic} // deg p = d},
        f p.1.1.1 p.1.2.1) =
        ∑ m₁ ∈ (monicOfDegree_finite (F := F) d.1).toFinset,
          ∑ m₂ ∈ (monicOfDegree_finite (F := F) d.2).toFinset, f m₁ m₂ := by
    intro d
    let e_d : {p : {m : F[X] // m.Monic} × {m : F[X] // m.Monic} // deg p = d} ≃
        {p : F[X] × F[X] // p ∈ (monicOfDegree_finite (F := F) d.1).toFinset ×ˢ
          (monicOfDegree_finite (F := F) d.2).toFinset} :=
      { toFun := fun ⟨⟨⟨m₁, hm₁⟩, ⟨m₂, hm₂⟩⟩, hd⟩ ↦
          ⟨(m₁, m₂), Finset.mem_product.mpr
            ⟨(monicOfDegree_finite d.1).mem_toFinset.mpr ⟨hm₁, congrArg Prod.fst hd⟩,
             (monicOfDegree_finite d.2).mem_toFinset.mpr ⟨hm₂, congrArg Prod.snd hd⟩⟩⟩
        invFun := fun ⟨⟨m₁, m₂⟩, hm⟩ ↦
          let ⟨h1, h2⟩ := Finset.mem_product.mp hm
          let h1' := (monicOfDegree_finite d.1).mem_toFinset.mp h1
          let h2' := (monicOfDegree_finite d.2).mem_toFinset.mp h2
          ⟨⟨⟨m₁, h1'.1⟩, ⟨m₂, h2'.1⟩⟩, Prod.ext h1'.2 h2'.2⟩
        left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
    let : Fintype {p : {m : F[X] // m.Monic} × {m : F[X] // m.Monic} // deg p = d} :=
      Fintype.ofEquiv _ e_d.symm
    rw [tsum_fintype]
    calc ∑ p : {p : {m : F[X] // m.Monic} × {m : F[X] // m.Monic} // deg p = d},
            f p.1.1.1 p.1.2.1
        = ∑ p : {p : F[X] × F[X] // p ∈ (monicOfDegree_finite (F := F) d.1).toFinset ×ˢ
            (monicOfDegree_finite (F := F) d.2).toFinset}, f p.1.1 p.1.2 :=
          Fintype.sum_equiv e_d _ _ (fun _ ↦ rfl)
      _ = ∑ p ∈ (monicOfDegree_finite (F := F) d.1).toFinset ×ˢ
            (monicOfDegree_finite (F := F) d.2).toFinset, f p.1 p.2 :=
          Finset.sum_coe_sort _ (fun p : F[X] × F[X] ↦ f p.1 p.2)
      _ = ∑ m₁ ∈ (monicOfDegree_finite (F := F) d.1).toFinset,
            ∑ m₂ ∈ (monicOfDegree_finite (F := F) d.2).toFinset, f m₁ m₂ :=
          Finset.sum_product' _ _ _
  have hsum_deg : Summable fun d : ℕ × ℕ ↦
      ∑' p : {p : {m : F[X] // m.Monic} × {m : F[X] // m.Monic} // deg p = d},
        f p.1.1.1 p.1.2.1 := hsig.sigma
  have htsum_eq : (∑' d : ℕ × ℕ,
      ∑' p : {p : {m : F[X] // m.Monic} × {m : F[X] // m.Monic} // deg p = d},
        f p.1.1.1 p.1.2.1) =
      ∑' p : {m : F[X] // m.Monic} × {m : F[X] // m.Monic}, f p.1.1 p.2.1 := by
    change (∑' (d : ℕ × ℕ) (p : {p : {m : F[X] // m.Monic} × {m : F[X] // m.Monic} // deg p = d}),
        f (e ⟨d, p⟩).1.1 (e ⟨d, p⟩).2.1) = _
    rw [← hsig.tsum_sigma' hsig.sigma_factor]
    exact Equiv.tsum_eq e (fun p ↦ f p.1.1 p.2.1)
  refine ⟨hsum_deg.congr hfiber, ?_⟩
  rw [← htsum_eq]
  exact tsum_congr (fun d ↦ (hfiber d).symm)

/-- The shared local Euler-product tail appearing in both `M₁` and `T₃` (and Region 4A). -/
noncomputable def eulerTail (h : F[X]) (r : ℝ) (P : primes F) : ℝ :=
  if (P : F[X]) ∣ h then
    r ^ (P : F[X]).natDegree / (‖P‖ - r ^ (P : F[X]).natDegree)
  else
    r ^ (P : F[X]).natDegree / ((‖P‖ - r ^ (P : F[X]).natDegree) * (‖P‖ - 1))

lemma summable_pow_div_norm_sq_primes {r : ℝ} (hr0 : 0 ≤ r) (hr : r < Nat.card F) :
    Summable fun P : primes F ↦ r ^ (P : F[X]).natDegree / ‖P‖ ^ 2 := by
  set q : ℝ := (Nat.card F : ℝ)
  have hqpos : 0 < q := Nat.cast_pos.mpr Nat.card_pos
  have hratio_nonneg : 0 ≤ r / q := div_nonneg hr0 hqpos.le
  have hratio_lt : r / q < 1 := (div_lt_one hqpos).mpr hr
  have hgeom : Summable fun d : ℕ ↦ (r / q) ^ d :=
    summable_geometric_of_lt_one hratio_nonneg hratio_lt
  refine summable_of_sum_le (c := ∑' d : ℕ, (r / q) ^ d) (fun P ↦ by positivity) fun s ↦ ?_
  set N := s.sup (fun P : primes F ↦ (P : F[X]).natDegree) + 1
  have hdecomp : ∑ P ∈ s, r ^ (P : F[X]).natDegree / ‖P‖ ^ 2 =
      ∑ d ∈ Finset.range N, ∑ P ∈ s.filter (fun P : primes F ↦ (P : F[X]).natDegree = d),
        r ^ (P : F[X]).natDegree / ‖P‖ ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun P : primes F ↦ (P : F[X]).natDegree)
      (t := Finset.range N)]
    intro P hP
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Finset.le_sup (f := fun P : primes F ↦ (P : F[X]).natDegree) hP)
  rw [hdecomp]
  have hstep : ∀ d ∈ Finset.range N,
      ∑ P ∈ s.filter (fun P : primes F ↦ (P : F[X]).natDegree = d),
        r ^ (P : F[X]).natDegree / ‖P‖ ^ 2 ≤ (r / q) ^ d := by
    intro d _
    have hconst : ∀ P ∈ s.filter (fun P : primes F ↦ (P : F[X]).natDegree = d),
        r ^ (P : F[X]).natDegree / ‖P‖ ^ 2 = r ^ d / (q ^ d) ^ 2 := by
      intro P hP
      have hdeg : (P : F[X]).natDegree = d := (Finset.mem_filter.mp hP).2
      change r ^ (P : F[X]).natDegree / ‖(P : F[X])‖ ^ 2 = r ^ d / (q ^ d) ^ 2
      rw [norm_eq_pow_natDegree (primes_ne_zero P), hdeg]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hcard_le : (s.filter (fun P : primes F ↦ (P : F[X]).natDegree = d)).card ≤
        Nat.card F ^ d := by
      have hsub : (↑(s.filter (fun P : primes F ↦ (P : F[X]).natDegree = d)) : Set (primes F)) ⊆
          {P : primes F | (P : F[X]).natDegree = d} := fun P hP ↦
        (Finset.mem_filter.mp (Finset.mem_coe.mp hP)).2
      calc (s.filter (fun P : primes F ↦ (P : F[X]).natDegree = d)).card
          = Set.ncard (↑(s.filter (fun P : primes F ↦ (P : F[X]).natDegree = d)) : Set (primes F)) :=
            (Set.ncard_coe_finset _).symm
        _ ≤ Set.ncard {P : primes F | (P : F[X]).natDegree = d} :=
            Set.ncard_le_ncard hsub (primes_of_natDegree_finite d)
        _ ≤ Nat.card F ^ d := ncard_primes_of_natDegree_le d
    have hcard_real : ((s.filter (fun P : primes F ↦ (P : F[X]).natDegree = d)).card : ℝ) ≤ q ^ d := by
      simp only [q]
      exact_mod_cast hcard_le
    calc ((s.filter (fun P : primes F ↦ (P : F[X]).natDegree = d)).card : ℝ) * (r ^ d / (q ^ d) ^ 2)
        ≤ q ^ d * (r ^ d / (q ^ d) ^ 2) :=
          mul_le_mul_of_nonneg_right hcard_real (by positivity)
      _ = (r / q) ^ d := by
          rw [div_pow]
          field_simp [pow_ne_zero d hqpos.ne']
  calc ∑ d ∈ Finset.range N,
        ∑ P ∈ s.filter (fun P : primes F ↦ (P : F[X]).natDegree = d),
          r ^ (P : F[X]).natDegree / ‖P‖ ^ 2
      ≤ ∑ d ∈ Finset.range N, (r / q) ^ d := Finset.sum_le_sum hstep
    _ ≤ ∑' d : ℕ, (r / q) ^ d := hgeom.sum_le_tsum _ (fun _ _ ↦ by positivity)

/-- Summability of `eulerTail h r P` over all primes `P : primes F`, for any `0 ≤ r < |F|`
and nonzero `h`. -/
lemma summable_eulerTail {h : F[X]} (hh : h ≠ 0) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < Nat.card F) :
    Summable fun P : primes F ↦ eulerTail h r P := by
  set q : ℝ := (Nat.card F : ℝ)
  have hqpos : 0 < q := Nat.cast_pos.mpr Nat.card_pos
  set δ : ℝ := 1 - r / q
  have hδpos : 0 < δ := by
    have : r / q < 1 := (div_lt_one hqpos).mpr hr
    linarith
  have hmain : Summable fun P : primes F ↦
      r ^ (P : F[X]).natDegree / ((‖P‖ - r ^ (P : F[X]).natDegree) * (‖P‖ - 1)) := by
    refine ((summable_pow_div_norm_sq_primes (F := F) hr0 hr).mul_left (2 / δ)).of_nonneg_of_le
      (fun P ↦ ?_) (fun P ↦ ?_)
    · have hnorm : ‖P‖ = q ^ (P : F[X]).natDegree := by
        change ‖(P : F[X])‖ = q ^ (P : F[X]).natDegree
        exact norm_eq_pow_natDegree (primes_ne_zero P)
      have hsub1 : 0 < ‖P‖ - r ^ (P : F[X]).natDegree := by
        rw [hnorm]
        have : r ^ (P : F[X]).natDegree < q ^ (P : F[X]).natDegree :=
          pow_lt_pow_left₀ hr hr0 (primes_natDegree_pos P).ne'
        linarith
      have hsub2 : 0 < ‖P‖ - 1 := by linarith [two_le_norm_primes P]
      exact div_nonneg (pow_nonneg hr0 _) (mul_nonneg hsub1.le hsub2.le)
    · have hnorm : ‖P‖ = q ^ (P : F[X]).natDegree := by
        change ‖(P : F[X])‖ = q ^ (P : F[X]).natDegree
        exact norm_eq_pow_natDegree (primes_ne_zero P)
      have hdeg : 1 ≤ (P : F[X]).natDegree := primes_natDegree_pos P
      have hratio_le : (r / q) ^ (P : F[X]).natDegree ≤ r / q :=
        pow_le_of_le_one (div_nonneg hr0 hqpos.le) ((div_lt_one hqpos).mpr hr).le
          (Nat.pos_iff_ne_zero.mp hdeg)
      have hsub1 : δ * ‖P‖ ≤ ‖P‖ - r ^ (P : F[X]).natDegree := by
        rw [hnorm]
        have hqpow_pos : 0 < q ^ (P : F[X]).natDegree := pow_pos hqpos _
        have hmul : (r / q) ^ (P : F[X]).natDegree * q ^ (P : F[X]).natDegree =
            r ^ (P : F[X]).natDegree := by
          rw [div_pow, div_mul_cancel₀ _ hqpow_pos.ne']
        have hle : r ^ (P : F[X]).natDegree ≤ (r / q) * q ^ (P : F[X]).natDegree := by
          rw [← hmul]
          exact mul_le_mul_of_nonneg_right hratio_le hqpow_pos.le
        simp only [δ]
        nlinarith
      have hsub2 : ‖P‖ / 2 ≤ ‖P‖ - 1 := by linarith [two_le_norm_primes P]
      have hnorm_pos : 0 < ‖P‖ := by linarith [two_le_norm_primes P]
      have hdenom_le : (δ / 2) * ‖P‖ ^ 2 ≤ (‖P‖ - r ^ (P : F[X]).natDegree) * (‖P‖ - 1) := by
        have h1 : (δ * ‖P‖) * (‖P‖ / 2) ≤ (‖P‖ - r ^ (P : F[X]).natDegree) * (‖P‖ - 1) :=
          mul_le_mul hsub1 hsub2 (by positivity) (by nlinarith)
        linarith
      have hdenom_pos : 0 < (‖P‖ - r ^ (P : F[X]).natDegree) * (‖P‖ - 1) :=
        lt_of_lt_of_le (by positivity) hdenom_le
      calc r ^ (P : F[X]).natDegree / ((‖P‖ - r ^ (P : F[X]).natDegree) * (‖P‖ - 1))
          ≤ r ^ (P : F[X]).natDegree / ((δ / 2) * ‖P‖ ^ 2) :=
            div_le_div_of_nonneg_left (pow_nonneg hr0 _) (by positivity) hdenom_le
        _ = (2 / δ) * (r ^ (P : F[X]).natDegree / ‖P‖ ^ 2) := by
            field_simp [hδpos.ne', hnorm_pos.ne']
  refine hmain.congr_cofinite ?_
  filter_upwards [(finite_primes_dvd hh).compl_mem_cofinite] with P hP
  have hndvd : ¬ (P : F[X]) ∣ h := hP
  simp [eulerTail, hndvd]

end DegreeFiberAndTail

end EulerProduct

/-! ## §5. Main-term convergence (`M₁`, `T₃`, `2 * M₁ - T₃`) and Region 4A bound -/

section MainTermAndRegion4A

section AbelAndGeom

/-- Exact 1D Abel summation identity:
`∑_{k=0}^L (n - k) x_k = (n - L) X_L + ∑_{d=0}^{L-1} X_d`, where `X_d = ∑_{k=0}^d x_k`. -/
lemma abel_sum_linear (x : ℕ → ℝ) (n : ℝ) (L : ℕ) :
    ∑ k ∈ Finset.range (L + 1), (n - (k : ℝ)) * x k =
      (n - (L : ℝ)) * (∑ k ∈ Finset.range (L + 1), x k) +
      ∑ d ∈ Finset.range L, ∑ k ∈ Finset.range (d + 1), x k := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ (fun k ↦ (n - (k : ℝ)) * x k) (L + 1), ih,
      Finset.sum_range_succ (fun d ↦ ∑ k ∈ Finset.range (d + 1), x k) L,
      Finset.sum_range_succ x (L + 1)]
    push_cast
    ring

/-- Exact 2D Abel summation identity for `∑_{k₁ ≤ L} ∑_{k₂ ≤ L} (n - k₁)(n - k₂) b(k₁, k₂)`. -/
lemma abel_sum_bilinear (b : ℕ → ℕ → ℝ) (n : ℝ) (L : ℕ) :
    let K := fun d₁ d₂ ↦
      ∑ k₁ ∈ Finset.range (d₁ + 1), ∑ k₂ ∈ Finset.range (d₂ + 1), b k₁ k₂
    ∑ k₁ ∈ Finset.range (L + 1), ∑ k₂ ∈ Finset.range (L + 1),
        (n - (k₁ : ℝ)) * (n - (k₂ : ℝ)) * b k₁ k₂ =
      (n - (L : ℝ)) ^ 2 * K L L +
      (n - (L : ℝ)) * (∑ d₁ ∈ Finset.range L, K d₁ L) +
      (n - (L : ℝ)) * (∑ d₂ ∈ Finset.range L, K L d₂) +
      ∑ d₁ ∈ Finset.range L, ∑ d₂ ∈ Finset.range L, K d₁ d₂ := by
  intro K
  have hinner : ∀ k₁ : ℕ,
      ∑ k₂ ∈ Finset.range (L + 1), (n - (k₁ : ℝ)) * (n - (k₂ : ℝ)) * b k₁ k₂ =
        (n - (k₁ : ℝ)) * ((n - (L : ℝ)) * (∑ k₂ ∈ Finset.range (L + 1), b k₁ k₂) +
          ∑ d₂ ∈ Finset.range L, ∑ k₂ ∈ Finset.range (d₂ + 1), b k₁ k₂) := by
    intro k₁
    have h1 : ∑ k₂ ∈ Finset.range (L + 1), (n - (k₁ : ℝ)) * (n - (k₂ : ℝ)) * b k₁ k₂ =
        (n - (k₁ : ℝ)) * ∑ k₂ ∈ Finset.range (L + 1), (n - (k₂ : ℝ)) * b k₁ k₂ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₂ _ ↦ by ring
    rw [h1, abel_sum_linear (b k₁) n L]
  simp_rw [hinner, mul_add, Finset.sum_add_distrib]
  have hA : ∑ k₁ ∈ Finset.range (L + 1),
      (n - (k₁ : ℝ)) * ((n - (L : ℝ)) * ∑ k₂ ∈ Finset.range (L + 1), b k₁ k₂) =
      (n - (L : ℝ)) ^ 2 * K L L + (n - (L : ℝ)) * ∑ d₁ ∈ Finset.range L, K d₁ L := by
    have h1 : ∑ k₁ ∈ Finset.range (L + 1),
        (n - (k₁ : ℝ)) * ((n - (L : ℝ)) * ∑ k₂ ∈ Finset.range (L + 1), b k₁ k₂) =
        (n - (L : ℝ)) * ∑ k₁ ∈ Finset.range (L + 1),
          (n - (k₁ : ℝ)) * ∑ k₂ ∈ Finset.range (L + 1), b k₁ k₂ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₁ _ ↦ by ring
    rw [h1, abel_sum_linear (fun k₁ ↦ ∑ k₂ ∈ Finset.range (L + 1), b k₁ k₂) n L]
    simp only [K]
    ring
  have hB : ∑ k₁ ∈ Finset.range (L + 1),
      (n - (k₁ : ℝ)) * ∑ d₂ ∈ Finset.range L, ∑ k₂ ∈ Finset.range (d₂ + 1), b k₁ k₂ =
      (n - (L : ℝ)) * (∑ d₂ ∈ Finset.range L, K L d₂) +
      ∑ d₁ ∈ Finset.range L, ∑ d₂ ∈ Finset.range L, K d₁ d₂ := by
    have h1 : ∑ k₁ ∈ Finset.range (L + 1),
        (n - (k₁ : ℝ)) * ∑ d₂ ∈ Finset.range L, ∑ k₂ ∈ Finset.range (d₂ + 1), b k₁ k₂ =
        ∑ d₂ ∈ Finset.range L, ∑ k₁ ∈ Finset.range (L + 1),
          (n - (k₁ : ℝ)) * ∑ k₂ ∈ Finset.range (d₂ + 1), b k₁ k₂ := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    rw [h1]
    have h2 : ∀ d₂ ∈ Finset.range L,
        ∑ k₁ ∈ Finset.range (L + 1), (n - (k₁ : ℝ)) * ∑ k₂ ∈ Finset.range (d₂ + 1), b k₁ k₂ =
          (n - (L : ℝ)) * K L d₂ + ∑ d₁ ∈ Finset.range L, K d₁ d₂ := fun d₂ _ ↦
      abel_sum_linear (fun k₁ ↦ ∑ k₂ ∈ Finset.range (d₂ + 1), b k₁ k₂) n L
    rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    exact Finset.sum_comm
  rw [hA, hB]
  ring

/-- 2D finite difference recovery of `b(d₁, d₂)` from its cumulative sums `K`. -/
lemma fin_diff_bilinear (b : ℕ → ℕ → ℝ) {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) :
    let K := fun i j ↦
      ∑ k₁ ∈ Finset.range (i + 1), ∑ k₂ ∈ Finset.range (j + 1), b k₁ k₂
    b d₁ d₂ = K d₁ d₂ - K (d₁ - 1) d₂ - K d₁ (d₂ - 1) + K (d₁ - 1) (d₂ - 1) := by
  intro K
  obtain ⟨m₁, rfl⟩ := Nat.exists_eq_add_of_le' hd₁
  obtain ⟨m₂, rfl⟩ := Nat.exists_eq_add_of_le' hd₂
  simp only [K, Nat.add_sub_cancel]
  rw [Finset.sum_range_succ (fun k₁ ↦ ∑ k₂ ∈ Finset.range (m₂ + 1 + 1), b k₁ k₂) (m₁ + 1),
    Finset.sum_range_succ (fun k₁ ↦ ∑ k₂ ∈ Finset.range (m₂ + 1), b k₁ k₂) (m₁ + 1),
    Finset.sum_range_succ (fun k₂ ↦ b (m₁ + 1) k₂) (m₂ + 1)]
  have hdiff : ∑ k₁ ∈ Finset.range (m₁ + 1), ∑ k₂ ∈ Finset.range (m₂ + 1 + 1), b k₁ k₂ =
      (∑ k₁ ∈ Finset.range (m₁ + 1), ∑ k₂ ∈ Finset.range (m₂ + 1), b k₁ k₂) +
      ∑ k₁ ∈ Finset.range (m₁ + 1), b k₁ (m₂ + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_range_succ (fun k₂ ↦ b k₁ k₂) (m₂ + 1)
  rw [hdiff]
  ring

/-- 1D geometric series with modified `k = 0` term. -/
lemma summable_and_tsum_nat_of_zero_and_geom {F : ℕ → ℝ} {c a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a < 1) (h0 : F 0 = 1) (hsucc : ∀ k : ℕ, F (k + 1) = c * a ^ (k + 1)) :
    Summable F ∧ ∑' k : ℕ, F k = 1 + c * (a / (1 - a)) := by
  have hgeom : Summable fun k : ℕ ↦ a ^ k := summable_geometric_of_lt_one ha0 ha1
  have hsucc_sum : Summable fun k : ℕ ↦ F (k + 1) := by
    have h1 : Summable fun k : ℕ ↦ (c * a) * a ^ k := hgeom.mul_left (c * a)
    exact h1.congr fun k ↦ by rw [hsucc k, pow_succ']; ring
  have hsum : Summable F := (summable_nat_add_iff 1).mp hsucc_sum
  refine ⟨hsum, ?_⟩
  rw [hsum.tsum_eq_zero_add, h0]
  congr 1
  calc ∑' k : ℕ, F (k + 1)
      = ∑' k : ℕ, (c * a) * a ^ k := tsum_congr fun k ↦ by rw [hsucc k, pow_succ']; ring
    _ = (c * a) * ∑' k : ℕ, a ^ k := tsum_mul_left
    _ = (c * a) * (1 - a)⁻¹ := by rw [tsum_geometric_of_lt_one ha0 ha1]
    _ = c * (a / (1 - a)) := by ring

/-- 2D geometric series on `ℕ × ℕ` vanishing on the axes except `(0, 0)`. -/
lemma summable_and_tsum_nat_prod_of_corner_and_geom {F : ℕ × ℕ → ℝ} {c a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a < 1) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (h00 : F (0, 0) = 1)
    (h_l0 : ∀ e₁ : ℕ, F (e₁ + 1, 0) = 0)
    (h_0r : ∀ e₂ : ℕ, F (0, e₂ + 1) = 0)
    (h_pos : ∀ e₁ e₂ : ℕ, F (e₁ + 1, e₂ + 1) = c * a ^ (e₁ + 1) * b ^ (e₂ + 1)) :
    Summable F ∧ ∑' p : ℕ × ℕ, F p = 1 + c * (a / (1 - a)) * (b / (1 - b)) := by
  have hga : Summable fun k : ℕ ↦ a ^ k := summable_geometric_of_lt_one ha0 ha1
  have hgb : Summable fun k : ℕ ↦ b ^ k := summable_geometric_of_lt_one hb0 hb1
  have hab_prod : Summable fun p : ℕ × ℕ ↦ (|c| + 1) * (a ^ p.1 * b ^ p.2) :=
    (hga.mul_of_nonneg hgb (fun _ ↦ pow_nonneg ha0 _) (fun _ ↦ pow_nonneg hb0 _)).mul_left (|c| + 1)
  have hsum_abs : Summable fun p : ℕ × ℕ ↦ |F p| := by
    refine hab_prod.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun ⟨e₁, e₂⟩ ↦ ?_
    cases e₁ with
    | zero =>
      cases e₂ with
      | zero =>
        rw [h00, abs_one, pow_zero, pow_zero, mul_one, mul_one]
        linarith [abs_nonneg c]
      | succ e₂ =>
        rw [h_0r e₂, abs_zero]
        positivity
    | succ e₁ =>
      cases e₂ with
      | zero =>
        rw [h_l0 e₁, abs_zero]
        positivity
      | succ e₂ =>
        rw [h_pos e₁ e₂, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg ha0 _),
          abs_of_nonneg (pow_nonneg hb0 _)]
        have hnonneg : 0 ≤ a ^ (e₁ + 1) * b ^ (e₂ + 1) :=
          mul_nonneg (pow_nonneg ha0 _) (pow_nonneg hb0 _)
        nlinarith
  have hsum : Summable F := hsum_abs.of_abs
  refine ⟨hsum, ?_⟩
  rw [hsum.tsum_prod]
  have hinner_val : ∀ e₁ : ℕ, (∑' e₂ : ℕ, F (e₁, e₂)) =
      if e₁ = 0 then 1 else c * a ^ e₁ * (b / (1 - b)) := by
    intro e₁
    have hinner_sum : Summable fun e₂ : ℕ ↦ F (e₁, e₂) := hsum.prod_factor e₁
    cases e₁ with
    | zero =>
      simp only [↓reduceIte]
      rw [hinner_sum.tsum_eq_zero_add, h00]
      have h0 : (∑' e₂ : ℕ, F (0, e₂ + 1)) = 0 := by simp [h_0r]
      rw [h0, add_zero]
    | succ e₁ =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [hinner_sum.tsum_eq_zero_add, h_l0 e₁, zero_add]
      calc ∑' e₂ : ℕ, F (e₁ + 1, e₂ + 1)
          = ∑' e₂ : ℕ, (c * a ^ (e₁ + 1) * b) * b ^ e₂ :=
            tsum_congr fun e₂ ↦ by rw [h_pos e₁ e₂, pow_succ']; ring
        _ = (c * a ^ (e₁ + 1) * b) * ∑' e₂ : ℕ, b ^ e₂ := tsum_mul_left
        _ = (c * a ^ (e₁ + 1) * b) * (1 - b)⁻¹ := by rw [tsum_geometric_of_lt_one hb0 hb1]
        _ = c * a ^ (e₁ + 1) * (b / (1 - b)) := by ring
  rw [tsum_congr hinner_val]
  have hres := summable_and_tsum_nat_of_zero_and_geom
    (F := fun e₁ : ℕ ↦ if e₁ = 0 then (1 : ℝ) else c * a ^ e₁ * (b / (1 - b)))
    (c := c * (b / (1 - b))) (a := a) ha0 ha1 (by simp)
    (fun k ↦ by simp only [Nat.succ_ne_zero, ↓reduceIte]; ring)
  rw [hres.2]
  ring

/-- Elementary polynomial-vs-exponential bound: for any `1 < b`, there exists `C ≥ 0` such that
`(n + 1)^2 ≤ C * b^n` for all `n : ℕ`. -/
lemma exists_sq_le_mul_pow {b : ℝ} (hb : 1 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ((n : ℝ) + 1) ^ 2 ≤ C * b ^ n := by
  have hb0 : 0 ≤ b := by linarith
  have hsqrt_gt : 1 < Real.sqrt b := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hb
  set s := Real.sqrt b - 1
  have hs_pos : 0 < s := by linarith
  refine ⟨(1 + 1 / s) ^ 2, by positivity, fun n ↦ ?_⟩
  have hbern : 1 + (n : ℝ) * s ≤ (Real.sqrt b) ^ n := by
    have h1 := one_add_mul_le_pow (a := s) (by linarith) n
    simpa [s] using h1
  have hlin : (n : ℝ) + 1 ≤ (1 + 1 / s) * (Real.sqrt b) ^ n := by
    have hpow_ge : 1 ≤ (Real.sqrt b) ^ n := one_le_pow₀ hsqrt_gt.le
    have hn_le : (n : ℝ) ≤ (1 / s) * (Real.sqrt b) ^ n := by
      have h1 : (n : ℝ) * s ≤ (Real.sqrt b) ^ n := by linarith
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hs_pos]
      exact h1
    linarith
  have hsq : ((n : ℝ) + 1) ^ 2 ≤ ((1 + 1 / s) * (Real.sqrt b) ^ n) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hlin 2
  have hpow_sq : ((Real.sqrt b) ^ n) ^ 2 = b ^ n := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hb0]
  calc ((n : ℝ) + 1) ^ 2
      ≤ ((1 + 1 / s) * (Real.sqrt b) ^ n) ^ 2 := hsq
    _ = (1 + 1 / s) ^ 2 * ((Real.sqrt b) ^ n) ^ 2 := mul_pow _ _ 2
    _ = (1 + 1 / s) ^ 2 * b ^ n := by rw [hpow_sq]

end AbelAndGeom

section MainTermM1

variable {F : Type*} [Field F] [Finite F]

/-- Main-term contribution `M₁` coming from `T₁` (and identically `T₂`) in the Symmetric Vaughan
decomposition at cutoff `L`. -/
noncomputable def M1Term (L n : ℕ) (h : F[X]) : ℝ :=
  ∑ da ∈ Finset.range (L + 1),
    ∑ a ∈ (monicOfDegree_finite (F := F) da).toFinset,
      if IsCoprime a h then
        (moebius a : ℝ) * ((n : ℝ) - (da : ℝ)) / (polyTotient a : ℝ) * (Nat.card F : ℝ) ^ n
      else 0

/-- Local arithmetic function `f_M1(a) = 1_{(a, h)=1} μ(a) / φ(a)`. -/
noncomputable def fM1 (h a : F[X]) : ℝ :=
  if IsCoprime a h then (moebius a : ℝ) / (polyTotient a : ℝ) else 0

/-- Degree-`d` sum `c_M1(d) = ∑_{a ∈ ℳ_d} f_M1(a)`. -/
noncomputable def cM1 (h : F[X]) (d : ℕ) : ℝ :=
  ∑ a ∈ (monicOfDegree_finite (F := F) d).toFinset, fM1 h a

/-- Dirichlet convolution `g_M1(m) = ∑_{a ∣ m} f_M1(a) / ‖m / a‖`. -/
noncomputable def gM1 (h m : F[X]) : ℝ :=
  ∑ a ∈ monicDivisors m, fM1 h a / ‖m / a‖

/-- Cumulative sum `G_M1(d) = ∑_{m ∈ ℳ_d} g_M1(m)`. -/
noncomputable def GM1 (h : F[X]) (d : ℕ) : ℝ :=
  ∑ m ∈ (monicOfDegree_finite (F := F) d).toFinset, gM1 h m

lemma M1Term_eq_mul_pow (L n : ℕ) (h : F[X]) :
    M1Term (F := F) L n h =
      (∑ da ∈ Finset.range (L + 1), ((n : ℝ) - (da : ℝ)) * cM1 h da) *
        (Nat.card F : ℝ) ^ n := by
  rw [M1Term, Finset.sum_mul]
  refine Finset.sum_congr rfl fun da _ ↦ ?_
  rw [cM1, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [fM1]
  split_ifs <;> ring

lemma GM1_eq_sum_cM1 (h : F[X]) (d : ℕ) :
    GM1 h d = ∑ k ∈ Finset.range (d + 1), cM1 h k := by
  rw [GM1]
  have h1 := sum_monicOfDegree_sum_monicDivisors (F := F) d (fun a b ↦ fM1 h a / ‖b‖)
  change ∑ m ∈ (monicOfDegree_finite (F := F) d).toFinset,
      ∑ a ∈ monicDivisors m, fM1 h a / ‖m / a‖ = _
  rw [h1]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [cM1]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hqpos : (0 : ℝ) < (Nat.card F : ℝ) ^ (d - k) :=
    pow_pos (Nat.cast_pos.mpr Nat.card_pos) _
  have hb : ∀ b ∈ (monicOfDegree_finite (F := F) (d - k)).toFinset,
      fM1 h a / ‖b‖ = fM1 h a / (Nat.card F : ℝ) ^ (d - k) := by
    intro b hb
    rw [Set.Finite.mem_toFinset] at hb
    rw [norm_eq_pow_natDegree hb.1.ne_zero, hb.2]
  rw [Finset.sum_congr rfl hb, Finset.sum_const, nsmul_eq_mul, card_monicOfDegree_toFinset,
    Nat.cast_pow]
  field_simp [hqpos.ne']

omit [Finite F] in
lemma fM1_one (h : F[X]) : fM1 h 1 = 1 := by
  simp [fM1, isCoprime_one_left, polyTotient_one]

omit [Finite F] in
lemma fM1_mul_of_isRelPrime (h : F[X]) {a b : F[X]} (hab : IsRelPrime a b) :
    fM1 h (a * b) = fM1 h a * fM1 h b := by
  have hcop_ab : IsCoprime a b := isCoprime_iff_isRelPrime_poly.mpr hab
  rw [fM1, fM1, fM1, IsCoprime.mul_left_iff]
  by_cases ha : IsCoprime a h <;> by_cases hb : IsCoprime b h
  · simp only [ha, hb, and_self, ↓reduceIte, hab.moebius_mul,
      polyTotient_mul_of_isCoprime hcop_ab]
    push_cast
    ring
  · simp [ha, hb]
  · simp [ha, hb]
  · simp [ha, hb]

lemma gM1_one (h : F[X]) : gM1 h 1 = 1 := by
  rw [gM1, monicDivisors_one, Finset.sum_singleton, EuclideanDomain.div_self one_ne_zero,
    fM1_one, norm_eq_pow_natDegree one_ne_zero, Polynomial.natDegree_one, pow_zero, div_one]

lemma norm_mul_of_ne_zero {a b : F[X]} (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖a * b‖ = ‖a‖ * ‖b‖ := by
  rw [norm_eq_pow_natDegree (mul_ne_zero ha hb), norm_eq_pow_natDegree ha,
    norm_eq_pow_natDegree hb, Polynomial.natDegree_mul ha hb, pow_add]

lemma gM1_mul_of_isRelPrime (h : F[X]) {a b : F[X]} (ha : a.Monic) (hb : b.Monic)
    (hab : IsRelPrime a b) :
    gM1 h (a * b) = gM1 h a * gM1 h b := by
  rw [gM1, gM1, gM1, sum_monicDivisors_mul_of_isRelPrime ha hb hab, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  rw [mem_monicDivisors ha.ne_zero] at hu
  rw [mem_monicDivisors hb.ne_zero] at hv
  have huv_rel : IsRelPrime u v := (hab.of_dvd_left hu.2).of_dvd_right hv.2
  have hdiv : (a * b) / (u * v) = (a / u) * (b / v) := by
    apply mul_left_cancel₀ (mul_ne_zero hu.1.ne_zero hv.1.ne_zero)
    rw [EuclideanDomain.mul_div_cancel' (mul_ne_zero hu.1.ne_zero hv.1.ne_zero)
      (mul_dvd_mul hu.2 hv.2)]
    calc a * b
        = (u * (a / u)) * (v * (b / v)) := by
          rw [EuclideanDomain.mul_div_cancel' hu.1.ne_zero hu.2,
            EuclideanDomain.mul_div_cancel' hv.1.ne_zero hv.2]
      _ = u * v * (a / u * (b / v)) := by ring
  have hau_ne : a / u ≠ 0 := (monic_div_of_dvd ha hu.1 hu.2).ne_zero
  have hbv_ne : b / v ≠ 0 := (monic_div_of_dvd hb hv.1 hv.2).ne_zero
  rw [fM1_mul_of_isRelPrime h huv_rel, hdiv, norm_mul_of_ne_zero hau_ne hbv_ne]
  ring

lemma gM1_eq_finsuppProd (h : F[X]) (e : primes F →₀ ℕ) :
    gM1 h (monicEquivFinsupp.symm e).1 =
      finsuppProd (fun (P : primes F) (k : ℕ) ↦ gM1 h ((P : F[X]) ^ k)) e := by
  induction e using Finsupp.induction with
  | zero =>
    rw [finsuppProd_zero]
    change gM1 h (∏ P ∈ (0 : primes F →₀ ℕ).support, (P : F[X]) ^ (0 : primes F →₀ ℕ) P) = 1
    simp [gM1_one]
  | single_add P k e hP hk ih =>
    have he_eq : (monicEquivFinsupp.symm (Finsupp.single P k + e)).1 =
        (P : F[X]) ^ k * (monicEquivFinsupp.symm e).1 := by
      simp only [monicEquivFinsupp_symm_apply]
      rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
      congr 1
      exact Finsupp.prod_single_index (h := fun (Q : primes F) (m : ℕ) ↦ (Q : F[X]) ^ m)
        (pow_zero _)
    have hrel : IsRelPrime ((P : F[X]) ^ k) (monicEquivFinsupp.symm e).1 := by
      refine (P.2.2.isRelPrime_iff_not_dvd.mpr fun hdvd ↦ hP ?_).pow_left
      rw [monicEquivFinsupp_symm_apply, Finsupp.prod] at hdvd
      obtain ⟨Q, hQmem, hPQ⟩ := P.2.2.prime.exists_mem_finset_dvd hdvd
      have hPQ' : (P : F[X]) ∣ (Q : F[X]) := P.2.2.prime.dvd_of_dvd_pow hPQ
      have hEq : (P : F[X]) = Q :=
        Polynomial.eq_of_monic_of_associated P.2.1 Q.2.1 (P.2.2.associated_of_dvd Q.2.2 hPQ')
      rwa [Subtype.ext hEq]
    rw [he_eq, gM1_mul_of_isRelPrime h (P.2.1.pow k) (monicEquivFinsupp.symm e).2 hrel, ih]
    have h0 : ∀ Q : primes F, gM1 h ((Q : F[X]) ^ 0) = 1 := fun _ ↦ by
      rw [pow_zero]; exact gM1_one h
    have hsub : (Finsupp.single P k + e).support ⊆ insert P e.support := by
      intro Q hQ
      have hmem := Finsupp.support_add hQ
      rw [Finset.mem_union] at hmem
      rcases hmem with h1 | h2
      · have hQP : Q = P := Finset.mem_singleton.mp (Finsupp.support_single_subset h1)
        exact hQP ▸ Finset.mem_insert_self P e.support
      · exact Finset.mem_insert_of_mem h2
    rw [finsuppProd_eq_prod_of_support_subset (φ := fun (Q : primes F) (m : ℕ) ↦ gM1 h ((Q : F[X]) ^ m)) h0 hsub,
      Finset.prod_insert hP, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.notMem_support_iff.mp hP, add_zero,
      finsuppProd_eq_prod_of_support_subset (φ := fun (Q : primes F) (m : ℕ) ↦ gM1 h ((Q : F[X]) ^ m)) h0 Finset.Subset.rfl]
    congr 1
    refine Finset.prod_congr rfl fun Q hQ ↦ ?_
    have hQP : P ≠ Q := fun hEq ↦ hP (hEq ▸ hQ)
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hQP.symm, zero_add]

lemma gM1_prime_pow (h : F[X]) (P : primes F) {k : ℕ} (hk : 1 ≤ k) :
    gM1 h ((P : F[X]) ^ k) =
      if (P : F[X]) ∣ h then ‖P‖⁻¹ ^ k else -(‖P‖⁻¹ ^ k / (‖P‖ - 1)) := by
  have hP : (P : F[X]) ∈ primes F := P.2
  rw [gM1, monicDivisors_prime_pow hP k,
    Finset.sum_image (fun _ _ _ _ hEq ↦ pow_injOn_primes hP hEq)]
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have hrest : ∑ j ∈ Finset.range k',
      fM1 h ((P : F[X]) ^ (j + 1 + 1)) / ‖(P : F[X]) ^ (k' + 1) / (P : F[X]) ^ (j + 1 + 1)‖ =
      0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hmu0 : moebius ((P : F[X]) ^ (j + 1 + 1)) = 0 := by
      refine moebius_of_not_squarefree fun hsq ↦ ?_
      have hP2 : (P : F[X]) * (P : F[X]) ∣ (P : F[X]) ^ (j + 1 + 1) := by
        rw [← sq]; exact pow_dvd_pow _ (by omega)
      exact hP.2.not_isUnit (hsq _ hP2)
    simp [fM1, hmu0]
  rw [hrest, zero_add, pow_zero, pow_one, fM1_one]
  have hdiv1 : (P : F[X]) ^ (k' + 1) / 1 = (P : F[X]) ^ (k' + 1) := by
    apply mul_left_cancel₀ one_ne_zero
    rw [EuclideanDomain.mul_div_cancel' one_ne_zero (one_dvd _), one_mul]
  have hdivP : (P : F[X]) ^ (k' + 1) / (P : F[X]) = (P : F[X]) ^ k' := by
    apply mul_left_cancel₀ hP.1.ne_zero
    rw [EuclideanDomain.mul_div_cancel' hP.1.ne_zero (dvd_pow_self _ (Nat.succ_ne_zero k')),
      pow_succ']
  have hnorm_pow : ∀ m : ℕ, ‖(P : F[X]) ^ m‖ = ‖P‖ ^ m := fun m ↦ by
    change ‖(P : F[X]) ^ m‖ = ‖(P : F[X])‖ ^ m
    rw [norm_eq_pow_natDegree (hP.1.pow m).ne_zero, norm_eq_pow_natDegree hP.1.ne_zero,
      Polynomial.natDegree_pow, mul_comm, pow_mul]
  rw [hdiv1, hdivP, hnorm_pow (k' + 1), hnorm_pow k']
  have hPnorm_pos : (0 : ℝ) < ‖P‖ := by linarith [two_le_norm_primes P]
  have hPsub_pos : (0 : ℝ) < ‖P‖ - 1 := by linarith [two_le_norm_primes P]
  by_cases hPh : (P : F[X]) ∣ h
  · have hncop : ¬ IsCoprime (P : F[X]) h := fun hcop ↦
      hP.2.not_isUnit (hcop.isRelPrime (dvd_refl _) hPh)
    simp only [hPh, ↓reduceIte, fM1, hncop, zero_div, zero_add, one_div, inv_pow]
  · have hcop : IsCoprime (P : F[X]) h :=
      isCoprime_iff_isRelPrime_poly.mpr (hP.2.isRelPrime_iff_not_dvd.mpr hPh)
    simp only [hPh, ↓reduceIte, fM1, hcop, hP.2.moebius_eq, polyTotient_prime hP]
    have hq_ge : 1 ≤ Nat.card F ^ (P : F[X]).natDegree :=
      Nat.one_le_pow _ _ Nat.card_pos
    have hphi_cast : ((Nat.card F ^ (P : F[X]).natDegree - 1 : ℕ) : ℝ) = ‖P‖ - 1 := by
      rw [Nat.cast_sub hq_ge, Nat.cast_pow, Nat.cast_one]
      change (Nat.card F : ℝ) ^ (P : F[X]).natDegree - 1 = ‖(P : F[X])‖ - 1
      rw [norm_eq_pow_natDegree hP.1.ne_zero]
    rw [hphi_cast, Int.cast_neg, Int.cast_one, inv_pow, pow_succ']
    field_simp [hPnorm_pos.ne', hPsub_pos.ne']
    ring

lemma tsum_gM1_prime_pow (h : F[X]) (P : primes F) :
    Summable (fun k : ℕ ↦ gM1 h ((P : F[X]) ^ k)) ∧
    ∑' k : ℕ, gM1 h ((P : F[X]) ^ k) = singularFactor h P := by
  have hP2 : (2 : ℝ) ≤ ‖P‖ := two_le_norm_primes P
  have hinv0 : (0 : ℝ) ≤ ‖P‖⁻¹ := by positivity
  have hinv1 : ‖P‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have h0 : gM1 h ((P : F[X]) ^ 0) = 1 := by rw [pow_zero]; exact gM1_one h
  have hPpos : (0 : ℝ) < ‖P‖ := by linarith
  have hPsub : (0 : ℝ) < ‖P‖ - 1 := by linarith
  have h1sub : 1 - ‖P‖⁻¹ = (‖P‖ - 1) / ‖P‖ := by field_simp [hPpos.ne']
  rw [singularFactor_eq_ite]
  by_cases hPh : (P : F[X]) ∣ h
  · simp only [hPh, ↓reduceIte]
    have hres := summable_and_tsum_nat_of_zero_and_geom (F := fun k ↦ gM1 h ((P : F[X]) ^ k))
      (c := 1) (a := ‖P‖⁻¹) hinv0 hinv1 h0 fun k ↦ by
        simp only [gM1_prime_pow h P (Nat.succ_le_succ (Nat.zero_le k)), hPh, ↓reduceIte, one_mul]
    refine ⟨hres.1, ?_⟩
    rw [hres.2, h1sub]
    field_simp [hPpos.ne', hPsub.ne']
    ring
  · simp only [hPh, ↓reduceIte]
    have hres := summable_and_tsum_nat_of_zero_and_geom (F := fun k ↦ gM1 h ((P : F[X]) ^ k))
      (c := -(1 / (‖P‖ - 1))) (a := ‖P‖⁻¹) hinv0 hinv1 h0 fun k ↦ by
        simp only [gM1_prime_pow h P (Nat.succ_le_succ (Nat.zero_le k)), hPh, ↓reduceIte]
        rw [pow_succ']
        ring
    refine ⟨hres.1, ?_⟩
    rw [hres.2, h1sub]
    field_simp [hPpos.ne', hPsub.ne']
    ring

lemma tsum_abs_gM1_prime_pow_mul_pow (h : F[X]) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < Nat.card F)
    (P : primes F) :
    Summable (fun k : ℕ ↦ |gM1 h ((P : F[X]) ^ k)| * r ^ (k * (P : F[X]).natDegree)) ∧
    ∑' k : ℕ, |gM1 h ((P : F[X]) ^ k)| * r ^ (k * (P : F[X]).natDegree) =
      1 + eulerTail h r P := by
  have hP2 : (2 : ℝ) ≤ ‖P‖ := two_le_norm_primes P
  have hPpos : (0 : ℝ) < ‖P‖ := by linarith
  have hPsub : (0 : ℝ) < ‖P‖ - 1 := by linarith
  have hnorm : ‖P‖ = (Nat.card F : ℝ) ^ (P : F[X]).natDegree := by
    change ‖(P : F[X])‖ = (Nat.card F : ℝ) ^ (P : F[X]).natDegree
    exact norm_eq_pow_natDegree (primes_ne_zero P)
  set a : ℝ := r ^ (P : F[X]).natDegree / ‖P‖
  have ha0 : 0 ≤ a := div_nonneg (pow_nonneg hr0 _) hPpos.le
  have ha1 : a < 1 := by
    rw [div_lt_one hPpos, hnorm]
    exact pow_lt_pow_left₀ hr hr0 (primes_natDegree_pos P).ne'
  have hPr_sub : (0 : ℝ) < ‖P‖ - r ^ (P : F[X]).natDegree := by
    rw [hnorm]
    linarith [pow_lt_pow_left₀ hr hr0 (primes_natDegree_pos P).ne']
  have h1suba : 1 - a = (‖P‖ - r ^ (P : F[X]).natDegree) / ‖P‖ := by
    simp only [a]; field_simp [hPpos.ne']
  have h0 : |gM1 h ((P : F[X]) ^ 0)| * r ^ (0 * (P : F[X]).natDegree) = 1 := by
    rw [pow_zero, zero_mul, pow_zero, mul_one, gM1_one, abs_one]
  have hpow_mul : ∀ k : ℕ, ‖P‖⁻¹ ^ k * r ^ (k * (P : F[X]).natDegree) = a ^ k := fun k ↦ by
    rw [mul_comm k, pow_mul, ← mul_pow, inv_mul_eq_div]
  rw [eulerTail]
  by_cases hPh : (P : F[X]) ∣ h
  · simp only [hPh, ↓reduceIte]
    have hres := summable_and_tsum_nat_of_zero_and_geom
      (F := fun k ↦ |gM1 h ((P : F[X]) ^ k)| * r ^ (k * (P : F[X]).natDegree))
      (c := 1) (a := a) ha0 ha1 h0 fun k ↦ by
        simp only [gM1_prime_pow h P (Nat.succ_le_succ (Nat.zero_le k)), hPh, ↓reduceIte,
          abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hPpos.le) _), one_mul, hpow_mul]
    refine ⟨hres.1, ?_⟩
    rw [hres.2, h1suba]
    simp only [a]
    field_simp [hPpos.ne', hPr_sub.ne']
  · simp only [hPh, ↓reduceIte]
    have hres := summable_and_tsum_nat_of_zero_and_geom
      (F := fun k ↦ |gM1 h ((P : F[X]) ^ k)| * r ^ (k * (P : F[X]).natDegree))
      (c := 1 / (‖P‖ - 1)) (a := a) ha0 ha1 h0 fun k ↦ by
        simp only [gM1_prime_pow h P (Nat.succ_le_succ (Nat.zero_le k)), hPh, ↓reduceIte, abs_neg,
          abs_of_nonneg (div_nonneg (pow_nonneg (inv_nonneg.mpr hPpos.le) _) hPsub.le)]
        calc ‖P‖⁻¹ ^ (k + 1) / (‖P‖ - 1) * r ^ ((k + 1) * (P : F[X]).natDegree)
            = 1 / (‖P‖ - 1) * (‖P‖⁻¹ ^ (k + 1) * r ^ ((k + 1) * (P : F[X]).natDegree)) := by ring
          _ = 1 / (‖P‖ - 1) * a ^ (k + 1) := by rw [hpow_mul]
    refine ⟨hres.1, ?_⟩
    rw [hres.2, h1suba]
    simp only [a]
    field_simp [hPpos.ne', hPr_sub.ne', hPsub.ne']

lemma summable_abs_gM1_mul_pow {h : F[X]} (hh : h ≠ 0) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < Nat.card F) :
    Summable fun m : {m : F[X] // m.Monic} ↦ |gM1 h m.1| * r ^ m.1.natDegree := by
  let φ : primes F → ℕ → ℝ :=
    fun P k ↦ |gM1 h ((P : F[X]) ^ k)| * r ^ (k * (P : F[X]).natDegree)
  have h0 : ∀ P : primes F, φ P 0 = 1 := fun P ↦ by
    simp [φ, gM1_one]
  have hnonneg : ∀ P k, 0 ≤ φ P k := fun P k ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hr0 _)
  have habs : ∀ P : primes F, Summable fun k : ℕ ↦ |φ P k| := fun P ↦ by
    have h1 := (tsum_abs_gM1_prime_pow_mul_pow h hr0 hr P).1
    exact h1.congr fun k ↦ (abs_of_nonneg (hnonneg P k)).symm
  have htail : Summable fun P : primes F ↦ (∑' k : ℕ, |φ P k|) - 1 := by
    refine (summable_eulerTail hh hr0 hr).congr fun P ↦ ?_
    have h2 := (tsum_abs_gM1_prime_pow_mul_pow h hr0 hr P).2
    have habs_eq : (∑' k : ℕ, |φ P k|) = ∑' k : ℕ, φ P k :=
      tsum_congr fun k ↦ abs_of_nonneg (hnonneg P k)
    rw [habs_eq]
    linarith
  have hsum_e : Summable fun e : primes F →₀ ℕ ↦ |finsuppProd φ e| :=
    summable_abs_finsuppProd h0 habs htail
  have hcongr : ∀ e : primes F →₀ ℕ,
      |finsuppProd φ e| =
        |gM1 h (monicEquivFinsupp.symm e).1| * r ^ (monicEquivFinsupp.symm e).1.natDegree := by
    intro e
    have he_nonneg : 0 ≤ finsuppProd φ e :=
      Finset.prod_nonneg fun P _ ↦ hnonneg P (e P)
    rw [abs_of_nonneg he_nonneg, finsuppProd, gM1_eq_finsuppProd h e, finsuppProd,
      Finsupp.prod, Finsupp.prod, Finset.abs_prod, monicEquivFinsupp_symm_natDegree, Finsupp.sum,
      ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  have hsum_e' : Summable fun e : primes F →₀ ℕ ↦
      |gM1 h (monicEquivFinsupp.symm e).1| * r ^ (monicEquivFinsupp.symm e).1.natDegree :=
    hsum_e.congr hcongr
  exact (hsum_e'.comp_injective monicEquivFinsupp.injective).congr fun m ↦ by
    simp only [Function.comp_apply, Equiv.symm_apply_apply]

lemma summable_and_tsum_GM1_eq_singularSeries {h : F[X]} (hh : h ≠ 0) :
    Summable (GM1 (F := F) h) ∧ ∑' d : ℕ, GM1 (F := F) h d = 𝔖_q h := by
  have hq_gt : (1 : ℝ) < Nat.card F := by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card F)
  let φ : primes F → ℕ → ℝ := fun P k ↦ gM1 h ((P : F[X]) ^ k)
  have h0 : ∀ P : primes F, φ P 0 = 1 := fun P ↦ by simp [φ, gM1_one]
  have habs : ∀ P : primes F, Summable fun k : ℕ ↦ |φ P k| := fun P ↦ by
    have h1 := (tsum_abs_gM1_prime_pow_mul_pow h (r := 1) zero_le_one hq_gt P).1
    simpa [φ] using h1
  have htail : Summable fun P : primes F ↦ (∑' k : ℕ, |φ P k|) - 1 := by
    refine (summable_eulerTail hh (r := 1) zero_le_one hq_gt).congr fun P ↦ ?_
    have h2 := (tsum_abs_gM1_prime_pow_mul_pow h (r := 1) zero_le_one hq_gt P).2
    simp only [one_pow, mul_one] at h2
    change eulerTail h 1 P = (∑' k : ℕ, |gM1 h ((P : F[X]) ^ k)|) - 1
    linarith
  have hsum_e : Summable fun e : primes F →₀ ℕ ↦ finsuppProd φ e :=
    (summable_abs_finsuppProd h0 habs htail).of_abs
  have hsum_m : Summable fun m : {m : F[X] // m.Monic} ↦ gM1 h m.1 := by
    have h1 : Summable fun e : primes F →₀ ℕ ↦ gM1 h (monicEquivFinsupp.symm e).1 :=
      hsum_e.congr fun e ↦ (gM1_eq_finsuppProd h e).symm
    exact (h1.comp_injective monicEquivFinsupp.injective).congr fun m ↦ by
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
  have hdeg := summable_and_tsum_monicPoly_by_degree hsum_m
  refine ⟨hdeg.1, ?_⟩
  calc ∑' d : ℕ, GM1 (F := F) h d
      = ∑' m : {m : F[X] // m.Monic}, gM1 h m.1 := hdeg.2
    _ = ∑' e : primes F →₀ ℕ, gM1 h (monicEquivFinsupp.symm e).1 :=
        (Equiv.tsum_eq monicEquivFinsupp.symm (fun m ↦ gM1 h m.1)).symm
    _ = ∑' e : primes F →₀ ℕ, finsuppProd φ e := tsum_congr (gM1_eq_finsuppProd h)
    _ = ∏' P : primes F, ∑' k : ℕ, φ P k := tsum_finsuppProd_eq_tprod h0 habs htail
    _ = ∏' P : primes F, singularFactor h P :=
        tprod_congr fun P ↦ (tsum_gM1_prime_pow h P).2
    _ = 𝔖_q h := by unfold 𝔖_q singularFactor; rfl

/-- General exponential convergence of `M₁` to `𝔖_q h * q ^ n` for any `1 ≤ r < |F|`. -/
theorem M1_sub_singularSeries_le_of_lt {h : F[X]} (hh : h ≠ 0) {r : ℝ}
    (hr1 : 1 ≤ r) (hr : r < Nat.card F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n L : ℕ, L ≤ n →
      |M1Term (F := F) L n h - 𝔖_q h * (Nat.card F : ℝ) ^ n| ≤
        C * ((n : ℝ) + 1) * (Nat.card F : ℝ) ^ n / r ^ L := by
  have hr0 : 0 ≤ r := by linarith
  have hrpos : 0 < r := by linarith
  have hsum_w := summable_abs_gM1_mul_pow hh hr0 hr
  have hdeg_w := summable_and_tsum_monicPoly_by_degree
    (f := fun m ↦ |gM1 h m| * r ^ m.natDegree) hsum_w
  set C : ℝ := ∑' m : {m : F[X] // m.Monic}, |gM1 h m.1| * r ^ m.1.natDegree
  have hC0 : 0 ≤ C := tsum_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hr0 _)
  have hGM1 := summable_and_tsum_GM1_eq_singularSeries (F := F) hh
  have hsum_abs_GM1 : Summable fun d : ℕ ↦ |GM1 (F := F) h d| := by
    refine hdeg_w.1.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun d ↦ ?_
    rw [GM1]
    calc |∑ m ∈ (monicOfDegree_finite (F := F) d).toFinset, gM1 h m|
        ≤ ∑ m ∈ (monicOfDegree_finite (F := F) d).toFinset, |gM1 h m| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ (monicOfDegree_finite (F := F) d).toFinset, |gM1 h m| * r ^ m.natDegree := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          exact le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hr1)
  refine ⟨C, hC0, fun n L hLn ↦ ?_⟩
  have hq_nonneg : (0 : ℝ) ≤ (Nat.card F : ℝ) ^ n := by positivity
  have hdiff_factor : M1Term (F := F) L n h - 𝔖_q h * (Nat.card F : ℝ) ^ n =
      ((∑ da ∈ Finset.range (L + 1), ((n : ℝ) - (da : ℝ)) * cM1 h da) - 𝔖_q h) *
        (Nat.card F : ℝ) ^ n := by
    rw [M1Term_eq_mul_pow]; ring
  rw [hdiff_factor, abs_mul, abs_of_nonneg hq_nonneg]
  -- Apply 1D Abel summation
  have habel := abel_sum_linear (cM1 (F := F) h) (n : ℝ) L
  simp_rw [← GM1_eq_sum_cM1 h] at habel
  have hsplit := hGM1.1.sum_add_tsum_nat_add L
  rw [hGM1.2] at hsplit
  have hsub_eq : (∑ da ∈ Finset.range (L + 1), ((n : ℝ) - (da : ℝ)) * cM1 h da) - 𝔖_q h =
      ((n : ℝ) - (L : ℝ)) * GM1 h L - ∑' d : ℕ, GM1 h (d + L) := by
    linarith
  have hshift_abs : Summable fun d : ℕ ↦ |GM1 (F := F) h (d + L)| :=
    (summable_nat_add_iff (f := fun d : ℕ ↦ |GM1 (F := F) h d|) L).mpr hsum_abs_GM1
  have htail_le : ∑' d : ℕ, |GM1 h (d + L)| ≤ C / r ^ L := by
    have hshift_w : Summable fun d : ℕ ↦
        ∑ m ∈ (monicOfDegree_finite (F := F) (d + L)).toFinset, |gM1 h m| * r ^ m.natDegree :=
      (summable_nat_add_iff (f := fun d : ℕ ↦
        ∑ m ∈ (monicOfDegree_finite (F := F) d).toFinset, |gM1 h m| * r ^ m.natDegree) L).mpr
        hdeg_w.1
    have hrL_pos : 0 < r ^ L := pow_pos hrpos L
    rw [le_div_iff₀ hrL_pos, mul_comm, ← tsum_mul_left]
    have hterm_le : ∀ d : ℕ, r ^ L * |GM1 h (d + L)| ≤
        ∑ m ∈ (monicOfDegree_finite (F := F) (d + L)).toFinset, |gM1 h m| * r ^ m.natDegree := by
      intro d
      rw [GM1]
      calc r ^ L * |∑ m ∈ (monicOfDegree_finite (F := F) (d + L)).toFinset, gM1 h m|
          ≤ r ^ L * ∑ m ∈ (monicOfDegree_finite (F := F) (d + L)).toFinset, |gM1 h m| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hrL_pos.le
        _ = ∑ m ∈ (monicOfDegree_finite (F := F) (d + L)).toFinset, |gM1 h m| * r ^ L := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ ∑ m ∈ (monicOfDegree_finite (F := F) (d + L)).toFinset, |gM1 h m| * r ^ m.natDegree := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            rw [Set.Finite.mem_toFinset] at hm
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1 (by rw [hm.2]; omega))
              (abs_nonneg _)
    calc ∑' d : ℕ, r ^ L * |GM1 h (d + L)|
        ≤ ∑' d : ℕ, ∑ m ∈ (monicOfDegree_finite (F := F) (d + L)).toFinset,
            |gM1 h m| * r ^ m.natDegree :=
          Summable.tsum_le_tsum hterm_le (hshift_abs.mul_left _) hshift_w
      _ ≤ ∑' d : ℕ, ∑ m ∈ (monicOfDegree_finite (F := F) d).toFinset,
            |gM1 h m| * r ^ m.natDegree := by
          have hsp := hdeg_w.1.sum_add_tsum_nat_add L
          have hfin_nn : 0 ≤ ∑ d ∈ Finset.range L,
              ∑ m ∈ (monicOfDegree_finite (F := F) d).toFinset, |gM1 h m| * r ^ m.natDegree :=
            Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
              mul_nonneg (abs_nonneg _) (pow_nonneg hr0 _)
          linarith
      _ = C := hdeg_w.2
  have hGL_le : |GM1 h L| ≤ C / r ^ L := by
    have h0le : |GM1 h (0 + L)| ≤ ∑' d : ℕ, |GM1 h (d + L)| :=
      hshift_abs.le_tsum 0 (fun _ _ ↦ abs_nonneg _)
    rw [zero_add] at h0le
    exact h0le.trans htail_le
  have htail_abs : |∑' d : ℕ, GM1 h (d + L)| ≤ C / r ^ L :=
    (abs_tsum_le_tsum_abs hshift_abs).trans htail_le
  have hnL_nn : (0 : ℝ) ≤ (n : ℝ) - (L : ℝ) := by
    have : (L : ℝ) ≤ (n : ℝ) := by exact_mod_cast hLn
    linarith
  have hcoeff_le : |(∑ da ∈ Finset.range (L + 1), ((n : ℝ) - (da : ℝ)) * cM1 h da) - 𝔖_q h| ≤
      C * ((n : ℝ) + 1) / r ^ L := by
    rw [hsub_eq]
    calc |((n : ℝ) - (L : ℝ)) * GM1 h L - ∑' d : ℕ, GM1 h (d + L)|
        ≤ |((n : ℝ) - (L : ℝ)) * GM1 h L| + |∑' d : ℕ, GM1 h (d + L)| := abs_sub _ _
      _ = ((n : ℝ) - (L : ℝ)) * |GM1 h L| + |∑' d : ℕ, GM1 h (d + L)| := by
          rw [abs_mul, abs_of_nonneg hnL_nn]
      _ ≤ ((n : ℝ) - (L : ℝ)) * (C / r ^ L) + (C / r ^ L) := by
          gcongr
      _ = C * ((n : ℝ) - (L : ℝ) + 1) / r ^ L := by ring
      _ ≤ C * ((n : ℝ) + 1) / r ^ L := by
          have hrL_pos : 0 < r ^ L := pow_pos hrpos L
          have h1 : (n : ℝ) - (L : ℝ) + 1 ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) L]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hC0) hrL_pos.le
  calc |(∑ da ∈ Finset.range (L + 1), ((n : ℝ) - (da : ℝ)) * cM1 h da) - 𝔖_q h| *
          (Nat.card F : ℝ) ^ n
      ≤ (C * ((n : ℝ) + 1) / r ^ L) * (Nat.card F : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right hcoeff_le hq_nonneg
    _ = C * ((n : ℝ) + 1) * (Nat.card F : ℝ) ^ n / r ^ L := by ring

/-- Helper: `q ^ n / (Real.sqrt q) ^ L = q ^ ((n : ℝ) - (L : ℝ) / 2)`. -/
lemma pow_div_sqrt_pow_eq_rpow {q : ℝ} (hq : 0 < q) (n L : ℕ) :
    q ^ n / (Real.sqrt q) ^ L = q ^ ((n : ℝ) - (L : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (q ^ (1 / 2 : ℝ)) L,
    ← Real.rpow_mul hq.le, ← Real.rpow_natCast q n, ← Real.rpow_sub hq]
  ring_nf

/-- Main-term convergence of `M₁` at `r = √q`:
`|M₁ - 𝔖_q h * q ^ n| ≤ C * (n + 1) * q ^ (n - L / 2)` for all `L ≤ n`. -/
theorem M1_sub_singularSeries_le {h : F[X]} (hh : h ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n L : ℕ, L ≤ n →
      |M1Term (F := F) L n h - 𝔖_q h * (Nat.card F : ℝ) ^ n| ≤
        C * ((n : ℝ) + 1) * (Nat.card F : ℝ) ^ ((n : ℝ) - (L : ℝ) / 2) := by
  set q : ℝ := (Nat.card F : ℝ)
  have hq2 : (2 : ℝ) ≤ q := by
    simp only [q]
    exact_mod_cast (Nat.succ_le_of_lt (Finite.one_lt_card : 1 < Nat.card F))
  have hqpos : 0 < q := by linarith
  have hr1 : 1 ≤ Real.sqrt q := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have hrlt : Real.sqrt q < q := by
    have h1 : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hqpos.le
    have h2 : 1 < Real.sqrt q := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
    nlinarith
  obtain ⟨C, hC0, hC⟩ := M1_sub_singularSeries_le_of_lt (F := F) hh hr1 hrlt
  refine ⟨C, hC0, fun n L hLn ↦ ?_⟩
  have h1 := hC n L hLn
  calc |M1Term (F := F) L n h - 𝔖_q h * q ^ n|
      ≤ C * ((n : ℝ) + 1) * q ^ n / (Real.sqrt q) ^ L := h1
    _ = C * ((n : ℝ) + 1) * (q ^ n / (Real.sqrt q) ^ L) := by ring
    _ = C * ((n : ℝ) + 1) * q ^ ((n : ℝ) - (L : ℝ) / 2) := by
        rw [pow_div_sqrt_pow_eq_rpow hqpos n L]

end MainTermM1

section MainTermT3AndRegion4A

variable {F : Type*} [Field F] [Finite F]

/-- Local 2-variable arithmetic function
`f_T3(a, c) = 1_{gcd(a, c) ∣ h} μ(a) μ(c) ‖gcd(a, c)‖ / (‖a‖ * ‖c‖)`. -/
noncomputable def fT3 (h a c : F[X]) : ℝ :=
  if EuclideanDomain.gcd a c ∣ h then
    (moebius a : ℝ) * (moebius c : ℝ) * ‖EuclideanDomain.gcd a c‖ / (‖a‖ * ‖c‖)
  else 0

/-- Degree-`(da, dc)` sum `b_T3(da, dc) = ∑_{a ∈ ℳ_da, c ∈ ℳ_dc} f_T3(a, c)`. -/
noncomputable def bT3 (h : F[X]) (da dc : ℕ) : ℝ :=
  ∑ a ∈ (monicOfDegree_finite (F := F) da).toFinset,
    ∑ c ∈ (monicOfDegree_finite (F := F) dc).toFinset, fT3 h a c

/-- 2-variable Dirichlet convolution
`k_T3(m₁, m₂) = ∑_{a ∣ m₁, c ∣ m₂} f_T3(a, c) / (‖m₁ / a‖ * ‖m₂ / c‖)`. -/
noncomputable def kT3 (h m₁ m₂ : F[X]) : ℝ :=
  ∑ a ∈ monicDivisors m₁, ∑ c ∈ monicDivisors m₂, fT3 h a c / (‖m₁ / a‖ * ‖m₂ / c‖)

/-- Cumulative 2D sum `K_T3(d₁, d₂) = ∑_{m₁ ∈ ℳ_{d₁}, m₂ ∈ ℳ_{d₂}} k_T3(m₁, m₂)`. -/
noncomputable def KT3 (h : F[X]) (d₁ d₂ : ℕ) : ℝ :=
  ∑ m₁ ∈ (monicOfDegree_finite (F := F) d₁).toFinset,
    ∑ m₂ ∈ (monicOfDegree_finite (F := F) d₂).toFinset, kT3 h m₁ m₂

omit [Finite F] in
lemma associated_gcd_comm (a c : F[X]) :
    Associated (EuclideanDomain.gcd a c) (EuclideanDomain.gcd c a) :=
  associated_of_dvd_dvd
    (EuclideanDomain.dvd_gcd (EuclideanDomain.gcd_dvd_right a c)
      (EuclideanDomain.gcd_dvd_left a c))
    (EuclideanDomain.dvd_gcd (EuclideanDomain.gcd_dvd_right c a)
      (EuclideanDomain.gcd_dvd_left c a))

lemma norm_eq_of_associated {x y : F[X]} (hxy : Associated x y) : ‖x‖ = ‖y‖ := by
  by_cases hx : x = 0
  · subst hx
    obtain ⟨u, hu⟩ := hxy
    have hy : y = 0 := by simpa using hu.symm
    subst hy; rfl
  · have hy : y ≠ 0 := by
      intro hy0
      subst hy0
      obtain ⟨u, hu⟩ := hxy.symm
      exact hx (by simpa using hu.symm)
    rw [norm_eq_pow_natDegree hx, norm_eq_pow_natDegree hy]
    congr 1
    exact le_antisymm (Polynomial.natDegree_le_of_dvd hxy.dvd hy)
      (Polynomial.natDegree_le_of_dvd hxy.symm.dvd hx)

lemma fT3_symm (h a c : F[X]) : fT3 h a c = fT3 h c a := by
  have hassoc := associated_gcd_comm a c
  have hdvd_iff : EuclideanDomain.gcd a c ∣ h ↔ EuclideanDomain.gcd c a ∣ h :=
    ⟨fun h1 ↦ hassoc.symm.dvd.trans h1, fun h2 ↦ hassoc.dvd.trans h2⟩
  rw [fT3, fT3]
  by_cases h1 : EuclideanDomain.gcd a c ∣ h
  · simp only [h1, hdvd_iff.mp h1, ↓reduceIte, norm_eq_of_associated hassoc]
    ring
  · simp only [h1, mt hdvd_iff.mpr h1, ↓reduceIte]

lemma kT3_symm (h m₁ m₂ : F[X]) : kT3 h m₁ m₂ = kT3 h m₂ m₁ := by
  rw [kT3, kT3, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  rw [fT3_symm h a c, mul_comm ‖m₁ / a‖ ‖m₂ / c‖]

lemma KT3_symm (h : F[X]) (d₁ d₂ : ℕ) : KT3 h d₁ d₂ = KT3 h d₂ d₁ := by
  rw [KT3, KT3, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m₂ _ ↦ Finset.sum_congr rfl fun m₁ _ ↦ kT3_symm h m₁ m₂

lemma KT3_eq_sum_bT3 (h : F[X]) (d₁ d₂ : ℕ) :
    KT3 h d₁ d₂ = ∑ k₁ ∈ Finset.range (d₁ + 1), ∑ k₂ ∈ Finset.range (d₂ + 1), bT3 h k₁ k₂ := by
  rw [KT3]
  -- Expand the inner `m₂` sum first, then the outer `m₁` sum
  have h1 : ∀ m₁ : F[X],
      ∑ m₂ ∈ (monicOfDegree_finite (F := F) d₂).toFinset, kT3 h m₁ m₂ =
        ∑ k₂ ∈ Finset.range (d₂ + 1),
          ∑ c ∈ (monicOfDegree_finite (F := F) k₂).toFinset,
            ∑ a ∈ monicDivisors m₁, fT3 h a c / ‖m₁ / a‖ := by
    intro m₁
    have hswap : ∀ m₂ : F[X], kT3 h m₁ m₂ =
        ∑ c ∈ monicDivisors m₂, (∑ a ∈ monicDivisors m₁, fT3 h a c / ‖m₁ / a‖) / ‖m₂ / c‖ := by
      intro m₂
      rw [kT3, Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ ↦ by ring
    simp_rw [hswap]
    rw [sum_monicOfDegree_sum_monicDivisors d₂
      (fun c b₂ ↦ (∑ a ∈ monicDivisors m₁, fT3 h a c / ‖m₁ / a‖) / ‖b₂‖)]
    refine Finset.sum_congr rfl fun k₂ _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    have hqpos : (0 : ℝ) < (Nat.card F : ℝ) ^ (d₂ - k₂) :=
      pow_pos (Nat.cast_pos.mpr Nat.card_pos) _
    have hb : ∀ b₂ ∈ (monicOfDegree_finite (F := F) (d₂ - k₂)).toFinset,
        (∑ a ∈ monicDivisors m₁, fT3 h a c / ‖m₁ / a‖) / ‖b₂‖ =
          (∑ a ∈ monicDivisors m₁, fT3 h a c / ‖m₁ / a‖) / (Nat.card F : ℝ) ^ (d₂ - k₂) := by
      intro b₂ hb₂
      rw [Set.Finite.mem_toFinset] at hb₂
      rw [norm_eq_pow_natDegree hb₂.1.ne_zero, hb₂.2]
    rw [Finset.sum_congr rfl hb, Finset.sum_const, nsmul_eq_mul, card_monicOfDegree_toFinset,
      Nat.cast_pow]
    field_simp [hqpos.ne']
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∑ k₂ ∈ Finset.range (d₂ + 1),
      ∑ m₁ ∈ (monicOfDegree_finite (F := F) d₁).toFinset,
        ∑ c ∈ (monicOfDegree_finite (F := F) k₂).toFinset,
          ∑ a ∈ monicDivisors m₁, fT3 h a c / ‖m₁ / a‖ =
      ∑ k₂ ∈ Finset.range (d₂ + 1), ∑ k₁ ∈ Finset.range (d₁ + 1), bT3 h k₁ k₂ := by
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    rw [Finset.sum_comm]
    have h3 : ∀ c ∈ (monicOfDegree_finite (F := F) k₂).toFinset,
        ∑ m₁ ∈ (monicOfDegree_finite (F := F) d₁).toFinset,
          ∑ a ∈ monicDivisors m₁, fT3 h a c / ‖m₁ / a‖ =
        ∑ k₁ ∈ Finset.range (d₁ + 1),
          ∑ a ∈ (monicOfDegree_finite (F := F) k₁).toFinset, fT3 h a c := by
      intro c _
      rw [sum_monicOfDegree_sum_monicDivisors d₁ (fun a b₁ ↦ fT3 h a c / ‖b₁‖)]
      refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      have hqpos : (0 : ℝ) < (Nat.card F : ℝ) ^ (d₁ - k₁) :=
        pow_pos (Nat.cast_pos.mpr Nat.card_pos) _
      have hb : ∀ b₁ ∈ (monicOfDegree_finite (F := F) (d₁ - k₁)).toFinset,
          fT3 h a c / ‖b₁‖ = fT3 h a c / (Nat.card F : ℝ) ^ (d₁ - k₁) := by
        intro b₁ hb₁
        rw [Set.Finite.mem_toFinset] at hb₁
        rw [norm_eq_pow_natDegree hb₁.1.ne_zero, hb₁.2]
      rw [Finset.sum_congr rfl hb, Finset.sum_const, nsmul_eq_mul, card_monicOfDegree_toFinset,
        Nat.cast_pow]
      field_simp [hqpos.ne']
    rw [Finset.sum_congr rfl h3, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [bT3, Finset.sum_comm]
  rw [h2, Finset.sum_comm]

omit [Finite F] in
lemma associated_gcd_mul_of_isRelPrime {u₁ v₁ u₂ v₂ : F[X]}
    (hrel : IsRelPrime (u₁ * u₂) (v₁ * v₂)) :
    Associated (EuclideanDomain.gcd (u₁ * v₁) (u₂ * v₂))
      (EuclideanDomain.gcd u₁ u₂ * EuclideanDomain.gcd v₁ v₂) := by
  set gu := EuclideanDomain.gcd u₁ u₂
  set gv := EuclideanDomain.gcd v₁ v₂
  set g := EuclideanDomain.gcd (u₁ * v₁) (u₂ * v₂)
  have h1 : gu * gv ∣ g :=
    EuclideanDomain.dvd_gcd
      (mul_dvd_mul (EuclideanDomain.gcd_dvd_left u₁ u₂) (EuclideanDomain.gcd_dvd_left v₁ v₂))
      (mul_dvd_mul (EuclideanDomain.gcd_dvd_right u₁ u₂) (EuclideanDomain.gcd_dvd_right v₁ v₂))
  have h2 : g ∣ gu * gv := by
    have hgu_rel : IsRelPrime (EuclideanDomain.gcd g u₁) (EuclideanDomain.gcd g v₁) :=
      ((hrel.of_dvd_left (dvd_mul_right u₁ u₂)).of_dvd_right (dvd_mul_right v₁ v₂)).of_dvd_left
        (EuclideanDomain.gcd_dvd_right g u₁) |>.of_dvd_right (EuclideanDomain.gcd_dvd_right g v₁)
    -- Show `g ∣ u₁ * v₁` and `g ∣ u₂ * v₂` imply `gcd g u₁ ∣ gu` and `gcd g v₁ ∣ gv`
    have hu1v1_rel : IsRelPrime u₁ v₁ :=
      (hrel.of_dvd_left (dvd_mul_right u₁ u₂)).of_dvd_right (dvd_mul_right v₁ v₂)
    have hu1v2_rel : IsRelPrime u₁ v₂ :=
      (hrel.of_dvd_left (dvd_mul_right u₁ u₂)).of_dvd_right (dvd_mul_left v₂ v₁)
    have hu2v1_rel : IsRelPrime u₂ v₁ :=
      (hrel.of_dvd_left (dvd_mul_left u₂ u₁)).of_dvd_right (dvd_mul_right v₁ v₂)
    obtain ⟨s, t, hst⟩ := isCoprime_iff_isRelPrime_poly.mpr hu1v1_rel
    have hgu1 : EuclideanDomain.gcd g u₁ ∣ gu := by
      refine EuclideanDomain.dvd_gcd (EuclideanDomain.gcd_dvd_right g u₁) ?_
      have h_dvd_u2v2 : EuclideanDomain.gcd g u₁ ∣ u₂ * v₂ :=
        (EuclideanDomain.gcd_dvd_left g u₁).trans (EuclideanDomain.gcd_dvd_right _ _)
      have hcop : IsRelPrime (EuclideanDomain.gcd g u₁) v₂ :=
        hu1v2_rel.of_dvd_left (EuclideanDomain.gcd_dvd_right g u₁)
      exact hcop.dvd_of_dvd_mul_right h_dvd_u2v2
    have hgv1 : EuclideanDomain.gcd g v₁ ∣ gv := by
      refine EuclideanDomain.dvd_gcd (EuclideanDomain.gcd_dvd_right g v₁) ?_
      have h_dvd_u2v2 : EuclideanDomain.gcd g v₁ ∣ u₂ * v₂ :=
        (EuclideanDomain.gcd_dvd_left g v₁).trans (EuclideanDomain.gcd_dvd_right _ _)
      have hcop : IsRelPrime (EuclideanDomain.gcd g v₁) u₂ :=
        hu2v1_rel.symm.of_dvd_left (EuclideanDomain.gcd_dvd_right g v₁)
      exact hcop.dvd_of_dvd_mul_left h_dvd_u2v2
    -- And `g ∣ gcd g u₁ * gcd g v₁` since `g ∣ u₁ * v₁` and `s * u₁ + t * v₁ = 1`
    have hg_dvd : g ∣ EuclideanDomain.gcd g u₁ * EuclideanDomain.gcd g v₁ := by
      have ha_eq : EuclideanDomain.gcd g u₁ =
          g * EuclideanDomain.gcdA g u₁ + u₁ * EuclideanDomain.gcdB g u₁ :=
        EuclideanDomain.gcd_eq_gcd_ab g u₁
      have hb_eq : EuclideanDomain.gcd g v₁ =
          g * EuclideanDomain.gcdA g v₁ + v₁ * EuclideanDomain.gcdB g v₁ :=
        EuclideanDomain.gcd_eq_gcd_ab g v₁
      have hgu1_dvd : g ∣ EuclideanDomain.gcd g u₁ * EuclideanDomain.gcd g v₁ := by
        rw [ha_eq, hb_eq]
        have hmul : (g * EuclideanDomain.gcdA g u₁ + u₁ * EuclideanDomain.gcdB g u₁) *
              (g * EuclideanDomain.gcdA g v₁ + v₁ * EuclideanDomain.gcdB g v₁) =
            g * (g * EuclideanDomain.gcdA g u₁ * EuclideanDomain.gcdA g v₁ +
              EuclideanDomain.gcdA g u₁ * v₁ * EuclideanDomain.gcdB g v₁ +
              u₁ * EuclideanDomain.gcdB g u₁ * EuclideanDomain.gcdA g v₁) +
            (u₁ * v₁) * (EuclideanDomain.gcdB g u₁ * EuclideanDomain.gcdB g v₁) := by ring
        rw [hmul]
        exact dvd_add (dvd_mul_right g _)
          ((EuclideanDomain.gcd_dvd_left (u₁ * v₁) (u₂ * v₂)).trans (dvd_mul_right _ _))
      exact hgu1_dvd
    exact hg_dvd.trans (mul_dvd_mul hgu1 hgv1)
  exact associated_of_dvd_dvd h2 h1

lemma fT3_one_one (h : F[X]) : fT3 h 1 1 = 1 := by
  have hg : Associated (EuclideanDomain.gcd (1 : F[X]) 1) 1 :=
    associated_of_dvd_dvd (EuclideanDomain.gcd_dvd_left 1 1)
      (EuclideanDomain.dvd_gcd (dvd_refl 1) (dvd_refl 1))
  have hdvd : EuclideanDomain.gcd (1 : F[X]) 1 ∣ h := hg.dvd.trans (one_dvd h)
  simp only [fT3, hdvd, ↓reduceIte, moebius_one, norm_eq_of_associated hg,
    norm_eq_pow_natDegree one_ne_zero, Polynomial.natDegree_one, pow_zero]
  norm_num

lemma fT3_mul_of_isRelPrime (h : F[X]) {u₁ v₁ u₂ v₂ : F[X]}
    (hu₁ : u₁ ≠ 0) (hv₁ : v₁ ≠ 0) (hu₂ : u₂ ≠ 0) (hv₂ : v₂ ≠ 0)
    (hrel : IsRelPrime (u₁ * u₂) (v₁ * v₂)) :
    fT3 h (u₁ * v₁) (u₂ * v₂) = fT3 h u₁ u₂ * fT3 h v₁ v₂ := by
  have hrel1 : IsRelPrime u₁ v₁ :=
    (hrel.of_dvd_left (dvd_mul_right u₁ u₂)).of_dvd_right (dvd_mul_right v₁ v₂)
  have hrel2 : IsRelPrime u₂ v₂ :=
    (hrel.of_dvd_left (dvd_mul_left u₂ u₁)).of_dvd_right (dvd_mul_left v₂ v₁)
  have hassoc := associated_gcd_mul_of_isRelPrime hrel
  set gu := EuclideanDomain.gcd u₁ u₂
  set gv := EuclideanDomain.gcd v₁ v₂
  have hgu_ne : gu ≠ 0 := fun h0 ↦ hu₁ (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left u₁ u₂))
  have hgv_ne : gv ≠ 0 := fun h0 ↦ hv₁ (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left v₁ v₂))
  have hguv_rel : IsRelPrime gu gv :=
    (hrel1.of_dvd_left (EuclideanDomain.gcd_dvd_left u₁ u₂)).of_dvd_right
      (EuclideanDomain.gcd_dvd_left v₁ v₂)
  have hdvd_iff : EuclideanDomain.gcd (u₁ * v₁) (u₂ * v₂) ∣ h ↔ gu ∣ h ∧ gv ∣ h := by
    constructor
    · intro hd
      have hmul : gu * gv ∣ h := hassoc.symm.dvd.trans hd
      exact ⟨(dvd_mul_right gu gv).trans hmul, (dvd_mul_left gv gu).trans hmul⟩
    · rintro ⟨h1, h2⟩
      exact hassoc.dvd.trans ((isCoprime_iff_isRelPrime_poly.mpr hguv_rel).mul_dvd h1 h2)
  rw [fT3, fT3, fT3]
  change (if EuclideanDomain.gcd (u₁ * v₁) (u₂ * v₂) ∣ h then _ else 0) =
    (if gu ∣ h then (moebius u₁ : ℝ) * (moebius u₂ : ℝ) * ‖gu‖ / (‖u₁‖ * ‖u₂‖) else 0) *
    (if gv ∣ h then (moebius v₁ : ℝ) * (moebius v₂ : ℝ) * ‖gv‖ / (‖v₁‖ * ‖v₂‖) else 0)
  by_cases h1 : gu ∣ h <;> by_cases h2 : gv ∣ h
  · simp only [hdvd_iff.mpr ⟨h1, h2⟩, h1, h2, ↓reduceIte,
      hrel1.moebius_mul, hrel2.moebius_mul, norm_eq_of_associated hassoc,
      norm_mul_of_ne_zero hgu_ne hgv_ne, norm_mul_of_ne_zero hu₁ hv₁,
      norm_mul_of_ne_zero hu₂ hv₂]
    push_cast
    ring
  · simp only [mt hdvd_iff.mp (by tauto), h1, h2, ↓reduceIte, mul_zero]
  · simp only [mt hdvd_iff.mp (by tauto), h1, h2, ↓reduceIte, zero_mul]
  · simp only [mt hdvd_iff.mp (by tauto), h1, h2, ↓reduceIte, zero_mul]

lemma kT3_one_one (h : F[X]) : kT3 h 1 1 = 1 := by
  rw [kT3, monicDivisors_one, Finset.sum_singleton, Finset.sum_singleton,
    EuclideanDomain.div_self one_ne_zero, fT3_one_one,
    norm_eq_pow_natDegree one_ne_zero, Polynomial.natDegree_one, pow_zero]
  norm_num

lemma kT3_mul_of_isRelPrime (h : F[X]) {a₁ b₁ a₂ b₂ : F[X]}
    (ha₁ : a₁.Monic) (hb₁ : b₁.Monic) (ha₂ : a₂.Monic) (hb₂ : b₂.Monic)
    (hrel : IsRelPrime (a₁ * a₂) (b₁ * b₂)) :
    kT3 h (a₁ * b₁) (a₂ * b₂) = kT3 h a₁ a₂ * kT3 h b₁ b₂ := by
  have hrel1 : IsRelPrime a₁ b₁ :=
    (hrel.of_dvd_left (dvd_mul_right a₁ a₂)).of_dvd_right (dvd_mul_right b₁ b₂)
  have hrel2 : IsRelPrime a₂ b₂ :=
    (hrel.of_dvd_left (dvd_mul_left a₂ a₁)).of_dvd_right (dvd_mul_left b₂ b₁)
  rw [kT3, kT3, kT3, sum_monicDivisors_mul_of_isRelPrime ha₁ hb₁ hrel1]
  have hinner : ∀ u₁ ∈ monicDivisors a₁, ∀ v₁ ∈ monicDivisors b₁,
      ∑ c ∈ monicDivisors (a₂ * b₂),
        fT3 h (u₁ * v₁) c / (‖a₁ * b₁ / (u₁ * v₁)‖ * ‖a₂ * b₂ / c‖) =
      ∑ u₂ ∈ monicDivisors a₂, ∑ v₂ ∈ monicDivisors b₂,
        (fT3 h u₁ u₂ / (‖a₁ / u₁‖ * ‖a₂ / u₂‖)) *
        (fT3 h v₁ v₂ / (‖b₁ / v₁‖ * ‖b₂ / v₂‖)) := by
    intro u₁ hu₁ v₁ hv₁
    rw [sum_monicDivisors_mul_of_isRelPrime ha₂ hb₂ hrel2]
    refine Finset.sum_congr rfl fun u₂ hu₂ ↦ Finset.sum_congr rfl fun v₂ hv₂ ↦ ?_
    rw [mem_monicDivisors ha₁.ne_zero] at hu₁
    rw [mem_monicDivisors hb₁.ne_zero] at hv₁
    rw [mem_monicDivisors ha₂.ne_zero] at hu₂
    rw [mem_monicDivisors hb₂.ne_zero] at hv₂
    have huv_rel : IsRelPrime (u₁ * u₂) (v₁ * v₂) :=
      (hrel.of_dvd_left (mul_dvd_mul hu₁.2 hu₂.2)).of_dvd_right (mul_dvd_mul hv₁.2 hv₂.2)
    have hdiv1 : a₁ * b₁ / (u₁ * v₁) = (a₁ / u₁) * (b₁ / v₁) := by
      apply mul_left_cancel₀ (mul_ne_zero hu₁.1.ne_zero hv₁.1.ne_zero)
      rw [EuclideanDomain.mul_div_cancel' (mul_ne_zero hu₁.1.ne_zero hv₁.1.ne_zero)
        (mul_dvd_mul hu₁.2 hv₁.2)]
      calc a₁ * b₁
          = (u₁ * (a₁ / u₁)) * (v₁ * (b₁ / v₁)) := by
            rw [EuclideanDomain.mul_div_cancel' hu₁.1.ne_zero hu₁.2,
              EuclideanDomain.mul_div_cancel' hv₁.1.ne_zero hv₁.2]
        _ = u₁ * v₁ * (a₁ / u₁ * (b₁ / v₁)) := by ring
    have hdiv2 : a₂ * b₂ / (u₂ * v₂) = (a₂ / u₂) * (b₂ / v₂) := by
      apply mul_left_cancel₀ (mul_ne_zero hu₂.1.ne_zero hv₂.1.ne_zero)
      rw [EuclideanDomain.mul_div_cancel' (mul_ne_zero hu₂.1.ne_zero hv₂.1.ne_zero)
        (mul_dvd_mul hu₂.2 hv₂.2)]
      calc a₂ * b₂
          = (u₂ * (a₂ / u₂)) * (v₂ * (b₂ / v₂)) := by
            rw [EuclideanDomain.mul_div_cancel' hu₂.1.ne_zero hu₂.2,
              EuclideanDomain.mul_div_cancel' hv₂.1.ne_zero hv₂.2]
        _ = u₂ * v₂ * (a₂ / u₂ * (b₂ / v₂)) := by ring
    rw [fT3_mul_of_isRelPrime h hu₁.1.ne_zero hv₁.1.ne_zero hu₂.1.ne_zero hv₂.1.ne_zero huv_rel,
      hdiv1, hdiv2,
      norm_mul_of_ne_zero (monic_div_of_dvd ha₁ hu₁.1 hu₁.2).ne_zero
        (monic_div_of_dvd hb₁ hv₁.1 hv₁.2).ne_zero,
      norm_mul_of_ne_zero (monic_div_of_dvd ha₂ hu₂.1 hu₂.2).ne_zero
        (monic_div_of_dvd hb₂ hv₂.1 hv₂.2).ne_zero]
    ring
  calc ∑ u₁ ∈ monicDivisors a₁, ∑ v₁ ∈ monicDivisors b₁,
        ∑ c ∈ monicDivisors (a₂ * b₂),
          fT3 h (u₁ * v₁) c / (‖a₁ * b₁ / (u₁ * v₁)‖ * ‖a₂ * b₂ / c‖)
      = ∑ u₁ ∈ monicDivisors a₁, ∑ v₁ ∈ monicDivisors b₁,
          ∑ u₂ ∈ monicDivisors a₂, ∑ v₂ ∈ monicDivisors b₂,
            (fT3 h u₁ u₂ / (‖a₁ / u₁‖ * ‖a₂ / u₂‖)) *
            (fT3 h v₁ v₂ / (‖b₁ / v₁‖ * ‖b₂ / v₂‖)) :=
        Finset.sum_congr rfl fun u₁ hu₁ ↦ Finset.sum_congr rfl fun v₁ hv₁ ↦ hinner u₁ hu₁ v₁ hv₁
    _ = (∑ u₁ ∈ monicDivisors a₁, ∑ u₂ ∈ monicDivisors a₂,
            fT3 h u₁ u₂ / (‖a₁ / u₁‖ * ‖a₂ / u₂‖)) *
        (∑ v₁ ∈ monicDivisors b₁, ∑ v₂ ∈ monicDivisors b₂,
            fT3 h v₁ v₂ / (‖b₁ / v₁‖ * ‖b₂ / v₂‖)) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
        rw [Finset.sum_comm]

lemma kT3_eq_finsuppProd (h : F[X]) (e : primes F →₀ (ℕ × ℕ)) :
    kT3 h (monicProdEquivFinsupp.symm e).1.1 (monicProdEquivFinsupp.symm e).2.1 =
      finsuppProd (fun (P : primes F) (p : ℕ × ℕ) ↦ kT3 h ((P : F[X]) ^ p.1) ((P : F[X]) ^ p.2)) e := by
  have h0 : ∀ P : primes F, kT3 h ((P : F[X]) ^ (0 : ℕ × ℕ).1) ((P : F[X]) ^ (0 : ℕ × ℕ).2) = 1 :=
    fun _ ↦ by simp [kT3_one_one]
  induction e using Finsupp.induction with
  | zero =>
    rw [finsuppProd_zero]
    have h1 : (monicProdEquivFinsupp.symm (0 : primes F →₀ (ℕ × ℕ))).1.1 = 1 := by
      simp [monicProdEquivFinsupp, finsuppProdEquiv, monicEquivFinsupp]
    have h2 : (monicProdEquivFinsupp.symm (0 : primes F →₀ (ℕ × ℕ))).2.1 = 1 := by
      simp [monicProdEquivFinsupp, finsuppProdEquiv, monicEquivFinsupp]
    rw [h1, h2, kT3_one_one]
  | single_add P p e hP hp ih =>
    have hmap1 : (Finsupp.single P p + e).mapRange Prod.fst rfl =
        Finsupp.single P p.1 + e.mapRange Prod.fst rfl := by
      ext Q
      simp only [Finsupp.mapRange_apply, Finsupp.add_apply, Finsupp.single_apply, Prod.fst_add]
      split_ifs <;> simp
    have hmap2 : (Finsupp.single P p + e).mapRange Prod.snd rfl =
        Finsupp.single P p.2 + e.mapRange Prod.snd rfl := by
      ext Q
      simp only [Finsupp.mapRange_apply, Finsupp.add_apply, Finsupp.single_apply, Prod.snd_add]
      split_ifs <;> simp
    have he1 : (monicProdEquivFinsupp.symm (Finsupp.single P p + e)).1.1 =
        (P : F[X]) ^ p.1 * (monicProdEquivFinsupp.symm e).1.1 := by
      change (monicEquivFinsupp.symm ((Finsupp.single P p + e).mapRange Prod.fst rfl)).1 =
        (P : F[X]) ^ p.1 * (monicEquivFinsupp.symm (e.mapRange Prod.fst rfl)).1
      rw [hmap1, monicEquivFinsupp_symm_apply, monicEquivFinsupp_symm_apply,
        Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
      congr 1
      exact Finsupp.prod_single_index (h := fun (Q : primes F) (m : ℕ) ↦ (Q : F[X]) ^ m)
        (pow_zero _)
    have he2 : (monicProdEquivFinsupp.symm (Finsupp.single P p + e)).2.1 =
        (P : F[X]) ^ p.2 * (monicProdEquivFinsupp.symm e).2.1 := by
      change (monicEquivFinsupp.symm ((Finsupp.single P p + e).mapRange Prod.snd rfl)).1 =
        (P : F[X]) ^ p.2 * (monicEquivFinsupp.symm (e.mapRange Prod.snd rfl)).1
      rw [hmap2, monicEquivFinsupp_symm_apply, monicEquivFinsupp_symm_apply,
        Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
      congr 1
      exact Finsupp.prod_single_index (h := fun (Q : primes F) (m : ℕ) ↦ (Q : F[X]) ^ m)
        (pow_zero _)
    have hP_ndvd : ∀ f : primes F →₀ ℕ, P ∉ f.support →
        ¬ (P : F[X]) ∣ (monicEquivFinsupp.symm f).1 := by
      intro f hf hdvd
      rw [monicEquivFinsupp_symm_apply, Finsupp.prod] at hdvd
      obtain ⟨Q, hQmem, hPQ⟩ := P.2.2.prime.exists_mem_finset_dvd hdvd
      have hPQ' : (P : F[X]) ∣ (Q : F[X]) := P.2.2.prime.dvd_of_dvd_pow hPQ
      have hEq : (P : F[X]) = Q :=
        Polynomial.eq_of_monic_of_associated P.2.1 Q.2.1 (P.2.2.associated_of_dvd Q.2.2 hPQ')
      exact hf (Subtype.ext hEq ▸ hQmem)
    have hP1 : P ∉ (e.mapRange Prod.fst rfl).support := fun hmem ↦
      hP (Finsupp.support_mapRange hmem)
    have hP2 : P ∉ (e.mapRange Prod.snd rfl).support := fun hmem ↦
      hP (Finsupp.support_mapRange hmem)
    have hrel : IsRelPrime ((P : F[X]) ^ p.1 * (P : F[X]) ^ p.2)
        ((monicProdEquivFinsupp.symm e).1.1 * (monicProdEquivFinsupp.symm e).2.1) := by
      rw [← pow_add]
      refine (P.2.2.isRelPrime_iff_not_dvd.mpr fun hdvd ↦ ?_).pow_left
      rcases P.2.2.prime.dvd_or_dvd hdvd with h1 | h2
      · exact hP_ndvd _ hP1 h1
      · exact hP_ndvd _ hP2 h2
    rw [he1, he2, kT3_mul_of_isRelPrime h (P.2.1.pow p.1) (monicProdEquivFinsupp.symm e).1.2
      (P.2.1.pow p.2) (monicProdEquivFinsupp.symm e).2.2 hrel, ih]
    have hsub : (Finsupp.single P p + e).support ⊆ insert P e.support := by
      intro Q hQ
      have hmem := Finsupp.support_add hQ
      rw [Finset.mem_union] at hmem
      rcases hmem with h1 | h2
      · have hQP : Q = P := Finset.mem_singleton.mp (Finsupp.support_single_subset h1)
        exact hQP ▸ Finset.mem_insert_self P e.support
      · exact Finset.mem_insert_of_mem h2
    let ψ : primes F → (ℕ × ℕ) → ℝ :=
      fun Q q ↦ kT3 h ((Q : F[X]) ^ q.1) ((Q : F[X]) ^ q.2)
    rw [finsuppProd_eq_prod_of_support_subset (φ := ψ) h0 hsub, Finset.prod_insert hP,
      Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp hP, add_zero,
      finsuppProd_eq_prod_of_support_subset (φ := ψ) h0 Finset.Subset.rfl]
    congr 1
    refine Finset.prod_congr rfl fun Q hQ ↦ ?_
    have hQP : P ≠ Q := fun hEq ↦ hP (hEq ▸ hQ)
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hQP.symm, zero_add]

lemma kT3_prime_pow_left_zero (h : F[X]) (P : primes F) (e₁ : ℕ) :
    kT3 h ((P : F[X]) ^ (e₁ + 1)) 1 = 0 := by
  have hP : (P : F[X]) ∈ primes F := P.2
  rw [kT3, monicDivisors_prime_pow hP (e₁ + 1),
    Finset.sum_image (fun _ _ _ _ hEq ↦ pow_injOn_primes hP hEq)]
  simp only [monicDivisors_one, Finset.sum_singleton, EuclideanDomain.div_self one_ne_zero]
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have hrest : ∑ j ∈ Finset.range e₁,
      fT3 h ((P : F[X]) ^ (j + 1 + 1)) 1 /
        (‖(P : F[X]) ^ (e₁ + 1) / (P : F[X]) ^ (j + 1 + 1)‖ * ‖(1 : F[X])‖) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hmu0 : moebius ((P : F[X]) ^ (j + 1 + 1)) = 0 := by
      refine moebius_of_not_squarefree fun hsq ↦ ?_
      have hP2 : (P : F[X]) * (P : F[X]) ∣ (P : F[X]) ^ (j + 1 + 1) := by
        rw [← sq]; exact pow_dvd_pow _ (by omega)
      exact hP.2.not_isUnit (hsq _ hP2)
    simp [fT3, hmu0]
  rw [hrest, zero_add, pow_zero, pow_one, fT3_one_one]
  have hdiv1 : (P : F[X]) ^ (e₁ + 1) / 1 = (P : F[X]) ^ (e₁ + 1) := by
    apply mul_left_cancel₀ one_ne_zero
    rw [EuclideanDomain.mul_div_cancel' one_ne_zero (one_dvd _), one_mul]
  have hdivP : (P : F[X]) ^ (e₁ + 1) / (P : F[X]) = (P : F[X]) ^ e₁ := by
    apply mul_left_cancel₀ hP.1.ne_zero
    rw [EuclideanDomain.mul_div_cancel' hP.1.ne_zero (dvd_pow_self _ (Nat.succ_ne_zero e₁)),
      pow_succ']
  have hnorm1 : ‖(1 : F[X])‖ = 1 := by
    rw [norm_eq_pow_natDegree one_ne_zero, Polynomial.natDegree_one, pow_zero]
  have hnorm_pow : ∀ m : ℕ, ‖(P : F[X]) ^ m‖ = ‖P‖ ^ m := fun m ↦ by
    change ‖(P : F[X]) ^ m‖ = ‖(P : F[X])‖ ^ m
    rw [norm_eq_pow_natDegree (hP.1.pow m).ne_zero, norm_eq_pow_natDegree hP.1.ne_zero,
      Polynomial.natDegree_pow, mul_comm, pow_mul]
  have hgP1 : Associated (EuclideanDomain.gcd (P : F[X]) 1) 1 :=
    associated_of_dvd_dvd (EuclideanDomain.gcd_dvd_right _ 1)
      (EuclideanDomain.dvd_gcd (one_dvd _) (dvd_refl 1))
  have hfP1 : fT3 h (P : F[X]) 1 = -‖P‖⁻¹ := by
    simp only [fT3, hgP1.dvd.trans (one_dvd h), ↓reduceIte, hP.2.moebius_eq, moebius_one,
      norm_eq_of_associated hgP1, hnorm1]
    change ((-1 : ℤ) : ℝ) * ((1 : ℤ) : ℝ) * 1 / (‖P‖ * 1) = -‖P‖⁻¹
    have hPpos : (0 : ℝ) < ‖P‖ := by linarith [two_le_norm_primes P]
    field_simp [hPpos.ne']
    ring
  rw [hdiv1, hdivP, hnorm1, mul_one, mul_one, hnorm_pow (e₁ + 1), hnorm_pow e₁, hfP1, pow_succ']
  have hPpos : (0 : ℝ) < ‖P‖ := by linarith [two_le_norm_primes P]
  field_simp [hPpos.ne']
  ring

lemma kT3_prime_pow_pos (h : F[X]) (P : primes F) (e₁ e₂ : ℕ) :
    kT3 h ((P : F[X]) ^ (e₁ + 1)) ((P : F[X]) ^ (e₂ + 1)) =
      if (P : F[X]) ∣ h then
        (‖P‖ - 1) * ‖P‖⁻¹ ^ (e₁ + 1) * ‖P‖⁻¹ ^ (e₂ + 1)
      else
        -(‖P‖⁻¹ ^ (e₁ + 1) * ‖P‖⁻¹ ^ (e₂ + 1)) := by
  have hP : (P : F[X]) ∈ primes F := P.2
  have hPpos : (0 : ℝ) < ‖P‖ := by linarith [two_le_norm_primes P]
  have hnorm1 : ‖(1 : F[X])‖ = 1 := by
    rw [norm_eq_pow_natDegree one_ne_zero, Polynomial.natDegree_one, pow_zero]
  have hnorm_pow : ∀ m : ℕ, ‖(P : F[X]) ^ m‖ = ‖P‖ ^ m := fun m ↦ by
    change ‖(P : F[X]) ^ m‖ = ‖(P : F[X])‖ ^ m
    rw [norm_eq_pow_natDegree (hP.1.pow m).ne_zero, norm_eq_pow_natDegree hP.1.ne_zero,
      Polynomial.natDegree_pow, mul_comm, pow_mul]
  have hdiv1 : ∀ m : ℕ, (P : F[X]) ^ (m + 1) / 1 = (P : F[X]) ^ (m + 1) := fun m ↦ by
    apply mul_left_cancel₀ one_ne_zero
    rw [EuclideanDomain.mul_div_cancel' one_ne_zero (one_dvd _), one_mul]
  have hdivP : ∀ m : ℕ, (P : F[X]) ^ (m + 1) / (P : F[X]) = (P : F[X]) ^ m := fun m ↦ by
    apply mul_left_cancel₀ hP.1.ne_zero
    rw [EuclideanDomain.mul_div_cancel' hP.1.ne_zero (dvd_pow_self _ (Nat.succ_ne_zero m)),
      pow_succ']
  have hmu0 : ∀ j : ℕ, moebius ((P : F[X]) ^ (j + 1 + 1)) = 0 := fun j ↦ by
    refine moebius_of_not_squarefree fun hsq ↦ ?_
    have hP2 : (P : F[X]) * (P : F[X]) ∣ (P : F[X]) ^ (j + 1 + 1) := by
      rw [← sq]; exact pow_dvd_pow _ (by omega)
    exact hP.2.not_isUnit (hsq _ hP2)
  have hfP1 : fT3 h (P : F[X]) 1 = -‖P‖⁻¹ := by
    have hgP1 : Associated (EuclideanDomain.gcd (P : F[X]) 1) 1 :=
      associated_of_dvd_dvd (EuclideanDomain.gcd_dvd_right _ 1)
        (EuclideanDomain.dvd_gcd (one_dvd _) (dvd_refl 1))
    simp only [fT3, hgP1.dvd.trans (one_dvd h), ↓reduceIte, hP.2.moebius_eq, moebius_one,
      norm_eq_of_associated hgP1, hnorm1]
    change ((-1 : ℤ) : ℝ) * ((1 : ℤ) : ℝ) * 1 / (‖P‖ * 1) = -‖P‖⁻¹
    field_simp [hPpos.ne']
    ring
  have hf1P : fT3 h 1 (P : F[X]) = -‖P‖⁻¹ := by rw [fT3_symm, hfP1]
  have hfPP : fT3 h (P : F[X]) (P : F[X]) = if (P : F[X]) ∣ h then ‖P‖⁻¹ else 0 := by
    have hgPP : Associated (EuclideanDomain.gcd (P : F[X]) (P : F[X])) (P : F[X]) :=
      associated_of_dvd_dvd (EuclideanDomain.gcd_dvd_left _ _)
        (EuclideanDomain.dvd_gcd (dvd_refl _) (dvd_refl _))
    have hdvd_iff : EuclideanDomain.gcd (P : F[X]) (P : F[X]) ∣ h ↔ (P : F[X]) ∣ h :=
      ⟨fun h1 ↦ hgPP.symm.dvd.trans h1, fun h2 ↦ hgPP.dvd.trans h2⟩
    rw [fT3]
    by_cases hPh : (P : F[X]) ∣ h
    · simp only [hdvd_iff.mpr hPh, hPh, ↓reduceIte, hP.2.moebius_eq, norm_eq_of_associated hgPP]
      change ((-1 : ℤ) : ℝ) * ((-1 : ℤ) : ℝ) * ‖P‖ / (‖P‖ * ‖P‖) = ‖P‖⁻¹
      field_simp [hPpos.ne']
      ring
    · simp only [mt hdvd_iff.mp hPh, hPh, ↓reduceIte]
  rw [kT3, monicDivisors_prime_pow hP (e₁ + 1),
    Finset.sum_image (fun _ _ _ _ hEq ↦ pow_injOn_primes hP hEq)]
  have hinner_eval : ∀ i : ℕ,
      ∑ c ∈ monicDivisors ((P : F[X]) ^ (e₂ + 1)),
        fT3 h ((P : F[X]) ^ i) c /
          (‖(P : F[X]) ^ (e₁ + 1) / (P : F[X]) ^ i‖ * ‖(P : F[X]) ^ (e₂ + 1) / c‖) =
      fT3 h ((P : F[X]) ^ i) 1 /
          (‖(P : F[X]) ^ (e₁ + 1) / (P : F[X]) ^ i‖ * ‖P‖ ^ (e₂ + 1)) +
      fT3 h ((P : F[X]) ^ i) (P : F[X]) /
          (‖(P : F[X]) ^ (e₁ + 1) / (P : F[X]) ^ i‖ * ‖P‖ ^ e₂) := by
    intro i
    rw [monicDivisors_prime_pow hP (e₂ + 1),
      Finset.sum_image (fun _ _ _ _ hEq ↦ pow_injOn_primes hP hEq),
      Finset.sum_range_succ', Finset.sum_range_succ']
    have hrest : ∑ j ∈ Finset.range e₂,
        fT3 h ((P : F[X]) ^ i) ((P : F[X]) ^ (j + 1 + 1)) /
          (‖(P : F[X]) ^ (e₁ + 1) / (P : F[X]) ^ i‖ *
            ‖(P : F[X]) ^ (e₂ + 1) / (P : F[X]) ^ (j + 1 + 1)‖) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [fT3, hmu0 j]
    rw [hrest, zero_add, pow_zero, pow_one, hdiv1 e₂, hdivP e₂, hnorm_pow (e₂ + 1), hnorm_pow e₂,
      add_comm]
  rw [Finset.sum_congr rfl fun i _ ↦ hinner_eval i,
    Finset.sum_range_succ', Finset.sum_range_succ']
  have hrest_outer : ∑ j ∈ Finset.range e₁,
      (fT3 h ((P : F[X]) ^ (j + 1 + 1)) 1 /
          (‖(P : F[X]) ^ (e₁ + 1) / (P : F[X]) ^ (j + 1 + 1)‖ * ‖P‖ ^ (e₂ + 1)) +
       fT3 h ((P : F[X]) ^ (j + 1 + 1)) (P : F[X]) /
          (‖(P : F[X]) ^ (e₁ + 1) / (P : F[X]) ^ (j + 1 + 1)‖ * ‖P‖ ^ e₂)) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by simp [fT3, hmu0 j]
  rw [hrest_outer, zero_add, pow_zero, pow_one, hdiv1 e₁, hdivP e₁, hnorm_pow (e₁ + 1),
    hnorm_pow e₁, fT3_one_one, hf1P, hfP1, hfPP]
  by_cases hPh : (P : F[X]) ∣ h
  · simp only [hPh, ↓reduceIte, inv_pow, pow_succ']
    field_simp [hPpos.ne']
    ring
  · simp only [hPh, ↓reduceIte, zero_div, add_zero, inv_pow, pow_succ']
    field_simp [hPpos.ne']
    ring

lemma tsum_kT3_prime_pow (h : F[X]) (P : primes F) :
    Summable (fun p : ℕ × ℕ ↦ kT3 h ((P : F[X]) ^ p.1) ((P : F[X]) ^ p.2)) ∧
    ∑' p : ℕ × ℕ, kT3 h ((P : F[X]) ^ p.1) ((P : F[X]) ^ p.2) = singularFactor h P := by
  have hP2 : (2 : ℝ) ≤ ‖P‖ := two_le_norm_primes P
  have hPpos : (0 : ℝ) < ‖P‖ := by linarith
  have hPsub : (0 : ℝ) < ‖P‖ - 1 := by linarith
  have hinv0 : (0 : ℝ) ≤ ‖P‖⁻¹ := by positivity
  have hinv1 : ‖P‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have h1sub : 1 - ‖P‖⁻¹ = (‖P‖ - 1) / ‖P‖ := by field_simp [hPpos.ne']
  have h00 : kT3 h ((P : F[X]) ^ 0) ((P : F[X]) ^ 0) = 1 := by
    rw [pow_zero]; exact kT3_one_one h
  have hl0 : ∀ e₁ : ℕ, kT3 h ((P : F[X]) ^ (e₁ + 1)) ((P : F[X]) ^ 0) = 0 := fun e₁ ↦ by
    rw [pow_zero]; exact kT3_prime_pow_left_zero h P e₁
  have h0r : ∀ e₂ : ℕ, kT3 h ((P : F[X]) ^ 0) ((P : F[X]) ^ (e₂ + 1)) = 0 := fun e₂ ↦ by
    rw [pow_zero, kT3_symm]; exact kT3_prime_pow_left_zero h P e₂
  rw [singularFactor_eq_ite]
  by_cases hPh : (P : F[X]) ∣ h
  · simp only [hPh, ↓reduceIte]
    have hres := summable_and_tsum_nat_prod_of_corner_and_geom
      (F := fun p : ℕ × ℕ ↦ kT3 h ((P : F[X]) ^ p.1) ((P : F[X]) ^ p.2))
      (c := ‖P‖ - 1) (a := ‖P‖⁻¹) (b := ‖P‖⁻¹) hinv0 hinv1 hinv0 hinv1 h00 hl0 h0r
      (fun e₁ e₂ ↦ by simp only [kT3_prime_pow_pos h P e₁ e₂, hPh, ↓reduceIte])
    refine ⟨hres.1, ?_⟩
    rw [hres.2, h1sub]
    field_simp [hPpos.ne', hPsub.ne']
    ring
  · simp only [hPh, ↓reduceIte]
    have hres := summable_and_tsum_nat_prod_of_corner_and_geom
      (F := fun p : ℕ × ℕ ↦ kT3 h ((P : F[X]) ^ p.1) ((P : F[X]) ^ p.2))
      (c := -1) (a := ‖P‖⁻¹) (b := ‖P‖⁻¹) hinv0 hinv1 hinv0 hinv1 h00 hl0 h0r
      (fun e₁ e₂ ↦ by simp only [kT3_prime_pow_pos h P e₁ e₂, hPh, ↓reduceIte]; ring)
    refine ⟨hres.1, ?_⟩
    rw [hres.2, h1sub]
    field_simp [hPpos.ne', hPsub.ne']
    ring

lemma tsum_abs_kT3_prime_pow_mul_pow (h : F[X]) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < Nat.card F)
    (P : primes F) :
    Summable (fun p : ℕ × ℕ ↦
        |kT3 h ((P : F[X]) ^ p.1) ((P : F[X]) ^ p.2)| * r ^ (p.1 * (P : F[X]).natDegree)) ∧
    ∑' p : ℕ × ℕ,
        |kT3 h ((P : F[X]) ^ p.1) ((P : F[X]) ^ p.2)| * r ^ (p.1 * (P : F[X]).natDegree) =
      1 + eulerTail h r P := by
  have hP2 : (2 : ℝ) ≤ ‖P‖ := two_le_norm_primes P
  have hPpos : (0 : ℝ) < ‖P‖ := by linarith
  have hPsub : (0 : ℝ) < ‖P‖ - 1 := by linarith
  have hnorm : ‖P‖ = (Nat.card F : ℝ) ^ (P : F[X]).natDegree := by
    change ‖(P : F[X])‖ = (Nat.card F : ℝ) ^ (P : F[X]).natDegree
    exact norm_eq_pow_natDegree (primes_ne_zero P)
  set a : ℝ := r ^ (P : F[X]).natDegree / ‖P‖
  have ha0 : 0 ≤ a := div_nonneg (pow_nonneg hr0 _) hPpos.le
  have ha1 : a < 1 := by
    rw [div_lt_one hPpos, hnorm]
    exact pow_lt_pow_left₀ hr hr0 (primes_natDegree_pos P).ne'
  have hb0 : (0 : ℝ) ≤ ‖P‖⁻¹ := by positivity
  have hb1 : ‖P‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hPr_sub : (0 : ℝ) < ‖P‖ - r ^ (P : F[X]).natDegree := by
    rw [hnorm]
    linarith [pow_lt_pow_left₀ hr hr0 (primes_natDegree_pos P).ne']
  have h1suba : 1 - a = (‖P‖ - r ^ (P : F[X]).natDegree) / ‖P‖ := by
    simp only [a]; field_simp [hPpos.ne']
  have h1subb : 1 - ‖P‖⁻¹ = (‖P‖ - 1) / ‖P‖ := by field_simp [hPpos.ne']
  have hpow_mul : ∀ k : ℕ, ‖P‖⁻¹ ^ k * r ^ (k * (P : F[X]).natDegree) = a ^ k := fun k ↦ by
    rw [mul_comm k, pow_mul, ← mul_pow, inv_mul_eq_div]
  have h00 : |kT3 h ((P : F[X]) ^ 0) ((P : F[X]) ^ 0)| * r ^ (0 * (P : F[X]).natDegree) = 1 := by
    rw [pow_zero, zero_mul, pow_zero, mul_one, kT3_one_one, abs_one]
  have hl0 : ∀ e₁ : ℕ, |kT3 h ((P : F[X]) ^ (e₁ + 1)) ((P : F[X]) ^ 0)| *
      r ^ ((e₁ + 1) * (P : F[X]).natDegree) = 0 := fun e₁ ↦ by
    rw [pow_zero, kT3_prime_pow_left_zero, abs_zero, zero_mul]
  have h0r : ∀ e₂ : ℕ, |kT3 h ((P : F[X]) ^ 0) ((P : F[X]) ^ (e₂ + 1))| *
      r ^ (0 * (P : F[X]).natDegree) = 0 := fun e₂ ↦ by
    rw [pow_zero, kT3_symm, kT3_prime_pow_left_zero, abs_zero, zero_mul]
  rw [eulerTail]
  by_cases hPh : (P : F[X]) ∣ h
  · simp only [hPh, ↓reduceIte]
    have hres := summable_and_tsum_nat_prod_of_corner_and_geom
      (F := fun p : ℕ × ℕ ↦
        |kT3 h ((P : F[X]) ^ p.1) ((P : F[X]) ^ p.2)| * r ^ (p.1 * (P : F[X]).natDegree))
      (c := ‖P‖ - 1) (a := a) (b := ‖P‖⁻¹) ha0 ha1 hb0 hb1 h00 hl0 h0r
      (fun e₁ e₂ ↦ by
        rw [kT3_prime_pow_pos h P e₁ e₂]
        simp only [hPh, ↓reduceIte]
        rw [abs_of_nonneg (by positivity)]
        calc (‖P‖ - 1) * ‖P‖⁻¹ ^ (e₁ + 1) * ‖P‖⁻¹ ^ (e₂ + 1) *
              r ^ ((e₁ + 1) * (P : F[X]).natDegree)
            = (‖P‖ - 1) * (‖P‖⁻¹ ^ (e₁ + 1) * r ^ ((e₁ + 1) * (P : F[X]).natDegree)) *
              ‖P‖⁻¹ ^ (e₂ + 1) := by ring
          _ = (‖P‖ - 1) * a ^ (e₁ + 1) * ‖P‖⁻¹ ^ (e₂ + 1) := by rw [hpow_mul])
    refine ⟨hres.1, ?_⟩
    rw [hres.2, h1suba, h1subb]
    simp only [a]
    field_simp [hPpos.ne', hPr_sub.ne', hPsub.ne']
  · simp only [hPh, ↓reduceIte]
    have hres := summable_and_tsum_nat_prod_of_corner_and_geom
      (F := fun p : ℕ × ℕ ↦
        |kT3 h ((P : F[X]) ^ p.1) ((P : F[X]) ^ p.2)| * r ^ (p.1 * (P : F[X]).natDegree))
      (c := 1) (a := a) (b := ‖P‖⁻¹) ha0 ha1 hb0 hb1 h00 hl0 h0r
      (fun e₁ e₂ ↦ by
        rw [kT3_prime_pow_pos h P e₁ e₂]
        simp only [hPh, ↓reduceIte]
        rw [abs_neg, abs_of_nonneg (by positivity)]
        calc ‖P‖⁻¹ ^ (e₁ + 1) * ‖P‖⁻¹ ^ (e₂ + 1) * r ^ ((e₁ + 1) * (P : F[X]).natDegree)
            = 1 * (‖P‖⁻¹ ^ (e₁ + 1) * r ^ ((e₁ + 1) * (P : F[X]).natDegree)) *
              ‖P‖⁻¹ ^ (e₂ + 1) := by ring
          _ = 1 * a ^ (e₁ + 1) * ‖P‖⁻¹ ^ (e₂ + 1) := by rw [hpow_mul])
    refine ⟨hres.1, ?_⟩
    rw [hres.2, h1suba, h1subb]
    simp only [a]
    field_simp [hPpos.ne', hPr_sub.ne', hPsub.ne']

lemma summable_abs_kT3_mul_pow {h : F[X]} (hh : h ≠ 0) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < Nat.card F) :
    Summable fun p : {m : F[X] // m.Monic} × {m : F[X] // m.Monic} ↦
      |kT3 h p.1.1 p.2.1| * r ^ p.1.1.natDegree := by
  let φ : primes F → (ℕ × ℕ) → ℝ :=
    fun P p ↦ |kT3 h ((P : F[X]) ^ p.1) ((P : F[X]) ^ p.2)| * r ^ (p.1 * (P : F[X]).natDegree)
  have h0 : ∀ P : primes F, φ P 0 = 1 := fun P ↦ by simp [φ, kT3_one_one]
  have hnonneg : ∀ P p, 0 ≤ φ P p := fun P p ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hr0 _)
  have habs : ∀ P : primes F, Summable fun p : ℕ × ℕ ↦ |φ P p| := fun P ↦ by
    have h1 := (tsum_abs_kT3_prime_pow_mul_pow h hr0 hr P).1
    exact h1.congr fun p ↦ (abs_of_nonneg (hnonneg P p)).symm
  have htail : Summable fun P : primes F ↦ (∑' p : ℕ × ℕ, |φ P p|) - 1 := by
    refine (summable_eulerTail hh hr0 hr).congr fun P ↦ ?_
    have h2 := (tsum_abs_kT3_prime_pow_mul_pow h hr0 hr P).2
    have habs_eq : (∑' p : ℕ × ℕ, |φ P p|) = ∑' p : ℕ × ℕ, φ P p :=
      tsum_congr fun p ↦ abs_of_nonneg (hnonneg P p)
    rw [habs_eq]
    linarith
  have hsum_e : Summable fun e : primes F →₀ (ℕ × ℕ) ↦ |finsuppProd φ e| :=
    summable_abs_finsuppProd h0 habs htail
  have hcongr : ∀ e : primes F →₀ (ℕ × ℕ),
      |finsuppProd φ e| =
        |kT3 h (monicProdEquivFinsupp.symm e).1.1 (monicProdEquivFinsupp.symm e).2.1| *
          r ^ (monicProdEquivFinsupp.symm e).1.1.natDegree := by
    intro e
    have he_nonneg : 0 ≤ finsuppProd φ e :=
      Finset.prod_nonneg fun P _ ↦ hnonneg P (e P)
    have hdeg1 : (monicProdEquivFinsupp.symm e).1.1.natDegree =
        ∑ P ∈ e.support, (e P).1 * (P : F[X]).natDegree := by
      change (monicEquivFinsupp.symm (e.mapRange Prod.fst rfl)).1.natDegree = _
      rw [monicEquivFinsupp_symm_natDegree]
      rw [Finsupp.sum_of_support_subset _ Finsupp.support_mapRange _ (fun _ _ ↦ by simp)]
      simp
    rw [abs_of_nonneg he_nonneg, finsuppProd, kT3_eq_finsuppProd h e, finsuppProd,
      Finsupp.prod, Finsupp.prod, Finset.abs_prod, hdeg1, ← Finset.prod_pow_eq_pow_sum,
      ← Finset.prod_mul_distrib]
  have hsum_e' : Summable fun e : primes F →₀ (ℕ × ℕ) ↦
      |kT3 h (monicProdEquivFinsupp.symm e).1.1 (monicProdEquivFinsupp.symm e).2.1| *
        r ^ (monicProdEquivFinsupp.symm e).1.1.natDegree :=
    hsum_e.congr hcongr
  exact (hsum_e'.comp_injective monicProdEquivFinsupp.injective).congr fun p ↦ by
    simp only [Function.comp_apply, Equiv.symm_apply_apply]

lemma summable_and_tsum_KT3_eq_singularSeries {h : F[X]} (hh : h ≠ 0) :
    Summable (fun d : ℕ × ℕ ↦ KT3 (F := F) h d.1 d.2) ∧
    ∑' d : ℕ × ℕ, KT3 (F := F) h d.1 d.2 = 𝔖_q h := by
  have hq_gt : (1 : ℝ) < Nat.card F := by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card F)
  let φ : primes F → (ℕ × ℕ) → ℝ := fun P p ↦ kT3 h ((P : F[X]) ^ p.1) ((P : F[X]) ^ p.2)
  have h0 : ∀ P : primes F, φ P 0 = 1 := fun P ↦ by simp [φ, kT3_one_one]
  have habs : ∀ P : primes F, Summable fun p : ℕ × ℕ ↦ |φ P p| := fun P ↦ by
    have h1 := (tsum_abs_kT3_prime_pow_mul_pow h (r := 1) zero_le_one hq_gt P).1
    simpa [φ] using h1
  have htail : Summable fun P : primes F ↦ (∑' p : ℕ × ℕ, |φ P p|) - 1 := by
    refine (summable_eulerTail hh (r := 1) zero_le_one hq_gt).congr fun P ↦ ?_
    have h2 := (tsum_abs_kT3_prime_pow_mul_pow h (r := 1) zero_le_one hq_gt P).2
    simp only [one_pow, mul_one] at h2
    change eulerTail h 1 P = (∑' p : ℕ × ℕ, |kT3 h ((P : F[X]) ^ p.1) ((P : F[X]) ^ p.2)|) - 1
    linarith
  have hsum_e : Summable fun e : primes F →₀ (ℕ × ℕ) ↦ finsuppProd φ e :=
    (summable_abs_finsuppProd h0 habs htail).of_abs
  have hsum_m : Summable fun p : {m : F[X] // m.Monic} × {m : F[X] // m.Monic} ↦
      kT3 h p.1.1 p.2.1 := by
    have h1 : Summable fun e : primes F →₀ (ℕ × ℕ) ↦
        kT3 h (monicProdEquivFinsupp.symm e).1.1 (monicProdEquivFinsupp.symm e).2.1 :=
      hsum_e.congr fun e ↦ (kT3_eq_finsuppProd h e).symm
    exact (h1.comp_injective monicProdEquivFinsupp.injective).congr fun p ↦ by
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
  have hdeg := summable_and_tsum_monicPoly_prod_by_degree hsum_m
  refine ⟨hdeg.1, ?_⟩
  calc ∑' d : ℕ × ℕ, KT3 (F := F) h d.1 d.2
      = ∑' p : {m : F[X] // m.Monic} × {m : F[X] // m.Monic}, kT3 h p.1.1 p.2.1 := hdeg.2
    _ = ∑' e : primes F →₀ (ℕ × ℕ),
          kT3 h (monicProdEquivFinsupp.symm e).1.1 (monicProdEquivFinsupp.symm e).2.1 :=
        (Equiv.tsum_eq monicProdEquivFinsupp.symm (fun p ↦ kT3 h p.1.1 p.2.1)).symm
    _ = ∑' e : primes F →₀ (ℕ × ℕ), finsuppProd φ e := tsum_congr (kT3_eq_finsuppProd h)
    _ = ∏' P : primes F, ∑' p : ℕ × ℕ, φ P p := tsum_finsuppProd_eq_tprod h0 habs htail
    _ = ∏' P : primes F, singularFactor h P :=
        tprod_congr fun P ↦ (tsum_kT3_prime_pow h P).2
    _ = 𝔖_q h := by unfold 𝔖_q singularFactor; rfl

lemma T3_real_eq_sum_bT3 {n L : ℕ} {h : F[X]} (hL : 2 * L ≤ n) (hh : h.degree < n) :
    (∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
      (vonMangoldtLe L f : ℝ) * (vonMangoldtLe L (f + h) : ℝ)) =
    (∑ da ∈ Finset.range (L + 1), ∑ dc ∈ Finset.range (L + 1),
      ((n : ℝ) - (da : ℝ)) * ((n : ℝ) - (dc : ℝ)) * bT3 h da dc) * (Nat.card F : ℝ) ^ n := by
  have hcrt := T3_eq_crt_sum (F := F) hL hh
  have hcast : (∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
      (vonMangoldtLe L f : ℝ) * (vonMangoldtLe L (f + h) : ℝ)) =
      ((∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
        vonMangoldtLe L f * vonMangoldtLe L (f + h) : ℤ) : ℝ) := by
    push_cast; rfl
  rw [hcast, hcrt]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun da hda ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun dc hdc ↦ ?_
  rw [Finset.mem_range] at hda hdc
  rw [bT3, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  rw [Set.Finite.mem_toFinset] at ha hc
  rw [fT3]
  by_cases hgh : EuclideanDomain.gcd a c ∣ h
  · simp only [hgh, ↓reduceIte]
    have hg_ne : EuclideanDomain.gcd a c ≠ 0 := fun h0 ↦
      ha.1.ne_zero (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left a c))
    rw [norm_eq_pow_natDegree hg_ne, norm_eq_pow_natDegree ha.1.ne_zero,
      norm_eq_pow_natDegree hc.1.ne_zero, ha.2, hc.2]
    have hsub_a : ((n - da : ℕ) : ℝ) = (n : ℝ) - (da : ℝ) := Nat.cast_sub (by omega)
    have hsub_c : ((n - dc : ℕ) : ℝ) = (n : ℝ) - (dc : ℝ) := Nat.cast_sub (by omega)
    rw [hsub_a, hsub_c]
    have hqpos : (0 : ℝ) < (Nat.card F : ℝ) := Nat.cast_pos.mpr Nat.card_pos
    have hpow_eq : (Nat.card F : ℝ) ^ (n - da - dc + (EuclideanDomain.gcd a c).natDegree) *
        ((Nat.card F : ℝ) ^ da * (Nat.card F : ℝ) ^ dc) =
        (Nat.card F : ℝ) ^ (EuclideanDomain.gcd a c).natDegree * (Nat.card F : ℝ) ^ n := by
      rw [← pow_add, ← pow_add, ← pow_add]
      congr 1
      omega
    field_simp [hqpos.ne']
    linear_combination (moebius a : ℝ) * (moebius c : ℝ) * ((n : ℝ) - da) * ((n : ℝ) - dc) * hpow_eq
  · simp [hgh]

lemma region4A_real_eq_sum_bT3 {n L : ℕ} {h : F[X]} (hh : h.degree < n) :
    (region4ATerm (F := F) L n h : ℝ) =
    (∑ da ∈ Finset.Ioc L n, ∑ dc ∈ Finset.Ioc L (n - da),
      ((n : ℝ) - (da : ℝ)) * ((n : ℝ) - (dc : ℝ)) * bT3 h da dc) * (Nat.card F : ℝ) ^ n := by
  rw [region4A_eq_crt_sum hh]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun da hda ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun dc hdc ↦ ?_
  rw [Finset.mem_Ioc] at hda hdc
  rw [bT3, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  rw [Set.Finite.mem_toFinset] at ha hc
  rw [fT3]
  by_cases hgh : EuclideanDomain.gcd a c ∣ h
  · simp only [hgh, ↓reduceIte]
    have hg_ne : EuclideanDomain.gcd a c ≠ 0 := fun h0 ↦
      ha.1.ne_zero (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left a c))
    rw [norm_eq_pow_natDegree hg_ne, norm_eq_pow_natDegree ha.1.ne_zero,
      norm_eq_pow_natDegree hc.1.ne_zero, ha.2, hc.2]
    have hsub_a : ((n - da : ℕ) : ℝ) = (n : ℝ) - (da : ℝ) := Nat.cast_sub (by omega)
    have hsub_c : ((n - dc : ℕ) : ℝ) = (n : ℝ) - (dc : ℝ) := Nat.cast_sub (by omega)
    rw [hsub_a, hsub_c]
    have hqpos : (0 : ℝ) < (Nat.card F : ℝ) := Nat.cast_pos.mpr Nat.card_pos
    have hpow_eq : (Nat.card F : ℝ) ^ (n - da - dc + (EuclideanDomain.gcd a c).natDegree) *
        ((Nat.card F : ℝ) ^ da * (Nat.card F : ℝ) ^ dc) =
        (Nat.card F : ℝ) ^ (EuclideanDomain.gcd a c).natDegree * (Nat.card F : ℝ) ^ n := by
      rw [← pow_add, ← pow_add, ← pow_add]
      congr 1
      omega
    field_simp [hqpos.ne']
    linear_combination (moebius a : ℝ) * (moebius c : ℝ) * ((n : ℝ) - da) * ((n : ℝ) - dc) * hpow_eq
  · simp [hgh]

/-- Helper tail bound on `KT3 h d₁ d₂` over any subset of `{p : ℕ × ℕ | L ≤ p.1}`:
for any `1 ≤ r < |F|`, `∑'_{p : ℕ × ℕ, L ≤ p.1} |KT3 h p.1 p.2| ≤ C / r ^ L`. -/
lemma tsum_abs_KT3_ge_left_le {h : F[X]} (hh : h ≠ 0) {r : ℝ} (hr1 : 1 ≤ r) (hr : r < Nat.card F) :
    let C := ∑' p : {m : F[X] // m.Monic} × {m : F[X] // m.Monic},
      |kT3 h p.1.1 p.2.1| * r ^ p.1.1.natDegree
    Summable (fun p : ℕ × ℕ ↦ |KT3 (F := F) h p.1 p.2|) ∧
    ∀ L : ℕ,
      ∑' p : {p : ℕ × ℕ // L ≤ p.1}, |KT3 (F := F) h p.1.1 p.1.2| ≤ C / r ^ L := by
  have hr0 : 0 ≤ r := by linarith
  have hrpos : 0 < r := by linarith
  have hsum_w := summable_abs_kT3_mul_pow hh hr0 hr
  have hdeg_w := summable_and_tsum_monicPoly_prod_by_degree
    (f := fun m₁ m₂ ↦ |kT3 h m₁ m₂| * r ^ m₁.natDegree) hsum_w
  have hsum_abs_KT3 : Summable fun p : ℕ × ℕ ↦ |KT3 (F := F) h p.1 p.2| := by
    refine hdeg_w.1.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun p ↦ ?_
    rw [KT3]
    calc |∑ m₁ ∈ (monicOfDegree_finite (F := F) p.1).toFinset,
            ∑ m₂ ∈ (monicOfDegree_finite (F := F) p.2).toFinset, kT3 h m₁ m₂|
        ≤ ∑ m₁ ∈ (monicOfDegree_finite (F := F) p.1).toFinset,
            |∑ m₂ ∈ (monicOfDegree_finite (F := F) p.2).toFinset, kT3 h m₁ m₂| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m₁ ∈ (monicOfDegree_finite (F := F) p.1).toFinset,
            ∑ m₂ ∈ (monicOfDegree_finite (F := F) p.2).toFinset, |kT3 h m₁ m₂| :=
          Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m₁ ∈ (monicOfDegree_finite (F := F) p.1).toFinset,
            ∑ m₂ ∈ (monicOfDegree_finite (F := F) p.2).toFinset,
              |kT3 h m₁ m₂| * r ^ m₁.natDegree :=
          Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
            le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hr1)
  refine ⟨hsum_abs_KT3, fun L ↦ ?_⟩
  have hrL_pos : 0 < r ^ L := pow_pos hrpos L
  rw [le_div_iff₀ hrL_pos, mul_comm, ← tsum_mul_left]
  have hle_sub : ∀ p : {p : ℕ × ℕ // L ≤ p.1},
      r ^ L * |KT3 (F := F) h p.1.1 p.1.2| ≤
        ∑ m₁ ∈ (monicOfDegree_finite (F := F) p.1.1).toFinset,
          ∑ m₂ ∈ (monicOfDegree_finite (F := F) p.1.2).toFinset,
            |kT3 h m₁ m₂| * r ^ m₁.natDegree := by
    rintro ⟨⟨d₁, d₂⟩, hd₁⟩
    rw [KT3]
    calc r ^ L * |∑ m₁ ∈ (monicOfDegree_finite (F := F) d₁).toFinset,
            ∑ m₂ ∈ (monicOfDegree_finite (F := F) d₂).toFinset, kT3 h m₁ m₂|
        ≤ r ^ L * ∑ m₁ ∈ (monicOfDegree_finite (F := F) d₁).toFinset,
            ∑ m₂ ∈ (monicOfDegree_finite (F := F) d₂).toFinset, |kT3 h m₁ m₂| := by
          refine mul_le_mul_of_nonneg_left ?_ hrL_pos.le
          exact (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ = ∑ m₁ ∈ (monicOfDegree_finite (F := F) d₁).toFinset,
            ∑ m₂ ∈ (monicOfDegree_finite (F := F) d₂).toFinset, |kT3 h m₁ m₂| * r ^ L := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ m₁ ∈ (monicOfDegree_finite (F := F) d₁).toFinset,
            ∑ m₂ ∈ (monicOfDegree_finite (F := F) d₂).toFinset,
              |kT3 h m₁ m₂| * r ^ m₁.natDegree := by
          refine Finset.sum_le_sum fun m₁ hm₁ ↦ Finset.sum_le_sum fun m₂ _ ↦ ?_
          rw [Set.Finite.mem_toFinset] at hm₁
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1 (hm₁.2 ▸ hd₁)) (abs_nonneg _)
  calc ∑' p : {p : ℕ × ℕ // L ≤ p.1}, r ^ L * |KT3 (F := F) h p.1.1 p.1.2|
      ≤ ∑' p : {p : ℕ × ℕ // L ≤ p.1},
          ∑ m₁ ∈ (monicOfDegree_finite (F := F) p.1.1).toFinset,
            ∑ m₂ ∈ (monicOfDegree_finite (F := F) p.1.2).toFinset,
              |kT3 h m₁ m₂| * r ^ m₁.natDegree :=
        Summable.tsum_le_tsum hle_sub ((hsum_abs_KT3.subtype _).mul_left _) (hdeg_w.1.subtype _)
    _ ≤ ∑' p : ℕ × ℕ,
          ∑ m₁ ∈ (monicOfDegree_finite (F := F) p.1).toFinset,
            ∑ m₂ ∈ (monicOfDegree_finite (F := F) p.2).toFinset,
              |kT3 h m₁ m₂| * r ^ m₁.natDegree :=
        tsum_subtype_le_tsum_of_nonneg hdeg_w.1
          (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            mul_nonneg (abs_nonneg _) (pow_nonneg hr0 _))
          {p : ℕ × ℕ | L ≤ p.1}
    _ = ∑' p : {m : F[X] // m.Monic} × {m : F[X] // m.Monic},
          |kT3 h p.1.1 p.2.1| * r ^ p.1.1.natDegree := hdeg_w.2

/-- General exponential convergence of `T₃` to `𝔖_q h * q ^ n` for any `1 ≤ r < |F|`. -/
theorem T3_sub_singularSeries_le_of_lt {h : F[X]} (hh : h ≠ 0) {r : ℝ}
    (hr1 : 1 ≤ r) (hr : r < Nat.card F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n L : ℕ, 2 * L ≤ n → h.degree < n →
      |(∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
          (vonMangoldtLe L f : ℝ) * (vonMangoldtLe L (f + h) : ℝ)) -
        𝔖_q h * (Nat.card F : ℝ) ^ n| ≤
        C * ((n : ℝ) + 1) ^ 2 * (Nat.card F : ℝ) ^ n / r ^ L := by
  have hr0 : 0 ≤ r := by linarith
  have hrpos : 0 < r := by linarith
  set C₀ : ℝ := ∑' p : {m : F[X] // m.Monic} × {m : F[X] // m.Monic},
    |kT3 h p.1.1 p.2.1| * r ^ p.1.1.natDegree
  have hC₀_nn : 0 ≤ C₀ := tsum_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hr0 _)
  obtain ⟨hsum_abs_KT3, htail_left⟩ := tsum_abs_KT3_ge_left_le (F := F) hh hr1 hr
  have hKT3 := summable_and_tsum_KT3_eq_singularSeries (F := F) hh
  refine ⟨5 * C₀, by linarith, fun n L hL hhdeg ↦ ?_⟩
  have hq_nonneg : (0 : ℝ) ≤ (Nat.card F : ℝ) ^ n := by positivity
  have hdiff_factor :
      (∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
          (vonMangoldtLe L f : ℝ) * (vonMangoldtLe L (f + h) : ℝ)) -
        𝔖_q h * (Nat.card F : ℝ) ^ n =
      ((∑ da ∈ Finset.range (L + 1), ∑ dc ∈ Finset.range (L + 1),
          ((n : ℝ) - (da : ℝ)) * ((n : ℝ) - (dc : ℝ)) * bT3 h da dc) - 𝔖_q h) *
        (Nat.card F : ℝ) ^ n := by
    rw [T3_real_eq_sum_bT3 hL hhdeg]; ring
  rw [hdiff_factor, abs_mul, abs_of_nonneg hq_nonneg]
  -- Apply 2D Abel summation
  have habel := abel_sum_bilinear (bT3 (F := F) h) (n : ℝ) L
  dsimp only at habel
  simp_rw [← KT3_eq_sum_bT3 h] at habel
  -- Split `𝔖_q h = ∑'_{p} KT3 p` into `S = range L ×ˢ range L` and its complement
  set Box : Finset (ℕ × ℕ) := Finset.range L ×ˢ Finset.range L
  set BoxSet : Set (ℕ × ℕ) := (Box : Set (ℕ × ℕ))
  set BoxC : Set (ℕ × ℕ) := BoxSetᶜ
  have hsplit := hKT3.1.tsum_subtype_add_tsum_subtype_compl BoxSet
  rw [hKT3.2] at hsplit
  have hBox_eq : ∑' p : BoxSet, KT3 (F := F) h p.1.1 p.1.2 =
      ∑ d₁ ∈ Finset.range L, ∑ d₂ ∈ Finset.range L, KT3 (F := F) h d₁ d₂ := by
    rw [tsum_fintype]
    calc ∑ p : BoxSet, KT3 (F := F) h p.1.1 p.1.2
        = ∑ p ∈ Box, KT3 (F := F) h p.1 p.2 :=
          Finset.sum_coe_sort Box (fun p : ℕ × ℕ ↦ KT3 (F := F) h p.1 p.2)
      _ = ∑ d₁ ∈ Finset.range L, ∑ d₂ ∈ Finset.range L, KT3 (F := F) h d₁ d₂ :=
          Finset.sum_product' _ _ _
  have hsub_eq :
      (∑ da ∈ Finset.range (L + 1), ∑ dc ∈ Finset.range (L + 1),
          ((n : ℝ) - (da : ℝ)) * ((n : ℝ) - (dc : ℝ)) * bT3 h da dc) - 𝔖_q h =
      ((n : ℝ) - (L : ℝ)) ^ 2 * KT3 h L L +
      ((n : ℝ) - (L : ℝ)) * (∑ d₁ ∈ Finset.range L, KT3 h d₁ L) +
      ((n : ℝ) - (L : ℝ)) * (∑ d₂ ∈ Finset.range L, KT3 h L d₂) -
      ∑' p : BoxC, KT3 h p.1.1 p.1.2 := by
    linarith
  have hfin_ge_left : ∀ s : Finset (ℕ × ℕ), (∀ p ∈ s, L ≤ p.1) →
      ∑ p ∈ s, |KT3 (F := F) h p.1 p.2| ≤ C₀ / r ^ L := by
    intro s hs
    have h1 : ∑ p ∈ s, |KT3 (F := F) h p.1 p.2| =
        ∑ p ∈ s.attach, |KT3 (F := F) h p.1.1 p.1.2| := (Finset.sum_attach s _).symm
    let emb : {p // p ∈ s} ↪ {p : ℕ × ℕ // L ≤ p.1} :=
      ⟨fun p ↦ ⟨p.1, hs p.1 p.2⟩,
       fun _ _ hEq ↦ Subtype.ext (congrArg (Subtype.val : {p : ℕ × ℕ // L ≤ p.1} → ℕ × ℕ) hEq)⟩
    have h2 : ∑ p ∈ s.attach, |KT3 (F := F) h p.1.1 p.1.2| =
        ∑ q ∈ s.attach.map emb, |KT3 (F := F) h q.1.1 q.1.2| := by
      rw [Finset.sum_map]; rfl
    rw [h1, h2]
    exact ((hsum_abs_KT3.subtype _).sum_le_tsum _ (fun _ _ ↦ abs_nonneg _)).trans (htail_left L)
  have hKLL : |KT3 (F := F) h L L| ≤ C₀ / r ^ L := by
    simpa using hfin_ge_left {(L, L)} (fun p hp ↦ by rw [Finset.mem_singleton.mp hp])
  have hrow : |∑ d₂ ∈ Finset.range L, KT3 (F := F) h L d₂| ≤ C₀ / r ^ L := by
    calc |∑ d₂ ∈ Finset.range L, KT3 (F := F) h L d₂|
        ≤ ∑ d₂ ∈ Finset.range L, |KT3 (F := F) h L d₂| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ p ∈ (Finset.range L).image (fun d₂ ↦ (L, d₂)), |KT3 (F := F) h p.1 p.2| := by
          rw [Finset.sum_image (fun _ _ _ _ hEq ↦ congrArg Prod.snd hEq)]
      _ ≤ C₀ / r ^ L := hfin_ge_left _ fun p hp ↦ by
          obtain ⟨d₂, _, rfl⟩ := Finset.mem_image.mp hp; exact le_rfl
  have hcol : |∑ d₁ ∈ Finset.range L, KT3 (F := F) h d₁ L| ≤ C₀ / r ^ L := by
    have hsym : ∑ d₁ ∈ Finset.range L, KT3 (F := F) h d₁ L =
        ∑ d₁ ∈ Finset.range L, KT3 (F := F) h L d₁ :=
      Finset.sum_congr rfl fun d₁ _ ↦ KT3_symm h d₁ L
    rw [hsym]
    exact hrow
  have hcompl : |∑' p : BoxC, KT3 (F := F) h p.1.1 p.1.2| ≤ 2 * (C₀ / r ^ L) := by
    have h1 : |∑' p : BoxC, KT3 (F := F) h p.1.1 p.1.2| ≤
        ∑' p : BoxC, |KT3 (F := F) h p.1.1 p.1.2| :=
      abs_tsum_le_tsum_abs (hsum_abs_KT3.subtype BoxC)
    set A₁ : Set (ℕ × ℕ) := {p | L ≤ p.1}
    set A₂ : Set (ℕ × ℕ) := {p | L ≤ p.2}
    have hpt : ∀ p : ℕ × ℕ,
        BoxC.indicator (fun p ↦ |KT3 (F := F) h p.1 p.2|) p ≤
        A₁.indicator (fun p ↦ |KT3 (F := F) h p.1 p.2|) p +
        A₂.indicator (fun p ↦ |KT3 (F := F) h p.1 p.2|) p := by
      intro p
      by_cases hp : p ∈ BoxC
      · rw [Set.indicator_of_mem hp]
        have hnot : ¬ (p.1 < L ∧ p.2 < L) := by
          simpa [BoxC, BoxSet, Box, Finset.mem_product, Finset.mem_range] using hp
        by_cases h1p : L ≤ p.1
        · rw [Set.indicator_of_mem (show p ∈ A₁ from h1p)]
          linarith [Set.indicator_nonneg (s := A₂) (fun q _ ↦ abs_nonneg (KT3 (F := F) h q.1 q.2)) p]
        · have h2p : L ≤ p.2 := by omega
          rw [Set.indicator_of_mem (show p ∈ A₂ from h2p)]
          linarith [Set.indicator_nonneg (s := A₁) (fun q _ ↦ abs_nonneg (KT3 (F := F) h q.1 q.2)) p]
      · rw [Set.indicator_of_notMem hp]
        exact add_nonneg
          (Set.indicator_nonneg (fun q _ ↦ abs_nonneg _) p)
          (Set.indicator_nonneg (fun q _ ↦ abs_nonneg _) p)
    have hsum_A1 := hsum_abs_KT3.indicator A₁
    have hsum_A2 := hsum_abs_KT3.indicator A₂
    have h2 : ∑' p : BoxC, |KT3 (F := F) h p.1.1 p.1.2| ≤
        (∑' p : A₁, |KT3 (F := F) h p.1.1 p.1.2|) +
        (∑' p : A₂, |KT3 (F := F) h p.1.1 p.1.2|) := by
      rw [tsum_subtype_eq_tsum_indicator' hsum_abs_KT3 BoxC,
        tsum_subtype_eq_tsum_indicator' hsum_abs_KT3 A₁,
        tsum_subtype_eq_tsum_indicator' hsum_abs_KT3 A₂, ← hsum_A1.tsum_add hsum_A2]
      exact Summable.tsum_le_tsum hpt (hsum_abs_KT3.indicator BoxC) (hsum_A1.add hsum_A2)
    have hA2_eq : ∑' p : A₂, |KT3 (F := F) h p.1.1 p.1.2| =
        ∑' p : A₁, |KT3 (F := F) h p.1.1 p.1.2| := by
      let sw : A₂ ≃ A₁ :=
        { toFun := fun ⟨⟨a, b⟩, hb⟩ ↦ ⟨(b, a), hb⟩
          invFun := fun ⟨⟨a, b⟩, ha⟩ ↦ ⟨(b, a), ha⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
      calc ∑' p : A₂, |KT3 (F := F) h p.1.1 p.1.2|
          = ∑' p : A₂, |KT3 (F := F) h (sw p).1.1 (sw p).1.2| :=
            tsum_congr fun ⟨⟨a, b⟩, _⟩ ↦ by rw [KT3_symm]; rfl
        _ = ∑' p : A₁, |KT3 (F := F) h p.1.1 p.1.2| :=
            Equiv.tsum_eq sw (fun p : A₁ ↦ |KT3 (F := F) h p.1.1 p.1.2|)
    have hA1_le : ∑' p : A₁, |KT3 (F := F) h p.1.1 p.1.2| ≤ C₀ / r ^ L := htail_left L
    linarith
  have hnL_nn : (0 : ℝ) ≤ (n : ℝ) - (L : ℝ) := by
    have : (L : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : L ≤ n)
    linarith
  have hnL_le : (n : ℝ) - (L : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) L]
  have hn1_ge : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hsq_ge1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
  have hlin_le_sq : (n : ℝ) - (L : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
  have hsq_le_sq : ((n : ℝ) - (L : ℝ)) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
  have hCr_nn : 0 ≤ C₀ / r ^ L := div_nonneg hC₀_nn (pow_pos hrpos L).le
  have hcoeff_le :
      |(∑ da ∈ Finset.range (L + 1), ∑ dc ∈ Finset.range (L + 1),
          ((n : ℝ) - (da : ℝ)) * ((n : ℝ) - (dc : ℝ)) * bT3 h da dc) - 𝔖_q h| ≤
      (5 * C₀) * ((n : ℝ) + 1) ^ 2 / r ^ L := by
    rw [hsub_eq]
    have htri : |((n : ℝ) - (L : ℝ)) ^ 2 * KT3 h L L +
        ((n : ℝ) - (L : ℝ)) * (∑ d₁ ∈ Finset.range L, KT3 h d₁ L) +
        ((n : ℝ) - (L : ℝ)) * (∑ d₂ ∈ Finset.range L, KT3 h L d₂) -
        ∑' p : BoxC, KT3 h p.1.1 p.1.2| ≤
        ((n : ℝ) - (L : ℝ)) ^ 2 * |KT3 h L L| +
        ((n : ℝ) - (L : ℝ)) * |∑ d₁ ∈ Finset.range L, KT3 h d₁ L| +
        ((n : ℝ) - (L : ℝ)) * |∑ d₂ ∈ Finset.range L, KT3 h L d₂| +
        |∑' p : BoxC, KT3 h p.1.1 p.1.2| := by
      have h1 := abs_sub
        (((n : ℝ) - (L : ℝ)) ^ 2 * KT3 h L L +
          ((n : ℝ) - (L : ℝ)) * (∑ d₁ ∈ Finset.range L, KT3 h d₁ L) +
          ((n : ℝ) - (L : ℝ)) * (∑ d₂ ∈ Finset.range L, KT3 h L d₂))
        (∑' p : BoxC, KT3 h p.1.1 p.1.2)
      have h2 := abs_add_le
        (((n : ℝ) - (L : ℝ)) ^ 2 * KT3 h L L +
          ((n : ℝ) - (L : ℝ)) * (∑ d₁ ∈ Finset.range L, KT3 h d₁ L))
        (((n : ℝ) - (L : ℝ)) * (∑ d₂ ∈ Finset.range L, KT3 h L d₂))
      have h3 := abs_add_le
        (((n : ℝ) - (L : ℝ)) ^ 2 * KT3 h L L)
        (((n : ℝ) - (L : ℝ)) * (∑ d₁ ∈ Finset.range L, KT3 h d₁ L))
      have habs_sq : |((n : ℝ) - (L : ℝ)) ^ 2 * KT3 h L L| =
          ((n : ℝ) - (L : ℝ)) ^ 2 * |KT3 h L L| := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      have habs_d1 : |((n : ℝ) - (L : ℝ)) * (∑ d₁ ∈ Finset.range L, KT3 h d₁ L)| =
          ((n : ℝ) - (L : ℝ)) * |∑ d₁ ∈ Finset.range L, KT3 h d₁ L| := by
        rw [abs_mul, abs_of_nonneg hnL_nn]
      have habs_d2 : |((n : ℝ) - (L : ℝ)) * (∑ d₂ ∈ Finset.range L, KT3 h L d₂)| =
          ((n : ℝ) - (L : ℝ)) * |∑ d₂ ∈ Finset.range L, KT3 h L d₂| := by
        rw [abs_mul, abs_of_nonneg hnL_nn]
      linarith
    have hb1 : ((n : ℝ) - (L : ℝ)) ^ 2 * |KT3 h L L| ≤ ((n : ℝ) + 1) ^ 2 * (C₀ / r ^ L) :=
      mul_le_mul hsq_le_sq hKLL (abs_nonneg _) (by positivity)
    have hb2 : ((n : ℝ) - (L : ℝ)) * |∑ d₁ ∈ Finset.range L, KT3 h d₁ L| ≤
        ((n : ℝ) + 1) ^ 2 * (C₀ / r ^ L) :=
      mul_le_mul hlin_le_sq hcol (abs_nonneg _) (by positivity)
    have hb3 : ((n : ℝ) - (L : ℝ)) * |∑ d₂ ∈ Finset.range L, KT3 h L d₂| ≤
        ((n : ℝ) + 1) ^ 2 * (C₀ / r ^ L) :=
      mul_le_mul hlin_le_sq hrow (abs_nonneg _) (by positivity)
    have hb4 : |∑' p : BoxC, KT3 h p.1.1 p.1.2| ≤
        2 * (((n : ℝ) + 1) ^ 2 * (C₀ / r ^ L)) := by
      have : C₀ / r ^ L ≤ ((n : ℝ) + 1) ^ 2 * (C₀ / r ^ L) :=
        le_mul_of_one_le_left hCr_nn hsq_ge1
      linarith
    have hsum5 : ((n : ℝ) + 1) ^ 2 * (C₀ / r ^ L) + ((n : ℝ) + 1) ^ 2 * (C₀ / r ^ L) +
        ((n : ℝ) + 1) ^ 2 * (C₀ / r ^ L) + 2 * (((n : ℝ) + 1) ^ 2 * (C₀ / r ^ L)) =
        5 * C₀ * ((n : ℝ) + 1) ^ 2 / r ^ L := by ring
    linarith
  calc |(∑ da ∈ Finset.range (L + 1), ∑ dc ∈ Finset.range (L + 1),
          ((n : ℝ) - (da : ℝ)) * ((n : ℝ) - (dc : ℝ)) * bT3 h da dc) - 𝔖_q h| *
          (Nat.card F : ℝ) ^ n
      ≤ (5 * C₀ * ((n : ℝ) + 1) ^ 2 / r ^ L) * (Nat.card F : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right hcoeff_le hq_nonneg
    _ = 5 * C₀ * ((n : ℝ) + 1) ^ 2 * (Nat.card F : ℝ) ^ n / r ^ L := by ring

/-- Convergence of `T₃` at `r = √q`:
`|T₃ - 𝔖_q h * q ^ n| ≤ C * (n + 1)^2 * q ^ (n - L / 2)` for all `2 * L ≤ n` and `h.degree < n`. -/
theorem T3_sub_singularSeries_le {h : F[X]} (hh : h ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n L : ℕ, 2 * L ≤ n → h.degree < n →
      |(∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
          (vonMangoldtLe L f : ℝ) * (vonMangoldtLe L (f + h) : ℝ)) -
        𝔖_q h * (Nat.card F : ℝ) ^ n| ≤
        C * ((n : ℝ) + 1) ^ 2 * (Nat.card F : ℝ) ^ ((n : ℝ) - (L : ℝ) / 2) := by
  set q : ℝ := (Nat.card F : ℝ)
  have hq2 : (2 : ℝ) ≤ q := by
    simp only [q]
    exact_mod_cast (Nat.succ_le_of_lt (Finite.one_lt_card : 1 < Nat.card F))
  have hqpos : 0 < q := by linarith
  have hr1 : 1 ≤ Real.sqrt q := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have hrlt : Real.sqrt q < q := by
    have h1 : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hqpos.le
    have h2 : 1 < Real.sqrt q := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
    nlinarith
  obtain ⟨C, hC0, hC⟩ := T3_sub_singularSeries_le_of_lt (F := F) hh hr1 hrlt
  refine ⟨C, hC0, fun n L hL hhdeg ↦ ?_⟩
  calc |(∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
          (vonMangoldtLe L f : ℝ) * (vonMangoldtLe L (f + h) : ℝ)) -
        𝔖_q h * q ^ n|
      ≤ C * ((n : ℝ) + 1) ^ 2 * q ^ n / (Real.sqrt q) ^ L := hC n L hL hhdeg
    _ = C * ((n : ℝ) + 1) ^ 2 * (q ^ n / (Real.sqrt q) ^ L) := by ring
    _ = C * ((n : ℝ) + 1) ^ 2 * q ^ ((n : ℝ) - (L : ℝ) / 2) := by
        rw [pow_div_sqrt_pow_eq_rpow hqpos n L]

/-- **Main-Term Convergence (`2 * M₁ - T₃`)**: general `(n, L)` form for `2 * L ≤ n`, `h.degree < n`. -/
theorem main_term_sub_singularSeries_le_general {h : F[X]} (hh : h ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n L : ℕ, 2 * L ≤ n → h.degree < n →
      |(2 * M1Term (F := F) L n h -
          ∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
            (vonMangoldtLe L f : ℝ) * (vonMangoldtLe L (f + h) : ℝ)) -
        𝔖_q h * (Nat.card F : ℝ) ^ n| ≤
        C * ((n : ℝ) + 1) ^ 2 * (Nat.card F : ℝ) ^ ((n : ℝ) - (L : ℝ) / 2) := by
  obtain ⟨C₁, hC₁, hM₁⟩ := M1_sub_singularSeries_le (F := F) hh
  obtain ⟨C₃, hC₃, hT₃⟩ := T3_sub_singularSeries_le (F := F) hh
  refine ⟨2 * C₁ + C₃, by linarith, fun n L hL hhdeg ↦ ?_⟩
  have h1 := hM₁ n L (by omega)
  have h3 := hT₃ n L hL hhdeg
  have hrew : (2 * M1Term (F := F) L n h -
        ∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
          (vonMangoldtLe L f : ℝ) * (vonMangoldtLe L (f + h) : ℝ)) -
      𝔖_q h * (Nat.card F : ℝ) ^ n =
      2 * (M1Term (F := F) L n h - 𝔖_q h * (Nat.card F : ℝ) ^ n) -
      ((∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
          (vonMangoldtLe L f : ℝ) * (vonMangoldtLe L (f + h) : ℝ)) -
        𝔖_q h * (Nat.card F : ℝ) ^ n) := by ring
  rw [hrew]
  have hqpos : (0 : ℝ) < (Nat.card F : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hrpow_nn : 0 ≤ (Nat.card F : ℝ) ^ ((n : ℝ) - (L : ℝ) / 2) :=
    Real.rpow_nonneg hqpos.le _
  have hn1 : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := by
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  have htri : |2 * (M1Term (F := F) L n h - 𝔖_q h * (Nat.card F : ℝ) ^ n) -
      ((∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
          (vonMangoldtLe L f : ℝ) * (vonMangoldtLe L (f + h) : ℝ)) -
        𝔖_q h * (Nat.card F : ℝ) ^ n)| ≤
      2 * |M1Term (F := F) L n h - 𝔖_q h * (Nat.card F : ℝ) ^ n| +
      |(∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
          (vonMangoldtLe L f : ℝ) * (vonMangoldtLe L (f + h) : ℝ)) -
        𝔖_q h * (Nat.card F : ℝ) ^ n| := by
    have := abs_sub (2 * (M1Term (F := F) L n h - 𝔖_q h * (Nat.card F : ℝ) ^ n))
      ((∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
          (vonMangoldtLe L f : ℝ) * (vonMangoldtLe L (f + h) : ℝ)) -
        𝔖_q h * (Nat.card F : ℝ) ^ n)
    rwa [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at this
  have hM1_sq : C₁ * ((n : ℝ) + 1) * (Nat.card F : ℝ) ^ ((n : ℝ) - (L : ℝ) / 2) ≤
      C₁ * ((n : ℝ) + 1) ^ 2 * (Nat.card F : ℝ) ^ ((n : ℝ) - (L : ℝ) / 2) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn1 hC₁) hrpow_nn
  nlinarith

/-- Helper: at `L = 9 * n / 20`, `((n : ℝ) + 1)^2 * q^(n - L/2) ≤ C' * q^((1 - 1/10) * n)`. -/
lemma sq_mul_rpow_nine_twentieths_le {q : ℝ} (hq : 1 < q) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ n : ℕ,
      ((n : ℝ) + 1) ^ 2 * q ^ ((n : ℝ) - ((9 * n / 20 : ℕ) : ℝ) / 2) ≤
        C' * q ^ ((1 - 1 / 10 : ℝ) * (n : ℝ)) := by
  have hqpos : 0 < q := by linarith
  have hb : 1 < q ^ (1 / 8 : ℝ) := Real.one_lt_rpow hq (by norm_num)
  obtain ⟨C₀, hC₀, hpow⟩ := exists_sq_le_mul_pow hb
  refine ⟨C₀ * q ^ (1 / 2 : ℝ), by positivity, fun n ↦ ?_⟩
  have hdiv_le : (9 * (n : ℝ)) / 20 - 1 ≤ ((9 * n / 20 : ℕ) : ℝ) := by
    have hnat : 9 * n < 20 * (9 * n / 20 + 1) := by omega
    have hreal : (9 * (n : ℝ)) < 20 * (((9 * n / 20 : ℕ) : ℝ) + 1) := by exact_mod_cast hnat
    linarith
  have hexp_le : (n : ℝ) - ((9 * n / 20 : ℕ) : ℝ) / 2 ≤
      (1 - 1 / 10 : ℝ) * (n : ℝ) - (1 / 8 : ℝ) * (n : ℝ) + (1 / 2 : ℝ) := by
    linarith
  have hrpow_le : q ^ ((n : ℝ) - ((9 * n / 20 : ℕ) : ℝ) / 2) ≤
      q ^ ((1 - 1 / 10 : ℝ) * (n : ℝ) - (1 / 8 : ℝ) * (n : ℝ) + (1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hq.le hexp_le
  have hsplit : q ^ ((1 - 1 / 10 : ℝ) * (n : ℝ) - (1 / 8 : ℝ) * (n : ℝ) + (1 / 2 : ℝ)) =
      q ^ ((1 - 1 / 10 : ℝ) * (n : ℝ)) * q ^ (-(1 / 8 : ℝ) * (n : ℝ)) * q ^ (1 / 2 : ℝ) := by
    rw [Real.rpow_add hqpos, sub_eq_add_neg, Real.rpow_add hqpos, neg_mul]
  have hcancel : (q ^ (1 / 8 : ℝ)) ^ n * q ^ (-(1 / 8 : ℝ) * (n : ℝ)) = 1 := by
    rw [← Real.rpow_natCast (q ^ (1 / 8 : ℝ)) n, ← Real.rpow_mul hqpos.le, ← Real.rpow_add hqpos]
    have : (1 / 8 : ℝ) * (n : ℝ) + -(1 / 8 : ℝ) * (n : ℝ) = 0 := by ring
    rw [this, Real.rpow_zero]
  calc ((n : ℝ) + 1) ^ 2 * q ^ ((n : ℝ) - ((9 * n / 20 : ℕ) : ℝ) / 2)
      ≤ (C₀ * (q ^ (1 / 8 : ℝ)) ^ n) *
          (q ^ ((1 - 1 / 10 : ℝ) * (n : ℝ)) * q ^ (-(1 / 8 : ℝ) * (n : ℝ)) * q ^ (1 / 2 : ℝ)) :=
        mul_le_mul (hpow n) (hsplit ▸ hrpow_le) (Real.rpow_nonneg hqpos.le _) (by positivity)
    _ = (C₀ * q ^ (1 / 2 : ℝ)) * q ^ ((1 - 1 / 10 : ℝ) * (n : ℝ)) *
          ((q ^ (1 / 8 : ℝ)) ^ n * q ^ (-(1 / 8 : ℝ) * (n : ℝ))) := by ring
    _ = C₀ * q ^ (1 / 2 : ℝ) * q ^ ((1 - 1 / 10 : ℝ) * (n : ℝ)) := by rw [hcancel, mul_one]

/-- **Main-Term Convergence at `L = 9 * n / 20`**:
`|(2 * M₁ - T₃) - 𝔖_q h * q ^ n| ≤ C * q ^ ((1 - 1 / 10) * n)` for all `n` with `h.degree < n`. -/
theorem main_term_sub_singularSeries_le {h : F[X]} (hh : h ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, h.degree < n →
      |(2 * M1Term (F := F) (9 * n / 20) n h -
          ∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
            (vonMangoldtLe (9 * n / 20) f : ℝ) * (vonMangoldtLe (9 * n / 20) (f + h) : ℝ)) -
        𝔖_q h * (Nat.card F : ℝ) ^ n| ≤
        C * (Nat.card F : ℝ) ^ ((1 - 1 / 10 : ℝ) * (n : ℝ)) := by
  have hq : (1 : ℝ) < Nat.card F := by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card F)
  obtain ⟨C₁, hC₁, hmain⟩ := main_term_sub_singularSeries_le_general (F := F) hh
  obtain ⟨C₂, hC₂, hsq⟩ := sq_mul_rpow_nine_twentieths_le hq
  refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂, fun n hhdeg ↦ ?_⟩
  have h2L : 2 * (9 * n / 20) ≤ n := by omega
  calc |(2 * M1Term (F := F) (9 * n / 20) n h -
          ∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
            (vonMangoldtLe (9 * n / 20) f : ℝ) * (vonMangoldtLe (9 * n / 20) (f + h) : ℝ)) -
        𝔖_q h * (Nat.card F : ℝ) ^ n|
      ≤ C₁ * (((n : ℝ) + 1) ^ 2 * (Nat.card F : ℝ) ^ ((n : ℝ) - ((9 * n / 20 : ℕ) : ℝ) / 2)) := by
        simpa [mul_assoc] using hmain n (9 * n / 20) h2L hhdeg
    _ ≤ C₁ * (C₂ * (Nat.card F : ℝ) ^ ((1 - 1 / 10 : ℝ) * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left (hsq n) hC₁
    _ = C₁ * C₂ * (Nat.card F : ℝ) ^ ((1 - 1 / 10 : ℝ) * (n : ℝ)) := by ring

/-- **Region 4A bound (general `1 ≤ r < |F|`)**:
`|(region4ATerm L n h : ℝ)| ≤ C * (n + 1)^2 * q ^ n / r ^ L` for all `n, L` with `h.degree < n`. -/
theorem region4A_bound_of_lt {h : F[X]} (hh : h ≠ 0) {r : ℝ}
    (hr1 : 1 ≤ r) (hr : r < Nat.card F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n L : ℕ, h.degree < n →
      |(region4ATerm (F := F) L n h : ℝ)| ≤
        C * ((n : ℝ) + 1) ^ 2 * (Nat.card F : ℝ) ^ n / r ^ L := by
  have hr0 : 0 ≤ r := by linarith
  have hrpos : 0 < r := by linarith
  set C₀ : ℝ := ∑' p : {m : F[X] // m.Monic} × {m : F[X] // m.Monic},
    |kT3 h p.1.1 p.2.1| * r ^ p.1.1.natDegree
  have hC₀_nn : 0 ≤ C₀ := tsum_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hr0 _)
  obtain ⟨hsum_abs_KT3, htail_left⟩ := tsum_abs_KT3_ge_left_le (F := F) hh hr1 hr
  refine ⟨4 * C₀, by linarith, fun n L hhdeg ↦ ?_⟩
  have hq_nonneg : (0 : ℝ) ≤ (Nat.card F : ℝ) ^ n := by positivity
  rw [region4A_real_eq_sum_bT3 hhdeg, abs_mul, abs_of_nonneg hq_nonneg]
  have hfin_ge_left : ∀ s : Finset (ℕ × ℕ), (∀ p ∈ s, L ≤ p.1) →
      ∑ p ∈ s, |KT3 (F := F) h p.1 p.2| ≤ C₀ / r ^ L := by
    intro s hs
    have h1 : ∑ p ∈ s, |KT3 (F := F) h p.1 p.2| =
        ∑ p ∈ s.attach, |KT3 (F := F) h p.1.1 p.1.2| := (Finset.sum_attach s _).symm
    let emb : {p // p ∈ s} ↪ {p : ℕ × ℕ // L ≤ p.1} :=
      ⟨fun p ↦ ⟨p.1, hs p.1 p.2⟩,
       fun _ _ hEq ↦ Subtype.ext (congrArg (Subtype.val : {p : ℕ × ℕ // L ≤ p.1} → ℕ × ℕ) hEq)⟩
    have h2 : ∑ p ∈ s.attach, |KT3 (F := F) h p.1.1 p.1.2| =
        ∑ q ∈ s.attach.map emb, |KT3 (F := F) h q.1.1 q.1.2| := by
      rw [Finset.sum_map]; rfl
    rw [h1, h2]
    exact ((hsum_abs_KT3.subtype _).sum_le_tsum _ (fun _ _ ↦ abs_nonneg _)).trans (htail_left L)
  have hbox_le : ∀ a b : ℕ, L ≤ a →
      ∑ da ∈ Finset.Ioc L n, ∑ dc ∈ Finset.Ioc L n,
        |KT3 (F := F) h (da - (if a = L then 1 else 0)) (dc - (if b = L then 1 else 0))| ≤
      C₀ / r ^ L := by
    intro a b _
    -- Prove directly for the 4 shifts via `Finset.sum_product'` and `Finset.sum_image`!
    set fshift : ℕ × ℕ → ℕ × ℕ := fun p ↦
      (p.1 - (if a = L then 1 else 0), p.2 - (if b = L then 1 else 0))
    have hinj : Set.InjOn fshift ↑(Finset.Ioc L n ×ˢ Finset.Ioc L n) := by
      intro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ hEq
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Ioc] at h₁ h₂
      have hx : x₁ - (if a = L then 1 else 0) = x₂ - (if a = L then 1 else 0) :=
        congrArg Prod.fst hEq
      have hy : y₁ - (if b = L then 1 else 0) = y₂ - (if b = L then 1 else 0) :=
        congrArg Prod.snd hEq
      have hx_eq : x₁ = x₂ := by split_ifs at hx <;> omega
      have hy_eq : y₁ = y₂ := by split_ifs at hy <;> omega
      exact Prod.ext hx_eq hy_eq
    rw [← Finset.sum_product']
    have himg : ∑ p ∈ Finset.Ioc L n ×ˢ Finset.Ioc L n,
          |KT3 (F := F) h (fshift p).1 (fshift p).2| =
        ∑ q ∈ (Finset.Ioc L n ×ˢ Finset.Ioc L n).image fshift,
          |KT3 (F := F) h q.1 q.2| :=
      (Finset.sum_image (f := fun q : ℕ × ℕ ↦ |KT3 (F := F) h q.1 q.2|) hinj).symm
    change ∑ p ∈ Finset.Ioc L n ×ˢ Finset.Ioc L n,
        |KT3 (F := F) h (fshift p).1 (fshift p).2| ≤ C₀ / r ^ L
    rw [himg]
    refine hfin_ge_left _ fun q hq ↦ ?_
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hq
    rw [Finset.mem_product, Finset.mem_Ioc, Finset.mem_Ioc] at hxy
    dsimp only [fshift]
    split_ifs <;> omega
  have hsum_b : ∑ da ∈ Finset.Ioc L n, ∑ dc ∈ Finset.Ioc L (n - da), |bT3 (F := F) h da dc| ≤
      4 * (C₀ / r ^ L) := by
    have hsub_dc : ∑ da ∈ Finset.Ioc L n, ∑ dc ∈ Finset.Ioc L (n - da), |bT3 (F := F) h da dc| ≤
        ∑ da ∈ Finset.Ioc L n, ∑ dc ∈ Finset.Ioc L n, |bT3 (F := F) h da dc| := by
      refine Finset.sum_le_sum fun da _ ↦ ?_
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun dc hdc ↦ ?_) (fun _ _ _ ↦ abs_nonneg _)
      rw [Finset.mem_Ioc] at hdc ⊢
      omega
    have hterm : ∀ da ∈ Finset.Ioc L n, ∀ dc ∈ Finset.Ioc L n,
        |bT3 (F := F) h da dc| ≤
          |KT3 (F := F) h da dc| + |KT3 (F := F) h (da - 1) dc| +
          |KT3 (F := F) h da (dc - 1)| + |KT3 (F := F) h (da - 1) (dc - 1)| := by
      intro da hda dc hdc
      rw [Finset.mem_Ioc] at hda hdc
      have hfd := fin_diff_bilinear (bT3 (F := F) h) (by omega : 1 ≤ da) (by omega : 1 ≤ dc)
      dsimp only at hfd
      simp_rw [← KT3_eq_sum_bT3 h] at hfd
      rw [hfd]
      have h1 := abs_add_le
        (KT3 (F := F) h da dc - KT3 (F := F) h (da - 1) dc - KT3 (F := F) h da (dc - 1))
        (KT3 (F := F) h (da - 1) (dc - 1))
      have h2 := abs_sub (KT3 (F := F) h da dc - KT3 (F := F) h (da - 1) dc)
        (KT3 (F := F) h da (dc - 1))
      have h3 := abs_sub (KT3 (F := F) h da dc) (KT3 (F := F) h (da - 1) dc)
      linarith
    have hle4 : ∑ da ∈ Finset.Ioc L n, ∑ dc ∈ Finset.Ioc L n, |bT3 (F := F) h da dc| ≤
        (∑ da ∈ Finset.Ioc L n, ∑ dc ∈ Finset.Ioc L n, |KT3 (F := F) h da dc|) +
        (∑ da ∈ Finset.Ioc L n, ∑ dc ∈ Finset.Ioc L n, |KT3 (F := F) h (da - 1) dc|) +
        (∑ da ∈ Finset.Ioc L n, ∑ dc ∈ Finset.Ioc L n, |KT3 (F := F) h da (dc - 1)|) +
        (∑ da ∈ Finset.Ioc L n, ∑ dc ∈ Finset.Ioc L n, |KT3 (F := F) h (da - 1) (dc - 1)|) := by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun da hda ↦ Finset.sum_le_sum fun dc hdc ↦ hterm da hda dc hdc
    have hs1 : ∑ da ∈ Finset.Ioc L n, ∑ dc ∈ Finset.Ioc L n, |KT3 (F := F) h da dc| ≤
        C₀ / r ^ L := by simpa using hbox_le (L + 1) (L + 1) (by omega)
    have hs2 : ∑ da ∈ Finset.Ioc L n, ∑ dc ∈ Finset.Ioc L n, |KT3 (F := F) h (da - 1) dc| ≤
        C₀ / r ^ L := by simpa using hbox_le L (L + 1) le_rfl
    have hs3 : ∑ da ∈ Finset.Ioc L n, ∑ dc ∈ Finset.Ioc L n, |KT3 (F := F) h da (dc - 1)| ≤
        C₀ / r ^ L := by simpa using hbox_le (L + 1) L (by omega)
    have hs4 : ∑ da ∈ Finset.Ioc L n, ∑ dc ∈ Finset.Ioc L n, |KT3 (F := F) h (da - 1) (dc - 1)| ≤
        C₀ / r ^ L := by simpa using hbox_le L L le_rfl
    linarith
  have hcoeff_le : |∑ da ∈ Finset.Ioc L n, ∑ dc ∈ Finset.Ioc L (n - da),
        ((n : ℝ) - (da : ℝ)) * ((n : ℝ) - (dc : ℝ)) * bT3 h da dc| ≤
      4 * C₀ * ((n : ℝ) + 1) ^ 2 / r ^ L := by
    calc |∑ da ∈ Finset.Ioc L n, ∑ dc ∈ Finset.Ioc L (n - da),
            ((n : ℝ) - (da : ℝ)) * ((n : ℝ) - (dc : ℝ)) * bT3 h da dc|
        ≤ ∑ da ∈ Finset.Ioc L n, |∑ dc ∈ Finset.Ioc L (n - da),
            ((n : ℝ) - (da : ℝ)) * ((n : ℝ) - (dc : ℝ)) * bT3 h da dc| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ da ∈ Finset.Ioc L n, ∑ dc ∈ Finset.Ioc L (n - da),
            |((n : ℝ) - (da : ℝ)) * ((n : ℝ) - (dc : ℝ)) * bT3 h da dc| :=
          Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ da ∈ Finset.Ioc L n, ∑ dc ∈ Finset.Ioc L (n - da),
            ((n : ℝ) + 1) ^ 2 * |bT3 h da dc| := by
          refine Finset.sum_le_sum fun da hda ↦ Finset.sum_le_sum fun dc hdc ↦ ?_
          rw [Finset.mem_Ioc] at hda hdc
          rw [abs_mul, abs_mul]
          have hda_nn : (0 : ℝ) ≤ (n : ℝ) - (da : ℝ) := by
            have : (da : ℝ) ≤ (n : ℝ) := by exact_mod_cast hda.2
            linarith
          have hdc_nn : (0 : ℝ) ≤ (n : ℝ) - (dc : ℝ) := by
            have : (dc : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : dc ≤ n)
            linarith
          rw [abs_of_nonneg hda_nn, abs_of_nonneg hdc_nn]
          have hmul_le : ((n : ℝ) - (da : ℝ)) * ((n : ℝ) - (dc : ℝ)) ≤ ((n : ℝ) + 1) ^ 2 := by
            have h1 : (n : ℝ) - (da : ℝ) ≤ (n : ℝ) + 1 := by
              linarith [Nat.cast_nonneg (α := ℝ) da]
            have h2 : (n : ℝ) - (dc : ℝ) ≤ (n : ℝ) + 1 := by
              linarith [Nat.cast_nonneg (α := ℝ) dc]
            nlinarith
          exact mul_le_mul_of_nonneg_right hmul_le (abs_nonneg _)
      _ = ((n : ℝ) + 1) ^ 2 *
            ∑ da ∈ Finset.Ioc L n, ∑ dc ∈ Finset.Ioc L (n - da), |bT3 h da dc| := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum]
      _ ≤ ((n : ℝ) + 1) ^ 2 * (4 * (C₀ / r ^ L)) :=
          mul_le_mul_of_nonneg_left hsum_b (by positivity)
      _ = 4 * C₀ * ((n : ℝ) + 1) ^ 2 / r ^ L := by ring
  calc |∑ da ∈ Finset.Ioc L n, ∑ dc ∈ Finset.Ioc L (n - da),
          ((n : ℝ) - (da : ℝ)) * ((n : ℝ) - (dc : ℝ)) * bT3 h da dc| * (Nat.card F : ℝ) ^ n
      ≤ (4 * C₀ * ((n : ℝ) + 1) ^ 2 / r ^ L) * (Nat.card F : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right hcoeff_le hq_nonneg
    _ = 4 * C₀ * ((n : ℝ) + 1) ^ 2 * (Nat.card F : ℝ) ^ n / r ^ L := by ring

/-- **Region 4A bound at `r = √q`**:
`|(region4ATerm L n h : ℝ)| ≤ C * (n + 1)^2 * q ^ (n - L / 2)` for all `n, L` with `h.degree < n`. -/
theorem region4A_bound {h : F[X]} (hh : h ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n L : ℕ, h.degree < n →
      |(region4ATerm (F := F) L n h : ℝ)| ≤
        C * ((n : ℝ) + 1) ^ 2 * (Nat.card F : ℝ) ^ ((n : ℝ) - (L : ℝ) / 2) := by
  set q : ℝ := (Nat.card F : ℝ)
  have hq2 : (2 : ℝ) ≤ q := by
    simp only [q]
    exact_mod_cast (Nat.succ_le_of_lt (Finite.one_lt_card : 1 < Nat.card F))
  have hqpos : 0 < q := by linarith
  have hr1 : 1 ≤ Real.sqrt q := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have hrlt : Real.sqrt q < q := by
    have h1 : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hqpos.le
    have h2 : 1 < Real.sqrt q := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
    nlinarith
  obtain ⟨C, hC0, hC⟩ := region4A_bound_of_lt (F := F) hh hr1 hrlt
  refine ⟨C, hC0, fun n L hhdeg ↦ ?_⟩
  calc |(region4ATerm (F := F) L n h : ℝ)|
      ≤ C * ((n : ℝ) + 1) ^ 2 * q ^ n / (Real.sqrt q) ^ L := hC n L hhdeg
    _ = C * ((n : ℝ) + 1) ^ 2 * (q ^ n / (Real.sqrt q) ^ L) := by ring
    _ = C * ((n : ℝ) + 1) ^ 2 * q ^ ((n : ℝ) - (L : ℝ) / 2) := by
        rw [pow_div_sqrt_pow_eq_rpow hqpos n L]

/-- **Region 4A bound at `L = 9 * n / 20`**:
`|(region4ATerm (9 * n / 20) n h : ℝ)| ≤ C * q ^ ((1 - 1 / 10) * n)` for all `n` with `h.degree < n`. -/
theorem region4A_bound_nine_twentieths {h : F[X]} (hh : h ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, h.degree < n →
      |(region4ATerm (F := F) (9 * n / 20) n h : ℝ)| ≤
        C * (Nat.card F : ℝ) ^ ((1 - 1 / 10 : ℝ) * (n : ℝ)) := by
  have hq : (1 : ℝ) < Nat.card F := by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card F)
  obtain ⟨C₁, hC₁, h4A⟩ := region4A_bound (F := F) hh
  obtain ⟨C₂, hC₂, hsq⟩ := sq_mul_rpow_nine_twentieths_le hq
  refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂, fun n hhdeg ↦ ?_⟩
  calc |(region4ATerm (F := F) (9 * n / 20) n h : ℝ)|
      ≤ C₁ * (((n : ℝ) + 1) ^ 2 * (Nat.card F : ℝ) ^ ((n : ℝ) - ((9 * n / 20 : ℕ) : ℝ) / 2)) := by
        simpa [mul_assoc] using h4A n (9 * n / 20) hhdeg
    _ ≤ C₁ * (C₂ * (Nat.card F : ℝ) ^ ((1 - 1 / 10 : ℝ) * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left (hsq n) hC₁
    _ = C₁ * C₂ * (Nat.card F : ℝ) ^ ((1 - 1 / 10 : ℝ) * (n : ℝ)) := by ring

end MainTermT3AndRegion4A

end MainTermAndRegion4A

end ChowlaAndTwinPrimeOverFqT
