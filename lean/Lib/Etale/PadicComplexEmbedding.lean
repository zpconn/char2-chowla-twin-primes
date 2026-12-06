/-
Adapted from AxiomMath/LeanEval-solutions (`stacks/LeanEval/Chowla/ChowlaDraft/Etale/`),
licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# A ring embedding `ℚ_ℓ →+* ℂ`

`ChowlaDraft.nonempty_padic_ringHom_complex`: there is a ring homomorphism `ℚ_[ℓ] →+* ℂ`.
Route: `ℚ_ℓ ↪ AlgebraicClosure ℚ_ℓ ≃+* ℂ`, both algebraically closed of characteristic zero and
cardinality `𝔠`. The bound `#ℚ_ℓ ≤ 𝔠` follows the proof of `mk_padic_le_mk_complex`
in AxiomMath/Stacks (`WeilIIRepresentationWeights`).
-/

@[expose] public section

open scoped Cardinal

namespace ChowlaDraft

/-- `#ℚ_ℓ ≤ 𝔠`: `ℚ_ℓ` is a quotient of a set of sequences of rationals. -/
theorem mk_padic_le_continuum (ℓ : ℕ) [Fact ℓ.Prime] : Cardinal.mk ℚ_[ℓ] ≤ 𝔠 := by
  calc Cardinal.mk ℚ_[ℓ] ≤ Cardinal.mk (PadicSeq ℓ) :=
        Cardinal.mk_le_of_surjective (f := Padic.mk) fun x =>
          Quotient.inductionOn x fun s => ⟨s, rfl⟩
    _ ≤ Cardinal.mk (ℕ → ℚ) := Cardinal.mk_le_of_injective Subtype.val_injective
    _ = 𝔠 := by
      rw [← Cardinal.power_def, Cardinal.mk_eq_aleph0 ℚ,
        Cardinal.mk_eq_aleph0 ℕ, Cardinal.aleph0_power_aleph0]

/-- **`ℚ_ℓ` embeds into `ℂ`.** -/
theorem nonempty_padic_ringHom_complex (ℓ : ℕ) [Fact ℓ.Prime] :
    Nonempty (ℚ_[ℓ] →+* ℂ) := by
  set K := AlgebraicClosure ℚ_[ℓ]
  have hle : Cardinal.mk K ≤ 𝔠 := by
    refine (Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[ℓ] K).trans ?_
    exact max_le (mk_padic_le_continuum ℓ) Cardinal.aleph0_le_continuum
  have hge : 𝔠 ≤ Cardinal.mk K :=
    (continuum_le_cardinal_of_nontriviallyNormedField ℚ_[ℓ]).trans
      (Cardinal.mk_le_of_injective (algebraMap ℚ_[ℓ] K).injective)
  have hK : Cardinal.mk K = Cardinal.mk ℂ := by
    rw [Cardinal.mk_complex]; exact le_antisymm hle hge
  have hK' : Cardinal.aleph0 < Cardinal.mk K := by
    rw [hK, Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero (K := K) (L := ℂ) hK'
    (Cardinal.eq.1 hK)
  exact ⟨e.toRingHom.comp (algebraMap ℚ_[ℓ] K)⟩

end ChowlaDraft
