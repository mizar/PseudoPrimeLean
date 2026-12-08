/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import
  PseudoPrime.AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.FamilyExceptionalConductors
import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.CompletedLFunctionConj

/-! # Real exceptional zeros from a single family occurrence -/

namespace PseudoPrime.AnalyticNumberTheory.DirichletLFunction.LogFreeDensity

/-- If the family ledger in the specified rectangle has at most one occurrence,
a primitive nonprincipal zero in it is real and its character is quadratic.
Conjugation produces another occurrence, so the character and zero coordinates
must agree. This extracts the exceptional character from a zero count. -/
public theorem single_occurrence_is_quadratic {T H : ℕ} {σ : ℝ} {q : Fin T}
    {χ : DirichletCharacter ℂ (q.val + 1)} (hn : χ ≠ 1) (hp : χ.IsPrimitive)
    {ρ : ℂ} (hz : χ.completedLFunction ρ = 0) (hlo : σ ≤ ρ.re) (hh : |ρ.im| ≤ H)
    (hcard : (occurrenceLedger T σ H).card ≤ 1) : χ.IsQuadratic ∧ ρ.im = 0 := by
  have hn' : χ⁻¹ ≠ 1 := fun h ↦ hn (inv_eq_one.mp h)
  have hc' := completed_conj χ ρ
  rw [hz, map_zero] at hc'
  let ρ' := starRingEnd ℂ ρ
  have hz' : χ⁻¹.completedLFunction ρ' = 0 := hc'.symm
  have heRe : ρ'.re = ρ.re := Complex.conj_re _
  have heIm : ρ'.im = -ρ.im := Complex.conj_im _
  have hh' : |ρ'.im| ≤ H := by simpa only [heIm, abs_neg] using hh
  let i : Fin (analyticOrderNatAt χ.completedLFunction ρ) :=
    ⟨0, completed_zero_orderNat_pos χ hn hz⟩
  let j : Fin (analyticOrderNatAt χ⁻¹.completedLFunction ρ') :=
    ⟨0, completed_zero_orderNat_pos χ⁻¹ hn' hz'⟩
  have hi := ledger_mem_of_coords (q := q) i hn hp hz hlo
    (completedLFunction_zero_re_lt_one hn hz).le hh
  have hj := ledger_mem_of_coords (q := q) j hn' hp.inv hz' (heRe ▸ hlo)
    (completedLFunction_zero_re_lt_one hn' hz').le hh'
  have he := Finset.card_le_one.mp hcard _ hi _ hj
  have hpair : (⟨χ, ρ, i⟩ : Σ ψ : DirichletCharacter ℂ (q.val + 1),
      Σ z : ℂ, Fin (analyticOrderNatAt ψ.completedLFunction z)) = ⟨χ⁻¹, ρ', j⟩ :=
    eq_of_heq (Sigma.mk.inj_iff.mp he).2
  have hχ := (Sigma.mk.inj_iff.mp hpair).1
  have hρ : ρ = ρ' := congrArg occurrenceValue he
  have him := (congrArg Complex.im hρ).trans heIm
  refine ⟨MulChar.isQuadratic_iff_sq_eq_one.mpr ?_, ?_⟩
  · exact (pow_two χ).trans ((congrArg (χ * ·) hχ).trans (mul_inv_cancel χ))
  · linarith only [him]

/-- At fixed height, every conductor in the exceptional ledger with threshold
`1 - c / log R` eventually exceeds any prescribed bound `m`.
A positive conductor at most `m` would divide `m!`, which eventually has
no exceptional divisor. -/
public theorem eventually_exceptional_gt {c : ℝ} (hc : 0 < c) (H m : ℕ) :
    ∀ᶠ R : ℕ in Filter.atTop,
      ∀ e ∈ exceptionalConductorsAtHeight R H (1 - c / Real.log R), m < e := by
  refine (eventually_no_exceptional_dvd hc H m.factorial (Nat.factorial_pos m)).mono ?_
  intro R hR e he
  obtain ⟨o, _, ho⟩ := Finset.mem_image.mp he
  exact lt_of_not_ge fun hem ↦ hR e he (Nat.dvd_factorial (ho ▸ Nat.succ_pos _) hem)

end PseudoPrime.AnalyticNumberTheory.DirichletLFunction.LogFreeDensity
