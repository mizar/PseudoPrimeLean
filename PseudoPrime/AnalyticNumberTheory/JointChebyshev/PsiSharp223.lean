/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.JointChebyshev.PsiSharpComparison
public import PseudoPrime.AnalyticNumberTheory.JointChebyshev.AdvanceSound
import Mathlib.Tactic.Linarith

/-! # A single polynomial comparison for the left limit at 223 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Neither 221 nor 222 is a prime power. Thus the cursor at 221 advances to
223 with all four ticks unchanged, supplying the next batch's input. -/
theorem advance_to_223 {l h d e : ℕ} (hs : Valid ⟨221, l, h, d, e⟩) :
    Valid ⟨223, l, h, d, e⟩ := by
  have h₁ := prefix_other (n := 220) hs.2 (by decide +kernel) (by decide +kernel)
  exact ⟨Nat.succ_pos 222, prefix_other h₁ (by decide +kernel) (by decide +kernel)⟩

/-- On [221,223), monotonicity and the constant ticks through 222 enclose psi.
Rounding the lower tick down leaves a short decimal for the polynomial test. -/
private theorem psi_near_223 {x : ℝ} (hl : 221 ≤ x) (hr : x < 223)
    (hs : Valid ⟨221, 211497687902277, 211500222870905, 17582350553525, 17582350553560⟩) :
    2114976 / 10000 ≤ Chebyshev.psi x ∧ Chebyshev.psi x ≤ x := by
  have h₁ : Prefix 220 211497687902277 211500222870905 17582350553525 17582350553560 := hs.2
  have h₂ : Prefix 222 211497687902277 211500222870905 17582350553525 17582350553560 :=
    (advance_to_223 hs).2
  have lo := h₁.psiLo
  have hi := h₂.psiHi
  norm_num only [scale, Nat.cast_pow, Nat.cast_ofNat] at lo hi
  have hf : ⌊x⌋₊ < 223 := (Nat.floor_lt (by linarith only [hl])).2 (by exact_mod_cast hr)
  have hu := Chebyshev.psi_mono (Nat.cast_le.mpr (Nat.le_of_lt_succ hf))
  rw [← Chebyshev.psi_eq_psi_coe_floor] at hu
  constructor
  · linarith only [lo, Chebyshev.psi_mono (show (220 : ℝ) ≤ x by linarith only [hl])]
  · norm_num only [Nat.cast_ofNat] at hu
    linarith only [hi, hu, hl]

/-- A tangent comparison for log(223/x) gives a variable lower bound on log x
on [221,223). The endpoint logarithm is certified in ten-thousandths. -/
private theorem log_near_223 {x : ℝ} (hl : 221 ≤ x) (hr : x < 223) :
    54071 / 10000 - (223 - x) / 221 ≤ Real.log x := by
  have hx : 0 < x := by linarith only [hl]
  have h := Real.log_le_sub_one_of_pos (div_pos (by norm_num only : (0 : ℝ) < 223) hx)
  rw [Real.log_div (by norm_num only) hx.ne', div_sub_one hx.ne'] at h
  have he := log_tick_four (n := 223) (m := 54071) (by decide) (by decide +kernel)
  norm_num only [Nat.cast_ofNat] at he
  linarith only [he, h, div_le_div_of_nonneg_left (sub_nonneg.mpr hr.le)
    (by norm_num only : (0 : ℝ) < 221) hl]

/-- Multiply the near-endpoint error by an upper bound for the square root.
All coefficients in 223 - x are nonnegative after clearing denominators. -/
private theorem error_near_223 {x : ℝ} (hl : 221 ≤ x) (hr : x < 223)
    (hp : 2114976 / 10000 ≤ Chebyshev.psi x) (hu : Chebyshev.psi x ≤ x) :
    |Chebyshev.psi x - x| ≤ (77028 / 100000 - (223 - x) / 500) * Real.sqrt x := by
  have hs : Real.sqrt x ≤ 149332 / 10000 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by norm_num only, by linarith only [hr]⟩
  have hb : x ≤ Real.sqrt x * (149332 / 10000) := by
    simpa only [Real.mul_self_sqrt (show 0 ≤ x by linarith only [hl])] using
      mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg x)
  have hc : 0 ≤ 77028 / 100000 - (223 - x) / 500 := by linarith only [hl]
  rw [abs_of_nonpos (sub_nonpos.mpr hu)]
  linarith only [hp, hr, sq_nonneg (223 - x), mul_le_mul_of_nonneg_left hb hc]

/-- The valid prefix at 221 gives the improved psi envelope before 223.
Combine the polynomial error estimate with the variable logarithm bound. -/
theorem psi_margin_near_223 {x : ℝ} (hl : 221 ≤ x) (hr : x < 223)
    (hs : Valid ⟨221, 211497687902277, 211500222870905, 17582350553525, 17582350553560⟩) :
    psiMargin x := by
  obtain ⟨hp, hu⟩ := psi_near_223 hl hr hs
  apply psi_margin_of_lower _ (log_near_223 hl hr) _ (error_near_223 hl hr hp hu)
  · linarith only [hr, sq_nonneg (223 - x)]
  · linarith only [hl]
  · linarith only [hl]

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
