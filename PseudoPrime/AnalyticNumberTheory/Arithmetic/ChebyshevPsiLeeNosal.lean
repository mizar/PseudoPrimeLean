/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.LSeries.RiemannZeta
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100Signs
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevPsiPiecewiseRH

/-! # The Lee–Nosal bound for the Chebyshev psi function -/

public section

namespace PseudoPrime.AnalyticNumberTheory.Arithmetic

/-- Under RH the normalized absolute psi error stays at least 1/40 below the
Lee–Nosal envelope on [101, ∞). Combine the unconditional finite margin with
the phase and integrated estimates for the 29 certified positive zeros. -/
theorem psi_margin_of_RH (hRH : RiemannHypothesis) {x : ℝ} (hx : 101 ≤ x) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤
      Real.log x * (Real.log x - Real.log (Real.log x)) / (8 * Real.pi) - 1 / 40 := by
  obtain ⟨g, hm, hp, hh, hz, hl, hu⟩ := RiemannZeta.low_zero_100_exists
  exact RiemannZeta.psi_margin_of_brackets hRH g hm hp hh hz
    (RiemannZeta.count_100_eq_58_of_RH hRH).le hl hu hx

/-- Under RH, the normalized Chebyshev ψ error satisfies the Lee–Nosal logarithmic bound
for every `x ≥ 101`. The low-zero signs and height-100 count bound are proved internally. -/
theorem psi_lee_nosal_of_RH (hRH : RiemannHypothesis) {x : ℝ} (hx : 101 ≤ x) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤
      Real.log x * (Real.log x - Real.log (Real.log x)) / (8 * Real.pi) := by
  exact (psi_margin_of_RH hRH hx).trans (sub_le_self _ (by norm_num only))

/-- The Lee–Nosal bound on `x ≥ 101` implies an eventual Chebyshev ψ error bound with
constant `1 / (8 * π)`. For `x ≥ exp 1`, the subtracted logarithm is nonnegative. -/
theorem psi_error_of_lee_nosal
    (h :
      ∀ x : ℝ,
        101 ≤ x →
          |Chebyshev.psi x - x| / Real.sqrt x ≤
            Real.log x * (Real.log x - Real.log (Real.log x)) / (8 * Real.pi)) :
    ∃ C : ℝ,
      0 < C ∧ ∃ X₀ : ℝ, ∀ x ≥ X₀, |Chebyshev.psi x - x| ≤ C * Real.sqrt x * Real.log x ^ 2 := by
  have hπ : 0 < 8 * Real.pi := mul_pos (by norm_num only) Real.pi_pos
  refine ⟨1 / (8 * Real.pi), one_div_pos.mpr hπ, max 101 (Real.exp 1), ?_⟩
  intro x hx
  have he := (le_max_right (101 : ℝ) (Real.exp 1)).trans hx
  have hx₀ := (Real.exp_pos 1).trans_le he
  have hlog := (Real.le_log_iff_exp_le hx₀).mpr he
  have hnum : Real.log x * (Real.log x - Real.log (Real.log x)) ≤ Real.log x ^ 2 := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (Real.log_nonneg hlog)) (zero_le_one.trans hlog)
  have hbound :=
    (h x ((le_max_left (101 : ℝ) (Real.exp 1)).trans hx)).trans
      (div_le_div_of_nonneg_right hnum hπ.le)
  calc
    |Chebyshev.psi x - x| ≤ (Real.log x ^ 2 / (8 * Real.pi)) * Real.sqrt x :=
      (div_le_iff₀ (Real.sqrt_pos.2 hx₀)).mp hbound
    _ = (1 / (8 * Real.pi)) * Real.sqrt x * Real.log x ^ 2 := by
      simp only [div_eq_mul_inv, one_mul]
      ring

end PseudoPrime.AnalyticNumberTheory.Arithmetic
