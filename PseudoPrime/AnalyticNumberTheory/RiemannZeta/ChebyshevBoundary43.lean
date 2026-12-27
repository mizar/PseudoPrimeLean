/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.Arithmetic.PowerLogMomentAbel
import PseudoPrime.Analysis.LogarithmicPowerAbsorption
import PseudoPrime.Analysis.LogPowerTailIntegral

/-! # Vanishing boundary terms for Chebyshev moment tails -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- For `σ > 1`, a power-logarithm weight times any eventual linear-growth
envelope tends to zero. The logarithmic moment is absorbed by the positive
power saving `σ - 1`. -/
theorem moment_boundary_tendsto {σ : ℝ} (hσ : 1 < σ) (k : ℕ) (E : ℝ → ℝ)
    (hE : ∀ᶠ x : ℝ in Filter.atTop, ‖E x‖ ≤ 2 * x) :
    Filter.Tendsto (fun x : ℝ ↦ Arithmetic.mangoldtMomentWeight σ k x * E x) Filter.atTop
      (nhds 0) := by
  have hr : 0 < σ - 1 := by linarith only [hσ]
  have ht := (Analysis.log_pow_mul_neg_rpow_tendsto hr k).const_mul 2
  have ht' :
    Filter.Tendsto (fun x : ℝ ↦ 2 * (x ^ (-(σ - 1)) * Real.log x ^ k)) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using ht
  apply squeeze_zero_norm' ?_ ht'
  filter_upwards [hE, Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hl : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hw : 0 ≤ Arithmetic.mangoldtMomentWeight σ k x :=
    mul_nonneg (Real.rpow_nonneg hx0.le _) (pow_nonneg hl k)
  have hb := mul_le_mul_of_nonneg_left hx hw
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hw]
  have heq :
    Arithmetic.mangoldtMomentWeight σ k x * (2 * x) = 2 * (x ^ (-(σ - 1)) * Real.log x ^ k) := by
    dsimp only [Arithmetic.mangoldtMomentWeight]
    have hrpow : x ^ (-σ) * x = x ^ (-(σ - 1)) := by
      have h := Real.rpow_add hx0 (-σ) 1
      rw [Real.rpow_one] at h
      convert h.symm using 1
      congr 1
      ring
    rw [show x ^ (-σ) * Real.log x ^ k * (2 * x) = 2 * (x ^ (-σ) * x) * Real.log x ^ k by ring,
      hrpow]
    ring
  rw [heq] at hb
  exact hb

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
