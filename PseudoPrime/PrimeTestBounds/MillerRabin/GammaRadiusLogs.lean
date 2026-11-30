/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.GammaLowerCore

/-! # Transfer Gamma lower bounds from radius endpoints -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- For positive radius endpoints, logarithm bounds on the squared endpoints and inverse
exponential inputs give a first-pole Gamma lower bound throughout the covered interval. -/
public theorem gamma_on_radius_of_logs {l u z₀ z₁ E F g r : ℝ} (hl : 0 < l) (hr : r ∈ Set.Icc l u)
    (hz₀ : 0 ≤ z₀) (hlo : z₀ ≤ Real.log (l ^ 2) + 21 / 8) (hhi : Real.log (u ^ 2) + 21 / 8 ≤ z₁)
    (hE : 0 < E) (hF : 0 < F) (he : z₁ / 2 ≤ Real.log E⁻¹) (hf : Real.log F⁻¹ ≤ (29 / 50 : ℝ) * z₀)
    (hp : 0 ≤ Analysis.logPowerTailPoly (29 / 50 : ℝ) 5 z₀)
    (hm :
      0 ≤
        Analysis.logPowerTailPoly (29 / 50 : ℝ) 5 0 -
          F * Analysis.logPowerTailPoly (29 / 50 : ℝ) 5 z₀)
    (hg :
      g ≤
        ((27 / 25 : ℝ) ^ 5 / 120 * E) *
          (Analysis.logPowerTailPoly (29 / 50 : ℝ) 5 0 -
            F * Analysis.logPowerTailPoly (29 / 50 : ℝ) 5 z₀)) :
    g ≤ quarterGammaFirstCorrection (Real.log (r ^ 2) + 21 / 8) := by
  have hr0 := hl.trans_le hr.1
  have hlo' := Real.log_le_log (sq_pos_of_pos hl) (pow_le_pow_left₀ hl.le hr.1 2)
  have hhi' := Real.log_le_log (sq_pos_of_pos hr0) (pow_le_pow_left₀ hr0.le hr.2 2)
  have hE' := Real.exp_le_exp.mpr (neg_le_neg he)
  have hF' := Real.exp_le_exp.mpr (neg_le_neg hf)
  rw [Real.exp_neg (Real.log E⁻¹), Real.exp_log (inv_pos.mpr hE), inv_inv] at hE'
  rw [Real.exp_neg (Real.log F⁻¹), Real.exp_log (inv_pos.mpr hF), inv_inv] at hF'
  rw [show -(z₁ / 2) = -(1 / 2 : ℝ) * z₁ by ring] at hE'
  rw [show -((29 / 50 : ℝ) * z₀) = -(29 / 50 : ℝ) * z₀ by ring] at hF'
  exact
    gamma_lower_of_bounds hz₀ (by linarith only [hlo, hlo']) (by linarith only [hhi, hhi']) hE' hF'
      hp hm hg

end PseudoPrime.PrimeTestBounds.MillerRabin
