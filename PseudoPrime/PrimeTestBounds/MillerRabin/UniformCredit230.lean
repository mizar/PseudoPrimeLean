/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformReflectAntitone
public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformGamma56To96
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformReflectedLower31

/-! # The Gamma and reflected contributions on the last 0.23 cell -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The Gamma lower bound uses the polynomial at the left endpoint and the
decreasing exponential at the right endpoint. -/
private theorem gamma_credit {r : ℝ}
    (hr : r ∈ Set.Icc (5152521492859103 / 50000000000000) (11414079025484273 / 100000000000000)) :
    ((62453 / 1000000) : ℝ) ≤ quarterGammaFirstCorrection (Real.log (r ^ 2) + 21 / 8) := by
  have ha0 : (0 : ℝ) < (5152521492859103 / 50000000000000) := by norm_num only
  have har := pow_le_pow_left₀ ha0.le hr.1 2
  have hr0 := ha0.trans_le hr.1
  have hrb := pow_le_pow_left₀ hr0.le hr.2 2
  have hleft :=
    (Analysis.rationalLogIntervalCheck_sound
        (show
          Analysis.rationalLogIntervalCheck ((5152521492859103 / 50000000000000) ^ 2) 14 48
              (231760923 / 25000000) 16 =
            true
          by decide +kernel)).1
  have hright :=
    (Analysis.rationalLogIntervalCheck_sound
        (show
          Analysis.rationalLogIntervalCheck ((11414079025484273 / 100000000000000) ^ 2) 14 48 0
              (947486541 / 100000000) =
            true
          by decide +kernel)).2
  have hE :=
    (Analysis.rationalLogIntervalCheck_sound
        (show
          Analysis.rationalLogIntervalCheck (2500000000 / 5895051) 9 48 (1209986541 / 200000000)
              16 =
            true
          by decide +kernel)).1
  have hF :=
    (Analysis.rationalLogIntervalCheck_sound
        (show
          Analysis.rationalLogIntervalCheck (3200000 / 3227) 10 48 0 (8624191767 / 1250000000) =
            true
          by decide +kernel)).2
  simp only [Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat] at hleft hright hE hF
  have he := Real.exp_le_exp.mpr (neg_le_neg hE)
  have hf := Real.exp_le_exp.mpr (neg_le_neg hF)
  rw [Real.exp_neg (Real.log (2500000000 / 5895051)),
    Real.exp_log (by norm_num only : (0 : ℝ) < (2500000000 / 5895051))] at he
  rw [Real.exp_neg (Real.log (3200000 / 3227)),
    Real.exp_log (by norm_num only : (0 : ℝ) < (3200000 / 3227))] at hf
  have hl := hleft.trans (Real.log_le_log (sq_pos_of_pos ha0) har)
  have hu := (Real.log_le_log (sq_pos_of_pos hr0) hrb).trans hright
  apply
    gamma_lower_of_bounds (a := (297385923 / 25000000)) (b := (1209986541 / 100000000)) (E :=
      (5895051 / 2500000000)) (F := (3227 / 3200000)) (by norm_num only) (by linarith only [hl])
      (by linarith only [hu])
      (by
        norm_num only at he ⊢; exact he)
      (by
        norm_num only at hf ⊢; exact hf)
  all_goals norm_num only [Analysis.logPowerTailPoly]

/-- The reflected prefix is nonincreasing, so only its right endpoint
needs a rational power and logarithm certificate. -/
private theorem reflected_credit {r : ℝ}
    (hr : r ∈ Set.Icc (5152521492859103 / 50000000000000) (11414079025484273 / 100000000000000)) :
    ((13293 / 1000000) : ℝ) ≤ ∑ n ∈ Finset.Ioc 0 31, refinedDualWeight (r ^ 2) n := by
  have hr25 := (by norm_num only : (25 : ℝ) ≤ (5152521492859103 / 50000000000000)).trans hr.1
  have hx : (625 : ℝ) ≤ r ^ 2 :=
    (by norm_num only : (625 : ℝ) ≤ 25 ^ 2).trans (pow_le_pow_left₀ (by norm_num only) hr25 2)
  have hlog :=
    (Analysis.rationalLogIntervalCheck_sound
        (show
          Analysis.rationalLogIntervalCheck ((11414079025484273 / 100000000000000) ^ 2) 14 48
              (473743267 / 50000000) 16 =
            true
          by decide +kernel)).1
  have hp :=
    (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound
        (show
          AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck
              ((11414079025484273 / 100000000000000) ^ 2) (3596894581 / 100000000000000) 1 27 25 =
            true
          by decide +kernel)).1
  simp only [Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat, neg_div] at hlog hp
  have hd :=
    reflected_lower_of_bounds (x := ((11414079025484273 / 100000000000000) : ℝ) ^ 2) (D :=
      (13293 / 1000000)) (by norm_num only) (by norm_num only) (by norm_num only) hp
      (show
        ((604993267 / 50000000) : ℝ) ≤ 21 / 8 + Real.log ((11414079025484273 / 100000000000000) ^ 2)
        by linarith only [hlog])
      (by norm_num only [uniformPrefixPoly31])
  exact
    hd.trans
      (refined_dual_prefix_le hx
        (pow_le_pow_left₀ ((by norm_num only : (0 : ℝ) ≤ 25).trans hr25) hr.2 2))

/-- The fixed numerical credit bounds the two analytic contributions
throughout the last radius cell. -/
public theorem uniform_credit_230_last {r : ℝ}
    (hr : r ∈ Set.Icc (5152521492859103 / 50000000000000) (11414079025484273 / 100000000000000)) :
    ((240531 / 1000000) : ℝ) ≤
      3 * quarterGammaFirstCorrection (Real.log (r ^ 2) + 21 / 8) +
        4 * ∑ n ∈ Finset.Ioc 0 31, refinedDualWeight (r ^ 2) n := by
  linarith only [gamma_credit hr, reflected_credit hr]

end PseudoPrime.PrimeTestBounds.MillerRabin
