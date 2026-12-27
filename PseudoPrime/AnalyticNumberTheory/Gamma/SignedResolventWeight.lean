/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.Gamma.RationalResolventApproximation
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Signed Euler weight for the Gamma resolvent

Keep the resolvent coefficients signed before bounding the local prime costs.
-/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.Gamma

/-- Input: a nonnegative antitone weight on the rational nodes.
Claim: the signed resolvent combination is nonnegative.
Proof: combine adjacent differences with the positive cumulative coefficients.
Role: supply positivity without replacing the signed coefficients by absolute values. -/
theorem gammaResolvent_weighted_nonneg (w : ℚ → ℝ) (hw : Antitone w) (hzero : 0 ≤ w 7) :
    0 ≤ (gammaResolventCoefficients.map (fun ab ↦ (ab.2 : ℝ) * w ab.1)).sum := by
  have h1 := hw (by norm_num only : (11 / 20 : ℚ) ≤ 16 / 20)
  have h2 := hw (by norm_num only : (16 / 20 : ℚ) ≤ 20 / 20)
  have h3 := hw (by norm_num only : (20 / 20 : ℚ) ≤ 34 / 20)
  have h4 := hw (by norm_num only : (34 / 20 : ℚ) ≤ 46 / 20)
  have h5 := hw (by norm_num only : (46 / 20 : ℚ) ≤ 64 / 20)
  have h6 := hw (by norm_num only : (64 / 20 : ℚ) ≤ 90 / 20)
  have h7 := hw (by norm_num only : (90 / 20 : ℚ) ≤ 140 / 20)
  norm_num only [gammaResolventCoefficients, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil] at ⊢ h1 h2 h3 h4 h5 h6 h7
  linarith only [h1, h2, h3, h4, h5, h6, h7, hzero]

/-- The finite signed Euler weight at a real input m.
Definition: sum b times m to the power -(1/2+a) over the certified resolvent nodes.
Input: a real m; positivity will be proved for m at least one.
Output: the combined Euler weight H(m) used in prefix and local corrections. -/
noncomputable def gammaResolventEulerWeight (m : ℝ) : ℝ :=
  (gammaResolventCoefficients.map (fun ab ↦ (ab.2 : ℝ) * m ^ (-(1 / 2 + (ab.1 : ℝ))))).sum

/-- Input: a real m at least one.
Claim: the signed Euler weight is nonnegative for every such m.
Proof: the real powers decrease with the rational node; apply the finite certificate.
Role: justify the signed prefix and local losses for all prime powers. -/
theorem gamma_resolvent_euler_weight_nonneg {m : ℝ} (hm : 1 ≤ m) :
    0 ≤ gammaResolventEulerWeight m := by
  have hanti : Antitone (fun a : ℚ ↦ m ^ (-(1 / 2 + (a : ℝ)))) := by
    intro a b hab
    exact Real.rpow_le_rpow_of_exponent_le hm (neg_le_neg (add_le_add le_rfl (Rat.cast_le.mpr hab)))
  exact gammaResolvent_weighted_nonneg _ hanti (Real.rpow_nonneg (zero_le_one.trans hm) _)

end PseudoPrime.AnalyticNumberTheory.Gamma
