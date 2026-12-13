/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.Gamma.EulerAnchoredBounds

public import PseudoPrime.LLS.GammaSignedReciprocalBounds

/-! # Anchored reciprocal Euler envelopes and refined signed dual support -/

@[expose] public section

namespace PseudoPrime.LLS

/-- Input: x>=100 and an integer p>1 beyond 1+(71/25)sqrt x.
Claim: the signed dual excess vanishes. Proof: combine the anchored Euler envelope
with a ramp count of at most one. Role: reduce the exact finite dual support further. -/
theorem gamma_ramified_signed_excess_eq_zero_of_anchor20 {p : ℕ} (hp : 1 < p) {x : ℝ} (hx : 100 ≤ x)
    (hbig : 1 + (71 / 25 : ℝ) * Real.sqrt x < p) :
    max (gammaRamifiedSignedCombinedCost p x - gammaRamifiedDualParameter x) 0 = 0 := by
  have hx0 : 0 < x := by linarith only [hx]
  have ht0 := Real.sqrt_pos.mpr hx0
  have hr10 : (10 : ℝ) ≤ Real.sqrt x :=
    (Real.le_sqrt (by norm_num only) hx0.le).mpr
      (by
        norm_num only; exact hx)
  have hp20 : (20 : ℝ) ≤ p := by linarith only [hbig, hr10]
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp
  have hpp : (71 / 25 : ℝ) * Real.sqrt x < p := by linarith only [hbig]
  have hs := (sq_lt_sq₀ (mul_nonneg (by norm_num only) ht0.le) (zero_lt_one.trans hpR).le).mpr hpp
  have hcut : (99 / 40 : ℝ) * x < (p : ℝ) ^ 2 := by nlinarith only [hs, Real.sq_sqrt hx0.le, hx]
  have he := AnalyticNumberTheory.Gamma.gamma_prime_euler_cost_le_of_twenty_le hp20
  have hc :=
    gamma_ramp_count_le_one_of_square_above hp (show (1 : ℝ) ≤ x by linarith only [hx]) hcut
  have hd : (71 / 100 : ℝ) / ((p : ℝ) - 1) < 1 / (4 * Real.sqrt x) := by
    apply (div_lt_div_iff₀ (sub_pos.mpr hpR) (mul_pos (by norm_num only) ht0)).mpr
    nlinarith only [hbig]
  have hb := add_lt_add_of_lt_of_le (he.trans_lt hd) (div_le_div_of_nonneg_right hc ht0.le)
  have heq : (1 : ℝ) / (4 * Real.sqrt x) + 1 / Real.sqrt x = 5 / (4 * Real.sqrt x) := by
    rw [← div_div (1 : ℝ) 4 (Real.sqrt x), ← add_div]
    norm_num only
    rw [div_div]
  have hh :
    AnalyticNumberTheory.Gamma.gammaRamifiedCombinedCost p x < gammaRamifiedDualParameter x := by
    simpa only [AnalyticNumberTheory.Gamma.gammaRamifiedCombinedCost, gammaRamifiedDualParameter,
      heq] using hb
  exact max_eq_right (sub_nonpos.mpr ((gamma_ramified_signed_cost_le_combined hp hx0).trans hh.le))

end PseudoPrime.LLS
