/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.SincPsiBound
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.SharpFinite
import PseudoPrime.Analysis.LogTaylorBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Normalized psi error on the FixedShort logarithmic intervals -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The normalized uncorrected psi error at logarithmic height u. This is
the error in the first partial summation, before the log(2π) correction. -/
@[expose]
noncomputable def fixedPsiError (u : ℝ) : ℝ :=
  (Chebyshev.psi (Real.exp u) - Real.exp u) / Real.sqrt (Real.exp u)

/-- At heights at least 12.1 the argument is large enough for both the
finite sieve and the sinc estimate. A rational Taylor enclosure suffices. -/
private theorem exp_from_121 {u : ℝ} (hl : 12.1 ≤ u) : 1423 ≤ Real.exp u := by
  have h :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 1423 11 12 0 12 = true by decide +kernel)).2
  simp only [Rat.cast_ofNat] at h
  exact (Real.log_le_iff_le_exp (by norm_num only)).mp (h.trans (by linarith only [hl]))

/-- On the first interpolation range the joint sieve gives the unconditional
constant 0.716. The upper logarithmic endpoint lies strictly below log(10^6). -/
theorem fixedPsiError_million {u : ℝ} (hl : 12.1 ≤ u) (hu : u ≤ 13.8155) :
    |fixedPsiError u| ≤ 179 / 250 := by
  have h :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 1000000 20 12 (138155 / 10000) 14 = true by
          decide +kernel)).1
  simp only [Rat.cast_div, Rat.cast_ofNat] at h
  have hb :=
    (Real.le_log_iff_exp_le (by norm_num only : (0 : ℝ) < 1000000)).mp
      (hu.trans (by linarith only [h]))
  rw [fixedPsiError, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact
    (div_le_iff₀ (Real.sqrt_pos.mpr (Real.exp_pos u))).mpr
      (AnalyticNumberTheory.JointChebyshev.psi_716_million (exp_from_121 hl) hb)

/-- Drop the first branch of the global minimum and cancel log(exp u).
The sinc branch is used beyond the first interpolation range. -/
private theorem fixedPsiError_sinc (hRH : RiemannHypothesis) {u : ℝ} (hl : 12.1 ≤ u) :
    |fixedPsiError u| ≤ AnalyticNumberTheory.RiemannZeta.sincLogBound (81 / 10) u := by
  have h :=
    (AnalyticNumberTheory.RiemannZeta.psi_sinc_of_RH hRH
          ((by norm_num only : (101 : ℝ) ≤ 1423).trans (exp_from_121 hl))).trans
      (min_le_right _ _)
  rw [Real.log_exp] at h
  rw [fixedPsiError, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact h

/-- If the inner factor in the sinc bound is at most M and u is at most b,
replace the numerator by bM and round 8π down to 25.132. -/
private theorem sinc_cap (hRH : RiemannHypothesis) {u b M : ℝ} (hl : 12.1 ≤ u) (hu : u ≤ b)
    (hm : 0 ≤ M) (hc : u - 4 * Real.log u + 81 / 10 ≤ M) : |fixedPsiError u| ≤ b * M / 25.132 := by
  apply (fixedPsiError_sinc hRH hl).trans
  have hp : (0 : ℝ) ≤ u := by linarith only [hl]
  have hn := mul_nonneg (hp.trans hu) hm
  exact
    div_le_div₀ hn (mul_le_mul_of_nonneg_left hc hp |>.trans (mul_le_mul_of_nonneg_right hu hm))
      (by norm_num only) (by linarith only [Real.pi_gt_d4])

/-- For heights between 13.81 and 16 the logarithmic derivative comparison
bounds u minus four times log u by its value at 16. Apply the sinc estimate
with a rational upper bound on that endpoint. -/
theorem fixedPsiError_to_16 (hRH : RiemannHypothesis) {u : ℝ} (hl : 13.81 ≤ u) (hu : u ≤ 16) :
    |fixedPsiError u| ≤ 8.3 := by
  have hp : 0 < u := by linarith only [hl]
  have ht := Real.log_le_sub_one_of_pos (div_pos (by norm_num only : (0 : ℝ) < 16) hp)
  rw [Real.log_div (by norm_num only) hp.ne'] at ht
  have hb : 16 / u ≤ 1 + (16 - u) / 4 := by
    apply (div_le_iff₀ hp).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ u - 4 by linarith only [hl])]
  have hlog : (2.77 : ℝ) ≤ Real.log 16 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num only, Real.log_pow, Nat.cast_ofNat]
    linarith only [Real.log_two_gt_d9]
  exact
    (sinc_cap hRH (by linarith only [hl]) hu (by norm_num only : (0 : ℝ) ≤ 13.02)
          (by linarith only [ht, hb, hlog])).trans
      (by norm_num only)

/-- The logarithm lower bound used on a moving cell starting at a.
Each breakpoint fixes one constant for the entire cell, including cells
that end beyond the next breakpoint. -/
@[expose]
noncomputable def fixedPsiLogFloor (a : ℝ) : ℝ :=
  if 16.66 ≤ a then 2.812 else if 15.43 ≤ a then 2.736 else 2.734

/-- Rational Taylor enclosures at the three left endpoints give the lower
bounds for log u on all later heights in the respective cells. -/
private theorem fixedPsiLogFloor_le {a u : ℝ} (ha : 15.395 ≤ a) (hl : a ≤ u) :
    fixedPsiLogFloor a ≤ Real.log u := by
  unfold fixedPsiLogFloor
  split
  next
    h =>
    have he :=
      (Analysis.rationalLogIntervalCheck_sound
          (show Analysis.rationalLogIntervalCheck (1666 / 100) 4 12 (2812 / 1000) 3 = true by
            decide +kernel)).1
    simp only [Rat.cast_div, Rat.cast_ofNat] at he
    exact
      le_trans (by norm_num only : (2.812 : ℝ) ≤ 2812 / 1000)
        (he.trans (Real.log_le_log (by norm_num only) (by linarith only [h, hl])))
  split
  next
    h =>
    have he :=
      (Analysis.rationalLogIntervalCheck_sound
          (show Analysis.rationalLogIntervalCheck (1543 / 100) 4 12 (2736 / 1000) 3 = true by
            decide +kernel)).1
    simp only [Rat.cast_div, Rat.cast_ofNat] at he
    exact
      le_trans (by norm_num only : (2.736 : ℝ) ≤ 2736 / 1000)
        (he.trans (Real.log_le_log (by norm_num only) (by linarith only [h, hl])))
  have he :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck (15395 / 1000) 4 12 (2734 / 1000) 3 = true by
          decide +kernel)).1
  simp only [Rat.cast_div, Rat.cast_ofNat] at he
  exact
    le_trans (by norm_num only : (2.734 : ℝ) ≤ 2734 / 1000)
      (he.trans (Real.log_le_log (by norm_num only) (by linarith only [ha, hl])))

/-- On a moving interval above 15.395, use the logarithm floor at the left
endpoint and both positive factors at the right endpoint. This gives the
constant error bound for interpolation and the two shortened fixed cells. -/
theorem fixedPsiError_cell (hRH : RiemannHypothesis) {a b u : ℝ} (ha : 15.395 ≤ a) (hl : a ≤ u)
    (hu : u ≤ b) : |fixedPsiError u| ≤ b * (b - 4 * fixedPsiLogFloor a + 8.1) / 25.132 := by
  have hq : fixedPsiLogFloor a ≤ 2.812 := by
    unfold fixedPsiLogFloor
    split
    · exact le_rfl
    split <;> norm_num only
  exact
    sinc_cap hRH (by linarith only [ha, hl]) hu (by linarith only [ha, hl, hu, hq])
      (by linarith only [hu, fixedPsiLogFloor_le ha hl])

end PseudoPrime.PrimeTestBounds.MillerRabin
