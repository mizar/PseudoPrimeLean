/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.SincWindow
import PseudoPrime.Analysis.NumericalLogBounds
import PseudoPrime.Analysis.LogTaylorBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! # The relative smoothing width for the two psi differences -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- For log height L the relative width uses t = 3L/4. Multiplication
by x gives the common length of the two smoothing intervals. -/
@[expose]
noncomputable def sincWidth (L : ℝ) : ℝ :=
  (3 * L / 4) / (Real.pi * Real.exp (L / 2))

/-- Logarithmic argument of the density quadratic at the unshifted scale. -/
@[expose]
noncomputable def sincArgument (L : ℝ) : ℝ :=
  L / 2 - Real.log (3 * L / 4)

/-- Main term for the normalized psi error, including half the smoothing
width and the density quadratic evaluated at the unshifted argument. -/
@[expose]
noncomputable def sincMain (L : ℝ) : ℝ :=
  (sincQuadratic (sincArgument L) + 3 * L / 4) / (2 * Real.pi)

/-- For x at least a million, the starting log height is at least 13.815
and the ratio of log x to its square root is at most 16/1000. Apply the
logarithmic tangent to √x/1000 after bounding log 1000 by seven. -/
theorem sinc_log_range {x : ℝ} (hx : 1000000 ≤ x) :
    13815 / 1000 ≤ Real.log x ∧ Real.log x ≤ 16 / 1000 * Real.sqrt x := by
  have h :=
    Analysis.rationalLogIntervalCheck_sound
      (show Analysis.rationalLogIntervalCheck 1000 10 12 (13815 / 2000) 7 = true from by
        decide +kernel)
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h
  have hs : 1000 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith only [hx])
  have hp := (by norm_num only : (0 : ℝ) < 1000).trans_le hs
  have ht := Real.log_le_sub_one_of_pos (div_pos hp (by norm_num only : (0 : ℝ) < 1000))
  rw [Real.log_div hp.ne' (by norm_num only)] at ht
  have he := Real.log_sqrt (show 0 ≤ x by linarith only [hx])
  exact
    ⟨by linarith only [he, h.1, Real.log_le_log (by norm_num only) hs], by
      linarith only [he, ht, h.2, hs]⟩

/-- The fixed width is positive and at most L/(4 exp(L/2)). Use π ≥ 3
to drop the geometric factor before estimating the error terms. -/
theorem sincWidth_le {L : ℝ} (hl : 13815 / 1000 ≤ L) :
    0 < sincWidth L ∧ sincWidth L ≤ L / (4 * Real.exp (L / 2)) := by
  have hp : 0 < L := by linarith only [hl]
  have hs := Real.exp_pos (L / 2)
  refine ⟨div_pos (by linarith only [hp]) (mul_pos Real.pi_pos hs), ?_⟩
  apply (div_le_div_iff₀ (mul_pos Real.pi_pos hs) (mul_pos (by norm_num only) hs)).mpr
  linarith only [mul_le_mul_of_nonneg_right Real.pi_gt_three.le (mul_pos hp hs).le]

/-- On the closed range x ≥ 10^6 the relative width is at most 1/250.
Rewrite the exponential denominator as the square root of x. -/
theorem sincWidth_le_million {x : ℝ} (hx : 1000000 ≤ x) : sincWidth (Real.log x) ≤ 1 / 250 := by
  obtain ⟨hl, hu⟩ := sinc_log_range hx
  apply (sincWidth_le hl).2.trans
  apply (div_le_iff₀ (mul_pos (by norm_num only) (Real.exp_pos _))).mpr
  rw [Real.exp_half, Real.exp_log (by linarith only [hx] : 0 < x)]
  linarith only [hu]

/-- For either interval [a,b] of length xd adjoining x, compare b/a
with 1+d and 1/(1-d). Both bounds use a ≤ x ≤ b. -/
private theorem sinc_ratio_bounds {x d a b : ℝ} (ha : 0 < a) (hal : a ≤ x) (hbr : x ≤ b)
    (hw : b - a = x * d) (hd : 0 < d) (hu : d ≤ 1 / 250) : 1 + d ≤ b / a ∧ b / a ≤ 1 / (1 - d) := by
  constructor
  · apply (le_div_iff₀ ha).mpr
    linarith only [hw, mul_le_mul_of_nonneg_right hal hd.le]
  · apply (div_le_div_iff₀ ha (by linarith only [hu] : 0 < 1 - d)).mpr
    linarith only [hw, mul_le_mul_of_nonneg_right hbr hd.le]

/-- The common window length yields uniform lower and upper bounds on
both half log-widths by monotonicity and the elementary log estimates. -/
theorem sinc_beta_window {x d a b : ℝ} (ha : 0 < a) (hal : a ≤ x) (hbr : x ≤ b) (hw : b - a = x * d)
    (hd : 0 < d) (hu : d ≤ 1 / 250) :
    d / (2 + d) ≤ sincBeta a b ∧ sincBeta a b ≤ d / (2 * (1 - d)) := by
  obtain ⟨hl, hr⟩ := sinc_ratio_bounds ha hal hbr hw hd hu
  have hp : 0 < 1 + d := by linarith only [hd]
  have h := (Real.le_log_one_add_of_nonneg hd.le).trans (Real.log_le_log hp hl)
  have ht :=
    (Real.log_le_log (hp.trans_le hl) hr).trans
      (Real.log_le_sub_one_of_pos ((hp.trans_le hl).trans_le hr))
  unfold sincBeta
  rw [add_comm d 2, mul_div_assoc] at h
  refine ⟨by linarith only [h], ?_⟩
  apply (le_div_iff₀ (by linarith only [hu] : 0 < 2 * (1 - d))).mpr
  have he :=
    (le_div_iff₀ (by linarith only [hu] : 0 < 1 - d)).mp
      (show Real.log (b / a) + 1 ≤ 1 / (1 - d) by linarith only [ht])
  linarith only [he]

/-- Either half log-width is at most 0.505d and hence its square is at
most 0.26d². Clear the positive gap 1-d before applying the width bound. -/
theorem sinc_beta_square {β d : ℝ} (hp : 0 < β) (hd : 0 < d) (hu : d ≤ 1 / 250)
    (hb : β ≤ d / (2 * (1 - d))) : β ^ 2 ≤ 26 / 100 * d ^ 2 := by
  have h : β ≤ 505 / 1000 * d := by
    apply hb.trans
    apply (div_le_iff₀ (by linarith only [hu] : 0 < 2 * (1 - d))).mpr
    linarith only [hd, mul_le_mul_of_nonneg_left hu hd.le]
  linarith only [pow_le_pow_left₀ hp.le h 2, sq_nonneg d]

/-- Multiplying the relative width by √x recovers t/π. This removes
the exponential denominator from the cutoff and error estimates. -/
theorem sincWidth_mul (L : ℝ) : sincWidth L * Real.exp (L / 2) = (3 * L / 4) / Real.pi := by
  rw [sincWidth, ← div_div, div_mul_cancel₀ _ (Real.exp_pos _).ne']

/-- For either half log-width the cut height is at most exp(L/2).
The lower bound on β and the exact width product give this comparison. -/
theorem sinc_cut_le_sqrt {β L : ℝ} (hl : 13815 / 1000 ≤ L) (hu : sincWidth L ≤ 1 / 250) (hp : 0 < β)
    (hb : sincWidth L / (2 + sincWidth L) ≤ β) : (2 / 5) / β ≤ Real.exp (L / 2) := by
  have hd := (sincWidth_le hl).1
  have hs : 2 ≤ sincWidth L * Real.exp (L / 2) := by
    rw [sincWidth_mul, le_div_iff₀ Real.pi_pos]
    linarith only [hl, Real.pi_lt_d4]
  apply (div_le_iff₀ hp).mpr
  apply le_trans _ (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le)
  rw [← mul_div_assoc, le_div_iff₀ (by linarith only [hd] : 0 < 2 + sincWidth L)]
  linarith only [hs, hu]

/-- The log of πd equals minus the unshifted argument. This identity
keeps the logarithmic error linear in the relative width. -/
private theorem log_pi_width {L : ℝ} (hl : 13815 / 1000 ≤ L) :
    Real.log (Real.pi * sincWidth L) = -sincArgument L := by
  rw [sincWidth, ← div_div, ← mul_div_assoc, mul_div_cancel₀ _ Real.pi_pos.ne',
    Real.log_div (by linarith only [hl] : (3 * L / 4 : ℝ) ≠ 0) (Real.exp_pos _).ne', Real.log_exp,
    sincArgument]
  ring

/-- For either window the logarithmic parameter is at most the unshifted
argument plus d/2. Compare the products inside the logarithm and then
use log(1+d/2) ≤ d/2. -/
theorem sinc_log_le_shift {β L : ℝ} (hl : 13815 / 1000 ≤ L) (hp : 0 < β)
    (hb : sincWidth L / (2 + sincWidth L) ≤ β) :
    -Real.log (2 * Real.pi * β) ≤ sincArgument L + sincWidth L / 2 := by
  have hd := (sincWidth_le hl).1
  have h := (div_le_iff₀ (by linarith only [hd] : 0 < 2 + sincWidth L)).mp hb
  have he : Real.pi * sincWidth L ≤ 2 * Real.pi * β * (1 + sincWidth L / 2) := by
    linarith only [mul_le_mul_of_nonneg_left h Real.pi_pos.le]
  have ht := Real.log_le_log (mul_pos Real.pi_pos hd) he
  have hu : 0 < 1 + sincWidth L / 2 := by linarith only [hd]
  rw [log_pi_width hl, Real.log_mul (mul_pos (mul_pos zero_lt_two Real.pi_pos) hp).ne' hu.ne'] at ht
  linarith only [ht, Real.log_le_sub_one_of_pos hu]

/-- The shifted argument remains below L/2 - 2. The bound log 10 ≥ 2.3
leaves more than the required half-width at every log height. -/
theorem sincArgument_shift_le {L : ℝ} (hl : 13815 / 1000 ≤ L) (hu : sincWidth L ≤ 1 / 250) :
    sincArgument L + sincWidth L / 2 ≤ L / 2 - 2 := by
  have h :=
    Analysis.rationalLogIntervalCheck_sound
      (show Analysis.rationalLogIntervalCheck 10 3 12 (23 / 10) 3 = true from by decide +kernel)
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h
  have ht :=
    Real.log_le_log (by norm_num only : (0 : ℝ) < 10) (by linarith only [hl] : 10 ≤ 3 * L / 4)
  unfold sincArgument
  linarith only [ht, h.1, hu]

/-- Increasing the argument to its upper bound within the window costs
at most Ld/2 in the quadratic. The upper endpoint is at most L/2 - 2. -/
theorem sincQuadratic_shift_le {c L : ℝ} (hl : 13815 / 1000 ≤ L) (hu : sincWidth L ≤ 1 / 250)
    (hc : 0 ≤ c) (hs : c ≤ sincArgument L + sincWidth L / 2) :
    sincQuadratic c ≤ sincQuadratic (sincArgument L) + L * sincWidth L / 2 := by
  have h := sincArgument_shift_le hl hu
  have he := pow_le_pow_left₀ hc hs 2
  have hd := (sincWidth_le hl).1
  unfold sincQuadratic
  linarith only [he, hs, mul_le_mul_of_nonneg_right h hd.le, hd, sq_nonneg (sincWidth L)]

/-- The full density numerator is bounded by (L/2-1)². This estimate
is used only on the factor coming from the endpoint square root. -/
theorem sincQuadratic_le_sq {c L : ℝ} (hl : 13815 / 1000 ≤ L) (hc : 0 ≤ c) (hs : c ≤ L / 2 - 2) :
    sincQuadratic c ≤ (L / 2 - 1) ^ 2 := by
  unfold sincQuadratic
  linarith only [pow_le_pow_left₀ hc hs 2, hs, hl]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
