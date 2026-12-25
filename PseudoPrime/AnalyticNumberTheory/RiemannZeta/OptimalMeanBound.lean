/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.PsiSincOptimal
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleTangent
import PseudoPrime.Analysis.LogTaylorBounds

/-! # Affine comparison for the two fixed averaging widths -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Freezing the correction to L/a at the left endpoint is an upper
bound for either sign of b. Comparing the two fractions leaves b²/L. -/
private theorem cost_le {L l a b : ℝ} (hl : 0 < l) (hu : l ≤ L) (ha : 0 < a) (hd : 0 < a + b / l)
    (he : 0 < a + b / L) : L / (a + b / L) ≤ (L - b / (a + b / l)) / a := by
  have hp := hl.trans_le hu
  have h : b / (a + b / l) ≤ b / (a + b / L) := by
    apply (div_le_div_iff₀ hd he).mpr
    have hq := div_le_div_of_nonneg_left (sq_nonneg b) hl hu
    simp only [div_eq_mul_inv] at hq ⊢
    linarith only [hq]
  apply (le_div_iff₀ ha).mpr
  rw [div_mul_eq_mul_div]
  apply le_trans _ (sub_le_sub_left h L)
  rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ he, mul_add, mul_div_cancel₀ _ hp.ne']

/-- Upper bound from the averaged explicit formula after inserting the
moment bounds. At log height L the width parameter is K and the log shift
is c. The sieve uses a + b/L with extra cost E, and D is the phase saving. -/
@[expose]
noncomputable def meanBound (L K c a b E D : ℝ) : ℝ :=
  ((L / 2 - Real.log L + c) ^ 2 + 0.407 + (0.20333909 * L + 0.04971293 * (L / (a + b / L))) / K) /
        (2 * Real.pi) +
      0.28571 * E +
      0.01 -
    D

/-- For L at least l, replace the shifted square by its tangent at A
and freeze the sieve correction at l. The resulting affine inequality
suffices for the optimal bound by clearing the positive factor 2π. -/
private theorem mean_le {L l K c a b E D A Z F : ℝ} (hl : 43 ≤ l) (hu : l ≤ L) (hk : 0 < K)
    (hc : c ≤ 1) (ha : 0 < a) (hd : 0 < a + b / l) (he : 0 < a + b / L) (hf : E ≤ F) (hA : 13 ≤ A)
    (hz : Real.log A - c ≤ Z)
    (h :
      Z ^ 2 - 2 * Z + 2 * Z / A * L + 0.407 +
          (0.20333909 * L + 0.04971293 * ((L - b / (a + b / l)) / a)) / K +
          (c - 4.9238 / 4) * L ≤
        2 * Real.pi * (D - 0.28571 * F - 0.01)) :
    meanBound L K c a b E D ≤ sincLogBound psiSincOptimal L := by
  have hp : 0 < L := by linarith only [hl, hu]
  have hs :=
    square_majorant hp (by linarith only [hA] : 0 < A)
      (shifted_log_one (by linarith only [hl, hu]) hc) (shifted_log_one hA hc) hz
  have ht :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (cost_le (by linarith only [hl]) hu ha hd he)
        (by norm_num only : (0 : ℝ) ≤ 0.04971293))
      hk.le
  have hb := mul_le_mul_of_nonneg_right psiSincOptimal_bounds.1.le hp.le
  have hm := mul_le_mul_of_nonneg_left hf Real.pi_pos.le
  rw [meanBound, sincLogBound, sub_le_iff_le_add, ← le_sub_iff_add_le, ← le_sub_iff_add_le,
    div_le_iff₀ (mul_pos two_pos Real.pi_pos)]
  simp only [mul_sub, add_mul, sub_mul, mul_add]
  rw [show (8 : ℝ) * Real.pi = 4 * (2 * Real.pi) by ring, ← div_div,
    div_mul_cancel₀ _ (mul_pos two_pos Real.pi_pos).ne']
  simp only [div_eq_mul_inv] at ht h hs ⊢
  linarith only [hb, hm, ht, h, hs]

/-- The tangent at 100 suffices for log heights 43 through 100.
Use the certified logarithm and the upper endpoint for the affine bound. -/
private theorem mean_le_43 {L : ℝ} (hl : 43 ≤ L) (hu : L ≤ 100) :
    meanBound L 0.4 0.254764 (1 / 4) 0.5 (232 / L) 5.35 ≤ sincLogBound psiSincOptimal L := by
  have hp : (0 : ℝ) < 43 := by norm_num only
  have h :=
    Analysis.rationalLogIntervalCheck_sound (N := 100) (j := 7) (n := 32) (lo := 0) (hi :=
      4605171 / 1000000) (by decide +kernel)
  norm_num only [Rat.cast_ofNat, Rat.cast_div, Rat.cast_zero] at h
  apply
    mean_le (A := 100) (Z := 4350407 / 1000000) (F := 232 / 43) (by norm_num only) hl
      (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only) _
      (div_le_div_of_nonneg_left (by norm_num only) hp hl) (by norm_num only)
      (by linarith only [h.2])
  · norm_num only
    linarith only [hu, Real.pi_gt_d6]
  · exact add_pos (by norm_num only) (div_pos (by norm_num only) (hp.trans_le hl))

/-- The tangent at 160 suffices for log heights 100 through 160.
Use the certified logarithm and the upper endpoint for the affine bound. -/
private theorem mean_le_100 {L : ℝ} (hl : 100 ≤ L) (hu : L ≤ 160) :
    meanBound L 0.4 0.254764 (1 / 4) 0.5 (232 / L) 5.35 ≤ sincLogBound psiSincOptimal L := by
  have hp : (0 : ℝ) < 100 := by norm_num only
  have h :=
    Analysis.rationalLogIntervalCheck_sound (N := 160) (j := 8) (n := 32) (lo := 0) (hi :=
      5075174 / 1000000) (by decide +kernel)
  norm_num only [Rat.cast_ofNat, Rat.cast_div, Rat.cast_zero] at h
  apply
    mean_le (A := 160) (Z := 4820410 / 1000000) (F := 232 / 100) (by norm_num only) hl
      (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only) _
      (div_le_div_of_nonneg_left (by norm_num only) hp hl) (by norm_num only)
      (by linarith only [h.2])
  · norm_num only
    linarith only [hu, Real.pi_gt_d6]
  · exact add_pos (by norm_num only) (div_pos (by norm_num only) (hp.trans_le hl))

/-- The tangent at 200 suffices for log heights 160 through 200.
Use the certified logarithm and the upper endpoint for the affine bound. -/
private theorem mean_le_160 {L : ℝ} (hl : 160 ≤ L) (hu : L ≤ 200) :
    meanBound L 0.4 0.254764 (1 / 4) 0.5 (232 / L) 5.35 ≤ sincLogBound psiSincOptimal L := by
  have hp : (0 : ℝ) < 160 := by norm_num only
  have h :=
    Analysis.rationalLogIntervalCheck_sound (N := 200) (j := 8) (n := 32) (lo := 0) (hi :=
      5298318 / 1000000) (by decide +kernel)
  norm_num only [Rat.cast_ofNat, Rat.cast_div, Rat.cast_zero] at h
  apply
    mean_le (A := 200) (Z := 5043554 / 1000000) (F := 232 / 160) (by norm_num only) hl
      (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only) _
      (div_le_div_of_nonneg_left (by norm_num only) hp hl) (by norm_num only)
      (by linarith only [h.2])
  · norm_num only
    linarith only [hu, Real.pi_gt_d6]
  · exact add_pos (by norm_num only) (div_pos (by norm_num only) (hp.trans_le hl))

/-- The tangent at 240 suffices for log heights 200 through 240.
Use the certified logarithm and the upper endpoint for the affine bound. -/
private theorem mean_le_200 {L : ℝ} (hl : 200 ≤ L) (hu : L ≤ 240) :
    meanBound L 0.4 0.254764 (1 / 4) 0.5 (232 / L) 6.15 ≤ sincLogBound psiSincOptimal L := by
  have hp : (0 : ℝ) < 200 := by norm_num only
  have h :=
    Analysis.rationalLogIntervalCheck_sound (N := 240) (j := 8) (n := 32) (lo := 0) (hi :=
      5480639 / 1000000) (by decide +kernel)
  norm_num only [Rat.cast_ofNat, Rat.cast_div, Rat.cast_zero] at h
  apply
    mean_le (A := 240) (Z := 5225875 / 1000000) (F := 232 / 200) (by norm_num only) hl
      (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only) _
      (div_le_div_of_nonneg_left (by norm_num only) hp hl) (by norm_num only)
      (by linarith only [h.2])
  · norm_num only
    linarith only [hu, Real.pi_gt_d6]
  · exact add_pos (by norm_num only) (div_pos (by norm_num only) (hp.trans_le hl))

/-- The tangent at 270 suffices for log heights 240 through 270.
Use the certified logarithm and the upper endpoint for the affine bound. -/
private theorem mean_le_240 {L : ℝ} (hl : 240 ≤ L) (hu : L ≤ 270) :
    meanBound L 0.4 0.254764 (1 / 4) 0.5 (232 / L) 6.15 ≤ sincLogBound psiSincOptimal L := by
  have hp : (0 : ℝ) < 240 := by norm_num only
  have h :=
    Analysis.rationalLogIntervalCheck_sound (N := 270) (j := 9) (n := 32) (lo := 0) (hi :=
      5598422 / 1000000) (by decide +kernel)
  norm_num only [Rat.cast_ofNat, Rat.cast_div, Rat.cast_zero] at h
  apply
    mean_le (A := 270) (Z := 5343658 / 1000000) (F := 232 / 240) (by norm_num only) hl
      (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only) _
      (div_le_div_of_nonneg_left (by norm_num only) hp hl) (by norm_num only)
      (by linarith only [h.2])
  · norm_num only
    linarith only [hu, Real.pi_gt_d6]
  · exact add_pos (by norm_num only) (div_pos (by norm_num only) (hp.trans_le hl))

/-- The tangent at 280 suffices for log heights 270 through 280.
Use the certified logarithm and the upper endpoint for the affine bound. -/
private theorem mean_le_270 {L : ℝ} (hl : 270 ≤ L) (hu : L ≤ 280) :
    meanBound L 0.4 0.254764 (1 / 4) 0.5 (232 / L) 6.15 ≤ sincLogBound psiSincOptimal L := by
  have hp : (0 : ℝ) < 270 := by norm_num only
  have h :=
    Analysis.rationalLogIntervalCheck_sound (N := 280) (j := 9) (n := 32) (lo := 0) (hi :=
      5634790 / 1000000) (by decide +kernel)
  norm_num only [Rat.cast_ofNat, Rat.cast_div, Rat.cast_zero] at h
  apply
    mean_le (A := 280) (Z := 5380026 / 1000000) (F := 232 / 270) (by norm_num only) hl
      (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only) _
      (div_le_div_of_nonneg_left (by norm_num only) hp hl) (by norm_num only)
      (by linarith only [h.2])
  · norm_num only
    linarith only [hu, Real.pi_gt_d6]
  · exact add_pos (by norm_num only) (div_pos (by norm_num only) (hp.trans_le hl))

/-- The tangent at 330 suffices for log heights at least 280.
Use the certified logarithm and the lower endpoint for the affine bound. -/
private theorem mean_le_280 {L : ℝ} (hl : 280 ≤ L) :
    meanBound L 0.38 0.203471 (2 / 7) (-9.5) 0.4 6.15 ≤ sincLogBound psiSincOptimal L := by
  have hp : (0 : ℝ) < 280 := by norm_num only
  have h :=
    Analysis.rationalLogIntervalCheck_sound (N := 330) (j := 9) (n := 32) (lo := 0) (hi :=
      5799093 / 1000000) (by decide +kernel)
  norm_num only [Rat.cast_ofNat, Rat.cast_div, Rat.cast_zero] at h
  apply
    mean_le (A := 330) (Z := 5595622 / 1000000) (F := 0.4) (by norm_num only) hl (by norm_num only)
      (by norm_num only) (by norm_num only) (by norm_num only) _ le_rfl (by norm_num only)
      (by linarith only [h.2])
  · norm_num only
    linarith only [hl, Real.pi_gt_d6]
  · have hv := div_le_div_of_nonneg_left (by norm_num only : (0 : ℝ) ≤ 9.5) hp hl
    rw [neg_div]
    linarith only [hv]

/-- The tangent at 700 suffices for log heights at least 700.
Use the certified logarithm and the lower endpoint for the affine bound. -/
private theorem mean_le_700 {L : ℝ} (hl : 700 ≤ L) :
    meanBound L 0.38 0.203471 (2 / 7) (-9.5) 0.4 5.35 ≤ sincLogBound psiSincOptimal L := by
  have hp : (0 : ℝ) < 700 := by norm_num only
  have h :=
    Analysis.rationalLogIntervalCheck_sound (N := 700) (j := 10) (n := 32) (lo := 0) (hi :=
      6551081 / 1000000) (by decide +kernel)
  norm_num only [Rat.cast_ofNat, Rat.cast_div, Rat.cast_zero] at h
  apply
    mean_le (A := 700) (Z := 6347610 / 1000000) (F := 0.4) (by norm_num only) hl (by norm_num only)
      (by norm_num only) (by norm_num only) (by norm_num only) _ le_rfl (by norm_num only)
      (by linarith only [h.2])
  · norm_num only
    linarith only [hl, Real.pi_gt_d6]
  · have hv := div_le_div_of_nonneg_left (by norm_num only : (0 : ℝ) ≤ 9.5) hp hl
    rw [neg_div]
    linarith only [hv]

/-- The tangent at 1200 suffices for log heights at least 1200.
Use the certified logarithm and the lower endpoint for the affine bound. -/
private theorem mean_le_1200 {L : ℝ} (hl : 1200 ≤ L) :
    meanBound L 0.38 0.203471 (2 / 7) (-9.5) 0.4 3.75 ≤ sincLogBound psiSincOptimal L := by
  have hp : (0 : ℝ) < 1200 := by norm_num only
  have h :=
    Analysis.rationalLogIntervalCheck_sound (N := 1200) (j := 11) (n := 32) (lo := 0) (hi :=
      7090077 / 1000000) (by decide +kernel)
  norm_num only [Rat.cast_ofNat, Rat.cast_div, Rat.cast_zero] at h
  apply
    mean_le (A := 1200) (Z := 6886606 / 1000000) (F := 0.4) (by norm_num only) hl (by norm_num only)
      (by norm_num only) (by norm_num only) (by norm_num only) _ le_rfl (by norm_num only)
      (by linarith only [h.2])
  · norm_num only
    linarith only [hl, Real.pi_gt_d6]
  · have hv := div_le_div_of_nonneg_left (by norm_num only : (0 : ℝ) ≤ 9.5) hp hl
    rw [neg_div]
    linarith only [hv]

/-- The tangent at 1600 suffices for log heights at least 1600.
Use the certified logarithm and the lower endpoint for the affine bound. -/
private theorem mean_le_1600 {L : ℝ} (hl : 1600 ≤ L) :
    meanBound L 0.38 0.203471 (2 / 7) (-9.5) 0.4 2.5 ≤ sincLogBound psiSincOptimal L := by
  have hp : (0 : ℝ) < 1600 := by norm_num only
  have h :=
    Analysis.rationalLogIntervalCheck_sound (N := 1600) (j := 11) (n := 32) (lo := 0) (hi :=
      7377759 / 1000000) (by decide +kernel)
  norm_num only [Rat.cast_ofNat, Rat.cast_div, Rat.cast_zero] at h
  apply
    mean_le (A := 1600) (Z := 7174288 / 1000000) (F := 0.4) (by norm_num only) hl (by norm_num only)
      (by norm_num only) (by norm_num only) (by norm_num only) _ le_rfl (by norm_num only)
      (by linarith only [h.2])
  · norm_num only
    linarith only [hl, Real.pi_gt_d6]
  · have hv := div_le_div_of_nonneg_left (by norm_num only : (0 : ℝ) ≤ 9.5) hp hl
    rw [neg_div]
    linarith only [hv]

/-- The tangent at 2120 suffices for log heights at least 2120.
Use the certified logarithm and the lower endpoint for the affine bound. -/
private theorem mean_le_2120 {L : ℝ} (hl : 2120 ≤ L) :
    meanBound L 0.38 0.203471 (2 / 7) (-9.5) 0.4 0 ≤ sincLogBound psiSincOptimal L := by
  have hp : (0 : ℝ) < 2120 := by norm_num only
  have h :=
    Analysis.rationalLogIntervalCheck_sound (N := 2120) (j := 12) (n := 32) (lo := 0) (hi :=
      7659172 / 1000000) (by decide +kernel)
  norm_num only [Rat.cast_ofNat, Rat.cast_div, Rat.cast_zero] at h
  apply
    mean_le (A := 2120) (Z := 7455701 / 1000000) (F := 0.4) (by norm_num only) hl (by norm_num only)
      (by norm_num only) (by norm_num only) (by norm_num only) _ le_rfl (by norm_num only)
      (by linarith only [h.2])
  · norm_num only
    linarith only [hl, Real.pi_lt_d6]
  · have hv := div_le_div_of_nonneg_left (by norm_num only : (0 : ℝ) ≤ 9.5) hp hl
    rw [neg_div]
    linarith only [hv]

/-- Required phase saving for the five grids, taking the smaller bound
where adjacent intervals meet. From log height 2120 no saving is needed. -/
@[expose]
noncomputable def gridSaving (L : ℝ) : ℝ :=
  if L ≤ 200 then 5.35
  else
    if L < 700 then 6.15
    else if L < 1200 then 5.35 else if L < 1600 then 3.75 else if L < 2120 then 2.5 else 0

/-- The first three tangents cover the first grid through height 200. -/
private theorem first_range {L : ℝ} (hl : 43 ≤ L) (hu : L ≤ 200) :
    meanBound L 0.4 0.254764 (1 / 4) 0.5 (232 / L) 5.35 ≤ sincLogBound psiSincOptimal L := by
  rcases le_total L 100 with h | h
  · exact mean_le_43 hl h
  rcases le_total L 160 with h' | h'
  · exact mean_le_100 h h'
  exact mean_le_160 h' hu

/-- The second grid supplies the saving on the last three intervals
where the elementary sieve is used. -/
private theorem second_range {L : ℝ} (hl : 200 ≤ L) (hu : L ≤ 280) :
    meanBound L 0.4 0.254764 (1 / 4) 0.5 (232 / L) 6.15 ≤ sincLogBound psiSincOptimal L := by
  rcases le_total L 240 with h | h
  · exact mean_le_200 hl h
  rcases le_total L 270 with h' | h'
  · exact mean_le_240 h h'
  exact mean_le_270 h' hu

/-- The elementary sieve cost and the first two phase savings suffice
for the optimal comparison from log height 43 through 280. -/
theorem medium_mean_le {L : ℝ} (hl : 43 ≤ L) (hu : L ≤ 280) :
    meanBound L 0.4 0.254764 (1 / 4) 0.5 (232 / L) (gridSaving L) ≤
      sincLogBound psiSincOptimal L := by
  unfold gridSaving
  split
  next h => exact first_range hl h
  next h =>
    rw [ite_eq_left (by linarith only [hu] : L < 700)]
    exact second_range (le_of_not_ge h) hu

/-- The high sieve cost and the remaining phase savings suffice from
log height 280 onwards. The last tangent covers the entire infinite tail. -/
theorem high_mean_le {L : ℝ} (hl : 280 ≤ L) :
    meanBound L 0.38 0.203471 (2 / 7) (-9.5) 0.4 (gridSaving L) ≤
      sincLogBound psiSincOptimal L := by
  rw [gridSaving, ite_eq_right (by linarith only [hl] : ¬L ≤ 200)]
  split
  · exact mean_le_280 hl
  next h =>
    split
    · exact mean_le_700 (le_of_not_gt h)
    next h' =>
      split
      · exact mean_le_1200 (le_of_not_gt h')
      next h'' =>
        split
        · exact mean_le_1600 (le_of_not_gt h'')
        next h₃ => exact mean_le_2120 (le_of_not_gt h₃)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
