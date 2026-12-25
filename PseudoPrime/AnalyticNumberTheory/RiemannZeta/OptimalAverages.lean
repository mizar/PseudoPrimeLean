/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalMeanBound
import PseudoPrime.Analysis.LogTaylorBounds

/-! # From the averaged explicit formula to the optimal comparison -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Right side of the averaged estimate at height L for width parameter K.
The density contributes log shift c, log variance bound v, mean M, negative
part S and negative probability P. The sieve contributes a + b/L and E.
The phase saving is chosen according to the grid covering L. -/
@[expose]
noncomputable def averagedBound (L K a b E c v M S P : ℝ) : ℝ :=
  ((L / 2 - Real.log L + (c + Real.log K)) ^ 2 + v + L * (M + S / (a + b / L)) / K) /
        (2 * Real.pi) +
      P * E +
      0.01 -
    gridSaving L

/-- The five moment inequalities needed in the comparison.
The lower bound on c keeps the shifted square increasing with c. -/
@[expose]
def MomentBounds (c v M S P : ℝ) : Prop :=
  1 ≤ c ∧ c ≤ 1.17105421 ∧ v ≤ 0.407 ∧ M ≤ 0.20333909 ∧ S ≤ 0.04971293 ∧ P ≤ 0.28571

/-- The logarithm tangent at two implies nonnegativity of the
unshifted square root expression throughout the positive half-line. -/
private theorem log_half_le {L : ℝ} (hl : 0 < L) : 0 ≤ L / 2 - Real.log L := by
  have h := Real.log_le_sub_one_of_pos (half_pos hl)
  rw [Real.log_div hl.ne' two_pos.ne'] at h
  linarith only [h, Real.log_le_sub_one_of_pos (by norm_num only : (0 : ℝ) < 2)]

/-- Insert the moment bounds and an upper bound C on the logarithmic
shift. The positivity of the sieve denominator preserves the order. -/
private theorem averaged_le_mean {L K a b E c v M S P C : ℝ} (hm : MomentBounds c v M S P)
    (hl : 0 < L) (hk : 0 < K) (hk' : -1 ≤ Real.log K) (hc : 1.17105421 + Real.log K ≤ C)
    (hd : 0 < a + b / L) (he : 0 ≤ E) :
    averagedBound L K a b E c v M S P ≤ meanBound L K C a b E (gridSaving L) := by
  obtain ⟨hc₁, hc₂, hv, hM, hS, hP⟩ := hm
  unfold averagedBound meanBound
  refine sub_le_sub_right (add_le_add (add_le_add ?_ (mul_le_mul_of_nonneg_right hP he)) le_rfl) _
  refine
    div_le_div_of_nonneg_right (add_le_add (add_le_add ?_ hv) ?_) (mul_pos two_pos Real.pi_pos).le
  · exact
      pow_le_pow_left₀ (add_nonneg (log_half_le hl) (by linarith only [hc₁, hk']))
        (add_le_add le_rfl (by linarith only [hc₂, hc])) 2
  · apply div_le_div_of_nonneg_right _ hk.le
    have h := mul_le_mul_of_nonneg_left (add_le_add hM (div_le_div_of_nonneg_right hS hd.le)) hl.le
    exact h.trans_eq (by ring)

/-- At width 0.4, a rational logarithm enclosure rounds the largest
allowed shift up to 0.254764. -/
private theorem shift_medium : -1 ≤ Real.log 0.4 ∧ 1.17105421 + Real.log 0.4 ≤ 0.254764 := by
  have h :=
    Analysis.rationalLogIntervalCheck_sound (N := 2 / 5) (j := 0) (n := 48) (lo := -1) (hi :=
      -91629021 / 100000000) (by decide +kernel)
  norm_num only [Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one] at h
  rw [show (0.4 : ℝ) = 2 / 5 by norm_num only]
  exact ⟨h.1, by linarith only [h.2]⟩

/-- At width 0.38, the same logarithm test gives the slightly smaller
shift needed for the first high tangent. -/
private theorem shift_high : -1 ≤ Real.log 0.38 ∧ 1.17105421 + Real.log 0.38 ≤ 0.203471 := by
  have h :=
    Analysis.rationalLogIntervalCheck_sound (N := 19 / 50) (j := 0) (n := 48) (lo := -1) (hi :=
      -96758321 / 100000000) (by decide +kernel)
  norm_num only [Rat.cast_ofNat, Rat.cast_div, Rat.cast_neg, Rat.cast_one] at h
  rw [show (0.38 : ℝ) = 19 / 50 by norm_num only]
  exact ⟨h.1, by linarith only [h.2]⟩

/-- With the stated moments the averaged formula for the elementary
sieve yields the optimal comparison on the whole medium range. -/
theorem medium_averaged_le {L c v M S P : ℝ} (hm : MomentBounds c v M S P) (hl : 43 ≤ L)
    (hu : L ≤ 280) :
    averagedBound L 0.4 (1 / 4) 0.5 (232 / L) c v M S P ≤ sincLogBound psiSincOptimal L := by
  have hp : 0 < L := by linarith only [hl]
  exact
    (averaged_le_mean hm hp (by norm_num only) shift_medium.1 shift_medium.2
          (add_pos (by norm_num only) (div_pos (by norm_num only) hp))
          (div_nonneg (by norm_num only) hp.le)).trans
      (medium_mean_le hl hu)

/-- For the high sieve the denominator stays positive from 280 onwards.
The comparison therefore holds with only the moment bounds assumed. -/
theorem high_averaged_le {L c v M S P : ℝ} (hm : MomentBounds c v M S P) (hl : 280 ≤ L) :
    averagedBound L 0.38 (2 / 7) (-9.5) 0.4 c v M S P ≤ sincLogBound psiSincOptimal L := by
  have hp : 0 < L := by linarith only [hl]
  have h := div_le_div_of_nonneg_left (by norm_num only : (0 : ℝ) ≤ 9.5) (by norm_num only) hl
  exact
    (averaged_le_mean hm hp (by norm_num only) shift_high.1 shift_high.2
          (by
            rw [neg_div]; linarith only [h])
          (by norm_num only)).trans
      (high_mean_le hl)

/-- At every height from 43 onwards, either applicable average estimate
gives the optimal sinc constant. At the shared endpoint use the medium one. -/
theorem optimal_of_averages {L c v M S P R : ℝ} (hm : MomentBounds c v M S P) (hl : 43 ≤ L)
    (hmiddle : L ≤ 280 → R ≤ averagedBound L 0.4 (1 / 4) 0.5 (232 / L) c v M S P)
    (hhigh : 280 ≤ L → R ≤ averagedBound L 0.38 (2 / 7) (-9.5) 0.4 c v M S P) :
    R ≤ sincLogBound psiSincOptimal L := by
  rcases le_total L 280 with hu | hu
  · exact (hmiddle hu).trans (medium_averaged_le hm hl hu)
  · exact (hhigh hu).trans (high_averaged_le hm hu)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
