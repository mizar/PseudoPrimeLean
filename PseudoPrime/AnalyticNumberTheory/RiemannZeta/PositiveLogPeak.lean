/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.PositivePhaseMaximum
public import PseudoPrime.Analysis.IteratedLogWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Measuring the logarithmic cancellation in the phase -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- For y ranging in [x−h,x+h] and t in [A,T], take the supremum
of the phase gauge divided by t and by the logarithmic weight.
The width d(t) may be zero to retain the signed phase directly.
This scalar is the coefficient of the high segment in the triple-log
comparison and carries no assumed asymptotic bound. -/
noncomputable def phaseLogPeak (x h A T : ℝ) (d : ℝ → ℝ) : ℝ :=
  sSup
    (Set.image2 (fun y t => phaseGauge y t (d t) / t / Analysis.phaseLogWeight t)
      (Set.Icc (x - h) (x + h)) (Set.Icc A T))

/-- For 32 ≤ t ≤ T the reciprocal phase weight is at most
5 log T log log T. Use the explicit lower bound for the triple
logarithm and monotonicity of the two factors in the denominator.
This proves boundedness without a continuity assumption on d. -/
private theorem phase_weight_reciprocal {t T : ℝ} (ht : 32 ≤ t) (htT : t ≤ T) :
    1 / Analysis.phaseLogWeight t ≤ 5 * (Real.log T * Real.log (Real.log T)) := by
  have hp := Analysis.phase_logs_pos ht
  have hq := Real.log_le_log (show 0 < t by linarith only [ht]) htT
  have h := mul_le_mul hq (Real.log_le_log hp.1 hq) hp.2.le (hp.1.le.trans hq)
  have hz := Analysis.tripleLog_lower_32 ht
  have h₀ : 0 < Analysis.tripleLog t := by linarith only [hz]
  rw [Analysis.phaseLogWeight, div_div_eq_mul_div, one_mul, div_le_iff₀ h₀]
  linarith only [h, mul_le_mul_of_nonneg_left hz ((mul_pos hp.1 hp.2).le.trans h)]

/-- With y positive, 32 ≤ t ≤ T, RH bounds the normalized gauge
at every width by a finite quantity depending only on T.
Use the count through T to dominate the numerator and discard
the factor 1/t. This provides an upper bound for the image set. -/
private theorem logGauge_uniform (hRH : RiemannHypothesis) {y t T : ℝ} (hy : 0 < y) (ht : 32 ≤ t)
    (htT : t ≤ T) (r : ℝ) :
    phaseGauge y t r / t / Analysis.phaseLogWeight t ≤
      positiveZeroCount T * (5 * (Real.log T * Real.log (Real.log T))) := by
  have hp : 1 ≤ t := by linarith only [ht]
  have hn := zero_le_one.trans hp
  have hm := zeroCount_mono hn htT
  rw [zeroCount_eq_two_positive hRH hn, zeroCount_eq_two_positive hRH (hn.trans htT)] at hm
  have h := phaseGauge_bounds hRH hy hn r
  have hg := (abs_nonneg _).trans h.1
  have hu := h.2.trans (le_of_mul_le_mul_left hm zero_lt_two)
  rw [div_eq_mul_one_div (phaseGauge y t r / t)]
  exact
    mul_le_mul ((div_le_self hg hp).trans hu) (phase_weight_reciprocal ht htT)
      (one_div_pos.mpr (Analysis.phaseLogWeight_pos ht)).le (hg.trans hu)

/-- On RH, if x−h > 0, A ≥ 32 and y,t belong to the two defining
intervals, the absolute phase prefix divided by t is at most the
measured maximum times the logarithmic weight. Check boundedness
of the entire image before applying the supremum inequality. -/
theorem phase_le_logPeak (hRH : RiemannHypothesis) {x h A T y t : ℝ} (d : ℝ → ℝ) (hx : 0 < x - h)
    (ha : 32 ≤ A) (hy : y ∈ Set.Icc (x - h) (x + h)) (ht : t ∈ Set.Icc A T) :
    |positivePhaseSum y t| / t ≤ phaseLogPeak x h A T d * Analysis.phaseLogWeight t := by
  have hs := ha.trans ht.1
  have hn : 0 ≤ t := by linarith only [hs]
  have hp := Analysis.phaseLogWeight_pos hs
  have hg := (phaseGauge_bounds hRH (hx.trans_le hy.1) hn (d t)).1
  apply (div_le_div_of_nonneg_right hg hn).trans
  rw [← div_le_iff₀ hp]
  apply le_csSup _ (Set.mem_image2.mpr ⟨y, hy, t, ht, rfl⟩)
  refine ⟨positiveZeroCount T * (5 * (Real.log T * Real.log (Real.log T))), ?_⟩
  rintro _ ⟨z, hz, s, h', rfl⟩
  exact logGauge_uniform hRH (hx.trans_le hz.1) (ha.trans h'.1) h'.2 (d s)

/-- On RH for x−h > 0, h ≥ 0 and 32 ≤ A ≤ T the measured
logarithmic peak is nonnegative for every width function.
Use the positive weight at A and the absolute prefix at x. -/
theorem phaseLogPeak_nonneg (hRH : RiemannHypothesis) {x h A T : ℝ} (d : ℝ → ℝ) (hx : 0 < x - h)
    (hh : 0 ≤ h) (ha : 32 ≤ A) (hat : A ≤ T) : 0 ≤ phaseLogPeak x h A T d := by
  have hy : x ∈ Set.Icc (x - h) (x + h) := ⟨sub_le_self _ hh, le_add_of_nonneg_right hh⟩
  have h := phase_le_logPeak hRH d hx ha hy (show A ∈ Set.Icc A T from ⟨le_rfl, hat⟩)
  apply le_of_mul_le_mul_right _ (Analysis.phaseLogWeight_pos ha)
  rw [zero_mul]
  exact (div_nonneg (abs_nonneg _) (by linarith only [ha])).trans h

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
