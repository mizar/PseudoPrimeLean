/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.PositiveZeroWindow
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.PositiveZeroCountCap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A bounded maximum of the measured phase -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- At a base y and cutoff t, use the absolute positive phase
sum when r ≤ 0. For a positive width r use the smaller of its
moving root mean square and the count. This gives two choices
for an upper bound without any uniform correlation assumption. -/
noncomputable def phaseGauge (y t r : ℝ) : ℝ :=
  if 0 < r then min (Real.sqrt (positivePhaseMass y t r)) (positiveZeroCount t)
  else |positivePhaseSum y t|

/-- For y > 0 and t ≥ 0 on RH, the gauge at every real width lies
between the absolute phase sum and the positive count. Use the two
independent bounds when r is positive, and the count bound otherwise.
In particular the gauge stays bounded as the width tends to zero. -/
theorem phaseGauge_bounds (hRH : RiemannHypothesis) {y t : ℝ} (hy : 0 < y) (ht : 0 ≤ t) (r : ℝ) :
    |positivePhaseSum y t| ≤ phaseGauge y t r ∧ phaseGauge y t r ≤ positiveZeroCount t := by
  have h := abs_positivePhaseSum_le_count hRH hy ht
  rw [phaseGauge]
  by_cases hr : 0 < r
  · rw [ite_eq_left hr]
    exact ⟨le_min (abs_positivePhaseSum_le_mass y ht hr) h, min_le_right _ _⟩
  · rw [ite_eq_right hr]
    exact ⟨le_rfl, h⟩

/-- On RH, for y positive and log t ≥ 10 with t positive, the
gauge at every real width is at most t(log t−2.809)/(2π).
Apply the count cap after the width-independent bound. -/
theorem phaseGauge_le_log (hRH : RiemannHypothesis) {y t : ℝ} (hy : 0 < y) (ht : 0 < t)
    (hu : 10 ≤ Real.log t) (r : ℝ) :
    phaseGauge y t r ≤ t * (Real.log t - 2809 / 1000) / (2 * Real.pi) := by
  exact (phaseGauge_bounds hRH hy ht.le r).2.trans (positiveZeroCount_cap hRH ht hu)

/-- For the base interval [x−h,x+h] and height interval [A,T],
take the supremum of t^c times the gauge divided by t.
The width function d may be chosen separately at every height.
Multiplication by A^(−c) gives the normalized quantity used in
the explicit all-real estimate. -/
noncomputable def phasePeak (x h A T c : ℝ) (d : ℝ → ℝ) : ℝ :=
  sSup
    (Set.image2 (fun y t => phaseGauge y t (d t) / t * t ^ c) (Set.Icc (x - h) (x + h))
      (Set.Icc A T))

/-- If y > 0, 0 < A ≤ t ≤ T and c ≥ 0, the weighted gauge
is bounded on RH by the positive count through T times T^c/A.
Use monotonicity of the count and of the real power. The bound
is independent of the width and supplies boundedness of the image. -/
private theorem phaseGauge_uniform (hRH : RiemannHypothesis) {y A t T c : ℝ} (hy : 0 < y)
    (ha : 0 < A) (ht : t ∈ Set.Icc A T) (hc : 0 ≤ c) (r : ℝ) :
    phaseGauge y t r / t * t ^ c ≤ positiveZeroCount T / A * T ^ c := by
  have hp := ha.trans_le ht.1
  have hm := zeroCount_mono hp.le ht.2
  rw [zeroCount_eq_two_positive hRH hp.le, zeroCount_eq_two_positive hRH (hp.le.trans ht.2)] at hm
  have hh := (phaseGauge_bounds hRH hy hp.le r).2.trans (le_of_mul_le_mul_left hm zero_lt_two)
  have hn := ((abs_nonneg _).trans (phaseGauge_bounds hRH hy hp.le r).1).trans hh
  exact
    mul_le_mul (div_le_div₀ hn hh ha ht.1) (Real.rpow_le_rpow hp.le ht.2 hc)
      (Real.rpow_nonneg hp.le _) (div_nonneg hn ha.le)

/-- On RH assume x−h > 0, A > 0, c ≥ 0 and choose any y and t
in the two defining intervals of the supremum. Then the weighted
absolute phase prefix is bounded by the peak for every width function.
Bound the image first, so the real supremum is an actual upper bound. -/
theorem phase_le_peak (hRH : RiemannHypothesis) {x h A T c y t : ℝ} (d : ℝ → ℝ) (hx : 0 < x - h)
    (ha : 0 < A) (hc : 0 ≤ c) (hy : y ∈ Set.Icc (x - h) (x + h)) (ht : t ∈ Set.Icc A T) :
    |positivePhaseSum y t| / t * t ^ c ≤ phasePeak x h A T c d := by
  have ht' := ha.le.trans ht.1
  have h₁ := (phaseGauge_bounds hRH (hx.trans_le hy.1) ht' (d t)).1
  apply
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h₁ ht') (Real.rpow_nonneg ht' c)).trans
  apply le_csSup _ (Set.mem_image2.mpr ⟨y, hy, t, ht, rfl⟩)
  refine ⟨positiveZeroCount T / A * T ^ c, ?_⟩
  rintro _ ⟨z, hz, s, hs, rfl⟩
  exact phaseGauge_uniform hRH (hx.trans_le hz.1) ha hs hc (d s)

/-- Under RH, x−h > 0, A > 0 and c ≥ 0, on the same two intervals
the absolute phase prefix divided by t is at most the measured peak
times t^(−c). Divide the weighted inequality by a positive real power
to obtain the input for integration. -/
theorem phase_le_peak_power (hRH : RiemannHypothesis) {x h A T c y t : ℝ} (d : ℝ → ℝ)
    (hx : 0 < x - h) (ha : 0 < A) (hc : 0 ≤ c) (hy : y ∈ Set.Icc (x - h) (x + h))
    (ht : t ∈ Set.Icc A T) : |positivePhaseSum y t| / t ≤ phasePeak x h A T c d * t ^ (-c) := by
  have hp := ha.trans_le ht.1
  rw [Real.rpow_neg hp.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hp c)]
  exact phase_le_peak hRH d hx ha hc hy ht

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
