/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.FiniteHeightAbel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Sliding windows of finite height prefixes -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- Given a finite family of heights γ with real coefficients u,
take the difference of the two closed prefixes at t+d and t.
For d ≥ 0 this counts the interval (t,t+d] with the given weights.
The difference permits evaluation by a sweep over only the endpoints. -/
noncomputable def heightWindow {ι : Type*} (s : Finset ι) (γ u : ι → ℝ) (d t : ℝ) : ℝ :=
  FiniteHeightAbel.heightPrefix s γ u (t + d) - FiniteHeightAbel.heightPrefix s γ u t

/-- A real weight w on the half-open interval [a,b) and zero elsewhere.
This is the contribution of one height b to a moving sum of width b−a.
It also represents a product when two such intervals are intersected. -/
private noncomputable def heightPulse (a b w : ℝ) : ℝ → ℝ :=
  (Set.Ico a b).indicator (fun _ => w)

/-- At width d ≥ 0 a point at height y contributes weight w exactly
for y−d ≤ t < y. Check the two endpoint tests, as needed in the
passage from prefix differences to finite indicator sums. -/
private theorem cutoff_sub_eq_pulse {d : ℝ} (hd : 0 ≤ d) (y w t : ℝ) :
    (if y ≤ t + d then w else 0) - (if y ≤ t then w else 0) = heightPulse (y - d) y w t := by
  simp only [heightPulse, Set.indicator_apply, Set.mem_Ico, sub_le_iff_le_add]
  by_cases hy : y ≤ t
  · have h := hy.trans (le_add_of_nonneg_right hd)
    simp only [h, hy, not_lt.mpr hy, and_false, ↓reduceIte, sub_self]
  · simp only [hy, lt_of_not_ge hy, and_true, ↓reduceIte, sub_zero]

/-- For arbitrary finite real data and nonnegative width, the moving
sum is a sum of interval pulses. Distribute subtraction through the
two prefixes to obtain an integrable representation. -/
private theorem heightWindow_eq_pulses {ι : Type*} (s : Finset ι) (γ v : ι → ℝ) {d : ℝ} (hd : 0 ≤ d)
    (t : ℝ) : heightWindow s γ v d t = ∑ i ∈ s, heightPulse (γ i - d) (γ i) (v i) t := by
  simp only [heightWindow, FiniteHeightAbel.heightPrefix, ← Finset.sum_sub_distrib,
    cutoff_sub_eq_pulse hd]

/-- Every real pulse on a finite interval is integrable, including
empty and degenerate intervals. Restrict a constant function to a set
of finite measure for the point and pair integrals. -/
private theorem integrable_heightPulse (a b w : ℝ) :
    MeasureTheory.Integrable (heightPulse a b w) := by
  rw [heightPulse, MeasureTheory.integrable_indicator_iff measurableSet_Ico]
  exact MeasureTheory.integrableOn_const measure_Ico_lt_top.ne eNorm_ne_top

/-- For real endpoints a,b and weight w the pulse integral is
max(b−a,0)w. Use the real volume of a half-open interval to keep
tangencies and disjoint pairs in the same overlap formula. -/
private theorem integral_heightPulse (a b w : ℝ) :
    (∫ t, heightPulse a b w t) = max (b - a) 0 * w := by
  rw [heightPulse, MeasureTheory.integral_indicator measurableSet_Ico,
    MeasureTheory.setIntegral_const, Real.volume_real_Ico, smul_eq_mul]

/-- With nonnegative width the moving sum is integrable on the
real line. Express it as a finite sum of integrable pulses, also
when several heights coincide. -/
theorem integrable_heightWindow {ι : Type*} (s : Finset ι) (γ v : ι → ℝ) {d : ℝ} (hd : 0 ≤ d) :
    MeasureTheory.Integrable (heightWindow s γ v d) := by
  rw [show heightWindow s γ v d = _ from funext (heightWindow_eq_pulses s γ v hd)]
  exact MeasureTheory.integrable_finsetSum s fun _ _ => integrable_heightPulse _ _ _

/-- For any weights and width d ≥ 0 the integral of the moving
sum over all starts equals d times the sum of the weights.
Each height contributes over an interval of length d. -/
theorem integral_heightWindow {ι : Type*} (s : Finset ι) (γ v : ι → ℝ) {d : ℝ} (hd : 0 ≤ d) :
    (∫ t, heightWindow s γ v d t) = d * ∑ i ∈ s, v i := by
  simp only [heightWindow_eq_pulses s γ v hd]
  rw [MeasureTheory.integral_finsetSum s fun _ _ => integrable_heightPulse _ _ _]
  simp only [integral_heightPulse, sub_sub_cancel, max_eq_left hd, Finset.mul_sum]

/-- Any two pulses multiply to one pulse on their intersection.
Combine the two indicators before using the interval endpoints.
This handles disjoint pairs without a separate integration rule. -/
private theorem heightPulse_mul (a b c d p q t : ℝ) :
    heightPulse a b p t * heightPulse c d q t = heightPulse (max a c) (min b d) (p * q) t := by
  rw [heightPulse, heightPulse, heightPulse, ← Set.Ico_inter_Ico, ← Set.indicator_indicator]
  by_cases h : t ∈ Set.Ico a b
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h,
      Set.indicator_mul_right (Set.Ico c d) (fun _ => p) (fun _ => q)]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, zero_mul]

/-- Two windows of the same nonnegative width have an integrable
product. Expand first in the left coefficient and then in the right,
using only finite sums of intersection pulses. -/
theorem integrable_heightWindow_mul {ι : Type*} (s : Finset ι) (γ v w : ι → ℝ) {d : ℝ}
    (hd : 0 ≤ d) :
    MeasureTheory.Integrable (fun t => heightWindow s γ v d t * heightWindow s γ w d t) := by
  simp only [heightWindow_eq_pulses s γ v hd, heightWindow_eq_pulses s γ w hd, Finset.sum_mul,
    Finset.mul_sum, heightPulse_mul]
  exact
    MeasureTheory.integrable_finsetSum s fun _ _ =>
      MeasureTheory.integrable_finsetSum s fun _ _ => integrable_heightPulse _ _ _

/-- Subtracting the larger left endpoint from the smaller right
endpoint gives d−|a−b| before truncation. Compare a and b to obtain
the triangular kernel in the window identity. -/
private theorem window_overlap (a b d : ℝ) : min a b - max (a - d) (b - d) = d - |a - b| := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right (sub_le_sub_right h d), abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, max_eq_left (sub_le_sub_right h d), abs_of_nonneg (sub_nonneg.mpr h)]
    ring

/-- For finite real data and width d ≥ 0, the integral of the
product of two moving sums is the weighted sum over ordered pairs,
with weight max(d−|γᵢ−γⱼ|,0). Integrating intersection pulses proves
the formula used to replace pair enumeration by a single sweep. -/
theorem integral_heightWindow_mul {ι : Type*} (s : Finset ι) (γ v w : ι → ℝ) {d : ℝ} (hd : 0 ≤ d) :
    (∫ t, heightWindow s γ v d t * heightWindow s γ w d t) =
      ∑ i ∈ s, ∑ j ∈ s, max (d - |γ i - γ j|) 0 * (v i * w j) := by
  simp only [heightWindow_eq_pulses s γ v hd, heightWindow_eq_pulses s γ w hd, Finset.sum_mul,
    Finset.mul_sum, heightPulse_mul]
  rw [MeasureTheory.integral_finsetSum s fun _ _ =>
      MeasureTheory.integrable_finsetSum s fun _ _ => integrable_heightPulse _ _ _]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [MeasureTheory.integral_finsetSum s fun _ _ => integrable_heightPulse _ _ _]
  simp only [integral_heightPulse, window_overlap]

/-- If every height lies in [0,R], the window sum vanishes outside
[−d,R) for d ≥ 0. Use containment for each pulse to justify the
finite length factor in the subsequent integral inequality. -/
theorem heightWindow_off {ι : Type*} (s : Finset ι) (γ v : ι → ℝ) {R d t : ℝ} (hd : 0 ≤ d)
    (hγ : ∀ i ∈ s, γ i ∈ Set.Icc 0 R) (ht : t ∉ Set.Ico (-d) R) : heightWindow s γ v d t = 0 := by
  rw [heightWindow_eq_pulses s γ v hd]
  apply Finset.sum_eq_zero
  intro i hi
  exact
    Set.indicator_of_notMem
      (fun h : t ∈ Set.Ico (γ i - d) (γ i) =>
        ht ⟨(show -d ≤ γ i - d by linarith only [(hγ i hi).1]).trans h.1, h.2.trans_le (hγ i hi).2⟩)
      _

end PseudoPrime.Analysis
