/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalWindowNormalization

/-! # Signed explicit formula averaged over the histogram -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- A bound on every inner slice passes through the remaining unit
integral and the positive finite average, whose weights sum to one. -/
private theorem density_of_slices {f : ℝ → ℝ} {C : ℝ}
    (hf : ∀ a b, IntervalIntegrable f MeasureTheory.volume a b)
    (h :
      ∀ i < 48,
        ∀ j < 48, ∀ u ∈ Set.Icc (0 : ℝ) 1, (∫ v in (0 : ℝ)..1, f (binShift (i + j) u v)) ≤ C) :
    densityAverage f ≤ C := by
  apply le_trans _ (bin_mean_const C).le
  unfold densityAverage binMean
  apply div_le_div_of_nonneg_right _ (by norm_num only)
  refine
    Finset.sum_le_sum fun i hi ↦
      Finset.sum_le_sum fun j hj ↦
        mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hu :=
    intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
      ((bin_inner_continuous hf (i + j)).intervalIntegrable _ _) (intervalIntegrable_const (c := C))
      (h i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj))
  simpa only [cellAverage, intervalIntegral.integral_const, sub_zero, one_smul] using hu

/-- Pull the locally integrable moving discrepancy back along an
affine function of nonzero slope, with either orientation. -/
private theorem moving_affine (a : ℝ) {m : ℝ} (hm : m ≠ 0) :
    IntervalIntegrable (fun v ↦ movingError (a + m * v)) MeasureTheory.volume 0 1 := by
  have h := (moving_error_integrable a (a + m)).comp_add_left a
  rw [sub_self, add_sub_cancel_left] at h
  have hi := h.comp_mul_left (c := m)
  rw [zero_div, div_self hm] at hi
  exact hi

/-- Integrating a pointwise normalization estimate on the unit interval
adds 0.001 to the signed integral cost for either sign. -/
private theorem signed_slice {a m T σ : ℝ} {f : ℝ → ℝ} (hm : m ≠ 0) (hs : σ = 1 ∨ σ = -1)
    (hf : IntervalIntegrable f MeasureTheory.volume 0 1)
    (hn :
      ∀ v ∈ Set.Icc (0 : ℝ) 1,
        f v ≤ σ * (movingError (a + m * v) + signedPhases T (a + m * v)) + 0.001)
    (hi : |∫ v in (0 : ℝ)..1, movingError (a + m * v) + signedPhases T (a + m * v)| ≤ 0.000031) :
    (∫ v in (0 : ℝ)..1, f v) ≤ 0.001031 := by
  have hp : Continuous (fun v ↦ signedPhases T (a + m * v)) :=
    (signed_phases_continuous T).comp (continuous_const.add (continuous_const.mul continuous_id'))
  have hg := ((moving_affine a hm).add (hp.intervalIntegrable _ _)).const_mul σ
  apply
    (intervalIntegral.integral_mono_on zero_le_one hf (hg.add intervalIntegrable_const) hn).trans
  rw [intervalIntegral.integral_add hg intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, one_smul]
  rcases hs with rfl | rfl <;> linarith only [(abs_le.mp hi).1, (abs_le.mp hi).2]

/-- For each histogram slice, both endpoints and hence the whole
oriented interval lie within two log units of the center. -/
private theorem slice_range {L H σ a m : ℝ} {i j : ℕ} {u : ℝ} (hh : H ∈ Set.Ioc (0 : ℝ) 1)
    (hs : σ = 1 ∨ σ = -1) (hi : i < 48) (hj : j < 48) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (he : ∀ v : ℝ, L + σ * H * binShift (i + j) u v = a + m * v) :
    Set.uIcc a (a + m) ⊆ Set.Icc (L - 2) (L + 2) := by
  have h (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1) : a + m * v ∈ Set.Icc (L - 2) (L + 2) := by
    rw [← he]
    have hb := abs_le.mp (window_shift_abs hs hh.1.le (bin_shift_mem hi hj hu hv))
    constructor <;> linarith only [hb.1, hb.2, hh.2]
  have h₀ := h 0 (Set.left_mem_Icc.mpr zero_le_one)
  have h₁ := h 1 (Set.right_mem_Icc.mpr zero_le_one)
  rw [mul_zero, add_zero] at h₀
  rw [mul_one] at h₁
  exact Set.Icc_subset_Icc (le_min h₀.1 h₁.1) (max_le h₀.2 h₁.2)

/-- For each sufficiently large truncation, averaging the sum of
the fixed discrepancy and the signed phases costs at most 0.001031.
The truncation threshold works for every cell simultaneously. -/
theorem signed_density_bound (hRH : RiemannHypothesis) {x K σ : ℝ} (hx : 0 < x)
    (hl : 43 ≤ Real.log x) (hk : K ∈ Set.Icc (0.38 : ℝ) 0.4) (hs : σ = 1 ∨ σ = -1) :
    let W := Real.log x / (2 * Real.pi * K)
    let H := W / Real.sqrt x
    ∀ᶠ T in Filter.atTop,
      densityAverage (windowError x W σ) ≤
        densityAverage (fun r ↦ -σ * signedPhases T (Real.log x + σ * H * r)) + 0.001031 := by
  intro W H
  obtain ⟨hh, hm, ht⟩ := kernel_scale_range hx hl hk
  have hc := window_cubic_cost hx hl hk.1
  filter_upwards [signed_window_eventually hRH hl hh.1 hm ht] with T hT
  let g := fun r ↦ signedPhases T (Real.log x + σ * H * r)
  have hg : Continuous g :=
    (signed_phases_continuous T).comp (continuous_const.add (continuous_const.mul continuous_id'))
  have hi (a b : ℝ) : IntervalIntegrable (fun r ↦ σ * g r) MeasureTheory.volume a b :=
    (hg.intervalIntegrable a b).const_mul σ
  have hw := window_integrable hx.le W σ
  change _ ≤ densityAverage (fun r ↦ -σ * g r) + _
  rw [density_average_mul, neg_mul, neg_add_eq_sub, le_sub_iff_add_le, ← density_average_mul, ←
    density_average_add hw hi]
  refine density_of_slices (fun a b ↦ (hw a b).add (hi a b)) ?_
  intro i h₁ j h₂ u hu
  let m := σ * H / 48
  let a := Real.log x + σ * H * ((u - binOffset (i + j)) / 48)
  have ha : |m| = H / 48 := by
    have hσ : |σ| = 1 := by rcases hs with rfl | rfl <;> norm_num only
    rw [show m = σ * H / 48 from rfl, abs_div, abs_mul, hσ, one_mul, abs_of_pos hh.1,
      abs_of_pos (by norm_num only : (0 : ℝ) < 48)]
  have he (v : ℝ) : Real.log x + σ * H * binShift (i + j) u v = a + m * v := by
    rw [bin_shift_affine]
    unfold a m
    ring
  have hp : m ≠ 0 := abs_pos.mp (ha.symm ▸ div_pos hh.1 (by norm_num only : (0 : ℝ) < 48))
  apply
    signed_slice hp hs (bin_inner_integrable (fun a b ↦ (hw a b).add (hi a b)) _ u) _
      (hT a m ha (slice_range hh hs h₁ h₂ hu he))
  intro v hv
  dsimp only [g]
  rw [← he, mul_add]
  have hn := window_normalization hRH hx hl hh hc hs (bin_shift_mem h₁ h₂ hu hv)
  linarith only [hn]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
