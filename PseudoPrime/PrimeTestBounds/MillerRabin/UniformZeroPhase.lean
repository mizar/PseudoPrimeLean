/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Weighted zero mass and phase surplus -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A pointwise phase surplus on selected zeros contributes at least the
selected kernel mass times the phase threshold. Multiplicities can be included
in the index type or in the summands. -/
public theorem phase_surplus_ge_mass {ι : Type*} (s : Set ι) (w r : ι → ℝ) (δ : ℝ)
    (h₀ : ∀ i, 0 ≤ w i + r i) (hs : ∀ i ∈ s, δ * w i ≤ w i + r i) (hw : Summable (s.indicator w))
    (hr : Summable (fun i ↦ w i + r i)) : δ * (∑' i, s.indicator w i) ≤ ∑' i, (w i + r i) := by
  rw [← tsum_mul_left]
  apply Summable.tsum_le_tsum _ (hw.mul_left δ) hr
  intro i
  by_cases hi : i ∈ s
  · rw [Set.indicator_of_mem hi]
    exact hs i hi
  · rw [Set.indicator_of_notMem hi, mul_zero]
    exact h₀ i

/-- For absolutely summable complex zero contributions, the selected mass
times the phase threshold is a lower bound for the full phase surplus. -/
public theorem phase_surplus_ge_complex_mass {ι : Type*} (s : Set ι) (z : ι → ℂ) (δ : ℝ)
    (hz : Summable (fun i ↦ ‖z i‖)) (hs : ∀ i ∈ s, δ * ‖z i‖ ≤ ‖z i‖ + (z i).re) :
    δ * (∑' i, s.indicator (fun j ↦ ‖z j‖) i) ≤ ∑' i, (‖z i‖ + (z i).re) := by
  have hr : Summable (fun i ↦ (z i).re) := by
    apply Summable.of_norm
    exact
      hz.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun i ↦ (Real.norm_eq_abs (z i).re).trans_le (Complex.abs_re_le_norm (z i)))
  apply
    phase_surplus_ge_mass s (fun i ↦ ‖z i‖) (fun i ↦ (z i).re) δ _ hs (hz.indicator s) (hz.add hr)
  intro i
  linarith only [(neg_le_abs (z i).re).trans (Complex.abs_re_le_norm (z i))]

/-- For absolutely summable zero terms, the signed real sum equals the
absolute mass less the phase surplus. -/
public theorem signed_zero_sum_eq_mass_sub {ι : Type*} (z : ι → ℂ) (hz : Summable (fun i ↦ ‖z i‖)) :
    -(∑' i, (z i).re) = (∑' i, ‖z i‖) - ∑' i, (‖z i‖ + (z i).re) := by
  have hr : Summable (fun i ↦ (z i).re) :=
    Summable.of_norm_bounded hz
      (fun i ↦ (Real.norm_eq_abs (z i).re).trans_le (Complex.abs_re_le_norm (z i)))
  rw [hz.tsum_add hr]
  linarith only

/-- Subtract the certified selected mass from any upper bound on the absolute
zero mass to bound the signed zero term in the explicit formula. -/
public theorem signed_zero_sum_le_of_phase {ι : Type*} (s : Set ι) (z : ι → ℂ)
    (hz : Summable (fun i ↦ ‖z i‖)) {δ M : ℝ} (hs : ∀ i ∈ s, δ * ‖z i‖ ≤ ‖z i‖ + (z i).re)
    (hM : (∑' i, ‖z i‖) ≤ M) : -(∑' i, (z i).re) ≤ M - δ * ∑' i, s.indicator (fun j ↦ ‖z j‖) i := by
  rw [signed_zero_sum_eq_mass_sub z hz]
  exact sub_le_sub hM (phase_surplus_ge_complex_mass s z δ hz hs)

/-- The two proposed phase-surplus slopes leave strict room at the
corresponding quadratic cutoff coefficients for the K186 forward slope. -/
private theorem k186_phase_target_slack :
    (3 / 8 - 1 / 23000 : ℝ) ^ 2 < (0.7216056623106 : ℝ) ^ 2 * 0.269999 ∧
    (3 / 8 - 1 / 70 : ℝ) ^ 2 < (0.7216056623106 : ℝ) ^ 2 * 0.2499 := by
  constructor <;> norm_num only

/-- At each proposed cutoff, the K186 forward slope exceeds the conductor
slope reduced by the corresponding target phase surplus. -/
public theorem k186_phase_target_slopes :
    (3 / 8 - 1 / 23000 : ℝ) < 0.7216056623106 * Real.sqrt 0.269999 ∧
    (3 / 8 - 1 / 70 : ℝ) < 0.7216056623106 * Real.sqrt 0.2499 := by
  have hs (c η : ℝ) (hc : 0 ≤ c) (hη : 0 ≤ 3 / 8 - η)
      (h : (3 / 8 - η) ^ 2 < (0.7216056623106 : ℝ) ^ 2 * c) :
      3 / 8 - η < 0.7216056623106 * Real.sqrt c := by
    apply (sq_lt_sq₀ hη (mul_nonneg (by norm_num only) (Real.sqrt_nonneg c))).1
    rw [mul_pow, Real.sq_sqrt hc]
    exact h
  exact ⟨hs _ _ (by norm_num only) (by norm_num only) k186_phase_target_slack.1,
    hs _ _ (by norm_num only) (by norm_num only) k186_phase_target_slack.2⟩

private theorem log_square_error_eventually_lt {A C : ℝ} (hA : 0 < A) :
    ∃ L₀ : ℝ, ∀ L ≥ L₀, C * Real.log L ^ 2 < A * L := by
  have hbase : Asymptotics.IsLittleO Filter.atTop
      (fun L : ℝ ↦ Real.log L ^ 2) (fun L : ℝ ↦ L) := by
    simpa only [Real.rpow_two, Real.rpow_one] using
      (isLittleO_log_rpow_rpow_atTop (s := 1) 2 one_pos)
  have h := (hbase.const_mul_left C).bound (half_pos hA)
  have hpos : Filter.Eventually (fun L : ℝ ↦ 0 < L) Filter.atTop :=
    Filter.eventually_gt_atTop 0
  apply Filter.eventually_atTop.mp
  filter_upwards [h, hpos] with L hL hp
  have hb := (le_abs_self (C * Real.log L ^ 2)).trans hL
  rw [Real.norm_eq_abs, abs_of_pos hp] at hb
  exact hb.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hA) hp)

/-- A positive phase-reduced slope gap eventually absorbs any fixed
logarithm-squared error in the scalar witness comparison. -/
public theorem phase_slope_eventual_comparison {α c η C : ℝ}
    (h : 3 / 8 - η < α * Real.sqrt c) :
    ∃ L₀ : ℝ, ∀ L ≥ L₀,
      (3 / 8 - η) * L + C * Real.log L ^ 2 < (α * Real.sqrt c) * L := by
  obtain ⟨L₀, hL₀⟩ := log_square_error_eventually_lt (C := C) (sub_pos.mpr h)
  refine ⟨L₀, fun L hL ↦ ?_⟩
  have hb := hL₀ L hL
  rw [sub_mul] at hb
  linarith only [hb]

private theorem log_sq_le_sqrt_mul {L : ℝ} (hL : 1 ≤ L) :
    Real.log L ^ 2 ≤ 16 * Real.sqrt L := by
  have hp : 0 < L := zero_lt_one.trans_le hL
  have hq := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hp))
  rw [Real.log_sqrt (Real.sqrt_nonneg L), Real.log_sqrt hp.le] at hq
  have hlog : Real.log L ≤ 4 * Real.sqrt (Real.sqrt L) := by linarith only [hq]
  have hs := pow_le_pow_left₀ (Real.log_nonneg hL) hlog 2
  rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg L)] at hs
  norm_num only at hs
  exact hs

/-- A logarithm-squared error with nonnegative coefficient `C` is absorbed
by the positive linear margin `A` from `(32 * C / A)^2` onward, for `L ≥ 1`. -/
public theorem phase_explicit_error_bound {A C L : ℝ} (hA : 0 < A) (hC : 0 ≤ C)
    (hL : 1 ≤ L) (hstart : (32 * C / A) ^ 2 ≤ L) :
    C * Real.log L ^ 2 < A * L := by
  have hroot : 32 * C / A ≤ Real.sqrt L := by
    apply (sq_le_sq₀ (div_nonneg (mul_nonneg (by norm_num only) hC) hA.le)
      (Real.sqrt_nonneg L)).mp
    rw [Real.sq_sqrt (zero_le_one.trans hL)]
    exact hstart
  have hmul := (div_le_iff₀ hA).mp hroot
  have hp : 0 < Real.sqrt L := Real.sqrt_pos.mpr (zero_lt_one.trans_le hL)
  have h := mul_le_mul_of_nonneg_right hmul hp.le
  have hs := Real.sq_sqrt (zero_le_one.trans hL)
  have he := mul_le_mul_of_nonneg_left (log_sq_le_sqrt_mul hL) hC
  have hpos := mul_pos hA (zero_lt_one.trans_le hL)
  nlinarith only [h, congrArg (A * ·) hs, he, hpos]

/-- Rational lower bounds for the two K186 slope gaps can be substituted
directly into the explicit starting-point formula. -/
public theorem k186_phase_rational_margins :
    (3 / 8 - 1 / 23000 + 1 / 12500000 : ℝ) < 0.7216056623106 * Real.sqrt 0.269999 ∧
    (3 / 8 - 1 / 70 + 1 / 62500 : ℝ) < 0.7216056623106 * Real.sqrt 0.2499 := by
  constructor <;>
    apply (sq_lt_sq₀ (by norm_num only)
      (mul_nonneg (by norm_num only) (Real.sqrt_nonneg _))).1 <;>
    rw [mul_pow, Real.sq_sqrt (by norm_num only)] <;>
    norm_num only

/-- For each target coefficient, a rational threshold in terms of the
combined logarithm-squared error coefficient suffices for strict comparison. -/
public theorem k186_phase_target_comparisons {C L : ℝ} (hC : 0 ≤ C) (hL : 1 ≤ L) :
    ((400000000 * C) ^ 2 ≤ L →
      (3 / 8 - 1 / 23000) * L + C * Real.log L ^ 2 <
        (0.7216056623106 * Real.sqrt 0.269999) * L) ∧
    ((2000000 * C) ^ 2 ≤ L →
      (3 / 8 - 1 / 70) * L + C * Real.log L ^ 2 <
        (0.7216056623106 * Real.sqrt 0.2499) * L) := by
  have hs (B A D : ℝ) (hA : 0 < A) (h : B + A < D)
      (hstart : (32 * C / A) ^ 2 ≤ L) : B * L + C * Real.log L ^ 2 < D * L := by
    have he := phase_explicit_error_bound hA hC hL hstart
    have hm := mul_lt_mul_of_pos_right h (zero_lt_one.trans_le hL)
    rw [add_mul] at hm
    linarith only [he, hm]
  refine ⟨fun h ↦ hs _ (1 / 12500000) _ (by norm_num only) k186_phase_rational_margins.1 ?_,
    fun h ↦ hs _ (1 / 62500) _ (by norm_num only) k186_phase_rational_margins.2 ?_⟩
  · convert h using 1
    ring
  · convert h using 1
    ring

end PseudoPrime.PrimeTestBounds.MillerRabin
