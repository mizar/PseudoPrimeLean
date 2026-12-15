/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.ExponentialBounds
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

/-- Two rotations of the same zero term cannot both have maximal negative
real part if their relative rotation is bounded away from one. -/
private theorem phase_pair_pointwise (z w : ℂ) {δ : ℝ} (hw : ‖w‖ = 1) (hδ : ‖1 + w‖ ≤ 2 - δ) :
    δ * ‖z‖ ≤ (‖z‖ + z.re) + (‖z * w‖ + (z * w).re) := by
  have h := (neg_le_abs (z + z * w).re).trans (Complex.abs_re_le_norm _)
  have he : z + z * w = z * (1 + w) := by rw [mul_add, mul_one]
  rw [Complex.add_re, he, norm_mul] at h
  have hb := mul_le_mul_of_nonneg_left hδ (norm_nonneg z)
  rw [norm_mul, hw, mul_one]
  linarith only [h, hb]

/-- A unit rotation gives a nonnegative deduction bounded by twice the mass. -/
private theorem chord_deduction_bounds (w : ℂ) (hw : ‖w‖ = 1) :
    0 ≤ 2 - ‖1 + w‖ ∧ 2 - ‖1 + w‖ ≤ 2 := by
  constructor
  · apply sub_nonneg.mpr
    simpa only [norm_one, hw, show (1 : ℝ) + 1 = 2 by norm_num only] using norm_add_le (1 : ℂ) w
  · exact sub_le_self _ (norm_nonneg _)

/-- Twice the absolute mass dominates the series of chord deductions. -/
private theorem chord_deduction_summable {ι : Type*} (z w : ι → ℂ) (hz : Summable (fun i ↦ ‖z i‖))
    (hw : ∀ i, ‖w i‖ = 1) : Summable (fun i ↦ (2 - ‖1 + w i‖) * ‖z i‖) := by
  apply (hz.mul_left 2).of_nonneg_of_le
  · exact fun i ↦ mul_nonneg (chord_deduction_bounds (w i) (hw i)).1 (norm_nonneg _)
  · exact fun i ↦ mul_le_mul_of_nonneg_right (chord_deduction_bounds (w i) (hw i)).2 (norm_nonneg _)

/-- For two rotations of each absolutely summable term, the combined signed
sum is bounded by twice the absolute mass minus the full chord deduction.
The deduction uses each relative phase separately and retains multiplicity
through the index type. -/
public theorem signed_zero_sum_le_of_chords {ι : Type*} (z w : ι → ℂ)
    (hz : Summable (fun i ↦ ‖z i‖)) (hw : ∀ i, ‖w i‖ = 1) {M : ℝ} (hM : (∑' i, ‖z i‖) ≤ M) :
    -(∑' i, (z i).re) - (∑' i, (z i * w i).re) ≤ 2 * M - ∑' i, (2 - ‖1 + w i‖) * ‖z i‖ := by
  have hd := chord_deduction_summable z w hz hw
  have hy : Summable (fun i ↦ ‖z i * w i‖) := hz.congr fun i ↦ by rw [norm_mul, hw, mul_one]
  have hreal (v : ι → ℂ) (hv : Summable (fun i ↦ ‖v i‖)) : Summable (fun i ↦ (v i).re) :=
    Summable.of_norm_bounded hv (fun i ↦ (Real.norm_eq_abs _).trans_le (Complex.abs_re_le_norm _))
  have hb (i : ι) : (2 - ‖1 + w i‖) * ‖z i‖ ≤ 2 * ‖z i‖ + (z i).re + (z i * w i).re := by
    have h :=
      phase_pair_pointwise (z i) (w i) (hw i)
        (show ‖1 + w i‖ ≤ 2 - (2 - ‖1 + w i‖) by linarith only)
    rw [norm_mul, hw, mul_one] at h
    linarith only [h]
  have ha := (hz.mul_left 2).add (hreal z hz)
  have h := hd.tsum_le_tsum hb (ha.add (hreal (fun i ↦ z i * w i) hy))
  rw [ha.tsum_add (hreal (fun i ↦ z i * w i) hy), (hz.mul_left 2).tsum_add (hreal z hz),
    tsum_mul_left] at h
  linarith only [h, hM]

/-- For two cutoffs with the same absolute mass, separation of the relative
phases gives a deduction for the sum of their negative real contributions.
The two-cutoff inequality can be added across characters before selecting a cutoff. -/
public theorem signed_zero_sum_le_of_two_phases {ι : Type*} (s : Set ι) (z w : ι → ℂ)
    (hz : Summable (fun i ↦ ‖z i‖)) (hw : ∀ i, ‖w i‖ = 1) {δ M : ℝ}
    (hs : ∀ i ∈ s, ‖1 + w i‖ ≤ 2 - δ) (hM : (∑' i, ‖z i‖) ≤ M) :
    -(∑' i, (z i).re) - (∑' i, (z i * w i).re) ≤
      2 * M - δ * ∑' i, s.indicator (fun j ↦ ‖z j‖) i := by
  have hd := chord_deduction_summable z w hz hw
  have hh : (∑' i, δ * s.indicator (fun j ↦ ‖z j‖) i) ≤ ∑' i, (2 - ‖1 + w i‖) * ‖z i‖ := by
    apply ((hz.indicator s).mul_left δ).tsum_le_tsum _ hd
    intro i
    by_cases hi : i ∈ s
    · rw [Set.indicator_of_mem hi]
      exact mul_le_mul_of_nonneg_right (by linarith only [hs i hi]) (norm_nonneg _)
    · rw [Set.indicator_of_notMem hi, mul_zero]
      exact mul_nonneg (chord_deduction_bounds (w i) (hw i)).1 (norm_nonneg _)
  rw [tsum_mul_left] at hh
  exact (signed_zero_sum_le_of_chords z w hz hw hM).trans (sub_le_sub_left hh _)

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
  exact
    ⟨hs _ _ (by norm_num only) (by norm_num only) k186_phase_target_slack.1,
      hs _ _ (by norm_num only) (by norm_num only) k186_phase_target_slack.2⟩

private theorem log_square_error_eventually_lt {A C : ℝ} (hA : 0 < A) :
    ∃ L₀ : ℝ, ∀ L ≥ L₀, C * Real.log L ^ 2 < A * L := by
  have hbase : Asymptotics.IsLittleO Filter.atTop (fun L : ℝ ↦ Real.log L ^ 2) (fun L : ℝ ↦ L) := by
    simpa only [Real.rpow_two, Real.rpow_one] using
      (isLittleO_log_rpow_rpow_atTop (s := 1) 2 one_pos)
  have h := (hbase.const_mul_left C).bound (half_pos hA)
  have hpos : Filter.Eventually (fun L : ℝ ↦ 0 < L) Filter.atTop := Filter.eventually_gt_atTop 0
  apply Filter.eventually_atTop.mp
  filter_upwards [h, hpos] with L hL hp
  have hb := (le_abs_self (C * Real.log L ^ 2)).trans hL
  rw [Real.norm_eq_abs, abs_of_pos hp] at hb
  exact hb.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hA) hp)

/-- A positive phase-reduced slope gap eventually absorbs any fixed
logarithm-squared error in the scalar witness comparison. -/
public theorem phase_slope_eventual_comparison {α c η C : ℝ} (h : 3 / 8 - η < α * Real.sqrt c) :
    ∃ L₀ : ℝ, ∀ L ≥ L₀, (3 / 8 - η) * L + C * Real.log L ^ 2 < (α * Real.sqrt c) * L := by
  obtain ⟨L₀, hL₀⟩ := log_square_error_eventually_lt (C := C) (sub_pos.mpr h)
  refine ⟨L₀, fun L hL ↦ ?_⟩
  have hb := hL₀ L hL
  rw [sub_mul] at hb
  linarith only [hb]

private theorem log_sq_le_sqrt_mul {L : ℝ} (hL : 1 ≤ L) : Real.log L ^ 2 ≤ 16 * Real.sqrt L := by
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
public theorem phase_explicit_error_bound {A C L : ℝ} (hA : 0 < A) (hC : 0 ≤ C) (hL : 1 ≤ L)
    (hstart : (32 * C / A) ^ 2 ≤ L) : C * Real.log L ^ 2 < A * L := by
  have hroot : 32 * C / A ≤ Real.sqrt L := by
    apply (sq_le_sq₀ (div_nonneg (mul_nonneg (by norm_num only) hC) hA.le) (Real.sqrt_nonneg L)).mp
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
    apply (sq_lt_sq₀ (by norm_num only) (mul_nonneg (by norm_num only) (Real.sqrt_nonneg _))).1 <;>
    rw [mul_pow, Real.sq_sqrt (by norm_num only)] <;>
    norm_num only

/-- For each target coefficient, a rational threshold in terms of the
combined logarithm-squared error coefficient suffices for strict comparison. -/
public theorem k186_phase_target_comparisons {C L : ℝ} (hC : 0 ≤ C) (hL : 1 ≤ L) :
    ((400000000 * C) ^ 2 ≤ L →
        (3 / 8 - 1 / 23000) * L + C * Real.log L ^ 2 < (0.7216056623106 * Real.sqrt 0.269999) * L) ∧
      ((2000000 * C) ^ 2 ≤ L →
        (3 / 8 - 1 / 70) * L + C * Real.log L ^ 2 < (0.7216056623106 * Real.sqrt 0.2499) * L) := by
  have hs (B A D : ℝ) (hA : 0 < A) (h : B + A < D) (hstart : (32 * C / A) ^ 2 ≤ L) :
    B * L + C * Real.log L ^ 2 < D * L := by
    have he := phase_explicit_error_bound hA hC hL hstart
    have hm := mul_lt_mul_of_pos_right h (zero_lt_one.trans_le hL)
    rw [add_mul] at hm
    linarith only [he, hm]
  refine
    ⟨fun h ↦ hs _ (1 / 12500000) _ (by norm_num only) k186_phase_rational_margins.1 ?_, fun h ↦
      hs _ (1 / 62500) _ (by norm_num only) k186_phase_rational_margins.2 ?_⟩
  · convert h using 1
    ring
  · convert h using 1
    ring

/-- At the far-range input logarithm, rescaling by one trillion improves
the uniform logarithm-squared bound to the square root divided by 1250. -/
public theorem far_log_sq_le_sqrt {L : ℝ} (hL : 2 * 10 ^ 12 ≤ L) :
    Real.log L ^ 2 ≤ Real.sqrt L / 1250 := by
  let Y := L / 10 ^ 12
  have hL₀ : 0 < L := by linarith only [hL]
  have hY : 1 ≤ Y := (le_div_iff₀ (by norm_num only)).mpr (by linarith only [hL])
  have hY₀ := zero_lt_one.trans_le hY
  have hroot : 1 ≤ Real.sqrt (Real.sqrt Y) := by
    have h₁ := Real.sqrt_le_sqrt hY
    rw [Real.sqrt_one] at h₁
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt h₁
  have hlog := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hY₀))
  rw [Real.log_sqrt (Real.sqrt_nonneg Y), Real.log_sqrt hY₀.le] at hlog
  have h28 : Real.log (10 ^ 12 : ℝ) ≤ 28 := by
    apply (Real.log_le_iff_le_exp (by norm_num only)).mpr
    have he : Real.exp 28 = Real.exp 1 ^ 28 := by
      simpa only [Nat.cast_ofNat, mul_one] using Real.exp_natCast_mul 28 1
    rw [he]
    exact
      (by norm_num only : (10 : ℝ) ^ 12 ≤ (27 / 10) ^ 28).trans
        (pow_le_pow_left₀ (by norm_num only)
          ((by norm_num only : (27 / 10 : ℝ) ≤ 2.7182818283).trans Real.exp_one_gt_d9.le) 28)
  have hsplit : Real.log Y = Real.log L - Real.log (10 ^ 12 : ℝ) :=
    Real.log_div hL₀.ne' (by norm_num only)
  have hupper : Real.log L ≤ 28 * Real.sqrt (Real.sqrt Y) := by
    linarith only [hlog, hsplit, h28, hroot]
  have hs := pow_le_pow_left₀ (Real.log_nonneg (by linarith only [hL])) hupper 2
  rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg Y)] at hs
  have hy : Real.sqrt Y = Real.sqrt L / 1000000 := by
    dsimp only [Y]
    rw [Real.sqrt_div hL₀.le, show (10 ^ 12 : ℝ) = (1000000 : ℝ) ^ 2 by norm_num only,
      Real.sqrt_sq (by norm_num only)]
  rw [hy] at hs
  linarith only [hs, Real.sqrt_nonneg L]

/-- The sharper logarithm estimate gives smaller starting constants for
the two phase targets, using the same rational slope gaps. -/
public theorem k186_phase_far_comparisons {C L : ℝ} (hC : 0 ≤ C) (hL : 2 * 10 ^ 12 ≤ L) :
    ((10000 * C) ^ 2 ≤ L →
        (3 / 8 - 1 / 23000) * L + C * Real.log L ^ 2 < (0.7216056623106 * Real.sqrt 0.269999) * L) ∧
      ((50 * C) ^ 2 ≤ L →
        (3 / 8 - 1 / 70) * L + C * Real.log L ^ 2 < (0.7216056623106 * Real.sqrt 0.2499) * L) := by
  have hL₀ : 0 < L := by linarith only [hL]
  have hs {B A D S : ℝ} (hS : 0 ≤ S) (hA : 0 < A) (hAS : 1 / 1250 ≤ A * S) (hgap : B + A < D)
    (hstart : (S * C) ^ 2 ≤ L) : B * L + C * Real.log L ^ 2 < D * L := by
    have hroot :=
      (sq_le_sq₀ (mul_nonneg hS hC) (Real.sqrt_nonneg L)).mp
        (hstart.trans_eq (Real.sq_sqrt hL₀.le).symm)
    have h₁ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hroot hA.le) (Real.sqrt_nonneg L)
    have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAS hC) (Real.sqrt_nonneg L)
    have h₃ := mul_le_mul_of_nonneg_left (far_log_sq_le_sqrt hL) hC
    have h₄ := mul_lt_mul_of_pos_right hgap hL₀
    rw [add_mul] at h₄
    nlinarith only [h₁, h₂, h₃, h₄, congrArg (A * ·) (Real.sq_sqrt hL₀.le)]
  exact
    ⟨hs (by norm_num only) (by norm_num only) (by norm_num only) k186_phase_rational_margins.1,
      hs (by norm_num only) (by norm_num only) (by norm_num only) k186_phase_rational_margins.2⟩

/-- The transverse component of a complex zero term controls its phase surplus.
The quotient is zero at a vanishing term. -/
public theorem im_energy_le_surplus (z : ℂ) : z.im ^ 2 / (2 * ‖z‖) ≤ ‖z‖ + z.re := by
  by_cases hz : z = 0
  · simp only [hz, norm_zero, mul_zero, div_zero, Complex.zero_re, add_zero, le_refl]
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [div_le_iff₀ (mul_pos (by norm_num only : (0 : ℝ) < 2) hn), ← Complex.sq_norm_sub_sq_re]
  nlinarith only [sq_nonneg (‖z‖ + z.re)]

/-- For absolutely summable complex terms, the sum of their normalized squared
imaginary parts gives a lower bound for the total phase surplus. -/
public theorem phase_surplus_ge_im_energy {ι : Type*} (z : ι → ℂ) (hz : Summable (fun i ↦ ‖z i‖)) :
    (∑' i, (z i).im ^ 2 / (2 * ‖z i‖)) ≤ ∑' i, (‖z i‖ + (z i).re) := by
  have hre : Summable (fun i ↦ (z i).re) :=
    Summable.of_norm
      (hz.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun i ↦ (Real.norm_eq_abs (z i).re).trans_le (Complex.abs_re_le_norm (z i))))
  have hs := hz.add hre
  exact
    Summable.tsum_le_tsum (fun i ↦ im_energy_le_surplus (z i))
      (hs.of_nonneg_of_le
        (fun i ↦ div_nonneg (sq_nonneg _) (mul_nonneg zero_le_two (norm_nonneg _)))
        (fun i ↦ im_energy_le_surplus (z i)))
      hs

/-- The normalized square doubles the phase and retains the absolute mass. -/
public noncomputable def phaseDouble (z : ℂ) : ℂ :=
  (↑(‖z‖⁻¹) : ℂ) * z ^ 2

/-- The doubled phase retains the norm, including when the input is zero. -/
public theorem norm_phaseDouble (z : ℂ) : ‖phaseDouble z‖ = ‖z‖ := by
  by_cases hz : ‖z‖ = 0
  · simp only [phaseDouble, hz, inv_zero, Complex.ofReal_zero, zero_mul, norm_zero]
  rw [phaseDouble, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg z)), norm_pow, pow_two, ← mul_assoc,
    inv_mul_cancel₀ hz, one_mul]

/-- The imaginary energy equals one quarter of the difference between the
absolute mass and the real part of the doubled-phase term. -/
public theorem im_energy_eq_phaseDouble (z : ℂ) :
    z.im ^ 2 / (2 * ‖z‖) = (‖z‖ - (phaseDouble z).re) / 4 := by
  by_cases hz : z = 0
  · simp only [hz, phaseDouble, norm_zero, inv_zero, Complex.ofReal_zero, zero_mul, Complex.zero_re,
      sub_zero, div_zero, zero_div, mul_zero]
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  simp only [phaseDouble, pow_two z, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]
  rw [← sq z.re, ← sq z.im]
  rw [div_eq_div_iff (mul_ne_zero two_ne_zero hn) (by norm_num only), mul_comm 2, ← mul_assoc,
    sub_mul, mul_assoc ‖z‖⁻¹, mul_comm (_ - _) ‖z‖, inv_mul_cancel_left₀ hn]
  nlinarith only [Complex.sq_norm_sub_sq_re z]

/-- Summing the doubled-phase identity separates the absolute mass from the
oscillating term, with both series absolutely convergent. -/
public theorem tsum_im_energy_eq_phaseDouble {ι : Type*} (z : ι → ℂ)
    (hz : Summable (fun i ↦ ‖z i‖)) :
    (∑' i, (z i).im ^ 2 / (2 * ‖z i‖)) = ((∑' i, ‖z i‖) - (∑' i, phaseDouble (z i)).re) / 4 := by
  have hd : Summable (fun i ↦ phaseDouble (z i)) :=
    Summable.of_norm (by simpa only [norm_phaseDouble] using hz)
  have hr : Summable (fun i ↦ (phaseDouble (z i)).re) := Complex.reCLM.summable hd
  simp only [im_energy_eq_phaseDouble, tsum_div_const]
  rw [hz.tsum_sub hr, Complex.re_tsum hd]

/-- Bound the signed zero sum by a tangent estimate using the total absolute mass
and the real part of the doubled-phase sum. The positive parameter can be chosen
using the ratio between the second harmonic and the total mass. -/
public theorem signed_zero_sum_le_harmonic {ι : Type*} (z : ι → ℂ) (hz : Summable (fun i ↦ ‖z i‖))
    {a : ℝ} (ha : 0 < a) :
    -(∑' i, (z i).re) ≤
      ((2 * a ^ 2 + 1) * (∑' i, ‖z i‖) + (∑' i, phaseDouble (z i)).re) / (4 * a) := by
  have hd : Summable (fun i ↦ phaseDouble (z i)) :=
    Summable.of_norm (by simpa only [norm_phaseDouble] using hz)
  have hre := Complex.reCLM.summable (Summable.of_norm hz)
  have hde : Summable (fun i ↦ (phaseDouble (z i)).re) := Complex.reCLM.summable hd
  have hp (w : ℂ) : -w.re ≤ ((2 * a ^ 2 + 1) * ‖w‖ + (phaseDouble w).re) / (4 * a) := by
    by_cases hw : w = 0
    · simp only [hw, Complex.zero_re, neg_zero, norm_zero, phaseDouble,
        zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, zero_div, le_refl]
    have hn := norm_pos_iff.mpr hw
    have hi := im_energy_eq_phaseDouble w
    rw [div_eq_iff (mul_ne_zero two_ne_zero hn.ne')] at hi
    apply (le_div_iff₀ (mul_pos (by norm_num only) ha)).2
    apply (le_of_mul_le_mul_right _ hn)
    nlinarith only [hi, Complex.sq_norm_sub_sq_re w, sq_nonneg (w.re + a * ‖w‖)]
  have h :=
    Summable.tsum_le_tsum (fun i ↦ hp (z i)) hre.neg
      (((hz.mul_left (2 * a ^ 2 + 1)).add hde).div_const (4 * a))
  rw [Complex.re_tsum hd, ← tsum_mul_left, ← (hz.mul_left (2 * a ^ 2 + 1)).tsum_add hde]
  simpa only [tsum_neg, tsum_div_const] using h

/-- Independent upper bounds for the absolute mass and second harmonic
can be substituted into the tangent estimate for the signed zero sum. -/
public theorem signed_zero_sum_le_harmonic_bounds {ι : Type*} (z : ι → ℂ)
    (hz : Summable (fun i ↦ ‖z i‖)) {a M D : ℝ} (ha : 0 < a) (hM : (∑' i, ‖z i‖) ≤ M)
    (hD : (∑' i, phaseDouble (z i)).re ≤ D) :
    -(∑' i, (z i).re) ≤ ((2 * a ^ 2 + 1) * M + D) / (4 * a) :=
  (signed_zero_sum_le_harmonic z hz ha).trans
    (div_le_div_of_nonneg_right
      (add_le_add
        (mul_le_mul_of_nonneg_left hM
          (add_nonneg (mul_nonneg zero_le_two (sq_nonneg a)) zero_le_one))
        hD)
      (mul_nonneg (by norm_num only) ha.le))

/-- The normalized square of a product is the product of its normalized squares. -/
public theorem phaseDouble_mul (z w : ℂ) : phaseDouble (z * w) = phaseDouble z * phaseDouble w := by
  simp only [phaseDouble, norm_mul, mul_inv_rev, Complex.ofReal_mul, mul_pow]
  ac_rfl

/-- A nonnegative real factor is unchanged by phase doubling. -/
public theorem phaseDouble_ofReal {r : ℝ} (hr : 0 ≤ r) : phaseDouble (r : ℂ) = (r : ℂ) := by
  by_cases h : r = 0
  · simp only [phaseDouble, h, Complex.ofReal_zero, norm_zero, inv_zero, zero_mul]
  simp only [phaseDouble, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr, Complex.ofReal_inv,
    pow_two, ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr h), one_mul]

/-- A nonnegative multiplicity times the square-kernel margin, divided by four
times an amplitude cap, is bounded by the phase surplus of the weighted term. -/
public theorem square_margin_le_surplus {m B : ℝ} (hm : 0 ≤ m) (hB : 0 < B) (z : ℂ) (hz : ‖z‖ ≤ B) :
    m * (‖z‖ ^ 2 - (z ^ 2).re) / (4 * B) ≤ ‖(m : ℂ) * z‖ + ((m : ℂ) * z).re := by
  have hre : 0 ≤ ‖z‖ + z.re := by linarith only [(neg_le_abs z.re).trans (Complex.abs_re_le_norm z)]
  have hs : ‖z‖ ^ 2 - (z ^ 2).re ≤ 4 * B * (‖z‖ + z.re) := by
    simp only [pow_two z, Complex.mul_re]
    rw [← sq z.re, ← sq z.im, ← Complex.sq_norm_sub_sq_re]
    nlinarith only [sq_nonneg (‖z‖ + z.re), mul_nonneg (sub_nonneg.mpr hz) hre]
  rw [div_le_iff₀ (mul_pos (by norm_num only : (0 : ℝ) < 4) hB)]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hm, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact (mul_le_mul_of_nonneg_left hs hm).trans_eq (by ring)

end PseudoPrime.PrimeTestBounds.MillerRabin
