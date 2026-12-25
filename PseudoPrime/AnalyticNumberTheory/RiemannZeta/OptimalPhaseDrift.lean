/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalKernelMoments
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalWindowPhase
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Loss from translating a selected zero phase -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Translating the cosine by t r changes the mean by at most
2 |t| because the whole shifted histogram lies between -2 and 2. -/
private theorem phase_drift (b t : ℝ) :
    |densityAverage (fun r ↦ Real.cos (b + t * r)) - Real.cos b| ≤ 2 * |t| := by
  let f := fun r ↦ Real.cos (b + t * r)
  have hc : Continuous f :=
    Real.continuous_cos.comp (continuous_const.add (continuous_const.mul continuous_id'))
  have h (r : ℝ) (hr : r ∈ Set.Icc (-0.624783 : ℝ) 1.375217) : |f r - Real.cos b| ≤ 2 * |t| := by
    have hu : |r| ≤ 2 := abs_le.mpr ⟨by linarith only [hr.1], by linarith only [hr.2]⟩
    refine (Real.abs_cos_sub_cos_le (b + t * r) b).trans ?_
    rw [add_sub_cancel_left, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hu (abs_nonneg _)
  have h₁ : densityAverage (fun _ ↦ Real.cos b - 2 * |t|) ≤ densityAverage f := by
    apply
      density_average_mono (fun a d ↦ continuous_const.intervalIntegrable a d)
        (fun a d ↦ hc.intervalIntegrable a d)
    exact fun r hr ↦ by linarith only [(abs_le.mp (h r hr)).1]
  have h₂ : densityAverage f ≤ densityAverage (fun _ ↦ Real.cos b + 2 * |t|) := by
    apply
      density_average_mono (fun a d ↦ hc.intervalIntegrable a d)
        (fun a d ↦ continuous_const.intervalIntegrable a d)
    exact fun r hr ↦ by linarith only [(abs_le.mp (h r hr)).2]
  rw [density_average_const] at h₁ h₂
  change |densityAverage f - Real.cos b| ≤ _
  exact abs_le.mpr ⟨by linarith only [h₁], by linarith only [h₂]⟩

/-- Compare the modulus majorant to 1/y without imposing an upper
bound on H y. Use the quadratic gap below one and positivity above it. -/
theorem kernel_weight_lower {H y : ℝ} (hh : 0 < H) (hy : 0 < y) :
    1 / y - H ≤ kernelWeight H 0 y := by
  rw [kernel_weight_eq hh, sub_zero, div_sub' hy.ne', div_le_div_iff_of_pos_right hy]
  rcases le_total (H * y) 1 with h | h
  · have hp := mul_pos hh hy
    linarith only [(abs_le.mp (kernel_gap_small ⟨hp.le, h⟩)).1, mul_le_mul_of_nonneg_left h hp.le,
      hp]
  · linarith only [h, difference_kernel_nonneg (H * y)]

/-- Each shifted phase changes by at most twice the window width
per copy of the zero. Its reciprocal norm absorbs the frequency. -/
theorem window_phase_drift {H σ : ℝ} (hh : 0 < H) (hs : σ = 1 ∨ σ = -1) (L : ℝ) (ρ : ℂ) :
    |windowPhase L H σ ρ - triangleInstant ρ L| ≤
      (riemannZetaZeroMultiplicity ρ : ℝ) * (2 * H) := by
  rw [window_phase_cos, triangleInstant, div_eq_mul_inv, phase_real, norm_inv, ← mul_sub, ← mul_sub,
    abs_mul, Nat.abs_cast, abs_mul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg ρ))]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine (mul_le_mul_of_nonneg_left (phase_drift _ _) (inv_nonneg.mpr (norm_nonneg ρ))).trans ?_
  have he : |σ| = 1 := by rcases hs with rfl | rfl <;> norm_num only [abs_neg, abs_one]
  rw [abs_mul, abs_mul, he, abs_of_pos hh, one_mul]
  calc
    _ = (‖ρ‖⁻¹ * |ρ.im|) * (2 * H) := by ring
    _ ≤ 2 * H := by
      apply mul_le_of_le_one_left (mul_pos two_pos hh).le
      exact
        (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm ρ)
              (inv_nonneg.mpr (norm_nonneg ρ))).trans
          inv_mul_le_one

/-- Complex conjugation preserves each signed saving. Both the
phase and the denominator are conjugated and multiplicities agree. -/
theorem window_saving_conj (L H σ : ℝ) {ρ : ℂ} (hne : ρ ≠ 1) :
    windowSaving L H σ ((starRingEnd ℂ) ρ) = windowSaving L H σ ρ := by
  have he (v : ℝ) : triangleInstant ((starRingEnd ℂ) ρ) v = triangleInstant ρ v := by
    have h :
      Complex.exp (↑(((starRingEnd ℂ) ρ).im * v) * Complex.I) / (starRingEnd ℂ) ρ =
        (starRingEnd ℂ) (Complex.exp (↑(ρ.im * v) * Complex.I) / ρ) := by
      rw [map_div₀, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
        Complex.conj_im, neg_mul, Complex.ofReal_neg, neg_mul, mul_neg]
    rw [triangleInstant, triangleInstant, multiplicity_conj hne, h, Complex.conj_re]
  simp only [windowSaving, multiplicity_conj hne, Complex.conj_im, abs_neg, windowPhase, he]

/-- Even for multiple zeros one may retain a single copy of the
saving at the center. The translation costs at most 3 H per copy. -/
theorem window_saving_lower (hRH : RiemannHypothesis) {H σ R : ℝ} (hh : 0 < H) (hs : σ = 1 ∨ σ = -1)
    (hr : 0 ≤ R) (L : ℝ) {ρ : ℂ} (hρ : ρ ∈ zerosUpTo R) (hp : 0 < ρ.im) :
    1 / ρ.im + σ * (Complex.exp (↑(ρ.im * L) * Complex.I) / ρ).re - 3 * H ≤
      windowSaving L H σ ρ := by
  have hn := window_saving_nonneg hRH hh hs hr L hρ
  have hne : ρ ≠ 1 := by
    intro he
    rw [he, Complex.one_im] at hp
    exact (lt_irrefl _ hp)
  have hm : (1 : ℝ) ≤ riemannZetaZeroMultiplicity ρ := by
    rw [← Nat.cast_one, Nat.cast_le]
    exact riemannZetaZeroMultiplicity_pos hne ((mem_zerosUpTo hr).mp hρ).1
  have hd := abs_le.mp (window_phase_drift hh hs L ρ)
  have hw :=
    mul_le_mul_of_nonneg_left (kernel_weight_lower hh hp)
      (Nat.cast_nonneg (α := ℝ) (riemannZetaZeroMultiplicity ρ))
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hm)
  refine le_trans ?_ (le_mul_of_one_le_left hn hm)
  rw [windowSaving, abs_of_pos hp]
  rw [triangleInstant] at hd
  rcases hs with rfl | rfl
  · linarith only [hd.1, hw]
  · linarith only [hd.2, hw]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
