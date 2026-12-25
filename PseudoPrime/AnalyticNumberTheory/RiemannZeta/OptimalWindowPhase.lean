/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalKernelLimit
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleDerivative

/-! # Histogram averages of individual zero phases -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Express the real part of a rotated complex coefficient as
a cosine with the coefficient's own argument added to the phase. -/
private theorem phase_real (z : ℂ) (v : ℝ) :
    (Complex.exp (↑v * Complex.I) * z).re = ‖z‖ * Real.cos (z.arg + v) := by
  have h : Complex.exp (↑v * Complex.I) * z = ↑‖z‖ * Complex.exp (↑(z.arg + v) * Complex.I) := by
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, ← mul_assoc, Complex.norm_mul_exp_arg_mul_I,
      mul_comm]
  rw [h, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.exp_ofReal_mul_I_re]

/-- The signed logarithmic shift leaves the amplitude unchanged.
Only the absolute frequency H |γ| enters the difference kernel. -/
private theorem phase_kernel_eq {σ : ℝ} (hs : σ = 1 ∨ σ = -1) (H y : ℝ) :
    differenceKernel (y * (σ * H)) = differenceKernel (H * |y|) := by
  have he : differenceKernel (y * H) = differenceKernel (H * |y|) := by
    rcases le_total 0 y with h | h
    · rw [abs_of_nonneg h, mul_comm]
    · rw [abs_of_nonpos h, mul_neg, difference_kernel_neg, mul_comm]
  rcases hs with h | h
  · rw [h, one_mul, he]
  · rw [h, neg_one_mul, mul_neg, difference_kernel_neg, he]

/-- The real zero phase averaged with the shifted density.
Multiplicity is already included by triangleInstant. -/
@[expose]
noncomputable def windowPhase (L H σ : ℝ) (ρ : ℂ) : ℝ :=
  densityAverage fun r ↦ triangleInstant ρ (L + σ * H * r)

/-- A single averaged phase is a real cosine mean multiplied by
its multiplicity and reciprocal norm. No zero hypothesis is needed. -/
theorem window_phase_cos (L H σ : ℝ) (ρ : ℂ) :
    windowPhase L H σ ρ =
      (riemannZetaZeroMultiplicity ρ : ℝ) *
        (‖ρ‖⁻¹ *
          densityAverage (fun r ↦ Real.cos ((ρ⁻¹).arg + ρ.im * L + ρ.im * (σ * H) * r))) := by
  have he (r : ℝ) :
    (ρ⁻¹).arg + ρ.im * (L + σ * H * r) = (ρ⁻¹).arg + ρ.im * L + ρ.im * (σ * H) * r := by ring
  simp only [windowPhase, triangleInstant, div_eq_mul_inv, phase_real, norm_inv, he,
    density_average_mul]

/-- Use the cosine projection bound and |γ| ≤ ‖ρ‖ to majorize one
phase by exactly its contribution to the finite spectral sum. -/
theorem window_phase_le {H σ : ℝ} (hh : 0 < H) (hs : σ = 1 ∨ σ = -1) (L : ℝ) {ρ : ℂ}
    (hp : 0 < |ρ.im|) :
    |windowPhase L H σ ρ| ≤ (riemannZetaZeroMultiplicity ρ : ℝ) * kernelWeight H 0 |ρ.im| := by
  rw [window_phase_cos, abs_mul, Nat.abs_cast, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg ρ)), kernel_weight_eq hh, sub_zero, div_eq_mul_inv,
    mul_comm (differenceKernel _)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine
    mul_le_mul (inv_anti₀ hp (Complex.abs_im_le_norm _)) ?_ (abs_nonneg _) (inv_nonneg.mpr hp.le)
  exact (density_cos_le _ _).trans_eq (phase_kernel_eq hs H ρ.im)

/-- Integrate a finite ledger of continuous functions term by term.
The sum is finite before either window integral is evaluated. -/
theorem density_average_sum {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ) (hf : ∀ i, Continuous (f i)) :
    densityAverage (fun r ↦ ∑ i ∈ s, f i r) = ∑ i ∈ s, densityAverage (f i) := by
  classical
    induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, density_average_const]
  | @insert i s hi ih =>
    have hc := continuous_finsetSum (f := f) s (fun j _ ↦ hf j)
    simp only [Finset.sum_insert hi]
    rw [density_average_add (fun a b ↦ (hf i).intervalIntegrable a b)
        (fun a b ↦ hc.intervalIntegrable a b),
      ih]

/-- The signed zero term in the explicit formula is the sum of
the signed window phases, including both conjugate ordinates. -/
theorem window_phase_sum (L H σ R : ℝ) :
    densityAverage (fun r ↦ -σ * ∑ ρ ∈ zerosUpTo R, triangleInstant ρ (L + σ * H * r)) =
      -σ * ∑ ρ ∈ zerosUpTo R, windowPhase L H σ ρ := by
  rw [density_average_mul]
  have hc : Continuous fun r ↦ L + σ * H * r :=
    continuous_const.add (continuous_const.mul continuous_id')
  exact
    congrArg (fun x ↦ -σ * x)
      (density_average_sum (zerosUpTo R) (fun ρ r ↦ triangleInstant ρ (L + σ * H * r))
        (fun ρ ↦ (triangle_instant_continuous ρ).comp hc))

/-- The saving for one ordinate is the difference between its
absolute majorant and its signed contribution to the explicit formula. -/
@[expose]
noncomputable def windowSaving (L H σ : ℝ) (ρ : ℂ) : ℝ :=
  (riemannZetaZeroMultiplicity ρ : ℝ) * kernelWeight H 0 |ρ.im| + σ * windowPhase L H σ ρ

/-- Each ordinate contributes a nonnegative saving under RH,
so any selected subset gives a valid lower bound for the total. -/
theorem window_saving_nonneg (hRH : RiemannHypothesis) {H σ R : ℝ} (hh : 0 < H)
    (hs : σ = 1 ∨ σ = -1) (hr : 0 ≤ R) (L : ℝ) {ρ : ℂ} (hρ : ρ ∈ zerosUpTo R) :
    0 ≤ windowSaving L H σ ρ := by
  obtain ⟨hz, hr', _⟩ := (mem_zerosUpTo hr).mp hρ
  have hp := (mul_pos two_pos Real.pi_pos).trans (zero_height_gt_two_pi hRH hz hr')
  have h := abs_le.mp (window_phase_le hh hs L hp)
  unfold windowSaving
  rcases hs with rfl | rfl
  · linarith only [h.1]
  · linarith only [h.2]

/-- Retain a selected set of phases and use the amplitude bound for
all remaining zeros. The resulting saving can be estimated on a grid. -/
theorem window_selected_le (hRH : RiemannHypothesis) {H σ R : ℝ} (hh : 0 < H) (hs : σ = 1 ∨ σ = -1)
    (hr : 0 ≤ R) (L : ℝ) {s : Finset ℂ} (hsub : s ⊆ zerosUpTo R) :
    densityAverage (fun r ↦ -σ * ∑ ρ ∈ zerosUpTo R, triangleInstant ρ (L + σ * H * r)) ≤
      kernelZeroSum H R - ∑ ρ ∈ s, windowSaving L H σ ρ := by
  have h :=
    Finset.sum_le_sum_of_subset_of_nonneg (f := windowSaving L H σ) hsub
      (fun _ hρ _ ↦ window_saving_nonneg hRH hh hs hr L hρ)
  rw [window_phase_sum]
  refine le_trans ?_ (sub_le_sub_left h _)
  simp only [windowSaving, kernelZeroSum, Finset.sum_add_distrib, ← Finset.mul_sum]
  exact le_of_eq (by ring)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
