/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TrianglePhase
public import PseudoPrime.Analysis.TriangleFourier
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZeroExclusion
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZeroConjugateSum
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleCutoff

/-! # Signed Fourier modes of the triangular explicit formula -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- A single signed critical-line contribution, without multiplicity.
Use at positive or negative ordinate to express the real zero sum. -/
@[expose]
noncomputable def triangleMode (L b g : ℝ) : ℝ :=
  (Analysis.triangleTransform (b * g) *
      (Complex.exp (((g * L : ℝ) : ℂ) * Complex.I) / (((1 / 2 : ℝ) : ℂ) + (g : ℂ) * Complex.I))).re

/-- The density times one critical-line phase factors into a Fourier
integrand times the constant central phase. -/
private theorem mode_factor (L b g v : ℝ) :
    2 * (1 - (v : ℂ)) * Complex.exp (v * (((b * g : ℝ) : ℂ) * Complex.I)) *
        (Complex.exp (((g * L : ℝ) : ℂ) * Complex.I) / (((1 / 2 : ℝ) : ℂ) + (g : ℂ) * Complex.I)) =
      (↑(2 * (1 - v) : ℝ) : ℂ) *
        (Complex.exp (((g * (L + b * v) : ℝ) : ℂ) * Complex.I) /
          (((1 / 2 : ℝ) : ℂ) + (g : ℂ) * Complex.I)) := by
  rw [mul_div_assoc', ← mul_assoc, mul_assoc (2 * (1 - (v : ℂ))), ← Complex.exp_add]
  simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_ofNat]
  rw [show (v : ℂ) * (↑b * ↑g) * Complex.I + ↑g * ↑L * Complex.I = ↑g * (↑L + ↑b * ↑v) * Complex.I
      by ring]
  ring

/-- The selected triangular phase is twice the sum of the real Fourier
modes. Exchange a finite sum and a continuous integral. -/
theorem triangle_phase_eq {n : ℕ} (g : Fin n → ℝ) (L b : ℝ) :
    trianglePhaseAverage g L b = 2 * ∑ i, triangleMode L b (g i) := by
  let p (i : Fin n) :=
    Complex.exp (((g i * L : ℝ) : ℂ) * Complex.I) / (((1 / 2 : ℝ) : ℂ) + (g i : ℂ) * Complex.I)
  let f (i : Fin n) (v : ℝ) :=
    2 * (1 - (v : ℂ)) * Complex.exp (v * (((b * g i : ℝ) : ℂ) * Complex.I)) * p i
  have hc (i : Fin n) : Continuous (f i) :=
    (Analysis.triangle_transform_continuous (b * g i)).mul continuous_const
  have he (v : ℝ) : 2 * (1 - v) * zeroHeadPhase g (L + b * v) = 2 * ∑ i, Complex.reCLM (f i v) := by
    simp only [f, p, mode_factor, Complex.reCLM_apply, Complex.re_ofReal_mul, zeroHeadPhase,
      Complex.re_sum, ← Finset.mul_sum]
    ring
  unfold trianglePhaseAverage
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (f := fun i x ↦ Complex.reCLM (f i x))
      (fun i _ ↦ (Complex.reCLM.continuous.comp (hc i)).intervalIntegrable _ _)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.reCLM.intervalIntegral_comp_comm ((hc i).intervalIntegrable _ _)]
  dsimp only [f]
  rw [intervalIntegral.integral_mul_const]
  rfl

/-- The modulus of the transform bounds the absolute real mode,
with the denominator relaxed from the norm of the zero to its height. -/
theorem triangle_mode_abs (L b : ℝ) {g : ℝ} (hg : 0 < |g|) :
    |triangleMode L b g| ≤ Analysis.triangleModulus (|b| * |g|) / |g| := by
  unfold triangleMode
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul, Analysis.triangle_transform_norm, abs_mul, norm_div, Complex.norm_exp_ofReal_mul_I,
    ← mul_div_assoc, mul_one]
  have h := Complex.abs_im_le_norm (((1 / 2 : ℝ) : ℂ) + (g : ℂ) * Complex.I)
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, Complex.I_re,
    Complex.ofReal_re, zero_add, mul_one, mul_zero, add_zero] at h
  apply div_le_div_of_nonneg_left _ hg h
  rw [← abs_mul, ← Analysis.triangle_transform_norm]
  exact norm_nonneg _

/-- The real part of the normalized averaged zero contribution. The
absolute ordinate pairs the two equal real parts of conjugate zeros. -/
@[expose]
noncomputable def triangleSigned (L b : ℝ) (ρ : ℂ) : ℝ :=
  if riemannZeta ρ = 0 ∧ 0 ≤ ρ.re then riemannZetaZeroMultiplicity ρ * triangleMode L b |ρ.im|
  else 0

/-- Absolute domination of every signed mode by the cutoff weight
gives convergence without a separate counting argument. -/
theorem triangle_signed_norm (hRH : RiemannHypothesis) (L b : ℝ) (ρ : ℂ) :
    ‖triangleSigned L b ρ‖ ≤ triangleZeroWeight |b| ρ := by
  unfold triangleSigned triangleZeroWeight
  split
  next hz =>
    have hp := (mul_pos two_pos Real.pi_pos).trans (zero_height_gt_two_pi hRH hz.1 hz.2)
    have he := triangle_mode_abs L b (abs_pos.mpr hp.ne')
    rw [abs_abs] at he
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans_eq (by ring)
  · rw [norm_zero]

/-- The real signed series converges by absolute comparison. -/
theorem triangle_signed_summable (hRH : RiemannHypothesis) (L b : ℝ)
    (hs : Summable (triangleZeroWeight |b|)) : Summable (triangleSigned L b) := by
  exact hs.of_norm_bounded (triangle_signed_norm hRH L b)

/-- In a nonnegative sum of conjugate-invariant weights, distinct
positive critical-line ordinates contribute at least twice their own sum.
Truncate high enough to contain the chosen finite set and use positivity. -/
private theorem selected_sum_le (hRH : RiemannHypothesis) {n : ℕ} {g : Fin n → ℝ}
    (hm : StrictMono g) (hp : ∀ i, 0 < g i)
    (hz : ∀ i, riemannZeta (((1 / 2 : ℝ) : ℂ) + (g i : ℂ) * Complex.I) = 0) {f : ℂ → ℝ}
    (hf : Summable f) (hn : ∀ ρ, 0 ≤ f ρ)
    (hc : ∀ ρ, riemannZeta ρ = 0 → 0 ≤ ρ.re → f ((starRingEnd ℂ) ρ) = f ρ) :
    2 * ∑ i, f (((1 / 2 : ℝ) : ℂ) + (g i : ℂ) * Complex.I) ≤ ∑' ρ, f ρ := by
  classical
  let z := fun i ↦ ((1 / 2 : ℝ) : ℂ) + (g i : ℂ) * Complex.I
  let T := ∑ i, g i
  have hT : 0 ≤ T := Finset.sum_nonneg (fun i _ ↦ (hp i).le)
  have hi (i : Fin n) : (z i).im = g i := by
    simp only [z, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, Complex.I_re,
      Complex.ofReal_re, zero_add, mul_one, mul_zero, add_zero]
  have hinj : Function.Injective z := by
    intro i j h
    exact hm.injective ((hi i).symm.trans ((congrArg Complex.im h).trans (hi j)))
  have hu : Finset.univ.image z ⊆ (zerosUpTo T).filter (fun ρ ↦ 0 < ρ.im) := by
    intro ρ hρ
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hρ
    rw [Finset.mem_filter, mem_zerosUpTo hT, hi, abs_of_pos (hp i)]
    refine ⟨⟨hz i, ?_, Finset.single_le_sum (fun j _ ↦ (hp j).le) (Finset.mem_univ i)⟩, hp i⟩
    simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
    norm_num only
  apply le_trans _ (hf.sum_le_tsum (zerosUpTo T) fun ρ _ ↦ hn ρ)
  rw [zero_sum_eq_two_positive hRH hT f
      (fun ρ hρ ↦ hc ρ ((mem_zerosUpTo hT).mp hρ).1 ((mem_zerosUpTo hT).mp hρ).2.1)]
  have hs := Finset.sum_le_sum_of_subset_of_nonneg hu (fun ρ _ _ ↦ hn ρ)
  rw [Finset.sum_image hinj.injOn] at hs
  exact mul_le_mul_of_nonneg_left hs two_pos.le

/-- Each selected zero occurs with multiplicity at least one. Its
nonnegative difference between absolute and signed bounds can therefore
be deducted once even if its multiplicity is unknown. -/
private theorem mode_saving (L b : ℝ) {s g : ℝ} (hs : |s| = 1) (hg : 0 < g)
    (hz : riemannZeta (((1 / 2 : ℝ) : ℂ) + (g : ℂ) * Complex.I) = 0) :
    let z := ((1 / 2 : ℝ) : ℂ) + (g : ℂ) * Complex.I
    Analysis.triangleModulus (|b| * g) / g - s * triangleMode L b g ≤
      triangleZeroWeight |b| z - s * triangleSigned L b z := by
  intro z
  have hi : z.im = g := by
    simp only [z, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, Complex.I_re,
      Complex.ofReal_re, zero_add, mul_one, mul_zero, add_zero]
  have hr : 0 ≤ z.re := by
    simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
    norm_num only
  have hne : z ≠ 1 := fun h ↦ hg.ne' (hi.symm.trans ((congrArg Complex.im h).trans Complex.one_im))
  have hm : (1 : ℝ) ≤ riemannZetaZeroMultiplicity z := by
    exact_mod_cast Nat.succ_le_of_lt (riemannZetaZeroMultiplicity_pos hne hz)
  have he := triangle_mode_abs L b (abs_pos.mpr hg.ne')
  rw [abs_of_pos hg] at he
  have hn := le_abs_self (s * triangleMode L b g)
  rw [abs_mul, hs, one_mul] at hn
  rw [triangleZeroWeight, triangleSigned, ite_eq_left ⟨hz, hr⟩, ite_eq_left ⟨hz, hr⟩, hi,
    abs_of_pos hg]
  exact (le_mul_of_one_le_left (sub_nonneg.mpr (hn.trans he)) hm).trans_eq (by ring)

/-- Bound either sign of the entire sum by subtracting the savings
of the selected conjugate pairs from the absolute majorant. -/
private theorem signed_side (hRH : RiemannHypothesis) {n : ℕ} {g : Fin n → ℝ} (hm : StrictMono g)
    (hp : ∀ i, 0 < g i) (hz : ∀ i, riemannZeta (((1 / 2 : ℝ) : ℂ) + (g i : ℂ) * Complex.I) = 0)
    (L b : ℝ) (hw : Summable (triangleZeroWeight |b|)) {s : ℝ} (hs : |s| = 1) :
    s * (∑' ρ, triangleSigned L b ρ) ≤
      (∑' ρ, triangleZeroWeight |b| ρ) - triangleMass g |b| + |trianglePhaseAverage g L b| := by
  let f := fun ρ ↦ triangleZeroWeight |b| ρ - s * triangleSigned L b ρ
  have ht := (triangle_signed_summable hRH L b hw).mul_left s
  have hf : Summable f := hw.sub ht
  have hn (ρ : ℂ) : 0 ≤ f ρ := by
    apply sub_nonneg.mpr
    apply (le_abs_self _).trans
    rw [abs_mul, hs, one_mul, ← Real.norm_eq_abs]
    exact triangle_signed_norm hRH L b ρ
  have hc (ρ : ℂ) (h : riemannZeta ρ = 0) (hr : 0 ≤ ρ.re) : f ((starRingEnd ℂ) ρ) = f ρ := by
    have hne : ρ ≠ 1 := by
      have hi := (mul_pos two_pos Real.pi_pos).trans (zero_height_gt_two_pi hRH h hr)
      intro he
      rw [he, Complex.one_im, abs_zero] at hi
      exact (lt_irrefl _ hi)
    simp only [f, triangleZeroWeight, triangleSigned, riemannZeta_conj, h, map_zero,
      Complex.conj_re, Complex.conj_im, abs_neg, multiplicity_conj hne]
  have h := selected_sum_le hRH hm hp hz hf hn hc
  have hsub :=
    (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ mode_saving L b hs (hp i) (hz i)))
          two_pos.le).trans
      h
  dsimp only [f] at hsub
  rw [hw.tsum_sub ht, tsum_mul_left, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsub
  have he := le_abs_self (s * trianglePhaseAverage g L b)
  rw [abs_mul, hs, one_mul] at he
  rw [triangle_phase_eq] at he ⊢
  unfold triangleMass
  simp_rw [mul_div_assoc, ← Finset.mul_sum]
  linarith only [hsub, he]

/-- Under RH, one can retain any distinct positive critical-line
ordinates in the signed phase and charge only the remaining absolute
mass. The argument works for both orientations of the average. -/
theorem triangle_signed_le (hRH : RiemannHypothesis) {n : ℕ} {g : Fin n → ℝ} (hm : StrictMono g)
    (hp : ∀ i, 0 < g i) (hz : ∀ i, riemannZeta (((1 / 2 : ℝ) : ℂ) + (g i : ℂ) * Complex.I) = 0)
    (L b : ℝ) (hw : Summable (triangleZeroWeight |b|)) :
    |∑' ρ, triangleSigned L b ρ| ≤
      (∑' ρ, triangleZeroWeight |b| ρ) - triangleMass g |b| + |trianglePhaseAverage g L b| := by
  have h (s : ℝ) := signed_side hRH hm hp hz L b hw (s := s)
  exact
    abs_le.mpr
      ⟨by linarith only [h (s := -1) (by rw [abs_neg, abs_one])], by
        simpa only [one_mul] using h 1 abs_one⟩

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
