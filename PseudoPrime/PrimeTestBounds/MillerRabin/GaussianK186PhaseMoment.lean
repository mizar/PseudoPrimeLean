/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianHighMassPole
import all PseudoPrime.PrimeTestBounds.MillerRabin.GaussianHighMassIntegral
import all PseudoPrime.PrimeTestBounds.MillerRabin.GaussianHighMassExact
import all PseudoPrime.PrimeTestBounds.MillerRabin.GaussianHighKernelData
import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianHighAngleMode
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Second height moment of the K186 absolute kernel -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The absolute kernel on the height axis, expressed by its rational mass. -/
private noncomputable def heightMass (K : KernelId) (t : ℝ) : ℝ :=
  (K.massExtension (Complex.I * (t : ℂ))).re

/-- The squared norm of the compact circle polynomial is continuous in its angle. -/
private theorem circle_signal_cont (K : KernelId) :
    Continuous (fun θ : ℝ ↦ ‖K.circlePoly (Complex.exp (2 * (θ : ℂ) * Complex.I))‖ ^ 2) := by
  have hu : Continuous (fun θ : ℝ ↦ 2 * (θ : ℂ) * Complex.I) :=
    (continuous_const.mul Complex.continuous_ofReal).mul continuous_const
  unfold KernelId.circlePoly
  exact
    (continuous_finsetSum _
          (fun i _ ↦ continuous_const.mul ((Complex.continuous_exp.comp hu).pow i))).norm.pow
      2

/-- The cotangent substitution changes the second height moment's angular
weight from sine squared to cosine squared. -/
private theorem second_mass_angle (K : KernelId) :
    MeasureTheory.Integrable (fun t : ℝ ↦ t ^ 2 * heightMass K t) ∧
      (∫ t : ℝ, t ^ 2 * heightMass K t) =
        ∫ θ in Set.Ioo (0 : ℝ) Real.pi,
          (K.normalization : ℝ) * ‖K.circlePoly (Complex.exp (2 * (θ : ℂ) * Complex.I))‖ ^ 2 *
            (Real.cos θ ^ 2 / (K.pole : ℝ)) := by
  let a : ℝ := K.pole
  have ha : 0 < a := (by norm_num only : (0 : ℝ) < 1 / 2).trans (high_gaussian_pole_gt K)
  let g := fun t : ℝ ↦ t ^ 2 * heightMass K t
  have hs (θ : ℝ) (hθ : θ ∈ Set.Ioo 0 Real.pi) : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  let F (θ : ℝ) :=
    (K.normalization : ℝ) * ‖K.circlePoly (Complex.exp (2 * (θ : ℂ) * Complex.I))‖ ^ 2 *
      (Real.cos θ ^ 2 / a)
  have hp (θ : ℝ) (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    |(-a) / Real.sin θ ^ 2| • g (a * Real.cot θ) = F θ := by
    have hsin := (hs θ hθ).ne'
    have hc := high_gaussian_cot_circle ha.ne' hsin
    have hj := high_gaussian_cot_jacobian ha hsin
    simp only [a, Complex.ofReal_ratCast] at hc hj
    rw [smul_eq_mul, neg_div, abs_neg, abs_of_nonneg (div_nonneg ha.le (sq_nonneg _))]
    dsimp only [g, heightMass]
    rw [high_gaussian_mass_extension_line, Complex.ofReal_re]
    have hm := high_gaussian_circle_mass K (a * Real.cot θ)
    dsimp only at hm
    rw [hm, hc]
    calc
      _ =
          ((K.normalization : ℝ) * ‖K.circlePoly (Complex.exp (2 * (θ : ℂ) * Complex.I))‖ ^ 2) *
            ((a * Real.cot θ) ^ 2 *
              (a / Real.sin θ ^ 2 / ‖Complex.I * (↑(a * Real.cot θ) : ℂ) + (K.pole : ℂ)‖ ^ 4)) :=
        by ring
      _ = _ := by
        dsimp only [a, F]
        rw [hj, Real.cot_eq_cos_div_sin]
        rw [mul_pow, div_pow, mul_assoc _ (_ / _), div_mul_div_cancel₀ (pow_ne_zero 2 hsin),
          pow_succ _ 2, ← mul_div_assoc ((K.pole : ℝ) ^ 2),
          mul_div_mul_left _ _ (pow_ne_zero 2 ha.ne')]
  have hd (θ : ℝ) (hθ : θ ∈ Set.Ioo 0 Real.pi) :=
    (high_gaussian_cot_deriv a (hs θ hθ).ne').hasDerivWithinAt (s := Set.Ioo 0 Real.pi)
  have hi :=
    MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hd
      (cot_injOn ha) g
  rw [cot_image_univ ha, MeasureTheory.integrableOn_univ] at hi
  have hf : Continuous F :=
    (continuous_const.mul (circle_signal_cont K)).mul ((Real.continuous_cos.pow 2).div_const a)
  have hfi :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (μ := MeasureTheory.volume) Real.pi_pos.le).mp
      (hf.intervalIntegrable (0 : ℝ) Real.pi)
  refine ⟨hi.mpr (hfi.congr_fun (fun θ hθ ↦ (hp θ hθ).symm) measurableSet_Ioo), ?_⟩
  have h :=
    MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd (cot_injOn ha) g
  rw [cot_image_univ ha, MeasureTheory.setIntegral_univ] at h
  exact h.trans (MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hp)

/-- Without an angular weight, only the diagonal Fourier products contribute. -/
private theorem angle_norm_integral (N : ℕ) (c : ℕ → ℝ) :
    (∫ θ in (0 : ℝ)..Real.pi,
        ‖∑ i ∈ Finset.range (N + 1), (c i : ℂ) * Complex.exp (2 * (i : ℂ) * Complex.I * (θ : ℂ))‖ ^
          2) =
      Real.pi * ∑ i ∈ Finset.range (N + 1), c i ^ 2 := by
  let S := Finset.range (N + 1)
  let f (p : ℕ × ℕ) (θ : ℝ) :=
    (c p.1 : ℂ) * (c p.2 : ℂ) * Complex.exp (2 * (((p.1 : ℤ) - p.2 : ℤ) : ℂ) * Complex.I * (θ : ℂ))
  have he (θ : ℝ) :
    ((‖∑ i ∈ S, (c i : ℂ) * Complex.exp (2 * (i : ℂ) * Complex.I * (θ : ℂ))‖ ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ S ×ˢ S, f p θ := by
    simpa only [f, Complex.conj_ofReal, Int.cast_natCast] using
      high_gaussian_angle_norm_sq S (fun i ↦ (c i : ℂ)) (fun i ↦ (i : ℤ)) θ
  have hi (p : ℕ × ℕ) : Continuous (f p) :=
    continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have h :
    (∫ θ in (0 : ℝ)..Real.pi,
        ((‖∑ i ∈ S, (c i : ℂ) * Complex.exp (2 * (i : ℂ) * Complex.I * (θ : ℂ))‖ ^ 2 : ℝ) : ℂ)) =
      ∑ p ∈ S ×ˢ S,
        (c p.1 : ℂ) * (c p.2 : ℂ) * (if (p.1 : ℤ) - p.2 = 0 then (Real.pi : ℂ) else 0) := by
    simp_rw [he]
    rw [intervalIntegral.integral_finsetSum (fun p _ ↦ (hi p).intervalIntegrable _ _)]
    simp only [f, intervalIntegral.integral_const_mul, high_gaussian_angle_mode]
  rw [intervalIntegral.integral_ofReal] at h
  have h' := congrArg Complex.re h
  simp only [Complex.ofReal_re, Complex.re_sum, Finset.sum_product] at h'
  calc
    _ = _ := h'
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi'
      have hterm (j : ℕ) :
        ((c i : ℂ) * (c j : ℂ) * (if (i : ℤ) - j = 0 then (Real.pi : ℂ) else 0)).re =
          if i = j then Real.pi * c i ^ 2 else 0 := by
        by_cases hij : i = j
        · subst j
          simp only [sub_self, ite_true, ← Complex.ofReal_mul, Complex.ofReal_re]
          ring
        · have hne : (i : ℤ) - j ≠ 0 := sub_ne_zero.mpr (fun heq ↦ hij (Int.ofNat_inj.mp heq))
          simp only [ite_eq_right hne, ite_eq_right hij, mul_zero, Complex.zero_re]
      simp only [hterm, Finset.sum_ite_eq, hi', ite_true]

/-- The cosine-square angular Gram value has positive adjacent coefficient
products, obtained by subtracting the sine-square value from the unweighted one. -/
private theorem cos_gram (K : KernelId) :
    (∫ θ in (0 : ℝ)..Real.pi,
        Real.cos θ ^ 2 * ‖K.circlePoly (Complex.exp (2 * (θ : ℂ) * Complex.I))‖ ^ 2) =
      Real.pi / 2 *
        ((∑ i ∈ Finset.range (K.degree + 1), circleCoeff K i ^ 2) +
          ∑ i ∈ Finset.range K.degree, circleCoeff K i * circleCoeff K (i + 1)) := by
  let F (θ : ℝ) := ‖K.circlePoly (Complex.exp (2 * (θ : ℂ) * Complex.I))‖ ^ 2
  have hc : Continuous F := circle_signal_cont K
  have hsin := high_gaussian_real_angle_gram K.degree (circleCoeff K)
  have hall := angle_norm_integral K.degree (circleCoeff K)
  simp only [← Int.cast_natCast (R := ℂ), ← circle_poly_angle] at hall
  simp only [← circle_poly_angle] at hsin
  calc
    _ = ∫ θ in (0 : ℝ)..Real.pi, F θ - Real.sin θ ^ 2 * F θ := by
      apply intervalIntegral.integral_congr
      intro θ _
      change Real.cos θ ^ 2 * F θ = _
      rw [show Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 by linarith only [Real.sin_sq_add_cos_sq θ],
        sub_mul, one_mul]
    _ = _ := by
      have hi : IntervalIntegrable (fun θ ↦ Real.sin θ ^ 2 * F θ) MeasureTheory.volume 0 Real.pi :=
        ((Real.continuous_sin.pow 2).mul hc).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) hi]
      dsimp only [F]
      rw [hall, hsin]
      ring

/-- The second height moment of the K186 absolute mass is at most `π/6`.
The exact rational factor is computed from the existing compact coefficient row. -/
public theorem k186_mass_second_moment_le :
    (∫ t : ℝ, t ^ 2 * (KernelId.k186.massExtension (Complex.I * (t : ℂ))).re) ≤ Real.pi / 6 := by
  let K := KernelId.k186
  change (∫ t : ℝ, t ^ 2 * heightMass K t) ≤ _
  rw [(second_mass_angle K).2, MeasureTheory.integral_Ioc_eq_integral_Ioo.symm, ←
    intervalIntegral.integral_of_le Real.pi_pos.le]
  have he (θ : ℝ) :
    (K.normalization : ℝ) * ‖K.circlePoly (Complex.exp (2 * (θ : ℂ) * Complex.I))‖ ^ 2 *
        (Real.cos θ ^ 2 / (K.pole : ℝ)) =
      ((K.normalization : ℝ) / K.pole) *
        (Real.cos θ ^ 2 * ‖K.circlePoly (Complex.exp (2 * (θ : ℂ) * Complex.I))‖ ^ 2) := by
    ring
  simp only [he]
  rw [intervalIntegral.integral_const_mul, cos_gram]
  let C (i : ℕ) : ℚ := ((coefficientTicks K)[i]?.getD 0 : ℚ) / ((coefficientTicks K).sum : ℚ)
  let D : ℚ :=
    K.normalization / K.pole / 2 *
      ((∑ i ∈ Finset.range (K.degree + 1), C i ^ 2) + ∑ i ∈ Finset.range K.degree, C i * C (i + 1))
  have hD : D ≤ 1 / 6 := by decide +kernel
  have hcast (i : ℕ) : (C i : ℝ) = circleCoeff K i := by
    simp only [C, circleCoeff, Rat.cast_div, Rat.cast_intCast]
  calc
    _ = Real.pi * (D : ℝ) := by
      simp only [D, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_add, Rat.cast_sum,
        Rat.cast_pow, hcast]
      ring
    _ ≤ _ := by
      have h := (Rat.cast_le (K := ℝ)).mpr hD
      rw [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at h
      exact (mul_le_mul_of_nonneg_left h Real.pi_pos.le).trans_eq (by ring)

/-- The continuous K186 kernel mass above absolute height `A` is at most
`π / (6 A²)` by the certified second moment. This bounds the continuous
mass available to a symmetric relative-phase window away from the origin. -/
public theorem k186_mass_band_integral_le {A : ℝ} (hA : 0 < A) {s : Set ℝ} (hs : MeasurableSet s)
    (hband : ∀ t ∈ s, A ≤ |t|) :
    (∫ t in s, (KernelId.k186.massExtension (Complex.I * (t : ℂ))).re) ≤ Real.pi / (6 * A ^ 2) := by
  let K := KernelId.k186
  have hn (t : ℝ) : 0 ≤ heightMass K t := by
    rw [heightMass, high_gaussian_mass_extension_line, Complex.ofReal_re]
    exact norm_nonneg _
  change (∫ t in s, heightMass K t) ≤ _
  rw [← MeasureTheory.integral_indicator hs]
  have hi := (second_mass_angle K).1.div_const (A ^ 2)
  have h : (∫ t, s.indicator (heightMass K) t) ≤ ∫ t, t ^ 2 * heightMass K t / A ^ 2 := by
    refine MeasureTheory.integral_mono_of_nonneg ?_ hi ?_
    · exact Filter.Eventually.of_forall (Set.indicator_nonneg fun t _ ↦ hn t)
    · apply Filter.Eventually.of_forall
      intro t
      by_cases ht : t ∈ s
      · rw [Set.indicator_of_mem ht]
        apply (le_div_iff₀ (sq_pos_of_pos hA)).mpr
        have ht₂ := pow_le_pow_left₀ hA.le (hband t ht) 2
        rw [sq_abs] at ht₂
        rw [mul_comm (heightMass K t)]
        exact mul_le_mul_of_nonneg_right ht₂ (hn t)
      · rw [Set.indicator_of_notMem ht]
        exact div_nonneg (mul_nonneg (sq_nonneg _) (hn t)) (sq_nonneg _)
  rw [MeasureTheory.integral_div] at h
  exact
    h.trans
      ((div_le_div_of_nonneg_right k186_mass_second_moment_le (sq_nonneg A)).trans_eq (by ring))

/-- The loss in the average of two unit phases separated by angle `2 * x`
is bounded by the quadratic Taylor estimate, uniformly in the angle. -/
private theorem phase_loss_le (x : ℝ) : 1 - |Real.cos x| ≤ x ^ 2 / 2 := by
  have hs := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := x / 2)) 2
  rw [sq_abs, sq_abs] at hs
  have hc := Real.cos_two_mul (x / 2)
  rw [show 2 * (x / 2) = x by ring] at hc
  nlinarith only [hc, hs, Real.sin_sq_add_cos_sq (x / 2), le_abs_self (Real.cos x)]

/-- Integrating the optimal pointwise two-phase loss against the K186
absolute kernel bounds the full-height credit by `π * a² / 48` for
phase difference `a * t` at height `t`. -/
public theorem k186_full_phase_integral_le (a : ℝ) :
    (∫ t : ℝ,
        (1 - |Real.cos (a * t / 2)|) * (KernelId.k186.massExtension (Complex.I * (t : ℂ))).re) ≤
      Real.pi * a ^ 2 / 48 := by
  let K := KernelId.k186
  have hn (t : ℝ) : 0 ≤ heightMass K t := by
    rw [heightMass, high_gaussian_mass_extension_line, Complex.ofReal_re]
    exact norm_nonneg _
  change (∫ t : ℝ, (1 - |Real.cos (a * t / 2)|) * heightMass K t) ≤ _
  have hi := (second_mass_angle K).1.const_mul (a ^ 2 / 8)
  have h :
    (∫ t : ℝ, (1 - |Real.cos (a * t / 2)|) * heightMass K t) ≤
      ∫ t : ℝ, (a ^ 2 / 8) * (t ^ 2 * heightMass K t) := by
    refine
      MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall ?_) hi
        (Filter.Eventually.of_forall ?_)
    · exact fun t ↦ mul_nonneg (sub_nonneg.mpr (Real.abs_cos_le_one _)) (hn t)
    · intro t
      change (1 - |Real.cos (a * t / 2)|) * heightMass K t ≤ a ^ 2 / 8 * (t ^ 2 * heightMass K t)
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (hn t)
      exact (phase_loss_le (a * t / 2)).trans_eq (by ring)
  rw [MeasureTheory.integral_const_mul] at h
  exact
    h.trans
      ((mul_le_mul_of_nonneg_left k186_mass_second_moment_le
            (div_nonneg (sq_nonneg _) (by norm_num only))).trans_eq
        (by ring))

end PseudoPrime.PrimeTestBounds.MillerRabin
