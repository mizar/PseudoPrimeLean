/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevFourier
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Quantitative convergence of the iterated correlation bounds -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Multiply the norm of a function of real frequency by its distance
from the origin. The integral of this nonnegative function is the absolute
first moment used to estimate the mass outside a central interval. -/
noncomputable def psiWeighted (G : ℝ → ℂ) (t : ℝ) : ℝ :=
  |t| * ‖G t‖

/-- For the input spectrum and a natural index, integrate the weighted
norm of the iterated convolution. This moment bounds the loss incurred
when recovering the mass from a uniform bound. -/
noncomputable def psiMoment (G : ℝ → ℂ) (j : ℕ) : ℝ :=
  ∫ t : ℝ, psiWeighted (psiConvolution G j) t

/-- The weighted norm is nonnegative at every frequency since both
factors are nonnegative. This permits comparison of its integrals. -/
theorem psiWeighted_nonneg (G : ℝ → ℂ) (t : ℝ) : 0 ≤ psiWeighted G t := by
  exact mul_nonneg (abs_nonneg t) (norm_nonneg _)

/-- Every absolute moment of order one defined above is nonnegative
by integration. This allows multiplication of the recurrence by a mass. -/
theorem psiMoment_nonneg (G : ℝ → ℂ) (j : ℕ) : 0 ≤ psiMoment G j := by
  exact MeasureTheory.integral_nonneg (psiWeighted_nonneg _)

/-- At a given displacement the triangle inequality splits its absolute
value into the two distances inside a convolution. Multiply this bound
by the product of the two norms to estimate the weighted integrand. -/
private theorem psi_weight_split (F : ℝ → ℂ) (h t : ℝ) :
    |h| * (‖F t‖ * ‖F (h - t)‖) ≤
      psiWeighted F t * ‖F (h - t)‖ + ‖F t‖ * psiWeighted F (h - t) := by
  have ha : |h| ≤ |t| + |h - t| := by simpa only [add_sub_cancel] using abs_add_le t (h - t)
  refine (mul_le_mul_of_nonneg_right ha (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq ?_
  unfold psiWeighted
  ring

/-- For an integrable function with finite first moment, the weighted
norm of its self-convolution is almost everywhere bounded by two ordinary
convolutions. Use the triangle inequality wherever all three integrals exist. -/
private theorem psi_weight_le_convolution {F : ℝ → ℂ} (hi : MeasureTheory.Integrable F)
    (hw : MeasureTheory.Integrable (psiWeighted F)) :
    ∀ᵐ h : ℝ,
      psiWeighted (psiConvolution F 1) h ≤
        MeasureTheory.convolution (psiWeighted F) (fun t => ‖F t‖) (ContinuousLinearMap.mul ℝ ℝ)
            MeasureTheory.volume h +
          MeasureTheory.convolution (fun t => ‖F t‖) (psiWeighted F) (ContinuousLinearMap.mul ℝ ℝ)
            MeasureTheory.volume h := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  filter_upwards [hi.norm.ae_convolution_exists L hi.norm, hw.ae_convolution_exists L hi.norm,
    hi.norm.ae_convolution_exists L hw] with h h₀ h₁ h₂
  refine (mul_le_mul_of_nonneg_left (psiConvolution_norm_le F 0 h) (abs_nonneg h)).trans ?_
  simp only [MeasureTheory.convolution_def, psiConvolution, ContinuousLinearMap.mul_apply']
  simp only [MeasureTheory.ConvolutionExistsAt, L, ContinuousLinearMap.mul_apply'] at h₀ h₁ h₂
  rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_add h₁ h₂]
  exact MeasureTheory.integral_mono (h₀.const_mul _) (h₁.add h₂) (psi_weight_split F h)

/-- If both the original norm and its first moment are integrable, the
same weighted norm is integrable after one self-convolution and its
integral is bounded by twice the product of the mass and the moment.
Integrate the two majorants and separate their factors by Fubini. -/
private theorem psi_weight_step {F : ℝ → ℂ} (hi : MeasureTheory.Integrable F)
    (hw : MeasureTheory.Integrable (psiWeighted F)) :
    MeasureTheory.Integrable (psiWeighted (psiConvolution F 1)) ∧
      psiMoment F 1 ≤ 2 * psiMass F 0 * psiMoment F 0 := by
  have ha := hw.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hi.norm
  have hb := hi.norm.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hw
  have hdom := psi_weight_le_convolution hi hw
  have hm : MeasureTheory.Integrable (psiWeighted (psiConvolution F 1)) := by
    refine
      (ha.add hb).mono'
        (continuous_id.abs.aestronglyMeasurable.mul
          (psiConvolution_integrable hi 1).norm.aestronglyMeasurable)
        ?_
    exact hdom.mono fun t ht => (Real.norm_of_nonneg (psiWeighted_nonneg _ t)).trans_le ht
  refine ⟨hm, (MeasureTheory.integral_mono_ae hm (ha.add hb) hdom).trans ?_⟩
  simp only [Pi.add_apply]
  rw [MeasureTheory.integral_add ha hb, MeasureTheory.integral_convolution _ hw hi.norm,
    MeasureTheory.integral_convolution _ hi.norm hw]
  simp only [ContinuousLinearMap.mul_apply', psiMass, psiMoment, psiConvolution]
  exact le_of_eq (by ring)

/-- For an integrable spectrum with finite first moment, every iterate
has finite first moment. Induct using the integrability part of the
single convolution bound. -/
theorem psiWeighted_integrable {G : ℝ → ℂ} (hG : MeasureTheory.Integrable G)
    (hw : MeasureTheory.Integrable (psiWeighted G)) (j : ℕ) :
    MeasureTheory.Integrable (psiWeighted (psiConvolution G j)) := by
  induction j with
  | zero => exact hw
  | succ j ih => exact (psi_weight_step (psiConvolution_integrable hG j) ih).1

/-- At each index the next first moment is bounded by twice the current
mass times the current first moment. Apply the single convolution bound
to the corresponding integrable iterate. -/
theorem psiMoment_succ_le {G : ℝ → ℂ} (hG : MeasureTheory.Integrable G)
    (hw : MeasureTheory.Integrable (psiWeighted G)) (j : ℕ) :
    psiMoment G (j + 1) ≤ 2 * psiMass G j * psiMoment G j := by
  exact (psi_weight_step (psiConvolution_integrable hG j) (psiWeighted_integrable hG hw j)).2

/-- For a nonnegative radius, the affine function decreasing from the
radius to zero on the positive half of the interval, extended by zero.
Adding its reflection gives a convenient majorant for the central mass. -/
private noncomputable def psiRamp (T : ℝ) : ℝ → ℝ :=
  (Set.Icc 0 T).indicator (fun t => T - t)

/-- Each half of the tent is nonnegative including its endpoints,
since the affine part ends at zero. This controls the reflected term. -/
private theorem psi_ramp_nonneg (T t : ℝ) : 0 ≤ psiRamp T t := by
  unfold psiRamp
  apply Set.indicator_nonneg
  exact fun _ h => sub_nonneg.mpr h.2

/-- For a nonnegative radius the affine part is integrable and its
integral is half the squared radius. Evaluate the constant and identity
terms separately on the positive half interval. -/
private theorem psi_ramp_integral {T : ℝ} (hT : 0 ≤ T) :
    MeasureTheory.Integrable (psiRamp T) ∧ (∫ t : ℝ, psiRamp T t) = T ^ 2 / 2 := by
  have hc : Continuous (fun t : ℝ => T - t) := continuous_const.sub continuous_id
  refine ⟨hc.integrableOn_Icc.integrable_indicator measurableSet_Icc, ?_⟩
  rw [psiRamp, MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_sub (f := fun _ : ℝ => T) (g := fun t : ℝ => t)
      (continuous_const.intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _),
    intervalIntegral.integral_const, integral_id, smul_eq_mul]
  ring

/-- On a symmetric interval the two affine pieces dominate the difference
of the radius and the distance from the origin. Choose the piece with
a nonnegative argument. -/
private theorem psi_ramp_le {T t : ℝ} (ht : |t| ≤ T) : T - |t| ≤ psiRamp T t + psiRamp T (-t) := by
  have he : psiRamp T |t| = T - |t| := Set.indicator_of_mem (Set.mem_Icc.mpr ⟨abs_nonneg t, ht⟩) _
  rw [← he]
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h]
    exact le_add_of_nonneg_right (psi_ramp_nonneg _ _)
  · rw [abs_of_nonpos h]
    exact le_add_of_nonneg_left (psi_ramp_nonneg _ _)

/-- At any radius, the mass times the radius is pointwise bounded by
the first moment integrand plus the tent times a uniform bound. Compare
the distance with the radius before applying the uniform bound. -/
private theorem psi_tent_le {F : ℝ → ℂ} {P : ℝ} (hP : 0 < P) (hf : ∀ t, ‖F t‖ ≤ P) (T t : ℝ) :
    T * ‖F t‖ ≤ P * (psiRamp T t + psiRamp T (-t)) + psiWeighted F t := by
  unfold psiWeighted
  rcases le_total |t| T with h | h
  · have hd := mul_le_mul_of_nonneg_left (hf t) (sub_nonneg.mpr h)
    linarith only [hd, mul_le_mul_of_nonneg_left (psi_ramp_le h) hP.le]
  · exact
      (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans
        (le_add_of_nonneg_left
          (mul_nonneg hP.le (add_nonneg (psi_ramp_nonneg _ _) (psi_ramp_nonneg _ _))))

/-- For a spectrum bounded by a positive constant, each nonnegative
radius bounds the product of the mass and radius by the first moment
plus the constant times the squared radius. Integrate the tent bound. -/
private theorem psi_integral_tent {F : ℝ → ℂ} (hi : MeasureTheory.Integrable F)
    (hw : MeasureTheory.Integrable (psiWeighted F)) {P T : ℝ} (hP : 0 < P) (hf : ∀ t, ‖F t‖ ≤ P)
    (hT : 0 ≤ T) : T * psiMass F 0 ≤ P * T ^ 2 + psiMoment F 0 := by
  obtain ⟨hr, he⟩ := psi_ramp_integral hT
  have ht := (hr.add hr.comp_neg).const_mul P
  have hh := MeasureTheory.integral_mono (hi.norm.const_mul T) (ht.add hw) (psi_tent_le hP hf T)
  rw [MeasureTheory.integral_add' ht hw, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_add' hr hr.comp_neg,
    MeasureTheory.integral_neg_eq_self, he, add_halves] at hh
  exact hh

/-- With a finite first moment and a positive uniform bound, the square
of the mass is at most four times the bound times the moment. Choose
the radius equal to the mass divided by twice the bound. -/
theorem psiMass_sq_le {F : ℝ → ℂ} (hi : MeasureTheory.Integrable F)
    (hw : MeasureTheory.Integrable (psiWeighted F)) {P : ℝ} (hP : 0 < P) (hf : ∀ t, ‖F t‖ ≤ P) :
    psiMass F 0 ^ 2 ≤ 4 * P * psiMoment F 0 := by
  have hp2 : 0 < 2 * P := mul_pos two_pos hP
  let T := psiMass F 0 / (2 * P)
  have he : 2 * P * T = psiMass F 0 := mul_div_cancel₀ _ hp2.ne'
  have ht : 0 ≤ T := div_nonneg (psiMass_nonneg _ _) hp2.le
  have hh := psi_integral_tent hi hw hP hf ht
  rw [← he] at hh ⊢
  linarith only [mul_le_mul_of_nonneg_left hh hP.le]

/-- For a positive integer power, the integral of its norm is at most
the original integral times the uniform bound to one lower power.
Express the original integral bound as a multiple of the same uniform
bound so the conclusion uses a single power. -/
private theorem psi_power_integral {f : ℝ → ℂ} (hi : MeasureTheory.Integrable f) {M N : ℝ}
    (hm : 0 < M) (hb : ∀ y, ‖f y‖ ≤ M) (hn : (∫ y : ℝ, ‖f y‖) ≤ N * M) {q : ℕ} (hq : q ≠ 0) :
    MeasureTheory.Integrable (fun y => f y ^ q) ∧ (∫ y : ℝ, ‖f y ^ q‖) ≤ N * M ^ q := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq
  have hd (y : ℝ) : ‖f y ^ k.succ‖ ≤ ‖f y‖ * M ^ k := by
    rw [norm_pow, pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hb y) k) (norm_nonneg _)
  have hu := hi.norm.mul_const (M ^ k)
  have hp := hu.mono' (hi.aestronglyMeasurable.fun_pow k.succ) (Filter.Eventually.of_forall hd)
  refine ⟨hp, (MeasureTheory.integral_mono hp.norm hu hd).trans ?_⟩
  rw [MeasureTheory.integral_mul_const, pow_succ', ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hn (pow_nonneg hm.le k)

/-- For integrable input and transform, the transform of every iterate
is integrable. If the original transform is bounded by a positive M with
integral norm at most N times M, the new integral norm is at most N times
M to the dyadic power. Apply the Fourier power identity before integrating. -/
private theorem psi_fourier_power {G : ℝ → ℂ} (hG : MeasureTheory.Integrable G)
    (hi : MeasureTheory.Integrable (FourierTransform.fourier G)) {M N : ℝ} (hm : 0 < M)
    (hb : ∀ y, ‖FourierTransform.fourier G y‖ ≤ M)
    (hn : (∫ y : ℝ, ‖FourierTransform.fourier G y‖) ≤ N * M) (j : ℕ) :
    MeasureTheory.Integrable (FourierTransform.fourier (psiConvolution G j)) ∧
      (∫ y : ℝ, ‖FourierTransform.fourier (psiConvolution G j) y‖) ≤ N * M ^ (2 ^ j : ℕ) := by
  rw [show
      FourierTransform.fourier (psiConvolution G j) = fun y =>
        FourierTransform.fourier G y ^ (2 ^ j : ℕ)
      from funext (psiConvolution_fourier hG j)]
  exact psi_power_integral hi hm hb hn (pow_ne_zero j two_ne_zero)

/-- For an integrable, continuous function and an integrable Fourier
transform, the integral norm of the transform bounds every function
value by Fourier inversion. This supplies the bound for the next step. -/
private theorem psi_inverse_le {F : ℝ → ℂ} (hi : MeasureTheory.Integrable F) (hc : Continuous F)
    (hf : MeasureTheory.Integrable (FourierTransform.fourier F)) (t : ℝ) :
    ‖F t‖ ≤ ∫ y : ℝ, ‖FourierTransform.fourier F y‖ := by
  conv_lhs =>
    rw [← hi.fourierInv_fourier_eq hf (hc.continuousAt (x := t)), Real.fourierInv_eq_fourier_neg]
  exact Real.norm_fourier_le_integral_norm _ _

/-- Suppose an integrable continuous spectrum has integrable transform
bounded by M with integral norm at most N times M. Then every iterate is
continuous and bounded by N times the dyadic power of M. Use the preceding
bound for continuity of the convolution and inversion for the new bound. -/
theorem psiConvolution_le_power {G : ℝ → ℂ} (hG : MeasureTheory.Integrable G) (hc : Continuous G)
    (hi : MeasureTheory.Integrable (FourierTransform.fourier G)) {M N : ℝ} (hm : 0 < M)
    (hb : ∀ y, ‖FourierTransform.fourier G y‖ ≤ M)
    (hn : (∫ y : ℝ, ‖FourierTransform.fourier G y‖) ≤ N * M) (j : ℕ) :
    Continuous (psiConvolution G j) ∧ ∀ t, ‖psiConvolution G j t‖ ≤ N * M ^ (2 ^ j : ℕ) := by
  induction j with
  | zero =>
    refine ⟨hc, fun t => ?_⟩
    rw [psiConvolution, pow_zero, pow_one]
    exact (psi_inverse_le hG hc hi t).trans hn
  | succ j
    ih =>
    have hbd : BddAbove (Set.range fun t => ‖psiConvolution G j t‖) :=
      ⟨N * M ^ (2 ^ j : ℕ), by
        rintro _ ⟨t, rfl⟩
        exact ih.2 t⟩
    have hcont : Continuous (psiConvolution G (j + 1)) :=
      hbd.continuous_convolution_right_of_integrable (ContinuousLinearMap.mul ℂ ℂ)
        (psiConvolution_integrable hG j) ih.1
    obtain ⟨hf, hn'⟩ := psi_fourier_power hG hi hm hb hn (j + 1)
    exact
      ⟨hcont, fun t => (psi_inverse_le (psiConvolution_integrable hG (j + 1)) hcont hf t).trans hn'⟩

/-- If a mass squared is at most four times a uniform bound times a
moment, a bound on the scaled moment controls twice the mass. Taking
the square root divides the exponent of the loss by two. -/
private theorem psi_mass_ineq {I A N P D : ℝ} (hp : 0 ≤ P) (hs : I ^ 2 ≤ 4 * (N * P) * A)
    (ha : 16 * N * A ≤ P * Real.exp (2 * D)) : 2 * I ≤ P * Real.exp D := by
  rw [two_mul, Real.exp_add] at ha
  apply le_of_sq_le_sq _ (mul_nonneg hp (Real.exp_pos _).le)
  linarith only [hs, mul_le_mul_of_nonneg_left ha hp]

/-- Squaring the main term and multiplying the two exponential losses
increases the half-exponent by a factor of three halves. This is the
scalar calculation in the moment induction. -/
private theorem psi_power_step (M H : ℝ) (j : ℕ) :
    (M ^ (2 ^ j : ℕ) * Real.exp ((3 / 2) ^ j * H)) *
        (M ^ (2 ^ j : ℕ) * Real.exp (2 * ((3 / 2) ^ j * H))) =
      M ^ (2 ^ (j + 1) : ℕ) * Real.exp (2 * ((3 / 2) ^ (j + 1) * H)) := by
  rw [mul_mul_mul_comm, ← Real.exp_add, pow_succ 2 j, pow_mul, sq, pow_succ (3 / 2 : ℝ) j]
  congr 2
  ring

/-- For an integrable continuous spectrum with finite first moment and
integrable transform, suppose the transform is bounded by a positive M
with integral norm at most N times M. If sixteen times N times the first
moment is at most M times exp of twice H, the scaled moment and mass at
each index have explicit bounds. Combine the moment and mass recurrences. -/
theorem psiMoment_mass_le {G : ℝ → ℂ} (hG : MeasureTheory.Integrable G) (hc : Continuous G)
    (hw : MeasureTheory.Integrable (psiWeighted G))
    (hi : MeasureTheory.Integrable (FourierTransform.fourier G)) {M N H : ℝ} (hm : 0 < M)
    (hn : 0 < N) (hb : ∀ y, ‖FourierTransform.fourier G y‖ ≤ M)
    (hiN : (∫ y : ℝ, ‖FourierTransform.fourier G y‖) ≤ N * M)
    (ha : 16 * N * psiMoment G 0 ≤ M * Real.exp (2 * H)) (j : ℕ) :
    16 * N * psiMoment G j ≤ M ^ (2 ^ j : ℕ) * Real.exp (2 * ((3 / 2) ^ j * H)) ∧
      2 * psiMass G j ≤ M ^ (2 ^ j : ℕ) * Real.exp ((3 / 2) ^ j * H) := by
  have hs (k : ℕ) : psiMass G k ^ 2 ≤ 4 * (N * M ^ (2 ^ k : ℕ)) * psiMoment G k :=
    psiMass_sq_le (psiConvolution_integrable hG k) (psiWeighted_integrable hG hw k)
      (mul_pos hn (pow_pos hm _)) (psiConvolution_le_power hG hc hi hm hb hiN k).2
  induction j with
  | zero =>
    rw [pow_zero, pow_one, pow_zero, one_mul]
    have hs0 := hs 0
    rw [pow_zero, pow_one] at hs0
    exact ⟨ha, psi_mass_ineq hm.le hs0 ha⟩
  | succ j
    ih =>
    have hstep : 16 * N * psiMoment G (j + 1) ≤ 2 * psiMass G j * (16 * N * psiMoment G j) := by
      refine
        (mul_le_mul_of_nonneg_left (psiMoment_succ_le hG hw j)
              (mul_nonneg (by norm_num only) hn.le)).trans_eq
          ?_
      ring
    have hnew :=
      hstep.trans
        (mul_le_mul ih.2 ih.1
          (mul_nonneg (mul_nonneg (by norm_num only) hn.le) (psiMoment_nonneg _ _))
          (mul_nonneg (pow_nonneg hm.le _) (Real.exp_pos _).le))
    rw [psi_power_step] at hnew
    exact ⟨hnew, psi_mass_ineq (pow_nonneg hm.le _) (hs (j + 1)) hnew⟩

/-- Raising the relative exponential loss to the dyadic power changes
the ratio in the exponent from three quarters to three halves. Factor
the powers to make the two induction estimates agree. -/
private theorem psi_power_loss (H : ℝ) (j : ℕ) :
    Real.exp ((3 / 4) ^ j * H) ^ (2 ^ j : ℕ) = Real.exp ((3 / 2) ^ j * H) := by
  rw [← Real.exp_natCast_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, ← mul_pow,
    show (2 : ℝ) * (3 / 4) = 3 / 2 by ring]

/-- Assume a continuous integrable spectrum with finite first moment
and integrable Fourier transform bounded by M, with integral norm bounded
by N times M for positive M and N. If sixteen times N times the first
moment is at most M times exp of twice H, then every mass root is at
most M times exp of H times the j-th power of three quarters.
Take the dyadic root of the mass estimate. -/
theorem psiMassRoot_le_exp {G : ℝ → ℂ} (hG : MeasureTheory.Integrable G) (hc : Continuous G)
    (hw : MeasureTheory.Integrable (psiWeighted G))
    (hi : MeasureTheory.Integrable (FourierTransform.fourier G)) {M N H : ℝ} (hm : 0 < M)
    (hn : 0 < N) (hb : ∀ y, ‖FourierTransform.fourier G y‖ ≤ M)
    (hiN : (∫ y : ℝ, ‖FourierTransform.fourier G y‖) ≤ N * M)
    (ha : 16 * N * psiMoment G 0 ≤ M * Real.exp (2 * H)) (j : ℕ) :
    psiMassRoot G j ≤ M * Real.exp ((3 / 4) ^ j * H) := by
  apply
    (pow_le_pow_iff_left₀ (psiMassRoot_nonneg G j) (mul_pos hm (Real.exp_pos _)).le
        (pow_ne_zero j (two_ne_zero : (2 : ℕ) ≠ 0))).mp
  rw [psiMassRoot_pow, mul_pow, psi_power_loss]
  have h := (psiMoment_mass_le hG hc hw hi hm hn hb hiN ha j).2
  linarith only [h, psiMass_nonneg G j]

/-- The set of mass roots is bounded below by zero at all indices.
This supplies the order hypothesis for the real infimum. -/
theorem psiMassRoot_bddBelow (G : ℝ → ℂ) : BddBelow (Set.range (psiMassRoot G)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨j, rfl⟩
  exact psiMassRoot_nonneg G j

/-- The norms of the transform of an integrable spectrum are bounded
above. The initial mass root supplies a bound independent of frequency. -/
theorem psiFourier_bddAbove {G : ℝ → ℂ} (hG : MeasureTheory.Integrable G) :
    BddAbove (Set.range fun y => ‖FourierTransform.fourier G y‖) := by
  refine ⟨psiMassRoot G 0, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact fourier_le_psiMassRoot hG 0 y

/-- For every fixed real exponent loss H the geometric correction to M
tends to one as a factor. This removes the moment bound in the limit. -/
private theorem psi_loss_limit (M H : ℝ) :
    Filter.Tendsto (fun j : ℕ => M * Real.exp ((3 / 4) ^ j * H)) Filter.atTop (nhds M) := by
  have h :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3 / 4 : ℝ)) (by norm_num only) (by norm_num only)
  simpa only [zero_mul, Real.exp_zero, mul_one] using ((h.mul_const H).rexp.const_mul M)

/-- For every positive M and real threshold A, there exists a real
half-exponent for which M times the exponential exceeds A. The elementary
tangent inequality suffices, including when the moment vanishes. -/
private theorem psi_exists_loss {M : ℝ} (hm : 0 < M) (A : ℝ) :
    ∃ H : ℝ, A ≤ M * Real.exp (2 * H) := by
  refine ⟨A / M / 2, ?_⟩
  rw [mul_div_cancel₀ _ two_ne_zero, mul_comm, ← div_le_iff₀ hm]
  linarith only [Real.add_one_le_exp (A / M)]

/-- For an integrable continuous spectrum with finite first moment and
integrable Fourier transform, any positive bound for the transform
bounds the infimum of the mass roots. Choose the integral and moment
constants once and let the index tend to infinity. -/
theorem psiMassRoot_iInf_le {G : ℝ → ℂ} (hG : MeasureTheory.Integrable G) (hc : Continuous G)
    (hw : MeasureTheory.Integrable (psiWeighted G))
    (hi : MeasureTheory.Integrable (FourierTransform.fourier G)) {M : ℝ} (hm : 0 < M)
    (hb : ∀ y, ‖FourierTransform.fourier G y‖ ≤ M) : (⨅ j : ℕ, psiMassRoot G j) ≤ M := by
  let A := ∫ y : ℝ, ‖FourierTransform.fourier G y‖
  have ha : 0 ≤ A := MeasureTheory.integral_nonneg fun _ => norm_nonneg _
  let N := (A + 1) / M
  have hn : 0 < N := div_pos (add_pos_of_nonneg_of_pos ha one_pos) hm
  have hiN : A ≤ N * M := by
    rw [show N = (A + 1) / M from rfl, div_mul_cancel₀ _ hm.ne']
    exact le_add_of_nonneg_right zero_le_one
  obtain ⟨H, hH⟩ := psi_exists_loss hm (16 * N * psiMoment G 0)
  refine ge_of_tendsto' (psi_loss_limit M H) fun j => ?_
  exact
    (ciInf_le (psiMassRoot_bddBelow G) j).trans (psiMassRoot_le_exp hG hc hw hi hm hn hb hiN hH j)

/-- When an integrable continuous spectrum has finite first moment and
integrable Fourier transform, the infimum of the mass roots equals the
supremum of the Fourier norms. Apply the finite bound in one direction
and the geometric limit with arbitrarily close upper bounds in the other. -/
theorem psiMassRoot_iInf_eq {G : ℝ → ℂ} (hG : MeasureTheory.Integrable G) (hc : Continuous G)
    (hw : MeasureTheory.Integrable (psiWeighted G))
    (hi : MeasureTheory.Integrable (FourierTransform.fourier G)) :
    (⨅ j : ℕ, psiMassRoot G j) = ⨆ y : ℝ, ‖FourierTransform.fourier G y‖ := by
  apply le_antisymm
  · refine le_of_forall_gt_imp_ge_of_dense fun M hM => ?_
    have hm := (Real.iSup_nonneg fun y => norm_nonneg (FourierTransform.fourier G y)).trans_lt hM
    exact
      psiMassRoot_iInf_le hG hc hw hi hm fun y => (le_ciSup (psiFourier_bddAbove hG) y).trans hM.le
  · exact ciSup_le fun y => le_ciInf fun j => fourier_le_psiMassRoot hG j y

/-- The decreasing mass roots of a continuous integrable spectrum with
finite first moment and integrable transform converge to the exact
supremum of its Fourier norms. Identify the limit with the infimum. -/
theorem psiMassRoot_tendsto {G : ℝ → ℂ} (hG : MeasureTheory.Integrable G) (hc : Continuous G)
    (hw : MeasureTheory.Integrable (psiWeighted G))
    (hi : MeasureTheory.Integrable (FourierTransform.fourier G)) :
    Filter.Tendsto (psiMassRoot G) Filter.atTop
      (nhds (⨆ y : ℝ, ‖FourierTransform.fourier G y‖)) := by
  rw [← psiMassRoot_iInf_eq hG hc hw hi]
  exact
    tendsto_atTop_ciInf (antitone_nat_of_succ_le (psiMassRoot_succ_le hG)) (psiMassRoot_bddBelow G)

/-- For an integrable continuous spectrum with integrable transform,
every iterated convolution is pointwise the inverse transform of one
dyadic power. Choose norm bounds from the initial mass, then use the
continuity and integrability results to justify inversion at every point. -/
theorem psiConvolution_eq_power {G : ℝ → ℂ} (hG : MeasureTheory.Integrable G) (hc : Continuous G)
    (hi : MeasureTheory.Integrable (FourierTransform.fourier G)) (j : ℕ) (t : ℝ) :
    psiConvolution G j t =
      FourierTransform.fourier (fun y => FourierTransform.fourier G y ^ (2 ^ j : ℕ)) (-t) := by
  let M := psiMassRoot G 0 + 1
  have hm : 0 < M := add_pos_of_nonneg_of_pos (psiMassRoot_nonneg _ _) one_pos
  have hb (y : ℝ) : ‖FourierTransform.fourier G y‖ ≤ M :=
    (fourier_le_psiMassRoot hG 0 y).trans (le_add_of_nonneg_right zero_le_one)
  let N := (∫ y : ℝ, ‖FourierTransform.fourier G y‖) / M
  have hn : (∫ y : ℝ, ‖FourierTransform.fourier G y‖) ≤ N * M := (div_mul_cancel₀ _ hm.ne').symm.le
  have hf := (psi_fourier_power hG hi hm hb hn j).1
  have ht := (psiConvolution_le_power hG hc hi hm hb hn j).1
  have he := (psiConvolution_integrable hG j).fourierInv_fourier_eq hf (ht.continuousAt (x := t))
  rw [Real.fourierInv_eq_fourier_neg,
    show
      FourierTransform.fourier (psiConvolution G j) = fun y =>
        FourierTransform.fourier G y ^ (2 ^ j : ℕ)
      from funext (psiConvolution_fourier hG j)] at he
  exact he.symm

/-- For a complex spectrum and a positive integer q, take the q-th
root of the integral norm of the inverse transform of the q-th power
of its transform. This formula has fixed integration depth and no
recursion over intermediate convolution functions. -/
noncomputable def psiPowerIntegral (G : ℝ → ℂ) (q : ℕ) : ℝ :=
  (∫ t : ℝ, ‖FourierTransform.fourier (fun y => FourierTransform.fourier G y ^ q) (-t)‖) ^ (q : ℝ)⁻¹

/-- If the continuous spectrum and its Fourier transform are integrable,
the mass root at any index equals the power integral at the corresponding
dyadic exponent. Replace the iterated function by its inversion formula
inside the outer integral. -/
theorem psiMassRoot_eq_power {G : ℝ → ℂ} (hG : MeasureTheory.Integrable G) (hc : Continuous G)
    (hi : MeasureTheory.Integrable (FourierTransform.fourier G)) (j : ℕ) :
    psiMassRoot G j = psiPowerIntegral G (2 ^ j) := by
  simp only [psiMassRoot, psiMass, psiPowerIntegral, psiConvolution_eq_power hG hc hi]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
