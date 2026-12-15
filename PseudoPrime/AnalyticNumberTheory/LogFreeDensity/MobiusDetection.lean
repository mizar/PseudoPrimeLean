/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.LogFreeDensity.DyadicPowerBounds
public import PseudoPrime.Analysis.GammaMellin
public import PseudoPrime.Analysis.InverseMellin
import PseudoPrime.Analysis.GammaVerticalNumericalBounds
import PseudoPrime.AnalyticNumberTheory.DirichletL.Growth
import PseudoPrime.AnalyticNumberTheory.Rectangles.NonnegativeStripLimits
import Mathlib.Algebra.Order.Disjointed
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Exponentially smoothed Möbius coefficients for fixed-level zero detection -/

public section

namespace PseudoPrime.AnalyticNumberTheory.LogFreeDensity

/-- The divisor coefficient of the inverse Dirichlet series truncated at X. -/
noncomputable def cglMobiusCoeff (X n : ℕ) : ℂ :=
  ∑ d ∈ n.divisors with d ≤ X, (ArithmeticFunction.moebius d : ℂ)

/-- For n at most X the divisor cutoff is inactive and Möbius convolution
reduces the coefficient to the unit arithmetic function. -/
theorem cgl_mobius_coeff_small {X n : ℕ} (hn : n ≤ X) :
    cglMobiusCoeff X n = (1 : ArithmeticFunction ℂ) n := by
  unfold cglMobiusCoeff
  rw [Finset.filter_eq_self.mpr (fun d hd ↦ (Nat.divisor_le hd).trans hn)]
  have h :=
    congrArg (fun f : ArithmeticFunction ℂ ↦ f n)
      (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℂ))
  simpa only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.intCoe_apply] using h

/-- Each truncated divisor contributes at most one in norm. -/
theorem cgl_mobius_coeff_norm_le (X n : ℕ) : ‖cglMobiusCoeff X n‖ ≤ (n.divisors.card : ℝ) := by
  unfold cglMobiusCoeff
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ n.divisors.filter (fun d ↦ d ≤ X), (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro d _
      rw [Complex.norm_intCast]
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact Nat.cast_le.mpr (Finset.card_filter_le _ _)

/-- The Möbius sequence truncated at X supplies the finite Dirichlet polynomial
used to cancel the initial coefficients of the character's L-series. -/
private noncomputable def cglTruncatedMobius (X n : ℕ) : ℂ :=
  if n ≤ X then (ArithmeticFunction.moebius n : ℂ) else 0

/-- The finite Möbius polynomial twisted by the character. The L-series notation
uses a sequence with support contained in the integers from 1 to X. -/
noncomputable def cglMobiusPolynomial {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ) (s : ℂ) : ℂ :=
  LSeries (fun n ↦ χ (n : ZMod q) * cglTruncatedMobius X n) s

private theorem cgl_mobius_convolution (X : ℕ) :
    LSeries.convolution (cglTruncatedMobius X) (1 : ℕ → ℂ) = cglMobiusCoeff X := by
  funext n
  rw [LSeries.convolution_def]
  simp only [Pi.one_apply, mul_one]
  rw [Nat.sum_divisorsAntidiagonal (fun x _ ↦ cglTruncatedMobius X x)]
  simp only [cglTruncatedMobius, cglMobiusCoeff, Finset.sum_filter]

private theorem cgl_mobius_poly_summable {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ) (s : ℂ) :
    LSeriesSummable (fun n ↦ χ (n : ZMod q) * cglTruncatedMobius X n) s := by
  apply summable_of_ne_finset_zero (s := Finset.range (X + 1))
  intro n hn
  have hX : ¬n ≤ X := fun h ↦ hn (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
  simp only [LSeries.term, cglTruncatedMobius, ite_eq_right hX, mul_zero, zero_div, ite_self]

private theorem cgl_twisted_mobius_convolution {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ) :
    LSeries.convolution (fun n ↦ χ (n : ZMod q) * cglTruncatedMobius X n) (fun n ↦ χ (n : ZMod q)) =
      fun n ↦ cglMobiusCoeff X n * χ (n : ZMod q) := by
  have hχ : (fun n : ℕ ↦ χ (n : ZMod q)) = (fun n : ℕ ↦ χ (n : ZMod q)) * 1 := (mul_one _).symm
  conv_lhs =>
    arg 2; rw [hχ]
  change
    LSeries.convolution ((fun n : ℕ ↦ χ (n : ZMod q)) * cglTruncatedMobius X)
        ((fun n : ℕ ↦ χ (n : ZMod q)) * 1) =
      _
  rw [χ.mul_convolution_distrib, cgl_mobius_convolution]
  funext n
  exact mul_comm _ _

/-- To the right of absolute convergence, the Dirichlet series of the detector
coefficients is the character's L-function times the truncated inverse. -/
theorem cgl_mobius_lseries_product {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (X : ℕ) {s : ℂ}
    (hs : 1 < s.re) :
    LSeries (fun n ↦ cglMobiusCoeff X n * χ (n : ZMod q)) s =
      cglMobiusPolynomial χ X s * χ.LFunction s := by
  rw [cglMobiusPolynomial, χ.LFunction_eq_LSeries hs, ←
    LSeries_convolution' (cgl_mobius_poly_summable χ X s) (χ.LSeriesSummable_of_one_lt_re hs),
    cgl_twisted_mobius_convolution]

/-- The exponentially damped summand of the zero detector. Its coefficients
are those of the product of the Dirichlet series and the finite Möbius sum. -/
noncomputable def cglMobiusTerm {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ) (Y : ℝ) (s : ℂ)
    (n : ℕ) : ℂ :=
  cglMobiusCoeff X n * χ (n : ZMod q) * (n : ℂ) ^ (-s) * (Real.exp (-(n : ℝ) / Y) : ℂ)

private theorem cgl_divisor_card_le_self (n : ℕ) : n.divisors.card ≤ n := by
  have hsub : n.divisors ⊆ Finset.Ioc 0 n := by
    intro d hd
    exact Finset.mem_Ioc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.divisor_le hd⟩
  simpa only [Nat.card_Ioc, Nat.sub_zero] using Finset.card_le_card hsub

/-- Away from the zero index, the summand is absolutely bounded by the
linearly weighted exponential when the real part is nonnegative. -/
theorem cgl_mobius_term_norm_le {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ) (Y : ℝ) {s : ℂ}
    (hs : 0 ≤ s.re) (n : ℕ) : ‖cglMobiusTerm χ X Y s n‖ ≤ (n : ℝ) * Real.exp (-(n : ℝ) / Y) := by
  by_cases h : n = 0
  · subst n
    simp only [cglMobiusTerm, cglMobiusCoeff, Nat.divisors_zero, Finset.filter_empty,
      Finset.sum_empty, zero_mul, norm_zero, Nat.cast_zero, le_refl]
  have hn : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero h)
  have hp : ‖(n : ℂ) ^ (-s)‖ ≤ 1 := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le hn),
      Complex.neg_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos hn (neg_nonpos.mpr hs)
  unfold cglMobiusTerm
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
  have hχ := χ.norm_le_one (n : ZMod q)
  have hc := (cgl_mobius_coeff_norm_le X n).trans (Nat.cast_le.mpr (cgl_divisor_card_le_self n))
  have hχp := mul_le_mul hχ hp (norm_nonneg _) zero_le_one
  rw [one_mul] at hχp
  rw [mul_assoc ‖cglMobiusCoeff X n‖]
  exact
    mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (norm_nonneg _) hχp).trans hc)
      (Real.exp_nonneg _)

/-- The exponential is the inverse Mellin transform of gamma on each positive
vertical line. Apply Mellin inversion to its continuous density. -/
theorem cgl_inverse_mellin_gamma {c u : ℝ} (hc : 0 < c) (hu : 0 < u) :
    Analysis.inverseMellin Complex.Gamma c u = (Real.exp (-u) : ℂ) := by
  let f : ℝ → ℂ := fun x ↦ (Real.exp (-x) : ℂ)
  have hconv : MellinConvergent f (c : ℂ) := by
    simpa only [MellinConvergent, f, smul_eq_mul, mul_comm, Complex.ofReal_re] using
      (Complex.GammaIntegral_convergent (s := (c : ℂ)) (by simpa only [Complex.ofReal_re] using hc))
  have he (z : ℂ) (hz : 0 < z.re) : mellin f z = Complex.Gamma z := by
    rw [Complex.Gamma_eq_integral hz]
    simp only [mellin, Complex.GammaIntegral, f, smul_eq_mul, mul_comm]
  have hv : Complex.VerticalIntegrable (mellin f) c := by
    apply (Analysis.integrable_Gamma_vertical hc).congr
    apply Filter.Eventually.of_forall
    intro t
    change Complex.Gamma ((c : ℂ) + Complex.I * t) = mellin f ((c : ℂ) + t * Complex.I)
    rw [he, mul_comm (t : ℂ) Complex.I]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
    exact hc
  have hcont : ContinuousAt f u :=
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).continuousAt
  have h := mellinInv_mellin_eq c f hu hconv hv hcont
  refine Eq.trans ?_ h
  unfold Analysis.inverseMellin mellinInv
  rw [Complex.real_smul]
  congr 1
  apply MeasureTheory.integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  dsimp only
  rw [he]
  · simp only [smul_eq_mul, mul_comm]
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
    exact hc

/-- Each positive-base gamma inversion term is absolutely integrable. -/
private theorem cgl_gamma_term_integrable {c u : ℝ} (hc : 0 < c) (hu : 0 < u) :
    MeasureTheory.Integrable
      (fun t : ℝ ↦
        Complex.Gamma ((c : ℂ) + Complex.I * t) * (u : ℂ) ^ (-((c : ℂ) + Complex.I * t))) := by
  have hg : MeasureTheory.Integrable (fun t : ℝ ↦ Complex.Gamma ((c : ℂ) + Complex.I * t)) := by
    simpa only [mul_comm Complex.I] using Analysis.integrable_Gamma_vertical hc
  have hp : Continuous (fun t : ℝ ↦ (u : ℂ) ^ (-((c : ℂ) + Complex.I * t))) :=
    (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).neg.const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr hu.ne'))
  apply hg.mul_bdd (c := u ^ (-c)) hp.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro t
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hu]
  simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero, le_refl]

/-- Exponential smoothing of a finite Dirichlet polynomial agrees with
gamma inversion on every positive line. Finite exchange avoids any
assumption about the infinite arithmetic series. -/
theorem cgl_finite_gamma_inversion (S : Finset ℕ) (a : ℕ → ℂ) {Y c : ℝ} (hY : 0 < Y) (hc : 0 < c)
    (hS : ∀ n ∈ S, 0 < n) :
    Analysis.inverseMellin
        (fun z ↦ Complex.Gamma z * ∑ n ∈ S, a n * (((n : ℝ) / Y : ℝ) : ℂ) ^ (-z : ℂ)) c 1 =
      ∑ n ∈ S, a n * (Real.exp (-(n : ℝ) / Y) : ℂ) := by
  have hu (n : ℕ) (hn : n ∈ S) : 0 < (n : ℝ) / Y := div_pos (Nat.cast_pos.mpr (hS n hn)) hY
  have hin (n : ℕ) (hn : n ∈ S) :
    MeasureTheory.Integrable
      (fun t : ℝ ↦
        a n *
          (Complex.Gamma ((c : ℂ) + Complex.I * t) *
            (((n : ℝ) / Y : ℝ) : ℂ) ^ (-((c : ℂ) + Complex.I * t)))) :=
    (cgl_gamma_term_integrable hc (hu n hn)).const_mul _
  have hi (n : ℕ) (hn : n ∈ S) := cgl_inverse_mellin_gamma hc (hu n hn)
  unfold Analysis.inverseMellin at hi ⊢
  simp only [Complex.ofReal_one, Complex.one_cpow, mul_one, Finset.mul_sum]
  have hrew (t : ℝ) :
    (∑ n ∈ S,
        Complex.Gamma ((c : ℂ) + Complex.I * t) *
          (a n * (((n : ℝ) / Y : ℝ) : ℂ) ^ (-((c : ℂ) + Complex.I * t)))) =
      ∑ n ∈ S,
        a n *
          (Complex.Gamma ((c : ℂ) + Complex.I * t) *
            (((n : ℝ) / Y : ℝ) : ℂ) ^ (-((c : ℂ) + Complex.I * t))) := by
    apply Finset.sum_congr rfl
    intro n _
    ring
  simp_rw [hrew]
  rw [MeasureTheory.integral_finsetSum _ hin, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [MeasureTheory.integral_const_mul, mul_left_comm, hi n hn, neg_div]

/-- Absolute convergence on the positive line allows the gamma inversion
identity to pass from finite sums to an infinite collection of positive bases. -/
theorem cgl_gamma_inversion_tsum (u : ℕ → ℝ) (a : ℕ → ℂ) {c : ℝ} (hc : 0 < c) (hu : ∀ n, 0 < u n)
    (ha : Summable (fun n ↦ ‖a n‖ * u n ^ (-c))) :
    Analysis.inverseMellin (fun z ↦ Complex.Gamma z * ∑' n, a n * (u n : ℂ) ^ (-z)) c 1 =
      ∑' n, a n * (Real.exp (-(u n)) : ℂ) := by
  let F (n : ℕ) (t : ℝ) :=
    a n * (Complex.Gamma ((c : ℂ) + Complex.I * t) * (u n : ℂ) ^ (-((c : ℂ) + Complex.I * t)))
  have hF (n : ℕ) : MeasureTheory.Integrable (F n) :=
    (cgl_gamma_term_integrable hc (hu n)).const_mul _
  have hnorm (n : ℕ) (t : ℝ) :
    ‖F n t‖ = (‖a n‖ * u n ^ (-c)) * ‖Complex.Gamma ((c : ℂ) + Complex.I * t)‖ := by
    simp only [F, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hu n), Complex.neg_re,
      Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
    ring
  have hsum : Summable (fun n ↦ ∫ t, ‖F n t‖) := by
    simp only [hnorm, MeasureTheory.integral_const_mul]
    exact ha.mul_right _
  have hi := (MeasureTheory.hasSum_integral_of_summable_integral_norm hF hsum).tsum_eq
  have he (t : ℝ) :
    Complex.Gamma ((c : ℂ) + Complex.I * t) *
        (∑' n, a n * (u n : ℂ) ^ (-((c : ℂ) + Complex.I * t))) =
      ∑' n, F n t := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    dsimp only [F]
    ring
  have hsingle (n : ℕ) := cgl_inverse_mellin_gamma hc (hu n)
  unfold Analysis.inverseMellin at hsingle ⊢
  simp only [Complex.ofReal_one, Complex.one_cpow, mul_one, he]
  rw [← hi, ← tsum_mul_left]
  apply tsum_congr
  intro n
  dsimp only [F]
  rw [MeasureTheory.integral_const_mul, mul_left_comm, hsingle n]

private theorem cgl_gamma_scaled_term (f : ℕ → ℂ) (s z : ℂ) {Y : ℝ} (hY : 0 < Y) (n : ℕ) :
    LSeries.term f s n * (((max 1 n : ℕ) : ℝ) / Y : ℝ) ^ (-z) =
      (Y : ℂ) ^ z * LSeries.term f (s + z) n := by
  by_cases hn : n = 0
  · subst n
    simp only [LSeries.term_zero, zero_mul, mul_zero]
  have hn' : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
  have hc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [max_eq_right hn', Complex.ofReal_div,
    Complex.div_cpow_ofReal_nonneg (Nat.cast_nonneg n) hY.le, Complex.ofReal_natCast,
    LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, Complex.cpow_add _ _ hc,
    Complex.cpow_neg, Complex.cpow_neg]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

/-- Invert the exponential weight against any Dirichlet series with an absolutely
convergent right line. The harmless positive base at index zero multiplies a zero term. -/
theorem cgl_gamma_right_line (f : ℕ → ℂ) (s : ℂ) {Y c : ℝ} (hY : 0 < Y) (hc : 0 < c)
    (hf : LSeriesSummable f (s + c)) :
    Analysis.inverseMellin (fun z ↦ Complex.Gamma z * ((Y : ℂ) ^ z * LSeries f (s + z))) c 1 =
      ∑' n, LSeries.term f s n * (Real.exp (-(((max 1 n : ℕ) : ℝ) / Y)) : ℂ) := by
  let u : ℕ → ℝ := fun n ↦ ((max 1 n : ℕ) : ℝ) / Y
  have hu (n : ℕ) : 0 < u n :=
    div_pos (Nat.cast_pos.mpr (Nat.zero_lt_one.trans_le (le_max_left 1 n))) hY
  have hnorm (n : ℕ) :
    ‖LSeries.term f s n‖ * u n ^ (-c) = ‖(Y : ℂ) ^ (c : ℂ)‖ * ‖LSeries.term f (s + c) n‖ := by
    have h := congrArg norm (cgl_gamma_scaled_term f s (c : ℂ) hY n)
    change ‖LSeries.term f s n * (u n : ℂ) ^ (-(c : ℂ))‖ = _ at h
    simpa only [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hu n), Complex.neg_re,
      Complex.ofReal_re] using h
  have ha : Summable (fun n ↦ ‖LSeries.term f s n‖ * u n ^ (-c)) := by
    simp only [hnorm]
    exact ((summable_norm_iff).mpr hf).mul_left _
  change _ = ∑' n, LSeries.term f s n * (Real.exp (-(u n)) : ℂ)
  rw [← cgl_gamma_inversion_tsum u (LSeries.term f s) hc hu ha]
  unfold Analysis.inverseMellin
  congr 1
  apply MeasureTheory.integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  let z : ℂ := (c : ℂ) + Complex.I * t
  have hline : (∑' n, LSeries.term f s n * (u n : ℂ) ^ (-z)) = (Y : ℂ) ^ z * LSeries f (s + z) := by
    dsimp only [u]
    simp_rw [cgl_gamma_scaled_term f s z hY]
    rw [tsum_mul_left]
    rfl
  change (Complex.Gamma z * _) * _ = (Complex.Gamma z * _) * _
  rw [hline]

/-- On a positive line with `1 < re(s) + c`, the exponentially smoothed
Möbius sum equals the gamma integral of the L-function and the polynomial. -/
theorem cgl_mobius_right_line {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (X : ℕ) {Y c : ℝ}
    (hY : 0 < Y) (hc : 0 < c) {s : ℂ} (hs : 1 < s.re + c) :
    Analysis.inverseMellin
        (fun z ↦
          Complex.Gamma z * ((Y : ℂ) ^ z * (cglMobiusPolynomial χ X (s + z) * χ.LFunction (s + z))))
        c 1 =
      ∑' n, cglMobiusTerm χ X Y s n := by
  let f : ℕ → ℂ := fun n ↦ cglMobiusCoeff X n * χ (n : ZMod q)
  let u : ℕ → ℝ := fun n ↦ ((max 1 n : ℕ) : ℝ) / Y
  have hsum : LSeriesSummable f (s + c) := by
    dsimp only [f]
    rw [← cgl_twisted_mobius_convolution χ X]
    apply (cgl_mobius_poly_summable χ X _).convolution (χ.LSeriesSummable_of_one_lt_re ?_)
    simpa only [Complex.add_re, Complex.ofReal_re] using hs
  have hzero : f 0 = 0 := by
    simp only [f, cglMobiusCoeff, Nat.divisors_zero, Finset.filter_empty, Finset.sum_empty,
      zero_mul]
  have he :
    (∑' n, LSeries.term f s n * (Real.exp (-(u n)) : ℂ)) = ∑' n, cglMobiusTerm χ X Y s n := by
    apply tsum_congr
    intro n
    by_cases hn : n = 0
    · subst n
      simp only [LSeries.term_zero, zero_mul, cglMobiusTerm, cglMobiusCoeff, Nat.divisors_zero,
        Finset.filter_empty, Finset.sum_empty]
    rw [LSeries.term_def₀ hzero]
    simp only [f, u, cglMobiusTerm, max_eq_right (Nat.one_le_iff_ne_zero.mpr hn), neg_div]
  rw [← he, ← cgl_gamma_right_line f s hY hc hsum]
  unfold Analysis.inverseMellin
  congr 1
  apply MeasureTheory.integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  let z : ℂ := (c : ℂ) + Complex.I * t
  have hz : 1 < (s + z).re := by
    simpa only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero] using hs
  have hline : LSeries f (s + z) = cglMobiusPolynomial χ X (s + z) * χ.LFunction (s + z) :=
    cgl_mobius_lseries_product χ X hz
  change (Complex.Gamma z * _) * _ = (Complex.Gamma z * _) * _
  rw [← hline]

/-- Write the truncated Möbius polynomial as the sum over positive indices
through X, with a fixed positive base for every complex power. -/
theorem cgl_mobius_polynomial_sum {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ) (s : ℂ) :
    cglMobiusPolynomial χ X s =
      ∑ n ∈ Finset.Ioc 0 X, χ (n : ZMod q) * (ArithmeticFunction.moebius n : ℂ) / (n : ℂ) ^ s := by
  unfold cglMobiusPolynomial LSeries
  rw [tsum_eq_sum (s := Finset.Ioc 0 X)]
  · apply Finset.sum_congr rfl
    intro n hn
    have h := Finset.mem_Ioc.mp hn
    rw [LSeries.term_of_ne_zero h.1.ne']
    simp only [cglTruncatedMobius, ite_eq_left h.2]
  · intro n hn
    by_cases h : n = 0
    · subst n
      exact LSeries.term_zero _ _
    · have hnX : ¬n ≤ X := fun hX ↦ hn (Finset.mem_Ioc.mpr ⟨Nat.pos_of_ne_zero h, hX⟩)
      simp only [LSeries.term_of_ne_zero h, cglTruncatedMobius, ite_eq_right hnX, mul_zero,
        zero_div]

/-- Every truncated polynomial is entire, since it is a finite sum of powers
of positive integer bases. -/
theorem cgl_mobius_poly_differentiable {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ) :
    Differentiable ℂ (cglMobiusPolynomial χ X) := by
  have he := funext (cgl_mobius_polynomial_sum χ X)
  rw [he]
  intro s
  apply DifferentiableAt.fun_sum
  intro n hn
  have hn₀ : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.mem_Ioc.mp hn).1.ne'
  have hp := differentiableAt_id.const_cpow (c := (n : ℂ)) (Or.inl hn₀) (x := s)
  exact (differentiableAt_const _).div hp (Complex.cpow_ne_zero_iff.mpr (Or.inl hn₀))

/-- On the nonnegative half-plane, the truncated inverse has norm at most
its cutoff. Each positive-index term has norm at most one. -/
theorem cgl_mobius_polynomial_norm_le {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ) {s : ℂ}
    (hs : 0 ≤ s.re) : ‖cglMobiusPolynomial χ X s‖ ≤ X := by
  rw [cgl_mobius_polynomial_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ Finset.Ioc 0 X, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro n hn
      have hn₁ : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Finset.mem_Ioc.mp hn).1
      have hp : ‖(n : ℂ) ^ s‖ ≥ 1 := by
        rw [← Complex.ofReal_natCast,
          Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le hn₁)]
        exact Real.one_le_rpow hn₁ hs
      have hμ : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
      rw [norm_div, norm_mul]
      exact
        (div_le_one (zero_lt_one.trans_le hp)).mpr
          ((mul_le_mul (χ.norm_le_one _) hμ (norm_nonneg _) zero_le_one).trans (by rwa [one_mul]))
    _ = _ := by simp only [Finset.sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul, mul_one]

/-- At a nonprincipal zero, remove the possible gamma pole by taking the
divided difference of the translated L-function and shifting gamma by one. -/
noncomputable def cglRegularProduct {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (P : ℂ → ℂ)
    (Y : ℝ) (ρ z : ℂ) : ℂ :=
  Complex.Gamma (z + 1) * ((Y : ℂ) ^ z * (P (ρ + z) * dslope (fun w ↦ χ.LFunction (ρ + w)) 0 z))

/-- The regularized integrand is holomorphic for real part greater than -1.
The divided difference is entire for a nonprincipal character. -/
theorem cgl_regular_product_differentiable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (P : ℂ → ℂ) (hP : Differentiable ℂ P) {Y : ℝ} (hY : 0 < Y) (ρ : ℂ) {z : ℂ}
    (hz : -1 < z.re) : DifferentiableAt ℂ (cglRegularProduct χ P Y ρ) z := by
  have ha (c : ℂ) : Differentiable ℂ (fun w : ℂ ↦ c + w) :=
    (differentiable_const c).add differentiable_id
  have hL : Differentiable ℂ (fun w ↦ χ.LFunction (ρ + w)) :=
    (DirichletCharacter.differentiable_LFunction hχ).comp (ha ρ)
  have hs := ((hL.analyticAt z).dslope 0).differentiableAt
  have hg : DifferentiableAt ℂ (fun w ↦ Complex.Gamma (w + 1)) z := by
    apply
      (Complex.differentiableAt_Gamma _ ?_).comp z
        (differentiableAt_id.add (differentiableAt_const (1 : ℂ)))
    intro m he
    change z + 1 = -(m : ℂ) at he
    have h := congrArg Complex.re he
    simp only [Complex.add_re, Complex.one_re, Complex.neg_re, Complex.natCast_re] at h
    linarith only [h, hz, Nat.cast_nonneg (α := ℝ) m]
  have hp := hP.comp (ha ρ)
  have hy : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY.ne'
  exact hg.mul ((differentiableAt_id.const_cpow (Or.inl hy)).mul ((hp z).mul hs))

/-- Away from the origin the regularized function equals the original
Mellin integrand at a zero of the ordinary Dirichlet L-function. -/
theorem cgl_regular_product_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (P : ℂ → ℂ) (Y : ℝ)
    {ρ z : ℂ} (hρ : χ.LFunction ρ = 0) (hz : z ≠ 0) :
    cglRegularProduct χ P Y ρ z =
      Complex.Gamma z * ((Y : ℂ) ^ z * (P (ρ + z) * χ.LFunction (ρ + z))) := by
  rw [cglRegularProduct, Complex.Gamma_add_one z hz, dslope_of_ne _ hz, slope_def_field]
  simp only [add_zero, hρ, sub_zero]
  rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, mul_assoc z, mul_div_cancel_left₀ _ hz]

/-- Adding one to a real square gives a positive denominator, so the vertical
decay weights and bin kernels are defined at every height. -/
private theorem cgl_kernel_denom_pos (t : ℝ) : 0 < 1 + t ^ 2 := by
  exact add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg t)

/-- The reciprocal quadratic kernel is nonnegative on the entire real line.
Invert the positive denominator to compare the bin and moment sums. -/
private theorem cgl_kernel_nonneg (t : ℝ) : 0 ≤ (1 + t ^ 2)⁻¹ := by
  exact inv_nonneg.mpr (cgl_kernel_denom_pos t).le

/-- A quadratic strip majorant makes the regularized vertical integrals
absolutely convergent. The ordinate has absolute value at most the complex norm. -/
theorem cgl_regular_product_integrable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (P : ℂ → ℂ) (hP : Differentiable ℂ P) {Y : ℝ} (hY : 0 < Y) (ρ : ℂ) {c B : ℝ} (hc : -1 < c)
    (hB : 0 ≤ B) (hb : ∀ z : ℂ, z.re = c → ‖cglRegularProduct χ P Y ρ z‖ ≤ B / (1 + ‖z‖ ^ 2)) :
    MeasureTheory.Integrable (fun t : ℝ ↦ cglRegularProduct χ P Y ρ ((c : ℂ) + t * Complex.I)) := by
  have hr (t : ℝ) : ((c : ℂ) + t * Complex.I).re = c := by
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  have hc' : Continuous (fun t : ℝ ↦ cglRegularProduct χ P Y ρ ((c : ℂ) + t * Complex.I)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact
      (cgl_regular_product_differentiable χ hχ P hP hY ρ
            (by simpa only [hr] using hc)).continuousAt.comp
        ((Complex.continuous_ofReal.mul continuous_const).const_add _).continuousAt
  refine
    (integrable_inv_one_add_sq.const_mul B).mono' hc'.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [← div_eq_mul_inv]
  let z : ℂ := (c : ℂ) + t * Complex.I
  have him : z.im = t := by
    simp only [z, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
  have hnorm : t ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [← him, ← sq_abs z.im]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) _
  exact
    (hb z (hr t)).trans
      (div_le_div_of_nonneg_left hB (cgl_kernel_denom_pos _) (add_le_add le_rfl hnorm))

private theorem cgl_lfunction_linear_bound {q : ℕ} [NeZero q] (hq : 1 < q)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    ‖χ.LFunction s‖ ≤ 1 + (q : ℝ) * (1 + ‖s‖ / s.re) := by
  have h := norm_partial_sub_LFunction_le hq hχ hs (M := 1) Nat.zero_lt_one
  have h' : ‖1 - χ.LFunction s‖ ≤ (q : ℝ) * (1 + ‖s‖ / s.re) := by
    simpa only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, map_one, Complex.one_cpow,
      mul_one, Real.one_rpow] using h
  have ht := norm_sub_le (1 : ℂ) (1 - χ.LFunction s)
  rw [sub_sub_cancel, norm_one] at ht
  exact ht.trans (add_le_add le_rfl h')

private theorem cgl_strip_abs_re_le {d c : ℝ} {z : ℂ} (hz : z.re ∈ Set.Icc d c) :
    |z.re| ≤ |d| + |c| :=
  abs_le.mpr
    ⟨by linarith only [hz.1, neg_abs_le d, abs_nonneg c], by
      linarith only [hz.2, le_abs_self c, abs_nonneg d]⟩

/-- The second Abel bound gives quadratic growth for the divided difference on the closed
positive translated strip at ordinates of absolute value at least one. -/
private theorem cgl_detector_slope_bound {q : ℕ} [NeZero q] (hq : 1 < q)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {ρ z : ℂ} (hρ : χ.LFunction ρ = 0) {d c : ℝ}
    (hr : 0 ≤ ρ.re + d) (hz : z.re ∈ Set.Icc d c) (ht : 1 ≤ |z.im|) :
    let P := ‖ρ‖ + |d| + |c| + 1
    ‖dslope (fun w ↦ χ.LFunction (ρ + w)) 0 z‖ ≤
      (q + 2 * (q : ℝ) ^ 2 * (P * (P + 1))) * |z.im| ^ 2 := by
  let t := |z.im|
  let P := ‖ρ‖ + |d| + |c| + 1
  have hnorm : ‖ρ + z‖ ≤ P * t := by
    have hz' :=
      (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add (cgl_strip_abs_re_le hz) le_rfl)
    have hP : 0 ≤ ‖ρ‖ + |d| + |c| :=
      add_nonneg (add_nonneg (norm_nonneg _) (abs_nonneg _)) (abs_nonneg _)
    exact
      ((norm_add_le ρ z).trans (add_le_add le_rfl hz')).trans
        (by linarith only [mul_nonneg hP (sub_nonneg.mpr ht)])
  have hnorm' : ‖ρ + z + 1‖ ≤ (P + 1) * t := by
    have h := (norm_add_le (ρ + z) 1).trans (add_le_add hnorm (norm_one (α := ℂ)).le)
    rw [add_mul, one_mul]
    exact h.trans (add_le_add le_rfl ht)
  have hreal : 0 ≤ (ρ + z).re := by
    rw [Complex.add_re]
    exact hr.trans (add_le_add le_rfl hz.1)
  have hL := DirichletL.norm_lFunction_le_second_abel hq hχ hreal
  have ht₂ : 1 ≤ t ^ 2 := one_le_pow₀ ht
  have hL' : ‖χ.LFunction (ρ + z)‖ ≤ (q + 2 * (q : ℝ) ^ 2 * (P * (P + 1))) * t ^ 2 := by
    have hprod := mul_le_mul hnorm hnorm' (norm_nonneg _) ((norm_nonneg _).trans hnorm)
    have hcoeff : 0 ≤ 2 * (q : ℝ) ^ 2 := mul_nonneg zero_le_two (sq_nonneg _)
    calc
      _ ≤ (q : ℝ) + ‖ρ + z‖ * ‖ρ + z + 1‖ * (2 * (q : ℝ) ^ 2) := hL
      _ ≤ (q : ℝ) * t ^ 2 + (P * t * ((P + 1) * t)) * (2 * (q : ℝ) ^ 2) :=
        add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg q) ht₂)
          (mul_le_mul_of_nonneg_right hprod hcoeff)
      _ = _ := by ring
  have hzn : 1 ≤ ‖z‖ := ht.trans (Complex.abs_im_le_norm _)
  rw [dslope_of_ne _ (norm_pos_iff.mp (zero_lt_one.trans_le hzn)), slope_def_field]
  simp only [add_zero, hρ, sub_zero, norm_div]
  exact (div_le_self (norm_nonneg _) hzn).trans hL'

/-- On a strip with nonnegative translated real parts, the regularized integrand has a quadratic
majorant. The second Abel bound and the fourth-order gamma bound give decay at large ordinate.
Compactness covers the bounded part of the strip. -/
theorem cgl_regular_product_strip_bound_closed {q : ℕ} [NeZero q] (hq : 1 < q)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (P : ℂ → ℂ) (hP' : Differentiable ℂ P) {Y : ℝ}
    (hY : 1 ≤ Y) {ρ : ℂ} (hρ : χ.LFunction ρ = 0) {d c : ℝ} (hd : -1 < d) (hr : 0 ≤ ρ.re + d)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ z : ℂ, z.re ∈ Set.Icc d c → ‖P (ρ + z)‖ ≤ M) :
    ∃ B : ℝ,
      0 ≤ B ∧ ∀ z : ℂ, z.re ∈ Set.Icc d c → ‖cglRegularProduct χ P Y ρ z‖ ≤ B / (1 + ‖z‖ ^ 2) := by
  let C := |d| + |c| + 1
  have hC : 0 ≤ C := by exact add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
  let S := (Complex.re ⁻¹' Set.Icc d c) ∩ Metric.closedBall (0 : ℂ) C
  have hS : IsCompact S :=
    (isCompact_closedBall _ _).inter_left (isClosed_Icc.preimage Complex.continuous_re)
  have hcont : ContinuousOn (cglRegularProduct χ P Y ρ) S := by
    intro z hz
    exact
      (cgl_regular_product_differentiable χ hχ P hP' (zero_lt_one.trans_le hY) ρ
          (hd.trans_le hz.1.1)).continuousAt.continuousWithinAt
  obtain ⟨B₀, hB₀⟩ := hS.exists_bound_of_continuousOn hcont
  have hGamma : ContinuousOn Real.Gamma (Set.Icc (d + 5) (c + 5)) := by
    intro x hx
    exact
      (Real.differentiableAt_Gamma (s := x)
          (fun n h ↦ by
            linarith only [h, hx.1, hd,
              Nat.cast_nonneg (α := ℝ) n])).continuousAt.continuousWithinAt
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hGamma
  let R := ‖ρ‖ + |d| + |c| + 1
  let A := (q : ℝ) + 2 * (q : ℝ) ^ 2 * (R * (R + 1))
  let D := |B₁| * Y ^ c * M * A
  have hD : 0 ≤ D := by
    have hR : 0 ≤ R :=
      add_nonneg (add_nonneg (add_nonneg (norm_nonneg _) (abs_nonneg _)) (abs_nonneg _)) zero_le_one
    have hA : 0 ≤ A :=
      add_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _))
          (mul_nonneg hR (add_nonneg hR zero_le_one)))
    exact
      mul_nonneg
        (mul_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (zero_le_one.trans hY) _)) hM) hA
  let B := max (|B₀| * (1 + C ^ 2)) (D * (1 + C ^ 2))
  refine ⟨B, (mul_nonneg (abs_nonneg _) ((cgl_kernel_denom_pos _).le)).trans (le_max_left _ _), ?_⟩
  intro z hz
  have hzC :=
    (Complex.norm_le_abs_re_add_abs_im z).trans
      (add_le_add (cgl_strip_abs_re_le hz) (le_refl |z.im|))
  apply (le_div_iff₀ (cgl_kernel_denom_pos _)).mpr
  by_cases ht : 1 ≤ |z.im|
  · let t := |z.im|
    have ht₀ : 0 < t := zero_lt_one.trans_le ht
    have him : z.im ≠ 0 := abs_pos.mp ht₀
    have hG : ‖Complex.Gamma (z + 1)‖ ≤ |B₁| / t ^ 4 := by
      have h :=
        Analysis.norm_Gamma_le_im_fourth (s := z + 1)
          (by
            rw [Complex.add_re, Complex.one_re]; linarith only [hd, hz.1])
          (by simpa only [Complex.add_im, Complex.one_im, add_zero] using him)
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero,
        add_assoc, show (1 + 4 : ℝ) = 5 by norm_num only] at h
      rw [show t ^ 4 = z.im ^ 4 from by
          change |z.im| ^ 4 = z.im ^ 4
          rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, pow_mul, sq_abs]]
      have hreal : |Real.Gamma (z.re + 5)| ≤ B₁ := by
        simpa only [Real.norm_eq_abs] using
          hB₁ (z.re + 5) ⟨add_le_add hz.1 le_rfl, add_le_add hz.2 le_rfl⟩
      exact
        h.trans
          (div_le_div_of_nonneg_right ((le_abs_self _).trans (hreal.trans (le_abs_self B₁)))
            (Even.pow_nonneg (by decide : Even 4) _))
    have hYb : ‖(Y : ℂ) ^ z‖ ≤ Y ^ c := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le hY)]
      exact Real.rpow_le_rpow_of_exponent_le hY hz.2
    have hP := hbound z hz
    have hslope : ‖dslope (fun w ↦ χ.LFunction (ρ + w)) 0 z‖ ≤ A * t ^ 2 :=
      cgl_detector_slope_bound hq χ hχ hρ hr hz ht
    have hnorm : ‖cglRegularProduct χ P Y ρ z‖ ≤ D / t ^ 2 := by
      unfold cglRegularProduct
      simp only [norm_mul]
      refine
        (mul_le_mul hG
              (mul_le_mul hYb (mul_le_mul hP hslope (norm_nonneg _) hM)
                (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                (Real.rpow_nonneg (zero_le_one.trans hY) _))
              (mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
              (div_nonneg (abs_nonneg _) (pow_nonneg ht₀.le _))).trans_eq
          ?_
      dsimp only [D]
      rw [div_mul_eq_mul_div, ← mul_assoc M A, ← mul_assoc (Y ^ c) (M * A), ← mul_assoc |B₁|,
        show t ^ 4 = t ^ 2 * t ^ 2 by ring, mul_div_mul_right _ _ (pow_ne_zero _ ht₀.ne')]
      ring
    have hprod := mul_nonneg (add_nonneg (abs_nonneg d) (abs_nonneg c)) (sub_nonneg.mpr ht)
    have ht' : ‖z‖ ≤ C * t :=
      hzC.trans
        (by
          dsimp only [C, t]
          linarith only [hprod])
    have ht₂ : 1 ≤ t ^ 2 := one_le_pow₀ ht
    have hs : 1 + ‖z‖ ^ 2 ≤ (1 + C ^ 2) * t ^ 2 := by
      have h := pow_le_pow_left₀ (norm_nonneg _) ht' 2
      rw [mul_pow] at h
      nlinarith only [h, ht₂]
    refine
      ((mul_le_mul hnorm hs ((cgl_kernel_denom_pos _).le) (div_nonneg hD (sq_nonneg _))).trans_eq
            ?_).trans
        (le_max_right _ _)
    rw [mul_comm (1 + C ^ 2), ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ ht₀.ne')]
  · have hz' : ‖z‖ ≤ C := hzC.trans (add_le_add le_rfl (le_of_not_ge ht))
    have hm : z ∈ S := ⟨hz, by simpa only [Metric.mem_closedBall, dist_zero_right] using hz'⟩
    exact
      (mul_le_mul ((hB₀ z hm).trans (le_abs_self B₀))
            (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) hz' 2))
            ((cgl_kernel_denom_pos _).le) (abs_nonneg _)).trans
        (le_max_left _ _)

/-- On a closed strip with positive translated real parts, the regularized
detector has a quadratic majorant. At large ordinate the gamma recurrence
and the Abel bound on L control the divided difference. Compactness covers
the remaining bounded part of the strip. -/
theorem cgl_regular_product_strip_bound {q : ℕ} [NeZero q] (hq : 1 < q) (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (P : ℂ → ℂ) (hP' : Differentiable ℂ P) {Y : ℝ} (hY : 1 ≤ Y) {ρ : ℂ}
    (hρ : χ.LFunction ρ = 0) {d c : ℝ} (hd : -1 < d) (hr : 0 < ρ.re + d) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ z : ℂ, z.re ∈ Set.Icc d c → ‖P (ρ + z)‖ ≤ M) :
    ∃ B : ℝ,
      0 ≤ B ∧ ∀ z : ℂ, z.re ∈ Set.Icc d c → ‖cglRegularProduct χ P Y ρ z‖ ≤ B / (1 + ‖z‖ ^ 2) := by
  exact cgl_regular_product_strip_bound_closed hq χ hχ P hP' hY hρ hd hr.le hM hbound

/-- Move the vertical gamma integral between two nonzero lines through a strip
with a quadratic bound for the regularized integrand. -/
theorem cgl_product_shift_of_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (P : ℂ → ℂ) (hP : Differentiable ℂ P) {Y c d : ℝ} (hY : 0 < Y) (hc : 0 < c) (hd : -1 < d)
    (hd₀ : d < 0) {ρ : ℂ} (hρ : χ.LFunction ρ = 0) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ z : ℂ, z.re ∈ Set.Icc d c → ‖cglRegularProduct χ P Y ρ z‖ ≤ B / (1 + ‖z‖ ^ 2)) :
    let F := fun z ↦ Complex.Gamma z * ((Y : ℂ) ^ z * (P (ρ + z) * χ.LFunction (ρ + z)))
    Analysis.inverseMellin F c 1 = Analysis.inverseMellin F d 1 := by
  dsimp only
  have he : d ≤ c := hd₀.le.trans hc.le
  have hdiff (z : ℂ) (hz : z.re ∈ Set.Icc d c) : DifferentiableAt ℂ (cglRegularProduct χ P Y ρ) z :=
    cgl_regular_product_differentiable χ hχ P hP hY ρ (hd.trans_le hz.1)
  have hi (x : ℝ) (hx : x ∈ Set.Icc d c) :
    MeasureTheory.Integrable (fun t : ℝ ↦ cglRegularProduct χ P Y ρ ((x : ℂ) + t * Complex.I)) :=
    cgl_regular_product_integrable χ hχ P hP hY ρ (hd.trans_le hx.1) hB
      (fun z hz ↦ hb z (hz.symm ▸ hx))
  have hshift :=
    Rectangles.vertical_integral_eq_of_closed_strip hdiff (Set.right_mem_Icc.mpr he)
      (Set.left_mem_Icc.mpr he) hB hb hi
  have hline {x : ℝ} (hx : x ≠ 0) (t : ℝ) :
    cglRegularProduct χ P Y ρ ((x : ℂ) + Complex.I * t) =
      Complex.Gamma ((x : ℂ) + Complex.I * t) *
        ((Y : ℂ) ^ ((x : ℂ) + Complex.I * t) *
          (P (ρ + ((x : ℂ) + Complex.I * t)) * χ.LFunction (ρ + ((x : ℂ) + Complex.I * t)))) := by
    apply cgl_regular_product_eq χ P Y hρ
    intro h
    have h' := congrArg Complex.re h
    exact
      hx
        (by
          simpa only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, Complex.zero_re, zero_mul, mul_zero, sub_zero,
            add_zero] using h')
  simp only [mul_comm _ Complex.I, hline hc.ne', hline hd₀.ne] at hshift
  unfold Analysis.inverseMellin
  simp only [Complex.ofReal_one, Complex.one_cpow, mul_one, hshift]

/-- At a nonprincipal zero, remove the possible gamma pole by taking the
divided difference of the translated L-function and shifting gamma by one. -/
noncomputable def cglRegularDetector {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (X : ℕ) (Y : ℝ)
    (ρ z : ℂ) : ℂ :=
  Complex.Gamma (z + 1) *
    ((Y : ℂ) ^ z * (cglMobiusPolynomial χ X (ρ + z) * dslope (fun w ↦ χ.LFunction (ρ + w)) 0 z))

/-- The regularized integrand is holomorphic for real part greater than -1.
The divided difference is entire for a nonprincipal character. -/
theorem cgl_regular_detector_differentiable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (X : ℕ) {Y : ℝ} (hY : 0 < Y) (ρ : ℂ) {z : ℂ} (hz : -1 < z.re) :
    DifferentiableAt ℂ (cglRegularDetector χ X Y ρ) z := by
  exact
    cgl_regular_product_differentiable χ hχ (cglMobiusPolynomial χ X)
      (cgl_mobius_poly_differentiable χ X) hY ρ hz

/-- Away from the origin the regularized function equals the original
Mellin integrand at a zero of the ordinary Dirichlet L-function. -/
theorem cgl_regular_detector_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (X : ℕ) (Y : ℝ)
    {ρ z : ℂ} (hρ : χ.LFunction ρ = 0) (hz : z ≠ 0) :
    cglRegularDetector χ X Y ρ z =
      Complex.Gamma z *
        ((Y : ℂ) ^ z * (cglMobiusPolynomial χ X (ρ + z) * χ.LFunction (ρ + z))) := by
  exact cgl_regular_product_eq χ (cglMobiusPolynomial χ X) Y hρ hz

/-- A quadratic strip majorant makes the regularized vertical integrals
absolutely convergent. The ordinate has absolute value at most the complex norm. -/
theorem cgl_regular_detector_integrable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (X : ℕ) {Y : ℝ} (hY : 0 < Y) (ρ : ℂ) {c B : ℝ} (hc : -1 < c) (hB : 0 ≤ B)
    (hb : ∀ z : ℂ, z.re = c → ‖cglRegularDetector χ X Y ρ z‖ ≤ B / (1 + ‖z‖ ^ 2)) :
    MeasureTheory.Integrable
      (fun t : ℝ ↦ cglRegularDetector χ X Y ρ ((c : ℂ) + t * Complex.I)) := by
  exact
    cgl_regular_product_integrable χ hχ (cglMobiusPolynomial χ X)
      (cgl_mobius_poly_differentiable χ X) hY ρ hc hB hb

/-- On a closed strip with positive translated real parts, the regularized
detector has a quadratic majorant. At large ordinate the gamma recurrence
and the Abel bound on L control the divided difference. Compactness covers
the remaining bounded part of the strip. -/
theorem cgl_regular_detector_strip_bound {q : ℕ} [NeZero q] (hq : 1 < q)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (X : ℕ) {Y : ℝ} (hY : 1 ≤ Y) {ρ : ℂ}
    (hρ : χ.LFunction ρ = 0) {d c : ℝ} (hd : -1 < d) (hr : 0 < ρ.re + d) :
    ∃ B : ℝ,
      0 ≤ B ∧ ∀ z : ℂ, z.re ∈ Set.Icc d c → ‖cglRegularDetector χ X Y ρ z‖ ≤ B / (1 + ‖z‖ ^ 2) := by
  apply
    cgl_regular_product_strip_bound hq χ hχ (cglMobiusPolynomial χ X)
      (cgl_mobius_poly_differentiable χ X) hY hρ hd hr (Nat.cast_nonneg X)
  intro z hz
  apply cgl_mobius_polynomial_norm_le
  rw [Complex.add_re]
  exact (hr.trans_le (add_le_add le_rfl hz.1)).le

/-- At a nonprincipal zero, shift the smoothed inverse Mellin integral to
a line to the left of the origin. A quadratic strip majorant controls the
limits of the Cauchy rectangles after the gamma pole has been removed. -/
private theorem cgl_mobius_shifted_line_of_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (X : ℕ) {Y c d : ℝ} (hY : 0 < Y) (hc : 0 < c) (hd : -1 < d) (hd₀ : d < 0) {ρ : ℂ}
    (hρ : χ.LFunction ρ = 0) (hr : 1 < ρ.re + c) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ z : ℂ, z.re ∈ Set.Icc d c → ‖cglRegularDetector χ X Y ρ z‖ ≤ B / (1 + ‖z‖ ^ 2)) :
    (∑' n, cglMobiusTerm χ X Y ρ n) =
      Analysis.inverseMellin
        (fun z ↦
          Complex.Gamma z * ((Y : ℂ) ^ z * (cglMobiusPolynomial χ X (ρ + z) * χ.LFunction (ρ + z))))
        d 1 := by
  rw [← cgl_mobius_right_line χ X hY hc hr]
  exact
    cgl_product_shift_of_bound χ hχ (cglMobiusPolynomial χ X) (cgl_mobius_poly_differentiable χ X)
      hY hc hd hd₀ hρ hB hb

/-- Shift the smoothed inverse Mellin integral across the origin whenever
the translated strip remains in the positive half-plane. The strip majorant
follows from the Abel estimate and gamma decay. -/
theorem cgl_mobius_shifted_line {q : ℕ} [NeZero q] (hq : 1 < q) (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (X : ℕ) {Y c d : ℝ} (hY : 1 ≤ Y) (hc : 0 < c) (hd : -1 < d) (hd₀ : d < 0) {ρ : ℂ}
    (hρ : χ.LFunction ρ = 0) (hr : 1 < ρ.re + c) (hl : 0 < ρ.re + d) :
    (∑' n, cglMobiusTerm χ X Y ρ n) =
      Analysis.inverseMellin
        (fun z ↦
          Complex.Gamma z * ((Y : ℂ) ^ z * (cglMobiusPolynomial χ X (ρ + z) * χ.LFunction (ρ + z))))
        d 1 := by
  obtain ⟨B, hB, hb⟩ := cgl_regular_detector_strip_bound hq χ hχ X hY hρ hd hl
  exact cgl_mobius_shifted_line_of_bound χ hχ X (zero_lt_one.trans_le hY) hc hd hd₀ hρ hr hB hb

/-- A completed zero yields a zero of the ordinary L-function, including
when the gamma factor is evaluated by its totalized definition. -/
theorem cgl_lfunction_zero_of_completed {q : ℕ} [NeZero q] (hq : 1 < q) (χ : DirichletCharacter ℂ q)
    {ρ : ℂ} (hρ : χ.completedLFunction ρ = 0) : χ.LFunction ρ = 0 := by
  rw [χ.LFunction_eq_completed_div_gammaFactor ρ (Or.inr (ne_of_gt hq)), hρ, zero_div]

/-- Bound the smoothed sum by the absolute integral on the shifted line.
An absolute integral at most π/2 supplies the small-sum test for class I. -/
theorem cgl_mobius_small_of_left_line {q : ℕ} [NeZero q] (hq : 1 < q) (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (X : ℕ) {Y c d : ℝ} (hY : 1 ≤ Y) (hc : 0 < c) (hd : -1 < d) (hd₀ : d < 0) {ρ : ℂ}
    (hρ : χ.completedLFunction ρ = 0) (hr : 1 < ρ.re + c) (hl : 0 < ρ.re + d)
    (hleft : (∫ t : ℝ, ‖cglRegularDetector χ X Y ρ ((d : ℂ) + Complex.I * t)‖) ≤ Real.pi / 2) :
    ‖∑' n, cglMobiusTerm χ X Y ρ n‖ ≤ 1 / 4 := by
  have hL := cgl_lfunction_zero_of_completed hq χ hρ
  rw [cgl_mobius_shifted_line hq χ hχ X hY hc hd hd₀ hL hr hl]
  unfold Analysis.inverseMellin
  simp only [Complex.ofReal_one, Complex.one_cpow, mul_one, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (one_div_nonneg.mpr (mul_nonneg zero_le_two Real.pi_pos.le))]
  have he (t : ℝ) : ((d : ℂ) + Complex.I * t) ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    exact
      hd₀.ne
        (by
          simpa only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, Complex.zero_re, zero_mul, mul_zero, sub_zero,
            add_zero] using h')
  simp_rw [← cgl_regular_detector_eq χ X Y hL (he _)]
  refine
    (mul_le_mul_of_nonneg_left ((MeasureTheory.norm_integral_le_integral_norm _).trans hleft)
          (one_div_nonneg.mpr (mul_nonneg zero_le_two Real.pi_pos.le))).trans_eq
      ?_
  rw [← div_div, ← mul_div_assoc, div_mul_cancel₀ _ Real.pi_ne_zero]
  norm_num only

/-- For zeros to the right of the critical line with real part at most one,
the line through the critical point of the translated argument is admissible.
An absolute integral at most π/2 on that line gives the class-I cutoff. -/
theorem cgl_mobius_small_of_critical_line {q : ℕ} [NeZero q] (hq : 1 < q)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (X : ℕ) {Y : ℝ} (hY : 1 ≤ Y) {ρ : ℂ}
    (hρ : χ.completedLFunction ρ = 0) (hρ₁ : 1 / 2 < ρ.re) (hρ₂ : ρ.re ≤ 1)
    (hleft :
      (∫ t : ℝ, ‖cglRegularDetector χ X Y ρ (((1 / 2 - ρ.re : ℝ) : ℂ) + Complex.I * t)‖) ≤
        Real.pi / 2) :
    ‖∑' n, cglMobiusTerm χ X Y ρ n‖ ≤ 1 / 4 := by
  exact
    cgl_mobius_small_of_left_line hq χ hχ X hY (c := 1) (by norm_num only) (by linarith only [hρ₂])
      (by linarith only [hρ₁]) hρ (by linarith only [hρ₁]) (by linarith only) hleft

/-- On the shifted critical line the absolute integrand is the product of
the gamma weight, the scale power and the absolute mollified L-value. -/
theorem cgl_critical_detector_norm {q : ℕ} [NeZero q] (hq : 1 < q) (χ : DirichletCharacter ℂ q)
    (X : ℕ) {Y : ℝ} (hY : 0 < Y) {ρ : ℂ} (hρ : χ.completedLFunction ρ = 0) (hρ₁ : 1 / 2 < ρ.re)
    (t : ℝ) :
    let z : ℂ := ((1 / 2 - ρ.re : ℝ) : ℂ) + Complex.I * t
    let s : ℂ := ⟨1 / 2, ρ.im + t⟩
    ‖cglRegularDetector χ X Y ρ z‖ =
      ‖Complex.Gamma z‖ * (Y ^ (1 / 2 - ρ.re) * ‖cglMobiusPolynomial χ X s * χ.LFunction s‖) := by
  intro z s
  have hre : z.re = 1 / 2 - ρ.re := by
    simp only [z, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, add_zero]
  have hne : z ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    rw [hre, Complex.zero_re] at h'
    linarith only [h', hρ₁]
  have he : ρ + z = s := by
    apply Complex.ext
    · simp only [Complex.add_re, hre, s]
      ring
    · simp only [z, s, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, one_mul, zero_add]
  rw [cgl_regular_detector_eq χ X Y (cgl_lfunction_zero_of_completed hq χ hρ) hne, he, norm_mul,
    norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hY, hre]

/-- The gamma weight has a uniform fourth-power tail on a closed negative
strip strictly between its first two poles. Two recurrences reduce the
large-ordinate bound to the quadratic estimate in the positive half-plane. -/
theorem cgl_gamma_negative_strip_bound {d c : ℝ} (hd : -1 < d) (hc : c < 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ z : ℂ, z.re ∈ Set.Icc d c → ‖Complex.Gamma z‖ ≤ B / (1 + z.im ^ 2) ^ 2 := by
  let S := (Complex.re ⁻¹' Set.Icc d c) ∩ Metric.closedBall (0 : ℂ) (|d| + |c| + 1)
  have hS : IsCompact S :=
    (isCompact_closedBall _ _).inter_left (isClosed_Icc.preimage Complex.continuous_re)
  have hcont : ContinuousOn Complex.Gamma S := by
    intro z hz
    apply (Complex.continuousAt_Gamma z ?_).continuousWithinAt
    intro n hn
    have h := congrArg Complex.re hn
    simp only [Complex.neg_re, Complex.natCast_re] at h
    by_cases hn₀ : n = 0
    · subst n
      simp only [Nat.cast_zero, neg_zero] at h
      linarith only [h, hz.1.2, hc]
    · have hn₁ : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn₀)
      linarith only [h, hz.1.1, hd, hn₁]
  obtain ⟨E, hE⟩ := hS.exists_bound_of_continuousOn hcont
  have hGamma : ContinuousOn Real.Gamma (Set.Icc (d + 4) (c + 4)) := by
    intro x hx
    exact
      (Real.differentiableAt_Gamma (s := x)
          (fun n h ↦ by
            linarith only [h, hx.1, hd,
              Nat.cast_nonneg (α := ℝ) n])).continuousAt.continuousWithinAt
  obtain ⟨F, hF⟩ := isCompact_Icc.exists_bound_of_continuousOn hGamma
  refine
    ⟨4 * (|E| + |F| + 1),
      mul_pos (by norm_num only)
        (add_pos_of_nonneg_of_pos (add_nonneg (abs_nonneg _) (abs_nonneg _)) zero_lt_one),
      ?_⟩
  intro z hz
  apply (le_div_iff₀ (pow_pos (cgl_kernel_denom_pos _) _)).mpr
  by_cases ht : |z.im| ≤ 1
  · have hn := (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add (cgl_strip_abs_re_le hz) ht)
    have hz' : z ∈ S := ⟨hz, by simpa only [Metric.mem_closedBall, dist_zero_right] using hn⟩
    have h := (hE z hz').trans (le_abs_self E)
    have hpow : (1 + z.im ^ 2) ^ 2 ≤ 4 := by
      have h' := pow_le_pow_left₀ (abs_nonneg _) ht 2
      rw [sq_abs, one_pow] at h'
      exact
        (pow_le_pow_left₀ ((cgl_kernel_denom_pos _).le)
              (show 1 + z.im ^ 2 ≤ 2 by linarith only [h']) 2).trans_eq
          (by norm_num only)
    exact
      (mul_le_mul h hpow (sq_nonneg _) (abs_nonneg _)).trans
        (by linarith only [abs_nonneg E, abs_nonneg F])
  · have ht₁ := le_of_lt (lt_of_not_ge ht)
    have him : z.im ≠ 0 := abs_pos.mp (zero_lt_one.trans_le ht₁)
    have hz₀ : z ≠ 0 := fun h ↦ him (by simpa only [Complex.zero_im] using congrArg Complex.im h)
    have hz₁ : z + 1 ≠ 0 := fun h ↦
      him
        (by
          simpa only [Complex.add_im, Complex.one_im, add_zero, Complex.zero_im] using
            congrArg Complex.im h)
    have he : Complex.Gamma (z + 2) = (z + 1) * (z * Complex.Gamma z) := by
      rw [show z + 2 = (z + 1) + 1 by ring, Complex.Gamma_add_one _ hz₁,
        Complex.Gamma_add_one _ hz₀]
    have hG :=
      Analysis.norm_Gamma_le_im_sq (s := z + 2)
        (by
          rw [Complex.add_re, show (2 : ℂ).re = 2 from rfl]; linarith only [hz.1, hd])
        (by simpa only [Complex.add_im, show (2 : ℂ).im = 0 from rfl, add_zero] using him)
    rw [he, norm_mul, norm_mul] at hG
    have hΓ : Real.Gamma (z.re + 4) ≤ |F| := by
      have h : |Real.Gamma (z.re + 4)| ≤ F := by
        simpa only [Real.norm_eq_abs] using
          hF (z.re + 4) ⟨add_le_add hz.1 le_rfl, add_le_add hz.2 le_rfl⟩
      exact (le_abs_self _).trans (h.trans (le_abs_self _))
    simp only [Complex.add_re, show (2 : ℂ).re = 2 from rfl, Complex.add_im,
      show (2 : ℂ).im = 0 from rfl, add_zero, add_assoc,
      show (2 + 2 : ℝ) = 4 by norm_num only] at hG
    have hΓ' := hG.trans (div_le_div_of_nonneg_right hΓ (sq_nonneg _))
    have hnorm := Complex.abs_im_le_norm (z + 1)
    rw [Complex.add_im, Complex.one_im, add_zero] at hnorm
    have hmul := mul_le_mul hnorm (Complex.abs_im_le_norm z) (abs_nonneg _) (norm_nonneg _)
    rw [← sq, sq_abs] at hmul
    have hdecay : ‖Complex.Gamma z‖ * z.im ^ 4 ≤ |F| := by
      have h := mul_le_mul_of_nonneg_right hmul (norm_nonneg (Complex.Gamma z))
      rw [mul_assoc] at h
      have hh := (le_div_iff₀ (sq_pos_of_ne_zero him)).mp (h.trans hΓ')
      linarith only [hh]
    have hsq : 1 ≤ z.im ^ 2 := by
      simpa only [one_pow, sq_abs] using pow_le_pow_left₀ zero_le_one ht₁ 2
    have hpow : (1 + z.im ^ 2) ^ 2 ≤ 4 * z.im ^ 4 := by
      have h :=
        pow_le_pow_left₀ ((cgl_kernel_denom_pos _).le)
          (show 1 + z.im ^ 2 ≤ 2 * z.im ^ 2 by linarith only [hsq]) 2
      exact h.trans_eq (by ring)
    calc
      _ ≤ ‖Complex.Gamma z‖ * (4 * z.im ^ 4) := mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
      _ ≤ 4 * |F| := by linarith only [hdecay]
      _ ≤ _ := by linarith only [abs_nonneg E, abs_nonneg F]

/-- Critical-line energy weighted by a fourth-power tail about a zero.
This is the local quantity that the class-II test forces to be large. -/
noncomputable def cglCriticalEnergy {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (X : ℕ)
    (y : ℝ) : ℝ :=
  ∫ t : ℝ,
    (1 + t ^ 2)⁻¹ ^ 2 * ‖cglMobiusPolynomial χ X ⟨1 / 2, y + t⟩ * χ.LFunction ⟨1 / 2, y + t⟩‖ ^ 2

/-- A squared reciprocal weight absorbs one quadratic growth factor.
Cancel one nonzero denominator to compare both critical moments with the same kernel. -/
private theorem cgl_kernel_absorb (t C : ℝ) :
    (1 + t ^ 2)⁻¹ ^ 2 * (C ^ 2 * (2 * (1 + t ^ 2))) = 2 * C ^ 2 * (1 + t ^ 2)⁻¹ := by
  rw [sq ((1 + t ^ 2)⁻¹), mul_assoc, ← mul_assoc (C ^ 2), mul_comm (C ^ 2 * 2), ←
    mul_assoc (1 + t ^ 2)⁻¹ (1 + t ^ 2), inv_mul_cancel₀ (cgl_kernel_denom_pos t).ne']
  ring

private theorem cgl_critical_energy_integrable {q : ℕ} [NeZero q] (hq : 1 < q)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (X : ℕ) (y : ℝ) :
    MeasureTheory.Integrable
      (fun t : ℝ ↦
        (1 + t ^ 2)⁻¹ ^ 2 *
          ‖cglMobiusPolynomial χ X ⟨1 / 2, y + t⟩ * χ.LFunction ⟨1 / 2, y + t⟩‖ ^ 2) := by
  let C : ℝ := (X : ℝ) * (1 + q * (2 + 2 * |y|))
  have hC : 0 ≤ C := by
    exact
      mul_nonneg (Nat.cast_nonneg _)
        (add_nonneg zero_le_one
          (mul_nonneg (Nat.cast_nonneg _)
            (add_nonneg zero_le_two (mul_nonneg zero_le_two (abs_nonneg _)))))
  let s (t : ℝ) : ℂ := (1 / 2 : ℂ) + Complex.I * ((y + t : ℝ) : ℂ)
  have hs (t : ℝ) : s t = ⟨1 / 2, y + t⟩ := by
    dsimp only [s]
    rw [mul_comm Complex.I, ← Complex.ofReal_one, ← Complex.ofReal_ofNat, ← Complex.ofReal_div]
    exact Complex.re_add_im ⟨1 / 2, y + t⟩
  have hcont : Continuous s := by
    dsimp only [s]; fun_prop
  have hm :
    Continuous
      (fun t : ℝ ↦
        (1 + t ^ 2)⁻¹ ^ 2 * ‖cglMobiusPolynomial χ X (s t) * χ.LFunction (s t)‖ ^ 2) := by
    have hp := (cgl_mobius_poly_differentiable χ X).continuous.comp hcont
    have hL := (DirichletCharacter.differentiable_LFunction hχ).continuous.comp hcont
    have hw : Continuous (fun t : ℝ ↦ (1 + t ^ 2)⁻¹ ^ 2) := by
      have hh : Continuous (fun t : ℝ ↦ 1 + t ^ 2) := continuous_const.add (continuous_id.pow 2)
      exact (hh.inv₀ (fun t ↦ (cgl_kernel_denom_pos _).ne')).pow 2
    exact hw.mul ((hp.mul hL).norm.pow 2)
  simp_rw [← hs]
  refine
    (integrable_inv_one_add_sq.const_mul (2 * C ^ 2)).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ ?_)
  have hr : (s t).re = 1 / 2 := by rw [hs]
  have hnorm : ‖s t‖ ≤ 1 / 2 + |y| + |t| := by
    have h := Complex.norm_le_abs_re_add_abs_im (s t)
    rw [hr, hs, abs_of_nonneg (by norm_num only : (0 : ℝ) ≤ 1 / 2)] at h
    rw [hs]
    exact
      h.trans
        (by
          change (1 : ℝ) / 2 + |y + t| ≤ 1 / 2 + |y| + |t|
          rw [add_assoc]
          exact add_le_add le_rfl (abs_add_le y t))
  have hqh : 0 ≤ (q : ℝ) := Nat.cast_nonneg _
  have hL :=
    cgl_lfunction_linear_bound hq χ hχ (s := s t)
      (by
        rw [hr]; norm_num only)
  have hL' : ‖χ.LFunction (s t)‖ ≤ (1 + q * (2 + 2 * |y|)) * (1 + |t|) := by
    rw [hr] at hL
    have h₁ := mul_nonneg hqh (sub_nonneg.mpr hnorm)
    have h₂ := mul_nonneg hqh (mul_nonneg (abs_nonneg y) (abs_nonneg t))
    exact hL.trans (by nlinarith only [h₁, h₂, abs_nonneg t])
  have hp :=
    cgl_mobius_polynomial_norm_le χ X (s := s t)
      (by
        rw [hr]; norm_num only)
  have hf : ‖cglMobiusPolynomial χ X (s t) * χ.LFunction (s t)‖ ≤ C * (1 + |t|) := by
    rw [norm_mul]
    exact
      (mul_le_mul hp hL' (norm_nonneg _) (Nat.cast_nonneg _)).trans_eq
        (by
          dsimp only [C]; ring)
  have hsquare : (1 + |t|) ^ 2 ≤ 2 * (1 + t ^ 2) := by
    have ht := sq_nonneg (|t| - 1)
    rw [show (|t| - 1) ^ 2 = |t| ^ 2 - 2 * |t| + 1 by ring, sq_abs] at ht
    rw [show (1 + |t|) ^ 2 = |t| ^ 2 + 2 * |t| + 1 by ring, sq_abs]
    linarith only [ht]
  have hsq :
    ‖cglMobiusPolynomial χ X (s t) * χ.LFunction (s t)‖ ^ 2 ≤ C ^ 2 * (2 * (1 + t ^ 2)) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) hf 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hsquare (sq_nonneg _)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (norm_nonneg _) _))]
  refine (mul_le_mul_of_nonneg_left hsq (sq_nonneg _)).trans_eq ?_
  exact cgl_kernel_absorb t C

/-- Class-II zeros force a critical-line energy of size at least
a constant times `Y^(2*(σ-1/2))`. The constant is uniform across ordinates,
characters and the mollifier length. -/
theorem cgl_class_two_energy_lower :
    ∃ B : ℝ,
      0 < B ∧
        ∀ {q : ℕ} [NeZero q] (_hq : 1 < q) (χ : DirichletCharacter ℂ q) (_hχ : χ ≠ 1) (X : ℕ)
          {Y σ : ℝ} (_hY : 1 ≤ Y) (_hσ : 17 / 30 ≤ σ) {ρ : ℂ} (_hσρ : σ ≤ ρ.re) (_hρ₁ : ρ.re ≤ 1)
          (_hρ : χ.completedLFunction ρ = 0)
          (_hleft :
            Real.pi / 2 <
              ∫ t : ℝ, ‖cglRegularDetector χ X Y ρ (((1 / 2 - ρ.re : ℝ) : ℂ) + Complex.I * t)‖),
          Real.pi * (Y ^ (σ - 1 / 2) / (2 * B)) ^ 2 < cglCriticalEnergy χ X ρ.im := by
  obtain ⟨B, hB, hΓ⟩ :=
    cgl_gamma_negative_strip_bound (d := -1 / 2) (c := -1 / 15) (by norm_num only)
      (by norm_num only)
  refine ⟨B, hB, ?_⟩
  intro q _ hq χ hχ X Y σ hY hσ ρ hσρ hρ₁ hρ hleft
  let d : ℝ := 1 / 2 - ρ.re
  let g (t : ℝ) := ‖cglRegularDetector χ X Y ρ ((d : ℂ) + Complex.I * t)‖
  let w (t : ℝ) := (1 + t ^ 2)⁻¹ ^ 2
  let f (t : ℝ) := ‖cglMobiusPolynomial χ X ⟨1 / 2, ρ.im + t⟩ * χ.LFunction ⟨1 / 2, ρ.im + t⟩‖
  let a := Y ^ (σ - 1 / 2) / (2 * B)
  have hY₀ := zero_lt_one.trans_le hY
  have ha : 0 < a := div_pos (Real.rpow_pos_of_pos hY₀ _) (mul_pos zero_lt_two hB)
  have hd : -1 < d := by
    dsimp only [d]; linarith only [hρ₁]
  obtain ⟨D, hD, hbound⟩ :=
    cgl_regular_detector_strip_bound hq χ hχ X hY (cgl_lfunction_zero_of_completed hq χ hρ) (c := d)
      hd
      (by
        dsimp only [d]; linarith only)
  have hg : MeasureTheory.Integrable g := by
    have hi :=
      (cgl_regular_detector_integrable χ hχ X hY₀ ρ hd hD (fun z hz ↦ hbound z ⟨hz.ge, hz.le⟩)).norm
    simpa only [g, mul_comm _ Complex.I] using hi
  have hwle (t : ℝ) : w t ≤ (1 + t ^ 2)⁻¹ := by
    dsimp only [w]
    rw [sq]
    exact
      mul_le_of_le_one_right (cgl_kernel_nonneg _)
        (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg t)))
  have hw : MeasureTheory.Integrable w := by
    have hc : Continuous w := by
      dsimp only [w]
      have h : Continuous (fun t : ℝ ↦ 1 + t ^ 2) := continuous_const.add (continuous_id.pow 2)
      exact (h.inv₀ (fun t ↦ (cgl_kernel_denom_pos _).ne')).pow 2
    refine
      integrable_inv_one_add_sq.mono' hc.aestronglyMeasurable
        (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hwle t
  have hw' : (∫ t, w t) ≤ Real.pi := by
    rw [← integral_univ_inv_one_add_sq]
    exact MeasureTheory.integral_mono hw integrable_inv_one_add_sq hwle
  have hf := cgl_critical_energy_integrable hq χ hχ X ρ.im
  have hpt (t : ℝ) : (4 * a ^ 2) * g t ≤ a ^ 2 * w t + w t * f t ^ 2 := by
    let z : ℂ := (d : ℂ) + Complex.I * t
    have hzre : z.re = d := by
      simp only [z, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, add_zero]
    have hzim : z.im = t := by
      simp only [z, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, one_mul, zero_add]
    have hG :=
      hΓ z
        (by
          rw [hzre]; dsimp only [d]; constructor <;> linarith only [hσ, hσρ, hρ₁])
    rw [hzim, div_eq_mul_inv, ← inv_pow] at hG
    have hy : Y ^ d ≤ (Y ^ (σ - 1 / 2))⁻¹ := by
      rw [← Real.rpow_neg hY₀.le]
      exact
        Real.rpow_le_rpow_of_exponent_le hY
          (by
            dsimp only [d]; linarith only [hσρ])
    have hgf : g t ≤ (2 * a)⁻¹ * w t * f t := by
      dsimp only [g]
      rw [cgl_critical_detector_norm hq χ X hY₀ hρ (by linarith only [hσ, hσρ])]
      refine
        (mul_le_mul hG (mul_le_mul_of_nonneg_right hy (norm_nonneg _))
              (mul_nonneg (Real.rpow_nonneg hY₀.le _) (norm_nonneg _))
              (mul_nonneg hB.le (sq_nonneg _))).trans_eq
          ?_
      dsimp only [a, w, f]
      rw [← mul_div_assoc, mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0), inv_div,
        div_eq_mul_inv]
      ring
    refine (mul_le_mul_of_nonneg_left hgf (mul_nonneg (by norm_num only) (sq_nonneg _))).trans ?_
    have h2a : 2 * a ≠ 0 := (mul_pos zero_lt_two ha).ne'
    rw [show 4 * a ^ 2 * ((2 * a)⁻¹ * w t * f t) = w t * (2 * a * f t)
        by
        rw [show 4 * a ^ 2 = 2 * a * (2 * a) by ring, ← mul_assoc, ← mul_assoc,
          mul_assoc (2 * a) (2 * a), mul_inv_cancel₀ h2a]
        ring]
    have hsq := sq_nonneg (a - f t)
    exact
      (mul_le_mul_of_nonneg_left (show 2 * a * f t ≤ a ^ 2 + f t ^ 2 by nlinarith only [hsq])
            (show 0 ≤ w t from sq_nonneg _)).trans_eq
        (by ring)
  have hInt :=
    MeasureTheory.integral_mono (hg.const_mul (4 * a ^ 2)) ((hw.const_mul (a ^ 2)).add hf) hpt
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add' (hw.const_mul (a ^ 2)) hf,
    MeasureTheory.integral_const_mul] at hInt
  have hleft' : Real.pi / 2 < ∫ t, g t := hleft
  have hstrict :=
    mul_lt_mul_of_pos_left hleft' (mul_pos (by norm_num only : (0 : ℝ) < 4) (pow_pos ha 2))
  have hupper := mul_le_mul_of_nonneg_left hw' (sq_nonneg a)
  change Real.pi * a ^ 2 < ∫ t, w t * f t ^ 2
  nlinarith only [hInt, hstrict, hupper]

/-- Count indexed class-II occurrences by their total weighted critical-line
energy. A larger smoothing scale reduces the coefficient in this count. -/
theorem cgl_class_two_count :
    ∃ C : ℝ,
      0 < C ∧
        ∀ {q : ℕ} [NeZero q] (_hq : 1 < q) (S : Finset (DirichletCharacter ℂ q × ℂ × ℕ)) (X : ℕ)
          {Y σ : ℝ} (_hY : 1 ≤ Y) (_hσ : 17 / 30 ≤ σ)
          (_hS : ∀ o ∈ S, o.1 ≠ 1 ∧ σ ≤ o.2.1.re ∧ o.2.1.re ≤ 1 ∧ o.1.completedLFunction o.2.1 = 0)
          (_hleft :
            ∀ o ∈ S,
              Real.pi / 2 <
                ∫ t : ℝ,
                  ‖cglRegularDetector o.1 X Y o.2.1
                      (((1 / 2 - o.2.1.re : ℝ) : ℂ) + Complex.I * t)‖),
          (S.card : ℝ) ≤ C * Y ^ (1 - 2 * σ) * ∑ o ∈ S, cglCriticalEnergy o.1 X o.2.1.im := by
  obtain ⟨B, hB, hbound⟩ := cgl_class_two_energy_lower
  refine ⟨(2 * B) ^ 2 / Real.pi, div_pos (sq_pos_of_pos (mul_pos zero_lt_two hB)) Real.pi_pos, ?_⟩
  intro q _ hq S X Y σ hY hσ hS hleft
  let A := Real.pi * (Y ^ (σ - 1 / 2) / (2 * B)) ^ 2
  have hY₀ := zero_lt_one.trans_le hY
  have hA : 0 < A :=
    mul_pos Real.pi_pos
      (sq_pos_of_pos (div_pos (Real.rpow_pos_of_pos hY₀ _) (mul_pos zero_lt_two hB)))
  have hsum : (S.card : ℝ) * A ≤ ∑ o ∈ S, cglCriticalEnergy o.1 X o.2.1.im := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact
      Finset.sum_le_sum fun o ho ↦
        (hbound hq o.1 (hS o ho).1 X hY hσ (hS o ho).2.1 (hS o ho).2.2.1 (hS o ho).2.2.2
            (hleft o ho)).le
  have he : A⁻¹ = (2 * B) ^ 2 / Real.pi * Y ^ (1 - 2 * σ) := by
    dsimp only [A]
    rw [show 1 - 2 * σ = -((σ - 1 / 2) * 2) by ring, Real.rpow_neg hY₀.le, Real.rpow_mul hY₀.le,
      Real.rpow_two]
    rw [div_pow, mul_inv, inv_div, div_eq_mul_inv, div_eq_mul_inv]
    ring
  calc
    _ ≤ (∑ o ∈ S, cglCriticalEnergy o.1 X o.2.1.im) / A := (le_div_iff₀ hA).mpr hsum
    _ = _ := by rw [div_eq_mul_inv, he, mul_comm]

private theorem cgl_critical_L_norm_sq_le {q : ℕ} [NeZero q] (hq : 1 < q)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (y : ℝ) :
    ‖χ.LFunction (⟨1 / 2, y⟩ : ℂ)‖ ^ 2 ≤ 9 * (q * (2 + 2 * |y|) + 1) := by
  let s : ℂ := ⟨1 / 2, y⟩
  let v := (q : ℝ) * (1 + ‖s‖ / s.re)
  have hv : 0 < v := by
    dsimp only [v, s]
    exact
      mul_pos (Nat.cast_pos.mpr (Nat.zero_lt_one.trans hq))
        (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (norm_nonneg _) (by norm_num only)))
  have hN : 0 < ⌈v⌉₊ := Nat.ceil_pos.mpr hv
  have hL :=
    norm_LFunction_le_three_sqrt hq hχ (s := s) (show 1 / 2 ≤ s.re by rfl) hN (Nat.le_ceil v)
  have hs : ‖s‖ ≤ 1 / 2 + |y| := by
    have h := Complex.norm_le_abs_re_add_abs_im s
    change ‖s‖ ≤ |(1 : ℝ) / 2| + |y| at h
    rwa [abs_of_nonneg (by norm_num only : (0 : ℝ) ≤ 1 / 2)] at h
  have hv' : v ≤ q * (2 + 2 * |y|) := by
    dsimp only [v]
    change q * (1 + ‖s‖ / (1 / 2 : ℝ)) ≤ _
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg q)
    linarith only [hs]
  have hceil := (Nat.ceil_lt_add_one hv.le).le.trans (add_le_add hv' le_rfl)
  calc
    _ ≤ (3 * Real.sqrt (⌈v⌉₊ : ℝ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hL 2
    _ = 9 * (⌈v⌉₊ : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      norm_num only [pow_two, Nat.cast_ofNat, OfNat.ofNat_ne_zero, Nat.reduceMul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hceil (by norm_num only)

/-- The critical fourth moment about a zero uses the same integrable weight
as the critical energy. Its input is the mollified value at real part one half. -/
noncomputable def cglCriticalFourth {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (X : ℕ)
    (y : ℝ) : ℝ :=
  ∫ t : ℝ,
    (1 + t ^ 2)⁻¹ ^ 2 * ‖cglMobiusPolynomial χ X ⟨1 / 2, y + t⟩ * χ.LFunction ⟨1 / 2, y + t⟩‖ ^ 4

/-- The Abel square-root estimate makes the fourth moment integrable against
the quartic tail, even when the integration extends over the whole line. -/
theorem cgl_critical_fourth_integrable {q : ℕ} [NeZero q] (hq : 1 < q) (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (X : ℕ) (y : ℝ) :
    MeasureTheory.Integrable
      (fun t : ℝ ↦
        (1 + t ^ 2)⁻¹ ^ 2 *
          ‖cglMobiusPolynomial χ X ⟨1 / 2, y + t⟩ * χ.LFunction ⟨1 / 2, y + t⟩‖ ^ 4) := by
  let C : ℝ := (X : ℝ) ^ 2 * (9 * (q * (2 + 2 * |y|) + 1))
  let s (t : ℝ) : ℂ := ⟨1 / 2, y + t⟩
  have hs : Continuous s :=
    Complex.equivRealProdCLM.symm.continuous.comp
      ((continuous_const (y := (1 / 2 : ℝ))).prodMk (continuous_const.add continuous_id))
  have hw : Continuous (fun t : ℝ ↦ (1 + t ^ 2)⁻¹ ^ 2) := by
    have hc : Continuous (fun t : ℝ ↦ 1 + t ^ 2) := continuous_const.add (continuous_id.pow 2)
    exact (hc.inv₀ (fun t ↦ (cgl_kernel_denom_pos t).ne')).pow 2
  have hcont :
    Continuous
      (fun t : ℝ ↦ (1 + t ^ 2)⁻¹ ^ 2 * ‖cglMobiusPolynomial χ X (s t) * χ.LFunction (s t)‖ ^ 4) :=
    hw.mul
      ((((cgl_mobius_poly_differentiable χ X).continuous.comp hs).mul
            ((DirichletCharacter.differentiable_LFunction hχ).continuous.comp hs)).norm.pow
        4)
  refine
    (integrable_inv_one_add_sq.const_mul (2 * C ^ 2)).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ ?_)
  have hL := cgl_critical_L_norm_sq_le hq χ hχ (y + t)
  have hL' : ‖χ.LFunction (s t)‖ ^ 2 ≤ (9 * (q * (2 + 2 * |y|) + 1)) * (1 + |t|) := by
    have hq₀ : 0 ≤ (q : ℝ) := Nat.cast_nonneg _
    have hh := mul_le_mul_of_nonneg_left (abs_add_le y t) hq₀
    have hp := mul_nonneg (mul_nonneg hq₀ (abs_nonneg y)) (abs_nonneg t)
    exact hL.trans (by nlinarith only [hh, hp, abs_nonneg t])
  have hp :=
    cgl_mobius_polynomial_norm_le χ X (s := s t)
      (by
        change 0 ≤ (1 : ℝ) / 2; norm_num only)
  have hf : ‖cglMobiusPolynomial χ X (s t) * χ.LFunction (s t)‖ ^ 2 ≤ C * (1 + |t|) := by
    rw [norm_mul, mul_pow]
    exact
      (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hp 2) hL' (sq_nonneg _) (sq_nonneg _)).trans_eq
        (by
          dsimp only [C]; ring)
  have hsquare : (1 + |t|) ^ 2 ≤ 2 * (1 + t ^ 2) := by
    have hh := sq_nonneg (|t| - 1)
    rw [show (|t| - 1) ^ 2 = |t| ^ 2 - 2 * |t| + 1 by ring, sq_abs] at hh
    rw [show (1 + |t|) ^ 2 = |t| ^ 2 + 2 * |t| + 1 by ring, sq_abs]
    linarith only [hh]
  have hfour :
    ‖cglMobiusPolynomial χ X (s t) * χ.LFunction (s t)‖ ^ 4 ≤ C ^ 2 * (2 * (1 + t ^ 2)) := by
    rw [show 4 = 2 * 2 by decide, pow_mul]
    refine (pow_le_pow_left₀ (sq_nonneg _) hf 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hsquare (sq_nonneg _)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (norm_nonneg _) _))]
  refine (mul_le_mul_of_nonneg_left hfour (sq_nonneg _)).trans_eq ?_
  exact cgl_kernel_absorb t C

/-- A large critical energy also forces a large weighted fourth moment.
Use the pointwise square of the difference between the squared amplitude
and the squared threshold, then integrate the fixed weight. -/
theorem cgl_critical_fourth_lower {q : ℕ} [NeZero q] (hq : 1 < q) (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (X : ℕ) (y : ℝ) {a : ℝ} (ha : 0 < a)
    (h : Real.pi * a ^ 2 < cglCriticalEnergy χ X y) :
    Real.pi * a ^ 4 < cglCriticalFourth χ X y := by
  let w (t : ℝ) := (1 + t ^ 2)⁻¹ ^ 2
  let f (t : ℝ) := ‖cglMobiusPolynomial χ X ⟨1 / 2, y + t⟩ * χ.LFunction ⟨1 / 2, y + t⟩‖
  have hwle (t : ℝ) : w t ≤ (1 + t ^ 2)⁻¹ := by
    dsimp only [w]
    rw [sq]
    exact
      mul_le_of_le_one_right (cgl_kernel_nonneg _)
        (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg t)))
  have hw : MeasureTheory.Integrable w := by
    have hc : Continuous (fun t : ℝ ↦ 1 + t ^ 2) := continuous_const.add (continuous_id.pow 2)
    have hcont : Continuous w := (hc.inv₀ (fun t ↦ (cgl_kernel_denom_pos _).ne')).pow 2
    exact
      integrable_inv_one_add_sq.mono' hcont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun t ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hwle t)
  have hW : (∫ t, w t) ≤ Real.pi :=
    (MeasureTheory.integral_mono hw integrable_inv_one_add_sq hwle).trans_eq
      integral_univ_inv_one_add_sq
  have htwo := cgl_critical_energy_integrable hq χ hχ X y
  have hfour := cgl_critical_fourth_integrable hq χ hχ X y
  have hone (t : ℝ) : (2 * a ^ 2) * (w t * f t ^ 2) ≤ a ^ 4 * w t + w t * f t ^ 4 := by
    have hs : 2 * a ^ 2 * f t ^ 2 ≤ a ^ 4 + f t ^ 4 := by
      have hh := sq_nonneg (a ^ 2 - f t ^ 2)
      rw [show (a ^ 2 - f t ^ 2) ^ 2 = a ^ 4 - 2 * a ^ 2 * f t ^ 2 + f t ^ 4 by ring] at hh
      linarith only [hh]
    have hh := mul_le_mul_of_nonneg_left hs (show 0 ≤ w t from sq_nonneg _)
    linarith only [hh]
  have hm :=
    MeasureTheory.integral_mono (htwo.const_mul (2 * a ^ 2)) ((hw.const_mul (a ^ 4)).add hfour) hone
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add' (hw.const_mul (a ^ 4)) hfour,
    MeasureTheory.integral_const_mul] at hm
  change 2 * a ^ 2 * cglCriticalEnergy χ X y ≤ a ^ 4 * (∫ t, w t) + cglCriticalFourth χ X y at hm
  have hl := mul_lt_mul_of_pos_left h (mul_pos zero_lt_two (pow_pos ha 2))
  have hu := mul_le_mul_of_nonneg_left hW (pow_nonneg ha.le 4)
  nlinarith only [hm, hl, hu]

/-- Count indexed class-II zeros by the weighted fourth moment. The scale
factor is squared compared to the second-moment count. -/
theorem cgl_class_two_count_fourth :
    ∃ C : ℝ,
      0 < C ∧
        ∀ {q : ℕ} [NeZero q] (_hq : 1 < q) (S : Finset (DirichletCharacter ℂ q × ℂ × ℕ)) (X : ℕ)
          {Y σ : ℝ} (_hY : 1 ≤ Y) (_hσ : 17 / 30 ≤ σ)
          (_hS : ∀ o ∈ S, o.1 ≠ 1 ∧ σ ≤ o.2.1.re ∧ o.2.1.re ≤ 1 ∧ o.1.completedLFunction o.2.1 = 0)
          (_hleft :
            ∀ o ∈ S,
              Real.pi / 2 <
                ∫ t : ℝ,
                  ‖cglRegularDetector o.1 X Y o.2.1
                      (((1 / 2 - o.2.1.re : ℝ) : ℂ) + Complex.I * t)‖),
          (S.card : ℝ) ≤ C * Y ^ (2 - 4 * σ) * ∑ o ∈ S, cglCriticalFourth o.1 X o.2.1.im := by
  obtain ⟨B, hB, hbound⟩ := cgl_class_two_energy_lower
  refine ⟨(2 * B) ^ 4 / Real.pi, div_pos (pow_pos (mul_pos zero_lt_two hB) _) Real.pi_pos, ?_⟩
  intro q _ hq S X Y σ hY hσ hS hleft
  let a := Y ^ (σ - 1 / 2) / (2 * B)
  let A := Real.pi * a ^ 4
  have hY₀ := zero_lt_one.trans_le hY
  have ha : 0 < a := div_pos (Real.rpow_pos_of_pos hY₀ _) (mul_pos zero_lt_two hB)
  have hA : 0 < A := mul_pos Real.pi_pos (pow_pos ha _)
  have hsum : (S.card : ℝ) * A ≤ ∑ o ∈ S, cglCriticalFourth o.1 X o.2.1.im := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro o ho
    obtain ⟨hχ, hσρ, hρ₁, hρ⟩ := hS o ho
    exact
      (cgl_critical_fourth_lower hq o.1 hχ X o.2.1.im ha
          (hbound hq o.1 hχ X hY hσ hσρ hρ₁ hρ (hleft o ho))).le
  have he : A⁻¹ = (2 * B) ^ 4 / Real.pi * Y ^ (2 - 4 * σ) := by
    dsimp only [A, a]
    rw [show 2 - 4 * σ = -((σ - 1 / 2) * 4) by ring, Real.rpow_neg hY₀.le, Real.rpow_mul hY₀.le,
      show (4 : ℝ) = (4 : ℕ) from rfl, Real.rpow_natCast]
    rw [div_pow, mul_inv, inv_div, div_eq_mul_inv, div_eq_mul_inv]
    ring
  calc
    _ ≤ (∑ o ∈ S, cglCriticalFourth o.1 X o.2.1.im) / A := (le_div_iff₀ hA).mpr hsum
    _ = _ := by rw [div_eq_mul_inv, he, mul_comm]

/-- Translate the weighted fourth moments of an indexed family to a common
ordinate. The kernel sums over the original occurrences, preserving
multiplicity even when some ordinates coincide. -/
theorem cgl_fourth_sum_kernel {ι : Type*} {q : ℕ} [NeZero q] (hq : 1 < q)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (X : ℕ) (S : Finset ι) (y : ι → ℝ) :
    (∑ o ∈ S, cglCriticalFourth χ X (y o)) =
      ∫ t : ℝ,
        (∑ o ∈ S, (1 + (t - y o) ^ 2)⁻¹ ^ 2) *
          ‖cglMobiusPolynomial χ X ⟨1 / 2, t⟩ * χ.LFunction ⟨1 / 2, t⟩‖ ^ 4 := by
  let f (t : ℝ) := ‖cglMobiusPolynomial χ X ⟨1 / 2, t⟩ * χ.LFunction ⟨1 / 2, t⟩‖ ^ 4
  let w (t : ℝ) := (1 + t ^ 2)⁻¹ ^ 2
  let F (o : ι) (t : ℝ) := w (t - y o) * f t
  have hshift (o : ι) (t : ℝ) : F o (y o + t) = w t * f (y o + t) := by
    dsimp only [F]
    rw [add_sub_cancel_left]
  have hi (o : ι) : MeasureTheory.Integrable (F o) := by
    have h := (cgl_critical_fourth_integrable hq χ hχ X (y o)).comp_add_left (-y o)
    exact
      h.congr
        (Filter.Eventually.of_forall fun t ↦ by
          change w (-y o + t) * f (y o + (-y o + t)) = F o t
          dsimp only [F]
          rw [sub_eq_neg_add, show y o + (-y o + t) = t by ring])
  have he (o : ι) : cglCriticalFourth χ X (y o) = ∫ t, F o t := by
    change (∫ t : ℝ, w t * f (y o + t)) = _
    simp_rw [← hshift o]
    exact MeasureTheory.integral_add_left_eq_self (μ := MeasureTheory.volume) (F o) (y o)
  simp only [he]
  rw [← MeasureTheory.integral_finsetSum S (fun o _ ↦ hi o)]
  apply MeasureTheory.integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  change (∑ o ∈ S, F o t) = (∑ o ∈ S, w (t - y o)) * f t
  exact (Finset.sum_mul _ _ _).symm

private theorem cgl_int_quadratic_summable : Summable (fun j : ℤ ↦ (1 + (j : ℝ) ^ 2)⁻¹) := by
  have h := Real.summable_one_div_int_pow.mpr (by decide : 1 < (2 : ℕ))
  have h₀ : Summable (fun j : ℤ ↦ if j = 0 then (1 : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {0}) fun j hj ↦
      ite_eq_right (fun h ↦ hj (Finset.mem_singleton.mpr h))
  refine (h.add h₀).of_nonneg_of_le (fun _ ↦ cgl_kernel_nonneg _) ?_
  intro j
  by_cases hj : j = 0
  · subst j
    simp only [Int.cast_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, inv_one, div_zero,
      ite_true, zero_add, le_refl]
  · rw [ite_eq_right hj, add_zero, one_div]
    exact
      inv_anti₀ (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hj)) (le_add_of_nonneg_left zero_le_one)

private theorem cgl_bin_kernel_le (t y : ℝ) :
    (1 + (t - y) ^ 2)⁻¹ ≤ 3 * (1 + ((⌊y⌋ - ⌊t⌋ : ℤ) : ℝ) ^ 2)⁻¹ := by
  have h₁ := Int.floor_le t
  have h₂ := Int.lt_floor_add_one t
  have h₃ := Int.floor_le y
  have h₄ := Int.lt_floor_add_one y
  have hab : |((⌊y⌋ - ⌊t⌋ : ℤ) : ℝ)| ≤ |t - y| + 1 := by
    rw [Int.cast_sub]
    exact
      abs_le.mpr
        ⟨by linarith only [h₁, h₄, le_abs_self (t - y)], by
          linarith only [h₂, h₃, neg_abs_le (t - y)]⟩
  have hs := pow_le_pow_left₀ (abs_nonneg _) hab 2
  rw [sq_abs, show (|t - y| + 1) ^ 2 = |t - y| ^ 2 + 2 * |t - y| + 1 by ring, sq_abs] at hs
  have hsq := sq_nonneg (|t - y| - 1)
  rw [show (|t - y| - 1) ^ 2 = |t - y| ^ 2 - 2 * |t - y| + 1 by ring, sq_abs] at hsq
  rw [← one_div, ← div_eq_mul_inv]
  exact
    (div_le_div_iff₀ (cgl_kernel_denom_pos _) (cgl_kernel_denom_pos _)).mpr
      (by linarith only [hs, hsq, sq_nonneg (t - y)])

/-- The sum of quartic tails centred at a finite family of ordinates is
controlled by the largest unit-bin multiplicity. Outside their height range
one quadratic factor is retained for integration against the fourth moment. -/
theorem cgl_fourth_kernel_bin_bound {ι : Type*} (S : Finset ι) (y : ι → ℝ) (B : ℕ)
    (hB : ∀ j : ℤ, (S.filter (fun o ↦ ⌊y o⌋ = j)).card ≤ B) {T : ℝ} (hT : ∀ o ∈ S, |y o| ≤ T)
    (t : ℝ) :
    (∑ o ∈ S, (1 + (t - y o) ^ 2)⁻¹ ^ 2) ≤
      (3 * (∑' j : ℤ, (1 + (j : ℝ) ^ 2)⁻¹)) * (B : ℝ) * (1 + (max 0 (|t| - T)) ^ 2)⁻¹ := by
  classical
  let z (o : ι) : ℤ := ⌊y o⌋ - ⌊t⌋
  let K (j : ℤ) := (1 + (j : ℝ) ^ 2)⁻¹
  let w := (1 + (max 0 (|t| - T)) ^ 2)⁻¹
  have hw : 0 ≤ w := by exact cgl_kernel_nonneg _
  have hn (o : ι) (ho : o ∈ S) : (1 + (t - y o) ^ 2)⁻¹ ≤ w := by
    have hh := abs_sub_abs_le_abs_sub t (y o)
    have ht : max 0 (|t| - T) ≤ |t - y o| :=
      max_le (abs_nonneg (t - y o)) (by linarith only [hh, hT o ho])
    have ht' := pow_le_pow_left₀ (le_max_left 0 (|t| - T)) ht 2
    rw [sq_abs] at ht'
    exact inv_anti₀ (cgl_kernel_denom_pos _) (add_le_add le_rfl ht')
  have hcount (j : ℤ) : (S.filter (fun o ↦ z o = j)).card ≤ B := by
    have he : S.filter (fun o ↦ z o = j) = S.filter (fun o ↦ ⌊y o⌋ = j + ⌊t⌋) := by
      apply Finset.filter_congr
      intro o _
      exact sub_eq_iff_eq_add
    rw [he]
    exact hB _
  have hs : (∑ o ∈ S, K (z o)) ≤ B * ∑' j : ℤ, K j := by
    rw [←
      Finset.sum_fiberwise_of_maps_to (t := S.image z) (fun o ho ↦ Finset.mem_image_of_mem _ ho)]
    calc
      _ ≤ ∑ j ∈ S.image z, (B : ℝ) * K j := by
        apply Finset.sum_le_sum
        intro j _
        have he :
          (∑ o ∈ S.filter (fun o ↦ z o = j), K (z o)) = ∑ _ ∈ S.filter (fun o ↦ z o = j), K j :=
          Finset.sum_congr rfl fun o ho ↦ congrArg K (Finset.mem_filter.mp ho).2
        rw [he, Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hcount j)) (cgl_kernel_nonneg _)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact
          mul_le_mul_of_nonneg_left
            (cgl_int_quadratic_summable.sum_le_tsum _ (fun j _ ↦ cgl_kernel_nonneg _))
            (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ o ∈ S, (3 * w) * K (z o) := by
      apply Finset.sum_le_sum
      intro o ho
      rw [sq]
      exact
        (mul_le_mul (cgl_bin_kernel_le t (y o)) (hn o ho) (cgl_kernel_nonneg _)
              (mul_nonneg zero_le_three (cgl_kernel_nonneg _))).trans_eq
          (by ring)
    _ ≤ (3 * w) * (B * ∑' j : ℤ, K j) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hs (mul_nonneg (by norm_num only) hw)
    _ = _ := by ring

/-- A common height envelope bounds the whole family of weighted moments.
Only the bin multiplicity appears, and the full-line integral retains
quadratic decay outside the observed height range. -/
theorem cgl_fourth_sum_bin_bound {ι : Type*} {q : ℕ} [NeZero q] (hq : 1 < q)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (X : ℕ) (S : Finset ι) (y : ι → ℝ) (B : ℕ)
    (hB : ∀ j : ℤ, (S.filter (fun o ↦ ⌊y o⌋ = j)).card ≤ B) {T : ℝ} (hT : ∀ o ∈ S, |y o| ≤ T) :
    let F (t : ℝ) :=
      (1 + (max 0 (|t| - T)) ^ 2)⁻¹ *
        ‖cglMobiusPolynomial χ X ⟨1 / 2, t⟩ * χ.LFunction ⟨1 / 2, t⟩‖ ^ 4
    MeasureTheory.Integrable F →
      (∑ o ∈ S, cglCriticalFourth χ X (y o)) ≤
        (3 * (∑' j : ℤ, (1 + (j : ℝ) ^ 2)⁻¹)) * (B : ℝ) * ∫ t : ℝ, F t := by
  intro F hF
  rw [cgl_fourth_sum_kernel hq χ hχ X S y, ← MeasureTheory.integral_const_mul]
  have hi (o : ι) :
    MeasureTheory.Integrable
      (fun t : ℝ ↦
        (1 + (t - y o) ^ 2)⁻¹ ^ 2 *
          ‖cglMobiusPolynomial χ X ⟨1 / 2, t⟩ * χ.LFunction ⟨1 / 2, t⟩‖ ^ 4) := by
    have h := (cgl_critical_fourth_integrable hq χ hχ X (y o)).comp_add_left (-y o)
    exact
      h.congr
        (Filter.Eventually.of_forall fun t ↦ by
          dsimp only []
          rw [sub_eq_neg_add, show y o + (-y o + t) = t by ring])
  have hI := MeasureTheory.integrable_finsetSum S (fun o _ ↦ hi o)
  refine MeasureTheory.integral_mono ?_ (hF.const_mul _) (fun t ↦ ?_)
  · simpa only [Finset.sum_mul] using hI
  · exact
      (mul_le_mul_of_nonneg_right (cgl_fourth_kernel_bin_bound S y B hB hT t)
            (pow_nonneg (norm_nonneg _) _)).trans_eq
        (by
          dsimp only [F]; ring)

private theorem cgl_sqrt_reciprocal_sum (X : ℕ) :
    (∑ n ∈ Finset.Icc 1 X, (Real.sqrt n)⁻¹) ≤ 2 * Real.sqrt X := by
  induction X with
  | zero =>
    simp only [Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty, Nat.cast_zero,
      Real.sqrt_zero, mul_zero, le_refl]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le n))]
    have hp : (0 : ℝ) < n + 1 := Nat.cast_add_one_pos n
    have h : (Real.sqrt (n + 1))⁻¹ ≤ 2 * (Real.sqrt (n + 1) - Real.sqrt n) := by
      rw [inv_le_iff_one_le_mul₀ (Real.sqrt_pos.mpr hp)]
      nlinarith only [Real.sq_sqrt hp.le, Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n),
        sq_nonneg (Real.sqrt (n + 1) - Real.sqrt n)]
    push_cast
    linarith only [ih, h]

/-- The critical-line truncated inverse is bounded by twice the square root of
its cutoff. This replaces a fourth power of the cutoff by a square in moment bounds. -/
theorem cgl_mobius_polynomial_norm_le_sqrt {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ) {s : ℂ}
    (hs : 1 / 2 ≤ s.re) : ‖cglMobiusPolynomial χ X s‖ ≤ 2 * Real.sqrt X := by
  rw [cgl_mobius_polynomial_sum, ← Finset.Icc_succ_left_eq_Ioc 0 X]
  refine
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n hn ↦ ?_).trans (cgl_sqrt_reciprocal_sum X))
  have hn₁ : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hn).1
  have hn₀ : (0 : ℝ) < n := zero_lt_one.trans_le hn₁
  have hμ : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
  rw [norm_div, norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn₀,
    div_eq_mul_inv]
  refine
    (mul_le_mul_of_nonneg_right
          ((mul_le_mul (χ.norm_le_one _) hμ (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
          (inv_nonneg.mpr (Real.rpow_nonneg hn₀.le _))).trans
      ?_
  rw [one_mul]
  exact
    inv_anti₀ (Real.sqrt_pos.mpr hn₀)
      (by
        rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hn₁ hs)

/-- At real part one half the fourth power of the mollified L-value is
bounded by the ordinary fourth power times sixteen times the cutoff squared. -/
theorem cgl_critical_product_fourth_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (X : ℕ)
    (t : ℝ) :
    ‖cglMobiusPolynomial χ X ⟨1 / 2, t⟩ * χ.LFunction ⟨1 / 2, t⟩‖ ^ 4 ≤
      16 * (X : ℝ) ^ 2 * ‖χ.LFunction ⟨1 / 2, t⟩‖ ^ 4 := by
  rw [norm_mul, mul_pow]
  refine
    mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ (norm_nonneg _) (cgl_mobius_polynomial_norm_le_sqrt χ X le_rfl) 4).trans_eq
        ?_)
      (pow_nonneg (norm_nonneg _) _)
  rw [mul_pow, show 4 = 2 * 2 by decide, pow_mul (Real.sqrt (X : ℝ)),
    Real.sq_sqrt (Nat.cast_nonneg _)]
  norm_num only [Nat.reduceMul, Nat.reducePow]

/-- Transfer a finite-window moment to the quadratic height envelope.
If the moments in the windows of radius `2^(n+1) * T` grow at most
geometrically with ratio r below four, the dyadic tails give an explicit
convergent series. -/
theorem cgl_height_moment_of_dyadic (f : ℝ → ℝ) (hf : Continuous f) (h₀ : ∀ t, 0 ≤ f t) {T M r : ℝ}
    (hT : 1 ≤ T) (hr : 0 ≤ r) (hr₄ : r < 4)
    (hwin : ∀ n : ℕ, (∫ t in Set.Icc (-(2 ^ (n + 1) * T)) (2 ^ (n + 1) * T), f t) ≤ M * r ^ n) :
    let F (t : ℝ) := (1 + (max 0 (|t| - T)) ^ 2)⁻¹ * f t
    MeasureTheory.Integrable F ∧ (∫ t, F t) ≤ M + M * r * (1 - r / 4)⁻¹ := by
  intro F
  let R (n : ℕ) : ℝ := 2 ^ (n + 1) * T
  let W (n : ℕ) := Set.Icc (-R n) (R n)
  let S := disjointed W
  have hT₀ : 0 ≤ T := zero_le_one.trans hT
  have hmono : Monotone W := by
    intro n m hnm
    have hR : R n ≤ R m :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num only) (Nat.succ_le_succ hnm)) hT₀
    exact Set.Icc_subset_Icc (neg_le_neg hR) hR
  have hcover : (⋃ n, S n) = Set.univ := by
    rw [iUnion_disjointed]
    apply Set.eq_univ_of_forall
    intro t
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt |t| (by norm_num only : (1 : ℝ) < 2)
    have hx : (2 : ℝ) ^ n ≤ R n :=
      (pow_le_pow_right₀ (by norm_num only) (Nat.le_succ _)).trans
        (le_mul_of_one_le_right (pow_nonneg zero_le_two _) hT)
    exact Set.mem_iUnion.mpr ⟨n, abs_le.mp (hn.le.trans hx)⟩
  have hmeas (n : ℕ) : MeasurableSet (S n) := MeasurableSet.disjointed (fun _ ↦ measurableSet_Icc) n
  let w (t : ℝ) := (1 + (max 0 (|t| - T)) ^ 2)⁻¹
  have hcont : Continuous F := by
    have h : Continuous (fun t : ℝ ↦ 1 + (max 0 (|t| - T)) ^ 2) := by fun_prop
    exact (h.inv₀ (fun t ↦ (cgl_kernel_denom_pos _).ne')).mul hf
  have hF₀ (t : ℝ) : 0 ≤ F t := mul_nonneg (cgl_kernel_nonneg _) (h₀ t)
  have hi (n : ℕ) : MeasureTheory.IntegrableOn F (S n) :=
    (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set (disjointed_le W n)
  have hfi (n : ℕ) : MeasureTheory.IntegrableOn f (S n) :=
    (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set (disjointed_le W n)
  have hcentre : (∫ t in S 0, F t) ≤ M := by
    have h :=
      MeasureTheory.setIntegral_mono_on (hi 0) (hfi 0) (hmeas 0)
        (fun t _ ↦
          mul_le_of_le_one_left (h₀ t)
            (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))))
    exact h.trans (by simpa only [S, disjointed_zero, W, R, pow_zero, mul_one] using hwin 0)
  have htail (n : ℕ) : (∫ t in S (n + 1), F t) ≤ M * r * (r / 4) ^ n := by
    have hpt (t : ℝ) (ht : t ∈ S (n + 1)) : w t ≤ ((4 : ℝ) ^ n)⁻¹ := by
      have ht' : t ∉ W n := by
        have hset := hmono.disjointed_add_one n
        change t ∈ disjointed W (n + 1) at ht
        rw [hset] at ht
        exact ht.2
      have hR : R n < |t| := lt_of_not_ge (fun h ↦ ht' (abs_le.mp h))
      have hpow : (2 : ℝ) ^ n ≤ |t| - T := by
        have hn : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num only)
        dsimp only [R] at hR
        rw [pow_succ] at hR
        nlinarith only [hR, hT, hn, mul_nonneg (sub_nonneg.mpr hT) (sub_nonneg.mpr hn)]
      have hs :=
        pow_le_pow_left₀ (pow_nonneg zero_le_two _) (hpow.trans (le_max_right 0 (|t| - T))) 2
      rw [← pow_mul, Nat.mul_comm n 2, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num only] at hs
      exact inv_anti₀ (pow_pos (by norm_num only) _) (hs.trans (le_add_of_nonneg_left zero_le_one))
    have hmajor :=
      MeasureTheory.setIntegral_mono_on (hi (n + 1)) ((hfi (n + 1)).const_mul (((4 : ℝ) ^ n)⁻¹))
        (hmeas (n + 1)) (fun t ht ↦ mul_le_mul_of_nonneg_right (hpt t ht) (h₀ t))
    have hsub :=
      MeasureTheory.setIntegral_mono_set
        (hf.continuousOn.integrableOn_compact (μ := MeasureTheory.volume)
          (isCompact_Icc : IsCompact (W (n + 1))))
        (Filter.Eventually.of_forall h₀) (Filter.Eventually.of_forall (disjointed_le W (n + 1)))
    rw [MeasureTheory.integral_const_mul] at hmajor
    refine
      hmajor.trans
        ((mul_le_mul_of_nonneg_left (hsub.trans (hwin (n + 1)))
              (inv_nonneg.mpr (pow_nonneg (by norm_num only) _))).trans_eq
          ?_)
    rw [div_pow, div_eq_mul_inv, pow_succ r]
    ring
  let A (n : ℕ) : ℝ := ∫ t in S n, F t
  have hA₀ (n : ℕ) : 0 ≤ A n := MeasureTheory.integral_nonneg hF₀
  have hgeom : Summable (fun n : ℕ ↦ M * r * (r / 4) ^ n) :=
    (summable_geometric_of_lt_one (div_nonneg hr (by norm_num only))
          ((div_lt_one (by norm_num only : (0 : ℝ) < 4)).mpr hr₄)).mul_left
      _
  have hsumtail := hgeom.of_nonneg_of_le (fun n ↦ hA₀ (n + 1)) htail
  have hsum : Summable A := (summable_nat_add_iff 1).mp hsumtail
  have hnorm : Summable (fun n ↦ ∫ t in S n, ‖F t‖) := by
    simpa only [Real.norm_of_nonneg (hF₀ _)] using hsum
  have hI := MeasureTheory.integrableOn_iUnion_of_summable_integral_norm hi hnorm
  have hg := MeasureTheory.integral_iUnion hmeas (disjoint_disjointed W) hI
  rw [hcover, MeasureTheory.setIntegral_univ] at hg
  refine ⟨by simpa only [hcover, MeasureTheory.integrableOn_univ] using hI, ?_⟩
  rw [hg, hsum.tsum_eq_zero_add]
  exact
    add_le_add hcentre
      ((hsumtail.tsum_le_tsum htail hgeom).trans_eq
        (by
          rw [tsum_mul_left,
            tsum_geometric_of_lt_one (div_nonneg hr (by norm_num only))
              ((div_lt_one (by norm_num only : (0 : ℝ) < 4)).mpr hr₄)]))

/-- A linear weight on the exponential series has a quadratic bound in Y.
The estimate is used after retaining half the exponential for the discarded tail. -/
private theorem cgl_exponential_mass {Y : ℝ} (hY : 1 ≤ Y) :
    Summable (fun n : ℕ ↦ (n : ℝ) * Real.exp (-(n : ℝ) / (2 * Y))) ∧
      (∑' n : ℕ, (n : ℝ) * Real.exp (-(n : ℝ) / (2 * Y))) ≤ 9 * Y ^ 2 := by
  let v := 1 / (2 * Y)
  let r := Real.exp (-v)
  have hY₀ : 0 < Y := zero_lt_one.trans_le hY
  have hv : 0 < v := one_div_pos.mpr (mul_pos zero_lt_two hY₀)
  have hr₀ : 0 < r := Real.exp_pos _
  have hr₁ : r < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hv)
  have hnorm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr₀.le]
  have he (n : ℕ) : Real.exp (-(n : ℝ) / (2 * Y)) = r ^ n := by
    rw [← Real.exp_natCast_mul]
    congr 1
    dsimp only [v]
    ring
  simp only [he]
  refine ⟨(hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable, ?_⟩
  rw [tsum_coe_mul_geometric_of_norm_lt_one hnorm]
  have hden : 0 < 1 - r := sub_pos.mpr hr₁
  have hstep : r ≤ (1 + v)⁻¹ := by
    rw [show r = (Real.exp v)⁻¹ from Real.exp_neg v]
    exact inv_anti₀ (by linarith only [hv]) (by linarith only [Real.add_one_le_exp v])
  have hrel : 1 / (2 * Y + 1) ≤ 1 - r := by
    have hx : 1 / (2 * Y + 1) = 1 - (1 + v)⁻¹ := by
      dsimp only [v]
      have h₁ : (2 * Y + 1) ≠ 0 := by linarith only [hY]
      have h₂ : 2 * Y ≠ 0 := (mul_pos zero_lt_two hY₀).ne'
      rw [show 1 + 1 / (2 * Y) = (2 * Y + 1) / (2 * Y) by rw [add_div, div_self h₂], inv_div,
        eq_sub_iff_add_eq, ← add_div, add_comm, div_self h₁]
    rw [hx]
    linarith only [hstep]
  have hsq := pow_le_pow_left₀ (one_div_nonneg.mpr (by linarith only [hY])) hrel 2
  calc
    _ ≤ 1 / (1 - r) ^ 2 := div_le_div_of_nonneg_right hr₁.le (sq_nonneg _)
    _ ≤ 1 / (1 / (2 * Y + 1)) ^ 2 :=
      div_le_div_of_nonneg_left zero_le_one
        (sq_pos_of_pos (one_div_pos.mpr (by linarith only [hY]))) hsq
    _ = (2 * Y + 1) ^ 2 := by rw [div_pow, one_pow, one_div_div, div_one]
    _ ≤ _ :=
      (pow_le_pow_left₀ (by linarith only [hY]) (show 2 * Y + 1 ≤ 3 * Y by linarith only [hY])
            2).trans_eq
        (by ring)

/-- The truncation error of the exponential detector is bounded by
(9Y^2 e^{-U/(2Y)}). Keep half the exponential factor in the geometric majorant. -/
theorem cgl_mobius_tail_le {q : ℕ} (χ : DirichletCharacter ℂ q) (X U : ℕ) {Y : ℝ} (hY : 1 ≤ Y)
    {s : ℂ} (hs : 0 ≤ s.re) :
    ‖∑' n : ℕ, if U < n then cglMobiusTerm χ X Y s n else 0‖ ≤
      9 * Y ^ 2 * Real.exp (-(U : ℝ) / (2 * Y)) := by
  let f (n : ℕ) := if U < n then cglMobiusTerm χ X Y s n else 0
  let g (n : ℕ) := (n : ℝ) * Real.exp (-(n : ℝ) / (2 * Y))
  let R := Real.exp (-(U : ℝ) / (2 * Y))
  obtain ⟨hg, hmass⟩ := cgl_exponential_mass hY
  have hR := Real.exp_nonneg (-(U : ℝ) / (2 * Y))
  have hbound (n : ℕ) : ‖f n‖ ≤ R * g n := by
    by_cases hn : U < n
    · have h₁ : -(n : ℝ) / (2 * Y) ≤ -(U : ℝ) / (2 * Y) :=
        div_le_div_of_nonneg_right (neg_le_neg (Nat.cast_le.mpr hn.le))
          (mul_nonneg zero_le_two (zero_le_one.trans hY))
      rw [show f n = cglMobiusTerm χ X Y s n from ite_eq_left hn]
      refine (cgl_mobius_term_norm_le χ X Y hs n).trans ?_
      rw [show -(n : ℝ) / Y = -(n : ℝ) / (2 * Y) + -(n : ℝ) / (2 * Y) by ring, Real.exp_add]
      calc
        _ = g n * Real.exp (-(n : ℝ) / (2 * Y)) := by
          dsimp only [g]; rw [mul_assoc]
        _ ≤ g n * R :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h₁)
            (mul_nonneg (Nat.cast_nonneg n) (Real.exp_nonneg _))
        _ = _ := mul_comm _ _
    · rw [show f n = 0 from ite_eq_right hn, norm_zero]
      exact mul_nonneg hR (mul_nonneg (Nat.cast_nonneg _) (Real.exp_nonneg _))
  have hsum := hg.mul_left R
  have hnorm := hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound
  have h := (norm_tsum_le_tsum_norm hnorm).trans (hnorm.tsum_le_tsum hbound hsum)
  rw [tsum_mul_left] at h
  exact h.trans ((mul_le_mul_of_nonneg_left hmass hR).trans_eq (mul_comm _ _))

/-- At a logarithmically enlarged cutoff, the discarded exponential series
costs at most one quarter once the smoothing scale is at least six. -/
theorem cgl_mobius_tail_quarter {q : ℕ} (χ : DirichletCharacter ℂ q) (X U : ℕ) {Y : ℝ} (hY : 6 ≤ Y)
    (hU : 8 * Y * Real.log Y ≤ U) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖∑' n : ℕ, if U < n then cglMobiusTerm χ X Y s n else 0‖ ≤ 1 / 4 := by
  have hY₀ : 0 < Y := by linarith only [hY]
  have hY₁ : 1 ≤ Y := by linarith only [hY]
  have he : -(U : ℝ) / (2 * Y) ≤ -4 * Real.log Y := by
    apply (div_le_iff₀ (mul_pos zero_lt_two hY₀)).mpr
    nlinarith only [hU]
  refine (cgl_mobius_tail_le χ X U hY₁ hs).trans ?_
  have hb :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he)
      (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 9) (sq_nonneg Y))
  refine hb.trans ?_
  have hExp : Real.exp (-4 * Real.log Y) = (Y ^ (4 : ℕ))⁻¹ := by
    rw [show -4 * Real.log Y = -(Real.log Y * (4 : ℕ)) by
        norm_num only; ring,
      Real.exp_neg, Real.exp_mul_natCast, Real.exp_log hY₀]
  rw [hExp]
  have hsq := pow_le_pow_left₀ (by norm_num only : (0 : ℝ) ≤ 6) hY 2
  rw [← div_eq_mul_inv, show Y ^ 4 = Y ^ 2 * Y ^ 2 by ring,
    mul_div_mul_right _ _ (pow_ne_zero _ hY₀.ne')]
  apply (div_le_div_iff₀ (pow_pos hY₀ _) (by norm_num only)).mpr
  linarith only [hsq]

/-- The smoothed detector sum contains the term at one, its finite detecting
range, and the tail. The truncated inverse series vanishes at every other
positive index through the mollifier cutoff. -/
theorem cgl_mobius_sum_split {q : ℕ} (χ : DirichletCharacter ℂ q) {X U : ℕ} (hX : 1 ≤ X)
    (hXU : X ≤ U) {Y : ℝ} (hY : 1 ≤ Y) {s : ℂ} (hs : 0 ≤ s.re) :
    (∑' n : ℕ, cglMobiusTerm χ X Y s n) =
      (Real.exp (-(1 : ℝ) / Y) : ℂ) + (∑ n ∈ Finset.Ioc X U, cglMobiusTerm χ X Y s n) +
        ∑' n : ℕ, if U < n then cglMobiusTerm χ X Y s n else 0 := by
  let f := cglMobiusTerm χ X Y s
  let S := insert 1 (Finset.Ioc X U)
  let g (n : ℕ) := if n ∈ S then f n else 0
  let r (n : ℕ) := if U < n then f n else 0
  have hY₀ := zero_lt_one.trans_le hY
  have hg : Summable g := summable_of_ne_finset_zero (fun _ hn ↦ ite_eq_right hn)
  have hr : Summable r := by
    apply ((cgl_exponential_mass hY).1).of_norm_bounded
    intro n
    by_cases hn : U < n
    · rw [show r n = f n from ite_eq_left hn]
      apply (cgl_mobius_term_norm_le χ X Y hs n).trans
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply Real.exp_le_exp.mpr
      have he : -(n : ℝ) / Y = 2 * (-(n : ℝ) / (2 * Y)) := by ring
      rw [he]
      linarith only [div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n))
          (mul_nonneg zero_le_two hY₀.le)]
    · rw [show r n = 0 from ite_eq_right hn, norm_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (Real.exp_nonneg _)
  have h1 : f 1 = (Real.exp (-(1 : ℝ) / Y) : ℂ) := by
    simp only [f, cglMobiusTerm, cgl_mobius_coeff_small hX, ArithmeticFunction.one_apply, ite_true,
      Nat.cast_one, map_one, Complex.one_cpow, mul_one, one_mul]
  have he : f = fun n ↦ g n + r n := by
    funext n
    by_cases hu : U < n
    · have hns : n ∉ S := by
        intro hn
        rcases Finset.mem_insert.mp hn with rfl | hn
        · exact hu.not_ge (hX.trans hXU)
        · exact hu.not_ge (Finset.mem_Ioc.mp hn).2
      simp only [g, r, ite_eq_right hns, ite_eq_left hu, zero_add]
    by_cases hn : n ∈ S
    · simp only [g, r, ite_eq_left hn, ite_eq_right hu, add_zero]
    have hn₁ : n ≠ 1 := fun hn' ↦ hn (Finset.mem_insert.mpr (Or.inl hn'))
    have hnX : n ≤ X := by
      by_contra h
      exact
        hn (Finset.mem_insert.mpr (Or.inr (Finset.mem_Ioc.mpr ⟨lt_of_not_ge h, le_of_not_gt hu⟩)))
    simp only [g, r, ite_eq_right hn, ite_eq_right hu, f, cglMobiusTerm, cgl_mobius_coeff_small hnX,
      ArithmeticFunction.one_apply, ite_eq_right hn₁, zero_mul, add_zero]
  have hs' : (∑' n : ℕ, g n) = ∑ n ∈ S, f n := by
    rw [tsum_eq_sum (fun n hn ↦ ite_eq_right hn)]
    exact Finset.sum_congr rfl (fun n hn ↦ ite_eq_left hn)
  change (∑' n, f n) = _ + (∑ n ∈ Finset.Ioc X U, f n) + ∑' n, r n
  conv_lhs => rw [he]
  rw [hg.tsum_add hr, hs', Finset.sum_insert, h1]
  exact fun hn ↦ (Nat.not_lt_of_ge hX) (Finset.mem_Ioc.mp hn).1

/-- A small value of the full smoothed series forces a large finite detecting
polynomial. The term at one is at least five sixths and the tail costs one quarter. -/
theorem cgl_mobius_finite_detect {q : ℕ} (χ : DirichletCharacter ℂ q) {X U : ℕ} (hX : 1 ≤ X)
    (hXU : X ≤ U) {Y : ℝ} (hY : 6 ≤ Y) (hU : 8 * Y * Real.log Y ≤ U) {s : ℂ} (hs : 0 ≤ s.re)
    (hsmall : ‖∑' n : ℕ, cglMobiusTerm χ X Y s n‖ ≤ 1 / 4) :
    (1 / 3 : ℝ) ≤ ‖∑ n ∈ Finset.Ioc X U, cglMobiusTerm χ X Y s n‖ := by
  let A := ∑ n ∈ Finset.Ioc X U, cglMobiusTerm χ X Y s n
  let B := ∑' n : ℕ, if U < n then cglMobiusTerm χ X Y s n else 0
  let E : ℂ := Real.exp (-(1 : ℝ) / Y)
  have h := cgl_mobius_sum_split χ hX hXU (by linarith only [hY]) hs
  change _ = E + A + B at h
  have hm : ‖E‖ ≤ ‖E + A + B‖ + ‖A‖ + ‖B‖ := by
    calc
      _ = ‖E + A + B - B - A‖ := by rw [add_sub_cancel_right, add_sub_cancel_right]
      _ ≤ ‖E + A + B - B‖ + ‖A‖ := norm_sub_le _ _
      _ ≤ _ := by linarith only [norm_sub_le (E + A + B) B]
  have hE : (5 / 6 : ℝ) ≤ ‖E‖ := by
    dsimp only [E]
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hy : (1 : ℝ) / Y ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num only) hY
    rw [neg_div]
    exact (by linarith only [hy] : (5 / 6 : ℝ) ≤ -(1 / Y) + 1).trans (Real.add_one_le_exp _)
  have hb := cgl_mobius_tail_quarter χ X U hY hU hs
  rw [h] at hsmall
  change ‖B‖ ≤ 1 / 4 at hb
  change (1 / 3 : ℝ) ≤ ‖A‖
  linarith only [hm, hE, hb, hsmall]

/-- After the contour has bounded the full smoothed sum, choose a dyadic block
and one of its three short pieces. The cutoff and detector loss are explicit. -/
theorem cgl_mobius_dyadic_detect {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {X U : ℕ}
    (hX : 1 ≤ X) (hXU : X ≤ U) {Y : ℝ} (hY : 6 ≤ Y) (hU : 8 * Y * Real.log Y ≤ U) {s : ℂ}
    (hs : 0 ≤ s.re) (hsmall : ‖∑' n : ℕ, cglMobiusTerm χ X Y s n‖ ≤ 1 / 4) :
    let a : ℕ → ℂ := fun n ↦
      (cglMobiusCoeff X n * (Real.exp (-(n : ℝ) / Y) : ℂ)) * (n : ℂ) ^ (-(s.re : ℂ))
    ∃ j ∈ Finset.range (Nat.log 2 U + 1),
      ∃ i : Fin 3,
        let W :=
          (Finset.Ioc X U).filter
            (fun n ↦ Nat.log 2 n = j ∧ cglDetectorPiece ((2 : ℕ) ^ j : ℕ) n = i)
        1 / (9 * (Nat.log 2 U + 1 : ℕ)) ≤
          ‖hybridDirichletPoly W (fun n ↦ a n * χ (n : ZMod q)) s.im‖ := by
  intro a
  let w : ℕ → ℂ := fun n ↦ cglMobiusCoeff X n * (Real.exp (-(n : ℝ) / Y) : ℂ)
  have he :
    (∑ n ∈ Finset.Ioc X U, cglMobiusTerm χ X Y s n) =
      hybridDirichletPoly (Finset.Ioc X U) (fun n ↦ a n * χ (n : ZMod q)) s.im := by
    rw [←
      weighted_line_eq_hybrid χ w s.re s.im _
        (fun n hn ↦ (zero_lt_one.trans_le hX).trans (Finset.mem_Ioc.mp hn).1)]
    apply Finset.sum_congr rfl
    intro n _
    dsimp only [cglMobiusTerm, w]
    rw [Complex.eta]
    ring
  have hlarge := cgl_mobius_finite_detect χ hX hXU hY hU hs hsmall
  rw [he] at hlarge
  obtain ⟨j, hj, i, _, _, _, h⟩ :=
    cgl_detector_short_piece _ a χ s.im (Finset.Ioc_subset_Ioc_left (Nat.zero_le X)) hlarge
  exact
    ⟨j, hj, i,
      (by
            rw [div_div]; ring_nf : _ = _).le.trans
        h⟩

/-- Abel summation bounds a nonnegative decreasing weighted sum by the
largest unweighted prefix, with loss at most the initial weight. -/
private theorem cgl_abel_prefix_bound (w : ℕ → ℝ) (g : ℕ → ℂ) (N : ℕ) (hw : Antitone w)
    (hw₀ : ∀ n, 0 ≤ w n) {M : ℝ} (hM : ∀ k ≤ N + 1, ‖∑ n ∈ Finset.range k, g n‖ ≤ M) :
    ‖∑ n ∈ Finset.range (N + 1), w n • g n‖ ≤ w 0 * M := by
  rw [Finset.sum_range_by_parts, Nat.add_sub_cancel]
  have hdiff (i : ℕ) : 0 ≤ w i - w (i + 1) := sub_nonneg.mpr (hw (Nat.le_succ i))
  have habs (i : ℕ) : |w (i + 1) - w i| = w i - w (i + 1) := by
    rw [abs_of_nonpos (sub_nonpos.mpr (hw (Nat.le_succ i))), neg_sub]
  have htel : (∑ i ∈ Finset.range N, (w i - w (i + 1))) = w 0 - w N := by
    rw [Finset.sum_sub_distrib, ← neg_sub, ← Finset.sum_sub_distrib, Finset.sum_range_sub, neg_sub]
  calc
    _ ≤
        ‖w N • ∑ n ∈ Finset.range (N + 1), g n‖ +
          ∑ i ∈ Finset.range N, ‖(w (i + 1) - w i) • ∑ n ∈ Finset.range (i + 1), g n‖ :=
      (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    _ ≤ w N * M + ∑ i ∈ Finset.range N, (w i - w (i + 1)) * M := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw₀ N), habs]
      exact
        add_le_add (mul_le_mul_of_nonneg_left (hM _ le_rfl) (hw₀ N))
          (Finset.sum_le_sum fun i hi ↦
            mul_le_mul_of_nonneg_left (hM _ (Nat.succ_le_succ (Finset.mem_range.mp hi).le))
              (hdiff i))
    _ = w 0 * M := by
      rw [← Finset.sum_mul, htel]; ring

/-- On a finite set of positive integers bounded below by L, remove the
nonnegative real exponent by stopping at a prefix. The prefix gains a factor
`L^β` compared to the weighted sum. -/
private theorem cgl_remove_real_weight (S : Finset ℕ) (g : ℕ → ℂ) {L β : ℝ} (hL : 0 < L)
    (hβ : 0 ≤ β) {N : ℕ} (hN : S ⊆ Finset.range (N + 1)) (hlow : ∀ n ∈ S, L ≤ n) :
    ∃ k ≤ N + 1,
      L ^ β * ‖∑ n ∈ S, ((n : ℝ) ^ (-β)) • g n‖ ≤ ‖∑ n ∈ S.filter (fun n ↦ n < k), g n‖ := by
  let w (n : ℕ) : ℝ := (max L (n : ℝ)) ^ (-β)
  let G (n : ℕ) : ℂ := if n ∈ S then g n else 0
  let P (k : ℕ) := ‖∑ n ∈ Finset.range k, G n‖
  have hw : Antitone w := fun i j hij ↦
    Real.rpow_le_rpow_of_nonpos (hL.trans_le (le_max_left _ _))
      (max_le_max le_rfl (Nat.cast_le.mpr hij)) (neg_nonpos.mpr hβ)
  obtain ⟨k, hk, hmax⟩ :=
    Finset.exists_max_image (Finset.range (N + 2)) P ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
  have hk' : k ≤ N + 1 := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hb :=
    cgl_abel_prefix_bound w G N hw (fun n ↦ Real.rpow_nonneg (hL.le.trans (le_max_left _ _)) _)
      (M := P k) (fun j hj ↦ hmax j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
  have hfilter (j : ℕ) : (Finset.range j).filter (fun n ↦ n ∈ S) = S.filter (fun n ↦ n < j) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, and_comm]
  have hweighted : (∑ n ∈ Finset.range (N + 1), w n • G n) = ∑ n ∈ S, ((n : ℝ) ^ (-β)) • g n := by
    simp only [G, smul_ite, smul_zero, ← Finset.sum_filter, hfilter,
      Finset.filter_eq_self.mpr (fun n hn ↦ Finset.mem_range.mp (hN hn))]
    exact
      Finset.sum_congr rfl fun n hn ↦ by
        dsimp only [w]; rw [max_eq_right (hlow n hn)]
  rw [hweighted] at hb
  have hw0 : w 0 = (L ^ β)⁻¹ := by
    simp only [w, Nat.cast_zero, max_eq_left hL.le, Real.rpow_neg hL.le]
  rw [hw0, inv_mul_eq_div] at hb
  refine ⟨k, hk', ?_⟩
  rw [mul_comm]
  simpa only [P, G, ← Finset.sum_filter, hfilter] using
    (le_div_iff₀ (Real.rpow_pos_of_pos hL _)).mp hb

/-- The coefficients common to every zero are bounded by the divisor estimate
at the cutoff. The exponential weight is at most one for positive Y. -/
theorem cgl_mobius_coeff_smoothed_le (X : ℕ) {n U r : ℕ} (hn : 0 < n) (hnU : n ≤ U) (hr : 0 < r)
    {Y : ℝ} (hY : 0 < Y) :
    ‖cglMobiusCoeff X n * (Real.exp (-(n : ℝ) / Y) : ℂ)‖ ≤
      ((NumberTheory.Heilbronn.divisorPowerBoundConstant r : ℝ) * U) ^ (1 / (r : ℝ)) := by
  have he :=
    Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) hY.le)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact
    ((mul_le_of_le_one_right (norm_nonneg _) he).trans (cgl_mobius_coeff_norm_le X n)).trans
      (divisors_card_le_at_cutoff hn hnU hr)

/-- A small smoothed detector at real part at least σ supplies a short prefix
with coefficients independent of the zero. Abel summation removes the real
exponent, leaving a lower bound at the dyadic scale to the power σ. -/
theorem cgl_mobius_common_coeff_detect {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {X U : ℕ}
    (hX : 1 ≤ X) (hXU : X ≤ U) {Y σ : ℝ} (hY : 6 ≤ Y) (hU : 8 * Y * Real.log Y ≤ U) {s : ℂ}
    (hσ : 0 ≤ σ) (hs : σ ≤ s.re) (hsmall : ‖∑' n : ℕ, cglMobiusTerm χ X Y s n‖ ≤ 1 / 4) :
    let a : ℕ → ℂ := fun n ↦ cglMobiusCoeff X n * (Real.exp (-(n : ℝ) / Y) : ℂ)
    ∃ j ∈ Finset.range (Nat.log 2 U + 1),
      ∃ i : Fin 3,
        ∃ k ≤ U + 1,
          let W :=
            (Finset.Ioc X U).filter
              (fun n ↦ Nat.log 2 n = j ∧ cglDetectorPiece ((2 : ℕ) ^ j : ℕ) n = i ∧ n < k)
          ((2 ^ j : ℕ) : ℝ) ^ σ / (9 * (Nat.log 2 U + 1 : ℕ)) ≤
            ‖hybridDirichletPoly W (fun n ↦ a n * χ (n : ZMod q)) s.im‖ := by
  intro a
  obtain ⟨j, hj, i, hlarge⟩ := cgl_mobius_dyadic_detect χ hX hXU hY hU (hσ.trans hs) hsmall
  let W :=
    (Finset.Ioc X U).filter (fun n ↦ Nat.log 2 n = j ∧ cglDetectorPiece ((2 : ℕ) ^ j : ℕ) n = i)
  let B : ℝ := ((2 ^ j : ℕ) : ℝ)
  have hB : 1 ≤ B := Nat.one_le_cast.mpr (Nat.one_le_pow _ _ (by decide))
  have hW (n : ℕ) (hn : n ∈ W) : n ∈ Finset.Ioc X U ∧ Nat.log 2 n = j :=
    ⟨(Finset.mem_filter.mp hn).1, (Finset.mem_filter.mp hn).2.1⟩
  let g (n : ℕ) : ℂ := a n * χ (n : ZMod q) * Complex.exp ((-(s.im * Real.log n) : ℝ) * Complex.I)
  obtain ⟨k, hk, hp⟩ :=
    cgl_remove_real_weight W g (zero_lt_one.trans_le hB) (hσ.trans hs) (N := U)
      (fun n hn ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Ioc.mp (hW n hn).1).2))
      (fun n hn ↦ by
        have hn₀ : n ≠ 0 :=
          Nat.ne_of_gt (Nat.zero_lt_one.trans_le hX |>.trans (Finset.mem_Ioc.mp (hW n hn).1).1)
        exact Nat.cast_le.mpr ((hW n hn).2 ▸ Nat.pow_log_le_self 2 hn₀))
  have he :
    (∑ n ∈ W, ((n : ℝ) ^ (-s.re)) • g n) =
      hybridDirichletPoly W (fun n ↦ a n * (n : ℂ) ^ (-(s.re : ℂ)) * χ (n : ZMod q)) s.im := by
    unfold hybridDirichletPoly
    apply Finset.sum_congr rfl
    intro n _
    rw [Complex.real_smul, Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast,
      Complex.ofReal_neg]
    dsimp only [g]
    ring
  rw [he] at hp
  have hden : (0 : ℝ) ≤ 9 * (Nat.log 2 U + 1 : ℕ) :=
    mul_nonneg (by norm_num only) (Nat.cast_nonneg _)
  refine ⟨j, hj, i, k, hk, ?_⟩
  simp only [W, Finset.filter_filter, and_assoc] at hp
  dsimp only [hybridDirichletPoly]
  exact
    ((div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hB hs) hden).trans
          ((mul_one_div _ _).symm.le.trans
            (mul_le_mul_of_nonneg_left hlarge (Real.rpow_nonneg (zero_le_one.trans hB) _)))).trans
      hp

private theorem cgl_convex_power_join (p : ℕ) {D x y B : ℝ} (hD : 0 < D) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hB : y ^ (p + 1) ≤ D ^ p * B) : (x + y) ^ (p + 1) ≤ (D + 1) ^ p * (x ^ (p + 1) + B) := by
  have hE : 0 < D + 1 := add_pos hD zero_lt_one
  have hconv :=
    (convexOn_pow (𝕜 := ℝ) (p + 1)).2 (show x ∈ Set.Ici (0 : ℝ) from hx)
      (show y / D ∈ Set.Ici (0 : ℝ) from div_nonneg hy hD.le)
      (one_div_nonneg.mpr hE.le : 0 ≤ 1 / (D + 1)) (div_nonneg hD.le hE.le : 0 ≤ D / (D + 1))
      (by
        rw [← add_div, add_comm (1 : ℝ) D]; exact div_self hE.ne')
  simp only [smul_eq_mul] at hconv
  have ht : 1 / (D + 1) * x + D / (D + 1) * (y / D) = (x + y) / (D + 1) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul, mul_div_cancel₀ _ hD.ne', ← add_div]
  have hy' : D * (y / D) ^ (p + 1) ≤ B := by
    rw [div_pow, pow_succ D, ← mul_div_assoc, mul_comm D (y ^ (p + 1)),
      mul_div_mul_right _ _ hD.ne']
    exact (div_le_iff₀ (pow_pos hD _)).mpr (by rwa [mul_comm])
  rw [ht, div_pow] at hconv
  have he :
    1 / (D + 1) * x ^ (p + 1) + D / (D + 1) * (y / D) ^ (p + 1) =
      (x ^ (p + 1) + D * (y / D) ^ (p + 1)) / (D + 1) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul, ← add_div]
  rw [he] at hconv
  have hs := hconv.trans (div_le_div_of_nonneg_right (add_le_add le_rfl hy') hE.le)
  rw [pow_succ (D + 1), ← div_div] at hs
  exact
    (div_le_iff₀ (pow_pos hE _)).mp ((div_le_div_iff_of_pos_right hE).mp hs) |>.trans_eq
      (mul_comm _ _)

/-- Sum powers of the norms of all aligned dyadic block sums inside the
interval of length `2^d` beginning at `a`, including the full interval. -/
noncomputable def cglDyadicEnergy (p : ℕ) (g : ℕ → ℂ) (a : ℕ) : ℕ → ℝ
  | 0 => ‖g a‖ ^ (p + 1)
  | d + 1 =>
    ‖∑ n ∈ Finset.range (2 ^ (d + 1)), g (a + n)‖ ^ (p + 1) + cglDyadicEnergy p g a d +
      cglDyadicEnergy p g (a + 2 ^ d) d

private theorem cgl_dyadic_energy_nonneg (p : ℕ) (g : ℕ → ℂ) (a d : ℕ) :
    0 ≤ cglDyadicEnergy p g a d := by
  induction d generalizing a with
  | zero => exact pow_nonneg (norm_nonneg _) _
  | succ d ih =>
    exact add_nonneg (add_nonneg (pow_nonneg (norm_nonneg _) _) (ih a)) (ih (a + 2 ^ d))

private theorem cgl_dyadic_top_pow_le (p : ℕ) (g : ℕ → ℂ) (a d : ℕ) :
    ‖∑ n ∈ Finset.range (2 ^ d), g (a + n)‖ ^ (p + 1) ≤ cglDyadicEnergy p g a d := by
  cases d with
  | zero => simp only [pow_zero, Finset.sum_range_one, add_zero, cglDyadicEnergy, le_refl]
  | succ d =>
    exact
      (le_add_of_nonneg_right (cgl_dyadic_energy_nonneg p g a d)).trans
        (le_add_of_nonneg_right (cgl_dyadic_energy_nonneg p g (a + 2 ^ d) d))

private theorem cgl_prefix_split (g : ℕ → ℂ) (a m k : ℕ) (hm : m ≤ k) :
    (∑ n ∈ Finset.range k, g (a + n)) =
      (∑ n ∈ Finset.range m, g (a + n)) + ∑ n ∈ Finset.range (k - m), g (a + m + n) := by
  conv_lhs => rw [← Nat.add_sub_of_le hm]
  rw [Finset.sum_range_add]
  simp only [Nat.add_assoc]

/-- The maximal prefix moment costs at most the number of dyadic levels to power p
times the energy of all aligned block sums. The prefix length can vary by sample. -/
theorem cgl_dyadic_prefix_pow_le (p : ℕ) (g : ℕ → ℂ) (a d : ℕ) {k : ℕ} (hk : k ≤ 2 ^ d) :
    ‖∑ n ∈ Finset.range k, g (a + n)‖ ^ (p + 1) ≤ ((d : ℝ) + 1) ^ p * cglDyadicEnergy p g a d := by
  induction d generalizing a k with
  | zero =>
    have hk' : k = 0 ∨ k = 1 := by
      have : k ≤ 1 := by simpa only [pow_zero] using hk
      exact Nat.le_one_iff_eq_zero_or_eq_one.mp this
    rcases hk' with rfl | rfl
    · simpa only [Finset.sum_range_zero, norm_zero, Nat.cast_zero, zero_add, one_pow, one_mul,
        zero_pow (Nat.succ_ne_zero p), cglDyadicEnergy] using
        (pow_nonneg (norm_nonneg (g a)) (p + 1))
    · simp only [Finset.sum_range_one, add_zero, Nat.cast_zero, zero_add, one_pow, one_mul,
        cglDyadicEnergy, le_refl]
  | succ d ih =>
    let L := cglDyadicEnergy p g a d
    let R := cglDyadicEnergy p g (a + 2 ^ d) d
    have hL : 0 ≤ L := cgl_dyadic_energy_nonneg p g a d
    have hR : 0 ≤ R := cgl_dyadic_energy_nonneg p g (a + 2 ^ d) d
    have hd : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
    have hdepth : 0 ≤ (d : ℝ) + 1 := add_nonneg hd zero_le_one
    have htwo : 0 ≤ (d : ℝ) + 2 := add_nonneg hd zero_le_two
    have hpow := pow_nonneg htwo p
    have hbudget : L + R ≤ cglDyadicEnergy p g a (d + 1) := by
      rw [cglDyadicEnergy, add_assoc]
      exact le_add_of_nonneg_left (pow_nonneg (norm_nonneg _) _)
    have hmono :
      ((d : ℝ) + 2) ^ p * (L + R) ≤
        (((d + 1 : ℕ) : ℝ) + 1) ^ p * cglDyadicEnergy p g a (d + 1) := by
      push_cast
      rw [add_assoc, show (1 + 1 : ℝ) = 2 from by norm_num only]
      exact mul_le_mul_of_nonneg_left hbudget hpow
    refine le_trans ?_ hmono
    by_cases h : k ≤ 2 ^ d
    · have hleft := ih a h
      change _ ≤ ((d : ℝ) + 1) ^ p * L at hleft
      exact
        hleft.trans
          (mul_le_mul (pow_le_pow_left₀ hdepth (by linarith only : (d : ℝ) + 1 ≤ d + 2) _)
            (le_add_of_nonneg_right hR) hL hpow)
    have hmid : 2 ^ d ≤ k := (lt_of_not_ge h).le
    have hlen : k - 2 ^ d ≤ 2 ^ d := by
      rw [pow_succ, Nat.mul_two] at hk
      exact Nat.sub_le_iff_le_add.mpr hk
    let x := ‖∑ n ∈ Finset.range (2 ^ d), g (a + n)‖
    let y := ‖∑ n ∈ Finset.range (k - 2 ^ d), g (a + 2 ^ d + n)‖
    have hx : x ^ (p + 1) ≤ L := cgl_dyadic_top_pow_le p g a d
    have hy : y ^ (p + 1) ≤ ((d : ℝ) + 1) ^ p * R := ih (a + 2 ^ d) hlen
    have hc : (x + y) ^ (p + 1) ≤ ((d : ℝ) + 2) ^ p * (L + R) := by
      have h :=
        cgl_convex_power_join p (add_pos_of_nonneg_of_pos hd zero_lt_one)
          (show 0 ≤ x from norm_nonneg _) (show 0 ≤ y from norm_nonneg _) hy
      rw [add_assoc, show (1 + 1 : ℝ) = 2 from by norm_num only] at h
      exact h.trans (mul_le_mul_of_nonneg_left (add_le_add hx le_rfl) hpow)
    rw [cgl_prefix_split g a (2 ^ d) k hmid]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) _).trans hc

/-- For a polynomial supported before the dyadic cutoff, a large prefix
contributes to the sum of fixed block energies at the same sample height. -/
theorem cgl_hybrid_prefix_energy {q : ℕ} (χ : DirichletCharacter ℂ q) (W : Finset ℕ) (a : ℕ → ℂ)
    (t : ℝ) (p : ℕ) {k d : ℕ} (hk : k ≤ 2 ^ d) :
    let g : ℕ → ℂ := fun n ↦
      if n ∈ W then a n * χ (n : ZMod q) * Complex.exp ((-(t * Real.log n) : ℝ) * Complex.I) else 0
    ‖hybridDirichletPoly (W.filter fun n ↦ n < k) (fun n ↦ a n * χ (n : ZMod q)) t‖ ^ (p + 1) ≤
      ((d : ℝ) + 1) ^ p * cglDyadicEnergy p g 0 d := by
  intro g
  have hW : (Finset.range k).filter (fun n ↦ n ∈ W) = W.filter (fun n ↦ n < k) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, and_comm]
  simpa only [g, zero_add, ← Finset.sum_filter, hW, hybridDirichletPoly] using
    cgl_dyadic_prefix_pow_le p g 0 d hk

private theorem cgl_dyadic_level_split (g : ℕ → ℂ) (a d j p : ℕ) (hj : j ≤ d) :
    let E (a i : ℕ) := ‖∑ n ∈ Finset.range (2 ^ j), g (a + i * 2 ^ j + n)‖ ^ (p + 1)
    (∑ i ∈ Finset.range (2 ^ (d + 1 - j)), E a i) =
      (∑ i ∈ Finset.range (2 ^ (d - j)), E a i) +
        ∑ i ∈ Finset.range (2 ^ (d - j)), E (a + 2 ^ d) i := by
  intro E
  have he : d + 1 - j = d - j + 1 := Nat.succ_sub hj
  rw [he, pow_succ, Nat.mul_two, Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hoff : 2 ^ (d - j) * 2 ^ j = (2 : ℕ) ^ d := by rw [← pow_add, Nat.sub_add_cancel hj]
  simp only [E, Nat.add_mul, hoff, Nat.add_assoc]

/-- At each level the energy sums over a fixed partition into aligned blocks.
This form permits averaging each level over the full family of samples. -/
theorem cgl_dyadic_energy_levels (p : ℕ) (g : ℕ → ℂ) (a d : ℕ) :
    cglDyadicEnergy p g a d =
      ∑ j ∈ Finset.range (d + 1),
        ∑ i ∈ Finset.range (2 ^ (d - j)),
          ‖∑ n ∈ Finset.range (2 ^ j), g (a + i * 2 ^ j + n)‖ ^ (p + 1) := by
  induction d generalizing a with
  | zero =>
    simp only [cglDyadicEnergy, zero_add, Finset.sum_range_one, Nat.sub_zero, pow_zero, zero_mul,
      add_zero]
  | succ d ih =>
    conv_rhs => rw [Finset.sum_range_succ]
    rw [cglDyadicEnergy, ih a, ih (a + 2 ^ d)]
    simp only [Nat.sub_self, pow_zero, Finset.sum_range_one, zero_mul, add_zero]
    rw [add_assoc, add_comm (‖∑ n ∈ Finset.range (2 ^ (d + 1)), g (a + n)‖ ^ (p + 1)), ←
      Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    exact (cgl_dyadic_level_split g a d j p (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).symm

/-- Reduce a count of large hybrid prefixes to a sum of positive integer moments over
the fixed dyadic partitions. The same support and coefficients serve all samples. -/
theorem cgl_hybrid_prefix_count {ι : Type*} {q : ℕ} (S : Finset ι) (χ : ι → DirichletCharacter ℂ q)
    (t : ι → ℝ) (W : Finset ℕ) (a : ℕ → ℂ) (k : ι → ℕ) (d p : ℕ) {V : ℝ} (hV : 0 ≤ V)
    (hk : ∀ i ∈ S, k i ≤ 2 ^ d)
    (hlarge :
      ∀ i ∈ S,
        V ≤
          ‖hybridDirichletPoly (W.filter (fun n ↦ n < k i)) (fun n ↦ a n * χ i (n : ZMod q))
              (t i)‖) :
    let g (i : ι) (n : ℕ) :=
      if n ∈ W then a n * χ i (n : ZMod q) * Complex.exp ((-(t i * Real.log n) : ℝ) * Complex.I)
      else 0
    (S.card : ℝ) * V ^ (p + 1) ≤
      ((d : ℝ) + 1) ^ p *
        ∑ j ∈ Finset.range (d + 1),
          ∑ b ∈ Finset.range (2 ^ (d - j)),
            ∑ i ∈ S, ‖∑ n ∈ Finset.range (2 ^ j), g i (b * 2 ^ j + n)‖ ^ (p + 1) := by
  intro g
  have he : (∑ _ ∈ S, V ^ (p + 1)) = (S.card : ℝ) * V ^ (p + 1) := by
    rw [Finset.sum_const, nsmul_eq_mul]
  calc
    _ = ∑ _ ∈ S, V ^ (p + 1) := he.symm
    _ ≤ ∑ i ∈ S, ((d : ℝ) + 1) ^ p * cglDyadicEnergy p (g i) 0 d :=
      Finset.sum_le_sum fun i hi ↦
        (pow_le_pow_left₀ hV (hlarge i hi) _).trans
          (cgl_hybrid_prefix_energy (χ i) W a (t i) p (hk i hi))
    _ = _ := by
      rw [← Finset.mul_sum]
      simp_rw [cgl_dyadic_energy_levels, zero_add]
      conv_lhs =>
        arg 2; rw [Finset.sum_comm]; enter [2, j]; rw [Finset.sum_comm]

/-- Represent the integer power of a fixed block on the full amplified cutoff.
Its uniform coefficient cap is accompanied by an absolute coefficient sum
bounded by the power of the original absolute sum. -/
theorem cgl_poly_power_norm_sum {q X : ℕ} (S : Finset ℕ) (hS : S ⊆ Finset.Ioc 0 X) (hX : 1 ≤ X)
    (a : ℕ → ℂ) (k : ℕ) {A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) (ha : ∀ n ∈ S, ‖a n‖ ≤ A)
    (hd : ∀ n ∈ Finset.Ioc 0 (X ^ k), (n.divisors.card : ℝ) ≤ D) :
    ∃ b : ℕ → ℂ,
      (∀ n ∈ Finset.Ioc 0 (X ^ k), ‖b n‖ ≤ (D * A) ^ k) ∧
        (∑ n ∈ Finset.Ioc 0 (X ^ k), ‖b n‖) ≤ (∑ n ∈ S, ‖a n‖) ^ k ∧
        ∀ (χ : DirichletCharacter ℂ q) (t : ℝ),
          hybridDirichletPoly (Finset.Ioc 0 (X ^ k)) (fun n ↦ b n * χ (n : ZMod q)) t =
            hybridDirichletPoly S (fun n ↦ a n * χ (n : ZMod q)) t ^ k := by
  induction k with
  | zero =>
    have he : Finset.Ioc 0 1 = ({1} : Finset ℕ) := by decide
    refine ⟨fun _ ↦ 1, ?_, ?_, ?_⟩
    · exact fun _ _ ↦ by rw [norm_one, pow_zero]
    · simp only [pow_zero, he, Finset.sum_singleton, norm_one, le_refl]
    · intro χ t
      simp only [pow_zero, he, hybridDirichletPoly, Finset.sum_singleton, Nat.cast_one, map_one,
        Real.log_one, mul_zero, neg_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
  | succ k ih =>
    have hcut : X ^ k ≤ X ^ (k + 1) := pow_le_pow_right₀ hX (Nat.le_succ k)
    obtain ⟨b, hb, hmass, he⟩ :=
      ih fun n hn ↦
        hd n (Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hn).1, (Finset.mem_Ioc.mp hn).2.trans hcut⟩)
    rw [pow_succ] at hd ⊢
    refine ⟨productCoeff (Finset.Ioc 0 (X ^ k)) S b a, ?_, ?_, ?_⟩
    · intro n hn
      have hB := pow_nonneg (mul_nonneg hD hA) k
      exact
        (norm_productCoeff_le (Finset.mem_Ioc.mp hn).1 hB hA hb ha).trans
          ((mul_le_mul_of_nonneg_right (hd n hn) (mul_nonneg hB hA)).trans_eq (by ring))
    · exact
        (product_coeff_norm_sum_le Finset.Subset.rfl hS b a).trans
          (mul_le_mul_of_nonneg_right hmass (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
    · intro χ t
      rw [poly_product_eq _ _ Finset.Subset.rfl hS b a, he, pow_succ]

/-- Amplify each block with a common bound on its new coefficients.
Summing their squared norms preserves the energy budget for the whole
partition instead of paying the ambient length for each block. -/
theorem cgl_block_power_energy_bounded {ι : Type*} {q X : ℕ} (J : Finset ι) (S : ι → Finset ℕ)
    (hS : ∀ j ∈ J, S j ⊆ Finset.Ioc 0 X) (hcard : (∑ j ∈ J, (S j).card) ≤ X) (hX : 1 ≤ X)
    (a : ℕ → ℂ) (K : ℕ) {A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) (ha : ∀ j ∈ J, ∀ n ∈ S j, ‖a n‖ ≤ A)
    (hd : ∀ n ∈ Finset.Ioc 0 (X ^ (K + 1)), (n.divisors.card : ℝ) ≤ D) :
    ∃ b : ι → ℕ → ℂ,
      (∑ j ∈ J, ∑ n ∈ Finset.Ioc 0 (X ^ (K + 1)), ‖b j n‖ ^ 2) ≤
          (D * A) ^ (K + 1) * A ^ (K + 1) * (X : ℝ) ^ (K + 1) ∧
        (∀ j ∈ J, ∀ n ∈ Finset.Ioc 0 (X ^ (K + 1)), ‖b j n‖ ≤ (D * A) ^ (K + 1)) ∧
        ∀ j ∈ J,
          ∀ (χ : DirichletCharacter ℂ q) (t : ℝ),
            hybridDirichletPoly (Finset.Ioc 0 (X ^ (K + 1))) (fun n ↦ b j n * χ (n : ZMod q)) t =
              hybridDirichletPoly (S j) (fun n ↦ a n * χ (n : ZMod q)) t ^ (K + 1) := by
  classical
  let U := Finset.Ioc 0 (X ^ (K + 1))
  let B : ℝ := (D * A) ^ (K + 1)
  have hB : 0 ≤ B := pow_nonneg (mul_nonneg hD hA) _
  choose b hb hmass he using fun j hj ↦
    cgl_poly_power_norm_sum (q := q) (S j) (hS j hj) hX a (K + 1) hA hD (ha j hj) hd
  let c (j : ι) := if hj : j ∈ J then b j hj else fun _ ↦ 0
  refine
    ⟨c, ?_, (fun j hj n hn ↦ by simpa only [c, dite_eq_left hj] using hb j hj n hn), fun j hj ↦ by
      simpa only [c, dite_eq_left hj] using he j hj⟩
  have hsize : (∑ j ∈ J, ((S j).card : ℝ)) ≤ (X : ℝ) := by exact_mod_cast hcard
  have hlocal (j : ι) (hj : j ∈ J) :
    (∑ n ∈ U, ‖c j n‖ ^ 2) ≤ B * A ^ (K + 1) * (X : ℝ) ^ K * (S j).card := by
    have hs : (∑ n ∈ S j, ‖a n‖) ≤ A * (S j).card := by
      refine (Finset.sum_le_sum (ha j hj)).trans_eq ?_
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hjX : ((S j).card : ℝ) ≤ (X : ℝ) := by
      have h := Finset.card_le_card (hS j hj)
      rw [Nat.card_Ioc, Nat.sub_zero] at h
      exact Nat.cast_le.mpr h
    calc
      _ ≤ ∑ n ∈ U, B * ‖c j n‖ := by
        apply Finset.sum_le_sum
        intro n hn
        rw [sq]
        exact
          mul_le_mul_of_nonneg_right (by simpa only [c, dite_eq_left hj] using hb j hj n hn)
            (norm_nonneg _)
      _ ≤ B * (A * (S j).card) ^ (K + 1) := by
        rw [← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ hB
        exact
          (by simpa only [c, dite_eq_left hj] using hmass j hj :
                (∑ n ∈ U, ‖c j n‖) ≤ (∑ n ∈ S j, ‖a n‖) ^ (K + 1)).trans
            (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hs _)
      _ ≤ _ := by
        rw [mul_pow, pow_succ ((S j).card : ℝ), ← mul_assoc, ← mul_assoc]
        exact
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hjX _)
              (mul_nonneg hB (pow_nonneg hA _)))
            (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ j ∈ J, B * A ^ (K + 1) * (X : ℝ) ^ K * (S j).card := Finset.sum_le_sum hlocal
    _ ≤ B * A ^ (K + 1) * (X : ℝ) ^ K * X := by
      rw [← Finset.mul_sum]
      exact
        mul_le_mul_of_nonneg_left hsize
          (mul_nonneg (mul_nonneg hB (pow_nonneg hA _)) (pow_nonneg (Nat.cast_nonneg _) _))
    _ = _ := by rw [pow_succ (X : ℝ), ← mul_assoc]

/-- For one partition level, amplify every block to exponent K + 1. The sum of
their squared coefficient norms is bounded at the same scale as one amplified
polynomial, provided the total number of input indices is at most X. -/
theorem cgl_block_power_energy {ι : Type*} {q X : ℕ} (J : Finset ι) (S : ι → Finset ℕ)
    (hS : ∀ j ∈ J, S j ⊆ Finset.Ioc 0 X) (hcard : (∑ j ∈ J, (S j).card) ≤ X) (hX : 1 ≤ X)
    (a : ℕ → ℂ) (K : ℕ) {A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) (ha : ∀ j ∈ J, ∀ n ∈ S j, ‖a n‖ ≤ A)
    (hd : ∀ n ∈ Finset.Ioc 0 (X ^ (K + 1)), (n.divisors.card : ℝ) ≤ D) :
    ∃ b : ι → ℕ → ℂ,
      (∑ j ∈ J, ∑ n ∈ Finset.Ioc 0 (X ^ (K + 1)), ‖b j n‖ ^ 2) ≤
          (D * A) ^ (K + 1) * A ^ (K + 1) * (X : ℝ) ^ (K + 1) ∧
        ∀ j ∈ J,
          ∀ (χ : DirichletCharacter ℂ q) (t : ℝ),
            hybridDirichletPoly (Finset.Ioc 0 (X ^ (K + 1))) (fun n ↦ b j n * χ (n : ZMod q)) t =
              hybridDirichletPoly (S j) (fun n ↦ a n * χ (n : ZMod q)) t ^ (K + 1) := by
  obtain ⟨b, henergy, _, heq⟩ :=
    cgl_block_power_energy_bounded (q := q) J S hS hcard hX a K hA hD ha hd
  exact ⟨b, henergy, heq⟩

/-- Apply the separated hybrid second moment to every powered block.
The resulting moment of order `2 * (K + 1)` pays the coefficient energy
once per partition level. -/
theorem cgl_block_power_moment {ι : Type*} {q X : ℕ} [NeZero q] (J : Finset ι) (S : ι → Finset ℕ)
    (hS : ∀ j ∈ J, S j ⊆ Finset.Ioc 0 X) (hcard : (∑ j ∈ J, (S j).card) ≤ X) (hX : 1 ≤ X)
    (a : ℕ → ℂ) (K : ℕ) {A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) (ha : ∀ j ∈ J, ∀ n ∈ S j, ‖a n‖ ≤ A)
    (hd : ∀ n ∈ Finset.Ioc 0 (X ^ (K + 1)), (n.divisors.card : ℝ) ≤ D) {T r : ℝ} (hT : 1 ≤ T)
    (hr : 0 < r) (H : DirichletCharacter ℂ q → Finset ℝ) (hH : ∀ χ, ∀ t ∈ H χ, |t| + r ≤ T)
    (hsep : ∀ χ, ∀ s ∈ H χ, ∀ t ∈ H χ, s ≠ t → 2 * r ≤ |s - t|) :
    let M : ℝ := ((X ^ (K + 1) : ℕ) : ℝ)
    (∑ j ∈ J,
        ∑ χ,
          ∑ t ∈ H χ, ‖hybridDirichletPoly (S j) (fun n ↦ a n * χ (n : ZMod q)) t‖ ^ (2 * (K + 1))) ≤
      (96 * Real.pi * (1 + 2 * r ^ 2 * Real.log M ^ 2) / r) * (M + q * T) *
        ((D * A) ^ (K + 1) * A ^ (K + 1) * M) := by
  intro M
  let U := Finset.Ioc 0 (X ^ (K + 1))
  let C := (96 * Real.pi * (1 + 2 * r ^ 2 * Real.log M ^ 2) / r) * (M + q * T)
  have hM : 0 < M := Nat.cast_pos.mpr (pow_pos (Nat.zero_lt_one.trans_le hX) _)
  have hC : 0 ≤ C := by
    have hlog := mul_nonneg (mul_nonneg zero_le_two (sq_nonneg r)) (sq_nonneg (Real.log M))
    exact
      mul_nonneg
        (div_nonneg
          (mul_nonneg (mul_nonneg (by norm_num only) Real.pi_pos.le) (add_nonneg zero_le_one hlog))
          hr.le)
        (add_nonneg hM.le (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hT)))
  obtain ⟨b, henergy, he⟩ := cgl_block_power_energy (q := q) J S hS hcard hX a K hA hD ha hd
  let E (j : ι) : ℝ := ∑ n ∈ U, ‖b j n‖ ^ 2
  have hm (j : ι) (hj : j ∈ J) :
    (∑ χ, ∑ t ∈ H χ, ‖hybridDirichletPoly (S j) (fun n ↦ a n * χ (n : ZMod q)) t‖ ^ (2 * (K + 1))) ≤
      C * E j := by
    have hEj : 0 ≤ E j := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hnorm : E j / M * M = E j := div_mul_cancel₀ _ hM.ne'
    have hh :=
      separated_moment_of_coeff_energy U (Finset.Subset.rfl) hT hr H hH hsep (b j)
        (div_nonneg hEj hM.le) hnorm.ge
    have hleft (χ : DirichletCharacter ℂ q) (t : ℝ) :
      ‖hybridDirichletPoly U (fun n ↦ b j n * χ (n : ZMod q)) t‖ ^ 2 =
        ‖hybridDirichletPoly (S j) (fun n ↦ a n * χ (n : ZMod q)) t‖ ^ (2 * (K + 1)) := by
      rw [he j hj χ t, norm_pow, ← pow_mul, Nat.mul_comm]
    simp only [hleft] at hh
    refine hh.trans_eq ?_
    dsimp only [C]
    change
      (96 * Real.pi * (E j / M + 2 * r ^ 2 * (Real.log M ^ 2 * (E j / M))) / r) *
          ((M + q * T) * M) =
        _
    rw [← mul_assoc (2 * r ^ 2), ← one_add_mul, ← mul_assoc (96 * Real.pi), mul_div_right_comm,
      mul_comm (M + q * T), ← mul_assoc, mul_assoc _ (E j / M), div_mul_cancel₀ _ hM.ne']
    ring
  calc
    _ ≤ ∑ j ∈ J, C * E j := Finset.sum_le_sum hm
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (by simpa only [E, U, M, Nat.cast_pow] using henergy) hC

private theorem cgl_dyadic_block_polynomial {q : ℕ} (χ : DirichletCharacter ℂ q) (W : Finset ℕ)
    (a : ℕ → ℂ) (t : ℝ) (j b : ℕ) :
    let f (n : ℕ) := a n * χ (n : ZMod q) * Complex.exp ((-(t * Real.log n) : ℝ) * Complex.I)
    (∑ n ∈ Finset.range (2 ^ j), if b * 2 ^ j + n ∈ W then f (b * 2 ^ j + n) else 0) =
      hybridDirichletPoly (W.filter (fun n ↦ n / 2 ^ j = b)) (fun n ↦ a n * χ (n : ZMod q)) t := by
  intro f
  let u : ℕ := 2 ^ j
  have hu : 0 < u := pow_pos (by decide) _
  have hW :
    (Finset.Ico (b * u) (b * u + u)).filter (fun n ↦ n ∈ W) = W.filter (fun n ↦ n / u = b) := by
    ext n
    have hdiv : n / u = b ↔ b * u ≤ n ∧ n < b * u + u := by
      constructor
      · intro h
        constructor
        · exact (Nat.le_div_iff_mul_le hu).mp h.ge
        · have hh : n / u < b + 1 := h ▸ Nat.lt_succ_self b
          exact (Nat.div_lt_iff_lt_mul hu).mp hh |>.trans_le (by rw [Nat.succ_mul])
      · intro h
        apply le_antisymm
        · apply Nat.le_of_lt_succ
          exact (Nat.div_lt_iff_lt_mul hu).mpr (by simpa only [Nat.succ_mul] using h.2)
        · exact (Nat.le_div_iff_mul_le hu).mpr h.1
    simp only [Finset.mem_filter, Finset.mem_Ico, hdiv, and_comm]
  change (∑ n ∈ Finset.range u, if b * u + n ∈ W then f (b * u + n) else 0) = _
  have he := Finset.sum_Ico_eq_sum_range (fun n ↦ if n ∈ W then f n else 0) (b * u) (b * u + u)
  rw [Nat.add_sub_cancel_left] at he
  rw [← he, ← Finset.sum_filter, hW]
  rfl

/-- Every large prefix has a large block in the fixed dyadic partition.
The loss is only the number of levels, and the block remains a subset
of the original polynomial support. -/
theorem cgl_hybrid_prefix_large_block {q : ℕ} (χ : DirichletCharacter ℂ q) (W : Finset ℕ)
    (a : ℕ → ℂ) (t : ℝ) {k d : ℕ} (hk : k ≤ 2 ^ d) {V : ℝ}
    (hV : V ≤ ‖hybridDirichletPoly (W.filter (fun n ↦ n < k)) (fun n ↦ a n * χ (n : ZMod q)) t‖) :
    ∃ j ∈ Finset.range (d + 1),
      ∃ b ∈ Finset.range (2 ^ (d - j)),
        V / ((d : ℝ) + 1) ≤
          ‖hybridDirichletPoly (W.filter (fun n ↦ n / 2 ^ j = b)) (fun n ↦ a n * χ (n : ZMod q))
              t‖ := by
  classical
  let f (n : ℕ) := a n * χ (n : ZMod q) * Complex.exp ((-(t * Real.log n) : ℝ) * Complex.I)
  let g (n : ℕ) := if n ∈ W then f n else 0
  obtain ⟨j, hj, c, hc, _, hc', hlarge⟩ := exists_dyadic_block_ge g d 0 k (dvd_zero _) hk
  let b := c / 2 ^ j
  have hbc : b * 2 ^ j = c := Nat.div_mul_cancel hc
  have hmul : 2 ^ (d - j) * 2 ^ j = 2 ^ d := by rw [← pow_add, Nat.sub_add_cancel hj]
  have hbr : b < 2 ^ (d - j) := by
    have he : b * 2 ^ j < 2 ^ (d - j) * 2 ^ j := by
      rw [hbc, hmul]
      exact
        (Nat.lt_add_of_pos_right (pow_pos (by decide : (0 : ℕ) < 2) j)).trans_le
          (by simpa only [Nat.zero_add] using hc')
    exact Nat.lt_of_mul_lt_mul_right he
  have hsum :
    (∑ n ∈ Finset.Ico 0 (0 + k), g n) =
      hybridDirichletPoly (W.filter (fun n ↦ n < k)) (fun n ↦ a n * χ (n : ZMod q)) t := by
    have he : (Finset.range k).filter (fun n ↦ n ∈ W) = W.filter (fun n ↦ n < k) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_range, and_comm]
    simp only [Nat.zero_add, Nat.Ico_zero_eq_range, g, ← Finset.sum_filter, he, hybridDirichletPoly,
      f]
  have hblock :
    (∑ n ∈ Finset.Ico c (c + 2 ^ j), g n) =
      hybridDirichletPoly (W.filter (fun n ↦ n / 2 ^ j = b)) (fun n ↦ a n * χ (n : ZMod q)) t := by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, ← hbc]
    exact cgl_dyadic_block_polynomial χ W a t j b
  rw [hsum, hblock] at hlarge
  refine ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), b, Finset.mem_range.mpr hbr, ?_⟩
  exact (div_le_iff₀ (Nat.cast_add_one_pos d)).mpr ((hV.trans hlarge).trans_eq (mul_comm _ _))

/-- If each sample pairs every failed sign choice injectively with a
successful choice, some common choice succeeds on at least half the samples.
The bound follows by counting the successful sample-choice pairs twice. -/
private theorem cgl_count_of_sign_flips {ι β : Type*} [Finite β] [Nonempty β] (S : Finset ι)
    (P : ι → β → Prop) [DecidableRel P] (flip : ι → β → β)
    (hinj : ∀ i ∈ S, Function.Injective (flip i)) (hflip : ∀ i ∈ S, ∀ s, ¬P i s → P i (flip i s))
    {B : ℕ} (hB : ∀ s, (S.filter (fun i ↦ P i s)).card ≤ B) : S.card ≤ 2 * B := by
  let _ := Fintype.ofFinite β
  let G (i : ι) := Finset.univ.filter (P i)
  have hrow (i : ι) (hi : i ∈ S) : Fintype.card β ≤ 2 * (G i).card := by
    let F := Finset.univ.filter (fun s ↦ ¬P i s)
    have hFG : F.card ≤ (G i).card :=
      Finset.card_le_card_of_injOn (flip i)
        (fun s hs ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hflip i hi s (Finset.mem_filter.mp hs).2⟩)
        (fun _ _ _ _ he ↦ hinj i hi he)
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset β)) (p := P i)
    change (G i).card + F.card = Finset.univ.card at h
    rw [← Finset.card_univ, ← h, two_mul]
    exact Nat.add_le_add_left hFG _
  have hsum : (∑ i ∈ S, (G i).card) ≤ Fintype.card β * B := by
    calc
      _ = ∑ i ∈ S, ∑ s : β, if P i s then 1 else 0 := by
        simp only [G, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_one]
      _ = ∑ s : β, (S.filter (fun i ↦ P i s)).card := by
        rw [Finset.sum_comm]
        simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_one]
      _ ≤ ∑ _ : β, B := Finset.sum_le_sum fun s _ ↦ hB s
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Nat.cast_id]
  have h := Finset.sum_le_sum hrow
  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at h
  have ht := h.trans (Nat.mul_le_mul_left 2 hsum)
  rw [mul_left_comm] at ht
  rw [Nat.cast_id, Nat.mul_comm S.card] at ht
  exact Nat.le_of_mul_le_mul_left ht Fintype.card_pos

/-- Encode a Boolean sign as a complex scalar without changing norms. -/
private def cglBoolSign (s : Bool) : ℂ :=
  if s then 1 else -1

/-- Both encoded signs have norm one. -/
private theorem cgl_bool_sign_norm (s : Bool) : ‖cglBoolSign s‖ = 1 := by
  cases s <;> simp only [cglBoolSign, Bool.false_eq_true, ite_false, ite_true, norm_neg, norm_one]

/-- Toggling the Boolean sign negates its complex value. -/
private theorem cgl_bool_sign_not (s : Bool) : cglBoolSign (!s) = -cglBoolSign s := by
  cases s <;>
    simp only [cglBoolSign, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false, ite_true,
      neg_neg]

/-- A fixed dyadic level can share one signed coefficient sequence among
its samples. Flipping the sign of a large block changes the polynomial by
twice that block, so a failed choice always flips to a successful one. -/
private theorem cgl_signed_level_count {ι : Type*} {q : ℕ} (S : Finset ι)
    (χ : ι → DirichletCharacter ℂ q) (t : ι → ℝ) (W : Finset ℕ) (a : ℕ → ℂ) (j m : ℕ) (hm : 0 < m)
    (hW : ∀ n ∈ W, n / 2 ^ j < m) {V : ℝ}
    (hblock :
      ∀ i ∈ S,
        ∃ b < m,
          V ≤
            ‖hybridDirichletPoly (W.filter (fun n ↦ n / 2 ^ j = b)) (fun n ↦ a n * χ i (n : ZMod q))
                (t i)‖)
    {A : ℝ} (ha : ∀ n ∈ W, ‖a n‖ ≤ A) {B : ℕ}
    (hlocal :
      ∀ (c : ℕ → ℂ),
        (∀ n ∈ W, ‖c n‖ ≤ A) →
          (S.filter
                (fun i ↦ V ≤ ‖hybridDirichletPoly W (fun n ↦ c n * χ i (n : ZMod q)) (t i)‖)).card ≤
            B) :
    S.card ≤ 2 * B := by
  classical
  let name (n : ℕ) : Fin m := ⟨n / 2 ^ j % m, Nat.mod_lt _ hm⟩
  let coeff (s : Fin m → Bool) (n : ℕ) := cglBoolSign (s (name n)) * a n
  let value (i : ι) (s : Fin m → Bool) :=
    hybridDirichletPoly W (fun n ↦ coeff s n * χ i (n : ZMod q)) (t i)
  let b (i : ι) : Fin m :=
    if hi : i ∈ S then ⟨(hblock i hi).choose, (hblock i hi).choose_spec.1⟩ else ⟨0, hm⟩
  let flip (i : ι) (s : Fin m → Bool) (r : Fin m) := if r = b i then !s r else s r
  have hflip (i : ι) : Function.Involutive (flip i) := by
    intro s
    funext r
    by_cases he : r = b i
    · simp only [flip, he, ite_true, Bool.not_not]
    · simp only [flip, he, ite_false]
  refine
    cgl_count_of_sign_flips S (fun i s ↦ V ≤ ‖value i s‖) flip (fun i _ ↦ (hflip i).injective) ?_ ?_
  · intro i hi s hbad
    let U := W.filter (fun n ↦ n / 2 ^ j = (b i).val)
    let v := hybridDirichletPoly U (fun n ↦ a n * χ i (n : ZMod q)) (t i)
    have hv : V ≤ ‖v‖ := by
      simpa only [v, U, b, dite_eq_left hi, Fin.val_mk] using (hblock i hi).choose_spec.2
    have he : value i s - value i (flip i s) = (2 * cglBoolSign (s (b i))) * v := by
      dsimp only [value, coeff, v, U, hybridDirichletPoly]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro n hn
      have hn' : (name n).val = n / 2 ^ j := Nat.mod_eq_of_lt (hW n hn)
      by_cases h : name n = b i
      · have hh := hn'.symm.trans (congrArg Fin.val h)
        rw [h, show flip i s (b i) = !s (b i) by simp only [flip, ite_eq_left rfl],
          cgl_bool_sign_not, ite_eq_left hh]
        ring
      · have hh : n / 2 ^ j ≠ (b i).val := fun he ↦ h (Fin.ext (hn'.trans he))
        rw [show flip i s (name n) = s (name n) by simp only [flip, ite_eq_right h],
          ite_eq_right hh, sub_self]
    have hn := norm_sub_le (value i s) (value i (flip i s))
    rw [he, norm_mul, norm_mul, cgl_bool_sign_norm, mul_one, Complex.norm_two] at hn
    exact le_of_not_gt fun h ↦ (not_lt_of_ge hn) (by linarith only [hv, lt_of_not_ge hbad, h])
  · intro s
    exact
      hlocal (coeff s) fun n hn ↦ by
        rw [show coeff s n = cglBoolSign (s (name n)) * a n from rfl, norm_mul, cgl_bool_sign_norm,
          one_mul]
        exact ha n hn

/-- A fixed-support large-value bound with a coefficient cap suffices for
arbitrary prefixes at the cost of twice the number of dyadic levels.
The common coefficient sequence is obtained by assigning signs to blocks. -/
theorem cgl_hybrid_prefix_count_of_signs {ι : Type*} {q : ℕ} (S : Finset ι)
    (χ : ι → DirichletCharacter ℂ q) (t : ι → ℝ) (W : Finset ℕ) (a : ℕ → ℂ) (k : ι → ℕ) (d : ℕ)
    (hpad : W ⊆ Finset.range (2 ^ d)) (hk : ∀ i ∈ S, k i ≤ 2 ^ d) {V A : ℝ}
    (ha : ∀ n ∈ W, ‖a n‖ ≤ A)
    (hlarge :
      ∀ i ∈ S,
        V ≤
          ‖hybridDirichletPoly (W.filter (fun n ↦ n < k i)) (fun n ↦ a n * χ i (n : ZMod q)) (t i)‖)
    {B : ℕ}
    (hlocal :
      ∀ (c : ℕ → ℂ),
        (∀ n ∈ W, ‖c n‖ ≤ A) →
          (S.filter
                (fun i ↦
                  V / ((d : ℝ) + 1) ≤
                    ‖hybridDirichletPoly W (fun n ↦ c n * χ i (n : ZMod q)) (t i)‖)).card ≤
            B) :
    S.card ≤ 2 * (d + 1) * B := by
  classical
  let P (j : ℕ) :=
    S.filter
      (fun i ↦
        ∃ b < 2 ^ (d - j),
          V / ((d : ℝ) + 1) ≤
            ‖hybridDirichletPoly (W.filter (fun n ↦ n / 2 ^ j = b)) (fun n ↦ a n * χ i (n : ZMod q))
                (t i)‖)
  have hsub : S ⊆ (Finset.range (d + 1)).biUnion P := by
    intro i hi
    obtain ⟨j, hj, b, hb, hv⟩ :=
      cgl_hybrid_prefix_large_block (χ i) W a (t i) (hk i hi) (hlarge i hi)
    exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr ⟨hi, b, Finset.mem_range.mp hb, hv⟩⟩
  refine ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans ?_
  have hP (j : ℕ) (hj : j ∈ Finset.range (d + 1)) : (P j).card ≤ 2 * B := by
    have hjd : j ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hpow : 2 ^ (d - j) * 2 ^ j = 2 ^ d := by rw [← pow_add, Nat.sub_add_cancel hjd]
    refine
      cgl_signed_level_count (P j) χ t W a j (2 ^ (d - j)) (pow_pos (by decide) _)
        (fun n hn ↦
          (Nat.div_lt_iff_lt_mul (pow_pos (by decide) _)).mpr
            (hpow ▸ Finset.mem_range.mp (hpad hn)))
        (fun i hi ↦ (Finset.mem_filter.mp hi).2) ha ?_
    intro c hc
    exact
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans
        (hlocal c hc)
  refine (Finset.sum_le_sum hP).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_id]
  ring

/-- Transfer an energy-linear large-value estimate for the amplified
polynomials to arbitrary prefixes. At each dyadic level, sum the local
counts using the energy of the whole partition. -/
theorem cgl_hybrid_prefix_count_of_power_energy {q X : ℕ} [NeZero q] (W : Finset ℕ)
    (hW : W ⊆ Finset.Ioc 0 X) (hX : 1 ≤ X) (d : ℕ) (hpad : W ⊆ Finset.range (2 ^ d)) (a : ℕ → ℂ)
    (K : ℕ) {A D C : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) (hC : 0 ≤ C) (ha : ∀ n ∈ W, ‖a n‖ ≤ A)
    (hd : ∀ n ∈ Finset.Ioc 0 (X ^ (K + 1)), (n.divisors.card : ℝ) ≤ D)
    (H : DirichletCharacter ℂ q → Finset ℝ) (k : DirichletCharacter ℂ q → ℝ → ℕ)
    (hk : ∀ χ, ∀ t ∈ H χ, k χ t ≤ 2 ^ d) {V : ℝ} (hV : 0 ≤ V)
    (hlarge :
      ∀ χ,
        ∀ t ∈ H χ,
          V ≤ ‖hybridDirichletPoly (W.filter (fun n ↦ n < k χ t)) (fun n ↦ a n * χ (n : ZMod q)) t‖)
    (hlocal :
      ∀ (b : ℕ → ℂ),
        (∀ n ∈ Finset.Ioc 0 (X ^ (K + 1)), ‖b n‖ ≤ (D * A) ^ (K + 1)) →
          ∀ (H' : DirichletCharacter ℂ q → Finset ℝ),
            (∀ χ, H' χ ⊆ H χ) →
              (∀ χ,
                ∀ t ∈ H' χ,
                  (V / ((d : ℝ) + 1)) ^ (K + 1) ≤
                    ‖hybridDirichletPoly (Finset.Ioc 0 (X ^ (K + 1))) (fun n ↦ b n * χ (n : ZMod q))
                        t‖) →
              (∑ χ, (H' χ).card : ℕ) ≤ C * ∑ n ∈ Finset.Ioc 0 (X ^ (K + 1)), ‖b n‖ ^ 2) :
    (∑ χ, (H χ).card : ℕ) ≤
      ((d : ℝ) + 1) * (C * ((D * A) ^ (K + 1) * A ^ (K + 1) * (X : ℝ) ^ (K + 1))) := by
  classical
  let P := Finset.univ.sigma H
  let S (j b : ℕ) := W.filter (fun n ↦ n / 2 ^ j = b)
  let H' (j b : ℕ) (χ : DirichletCharacter ℂ q) :=
    (H χ).filter
      (fun t ↦ V / ((d : ℝ) + 1) ≤ ‖hybridDirichletPoly (S j b) (fun n ↦ a n * χ (n : ZMod q)) t‖)
  let F (j b : ℕ) := Finset.univ.sigma (H' j b)
  have hcover :
    P ⊆ (Finset.range (d + 1)).biUnion (fun j ↦ (Finset.range (2 ^ (d - j))).biUnion (F j)) := by
    intro w hw
    have ht : w.2 ∈ H w.1 := (Finset.mem_sigma.mp hw).2
    obtain ⟨j, hj, b, hb, h⟩ :=
      cgl_hybrid_prefix_large_block w.1 W a w.2 (hk w.1 w.2 ht) (hlarge w.1 w.2 ht)
    exact
      Finset.mem_biUnion.mpr
        ⟨j, hj,
          Finset.mem_biUnion.mpr
            ⟨b, hb, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨ht, h⟩⟩⟩⟩
  have hcount :
    P.card ≤ ∑ j ∈ Finset.range (d + 1), ∑ b ∈ Finset.range (2 ^ (d - j)), (F j b).card := by
    exact
      (Finset.card_le_card hcover).trans
        (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le))
  have hlevel (j : ℕ) (hj : j ∈ Finset.range (d + 1)) :
    (∑ b ∈ Finset.range (2 ^ (d - j)), ((F j b).card : ℝ)) ≤
      C * ((D * A) ^ (K + 1) * A ^ (K + 1) * (X : ℝ) ^ (K + 1)) := by
    have hjd : j ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hsub (b : ℕ) (_ : b ∈ Finset.range (2 ^ (d - j))) : S j b ⊆ Finset.Ioc 0 X := fun _ hn ↦
      hW (Finset.mem_filter.mp hn).1
    have hsize : (∑ b ∈ Finset.range (2 ^ (d - j)), (S j b).card) ≤ X := by
      have hmap (n : ℕ) (hn : n ∈ W) : n / 2 ^ j ∈ Finset.range (2 ^ (d - j)) := by
        have hm : 2 ^ (d - j) * 2 ^ j = 2 ^ d := by rw [← pow_add, Nat.sub_add_cancel hjd]
        exact
          Finset.mem_range.mpr
            ((Nat.div_lt_iff_lt_mul (pow_pos (by decide) _)).mpr
              (by simpa only [hm] using Finset.mem_range.mp (hpad hn)))
      rw [← Finset.card_eq_sum_card_fiberwise hmap]
      simpa only [Nat.card_Ioc, Nat.sub_zero] using Finset.card_le_card hW
    obtain ⟨b, hb, hcoef, heq⟩ :=
      cgl_block_power_energy_bounded (q := q) _ (S j) hsub hsize hX a K hA hD
        (fun _ _ n hn ↦ ha n (Finset.mem_filter.mp hn).1) hd
    refine
      (Finset.sum_le_sum (g := fun i ↦ C * ∑ n ∈ Finset.Ioc 0 (X ^ (K + 1)), ‖b i n‖ ^ 2)
            (fun i hi ↦ ?_)).trans
        ?_
    · dsimp only [F]
      rw [Finset.card_sigma]
      refine hlocal (b i) (hcoef i hi) (H' j i) (fun _ ↦ Finset.filter_subset _ _) ?_
      intro χ t ht
      rw [heq i hi χ t, norm_pow]
      exact
        pow_le_pow_left₀ (div_nonneg hV ((Nat.cast_add_one_pos d).le)) (Finset.mem_filter.mp ht).2 _
    · rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hb hC
  change (↑(∑ χ, (H χ).card) : ℝ) ≤ _
  rw [← Finset.card_sigma]
  refine (Nat.cast_le.mpr hcount).trans ?_
  simp only [Nat.cast_sum]
  refine (Finset.sum_le_sum hlevel).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

/-- Count large prefixes at arbitrary endpoints using the separated high
moment. Every level of the fixed dyadic partition has the same amplified
energy budget, even when the partition contains many blocks. -/
theorem cgl_hybrid_power_prefix_count {q X : ℕ} [NeZero q] (W : Finset ℕ) (hW : W ⊆ Finset.Ioc 0 X)
    (hX : 1 ≤ X) (d : ℕ) (hpad : W ⊆ Finset.range (2 ^ d)) (a : ℕ → ℂ) (K : ℕ) {A D : ℝ}
    (hA : 0 ≤ A) (hD : 0 ≤ D) (ha : ∀ n ∈ W, ‖a n‖ ≤ A)
    (hd : ∀ n ∈ Finset.Ioc 0 (X ^ (K + 1)), (n.divisors.card : ℝ) ≤ D) {T r : ℝ} (hT : 1 ≤ T)
    (hr : 0 < r) (H : DirichletCharacter ℂ q → Finset ℝ) (hH : ∀ χ, ∀ t ∈ H χ, |t| + r ≤ T)
    (hsep : ∀ χ, ∀ s ∈ H χ, ∀ t ∈ H χ, s ≠ t → 2 * r ≤ |s - t|) (k : DirichletCharacter ℂ q → ℝ → ℕ)
    (hk : ∀ χ, ∀ t ∈ H χ, k χ t ≤ 2 ^ d) {V : ℝ} (hV : 0 ≤ V)
    (hlarge :
      ∀ χ,
        ∀ t ∈ H χ,
          V ≤
            ‖hybridDirichletPoly (W.filter (fun n ↦ n < k χ t)) (fun n ↦ a n * χ (n : ZMod q)) t‖) :
    let M : ℝ := ((X ^ (K + 1) : ℕ) : ℝ)
    ((∑ χ, (H χ).card : ℕ) : ℝ) * V ^ (2 * (K + 1)) ≤
      ((d : ℝ) + 1) ^ (2 * (K + 1)) *
        ((96 * Real.pi * (1 + 2 * r ^ 2 * Real.log M ^ 2) / r) * (M + q * T) *
          ((D * A) ^ (K + 1) * A ^ (K + 1) * M)) := by
  classical
  intro M
  let P := Finset.univ.sigma H
  let p := 2 * (K + 1) - 1
  have hp : p + 1 = 2 * (K + 1) := by
    exact Nat.sub_add_cancel (Nat.mul_pos (by decide : 0 < 2) (Nat.succ_pos K))
  let C :=
    (96 * Real.pi * (1 + 2 * r ^ 2 * Real.log M ^ 2) / r) * (M + q * T) *
      ((D * A) ^ (K + 1) * A ^ (K + 1) * M)
  have h :=
    cgl_hybrid_prefix_count P (fun w ↦ w.1) (fun w ↦ w.2) W a (fun w ↦ k w.1 w.2) d p hV
      (fun w hw ↦ hk w.1 w.2 (Finset.mem_sigma.mp hw).2)
      (fun w hw ↦ hlarge w.1 w.2 (Finset.mem_sigma.mp hw).2)
  simp only [hp, cgl_dyadic_block_polynomial, P, Finset.sum_sigma, Finset.card_sigma] at h
  change _ ≤ ((d : ℝ) + 1) ^ (2 * (K + 1)) * C
  rw [← hp]
  conv_rhs => rw [pow_succ, mul_assoc]
  rw [hp]
  have hdepth : 0 ≤ (d : ℝ) + 1 := add_nonneg (Nat.cast_nonneg d) zero_le_one
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hdepth _))
  · calc
      _ ≤ ∑ _ ∈ Finset.range (d + 1), C := by
        apply Finset.sum_le_sum
        intro j hj
        have hjd : j ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        let S := fun b ↦ W.filter (fun n ↦ n / 2 ^ j = b)
        have hsub (b : ℕ) (_ : b ∈ Finset.range (2 ^ (d - j))) : S b ⊆ Finset.Ioc 0 X := fun _ hn ↦
          hW (Finset.mem_filter.mp hn).1
        have hcount : (∑ b ∈ Finset.range (2 ^ (d - j)), (S b).card) ≤ X := by
          have hmap (n : ℕ) (hn : n ∈ W) : n / 2 ^ j ∈ Finset.range (2 ^ (d - j)) := by
            have hmul : 2 ^ (d - j) * 2 ^ j = (2 : ℕ) ^ d := by
              rw [← pow_add, Nat.sub_add_cancel hjd]
            exact
              Finset.mem_range.mpr
                ((Nat.div_lt_iff_lt_mul (pow_pos (by decide) _)).mpr
                  (by simpa only [hmul] using Finset.mem_range.mp (hpad hn)))
          rw [← Finset.card_eq_sum_card_fiberwise hmap]
          simpa only [Nat.card_Ioc, Nat.sub_zero] using Finset.card_le_card hW
        exact
          cgl_block_power_moment _ S hsub hcount hX a K hA hD
            (fun _ _ _ hn ↦ ha _ (Finset.mem_filter.mp hn).1) hd hT hr H hH hsep
      _ = ((d : ℝ) + 1) * C := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

end PseudoPrime.AnalyticNumberTheory.LogFreeDensity
