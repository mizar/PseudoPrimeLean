/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformZeroPhase
import all PseudoPrime.PrimeTestBounds.MillerRabin.UniformZeroPhase

public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianHighMassPole
import all PseudoPrime.PrimeTestBounds.MillerRabin.GaussianHighMassPole
public import PseudoPrime.LLS.PaperStatements.MellinKernelZeros
import all PseudoPrime.LLS.PaperStatements.ShiftedPoleKernel
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Polynomial

/-! # Absolute zero weights for the high Gaussian shifted-pole kernels -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The high Gaussian zero summand combines the shifted poles with their signed
numerator coefficients before taking the absolute value. -/
public noncomputable def HighGaussianKernel.zeroTerm (K : HighGaussianKernel) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (x : ℝ) (ρ : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (2 * K.degree + 1),
    (K.expandedCoeff j : ℂ) *
      (LLS.PaperStatements.shiftedPoleKernel (K.logPower j) K.pole 5
            (Nat.le_of_succ_le_succ ((by decide : 2 ≤ 4).trans (high_gaussian_order_ge_four K j)))
            (high_gaussian_pole_gt K)).oscillatingZeroTerm
        χ x ρ

/-- Evaluate the signed high Gaussian kernel before the cutoff oscillation. -/
public noncomputable def HighGaussianKernel.phaseKernel (K : HighGaussianKernel) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (2 * K.degree + 1),
    (K.expandedCoeff j : ℂ) * Complex.exp (5 * z) / (z + (K.pole : ℂ)) ^ (K.logPower j + 1)

/-- Each zero term is the phase kernel times its completed-L multiplicity
and the cutoff oscillation at its ordinate. -/
public theorem high_gaussian_zero_term_eq (K : HighGaussianKernel) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (x : ℝ) (ρ : ℂ) :
    let z := Complex.I * (ρ.im : ℂ)
    K.zeroTerm χ x ρ =
      (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℂ) * K.phaseKernel z *
        (x : ℂ) ^ z := by
  unfold HighGaussianKernel.phaseKernel HighGaussianKernel.zeroTerm
  simp only [LLS.PaperStatements.MellinKernel.oscillatingZeroTerm,
    LLS.PaperStatements.MellinKernel.kernelZeroTerm]
  let d := (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℂ)
  let z := Complex.I * (ρ.im : ℂ)
  have he (j : ℕ) :
    (K.expandedCoeff j : ℂ) *
        (d *
          (LLS.PaperStatements.shiftedPoleKernel (K.logPower j) K.pole 5
                (Nat.le_of_succ_le_succ
                  ((by decide : 2 ≤ 4).trans (high_gaussian_order_ge_four K j)))
                (high_gaussian_pole_gt K)).function
            z *
          (x : ℂ) ^ z) =
      d *
        ((K.expandedCoeff j : ℂ) * Complex.exp (5 * z) / (z + (K.pole : ℂ)) ^ (K.logPower j + 1)) *
        (x : ℂ) ^ z := by
    change _ * (d * (Complex.exp ((↑(5 : ℝ) : ℂ) * z) / _) * (x : ℂ) ^ z) = _
    simp only [Complex.ofReal_ofNat, Complex.ofReal_ratCast, div_eq_mul_inv]
    ac_rfl
  simp only [he, ← Finset.mul_sum, ← Finset.sum_mul, d, z]

/-- At positive cutoff the absolute value of the combined shifted-pole zero
summand is the rational mass times the nonnegative completed-L multiplicity. -/
public theorem high_gaussian_zero_term_norm (K : HighGaussianKernel) {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hne : χ ≠ 1) {x : ℝ} (hx : 0 < x) (ρ : ℂ) :
    ‖K.zeroTerm χ x ρ‖ =
      (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) *
        (K.massExtension (Complex.I * (ρ.im : ℂ))).re := by
  have ha : AnalyticOnNhd ℂ χ.completedLFunction Set.univ := fun z _ ↦
    (DirichletCharacter.differentiable_completedLFunction hne).analyticAt z
  have hd : (0 : ℝ) ≤ (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) := by
    exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg ha ρ
  rw [high_gaussian_zero_term_eq]
  simp only [norm_mul, Complex.norm_intCast, abs_of_nonneg hd,
    Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
    zero_mul, mul_zero, sub_zero, Real.rpow_zero, mul_one]
  rw [high_gaussian_mass_extension_line, Complex.ofReal_re]
  rfl

/-- Divide the square of the signed kernel by its absolute-mass continuation.
On the imaginary axis this doubles the phase while keeping the mass. -/
public noncomputable def HighGaussianKernel.secondKernel (K : HighGaussianKernel) (z : ℂ) : ℂ :=
  K.phaseKernel z ^ 2 / K.massExtension z

/-- Away from the shifted poles and polynomial zeros, cancel the common factors
in the second harmonic. The remaining polynomial denominator is the reflected one. -/
public theorem secondKernel_eq_reflect (K : HighGaussianKernel) {z : ℂ}
    (hplus : z + (K.pole : ℂ) ≠ 0) (hminus : -z + (K.pole : ℂ) ≠ 0) (hn : (K.normalization : ℂ) ≠ 0)
    (hpos : K.polynomial.eval₂ (Rat.castHom ℂ) (z + (K.pole : ℂ)) ≠ 0)
    (hneg : K.polynomial.eval₂ (Rat.castHom ℂ) (-z + (K.pole : ℂ)) ≠ 0) :
    K.secondKernel z =
      (K.normalization : ℂ) * Complex.exp (10 * z) *
          (K.polynomial.eval₂ (Rat.castHom ℂ) (z + (K.pole : ℂ))) ^ 3 *
          (-z + (K.pole : ℂ)) ^ (K.degree + 2) /
        ((z + (K.pole : ℂ)) ^ (3 * (K.degree + 2)) *
          K.polynomial.eval₂ (Rat.castHom ℂ) (-z + (K.pole : ℂ))) := by
  have hu : (K.pole : ℂ) ^ 2 - z ^ 2 = (z + (K.pole : ℂ)) * (-z + (K.pole : ℂ)) := by ring
  have he : Complex.exp (10 * z) = Complex.exp (5 * z) ^ 2 := by
    rw [pow_two, ← Complex.exp_add]
    congr 1
    ring
  have hd : 2 * K.degree + 4 = 2 * (K.degree + 2) := by ring
  unfold HighGaussianKernel.secondKernel HighGaussianKernel.phaseKernel
  rw [high_gaussian_kernel_sum K hplus, HighGaussianKernel.massExtension]
  dsimp only
  rw [show
      (normSqPolynomial K.pole K.polynomial).eval₂ (Rat.castHom ℂ) ((K.pole : ℂ) ^ 2 - z ^ 2) = _
      from norm_sq_polynomial_reflect (Rat.castHom ℂ) K.pole _ z,
    hu, mul_pow, hd, he, mul_comm 2 (K.degree + 2), mul_comm 3 (K.degree + 2), pow_mul, pow_mul]
  simp only [Rat.coe_castHom]
  field_simp [hn, hpos, hneg, hplus, hminus]

/-- At a zero of the reflected polynomial, with the other polynomial and
shifted factors nonzero, the doubled phase kernel diverges in norm along the
punctured neighborhood. The isolated zero gives a denominator tending to zero
through nonzero values while the numerator tends to a nonzero limit. -/
public theorem secondKernel_norm_tendsto_atTop (K : HighGaussianKernel) {z : ℂ}
    (hplus : z + (K.pole : ℂ) ≠ 0) (hminus : -z + (K.pole : ℂ) ≠ 0)
    (hpos : K.polynomial.eval₂ (Rat.castHom ℂ) (z + (K.pole : ℂ)) ≠ 0)
    (hneg : K.polynomial.eval₂ (Rat.castHom ℂ) (-z + (K.pole : ℂ)) = 0) :
    Filter.Tendsto (fun w ↦ ‖K.secondKernel w‖) (nhdsWithin z ({z}ᶜ)) Filter.atTop := by
  let a : ℂ := K.pole
  let p := K.polynomial.map (Rat.castHom ℂ)
  let U := fun w : ℂ ↦ p.eval (w + a)
  let V := fun w : ℂ ↦ p.eval (-w + a)
  have hu : U z ≠ 0 := by simpa only [U, a, p, Polynomial.eval_map] using hpos
  have hv : V z = 0 := by simpa only [V, a, p, Polynomial.eval_map] using hneg
  have hVa : AnalyticOnNhd ℂ V Set.univ := by
    intro w _
    have h : AnalyticAt ℂ (fun x : ℂ ↦ -x + a) w := analyticAt_id.neg.add analyticAt_const
    simpa only [V, Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id] using
      h.aeval_polynomial p
  have hV : ∀ᶠ w in nhdsWithin z ({z}ᶜ), V w ≠ 0 := by
    refine (hVa z (Set.mem_univ _)).eventually_eq_zero_or_eventually_ne_zero.resolve_left ?_
    intro he
    have hall :=
      hVa.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ z) he
    apply hu
    have hz := hall (Set.mem_univ (-z))
    simpa only [V, U, neg_neg, Pi.zero_apply] using hz
  let num := fun w : ℂ ↦
    (K.normalization : ℂ) * Complex.exp (10 * w) * U w ^ 3 * (-w + a) ^ (K.degree + 2)
  let den := fun w : ℂ ↦ (w + a) ^ (3 * (K.degree + 2)) * V w
  have hn : (K.normalization : ℂ) ≠ 0 := by exact_mod_cast (high_gaussian_normalization_pos K).ne'
  have hP : ContinuousAt (fun w : ℂ ↦ w + a) z := continuousAt_id.add continuousAt_const
  have hM : ContinuousAt (fun w : ℂ ↦ -w + a) z := continuousAt_id.neg.add continuousAt_const
  have hU : ContinuousAt U z := by
    have h : AnalyticAt ℂ (fun x : ℂ ↦ x + a) z := analyticAt_id.add analyticAt_const
    have he : AnalyticAt ℂ U z := by
      simpa only [U, Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id] using
        h.aeval_polynomial p
    exact he.continuousAt
  have hnum : ContinuousAt num z := by
    have hExp : ContinuousAt (fun w : ℂ ↦ Complex.exp (10 * w)) z :=
      Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul continuousAt_id)
    exact ((continuousAt_const.mul hExp).mul (hU.pow _)).mul (hM.pow _)
  have hden : ContinuousAt den z := (hP.pow _).mul (hVa z (Set.mem_univ _)).continuousAt
  have he : (fun w ↦ ‖K.secondKernel w‖) =ᶠ[nhdsWithin z ({z}ᶜ)] (fun w ↦ ‖num w‖ * ‖den w‖⁻¹) := by
    filter_upwards [hV, (hU.eventually_ne hu).filter_mono nhdsWithin_le_nhds,
      (hP.eventually_ne hplus).filter_mono nhdsWithin_le_nhds,
      (hM.eventually_ne hminus).filter_mono nhdsWithin_le_nhds] with w hVw hUw hPw hMw
    have hVw' : K.polynomial.eval₂ (Rat.castHom ℂ) (-w + a) ≠ 0 := by
      simpa only [V, p, Polynomial.eval_map] using hVw
    have hUw' : K.polynomial.eval₂ (Rat.castHom ℂ) (w + a) ≠ 0 := by
      simpa only [U, p, Polynomial.eval_map] using hUw
    have hf : K.secondKernel w = num w / den w := by
      simpa only [num, den, U, V, p, a, Polynomial.eval_map] using
        (secondKernel_eq_reflect K hPw hMw hn hUw' hVw')
    rw [hf, norm_div, div_eq_mul_inv]
  have hnz : num z ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hn (Complex.exp_ne_zero _)) (pow_ne_zero _ hu))
      (pow_ne_zero _ hminus)
  have hd0 : den z = 0 := by simp only [den, hv, mul_zero]
  have ht : Filter.Tendsto (fun w ↦ ‖den w‖) (nhdsWithin z ({z}ᶜ)) (nhds 0) := by
    simpa only [hd0, norm_zero] using
      hden.norm.tendsto.mono_left (nhdsWithin_le_nhds : nhdsWithin z ({z}ᶜ) ≤ nhds z)
  have hd' : Filter.Tendsto (fun w ↦ ‖den w‖) (nhdsWithin z ({z}ᶜ)) (nhdsWithin 0 (Set.Ioi 0)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht
    filter_upwards [hV, (hP.eventually_ne hplus).filter_mono nhdsWithin_le_nhds] with w hVw hPw
    exact norm_pos_iff.mpr (mul_ne_zero (pow_ne_zero _ hPw) hVw)
  have hnT : Filter.Tendsto (fun w ↦ ‖num w‖) (nhdsWithin z ({z}ᶜ)) (nhds ‖num z‖) :=
    hnum.norm.tendsto.mono_left nhdsWithin_le_nhds
  exact
    (Filter.Tendsto.pos_mul_atTop (norm_pos_iff.mpr hnz) hnT hd'.inv_tendsto_nhdsGT_zero).congr'
      he.symm

/-- A reflected K186 numerator zero in the open right half of the critical
strip prevents the norm of the doubled kernel from being bounded near that point,
provided the opposite numerator is nonzero. The shifted poles lie outside this strip. -/
public theorem k186_secondKernel_norm_tendsto_atTop {z : ℂ} (hlo : 0 < z.re) (hhi : z.re < 1 / 2)
    (hpos : HighGaussianKernel.k186.polynomial.eval₂ (Rat.castHom ℂ) (z + 11 / 4) ≠ 0)
    (hneg : HighGaussianKernel.k186.polynomial.eval₂ (Rat.castHom ℂ) (-z + 11 / 4) = 0) :
    Filter.Tendsto (fun w ↦ ‖HighGaussianKernel.k186.secondKernel w‖) (nhdsWithin z ({z}ᶜ))
      Filter.atTop := by
  have hcast : (11 / 4 : ℂ) = ((11 / 4 : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_ofNat]
  have hplus : z + (11 / 4 : ℂ) ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    rw [hcast, Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hr
    linarith only [hr, hlo]
  have hminus : -z + (11 / 4 : ℂ) ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    rw [hcast, Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.zero_re] at hr
    linarith only [hr, hhi]
  apply secondKernel_norm_tendsto_atTop HighGaussianKernel.k186
  · simpa only [HighGaussianKernel.pole, Rat.cast_div, Rat.cast_ofNat] using hplus
  · simpa only [HighGaussianKernel.pole, Rat.cast_div, Rat.cast_ofNat] using hminus
  · simpa only [HighGaussianKernel.pole, Rat.cast_div, Rat.cast_ofNat] using hpos
  · simpa only [HighGaussianKernel.pole, Rat.cast_div, Rat.cast_ofNat] using hneg

/-- On the imaginary axis the rational mass continuation normalizes the squared kernel. -/
public theorem secondKernel_eq_phaseDouble (K : HighGaussianKernel) (t : ℝ) :
    K.secondKernel (Complex.I * (t : ℂ)) = phaseDouble (K.phaseKernel (Complex.I * (t : ℂ))) := by
  have hm : K.massExtension (Complex.I * (t : ℂ)) = (‖K.phaseKernel (Complex.I * (t : ℂ))‖ : ℂ) :=
    high_gaussian_mass_extension_line K t
  rw [HighGaussianKernel.secondKernel, hm, phaseDouble, Complex.ofReal_inv, div_eq_mul_inv,
    mul_comm]

/-- The doubled zero term has its original multiplicity and a squared cutoff
oscillation. The new kernel is evaluated at the same ordinate. -/
public theorem high_gaussian_zero_second_eq (K : HighGaussianKernel) {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hne : χ ≠ 1) {x : ℝ} (hx : 0 < x) (ρ : ℂ) :
    let z := Complex.I * (ρ.im : ℂ)
    phaseDouble (K.zeroTerm χ x ρ) =
      (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℂ) * K.secondKernel z *
        ((x : ℂ) ^ z) ^ 2 := by
  have ha : AnalyticOnNhd ℂ χ.completedLFunction Set.univ := fun z _ ↦
    (DirichletCharacter.differentiable_completedLFunction hne).analyticAt z
  have hd : (0 : ℝ) ≤ (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) := by
    exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg ha ρ
  have hosc : ‖(x : ℂ) ^ (Complex.I * (ρ.im : ℂ))‖ = 1 := by
    simp only [Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, Real.rpow_zero]
  dsimp only
  rw [high_gaussian_zero_term_eq, phaseDouble_mul, phaseDouble_mul, ← Complex.ofReal_intCast,
    phaseDouble_ofReal hd, Complex.ofReal_intCast, ← secondKernel_eq_phaseDouble]
  simp only [phaseDouble, hosc, inv_one, Complex.ofReal_one, one_mul]

/-- Under GRH, the combined zero series for primitive nonprincipal data is absolutely summable. -/
public theorem high_gaussian_zero_summable (K : HighGaussianKernel) {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hp : χ.IsPrimitive) (hne : χ ≠ 1) {x : ℝ} (hx : 0 < x) : Summable (K.zeroTerm χ x) := by
  unfold HighGaussianKernel.zeroTerm
  generalize Finset.range (2 * K.degree + 1) = s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]; exact summable_zero
  | @insert j s hjs ih =>
    simp only [Finset.sum_insert hjs]
    exact
      ((LLS.PaperStatements.shiftedPoleKernel (K.logPower j) K.pole 5
                  (Nat.le_of_succ_le_succ
                    ((by decide : 2 ≤ 4).trans (high_gaussian_order_ge_four K j)))
                  (high_gaussian_pole_gt K)).summable_oscillatingZeroTerm
              hq hGRH hp hne (inv_ne_one.mpr hne) hx |>.mul_left
            (K.expandedCoeff j : ℂ)).add
        ih

/-- Summing the exact pointwise mass bounds the combined oscillatory zero sum. -/
public theorem high_gaussian_zero_sum_le (K : HighGaussianKernel) {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hp : χ.IsPrimitive) (hne : χ ≠ 1) {x : ℝ} (hx : 0 < x) :
    ‖∑' ρ : ℂ, K.zeroTerm χ x ρ‖ ≤
      ∑' ρ : ℂ,
        (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ) *
          (K.massExtension (Complex.I * (ρ.im : ℂ))).re := by
  simp only [← high_gaussian_zero_term_norm K hne hx]
  exact norm_tsum_le_tsum_norm (high_gaussian_zero_summable K hq hGRH hp hne hx).norm

/-- Under GRH the signed zero sum for a primitive nonprincipal character
admits a deduction for the kernel mass in selected favorable phase windows. -/
public theorem high_gaussian_zero_le_of_phase (K : HighGaussianKernel) {q : ℕ} [NeZero q]
    (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hp : χ.IsPrimitive)
    (hne : χ ≠ 1) {x : ℝ} (hx : 0 < x) (s : Set ℂ) {δ M : ℝ}
    (hs : ∀ ρ ∈ s, δ * ‖K.zeroTerm χ x ρ‖ ≤ ‖K.zeroTerm χ x ρ‖ + (K.zeroTerm χ x ρ).re)
    (hM : (∑' ρ : ℂ, ‖K.zeroTerm χ x ρ‖) ≤ M) :
    -(∑' ρ : ℂ, K.zeroTerm χ x ρ).re ≤
      M - δ * ∑' ρ, s.indicator (fun z ↦ ‖K.zeroTerm χ x z‖) ρ := by
  have hz := high_gaussian_zero_summable K hq hGRH hp hne hx
  rw [Complex.re_tsum hz]
  exact signed_zero_sum_le_of_phase s _ hz.norm hs hM

/-- At cutoffs `x` and `x * r`, the zero contributions differ by the unit
rotation determined by `r` and their ordinates. A bound on that rotation
on a selected set gives a deduction for the sum at the two cutoffs. -/
public theorem high_gaussian_zero_le_at_two_cutoffs (K : HighGaussianKernel) {q : ℕ} [NeZero q]
    (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hp : χ.IsPrimitive) (hne : χ ≠ 1)
    {x r : ℝ} (hx : 0 < x) (hr : 0 < r) (s : Set ℂ) {δ M : ℝ}
    (hs : ∀ ρ ∈ s, ‖1 + (r : ℂ) ^ (Complex.I * (ρ.im : ℂ))‖ ≤ 2 - δ)
    (hM : (∑' ρ : ℂ, ‖K.zeroTerm χ x ρ‖) ≤ M) :
    -(∑' ρ : ℂ, K.zeroTerm χ x ρ).re - (∑' ρ : ℂ, K.zeroTerm χ (x * r) ρ).re ≤
      2 * M - δ * ∑' ρ, s.indicator (fun z ↦ ‖K.zeroTerm χ x z‖) ρ := by
  let w := fun ρ : ℂ ↦ (r : ℂ) ^ (Complex.I * (ρ.im : ℂ))
  have hw (ρ : ℂ) : ‖w ρ‖ = 1 := by
    simp only [w, Complex.norm_cpow_eq_rpow_re_of_pos hr, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, Real.rpow_zero]
  have he (ρ : ℂ) : K.zeroTerm χ (x * r) ρ = K.zeroTerm χ x ρ * w ρ := by
    rw [high_gaussian_zero_term_eq, high_gaussian_zero_term_eq]
    dsimp only [w]
    rw [Complex.ofReal_mul, Complex.ofReal_mul_cpow hx.le]
    simp only [mul_assoc]
  have hz := high_gaussian_zero_summable K hq hg hp hne hx
  have hz' := high_gaussian_zero_summable K hq hg hp hne (mul_pos hx hr)
  rw [Complex.re_tsum hz, Complex.re_tsum hz']
  simp only [he]
  exact signed_zero_sum_le_of_two_phases s _ w hz.norm hw hs hM

/-- The mass of the relative phase window bounds the sum of the two surpluses.
The exact norm formula identifies the absolute zero mass at both cutoffs. -/
public theorem high_gaussian_surplus_two_cutoffs (K : HighGaussianKernel) {q : ℕ} [NeZero q]
    (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hp : χ.IsPrimitive) (hne : χ ≠ 1)
    {x r : ℝ} (hx : 0 < x) (hr : 0 < r) (s : Set ℂ) {δ : ℝ}
    (hs : ∀ ρ ∈ s, ‖1 + (r : ℂ) ^ (Complex.I * (ρ.im : ℂ))‖ ≤ 2 - δ) :
    let E := fun y ↦ ∑' ρ : ℂ, (‖K.zeroTerm χ y ρ‖ + (K.zeroTerm χ y ρ).re)
    δ * (∑' ρ, s.indicator (fun z ↦ ‖K.zeroTerm χ x z‖) ρ) ≤ E x + E (x * r) := by
  intro E
  have hz := high_gaussian_zero_summable K hq hg hp hne hx
  have hy := high_gaussian_zero_summable K hq hg hp hne (mul_pos hx hr)
  have hm (ρ : ℂ) : ‖K.zeroTerm χ (x * r) ρ‖ = ‖K.zeroTerm χ x ρ‖ :=
    (high_gaussian_zero_term_norm K hne (mul_pos hx hr) ρ).trans
      (high_gaussian_zero_term_norm K hne hx ρ).symm
  have h := high_gaussian_zero_le_at_two_cutoffs K hq hg hp hne hx hr s hs le_rfl
  rw [Complex.re_tsum hz, Complex.re_tsum hy] at h
  have h₁ := signed_zero_sum_eq_mass_sub _ hz.norm
  have h₂ := signed_zero_sum_eq_mass_sub _ hy.norm
  change
    -(∑' ρ : ℂ, (K.zeroTerm χ (x * r) ρ).re) =
      (∑' ρ : ℂ, ‖K.zeroTerm χ (x * r) ρ‖) - E (x * r) at h₂
  rw [tsum_congr hm] at h₂
  change -(∑' ρ : ℂ, (K.zeroTerm χ x ρ).re) = (∑' ρ : ℂ, ‖K.zeroTerm χ x ρ‖) - E x at h₁
  linarith only [h, h₁, h₂]

/-- The sum of the phase surpluses at two positive cutoffs dominates the
full chord deduction over the completed zeros of a primitive nonprincipal
character. The absolute zero term already includes its multiplicity. -/
public theorem high_gaussian_surplus_of_chords (K : HighGaussianKernel) {q : ℕ} [NeZero q]
    (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hp : χ.IsPrimitive) (hne : χ ≠ 1)
    {x r : ℝ} (hx : 0 < x) (hr : 0 < r) :
    let E := fun y ↦ ∑' ρ : ℂ, (‖K.zeroTerm χ y ρ‖ + (K.zeroTerm χ y ρ).re)
    (∑' ρ : ℂ, (2 - ‖1 + (r : ℂ) ^ (Complex.I * (ρ.im : ℂ))‖) * ‖K.zeroTerm χ x ρ‖) ≤
      E x + E (x * r) := by
  intro E
  let z := K.zeroTerm χ x
  let w := fun ρ : ℂ ↦ (r : ℂ) ^ (Complex.I * (ρ.im : ℂ))
  have hw (ρ : ℂ) : ‖w ρ‖ = 1 := by
    simp only [w, Complex.norm_cpow_eq_rpow_re_of_pos hr, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, Real.rpow_zero]
  have he (ρ : ℂ) : K.zeroTerm χ (x * r) ρ = z ρ * w ρ := by
    simp only [z, w, high_gaussian_zero_term_eq, Complex.ofReal_mul, Complex.ofReal_mul_cpow hx.le,
      mul_assoc]
  have hz := high_gaussian_zero_summable K hq hg hp hne hx
  have hy := high_gaussian_zero_summable K hq hg hp hne (mul_pos hx hr)
  have h := signed_zero_sum_le_of_chords z w hz.norm hw le_rfl
  have h₁ := signed_zero_sum_eq_mass_sub z hz.norm
  have h₂ := signed_zero_sum_eq_mass_sub _ hy.norm
  change
    -(∑' ρ : ℂ, (K.zeroTerm χ (x * r) ρ).re) =
      (∑' ρ : ℂ, ‖K.zeroTerm χ (x * r) ρ‖) - E (x * r) at h₂
  simp only [he, norm_mul, hw, mul_one] at h₂
  change -(∑' ρ : ℂ, (z ρ).re) = (∑' ρ : ℂ, ‖z ρ‖) - E x at h₁
  change (∑' ρ : ℂ, (2 - ‖1 + w ρ‖) * ‖z ρ‖) ≤ E x + E (x * r)
  linarith only [h, h₁, h₂]

/-- On the critical line, a uniform amplitude cap lets the squared kernel
supply a phase credit without division by the reflected polynomial. -/
public theorem high_gaussian_square_credit (K : HighGaussianKernel) {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hq : 2 ≤ q)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hp : χ.IsPrimitive) (hne : χ ≠ 1)
    {x B : ℝ} (hx : 0 < x) (hB : 0 < B)
    (hcap : ∀ t : ℝ, ‖K.phaseKernel (Complex.I * (t : ℂ))‖ ≤ B) :
    let margin := fun ρ : ℂ ↦
      let z := Complex.I * (ρ.im : ℂ)
      let m := (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ)
      m * ((K.massExtension z).re ^ 2 - (K.phaseKernel z ^ 2 * ((x : ℂ) ^ z) ^ 2).re) / (4 * B)
    (∑' ρ : ℂ, margin ρ) ≤ ∑' ρ : ℂ, (‖K.zeroTerm χ x ρ‖ + (K.zeroTerm χ x ρ).re) := by
  intro margin
  have hs := high_gaussian_zero_summable K hq hg hp hne hx
  have ht := hs.norm.add (Complex.reCLM.summable hs)
  have ha : AnalyticOnNhd ℂ χ.completedLFunction Set.univ := fun z _ ↦
    (DirichletCharacter.differentiable_completedLFunction hne).analyticAt z
  have hb (ρ : ℂ) : 0 ≤ margin ρ ∧ margin ρ ≤ ‖K.zeroTerm χ x ρ‖ + (K.zeroTerm χ x ρ).re := by
    let z := Complex.I * (ρ.im : ℂ)
    let w := K.phaseKernel z * (x : ℂ) ^ z
    let m := (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ)
    have hm : 0 ≤ m := by
      dsimp only [m]
      exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg ha ρ
    have hw : ‖w‖ = ‖K.phaseKernel z‖ := by
      simp only [w, z, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.mul_re,
        Complex.I_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, Real.rpow_zero, mul_one]
    have hmass : (K.massExtension z).re = ‖K.phaseKernel z‖ := by
      exact congrArg Complex.re (high_gaussian_mass_extension_line K ρ.im)
    have he : margin ρ = m * (‖w‖ ^ 2 - (w ^ 2).re) / (4 * B) := by
      dsimp only [margin]
      rw [hw, hmass, show w ^ 2 = K.phaseKernel z ^ 2 * ((x : ℂ) ^ z) ^ 2 from mul_pow _ _ _]
    rw [he, high_gaussian_zero_term_eq, ← Complex.ofReal_intCast, mul_assoc]
    exact
      ⟨div_nonneg (mul_nonneg hm (sub_nonneg.mpr ((Complex.re_le_norm _).trans (norm_pow w 2).le)))
          (mul_nonneg zero_le_four hB.le),
        square_margin_le_surplus hm hB w (hw.trans_le (hcap ρ.im))⟩
  exact
    Summable.tsum_le_tsum (fun ρ ↦ (hb ρ).2)
      (ht.of_nonneg_of_le (fun ρ ↦ (hb ρ).1) (fun ρ ↦ (hb ρ).2)) ht

end PseudoPrime.PrimeTestBounds.MillerRabin
