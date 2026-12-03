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
