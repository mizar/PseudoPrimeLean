/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianHighZeroMass
public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianHighKernelCircle
public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianBalancedPoleKernel
import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianHighMassExact
import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianHighMassInversion
public import PseudoPrime.LLS.PaperStatements.ShiftedPoleExplicitFormula
import all PseudoPrime.PrimeTestBounds.MillerRabin.GaussianHighZeroMass
import all PseudoPrime.PrimeTestBounds.MillerRabin.GaussianHighKernelCircle
import all PseudoPrime.PrimeTestBounds.MillerRabin.GaussianHighKernelData
import all PseudoPrime.PrimeTestBounds.MillerRabin.GaussianHighMassPole
import all PseudoPrime.PrimeTestBounds.MillerRabin.GaussianBalancedPoleKernel
import all PseudoPrime.PrimeTestBounds.MillerRabin.GaussianMiddleMassProfile
import all PseudoPrime.PrimeTestBounds.MillerRabin.GaussianHighMassRational
import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianOppositeCoeffFast
import all PseudoPrime.LLS.PaperStatements.ShiftedPoleKernel
import all PseudoPrime.LLS.PaperStatements.PaperDefinitions
import PseudoPrime.LLS.PaperStatements.MellinKernelGammaBounds
import PseudoPrime.LLS.PaperStatements.MellinKernelPrincipalBounds
import Mathlib.Tactic.LinearCombination
import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.CompletedLogarithmicBounds
import PseudoPrime.NumberTheory.MarkedPrimeFactorLogMean

/-! # Shifted-pole expansion of the squared high Gaussian kernel -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Each pair of signed shifted-pole components contributes a shift-ten
kernel whose pole order is the sum of the two component orders. -/
public noncomputable def HighGaussianKernel.squareComponent (K : HighGaussianKernel) (ij : ℕ × ℕ) :
    LLS.PaperStatements.MellinKernel :=
  LLS.PaperStatements.shiftedPoleKernel (K.logPower ij.1 + K.logPower ij.2 + 1) K.pole 10
    (Nat.le_add_left 1 _) (high_gaussian_pole_gt K)

/-- The square of the signed kernel is a finite combination of shift-ten kernels.
This expansion is valid on both integration lines as well as on the imaginary axis. -/
public theorem high_gaussian_square_components (K : HighGaussianKernel) (z : ℂ) :
    let s := Finset.range (2 * K.degree + 1)
    K.phaseKernel z ^ 2 =
      ∑ ij ∈ s ×ˢ s,
        ((K.expandedCoeff ij.1 : ℂ) * (K.expandedCoeff ij.2 : ℂ)) *
          (K.squareComponent ij).function z := by
  dsimp only
  rw [HighGaussianKernel.phaseKernel, pow_two, Finset.sum_mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hpow : K.logPower i + K.logPower j + 1 + 1 = (K.logPower i + 1) + (K.logPower j + 1) := by
    ring
  have he : Complex.exp (10 * z) = Complex.exp (5 * z) * Complex.exp (5 * z) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  change
    _ =
      _ *
        (Complex.exp ((↑(10 : ℝ) : ℂ) * z) /
          (z + (↑(K.pole : ℝ) : ℂ)) ^ (K.logPower i + K.logPower j + 1 + 1))
  simp only [Complex.ofReal_ofNat, Complex.ofReal_ratCast, hpow, pow_add, he, div_eq_mul_inv,
    mul_inv_rev]
  ac_rfl

/-- Regroup the squared oscillatory zero sum into the absolutely convergent
shift-ten zero sums at the squared cutoff, retaining linear multiplicity. -/
public theorem high_gaussian_square_zero_sum (K : HighGaussianKernel) {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hq : 2 ≤ q)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hp : χ.IsPrimitive) (hne : χ ≠ 1)
    (hinv : χ⁻¹ ≠ 1) {x : ℝ} (hx : 0 < x) :
    let s := Finset.range (2 * K.degree + 1)
    (∑' ρ : ℂ,
        let z := Complex.I * (ρ.im : ℂ)
        (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℂ) * K.phaseKernel z ^ 2 *
          ((x : ℂ) ^ z) ^ 2) =
      ∑ ij ∈ s ×ˢ s,
        ((K.expandedCoeff ij.1 : ℂ) * (K.expandedCoeff ij.2 : ℂ)) *
          ∑' ρ : ℂ, (K.squareComponent ij).oscillatingZeroTerm χ (x ^ 2) ρ := by
  dsimp only
  rw [←
    LLS.PaperStatements.MellinKernel.tsum_signed_oscillating_zero _ _ _ hq hg hp hne hinv
      (pow_pos hx 2)]
  apply tsum_congr
  intro ρ
  rw [high_gaussian_square_components]
  rw [pow_two ((x : ℂ) ^ (Complex.I * (ρ.im : ℂ))), ← Complex.mul_ofReal_cpow _ hx.le, ←
    Complex.ofReal_mul]
  simp only [pow_two x, Finset.mul_sum, Finset.sum_mul,
    LLS.PaperStatements.MellinKernel.oscillatingZeroTerm,
    LLS.PaperStatements.MellinKernel.kernelZeroTerm]
  apply Finset.sum_congr rfl
  intro ij _
  ring

/-- For a primitive nonprincipal character under GRH, the squared oscillating
zero sum is the difference between its two contour contributions and the finite
shift-ten Mangoldt sum, all at the squared cutoff. -/
public theorem high_gaussian_square_contours (K : HighGaussianKernel) {q : ℕ} [NeZero q]
    (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hp : χ.IsPrimitive) (hne : χ ≠ 1)
    {x : ℝ} (hx : 1 ≤ x) :
    let s := Finset.range (2 * K.degree + 1)
    let k := fun ij : ℕ × ℕ ↦ K.logPower ij.1 + K.logPower ij.2 + 1
    let c := fun ij : ℕ × ℕ ↦ (K.expandedCoeff ij.1 : ℂ) * (K.expandedCoeff ij.2 : ℂ)
    let l := fun t : ℝ ↦ ((-9 / 16 : ℝ) : ℂ) + Complex.I * t
    let r := fun t : ℝ ↦ ((9 / 16 : ℝ) : ℂ) + Complex.I * t
    let W := fun z : ℂ ↦ K.phaseKernel z ^ 2 * ((x ^ 2 : ℝ) : ℂ) ^ z
    (∑' γ : ℂ,
        (MeromorphicOn.divisor χ.completedLFunction Set.univ γ : ℂ) *
          K.phaseKernel (Complex.I * (γ.im : ℂ)) ^ 2 *
          ((x : ℂ) ^ (Complex.I * (γ.im : ℂ))) ^ 2) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
            (∫ t : ℝ, -logDeriv χ.completedLFunction (l t + 1 / 2) * W (l t)) +
          ((1 / (2 * Real.pi) : ℝ) : ℂ) *
            (∫ t : ℝ, logDeriv χ.gammaFactor (r t + 1 / 2) * W (r t)) -
        ∑ n ∈ Finset.Ioc 0 ⌊x ^ 2 * Real.exp 10⌋₊,
          ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) * χ n *
            ((((n : ℝ) / x ^ 2 * Real.exp (-10)) ^ (K.pole : ℝ) : ℝ) : ℂ) *
            LLS.PaperStatements.shiftedPolePolynomial (s ×ˢ s) k c
              (10 - Real.log ((n : ℝ) / x ^ 2)) := by
  intro s k c l r W
  have h :=
    LLS.PaperStatements.shiftedPole_polynomial_contours (s ×ˢ s) k c (fun _ ↦ Nat.le_add_left 1 _)
      (b := 10) (x := x ^ 2) (high_gaussian_pole_gt K) (one_le_pow₀ hx) hq hg hp hne
      (inv_ne_one.mpr hne)
  have hd : min (((K.pole : ℝ) - 1 / 2) / 4) (1 / 8) = 1 / 8 := by
    cases K <;>
      norm_num only [HighGaussianKernel.pole, Rat.cast_div, Rat.cast_ofNat, min_def, ite_false]
  have hleft : (-1 / 2 : ℝ) - (1 / 8) / 2 = -9 / 16 := by norm_num only
  have hright : (1 / 2 : ℝ) + (1 / 8) / 2 = 9 / 16 := by norm_num only
  dsimp only at h
  simp only [hd, hleft, hright, LLS.PaperStatements.shiftedPole_weightedResidue_zero, mul_zero,
    Finset.sum_const_zero, zero_sub] at h
  have hsum (a z : ℂ) :
    (∑ ij ∈ s ×ˢ s, c ij * (a * ((K.squareComponent ij).function z * ((x ^ 2 : ℝ) : ℂ) ^ z))) =
      a * W z := by
    dsimp only [W]
    rw [high_gaussian_square_components]
    simp only [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro ij _
    dsimp only [c]
    ring
  have hz :=
    high_gaussian_square_zero_sum K hq hg hp hne (inv_ne_one.mpr hne) (zero_lt_one.trans_le hx)
  have hreg :=
    LLS.PaperStatements.MellinKernel.tsum_signed_oscillating_zero (s ×ˢ s) K.squareComponent c hq hg
      hp hne (inv_ne_one.mpr hne) (pow_pos (zero_lt_one.trans_le hx) 2)
  dsimp only at hz
  rw [← hreg] at hz
  change
    _ =
      -(∑' γ : ℂ, ∑ ij ∈ s ×ˢ s, c ij * (K.squareComponent ij).oscillatingZeroTerm χ (x ^ 2) γ) +
        _ +
        _ at h
  rw [← hz] at h
  have hc (ij : ℕ × ℕ) :
    LLS.PaperStatements.shiftedPoleKernel (k ij) K.pole 10 (Nat.le_add_left 1 _)
        (high_gaussian_pole_gt K) =
      K.squareComponent ij :=
    rfl
  simp_rw [hc, hsum] at h
  dsimp only [l, r] at *
  linear_combination h

/-- The K186 circle polynomial has norm at most 413 on the unit circle.
The bound uses the exact sum of absolute normalized coefficients. -/
private theorem k186_circle_poly_le {z : ℂ} (hz : ‖z‖ = 1) :
    ‖HighGaussianKernel.k186.circlePoly z‖ ≤ 413 := by
  let K := HighGaussianKernel.k186
  let v := coefficientTicks K
  have hc :
    (∑ j ∈ Finset.range (K.degree + 1), |((v[j]?.getD 0 : ℤ) : ℚ) / (v.sum : ℚ)|) ≤ 413 := by
    decide +kernel
  have hr := (Rat.cast_le (K := ℝ)).mpr hc
  simp only [Rat.cast_sum, Rat.cast_abs, Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat] at hr
  unfold HighGaussianKernel.circlePoly
  dsimp only
  refine (norm_sum_le _ _).trans ?_
  simpa only [norm_mul, norm_pow, hz, one_pow, mul_one, norm_div, Complex.norm_intCast,
    abs_div] using hr

/-- The K186 signed kernel has amplitude at most 26/25 on the imaginary axis.
This cap permits the use of the second harmonic with its denominator cancelled. -/
public theorem k186_phase_kernel_le (t : ℝ) :
    ‖HighGaussianKernel.k186.phaseKernel (Complex.I * (t : ℂ))‖ ≤ 26 / 25 := by
  let K := HighGaussianKernel.k186
  let w := Complex.I * (t : ℂ) + (K.pole : ℂ)
  let a := (K.pole : ℝ)
  have ha : 0 < a := by norm_num only [a, K, HighGaussianKernel.pole, Rat.cast_div, Rat.cast_ofNat]
  have hunit : ‖(Complex.I * (t : ℂ) - (K.pole : ℂ)) / w‖ = 1 := by
    simpa only [w, a, Complex.ofReal_ratCast] using high_gaussian_circle_norm (t := t) ha
  have hpoly := k186_circle_poly_le hunit
  have hr : w.re = a := by
    simp only [w, a, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im, zero_mul,
      mul_zero, sub_zero, zero_add, ← Complex.ofReal_ratCast, Complex.ofReal_re]
  have hw : a ≤ ‖w‖ := hr ▸ Complex.re_le_norm w
  have hN : (K.normalization : ℝ) ≤ 348 / 1000000 := by
    have h : K.normalization ≤ (348 / 1000000 : ℚ) := by decide +kernel
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr h
  have hc : (348 / 1000000 : ℝ) * 413 ^ 2 ≤ (26 / 25) * a ^ 4 := by
    norm_num only [a, K, HighGaussianKernel.pole, Rat.cast_div, Rat.cast_ofNat]
  rw [HighGaussianKernel.phaseKernel, high_gaussian_circle_mass]
  rw [div_le_iff₀ (pow_pos (ha.trans_le hw) 4)]
  calc
    _ ≤ (348 / 1000000 : ℝ) * 413 ^ 2 :=
      mul_le_mul hN (pow_le_pow_left₀ (norm_nonneg _) hpoly 2) (sq_nonneg _) (by norm_num only)
    _ ≤ (26 / 25 : ℝ) * a ^ 4 := hc
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hw 4) (by norm_num only)

/-- The K186 square-kernel margin with denominator 104/25 gives a lower bound
for the three-phase argument's single-character surplus at any positive cutoff. -/
public theorem k186_square_credit {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hq : 2 ≤ q)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hp : χ.IsPrimitive) (hne : χ ≠ 1)
    {x : ℝ} (hx : 0 < x) :
    let K := HighGaussianKernel.k186
    let margin := fun ρ : ℂ ↦
      let z := Complex.I * (ρ.im : ℂ)
      let m := (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ)
      m * ((K.massExtension z).re ^ 2 - (K.phaseKernel z ^ 2 * ((x : ℂ) ^ z) ^ 2).re) / (104 / 25)
    (∑' ρ : ℂ, margin ρ) ≤ ∑' ρ : ℂ, (‖K.zeroTerm χ x ρ‖ + (K.zeroTerm χ x ρ).re) := by
  simpa only [show (4 : ℝ) * (26 / 25) = 104 / 25 by norm_num only] using
    high_gaussian_square_credit .k186 hq hg hp hne hx (by norm_num only : (0 : ℝ) < 26 / 25)
      k186_phase_kernel_le

/-- At a squared cutoff, an unknown character value on Mangoldt support can
only come from a large prime or the square of a large prime dividing the
conductor. If the prime bases up to the original cutoff have value one,
all higher powers in the squared cutoff are already determined. -/
public theorem square_cutoff_unknown_prime {q : ℕ} (χ : DirichletCharacter ℂ q) (hi : χ⁻¹ = χ)
    {X : ℝ} (hX : Real.exp 10 ≤ X) (hsmall : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ X → χ p = 1) {m : ℕ}
    (hm : (m : ℝ) ≤ X ^ 2 * Real.exp 10) (hΛ : ArithmeticFunction.vonMangoldt m ≠ 0)
    (hχ : χ m ≠ 1) : ∃ p : ℕ, p.Prime ∧ X < p ∧ (m = p ∨ m = p ^ 2 ∧ χ p = 0) := by
  obtain ⟨p, k, hp, hk, rfl⟩ :=
    (isPrimePow_nat_iff m).mp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ)
  have hlarge : X < p := by
    by_contra! h
    exact hχ (by simp only [Nat.cast_pow, map_pow, hsmall p hp h, one_pow])
  have hple : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp.one_lt.le
  have hk₂ : k ≤ 2 := by
    by_contra! h
    have hpow : (p : ℝ) ^ 3 ≤ (p : ℝ) ^ k := pow_le_pow_right₀ hple h
    have ht : X ^ 2 * Real.exp 10 < (p : ℝ) ^ 3 := by
      have hX₀ := (Real.exp_pos 10).trans_le hX
      calc
        _ ≤ X ^ 2 * X := mul_le_mul_of_nonneg_left hX (sq_nonneg X)
        _ = X ^ 3 := (pow_succ X 2).symm
        _ < _ := pow_lt_pow_left₀ hlarge hX₀.le (by decide)
    exact (ht.trans_le (hpow.trans (by simpa only [Nat.cast_pow] using hm))).false
  refine ⟨p, hp, hlarge, ?_⟩
  rcases
    (Nat.lt_or_eq_of_le hk₂).imp
      (fun h ↦ Nat.le_antisymm (Nat.le_of_lt_succ h) (Nat.succ_le_of_lt hk)) id with
    rfl | rfl
  · exact Or.inl (pow_one p)
  · refine Or.inr ⟨rfl, ?_⟩
    by_contra hz
    have he := congrArg (fun f : DirichletCharacter ℂ q ↦ f p) hi
    change χ⁻¹ p = χ p at he
    rw [MulChar.inv_apply_eq_inv'] at he
    apply hχ
    rw [Nat.cast_pow, map_pow, pow_two]
    exact (congrArg (fun z : ℂ ↦ z * χ p) he).symm.trans (inv_mul_cancel₀ hz)

/-- The difference between the twisted and untwisted square-cutoff Mangoldt
sums is supported only on the large-prime and ramified-square terms. -/
public theorem square_cutoff_twist_sub {q : ℕ} (χ : DirichletCharacter ℂ q) (hi : χ⁻¹ = χ) {X : ℝ}
    (hX : Real.exp 10 ≤ X) (hsmall : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ X → χ p = 1) (W : ℕ → ℂ) :
    let s := Finset.Ioc 0 ⌊X ^ 2 * Real.exp 10⌋₊
    let bad := fun m : ℕ ↦ ∃ p : ℕ, p.Prime ∧ X < p ∧ (m = p ∨ m = p ^ 2 ∧ χ p = 0)
    (∑ m ∈ s, (ArithmeticFunction.vonMangoldt m : ℂ) * χ m * W m) -
        (∑ m ∈ s, (ArithmeticFunction.vonMangoldt m : ℂ) * W m) =
      ∑ m ∈ @Finset.filter ℕ bad (Classical.decPred _) s,
        (ArithmeticFunction.vonMangoldt m : ℂ) * (χ m - 1) * W m := by
  classical
  intro s bad
  rw [← Finset.sum_sub_distrib, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m hm
  by_cases hb : bad m
  · rw [ite_eq_left hb]
    ring
  · rw [ite_eq_right hb]
    by_cases hΛ : ArithmeticFunction.vonMangoldt m = 0
    · simp only [hΛ, Complex.ofReal_zero, zero_mul, sub_zero]
    have hχ : χ m = 1 := by
      by_contra hh
      apply hb
      have hfloor : m ≤ ⌊X ^ 2 * Real.exp 10⌋₊ := (Finset.mem_Ioc.mp hm).2
      exact
        square_cutoff_unknown_prime χ hi hX hsmall
          ((Nat.le_floor_iff (mul_nonneg (sq_nonneg X) (Real.exp_pos _).le)).mp hfloor) hΛ hh
    simp only [hχ, mul_one, sub_self]

/-- Separate the correction at the squared cutoff into a sum on large primes
and a sum on the squares of large prime divisors of the conductor. -/
public theorem square_cutoff_twist_split {q : ℕ} (hq : q ≠ 0) (χ : DirichletCharacter ℂ q)
    (hi : χ⁻¹ = χ) {X : ℝ} (hX : Real.exp 10 ≤ X)
    (hsmall : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ X → χ p = 1) (W : ℕ → ℂ) :
    let s := Finset.Ioc 0 ⌊X ^ 2 * Real.exp 10⌋₊
    let R := q.primeFactors.filter (fun p : ℕ ↦ X < (p : ℝ) ∧ p ^ 2 ∈ s)
    (∑ m ∈ s, (ArithmeticFunction.vonMangoldt m : ℂ) * χ m * W m) -
        (∑ m ∈ s, (ArithmeticFunction.vonMangoldt m : ℂ) * W m) =
      (∑ p ∈ s.filter (fun p : ℕ ↦ p.Prime ∧ X < (p : ℝ)),
          (ArithmeticFunction.vonMangoldt p : ℂ) * (χ p - 1) * W p) -
        ∑ p ∈ R, (ArithmeticFunction.vonMangoldt (p ^ 2) : ℂ) * W (p ^ 2) := by
  classical
  intro s R
  let P := s.filter (fun p : ℕ ↦ p.Prime ∧ X < (p : ℝ))
  let T := R.image (fun p ↦ p ^ 2)
  have hzero (p : ℕ) (hp : p.Prime) : χ p = 0 ↔ p ∣ q := by
    rw [← not_ne_iff, MulChar.apply_ne_zero_iff, ZMod.isUnit_iff_coprime, hp.coprime_iff_not_dvd,
      not_not]
  have he :
    @Finset.filter ℕ (fun m ↦ ∃ p : ℕ, p.Prime ∧ X < p ∧ (m = p ∨ m = p ^ 2 ∧ χ p = 0))
        (Classical.decPred _) s =
      P ∪ T := by
    ext m
    simp only [P, T, R, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hm, p, hp, hpX, rfl | ⟨rfl, hz⟩⟩
      · exact Or.inl ⟨hm, hp, hpX⟩
      · exact Or.inr ⟨p, ⟨Nat.mem_primeFactors.mpr ⟨hp, (hzero p hp).mp hz, hq⟩, hpX, hm⟩, rfl⟩
    · rintro (⟨hm, hp, hpX⟩ | ⟨p, ⟨hpq, hpX, hm⟩, rfl⟩)
      · exact ⟨hm, m, hp, hpX, Or.inl rfl⟩
      · obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hpq
        exact ⟨hm, p, hp, hpX, Or.inr ⟨rfl, (hzero p hp).mpr hd⟩⟩
  have hd : Disjoint P T := by
    rw [Finset.disjoint_left]
    intro m hm ht
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp ht
    exact Nat.Prime.not_prime_pow (by decide : 2 ≤ (2 : ℕ)) (Finset.mem_filter.mp hm).2.1
  rw [square_cutoff_twist_sub χ hi hX hsmall W]
  rw [he, Finset.sum_union hd,
    Finset.sum_image (fun _ _ _ _ hp ↦ Nat.pow_left_injective (by decide : (2 : ℕ) ≠ 0) hp)]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨hprime, hpq, _⟩ := Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1
  simp only [Nat.cast_pow, map_pow, (hzero p hprime).mpr hpq, zero_pow two_ne_zero, zero_sub,
    mul_neg, mul_one, neg_mul]

/-- For the ramified-square terms above the original prime cutoff, a bound
on the profile gives a reciprocal-cutoff saving times the conductor logarithm. -/
public theorem square_ramified_log_bound {q : ℕ} (hq : q ≠ 0) {X B : ℝ} (hX : 0 < X) (hB : 0 ≤ B)
    (W : ℕ → ℂ) (hW : ∀ p ∈ q.primeFactors, X < (p : ℝ) → ‖W (p ^ 2)‖ ≤ B) :
    ‖∑ p ∈ q.primeFactors.filter (fun p : ℕ ↦ X < (p : ℝ)),
          ((ArithmeticFunction.vonMangoldt (p ^ 2) / Real.sqrt (p ^ 2 : ℕ) : ℝ) : ℂ) * W (p ^ 2)‖ ≤
      B * Real.log q / X := by
  classical
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ p ∈ q.primeFactors.filter (fun p : ℕ ↦ X < (p : ℝ)), (B / X) * Real.log p := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hpq, hpX⟩ := Finset.mem_filter.mp hp
      have hprime := Nat.prime_of_mem_primeFactors hpq
      have hp₀ : 0 < (p : ℝ) := hX.trans hpX
      have hlog : 0 ≤ Real.log p := Real.log_nonneg (Nat.one_le_cast.mpr hprime.one_le)
      have hdiv : Real.log p / (p : ℝ) ≤ Real.log p / X := div_le_div_of_nonneg_left hlog hX hpX.le
      rw [ArithmeticFunction.vonMangoldt_apply_pow (by decide : (2 : ℕ) ≠ 0),
        ArithmeticFunction.vonMangoldt_apply_prime hprime]
      simp only [Nat.cast_pow, Real.sqrt_sq hp₀.le, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg hlog hp₀.le)]
      exact
        (mul_le_mul hdiv (hW p hpq hpX) (norm_nonneg _) (div_nonneg hlog hX.le)).trans_eq (by ring)
    _ ≤ (B / X) * Real.log q := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (div_nonneg hB hX.le)
      refine
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_).trans
          (NumberTheory.sum_log_primeFactors_le_log (Nat.pos_of_ne_zero hq))
      intro p hp _
      exact Real.log_nonneg (Nat.one_le_cast.mpr (Nat.prime_of_mem_primeFactors hp).one_le)
    _ = _ := by ring

/-- The inverse Mellin profile of the squared K186 kernel is uniformly
bounded by its amplitude cap times the normalized absolute mass. -/
public theorem k186_square_inverse_le {u : ℝ} (hu : 0 < u) :
    ‖Analysis.inverseMellin (fun z ↦ HighGaussianKernel.k186.phaseKernel z ^ 2) 0 u‖ ≤
      39 / 200 := by
  let K := HighGaussianKernel.k186
  let M := fun t : ℝ ↦ ‖K.phaseKernel (Complex.I * (t : ℂ))‖
  have hm : MeasureTheory.Integrable M := by
    have h :=
      high_gaussian_mass_vertical K (c := 0)
        (by norm_num only [K, HighGaussianKernel.pole, Rat.cast_div, Rat.cast_ofNat])
        (by norm_num only [K, HighGaussianKernel.pole, Rat.cast_div, Rat.cast_ofNat])
    simp only [Complex.VerticalIntegrable, Complex.ofReal_zero, zero_add, mul_comm _ Complex.I] at h
    simpa only [high_gaussian_mass_extension_line, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), M, HighGaussianKernel.phaseKernel] using h.norm
  have hs : (∫ t : ℝ, M t ^ 2) ≤ ∫ t : ℝ, (26 / 25 : ℝ) * M t := by
    have hpoint (t : ℝ) : M t ^ 2 ≤ (26 / 25) * M t :=
      (pow_two (M t)).symm ▸ mul_le_mul_of_nonneg_right (k186_phase_kernel_le t) (norm_nonneg _)
    exact
      MeasureTheory.integral_mono
        ((hm.const_mul _).mono' (hm.aestronglyMeasurable.pow 2)
          (Filter.Eventually.of_forall fun t ↦ by
            simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (M t))] using hpoint t))
        (hm.const_mul _) hpoint
  have he : (∫ t : ℝ, M t) = 3 * Real.pi / 8 := high_gaussian_mass_exact K
  have hpi : 0 < 2 * Real.pi := mul_pos (by norm_num only) Real.pi_pos
  refine (Analysis.norm_inverseMellin_zero_le _ hu).trans ?_
  simp only [norm_pow]
  apply (mul_le_mul_of_nonneg_left hs (one_div_nonneg.mpr hpi.le)).trans
  rw [MeasureTheory.integral_const_mul, he]
  field_simp [Real.pi_ne_zero]
  norm_num only

/-- At a positive cutoff, the ramified-square part for the inverse profile
of the squared K186 kernel is bounded by a fixed multiple of log(q)/X. -/
public theorem k186_square_ramified_bound {q : ℕ} (hq : q ≠ 0) {X : ℝ} (hX : 0 < X) :
    let W := fun m : ℕ ↦
      Analysis.inverseMellin (fun z ↦ HighGaussianKernel.k186.phaseKernel z ^ 2) 0 ((m : ℝ) / X ^ 2)
    ‖∑ p ∈ q.primeFactors.filter (fun p : ℕ ↦ X < (p : ℝ)),
          ((ArithmeticFunction.vonMangoldt (p ^ 2) / Real.sqrt (p ^ 2 : ℕ) : ℝ) : ℂ) * W (p ^ 2)‖ ≤
      (39 / 200) * Real.log q / X := by
  intro W
  apply square_ramified_log_bound hq hX (by norm_num only) W
  intro p _ hp
  exact
    k186_square_inverse_le
      (div_pos (Nat.cast_pos.mpr (pow_pos (Nat.cast_pos.mp (hX.trans hp)) 2)) (pow_pos hX 2))

/-- Inside its support, the inverse Mellin profile of the squared kernel is
the exponential factor times the shift-ten logarithmic polynomial. -/
public theorem high_gaussian_square_inverse_eq (K : HighGaussianKernel) {u : ℝ} (hu : 0 < u)
    (hu₁ : u ≤ Real.exp 10) :
    let s := Finset.range (2 * K.degree + 1)
    let k := fun ij : ℕ × ℕ ↦ K.logPower ij.1 + K.logPower ij.2 + 1
    let c := fun ij : ℕ × ℕ ↦ (K.expandedCoeff ij.1 : ℂ) * (K.expandedCoeff ij.2 : ℂ)
    Analysis.inverseMellin (fun z ↦ K.phaseKernel z ^ 2) 0 u =
      (((u * Real.exp (-10)) ^ (K.pole : ℝ) : ℝ) : ℂ) *
        LLS.PaperStatements.shiftedPolePolynomial (s ×ˢ s) k c (10 - Real.log u) := by
  intro s k c
  rw [←
    LLS.PaperStatements.shiftedPole_transform_sum (s ×ˢ s) k c (fun _ ↦ Nat.le_add_left 1 _)
      (high_gaussian_pole_gt K) hu hu₁]
  let F := fun t : ℝ ↦ ((0 : ℝ) : ℂ) + Complex.I * t
  let V := fun ij : ℕ × ℕ ↦ fun t : ℝ ↦
    c ij * ((K.squareComponent ij).function (F t) * (u : ℂ) ^ (-F t))
  have hV (ij : ℕ × ℕ) : MeasureTheory.Integrable (V ij) := by
    have h :=
      (K.squareComponent ij).mellin_integrable 0 u (by norm_num only)
        (by linarith only [(K.squareComponent ij).delta_pos]) hu
    exact h.const_mul _
  change _ = ∑ ij ∈ s ×ˢ s, c ij * Analysis.inverseMellin (K.squareComponent ij).function 0 u
  unfold Analysis.inverseMellin
  simp_rw [high_gaussian_square_components, Finset.sum_mul]
  have he (t : ℝ) :
    (∑ ij ∈ s ×ˢ s,
        ((K.expandedCoeff ij.1 : ℂ) * (K.expandedCoeff ij.2 : ℂ)) *
          (K.squareComponent ij).function (F t) *
          (u : ℂ) ^ (-F t)) =
      ∑ ij ∈ s ×ˢ s, V ij t := by
    apply Finset.sum_congr rfl
    intro ij _
    exact mul_assoc _ _ _
  change
    _ * (∫ t : ℝ, ∑ ij ∈ s ×ˢ s, _ * (K.squareComponent ij).function (F t) * (u : ℂ) ^ (-F t)) = _
  simp_rw [he]
  rw [MeasureTheory.integral_finsetSum _ (fun ij _ ↦ hV ij), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ij _
  dsimp only [V]
  rw [MeasureTheory.integral_const_mul]
  ring

/-- Write the squared-kernel explicit formula with the inverse Mellin profile
as its arithmetic weight. The same weight can then be used in the uniform
norm and ramified-square estimates. -/
public theorem high_gaussian_square_contours_inverse (K : HighGaussianKernel) {q : ℕ} [NeZero q]
    (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hp : χ.IsPrimitive) (hne : χ ≠ 1)
    {x : ℝ} (hx : 1 ≤ x) :
    let l := fun t : ℝ ↦ ((-9 / 16 : ℝ) : ℂ) + Complex.I * t
    let r := fun t : ℝ ↦ ((9 / 16 : ℝ) : ℂ) + Complex.I * t
    let W := fun z : ℂ ↦ K.phaseKernel z ^ 2 * ((x ^ 2 : ℝ) : ℂ) ^ z
    (∑' γ : ℂ,
        (MeromorphicOn.divisor χ.completedLFunction Set.univ γ : ℂ) *
          K.phaseKernel (Complex.I * (γ.im : ℂ)) ^ 2 *
          ((x : ℂ) ^ (Complex.I * (γ.im : ℂ))) ^ 2) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
            (∫ t : ℝ, -logDeriv χ.completedLFunction (l t + 1 / 2) * W (l t)) +
          ((1 / (2 * Real.pi) : ℝ) : ℂ) *
            (∫ t : ℝ, logDeriv χ.gammaFactor (r t + 1 / 2) * W (r t)) -
        ∑ n ∈ Finset.Ioc 0 ⌊x ^ 2 * Real.exp 10⌋₊,
          ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) * χ n *
            Analysis.inverseMellin (fun z ↦ K.phaseKernel z ^ 2) 0 ((n : ℝ) / x ^ 2) := by
  intro l r W
  rw [high_gaussian_square_contours K hq hg hp hne hx]
  dsimp only
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  obtain ⟨hn₀, hn₁⟩ := Finset.mem_Ioc.mp hn
  have hx₀ : 0 < x ^ 2 := pow_pos (zero_lt_one.trans_le hx) 2
  have htop := (Nat.le_floor_iff (mul_nonneg hx₀.le (Real.exp_pos 10).le)).mp hn₁
  have hu := div_pos (Nat.cast_pos.mpr hn₀) hx₀
  have hu₁ : (n : ℝ) / x ^ 2 ≤ Real.exp 10 :=
    (div_le_iff₀ hx₀).mpr (by simpa only [mul_comm] using htop)
  rw [high_gaussian_square_inverse_eq K hu hu₁]
  ring

/-- After removing the principal term and the primes above the original
cutoff, the squared-cutoff K186 Mangoldt sum differs by at most the ramified
square budget. The weight is the inverse profile used in the explicit formula. -/
public theorem k186_square_prime_residual {q : ℕ} (hq : q ≠ 0) (χ : DirichletCharacter ℂ q)
    (hi : χ⁻¹ = χ) {X : ℝ} (hX : Real.exp 10 ≤ X)
    (hsmall : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ X → χ p = 1) :
    let K := HighGaussianKernel.k186
    let s := Finset.Ioc 0 ⌊X ^ 2 * Real.exp 10⌋₊
    let W := fun m : ℕ ↦ Analysis.inverseMellin (fun z ↦ K.phaseKernel z ^ 2) 0 ((m : ℝ) / X ^ 2)
    let A := fun m : ℕ ↦ (↑(ArithmeticFunction.vonMangoldt m / Real.sqrt m) : ℂ)
    ‖(∑ m ∈ s, A m * χ m * W m) - (∑ m ∈ s, A m * W m) -
          (∑ p ∈ s.filter (fun p : ℕ ↦ p.Prime ∧ X < (p : ℝ)), A p * (χ p - 1) * W p)‖ ≤
      (39 / 200) * Real.log q / X := by
  classical
  intro K s W A
  let Q := q.primeFactors.filter (fun p : ℕ ↦ X < (p : ℝ))
  let R := q.primeFactors.filter (fun p : ℕ ↦ X < (p : ℝ) ∧ p ^ 2 ∈ s)
  let V := fun m : ℕ ↦ if m ∈ s then W m else 0
  let U := fun m : ℕ ↦ W m / (Real.sqrt m : ℂ)
  have hsplit := square_cutoff_twist_split hq χ hi hX hsmall U
  dsimp only at hsplit
  have hterm (m : ℕ) (z : ℂ) :
    (ArithmeticFunction.vonMangoldt m : ℂ) * z * U m = A m * z * W m := by
    simp only [U, A, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv]
    ring
  have hterm' (m : ℕ) : (ArithmeticFunction.vonMangoldt m : ℂ) * U m = A m * W m := by
    simpa only [mul_one] using hterm m 1
  simp only [hterm, hterm'] at hsplit
  change _ = _ - (∑ p ∈ R, A (p ^ 2) * W (p ^ 2)) at hsplit
  rw [hsplit, sub_sub_cancel_left, norm_neg]
  have hR : R = Q.filter (fun p ↦ p ^ 2 ∈ s) := by
    ext p
    simp only [R, Q, Finset.mem_filter, and_assoc]
  have hsum : (∑ p ∈ R, A (p ^ 2) * W (p ^ 2)) = ∑ p ∈ Q, A (p ^ 2) * V (p ^ 2) := by
    rw [hR, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : p ^ 2 ∈ s
    · simp only [V, ite_eq_left hp]
    · simp only [V, ite_eq_right hp, mul_zero]
  rw [hsum]
  have hX₀ := (Real.exp_pos 10).trans_le hX
  apply square_ramified_log_bound hq hX₀ (by norm_num only) V
  intro p _ hp
  by_cases hps : p ^ 2 ∈ s
  · rw [show V (p ^ 2) = W (p ^ 2) from ite_eq_left hps]
    exact
      k186_square_inverse_le
        (div_pos (Nat.cast_pos.mpr (pow_pos (Nat.cast_pos.mp (hX₀.trans hp)) 2)) (pow_pos hX₀ 2))
  · simp only [V, ite_eq_right hps, norm_zero]
    norm_num only

/-- The squared absolute mass is a finite sum of balanced poles with twice
the original denominator degree, on the same strip. -/
public theorem high_gaussian_mass_square_sum (K : HighGaussianKernel) {z : ℂ}
    (hl : -(K.pole : ℝ) < z.re) (hr : z.re < (K.pole : ℝ)) :
    let P := normSqPolynomial K.pole K.polynomial
    let u := (K.pole : ℂ) ^ 2 - z ^ 2
    K.massExtension z ^ 2 =
      ∑ j ∈ Finset.range (2 * K.degree + 1),
        (K.normalization : ℂ) ^ 2 * (((P ^ 2).coeff j : ℚ) : ℂ) / u ^ (2 * (K.degree + 2) - j) := by
  intro P u
  have hd :=
    norm_sq_polynomial_degree K.pole K.polynomial (by cases K <;> decide : 1 ≤ K.degree)
      (high_gaussian_polynomial_degree K)
  have hdeg : (P ^ 2).natDegree ≤ 2 * K.degree := by
    calc
      _ ≤ 2 * P.natDegree := Polynomial.natDegree_pow_le
      _ ≤ _ := Nat.mul_le_mul_left 2 hd
  have hp : (K.pole : ℂ) + z ≠ 0 := by
    intro h
    have he := congrArg Complex.re h
    simp only [Complex.add_re, Complex.zero_re, ← Complex.ofReal_ratCast, Complex.ofReal_re] at he
    linarith only [hl, he]
  have hm : (K.pole : ℂ) - z ≠ 0 := by
    intro h
    have he := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.zero_re, ← Complex.ofReal_ratCast, Complex.ofReal_re] at he
    linarith only [hr, he]
  have hu : u ≠ 0 := by
    have he : u = ((K.pole : ℂ) + z) * ((K.pole : ℂ) - z) := by
      dsimp only [u]
      ring
    rw [he]
    exact mul_ne_zero hp hm
  change ((K.normalization : ℂ) * P.eval₂ (Rat.castHom ℂ) u / u ^ (K.degree + 2)) ^ 2 = _
  rw [div_pow, mul_pow, ← Polynomial.eval₂_pow, ← pow_mul, mul_comm (K.degree + 2) 2,
    Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hdeg)]
  simp only [Rat.coe_castHom, Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ 2 * (K.degree + 2) :=
    (Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans
      (Nat.mul_le_mul_left 2 (Nat.le_add_right _ _))
  have hpow : u ^ j / u ^ (2 * (K.degree + 2)) = 1 / u ^ (2 * (K.degree + 2) - j) := by
    apply (div_eq_div_iff (pow_ne_zero _ hu) (pow_ne_zero _ hu)).mpr
    rw [← pow_add, Nat.add_comm j, Nat.sub_add_cancel hj', one_mul]
  rw [← mul_assoc, mul_div_assoc, hpow, mul_one_div]

/-- On the strip, the squared mass is a signed combination of admissible
balanced kernels. The least opposite-pole order is four. -/
public theorem high_gaussian_mass_square_balanced (K : HighGaussianKernel) {z : ℂ}
    (hl : -(K.pole : ℝ) < z.re) (hr : z.re < (K.pole : ℝ)) :
    let P := (normSqPolynomial K.pole K.polynomial) ^ 2
    let B := fun j ↦ balancedPoleKernel K.pole (high_gaussian_pole_ge_two K) (2 * K.degree + 3 - j)
    K.massExtension z ^ 2 =
      ∑ j ∈ Finset.range (2 * K.degree + 1),
        ((K.normalization : ℂ) ^ 2 * (P.coeff j : ℂ)) * (B j).function z := by
  intro P B
  rw [high_gaussian_mass_square_sum K hl hr]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hk : 2 * K.degree + 3 - j + 1 = 2 * (K.degree + 2) - j := by
    have hj₃ : j ≤ 2 * K.degree + 3 := hj'.trans (Nat.le_add_right _ _)
    rw [← Nat.sub_add_comm hj₃]
    congr 1
  rw [show (B j).function z = _ from balanced_pole_function _ _ _ _, hk, Complex.ofReal_ratCast,
    mul_one_div]

/-- Under GRH, the squared mass zero series equals the finite combination
of unit-scale balanced zero series, preserving the original multiplicity. -/
public theorem high_gaussian_mass_square_zeros (K : HighGaussianKernel) {q : ℕ} [NeZero q]
    (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hp : χ.IsPrimitive)
    (hne : χ ≠ 1) :
    let P := (normSqPolynomial K.pole K.polynomial) ^ 2
    let B := fun j ↦ balancedPoleKernel K.pole (high_gaussian_pole_ge_two K) (2 * K.degree + 3 - j)
    (∑' ρ : ℂ,
        (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℂ) *
          K.massExtension (Complex.I * (ρ.im : ℂ)) ^ 2) =
      ∑ j ∈ Finset.range (2 * K.degree + 1),
        ((K.normalization : ℂ) ^ 2 * (P.coeff j : ℂ)) *
          ∑' ρ : ℂ, (B j).oscillatingZeroTerm χ 1 ρ := by
  intro P B
  rw [←
    LLS.PaperStatements.MellinKernel.tsum_signed_oscillating_zero _ B _ hq hg hp hne
      (inv_ne_one.mpr hne) (by norm_num only : (0 : ℝ) < 1)]
  apply tsum_congr
  intro ρ
  have hre : (Complex.I * (ρ.im : ℂ)).re = 0 := by
    simp only [Complex.mul_re, Complex.I_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero]
  have ha := (by norm_num only : (0 : ℝ) < 2).trans_le (high_gaussian_pole_ge_two K)
  rw [high_gaussian_mass_square_balanced K (hre ▸ neg_lt_zero.mpr ha) (hre ▸ ha), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [LLS.PaperStatements.MellinKernel.oscillatingZeroTerm,
    LLS.PaperStatements.MellinKernel.kernelZeroTerm, Complex.ofReal_one, Complex.one_cpow, mul_one]
  rw [mul_left_comm]

/-- At unit scale the inverse transform of the squared mass is independent
of the common contour and equals the finite sum of balanced profiles. -/
public theorem high_gaussian_mass_square_at_one (K : HighGaussianKernel) {c : ℝ}
    (hl : -(K.pole : ℝ) < c) (hr : c < (K.pole : ℝ)) :
    let P := (normSqPolynomial K.pole K.polynomial) ^ 2
    let k := fun j ↦ 2 * K.degree + 3 - j
    Analysis.inverseMellin (fun z ↦ K.massExtension z ^ 2) c 1 =
      ∑ j ∈ Finset.range (2 * K.degree + 1),
        ((K.normalization : ℂ) ^ 2 * (P.coeff j : ℂ)) *
          ((1 / 2 * k131SymmetricProfile K.pole (k j + 1) (k j + 1) 1 : ℝ) : ℂ) := by
  intro P k
  let s := Finset.range (2 * K.degree + 1)
  let B := fun j ↦ balancedPoleKernel K.pole (high_gaussian_pole_ge_two K) (k j)
  let a := fun j ↦ (K.normalization : ℂ) ^ 2 * (P.coeff j : ℂ)
  let L := fun t : ℝ ↦ (c : ℂ) + Complex.I * t
  have hL (t : ℝ) : (L t).re = c := by
    simp only [L, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, zero_mul, mul_zero, sub_zero, add_zero]
  have hB (j : ℕ) : MeasureTheory.Integrable (fun t ↦ a j * (B j).function (L t)) := by
    change MeasureTheory.Integrable (fun t ↦ a j * balancedPoleFn K.pole (k j) (L t))
    have h := balanced_vertical hl hr (k j)
    simpa only [Complex.VerticalIntegrable, L, mul_comm Complex.I] using h.const_mul (a j)
  calc
    _ = ∑ j ∈ s, a j * Analysis.inverseMellin (B j).function c 1 := by
      unfold Analysis.inverseMellin
      simp only [Complex.ofReal_one, Complex.one_cpow, mul_one]
      have he (t : ℝ) : K.massExtension (L t) ^ 2 = ∑ j ∈ s, a j * (B j).function (L t) :=
        high_gaussian_mass_square_balanced K (by rwa [hL]) (by rwa [hL])
      change _ * (∫ t : ℝ, K.massExtension (L t) ^ 2) = _
      simp_rw [he]
      rw [MeasureTheory.integral_finsetSum _ (fun j _ ↦ hB j), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [MeasureTheory.integral_const_mul, mul_left_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [balanced_pole_inverse _ _ hl hr zero_lt_one]

/-- The constant conductor term for the squared mass equals the conductor
logarithm times the central inverse Mellin value of that mass. -/
public theorem high_gaussian_square_conductor (K : HighGaussianKernel) (q : ℕ) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ t : ℝ, Complex.log (q : ℂ) * K.massExtension (((-9 / 16 : ℝ) : ℂ) + Complex.I * t) ^ 2) =
      Complex.log (q : ℂ) * Analysis.inverseMellin (fun z ↦ K.massExtension z ^ 2) 0 1 := by
  have ha := high_gaussian_pole_ge_two K
  have he :
    Analysis.inverseMellin (fun z ↦ K.massExtension z ^ 2) (-9 / 16) 1 =
      Analysis.inverseMellin (fun z ↦ K.massExtension z ^ 2) 0 1 := by
    rw [high_gaussian_mass_square_at_one K (by linarith only [ha]) (by linarith only [ha]),
      high_gaussian_mass_square_at_one K (by linarith only [ha]) (by linarith only [ha])]
  unfold Analysis.inverseMellin at he
  simp only [Complex.ofReal_one, Complex.one_cpow, mul_one] at he
  rw [MeasureTheory.integral_const_mul, mul_left_comm]
  simpa only [Analysis.inverseMellin, Complex.ofReal_one, Complex.one_cpow, mul_one] using
    congrArg (Complex.log (q : ℂ) * ·) he

/-- The balanced unit profile is the constant coefficient of its Fourier polynomial. -/
private theorem balanced_profile_one_rat (a : ℚ) (ha : 2 ≤ (a : ℝ)) {m : ℕ} (hm : 0 < m) :
    k131SymmetricProfile a m m 1 = (oppositeCoeffFast a m m 0 : ℝ) := by
  rw [middle_balanced_profile_log a ha m hm zero_lt_one]
  simp only [Real.log_one, abs_zero, mul_zero, Real.exp_zero, one_mul, Polynomial.eval₂_at_zero,
    Rat.coe_castHom, opposite_pole_coeff_eq, oppositeCoeffFast_eq]

/-- The central squared mass from the batched rational coefficients of the numerator. -/
private def squareCentralRat (K : HighGaussianKernel) : ℚ :=
  let row := numeratorNormTable K
  ∑ j ∈ Finset.range (2 * K.degree + 1),
    K.normalization ^ 2 * (∑ v ∈ Finset.antidiagonal j, row[v.1]?.getD 0 * row[v.2]?.getD 0) *
        oppositeCoeffFast K.pole (2 * K.degree + 3 - j + 1) (2 * K.degree + 3 - j + 1) 0 /
      2

/-- The rational central value equals the inverse Mellin value in the conductor term. -/
private theorem square_central_rat_eq (K : HighGaussianKernel) :
    Analysis.inverseMellin (fun z ↦ K.massExtension z ^ 2) 0 1 = (squareCentralRat K : ℂ) := by
  let P := normSqPolynomial K.pole K.polynomial
  have ha := high_gaussian_pole_ge_two K
  rw [high_gaussian_mass_square_at_one K (by linarith only [ha]) (by linarith only [ha])]
  dsimp only
  simp only [squareCentralRat, Rat.cast_sum, Rat.cast_div, Rat.cast_mul, Rat.cast_pow,
    Rat.cast_ofNat]
  apply Finset.sum_congr rfl
  intro j _
  rw [balanced_profile_one_rat K.pole ha (Nat.succ_pos _)]
  have hc (i : ℕ) : (numeratorNormTable K)[i]?.getD 0 = P.coeff i := by
    by_cases hi : i ≤ K.degree
    · rw [numerator_norm_table_eq K i hi, norm_numerator_coeff_eq K i]
    · have hd :=
        norm_sq_polynomial_degree K.pole K.polynomial (by cases K <;> decide : 1 ≤ K.degree)
          (high_gaussian_polynomial_degree K)
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hd.trans_lt (lt_of_not_ge hi))]
      simp only [numeratorNormTable, Array.getElem?_ofFn,
        dite_eq_right (Nat.not_lt.mpr (Nat.succ_le_of_lt (lt_of_not_ge hi))), Option.getD_none]
  simp only [← Rat.cast_sum, ← Rat.cast_mul, hc, ← Polynomial.coeff_mul, ← pow_two,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
    Complex.ofReal_ratCast]
  ring

/-- The K186 squared mass contributes more than 11/100 per conductor logarithm. -/
public theorem k186_square_central_gt :
    (11 / 100 : ℝ) <
      (Analysis.inverseMellin (fun z ↦ HighGaussianKernel.k186.massExtension z ^ 2) 0 1).re := by
  rw [square_central_rat_eq, ← Complex.ofReal_ratCast, Complex.ofReal_re]
  have h : (11 / 100 : ℚ) < squareCentralRat .k186 := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr h

/-- For primitive nonprincipal data under GRH, the squared absolute zero mass
has a signed contour formula with two common lines and a unit-scale arithmetic term. -/
public theorem high_gaussian_mass_square_contours (K : HighGaussianKernel) {q : ℕ} [NeZero q]
    (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hp : χ.IsPrimitive)
    (hne : χ ≠ 1) :
    let P := (normSqPolynomial K.pole K.polynomial) ^ 2
    let B := fun j ↦ balancedPoleKernel K.pole (high_gaussian_pole_ge_two K) (2 * K.degree + 3 - j)
    let c := fun j ↦ (K.normalization : ℂ) ^ 2 * (P.coeff j : ℂ)
    let s := Finset.range (2 * K.degree + 1)
    let l := fun t : ℝ ↦ ((-9 / 16 : ℝ) : ℂ) + Complex.I * t
    let r := fun t : ℝ ↦ ((9 / 16 : ℝ) : ℂ) + Complex.I * t
    let d := ((1 / (2 * Real.pi) : ℝ) : ℂ)
    (∑' ρ : ℂ,
        (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℂ) *
          K.massExtension (Complex.I * (ρ.im : ℂ)) ^ 2) =
      d * (∫ t : ℝ, -logDeriv χ.completedLFunction (l t + 1 / 2) * K.massExtension (l t) ^ 2) +
          d * (∫ t : ℝ, logDeriv χ.gammaFactor (r t + 1 / 2) * K.massExtension (r t) ^ 2) -
        (∑' n : ℕ, ∑ j ∈ s, c j * (B j).summand χ 1 n) := by
  intro P B c s l r d
  have h :=
    LLS.PaperStatements.MellinKernel.tsum_signed_kernel_contours s B c hq hg hp hne
      (inv_ne_one.mpr hne) (a := (-9 / 16 : ℝ)) (b := 9 / 16) (x := 1) (by norm_num only)
      (fun j _ ↦ by
        rw [show (B j).delta = 1 / 8 from balanced_pole_delta _ _ _]; norm_num only)
      (fun j _ ↦ by
        rw [show (B j).delta = 1 / 8 from balanced_pole_delta _ _ _]; norm_num only)
      (by norm_num only) (by norm_num only) le_rfl (by norm_num only) (by norm_num only)
  have hz (j : ℕ) (F : ℂ → ℂ) : (B j).weightedResidue F 1 (-1 / 2) = 0 := by
    simp only [LLS.PaperStatements.MellinKernel.weightedResidue, ite_true]
    change -logDeriv F (-1 / 2) * (((-1 / 2 : ℂ) + 1 / 2) * _ * _) = 0
    rw [neg_div, neg_add_cancel, zero_mul, zero_mul, mul_zero]
  have hzero := high_gaussian_mass_square_zeros K hq hg hp hne
  dsimp only at hzero
  rw [←
    LLS.PaperStatements.MellinKernel.tsum_signed_oscillating_zero s B c hq hg hp hne
      (inv_ne_one.mpr hne) (by norm_num only : (0 : ℝ) < 1)] at hzero
  dsimp only at h
  simp only [hz, Complex.ofReal_one, Complex.one_cpow, mul_one, mul_zero, Finset.sum_const_zero,
    zero_sub, ← hzero] at h
  have hmass (b : ℝ) (hl : -(K.pole : ℝ) < b) (hr : b < (K.pole : ℝ)) (t : ℝ) (g : ℂ) :
    (∑ j ∈ s, c j * (g * (B j).function ((b : ℂ) + Complex.I * t))) =
      g * K.massExtension ((b : ℂ) + Complex.I * t) ^ 2 := by
    have hre : ((b : ℂ) + Complex.I * t).re = b := by
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        zero_mul, mul_zero, sub_zero, add_zero]
    rw [high_gaussian_mass_square_balanced K (z := (b : ℂ) + Complex.I * t) (by rwa [hre])
        (by rwa [hre]),
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact mul_left_comm _ _ _
  have ha := high_gaussian_pole_ge_two K
  simp_rw [hmass (-9 / 16) (by linarith only [ha]) (by linarith only [ha]),
    hmass (9 / 16) (by linarith only [ha]) (by linarith only [ha])] at h
  dsimp only [l, r, d]
  linear_combination h

/-- For primitive nonprincipal data under GRH, the squared absolute zero mass
has a conductor main term and an exact remainder on the same two lines. -/
public theorem high_gaussian_square_contour_split (K : HighGaussianKernel) {q : ℕ} [NeZero q]
    (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hp : χ.IsPrimitive)
    (hne : χ ≠ 1) :
    let P := (normSqPolynomial K.pole K.polynomial) ^ 2
    let B := fun j ↦ balancedPoleKernel K.pole (high_gaussian_pole_ge_two K) (2 * K.degree + 3 - j)
    let c := fun j ↦ (K.normalization : ℂ) ^ 2 * (P.coeff j : ℂ)
    let s := Finset.range (2 * K.degree + 1)
    let l := fun t : ℝ ↦ ((-9 / 16 : ℝ) : ℂ) + Complex.I * t
    let r := fun t : ℝ ↦ ((9 / 16 : ℝ) : ℂ) + Complex.I * t
    let d := ((1 / (2 * Real.pi) : ℝ) : ℂ)
    (∑' ρ : ℂ,
        (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℂ) *
          K.massExtension (Complex.I * (ρ.im : ℂ)) ^ 2) =
      Complex.log (q : ℂ) * Analysis.inverseMellin (fun z ↦ K.massExtension z ^ 2) 0 1 +
          d *
            (∫ t : ℝ,
              (-logDeriv χ.completedLFunction (l t + 1 / 2) - Complex.log (q : ℂ)) *
                K.massExtension (l t) ^ 2) +
          d * (∫ t : ℝ, logDeriv χ.gammaFactor (r t + 1 / 2) * K.massExtension (r t) ^ 2) -
        (∑' n : ℕ, ∑ j ∈ s, c j * (B j).summand χ 1 n) := by
  intro P B c s l r d
  let F := fun t : ℝ ↦ -logDeriv χ.completedLFunction (l t + 1 / 2)
  have ha := high_gaussian_pole_ge_two K
  have hl (t : ℝ) : (l t).re = -9 / 16 := by
    simp only [l, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, zero_mul, mul_zero, sub_zero, add_zero]
  have he (t : ℝ) : K.massExtension (l t) ^ 2 = ∑ j ∈ s, c j * (B j).function (l t) :=
    high_gaussian_mass_square_balanced K
      (by
        rw [hl]; linarith only [ha])
      (by
        rw [hl]; linarith only [ha])
  have hB (j : ℕ) : MeasureTheory.Integrable (fun t ↦ (B j).function (l t)) := by
    change MeasureTheory.Integrable (fun t ↦ balancedPoleFn K.pole (2 * K.degree + 3 - j) (l t))
    have h :=
      balanced_vertical (a := (K.pole : ℝ)) (c := -9 / 16) (by linarith only [ha])
        (by linarith only [ha]) (2 * K.degree + 3 - j)
    simpa only [Complex.VerticalIntegrable, l, mul_comm Complex.I] using h
  have hm : MeasureTheory.Integrable (fun t ↦ K.massExtension (l t) ^ 2) := by
    simp_rw [he]
    exact MeasureTheory.integrable_finsetSum _ (fun j _ ↦ (hB j).const_mul _)
  have hf : MeasureTheory.Integrable (fun t ↦ F t * K.massExtension (l t) ^ 2) := by
    simp_rw [he, Finset.mul_sum, mul_left_comm (F _)]
    refine MeasureTheory.integrable_finsetSum _ (fun j _ ↦ ?_)
    have hδ : (B j).delta = 1 / 8 := balanced_pole_delta _ _ _
    have h :=
      LLS.PaperStatements.MellinKernel.integrable_completed_left_line (B j) hp hne
        (inv_ne_one.mpr hne) (c := -9 / 16) (x := 1)
        (by
          rw [hδ]; norm_num only)
        (by norm_num only) (by norm_num only) zero_lt_one
    simpa only [F, l, Complex.ofReal_one, Complex.one_cpow, mul_one] using h.const_mul (c j)
  have h := high_gaussian_mass_square_contours K hq hg hp hne
  dsimp only at h
  have hsplit :
    d * (∫ t : ℝ, (F t - Complex.log (q : ℂ)) * K.massExtension (l t) ^ 2) =
      d * (∫ t : ℝ, F t * K.massExtension (l t) ^ 2) -
        Complex.log (q : ℂ) * Analysis.inverseMellin (fun z ↦ K.massExtension z ^ 2) 0 1 := by
    simp only [sub_mul]
    rw [MeasureTheory.integral_sub hf (hm.const_mul _), mul_sub]
    rw [show d * (∫ t : ℝ, Complex.log (q : ℂ) * K.massExtension (l t) ^ 2) = _ from
        high_gaussian_square_conductor K q]
  rw [hsplit]
  dsimp only [F, l, r, d]
  linear_combination h

/-- The conductor-free majorant on a bounded vertical line is integrable by the
balanced-kernel decay and the logarithmic growth of the derivative. -/
private theorem square_moment_integrable (K : HighGaussianKernel) {b : ℝ} (hb : |b| ≤ 1) :
    let l := fun t : ℝ ↦ ((b : ℝ) : ℂ) + Complex.I * t
    MeasureTheory.Integrable
      (fun t ↦ (284 * (Real.log (4 + |t|) + 1)) * ‖K.massExtension (l t) ^ 2‖) := by
  intro l
  let P := (normSqPolynomial K.pole K.polynomial) ^ 2
  let s := Finset.range (2 * K.degree + 1)
  let c := fun j ↦ (K.normalization : ℂ) ^ 2 * (P.coeff j : ℂ)
  let C := ∑ j ∈ s, ‖c j‖
  have ha := high_gaussian_pole_ge_two K
  have hbound := abs_le.mp hb
  have hleft : -(K.pole : ℝ) < b := by linarith only [ha, hbound.1, hbound.2]
  have hright : (b : ℝ) < K.pole := by linarith only [ha, hbound.1, hbound.2]
  have hM : MeasureTheory.Integrable (fun t ↦ K.massExtension (l t)) := by
    have h := high_gaussian_mass_vertical K hleft hright
    simpa only [Complex.VerticalIntegrable, l, mul_comm Complex.I] using h
  have hlog (t : ℝ) : 0 ≤ Real.log (4 + |t|) + 1 := by
    have := Real.log_nonneg (by linarith only [abs_nonneg t] : (1 : ℝ) ≤ 4 + |t|)
    linarith only [this]
  have hnorm (t : ℝ) : ‖K.massExtension (l t) ^ 2‖ ≤ C / (1 + t ^ 2) := by
    have hr : (l t).re = b := by
      simp only [l, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, zero_mul, mul_zero, sub_zero, add_zero]
    have hi : (l t).im = t := by
      simp only [l, Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add]
    rw [high_gaussian_mass_square_balanced K (by rwa [hr]) (by rwa [hr])]
    refine (norm_sum_le _ _).trans ?_
    change _ ≤ C / (1 + t ^ 2)
    rw [show C / (1 + t ^ 2) = ∑ j ∈ s, ‖c j‖ / (1 + t ^ 2) from Finset.sum_div _ _ _]
    apply Finset.sum_le_sum
    intro j _
    have hdec := balanced_decay ha (2 * K.degree + 3 - j) (s := l t) (by rwa [hr])
    have ht : |t| ≤ ‖l t‖ := by simpa only [hi] using Complex.abs_im_le_norm (l t)
    have hden := add_le_add_right (pow_le_pow_left₀ (abs_nonneg t) ht 2) 1
    rw [sq_abs] at hden
    rw [norm_mul, balanced_pole_function]
    change ‖c j‖ * ‖balancedPoleFn K.pole (2 * K.degree + 3 - j) (l t)‖ ≤ _
    rw [div_eq_mul_inv]
    exact
      mul_le_mul_of_nonneg_left
        (hdec.trans
          (by
            rw [← one_div (1 + t ^ 2)]
            exact
              div_le_div_of_nonneg_left zero_le_one
                (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg t)) hden))
        (norm_nonneg _)
  have hcont : Continuous (fun t : ℝ ↦ Real.log (4 + |t|) + 1) :=
    ((continuous_const.add continuous_abs).log
          (fun t ↦ (by linarith only [abs_nonneg t] : 0 < 4 + |t|).ne')).add
      continuous_const
  apply
    (Analysis.integrable_log_add_abs_div_one_add_sq.const_mul (284 * C)).mono'
      ((hcont.const_mul 284).aestronglyMeasurable.mul (hM.aestronglyMeasurable.pow 2).norm)
  apply Filter.Eventually.of_forall
  intro t
  change ‖284 * (Real.log (4 + |t|) + 1) * ‖K.massExtension (l t) ^ 2‖‖ ≤ _
  rw [Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num only) (hlog t)) (norm_nonneg _))]
  exact
    (mul_le_mul_of_nonneg_left (hnorm t) (mul_nonneg (by norm_num only) (hlog t))).trans_eq
      (by ring)

/-- Subtracting the conductor logarithm before taking norms leaves the
right-line completed derivative, bounded independently of the conductor. -/
private theorem square_left_derivative_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hp : χ.IsPrimitive) (hne : χ ≠ 1) (t : ℝ) :
    ‖-logDeriv χ.completedLFunction (((-1 / 16 : ℝ) : ℂ) + Complex.I * t) - Complex.log (q : ℂ)‖ ≤
      284 * (Real.log (4 + |t|) + 1) := by
  let s : ℂ := ((17 / 16 : ℝ) : ℂ) + Complex.I * ((-t : ℝ) : ℂ)
  have hr : 1 ≤ s.re := by
    simp only [s, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
    norm_num only
  have hi := inv_ne_one.mpr hne
  have he :=
    AnalyticNumberTheory.DirichletLFunction.completedLogDeriv_functionalEq hp hne
      (AnalyticNumberTheory.DirichletLFunction.completed_ne_zero_of_one_le_re hi hr)
  have hs : 1 - s = ((-1 / 16 : ℝ) : ℂ) + Complex.I * t := by
    simp only [s, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  rw [hs] at he
  rw [he, add_sub_cancel_left]
  have hb := AnalyticNumberTheory.DirichletLFunction.completedLogDeriv_17_16_log_bound hi (-t)
  simp only [s, abs_neg] at hb ⊢
  have hl : 0 ≤ Real.log (4 + |t|) := Real.log_nonneg (by linarith only [abs_nonneg t])
  linarith only [hb, hl]

/-- An integrable mass moment controls the left-contour remainder uniformly
over the conductor and the primitive nonprincipal character. -/
public theorem square_left_residual_norm_le (K : HighGaussianKernel) {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hp : χ.IsPrimitive) (hne : χ ≠ 1) :
    let l := fun t : ℝ ↦ ((-9 / 16 : ℝ) : ℂ) + Complex.I * t
    let M := fun t : ℝ ↦ (284 * (Real.log (4 + |t|) + 1)) * ‖K.massExtension (l t) ^ 2‖
    ‖∫ t : ℝ,
          (-logDeriv χ.completedLFunction (l t + 1 / 2) - Complex.log (q : ℂ)) *
            K.massExtension (l t) ^ 2‖ ≤
      ∫ t : ℝ, M t := by
  intro l M
  apply
    MeasureTheory.norm_integral_le_of_norm_le
      (square_moment_integrable K (b := -9 / 16) (by norm_num only [abs_neg, abs_of_nonneg]))
  apply Filter.Eventually.of_forall
  intro t
  have hs : l t + 1 / 2 = ((-1 / 16 : ℝ) : ℂ) + Complex.I * t := by
    simp only [l, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  rw [norm_mul, hs]
  exact mul_le_mul_of_nonneg_right (square_left_derivative_le hp hne t) (norm_nonneg _)

/-- The right gamma contribution is bounded by a fixed logarithmic moment
of the squared mass, uniformly in the character and its conductor. -/
public theorem square_gamma_residual_norm_le (K : HighGaussianKernel) {q : ℕ}
    (χ : DirichletCharacter ℂ q) :
    let r := fun t : ℝ ↦ ((9 / 16 : ℝ) : ℂ) + Complex.I * t
    ‖∫ t : ℝ, logDeriv χ.gammaFactor (r t + 1 / 2) * K.massExtension (r t) ^ 2‖ ≤
      ∫ t : ℝ, (284 * (Real.log (4 + |t|) + 1)) * ‖K.massExtension (r t) ^ 2‖ := by
  intro r
  apply
    MeasureTheory.norm_integral_le_of_norm_le
      (square_moment_integrable K (b := 9 / 16) (by norm_num only [abs_of_nonneg]))
  apply Filter.Eventually.of_forall
  intro t
  have hs : r t + 1 / 2 = ((17 / 16 : ℝ) : ℂ) + Complex.I * t := by
    simp only [r, Complex.ofReal_div, Complex.ofReal_ofNat]
    ring
  have hr : (r t + 1 / 2).re = 17 / 16 := by
    rw [hs]
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, mul_zero, sub_zero, add_zero]
  have hi : (r t + 1 / 2).im = t := by
    rw [hs]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, Complex.I_re,
      Complex.I_im, zero_mul, one_mul, zero_add]
  have h := AnalyticNumberTheory.DirichletLFunction.gammaLogDeriv_17_16_log_bound χ hr
  rw [hi] at h
  have hlog : 0 ≤ Real.log (4 + |t|) := Real.log_nonneg (by linarith only [abs_nonneg t])
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [h, hlog]) (norm_nonneg _)

/-- The arithmetic remainder at unit scale is bounded by the absolute
principal sums of the finitely many balanced components. -/
public theorem square_arithmetic_residual_norm_le (K : HighGaussianKernel) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) :
    let P := (normSqPolynomial K.pole K.polynomial) ^ 2
    let B := fun j ↦ balancedPoleKernel K.pole (high_gaussian_pole_ge_two K) (2 * K.degree + 3 - j)
    let c := fun j ↦ (K.normalization : ℂ) ^ 2 * (P.coeff j : ℂ)
    let s := Finset.range (2 * K.degree + 1)
    ‖∑' n : ℕ, ∑ j ∈ s, c j * (B j).summand χ 1 n‖ ≤
      ∑ j ∈ s, ‖c j‖ * ∑' n : ℕ, ‖(B j).summand (1 : DirichletCharacter ℂ 1) 1 n‖ := by
  intro P B c s
  let e := (1 : DirichletCharacter ℂ 1)
  rw [LLS.PaperStatements.MellinKernel.tsum_kernel_finset_sum s B c χ zero_lt_one]
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro j _
  have h (n : ℕ) : ‖(B j).summand χ 1 n‖ ≤ ‖(B j).summand e 1 n‖ := by
    by_cases hn : n = 0
    · simp only [hn, LLS.PaperStatements.MellinKernel.summand, ite_true, norm_zero, le_refl]
    simp only [LLS.PaperStatements.MellinKernel.summand, ite_eq_right hn, norm_mul, e,
      MulChar.one_apply (isUnit_of_subsingleton (n : ZMod 1)), mul_one]
    exact
      mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (χ.norm_le_one (n : ZMod q)) (norm_nonneg (_ : ℂ))).trans_eq
          (mul_one _))
        (norm_nonneg _)
  have ht := norm_tsum_le_tsum_norm ((B j).summable_summand χ zero_lt_one).norm
  have hb :=
    Summable.tsum_le_tsum h ((B j).summable_summand χ zero_lt_one).norm
      ((B j).summable_summand e zero_lt_one).norm
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (ht.trans hb) (norm_nonneg _)

/-- The squared K186 mass has a uniform lower bound with conductor slope
11/100. The additive constant bounds both contour remainders and the
unit-scale arithmetic term. -/
public theorem k186_square_mass_lower :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ {q : ℕ} [NeZero q],
          2 ≤ q →
            ∀ {χ : DirichletCharacter ℂ q},
              AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis →
                χ.IsPrimitive →
                χ ≠ 1 →
                (11 / 100) * Real.log q - C ≤
                  (∑' ρ : ℂ,
                      (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℂ) *
                        HighGaussianKernel.k186.massExtension (Complex.I * (ρ.im : ℂ)) ^ 2).re := by
  let K := HighGaussianKernel.k186
  let P := (normSqPolynomial K.pole K.polynomial) ^ 2
  let B := fun j ↦ balancedPoleKernel K.pole (high_gaussian_pole_ge_two K) (2 * K.degree + 3 - j)
  let c := fun j ↦ (K.normalization : ℂ) ^ 2 * (P.coeff j : ℂ)
  let s := Finset.range (2 * K.degree + 1)
  let l := fun t : ℝ ↦ ((-9 / 16 : ℝ) : ℂ) + Complex.I * t
  let r := fun t : ℝ ↦ ((9 / 16 : ℝ) : ℂ) + Complex.I * t
  let d := 1 / (2 * Real.pi)
  let J := fun b : ℝ → ℂ ↦ ∫ t : ℝ, (284 * (Real.log (4 + |t|) + 1)) * ‖K.massExtension (b t) ^ 2‖
  let A := ∑ j ∈ s, ‖c j‖ * ∑' n : ℕ, ‖(B j).summand (1 : DirichletCharacter ℂ 1) 1 n‖
  have hd : 0 ≤ d := one_div_nonneg.mpr (mul_nonneg zero_le_two Real.pi_pos.le)
  have hJ (b : ℝ → ℂ) : 0 ≤ J b := by
    apply MeasureTheory.integral_nonneg
    intro t
    have hlog : 0 ≤ Real.log (4 + |t|) := Real.log_nonneg (by linarith only [abs_nonneg t])
    exact mul_nonneg (mul_nonneg (by norm_num only) (by linarith only [hlog])) (norm_nonneg _)
  have hA : 0 ≤ A :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (norm_nonneg _) (tsum_nonneg fun _ ↦ norm_nonneg _)
  refine
    ⟨d * J l + d * J r + A,
      add_nonneg (add_nonneg (mul_nonneg hd (hJ l)) (mul_nonneg hd (hJ r))) hA, ?_⟩
  intro q _ hq χ hg hp hn
  have h := congrArg Complex.re (high_gaussian_square_contour_split K hq hg hp hn)
  have hq₀ : 0 ≤ Real.log q := Real.log_nonneg (Nat.one_le_cast.mpr ((by decide : 1 ≤ 2).trans hq))
  have hc := mul_le_mul_of_nonneg_left k186_square_central_gt.le hq₀
  have hl := square_left_residual_norm_le K hp hn
  have hr := square_gamma_residual_norm_le K χ
  have ht := square_arithmetic_residual_norm_le K χ
  dsimp only at h hl hr ht
  have hlog : Complex.log (q : ℂ) = (Real.log q : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg q)]
  simp only [hlog, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at h
  simp only [← hlog] at h
  rw [h]
  have hb (z : ℂ) : -‖z‖ ≤ z.re := (neg_le_neg (Complex.abs_re_le_norm z)).trans (neg_abs_le z.re)
  have hL := mul_le_mul_of_nonneg_left ((neg_le_neg hl).trans (hb _)) hd
  have hR := mul_le_mul_of_nonneg_left ((neg_le_neg hr).trans (hb _)) hd
  have hT := (Complex.re_le_norm _).trans ht
  dsimp only [d, J, A, l, r, c, B, P, s, K] at hL hR hT ⊢
  linarith only [hc, hL, hR, hT]

/-- For positive cutoff, the norm of the modulation on a vertical line
is the cutoff to twice the real part of that line. -/
private theorem square_cutoff_phase_norm (b t : ℝ) {x : ℝ} (hx : 0 < x) :
    ‖((x ^ 2 : ℝ) : ℂ) ^ ((b : ℂ) + Complex.I * t)‖ = x ^ (2 * b) := by
  have hr : ((b : ℂ) + Complex.I * t).re = b := by
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      zero_mul, mul_zero, sub_zero, add_zero]
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (pow_pos hx 2), hr, ← Real.rpow_natCast, ←
    Real.rpow_mul hx.le, Nat.cast_ofNat]

/-- At squared cutoff, the left contour is bounded by its unit-scale
absolute integral times the decay factor X to the power -9/8. -/
public theorem square_left_oscillation_norm_le (K : HighGaussianKernel) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : 0 < x) :
    let l := fun t : ℝ ↦ ((-9 / 16 : ℝ) : ℂ) + Complex.I * t
    let F := fun t : ℝ ↦ -logDeriv χ.completedLFunction (l t + 1 / 2) * K.phaseKernel (l t) ^ 2
    ‖∫ t : ℝ, F t * ((x ^ 2 : ℝ) : ℂ) ^ l t‖ ≤ x ^ (-(9 / 8 : ℝ)) * ∫ t : ℝ, ‖F t‖ := by
  intro l F
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans_eq ?_
  have he (t : ℝ) : ‖((x ^ 2 : ℝ) : ℂ) ^ l t‖ = x ^ (-(9 / 8 : ℝ)) := by
    rw [show l t = ((-9 / 16 : ℝ) : ℂ) + Complex.I * t from rfl, square_cutoff_phase_norm _ _ hx]
    congr 1
    norm_num only
  simp only [norm_mul, he, mul_comm ‖F _‖, MeasureTheory.integral_const_mul]

/-- On each line of real part at least -1, the signed kernel has an
inverse-square bound obtained from the common shifted-pole denominator. -/
public theorem phase_kernel_line_decay (K : HighGaussianKernel) {b : ℝ} (hb : -1 ≤ b) (t : ℝ) :
    ‖K.phaseKernel ((b : ℂ) + Complex.I * t)‖ ≤
      (Real.exp (5 * b) * ∑ j ∈ Finset.range (2 * K.degree + 1), ‖(K.expandedCoeff j : ℂ)‖) /
        (1 + t ^ 2) := by
  let z := (b : ℂ) + Complex.I * t
  let w := z + (K.pole : ℂ)
  have ha := high_gaussian_pole_ge_two K
  have hz : z.re = b := by
    simp only [z, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
  have hwr : w.re = b + (K.pole : ℝ) := by
    simp only [w, Complex.add_re, hz, ← Complex.ofReal_ratCast, Complex.ofReal_re]
  have hwi : w.im = t := by
    simp only [w, z, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      ← Complex.ofReal_ratCast, Complex.ofReal_im, Complex.ofReal_re, zero_mul, one_mul, zero_add,
      add_zero]
  have hden : 1 + t ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hwr, hwi]
    have h := pow_le_pow_left₀ zero_le_one (by linarith only [ha, hb] : 1 ≤ b + (K.pole : ℝ)) 2
    rw [one_pow] at h
    simpa only [pow_two] using add_le_add_left h (t * t)
  have hw : 1 ≤ ‖w‖ := by
    by_contra! h
    have ht : ‖w‖ ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ h (norm_nonneg _) (by decide)
    nlinarith only [hden, ht, sq_nonneg t]
  have hex : ‖Complex.exp (5 * z)‖ = Real.exp (5 * b) := by
    rw [Complex.norm_exp, Complex.mul_re]
    simp only [← Complex.ofReal_ofNat, Complex.ofReal_re, Complex.ofReal_im, hz, zero_mul, sub_zero]
  rw [HighGaussianKernel.phaseKernel, Finset.mul_sum, Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  change ‖(K.expandedCoeff j : ℂ) * Complex.exp (5 * z) / w ^ (K.logPower j + 1)‖ ≤ _
  rw [norm_div, norm_mul, norm_pow, hex, mul_comm ‖(K.expandedCoeff j : ℂ)‖]
  exact
    div_le_div_of_nonneg_left (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
      (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg t))
      (hden.trans
        (pow_le_pow_right₀ hw ((by decide : 2 ≤ 4).trans (high_gaussian_order_ge_four K j))))

/-- The left contour of the squared oscillatory kernel has a uniform
conductor bound times X to the power -9/8. -/
public theorem square_left_oscillation_decay (K : HighGaussianKernel) {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hp : χ.IsPrimitive) (hne : χ ≠ 1) {x : ℝ} (hx : 0 < x) :
    let l := fun t : ℝ ↦ ((-9 / 16 : ℝ) : ℂ) + Complex.I * t
    let D :=
      Real.exp (5 * (-9 / 16)) * ∑ j ∈ Finset.range (2 * K.degree + 1), ‖(K.expandedCoeff j : ℂ)‖
    ‖∫ t : ℝ,
          -logDeriv χ.completedLFunction (l t + 1 / 2) * K.phaseKernel (l t) ^ 2 *
            ((x ^ 2 : ℝ) : ℂ) ^ l t‖ ≤
      x ^ (-(9 / 8 : ℝ)) *
        ((‖Complex.log (q : ℂ)‖ + 284) * D ^ 2 *
          ∫ t : ℝ, (Real.log (4 + |t|) + 1) / (1 + t ^ 2)) := by
  intro l D
  have hD : 0 ≤ D := mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  let F := fun t : ℝ ↦ -logDeriv χ.completedLFunction (l t + 1 / 2) * K.phaseKernel (l t) ^ 2
  refine
    (square_left_oscillation_norm_le K χ hx).trans
      (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hx.le _))
  rw [← MeasureTheory.integral_const_mul]
  apply
    MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Analysis.integrable_log_add_abs_div_one_add_sq.const_mul _)
  apply Filter.Eventually.of_forall
  intro t
  have hs : l t + 1 / 2 = ((-1 / 16 : ℝ) : ℂ) + Complex.I * t := by
    simp only [l, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  have hh :
    ‖-logDeriv χ.completedLFunction (l t + 1 / 2)‖ ≤
      (‖Complex.log (q : ℂ)‖ + 284) * (Real.log (4 + |t|) + 1) := by
    have h := square_left_derivative_le hp hne t
    rw [← hs] at h
    have htri :=
      norm_add_le (-logDeriv χ.completedLFunction (l t + 1 / 2) - Complex.log (q : ℂ))
        (Complex.log (q : ℂ))
    rw [sub_add_cancel] at htri
    have hlog := Real.log_nonneg (by linarith only [abs_nonneg t] : (1 : ℝ) ≤ 4 + |t|)
    nlinarith only [htri, h, mul_nonneg (norm_nonneg (Complex.log (q : ℂ))) hlog]
  have hk : ‖K.phaseKernel (l t)‖ ≤ D / (1 + t ^ 2) :=
    phase_kernel_line_decay K (by norm_num only : (-1 : ℝ) ≤ -9 / 16) t
  have hden : 0 < 1 + t ^ 2 := add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg t)
  have hk₁ := hk.trans (div_le_self hD (le_add_of_nonneg_right (sq_nonneg t)))
  have hk₂ : ‖K.phaseKernel (l t) ^ 2‖ ≤ D ^ 2 / (1 + t ^ 2) := by
    rw [norm_pow, pow_two, pow_two]
    exact (mul_le_mul hk hk₁ (norm_nonneg _) (div_nonneg hD hden.le)).trans_eq (by ring)
  change ‖F t‖ ≤ _
  rw [show ‖F t‖ = _ from norm_mul _ _]
  exact (mul_le_mul hh hk₂ (norm_nonneg _) ((norm_nonneg _).trans hh)).trans_eq (by ring)

/-- The right gamma contour of the squared kernel can be shifted to the
imaginary axis, where the squared-cutoff modulation has unit norm. -/
public theorem square_gamma_eq_central (K : HighGaussianKernel) {q : ℕ} (χ : DirichletCharacter ℂ q)
    {x : ℝ} (hx : 1 ≤ x) :
    let r := fun t : ℝ ↦ ((9 / 16 : ℝ) : ℂ) + Complex.I * t
    let F := fun z : ℂ ↦
      logDeriv χ.gammaFactor (z + 1 / 2) * (K.phaseKernel z ^ 2 * ((x ^ 2 : ℝ) : ℂ) ^ z)
    (∫ t : ℝ, F (r t)) = ∫ t : ℝ, F (Complex.I * t) := by
  intro r F
  let s := Finset.range (2 * K.degree + 1)
  let c := fun ij : ℕ × ℕ ↦ (K.expandedCoeff ij.1 : ℂ) * (K.expandedCoeff ij.2 : ℂ)
  let W := fun ij (z : ℂ) ↦
    logDeriv χ.gammaFactor (z + 1 / 2) * ((K.squareComponent ij).function z * ((x ^ 2 : ℝ) : ℂ) ^ z)
  have hδ (ij : ℕ × ℕ) : (K.squareComponent ij).delta = 1 / 8 := by
    rw [HighGaussianKernel.squareComponent, LLS.PaperStatements.shiftedPoleKernel_delta]
    have ha := high_gaussian_pole_ge_two K
    exact min_eq_right (by linarith only [ha])
  have hpoint (z : ℂ) : F z = ∑ ij ∈ s ×ˢ s, c ij * W ij z := by
    dsimp only [F]
    rw [high_gaussian_square_components, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ij _
    dsimp only [c, W]
    ring
  have hW (b : ℝ) (hb : 0 ≤ b) (hb' : b ≤ 9 / 16) (ij : ℕ × ℕ) :
    MeasureTheory.Integrable (fun t : ℝ ↦ c ij * W ij ((b : ℂ) + Complex.I * t)) := by
    simpa only [W, mul_assoc] using
      (LLS.PaperStatements.MellinKernel.integrable_gammaFactor_power_line (K.squareComponent ij) χ
            (c := b) (x := x ^ 2) (by linarith only [hb])
            (by
              rw [hδ]; linarith only [hb'])
            (by linarith only [hb']) (pow_pos (zero_lt_one.trans_le hx) 2)).const_mul
        (c ij)
  simp_rw [hpoint]
  have h0 (ij : ℕ × ℕ) : MeasureTheory.Integrable (fun t : ℝ ↦ c ij * W ij (Complex.I * t)) := by
    simpa only [Complex.ofReal_zero, zero_add] using hW 0 le_rfl (by norm_num only) ij
  rw [MeasureTheory.integral_finsetSum _ (fun ij _ ↦ hW (9 / 16) (by norm_num only) le_rfl ij),
    MeasureTheory.integral_finsetSum _ (fun ij _ ↦ h0 ij)]
  apply Finset.sum_congr rfl
  intro ij _
  simp only [MeasureTheory.integral_const_mul]
  apply congrArg (c ij * ·)
  exact
    LLS.PaperStatements.MellinKernel.gammaIntegral_eq_central (K.squareComponent ij) χ (b := 9 / 16)
      (x := x ^ 2) (by norm_num only)
      (by
        rw [hδ]; norm_num only)
      (by norm_num only) (one_le_pow₀ hx)

/-- The right gamma integral of the squared kernel is bounded by a
constant depending only on the kernel, uniformly in the cutoff and character. -/
public theorem square_gamma_uniform (K : HighGaussianKernel) :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) {x : ℝ},
          1 ≤ x →
            let r := fun t : ℝ ↦ ((9 / 16 : ℝ) : ℂ) + Complex.I * t
            ‖∫ t : ℝ,
                  logDeriv χ.gammaFactor (r t + 1 / 2) *
                    (K.phaseKernel (r t) ^ 2 * ((x ^ 2 : ℝ) : ℂ) ^ r t)‖ ≤
              C := by
  obtain ⟨A, hA, hgamma⟩ :=
    AnalyticNumberTheory.DirichletLFunction.uniform_gammaLogDeriv_vertical (σ := 1 / 2)
      (by norm_num only) (by norm_num only)
  let D := ∑ j ∈ Finset.range (2 * K.degree + 1), ‖(K.expandedCoeff j : ℂ)‖
  let H := fun t : ℝ ↦ (Real.log (4 + |t|) + 1) / (1 + t ^ 2)
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hH (t : ℝ) : 0 ≤ H t := by
    have hlog := Real.log_nonneg (by linarith only [abs_nonneg t] : (1 : ℝ) ≤ 4 + |t|)
    exact div_nonneg (add_nonneg hlog zero_le_one) (add_nonneg zero_le_one (sq_nonneg t))
  refine
    ⟨(A * D ^ 2) * ∫ t : ℝ, H t,
      mul_nonneg (mul_nonneg hA.le (sq_nonneg D)) (MeasureTheory.integral_nonneg hH), ?_⟩
  intro q χ x hx r
  have he := square_gamma_eq_central K χ hx
  dsimp only at he
  rw [he, ← MeasureTheory.integral_const_mul]
  apply
    MeasureTheory.norm_integral_le_of_norm_le
      (Analysis.integrable_log_add_abs_div_one_add_sq.const_mul _)
  apply Filter.Eventually.of_forall
  intro t
  have hphase : ‖((x ^ 2 : ℝ) : ℂ) ^ (Complex.I * (t : ℂ))‖ = 1 := by
    have h := square_cutoff_phase_norm 0 t (zero_lt_one.trans_le hx)
    simpa only [Complex.ofReal_zero, zero_add, mul_zero, Real.rpow_zero] using h
  have hk : ‖K.phaseKernel (Complex.I * (t : ℂ))‖ ≤ D / (1 + t ^ 2) := by
    simpa only [Complex.ofReal_zero, zero_add, D, mul_zero, Real.exp_zero, one_mul] using
      phase_kernel_line_decay K (b := 0) (by norm_num only) t
  have hk₁ := hk.trans (div_le_self hD (le_add_of_nonneg_right (sq_nonneg t)))
  have hden : 0 < 1 + t ^ 2 := add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg t)
  have hk₂ : ‖K.phaseKernel (Complex.I * (t : ℂ)) ^ 2‖ ≤ D ^ 2 / (1 + t ^ 2) := by
    rw [norm_pow, pow_two, pow_two]
    exact (mul_le_mul hk hk₁ (norm_nonneg _) (div_nonneg hD hden.le)).trans_eq (by ring)
  have hg :
    ‖logDeriv χ.gammaFactor (Complex.I * (t : ℂ) + 1 / 2)‖ ≤ A * (Real.log (4 + |t|) + 1) := by
    simpa only [mul_comm (t : ℂ) Complex.I, add_comm, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat] using hgamma q χ t
  simp only [norm_mul, hphase, mul_one]
  exact (mul_le_mul hg hk₂ (norm_nonneg _) ((norm_nonneg _).trans hg)).trans_eq (by ring)

/-- The finite smoothed Mangoldt sum in the squared-kernel explicit formula. -/
public noncomputable def squareKernelArithmetic (K : HighGaussianKernel) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ioc 0 ⌊x ^ 2 * Real.exp 10⌋₊,
    ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) * χ n *
      Analysis.inverseMellin (fun z ↦ K.phaseKernel z ^ 2) 0 ((n : ℝ) / x ^ 2)

/-- The squared oscillatory kernel evaluated at the zeros with linear multiplicity. -/
public noncomputable def squareKernelZeroSum (K : HighGaussianKernel) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  ∑' γ : ℂ,
    (MeromorphicOn.divisor χ.completedLFunction Set.univ γ : ℂ) *
      K.phaseKernel (Complex.I * (γ.im : ℂ)) ^ 2 *
      ((x : ℂ) ^ (Complex.I * (γ.im : ℂ))) ^ 2

/-- At cutoffs at least the conductor logarithm, the square-kernel arithmetic
and zero sums cancel up to a constant depending only on the kernel. -/
public theorem square_kernel_uniform_error (K : HighGaussianKernel) :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ {q : ℕ} [NeZero q],
          2 ≤ q →
            ∀ {χ : DirichletCharacter ℂ q},
              AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis →
                χ.IsPrimitive →
                χ ≠ 1 →
                ∀ {x : ℝ},
                  1 ≤ x →
                    ‖Complex.log (q : ℂ)‖ ≤ x →
                    ‖squareKernelZeroSum K χ x + squareKernelArithmetic K χ x‖ ≤ C := by
  obtain ⟨G, hG, hg⟩ := square_gamma_uniform K
  let D :=
    Real.exp (5 * (-9 / 16)) * ∑ j ∈ Finset.range (2 * K.degree + 1), ‖(K.expandedCoeff j : ℂ)‖
  let J := ∫ t : ℝ, (Real.log (4 + |t|) + 1) / (1 + t ^ 2)
  let d := ((1 / (2 * Real.pi) : ℝ) : ℂ)
  have hJ : 0 ≤ J := by
    apply MeasureTheory.integral_nonneg
    intro t
    have hl := Real.log_nonneg (by linarith only [abs_nonneg t] : (1 : ℝ) ≤ 4 + |t|)
    exact div_nonneg (add_nonneg hl zero_le_one) (add_nonneg zero_le_one (sq_nonneg t))
  refine
    ⟨‖d‖ * (285 * D ^ 2 * J + G),
      mul_nonneg (norm_nonneg _)
        (add_nonneg (mul_nonneg (mul_nonneg (by norm_num only) (sq_nonneg _)) hJ) hG),
      ?_⟩
  intro q _ hq χ hGRH hp hn x hx hxq
  have he := high_gaussian_square_contours_inverse K hq hGRH hp hn hx
  let l := fun t : ℝ ↦ ((-9 / 16 : ℝ) : ℂ) + Complex.I * t
  let r := fun t : ℝ ↦ ((9 / 16 : ℝ) : ℂ) + Complex.I * t
  let W := fun z : ℂ ↦ K.phaseKernel z ^ 2 * ((x ^ 2 : ℝ) : ℂ) ^ z
  let L := ∫ t : ℝ, -logDeriv χ.completedLFunction (l t + 1 / 2) * W (l t)
  let R := ∫ t : ℝ, logDeriv χ.gammaFactor (r t + 1 / 2) * W (r t)
  change squareKernelZeroSum K χ x = d * L + d * R - squareKernelArithmetic K χ x at he
  have hL : ‖L‖ ≤ x ^ (-(9 / 8 : ℝ)) * ((‖Complex.log (q : ℂ)‖ + 284) * D ^ 2 * J) := by
    simpa only [L, W, mul_assoc] using
      square_left_oscillation_decay K hp hn (zero_lt_one.trans_le hx)
  have hR : ‖R‖ ≤ G := hg χ hx
  have hpow : x ^ (-(9 / 8 : ℝ)) * x ≤ 1 := by
    calc
      _ = x ^ (-(9 / 8 : ℝ) + 1) := by rw [Real.rpow_add (zero_lt_one.trans_le hx), Real.rpow_one]
      _ ≤ _ := Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num only)
  have hstep : ‖L‖ ≤ 285 * D ^ 2 * J := by
    have hqx : ‖Complex.log (q : ℂ)‖ + 284 ≤ 285 * x := by linarith only [hx, hxq]
    have hh :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hqx (sq_nonneg D)) hJ)
        (Real.rpow_nonneg (zero_le_one.trans hx) (-(9 / 8 : ℝ)))
    have hh' :=
      mul_le_mul_of_nonneg_right hpow
        (mul_nonneg (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 285) (sq_nonneg D)) hJ)
    nlinarith only [hL, hh, hh']
  rw [he, sub_add_cancel, ← mul_add, norm_mul]
  exact mul_le_mul_of_nonneg_left ((norm_add_le L R).trans (add_le_add hstep hR)) (norm_nonneg _)

/-- The K186 phase surplus dominates the finite squared-kernel Mangoldt
sum plus the squared-mass conductor term, up to a uniform additive error. -/
public theorem k186_phase_credit_of_arithmetic :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ {q : ℕ} [NeZero q],
          2 ≤ q →
            ∀ {χ : DirichletCharacter ℂ q},
              AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis →
                χ.IsPrimitive →
                  χ ≠ 1 →
                    ∀ {x : ℝ},
                      1 ≤ x →
                        ‖Complex.log (q : ℂ)‖ ≤ x →
                          let K := HighGaussianKernel.k186
                          ((11 / 100) * Real.log q + (squareKernelArithmetic K χ x).re - C) /
                              (104 / 25) ≤
                            ∑' ρ : ℂ, (‖K.zeroTerm χ x ρ‖ + (K.zeroTerm χ x ρ).re) := by
  obtain ⟨C₁, hC₁, hmass⟩ := k186_square_mass_lower
  obtain ⟨C₂, hC₂, hosc⟩ := square_kernel_uniform_error .k186
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, ?_⟩
  intro q _ hq χ hg hp hn x hx hxq K
  have hx₀ := zero_lt_one.trans_le hx
  let z := fun ρ : ℂ ↦ Complex.I * (ρ.im : ℂ)
  let m := fun ρ : ℂ ↦ (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ)
  let f := fun ρ ↦ (m ρ : ℂ) * K.massExtension (z ρ) ^ 2
  let g := fun ρ ↦ (m ρ : ℂ) * K.phaseKernel (z ρ) ^ 2 * ((x : ℂ) ^ z ρ) ^ 2
  have hm (ρ : ℂ) : 0 ≤ m ρ := by
    have ha : AnalyticOnNhd ℂ χ.completedLFunction Set.univ := fun w _ ↦
      (DirichletCharacter.differentiable_completedLFunction hn).analyticAt w
    dsimp only [m]
    exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg ha ρ
  have hline (ρ : ℂ) : K.massExtension (z ρ) = (‖K.phaseKernel (z ρ)‖ : ℂ) :=
    high_gaussian_mass_extension_line K ρ.im
  have hf (ρ : ℂ) : f ρ = ((m ρ * ‖K.phaseKernel (z ρ)‖ ^ 2 : ℝ) : ℂ) := by
    simp only [f, hline, Complex.ofReal_mul, Complex.ofReal_pow]
  have hfn (ρ : ℂ) : ‖f ρ‖ ≤ (26 / 25) * ‖K.zeroTerm χ x ρ‖ := by
    rw [hf, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hm ρ) (sq_nonneg _)),
      high_gaussian_zero_term_norm K hn hx₀]
    have he : (K.massExtension (z ρ)).re = ‖K.phaseKernel (z ρ)‖ := congrArg Complex.re (hline ρ)
    rw [show Complex.I * (ρ.im : ℂ) = z ρ from rfl, he, pow_two]
    have hb :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (k186_phase_kernel_le ρ.im) (norm_nonneg (K.phaseKernel (z ρ))))
        (hm ρ)
    exact hb.trans_eq (by ring)
  have hs := (high_gaussian_zero_summable K hq hg hp hn hx₀).norm.mul_left (26 / 25)
  have hfs : Summable (fun ρ ↦ ‖f ρ‖) := hs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hfn
  have hgn (ρ : ℂ) : ‖g ρ‖ = ‖f ρ‖ := by
    have hz : ‖(x : ℂ) ^ z ρ‖ = 1 := by
      simpa only [Complex.ofReal_zero, zero_add, mul_zero, Real.rpow_zero] using
        (show ‖(x : ℂ) ^ ((0 : ℝ) + Complex.I * (ρ.im : ℂ))‖ = 1
          by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hx₀]
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
            Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero, Real.rpow_zero])
    simp only [g, hf, norm_mul, norm_pow, hz, one_pow, mul_one, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have hgs : Summable g := Summable.of_norm (hfs.congr (fun ρ ↦ (hgn ρ).symm))
  have hfr : Summable (fun ρ ↦ (f ρ).re) := Complex.reCLM.summable (Summable.of_norm hfs)
  have hgr : Summable (fun ρ ↦ (g ρ).re) := Complex.reCLM.summable hgs
  have he := k186_square_credit hq hg hp hn hx₀
  have ht :
    (∑' ρ : ℂ, ((f ρ).re - (g ρ).re) / (104 / 25)) ≤
      ∑' ρ : ℂ, (‖K.zeroTerm χ x ρ‖ + (K.zeroTerm χ x ρ).re) := by
    refine (le_of_eq (tsum_congr fun ρ ↦ ?_)).trans he
    have hreal : (K.massExtension (z ρ)).re = ‖K.phaseKernel (z ρ)‖ := congrArg Complex.re (hline ρ)
    have hgre : (g ρ).re = m ρ * (K.phaseKernel (z ρ) ^ 2 * ((x : ℂ) ^ z ρ) ^ 2).re := by
      rw [show g ρ = (m ρ : ℂ) * (K.phaseKernel (z ρ) ^ 2 * ((x : ℂ) ^ z ρ) ^ 2) from
          mul_assoc _ _ _]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    change
      _ =
        m ρ *
            ((K.massExtension (z ρ)).re ^ 2 - (K.phaseKernel (z ρ) ^ 2 * ((x : ℂ) ^ z ρ) ^ 2).re) /
          (104 / 25)
    rw [hf, Complex.ofReal_re, hgre, hreal]
    ring
  rw [tsum_div_const, hfr.tsum_sub hgr, ← Complex.re_tsum (Summable.of_norm hfs), ←
    Complex.re_tsum hgs] at ht
  have h₁ := hmass hq hg hp hn
  have h₂ := (Complex.re_le_norm _).trans (hosc hq hg hp hn hx hxq)
  simp only [squareKernelZeroSum, Complex.add_re] at h₂
  apply le_trans _ ht
  apply (div_le_div_iff_of_pos_right (by norm_num only : (0 : ℝ) < 104 / 25)).mpr
  dsimp only [f, g, m, z, K]
  simp only [Complex.ofReal_intCast]
  linarith only [h₁, h₂]

/-- Under RH, the modulus-one squared-kernel sum has main term linear in
the original cutoff. The signed shifted-pole expansion gives a uniform error. -/
public theorem square_principal_main (K : HighGaussianKernel) (hRH : RiemannHypothesis) :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ {x : ℝ},
          1 ≤ x →
            ‖squareKernelArithmetic K (1 : DirichletCharacter ℂ 1) x -
                  K.phaseKernel (1 / 2) ^ 2 * (x : ℂ)‖ ≤
              C := by
  classical
  let s := Finset.range (2 * K.degree + 1)
  let k := fun ij : ℕ × ℕ ↦ K.logPower ij.1 + K.logPower ij.2 + 1
  let c := fun ij : ℕ × ℕ ↦ (K.expandedCoeff ij.1 : ℂ) * (K.expandedCoeff ij.2 : ℂ)
  let B := K.squareComponent
  let χ := (1 : DirichletCharacter ℂ 1)
  choose A hA hbound using fun ij : ℕ × ℕ ↦
    LLS.PaperStatements.MellinKernel.exists_norm_level_one_summand_sub_main_le (B ij) hRH
  refine
    ⟨∑ ij ∈ s ×ˢ s, ‖c ij‖ * A ij,
      Finset.sum_nonneg fun ij _ ↦ mul_nonneg (norm_nonneg _) (hA ij).le, ?_⟩
  intro x hx
  have hx₀ : 0 < x ^ 2 := pow_pos (zero_lt_one.trans_le hx) 2
  have hsum :=
    LLS.PaperStatements.shiftedPole_summand_tsum (s ×ˢ s) k c (fun _ ↦ Nat.le_add_left 1 _)
      (high_gaussian_pole_gt K) (b := 10) hx₀ χ
  change (∑' n : ℕ, ∑ ij ∈ s ×ˢ s, c ij * (B ij).summand χ (x ^ 2) n) = _ at hsum
  rw [LLS.PaperStatements.MellinKernel.tsum_kernel_finset_sum _ B c χ hx₀] at hsum
  have he :
    squareKernelArithmetic K χ x = ∑ ij ∈ s ×ˢ s, c ij * ∑' n : ℕ, (B ij).summand χ (x ^ 2) n := by
    rw [hsum, squareKernelArithmetic]
    apply Finset.sum_congr rfl
    intro n hn
    obtain ⟨hn₀, hn₁⟩ := Finset.mem_Ioc.mp hn
    have htop := (Nat.le_floor_iff (mul_nonneg hx₀.le (Real.exp_pos 10).le)).mp hn₁
    have hu := div_pos (Nat.cast_pos.mpr hn₀) hx₀
    have hu₁ : (n : ℝ) / x ^ 2 ≤ Real.exp 10 :=
      (div_le_iff₀ hx₀).mpr (by simpa only [mul_comm] using htop)
    rw [high_gaussian_square_inverse_eq K hu hu₁]
    ring
  change ‖squareKernelArithmetic K χ x - K.phaseKernel (1 / 2) ^ 2 * (x : ℂ)‖ ≤ _
  rw [he, high_gaussian_square_components, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ij _ ↦ ?_)
  change ‖c ij * _ - c ij * (B ij).function (1 / 2) * (x : ℂ)‖ ≤ _
  rw [mul_assoc (c ij) ((B ij).function (1 / 2)) (x : ℂ), ← mul_sub, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa only [Real.sqrt_sq (zero_le_one.trans hx)] using hbound ij (x := x ^ 2) (one_le_pow₀ hx)

/-- The rational part of the K186 kernel at one half, with the common
exponential kept out of the coefficient computation. -/
private def k186HalfRat : ℚ :=
  let K := HighGaussianKernel.k186
  let v := coefficientTicks K
  K.normalization *
      (∑ j ∈ Finset.range (K.degree + 1),
          ((v[j]?.getD 0 : ℤ) : ℚ) / (v.sum : ℚ) * (-9 / 13 : ℚ) ^ j) ^
        2 /
    (13 / 4) ^ 4

/-- The real squared-kernel principal coefficient is strictly above 119/1000. -/
public theorem k186_square_principal_coeff_gt_119 :
    (119 / 1000 : ℝ) < (HighGaussianKernel.k186.phaseKernel (1 / 2) ^ 2).re := by
  let K := HighGaussianKernel.k186
  let w : ℂ := (13 / 4 : ℚ)
  have hw : w ≠ 0 := by norm_num only [w, Rat.cast_div, Rat.cast_ofNat]
  have hshift : (1 / 2 : ℂ) + (K.pole : ℂ) = w := by
    norm_num only [K, w, HighGaussianKernel.pole, Rat.cast_div, Rat.cast_ofNat]
  have hcoord : (w - 2 * (K.pole : ℂ)) / w = ((-9 / 13 : ℚ) : ℂ) := by
    norm_num only [K, w, HighGaussianKernel.pole, Rat.cast_neg, Rat.cast_div, Rat.cast_ofNat]
  have hfactor := high_gaussian_circle_factor K hw
  rw [hcoord] at hfactor
  have hpow : 2 * K.degree + 4 = (K.degree + 2) * 2 := by ring
  have hex : Complex.exp (5 * (1 / 2) : ℂ) = (Real.exp (5 / 2) : ℂ) := by
    rw [Complex.ofReal_exp]
    norm_num only [Complex.ofReal_div, Complex.ofReal_ofNat]
  have he : K.phaseKernel (1 / 2) = (Real.exp (5 / 2) : ℂ) * (k186HalfRat : ℂ) := by
    rw [HighGaussianKernel.phaseKernel, high_gaussian_kernel_sum K (hshift ▸ hw), hshift, hpow,
      pow_mul, mul_div_assoc, ← div_pow, hfactor, hex]
    simp only [HighGaussianKernel.circlePoly, k186HalfRat, K, w, Rat.cast_div, Rat.cast_ofNat,
      Rat.cast_pow, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, div_pow, ← pow_mul]
    ring
  change _ < (K.phaseKernel (1 / 2) ^ 2).re
  rw [he, ← Complex.ofReal_ratCast, ← Complex.ofReal_mul, ← Complex.ofReal_pow, Complex.ofReal_re,
    mul_pow, pow_two (Real.exp _), ← Real.exp_add]
  have hrat : (2839 / 100000 : ℝ) ≤ k186HalfRat := by
    have h : (2839 / 100000 : ℚ) ≤ k186HalfRat := by decide +kernel
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr h
  have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 5 by norm_num only) 15
  have hexp : (148 : ℝ) ≤ Real.exp 5 := by
    refine le_trans ?_ hsum
    norm_num only [Finset.sum_range_succ, Finset.sum_range_zero]
  have h : (148 : ℝ) * (2839 / 100000) ^ 2 ≤ Real.exp 5 * (k186HalfRat : ℝ) ^ 2 :=
    mul_le_mul hexp (pow_le_pow_left₀ (by norm_num only) hrat 2) (by norm_num only)
      (Real.exp_pos _).le
  have he₅ : (5 / 2 : ℝ) + 5 / 2 = 5 := by norm_num only
  rw [he₅]
  exact (by norm_num only : (119 / 1000 : ℝ) < 148 * (2839 / 100000) ^ 2).trans_le h

/-- The real squared-kernel principal coefficient is strictly above 11/100. -/
public theorem k186_square_principal_coeff_gt :
    (11 / 100 : ℝ) < (HighGaussianKernel.k186.phaseKernel (1 / 2) ^ 2).re := by
  exact (by norm_num only : (11 / 100 : ℝ) < 119 / 1000).trans k186_square_principal_coeff_gt_119

/-- The real principal sum is bounded below by the exact K186 squared-kernel coefficient
times the cutoff, minus a constant independent of that cutoff. -/
public theorem k186_square_principal_exact_lower (hRH : RiemannHypothesis) :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ {X : ℝ},
          1 ≤ X →
            (HighGaussianKernel.k186.phaseKernel (1 / 2) ^ 2).re * X - C ≤
              (squareKernelArithmetic .k186 (1 : DirichletCharacter ℂ 1) X).re := by
  obtain ⟨C, hC, h⟩ := square_principal_main .k186 hRH
  refine ⟨C, hC, ?_⟩
  intro X hX
  have h₁ := h hX
  have hb (z : ℂ) : -‖z‖ ≤ z.re := (neg_le_neg (Complex.abs_re_le_norm z)).trans (neg_abs_le _)
  have h₂ := (neg_le_neg h₁).trans (hb _)
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero] at h₂
  linarith only [h₂]

/-- The K186 principal sum has real part at least 11 X / 100 minus a
constant uniform in the original cutoff X. -/
public theorem k186_square_principal_lower (hRH : RiemannHypothesis) :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ {X : ℝ},
          1 ≤ X →
            (11 / 100) * X - C ≤
              (squareKernelArithmetic .k186 (1 : DirichletCharacter ℂ 1) X).re := by
  obtain ⟨C, hC, h⟩ := k186_square_principal_exact_lower hRH
  refine ⟨C, hC, fun hX ↦ ?_⟩
  have hc := mul_le_mul_of_nonneg_right k186_square_principal_coeff_gt.le (zero_le_one.trans hX)
  exact (sub_le_sub_right hc C).trans (h hX)

/-- Reciprocal square roots telescope against twice the adjacent square-root
increments, including the first positive integer. -/
private theorem sum_inv_sqrt_prefix (N : ℕ) :
    (∑ m ∈ Finset.Ioc 0 N, 1 / Real.sqrt (m : ℝ)) ≤ 2 * Real.sqrt N := by
  induction N with
  | zero =>
    simp only [Finset.Ioc_self, Finset.sum_empty, Nat.cast_zero, Real.sqrt_zero, mul_zero, le_refl]
  | succ n ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le n)]
    have h₁ := Real.sq_sqrt (Nat.cast_nonneg (n + 1))
    have h₂ := Real.sq_sqrt (Nat.cast_nonneg n)
    have hp : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n))
    have hle := Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.le_succ n))
    have he :
      1 / Real.sqrt ((n + 1 : ℕ) : ℝ) ≤ 2 * (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt n) := by
      apply (div_le_iff₀ hp).mpr
      have ht := mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hle)
      simp only [Nat.cast_succ] at h₁ ht ⊢
      nlinarith only [h₁, h₂, ht]
    linarith only [ih, he]

/-- The full Mangoldt prefix through the original cutoff has sublinear
size for the squared K186 profile, uniformly for every character. -/
public theorem k186_square_prefix_norm_le {q : ℕ} (χ : DirichletCharacter ℂ q) {X : ℝ}
    (hX : 1 ≤ X) :
    let K := HighGaussianKernel.k186
    ‖∑ m ∈ Finset.Ioc 0 ⌊X⌋₊,
          ((ArithmeticFunction.vonMangoldt m / Real.sqrt m : ℝ) : ℂ) * χ m *
            Analysis.inverseMellin (fun z ↦ K.phaseKernel z ^ 2) 0 ((m : ℝ) / X ^ 2)‖ ≤
      (39 / 100) * Real.sqrt X * Real.log X := by
  intro K
  have hX₀ := zero_lt_one.trans_le hX
  have hlog := Real.log_nonneg hX
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ m ∈ Finset.Ioc 0 ⌊X⌋₊, ((39 / 200) * Real.log X) * (1 / Real.sqrt m) := by
      apply Finset.sum_le_sum
      intro m hm
      obtain ⟨hm₀, hmX⟩ := Finset.mem_Ioc.mp hm
      have hmX := (Nat.le_floor_iff hX₀.le).mp hmX
      have hm₀ : 0 < (m : ℝ) := Nat.cast_pos.mpr hm₀
      have hΛ := ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log hm₀ hmX)
      have hs := Real.sqrt_nonneg (m : ℝ)
      have hw := k186_square_inverse_le (div_pos hm₀ (pow_pos hX₀ 2))
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hs)]
      have hχ :=
        mul_le_mul (div_le_div_of_nonneg_right hΛ hs) (χ.norm_le_one (m : ZMod q))
          (norm_nonneg (χ m)) (div_nonneg hlog hs)
      rw [mul_one] at hχ
      exact (mul_le_mul hχ hw (norm_nonneg _) (div_nonneg hlog hs)).trans_eq (by ring)
    _ ≤ ((39 / 200) * Real.log X) * (2 * Real.sqrt (⌊X⌋₊ : ℕ)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_inv_sqrt_prefix _) (mul_nonneg (by norm_num only) hlog)
    _ ≤ _ := by
      have hh := Real.sqrt_le_sqrt (Nat.floor_le hX₀.le)
      nlinarith only [mul_le_mul_of_nonneg_right hh hlog]

/-- The pointwise relaxation allowing aggregate value -1 beyond X has a
test sum with a negative linear term in X. This quantifies the loss when
only the prefix and the pointwise interval for character sums are used. -/
public theorem k186_square_relaxed_sum_upper (hRH : RiemannHypothesis) :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ {X : ℝ},
          1 ≤ X →
            let K := HighGaussianKernel.k186
            let F := fun m : ℕ ↦
              ((ArithmeticFunction.vonMangoldt m / Real.sqrt m : ℝ) : ℂ) *
                Analysis.inverseMellin (fun z ↦ K.phaseKernel z ^ 2) 0 ((m : ℝ) / X ^ 2)
            (∑ m ∈ Finset.Ioc 0 ⌊X ^ 2 * Real.exp 10⌋₊,
                  (if m ≤ ⌊X⌋₊ then (3 : ℂ) else -1) * F m).re ≤
              (39 / 25) * Real.sqrt X * Real.log X - (11 / 100) * X + C := by
  obtain ⟨C, hC, hb⟩ := k186_square_principal_lower hRH
  refine ⟨C, hC, ?_⟩
  intro X hX K F
  let s := Finset.Ioc 0 ⌊X ^ 2 * Real.exp 10⌋₊
  have hX₀ := zero_lt_one.trans_le hX
  have hle : X ≤ X ^ 2 * Real.exp 10 := by
    have h := Real.add_one_le_exp 10
    have he : 1 ≤ Real.exp 10 := by linarith only [h]
    exact
      (by nlinarith only [mul_le_mul_of_nonneg_right hX hX₀.le] : X ≤ X ^ 2).trans
        (le_mul_of_one_le_right (sq_nonneg X) he)
  have hs : s.filter (fun m ↦ m ≤ ⌊X⌋₊) = Finset.Ioc 0 ⌊X⌋₊ := by
    ext m
    simp only [s, Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans (Nat.floor_mono hle)⟩, h.2⟩⟩
  have hsplit :
    (∑ m ∈ s, (if m ≤ ⌊X⌋₊ then (3 : ℂ) else -1) * F m) =
      4 * (∑ m ∈ Finset.Ioc 0 ⌊X⌋₊, F m) - ∑ m ∈ s, F m := by
    rw [← hs, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m _
    by_cases hm : m ≤ ⌊X⌋₊
    · rw [ite_eq_left hm, ite_eq_left hm]
      ring
    · rw [ite_eq_right hm, ite_eq_right hm]
      ring
  have hF : (∑ m ∈ s, F m) = squareKernelArithmetic K (1 : DirichletCharacter ℂ 1) X := by
    unfold squareKernelArithmetic
    simp only [F, s, MulChar.one_apply (isUnit_of_subsingleton (_ : ZMod 1)), mul_one]
  have hprefix := k186_square_prefix_norm_le (1 : DirichletCharacter ℂ 1) hX
  dsimp only at hprefix
  simp only [MulChar.one_apply (isUnit_of_subsingleton (_ : ZMod 1)), mul_one] at hprefix
  have hprefix' := (Complex.re_le_norm _).trans hprefix
  change (∑ m ∈ s, _ * F m).re ≤ _
  rw [hsplit, hF]
  simp only [Complex.sub_re, Complex.mul_re, ← Complex.ofReal_ofNat, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  dsimp only [K, F]
  linarith only [hprefix', hb hX]

end PseudoPrime.PrimeTestBounds.MillerRabin
