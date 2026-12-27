/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.RealLog
public import PseudoPrime.Analysis.ExplicitLogSqrtAbsorption
public import PseudoPrime.LLS.PaperStatements.ReciprocalGapEvenGamma
public import PseudoPrime.LLS.PaperStatements.GammaSignedPrefixCharacterBounds
public import PseudoPrime.LLS.RetainedEvenReciprocalError
public import PseudoPrime.AnalyticNumberTheory.DirichletL.EvenLogWeightedUpper
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import PseudoPrime.LLS.PaperStatements.ReciprocalGapFullEndpoint
public import PseudoPrime.LLS.ParameterizedReciprocalWeightedBounds
public import PseudoPrime.LLS.RiemannWeightedErrorBounds

/-! # Polynomial criterion for the parity-refined full endpoint -/

@[expose] public section

namespace PseudoPrime.LLS.PaperStatements

/-- Direct scalar gap obtained by bounding the even reciprocal error at `y^2`
and inserting that bound into the exact logarithmic upper estimate. The first
term is the Riemann lower expression after the certified logarithmic main-error
bound is subtracted; the second term is the reciprocal contribution to the
exact logarithmic upper bound. -/
noncomputable def fullEndpointEvenExactComparisonGap (L P y z : ℝ) : ℝ :=
  y ^ 2 *
    ((1 - 1 / y) ^ 2 *
        (y ^ 2 - y / 20 - (1839 / 500 : ℝ) * z - 21 / 20 -
          ((L - P) * z + 103 / 250 - (23 / 40) * z - 2 * z ^ 2)) -
      (2 * y + 2 + 2 * z) *
        ((1 / 2 : ℝ) * (1 - 1 / y ^ 2) * (L - P) - 1961 / 2000 + (2 * z + 103 / 80) / y ^ 2 -
          (2 * z - 31551 / 20000)))

/-- Denominator of the two-step endpoint correction. For `y ≥ 8` it is
positive, so division by it preserves the sign of the direct comparison gap. -/
noncomputable def fullEndpointEvenGapDenominator (y : ℝ) : ℝ :=
  (y - 1) * ((y + 1) ^ 2 + 2 * y * Real.log y)

/-- Polynomial numerator of the diagonal direct gap after collecting powers of
the radius and its logarithm. -/
noncomputable def fullEndpointEvenGapCorrectionNumerator (y : ℝ) : ℝ :=
  36620000 * y ^ 3 * Real.log y - 56749471 * y ^ 3 + 109860000 * y ^ 2 * (Real.log y) ^ 2 +
          73100099 * y ^ 2 * Real.log y +
          10777809 * y ^ 2 -
        73240000 * y * (Real.log y) ^ 2 -
        1528140 * y * Real.log y +
      2824690 * y -
    36620000 * (Real.log y) ^ 2 -
    177204180 * Real.log y -
    94877470

/-- Function form of the collected diagonal-gap numerator. Expressing sums,
products, and powers at the function level lets the derivative calculation use
the explicit sum and product rules below. -/
noncomputable def fullEndpointEvenGapCorrectionNumeratorFunction : ℝ → ℝ :=
  (fun x : ℝ => 36620000 * x ^ 3) * (fun x => Real.log x) - (fun x => 56749471 * x ^ 3) +
          (fun x => 109860000 * x ^ 2) * (fun x => (Real.log x) ^ 2) +
          (fun x => 73100099 * x ^ 2) * (fun x => Real.log x) +
          (fun x => 10777809 * x ^ 2) -
        (fun x => 73240000 * x) * (fun x => (Real.log x) ^ 2) -
        (fun x => 1528140 * x) * (fun x => Real.log x) +
      (fun x => 2824690 * x) -
    (fun x => 36620000 * (Real.log x) ^ 2) -
    (fun x => 177204180 * Real.log x) -
    (fun _ => (94877470 : ℝ))

/-- Derivative of the diagonal-gap numerator, collected by powers of the
radius and its logarithm. The proof expands the function-level operations and
then normalizes the resulting rational expression. -/
theorem deriv_fullEndpointEvenGapCorrectionNumerator {y : ℝ} (hy : 8 ≤ y) :
    deriv (fun x : ℝ => fullEndpointEvenGapCorrectionNumerator x) y =
      y ^ 2 * (109860000 * Real.log y - 133628413) +
              y * (219720000 * (Real.log y) ^ 2 + 365920198 * Real.log y + 94655717) -
            73240000 * (Real.log y) ^ 2 -
            148008140 * Real.log y +
          1296550 -
        (73240000 * Real.log y + 177204180) / y := by
  have hyne : y ≠ 0 := ne_of_gt (by linarith only [hy])
  have hpow3 : deriv (fun x : ℝ => x ^ 3) y = 3 * y ^ 2 := by
    change deriv ((fun x : ℝ => x) ^ 3) y = _
    rw [deriv_pow (by fun_prop) 3]
    simp only [deriv_id'']
    norm_num only [Nat.reduceSub, pow_one, mul_one]
  have hpow2 : deriv (fun x : ℝ => x ^ 2) y = 2 * y := by
    change deriv ((fun x : ℝ => x) ^ 2) y = _
    rw [deriv_pow (by fun_prop) 2]
    simp only [deriv_id'']
    norm_num only [Nat.reduceSub, pow_one, mul_one]
  have hlog2 : deriv (fun x : ℝ => (Real.log x) ^ 2) y = 2 * Real.log y / y := by
    change deriv ((fun x : ℝ => Real.log x) ^ 2) y = _
    rw [deriv_pow (Real.differentiableAt_log hyne) 2, Real.deriv_log]
    norm_num only [Nat.reduceSub, pow_one, mul_one]
    rw [div_eq_mul_inv]
  have hfunction :
    (fun x : ℝ => fullEndpointEvenGapCorrectionNumerator x) =
      fullEndpointEvenGapCorrectionNumeratorFunction := by
    funext x
    rfl
  rw [hfunction]
  unfold fullEndpointEvenGapCorrectionNumeratorFunction
  simp (discharger := fun_prop (disch := exact hyne)) only [deriv_add, deriv_sub, deriv_const_mul,
    deriv_mul, Real.deriv_log]
  rw [hpow3, hpow2, hlog2]
  simp only [deriv_const_mul_id, deriv_const]
  have hi := mul_inv_cancel₀ hyne
  simp only [div_eq_mul_inv]
  generalize y⁻¹ = vInv at hi ⊢
  clear * - hi
  grind only

/-- Normalized endpoint gap at the diagonal level `L = y`. This correction
measures how far the direct gap permits lowering the logarithmic cutoff. -/
noncomputable def fullEndpointEvenGapCorrection (y : ℝ) : ℝ :=
  fullEndpointEvenGapCorrectionNumerator y / (18310000 * fullEndpointEvenGapDenominator y)

/-- The quadratic coefficient in the derivative numerator of the normalized
endpoint correction. -/
noncomputable def fullEndpointEvenCorrectionQ2 (y : ℝ) : ℝ :=
  12 * y ^ 4 - (119089 / 5000 : ℝ) * y ^ 3 + (4339 / 125 : ℝ) * y ^ 2 - (3339 / 250 : ℝ) * y

/-- The linear coefficient in the derivative numerator of the normalized
endpoint correction. -/
noncomputable def fullEndpointEvenCorrectionQ1 (y : ℝ) : ℝ :=
  (38089 / 10000 : ℝ) * y ^ 5 + (21411 / 2500 : ℝ) * y ^ 4 + (16393 / 10000 : ℝ) * y ^ 3 +
        (100491 / 5000 : ℝ) * y ^ 2 -
      (3979 / 500 : ℝ) * y +
    4

/-- The constant coefficient in the derivative numerator of the normalized
endpoint correction. -/
noncomputable def fullEndpointEvenCorrectionQ0 (y : ℝ) : ℝ :=
  (85031 / 10000 : ℝ) * y ^ 5 + (4231 / 10000 : ℝ) * y ^ 4 + (92153 / 10000 : ℝ) * y ^ 3 +
        (62713 / 10000 : ℝ) * y ^ 2 -
      (2969 / 500 : ℝ) * y +
    4839 / 500

/-- Numerator in the derivative formula for the normalized endpoint correction,
with the logarithmic variable kept explicit. -/
noncomputable def fullEndpointEvenCorrectionDerivativeNumerator (y z : ℝ) : ℝ :=
  (2 * y ^ 5 + 4 * y * (y - 1) ^ 2 * z) * (y - z ^ 2) + fullEndpointEvenCorrectionQ2 y * z ^ 2 +
    fullEndpointEvenCorrectionQ1 y * z +
    fullEndpointEvenCorrectionQ0 y

/-- The three derivative coefficient polynomials are positive for all radii
from two onward. -/
theorem fullEndpointEvenCorrectionQ2_pos {y : ℝ} (hy : 2 ≤ y) :
    0 < fullEndpointEvenCorrectionQ2 y := by
  have hypos : 0 < y := by linarith only [hy]
  have hA : 0 < 12 * y - (119089 / 5000 : ℝ) := by nlinarith only [hy]
  have hB : 0 < (4339 / 125 : ℝ) * y - 3339 / 250 := by nlinarith only [hy]
  have hfactor :
    fullEndpointEvenCorrectionQ2 y =
      y * (y ^ 2 * (12 * y - 119089 / 5000) + (4339 / 125 * y - 3339 / 250)) := by
    unfold fullEndpointEvenCorrectionQ2
    ring
  rw [hfactor]
  exact mul_pos hypos (add_pos (mul_pos (sq_pos_of_pos hypos) hA) hB)

/-- The second derivative coefficient polynomial is positive from radius two. -/
theorem fullEndpointEvenCorrectionQ1_pos {y : ℝ} (hy : 2 ≤ y) :
    0 < fullEndpointEvenCorrectionQ1 y := by
  have hypos : 0 < y := by linarith only [hy]
  have hySq : 4 ≤ y ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hy (le_of_lt hypos)
    nlinarith only [hy, hmul]
  have hyFourth : 16 ≤ y ^ 4 := by
    have hmul := mul_le_mul_of_nonneg_left hySq (sq_nonneg y)
    nlinarith only [hySq, hmul]
  have hdominant : 0 < (38089 / 10000 : ℝ) * y ^ 4 - 3979 / 500 := by nlinarith only [hyFourth]
  have hterm3 : 0 < (21411 / 2500 : ℝ) * y ^ 3 := mul_pos (by norm_num only) (pow_pos hypos 3)
  have hterm2 : 0 < (16393 / 10000 : ℝ) * y ^ 2 := mul_pos (by norm_num only) (pow_pos hypos 2)
  have hterm1 : 0 < (100491 / 5000 : ℝ) * y := mul_pos (by norm_num only) hypos
  have hinner :
    0 <
      (38089 / 10000 : ℝ) * y ^ 4 - 3979 / 500 + (21411 / 2500 : ℝ) * y ^ 3 +
        (16393 / 10000 : ℝ) * y ^ 2 +
        (100491 / 5000 : ℝ) * y := by
    exact add_pos (add_pos (add_pos hdominant hterm3) hterm2) hterm1
  have hfactor :
    fullEndpointEvenCorrectionQ1 y =
      y *
          ((38089 / 10000 : ℝ) * y ^ 4 - 3979 / 500 + (21411 / 2500 : ℝ) * y ^ 3 +
            (16393 / 10000 : ℝ) * y ^ 2 +
            (100491 / 5000 : ℝ) * y) +
        4 := by
    unfold fullEndpointEvenCorrectionQ1
    ring
  rw [hfactor]
  exact add_pos (mul_pos hypos hinner) (by norm_num only)

/-- The constant derivative coefficient polynomial is positive from radius two. -/
theorem fullEndpointEvenCorrectionQ0_pos {y : ℝ} (hy : 2 ≤ y) :
    0 < fullEndpointEvenCorrectionQ0 y := by
  have hypos : 0 < y := by linarith only [hy]
  have hySq : 4 ≤ y ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hy (le_of_lt hypos)
    nlinarith only [hy, hmul]
  have hyFourth : 16 ≤ y ^ 4 := by
    have hmul := mul_le_mul_of_nonneg_left hySq (sq_nonneg y)
    nlinarith only [hySq, hmul]
  have hdominant : 0 < (85031 / 10000 : ℝ) * y ^ 4 - 2969 / 500 := by nlinarith only [hyFourth]
  have hterm3 : 0 < (4231 / 10000 : ℝ) * y ^ 3 := mul_pos (by norm_num only) (pow_pos hypos 3)
  have hterm2 : 0 < (92153 / 10000 : ℝ) * y ^ 2 := mul_pos (by norm_num only) (pow_pos hypos 2)
  have hterm1 : 0 < (62713 / 10000 : ℝ) * y :=
    mul_pos (by norm_num only) (by nlinarith only [hypos])
  have hinner :
    0 <
      (85031 / 10000 : ℝ) * y ^ 4 - 2969 / 500 + (4231 / 10000 : ℝ) * y ^ 3 +
        (92153 / 10000 : ℝ) * y ^ 2 +
        (62713 / 10000 : ℝ) * y := by
    exact add_pos (add_pos (add_pos hdominant hterm3) hterm2) hterm1
  have hfactor :
    fullEndpointEvenCorrectionQ0 y =
      y *
          ((85031 / 10000 : ℝ) * y ^ 4 - 2969 / 500 + (4231 / 10000 : ℝ) * y ^ 3 +
            (92153 / 10000 : ℝ) * y ^ 2 +
            (62713 / 10000 : ℝ) * y) +
        4839 / 500 := by
    unfold fullEndpointEvenCorrectionQ0
    ring
  rw [hfactor]
  exact add_pos (mul_pos hypos hinner) (by norm_num only)

/-- The derivative numerator is strictly positive for the actual logarithmic
variable on radii from eight onward, using `log y ≥ 0` and `(log y)^2 ≤ y`. -/
theorem fullEvenCorrectionDerivNumerator_pos {y : ℝ} (hy : 8 ≤ y) (hz : 0 ≤ Real.log y)
    (hzsq : (Real.log y) ^ 2 ≤ y) :
    0 < fullEndpointEvenCorrectionDerivativeNumerator y (Real.log y) := by
  have hypos : 0 < y := by linarith only [hy]
  have hcoefA : 0 ≤ 2 * y ^ 5 := le_of_lt (mul_pos (by norm_num only) (pow_pos hypos 5))
  have hcoefB : 0 ≤ 4 * y * (y - 1) ^ 2 * Real.log y :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num only) hypos.le) (sq_nonneg (y - 1))) hz
  have hcoef : 0 ≤ 2 * y ^ 5 + 4 * y * (y - 1) ^ 2 * Real.log y := add_nonneg hcoefA hcoefB
  have hmain : 0 ≤ (2 * y ^ 5 + 4 * y * (y - 1) ^ 2 * Real.log y) * (y - (Real.log y) ^ 2) :=
    mul_nonneg hcoef (sub_nonneg.mpr hzsq)
  have hq2 : 0 ≤ fullEndpointEvenCorrectionQ2 y * (Real.log y) ^ 2 :=
    mul_nonneg (fullEndpointEvenCorrectionQ2_pos (y := y) (by linarith only [hy])).le
      (sq_nonneg (Real.log y))
  have hq1 : 0 ≤ fullEndpointEvenCorrectionQ1 y * Real.log y :=
    mul_nonneg (fullEndpointEvenCorrectionQ1_pos (y := y) (by linarith only [hy])).le hz
  have hq0 : 0 < fullEndpointEvenCorrectionQ0 y :=
    fullEndpointEvenCorrectionQ0_pos (y := y) (by linarith only [hy])
  exact add_pos_of_nonneg_of_pos (add_nonneg (add_nonneg hmain hq2) hq1) hq0

/-- The squared logarithm is bounded by the radius from eight onward. -/
theorem log_sq_le_self_of_eight_le {y : ℝ} (hy : 8 ≤ y) : (Real.log y) ^ 2 ≤ y := by
  have hypos : 0 < y := by linarith only [hy]
  have hz : 0 ≤ Real.log y := Real.log_nonneg (by linarith only [hy])
  have hlog := Analysis.log_le_sqrt_of_pos hypos
  have hsquare := Real.sq_sqrt hypos.le
  nlinarith only [hz, hlog, Real.sqrt_nonneg y, hsquare]

/-- The endpoint correction denominator is differentiable at every radius from
eight onward. -/
theorem fullEndpointEvenGapDenominator_differentiableAt {y : ℝ} (hy : 8 ≤ y) :
    DifferentiableAt ℝ (fun x : ℝ => fullEndpointEvenGapDenominator x) y := by
  have hyne : y ≠ 0 := ne_of_gt (by linarith only [hy])
  unfold fullEndpointEvenGapDenominator
  fun_prop (disch := exact hyne)

/-- At a nonzero radius, distribute the square scale over both terms of the direct gap
and cancel the reciprocal powers. The resulting polynomial serves the diagonal,
level and shift comparisons without any sign assumption on the logarithms. -/
private theorem fullEvenGap_polynomial {y : ℝ} (hy : y ≠ 0) (L P z : ℝ) :
    fullEndpointEvenExactComparisonGap L P y z =
      (y - 1) ^ 2 *
          (y ^ 2 - y / 20 - 1839 / 500 * z - 21 / 20 -
            ((L - P) * z + 103 / 250 - 23 / 40 * z - 2 * z ^ 2)) -
        (2 * y + 2 + 2 * z) *
          (1 / 2 * (y ^ 2 - 1) * (L - P) - 1961 / 2000 * y ^ 2 + (2 * z + 103 / 80) -
            (2 * z - 31551 / 20000) * y ^ 2) := by
  unfold fullEndpointEvenExactComparisonGap
  have hi := mul_inv_cancel₀ hy
  simp only [div_eq_mul_inv, ← inv_pow]
  generalize y⁻¹ = vInv at hi ⊢
  clear * - hi
  grind only

/-- The diagonal direct gap is the collected numerator divided by the exact
scale factor. This normal form simplifies the subsequent derivative identity. -/
theorem fullEvenExactGap_diagonal_eq_correctionNumerator {y : ℝ} (hy : 8 ≤ y) :
    fullEndpointEvenExactComparisonGap y (2096 / 1831) y (Real.log y) =
      fullEndpointEvenGapCorrectionNumerator y / 18310000 := by
  have hyne : y ≠ 0 := ne_of_gt (by linarith only [hy])
  rw [fullEvenGap_polynomial hyne]
  unfold fullEndpointEvenGapCorrectionNumerator
  ring

/-- The denominator derivative has the displayed elementary logarithmic form.
This is the denominator-side computation used to normalize the derivative of
the endpoint correction. -/
theorem deriv_fullEndpointEvenGapDenominator {y : ℝ} (hy : 8 ≤ y) :
    deriv (fun x : ℝ => fullEndpointEvenGapDenominator x) y =
      3 * y ^ 2 + 4 * y - 3 + (4 * y - 2) * Real.log y := by
  have hyne : y ≠ 0 := ne_of_gt (by linarith only [hy])
  have hA : DifferentiableAt ℝ (fun x : ℝ => x - 1) y := by fun_prop
  have hB : DifferentiableAt ℝ (fun x : ℝ => (x + 1) ^ 2 + 2 * x * Real.log x) y := by
    fun_prop (disch := exact hyne)
  unfold fullEndpointEvenGapDenominator
  change deriv ((fun x : ℝ => x - 1) * (fun x => (x + 1) ^ 2 + 2 * x * Real.log x)) y = _
  rw [deriv_mul hA hB]
  have hA' : deriv (fun x : ℝ => x - 1) y = 1 := by simp only [deriv_sub_const, deriv_id'']
  have hB1' : deriv (fun x : ℝ => (x + 1) ^ 2) y = 2 * (y + 1) := by
    change deriv ((fun x : ℝ => x + 1) ^ 2) y = _
    rw [deriv_pow (by fun_prop) 2]
    simp only [deriv_add_const, deriv_id'']
    norm_num only [Nat.reduceSub, pow_one, mul_one]
  have hB2' : deriv (fun x : ℝ => 2 * x * Real.log x) y = 2 * Real.log y + 2 := by
    change deriv ((fun x : ℝ => 2 * x) * (fun x => Real.log x)) y = _
    rw [deriv_mul (by fun_prop) (Real.differentiableAt_log hyne)]
    simp only [deriv_const_mul_id]
    rw [Real.deriv_log]
    rw [mul_assoc, mul_inv_cancel₀ hyne, mul_one]
  have hB' :
    deriv (fun x : ℝ => (x + 1) ^ 2 + 2 * x * Real.log x) y = 2 * (y + 1) + 2 * Real.log y + 2 := by
    change deriv ((fun x : ℝ => (x + 1) ^ 2) + (fun x => 2 * x * Real.log x)) y = _
    rw [deriv_add (by fun_prop) (by fun_prop (disch := exact hyne)), hB1', hB2']
    ring_nf
  rw [hA', hB']
  ring_nf

/-- The denominator of the normalized endpoint correction is positive from
radius eight onward. -/
theorem fullEndpointEvenGapDenominator_pos {y : ℝ} (hy : 8 ≤ y) :
    0 < fullEndpointEvenGapDenominator y := by
  have hypos : 0 < y := by linarith only [hy]
  have hylog : 0 ≤ Real.log y := Real.log_nonneg (by linarith only [hy])
  have hfirst : 0 < y - 1 := by linarith only [hy]
  have hsecond : 0 < (y + 1) ^ 2 + 2 * y * Real.log y := by
    have hsquare : 0 < (y + 1) ^ 2 := sq_pos_of_pos (by linarith only [hy])
    have hproduct : 0 ≤ 2 * y * Real.log y :=
      mul_nonneg (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 2) (le_of_lt hypos)) hylog
    exact add_pos_of_pos_of_nonneg hsquare hproduct
  exact mul_pos hfirst hsecond

/-- Derivative of the normalized endpoint correction. Its numerator is the
positive expression already bounded in `fullEvenCorrectionDerivNumerator_pos`. -/
theorem deriv_fullEndpointEvenGapCorrection {y : ℝ} (hy : 8 ≤ y) :
    deriv (fun x : ℝ => fullEndpointEvenGapCorrection x) y =
      fullEndpointEvenCorrectionDerivativeNumerator y (Real.log y) /
        (y * (fullEndpointEvenGapDenominator y) ^ 2) := by
  have hyne : y ≠ 0 := ne_of_gt (by linarith only [hy])
  have hfunction :
    (fun x : ℝ => fullEndpointEvenGapCorrectionNumerator x) =
      fullEndpointEvenGapCorrectionNumeratorFunction := by
    funext x
    rfl
  have hM : DifferentiableAt ℝ (fun x : ℝ => fullEndpointEvenGapCorrectionNumerator x) y := by
    rw [hfunction]
    unfold fullEndpointEvenGapCorrectionNumeratorFunction
    fun_prop (disch := exact hyne)
  have hMFunction : DifferentiableAt ℝ fullEndpointEvenGapCorrectionNumeratorFunction y := by
    rw [← hfunction]
    exact hM
  have hD := fullEndpointEvenGapDenominator_differentiableAt hy
  have hscaledD := hD.const_mul (18310000 : ℝ)
  have hDne : fullEndpointEvenGapDenominator y ≠ 0 :=
    ne_of_gt (fullEndpointEvenGapDenominator_pos hy)
  have hden : 18310000 * fullEndpointEvenGapDenominator y ≠ 0 :=
    ne_of_gt (mul_pos (by norm_num only) (fullEndpointEvenGapDenominator_pos hy))
  unfold fullEndpointEvenGapCorrection
  change
    deriv
        ((fun x : ℝ => fullEndpointEvenGapCorrectionNumerator x) /
          (fun x => 18310000 * fullEndpointEvenGapDenominator x))
        y =
      _
  rw [hfunction, deriv_div hMFunction hscaledD hden, deriv_const_mul 18310000 hD, ← hfunction]
  rw [deriv_fullEndpointEvenGapCorrectionNumerator hy, deriv_fullEndpointEvenGapDenominator hy]
  rw [mul_pow, ← div_div, ← div_div, div_left_inj₀ (pow_ne_zero 2 hDne), eq_div_iff hyne]
  unfold fullEndpointEvenGapDenominator
  unfold fullEndpointEvenGapCorrectionNumerator fullEndpointEvenCorrectionDerivativeNumerator
    fullEndpointEvenCorrectionQ2 fullEndpointEvenCorrectionQ1 fullEndpointEvenCorrectionQ0
  have hi := mul_inv_cancel₀ hyne
  simp only [div_eq_mul_inv]
  generalize y⁻¹ = vInv at hi ⊢
  clear * - hi
  grind only

/-- The normalized endpoint correction is differentiable at every radius at
least eight. The numerator is differentiable by its function-level form, and
the positive denominator permits the quotient rule. -/
theorem fullEndpointEvenGapCorrection_differentiableAt {y : ℝ} (hy : 8 ≤ y) :
    DifferentiableAt ℝ (fun x : ℝ => fullEndpointEvenGapCorrection x) y := by
  have hyne : y ≠ 0 := ne_of_gt (by linarith only [hy])
  have hfunction :
    (fun x : ℝ => fullEndpointEvenGapCorrectionNumerator x) =
      fullEndpointEvenGapCorrectionNumeratorFunction := by
    funext x
    rfl
  have hM : DifferentiableAt ℝ (fun x : ℝ => fullEndpointEvenGapCorrectionNumerator x) y := by
    rw [hfunction]
    unfold fullEndpointEvenGapCorrectionNumeratorFunction
    fun_prop (disch := exact hyne)
  have hD := fullEndpointEvenGapDenominator_differentiableAt hy
  have hscaledD := hD.const_mul (18310000 : ℝ)
  have hden : 18310000 * fullEndpointEvenGapDenominator y ≠ 0 :=
    ne_of_gt (mul_pos (by norm_num only) (fullEndpointEvenGapDenominator_pos hy))
  unfold fullEndpointEvenGapCorrection
  change
    DifferentiableAt ℝ
      ((fun x : ℝ => fullEndpointEvenGapCorrectionNumerator x) /
        (fun x => 18310000 * fullEndpointEvenGapDenominator x))
      y
  rw [hfunction]
  exact hM.div hscaledD hden

/-- The endpoint correction has positive derivative from radius eight onward.
The derivative numerator and its denominator are both positive on this range. -/
theorem fullEndpointEvenGapCorrection_deriv_pos {y : ℝ} (hy : 8 ≤ y) :
    0 < deriv (fun x : ℝ => fullEndpointEvenGapCorrection x) y := by
  rw [deriv_fullEndpointEvenGapCorrection hy]
  have hz : 0 ≤ Real.log y := Real.log_nonneg (by linarith only [hy])
  have hn := fullEvenCorrectionDerivNumerator_pos hy hz (log_sq_le_self_of_eight_le hy)
  have hypos : 0 < y := by linarith only [hy]
  have hDpos := fullEndpointEvenGapDenominator_pos hy
  have hden : 0 < y * fullEndpointEvenGapDenominator y ^ 2 := mul_pos hypos (sq_pos_of_pos hDpos)
  exact div_pos hn hden

/-- The endpoint correction is strictly increasing on radii from eight
onward, as its derivative is positive throughout that interval. -/
theorem fullEndpointEvenGapCorrection_strictMonoOn :
    StrictMonoOn fullEndpointEvenGapCorrection (Set.Ici (8 : ℝ)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici (8 : ℝ))
  · intro x hx
    exact (fullEndpointEvenGapCorrection_differentiableAt hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    exact fullEndpointEvenGapCorrection_deriv_pos (le_of_lt hx)

/-- The direct gap is affine in the logarithmic level with slope equal to the
negative denominator. Consequently the normalized diagonal gap gives an exact
cutoff correction at every level. -/
theorem fullEvenExactGap_eq_denominator_correction {L y : ℝ} (hy : 8 ≤ y) :
    fullEndpointEvenExactComparisonGap L (2096 / 1831) y (Real.log y) =
      fullEndpointEvenGapDenominator y * (y + fullEndpointEvenGapCorrection y - L) := by
  have hy0 : y ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num only : (0 : ℝ) < 8) hy)
  have hD : fullEndpointEvenGapDenominator y ≠ 0 := ne_of_gt (fullEndpointEvenGapDenominator_pos hy)
  have hdiff :
    fullEndpointEvenExactComparisonGap L (2096 / 1831) y (Real.log y) -
        fullEndpointEvenExactComparisonGap y (2096 / 1831) y (Real.log y) =
      fullEndpointEvenGapDenominator y * (y - L) := by
    rw [fullEvenGap_polynomial hy0, fullEvenGap_polynomial hy0]
    unfold fullEndpointEvenGapDenominator
    ring
  have hmul :
    fullEndpointEvenGapDenominator y * fullEndpointEvenGapCorrection y =
      fullEndpointEvenExactComparisonGap y (2096 / 1831) y (Real.log y) := by
    unfold fullEndpointEvenGapCorrection
    rw [fullEvenExactGap_diagonal_eq_correctionNumerator hy]
    rw [← div_div, mul_div_cancel₀ _ hD]
  linear_combination hdiff - hmul

/-- Scalar form of the direct endpoint comparison. If the reciprocal character
sum has the exact even upper bound, and the logarithmic sum has its character
upper bound and Riemann lower bound, then the comparison gap is nonpositive. -/
theorem fullEndpointEvenExactComparisonGap_nonpos {L P y z B S : ℝ} (hy : 8 ≤ y) (hz : 0 ≤ z)
    (hrec :
      2 * z - 31551 / 20000 ≤
        (1 / 2 : ℝ) * (1 - 1 / y ^ 2) * (L - P) - 1961 / 2000 + (2 * z + 103 / 80) / y ^ 2 -
          (1 - 1 / y) ^ 2 * B)
    (hupper : S ≤ (2 * y + 2 + 2 * z) * B + (L - P) * z + 103 / 250 - (23 / 40) * z - 2 * z ^ 2)
    (hlower : y ^ 2 - y / 20 - (1839 / 500 : ℝ) * z - 21 / 20 ≤ S) :
    fullEndpointEvenExactComparisonGap L P y z ≤ 0 := by
  have hk : 0 ≤ (1 - 1 / y) ^ 2 := sq_nonneg (1 - 1 / y)
  have hC : 0 ≤ 2 * y + 2 + 2 * z := by nlinarith only [hy, hz]
  have hB :
    (1 - 1 / y) ^ 2 * B ≤
      (1 / 2 : ℝ) * (1 - 1 / y ^ 2) * (L - P) - 1961 / 2000 + (2 * z + 103 / 80) / y ^ 2 -
        (2 * z - 31551 / 20000) := by
    linarith only [hrec]
  have hV :
    y ^ 2 - y / 20 - (1839 / 500 : ℝ) * z - 21 / 20 -
        ((L - P) * z + 103 / 250 - (23 / 40) * z - 2 * z ^ 2) ≤
      (2 * y + 2 + 2 * z) * B := by
    linarith only [hlower, hupper]
  have hVk := mul_le_mul_of_nonneg_left hV hk
  have hBk := mul_le_mul_of_nonneg_right hB hC
  have hscalar :
    (1 - 1 / y) ^ 2 *
        (y ^ 2 - y / 20 - (1839 / 500 : ℝ) * z - 21 / 20 -
          ((L - P) * z + 103 / 250 - (23 / 40) * z - 2 * z ^ 2)) ≤
      (2 * y + 2 + 2 * z) *
        ((1 / 2 : ℝ) * (1 - 1 / y ^ 2) * (L - P) - 1961 / 2000 + (2 * z + 103 / 80) / y ^ 2 -
          (2 * z - 31551 / 20000)) := by
    nlinarith only [hVk, hBk]
  have hid :
    fullEndpointEvenExactComparisonGap L P y z =
      y ^ 2 *
        ((1 - 1 / y) ^ 2 *
            (y ^ 2 - y / 20 - (1839 / 500 : ℝ) * z - 21 / 20 -
              ((L - P) * z + 103 / 250 - (23 / 40) * z - 2 * z ^ 2)) -
          (2 * y + 2 + 2 * z) *
            ((1 / 2 : ℝ) * (1 - 1 / y ^ 2) * (L - P) - 1961 / 2000 + (2 * z + 103 / 80) / y ^ 2 -
              (2 * z - 31551 / 20000))) := by
    rfl
  rw [hid]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg y) (by linarith only [hscalar])

/-- The direct endpoint gap is monotone in the pi-log parameter. Its exact
coefficient is `(y - 1) * ((y + 1)^2 + 2*y*z)`. -/
theorem fullEndpointEvenExactComparisonGap_mono_pi {L P Q y z : ℝ} (hy : 1 ≤ y) (hz : 0 ≤ z)
    (hPQ : P ≤ Q) :
    fullEndpointEvenExactComparisonGap L P y z ≤ fullEndpointEvenExactComparisonGap L Q y z := by
  have hdiff :
    fullEndpointEvenExactComparisonGap L Q y z - fullEndpointEvenExactComparisonGap L P y z =
      (Q - P) * (y - 1) * ((y + 1) ^ 2 + 2 * y * z) := by
    have hy0 := (zero_lt_one.trans_le hy).ne'
    rw [fullEvenGap_polynomial hy0, fullEvenGap_polynomial hy0]
    ring
  rw [← sub_nonneg, hdiff]
  exact
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hPQ) (sub_nonneg.mpr hy))
      (add_nonneg (sq_nonneg _) (mul_nonneg (by linarith only [hy]) hz))

/-- The direct endpoint gap is antitone in the conductor-log parameter. -/
theorem fullEvenExactGap_antitone_level {L K P y z : ℝ} (hy : 1 ≤ y) (hz : 0 ≤ z) (hLK : L ≤ K) :
    fullEndpointEvenExactComparisonGap K P y z ≤ fullEndpointEvenExactComparisonGap L P y z := by
  have h :=
    fullEndpointEvenExactComparisonGap_mono_pi (L := K) hy hz
      (show P ≤ P + (K - L) by linarith only [hLK])
  apply h.trans_eq
  unfold fullEndpointEvenExactComparisonGap
  rw [show K - (P + (K - L)) = L - P by ring]

/-- If every prime through `x` has character value one, the real logarithmic
character sum equals the unsigned Mangoldt sum. Apply the full-prime-triviality
identity with logarithmic weights. -/
theorem logWeightedSum_re_eq_of_full_prime_trivial {q : ℕ} (χ : DirichletCharacter ℂ q) {x : ℝ}
    (hx : 0 ≤ x) (ht : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ x → χ p = 1) :
    (AnalyticNumberTheory.Arithmetic.characterLogWeightedSum x χ).re =
      AnalyticNumberTheory.Arithmetic.logWeightedMangoldtSum x := by
  have hs :=
    AnalyticNumberTheory.Arithmetic.weighted_sum_re_eq_of_full_prime_trivial χ ht
      (Finset.Ioc 0 ⌊x⌋₊)
      (fun n hn ↦ (Nat.cast_le.mpr (Finset.mem_Ioc.mp hn).2).trans (Nat.floor_le hx))
      (fun n ↦ Real.log (x / n))
  unfold AnalyticNumberTheory.Arithmetic.characterLogWeightedSum
    AnalyticNumberTheory.Arithmetic.characterLogWeightedTerm
    AnalyticNumberTheory.Arithmetic.logWeightedMangoldtSum
    AnalyticNumberTheory.Arithmetic.logWeightedMangoldtTerm
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]
  calc
    _ = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (χ n).re * ArithmeticFunction.vonMangoldt n * Real.log (x / n) :=
      by
      apply Finset.sum_congr rfl
      intro n _
      ring
    _ = _ := hs

/-- For a primitive even nonprincipal character under GRH, positivity of the
direct comparison gap at the rational pi-log lower bound yields a non-one prime through `y^2`.
Assume all such primes are trivial, apply the exact reciprocal and logarithmic
bounds, and contradict the refined Riemann lower bound directly. -/
theorem exists_prime_not_one_of_pos_evenExactGap {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 2 ≤ q) (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hp : χ.IsPrimitive)
    (hne : χ ≠ 1) (hinv : χ⁻¹ ≠ 1) (heven : χ.Even) {y : ℝ} (hy : 8 ≤ y)
    (hgapPositive :
      0 < fullEndpointEvenExactComparisonGap (Real.log q) (2096 / 1831) y (Real.log y)) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) ≤ y ^ 2 ∧ χ p ≠ 1 := by
  by_contra hn
  have hypos : 0 < y := by linarith only [hy]
  have hz : 0 ≤ Real.log y := Real.log_nonneg (by linarith only [hy] : (1 : ℝ) ≤ y)
  have hy2 : 64 ≤ y ^ 2 := by nlinarith only [hy]
  have hx : 1 < y ^ 2 := by nlinarith only [hy]
  have ht : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ y ^ 2 → χ p = 1 := by
    intro p hprime hpy
    by_contra hv
    exact hn ⟨p, hprime, hpy, hv⟩
  have hRecId := reciprocalSum_re_eq_of_full_prime_trivial χ (sq_nonneg y) ht
  have hRecLower :=
    AnalyticNumberTheory.RiemannZeta.reciprocalMangoldt_ge_log_sub_31551_20000 (x := y ^ 2)
      hGRH.riemann (by linarith only [hy2])
  rw [← hRecId] at hRecLower
  rw [Real.log_pow] at hRecLower
  have hError := reciprocalEvenError_le_exactEnvelope hy
  have hRaw :=
    PseudoPrime.LLS.primitiveReciprocalRaw_even_le_of_mainError hq hGRH hp hne hinv heven
      (by linarith only [hx]) hError
  rw [Real.sqrt_sq (by linarith only [hy] : 0 ≤ y)] at hRaw
  have hrec :
    2 * Real.log y - 31551 / 20000 ≤
      (1 / 2 : ℝ) * (1 - 1 / y ^ 2) * (Real.log q - Real.log Real.pi) - 1961 / 2000 +
          (2 * Real.log y + 103 / 80) / y ^ 2 -
        (1 - 1 / y) ^ 2 * |AnalyticNumberTheory.DirichletL.primitiveBRe χ| := by
    nlinarith only [hRecLower, hRaw]
  have hpi0 : Real.pi < (31416 / 10000 : ℝ) := by
    calc
      Real.pi < 3.1416 := Real.pi_lt_d4
      _ = (31416 / 10000 : ℝ) := by norm_num only
  have hpi2 : Real.pi ^ 2 / 24 ≤ (103 / 250 : ℝ) := by
    have hsq : Real.pi ^ 2 ≤ (31416 / 10000 : ℝ) ^ 2 := by nlinarith only [Real.pi_pos, hpi0]
    nlinarith only [hsq]
  have hgamma : (23 / 40 : ℝ) ≤ Real.eulerMascheroniConstant :=
    Analysis.twentyThree_fortieths_lt_eulerMascheroniConstant.le
  have hMain :
    Analysis.primitiveLogEvenMainError (y ^ 2) ≤
      103 / 250 - (23 / 40) * Real.log y - 2 * (Real.log y) ^ 2 := by
    unfold Analysis.primitiveLogEvenMainError
    rw [Real.log_pow]
    nlinarith only [hpi2, hgamma, hz]
  have hLog :=
    AnalyticNumberTheory.DirichletL.logWeighted_upper_even_GRH (x := y ^ 2) hq hGRH hp hne hinv
      heven hy2
  rw [Real.sqrt_sq (by linarith only [hy] : 0 ≤ y), Real.log_pow] at hLog
  have hLogId := logWeightedSum_re_eq_of_full_prime_trivial χ (sq_nonneg y) ht
  rw [hLogId] at hLog
  have hupper :
    AnalyticNumberTheory.Arithmetic.logWeightedMangoldtSum (y ^ 2) ≤
      (2 * y + 2 + 2 * Real.log y) * |AnalyticNumberTheory.DirichletL.primitiveBRe χ| +
          (Real.log q - Real.log Real.pi) * Real.log y +
          103 / 250 -
        (23 / 40) * Real.log y -
        2 * (Real.log y) ^ 2 := by
    nlinarith only [hLog, hMain]
  have hlower := PseudoPrime.LLS.logWeightedMangoldtSum_ge_rational_refined hGRH.riemann hx
  rw [Real.sqrt_sq (by linarith only [hy] : 0 ≤ y), Real.log_pow] at hlower
  have hlower' :
    y ^ 2 - y / 20 - (1839 / 500 : ℝ) * Real.log y - 21 / 20 ≤
      AnalyticNumberTheory.Arithmetic.logWeightedMangoldtSum (y ^ 2) := by
    nlinarith only [hlower]
  have hgap :=
    fullEndpointEvenExactComparisonGap_nonpos hy hz hrec hupper hlower' (L := Real.log q) (P :=
      Real.log Real.pi) (y := y) (z := Real.log y) (B :=
      |AnalyticNumberTheory.DirichletL.primitiveBRe χ|) (S :=
      AnalyticNumberTheory.Arithmetic.logWeightedMangoldtSum (y ^ 2))
  have hgapPi :=
    fullEndpointEvenExactComparisonGap_mono_pi (L := Real.log q) (P := (2096 / 1831 : ℝ)) (Q :=
      Real.log Real.pi) (y := y) (z := Real.log y) (by linarith only [hy]) hz
      Analysis.log_pi_ge_2096_div_1831
  linarith only [hgap, hgapPositive, hgapPi]

/-- A positive direct endpoint gap at the ambient level transfers to the
primitive conductor and produces a non-one prime for any even nonprincipal
character. -/
theorem exists_prime_ne_one_of_pos_evenExactGap {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hne : χ ≠ 1) (heven : χ.Even) (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    {y : ℝ} (hy : 8 ≤ y)
    (hgap : 0 < fullEndpointEvenExactComparisonGap (Real.log q) (2096 / 1831) y (Real.log y)) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) ≤ y ^ 2 ∧ χ p ≠ 1 := by
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hψ : χ.primitiveCharacter ≠ 1 :=
    AnalyticNumberTheory.Arithmetic.primitiveCharacter_ne_one χ hne
  have hq : 2 ≤ χ.conductor :=
    (Nat.two_le_iff _).mpr
      ⟨χ.conductor_ne_zero, fun he ↦ hne (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr he)⟩
  have hcond : χ.conductor ≤ q := Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level
  have hlog : Real.log χ.conductor ≤ Real.log q :=
    Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero χ.conductor_ne_zero))
      (Nat.cast_le.mpr hcond)
  have hy1 : 1 ≤ y := by linarith only [hy]
  have hz : 0 ≤ Real.log y := Real.log_nonneg hy1
  have hgapCond :
    0 < fullEndpointEvenExactComparisonGap (Real.log χ.conductor) (2096 / 1831) y (Real.log y) := by
    have hmono :=
      fullEvenExactGap_antitone_level (L := Real.log χ.conductor) (K := Real.log q) (P :=
        (2096 / 1831 : ℝ)) (y := y) (z := Real.log y) hy1 hz hlog
    exact lt_of_lt_of_le hgap hmono
  obtain ⟨p, hp, hpy, hv⟩ :=
    exists_prime_not_one_of_pos_evenExactGap χ.primitiveCharacter hq hGRH
      χ.primitiveCharacter_isPrimitive hψ (inv_ne_one.mpr hψ)
      (reciprocalGap_primitiveCharacter_even heven) hy hgapCond
  refine ⟨p, hp, hpy, ?_⟩
  intro hone
  exact hv (primitiveCharacter_apply_one_of_apply_one χ hone)

end PseudoPrime.LLS.PaperStatements
