/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.LLS.PaperStatements.FullEndpointEvenPolynomial
public import PseudoPrime.Analysis.LogTaylorBounds

/-! # Rational certificates for continuous endpoint-correction comparisons -/

@[expose] public section

namespace PseudoPrime.LLS.PaperStatements

/-- Polynomial numerator of the endpoint correction, with the logarithm supplied separately.
The field parameters permit exact rational evaluation and real specialization. -/
def endpointCorrectionNum {K : Type*} [Field K] (y z : K) : K :=
  36620000 * (3 * y + 1) * (y - 1) * z ^ 2 +
          (36620000 * y ^ 3 + 73100099 * y ^ 2 - 1528140 * y - 177204180) * z -
        56749471 * y ^ 3 +
      10777809 * y ^ 2 +
      2824690 * y -
    94877470

/-- Polynomial denominator of the endpoint correction. It is positive for y>=8 and z>=0. -/
def endpointCorrectionDen {K : Type*} [Field K] (y z : K) : K :=
  18310000 * (y - 1) * ((y + 1) ^ 2 + 2 * y * z)

/-- The correction is the quotient of the two polynomial evaluators at z=log y.
Expand the defining rational expression; this identity supports rational log enclosures. -/
theorem endpointCorrection_eq (y : ℝ) :
    fullEndpointEvenGapCorrection y =
      endpointCorrectionNum y (Real.log y) / endpointCorrectionDen y (Real.log y) := by
  unfold fullEndpointEvenGapCorrection fullEndpointEvenGapCorrectionNumerator
    fullEndpointEvenGapDenominator endpointCorrectionNum endpointCorrectionDen
  congr 1 <;> ring

/-- For y>=8, the numerator is monotone in a nonnegative logarithm argument.
Positive polynomial coefficients reduce the proof to square and linear monotonicity. -/
theorem endpointCorrectionNum_mono {y l u : ℝ} (hy : 8 ≤ y) (hl : 0 ≤ l) (hlu : l ≤ u) :
    endpointCorrectionNum y l ≤ endpointCorrectionNum y u := by
  have hy0 : 0 ≤ y := by linarith only [hy]
  have h2 := mul_nonneg hy0 (sub_nonneg.mpr hy)
  have h3 := mul_nonneg (sq_nonneg y) (sub_nonneg.mpr hy)
  have hA : 0 ≤ 36620000 * (3 * y + 1) * (y - 1) :=
    mul_nonneg (mul_nonneg (by norm_num only) (by linarith only [hy])) (by linarith only [hy])
  have hB : 0 ≤ 36620000 * y ^ 3 + 73100099 * y ^ 2 - 1528140 * y - 177204180 := by
    nlinarith only [hy, h2, h3]
  have hs := mul_le_mul_of_nonneg_left ((sq_le_sq₀ hl (hl.trans hlu)).mpr hlu) hA
  have hz := mul_le_mul_of_nonneg_left hlu hB
  dsimp only [endpointCorrectionNum]
  linarith only [hs, hz]

/-- For y>=8, the denominator is monotone in its logarithm argument.
Its linear coefficient is nonnegative. -/
theorem endpointCorrectionDen_mono {y l u : ℝ} (hy : 8 ≤ y) (hlu : l ≤ u) :
    endpointCorrectionDen y l ≤ endpointCorrectionDen y u := by
  have hp : 0 ≤ 36620000 * y * (y - 1) :=
    mul_nonneg (mul_nonneg (by norm_num only) (by linarith only [hy])) (by linarith only [hy])
  have hm := mul_le_mul_of_nonneg_left hlu hp
  dsimp only [endpointCorrectionDen]
  linarith only [hm]

/-- For y>=8 and z>=0, every denominator factor is positive.
This justifies clearing denominators in correction bounds. -/
theorem endpointCorrectionDen_pos {y z : ℝ} (hy : 8 ≤ y) (hz : 0 ≤ z) :
    0 < endpointCorrectionDen y z := by
  exact
    mul_pos (mul_pos (by norm_num only) (by linarith only [hy]))
      (add_pos_of_pos_of_nonneg (sq_pos_of_pos (by linarith only [hy] : 0 < y + 1))
        (mul_nonneg (mul_nonneg (by norm_num only) (by linarith only [hy])) hz))

/-- Rational numerator evaluation commutes with casting to the reals.
Expand the polynomial and distribute casts. -/
theorem endpointCorrectionNum_cast (y z : ℚ) :
    ((endpointCorrectionNum y z : ℚ) : ℝ) = endpointCorrectionNum (y : ℝ) (z : ℝ) := by
  norm_num only [endpointCorrectionNum, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow,
    Rat.cast_ofNat]

/-- Rational denominator evaluation commutes with casting to the reals.
Expand the polynomial and distribute casts. -/
theorem endpointCorrectionDen_cast (y z : ℚ) :
    ((endpointCorrectionDen y z : ℚ) : ℝ) = endpointCorrectionDen (y : ℝ) (z : ℝ) := by
  norm_num only [endpointCorrectionDen, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow,
    Rat.cast_ofNat, Rat.cast_one]

end PseudoPrime.LLS.PaperStatements
