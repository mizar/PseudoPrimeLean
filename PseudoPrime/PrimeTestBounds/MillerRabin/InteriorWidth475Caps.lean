/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorWidthCaps

/-! # Independent scalar certificate for the two narrow-width principal costs -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Rational logarithm checks certify the two principal-cost coefficients at width `19 / 4`. -/
public theorem interior_width19_4_caps :
    4 * Real.exp (19 / 4) ≤ 463 ∧
      156 * Real.exp (19 / 4 / 2) + 832 * Real.exp (19 / 4 / 2 - 9) ≤ 1679 := by
  apply interior_width_caps_of_logs (by norm_num only) (by norm_num only)
  · have h :=
      (Analysis.rationalLogIntervalCheck_sound (N := 463 / 4) (j := 7) (n := 16) (lo :=
          47514 / 10000) (hi := 47515 / 10000) (by decide +kernel)).1
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h
    linarith only [h]
  · have h :=
      (Analysis.rationalLogIntervalCheck_sound (N := 1679 / (156 + 832 / 8100)) (j := 4) (n := 16)
          (lo := 23754 / 10000) (hi := 23755 / 10000) (by decide +kernel)).1
    simp only [Rat.cast_add, Rat.cast_div, Rat.cast_ofNat] at h
    linarith only [h]

end PseudoPrime.PrimeTestBounds.MillerRabin
