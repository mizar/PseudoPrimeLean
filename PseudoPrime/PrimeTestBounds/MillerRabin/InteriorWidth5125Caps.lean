/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorWidthCaps

/-! # Independent scalar certificate for the two narrow-width principal costs -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Rational logarithm checks certify the two principal-cost coefficients at width `41 / 8`. -/
public theorem interior_width41_8_caps :
    4 * Real.exp (41 / 8) ≤ 673 ∧
      156 * Real.exp (41 / 8 / 2) + 832 * Real.exp (41 / 8 / 2 - 9) ≤ 2025 := by
  apply interior_width_caps_of_logs (by norm_num only) (by norm_num only)
  · have h :=
      (Analysis.rationalLogIntervalCheck_sound (N := 673 / 4) (j := 7) (n := 16) (lo :=
          51254 / 10000) (hi := 51255 / 10000) (by decide +kernel)).1
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h
    linarith only [h]
  · have h :=
      (Analysis.rationalLogIntervalCheck_sound (N := 2025 / (156 + 832 / 8100)) (j := 4) (n := 16)
          (lo := 25628 / 10000) (hi := 25629 / 10000) (by decide +kernel)).1
    simp only [Rat.cast_add, Rat.cast_div, Rat.cast_ofNat] at h
    linarith only [h]

end PseudoPrime.PrimeTestBounds.MillerRabin
