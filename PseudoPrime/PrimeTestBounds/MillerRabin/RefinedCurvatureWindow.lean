/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedConvolutionWindow
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPositiveCurvatureBound
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedBinaryConvolution
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedConvolutionWindow
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPositiveCurvatureBound
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSamples
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPositiveCellDeriv

/-! # Compute curvature sums from local convolution windows -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The second Bernstein control differences are consecutive second
differences of the padded convolution. -/
theorem refined_pos_cost_conv (j : ℕ) :
    refinedPosCostInt (j + 3) =
      |refinedSplineConvCoeff j - 2 * refinedSplineConvCoeff (j + 1) +
            refinedSplineConvCoeff (j + 2)| +
        |refinedSplineConvCoeff (j + 1) - 2 * refinedSplineConvCoeff (j + 2) +
            refinedSplineConvCoeff (j + 3)| := by
  unfold refinedPosCostInt refinedSplineControls
  have h (i : ℕ) : refinedPaddedCoeff (i + 3) = refinedSplineConvCoeff i := by
    simp only [refinedPaddedCoeff, Nat.not_lt.mpr (Nat.le_add_left 3 i), ite_false,
      Nat.add_sub_cancel]
  rw [Nat.add_right_comm j 3 1, Nat.add_right_comm j 3 2]
  simp only [h]
  apply congrArg₂ (· + ·) <;> apply congrArg abs <;> ring

/-- Recover a signed convolution block from one output window, two input windows and their seeds. -/
def refinedSignedWindowCoeff (start bits lowBits highBits : ℕ) (lowSeed highSeed : ℤ) (i : ℕ) : ℤ :=
  let j := start + i
  if j < 578557 then
    refinedRestoreWindowDigit (refinedBinaryDigit bits i) j
      (refinedAdvancePrefix lowBits lowSeed ((j - 289278) - (start - 289278)))
      (refinedAdvancePrefix highBits highSeed ((min j 289278 + 1) - (min start 289278 + 1)))
  else 0

/-- A window starting at a certified prefix reaches any later index within its length.
Subtracting the start gives the local digit count used to restore both ends of the sum. -/
private theorem prefix_at_offset {start stop len bits : ℕ} {seed : ℤ}
    (hBits : refinedDigitWindow refinedBinaryInput start len = bits)
    (hSeed : refinedPrefixFromWord refinedBinaryInput start = seed) (hStart : start ≤ stop)
    (hLen : stop ≤ start + len) (hEnd : stop ≤ 289279) :
    (refinedSignedTable 289279)[stop]?.getD 0 = refinedAdvancePrefix bits seed (stop - start) := by
  have h :=
    refined_prefix_table_advance_eq (Nat.sub_le_iff_le_add'.mpr hLen)
      ((Nat.add_sub_of_le hStart).le.trans hEnd) hBits hSeed
  rwa [Nat.add_sub_of_le hStart] at h

/-- Each restored coefficient agrees with the mathematical convolution, including right padding. -/
theorem refined_signed_window_coeff_eq {start len bits lowBits highBits : ℕ} {lowSeed highSeed : ℤ}
    (hSquare : refinedDigitWindow (refinedBinaryInput ^ 2) start len = bits)
    (hLow : refinedDigitWindow refinedBinaryInput (start - 289278) len = lowBits)
    (hHigh : refinedDigitWindow refinedBinaryInput (min start 289278 + 1) len = highBits)
    (hLowSeed : refinedPrefixFromWord refinedBinaryInput (start - 289278) = lowSeed)
    (hHighSeed : refinedPrefixFromWord refinedBinaryInput (min start 289278 + 1) = highSeed) {i : ℕ}
    (hi : i < len) :
    refinedSignedWindowCoeff start bits lowBits highBits lowSeed highSeed i =
      refinedSplineConvCoeff (start + i) := by
  unfold refinedSignedWindowCoeff
  dsimp only
  by_cases hj : start + i < 578557
  · rw [ite_eq_left hj]
    refine refined_window_signed_of_values hi hj hSquare ?_ ?_
    · refine
        prefix_at_offset hLow hLowSeed (Nat.sub_le_sub_right (Nat.le_add_right start i) _) ?_
          (Nat.sub_le_iff_le_add.mpr hj.le)
      rw [Nat.sub_le_iff_le_add, Nat.add_right_comm]
      exact Nat.add_le_add (Nat.sub_le_iff_le_add.mp le_rfl) hi.le
    · refine
        prefix_at_offset hHigh hHighSeed
          (Nat.succ_le_succ (min_le_min (Nat.le_add_right start i) le_rfl)) ?_
          (Nat.succ_le_succ (min_le_right _ _))
      rw [Nat.add_right_comm (min start _) 1 len, ← Nat.add_min_add_right start 289278 len]
      exact Nat.succ_le_succ (min_le_min (Nat.add_le_add_left hi.le start) (Nat.le_add_right _ _))
  · rw [ite_eq_right hj, refined_conv_right_zero (Nat.le_of_not_lt hj)]

private theorem digit_after_shift (bits m n : ℕ) :
    refinedBinaryDigit (bits >>> (128 * m)) n = refinedBinaryDigit bits (m + n) := by
  unfold refinedBinaryDigit
  rw [← Nat.shiftRight_add, Nat.mul_add]

private theorem advance_after_shift (bits : ℕ) (seed : ℤ) (m n : ℕ) :
    refinedAdvancePrefix (bits >>> (128 * m)) (refinedAdvancePrefix bits seed m) n =
      refinedAdvancePrefix bits seed (m + n) := by
  induction n with
  | zero => rw [refinedAdvancePrefix, Nat.add_zero]
  | succ n ih =>
    rw [refinedAdvancePrefix, ih, digit_after_shift, Nat.add_succ, refinedAdvancePrefix]

private def lowStep (j : ℕ) : ℕ :=
  (j + 1 - 289278) - (j - 289278)

private def highStep (j : ℕ) : ℕ :=
  (min (j + 1) 289278 + 1) - (min j 289278 + 1)

private theorem signed_window_step (start bits lowBits highBits : ℕ) (lowSeed highSeed : ℤ)
    (i : ℕ) :
    refinedSignedWindowCoeff (start + 1) (bits >>> 128) (lowBits >>> (128 * lowStep start))
        (highBits >>> (128 * highStep start)) (refinedAdvancePrefix lowBits lowSeed (lowStep start))
        (refinedAdvancePrefix highBits highSeed (highStep start)) i =
      refinedSignedWindowCoeff start bits lowBits highBits lowSeed highSeed (i + 1) := by
  unfold refinedSignedWindowCoeff
  dsimp only
  rw [Nat.add_right_comm start 1 i, Nat.add_assoc]
  by_cases hj : start + (i + 1) < 578557
  · rw [ite_eq_left hj, ite_eq_left hj, advance_after_shift, advance_after_shift]
    have hDigit : refinedBinaryDigit (bits >>> 128) i = refinedBinaryDigit bits (i + 1) := by
      simpa only [Nat.mul_one, Nat.add_comm 1 i] using digit_after_shift bits 1 i
    rw [hDigit]
    unfold lowStep highStep
    have h : start + 1 ≤ start + (i + 1) := Nat.add_le_add_left (Nat.succ_pos i) start
    have step (f : ℕ → ℕ) (hf : Monotone f) :
      f (start + 1) - f start + (f (start + (i + 1)) - f (start + 1)) =
        f (start + (i + 1)) - f start := by
      rw [Nat.add_comm, Nat.sub_add_sub_cancel (hf h) (hf (Nat.le_succ start))]
    rw [step (fun j ↦ j - 289278) (fun _ _ hab ↦ Nat.sub_le_sub_right hab _),
      step (fun j ↦ min j 289278 + 1) (fun _ _ hab ↦ Nat.succ_le_succ (min_le_min hab le_rfl))]
  · rw [ite_eq_right hj, ite_eq_right hj]

/-- Generate each signed coefficient by shifting the three local words forward once. -/
def refinedStreamCoefficients : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ → ℤ → List ℤ
  | 0, _, _, _, _, _, _ => []
  | n + 1, start, bits, lowBits, highBits, lowSeed, highSeed =>
    refinedSignedWindowCoeff start bits lowBits highBits lowSeed highSeed 0 ::
      refinedStreamCoefficients n (start + 1) (bits >>> 128) (lowBits >>> (128 * lowStep start))
        (highBits >>> (128 * highStep start)) (refinedAdvancePrefix lowBits lowSeed (lowStep start))
        (refinedAdvancePrefix highBits highSeed (highStep start))

/-- Sequential coefficient generation equals the existing pointwise specification. -/
theorem refined_stream_coefficients_eq (n start bits lowBits highBits : ℕ) (lowSeed highSeed : ℤ) :
    refinedStreamCoefficients n start bits lowBits highBits lowSeed highSeed =
      List.ofFn
        (fun i : Fin n ↦
          refinedSignedWindowCoeff start bits lowBits highBits lowSeed highSeed i.val) := by
  induction n generalizing start bits lowBits highBits lowSeed highSeed with
  | zero => rw [refinedStreamCoefficients, List.ofFn_zero]
  | succ n ih =>
    rw [refinedStreamCoefficients, ih, List.ofFn_succ]
    apply congrArg (List.cons _)
    apply congrArg List.ofFn
    funext i
    exact signed_window_step start bits lowBits highBits lowSeed highSeed i.val

end PseudoPrime.PrimeTestBounds.MillerRabin
