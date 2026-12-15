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

/-- Each cell cost is obtained from four adjacent signed coefficients in a certified block. -/
theorem refined_pos_cost_window_sum (start count : ℕ) (coeff : ℕ → ℤ)
    (hCoeff : ∀ i < count + 3, coeff i = refinedSplineConvCoeff (start + i)) :
    (∑ k ∈ Finset.range count, refinedPosCostInt (start + k + 3)) =
      ∑ k ∈ Finset.range count,
        (|coeff k - 2 * coeff (k + 1) + coeff (k + 2)| +
          |coeff (k + 1) - 2 * coeff (k + 2) + coeff (k + 3)|) := by
  refine Finset.sum_congr rfl (fun k hk ↦ ?_)
  have h := Finset.mem_range.mp hk
  have h3 := Nat.add_lt_add_right h 3
  have h2 : k + 2 < count + 3 := Nat.lt_trans (Nat.lt_succ_self _) h3
  have h1 : k + 1 < count + 3 := Nat.lt_trans (Nat.lt_succ_self _) h2
  rw [refined_pos_cost_conv, hCoeff k (Nat.lt_trans (Nat.lt_succ_self _) h1), hCoeff (k + 1) h1,
    hCoeff (k + 2) h2, hCoeff (k + 3) h3]
  simp only [Nat.add_assoc]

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

/-- A verified local computation gives the exact curvature contribution of the whole block. -/
theorem refined_window_curvature_certificate {start count bits lowBits highBits : ℕ}
    {lowSeed highSeed cost : ℤ}
    (hSquare : refinedDigitWindow (refinedBinaryInput ^ 2) start (count + 3) = bits)
    (hLow : refinedDigitWindow refinedBinaryInput (start - 289278) (count + 3) = lowBits)
    (hHigh : refinedDigitWindow refinedBinaryInput (min start 289278 + 1) (count + 3) = highBits)
    (hLowSeed : refinedPrefixFromWord refinedBinaryInput (start - 289278) = lowSeed)
    (hHighSeed : refinedPrefixFromWord refinedBinaryInput (min start 289278 + 1) = highSeed)
    (hCost :
      let f := refinedSignedWindowCoeff start bits lowBits highBits lowSeed highSeed
      (∑ k ∈ Finset.range count,
          (|f k - 2 * f (k + 1) + f (k + 2)| + |f (k + 1) - 2 * f (k + 2) + f (k + 3)|)) =
        cost) :
    (∑ k ∈ Finset.range count, refinedPosCostInt (start + k + 3)) = cost := by
  rw [refined_pos_cost_window_sum start count
      (refinedSignedWindowCoeff start bits lowBits highBits lowSeed highSeed)
      (fun _ hi ↦ refined_signed_window_coeff_eq hSquare hLow hHigh hLowSeed hHighSeed hi)]
  exact hCost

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

/-- Sum cell costs by retaining three coefficients and reading one new coefficient per cell. -/
def refinedCurvatureFromList (a b c : ℤ) : List ℤ → ℤ
  | [] => 0
  | d :: ds => (|a - 2 * b + c| + |b - 2 * c + d|) + refinedCurvatureFromList b c d ds

/-- The streaming list evaluator gives the sum of all four-coefficient cell costs. -/
theorem refined_curvature_from_list_eq (f : ℕ → ℤ) (n : ℕ) :
    refinedCurvatureFromList (f 0) (f 1) (f 2) (List.ofFn fun i : Fin n ↦ f (i.val + 3)) =
      ∑ k ∈ Finset.range n,
        (|f k - 2 * f (k + 1) + f (k + 2)| + |f (k + 1) - 2 * f (k + 2) + f (k + 3)|) := by
  induction n generalizing f with
  | zero => rw [List.ofFn_zero, refinedCurvatureFromList, Finset.sum_range_zero]
  | succ n ih =>
    rw [List.ofFn_succ, refinedCurvatureFromList, Finset.sum_range_succ']
    simp only [Fin.val_zero, Fin.val_succ, Nat.zero_add]
    have h := ih (fun i ↦ f (i + 1))
    simp only [Nat.reduceAdd] at h
    simp only [Nat.add_right_comm _ 1 3] at ⊢ h
    rw [h]
    simp only [Nat.add_right_comm _ 2 1, add_comm]

/-- The exact curvature of a block can be computed from its certified signed coefficients. -/
theorem refined_curvature_from_signed_list {start count : ℕ} {f : ℕ → ℤ}
    (hCoeff : ∀ i < count + 3, f i = refinedSplineConvCoeff (start + i)) :
    (∑ k ∈ Finset.range count, refinedPosCostInt (start + k + 3)) =
      refinedCurvatureFromList (f 0) (f 1) (f 2) (List.ofFn fun i : Fin count ↦ f (i.val + 3)) := by
  rw [refined_curvature_from_list_eq]
  exact refined_pos_cost_window_sum start count f hCoeff

/-- Compute local curvature by reading the packed words and signed coefficients in order. -/
def refinedStreamCurvature (start count bits lowBits highBits : ℕ) (lowSeed highSeed : ℤ) : ℤ :=
  match refinedStreamCoefficients (count + 3) start bits lowBits highBits lowSeed highSeed with
  | a :: b :: c :: tail => refinedCurvatureFromList a b c tail
  | _ => 0

/-- With certified local words and seed values, the streaming computation proves the block sum. -/
theorem refined_stream_curvature_eq {start count bits lowBits highBits : ℕ} {lowSeed highSeed : ℤ}
    (hSquare : refinedDigitWindow (refinedBinaryInput ^ 2) start (count + 3) = bits)
    (hLow : refinedDigitWindow refinedBinaryInput (start - 289278) (count + 3) = lowBits)
    (hHigh : refinedDigitWindow refinedBinaryInput (min start 289278 + 1) (count + 3) = highBits)
    (hLowSeed : refinedPrefixFromWord refinedBinaryInput (start - 289278) = lowSeed)
    (hHighSeed : refinedPrefixFromWord refinedBinaryInput (min start 289278 + 1) = highSeed) :
    (∑ k ∈ Finset.range count, refinedPosCostInt (start + k + 3)) =
      refinedStreamCurvature start count bits lowBits highBits lowSeed highSeed := by
  unfold refinedStreamCurvature
  rw [refined_stream_coefficients_eq, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ]
  exact
    refined_curvature_from_signed_list
      (fun _ hi ↦ refined_signed_window_coeff_eq hSquare hLow hHigh hLowSeed hHighSeed hi)

/-- Exact packed input and square values supply all digit windows and
prefix seeds needed by a local curvature certificate. -/
theorem refined_curvature_block_of_words {word square : ℕ} (start count : ℕ)
    (hInput : refinedBinaryInput = word) (hSquare : word ^ 2 = square) :
    (∑ k ∈ Finset.range count, refinedPosCostInt (start + k + 3)) =
      refinedStreamCurvature start count (refinedDigitWindow square start (count + 3))
        (refinedDigitWindow word (start - 289278) (count + 3))
        (refinedDigitWindow word (min start 289278 + 1) (count + 3))
        (refinedPrefixFromWord word (start - 289278))
        (refinedPrefixFromWord word (min start 289278 + 1)) := by
  subst word
  subst square
  exact refined_stream_curvature_eq rfl rfl rfl rfl rfl

/-- Adjacent curvature certificates can be added without expanding their
cell sums. -/
theorem refined_curvature_sum_add (start m n : ℕ) :
    (∑ k ∈ Finset.range (m + n), refinedPosCostInt (start + k + 3)) =
      (∑ k ∈ Finset.range m, refinedPosCostInt (start + k + 3)) +
        ∑ k ∈ Finset.range n, refinedPosCostInt (start + m + k + 3) := by
  rw [Finset.sum_range_add]
  simp only [Nat.add_assoc]

end PseudoPrime.PrimeTestBounds.MillerRabin
