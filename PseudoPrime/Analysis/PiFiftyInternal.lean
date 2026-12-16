/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.Real.Pi.Bounds

/-! # Internally certified 50-digit pi bounds -/

public section

namespace PseudoPrime.Analysis

/-- The common denominator 10^130 keeps rounding errors small through all 100 radicals. -/
private def piScale : ℕ :=
  10 ^ 130

/-- Starting at twice the scale, perform the requested number of integer Newton steps for `x`.
The result only proposes a numerator. Both square inequalities are checked independently. -/
private def rootCandidate (x : ℕ) : ℕ → ℕ
  | 0 => 2 * piScale
  | n + 1 =>
    let a := rootCandidate x n
    (a + x / a) / 2

/-- From scaled seeds `a` and `b`, check each lower and upper square inequality and then
check that the final numerators lie between the requested endpoints `l` and `u`. -/
private def checkRadicals (l u : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, a, b => decide (l ≤ a ∧ b ≤ u)
  | n + 1, a, b =>
    let c := rootCandidate ((2 * piScale + a) * piScale) 9
    let d := rootCandidate ((2 * piScale + b) * piScale) 9 + 1
    decide
        (c ^ 2 * piScale ≤ (2 * piScale + a) * piScale ^ 2 ∧
          (2 * piScale + b) * piScale ^ 2 ≤ d ^ 2 * piScale) &&
      checkRadicals l u n c d

/-- The proposed lower numerator after 100 steps from zero, split at 10^65.
Adding two units gives the upper numerator used in the same certificate. -/
private def radicalFloor : ℕ :=
  199999999999999999999999999999999999999999999999999999999999846453 * 10 ^ 65 +
    25256393839472517671103366580547686660861924457705325931787025405

/-- Kernel reduction checks all 100 pairs of steps from zero and the final two-unit interval. -/
private theorem radicalCheck : checkRadicals radicalFloor (radicalFloor + 2) 100 0 0 = true := by
  decide +kernel

/-- A successful check bounds the two radical series from their respective seeds.
Induct on the remaining depth, using each square comparison to prepend one radical. -/
private theorem radicalBounds (l u n a b : ℕ) (h : checkRadicals l u n a b = true) :
    (l : ℝ) / piScale ≤ Real.sqrtTwoAddSeries (a / piScale) n ∧
      Real.sqrtTwoAddSeries (b / piScale) n ≤ (u : ℝ) / piScale := by
  have hs : 0 < piScale := by norm_num only [piScale]
  induction n generalizing a b with
  | zero =>
    rw [checkRadicals, decide_eq_true_eq] at h
    exact
      ⟨div_le_div_of_nonneg_right (Nat.cast_le.mpr h.1) (Nat.cast_nonneg _),
        div_le_div_of_nonneg_right (Nat.cast_le.mpr h.2) (Nat.cast_nonneg _)⟩
  | succ n ih =>
    rw [checkRadicals, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hl, hu⟩ := ih _ _ h.2
    exact
      ⟨Real.sqrtTwoAddSeries_step_down _ _ hl hs hs h.1.1,
        Real.sqrtTwoAddSeries_step_up _ _ hu hs hs h.1.2⟩

/-- At depth 100 the two seeds coincide at zero. Transfer the verified endpoints to the
normalization used by both of Mathlib’s strict bounds for π. -/
private theorem piRadicalBounds :
    (radicalFloor : ℝ) / piScale ≤ Real.sqrtTwoAddSeries ((0 : ℕ) / (1 : ℕ)) 100 ∧
      Real.sqrtTwoAddSeries ((0 : ℕ) / (1 : ℕ)) 100 ≤ ((radicalFloor + 2 : ℕ) : ℝ) / piScale := by
  simpa only [Nat.cast_zero, zero_div] using radicalBounds _ _ _ _ _ radicalCheck

/-- A rational lower bound for pi, certified by 100 nested square-root bounds. -/
theorem pi_lower_fifty :
    (314159265358979323846264338327950288419716939937510 / 10 ^ 50 : ℝ) < Real.pi := by
  apply Real.pi_lower_bound_start 100
  refine piRadicalBounds.2.trans ?_
  norm_num only [radicalFloor, piScale]

/-- A rational upper bound for pi, certified by 100 nested square-root bounds. -/
theorem pi_upper_fifty :
    Real.pi < (314159265358979323846264338327950288419716939937511 / 10 ^ 50 : ℝ) := by
  apply Real.pi_upper_bound_start 100
  · refine le_trans ?_ piRadicalBounds.1
    norm_num only [radicalFloor, piScale]
  · norm_num only

end PseudoPrime.Analysis
