/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedAppendixExactTotals
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPositiveBudgetStream
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedBoundaryCertificate
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPositiveMassBlocks

/-! # Consume the joint positive-cell totals in the fixed Fourier budget -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The absolute mass numerator of the cell that crosses the origin. -/
private theorem refined_origin_mass_num :
    refinedPosMassNumerator (refinedSplineControls 66559) =
      252545719142400298925312480395196545 := by
  rw [refined_boundary_controls_certified]
  decide +kernel

public section

/-- The joint positive totals give the required Fourier allowance with
the three negative numerators and the separately certified boundary cell. -/
theorem refined_fourier_budget_of_joint_totals (S : ℝ)
    (hPositive :
      (∑ k ∈ Finset.range 512000, refinedPosCostInt (66560 + k),
          ∑ k ∈ Finset.range 512000, refinedPosMassNumerator (refinedSplineControls (66560 + k))) =
        (3244573387489638325410718744782, 26977968377985247546105099749196418409666))
    (hNegative :
      refinedNegBudgetSums 0 66559 =
        refinedNegDecode
          (31875487701159674977690302320929900, 471010711936435051038029830314264,
            465368468606961404911937456186284335171243195512)) :
    refinedRefDerivativeBudget S + refinedRefMassBudget / 4 ≤ 1900 / 231 := by
  have hCurv := congrArg (fun p : ℤ × ℤ ↦ p.1) hPositive
  have hMass := congrArg (fun p : ℤ × ℤ ↦ p.2) hPositive
  dsimp only at hCurv hMass
  refine
    refined_fourier_budget_of_exact_totals S refined_boundary_controls_certified hCurv hNegative ?_
  rw [show (512001 : ℕ) = 512000 + 1 from rfl, Finset.sum_range_succ']
  have hShift (k : ℕ) : 66559 + (k + 1) = 66560 + k := by rw [Nat.add_comm k 1, ← Nat.add_assoc]
  simp only [hShift, Nat.add_zero]
  have hInt :
    (∑ k ∈ Finset.range 512000, refinedPosMassRat (66560 + k)) =
      (26977968377985247546105099749196418409666 : ℚ) / (24 * 10240 ^ 2 * (10 ^ 15) ^ 2) := by
    have h := congrArg (fun z : ℤ ↦ (z : ℚ) / (24 * 10240 ^ 2 * (10 ^ 15) ^ 2)) hMass
    simpa only [Int.cast_sum, Finset.sum_div, refined_pos_mass_numerator_eq, Int.cast_ofNat] using h
  rw [hInt, ← refined_pos_mass_numerator_eq 66559, refined_origin_mass_num]
  norm_num only [Int.cast_ofNat]

end

end PseudoPrime.PrimeTestBounds.MillerRabin
