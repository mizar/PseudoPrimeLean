/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineMassHorner
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedControlLookup
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedCoefficientProof
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedCoefficientReads
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedGuardedBlocks
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplinePackedTable
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineMassHorner
import all PseudoPrime.Analysis.IntegerIntervalComputed
import all PseudoPrime.Analysis.IntegerIntervals

/-! # Exact final Horner block for the refined mass -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The last sixteen cells use nineteen distinct coefficients, including the
three padded zeros. All four controls in a cell share this local table. -/
private noncomputable def tailRow (j : ℕ) : Analysis.IntegerInterval :=
  let A := refinedMassMomentA
  let B := refinedMassMomentB
  let C := refinedMassMomentC
  let D := refinedMassMomentD
  let (a, b, c, d) := refinedLocalControls (checkedCoeffTable 578541 19) 578541 j
  (((A.scale (refinedMassControl j a)).add (B.scale (refinedMassControl j b))).add
        (C.scale (refinedMassControl j c))).add
    (D.scale (refinedMassControl j d))

/-- Every row in the suffix uses the original four controls. The last
index is the right join of the preceding fifteen steps. -/
private theorem tail_row_eq (j : ℕ) (hlo : 578544 ≤ j) (hhi : j < 578544 + 16) :
    refinedMassRow refinedMassMomentA refinedMassMomentB refinedMassMomentC refinedMassMomentD j =
      tailRow j := by
  have h := refined_local_controls_eq (count := 15) hlo (Nat.le_of_lt_succ hhi) rfl rfl
  rw [checked_coeff_table_eq] at h
  rw [refinedMassRow, refined_spline_table_controls_eq, ← h]
  rfl

/-- A single Horner pass over the local rows gives the two exact endpoints.
The kernel checks the pair of signed integers against the recorded values. -/
private theorem horner_tail_interval :
    refinedMassBlock refinedMassScale refinedMassRatio tailRow 578544 16 ⟨0, 0⟩ =
      ⟨674134296245088165258395411865804686212051115851926322296991876,
        674134296245088165258395411865804686212625316803496945854322640⟩ := by
  have h : ∀ a b : Analysis.IntegerInterval, (a.lower, a.upper) = (b.lower, b.upper) → a = b :=
    fun ⟨a, b⟩ ⟨c, d⟩ h ↦ by
    cases h
    rfl
  apply h
  decide +kernel

public section

/-- The last sixteen Horner cells evaluate to the checked interval for the actual convolution. -/
theorem refined_horner_tail_exact :
    refinedMassGridBlock 578544 16 ⟨0, 0⟩ =
      ⟨674134296245088165258395411865804686212051115851926322296991876,
        674134296245088165258395411865804686212625316803496945854322640⟩ :=
  (refined_mass_block_congr refinedMassScale refinedMassRatio tail_row_eq ⟨0, 0⟩).trans
    horner_tail_interval

/-- Substitute the certified suffix interval into the remaining Horner
prefix, so the final sixteen rows need not be evaluated again. -/
theorem refined_horner_grid_reduce_to_prefix :
    refinedMassGridBlock 0 578560 ⟨0, 0⟩ =
      refinedMassGridBlock 0 578544
        ⟨674134296245088165258395411865804686212051115851926322296991876,
          674134296245088165258395411865804686212625316803496945854322640⟩ := by
  rw [show (578560 : ℕ) = 578544 + 16 from rfl, refined_mass_grid_block_append, Nat.zero_add,
    refined_horner_tail_exact]

end

end PseudoPrime.PrimeTestBounds.MillerRabin
