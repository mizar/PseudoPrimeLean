/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortSummary
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortPageSum
import all PseudoPrime.PrimeTestBounds.MillerRabin.PackedBlockProduct
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortSummary
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortPowers
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMask
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortEnumeration
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.JointPackedMask
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis4096

/-! # Certified endpoint weights for the direct prime-power sum -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Split the weights of the first 4096 odd slots with the original
offset 22133. No column larger than 1024 knots is needed in the check. -/
private def firstPages (d : ℕ) : List ℤ :=
  meshPageSum (slots 12 0) (fun j ↦ directRecord (1001 + 2 * (0 + j)) 1) d

/-- Formal weight integer for the first odd batch. All actual projections
use the global pages of this batch, without creating the shifted integer. -/
def meshWeights00 : ℤ :=
  blockEval meshPageBase (firstPages 22133)

/-- The guard sum and error allowance determine all scalar entries.
A valid origin puts each live slot among the 38721 knots. -/
private theorem first_slots (d : ℕ)
    (h :
      (∑ j ∈ slots 12 0, (directRecord (1001 + 2 * (0 + j)) 1).cost d 38721) =
          25442947217389593838247 ∧
        (∑ j ∈ slots 12 0, ((directRecord (1001 + 2 * (0 + j)) 1).err : ℤ)) = 2013137852) :
    slotSummary 12 0 d =
      (25442947217389593838247, blockEval meshPageBase (firstPages d), 2013137852) := by
  rw [slots_eq]
  exact
    mesh_summary_pages (slots 12 0) (fun j ↦ directRecord (1001 + 2 * (0 + j)) 1) d (by decide) h

/-- Verify the live records and both endpoint locations for batch zero.
The small guard sum allows translation back to the global origin. -/
theorem mesh_weights_00 :
    slotSummary 12 0 0 =
      shiftSummary 22133 (25442947217389593838247, meshWeights00, 2013137852) := by
  have h := first_slots 22133 (by decide +kernel)
  rw [slot_summary_shift 12 0 22133
      (by
        rw [h]; decide),
    h]
  rfl

/-- The same global sum computed at offset zero gives page-aligned
weights, with no multiplication by a 22133-digit power. -/
private theorem first_pages_eq :
    blockEval meshPageBase (firstPages 0) = meshWeights00 * (2 ^ 96 : ℤ) ^ 22133 := by
  have h := first_slots 0 (by decide +kernel)
  have he := congrArg (fun x : ℤ × ℤ × ℤ ↦ x.2.1) (h.symm.trans mesh_weights_00)
  dsimp only [shiftSummary] at he
  exact he

end PseudoPrime.PrimeTestBounds.MillerRabin
