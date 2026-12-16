/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.JointChebyshev.JointSharpTypes
import all PseudoPrime.AnalyticNumberTheory.JointChebyshev.EventReplay
import all PseudoPrime.AnalyticNumberTheory.JointChebyshev.PackedEventReplay
import all PseudoPrime.AnalyticNumberTheory.JointChebyshev.JointSharpReplay
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.JointPackedMask
import Mathlib.Tactic.NormNum

/-! # Packed joint certificate on [171539, 176539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 35 packed cells from the specified valid prefix at 171539.
The exit prefix at 176539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch171539 :
    Segment Valid (sharpEstimate 0)
      ⟨171539, 171372592019184065, 171374042348927662, 470479516074996, 470485208784114⟩
      ⟨176539, 176458855475595456, 176460348802168409, 476517386870567, 476523105582838⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      (0x30cc270a82a4b42d0c02d0c02a49c1805f150350c03b0ec3c11c54180782408d +
        0x8d2a0a826ca8300b43c4c03 * 2 ^ 256)
      35
  decide +kernel

/-- Weaken the sharp segment on [171539, 176539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch171539 :
    Segment Valid highEstimate
      ⟨171539, 171372592019184065, 171374042348927662, 470479516074996, 470485208784114⟩
      ⟨176539, 176458855475595456, 176460348802168409, 476517386870567, 476523105582838⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch171539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
