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

/-! # Packed joint certificate on [591539, 596539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 12 packed cells from the specified valid prefix at 591539.
The exit prefix at 596539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch591539 :
    Segment Valid (sharpEstimate 0)
      ⟨591539, 591589524179017132, 591593905744761192, 867461836088443, 867472870489804⟩
      ⟨596539, 596668087217080912, 596672479552492739, 867461836088443, 867472870489804⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x889fd765a3775c36cd57505ab554f6 12
  decide +kernel

/-- Weaken the sharp segment on [591539, 596539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch591539 :
    Segment Valid highEstimate
      ⟨591539, 591589524179017132, 591593905744761192, 867461836088443, 867472870489804⟩
      ⟨596539, 596668087217080912, 596672479552492739, 867461836088443, 867472870489804⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch591539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
