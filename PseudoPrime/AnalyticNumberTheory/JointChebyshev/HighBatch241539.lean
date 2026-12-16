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

/-! # Packed joint certificate on [241539, 246539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 16 packed cells from the specified valid prefix at 241539.
The exit prefix at 246539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch241539 :
    Segment Valid (sharpEstimate 0)
      ⟨241539, 241459179626994363, 241461027353903130, 565367520318279, 565374043686911⟩
      ⟨246539, 246507999558840910, 246509865452694879, 565367520318279, 565374043686911⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x4392956d4e5692943d434411c4c57351d5b56cf6 16
  decide +kernel

/-- Weaken the sharp segment on [241539, 246539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch241539 :
    Segment Valid highEstimate
      ⟨241539, 241459179626994363, 241461027353903130, 565367520318279, 565374043686911⟩
      ⟨246539, 246507999558840910, 246509865452694879, 565367520318279, 565374043686911⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch241539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
