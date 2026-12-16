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

/-! # Packed joint certificate on [206539, 211539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 22 packed cells from the specified valid prefix at 206539.
The exit prefix at 211539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch206539 :
    Segment Valid (sharpEstimate 0)
      ⟨206539, 206527250279922435, 206528931783278320, 518158103756435, 518164190674656⟩
      ⟨211539, 211690773014747110, 211692481446359927, 524282787143811, 524288876466628⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x4e0f43d101525194751f53d01404dd3ac9f244812e4bb2949d234a6 22
  decide +kernel

/-- Weaken the sharp segment on [206539, 211539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch206539 :
    Segment Valid highEstimate
      ⟨206539, 206527250279922435, 206528931783278320, 518158103756435, 518164190674656⟩
      ⟨211539, 211690773014747110, 211692481446359927, 524282787143811, 524288876466628⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch206539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
