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

/-! # Packed joint certificate on [116539, 121539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 33 packed cells from the specified valid prefix at 116539.
The exit prefix at 121539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch116539 :
    Segment Valid (sharpEstimate 0)
      ⟨116539, 116486170396305392, 116487141911824128, 387405952542179, 387410641104636⟩
      ⟨121539, 121519610010896173, 121520601328614569, 395201187251517, 395205913841299⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      (0x2ca5344ba2bcae2309725ca322c801445c200a328ca322c7a1d08c28cdd28c79 +
        0xca25c7f25c9725c8b2 * 2 ^ 256)
      33
  decide +kernel

/-- Weaken the sharp segment on [116539, 121539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch116539 :
    Segment Valid highEstimate
      ⟨116539, 116486170396305392, 116487141911824128, 387405952542179, 387410641104636⟩
      ⟨121539, 121519610010896173, 121520601328614569, 395201187251517, 395205913841299⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch116539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
