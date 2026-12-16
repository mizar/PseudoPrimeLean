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

/-! # Packed joint certificate on [121539, 126539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 21 packed cells from the specified valid prefix at 121539.
The exit prefix at 126539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch121539 :
    Segment Valid (sharpEstimate 0)
      ⟨121539, 121519610010896173, 121520601328614569, 395201187251517, 395205913841299⟩
      ⟨126539, 126551028502105041, 126552040056599293, 406922726210478, 406927562467084⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0xe53a4cc3ccf83ecfb378de3ad0236d0936d043d901378e03cce4 21
  decide +kernel

/-- Weaken the sharp segment on [121539, 126539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch121539 :
    Segment Valid highEstimate
      ⟨121539, 121519610010896173, 121520601328614569, 395201187251517, 395205913841299⟩
      ⟨126539, 126551028502105041, 126552040056599293, 406922726210478, 406927562467084⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch121539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
