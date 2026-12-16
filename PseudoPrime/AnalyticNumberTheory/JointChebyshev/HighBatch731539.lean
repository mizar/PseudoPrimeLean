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

/-! # Packed joint certificate on [731539, 736539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 10 packed cells from the specified valid prefix at 731539.
The exit prefix at 736539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch731539 :
    Segment Valid (sharpEstimate 0)
      ⟨731539, 731529303067427572, 731534765250192739, 949053665533654, 949065414411248⟩
      ⟨736539, 736654950214771859, 736660476226230268, 955807103056896, 955818908254589⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x8b24f95e5192e4d6b5f97045c 10
  decide +kernel

/-- Weaken the sharp segment on [731539, 736539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch731539 :
    Segment Valid highEstimate
      ⟨731539, 731529303067427572, 731534765250192739, 949053665533654, 949065414411248⟩
      ⟨736539, 736654950214771859, 736660476226230268, 955807103056896, 955818908254589⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch731539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
