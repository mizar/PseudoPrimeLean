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

/-! # Packed joint certificate on [861539, 866539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 9 packed cells from the specified valid prefix at 861539.
The exit prefix at 866539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch861539 :
    Segment Valid (sharpEstimate 0)
      ⟨861539, 861460856494600496, 861467021221729155, 1018845896939750, 1018858338951882⟩
      ⟨866539, 866648357554937652, 866654560527808931, 1025680005678137, 1025692448270876⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x2497d20dae63f8fe3d76de6 9
  decide +kernel

/-- Weaken the sharp segment on [861539, 866539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch861539 :
    Segment Valid highEstimate
      ⟨861539, 861460856494600496, 861467021221729155, 1018845896939750, 1018858338951882⟩
      ⟨866539, 866648357554937652, 866654560527808931, 1025680005678137, 1025692448270876⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch861539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
