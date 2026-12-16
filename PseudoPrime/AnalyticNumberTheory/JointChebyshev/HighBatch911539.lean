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

/-! # Packed joint certificate on [911539, 916539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 11 packed cells from the specified valid prefix at 911539.
The exit prefix at 916539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch911539 :
    Segment Valid (sharpEstimate 0)
      ⟨911539, 911892214537799288, 911898596014063683, 1053082544590572, 1053095182829703⟩
      ⟨916539, 916673325082273885, 916679743113070684, 1057657255195228, 1057669947687839⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x136505275856172e818ce519ade2 11
  decide +kernel

/-- Weaken the sharp segment on [911539, 916539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch911539 :
    Segment Valid highEstimate
      ⟨911539, 911892214537799288, 911898596014063683, 1053082544590572, 1053095182829703⟩
      ⟨916539, 916673325082273885, 916679743113070684, 1057657255195228, 1057669947687839⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch911539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
