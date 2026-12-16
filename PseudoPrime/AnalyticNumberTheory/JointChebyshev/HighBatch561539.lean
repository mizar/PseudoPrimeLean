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

/-! # Packed joint certificate on [561539, 566539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 12 packed cells from the specified valid prefix at 561539.
The exit prefix at 566539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch561539 :
    Segment Valid (sharpEstimate 0)
      ⟨561539, 561513965587696661, 561517999202475834, 836512506291081, 836523164081411⟩
      ⟨566539, 566367486898526859, 566371550732653198, 843133909163522, 843144774634924⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x7f98d665cf73d7f619c1635b46d0ff 12
  decide +kernel

/-- Weaken the sharp segment on [561539, 566539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch561539 :
    Segment Valid highEstimate
      ⟨561539, 561513965587696661, 561517999202475834, 836512506291081, 836523164081411⟩
      ⟨566539, 566367486898526859, 566371550732653198, 843133909163522, 843144774634924⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch561539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
