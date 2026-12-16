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

/-! # Packed joint certificate on [836539, 841539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 10 packed cells from the specified valid prefix at 836539.
The exit prefix at 841539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch836539 :
    Segment Valid (sharpEstimate 0)
      ⟨836539, 836744205537533115, 836750279065628673, 1012022610967268, 1012035023523210⟩
      ⟨841539, 841613699477514666, 841619776629808475, 1012022610967268, 1012035023523210⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x669e78ce2d7a62d8e64b80d00 10
  decide +kernel

/-- Weaken the sharp segment on [836539, 841539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch836539 :
    Segment Valid highEstimate
      ⟨836539, 836744205537533115, 836750279065628673, 1012022610967268, 1012035023523210⟩
      ⟨841539, 841613699477514666, 841619776629808475, 1012022610967268, 1012035023523210⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch836539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
