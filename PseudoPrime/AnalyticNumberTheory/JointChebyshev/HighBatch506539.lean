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

/-! # Packed joint certificate on [506539, 511539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 11 packed cells from the specified valid prefix at 506539.
The exit prefix at 511539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch506539 :
    Segment Valid (sharpEstimate 0)
      ⟨506539, 506605502941265984, 506609079491755194, 801740825039943, 801750992042056⟩
      ⟨511539, 511572547950454709, 511576138182946101, 801740825039943, 801750992042056⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x1a66d5f375e1777dcc701f77b4f2 11
  decide +kernel

/-- Weaken the sharp segment on [506539, 511539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch506539 :
    Segment Valid highEstimate
      ⟨506539, 506605502941265984, 506609079491755194, 801740825039943, 801750992042056⟩
      ⟨511539, 511572547950454709, 511576138182946101, 801740825039943, 801750992042056⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch506539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
