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

/-! # Packed joint certificate on [926539, 931539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 14 packed cells from the specified valid prefix at 926539.
The exit prefix at 931539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch926539 :
    Segment Valid (sharpEstimate 0)
      ⟨926539, 926922224503257658, 926928663976648094, 1061091242399709, 1061103934892325⟩
      ⟨931539, 931718142652967269, 931724610039269399, 1061091242399709, 1061103934892325⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x4593d61d5368d9d5fd995ad515fda380416 14
  decide +kernel

/-- Weaken the sharp segment on [926539, 931539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch926539 :
    Segment Valid highEstimate
      ⟨926539, 926922224503257658, 926928663976648094, 1061091242399709, 1061103934892325⟩
      ⟨931539, 931718142652967269, 931724610039269399, 1061091242399709, 1061103934892325⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch926539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
