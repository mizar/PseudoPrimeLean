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

/-! # Packed joint certificate on [921539, 926539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 13 packed cells from the specified valid prefix at 921539.
The exit prefix at 926539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch921539 :
    Segment Valid (sharpEstimate 0)
      ⟨921539, 921671437706796767, 921677866978525237, 1057657255195228, 1057669947687839⟩
      ⟨926539, 926922224503257658, 926928663976648094, 1061091242399709, 1061103934892325⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x20e7b63f735b571d794f5375252b4c466 13
  decide +kernel

/-- Weaken the sharp segment on [921539, 926539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch921539 :
    Segment Valid highEstimate
      ⟨921539, 921671437706796767, 921677866978525237, 1057657255195228, 1057669947687839⟩
      ⟨926539, 926922224503257658, 926928663976648094, 1061091242399709, 1061103934892325⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch921539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
