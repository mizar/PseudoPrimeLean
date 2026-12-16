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

/-! # Packed joint certificate on [141539, 146539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 25 packed cells from the specified valid prefix at 141539.
The exit prefix at 146539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch141539 :
    Segment Valid (sharpEstimate 0)
      ⟨141539, 141624410084419827, 141625553194246354, 428270569200360, 428275884536636⟩
      ⟨146539, 146524007745593682, 146525211438669482, 434208105237132, 434213452403432⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x941e4811dc7921cb526cb326cf940cd73ed193e1043e8f9350d63e4ed40066 25
  decide +kernel

/-- Weaken the sharp segment on [141539, 146539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch141539 :
    Segment Valid highEstimate
      ⟨141539, 141624410084419827, 141625553194246354, 428270569200360, 428275884536636⟩
      ⟨146539, 146524007745593682, 146525211438669482, 434208105237132, 434213452403432⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch141539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
