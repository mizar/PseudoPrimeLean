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

/-! # Packed joint certificate on [501539, 506539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 11 packed cells from the specified valid prefix at 501539.
The exit prefix at 506539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch501539 :
    Segment Valid (sharpEstimate 0)
      ⟨501539, 501714368223756912, 501717928766031837, 795176969632206, 795187111413169⟩
      ⟨506539, 506605502941265984, 506609079491755194, 801740825039943, 801750992042056⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x172665cb861e6795f26f991735b6 11
  decide +kernel

/-- Weaken the sharp segment on [501539, 506539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch501539 :
    Segment Valid highEstimate
      ⟨501539, 501714368223756912, 501717928766031837, 795176969632206, 795187111413169⟩
      ⟨506539, 506605502941265984, 506609079491755194, 801740825039943, 801750992042056⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch501539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
