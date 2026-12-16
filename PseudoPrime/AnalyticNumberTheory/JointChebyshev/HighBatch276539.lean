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

/-! # Packed joint certificate on [276539, 281539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 15 packed cells from the specified valid prefix at 276539.
The exit prefix at 281539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch276539 :
    Segment Valid (sharpEstimate 0)
      ⟨276539, 276639038602592967, 276641116711717283, 597241636923204, 597248712664322⟩
      ⟨281539, 281532440907291208, 281534577313136198, 600377131139129, 600384206880252⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x11a445395255961d4951d9d5456e5e149534f2 15
  decide +kernel

/-- Weaken the sharp segment on [276539, 281539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch276539 :
    Segment Valid highEstimate
      ⟨276539, 276639038602592967, 276641116711717283, 597241636923204, 597248712664322⟩
      ⟨281539, 281532440907291208, 281534577313136198, 600377131139129, 600384206880252⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch276539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
