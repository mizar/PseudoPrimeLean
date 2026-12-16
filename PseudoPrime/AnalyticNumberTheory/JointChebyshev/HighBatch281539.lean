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

/-! # Packed joint certificate on [281539, 286539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 17 packed cells from the specified valid prefix at 281539.
The exit prefix at 286539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch281539 :
    Segment Valid (sharpEstimate 0)
      ⟨281539, 281532440907291208, 281534577313136198, 600377131139129, 600384206880252⟩
      ⟨286539, 286555084003313897, 286557302212596025, 600377131139129, 600384206880252⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x1243fd1f4b5253b5695dd3f504e340d07475336b4ac 17
  decide +kernel

/-- Weaken the sharp segment on [281539, 286539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch281539 :
    Segment Valid highEstimate
      ⟨281539, 281532440907291208, 281534577313136198, 600377131139129, 600384206880252⟩
      ⟨286539, 286555084003313897, 286557302212596025, 600377131139129, 600384206880252⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch281539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
