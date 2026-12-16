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

/-! # Packed joint certificate on [356539, 361539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 23 packed cells from the specified valid prefix at 356539.
The exit prefix at 361539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch356539 :
    Segment Valid (sharpEstimate 0)
      ⟨356539, 356781923285159961, 356784746846589057, 661644851080582, 661653167150248⟩
      ⟨361539, 361621228998278365, 361624100837074789, 678701384824462, 678709988403382⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0xdc3b50749cb338cfb38ce92cc8923c931f4831c4773bcf74f57f5fcb6 23
  decide +kernel

/-- Weaken the sharp segment on [356539, 361539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch356539 :
    Segment Valid highEstimate
      ⟨356539, 356781923285159961, 356784746846589057, 661644851080582, 661653167150248⟩
      ⟨361539, 361621228998278365, 361624100837074789, 678701384824462, 678709988403382⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch356539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
