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

/-! # Packed joint certificate on [646539, 651539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 13 packed cells from the specified valid prefix at 646539.
The exit prefix at 651539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch646539 :
    Segment Valid (sharpEstimate 0)
      ⟨646539, 646310721377617524, 646315561248544874, 887461196452993, 887472396843589⟩
      ⟨651539, 651316027203783601, 651320913964596621, 887461196452993, 887472396843589⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x15a501695d99e781696459e8257653520 13
  decide +kernel

/-- Weaken the sharp segment on [646539, 651539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch646539 :
    Segment Valid highEstimate
      ⟨646539, 646310721377617524, 646315561248544874, 887461196452993, 887472396843589⟩
      ⟨651539, 651316027203783601, 651320913964596621, 887461196452993, 887472396843589⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch646539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
