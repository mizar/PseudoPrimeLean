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

/-! # Packed joint certificate on [691539, 696539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 11 packed cells from the specified valid prefix at 691539.
The exit prefix at 696539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch691539 :
    Segment Valid (sharpEstimate 0)
      ⟨691539, 691312311202672969, 691317524145104807, 927716763830316, 927728395365848⟩
      ⟨696539, 696477191823668755, 696482419560906906, 927716763830316, 927728395365848⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x16e6f1e482dc9831e37c6198d06e 11
  decide +kernel

/-- Weaken the sharp segment on [691539, 696539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch691539 :
    Segment Valid highEstimate
      ⟨691539, 691312311202672969, 691317524145104807, 927716763830316, 927728395365848⟩
      ⟨696539, 696477191823668755, 696482419560906906, 927716763830316, 927728395365848⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch691539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
