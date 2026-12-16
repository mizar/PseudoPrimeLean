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

/-! # Packed joint certificate on [696539, 701539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 11 packed cells from the specified valid prefix at 696539.
The exit prefix at 701539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch696539 :
    Segment Valid (sharpEstimate 0)
      ⟨696539, 696477191823668755, 696482419560906906, 927716763830316, 927728395365848⟩
      ⟨701539, 701362245240628828, 701367519381235723, 927716763830316, 927728395365848⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x21689e507fa1a721d75e1a064c8e 11
  decide +kernel

/-- Weaken the sharp segment on [696539, 701539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch696539 :
    Segment Valid highEstimate
      ⟨696539, 696477191823668755, 696482419560906906, 927716763830316, 927728395365848⟩
      ⟨701539, 701362245240628828, 701367519381235723, 927716763830316, 927728395365848⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch696539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
