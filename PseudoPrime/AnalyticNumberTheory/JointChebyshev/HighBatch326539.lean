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

/-! # Packed joint certificate on [326539, 331539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 21 packed cells from the specified valid prefix at 326539.
The exit prefix at 331539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch326539 :
    Segment Valid (sharpEstimate 0)
      ⟨326539, 326618065632642258, 326620662106426693, 642526791887481, 642534922671444⟩
      ⟨331539, 331725008061551196, 331727639643786108, 642526791887481, 642534922671444⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x142525173a4b532ce93ed01444eb434ff394d13e4df3bce73c426 21
  decide +kernel

/-- Weaken the sharp segment on [326539, 331539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch326539 :
    Segment Valid highEstimate
      ⟨326539, 326618065632642258, 326620662106426693, 642526791887481, 642534922671444⟩
      ⟨331539, 331725008061551196, 331727639643786108, 642526791887481, 642534922671444⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch326539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
