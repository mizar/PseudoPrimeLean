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

/-! # Packed joint certificate on [851539, 856539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 9 packed cells from the specified valid prefix at 851539.
The exit prefix at 856539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch851539 :
    Segment Valid (sharpEstimate 0)
      ⟨851539, 851611514203447833, 851617658626068577, 1018845896939750, 1018858338951882⟩
      ⟨856539, 856500997878603721, 856507149722914125, 1018845896939750, 1018858338951882⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x262a069c9ca7499a4b92420 9
  decide +kernel

/-- Weaken the sharp segment on [851539, 856539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch851539 :
    Segment Valid highEstimate
      ⟨851539, 851611514203447833, 851617658626068577, 1018845896939750, 1018858338951882⟩
      ⟨856539, 856500997878603721, 856507149722914125, 1018845896939750, 1018858338951882⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch851539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
