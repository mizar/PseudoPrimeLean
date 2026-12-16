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

/-! # Packed joint certificate on [846539, 851539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 9 packed cells from the specified valid prefix at 846539.
The exit prefix at 851539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch846539 :
    Segment Valid (sharpEstimate 0)
      ⟨846539, 846587630139856280, 846593726294926399, 1018845896939750, 1018858338951882⟩
      ⟨851539, 851611514203447833, 851617658626068577, 1018845896939750, 1018858338951882⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x24c8b6798b64592e339c52c 9
  decide +kernel

/-- Weaken the sharp segment on [846539, 851539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch846539 :
    Segment Valid highEstimate
      ⟨846539, 846587630139856280, 846593726294926399, 1018845896939750, 1018858338951882⟩
      ⟨851539, 851611514203447833, 851617658626068577, 1018845896939750, 1018858338951882⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch846539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
