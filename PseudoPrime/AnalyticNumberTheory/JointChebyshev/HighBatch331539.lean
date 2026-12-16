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

/-! # Packed joint certificate on [331539, 336539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 21 packed cells from the specified valid prefix at 331539.
The exit prefix at 336539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch331539 :
    Segment Valid (sharpEstimate 0)
      ⟨331539, 331725008061551196, 331727639643786108, 642526791887481, 642534922671444⟩
      ⟨336539, 336666324708878478, 336669015912378774, 648884634152238, 648892766443253⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0xd432ccb39cd9434f93ecef314eb44d0d404e33a4f33d52747c8e 21
  decide +kernel

/-- Weaken the sharp segment on [331539, 336539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch331539 :
    Segment Valid highEstimate
      ⟨331539, 331725008061551196, 331727639643786108, 642526791887481, 642534922671444⟩
      ⟨336539, 336666324708878478, 336669015912378774, 648884634152238, 648892766443253⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch331539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
