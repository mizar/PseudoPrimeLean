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

/-! # Packed joint certificate on [621539, 626539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 16 packed cells from the specified valid prefix at 621539.
The exit prefix at 626539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch621539 :
    Segment Valid (sharpEstimate 0)
      ⟨621539, 621815422073023980, 621820085293590167, 880780343275270, 880791406190584⟩
      ⟨626539, 626619218107783773, 626623909829185081, 880780343275270, 880791406190584⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x491274951d4cd6d5653f465133cd3d5456b61516 16
  decide +kernel

/-- Weaken the sharp segment on [621539, 626539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch621539 :
    Segment Valid highEstimate
      ⟨621539, 621815422073023980, 621820085293590167, 880780343275270, 880791406190584⟩
      ⟨626539, 626619218107783773, 626623909829185081, 880780343275270, 880791406190584⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch621539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
