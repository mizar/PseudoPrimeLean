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

/-! # Packed joint certificate on [616539, 621539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 22 packed cells from the specified valid prefix at 616539.
The exit prefix at 621539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch616539 :
    Segment Valid (sharpEstimate 0)
      ⟨616539, 616861142645614799, 616865721992786208, 874112115045486, 874123170639620⟩
      ⟨621539, 621815422073023980, 621820085293590167, 880780343275270, 880791406190584⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x3e0ed344a32c48f214ab37cb8318f53a4f5495354950d3c4ef44cfa 22
  decide +kernel

/-- Weaken the sharp segment on [616539, 621539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch616539 :
    Segment Valid highEstimate
      ⟨616539, 616861142645614799, 616865721992786208, 874112115045486, 874123170639620⟩
      ⟨621539, 621815422073023980, 621820085293590167, 880780343275270, 880791406190584⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch616539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
