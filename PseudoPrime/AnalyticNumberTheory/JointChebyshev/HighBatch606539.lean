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

/-! # Packed joint certificate on [606539, 611539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 14 packed cells from the specified valid prefix at 606539.
The exit prefix at 611539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch606539 :
    Segment Valid (sharpEstimate 0)
      ⟨606539, 606655141633597232, 606659682153251639, 874112115045486, 874123170639620⟩
      ⟨611539, 611703256604477877, 611707802194096507, 874112115045486, 874123170639620⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x6a953675976157955d2344d7f6153350546 14
  decide +kernel

/-- Weaken the sharp segment on [606539, 611539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch606539 :
    Segment Valid highEstimate
      ⟨606539, 606655141633597232, 606659682153251639, 874112115045486, 874123170639620⟩
      ⟨611539, 611703256604477877, 611707802194096507, 874112115045486, 874123170639620⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch606539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
