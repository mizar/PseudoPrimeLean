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

/-! # Packed joint certificate on [601539, 606539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 13 packed cells from the specified valid prefix at 601539.
The exit prefix at 606539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch601539 :
    Segment Valid (sharpEstimate 0)
      ⟨601539, 601650083532281086, 601654522595905655, 874112115045486, 874123170639620⟩
      ⟨606539, 606655141633597232, 606659682153251639, 874112115045486, 874123170639620⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x1e85f56959da759d9165d816158565cee 13
  decide +kernel

/-- Weaken the sharp segment on [601539, 606539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch601539 :
    Segment Valid highEstimate
      ⟨601539, 601650083532281086, 601654522595905655, 874112115045486, 874123170639620⟩
      ⟨606539, 606655141633597232, 606659682153251639, 874112115045486, 874123170639620⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch601539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
