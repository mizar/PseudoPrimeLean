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

/-! # Packed joint certificate on [726539, 731539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 9 packed cells from the specified valid prefix at 726539.
The exit prefix at 731539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch726539 :
    Segment Valid (sharpEstimate 0)
      ⟨726539, 726568256142213967, 726573694285358171, 942304906054199, 942316637549039⟩
      ⟨731539, 731529303067427572, 731534765250192739, 949053665533654, 949065414411248⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x21a8a6739263583e779197f 9
  decide +kernel

/-- Weaken the sharp segment on [726539, 731539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch726539 :
    Segment Valid highEstimate
      ⟨726539, 726568256142213967, 726573694285358171, 942304906054199, 942316637549039⟩
      ⟨731539, 731529303067427572, 731534765250192739, 949053665533654, 949065414411248⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch726539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
