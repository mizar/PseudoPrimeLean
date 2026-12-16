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

/-! # Packed joint certificate on [641539, 646539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 17 packed cells from the specified valid prefix at 641539.
The exit prefix at 646539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch641539 :
    Segment Valid (sharpEstimate 0)
      ⟨641539, 641335004472386096, 641339831537883740, 887461196452993, 887472396843589⟩
      ⟨646539, 646310721377617524, 646315561248544874, 887461196452993, 887472396843589⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x1705d9833f4fd42cd438cd5354fe4cd685a1695d4c9 17
  decide +kernel

/-- Weaken the sharp segment on [641539, 646539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch641539 :
    Segment Valid highEstimate
      ⟨641539, 641335004472386096, 641339831537883740, 887461196452993, 887472396843589⟩
      ⟨646539, 646310721377617524, 646315561248544874, 887461196452993, 887472396843589⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch641539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
