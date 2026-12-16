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

/-! # Packed joint certificate on [166539, 171539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 34 packed cells from the specified valid prefix at 166539.
The exit prefix at 171539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch166539 :
    Segment Valid (sharpEstimate 0)
      ⟨166539, 166382984002285436, 166384385504926919, 464465800923861, 464471490629316⟩
      ⟨171539, 171372592019184065, 171374042348927662, 470479516074996, 470485208784114⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      (0x9c83240781ac6017c5f180531b05f148611ac6c20c78240bf2709c330c02a03e +
        0x21cbe334e43d5083c0cc2 * 2 ^ 256)
      34
  decide +kernel

/-- Weaken the sharp segment on [166539, 171539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch166539 :
    Segment Valid highEstimate
      ⟨166539, 166382984002285436, 166384385504926919, 464465800923861, 464471490629316⟩
      ⟨171539, 171372592019184065, 171374042348927662, 470479516074996, 470485208784114⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch166539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
