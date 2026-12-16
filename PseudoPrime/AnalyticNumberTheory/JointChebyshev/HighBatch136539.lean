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

/-! # Packed joint certificate on [136539, 141539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 27 packed cells from the specified valid prefix at 136539.
The exit prefix at 141539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch136539 :
    Segment Valid (sharpEstimate 0)
      ⟨136539, 136620934511478539, 136622021341265911, 422348991608372, 422354214641944⟩
      ⟨141539, 141624410084419827, 141625553194246354, 428270569200360, 428275884536636⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      (0xa4bf2dca92cccb384c12e4992bcad3bcd735cdd384df30cb929c9d2f48b2cc28 + 0xba2 * 2 ^ 256) 27
  decide +kernel

/-- Weaken the sharp segment on [136539, 141539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch136539 :
    Segment Valid highEstimate
      ⟨136539, 136620934511478539, 136622021341265911, 422348991608372, 422354214641944⟩
      ⟨141539, 141624410084419827, 141625553194246354, 428270569200360, 428275884536636⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch136539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
