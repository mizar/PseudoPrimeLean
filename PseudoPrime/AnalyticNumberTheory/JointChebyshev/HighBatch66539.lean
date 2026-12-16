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

/-! # Packed joint certificate on [66539, 71539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 43 packed cells from the specified valid prefix at 66539.
The exit prefix at 71539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch66539 :
    Segment Valid (sharpEstimate 0)
      ⟨66539, 66492899855141710, 66493451560970070, 297687483794043, 297690390601889⟩
      ⟨71539, 71527462009707256, 71528092128377610, 306973203214881, 306976483863075⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      (0xe88a1bc9b10842108420dc2c108371345918c5918c6418c4e15c651e87a19079 +
        0x891e8842148e2449b2f0a426cb92dc9026c8526c881 * 2 ^ 256)
      43
  decide +kernel

/-- Weaken the sharp segment on [66539, 71539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch66539 :
    Segment Valid highEstimate
      ⟨66539, 66492899855141710, 66493451560970070, 297687483794043, 297690390601889⟩
      ⟨71539, 71527462009707256, 71528092128377610, 306973203214881, 306976483863075⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch66539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
