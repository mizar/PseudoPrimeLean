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

/-! # Packed joint certificate on [71539, 76539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 29 packed cells from the specified valid prefix at 71539.
The exit prefix at 76539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch71539 :
    Segment Valid (sharpEstimate 0)
      ⟨71539, 71527462009707256, 71528092128377610, 306973203214881, 306976483863075⟩
      ⟨76539, 76516825709496550, 76517511241989268, 318170025089659, 318173836614825⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      (0xb0bf2f09c2d4ab33491288a72a09c214a82ccc92ccbe298b32a4b3324bf2f847 + 0xb229ca82 * 2 ^ 256) 29
  decide +kernel

/-- Weaken the sharp segment on [71539, 76539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch71539 :
    Segment Valid highEstimate
      ⟨71539, 71527462009707256, 71528092128377610, 306973203214881, 306976483863075⟩
      ⟨76539, 76516825709496550, 76517511241989268, 318170025089659, 318173836614825⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch71539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
