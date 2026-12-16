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

/-! # Packed joint certificate on [991539, 996539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 18 packed cells from the specified valid prefix at 991539.
The exit prefix at 996539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch991539 :
    Segment Valid (sharpEstimate 0)
      ⟨991539, 991140935656725200, 991147608655976359, 1095517575725254, 1095530504794266⟩
      ⟨996539, 996077836842586904, 996084532522276670, 1102422326452684, 1102435268224133⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x4e92e609584bd064bcce3a8fd489224f1064bd0548440 18
  decide +kernel

/-- Weaken the sharp segment on [991539, 996539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch991539 :
    Segment Valid highEstimate
      ⟨991539, 991140935656725200, 991147608655976359, 1095517575725254, 1095530504794266⟩
      ⟨996539, 996077836842586904, 996084532522276670, 1102422326452684, 1102435268224133⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch991539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
