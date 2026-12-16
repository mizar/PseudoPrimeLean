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

/-! # Packed joint certificate on [986539, 991539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 15 packed cells from the specified valid prefix at 986539.
The exit prefix at 991539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch986539 :
    Segment Valid (sharpEstimate 0)
      ⟨986539, 986240342261767815, 986247008254562085, 1095517575725254, 1095530504794266⟩
      ⟨991539, 991140935656725200, 991147608655976359, 1095517575725254, 1095530504794266⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x19b755c6599746095844cf844d215992f5d047 15
  decide +kernel

/-- Weaken the sharp segment on [986539, 991539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch986539 :
    Segment Valid highEstimate
      ⟨986539, 986240342261767815, 986247008254562085, 1095517575725254, 1095530504794266⟩
      ⟨991539, 991140935656725200, 991147608655976359, 1095517575725254, 1095530504794266⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch986539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
