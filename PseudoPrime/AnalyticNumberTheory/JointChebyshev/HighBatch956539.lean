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

/-! # Packed joint certificate on [956539, 961539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 9 packed cells from the specified valid prefix at 956539.
The exit prefix at 961539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch956539 :
    Segment Valid (sharpEstimate 0)
      ⟨956539, 956516597372522837, 956523151516747531, 1081728253389386, 1081741038637830⟩
      ⟨961539, 961392508433358735, 961399078287689346, 1081728253389386, 1081741038637830⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x2a5976268d24f89a27785a6 9
  decide +kernel

/-- Weaken the sharp segment on [956539, 961539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch956539 :
    Segment Valid highEstimate
      ⟨956539, 956516597372522837, 956523151516747531, 1081728253389386, 1081741038637830⟩
      ⟨961539, 961392508433358735, 961399078287689346, 1081728253389386, 1081741038637830⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch956539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
