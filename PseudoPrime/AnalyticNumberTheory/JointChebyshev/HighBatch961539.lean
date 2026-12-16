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

/-! # Packed joint certificate on [961539, 966539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 8 packed cells from the specified valid prefix at 961539.
The exit prefix at 966539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch961539 :
    Segment Valid (sharpEstimate 0)
      ⟨961539, 961392508433358735, 961399078287689346, 1081728253389386, 1081741038637830⟩
      ⟨966539, 966566468497449366, 966573077998451939, 1088618862387204, 1088631673355392⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x8aaafa22b0a5693b6d6c 8
  decide +kernel

/-- Weaken the sharp segment on [961539, 966539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch961539 :
    Segment Valid highEstimate
      ⟨961539, 961392508433358735, 961399078287689346, 1081728253389386, 1081741038637830⟩
      ⟨966539, 966566468497449366, 966573077998451939, 1088618862387204, 1088631673355392⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch961539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
