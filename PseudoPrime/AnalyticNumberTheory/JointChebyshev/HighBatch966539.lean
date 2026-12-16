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

/-! # Packed joint certificate on [966539, 971539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 8 packed cells from the specified valid prefix at 966539.
The exit prefix at 971539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch966539 :
    Segment Valid (sharpEstimate 0)
      ⟨966539, 966566468497449366, 966573077998451939, 1088618862387204, 1088631673355392⟩
      ⟨971539, 971597689847870591, 971604302142994180, 1088618862387204, 1088631673355392⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0xb6a42942a39e66b9ea13 8
  decide +kernel

/-- Weaken the sharp segment on [966539, 971539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch966539 :
    Segment Valid highEstimate
      ⟨966539, 966566468497449366, 966573077998451939, 1088618862387204, 1088631673355392⟩
      ⟨971539, 971597689847870591, 971604302142994180, 1088618862387204, 1088631673355392⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch966539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
