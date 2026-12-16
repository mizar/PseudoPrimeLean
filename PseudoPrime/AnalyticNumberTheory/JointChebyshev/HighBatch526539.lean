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

/-! # Packed joint certificate on [526539, 531539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 19 packed cells from the specified valid prefix at 526539.
The exit prefix at 531539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch526539 :
    Segment Valid (sharpEstimate 0)
      ⟨526539, 526766214191606998, 526769855324902447, 809011830404582, 809022224396958⟩
      ⟨531539, 531702746726333935, 531706404388295137, 816699368866669, 816709810119861⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0xda32cd736ce3435094c5494bd214ad31495114250d3e4ba 19
  decide +kernel

/-- Weaken the sharp segment on [526539, 531539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch526539 :
    Segment Valid highEstimate
      ⟨526539, 526766214191606998, 526769855324902447, 809011830404582, 809022224396958⟩
      ⟨531539, 531702746726333935, 531706404388295137, 816699368866669, 816709810119861⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch526539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
