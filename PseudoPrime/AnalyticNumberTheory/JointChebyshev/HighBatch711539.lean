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

/-! # Packed joint certificate on [711539, 716539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 10 packed cells from the specified valid prefix at 711539.
The exit prefix at 716539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch711539 :
    Segment Valid (sharpEstimate 0)
      ⟨711539, 711639544889051334, 711644881009029805, 942304906054199, 942316637549039⟩
      ⟨716539, 716572739177339342, 716578109465859762, 942304906054199, 942316637549039⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x6a9df77da977e858ae4182d92 10
  decide +kernel

/-- Weaken the sharp segment on [711539, 716539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch711539 :
    Segment Valid highEstimate
      ⟨711539, 711639544889051334, 711644881009029805, 942304906054199, 942316637549039⟩
      ⟨716539, 716572739177339342, 716578109465859762, 942304906054199, 942316637549039⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch711539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
