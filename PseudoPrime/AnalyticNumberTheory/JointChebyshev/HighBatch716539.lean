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

/-! # Packed joint certificate on [716539, 721539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 10 packed cells from the specified valid prefix at 716539.
The exit prefix at 721539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch716539 :
    Segment Valid (sharpEstimate 0)
      ⟨716539, 716572739177339342, 716578109465859762, 942304906054199, 942316637549039⟩
      ⟨721539, 721508536774991476, 721513970640436545, 942304906054199, 942316637549039⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x8e24b99dc9795e56f1ae729cd 10
  decide +kernel

/-- Weaken the sharp segment on [716539, 721539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch716539 :
    Segment Valid highEstimate
      ⟨716539, 716572739177339342, 716578109465859762, 942304906054199, 942316637549039⟩
      ⟨721539, 721508536774991476, 721513970640436545, 942304906054199, 942316637549039⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch716539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
