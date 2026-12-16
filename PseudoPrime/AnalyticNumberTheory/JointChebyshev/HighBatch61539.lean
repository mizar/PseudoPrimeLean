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

/-! # Packed joint certificate on [61539, 66539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 34 packed cells from the specified valid prefix at 61539.
The exit prefix at 66539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch61539 :
    Segment Valid (sharpEstimate 0)
      ⟨61539, 61556418269392894, 61556951470195781, 285919808194029, 285922634206487⟩
      ⟨66539, 66492899855141710, 66493451560970070, 297687483794043, 297690390601889⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      (0xd8a52808f238961ec5923c952a4be2689a1e4781bc9b2108426ca72b4b921474 +
        0x1d07b29c831f48f2d4a72 * 2 ^ 256)
      34
  decide +kernel

/-- Weaken the sharp segment on [61539, 66539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch61539 :
    Segment Valid highEstimate
      ⟨61539, 61556418269392894, 61556951470195781, 285919808194029, 285922634206487⟩
      ⟨66539, 66492899855141710, 66493451560970070, 297687483794043, 297690390601889⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch61539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
