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

/-! # Packed joint certificate on [556539, 561539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 11 packed cells from the specified valid prefix at 556539.
The exit prefix at 561539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch556539 :
    Segment Valid (sharpEstimate 0)
      ⟨556539, 556405675189643609, 556409682461398322, 836512506291081, 836523164081411⟩
      ⟨561539, 561513965587696661, 561517999202475834, 836512506291081, 836523164081411⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x190841db77199709a673de96e5b4 11
  decide +kernel

/-- Weaken the sharp segment on [556539, 561539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch556539 :
    Segment Valid highEstimate
      ⟨556539, 556405675189643609, 556409682461398322, 836512506291081, 836523164081411⟩
      ⟨561539, 561513965587696661, 561517999202475834, 836512506291081, 836523164081411⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch556539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
