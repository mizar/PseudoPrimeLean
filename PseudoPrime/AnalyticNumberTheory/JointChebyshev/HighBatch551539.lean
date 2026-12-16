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

/-! # Packed joint certificate on [551539, 556539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 10 packed cells from the specified valid prefix at 551539.
The exit prefix at 556539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch551539 :
    Segment Valid (sharpEstimate 0)
      ⟨551539, 551519086700785211, 551522980868759895, 829901810531116, 829912423093115⟩
      ⟨556539, 556405675189643609, 556409682461398322, 836512506291081, 836523164081411⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x7aa257f1f682e1574e4176d6e 10
  decide +kernel

/-- Weaken the sharp segment on [551539, 556539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch551539 :
    Segment Valid highEstimate
      ⟨551539, 551519086700785211, 551522980868759895, 829901810531116, 829912423093115⟩
      ⟨556539, 556405675189643609, 556409682461398322, 836512506291081, 836523164081411⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch551539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
