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

/-! # Packed joint certificate on [906539, 911539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 14 packed cells from the specified valid prefix at 906539.
The exit prefix at 911539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch906539 :
    Segment Valid (sharpEstimate 0)
      ⟨906539, 906603126071419620, 906609492378114731, 1046222929973740, 1046235522765251⟩
      ⟨911539, 911892214537799288, 911898596014063683, 1053082544590572, 1053095182829703⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x94205775bb585614250546d1354d7b444b0 14
  decide +kernel

/-- Weaken the sharp segment on [906539, 911539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch906539 :
    Segment Valid highEstimate
      ⟨906539, 906603126071419620, 906609492378114731, 1046222929973740, 1046235522765251⟩
      ⟨911539, 911892214537799288, 911898596014063683, 1053082544590572, 1053095182829703⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch906539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
