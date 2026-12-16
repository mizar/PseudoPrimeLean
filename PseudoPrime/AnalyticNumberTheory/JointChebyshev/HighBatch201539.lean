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

/-! # Packed joint certificate on [201539, 206539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 20 packed cells from the specified valid prefix at 201539.
The exit prefix at 206539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch201539 :
    Segment Valid (sharpEstimate 0)
      ⟨201539, 201467683251723675, 201469340429682681, 507973543428502, 507979627855476⟩
      ⟨206539, 206527250279922435, 206528931783278320, 518158103756435, 518164190674656⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x3e5144e53f491313cd0d3fd1933cf43ccd039d043d0e840035 20
  decide +kernel

/-- Weaken the sharp segment on [201539, 206539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch201539 :
    Segment Valid highEstimate
      ⟨201539, 201467683251723675, 201469340429682681, 507973543428502, 507979627855476⟩
      ⟨206539, 206527250279922435, 206528931783278320, 518158103756435, 518164190674656⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch201539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
