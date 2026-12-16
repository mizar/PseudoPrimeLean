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

/-! # Packed joint certificate on [196539, 201539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 18 packed cells from the specified valid prefix at 196539.
The exit prefix at 201539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch196539 :
    Segment Valid (sharpEstimate 0)
      ⟨196539, 196526302637460001, 196527934662644933, 507973543428502, 507979627855476⟩
      ⟨201539, 201467683251723675, 201469340429682681, 507973543428502, 507979627855476⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x4bd3a41d1f40d1d3d53338d3d4ed03495544910042c99 18
  decide +kernel

/-- Weaken the sharp segment on [196539, 201539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch196539 :
    Segment Valid highEstimate
      ⟨196539, 196526302637460001, 196527934662644933, 507973543428502, 507979627855476⟩
      ⟨201539, 201467683251723675, 201469340429682681, 507973543428502, 507979627855476⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch196539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
