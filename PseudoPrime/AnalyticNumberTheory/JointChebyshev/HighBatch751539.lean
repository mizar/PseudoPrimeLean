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

/-! # Packed joint certificate on [751539, 756539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 14 packed cells from the specified valid prefix at 751539.
The exit prefix at 756539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch751539 :
    Segment Valid (sharpEstimate 0)
      ⟨751539, 751242872242326510, 751248475187821155, 969323284128657, 969335329903535⟩
      ⟨756539, 756263657967447517, 756269295156134704, 969323284128657, 969335329903535⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x50d6d6557a61d2954551731966f5be62004 14
  decide +kernel

/-- Weaken the sharp segment on [751539, 756539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch751539 :
    Segment Valid highEstimate
      ⟨751539, 751242872242326510, 751248475187821155, 969323284128657, 969335329903535⟩
      ⟨756539, 756263657967447517, 756269295156134704, 969323284128657, 969335329903535⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch751539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
