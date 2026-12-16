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

/-! # Packed joint certificate on [756539, 761539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 17 packed cells from the specified valid prefix at 756539.
The exit prefix at 761539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch756539 :
    Segment Valid (sharpEstimate 0)
      ⟨756539, 756263657967447517, 756269295156134704, 969323284128657, 969335329903535⟩
      ⟨761539, 761395293678725090, 761400941553885399, 969323284128657, 969335329903535⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x15a548e543900360d7404f346d374396c5116057d66 17
  decide +kernel

/-- Weaken the sharp segment on [756539, 761539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch756539 :
    Segment Valid highEstimate
      ⟨756539, 756263657967447517, 756269295156134704, 969323284128657, 969335329903535⟩
      ⟨761539, 761395293678725090, 761400941553885399, 969323284128657, 969335329903535⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch756539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
