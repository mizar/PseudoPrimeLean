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

/-! # Packed joint certificate on [761539, 766539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 11 packed cells from the specified valid prefix at 761539.
The exit prefix at 766539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch761539 :
    Segment Valid (sharpEstimate 0)
      ⟨761539, 761395293678725090, 761400941553885399, 969323284128657, 969335329903535⟩
      ⟨766539, 766515860919167815, 766521545846317146, 969323284128657, 969335329903535⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x1e079d9561d7b6c5e76c5b084216 11
  decide +kernel

/-- Weaken the sharp segment on [761539, 766539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch761539 :
    Segment Valid highEstimate
      ⟨761539, 761395293678725090, 761400941553885399, 969323284128657, 969335329903535⟩
      ⟨766539, 766515860919167815, 766521545846317146, 969323284128657, 969335329903535⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch761539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
