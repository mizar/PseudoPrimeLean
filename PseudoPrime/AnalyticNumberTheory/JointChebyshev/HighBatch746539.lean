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

/-! # Packed joint certificate on [746539, 751539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 17 packed cells from the specified valid prefix at 746539.
The exit prefix at 751539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch746539 :
    Segment Valid (sharpEstimate 0)
      ⟨746539, 746305661307613763, 746311216772775337, 969323284128657, 969335329903535⟩
      ⟨751539, 751242872242326510, 751248475187821155, 969323284128657, 969335329903535⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x1805451b4a53643900439515b136511443cd1b40087 17
  decide +kernel

/-- Weaken the sharp segment on [746539, 751539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch746539 :
    Segment Valid highEstimate
      ⟨746539, 746305661307613763, 746311216772775337, 969323284128657, 969335329903535⟩
      ⟨751539, 751242872242326510, 751248475187821155, 969323284128657, 969335329903535⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch746539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
