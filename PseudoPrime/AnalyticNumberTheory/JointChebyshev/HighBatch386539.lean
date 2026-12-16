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

/-! # Packed joint certificate on [386539, 391539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 16 packed cells from the specified valid prefix at 386539.
The exit prefix at 391539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch386539 :
    Segment Valid (sharpEstimate 0)
      ⟨386539, 386530700350060504, 386533732838157433, 706946193682963, 706955425300522⟩
      ⟨391539, 391479310497839496, 391482367471610861, 712846090152676, 712855418220863⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x6d167605413d127434e74150146901505815d534 16
  decide +kernel

/-- Weaken the sharp segment on [386539, 391539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch386539 :
    Segment Valid highEstimate
      ⟨386539, 386530700350060504, 386533732838157433, 706946193682963, 706955425300522⟩
      ⟨391539, 391479310497839496, 391482367471610861, 712846090152676, 712855418220863⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch386539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
