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

/-! # Packed joint certificate on [566539, 571539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 14 packed cells from the specified valid prefix at 566539.
The exit prefix at 571539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch566539 :
    Segment Valid (sharpEstimate 0)
      ⟨566539, 566367486898526859, 566371550732653198, 843133909163522, 843144774634924⟩
      ⟨571539, 571416396792137200, 571420550315734517, 843133909163522, 843144774634924⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x5ed80529234f58c4c1165610855da8709e2 14
  decide +kernel

/-- Weaken the sharp segment on [566539, 571539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch566539 :
    Segment Valid highEstimate
      ⟨566539, 566367486898526859, 566371550732653198, 843133909163522, 843144774634924⟩
      ⟨571539, 571416396792137200, 571420550315734517, 843133909163522, 843144774634924⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch566539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
