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

/-! # Packed joint certificate on [341539, 346539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 17 packed cells from the specified valid prefix at 341539.
The exit prefix at 346539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch341539 :
    Segment Valid (sharpEstimate 0)
      ⟨341539, 341645214124329997, 341647926002239681, 648884634152238, 648892766443253⟩
      ⟨346539, 346700011368420178, 346702767638907207, 655259656683198, 655267971326173⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x12a48cf745d3752d1d4cd374353d3e57f4cd374a4be 17
  decide +kernel

/-- Weaken the sharp segment on [341539, 346539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch341539 :
    Segment Valid highEstimate
      ⟨341539, 341645214124329997, 341647926002239681, 648884634152238, 648892766443253⟩
      ⟨346539, 346700011368420178, 346702767638907207, 655259656683198, 655267971326173⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch341539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
