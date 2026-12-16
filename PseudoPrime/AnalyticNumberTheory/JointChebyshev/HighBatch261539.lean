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

/-! # Packed joint certificate on [261539, 266539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 19 packed cells from the specified valid prefix at 261539.
The exit prefix at 266539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch261539 :
    Segment Valid (sharpEstimate 0)
      ⟨261539, 261447865457459711, 261449783722830360, 584033163277008, 584039853733679⟩
      ⟨266539, 266454596163441081, 266456536110049775, 584726310457567, 584733000914240⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x1124a8ec418f93e4ec3b5053e51e478ed4151f445063e521 19
  decide +kernel

/-- Weaken the sharp segment on [261539, 266539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch261539 :
    Segment Valid highEstimate
      ⟨261539, 261447865457459711, 261449783722830360, 584033163277008, 584039853733679⟩
      ⟨266539, 266454596163441081, 266456536110049775, 584726310457567, 584733000914240⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch261539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
