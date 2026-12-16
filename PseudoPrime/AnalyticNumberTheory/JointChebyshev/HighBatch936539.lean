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

/-! # Packed joint certificate on [936539, 941539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 10 packed cells from the specified valid prefix at 936539.
The exit prefix at 941539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch936539 :
    Segment Valid (sharpEstimate 0)
      ⟨936539, 936770254416712369, 936776745537277321, 1067965440766627, 1067978159843455⟩
      ⟨941539, 941762472428818080, 941768969632513838, 1067965440766627, 1067978159843455⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x73a3777dc77ce1f8fe5183d22 10
  decide +kernel

/-- Weaken the sharp segment on [936539, 941539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch936539 :
    Segment Valid highEstimate
      ⟨936539, 936770254416712369, 936776745537277321, 1067965440766627, 1067978159843455⟩
      ⟨941539, 941762472428818080, 941768969632513838, 1067965440766627, 1067978159843455⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch936539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
