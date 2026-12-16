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

/-! # Packed joint certificate on [666539, 671539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 14 packed cells from the specified valid prefix at 666539.
The exit prefix at 671539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch666539 :
    Segment Valid (sharpEstimate 0)
      ⟨666539, 666416161902772199, 666421165805543381, 900855262095811, 900866620298927⟩
      ⟨671539, 671325556054094871, 671330641003367806, 900855262095811, 900866620298927⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x731d56b1d55dd5c5394f5054e571695a82a 14
  decide +kernel

/-- Weaken the sharp segment on [666539, 671539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch666539 :
    Segment Valid highEstimate
      ⟨666539, 666416161902772199, 666421165805543381, 900855262095811, 900866620298927⟩
      ⟨671539, 671325556054094871, 671330641003367806, 900855262095811, 900866620298927⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch666539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
