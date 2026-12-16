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

/-! # Packed joint certificate on [671539, 676539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 13 packed cells from the specified valid prefix at 671539.
The exit prefix at 676539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch671539 :
    Segment Valid (sharpEstimate 0)
      ⟨671539, 671325556054094871, 671330641003367806, 900855262095811, 900866620298927⟩
      ⟨676539, 676351726654129048, 676356818643495776, 907565785128918, 907577162104873⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x174505ba5a9766b5d5665696159f6b4d7 13
  decide +kernel

/-- Weaken the sharp segment on [671539, 676539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch671539 :
    Segment Valid highEstimate
      ⟨671539, 671325556054094871, 671330641003367806, 900855262095811, 900866620298927⟩
      ⟨676539, 676351726654129048, 676356818643495776, 907565785128918, 907577162104873⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch671539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
