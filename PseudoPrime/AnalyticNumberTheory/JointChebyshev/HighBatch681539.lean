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

/-! # Packed joint certificate on [681539, 686539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 11 packed cells from the specified valid prefix at 681539.
The exit prefix at 686539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch681539 :
    Segment Valid (sharpEstimate 0)
      ⟨681539, 681474710851515516, 681479826622517843, 914278741120503, 914290154891211⟩
      ⟨686539, 686412368585099605, 686417547019080632, 920996545007128, 921008049638333⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x21a86a0b649927d9c9721c87c4da 11
  decide +kernel

/-- Weaken the sharp segment on [681539, 686539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch681539 :
    Segment Valid highEstimate
      ⟨681539, 681474710851515516, 681479826622517843, 914278741120503, 914290154891211⟩
      ⟨686539, 686412368585099605, 686417547019080632, 920996545007128, 921008049638333⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch681539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
