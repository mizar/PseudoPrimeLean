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

/-! # Packed joint certificate on [676539, 681539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 14 packed cells from the specified valid prefix at 676539.
The exit prefix at 681539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch676539 :
    Segment Valid (sharpEstimate 0)
      ⟨676539, 676351726654129048, 676356818643495776, 907565785128918, 907577162104873⟩
      ⟨681539, 681474710851515516, 681479826622517843, 914278741120503, 914290154891211⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x641775dd713f8e34316a5a9926e9f07f890 14
  decide +kernel

/-- Weaken the sharp segment on [676539, 681539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch676539 :
    Segment Valid highEstimate
      ⟨676539, 676351726654129048, 676356818643495776, 907565785128918, 907577162104873⟩
      ⟨681539, 681474710851515516, 681479826622517843, 914278741120503, 914290154891211⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch676539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
