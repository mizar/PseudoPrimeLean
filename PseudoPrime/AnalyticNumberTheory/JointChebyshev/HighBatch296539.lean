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

/-! # Packed joint certificate on [296539, 301539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 59 packed cells from the specified valid prefix at 296539.
The exit prefix at 301539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch296539 :
    Segment Valid (sharpEstimate 0)
      ⟨296539, 296300504889641223, 296302817040882213, 606670545532904, 606677924376081⟩
      ⟨301539, 301278727200321726, 301281083501084600, 617179685752607, 617187194586000⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      (0xc831060190901906031060190c425094250f4190f8320f8681c47d190701946a +
        0x497258962287115c701f85712c4a0f838094311283315c3e0c84a0f8320c4250 * 2 ^ 256 +
        0x962c0e1358a3258a31f * 2 ^ 512)
      59
  decide +kernel

/-- Weaken the sharp segment on [296539, 301539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch296539 :
    Segment Valid highEstimate
      ⟨296539, 296300504889641223, 296302817040882213, 606670545532904, 606677924376081⟩
      ⟨301539, 301278727200321726, 301281083501084600, 617179685752607, 617187194586000⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch296539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
