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

/-! # Packed joint certificate on [291539, 296539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 22 packed cells from the specified valid prefix at 291539.
The exit prefix at 296539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch291539 :
    Segment Valid (sharpEstimate 0)
      ⟨291539, 291509441890940974, 291511685352571087, 600377131139129, 600384206880252⟩
      ⟨296539, 296300504889641223, 296302817040882213, 606670545532904, 606677924376081⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x5c1604b53a5352d420e12c0c73c0bc384ef388bc1f471288b02f04b 22
  decide +kernel

/-- Weaken the sharp segment on [291539, 296539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch291539 :
    Segment Valid highEstimate
      ⟨291539, 291509441890940974, 291511685352571087, 600377131139129, 600384206880252⟩
      ⟨296539, 296300504889641223, 296302817040882213, 606670545532904, 606677924376081⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch291539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
