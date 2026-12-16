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

/-! # Packed joint certificate on [871539, 876539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 10 packed cells from the specified valid prefix at 871539.
The exit prefix at 876539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch871539 :
    Segment Valid (sharpEstimate 0)
      ⟨871539, 871708131014049436, 871714357291642464, 1025680005678137, 1025692448270876⟩
      ⟨876539, 876756398738757828, 876762633607524403, 1025680005678137, 1025692448270876⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x8619177e1998e5992dcd6bd5a 10
  decide +kernel

/-- Weaken the sharp segment on [871539, 876539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch871539 :
    Segment Valid highEstimate
      ⟨871539, 871708131014049436, 871714357291642464, 1025680005678137, 1025692448270876⟩
      ⟨876539, 876756398738757828, 876762633607524403, 1025680005678137, 1025692448270876⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch871539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
