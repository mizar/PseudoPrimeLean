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

/-! # Packed joint certificate on [856539, 861539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 8 packed cells from the specified valid prefix at 856539.
The exit prefix at 861539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch856539 :
    Segment Valid (sharpEstimate 0)
      ⟨856539, 856500997878603721, 856507149722914125, 1018845896939750, 1018858338951882⟩
      ⟨861539, 861460856494600496, 861467021221729155, 1018845896939750, 1018858338951882⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x9be90a168da364b99a31 8
  decide +kernel

/-- Weaken the sharp segment on [856539, 861539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch856539 :
    Segment Valid highEstimate
      ⟨856539, 856500997878603721, 856507149722914125, 1018845896939750, 1018858338951882⟩
      ⟨861539, 861460856494600496, 861467021221729155, 1018845896939750, 1018858338951882⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch856539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
