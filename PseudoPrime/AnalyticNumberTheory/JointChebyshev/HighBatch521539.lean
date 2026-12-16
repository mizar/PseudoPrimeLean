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

/-! # Packed joint certificate on [521539, 526539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 15 packed cells from the specified valid prefix at 521539.
The exit prefix at 526539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch521539 :
    Segment Valid (sharpEstimate 0)
      ⟨521539, 521708485598715597, 521712107609132688, 808318683224023, 808329077216397⟩
      ⟨526539, 526766214191606998, 526769855324902447, 809011830404582, 809022224396958⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x1485253d495295fd6158d855e58357547434e8 15
  decide +kernel

/-- Weaken the sharp segment on [521539, 526539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch521539 :
    Segment Valid highEstimate
      ⟨521539, 521708485598715597, 521712107609132688, 808318683224023, 808329077216397⟩
      ⟨526539, 526766214191606998, 526769855324902447, 809011830404582, 809022224396958⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch521539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
