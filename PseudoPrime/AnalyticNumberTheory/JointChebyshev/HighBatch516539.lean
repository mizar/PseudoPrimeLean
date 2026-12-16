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

/-! # Packed joint certificate on [516539, 521539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 13 packed cells from the specified valid prefix at 516539.
The exit prefix at 521539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch516539 :
    Segment Valid (sharpEstimate 0)
      ⟨516539, 516490684436095305, 516494298335432352, 801740825039943, 801750992042056⟩
      ⟨521539, 521708485598715597, 521712107609132688, 808318683224023, 808329077216397⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x1de6dd915cd836657d5ed8f62d875f4b0 13
  decide +kernel

/-- Weaken the sharp segment on [516539, 521539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch516539 :
    Segment Valid highEstimate
      ⟨516539, 516490684436095305, 516494298335432352, 801740825039943, 801750992042056⟩
      ⟨521539, 521708485598715597, 521712107609132688, 808318683224023, 808329077216397⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch516539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
