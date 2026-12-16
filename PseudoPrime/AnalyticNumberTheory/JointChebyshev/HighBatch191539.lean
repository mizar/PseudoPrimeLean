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

/-! # Packed joint certificate on [191539, 196539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 19 packed cells from the specified valid prefix at 191539.
The exit prefix at 196539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch191539 :
    Segment Valid (sharpEstimate 0)
      ⟨191539, 191558662826644864, 191560257013900818, 495795475751650, 495801405654795⟩
      ⟨196539, 196526302637460001, 196527934662644933, 507973543428502, 507979627855476⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x122485053dcfb345113a4ef35cd34dd1f47cff4fd0d44506 19
  decide +kernel

/-- Weaken the sharp segment on [191539, 196539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch191539 :
    Segment Valid highEstimate
      ⟨191539, 191558662826644864, 191560257013900818, 495795475751650, 495801405654795⟩
      ⟨196539, 196526302637460001, 196527934662644933, 507973543428502, 507979627855476⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch191539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
