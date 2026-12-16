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

/-! # Packed joint certificate on [826539, 831539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 13 packed cells from the specified valid prefix at 826539.
The exit prefix at 831539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch826539 :
    Segment Valid (sharpEstimate 0)
      ⟨826539, 826800389560951416, 826806391435947923, 1005208069614610, 1005220342038805⟩
      ⟨831539, 831686021554378298, 831692049791385777, 1012022610967268, 1012035023523210⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x1344a57557d4f73da37edfd6ddb571460 13
  decide +kernel

/-- Weaken the sharp segment on [826539, 831539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch826539 :
    Segment Valid highEstimate
      ⟨826539, 826800389560951416, 826806391435947923, 1005208069614610, 1005220342038805⟩
      ⟨831539, 831686021554378298, 831692049791385777, 1012022610967268, 1012035023523210⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch826539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
