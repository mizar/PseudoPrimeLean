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

/-! # Packed joint certificate on [76539, 81539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 30 packed cells from the specified valid prefix at 76539.
The exit prefix at 81539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch76539 :
    Segment Valid (sharpEstimate 1938)
      ⟨76539, 76516825709496550, 76517511241989268, 318170025089659, 318173836614825⟩
      ⟨81539, 81557656554439411, 81558397564588102, 340448479726655, 340452523982820⟩ := by
  apply
    sharp_batch (w := 2500) (v := 1938) (by decide) (by decide) (by decide)
      (by
        intro _; norm_num only)
      (0x1c9c274972ccbd2ccd42d0b32fc8c248b4258a72d4b3318b42a0bc26c9526c4c + 0x2bc9c28c9c2 * 2 ^ 256)
      30
  decide +kernel

/-- Weaken the sharp segment on [76539, 81539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch76539 :
    Segment Valid highEstimate
      ⟨76539, 76516825709496550, 76517511241989268, 318170025089659, 318173836614825⟩
      ⟨81539, 81557656554439411, 81558397564588102, 340448479726655, 340452523982820⟩ := by
  exact sharp_to_high sharpBatch76539

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
