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

/-! # Packed joint certificate on [796539, 801539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 11 packed cells from the specified valid prefix at 796539.
The exit prefix at 801539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch796539 :
    Segment Valid (sharpEstimate 0)
      ⟨796539, 796625522429139383, 796631368640420656, 996452017626611, 996464214691058⟩
      ⟨801539, 801722201739233966, 801728096680372869, 996452017626611, 996464214691058⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x1ce7e5dd71ded8e63975da56bc88 11
  decide +kernel

/-- Weaken the sharp segment on [796539, 801539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch796539 :
    Segment Valid highEstimate
      ⟨796539, 796625522429139383, 796631368640420656, 996452017626611, 996464214691058⟩
      ⟨801539, 801722201739233966, 801728096680372869, 996452017626611, 996464214691058⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch796539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
