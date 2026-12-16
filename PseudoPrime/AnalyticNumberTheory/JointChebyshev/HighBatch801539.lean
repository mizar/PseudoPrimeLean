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

/-! # Packed joint certificate on [801539, 806539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 10 packed cells from the specified valid prefix at 801539.
The exit prefix at 806539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch801539 :
    Segment Valid (sharpEstimate 0)
      ⟨801539, 801722201739233966, 801728096680372869, 996452017626611, 996464214691058⟩
      ⟨806539, 806712479534722463, 806718393580556253, 996452017626611, 996464214691058⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x7aa2d95e6f94e3d74db76d4d2 10
  decide +kernel

/-- Weaken the sharp segment on [801539, 806539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch801539 :
    Segment Valid highEstimate
      ⟨801539, 801722201739233966, 801728096680372869, 996452017626611, 996464214691058⟩
      ⟨806539, 806712479534722463, 806718393580556253, 996452017626611, 996464214691058⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch801539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
