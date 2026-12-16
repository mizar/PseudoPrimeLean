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

/-! # Packed joint certificate on [376539, 381539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 13 packed cells from the specified valid prefix at 376539.
The exit prefix at 381539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch376539 :
    Segment Valid (sharpEstimate 0)
      ⟨376539, 376493265700140190, 376496240883480121, 694093222403295, 694102180799745⟩
      ⟨381539, 381509390752494752, 381512382359236606, 700518090357880, 700527158313291⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x1866d5b56d18d5d18d6059a69d8e5e87f 13
  decide +kernel

/-- Weaken the sharp segment on [376539, 381539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch376539 :
    Segment Valid highEstimate
      ⟨376539, 376493265700140190, 376496240883480121, 694093222403295, 694102180799745⟩
      ⟨381539, 381509390752494752, 381512382359236606, 700518090357880, 700527158313291⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch376539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
