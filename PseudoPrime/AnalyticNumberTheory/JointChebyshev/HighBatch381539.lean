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

/-! # Packed joint certificate on [381539, 386539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 15 packed cells from the specified valid prefix at 381539.
The exit prefix at 386539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch381539 :
    Segment Valid (sharpEstimate 0)
      ⟨381539, 381509390752494752, 381512382359236606, 700518090357880, 700527158313291⟩
      ⟨386539, 386530700350060504, 386533732838157433, 706946193682963, 706955425300522⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x19b59d274694e5512656d7460574605815a040 15
  decide +kernel

/-- Weaken the sharp segment on [381539, 386539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch381539 :
    Segment Valid highEstimate
      ⟨381539, 381509390752494752, 381512382359236606, 700518090357880, 700527158313291⟩
      ⟨386539, 386530700350060504, 386533732838157433, 706946193682963, 706955425300522⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch381539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
