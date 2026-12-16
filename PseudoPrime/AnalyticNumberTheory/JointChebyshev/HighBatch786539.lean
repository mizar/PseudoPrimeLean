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

/-! # Packed joint certificate on [786539, 791539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 9 packed cells from the specified valid prefix at 786539.
The exit prefix at 791539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch786539 :
    Segment Valid (sharpEstimate 0)
      ⟨786539, 786473191412509356, 786479016874675260, 989664172811091, 989676338238130⟩
      ⟨791539, 791531199979727438, 791537028115218617, 996452017626611, 996464214691058⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x23896e3a9527e98a62970c0 9
  decide +kernel

/-- Weaken the sharp segment on [786539, 791539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch786539 :
    Segment Valid highEstimate
      ⟨786539, 786473191412509356, 786479016874675260, 989664172811091, 989676338238130⟩
      ⟨791539, 791531199979727438, 791537028115218617, 996452017626611, 996464214691058⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch786539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
