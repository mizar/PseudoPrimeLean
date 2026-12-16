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

/-! # Packed joint certificate on [636539, 641539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 11 packed cells from the specified valid prefix at 636539.
The exit prefix at 641539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch636539 :
    Segment Valid (sharpEstimate 0)
      ⟨636539, 636589465506940966, 636594243338504390, 887461196452993, 887472396843589⟩
      ⟨641539, 641335004472386096, 641339831537883740, 887461196452993, 887472396843589⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x20e76e03991fc675835d9b860d60 11
  decide +kernel

/-- Weaken the sharp segment on [636539, 641539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch636539 :
    Segment Valid highEstimate
      ⟨636539, 636589465506940966, 636594243338504390, 887461196452993, 887472396843589⟩
      ⟨641539, 641335004472386096, 641339831537883740, 887461196452993, 887472396843589⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch636539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
