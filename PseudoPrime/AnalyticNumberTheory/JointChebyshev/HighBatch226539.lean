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

/-! # Packed joint certificate on [226539, 231539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 26 packed cells from the specified valid prefix at 226539.
The exit prefix at 231539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch226539 :
    Segment Valid (sharpEstimate 0)
      ⟨226539, 226564048406585613, 226565830273712052, 542700239780932, 542706527944601⟩
      ⟨231539, 231745495560216332, 231747298600661942, 552982813167160, 552989211302836⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      (0x59534e4e95853d4a4f5424e933c91284952246f16c6b1c47718c67194bd2846c + 0x4 * 2 ^ 256) 26
  decide +kernel

/-- Weaken the sharp segment on [226539, 231539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch226539 :
    Segment Valid highEstimate
      ⟨226539, 226564048406585613, 226565830273712052, 542700239780932, 542706527944601⟩
      ⟨231539, 231745495560216332, 231747298600661942, 552982813167160, 552989211302836⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch226539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
