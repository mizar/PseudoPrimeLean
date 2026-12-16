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

/-! # Packed joint certificate on [186539, 191539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 19 packed cells from the specified valid prefix at 186539.
The exit prefix at 191539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch186539 :
    Segment Valid (sharpEstimate 0)
      ⟨186539, 186559095622921103, 186560655391780817, 489724738027783, 489730665251735⟩
      ⟨191539, 191558662826644864, 191560257013900818, 495795475751650, 495801405654795⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0xe849d0b344f53ad254e5274f5013a4e94953740d2550450 19
  decide +kernel

/-- Weaken the sharp segment on [186539, 191539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch186539 :
    Segment Valid highEstimate
      ⟨186539, 186559095622921103, 186560655391780817, 489724738027783, 489730665251735⟩
      ⟨191539, 191558662826644864, 191560257013900818, 495795475751650, 495801405654795⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch186539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
