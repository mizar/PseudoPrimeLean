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

/-! # Packed joint certificate on [181539, 186539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 23 packed cells from the specified valid prefix at 181539.
The exit prefix at 186539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch181539 :
    Segment Valid (sharpEstimate 0)
      ⟨181539, 181400821236517595, 181402347797528581, 483658631419302, 483664422362539⟩
      ⟨186539, 186559095622921103, 186560655391780817, 489724738027783, 489730665251735⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0xa61e09c2a4d9334cd3c8fe2d4f1424e63f8da3c4e63f8fe3f8f439494 23
  decide +kernel

/-- Weaken the sharp segment on [181539, 186539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch181539 :
    Segment Valid highEstimate
      ⟨181539, 181400821236517595, 181402347797528581, 483658631419302, 483664422362539⟩
      ⟨186539, 186559095622921103, 186560655391780817, 489724738027783, 489730665251735⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch181539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
