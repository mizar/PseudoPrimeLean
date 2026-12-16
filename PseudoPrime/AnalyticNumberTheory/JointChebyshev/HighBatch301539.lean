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

/-! # Packed joint certificate on [301539, 306539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 44 packed cells from the specified valid prefix at 301539.
The exit prefix at 306539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch301539 :
    Segment Valid (sharpEstimate 0)
      ⟨301539, 301278727200321726, 301281083501084600, 617179685752607, 617187194586000⟩
      ⟨306539, 306454995417763145, 306457397240772409, 617179685752607, 617187194586000⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      (0x640a03425094310f8711c43e1907c22cbc290a328ca3358c9424fb45522454da +
        0x20c8a1f8961c4641c0320c425030170cc3109418030180 * 2 ^ 256)
      44
  decide +kernel

/-- Weaken the sharp segment on [301539, 306539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch301539 :
    Segment Valid highEstimate
      ⟨301539, 301278727200321726, 301281083501084600, 617179685752607, 617187194586000⟩
      ⟨306539, 306454995417763145, 306457397240772409, 617179685752607, 617187194586000⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch301539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
