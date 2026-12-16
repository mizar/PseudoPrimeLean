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

/-! # Packed joint certificate on [246539, 251539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 18 packed cells from the specified valid prefix at 246539.
The exit prefix at 251539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch246539 :
    Segment Valid (sharpEstimate 0)
      ⟨246539, 246507999558840910, 246509865452694879, 565367520318279, 565374043686911⟩
      ⟨251539, 251645861104826777, 251647743667137801, 571580126340599, 571586668000734⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x5416753d424911b41ce93d4e738cf531d3d5b55348466 18
  decide +kernel

/-- Weaken the sharp segment on [246539, 251539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch246539 :
    Segment Valid highEstimate
      ⟨246539, 246507999558840910, 246509865452694879, 565367520318279, 565374043686911⟩
      ⟨251539, 251645861104826777, 251647743667137801, 571580126340599, 571586668000734⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch246539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
