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

/-! # Packed joint certificate on [146539, 151539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 22 packed cells from the specified valid prefix at 146539.
The exit prefix at 151539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch146539 :
    Segment Valid (sharpEstimate 0)
      ⟨146539, 146524007745593682, 146525211438669482, 434208105237132, 434213452403432⟩
      ⟨151539, 151638276828159825, 151639551791847855, 450090008633458, 450095613867576⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x438f33e5053cd2f354c935cd53c8da32ce9374d7364f9374df34474 22
  decide +kernel

/-- Weaken the sharp segment on [146539, 151539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch146539 :
    Segment Valid highEstimate
      ⟨146539, 146524007745593682, 146525211438669482, 434208105237132, 434213452403432⟩
      ⟨151539, 151638276828159825, 151639551791847855, 450090008633458, 450095613867576⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch146539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
