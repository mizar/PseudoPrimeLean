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

/-! # Packed joint certificate on [151539, 156539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 36 packed cells from the specified valid prefix at 151539.
The exit prefix at 156539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch151539 :
    Segment Valid (sharpEstimate 0)
      ⟨151539, 151638276828159825, 151639551791847855, 450090008633458, 450095613867576⟩
      ⟨156539, 156595255550532633, 156596572739483630, 450090008633458, 450095613867576⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      (0xdc7f2cc9f1c4771e4b12449b204a926c9527ca1284a725c5d1543b24cb930476 +
        0x2107d19c7e260711f48b1d4891 * 2 ^ 256)
      36
  decide +kernel

/-- Weaken the sharp segment on [151539, 156539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch151539 :
    Segment Valid highEstimate
      ⟨151539, 151638276828159825, 151639551791847855, 450090008633458, 450095613867576⟩
      ⟨156539, 156595255550532633, 156596572739483630, 450090008633458, 450095613867576⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch151539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
