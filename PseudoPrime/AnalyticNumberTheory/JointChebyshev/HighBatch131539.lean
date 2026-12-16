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

/-! # Packed joint certificate on [131539, 136539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 22 packed cells from the specified valid prefix at 131539.
The exit prefix at 136539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch131539 :
    Segment Valid (sharpEstimate 0)
      ⟨131539, 131526568479638167, 131527599263438967, 416443632175696, 416448666166048⟩
      ⟨136539, 136620934511478539, 136622021341265911, 422348991608372, 422354214641944⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x3c90737cdf34cfd3bcd73fd0637ce046cc7338c82f4eb444f537c5c 22
  decide +kernel

/-- Weaken the sharp segment on [131539, 136539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch131539 :
    Segment Valid highEstimate
      ⟨131539, 131526568479638167, 131527599263438967, 416443632175696, 416448666166048⟩
      ⟨136539, 136620934511478539, 136622021341265911, 422348991608372, 422354214641944⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch131539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
