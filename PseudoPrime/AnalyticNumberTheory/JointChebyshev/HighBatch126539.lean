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

/-! # Packed joint certificate on [126539, 131539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 22 packed cells from the specified valid prefix at 126539.
The exit prefix at 131539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch126539 :
    Segment Valid (sharpEstimate 0)
      ⟨126539, 126551028502105041, 126552040056599293, 406922726210478, 406927562467084⟩
      ⟨131539, 131526568479638167, 131527599263438967, 416443632175696, 416448666166048⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x37118348bc2bcbb37cd334cea438ec3d4bb3fce93c4d733cfe430e4 22
  decide +kernel

/-- Weaken the sharp segment on [126539, 131539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch126539 :
    Segment Valid highEstimate
      ⟨126539, 126551028502105041, 126552040056599293, 406922726210478, 406927562467084⟩
      ⟨131539, 131526568479638167, 131527599263438967, 416443632175696, 416448666166048⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch126539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
