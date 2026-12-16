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

/-! # Packed joint certificate on [236539, 241539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 21 packed cells from the specified valid prefix at 236539.
The exit prefix at 241539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch236539 :
    Segment Valid (sharpEstimate 0)
      ⟨236539, 236480611358270303, 236482434983938771, 552982813167160, 552989211302836⟩
      ⟨241539, 241459179626994363, 241461027353903130, 565367520318279, 565374043686911⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x12146d104b4ae2e4d13dd103d5053dcea3a8eb40ceb3acf739057 21
  decide +kernel

/-- Weaken the sharp segment on [236539, 241539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch236539 :
    Segment Valid highEstimate
      ⟨236539, 236480611358270303, 236482434983938771, 552982813167160, 552989211302836⟩
      ⟨241539, 241459179626994363, 241461027353903130, 565367520318279, 565374043686911⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch236539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
