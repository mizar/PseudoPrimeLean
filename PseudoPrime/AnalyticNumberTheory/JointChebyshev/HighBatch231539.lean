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

/-! # Packed joint certificate on [231539, 236539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 21 packed cells from the specified valid prefix at 231539.
The exit prefix at 236539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch231539 :
    Segment Valid (sharpEstimate 0)
      ⟨231539, 231745495560216332, 231747298600661942, 552982813167160, 552989211302836⟩
      ⟨236539, 236480611358270303, 236482434983938771, 552982813167160, 552989211302836⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x662948522487304c334cfb4051f50d3d4dd173dd5356d505045d 21
  decide +kernel

/-- Weaken the sharp segment on [231539, 236539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch231539 :
    Segment Valid highEstimate
      ⟨231539, 231745495560216332, 231747298600661942, 552982813167160, 552989211302836⟩
      ⟨236539, 236480611358270303, 236482434983938771, 552982813167160, 552989211302836⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch231539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
