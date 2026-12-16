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

/-! # Packed joint certificate on [981539, 986539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 12 packed cells from the specified valid prefix at 981539.
The exit prefix at 986539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch981539 :
    Segment Valid (sharpEstimate 0)
      ⟨981539, 981348438476331104, 981355090621901309, 1088618862387204, 1088631673355392⟩
      ⟨986539, 986240342261767815, 986247008254562085, 1095517575725254, 1095530504794266⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x811ba76dd5751b9675b95cd906748b 12
  decide +kernel

/-- Weaken the sharp segment on [981539, 986539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch981539 :
    Segment Valid highEstimate
      ⟨981539, 981348438476331104, 981355090621901309, 1088618862387204, 1088631673355392⟩
      ⟨986539, 986240342261767815, 986247008254562085, 1095517575725254, 1095530504794266⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch981539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
