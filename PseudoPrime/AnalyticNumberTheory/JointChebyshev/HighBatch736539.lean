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

/-! # Packed joint certificate on [736539, 741539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 10 packed cells from the specified valid prefix at 736539.
The exit prefix at 741539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch736539 :
    Segment Valid (sharpEstimate 0)
      ⟨736539, 736654950214771859, 736660476226230268, 955807103056896, 955818908254589⟩
      ⟨741539, 741593991365195835, 741599531318049378, 962562871258316, 962574760588496⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x8ea1184e47835db775db80d36 10
  decide +kernel

/-- Weaken the sharp segment on [736539, 741539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch736539 :
    Segment Valid highEstimate
      ⟨736539, 736654950214771859, 736660476226230268, 955807103056896, 955818908254589⟩
      ⟨741539, 741593991365195835, 741599531318049378, 962562871258316, 962574760588496⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch736539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
