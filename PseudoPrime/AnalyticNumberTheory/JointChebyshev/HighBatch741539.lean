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

/-! # Packed joint certificate on [741539, 746539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 11 packed cells from the specified valid prefix at 741539.
The exit prefix at 746539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch741539 :
    Segment Valid (sharpEstimate 0)
      ⟨741539, 741593991365195835, 741599531318049378, 962562871258316, 962574760588496⟩
      ⟨746539, 746305661307613763, 746311216772775337, 969323284128657, 969335329903535⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x24a8e629a5e1c799b76556b5143c 11
  decide +kernel

/-- Weaken the sharp segment on [741539, 746539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch741539 :
    Segment Valid highEstimate
      ⟨741539, 741593991365195835, 741599531318049378, 962562871258316, 962574760588496⟩
      ⟨746539, 746305661307613763, 746311216772775337, 969323284128657, 969335329903535⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch741539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
