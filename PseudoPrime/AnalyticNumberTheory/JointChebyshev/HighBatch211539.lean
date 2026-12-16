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

/-! # Packed joint certificate on [211539, 216539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 20 packed cells from the specified valid prefix at 211539.
The exit prefix at 216539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch211539 :
    Segment Valid (sharpEstimate 0)
      ⟨211539, 211690773014747110, 211692481446359927, 524282787143811, 524288876466628⟩
      ⟨216539, 216465261081056162, 216466996017106148, 536553910612930, 536560177875132⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x260a5224a93ccef4251d4051343cf9404f138d2346d4951d3e 20
  decide +kernel

/-- Weaken the sharp segment on [211539, 216539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch211539 :
    Segment Valid highEstimate
      ⟨211539, 211690773014747110, 211692481446359927, 524282787143811, 524288876466628⟩
      ⟨216539, 216465261081056162, 216466996017106148, 536553910612930, 536560177875132⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch211539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
