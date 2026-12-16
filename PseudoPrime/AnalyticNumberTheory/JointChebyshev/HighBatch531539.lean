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

/-! # Packed joint certificate on [531539, 536539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 15 packed cells from the specified valid prefix at 531539.
The exit prefix at 536539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch531539 :
    Segment Valid (sharpEstimate 0)
      ⟨531539, 531702746726333935, 531706404388295137, 816699368866669, 816709810119861⟩
      ⟨536539, 536701085652854120, 536704810452442472, 816699368866669, 816709810119861⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x14a5e53747d3d47579465455cd97715b55bc3c 15
  decide +kernel

/-- Weaken the sharp segment on [531539, 536539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch531539 :
    Segment Valid highEstimate
      ⟨531539, 531702746726333935, 531706404388295137, 816699368866669, 816709810119861⟩
      ⟨536539, 536701085652854120, 536704810452442472, 816699368866669, 816709810119861⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch531539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
