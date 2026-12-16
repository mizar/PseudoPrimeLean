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

/-! # Packed joint certificate on [536539, 541539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 13 packed cells from the specified valid prefix at 536539.
The exit prefix at 541539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch536539 :
    Segment Valid (sharpEstimate 0)
      ⟨536539, 536701085652854120, 536704810452442472, 816699368866669, 816709810119861⟩
      ⟨541539, 541577557633886101, 541581396707376733, 823296512632682, 823307116887428⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x1484450d5bd795c55b59d937c5bf7cdc4 13
  decide +kernel

/-- Weaken the sharp segment on [536539, 541539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch536539 :
    Segment Valid highEstimate
      ⟨536539, 536701085652854120, 536704810452442472, 816699368866669, 816709810119861⟩
      ⟨541539, 541577557633886101, 541581396707376733, 823296512632682, 823307116887428⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch536539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
