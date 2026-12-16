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

/-! # Packed joint certificate on [371539, 376539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 15 packed cells from the specified valid prefix at 371539.
The exit prefix at 376539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch371539 :
    Segment Valid (sharpEstimate 0)
      ⟨371539, 371469470669330539, 371472400677136348, 687674857651619, 687683782233567⟩
      ⟨376539, 376493265700140190, 376496240883480121, 694093222403295, 694102180799745⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x16e49933501595017349d4d499335d1a86e0c5 15
  decide +kernel

/-- Weaken the sharp segment on [371539, 376539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch371539 :
    Segment Valid highEstimate
      ⟨371539, 371469470669330539, 371472400677136348, 687674857651619, 687683782233567⟩
      ⟨376539, 376493265700140190, 376496240883480121, 694093222403295, 694102180799745⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch371539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
