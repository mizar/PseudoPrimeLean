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

/-! # Packed joint certificate on [416539, 421539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 16 packed cells from the specified valid prefix at 416539.
The exit prefix at 421539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch416539 :
    Segment Valid (sharpEstimate 0)
      ⟨416539, 416438995831443231, 416442194748141419, 732222569694224, 732231972890661⟩
      ⟨421539, 421416649240886826, 421419867687234253, 738694915556115, 738704378567016⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x5a50e3710243d024d94f525505d9784a56957517 16
  decide +kernel

/-- Weaken the sharp segment on [416539, 421539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch416539 :
    Segment Valid highEstimate
      ⟨416539, 416438995831443231, 416442194748141419, 732222569694224, 732231972890661⟩
      ⟨421539, 421416649240886826, 421419867687234253, 738694915556115, 738704378567016⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch416539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
