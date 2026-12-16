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

/-! # Packed joint certificate on [421539, 426539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 15 packed cells from the specified valid prefix at 421539.
The exit prefix at 426539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch421539 :
    Segment Valid (sharpEstimate 0)
      ⟨421539, 421416649240886826, 421419867687234253, 738694915556115, 738704378567016⟩
      ⟨426539, 426321040858886838, 426324296122481337, 745176489933631, 745186159243371⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x1554d9364a5104a55d5756a645845dd915a8ab 15
  decide +kernel

/-- Weaken the sharp segment on [421539, 426539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch421539 :
    Segment Valid highEstimate
      ⟨421539, 421416649240886826, 421419867687234253, 738694915556115, 738704378567016⟩
      ⟨426539, 426321040858886838, 426324296122481337, 745176489933631, 745186159243371⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch421539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
