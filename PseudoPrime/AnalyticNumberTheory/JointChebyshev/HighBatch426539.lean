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

/-! # Packed joint certificate on [426539, 431539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 18 packed cells from the specified valid prefix at 426539.
The exit prefix at 431539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch426539 :
    Segment Valid (sharpEstimate 0)
      ⟨426539, 426321040858886838, 426324296122481337, 745176489933631, 745186159243371⟩
      ⟨431539, 431443924113567568, 431447191929929561, 745176489933631, 745186159243371⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x3e1374d91c43d1d5412a470c2371284e15d441435e00d 18
  decide +kernel

/-- Weaken the sharp segment on [426539, 431539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch426539 :
    Segment Valid highEstimate
      ⟨426539, 426321040858886838, 426324296122481337, 745176489933631, 745186159243371⟩
      ⟨431539, 431443924113567568, 431447191929929561, 745176489933631, 745186159243371⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch426539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
