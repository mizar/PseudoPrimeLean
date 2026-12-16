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

/-! # Packed joint certificate on [271539, 276539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 17 packed cells from the specified valid prefix at 271539.
The exit prefix at 276539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch271539 :
    Segment Valid (sharpEstimate 0)
      ⟨271539, 271636849207892232, 271638883120549580, 590982058712358, 590988903664281⟩
      ⟨276539, 276639038602592967, 276641116711717283, 597241636923204, 597248712664322⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x1204b4e333cf13e4e551d614c59f5256d4d533474f6 17
  decide +kernel

/-- Weaken the sharp segment on [271539, 276539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch271539 :
    Segment Valid highEstimate
      ⟨271539, 271636849207892232, 271638883120549580, 590982058712358, 590988903664281⟩
      ⟨276539, 276639038602592967, 276641116711717283, 597241636923204, 597248712664322⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch271539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
