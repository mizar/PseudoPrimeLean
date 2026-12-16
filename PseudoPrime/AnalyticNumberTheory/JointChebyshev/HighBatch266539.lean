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

/-! # Packed joint certificate on [266539, 271539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 18 packed cells from the specified valid prefix at 266539.
The exit prefix at 271539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch266539 :
    Segment Valid (sharpEstimate 0)
      ⟨266539, 266454596163441081, 266456536110049775, 584726310457567, 584733000914240⟩
      ⟨271539, 271636849207892232, 271638883120549580, 590982058712358, 590988903664281⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x4711247d1a375035ad434acfb4052d47d293ecfb3ad04 18
  decide +kernel

/-- Weaken the sharp segment on [266539, 271539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch266539 :
    Segment Valid highEstimate
      ⟨266539, 266454596163441081, 266456536110049775, 584726310457567, 584733000914240⟩
      ⟨271539, 271636849207892232, 271638883120549580, 590982058712358, 590988903664281⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch266539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
