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

/-! # Packed joint certificate on [661539, 666539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 12 packed cells from the specified valid prefix at 661539.
The exit prefix at 666539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch661539 :
    Segment Valid (sharpEstimate 0)
      ⟨661539, 661402273677101359, 661407243801120149, 900855262095811, 900866620298927⟩
      ⟨666539, 666416161902772199, 666421165805543381, 900855262095811, 900866620298927⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x6f184679776114f5d9ab7f9fc7c149 12
  decide +kernel

/-- Weaken the sharp segment on [661539, 666539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch661539 :
    Segment Valid highEstimate
      ⟨661539, 661402273677101359, 661407243801120149, 900855262095811, 900866620298927⟩
      ⟨666539, 666416161902772199, 666421165805543381, 900855262095811, 900866620298927⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch661539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
