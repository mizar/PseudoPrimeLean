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

/-! # Packed joint certificate on [596539, 601539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 12 packed cells from the specified valid prefix at 596539.
The exit prefix at 601539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch596539 :
    Segment Valid (sharpEstimate 0)
      ⟨596539, 596668087217080912, 596672479552492739, 867461836088443, 867472870489804⟩
      ⟨601539, 601650083532281086, 601654522595905655, 874112115045486, 874123170639620⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x5e1af52579655ab735ad73db96d59c 12
  decide +kernel

/-- Weaken the sharp segment on [596539, 601539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch596539 :
    Segment Valid highEstimate
      ⟨596539, 596668087217080912, 596672479552492739, 867461836088443, 867472870489804⟩
      ⟨601539, 601650083532281086, 601654522595905655, 874112115045486, 874123170639620⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch596539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
