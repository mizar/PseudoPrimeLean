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

/-! # Packed joint certificate on [541539, 546539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 11 packed cells from the specified valid prefix at 541539.
The exit prefix at 546539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch541539 :
    Segment Valid (sharpEstimate 0)
      ⟨541539, 541577557633886101, 541581396707376733, 823296512632682, 823307116887428⟩
      ⟨546539, 546497036782029497, 546500884131748939, 829901810531116, 829912423093115⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x1e0735c75d58f5fdc377e257d9c9 11
  decide +kernel

/-- Weaken the sharp segment on [541539, 546539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch541539 :
    Segment Valid highEstimate
      ⟨541539, 541577557633886101, 541581396707376733, 823296512632682, 823307116887428⟩
      ⟨546539, 546497036782029497, 546500884131748939, 829901810531116, 829912423093115⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch541539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
