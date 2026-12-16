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

/-! # Packed joint certificate on [611539, 616539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 15 packed cells from the specified valid prefix at 611539.
The exit prefix at 616539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch611539 :
    Segment Valid (sharpEstimate 0)
      ⟨611539, 611703256604477877, 611707802194096507, 874112115045486, 874123170639620⟩
      ⟨616539, 616861142645614799, 616865721992786208, 874112115045486, 874123170639620⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x19a4dd7554d3f4d5274ed8d5ad975a56d48c82 15
  decide +kernel

/-- Weaken the sharp segment on [611539, 616539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch611539 :
    Segment Valid highEstimate
      ⟨611539, 611703256604477877, 611707802194096507, 874112115045486, 874123170639620⟩
      ⟨616539, 616861142645614799, 616865721992786208, 874112115045486, 874123170639620⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch611539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
