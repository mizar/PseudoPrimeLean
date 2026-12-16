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

/-! # Packed joint certificate on [546539, 551539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 11 packed cells from the specified valid prefix at 546539.
The exit prefix at 551539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch546539 :
    Segment Valid (sharpEstimate 0)
      ⟨546539, 546497036782029497, 546500884131748939, 829901810531116, 829912423093115⟩
      ⟨551539, 551519086700785211, 551522980868759895, 829901810531116, 829912423093115⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x1e6739c07a1c17d1e9879e882474 11
  decide +kernel

/-- Weaken the sharp segment on [546539, 551539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch546539 :
    Segment Valid highEstimate
      ⟨546539, 546497036782029497, 546500884131748939, 829901810531116, 829912423093115⟩
      ⟨551539, 551519086700785211, 551522980868759895, 829901810531116, 829912423093115⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch546539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
