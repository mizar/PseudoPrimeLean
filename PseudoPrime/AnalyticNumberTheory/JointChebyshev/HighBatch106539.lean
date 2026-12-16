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

/-! # Packed joint certificate on [106539, 111539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 26 packed cells from the specified valid prefix at 106539.
The exit prefix at 111539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch106539 :
    Segment Valid (sharpEstimate 0)
      ⟨106539, 106549429284512030, 106550353297655247, 375783751498545, 375788393804346⟩
      ⟨111539, 111484944561403024, 111485890653785676, 381585869620603, 381590553754195⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      (0x38bd28cb1464ad2b4b82e4d02e0ad288e7384c1344d1404d0288c52e4c431030 + 0x3 * 2 ^ 256) 26
  decide +kernel

/-- Weaken the sharp segment on [106539, 111539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch106539 :
    Segment Valid highEstimate
      ⟨106539, 106549429284512030, 106550353297655247, 375783751498545, 375788393804346⟩
      ⟨111539, 111484944561403024, 111485890653785676, 381585869620603, 381590553754195⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch106539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
