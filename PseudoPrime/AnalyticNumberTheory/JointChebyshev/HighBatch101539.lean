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

/-! # Packed joint certificate on [101539, 106539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 28 packed cells from the specified valid prefix at 101539.
The exit prefix at 106539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch101539 :
    Segment Valid (sharpEstimate 0)
      ⟨101539, 101601127196570818, 101602017656699515, 371933603896840, 371938246202635⟩
      ⟨106539, 106549429284512030, 106550353297655247, 375783751498545, 375788393804346⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      (0x2c751946b1e868164852348b388f0344cf2f0d73b8b4308ef344cc3f4d630cdc + 0x2d8a72 * 2 ^ 256) 28
  decide +kernel

/-- Weaken the sharp segment on [101539, 106539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch101539 :
    Segment Valid highEstimate
      ⟨101539, 101601127196570818, 101602017656699515, 371933603896840, 371938246202635⟩
      ⟨106539, 106549429284512030, 106550353297655247, 375783751498545, 375788393804346⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch101539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
