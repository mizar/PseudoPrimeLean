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

/-! # Packed joint certificate on [161539, 166539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 21 packed cells from the specified valid prefix at 161539.
The exit prefix at 166539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch161539 :
    Segment Valid (sharpEstimate 0)
      ⟨161539, 161579996956010881, 161581356023361584, 464465800923861, 464471490629316⟩
      ⟨166539, 166382984002285436, 166384385504926919, 464465800923861, 464471490629316⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0xe634d1d46cfb375174251740cf93f525470e435cfc3eca82fc20 21
  decide +kernel

/-- Weaken the sharp segment on [161539, 166539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch161539 :
    Segment Valid highEstimate
      ⟨161539, 161579996956010881, 161581356023361584, 464465800923861, 464471490629316⟩
      ⟨166539, 166382984002285436, 166384385504926919, 464465800923861, 464471490629316⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch161539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
