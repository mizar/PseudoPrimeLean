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

/-! # Packed joint certificate on [111539, 116539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 30 packed cells from the specified valid prefix at 111539.
The exit prefix at 116539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch111539 :
    Segment Valid (sharpEstimate 0)
      ⟨111539, 111484944561403024, 111485890653785676, 381585869620603, 381590553754195⟩
      ⟨116539, 116486170396305392, 116487141911824128, 387405952542179, 387410641104636⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      (0xa0b92b87f22ce13e8bf2e8ae288ba1cc8b2888b2008b2b8681fc8b3a4c52b812 + 0x30cae314b93 * 2 ^ 256)
      30
  decide +kernel

/-- Weaken the sharp segment on [111539, 116539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch111539 :
    Segment Valid highEstimate
      ⟨111539, 111484944561403024, 111485890653785676, 381585869620603, 381590553754195⟩
      ⟨116539, 116486170396305392, 116487141911824128, 387405952542179, 387410641104636⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch111539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
