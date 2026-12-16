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

/-! # Packed joint certificate on [996539, 1000000) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 11 packed cells from the specified valid prefix at 996539.
The exit prefix at 1000000 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch996539 :
    Segment Valid (sharpEstimate 0)
      ⟨996539, 996077836842586904, 996084532522276670, 1102422326452684, 1102435268224133⟩
      ⟨1000000, 999586518104918955, 999593238652839812, 1102422326452684, 1102435268224133⟩ := by
  apply
    sharp_batch (w := 1731) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x10a3a905561675cd685999d5648b 11
  decide +kernel

/-- Weaken the sharp segment on [996539, 1000000) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch996539 :
    Segment Valid highEstimate
      ⟨996539, 996077836842586904, 996084532522276670, 1102422326452684, 1102435268224133⟩
      ⟨1000000, 999586518104918955, 999593238652839812, 1102422326452684, 1102435268224133⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch996539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
