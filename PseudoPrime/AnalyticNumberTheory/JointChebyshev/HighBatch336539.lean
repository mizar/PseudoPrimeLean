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

/-! # Packed joint certificate on [336539, 341539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 21 packed cells from the specified valid prefix at 336539.
The exit prefix at 341539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch336539 :
    Segment Valid (sharpEstimate 0)
      ⟨336539, 336666324708878478, 336669015912378774, 648884634152238, 648892766443253⟩
      ⟨341539, 341645214124329997, 341647926002239681, 648884634152238, 648892766443253⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0xe835ce533cdf35d0d27c7d23ca32c4e33ed1b5856151d21494f6 21
  decide +kernel

/-- Weaken the sharp segment on [336539, 341539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch336539 :
    Segment Valid highEstimate
      ⟨336539, 336666324708878478, 336669015912378774, 648884634152238, 648892766443253⟩
      ⟨341539, 341645214124329997, 341647926002239681, 648884634152238, 648892766443253⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch336539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
