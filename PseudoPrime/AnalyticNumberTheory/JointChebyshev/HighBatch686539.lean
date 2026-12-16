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

/-! # Packed joint certificate on [686539, 691539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 10 packed cells from the specified valid prefix at 686539.
The exit prefix at 691539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch686539 :
    Segment Valid (sharpEstimate 0)
      ⟨686539, 686412368585099605, 686417547019080632, 920996545007128, 921008049638333⟩
      ⟨691539, 691312311202672969, 691317524145104807, 927716763830316, 927728395365848⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x745ae84a328360b7fe337c580 10
  decide +kernel

/-- Weaken the sharp segment on [686539, 691539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch686539 :
    Segment Valid highEstimate
      ⟨686539, 686412368585099605, 686417547019080632, 920996545007128, 921008049638333⟩
      ⟨691539, 691312311202672969, 691317524145104807, 927716763830316, 927728395365848⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch686539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
