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

/-! # Packed joint certificate on [396539, 401539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 13 packed cells from the specified valid prefix at 396539.
The exit prefix at 401539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch396539 :
    Segment Valid (sharpEstimate 0)
      ⟨396539, 396607145088467691, 396610231591345932, 712846090152676, 712855418220863⟩
      ⟨401539, 401501442285022596, 401504570700224349, 719293395548567, 719302786537951⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x19c65d916355b5e5615655d54d7b6b5c4 13
  decide +kernel

/-- Weaken the sharp segment on [396539, 401539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch396539 :
    Segment Valid highEstimate
      ⟨396539, 396607145088467691, 396610231591345932, 712846090152676, 712855418220863⟩
      ⟨401539, 401501442285022596, 401504570700224349, 719293395548567, 719302786537951⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch396539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
