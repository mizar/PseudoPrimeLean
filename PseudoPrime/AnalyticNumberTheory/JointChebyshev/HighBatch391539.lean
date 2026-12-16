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

/-! # Packed joint certificate on [391539, 396539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 15 packed cells from the specified valid prefix at 391539.
The exit prefix at 396539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch391539 :
    Segment Valid (sharpEstimate 0)
      ⟨391539, 391479310497839496, 391482367471610861, 712846090152676, 712855418220863⟩
      ⟨396539, 396607145088467691, 396610231591345932, 712846090152676, 712855418220863⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x18363db059d5f4250b4dd4351519475615e50e 15
  decide +kernel

/-- Weaken the sharp segment on [391539, 396539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch391539 :
    Segment Valid highEstimate
      ⟨391539, 391479310497839496, 391482367471610861, 712846090152676, 712855418220863⟩
      ⟨396539, 396607145088467691, 396610231591345932, 712846090152676, 712855418220863⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch391539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
