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

/-! # Packed joint certificate on [576539, 581539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 10 packed cells from the specified valid prefix at 576539.
The exit prefix at 581539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch576539 :
    Segment Valid (sharpEstimate 0)
      ⟨576539, 576506182665345390, 576510394117609504, 854182112328166, 854193074264263⟩
      ⟨581539, 581568358105352654, 581572589078747123, 860816745119682, 860827778673321⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x829f88b604881fe8b205840ec 10
  decide +kernel

/-- Weaken the sharp segment on [576539, 581539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch576539 :
    Segment Valid highEstimate
      ⟨576539, 576506182665345390, 576510394117609504, 854182112328166, 854193074264263⟩
      ⟨581539, 581568358105352654, 581572589078747123, 860816745119682, 860827778673321⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch576539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
