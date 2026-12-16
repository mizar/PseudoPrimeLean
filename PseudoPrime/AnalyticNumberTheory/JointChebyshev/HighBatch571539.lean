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

/-! # Packed joint certificate on [571539, 576539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 11 packed cells from the specified valid prefix at 571539.
The exit prefix at 576539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch571539 :
    Segment Valid (sharpEstimate 0)
      ⟨571539, 571416396792137200, 571420550315734517, 843133909163522, 843144774634924⟩
      ⟨576539, 576506182665345390, 576510394117609504, 854182112328166, 854193074264263⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x1a171db48b5f087df7739b6740da 11
  decide +kernel

/-- Weaken the sharp segment on [571539, 576539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch571539 :
    Segment Valid highEstimate
      ⟨571539, 571416396792137200, 571420550315734517, 843133909163522, 843144774634924⟩
      ⟨576539, 576506182665345390, 576510394117609504, 854182112328166, 854193074264263⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch571539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
