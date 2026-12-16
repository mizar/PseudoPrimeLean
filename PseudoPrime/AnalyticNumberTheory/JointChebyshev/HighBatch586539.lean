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

/-! # Packed joint certificate on [586539, 591539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 15 packed cells from the specified valid prefix at 586539.
The exit prefix at 591539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch586539 :
    Segment Valid (sharpEstimate 0)
      ⟨586539, 586587342277331237, 586591639149956020, 860816745119682, 860827778673321⟩
      ⟨591539, 591589524179017132, 591593905744761192, 867461836088443, 867472870489804⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x1a45ed3d47ce140cf9425235555d5dd996ed78 15
  decide +kernel

/-- Weaken the sharp segment on [586539, 591539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch586539 :
    Segment Valid highEstimate
      ⟨586539, 586587342277331237, 586591639149956020, 860816745119682, 860827778673321⟩
      ⟨591539, 591589524179017132, 591593905744761192, 867461836088443, 867472870489804⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch586539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
