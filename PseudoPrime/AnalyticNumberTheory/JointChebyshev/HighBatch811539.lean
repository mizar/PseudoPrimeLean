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

/-! # Packed joint certificate on [811539, 816539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 9 packed cells from the specified valid prefix at 811539.
The exit prefix at 816539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch811539 :
    Segment Valid (sharpEstimate 0)
      ⟨811539, 811596205015537406, 811602130658988895, 996452017626611, 996464214691058⟩
      ⟨816539, 816495703074948022, 816501664248279778, 996452017626611, 996464214691058⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x24c876439ae5d9265d9650c 9
  decide +kernel

/-- Weaken the sharp segment on [811539, 816539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch811539 :
    Segment Valid highEstimate
      ⟨811539, 811596205015537406, 811602130658988895, 996452017626611, 996464214691058⟩
      ⟨816539, 816495703074948022, 816501664248279778, 996452017626611, 996464214691058⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch811539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
