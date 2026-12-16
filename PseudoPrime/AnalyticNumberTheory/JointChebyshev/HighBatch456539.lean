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

/-! # Packed joint certificate on [456539, 461539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 14 packed cells from the specified valid prefix at 456539.
The exit prefix at 461539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch456539 :
    Segment Valid (sharpEstimate 0)
      ⟨456539, 456442439456991137, 456445821762249399, 764672712457974, 764682422378976⟩
      ⟨461539, 461324724473296167, 461328128623490929, 771190383594335, 771200121195691⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x63da06edc761966615955492b4790447906 14
  decide +kernel

/-- Weaken the sharp segment on [456539, 461539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch456539 :
    Segment Valid highEstimate
      ⟨456539, 456442439456991137, 456445821762249399, 764672712457974, 764682422378976⟩
      ⟨461539, 461324724473296167, 461328128623490929, 771190383594335, 771200121195691⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch456539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
