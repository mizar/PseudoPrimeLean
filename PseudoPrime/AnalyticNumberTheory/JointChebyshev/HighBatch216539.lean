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

/-! # Packed joint certificate on [216539, 221539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 18 packed cells from the specified valid prefix at 216539.
The exit prefix at 221539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch216539 :
    Segment Valid (sharpEstimate 0)
      ⟨216539, 216465261081056162, 216466996017106148, 536553910612930, 536560177875132⟩
      ⟨221539, 221562348463509236, 221564110857657096, 542700239780932, 542706527944601⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x40926439324990241cf5469334992643d414ad194cc8a 18
  decide +kernel

/-- Weaken the sharp segment on [216539, 221539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch216539 :
    Segment Valid highEstimate
      ⟨216539, 216465261081056162, 216466996017106148, 536553910612930, 536560177875132⟩
      ⟨221539, 221562348463509236, 221564110857657096, 542700239780932, 542706527944601⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch216539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
