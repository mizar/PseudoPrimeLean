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

/-! # Packed joint certificate on [221539, 226539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 18 packed cells from the specified valid prefix at 221539.
The exit prefix at 226539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch221539 :
    Segment Valid (sharpEstimate 0)
      ⟨221539, 221562348463509236, 221564110857657096, 542700239780932, 542706527944601⟩
      ⟨226539, 226564048406585613, 226565830273712052, 542700239780932, 542706527944601⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x47919405374ad173dd3b4cd294ad4b4750944d174944c 18
  decide +kernel

/-- Weaken the sharp segment on [221539, 226539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch221539 :
    Segment Valid highEstimate
      ⟨221539, 221562348463509236, 221564110857657096, 542700239780932, 542706527944601⟩
      ⟨226539, 226564048406585613, 226565830273712052, 542700239780932, 542706527944601⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch221539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
