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

/-! # Packed joint certificate on [631539, 636539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 10 packed cells from the specified valid prefix at 631539.
The exit prefix at 636539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch631539 :
    Segment Valid (sharpEstimate 0)
      ⟨631539, 631465971299765011, 631470683476301791, 880780343275270, 880791406190584⟩
      ⟨636539, 636589465506940966, 636594243338504390, 887461196452993, 887472396843589⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x7be0c9361d8560788607764fc 10
  decide +kernel

/-- Weaken the sharp segment on [631539, 636539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch631539 :
    Segment Valid highEstimate
      ⟨631539, 631465971299765011, 631470683476301791, 880780343275270, 880791406190584⟩
      ⟨636539, 636589465506940966, 636594243338504390, 887461196452993, 887472396843589⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch631539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
