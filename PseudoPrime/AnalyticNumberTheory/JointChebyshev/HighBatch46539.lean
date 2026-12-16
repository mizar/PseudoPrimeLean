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

/-! # Packed joint certificate on [46539, 51539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 48 packed cells from the specified valid prefix at 46539.
The exit prefix at 51539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch46539 :
    Segment Valid (sharpEstimate 0)
      ⟨46539, 46486299092317656, 46486745158536790, 248532137647683, 248534672616378⟩
      ⟨51539, 51522757957835874, 51523239117218398, 262975175719775, 262977893348012⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      (0x5456100601ac56180801b076230762448c2789529c971e86c1d86112c6b18042 +
        0x1906b1d88b15040180401544b100601806b1d476180561284b12c551 * 2 ^ 256)
      48
  decide +kernel

/-- Weaken the sharp segment on [46539, 51539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch46539 :
    Segment Valid highEstimate
      ⟨46539, 46486299092317656, 46486745158536790, 248532137647683, 248534672616378⟩
      ⟨51539, 51522757957835874, 51523239117218398, 262975175719775, 262977893348012⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch46539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
