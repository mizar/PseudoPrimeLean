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

/-! # Packed joint certificate on [51539, 56539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 35 packed cells from the specified valid prefix at 51539.
The exit prefix at 56539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch51539 :
    Segment Valid (sharpEstimate 0)
      ⟨51539, 51522757957835874, 51523239117218398, 262975175719775, 262977893348012⟩
      ⟨56539, 56557371116941355, 56557880493476111, 273859936122240, 273862672658375⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      (0x88c260a22348d208a225c781c89829ca923898230831ac581d88f28ca325c56 +
        0x962849b294912a47c2308d2 * 2 ^ 256)
      35
  decide +kernel

/-- Weaken the sharp segment on [51539, 56539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch51539 :
    Segment Valid highEstimate
      ⟨51539, 51522757957835874, 51523239117218398, 262975175719775, 262977893348012⟩
      ⟨56539, 56557371116941355, 56557880493476111, 273859936122240, 273862672658375⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch51539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
