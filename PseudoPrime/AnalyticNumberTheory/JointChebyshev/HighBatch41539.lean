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

/-! # Packed joint certificate on [41539, 46539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 51 packed cells from the specified valid prefix at 41539.
The exit prefix at 46539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch41539 :
    Segment Valid (sharpEstimate 0)
      ⟨41539, 41499131825914016, 41499532330518635, 243180280503640, 243182711459752⟩
      ⟨46539, 46486299092317656, 46486745158536790, 248532137647683, 248534672616378⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      (0xbc891b4812807f1d8591b48d1cc7b1cc5f2248d22c9925095258751a8761d446 +
        0x732547e1fc7d1bc611042d0f44d0d4270ac29074290a423084230ac390dc531 * 2 ^ 256)
      51
  decide +kernel

/-- Weaken the sharp segment on [41539, 46539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch41539 :
    Segment Valid highEstimate
      ⟨41539, 41499131825914016, 41499532330518635, 243180280503640, 243182711459752⟩
      ⟨46539, 46486299092317656, 46486745158536790, 248532137647683, 248534672616378⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch41539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
