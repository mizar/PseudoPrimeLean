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

/-! # Packed joint certificate on [361539, 366539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 16 packed cells from the specified valid prefix at 361539.
The exit prefix at 366539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch361539 :
    Segment Valid (sharpEstimate 0)
      ⟨361539, 361621228998278365, 361624100837074789, 678701384824462, 678709988403382⟩
      ⟨366539, 366743271572259076, 366746166898606433, 678701384824462, 678709988403382⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x5a94951d8561d3b4ad574bd3951d07425433bcc4 16
  decide +kernel

/-- Weaken the sharp segment on [361539, 366539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch361539 :
    Segment Valid highEstimate
      ⟨361539, 361621228998278365, 361624100837074789, 678701384824462, 678709988403382⟩
      ⟨366539, 366743271572259076, 366746166898606433, 678701384824462, 678709988403382⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch361539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
