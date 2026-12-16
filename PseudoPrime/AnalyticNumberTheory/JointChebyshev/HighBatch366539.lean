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

/-! # Packed joint certificate on [366539, 371539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 18 packed cells from the specified valid prefix at 366539.
The exit prefix at 371539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch366539 :
    Segment Valid (sharpEstimate 0)
      ⟨366539, 366743271572259076, 366746166898606433, 678701384824462, 678709988403382⟩
      ⟨371539, 371469470669330539, 371472400677136348, 687674857651619, 687683782233567⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x480cb344e1364b339cc138cfb4a52172d8b6eda550087 18
  decide +kernel

/-- Weaken the sharp segment on [366539, 371539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch366539 :
    Segment Valid highEstimate
      ⟨366539, 366743271572259076, 366746166898606433, 678701384824462, 678709988403382⟩
      ⟨371539, 371469470669330539, 371472400677136348, 687674857651619, 687683782233567⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch366539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
