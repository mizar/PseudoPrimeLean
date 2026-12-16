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

/-! # Packed joint certificate on [56539, 61539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 73 packed cells from the specified valid prefix at 56539.
The exit prefix at 61539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch56539 :
    Segment Valid (sharpEstimate 0)
      ⟨56539, 56557371116941355, 56557880493476111, 273859936122240, 273862672658375⟩
      ⟨61539, 61556418269392894, 61556951470195781, 285919808194029, 285922634206487⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      (0x241101c0b0140b05c2d11c4d11c2f10c470fc5917c6b1645317c591e4a12ac4c +
        0x4410ec531148b1bc490e44108c2512c290a41a0700f0ac3509c1105c0d03c130 * 2 ^ 256 +
        0xa0234711cc631545713c651dc5711c5916c4b14c3b07c451042f0c * 2 ^ 512)
      73
  decide +kernel

/-- Weaken the sharp segment on [56539, 61539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch56539 :
    Segment Valid highEstimate
      ⟨56539, 56557371116941355, 56557880493476111, 273859936122240, 273862672658375⟩
      ⟨61539, 61556418269392894, 61556951470195781, 285919808194029, 285922634206487⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch56539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
