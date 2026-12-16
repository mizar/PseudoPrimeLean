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

/-! # Packed joint certificate on [3500, 6539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 79 packed cells from the specified valid prefix at 3500.
The exit prefix at 6539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch3500 :
    Segment Valid (sharpEstimate 1931)
      ⟨3500, 3483879109733892, 3483920680466223, 74422413522765, 74422413522895⟩
      ⟨6539, 6525660194961613, 6525735033785668, 99186924014031, 99187319472619⟩ := by
  apply
    sharp_batch (w := 1519) (v := 1931) (by decide) (by decide) (by decide)
      (by
        intro _; norm_num only)
      (0xac220b0320602b0bc390ac1b05c231102c0ac330d02b0b025074130441d0b841 +
        0x2a0a42a0b4370a83206011048210a035094350942a0ac220841902010044190 * 2 ^ 256 +
        0x200a4290981d09c230ac2308c170b41f08c2308c1d0d0280742c0b4310c0290b * 2 ^ 512 +
        0x1703c * 2 ^ 768)
      79
  decide +kernel

/-- Weaken the sharp segment on [3500, 6539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch3500 :
    Segment Valid highEstimate
      ⟨3500, 3483879109733892, 3483920680466223, 74422413522765, 74422413522895⟩
      ⟨6539, 6525660194961613, 6525735033785668, 99186924014031, 99187319472619⟩ := by
  exact sharp_to_high (sharp_weaken (v := 1931) (by decide) (by decide) sharpBatch3500)

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
