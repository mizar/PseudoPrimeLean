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

/-! # Packed joint certificate on [6539, 11539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 99 packed cells from the specified valid prefix at 6539.
The exit prefix at 11539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch6539 :
    Segment Valid (sharpEstimate 1938)
      ⟨6539, 6525660194961613, 6525735033785668, 99186924014031, 99187319472619⟩
      ⟨11539, 11521820701190191, 11521949081268747, 131327986379440, 131328717576433⟩ := by
  apply
    sharp_batch (w := 2500) (v := 1938) (by decide) (by decide) (by decide)
      (by
        intro _; norm_num only)
      (0xf03a0a4330bc20088390c43311c370d43b12c3d118501044912841100370cc18 +
        0xc360fc3b10836120360d8360fc360e829094231083e0dc360b42408c2107c410 * 2 ^ 256 +
        0x1a0b0370d8361143a0d8480bc230d82c0b4350fc2d0b03606c1a0681a06c2308 * 2 ^ 512 +
        0x281002c0d03a0d4310cc1f06c1708c2f0ec300f8350f81a0441a06c * 2 ^ 768)
      99
  decide +kernel

/-- Weaken the sharp segment on [6539, 11539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch6539 :
    Segment Valid highEstimate
      ⟨6539, 6525660194961613, 6525735033785668, 99186924014031, 99187319472619⟩
      ⟨11539, 11521820701190191, 11521949081268747, 131327986379440, 131328717576433⟩ := by
  exact sharp_to_high sharpBatch6539

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
