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

/-! # Packed joint certificate on [16539, 21539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 75 packed cells from the specified valid prefix at 16539.
The exit prefix at 21539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch16539 :
    Segment Valid (sharpEstimate 1938)
      ⟨16539, 16544435023027948, 16544593292855358, 153426883084412, 153427728502157⟩
      ⟨21539, 21517387920455064, 21517611333191912, 171201049835284, 171202440239984⟩ := by
  apply
    sharp_batch (w := 2500) (v := 1938) (by decide) (by decide) (by decide)
      (by
        intro _; norm_num only)
      (0xc83b0e83a0c43b1344518c5918859188450ec4e0c43b0ec59110591144513c24 +
        0xc290ec5715465128440bc280e81d04c110741e0981d06009048130743a160580 * 2 ^ 256 +
        0x5a11c6c1404d1346a1385b11056164551646115c6115c4d0e4360e83d0b * 2 ^ 512)
      75
  decide +kernel

/-- Weaken the sharp segment on [16539, 21539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch16539 :
    Segment Valid highEstimate
      ⟨16539, 16544435023027948, 16544593292855358, 153426883084412, 153427728502157⟩
      ⟨21539, 21517387920455064, 21517611333191912, 171201049835284, 171202440239984⟩ := by
  exact sharp_to_high sharpBatch16539

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
