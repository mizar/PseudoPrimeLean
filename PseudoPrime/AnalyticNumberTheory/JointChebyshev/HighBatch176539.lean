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

/-! # Packed joint certificate on [176539, 181539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 26 packed cells from the specified valid prefix at 176539.
The exit prefix at 181539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch176539 :
    Segment Valid (sharpEstimate 0)
      ⟨176539, 176458855475595456, 176460348802168409, 476517386870567, 476523105582838⟩
      ⟨181539, 181400821236517595, 181402347797528581, 483658631419302, 483664422362539⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      (0x6ce43c8da3189d1e0841e07821078210a72a4c2360e545922415254bcd936402 + 0x3 * 2 ^ 256) 26
  decide +kernel

/-- Weaken the sharp segment on [176539, 181539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch176539 :
    Segment Valid highEstimate
      ⟨176539, 176458855475595456, 176460348802168409, 476517386870567, 476523105582838⟩
      ⟨181539, 181400821236517595, 181402347797528581, 483658631419302, 483664422362539⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch176539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
