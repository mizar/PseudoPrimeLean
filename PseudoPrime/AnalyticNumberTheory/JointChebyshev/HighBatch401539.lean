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

/-! # Packed joint certificate on [401539, 406539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 16 packed cells from the specified valid prefix at 401539.
The exit prefix at 406539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch401539 :
    Segment Valid (sharpEstimate 0)
      ⟨401539, 401501442285022596, 401504570700224349, 719293395548567, 719302786537951⟩
      ⟨406539, 406316596094030235, 406319734927542269, 719293395548567, 719302786537951⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x6b17560d5b60d4e5095c5a501438f53d10f46c7f 16
  decide +kernel

/-- Weaken the sharp segment on [401539, 406539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch401539 :
    Segment Valid highEstimate
      ⟨401539, 401501442285022596, 401504570700224349, 719293395548567, 719302786537951⟩
      ⟨406539, 406316596094030235, 406319734927542269, 719293395548567, 719302786537951⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch401539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
