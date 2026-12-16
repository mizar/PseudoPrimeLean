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

/-! # Packed joint certificate on [406539, 411539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 23 packed cells from the specified valid prefix at 406539.
The exit prefix at 411539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch406539 :
    Segment Valid (sharpEstimate 0)
      ⟨406539, 406316596094030235, 406319734927542269, 719293395548567, 719302786537951⟩
      ⟨411539, 411349557745615430, 411352730760635390, 725756425004208, 725765817214306⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0xe939ca719c9a29cb429cce304e73a102404ce3d4f44a50e471224a042 23
  decide +kernel

/-- Weaken the sharp segment on [406539, 411539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch406539 :
    Segment Valid highEstimate
      ⟨406539, 406316596094030235, 406319734927542269, 719293395548567, 719302786537951⟩
      ⟨411539, 411349557745615430, 411352730760635390, 725756425004208, 725765817214306⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch406539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
