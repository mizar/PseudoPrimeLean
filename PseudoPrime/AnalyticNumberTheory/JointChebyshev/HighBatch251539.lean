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

/-! # Packed joint certificate on [251539, 256539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 17 packed cells from the specified valid prefix at 251539.
The exit prefix at 256539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch251539 :
    Segment Valid (sharpEstimate 0)
      ⟨251539, 251645861104826777, 251647743667137801, 571580126340599, 571586668000734⟩
      ⟨256539, 256605331295637934, 256607231429693859, 577800715583523, 577807356830686⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x1244c50d4f51d64d384411f65d2c3e90f45cf541ce2 17
  decide +kernel

/-- Weaken the sharp segment on [251539, 256539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch251539 :
    Segment Valid highEstimate
      ⟨251539, 251645861104826777, 251647743667137801, 571580126340599, 571586668000734⟩
      ⟨256539, 256605331295637934, 256607231429693859, 577800715583523, 577807356830686⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch251539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
