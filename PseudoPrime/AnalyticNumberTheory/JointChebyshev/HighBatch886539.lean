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

/-! # Packed joint certificate on [886539, 891539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 12 packed cells from the specified valid prefix at 886539.
The exit prefix at 891539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch886539 :
    Segment Valid (sharpEstimate 0)
      ⟨886539, 886818139254799858, 886824436236879330, 1039369630891237, 1039382218633003⟩
      ⟨891539, 891694581140459969, 891700882763878255, 1039369630891237, 1039382218633003⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x6c1c164da366d6f565c77262187ca2 12
  decide +kernel

/-- Weaken the sharp segment on [886539, 891539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch886539 :
    Segment Valid highEstimate
      ⟨886539, 886818139254799858, 886824436236879330, 1039369630891237, 1039382218633003⟩
      ⟨891539, 891694581140459969, 891700882763878255, 1039369630891237, 1039382218633003⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch886539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
