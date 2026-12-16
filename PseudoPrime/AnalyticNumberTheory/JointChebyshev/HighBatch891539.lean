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

/-! # Packed joint certificate on [891539, 896539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 13 packed cells from the specified valid prefix at 891539.
The exit prefix at 896539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch891539 :
    Segment Valid (sharpEstimate 0)
      ⟨891539, 891694581140459969, 891700882763878255, 1039369630891237, 1039382218633003⟩
      ⟨896539, 896805970329026330, 896812292898368999, 1039369630891237, 1039382218633003⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x18461db361da17ad735edb368d556c460 13
  decide +kernel

/-- Weaken the sharp segment on [891539, 896539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch891539 :
    Segment Valid highEstimate
      ⟨891539, 891694581140459969, 891700882763878255, 1039369630891237, 1039382218633003⟩
      ⟨896539, 896805970329026330, 896812292898368999, 1039369630891237, 1039382218633003⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch891539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
