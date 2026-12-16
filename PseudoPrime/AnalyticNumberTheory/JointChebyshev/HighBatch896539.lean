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

/-! # Packed joint certificate on [896539, 901539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 11 packed cells from the specified valid prefix at 896539.
The exit prefix at 901539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch896539 :
    Segment Valid (sharpEstimate 0)
      ⟨896539, 896805970329026330, 896812292898368999, 1039369630891237, 1039382218633003⟩
      ⟨901539, 901720685380952995, 901727049257808867, 1046222929973740, 1046235522765251⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x1d671da35cd696b5e58d63785d4c 11
  decide +kernel

/-- Weaken the sharp segment on [896539, 901539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch896539 :
    Segment Valid highEstimate
      ⟨896539, 896805970329026330, 896812292898368999, 1039369630891237, 1039382218633003⟩
      ⟨901539, 901720685380952995, 901727049257808867, 1046222929973740, 1046235522765251⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch896539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
