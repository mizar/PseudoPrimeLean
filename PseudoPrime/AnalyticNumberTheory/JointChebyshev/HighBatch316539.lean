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

/-! # Packed joint certificate on [316539, 321539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 16 packed cells from the specified valid prefix at 316539.
The exit prefix at 321539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch316539 :
    Segment Valid (sharpEstimate 0)
      ⟨316539, 316365808709960758, 316368301162602864, 623502246523567, 623510040891681⟩
      ⟨321539, 321593397510605728, 321595949965862868, 629835526100654, 629843334818269⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x390e343d0a425564896f589675e5374dd4957d50 16
  decide +kernel

/-- Weaken the sharp segment on [316539, 321539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch316539 :
    Segment Valid highEstimate
      ⟨316539, 316365808709960758, 316368301162602864, 623502246523567, 623510040891681⟩
      ⟨321539, 321593397510605728, 321595949965862868, 629835526100654, 629843334818269⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch316539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
