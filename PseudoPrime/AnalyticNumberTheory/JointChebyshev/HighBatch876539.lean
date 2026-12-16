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

/-! # Packed joint certificate on [876539, 881539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 12 packed cells from the specified valid prefix at 876539.
The exit prefix at 881539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch876539 :
    Segment Valid (sharpEstimate 0)
      ⟨876539, 876756398738757828, 876762633607524403, 1025680005678137, 1025692448270876⟩
      ⟨881539, 881909430338492309, 881915694672363901, 1032522688658498, 1032535178279526⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x739cb88e1b75df3705895a55b52484 12
  decide +kernel

/-- Weaken the sharp segment on [876539, 881539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch876539 :
    Segment Valid highEstimate
      ⟨876539, 876756398738757828, 876762633607524403, 1025680005678137, 1025692448270876⟩
      ⟨881539, 881909430338492309, 881915694672363901, 1032522688658498, 1032535178279526⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch876539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
