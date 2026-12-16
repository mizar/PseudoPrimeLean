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

/-! # Packed joint certificate on [581539, 586539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 10 packed cells from the specified valid prefix at 581539.
The exit prefix at 586539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch581539 :
    Segment Valid (sharpEstimate 0)
      ⟨581539, 581568358105352654, 581572589078747123, 860816745119682, 860827778673321⟩
      ⟨586539, 586587342277331237, 586591639149956020, 860816745119682, 860827778673321⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x77215815d37be3f74e0b745d8 10
  decide +kernel

/-- Weaken the sharp segment on [581539, 586539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch581539 :
    Segment Valid highEstimate
      ⟨581539, 581568358105352654, 581572589078747123, 860816745119682, 860827778673321⟩
      ⟨586539, 586587342277331237, 586591639149956020, 860816745119682, 860827778673321⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch581539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
