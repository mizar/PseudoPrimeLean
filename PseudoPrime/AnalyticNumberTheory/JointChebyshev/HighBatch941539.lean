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

/-! # Packed joint certificate on [941539, 946539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 12 packed cells from the specified valid prefix at 941539.
The exit prefix at 946539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch941539 :
    Segment Valid (sharpEstimate 0)
      ⟨941539, 941762472428818080, 941768969632513838, 1067965440766627, 1067978159843455⟩
      ⟨946539, 946694669996915947, 946701188663639853, 1074843766737711, 1074856551461252⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x729b76eda1705ab63d977ade183c32 12
  decide +kernel

/-- Weaken the sharp segment on [941539, 946539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch941539 :
    Segment Valid highEstimate
      ⟨941539, 941762472428818080, 941768969632513838, 1067965440766627, 1067978159843455⟩
      ⟨946539, 946694669996915947, 946701188663639853, 1074843766737711, 1074856551461252⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch941539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
