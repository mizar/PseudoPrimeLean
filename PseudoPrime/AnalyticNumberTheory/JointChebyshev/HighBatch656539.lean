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

/-! # Packed joint certificate on [656539, 661539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 14 packed cells from the specified valid prefix at 656539.
The exit prefix at 661539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch656539 :
    Segment Valid (sharpEstimate 0)
      ⟨656539, 656330909011565733, 656335872066887132, 894156994899402, 894168258571258⟩
      ⟨661539, 661402273677101359, 661407243801120149, 900855262095811, 900866620298927⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x5cd5b571834e94e5dd69501685a99f71ced 14
  decide +kernel

/-- Weaken the sharp segment on [656539, 661539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch656539 :
    Segment Valid highEstimate
      ⟨656539, 656330909011565733, 656335872066887132, 894156994899402, 894168258571258⟩
      ⟨661539, 661402273677101359, 661407243801120149, 900855262095811, 900866620298927⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch656539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
