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

/-! # Packed joint certificate on [651539, 656539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 13 packed cells from the specified valid prefix at 651539.
The exit prefix at 656539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch651539 :
    Segment Valid (sharpEstimate 0)
      ⟨651539, 651316027203783601, 651320913964596621, 887461196452993, 887472396843589⟩
      ⟨656539, 656330909011565733, 656335872066887132, 894156994899402, 894168258571258⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x1625a12656d8460d5a6499f769d47511c 13
  decide +kernel

/-- Weaken the sharp segment on [651539, 656539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch651539 :
    Segment Valid highEstimate
      ⟨651539, 651316027203783601, 651320913964596621, 887461196452993, 887472396843589⟩
      ⟨656539, 656330909011565733, 656335872066887132, 894156994899402, 894168258571258⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch651539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
