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

/-! # Packed joint certificate on [411539, 416539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 19 packed cells from the specified valid prefix at 411539.
The exit prefix at 416539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch411539 :
    Segment Valid (sharpEstimate 0)
      ⟨411539, 411349557745615430, 411352730760635390, 725756425004208, 725765817214306⟩
      ⟨416539, 416438995831443231, 416442194748141419, 732222569694224, 732231972890661⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      0x10c50d695a51b474e831cb429cb536cdb4d54343d5c50c81 19
  decide +kernel

/-- Weaken the sharp segment on [411539, 416539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch411539 :
    Segment Valid highEstimate
      ⟨411539, 411349557745615430, 411352730760635390, 725756425004208, 725765817214306⟩
      ⟨416539, 416438995831443231, 416442194748141419, 732222569694224, 732231972890661⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch411539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
