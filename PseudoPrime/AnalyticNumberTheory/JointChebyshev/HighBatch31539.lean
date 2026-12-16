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

/-! # Packed joint certificate on [31539, 36539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 57 packed cells from the specified valid prefix at 31539.
The exit prefix at 36539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch31539 :
    Segment Valid (sharpEstimate 1938)
      ⟨31539, 31490795457507930, 31491082208347120, 211009782613755, 211011781826428⟩
      ⟨36539, 36515041254833651, 36515384263520497, 227341083034046, 227343370272661⟩ := by
  apply
    sharp_batch (w := 2500) (v := 1938) (by decide) (by decide) (by decide)
      (by
        intro _; norm_num only)
      (0x8c731c4591a44f12c491145512c6b16467194631ac552646b1cc7d220721cc32 +
        0x414078130602a0cc330f4331205d1747c1c46c1a074214711ec5317c4d104491 * 2 ^ 256 +
        0x4e148521483d0a * 2 ^ 512)
      57
  decide +kernel

/-- Weaken the sharp segment on [31539, 36539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch31539 :
    Segment Valid highEstimate
      ⟨31539, 31490795457507930, 31491082208347120, 211009782613755, 211011781826428⟩
      ⟨36539, 36515041254833651, 36515384263520497, 227341083034046, 227343370272661⟩ := by
  exact sharp_to_high sharpBatch31539

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
