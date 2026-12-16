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

/-! # Packed joint certificate on [311539, 316539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 29 packed cells from the specified valid prefix at 311539.
The exit prefix at 316539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch311539 :
    Segment Valid (sharpEstimate 0)
      ⟨311539, 311264949902066446, 311267422545720665, 623502246523567, 623510040891681⟩
      ⟨316539, 316365808709960758, 316368301162602864, 623502246523567, 623510040891681⟩ := by
  apply
    sharp_batch (w := 2500) (v := 0) (by decide) (by decide) (by decide)
      (by
        intro h; exact (h rfl).elim)
      (0xc0591c47d2908a25ca42c0b02f48b2f0bd3c1163bcfd358ca2f4d52f8ca38c24 + 0x881c47e1 * 2 ^ 256) 29
  decide +kernel

/-- Weaken the sharp segment on [311539, 316539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch311539 :
    Segment Valid highEstimate
      ⟨311539, 311264949902066446, 311267422545720665, 623502246523567, 623510040891681⟩
      ⟨316539, 316365808709960758, 316368301162602864, 623502246523567, 623510040891681⟩ := by
  exact sharp_to_high (sharp_defect sharpBatch311539 (by decide +kernel))

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
