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

/-! # Packed joint certificate on [21539, 26539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 67 packed cells from the specified valid prefix at 21539.
The exit prefix at 26539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch21539 :
    Segment Valid (sharpEstimate 1938)
      ⟨21539, 21517387920455064, 21517611333191912, 171201049835284, 171202440239984⟩
      ⟨26539, 26527428612908453, 26527688716979515, 189645814688954, 189647453908190⟩ := by
  apply
    sharp_batch (w := 2500) (v := 1938) (by decide) (by decide) (by decide)
      (by
        intro _; norm_num only)
      (0x2c1d0dc350bc3b0cc4f194711b06e194641bc6f1bc641bc65194791946518c5a +
        0x42f11c3114441194681885313c410fc3d0cc1f0240702c040301102c100600f0 * 2 ^ 256 +
        0x521cc5d18c641604514c5b18c651ac591646513 * 2 ^ 512)
      67
  decide +kernel

/-- Weaken the sharp segment on [21539, 26539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch21539 :
    Segment Valid highEstimate
      ⟨21539, 21517387920455064, 21517611333191912, 171201049835284, 171202440239984⟩
      ⟨26539, 26527428612908453, 26527688716979515, 189645814688954, 189647453908190⟩ := by
  exact sharp_to_high sharpBatch21539

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
