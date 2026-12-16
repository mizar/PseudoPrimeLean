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

/-! # Packed joint certificate on [81539, 86539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 31 packed cells from the specified valid prefix at 81539.
The exit prefix at 86539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch81539 :
    Segment Valid (sharpEstimate 1938)
      ⟨81539, 81557656554439411, 81558397564588102, 340448479726655, 340452523982820⟩
      ⟨86539, 86566559281221489, 86567344155290023, 348961863957856, 348966058918126⟩ := by
  apply
    sharp_batch (w := 2500) (v := 1938) (by decide) (by decide) (by decide)
      (by
        intro _; norm_num only)
      (0xf477194751b49f2cca32049127cbf344c2250b134cc332ccf2f4da3189f2c448 +
        0xa029c8b23c6b1 * 2 ^ 256)
      31
  decide +kernel

/-- Weaken the sharp segment on [81539, 86539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch81539 :
    Segment Valid highEstimate
      ⟨81539, 81557656554439411, 81558397564588102, 340448479726655, 340452523982820⟩
      ⟨86539, 86566559281221489, 86567344155290023, 348961863957856, 348966058918126⟩ := by
  exact sharp_to_high sharpBatch81539

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
