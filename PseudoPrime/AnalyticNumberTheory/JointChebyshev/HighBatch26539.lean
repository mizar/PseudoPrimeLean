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

/-! # Packed joint certificate on [26539, 31539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 54 packed cells from the specified valid prefix at 26539.
The exit prefix at 31539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch26539 :
    Segment Valid (sharpEstimate 1938)
      ⟨26539, 26527428612908453, 26527688716979515, 189645814688954, 189647453908190⟩
      ⟨31539, 31490795457507930, 31491082208347120, 211009782613755, 211011781826428⟩ := by
  apply
    sharp_batch (w := 2500) (v := 1938) (by decide) (by decide) (by decide)
      (by
        intro _; norm_num only)
      (0x94591ac651f46f1a85611c5d198661485211c3e11834148520f4471485c21842 +
        0x457168541b07d1d85c16c3c11c5b1c0741c4661945211c5317c55164631b45d1 * 2 ^ 256 +
        0x1c85119 * 2 ^ 512)
      54
  decide +kernel

/-- Weaken the sharp segment on [26539, 31539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch26539 :
    Segment Valid highEstimate
      ⟨26539, 26527428612908453, 26527688716979515, 189645814688954, 189647453908190⟩
      ⟨31539, 31490795457507930, 31491082208347120, 211009782613755, 211011781826428⟩ := by
  exact sharp_to_high sharpBatch26539

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
