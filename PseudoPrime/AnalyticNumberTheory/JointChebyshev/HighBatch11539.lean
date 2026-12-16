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

/-! # Packed joint certificate on [11539, 16539) -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Replay 91 packed cells from the specified valid prefix at 11539.
The exit prefix at 16539 and the sharp bounds hold by kernel reduction. -/
public theorem sharpBatch11539 :
    Segment Valid (sharpEstimate 1938)
      ⟨11539, 11521820701190191, 11521949081268747, 131327986379440, 131328717576433⟩
      ⟨16539, 16544435023027948, 16544593292855358, 153426883084412, 153427728502157⟩ := by
  apply
    sharp_batch (w := 2500) (v := 1938) (by decide) (by decide) (by decide)
      (by
        intro _; norm_num only)
      (0x8c391084d12c400e84d134310e4310743c0a0330f43509c3b0ac4510c4d1440a +
        0x459114491144d0d4531405512c2f098250701c0942f098250bc390c03a158521 * 2 ^ 256 +
        0x2e0e0380dc42094380b8240c0381143f0ec430ec4b0f4351043b0e4490bc4710 * 2 ^ 512 +
        0x3a0e01b06c1b07008020120481b0941d070 * 2 ^ 768)
      91
  decide +kernel

/-- Weaken the sharp segment on [11539, 16539) to the original joint estimates.
The unchanged endpoint states support intermediate prime-counting arguments. -/
public theorem batch11539 :
    Segment Valid highEstimate
      ⟨11539, 11521820701190191, 11521949081268747, 131327986379440, 131328717576433⟩
      ⟨16539, 16544435023027948, 16544593292855358, 153426883084412, 153427728502157⟩ := by
  exact sharp_to_high sharpBatch11539

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
