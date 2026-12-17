/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.JointChebyshev.Prefix
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.FirstHighPrefix
import all PseudoPrime.AnalyticNumberTheory.JointChebyshev.SharpFinite
import all PseudoPrime.AnalyticNumberTheory.JointChebyshev.JointSharpReplay
import all PseudoPrime.AnalyticNumberTheory.JointChebyshev.EventReplay
import all PseudoPrime.AnalyticNumberTheory.JointChebyshev.PackedEventReplay
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.JointPackedMask
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch6539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch11539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch16539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch21539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch26539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch31539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch36539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch41539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch46539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch51539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch56539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch61539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch66539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch71539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch76539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch81539

/-! # A sharp psi prefix at 179871 -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Restrict the existing high batches to their valid exit at 176539.
The validity component is independent of the varying theta thresholds. -/
private theorem valid176539 :
    Valid ⟨176539, 176458855475595456, 176460348802168409, 476517386870567, 476523105582838⟩ := by
  have h := first_sharp_prefix.1
  have h := (sharpBatch6539 h).1
  have h := (sharpBatch11539 h).1
  have h := (sharpBatch16539 h).1
  have h := (sharpBatch21539 h).1
  have h := (sharpBatch26539 h).1
  have h := (sharpBatch31539 h).1
  have h := (sharpBatch36539 h).1
  have h := (sharpBatch41539 h).1
  have h := (sharpBatch46539 h).1
  have h := (sharpBatch51539 h).1
  have h := (sharpBatch56539 h).1
  have h := (sharpBatch61539 h).1
  have h := (sharpBatch66539 h).1
  have h := (sharpBatch71539 h).1
  have h := (sharpBatch76539 h).1
  have h := (sharpBatch81539 h).1
  have h := (group86539 h).1
  have h := (group96539 h).1
  have h := (group106539 h).1
  have h := (group121539 h).1
  have h := (group136539 h).1
  have h := (group156539 h).1
  exact h

/-- From the existing prefix, replay 101 cells of length 33 through 179871.
The repeated ten-bit digit 32 encodes the lengths minus one. The resulting
scaled bounds locate the signed psi error at the direct summation cutoff. -/
public theorem psi_prefix_179871 :
    (179863500000000000 : ℝ) ≤ scale * Chebyshev.psi 179871 ∧
      scale * Chebyshev.psi 179871 ≤ (179866000000000000 : ℝ) := by
  have hs :
    Segment Valid (sharpEstimate 0)
      ⟨176539, 176458855475595456, 176460348802168409, 476517386870567, 476523105582838⟩
      ⟨179872, 179863500000000000, 179866000000000000, 483658631419302, 483664422362539⟩ := by
    apply
      sharp_batch (w := 1667) (v := 0) (by decide) (by decide) (by decide) (fun h ↦ (h rfl).elim)
        (32 * ((2 ^ 1010 - 1) / 1023)) 101
    decide +kernel
  have hp : Prefix 179871 179863500000000000 179866000000000000 483658631419302 483664422362539 :=
    (hs valid176539).1.2
  simpa only [Nat.cast_ofNat] using And.intro hp.psiLo hp.psiHi

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
