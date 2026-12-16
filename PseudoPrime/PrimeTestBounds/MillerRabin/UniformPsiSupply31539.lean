/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.JointChebyshev.FirstHighPrefix
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch6539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch11539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch16539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch21539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch26539

/-! # The four-fifths Chebyshev lower bound below 31539 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The finite joint bands give Chebyshev's lower bound with error
0.8√x throughout [3500, 31539). -/
public theorem psi80_before31539 {x : ℝ} (hl : 3500 ≤ x) (hr : x < 31539) :
    x - (4 / 5 : ℝ) * Real.sqrt x ≤ Chebyshev.psi x := by
  rcases lt_or_ge x 6539 with hx6539 | hx6539
  · have hh := AnalyticNumberTheory.JointChebyshev.first_sharp_prefix.2 x hl hx6539
    linarith only [(abs_le.mp hh.1).1, Real.sqrt_nonneg x]
  have h6539 := AnalyticNumberTheory.JointChebyshev.first_sharp_prefix.1
  have h := AnalyticNumberTheory.JointChebyshev.sharpBatch6539 h6539
  rcases lt_or_ge x 11539 with hx11539 | hx11539
  · linarith only [(abs_le.mp (h.2 x hx6539 hx11539).1).1, Real.sqrt_nonneg x]
  have h11539 := h.1
  have h := AnalyticNumberTheory.JointChebyshev.sharpBatch11539 h11539
  rcases lt_or_ge x 16539 with hx16539 | hx16539
  · linarith only [(abs_le.mp (h.2 x hx11539 hx16539).1).1, Real.sqrt_nonneg x]
  have h16539 := h.1
  have h := AnalyticNumberTheory.JointChebyshev.sharpBatch16539 h16539
  rcases lt_or_ge x 21539 with hx21539 | hx21539
  · linarith only [(abs_le.mp (h.2 x hx16539 hx21539).1).1, Real.sqrt_nonneg x]
  have h21539 := h.1
  have h := AnalyticNumberTheory.JointChebyshev.sharpBatch21539 h21539
  rcases lt_or_ge x 26539 with hx26539 | hx26539
  · linarith only [(abs_le.mp (h.2 x hx21539 hx26539).1).1, Real.sqrt_nonneg x]
  have h26539 := h.1
  have h := AnalyticNumberTheory.JointChebyshev.sharpBatch26539 h26539
  linarith only [(abs_le.mp (h.2 x hx26539 hr).1).1, Real.sqrt_nonneg x]

end PseudoPrime.PrimeTestBounds.MillerRabin
