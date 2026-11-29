/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.NumberTheory.Chebyshev
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPsiCertificates

/-! # Certified Chebyshev lower bound on a finite interval -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Checked prime-power prefixes imply `x - 600 ≤ psi x` throughout
`[47680, 50000)`. Monotonicity transfers each prefix to its half-open cell. -/
theorem psi_lower_47680_50000 {x : ℝ} (ha : 47680 ≤ x) (hb : x < 50000) :
    x - 600 ≤ Chebyshev.psi x := by
  by_cases h48192 : x < 48192
  · have hstart : (47680 : ℝ) ≤ x := ha
    have hp : (47616 : ℝ) ≤ Chebyshev.psi 47680 := psi_prefix_47680
    have hm := Chebyshev.psi_mono hstart
    linarith only [hp, hm, h48192]
  by_cases h48704 : x < 48704
  · have hstart : (48192 : ℝ) ≤ x := by linarith only [h48192]
    have hp : (48122 : ℝ) ≤ Chebyshev.psi 48192 := psi_prefix_48192
    have hm := Chebyshev.psi_mono hstart
    linarith only [hp, hm, h48704]
  by_cases h49216 : x < 49216
  · have hstart : (48704 : ℝ) ≤ x := by linarith only [h48704]
    have hp : (48629 : ℝ) ≤ Chebyshev.psi 48704 := psi_prefix_48704
    have hm := Chebyshev.psi_mono hstart
    linarith only [hp, hm, h49216]
  by_cases h49728 : x < 49728
  · have hstart : (49216 : ℝ) ≤ x := by linarith only [h49216]
    have hp : (49191 : ℝ) ≤ Chebyshev.psi 49216 := psi_prefix_49216
    have hm := Chebyshev.psi_mono hstart
    linarith only [hp, hm, h49728]
  have hstart : (49728 : ℝ) ≤ x := by linarith only [h49728]
  have hp : (49688 : ℝ) ≤ Chebyshev.psi 49728 := psi_prefix_49728
  have hm := Chebyshev.psi_mono hstart
  linarith only [hp, hm, hb]

end PseudoPrime.PrimeTestBounds.MillerRabin
