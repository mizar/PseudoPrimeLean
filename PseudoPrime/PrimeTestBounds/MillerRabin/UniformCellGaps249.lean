/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformGapScalar

/-! # Endpoint certificates for the coefficient 0.249 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The rational inputs certify the base gap at this radius endpoint. -/
private theorem endpoint_1 :
    (535029 / 200000) ≤
      uniformAnalyticGap (81 / 100) (200401204014051 / 100000000000000)
        (636223722443607 / 25000000000000) := by
  have h :=
    uniform_gap_at_le (η := 81 / 100) (τ := (200401204014051 / 100000000000000)) (g :=
      (535029 / 200000)) (r := (636223722443607 / 25000000000000)) (j := 10) (l :=
      (6473348893 / 1000000000)) (P := (91992648977 / 100000000000000)) (S :=
      (1828997049 / 78125000000)) (T := (464074867761 / 100000000000000)) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (by
        norm_num only [uniformGapEndpoint, Rat.cast_div, Rat.cast_ofNat, quarterMomentPolynomial,
          Analysis.logPowerTailPoly])
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

/-- The rational inputs certify the base gap at this radius endpoint. -/
private theorem endpoint_2 :
    (44272 / 15625) ≤
      uniformAnalyticGap (81 / 100) (200401204014051 / 100000000000000)
        (3517942935864651 / 25000000000000) := by
  have h :=
    uniform_gap_at_le (η := 81 / 100) (τ := (200401204014051 / 100000000000000)) (g :=
      (44272 / 15625)) (r := (3517942935864651 / 25000000000000)) (j := 15) (l :=
      (989351177 / 100000000)) (P := (2288582811 / 100000000000000)) (S :=
      (161022074453 / 50000000000000)) (T := (13574099443 / 50000000000000)) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (by
        norm_num only [uniformGapEndpoint, Rat.cast_div, Rat.cast_ofNat, quarterMomentPolynomial,
          Analysis.logPowerTailPoly])
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

/-- The rational inputs certify the base gap at this radius endpoint. -/
private theorem endpoint_3 :
    (44328 / 15625) ≤
      uniformAnalyticGap (80 / 100) (200401204014051 / 100000000000000)
        (3517942935864651 / 25000000000000) := by
  have h :=
    uniform_gap_at_le (η := 80 / 100) (τ := (200401204014051 / 100000000000000)) (g :=
      (44328 / 15625)) (r := (3517942935864651 / 25000000000000)) (j := 15) (l :=
      (989351177 / 100000000)) (P := (2288582811 / 100000000000000)) (S :=
      (161022074453 / 50000000000000)) (T := (13574099443 / 50000000000000)) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (by
        norm_num only [uniformGapEndpoint, Rat.cast_div, Rat.cast_ofNat, quarterMomentPolynomial,
          Analysis.logPowerTailPoly])
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

/-- The rational inputs certify the base gap at this radius endpoint. -/
private theorem endpoint_4 :
    (-104443 / 1000000) ≤
      uniformAnalyticGap (80 / 100) (200401204014051 / 100000000000000)
        (1279932429857139 / 5000000000000) := by
  have h :=
    uniform_gap_at_le (η := 80 / 100) (τ := (200401204014051 / 100000000000000)) (g :=
      (-104443 / 1000000)) (r := (1279932429857139 / 5000000000000)) (j := 16) (l :=
      (5545124659 / 500000000)) (P := (78552717 / 12500000000000)) (S :=
      (10054216957 / 6250000000000)) (T := (10054482347 / 100000000000000)) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (by
        norm_num only [uniformGapEndpoint, Rat.cast_div, Rat.cast_ofNat, quarterMomentPolynomial,
          Analysis.logPowerTailPoly])
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

/-- The endpoint bounds propagate over the radius interval by concavity. -/
public theorem gap_249_1 {r : ℝ}
    (hr : r ∈ Set.Icc (636223722443607 / 25000000000000) (3517942935864651 / 25000000000000)) :
    (535029 / 200000) ≤ uniformAnalyticGap (81 / 100) (200401204014051 / 100000000000000) r := by
  exact
    uniform_gap_ge_on (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only)
      ((by norm_num only : ((535029 / 200000) : ℝ) ≤ (535029 / 200000)).trans endpoint_1)
      ((by norm_num only : ((535029 / 200000) : ℝ) ≤ (44272 / 15625)).trans endpoint_2) hr

/-- The endpoint bounds propagate over the radius interval by concavity. -/
public theorem gap_249_2 {r : ℝ}
    (hr : r ∈ Set.Icc (3517942935864651 / 25000000000000) (1279932429857139 / 5000000000000)) :
    (-104443 / 1000000) ≤ uniformAnalyticGap (80 / 100) (200401204014051 / 100000000000000) r := by
  exact
    uniform_gap_ge_on (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only)
      ((by norm_num only : ((-104443 / 1000000) : ℝ) ≤ (44328 / 15625)).trans endpoint_3)
      ((by norm_num only : ((-104443 / 1000000) : ℝ) ≤ (-104443 / 1000000)).trans endpoint_4) hr

end PseudoPrime.PrimeTestBounds.MillerRabin
