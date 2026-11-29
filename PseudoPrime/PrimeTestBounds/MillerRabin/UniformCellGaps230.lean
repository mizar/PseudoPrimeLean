/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformGapScalar

/-! # Endpoint certificates for the coefficient 0.23 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The rational inputs certify the base gap at this radius endpoint. -/
private theorem endpoint_1 :
    (159667 / 100000) ≤
      uniformAnalyticGap (80 / 100) (8340576562283 / 4000000000000)
        (6977934866420007 / 100000000000000) := by
  have h :=
    uniform_gap_at_le (η := 80 / 100) (τ := (8340576562283 / 4000000000000)) (g :=
      (159667 / 100000)) (r := (6977934866420007 / 100000000000000)) (j := 13) (l :=
      (4245338107 / 500000000)) (P := (10412376699 / 100000000000000)) (S :=
      (726568863933 / 100000000000000)) (T := (86978783089 / 100000000000000)) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (by
        norm_num only [uniformGapEndpoint, Rat.cast_div, Rat.cast_ofNat, quarterMomentPolynomial,
          Analysis.logPowerTailPoly])
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

/-- The rational inputs certify the base gap at this radius endpoint. -/
private theorem endpoint_2 :
    (9501 / 12500) ≤
      uniformAnalyticGap (80 / 100) (8340576562283 / 4000000000000)
        (459800347297607 / 5000000000000) := by
  have h :=
    uniform_gap_at_le (η := 80 / 100) (τ := (8340576562283 / 4000000000000)) (g := (9501 / 12500))
      (r := (459800347297607 / 5000000000000)) (j := 14) (l := (9042708921 / 1000000000)) (P :=
      (2868108237 / 50000000000000)) (S := (263751432581 / 50000000000000)) (T :=
      (13751978549 / 25000000000000)) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (by
        norm_num only [uniformGapEndpoint, Rat.cast_div, Rat.cast_ofNat, quarterMomentPolynomial,
          Analysis.logPowerTailPoly])
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

/-- The rational inputs certify the base gap at this radius endpoint. -/
private theorem endpoint_3 :
    (55131 / 200000) ≤
      uniformAnalyticGap (80 / 100) (8340576562283 / 4000000000000)
        (5152521492859103 / 50000000000000) := by
  have h :=
    uniform_gap_at_le (η := 80 / 100) (τ := (8340576562283 / 4000000000000)) (g := (55131 / 200000))
      (r := (5152521492859103 / 50000000000000)) (j := 14) (l := (1158804621 / 125000000)) (P :=
      (560689507 / 12500000000000)) (S := (462234357469 / 100000000000000)) (T :=
      (45534158949 / 100000000000000)) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (by
        norm_num only [uniformGapEndpoint, Rat.cast_div, Rat.cast_ofNat, quarterMomentPolynomial,
          Analysis.logPowerTailPoly])
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

/-- The rational inputs certify the base gap at this radius endpoint. -/
private theorem endpoint_4 :
    (-59721 / 250000) ≤
      uniformAnalyticGap (80 / 100) (8340576562283 / 4000000000000)
        (11414079025484273 / 100000000000000) := by
  have h :=
    uniform_gap_at_le (η := 80 / 100) (τ := (8340576562283 / 4000000000000)) (g :=
      (-59721 / 250000)) (r := (11414079025484273 / 100000000000000)) (j := 14) (l :=
      (2368716347 / 250000000)) (P := (1798447293 / 50000000000000)) (S :=
      (102638097557 / 25000000000000)) (T := (38428032331 / 100000000000000)) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (by
        norm_num only [uniformGapEndpoint, Rat.cast_div, Rat.cast_ofNat, quarterMomentPolynomial,
          Analysis.logPowerTailPoly])
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

/-- The endpoint bounds propagate over the radius interval by concavity. -/
public theorem gap_230_2 {r : ℝ}
    (hr : r ∈ Set.Icc (6977934866420007 / 100000000000000) (459800347297607 / 5000000000000)) :
    (9501 / 12500) ≤ uniformAnalyticGap (80 / 100) (8340576562283 / 4000000000000) r := by
  exact
    uniform_gap_ge_on (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only)
      ((by norm_num only : ((9501 / 12500) : ℝ) ≤ (159667 / 100000)).trans endpoint_1)
      ((by norm_num only : ((9501 / 12500) : ℝ) ≤ (9501 / 12500)).trans endpoint_2) hr

/-- The endpoint bounds propagate over the radius interval by concavity. -/
public theorem gap_230_3 {r : ℝ}
    (hr : r ∈ Set.Icc (459800347297607 / 5000000000000) (5152521492859103 / 50000000000000)) :
    (55131 / 200000) ≤ uniformAnalyticGap (80 / 100) (8340576562283 / 4000000000000) r := by
  exact
    uniform_gap_ge_on (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only)
      ((by norm_num only : ((55131 / 200000) : ℝ) ≤ (9501 / 12500)).trans endpoint_2)
      ((by norm_num only : ((55131 / 200000) : ℝ) ≤ (55131 / 200000)).trans endpoint_3) hr

/-- The endpoint bounds propagate over the radius interval by concavity. -/
public theorem gap_230_4 {r : ℝ}
    (hr : r ∈ Set.Icc (5152521492859103 / 50000000000000) (11414079025484273 / 100000000000000)) :
    (-59721 / 250000) ≤ uniformAnalyticGap (80 / 100) (8340576562283 / 4000000000000) r := by
  exact
    uniform_gap_ge_on (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only)
      ((by norm_num only : ((-59721 / 250000) : ℝ) ≤ (55131 / 200000)).trans endpoint_3)
      ((by norm_num only : ((-59721 / 250000) : ℝ) ≤ (-59721 / 250000)).trans endpoint_4) hr

end PseudoPrime.PrimeTestBounds.MillerRabin
