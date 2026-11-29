/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformGapScalar

/-! # Endpoint certificates for the coefficient 0.245 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The rational inputs certify the base gap at this radius endpoint. -/
private theorem endpoint_1 :
    (246723 / 100000) ≤
      uniformAnalyticGap (81 / 100) (202030508910443 / 100000000000000)
        (1262185604417987 / 50000000000000) := by
  have h :=
    uniform_gap_at_le (η := 81 / 100) (τ := (202030508910443 / 100000000000000)) (g :=
      (246723 / 100000)) (r := (1262185604417987 / 50000000000000)) (j := 10) (l :=
      (201786069 / 31250000)) (P := (23403944373 / 25000000000000)) (S :=
      (236320973387 / 10000000000000)) (T := (470354883687 / 100000000000000)) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (by
        norm_num only [uniformGapEndpoint, Rat.cast_div, Rat.cast_ofNat, quarterMomentPolynomial,
          Analysis.logPowerTailPoly])
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

/-- The rational inputs certify the base gap at this radius endpoint. -/
private theorem endpoint_2 :
    (127833 / 50000) ≤
      uniformAnalyticGap (81 / 100) (202030508910443 / 100000000000000)
        (11730901499884823 / 100000000000000) := by
  have h :=
    uniform_gap_at_le (η := 81 / 100) (τ := (202030508910443 / 100000000000000)) (g :=
      (127833 / 50000)) (r := (11730901499884823 / 100000000000000)) (j := 14) (l :=
      (1191202903 / 125000000)) (P := (3390347403 / 100000000000000)) (S :=
      (79543662801 / 20000000000000)) (T := (1468824429 / 4000000000000)) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (by
        norm_num only [uniformGapEndpoint, Rat.cast_div, Rat.cast_ofNat, quarterMomentPolynomial,
          Analysis.logPowerTailPoly])
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

/-- The rational inputs certify the base gap at this radius endpoint. -/
private theorem endpoint_3 :
    (512049 / 200000) ≤
      uniformAnalyticGap (80 / 100) (202030508910443 / 100000000000000)
        (11730901499884823 / 100000000000000) := by
  have h :=
    uniform_gap_at_le (η := 80 / 100) (τ := (202030508910443 / 100000000000000)) (g :=
      (512049 / 200000)) (r := (11730901499884823 / 100000000000000)) (j := 14) (l :=
      (1191202903 / 125000000)) (P := (3390347403 / 100000000000000)) (S :=
      (79543662801 / 20000000000000)) (T := (1468824429 / 4000000000000)) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (by
        norm_num only [uniformGapEndpoint, Rat.cast_div, Rat.cast_ofNat, quarterMomentPolynomial,
          Analysis.logPowerTailPoly])
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

/-- The rational inputs certify the base gap at this radius endpoint. -/
private theorem endpoint_4 :
    (261291 / 200000) ≤
      uniformAnalyticGap (80 / 100) (202030508910443 / 100000000000000)
        (510442707669039 / 3125000000000) := by
  have h :=
    uniform_gap_at_le (η := 80 / 100) (τ := (202030508910443 / 100000000000000)) (g :=
      (261291 / 200000)) (r := (510442707669039 / 3125000000000)) (j := 15) (l :=
      (10191688251 / 1000000000)) (P := (103655067 / 6250000000000)) (S :=
      (54179812343 / 20000000000000)) (T := (21196248861 / 100000000000000)) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (by
        norm_num only [uniformGapEndpoint, Rat.cast_div, Rat.cast_ofNat, quarterMomentPolynomial,
          Analysis.logPowerTailPoly])
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

/-- The rational inputs certify the base gap at this radius endpoint. -/
private theorem endpoint_5 :
    (-16271 / 125000) ≤
      uniformAnalyticGap (80 / 100) (202030508910443 / 100000000000000)
        (20937431790933673 / 100000000000000) := by
  have h :=
    uniform_gap_at_le (η := 80 / 100) (τ := (202030508910443 / 100000000000000)) (g :=
      (-16271 / 125000)) (r := (20937431790933673 / 100000000000000)) (j := 16) (l :=
      (106882473 / 10000000)) (P := (970075277 / 100000000000000)) (S :=
      (101554424467 / 50000000000000)) (T := (1403676859 / 10000000000000)) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (by
        norm_num only [uniformGapEndpoint, Rat.cast_div, Rat.cast_ofNat, quarterMomentPolynomial,
          Analysis.logPowerTailPoly])
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

/-- The endpoint bounds propagate over the radius interval by concavity. -/
public theorem gap_245_1 {r : ℝ}
    (hr : r ∈ Set.Icc (1262185604417987 / 50000000000000) (11730901499884823 / 100000000000000)) :
    (246723 / 100000) ≤ uniformAnalyticGap (81 / 100) (202030508910443 / 100000000000000) r := by
  exact
    uniform_gap_ge_on (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only)
      ((by norm_num only : ((246723 / 100000) : ℝ) ≤ (246723 / 100000)).trans endpoint_1)
      ((by norm_num only : ((246723 / 100000) : ℝ) ≤ (127833 / 50000)).trans endpoint_2) hr

/-- The endpoint bounds propagate over the radius interval by concavity. -/
public theorem gap_245_2 {r : ℝ}
    (hr : r ∈ Set.Icc (11730901499884823 / 100000000000000) (510442707669039 / 3125000000000)) :
    (261291 / 200000) ≤ uniformAnalyticGap (80 / 100) (202030508910443 / 100000000000000) r := by
  exact
    uniform_gap_ge_on (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only)
      ((by norm_num only : ((261291 / 200000) : ℝ) ≤ (512049 / 200000)).trans endpoint_3)
      ((by norm_num only : ((261291 / 200000) : ℝ) ≤ (261291 / 200000)).trans endpoint_4) hr

/-- The endpoint bounds propagate over the radius interval by concavity. -/
public theorem gap_245_3 {r : ℝ}
    (hr : r ∈ Set.Icc (510442707669039 / 3125000000000) (20937431790933673 / 100000000000000)) :
    (-16271 / 125000) ≤ uniformAnalyticGap (80 / 100) (202030508910443 / 100000000000000) r := by
  exact
    uniform_gap_ge_on (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only)
      ((by norm_num only : ((-16271 / 125000) : ℝ) ≤ (261291 / 200000)).trans endpoint_4)
      ((by norm_num only : ((-16271 / 125000) : ℝ) ≤ (-16271 / 125000)).trans endpoint_5) hr

end PseudoPrime.PrimeTestBounds.MillerRabin
