/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.Analysis.LogTaylorBounds
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPsi08Certificates
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformAnalyticRadius
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformAnalyticWitness
public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformCoefficientCell
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformCredit240
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPsiSupply21539

/-! # Uniform Korselt analytic cell at coefficient 0.235 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The analytic gap has a certified lower bound at the left endpoint. -/
private theorem left_gap :
    (0.01 : ℝ) < uniformAnalyticGap (4 / 5) 2.06284249251759 92.10591729091025 := by
  let r : ℝ := 92.10591729091025
  have hlog : Real.log (r ^ 2) ≤ (9045880 / 1000000 : ℝ) := by
    have h :=
      (Analysis.rationalLogIntervalCheck_sound (N := 848350000 / 100000) (j := 14) (n := 32) (lo :=
          6) (hi := 9045880 / 1000000) (by decide +kernel)).2
    have hu : Real.log (848350000 / 100000 : ℝ) ≤ 9045880 / 1000000 := by
      norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
      exact h
    exact
      (Real.log_le_log (by norm_num only [r])
            (show r ^ 2 ≤ (848350000 / 100000 : ℝ) by norm_num only [r])).trans
        hu
  have hP : (r ^ 2) ^ (-(27 / 25 : ℝ)) ≤ 571661483 / 10000000000000 := by
    simpa only [Nat.cast_ofNat] using
      quarter_rpow_upper (r := r ^ 2) (p := 27) (q := 25) (by norm_num only [r]) (by norm_num only)
        (by decide) (by norm_num only [r])
  have hS : (r ^ 2) ^ (-(29 / 50 : ℝ)) ≤ 52653405161 / 10000000000000 := by
    simpa only [Nat.cast_ofNat] using
      quarter_rpow_upper (r := r ^ 2) (p := 29) (q := 50) (by norm_num only [r]) (by norm_num only)
        (by decide) (by norm_num only [r])
  have hT : (r ^ 2) ^ (-(83 / 100 : ℝ)) ≤ 5486339730 / 10000000000000 := by
    simpa only [Nat.cast_ofNat] using
      quarter_rpow_upper (r := r ^ 2) (p := 83) (q := 100) (by norm_num only [r]) (by norm_num only)
        (by decide) (by norm_num only [r])
  have h :=
    uniform_gap_lower_inputs (η := 4 / 5) (τ := 2.06284249251759) (a := r) (b := r)
      (by norm_num only) (by norm_num only [r]) le_rfl le_rfl (by norm_num only [r]) hlog hP hS hT
  norm_num only [r, quarterMomentPolynomial, Analysis.logPowerTailPoly, Nat.cast_ofNat,
    Nat.cast_one] at h
  linarith only [h]

/-- The analytic gap has a certified lower bound at the middle endpoint. -/
private theorem middle_gap :
    (0.01 : ℝ) < uniformAnalyticGap (4 / 5) 2.06284249251759 132.02749713601330 := by
  let r : ℝ := 132.02749713601330
  have hlog : Real.log (r ^ 2) ≤ (9766022 / 1000000 : ℝ) := by
    have h :=
      (Analysis.rationalLogIntervalCheck_sound (N := 1743126001 / 100000) (j := 15) (n := 32) (lo :=
          6) (hi := 9766022 / 1000000) (by decide +kernel)).2
    have hu : Real.log (1743126001 / 100000 : ℝ) ≤ 9766022 / 1000000 := by
      norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
      exact h
    exact
      (Real.log_le_log (by norm_num only [r])
            (show r ^ 2 ≤ (1743126001 / 100000 : ℝ) by norm_num only [r])).trans
        hu
  have hP : (r ^ 2) ^ (-(27 / 25 : ℝ)) ≤ 262642449 / 10000000000000 := by
    simpa only [Nat.cast_ofNat] using
      quarter_rpow_upper (r := r ^ 2) (p := 27) (q := 25) (by norm_num only [r]) (by norm_num only)
        (by decide) (by norm_num only [r])
  have hS : (r ^ 2) ^ (-(29 / 50 : ℝ)) ≤ 34676024983 / 10000000000000 := by
    simpa only [Nat.cast_ofNat] using
      quarter_rpow_upper (r := r ^ 2) (p := 29) (q := 50) (by norm_num only [r]) (by norm_num only)
        (by decide) (by norm_num only [r])
  have hT : (r ^ 2) ^ (-(83 / 100 : ℝ)) ≤ 3017846265 / 10000000000000 := by
    simpa only [Nat.cast_ofNat] using
      quarter_rpow_upper (r := r ^ 2) (p := 83) (q := 100) (by norm_num only [r]) (by norm_num only)
        (by decide) (by norm_num only [r])
  have h :=
    uniform_gap_lower_inputs (η := 4 / 5) (τ := 2.06284249251759) (a := r) (b := r)
      (by norm_num only) (by norm_num only [r]) le_rfl le_rfl (by norm_num only [r]) hlog hP hS hT
  norm_num only [r, quarterMomentPolynomial, Analysis.logPowerTailPoly, Nat.cast_ofNat,
    Nat.cast_one] at h
  linarith only [h]

/-- The analytic gap has a certified lower bound at the right endpoint. -/
private theorem right_gap :
    (-0.15 : ℝ) < uniformAnalyticGap (4 / 5) 2.06284249251759 135.73503600765722 := by
  let r : ℝ := 135.73503600765722
  have hlog : Real.log (r ^ 2) ≤ (9821411 / 1000000 : ℝ) := by
    have h :=
      (Analysis.rationalLogIntervalCheck_sound (N := 1842400001 / 100000) (j := 15) (n := 32) (lo :=
          6) (hi := 9821411 / 1000000) (by decide +kernel)).2
    have hu : Real.log (1842400001 / 100000 : ℝ) ≤ 9821411 / 1000000 := by
      norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
      exact h
    exact
      (Real.log_le_log (by norm_num only [r])
            (show r ^ 2 ≤ (1842400001 / 100000 : ℝ) by norm_num only [r])).trans
        hu
  have hP : (r ^ 2) ^ (-(27 / 25 : ℝ)) ≤ 247391836 / 10000000000000 := by
    simpa only [Nat.cast_ofNat] using
      quarter_rpow_upper (r := r ^ 2) (p := 27) (q := 25) (by norm_num only [r]) (by norm_num only)
        (by decide) (by norm_num only [r])
  have hS : (r ^ 2) ^ (-(29 / 50 : ℝ)) ≤ 33579739565 / 10000000000000 := by
    simpa only [Nat.cast_ofNat] using
      quarter_rpow_upper (r := r ^ 2) (p := 29) (q := 50) (by norm_num only [r]) (by norm_num only)
        (by decide) (by norm_num only [r])
  have hT : (r ^ 2) ^ (-(83 / 100 : ℝ)) ≤ 2882247974 / 10000000000000 := by
    simpa only [Nat.cast_ofNat] using
      quarter_rpow_upper (r := r ^ 2) (p := 83) (q := 100) (by norm_num only [r]) (by norm_num only)
        (by decide) (by norm_num only [r])
  have h :=
    uniform_gap_lower_inputs (η := 4 / 5) (τ := 2.06284249251759) (a := r) (b := r)
      (by norm_num only) (by norm_num only [r]) le_rfl le_rfl (by norm_num only [r]) hlog hP hS hT
  norm_num only [r, quarterMomentPolynomial, Analysis.logPowerTailPoly, Nat.cast_ofNat,
    Nat.cast_one] at h
  linarith only [h]

/-- Uniform Korselt triples on log `[190, 280]` satisfy coefficient `47/200`
under GRH. The last radius cell uses the independently certified Gamma and
reflected credit at radii above the shared breakpoint. -/
public theorem uniform_analytic_235 : BoundOn UniformKorseltTriple (47 / 200) 190 280 := by
  intro n hn ho _ hu hg hl hr'
  have hL : Real.log n ∈ Set.Icc (190 : ℝ) 280 :=
    ⟨by simpa only [Rat.cast_ofNat] using hl, by simpa only [Rat.cast_ofNat] using hr'⟩
  let r := Real.sqrt (47 / 200) * Real.log n
  have hr : r ∈ Set.Icc (92.10591729091025 : ℝ) 135.73503600765722 :=
    radius_mem_Icc (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only) hL
      (by norm_num only) (by norm_num only)
  have hτ : Real.log n ≤ 2.06284249251759 * r :=
    log_le_mul_radius (by norm_num only) (by norm_num only)
      ((by norm_num only : (0 : ℝ) ≤ 190).trans hL.1) (by norm_num only)
  have hr1 : 1 ≤ r := (by norm_num only : (1 : ℝ) ≤ 92.10591729091025).trans hr.1
  have hr0 : 0 ≤ r := zero_le_one.trans hr1
  have hlower : (3500 : ℝ) ≤ r ^ 2 :=
    (by norm_num only : (3500 : ℝ) ≤ 92.10591729091025 ^ 2).trans
      (pow_le_pow_left₀ (by norm_num only) hr.1 2)
  have h625 : (625 : ℝ) ≤ r ^ 2 := (by norm_num only : (625 : ℝ) ≤ 3500).trans hlower
  have htop : r ^ 2 < (21539 : ℝ) := (pow_le_pow_left₀ hr0 hr.2 2).trans_lt (by norm_num only)
  have hpsi := psi80_before21539 hlower htop
  rw [Real.sqrt_sq hr0] at hpsi
  have hψ : -((4 / 5 : ℝ) * r) ≤ Chebyshev.psi (r ^ 2) - r ^ 2 := by linarith only [hpsi]
  have hc :=
    uniform_analytic_gap_concave_25 (η := 4 / 5) (τ := 2.06284249251759) (by norm_num only)
      (by norm_num only)
  have hw : HasRejectingPrime n (r ^ 2) := by
    rcases le_total r (132.02749713601330 : ℝ) with h | h
    · have he :=
        hc.min_le_of_mem_Icc (by norm_num only [Set.mem_Ici]) (by norm_num only [Set.mem_Ici])
          ⟨hr.1, h⟩
      have hpos := (lt_min left_gap middle_gap).trans_le he
      exact
        uniform_witness_of_gap hn ho hu hg (by norm_num only) (by norm_num only) hr1 h625 hτ hψ
          (by linarith only [hpos])
    · have he :=
        hc.min_le_of_mem_Icc (by norm_num only [Set.mem_Ici]) (by norm_num only [Set.mem_Ici])
          ⟨h, hr.2⟩
      have hmid := (by norm_num only : (-0.15 : ℝ) < 0.01).trans middle_gap
      have hpos := (lt_min hmid right_gap).trans_le he
      have hp :
        r ∈
          Set.Icc (1320274971360133 / 10000000000000 : ℝ)
            (16754509840636939 / 100000000000000) := by
        constructor
        · norm_num only at h ⊢
          exact h
        · exact hr.2.trans (by norm_num only)
      refine
        uniform_witness_of_credit hn ho hu hg (C := 164723 / 1000000) (by norm_num only)
          (by norm_num only) hr1 h625 hτ hψ (Finset.Ioc 0 31) ?_ (uniform_credit_240_last hp)
          (by linarith only [hpos])
      intro k hk
      exact
        (Nat.cast_le.mpr (Finset.mem_Ioc.mp hk).2).trans
          ((by norm_num only : (31 : ℝ) ≤ 625).trans h625)
  have he : r ^ 2 = (47 / 200 : ℝ) * Real.log n ^ 2 := by
    dsimp only [r]
    rw [mul_pow, Real.sq_sqrt (by norm_num only)]
  rw [he] at hw
  simpa only [Rat.cast_div, Rat.cast_ofNat] using hw

end PseudoPrime.PrimeTestBounds.MillerRabin
