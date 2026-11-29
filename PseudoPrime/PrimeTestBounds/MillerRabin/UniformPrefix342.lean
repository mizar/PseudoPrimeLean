/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrefix554
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformAnalyticRadius
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformAnalyticWitness
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformGap240
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformCredit240
import PseudoPrime.PrimeTestBounds.MillerRabin.NuPsiSupply11539
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPsiSupply31539

/-! # Uniform Korselt coverage at coefficient 0.24 through logarithm 342 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The three coefficient-0.24 analytic cells cover the logarithmic interval
from 52 to 342. The last cell uses Gamma and finite reflected corrections. -/
public theorem uniform_bound_52_to_342 : BoundOn UniformKorseltTriple (6 / 25) 52 342 := by
  intro n hn ho _ hu hg ha hb
  have hL : Real.log n ∈ Set.Icc (52 : ℝ) 342 :=
    ⟨by simpa only [Rat.cast_ofNat] using ha, by simpa only [Rat.cast_ofNat] using hb⟩
  let r := Real.sqrt (6 / 25) * Real.log n
  have hr : r ∈ Set.Icc (25.47469332494505 : ℝ) 167.54509840636939 :=
    radius_mem_Icc (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only) hL
      (by norm_num only) (by norm_num only)
  have hτ : Real.log n ≤ 2.04124145231932 * r :=
    log_le_mul_radius (by norm_num only) (by norm_num only)
      ((by norm_num only : (0 : ℝ) ≤ 52).trans hL.1) (by norm_num only)
  have hr25 : 25 ≤ r := (by norm_num only : (25 : ℝ) ≤ 25.47469332494505).trans hr.1
  have hr0 : 0 ≤ r := (by norm_num only : (0 : ℝ) ≤ 25).trans hr25
  have hr1 : 1 ≤ r := (by norm_num only : (1 : ℝ) ≤ 25).trans hr25
  have hlo := pow_le_pow_left₀ (by norm_num only : (0 : ℝ) ≤ 25) hr25 2
  have h625 : (625 : ℝ) ≤ r ^ 2 := (by norm_num only : (625 : ℝ) ≤ 25 ^ 2).trans hlo
  have hhi := pow_le_pow_left₀ hr0 hr.2 2
  have htop : r ^ 2 < (31539 : ℝ) := hhi.trans_lt (by norm_num only)
  have getWitness {η : ℝ} (hη : 0 ≤ η) (hψ : -(η * r) ≤ Chebyshev.psi (r ^ 2) - r ^ 2)
    (hgap : 0 < uniformAnalyticGap η 2.04124145231932 r) : HasRejectingPrime n (r ^ 2) :=
    uniform_witness_of_gap hn ho hu hg hη (by norm_num only) hr1 h625 hτ hψ hgap
  have hw : HasRejectingPrime n (r ^ 2) := by
    rcases le_total r (96.50989586565722 : ℝ) with h | h
    · have htop' : r ^ 2 < (11539 : ℝ) := (pow_le_pow_left₀ hr0 h 2).trans_lt (by norm_num only)
      have hpsi := psi81_before11539 ((by norm_num only : (17 : ℝ) ≤ 625).trans h625) htop'
      rw [Real.sqrt_sq hr0] at hpsi
      apply getWitness (η := 0.81) (by norm_num only)
      · linarith only [hpsi]
      · exact (by norm_num only : (0 : ℝ) < 2.22175).trans (uniform_gap_240_cell1 ⟨hr.1, h⟩)
    have hx : (3500 : ℝ) ≤ r ^ 2 :=
      (by norm_num only : (3500 : ℝ) ≤ 96.50989586565722 ^ 2).trans
        (pow_le_pow_left₀ (by norm_num only) h 2)
    have hpsi := psi80_before31539 hx htop
    rw [Real.sqrt_sq hr0] at hpsi
    have hψ : -((4 / 5 : ℝ) * r) ≤ Chebyshev.psi (r ^ 2) - r ^ 2 := by linarith only [hpsi]
    rcases le_total r (132.0274971360133 : ℝ) with h' | h'
    · exact
        getWitness (by norm_num only) hψ
          ((by norm_num only : (0 : ℝ) < 1.12097).trans (uniform_gap_240_cell2 ⟨h, h'⟩))
    have hc :
      r ∈
        Set.Icc (1320274971360133 / 10000000000000 : ℝ) (16754509840636939 / 100000000000000) := by
      have hh : r ∈ Set.Icc (132.0274971360133 : ℝ) 167.54509840636939 := ⟨h', hr.2⟩
      norm_num only at hh ⊢
      exact hh
    apply
      uniform_witness_of_credit hn ho hu hg (η := 4 / 5) (C := 164723 / 1000000) (by norm_num only)
        (by norm_num only) hr1 h625 hτ hψ (Finset.Ioc 0 31)
    · intro k hk
      exact
        (Nat.cast_le.mpr (Finset.mem_Ioc.mp hk).2).trans
          ((by norm_num only : (31 : ℝ) ≤ 625).trans h625)
    · exact uniform_credit_240_last hc
    · linarith only [uniform_gap_240_cell3 ⟨h', hr.2⟩]
  have he : r ^ 2 = (6 / 25 : ℝ) * Real.log n ^ 2 := by
    dsimp only [r]
    rw [mul_pow, Real.sq_sqrt (by norm_num only)]
  rw [he] at hw
  simpa only [Rat.cast_div, Rat.cast_ofNat] using hw

/-- Join the finite uniform prefix to the three analytic cells at coefficient
0.24, covering the full logarithmic interval from 8 to 342. -/
public theorem uniform_bound_eight_to_342 : BoundOn UniformKorseltTriple (6 / 25) 8 342 := by
  exact
    (uniform_bound_eight_to_554.weaken (by norm_num only)).join uniform_bound_52_to_342
      (by norm_num only)

end PseudoPrime.PrimeTestBounds.MillerRabin
