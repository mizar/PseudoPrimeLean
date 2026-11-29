/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrefix554
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformGap230First
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformAnalyticRadius
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformAnalyticWitness
import PseudoPrime.AnalyticNumberTheory.Cert.Chebyshev.Joint.Psi81FirstHigh

/-! # Uniform Korselt coverage at coefficient 0.23 through logarithm 120 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Under GRH the first analytic cell gives the coefficient 0.23 for uniform
Korselt triples with logarithm in the closed interval `[53,120]`. -/
public theorem uniform_bound_53_to_120 : BoundOn UniformKorseltTriple (23 / 100) 53 120 := by
  intro n hn ho _ hu hg ha hb
  have hL : Real.log n ∈ Set.Icc (53 : ℝ) 120 :=
    ⟨by simpa only [Rat.cast_ofNat] using ha, by simpa only [Rat.cast_ofNat] using hb⟩
  let r := Real.sqrt (23 / 100) * Real.log n
  obtain ⟨hr, hτ⟩ := radius_230_first hL
  have hr25 : (25 : ℝ) ≤ r := (by norm_num only : (25 : ℝ) ≤ 25.41790707355741).trans hr.1
  have hr70 : r ≤ 70 := hr.2.trans (by norm_num only)
  have hr1 : (1 : ℝ) ≤ r := (by norm_num only : (1 : ℝ) ≤ 25).trans hr25
  have hr0 := zero_le_one.trans hr1
  have hx : (625 : ℝ) ≤ r ^ 2 := by
    calc
      625 = (25 : ℝ) ^ 2 := by norm_num only
      _ ≤ r ^ 2 := pow_le_pow_left₀ (by norm_num only) hr25 2
  have htop : r ^ 2 < (6539 : ℝ) := (pow_le_pow_left₀ hr0 hr70 2).trans_lt (by norm_num only)
  have hpsi :=
    AnalyticNumberTheory.Cert.Chebyshev.Joint.psi_81_lt_6539
      ((by norm_num only : (17 : ℝ) ≤ 625).trans hx) htop
  rw [Real.sqrt_sq hr0] at hpsi
  have hgap := (show (0 : ℝ) < 1.59309 by norm_num only).trans (uniform_gap_230_first hr)
  have hψ : -(0.81 * r) ≤ Chebyshev.psi (r ^ 2) - r ^ 2 := by linarith only [(abs_le.mp hpsi).1]
  have hw : HasRejectingPrime n (r ^ 2) :=
    uniform_witness_of_gap hn ho hu hg (η := 0.81) (by norm_num only) (by norm_num only) hr1 hx hτ
      hψ hgap
  have he : r ^ 2 = (23 / 100 : ℝ) * Real.log n ^ 2 := by
    dsimp only [r]
    rw [mul_pow, Real.sq_sqrt (by norm_num only)]
  rw [he] at hw
  simpa only [Rat.cast_div, Rat.cast_ofNat] using hw

/-- The finite and analytic cells overlap, so coefficient 0.23 applies to all
uniform Korselt triples with logarithm in the closed interval `[8,120]`. -/
public theorem uniform_bound_eight_to_120 : BoundOn UniformKorseltTriple (23 / 100) 8 120 := by
  exact uniform_bound_eight_to_554.join uniform_bound_53_to_120 (by norm_num only)

end PseudoPrime.PrimeTestBounds.MillerRabin
