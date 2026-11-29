/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.PrimeTestBounds.MillerRabin.UniformAnalyticRadius
public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformAnalyticWitness
public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformCoefficientCell

/-! # Transfer a positive uniform analytic gap to a coefficient band -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A positive analytic gap on an enclosing radius interval yields the
uniform Korselt coefficient bound on the corresponding logarithm interval.
The finite Chebyshev input is required only below the certified cap. -/
public theorem uniform_bound_of_gap_cell {c lo hi : ℚ} {r₀ r₁ τ η cap : ℝ}
    (hc : 0 ≤ (c : ℝ)) (hlo : 0 ≤ (lo : ℝ)) (hr₀ : 25 ≤ r₀) (hr₁ : 0 ≤ r₁)
    (hτ : 0 < τ) (hη : 0 ≤ η) (hτc : 1 ≤ (c : ℝ) * τ ^ 2)
    (hl : r₀ ^ 2 ≤ (c : ℝ) * (lo : ℝ) ^ 2) (hu : (c : ℝ) * (hi : ℝ) ^ 2 ≤ r₁ ^ 2)
    (hcap : r₁ ^ 2 < cap)
    (hpsi : ∀ x : ℝ, 17 ≤ x → x < cap → x - η * Real.sqrt x ≤ Chebyshev.psi x)
    (hgap : ∀ r ∈ Set.Icc r₀ r₁, 0 < uniformAnalyticGap η τ r) :
    BoundOn UniformKorseltTriple c lo hi := by
  intro n hn ho _ hu' hg hL hU
  let r := Real.sqrt (c : ℝ) * Real.log n
  have hr : r ∈ Set.Icc r₀ r₁ :=
    radius_mem_Icc hc hlo (by linarith only [hr₀]) hr₁ ⟨hL, hU⟩ hl hu
  have hr25 := hr₀.trans hr.1
  have hr0 : 0 ≤ r := by linarith only [hr25]
  have h625 : (625 : ℝ) ≤ r ^ 2 :=
    (by norm_num only : (625 : ℝ) ≤ 25 ^ 2).trans
      (pow_le_pow_left₀ (by norm_num only) hr25 2)
  have hψ := hpsi (r ^ 2) ((by norm_num only : (17 : ℝ) ≤ 625).trans h625)
    ((pow_le_pow_left₀ hr0 hr.2 2).trans_lt hcap)
  rw [Real.sqrt_sq hr0] at hψ
  have h := uniform_witness_of_gap hn ho hu' hg hη hτ.le
    ((by norm_num only : (1 : ℝ) ≤ 25).trans hr25) h625
    (log_le_mul_radius hc hτ.le (hlo.trans hL) hτc) (by linarith only [hψ]) (hgap r hr)
  have he : r ^ 2 = (c : ℝ) * Real.log n ^ 2 := by
    dsimp only [r]
    rw [mul_pow, Real.sq_sqrt hc]
  exact he ▸ h

end PseudoPrime.PrimeTestBounds.MillerRabin
