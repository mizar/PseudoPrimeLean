/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.AnalyticNumberTheory.Cert.Chebyshev.Joint.Psi70Window
public import PseudoPrime.PrimeTestBounds.MillerRabin.SquarePrincipalCore

/-! # Finite-window estimates for the square principal deficit -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A seven-tenths one-sided finite psi estimate absorbs the variation error
without estimating individual zeta zeros. This yields the principal lower
bound used in the first extension, including the positive log boundary. -/
theorem square_principal_of_psi70 {r : ℝ} (hr : 465 / 2 ≤ r) (hu : r ≤ 278)
    (hRH : RiemannHypothesis) :
    let X := r ^ 2
    71819 / 100000 * r - 4 * (89611 / 1000000) * (4 / 5) + 236 / 100000 - 283 / 10000 -
        3 * Real.log (2 * Real.pi) * refinedWeight (1 / X) / r <
      4 *
          (∑ k ∈ Finset.Ioc 0 ⌊X⌋₊,
            (refinedSixPoleKernel.summand (1 : DirichletCharacter ℂ 1) X k).re) -
        (∑' k : ℕ, refinedSixPoleKernel.summand (1 : DirichletCharacter ℂ 1) X k).re := by
  intro X
  have h0 : 0 < r := (by norm_num only : (0 : ℝ) < 465 / 2).trans_le hr
  have hp :=
    AnalyticNumberTheory.Cert.Chebyshev.Joint.psi70_window (x := r ^ 2)
      (le_trans (by norm_num only : (51539 : ℝ) ≤ (465 / 2) ^ 2)
        (pow_le_pow_left₀ (by norm_num only) hr 2))
      ((pow_le_pow_left₀ h0.le hu 2).trans_lt (by norm_num only))
  rw [Real.sqrt_sq h0.le] at hp
  have h := square_principal_of_psi_lower hr hu hRH (by norm_num only : (0 : ℝ) ≤ 7 / 10) hp
  dsimp only [X] at h ⊢
  linarith only [h]

/-- For radii from 268 to 278, the one-third psi certificate improves the principal lower bound.
The bound includes the centered variation and the positive logarithmic boundary. -/
theorem square_principal_268_278 {r : ℝ} (hr : 268 ≤ r) (hu : r ≤ 278) (hRH : RiemannHypothesis) :
    let X := r ^ 2
    71819 / 100000 * r - 4 * (89611 / 1000000) * (1 / 3) + 236 / 100000 - 62 / 1000 -
        3 * Real.log (2 * Real.pi) * refinedWeight (1 / X) / r <
      4 *
          (∑ k ∈ Finset.Ioc 0 ⌊X⌋₊,
            (refinedSixPoleKernel.summand (1 : DirichletCharacter ℂ 1) X k).re) -
        (∑' k : ℕ, refinedSixPoleKernel.summand (1 : DirichletCharacter ℂ 1) X k).re := by
  intro X
  have h0 : 0 < r := (by norm_num only : (0 : ℝ) < 268).trans_le hr
  have hp :=
    AnalyticNumberTheory.Cert.Chebyshev.Joint.psi_third_window (x := r ^ 2)
      (le_trans (by norm_num only : (71539 : ℝ) ≤ (268 : ℝ) ^ 2)
        (pow_le_pow_left₀ (by norm_num only) hr 2))
      ((pow_le_pow_left₀ h0.le hu 2).trans_lt (by norm_num only))
  rw [Real.sqrt_sq h0.le] at hp
  exact
    square_principal_of_psi_lower ((by norm_num only : (465 / 2 : ℝ) ≤ 268).trans hr) hu hRH
      (by norm_num only : (0 : ℝ) ≤ 1 / 3) hp

end PseudoPrime.PrimeTestBounds.MillerRabin
