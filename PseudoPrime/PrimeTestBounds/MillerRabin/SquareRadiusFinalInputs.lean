/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.AnalyticNumberTheory.Cert.Chebyshev.Joint.Psi70Window
import PseudoPrime.PrimeTestBounds.MillerRabin.SquareGamma280
public import PseudoPrime.PrimeTestBounds.MillerRabin.SquareRadiusInputs

/-! # Inputs for the final square-recovery radius band -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- On the radius band [277.9, 280], the existing one-third Chebyshev window
covers every squared radius. -/
private theorem square_psi_third280 {r : ℝ} (hl : 2779 / 10 ≤ r) (hu : r ≤ 280) :
    r ^ 2 - (1 / 3 : ℝ) * r ≤ Chebyshev.psi (r ^ 2) := by
  have h0 : 0 ≤ r := (by norm_num only : (0 : ℝ) ≤ 2779 / 10).trans hl
  have h :=
    AnalyticNumberTheory.Cert.Chebyshev.Joint.psi_third_window
      ((by norm_num only : (71539 : ℝ) ≤ (2779 / 10) ^ 2).trans
        (pow_le_pow_left₀ (by norm_num only) hl 2))
      ((pow_le_pow_left₀ h0 hu 2).trans_lt (by norm_num only))
  rwa [Real.sqrt_sq h0] at h

/-- A box contained in [277.9, 280] uses the common Gamma and Chebyshev estimates
and the boundary credit 0.00235. Only its scalar budget depends on the slope. -/
public theorem SquareRadiusBox.bound_final {a b L P Q V τ : ℝ} (h : SquareRadiusBox a b L P Q V)
    (ha : 2779 / 10 ≤ a) (hb : b ≤ 280) (hτ : 2 ≤ τ)
    (hbudget :
      let k := (27 / 25 : ℝ) ^ 5 / 120 * (58721 / 1000000) * P
      let z := 21 / 8 + L
      squareCellBudgetWithCredit τ b (1 / 3) (301 / 10000) (k * z ^ 5)
          (k * quarterMomentPolynomial z) (quarterEulerClosedUpper L Q V) (235 / 100000) ≤
        (3117 / 400) * (27 / 25) ^ 5) :
    UniformRadiusBound τ a b :=
  h.credit_bound (by linarith only [ha]) le_rfl le_rfl (by linarith only [ha]) hb (by norm_num only)
    (by linarith only [hb]) hτ (by norm_num only)
    (fun _ hr ↦ square_psi_third280 (ha.trans hr.1) (hr.2.trans hb))
    (fun _ hr ↦ square_gamma280 ⟨ha.trans hr.1, hr.2.trans hb⟩) hbudget

end PseudoPrime.PrimeTestBounds.MillerRabin
