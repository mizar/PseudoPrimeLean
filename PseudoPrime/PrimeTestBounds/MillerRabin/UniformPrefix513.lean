/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrefix514
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformRadiusBound
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformCellGaps249
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformCredit249
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPsiSupply66539
import PseudoPrime.PrimeTestBounds.MillerRabin.NuPsiSupply3500
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPsiSupply31539

/-! # Analytic uniform Korselt coverage through log 513 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The checked scalar gap and finite Chebyshev provider give this radius cell. -/
private theorem cell_1 :
    UniformRadiusBound (200401204014051 / 100000000000000) (636223722443607 / 25000000000000)
      (3517942935864651 / 25000000000000) := by
  apply
    UniformRadiusBound.of_gap (η := 81 / 100) (by norm_num only) (by norm_num only)
      (by norm_num only)
  · intro x hx
    rcases lt_or_ge x 3500 with h | h
    · exact
        psi81_before3500
          ((by norm_num only : (17 : ℝ) ≤ (636223722443607 / 25000000000000) ^ 2).trans hx.1) h
    · have hψ := psi80_before31539 h (hx.2.trans_lt (by norm_num only))
      linarith only [hψ, Real.sqrt_nonneg x]
  · intro r hr
    exact (by norm_num only : (0 : ℝ) < (535029 / 200000)).trans_le (gap_249_1 hr)

/-- The checked scalar gap and finite Chebyshev provider give this radius cell. -/
private theorem cell_2 :
    UniformRadiusBound (200401204014051 / 100000000000000) (3517942935864651 / 25000000000000)
      (1279932429857139 / 5000000000000) := by
  apply
    UniformRadiusBound.of_credit (η := 80 / 100) (C := (52549 / 500000)) (by norm_num only)
      (by norm_num only) (by norm_num only)
  · intro x hx
    have hψ :=
      psi80_before66539
        ((by norm_num only : (3500 : ℝ) ≤ (3517942935864651 / 25000000000000) ^ 2).trans hx.1)
        (hx.2.trans_lt (by norm_num only))
    linarith only [hψ]
  · exact fun r hr ↦ uniform_credit_249_last hr
  · intro r hr
    have h := gap_249_2 hr
    linarith only [h]

/-- Convert the contiguous radius cells into their certified logarithmic interval. -/
private theorem analytic_bound : BoundOn UniformKorseltTriple (249 / 1000) 51 513 := by
  exact
    UniformRadiusBound.to_bound (UniformRadiusBound.join cell_1 cell_2 le_rfl)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only [Rat.cast_ofNat])
      (by norm_num only) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])

/-- Under GRH the finite uniform prefix and the overlapping analytic cells
prove coefficient 0.249 on the full closed logarithmic interval [8, 513]. -/
public theorem uniform_bound_eight_to_513 : BoundOn UniformKorseltTriple (249 / 1000) 8 513 := by
  exact
    (uniform_bound_eight_to_514.weaken (by norm_num only)).join analytic_bound (by norm_num only)

end PseudoPrime.PrimeTestBounds.MillerRabin
