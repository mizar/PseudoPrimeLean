/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrefix554
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformRadiusBound
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformCellGaps230
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformCredit230
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPsiSupply16539
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformGap230First
import PseudoPrime.PrimeTestBounds.MillerRabin.NuPsiSupply6539

/-! # Analytic uniform Korselt coverage through log 238 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The checked scalar gap and finite Chebyshev provider give this radius cell. -/
private theorem cell_1 :
    UniformRadiusBound (8340576562283 / 4000000000000) (2541790707355741 / 100000000000000)
      (6977934866420007 / 100000000000000) := by
  apply
    UniformRadiusBound.of_gap (η := 81 / 100) (by norm_num only) (by norm_num only)
      (by norm_num only)
  · intro x hx
    exact
      psi81_before6539
        ((by norm_num only : (17 : ℝ) ≤ (2541790707355741 / 100000000000000) ^ 2).trans hx.1)
        (hx.2.trans_lt (by norm_num only))
  · intro r hr
    have hr' : r ∈ Set.Icc 25.41790707355741 69.77934866420007 := by
      norm_num only at hr ⊢
      exact hr
    have hg := uniform_gap_230_first hr'
    norm_num only at hg ⊢
    linarith only [hg]

/-- The checked scalar gap and finite Chebyshev provider give this radius cell. -/
private theorem cell_2 :
    UniformRadiusBound (8340576562283 / 4000000000000) (6977934866420007 / 100000000000000)
      (459800347297607 / 5000000000000) := by
  apply
    UniformRadiusBound.of_gap (η := 80 / 100) (by norm_num only) (by norm_num only)
      (by norm_num only)
  · intro x hx
    have hψ :=
      psi80_before16539
        ((by norm_num only : (3500 : ℝ) ≤ (6977934866420007 / 100000000000000) ^ 2).trans hx.1)
        (hx.2.trans_lt (by norm_num only))
    linarith only [hψ]
  · intro r hr
    exact (by norm_num only : (0 : ℝ) < (9501 / 12500)).trans_le (gap_230_2 hr)

/-- The checked scalar gap and finite Chebyshev provider give this radius cell. -/
private theorem cell_3 :
    UniformRadiusBound (8340576562283 / 4000000000000) (459800347297607 / 5000000000000)
      (5152521492859103 / 50000000000000) := by
  apply
    UniformRadiusBound.of_gap (η := 80 / 100) (by norm_num only) (by norm_num only)
      (by norm_num only)
  · intro x hx
    have hψ :=
      psi80_before16539
        ((by norm_num only : (3500 : ℝ) ≤ (459800347297607 / 5000000000000) ^ 2).trans hx.1)
        (hx.2.trans_lt (by norm_num only))
    linarith only [hψ]
  · intro r hr
    exact (by norm_num only : (0 : ℝ) < (55131 / 200000)).trans_le (gap_230_3 hr)

/-- The checked scalar gap and finite Chebyshev provider give this radius cell. -/
private theorem cell_4 :
    UniformRadiusBound (8340576562283 / 4000000000000) (5152521492859103 / 50000000000000)
      (11414079025484273 / 100000000000000) := by
  apply
    UniformRadiusBound.of_credit (η := 80 / 100) (C := (240531 / 1000000)) (by norm_num only)
      (by norm_num only) (by norm_num only)
  · intro x hx
    have hψ :=
      psi80_before16539
        ((by norm_num only : (3500 : ℝ) ≤ (5152521492859103 / 50000000000000) ^ 2).trans hx.1)
        (hx.2.trans_lt (by norm_num only))
    linarith only [hψ]
  · exact fun r hr ↦ uniform_credit_230_last hr
  · intro r hr
    have h := gap_230_4 hr
    linarith only [h]

/-- Convert the contiguous radius cells into their certified logarithmic interval. -/
private theorem analytic_bound : BoundOn UniformKorseltTriple (23 / 100) 53 238 := by
  exact
    UniformRadiusBound.to_bound
      (UniformRadiusBound.join
        (UniformRadiusBound.join (UniformRadiusBound.join cell_1 cell_2 le_rfl) cell_3 le_rfl)
        cell_4 le_rfl)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only [Rat.cast_ofNat])
      (by norm_num only) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])

/-- Under GRH the finite uniform prefix and the overlapping analytic cells
prove coefficient 0.23 on the full closed logarithmic interval [8, 238]. -/
public theorem uniform_bound_eight_to_238 : BoundOn UniformKorseltTriple (23 / 100) 8 238 := by
  exact (uniform_bound_eight_to_554).join analytic_bound (by norm_num only)

end PseudoPrime.PrimeTestBounds.MillerRabin
