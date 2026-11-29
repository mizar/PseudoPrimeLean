/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrefix514
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformRadiusBound
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformCellGaps245
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformCredit245
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPsiSupply46539
import PseudoPrime.PrimeTestBounds.MillerRabin.NuPsiSupply3500
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPsiSupply16539

/-! # Analytic uniform Korselt coverage through log 423 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The checked scalar gap and finite Chebyshev provider give this radius cell. -/
private theorem cell_1 :
    UniformRadiusBound (202030508910443 / 100000000000000) (1262185604417987 / 50000000000000)
      (11730901499884823 / 100000000000000) := by
  apply
    UniformRadiusBound.of_gap (η := 81 / 100) (by norm_num only) (by norm_num only)
      (by norm_num only)
  · intro x hx
    rcases lt_or_ge x 3500 with h | h
    · exact
        psi81_before3500
          ((by norm_num only : (17 : ℝ) ≤ (1262185604417987 / 50000000000000) ^ 2).trans hx.1) h
    · have hψ := psi80_before16539 h (hx.2.trans_lt (by norm_num only))
      linarith only [hψ, Real.sqrt_nonneg x]
  · intro r hr
    exact (by norm_num only : (0 : ℝ) < (246723 / 100000)).trans_le (gap_245_1 hr)

/-- The checked scalar gap and finite Chebyshev provider give this radius cell. -/
private theorem cell_2 :
    UniformRadiusBound (202030508910443 / 100000000000000) (11730901499884823 / 100000000000000)
      (510442707669039 / 3125000000000) := by
  apply
    UniformRadiusBound.of_gap (η := 80 / 100) (by norm_num only) (by norm_num only)
      (by norm_num only)
  · intro x hx
    have hψ :=
      psi80_before46539
        ((by norm_num only : (3500 : ℝ) ≤ (11730901499884823 / 100000000000000) ^ 2).trans hx.1)
        (hx.2.trans_lt (by norm_num only))
    linarith only [hψ]
  · intro r hr
    exact (by norm_num only : (0 : ℝ) < (261291 / 200000)).trans_le (gap_245_2 hr)

/-- The checked scalar gap and finite Chebyshev provider give this radius cell. -/
private theorem cell_3 :
    UniformRadiusBound (202030508910443 / 100000000000000) (510442707669039 / 3125000000000)
      (20937431790933673 / 100000000000000) := by
  apply
    UniformRadiusBound.of_credit (η := 80 / 100) (C := (33393 / 250000)) (by norm_num only)
      (by norm_num only) (by norm_num only)
  · intro x hx
    have hψ :=
      psi80_before46539
        ((by norm_num only : (3500 : ℝ) ≤ (510442707669039 / 3125000000000) ^ 2).trans hx.1)
        (hx.2.trans_lt (by norm_num only))
    linarith only [hψ]
  · exact fun r hr ↦ uniform_credit_245_last hr
  · intro r hr
    have h := gap_245_3 hr
    linarith only [h]

/-- Convert the contiguous radius cells into their certified logarithmic interval. -/
private theorem analytic_bound : BoundOn UniformKorseltTriple (49 / 200) 51 423 := by
  exact
    UniformRadiusBound.to_bound
      (UniformRadiusBound.join (UniformRadiusBound.join cell_1 cell_2 le_rfl) cell_3 le_rfl)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only [Rat.cast_ofNat])
      (by norm_num only) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])

/-- Under GRH the finite uniform prefix and the overlapping analytic cells
prove coefficient 0.245 on the full closed logarithmic interval [8, 423]. -/
public theorem uniform_bound_eight_to_423 : BoundOn UniformKorseltTriple (49 / 200) 8 423 := by
  exact
    (uniform_bound_eight_to_514.weaken (by norm_num only)).join analytic_bound (by norm_num only)

end PseudoPrime.PrimeTestBounds.MillerRabin
