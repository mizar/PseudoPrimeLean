/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SquareRadiusInputs

/-! # Square recovery for coefficient 0.2499 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The checked budget on the radius interval [266, 268]. -/
private theorem cell_1 : UniformRadiusBound (50000000 / 24994999) 266 268 := by
  apply
    square_box_266.bound (η := 7 / 10) (g := 26 / 1000) (by norm_num only) (by norm_num only)
      (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only)
  · intro r hr
    exact
      square_psi70 ((by norm_num only : (256 : ℝ) ≤ 266).trans hr.1) (hr.2.trans (by norm_num only))
  · intro r hr
    exact
      square_gamma26 ((by norm_num only : (256 : ℝ) ≤ 266).trans hr.1)
        (hr.2.trans (by norm_num only))
  · norm_num only [squareCellBudget, quarterMomentPolynomial, quarterEulerClosedUpper,
      quarterMomentClosedUpper, Analysis.logPowerTailPoly]

/-- The checked budget on the radius interval [268, 270]. -/
private theorem cell_2 : UniformRadiusBound (50000000 / 24994999) 268 270 := by
  apply
    square_box_268.bound (η := 1 / 3) (g := 26 / 1000) (by norm_num only) (by norm_num only)
      (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only)
  · intro r hr
    exact
      square_psi_third ((by norm_num only : (26747 / 100 : ℝ) ≤ 268).trans hr.1)
        (hr.2.trans (by norm_num only))
  · intro r hr
    exact
      square_gamma26 ((by norm_num only : (256 : ℝ) ≤ 268).trans hr.1)
        (hr.2.trans (by norm_num only))
  · norm_num only [squareCellBudget, quarterMomentPolynomial, quarterEulerClosedUpper,
      quarterMomentClosedUpper, Analysis.logPowerTailPoly]

/-- The checked budget on the radius interval [270, 274]. -/
private theorem cell_3 : UniformRadiusBound (50000000 / 24994999) 270 274 := by
  apply
    square_box_270.bound (η := 1 / 3) (g := 26 / 1000) (by norm_num only) (by norm_num only)
      (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only)
  · intro r hr
    exact
      square_psi_third ((by norm_num only : (26747 / 100 : ℝ) ≤ 270).trans hr.1)
        (hr.2.trans (by norm_num only))
  · intro r hr
    exact
      square_gamma26 ((by norm_num only : (256 : ℝ) ≤ 270).trans hr.1)
        (hr.2.trans (by norm_num only))
  · norm_num only [squareCellBudget, quarterMomentPolynomial, quarterEulerClosedUpper,
      quarterMomentClosedUpper, Analysis.logPowerTailPoly]

/-- The checked budget on the radius interval [274, 276]. -/
private theorem cell_4 : UniformRadiusBound (50000000 / 24994999) 274 276 := by
  apply
    square_box_274.bound (η := 1 / 3) (g := 26 / 1000) (by norm_num only) (by norm_num only)
      (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only)
  · intro r hr
    exact
      square_psi_third ((by norm_num only : (26747 / 100 : ℝ) ≤ 274).trans hr.1)
        (hr.2.trans (by norm_num only))
  · intro r hr
    exact
      square_gamma26 ((by norm_num only : (256 : ℝ) ≤ 274).trans hr.1)
        (hr.2.trans (by norm_num only))
  · norm_num only [squareCellBudget, quarterMomentPolynomial, quarterEulerClosedUpper,
      quarterMomentClosedUpper, Analysis.logPowerTailPoly]

/-- The checked budget on the radius interval [276, 277]. -/
private theorem cell_5 : UniformRadiusBound (50000000 / 24994999) 276 277 := by
  apply
    square_box_276.bound (η := 1 / 3) (g := 26 / 1000) (by norm_num only) (by norm_num only)
      (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only)
  · intro r hr
    exact
      square_psi_third ((by norm_num only : (26747 / 100 : ℝ) ≤ 276).trans hr.1)
        (hr.2.trans (by norm_num only))
  · intro r hr
    exact
      square_gamma26 ((by norm_num only : (256 : ℝ) ≤ 276).trans hr.1)
        (hr.2.trans (by norm_num only))
  · norm_num only [squareCellBudget, quarterMomentPolynomial, quarterEulerClosedUpper,
      quarterMomentClosedUpper, Analysis.logPowerTailPoly]

/-- The checked budget on the radius interval [277, 278]. -/
private theorem cell_6 : UniformRadiusBound (50000000 / 24994999) 277 278 := by
  apply
    square_box_277.bound (η := 1 / 3) (g := 26 / 1000) (by norm_num only) (by norm_num only)
      (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only)
  · intro r hr
    exact
      square_psi_third ((by norm_num only : (26747 / 100 : ℝ) ≤ 277).trans hr.1)
        (hr.2.trans (by norm_num only))
  · intro r hr
    exact
      square_gamma26 ((by norm_num only : (256 : ℝ) ≤ 277).trans hr.1)
        (hr.2.trans (by norm_num only))
  · norm_num only [squareCellBudget, quarterMomentPolynomial, quarterEulerClosedUpper,
      quarterMomentClosedUpper, Analysis.logPowerTailPoly]

/-- Under GRH, the square recovery cells give the uniform bound with
coefficient `0.2499` from log 532.11 to log 556.11. -/
public theorem uniform_square_55611 :
    BoundOn UniformKorseltTriple (2499 / 10000) (53211 / 100) (55611 / 100) := by
  have joined_2 : UniformRadiusBound (50000000 / 24994999) 266 270 :=
    UniformRadiusBound.join cell_1 cell_2 le_rfl
  have joined_3 : UniformRadiusBound (50000000 / 24994999) 266 274 :=
    UniformRadiusBound.join joined_2 cell_3 le_rfl
  have joined_4 : UniformRadiusBound (50000000 / 24994999) 266 276 :=
    UniformRadiusBound.join joined_3 cell_4 le_rfl
  have joined_5 : UniformRadiusBound (50000000 / 24994999) 266 277 :=
    UniformRadiusBound.join joined_4 cell_5 le_rfl
  have joined_6 : UniformRadiusBound (50000000 / 24994999) 266 278 :=
    UniformRadiusBound.join joined_5 cell_6 le_rfl
  have h :=
    joined_6.to_bound (c := (624749975010001 / 2500000000000000)) (a := (53211 / 100)) (b :=
      (55611 / 100)) (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by norm_num only)
      (by norm_num only) (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
  exact h.weaken (by norm_num only)

end PseudoPrime.PrimeTestBounds.MillerRabin
