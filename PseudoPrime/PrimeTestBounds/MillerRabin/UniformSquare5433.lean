/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SquareRadiusInputs

/-! # Square recovery for coefficient 0.2495 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The checked budget on the radius interval [256, 260]. -/
private theorem cell_1 : UniformRadiusBound (10000000 / 4994997) 256 260 := by
  apply
    square_box_256.bound (η := 7 / 10) (g := 26 / 1000) (by norm_num only) (by norm_num only)
      (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only)
  · intro r hr
    exact
      square_psi70 ((by norm_num only : (256 : ℝ) ≤ 256).trans hr.1) (hr.2.trans (by norm_num only))
  · intro r hr
    exact
      square_gamma26 ((by norm_num only : (256 : ℝ) ≤ 256).trans hr.1)
        (hr.2.trans (by norm_num only))
  · norm_num only [squareCellBudget, quarterMomentPolynomial, quarterEulerClosedUpper,
      quarterMomentClosedUpper, Analysis.logPowerTailPoly]

/-- The checked budget on the radius interval [260, 263]. -/
private theorem cell_2 : UniformRadiusBound (10000000 / 4994997) 260 263 := by
  apply
    square_box_260.bound (η := 7 / 10) (g := 26 / 1000) (by norm_num only) (by norm_num only)
      (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only)
  · intro r hr
    exact
      square_psi70 ((by norm_num only : (256 : ℝ) ≤ 260).trans hr.1) (hr.2.trans (by norm_num only))
  · intro r hr
    exact
      square_gamma26 ((by norm_num only : (256 : ℝ) ≤ 260).trans hr.1)
        (hr.2.trans (by norm_num only))
  · norm_num only [squareCellBudget, quarterMomentPolynomial, quarterEulerClosedUpper,
      quarterMomentClosedUpper, Analysis.logPowerTailPoly]

/-- The checked budget on the radius interval [263, 266]. -/
private theorem cell_3 : UniformRadiusBound (10000000 / 4994997) 263 266 := by
  apply
    square_box_263.bound (η := 7 / 10) (g := 26 / 1000) (by norm_num only) (by norm_num only)
      (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only)
  · intro r hr
    exact
      square_psi70 ((by norm_num only : (256 : ℝ) ≤ 263).trans hr.1) (hr.2.trans (by norm_num only))
  · intro r hr
    exact
      square_gamma26 ((by norm_num only : (256 : ℝ) ≤ 263).trans hr.1)
        (hr.2.trans (by norm_num only))
  · norm_num only [squareCellBudget, quarterMomentPolynomial, quarterEulerClosedUpper,
      quarterMomentClosedUpper, Analysis.logPowerTailPoly]

/-- The checked budget on the radius interval [266, 267.47]. -/
private theorem cell_4 : UniformRadiusBound (10000000 / 4994997) 266 (26747 / 100) := by
  apply
    square_box_266.bound (η := 7 / 10) (g := 31 / 1000) (by norm_num only) (by norm_num only)
      (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only)
  · intro r hr
    exact
      square_psi70 ((by norm_num only : (256 : ℝ) ≤ 266).trans hr.1) (hr.2.trans (by norm_num only))
  · intro r hr
    exact square_gamma31 ⟨hr.1, hr.2.trans (by norm_num only)⟩
  · norm_num only [squareCellBudget, quarterMomentPolynomial, quarterEulerClosedUpper,
      quarterMomentClosedUpper, Analysis.logPowerTailPoly]

/-- The checked budget on the radius interval [267.47, 268]. -/
private theorem cell_5 : UniformRadiusBound (10000000 / 4994997) (26747 / 100) 268 := by
  apply
    square_box_266.bound (η := 1 / 3) (g := 26 / 1000) (by norm_num only) (by norm_num only)
      (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only)
  · intro r hr
    exact
      square_psi_third ((by norm_num only : (26747 / 100 : ℝ) ≤ (26747 / 100)).trans hr.1)
        (hr.2.trans (by norm_num only))
  · intro r hr
    exact
      square_gamma26 ((by norm_num only : (256 : ℝ) ≤ (26747 / 100)).trans hr.1)
        (hr.2.trans (by norm_num only))
  · norm_num only [squareCellBudget, quarterMomentPolynomial, quarterEulerClosedUpper,
      quarterMomentClosedUpper, Analysis.logPowerTailPoly]

/-- The checked budget on the radius interval [268, 270]. -/
private theorem cell_6 : UniformRadiusBound (10000000 / 4994997) 268 270 := by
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

/-- The checked budget on the radius interval [270, 271.4]. -/
private theorem cell_7 : UniformRadiusBound (10000000 / 4994997) 270 (1357 / 5) := by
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

/-- Under GRH, the square recovery cells give the uniform bound with
coefficient `0.2495` from log 513 to log 543.3. -/
public theorem uniform_square_5433 :
    BoundOn UniformKorseltTriple (2495 / 10000) 513 (5433 / 10) := by
  have joined_2 : UniformRadiusBound (10000000 / 4994997) 256 263 :=
    UniformRadiusBound.join cell_1 cell_2 le_rfl
  have joined_3 : UniformRadiusBound (10000000 / 4994997) 256 266 :=
    UniformRadiusBound.join joined_2 cell_3 le_rfl
  have joined_4 : UniformRadiusBound (10000000 / 4994997) 256 (26747 / 100) :=
    UniformRadiusBound.join joined_3 cell_4 le_rfl
  have joined_5 : UniformRadiusBound (10000000 / 4994997) 256 268 :=
    UniformRadiusBound.join joined_4 cell_5 le_rfl
  have joined_6 : UniformRadiusBound (10000000 / 4994997) 256 270 :=
    UniformRadiusBound.join joined_5 cell_6 le_rfl
  have joined_7 : UniformRadiusBound (10000000 / 4994997) 256 (1357 / 5) :=
    UniformRadiusBound.join joined_6 cell_7 le_rfl
  have h :=
    joined_7.to_bound (c := (24949995030009 / 100000000000000)) (a := 513) (b := (5433 / 10))
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by norm_num only) (by norm_num only)
      (by norm_num only) (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
  exact h.weaken (by norm_num only)

end PseudoPrime.PrimeTestBounds.MillerRabin
