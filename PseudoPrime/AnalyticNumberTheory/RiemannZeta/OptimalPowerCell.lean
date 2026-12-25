/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalMellinGamma
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalLogIntegral
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalLogPrimitive
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalLogPrimitive
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalLogIntegral

/-! # Positive powers of distance on each histogram cell -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Absolute distance raised to a real power, in bin coordinates.
The division by 48 converts to the original histogram scale. -/
private noncomputable def binPower (p x : ℝ) : ℝ :=
  |x / 48| ^ p

/-- First primitive for the bin-distance power. Its odd extension
vanishes at the diagonal for every positive exponent. -/
private noncomputable def powerFirst (p x : ℝ) : ℝ :=
  x * binPower p x / (p + 1)

/-- Second primitive whose central difference gives a full cell
integral, with the same expression on both sides of zero. -/
@[expose]
noncomputable def powerSecond (p x : ℝ) : ℝ :=
  x * (x * |x / 48| ^ p / (p + 1)) / (p + 2)

/-- Off the diagonal, the exponential form separates the exponent
from the logarithmic distance and works for negative arguments too. -/
private theorem bin_power_exp (p : ℝ) {x : ℝ} (hx : x ≠ 0) :
    binPower p x = Real.exp ((Real.log x - Real.log 48) * p) := by
  have h : x / 48 ≠ 0 := div_ne_zero hx (by norm_num only)
  rw [binPower, Real.rpow_def_of_pos (abs_pos.mpr h), Real.log_abs,
    Real.log_div hx (by norm_num only)]

/-- Differentiate on either side of zero using the logarithm of the
absolute distance. Multiplication by x cancels the inverse factor. -/
private theorem bin_power_deriv (p : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (binPower p) (binPower p x * (x⁻¹ * p)) x := by
  rw [bin_power_exp p hx]
  have hd := (((Real.hasDerivAt_log hx).sub_const (Real.log 48)).mul_const p).exp
  exact hd.congr_of_eventuallyEq ((eventually_ne_nhds hx).mono fun _ hy ↦ bin_power_exp p hy)

/-- The factor p+1 absorbs the first product-rule coefficient. -/
private theorem power_first_deriv {p x : ℝ} (hp : 0 < p) (hx : x ≠ 0) :
    HasDerivAt (powerFirst p) (binPower p x) x := by
  have h := ((hasDerivAt_id' x).mul (bin_power_deriv p hx)).div_const (p + 1)
  apply h.congr_deriv
  rw [div_eq_iff (add_pos hp one_pos).ne']
  linear_combination binPower p x * p * mul_inv_cancel₀ hx

/-- A second product rule produces the factor p+2. The argument is
off the diagonal, so the first primitive derivative is available. -/
private theorem power_second_deriv {p x : ℝ} (hp : 0 < p) (hx : x ≠ 0) :
    HasDerivAt (powerSecond p) (powerFirst p x) x := by
  have h := ((hasDerivAt_id' x).mul (power_first_deriv hp hx)).div_const (p + 2)
  apply h.congr_deriv
  rw [div_eq_iff (add_pos hp two_pos).ne']
  have he : powerFirst p x * (p + 1) = x * binPower p x :=
    div_mul_cancel₀ _ (add_pos hp one_pos).ne'
  linear_combination -he

/-- The integral over a unit square is the central second difference
of the power primitive. Splitting at zero avoids taking derivatives
of the absolute power on the diagonal. -/
theorem power_unit_square {p : ℝ} (hp : 0 < p) (t : ℝ) :
    (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, |(t - u - v) / 48| ^ p) =
      powerSecond p t - 2 * powerSecond p (t - 1) + powerSecond p (t - 2) := by
  have h : Continuous (binPower p) :=
    (continuous_id'.div_const (48 : ℝ)).abs.rpow_const (fun _ ↦ Or.inr hp.le)
  have hc : Continuous (powerFirst p) := (continuous_id'.mul h).div_const _
  have hd : Continuous (powerSecond p) := (continuous_id'.mul hc).div_const _
  exact
    unit_square_sub (f := binPower p) t
      (log_primitive hc (power_first_deriv hp) (fun b ↦ h.intervalIntegrable 0 b))
      (log_primitive hd (power_second_deriv hp) (fun b ↦ hc.intervalIntegrable 0 b)) hc

/-- Expand the denominator introduced by the two integrations.
The continuous remainder is a rational function with limit 7/8. -/
private theorem mellin_cell_den :
    MellinExpansion (fun p : ℝ ↦ 1 / ((p + 1) * (p + 2))) (1 / 2) (-3 / 4) (7 / 8) := by
  let r := fun p : ℝ ↦ ((7 + 3 * p) / 4) / ((p + 1) * (p + 2))
  have hc : ContinuousAt r 0 :=
    ((continuousAt_const.add (continuousAt_const.mul (continuousAt_id' 0))).div_const _).div
      (((continuousAt_id' 0).add continuousAt_const).mul
        ((continuousAt_id' 0).add continuousAt_const))
      (by norm_num only)
  have he : r 0 = 7 / 8 := by norm_num only [r]
  refine ⟨r, he ▸ hc.continuousWithinAt, ?_⟩
  refine Filter.Eventually.mono self_mem_nhdsWithin fun p hp ↦ ?_
  have hn :=
    (mul_pos (add_pos (Set.mem_Ioi.mp hp) one_pos) (add_pos (Set.mem_Ioi.mp hp) two_pos)).ne'
  unfold r
  rw [div_eq_iff hn, add_mul, mul_right_comm (_ / _) (p ^ 2), div_mul_cancel₀ _ hn]
  ring

/-- The power primitive expands directly in the two logarithmic
primitives. At the diagonal all three coefficients vanish. -/
theorem power_second_expansion (x : ℝ) :
    MellinExpansion (fun p ↦ powerSecond p x) (x ^ 2 / 2) (-logSecond false x)
      (logSecond true x / 2) := by
  have he :
    MellinExpansion
      (fun p ↦ x ^ 2 * (Real.exp ((Real.log x - Real.log 48) * p) * (1 / ((p + 1) * (p + 2)))))
      (x ^ 2 / 2) (-logSecond false x) (logSecond true x / 2) := by
    have h := ((mellin_exp (Real.log x - Real.log 48)).mul mellin_cell_den).scale (x ^ 2)
    convert h using 1
    · ring
    · simp only [logSecond, Bool.false_eq_true, ite_false]
      ring
    · simp only [logSecond, ite_true]
      ring
  apply he.congr
  refine Filter.Eventually.of_forall fun p ↦ ?_
  by_cases hx : x = 0
  · subst x
    simp only [powerSecond, zero_mul, zero_div, sq]
  · rw [← bin_power_exp p hx, binPower, powerSecond]
    simp only [div_eq_mul_inv, mul_inv]
    ring

/-- Integrate the distance power on the cell indexed by i and j.
Reflection of the first uniform coordinate converts the difference
into the sum required by the second primitive. -/
@[expose]
noncomputable def pairCell (i j : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, f (((i : ℝ) + u - (j + v)) / 48)

/-- Exact quadratic expansion for every cell, including i = j.
The linear coefficient is minus the negative logarithmic mean. -/
theorem pair_cell_expansion (i j : ℕ) :
    MellinExpansion (fun p ↦ pairCell i j (fun x ↦ |x| ^ p)) 1 (-pairCell i j (fun x ↦ -Real.log x))
      (pairCell i j (fun x ↦ Real.log x ^ 2) / 2) := by
  let t := (i : ℝ) - j + 1
  have h :=
    ((power_second_expansion t).add ((power_second_expansion (t - 1)).scale (-2))).add
      (power_second_expansion (t - 2))
  have he :
    MellinExpansion (fun p ↦ powerSecond p t + -2 * powerSecond p (t - 1) + powerSecond p (t - 2)) 1
      (-pairCell i j (fun x ↦ -Real.log x)) (pairCell i j (fun x ↦ Real.log x ^ 2) / 2) := by
    convert h using 1
    · ring
    · rw [pairCell, reflect_first (fun x ↦ -Real.log x) i j]
      have hl := log_unit_square false t
      simp only [Bool.false_eq_true, ite_false] at hl
      rw [hl]
      ring
    · rw [pairCell, reflect_first (fun x ↦ Real.log x ^ 2) i j]
      have hl := log_unit_square true t
      simp only [ite_true] at hl
      rw [hl]
      ring
  apply he.congr
  refine Filter.Eventually.mono self_mem_nhdsWithin fun p hp ↦ ?_
  simp only [pairCell, reflect_first (fun x ↦ |x| ^ p), power_unit_square (Set.mem_Ioi.mp hp)]
  unfold t
  ring

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
