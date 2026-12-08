/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineZetaGamma
public import PseudoPrime.PrimeTestBounds.MillerRabin.SplineBernsteinBounds
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineBernsteinBounds
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineAppendixEnvelope
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineClipEnvelope
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineEnvelope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Derivatives of the reflected positive Appendix A cells -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- At and beyond the exact right support endpoint, only the subtracted
one-sided exponential remains. -/
theorem refined_remainder_right_exact {u : ℝ} (hu : 50 + 155 / 10 ^ 8 ≤ u) :
    refinedAppendixRemainder u = -refinedAppendixJump * Real.exp (-u / 2) := by
  have hpos : 0 ≤ u := (by norm_num only : (0 : ℝ) ≤ 50 + 155 / 10 ^ 8).trans hu
  have hzero : refinedAppendixEnvelope u = 0 :=
    refined_spline_clip_kernel_zero (Or.inr (by linarith only [hu]))
  rw [refinedAppendixRemainder, ite_eq_left hpos, hzero, zero_sub, neg_mul]

/-- On the initial interval of the reflected half-line, the derivative
of the exponential remainder is half its value. -/
theorem hasDerivAt_refined_reflected_exp {S x : ℝ} (hx : 50 + 155 / 10 ^ 8 < S - x) :
    HasDerivAt (fun y ↦ refinedAppendixRemainder (S - y))
      ((-refinedAppendixJump / 2) * Real.exp ((x - S) / 2)) x := by
  have hlin := ((hasDerivAt_id' x).sub_const S).div_const 2
  have h := hlin.exp.const_mul (-refinedAppendixJump)
  have hex :
    HasDerivAt (fun y ↦ -refinedAppendixJump * Real.exp ((y - S) / 2))
      ((-refinedAppendixJump / 2) * Real.exp ((x - S) / 2)) x := by
    convert h using 1
    ring
  apply hex.congr_of_eventuallyEq
  have hc : Continuous (fun y : ℝ ↦ S - y) := continuous_const.sub continuous_id'
  filter_upwards [(isOpen_lt continuous_const hc).mem_nhds hx] with y hy
  rw [refined_remainder_right_exact hy.le, show -(S - y) / 2 = (y - S) / 2 by ring]

/-- The second derivative on the reflected exponential interval is one
quarter of the original exponential remainder. -/
theorem hasDerivAt_refined_reflected_expSlope (S x : ℝ) :
    HasDerivAt (fun y ↦ (-refinedAppendixJump / 2) * Real.exp ((y - S) / 2))
      ((-refinedAppendixJump / 4) * Real.exp ((x - S) / 2)) x := by
  have hlin := ((hasDerivAt_id' x).sub_const S).div_const 2
  convert hlin.exp.const_mul (-refinedAppendixJump / 2) using 1
  ring

/-- On the positive support interior, each reflected remainder cell is
the normalized convolution cubic minus the jump exponential. -/
theorem hasDerivAt_refined_reflected_pos_cell {S x : ℝ} {j : ℕ} (hj : j < 578560) (hx : 0 < S - x)
    (hlo : 0 < 10240 * (S - x - 155 / 10 ^ 8 + 13 / 2) - j)
    (hhi : 10240 * (S - x - 155 / 10 ^ 8 + 13 / 2) - j < 1) :
    let t := 10240 * (S - x - 155 / 10 ^ 8 + 13 / 2) - j
    let (a, b, c, d) := refinedSplineControls j
    HasDerivAt (fun y ↦ refinedAppendixRemainder (S - y))
      ((-(10240 : ℝ) / (6 * 10240 * (10 ^ 15) ^ 2)) * cubicBernsteinSlope a b c d t +
        (-refinedAppendixJump / 2) * Real.exp ((x - S) / 2))
      x := by
  let e : ℝ := 155 / 10 ^ 8
  let t (y : ℝ) := 10240 * (S - y - e + 13 / 2) - j
  let A : ℝ := (6 * 10240 * (10 ^ 15) ^ 2)⁻¹
  rcases he : refinedSplineControls j with ⟨a, b, c, d⟩
  have ht : HasDerivAt t (-10240) x := by
    have h₁ := ((hasDerivAt_id' x).const_sub S).sub_const e
    convert ((h₁.add_const (13 / 2)).const_mul 10240).sub_const (j : ℝ) using 1
    ring
  have hC := ((hasDerivAt_cubicBernstein (a : ℝ) b c d (t x)).comp x ht).const_mul A
  have hE := (((hasDerivAt_id' x).sub_const S).div_const 2).exp.const_mul (-refinedAppendixJump)
  have hd :
    HasDerivAt
      (fun y ↦ A * cubicBernstein a b c d (t y) - refinedAppendixJump * Real.exp ((y - S) / 2))
      ((-(10240 : ℝ) / (6 * 10240 * (10 ^ 15) ^ 2)) * cubicBernsteinSlope a b c d (t x) +
        (-refinedAppendixJump / 2) * Real.exp ((x - S) / 2))
      x := by
    convert hC.add hE using 1
    · funext y
      simp only [Pi.add_apply, Function.comp_apply]
      ring
    · dsimp only [A]
      ring
  apply hd.congr_of_eventuallyEq
  have hc : Continuous t := by
    dsimp only [t]; fun_prop
  have hs : Continuous (fun y : ℝ ↦ S - y) := continuous_const.sub continuous_id'
  filter_upwards [(isOpen_lt continuous_const hs).mem_nhds hx,
    (isOpen_lt continuous_const hc).mem_nhds hlo, (isOpen_lt hc continuous_const).mem_nhds hhi] with
    y hy hyl hyr
  have hv := integral_refined_spline_cell hj hyl.le hyr.le
  rw [he] at hv
  have harg : ((j : ℝ) + t y) / 10240 - 13 / 2 = S - y - e := by
    dsimp only [t]
    ring
  change
    (∫ v : ℝ, refinedSplineLinear v * refinedSplineLinear (((j : ℝ) + t y) / 10240 - 13 / 2 - v)) =
      cubicBernstein a b c d (t y) / (6 * 10240 * (10 ^ 15) ^ 2) at hv
  rw [harg] at hv
  rw [refinedAppendixRemainder, ite_eq_left hy.le, refinedAppendixEnvelope,
    refined_spline_clip_kernel_eq hy.le, refinedSplineTranslatedKernel, hv,
    show -(S - y) / 2 = (y - S) / 2 by ring]
  dsimp only [A]
  ring

/-- Inside a positive reflected cell, the derivative of the residual slope
is the scaled Bernstein curvature minus the exponential correction. -/
theorem hasDerivAt_refined_reflected_pos_slope {S x : ℝ} {j : ℕ} (hj : j < 578560) (hx : 0 < S - x)
    (hlo : 0 < 10240 * (S - x - 155 / 10 ^ 8 + 13 / 2) - j)
    (hhi : 10240 * (S - x - 155 / 10 ^ 8 + 13 / 2) - j < 1) :
    let t := 10240 * (S - x - 155 / 10 ^ 8 + 13 / 2) - j
    let (a, b, c, d) := refinedSplineControls j
    HasDerivAt (deriv (fun y ↦ refinedAppendixRemainder (S - y)))
      ((10240 : ℝ) ^ 2 / (6 * 10240 * (10 ^ 15) ^ 2) * cubicBernsteinCurvature a b c d t +
        (-refinedAppendixJump / 4) * Real.exp ((x - S) / 2))
      x := by
  let t (y : ℝ) := 10240 * (S - y - 155 / 10 ^ 8 + 13 / 2) - j
  let N : ℝ := 6 * 10240 * (10 ^ 15) ^ 2
  rcases he : refinedSplineControls j with ⟨a, b, c, d⟩
  have ht : HasDerivAt t (-10240) x := by
    have h := ((hasDerivAt_id' x).const_sub S).sub_const (155 / 10 ^ 8)
    convert ((h.add_const (13 / 2)).const_mul 10240).sub_const (j : ℝ) using 1
    ring
  have hC := ((hasDerivAt_cubicBernsteinSlope a b c d (t x)).comp x ht).const_mul (-(10240 : ℝ) / N)
  have hE := (((hasDerivAt_id' x).sub_const S).div_const 2).exp.const_mul (-refinedAppendixJump / 2)
  have hd :
    HasDerivAt
      (fun y ↦
        (-(10240 : ℝ) / N) * cubicBernsteinSlope a b c d (t y) +
          (-refinedAppendixJump / 2) * Real.exp ((y - S) / 2))
      ((10240 : ℝ) ^ 2 / N * cubicBernsteinCurvature a b c d (t x) +
        (-refinedAppendixJump / 4) * Real.exp ((x - S) / 2))
      x := by
    convert hC.add hE using 1
    · funext y
      rw [Pi.add_apply, Function.comp_apply]
    · ring
  apply hd.congr_of_eventuallyEq
  have hc : Continuous t := by
    dsimp only [t]; fun_prop
  have hs : Continuous (fun y : ℝ ↦ S - y) := continuous_const.sub continuous_id'
  filter_upwards [(isOpen_lt continuous_const hs).mem_nhds hx,
    (isOpen_lt continuous_const hc).mem_nhds hlo, (isOpen_lt hc continuous_const).mem_nhds hhi] with
    y hy hyl hyr
  have h := hasDerivAt_refined_reflected_pos_cell hj hy hyl hyr
  rw [he] at h
  exact h.deriv

/-- The largest possible convolution index is twice the largest interior
sample index. Higher coefficients have an empty summation range. -/
theorem refined_conv_right_zero {k : ℕ} (hk : 578556 < k) : refinedSplineConvCoeff k = 0 := by
  unfold refinedSplineConvCoeff
  rw [Finset.Icc_eq_empty_of_lt (by omega), Finset.sum_empty]

/-- The last difference of one convolution cell equals the first
difference of the following cell. -/
theorem refined_controls_adjacent_diff (j : ℕ) :
    (refinedSplineControls j).2.2.2 - (refinedSplineControls j).2.2.1 =
      (refinedSplineControls (j + 1)).2.1 - (refinedSplineControls (j + 1)).1 := by
  simp only [refined_spline_controls_eq, Nat.add_assoc]
  ring

/-- Continuous extension of the reflected slope on a positive cell,
with the Bernstein coordinate supplied explicitly. -/
noncomputable def refinedPositiveSlope (j : ℕ) (S x t : ℝ) : ℝ :=
  let (a, b, c, d) := refinedSplineControls j
  (-(10240 : ℝ) / (6 * 10240 * (10 ^ 15) ^ 2)) * cubicBernsteinSlope a b c d t +
    (-refinedAppendixJump / 2) * Real.exp ((x - S) / 2)

/-- The one-sided positive-cell slopes coincide at a shared endpoint.
The common exponential correction contributes no jump. -/
theorem refined_positive_slope_adjacent (j : ℕ) (S x : ℝ) :
    refinedPositiveSlope j S x 1 = refinedPositiveSlope (j + 1) S x 0 := by
  have h := refined_controls_adjacent_diff j
  rcases ha : refinedSplineControls j with ⟨a, b, c, d⟩
  rcases hb : refinedSplineControls (j + 1) with ⟨p, q, r, t⟩
  simp only [ha, hb] at h
  simp only [refinedPositiveSlope, ha, hb, (cubicBernsteinSlope_endpoints _ _ _ _).1,
    (cubicBernsteinSlope_endpoints _ _ _ _).2]
  have hs : (d : ℝ) - c = (q : ℝ) - p := by exact_mod_cast h
  rw [hs]

/-- The convolution slope vanishes at the right support endpoint, so
the residual joins the exponential tail with no slope jump. -/
theorem refined_positive_slope_support (S x : ℝ) :
    refinedPositiveSlope 578559 S x 1 = (-refinedAppendixJump / 2) * Real.exp ((x - S) / 2) := by
  have h : refinedSplineControls 578559 = (refinedSplineConvCoeff 578556, 0, 0, 0) := by
    rw [refined_spline_controls_eq]
    norm_num only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ite_false,
      refined_conv_right_zero (by decide : 578556 < 578557),
      refined_conv_right_zero (by decide : 578556 < 578558),
      refined_conv_right_zero (by decide : 578556 < 578559), mul_zero, add_zero]
  rw [refinedPositiveSlope, h]
  simp only [(cubicBernsteinSlope_endpoints _ _ _ _).2, Int.cast_zero, sub_self, mul_zero, zero_add]

/-- The normalized coordinate of x inside the reflected positive cell. -/
noncomputable def refinedPosRefCoord (S : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  10240 * (S - x - 155 / 10 ^ 8 + 13 / 2) - j

/-- The continuously extended slope used on the reflected positive cell. -/
noncomputable def refinedPosRefSlope (S : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  refinedPositiveSlope j S x (refinedPosRefCoord S j x)

/-- The continuously extended curvature used on the reflected positive cell. -/
noncomputable def refinedPosRefCurvature (S : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  let (a, b, c, d) := refinedSplineControls j
  (10240 : ℝ) ^ 2 / (6 * 10240 * (10 ^ 15) ^ 2) *
      cubicBernsteinCurvature a b c d (refinedPosRefCoord S j x) +
    (-refinedAppendixJump / 4) * Real.exp ((x - S) / 2)

/-- The slope extension differentiates to the curvature extension
throughout the real line. -/
theorem hasDerivAt_refined_pos_ref_slope (S : ℝ) (j : ℕ) (x : ℝ) :
    HasDerivAt (refinedPosRefSlope S j) (refinedPosRefCurvature S j x) x := by
  let t (y : ℝ) := 10240 * (S - y - 155 / 10 ^ 8 + 13 / 2) - j
  let N : ℝ := 6 * 10240 * (10 ^ 15) ^ 2
  rcases he : refinedSplineControls j with ⟨a, b, c, d⟩
  have ht : HasDerivAt t (-10240) x := by
    have h := ((hasDerivAt_id' x).const_sub S).sub_const (155 / 10 ^ 8)
    convert ((h.add_const (13 / 2)).const_mul 10240).sub_const (j : ℝ) using 1
    ring
  have hC := ((hasDerivAt_cubicBernsteinSlope a b c d (t x)).comp x ht).const_mul (-(10240 : ℝ) / N)
  have hE := (((hasDerivAt_id' x).sub_const S).div_const 2).exp.const_mul (-refinedAppendixJump / 2)
  have hd :
    HasDerivAt
      (fun y ↦
        (-(10240 : ℝ) / N) * cubicBernsteinSlope a b c d (t y) +
          (-refinedAppendixJump / 2) * Real.exp ((y - S) / 2))
      ((10240 : ℝ) ^ 2 / N * cubicBernsteinCurvature a b c d (t x) +
        (-refinedAppendixJump / 4) * Real.exp ((x - S) / 2))
      x := by
    convert hC.add hE using 1
    · funext y
      rw [Pi.add_apply, Function.comp_apply]
    · ring
  change HasDerivAt (fun y ↦ refinedPosRefSlope S j y) (refinedPosRefCurvature S j x) x
  simpa only [refinedPosRefSlope, refinedPositiveSlope, refinedPosRefCurvature, he,
    refinedPosRefCoord, t] using hd

/-- Both extensions are continuous, including at the cell endpoints. -/
theorem refined_pos_ref_continuous (S : ℝ) (j : ℕ) :
    Continuous (refinedPosRefSlope S j) ∧ Continuous (refinedPosRefCurvature S j) := by
  refine
    ⟨continuous_iff_continuousAt.mpr
        (fun x ↦ (hasDerivAt_refined_pos_ref_slope S j x).continuousAt),
      ?_⟩
  rcases he : refinedSplineControls j with ⟨a, b, c, d⟩
  change Continuous (fun x ↦ refinedPosRefCurvature S j x)
  simp only [refinedPosRefCurvature, he, refinedPosRefCoord, cubicBernsteinCurvature]
  fun_prop

/-- On the open region of a positive cell, the slope extension applies
to the reflected Appendix A remainder. -/
theorem hasDerivAt_refined_pos_ref_model {S x : ℝ} {j : ℕ} (hj : j < 578560) (hx : 0 < S - x)
    (h₀ : 0 < refinedPosRefCoord S j x) (h₁ : refinedPosRefCoord S j x < 1) :
    HasDerivAt (fun y ↦ refinedAppendixRemainder (S - y)) (refinedPosRefSlope S j x) x := by
  have h := hasDerivAt_refined_reflected_pos_cell hj hx h₀ h₁
  rcases he : refinedSplineControls j with ⟨a, b, c, d⟩
  simpa only [refinedPosRefSlope, refinedPositiveSlope, refinedPosRefCoord, he] using h

end PseudoPrime.PrimeTestBounds.MillerRabin
