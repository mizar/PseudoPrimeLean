/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPsi08Concavity
public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianLogPolyCurvature
import PseudoPrime.Analysis.LogTaylorBounds
public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterReflectedMoments
import Mathlib.Analysis.Convex.Deriv

/-! # Curvature bounds on the six low-radius uniform Korselt cells -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The shifted curvature polynomial of the fixed reflected terms, in `z - 9`. -/
noncomputable def smallCurvatureP (v : ℝ) : ℝ :=
  (501015128409 + 290298567810 * v + 71066793450 * v ^ 2 + 8931805730 * v ^ 3 + 567012200 * v ^ 4 +
      14421213 * v ^ 5) /
    312500

/-- The conductor curvature polynomial at shifted logarithm `9 + v`. -/
noncomputable def smallCurvatureQ (v : ℝ) : ℝ :=
  (1566 * v ^ 2 + 7438 * v - 9904) / 625

/-- The fixed reflected curvature increases on the nonnegative ray. -/
private theorem small_curvature_p_mono : MonotoneOn smallCurvatureP (Set.Ici 0) := by
  intro x hx y _ hxy
  have hp (k : ℕ) := pow_le_pow_left₀ hx hxy k
  unfold smallCurvatureP
  linarith only [hxy, hp 2, hp 3, hp 4, hp 5]

/-- The conductor curvature increases on the nonnegative ray. -/
private theorem small_curvature_q_mono : MonotoneOn smallCurvatureQ (Set.Ici 0) := by
  intro x hx y _ hxy
  unfold smallCurvatureQ
  linarith only [hxy, pow_le_pow_left₀ hx hxy 2]

/-- A radius and logarithm box bound the potentially negative conductor term
by the product of an upper prefactor and a nonpositive lower curvature. -/
private theorem small_curvature_box {τ r z l u b : ℝ} (ht : 0 ≤ τ) (ht' : τ ≤ 5 / 2) (hr : 0 ≤ r)
    (hr' : r ≤ b) (hl : 9 ≤ l) (hz : l ≤ z) (hz' : z ≤ u)
    (h : 0 < smallCurvatureP (l - 9) + 5 * b * u ^ 3 * min 0 (smallCurvatureQ (l - 9))) :
    0 < smallCurvatureP (z - 9) + 2 * τ * r * z ^ 3 * smallCurvatureQ (z - 9) := by
  have hz0 : 0 ≤ z := by linarith only [hl, hz]
  have hv : l - 9 ≤ z - 9 := sub_le_sub_right hz 9
  have hp := small_curvature_p_mono (sub_nonneg.mpr hl) (sub_nonneg.mpr (hl.trans hz)) hv
  have hq := small_curvature_q_mono (sub_nonneg.mpr hl) (sub_nonneg.mpr (hl.trans hz)) hv
  have ha : 0 ≤ 2 * τ * r * z ^ 3 :=
    mul_nonneg (mul_nonneg (mul_nonneg two_pos.le ht) hr) (pow_nonneg hz0 _)
  have hb : 2 * τ * r * z ^ 3 ≤ 5 * b * u ^ 3 :=
    mul_le_mul (mul_le_mul (by linarith only [ht']) hr' hr (by norm_num only))
      (pow_le_pow_left₀ hz0 hz' 3) (pow_nonneg hz0 _) (mul_nonneg (by norm_num only) (hr.trans hr'))
  have hlow := mul_le_mul_of_nonpos_right hb (min_le_left 0 (smallCurvatureQ (l - 9)))
  have hhigh := mul_le_mul_of_nonneg_left ((min_le_right 0 _).trans hq) ha
  exact h.trans_le (add_le_add hp (hlow.trans hhigh))

/-- The lower rational logarithm certificate transfers to the shifted log. -/
private theorem shifted_log_lower {a : ℚ} {j : ℕ} {r : ℝ} {l : ℚ} (ha : 0 < (a : ℝ))
    (hr : (a : ℝ) ≤ r) (h : Analysis.rationalLogIntervalCheck a j 20 ((l - 21 / 8) / 2) 4 = true) :
    (l : ℝ) ≤ 21 / 8 + 2 * Real.log r := by
  have hh := (Analysis.rationalLogIntervalCheck_sound h).1.trans (Real.log_le_log ha hr)
  simp only [Rat.cast_div, Rat.cast_sub, Rat.cast_ofNat] at hh
  linarith only [hh]

/-- The upper rational logarithm certificate transfers to the shifted log. -/
private theorem shifted_log_upper {b : ℚ} {j : ℕ} {r : ℝ} {u : ℚ} (hr : 0 < r) (hb : r ≤ (b : ℝ))
    (h : Analysis.rationalLogIntervalCheck b j 20 3 ((u - 21 / 8) / 2) = true) :
    21 / 8 + 2 * Real.log r ≤ (u : ℝ) := by
  have hh := (Real.log_le_log hr hb).trans (Analysis.rationalLogIntervalCheck_sound h).2
  simp only [Rat.cast_div, Rat.cast_sub, Rat.cast_ofNat] at hh
  linarith only [hh]

/-- On the six boxes covering radii 25 through 42, the normalized combined
conductor and reflected curvature is positive for slopes up to five halves. -/
theorem uniform_small_curvature_pos {τ r : ℝ} (hτ : 0 ≤ τ) (hτ' : τ ≤ 5 / 2)
    (hr : r ∈ Set.Icc (25 : ℝ) 42) :
    let z := 21 / 8 + 2 * Real.log r
    0 < smallCurvatureP (z - 9) + 2 * τ * r * z ^ 3 * smallCurvatureQ (z - 9) := by
  change 0 < smallCurvatureP (21 / 8 + 2 * Real.log r - 9) + _
  have hr0 : 0 ≤ r := (show (0 : ℝ) ≤ 25 by norm_num only).trans hr.1
  have hrp : 0 < r := (show (0 : ℝ) < 25 by norm_num only).trans_le hr.1
  by_cases h0 : r ≤ 26
  · exact
      small_curvature_box (l := 9.062) (u := 9.142) (b := 26) hτ hτ' hr0 h0 (by norm_num only)
        (shifted_log_lower (a := 25) (j := 5) (by norm_num only) hr.1 (by decide +kernel))
        (shifted_log_upper (b := 26) (j := 5) hrp h0 (by decide +kernel))
        (by norm_num only [smallCurvatureP, smallCurvatureQ, min_def, ite_false])
  by_cases h1 : r ≤ 28
  · exact
      small_curvature_box (l := 9.141) (u := 9.29) (b := 28) hτ hτ' hr0 h1 (by norm_num only)
        (shifted_log_lower (a := 26) (j := 5) (by norm_num only) (le_of_lt (lt_of_not_ge h0))
          (by decide +kernel))
        (shifted_log_upper (b := 28) (j := 5) hrp h1 (by decide +kernel))
        (by norm_num only [smallCurvatureP, smallCurvatureQ, min_def, ite_false])
  by_cases h2 : r ≤ 30
  · exact
      small_curvature_box (l := 9.289) (u := 9.428) (b := 30) hτ hτ' hr0 h2 (by norm_num only)
        (shifted_log_lower (a := 28) (j := 5) (by norm_num only) (le_of_lt (lt_of_not_ge h1))
          (by decide +kernel))
        (shifted_log_upper (b := 30) (j := 5) hrp h2 (by decide +kernel))
        (by norm_num only [smallCurvatureP, smallCurvatureQ, min_def, ite_false])
  by_cases h3 : r ≤ 34
  · exact
      small_curvature_box (l := 9.427) (u := 9.678) (b := 34) hτ hτ' hr0 h3 (by norm_num only)
        (shifted_log_lower (a := 30) (j := 5) (by norm_num only) (le_of_lt (lt_of_not_ge h2))
          (by decide +kernel))
        (shifted_log_upper (b := 34) (j := 6) hrp h3 (by decide +kernel))
        (by norm_num only [smallCurvatureP, smallCurvatureQ, min_def, ite_false])
  by_cases h4 : r ≤ 38
  · exact
      small_curvature_box (l := 9.677) (u := 9.901) (b := 38) hτ hτ' hr0 h4 (by norm_num only)
        (shifted_log_lower (a := 34) (j := 6) (by norm_num only) (le_of_lt (lt_of_not_ge h3))
          (by decide +kernel))
        (shifted_log_upper (b := 38) (j := 6) hrp h4 (by decide +kernel))
        (by norm_num only [smallCurvatureP, smallCurvatureQ, min_def, ite_false])
  exact
    small_curvature_box (l := 9.9) (u := 10.101) (b := 42) hτ hτ' hr0 hr.2 (by norm_num only)
      (shifted_log_lower (a := 38) (j := 6) (by norm_num only) (le_of_lt (lt_of_not_ge h4))
        (by decide +kernel))
      (shifted_log_upper (b := 42) (j := 6) hrp hr.2 (by decide +kernel))
      (by norm_num only [smallCurvatureP, smallCurvatureQ, min_def, ite_false])

/-- The six normalized second-derivative contributions of the fixed reflected
polynomial, including the constant part of the conductor coefficient. -/
noncomputable def uniform_reflected_curvature (z : ℝ) : ℝ :=
  let p : ℝ := 54 / 25
  (6761 / 1000) * z ^ 3 * quarterPsi08LogCurvature p 5 z +
    (14280 / 1000) * z ^ 2 * quarterPsi08LogCurvature p 4 z +
    (103820 / 1000) * z * quarterPsi08LogCurvature p 3 z +
    (546990 / 1000) * quarterPsi08LogCurvature p 2 z +
    (1905405 / 1000) * (p * (p + 1) * z - 2 * (2 * p + 1)) +
    (3295239 / 1000) * (p * (p + 1))

/-- The normalized curvature computed from the logarithmic monomials is
positive in the certified low-radius interval. -/
theorem uniform_reflected_curvature_pos {τ r : ℝ} (hτ : 0 ≤ τ) (hτ' : τ ≤ 5 / 2)
    (hr : r ∈ Set.Icc (25 : ℝ) 42) :
    let z := 21 / 8 + 2 * Real.log r
    0 <
      uniform_reflected_curvature z +
        2 * τ * r * z ^ 3 * quarterPsi08LogCurvature (29 / 25) 5 z := by
  have hp (z : ℝ) : uniform_reflected_curvature z = smallCurvatureP (z - 9) := by
    unfold uniform_reflected_curvature smallCurvatureP quarterPsi08LogCurvature
    ring
  have hq (z : ℝ) : quarterPsi08LogCurvature (29 / 25) 5 z = smallCurvatureQ (z - 9) := by
    unfold quarterPsi08LogCurvature smallCurvatureQ
    ring
  change 0 < uniform_reflected_curvature (21 / 8 + 2 * Real.log r) + _
  rw [hp, hq]
  exact uniform_small_curvature_pos hτ hτ' hr

/-- The conductor's shifted logarithmic polynomial. -/
noncomputable def uniformConductorPoly : Polynomial ℝ :=
  (Polynomial.X + Polynomial.C (21 / 8)) ^ 5

/-- The fixed conductor term and reflected moment polynomial, expressed in
twice the logarithm so the logarithmic power differentiation API applies. -/
noncomputable def uniformReflectedPoly : Polynomial ℝ :=
  let Z := Polynomial.X + Polynomial.C (21 / 8 : ℝ)
  Polynomial.C (6761 / 1000) * Z ^ 5 + Polynomial.C (14280 / 1000) * Z ^ 4 +
    Polynomial.C (103820 / 1000) * Z ^ 3 +
    Polynomial.C (546990 / 1000) * Z ^ 2 +
    Polynomial.C (1905405 / 1000) * Z +
    Polynomial.C (3295239 / 1000)

/-- The conductor polynomial has the degree-five curvature used in the boxes. -/
theorem uniform_conductor_curvature_eval (t : ℝ) :
    (logPowerCurvature (29 / 25) uniformConductorPoly).eval t =
      (21 / 8 + t) ^ 3 * quarterPsi08LogCurvature (29 / 25) 5 (21 / 8 + t) := by
  simp only [uniformConductorPoly, logPowerCurvature, quarterPsi08LogCurvature,
    Polynomial.derivative_add, Polynomial.derivative_C, Polynomial.derivative_X,
    Polynomial.derivative_pow_succ, Polynomial.derivative_mul, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_zero, Polynomial.derivative_one,
    Polynomial.derivative_zero]
  ring

/-- The fixed polynomial has exactly the curvature certified in the boxes. -/
theorem uniform_reflected_curvature_eval (t : ℝ) :
    (logPowerCurvature (54 / 25) uniformReflectedPoly).eval t =
      uniform_reflected_curvature (21 / 8 + t) := by
  simp only [uniformReflectedPoly, logPowerCurvature, uniform_reflected_curvature,
    quarterPsi08LogCurvature, Polynomial.derivative_add, Polynomial.derivative_C,
    Polynomial.derivative_X, Polynomial.derivative_pow_succ, Polynomial.derivative_mul,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_zero,
    Polynomial.derivative_one, Polynomial.derivative_zero]
  ring

/-- The variable conductor and fixed reflected terms have a joint second
derivative on positive radii, expressed by the two curvature polynomials. -/
private theorem uniform_pair_second (τ : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt
      (deriv
        (fun x ↦
          2 * τ * logPowerPoly (-(29 / 25)) uniformConductorPoly x +
            logPowerPoly (-(54 / 25)) uniformReflectedPoly x))
      (2 * τ * logPowerPoly (-(29 / 25) - 2) (logPowerCurvature (29 / 25) uniformConductorPoly) r +
        logPowerPoly (-(54 / 25) - 2) (logPowerCurvature (54 / 25) uniformReflectedPoly) r)
      r := by
  refine
    (((log_power_poly_second _ uniformConductorPoly hr).const_mul (2 * τ)).add
          (log_power_poly_second _ uniformReflectedPoly hr)).congr_of_eventuallyEq
      ?_
  filter_upwards [isOpen_Ioi.mem_nhds hr] with x hx
  have h₁ := log_power_poly_differentiable (-(29 / 25)) uniformConductorPoly hx
  have h₂ := log_power_poly_differentiable (-(54 / 25)) uniformReflectedPoly hx
  exact ((h₁.hasDerivAt.const_mul (2 * τ)).add h₂.hasDerivAt).deriv

/-- The combined curvature is positive from radius 25. Above the six boxes,
the shifted polynomial and the degree-five conductor curvature are positive. -/
private theorem uniform_curvature_pos {τ r : ℝ} (hτ : 0 ≤ τ) (hτ' : τ ≤ 5 / 2) (hr : (25 : ℝ) ≤ r) :
    let z := 21 / 8 + 2 * Real.log r
    0 <
      uniform_reflected_curvature z +
        2 * τ * r * z ^ 3 * quarterPsi08LogCurvature (29 / 25) 5 z := by
  by_cases h : r ≤ 42
  · exact uniform_reflected_curvature_pos hτ hτ' ⟨hr, h⟩
  let z := 21 / 8 + 2 * Real.log r
  have hz : (101 / 10 : ℝ) ≤ z :=
    (show (101 / 10 : ℝ) ≤ (101 / 10 : ℚ) by norm_num only).trans
      (shifted_log_lower (a := 42) (j := 6) (by norm_num only) (le_of_lt (lt_of_not_ge h))
        (by decide +kernel))
  have hz0 : 0 ≤ z := (show (0 : ℝ) ≤ 101 / 10 by norm_num only).trans hz
  have hv : 0 ≤ z - 9 := by linarith only [hz]
  have he : uniform_reflected_curvature z = smallCurvatureP (z - 9) := by
    unfold uniform_reflected_curvature smallCurvatureP quarterPsi08LogCurvature
    ring
  have hp : 0 < uniform_reflected_curvature z := by
    rw [he]
    exact
      (show 0 < smallCurvatureP 0 by norm_num only [smallCurvatureP]).trans_le
        (small_curvature_p_mono (le_refl _) hv hv)
  have hq := quarter_psi08_main_curvature (p := 29 / 25) (k := 5) le_rfl le_rfl hz
  have hm : 0 ≤ 2 * τ * r * z ^ 3 := by
    exact
      mul_nonneg
        (mul_nonneg (mul_nonneg (by norm_num only) hτ)
          ((show (0 : ℝ) ≤ 25 by norm_num only).trans hr))
        (pow_nonneg hz0 _)
  exact add_pos_of_pos_of_nonneg hp (mul_nonneg hm hq.le)

/-- The combined conductor and reflected error is convex from radius 25
because its second derivative is nonnegative throughout that ray. -/
theorem uniform_pair_convex {τ : ℝ} (hτ : 0 ≤ τ) (hτ' : τ ≤ 5 / 2) :
    ConvexOn ℝ (Set.Ici 25)
      (fun r ↦
        2 * τ * logPowerPoly (-(29 / 25)) uniformConductorPoly r +
          logPowerPoly (-(54 / 25)) uniformReflectedPoly r) := by
  have hp {r : ℝ} (hr : r ∈ Set.Ici (25 : ℝ)) : 0 < r :=
    (show (0 : ℝ) < 25 by norm_num only).trans_le hr
  apply convexOn_of_deriv2_nonneg' (convex_Ici 25)
  · intro r hr
    exact
      (((log_power_poly_differentiable _ uniformConductorPoly (hp hr)).const_mul _).add
          (log_power_poly_differentiable _ uniformReflectedPoly (hp hr))).differentiableWithinAt
  · exact fun r hr ↦ (uniform_pair_second τ (hp hr)).differentiableAt.differentiableWithinAt
  · intro r hr
    change
      0 ≤
        deriv
          (deriv
            (fun x ↦
              2 * τ * logPowerPoly (-(29 / 25)) uniformConductorPoly x +
                logPowerPoly (-(54 / 25)) uniformReflectedPoly x))
          r
    rw [(uniform_pair_second τ (hp hr)).deriv]
    simp only [logPowerPoly, uniform_conductor_curvature_eval, uniform_reflected_curvature_eval]
    have he : r ^ (-(29 / 25 : ℝ) - 2) = r * r ^ (-(54 / 25 : ℝ) - 2) := by
      calc
        _ = r ^ (1 + (-(54 / 25 : ℝ) - 2)) := by
          congr 1
          ring
        _ = _ := by rw [Real.rpow_add (hp hr), Real.rpow_one]
    rw [he]
    have h :=
      mul_nonneg (Real.rpow_nonneg (hp hr).le (-(54 / 25 : ℝ) - 2))
        (uniform_curvature_pos hτ hτ' hr).le
    convert h using 1
    ring

/-- Convexity on the entire radius ray in the form used by the gap. -/
theorem uniform_errors_convex {τ : ℝ} (hτ : 0 ≤ τ) (hτ' : τ ≤ 5 / 2) :
    ConvexOn ℝ (Set.Ici 25)
      (fun r : ℝ ↦
        (2 * τ * r + 5517 / 1000) * r ^ (-(54 / 25 : ℝ)) * (21 / 8 + 2 * Real.log r) ^ 5 +
          r ^ (-(54 / 25 : ℝ)) * quarterMomentPolynomial (21 / 8 + 2 * Real.log r)) := by
  refine (uniform_pair_convex hτ hτ').congr ?_
  intro r hr
  have hp : 0 < r := (show (0 : ℝ) < 25 by norm_num only).trans_le hr
  have he : r ^ (-(29 / 25 : ℝ)) = r * r ^ (-(54 / 25 : ℝ)) := by
    calc
      _ = r ^ (1 + -(54 / 25 : ℝ)) := by norm_num only
      _ = _ := by rw [Real.rpow_add hp, Real.rpow_one]
  simp only [logPowerPoly, uniformConductorPoly, uniformReflectedPoly, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
    quarterMomentPolynomial, he]
  ring

end PseudoPrime.PrimeTestBounds.MillerRabin
