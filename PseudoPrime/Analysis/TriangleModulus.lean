/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds

/-! # Fourier modulus of the one-sided triangular weight -/

public section

namespace PseudoPrime.Analysis

/-- Squared length of the two Fourier components of the density 2(1-v)
on [0,1], before multiplication by the factor 2/y². -/
private noncomputable def triangleEnergy (y : ℝ) : ℝ :=
  (y - Real.sin y) ^ 2 + (1 - Real.cos y) ^ 2

/-- Modulus of the Fourier transform of the one-sided triangular density.
The value at frequency zero is the total mass one. -/
noncomputable def triangleModulus (y : ℝ) : ℝ :=
  if y = 0 then 1 else 2 * Real.sqrt (triangleEnergy y) / y ^ 2

/-- At positive frequencies the squared modulus can be differentiated
without differentiating the square root. -/
theorem triangleModulus_sq {y : ℝ} (hy : 0 < y) :
    triangleModulus y ^ 2 = 4 * ((y - Real.sin y) ^ 2 + (1 - Real.cos y) ^ 2) / y ^ 4 := by
  rw [triangleModulus, ite_eq_right hy.ne', div_pow, mul_pow,
    Real.sq_sqrt (show 0 ≤ triangleEnergy y from add_nonneg (sq_nonneg _) (sq_nonneg _))]
  unfold triangleEnergy
  ring

/-- Differentiating the Fourier numerator cancels the mixed sine term. -/
private theorem triangleEnergy_deriv (y : ℝ) :
    HasDerivAt triangleEnergy (2 * y * (1 - Real.cos y)) y := by
  have hs := (hasDerivAt_id' y).sub (Real.hasDerivAt_sin y)
  have hc := (hasDerivAt_const y (1 : ℝ)).sub (Real.hasDerivAt_cos y)
  convert (hs.pow 2).add (hc.pow 2) using 1
  · rfl
  norm_num only [Nat.cast_ofNat, Pi.sub_apply, pow_one]
  ring

/-- Complete the derivative numerator to a negative square using
the half angle identities and the unit circle equation. -/
private theorem triangle_square (y : ℝ) :
    2 * y ^ 2 * (1 - Real.cos y) - 4 * triangleEnergy y =
      -4 * (y * Real.cos (y / 2) - 2 * Real.sin (y / 2)) ^ 2 := by
  have hc := Real.cos_two_mul (y / 2)
  have hs := Real.sin_two_mul (y / 2)
  rw [mul_div_cancel₀ y (by norm_num only : (2 : ℝ) ≠ 0)] at hc hs
  unfold triangleEnergy
  linarith only [Real.sin_sq_add_cos_sq y, Real.sin_sq_add_cos_sq (y / 2), hc,
    congrArg (fun z : ℝ ↦ y ^ 2 * z) hc, congrArg (fun z : ℝ ↦ y * z) hs]

/-- For positive y the derivative of the squared triangular modulus is
a nonpositive multiple of a square. This gives the decreasing weight
required by the reciprocal-sum estimate. -/
theorem triangleModulus_sq_deriv {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t ↦ triangleModulus t ^ 2)
      (-16 * (y * Real.cos (y / 2) - 2 * Real.sin (y / 2)) ^ 2 / y ^ 5) y := by
  have h := ((triangleEnergy_deriv y).const_mul 4).div (hasDerivAt_pow 4 y) (pow_ne_zero 4 hy.ne')
  have he : (fun t ↦ triangleModulus t ^ 2) =ᶠ[nhds y] (fun t ↦ 4 * triangleEnergy t / t ^ 4) := by
    filter_upwards [lt_mem_nhds hy] with t ht
    exact triangleModulus_sq ht
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert h using 1
  norm_num only [Nat.cast_ofNat]
  apply (div_eq_div_iff (pow_ne_zero 5 hy.ne') (pow_ne_zero 2 (pow_ne_zero 4 hy.ne'))).mpr
  linarith only [congrArg (fun z : ℝ ↦ y ^ 8 * z) (triangle_square y)]

/-- Positive frequencies give a strictly positive modulus since sin y < y. -/
theorem triangleModulus_pos {y : ℝ} (hy : 0 < y) : 0 < triangleModulus y := by
  rw [triangleModulus, ite_eq_right hy.ne']
  have he : 0 < triangleEnergy y :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos (sub_pos.mpr (Real.sin_lt hy))) (sq_nonneg _)
  exact div_pos (mul_pos two_pos (Real.sqrt_pos.mpr he)) (sq_pos_of_pos hy)

/-- The modulus decreases on the positive half-line. Apply the derivative
test to its square, then use positivity to compare the square roots. -/
theorem triangleModulus_antitone : AntitoneOn triangleModulus (Set.Ioi 0) := by
  have ha : AntitoneOn (fun t ↦ triangleModulus t ^ 2) (Set.Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
    · exact fun _ ht ↦ (triangleModulus_sq_deriv ht).continuousAt.continuousWithinAt
    · exact fun _ ht ↦
        (triangleModulus_sq_deriv (interior_subset ht)).differentiableAt.differentiableWithinAt
    intro t ht
    have hp : 0 < t := interior_subset ht
    rw [(triangleModulus_sq_deriv hp).deriv]
    exact
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num only) (sq_nonneg _)) (pow_nonneg hp.le 5)
  intro x hx y hy hxy
  have he := Real.sqrt_le_sqrt (ha hx hy hxy)
  rwa [Real.sqrt_sq (triangleModulus_pos hy).le, Real.sqrt_sq (triangleModulus_pos hx).le] at he

/-- Polynomial primitive of the centered quadratic term (1-t)(t-1/3)²
for the triangular density. Its increment on the unit interval is 1/36. -/
private noncomputable def centeredPrimitive (t : ℝ) : ℝ :=
  -t ^ 4 / 4 + 5 * t ^ 3 / 9 - 7 * t ^ 2 / 18 + t / 9

/-- Differentiate the polynomial to recover the centered second moment. -/
private theorem centeredPrimitive_deriv (t : ℝ) :
    HasDerivAt centeredPrimitive ((1 - t) * (t - 1 / 3) ^ 2) t := by
  have h :=
    ((((hasDerivAt_pow 4 t).neg.div_const 4).add
              (((hasDerivAt_pow 3 t).const_mul 5).div_const 9)).sub
          (((hasDerivAt_pow 2 t).const_mul 7).div_const 18)).add
      ((hasDerivAt_id' t).div_const 9)
  convert h using 1
  · rfl
  norm_num only [Nat.cast_ofNat]
  ring

/-- Primitive of the difference between the centered cosine and its
quadratic lower bound, weighted by y²(1-t) on the unit interval. -/
private noncomputable def cosineSurplus (y t : ℝ) : ℝ :=
  (1 - t) * y * Real.sin (y * (t - 1 / 3)) - Real.cos (y * (t - 1 / 3)) -
    y ^ 2 * (t - t ^ 2 / 2 - y ^ 2 / 2 * centeredPrimitive t)

/-- Differentiate the surplus primitive to isolate the cosine inequality. -/
private theorem cosineSurplus_deriv (y t : ℝ) :
    HasDerivAt (cosineSurplus y)
      (y ^ 2 * (1 - t) * (Real.cos (y * (t - 1 / 3)) - (1 - (y * (t - 1 / 3)) ^ 2 / 2))) t := by
  have hi := hasDerivAt_id' t
  have hp := (hi.sub_const (1 / 3)).const_mul y
  have ha := (((hi.const_sub 1).mul_const y).mul hp.sin).sub hp.cos
  have hb :=
    ((hi.sub ((hasDerivAt_pow 2 t).div_const 2)).sub
          ((centeredPrimitive_deriv t).const_mul (y ^ 2 / 2))).const_mul
      (y ^ 2)
  convert ha.sub hb using 1
  · rfl
  norm_num only [Pi.mul_apply, Pi.sub_apply, Nat.cast_ofNat]
  ring

/-- Project the Fourier components onto the direction of the mean phase.
The integrated cosine lower bound loses exactly y²/36 after normalization. -/
private theorem triangle_projection (y : ℝ) :
    y ^ 2 / 2 * (1 - y ^ 2 / 36) ≤
      (y - Real.sin y) * Real.sin (y / 3) + (1 - Real.cos y) * Real.cos (y / 3) := by
  have hm : MonotoneOn (cosineSurplus y) (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun t _ ↦ (cosineSurplus_deriv y t).continuousAt.continuousWithinAt
    · exact fun t _ ↦ (cosineSurplus_deriv y t).differentiableAt.differentiableWithinAt
    intro t ht
    rw [(cosineSurplus_deriv y t).deriv]
    exact
      mul_nonneg
        (mul_nonneg (sq_nonneg _)
          (sub_nonneg.mpr (show t ∈ Set.Icc (0 : ℝ) 1 from interior_subset ht).2))
        (sub_nonneg.mpr Real.one_sub_sq_div_two_le_cos)
  have he := hm (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  unfold cosineSurplus centeredPrimitive at he
  rw [show y * (0 - 1 / 3) = -(y / 3) by ring, Real.sin_neg, Real.cos_neg,
    show y * (1 - 1 / 3) = y - y / 3 by ring, Real.cos_sub] at he
  linarith only [he]

/-- The centered projection is bounded by the length of the two Fourier
components. Expand the orthogonal complement as a nonnegative square. -/
private theorem triangle_projection_le (y : ℝ) :
    (y - Real.sin y) * Real.sin (y / 3) + (1 - Real.cos y) * Real.cos (y / 3) ≤
      Real.sqrt (triangleEnergy y) := by
  apply Real.le_sqrt_of_sq_le
  have h := congrArg (fun u : ℝ ↦ triangleEnergy y * u) (Real.sin_sq_add_cos_sq (y / 3))
  unfold triangleEnergy at h ⊢
  linarith only [h,
    sq_nonneg ((y - Real.sin y) * Real.cos (y / 3) - (1 - Real.cos y) * Real.sin (y / 3))]

/-- At every frequency the triangular modulus loses at most y²/36.
Centering at the mean gives the variance term used in reciprocal sums. -/
theorem triangleModulus_lower (y : ℝ) : 1 - y ^ 2 / 36 ≤ triangleModulus y := by
  rw [triangleModulus]
  by_cases hy : y = 0
  · rw [ite_eq_left hy]
    exact sub_le_self _ (div_nonneg (sq_nonneg _) (by norm_num only))
  · rw [ite_eq_right hy]
    apply (le_div_iff₀ (sq_pos_of_ne_zero hy)).mpr
    linarith only [(triangle_projection y).trans (triangle_projection_le y)]

/-- The frequency response at zero equals the mass of the density. -/
theorem triangleModulus_zero : triangleModulus 0 = 1 := by rw [triangleModulus, ite_eq_left rfl]

/-- On the positive half-line the response is continuous by the explicit formula. -/
theorem triangleModulus_continuousAt {y : ℝ} (hy : 0 < y) : ContinuousAt triangleModulus y := by
  have he := (triangleModulus_sq_deriv hy).continuousAt.sqrt
  apply he.congr
  filter_upwards [lt_mem_nhds hy] with t ht
  exact Real.sqrt_sq (triangleModulus_pos ht).le

/-- The squared Fourier numerator never exceeds y⁴/4 on the nonnegative
axis, by integrating the elementary quadratic lower bound for cosine. -/
private theorem triangleEnergy_upper {y : ℝ} (hy : 0 ≤ y) : triangleEnergy y ≤ y ^ 4 / 4 := by
  let f := fun t : ℝ ↦ t ^ 4 / 4 - triangleEnergy t
  have hd (t : ℝ) : HasDerivAt f (t ^ 3 - 2 * t * (1 - Real.cos t)) t := by
    convert ((hasDerivAt_pow 4 t).div_const 4).sub (triangleEnergy_deriv t) using 1
    norm_num only [Nat.cast_ofNat]
    ring
  have hm : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun t _ ↦ (hd t).continuousAt.continuousWithinAt
    · exact fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt
    intro t ht
    rw [(hd t).deriv]
    have hp : 0 ≤ t := interior_subset ht
    linarith only [mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos (x := t)) hp]
  have h := hm (Set.mem_Ici.mpr le_rfl) hy hy
  have he : f 0 = 0 := by norm_num only [f, triangleEnergy, Real.sin_zero, Real.cos_zero]
  exact sub_nonneg.mp (he.symm.le.trans h)

/-- The triangular modulus is bounded above by one on nonnegative arguments. -/
theorem triangleModulus_le_one {y : ℝ} (hy : 0 ≤ y) : triangleModulus y ≤ 1 := by
  rcases hy.eq_or_lt with h | h
  · rw [← h, triangleModulus_zero]
  rw [triangleModulus, ite_eq_right h.ne', div_le_iff₀ (sq_pos_of_pos h)]
  have hs : Real.sqrt (triangleEnergy y) ≤ y ^ 2 / 2 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨div_nonneg (sq_nonneg _) two_pos.le, (triangleEnergy_upper hy).trans_eq (by ring)⟩
  linarith only [hs]

/-- For y ≥ 1 the explicit response is at most 6/y, hence tends to zero. -/
theorem triangleModulus_tail {y : ℝ} (hy : 1 ≤ y) : triangleModulus y ≤ 6 / y := by
  have hp := zero_lt_one.trans_le hy
  have hs : Real.sqrt (triangleEnergy y) ≤ 3 * y := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by linarith only [hy], ?_⟩
    unfold triangleEnergy
    have ha := (abs_le.mp (Real.abs_sin_le_one y)).1
    have hb := (abs_le.mp (Real.abs_cos_le_one y)).1
    linarith only [Real.sin_sq_add_cos_sq y, hb, hy, mul_le_mul_of_nonneg_right ha hp.le,
      mul_le_mul_of_nonneg_right hy hp.le]
  rw [triangleModulus, ite_eq_right hp.ne', div_le_div_iff₀ (sq_pos_of_pos hp) hp]
  linarith only [mul_le_mul_of_nonneg_right hs hp.le]

/-- The sixth-degree lower bound for cosine on the nonnegative axis
follows by integrating the fifth-degree sine upper bound. -/
private theorem cos_lower_six {y : ℝ} (hy : 0 ≤ y) :
    1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 ≤ Real.cos y := by
  let f := fun t : ℝ ↦ Real.cos t + t ^ 2 / 2 - t ^ 4 / 24 + t ^ 6 / 720
  have hd (t : ℝ) : HasDerivAt f (-Real.sin t + t - t ^ 3 / 6 + t ^ 5 / 120) t := by
    convert
      (((Real.hasDerivAt_cos t).add ((hasDerivAt_pow 2 t).div_const 2)).sub
            ((hasDerivAt_pow 4 t).div_const 24)).add
        ((hasDerivAt_pow 6 t).div_const 720) using
      1
    norm_num only [Nat.cast_ofNat]
    ring
  have hm : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun t _ ↦ (hd t).continuousAt.continuousWithinAt
    · exact fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt
    intro t ht
    rw [(hd t).deriv]
    have hp : 0 ≤ t := interior_subset ht
    linarith only [Real.sin_le_sub_cube_add_pow_five hp]
  have h := hm (Set.mem_Ici.mpr le_rfl) hy hy
  have he : f 0 = 1 := by norm_num only [f, Real.cos_zero]
  rw [he] at h
  dsimp only [f] at h
  linarith only [h]

/-- Integrating the refined cosine bound retains the negative sixth
power in the squared Fourier numerator. -/
private theorem triangle_energy_eight {y : ℝ} (hy : 0 ≤ y) :
    triangleEnergy y ≤ y ^ 4 / 4 - y ^ 6 / 72 + y ^ 8 / 2880 := by
  let f := fun t : ℝ ↦ t ^ 4 / 4 - t ^ 6 / 72 + t ^ 8 / 2880 - triangleEnergy t
  have hd (t : ℝ) :
    HasDerivAt f (t ^ 3 - t ^ 5 / 12 + t ^ 7 / 360 - 2 * t * (1 - Real.cos t)) t := by
    convert
      ((((hasDerivAt_pow 4 t).div_const 4).sub ((hasDerivAt_pow 6 t).div_const 72)).add
            ((hasDerivAt_pow 8 t).div_const 2880)).sub
        (triangleEnergy_deriv t) using
      1
    norm_num only [Nat.cast_ofNat]
    ring
  have hm : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun t _ ↦ (hd t).continuousAt.continuousWithinAt
    · exact fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt
    intro t ht
    rw [(hd t).deriv]
    have hp : 0 ≤ t := interior_subset ht
    linarith only [mul_le_mul_of_nonneg_left (cos_lower_six hp) hp]
  have h := hm (Set.mem_Ici.mpr le_rfl) hy hy
  have he : f 0 = 0 := by norm_num only [f, triangleEnergy, Real.sin_zero, Real.cos_zero]
  exact sub_nonneg.mp (he.symm.le.trans h)

/-- The quartic majorant of the modulus gives the negative contribution
to the first logarithmic moment on the interval from zero to one. -/
theorem triangleModulus_quartic {y : ℝ} (hy : 0 < y) :
    triangleModulus y ≤ 1 - y ^ 2 / 36 + y ^ 4 / 1440 := by
  have hs : triangleModulus y ^ 2 ≤ 1 - y ^ 2 / 18 + y ^ 4 / 720 := by
    rw [triangleModulus_sq hy, div_le_iff₀ (pow_pos hy 4)]
    have h := triangle_energy_eight hy.le
    unfold triangleEnergy at h
    linarith only [h]
  linarith only [hs, sq_nonneg (triangleModulus y - 1)]

end PseudoPrime.Analysis
