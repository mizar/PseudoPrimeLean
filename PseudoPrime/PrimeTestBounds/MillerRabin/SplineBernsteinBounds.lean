/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineClipEnvelope
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineClipEnvelope
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineEnvelope
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineAppendixEnvelope
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineAppendixEnvelope
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineTranslation

/-! # Integral and derivative bounds for cubic Bernstein cells -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The slope of a cubic Bernstein interpolant is the quadratic Bernstein
polynomial of three successive control differences, multiplied by three. -/
noncomputable def cubicBernsteinSlope (a b c d x : ℝ) : ℝ :=
  3 * ((b - a) * (1 - x) ^ 2 + 2 * (c - b) * x * (1 - x) + (d - c) * x ^ 2)

/-- The curvature of the cubic interpolant is the affine blend of its two
second control differences, multiplied by six. -/
noncomputable def cubicBernsteinCurvature (a b c d x : ℝ) : ℝ :=
  6 * ((c - 2 * b + a) * (1 - x) + (d - 2 * c + b) * x)

/-- Differentiate the Bernstein interpolant and collect first differences. -/
theorem hasDerivAt_cubicBernstein (a b c d x : ℝ) :
    HasDerivAt (cubicBernstein a b c d) (cubicBernsteinSlope a b c d x) x := by
  have hu : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := (hasDerivAt_id' x).const_sub 1
  have hx := hasDerivAt_id' x
  have h₀ := (hu.pow 3).mul_const a
  have h₁ := (((hx.const_mul 3).mul (hu.pow 2)).mul_const b)
  have h₂ := ((((hx.pow 2).const_mul 3).mul hu).mul_const c)
  have h₃ := (hx.pow 3).mul_const d
  have h := ((h₀.add h₁).add h₂).add h₃
  simp only [Pi.pow_apply] at h
  unfold cubicBernstein cubicBernsteinSlope
  convert h using 1
  ring

/-- The derivative of the slope gives the affine curvature. -/
theorem hasDerivAt_cubicBernsteinSlope (a b c d x : ℝ) :
    HasDerivAt (cubicBernsteinSlope a b c d) (cubicBernsteinCurvature a b c d x) x := by
  have hu : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := (hasDerivAt_id' x).const_sub 1
  have hx := hasDerivAt_id' x
  have h₀ := (hu.pow 2).const_mul (b - a)
  have h₁ := (hx.const_mul (2 * (c - b))).mul hu
  have h₂ := (hx.pow 2).const_mul (d - c)
  have h := ((h₀.add h₁).add h₂).const_mul 3
  unfold cubicBernsteinSlope cubicBernsteinCurvature
  convert h using 1
  ring

/-- First derivatives at the endpoints depend only on the adjacent controls. -/
theorem cubicBernsteinSlope_endpoints (a b c d : ℝ) :
    cubicBernsteinSlope a b c d 0 = 3 * (b - a) ∧ cubicBernsteinSlope a b c d 1 = 3 * (d - c) := by
  constructor <;>
    simp only [cubicBernsteinSlope, sub_zero, one_pow, mul_one, mul_zero,
      zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, zero_add, sub_self]

/-- Physical or reflected grid coordinates scale the slope by the affine
coordinate derivative. The normalization factor commutes with differentiation. -/
theorem hasDerivAt_scaled_cubic (a b c d A B E x : ℝ) :
    HasDerivAt (fun y ↦ A * cubicBernstein a b c d (B * y + E))
      (A * B * cubicBernsteinSlope a b c d (B * x + E)) x := by
  have hl := ((hasDerivAt_id' x).const_mul B).add_const E
  have hp := (hasDerivAt_cubicBernstein a b c d (B * x + E)).comp x hl
  convert hp.const_mul A using 1
  · funext y
    rw [Function.comp_apply]
  · ring

/-- The second derivative scales by the square of the affine coordinate slope. -/
theorem hasDerivAt_scaled_cubicSlope (a b c d A B E x : ℝ) :
    HasDerivAt (fun y ↦ A * B * cubicBernsteinSlope a b c d (B * y + E))
      (A * B ^ 2 * cubicBernsteinCurvature a b c d (B * x + E)) x := by
  have hl := ((hasDerivAt_id' x).const_mul B).add_const E
  have hp := (hasDerivAt_cubicBernsteinSlope a b c d (B * x + E)).comp x hl
  convert hp.const_mul (A * B) using 1
  · funext y
    rw [Function.comp_apply]
  · ring

/-- The absolute integral of an affine function on the unit interval is
bounded by the average of its two endpoint absolute values. -/
theorem abs_affine_integral_le (p q : ℝ) :
    (∫ t in (0 : ℝ)..1, |(1 - t) * p + t * q|) ≤ (|p| + |q|) / 2 := by
  let F (t : ℝ) := |(1 - t) * p + t * q|
  let G (t : ℝ) := (1 - t) * |p| + t * |q|
  have hF : Continuous F := by
    dsimp only [F]; fun_prop
  have hG : Continuous G := by
    dsimp only [G]; fun_prop
  have hle : (∫ t in (0 : ℝ)..1, F t) ≤ ∫ t in (0 : ℝ)..1, G t := by
    apply
      intervalIntegral.integral_mono_on zero_le_one (hF.intervalIntegrable 0 1)
        (hG.intervalIntegrable 0 1)
    intro t ht
    dsimp only [F, G]
    exact
      (abs_add_le _ _).trans_eq
        (by rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1])
  have hGint : (∫ t in (0 : ℝ)..1, G t) = (|p| + |q|) / 2 := by
    let P (t : ℝ) := |p| * t + (|q| - |p|) * t ^ 2 / 2
    have hP (t : ℝ) : HasDerivAt P (G t) t := by
      have ht := hasDerivAt_id' t
      have hp := (ht.const_mul |p|).add (((ht.pow 2).const_mul (|q| - |p|)).div_const 2)
      convert hp using 1
      dsimp only [G]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hP t) (hG.intervalIntegrable 0 1)]
    dsimp only [P]
    ring
  exact hle.trans_eq hGint

/-- On the unit cell the absolute integral of Bernstein curvature is
bounded by the sum of the two absolute changes of its quadratic slopes. -/
theorem cubic_curvature_abs_integral_le (a b c d : ℝ) :
    (∫ t in (0 : ℝ)..1, |cubicBernsteinCurvature a b c d t|) ≤
      3 * (|(c - b) - (b - a)| + |(d - c) - (c - b)|) := by
  let p := c - 2 * b + a
  let q := d - 2 * c + b
  have hpoint (t : ℝ) : |cubicBernsteinCurvature a b c d t| = 6 * |(1 - t) * p + t * q| := by
    unfold cubicBernsteinCurvature
    rw [abs_mul, abs_of_nonneg (by norm_num only : (0 : ℝ) ≤ 6)]
    congr 2
    dsimp only [p, q]
    ring
  simp_rw [hpoint]
  rw [intervalIntegral.integral_const_mul]
  have h := mul_le_mul_of_nonneg_left (abs_affine_integral_le p q) (by norm_num only : (0 : ℝ) ≤ 6)
  convert h using 1
  dsimp only [p, q]
  have hp : c - 2 * b + a = (c - b) - (b - a) := by ring
  have hq : d - 2 * c + b = (d - c) - (c - b) := by ring
  rw [hp, hq]
  ring

/-- The absolute mass of a cubic Bernstein cell is bounded by one quarter
of the sum of its absolute controls. -/
theorem cubic_bernstein_abs_integral_le (a b c d : ℝ) :
    (∫ t in (0 : ℝ)..1, |cubicBernstein a b c d t|) ≤ (|a| + |b| + |c| + |d|) / 4 := by
  have hc (p q r s : ℝ) : Continuous (cubicBernstein p q r s) :=
    Differentiable.continuous (fun t ↦ (hasDerivAt_cubicBernstein p q r s t).differentiableAt)
  refine le_trans ?_ (integral_cubic_bernstein |a| |b| |c| |d|).le
  apply intervalIntegral.integral_mono_on zero_le_one
  · exact ((hc a b c d).abs).intervalIntegrable 0 1
  · exact (hc |a| |b| |c| |d|).intervalIntegrable 0 1
  intro t ht
  have h₀ : 0 ≤ (1 - t) ^ 3 := pow_nonneg (sub_nonneg.mpr ht.2) 3
  have h₁ : 0 ≤ 3 * t * (1 - t) ^ 2 := mul_nonneg (mul_nonneg (by norm_num only) ht.1) (sq_nonneg _)
  have h₂ : 0 ≤ 3 * t ^ 2 * (1 - t) :=
    mul_nonneg (mul_nonneg (by norm_num only) (sq_nonneg _)) (sub_nonneg.mpr ht.2)
  have h₃ : 0 ≤ t ^ 3 := pow_nonneg ht.1 3
  rw [cubicBernstein, cubicBernstein]
  have H (u v w z : ℝ) : |u + v + w + z| ≤ |u| + |v| + |w| + |z| :=
    (abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
  have h := H ((1 - t) ^ 3 * a) (3 * t * (1 - t) ^ 2 * b) (3 * t ^ 2 * (1 - t) * c) (t ^ 3 * d)
  rw [abs_mul ((1 - t) ^ 3) a, abs_mul (3 * t * (1 - t) ^ 2) b, abs_mul (3 * t ^ 2 * (1 - t)) c,
    abs_mul (t ^ 3) d, abs_of_nonneg h₀, abs_of_nonneg h₁, abs_of_nonneg h₂, abs_of_nonneg h₃] at h
  exact h

private theorem interval_rescale_unit (g : ℝ → ℝ) (s : ℝ) {w : ℝ} (hw : 0 < w) :
    (∫ x in s..s + w, g ((x - s) / w)) = w * ∫ t in (0 : ℝ)..1, g t := by
  have h :=
    intervalIntegral.smul_integral_comp_add_mul (a := (0 : ℝ)) (b := (1 : ℝ))
      (fun x ↦ g ((x - s) / w)) w s
  simp only [smul_eq_mul, mul_zero, add_zero, mul_one, add_sub_cancel_left,
    mul_div_cancel_left₀ _ hw.ne'] at h
  exact h.symm

/-- The absolute mass of a Bernstein cell scales by its width and
the absolute value of its normalization. -/
theorem cubic_physical_abs_integral_le (a b c d s A : ℝ) {w : ℝ} (hw : 0 < w) :
    (∫ x in s..s + w, |A * cubicBernstein a b c d ((x - s) / w)|) ≤
      (w * |A|) * ((|a| + |b| + |c| + |d|) / 4) := by
  have h := interval_rescale_unit (fun t ↦ |A * cubicBernstein a b c d t|) s hw
  rw [h]
  simp_rw [abs_mul]
  rw [intervalIntegral.integral_const_mul, ← mul_assoc]
  exact
    mul_le_mul_of_nonneg_left (cubic_bernstein_abs_integral_le a b c d)
      (mul_nonneg hw.le (abs_nonneg A))

/-- The absolute second-derivative integral of a Bernstein cell scales
by inverse width and absolute normalization. -/
theorem cubic_physical_curvature_le (a b c d s A : ℝ) {w : ℝ} (hw : 0 < w) :
    (∫ x in s..s + w, |(A / w ^ 2) * cubicBernsteinCurvature a b c d ((x - s) / w)|) ≤
      (|A| / w) * (3 * (|(c - b) - (b - a)| + |(d - c) - (c - b)|)) := by
  have h := interval_rescale_unit (fun t ↦ |(A / w ^ 2) * cubicBernsteinCurvature a b c d t|) s hw
  rw [h]
  simp_rw [abs_mul, abs_div, abs_of_nonneg (sq_nonneg w)]
  rw [intervalIntegral.integral_const_mul, ← mul_assoc,
    show w * (|A| / w ^ 2) = |A| / w by rw [sq, ← div_div, mul_div_cancel₀ _ hw.ne']]
  exact
    mul_le_mul_of_nonneg_left (cubic_curvature_abs_integral_le a b c d)
      (div_nonneg (abs_nonneg A) hw.le)

/-- The translated convolution has absolute mass bounded by the
mean of the absolute Bernstein controls times the cell width. -/
theorem refined_translated_cell_mass_le {j : ℕ} (hj : j < 578560) :
    let s : ℝ := 155 / 10 ^ 8 - 13 / 2 + (j : ℝ) / 10240
    let (a, b, c, d) := refinedSplineControls j
    (∫ u in s..s + 1 / 10240, |refinedSplineTranslatedKernel (155 / 10 ^ 8) u|) ≤
      (|((a : ℤ) : ℝ)| + |((b : ℤ) : ℝ)| + |((c : ℤ) : ℝ)| + |((d : ℤ) : ℝ)|) /
        (24 * 10240 ^ 2 * (10 ^ 15) ^ 2) := by
  let e : ℝ := 155 / 10 ^ 8
  let s : ℝ := e - 13 / 2 + (j : ℝ) / 10240
  let w : ℝ := 1 / 10240
  let A : ℝ := (6 * 10240 * (10 ^ 15) ^ 2)⁻¹
  rcases he : refinedSplineControls j with ⟨a, b, c, d⟩
  have hw : 0 < w := by norm_num only [w]
  change (∫ u in s..s + w, |refinedSplineTranslatedKernel (155 / 10 ^ 8) u|) ≤ _
  have h := cubic_physical_abs_integral_le a b c d s A hw
  rw [abs_of_nonneg (by norm_num only [A] : 0 ≤ A)] at h
  convert h using 1
  · apply intervalIntegral.integral_congr
    intro u hu
    have hu' : u ∈ Set.Icc s (s + w) := by
      simpa only [Set.uIcc_of_le (le_add_of_nonneg_right hw.le)] using hu
    let t := (u - s) / w
    have ht₀ : 0 ≤ t := div_nonneg (sub_nonneg.mpr hu'.1) hw.le
    have ht₁ : t ≤ 1 := (div_le_one hw).mpr (sub_le_iff_le_add.mpr ((add_comm s w) ▸ hu'.2))
    have hk := integral_refined_spline_cell hj ht₀ ht₁
    have harg : ((j : ℝ) + t) / 10240 - 13 / 2 = u - e := by
      dsimp only [t, w, s]
      ring
    rw [he, harg] at hk
    change |(∫ v : ℝ, refinedSplineLinear v * refinedSplineLinear (u - e - v))| = _
    rw [hk]
    apply congrArg abs
    dsimp only [A]
    ring
  · dsimp only [w, A]
    ring

/-- The absolute mass allowance obtained from the four cell controls. -/
noncomputable def refinedPosMassCost (j : ℕ) : ℝ :=
  let (a, b, c, d) := refinedSplineControls j
  (|(a : ℝ)| + |(b : ℝ)| + |(c : ℝ)| + |(d : ℝ)|) / (24 * 10240 ^ 2 * (10 ^ 15) ^ 2)

/-- On the entire nonnegative support, the envelope's absolute mass
is bounded by the positive cell costs, including the cell crossing zero. -/
theorem refined_pos_envelope_mass_le :
    (∫ u in (0 : ℝ)..(50 + 155 / 10 ^ 8), |refinedAppendixEnvelope u|) ≤
      ∑ k ∈ Finset.range 512001, refinedPosMassCost (66559 + k) := by
  let e : ℝ := 155 / 10 ^ 8
  let F (u : ℝ) := |refinedSplineTranslatedKernel e u|
  let a (k : ℕ) : ℝ := e + ((k : ℝ) - 1) / 10240
  have hF : Continuous F := by
    unfold F refinedSplineTranslatedKernel
    exact (continuous_refined_self_convolution.comp (continuous_id.sub continuous_const)).abs
  have h₀ : a 0 ≤ 0 := by norm_num only [a, e, Nat.cast_zero]
  have h₁ : a 512001 = 50 + e := by norm_num only [a, Nat.cast_ofNat, e]
  have hright : 0 ≤ 50 + e := by norm_num only [e]
  change (∫ u in (0 : ℝ)..50 + e, |refinedAppendixEnvelope u|) ≤ _
  have heq :
    (∫ u in (0 : ℝ)..50 + e, |refinedAppendixEnvelope u|) = ∫ u in (0 : ℝ)..50 + e, F u := by
    apply intervalIntegral.integral_congr_Ioo_of_le hright
    intro u hu
    simp only [F, e, refinedAppendixEnvelope, refined_spline_clip_kernel_eq hu.1.le]
  rw [heq]
  have hm :=
    intervalIntegral.integral_mono_interval (μ := MeasureTheory.volume) h₀ hright (le_of_eq h₁.symm)
      (Filter.Eventually.of_forall fun u ↦ abs_nonneg (refinedSplineTranslatedKernel e u))
      (hF.intervalIntegrable _ _)
  apply hm.trans
  rw [←
    intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume) (a := a) (n :=
      512001) (fun k _ ↦ hF.intervalIntegrable (a k) (a (k + 1)))]
  apply Finset.sum_le_sum
  intro k hk
  have hj : 66559 + k < 578560 := Nat.add_lt_add_left (Finset.mem_range.mp hk) 66559
  have hl : a k = e - 13 / 2 + ((66559 + k : ℕ) : ℝ) / 10240 := by
    simp only [a, Nat.cast_add, Nat.cast_ofNat]
    ring
  have hr : a (k + 1) = a k + 1 / 10240 := by
    dsimp only [a]
    rw [Nat.cast_add, Nat.cast_one]
    ring
  rw [hr, hl]
  have h := refined_translated_cell_mass_le hj
  rcases hrow : refinedSplineControls (66559 + k) with ⟨p, q, r, t⟩
  rw [hrow] at h
  simpa only [F, e, refinedPosMassCost, hrow] using h

end PseudoPrime.PrimeTestBounds.MillerRabin
