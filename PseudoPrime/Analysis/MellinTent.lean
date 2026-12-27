/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.MellinSegment
public import PseudoPrime.Analysis.LogTent
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Mellin kernels for a tent and its translate -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- The normalized square of the Mellin segment of length h on the
vertical line of real part b. Its transform is exp(by) times the tent
on [0,2h]. The squared denominator makes this multiplier integrable. -/
noncomputable def mellinTent (b h t : ℝ) : ℂ :=
  ((1 / (2 * Real.pi) : ℝ) : ℂ) * mellinSegment b h t ^ 2

/-- Multiply the tent by a further segment of length u. Multiplication
by s then gives the difference between two translated tents. This
kernel will pair with the real part of a logarithmic derivative. -/
noncomputable def mellinTentKernel (b h u t : ℝ) : ℂ :=
  mellinTent b h t * mellinSegment b u t

/-- Expanding the square gives a second difference of three integrable
ramps. In this form the Fourier transform is available termwise. -/
theorem mellinTent_eq (b h : ℝ) :
    mellinTent b h = fun t =>
      (mellinRamp b (2 * h) t - mellinRamp b h t) - (mellinRamp b h t - mellinRamp b 0 t) := by
  funext t
  have he :
    Complex.exp (linePoint b t * ((2 * h : ℝ) : ℂ)) =
      Complex.exp (linePoint b t * h) * Complex.exp (linePoint b t * h) := by
    rw [← Complex.exp_add, ← mul_add, two_mul h, Complex.ofReal_add]
  simp only [mellinTent, mellinSegment, mellinRamp, he, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, div_eq_mul_inv]
  ring

/-- For every positive b the tent multiplier is integrable by
the three vertical inverse-square integrability bounds. -/
theorem integrable_mellinTent {b : ℝ} (hb : 0 < b) (h : ℝ) :
    MeasureTheory.Integrable (mellinTent b h) := by
  rw [mellinTent_eq]
  exact
    ((integrable_mellinRamp hb _).sub (integrable_mellinRamp hb _)).sub
      ((integrable_mellinRamp hb _).sub (integrable_mellinRamp hb _))

/-- The Fourier transform of the tent multiplier is exp(by) times
the real tent. Combine the three Mellin inversions with the factor
1/(2π) already included in the definition. -/
theorem angularFourier_mellinTent {b : ℝ} (hb : 0 < b) (h y : ℝ) :
    angularFourier (mellinTent b h) y = ((Real.exp (b * y) * logTent h y : ℝ) : ℂ) := by
  have hi := integrable_mellinRamp hb
  rw [mellinTent_eq, angularFourier_sub ((hi _).sub' (hi _)) ((hi _).sub' (hi _)),
    angularFourier_sub (hi _) (hi _), angularFourier_sub (hi _) (hi _)]
  simp only [angularFourier_mellinRamp hb, zero_sub, ← Complex.ofReal_sub, logTent, mul_sub]

/-- For h ≥ 0 the transformed tent is zero up to and including
the origin. This includes the first endpoint of the initial test. -/
theorem angularFourier_tent_zero {b h : ℝ} (hb : 0 < b) (hh : 0 ≤ h) (y : ℝ) (hy : y ≤ 0) :
    angularFourier (mellinTent b h) y = 0 := by
  rw [angularFourier_mellinTent hb, logTent_left hh hy, mul_zero, Complex.ofReal_zero]

/-- The product of the tent and a further nonnegative segment is
integrable whenever the real part b is positive. -/
theorem integrable_mellinTentKernel {b u : ℝ} (hb : 0 < b) (hu : 0 ≤ u) (h : ℝ) :
    MeasureTheory.Integrable (mellinTentKernel b h u) := by
  exact integrable_mul_segment hb hu (integrable_mellinTent hb h)

/-- The Fourier transform of the kernel also vanishes up to zero
when both h and u are nonnegative. Use support preservation for
a Mellin segment, without evaluating the cubic denominator integral. -/
theorem angularFourier_kernel_zero {b h u : ℝ} (hb : 0 < b) (hh : 0 ≤ h) (hu : 0 ≤ u) (y : ℝ)
    (hy : y ≤ 0) : angularFourier (mellinTentKernel b h u) y = 0 := by
  exact
    angularFourier_segment_zero hb hu (integrable_mellinTent hb h) (angularFourier_tent_zero hb hh)
      hy

/-- Multiplying the kernel by s produces the difference of the two
tent multipliers. This identity transfers the zero of the reflected
transform from the two factors to the product with the derivative. -/
theorem line_mul_tentKernel {b : ℝ} (hb : 0 < b) (h u t : ℝ) :
    linePoint b t * mellinTentKernel b h u t =
      Complex.exp (linePoint b t * u) * mellinTent b h t - mellinTent b h t := by
  rw [mellinTentKernel, mellinSegment, mul_left_comm, mul_div_cancel₀ _ (linePoint_ne hb t)]
  ring

/-- Hence multiplication by the vertical argument still gives
an integrable signal, as a difference of modulated tents. -/
theorem integrable_line_kernel {b : ℝ} (hb : 0 < b) (h u : ℝ) :
    MeasureTheory.Integrable (fun t => linePoint b t * mellinTentKernel b h u t) := by
  simp only [line_mul_tentKernel hb]
  exact (integrable_line_exp (integrable_mellinTent hb h) b u).sub (integrable_mellinTent hb h)

/-- The transform after multiplication by s is the difference of
the shifted tent and the initial tent, both carrying exp(by).
Use translation of the Fourier argument and combine exponentials. -/
theorem angularFourier_line_kernel {b : ℝ} (hb : 0 < b) (h u y : ℝ) :
    angularFourier (fun t => linePoint b t * mellinTentKernel b h u t) y =
      ((Real.exp (b * y) * (logTent h (y - u) - logTent h y) : ℝ) : ℂ) := by
  have hi := integrable_mellinTent hb h
  simp only [line_mul_tentKernel hb]
  rw [angularFourier_sub (integrable_line_exp hi b u) hi, angularFourier_line_exp,
    angularFourier_mellinTent hb, angularFourier_mellinTent hb, ← Complex.ofReal_mul, ←
    Complex.ofReal_sub, ← mul_assoc, ← Real.exp_add, show b * u + b * (y - u) = b * y by ring,
    mul_sub]

/-- The transformed difference is zero for nonpositive arguments.
Both tents vanish there when h and u are nonnegative. -/
theorem angularFourier_line_kernel_zero {b h u : ℝ} (hb : 0 < b) (hh : 0 ≤ h) (hu : 0 ≤ u) (y : ℝ)
    (hy : y ≤ 0) : angularFourier (fun t => linePoint b t * mellinTentKernel b h u t) y = 0 := by
  rw [angularFourier_line_kernel hb, logTent_left hh (sub_nonpos.mpr (hy.trans hu)),
    logTent_left hh hy, sub_zero, mul_zero, Complex.ofReal_zero]

end PseudoPrime.Analysis
