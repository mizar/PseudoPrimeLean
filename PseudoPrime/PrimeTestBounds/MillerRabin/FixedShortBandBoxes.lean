/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandChoice
import all PseudoPrime.PrimeTestBounds.MillerRabin.StaircaseCorrelation

/-! # Pairing reflected staircase cells in the low spectrum -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private noncomputable def bandWave (c t x : ℝ) : ℂ :=
  Complex.exp ((-(x * t) : ℝ) * Complex.I) * (c : ℂ)

private theorem wave_pair (c t x : ℝ) :
    bandWave c t (8 - x) + bandWave c t (8 + x) =
      Complex.exp ((-(8 * t) : ℝ) * Complex.I) * (↑(2 * c * Real.cos (x * t)) : ℂ) := by
  unfold bandWave
  rw [show -((8 - x) * t) = -(8 * t) + x * t by ring,
    show -((8 + x) * t) = -(8 * t) + -(x * t) by ring, Complex.ofReal_add, Complex.ofReal_add,
    add_mul, add_mul, Complex.exp_add, Complex.exp_add, Complex.ofReal_neg (x * t),
    Complex.exp_mul_I (↑(x * t) : ℂ), Complex.exp_mul_I (-(↑(x * t) : ℂ)), Complex.cos_neg,
    Complex.sin_neg, Complex.ofReal_mul (2 * c), Complex.ofReal_mul 2 c, Complex.ofReal_ofNat,
    Complex.ofReal_cos]
  ring

private theorem wave_continuous (c t : ℝ) : Continuous (bandWave c t) := by
  exact
    (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_id.mul_const t).neg).mul_const _)).mul_const
      _

/-- Two equal cells at opposite distances from 8 contribute one
real cosine integral after removing a common phase of norm one. -/
theorem band_box_pair (c t l : ℝ) :
    splineAngularFourier (splineBox (1 / 100) (8 - (l + 1 / 100)) c) t +
        splineAngularFourier (splineBox (1 / 100) (8 + l) c) t =
      Complex.exp ((-(8 * t) : ℝ) * Complex.I) *
        (↑(2 * c * ∫ x in l..l + 1 / 100, Real.cos (x * t)) : ℂ) := by
  rw [spline_box_fourier_eq (by norm_num only : (0 : ℝ) ≤ 1 / 100),
    spline_box_fourier_eq (by norm_num only : (0 : ℝ) ≤ 1 / 100),
    show 8 - (l + 1 / 100) + 1 / 100 = 8 - l by ring, add_assoc (8 : ℝ) l (1 / 100)]
  change
    (∫ x in 8 - (l + 1 / 100)..8 - l, bandWave c t x) +
        (∫ x in 8 + l..8 + (l + 1 / 100), bandWave c t x) =
      _
  have h := wave_continuous c t
  rw [← intervalIntegral.integral_comp_sub_left (bandWave c t) 8, ←
    intervalIntegral.integral_comp_add_left (bandWave c t) 8, ←
    intervalIntegral.integral_add (f := fun x ↦ bandWave c t (8 - x)) (g := fun x ↦
      bandWave c t (8 + x))
      ((h.comp ((continuous_const (y := (8 : ℝ))).sub continuous_id)).intervalIntegrable _ _)
      ((h.comp ((continuous_const (y := (8 : ℝ))).add continuous_id)).intervalIntegrable _ _),
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_ofReal, ←
    intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun x _ ↦ wave_pair c t x

end PseudoPrime.PrimeTestBounds.MillerRabin
