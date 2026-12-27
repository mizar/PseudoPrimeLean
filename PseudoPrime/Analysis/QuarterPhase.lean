/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Compat.Exponential
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap

/-! # Exact quarter-turn decomposition of a complex phase -/

public section

namespace PseudoPrime.Analysis

/-- Integer powers of the imaginary unit depend only on the exponent modulo four, including for
negative exponents. Applying the periodicity theorem to the unit represented by `I` proves the
identity. This lets the phase checker select one of four exact coordinate rotations. -/
theorem I_zpow_mod_four (k : ℤ) : Complex.I ^ k = Complex.I ^ (k % 4) := by
  let u : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
  have hu : u ^ 4 = 1 := by
    apply Units.ext
    simpa only [Units.val_pow_eq_pow_val, Units.val_one, u, Units.val_mk0] using Complex.I_pow_four
  have h := zpow_eq_zpow_emod' k hu
  have hv := congrArg (fun v : ℂˣ ↦ (v : ℂ)) h
  simpa only [Units.val_zpow_eq_zpow_val, u, Units.val_mk0, Nat.cast_ofNat] using hv

/-- Splitting a real phase into a remainder and an integer multiple of `π / 2` factors its
complex exponential into the remainder phase and an integer power of `I`. The integer may be
negative. The proof uses the exact value of the quarter-turn exponential, so interval bounds on
the remainder can be transported without replacing the true value of `π` by an approximation. -/
theorem exp_quarter_turn (r : ℝ) (k : ℤ) :
    Complex.exp (((r + k * (Real.pi / 2) : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((r : ℂ) * Complex.I) * Complex.I ^ k := by
  have h :
    (((r + k * (Real.pi / 2) : ℝ) : ℂ) * Complex.I) =
      (r : ℂ) * Complex.I + (k : ℂ) * ((Real.pi : ℂ) / 2 * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_intCast_mul, Complex.exp_pi_div_two_mul_I]

end PseudoPrime.Analysis
