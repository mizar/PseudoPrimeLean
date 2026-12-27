/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.Complex.Exponential

/-! # Exponentials of integer multiples

The compatibility modules in this directory use the upstream type namespaces. This keeps
the names and argument order shared by the real and complex estimates on newer mathlib
releases. In mathlib 4.35 the exponential lemmas put the argument before the multiplier.
-/

public section

/-- Pull a natural multiplier out of the real exponential. Keeping the multiplier first
allows the numerical bounds to specialize it before the real argument is known. -/
theorem Real.exp_natCast_mul (n : ℕ) (x : ℝ) : Real.exp (n * x) = Real.exp x ^ n := by
  exact Real.exp_nat_mul x n

/-- The real exponential of a right multiple by a natural number is a power.
Commute the factors to use the left-multiple identity in the endpoint estimates. -/
theorem Real.exp_mul_natCast (x : ℝ) (n : ℕ) : Real.exp (x * n) = Real.exp x ^ n := by
  rw [mul_comm, Real.exp_nat_mul]

/-- For a natural multiplier, rewrite the complex exponential as a power.
Use the multiplier-first form for the rational-phase identities. -/
theorem Complex.exp_natCast_mul (n : ℕ) (x : ℂ) : Complex.exp (n * x) = Complex.exp x ^ n := by
  exact Complex.exp_nat_mul x n

/-- For an integer multiplier, rewrite the complex exponential as an integer power.
This form also covers negative multiples in the quarter-period identities. -/
theorem Complex.exp_intCast_mul (n : ℤ) (x : ℂ) : Complex.exp (n * x) = Complex.exp x ^ n := by
  exact Complex.exp_int_mul x n
