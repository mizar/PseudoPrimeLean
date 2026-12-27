/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianHighMassPolynomial
import all PseudoPrime.PrimeTestBounds.MillerRabin.GaussianHighMassPolynomial
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Rational continuation and pole value of the high Gaussian absolute mass -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Algebraic evaluation of the two polynomial parts over a commutative ring. -/
private theorem power_parts_algebra {R : Type*} [CommRing R] (f : ℚ →+* R) (a : ℚ) (z : R) (k : ℕ) :
    let u := f a ^ 2 - z ^ 2
    let (A, B) := powerParts a k
    A.eval₂ f u + z * B.eval₂ f u = (z + f a) ^ k := by
  induction k with
  | zero =>
    simp only [powerParts, Polynomial.eval₂_one, Polynomial.eval₂_zero, mul_zero, add_zero,
      pow_zero]
  | succ k ih =>
    rcases h : powerParts a k with ⟨A, B⟩
    rw [h] at ih
    rw [powerParts, h]
    dsimp only at ih ⊢
    rw [pow_succ (z + f a) k, ← ih]
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_C,
      Polynomial.eval₂_X, Polynomial.eval₂_pow, map_pow]
    ring

/-- The polynomial evaluation splits into the part even in `z` and `z` times an even part. -/
private theorem polynomial_parts_algebra {R : Type*} [CommRing R] (f : ℚ →+* R) (a : ℚ)
    (P : Polynomial ℚ) (z : R) :
    let u := f a ^ 2 - z ^ 2
    let A := (polynomialParts a P).1
    let B := (polynomialParts a P).2
    A.eval₂ f u + z * B.eval₂ f u = P.eval₂ f (z + f a) := by
  dsimp only [polynomialParts]
  rw [Polynomial.eval₂_eq_sum_range (p := P)]
  simp only [Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [← mul_left_comm (f (P.coeff k)), ← mul_add]
  congr 1
  exact power_parts_algebra f a z k

/-- At `u = a² - z²`, the rational squared-norm polynomial extends as the
product of the original evaluations at the reflected points `a + z` and `a - z`. -/
public theorem norm_sq_polynomial_reflect {R : Type*} [CommRing R] (f : ℚ →+* R) (a : ℚ)
    (P : Polynomial ℚ) (z : R) :
    (normSqPolynomial a P).eval₂ f (f a ^ 2 - z ^ 2) =
      P.eval₂ f (z + f a) * P.eval₂ f (-z + f a) := by
  have hpos := polynomial_parts_algebra f a P z
  have hneg := polynomial_parts_algebra f a P (-z)
  dsimp only at hpos hneg
  simp only [neg_sq] at hneg
  rw [← hpos, ← hneg]
  simp only [normSqPolynomial, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
    Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, map_pow]
  ring

end PseudoPrime.PrimeTestBounds.MillerRabin
