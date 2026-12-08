/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.RationalHorner
public import Mathlib.Algebra.BigOperators.Intervals

/-! # Computable rational polynomials for staircase moments -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Add polynomials in ascending coefficient order, padding the shorter list
with zero coefficients. -/
public def momentPolyAdd : List ℚ → List ℚ → List ℚ
  | [], b => b
  | a, [] => a
  | x :: a, y :: b => (x + y) :: momentPolyAdd a b

/-- Convolve two ascending coefficient lists. Horner evaluation turns this
operation into multiplication. -/
public def momentPolyMul : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | x :: a, b => momentPolyAdd (b.map (x * ·)) (0 :: momentPolyMul a b)

private def momentRatEval : List ℚ → ℚ → ℚ
  | [], _ => 0
  | c :: l, x => c + x * momentRatEval l x

/-- List addition agrees with addition of real values at any argument. -/
public theorem moment_poly_add_eval (a b : List ℚ) (x : ℝ) :
    Analysis.rationalHorner (momentPolyAdd a b) x =
      Analysis.rationalHorner a x + Analysis.rationalHorner b x := by
  induction a generalizing b with
  | nil => simp only [momentPolyAdd, Analysis.rationalHorner, zero_add]
  | cons c a ih =>
    cases b with
    | nil => simp only [momentPolyAdd, Analysis.rationalHorner, add_zero]
    | cons d b =>
      simp only [momentPolyAdd, Analysis.rationalHorner, Rat.cast_add, ih]
      ring

/-- Scaling the coefficients scales the real value of the polynomial. -/
public theorem moment_poly_scale_eval (a : List ℚ) (c : ℚ) (x : ℝ) :
    Analysis.rationalHorner (a.map (c * ·)) x = (c : ℝ) * Analysis.rationalHorner a x := by
  induction a with
  | nil => simp only [List.map_nil, Analysis.rationalHorner, mul_zero]
  | cons d a ih =>
    simp only [List.map_cons, Analysis.rationalHorner, Rat.cast_mul, ih]
    ring

/-- List convolution agrees with multiplication of real values. -/
public theorem moment_poly_mul_eval (a b : List ℚ) (x : ℝ) :
    Analysis.rationalHorner (momentPolyMul a b) x =
      Analysis.rationalHorner a x * Analysis.rationalHorner b x := by
  induction a with
  | nil => simp only [momentPolyMul, Analysis.rationalHorner, zero_mul]
  | cons c a
    ih =>
    simp only [momentPolyMul, moment_poly_add_eval, moment_poly_scale_eval, Analysis.rationalHorner,
      Rat.cast_zero, zero_add, ih]
    ring

private theorem moment_rat_eval_cast (a : List ℚ) (x : ℚ) :
    (momentRatEval a x : ℝ) = Analysis.rationalHorner a x := by
  induction a with
  | nil => simp only [momentRatEval, Analysis.rationalHorner, Rat.cast_zero]
  | cons c a ih =>
    simp only [momentRatEval, Analysis.rationalHorner, Rat.cast_add, Rat.cast_mul, ih]

private theorem moment_eval_split (a : List ℚ) (x : ℝ) (n : ℕ) :
    Analysis.rationalHorner a x =
      Analysis.rationalHorner (a.take n) x + x ^ n * Analysis.rationalHorner (a.drop n) x := by
  induction n generalizing a with
  | zero =>
    simp only [List.take_zero, List.drop_zero, Analysis.rationalHorner, pow_zero, one_mul, zero_add]
  | succ n ih =>
    cases a with
    | nil => simp only [List.take_nil, List.drop_nil, Analysis.rationalHorner, mul_zero, add_zero]
    | cons c a =>
      simp only [List.take_succ_cons, List.drop_succ_cons, Analysis.rationalHorner]
      rw [ih a, pow_succ]
      ring

private theorem moment_tail_upper (a : List ℚ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Analysis.rationalHorner a x ≤ Analysis.rationalHorner (a.map (max 0 ·)) y := by
  induction a with
  | nil => simp only [List.map_nil, Analysis.rationalHorner, le_refl]
  | cons c a ih =>
    simp only [List.map_cons, Analysis.rationalHorner]
    have hnon : 0 ≤ Analysis.rationalHorner (a.map (max 0 ·)) y :=
      Analysis.rationalHorner_nonneg _
        (fun d hd ↦ by
          obtain ⟨r, _, rfl⟩ := List.mem_map.mp hd
          exact le_max_left _ _)
        (hx.trans hxy)
    exact
      add_le_add (Rat.cast_le.mpr (le_max_right _ _))
        ((mul_le_mul_of_nonneg_left ih hx).trans (mul_le_mul_of_nonneg_right hxy hnon))

/-- Retain powers below `n` and replace the rest by a constant upper bound
valid on the interval from zero to the rational right endpoint. -/
public def momentPolyClip (a : List ℚ) (n : ℕ) (right : ℚ) : List ℚ :=
  momentPolyAdd (a.take n) [right ^ n * momentRatEval ((a.drop n).map (max 0 ·)) right]

/-- Clipping bounds the polynomial from above throughout the specified
nonnegative interval, including for signed coefficients. -/
public theorem moment_poly_clip_upper (a : List ℚ) (n : ℕ) {right : ℚ} {x : ℝ} (hx : 0 ≤ x)
    (hr : x ≤ right) :
    Analysis.rationalHorner a x ≤ Analysis.rationalHorner (momentPolyClip a n right) x := by
  rw [moment_eval_split a x n, momentPolyClip, moment_poly_add_eval]
  simp only [Analysis.rationalHorner, Rat.cast_mul, Rat.cast_pow, moment_rat_eval_cast, mul_zero,
    add_zero]
  have hnon : 0 ≤ Analysis.rationalHorner ((a.drop n).map (max 0 ·)) right :=
    Analysis.rationalHorner_nonneg _
      (fun d hd ↦ by
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hd
        exact le_max_left _ _)
      (hx.trans hr)
  exact
    add_le_add le_rfl
      ((mul_le_mul_of_nonneg_left (moment_tail_upper _ hx hr) (pow_nonneg hx n)).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hr n) hnon))

/-- If `n` covers the coefficient list, the real value is its sum of
monomials, padding missing coefficients with zeros. -/
public theorem moment_poly_eval_sum (a : List ℚ) (x : ℝ) (n : ℕ) (hn : a.length ≤ n) :
    Analysis.rationalHorner a x = ∑ j ∈ Finset.range n, (a.getD j 0 : ℝ) * x ^ j := by
  induction n generalizing a with
  | zero =>
    have ha := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hn)
    rw [ha, Analysis.rationalHorner, Finset.range_zero, Finset.sum_empty]
  | succ n ih =>
    cases a with
    | nil =>
      simp only [Analysis.rationalHorner, List.getD_nil, Rat.cast_zero, zero_mul,
        Finset.sum_const_zero]
    | cons c a =>
      rw [Analysis.rationalHorner, Finset.sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one, pow_succ]
      rw [ih a (Nat.le_of_succ_le_succ hn), Finset.mul_sum, add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      ring

/-- For a positive retained length, clipping uses at most that many
coefficients. -/
public theorem moment_poly_clip_length (a : List ℚ) {n : ℕ} (hn : 0 < n) (right : ℚ) :
    (momentPolyClip a n right).length ≤ n := by
  have hempty (b : List ℚ) : momentPolyAdd b [] = b := by cases b <;> rfl
  cases n with
  | zero => exact (Nat.not_lt_zero _ hn).elim
  | succ n =>
    cases a with
    | nil =>
      simp only [momentPolyClip, List.take_nil, momentPolyAdd, List.length_cons, List.length_nil,
        Nat.zero_add];
      exact Nat.succ_le_succ (Nat.zero_le _)
    | cons c
      a =>
      simp only [momentPolyClip, List.take_succ_cons, momentPolyAdd, List.length_cons, hempty]
      exact Nat.succ_le_succ (List.length_take_le _ _)

end PseudoPrime.PrimeTestBounds.MillerRabin
