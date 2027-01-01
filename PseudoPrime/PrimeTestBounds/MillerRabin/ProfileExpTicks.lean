/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Fixed-point exponentials for the signed Euler profiles

Use signed Euclidean division in Horner's rule, then round each square on
the same grid. The proof tracks the error for both signs of the argument.
Only the last division produces a rational number.
-/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Starting at index `k`, take `n` Horner steps for the input `a / b`.
The constant term is one, encoded as `s`. Each step discards less than
one grid unit, even when the scaled product is negative. -/
@[expose]
public def profileExpHorner (s : ℕ) (a : ℤ) (b : ℕ) : ℕ → ℕ → ℤ
  | 0, _ => s
  | n + 1, k => s + a * profileExpHorner s a b n (k + 1) / ((b * (k + 1) : ℕ) : ℤ)

/-- Square a grid value and return to the original denominator. -/
@[expose]
public def profileExpSquare (s : ℕ) (v : ℤ) : ℤ :=
  v * v / (s : ℤ)

/-- Interpret a signed count of grid units at the positive scale `s`. -/
private noncomputable def tickValue (s : ℕ) (v : ℤ) : ℝ :=
  (v : ℝ) / s

/-- Integer division changes the scaled quotient by at most one grid unit.
Use the rational floor to keep the estimate valid for a negative numerator. -/
private theorem tick_div_error (s : ℕ) (a : ℤ) (b : ℕ) :
    |(a : ℝ) / b / s - tickValue s (a / (b : ℤ))| ≤ 1 / s := by
  have hl := Int.floor_le ((a : ℚ) / b)
  have hu := Int.lt_floor_add_one ((a : ℚ) / b)
  rw [Rat.floor_intCast_div_natCast] at hl hu
  have hl' := (Rat.cast_le (K := ℝ)).mpr hl
  have hu' := (Rat.cast_lt (K := ℝ)).mpr hu
  simp only [Rat.cast_intCast, Rat.cast_div, Rat.cast_natCast, Rat.cast_add,
    Rat.cast_one] at hl' hu'
  rw [tickValue, ← sub_div, abs_div, Nat.abs_cast, abs_of_nonneg (sub_nonneg.mpr hl')]
  exact div_le_div_of_nonneg_right (by linarith only [hu']) (Nat.cast_nonneg _)

/-- A single Horner step is the affine real step up to one grid unit. -/
private theorem tick_step_error {s : ℕ} (hs : 0 < s) (a : ℤ) (b k : ℕ) (v : ℤ) :
    |1 + (a : ℝ) / b / ((k + 1 : ℕ) : ℝ) * tickValue s v -
          tickValue s (s + a * v / ((b * (k + 1) : ℕ) : ℤ))| ≤
      1 / s := by
  have h := tick_div_error s (a * v) (b * (k + 1))
  rw [Int.cast_mul, Nat.cast_mul] at h
  rw [tickValue, tickValue, Int.cast_add, Int.cast_natCast, add_div,
    div_self (Nat.cast_ne_zero.mpr hs.ne'), add_sub_add_left_eq_sub]
  unfold tickValue at h
  convert h using 2
  ring

/-- The unrounded tail beginning at index `k` has constant term one. -/
private noncomputable def profileTail (x : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | n + 1, k => 1 + x / ((k + 1 : ℕ) : ℝ) * profileTail x n (k + 1)

/-- At index zero the Horner recurrence gives the initial Taylor sum.
Carry the initial term through the induction so no division by `x` occurs. -/
private theorem profile_tail_sum (x : ℝ) (n k : ℕ) :
    x ^ k / k.factorial * profileTail x n k =
      ∑ i ∈ Finset.range (n + 1), x ^ (k + i) / (k + i).factorial := by
  induction n generalizing k with
  | zero =>
    simp only [profileTail, mul_one, zero_add, Finset.range_one, Finset.sum_singleton, Nat.add_zero]
  | succ n
    ih =>
    have ht : x ^ k / k.factorial * (x / ((k + 1 : ℕ) : ℝ)) = x ^ (k + 1) / (k + 1).factorial := by
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
      ring
    rw [profileTail, mul_add, mul_one, ← mul_assoc, ht, ih, Finset.sum_range_succ' _ (n + 1)]
    simp only [Nat.add_zero, Nat.add_succ, Nat.succ_add]
    rw [add_comm]

/-- If `r * A + 1 ≤ A`, an absolute error of `A` ticks is preserved at
every stage with argument bounded by `r`. This controls both signs at once. -/
private theorem profile_horner_error {s : ℕ} (hs : 0 < s) (a : ℤ) (b n k : ℕ) {r A : ℝ}
    (hx : |(a : ℝ) / b| ≤ r) (hA : 0 ≤ A) (hr : r * A + 1 ≤ A) :
    |profileTail (a / (b : ℝ)) n k - tickValue s (profileExpHorner s a b n k)| ≤ A / s := by
  induction n generalizing k with
  | zero =>
    rw [profileTail, profileExpHorner, tickValue, Int.cast_natCast,
      div_self (Nat.cast_ne_zero.mpr hs.ne'), sub_self, abs_zero]
    exact div_nonneg hA (Nat.cast_nonneg _)
  | succ n
    ih =>
    have hb : |(a : ℝ) / b / ((k + 1 : ℕ) : ℝ)| ≤ r := by
      rw [abs_div, Nat.abs_cast]
      exact (div_le_self (abs_nonneg _) (Nat.one_le_cast.mpr (Nat.succ_pos k))).trans hx
    rw [profileTail, profileExpHorner]
    have hh := tick_step_error hs a b k (profileExpHorner s a b n (k + 1))
    refine (abs_sub_le _ _ _).trans (le_trans (b := r * (A / s) + 1 / s) (add_le_add ?_ hh) ?_)
    · rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul]
      exact mul_le_mul hb (ih (k + 1)) (abs_nonneg _) ((abs_nonneg _).trans hx)
    · rw [← mul_div_assoc, ← add_div]
      exact div_le_div_of_nonneg_right hr (Nat.cast_nonneg _)

/-- The first omitted term at radius `r ≤ 11/16` bounds half of the
Taylor remainder majorant. Compare with the complex series on real inputs. -/
private theorem profile_tail_error (n : ℕ) {x r : ℝ} (hx : |x| ≤ r) (hr : r ≤ 11 / 16) :
    |Real.exp x - profileTail x n 0| ≤ r ^ (n + 1) / (n + 1).factorial * 2 := by
  have ht := profile_tail_sum x n 0
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, Nat.zero_add] at ht
  have hc :
    (profileTail x n 0 : ℂ) = ∑ j ∈ Finset.range (n + 1), (x : ℂ) ^ j / (j.factorial : ℂ) := by
    simp only [ht, Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_natCast]
  have h :=
    Complex.exp_bound' (x := (x : ℂ)) (n := n + 1)
      (by
        rw [Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos _)),
          Nat.cast_succ, Nat.cast_succ]
        linarith only [hx, hr, Nat.cast_nonneg (α := ℝ) n])
  rw [← hc, ← Complex.ofReal_exp, ← Complex.ofReal_sub] at h
  simp only [Complex.norm_real, Real.norm_eq_abs] at h
  exact
    h.trans
      (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx _) (Nat.cast_nonneg _))
        (by norm_num only))

/-- `ProfileAccuracy s v x B E` records an upper bound `B` on the exact
exponential and an absolute error allowance of `E` ticks in `v`. Both
quantities propagate through the remaining rounded squares. -/
private def ProfileAccuracy (s : ℕ) (v : ℤ) (x B E : ℝ) : Prop :=
  Real.exp x ≤ B ∧ |Real.exp x - tickValue s v| ≤ E / s

/-- At the reduced rational input, add the Horner and truncation errors.
The first exact exponential is at most two in both applications. -/
private theorem profile_seed_bound {s d : ℕ} (hs : 0 < s) (x : ℚ) (n : ℕ) {r A T : ℝ}
    (hx : |(x : ℝ) / d| ≤ r) (hr : r ≤ 11 / 16) (ha : 0 ≤ A) (hstep : r * A + 1 ≤ A)
    (htail : r ^ (n + 1) / (n + 1).factorial * 2 ≤ T / s) :
    ProfileAccuracy s (profileExpHorner s x.num (d * x.den) n 0) ((x : ℝ) / d) 2 (A + T) := by
  have hx' : (x.num : ℝ) / ((d * x.den : ℕ) : ℝ) = (x : ℝ) / d := by
    have h := congrArg (fun t : ℚ ↦ (t : ℝ)) (Rat.num_div_den x)
    simp only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] at h
    rw [Nat.cast_mul, ← h]
    ring
  have hh :=
    profile_horner_error hs x.num (d * x.den) n 0 (r := r)
      (by
        rw [hx']; exact hx)
      ha hstep
  rw [hx'] at hh
  constructor
  · apply (Real.le_log_iff_exp_le (by norm_num only : (0 : ℝ) < 2)).mp
    exact (le_abs_self _).trans (hx.trans (hr.trans (by linarith only [Real.log_two_gt_d9])))
  · rw [add_comm A, add_div]
    exact (abs_sub_le _ _ _).trans (add_le_add ((profile_tail_error n hx hr).trans htail) hh)

/-- Rescaling after one square loses at most one tick. -/
private theorem tick_square_error (s : ℕ) (v : ℤ) :
    |tickValue s v ^ 2 - tickValue s (profileExpSquare s v)| ≤ 1 / s := by
  have h := tick_div_error s (v * v) s
  rw [Int.cast_mul] at h
  unfold profileExpSquare tickValue
  unfold tickValue at h
  convert h using 2
  ring

/-- If the current error is at most one in real units, the sum of the
exact and approximate values has magnitude at most `2 * B + 1`. This
bounds the difference of squares before the final rounding step. -/
private theorem ProfileAccuracy.square {s : ℕ} {v : ℤ} {x B E : ℝ} (h : ProfileAccuracy s v x B E)
    (hE : E / s ≤ 1) :
    ProfileAccuracy s (profileExpSquare s v) (x + x) (B ^ 2) ((2 * B + 1) * E + 1) := by
  have hp := (Real.exp_pos x).le
  have hx : |Real.exp x| ≤ B := by
    rw [abs_of_nonneg hp]
    exact h.1
  have hy : |tickValue s v| ≤ B + 1 := by
    have ht := (le_abs_self (Real.exp x - tickValue s v)).trans (h.2.trans hE)
    have hu := (neg_le_abs (Real.exp x - tickValue s v)).trans (h.2.trans hE)
    exact abs_le.mpr ⟨by linarith only [hp, h.1, ht], by linarith only [h.1, hu]⟩
  have hsum : |Real.exp x + tickValue s v| ≤ 2 * B + 1 :=
    (abs_add_le _ _).trans ((add_le_add hx hy).trans (by linarith only))
  unfold ProfileAccuracy
  rw [Real.exp_add, ← sq, add_div, mul_div_assoc]
  refine
    ⟨pow_le_pow_left₀ hp h.1 _, (abs_sub_le _ _ _).trans (add_le_add ?_ (tick_square_error s v))⟩
  rw [sq_sub_sq, abs_mul]
  exact mul_le_mul hsum h.2 (abs_nonneg _) ((abs_nonneg _).trans hsum)

/-- At radius eleven, divide by sixteen and use 21 Taylor terms. Four
squarings at the same 75-bit fractional precision give the rational
approximation used by the three Euler coefficient tables and conductors. -/
@[expose]
public def profileExpTick (x : ℚ) : ℚ :=
  let s : ℕ := 2 ^ 75
  let v := profileExpHorner s x.num (16 * x.den) 20 0
  (profileExpSquare s (profileExpSquare s (profileExpSquare s (profileExpSquare s v))) : ℚ) / s

/-- The 21-term seed has at most four ticks of total error. Propagating
these ticks through four rounded squares proves the error bound needed at
every signed profile argument of magnitude at most eleven. -/
public theorem profile_exp_tick_error (x : ℚ) (hx : |(x : ℝ)| ≤ 11) :
    |Real.exp (x : ℝ) - (profileExpTick x : ℝ)| ≤ 1 / 10 ^ 16 := by
  have h₀ :=
    profile_seed_bound (s := 2 ^ 75) (d := 16) (by decide) x 20 (r := 11 / 16) (A := 10 / 3) (T :=
      2 / 3)
      (by
        rw [abs_div, Nat.abs_cast]
        norm_num only
        linarith only [hx])
      le_rfl (by norm_num only) (by norm_num only) (by norm_num only [Nat.factorial])
  have h₁ := h₀.square (by norm_num only)
  have h₂ := h₁.square (by norm_num only)
  have h₃ := h₂.square (by norm_num only)
  have h₄ := h₃.square (by norm_num only)
  have h := h₄.2
  have hq : ∀ t : ℝ, t / (16 : ℕ) + t / (16 : ℕ) = t / 8 := by
    intro t
    norm_num only
    ring
  rw [hq, show (x : ℝ) / 8 + x / 8 = x / 4 by ring, show (x : ℝ) / 4 + x / 4 = x / 2 by ring,
    add_halves] at h
  simp only [profileExpTick, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
  exact h.trans (by norm_num only)

/-- Half-shifts require only 51 fractional bits. Divide by eight, use
14 terms, and return the result of three rounded squares. -/
@[expose]
public def halfExpTick (x : ℚ) : ℚ :=
  let s : ℕ := 2 ^ 51
  let v := profileExpHorner s x.num (8 * x.den) 13 0
  (profileExpSquare s (profileExpSquare s (profileExpSquare s v)) : ℚ) / s

/-- For the half-shifts, the seed loses at most two and a half ticks.
After three squarings the error is below two trillionths. -/
public theorem half_exp_tick_error (x : ℚ) (hx : |(x : ℝ)| ≤ 10 / 3) :
    |Real.exp (x : ℝ) - (halfExpTick x : ℝ)| ≤ 2 / 10 ^ 12 := by
  have h₀ :=
    profile_seed_bound (s := 2 ^ 51) (d := 8) (by decide) x 13 (r := 5 / 12) (A := 2) (T := 1 / 2)
      (by
        rw [abs_div, Nat.abs_cast]
        norm_num only
        linarith only [hx])
      (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only [Nat.factorial])
  have h₁ := h₀.square (by norm_num only)
  have h₂ := h₁.square (by norm_num only)
  have h₃ := h₂.square (by norm_num only)
  have h := h₃.2
  have hq : ∀ t : ℝ, t / (8 : ℕ) + t / (8 : ℕ) = t / 4 := by
    intro t
    norm_num only
    ring
  rw [hq, show (x : ℝ) / 4 + x / 4 = x / 2 by ring, add_halves] at h
  simp only [halfExpTick, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
  exact h.trans (by norm_num only)

end PseudoPrime.PrimeTestBounds.MillerRabin
