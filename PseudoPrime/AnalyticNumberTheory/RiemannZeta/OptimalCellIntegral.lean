/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalDensity
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Unit-cell integrals for the shifted histogram -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- A second primitive gives the integral of f(t-u-v) over a unit square.
Integrate in v and then in u. No differentiability at the knots is required. -/
theorem unit_square_sub {f F G : ℝ → ℝ} (t : ℝ) (h₁ : ∀ a b, (∫ x in a..b, f x) = F b - F a)
    (h₂ : ∀ a b, (∫ x in a..b, F x) = G b - G a) (hc : Continuous F) :
    (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, f (t - u - v)) = G t - 2 * G (t - 1) + G (t - 2) := by
  have h (z : ℝ) : (∫ u in (0 : ℝ)..1, F (z - u)) = G z - G (z - 1) := by
    rw [intervalIntegral.integral_comp_sub_left F, h₂, sub_zero]
  have hi (z : ℝ) : IntervalIntegrable (fun u ↦ F (z - u)) MeasureTheory.volume 0 1 :=
    (hc.comp
          (continuous_const.sub continuous_id' : Continuous fun u : ℝ ↦ z - u)).intervalIntegrable
      (0 : ℝ) 1 (μ := MeasureTheory.volume)
  simp only [intervalIntegral.integral_comp_sub_left f, h₁, sub_zero,
    show ∀ u : ℝ, t - u - 1 = t - 1 - u from fun u ↦ sub_right_comm t u 1]
  rw [intervalIntegral.integral_sub (hi t) (hi (t - 1)), h, h, show t - 1 - 1 = t - 2 by ring]
  ring

/-- Truncate a power to the open positive half-line. At exponent zero
the value at the knot is zero, as required for a strict inequality. -/
private noncomputable def posPower (n : ℕ) : ℝ → ℝ :=
  (Set.Ioi (0 : ℝ)).indicator (fun x ↦ x ^ n)

/-- Every truncated power is integrable on compact intervals by restriction
of the continuous polynomial to the measurable positive half-line. -/
private theorem pos_power_integrable (n : ℕ) (a b : ℝ) :
    IntervalIntegrable (posPower n) MeasureTheory.volume a b := by
  exact
    intervalIntegrable_iff.mpr
      ((intervalIntegrable_iff.mp ((continuous_id'.pow n).intervalIntegrable a b)).indicator
        measurableSet_Ioi)

/-- Integrating from zero yields the next positive-part power.
On a positive interval the open left endpoint removes the knot. -/
private theorem pos_power_zero (n : ℕ) (b : ℝ) :
    (∫ x in (0 : ℝ)..b, posPower n x) = max b 0 ^ (n + 1) / (n + 1 : ℝ) := by
  rcases le_total 0 b with hb | hb
  · have h : (∫ x in (0 : ℝ)..b, posPower n x) = ∫ x in (0 : ℝ)..b, x ^ n := by
      rw [intervalIntegral.integral_of_le hb, intervalIntegral.integral_of_le hb]
      exact
        MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun _ hx ↦
          Set.indicator_of_mem (Set.mem_Ioi.mpr hx.1) _
    rw [h, integral_pow, max_eq_left hb, zero_pow (Nat.succ_ne_zero n), sub_zero]
  · have he : Set.EqOn (posPower n) (fun _ ↦ (0 : ℝ)) (Set.uIcc 0 b) := by
      rw [Set.uIcc_of_ge hb]
      exact fun x hx ↦ Set.indicator_of_notMem (not_lt.mpr hx.2 : x ∉ Set.Ioi 0) _
    rw [intervalIntegral.integral_congr he, intervalIntegral.integral_zero, max_eq_right hb,
      zero_pow (Nat.succ_ne_zero n), zero_div]

/-- The positive-part primitive works across zero and with either
orientation, by additivity of the interval integral. -/
private theorem pos_power_integral (n : ℕ) (a b : ℝ) :
    (∫ x in a..b, posPower n x) =
      max b 0 ^ (n + 1) / (n + 1 : ℝ) - max a 0 ^ (n + 1) / (n + 1 : ℝ) := by
  have h :=
    intervalIntegral.integral_add_adjacent_intervals (pos_power_integrable n 0 a)
      (pos_power_integrable n a b)
  rw [pos_power_zero, pos_power_zero] at h
  exact eq_sub_of_add_eq' h

/-- For positive exponents the truncation equals the ordinary power
of the positive part even at the knot. -/
private theorem pos_power_succ (n : ℕ) (x : ℝ) : posPower (n + 1) x = max x 0 ^ (n + 1) := by
  rcases lt_or_ge 0 x with h | h
  · rw [posPower, Set.indicator_of_mem (Set.mem_Ioi.mpr h), max_eq_left h.le]
  · rw [posPower, Set.indicator_of_notMem (not_lt.mpr h : x ∉ Set.Ioi 0), max_eq_right h,
      zero_pow (Nat.succ_ne_zero n)]

/-- For exponent n the second primitive of the truncated power has
degree n+2. This single identity gives both the area and the first moment. -/
private theorem square_power (n : ℕ) (t : ℝ) :
    (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, posPower n (t - u - v)) =
      (max t 0 ^ (n + 2) - 2 * max (t - 1) 0 ^ (n + 2) + max (t - 2) 0 ^ (n + 2)) /
        ((n + 2 : ℝ) * (n + 1)) := by
  let F := fun x : ℝ ↦ max x 0 ^ (n + 1) / (n + 1 : ℝ)
  let G := fun x : ℝ ↦ max x 0 ^ (n + 2) / (n + 2 : ℝ) / (n + 1 : ℝ)
  have hg (a b : ℝ) : (∫ x in a..b, F x) = G b - G a := by
    simp only [F, G, intervalIntegral.integral_div, ← pos_power_succ n, pos_power_integral,
      Nat.cast_add, Nat.cast_one, sub_div, show (n : ℝ) + 1 + 1 = n + 2 by ring]
  have hc : Continuous F := ((continuous_id'.max continuous_const).pow _).div_const _
  rw [unit_square_sub t (pos_power_integral n) hg hc]
  simp only [G, div_div]
  ring

/-- Distance of the lower corner to the cutting line, in bin widths.
The index s is the sum of the two bin numbers. -/
@[expose]
noncomputable def binOffset (s : ℕ) : ℝ :=
  48 * 0.624783 - s

/-- At each corner natural subtraction clips the signed distance at
zero. The integer numerator is measured in millionths of a bin. -/
private theorem corner_gap_eq (s : ℕ) : max (binOffset s) 0 = (cornerGap s : ℝ) / 10 ^ 6 := by
  unfold cornerGap binOffset
  rcases le_total (s * 1000000) (48 * 624783) with h | h
  · rw [Nat.cast_sub h, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_ofNat]
    have he := (Nat.cast_le (α := ℝ)).mpr h
    norm_num only [Nat.cast_mul, Nat.cast_ofNat] at he
    rw [max_eq_left (by linarith only [he])]
    ring
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_div]
    have he := (Nat.cast_le (α := ℝ)).mpr h
    norm_num only [Nat.cast_mul, Nat.cast_ofNat] at he
    exact max_eq_right (by linarith only [he])

/-- At a bin offset the square integral is exactly the integer corner
difference divided by its scale and the two integration factors. -/
private theorem corner_integral (n s : ℕ) :
    (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, posPower n (binOffset s - u - v)) =
      (cornerDiff (n + 2) s : ℝ) / (10 ^ 6) ^ (n + 2) / ((n + 2 : ℝ) * (n + 1)) := by
  have h₁ : binOffset s - 1 = binOffset (s + 1) := by
    rw [binOffset, binOffset, Nat.cast_add, Nat.cast_one, sub_add_eq_sub_sub]
  have h₂ : binOffset s - 2 = binOffset (s + 2) := by
    rw [binOffset, binOffset, Nat.cast_add, Nat.cast_ofNat, sub_add_eq_sub_sub]
  rw [square_power, h₁, h₂]
  simp only [corner_gap_eq, cornerDiff, div_pow, Int.cast_add, Int.cast_sub, Int.cast_pow,
    Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, add_div, sub_div, mul_div_assoc]

/-- Displacement for a pair of bins with sum s and local coordinates u,v
in the unit square. It equals the sum of the two draws minus 0.624783. -/
@[expose]
noncomputable def binShift (s : ℕ) (u v : ℝ) : ℝ :=
  -(binOffset s - u - v) / 48

/-- Uniform average of a function of the displacement in one bin pair.
The bin width is absorbed in the coordinates, so no Jacobian is needed. -/
@[expose]
noncomputable def cellAverage (f : ℝ → ℝ) (s : ℕ) : ℝ :=
  ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, f (binShift s u v)

/-- Indicator for a displacement on the negative side of the center. -/
@[expose]
noncomputable def negSide (r : ℝ) : ℝ :=
  if r < 0 then 1 else 0

/-- In bin coordinates the negative side is the open positive half-line
for the distance to the cutting line. -/
private theorem neg_side_shift (s : ℕ) (u v : ℝ) :
    negSide (binShift s u v) = posPower 0 (binOffset s - u - v) := by
  have h : binShift s u v < 0 ↔ 0 < binOffset s - u - v := by
    rw [binShift, div_lt_iff₀ (by norm_num only : (0 : ℝ) < 48), zero_mul, neg_lt_zero]
  simp only [negSide, h, posPower, Set.indicator, Set.mem_Ioi, pow_zero]

/-- The area cut off in a unit square is exactly the scaled square
difference, including the case where the line misses the square. -/
theorem cell_area (s : ℕ) : cellAverage negSide s = (cornerDiff 2 s : ℝ) / (2 * 10 ^ 12) := by
  simp only [cellAverage, neg_side_shift, corner_integral]
  norm_num only [Nat.cast_zero]
  ring

/-- The first negative moment in the same square is the cubic corner
difference with a further factor of 48 for the physical bin width. -/
theorem cell_negative (s : ℕ) :
    cellAverage (fun r ↦ max (-r) 0) s = (cornerDiff 3 s : ℝ) / (6 * 48 * 10 ^ 18) := by
  have h (u v : ℝ) : max (-binShift s u v) 0 = posPower 1 (binOffset s - u - v) / 48 := by
    rw [binShift, ← neg_div, neg_neg, pos_power_succ 0, pow_one, ←
      max_div_div_right (by norm_num only : (0 : ℝ) ≤ 48), zero_div]
  simp only [cellAverage, h, intervalIntegral.integral_div, corner_integral]
  norm_num only [Nat.cast_one]
  ring

/-- The identity averages to the displacement at the midpoint of a bin
pair. Each of the two local coordinates contributes one half. -/
theorem cell_identity (s : ℕ) : cellAverage (fun r ↦ r) s = ((s : ℝ) + 1) / 48 - 0.624783 := by
  have h (z : ℝ) : (∫ x in (0 : ℝ)..1, z - x) = z - 1 / 2 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
        (continuous_id'.intervalIntegrable _ _),
      integral_id, intervalIntegral.integral_const, smul_eq_mul]
    ring
  simp only [cellAverage, binShift, intervalIntegral.integral_div, intervalIntegral.integral_neg, h]
  have he (x : ℝ) : binOffset s - x - 1 / 2 = binOffset s - 1 / 2 - x := sub_right_comm _ _ _
  simp only [he, h]
  rw [binOffset]
  ring

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
