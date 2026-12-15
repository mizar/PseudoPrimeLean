/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SplineConvolution
public import PseudoPrime.PrimeTestBounds.MillerRabin.SplineHatConvolution
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Square integral of the refined Miller–Rabin test spline -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The grid vertex of the linear test function, with spacing `1/10240`. -/
private noncomputable def refinedKnot (i : ℕ) : ℝ :=
  (i : ℝ) / 10240 - 13 / 4

/-- The refined, unshifted linear test function. Its hats interpolate
the certified height numerators divided by `10^15`. -/
noncomputable def refinedSplineLinear (u : ℝ) : ℝ :=
  (∑ i ∈ Finset.range 289281,
      (refinedSplineSample i : ℝ) * splineGridHat (10240 * (u + 13 / 4) - i)) /
    10 ^ 15

/-- Convolving the refined linear test function with itself replaces
each pair of hats by a cubic at the sum of its centers. The denominator
accounts for the grid spacing and the two height scales. -/
theorem integral_refined_spline_mul (u : ℝ) :
    (∫ t : ℝ, refinedSplineLinear t * refinedSplineLinear (u - t)) =
      (∑ i ∈ Finset.range 289281,
          ∑ j ∈ Finset.range 289281,
            (refinedSplineSample i : ℝ) * (refinedSplineSample j : ℝ) *
              splineGridCubic (10240 * (u + 13 / 2) - i - j)) /
        (10240 * (10 ^ 15) ^ 2) := by
  let a (i : ℕ) : ℝ := i - 10240 * (13 / 4)
  let b (j : ℕ) : ℝ := 10240 * (u + 13 / 4) - j
  let w (i j : ℕ) : ℝ := (refinedSplineSample i : ℝ) * (refinedSplineSample j : ℝ)
  let f (i j : ℕ) (t : ℝ) : ℝ :=
    w i j * (splineGridHat (10240 * t - a i) * splineGridHat (b j - 10240 * t))
  have hi (i j : ℕ) : MeasureTheory.Integrable (f i j) :=
    (integrable_scaled_hat_mul (by norm_num only : (10240 : ℝ) ≠ 0) (a i) (b j)).const_mul _
  have hf (t : ℝ) :
    refinedSplineLinear t * refinedSplineLinear (u - t) =
      (∑ i ∈ Finset.range 289281, ∑ j ∈ Finset.range 289281, f i j t) / (10 ^ 15) ^ 2 := by
    rw [refinedSplineLinear, refinedSplineLinear, div_mul_div_comm, ← pow_two, Finset.sum_mul]
    apply congrArg (fun x : ℝ ↦ x / (10 ^ 15) ^ 2)
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hl : 10240 * (t + 13 / 4) - i = 10240 * t - a i := by
      dsimp only [a]; ring
    have hr : 10240 * (u - t + 13 / 4) - j = b j - 10240 * t := by
      dsimp only [b]; ring
    rw [hl, hr]
    exact mul_mul_mul_comm _ _ _ _
  simp only [hf, MeasureTheory.integral_div]
  rw [MeasureTheory.integral_finsetSum _
      (fun i _ ↦ MeasureTheory.integrable_finsetSum _ (fun j _ ↦ hi i j))]
  have hrow (i : ℕ) :
    (∫ t : ℝ, ∑ j ∈ Finset.range 289281, f i j t) = ∑ j ∈ Finset.range 289281, ∫ t : ℝ, f i j t :=
    MeasureTheory.integral_finsetSum _ (fun j _ ↦ hi i j)
  have hterm (i j : ℕ) :
    (∫ t : ℝ, f i j t) = w i j * splineGridCubic (10240 * (u + 13 / 2) - i - j) / 10240 := by
    have hc : b j - a i = 10240 * (u + 13 / 2) - i - j := by
      dsimp only [a, b]; ring
    dsimp only [f]
    rw [MeasureTheory.integral_const_mul, integral_scaled_hat_mul (by norm_num only), hc,
      mul_div_assoc]
  simp only [hrow, hterm, Finset.sum_div, div_div, w]

/-- Remove the two zero endpoints from a sum on the refined height grid. -/
private theorem refined_sum_interior (g : ℕ → ℝ) (h₀ : g 0 = 0) (h₁ : g 289280 = 0) :
    (∑ i ∈ Finset.range 289281, g i) = ∑ i ∈ Finset.range 289279, g (i + 1) := by
  rw [show 289281 = 289280 + 1 by rfl, Finset.sum_range_succ g 289280, h₁, add_zero]
  rw [show 289280 = 289279 + 1 by rfl, Finset.sum_range_succ' g 289279, h₀, add_zero]

/-- The integral convolution of the refined linear test function is a
single cubic-spline sum with the exact integer convolution coefficients.
The left endpoint of the convolution grid is `-13 / 2`. -/
theorem integral_refined_spline_coeff (u : ℝ) :
    (∫ t : ℝ, refinedSplineLinear t * refinedSplineLinear (u - t)) =
      (∑ k ∈ Finset.range 578559,
          (if k = 0 then 0 else (refinedSplineConvCoeff (k - 1) : ℝ)) *
            splineGridCubic (10240 * (u + 13 / 2) - (k + 1 : ℕ))) /
        (10240 * (10 ^ 15) ^ 2) := by
  rw [integral_refined_spline_mul]
  apply congrArg (fun x : ℝ ↦ x / (10240 * (10 ^ 15) ^ 2))
  let x := 10240 * (u + 13 / 2)
  let g (i j : ℕ) :=
    (refinedSplineSample i : ℝ) * (refinedSplineSample j : ℝ) * splineGridCubic (x - i - j)
  change (∑ i ∈ Finset.range 289281, ∑ j ∈ Finset.range 289281, g i j) = _
  have hl (i : ℕ) : g 0 i = 0 := by
    simp only [g, refined_spline_start_zero, Int.cast_zero, zero_mul]
  have hr (i : ℕ) : g 289280 i = 0 := by
    simp only [g, refined_spline_end_zero, Int.cast_zero, zero_mul]
  rw [refined_sum_interior _ (by simp only [hl, Finset.sum_const_zero])
      (by simp only [hr, Finset.sum_const_zero])]
  have hrow (i : ℕ) : (∑ j ∈ Finset.range 289281, g i j) = ∑ j ∈ Finset.range 289279, g i (j + 1) :=
    refined_sum_interior _
      (by simp only [g, refined_spline_start_zero, Int.cast_zero, mul_zero, zero_mul])
      (by simp only [g, refined_spline_end_zero, Int.cast_zero, mul_zero, zero_mul])
  simp only [hrow]
  rw [← refined_spline_regroup (fun k ↦ splineGridCubic (x - k))]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [g, Int.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  congr 1
  apply congrArg splineGridCubic
  ring

/-- A finite sum of the continuous triangular hats is continuous. -/
theorem continuous_refined_spline_linear : Continuous refinedSplineLinear := by
  unfold refinedSplineLinear
  apply Continuous.div_const
  apply continuous_finsetSum
  intro i _
  unfold splineGridHat
  fun_prop

/-- The refined test function is affine between each pair of adjacent
grid vertices. -/
theorem refined_spline_linear_cell {i : ℕ} (hi : i < 289280) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    refinedSplineLinear (((i : ℝ) + t) / 10240 - 13 / 4) =
      ((1 - t) * (refinedSplineSample i : ℝ) + t * refinedSplineSample (i + 1)) / 10 ^ 15 := by
  rw [refinedSplineLinear,
    show 10240 * (((i : ℝ) + t) / 10240 - 13 / 4 + 13 / 4) = (i : ℝ) + t by ring]
  rw [spline_grid_interpolate _ _ (Finset.mem_range.mpr (hi.trans (by decide)))
      (Finset.mem_range.mpr (Nat.succ_lt_succ hi)) ht₀ ht₁]

/-- Integrating the square of a linear interpolation over the unit cell
gives the sum of the two squared heights and their product, divided by three. -/
private theorem integral_linear_cell_sq (a b : ℝ) :
    (∫ t in (0 : ℝ)..1, ((1 - t) * a + t * b) ^ 2) = (a ^ 2 + a * b + b ^ 2) / 3 := by
  let F (t : ℝ) := a ^ 2 * t + (a * (b - a)) * t ^ 2 + (b - a) ^ 2 * t ^ 3 / 3
  have hd (t : ℝ) : HasDerivAt F (((1 - t) * a + t * b) ^ 2) t := by
    have h :=
      (((hasDerivAt_id t).const_mul (a ^ 2)).add
            (((hasDerivAt_id t).pow 2).const_mul (a * (b - a)))).add
        ((((hasDerivAt_id t).pow 3).const_mul ((b - a) ^ 2)).div_const 3)
    change HasDerivAt F _ t at h
    convert h using 1
    simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have hc : Continuous (fun t : ℝ ↦ ((1 - t) * a + t * b) ^ 2) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t) (hc.intervalIntegrable _ _)]
  dsimp only [F]
  ring

/-- Undoing the affine change of variables applies the grid width to the
unit-cell square integral. -/
private theorem refined_spline_cell_norm {i : ℕ} (hi : i < 289280) :
    (∫ u in refinedKnot i..refinedKnot (i + 1), refinedSplineLinear u ^ 2) =
      ((refinedSplineSample i : ℝ) ^ 2 + (refinedSplineSample i : ℝ) * refinedSplineSample (i + 1) +
          (refinedSplineSample (i + 1) : ℝ) ^ 2) /
        (3 * 10240 * (10 ^ 15 : ℝ) ^ 2) := by
  let f (u : ℝ) := refinedSplineLinear u ^ 2
  have h :=
    intervalIntegral.integral_comp_div_add (a := 0) (b := 1) f (by norm_num only : (10240 : ℝ) ≠ 0)
      (refinedKnot i)
  have h₀ : (0 : ℝ) / 10240 + refinedKnot i = refinedKnot i := by rw [zero_div, zero_add]
  have h₁ : (1 : ℝ) / 10240 + refinedKnot i = refinedKnot (i + 1) := by
    simp only [refinedKnot, Nat.cast_add, Nat.cast_one]
    ring
  rw [h₀, h₁, smul_eq_mul] at h
  have hc :
    (∫ t in (0 : ℝ)..1, f (t / 10240 + refinedKnot i)) =
      ∫ t in (0 : ℝ)..1,
        (((1 - t) * (refinedSplineSample i : ℝ) + t * refinedSplineSample (i + 1)) /
            (10 ^ 15 : ℝ)) ^
          2 := by
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro t ht
    change refinedSplineLinear (t / 10240 + refinedKnot i) ^ 2 = _
    rw [show t / 10240 + refinedKnot i = ((i : ℝ) + t) / 10240 - 13 / 4
        by
        unfold refinedKnot
        ring,
      refined_spline_linear_cell hi ht.1.le ht.2.le]
  simp_rw [div_pow, div_eq_mul_inv _ ((10 ^ 15 : ℝ) ^ 2)] at hc
  rw [intervalIntegral.integral_mul_const, integral_linear_cell_sq] at hc
  rw [hc] at h
  change (∫ u in refinedKnot i..refinedKnot (i + 1), f u) = _
  linarith only [h]

/-- The square integral on the support interval equals the sum of exact
integer cell energies divided by the common width and height scale. -/
private theorem refined_spline_norm_to (n : ℕ) (hn : n ≤ 289280) :
    (∫ u in refinedKnot 0..refinedKnot n, refinedSplineLinear u ^ 2) =
      (↑(∑ i ∈ Finset.range n,
                (refinedSplineSample i ^ 2 + refinedSplineSample i * refinedSplineSample (i + 1) +
                  refinedSplineSample (i + 1) ^ 2) :
              ℤ) :
          ℝ) /
        (3 * 10240 * (10 ^ 15 : ℝ) ^ 2) := by
  have h :=
    intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume) (a := refinedKnot)
      (n := n)
      (fun i _ ↦
        (continuous_refined_spline_linear.pow 2).intervalIntegrable (refinedKnot i)
          (refinedKnot (i + 1)))
  simp only [Pi.pow_apply] at h
  rw [← h]
  let e (i : ℕ) : ℤ :=
    refinedSplineSample i ^ 2 + refinedSplineSample i * refinedSplineSample (i + 1) +
      refinedSplineSample (i + 1) ^ 2
  have he := Int.cast_sum (R := ℝ) (Finset.range n) e
  change _ = ((∑ i ∈ Finset.range n, e i : ℤ) : ℝ) / _
  rw [he, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  simpa only [e, Int.cast_add, Int.cast_mul, Int.cast_pow] using
    refined_spline_cell_norm ((Finset.mem_range.mp hi).trans_le hn)

/-- On the support interval, the square integral is the sum of the
integer cell energies with the common grid and height normalization. -/
theorem refined_spline_norm_cells :
    (∫ u in (-13 / 4 : ℝ)..25, refinedSplineLinear u ^ 2) =
      (↑(∑ i ∈ Finset.range 289280,
                (refinedSplineSample i ^ 2 + refinedSplineSample i * refinedSplineSample (i + 1) +
                  refinedSplineSample (i + 1) ^ 2) :
              ℤ) :
          ℝ) /
        (3 * 10240 * (10 ^ 15 : ℝ) ^ 2) := by
  have h := refined_spline_norm_to 289280 le_rfl
  have h₀ : refinedKnot 0 = -13 / 4 := by norm_num only [refinedKnot, Nat.cast_zero]
  have h₁ : refinedKnot 289280 = 25 := by norm_num only [refinedKnot, Nat.cast_ofNat]
  rw [h₀, h₁] at h
  exact h

/-- The refined test function vanishes outside its two zero endpoints. -/
theorem refined_spline_linear_zero {u : ℝ} (hu : u ≤ -13 / 4 ∨ 25 ≤ u) :
    refinedSplineLinear u = 0 := by
  unfold refinedSplineLinear
  have hs :
    (∑ i ∈ Finset.range 289281,
        (refinedSplineSample i : ℝ) * splineGridHat (10240 * (u + 13 / 4) - i)) =
      0 := by
    apply Finset.sum_eq_zero
    intro i hi
    by_cases h₀ : i = 0
    · rw [h₀, refined_spline_start_zero, Int.cast_zero, zero_mul]
    by_cases h₁ : i = 289280
    · rw [h₁, refined_spline_end_zero, Int.cast_zero, zero_mul]
    have hlo : (1 : ℝ) ≤ i := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero h₀)
    have hhi : (i : ℝ) ≤ 289279 := by
      have h := lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) h₁
      exact_mod_cast Nat.le_of_lt_succ h
    have h : 1 ≤ |10240 * (u + 13 / 4) - (i : ℝ)| := by
      rcases hu with hu | hu
      · exact
          (by linarith only [hu, hlo] : 1 ≤ -(10240 * (u + 13 / 4) - (i : ℝ))).trans (neg_le_abs _)
      · exact
          (by linarith only [hu, hhi] : 1 ≤ 10240 * (u + 13 / 4) - (i : ℝ)).trans (le_abs_self _)
    rw [splineGridHat, max_eq_left (sub_nonpos.mpr h), mul_zero]
  rw [hs, zero_div]

/-- The integer energy of the interior heights is twice their square sum
plus the sum of adjacent products. The final adjacent product is zero. -/
def refinedSplineEnergy : ℤ :=
  ∑ i ∈ Finset.range 289279,
    (2 * refinedSplineSample (i + 1) ^ 2 +
      refinedSplineSample (i + 1) * refinedSplineSample (i + 2))

/-- With zero endpoints, the sum of the cell energies counts each interior
square twice and each adjacent product once. -/
private theorem spline_energy_sum (s : ℕ → ℤ) (n : ℕ) (h₀ : s 0 = 0) (h₁ : s (n + 1) = 0) :
    (∑ i ∈ Finset.range (n + 1), (s i ^ 2 + s i * s (i + 1) + s (i + 1) ^ 2)) =
      ∑ i ∈ Finset.range n, (2 * s (i + 1) ^ 2 + s (i + 1) * s (i + 2)) := by
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_range_succ' (fun i ↦ s i ^ 2), Finset.sum_range_succ' (fun i ↦ s i * s (i + 1)),
    Finset.sum_range_succ (fun i ↦ s (i + 1) ^ 2), h₀, h₁, zero_pow two_ne_zero, zero_mul, add_zero]
  rw [← Finset.mul_sum]
  ring

/-- The square integral of the refined linear spline on the whole line
is its integer energy divided by the grid and height normalization. -/
theorem refined_spline_norm_energy :
    (∫ u : ℝ, refinedSplineLinear u ^ 2) =
      (refinedSplineEnergy : ℝ) / (3 * 10240 * (10 ^ 15 : ℝ) ^ 2) := by
  let I := Set.Ioc (-13 / 4 : ℝ) 25
  have he :
    I.indicator (fun u ↦ refinedSplineLinear u ^ 2) = fun u ↦ refinedSplineLinear u ^ 2 := by
    funext u
    by_cases hu : u ∈ I
    · rw [Set.indicator_of_mem hu]
    · have hu' : u ≤ -13 / 4 ∨ 25 ≤ u := by
        simp only [I, Set.mem_Ioc, not_and_or, not_lt, not_le] at hu
        exact hu.imp_right le_of_lt
      rw [Set.indicator_of_notMem hu, refined_spline_linear_zero hu', zero_pow two_ne_zero]
  rw [← he, MeasureTheory.integral_indicator measurableSet_Ioc]
  change (∫ u in Set.Ioc (-13 / 4 : ℝ) 25, refinedSplineLinear u ^ 2) = _
  rw [← intervalIntegral.integral_of_le (by norm_num only : (-13 / 4 : ℝ) ≤ 25),
    refined_spline_norm_cells,
    spline_energy_sum refinedSplineSample 289279 refined_spline_start_zero refined_spline_end_zero]
  rfl

/-- Every cell energy is nonnegative even if one height is negative.
This lets a prefix lower bound discard all remaining cells. -/
private theorem cell_energy_nonneg (a b : ℤ) : 0 ≤ a ^ 2 + a * b + b ^ 2 := by
  nlinarith only [sq_nonneg (a + b), sq_nonneg a, sq_nonneg b]

/-- If both integer heights lie above a common nonnegative threshold, the
cell energy is at least three times the square of that threshold. -/
private theorem cell_energy_ge_of_pos {a b L : ℤ} (hL : 0 ≤ L) (ha : L ≤ a) (hb : L ≤ b) :
    3 * L ^ 2 ≤ a ^ 2 + a * b + b ^ 2 := by
  have haa := mul_le_mul ha ha hL (hL.trans ha)
  have hab := mul_le_mul ha hb hL (hL.trans ha)
  have hbb := mul_le_mul hb hb hL (hL.trans hb)
  nlinarith only [haa, hab, hbb]

/-- A common lower bound on both heights after choosing a shared sign gives
a lower bound on the energy of a grid cell. -/
theorem cell_energy_ge_of_same_sign {a b L : ℤ} (hL : 0 ≤ L)
    (h : (L ≤ a ∧ L ≤ b) ∨ (L ≤ -a ∧ L ≤ -b)) : 3 * L ^ 2 ≤ a ^ 2 + a * b + b ^ 2 := by
  rcases h with hp | hn
  · exact cell_energy_ge_of_pos hL hp.1 hp.2
  · simpa only [neg_sq, neg_mul_neg] using cell_energy_ge_of_pos hL hn.1 hn.2

/-- Lower bounds on the two unrounded cubic heights with a half unit of
slack suffice for the cell-energy estimate after rounding. -/
theorem refined_cell_energy_ge_of_cubic {i : ℕ} (hi : 0 < i) (hmax : i + 1 ≤ 66560) {L : ℤ}
    (hL : 0 ≤ L)
    (h :
      ((L : ℚ) + 1 / 2 ≤ refinedCubicValue i ∧ (L : ℚ) + 1 / 2 ≤ refinedCubicValue (i + 1)) ∨
        ((L : ℚ) + 1 / 2 ≤ -refinedCubicValue i ∧ (L : ℚ) + 1 / 2 ≤ -refinedCubicValue (i + 1))) :
    3 * L ^ 2 ≤
      refinedSplineSample i ^ 2 + refinedSplineSample i * refinedSplineSample (i + 1) +
        refinedSplineSample (i + 1) ^ 2 := by
  have ha := abs_le.mp (refined_sample_cubic_error_le hi ((Nat.le_succ i).trans hmax))
  have hb := abs_le.mp (refined_sample_cubic_error_le (i := i + 1) (Nat.succ_pos i) hmax)
  apply cell_energy_ge_of_same_sign hL
  rcases h with hp | hn
  · have h₁ : (L : ℚ) ≤ (refinedSplineSample i : ℚ) := by linarith only [hp.1, ha.1]
    have h₂ : (L : ℚ) ≤ (refinedSplineSample (i + 1) : ℚ) := by linarith only [hp.2, hb.1]
    exact Or.inl ⟨Int.cast_le.mp h₁, Int.cast_le.mp h₂⟩
  · have h₁ : (L : ℚ) ≤ ((-refinedSplineSample i : ℤ) : ℚ) := by
      rw [Int.cast_neg]
      linarith only [hn.1, ha.2]
    have h₂ : (L : ℚ) ≤ ((-refinedSplineSample (i + 1) : ℤ) : ℚ) := by
      rw [Int.cast_neg]
      linarith only [hn.2, hb.2]
    exact Or.inr ⟨Int.cast_le.mp h₁, Int.cast_le.mp h₂⟩

/-- A normalized energy lower bound for any prefix of the grid bounds the
norm on the whole line. A certificate for this inequality need only evaluate
the prefix, since every omitted cell contributes a nonnegative square integral. -/
theorem refined_spline_norm_ge_of_prefix {m : ℕ} (hm : m ≤ 289280) {N₀ : ℝ}
    (hN :
      N₀ ≤
        (↑(∑ i ∈ Finset.range m,
                  (refinedSplineSample i ^ 2 + refinedSplineSample i * refinedSplineSample (i + 1) +
                    refinedSplineSample (i + 1) ^ 2) :
                ℤ) :
            ℝ) /
          (3 * 10240 * (10 ^ 15 : ℝ) ^ 2)) :
    N₀ ≤ ∫ u : ℝ, refinedSplineLinear u ^ 2 := by
  have h :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm)
      (fun i _ _ ↦ cell_energy_nonneg (refinedSplineSample i) (refinedSplineSample (i + 1)))
  rw [refined_spline_norm_energy, refinedSplineEnergy, ←
    spline_energy_sum refinedSplineSample 289279 refined_spline_start_zero refined_spline_end_zero]
  exact hN.trans (div_le_div_of_nonneg_right (Int.cast_le.mpr h) (by norm_num only))

/-- Summing certified lower bounds for the energies of the first `m`
cells gives a lower bound on the norm. The certificate may assign zero to
any skipped cell, including cells crossing a polynomial-piece boundary. -/
theorem refined_spline_norm_ge_of_cells {m : ℕ} (hm : m ≤ 289280) (lower : ℕ → ℤ)
    (hcell :
      ∀ i ∈ Finset.range m,
        lower i ≤
          refinedSplineSample i ^ 2 + refinedSplineSample i * refinedSplineSample (i + 1) +
            refinedSplineSample (i + 1) ^ 2)
    {N₀ : ℝ}
    (hbound : N₀ ≤ (↑(∑ i ∈ Finset.range m, lower i : ℤ) : ℝ) / (3 * 10240 * (10 ^ 15 : ℝ) ^ 2)) :
    N₀ ≤ ∫ u : ℝ, refinedSplineLinear u ^ 2 := by
  apply refined_spline_norm_ge_of_prefix hm
  exact
    hbound.trans
      (div_le_div_of_nonneg_right (Int.cast_le.mpr (Finset.sum_le_sum hcell)) (by norm_num only))

end PseudoPrime.PrimeTestBounds.MillerRabin
