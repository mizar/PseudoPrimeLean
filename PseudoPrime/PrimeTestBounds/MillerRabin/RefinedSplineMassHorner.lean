/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineMomentBounds
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineMomentBounds
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplinePackedTable
public import PseudoPrime.Analysis.IntegerIntervalComputed
public import PseudoPrime.PrimeTestBounds.MillerRabin.SplineTailComparison
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineEnvelope
import Mathlib.Tactic.Ring

/-! # Fixed-point Horner bounds for the refined mass -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Evaluate a consecutive block of the mass polynomial from right to
left, allowing an initial enclosure for the cells beyond the block. -/
def refinedMassBlock (G : ℤ) (r : Analysis.IntegerInterval) (row : ℕ → Analysis.IntegerInterval)
    (start len : ℕ) (acc : Analysis.IntegerInterval) : Analysis.IntegerInterval :=
  (List.range' start len).reverse.foldl (fun a j ↦ (row j).add (Analysis.roundedProduct G r a)) acc

/-- Adjacent blocks compose with the right block as the initial interval
of the left block. This supports checking chunks without changing the rounding. -/
theorem refined_mass_block_append (G : ℤ) (r : Analysis.IntegerInterval)
    (row : ℕ → Analysis.IntegerInterval) (start m n : ℕ) (acc : Analysis.IntegerInterval) :
    refinedMassBlock G r row start (m + n) acc =
      refinedMassBlock G r row start m (refinedMassBlock G r row (start + m) n acc) := by
  simp only [refinedMassBlock, ← List.range'_append_1 (s := start) (m := m) (n := n),
    List.reverse_append, List.foldl_append]

/-- A certified replacement for the rows in a block leaves its rounded
Horner interval unchanged. Rows outside the block are never visited. -/
theorem refined_mass_block_congr (G : ℤ) (r : Analysis.IntegerInterval)
    {row other : ℕ → Analysis.IntegerInterval} {start len : ℕ}
    (h : ∀ j, start ≤ j → j < start + len → row j = other j) (acc : Analysis.IntegerInterval) :
    refinedMassBlock G r row start len acc = refinedMassBlock G r other start len acc := by
  induction len generalizing start with
  | zero => simp only [refinedMassBlock, List.range'_zero, List.reverse_nil, List.foldl_nil]
  | succ n
    ih =>
    rw [show n + 1 = 1 + n from Nat.add_comm .., refined_mass_block_append,
      refined_mass_block_append]
    have htail : ∀ j, start + 1 ≤ j → j < start + 1 + n → row j = other j := fun j hlo hhi ↦
      h j ((Nat.le_add_right start 1).trans hlo)
        (by simpa only [Nat.add_assoc, Nat.add_comm 1 n] using hhi)
    rw [ih htail]
    simp only [refinedMassBlock, List.range'_succ, List.range'_zero, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.foldl_cons, List.foldl_nil,
      h start le_rfl (Nat.lt_add_of_pos_right (Nat.succ_pos n))]

/-- The fixed-point block encloses the weighted polynomial prefix and
the initial value multiplied by one power of the ratio per cell. -/
theorem refined_mass_block_contains {G : ℤ} (hG : 0 < G) {r : Analysis.IntegerInterval} {x : ℝ}
    (hr : r.Contains G x) (row : ℕ → Analysis.IntegerInterval) (c : ℕ → ℝ) (start len : ℕ)
    (hc : ∀ j < len, (row (start + j)).Contains G (c (start + j))) {acc : Analysis.IntegerInterval}
    {z : ℝ} (hz : acc.Contains G z) :
    (refinedMassBlock G r row start len acc).Contains G
      ((∑ j ∈ Finset.range len, x ^ j * c (start + j)) + x ^ len * z) := by
  induction len generalizing start with
  | zero =>
    simpa only [refinedMassBlock, List.range'_zero, List.reverse_nil, List.foldl_nil,
      Finset.range_zero, Finset.sum_empty, pow_zero, one_mul, zero_add] using hz
  | succ n
    ih =>
    have ht : ∀ j < n, (row (start + 1 + j)).Contains G (c (start + 1 + j)) := by
      intro j hj
      simpa only [Nat.add_assoc, Nat.add_comm 1] using hc (j + 1) (Nat.succ_lt_succ hj)
    have hs :=
      Analysis.IntegerInterval.add_contains
        (by simpa only [Nat.add_zero] using hc 0 (Nat.zero_lt_succ n))
        (Analysis.roundedProduct_contains hG hr (ih (start + 1) ht))
    rw [refinedMassBlock, List.range'_succ, List.reverse_cons, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    change
      ((row start).add
            (Analysis.roundedProduct G r (refinedMassBlock G r row (start + 1) n acc))).Contains
        G _
    have hsum :
      (∑ j ∈ Finset.range n, x ^ (j + 1) * c (start + (j + 1))) =
        x * ∑ j ∈ Finset.range n, x ^ j * c (start + 1 + j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [show start + (j + 1) = start + 1 + j by ac_rfl, pow_succ]
      ring
    rw [Finset.sum_range_succ', pow_zero, one_mul, Nat.add_zero, hsum]
    convert hs using 1
    rw [pow_succ, Nat.add_zero]
    simp only [mul_add, ← mul_assoc]
    ac_rfl

/-- Multiply each control by three to keep the negative-side clipping
integral. Cells at and to the right of zero keep the unclipped value. -/
private def refinedMassControl (j : ℕ) (z : ℤ) : ℤ :=
  if j < 66560 then min (3 * z) (-z) else 3 * z

/-- The real coefficient of the unscaled mass polynomial at cell `j`. -/
private noncomputable def refinedMassScore (j : ℕ) : ℝ :=
  let (a, b, c, d) := refinedSplineControls j
  (refinedMassControl j a : ℝ) * refinedWeightedMoment 0 +
    (refinedMassControl j b : ℝ) * refinedWeightedMoment 1 +
    (refinedMassControl j c : ℝ) * refinedWeightedMoment 2 +
    (refinedMassControl j d : ℝ) * refinedWeightedMoment 3

/-- Use the packed control calculation for the interval coefficient.
Each moment interval is scaled by its signed integer control. -/
def refinedMassRow (A B C D : Analysis.IntegerInterval) (j : ℕ) : Analysis.IntegerInterval :=
  let (a, b, c, d) := refinedSplineTableControls j
  (((A.scale (refinedMassControl j a)).add (B.scale (refinedMassControl j b))).add
        (C.scale (refinedMassControl j c))).add
    (D.scale (refinedMassControl j d))

/-- The row interval contains the coefficient formed from the actual
weighted moments and the convolution controls. -/
private theorem refined_mass_row_contains {G : ℤ} {A B C D : Analysis.IntegerInterval}
    (hA : A.Contains G (refinedWeightedMoment 0)) (hB : B.Contains G (refinedWeightedMoment 1))
    (hC : C.Contains G (refinedWeightedMoment 2)) (hD : D.Contains G (refinedWeightedMoment 3))
    (j : ℕ) : (refinedMassRow A B C D j).Contains G (refinedMassScore j) := by
  rw [refinedMassRow, refined_spline_table_controls_eq, refinedMassScore]
  rcases refinedSplineControls j with ⟨a, b, c, d⟩
  exact
    Analysis.IntegerInterval.add_contains
      (Analysis.IntegerInterval.add_contains
        (Analysis.IntegerInterval.add_contains (Analysis.IntegerInterval.scale_contains hA)
          (Analysis.IntegerInterval.scale_contains hB))
        (Analysis.IntegerInterval.scale_contains hC))
      (Analysis.IntegerInterval.scale_contains hD)

/-- The exact coarse cell contribution equals one term of the geometric
mass polynomial, with its common scale and exponential prefactor. -/
private theorem refined_mass_score_eq (j : ℕ) :
    refinedBaseCell (decide (j < 66560)) j =
      (Real.exp (13 / 4) / (18 * 10240 ^ 2 * (10 ^ 15) ^ 2)) *
        (Real.exp (-(1 / 20480 : ℝ)) ^ j * refinedMassScore j) := by
  have he := refined_base_cell_eval (decide (j < 66560)) j
  rw [refined_base_moments_eq] at he
  rw [he, refined_conv_knot_exp, refinedMassScore]
  rcases refinedSplineControls j with ⟨a, b, c, d⟩
  dsimp only
  by_cases hj : j < 66560
  · have h (z : ℤ) : (refinedMassControl j z : ℝ) = 3 * splineLowerControl (z : ℝ) := by
      simp only [refinedMassControl, ite_eq_left hj, Int.cast_min, Int.cast_mul, Int.cast_neg,
        Int.cast_ofNat, splineLowerControl]
      rw [mul_min_of_nonneg _ _ (by norm_num only : (0 : ℝ) ≤ 3)]
      congr 1
      ring
    simp only [decide_eq_true hj, ite_true, h]
    ring
  · simp only [refinedMassControl, ite_eq_right hj, decide_eq_false hj, Bool.false_eq_true,
      ite_false, Int.cast_mul, Int.cast_ofNat]
    ring

/-- A fixed-point evaluation of the entire mass polynomial gives a lower
bound for the actual untranslated mass. The input intervals enclose the
four moments, the geometric ratio and the positive prefactor. -/
private theorem refined_mass_horner_sum_lower {G : ℤ} (hG : 0 < G)
    {A B C D R E : Analysis.IntegerInterval} (hA : A.Contains G (refinedWeightedMoment 0))
    (hB : B.Contains G (refinedWeightedMoment 1)) (hC : C.Contains G (refinedWeightedMoment 2))
    (hD : D.Contains G (refinedWeightedMoment 3)) (hR : R.Contains G (Real.exp (-(1 / 20480 : ℝ))))
    (hE : E.Contains G (Real.exp (13 / 4))) :
    ((Analysis.roundedProduct G E
              (refinedMassBlock G R (refinedMassRow A B C D) 0 578560 ⟨0, 0⟩)).lower :
          ℝ) /
        G /
        (18 * 10240 ^ 2 * (10 ^ 15) ^ 2) ≤
      (∑ j ∈ Finset.range 66560, refinedBaseCell true j) +
        ∑ j ∈ Finset.range 512000, refinedBaseCell false (66560 + j) := by
  let x := Real.exp (-(1 / 20480 : ℝ))
  have hz : Analysis.IntegerInterval.Contains ⟨0, 0⟩ G 0 := by
    simp only [Analysis.IntegerInterval.Contains, Int.cast_zero, zero_div, le_refl, and_self]
  have h :=
    refined_mass_block_contains hG hR (refinedMassRow A B C D) refinedMassScore 0 578560
      (fun j _ ↦ refined_mass_row_contains hA hB hC hD (0 + j)) hz
  simp only [Nat.zero_add, mul_zero, add_zero] at h
  refine
    (div_le_div_of_nonneg_right (Analysis.roundedProduct_contains hG hE h).1
          (by norm_num only)).trans_eq
      ?_
  have hsum :
    (∑ j ∈ Finset.range 578560, refinedBaseCell (decide (j < 66560)) j) =
      (∑ j ∈ Finset.range 66560, refinedBaseCell true j) +
        (∑ j ∈ Finset.range 512000, refinedBaseCell false (66560 + j)) := by
    rw [show 578560 = 66560 + 512000 by rfl, Finset.sum_range_add]
    apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl
      intro j hj
      rw [decide_eq_true (Finset.mem_range.mp hj)]
    · apply Finset.sum_congr rfl
      intro j _
      rw [decide_eq_false (not_lt_of_ge (Nat.le_add_right 66560 j))]
  rw [← hsum, ← div_mul_eq_mul_div, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ ↦ (refined_mass_score_eq j).symm)

/-- Enclosing the moments and geometric weights turns the fixed-point
polynomial lower endpoint into a lower bound on the untranslated mass. -/
theorem refined_mass_horner_lower {G : ℤ} (hG : 0 < G) {A B C D R E : Analysis.IntegerInterval}
    (hA : A.Contains G (refinedWeightedMoment 0)) (hB : B.Contains G (refinedWeightedMoment 1))
    (hC : C.Contains G (refinedWeightedMoment 2)) (hD : D.Contains G (refinedWeightedMoment 3))
    (hR : R.Contains G (Real.exp (-(1 / 20480 : ℝ)))) (hE : E.Contains G (Real.exp (13 / 4))) :
    ((Analysis.roundedProduct G E
              (refinedMassBlock G R (refinedMassRow A B C D) 0 578560 ⟨0, 0⟩)).lower :
          ℝ) /
        G /
        (18 * 10240 ^ 2 * (10 ^ 15) ^ 2) ≤
      splineTranslatedMass (fun u ↦ ∫ t : ℝ, refinedSplineLinear t * refinedSplineLinear (u - t))
        (-13 / 2) 50 0 :=
  (refined_mass_horner_sum_lower hG hA hB hC hD hR hE).trans refined_base_mass_lower

/-- A decimal fixed-point scale large enough to resolve the target margin. -/
def refinedMassScale : ℤ :=
  10 ^ 40

/-- Convert comparisons of rational endpoints to a fixed-point interval
enclosure of a basis moment. -/
private theorem refined_mass_moment_interval {i : ℕ} (hi : i ≤ 3) {l u : ℤ}
    (hl : (l : ℚ) / refinedMassScale ≤ refinedMomentTrunc i 10)
    (hu : refinedMomentTrunc i 9 ≤ (u : ℚ) / refinedMassScale) :
    Analysis.IntegerInterval.Contains ⟨l, u⟩ refinedMassScale (refinedWeightedMoment i) := by
  obtain ⟨hlo, hup⟩ := refined_weighted_moment_bounds hi 4
  have h₀ : (l : ℝ) / refinedMassScale ≤ (refinedMomentTrunc i 10 : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_intCast] using (Rat.cast_le (K := ℝ)).mpr hl
  have h₁ : (refinedMomentTrunc i 9 : ℝ) ≤ (u : ℝ) / refinedMassScale := by
    simpa only [Rat.cast_div, Rat.cast_intCast] using (Rat.cast_le (K := ℝ)).mpr hu
  exact ⟨h₀.trans hlo, hup.trans h₁⟩

/-- Fixed-point enclosure of the basis moment at index zero. -/
private def refinedMassMomentA : Analysis.IntegerInterval :=
  ⟨2499975586136180763363072463643135859588, 2499975586136180763363072463643135859589⟩

/-- Fixed-point enclosure of the basis moment at index one. -/
private def refinedMassMomentB : Analysis.IntegerInterval :=
  ⟨2499951172471040904209446521547953596240, 2499951172471040904209446521547953596241⟩

/-- Fixed-point enclosure of the basis moment at index two. -/
private def refinedMassMomentC : Analysis.IntegerInterval :=
  ⟨2499926759004579036667810008750259511927, 2499926759004579036667810008750259511928⟩

/-- Fixed-point enclosure of the basis moment at index three. -/
private def refinedMassMomentD : Analysis.IntegerInterval :=
  ⟨2499902345736793774875309418811861065214, 2499902345736793774875309418811861065215⟩

/-- The weighted moment at index 0 lies in this fixed interval.
Use ten and nine terms of the alternating series. Both mass checks reuse the enclosure. -/
private theorem mass_moment_a :
    refinedMassMomentA.Contains refinedMassScale (refinedWeightedMoment 0) := by
  exact refined_mass_moment_interval (by decide) (by decide +kernel) (by decide +kernel)

/-- The weighted moment at index 1 lies in this fixed interval.
Use ten and nine terms of the alternating series. Both mass checks reuse the enclosure. -/
private theorem mass_moment_b :
    refinedMassMomentB.Contains refinedMassScale (refinedWeightedMoment 1) := by
  exact refined_mass_moment_interval (by decide) (by decide +kernel) (by decide +kernel)

/-- The weighted moment at index 2 lies in this fixed interval.
Use ten and nine terms of the alternating series. Both mass checks reuse the enclosure. -/
private theorem mass_moment_c :
    refinedMassMomentC.Contains refinedMassScale (refinedWeightedMoment 2) := by
  exact refined_mass_moment_interval (by decide) (by decide +kernel) (by decide +kernel)

/-- The weighted moment at index 3 lies in this fixed interval.
Use ten and nine terms of the alternating series. Both mass checks reuse the enclosure. -/
private theorem mass_moment_d :
    refinedMassMomentD.Contains refinedMassScale (refinedWeightedMoment 3) := by
  exact refined_mass_moment_interval (by decide) (by decide +kernel) (by decide +kernel)

/-- Fixed-point enclosure of the ratio between consecutive left weights. -/
private def refinedMassRatio : Analysis.IntegerInterval :=
  ⟨9999511730670734931910199431718127284666, 9999511730670734931910199431718127284667⟩

/-- Fixed-point enclosure of the first cell's left weight. -/
private def refinedMassExp : Analysis.IntegerInterval :=
  ⟨257903399171930620890801076693457664213799, 257903399171930620890801076694038186465246⟩

/-- The geometric ratio interval is certified from the absolute Taylor
remainder at the small negative argument. -/
private theorem refined_mass_ratio_contains :
    refinedMassRatio.Contains refinedMassScale (Real.exp (-(1 / 20480 : ℝ))) := by
  have h := Real.exp_bound (x := (-(1 / 20480) : ℝ)) (n := 9) (by norm_num only) (by decide)
  obtain ⟨hl, hu⟩ := abs_le.mp h
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hl hu
  constructor <;> norm_num only [refinedMassRatio, refinedMassScale] <;> linarith only [hl, hu]

/-- The first knot supplies the exponential prefactor for every cell.
The endpoints here round the separately certified rational enclosure. -/
private theorem refined_mass_exp_contains :
    refinedMassExp.Contains refinedMassScale (Real.exp (13 / 4)) := by
  have hk : -refinedConvKnot 0 / 2 = (13 / 4 : ℝ) := by
    norm_num only [refinedConvKnot, Nat.cast_zero]
  obtain ⟨hl, hu⟩ := refined_base_weight_bounds 0
  rw [hk] at hl hu
  have h₀ : (refinedMassExp.lower : ℚ) / refinedMassScale ≤ refinedBaseWeightLower 0 := by
    decide +kernel
  have h₁ : refinedBaseWeightUpper 0 ≤ (refinedMassExp.upper : ℚ) / refinedMassScale := by
    decide +kernel
  have hlo : (refinedMassExp.lower : ℝ) / refinedMassScale ≤ (refinedBaseWeightLower 0 : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_intCast] using (Rat.cast_le (K := ℝ)).mpr h₀
  have hup : (refinedBaseWeightUpper 0 : ℝ) ≤ (refinedMassExp.upper : ℝ) / refinedMassScale := by
    simpa only [Rat.cast_div, Rat.cast_intCast] using (Rat.cast_le (K := ℝ)).mpr h₁
  exact ⟨hlo.trans hl, hu.trans hup⟩

/-- Evaluate a block of the actual refined mass grid with the fixed
moment intervals and the geometric ratio from Appendix A. -/
def refinedMassGridBlock (start len : ℕ) (acc : Analysis.IntegerInterval) :
    Analysis.IntegerInterval :=
  refinedMassBlock refinedMassScale refinedMassRatio
    (refinedMassRow refinedMassMomentA refinedMassMomentB refinedMassMomentC refinedMassMomentD)
    start len acc

/-- Compose consecutive blocks of the refined mass grid from right to left. -/
theorem refined_mass_grid_block_append (start m n : ℕ) (acc : Analysis.IntegerInterval) :
    refinedMassGridBlock start (m + n) acc =
      refinedMassGridBlock start m (refinedMassGridBlock (start + m) n acc) :=
  refined_mass_block_append _ _ _ start m n acc

/-- The concrete fixed-point Horner evaluation before applying the final
grid and height denominator. -/
def refinedMassFixedInterval : Analysis.IntegerInterval :=
  Analysis.roundedProduct refinedMassScale refinedMassExp (refinedMassGridBlock 0 578560 ⟨0, 0⟩)

/-- The concrete interval's lower endpoint bounds the sum of all coarse
cell integrals before adding the selected-cell refinements. -/
private theorem refined_mass_fixed_sum_lower :
    (refinedMassFixedInterval.lower : ℝ) / refinedMassScale / (18 * 10240 ^ 2 * (10 ^ 15) ^ 2) ≤
      (∑ j ∈ Finset.range 66560, refinedBaseCell true j) +
        ∑ j ∈ Finset.range 512000, refinedBaseCell false (66560 + j) :=
  refined_mass_horner_sum_lower (by decide +kernel) mass_moment_a mass_moment_b mass_moment_c
    mass_moment_d refined_mass_ratio_contains refined_mass_exp_contains

/-- The concrete interval's lower endpoint certifies the unshifted coarse
mass once the integer interval evaluation has been checked. -/
theorem refined_mass_fixed_lower :
    (refinedMassFixedInterval.lower : ℝ) / refinedMassScale / (18 * 10240 ^ 2 * (10 ^ 15) ^ 2) ≤
      splineTranslatedMass (fun u ↦ ∫ t : ℝ, refinedSplineLinear t * refinedSplineLinear (u - t))
        (-13 / 2) 50 0 :=
  refined_mass_fixed_sum_lower.trans refined_base_mass_lower

/-- Add the exact-rational certificate for the selected refinements to
the concrete Horner lower endpoint for the coarse envelope. -/
theorem refined_mass_fixed_add_gain :
    (refinedMassFixedInterval.lower : ℝ) / refinedMassScale / (18 * 10240 ^ 2 * (10 ^ 15) ^ 2) +
        (refinedSplineMassGain : ℝ) ≤
      splineTranslatedMass (fun u ↦ ∫ t : ℝ, refinedSplineLinear t * refinedSplineLinear (u - t))
        (-13 / 2) 50 0 :=
  (add_le_add refined_mass_fixed_sum_lower
        (refined_spline_mass_gain_le.trans refined_spline_gain_le_actual)).trans
    refined_base_mass_add_gain

/-- The fixed-point integer lower endpoint and the squared norm upper
bound suffice for the coarse mass ratio of Appendix A. -/
theorem refined_coarse_ratio_lower {N : ℝ}
    (hN : N ≤ 10937248049524429650639079311813681 / 5120000000000000000000000000000000)
    (hI :
      51723523545312997465139082311149135573165037202879513383892016714214039770393059 ≤
        refinedMassFixedInterval.lower) :
    1.2828550359261136745165261 * N <
      splineTranslatedMass (fun u ↦ ∫ t : ℝ, refinedSplineLinear t * refinedSplineLinear (u - t))
        (-13 / 2) 50 0 := by
  have h := (Int.cast_le (R := ℝ)).mpr hI
  calc
    _ ≤
        1.2828550359261136745165261 *
          (10937248049524429650639079311813681 / 5120000000000000000000000000000000) :=
      mul_le_mul_of_nonneg_left hN (by norm_num only)
    _ <
        (51723523545312997465139082311149135573165037202879513383892016714214039770393059 : ℝ) /
          refinedMassScale /
          (18 * 10240 ^ 2 * (10 ^ 15) ^ 2) :=
      by norm_num only [refinedMassScale, Int.cast_pow, Int.cast_ofNat]
    _ ≤ _ :=
      (div_le_div_of_nonneg_right
            (div_le_div_of_nonneg_right h
              (by norm_num only [refinedMassScale, Int.cast_pow, Int.cast_ofNat]))
            (by norm_num only)).trans
        refined_mass_fixed_lower

end PseudoPrime.PrimeTestBounds.MillerRabin
