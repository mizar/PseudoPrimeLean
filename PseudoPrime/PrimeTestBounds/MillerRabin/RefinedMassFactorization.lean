/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineMomentBounds
public import PseudoPrime.PrimeTestBounds.MillerRabin.SplineTailComparison
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

/-! # Factorization of the coarse weighted spline mass -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Group a weighted pair sum by its first index on a fixed diagonal. -/
private theorem convolution_fiber {R : Type*} [CommSemiring R] (f : ℕ → R) (x : R) (N k : ℕ) :
    (∑ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun p ↦ p.1 + p.2 = k),
        (f p.1 * x ^ p.1) * (f p.2 * x ^ p.2)) =
      (∑ i ∈ Finset.Icc (k - N) (min k N), f i * f (k - i) * x ^ k) := by
  have hmem {a b : ℕ}
    (hp : (a, b) ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun p ↦ p.1 + p.2 = k)) :
    a ≤ N ∧ b ≤ N ∧ a + b = k := by
    rcases Finset.mem_filter.mp hp with ⟨hp, hk⟩
    rcases Finset.mem_product.mp hp with ⟨ha, hb⟩
    exact
      ⟨Nat.le_of_lt_succ (Finset.mem_range.mp ha), Nat.le_of_lt_succ (Finset.mem_range.mp hb), hk⟩
  refine Finset.sum_bij (fun p _ ↦ p.1) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    rcases hmem hp with ⟨ha, hb, rfl⟩
    refine Finset.mem_Icc.mpr ⟨?_, le_min (Nat.le_add_right _ _) ha⟩
    exact Nat.sub_le_iff_le_add.mpr (Nat.add_le_add_left hb a)
  · rintro ⟨a, b⟩ hp ⟨c, d⟩ hq h
    have hab := (hmem hp).2.2
    have hcd := (hmem hq).2.2
    change a = c at h
    subst c
    exact congrArg (Prod.mk a) (Nat.add_left_cancel (hab.trans hcd.symm))
  · intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨hlo, hhi⟩
    refine ⟨(i, k - i), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩, rfl⟩
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hhi.trans (min_le_right k N)))
    · exact
        Finset.mem_range.mpr
          (Nat.lt_succ_of_le
            (Nat.sub_le_iff_le_add.mpr
              ((Nat.sub_le_iff_le_add.mp hlo).trans_eq (Nat.add_comm i N))))
    · exact Nat.add_sub_of_le (hhi.trans (min_le_left k N))
  · rintro ⟨a, b⟩ hp
    have hk := (hmem hp).2.2
    subst k
    simp only [Nat.add_sub_cancel_left, pow_add]
    exact mul_mul_mul_comm _ _ _ _

/-- Regroup the two finite weighted sums along the convolution diagonals. -/
private theorem weighted_conv_eq {R : Type*} [CommSemiring R] (f : ℕ → R) (x : R) (N : ℕ) :
    (∑ k ∈ Finset.range (N + N + 1),
        (∑ i ∈ Finset.Icc (k - N) (min k N), f i * f (k - i)) * x ^ k) =
      (∑ i ∈ Finset.range (N + 1), f i * x ^ i) ^ 2 := by
  have hmaps (p : ℕ × ℕ) (hp : p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1)) :
    p.1 + p.2 ∈ Finset.range (N + N + 1) := by
    rcases Finset.mem_product.mp hp with ⟨h₁, h₂⟩
    exact
      Finset.mem_range.mpr
        (Nat.lt_succ_of_le
          (Nat.add_le_add (Nat.le_of_lt_succ (Finset.mem_range.mp h₁))
            (Nat.le_of_lt_succ (Finset.mem_range.mp h₂))))
  rw [pow_two, Finset.sum_mul_sum, ← Finset.sum_product']
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ ↦ p.1 + p.2) hmaps]
  exact Finset.sum_congr rfl (fun k _ ↦ by rw [Finset.sum_mul, convolution_fiber])

public section

/-- At any geometric weight, summing all signed convolution coefficients
agrees with squaring the corresponding weighted sample sum. -/
theorem refined_weighted_conv_eq {R : Type*} [CommRing R] (x : R) :
    (∑ k ∈ Finset.range 578557, (refinedSplineConvCoeff k : R) * x ^ k) =
      (∑ i ∈ Finset.range 289279, (refinedSplineSample (i + 1) : R) * x ^ i) ^ 2 := by
  simpa only [refinedSplineConvCoeff, Int.cast_sum, Int.cast_mul] using
    (weighted_conv_eq (fun i ↦ (refinedSplineSample (i + 1) : R)) x 289278)

/-- Inserting zeros ahead of a supported coefficient sequence multiplies
its geometric sum by the corresponding power of the weight. -/
private theorem sum_padded_coeff {R : Type*} [CommSemiring R] (f : ℕ → R) (x : R) (n l r : ℕ)
    (hzero : ∀ k, n ≤ k → f k = 0) :
    (∑ j ∈ Finset.range (l + n + r), (if j < l then 0 else f (j - l)) * x ^ j) =
      x ^ l * (∑ j ∈ Finset.range n, f j * x ^ j) := by
  rw [Nat.add_assoc, Finset.sum_range_add]
  have hlead : (∑ j ∈ Finset.range l, (if j < l then 0 else f (j - l)) * x ^ j) = 0 :=
    Finset.sum_eq_zero (fun j hj ↦ by rw [ite_eq_left (Finset.mem_range.mp hj), zero_mul])
  rw [hlead, zero_add, Finset.sum_range_add, Finset.mul_sum]
  have hterm (j : ℕ) :
    (if l + j < l then 0 else f (l + j - l)) * x ^ (l + j) = x ^ l * (f j * x ^ j) := by
    rw [ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right l j)), Nat.add_sub_cancel_left, pow_add]
    ac_rfl
  have htrail :
    (∑ j ∈ Finset.range r,
        (if l + (n + j) < l then 0 else f (l + (n + j) - l)) * x ^ (l + (n + j))) =
      0 :=
    Finset.sum_eq_zero (fun j _ ↦ by rw [hterm, hzero _ (Nat.le_add_right n j), zero_mul, mul_zero])
  rw [htrail, add_zero]
  exact Finset.sum_congr rfl (fun j _ ↦ hterm j)

/-- The convolution of the interior samples has zero coefficients past degree 578556. -/
private theorem refined_conv_coeff_zero {k : ℕ} (hk : 578557 ≤ k) :
    refinedSplineConvCoeff k = 0 := by
  have h : 289278 < k - 289278 := by
    rw [Nat.lt_sub_iff_add_lt]
    exact hk
  rw [refinedSplineConvCoeff, Finset.Icc_eq_empty_of_lt ((min_le_right k 289278).trans_lt h),
    Finset.sum_empty]

/-- Shifting the padded coefficient word by up to three columns gives the
same one-dimensional sample sum squared, with the shift in the prefactor. -/
theorem refined_weighted_padded_eq {R : Type*} [CommRing R] (x : R) {i : ℕ} (hi : i ≤ 3) :
    (∑ j ∈ Finset.range 578560,
        ((if j + i < 3 then 0 else refinedSplineConvCoeff (j + i - 3)) : R) * x ^ j) =
      x ^ (3 - i) * (∑ j ∈ Finset.range 289279, (refinedSplineSample (j + 1) : R) * x ^ j) ^ 2 := by
  let f (j : ℕ) := (refinedSplineConvCoeff j : R)
  have hzero (k : ℕ) (hk : 578557 ≤ k) : f k = 0 := by
    simp only [f, refined_conv_coeff_zero hk, Int.cast_zero]
  have hlen : 3 - i + 578557 + i = 578560 := by rw [Nat.add_right_comm, Nat.sub_add_cancel hi]
  rw [← refined_weighted_conv_eq]
  have h := sum_padded_coeff f x 578557 (3 - i) i hzero
  rw [hlen] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro j _
  have hlt : j + i < 3 ↔ j < 3 - i := by rw [← Nat.lt_sub_iff_add_lt]
  have hsub : j + i - 3 = j - (3 - i) := by
    calc
      _ = j + i - (3 - i + i) := congrArg (fun k ↦ j + i - k) (Nat.sub_add_cancel hi).symm
      _ = _ := Nat.add_sub_add_right j i (3 - i)
  simp only [hlt, hsub, f]

/-- The geometric sum of a linear moment of all four Bernstein controls
factors into a cubic multiplier and the square of the weighted sample sum. -/
theorem refined_weighted_controls_eq {R : Type*} [CommRing R] (x A B C D : R) :
    (∑ j ∈ Finset.range 578560, (let (a, b, c, d) := refinedSplineControls j;
      (a : R) * A + (b : R) * B + (c : R) * C + (d : R) * D) * x ^ j) =
      (A * (x ^ 3 + 4 * x ^ 2 + x) + B * (4 * x ^ 2 + 2 * x) +
        C * (2 * x ^ 2 + 4 * x) + D * (x ^ 2 + 4 * x + 1)) *
      (∑ j ∈ Finset.range 289279, (refinedSplineSample (j + 1) : R) * x ^ j) ^ 2 := by
  let coeff (j i : ℕ) : R :=
    ((if j + i < 3 then 0 else refinedSplineConvCoeff (j + i - 3)) : R)
  have hrow (j : ℕ) :
      (let (a, b, c, d) := refinedSplineControls j;
        (a : R) * A + (b : R) * B + (c : R) * C + (d : R) * D) =
        A * coeff j 0 + (4 * A + 4 * B + 2 * C + D) * coeff j 1 +
          (A + 2 * B + 4 * C + 4 * D) * coeff j 2 + D * coeff j 3 := by
    rw [refined_spline_controls_eq]
    simp only [coeff, Nat.add_zero, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
      Int.cast_ite, Int.cast_zero]
    ring
  simp only [hrow, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [coeff, refined_weighted_padded_eq x (by decide : (0 : ℕ) ≤ 3),
    refined_weighted_padded_eq x (by decide : (1 : ℕ) ≤ 3),
    refined_weighted_padded_eq x (by decide : (2 : ℕ) ≤ 3),
    refined_weighted_padded_eq x (by decide : (3 : ℕ) ≤ 3)]
  generalize (∑ j ∈ Finset.range 289279, (refinedSplineSample (j + 1) : R) * x ^ j) = v
  ring

/-- The unmodified full-grid Laplace mass computed from the weighted sample sum.
The common Bernstein moments supply the prefactor for the geometric weight. -/
noncomputable def refinedUnclippedMass : ℝ :=
  let x := Real.exp (-(1 / 20480 : ℝ))
  Real.exp (13 / 4) / (6 * 10240 ^ 2 * (10 ^ 15) ^ 2) *
    ((refinedWeightedMoment 0 * (x ^ 3 + 4 * x ^ 2 + x) +
        refinedWeightedMoment 1 * (4 * x ^ 2 + 2 * x) +
        refinedWeightedMoment 2 * (2 * x ^ 2 + 4 * x) +
        refinedWeightedMoment 3 * (x ^ 2 + 4 * x + 1)) *
      (∑ j ∈ Finset.range 289279, (refinedSplineSample (j + 1) : ℝ) * x ^ j) ^ 2)

/-- The unmodified mass of all cells is the weighted convolution factorization. -/
theorem refined_unclipped_mass_eq :
    (∑ j ∈ Finset.range 578560, refinedBaseCell false j) = refinedUnclippedMass := by
  let x := Real.exp (-(1 / 20480 : ℝ))
  let weight (j : ℕ) : ℝ :=
    let (a, b, c, d) := refinedSplineControls j
    (a : ℝ) * refinedWeightedMoment 0 + (b : ℝ) * refinedWeightedMoment 1 +
      (c : ℝ) * refinedWeightedMoment 2 +
      (d : ℝ) * refinedWeightedMoment 3
  have h (j : ℕ) :
    refinedBaseCell false j =
      Real.exp (13 / 4) / (6 * 10240 ^ 2 * (10 ^ 15) ^ 2) * (weight j * x ^ j) := by
    rw [refined_base_cell_eval, refined_base_moments_eq, refined_conv_knot_exp]
    unfold weight x
    rcases refinedSplineControls j with ⟨a, b, c, d⟩
    simp only [Bool.false_eq_true, ite_false, div_eq_mul_inv]
    ring
  simp only [h, ← Finset.mul_sum]
  unfold weight refinedUnclippedMass x
  rw [refined_weighted_controls_eq]

/-- The coarse clipped mass differs from the factorized full mass only
on the negative part of the convolution grid. -/
theorem refined_coarse_mass_factorized :
    (∑ j ∈ Finset.range 66560, refinedBaseCell true j) +
        (∑ j ∈ Finset.range 512000, refinedBaseCell false (66560 + j)) =
      refinedUnclippedMass -
        ∑ j ∈ Finset.range 66560, (refinedBaseCell false j - refinedBaseCell true j) := by
  rw [← refined_unclipped_mass_eq, show 578560 = 66560 + 512000 from rfl, Finset.sum_range_add,
    Finset.sum_sub_distrib]
  ring

/-- A lower bound for the sample factorization and an upper bound for
the clipping correction suffice for the untranslated mass with refinements. -/
theorem refined_mass_gain_of_factors {lower correction : ℝ} (hbase : lower ≤ refinedUnclippedMass)
    (hclip :
      (∑ j ∈ Finset.range 66560, (refinedBaseCell false j - refinedBaseCell true j)) ≤ correction) :
    lower - correction + (refinedSplineMassGain : ℝ) ≤
      splineTranslatedMass (fun u ↦ ∫ t : ℝ, refinedSplineLinear t * refinedSplineLinear (u - t))
        (-13 / 2) 50 0 := by
  have hmass := (sub_le_sub hbase hclip).trans_eq refined_coarse_mass_factorized.symm
  have hgain := refined_spline_mass_gain_le.trans refined_spline_gain_le_actual
  exact (add_le_add hmass hgain).trans refined_base_mass_add_gain

end

end PseudoPrime.PrimeTestBounds.MillerRabin
