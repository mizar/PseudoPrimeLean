/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.PackedLaneMask
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedConvolutionWindow
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedConvolutionWindow
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineHeightBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Polynomials for the signed spline convolution -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The signed interior samples in increasing index order. -/
def refinedSamplePoly : Polynomial ℤ :=
  Polynomial.ofFn 289279 (fun i : Fin 289279 ↦ refinedSplineSample (i.val + 1))

/-- A sample coefficient within the interior range is the corresponding knot height. -/
theorem refined_sample_poly_coeff {i : ℕ} (hi : i < 289279) :
    refinedSamplePoly.coeff i = refinedSplineSample (i + 1) :=
  Polynomial.ofFn_coeff_eq_val_of_lt _ hi

/-- The sample polynomial is zero outside the interior range. -/
theorem refined_sample_poly_coeff_zero {i : ℕ} (hi : 289279 ≤ i) : refinedSamplePoly.coeff i = 0 :=
  Polynomial.ofFn_coeff_eq_zero_of_ge _ hi

/-- All sample terms have degree strictly less than the number of interior knots. -/
theorem refined_sample_poly_degree : refinedSamplePoly.natDegree < 289279 :=
  Polynomial.ofFn_natDegree_lt (by decide) _

/-- Squaring the signed sample polynomial gives the signed spline convolution coefficients. -/
theorem refined_sample_poly_square_coeff (j : ℕ) :
    (refinedSamplePoly ^ 2).coeff j = refinedSplineConvCoeff j := by
  let s := Finset.Icc (j - 289278) (min j 289278)
  have hsub : s ⊆ Finset.range (j + 1) := by
    intro i hi
    apply Finset.mem_range.mpr
    exact Nat.lt_succ_of_le ((Finset.mem_Icc.mp hi).2.trans (min_le_left _ _))
  have hzero (i : ℕ) (hi : i ∈ Finset.range (j + 1)) (his : i ∉ s) :
    refinedSamplePoly.coeff i * refinedSamplePoly.coeff (j - i) = 0 := by
    by_cases h : i < 289279
    · have hj : 289279 ≤ j - i := by
        refine Nat.le_of_not_gt (fun hn ↦ his ?_)
        refine
          Finset.mem_Icc.mpr
            ⟨?_, le_min (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) (Nat.le_of_lt_succ h)⟩
        have hji : j ≤ 289278 + i :=
          (Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).ge.trans
            (Nat.add_le_add_right (Nat.le_of_lt_succ hn) _)
        exact (Nat.sub_le_iff_le_add).mpr (hji.trans_eq (Nat.add_comm _ _))
      rw [refined_sample_poly_coeff_zero hj, mul_zero]
    · rw [refined_sample_poly_coeff_zero (Nat.le_of_not_gt h), zero_mul]
  rw [pow_two, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ←
    Finset.sum_subset hsub hzero]
  refine Finset.sum_congr rfl (fun i hi ↦ ?_)
  have hI := Finset.mem_Icc.mp hi
  have hr := hI.2.trans (min_le_right _ _)
  have hl : j - i ≤ 289278 :=
    (Nat.sub_le_iff_le_add).mpr (by simpa only [Nat.add_comm] using (Nat.sub_le_iff_le_add.mp hI.1))
  rw [refined_sample_poly_coeff (Nat.lt_succ_of_le hr),
    refined_sample_poly_coeff (Nat.lt_succ_of_le hl)]

/-- The guard offset used to pack the original signed sample heights. -/
private theorem lifted_sample_nonneg (i : ℕ) :
    0 ≤ 2000000000000000 + refinedSplineSample (i + 1) := by
  have h := (abs_le.mp (refined_spline_sample_coarse (i + 1))).1
  have hn : 0 ≤ refinedSplineSample (i + 1) + 2000000000000000 := neg_le_iff_add_nonneg.mp h
  simpa only [add_comm] using hn

/-- Removing the packed sample offset gives the evaluation of the signed sample polynomial. -/
theorem refined_sample_eval_eq :
    refinedSamplePoly.eval (2 ^ 128) =
      (refinedBinaryInput : ℤ) - 2000000000000000 * (laneRepunit 289279 : ℤ) := by
  have h :=
    signed_poly_pack_eval refinedSamplePoly (g := 2000000000000000) refined_sample_poly_degree
      (fun i hi ↦ by
        rw [refined_sample_poly_coeff hi]
        exact lifted_sample_nonneg i)
  have h' :
    (refinedBinaryInput : ℤ) =
      refinedSamplePoly.eval (2 ^ 128) + 2000000000000000 * (laneRepunit 289279 : ℤ) := by
    rw [refined_binary_input_eq_interval, refinedPackInterval]
    simpa only [Nat.zero_add, refined_sample_poly_coeff (Fin.isLt _), add_comm] using h
  exact eq_sub_of_add_eq h'.symm

/-- The product of the unsigned input minus both offset terms evaluates the signed square. -/
theorem refined_centered_eq {word square : ℕ} (hword : refinedBinaryInput = word)
    (hsq : word ^ 2 = square) :
    let r := laneRepunit 289279
    ((square + 2000000000000000 ^ 2 * (r * r) - 2 * 2000000000000000 * (word * r) : ℕ) : ℤ) =
      (refinedSamplePoly ^ 2).eval (2 ^ 128) := by
  dsimp only
  have hx : (square : ℤ) = (word : ℤ) ^ 2 := by exact_mod_cast hsq.symm
  have h := refined_sample_eval_eq
  rw [hword] at h
  have he :
    (square : ℤ) + 2000000000000000 ^ 2 * ((laneRepunit 289279 : ℤ) * (laneRepunit 289279 : ℤ)) -
        2 * 2000000000000000 * ((word : ℤ) * (laneRepunit 289279 : ℤ)) =
      (refinedSamplePoly.eval (2 ^ 128)) ^ 2 := by
    rw [h, hx]
    ring
  have hn :
    0 ≤
      (square : ℤ) + 2000000000000000 ^ 2 * ((laneRepunit 289279 : ℤ) * (laneRepunit 289279 : ℤ)) -
        2 * 2000000000000000 * ((word : ℤ) * (laneRepunit 289279 : ℤ)) :=
    he.symm ▸ sq_nonneg _
  rw [Nat.cast_sub (by exact_mod_cast sub_nonneg.mp hn)]
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Polynomial.eval_pow] using
    he

/-- The signed square stores one coefficient per original convolution index. -/
theorem refined_sample_square_degree : (refinedSamplePoly ^ 2).natDegree ≤ 578556 :=
  Polynomial.natDegree_pow_le_of_le 2 (Nat.le_of_lt_succ refined_sample_poly_degree)

/-- Multiplying by `(X-1)^2` shifts the forward second differences two positions. -/
noncomputable def refinedSecondDiffPoly : Polynomial ℤ :=
  (Polynomial.X - 1) ^ 2 * refinedSamplePoly ^ 2

/-- The second-difference polynomial fits with two extra guard lanes. -/
theorem refined_second_diff_degree : refinedSecondDiffPoly.natDegree ≤ 578558 := by
  have hX : (Polynomial.X - (1 : Polynomial ℤ)).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans
      (by rw [Polynomial.natDegree_X, Polynomial.natDegree_one, max_eq_left (by decide : 0 ≤ 1)])
  exact
    Polynomial.natDegree_mul_le.trans
      (Nat.add_le_add (Polynomial.natDegree_pow_le_of_le 2 hX) refined_sample_square_degree)

/-- The initial indices use zero coefficients before the convolution starts. -/
theorem refined_second_diff_coeff_eq (i : ℕ) :
    refinedSecondDiffPoly.coeff i =
      (if 2 ≤ i then refinedSplineConvCoeff (i - 2) else 0) -
          2 * (if 1 ≤ i then refinedSplineConvCoeff (i - 1) else 0) +
        refinedSplineConvCoeff i := by
  let p := refinedSamplePoly ^ 2
  have he :
    refinedSecondDiffPoly = Polynomial.X ^ 2 * p - Polynomial.C 2 * (Polynomial.X ^ 1 * p) + p := by
    change
      (Polynomial.X - 1) ^ 2 * p =
        Polynomial.X ^ 2 * p - Polynomial.C ((1 : ℤ) + 1) * (Polynomial.X ^ 1 * p) + p
    rw [map_add, map_one]
    ring
  rw [he, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul']
  simp only [p, refined_sample_poly_square_coeff]

/-- An interior second difference uses three consecutive convolution terms. -/
theorem refined_second_diff_coeff (j : ℕ) :
    refinedSecondDiffPoly.coeff (j + 2) =
      refinedSplineConvCoeff j - 2 * refinedSplineConvCoeff (j + 1) +
        refinedSplineConvCoeff (j + 2) := by
  rw [refined_second_diff_coeff_eq, ite_eq_left (Nat.le_add_left 2 j),
    ite_eq_left ((by decide : 1 ≤ 2).trans (Nat.le_add_left 2 j)), Nat.add_sub_cancel]
  rfl

/-- All second differences fit below the guard bit in absolute value. -/
theorem refined_second_diff_bound (i : ℕ) :
    |refinedSecondDiffPoly.coeff i| ≤ 4628464000000000000000000000000000000 := by
  have hinter (k : ℕ) :
    |if k ≤ i then refinedSplineConvCoeff (i - k) else 0| ≤
      1157116000000000000000000000000000000 := by
    by_cases h : k ≤ i
    · rw [ite_eq_left h]
      exact refined_conv_coeff_coarse _
    · rw [ite_eq_right h, abs_zero]
      decide
  have ha := abs_le.mp (hinter 2)
  have hb := abs_le.mp (hinter 1)
  have hc := abs_le.mp (refined_conv_coeff_coarse i)
  rw [refined_second_diff_coeff_eq, abs_le]
  constructor <;> linarith only [ha.1, ha.2, hb.1, hb.2, hc.1, hc.2]

end PseudoPrime.PrimeTestBounds.MillerRabin
