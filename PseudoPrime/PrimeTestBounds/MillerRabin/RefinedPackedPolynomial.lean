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

/-- Above degree `n` the coefficients vanish. If `i ≤ j` is outside the interval where both
indices can be at most `n`, one factor in the coefficient product is therefore zero. -/
private theorem coeff_mul_off_support (p : Polynomial ℤ) {n j i : ℕ}
    (hz : ∀ {k : ℕ}, n + 1 ≤ k → p.coeff k = 0) (hi : i ∈ Finset.range (j + 1))
    (ho : i ∉ Finset.Icc (j - n) (min j n)) : p.coeff i * p.coeff (j - i) = 0 := by
  by_cases h : i ≤ n
  · have hj : n < j - i :=
      lt_of_not_ge fun hji ↦
        ho
          (Finset.mem_Icc.mpr
            ⟨tsub_le_iff_tsub_le.mpr hji, le_min (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) h⟩)
    rw [hz hj, mul_zero]
  · rw [hz (lt_of_not_ge h), zero_mul]

/-- If the coefficients of a polynomial are given by `f` through degree `n` and vanish above
`n`, the coefficient of its square is the convolution over the common support. Restrict the
coefficient sum before inserting the spline's degree bound. -/
private theorem square_coeff_of_support (p : Polynomial ℤ) (n j : ℕ) (f : ℕ → ℤ)
    (hc : ∀ {i : ℕ}, i < n + 1 → p.coeff i = f i) (hz : ∀ {i : ℕ}, n + 1 ≤ i → p.coeff i = 0) :
    (p ^ 2).coeff j = ∑ i ∈ Finset.Icc (j - n) (min j n), f i * f (j - i) := by
  have hsub : Finset.Icc (j - n) (min j n) ⊆ Finset.range (j + 1) := fun _ hi ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.mem_Icc.mp hi).2.trans (min_le_left _ _)))
  rw [pow_two, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ←
    Finset.sum_subset hsub (fun _ hi ho ↦ coeff_mul_off_support p hz hi ho)]
  refine Finset.sum_congr rfl (fun i hi ↦ ?_)
  obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp hi
  rw [hc (Nat.lt_succ_of_le (hr.trans (min_le_right _ _))),
    hc (Nat.lt_succ_of_le (tsub_le_iff_tsub_le.mp hl))]

/-- Squaring the signed sample polynomial gives the signed spline convolution coefficients.
Specialize the support bound only after proving the identity, so kernel replay does not need
to expand the sample range. -/
theorem refined_sample_poly_square_coeff (j : ℕ) :
    (refinedSamplePoly ^ 2).coeff j = refinedSplineConvCoeff j := by
  exact
    square_coeff_of_support refinedSamplePoly 289278 j (fun i ↦ refinedSplineSample (i + 1))
      refined_sample_poly_coeff refined_sample_poly_coeff_zero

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
