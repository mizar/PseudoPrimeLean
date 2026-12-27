/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.PackedConvolution
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineHeightBounds
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSamples
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-! # Recover signed spline coefficients from a carry-free square -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A bound on the entries bounds every coefficient of their polynomial. -/
theorem packed_ofFn_coeff_le {n M : ℕ} (f : Fin n → ℕ) (hf : ∀ i, f i ≤ M) (j : ℕ) :
    (Polynomial.ofFn n f).coeff j ≤ M := by
  by_cases hj : j < n
  · rw [Polynomial.ofFn_coeff_eq_val_of_lt f hj]
    exact hf _
  · rw [Polynomial.ofFn_coeff_eq_zero_of_ge f (Nat.le_of_not_gt hj)]
    exact Nat.zero_le _

/-- Each coefficient of the packed product is bounded by the length of
its antidiagonal times the product of the two entry bounds. -/
theorem packed_mul_coeff_le {n r M N : ℕ} (f : Fin n → ℕ) (g : Fin r → ℕ) (hf : ∀ i, f i ≤ M)
    (hg : ∀ i, g i ≤ N) (j : ℕ) :
    (Polynomial.ofFn n f * Polynomial.ofFn r g).coeff j ≤ (j + 1) * (M * N) := by
  rw [Polynomial.coeff_mul]
  calc
    _ ≤ ∑ _ ∈ Finset.antidiagonal j, M * N :=
      Finset.sum_le_sum fun ij _ ↦
        Nat.mul_le_mul (packed_ofFn_coeff_le f hf ij.1) (packed_ofFn_coeff_le g hg ij.2)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.Nat.card_antidiagonal, Nat.cast_id]

/-- Shift the signed spline samples into the natural numbers for packing. -/
def refinedShiftedSample (i : Fin 289279) : ℕ :=
  (refinedSplineSample (i.val + 1) + 2000000000000000).toNat

/-- The chosen offset makes the entries nonnegative and bounded by twice
the offset. -/
theorem refined_shifted_sample_le (i : Fin 289279) : refinedShiftedSample i ≤ 4000000000000000 := by
  have h := (abs_le.mp (refined_spline_sample_coarse (i.val + 1))).2
  exact Int.toNat_le.mpr (Int.add_le_add_right h 2000000000000000)

/-- For `n + 1` digits bounded by `M`, a base larger than `(n + n + 1) * (M * M)` rules
out carries in their square. Bound its degree and coefficients before specializing the
vector length, so kernel replay never has to unfold the concrete digit list. -/
private theorem packed_square_digit {n M b : ℕ} (f : Fin (n + 1) → ℕ) (hf : ∀ i, f i ≤ M)
    (hb : (n + n + 1) * (M * M) < b) (j : ℕ) (hj : j < n + n + 1) :
    (Nat.ofDigits b (List.ofFn f)) ^ 2 / b ^ j % b = (Polynomial.ofFn (n + 1) f ^ 2).coeff j := by
  let p := Polynomial.ofFn (n + 1) f
  have h : p.natDegree ≤ n := Nat.le_of_lt_succ (Polynomial.ofFn_natDegree_lt (Nat.succ_pos n) f)
  have hd : (p * p).natDegree < n + n + 1 :=
    Nat.lt_succ_of_le (Polynomial.natDegree_mul_le.trans (Nat.add_le_add h h))
  have hc (i : ℕ) (hi : i < n + n + 1) : (p * p).coeff i < b :=
    (packed_mul_coeff_le f f hf hf i).trans_lt ((Nat.mul_le_mul_right _ hi).trans_lt hb)
  rw [pow_two, pow_two, packed_ofFn_eval]
  exact packed_poly_mul_coeff (Nat.zero_lt_of_lt hb) p p hd hc hj

/-- If the base exceeds the largest possible antidiagonal sum, the square has no carries.
Each digit below 578557 is the corresponding polynomial coefficient. The degree bound and
the shifted sample bound apply to both the decimal and the binary encoding. -/
private theorem refined_shifted_digit {b : ℕ}
    (hb : 578557 * (4000000000000000 * 4000000000000000) < b) (j : ℕ) (hj : j < 578557) :
    (Nat.ofDigits b (List.ofFn refinedShiftedSample)) ^ 2 / b ^ j % b =
      (Polynomial.ofFn 289279 refinedShiftedSample ^ 2).coeff j := by
  exact packed_square_digit (n := 289278) refinedShiftedSample refined_shifted_sample_le hb j hj

/-- The concrete shifted sample vector can be squared without carrying
between digits in base ten to the fortieth power. -/
theorem refined_shifted_pack_square :
    ∀ j < 578557,
      (Nat.ofDigits (10 ^ 40) (List.ofFn refinedShiftedSample)) ^ 2 / (10 ^ 40) ^ j % (10 ^ 40) =
        (Polynomial.ofFn 289279 refinedShiftedSample ^ 2).coeff j := by
  exact refined_shifted_digit (by decide)

/-- The signed correction for the two offsets in each summand of the
convolution coefficient. -/
def refinedPackCorrection (j : ℕ) : ℤ :=
  ∑ i ∈ Finset.Icc (j - 289278) (min j 289278),
    (2000000000000000 * (refinedSplineSample (i + 1) + refinedSplineSample (j - i + 1)) +
      2000000000000000 ^ 2)

/-- Above degree `n` the coefficients vanish. If `i ≤ j` is outside the interval where both
indices can be at most `n`, one factor in the coefficient product is therefore zero. -/
private theorem coeff_mul_off_support {R : Type*} [Semiring R] (p : Polynomial R) {n j i : ℕ}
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
private theorem square_coeff_of_support {R : Type*} [Semiring R] (p : Polynomial R) (n j : ℕ)
    (f : ℕ → R) (hc : ∀ {i : ℕ}, i < n + 1 → p.coeff i = f i)
    (hz : ∀ {i : ℕ}, n + 1 ≤ i → p.coeff i = 0) :
    (p ^ 2).coeff j = ∑ i ∈ Finset.Icc (j - n) (min j n), f i * f (j - i) := by
  have hsub : Finset.Icc (j - n) (min j n) ⊆ Finset.range (j + 1) := fun _ hi ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.mem_Icc.mp hi).2.trans (min_le_left _ _)))
  rw [pow_two, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ←
    Finset.sum_subset hsub (fun _ hi ho ↦ coeff_mul_off_support p hz hi ho)]
  refine Finset.sum_congr rfl (fun i hi ↦ ?_)
  obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp hi
  rw [hc (Nat.lt_succ_of_le (hr.trans (min_le_right _ _))),
    hc (Nat.lt_succ_of_le (tsub_le_iff_tsub_le.mp hl))]

/-- If the offset `a` makes every sample `f i` nonnegative, the original convolution
is the coefficient of the shifted square minus the linear and constant terms in `a`.
Compute this identity with a symbolic degree bound before inserting the spline length. -/
private theorem shifted_square_sum (n j : ℕ) (f : ℕ → ℤ) (a : ℤ) (hf : ∀ i, 0 ≤ f i + a) :
    (∑ i ∈ Finset.Icc (j - n) (min j n), f i * f (j - i)) =
      (((Polynomial.ofFn (n + 1) (fun i ↦ (f i.val + a).toNat)) ^ 2).coeff j : ℤ) -
        ∑ i ∈ Finset.Icc (j - n) (min j n), (a * (f i + f (j - i)) + a ^ 2) := by
  let g := fun i ↦ (f i + a).toNat
  let v : Fin (n + 1) → ℕ := fun i ↦ g i.val
  have hsq :=
    square_coeff_of_support (Polynomial.ofFn (n + 1) v) n j g
      (fun hi ↦ Polynomial.ofFn_coeff_eq_val_of_lt v hi)
      (fun hi ↦ Polynomial.ofFn_coeff_eq_zero_of_ge v hi)
  rw [hsq, Nat.cast_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  dsimp only [g]
  rw [Nat.cast_mul, Int.toNat_of_nonneg (hf i), Int.toNat_of_nonneg (hf (j - i))]
  ring

/-- A digit of the packed square, after subtraction of the offset
correction, gives the original signed spline convolution coefficient. -/
theorem refined_conv_eq_packed {j : ℕ} (hj : j < 578557) :
    refinedSplineConvCoeff j =
      (((Nat.ofDigits (10 ^ 40) (List.ofFn refinedShiftedSample)) ^ 2 / (10 ^ 40) ^ j % (10 ^ 40) :
            ℕ) :
          ℤ) -
        refinedPackCorrection j := by
  have h (i : ℕ) : 0 ≤ refinedSplineSample (i + 1) + 2000000000000000 :=
    neg_le_iff_add_nonneg.mp (abs_le.mp (refined_spline_sample_coarse (i + 1))).1
  exact
    (shifted_square_sum 289278 j (fun i ↦ refinedSplineSample (i + 1)) 2000000000000000 h).trans
      (congrArg (fun z : ℕ ↦ (z : ℤ) - refinedPackCorrection j)
        (refined_shifted_pack_square j hj).symm)

end PseudoPrime.PrimeTestBounds.MillerRabin
