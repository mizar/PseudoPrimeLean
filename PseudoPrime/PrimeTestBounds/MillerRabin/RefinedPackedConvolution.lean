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

/-- If the base exceeds the largest possible antidiagonal sum, the square has no carries.
Each digit below 578557 is the corresponding polynomial coefficient. The degree bound and
the shifted sample bound apply to both the decimal and the binary encoding. -/
private theorem refined_shifted_digit {b : ℕ}
    (hb : 578557 * (4000000000000000 * 4000000000000000) < b) (j : ℕ) (hj : j < 578557) :
    (Nat.ofDigits b (List.ofFn refinedShiftedSample)) ^ 2 / b ^ j % b =
      (Polynomial.ofFn 289279 refinedShiftedSample ^ 2).coeff j := by
  let p := Polynomial.ofFn 289279 refinedShiftedSample
  have hd : (p * p).natDegree < 578557 := by
    have hp : p.natDegree < 289279 := Polynomial.ofFn_natDegree_lt (by decide) _
    have hdeg : p.natDegree ≤ 289278 := Nat.le_of_lt_succ hp
    exact Nat.lt_succ_of_le (Polynomial.natDegree_mul_le.trans (Nat.add_le_add hdeg hdeg))
  have hc (i : ℕ) (hi : i < 578557) : (p * p).coeff i < b := by
    have h :=
      packed_mul_coeff_le refinedShiftedSample refinedShiftedSample refined_shifted_sample_le
        refined_shifted_sample_le i
    exact h.trans_lt ((Nat.mul_le_mul_right _ hi).trans_lt hb)
  rw [pow_two, pow_two, packed_ofFn_eval]
  exact packed_poly_mul_coeff (Nat.zero_lt_of_lt hb) p p hd hc hj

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

/-- A digit of the packed square, after subtraction of the offset
correction, gives the original signed spline convolution coefficient. -/
theorem refined_conv_eq_packed {j : ℕ} (hj : j < 578557) :
    refinedSplineConvCoeff j =
      (((Nat.ofDigits (10 ^ 40) (List.ofFn refinedShiftedSample)) ^ 2 / (10 ^ 40) ^ j % (10 ^ 40) :
            ℕ) :
          ℤ) -
        refinedPackCorrection j := by
  let p := Polynomial.ofFn 289279 refinedShiftedSample
  let s := Finset.Icc (j - 289278) (min j 289278)
  have hsub : s ⊆ Finset.range (j + 1) := by
    intro i hi
    have hi' := (Finset.mem_Icc.mp hi).2.trans (min_le_left _ _)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hi')
  have hpoly (i : ℕ) (hi : i ≤ 289278) :
    (p.coeff i : ℤ) = refinedSplineSample (i + 1) + 2000000000000000 := by
    rw [Polynomial.ofFn_coeff_eq_val_of_lt _ (Nat.lt_succ_of_le hi)]
    change ((refinedSplineSample (i + 1) + 2000000000000000).toNat : ℤ) = _
    have h := (abs_le.mp (refined_spline_sample_coarse (i + 1))).1
    exact Int.toNat_of_nonneg (neg_le_iff_add_nonneg.mp h)
  have hzero (i : ℕ) (hi : i ∈ Finset.range (j + 1)) (his : i ∉ s) :
    p.coeff i * p.coeff (j - i) = 0 := by
    have hi' := Finset.mem_range.mp hi
    by_cases h : i < 289279
    · have hji : 289279 ≤ j - i := by
        change i ∉ Finset.Icc (j - 289278) (min j 289278) at his
        rw [Finset.mem_Icc] at his
        apply Nat.lt_of_not_ge
        intro hsmall
        exact
          his
            ⟨Nat.sub_le_iff_le_add'.mpr (Nat.sub_le_iff_le_add.mp hsmall),
              le_min (Nat.le_of_lt_succ hi') (Nat.le_of_lt_succ h)⟩
      rw [Polynomial.ofFn_coeff_eq_zero_of_ge _ hji, mul_zero]
    · rw [Polynomial.ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt h), zero_mul]
  rw [refined_shifted_pack_square j hj, pow_two, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk (fun ij : ℕ × ℕ ↦ p.coeff ij.1 * p.coeff ij.2),
    ← Finset.sum_subset hsub hzero, Nat.cast_sum]
  unfold refinedSplineConvCoeff refinedPackCorrection
  change (∑ i ∈ s, _) = (∑ i ∈ s, _) - ∑ i ∈ s, _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have ⟨hl, hr⟩ := Finset.mem_Icc.mp hi
  have hi' := hr.trans (min_le_right _ _)
  have hji : j - i ≤ 289278 := Nat.sub_le_iff_le_add'.mpr (Nat.sub_le_iff_le_add.mp hl)
  rw [Nat.cast_mul, hpoly i hi', hpoly (j - i) hji]
  ring

end PseudoPrime.PrimeTestBounds.MillerRabin
