/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.Algebra.Polynomial.Eval.Degree

/-! # Extract convolution coefficients from packed natural numbers -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- If each digit is below the base, division and remainder recover a
particular digit of the packed integer. -/
theorem packed_nat_digit {b : ℕ} (hb : 0 < b) (xs : List ℕ)
    (hxs : ∀ v ∈ xs, v < b) {i : ℕ} (hi : i < xs.length) :
    Nat.ofDigits b xs / b ^ i % b = xs[i] := by
  rw [Nat.ofDigits_div_pow_eq_ofDigits_drop i hb xs hxs]
  rw [List.drop_eq_getElem_cons hi, Nat.ofDigits_cons]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hxs _ (List.getElem_mem hi))]

/-- Packing a finite coefficient vector is evaluation at the packing base. -/
theorem packed_nat_eval (b : ℕ) {n : ℕ} (f : Fin n → ℕ) :
    Nat.ofDigits b (List.ofFn f) = ∑ i : Fin n, f i * b ^ (i : ℕ) := by
  induction n with
  | zero => simp only [List.ofFn_zero, Nat.ofDigits_nil, Finset.univ_eq_empty, Finset.sum_empty]
  | succ n ih =>
    rw [List.ofFn_succ, Nat.ofDigits_cons, ih, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, Finset.mul_sum]
    apply congrArg (f 0 + ·)
    apply Finset.sum_congr rfl
    intro i _
    ring

/-- The integer packing of a vector is the evaluation of its coefficient
polynomial at the base. -/
theorem packed_ofFn_eval (b : ℕ) {n : ℕ} (f : Fin n → ℕ) :
    Nat.ofDigits b (List.ofFn f) = (Polynomial.ofFn n f).eval b := by
  rw [packed_nat_eval, Polynomial.ofFn_eq_sum_monomial]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_monomial]

/-- When the full product fits in the supplied digits, integer multiplication
followed by extraction gives a coefficient of the polynomial product. -/
theorem packed_poly_mul_coeff {b m i : ℕ} (hb : 0 < b)
    (p q : Polynomial ℕ) (hm : (p * q).natDegree < m)
    (hc : ∀ j < m, (p * q).coeff j < b) (hi : i < m) :
    (p.eval b * q.eval b) / b ^ i % b = (p * q).coeff i := by
  let f : Fin m → ℕ := fun j ↦ (p * q).coeff j
  have hp : Polynomial.ofFn m f = p * q := by
    ext j
    by_cases hj : j < m
    · rw [Polynomial.ofFn_coeff_eq_val_of_lt f hj]
    · rw [Polynomial.ofFn_coeff_eq_zero_of_ge f (Nat.le_of_not_gt hj),
        Polynomial.coeff_eq_zero_of_natDegree_lt (hm.trans_le (Nat.le_of_not_gt hj))]
  have hdigits : ∀ v ∈ List.ofFn f, v < b := by
    intro v hv
    rw [List.mem_ofFn] at hv
    obtain ⟨j, rfl⟩ := hv
    exact hc j j.isLt
  have h := packed_nat_digit hb (List.ofFn f) hdigits
    (i := i) (by simpa only [List.length_ofFn] using hi)
  rwa [packed_ofFn_eval, hp, Polynomial.eval_mul, List.getElem_ofFn] at h

/-- Extraction from the product of two packed vectors recovers the usual
sum over pairs of indices adding to the requested index. -/
theorem packed_vector_mul_conv {b m i n r : ℕ} (hb : 0 < b)
    (f : Fin n → ℕ) (g : Fin r → ℕ)
    (hm : (Polynomial.ofFn n f * Polynomial.ofFn r g).natDegree < m)
    (hc : ∀ j < m, (Polynomial.ofFn n f * Polynomial.ofFn r g).coeff j < b) (hi : i < m) :
    (Nat.ofDigits b (List.ofFn f) * Nat.ofDigits b (List.ofFn g)) / b ^ i % b =
      ∑ ij ∈ Finset.antidiagonal i,
        (Polynomial.ofFn n f).coeff ij.1 * (Polynomial.ofFn r g).coeff ij.2 := by
  rw [packed_ofFn_eval, packed_ofFn_eval, packed_poly_mul_coeff hb _ _ hm hc hi,
    Polynomial.coeff_mul]

end PseudoPrime.PrimeTestBounds.MillerRabin
