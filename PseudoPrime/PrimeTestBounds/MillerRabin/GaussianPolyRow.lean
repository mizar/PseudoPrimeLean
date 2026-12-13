/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.Rat.Cast.Order

/-! # Common-denominator polynomial rows for the Gaussian profiles -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The entry at index i in nums is the numerator of the coefficient of X^i
with common denominator den. Out-of-range numerators are zero. The representation
allows any denominator. Comparisons that clear denominators require nonzero or
positive denominators explicitly. Gaussian profile certificates use these rows. -/
public structure PolyRow where
  den : ℤ
  nums : Array ℤ

/-- Read a numerator, with zero padding outside the stored entries. -/
@[expose]
public def PolyRow.num (r : PolyRow) (i : ℕ) : ℤ :=
  r.nums[i]?.getD 0

/-- Interpret the first `N+1` entries as a rational polynomial. -/
@[expose]
public noncomputable def PolyRow.poly (r : PolyRow) (N : ℕ) : Polynomial ℚ :=
  Polynomial.ofFn (N + 1) (fun i ↦ (r.num i.val : ℚ) / r.den)

/-- In-range coefficients use the common denominator of the row. -/
public theorem PolyRow.poly_coeff (r : PolyRow) {N i : ℕ} (hi : i ≤ N) :
    (r.poly N).coeff i = (r.num i : ℚ) / r.den := by
  exact Polynomial.ofFn_coeff_eq_val_of_lt _ (Nat.lt_succ_of_le hi)

/-- The polynomial built from the first N + 1 coefficients has degree at most N,
even when the integer row has more entries. This controls the target degree in
row transformations by the bound on the length of the coefficient vector. -/
public theorem PolyRow.poly_degree_le (r : PolyRow) (N : ℕ) : (r.poly N).natDegree ≤ N := by
  exact Nat.le_of_lt_succ (Polynomial.ofFn_natDegree_lt (Nat.succ_pos N) _)

/-- To identify a row with a polynomial of degree at most N, compare just the
first N + 1 coefficients. Reconstruct the target with ofFn and toFn, so the
row transformations need no separate argument for higher coefficients. -/
public theorem PolyRow.poly_eq_of_coeff (r : PolyRow) {N : ℕ} {P : Polynomial ℚ}
    (hd : P.natDegree ≤ N) (h : ∀ i ≤ N, (r.num i : ℚ) / r.den = P.coeff i) : r.poly N = P := by
  refine Eq.trans ?_ (Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt (Nat.lt_succ_of_le hd))
  apply congrArg (Polynomial.ofFn (N + 1))
  exact funext fun i ↦ h i.val (Nat.le_of_lt_succ i.isLt)

/-- When the degree bound contains all source entries, zero padding agrees
with the coefficients of the row polynomial at every index. -/
public theorem PolyRow.poly_coeff_all (r : PolyRow) (N : ℕ) (hs : r.nums.size ≤ N + 1) (i : ℕ) :
    (r.poly N).coeff i = (r.num i : ℚ) / r.den := by
  by_cases hi : i ≤ N
  · exact r.poly_coeff hi
  · have h := Nat.succ_le_of_lt (Nat.lt_of_not_ge hi)
    have hr : r.nums[i]? = none := Array.getElem?_eq_none (hs.trans h)
    simp only [PolyRow.poly, Polynomial.ofFn_coeff_eq_zero_of_ge _ h, PolyRow.num, hr,
      Option.getD_none, Int.cast_zero, zero_div]

/-- Enlarging a degree bound past the stored row adds only zero coefficients. -/
public theorem PolyRow.poly_eq_of_size_le (r : PolyRow) {N M : ℕ} (hN : r.nums.size ≤ N + 1)
    (hM : r.nums.size ≤ M + 1) : r.poly N = r.poly M := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun i ↦ ?_)
  rw [r.poly_coeff_all N hN, r.poly_coeff_all M hM]

/-- Check the common-denominator equalities using only integer products. -/
@[expose]
public def PolyRow.matches (N : ℕ) (r s : PolyRow) : Bool :=
  (List.range (N + 1)).all (fun i ↦ decide (r.num i * s.den = s.num i * r.den))

/-- A matching row certificate establishes equality of the rational polynomials. -/
public theorem PolyRow.poly_eq_of_matches {N : ℕ} {r s : PolyRow} (hr : r.den ≠ 0) (hs : s.den ≠ 0)
    (h : r.matches N s = true) : r.poly N = s.poly N := by
  apply congrArg (Polynomial.ofFn (N + 1))
  funext i
  apply (div_eq_div_iff (Int.cast_ne_zero.mpr hr) (Int.cast_ne_zero.mpr hs)).mpr
  have hc := of_decide_eq_true ((List.all_eq_true.mp h) i.val (List.mem_range.mpr i.isLt))
  simpa only [Int.cast_mul] using congrArg (fun x : ℤ ↦ (x : ℚ)) hc

/-- Add two rows by cross-multiplying their common denominators. -/
@[expose]
public def PolyRow.add (N : ℕ) (r s : PolyRow) : PolyRow :=
  ⟨r.den * s.den, Array.ofFn fun i : Fin (N + 1) ↦ r.num i.val * s.den + s.num i.val * r.den⟩

/-- The cross-multiplied row represents the sum of the source polynomials. -/
public theorem PolyRow.poly_add (N : ℕ) (r s : PolyRow) (hr : r.den ≠ 0) (hs : s.den ≠ 0) :
    (r.add N s).poly N = r.poly N + s.poly N := by
  unfold PolyRow.poly
  rw [← map_add]
  apply congrArg (Polynomial.ofFn (N + 1))
  funext i
  simp only [Pi.add_apply, PolyRow.add, PolyRow.num, Array.getElem?_ofFn, dite_eq_left i.isLt,
    Option.getD_some, Int.cast_mul, Int.cast_add]
  rw [div_add_div _ _ (Int.cast_ne_zero.mpr hr) (Int.cast_ne_zero.mpr hs),
    mul_comm (r.den : ℚ) (s.nums[i.val]?.getD 0 : ℤ)]

/-- Multiply a row by an integer ratio without rational normalization. -/
@[expose]
public def PolyRow.scale (r : PolyRow) (a b : ℤ) : PolyRow :=
  ⟨r.den * b, r.nums.map (a * ·)⟩

/-- Scaling integer numerators scales every zero-padded entry. -/
private theorem PolyRow.num_scale (r : PolyRow) (a b : ℤ) (i : ℕ) :
    (r.scale a b).num i = a * r.num i := by
  simp only [PolyRow.scale, PolyRow.num, Array.getElem?_map]
  cases r.nums[i]? <;>
    simp only [Option.map_none, Option.map_some, Option.getD_none, Option.getD_some, mul_zero]

/-- Integer scaling represents multiplication by the corresponding constant polynomial. -/
public theorem PolyRow.poly_scale (r : PolyRow) (a b : ℤ) (N : ℕ) :
    (r.scale a b).poly N = Polynomial.C ((a : ℚ) / b) * r.poly N := by
  unfold PolyRow.poly
  rw [Polynomial.C_mul', ← map_smul]
  apply congrArg (Polynomial.ofFn (N + 1))
  funext i
  rw [Pi.smul_apply, smul_eq_mul, r.num_scale]
  simp only [PolyRow.scale, Int.cast_mul, div_mul_div_comm, mul_comm (b : ℚ)]

/-- Differentiate a source row and keep one coefficient per target degree. -/
@[expose]
public def PolyRow.deriv (r : PolyRow) (N : ℕ) : PolyRow :=
  ⟨r.den, Array.ofFn fun i : Fin (N + 1) ↦ ((i.val : ℤ) + 1) * r.num (i.val + 1)⟩

/-- Integer differentiation represents the derivative of the source polynomial
with one additional possible source coefficient. -/
public theorem PolyRow.poly_deriv (r : PolyRow) (N : ℕ) :
    (r.deriv N).poly N = (r.poly (N + 1)).derivative := by
  apply
    (r.deriv N).poly_eq_of_coeff
      ((Polynomial.natDegree_derivative_le _).trans
        (Nat.sub_le_iff_le_add.mpr (r.poly_degree_le (N + 1))))
  intro i hi
  rw [Polynomial.coeff_derivative, r.poly_coeff (Nat.succ_le_succ hi)]
  simp only [PolyRow.deriv, PolyRow.num, Array.getElem?_ofFn, dite_eq_left (Nat.lt_succ_of_le hi),
    Option.getD_some, Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_one]
  rw [mul_div_assoc, mul_comm ((i : ℚ) + 1)]

/-- Shift powers up by two, padding the constant and linear coefficients. -/
@[expose]
public def PolyRow.mulX2 (r : PolyRow) (N : ℕ) : PolyRow :=
  ⟨r.den, Array.ofFn fun i : Fin (N + 3) ↦ if 2 ≤ i.val then r.num (i.val - 2) else 0⟩

/-- A two-place coefficient shift represents multiplication by `X^2`. -/
public theorem PolyRow.poly_mulX2 (r : PolyRow) (N : ℕ) :
    (r.mulX2 N).poly (N + 2) = Polynomial.X ^ 2 * r.poly N := by
  apply PolyRow.poly_eq_of_coeff
  · exact
      Polynomial.natDegree_mul_le.trans
        ((Nat.add_le_add (Polynomial.natDegree_X_pow 2).le (r.poly_degree_le N)).trans_eq
          (Nat.add_comm 2 N))
  intro i hi
  rw [Polynomial.coeff_X_pow_mul']
  simp only [PolyRow.mulX2, PolyRow.num, Array.getElem?_ofFn, dite_eq_left (Nat.lt_succ_of_le hi),
    Option.getD_some]
  by_cases h : 2 ≤ i
  · rw [ite_eq_left h, ite_eq_left h, r.poly_coeff (Nat.sub_le_iff_le_add.mpr hi)]
    rfl
  · rw [ite_eq_right h, ite_eq_right h, Int.cast_zero, zero_div]

/-- A zero entry above the degree limit does not change the row polynomial. -/
public theorem PolyRow.poly_succ_of_zero (r : PolyRow) (N : ℕ) (h : r.num (N + 1) = 0) :
    r.poly (N + 1) = r.poly N := by
  apply r.poly_eq_of_coeff ((r.poly_degree_le N).trans (Nat.le_succ N))
  intro i hi
  rcases Nat.eq_or_lt_of_le hi with he | he
  · subst i
    rw [h, Int.cast_zero, zero_div]
    exact (Polynomial.ofFn_coeff_eq_zero_of_ge _ le_rfl).symm
  · exact (r.poly_coeff (Nat.le_of_lt_succ he)).symm

end PseudoPrime.PrimeTestBounds.MillerRabin
