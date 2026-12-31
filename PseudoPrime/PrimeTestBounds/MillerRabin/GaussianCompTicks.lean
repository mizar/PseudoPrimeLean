/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.PrimeTestBounds.MillerRabin.RatExpTaylor
import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianAffineHorner
import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianMiddleCompensation
import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianCompIntegerBernstein
import all PseudoPrime.PrimeTestBounds.MillerRabin.GaussianCompIntegerBernstein

/-! # Integer certificates for the two compensation charges on each cell -/

-- Only the two scalar budget inequalities are exported by the consumers.
set_option linter.privateModule false

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Evaluate a row of degree n using falling factorials and Horner evaluation.
The row stores the same denominator and the same n + 1 integer numerators. -/
private noncomputable def fastRow (r : PolyRow) (n : ℕ) : PolyRow :=
  ⟨r.den * n.factorial, Array.ofFn fun i : Fin (n + 1) ↦ r.bernsteinNum n i.val⟩

/-- Entries above the index vanish. The existing falling factorial sum then
agrees with the full binomial sum, also for rows with denominator zero. -/
private theorem fast_num_eq (r : PolyRow) (n i : ℕ) :
    r.bernsteinNum n i =
      ∑ k ∈ Finset.range (n + 1),
        r.num k * (Nat.fast_choose i k : ℤ) * ((k.factorial : ℤ) * ((n - k).factorial : ℤ)) := by
  rw [bernstein_num_sum]
  simp only [mul_assoc]
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_left n i)))
  intro k hk hki
  have hn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hi := Nat.lt_of_not_ge fun h ↦ hki (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_min hn h)))
  rw [← Nat.choose_eq_fast_choose, Nat.choose_eq_zero_of_lt hi, Nat.cast_zero, zero_mul, mul_zero]

/-- Both arrays are built in the same order, so replacing the complete row
is valid for the zero test, the clipped coefficients and their differences. -/
private theorem fast_eq (r : PolyRow) (n : ℕ) : fastRow r n = r.bernstein n := by
  simp only [fastRow, PolyRow.bernstein, fast_num_eq]

/-- Reuse the integer moments from K186 for either the main sum or the variation.
Only the last division depends on the common row denominator. -/
private noncomputable def groupedMoments (n m : ℕ) (h s : ℚ) (f : ℕ → ℤ) (e : ℤ) : ℚ :=
  compIntMoments n m h s (fun i ↦ f i.val) / e

/-- Extracting the common denominator after the existing integer dot product
recovers the original rational moment sum for each row and scale. -/
private theorem grouped_eq (n m : ℕ) (h s : ℚ) (f : ℕ → ℤ) (e : ℤ) :
    groupedMoments n m h s f e =
      Analysis.compensationMomentSum n m h s (fun i ↦ (f i.val : ℚ) / e) := by
  rw [groupedMoments, comp_int_moments_eq, ← comp_moment_div]

/-- Read the clipped negative part of the numerator of the Bernstein row.
Its common denominator is unchanged until the variation term is formed. -/
private noncomputable def clippedNum (r : PolyRow) (i : ℕ) : ℤ :=
  max 0 (-r.num i)

/-- Numerator for the linear expression d*x - k*y at the product of the two
positive rational denominators. The variation calculation takes its absolute value. -/
private noncomputable def linearNum (d k : ℚ) (x y : ℤ) : ℤ :=
  d.num * x * k.den - d.den * (k.num * y)

/-- The signed numerator justifies each absolute variation entry, with the
denominator e of the original row kept separate from the two scalar denominators. -/
private theorem linear_eq (d k : ℚ) (x y e : ℤ) :
    |d * ((x : ℚ) / e) - k * ((y : ℚ) / e)| =
      ((|linearNum d k x y| : ℤ) : ℚ) / ((|((d.den : ℤ) * k.den) * e| : ℤ) : ℚ) := by
  have ratio (t : ℚ) (z : ℤ) : t * (z : ℚ) = t.num * (z : ℚ) / t.den := by
    rw [← div_mul_eq_mul_div, Rat.num_div_den]
  rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, ratio d x, ratio k y,
    div_sub_div _ _ (Nat.cast_ne_zero.mpr d.den_ne_zero) (Nat.cast_ne_zero.mpr k.den_ne_zero),
    div_div, abs_div]
  simp only [linearNum, Int.cast_abs, Int.cast_sub, Int.cast_mul, Int.cast_natCast]

/-- Compute the absolute variation coefficient before the final shared division.
The reciprocal width is taken as a rational so its own denominator is positive. -/
private noncomputable def variationNum (n : ℕ) (d h : ℚ) (f : ℕ → ℤ) (i : ℕ) : ℤ :=
  |linearNum d h⁻¹ (f i) (Analysis.bernsteinDerivativeCoeff n f i)|

/-- Common positive or zero denominator of the absolute variation entries.
Absolute value accounts for the sign of the original denominator e. -/
private noncomputable def variationDen (d h : ℚ) (e : ℤ) : ℤ :=
  |((d.den : ℤ) * (h⁻¹).den) * e|

/-- The two integer helpers give the original absolute variation for every index.
The derivative and linear identities avoid divisions in the inner product. -/
private theorem variation_eq (n i : ℕ) (d h : ℚ) (r : PolyRow) :
    (variationNum n d h (clippedNum r) i : ℚ) / variationDen d h r.den =
      |Analysis.bernsteinVariationDirect n i d h r.compensationCoeff| := by
  change
    _ =
      |d * ((clippedNum r i : ℚ) / r.den) -
          h⁻¹ * Analysis.bernsteinDerivativeCoeff n (fun j ↦ (clippedNum r j : ℚ) / r.den) i|
  rw [bernstein_derivative_int_scale, linear_eq]
  rfl

/-- Evaluate the same degree-fifteen polynomial at a sixteenth of the argument.
The integer recurrence avoids rational sums before inversion and powering. -/
private noncomputable def chargeExp (x : ℚ) : ℚ :=
  ((ratExpTaylor 15 (x / 16))⁻¹) ^ 16

/-- The polynomial and the exponent are exactly those of the analytic upper bound. -/
private theorem charge_exp_eq (x : ℚ) : chargeExp x = Analysis.compensationExpUpper x := by
  rw [chargeExp, rat_exp_taylor_eq]
  rfl

/-- Compute the two unrounded contributions using a single Bernstein row.
Zeros use the same shortcut as in the original calculation. -/
private noncomputable def groupedCharges (r : PolyRow) (n : ℕ) (l h a d : ℚ) : ℚ × ℚ :=
  let row := fastRow r n
  if (List.range (n + 1)).all (fun i ↦ decide (0 ≤ row.num i)) then (0, 0)
  else
    let f := clippedNum row
    let s := a + 1 / 2
    (chargeExp (s * l) * groupedMoments n 2 h s f row.den,
      chargeExp (a * l) * groupedMoments n 1 h a (variationNum n d h f) (variationDen d h row.den))

/-- Replacing the rational inner products preserves both unrounded charges.
Use the common denominator identities under the two sums. -/
private theorem grouped_charges_eq (r : PolyRow) (n : ℕ) (l h a d : ℚ) :
    groupedCharges r n l h a d = r.compensationCharges n l h a d := by
  rw [groupedCharges, fast_eq, PolyRow.compensationCharges]
  dsimp only
  split
  · rfl
  · simp only [charge_exp_eq, grouped_eq, variation_eq]
    rfl

/-- Compute the transformed row on a cell measured in units of 1/128.
Horner evaluation keeps the intermediate coefficients integral. -/
private noncomputable def chargeAffine (r : PolyRow) (n : ℕ) (i w : ℤ) : PolyRow :=
  ⟨r.den * 128 ^ n, gaussianFastAffineRatio n i w 128 r.num⟩

/-- The common denominator and every numerator agree with the original affine row. -/
private theorem charge_affine_eq (r : PolyRow) (n : ℕ) (i w : ℤ) :
    chargeAffine r n i w = r.affine n i w 128 := by
  rw [chargeAffine, gaussian_fast_ratio_eq, PolyRow.affine]

/-- Return both signed integer ticks for the cell with the same affine row,
exponential factors and scale as the original checker. -/
private noncomputable def chargeTicks (r : PolyRow) (n : ℕ) (a d l h : ℚ) : ℤ × ℤ :=
  let row := chargeAffine r n (l * 128).num (h * 128).num
  let y := groupedCharges row n l h a d
  (⌈y.1 * 10 ^ 18⌉, ⌈y.2 * 10 ^ 18⌉)

/-- Express a pair of integer ticks on the original grid, without rounding again. -/
private noncomputable def decodeTicks (z : ℤ × ℤ) : ℚ × ℚ :=
  ((z.1 : ℚ) / 10 ^ 18, (z.2 : ℚ) / 10 ^ 18)

/-- Decode an individual cell before accumulating the two integer numerators.
Both the order and the direction of rounding agree with the original formula. -/
private theorem ticks_eq (r : PolyRow) (n : ℕ) (a d l h : ℚ) :
    r.compGridCharge n 128 a d (10 ^ 18) l h = decodeTicks (chargeTicks r n a d l h) := by
  simp only [chargeTicks, charge_affine_eq, grouped_charges_eq, PolyRow.compGridCharge,
    Int.cast_ofNat, decodeTicks]

/-- The first component of each entry is a width in 1/128 units.
The two remaining integers are the separately rounded ticks of that cell. -/
private noncomputable def cellGrid (rows : List (ℕ × ℤ × ℤ)) : List ℚ :=
  rows.map fun z ↦ (z.1 : ℚ) / 128

/-- The starting index i and the stored widths determine all left endpoints.
The assertion exposes a distinct equality for each cell and no nested subtotal. -/
private def cellsOk (r : PolyRow) (n : ℕ) (a d : ℚ) : ℕ → List (ℕ × ℤ × ℤ) → Prop
  | _, [] => True
  | i, z :: zs =>
    chargeTicks r n a d ((i : ℚ) / 128) ((z.1 : ℚ) / 128) = z.2 ∧ cellsOk r n a d (i + z.1) zs

/-- Sum only the two integer columns. The final comparison never recomputes
Taylor polynomials, Bernstein coefficients or intermediate rational sums. -/
private noncomputable def sumTicks : List (ℕ × ℤ × ℤ) → ℤ × ℤ
  | [] => (0, 0)
  | z :: zs => (z.2.1 + (sumTicks zs).1, z.2.2 + (sumTicks zs).2)

/-- Each verified pair contributes exactly its decoded value to the original sum.
Induction advances the left endpoint by the checked width and adds integer ticks. -/
private theorem comp_grid_ticks_eq (r : PolyRow) (n : ℕ) (a d : ℚ) (i : ℕ) (rows : List (ℕ × ℤ × ℤ))
    (h : cellsOk r n a d i rows) :
    middleCompTotal (r.compGridCharge n 128 a d (10 ^ 18)) (cellGrid rows) ((i : ℚ) / 128) =
      decodeTicks (sumTicks rows) := by
  induction rows generalizing i with
  | nil =>
    simp only [cellGrid, List.map_nil, middleCompTotal, sumTicks, decodeTicks, Int.cast_zero,
      zero_div]
  | cons z zs ih =>
    rw [cellsOk] at h
    have ht := ih _ h.2
    rw [Nat.cast_add, add_div] at ht
    have grid : cellGrid (z :: zs) = ((z.1 : ℚ) / 128) :: cellGrid zs := rfl
    rw [grid, middleCompTotal, ticks_eq, h.1, ht]
    simp only [decodeTicks, sumTicks, Int.cast_add, add_div]

end PseudoPrime.PrimeTestBounds.MillerRabin
