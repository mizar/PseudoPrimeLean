/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedAppendixRationalCosts
public import PseudoPrime.PrimeTestBounds.MillerRabin.SplineTailComparison
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedAppendixRationalCosts
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativeCellBounds
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineEnvelope
import Mathlib.Tactic.FieldSimp
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineTailComparison

/-! # Integer numerators of clipped spline cell costs -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Compute curvature, endpoint slopes and absolute mass of one negative subcell from
its parent controls. -/
def refinedNegChecksFromControls (controls : ℤ × ℤ × ℤ × ℤ) (j k : ℕ) : ℚ × (ℚ × ℚ) × ℚ :=
  let n := (refinedAppendixDivisions j : ℚ)
  let x := k / n
  let y := (k + 1) / n
  let (a, b, c, d) := controls
  let control (p q r : ℚ) := ratLowerControl (ratCubicBlossom a b c d p q r)
  let (u, v, w, z) := (control x x x, control x x y, control x y y, control y y y)
  let width := 1 / (10240 * n)
  let scale := 6 * 10240 * (10 ^ 15) ^ 2
  let slopeScale := -(3 * n) / (6 * (10 ^ 15) ^ 2)
  ((3 / (width * scale)) * (|(w - v) - (v - u)| + |(z - w) - (w - v)|),
    (slopeScale * (v - u), slopeScale * (z - w)), (width / scale) * ((|u| + |v| + |w| + |z|) / 4))

/-- The cubic blossom evaluated at integer coordinates after clearing the cube of the
denominator. -/
def refinedIntBlossom (a b c d n x y z : ℤ) : ℤ :=
  let p := n - x
  let q := n - y
  let r := n - z
  p * q * r * a + (x * q * r + p * y * r + p * q * z) * b +
    (x * y * r + x * q * z + p * y * z) * c +
    x * y * z * d

/-- Dividing the integer blossom by the common denominator recovers the rational blossom. -/
theorem refined_int_blossom_eq (a b c d n x y z : ℤ) (hn : 0 < n) :
    ratCubicBlossom (a : ℚ) b c d ((x : ℚ) / n) ((y : ℚ) / n) ((z : ℚ) / n) =
      (refinedIntBlossom a b c d n x y z : ℚ) / (n : ℚ) ^ 3 := by
  have hnQ : (n : ℚ) ≠ 0 := (show 0 < (n : ℚ) by exact_mod_cast hn).ne'
  unfold ratCubicBlossom refinedIntBlossom
  dsimp only
  simp only [Int.cast_add, Int.cast_mul, Int.cast_sub]
  simp only [one_sub_div hnQ, div_mul_div_comm, ← add_div]
  simp only [div_mul_eq_mul_div, ← add_div, pow_succ, pow_zero, one_mul]

/-- Clear the factor of three introduced by the lower-envelope control. -/
def refinedIntLower (v : ℤ) : ℤ :=
  min (3 * v) (-v)

private theorem refined_int_lower_eq (v n : ℤ) (hn : 0 < n) :
    ratLowerControl ((v : ℚ) / (n : ℚ) ^ 3) = (refinedIntLower v : ℚ) / (3 * (n : ℚ) ^ 3) := by
  have hnQ : 0 < (n : ℚ) := by exact_mod_cast hn
  have h1 : (v : ℚ) / (n : ℚ) ^ 3 = (3 * (v : ℚ)) / (3 * (n : ℚ) ^ 3) :=
    (mul_div_mul_left _ _ (by norm_num only : (3 : ℚ) ≠ 0)).symm
  have h2 : -((v : ℚ) / (n : ℚ) ^ 3) / 3 = (-(v : ℚ)) / (3 * (n : ℚ) ^ 3) := by
    rw [← neg_div, div_div, mul_comm _ (3 : ℚ)]
  have hD := mul_nonneg (by norm_num only : (0 : ℚ) ≤ 3) (pow_nonneg hnQ.le 3)
  unfold ratLowerControl refinedIntLower
  rw [congrArg₂ min h1 h2, min_div_div_right hD, Int.cast_min]
  simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_neg]

/-- An integer lower control divided by three times the cubic denominator is the
rational lower control. -/
private theorem refined_int_clipped_blossom_eq (a b c d n x y z : ℤ) (hn : 0 < n) :
    ratLowerControl (ratCubicBlossom (a : ℚ) b c d ((x : ℚ) / n) ((y : ℚ) / n) ((z : ℚ) / n)) =
      (refinedIntLower (refinedIntBlossom a b c d n x y z) : ℚ) / (3 * (n : ℚ) ^ 3) := by
  rw [refined_int_blossom_eq a b c d n x y z hn, refined_int_lower_eq _ n hn]

/-- Clear the common control denominator in the curvature, slopes and mass of one
negative subcell. -/
theorem refined_neg_scaled_arithmetic (n u v w z : ℚ) (hn : 0 < n) :
    let D := 3 * n ^ 3
    let (a, b, c, d) := (u / D, v / D, w / D, z / D)
    let width := 1 / (10240 * n)
    let scale := 6 * 10240 * (10 ^ 15) ^ 2
    let slopeScale := -(3 * n) / (6 * (10 ^ 15) ^ 2)
    ((3 / (width * scale)) * (|(c - b) - (b - a)| + |(d - c) - (c - b)|),
        (slopeScale * (b - a), slopeScale * (d - c)),
        (width / scale) * ((|a| + |b| + |c| + |d|) / 4)) =
      ((|(w - v) - (v - u)| + |(z - w) - (w - v)|) / (6 * n ^ 2 * (10 ^ 15) ^ 2),
        (-(v - u) / (6 * n ^ 2 * (10 ^ 15) ^ 2), -(z - w) / (6 * n ^ 2 * (10 ^ 15) ^ 2)),
        (|u| + |v| + |w| + |z|) / (72 * 10240 ^ 2 * n ^ 4 * (10 ^ 15) ^ 2)) := by
  have hD : 0 < 3 * n ^ 3 := mul_pos (by norm_num only) (pow_pos hn _)
  have hS : 0 < 6 * n ^ 2 * (10 ^ 15) ^ 2 :=
    mul_pos (mul_pos (by norm_num only) (pow_pos hn _)) (by norm_num only)
  have hs (x : ℚ) :
    -(3 * n) / (6 * (10 ^ 15) ^ 2) * (x / (3 * n ^ 3)) = -x / (6 * n ^ 2 * (10 ^ 15) ^ 2) := by
    rw [div_mul_div_comm]
    apply (div_eq_div_iff (mul_ne_zero (by norm_num only) hD.ne') hS.ne').mpr
    ring
  simp only [← sub_div, abs_div, abs_of_pos hD, ← add_div]
  refine congrArg₂ Prod.mk ?_ (congrArg₂ Prod.mk (congrArg₂ Prod.mk (hs _) (hs _)) ?_)
  · rw [div_mul_eq_mul_div (1 : ℚ), div_div_eq_mul_div, div_mul_div_comm]
    apply (div_eq_div_iff (mul_ne_zero (by norm_num only) hD.ne') hS.ne').mpr
    ring
  · rw [div_div, div_div, div_mul_div_comm]
    ring

/-- The clipped subcell controls before division by three times the cube of the split count. -/
def refinedNegClipNumerators (controls : ℤ × ℤ × ℤ × ℤ) (n k : ℕ) : ℤ × ℤ × ℤ × ℤ :=
  let (a, b, c, d) := controls
  let clip (x y z : ℕ) := refinedIntLower (refinedIntBlossom a b c d n x y z)
  (clip k k k, clip k k (k + 1), clip k (k + 1) (k + 1), clip (k + 1) (k + 1) (k + 1))

/-- The curvature, two slopes, and mass numerators, with denominators determined by
the split count. -/
def refinedNegIntNumerators (controls : ℤ × ℤ × ℤ × ℤ) (n k : ℕ) : ℤ × (ℤ × ℤ) × ℤ :=
  let (u, v, w, z) := refinedNegClipNumerators controls n k
  (|(w - v) - (v - u)| + |(z - w) - (w - v)|, (-(v - u), -(z - w)), |u| + |v| + |w| + |z|)

/-- Integer subcell numerators recover exactly the rational quantities used in the
negative budgets. -/
theorem refined_neg_int_numerators_eq (controls : ℤ × ℤ × ℤ × ℤ) (j k : ℕ)
    (hn : 0 < refinedAppendixDivisions j) :
    let n := refinedAppendixDivisions j
    let v := refinedNegIntNumerators controls n k
    let D := 6 * (n : ℚ) ^ 2 * (10 ^ 15) ^ 2
    refinedNegChecksFromControls controls j k =
      ((v.1 : ℚ) / D, ((v.2.1.1 : ℚ) / D, (v.2.1.2 : ℚ) / D),
        (v.2.2 : ℚ) / (72 * 10240 ^ 2 * (n : ℚ) ^ 4 * (10 ^ 15) ^ 2)) := by
  rcases controls with ⟨a, b, c, d⟩
  let n := refinedAppendixDivisions j
  have hnZ : 0 < (n : ℤ) := by exact_mod_cast hn
  have hnQ : 0 < (n : ℚ) := by exact_mod_cast hn
  have hClip (x y z : ℕ) :
    ratLowerControl (ratCubicBlossom (a : ℚ) b c d ((x : ℚ) / n) ((y : ℚ) / n) ((z : ℚ) / n)) =
      (refinedIntLower (refinedIntBlossom a b c d n x y z) : ℚ) / (3 * (n : ℚ) ^ 3) := by
    simpa only [Int.cast_natCast] using refined_int_clipped_blossom_eq a b c d n x y z hnZ
  have h0 := hClip k k k
  have h1 := hClip k k (k + 1)
  have h2 := hClip k (k + 1) (k + 1)
  have h3 := hClip (k + 1) (k + 1) (k + 1)
  simp only [Nat.cast_add, Nat.cast_one] at h1 h2 h3
  unfold refinedNegChecksFromControls refinedNegIntNumerators refinedNegClipNumerators
  dsimp only
  rw [h0, h1, h2, h3]
  simp only [Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_abs]
  exact refined_neg_scaled_arithmetic n _ _ _ _ hnQ

/-- Common denominator for all negative curvatures and slopes. -/
def refinedNegSlopeDen : ℚ :=
  6 * 128 ^ 2 * (10 ^ 15) ^ 2

/-- Common denominator for all negative absolute mass contributions. -/
def refinedNegMassDen : ℚ :=
  72 * 10240 ^ 2 * 128 ^ 4 * (10 ^ 15) ^ 2

private def refinedNegSplitScale (n : ℕ) : ℤ :=
  if n = 1 then 128 else 1

/-- Rescale subcell numerators to the common denominators for both grid widths. -/
def refinedNegCommonNumerators (controls : ℤ × ℤ × ℤ × ℤ) (j k : ℕ) : ℤ × (ℤ × ℤ) × ℤ :=
  let n := refinedAppendixDivisions j
  let v := refinedNegIntNumerators controls n k
  let s := refinedNegSplitScale n
  (s ^ 2 * v.1, (s ^ 2 * v.2.1.1, s ^ 2 * v.2.1.2), s ^ 4 * v.2.2)

private theorem refined_neg_split_cases (j : ℕ) :
    refinedAppendixDivisions j = 1 ∨ refinedAppendixDivisions j = 128 := by
  unfold refinedAppendixDivisions
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

private theorem slope_rescale (v : ℤ) {n : ℕ} (h : n = 1 ∨ n = 128) :
    (v : ℚ) / (6 * (n : ℚ) ^ 2 * (10 ^ 15) ^ 2) =
      ((refinedNegSplitScale n) ^ 2 * v : ℤ) / refinedNegSlopeDen := by
  rcases h with rfl | rfl
  · norm_num only [refinedNegSplitScale, ite_true, refinedNegSlopeDen, Int.cast_mul, Int.cast_pow,
      Int.cast_ofNat]
    ring
  · norm_num only [refinedNegSplitScale, ite_false, refinedNegSlopeDen, Int.cast_mul, Int.cast_pow,
      Int.cast_one, one_mul]

private theorem mass_rescale (v : ℤ) {n : ℕ} (h : n = 1 ∨ n = 128) :
    (v : ℚ) / (72 * 10240 ^ 2 * (n : ℚ) ^ 4 * (10 ^ 15) ^ 2) =
      ((refinedNegSplitScale n) ^ 4 * v : ℤ) / refinedNegMassDen := by
  rcases h with rfl | rfl
  · norm_num only [refinedNegSplitScale, ite_true, refinedNegMassDen, Int.cast_mul, Int.cast_pow,
      Int.cast_ofNat]
    ring
  · norm_num only [refinedNegSplitScale, ite_false, refinedNegMassDen, Int.cast_mul, Int.cast_pow,
      Int.cast_one, one_mul]

/-- Exact negative checks with fixed denominators across all parent cells. -/
theorem refined_neg_common_numerators_eq (controls : ℤ × ℤ × ℤ × ℤ) (j k : ℕ) :
    let v := refinedNegCommonNumerators controls j k
    refinedNegChecksFromControls controls j k =
      ((v.1 : ℚ) / refinedNegSlopeDen,
        ((v.2.1.1 : ℚ) / refinedNegSlopeDen, (v.2.1.2 : ℚ) / refinedNegSlopeDen),
        (v.2.2 : ℚ) / refinedNegMassDen) := by
  have h := refined_neg_split_cases j
  have hpos : 0 < refinedAppendixDivisions j := by rcases h with h₁ | h₁ <;> rw [h₁] <;> decide
  rw [refined_neg_int_numerators_eq controls j k hpos]
  unfold refinedNegCommonNumerators
  dsimp only
  rw [slope_rescale _ h, slope_rescale _ h, slope_rescale _ h, mass_rescale _ h]

/-- A jump between any two grid widths is the absolute difference of the common numerators. -/
theorem refined_neg_jump_common (u v : ℤ) :
    |(u : ℚ) / refinedNegSlopeDen - (v : ℚ) / refinedNegSlopeDen| =
      (|u - v| : ℤ) / refinedNegSlopeDen := by
  have h : 0 < refinedNegSlopeDen := by norm_num only [refinedNegSlopeDen]
  rw [← sub_div, abs_div, abs_of_pos h, Int.cast_abs, Int.cast_sub]

/-- The curvature, endpoint slopes, and mass in a numerical certificate
are the rational costs used by the Fourier bound. -/
theorem refined_neg_common_cost_eq (j k : ℕ) :
    let v := refinedNegCommonNumerators (refinedSplineControls j) j k
    (refinedNegCostRat j k, refinedNegSlopesRat j k, refinedNegMassRat j k) =
      ((v.1 : ℚ) / refinedNegSlopeDen,
        ((v.2.1.1 : ℚ) / refinedNegSlopeDen, (v.2.1.2 : ℚ) / refinedNegSlopeDen),
        (v.2.2 : ℚ) / refinedNegMassDen) := by
  exact refined_neg_common_numerators_eq (refinedSplineControls j) j k

end PseudoPrime.PrimeTestBounds.MillerRabin
