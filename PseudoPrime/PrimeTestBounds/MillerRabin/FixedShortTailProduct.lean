/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortGammaRatio

/-! # Lower bounds on the signed exponential terms in the tail integral -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The reciprocal of exp(k/200), enclosed at the shared gamma scale.
Each step uses outward multiplication by the known ratio for 1/200. -/
def tailRatio : ℕ → ℕ × ℕ
  | 0 => (gammaScale, gammaScale)
  | k + 1 => gammaMul (tailRatio k) gammaUnit

/-- The integer recursion encloses the exact exponential by induction
on the mesh index. This includes the origin with no rounding error. -/
theorem tail_ratio_valid (k : ℕ) : GammaRatio (tailRatio k) (Real.exp (-(k : ℝ) / 200)) := by
  induction k with
  | zero =>
    simp only [GammaRatio, tailRatio, le_refl, Nat.cast_zero, neg_zero, zero_div, Real.exp_zero,
      one_mul, Set.mem_Icc, and_self]
  | succ k ih =>
    have h := ih.mul gamma_unit_valid
    rw [← Real.exp_add] at h
    rw [tailRatio, Nat.cast_succ, show -((k : ℝ) + 1) / 200 = -k / 200 + -1 / 200 by ring]
    exact h

/-- Bound the signed product z exp(k/200) in units of 1/gammaScale.
For negative z use the lower endpoint of the reciprocal interval. -/
def tailProduct (k : ℕ) (z : ℤ) : ℤ :=
  let p := tailRatio k
  z * gammaScale ^ 2 / ((if 0 ≤ z then p.2 else p.1 : ℕ) : ℤ)

private theorem reciprocal_product {w : ℝ} {d : ℕ} (z : ℤ) (hd : 0 < d)
    (h : (z : ℝ) * (Real.exp (-w) * gammaScale) ≤ z * d) :
    ((z * gammaScale ^ 2 / (d : ℤ) : ℤ) : ℝ) ≤ z * Real.exp w * gammaScale := by
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hd : (0 : ℝ) < d)
  have he := Int.ediv_mul_le (z * gammaScale ^ 2) (Int.natCast_ne_zero.mpr hd.ne')
  refine
    le_trans
      (by exact_mod_cast he :
        ((z * gammaScale ^ 2 / (d : ℤ) : ℤ) : ℝ) * d ≤ (z : ℝ) * gammaScale ^ 2)
      ?_
  have ht :=
    mul_le_mul_of_nonneg_right h (mul_nonneg (Real.exp_pos w).le (Nat.cast_nonneg gammaScale))
  rw [show
      (z : ℝ) * (Real.exp (-w) * gammaScale) * (Real.exp w * gammaScale) =
        z * gammaScale ^ 2 * (Real.exp (-w) * Real.exp w)
      by ring,
    ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at ht
  exact ht.trans_eq (by ring)

/-- Any positive lower digit suffices to certify the signed estimate.
The numerator is rounded toward negative infinity by integer division. -/
theorem tail_product_le (k : ℕ) (z : ℤ) (hp : 0 < (tailRatio k).1) :
    (tailProduct k z : ℝ) ≤ z * Real.exp (k / 200) * gammaScale := by
  have h := (tail_ratio_valid k).2
  rw [neg_div] at h
  unfold tailProduct
  dsimp only
  split
  · next
      hz =>
      have hd := (Nat.cast_pos.mpr hp : (0 : ℝ) < (tailRatio k).1).trans_le (h.1.trans h.2)
      exact
        reciprocal_product z (Nat.cast_pos.mp hd)
          (mul_le_mul_of_nonneg_left h.2 (by exact_mod_cast hz))
  · next hz =>
      exact
        reciprocal_product z hp
          (mul_le_mul_of_nonpos_left h.1 (by exact_mod_cast (le_of_not_ge hz)))

end PseudoPrime.PrimeTestBounds.MillerRabin
