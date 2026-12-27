/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.QuarterPhase
public import PseudoPrime.Analysis.IntegerIntervalPhase
public import PseudoPrime.Analysis.IntegerIntervalComputed

/-! # Quarter-turn rotations of complex integer intervals -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- Compute an outward-rounded interval for `x - k * π / 2` from input intervals for `x` and
`π`, an integer quarter-turn count, and a common integer scale. The product uses four endpoint
products and works for either sign of `k`. The result supplies the phase-reduction checker. -/
def quarterRemainder (G k : ℤ) (X P : IntegerInterval) : IntegerInterval :=
  X.add (roundedProduct G (roundedConstant G k 2) P).neg

/-- At positive scale, the computed remainder interval contains the exact phase remainder when
the input intervals contain `x` and the true value of `π`. Outward-rounded multiplication and
interval negation handle negative quarter turns without assuming a particular rounding choice. -/
theorem quarterRemainder_contains {G k : ℤ} {X P : IntegerInterval} {x : ℝ} (hG : 0 < G)
    (hx : X.Contains G x) (hpi : P.Contains G Real.pi) :
    (quarterRemainder G k X P).Contains G (x - (k : ℝ) * (Real.pi / 2)) := by
  have hc := roundedConstant_contains (p := k) (d := 2) hG (by decide)
  have hp := roundedProduct_contains hG hc hpi
  have hr := IntegerInterval.add_contains hx (IntegerInterval.neg_contains hp)
  have he : x - (k : ℝ) * (Real.pi / 2) = x + -(((k : ℝ) / 2) * Real.pi) := by ring
  rw [he]
  exact hr

/-- If both integer endpoints lie within `d` ticks of `c`, every real point in the interval lies
within `d / G` of `c / G` at positive scale. The two integer comparisons provide the perturbation
bound needed when a rational Taylor center approximates the exact reduced phase. -/
theorem interval_center_distance {G c d : ℤ} {B : IntegerInterval} {r : ℝ} (hG : 0 < G)
    (hr : B.Contains G r) (hl : c - d ≤ B.lower) (hu : B.upper ≤ c + d) :
    |r - (c : ℝ) / G| ≤ (d : ℝ) / G := by
  have hg : (0 : ℝ) < G := Int.cast_pos.mpr hG
  have hlo : ((c : ℝ) - d) / G ≤ r := by
    have hc : (c : ℝ) - d ≤ B.lower := by exact_mod_cast hl
    exact (div_le_div_of_nonneg_right hc hg.le).trans hr.1
  have hhi : r ≤ ((c : ℝ) + d) / G := by
    have hc : (B.upper : ℝ) ≤ (c : ℝ) + d := by exact_mod_cast hu
    exact hr.2.trans (div_le_div_of_nonneg_right hc hg.le)
  rw [abs_le]
  constructor
  · rw [sub_div] at hlo
    linarith only [hlo]
  · rw [add_div] at hhi
    linarith only [hhi]

/-- Rotate a complex rectangle by one of four exact quarter turns. The input intervals enclose
the real and imaginary coordinates at a common scale; the output swaps or negates them as needed.
No multiplication, rounding, or indexed certificate list is needed for this rotation. -/
def quarterRotate (R I : IntegerInterval) : Fin 4 → IntegerInterval × IntegerInterval
  | 0 => (R, I)
  | 1 => (I.neg, R)
  | 2 => (R.neg, I.neg)
  | 3 => (I, R.neg)

/-- A checked residue modulo four transports complex interval containment through an integer
power of `I`. The four cases use exact coordinate swaps and negation. This supplies the rotation
step of the reduced-phase checker for positive or negative integer quarter turns. -/
theorem quarterRotate_contains (R I : IntegerInterval) (G : ℤ) (z : ℂ) (k : ℤ) (j : Fin 4)
    (hj : k % 4 = j.val) (hz : complexIntervalContains R I G z) :
    complexIntervalContains (quarterRotate R I j).1 (quarterRotate R I j).2 G
      (z * Complex.I ^ k) := by
  rw [I_zpow_mod_four, hj]
  fin_cases j
  · simpa only [Fin.val_zero, Nat.cast_zero, zpow_zero, mul_one, quarterRotate] using hz
  · simpa only [Fin.val_one, Nat.cast_one, zpow_one, quarterRotate, complexIntervalContains,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero,
      zero_add, sub_eq_add_neg, add_zero] using
      (show (I.neg.Contains G (-z.im) ∧ R.Contains G z.re) from
        ⟨IntegerInterval.neg_contains hz.2, hz.1⟩)
  · simpa only [Fin.val_fin_le, Nat.cast_ofNat, zpow_ofNat, Complex.I_sq, mul_neg, mul_one,
      quarterRotate, complexIntervalContains, Complex.neg_re, Complex.neg_im] using
      (show (R.neg.Contains G (-z.re) ∧ I.neg.Contains G (-z.im)) from
        ⟨IntegerInterval.neg_contains hz.1, IntegerInterval.neg_contains hz.2⟩)
  · have hi : Complex.I ^ 3 = -Complex.I := by
      rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ, Complex.I_sq, neg_one_mul]
    simpa only [Fin.val_fin_le, Nat.cast_ofNat, zpow_ofNat, hi, mul_neg, quarterRotate,
      complexIntervalContains, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_add, sub_eq_add_neg, add_zero,
      neg_neg] using
      (show (I.Contains G z.im ∧ R.neg.Contains G (-z.re)) from
        ⟨hz.2, IntegerInterval.neg_contains hz.1⟩)

end PseudoPrime.Analysis
