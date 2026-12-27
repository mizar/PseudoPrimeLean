/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.IntegerIntervalComputed
public import PseudoPrime.Analysis.IntegerIntervalPhaseCells
import Mathlib.Tactic.Linarith

/-! # Computed scalar phase cells without intermediate witness tables -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- Propose outward integer endpoints for the reciprocal of an interval at
scale G. The candidate uses floor and ceiling integer divisions and is
accepted only through the existing reciprocal checker in the scalar cell. -/
def reciprocalCandidate (G : ℤ) (I : IntegerInterval) : IntegerInterval :=
  ⟨G ^ 2 / I.upper, -((-(G ^ 2)) / I.lower)⟩

/-- An interval containing x at positive scale bounds its absolute value by
the larger absolute integer endpoint divided by the scale. This supplies
the uniform displacement radius for computed continuous phase cells. -/
theorem interval_abs_le {I : IntegerInterval} {G : ℤ} {x : ℝ} (hg : 0 < G) (hx : I.Contains G x) :
    |x| ≤ ((max |I.lower| |I.upper| : ℤ) : ℝ) / G := by
  have hg' : (0 : ℝ) < G := (Int.cast_pos (R := ℝ)).mpr hg
  have hl : -(max |I.lower| |I.upper|) ≤ I.lower :=
    (neg_le_neg (le_max_left _ _)).trans (neg_abs_le _)
  have hu : I.upper ≤ max |I.lower| |I.upper| := (le_abs_self _).trans (le_max_right _ _)
  have hl' := div_le_div_of_nonneg_right ((Int.cast_le (R := ℝ)).mpr hl) hg'.le
  have hu' := div_le_div_of_nonneg_right ((Int.cast_le (R := ℝ)).mpr hu) hg'.le
  simp only [Int.cast_neg, neg_div] at hl'
  exact abs_le.mpr ⟨hl'.trans hx.1, hx.2.trans hu'⟩

/-- For an ordered positive interval and positive scale, the computed reciprocal
passes its check. -/
theorem reciprocalCandidate_check {G : ℤ} {I : IntegerInterval} (hg : 0 < G) (ha : 0 < I.lower)
    (hab : I.lower ≤ I.upper) :
    integerReciprocalCheck G I.lower I.upper (reciprocalCandidate G I).lower
        (reciprocalCandidate G I).upper =
      true := by
  let l := G ^ 2 / I.upper
  let u := -((-(G ^ 2)) / I.lower)
  have hb : 0 < I.upper := ha.trans_le hab
  have hl : l * I.upper ≤ G ^ 2 := Int.ediv_mul_le _ hb.ne'
  have hu : G ^ 2 ≤ u * I.lower := by
    simpa only [u, neg_mul, neg_neg] using neg_le_neg (Int.ediv_mul_le (-(G ^ 2)) ha.ne')
  have hu0 : 0 ≤ u := nonneg_of_mul_nonneg_left ((sq_nonneg G).trans hu) ha
  have hlu : l ≤ u :=
    Int.le_of_mul_le_mul_right (hl.trans (hu.trans (mul_le_mul_of_nonneg_left hab hu0))) hb
  apply decide_eq_true
  refine ⟨hg, ha, hab, hlu, ?_, ?_⟩
  · simpa only [reciprocalCandidate, l, pow_two] using hl
  · simpa only [reciprocalCandidate, u, pow_two] using hu

end PseudoPrime.Analysis
