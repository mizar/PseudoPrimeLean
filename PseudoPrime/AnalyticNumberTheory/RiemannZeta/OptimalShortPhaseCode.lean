/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.Analysis.ChirpParts
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortUnsigned

/-! # Correctness of the packed quarter phases -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Grouping the twenty terms into four progressions gives exactly the original
initial coordinates at the zero-square scale, by reduction of the four indices. -/
private theorem start_eq (a : ℕ) : shortTaylorStart a = boxStart (a * 2 ^ (17 - 0)) := by
  rfl

/-- Taking the nonnegative part commutes with division by the decimal scale.
For a negative numerator both sides vanish, including in the saturated case. -/
private theorem decimal_div (z : ℤ) : z.toNat / 10 ^ 21 = (z / 10 ^ 21).toNat := by
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    Analysis.div_nonneg_part z (by decide : 0 < (10 : ℕ) ^ 21)

/-- For any input field n, incorporating the bias before division gives the
rounded, offset coordinate. Move the integer offset inside Euclidean division. -/
private theorem positive_code (n : ℕ) :
    shortPositiveField n = (shortBinary (n - 2 * 10 ^ 21) + 2 ^ 50).toNat := by
  unfold shortPositiveField shortBinary
  rw [← Int.add_mul_ediv_right _ _ (by decide : (10 : ℤ) ^ 21 ≠ 0), ← decimal_div]
  have he :
    ((n : ℤ) - 2 * 10 ^ 21) * 2 ^ 48 + 5 * 10 ^ 20 + 2 ^ 50 * 10 ^ 21 =
      ↑(n * 2 ^ 48 + (2 ^ 49 * 10 ^ 21 + 5 * 10 ^ 20) : ℕ) := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  rw [he, Int.toNat_natCast]
  rfl

/-- For any input field n, rounding the negated value gives the second formula.
Take the nonnegative part of the whole numerator to account for natural subtraction. -/
private theorem negative_code (n : ℕ) :
    shortNegativeField n = (shortBinary (-(n - 2 * 10 ^ 21)) + 2 ^ 50).toNat := by
  unfold shortNegativeField shortBinary
  rw [← Int.add_mul_ediv_right _ _ (by decide : (10 : ℤ) ^ 21 ≠ 0), ← decimal_div]
  have he :
    -((n : ℤ) - 2 * 10 ^ 21) * 2 ^ 48 + 5 * 10 ^ 20 + 2 ^ 50 * 10 ^ 21 =
      ↑(6 * 2 ^ 48 * 10 ^ 21 + 5 * 10 ^ 20 : ℕ) - ↑(n * 2 ^ 48 : ℕ) := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  rw [he, Int.toNat_sub]
  rfl

/-- Encode the decimal pair p after rounding both coordinates to the binary grid.
This is the reference for the exact rotation and the saturation fallback. -/
def shortPhaseFields (p : ℤ × ℤ) : ℕ :=
  shortEncode (shortBinary p.1, shortBinary p.2)

/-- The residue of q selects the same signed coordinates as the exact quarter turn.
The four cases preserve the order of negation and rounding. -/
private theorem turn_code_eq (q : ℕ) (x y : ℤ) :
    shortTurnFields q (shortBinary x + 2 ^ 50).toNat (shortBinary (-x) + 2 ^ 50).toNat
        (shortBinary y + 2 ^ 50).toNat (shortBinary (-y) + 2 ^ 50).toNat =
      shortPhaseFields (quarterTurn q (x, y)) := by
  simp only [shortTurnFields, Bool.cond_eq_ite, Nat.beq_eq, quarterTurn,
    show Nat.mod q 4 = q % 4 from rfl]
  split_ifs <;> rfl

/-- Unbiasing p and conjugating for a negative argument gives the same packed
result. Check both signs with the exact formulas for each rounded field. -/
private theorem pack_start_eq (q : ℕ) (b : Bool) (p : ℕ × ℕ) :
    shortPackStart q b p =
      shortPhaseFields
        (quarterTurn q
          ((p.1 : ℤ) - 2 * 10 ^ 21,
            bif b then (p.2 : ℤ) - 2 * 10 ^ 21 else -((p.2 : ℤ) - 2 * 10 ^ 21))) := by
  cases b <;>
    simp only [shortPackStart, Bool.cond_false, Bool.cond_true, positive_code, negative_code,
      ← turn_code_eq, neg_neg]

/-- Apply the sign of the remainder to a decimal pair z without changing its real part.
This separates conjugation from the Taylor calculation in the correctness proof. -/
private def signPair (b : Bool) (z : ℤ × ℤ) : ℤ × ℤ :=
  (z.1, bif b then z.2 else -z.2)

/-- For a nonnegative remainder the selected phase is z itself, by reduction. -/
private theorem sign_positive (z : ℤ × ℤ) : signPair true z = z := by
  rfl

/-- A negative remainder conjugates z, by reduction of the Boolean sign. -/
private theorem sign_negative (z : ℤ × ℤ) : signPair false z = (z.1, -z.2) := by
  rfl

/-- Increasing the nonnegative argument only increases a group of five Taylor terms.
Use monotonicity of each natural Horner step to bound the subtracted terms. -/
private theorem taylor_group_mono {x y : ℕ} (h : x ≤ y) (j : ℕ) :
    shortTaylorGroup x j ≤ shortTaylorGroup y j := by
  unfold shortTaylorGroup
  refine Nat.add_le_add le_rfl (Nat.mul_le_mul h ?_)
  refine Nat.add_le_add le_rfl (Nat.mul_le_mul h ?_)
  refine Nat.add_le_add le_rfl (Nat.mul_le_mul h ?_)
  exact Nat.add_le_add le_rfl (Nat.mul_le_mul h le_rfl)

/-- If the negative sum d is at most the common denominator, adding two offsets
before subtraction leaves at least one unit after scaling and integer division. -/
private theorem initial_positive (v : ℕ) {d : ℕ} (hd : d ≤ boxNatWeight 0) :
    0 < (2 * boxNatWeight 0 + v - d) * 10 ^ 21 / boxNatWeight 0 := by
  have h : boxNatWeight 0 + d ≤ 2 * boxNatWeight 0 + v := by
    rw [two_mul]
    exact (Nat.add_le_add le_rfl hd).trans (Nat.le_add_right _ _)
  exact
    Nat.div_pos ((Nat.le_sub_of_add_le h).trans (Nat.le_mul_of_pos_right _ (by decide)))
      (by decide +kernel)

/-- Both Taylor fields are positive for any angle a within half a quarter turn.
Bound the negative sums at the right endpoint, then test the two integer inequalities. -/
private theorem short_fields_pos {a : ℕ} (ha : a ≤ quarterUnit / 2) :
    0 < (shortTaylorStart a).1 * (shortTaylorStart a).2 := by
  have hx := Nat.mul_le_mul ha (le_refl (2 ^ 17))
  have hu := Nat.mul_le_mul hx hx
  have hv := Nat.mul_le_mul hu hu
  exact
    Nat.mul_pos
      (initial_positive _ ((Nat.mul_le_mul hu (taylor_group_mono hv 2)).trans (by decide +kernel)))
      (initial_positive _ ((Nat.mul_le_mul hx (taylor_group_mono hv 1)).trans (by decide +kernel)))

/-- On the reduced interval both Taylor fields are positive. The signed
reference therefore selects the directly encoded pair for either sign. -/
private theorem phase_at_eq (q : ℕ) (b : Bool) {a : ℕ} (ha : a ≤ quarterUnit / 2) :
    shortPhaseAt q b a = shortPhaseFields (quarterTurn q (signPair b (boxPhaseNat 0 a))) := by
  have hp : ¬((shortTaylorStart a).1 * (shortTaylorStart a).2 == 0) = true := fun h =>
    (short_fields_pos ha).ne' (eq_of_beq h)
  simp only [signPair, shortPhaseAt, boxPhaseNat, boxSteps, ← start_eq, ite_eq_right hp]
  exact pack_start_eq _ _ _

/-- Both branches encode the local phase after q turns for a remainder below one
quarter turn. In each branch the absolute angle is at most half a quarter turn. -/
private theorem remainder_code_eq (q r : ℕ) (hr : r < quarterUnit) :
    shortRemainderCode q r = shortPhaseFields (quarterTurn q (localPhase r)) := by
  by_cases h : quarterUnit / 2 ≤ r
  · have ht : r - quarterUnit / 2 ≤ quarterUnit / 2 :=
      Nat.sub_le_iff_le_add.mpr (hr.le.trans (by decide))
    simp only [shortRemainderCode, localPhase, ite_eq_left h, phase_at_eq _ _ ht, sign_positive]
  · simp only [shortRemainderCode, localPhase, ite_eq_right h,
      phase_at_eq _ _ (Nat.sub_le (quarterUnit / 2) r), sign_negative]

/-- Every encoded center is exactly the reference result. Separate the two signs
of the remainder and use the checked rotation formula, including at the halfway point. -/
theorem short_center_code_eq (a : ℕ) : shortCenterCode a = shortEncode (shortCenter a) := by
  unfold shortCenterCode
  rw [remainder_code_eq _ _ (Nat.mod_lt _ (by decide))]
  rfl

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
