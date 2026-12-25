/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalQuarterPhase
import all PseudoPrime.Analysis.IntegerPhase
import all PseudoPrime.Analysis.RoundedEulerProduct

/-! # Integer checks for 48-bit prime phases -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Test whether both coordinates on the decimal grid round to the
given binary values within one unit, using integer comparisons only. -/
@[expose]
def shortPhaseClose (p q : ℤ × ℤ) : Bool :=
  Nat.ble (Int.natAbs (p.1 * 2 ^ 48 - q.1 * 10 ^ 21)) (10 ^ 21) &&
    Nat.ble (Int.natAbs (p.2 * 2 ^ 48 - q.2 * 10 ^ 21)) (10 ^ 21)

/-- Decode a complex pair with 48 fractional bits. -/
noncomputable def shortDecode (q : ℤ × ℤ) : ℂ :=
  Analysis.rationalComplexCast (Analysis.gridPair (2 ^ 48) q)

/-- Clearing the two fixed denominators makes the integer comparison
equivalent to a one-unit bound on a coordinate. -/
private theorem short_coord {a b : ℤ}
    (h : Nat.ble (Int.natAbs (a * 2 ^ 48 - b * 10 ^ 21)) (10 ^ 21) = true) :
    |(a : ℝ) / 10 ^ 21 - (b : ℝ) / 2 ^ 48| ≤ 1 / 2 ^ 48 := by
  have hi := (Int.ofNat_le.mpr (Nat.le_of_ble_eq_true h))
  rw [Int.natCast_natAbs] at hi
  have hr := (Int.cast_le (R := ℝ)).mpr hi
  simp only [Int.cast_abs, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Nat.cast_pow,
    Nat.cast_ofNat] at hr
  rw [abs_le] at hr ⊢
  constructor <;> linarith only [hr.1, hr.2]

/-- Coordinate checks imply a two-unit error on the decimal approximation
by the elementary bound on the complex norm. -/
theorem short_phase_close {p q : ℤ × ℤ} (h : shortPhaseClose p q = true) :
    ‖Analysis.rationalComplexCast (Analysis.gridPair (10 ^ 21) p) - shortDecode q‖ ≤
      2 / 2 ^ 48 := by
  obtain ⟨hx, hy⟩ := Bool.and_eq_true_iff.mp h
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re, Complex.sub_im, shortDecode, Analysis.rationalComplexCast,
    Analysis.gridPair, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  refine (add_le_add (short_coord hx) (short_coord hy)).trans ?_
  norm_num only

/-- A successful integer comparison certifies the negative phase to
three binary units, including quadrant reduction and Taylor error. -/
theorem short_phase_bound {x : ℕ} (hx : (x : ℝ) / 10 ^ 24 ≤ 60000) {q : ℤ × ℤ}
    (h : shortPhaseClose (quarterPhase x) q = true) :
    ‖Complex.exp (Complex.I * (↑(-(x : ℚ) / 10 ^ 24 : ℚ) : ℂ)) - shortDecode q‖ ≤ 3 / 2 ^ 48 := by
  exact
    (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add (quarter_phase_error hx) (short_phase_close h)).trans (by norm_num only))

/-- A checked center phase, one unit for its argument error, one unit
for the amplitude with its endpoint rotation and one rounded product
give a seed accurate to eight units for the factor recurrence. -/
theorem short_phase_seed {x : ℕ} (hx : (x : ℝ) / 10 ^ 24 ≤ 60000) {q : ℤ × ℤ}
    (h : shortPhaseClose (quarterPhase x) q = true) {a b r w : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (he : ‖a - Complex.exp (Complex.I * (↑(-(x : ℚ) / 10 ^ 24 : ℚ) : ℂ))‖ ≤ 1 / 2 ^ 48)
    (hr : ‖r - b‖ ≤ 1 / 2 ^ 48) (hw : ‖w - shortDecode q * r‖ ≤ 1 / 2 ^ 48) :
    ‖w - a * b‖ ≤ 8 / 2 ^ 48 := by
  have hp : ‖shortDecode q - a‖ ≤ 4 / 2 ^ 48 := by
    rw [norm_sub_rev]
    exact
      (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
        ((add_le_add he (short_phase_bound hx h)).trans (by norm_num only))
  have hu : ‖shortDecode q‖ ≤ 2 := by
    linarith only [norm_sub_norm_le (shortDecode q) a, ha, hp]
  refine (norm_sub_le_norm_sub_add_norm_sub w (shortDecode q * r) (a * b)).trans ?_
  rw [show shortDecode q * r - a * b = shortDecode q * (r - b) + (shortDecode q - a) * b by ring]
  refine (add_le_add hw (norm_add_le _ _)).trans ?_
  rw [norm_mul, norm_mul]
  have h₁ := mul_le_mul hu hr (norm_nonneg _) (by norm_num only : (0 : ℝ) ≤ 2)
  have h₂ := mul_le_of_le_one_right (norm_nonneg (shortDecode q - a)) hb
  linarith only [hp, h₁, h₂]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
