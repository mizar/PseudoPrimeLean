/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPhaseRotation644
import all PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPhaseArithmetic644
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100Bounds
import all PseudoPrime.Analysis.LogTaylorBounds
import all PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPhaseShort

/-! # Shared input certificates for the five section 122 phase endpoints -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A common scale with 23 fractional bits for both endpoint families. -/
private def scale : ℤ :=
  8388608

private theorem scale_pos : 0 < scale := by decide

/-- Lower ordinate endpoints in units of 1/1024, in the order of the
height-100 certificate. The check below also covers the added 1/100. -/
private def ordinateUnits : Fin 29 → ℤ :=
  ![14473, 21526, 25611, 31155, 33725, 38488, 41900, 44366, 49157, 50968, 54241, 57800, 60771,
    62291, 66675, 68689, 71215, 73796, 77521, 78996, 81241, 84900, 86769, 89523, 90940, 94711,
    96922, 98171, 101203]

/-- The original rational rounding of each 1/100-wide bracket. -/
private def ordinateFormula (i : Fin 29) : Analysis.IntegerInterval :=
  let l := AnalyticNumberTheory.RiemannZeta.lowZero100Lower i
  let a := Analysis.roundedConstant scale l.num l.den
  let b := Analysis.roundedConstant scale (l + 1 / 100).num (l + 1 / 100).den
  ⟨a.lower, b.upper⟩

/-- The scale is divisible by 1024 and the interval width rounds up to 83887 ticks.
Use only these two integers in every subsequent angle and denominator. -/
private def ordinates (i : Fin 29) : Analysis.IntegerInterval :=
  let a := ordinateUnits i * 8192
  ⟨a, a + 83887⟩

/-- Check the two endpoints once per ordinate to transfer the original bounds. -/
private theorem ordinates_eq (i : Fin 29) : ordinates i = ordinateFormula i := by
  have h :
    ∀ j : Fin 29,
      (ordinates j).lower = (ordinateFormula j).lower ∧
        (ordinates j).upper = (ordinateFormula j).upper := by
    decide +kernel
  exact congrArg₂ Analysis.IntegerInterval.mk (h i).1 (h i).2

private theorem rational_box (q : ℚ) :
    (Analysis.roundedConstant scale q.num q.den).Contains scale (q : ℝ) := by
  have hd : (0 : ℤ) < (q.den : ℤ) := Int.natCast_pos.mpr q.den_pos
  have h := Analysis.roundedConstant_contains (p := q.num) scale_pos hd
  simpa only [Int.cast_natCast, Rat.cast_def] using h

private theorem ordinates_sound {g : Fin 29 → ℝ}
    (hl : AnalyticNumberTheory.RiemannZeta.LowZero100LowerBounds g)
    (hu : AnalyticNumberTheory.RiemannZeta.LowZero100UpperBounds g) (i : Fin 29) :
    (ordinates i).Contains scale (g i) := by
  rw [ordinates_eq]
  have h := (rational_box (AnalyticNumberTheory.RiemannZeta.lowZero100Lower i)).1.trans (hl i)
  have h' := (rational_box (AnalyticNumberTheory.RiemannZeta.lowZero100Lower i + 1 / 100)).2
  norm_num only [Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at h'
  exact ⟨h, (hu i).trans h'⟩

private def halfBox : Analysis.IntegerInterval :=
  Analysis.roundedConstant scale 1 2

private def poleBox : Analysis.IntegerInterval :=
  Analysis.roundedConstant scale 107 100

private def reciprocalBox (A : Analysis.IntegerInterval) : Analysis.IntegerInterval :=
  ⟨scale * scale / A.upper, -(-(scale * scale) / A.lower)⟩

private def inverseHalf (i : Fin 29) : Analysis.IntegerInterval :=
  reciprocalBox (phaseInverseDenom scale halfBox (ordinates i))

private def inversePole (i : Fin 29) : Analysis.IntegerInterval :=
  reciprocalBox (phaseInverseDenom scale poleBox (ordinates i))

private theorem inverse_half_valid (i : Fin 29) :
    Analysis.integerReciprocalCheck scale (phaseInverseDenom scale halfBox (ordinates i)).lower
        (phaseInverseDenom scale halfBox (ordinates i)).upper (inverseHalf i).lower
        (inverseHalf i).upper =
      true := by
  have h :
    ∀ j : Fin 29,
      Analysis.integerReciprocalCheck scale (phaseInverseDenom scale halfBox (ordinates j)).lower
          (phaseInverseDenom scale halfBox (ordinates j)).upper (inverseHalf j).lower
          (inverseHalf j).upper =
        true := by
    decide +kernel
  exact h i

private theorem inverse_pole_valid (i : Fin 29) :
    Analysis.integerReciprocalCheck scale (phaseInverseDenom scale poleBox (ordinates i)).lower
        (phaseInverseDenom scale poleBox (ordinates i)).upper (inversePole i).lower
        (inversePole i).upper =
      true := by
  have h :
    ∀ j : Fin 29,
      Analysis.integerReciprocalCheck scale (phaseInverseDenom scale poleBox (ordinates j)).lower
          (phaseInverseDenom scale poleBox (ordinates j)).upper (inversePole j).lower
          (inversePole j).upper =
        true := by
    decide +kernel
  exact h i

private def coefficientRat (j : ℕ) : ℚ :=
  let c (k : ℕ) : ℚ := if k ≤ 5 then (120 / (5 - k).factorial) * (2687 / 1000) ^ (5 - k) else 0
  57 / 100 * c j - c (j + 1)

private theorem coefficient_cast (j : ℕ) : (coefficientRat j : ℝ) = quarterPhaseCoeff644 j := by
  unfold coefficientRat quarterPhaseCoeff644
  simp only [Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat]
  split <;> split <;>
    simp only [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_pow,
      Rat.cast_zero]

/-- Store the six outward-rounded coefficients once. For larger
indices the definition retains the general rational formula. -/
private def coefficientBoxes (j : ℕ) : Analysis.IntegerInterval :=
  if hj : j < 6 then
    (![⟨-1516669649, -1516669648⟩, ⟨-2008538687, -2008538686⟩, ⟨-1778699415, -1778699414⟩,
          ⟨-633483016, -633483015⟩, ⟨535116015, 535116016⟩, ⟨573780787, 573780788⟩] :
        Fin 6 → Analysis.IntegerInterval)
      ⟨j, hj⟩
  else Analysis.roundedConstant scale (coefficientRat j).num (coefficientRat j).den

/-- The stored dyadic endpoints coincide with outward rounding for every index.
Checking each of the six pairs avoids rational arithmetic in the recurrence. -/
private theorem coefficientBoxes_sound (j : ℕ) :
    (coefficientBoxes j).Contains scale (quarterPhaseCoeff644 j) := by
  let box (i : ℕ) := Analysis.roundedConstant scale (coefficientRat i).num (coefficientRat i).den
  have he : coefficientBoxes j = box j := by
    by_cases h : j < 6
    · have hc :
        ∀ k : Fin 6,
          (coefficientBoxes k).lower = (box k).lower ∧
            (coefficientBoxes k).upper = (box k).upper := by
        decide +kernel
      exact congrArg₂ Analysis.IntegerInterval.mk (hc ⟨j, h⟩).1 (hc ⟨j, h⟩).2
    · exact dite_eq_right h
  rw [he, ← coefficient_cast]
  exact rational_box _

private def normalizationBox : Analysis.IntegerInterval :=
  ⟨22123, 22124⟩

private theorem normalization_sound :
    normalizationBox.Contains scale
      (4 * ((107 / 100 : ℝ) ^ 5 * Real.exp (-(107 / 100) * (2687 / 1000)) / 120)) := by
  have hu :=
    Analysis.exp_le_taylor_add_two_next (x := (287509 / 100000 : ℝ)) (n := 13) (by norm_num only)
      (by norm_num only)
  have hl := Real.sum_le_exp_of_nonneg (by norm_num only : (0 : ℝ) ≤ 287509 / 100000) 13
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_ofNat,
    Nat.cast_zero, Nat.cast_one] at hu hl
  have h₁ := one_div_le_one_div_of_le (Real.exp_pos _) hu
  have h₂ := one_div_le_one_div_of_le (by norm_num only) hl
  rw [one_div (Real.exp _), ← Real.exp_neg] at h₁ h₂
  unfold normalizationBox scale Analysis.IntegerInterval.Contains
  norm_num only [Int.cast_ofNat]
  exact ⟨by linarith only [h₁], by linarith only [h₂]⟩

/-- Compute the pole coefficient from the sixth power of its reciprocal. -/
private def shiftedBoxesRaw (i : Fin 29) :=
  phasePoleBox scale poleBox (ordinates i) (inversePole i)

/-- Evaluate the rational coefficient in inverse powers, cancelling the
positive powers before any rounding. -/
private def unshiftedBoxesRaw (i : Fin 29) :=
  let U := phaseInverseBox scale halfBox (ordinates i) (inverseHalf i)
  let V := phaseInverseBox scale poleBox (ordinates i) (inversePole i)
  Analysis.roundedComplexProduct scale (normalizationBox, ⟨0, 0⟩)
    (Analysis.roundedComplexProduct scale U (recipHorner scale V coefficientBoxes 6 0))

/-- Rounded shifted rectangles shared by the 29-ordinate endpoint sums. -/
private def shiftedBoxes : Fin 29 → Analysis.IntegerInterval × Analysis.IntegerInterval :=
  ![(⟨-3, 2⟩, ⟨-3, 0⟩), (⟨-2, 2⟩, ⟨-3, 0⟩), (⟨-2, 3⟩, ⟨-3, 2⟩), (⟨-2, 3⟩, ⟨-3, 2⟩),
    (⟨-2, 3⟩, ⟨-3, 2⟩), (⟨-2, 3⟩, ⟨-3, 2⟩), (⟨-2, 3⟩, ⟨-3, 2⟩), (⟨-2, 3⟩, ⟨-3, 2⟩),
    (⟨-2, 3⟩, ⟨-3, 2⟩), (⟨-2, 3⟩, ⟨-3, 2⟩), (⟨-2, 3⟩, ⟨-3, 2⟩), (⟨-3, 3⟩, ⟨-3, 3⟩),
    (⟨-3, 3⟩, ⟨-3, 3⟩), (⟨-3, 3⟩, ⟨-3, 3⟩), (⟨-3, 3⟩, ⟨-3, 3⟩), (⟨-3, 3⟩, ⟨-3, 3⟩),
    (⟨-3, 3⟩, ⟨-3, 3⟩), (⟨-3, 3⟩, ⟨-3, 3⟩), (⟨-3, 3⟩, ⟨-3, 3⟩), (⟨-3, 3⟩, ⟨-3, 3⟩),
    (⟨-3, 3⟩, ⟨-3, 3⟩), (⟨-3, 3⟩, ⟨-3, 3⟩), (⟨-3, 3⟩, ⟨-3, 3⟩), (⟨-3, 3⟩, ⟨-3, 3⟩),
    (⟨-3, 3⟩, ⟨-3, 3⟩), (⟨-3, 3⟩, ⟨-3, 3⟩), (⟨-3, 3⟩, ⟨-3, 3⟩), (⟨-3, 3⟩, ⟨-3, 3⟩),
    (⟨-3, 3⟩, ⟨-3, 3⟩)]

/-- Verify each shifted rectangle against the interval expression once.
Both coordinates and both ends are checked before the table is reused. -/
private theorem shifted_checked (i : Fin 29) : shiftedBoxes i = shiftedBoxesRaw i := by
  fin_cases i <;> exact phase_rectangle_eq (by decide +kernel)

/-- Rounded unshifted rectangles shared by the 29-ordinate endpoint sums. -/
private def unshiftedBoxes : Fin 29 → Analysis.IntegerInterval × Analysis.IntegerInterval :=
  ![(⟨20004, 20094⟩, ⟨342, 356⟩), (⟨9041, 9070⟩, ⟨104, 108⟩), (⟨6387, 6404⟩, ⟨62, 64⟩),
    (⟨4316, 4327⟩, ⟨34, 36⟩), (⟨3683, 3692⟩, ⟨27, 28⟩), (⟨2828, 2835⟩, ⟨18, 19⟩),
    (⟨2386, 2392⟩, ⟨14, 15⟩), (⟨2128, 2134⟩, ⟨11, 13⟩), (⟨1734, 1738⟩, ⟨8, 9⟩),
    (⟨1613, 1616⟩, ⟨7, 9⟩), (⟨1424, 1427⟩, ⟨6, 7⟩), (⟨1254, 1257⟩, ⟨5, 6⟩), (⟨1134, 1137⟩, ⟨4, 5⟩),
    (⟨1080, 1082⟩, ⟨4, 5⟩), (⟨942, 945⟩, ⟨3, 4⟩), (⟨888, 890⟩, ⟨3, 4⟩), (⟨825, 828⟩, ⟨2, 3⟩),
    (⟨769, 771⟩, ⟨2, 3⟩), (⟨697, 699⟩, ⟨2, 3⟩), (⟨671, 673⟩, ⟨2, 3⟩), (⟨634, 637⟩, ⟨1, 2⟩),
    (⟨580, 583⟩, ⟨1, 2⟩), (⟨556, 559⟩, ⟨1, 2⟩), (⟨522, 525⟩, ⟨1, 2⟩), (⟨506, 508⟩, ⟨1, 2⟩),
    (⟨467, 469⟩, ⟨1, 2⟩), (⟨446, 448⟩, ⟨1, 2⟩), (⟨434, 436⟩, ⟨1, 2⟩), (⟨408, 410⟩, ⟨1, 2⟩)]

/-- Verify each unshifted rectangle against the interval expression once.
Both coordinates and both ends are checked before the table is reused. -/
private theorem unshifted_checked (i : Fin 29) : unshiftedBoxes i = unshiftedBoxesRaw i := by
  fin_cases i <;> exact phase_rectangle_eq (by decide +kernel)

private theorem line_box (a t : ℝ) {A T : Analysis.IntegerInterval} (ha : A.Contains scale a)
    (ht : T.Contains scale t) :
    Analysis.complexIntervalContains A T scale ((a : ℂ) + Complex.I * t) := by
  simp only [Analysis.complexIntervalContains, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    mul_zero, sub_zero, add_zero, one_mul, zero_add]
  exact ⟨ha, ht⟩

private theorem shifted_boxes_sound {g : Fin 29 → ℝ}
    (hl : AnalyticNumberTheory.RiemannZeta.LowZero100LowerBounds g)
    (hu : AnalyticNumberTheory.RiemannZeta.LowZero100UpperBounds g) (i : Fin 29) :
    Analysis.complexIntervalContains (shiftedBoxes i).1 (shiftedBoxes i).2 scale
      (quarterPhasePole644 (g i)) := by
  rw [shifted_checked]
  have h :=
    line_box (107 / 100) (g i)
      (show poleBox.Contains scale (107 / 100 : ℝ) by
        simpa only [poleBox, Int.cast_ofNat] using
          Analysis.roundedConstant_contains (p := 107) scale_pos (by decide : (0 : ℤ) < 100))
      (ordinates_sound hl hu i)
  rw [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_ofNat] at h
  exact phase_pole_box_sound scale_pos h (inverse_pole_valid i)

private theorem unshifted_boxes_sound {g : Fin 29 → ℝ}
    (hl : AnalyticNumberTheory.RiemannZeta.LowZero100LowerBounds g)
    (hu : AnalyticNumberTheory.RiemannZeta.LowZero100UpperBounds g) (i : Fin 29) :
    Analysis.complexIntervalContains (unshiftedBoxes i).1 (unshiftedBoxes i).2 scale
      (quarterPhaseRational644 (g i)) := by
  rw [unshifted_checked]
  have hp :=
    line_box (107 / 100) (g i)
      (show poleBox.Contains scale (107 / 100 : ℝ) by
        simpa only [poleBox, Int.cast_ofNat] using
          Analysis.roundedConstant_contains (p := 107) scale_pos (by decide : (0 : ℤ) < 100))
      (ordinates_sound hl hu i)
  have hh :=
    line_box (1 / 2) (g i)
      (show halfBox.Contains scale (1 / 2 : ℝ) by
        simpa only [halfBox, Int.cast_one, Int.cast_ofNat] using
          Analysis.roundedConstant_contains (p := 1) scale_pos (by decide : (0 : ℤ) < 2))
      (ordinates_sound hl hu i)
  simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] at hp hh
  exact
    phase_recip_sound scale_pos (phase_inverse_box_sound scale_pos hh (inverse_half_valid i))
      (phase_inverse_box_sound scale_pos hp (inverse_pole_valid i)) coefficientBoxes_sound
      normalization_sound

private def piBox : Analysis.IntegerInterval :=
  ⟨26353589, 26353590⟩

private theorem pi_box_sound : piBox.Contains scale Real.pi := by
  unfold piBox scale Analysis.IntegerInterval.Contains
  norm_num only [Int.cast_ofNat]
  exact ⟨by linarith only [Real.pi_gt_d20], by linarith only [Real.pi_lt_d20]⟩

private def angle (A : Analysis.IntegerInterval) (i : Fin 29) (b : Bool) :=
  phaseAngle644 scale A (ordinates i) b

private def quarterTurn (A : Analysis.IntegerInterval) (i : Fin 29) (b : Bool) : ℤ :=
  let X := angle A i b
  (X.lower + X.upper + piBox.lower / 2) / piBox.lower

private def rotations (A : Analysis.IntegerInterval) (i : Fin 29) (b : Bool) :=
  shortRotation scale (quarterTurn A i b) (angle A i b) piBox

/-- Sum only the 29 lower integer coordinates needed for the endpoint inequality. -/
private def endpointSum (A : Analysis.IntegerInterval) : ℤ :=
  phaseTicks 29
    (fun i ↦
      (phaseTermBox scale (unshiftedBoxes i) (shiftedBoxes i) (rotations A i false)
          (rotations A i true)).lower)

private theorem endpoint_sound {g : Fin 29 → ℝ}
    (hl : AnalyticNumberTheory.RiemannZeta.LowZero100LowerBounds g)
    (hu : AnalyticNumberTheory.RiemannZeta.LowZero100UpperBounds g) {A : Analysis.IntegerInterval}
    {x : ℝ} (hA : A.Contains scale x)
    (hc : ∀ i b, |phaseCenter644 scale (quarterTurn A i b) (angle A i b) piBox| ≤ scale) :
    2 * (endpointSum A : ℝ) / (scale : ℝ) ≤
      pairedPhase g (fun i ↦ quarterPhaseKernel644 (g i)) x := by
  rw [mul_div_assoc, endpointSum, phase_ticks_eq]
  have hr (i : Fin 29) (b : Bool) :
    Analysis.complexIntervalContains (rotations A i b).1 (rotations A i b).2 scale
      (Complex.exp (Complex.I * (((if b then x + 2687 / 1000 else x) * g i : ℝ) : ℂ))) := by
    have ha : (angle A i b).Contains scale ((if b then x + 2687 / 1000 else x) * g i) := by
      cases b
      · exact (phase_angle_boxes_644 scale_pos hA (ordinates_sound hl hu i)).1
      · exact (phase_angle_boxes_644 scale_pos hA (ordinates_sound hl hu i)).2
    exact
      short_rotation_sound scale_pos ha pi_box_sound (hc i b)
        (by norm_num only [scale, Int.cast_ofNat])
  exact
    phase_endpoint_boxes_lower_644 scale_pos g x unshiftedBoxes shiftedBoxes
      (fun i ↦ rotations A i false) (fun i ↦ rotations A i true) (unshifted_boxes_sound hl hu)
      (shifted_boxes_sound hl hu) (fun i ↦ hr i false) (fun i ↦ hr i true)

/-- Eight terms about 256 enclose twice the logarithm of the positive radius.
Test the two proposed ticks directly as half-scaled logarithm bounds. -/
private theorem radius_log_box {r : ℚ} {a b : ℤ}
    (h :
      Analysis.rationalLogIntervalCheck r 8 8 ((a : ℚ) / (2 * scale)) ((b : ℚ) / (2 * scale)) =
        true) :
    (⟨a, b⟩ : Analysis.IntegerInterval).Contains scale (2 * Real.log (r : ℝ)) := by
  have hlog := Analysis.rationalLogIntervalCheck_sound h
  norm_num only [scale, Rat.cast_div, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_intCast,
    Int.cast_ofNat] at hlog
  unfold Analysis.IntegerInterval.Contains scale
  norm_num only [Int.cast_ofNat]
  exact ⟨by linarith only [hlog.1], by linarith only [hlog.2]⟩

private theorem endpoint_rational_lower {g : Fin 29 → ℝ} {x : ℝ} {A : Analysis.IntegerInterval}
    (hl : AnalyticNumberTheory.RiemannZeta.LowZero100LowerBounds g)
    (hu : AnalyticNumberTheory.RiemannZeta.LowZero100UpperBounds g) (hbox : A.Contains scale x)
    (hc : ∀ i b, |phaseCenter644 scale (quarterTurn A i b) (angle A i b) piBox| ≤ scale) {B : ℚ}
    (hb : B ≤ 2 * (endpointSum A : ℚ) / (scale : ℚ)) :
    (B : ℝ) ≤ pairedPhase g (fun i ↦ quarterPhaseKernel644 (g i)) x := by
  have h := (Rat.cast_le (K := ℝ)).2 hb
  simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_intCast] at h
  exact h.trans (endpoint_sound hl hu hbox hc)

/-- The paired low-zero phase at radius 316 is at least 1842/1000000. -/
theorem quarter_phase_endpoint_644_316 {g : Fin 29 → ℝ}
    (hl : AnalyticNumberTheory.RiemannZeta.LowZero100LowerBounds g)
    (hu : AnalyticNumberTheory.RiemannZeta.LowZero100UpperBounds g) :
    (1842 / 1000000 : ℝ) ≤
      pairedPhase g (fun i ↦ quarterPhaseKernel644 (g i)) (2 * Real.log (316)) := by
  have h := radius_log_box (r := 316) (a := 96565280) (b := 96565374) (by decide +kernel)
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h
  simpa only [Rat.cast_div, Rat.cast_ofNat] using
    endpoint_rational_lower hl hu h (by decide +kernel) (B := 1842 / 1000000) (by decide +kernel)

/-- The paired low-zero phase at radius 320 is at least 3371/1000000. -/
theorem quarter_phase_endpoint_644_320 {g : Fin 29 → ℝ}
    (hl : AnalyticNumberTheory.RiemannZeta.LowZero100LowerBounds g)
    (hu : AnalyticNumberTheory.RiemannZeta.LowZero100UpperBounds g) :
    (3371 / 1000000 : ℝ) ≤
      pairedPhase g (fun i ↦ quarterPhaseKernel644 (g i)) (2 * Real.log (320)) := by
  have h := radius_log_box (r := 320) (a := 96776276) (b := 96776447) (by decide +kernel)
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h
  simpa only [Rat.cast_div, Rat.cast_ofNat] using
    endpoint_rational_lower hl hu h (by decide +kernel) (B := 3371 / 1000000) (by decide +kernel)

/-- The paired low-zero phase at radius 1287 / 4 is at least 4133/1000000. -/
theorem quarter_phase_endpoint_644_32175 {g : Fin 29 → ℝ}
    (hl : AnalyticNumberTheory.RiemannZeta.LowZero100LowerBounds g)
    (hu : AnalyticNumberTheory.RiemannZeta.LowZero100UpperBounds g) :
    (4133 / 1000000 : ℝ) ≤
      pairedPhase g (fun i ↦ quarterPhaseKernel644 (g i)) (2 * Real.log (1287 / 4)) := by
  have h := radius_log_box (r := 1287 / 4) (a := 96867750) (b := 96867971) (by decide +kernel)
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h
  simpa only [Rat.cast_div, Rat.cast_ofNat] using
    endpoint_rational_lower hl hu h (by decide +kernel) (B := 4133 / 1000000) (by decide +kernel)

/-- The paired low-zero phase at radius 1609 / 5 is at least 4152/1000000. -/
theorem quarter_phase_endpoint_644_3218 {g : Fin 29 → ℝ}
    (hl : AnalyticNumberTheory.RiemannZeta.LowZero100LowerBounds g)
    (hu : AnalyticNumberTheory.RiemannZeta.LowZero100UpperBounds g) :
    (4152 / 1000000 : ℝ) ≤
      pairedPhase g (fun i ↦ quarterPhaseKernel644 (g i)) (2 * Real.log (1609 / 5)) := by
  have h := radius_log_box (r := 1609 / 5) (a := 96870356) (b := 96870578) (by decide +kernel)
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h
  simpa only [Rat.cast_div, Rat.cast_ofNat] using
    endpoint_rational_lower hl hu h (by decide +kernel) (B := 4152 / 1000000) (by decide +kernel)

/-- The paired low-zero phase at radius 322 is at least 4227/1000000. -/
theorem quarter_phase_endpoint_644_322 {g : Fin 29 → ℝ}
    (hl : AnalyticNumberTheory.RiemannZeta.LowZero100LowerBounds g)
    (hu : AnalyticNumberTheory.RiemannZeta.LowZero100UpperBounds g) :
    (4227 / 1000000 : ℝ) ≤
      pairedPhase g (fun i ↦ quarterPhaseKernel644 (g i)) (2 * Real.log (322)) := by
  have h := radius_log_box (r := 322) (a := 96880777) (b := 96881005) (by decide +kernel)
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h
  simpa only [Rat.cast_div, Rat.cast_ofNat] using
    endpoint_rational_lower hl hu h (by decide +kernel) (B := 4227 / 1000000) (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
