/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalBinaryPhase
public import PseudoPrime.Analysis.IntegerPhase
import PseudoPrime.Analysis.PiFiftyInternal
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalPhaseMove

/-! # Five integer squarings for an angle reduced modulo a full turn -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- After five squarings, the denominator of the initial input grid
is divided by 32. The Taylor numerator therefore uses the existing
integer polynomial with denominator 2^14 times 10^24. -/
def shortAngle (x : ℤ) : ℚ :=
  -(x : ℚ) / (2 ^ 9 * 10 ^ 24)

/-- Two integer Horner polynomials, one common rescaling and five
rounded squares compute a rational approximation to exp(i shortAngle). -/
def shortExp (x : ℤ) : ℚ × ℚ :=
  Analysis.gridPair (10 ^ 32)
    (Analysis.gridSquares (10 ^ 32)
      (Analysis.gridRescale (Nat.factorial 19 * (2 ^ 14 * 10 ^ 24) ^ 19) (10 ^ 32)
        (Analysis.phaseNumerators x))
      5)

/-- Clearing denominators and performing Euclidean division gives
the same result as the scaled Taylor approximation. -/
private theorem short_exp_eq (x : ℤ) :
    shortExp x = Analysis.rationalScaledPhase (10 ^ 32) (shortAngle x) 20 5 := by
  rw [shortExp, Analysis.grid_squares_eq (by decide), Analysis.grid_rescale_eq,
    Analysis.phase_numerators_eq, Analysis.rationalScaledPhase, shortAngle, div_div,
    show ((2 : ℚ) ^ 9 * 10 ^ 24) * 2 ^ 5 = 2 ^ 14 * 10 ^ 24 by norm_num only]

/-- For reduced arguments of magnitude at most four the initial Taylor
error is below 10^(-32). After five squares the error is below 10^(-29). -/
theorem short_exp_le (x : ℤ) (hx : |(shortAngle x : ℝ)| ≤ 4) :
    ‖Complex.exp (↑(shortAngle x : ℝ) * Complex.I) - Analysis.rationalComplexCast (shortExp x)‖ ≤
      1 / 10 ^ 29 := by
  have hr : |((shortAngle x / 2 ^ 5 : ℚ) : ℝ)| ≤ 1 / 8 := by
    norm_num only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, abs_div, abs_of_pos]
    linarith only [hx]
  have hp := pow_le_pow_left₀ (abs_nonneg _) hr 20
  have hs (j : ℕ) (hj : j < 5) : (Analysis.roundedSquareBudget (10 ^ 32) j : ℝ) ≤ 1 := by
    have ht := pow_le_pow_right₀ (by norm_num only : (1 : ℝ) ≤ 3) hj.le
    norm_num only [Analysis.roundedSquareBudget, Rat.cast_div, Rat.cast_sub, Rat.cast_mul,
      Rat.cast_pow, Rat.cast_ofNat, Rat.cast_natCast] at ht ⊢
    linarith only [ht]
  have he :=
    Analysis.norm_scaled_phase_error (by decide : 0 < 10 ^ 32) (shortAngle x) 20 5
      (by
        norm_num only; linarith only [hr])
      (by
        norm_num only [Nat.factorial] at hp ⊢; linarith only [hp])
      hs
  rw [short_exp_eq, Complex.ofReal_ratCast, mul_comm]
  exact
    he.trans
      (by
        norm_num only [Analysis.roundedSquareBudget, Rat.cast_div, Rat.cast_sub, Rat.cast_mul,
          Rat.cast_pow, Rat.cast_ofNat, Rat.cast_natCast])

/-- Nearest full turn using the rational lower bound on pi. The
validity check below does not rely on the choice being optimal. -/
def phaseTurns (v : ℚ) : ℤ :=
  ⌊v / (2 * chirpPi) + 1 / 2⌋

/-- Negated numerator on the reduced grid, rounded down once. -/
def phaseIndexShort (v : ℚ) : ℤ :=
  ⌊(2 * chirpPi * phaseTurns v - v) * (2 ^ 9 * 10 ^ 24)⌋

/-- Bound the discarded turns, reduced argument and grid error by
rational comparisons, without evaluating any exponential. -/
def shortCheck (v : ℚ) : Bool :=
  let t := phaseTurns v
  let x := shortAngle (phaseIndexShort v)
  decide (|t| ≤ 3000000 ∧ |x| ≤ 4 ∧ |v - 2 * chirpPi * t - x| ≤ 2 / 10 ^ 27)

/-- The rational approximation to pi costs less than 10^(-42) when
removing at most three million full turns. -/
private theorem turns_error {t : ℤ} (ht : |t| ≤ 3000000) :
    |2 * (chirpPi : ℝ) * t - 2 * Real.pi * t| ≤ 1 / 10 ^ 42 := by
  have hi : |(t : ℝ)| ≤ 3000000 := by exact_mod_cast ht
  have hp : |(chirpPi : ℝ) - Real.pi| ≤ 1 / 10 ^ 50 := by
    rw [chirpPi, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_ofNat]
    exact
      abs_le.mpr
        ⟨by linarith only [Analysis.pi_upper_fifty], by linarith only [Analysis.pi_lower_fifty]⟩
  rw [← sub_mul, ← mul_sub, abs_mul, abs_mul, abs_of_pos two_pos]
  exact
    (mul_le_mul (mul_le_mul_of_nonneg_left hp zero_le_two) hi (abs_nonneg _)
          (by norm_num only)).trans
      (by norm_num only)

/-- Removing an integral number of full turns leaves the argument
of the complex character unchanged modulo its period. -/
private theorem exp_sub_turns (v : ℝ) (t : ℤ) :
    Complex.exp (↑v * Complex.I) = Complex.exp (↑(v - 2 * Real.pi * t : ℝ) * Complex.I) := by
  rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_intCast, sub_mul, Complex.exp_sub, mul_comm _ (t : ℂ), mul_assoc,
    Complex.exp_int_mul_two_pi_mul_I, div_one]

/-- Full-turn reduction, one grid rounding and the integer polynomial
together meet the original one-in-ten-to-the-25 phase budget. -/
theorem short_check_sound {v : ℚ} (hs : shortCheck v = true) :
    ‖Complex.exp (↑(v : ℝ) * Complex.I) -
          Analysis.rationalComplexCast (shortExp (phaseIndexShort v))‖ ≤
      1 / 10 ^ 25 := by
  simp only [shortCheck, decide_eq_true_eq] at hs
  have hr := (Rat.cast_le (K := ℝ)).mpr hs.2.2
  have hx := (Rat.cast_le (K := ℝ)).mpr hs.2.1
  simp only [Rat.cast_abs, Rat.cast_sub, Rat.cast_mul, Rat.cast_intCast, Rat.cast_div, Rat.cast_pow,
    Rat.cast_ofNat] at hr hx
  have he := turns_error hs.1
  rw [exp_sub_turns _ (phaseTurns v)]
  refine
    (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add (phase_character_le _ _) (short_exp_le _ hx)).trans ?_)
  rw [abs_le] at hr he
  rw [← le_sub_iff_add_le, abs_le]
  constructor <;> linarith only [hr.1, hr.2, he.1, he.2]

/-- Test the one-block rotation using the reduced integer polynomial. -/
def shortRotation (q : ℤ × ℤ) (v : ℚ) : Bool :=
  shortCheck v && binaryClose q (shortExp (phaseIndexShort v))

/-- Passing the reduced rotation check gives one binary unit of error
at the exact rational angle used for each full block step. -/
theorem short_rotation_sound {q : ℤ × ℤ} {v : ℚ} (h : shortRotation q v = true) :
    ‖chirpDecode q - Complex.exp (↑(v : ℝ) * Complex.I)‖ ≤ 1 / 2 ^ 80 := by
  obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
  have he := short_check_sound ha
  rw [norm_sub_rev] at he
  exact
    (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add (binary_close_sound hb) he).trans (by norm_num only))

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
