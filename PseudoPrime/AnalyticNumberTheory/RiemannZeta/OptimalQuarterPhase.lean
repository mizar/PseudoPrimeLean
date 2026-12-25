/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalBoxUnsigned
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortPhaseFields
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalPhaseMove
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Direct Taylor evaluation within the nearest quadrant -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Evaluate the phase of the centered remainder r - quarterUnit/2.
Conjugation handles negative remainders without any rounded square. -/
@[expose]
def localPhase (r : ℕ) : ℤ × ℤ :=
  if quarterUnit / 2 ≤ r then boxPhaseNat 0 (r - quarterUnit / 2)
  else
    let p := boxPhaseNat 0 (quarterUnit / 2 - r)
    (p.1, -p.2)

/-- Decode the two signed coordinates on the phase grid. -/
private def phaseCast (p : ℤ × ℤ) : ℂ :=
  Analysis.rationalComplexCast (Analysis.gridPair (10 ^ 21) p)

/-- Direct evaluation of the 20 Taylor terms on the enlarged interval
costs less than 10^(-19), including rounding to the integer grid. -/
private theorem direct_phase {x : ℕ} (hx : x ≤ quarterUnit / 2) :
    ‖Complex.exp (↑(-(x : ℝ) / 10 ^ 24 : ℝ) * Complex.I) - phaseCast (boxPhaseNat 0 x)‖ ≤
      1 / 10 ^ 19 := by
  let v : ℚ := -(x : ℚ) / 10 ^ 24
  have hv : |(v : ℝ)| ≤ 0.786 := by
    have hu : (x : ℝ) ≤ 785398163397448309615000 := by exact_mod_cast hx
    rw [show v = -(x : ℚ) / 10 ^ 24 from rfl, Rat.cast_div, Rat.cast_neg, Rat.cast_natCast,
      Rat.cast_pow, Rat.cast_ofNat]
    exact abs_le.mpr ⟨by linarith only [hu], by linarith only [Nat.cast_nonneg (α := ℝ) x]⟩
  have ht :=
    Analysis.norm_phaseTaylor_error v 20
      (by
        norm_num only; linarith only [hv])
  have hr :=
    Analysis.norm_rationalComplexRound_error (by decide : 0 < 10 ^ 21)
      (Analysis.rationalPhaseTaylor v 20)
  rw [norm_sub_rev] at hr
  have hp := pow_le_pow_left₀ (abs_nonneg _) hv 20
  rw [phaseCast, box_phase_nat_eq, box_phase_grid_eq 0 (by decide), Analysis.rationalScaledPhase,
    pow_zero, div_one, Analysis.rationalRoundedSquareIter,
    show -(x : ℝ) / 10 ^ 24 = (v : ℝ) by
      rw [show v = -(x : ℚ) / 10 ^ 24 from rfl, Rat.cast_div, Rat.cast_neg, Rat.cast_natCast,
        Rat.cast_pow, Rat.cast_ofNat],
    Complex.ofReal_ratCast, mul_comm]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add ht hr).trans ?_)
  norm_num only [Nat.factorial] at hp ⊢
  linarith only [hp]

/-- Negating the second coordinate implements conjugation. -/
private theorem phase_cast_conj (p : ℤ × ℤ) :
    phaseCast (p.1, -p.2) = (starRingEnd ℂ) (phaseCast p) := by
  apply Complex.ext <;>
    simp only [phaseCast, Analysis.gridPair, Analysis.rationalComplexCast, Complex.conj_re,
      Complex.conj_im, Int.cast_neg, neg_div, Rat.cast_neg]

/-- Conjugate the direct approximation if the nearest quadrant is above
the input. The signed remainder has absolute value at most half a quadrant. -/
private theorem local_phase_error {r : ℕ} (hr : r < quarterUnit) :
    ‖Complex.exp (↑(((quarterUnit / 2 : ℕ) - (r : ℝ)) / 10 ^ 24 : ℝ) * Complex.I) -
          phaseCast (localPhase r)‖ ≤
      1 / 10 ^ 19 := by
  rw [localPhase]
  split
  next
    h =>
    have ht : r - quarterUnit / 2 ≤ quarterUnit / 2 :=
      Nat.sub_le_iff_le_add.mpr (hr.le.trans (by decide))
    have he : ((quarterUnit / 2 : ℕ) : ℝ) - r = -((r - quarterUnit / 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub h, neg_sub]
    rw [he]
    exact direct_phase ht
  next h =>
    have hle := le_of_not_ge h
    have ht := direct_phase (Nat.sub_le (quarterUnit / 2) r)
    rw [phase_cast_conj, ← Nat.cast_sub hle]
    rw [← Complex.norm_conj, map_sub, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal, neg_div, Complex.ofReal_neg, neg_mul_neg] at ht
    exact ht

/-- Rotate a grid point clockwise by q quarter turns. All coordinate
permutations and sign changes are exact. -/
@[expose]
def quarterTurn (q : ℕ) (p : ℤ × ℤ) : ℤ × ℤ :=
  let k := q % 4
  if k = 0 then p else if k = 1 then (p.2, -p.1) else if k = 2 then (-p.1, -p.2) else (-p.2, p.1)

/-- Four exact rotations give the identity, so only the residue is needed. -/
private theorem turn_mod (q : ℕ) : (-Complex.I) ^ q = (-Complex.I) ^ (q % 4) := by
  have he : (-Complex.I) ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, neg_sq, Complex.I_sq, neg_sq, one_pow]
  calc
    _ = (-Complex.I) ^ (q % 4 + 4 * (q / 4)) := by rw [Nat.mod_add_div]
    _ = _ := by rw [pow_add, pow_mul, he, one_pow, mul_one]

/-- The signed permutation agrees with multiplication by the exact phase. -/
private theorem turn_cast (q : ℕ) (p : ℤ × ℤ) :
    phaseCast (quarterTurn q p) = phaseCast p * (-Complex.I) ^ q := by
  rw [quarterTurn, turn_mod]
  have h := Nat.mod_lt q (by decide : 0 < 4)
  generalize q % 4 = k at h ⊢
  interval_cases k <;> apply Complex.ext <;>
    norm_num only [phaseCast, Analysis.gridPair, Analysis.rationalComplexCast, Int.cast_neg,
      neg_div, Rat.cast_neg, pow_succ, pow_zero, mul_one, mul_neg, Complex.mul_I_re,
      Complex.mul_I_im, Complex.neg_re, Complex.neg_im, neg_neg, neg_mul, one_mul, ← mul_assoc,
      ite_true, ite_false]

/-- Rounding to the nearest quarter turn uses fewer than 40000 rotations.
The error from the decimal approximation to π/2 is at most 2 × 10^(-16). -/
private theorem quarter_drift {x q r : ℕ} (hx : (x : ℝ) / 10 ^ 24 ≤ 60000)
    (he : r + quarterUnit * q = x + quarterUnit / 2) :
    |-(x : ℝ) / 10 ^ 24 - ((((quarterUnit / 2 : ℕ) : ℝ) - r) / 10 ^ 24 - q * (Real.pi / 2))| ≤
      2 / 10 ^ 16 := by
  have hh : (r : ℝ) + 1570796326794896619230000 * q = x + 785398163397448309615000 := by
    exact_mod_cast he
  have hu : (q : ℝ) < 40000 := by linarith only [hx, hh, Nat.cast_nonneg (α := ℝ) r]
  have hp := mul_le_mul_of_nonneg_left Real.pi_gt_d20.le (Nat.cast_nonneg (α := ℝ) q)
  have hq := mul_le_mul_of_nonneg_left Real.pi_lt_d20.le (Nat.cast_nonneg (α := ℝ) q)
  rw [show quarterUnit / 2 = 785398163397448309615000 from rfl, Nat.cast_ofNat]
  exact abs_le.mpr ⟨by linarith only [hh, hp], by linarith only [hh, hq, hu]⟩

/-- Reinsert the exact quarter turns without changing the local error. -/
private theorem rotated_error {r : ℕ} (hr : r < quarterUnit) (q : ℕ) :
    ‖Complex.exp
            (↑((((quarterUnit / 2 : ℕ) : ℝ) - r) / 10 ^ 24 - q * (Real.pi / 2) : ℝ) * Complex.I) -
          phaseCast (quarterTurn q (localPhase r))‖ ≤
      1 / 10 ^ 19 := by
  rw [turn_cast, Complex.ofReal_sub, sub_mul,
    sub_eq_add_neg _ ((↑((q : ℝ) * (Real.pi / 2)) : ℂ) * Complex.I), Complex.exp_add,
    Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_div Real.pi, Complex.ofReal_ofNat,
    mul_assoc, ← mul_neg, ← neg_mul, ← neg_div, Complex.exp_natCast_mul,
    Complex.exp_neg_pi_div_two_mul_I, ← sub_mul, norm_mul, norm_pow, norm_neg, Complex.norm_I,
    one_pow, mul_one]
  exact local_phase_error hr

/-- Reduce an angle in units of 10^(-24) to the nearest quadrant before
evaluating a single Taylor polynomial and restoring the signs. -/
@[expose]
def quarterPhase (x : ℕ) : ℤ × ℤ :=
  let y := x + quarterUnit / 2
  quarterTurn (y / quarterUnit) (localPhase (y % quarterUnit))

/-- On [0,60000] the direct quadrant computation has the same error
allowance as the four-square period calculation. -/
theorem quarter_phase_error {x : ℕ} (hx : (x : ℝ) / 10 ^ 24 ≤ 60000) :
    ‖Complex.exp (Complex.I * (↑(-(x : ℚ) / 10 ^ 24 : ℚ) : ℂ)) -
          Analysis.rationalComplexCast (Analysis.gridPair (10 ^ 21) (quarterPhase x))‖ ≤
      3 / 10 ^ 16 := by
  let y := x + quarterUnit / 2
  have hd := (phase_character_le _ _).trans (quarter_drift hx (Nat.mod_add_div y quarterUnit))
  have he := rotated_error (Nat.mod_lt y (by decide : 0 < quarterUnit)) (y / quarterUnit)
  rw [mul_comm, ← Complex.ofReal_ratCast, Rat.cast_div, Rat.cast_neg, Rat.cast_natCast,
    Rat.cast_pow, Rat.cast_ofNat]
  exact
    (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hd he).trans (by norm_num only))

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
