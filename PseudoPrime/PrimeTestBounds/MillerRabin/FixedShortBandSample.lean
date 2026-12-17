/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandCurvature
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandSmall

/-! # Correction knots and their integer checks -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Signed correction digit at knot k. Each block uses 27 bits
with a bias of 2^26, so the normalized value is at most one in
absolute value regardless of the packed integer. -/
def bandDigit (z : ℤ) (k : ℕ) : ℤ :=
  z / (2 ^ 27) ^ k % (2 ^ 27) - 2 ^ 26

/-- The signed digit in units of one hundred-millionth. -/
noncomputable def bandSample (z : ℤ) (k : ℕ) : ℝ :=
  (bandDigit z k : ℝ) / 10 ^ 8

/-- The digit format alone bounds the size of each sample. -/
theorem band_sample_abs (z : ℤ) (k : ℕ) : |bandSample z k| ≤ 1 := by
  let q := z / (2 ^ 27) ^ k
  have hl : (0 : ℤ) ≤ q % (2 ^ 27) := Int.emod_nonneg _ (by decide)
  have hr : q % (2 ^ 27) < 2 ^ 27 := Int.emod_lt_of_pos _ (by decide)
  have ht : |bandDigit z k| ≤ (10 : ℤ) ^ 8 := by
    unfold bandDigit
    change |q % (2 ^ 27) - 2 ^ 26| ≤ (10 : ℤ) ^ 8
    rw [abs_le]
    constructor <;> linarith only [hl, hr]
  rw [bandSample, abs_div, abs_of_pos (by norm_num only : (0 : ℝ) < 10 ^ 8),
    div_le_iff₀ (by norm_num only : (0 : ℝ) < 10 ^ 8), one_mul]
  exact_mod_cast ht

/-- Test a sample after multiplication by the fourth power of the
frequency. All comparisons use the common spectral scale. -/
def BandBox.sampleCheck (p : BandBox) (w : ShortRow) (z : ℤ) (k : ℕ)
    (b : BandBounds) : Bool :=
  let r := bandMul p.root p.root
  let v := bandRound ((bandDigit z k : ℚ) / 10 ^ 8)
  bandWithin (bandSub (p.scaled w b) (bandMul v r)) (bandMul (bandRound (1 / 10 ^ 8)) r)

/-- A successful integer comparison bounds the error of one
correction sample uniformly in the bracketed frequency. -/
theorem BandBox.Valid.sample {p : BandBox} {w : ShortRow} {a : ℝ}
    (hp : p.Valid w (a ^ 2)) (ha : 0 < a) {z : ℤ} {k : ℕ} {b : BandBounds}
    (hb : b.Covers (w.bandAt a k)) (h : p.sampleCheck w z k b) :
    let c := w.bandC (a ^ 2)
    let d := -2 * c * w.bandU (a ^ 2)
    |bandCorrection w.mainTest a c d (k / 100) - bandSample z k| ≤ 1 / 10 ^ 8 := by
  have hv := band_round ((bandDigit z k : ℚ) / 10 ^ 8)
  have he := band_round (1 / 10 ^ 8)
  rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat] at hv
  rw [Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat] at he
  have hr := band_mul hp.1 hp.1
  have ht := within_bound h (band_sub (hp.scaled_mem hb) (band_mul hv hr)) (band_mul he hr)
  have hpos := mul_pos (sq_pos_of_pos ha) (sq_pos_of_pos ha)
  rw [← sub_mul, abs_mul, abs_of_pos hpos] at ht
  exact le_of_mul_le_mul_right ht hpos

end PseudoPrime.PrimeTestBounds.MillerRabin
