/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandLine
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandThreshold
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortSubCell

/-! # Signed integer knots for the direct mass -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Integer interpolation data for a direct test through height 12.1.
The denominator is positive, every knot has magnitude at most two,
and every chord approximates the test to 0.0000016 on its closed cell. -/
structure BandApprox (f : ℝ → ℝ) (v : ℕ → ℤ) (D : ℕ) : Prop where
  positive : 0 < D
  bound : ∀ k, |(v k : ℝ) / D| ≤ 2
  error :
    ∀ k : ℕ,
      k < 1210 →
        ∀ u ∈ Set.Icc (0 : ℝ) 1,
          |f ((k + u) / 100) - bandLine (v k / (D : ℝ)) (v (k + 1) / (D : ℝ)) u| ≤ 0.0000016

/-- Signed test at a fixed frequency and multiplier. -/
noncomputable def ShortRow.bandTestAt (w : ShortRow) (a s x : ℝ) :=
  let c := w.bandC (a ^ 2)
  let d := -2 * c * w.bandU (a ^ 2)
  w.mainTest x + s * bandCorrection w.mainTest a c d x

/-- Clear the energy and sample denominators at the same time,
retaining the exact main lag and the rounded signed correction. -/
def ShortRow.bandKnots (w : ShortRow) (z s : ℤ) (k : ℕ) : ℤ :=
  10 ^ 8 * w.lag k + s * w.W * bandDigit z k

/-- Recover the real signed knot from the combined numerator. -/
theorem ShortRow.Valid.band_knots {w : ShortRow} (hw : w.Valid) (z s : ℤ) (k : ℕ) :
    (w.bandKnots z s k : ℝ) / ((↑(10 ^ 8 * w.W : ℕ)) : ℝ) = w.node k + s * bandSample z k := by
  have hp : (0 : ℝ) < w.W := Nat.cast_pos.mpr hw.positive
  simp only [bandKnots, node, bandSample, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
    Int.cast_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [div_eq_iff (mul_pos (by norm_num only : (0 : ℝ) < 10 ^ 8) hp).ne', add_mul,
    mul_left_comm ((w.lag k : ℝ) / w.W), div_mul_cancel₀ _ hp.ne']
  ring

/-- The main test on a hundredth is exactly the chord through the
two adjacent normalized knots. -/
theorem ShortRow.Valid.band_chord_main {w : ShortRow} (hw : w.Valid) (hl : w.s * w.n = 1600) {k : ℕ}
    (hk : k < 1210) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    w.mainTest ((k + u) / 100) = bandLine (w.node k) (w.node (k + 1)) u := by
  have hi : k < w.s * w.n := by
    rw [hl]; exact hk.trans (by decide)
  rw [hw.band_line hi _ ⟨by linarith only [hu.1], by linarith only [hu.2]⟩, bandSlopeAt, bandLine]
  ring

/-- The checked correction chords give a uniform approximation
for either signed test. The main test adds no interpolation error. -/
theorem BandTrack.approx {w : ShortRow} {a : ℝ} {z : ℤ} (h : BandTrack w a z 0) (hw : w.Valid)
    (hl : w.s * w.n = 1600) (ha : 0 < a) {s : ℤ} (hs : |(s : ℝ)| ≤ 1) :
    BandApprox (w.bandTestAt a s) (w.bandKnots z s) (10 ^ 8 * w.W) := by
  refine ⟨Nat.mul_pos (by decide) hw.positive, ?_, ?_⟩
  · intro k
    rw [hw.band_knots]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact
      (add_le_add (hw.node_abs k)
            (mul_le_mul hs (band_sample_abs z k) (abs_nonneg _) zero_le_one)).trans
        (by norm_num only)
  intro k hk u hu
  rw [hw.band_knots, hw.band_knots, ShortRow.bandTestAt, hw.band_chord_main hl hk hu]
  have ht := mul_le_mul hs (h.chord hw hl ha hk hu) (abs_nonneg _) zero_le_one
  rw [← abs_mul, one_mul] at ht
  apply le_trans _ ht
  apply le_of_eq
  congr 1
  unfold bandLine
  ring

end PseudoPrime.PrimeTestBounds.MillerRabin
