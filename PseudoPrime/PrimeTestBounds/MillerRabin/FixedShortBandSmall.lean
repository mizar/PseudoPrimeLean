/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandInside
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandCentral

/-! # Bounding both signed tests over a whole cell -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Check an absolute value against the lower endpoint of a budget
interval. The signed test uses this for both summands separately. -/
def bandWithin (I J : Analysis.IntegerInterval) : Bool :=
  decide (-J.lower ≤ I.lower ∧ I.upper ≤ J.lower)

private theorem within_bound {I J : Analysis.IntegerInterval} {x y : ℝ}
    (h : bandWithin I J) (hi : I.Contains bandScale x) (hj : J.Contains bandScale y) :
    |x| ≤ y := by
  obtain ⟨hl, hu⟩ := of_decide_eq_true h
  have hx := Analysis.interval_contains_of_bounds (S := ⟨-J.lower, J.lower⟩)
    (by decide : 0 < bandScale) hl hu hi
  apply le_trans _ hj.1
  rw [abs_le, ← neg_div, ← Int.cast_neg]
  exact hx

/-- Enclose the correction times the fourth power of the frequency.
Only the value coordinates of the two oscillators enter the expression. -/
def BandBox.scaled (p : BandBox) (w : ShortRow) (z : BandBounds) :=
  bandSub (bandMul (p.constant w) z.v) (bandMul (bandMul (p.correction w) p.root) z.u)

/-- The scaled enclosure gives a real bound for the same correction
at every point covered by the state. -/
theorem BandBox.Valid.scaled_mem {p : BandBox} {w : ShortRow} {a t : ℝ}
    (hp : p.Valid w (a ^ 2)) {z : BandBounds} (hz : z.Covers (bandState w.mainTest a t)) :
    let c := w.bandC (a ^ 2)
    let d := -2 * c * w.bandU (a ^ 2)
    (p.scaled w z).Contains bandScale (bandCorrection w.mainTest a c d t * (a ^ 2 * a ^ 2)) := by
  have hm := band_sub (band_mul hp.constant_mem hz.2.2.1)
    (band_mul (band_mul hp.correction_mem hp.1) hz.1)
  dsimp only [bandState] at hm
  dsimp only [bandCorrection, bandResponse]
  convert! hm using 1
  ring

/-- Allocate 32 billionths to the main spline and eight billionths
to the correction, checked after clearing its positive denominator. -/
def BandBox.small (p : BandBox) (w : ShortRow) (k : ℕ) (z : BandBounds) : Bool :=
  bandWithin (w.bandInput k) (bandRound (32 / 10 ^ 9)) &&
    bandWithin (p.scaled w (w.bandInside p.root k z))
      (bandMul (bandRound (8 / 10 ^ 9)) (bandMul p.root p.root))

/-- Interior containment and the two integer checks bound the sum of
absolute values, hence either choice of sign in the endpoint test. -/
theorem BandBox.Valid.small_bound {p : BandBox} {w : ShortRow} {a t : ℝ}
    (hp : p.Valid w (a ^ 2)) (hw : w.Valid) (hl : w.s * w.n = 1600)
    (ha : 0 < a) (ha' : a ≤ 1) {k : ℕ} (hk : k < 1600)
    {z : BandBounds} (hz : z.Covers (w.bandAt a (k + 1))) (hs : p.small w k z)
    (ht : t ∈ Set.Icc ((k : ℝ) / 100) (((k : ℝ) + 1) / 100)) :
    let c := w.bandC (a ^ 2)
    let d := -2 * c * w.bandU (a ^ 2)
    |w.mainTest t| + |bandCorrection w.mainTest a c d t| ≤ 4 / 10 ^ 8 := by
  obtain ⟨hf, hi⟩ := hw.band_inside hl ha ha' hp.1 hk hz ht
  simp only [small, Bool.and_eq_true] at hs
  obtain ⟨hs₁, hs₂⟩ := hs
  have h₁ := within_bound hs₁ hf (band_round (32 / 10 ^ 9))
  have h₂ := within_bound hs₂ (hp.scaled_mem hi)
    (band_mul (band_round (8 / 10 ^ 9)) (band_mul hp.1 hp.1))
  have hpos := mul_pos (sq_pos_of_pos ha) (sq_pos_of_pos ha)
  rw [abs_mul, abs_of_pos hpos] at h₂
  have h₃ := le_of_mul_le_mul_right h₂ hpos
  exact (add_le_add h₁ h₃).trans (by norm_num only)

end PseudoPrime.PrimeTestBounds.MillerRabin
