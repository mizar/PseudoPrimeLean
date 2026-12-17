/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandState
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortRowTransfer

/-! # One exact step on the hundredth grid -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

namespace ShortRow

/-- The real slope on cell k is the normalized difference of
adjacent signed lags multiplied by the grid denominator. -/
noncomputable def bandSlopeAt (w : ShortRow) (k : ℕ) : ℝ :=
  100 * (w.node (k + 1) - w.node k)

/-- On every positive cell the symmetric test equals the affine
extension from the right knot. Both endpoints are included. -/
theorem Valid.band_line {w : ShortRow} (hw : w.Valid) {k : ℕ} (hk : k < w.s * w.n) :
    ∀ t ∈ Set.Icc ((k : ℝ) / 100) (((k : ℝ) + 1) / 100),
      w.mainTest t = w.node (k + 1) - (((k : ℝ) + 1) / 100 - t) * w.bandSlopeAt k := by
  intro t ht
  have h0 : 0 ≤ t := le_trans (div_nonneg (Nat.cast_nonneg k) (by norm_num only)) ht.1
  have hl : 1 / 100 * (k : ℝ) ≤ k / 100 := by rw [one_div, inv_mul_eq_div]
  have hr : ((k : ℝ) + 1) / 100 ≤ 1 / 100 * (k + 1) := by rw [one_div, inv_mul_eq_div]
  rw [mainTest, ← hw.test_eq h0, test, cellSpline_line (by norm_num only) hk hl hr w.node ht]
  unfold bandSlopeAt
  ring

/-- Scale the two terminal solutions at knot k. The backward
recursion starts at knot 1600 for each low row. -/
noncomputable def bandAt (w : ShortRow) (a : ℝ) (k : ℕ) :=
  bandState w.mainTest a (k / 100)

/-- Zero terminal data at the far end of the main test. -/
theorem band_at_end (w : ShortRow) (a : ℝ) : w.bandAt a 1600 = ⟨0, 0, 0, 0⟩ := by
  unfold bandAt
  rw [show (↑(1600 : ℕ) : ℝ) / 100 = 16 by norm_num only, band_state_end]

/-- The affine knot formula gives the same phase on every step.
This is the recurrence used to evaluate both solutions at zero. -/
theorem Valid.band_step {w : ShortRow} (hw : w.Valid) (hl : w.s * w.n = 1600) {a : ℝ} (ha : a ≠ 0)
    {k : ℕ} (hk : k < 1600) :
    w.bandAt a k =
      (w.bandAt a (k + 1)).back (a ^ 2) (1 / 100) (Real.cos (a / 100)) (Real.sin (a / 100) / a)
        (w.node (k + 1)) (w.bandSlopeAt k) := by
  have hc := (hw.band_main hl).1.1.2.1
  have hle : (k : ℝ) / 100 ≤ (k + 1) / 100 := by linarith only
  have he := band_state_back hc ha hle (hw.band_line (hl.symm ▸ hk))
  rw [show ((k : ℝ) + 1) / 100 - k / 100 = 1 / 100 by ring,
    show 1 / 100 * a = a / 100 by ring] at he
  simpa only [bandAt, Nat.cast_add, Nat.cast_one] using he

end ShortRow

end PseudoPrime.PrimeTestBounds.MillerRabin
