/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandSeries

/-! # Exact divided differences at the selected squared frequency -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Shift the series by removing its value at ρ and its linear factor.
The formula at each index is defined without dividing by y − ρ. -/
noncomputable def bandShift (f : ℕ → ℝ) (ρ : ℝ) (j : ℕ) : ℝ :=
  bandSeries f (j + 1) ρ

/-- Removing one factor leaves the majorant unchanged. The extra
power of one half in the tail cancels the geometric sum. -/
theorem BandTail.shift {f : ℕ → ℝ} {N : ℕ} {E ρ : ℝ} (h : BandTail f N E) (hr : |ρ| ≤ 1) :
    BandTail (bandShift f ρ) N E := by
  refine ⟨h.1, fun j ↦ ?_⟩
  rw [bandShift, Nat.add_right_comm j N 1]
  exact
    (h.bound hr (j + 1)).trans_eq
      (by
        rw [pow_succ]; ring)

private theorem shift_tail {f : ℕ → ℝ} {N : ℕ} {E ρ y : ℝ} (h : BandTail f N E) (hr : |ρ| ≤ 1)
    (hy : |y| ≤ 1) (n : ℕ) :
    bandSeries f (n + 1) y =
      bandSeries (bandShift f ρ) n y - ρ * bandSeries (bandShift f ρ) (n + 1) y := by
  have hs := h.shift hr
  rw [bandSeries, bandSeries, bandSeries, ← tsum_mul_left, ←
    (hs.summable hy n).tsum_sub ((hs.summable hy (n + 1)).mul_left ρ)]
  apply tsum_congr
  intro j
  rw [bandShift, bandShift, ← Nat.add_assoc j n 1, h.step hr (j + n + 1)]
  ring

/-- The divided difference identity holds also at y = ρ. Iterating
it gives the exact Taylor remainder needed at a double spectral zero. -/
theorem BandTail.difference {f : ℕ → ℝ} {N : ℕ} {E ρ y : ℝ} (h : BandTail f N E) (hr : |ρ| ≤ 1)
    (hy : |y| ≤ 1) (n : ℕ) :
    bandSeries f n y = bandSeries f n ρ + (y - ρ) * bandSeries (bandShift f ρ) n y := by
  rw [h.step hy n, h.step hr n, shift_tail h hr hy n, (h.shift hr).step hy n]
  simp only [bandShift]
  ring

/-- At a zero of the original series the first three shifts give
the linear and quadratic coefficients and the remaining cubic factor. -/
theorem BandTail.at_root {f : ℕ → ℝ} {N : ℕ} {E ρ y : ℝ} (h : BandTail f N E) (hr : |ρ| ≤ 1)
    (hy : |y| ≤ 1) (hz : bandSeries f 0 ρ = 0) :
    let b := bandShift f ρ
    let e := bandShift b ρ
    let w := y - ρ
    bandSeries f 0 y =
      w * (bandSeries b 0 ρ + w * (bandSeries e 0 ρ + w * bandSeries (bandShift e ρ) 0 y)) := by
  dsimp only
  rw [h.difference hr hy, hz, zero_add, (h.shift hr).difference hr hy,
    ((h.shift hr).shift hr).difference hr hy]

end PseudoPrime.PrimeTestBounds.MillerRabin
