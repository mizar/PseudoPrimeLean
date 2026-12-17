/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandOrigin
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortGammaRatio

/-! # Positive reciprocals and gamma ratios at the spectral scale -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Round the two rational endpoints outwards to the spectral scale. -/
def bandHull (l r : ℚ) : Analysis.IntegerInterval :=
  ⟨(bandRound l).lower, (bandRound r).upper⟩

/-- Enclose a real point between two rational bounds. -/
theorem band_hull {l r : ℚ} {x : ℝ} (hl : (l : ℝ) ≤ x) (hr : x ≤ (r : ℝ)) :
    (bandHull l r).Contains bandScale x := by
  exact ⟨(band_round l).1.trans hl, hr.trans (band_round r).2⟩

/-- Reverse the endpoints before taking positive reciprocals. -/
def bandInv (I : Analysis.IntegerInterval) :=
  bandHull ((bandScale : ℚ) / I.upper) ((bandScale : ℚ) / I.lower)

/-- A positive lower tick certifies inversion of every enclosed value. -/
theorem band_inv {I : Analysis.IntegerInterval} {x : ℝ} (hx : I.Contains bandScale x)
    (hl : 0 < I.lower) : (bandInv I).Contains bandScale x⁻¹ := by
  have hg : (0 : ℝ) < bandScale := Int.cast_pos.mpr (by decide)
  have hh := div_pos ((Int.cast_pos (R := ℝ)).mpr hl) hg
  have hp := hh.trans_le hx.1
  apply band_hull
  · rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, ← inv_div]
    exact (inv_le_inv₀ (hp.trans_le hx.2) hp).mpr hx.2
  · rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, ← inv_div]
    exact (inv_le_inv₀ hp hh).mpr hx.1

/-- Translate the shared exponential ratio intervals to spectral ticks. -/
def bandRatio (j : ℕ) :=
  let p := gammaRatioAt j
  bandHull ((p.1 : ℚ) / gammaScale) ((p.2 : ℚ) / gammaScale)

/-- The shared ratio at j is the geometric weight for the jth
Laplace term on the hundredth grid. -/
theorem band_ratio (j : ℕ) :
    (bandRatio j).Contains bandScale (Real.exp (-gridGammaRate j / 100)) := by
  have hg : (0 : ℝ) < gammaScale := Nat.cast_pos.mpr (by decide)
  have h := (gamma_ratio_valid j).2
  rw [show -gridGammaRate j / 100 = -(4 * (j : ℝ) + 1) / 200
      by
      unfold gridGammaRate
      ring]
  apply band_hull
  · rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
    exact (div_le_iff₀ hg).mpr h.1
  · rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
    exact (le_div_iff₀ hg).mpr h.2

end PseudoPrime.PrimeTestBounds.MillerRabin
