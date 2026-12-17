/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandLimits

/-! # Direct mass thresholds from the two certified intervals -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Multiply either endpoint by the sign and keep the larger value.
This handles both signs with the same comparison. -/
noncomputable def bandUpper (I : Analysis.IntegerInterval) (s : ℝ) : ℝ :=
  max (s * (I.lower / (bandScale : ℝ))) (s * (I.upper / (bandScale : ℝ)))

/-- The selected endpoint dominates every signed value in the interval. -/
theorem band_upper {I : Analysis.IntegerInterval} {x : ℝ} (hx : I.Contains bandScale x) (s : ℝ) :
    s * x ≤ bandUpper I s := by
  rcases le_total s 0 with h | h
  · exact le_max_of_le_left (mul_le_mul_of_nonpos_left hx.1 h)
  exact le_max_of_le_right (mul_le_mul_of_nonneg_left hx.2 h)

/-- The signed direct mass for the correction fixed by a. At each
prime power use the guaranteed trace if its base is covered by X. -/
noncomputable def bandMass (w : ShortRow) (a s X : ℝ) : ℝ :=
  let c := w.bandC (a ^ 2)
  let d := -2 * c * w.bandU (a ^ 2)
  let b := bandCorrection w.mainTest a c d
  directMass 3 X (fun x ↦ w.mainTest x + s * b x)

/-- A lower bound on the direct mass suffices for the signed score
when its threshold covers the upper conductor and gamma contributions. -/
theorem BandLimits.Valid.score {b : BandLimits} {w : ShortRow} {a s L X T M : ℝ} (h : b.Valid w a)
    (hl : 0 ≤ L)
    (ht :
      2 * L * (1 + bandUpper b.center s) + 3 * (w.G / (w.W : ℝ) + bandUpper b.gamma s) + 0.016 - T ≤
        M)
    (hm : M ≤ bandMass w a s X) :
    let c := w.bandC (a ^ 2)
    let d := -2 * c * w.bandU (a ^ 2)
    bandFiniteScore w a c d s L X ≤ T := by
  have hc := mul_le_mul_of_nonneg_left (band_upper h.1 s) hl
  have hg := band_upper h.2 s
  dsimp only [bandMass] at hm
  dsimp only [bandFiniteScore]
  linarith only [hc, hg, ht, hm]

end PseudoPrime.PrimeTestBounds.MillerRabin
