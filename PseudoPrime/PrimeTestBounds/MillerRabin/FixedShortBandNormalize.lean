/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandSweep

/-! # Normalization of the centered spectrum at a bracketed root -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

namespace ShortRow

/-- The first Taylor coefficient of the scaled centered transform
at squared frequency ρ. Its reciprocal normalizes the expansion. -/
noncomputable def bandFirst (w : ShortRow) (ρ : ℝ) : ℝ :=
  bandSeries (bandShift (bandCoeffs w.height) ρ) 0 ρ

/-- The second coefficient before normalization by the first. -/
noncomputable def bandSecond (w : ShortRow) (ρ : ℝ) : ℝ :=
  bandSeries (bandShift (bandShift (bandCoeffs w.height) ρ) ρ) 0 ρ

/-- The third divided difference at y, retaining the exact tail
of the cosine series even when y equals ρ. -/
noncomputable def bandThird (w : ShortRow) (ρ y : ℝ) : ℝ :=
  bandSeries (bandShift (bandShift (bandShift (bandCoeffs w.height) ρ) ρ) ρ) 0 y

/-- The constant multiplying the second terminal solution. The
factor 10^24 combines the grid width and the squared series scale. -/
noncomputable def bandC (w : ShortRow) (ρ : ℝ) : ℝ :=
  (w.W : ℝ) / 10 ^ 24 * (w.bandFirst ρ)⁻¹ ^ 2

/-- The normalized quadratic coefficient used to cancel the linear
term of the auxiliary transform at the root. -/
noncomputable def bandU (w : ShortRow) (ρ : ℝ) : ℝ :=
  w.bandSecond ρ * (w.bandFirst ρ)⁻¹

/-- For a paired low row, the exact series equals the centered
transform after scaling. Squaring gives the main spectrum. -/
theorem Valid.series_square {w : ShortRow} (hw : w.Valid) (hl : w.s * w.n = 1600) (hp : w.Paired)
    (t : ℝ) :
    (w.W : ℝ) / 10 ^ 24 * (splineAngularFourier w.mainTest t).re =
      bandSeries (bandCoeffs w.height) 0 (t ^ 2) ^ 2 := by
  have h0 : w.fine = fun i ↦ (w.height i : ℝ) := by
    funext i
    rw [fine, hp.1, Nat.div_one]
  have h1 (i : ℕ) (hi : i < 800) : w.fine (799 - i) = w.fine (800 + i) := by
    rw [h0]
    exact congrArg Int.cast (hp.2 ⟨i, hi⟩).1
  rw [hw.band_square hl h1, h0, band_series_cosine, ← mul_div_assoc,
    div_eq_iff (mul_ne_zero (by norm_num only) (Nat.cast_ne_zero.mpr hw.positive.ne'))]
  ring

/-- Factoring the exact series at the chosen root gives the first
identity required by the inner expansion. -/
theorem Valid.normalized_square {w : ShortRow} (hw : w.Valid) (hl : w.s * w.n = 1600)
    (hp : w.Paired) {a t : ℝ} (ha : a ^ 2 ≤ 1) (ht : t ^ 2 ≤ 1)
    (hz : (splineAngularFourier w.mainTest a).re = 0) (hb : w.bandFirst (a ^ 2) ≠ 0) :
    let ρ := a ^ 2
    let x := t ^ 2 - ρ
    let v := w.bandThird ρ (t ^ 2) * (w.bandFirst ρ)⁻¹
    w.bandC ρ * (splineAngularFourier w.mainTest t).re =
      x ^ 2 * (1 + w.bandU ρ * x + v * x ^ 2) ^ 2 := by
  have h := hw.series_square hl hp a
  rw [hz, mul_zero, eq_comm, sq_eq_zero_iff] at h
  have hh := band_coeff_tail (z := w.height) (fun i hi ↦ (hp.2 ⟨i, hi⟩).2)
  have h1 :=
    hh.at_root ((abs_of_nonneg (sq_nonneg a)).le.trans ha)
      ((abs_of_nonneg (sq_nonneg t)).le.trans ht) h
  change
    bandSeries (bandCoeffs w.height) 0 (t ^ 2) =
      (t ^ 2 - a ^ 2) *
        (w.bandFirst (a ^ 2) +
          (t ^ 2 - a ^ 2) *
            (w.bandSecond (a ^ 2) + (t ^ 2 - a ^ 2) * w.bandThird (a ^ 2) (t ^ 2))) at h1
  dsimp only [bandC, bandU]
  rw [mul_right_comm, hw.series_square hl hp t, h1, ← mul_pow, mul_assoc, mul_pow]
  congr 2
  linear_combination mul_inv_cancel₀ hb

end ShortRow

end PseudoPrime.PrimeTestBounds.MillerRabin
