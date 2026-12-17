/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandCompare

/-! # Six frequency intervals for the inner comparison -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Endpoints in units of 1/32 converted exactly to spectral ticks. -/
def bandSlice (l r : ℤ) : Analysis.IntegerInterval :=
  ⟨l * (3125 * 10 ^ 35), r * (3125 * 10 ^ 35)⟩

/-- Six overlapping closed cells with finer resolution near one.
Subtract the root interval before checking the normalized polynomial. -/
def bandSlices (C U V R : Analysis.IntegerInterval) : Bool :=
  let test := fun l r ↦ bandCompare C U V ((bandSlice l r).add R.neg)
  test 0 16 && test 16 24 && test 24 28 && test 28 30 && test 30 31 && test 31 32

private theorem slice_cover {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1)
    {P : Analysis.IntegerInterval → Bool}
    (h :
      P (bandSlice 0 16) && P (bandSlice 16 24) && P (bandSlice 24 28) && P (bandSlice 28 30) &&
        P (bandSlice 30 31) &&
        P (bandSlice 31 32)) :
    ∃ I, P I ∧ I.Contains bandScale y := by
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩ := h
  have h0 : ((bandSlice 0 16).lower : ℝ) / bandScale ≤ y := by
    convert hy.1 using 1
    norm_num only [bandSlice, bandScale]
  have h1 : y ≤ ((bandSlice 31 32).upper : ℝ) / bandScale := by
    convert hy.2 using 1
    norm_num only [bandSlice, bandScale]
  rcases le_total y ((↑(bandSlice 0 16).upper : ℝ) / bandScale) with hr | hl0
  · exact ⟨_, h₁, h0, hr⟩
  rcases le_total y ((↑(bandSlice 16 24).upper : ℝ) / bandScale) with hr | hl1
  · exact ⟨_, h₂, hl0, hr⟩
  rcases le_total y ((↑(bandSlice 24 28).upper : ℝ) / bandScale) with hr | hl2
  · exact ⟨_, h₃, hl1, hr⟩
  rcases le_total y ((↑(bandSlice 28 30).upper : ℝ) / bandScale) with hr | hl3
  · exact ⟨_, h₄, hl2, hr⟩
  rcases le_total y ((↑(bandSlice 30 31).upper : ℝ) / bandScale) with hr | hl4
  · exact ⟨_, h₅, hl3, hr⟩
  exact ⟨_, h₆, hl4, h1⟩

/-- Select a cell containing y and apply its signed comparison to
the exact frequency offset. No separation from the root is needed. -/
theorem band_slices {C U V R : Analysis.IntegerInterval} {c u v ρ y : ℝ}
    (hc : C.Contains bandScale c) (hu : U.Contains bandScale u) (hv : V.Contains bandScale v)
    (hr : R.Contains bandScale ρ) (hp : 0 < c) (h : bandSlices C U V R)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    let x := y - ρ
    let s := 1 + u * x + v * x ^ 2
    c * |v * (s + 1) - u * (u + v * x) * (2 * s + 1)| ≤ s ^ 2 := by
  obtain ⟨I, hi, hx⟩ := slice_cover hy (P := fun I ↦ bandCompare C U V (I.add R.neg)) h
  have hw := Analysis.IntegerInterval.add_contains hx (Analysis.IntegerInterval.neg_contains hr)
  rw [← sub_eq_add_neg] at hw
  exact band_compare hc hu hv hw hp hi

end PseudoPrime.PrimeTestBounds.MillerRabin
