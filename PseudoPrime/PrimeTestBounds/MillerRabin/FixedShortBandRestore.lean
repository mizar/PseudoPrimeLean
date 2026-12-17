/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandResonant

/-! # Recovering the affine forcing after exact rotation -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Reconstruct the scaled state from the four residuals by adding
the local forcing value and slope to the two pairs. -/
noncomputable def bandRestore (A B C D b m : ℝ) : BandState :=
  ⟨A + b, B + m, C + b, D + m⟩

/-- Apply the two rotations, then restore the affine forcing. The
four equations give an exact step with a common sine and cosine. -/
theorem band_restore {l r a : ℝ} {A B C D : ℝ → ℝ} (hl : l ≤ r) (ha : a ≠ 0)
    (hA : ∀ t ∈ Set.Icc l r, HasDerivAt A (B t) t)
    (hB : ∀ t ∈ Set.Icc l r, HasDerivAt B (-(a ^ 2) * A t) t)
    (hC : ∀ t ∈ Set.Icc l r, HasDerivAt C (D t) t)
    (hD : ∀ t ∈ Set.Icc l r, HasDerivAt D (a ^ 2 * (A t - C t)) t) (b m : ℝ) :
    let h := r - l
    bandRestore (A l) (B l) (C l) (D l) (b - h * m) m =
      (bandRestore (A r) (B r) (C r) (D r) b m).back (a ^ 2) h
        (Real.cos (h * a)) (Real.sin (h * a) / a) b m := by
  obtain ⟨hu, hx⟩ := band_rotate hl hA hB
  obtain ⟨hv, hy⟩ := band_resonant hl hA hB hC hD
  dsimp only
  generalize hs : Real.sin ((r - l) * a) / a = s
  have he := (div_eq_iff ha).mp hs
  rw [he] at hu hx hv hy
  dsimp only [bandRestore, BandState.back]
  congr 1
  · apply mul_left_cancel₀ ha
    linear_combination hu
  · linear_combination hx
  · apply mul_left_cancel₀ ha
    linear_combination hv
  · linear_combination hy - hx / 2

end PseudoPrime.PrimeTestBounds.MillerRabin
