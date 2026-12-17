/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandRotate

/-! # Exact transfer of the two coupled terminal equations -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Scaled values and first derivatives of the two terminal solutions.
The first pair is multiplied by the squared frequency, the second
by its square. Subtracting the affine input leaves a resonant pair. -/
structure BandState where
  u : ℝ
  x : ℝ
  v : ℝ
  y : ℝ

/-- Propagate from right to left across width h with right forcing
value b and slope m. The parameters are the squared frequency,
cosine of the phase and sine divided by frequency. -/
noncomputable def BandState.back (z : BandState) (ρ h c s b m : ℝ) : BandState :=
  let A := z.u - b
  let B := z.x - m
  let C := z.v - b
  let D := z.y - m
  ⟨b - h * m + c * A - s * B, m + ρ * s * A + c * B,
    b - h * m + c * C - s * D + h * ρ * s / 2 * A + (h * c - s) / 2 * B,
    m + ρ * s * C + c * D - ρ * (h * c + s) / 2 * A + h * ρ * s / 2 * B⟩

/-- For the two residual oscillators, add half the displacement
times the first slope to the second value. The resulting oscillator
is homogeneous and both endpoint identities follow from rotation. -/
theorem band_resonant {l r a : ℝ} {A B C D : ℝ → ℝ} (hl : l ≤ r)
    (hA : ∀ t ∈ Set.Icc l r, HasDerivAt A (B t) t)
    (hB : ∀ t ∈ Set.Icc l r, HasDerivAt B (-(a ^ 2) * A t) t)
    (hC : ∀ t ∈ Set.Icc l r, HasDerivAt C (D t) t)
    (hD : ∀ t ∈ Set.Icc l r, HasDerivAt D (a ^ 2 * (A t - C t)) t) :
    let h := r - l
    let E := C r + h * B r / 2
    let F := D r + B r / 2 - h * a ^ 2 * A r / 2
    a * C l = a * Real.cos (h * a) * E - Real.sin (h * a) * F ∧
      D l + B l / 2 = a * Real.sin (h * a) * E + Real.cos (h * a) * F := by
  let e := fun t ↦ C t + (t - l) * B t / 2
  let f := fun t ↦ D t + B t / 2 - (t - l) * a ^ 2 * A t / 2
  have he : ∀ t ∈ Set.Icc l r, HasDerivAt e (f t) t := by
    intro t ht
    convert! (hC t ht).add ((((hasDerivAt_id' t).sub_const l).fun_mul (hB t ht)).div_const 2) using
      1
    dsimp only [f]
    ring
  have hf : ∀ t ∈ Set.Icc l r, HasDerivAt f (-(a ^ 2) * e t) t := by
    intro t ht
    convert!
      ((hD t ht).add ((hB t ht).div_const 2)).sub
        (((((hasDerivAt_id' t).sub_const l).mul_const (a ^ 2)).fun_mul (hA t ht)).div_const 2) using
      1
    dsimp only [e]
    ring
  simpa only [e, f, sub_self, zero_mul, zero_div, add_zero, sub_zero] using band_rotate hl he hf

end PseudoPrime.PrimeTestBounds.MillerRabin
