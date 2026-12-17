/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandBracket

/-! # Removing the repeated powers of the frequency offset -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A normalized expansion of the centered transform after removing
its simple zero. With w the squared frequency offset, s = 1 + u w + v w².
Here u is fixed and v may depend on frequency. The last bound controls
the remainder without comparing two nearly equal transforms. -/
def BandExpansion (f : ℝ → ℝ) (ρ c u : ℝ) : Prop :=
  ∀ t : ℝ,
    t ^ 2 < 1 →
      ∃ v : ℝ,
        let w := t ^ 2 - ρ
        let s := 1 + u * w + v * w ^ 2
        c * (splineAngularFourier f t).re = w ^ 2 * s ^ 2 ∧
          c * |v * (s + 1) - u * (u + v * w) * (2 * s + 1)| ≤ s ^ 2

private theorem band_factor {w c u v k : ℝ} (hc : 0 < c)
    (hk : c * k = w ^ 2 * (1 + u * w + v * w ^ 2) ^ 2)
    (he : let s := 1 + u * w + v * w ^ 2
          c * |v * (s + 1) - u * (u + v * w) * (2 * s + 1)| ≤ s ^ 2) :
    |(c + (-2 * c * u) * w) * k - w ^ 2| ≤ w ^ 2 * k := by
  let s := 1 + u * w + v * w ^ 2
  let e := v * (s + 1) - u * (u + v * w) * (2 * s + 1)
  have hh : (c + (-2 * c * u) * w) * k - w ^ 2 = w ^ 2 * (w ^ 2 * e) := by
    dsimp only [e, s]
    linear_combination (1 - 2 * u * w) * hk
  rw [hh, abs_mul, abs_of_nonneg (sq_nonneg w), abs_mul, abs_of_nonneg (sq_nonneg w)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg w)
  apply le_of_mul_le_mul_left _ hc
  rw [hk, mul_left_comm c]
  exact mul_le_mul_of_nonneg_left he (sq_nonneg w)

/-- The normalized remainder inequality implies the cleared inner
comparison with d = −2cu. The proof is a polynomial identity, valid
at the root and on either side of it. -/
theorem BandExpansion.inner {f : ℝ → ℝ} {ρ c u : ℝ} (h : BandExpansion f ρ c u) (hc : 0 < c) :
    BandInner f ρ c (-2 * c * u) := by
  intro t ht
  obtain ⟨v, hk, he⟩ := h t ht
  exact band_factor hc hk he

/-- Given a spectral root in a rational bracket, the expansion and
three coefficient bounds suffice to select the two auxiliary tests. -/
theorem band_choice_of_root {f : ℝ → ℝ} {l r : ℚ} {a c u : ℝ} (ha : a ∈ Set.Icc (l : ℝ) (r : ℝ))
    (hl : 0 < l) (hr : r ^ 2 ≤ 0.48) (hz : (splineAngularFourier f a).re = 0) (hc : 0 < c)
    (hc' : c ≤ 0.084) (hd : -2 * c * u ∈ Set.Icc (0 : ℝ) 0.23) (h : BandExpansion f (a ^ 2) c u) :
    BandChoice f a c (-2 * c * u) := by
  have hp := (Rat.cast_pos.mpr hl).trans_le ha.1
  have hu := (Rat.cast_le (K := ℝ)).mpr hr
  norm_num only [Rat.cast_pow] at hu
  have hh : (r : ℝ) ^ 2 ≤ 0.48 := hu.trans (by norm_num only)
  exact ⟨hp, (pow_le_pow_left₀ hp.le ha.2 2).trans hh, hc.le, hc', hd.1, hd.2, hz, h.inner hc⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
