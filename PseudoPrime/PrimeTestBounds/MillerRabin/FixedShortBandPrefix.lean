/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandTailCells
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortDirectMass

/-! # Replace the signed mass by the verified prime-power prefix -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Endpoint cost restricted to the first 16459 prime powers.
The extra hundredth pays for all terms beyond the verified prefix. -/
noncomputable def bandPrefix (f : ℝ → ℝ) (L X : ℝ) : ℝ :=
  2 * L * f 0 + 3 * compactEvenGamma f - directMass 3 X f + 0.01

/-- Replace the initial signed mass by the prime-power enumeration
and bound the omitted part by the uniform tail estimate. -/
theorem band_cost_le_prefix {f : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Icc (12.1 : ℝ) 16, |f x| ≤ 4 / 10 ^ 8) (L X : ℝ) :
    bandCost f L X ≤ bandPrefix f L X := by
  have h := band_tail_mass X hf
  rw [signed_prefix_eq] at h
  unfold bandCost bandPrefix
  linarith only [h]

/-- One absolute tail estimate works for both signs, uniformly in
the log endpoint and base cutoff. -/
theorem BandTailBound.costs {w : ShortRow} {a : ℝ} (h : BandTailBound w a) :
    let c := w.bandC (a ^ 2)
    let b := bandCorrection w.mainTest a c (-2 * c * w.bandU (a ^ 2))
    let f := fun x ↦ w.mainTest x - b x
    let g := fun x ↦ w.mainTest x + b x
    (∀ L X, bandCost f L X ≤ bandPrefix f L X) ∧
    (∀ L X, bandCost g L X ≤ bandPrefix g L X) := by
  constructor
  · apply band_cost_le_prefix
    intro t ht
    exact (abs_sub _ _).trans (h t ht)
  · apply band_cost_le_prefix
    intro t ht
    exact (abs_add_le _ _).trans (h t ht)

end PseudoPrime.PrimeTestBounds.MillerRabin
