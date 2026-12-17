/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandTotal

/-! # Uniform intervals for the correction and its gamma value -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Two outward intervals at the spectral scale. The center
controls the conductor term and the gamma interval controls the
twelve retained terms including their baseline. -/
structure BandLimits where
  center : Analysis.IntegerInterval
  gamma : Analysis.IntegerInterval

/-- Integer test for the two enclosures, including positivity of
every denominator used to compute them. -/
def BandLimits.check (b : BandLimits) (p : BandBox) (o : BandOrigin) (w : ShortRow) : Bool :=
  let z := p.center o w
  let g := p.total o w 12
  decide
    (0 < p.root.lower ∧
      (∀ j : Fin 12, 0 < (p.denominator j).lower) ∧
      b.center.lower ≤ z.lower ∧
      z.upper ≤ b.center.upper ∧ b.gamma.lower ≤ g.lower ∧ g.upper ≤ b.gamma.upper)

/-- Both conductor and gamma values for the correction belong
to the verified intervals for the same row and frequency. -/
def BandLimits.Valid (b : BandLimits) (w : ShortRow) (a : ℝ) : Prop :=
  let c := w.bandC (a ^ 2)
  let d := -2 * c * w.bandU (a ^ 2)
  b.center.Contains bandScale (bandCorrection w.mainTest a c d 0) ∧
    b.gamma.Contains bandScale (bandGammaFinite w a c d)

/-- Apply the computed bounds to the exact quantities throughout
the bracket, using both central coordinates from the knot sweep. -/
theorem BandBox.Valid.limits {p : BandBox} {w : ShortRow} {a : ℝ} (hp : p.Valid w (a ^ 2))
    {o : BandOrigin} (ho : o.Valid w a (w.bandC (a ^ 2)) (-2 * w.bandC (a ^ 2) * w.bandU (a ^ 2)))
    (hw : w.Valid) {b : BandLimits} (h : b.check p o w) : b.Valid w a := by
  obtain ⟨hl, hz, h₁, h₂, h₃, h₄⟩ := of_decide_eq_true h
  have ht := hp.total_mem ho hw hl 12 (fun j hj ↦ hz ⟨j, hj⟩)
  exact
    ⟨Analysis.interval_contains_of_bounds (by decide) h₁ h₂ (hp.center_mem ho hl),
      Analysis.interval_contains_of_bounds (by decide) h₃ h₄ ht⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
