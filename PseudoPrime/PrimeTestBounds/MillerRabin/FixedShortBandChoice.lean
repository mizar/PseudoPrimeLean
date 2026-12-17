/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandInner
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortThroughUnits

/-! # Explicit unit-band tests for the two low rows -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Twice solve the terminal equation at angular frequency a on the
support of a low row. Combine the resulting functions with coefficients
c and d to obtain the correction to the main test. -/
noncomputable def bandCorrection (f : ℝ → ℝ) (a c d : ℝ) : ℝ → ℝ :=
  let u := bandSolve f a 16
  bandResponse u (bandSolve u a 16) c d

/-- A positive root a of the main transform, with the coefficient
bounds for the outer estimate and the cleared inner inequality.
All spectral hypotheses refer to the original main test. -/
def BandChoice (f : ℝ → ℝ) (a c d : ℝ) : Prop :=
  0 < a ∧
    a ^ 2 ≤ 0.48 ∧
    0 ≤ c ∧
    c ≤ 0.084 ∧ 0 ≤ d ∧ d ≤ 0.23 ∧ (splineAngularFourier f a).re = 0 ∧ BandInner f (a ^ 2) c d

/-- Every valid low row has an even main test with support in
[−16,16], quadratic Fourier decay and a nonnegative transform. -/
theorem ShortRow.Valid.band_main {w : ShortRow} (hw : w.Valid) (hl : w.s * w.n = 1600) :
    BandRegular w.mainTest 16 ∧
      w.mainTest 0 = 1 ∧ ∀ t, 0 ≤ (splineAngularFourier w.mainTest t).re := by
  obtain ⟨he, hc, _, ho, _, _, K, _, hk, hd, hp⟩ := hw.low_test hl
  refine ⟨⟨⟨by norm_num only, hc, he, ?_⟩, K, hk, hd⟩, ho, hp⟩
  intro x hx
  apply grid_correlation_zero (by norm_num only) w.fine
  rw [hl, Nat.cast_ofNat]
  linarith only [hx]

/-- A choice on a valid low row determines the auxiliary functions.
The first solution vanishes spectrally at the chosen root by positivity.
Apply the equation again and use the cleared inner comparison. -/
theorem BandChoice.pair {w : ShortRow} {a c d : ℝ} (h : BandChoice w.mainTest a c d) (hw : w.Valid)
    (hl : w.s * w.n = 1600) :
    let f := w.mainTest
    let b := bandCorrection f a c d
    UnitBandSpectrum f (fun x ↦ f x - b x) (fun x ↦ f x + b x) ∧
      BandRegular (fun x ↦ f x - b x) 16 ∧ BandRegular (fun x ↦ f x + b x) 16 := by
  obtain ⟨ha, hr, hc, hc', hd, hd', hz, hi⟩ := h
  obtain ⟨hf, _, hk⟩ := hw.band_main hl
  rw [hf.1.cosine] at hz
  have h0 := (mul_eq_zero.mp hz).resolve_left two_ne_zero
  have h1 := hf.1.next_zero ha hk h0
  have hu := hf.1.regular_solve ha.ne' h0
  have hv := hu.1.regular_solve ha.ne' h1
  have he := hf.1.equation ha.ne' h0
  have he' := hu.1.equation ha.ne' h1
  have hb : BandRegular (bandCorrection w.mainTest a c d) 16 := hv.linear hu c (-d)
  refine
    ⟨band_response_spectrum hf.1.integrable he he' hr hc hc' hd hd' hk
        (hi.cancel hf.1.integrable he he' hk),
      ?_, ?_⟩
  · simpa only [one_mul, neg_one_mul, sub_eq_add_neg] using hf.linear hb 1 (-1)
  simpa only [one_mul] using hf.linear hb 1 1

/-- The scalar side of the explicit formula after all support and
decay conditions have been discharged for a low test. -/
noncomputable def bandCost (f : ℝ → ℝ) (L X : ℝ) : ℝ :=
  2 * L * f 0 + 3 * compactEvenGamma f - signedPairMass f X (⌊Real.exp 16⌋₊ + 1)

end PseudoPrime.PrimeTestBounds.MillerRabin
