/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandChord
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandSmall
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandSmall

/-! # Curvature of the compact signed correction -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The second derivative obtained by substituting the two terminal
equations. Its three terms admit simultaneous interval enclosures. -/
noncomputable def bandCurvature (f : ℝ → ℝ) (a c d t : ℝ) :=
  c * bandSolve f a 16 t - d * f t - a ^ 2 * bandCorrection f a c d t

/-- The correction has a differentiable slope everywhere, including
the knots where the forcing is only continuous. -/
theorem band_derivatives {f : ℝ → ℝ} (hf : Continuous f) {a : ℝ} (ha : a ≠ 0) (c d : ℝ) :
    ∃ g : ℝ → ℝ,
      (∀ t, HasDerivAt (bandCorrection f a c d) (g t) t) ∧
        ∀ t, HasDerivAt g (bandCurvature f a c d t) t := by
  let u := bandSolve f a 16
  have hu : Continuous u :=
    continuous_iff_continuousAt.mpr fun x ↦ (bandSolve_deriv hf ha 16 x).continuousAt
  refine
    ⟨fun t ↦ c * bandSlope u a 16 t + (-d) * bandSlope f a 16 t, fun t ↦
      ((bandSolve_deriv hu ha 16 t).const_mul c).fun_add
        ((bandSolve_deriv hf ha 16 t).const_mul (-d)),
      ?_⟩
  intro t
  convert!
    ((bandSlope_deriv hu ha 16 t).const_mul c).fun_add
      ((bandSlope_deriv hf ha 16 t).const_mul (-d)) using
    1
  dsimp only [bandCurvature, bandCorrection, bandResponse, u]
  ring

/-- Bound the curvature times the squared frequency on cell k.
The common upper bound is one eighth before scaling. -/
def BandBox.curved (p : BandBox) (w : ShortRow) (k : ℕ) (z : BandBounds) : Bool :=
  let v := w.bandInside p.root k z
  let h :=
    bandSub (bandMul (p.constant w) v.u) (bandMul (bandMul (p.correction w) p.root) (w.bandInput k))
  bandWithin (bandSub h (p.scaled w v)) (bandMul (bandRound (1 / 8)) p.root)

/-- Convert a successful curvature check into a pointwise estimate
on the closed cell. The exact oscillator state encloses both terms
at the same point, so no differentiation of the spline is needed. -/
theorem BandBox.Valid.curvature {p : BandBox} {w : ShortRow} {a t : ℝ} (hp : p.Valid w (a ^ 2))
    (hw : w.Valid) (hl : w.s * w.n = 1600) (ha : 0 < a) (ha' : a ≤ 1) {k : ℕ} (hk : k < 1600)
    {z : BandBounds} (hz : z.Covers (w.bandAt a (k + 1))) (hs : p.curved w k z)
    (ht : t ∈ Set.Icc ((k : ℝ) / 100) (((k : ℝ) + 1) / 100)) :
    let c := w.bandC (a ^ 2)
    let d := -2 * c * w.bandU (a ^ 2)
    |bandCurvature w.mainTest a c d t| ≤ 1 / 8 := by
  obtain ⟨hf, hi⟩ := hw.band_inside hl ha ha' hp.1 hk hz ht
  have hh :=
    band_sub (band_mul hp.constant_mem hi.1) (band_mul (band_mul hp.correction_mem hp.1) hf)
  have h := within_bound hs (band_sub hh (hp.scaled_mem hi)) (band_mul (band_round (1 / 8)) hp.1)
  rw [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at h
  have hh' := sq_pos_of_pos ha
  apply le_of_mul_le_mul_right _ hh'
  apply le_trans _ h
  rw [← abs_of_pos hh', ← abs_mul, abs_of_pos hh']
  apply le_of_eq
  congr 1
  dsimp only [bandCurvature, bandState]
  ring

end PseudoPrime.PrimeTestBounds.MillerRabin
