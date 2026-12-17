/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandGammaTail
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandOrigin
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortGamma

/-! # Finite enclosure of the correction gamma value -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The main nonnegative gamma terms sum to at most one on a
valid row whose stored gamma estimate is at most −4.38. -/
theorem ShortRow.Valid.gamma_mass {w : ShortRow} (hw : w.Valid) (hl : w.s * w.n = 1600)
    (hg : 100 * w.G ≤ -438 * (w.W : ℤ)) :
    ∃ M : ℝ, HasSum (gridGammaTerm (w.s * w.n) w.fine) M ∧ M ≤ 1 := by
  obtain ⟨hf, h₀, _⟩ := hw.band_main hl
  have ht := hf.gamma_sum (hw.main_modulus hl)
  rw [h₀, mul_one] at ht
  have hm : compactEvenGamma w.mainTest ≤ -4.38 := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hw.positive : (0 : ℝ) < w.W)
    have h' : 100 * (w.G : ℝ) ≤ -438 * w.W := by exact_mod_cast hg
    exact hw.gamma.trans (by linarith only [h'])
  refine ⟨_, ht.congr_fun (fun j ↦ (hw.delta_main hl j).symm), ?_⟩
  unfold bandBaseline
  linarith only [grid_gamma_baseline.1, hm]

/-- The baseline and twelve terms of the correction. All remaining
data consist of the two central values and the main lag polynomials. -/
noncomputable def bandGammaFinite (w : ShortRow) (a c d : ℝ) : ℝ :=
  bandBaseline * bandCorrection w.mainTest a c d 0 +
    ∑ j ∈ Finset.range 12, bandGammaTerm w a c d j

/-- The certified origin estimates control both source terms in
the recurrence. The nonnegative main series and cubic tail together
lose at most two thousandths after twelve terms. -/
theorem BandOrigin.Valid.gamma_error {o : BandOrigin} {w : ShortRow} {a c d : ℝ}
    (h : o.Valid w a c d) (hw : w.Valid) (hl : w.s * w.n = 1600)
    (hg : 100 * w.G ≤ -438 * (w.W : ℤ)) (ha : 0 < a)
    (hz : (splineAngularFourier w.mainTest a).re = 0) :
    |bandGammaValue w a c d - bandGammaFinite w a c d| ≤ 0.002 := by
  obtain ⟨M, hm, hm'⟩ := hw.gamma_mass hl hg
  have hp := grid_gamma_term_nonneg hw.mass_pos
  have hf := (hw.gamma_terms hl ha hz c d).summable.hasSum
  rw [bandGammaValue, bandGammaFinite, add_sub_add_left_eq_sub]
  exact band_gamma_tail hm hm' hp hf (fun j hr ↦
    band_gamma_abs (hp j) hr h.constant h.correction h.residual h.difference ha)

/-- Finite upper bound for the prefix including the cost of the
gamma tail for either multiplier with absolute value at most one. -/
noncomputable def bandFiniteScore (w : ShortRow) (a c d s L X : ℝ) : ℝ :=
  let b := bandCorrection w.mainTest a c d
  2 * L * (1 + s * b 0) + 3 * (w.G / (w.W : ℝ) + s * bandGammaFinite w a c d) -
    directMass 3 X (fun x ↦ w.mainTest x + s * b x) + 0.016

/-- Combine the main gamma estimate and the omitted correction
terms with the direct prefix. The total allowance is 0.01 + 3·0.002. -/
theorem BandOrigin.Valid.finite_score {o : BandOrigin} {w : ShortRow} {a c d s : ℝ}
    (h : o.Valid w a c d) (hw : w.Valid) (hl : w.s * w.n = 1600)
    (hg : 100 * w.G ≤ -438 * (w.W : ℤ)) (ha : 0 < a)
    (hz : (splineAngularFourier w.mainTest a).re = 0) (hs : |s| ≤ 1) (L X : ℝ) :
    bandPrefix (fun x ↦ w.mainTest x + s * bandCorrection w.mainTest a c d x) L X ≤
      bandFiniteScore w a c d s L X := by
  apply (hw.band_score hl ha hz c d s L X).trans
  have he := mul_le_mul hs (h.gamma_error hw hl hg ha hz) (abs_nonneg _) zero_le_one
  rw [← abs_mul] at he
  unfold bandScore bandFiniteScore
  linarith only [(abs_le.mp he).2]

end PseudoPrime.PrimeTestBounds.MillerRabin
