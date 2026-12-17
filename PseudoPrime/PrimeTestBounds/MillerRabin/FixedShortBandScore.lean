/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandGamma
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandPrefix

/-! # Separate the common gamma correction from the direct scores -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The correction's archimedean contribution expressed solely
through the positive rates, the main row and the central solutions. -/
noncomputable def bandGammaValue (w : ShortRow) (a c d : ℝ) : ℝ :=
  bandBaseline * bandCorrection w.mainTest a c d 0 + ∑' j, bandGammaTerm w a c d j

/-- The centered correction series converges to the gamma term
minus its baseline. This also supplies convergence for finite cutoffs. -/
theorem ShortRow.Valid.gamma_terms {w : ShortRow} (hw : w.Valid) (hl : w.s * w.n = 1600) {a : ℝ}
    (ha : 0 < a) (hz : (splineAngularFourier w.mainTest a).re = 0) (c d : ℝ) :
    let b := bandCorrection w.mainTest a c d
    HasSum (bandGammaTerm w a c d) (compactEvenGamma b - bandBaseline * b 0) := by
  obtain ⟨hb, hm, he⟩ := hw.gamma_response hl ha hz c d
  exact (hb.gamma_sum hm).congr_fun (fun j ↦ (he j).symm)

/-- Separate the common main gamma term and the correction for any
real multiplier. At the two endpoints the multiplier is plus or minus one. -/
theorem ShortRow.Valid.gamma_signed {w : ShortRow} (hw : w.Valid) (hl : w.s * w.n = 1600) {a : ℝ}
    (ha : 0 < a) (hz : (splineAngularFourier w.mainTest a).re = 0) (c d s : ℝ) :
    let b := bandCorrection w.mainTest a c d
    compactEvenGamma (fun x ↦ w.mainTest x + s * b x) =
      compactEvenGamma w.mainTest + s * bandGammaValue w a c d := by
  obtain ⟨hb, hm, _⟩ := hw.gamma_response hl ha hz c d
  have he := (hw.band_main hl).1.gamma_linear hb (hw.main_modulus hl) hm 1 s
  have hv := (hw.gamma_terms hl ha hz c d).tsum_eq
  simp only [one_mul] at he
  dsimp only
  rw [he, bandGammaValue, hv]
  ring

/-- The remaining real comparison consists of the direct prefix,
the two central values, the prechecked main gamma upper bound and
the common correction series. The tail allowance is included. -/
noncomputable def bandScore (w : ShortRow) (a c d s L X : ℝ) : ℝ :=
  let b := bandCorrection w.mainTest a c d
  2 * L * (1 + s * b 0) + 3 * (w.G / (w.W : ℝ) + s * bandGammaValue w a c d) -
      directMass 3 X (fun x ↦ w.mainTest x + s * b x) +
    0.01

/-- Uniform transfer from the signed score to the full prefix
cost by the stored gamma bound of the main row. -/
theorem ShortRow.Valid.band_score {w : ShortRow} (hw : w.Valid) (hl : w.s * w.n = 1600) {a : ℝ}
    (ha : 0 < a) (hz : (splineAngularFourier w.mainTest a).re = 0) (c d s L X : ℝ) :
    bandPrefix (fun x ↦ w.mainTest x + s * bandCorrection w.mainTest a c d x) L X ≤
      bandScore w a c d s L X := by
  have hg : compactEvenGamma w.mainTest ≤ (w.G : ℝ) / w.W :=
    (le_div_iff₀ (Nat.cast_pos.mpr hw.positive : (0 : ℝ) < w.W)).mpr
      (by
        rw [mul_comm]; exact hw.gamma)
  rw [bandPrefix, hw.gamma_signed hl ha hz, (hw.band_main hl).2.1, bandScore]
  linarith only [hg]

end PseudoPrime.PrimeTestBounds.MillerRabin
