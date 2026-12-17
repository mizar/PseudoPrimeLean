/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandSlices
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandExpansion

/-! # From spectral intervals to the inner comparison -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

namespace BandBox

/-- Enclose the normalization constant using the squared inverse slope. -/
def constant (p : BandBox) (w : ShortRow) : Analysis.IntegerInterval :=
  bandMul (bandRound (w.W / 10 ^ 24)) (bandMul p.inverse p.inverse)

/-- Enclose the first normalized coefficient using the second difference. -/
def linear (p : BandBox) :=
  bandMul p.second p.inverse

/-- Enclose the coefficient multiplying the first terminal solution. -/
def correction (p : BandBox) (w : ShortRow) :=
  bandMul (bandMul (bandRound (-2)) (p.constant w)) p.linear

/-- The box encloses the exact normalization constant at the squared root. -/
theorem Valid.constant_mem {p : BandBox} {w : ShortRow} {ρ : ℝ} (h : p.Valid w ρ) :
    (p.constant w).Contains bandScale (w.bandC ρ) := by
  have hm := band_round ((w.W : ℚ) / 10 ^ 24)
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat] at hm
  rw [ShortRow.bandC, pow_two]
  exact band_mul hm (band_mul h.2.2.1 h.2.2.1)

/-- Directed products give both factors in the signed correction. -/
theorem Valid.correction_mem {p : BandBox} {w : ShortRow} {ρ : ℝ} (h : p.Valid w ρ) :
    (p.correction w).Contains bandScale (-2 * w.bandC ρ * w.bandU ρ) := by
  have hm := band_round (-2)
  rw [Rat.cast_neg, Rat.cast_ofNat] at hm
  exact band_mul (band_mul hm h.constant_mem) (band_mul h.2.2.2.1 h.2.2.1)

/-- Check the scalar restrictions and the six inner comparisons together. -/
def accepts (p : BandBox) (w : ShortRow) : Bool :=
  let C := p.constant w
  let D := p.correction w
  decide
      (p.root.upper ≤ bandScale ∧
        0 < C.lower ∧ C.upper ≤ 84 * 10 ^ 37 ∧ 0 ≤ D.lower ∧ D.upper ≤ 23 * 10 ^ 38) &&
    bandSlices C p.linear (bandMul p.third p.inverse) p.root

/-- The integer checks bound both coefficients and imply the normalized
expansion at every frequency below one by the exact spectral square. -/
theorem Valid.expansion {p : BandBox} {w : ShortRow} {a : ℝ} (h : p.Valid w (a ^ 2)) (hw : w.Valid)
    (hl : w.s * w.n = 1600) (hp : w.Paired) (hz : (splineAngularFourier w.mainTest a).re = 0)
    (ht : p.accepts w) :
    let c := w.bandC (a ^ 2)
    let u := w.bandU (a ^ 2)
    0 < c ∧
      c ≤ 0.084 ∧ -2 * c * u ∈ Set.Icc (0 : ℝ) 0.23 ∧ BandExpansion w.mainTest (a ^ 2) c u := by
  simp only [accepts, Bool.and_eq_true] at ht
  obtain ⟨ha, hs⟩ := ht
  obtain ⟨hr, hc, hc', hd, hd'⟩ := of_decide_eq_true ha
  have hg : 0 < bandScale := by decide
  have g : (0 : ℝ) < bandScale := Int.cast_pos.mpr hg
  have hρ := h.1.2.trans ((div_le_one g).mpr (Int.cast_le.mpr hr))
  have hc0 := lt_of_lt_of_le (div_pos (Int.cast_pos.mpr hc) g) h.constant_mem.1
  have hc1 := h.constant_mem.2.trans (div_le_div_of_nonneg_right (Int.cast_le.mpr hc') g.le)
  have hd0 :=
    (div_nonneg (by exact_mod_cast hd : (0 : ℝ) ≤ (p.correction w).lower) g.le).trans
      h.correction_mem.1
  have hd1 := h.correction_mem.2.trans (div_le_div_of_nonneg_right (Int.cast_le.mpr hd') g.le)
  refine ⟨hc0, hc1.trans ?_, ⟨hd0, hd1.trans ?_⟩, ?_⟩
  · norm_num only [bandScale]
  · norm_num only [bandScale]
  intro t hlt
  have hy : t ^ 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨sq_nonneg t, hlt.le⟩
  exact
    ⟨_, hw.normalized_square hl hp hρ hlt.le hz h.2.1,
      band_slices h.constant_mem (band_mul h.2.2.2.1 h.2.2.1) (band_mul (h.2.2.2.2 _ hy) h.2.2.1)
        h.1 hc0 hs hy⟩

end BandBox

end PseudoPrime.PrimeTestBounds.MillerRabin
