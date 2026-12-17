/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandRun

/-! # Continuous enclosures inside a knot interval -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Possible distances from an interior point to the right knot,
also enclosing sine divided by frequency for a positive phase. -/
def bandWidth : Analysis.IntegerInterval :=
  ⟨0, 10 ^ 38⟩

/-- Rotation enclosure valid over the entire one-hundredth cell. -/
def bandLocal : BandPhase :=
  ⟨⟨99 * 10 ^ 38, bandScale⟩, bandWidth⟩

private theorem width_mem {h : ℝ} (h₀ : 0 ≤ h) (h₁ : h ≤ 1 / 100) :
    bandWidth.Contains bandScale h := by
  constructor
  · exact le_trans (by norm_num only [bandWidth, bandScale]) h₀
  exact h₁.trans (by norm_num only [bandWidth, bandScale])

/-- The cosine is within 0.01 of one and the sine ratio lies
between zero and the distance to the right knot. -/
theorem band_local {a h : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (h₀ : 0 ≤ h) (h₁ : h ≤ 1 / 100) :
    bandLocal.cosine.Contains bandScale (Real.cos (h * a)) ∧
      bandLocal.ratio.Contains bandScale (Real.sin (h * a) / a) := by
  have hz := mul_nonneg h₀ ha.le
  have hp := (mul_le_of_le_one_right h₀ ha').trans h₁
  have hc := Real.abs_cos_sub_cos_le (h * a) 0
  rw [Real.cos_zero, sub_zero, abs_of_nonneg hz, abs_le] at hc
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi hz (by linarith only [Real.pi_gt_three, hp])
  refine ⟨⟨?_, (Real.cos_le_one _).trans ?_⟩, width_mem (div_nonneg hs ha.le) ?_⟩
  · apply le_trans (b := (99 : ℝ) / 100)
    · norm_num only [bandLocal, bandScale]
    linarith only [hc.1, hp]
  · norm_num only [bandLocal, bandScale]
  · apply le_trans _ h₁
    rw [div_le_iff₀ ha]
    exact (le_abs_self _).trans (Real.abs_sin_le_abs.trans (abs_of_nonneg hz).le)

namespace ShortRow

/-- Driving slope interval at knot k for both full and partial steps. -/
def bandRate (w : ShortRow) (k : ℕ) :=
  bandMul (bandRound 100) (bandSub (w.bandNode (k + 1)) (w.bandNode k))

/-- Enclosure for the main test on the entire cell. -/
def bandInput (w : ShortRow) (k : ℕ) :=
  bandSub (w.bandNode (k + 1)) (bandMul bandWidth (w.bandRate k))

/-- Enclosure for both scaled solutions and derivatives on the cell,
starting from the four right knot bounds. -/
def bandInside (w : ShortRow) (R : Analysis.IntegerInterval) (k : ℕ) (z : BandBounds) :=
  z.back R bandWidth bandLocal (w.bandNode (k + 1)) (w.bandRate k)

/-- The exact recurrence also applies with a variable left endpoint.
One interval step therefore encloses all intermediate values. -/
theorem Valid.band_inside {w : ShortRow} (hw : w.Valid) (hl : w.s * w.n = 1600)
    {R : Analysis.IntegerInterval} {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (hr : R.Contains bandScale (a ^ 2)) {k : ℕ} (hk : k < 1600) {z : BandBounds}
    (hz : z.Covers (w.bandAt a (k + 1))) {t : ℝ}
    (ht : t ∈ Set.Icc ((k : ℝ) / 100) (((k : ℝ) + 1) / 100)) :
    (w.bandInput k).Contains bandScale (w.mainTest t) ∧
      (w.bandInside R k z).Covers (bandState w.mainTest a t) := by
  have he := hw.band_line (k := k) (hl.symm ▸ hk)
  have h₀ := sub_nonneg.mpr ht.2
  have h₁ : ((k : ℝ) + 1) / 100 - t ≤ 1 / 100 := by linarith only [ht.1]
  obtain ⟨hc, hs⟩ := band_local ha ha' h₀ h₁
  have hd := band_round 100
  rw [Rat.cast_ofNat] at hd
  have hb := hw.band_node (k + 1)
  have hm : (w.bandRate k).Contains bandScale (w.bandSlopeAt k) :=
    band_mul hd (band_sub hb (hw.band_node k))
  constructor
  · rw [he t ht]
    exact band_sub hb (band_mul (width_mem h₀ h₁) hm)
  · rw [band_state_back (hw.band_main hl).1.1.2.1 ha.ne' ht.2
        (fun x hx ↦ he x ⟨ht.1.trans hx.1, hx.2⟩)]
    rw [bandAt, Nat.cast_add, Nat.cast_one] at hz
    exact hz.back hr (width_mem h₀ h₁) hc hs hb hm

end ShortRow

end PseudoPrime.PrimeTestBounds.MillerRabin
