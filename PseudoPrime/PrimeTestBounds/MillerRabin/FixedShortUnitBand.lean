/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortUniformCell

/-! # One common unit band for the exceptional comparisons -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Spectral data for two auxiliary tests on the unit band. The
parameters ρ, c and d stand for the selected squared frequency, C and
−CD. At every frequency the auxiliary transforms are k minus and plus v.
Inside the band the two expansions have a common quadratic factor.
Outside it the rational identity determines v. These data are shared
by all cutoffs on one height row. -/
def UnitBandSpectrum (u f g : ℝ → ℝ) : Prop :=
  ∃ ρ c d : ℝ,
    ρ ≤ 0.48 ∧
      0 ≤ c ∧
        c ≤ 0.084 ∧
          0 ≤ d ∧
            d ≤ 0.23 ∧
              ∀ t : ℝ,
                let k := (splineAngularFourier u t).re
                let w := t ^ 2 - ρ
                ∃ v : ℝ,
                  (splineAngularFourier f t).re = k - v ∧
                    (splineAngularFourier g t).re = k + v ∧
                    (t ^ 2 < 1 → ∃ p r : ℝ, k = w ^ 2 * p ∧ v = 1 + w ^ 2 * r ∧ |r| ≤ p) ∧
                    (1 ≤ t ^ 2 → 0 ≤ k ∧ w ^ 2 * v = (c + d * w) * k)

/-- Beyond the unit band the numerator is at most the squared
distance to the selected root. The bound holds for both height rows. -/
theorem unitBand_outer {c d w : ℝ} (hc : c ≤ 0.084) (hd : d ≤ 0.23) (hw : 0.52 ≤ w) :
    c + d * w ≤ w ^ 2 := by
  have h : 0 ≤ w := le_trans (by norm_num only) hw
  linarith only [hc, mul_le_mul_of_nonneg_right hd h, hw, sq_nonneg (w - 0.52)]

/-- Both spectral inequalities hold at every frequency, including
the root. No division by the distance to the root is needed inside. -/
theorem UnitBandSpectrum.bounds {u f g : ℝ → ℝ} (h : UnitBandSpectrum u f g) (t : ℝ) :
    -(splineAngularFourier f t).re ≤ (if |t| ^ 2 < 1 then (1 : ℕ) else 0 : ℕ) ∧
      ((if |t| ^ 2 < 1 then (1 : ℕ) else 0 : ℕ) : ℝ) ≤ (splineAngularFourier g t).re := by
  obtain ⟨ρ, c, d, hr, hc, hc', hd, hd', h⟩ := h
  obtain ⟨v, hf, hg, hi, ho⟩ := h t
  rw [hf, hg, sq_abs]
  rcases lt_or_ge (t ^ 2) 1 with ht | ht
  · obtain ⟨p, r, hk, hv, hb⟩ := hi ht
    rw [ite_eq_left ht, Nat.cast_one, hk, hv]
    have hm := sq_nonneg (t ^ 2 - ρ)
    constructor <;>
      linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hb).1 hm,
        mul_le_mul_of_nonneg_left (abs_le.mp hb).2 hm]
  rw [ite_eq_right (not_lt.mpr ht), Nat.cast_zero]
  obtain ⟨hk, he⟩ := ho ht
  have hw : 0.52 ≤ t ^ 2 - ρ := by linarith only [hr, ht]
  have hp : 0 < t ^ 2 - ρ := lt_of_lt_of_le (by norm_num only) hw
  have hv : 0 ≤ v :=
    nonneg_of_mul_nonneg_right (he.symm ▸ mul_nonneg (add_nonneg hc (mul_nonneg hd hp.le)) hk)
      (sq_pos_of_pos hp)
  have hu : v ≤ (splineAngularFourier u t).re := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
    rw [he]
    exact mul_le_mul_of_nonneg_right (unitBand_outer hc' hd' hw) hk
  constructor <;> linarith only [hk, hv, hu]

/-- Endpoint comparisons for a single auxiliary test. The same upper
bound must hold at both log heights for the specified base cutoff. -/
def BandEnds (f : ℝ → ℝ) (a b X A : ℝ) : Prop :=
  BandTest f a X A ∧ BandTest f b X A

/-- A unit band with a strict even-count exclusion supplies the
spectral comparison at any main cap without skipping a frequency. -/
theorem UnitBandSpectrum.aux {u f g : ℝ → ℝ} (h : UnitBandSpectrum u f g) {a b X A B : ℝ}
    (hf : BandEnds f a b X A) (hg : BandEnds g a b X B) (he : ⌊A / 2⌋ + ⌊B / 2⌋ < 0) (C : ℝ) :
    BandAux u a b X C := by
  exact ⟨f, g, A, B, fun t ↦ if t ^ 2 < 1 then 1 else 0, hf, hg, fun t _ _ ↦ h.bounds t, he⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
