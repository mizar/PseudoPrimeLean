/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandNormalize

/-! # Certified intervals for the normalized expansion -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The squared root, three differences and inverse slope at the
common scale. The sweep and reciprocal checks certify the endpoints. -/
structure BandBox where
  root : Analysis.IntegerInterval
  slope : Analysis.IntegerInterval
  second : Analysis.IntegerInterval
  third : Analysis.IntegerInterval
  inverse : Analysis.IntegerInterval

/-- Check the rational bracket, the sweep endpoints and the negative
reciprocal by integer comparisons before using the analytic expansion. -/
def BandBox.check (p : BandBox) (w : ShortRow) (l r : ℚ) : Bool :=
  let b := bandSweep w.height p.root 0 36
  decide
    (0 ≤ l ∧
      r ≤ 1 ∧
      (p.root.lower : ℚ) / bandScale ≤ l ^ 2 ∧
      r ^ 2 ≤ (p.root.upper : ℚ) / bandScale ∧
      p.slope.lower ≤ b.first.lower ∧
      b.first.upper ≤ p.slope.upper ∧
      p.second.lower ≤ b.second.lower ∧
      b.second.upper ≤ p.second.upper ∧
      p.third.lower ≤ b.third.lower ∧
      b.third.upper ≤ p.third.upper ∧
      0 < p.slope.neg.lower ∧
      p.inverse.neg.lower * p.slope.neg.upper ≤ bandScale * bandScale ∧
      bandScale * bandScale ≤ p.inverse.neg.upper * p.slope.neg.lower)

/-- Containment for all arguments of the normalized square on the
unit interval, with a nonzero slope for division. -/
def BandBox.Valid (p : BandBox) (w : ShortRow) (ρ : ℝ) : Prop :=
  p.root.Contains bandScale ρ ∧
    w.bandFirst ρ ≠ 0 ∧
    p.inverse.Contains bandScale (w.bandFirst ρ)⁻¹ ∧
    p.second.Contains bandScale (w.bandSecond ρ) ∧
    ∀ y ∈ Set.Icc (0 : ℝ) 1, p.third.Contains bandScale (w.bandThird ρ y)

/-- Squaring the nonnegative bracket gives a valid input for the
sweep. The last three comparisons certify inversion after negation. -/
theorem BandBox.valid {p : BandBox} {w : ShortRow} {l r : ℚ} {a : ℝ} (hp : w.Paired)
    (hc : p.check w l r) (ha : a ∈ Set.Icc (l : ℝ) (r : ℝ)) : p.Valid w (a ^ 2) := by
  unfold check at hc
  obtain ⟨hl, hr, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hn, hi, hj⟩ := of_decide_eq_true hc
  have h0 : 0 ≤ (l : ℝ) := by exact_mod_cast hl
  have h1 : a ≤ 1 := ha.2.trans (by exact_mod_cast hr)
  have ha0 := h0.trans ha.1
  have hx : |a ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg a)]
    exact pow_le_one₀ ha0 h1
  have hR : p.root.Contains bandScale (a ^ 2) := by
    constructor
    · exact le_trans (by exact_mod_cast h₁) (pow_le_pow_left₀ h0 ha.1 2)
    · exact le_trans (pow_le_pow_left₀ ha0 ha.2 2) (by exact_mod_cast h₂)
  have h := hp.sweep hx hR
  have hg : 0 < bandScale := by decide
  have hb : p.slope.Contains bandScale (w.bandFirst (a ^ 2)) :=
    Analysis.interval_contains_of_bounds hg h₃ h₄ h.2.1
  have hn' :=
    lt_of_lt_of_le (div_pos ((Int.cast_pos (R := ℝ)).mpr hn) (Int.cast_pos.mpr hg))
      (Analysis.IntegerInterval.neg_contains hb).1
  have hi' : p.inverse.neg.Contains bandScale (-(w.bandFirst (a ^ 2)))⁻¹ :=
    Analysis.integer_reciprocal_bounds hg hn hi hj (Analysis.IntegerInterval.neg_contains hb)
  refine
    ⟨hR, (neg_pos.mp hn').ne, ?_, Analysis.interval_contains_of_bounds hg h₅ h₆ h.2.2.1, fun y hy ↦
      Analysis.interval_contains_of_bounds hg h₇ h₈ (h.2.2.2 y hy)⟩
  have hneg := Analysis.IntegerInterval.neg_contains hi'
  simpa only [Analysis.IntegerInterval.Contains, Analysis.IntegerInterval.neg, inv_neg,
    neg_neg] using hneg

end PseudoPrime.PrimeTestBounds.MillerRabin
