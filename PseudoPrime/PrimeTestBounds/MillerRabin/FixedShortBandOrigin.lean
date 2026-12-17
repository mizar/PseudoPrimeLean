/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandSmall
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandSmall

/-! # Central values for the signed gamma calculation -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Integer enclosures for the first and second scaled central
values. Both are checked in the same sweep as the correction at zero. -/
structure BandOrigin where
  first : Analysis.IntegerInterval
  second : Analysis.IntegerInterval

/-- Verify the two central projections and the four estimates
needed to bound the omitted gamma terms. -/
def BandOrigin.check (o : BandOrigin) (p : BandBox) (w : ShortRow) (q : BandPhase) : Bool :=
  let z := w.bandRun p.root q 0 1600
  decide
      (o.first.lower ≤ z.u.lower ∧
        z.u.upper ≤ o.first.upper ∧ o.second.lower ≤ z.v.lower ∧ z.v.upper ≤ o.second.upper) &&
    bandWithin (bandSub o.first (bandRound 1)) (bandRound 1) &&
    bandWithin (bandSub o.second o.first) (bandMul (bandRound 3) p.root) &&
    bandWithin (p.constant w) (bandRound (1 / 10)) &&
    bandWithin (p.correction w) (bandRound (1 / 4))

/-- The central values are enclosed at the spectral scale, and
the two residuals and both coefficients obey the gamma tail caps. -/
structure BandOrigin.Valid (o : BandOrigin) (w : ShortRow) (a c d : ℝ) : Prop where
  first : o.first.Contains bandScale (w.bandAt a 0).u
  second : o.second.Contains bandScale (w.bandAt a 0).v
  residual : |(w.bandAt a 0).u - 1| ≤ 1
  difference : |(w.bandAt a 0).v - (w.bandAt a 0).u| ≤ 3 * a ^ 2
  constant : |c| ≤ 0.1
  correction : |d| ≤ 0.25

/-- Replay the verified suffix to zero and convert each integer
comparison to the corresponding real inequality. -/
theorem BandBox.Valid.origin {p : BandBox} {w : ShortRow} {a : ℝ} (hp : p.Valid w (a ^ 2))
    (hw : w.Valid) (hl : w.s * w.n = 1600) {q : BandPhase} {l r : ℚ} (hq : q.check l r)
    (ha : a ∈ Set.Icc (l : ℝ) (r : ℝ)) {o : BandOrigin} (h : o.check p w q) :
    o.Valid w a (w.bandC (a ^ 2)) (-2 * w.bandC (a ^ 2) * w.bandU (a ^ 2)) := by
  obtain ⟨hc, hs⟩ := BandPhase.bounds hq ha
  have h0 : 0 < l := (of_decide_eq_true hq).1
  have h1 : 0 < a := lt_of_lt_of_le (by exact_mod_cast h0) ha.1
  have ht := hw.band_run hl h1.ne' hp.1 hc hs 0 1600 rfl
  simp only [BandOrigin.check, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hz, hx⟩, hy⟩, h₃⟩, h₄⟩ := h
  obtain ⟨hl₁, hu₁, hl₂, hu₂⟩ := of_decide_eq_true hz
  have hu := Analysis.interval_contains_of_bounds (S := o.first) (by decide) hl₁ hu₁ ht.1
  have hv := Analysis.interval_contains_of_bounds (S := o.second) (by decide) hl₂ hu₂ ht.2.2.1
  have ho := band_round 1
  have hthree := band_round 3
  rw [Rat.cast_one] at ho
  rw [Rat.cast_ofNat] at hthree
  exact
    ⟨hu, hv, within_bound hx (band_sub hu ho) ho,
      within_bound hy (band_sub hv hu) (band_mul hthree hp.1),
      (within_bound h₃ hp.constant_mem (band_round (1 / 10))).trans (by norm_num only),
      (within_bound h₄ hp.correction_mem (band_round (1 / 4))).trans (by norm_num only)⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
