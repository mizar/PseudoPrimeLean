/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortThroughFinite
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandThreshold
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandLimits25
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandLimits34
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow25
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow34

/-! # The ten direct prime-power mass thresholds -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Direct prefix requirements on row 25 for both signs. The
right endpoint costs are rounded up to the next ten-thousandth. -/
def FirstBandMass : Prop :=
  ∀ a ∈ Set.Icc (bandLeft25 : ℝ) (bandRight25 : ℝ),
    1545701 / 10000 ≤ bandMass lowRow25 a (-1) 800 ∧
      988876 / 10000 ≤ bandMass lowRow25 a 1 800 ∧
      1553086 / 10000 ≤ bandMass lowRow25 a (-1) 811 ∧ 998630 / 10000 ≤ bandMass lowRow25 a 1 811

/-- Insert the uniform conductor and gamma enclosures to recover
the finite costs on row 25 from direct masses alone. -/
theorem FirstBandMass.finite (h : FirstBandMass) : FirstBandFinite := by
  intro a ha _
  have hb := band_limits_25 ha
  obtain ⟨h1, h2, h3, h4⟩ := h a ha
  refine
    ⟨hb.score (by norm_num only) ?_ h1, hb.score (by norm_num only) ?_ h2,
      hb.score (by norm_num only) ?_ h3, hb.score (by norm_num only) ?_ h4⟩
  all_goals
    norm_num only [bandUpper, bandLimits25, lowRow25, bandScale, max_def, ite_true, ite_false]

/-- Direct prefix requirements on row 34 for both signs. The
right endpoint costs are rounded up to the next ten-thousandth. -/
def SecondBandMass : Prop :=
  ∀ a ∈ Set.Icc (bandLeft34 : ℝ) (bandRight34 : ℝ),
    1906379 / 10000 ≤ bandMass lowRow34 a (-1) 1401 ∧
      1367051 / 10000 ≤ bandMass lowRow34 a 1 1401 ∧
      1912622 / 10000 ≤ bandMass lowRow34 a (-1) 1409 ∧
      1375812 / 10000 ≤ bandMass lowRow34 a 1 1409 ∧
      1914399 / 10000 ≤ bandMass lowRow34 a (-1) 1423 ∧ 1378307 / 10000 ≤ bandMass lowRow34 a 1 1423

/-- Insert the uniform conductor and gamma enclosures to recover
the finite costs on row 34 from direct masses alone. -/
theorem SecondBandMass.finite (h : SecondBandMass) : SecondBandFinite := by
  intro a ha _
  have hb := band_limits_34 ha
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h a ha
  refine
    ⟨hb.score (by norm_num only) ?_ h1, hb.score (by norm_num only) ?_ h2,
      hb.score (by norm_num only) ?_ h3, hb.score (by norm_num only) ?_ h4,
      hb.score (by norm_num only) ?_ h5, hb.score (by norm_num only) ?_ h6⟩
  all_goals
    norm_num only [bandUpper, bandLimits34, lowRow34, bandScale, max_def, ite_true, ite_false]

/-- The ten direct lower bounds suffice under GRH. All spectral,
central, gamma and omitted prime-power estimates are internal. -/
theorem fixedShort_criterion_of_band_mass {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (h : FirstBandMass)
    (k : SecondBandMass) :
    (∀ p : ℕ,
        p.Prime →
          (p : ℝ) ≤ fixedShortCutoff (Real.log n) →
          PrimeTest.StrongMillerRabinPass n (p : ZMod n)) ↔
      n.Prime := by
  exact fixedShort_criterion_of_finite hn ho hg h.finite k.finite

end PseudoPrime.PrimeTestBounds.MillerRabin
