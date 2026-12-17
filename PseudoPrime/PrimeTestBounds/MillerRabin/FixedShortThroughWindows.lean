/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortThroughEstimates
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandRoot25
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandRoot34
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandExpansion

/-! # Combining the certified roots with the two remaining estimates -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- At any root in the certified interval for row 25, check the
normalized expansion and the endpoint costs for the resulting tests.
The bracket itself and existence of a root are proved separately. -/
def FirstBandWindow : Prop :=
  ∀ a ∈ Set.Icc (bandLeft25 : ℝ) (bandRight25 : ℝ),
    (splineAngularFourier lowRow25.mainTest a).re = 0 →
      ∃ c u : ℝ,
        0 < c ∧
          c ≤ 0.084 ∧
            -2 * c * u ∈ Set.Icc (0 : ℝ) 0.23 ∧
              BandExpansion lowRow25.mainTest (a ^ 2) c u ∧
                let f := lowRow25.mainTest
                let b := bandCorrection f a c (-2 * c * u)
                |b 0| ≤ 1 ∧
                  bandCost (fun x ↦ f x - b x) 70.24533 800 ≤ (-46.1) ∧
                  bandCost (fun x ↦ f x + b x) 70.24533 800 ≤ 47 ∧
                  bandCost (fun x ↦ f x - b x) 70.67381 811 ≤ (-46.1) ∧
                  bandCost (fun x ↦ f x + b x) 70.67381 811 ≤ 47

/-- Use the proved interval for row 25 to select a root. The
normalized expansion supplies the inner spectral comparison there. -/
theorem FirstBandWindow.estimates (h : FirstBandWindow) : FirstBandEstimates := by
  obtain ⟨a, ha, hz⟩ := band_root_25
  obtain ⟨c, u, hc, hc', hd, he, hb⟩ := h a ha hz
  exact
    ⟨a, c, -2 * c * u,
      band_choice_of_root ha (by decide +kernel) (by decide +kernel) hz hc hc' hd he, hb⟩

/-- At any root in the certified interval for row 34, check the
normalized expansion and the endpoint costs for the resulting tests.
The bracket itself and existence of a root are proved separately. -/
def SecondBandWindow : Prop :=
  ∀ a ∈ Set.Icc (bandLeft34 : ℝ) (bandRight34 : ℝ),
    (splineAngularFourier lowRow34.mainTest a).re = 0 →
      ∃ c u : ℝ,
        0 < c ∧
          c ≤ 0.084 ∧
            -2 * c * u ∈ Set.Icc (0 : ℝ) 0.23 ∧
              BandExpansion lowRow34.mainTest (a ^ 2) c u ∧
                let f := lowRow34.mainTest
                let b := bandCorrection f a c (-2 * c * u)
                |b 0| ≤ 1 ∧
                  bandCost (fun x ↦ f x - b x) 88.67777 1401 ≤ (-55) ∧
                  bandCost (fun x ↦ f x + b x) 88.67777 1401 ≤ 55.95 ∧
                  bandCost (fun x ↦ f x - b x) 89.05285 1409 ≤ (-55) ∧
                  bandCost (fun x ↦ f x + b x) 89.05285 1409 ≤ 55.95 ∧
                  bandCost (fun x ↦ f x - b x) 89.15966 1423 ≤ (-55) ∧
                  bandCost (fun x ↦ f x + b x) 89.15966 1423 ≤ 55.95

/-- Use the proved interval for row 34 to select a root. The
normalized expansion supplies the inner spectral comparison there. -/
theorem SecondBandWindow.estimates (h : SecondBandWindow) : SecondBandEstimates := by
  obtain ⟨a, ha, hz⟩ := band_root_34
  obtain ⟨c, u, hc, hc', hd, he, hb⟩ := h a ha hz
  exact
    ⟨a, c, -2 * c * u,
      band_choice_of_root ha (by decide +kernel) (by decide +kernel) hz hc hc' hd he, hb⟩

/-- Under GRH the two estimates at bracketed frequencies suffice for
the corrected criterion. Both roots and both pairs of compact auxiliary
functions are constructed within the proof. -/
theorem fixedShort_criterion_of_windows {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (h : FirstBandWindow)
    (k : SecondBandWindow) :
    (∀ p : ℕ,
        p.Prime →
          (p : ℝ) ≤ fixedShortCutoff (Real.log n) →
          PrimeTest.StrongMillerRabinPass n (p : ZMod n)) ↔
      n.Prime := by
  exact fixedShort_criterion_of_estimates hn ho hg h.estimates k.estimates

end PseudoPrime.PrimeTestBounds.MillerRabin
