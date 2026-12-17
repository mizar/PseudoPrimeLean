/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortThroughWindows
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandAccept
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandBox25
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandBox34
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow25
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow34

/-! # Reduction to the central and endpoint estimates -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Remaining origin and endpoint estimates for row 25. Both
coefficients are fixed functions of the bracketed root. -/
def FirstBandCosts : Prop :=
  ∀ a ∈ Set.Icc (bandLeft25 : ℝ) (bandRight25 : ℝ),
    (splineAngularFourier lowRow25.mainTest a).re = 0 →
      let c := lowRow25.bandC (a ^ 2)
      let u := lowRow25.bandU (a ^ 2)
      let f := lowRow25.mainTest
      let b := bandCorrection f a c (-2 * c * u)
      |b 0| ≤ 1 ∧
        bandCost (fun x ↦ f x - b x) 70.24533 800 ≤ (-46.1) ∧
        bandCost (fun x ↦ f x + b x) 70.24533 800 ≤ 47 ∧
        bandCost (fun x ↦ f x - b x) 70.67381 811 ≤ (-46.1) ∧
        bandCost (fun x ↦ f x + b x) 70.67381 811 ≤ 47

private theorem accepts_25 : bandBox25.accepts lowRow25 := by decide +kernel

/-- Apply the six verified comparisons on row 25 to discharge the
inner expansion and all restrictions on the two scalar coefficients. -/
theorem FirstBandCosts.window (h : FirstBandCosts) : FirstBandWindow := by
  intro a ha hz
  have hp : lowRow25.Paired := by
    unfold ShortRow.Paired
    decide +kernel
  obtain ⟨hc, hc', hd, he⟩ :=
    (band_box_25 ha).expansion low_row_25_valid (by decide +kernel) hp hz accepts_25
  exact ⟨_, _, hc, hc', hd, he, h a ha hz⟩

/-- Remaining origin and endpoint estimates for row 34. Both
coefficients are fixed functions of the bracketed root. -/
def SecondBandCosts : Prop :=
  ∀ a ∈ Set.Icc (bandLeft34 : ℝ) (bandRight34 : ℝ),
    (splineAngularFourier lowRow34.mainTest a).re = 0 →
      let c := lowRow34.bandC (a ^ 2)
      let u := lowRow34.bandU (a ^ 2)
      let f := lowRow34.mainTest
      let b := bandCorrection f a c (-2 * c * u)
      |b 0| ≤ 1 ∧
        bandCost (fun x ↦ f x - b x) 88.67777 1401 ≤ (-55) ∧
        bandCost (fun x ↦ f x + b x) 88.67777 1401 ≤ 55.95 ∧
        bandCost (fun x ↦ f x - b x) 89.05285 1409 ≤ (-55) ∧
        bandCost (fun x ↦ f x + b x) 89.05285 1409 ≤ 55.95 ∧
        bandCost (fun x ↦ f x - b x) 89.15966 1423 ≤ (-55) ∧
        bandCost (fun x ↦ f x + b x) 89.15966 1423 ≤ 55.95

private theorem accepts_34 : bandBox34.accepts lowRow34 := by decide +kernel

/-- Apply the six verified comparisons on row 34 to discharge the
inner expansion and all restrictions on the two scalar coefficients. -/
theorem SecondBandCosts.window (h : SecondBandCosts) : SecondBandWindow := by
  intro a ha hz
  have hp : lowRow34.Paired := by
    unfold ShortRow.Paired
    decide +kernel
  obtain ⟨hc, hc', hd, he⟩ :=
    (band_box_34 ha).expansion low_row_34_valid (by decide +kernel) hp hz accepts_34
  exact ⟨_, _, hc, hc', hd, he, h a ha hz⟩

/-- Under GRH only two central values and ten endpoint costs remain
for the prime-base criterion. The root and spectral checks are internal. -/
theorem fixedShort_criterion_of_costs {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (h : FirstBandCosts)
    (k : SecondBandCosts) :
    (∀ p : ℕ,
        p.Prime →
          (p : ℝ) ≤ fixedShortCutoff (Real.log n) →
          PrimeTest.StrongMillerRabinPass n (p : ZMod n)) ↔
      n.Prime := by
  exact fixedShort_criterion_of_windows hn ho hg h.window k.window

end PseudoPrime.PrimeTestBounds.MillerRabin
