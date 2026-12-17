/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortThroughCosts
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandCentral25
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandCentral34

/-! # Reduction to the ten signed endpoint estimates -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Signed endpoint costs for row 25 with the correction fixed
by the root. The origin bound follows from the knot recurrence. -/
def FirstBandEndpoints : Prop :=
  ∀ a ∈ Set.Icc (bandLeft25 : ℝ) (bandRight25 : ℝ),
    (splineAngularFourier lowRow25.mainTest a).re = 0 →
      let c := lowRow25.bandC (a ^ 2)
      let u := lowRow25.bandU (a ^ 2)
      let f := lowRow25.mainTest
      let b := bandCorrection f a c (-2 * c * u)
      bandCost (fun x ↦ f x - b x) 70.24533 800 ≤ (-46.1) ∧
        bandCost (fun x ↦ f x + b x) 70.24533 800 ≤ 47 ∧
        bandCost (fun x ↦ f x - b x) 70.67381 811 ≤ (-46.1) ∧
        bandCost (fun x ↦ f x + b x) 70.67381 811 ≤ 47

/-- Insert the checked central value at the same bracketed frequency
as the endpoint estimates on row 25. -/
theorem FirstBandEndpoints.costs (h : FirstBandEndpoints) : FirstBandCosts := by
  intro a ha hz
  exact ⟨band_central_25 ha, h a ha hz⟩

/-- Signed endpoint costs for row 34 with the correction fixed
by the root. The origin bound follows from the knot recurrence. -/
def SecondBandEndpoints : Prop :=
  ∀ a ∈ Set.Icc (bandLeft34 : ℝ) (bandRight34 : ℝ),
    (splineAngularFourier lowRow34.mainTest a).re = 0 →
      let c := lowRow34.bandC (a ^ 2)
      let u := lowRow34.bandU (a ^ 2)
      let f := lowRow34.mainTest
      let b := bandCorrection f a c (-2 * c * u)
      bandCost (fun x ↦ f x - b x) 88.67777 1401 ≤ (-55) ∧
        bandCost (fun x ↦ f x + b x) 88.67777 1401 ≤ 55.95 ∧
        bandCost (fun x ↦ f x - b x) 89.05285 1409 ≤ (-55) ∧
        bandCost (fun x ↦ f x + b x) 89.05285 1409 ≤ 55.95 ∧
        bandCost (fun x ↦ f x - b x) 89.15966 1423 ≤ (-55) ∧
        bandCost (fun x ↦ f x + b x) 89.15966 1423 ≤ 55.95

/-- Insert the checked central value at the same bracketed frequency
as the endpoint estimates on row 34. -/
theorem SecondBandEndpoints.costs (h : SecondBandEndpoints) : SecondBandCosts := by
  intro a ha hz
  exact ⟨band_central_34 ha, h a ha hz⟩

/-- Given GRH and the ten signed endpoint estimates, the strong
prime-base test below the prescribed cutoff is equivalent to primality. -/
theorem fixedShort_criterion_of_endpoints {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (h : FirstBandEndpoints)
    (k : SecondBandEndpoints) :
    (∀ p : ℕ,
        p.Prime →
          (p : ℝ) ≤ fixedShortCutoff (Real.log n) →
          PrimeTest.StrongMillerRabinPass n (p : ZMod n)) ↔
      n.Prime := by
  exact fixedShort_criterion_of_costs hn ho hg h.costs k.costs

end PseudoPrime.PrimeTestBounds.MillerRabin
