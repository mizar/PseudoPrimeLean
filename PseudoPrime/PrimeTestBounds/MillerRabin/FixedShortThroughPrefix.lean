/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortThroughEndpoints
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandPrefix
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandTail25
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandTail34

/-! # Ten estimates on the common prime-power prefix -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The signed estimates on row 25 with only the direct prime powers
and a fixed allowance of 0.01 for the remaining tail. -/
def FirstBandPrefix : Prop :=
  ∀ a ∈ Set.Icc (bandLeft25 : ℝ) (bandRight25 : ℝ),
    (splineAngularFourier lowRow25.mainTest a).re = 0 →
      let c := lowRow25.bandC (a ^ 2)
      let u := lowRow25.bandU (a ^ 2)
      let f := lowRow25.mainTest
      let b := bandCorrection f a c (-2 * c * u)
      bandPrefix (fun x ↦ f x - b x) 70.24533 800 ≤ (-46.1) ∧
        bandPrefix (fun x ↦ f x + b x) 70.24533 800 ≤ 47 ∧
        bandPrefix (fun x ↦ f x - b x) 70.67381 811 ≤ (-46.1) ∧
        bandPrefix (fun x ↦ f x + b x) 70.67381 811 ≤ 47

/-- Apply the same pair of uniform tail bounds at every endpoint
on row 25, with no additional assumption on the frequency. -/
theorem FirstBandPrefix.endpoints (h : FirstBandPrefix) : FirstBandEndpoints := by
  intro a ha hz
  obtain ⟨hm, hp⟩ := (band_tail_25 ha).costs
  obtain ⟨h1, h2, h3, h4⟩ := h a ha hz
  exact ⟨(hm _ _).trans h1, (hp _ _).trans h2, (hm _ _).trans h3, (hp _ _).trans h4⟩

/-- The signed estimates on row 34 with only the direct prime powers
and a fixed allowance of 0.01 for the remaining tail. -/
def SecondBandPrefix : Prop :=
  ∀ a ∈ Set.Icc (bandLeft34 : ℝ) (bandRight34 : ℝ),
    (splineAngularFourier lowRow34.mainTest a).re = 0 →
      let c := lowRow34.bandC (a ^ 2)
      let u := lowRow34.bandU (a ^ 2)
      let f := lowRow34.mainTest
      let b := bandCorrection f a c (-2 * c * u)
      bandPrefix (fun x ↦ f x - b x) 88.67777 1401 ≤ (-55) ∧
        bandPrefix (fun x ↦ f x + b x) 88.67777 1401 ≤ 55.95 ∧
        bandPrefix (fun x ↦ f x - b x) 89.05285 1409 ≤ (-55) ∧
        bandPrefix (fun x ↦ f x + b x) 89.05285 1409 ≤ 55.95 ∧
        bandPrefix (fun x ↦ f x - b x) 89.15966 1423 ≤ (-55) ∧
        bandPrefix (fun x ↦ f x + b x) 89.15966 1423 ≤ 55.95

/-- Apply the same pair of uniform tail bounds at every endpoint
on row 34, with no additional assumption on the frequency. -/
theorem SecondBandPrefix.endpoints (h : SecondBandPrefix) : SecondBandEndpoints := by
  intro a ha hz
  obtain ⟨hm, hp⟩ := (band_tail_34 ha).costs
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h a ha hz
  exact
    ⟨(hm _ _).trans h1, (hp _ _).trans h2, (hm _ _).trans h3, (hp _ _).trans h4, (hm _ _).trans h5,
      (hp _ _).trans h6⟩

/-- Under GRH it suffices to verify the two signs at five endpoints
using the common prefix through 179871 and the archimedean terms. -/
theorem fixedShort_criterion_of_prefix {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (h : FirstBandPrefix)
    (k : SecondBandPrefix) :
    (∀ p : ℕ,
        p.Prime →
          (p : ℝ) ≤ fixedShortCutoff (Real.log n) →
          PrimeTest.StrongMillerRabinPass n (p : ZMod n)) ↔
      n.Prime := by
  exact fixedShort_criterion_of_endpoints hn ho hg h.endpoints k.endpoints

end PseudoPrime.PrimeTestBounds.MillerRabin
