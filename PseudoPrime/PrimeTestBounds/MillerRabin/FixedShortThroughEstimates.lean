/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandChoice
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow25
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow34

/-! # Scalar estimates for the explicit terminal solutions -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- On row 25 choose the root and two coefficients. Only the original
spectrum, the size of the correction at zero and the right endpoint
costs of the two explicit functions remain to be checked. -/
def FirstBandEstimates : Prop :=
  ∃ a c d : ℝ,
    BandChoice lowRow25.mainTest a c d ∧
      let f := lowRow25.mainTest
      let b := bandCorrection f a c d
      |b 0| ≤ 1 ∧
        bandCost (fun x ↦ f x - b x) 70.24533 800 ≤ (-46.1) ∧
        bandCost (fun x ↦ f x + b x) 70.24533 800 ≤ 47 ∧
        bandCost (fun x ↦ f x - b x) 70.67381 811 ≤ (-46.1) ∧
        bandCost (fun x ↦ f x + b x) 70.67381 811 ≤ 47

/-- Apply the two terminal equations on row 25. The bound at zero
and normalization of the main test give nonnegative central values. -/
theorem first_unit_of_estimates (h : FirstBandEstimates) : FirstUnitBand := by
  obtain ⟨a, c, d, hs, hb, h1, h2, h3, h4⟩ := h
  have hl : lowRow25.s * lowRow25.n = 1600 := by decide +kernel
  obtain ⟨ht, hf, hg⟩ := hs.pair low_row_25_valid hl
  have h0 := (low_row_25_valid.band_main hl).2.1
  refine ⟨_, _, ht, ?_, ?_, hf.test h1, hg.test h2, hf.test h3, hg.test h4⟩
  · exact sub_nonneg.mpr ((abs_le.mp hb).2.trans h0.ge)
  linarith only [h0, (abs_le.mp hb).1]

/-- On row 34 choose the root and two coefficients. Only the original
spectrum, the size of the correction at zero and the right endpoint
costs of the two explicit functions remain to be checked. -/
def SecondBandEstimates : Prop :=
  ∃ a c d : ℝ,
    BandChoice lowRow34.mainTest a c d ∧
      let f := lowRow34.mainTest
      let b := bandCorrection f a c d
      |b 0| ≤ 1 ∧
        bandCost (fun x ↦ f x - b x) 88.67777 1401 ≤ (-55) ∧
        bandCost (fun x ↦ f x + b x) 88.67777 1401 ≤ 55.95 ∧
        bandCost (fun x ↦ f x - b x) 89.05285 1409 ≤ (-55) ∧
        bandCost (fun x ↦ f x + b x) 89.05285 1409 ≤ 55.95 ∧
        bandCost (fun x ↦ f x - b x) 89.15966 1423 ≤ (-55) ∧
        bandCost (fun x ↦ f x + b x) 89.15966 1423 ≤ 55.95

/-- Apply the two terminal equations on row 34. The bound at zero
and normalization of the main test give nonnegative central values. -/
theorem second_unit_of_estimates (h : SecondBandEstimates) : SecondUnitBand := by
  obtain ⟨a, c, d, hs, hb, h1, h2, h3, h4, h5, h6⟩ := h
  have hl : lowRow34.s * lowRow34.n = 1600 := by decide +kernel
  obtain ⟨ht, hf, hg⟩ := hs.pair low_row_34_valid hl
  have h0 := (low_row_34_valid.band_main hl).2.1
  refine ⟨_, _, ht, ?_, ?_, hf.test h1, hg.test h2, hf.test h3, hg.test h4, hf.test h5, hg.test h6⟩
  · exact sub_nonneg.mpr ((abs_le.mp hb).2.trans h0.ge)
  linarith only [h0, (abs_le.mp hb).1]

/-- Under GRH the two rows of scalar estimates suffice for the
fixed-short criterion for every odd input greater than one. -/
theorem fixedShort_criterion_of_estimates {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (h : FirstBandEstimates)
    (k : SecondBandEstimates) :
    (∀ p : ℕ,
        p.Prime →
          (p : ℝ) ≤ fixedShortCutoff (Real.log n) →
          PrimeTest.StrongMillerRabinPass n (p : ZMod n)) ↔
      n.Prime := by
  exact
    fixedShort_criterion_of_units hn ho hg (first_unit_of_estimates h) (second_unit_of_estimates k)

end PseudoPrime.PrimeTestBounds.MillerRabin
