/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortThroughPrefix
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandFinite
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow25
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow34

/-! # Reduce both signed rows to the finite gamma scores -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The two signs on row 25 with the common prefix and exactly
twelve centered terms. All truncation allowances are included. -/
def FirstBandFinite : Prop :=
  ∀ a ∈ Set.Icc (bandLeft25 : ℝ) (bandRight25 : ℝ),
    (splineAngularFourier lowRow25.mainTest a).re = 0 →
      let c := lowRow25.bandC (a ^ 2)
      let d := -2 * c * lowRow25.bandU (a ^ 2)
      bandFiniteScore lowRow25 a c d (-1) 70.24533 800 ≤ (-46.1) ∧
        bandFiniteScore lowRow25 a c d 1 70.24533 800 ≤ 47 ∧
        bandFiniteScore lowRow25 a c d (-1) 70.67381 811 ≤ (-46.1) ∧
        bandFiniteScore lowRow25 a c d 1 70.67381 811 ≤ 47

/-- The verified central values on row 25 justify replacing the
infinite gamma series by the same twelve terms at each cutoff. -/
theorem FirstBandFinite.prefix (h : FirstBandFinite) : FirstBandPrefix := by
  intro a ha hz
  have h₀ : 0 < bandLeft25 := by decide +kernel
  have h₁ : 0 < a := lt_of_lt_of_le (by exact_mod_cast h₀) ha.1
  have step := fun s : ℝ ↦
    (band_origin_25 ha).finite_score (s := s) low_row_25_valid (by decide +kernel)
      (by decide +kernel) h₁ hz
  have hm := step (-1) (by norm_num only)
  have hp := step 1 (by norm_num only)
  simp only [neg_one_mul, ← sub_eq_add_neg] at hm
  simp only [one_mul] at hp
  obtain ⟨h1, h2, h3, h4⟩ := h a ha hz
  exact ⟨(hm _ _).trans h1, (hp _ _).trans h2, (hm _ _).trans h3, (hp _ _).trans h4⟩

/-- The two signs on row 34 with the common prefix and exactly
twelve centered terms. All truncation allowances are included. -/
def SecondBandFinite : Prop :=
  ∀ a ∈ Set.Icc (bandLeft34 : ℝ) (bandRight34 : ℝ),
    (splineAngularFourier lowRow34.mainTest a).re = 0 →
      let c := lowRow34.bandC (a ^ 2)
      let d := -2 * c * lowRow34.bandU (a ^ 2)
      bandFiniteScore lowRow34 a c d (-1) 88.67777 1401 ≤ (-55) ∧
        bandFiniteScore lowRow34 a c d 1 88.67777 1401 ≤ 55.95 ∧
        bandFiniteScore lowRow34 a c d (-1) 89.05285 1409 ≤ (-55) ∧
        bandFiniteScore lowRow34 a c d 1 89.05285 1409 ≤ 55.95 ∧
        bandFiniteScore lowRow34 a c d (-1) 89.15966 1423 ≤ (-55) ∧
        bandFiniteScore lowRow34 a c d 1 89.15966 1423 ≤ 55.95

/-- The verified central values on row 34 justify replacing the
infinite gamma series by the same twelve terms at each cutoff. -/
theorem SecondBandFinite.prefix (h : SecondBandFinite) : SecondBandPrefix := by
  intro a ha hz
  have h₀ : 0 < bandLeft34 := by decide +kernel
  have h₁ : 0 < a := lt_of_lt_of_le (by exact_mod_cast h₀) ha.1
  have step := fun s : ℝ ↦
    (band_origin_34 ha).finite_score (s := s) low_row_34_valid (by decide +kernel)
      (by decide +kernel) h₁ hz
  have hm := step (-1) (by norm_num only)
  have hp := step 1 (by norm_num only)
  simp only [neg_one_mul, ← sub_eq_add_neg] at hm
  simp only [one_mul] at hp
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h a ha hz
  exact
    ⟨(hm _ _).trans h1, (hp _ _).trans h2, (hm _ _).trans h3, (hp _ _).trans h4, (hm _ _).trans h5,
      (hp _ _).trans h6⟩

/-- Under GRH the ten signed comparisons now use only the finite
gamma cutoff and the common direct prime-power enumeration. -/
theorem fixedShort_criterion_of_finite {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (h : FirstBandFinite)
    (k : SecondBandFinite) :
    (∀ p : ℕ,
        p.Prime →
          (p : ℝ) ≤ fixedShortCutoff (Real.log n) →
          PrimeTest.StrongMillerRabinPass n (p : ZMod n)) ↔
      n.Prime := by
  exact fixedShort_criterion_of_prefix hn ho hg h.prefix k.prefix

end PseudoPrime.PrimeTestBounds.MillerRabin
