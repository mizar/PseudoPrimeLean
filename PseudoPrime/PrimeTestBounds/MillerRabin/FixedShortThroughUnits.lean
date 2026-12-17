/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortThroughMiddle
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortUnitBand

/-! # Two shared pairs of auxiliary tests for all five comparisons -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A nonnegative central value makes the explicit formula upper
bound monotone in the log height. Check only the right endpoint. -/
theorem BandTest.ends {f : ℝ → ℝ} {a b X A : ℝ} (h : BandTest f b X A) (hf : 0 ≤ f 0)
    (hab : a ≤ b) : BandEnds f a b X A := by
  refine ⟨?_, h⟩
  obtain ⟨he, hc, hs, R, K, N, hr, hn, hk, hd, hm⟩ := h
  exact
    ⟨he, hc, hs, R, K, N, hr, hn, hk, hd, by linarith only [hm, mul_le_mul_of_nonneg_right hab hf]⟩

/-- The first unit band uses one pair of tests at both base cutoffs.
The bounds place the reflected count strictly between 46 and 48. -/
def FirstUnitBand : Prop :=
  ∃ f g : ℝ → ℝ,
    UnitBandSpectrum lowRow25.mainTest f g ∧
      0 ≤ f 0 ∧
      0 ≤ g 0 ∧
      BandTest f 70.24533 800 (-46.1) ∧
      BandTest g 70.24533 800 47 ∧ BandTest f 70.67381 811 (-46.1) ∧ BandTest g 70.67381 811 47

/-- The second unit band shares one pair across all three cutoffs.
Its reflected count would have to lie strictly between 54 and 56. -/
def SecondUnitBand : Prop :=
  ∃ f g : ℝ → ℝ,
    UnitBandSpectrum lowRow34.mainTest f g ∧
      0 ≤ f 0 ∧
      0 ≤ g 0 ∧
      BandTest f 88.67777 1401 (-55) ∧
      BandTest g 88.67777 1401 55.95 ∧
      BandTest f 89.05285 1409 (-55) ∧
      BandTest g 89.05285 1409 55.95 ∧
      BandTest f 89.15966 1423 (-55) ∧ BandTest g 89.15966 1423 55.95

private theorem even_gap {A B : ℝ} (n : ℤ) (ha : A / 2 < -n) (hb : B / 2 < (n : ℝ) + 1) :
    ⌊A / 2⌋ + ⌊B / 2⌋ < 0 := by
  have h1 : ⌊A / 2⌋ < -n :=
    Int.floor_lt.mpr
      (by
        rw [Int.cast_neg]; exact ha)
  have h2 : ⌊B / 2⌋ < n + 1 :=
    Int.floor_lt.mpr
      (by
        rw [Int.cast_add, Int.cast_one]; exact hb)
  exact (add_lt_add_of_lt_of_le h1 (Int.le_of_lt_add_one h2)).trans_eq (neg_add_cancel n)

/-- Two unit bands supply all five local checks. The common constants
exclude even counts on each row without a skipped spectral interval. -/
theorem shortBandChecks_unit (h : FirstUnitBand) (k : SecondUnitBand) : ShortBandChecks := by
  obtain ⟨f, g, hs, h0, h1', ha, hb, hc, hd⟩ := h
  obtain ⟨u, v, ht, h2', h3', he, hf, hg, hh, hi, hj⟩ := k
  have h1 := even_gap (A := -46.1) (B := 47) 23 (by norm_num only) (by norm_num only)
  have h2 := even_gap (A := -55) (B := 55.95) 27 (by norm_num only) (by norm_num only)
  exact
    ⟨hs.aux (ha.ends h0 (by norm_num only)) (hb.ends h1' (by norm_num only)) h1 _,
      hs.aux (hc.ends h0 (by norm_num only)) (hd.ends h1' (by norm_num only)) h1 _,
      ht.aux (he.ends h2' (by norm_num only)) (hf.ends h3' (by norm_num only)) h2 _,
      ht.aux (hg.ends h2' (by norm_num only)) (hh.ends h3' (by norm_num only)) h2 _,
      ht.aux (hi.ends h2' (by norm_num only)) (hj.ends h3' (by norm_num only)) h2 _⟩

/-- For odd n greater than one the two common auxiliary pairs and
GRH suffice for the corrected prime criterion. -/
theorem fixedShort_criterion_of_units {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (h : FirstUnitBand)
    (k : SecondUnitBand) :
    (∀ p : ℕ,
        p.Prime →
          (p : ℝ) ≤ fixedShortCutoff (Real.log n) →
          PrimeTest.StrongMillerRabinPass n (p : ZMod n)) ↔
      n.Prime := by
  exact fixedShort_criterion_of_bands hn ho hg (shortBandChecks_unit h k)

end PseudoPrime.PrimeTestBounds.MillerRabin
