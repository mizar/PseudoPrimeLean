/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortBern
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalIntegerTrace

/-! # Computing all 32 corrections in a single integer pass -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The successive normalized products specify the input to the
weighted terms. The executable loop below carries just the current pair. -/
private def shortChain (t : ℤ) (N : ℕ) : ℕ → ℤ × ℤ
  | 0 => (2 ^ 48, 0)
  | k + 1 => shortMul (shortChain t N k) (shortRatio t N k)

/-- The j-th correction uses the product of the first 2j+1 ratios. -/
private def shortTerm (t : ℤ) (N j : ℕ) : ℤ × ℤ :=
  shortMul (shortChain t N (2 * j + 1)) (shortWeight j)

/-- The first pair carries the even product and the second pair carries
the running sum including the pole. Each step consumes two ratios. -/
@[expose]
def shortScan (t : ℤ) (N : ℕ) : ℕ → (ℤ × ℤ) × (ℤ × ℤ)
  | 0 => ((2 ^ 48, 0), shortPole t N)
  | j + 1 =>
    let prev := shortScan t N j
    let odd := shortMul prev.1 (shortRatio t N (2 * j))
    (shortMul odd (shortRatio t N (2 * j + 1)), prev.2 + shortMul odd (shortWeight j))

/-- The loop preserves both the product index and the partial sum. -/
private theorem short_scan_eq (t : ℤ) (N j : ℕ) :
    shortScan t N j =
      (shortChain t N (2 * j), shortPole t N + ∑ i ∈ Finset.range j, shortTerm t N i) := by
  induction j with
  | zero => rw [shortScan, mul_zero, shortChain, Finset.range_zero, Finset.sum_empty, add_zero]
  | succ j ih =>
    rw [shortScan, ih, Nat.mul_succ, Finset.sum_range_succ, ← add_assoc]
    rfl

/-- After 31 full steps only the last odd product is needed. The output
therefore uses 63 ratios and exactly 32 weighted products. -/
@[expose]
def shortCoefficient (t : ℤ) (N : ℕ) : ℤ × ℤ :=
  let prev := shortScan t N 31
  let odd := shortMul prev.1 (shortRatio t N 62)
  prev.2 + shortMul odd (shortWeight 31)

/-- The last update completes the sum without evaluating a 64th ratio. -/
private theorem short_coefficient_eq (t : ℤ) (N : ℕ) :
    shortCoefficient t N = shortPole t N + ∑ i ∈ Finset.range 32, shortTerm t N i := by
  rw [shortCoefficient, short_scan_eq, Finset.sum_range_succ _ 31, ← add_assoc]
  rfl

/-- Exact computation of the coefficient supplies all normalized input
bounds and the complete integer recurrence at a positive cutoff. -/
private theorem computed_weights {s : ℂ} {t : ℤ} (hr : s.re = 1 / 2) (hi : s.im = t / 10 ^ 9)
    {N : ℕ} (hn : 0 < N) :
    ShortWeights s N (shortChain t N) (shortTerm t N) (shortPole t N) (shortCoefficient t N) := by
  refine ⟨rfl, ?_, ?_, short_pole_error hr hi N, short_coefficient_eq t N⟩
  · intro k _
    exact ⟨shortRatio t N k, short_ratio_error hr hi hn k, by rw [shortChain]⟩
  · intro j hj
    exact ⟨shortWeight j, short_weight_error hj, rfl⟩

/-- On the critical line the computed coefficient and a power table
give the entire trace at one endpoint in billionths. -/
theorem short_computed_trace {t δ : ℝ} {m : ℤ} (he : t + δ = m / 10 ^ 9) {N : ℕ} (hn : 0 < N)
    {f : ℕ → ℤ × ℤ} (hf : ShortTable t δ N f) :
    ShortTrace N (t + δ) (shortOutput N f (shortCoefficient m N)) := by
  refine short_integer_trace hf (computed_weights ?_ ?_ hn)
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      mul_zero, zero_mul, sub_zero, add_zero]
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      mul_one, zero_mul, add_zero, zero_add, he]

/-- The only numerical premises left at a rational center in billionths
are two power tables and the final dot test. All 32 correction weights,
the pole and the ratios are verified by the integer computation. -/
theorem zero_of_short_tables {r : ℚ} {m : ℤ} (he : (r : ℝ) = m / 10 ^ 9) {N : ℕ} {f g : ℕ → ℤ × ℤ}
    (hn : 128 ≤ N) (hm : N ≤ 1600) (hr : 14 ≤ (r : ℝ)) (hu : (r : ℝ) ≤ 5999)
    (ht : (r : ℝ) + 65 ≤ 4 * (N : ℝ)) (hf : ShortTable r (-(1 / 1000000)) N f)
    (hg : ShortTable r (1 / 1000000) N g)
    (hd :
      boxDot (shortOutput N f (shortCoefficient (m - 1000) N))
          (shortOutput N g (shortCoefficient (m + 1000) N)) (1 / 10 ^ 11 + 18 / 10 ^ 9) =
        true) :
    ∃ t ∈ Set.Ioo ((r : ℝ) - 1 / 1000000) ((r : ℝ) + 1 / 1000000),
      riemannZeta (↑(1 / 2 : ℝ) + ↑t * Complex.I) = 0 := by
  have hp : 0 < N := lt_of_lt_of_le (by decide : 0 < 128) hn
  apply zero_of_short_traces hn hm hr hu ht _ _ hd
  · rw [sub_eq_add_neg]
    refine short_computed_trace ?_ hp hf
    rw [he, Int.cast_sub, Int.cast_ofNat]
    ring
  · refine short_computed_trace ?_ hp hg
    rw [he, Int.cast_add, Int.cast_ofNat]
    ring

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
