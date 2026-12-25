/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalBandCost

/-! # Finite block budgets for the high sieve -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Each admissible interval has an extended length H = b - a + 2B.
The ratio 4H/B lies in the range of the uniform band estimate. -/
theorem high_ratio_range {x a b : ℝ} (hx : 0 < x) (hl : 280 ≤ Real.log x)
    (hi : HighInterval x a b) :
    let B := 0.003 * Real.sqrt x
    1 ≤ 4 * (b - a + 2 * B) / B ∧ 4 * (b - a + 2 * B) / B ≤ 1350 * Real.log x := by
  intro B
  have hs := Real.sqrt_pos_of_pos hx
  have hb : 0 < B := mul_pos (by norm_num only) hs
  rw [le_div_iff₀ hb, div_le_iff₀ hb]
  constructor
  · linarith only [hi.1, hi.2.1, hb]
  · unfold B
    linarith only [hi.2.2, mul_le_mul_of_nonneg_right hl hs.le, hs]

/-- For each interval choose finitely many nonnegative weights and positive
frequency scales. Their total budget and the pointwise majorization must
hold for the same family at every dyadic frequency. -/
@[expose]
def HighBlockBound (x : ℝ) : Prop :=
  let L := Real.log x
  let z := highCutoff L
  let B := 0.003 * Real.sqrt x
  ∀ a b,
    HighInterval x a b →
      ∃ (ι : Type) (t : Finset ι) (c s : ι → ℝ),
        (∀ j ∈ t, 0 ≤ c j ∧ 0 < s j) ∧
          (∑ j ∈ t, c j) ≤
            (25000 * Real.exp (-(35 / 3)) + 1400 * Real.exp (-(35 / 3)) ^ 2) * Real.sqrt x /
              (windowSelberg z) ^ 2 ∧
          ∀ i : ℕ,
            ‖sieveBand z a b B i‖ ≤
              ∑ j ∈ t, c j * (4 / Real.pi * bandCost (4 * (b - a + 2 * B) / B) (2 ^ i * s j))

/-- Exchange the two finite sums and telescope at each fixed scale.
The total coefficient bound then gives the oscillatory allowance. -/
theorem high_bands_of_blocks {x : ℝ} (hx : 0 < x) (hl : 280 ≤ Real.log x) (h : HighBlockBound x) :
    HighBandBound x := by
  intro a b hi N
  obtain ⟨ι, t, c, s, hp, hc, hm⟩ := h a b hi
  obtain ⟨hr, hu⟩ := high_ratio_range hx hl hi
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ hm i).trans ?_)
  rw [Finset.sum_comm]
  refine le_trans (b := ∑ j ∈ t, c j * (5.25 * Real.log (Real.log x))) ?_ ?_
  · refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (high_band_cost hl hr hu (hp j hj).2 _) (hp j hj).1
  rw [← Finset.sum_mul, mul_comm]
  exact
    mul_le_mul_of_nonneg_left hc
      (mul_nonneg (by norm_num only) (Real.log_nonneg (by linarith only [hl])))

/-- The finite block estimates suffice for the high backward sieve
by summing frequencies and passing to the limit. -/
theorem high_backward_of_blocks {x : ℝ} (hx : 0 < x) (hl : 280 ≤ Real.log x)
    (h : HighBlockBound x) :
    BackwardSieve x (Real.log x / (2 * Real.pi * 0.38)) (2 / 7 + -9.5 / Real.log x) 0.4 := by
  exact high_backward_of_bands hx hl (high_bands_of_blocks hx hl h)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
