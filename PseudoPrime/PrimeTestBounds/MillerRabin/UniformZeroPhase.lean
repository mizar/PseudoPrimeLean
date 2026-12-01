/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Weighted zero mass and phase surplus -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A pointwise phase surplus on selected zeros contributes at least the
selected kernel mass times the phase threshold. Multiplicities can be included
in the index type or in the summands. -/
public theorem phase_surplus_ge_mass {ι : Type*} (s : Set ι) (w r : ι → ℝ) (δ : ℝ)
    (h₀ : ∀ i, 0 ≤ w i + r i) (hs : ∀ i ∈ s, δ * w i ≤ w i + r i)
    (hw : Summable (s.indicator w)) (hr : Summable (fun i ↦ w i + r i)) :
    δ * (∑' i, s.indicator w i) ≤ ∑' i, (w i + r i) := by
  rw [← tsum_mul_left]
  apply Summable.tsum_le_tsum _ (hw.mul_left δ) hr
  intro i
  by_cases hi : i ∈ s
  · rw [Set.indicator_of_mem hi]
    exact hs i hi
  · rw [Set.indicator_of_notMem hi, mul_zero]
    exact h₀ i

end PseudoPrime.PrimeTestBounds.MillerRabin
