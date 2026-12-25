/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalModePartition
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalTripleBounds

/-! # Unconditional high sieve box bound -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Substituting d=grm and e=grn transforms de/g into gr²mn.
The inner frequency and second axis sums then give one rectangle. -/
private theorem mode_rectangle_eq (z : ℕ) (a b B : ℝ) (N : ℕ) {g : ℕ} (hg : 0 < g) (r i k : ℕ) :
    let Z := (z : ℝ) / ↑(g * r)
    (∑ m ∈ sieveDyadic (Z / 2 ^ i),
        ∑ n ∈ sieveDyadic (Z / 2 ^ k),
          (windowWeight z (g * r * m) : ℂ) * windowWeight z (g * r * n) *
            modulusBand a b B N (g * r * m * (g * r * n) / g)) =
      modeRectangle z a b B N g r i k := by
  have he (m n : ℕ) : g * r * m * (g * r * n) / g = g * r ^ 2 * m * n :=
    Nat.div_eq_of_eq_mul_right hg (by ring)
  simp only [modeRectangle, modeWeight, Nat.cast_mul, mode_frequency_set, Finset.sum_product, he,
    modulusBand, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- The exact signed expansion uses one Möbius factor per rectangle.
In particular its sign is independent of the two frequency signs. -/
theorem sieve_band_rectangles (z : ℕ) (a b B : ℝ) (N : ℕ) :
    sieveBand z a b B N =
      ∑ p ∈ modeSquare z,
        (ArithmeticFunction.moebius p.2 : ℂ) *
          ∑ i ∈ Finset.range z, ∑ k ∈ Finset.range z, modeRectangle z a b B N p.1 p.2 i k := by
  let w := fun v : ℕ × ℕ ↦ (windowWeight z v.1 : ℂ) * windowWeight z v.2
  rw [sieve_band_lcm, ← Finset.sum_product']
  apply (mode_lcm_exchange z w (modulusBand a b B N)).trans
  refine Finset.sum_congr rfl fun p h ↦ ?_
  obtain ⟨hg, hr⟩ := Finset.mem_product.mp h
  have hp := (Finset.mem_Icc.mp hg).1
  rw [mode_multiple_partition (Nat.mul_pos hp (Finset.mem_Icc.mp hr).1)]
  exact
    congrArg (_ * ·)
      (Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun k _ ↦ mode_rectangle_eq z a b B N hp p.2 i k)

/-- The triangle inequality costs no additional coefficient because
the Möbius function has absolute value at most one. -/
theorem rectangle_expansion (z : ℕ) : RectangleExpansion z := by
  intro a b B N
  rw [sieve_band_rectangles, ← Finset.sum_product']
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun p _ ↦ ?_
  have hm : ‖(ArithmeticFunction.moebius p.2 : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast, ← Int.cast_abs, ← Int.cast_one (R := ℝ)]
    exact Int.cast_le.mpr ArithmeticFunction.abs_moebius_le_one
  rw [norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) hm).trans
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)

/-- Every high interval satisfies the fixed box bound. All inputs
to the frequency estimate are now consequences of the log cutoff. -/
theorem high_box_bound {x : ℝ} (hx : 0 < x) (hl : 280 ≤ Real.log x) : HighBoxBound x := by
  exact high_box_of_rectangles hx hl (rectangle_expansion _)

/-- Above log height 280 the backward sieve with width parameter
0.38 and additive cost 0.4 follows from the proved box and coefficient
bounds, independently of the Riemann hypothesis and the zero grids. -/
theorem high_backward_sieve {x : ℝ} (hx : 0 < x) (hl : 280 ≤ Real.log x) :
    BackwardSieve x (Real.log x / (2 * Real.pi * 0.38)) (2 / 7 + -9.5 / Real.log x) 0.4 := by
  exact
    high_backward_of_blocks hx hl
      (high_blocks_of_box hx hl (sieve_triple_bounds _) (high_box_bound hx hl))

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
