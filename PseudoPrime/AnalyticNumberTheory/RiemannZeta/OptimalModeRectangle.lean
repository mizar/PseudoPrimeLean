/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalHighAxis
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalPairedBlock

/-! # High sieve estimate on dyadic rectangles -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The paired Fourier block at fixed gcd g and Möbius divisor r.
The indices i and k specify the two dyadic widths, N the frequency band. -/
@[expose]
noncomputable def modeRectangle (z : ℕ) (a b B : ℝ) (N g r i k : ℕ) : ℂ :=
  let Z := (z : ℝ) / (g * (r : ℝ))
  ∑ v ∈ sieveDyadic (Z / 2 ^ i) ×ˢ sieveDyadic (2 ^ N) ×ˢ sieveDyadic (Z / 2 ^ k),
    modeWeight z (g * r) v *
      (remainderMode a b B (g * r ^ 2 * v.1 * v.2.2) v.2.1 +
        remainderMode a b B (g * r ^ 2 * v.1 * v.2.2) (-v.2.1 : ℤ))

/-- At the high cutoff, every paired rectangle satisfies the
estimate in Appendix E.5 with the full central weights and the fixed modulus cap. -/
theorem mode_rectangle_le {x a b : ℝ} (hx : 0 < x) (hl : 280 ≤ Real.log x) (hi : HighInterval x a b)
    {g r : ℕ} (hg : 0 < g) (hr : 0 < r) (N i k : ℕ) :
    let z := highCutoff (Real.log x)
    let B := 0.003 * Real.sqrt x
    let H := b - a + 2 * B
    ‖modeRectangle z a b B N g r i k‖ ≤
      ∑ l ∈ Finset.Icc 1 z,
        boxWeight z x (g, r, l, i, k) *
          (4 / Real.pi *
            bandCost (4 * H / B) (2 ^ N * (2 * Real.pi * H / boxModulus z (g, r, l, i, k)))) := by
  let z := highCutoff (Real.log x)
  let Z := (z : ℝ) / (g * (r : ℝ))
  let B := 0.003 * Real.sqrt x
  have hz : 1 ≤ z :=
    Nat.le_floor
      (by
        rw [Nat.cast_one]
        linarith only [hl, Real.add_one_le_exp (2 / 7 * Real.log x - 10)])
  have hb : 0 < B := mul_pos (by norm_num only) (Real.sqrt_pos_of_pos hx)
  have hh := add_pos_of_nonneg_of_pos (sub_nonneg.mpr (hi.1.trans hi.2.1)) (mul_pos two_pos hb)
  have hc :=
    Finset.sum_nonneg (s := Finset.Icc 1 z)
      (fun l h ↦ central_gcd_nonneg hz hx hg hr (Finset.mem_Icc.mp h).1 i k)
  have hu := high_axis_range hz hg hr i
  have hv := high_axis_range hz hg hr k
  have he :=
    paired_block_le (t := sieveDyadic (2 ^ N) ×ˢ sieveDyadic (Z / 2 ^ k)) hz (Nat.mul_pos hg hr)
      (pow_pos two_pos N) hv.1 (fun _ h ↦ Finset.mem_product.mp h) hu.1
      (Nat.mul_pos hg (pow_pos hr 2)) hb hh hc hu.2.2 hv.2.2
      (fun _ h ↦ high_axis_cube hx hl (high_phase_range hx hl hi h) hg hr i)
      (fun _ h ↦ high_central_sum hz hx hg hr (high_phase_range hx hl hi h) i k)
  rw [Nat.cast_mul, Nat.cast_pow, Finset.sum_mul] at he
  exact he

/-- The remaining arithmetic step is to expand the signed lcm
sum by gcd and Möbius inversion, then partition each axis dyadically.
No analytic estimates are part of this finite inequality. -/
@[expose]
def RectangleExpansion (z : ℕ) : Prop :=
  ∀ (a b B : ℝ) (N : ℕ),
    ‖sieveBand z a b B N‖ ≤
      ∑ g ∈ Finset.Icc 1 z,
        ∑ r ∈ Finset.Icc 1 z,
          ∑ i ∈ Finset.range z, ∑ k ∈ Finset.range z, ‖modeRectangle z a b B N g r i k‖

/-- Sum the rectangle estimates and move the gcd index before
the two dyadic indices to recover exactly the fixed box of (E9). -/
theorem high_box_of_rectangles {x : ℝ} (hx : 0 < x) (hl : 280 ≤ Real.log x)
    (he : RectangleExpansion (highCutoff (Real.log x))) : HighBoxBound x := by
  intro a b hi H N
  apply (he a b _ N).trans
  simp only [sieveBox, Finset.sum_product]
  refine Finset.sum_le_sum fun g hg ↦ Finset.sum_le_sum fun r hr ↦ ?_
  rw [Finset.sum_comm (s := Finset.Icc 1 (highCutoff (Real.log x)))]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.sum_comm (s := Finset.Icc 1 (highCutoff (Real.log x)))]
  exact
    Finset.sum_le_sum fun k _ ↦
      mode_rectangle_le hx hl hi (Finset.mem_Icc.mp hg).1 (Finset.mem_Icc.mp hr).1 N i k

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
