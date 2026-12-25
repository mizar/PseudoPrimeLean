/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalCentralCost

/-! # The total cost of a finite sieve box -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The two finite arithmetic sums remaining after (E5). Their
summands vanish unless g,r,l are squarefree and pairwise coprime. -/
@[expose]
noncomputable def sieveTripleSum (z : ℕ) (a b c : ℝ) : ℝ :=
  ∑ g ∈ Finset.Icc 1 z, ∑ r ∈ Finset.Icc 1 z, ∑ l ∈ Finset.Icc 1 z, tripleFactor a b c g r l

/-- The finite coefficient hypotheses needed in (E8). The cutoff
is shared between the three sums and independent of the frequency. -/
@[expose]
def SieveTripleBounds (z : ℕ) : Prop :=
  sieveTripleSum z (4 / 3) (3 / 2) (5 / 3) ≤ 32 ∧ sieveTripleSum z (13 / 6) 2 (7 / 3) ≤ 7

/-- Insert the two arithmetic bounds into the sum of the central
rectangle costs. The scalar coefficients round up to 25000 and 1400. -/
theorem central_block_sum {z : ℕ} {x : ℝ} (hx : 0 < x) (h : SieveTripleBounds z) :
    (∑ g ∈ Finset.Icc 1 z, ∑ r ∈ Finset.Icc 1 z, ∑ l ∈ Finset.Icc 1 z, centralBlockCost z x g r l) ≤
      (25000 * (z : ℝ) ^ (7 / 6 : ℝ) * x ^ (1 / 6 : ℝ) +
          1400 * (z : ℝ) ^ (7 / 3 : ℝ) * x ^ (-(1 / 6 : ℝ))) /
        windowSelberg z ^ 2 := by
  have hp (a b : ℝ) :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg z : (0 : ℝ) ≤ z) a) (Real.rpow_pos_of_pos hx b).le
  obtain ⟨h₁, h₂⟩ := h
  unfold sieveTripleSum at h₁ h₂
  simp only [centralBlockCost, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply add_le_add
  · have he := hp (7 / 6) (1 / 6)
    linarith only [he, mul_le_mul_of_nonneg_left h₁ he]
  · have he := hp (7 / 3) (-(1 / 6))
    linarith only [he, mul_le_mul_of_nonneg_left h₂ he]

/-- Replacing the integer cutoff by its exponential upper bound
turns both powers into the same square-root scale with exponential
decay factors w and w², respectively. -/
private theorem high_power_cap {x : ℝ} (hx : 0 < x) :
    let z := highCutoff (Real.log x)
    25000 * (z : ℝ) ^ (7 / 6 : ℝ) * x ^ (1 / 6 : ℝ) +
        1400 * (z : ℝ) ^ (7 / 3 : ℝ) * x ^ (-(1 / 6 : ℝ)) ≤
      (25000 * Real.exp (-(35 / 3)) + 1400 * Real.exp (-(35 / 3)) ^ 2) * Real.sqrt x := by
  intro z
  have he (a b : ℝ) (ha : 0 ≤ a) :
    (z : ℝ) ^ a * x ^ b ≤ Real.exp ((2 / 7 * Real.log x - 10) * a + Real.log x * b) := by
    rw [Real.exp_add, Real.exp_mul (2 / 7 * Real.log x - 10), ← Real.rpow_def_of_pos hx]
    exact
      mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le (Real.exp_pos _).le) ha)
        (Real.rpow_pos_of_pos hx b).le
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx (1 / 2), add_mul, mul_assoc, mul_assoc 1400,
    mul_assoc 25000 (Real.exp _), mul_assoc 1400 (Real.exp _ ^ 2), ← Real.exp_natCast_mul,
    Nat.cast_ofNat, ← Real.exp_add, ← Real.exp_add]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (by norm_num only)
    apply (he _ _ (by norm_num only)).trans
    exact le_of_eq (congrArg Real.exp (by ring))
  · apply mul_le_mul_of_nonneg_left _ (by norm_num only)
    apply (he _ _ (by norm_num only)).trans
    exact le_of_eq (congrArg Real.exp (by ring))

/-- Indices g,r,l,i,k of the two arithmetic divisors, the frequency
gcd, and the two dyadic levels. The frequency cap is not an index. -/
abbrev SieveIndex :=
  ℕ × ℕ × ℕ × ℕ × ℕ

/-- A full box containing all arithmetic triples up to z and all
pairs of dyadic levels below N. Empty blocks may be retained. -/
@[expose]
def sieveBox (z N : ℕ) : Finset SieveIndex :=
  Finset.Icc 1 z ×ˢ Finset.Icc 1 z ×ˢ Finset.Icc 1 z ×ˢ Finset.range N ×ˢ Finset.range N

/-- The common majorant at a single index in the finite box. Its
sum gives the coefficient input of the high-frequency estimate. -/
@[expose]
noncomputable def boxWeight (z : ℕ) (x : ℝ) (j : SieveIndex) : ℝ :=
  centralGcdCost z x j.1 j.2.1 j.2.2.1 j.2.2.2.1 j.2.2.2.2

/-- At the high cutoff, the two finite arithmetic inequalities
imply the full coefficient budget for every box size. -/
theorem sieve_box_budget {x : ℝ} (hx : 0 < x) (hz : 1 ≤ highCutoff (Real.log x))
    (h : SieveTripleBounds (highCutoff (Real.log x))) (N : ℕ) :
    let z := highCutoff (Real.log x)
    (∑ j ∈ sieveBox z N, boxWeight z x j) ≤
      (25000 * Real.exp (-(35 / 3)) + 1400 * Real.exp (-(35 / 3)) ^ 2) * Real.sqrt x /
        windowSelberg z ^ 2 := by
  intro z
  apply
    le_trans _
      ((central_block_sum hx h).trans
        (div_le_div_of_nonneg_right (high_power_cap hx) (sq_nonneg _)))
  simp only [sieveBox, Finset.sum_product, boxWeight]
  exact
    Finset.sum_le_sum fun g hg ↦
      Finset.sum_le_sum fun r hr ↦
        Finset.sum_le_sum fun l hl ↦
          central_rectangle_le hz hx (Finset.mem_Icc.mp hg).1 (Finset.mem_Icc.mp hr).1
            (Finset.mem_Icc.mp hl).1 N N

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
