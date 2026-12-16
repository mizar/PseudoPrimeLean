/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/


module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortGamma
import all PseudoPrime.PrimeTestBounds.MillerRabin.QuarterStairGamma

/-! # Shared coefficient bounds for signed FixedShort gamma sums -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- At rate index j, the coefficient of the kth drop is geometric in k.
It is independent of the input heights and the grid length. -/
noncomputable def gammaGridCoeff (j k : ℕ) : ℝ :=
  let d := 4 * (j : ℝ) + 1
  let q := Real.exp (-d / 200)
  800 * (1 - q) / d ^ 2 * q ^ k

/-- The finite gamma sum is a dot product with one coefficient per lag.
Interchanging the two finite sums lets every height vector use the same table. -/
theorem grid_gamma_dot (N J : ℕ) (c : ℕ → ℝ) :
    ∑ j ∈ Finset.range J, gridGammaTerm N c j =
      ∑ k ∈ Finset.range N, gridDrop N c k * ∑ j ∈ Finset.range J, gammaGridCoeff j k := by
  simp only [gridGammaTerm, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  have hr : gridGammaRate j = (4 * (j : ℝ) + 1) / 2 := by unfold gridGammaRate; ring
  simp only [hr, gammaGridCoeff, show -((4 * (j : ℝ) + 1) / 2) / 100 =
    -(4 * (j : ℝ) + 1) / 200 by ring, div_pow, div_div_eq_mul_div]
  ring

/-- The bounds enclose the sum of the first J coefficients for each of M
lags. Shorter grids read just the required prefix of both columns. -/
def GammaGridBounds (J M : ℕ) (lo hi : ℕ → ℝ) : Prop :=
  ∀ k < M, (∑ j ∈ Finset.range J, gammaGridCoeff j k) ∈ Set.Icc (lo k) (hi k)

/-- For nonzero energy, an enclosed table and a nonnegative tail bound D
give an upper estimate for the gamma correction. Negative drops use the
lower column because multiplication reverses the inequality. -/
theorem GammaGridBounds.upper {N J M : ℕ} {lo hi c : ℕ → ℝ}
    (hb : GammaGridBounds J M lo hi) (hn : N ≤ M)
    (hc : 0 < ∑ i ∈ Finset.range N, c i ^ 2)
    {D : ℝ} (hJ : 1 ≤ J) (hD : 0 ≤ D) (hd : GridDropBound N c J D) :
    compactEvenGamma (gridCorrelation N (1 / 100) c) ≤
      -5.372169884 + (∑ k ∈ Finset.range N, gridDrop N c k *
        (if 0 < gridDrop N c k then hi k else lo k)) + 200 * D / (4 * (J : ℝ) - 3) := by
  refine (grid_gamma_truncate hc hJ hD hd).trans ?_
  rw [grid_gamma_dot]
  refine add_le_add_left (add_le_add quarter_gamma_baseline (Finset.sum_le_sum ?_)) _
  intro k hk
  have h := hb k ((Finset.mem_range.mp hk).trans_le hn)
  split
  · next hp => exact mul_le_mul_of_nonneg_left h.2 hp.le
  · next hp => exact mul_le_mul_of_nonpos_left h.1 (le_of_not_gt hp)

/-- At J = 1200 a uniform drop bound D gives the explicit remainder
200 D / 4797. A checked dot product thus discharges a signed mass margin. -/
theorem GammaGridBounds.margin {N M : ℕ} {lo hi c : ℕ → ℝ}
    (hb : GammaGridBounds 1200 M lo hi) (hn : N ≤ M)
    (hc : 0 < ∑ i ∈ Finset.range N, c i ^ 2)
    {D U A : ℝ} (hD : 0 ≤ D) (hd : ∀ k < N, gridDrop N c k ≤ D)
    (ha : 2 * U + 3 * (-5.372169884 + (∑ k ∈ Finset.range N, gridDrop N c k *
        (if 0 < gridDrop N c k then hi k else lo k)) + 200 * D / 4797) < A) :
    2 * U + 3 * compactEvenGamma (gridCorrelation N (1 / 100) c) < A := by
  have h := hb.upper hn hc (by decide) hD (gridDropBound_of_le hD hd 1200)
  rw [show 4 * ((1200 : ℕ) : ℝ) - 3 = 4797 by norm_num only [Nat.cast_ofNat]] at h
  exact lt_of_le_of_lt (add_le_add_right (mul_le_mul_of_nonneg_left h (by norm_num only)) _) ha

end PseudoPrime.PrimeTestBounds.MillerRabin
