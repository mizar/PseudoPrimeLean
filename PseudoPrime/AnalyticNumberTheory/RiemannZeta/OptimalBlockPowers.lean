/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSelbergSeries

/-! # Separated powers in the normalized block cost -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Factor the sixth root into powers of the denominator scale,
the phase amplitude, and the gcd. This removes the nested quotient. -/
private theorem ratio_scale_split {V A : ℝ} (hv : 0 < V) (ha : 0 < A) (l : ℕ) :
    ratioScale V A l = V ^ (1 / 3 : ℝ) / (A ^ (1 / 6 : ℝ) * (l : ℝ) ^ (1 / 3 : ℝ)) := by
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  rw [ratioScale, Real.div_rpow (sq_nonneg _) (mul_nonneg ha.le (sq_nonneg _)),
    Real.mul_rpow ha.le (sq_nonneg _), ← Real.rpow_natCast_mul hv.le, ← Real.rpow_natCast_mul hl,
    Nat.cast_ofNat, show (2 : ℝ) * 6⁻¹ = 1 / 3 by norm_num only, one_div (6 : ℝ)]

/-- In the first term the reciprocal scale leaves V^(2/3) and
l^(-5/3). Split before summing over either dyadic index. -/
private theorem ratio_first_power {V A : ℝ} {l : ℕ} (hv : 0 < V) (ha : 0 < A) (hl : 0 < l) :
    V / (l : ℝ) ^ 2 / ratioScale V A l =
      V ^ (2 / 3 : ℝ) * A ^ (1 / 6 : ℝ) * (l : ℝ) ^ (-(5 / 3 : ℝ)) := by
  have hp : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  rw [ratio_scale_split hv ha, div_div_eq_mul_div, show (2 / 3 : ℝ) = 1 - 1 / 3 by norm_num only,
    Real.rpow_sub hv, Real.rpow_one,
    show -(5 / 3 : ℝ) = 1 / 3 - ↑(2 : ℕ) by norm_num only [Nat.cast_ofNat], Real.rpow_sub hp,
    Real.rpow_natCast]
  ring

/-- In the second term the scale leaves V^(4/3) and l^(-7/3),
with the opposite exponent for the phase amplitude. -/
private theorem ratio_second_power {V A : ℝ} {l : ℕ} (hv : 0 < V) (ha : 0 < A) (hl : 0 < l) :
    V / (l : ℝ) ^ 2 * ratioScale V A l =
      V ^ (4 / 3 : ℝ) * A ^ (-(1 / 6 : ℝ)) * (l : ℝ) ^ (-(7 / 3 : ℝ)) := by
  have hp : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  rw [ratio_scale_split hv ha, show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num only, Real.rpow_add hv,
    Real.rpow_one, Real.rpow_neg ha.le, Real.rpow_neg hp.le,
    show (7 / 3 : ℝ) = ↑(2 : ℕ) + 1 / 3 by norm_num only [Nat.cast_ofNat], Real.rpow_add hp,
    Real.rpow_natCast]
  ring

/-- One axis of a dyadic block contributes its Selberg weight
times the corresponding power of Z/2^i. This separates the two
finite series appearing in the global block cost. -/
@[expose]
noncomputable def blockAxis (z d : ℕ) (Z a : ℝ) (i : ℕ) : ℝ :=
  weightScale z d i * (Z / 2 ^ i) ^ a

/-- Separate the two powers of (E7) into products of independent
axes at U=Z/2^i and V=Z/2^k. Both terms use the same gcd. -/
theorem gcd_block_split {Z A : ℝ} {l : ℕ} (hz : 0 < Z) (ha : 0 < A) (hl : 0 < l) (z d i k : ℕ) :
    gcdBlockCost z d i k l (Z / 2 ^ i) (Z / 2 ^ k) A =
      2.1 * 3.61 * A ^ (1 / 6 : ℝ) * (l : ℝ) ^ (-(5 / 3 : ℝ)) *
          (blockAxis z d Z (1 / 2) i * blockAxis z (d * l) Z (2 / 3) k) +
        2.1 * 6.8 * A ^ (-(1 / 6 : ℝ)) * (l : ℝ) ^ (-(7 / 3 : ℝ)) *
          (blockAxis z d Z 1 i * blockAxis z (d * l) Z (4 / 3) k) := by
  have hv : 0 < Z / 2 ^ k := div_pos hz (pow_pos two_pos _)
  unfold gcdBlockCost blockAxis
  rw [Real.sqrt_eq_rpow, Real.rpow_one]
  linear_combination
    2.1 * weightScale z d i * weightScale z (d * l) k * 3.61 * (Z / 2 ^ i) ^ (1 / 2 : ℝ) *
        ratio_first_power hv ha hl +
      2.1 * weightScale z d i * weightScale z (d * l) k * 6.8 * (Z / 2 ^ i) *
        ratio_second_power hv ha hl

/-- Pull the common positive scale out of an entire axis. The
remaining finite sum is precisely the normalizer series in (E5). -/
theorem block_axis_sum {Z : ℝ} (hz : 0 < Z) (a : ℝ) (z d N : ℕ) :
    (∑ i ∈ Finset.range N, blockAxis z d Z a i) =
      sieveBeta d / windowSelberg z * Z ^ a * selbergSeries ((2 : ℝ) ^ (-a)) N := by
  rw [selbergSeries, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [blockAxis, weightScale, Real.div_rpow hz.le (pow_nonneg zero_le_two _), ←
    Real.rpow_natCast_mul zero_le_two, mul_comm (i : ℝ), Real.rpow_mul_natCast zero_le_two,
    Real.rpow_neg zero_le_two]
  ring

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
