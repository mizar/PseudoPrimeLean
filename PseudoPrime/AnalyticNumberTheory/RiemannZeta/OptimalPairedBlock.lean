/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalPrimitiveBlock
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalBandCost

/-! # Paired frequencies and the three band multipliers -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The negative frequency is the complex conjugate of the
positive one. Both endpoints and both shifts are real. -/
theorem remainder_mode_conj (a b B : ℝ) (q : ℕ) (n : ℤ) :
    remainderMode a b B q (-n) = starRingEnd ℂ (remainderMode a b B q n) := by
  have he (y : ℝ) : cubicMode y (-n) = starRingEnd ℂ (cubicMode y n) := by
    simp only [cubicMode, sievePhase, map_div₀, map_mul, map_neg, map_pow, map_one, map_ofNat,
      map_intCast, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I, Int.cast_neg, mul_neg,
      neg_mul]
    ring
  simp only [remainderMode, shiftMode, he, map_div₀, map_sub, map_add, map_pow, map_mul, map_ofNat,
    Complex.conj_ofReal]

/-- After summing with real coefficients, pairing both signs costs
at most twice the norm of the positive frequency block. -/
theorem mode_pair_le {ι : Type*} (s : Finset ι) (w : ι → ℂ) (hw : ∀ i, starRingEnd ℂ (w i) = w i)
    (q : ι → ℕ) (n : ι → ℤ) (a b B : ℝ) :
    ‖∑ i ∈ s, w i * (remainderMode a b B (q i) (n i) + remainderMode a b B (q i) (-n i))‖ ≤
      2 * ‖∑ i ∈ s, w i * remainderMode a b B (q i) (n i)‖ := by
  simp only [mul_add, Finset.sum_add_distrib, remainder_mode_conj]
  apply (norm_add_le _ _).trans
  rw [two_mul]
  apply add_le_add le_rfl
  conv_rhs => rw [← Complex.norm_conj, map_sum]
  simp only [map_mul, hw, le_refl]

/-- The exact minimum of the three costs, including both signs,
is the band cost used in (E9) at modulus cap TUV. -/
theorem primitive_scale_min {T U V D H B C : ℝ} (ht : 0 < T) (hd : 0 < D) (hh : 0 < H)
    (hc : 0 ≤ C) :
    2 *
        min (C * primitiveScale 0 T U V D * H)
          (min (2 * (C * primitiveScale 1 T U V D)) (8 * (C * primitiveScale 3 T U V D) / B ^ 2)) =
      C * (4 / Real.pi * bandCost (4 * H / B) (D * (2 * Real.pi * H / (T * U * V)))) := by
  have hp : 0 ≤ 4 / Real.pi := div_nonneg (by norm_num only) Real.pi_pos.le
  rw [bandCost, mul_min_of_nonneg _ _ hp, mul_min_of_nonneg _ _ hp, mul_min_of_nonneg _ _ hc,
    mul_min_of_nonneg _ _ hc, mul_min_of_nonneg _ _ zero_le_two, mul_min_of_nonneg _ _ zero_le_two]
  congr 1
  · simp only [primitiveScale, primitiveCap, primitiveAxis, ite_true, pow_zero, div_eq_mul_inv,
      mul_inv]
    linear_combination -8 * C * D * T⁻¹ * U⁻¹ * V⁻¹ * H * (mul_inv_cancel₀ Real.pi_pos.ne')
  congr 1
  · simp only [primitiveScale, primitiveCap, primitiveAxis, ite_eq_right one_ne_zero, pow_one,
      Nat.sub_self, pow_zero, div_self ht.ne', div_eq_mul_inv, mul_inv]
    linear_combination 4 * C * Real.pi⁻¹ * (mul_inv_cancel₀ hd.ne')
  simp only [primitiveScale, primitiveCap, primitiveAxis, ite_eq_right (by decide : (3 : ℕ) ≠ 0),
    show (3 : ℕ) - 1 = 2 by decide, pow_succ T 2, mul_div_cancel_right₀ _ ht.ne', div_eq_mul_inv,
    mul_inv, inv_inv]
  linear_combination
    16 * C * T ^ 2 * U ^ 2 * V ^ 2 * Real.pi⁻¹ ^ 3 * D⁻¹ ^ 2 * B⁻¹ ^ 2 *
      ((mul_inv_cancel₀ hd.ne') - (H * H⁻¹ + 1) * (mul_inv_cancel₀ hh.ne'))

/-- The primitive scales preserve inequalities for every positive
choice of the four dyadic parameters. -/
theorem primitive_scale_nonneg (r : ℕ) {T U V D : ℝ} (ht : 0 < T) (hu : 0 < U) (hv : 0 < V)
    (hd : 0 < D) : 0 ≤ primitiveScale r T U V D := by
  have he : 0 < primitiveAxis r T := div_pos (pow_pos ht _) ht
  exact
    (mul_pos hd
        (mul_pos (mul_pos he (primitive_cap_pos r hu))
          (mul_pos (primitive_cap_pos r hv)
            (pow_pos (one_div_pos.mpr (mul_pos Real.pi_pos hd)) _)))).le

/-- Combine the three bounds for one rectangle. Only the summed
gcd cost must be uniform in the height, before choosing the least cost. -/
theorem paired_block_le {t : Finset (ℕ × ℕ)} {D V U a b B C : ℝ} {z d i k T : ℕ} (hz : 1 ≤ z)
    (hd : 0 < d) (hD : 0 < D) (hv : 0 < V) (hp : ∀ p ∈ t, p.1 ∈ sieveDyadic D ∧ p.2 ∈ sieveDyadic V)
    (hu : 0 < U) (ht : 0 < T) (hb : 0 < B) (hh : 0 < b - a + 2 * B) (hc : 0 ≤ C)
    (hi : (z : ℝ) ≤ (d : ℝ) * U * 2 ^ i) (hk : (z : ℝ) ≤ (d : ℝ) * V * 2 ^ k)
    (ha : ∀ y ∈ Set.Icc (a - 2 * B) (b + 2 * B), U ^ 3 ≤ y / T)
    (he :
      ∀ y ∈ Set.Icc (a - 2 * B) (b + 2 * B),
        (∑ l ∈ Finset.Ioc 0 ⌊V⌋₊, gcdBlockCost z d i k l U V (y / T)) ≤ C) :
    ‖∑ v ∈ sieveDyadic U ×ˢ t,
          modeWeight z d v *
            (remainderMode a b B (T * v.1 * v.2.2) v.2.1 +
              remainderMode a b B (T * v.1 * v.2.2) (-v.2.1 : ℤ))‖ ≤
      C *
        (4 / Real.pi *
          bandCost (4 * (b - a + 2 * B) / B)
            (D * (2 * Real.pi * (b - a + 2 * B) / (T * U * V)))) := by
  have ht' : (0 : ℝ) < T := Nat.cast_pos.mpr ht
  rw [← primitive_scale_min ht' hD hh hc]
  apply
    (mode_pair_le _ (modeWeight z d)
        (fun v ↦ by simp only [modeWeight, map_mul, Complex.conj_ofReal]) (fun v ↦ T * v.1 * v.2.2)
        (fun v ↦ v.2.1) a b B).trans
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  have hpos {u : ℝ} {m : ℕ} (h : 0 < u) (hm : m ∈ sieveDyadic u) : 0 < m :=
    Nat.cast_pos.mp ((half_pos h).trans ((sieve_dyadic_mem h).mp hm).1)
  refine
    mode_block_min (modeWeight z d) (fun v ↦ T * v.1 * v.2.2) (fun v ↦ v.2.1) ?_ ?_
      (by linarith only [hh]) hb (fun r ↦ C * primitiveScale r T U V D) ?_
  · intro v h
    obtain ⟨hm, hn⟩ := Finset.mem_product.mp h
    exact Nat.mul_pos (Nat.mul_pos ht (hpos hu hm)) (hpos hv (hp _ hn).2)
  · intro v h
    exact Int.natCast_ne_zero.mpr (hpos hD (hp _ (Finset.mem_product.mp h).2).1).ne'
  · intro r _ y hy
    exact
      (primitive_block_le hz hd hD hv hp hu ht (ha y hy) hi hk r).trans
        (mul_le_mul_of_nonneg_right (he y hy) (primitive_scale_nonneg r ht' hu hv hD))

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
