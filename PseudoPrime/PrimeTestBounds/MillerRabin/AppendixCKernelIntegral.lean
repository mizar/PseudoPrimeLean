/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.AppendixCPairKernel
import PseudoPrime.Analysis.BernsteinIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Integrals of the Appendix C single-pair kernel -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The Appendix C exponential polynomial on the nonnegative half-line.
Index `i` contributes the power `i + 1` divided by its factorial.
Values on the negative half-line are not used in the kernel integrals. -/
@[expose]
noncomputable def pairKernel (v : ℝ) : ℝ :=
  Real.exp (-(7 / 4 : ℝ) * v) *
    ∑ i ∈ Finset.range 9, (pairKernelCoeff i : ℝ) / ((i + 1).factorial : ℝ) * v ^ (i + 1)

private theorem exp_moment_integral {r : ℝ} (hr : 0 < r) (k : ℕ) :
    (∫ v in Set.Ioi (0 : ℝ), v ^ k * Real.exp (-r * v)) = (k.factorial : ℝ) / r ^ (k + 1) := by
  have hk : 0 < (k : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi hk hr
  rw [Real.Gamma_nat_eq_factorial] at h
  simp only [add_sub_cancel_right, Real.rpow_natCast, ← neg_mul] at h
  simpa only [← Nat.cast_succ, Real.rpow_natCast, div_pow, one_pow, div_mul_eq_mul_div,
    one_mul] using h

private noncomputable def pairMassCoeff (i j : ℕ) : ℝ :=
  ((pairKernelCoeff i : ℝ) / ((i + 1).factorial : ℝ)) *
    ((pairKernelCoeff j : ℝ) / ((j + 1).factorial : ℝ))

private theorem pair_kernel_sq (v : ℝ) :
    pairKernel v ^ 2 =
      ∑ i ∈ Finset.range 9,
        ∑ j ∈ Finset.range 9,
          pairMassCoeff i j * (v ^ (i + j + 2) * Real.exp (-(7 / 2 : ℝ) * v)) := by
  rw [pairKernel, mul_pow, pow_two (∑ i ∈ Finset.range 9, _), Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pow_two, ← Real.exp_add, show -(7 / 4 : ℝ) * v + -(7 / 4 : ℝ) * v = -(7 / 2 : ℝ) * v by ring,
    show i + j + 2 = (i + 1) + (j + 1) by ring, pow_add]
  unfold pairMassCoeff
  ring

/-- Real factorial denominators in the pair integrals never vanish,
including at index zero, because natural factorials are positive. -/
private theorem pair_factorial_ne (k : ℕ) : (k.factorial : ℝ) ≠ 0 := by
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)

private theorem pair_mass_term (i j : ℕ) :
    pairMassCoeff i j * ((i + j + 2).factorial / (7 / 2 : ℝ) ^ (i + j + 3)) =
      (pairKernelCoeff i : ℝ) * (pairKernelCoeff j : ℝ) * ((i + j + 2).choose (i + 1) : ℝ) /
        (7 / 2 : ℝ) ^ (i + j + 3) := by
  have hindex : i + j + 2 = (i + 1) + (j + 1) := by ring
  have hle : i + 1 ≤ i + j + 2 := hindex ▸ Nat.le_add_right (i + 1) (j + 1)
  have h := congrArg (fun m : ℕ ↦ (m : ℝ)) (Nat.choose_mul_factorial_mul_factorial hle)
  rw [show i + j + 2 - (i + 1) = j + 1 by rw [hindex, Nat.add_sub_cancel_left]] at h
  simp only [Nat.cast_mul] at h
  have hratio :
    ((i + j + 2).factorial : ℝ) / (((i + 1).factorial : ℝ) * ((j + 1).factorial : ℝ)) =
      ((i + j + 2).choose (i + 1) : ℝ) := by
    apply (div_eq_iff (mul_ne_zero (pair_factorial_ne _) (pair_factorial_ne _))).mpr
    rw [← mul_assoc, h]
  unfold pairMassCoeff
  rw [div_mul_div_comm, div_mul_div_comm, ← div_div, mul_div_assoc, hratio]

/-- The squared kernel is integrable on the positive half-line. Each of
the finitely many products is an exponential moment at rate `7/2`. -/
theorem pair_kernel_sq_integrable :
    MeasureTheory.IntegrableOn (fun v ↦ pairKernel v ^ 2) (Set.Ioi (0 : ℝ)) := by
  simp only [pair_kernel_sq, MeasureTheory.IntegrableOn]
  refine
    MeasureTheory.integrable_finsetSum _ fun i _ ↦ MeasureTheory.integrable_finsetSum _ fun j _ ↦ ?_
  exact (Analysis.exponential_moment_integrable (by norm_num only) (i + j + 2)).const_mul _

/-- The positive-half-line square integral is the certified rational
mass `N₁`. Gamma moments and the factorial formula for binomial
coefficients give its closed form. -/
theorem pair_kernel_sq_integral :
    (∫ v in Set.Ioi (0 : ℝ), pairKernel v ^ 2) = (pairKernelMass : ℝ) := by
  have hi (i j : ℕ) :
    MeasureTheory.IntegrableOn
      (fun v : ℝ ↦ pairMassCoeff i j * (v ^ (i + j + 2) * Real.exp (-(7 / 2 : ℝ) * v)))
      (Set.Ioi 0) :=
    (Analysis.exponential_moment_integrable (by norm_num only) (i + j + 2)).const_mul _
  simp only [pair_kernel_sq, pairKernelMass, Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_ofNat, Rat.cast_natCast]
  rw [MeasureTheory.integral_finsetSum _
      (fun i _ ↦ MeasureTheory.integrable_finsetSum _ (fun j _ ↦ hi i j))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum _ (fun j _ ↦ hi i j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [MeasureTheory.integral_const_mul, exp_moment_integral (by norm_num only)]
  exact pair_mass_term i j

private theorem unit_beta_moment (m n : ℕ) :
    (∫ x : ℝ in 0..1, x ^ m * (1 - x) ^ n) =
      (m.factorial : ℝ) * n.factorial / ((m + n + 1).factorial : ℝ) := by
  have hchoose := Analysis.bernstein_basis_integral (m + n) m (Nat.le_add_right _ _)
  simp only [Nat.add_sub_cancel_left, mul_assoc, intervalIntegral.integral_const_mul] at hchoose
  have hfact :=
    congrArg (fun k : ℕ ↦ (k : ℝ)) (Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right m n))
  simp only [Nat.cast_mul, Nat.add_sub_cancel_left] at hfact
  apply (eq_div_iff (pair_factorial_ne _)).mpr
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, ← hfact]
  calc
    _ =
        ((m + n).choose m * (∫ x : ℝ in 0..1, x ^ m * (1 - x) ^ n)) * (((m + n : ℕ) : ℝ) + 1) *
          ((m.factorial : ℝ) * n.factorial) :=
      by ring
    _ = _ := by
      rw [hchoose, one_div_mul_cancel (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos).ne',
        one_mul]

private theorem beta_moment (v : ℝ) (m n : ℕ) :
    (∫ x : ℝ in 0..v, x ^ m * (v - x) ^ n) =
      (m.factorial : ℝ) * n.factorial / ((m + n + 1).factorial : ℝ) * v ^ (m + n + 1) := by
  let g (x : ℝ) := x ^ m * (v - x) ^ n
  have hscale := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) g v
  simp only [smul_eq_mul, mul_zero, mul_one] at hscale
  change (∫ x : ℝ in 0..v, g x) = _
  rw [← hscale]
  have hg (x : ℝ) : g (v * x) = v ^ (m + n) * (x ^ m * (1 - x) ^ n) := by
    simp only [g, ← mul_one_sub, mul_pow, pow_add]
    ring
  simp only [hg, intervalIntegral.integral_const_mul, unit_beta_moment, pow_succ]
  ring

private theorem pair_convolution_term (i j : ℕ) (v : ℝ) :
    (∫ x : ℝ in 0..v,
        pairMassCoeff i j * Real.exp (-(7 / 4 : ℝ) * v) * (x ^ (i + 1) * (v - x) ^ (j + 1))) =
      (pairKernelCoeff i : ℝ) * (pairKernelCoeff j : ℝ) *
        (Real.exp (-(7 / 4 : ℝ) * v) * (v ^ (i + j + 3) / ((i + j + 3).factorial : ℝ))) := by
  rw [intervalIntegral.integral_const_mul, beta_moment,
    show i + 1 + (j + 1) + 1 = i + j + 3 by ring]
  have hi : ((i + 1).factorial : ℝ) ≠ 0 := pair_factorial_ne _
  have hj : ((j + 1).factorial : ℝ) ≠ 0 := pair_factorial_ne _
  unfold pairMassCoeff
  calc
    _ =
        (((pairKernelCoeff i : ℝ) / ((i + 1).factorial : ℝ)) * ((i + 1).factorial : ℝ)) *
          (((pairKernelCoeff j : ℝ) / ((j + 1).factorial : ℝ)) * ((j + 1).factorial : ℝ)) *
          (Real.exp (-(7 / 4 : ℝ) * v) * (v ^ (i + j + 3) / ((i + j + 3).factorial : ℝ))) :=
      by ring
    _ = _ := by rw [div_mul_cancel₀ _ hi, div_mul_cancel₀ _ hj]

private theorem pair_kernel_product (v x : ℝ) :
    pairKernel x * pairKernel (v - x) =
      ∑ i ∈ Finset.range 9,
        ∑ j ∈ Finset.range 9,
          pairMassCoeff i j * Real.exp (-(7 / 4 : ℝ) * v) * (x ^ (i + 1) * (v - x) ^ (j + 1)) := by
  simp only [pairKernel, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [mul_mul_mul_comm, ← Real.exp_add,
    show -(7 / 4 : ℝ) * x + -(7 / 4 : ℝ) * (v - x) = -(7 / 4 : ℝ) * v by ring]
  unfold pairMassCoeff
  ring

private theorem pair_gen_convolution (v : ℝ) :
    (∫ x : ℝ in 0..v, pairKernel x * pairKernel (v - x)) =
      ∑ i ∈ Finset.range 9,
        ∑ j ∈ Finset.range 9,
          (pairKernelCoeff i : ℝ) * (pairKernelCoeff j : ℝ) *
            (Real.exp (-(7 / 4 : ℝ) * v) * (v ^ (i + j + 3) / ((i + j + 3).factorial : ℝ))) := by
  have hi (i j : ℕ) :
    IntervalIntegrable
      (fun x : ℝ ↦
        pairMassCoeff i j * Real.exp (-(7 / 4 : ℝ) * v) * (x ^ (i + 1) * (v - x) ^ (j + 1)))
      MeasureTheory.volume 0 v :=
    (continuous_const.mul
          ((continuous_id.pow _).mul
            ((continuous_const.sub continuous_id).pow _))).intervalIntegrable
      _ _
  simp only [pair_kernel_product]
  have hinner (i : ℕ) :
    IntervalIntegrable
      (fun x : ℝ ↦
        ∑ j ∈ Finset.range 9,
          pairMassCoeff i j * Real.exp (-(7 / 4 : ℝ) * v) * (x ^ (i + 1) * (v - x) ^ (j + 1)))
      MeasureTheory.volume 0 v := by
    let q (j : ℕ) (x : ℝ) :=
      pairMassCoeff i j * Real.exp (-(7 / 4 : ℝ) * v) * (x ^ (i + 1) * (v - x) ^ (j + 1))
    have hq : (fun x ↦ ∑ j ∈ Finset.range 9, q j x) = ∑ j ∈ Finset.range 9, q j := by
      funext x
      rw [Finset.sum_apply]
    change IntervalIntegrable (fun x ↦ ∑ j ∈ Finset.range 9, q j x) _ _ _
    rw [hq]
    exact IntervalIntegrable.sum _ (fun j _ ↦ hi i j)
  rw [intervalIntegral.integral_finsetSum (fun i _ ↦ hinner i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum (fun j _ ↦ hi i j)]
  exact Finset.sum_congr rfl fun j _ ↦ pair_convolution_term i j v

private theorem pair_coeff_zero {i : ℕ} (hi : 9 ≤ i) : pairKernelCoeff i = 0 := by
  rw [pairKernelCoeff, Array.getElem?_eq_none]
  · simp only [Option.getD_none, Int.cast_zero, zero_div]
  · exact hi

private theorem pair_conv_group (g : ℕ → ℝ) :
    (∑ i ∈ Finset.range 9,
        ∑ j ∈ Finset.range 9, (pairKernelCoeff i : ℝ) * (pairKernelCoeff j : ℝ) * g (i + j)) =
      ∑ k ∈ Finset.range 17, (pairKernelConv k : ℝ) * g k := by
  let s := (Finset.range 9).product (Finset.range 9)
  let idx (p : ℕ × ℕ) := p.1 + p.2
  let f (p : ℕ × ℕ) := (pairKernelCoeff p.1 : ℝ) * (pairKernelCoeff p.2 : ℝ) * g (idx p)
  have hmaps (p : ℕ × ℕ) (hp : p ∈ s) : idx p ∈ Finset.range 17 := by
    have ⟨hi, hj⟩ := Finset.mem_product.mp hp
    exact
      Finset.mem_range.mpr
        (Nat.lt_succ_of_le
          (Nat.add_le_add (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
            (Nat.le_of_lt_succ (Finset.mem_range.mp hj))))
  change (∑ i ∈ Finset.range 9, ∑ j ∈ Finset.range 9, f (i, j)) = _
  rw [← Finset.sum_product]
  change (∑ p ∈ s, f p) = _
  rw [← Finset.sum_fiberwise_of_maps_to hmaps f]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsub : s.filter (fun p ↦ idx p = k) ⊆ Finset.antidiagonal k := fun p hp ↦
    Finset.mem_antidiagonal.mpr (Finset.mem_filter.mp hp).2
  rw [Finset.sum_subset hsub]
  · calc
      _ =
          ∑ p ∈ Finset.antidiagonal k,
            (pairKernelCoeff p.1 : ℝ) * (pairKernelCoeff p.2 : ℝ) * g k :=
        by
        exact Finset.sum_congr rfl (fun p hp ↦ by simp only [f, idx, Finset.mem_antidiagonal.mp hp])
      _ = _ := by
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, pairKernelConv, Rat.cast_sum,
          Finset.sum_mul]
        simp only [Rat.cast_mul]
  · intro p hp hn
    by_cases hi : p.1 < 9
    · have hj : 9 ≤ p.2 :=
        Nat.le_of_not_gt fun hj ↦
          hn
            (Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr hj⟩,
                Finset.mem_antidiagonal.mp hp⟩)
      simp only [f, pair_coeff_zero hj, Rat.cast_zero, mul_zero, zero_mul]
    · simp only [f, pair_coeff_zero (Nat.le_of_not_gt hi), Rat.cast_zero, zero_mul]

/-- On the nonnegative half-line the paper's convolution is the
certified exponential-polynomial density. Integrating each coefficient
pair gives a beta moment, and grouping equal degrees gives the density. -/
theorem pair_kernel_convolution (v : ℝ) :
    (∫ x : ℝ in 0..v, pairKernel x * pairKernel (v - x)) = pairKernelDensity v := by
  rw [pair_gen_convolution,
    pair_conv_group (fun k ↦ Real.exp (-(7 / 4 : ℝ) * v) * (v ^ (k + 3) / ((k + 3).factorial : ℝ))),
    pairKernelDensity, Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range
      (fun k ↦
        Real.exp (-(7 / 4 : ℝ) * v) * v ^ 3 *
          ((pairKernelConv k : ℝ) * v ^ k / ((k + 3).factorial : ℝ)))
      17]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [pow_add]
  ring

/-- The integral defining the single-pair convolution is nonnegative
through the Appendix C cutoff. -/
theorem pair_kernel_convolution_nonneg {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) (219 / 200)) :
    0 ≤ ∫ x : ℝ in 0..v, pairKernel x * pairKernel (v - x) := by
  rw [pair_kernel_convolution]
  exact pair_kernel_density_nonneg hv

private theorem exp_tail_poly_sum {r : ℝ} (hr : r ≠ 0) (t : ℝ) (k : ℕ) :
    Analysis.logPowerTailPoly r k t =
      (k.factorial : ℝ) / r ^ (k + 1) *
        ∑ j ∈ Finset.range (k + 1), (r * t) ^ j / (j.factorial : ℝ) := by
  induction k with
  | zero =>
    simp only [Analysis.logPowerTailPoly, Nat.zero_add, Nat.factorial_zero, Nat.cast_one, pow_one,
      Finset.sum_range_one, pow_zero, div_one, mul_one]
  | succ k
    ih =>
    rw [Analysis.logPowerTailPoly, ih,
      Finset.sum_range_succ (fun j ↦ (r * t) ^ j / (j.factorial : ℝ)) (k + 1), mul_add]
    have hcoef :
      ((k + 1 : ℕ) : ℝ) / r * ((k.factorial : ℝ) / r ^ (k + 1)) =
        ((k + 1).factorial : ℝ) / r ^ (k + 1 + 1) := by
      rw [div_mul_div_comm, Nat.factorial_succ, Nat.cast_mul, pow_succ r (k + 1),
        mul_comm r (r ^ (k + 1))]
    have hk : ((k + 1).factorial : ℝ) ≠ 0 := pair_factorial_ne _
    have hlast :
      ((k + 1).factorial : ℝ) / r ^ (k + 1 + 1) * ((r * t) ^ (k + 1) / ((k + 1).factorial : ℝ)) =
        t ^ (k + 1) / r := by
      rw [div_mul_div_comm, mul_pow, pow_succ r (k + 1)]
      rw [mul_left_comm _ (r ^ (k + 1)), mul_assoc (r ^ (k + 1)),
        mul_div_mul_left _ _ (pow_ne_zero _ hr)]
      rw [mul_comm r, mul_div_mul_left _ _ hk]
    rw [← mul_assoc, hcoef, hlast, add_comm]

private theorem pair_weighted_density (v : ℝ) :
    Real.exp (-(1 / 2 : ℝ) * v) * pairKernelDensity v =
      ∑ k ∈ Finset.range 17,
        ((pairKernelConv k : ℝ) / ((k + 3).factorial : ℝ)) *
          (v ^ (k + 3) * Real.exp (-(9 / 4 : ℝ) * v)) := by
  rw [pairKernelDensity, ← mul_assoc (Real.exp (-(1 / 2 : ℝ) * v)), ←
    mul_assoc (Real.exp (-(1 / 2 : ℝ) * v)), ← Real.exp_add,
    show -(1 / 2 : ℝ) * v + -(7 / 4 : ℝ) * v = -(9 / 4 : ℝ) * v by ring, Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range
      (fun k ↦
        Real.exp (-(9 / 4 : ℝ) * v) * v ^ 3 *
          ((pairKernelConv k : ℝ) * v ^ k / ((k + 3).factorial : ℝ)))
      17]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [pow_add]
  ring

/-- The convolution remains integrable on the positive half-line after
multiplication by the extra exponential factor in the signed moment. -/
theorem pair_weighted_density_integrable :
    MeasureTheory.IntegrableOn (fun v ↦ Real.exp (-(1 / 2 : ℝ) * v) * pairKernelDensity v)
      (Set.Ioi 0) := by
  simp only [pair_weighted_density, MeasureTheory.IntegrableOn]
  exact
    MeasureTheory.integrable_finsetSum _
      (fun k _ ↦ (Analysis.exponential_moment_integrable (by norm_num only) (k + 3)).const_mul _)

private theorem pair_weighted_integral {t : ℝ} (ht : 0 ≤ t) :
    (∫ v in Set.Ioi t, Real.exp (-(1 / 2 : ℝ) * v) * pairKernelDensity v) =
      ∑ k ∈ Finset.range 17,
        ((pairKernelConv k : ℝ) / ((k + 3).factorial : ℝ)) *
          ∫ v in Set.Ioi t, v ^ (k + 3) * Real.exp (-(9 / 4 : ℝ) * v) := by
  have hi (k : ℕ) :
    MeasureTheory.IntegrableOn
      (fun v : ℝ ↦
        ((pairKernelConv k : ℝ) / ((k + 3).factorial : ℝ)) *
          (v ^ (k + 3) * Real.exp (-(9 / 4 : ℝ) * v)))
      (Set.Ioi t) :=
    ((Analysis.exponential_moment_integrable (by norm_num only) (k + 3)).mono_set
          (Set.Ioi_subset_Ioi ht)).const_mul
      _
  simp only [pair_weighted_density, MeasureTheory.integral_finsetSum _ (fun k _ ↦ hi k),
    MeasureTheory.integral_const_mul]

private theorem pair_weighted_full :
    (∫ v in Set.Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * v) * pairKernelDensity v) =
      (pairKernelFull : ℝ) := by
  rw [pair_weighted_integral (le_refl 0)]
  simp only [pairKernelFull, Rat.cast_sum, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [exp_moment_integral (by norm_num only), ← mul_div_assoc,
    div_mul_cancel₀ _ (pair_factorial_ne _)]

private theorem pair_weighted_tail :
    (∫ v in Set.Ioi (219 / 200 : ℝ), Real.exp (-(1 / 2 : ℝ) * v) * pairKernelDensity v) =
      (pairKernelPartial : ℝ) / Real.exp (1971 / 800) := by
  rw [pair_weighted_integral (by norm_num only)]
  simp only [pairKernelPartial, Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_ofNat, Rat.cast_natCast, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Analysis.exponential_moment_tail (by norm_num only) (by norm_num only),
    exp_tail_poly_sum (by norm_num only),
    show (9 / 4 : ℝ) * (219 / 200) = 1971 / 800 by norm_num only,
    show -(9 / 4 : ℝ) * (219 / 200) = -(1971 / 800) by norm_num only, Real.exp_neg]
  calc
    _ =
        ((pairKernelConv k : ℝ) / ((k + 3).factorial : ℝ) * ((k + 3).factorial : ℝ)) *
          ((∑ j ∈ Finset.range (k + 4), (1971 / 800 : ℝ) ^ j / (j.factorial : ℝ)) /
            ((9 / 4 : ℝ) ^ (k + 4) * Real.exp (1971 / 800))) :=
      by
      rw [← div_div]
      ring
    _ = _ := by
      rw [div_mul_cancel₀ _ (pair_factorial_ne _), ← div_div]
      ring

/-- The certified product `N₁ C₁` equals the signed exponential moment of
the convolution at the Appendix C cutoff. Twice the tail minus the full
moment accounts for the sign change at `219/200`. -/
theorem pair_kernel_signed_moment :
    (pairKernelMass : ℝ) * pairKernelConstant =
      Real.exp (219 / 400) *
        (2 * (∫ v in Set.Ioi (219 / 200 : ℝ), Real.exp (-(1 / 2 : ℝ) * v) * pairKernelDensity v) -
          ∫ v in Set.Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * v) * pairKernelDensity v) := by
  have hmass : (1 : ℝ) < (pairKernelMass : ℝ) := by
    simpa only [Rat.cast_one] using (Rat.cast_lt (K := ℝ)).mpr pair_kernel_mass_gt_one
  rw [pair_weighted_tail, pair_weighted_full, pairKernelConstant, mul_comm,
    div_mul_cancel₀ _ (zero_lt_one.trans hmass).ne']

/-- The one-sided single-pair kernel on the real line, with value zero
at and below the origin. Both branches agree at zero. -/
@[expose]
noncomputable def pairKernelOneSided : ℝ → ℝ :=
  (Set.Ioi 0).indicator pairKernel

private theorem pair_kernel_zero : pairKernel 0 = 0 := by
  simp only [pairKernel, zero_pow (Nat.succ_ne_zero _), mul_zero, Finset.sum_const_zero]

/-- On the real line the squared one-sided kernel has the same certified
mass as the positive-half-line formula. -/
theorem pair_kernel_one_sided_sq : (∫ v : ℝ, pairKernelOneSided v ^ 2) = (pairKernelMass : ℝ) := by
  rw [← pair_kernel_sq_integral, ← MeasureTheory.integral_indicator measurableSet_Ioi]
  apply MeasureTheory.integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  by_cases hx : x ∈ Set.Ioi (0 : ℝ)
  · simp only [pairKernelOneSided, Set.indicator_of_mem hx]
  · simp only [pairKernelOneSided, Set.indicator_of_notMem hx, zero_pow (by decide : 2 ≠ 0)]

/-- For every nonnegative argument, convolution on the real line of the
two zero-extended kernels agrees with the certified density. -/
theorem pair_kernel_one_sided_conv {v : ℝ} (hv : 0 ≤ v) :
    (∫ x : ℝ, pairKernelOneSided x * pairKernelOneSided (v - x)) = pairKernelDensity v := by
  rw [← pair_kernel_convolution, intervalIntegral.integral_of_le hv, ←
    MeasureTheory.integral_indicator measurableSet_Ioc]
  apply MeasureTheory.integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  by_cases hx : x ∈ Set.Ioc (0 : ℝ) v
  · have hx₀ : x ∈ Set.Ioi (0 : ℝ) := hx.1
    by_cases hxv : x < v
    · have h : v - x ∈ Set.Ioi (0 : ℝ) := sub_pos.mpr hxv
      simp only [pairKernelOneSided, Set.indicator_of_mem hx, Set.indicator_of_mem hx₀,
        Set.indicator_of_mem h]
    · have he : x = v := le_antisymm hx.2 (le_of_not_gt hxv)
      rw [Set.indicator_of_mem hx]
      simp only [he, sub_self, pairKernelOneSided, pair_kernel_zero,
        Set.indicator_of_notMem (show (0 : ℝ) ∉ Set.Ioi 0 from lt_irrefl 0), mul_zero]
  · rw [Set.indicator_of_notMem hx]
    by_cases hx₀ : x ∈ Set.Ioi (0 : ℝ)
    · have h : v - x ∉ Set.Ioi (0 : ℝ) := fun h ↦ hx ⟨hx₀, (sub_pos.mp h).le⟩
      simp only [pairKernelOneSided, Set.indicator_of_notMem h, mul_zero]
    · simp only [pairKernelOneSided, Set.indicator_of_notMem hx₀, zero_mul]

private noncomputable def normalizedExpMoment (k : ℕ) (v : ℝ) : ℝ :=
  v ^ k * Real.exp (-(7 / 4 : ℝ) * v) / (k.factorial : ℝ)

private theorem normalized_exp_moment_deriv (k : ℕ) (v : ℝ) :
    HasDerivAt (normalizedExpMoment (k + 1))
      (normalizedExpMoment k v - (7 / 4 : ℝ) * normalizedExpMoment (k + 1) v) v := by
  have he := (((hasDerivAt_id v).const_mul (-(7 / 4 : ℝ))).exp)
  have h := ((hasDerivAt_pow (k + 1) v).mul he).div_const (((k + 1).factorial : ℝ))
  have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  convert h using 1
  · rfl
  · simp only [normalizedExpMoment, id_eq, mul_one, Nat.add_sub_cancel]
    rw [add_div, Nat.factorial_succ, Nat.cast_mul]
    rw [show
        ((k + 1 : ℕ) : ℝ) * v ^ k * Real.exp (-(7 / 4 : ℝ) * v) =
          ((k + 1 : ℕ) : ℝ) * (v ^ k * Real.exp (-(7 / 4 : ℝ) * v))
        by ring,
      mul_div_mul_left _ _ hk]
    ring

private noncomputable def pairMomentSum (offset : ℕ) (v : ℝ) : ℝ :=
  ∑ k : Fin 17, (pairKernelConv k : ℝ) * normalizedExpMoment (k.val + offset) v

private theorem pair_density_eq_moments (v : ℝ) : pairKernelDensity v = pairMomentSum 3 v := by
  simp only [pairKernelDensity, pairMomentSum, Finset.mul_sum, normalizedExpMoment]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [pow_add]
  ring

private theorem pair_density_deriv (v : ℝ) :
    HasDerivAt pairKernelDensity (pairMomentSum 2 v - (7 / 4 : ℝ) * pairMomentSum 3 v) v := by
  have h :=
    HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 17)))
      (fun k _ ↦ (normalized_exp_moment_deriv (k.val + 2) v).const_mul (pairKernelConv k : ℝ))
  rw [show pairKernelDensity = pairMomentSum 3 from funext pair_density_eq_moments]
  simp only [pairMomentSum, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  change
    HasDerivAt (fun y ↦ ∑ k : Fin 17, (pairKernelConv k : ℝ) * normalizedExpMoment (k.val + 3) y) _
      v
  simpa only [← mul_assoc, mul_comm (7 / 4 : ℝ) (_ : ℝ), mul_assoc, ← mul_sub] using h

private theorem normalized_exp_moment_integrable (k : ℕ) :
    MeasureTheory.IntegrableOn (normalizedExpMoment k) (Set.Ioi 0) :=
  (Analysis.exponential_moment_integrable (by norm_num only) k).div_const _

private theorem normalized_exp_moment_integral (k : ℕ) :
    (∫ v in Set.Ioi (0 : ℝ), normalizedExpMoment k v) = 1 / (7 / 4 : ℝ) ^ (k + 1) := by
  simp only [normalizedExpMoment, MeasureTheory.integral_div,
    exp_moment_integral (by norm_num only : (0 : ℝ) < 7 / 4)]
  rw [div_div, mul_comm ((7 / 4 : ℝ) ^ (k + 1))]
  simpa only [mul_one] using
    mul_div_mul_left 1 ((7 / 4 : ℝ) ^ (k + 1)) (pair_factorial_ne _ : (k.factorial : ℝ) ≠ 0)

private theorem pair_moment_abs_integral_le (offset : ℕ) :
    (∫ v in Set.Ioi (0 : ℝ), |pairMomentSum offset v|) ≤
      ∑ k : Fin 17, |(pairKernelConv k : ℝ)| / (7 / 4 : ℝ) ^ (k.val + offset + 1) := by
  let f (k : Fin 17) (v : ℝ) := (pairKernelConv k : ℝ) * normalizedExpMoment (k.val + offset) v
  have hi (k : Fin 17) : MeasureTheory.IntegrableOn (f k) (Set.Ioi 0) :=
    (normalized_exp_moment_integrable _).const_mul _
  calc
    _ ≤ ∫ v in Set.Ioi (0 : ℝ), ∑ k : Fin 17, |f k v| := by
      exact
        MeasureTheory.integral_mono (MeasureTheory.integrable_finsetSum _ (fun k _ ↦ hi k)).abs
          (MeasureTheory.integrable_finsetSum _ (fun k _ ↦ (hi k).abs))
          (fun v ↦ Finset.abs_sum_le_sum_abs _ _)
    _ = _ := by
      rw [MeasureTheory.integral_finsetSum _ (fun k _ ↦ (hi k).abs)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have he :
        (∫ v in Set.Ioi (0 : ℝ), |f k v|) =
          ∫ v in Set.Ioi (0 : ℝ),
            |(pairKernelConv k : ℝ)| * normalizedExpMoment (k.val + offset) v := by
        apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
        intro v hv
        have hn : 0 ≤ normalizedExpMoment (k.val + offset) v :=
          div_nonneg (mul_nonneg (pow_nonneg hv.le _) (Real.exp_pos _).le) (Nat.cast_nonneg _)
        simp only [f, abs_mul, abs_of_nonneg hn]
      rw [he, MeasureTheory.integral_const_mul, normalized_exp_moment_integral, mul_one_div]

private def pairMomentBudget (offset : ℕ) : ℚ :=
  ∑ k : Fin 17, |pairKernelConv k| / (7 / 4 : ℚ) ^ (k.val + offset + 1)

private theorem pair_moment_integrable (offset : ℕ) :
    MeasureTheory.IntegrableOn (pairMomentSum offset) (Set.Ioi 0) :=
  MeasureTheory.integrable_finsetSum _ (fun _ _ ↦ (normalized_exp_moment_integrable _).const_mul _)

private theorem pair_moment_abs_cast_le (offset : ℕ) :
    (∫ v in Set.Ioi (0 : ℝ), |pairMomentSum offset v|) ≤ (pairMomentBudget offset : ℝ) := by
  simpa only [pairMomentBudget, Rat.cast_sum, Rat.cast_div, Rat.cast_abs, Rat.cast_pow,
    Rat.cast_ofNat] using pair_moment_abs_integral_le offset

private def pairEndpointBudget : ℚ :=
  ∑ k : Fin 17, |pairKernelConv k| * (219 / 200 : ℚ) ^ (k.val + 3) / ((k.val + 3).factorial : ℚ)

private theorem pair_endpoint_le : |pairKernelDensity (219 / 200)| ≤ (pairEndpointBudget : ℝ) := by
  rw [pair_density_eq_moments, pairMomentSum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [pairEndpointBudget, Rat.cast_sum, Rat.cast_div, Rat.cast_mul, Rat.cast_abs,
    Rat.cast_pow, Rat.cast_ofNat, Rat.cast_natCast]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have ht : 0 ≤ (219 / 200 : ℝ) ^ (k.val + 3) := pow_nonneg (by norm_num only) _
  have he : Real.exp (-(7 / 4 : ℝ) * (219 / 200)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num only)
  simp only [normalizedExpMoment, abs_mul, abs_div, abs_of_nonneg ht,
    abs_of_nonneg (Real.exp_pos _).le, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
  rw [← mul_div_assoc, ← mul_assoc]
  exact
    div_le_div_of_nonneg_right (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) ht) he)
      (Nat.cast_nonneg _)

private theorem pair_weight_deriv_eq (v : ℝ) :
    deriv pairKernelDensity v + pairKernelDensity v / 2 =
      pairMomentSum 2 v - (5 / 4 : ℝ) * pairMomentSum 3 v := by
  rw [(pair_density_deriv v).deriv, pair_density_eq_moments]
  ring

private theorem pair_weight_deriv_integrable :
    MeasureTheory.IntegrableOn (fun v ↦ |deriv pairKernelDensity v + pairKernelDensity v / 2|)
      (Set.Ioi 0) := by
  simpa only [MeasureTheory.IntegrableOn, pair_weight_deriv_eq, Pi.sub_apply] using
    ((pair_moment_integrable 2).sub ((pair_moment_integrable 3).const_mul (5 / 4 : ℝ))).abs

/-- The real derivative that occurs after weighting the convolution by
the inverse square root of the prime argument is integrable in logarithmic
coordinates. The sign switch contributes twice the density at the cutoff. -/
theorem pair_kernel_weight_variation :
    (∫ v in Set.Ioi (0 : ℝ), |deriv pairKernelDensity v + pairKernelDensity v / 2|) +
        2 * |pairKernelDensity (219 / 200)| <
      273000 := by
  have hi := pair_moment_integrable 2
  have hj := (pair_moment_integrable 3).const_mul (5 / 4 : ℝ)
  have hbound :
    (∫ v in Set.Ioi (0 : ℝ), |deriv pairKernelDensity v + pairKernelDensity v / 2|) ≤
      (pairMomentBudget 2 : ℝ) + 5 / 4 * (pairMomentBudget 3 : ℝ) := by
    simp only [pair_weight_deriv_eq]
    refine (MeasureTheory.integral_mono (hi.sub hj).abs (hi.abs.add hj.abs) (fun v ↦ ?_)).trans ?_
    · change
        |pairMomentSum 2 v - (5 / 4 : ℝ) * pairMomentSum 3 v| ≤
          |pairMomentSum 2 v| + |(5 / 4 : ℝ) * pairMomentSum 3 v|
      simpa only [sub_zero, zero_sub, abs_neg] using
        abs_sub_le (pairMomentSum 2 v) 0 ((5 / 4 : ℝ) * pairMomentSum 3 v)
    change (∫ v in Set.Ioi (0 : ℝ), |pairMomentSum 2 v| + |(5 / 4 : ℝ) * pairMomentSum 3 v|) ≤ _
    rw [MeasureTheory.integral_add hi.abs hj.abs]
    simp only [abs_mul, abs_of_nonneg (by norm_num only : (0 : ℝ) ≤ 5 / 4),
      MeasureTheory.integral_const_mul]
    exact
      add_le_add (pair_moment_abs_cast_le 2)
        (mul_le_mul_of_nonneg_left (pair_moment_abs_cast_le 3) (by norm_num only))
  have hq : pairMomentBudget 2 + 5 / 4 * pairMomentBudget 3 + 2 * pairEndpointBudget < 273000 := by
    decide +kernel
  have hr := (Rat.cast_lt (K := ℝ)).mpr hq
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] at hr
  exact
    (add_le_add hbound (mul_le_mul_of_nonneg_left pair_endpoint_le (by norm_num only))).trans_lt hr

/-- The unsigned convolution weight for partial summation in the prime
variable. On the interval of use, `0 < t ≤ exp S`, its argument is nonnegative. -/
@[expose]
noncomputable def pairPrimeWeight (S t : ℝ) : ℝ :=
  t ^ (-(1 / 2 : ℝ)) * pairKernelDensity (S - Real.log t)

/-- Differentiate the prime-variable weight at a positive argument. -/
theorem pair_prime_weight_deriv {S t : ℝ} (ht : 0 < t) :
    HasDerivAt (pairPrimeWeight S)
      (-(t ^ (-(3 / 2 : ℝ))) *
        (deriv pairKernelDensity (S - Real.log t) + pairKernelDensity (S - Real.log t) / 2))
      t := by
  have hl := (hasDerivAt_const t S).sub (Real.hasDerivAt_log ht.ne')
  have hd := (pair_density_deriv (S - Real.log t)).deriv
  have hf := ((pair_density_deriv (S - Real.log t)).congr_deriv hd.symm).comp t hl
  have hr := Real.hasDerivAt_rpow_const (p := -(1 / 2)) (Or.inl ht.ne')
  refine (hr.mul hf).congr_deriv ?_
  simp only [Function.comp_apply, Pi.sub_apply, zero_sub, ← Real.rpow_neg_one t]
  rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2) by norm_num only]
  rw [show
      t ^ (-(1 / 2 : ℝ)) * (deriv pairKernelDensity (S - Real.log t) * -(t ^ (-1 : ℝ))) =
        -(t ^ (-(1 / 2 : ℝ)) * t ^ (-1 : ℝ)) * deriv pairKernelDensity (S - Real.log t)
      by ring,
    ← Real.rpow_add ht, show -(1 / 2 : ℝ) + -1 = -(3 / 2) by norm_num only]
  ring

private theorem pair_weight_deriv_continuous :
    Continuous (fun v ↦ deriv pairKernelDensity v + pairKernelDensity v / 2) := by
  simp only [pair_weight_deriv_eq, pairMomentSum, normalizedExpMoment]
  fun_prop

/-- The weighted derivative contribution to the Abel error on every
positive subinterval of the support, plus the jump at the sign switch,
is below the certified budget. Substitute `v = S - log t`. -/
theorem pair_prime_weight_variation {S a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ Real.exp S) :
    (∫ t : ℝ in a..b, Real.sqrt t * |deriv (pairPrimeWeight S) t|) +
        2 * |pairKernelDensity (219 / 200)| <
      273000 := by
  let g (v : ℝ) := |deriv pairKernelDensity v + pairKernelDensity v / 2|
  have hpos (t : ℝ) (ht : t ∈ Set.uIcc a b) : 0 < t := by
    rw [Set.uIcc_of_le hab] at ht
    exact ha.trans_le ht.1
  have hsub :
    (∫ t : ℝ in a..b, g (S - Real.log t) * t⁻¹) = ∫ u : ℝ in Real.log a..Real.log b, g (S - u) := by
    have hc : Continuous (fun u ↦ g (S - u)) :=
      pair_weight_deriv_continuous.abs.comp (continuous_const.sub continuous_id)
    exact
      intervalIntegral.integral_comp_mul_deriv (fun t ht ↦ Real.hasDerivAt_log (hpos t ht).ne')
        (fun t ht ↦ (continuousAt_inv₀ (hpos t ht).ne').continuousWithinAt) hc
  have he :
    (∫ t : ℝ in a..b, Real.sqrt t * |deriv (pairPrimeWeight S) t|) =
      ∫ v : ℝ in S - Real.log b..S - Real.log a, g v := by
    rw [← intervalIntegral.integral_comp_sub_left, ← hsub]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have hp := hpos t ht
    rw [(pair_prime_weight_deriv (S := S) hp).deriv, abs_mul, abs_neg,
      abs_of_nonneg (Real.rpow_nonneg hp.le _), Real.sqrt_eq_rpow, ← mul_assoc, ← Real.rpow_add hp,
      show (1 / 2 : ℝ) + -(3 / 2) = -1 by norm_num only, Real.rpow_neg_one]
    exact mul_comm _ _
  have hba : Real.log a ≤ Real.log b := Real.log_le_log ha hab
  have hbS : Real.log b ≤ S := (Real.log_le_log (ha.trans_le hab) hb).trans_eq (Real.log_exp S)
  rw [he, intervalIntegral.integral_of_le (sub_le_sub_left hba S)]
  have hh : (∫ v in Set.Ioc (S - Real.log b) (S - Real.log a), g v) ≤ ∫ v in Set.Ioi (0 : ℝ), g v :=
    MeasureTheory.setIntegral_mono_set pair_weight_deriv_integrable
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Filter.Eventually.of_forall fun _ hv ↦ (sub_nonneg.mpr hbS).trans_lt hv.1)
  exact (add_le_add hh le_rfl).trans_lt pair_kernel_weight_variation

/-- At the sign switch, multiplying by the square root from the
Chebyshev error cancels the inverse square root in the prime weight. -/
theorem pair_prime_weight_at_switch {X : ℝ} (hX : 0 < X) :
    Real.sqrt X * |pairPrimeWeight (Real.log X + 219 / 200) X| =
      |pairKernelDensity (219 / 200)| := by
  rw [pairPrimeWeight, add_sub_cancel_left, abs_mul, abs_of_nonneg (Real.rpow_nonneg hX.le _),
    Real.sqrt_eq_rpow, ← mul_assoc, ← Real.rpow_add hX, add_neg_cancel, Real.rpow_zero, one_mul]

/-- The sign-cutoff prime weight is a pointwise lower bound for weight
twisted by a real character. Up to `X` the character is one. Above `X`
the convolution is nonnegative while the term is still in the support. -/
theorem pair_prime_signed_weight_le {X t χ : ℝ} (hX : 0 < X) (ht : 0 < t) (hχ : -1 ≤ χ)
    (hχsmall : t ≤ X → χ = 1) (hsupp : t ≤ Real.exp (Real.log X + 219 / 200)) :
    (if t ≤ X then 1 else -1) * pairPrimeWeight (Real.log X + 219 / 200) t ≤
      χ * pairPrimeWeight (Real.log X + 219 / 200) t := by
  by_cases hcut : t ≤ X
  · rw [ite_eq_left hcut, hχsmall hcut]
  · rw [ite_eq_right hcut]
    have hl := Real.log_le_log ht hsupp
    rw [Real.log_exp] at hl
    have hu : Real.log X + 219 / 200 - Real.log t ≤ 219 / 200 := by
      apply sub_le_iff_le_add.mpr
      rw [add_comm (219 / 200 : ℝ)]
      exact add_le_add (Real.log_le_log hX (lt_of_not_ge hcut).le) le_rfl
    exact
      mul_le_mul_of_nonneg_right hχ
        (mul_nonneg (Real.rpow_nonneg ht.le _) (pair_kernel_density_nonneg ⟨sub_nonneg.mpr hl, hu⟩))

/-- The derivative of the prime weight is continuous throughout the
positive axis, where the logarithm and reciprocal power are smooth. -/
theorem pair_prime_weight_deriv_cont {S : ℝ} :
    ContinuousOn (deriv (pairPrimeWeight S)) (Set.Ioi 0) := by
  intro t ht
  let g (v : ℝ) := deriv pairKernelDensity v + pairKernelDensity v / 2
  have hg : Continuous g := pair_weight_deriv_continuous
  have hl : ContinuousAt (fun x : ℝ ↦ S - Real.log x) t :=
    continuousAt_const.sub (Real.continuousAt_log (ne_of_gt ht))
  have hr : ContinuousAt (fun x : ℝ ↦ -(x ^ (-(3 / 2 : ℝ)))) t :=
    ((continuousAt_id (x := t)).rpow_const (Or.inl (ne_of_gt ht))).neg
  refine ((hr.mul (hg.continuousAt.comp hl)).continuousWithinAt).congr ?_ ?_
  · exact fun x hx ↦ (pair_prime_weight_deriv hx).deriv
  · exact (pair_prime_weight_deriv ht).deriv

/-- At the upper endpoint of the support the convolution weight vanishes. -/
theorem pair_prime_weight_exp (S : ℝ) : pairPrimeWeight S (Real.exp S) = 0 := by
  simp only [pairPrimeWeight, Real.log_exp, sub_self, pairKernelDensity,
    zero_pow (by decide : 3 ≠ 0), mul_zero, zero_mul]

/-- The absolute convolution is at most the square mass on the positive
half-line. Apply the two-square inequality and reflect the second
summand in the integration interval. -/
theorem pair_kernel_density_abs_le {v : ℝ} (hv : 0 ≤ v) :
    |pairKernelDensity v| ≤ (pairKernelMass : ℝ) := by
  have hq : Continuous pairKernel := by
    unfold pairKernel
    fun_prop
  have hf : Continuous (fun x ↦ pairKernel x * pairKernel (v - x)) :=
    hq.mul (hq.comp (continuous_const.sub continuous_id))
  have hsq : Continuous (fun x ↦ pairKernel x ^ 2) := hq.pow 2
  have hr : Continuous (fun x ↦ pairKernel (v - x) ^ 2) :=
    hsq.comp (continuous_const.sub continuous_id)
  rw [← pair_kernel_convolution]
  calc
    _ ≤ ∫ x : ℝ in 0..v, |pairKernel x * pairKernel (v - x)| := by
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm (f := fun x ↦
          pairKernel x * pairKernel (v - x)) (μ := MeasureTheory.volume) hv
    _ ≤ ∫ x : ℝ in 0..v, (pairKernel x ^ 2 + pairKernel (v - x) ^ 2) / 2 := by
      refine
        intervalIntegral.integral_mono_on hv (hf.abs.intervalIntegrable _ _)
          ((hsq.add hr).div_const 2 |>.intervalIntegrable _ _) fun x _ ↦ ?_
      rw [abs_mul]
      nlinarith only [sq_nonneg (|pairKernel x| - |pairKernel (v - x)|), sq_abs (pairKernel x),
        sq_abs (pairKernel (v - x))]
    _ = ∫ x : ℝ in 0..v, pairKernel x ^ 2 := by
      rw [intervalIntegral.integral_div,
        intervalIntegral.integral_add (hsq.intervalIntegrable _ _) (hr.intervalIntegrable _ _)]
      rw [intervalIntegral.integral_comp_sub_left (fun x ↦ pairKernel x ^ 2) v, sub_self, sub_zero]
      ring
    _ ≤ _ := by
      rw [← pair_kernel_sq_integral, intervalIntegral.integral_of_le hv]
      exact
        MeasureTheory.setIntegral_mono_set pair_kernel_sq_integrable
          (Filter.Eventually.of_forall fun x ↦ sq_nonneg (pairKernel x))
          (Filter.Eventually.of_forall fun _ hx ↦ hx.1)

/-- The input kernel decays at rate `3/4) on its support. The positive
Taylor series bounds each normalized power, and the nine coefficients
share the certified absolute sum of 25,000. -/
theorem pair_kernel_abs_decay {v : ℝ} (hv : 0 ≤ v) :
    |pairKernel v| ≤ 25000 * Real.exp (-(3 / 4 : ℝ) * v) := by
  have hcoeff := (Rat.cast_lt (K := ℝ)).mpr pair_kernel_coeff_abs_sum
  simp only [Rat.cast_sum, Rat.cast_abs, Rat.cast_ofNat] at hcoeff
  rw [pairKernel, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
  calc
    _ ≤
        Real.exp (-(7 / 4 : ℝ) * v) *
          ∑ i ∈ Finset.range 9, |(pairKernelCoeff i : ℝ)| * Real.exp v :=
      by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [abs_mul, abs_div, abs_of_nonneg (pow_nonneg hv _),
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), div_mul_eq_mul_div, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp v hv _) (abs_nonneg _)
    _ ≤ Real.exp (-(7 / 4 : ℝ) * v) * (25000 * Real.exp v) := by
      rw [← Finset.sum_mul]
      exact
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcoeff.le (Real.exp_pos v).le)
          (Real.exp_pos _).le
    _ = _ := by
      rw [mul_left_comm, ← Real.exp_add, show -(7 / 4 : ℝ) * v + v = -(3 / 4 : ℝ) * v by ring]

private theorem pair_kernel_mul_decay {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |pairKernel u * pairKernel v| ≤ (25000 : ℝ) ^ 2 * Real.exp (-(3 / 4 : ℝ) * (u + v)) := by
  rw [abs_mul]
  refine
    (mul_le_mul (pair_kernel_abs_decay hu) (pair_kernel_abs_decay hv) (abs_nonneg _)
          (mul_nonneg (by norm_num only) (Real.exp_pos _).le)).trans_eq
      ?_
  rw [mul_mul_mul_comm, ← Real.exp_add, ← pow_two, ← mul_add]

/-- The convolution has the explicit exponential envelope needed for
the conductor correction and the reflected prime sum. -/
theorem pair_kernel_density_decay {v : ℝ} (hv : 0 ≤ v) :
    |pairKernelDensity v| ≤ (25000 : ℝ) ^ 2 * v * Real.exp (-(3 / 4 : ℝ) * v) := by
  rw [← pair_kernel_convolution]
  have hc : Continuous (fun x ↦ pairKernel x * pairKernel (v - x)) := by
    unfold pairKernel
    fun_prop
  calc
    _ ≤ ∫ x : ℝ in 0..v, |pairKernel x * pairKernel (v - x)| := by
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm (f := fun x ↦
          pairKernel x * pairKernel (v - x)) (μ := MeasureTheory.volume) hv
    _ ≤ ∫ _ : ℝ in 0..v, (25000 : ℝ) ^ 2 * Real.exp (-(3 / 4 : ℝ) * v) := by
      refine
        intervalIntegral.integral_mono_on hv (hc.abs.intervalIntegrable _ _)
          intervalIntegrable_const fun x hx ↦ ?_
      have h := pair_kernel_mul_decay hx.1 (sub_nonneg.mpr hx.2)
      simpa only [add_sub_cancel] using h
    _ = _ := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring

/-- The positive-displacement autocorrelation of the kernel. In the
explicit formula this is the inverse transform of its squared Fourier
magnitude. The integral is over the overlap of the one-sided supports. -/
noncomputable def pairKernelCorrelation (v : ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), pairKernel x * pairKernel (x + |v|)

/-- At zero displacement the autocorrelation is the certified square mass. -/
theorem pair_kernel_correlation_zero : pairKernelCorrelation 0 = (pairKernelMass : ℝ) := by
  simpa only [pairKernelCorrelation, abs_zero, add_zero, pow_two] using pair_kernel_sq_integral

/-- The autocorrelation depends on the absolute displacement. -/
theorem pair_kernel_correlation_even : Function.Even pairKernelCorrelation := by
  intro v
  simp only [pairKernelCorrelation, abs_neg]

/-- The autocorrelation decays at rate `3/4` in either direction. This
controls the unsmoothed prime term that accompanies the conductor term. -/
theorem pair_kernel_correlation_decay (v : ℝ) :
    |pairKernelCorrelation v| ≤ (25000 : ℝ) ^ 2 * Real.exp (-(3 / 4 : ℝ) * |v|) / (3 / 2) := by
  let g (x : ℝ) := ((25000 : ℝ) ^ 2 * Real.exp (-(3 / 4 : ℝ) * |v|)) * Real.exp (-(3 / 2 : ℝ) * x)
  have hg : MeasureTheory.IntegrableOn g (Set.Ioi 0) := by
    have h := Analysis.exponential_moment_integrable (by norm_num only : (0 : ℝ) < 3 / 2) 0
    simp only [pow_zero, one_mul] at h
    exact h.const_mul _
  unfold pairKernelCorrelation
  calc
    _ ≤ ∫ x in Set.Ioi (0 : ℝ), |pairKernel x * pairKernel (x + |v|)| := by
      simpa only [Real.norm_eq_abs] using
        MeasureTheory.norm_integral_le_integral_norm (μ :=
          MeasureTheory.volume.restrict (Set.Ioi 0)) (fun x ↦ pairKernel x * pairKernel (x + |v|))
    _ ≤ ∫ x in Set.Ioi (0 : ℝ), g x := by
      refine
        MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hg
          ?_
      apply (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).mpr
      apply Filter.Eventually.of_forall
      intro x hx
      refine (pair_kernel_mul_decay hx.le (add_nonneg hx.le (abs_nonneg v))).trans_eq ?_
      dsimp only [g]
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ = _ := by
      change (∫ x in Set.Ioi (0 : ℝ), _ * Real.exp (-(3 / 2 : ℝ) * x)) = _
      have he := exp_moment_integral (by norm_num only : (0 : ℝ) < 3 / 2) 0
      simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, Nat.zero_add, pow_one] at he
      rw [MeasureTheory.integral_const_mul, he, mul_one_div]

private theorem pair_decay_at_82 {S : ℝ} (hS : 82 ≤ S) :
    S / Real.exp (S / 4) ≤ 82 / Real.exp (41 / 2) := by
  apply (div_le_div_iff₀ (Real.exp_pos _) (Real.exp_pos _)).mpr
  have h : S ≤ 82 * Real.exp ((S - 82) / 4) := by
    linarith only [hS, Real.add_one_le_exp ((S - 82) / 4)]
  have hx := mul_le_mul_of_nonneg_right h (Real.exp_pos (41 / 2)).le
  rwa [mul_assoc, ← Real.exp_add, show (S - 82) / 4 + 41 / 2 = S / 4 by ring] at hx

private theorem pair_exp_lower_205 : (680000000 : ℝ) ≤ Real.exp (41 / 2) := by
  have he : (271 / 100 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have hh : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by linarith only [Real.add_one_le_exp (1 / 2 : ℝ)]
  have hp := pow_le_pow_left₀ (show (0 : ℝ) ≤ 271 / 100 by norm_num only) he 20
  have hb :=
    mul_le_mul hp hh (by norm_num only : (0 : ℝ) ≤ 3 / 2) (pow_nonneg (Real.exp_pos _).le _)
  refine (by norm_num only : (680000000 : ℝ) ≤ (271 / 100) ^ 20 * (3 / 2)).trans ?_
  rw [show (41 / 2 : ℝ) = 1 * ((20 : ℕ) : ℝ) + 1 / 2 by norm_num only, Real.exp_add, Real.exp_mul,
    Real.rpow_natCast]
  exact hb

/-- The unshifted conductor correction is below 100 at every Appendix C
height. The bound on the logarithmic conductor is supplied by
`X ≥ L²/4` when `S = log X + 219/200`. -/
theorem pair_conductor_correction {S d : ℝ} (hS : 82 ≤ S)
    (hdS : d ≤ 2 * Real.exp ((S - 219 / 200) / 2)) : d * |pairKernelDensity S| < 100 := by
  have hS0 : 0 ≤ S := (by norm_num only : (0 : ℝ) ≤ 82).trans hS
  have hsmall : S / Real.exp (S / 4) ≤ 82 / 680000000 :=
    (pair_decay_at_82 hS).trans
      (div_le_div_of_nonneg_left (by norm_num only) (by norm_num only) pair_exp_lower_205)
  have hT : (619 / 400 : ℝ) ≤ Real.exp (219 / 400) := by
    linarith only [Real.add_one_le_exp (219 / 400 : ℝ)]
  calc
    _ ≤
        (2 * Real.exp ((S - 219 / 200) / 2)) *
          ((25000 : ℝ) ^ 2 * S * Real.exp (-(3 / 4 : ℝ) * S)) :=
      mul_le_mul hdS (pair_kernel_density_decay hS0) (abs_nonneg _)
        (mul_nonneg (by norm_num only) (Real.exp_pos _).le)
    _ = (2 * (25000 : ℝ) ^ 2) * (S / Real.exp (S / 4)) / Real.exp (219 / 400) := by
      calc
        _ = 2 * (25000 : ℝ) ^ 2 * S * Real.exp ((S - 219 / 200) / 2 + -(3 / 4 : ℝ) * S) := by
          rw [Real.exp_add]
          ring
        _ = _ := by
          rw [show (S - 219 / 200) / 2 + -(3 / 4 : ℝ) * S = -(S / 4) + -(219 / 400) by ring,
            Real.exp_add, Real.exp_neg, Real.exp_neg]
          ring
    _ ≤ ((2 * (25000 : ℝ) ^ 2) * (82 / 680000000)) / (619 / 400) := by
      exact
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsmall (by norm_num only))
              (Real.exp_pos _).le).trans
          (div_le_div_of_nonneg_left (by norm_num only) (by norm_num only) hT)
    _ < _ := by norm_num only

/-- The one-sided kernel is integrable. The exponential majorant
controls the whole half-line and the kernel vanishes off it. -/
theorem pair_kernel_one_sided_integrable : MeasureTheory.Integrable pairKernelOneSided := by
  rw [pairKernelOneSided, MeasureTheory.integrable_indicator_iff measurableSet_Ioi]
  have he := Analysis.exponential_moment_integrable (by norm_num only : (0 : ℝ) < 3 / 4) 0
  simp only [pow_zero, one_mul] at he
  have hi := he.const_mul (25000 : ℝ)
  have hc : Continuous pairKernel := by
    unfold pairKernel
    fun_prop
  refine hi.mono' hc.aestronglyMeasurable ?_
  apply (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).mpr
  exact
    Filter.Eventually.of_forall fun _ hv ↦ by
      simpa only [Real.norm_eq_abs] using pair_kernel_abs_decay hv.le

/-- The extension by zero is continuous, including at the origin where
the defining exponential polynomial has a zero. -/
theorem pair_kernel_one_sided_continuous : Continuous pairKernelOneSided := by
  change Continuous ((Set.Ioi (0 : ℝ)).piecewise pairKernel (fun _ ↦ 0))
  refine Continuous.piecewise ?_ ?_ continuous_const
  · intro x hx
    rw [frontier_Ioi, Set.mem_singleton_iff] at hx
    rw [hx, pair_kernel_zero]
  · unfold pairKernel
    fun_prop

/-- The zero-extended kernel is bounded by its coefficient budget. -/
theorem pair_kernel_one_sided_abs_le (x : ℝ) : |pairKernelOneSided x| ≤ 25000 := by
  by_cases hx : x ∈ Set.Ioi (0 : ℝ)
  · rw [pairKernelOneSided, Set.indicator_of_mem hx]
    exact
      (pair_kernel_abs_decay hx.le).trans
        (mul_le_of_le_one_right (by norm_num only)
          (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num only) hx.le)))
  · simp only [pairKernelOneSided, Set.indicator_of_notMem hx, abs_zero]
    norm_num only

/-- There is no overlap of the one-sided supports at a nonpositive
convolution argument. The convolution is therefore zero there. -/
theorem pair_kernel_one_sided_conv_zero {v : ℝ} (hv : v ≤ 0) :
    (∫ x : ℝ, pairKernelOneSided x * pairKernelOneSided (v - x)) = 0 := by
  refine
    (MeasureTheory.integral_congr_ae (g := fun _ : ℝ ↦ (0 : ℝ))
          (Filter.Eventually.of_forall fun x ↦ ?_)).trans
      (MeasureTheory.integral_zero ℝ ℝ)
  by_cases hx : x ∈ Set.Ioi (0 : ℝ)
  · have h : v - x ∉ Set.Ioi (0 : ℝ) := not_lt_of_ge (sub_nonpos.mpr (hv.trans hx.le))
    simp only [pairKernelOneSided, Set.indicator_of_notMem h, mul_zero]
  · simp only [pairKernelOneSided, Set.indicator_of_notMem hx, zero_mul]

private theorem pair_kernel_correlation_positive {v : ℝ} (hv : 0 ≤ v) :
    (∫ x : ℝ, pairKernelOneSided x * pairKernelOneSided (x + v)) =
      ∫ x in Set.Ioi (0 : ℝ), pairKernel x * pairKernel (x + v) := by
  rw [← MeasureTheory.integral_indicator measurableSet_Ioi]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ Set.Ioi (0 : ℝ)
  · have hxv : x + v ∈ Set.Ioi (0 : ℝ) := hx.trans_le (le_add_of_nonneg_right hv)
    simp only [pairKernelOneSided, Set.indicator_of_mem hx, Set.indicator_of_mem hxv]
  · simp only [pairKernelOneSided, Set.indicator_of_notMem hx, zero_mul]

/-- The even autocorrelation is the convolution of the reflected
one-sided kernel with the original. This identifies the real-space
test whose Fourier transform is the squared magnitude. -/
theorem pair_kernel_correlation_conv (v : ℝ) :
    (∫ x : ℝ, pairKernelOneSided (-x) * pairKernelOneSided (v - x)) = pairKernelCorrelation v := by
  rw [←
    MeasureTheory.integral_neg_eq_self
      (fun x : ℝ ↦ pairKernelOneSided (-x) * pairKernelOneSided (v - x)) MeasureTheory.volume]
  simp only [neg_neg, sub_neg_eq_add, pairKernelCorrelation]
  rcases le_total 0 v with hv | hv
  · rw [abs_of_nonneg hv, ← pair_kernel_correlation_positive hv]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [add_comm v x]
  · rw [abs_of_nonpos hv, ← pair_kernel_correlation_positive (neg_nonneg.mpr hv)]
    rw [←
      MeasureTheory.integral_add_right_eq_self
        (fun x : ℝ ↦ pairKernelOneSided x * pairKernelOneSided (v + x)) (-v)]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [show v + (x + -v) = x by ring, mul_comm]

end PseudoPrime.PrimeTestBounds.MillerRabin
