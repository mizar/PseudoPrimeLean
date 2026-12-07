/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.AppendixCPairKernel
import PseudoPrime.Analysis.BernsteinIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Integrals of the Appendix C single-pair kernel -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The Appendix C exponential polynomial on the nonnegative half-line.
Index `i` contributes the power `i + 1` divided by its factorial.
Values on the negative half-line are not used in the kernel integrals. -/
noncomputable def pairKernel (v : ℝ) : ℝ :=
  Real.exp (-(7 / 4 : ℝ) * v) *
    ∑ i ∈ Finset.range 9, (pairKernelCoeff i : ℝ) / ((i + 1).factorial : ℝ) * v ^ (i + 1)

private theorem exp_moment_integral {r : ℝ} (hr : 0 < r) (k : ℕ) :
    (∫ v in Set.Ioi (0 : ℝ), v ^ k * Real.exp (-r * v)) =
      (k.factorial : ℝ) / r ^ (k + 1) := by
  have hk : 0 < (k : ℝ) + 1 := by positivity
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi hk hr
  rw [Real.Gamma_nat_eq_factorial] at h
  simp only [add_sub_cancel_right, Real.rpow_natCast, ← neg_mul] at h
  simpa only [← Nat.cast_succ, Real.rpow_natCast,
    div_pow, one_pow, div_mul_eq_mul_div, one_mul] using h

private noncomputable def pairMassCoeff (i j : ℕ) : ℝ :=
  ((pairKernelCoeff i : ℝ) / ((i + 1).factorial : ℝ)) *
    ((pairKernelCoeff j : ℝ) / ((j + 1).factorial : ℝ))

private theorem pair_kernel_sq (v : ℝ) :
    pairKernel v ^ 2 = ∑ i ∈ Finset.range 9, ∑ j ∈ Finset.range 9,
      pairMassCoeff i j * (v ^ (i + j + 2) * Real.exp (-(7 / 2 : ℝ) * v)) := by
  rw [pairKernel, mul_pow, pow_two (∑ i ∈ Finset.range 9, _), Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pow_two, ← Real.exp_add, show -(7 / 4 : ℝ) * v + -(7 / 4 : ℝ) * v =
    -(7 / 2 : ℝ) * v by ring, show i + j + 2 = (i + 1) + (j + 1) by ring, pow_add]
  unfold pairMassCoeff
  ring

private theorem pair_mass_term (i j : ℕ) :
    pairMassCoeff i j * ((i + j + 2).factorial / (7 / 2 : ℝ) ^ (i + j + 3)) =
      (pairKernelCoeff i : ℝ) * (pairKernelCoeff j : ℝ) *
        ((i + j + 2).choose (i + 1) : ℝ) / (7 / 2 : ℝ) ^ (i + j + 3) := by
  have hindex : i + j + 2 = (i + 1) + (j + 1) := by ring
  have hle : i + 1 ≤ i + j + 2 := hindex ▸ Nat.le_add_right (i + 1) (j + 1)
  have h := congrArg (fun m : ℕ ↦ (m : ℝ)) (Nat.choose_mul_factorial_mul_factorial hle)
  rw [show i + j + 2 - (i + 1) = j + 1 by rw [hindex, Nat.add_sub_cancel_left]] at h
  simp only [Nat.cast_mul] at h
  have hratio : ((i + j + 2).factorial : ℝ) /
      (((i + 1).factorial : ℝ) * ((j + 1).factorial : ℝ)) =
      ((i + j + 2).choose (i + 1) : ℝ) := by
    apply (div_eq_iff (by positivity)).mpr
    rw [← mul_assoc, h]
  unfold pairMassCoeff
  rw [div_mul_div_comm, div_mul_div_comm, ← div_div, mul_div_assoc, hratio]

/-- The squared kernel is integrable on the positive half-line. Each of
the finitely many products is an exponential moment at rate `7/2`. -/
theorem pair_kernel_sq_integrable :
    MeasureTheory.IntegrableOn (fun v ↦ pairKernel v ^ 2) (Set.Ioi (0 : ℝ)) := by
  simp only [pair_kernel_sq, MeasureTheory.IntegrableOn]
  refine MeasureTheory.integrable_finsetSum _ fun i _ ↦
    MeasureTheory.integrable_finsetSum _ fun j _ ↦ ?_
  exact (Analysis.exponential_moment_integrable (by norm_num only) (i + j + 2)).const_mul _

/-- The positive-half-line square integral is the certified rational
mass `N₁`. Gamma moments and the factorial formula for binomial
coefficients give its closed form. -/
theorem pair_kernel_sq_integral :
    (∫ v in Set.Ioi (0 : ℝ), pairKernel v ^ 2) = (pairKernelMass : ℝ) := by
  have hi (i j : ℕ) : MeasureTheory.IntegrableOn (fun v : ℝ ↦
      pairMassCoeff i j * (v ^ (i + j + 2) * Real.exp (-(7 / 2 : ℝ) * v))) (Set.Ioi 0) :=
    (Analysis.exponential_moment_integrable (by norm_num only) (i + j + 2)).const_mul _
  simp only [pair_kernel_sq, pairKernelMass, Rat.cast_sum, Rat.cast_mul, Rat.cast_div,
    Rat.cast_pow, Rat.cast_ofNat, Rat.cast_natCast]
  rw [MeasureTheory.integral_finsetSum _ (fun i _ ↦
    MeasureTheory.integrable_finsetSum _ (fun j _ ↦ hi i j))]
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
  have hfact := congrArg (fun k : ℕ ↦ (k : ℝ))
    (Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right m n))
  simp only [Nat.cast_mul, Nat.add_sub_cancel_left] at hfact
  apply (eq_div_iff (by positivity)).mpr
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, ← hfact]
  calc
    _ = ((m + n).choose m * (∫ x : ℝ in 0..1, x ^ m * (1 - x) ^ n)) *
        (((m + n : ℕ) : ℝ) + 1) * ((m.factorial : ℝ) * n.factorial) := by ring
    _ = _ := by
      rw [hchoose, one_div_mul_cancel (by positivity), one_mul]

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
    (∫ x : ℝ in 0..v, pairMassCoeff i j * Real.exp (-(7 / 4 : ℝ) * v) *
      (x ^ (i + 1) * (v - x) ^ (j + 1))) =
      (pairKernelCoeff i : ℝ) * (pairKernelCoeff j : ℝ) *
        (Real.exp (-(7 / 4 : ℝ) * v) * (v ^ (i + j + 3) / ((i + j + 3).factorial : ℝ))) := by
  rw [intervalIntegral.integral_const_mul, beta_moment,
    show i + 1 + (j + 1) + 1 = i + j + 3 by ring]
  have hi : ((i + 1).factorial : ℝ) ≠ 0 := by positivity
  have hj : ((j + 1).factorial : ℝ) ≠ 0 := by positivity
  unfold pairMassCoeff
  calc
    _ = (((pairKernelCoeff i : ℝ) / ((i + 1).factorial : ℝ)) * ((i + 1).factorial : ℝ)) *
        (((pairKernelCoeff j : ℝ) / ((j + 1).factorial : ℝ)) * ((j + 1).factorial : ℝ)) *
        (Real.exp (-(7 / 4 : ℝ) * v) * (v ^ (i + j + 3) / ((i + j + 3).factorial : ℝ))) := by ring
    _ = _ := by rw [div_mul_cancel₀ _ hi, div_mul_cancel₀ _ hj]

private theorem pair_kernel_product (v x : ℝ) :
    pairKernel x * pairKernel (v - x) = ∑ i ∈ Finset.range 9, ∑ j ∈ Finset.range 9,
      pairMassCoeff i j * Real.exp (-(7 / 4 : ℝ) * v) *
        (x ^ (i + 1) * (v - x) ^ (j + 1)) := by
  simp only [pairKernel, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [mul_mul_mul_comm, ← Real.exp_add,
    show -(7 / 4 : ℝ) * x + -(7 / 4 : ℝ) * (v - x) = -(7 / 4 : ℝ) * v by ring]
  unfold pairMassCoeff
  ring

private theorem pair_gen_convolution (v : ℝ) :
    (∫ x : ℝ in 0..v, pairKernel x * pairKernel (v - x)) =
      ∑ i ∈ Finset.range 9, ∑ j ∈ Finset.range 9,
        (pairKernelCoeff i : ℝ) * (pairKernelCoeff j : ℝ) *
          (Real.exp (-(7 / 4 : ℝ) * v) * (v ^ (i + j + 3) / ((i + j + 3).factorial : ℝ))) := by
  have hi (i j : ℕ) : IntervalIntegrable (fun x : ℝ ↦
      pairMassCoeff i j * Real.exp (-(7 / 4 : ℝ) * v) *
        (x ^ (i + 1) * (v - x) ^ (j + 1))) MeasureTheory.volume 0 v :=
    (continuous_const.mul ((continuous_id.pow _).mul
      ((continuous_const.sub continuous_id).pow _))).intervalIntegrable _ _
  simp only [pair_kernel_product]
  have hinner (i : ℕ) : IntervalIntegrable (fun x : ℝ ↦ ∑ j ∈ Finset.range 9,
      pairMassCoeff i j * Real.exp (-(7 / 4 : ℝ) * v) *
        (x ^ (i + 1) * (v - x) ^ (j + 1))) MeasureTheory.volume 0 v := by
    let q (j : ℕ) (x : ℝ) := pairMassCoeff i j * Real.exp (-(7 / 4 : ℝ) * v) *
      (x ^ (i + 1) * (v - x) ^ (j + 1))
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
    (∑ i ∈ Finset.range 9, ∑ j ∈ Finset.range 9,
      (pairKernelCoeff i : ℝ) * (pairKernelCoeff j : ℝ) * g (i + j)) =
      ∑ k ∈ Finset.range 17, (pairKernelConv k : ℝ) * g k := by
  let s := (Finset.range 9).product (Finset.range 9)
  let idx (p : ℕ × ℕ) := p.1 + p.2
  let f (p : ℕ × ℕ) := (pairKernelCoeff p.1 : ℝ) * (pairKernelCoeff p.2 : ℝ) * g (idx p)
  have hmaps (p : ℕ × ℕ) (hp : p ∈ s) : idx p ∈ Finset.range 17 := by
    have ⟨hi, hj⟩ := Finset.mem_product.mp hp
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.add_le_add
      (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) (Nat.le_of_lt_succ (Finset.mem_range.mp hj))))
  change (∑ i ∈ Finset.range 9, ∑ j ∈ Finset.range 9, f (i, j)) = _
  rw [← Finset.sum_product]
  change (∑ p ∈ s, f p) = _
  rw [← Finset.sum_fiberwise_of_maps_to hmaps f]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsub : s.filter (fun p ↦ idx p = k) ⊆ Finset.antidiagonal k := fun p hp ↦
    Finset.mem_antidiagonal.mpr (Finset.mem_filter.mp hp).2
  rw [Finset.sum_subset hsub]
  · calc
      _ = ∑ p ∈ Finset.antidiagonal k,
          (pairKernelCoeff p.1 : ℝ) * (pairKernelCoeff p.2 : ℝ) * g k := by
        exact Finset.sum_congr rfl (fun p hp ↦ by
          simp only [f, idx, Finset.mem_antidiagonal.mp hp])
      _ = _ := by
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, pairKernelConv,
          Rat.cast_sum, Finset.sum_mul]
        simp only [Rat.cast_mul]
  · intro p hp hn
    by_cases hi : p.1 < 9
    · have hj : 9 ≤ p.2 := Nat.le_of_not_gt fun hj ↦ hn (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr hj⟩,
          Finset.mem_antidiagonal.mp hp⟩)
      simp only [f, pair_coeff_zero hj, Rat.cast_zero, mul_zero, zero_mul]
    · simp only [f, pair_coeff_zero (Nat.le_of_not_gt hi), Rat.cast_zero, zero_mul]

/-- On the nonnegative half-line the paper's convolution is the
certified exponential-polynomial density. Integrating each coefficient
pair gives a beta moment, and grouping equal degrees gives the density. -/
theorem pair_kernel_convolution (v : ℝ) :
    (∫ x : ℝ in 0..v, pairKernel x * pairKernel (v - x)) = pairKernelDensity v := by
  rw [pair_gen_convolution, pair_conv_group
    (fun k ↦ Real.exp (-(7 / 4 : ℝ) * v) * (v ^ (k + 3) / ((k + 3).factorial : ℝ))),
    pairKernelDensity, Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range
    (fun k ↦ Real.exp (-(7 / 4 : ℝ) * v) * v ^ 3 *
      ((pairKernelConv k : ℝ) * v ^ k / ((k + 3).factorial : ℝ))) 17]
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
    Analysis.logPowerTailPoly r k t = (k.factorial : ℝ) / r ^ (k + 1) *
      ∑ j ∈ Finset.range (k + 1), (r * t) ^ j / (j.factorial : ℝ) := by
  induction k with
  | zero =>
    simp only [Analysis.logPowerTailPoly, Nat.zero_add, Nat.factorial_zero, Nat.cast_one,
      pow_one, Finset.sum_range_one, pow_zero, div_one, mul_one]
  | succ k ih =>
    rw [Analysis.logPowerTailPoly, ih,
      Finset.sum_range_succ (fun j ↦ (r * t) ^ j / (j.factorial : ℝ)) (k + 1), mul_add]
    have hcoef : ((k + 1 : ℕ) : ℝ) / r * ((k.factorial : ℝ) / r ^ (k + 1)) =
        ((k + 1).factorial : ℝ) / r ^ (k + 1 + 1) := by
      rw [div_mul_div_comm, Nat.factorial_succ, Nat.cast_mul, pow_succ r (k + 1),
        mul_comm r (r ^ (k + 1))]
    have hk : ((k + 1).factorial : ℝ) ≠ 0 := by positivity
    have hlast : ((k + 1).factorial : ℝ) / r ^ (k + 1 + 1) *
        ((r * t) ^ (k + 1) / ((k + 1).factorial : ℝ)) = t ^ (k + 1) / r := by
      rw [div_mul_div_comm, mul_pow, pow_succ r (k + 1)]
      rw [mul_left_comm _ (r ^ (k + 1)), mul_assoc (r ^ (k + 1)),
        mul_div_mul_left _ _ (pow_ne_zero _ hr)]
      rw [mul_comm r, mul_div_mul_left _ _ hk]
    rw [← mul_assoc, hcoef, hlast, add_comm]

private theorem pair_weighted_density (v : ℝ) :
    Real.exp (-(1 / 2 : ℝ) * v) * pairKernelDensity v =
      ∑ k ∈ Finset.range 17, ((pairKernelConv k : ℝ) / ((k + 3).factorial : ℝ)) *
        (v ^ (k + 3) * Real.exp (-(9 / 4 : ℝ) * v)) := by
  rw [pairKernelDensity, ← mul_assoc (Real.exp (-(1 / 2 : ℝ) * v)),
    ← mul_assoc (Real.exp (-(1 / 2 : ℝ) * v)), ← Real.exp_add,
    show -(1 / 2 : ℝ) * v + -(7 / 4 : ℝ) * v = -(9 / 4 : ℝ) * v by ring, Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range
    (fun k ↦ Real.exp (-(9 / 4 : ℝ) * v) * v ^ 3 *
      ((pairKernelConv k : ℝ) * v ^ k / ((k + 3).factorial : ℝ))) 17]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [pow_add]
  ring

private theorem pair_weighted_integral {t : ℝ} (ht : 0 ≤ t) :
    (∫ v in Set.Ioi t, Real.exp (-(1 / 2 : ℝ) * v) * pairKernelDensity v) =
      ∑ k ∈ Finset.range 17, ((pairKernelConv k : ℝ) / ((k + 3).factorial : ℝ)) *
        ∫ v in Set.Ioi t, v ^ (k + 3) * Real.exp (-(9 / 4 : ℝ) * v) := by
  have hi (k : ℕ) : MeasureTheory.IntegrableOn (fun v : ℝ ↦
      ((pairKernelConv k : ℝ) / ((k + 3).factorial : ℝ)) *
        (v ^ (k + 3) * Real.exp (-(9 / 4 : ℝ) * v))) (Set.Ioi t) :=
    ((Analysis.exponential_moment_integrable (by norm_num only) (k + 3)).mono_set
      (Set.Ioi_subset_Ioi ht)).const_mul _
  simp only [pair_weighted_density, MeasureTheory.integral_finsetSum _ (fun k _ ↦ hi k),
    MeasureTheory.integral_const_mul]

private theorem pair_weighted_full :
    (∫ v in Set.Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * v) * pairKernelDensity v) =
      (pairKernelFull : ℝ) := by
  rw [pair_weighted_integral (le_refl 0)]
  simp only [pairKernelFull, Rat.cast_sum, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [exp_moment_integral (by norm_num only), ← mul_div_assoc,
    div_mul_cancel₀ _ (by positivity)]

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
    _ = ((pairKernelConv k : ℝ) / ((k + 3).factorial : ℝ) * ((k + 3).factorial : ℝ)) *
        ((∑ j ∈ Finset.range (k + 4), (1971 / 800 : ℝ) ^ j / (j.factorial : ℝ)) /
          ((9 / 4 : ℝ) ^ (k + 4) * Real.exp (1971 / 800))) := by
      rw [← div_div]
      ring
    _ = _ := by
      rw [div_mul_cancel₀ _ (by positivity), ← div_div]
      ring

/-- The certified product `N₁ C₁` equals the signed exponential moment of
the convolution at the Appendix C cutoff. Twice the tail minus the full
moment accounts for the sign change at `219/200`. -/
theorem pair_kernel_signed_moment :
    (pairKernelMass : ℝ) * pairKernelConstant =
      Real.exp (219 / 400) *
        (2 * (∫ v in Set.Ioi (219 / 200 : ℝ), Real.exp (-(1 / 2 : ℝ) * v) *
          pairKernelDensity v) -
          ∫ v in Set.Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * v) * pairKernelDensity v) := by
  have hmass : (1 : ℝ) < (pairKernelMass : ℝ) := by
    simpa only [Rat.cast_one] using (Rat.cast_lt (K := ℝ)).mpr pair_kernel_mass_gt_one
  rw [pair_weighted_tail, pair_weighted_full, pairKernelConstant, mul_comm,
    div_mul_cancel₀ _ (zero_lt_one.trans hmass).ne']

/-- The one-sided single-pair kernel on the real line, with value zero
at and below the origin. Both branches agree at zero. -/
noncomputable def pairKernelOneSided : ℝ → ℝ := (Set.Ioi 0).indicator pairKernel

private theorem pair_kernel_zero : pairKernel 0 = 0 := by
  simp only [pairKernel, zero_pow (Nat.succ_ne_zero _), mul_zero, Finset.sum_const_zero]

/-- On the real line the squared one-sided kernel has the same certified
mass as the positive-half-line formula. -/
theorem pair_kernel_one_sided_sq :
    (∫ v : ℝ, pairKernelOneSided v ^ 2) = (pairKernelMass : ℝ) := by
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
  rw [← pair_kernel_convolution, intervalIntegral.integral_of_le hv,
    ← MeasureTheory.integral_indicator measurableSet_Ioc]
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

end PseudoPrime.PrimeTestBounds.MillerRabin
