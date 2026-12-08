/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.BernsteinPower
public import PseudoPrime.Analysis.ExponentialFixedPointBounds
public import PseudoPrime.Analysis.ExponentialMomentTail
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Appendix C: the finite coefficients of the single-pair kernel -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The nine coefficients of the Appendix C exponential polynomial.
Index `i` represents the term with paper index `i + 2`. -/
@[expose]
def pairKernelCoeff (i : ℕ) : ℚ :=
  ((#[(-1960 : ℤ), 6226, -114728, 599971, -1948146, 4099655, -5658388, 4674325, -1822520][i]?.getD
          0 :
        ℤ) :
      ℚ) /
    1000

/-- The discrete convolution of the kernel coefficients. Index `k`
represents the coefficient with paper index `k + 4`. -/
@[expose]
def pairKernelConv (k : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (k + 1), pairKernelCoeff i * pairKernelCoeff (k - i)

/-- The rational factorial-moment expression for the squared mass of
the single-pair test kernel. Its exponential decay rate is `7/4`. -/
@[expose]
def pairKernelMass : ℚ :=
  ∑ i ∈ Finset.range 9,
    ∑ j ∈ Finset.range 9,
      pairKernelCoeff i * pairKernelCoeff j * ((i + j + 2).choose (i + 1) : ℚ) /
        (7 / 2 : ℚ) ^ (i + j + 3)

/-- The rational factor of the weighted convolution moment above the
cutoff, with the common exponential removed. -/
@[expose]
def pairKernelPartial : ℚ :=
  ∑ k ∈ Finset.range 17,
    pairKernelConv k / (9 / 4 : ℚ) ^ (k + 4) *
      ∑ j ∈ Finset.range (k + 4), (1971 / 800 : ℚ) ^ j / (j.factorial : ℚ)

/-- The rational full moment of the convolution at the added decay rate
`1/2`, before applying the cutoff. -/
@[expose]
def pairKernelFull : ℚ :=
  ∑ k ∈ Finset.range 17, pairKernelConv k / (9 / 4 : ℚ) ^ (k + 4)

/-- The normalized scalar `C₁` in the Appendix C main-term formula.
The cutoff is `219/200`; the two rational sums separate the common
exponentials from the factorial coefficients. -/
@[expose]
noncomputable def pairKernelConstant : ℝ :=
  Real.exp (219 / 400) *
      (2 * ((pairKernelPartial : ℝ) / Real.exp (1971 / 800)) - (pairKernelFull : ℝ)) /
    (pairKernelMass : ℝ)

/-- The sum of absolute coefficients is below the norm budget in the
Appendix C error estimates. -/
theorem pair_kernel_coeff_abs_sum : (∑ j ∈ Finset.range 9, |pairKernelCoeff j|) < 25000 := by
  decide +kernel

/-- The normalized kernel mass exceeds one. -/
theorem pair_kernel_mass_gt_one : 1 < pairKernelMass := by decide +kernel

private def pairExpSum (t : ℚ) (n : ℕ) : ℚ :=
  ∑ j ∈ Finset.range n, t ^ j / (j.factorial : ℚ)

private theorem pair_exp_lower : (1.728925297227547490 : ℝ) ≤ Real.exp (219 / 400) := by
  have h : (1.728925297227547490 : ℚ) ≤ pairExpSum (219 / 400) 32 := by decide +kernel
  have hc := (Rat.cast_le (K := ℝ)).mpr h
  simp only [pairExpSum, Rat.cast_sum, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast,
    Rat.cast_ofNat] at hc
  exact hc.trans (Real.sum_le_exp_of_nonneg (by norm_num only) 32)

private theorem pair_exp_upper : Real.exp (1971 / 800 : ℝ) ≤ 11.748786985682760795 := by
  have h :
    pairExpSum (1971 / 800) 48 + (1971 / 800 : ℚ) ^ 48 / ((48 : ℕ).factorial : ℚ) * 2 ≤
      11.748786985682760795 := by
    decide +kernel
  have hc := (Rat.cast_le (K := ℝ)).mpr h
  simp only [pairExpSum, Rat.cast_sum, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat,
    Rat.cast_add, Rat.cast_mul] at hc
  exact
    (Analysis.exp_le_taylor_add_two_next (n := 48) (by norm_num only) (by norm_num only)).trans hc

private theorem pair_kernel_main_lower :
    (8.486782302463234282 : ℝ) / 11.748786985682760795 ≤
      (pairKernelPartial : ℝ) / Real.exp (1971 / 800) := by
  have h : (8.486782302463234282 : ℚ) ≤ pairKernelPartial := by decide +kernel
  have hc : (8.486782302463234282 : ℝ) ≤ (pairKernelPartial : ℝ) := (Rat.cast_le (K := ℝ)).mpr h
  exact
    (div_le_div_of_nonneg_left (by norm_num only) (Real.exp_pos _) pair_exp_upper).trans
      (div_le_div_of_nonneg_right hc (Real.exp_pos _).le)

/-- Exact rational Taylor bounds certify the lower bound on the
normalized main term used in the Appendix C cofactor comparison. -/
theorem pair_kernel_constant_lower : (1.146099189168735 : ℝ) < pairKernelConstant := by
  let D : ℝ := 2 * (8.486782302463234282 / 11.748786985682760795) - 0.781781787162018349
  have hQ : (pairKernelFull : ℝ) ≤ 0.781781787162018349 :=
    (Rat.cast_le (K := ℝ)).mpr (by decide +kernel)
  have hN : (pairKernelMass : ℝ) ≤ 1.000043996530929104 :=
    (Rat.cast_le (K := ℝ)).mpr (by decide +kernel)
  have hN1 : (1 : ℝ) < pairKernelMass := by exact_mod_cast pair_kernel_mass_gt_one
  have hNp : (0 : ℝ) < pairKernelMass := zero_lt_one.trans hN1
  have hD : 0 ≤ D := by norm_num only [D]
  have hs : D ≤ 2 * ((pairKernelPartial : ℝ) / Real.exp (1971 / 800)) - pairKernelFull := by
    dsimp only [D]
    linarith only [pair_kernel_main_lower, hQ]
  have hm := mul_le_mul pair_exp_lower hs hD (Real.exp_pos _).le
  rw [pairKernelConstant, lt_div_iff₀ hNp]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hN (by norm_num only)) (lt_of_lt_of_le ?_ hm)
  norm_num only [D]

/-- Power coefficients obtained after removing the exponential decay and
the initial cubic and scaling the support to the unit interval. -/
def pairKernelPolyCoeff (j : ℕ) : ℚ :=
  pairKernelConv j * (219 / 200 : ℚ) ^ j / ((j + 3).factorial : ℚ)

private def pairKernelBernstein (i : ℕ) : ℚ :=
  ∑ j : Fin 17, pairKernelPolyCoeff j * ((i.choose j.val : ℚ) / ((16 : ℕ).choose j.val : ℚ))

private theorem pair_kernel_bernstein_checked :
    ∀ i : Fin 17, (0.54119 : ℚ) < pairKernelBernstein i := by decide +kernel

/-- The normalized convolution polynomial is nonnegative on the initial
segment. The proof transfers the rational Bernstein coefficient check
to the real polynomial at unit-interval scale. -/
theorem pair_kernel_poly_nonneg (t : Set.Icc (0 : ℝ) 1) :
    0 ≤ ∑ j : Fin 17, (pairKernelPolyCoeff j : ℝ) * (t : ℝ) ^ j.val := by
  rw [← Analysis.bernstein_power_sum 16 (fun j ↦ (pairKernelPolyCoeff j : ℝ))]
  apply Finset.sum_nonneg
  intro i _
  apply mul_nonneg _ bernstein_nonneg
  have hi : (0.54119 : ℝ) < pairKernelBernstein i :=
    (Rat.cast_lt (K := ℝ)).mpr (pair_kernel_bernstein_checked i)
  simp only [pairKernelBernstein, Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast] at hi
  exact ((show (0 : ℝ) < 0.54119 by norm_num only).trans hi).le

/-- The closed exponential-polynomial formula for the convolution on the
positive half-line. The Appendix C sign argument uses it up to the cutoff. -/
@[expose]
noncomputable def pairKernelDensity (v : ℝ) : ℝ :=
  Real.exp (-(7 / 4 : ℝ) * v) * v ^ 3 *
    ∑ j : Fin 17, (pairKernelConv j : ℝ) * v ^ j.val / ((j.val + 3).factorial : ℝ)

/-- The convolution polynomial with its exponential factor is nonnegative
through the physical cutoff `219/200`. -/
theorem pair_kernel_density_nonneg {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) (219 / 200)) :
    0 ≤ pairKernelDensity v := by
  have hT : (0 : ℝ) < 219 / 200 := by norm_num only
  let t : Set.Icc (0 : ℝ) 1 := ⟨v / (219 / 200), div_nonneg hv.1 hT.le, (div_le_one hT).mpr hv.2⟩
  apply mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hv.1 _))
  have h := pair_kernel_poly_nonneg t
  refine h.trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
  simp only [pairKernelPolyCoeff, t, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat,
    Rat.cast_natCast, div_pow v]
  have hn : (219 / 200 : ℝ) ^ j.val ≠ 0 := pow_ne_zero _ hT.ne'
  rw [show
      ((pairKernelConv (j : ℕ) : ℝ) * (219 / 200 : ℝ) ^ j.val / ((j.val + 3).factorial : ℝ)) *
          (v ^ j.val / (219 / 200 : ℝ) ^ j.val) =
        ((pairKernelConv (j : ℕ) : ℝ) * v ^ j.val / ((j.val + 3).factorial : ℝ)) *
          ((219 / 200 : ℝ) ^ j.val / (219 / 200 : ℝ) ^ j.val)
      by ring]
  rw [div_self hn, mul_one]

end PseudoPrime.PrimeTestBounds.MillerRabin
