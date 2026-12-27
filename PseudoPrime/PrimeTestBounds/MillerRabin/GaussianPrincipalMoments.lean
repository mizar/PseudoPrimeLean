/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module
public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianComplexLogPoly
import all PseudoPrime.PrimeTestBounds.MillerRabin.GaussianPrincipalZeroCancel
import Mathlib.Tactic.Ring

/-! # Finite moment representation of the principal head -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The coefficient of degree `j` after translating the polynomial by `b`. -/
@[expose]
public noncomputable def principalMomentCoeff (P : Polynomial ℝ) (b : ℝ) (j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * ((k.choose j : ℝ) * b ^ (k - j))

/-- In the finite moment, terms with a fixed inverse power can be added before taking norms. -/
public theorem principal_moment_by_power (P : Polynomial ℝ) (b : ℝ) (s : ℂ) :
    complexLogPolyMoment P b s =
      ∑ j ∈ Finset.range (P.natDegree + 1),
        (principalMomentCoeff P b j : ℂ) * ((j.factorial : ℂ) / s ^ (j + 1)) := by
  unfold complexLogPolyMoment principalMomentCoeff
  have hrow (k : ℕ) (hk : k ∈ Finset.range (P.natDegree + 1)) :
    (∑ j ∈ Finset.range (k + 1),
        ((k.choose j : ℂ) * (b : ℂ) ^ (k - j)) * ((j.factorial : ℂ) / s ^ (j + 1))) =
      ∑ j ∈ Finset.range (P.natDegree + 1),
        ((k.choose j : ℂ) * (b : ℂ) ^ (k - j)) * ((j.factorial : ℂ) / s ^ (j + 1)) := by
    apply Finset.sum_subset (Finset.range_mono (Finset.mem_range.mp hk))
    intro j _ hj
    have hkj := Nat.lt_of_not_ge (fun h ↦ hj (Finset.mem_range.mpr (Nat.lt_succ_of_le h)))
    simp only [Nat.choose_eq_zero_of_lt hkj, Nat.cast_zero, zero_mul]
  calc
    _ =
        ∑ k ∈ Finset.range (P.natDegree + 1),
          ∑ j ∈ Finset.range (P.natDegree + 1),
            ((P.coeff k : ℂ) * ((k.choose j : ℂ) * (b : ℂ) ^ (k - j))) *
              ((j.factorial : ℂ) / s ^ (j + 1)) :=
      by
      apply Finset.sum_congr rfl
      intro k hk
      rw [hrow k hk, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ ↦ (mul_assoc _ _ _).symm)
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow,
        Finset.sum_mul]

/-- A grouped moment divided by its pole has an inverse-square height bound.
The assumption on the pole norm also controls the higher inverse powers. -/
public theorem principal_moment_tail_le (P : Polynomial ℝ) (b T t : ℝ) (s r : ℂ) (hT : 0 < T)
    (ht : T ≤ t) (hs : t ≤ ‖s‖) (hr : t ≤ ‖r‖) :
    ‖complexLogPolyMoment P b s / r‖ ≤
      (∑ j ∈ Finset.range (P.natDegree + 1),
          |principalMomentCoeff P b j| * (j.factorial : ℝ) / T ^ j) /
        t ^ 2 := by
  rw [principal_moment_by_power, Finset.sum_div, Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  simp only [norm_div, norm_mul, norm_pow, Complex.norm_real, Complex.norm_natCast,
    Real.norm_eq_abs, ← mul_div_assoc, div_div]
  have ht0 : 0 < t := hT.trans_le ht
  have hn0 : 0 ≤ ‖s‖ := norm_nonneg _
  have hpow := pow_le_pow_left₀ hT.le (ht.trans hs) j
  have hd : T ^ j * t ^ 2 ≤ ‖s‖ ^ (j + 1) * ‖r‖ := by
    rw [pow_succ ‖s‖ j, pow_two, ← mul_assoc]
    exact
      mul_le_mul (mul_le_mul hpow hs ht0.le (pow_nonneg hn0 _)) hr ht0.le
        (mul_nonneg (pow_nonneg hn0 _) hn0)
  exact
    div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
      (mul_pos (pow_pos hT _) (pow_pos ht0 _)) hd

end PseudoPrime.PrimeTestBounds.MillerRabin
