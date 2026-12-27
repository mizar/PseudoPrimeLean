/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.Arithmetic.LogWeightedSummationByParts

/-! # Finite logarithmic partial summation for the full exponential weight -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.Arithmetic

/-- The Chebyshev psi sum equals its positive-index finite sum.
Remove the vanishing von Mangoldt term at zero. This matches the logarithmic cutoff convention. -/
private theorem psi_eq_sum_Ioc (t : ℝ) :
    Chebyshev.psi t = ∑ n ∈ Finset.Ioc 0 ⌊t⌋₊, ArithmeticFunction.vonMangoldt n := by
  rw [Chebyshev.psi_eq_sum_Icc, ← Finset.sum_Ioc_add_eq_sum_Icc (Nat.zero_le _),
    ArithmeticFunction.map_zero, add_zero]

/-- At positive scale, the logarithmically weighted sum A(xu) is continuous
on every nonnegative-cutoff interval [0,y]. Use its fixed finite clipped-log
representation. This supplies integrability for the quantitative error decomposition. -/
theorem continuousOn_logWeightedMangoldtSum_scaled {x : ℝ} (hx : 0 < x) (y : ℝ) :
    ContinuousOn (fun u ↦ logWeightedMangoldtSum (x * u)) (Set.Icc 0 y) := by
  have hc :
    Continuous
      (fun u ↦
        ∑ n ∈ Finset.Ioc 0 ⌊x * y⌋₊,
          ArithmeticFunction.vonMangoldt n * Analysis.positiveLogRatio ((n : ℝ) / x) u) :=
    continuous_finsetSum _
      (fun n hn ↦
        continuous_const.mul
          (Analysis.positiveLogRatio_continuous
            (div_pos (Nat.cast_pos.mpr (Finset.mem_Ioc.mp hn).1) hx)))
  exact hc.continuousOn.congr (fun u hu ↦ logWeightedMangoldtSum_eq_clipped_scaled hx hu.1 hu.2)

/-- Every positive Mangoldt coefficient in the cutoff interval is at most
the real cutoff. Use Lambda(n)<=log(n)<=n-1 and the floor bound.
This supplies an elementary polynomial bound for the psi endpoint. -/
private theorem vonMangoldt_le_cutoff {t : ℝ} (ht : 0 ≤ t) {n : ℕ} (hn : n ∈ Finset.Ioc 0 ⌊t⌋₊) :
    ArithmeticFunction.vonMangoldt n ≤ t := by
  have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Finset.mem_Ioc.mp hn).1
  have hnle : (n : ℝ) ≤ t := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hn).2).trans (Nat.floor_le ht)
  linarith only [ArithmeticFunction.vonMangoldt_le_log (n := n), Real.log_le_sub_one_of_pos hnpos,
    hnle]

/-- For t>=0, psi(t)<=t^2. Bound each positive coefficient by t and the
number of indices by floor(t)<=t. This polynomial estimate is used only to
prove exponential decay of the endpoint, without a quantitative PNT input. -/
theorem psi_le_self_sq {t : ℝ} (ht : 0 ≤ t) : Chebyshev.psi t ≤ t ^ 2 := by
  have he := Finset.sum_le_sum (fun n hn ↦ vonMangoldt_le_cutoff ht hn)
  simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero] at he
  rw [psi_eq_sum_Ioc]
  have hm := mul_le_mul_of_nonneg_right (Nat.floor_le ht) ht
  nlinarith only [he, hm]

end PseudoPrime.AnalyticNumberTheory.Arithmetic
