/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.Arithmetic.PowerLogBoundarySummation
public import PseudoPrime.LLS.RiemannWeightedErrorBounds
public import PseudoPrime.AnalyticNumberTheory.Arithmetic.ExponentialLogWeightedSummation
public import PseudoPrime.AnalyticNumberTheory.Arithmetic.MangoldtDirichletBounds
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Power-weighted Mangoldt tail convergence under RH -/

@[expose] public section

namespace PseudoPrime.LLS

/-- The actual logarithmically weighted Mangoldt sum is nonnegative at a
positive cutoff. Each retained quotient is at least one and Mangoldt is
nonnegative. This supplies the sign for tail domination. -/
theorem logWeightedMangoldtSum_nonneg_of_pos {t : ℝ} (ht : 0 < t) :
    0 ≤ AnalyticNumberTheory.Arithmetic.logWeightedMangoldtSum t := by
  apply Finset.sum_nonneg
  intro m hm
  exact
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (Real.log_nonneg
        ((one_le_div₀ (Nat.cast_pos.mpr (Finset.mem_Ioc.mp hm).1)).mpr
          ((Nat.le_floor_iff ht.le).mp (Finset.mem_Ioc.mp hm).2)))

/-- The actual logarithmically weighted sum is continuous on positive
cutoffs. Around each point use a fixed larger finite clipped-log prefix.
This supplies measurability of the power-tail integrand. -/
theorem continuousOn_logWeightedMangoldtSum_Ioi :
    ContinuousOn AnalyticNumberTheory.Arithmetic.logWeightedMangoldtSum (Set.Ioi (0 : ℝ)) := by
  intro t ht
  have hc :
    ContinuousOn AnalyticNumberTheory.Arithmetic.logWeightedMangoldtSum (Set.Icc 0 (t + 1)) := by
    simpa only [one_mul] using
      AnalyticNumberTheory.Arithmetic.continuousOn_logWeightedMangoldtSum_scaled (x := (1 : ℝ))
        (by norm_num only) (t + 1)
  exact (hc.continuousAt (Icc_mem_nhds ht (lt_add_one t))).continuousWithinAt

/-- Under RH and a cutoff at least one, the logarithmically weighted sum
is at most four times the cutoff. The sharp error formula and elementary
square-root and logarithm bounds give a coarse integrable majorant. -/
theorem logWeightedMangoldtSum_le_four_mul (hRH : RiemannHypothesis) {t : ℝ} (ht : 1 ≤ t) :
    AnalyticNumberTheory.Arithmetic.logWeightedMangoldtSum t ≤ 4 * t := by
  have he :=
    (abs_le.mp (logWeightedMangoldtSum_error_le_refined_global hRH (zero_lt_one.trans_le ht))).2
  rw [max_eq_right ht] at he
  have hs : Real.sqrt t ≤ t := Real.sqrt_le_iff.mpr ⟨zero_le_one.trans ht, by nlinarith only [ht]⟩
  linarith only [he, hs, Real.log_le_self (zero_le_one.trans ht), ht]

end PseudoPrime.LLS
