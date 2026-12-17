/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.Arithmetic.LogWeightedDifferences
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Double partial summation on a logarithmic interval -/

public section

namespace PseudoPrime.AnalyticNumberTheory.Arithmetic

/-- On the active part of a logarithmic atom, the primitive of (t-r) f''(t)
is (t-r) f'(t) - f(t). Differentiating cancels the first derivative. -/
private theorem integral_ramp_active {f g h : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : ∀ t, HasDerivAt g (h t) t) (hh : Continuous h) (a b r : ℝ) :
    (∫ t in a..b, (t - r) * h t) = ((b - r) * g b - f b) - ((a - r) * g a - f a) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ (t - r) * g t - f t)
  · intro t _
    have hd := ((((hasDerivAt_id' t).sub_const r).mul (hg t)).sub (hf t))
    simpa only [one_mul, add_sub_cancel_left] using! hd
  exact ((continuous_id.sub continuous_const).mul hh).intervalIntegrable _ _

/-- A clipped ramp with knot r in the interval contributes f(r) at the knot.
The zero part to the left is integrated separately so the right endpoint
may itself be a knot. -/
private theorem integral_ramp_new {f g h : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : ∀ t, HasDerivAt g (h t) t) (hh : Continuous h) {a b r : ℝ} (ha : a ≤ r) (hb : r ≤ b) :
    (∫ t in a..b, max (t - r) 0 * h t) = (b - r) * g b - f b + f r := by
  have hc : Continuous (fun t ↦ max (t - r) 0 * h t) :=
    ((continuous_id.sub continuous_const).max continuous_const).mul hh
  rw [←
    intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable a r)
      (hc.intervalIntegrable r b)]
  have hz : (∫ t in a..r, max (t - r) 0 * h t) = 0 := by
    refine Eq.trans (b := ∫ _ in a..r, (0 : ℝ)) ?_ intervalIntegral.integral_zero
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le ha] at ht
    exact (congrArg (· * h t) (max_eq_right (sub_nonpos.mpr ht.2))).trans (zero_mul _)
  rw [hz, zero_add]
  refine Eq.trans ?_ ((integral_ramp_active hf hg hh r b r).trans ?_)
  · apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hb] at ht
    exact congrArg (· * h t) (max_eq_left (sub_nonneg.mpr ht.1))
  rw [sub_self, zero_mul, zero_sub, sub_neg_eq_add]

/-- On any fixed upper interval the logarithmic sum is a finite combination
of continuous ramps in log coordinates. Endpoints on a prime power have
zero weight in this sum but contribute to the unsmoothed psi prefix. -/
theorem logWeighted_exp_ramps {t b : ℝ} (ht : t ≤ b) :
    logWeightedMangoldtSum (Real.exp t) =
      ∑ n ∈ Finset.Ioc 0 ⌊Real.exp b⌋₊,
        ArithmeticFunction.vonMangoldt n * max (t - Real.log n) 0 := by
  rw [logWeightedMangoldtSum_eq_extended (Real.exp_le_exp.mpr ht)]
  apply Finset.sum_congr rfl
  intro n hn
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr (Finset.mem_Ioc.mp hn).1
  have he : n ≤ ⌊Real.exp t⌋₊ ↔ Real.log n ≤ t :=
    (Nat.le_floor_iff (Real.exp_pos t).le).trans (Real.log_le_iff_le_exp hp).symm
  by_cases h : n ≤ ⌊Real.exp t⌋₊
  · rw [ite_eq_left h, logWeightedMangoldtTerm, Real.log_div (Real.exp_pos _).ne' hp.ne',
      Real.log_exp, max_eq_left (sub_nonneg.mpr (he.mp h))]
  rw [ite_eq_right h, max_eq_right (sub_nonpos.mpr (lt_of_not_ge (mt he.mpr h)).le), mul_zero]

/-- A continuous multiplier may be integrated against the finite ramp
representation of the logarithmic sum. Expand the product term by term
on the common prefix and use continuity of every ramp. -/
private theorem integral_ramps {a b : ℝ} (hab : a ≤ b) {h : ℝ → ℝ} (hh : Continuous h) :
    (∫ t in a..b, logWeightedMangoldtSum (Real.exp t) * h t) =
      ∑ n ∈ Finset.Ioc 0 ⌊Real.exp b⌋₊,
        ArithmeticFunction.vonMangoldt n * ∫ t in a..b, max (t - Real.log n) 0 * h t := by
  have hc (n : ℕ) : Continuous (fun t ↦ max (t - Real.log n) 0 * h t) :=
    ((continuous_id.sub continuous_const).max continuous_const).mul hh
  have he :=
    intervalIntegral.integral_finsetSum (μ := MeasureTheory.volume) (s :=
      Finset.Ioc 0 ⌊Real.exp b⌋₊)
      (fun n _ ↦ ((hc n).intervalIntegrable a b).const_mul (ArithmeticFunction.vonMangoldt n))
  simp only [intervalIntegral.integral_const_mul] at he
  refine Eq.trans ?_ he
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le hab] at ht
  simp only [logWeighted_exp_ramps ht.2, Finset.sum_mul, mul_assoc]

/-- The boundary value of the ramp primitive summed up to a log cutoff.
The first term is logarithmically weighted and the second counts every
jump at or before the endpoint. -/
private theorem ramp_prefix (t : ℝ) (f g : ℝ → ℝ) :
    (∑ n ∈ Finset.Ioc 0 ⌊Real.exp t⌋₊,
        ArithmeticFunction.vonMangoldt n * ((t - Real.log n) * g t - f t)) =
      logWeightedMangoldtSum (Real.exp t) * g t - Chebyshev.psi (Real.exp t) * f t := by
  rw [logWeightedMangoldtSum, Chebyshev.psi, Finset.sum_mul, Finset.sum_mul, ←
    Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr (Finset.mem_Ioc.mp hn).1
  rw [logWeightedMangoldtTerm, Real.log_div (Real.exp_pos _).ne' hp.ne', Real.log_exp, mul_sub,
    mul_assoc]

/-- The smoothed Mangoldt sum is continuous in the log variable on a bounded
interval. Its ramp expansion there uses one fixed finite prefix. -/
theorem continuousOn_logWeighted_exp (a b : ℝ) :
    ContinuousOn (fun t ↦ logWeightedMangoldtSum (Real.exp t)) (Set.Icc a b) := by
  have hc :
    Continuous
      (fun t ↦
        ∑ n ∈ Finset.Ioc 0 ⌊Real.exp b⌋₊,
          ArithmeticFunction.vonMangoldt n * max (t - Real.log n) 0) :=
    continuous_finsetSum _ fun _ _ ↦
      continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const)
  exact hc.continuousOn.congr (fun _ ht ↦ logWeighted_exp_ramps ht.2)

/-- Double partial summation for a twice differentiable multiplier in log
coordinates. The upper atom belongs to the interval and the lower one only
to the prefix. Split the ramp integral at the lower prefix and telescope
both boundary values. This identity does not use RH. -/
theorem logWeighted_double_sum {a b : ℝ} (hab : a ≤ b) {f g h : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : ∀ t, HasDerivAt g (h t) t) (hh : Continuous h) :
    (∑ n ∈ Finset.Ioc ⌊Real.exp a⌋₊ ⌊Real.exp b⌋₊,
        ArithmeticFunction.vonMangoldt n * f (Real.log n)) =
      (∫ t in a..b, logWeightedMangoldtSum (Real.exp t) * h t) -
          (logWeightedMangoldtSum (Real.exp b) * g b - Chebyshev.psi (Real.exp b) * f b) +
        (logWeightedMangoldtSum (Real.exp a) * g a - Chebyshev.psi (Real.exp a) * f a) := by
  let P (t : ℝ) (n : ℕ) := ArithmeticFunction.vonMangoldt n * ((t - Real.log n) * g t - f t)
  let Q (n : ℕ) := ArithmeticFunction.vonMangoldt n * ∫ t in a..b, max (t - Real.log n) 0 * h t
  have le_log {n : ℕ} {t : ℝ} (hn : n ∈ Finset.Ioc 0 ⌊Real.exp t⌋₊) : Real.log n ≤ t :=
    (Real.log_le_iff_le_exp (Nat.cast_pos.mpr (Finset.mem_Ioc.mp hn).1)).mpr
      ((Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Ioc.mp hn).2)
  have h₁ :
    ∑ n ∈ Finset.Ioc 0 ⌊Real.exp a⌋₊, Q n = ∑ n ∈ Finset.Ioc 0 ⌊Real.exp a⌋₊, (P b n - P a n) := by
    apply Finset.sum_congr rfl
    intro n hn
    have e : (∫ t in a..b, max (t - Real.log n) 0 * h t) = ∫ t in a..b, (t - Real.log n) * h t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hab] at ht
      exact congrArg (· * h t) (max_eq_left (sub_nonneg.mpr ((le_log hn).trans ht.1)))
    dsimp only [Q, P]
    rw [e, integral_ramp_active hf hg hh, mul_sub]
  have h₂ :
    ∑ n ∈ Finset.Ioc ⌊Real.exp a⌋₊ ⌊Real.exp b⌋₊, Q n =
      ∑ n ∈ Finset.Ioc ⌊Real.exp a⌋₊ ⌊Real.exp b⌋₊,
        (P b n + ArithmeticFunction.vonMangoldt n * f (Real.log n)) := by
    apply Finset.sum_congr rfl
    intro n hn
    obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp hn
    have hn0 := (Nat.zero_le _).trans_lt hl
    have hr := (Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr hn0)).mpr (Nat.lt_of_floor_lt hl)
    dsimp only [Q, P]
    rw [integral_ramp_new hf hg hh hr.le (le_log (Finset.mem_Ioc.mpr ⟨hn0, hu⟩)), mul_add]
  have he := Nat.floor_mono (Real.exp_le_exp.mpr hab)
  rw [integral_ramps hab hh, ← ramp_prefix b f g, ← ramp_prefix a f g, ←
    Finset.sum_Ioc_consecutive Q (Nat.zero_le _) he, ←
    Finset.sum_Ioc_consecutive (P b) (Nat.zero_le _) he, h₁, h₂, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  ring

end PseudoPrime.AnalyticNumberTheory.Arithmetic
