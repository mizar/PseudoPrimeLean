/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OrdinateTail
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OrdinateTailLimitRH
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZeroCountConjugation
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZeroCountRightLimit
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZeroCountTailBudget
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZeroHeightCounting

/-! # Infinite inverse-square tails from logarithmic zero-count estimates -/

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The upper endpoint terms of the finite logarithmic Abel estimate vanish
as the endpoint tends to infinity, for any fixed real coefficients. -/
private theorem log_budget_endpoint_tendsto (k c α γ : ℝ) :
    Filter.Tendsto (fun b : ℝ ↦ -(k * (Real.log b - c + 1) / b) - α / (2 * b ^ 2) + γ / (3 * b ^ 3))
      Filter.atTop (nhds 0) := by
  have hi : Filter.Tendsto (fun b : ℝ ↦ b⁻¹) Filter.atTop (nhds 0) := tendsto_inv_atTop_zero
  have hl : Filter.Tendsto (fun b : ℝ ↦ Real.log b / b) Filter.atTop (nhds 0) := by
    simpa only [pow_one, one_mul, add_zero] using
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h :=
    ((hl.add (hi.const_mul (1 - c))).const_mul (-k)).sub ((hi.pow 2).const_mul (α / 2)) |>.add
      ((hi.pow 3).const_mul (γ / 3))
  simp only [mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_pow (by decide : (3 : ℕ) ≠ 0),
    add_zero, sub_zero] at h
  refine h.congr' (Filter.Eventually.of_forall fun b ↦ ?_)
  simp only [div_eq_mul_inv, mul_inv_rev, ← inv_pow]
  ring

/-- Under RH, an error bound `α log t + β + γ/t` on the closed ray starting
at `a > 1` yields the full inverse-square tail bound. The finite Abel
estimate retains multiplicities and its upper endpoint terms vanish at infinity. -/
public theorem ordinateTail_of_log_budget (hRH : RiemannHypothesis) {a k c d α β γ : ℝ} (ha : 1 < a)
    (hQ :
      ∀ t ≥ a, |zeroCount t - (k * t * (Real.log t - c - 1) + d)| ≤ α * Real.log t + β + γ / t) :
    ordinateTail a ≤
      k * (Real.log a - c + 1) / a + (2 * α * Real.log a + α / 2 + 2 * β) / a ^ 2 +
        5 * γ / (3 * a ^ 3) := by
  have ha0 := zero_lt_one.trans ha
  have hlim :=
    (log_budget_endpoint_tendsto k c α γ).const_add
      (k * (Real.log a - c + 1) / a + (2 * α * Real.log a + α / 2 + 2 * β) / a ^ 2 +
        5 * γ / (3 * a ^ 3))
  rw [add_zero] at hlim
  apply le_of_tendsto_of_tendsto (ordinateTail_limit hRH a) hlim
  filter_upwards [Filter.eventually_ge_atTop a] with b hb
  have hM : ContinuousOn (fun t : ℝ ↦ k * t * (Real.log t - c - 1) + d) (Set.Icc a b) := fun _ ht ↦
    (((continuousAt_const.mul continuousAt_id).mul
            (((Real.continuousAt_log (ha0.trans_le ht.1).ne').sub continuousAt_const).sub
              continuousAt_const)).add
        continuousAt_const).continuousWithinAt
  have hE : ContinuousOn (fun t : ℝ ↦ α * Real.log t + β + γ / t) (Set.Icc a b) := fun _ ht ↦
    ((((continuousAt_const.mul (Real.continuousAt_log (ha0.trans_le ht.1).ne')).add
            continuousAt_const).add
        (continuousAt_const.div continuousAt_id (ha0.trans_le ht.1).ne'))).continuousWithinAt
  have h := finite_tail_of_log_budget ha hb hM hE (fun t ht ↦ hQ t ht.1)
  exact h.trans (le_of_eq (by ring))

/-- If the doubled BMOR zero-count estimate is available at all heights at
least `a > 1`, its inverse-square tail has the constants in the review.
The zero-count estimate is an explicit hypothesis for later instantiation. -/
public theorem ordinateTail_of_bmor_budget (hRH : RiemannHypothesis) {a : ℝ} (ha : 1 < a)
    (hQ :
      ∀ t ≥ a,
        |zeroCount t - ((1 / Real.pi) * t * (Real.log t - Real.log (2 * Real.pi) - 1) + 7 / 4)| ≤
          (17 / 50 : ℝ) * Real.log t + 999 / 250 + (25 / (24 * Real.pi)) / t) :
    ordinateTail a ≤
      (Real.log (a / (2 * Real.pi)) + 1) / (Real.pi * a) +
        ((17 / 25 : ℝ) * Real.log a + 4081 / 500) / a ^ 2 +
        125 / (72 * Real.pi * a ^ 3) := by
  have hp : 0 < 2 * Real.pi := mul_pos (by norm_num only) Real.pi_pos
  rw [Real.log_div (zero_lt_one.trans ha).ne' hp.ne']
  refine (ordinateTail_of_log_budget hRH ha hQ).trans (le_of_eq ?_)
  simp only [div_eq_mul_inv, mul_inv_rev, ← inv_pow]
  ring

/-- The positive-ordinate BMOR count hypothesis implies the two-sided count
budget by conjugation, with multiplicities and the closed height cutoff preserved. -/
public theorem zeroCount_bmor_of_positive (hRH : RiemannHypothesis) {t : ℝ} (ht : 0 ≤ t)
    (h :
      |positiveZeroCount t -
            ((1 / (2 * Real.pi)) * t * (Real.log t - Real.log (2 * Real.pi) - 1) + 7 / 8)| ≤
        (17 / 100 : ℝ) * Real.log t + 999 / 500 + (25 / (48 * Real.pi)) / t) :
    |zeroCount t - ((1 / Real.pi) * t * (Real.log t - Real.log (2 * Real.pi) - 1) + 7 / 4)| ≤
      (17 / 50 : ℝ) * Real.log t + 999 / 250 + (25 / (24 * Real.pi)) / t := by
  rw [zeroCount_eq_two_positive hRH ht]
  have hmain :
    (1 / Real.pi) * t * (Real.log t - Real.log (2 * Real.pi) - 1) + 7 / 4 =
      2 * ((1 / (2 * Real.pi)) * t * (Real.log t - Real.log (2 * Real.pi) - 1) + 7 / 8) := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [hmain, ← mul_sub, abs_mul, abs_of_nonneg zero_le_two]
  have hh := mul_le_mul_of_nonneg_left h (zero_le_two : (0 : ℝ) ≤ 2)
  simp only [div_eq_mul_inv, mul_inv_rev] at hh ⊢
  linarith only [hh]

/-- The positive-ordinate BMOR estimate on the entire closed height ray
implies the conditional inverse-square tail formula. -/
public theorem ordinateTail_of_bmor_positive (hRH : RiemannHypothesis) {a : ℝ} (ha : 1 < a)
    (hQ :
      ∀ t ≥ a,
        |positiveZeroCount t -
              ((1 / (2 * Real.pi)) * t * (Real.log t - Real.log (2 * Real.pi) - 1) + 7 / 8)| ≤
          (17 / 100 : ℝ) * Real.log t + 999 / 500 + (25 / (48 * Real.pi)) / t) :
    ordinateTail a ≤
      (Real.log (a / (2 * Real.pi)) + 1) / (Real.pi * a) +
        ((17 / 25 : ℝ) * Real.log a + 4081 / 500) / a ^ 2 +
        125 / (72 * Real.pi * a ^ 3) := by
  exact
    ordinateTail_of_bmor_budget hRH ha fun t ht ↦
      zeroCount_bmor_of_positive hRH ((zero_lt_one.trans ha).le.trans ht) (hQ t ht)

/-- A positive-ordinate BMOR estimate proved away from zero heights yields
the same tail bound. Right limits supply the count at zero heights, including
the lower endpoint, without assuming simple zeros. -/
public theorem ordinateTail_of_bmor_good (hRH : RiemannHypothesis) {a : ℝ} (ha : 1 < a)
    (hQ :
      ∀ t ≥ a,
        (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 ≤ ρ.re → ρ.im ≠ t) →
          |positiveZeroCount t -
                ((1 / (2 * Real.pi)) * t * (Real.log t - Real.log (2 * Real.pi) - 1) + 7 / 8)| ≤
            (17 / 100 : ℝ) * Real.log t + 999 / 500 + (25 / (48 * Real.pi)) / t) :
    ordinateTail a ≤
      (Real.log (a / (2 * Real.pi)) + 1) / (Real.pi * a) +
        ((17 / 25 : ℝ) * Real.log a + 4081 / 500) / a ^ 2 +
        125 / (72 * Real.pi * a ^ 3) := by
  apply ordinateTail_of_bmor_positive hRH ha
  intro t ht
  have h0 := (zero_lt_one.trans ha).trans_le ht
  have hl := Real.continuousAt_log h0.ne'
  apply positiveZeroCount_bound_of_good (zero_lt_one.trans ha).le ht _ _ hQ
  · exact
      (((continuousAt_const.mul continuousAt_id).mul
            ((hl.sub continuousAt_const).sub continuousAt_const)).add
        continuousAt_const)
  · exact
      ((continuousAt_const.mul hl).add continuousAt_const).add
        (continuousAt_const.div continuousAt_id h0.ne')

/-- On the common height range, the BMOR tail expression is strictly smaller
than the expression in `ordinateTail_budget_of_RH`. This compares explicit
upper bounds and does not require either counting estimate as a premise. -/
public theorem bmor_tail_lt_rh_budget {a : ℝ} (ha : 2 * Real.pi * Real.exp 1 ≤ a) :
    (Real.log (a / (2 * Real.pi)) + 1) / (Real.pi * a) +
        ((17 / 25 : ℝ) * Real.log a + 4081 / 500) / a ^ 2 +
        125 / (72 * Real.pi * a ^ 3) <
      (Real.log (a / (2 * Real.pi)) + 1) / (Real.pi * a) +
        ((3 / 2 : ℝ) * Real.log a + 271 / 40) / a ^ 2 +
        2 / (3 * a ^ 3) := by
  have he := Real.exp_pos 1
  have hexp : Real.exp 1 ≤ 2 * Real.pi := by linarith only [Real.exp_one_lt_d9, Real.pi_gt_three]
  have htwo : Real.exp 2 ≤ a := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num only, Real.exp_add]
    exact (mul_le_mul_of_nonneg_right hexp he.le).trans ha
  have hlog := Real.log_le_log (Real.exp_pos 2) htwo
  rw [Real.log_exp] at hlog
  have ha0 := (Real.exp_pos 2).trans_le htwo
  have h₂ :=
    div_lt_div_of_pos_right
      (show (17 / 25 : ℝ) * Real.log a + 4081 / 500 < (3 / 2 : ℝ) * Real.log a + 271 / 40 by
        linarith only [hlog])
      (pow_pos ha0 2)
  have h₃ : (125 : ℝ) / (72 * Real.pi * a ^ 3) < 2 / (3 * a ^ 3) := by
    have hc : (125 : ℝ) / (72 * Real.pi) < 2 / 3 := by
      apply (div_lt_iff₀ (mul_pos (by norm_num only) Real.pi_pos)).2
      linarith only [Real.pi_gt_three]
    simpa only [div_div] using div_lt_div_of_pos_right hc (pow_pos ha0 3)
  exact add_lt_add (add_lt_add_of_le_of_lt le_rfl h₂) h₃

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
