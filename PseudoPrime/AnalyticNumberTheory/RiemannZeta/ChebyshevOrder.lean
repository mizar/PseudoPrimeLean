/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevScale
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Comparison of leading coefficients on an entire half-line -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- A positive growth scale Q with a supporting slope d in the log
coordinate. The field grows says that Q tends to infinity. The field
slope bounds d times the coordinate and ensures positivity eventually.
The field support says that the exponentially damped Q is largest at
the point of support on a fixed half-line. These elementary conditions
are verified separately for each scale and contain no prime data. -/
structure PsiScale (Q d : ℝ → ℝ) : Prop where
  grows : Filter.Tendsto Q Filter.atTop Filter.atTop
  slope : ∀ᶠ L in Filter.atTop, 0 < d L ∧ d L * L ≤ 3
  support : ∃ T : ℝ, ∀ L ≥ T, ∀ u ≥ T, Q u * Real.exp (-(d L * u)) ≤ Q L * Real.exp (-(d L * L))

/-- For a property of reals that holds eventually, choose a cutoff
strictly larger than exp of e and obtain the assertion for every
real above that cutoff. This gives the requested inclusive endpoint. -/
private theorem psi_choose_cutoff {P : ℝ → Prop} (h : ∀ᶠ x in Filter.atTop, P x) :
    ∃ s : ℝ, Real.exp (Real.exp 1) < s ∧ ∀ x ≥ s, P x := by
  obtain ⟨b, hb⟩ := Filter.eventually_atTop.mp h
  obtain ⟨s, hs, ht⟩ :=
    ((Filter.eventually_gt_atTop (Real.exp (Real.exp 1))).and (Filter.eventually_ge_atTop b)).exists
  exact ⟨s, hs, fun x hx => hb x (ht.trans hx)⟩

/-- For any scale above, its slope at log x is eventually positive and
at most one half. Divide the slope constraint at log x at least six to
obtain the interval where the power comparison holds. -/
private theorem psi_slope_range {Q d : ℝ → ℝ} (hq : PsiScale Q d) :
    ∀ᶠ x in Filter.atTop, 0 < d (Real.log x) ∧ d (Real.log x) ≤ 1 / 2 := by
  apply Real.tendsto_log_atTop.eventually (p := fun L => 0 < d L ∧ d L ≤ 1 / 2)
  filter_upwards [hq.slope, Filter.eventually_ge_atTop (6 : ℝ)] with L hd hl
  exact ⟨hd.1, by linarith only [hd.2, mul_le_mul_of_nonneg_left hl hd.1.le]⟩

/-- If Q tends to infinity, the coefficient after passing from the
scaled test to the error approaches the original constant. Use the
reciprocal limits of Q and the square root to absorb both losses. -/
private theorem psi_coefficient_limit {Q : ℝ → ℝ} (ht : Filter.Tendsto Q Filter.atTop Filter.atTop)
    (C : ℝ) :
    Filter.Tendsto (fun x : ℝ => 1 / Q (Real.log x) + (1 + 1 / Real.sqrt x) * C) Filter.atTop
      (nhds C) := by
  have hf := (ht.comp Real.tendsto_log_atTop).inv_tendsto_atTop
  have hg := Real.tendsto_sqrt_atTop.inv_tendsto_atTop
  simpa only [one_div, Pi.inv_apply, Function.comp_apply, add_zero, one_mul, zero_add] using
    hf.add ((hg.const_add 1).mul_const C)

/-- The coefficient introduced by the finite correlation index tends
to the prescribed coefficient. The precision is log x, whose reciprocal
tends to zero, so continuity of the exponential gives the limit. -/
private theorem psi_depth_limit (C : ℝ) :
    Filter.Tendsto (fun x : ℝ => Real.exp (1 / Real.log x) * C) Filter.atTop (nhds C) := by
  have hf := Real.tendsto_log_atTop.inv_tendsto_atTop
  simpa only [one_div, Pi.inv_apply, Real.exp_zero, one_mul] using hf.rexp.mul_const C

/-- Suppose the scaled spectral bound is at most C times Q beyond a
fixed cutoff. Under RH the absolute psi error is at most D times the
square root times Q on an entire half-line, for every D larger than C.
Apply the pointwise bound and the limit of the two coefficient losses. -/
theorem psi_error_of_scale (hRH : RiemannHypothesis) {Q d : ℝ → ℝ} (hq : PsiScale Q d) {C D s : ℝ}
    (hd : C < D) (h : ∀ x ≥ s, psiScaleBound (d (Real.log x)) x ≤ C * Q (Real.log x)) :
    ∃ t : ℝ,
      Real.exp (Real.exp 1) < t ∧
        ∀ x ≥ t, |Chebyshev.psi x - x| ≤ D * Real.sqrt x * Q (Real.log x) := by
  have hQ := (hq.grows.comp Real.tendsto_log_atTop).eventually (Filter.eventually_gt_atTop 0)
  have hD := (psi_coefficient_limit hq.grows C).eventually_le_const hd
  apply psi_choose_cutoff
  filter_upwards [hQ, hD, psi_slope_range hq, Filter.eventually_ge_atTop s,
    Filter.eventually_ge_atTop (2 : ℝ)] with x hQx hDx ha hs hx
  change 0 < Q (Real.log x) at hQx
  have hr := Real.sqrt_pos.mpr (two_pos.trans_le hx)
  have hratio := add_nonneg zero_le_one (one_div_pos.mpr hr).le
  have h₁ :=
    (psi_error_scale hRH hx ha.1 ha.2).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left (h x hs) hratio) 1)
  have h₂ := mul_le_mul_of_nonneg_right hDx hQx.le
  rw [add_mul, div_mul_cancel₀ _ hQx.ne', mul_assoc] at h₂
  rw [mul_right_comm D, ← div_le_iff₀ hr]
  exact h₁.trans h₂

/-- Convert a large-x absolute error hypothesis at coefficient C into
a bound on every damped signal using a common cutoff. Choose this cutoff
to cover both the original range and the support interval for Q. -/
private theorem psi_scale_cutoff {Q d : ℝ → ℝ} (hq : PsiScale Q d) {s C : ℝ}
    (h : ∀ x ≥ s, |Chebyshev.psi x - x| ≤ C * Real.sqrt x * Q (Real.log x)) :
    ∃ b : ℝ,
      1 ≤ b ∧
        (∀ x ≥ b, |Chebyshev.psi x - x| / Real.sqrt x ≤ C * Q (Real.log x)) ∧
        ∀ L ≥ Real.log b,
          ∀ u ≥ Real.log b, Q u * Real.exp (-(d L * u)) ≤ Q L * Real.exp (-(d L * L)) := by
  obtain ⟨T, hT⟩ := hq.support
  obtain ⟨b, hb, hbs, hbt⟩ :=
    ((Filter.eventually_ge_atTop (1 : ℝ)).and
        ((Filter.eventually_ge_atTop s).and
          (Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop T)))).exists
  refine ⟨b, hb, ?_, fun L hl u hu => hT L (hbt.trans hl) u (hbt.trans hu)⟩
  intro x hx
  rw [div_le_iff₀ (Real.sqrt_pos.mpr (zero_lt_one.trans_le (hb.trans hx))), mul_right_comm C]
  exact h x (hbs.trans hx)

/-- If the absolute error is bounded by C times the square root times Q
on an entire half-line for positive C, then under RH the explicit
finite spectral estimate is bounded by D times Q on a half-line for
each D larger than C. The amplified prefix is eventually absorbed by
C times Q, and the finite depth multiplier tends to one. -/
theorem psi_scale_of_error (hRH : RiemannHypothesis) {Q d : ℝ → ℝ} (hq : PsiScale Q d) {C D s : ℝ}
    (hc : 0 < C) (hd : C < D)
    (h : ∀ x ≥ s, |Chebyshev.psi x - x| ≤ C * Real.sqrt x * Q (Real.log x)) :
    ∃ t : ℝ,
      Real.exp (Real.exp 1) < t ∧
        ∀ x ≥ t, psiScaleBound (d (Real.log x)) x ≤ D * Q (Real.log x) := by
  obtain ⟨b, hb, he, hw⟩ := psi_scale_cutoff hq h
  have ht := hq.grows.comp Real.tendsto_log_atTop
  have hlarge :=
    (ht.const_mul_atTop hc).eventually (Filter.eventually_ge_atTop (Real.exp 3 * psiInitialBound b))
  apply psi_choose_cutoff
  filter_upwards [Real.tendsto_log_atTop.eventually hq.slope,
    Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop (Real.log b)),
    ht.eventually (Filter.eventually_ge_atTop 0), hlarge, Filter.eventually_gt_atTop (1 : ℝ),
    (psi_depth_limit C).eventually_le_const hd] with x ha hb' hq' hh hx hD
  simp only [Function.comp_apply] at hh hq'
  have hlow :=
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ha.2)
          (zero_le_one.trans (psiInitialBound_one b))).trans
      hh
  refine (psiScaleBound_le hRH hx ha.1 hc.le hb he (hw (Real.log x) hb')).trans ?_
  rw [max_eq_right hlow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hD hq'

/-- For a scale Q with its specified slope d and a nonnegative
coefficient C, the full half-line bounds at every coefficient above C
are equivalent under RH for the normalized error and the explicit
finite spectral test. Use an intermediate coefficient in each direction.
At C equal to zero this compares exact little-o statements. -/
theorem psi_leading_iff_scale (hRH : RiemannHypothesis) {Q d : ℝ → ℝ} (hq : PsiScale Q d) {C : ℝ}
    (hc : 0 ≤ C) :
    (∀ D > C,
        ∃ s : ℝ,
          Real.exp (Real.exp 1) < s ∧
            ∀ x ≥ s, |Chebyshev.psi x - x| ≤ D * Real.sqrt x * Q (Real.log x)) ↔
      ∀ D > C,
        ∃ s : ℝ,
          Real.exp (Real.exp 1) < s ∧
            ∀ x ≥ s, psiScaleBound (d (Real.log x)) x ≤ D * Q (Real.log x) := by
  constructor
  · intro h D hd
    obtain ⟨K, hk, hkd⟩ := exists_between hd
    obtain ⟨_, _, he⟩ := h K hk
    exact psi_scale_of_error hRH hq (hc.trans_lt hk) hkd he
  · intro h D hd
    obtain ⟨K, hk, hkd⟩ := exists_between hd
    obtain ⟨_, _, he⟩ := h K hk
    exact psi_error_of_scale hRH hq hkd he

/-- For a scale Q and its slope d, under RH the existence of a positive
constant and an inclusive real cutoff for the error is equivalent to
the corresponding assertion for the finite spectral test. Apply the
two implications with a coefficient one larger than the given one. -/
theorem psi_growth_iff_scale (hRH : RiemannHypothesis) {Q d : ℝ → ℝ} (hq : PsiScale Q d) :
    (∃ C : ℝ,
        0 < C ∧
          ∃ s : ℝ,
            Real.exp (Real.exp 1) < s ∧
              ∀ x ≥ s, |Chebyshev.psi x - x| ≤ C * Real.sqrt x * Q (Real.log x)) ↔
      ∃ C : ℝ,
        0 < C ∧
          ∃ s : ℝ,
            Real.exp (Real.exp 1) < s ∧
              ∀ x ≥ s, psiScaleBound (d (Real.log x)) x ≤ C * Q (Real.log x) := by
  constructor
  · rintro ⟨C, hc, _, _, h⟩
    exact
      ⟨C + 1, add_pos hc one_pos, psi_scale_of_error hRH hq hc (lt_add_of_pos_right C one_pos) h⟩
  · rintro ⟨C, hc, _, _, h⟩
    exact ⟨C + 1, add_pos hc one_pos, psi_error_of_scale hRH hq (lt_add_of_pos_right C one_pos) h⟩

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
