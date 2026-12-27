/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.CenteredMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integrals of centered averages with a common error or compact support -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- When F is complex valued and integrable on [−r,r] for r positive,
a uniform bound on its distance from B is also a bound on the distance
of its average from B. Subtract B before taking norms. -/
private theorem average_close {F : ℝ → ℂ} {B : ℂ} {r d : ℝ} (hr : 0 < r)
    (hi : IntervalIntegrable F MeasureTheory.volume (-r) r)
    (hd : ∀ s ∈ Set.Icc (-r) r, ‖F s - B‖ ≤ d) : ‖(2 * r)⁻¹ • (∫ s in (-r)..r, F s) - B‖ ≤ d := by
  have hp : 0 < 2 * r := mul_pos zero_lt_two hr
  have he : r - -r = 2 * r := by ring
  have h : ∀ s ∈ Set.uIoc (-r) r, ‖F s - B‖ ≤ d := by
    rw [Set.uIoc_of_le (neg_le_self hr.le)]
    exact fun s hs => hd s (Set.Ioc_subset_Icc_self hs)
  have hn := intervalIntegral.norm_integral_le_of_norm_le_const h
  have hk := intervalIntegral.integral_sub hi (intervalIntegrable_const (c := B))
  rw [intervalIntegral.integral_const, he] at hk
  rw [← inv_smul_smul₀ hp.ne' B, ← smul_sub, ← hk, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hp), inv_mul_le_iff₀ hp, mul_comm]
  rw [he, abs_of_pos hp] at hn
  exact hn

/-- For locally interval integrable f and positive r, suppose each
integral over [p+s,q+s], with |s| ≤ r, has distance at most d from B.
The integral of the centered mean over [p,q] has the same bound.
Pass to the continuous function of the shift, then average. -/
theorem integral_centeredMean_close {f : ℝ → ℂ} {B : ℂ} {p q r d : ℝ} (hr : 0 < r)
    (hf : ∀ a b, IntervalIntegrable f MeasureTheory.volume a b)
    (hd : ∀ s ∈ Set.Icc (-r) r, ‖(∫ u in p + s..q + s, f u) - B‖ ≤ d) :
    ‖(∫ t in p..q, centeredMean r f t) - B‖ ≤ d := by
  rw [integral_centeredMean hf]
  apply average_close hr _ hd
  have hc := intervalIntegral.continuous_primitive hf 0
  have hh : Continuous (fun s : ℝ => (∫ u in (0 : ℝ)..q + s, f u) - ∫ u in (0 : ℝ)..p + s, f u) :=
    (hc.comp (continuous_const.add continuous_id)).sub
      (hc.comp (continuous_const.add continuous_id))
  simp only [intervalIntegral.integral_interval_sub_left (hf 0 _) (hf 0 _)] at hh
  exact hh.intervalIntegrable (-r) r

/-- Suppose a complex function f vanishes off [a,b].
For any s between −r and r, the enlarged translated interval contains
the support. Its integral is the full integral, including endpoint cases. -/
private theorem integral_enlarged_eq {f : ℝ → ℂ} {a b r s : ℝ} (hab : a ≤ b)
    (hz : ∀ t, t ∉ Set.Icc a b → f t = 0) (hs : s ∈ Set.Icc (-r) r) :
    (∫ u in a - r + s..b + r + s, f u) = ∫ u, f u := by
  have ha : a - r + s ≤ a := by linarith only [hs.2]
  have hb : b ≤ b + r + s := by linarith only [hs.1]
  rw [intervalIntegral.integral_of_le (ha.trans (hab.trans hb)), ←
    MeasureTheory.integral_Icc_eq_integral_Ioc]
  exact
    MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht =>
      hz t fun h => ht (Set.Icc_subset_Icc ha hb h)

/-- Let f be locally interval integrable and zero off [a,b], where a ≤ b.
At every positive radius r the integral of the centered mean on
[a−r,b+r] equals the integral of f on the real line. All shifts in the
exchange identity give the same integral. This preserves the amplitude
in the subsequent weighted square bound. -/
theorem integral_centeredMean_of_support {f : ℝ → ℂ} {a b r : ℝ} (hr : 0 < r) (hab : a ≤ b)
    (hf : ∀ p q, IntervalIntegrable f MeasureTheory.volume p q)
    (hz : ∀ t, t ∉ Set.Icc a b → f t = 0) :
    (∫ t in a - r..b + r, centeredMean r f t) = ∫ t, f t := by
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  apply integral_centeredMean_close hr hf
  intro s hs
  rw [integral_enlarged_eq hab hz hs, sub_self, norm_zero]

end PseudoPrime.Analysis
