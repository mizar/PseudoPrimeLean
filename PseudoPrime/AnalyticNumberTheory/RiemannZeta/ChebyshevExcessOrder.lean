/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevExcessTail
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevLogSaving
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Equivalent growth and leading coefficients on one fixed line -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- On a ray where the supporting exponential for Q is valid, the
ratio between values of Q at t and L is controlled from above by
the exponential of d L times the difference. Multiply the support
inequality by the inverse damping factor without dividing by Q. -/
private theorem psi_rate_compare {Q d : ℝ → ℝ} {L t : ℝ}
    (h : Q t * Real.exp (-(d L * t)) ≤ Q L * Real.exp (-(d L * L))) :
    Q t ≤ Real.exp (d L * (t - L)) * Q L := by
  have he := mul_le_mul_of_nonneg_right h (Real.exp_pos (d L * t)).le
  rw [mul_assoc, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, ← Real.exp_add,
    show -(d L * L) + d L * t = d L * (t - L) by ring, mul_comm] at he
  exact he

/-- Every supported growing rate is positive and nondecreasing on
some ray. At two ordered points evaluate the exponential support at
the larger one. A nonpositive exponent bounds the multiplier by one. -/
theorem psiRate_mono {Q d : ℝ → ℝ} (hq : PsiScale Q d) :
    ∃ T : ℝ, (∀ t ≥ T, 0 < Q t) ∧ MonotoneOn Q (Set.Ici T) := by
  obtain ⟨a, ha⟩ := hq.support
  obtain ⟨T, ht⟩ :=
    Filter.eventually_atTop.mp
      ((Filter.eventually_ge_atTop a).and
        ((hq.grows.eventually (Filter.eventually_gt_atTop 0)).and hq.slope))
  refine ⟨T, fun _ h => (ht _ h).2.1, ?_⟩
  intro u hu t ht' hut
  have hh := ht t ht'
  have he := psi_rate_compare (Q := Q) (d := d) (ha t hh.1 u (ht u hu).1)
  have hn := mul_nonpos_of_nonneg_of_nonpos hh.2.2.1.le (sub_nonpos.mpr hut)
  exact he.trans (mul_le_of_le_one_left hh.2.1.le (Real.exp_le_one_iff.mpr hn))

/-- Suppose the absolute psi error is bounded by C times the square
root times Q on a half-line, with C nonnegative. For any supported
growing rate the secant density at the same coefficient is integrable
on a half-line. Use eventual monotonicity to make it identically zero. -/
theorem psi_density_of_error {Q d : ℝ → ℝ} (hq : PsiScale Q d) {s C : ℝ} (hc : 0 ≤ C)
    (h : ∀ x ≥ s, |Chebyshev.psi x - x| ≤ C * Real.sqrt x * Q (Real.log x)) :
    ∃ a : ℝ, 1 ≤ a ∧ MeasureTheory.IntegrableOn (psiExcessDensity Q C) (Set.Ici a) := by
  obtain ⟨T, _, hm⟩ := psiRate_mono hq
  let a := max 1 (max s (Real.exp T))
  have ha : 1 ≤ a := le_max_left _ _
  have ha0 := zero_lt_one.trans_le ha
  have ht : ∀ v ≥ a, s ≤ v ^ 2 ∧ T ≤ Real.log (v ^ 2) := by
    intro v hv
    have hv0 := ha0.trans_le hv
    have he : max s (Real.exp T) ≤ v ^ 2 :=
      ((le_max_right _ _).trans hv).trans (le_self_pow₀ (ha.trans hv) (by decide +kernel))
    exact
      ⟨(le_max_left _ _).trans he,
        (Real.le_log_iff_exp_le (pow_pos hv0 2)).mpr ((le_max_right _ _).trans he)⟩
  refine ⟨a, ha, psiExcessDensity_integrable ha0 hc ?_ ?_⟩
  · intro u hu v hv huv
    have hu0 := ha0.trans_le hu
    exact
      hm (ht _ hu).2 (ht _ hv).2 (Real.log_le_log (pow_pos hu0 2) (pow_le_pow_left₀ hu0.le huv 2))
  intro t hat
  have ht0 := ha0.trans_le hat
  rw [psiSquareSlope_abs ht0, div_le_iff₀ (Real.sqrt_pos.mpr (pow_pos ht0 2)), mul_right_comm C]
  exact h _ (ht t hat).1

/-- If u is at least four, then the squared right endpoints of
the unit secants used at u are at most four times u squared.
The lower bound by v permits using the same eventual cutoff. -/
private theorem psi_rate_window {u v : ℝ} (hu : 4 ≤ u) (hv : v ∈ Set.Icc (u / 4) (3 * u / 2)) :
    Real.log v ≤ Real.log ((v + 1) ^ 2) ∧
      Real.log ((v + 1) ^ 2) ≤ Real.log 4 + Real.log (u ^ 2) := by
  have hv1 : 1 ≤ v := by linarith only [hu, hv.1]
  have hv0 := zero_lt_one.trans_le hv1
  have hu0 : 0 < u := by linarith only [hu]
  have he : v + 1 ≤ 2 * u := by linarith only [hv.2, hu]
  have hs := pow_le_pow_left₀ (add_pos hv0 zero_lt_one).le he 2
  rw [← Real.log_mul (by norm_num only : (4 : ℝ) ≠ 0) (pow_pos hu0 2).ne']
  exact
    ⟨Real.log_le_log hv0 (by nlinarith only [hv1]),
      Real.log_le_log (pow_pos (add_pos hv0 zero_lt_one) 2) (by linarith only [hs])⟩

/-- For every large enough real x, endpoint rates throughout the
integration interval are positive and at most Q at log x times an
exponential factor. Use the support with slope d and the bound
four x on the largest squared endpoint. -/
private theorem psi_rate_eventually {Q d : ℝ → ℝ} (hq : PsiScale Q d) :
    ∀ᶠ x : ℝ in Filter.atTop,
      ∀ v ∈ Set.Icc (Real.sqrt x / 4) (3 * Real.sqrt x / 2),
        0 < Q (Real.log ((v + 1) ^ 2)) ∧
          Q (Real.log ((v + 1) ^ 2)) ≤ Real.exp (d (Real.log x) * Real.log 4) * Q (Real.log x) := by
  obtain ⟨T, ht⟩ := hq.support
  obtain ⟨S, hp⟩ :=
    Filter.eventually_atTop.mp
      ((Filter.eventually_ge_atTop T).and (hq.grows.eventually (Filter.eventually_gt_atTop 0)))
  have hf := Real.tendsto_sqrt_atTop.atTop_div_const (by norm_num only : (0 : ℝ) < 4)
  filter_upwards [Real.tendsto_log_atTop.eventually hq.slope,
    Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop S),
    Real.tendsto_sqrt_atTop.eventually (Filter.eventually_ge_atTop 4),
    (Real.tendsto_log_atTop.comp hf).eventually (Filter.eventually_ge_atTop S),
    Filter.eventually_ge_atTop (0 : ℝ)] with x hd hs hu hw hx
  intro v hv
  obtain ⟨hl, hr⟩ := psi_rate_window hu hv
  rw [Real.sq_sqrt hx] at hr
  have hv0 : 0 < Real.sqrt x / 4 := by linarith only [hu]
  obtain ⟨htv, hv'⟩ := hp _ ((hw.trans (Real.log_le_log hv0 hv.1)).trans hl)
  have h := hp (Real.log x) hs
  have he := psi_rate_compare (Q := Q) (d := d) (ht _ h.1 _ htv)
  exact
    ⟨hv',
      he.trans
        (mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr hr) hd.1.le))
          h.2.le)⟩

/-- For a supported growing scale the supporting slope tends to zero.
It lies eventually between zero and three divided by the coordinate.
Consequently a bounded displacement in the log coordinate costs a
factor tending to one. -/
theorem psiRate_slope_limit {Q d : ℝ → ℝ} (hq : PsiScale Q d) :
    Filter.Tendsto d Filter.atTop (nhds 0) := by
  refine
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := (3 : ℝ))).div_atTop Filter.tendsto_id)
      (hq.slope.mono fun _ h => h.1.le) ?_
  filter_upwards [hq.slope, Filter.eventually_gt_atTop (0 : ℝ)] with t hd ht
  exact (le_div_iff₀ ht).mpr hd.2

/-- Suppose the weighted secant density at coefficient C is integrable
on some ray. Then the coefficient from the upper estimate tends to C
and the associated integrals converge for all sufficiently large x.
The initial additive constant vanishes after division by Q. -/
private theorem psi_density_limit {Q d : ℝ → ℝ} (hq : PsiScale Q d) {C a : ℝ}
    (hi : MeasureTheory.IntegrableOn (psiExcessDensity Q C) (Set.Ici a)) :
    Filter.Tendsto
      (fun x : ℝ =>
        211 / 200 / Q (Real.log x) +
          (C + psiExcessTail Q C (Real.sqrt x / 4)) * Real.exp (d (Real.log x) * Real.log 4))
      Filter.atTop (nhds C) := by
  have hh := (psiExcessTail_limit hi).2
  have he := (((psiRate_slope_limit hq).comp Real.tendsto_log_atTop).mul_const (Real.log 4)).rexp
  have hr :=
    (tendsto_const_nhds (x := (211 / 200 : ℝ))).div_atTop (hq.grows.comp Real.tendsto_log_atTop)
  simpa only [Function.comp_apply, zero_mul, Real.exp_zero, add_zero, mul_one, zero_add] using
    hr.add ((hh.const_add C).mul he)

/-- For any supported growth rate, integrability of the density at C
implies the pointwise Chebyshev inequality at every D larger than C,
with one inclusive cutoff above exp of e. Apply the local tail bound
where the coefficient is at most D and the denominator is positive. -/
theorem psi_error_of_density {Q d : ℝ → ℝ} (hq : PsiScale Q d) {C D a : ℝ} (hc : 0 ≤ C) (hd : C < D)
    (hi : MeasureTheory.IntegrableOn (psiExcessDensity Q C) (Set.Ici a)) :
    ∃ s : ℝ,
      Real.exp (Real.exp 1) < s ∧
        ∀ x ≥ s, |Chebyshev.psi x - x| ≤ D * Real.sqrt x * Q (Real.log x) := by
  have hh := (psi_density_limit hq hi).eventually_le_const hd
  have hp := (hq.grows.comp Real.tendsto_log_atTop).eventually (Filter.eventually_gt_atTop 0)
  suffices
    ∀ᶠ x : ℝ in Filter.atTop,
      Real.exp (Real.exp 1) < x ∧ |Chebyshev.psi x - x| ≤ D * Real.sqrt x * Q (Real.log x)
    by
    obtain ⟨s, hs⟩ := Filter.eventually_atTop.mp this
    exact ⟨s, (hs s le_rfl).1, fun x hx => (hs x hx).2⟩
  filter_upwards [hh, hp, (psiExcessTail_limit hi).1, psi_rate_eventually hq,
    Real.tendsto_sqrt_atTop.eventually (Filter.eventually_ge_atTop 4),
    Filter.eventually_gt_atTop (Real.exp (Real.exp 1))] with x hdx hpx hit hv hu hx
  refine ⟨hx, ?_⟩
  change 0 < Q (Real.log x) at hpx
  have hx0 := (Real.exp_pos _).trans hx
  have he := psi_error_excess_tail hu hc (mul_nonneg (Real.exp_pos _).le hpx.le) hv hit
  rw [Real.sq_sqrt hx0.le] at he
  have h := mul_le_mul_of_nonneg_right hdx hpx.le
  rw [add_mul, div_mul_cancel₀ _ hpx.ne', mul_assoc] at h
  rw [mul_right_comm D, ← div_le_iff₀ (Real.sqrt_pos.mpr hx0)]
  exact he.trans h

/-- For each nonnegative C, the pointwise Chebyshev bounds on rays
at every D above C are equivalent to integrability of the densities
at all such D. Use the same threshold in the forward direction and
an intermediate threshold in the reverse direction. No RH is required. -/
theorem psi_leading_iff_density {Q d : ℝ → ℝ} (hq : PsiScale Q d) {C : ℝ} (hc : 0 ≤ C) :
    (∀ D > C,
        ∃ s : ℝ,
          Real.exp (Real.exp 1) < s ∧
            ∀ x ≥ s, |Chebyshev.psi x - x| ≤ D * Real.sqrt x * Q (Real.log x)) ↔
      ∀ D > C, ∃ a : ℝ, 1 ≤ a ∧ MeasureTheory.IntegrableOn (psiExcessDensity Q D) (Set.Ici a) := by
  constructor
  · intro h D hd
    obtain ⟨_, _, he⟩ := h D hd
    exact psi_density_of_error hq (hc.trans hd.le) he
  · intro h D hd
    obtain ⟨K, hk, hkd⟩ := exists_between hd
    obtain ⟨_, _, hi⟩ := h K hk
    exact psi_error_of_density hq (hc.trans hk.le) hkd hi

/-- For every supported rate Q the pointwise Chebyshev inequality
on some half-line with some positive coefficient is equivalent to
integrability of a single secant density. In the reverse implication
add one to the coefficient so that the tail loss is absorbed. -/
theorem psi_growth_iff_density {Q d : ℝ → ℝ} (hq : PsiScale Q d) :
    (∃ C : ℝ,
        0 < C ∧
          ∃ s : ℝ,
            Real.exp (Real.exp 1) < s ∧
              ∀ x ≥ s, |Chebyshev.psi x - x| ≤ C * Real.sqrt x * Q (Real.log x)) ↔
      ∃ C : ℝ,
        0 < C ∧ ∃ a : ℝ, 1 ≤ a ∧ MeasureTheory.IntegrableOn (psiExcessDensity Q C) (Set.Ici a) := by
  constructor
  · rintro ⟨C, hc, _, _, he⟩
    exact ⟨C, hc, psi_density_of_error hq hc.le he⟩
  · rintro ⟨C, hc, _, _, hi⟩
    exact
      ⟨C + 1, add_pos hc one_pos, psi_error_of_density hq hc.le (lt_add_of_pos_right C one_pos) hi⟩

/-- Improving the order of both logarithmic-square estimates is
equivalent to integrability at every positive threshold for the square
rate. Specialize the leading-coefficient result at zero. -/
theorem psi_log_square_iff_density :
    (∀ ε : ℝ,
        0 < ε →
          ∃ s : ℝ,
            Real.exp (Real.exp 1) < s ∧
              ∀ x ≥ s, |Chebyshev.psi x - x| ≤ ε * Real.sqrt x * Real.log x ^ 2) ↔
      ∀ ε : ℝ,
        0 < ε →
          ∃ a : ℝ,
            1 ≤ a ∧
              MeasureTheory.IntegrableOn (psiExcessDensity (fun L => L ^ 2) ε) (Set.Ici a) := by
  exact psi_leading_iff_density psiScale_square (le_refl 0)

/-- Saving a factor of log log x on an entire ray is equivalent
to integrability at one positive threshold for the corresponding
rate. Use the elementary supporting slope for that rate. -/
theorem psi_log_saving_iff_density :
    (∃ C : ℝ,
        0 < C ∧
          ∃ s : ℝ,
            Real.exp (Real.exp 1) < s ∧
              ∀ x ≥ s,
                |Chebyshev.psi x - x| ≤
                  C * Real.sqrt x * (Real.log x ^ 2 / Real.log (Real.log x))) ↔
      ∃ C : ℝ,
        0 < C ∧
          ∃ a : ℝ,
            1 ≤ a ∧
              MeasureTheory.IntegrableOn (psiExcessDensity (fun L => L ^ 2 / Real.log L) C)
                (Set.Ici a) := by
  exact psi_growth_iff_density psiScale_log_saving

/-- The pointwise triple-logarithm-square bound with some positive
constant is equivalent to integrability of one weighted secant
excess on a ray. Use the iterated-logarithm support. -/
theorem psi_triple_iff_density :
    (∃ C : ℝ,
        0 < C ∧
          ∃ s : ℝ,
            Real.exp (Real.exp 1) < s ∧
              ∀ x ≥ s,
                |Chebyshev.psi x - x| ≤ C * Real.sqrt x * Real.log (Real.log (Real.log x)) ^ 2) ↔
      ∃ C : ℝ,
        0 < C ∧
          ∃ a : ℝ,
            1 ≤ a ∧
              MeasureTheory.IntegrableOn (psiExcessDensity (fun L => Real.log (Real.log L) ^ 2) C)
                (Set.Ici a) := by
  exact psi_growth_iff_density psiScale_triple

/-- Allowing the slowly growing square-root logarithmic factor in
the triple-logarithm bound is equivalent to convergence at some
positive threshold for the enlarged rate. Apply its support theorem. -/
theorem psi_slow_iff_density :
    (∃ C : ℝ,
        0 < C ∧
          ∃ s : ℝ,
            Real.exp (Real.exp 1) < s ∧
              ∀ x ≥ s,
                |Chebyshev.psi x - x| ≤
                  C * Real.sqrt x * psiSlowRate (Real.log (Real.log (Real.log x)))) ↔
      ∃ C : ℝ,
        0 < C ∧
          ∃ a : ℝ,
            1 ≤ a ∧
              MeasureTheory.IntegrableOn
                (psiExcessDensity (fun L => psiSlowRate (Real.log (Real.log L))) C)
                (Set.Ici a) := by
  exact psi_growth_iff_density psiScale_slow

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
