/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevOrder
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Specific scales for the Chebyshev spectral test -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- For positive u and L the difference of logarithms is at most
the difference of the arguments divided by L. Apply the tangent bound
at one to u over L. This is the first step for all the scale tests. -/
theorem psi_log_difference {u L : ℝ} (hu : 0 < u) (hl : 0 < L) :
    Real.log u - Real.log L ≤ (u - L) / L := by
  rw [← Real.log_div hu.ne' hl.ne', sub_div, div_self hl.ne']
  exact Real.log_le_sub_one_of_pos (div_pos hu hl)

/-- If the log of a positive growth function lies below the affine
function with slope a through its value at L, the exponential damping
at slope a attains its upper bound there. Compare logarithms of the
two positive products. -/
theorem psi_log_support {u L a U V : ℝ} (hu : 0 < U) (hl : 0 < V)
    (h : Real.log U - Real.log V ≤ a * (u - L)) :
    U * Real.exp (-(a * u)) ≤ V * Real.exp (-(a * L)) := by
  rw [← Real.log_le_log_iff (mul_pos hu (Real.exp_pos _)) (mul_pos hl (Real.exp_pos _)),
    Real.log_mul hu.ne' (Real.exp_pos _).ne', Real.log_mul hl.ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp]
  linarith only [h]

/-- Every positive power at most three gives a scale with slope
the exponent divided by the logarithmic coordinate. Put the support
point in the positive half-line and use the logarithmic tangent bound. -/
theorem psiScale_power {p : ℝ} (hp : 0 < p) (hp' : p ≤ 3) :
    PsiScale (fun L => L ^ p) (fun L => p / L) := by
  refine ⟨tendsto_rpow_atTop hp, ?_, 1, ?_⟩
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with L hl
    exact ⟨div_pos hp hl, (div_mul_cancel₀ _ hl.ne').trans_le hp'⟩
  intro L hl u hu
  have hu0 := zero_lt_one.trans_le hu
  have hl0 := zero_lt_one.trans_le hl
  apply psi_log_support (Real.rpow_pos_of_pos hu0 p) (Real.rpow_pos_of_pos hl0 p)
  rw [Real.log_rpow hu0, Real.log_rpow hl0, ← mul_sub, div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (psi_log_difference hu0 hl0) hp.le

/-- The quadratic logarithmic scale has slope two over L. Rewrite its
real power as the natural square, so the leading coefficient criterion
has the same exponent as the two existing psi estimates. -/
theorem psiScale_square : PsiScale (fun L => L ^ 2) (fun L => 2 / L) := by
  simpa only [Real.rpow_two] using psiScale_power two_pos (by norm_num only : (2 : ℝ) ≤ 3)

/-- Under RH, a bound of order little-o of sqrt x times log squared
on all sufficiently large reals is equivalent to the little-o bound
on the finite spectral test at slope two over log x. Specialize the
leading coefficient comparison to the coefficient zero. -/
theorem psi_log_square_iff_scale (hRH : RiemannHypothesis) :
    (∀ ε : ℝ,
        0 < ε →
          ∃ s : ℝ,
            Real.exp (Real.exp 1) < s ∧
              ∀ x ≥ s, |Chebyshev.psi x - x| ≤ ε * Real.sqrt x * Real.log x ^ 2) ↔
      ∀ ε : ℝ,
        0 < ε →
          ∃ s : ℝ,
            Real.exp (Real.exp 1) < s ∧
              ∀ x ≥ s, psiScaleBound (2 / Real.log x) x ≤ ε * Real.log x ^ 2 := by
  exact psi_leading_iff_scale hRH psiScale_square le_rfl

/-- At L at least exp of e, both log L and log log L are at least
one. Take logarithms twice to ensure all later denominators are
positive and enable the estimates on the slopes. -/
private theorem psi_log_domain {L : ℝ} (hl : Real.exp (Real.exp 1) ≤ L) :
    0 < L ∧ 1 ≤ Real.log L ∧ 1 ≤ Real.log (Real.log L) := by
  have hl0 := (Real.exp_pos _).trans_le hl
  have hlog := (Real.le_log_iff_exp_le hl0).mpr hl
  have hone := (Real.one_le_exp_iff.mpr zero_le_one).trans hlog
  exact ⟨hl0, hone, (Real.le_log_iff_exp_le (zero_lt_one.trans_le hone)).mpr hlog⟩

/-- If a difference of two positive arguments is at most d times a
displacement, the difference of their logarithms is at most d divided
by the second argument times the same displacement. This composes
the supporting estimates without differentiating iterated logarithms. -/
private theorem psi_next_log {U V d z : ℝ} (hu : 0 < U) (hv : 0 < V) (h : U - V ≤ d * z) :
    Real.log U - Real.log V ≤ d / V * z := by
  rw [div_mul_eq_mul_div]
  exact (psi_log_difference hu hv).trans (div_le_div_of_nonneg_right h hv.le)

/-- For any real coordinate, dividing a positive slope by a
quantity at least one preserves positivity and the bound on its
product with the coordinate. Use this at each logarithm. -/
private theorem psi_next_slope {d L v : ℝ} (hv : 1 ≤ v) (hd : 0 < d ∧ d * L ≤ 1) :
    0 < d / v ∧ d / v * L ≤ 1 := by
  refine ⟨div_pos hd.1 (zero_lt_one.trans_le hv), ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ (zero_lt_one.trans_le hv), one_mul]
  exact hd.2.trans hv

/-- At a positive L, the first slope is its reciprocal. Its product
with L is exactly one. This starts the three logarithmic divisions. -/
private theorem psi_first_slope {L : ℝ} (hl : 0 < L) : 0 < 1 / L ∧ 1 / L * L ≤ 1 := by
  exact ⟨one_div_pos.mpr hl, (div_mul_cancel₀ _ hl.ne').le⟩

/-- For log coordinates L and u above the common cutoff, the difference
of log log values is bounded by the supporting slope at L times u minus L.
Apply the first two logarithmic inequalities. -/
private theorem psi_double_tangent {L u : ℝ} (hl : Real.exp (Real.exp 1) ≤ L)
    (hu : Real.exp (Real.exp 1) ≤ u) :
    Real.log (Real.log u) - Real.log (Real.log L) ≤ 1 / L / Real.log L * (u - L) := by
  obtain ⟨hl0, hl1, _⟩ := psi_log_domain hl
  obtain ⟨hu0, hu1, _⟩ := psi_log_domain hu
  apply psi_next_log (zero_lt_one.trans_le hu1) (zero_lt_one.trans_le hl1)
  rw [div_mul_eq_mul_div, one_mul]
  exact psi_log_difference hu0 hl0

/-- The logarithmic derivative of log log L, written as successive
divisions to exhibit the positive denominators in the proof. At
L equal to log x it controls the triple logarithm of x. -/
noncomputable def psiIterSlope (L : ℝ) : ℝ :=
  1 / L / Real.log L / Real.log (Real.log L)

/-- At L at least exp of e, the slope for the iterated logarithm is
positive and its product with L is at most one. Divide successively
by log L and log log L. -/
private theorem psi_iter_slope {L : ℝ} (hl : Real.exp (Real.exp 1) ≤ L) :
    0 < psiIterSlope L ∧ psiIterSlope L * L ≤ 1 := by
  obtain ⟨hl0, hl1, hl2⟩ := psi_log_domain hl
  exact psi_next_slope hl2 (psi_next_slope hl1 (psi_first_slope hl0))

/-- For log coordinates L and u above the cutoff, the logarithm of
the squared iterated logarithm is bounded by its tangent at L. Take
one further logarithm and then multiply the result by two. -/
private theorem psi_triple_tangent {L u : ℝ} (hl : Real.exp (Real.exp 1) ≤ L)
    (hu : Real.exp (Real.exp 1) ≤ u) :
    Real.log (Real.log (Real.log u) ^ 2) - Real.log (Real.log (Real.log L) ^ 2) ≤
      2 * psiIterSlope L * (u - L) := by
  have h :=
    psi_next_log (zero_lt_one.trans_le (psi_log_domain hu).2.2)
      (zero_lt_one.trans_le (psi_log_domain hl).2.2) (psi_double_tangent hl hu)
  rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat, ← mul_sub, mul_assoc]
  exact mul_le_mul_of_nonneg_left h zero_le_two

/-- The square of log log L has the required growth and support
properties for the slope twice the logarithmic derivative of log
log L. Use divergence of the successive logarithms and the tangent
inequality to obtain the triple-logarithm scale. -/
theorem psiScale_triple :
    PsiScale (fun L => Real.log (Real.log L) ^ 2) (fun L => 2 * psiIterSlope L) := by
  refine ⟨?_, ?_, Real.exp (Real.exp 1), ?_⟩
  · exact
      (Filter.tendsto_pow_atTop (n := 2) two_ne_zero).comp
        (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
  · filter_upwards [Filter.eventually_ge_atTop (Real.exp (Real.exp 1))] with L hl
    obtain ⟨hd, hm⟩ := psi_iter_slope hl
    exact ⟨mul_pos two_pos hd, by linarith only [hm]⟩
  intro L hl u hu
  exact
    psi_log_support (pow_pos (zero_lt_one.trans_le (psi_log_domain hu).2.2) 2)
      (pow_pos (zero_lt_one.trans_le (psi_log_domain hl).2.2) 2) (psi_triple_tangent hl hu)

/-- Under RH the pointwise triple-logarithm square bound for all real
x above one cutoff is equivalent to the same growth bound on the
finite spectral test with its explicit slope. Apply the general growth
comparison with the verified triple-logarithm scale. -/
theorem psi_triple_iff_scale (hRH : RiemannHypothesis) :
    (∃ C : ℝ,
        0 < C ∧
          ∃ s : ℝ,
            Real.exp (Real.exp 1) < s ∧
              ∀ x ≥ s,
                |Chebyshev.psi x - x| ≤ C * Real.sqrt x * Real.log (Real.log (Real.log x)) ^ 2) ↔
      ∃ C : ℝ,
        0 < C ∧
          ∃ s : ℝ,
            Real.exp (Real.exp 1) < s ∧
              ∀ x ≥ s,
                psiScaleBound (2 * psiIterSlope (Real.log x)) x ≤
                  C * Real.log (Real.log (Real.log x)) ^ 2 := by
  exact psi_growth_iff_scale hRH psiScale_triple

/-- For the nonnegative iterated logarithm v, take one plus log of
one plus v. Its square root is the extra factor in the scale just
above the triple-logarithm square. -/
noncomputable def psiSlowFactor (v : ℝ) : ℝ :=
  1 + Real.log (1 + v)

/-- Multiply the square of the real input v by the square root of
the slow factor. Evaluated at log log log x this defines the relaxed
target for the error divided by the square root. -/
noncomputable def psiSlowRate (v : ℝ) : ℝ :=
  v ^ 2 * Real.sqrt (psiSlowFactor v)

/-- For log coordinate L the logarithmic derivative of the slow
factor is the derivative of log log L divided successively by one
plus log log L and by the slow factor itself. This gives the slope
contribution of the square root after division by two. -/
noncomputable def psiSlowSlope (L : ℝ) : ℝ :=
  1 / L / Real.log L / (1 + Real.log (Real.log L)) / psiSlowFactor (Real.log (Real.log L))

/-- For v at least one, both the shifted argument and the slow
factor are at least one. Apply nonnegativity of the logarithm to
obtain the second assertion. -/
private theorem psi_slow_one {v : ℝ} (hv : 1 ≤ v) : 1 ≤ 1 + v ∧ 1 ≤ psiSlowFactor v := by
  have h := le_add_of_nonneg_right (a := (1 : ℝ)) (zero_le_one.trans hv)
  exact ⟨h, le_add_of_nonneg_right (Real.log_nonneg h)⟩

/-- The slope contribution from the extra factor is positive and
its product with the coordinate is at most one above the common
cutoff. All three divisors after L are at least one. -/
private theorem psi_slow_slope {L : ℝ} (hl : Real.exp (Real.exp 1) ≤ L) :
    0 < psiSlowSlope L ∧ psiSlowSlope L * L ≤ 1 := by
  obtain ⟨hl0, hl1, hl2⟩ := psi_log_domain hl
  obtain ⟨h₁, h₂⟩ := psi_slow_one hl2
  exact psi_next_slope h₂ (psi_next_slope h₁ (psi_next_slope hl1 (psi_first_slope hl0)))

/-- The log of the slow factor has an affine upper bound at each
support point above the cutoff. Adding one leaves a difference
unchanged, so the logarithmic inequality applies twice more. -/
private theorem psi_slow_tangent {L u : ℝ} (hl : Real.exp (Real.exp 1) ≤ L)
    (hu : Real.exp (Real.exp 1) ≤ u) :
    Real.log (psiSlowFactor (Real.log (Real.log u))) -
        Real.log (psiSlowFactor (Real.log (Real.log L))) ≤
      psiSlowSlope L * (u - L) := by
  obtain ⟨hl1, hl2⟩ := psi_slow_one (psi_log_domain hl).2.2
  obtain ⟨hu1, hu2⟩ := psi_slow_one (psi_log_domain hu).2.2
  unfold psiSlowSlope
  apply psi_next_log (zero_lt_one.trans_le hu2) (zero_lt_one.trans_le hl2)
  rw [psiSlowFactor, psiSlowFactor, add_sub_add_left_eq_sub]
  apply psi_next_log (zero_lt_one.trans_le hu1) (zero_lt_one.trans_le hl1)
  rw [add_sub_add_left_eq_sub]
  exact psi_double_tangent hl hu

/-- The full logarithmic slope for the relaxed target at L is twice
the slope of the iterated logarithm plus half the slope of the extra
factor. This is the line used to test the relaxed target. -/
noncomputable def psiSlowLine (L : ℝ) : ℝ :=
  2 * psiIterSlope L + psiSlowSlope L / 2

/-- For v at least one the log of the relaxed target splits into the
log of the squared input plus half the log of the extra factor. Both
factors are positive, so the logarithmic identities apply directly. -/
private theorem psi_slow_log {v : ℝ} (hv : 1 ≤ v) :
    0 < psiSlowRate v ∧
      Real.log (psiSlowRate v) = Real.log (v ^ 2) + Real.log (psiSlowFactor v) / 2 := by
  have hp := pow_pos (zero_lt_one.trans_le hv) 2
  have hq := zero_lt_one.trans_le (psi_slow_one hv).2
  refine ⟨mul_pos hp (Real.sqrt_pos.mpr hq), ?_⟩
  rw [psiSlowRate, Real.log_mul hp.ne' (Real.sqrt_pos.mpr hq).ne', Real.log_sqrt hq.le]

/-- The extra multiplier at log log L tends to infinity. Compose the
divergent logarithms, additions of one and the square root to see that
the relaxed target permits a strictly larger order. -/
theorem psiSlowFactor_tendsto :
    Filter.Tendsto (fun L : ℝ => Real.sqrt (psiSlowFactor (Real.log (Real.log L)))) Filter.atTop
      Filter.atTop := by
  have hh := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have ho := tendsto_const_nhds (x := (1 : ℝ)) (f := (Filter.atTop : Filter ℝ))
  exact Real.tendsto_sqrt_atTop.comp (ho.add_atTop (Real.tendsto_log_atTop.comp (ho.add_atTop hh)))

/-- Multiplying the triple-logarithm square by the square root of the
extra factor again gives a scale. Combine the two logarithmic supporting
estimates, the two slope bounds and the two growth limits. -/
theorem psiScale_slow : PsiScale (fun L => psiSlowRate (Real.log (Real.log L))) psiSlowLine := by
  refine
    ⟨psiScale_triple.grows.atTop_mul_atTop₀ psiSlowFactor_tendsto, ?_, Real.exp (Real.exp 1), ?_⟩
  · filter_upwards [Filter.eventually_ge_atTop (Real.exp (Real.exp 1))] with L hl
    obtain ⟨hd, hm⟩ := psi_iter_slope hl
    obtain ⟨hd', hm'⟩ := psi_slow_slope hl
    unfold psiSlowLine
    exact ⟨add_pos (mul_pos two_pos hd) (half_pos hd'), by linarith only [hm, hm']⟩
  intro L hl u hu
  obtain ⟨hp, he⟩ := psi_slow_log (psi_log_domain hu).2.2
  obtain ⟨hp', he'⟩ := psi_slow_log (psi_log_domain hl).2.2
  apply psi_log_support hp hp'
  rw [he, he', psiSlowLine]
  linarith only [psi_triple_tangent hl hu, psi_slow_tangent hl hu]

/-- Under RH, the eventual pointwise bound at the triple-logarithm
square times the square root of one plus log of one plus the triple
logarithm is equivalent to the corresponding finite spectral estimate
at the stated slope. Apply the growth comparison for the relaxed scale. -/
theorem psi_slow_iff_scale (hRH : RiemannHypothesis) :
    (∃ C : ℝ,
        0 < C ∧
          ∃ s : ℝ,
            Real.exp (Real.exp 1) < s ∧
              ∀ x ≥ s,
                |Chebyshev.psi x - x| ≤
                  C * Real.sqrt x * psiSlowRate (Real.log (Real.log (Real.log x)))) ↔
      ∃ C : ℝ,
        0 < C ∧
          ∃ s : ℝ,
            Real.exp (Real.exp 1) < s ∧
              ∀ x ≥ s,
                psiScaleBound (psiSlowLine (Real.log x)) x ≤
                  C * psiSlowRate (Real.log (Real.log (Real.log x))) := by
  exact psi_growth_iff_scale hRH psiScale_slow

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
