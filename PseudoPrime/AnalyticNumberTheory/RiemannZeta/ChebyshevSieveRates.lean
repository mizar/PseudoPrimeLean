/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevSieve
import PseudoPrime.AnalyticNumberTheory.Arithmetic.ChebyshevRHError
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Explicit and limiting coefficients for the square-coordinate sieve -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- A relative error bound with coefficient ε on the ray from a
squared gives the two rates 2 + ε and 6 + ε. Divide by each
positive lower coordinate to use the interval sieve. -/
theorem psi_sieve_bounds_relative {a ε : ℝ} (ha : 0 < a) (hl : 43 ≤ Real.log (a ^ 2)) (he : 0 ≤ ε)
    (hr : ∀ t ≥ a ^ 2, |Chebyshev.psi t - t| ≤ ε * t) :
    PsiSlopeBounds a (2 + ε) (6 + ε) (psiSieveLoss (Real.log (a ^ 2)) / ((2 + ε) + (6 + ε))) := by
  apply
    psi_sieve_bounds ha hl (le_add_of_nonneg_right he) (le_add_of_nonneg_right he)
      (add_le_add_left (by norm_num only) ε)
  intro v hv
  have hv0 := ha.trans_le hv
  have ht := abs_le.mp (hr _ (pow_le_pow_left₀ ha.le hv 2))
  constructor
  · apply (mul_le_mul_iff_of_pos_left hv0).mp
    linarith only [ht.1, psiSquareSlope_mul hv0]
  apply (mul_le_mul_iff_of_pos_left hv0).mp
  linarith only [ht.2, psiSquareSlope_mul hv0]

/-- Under RH the relative error on the ray from a squared is at
most ε if ε is at least the reciprocal square root of a. The
existing fourth power inequality applies with r equal to sqrt a. -/
theorem psi_sieve_bounds_of_RH (hRH : RiemannHypothesis) {a ε : ℝ} (ha : 0 < a)
    (hl : 43 ≤ Real.log (a ^ 2)) (he : 1 / Real.sqrt a ≤ ε) :
    PsiSlopeBounds a (2 + ε) (6 + ε) (psiSieveLoss (Real.log (a ^ 2)) / ((2 + ε) + (6 + ε))) := by
  have hs : 5 ≤ Real.sqrt a := Real.le_sqrt_of_sq_le (by linarith only [psi_sieve_coordinate ha hl])
  apply psi_sieve_bounds_relative ha hl ((one_div_pos.mpr (Real.sqrt_pos.mpr ha)).le.trans he)
  intro t ht
  have hf : Real.sqrt a ^ 4 ≤ t := by
    rw [show 4 = 2 * (2 : ℕ) by decide +kernel, pow_mul, Real.sq_sqrt ha.le]
    exact ht
  have hm := mul_le_mul_of_nonneg_right he ((sq_nonneg a).trans ht)
  rw [div_mul_eq_mul_div, one_mul] at hm
  exact (Arithmetic.psi_error_le_div_of_fourth_power hRH hs hf).trans hm

/-- On the logarithmic range of the medium sieve the reciprocal
square root of a is at most one over 36000. Express the square
root as the exponential of the lower logarithm divided by four. -/
theorem psi_sieve_inverse {a : ℝ} (ha : 0 < a) (hl : 43 ≤ Real.log (a ^ 2)) :
    1 / Real.sqrt a ≤ 1 / 36000 := by
  apply one_div_le_one_div_of_le (by norm_num only)
  have he : Real.log (a ^ 2) / 4 = Real.log (Real.sqrt a) := by
    rw [Real.log_pow, Nat.cast_ofNat, Real.log_sqrt ha.le]
    ring
  have ht := psi_sieve_exp_lower hl
  rw [he, Real.exp_log (Real.sqrt_pos.mpr ha)] at ht
  exact ht

/-- For log of the squared lower endpoint at least 43, RH permits
a bound with 57.78 divided by that logarithm, 3.00004 times the
excess and 1.00002 times the squared secant width. Use the rates
2 and 6 enlarged by one over 36000 and round upward. -/
theorem psi_error_sieve_of_RH (hRH : RiemannHypothesis) {u h B : ℝ} (hu : 0 < u)
    (hl : 43 ≤ Real.log ((u / 4) ^ 2)) (hh : 0 < h) (hw : h ≤ u / 4) (hb : 0 ≤ B) :
    |Chebyshev.psi (u ^ 2) - u ^ 2| / Real.sqrt (u ^ 2) ≤
      B + 57.78 / Real.log ((u / 4) ^ 2) +
        Real.sqrt (3.00004 * psiSquareExcess (u / 4) (3 * u / 2) h B + 1.00002 * h ^ 2) := by
  have ha : 0 < u / 4 := by linarith only [hu]
  have hs := psi_sieve_bounds_of_RH hRH ha hl (psi_sieve_inverse ha hl)
  exact
    psi_error_sieve_round hu hl hh hw hb hs (by norm_num only) (by norm_num only) (by norm_num only)

/-- For every ε positive, the prime number theorem gives the relative
Chebyshev error inequality from some real threshold onward. Clear the
positive denominator in the two eventual bounds for the ratio. -/
private theorem psi_sieve_relative_eventually {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t : ℝ in Filter.atTop, |Chebyshev.psi t - t| ≤ ε * t := by
  have h := Chebyshev.tendsto_psi_div_atTop
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ),
    h.eventually_le_const (lt_add_of_pos_right 1 he), h.eventually_const_le (sub_lt_self 1 he)] with
    t ht hu hl
  rw [abs_le]
  exact ⟨by linarith only [(le_div_iff₀ ht).mp hl], by linarith only [(div_le_iff₀ ht).mp hu]⟩

/-- For every ε positive, the rates 2 + ε and 6 + ε hold from
every sufficiently large a with the explicit sieve displacement.
Use unconditional convergence of the ratio psi over its argument. -/
theorem psi_sieve_bounds_eventually {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ a : ℝ in Filter.atTop,
      PsiSlopeBounds a (2 + ε) (6 + ε) (psiSieveLoss (Real.log (a ^ 2)) / ((2 + ε) + (6 + ε))) := by
  obtain ⟨T, ht⟩ := Filter.eventually_atTop.mp (psi_sieve_relative_eventually he)
  have hs := Filter.tendsto_pow_atTop (α := ℝ) (n := 2) (by decide +kernel)
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ), hs.eventually (Filter.eventually_ge_atTop T),
    (Real.tendsto_log_atTop.comp hs).eventually (Filter.eventually_ge_atTop 43)] with a ha hw hl
  exact psi_sieve_bounds_relative ha hl he.le (fun _ h => ht _ (hw.trans h))

/-- When the relative tolerance is at most one hundredth and at
most half the requested loss ε, use the constants 58 for the
logarithmic term, 3 + ε for the excess and 1 + ε for the variance.
The proof reduces the three comparisons to polynomial inequalities. -/
private theorem psi_sieve_round_small {η ε : ℝ} (hp : 0 < η) (hs : η ≤ 1 / 100) (he : 2 * η ≤ ε) :
    (2 + η) / ((2 + η) + (6 + η)) * 231.1 ≤ 58 ∧
      2 * (2 + η) * (6 + η) / ((2 + η) + (6 + η)) ≤ 3 + ε ∧ (2 + η) * (6 + η) / 12 ≤ 1 + ε := by
  have ht : 0 < (2 + η) + (6 + η) := by linarith only [hp]
  rw [div_mul_eq_mul_div, div_le_iff₀ ht, div_le_iff₀ ht]
  refine ⟨by linarith only [hs], ?_, ?_⟩
  · linarith only [mul_le_mul_of_nonneg_right he ht.le, hp, sq_nonneg η]
  linarith only [he, hp, mul_le_mul_of_nonneg_left hs hp.le]

/-- For a positive η and real parameter ε choose a single real cutoff
above exp of e. Beyond it the rates, the logarithmic restriction
and the required numerical loss hold simultaneously for the whole
square-root window. None of these conditions depend on h or B. -/
private theorem psi_sieve_cutoff {η : ℝ} (hp : 0 < η) (ε : ℝ) :
    ∃ s : ℝ,
      Real.exp (Real.exp 1) < s ∧
        ∀ x ≥ s,
          0 < x ∧
            43 ≤ Real.log ((Real.sqrt x / 4) ^ 2) ∧
            58 / ε ≤ Real.log ((Real.sqrt x / 4) ^ 2) ∧
            PsiSlopeBounds (Real.sqrt x / 4) (2 + η) (6 + η)
              (psiSieveLoss (Real.log ((Real.sqrt x / 4) ^ 2)) / ((2 + η) + (6 + η))) := by
  have hf := Real.tendsto_sqrt_atTop.atTop_div_const (by norm_num only : (0 : ℝ) < 4)
  have ht := (Filter.tendsto_pow_atTop (α := ℝ) (n := 2) (by decide +kernel)).comp hf
  have hl := Real.tendsto_log_atTop.comp ht
  have hh :=
    (Filter.eventually_gt_atTop (Real.exp (Real.exp 1))).and
      ((hf.eventually (psi_sieve_bounds_eventually hp)).and
        ((hl.eventually (Filter.eventually_ge_atTop 43)).and
          (hl.eventually (Filter.eventually_ge_atTop (58 / ε)))))
  obtain ⟨s, hs⟩ := Filter.eventually_atTop.mp hh
  refine ⟨s, (hs s le_rfl).1, ?_⟩
  intro x hx
  obtain ⟨hx', hs', hl', hc⟩ := hs x hx
  have hx0 := (Real.exp_pos _).trans hx'
  change 43 ≤ Real.log ((Real.sqrt x / 4) ^ 2) at hl'
  change 58 / ε ≤ Real.log ((Real.sqrt x / 4) ^ 2) at hc
  exact ⟨hx0, hl', hc, hs'⟩

/-- Given any positive ε, there is an inclusive real cutoff s above
exp of e such that every x at least s, every permitted positive
width h and every nonnegative threshold B satisfy the bound with
coefficients ε, 3 + ε and 1 + ε. No assumption on zeta zeros is
needed. Use the prime number theorem for the two rates and let
the fixed logarithmic loss tend to zero. -/
theorem psi_error_sieve_eventually {ε : ℝ} (he : 0 < ε) :
    ∃ s : ℝ,
      Real.exp (Real.exp 1) < s ∧
        ∀ x ≥ s,
          ∀ h B : ℝ,
            0 < h →
              h ≤ Real.sqrt x / 4 →
              0 ≤ B →
              |Chebyshev.psi x - x| / Real.sqrt x ≤
                B + ε +
                  Real.sqrt
                    ((3 + ε) * psiSquareExcess (Real.sqrt x / 4) (3 * Real.sqrt x / 2) h B +
                      (1 + ε) * h ^ 2) := by
  let η := min (1 / 100 : ℝ) (ε / 2)
  have hp : 0 < η := lt_min (by norm_num only) (half_pos he)
  have hr :=
    psi_sieve_round_small hp (min_le_left _ _)
      (show 2 * η ≤ ε by linarith only [show η ≤ ε / 2 from min_le_right _ _])
  obtain ⟨s, hs, ht⟩ := psi_sieve_cutoff hp ε
  refine ⟨s, hs, ?_⟩
  intro x hx h B hh' hw hb
  obtain ⟨hx0, hl', hc, hs'⟩ := ht x hx
  have hc' : 58 / Real.log ((Real.sqrt x / 4) ^ 2) ≤ ε := by
    rw [div_le_iff₀ (by linarith only [hl']), mul_comm ε]
    exact (div_le_iff₀ he).mp hc
  have hm := psi_error_sieve_round (Real.sqrt_pos.mpr hx0) hl' hh' hw hb hs' hr.1 hr.2.1 hr.2.2
  rw [Real.sq_sqrt hx0.le] at hm
  exact hm.trans (add_le_add_left (add_le_add_right hc' B) _)

/-- For every real x at least sixteen times exp 43, the coordinate
sqrt x over four is at least one and the logarithm of its square
is log x minus log sixteen, at least 43.
These are precisely the domain checks for the unit-width estimate. -/
private theorem psi_sieve_domain {x : ℝ} (hx : 16 * Real.exp 43 ≤ x) :
    0 < x ∧
      1 ≤ Real.sqrt x / 4 ∧
      43 ≤ Real.log ((Real.sqrt x / 4) ^ 2) ∧
      Real.log ((Real.sqrt x / 4) ^ 2) = Real.log x - Real.log 16 := by
  have h16 : (0 : ℝ) < 16 := by norm_num only
  have hp := (mul_pos h16 (Real.exp_pos 43)).trans_le hx
  have hr : (Real.sqrt x / 4) ^ 2 = x / 16 := by
    rw [div_pow, Real.sq_sqrt hp.le]
    ring
  have hl : 43 ≤ Real.log ((Real.sqrt x / 4) ^ 2) := by
    rw [hr, Real.le_log_iff_exp_le (div_pos hp h16), le_div_iff₀ h16, mul_comm]
    exact hx
  have ht := psi_sieve_coordinate (div_pos (Real.sqrt_pos.mpr hp) (by norm_num only)) hl
  exact ⟨hp, by linarith only [ht], hl, by rw [hr, Real.log_div hp.ne' h16.ne']⟩

/-- For every real x from sixteen times exp 43 and every B
nonnegative, the error is bounded by sqrt x times B plus the
logarithmic and area corrections inside the parentheses. The
unconditional sieve is applied with unit secants. -/
theorem psi_error_unit_sieve {x B : ℝ} (hx : 16 * Real.exp 43 ≤ x) (hb : 0 ≤ B) :
    |Chebyshev.psi x - x| ≤
      Real.sqrt x *
        (B + 59.5 / (Real.log x - Real.log 16) +
          Real.sqrt
            (3.129 * psiSquareExcess (Real.sqrt x / 4) (3 * Real.sqrt x / 2) 1 B + 1.067)) := by
  obtain ⟨hp, hw, hl, he⟩ := psi_sieve_domain hx
  have hr := psi_error_sieve (Real.sqrt_pos.mpr hp) hl zero_lt_one hw hb
  rw [Real.sq_sqrt hp.le, he, one_pow, mul_one] at hr
  rw [mul_comm (Real.sqrt x), ← div_le_iff₀ (Real.sqrt_pos.mpr hp)]
  exact hr

/-- At the same inclusive cutoff on real x, RH permits the
constants 57.78, 3.00004 and 1.00002 in the unit-width bound
for every nonnegative threshold B. Use the same domain check
and the relative error from the fourth power inequality. -/
theorem psi_error_unit_sieve_of_RH (hRH : RiemannHypothesis) {x B : ℝ} (hx : 16 * Real.exp 43 ≤ x)
    (hb : 0 ≤ B) :
    |Chebyshev.psi x - x| ≤
      Real.sqrt x *
        (B + 57.78 / (Real.log x - Real.log 16) +
          Real.sqrt
            (3.00004 * psiSquareExcess (Real.sqrt x / 4) (3 * Real.sqrt x / 2) 1 B + 1.00002)) := by
  obtain ⟨hp, hw, hl, he⟩ := psi_sieve_domain hx
  have hr := psi_error_sieve_of_RH hRH (Real.sqrt_pos.mpr hp) hl zero_lt_one hw hb
  rw [Real.sq_sqrt hp.le, he, one_pow, mul_one] at hr
  rw [mul_comm (Real.sqrt x), ← div_le_iff₀ (Real.sqrt_pos.mpr hp)]
  exact hr

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
