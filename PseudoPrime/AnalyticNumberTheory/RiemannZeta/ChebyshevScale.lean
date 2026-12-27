/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevDamping
import PseudoPrime.AnalyticNumberTheory.Arithmetic.ChebyshevPsiInitial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Pointwise comparison at a prescribed logarithmic slope -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- For x positive and slope a, multiply the finite mass root by
exp of a times log x. Use a window of length sqrt x and precision
log x. At nonpositive x set the value to zero to obtain a real
function for statements at infinity. -/
noncomputable def psiScaleBound (a x : ℝ) : ℝ :=
  if hx : 0 < x then
    Real.exp (a * Real.log x) *
      psiSpectralBound a (Real.log x) (psiLogWindow hx (Real.sqrt_pos.mpr hx))
  else 0

/-- For positive arguments expand the chosen window in the scaled
bound. This identifies its mass root with the one in the pointwise
and reverse comparison theorems. -/
theorem psiScaleBound_eq {x : ℝ} (hx : 0 < x) (a : ℝ) :
    psiScaleBound a x =
      Real.exp (a * Real.log x) *
        psiSpectralBound a (Real.log x) (psiLogWindow hx (Real.sqrt_pos.mpr hx)) := by
  rw [psiScaleBound, dite_eq_left hx]

/-- Every scaled bound is nonnegative, including outside the domain
of the comparison. This follows from the sign of each mass root. -/
theorem psiScaleBound_nonneg (a x : ℝ) : 0 ≤ psiScaleBound a x := by
  by_cases hx : 0 < x
  · rw [psiScaleBound_eq hx]
    exact mul_nonneg (Real.exp_pos _).le (psiSpectralBound_nonneg _ _ _)
  rw [psiScaleBound, dite_eq_right hx]

/-- For positive x, adding its square root multiplies the base
by one plus the reciprocal square root. This identity bounds the
extra factor caused by using a positive interval length. -/
private theorem psi_sqrt_factor {x : ℝ} (hx : 0 < x) :
    x + Real.sqrt x = x * (1 + 1 / Real.sqrt x) := by
  have hs := Real.sqrt_pos.mpr hx
  have he : x / Real.sqrt x = Real.sqrt x := by rw [div_eq_iff hs.ne', ← sq, Real.sq_sqrt hx.le]
  rw [mul_add, mul_one, ← mul_div_assoc, mul_one, he]

/-- For x positive and slope at most one half, the real power of x
plus its square root costs at most the base power times one plus the
reciprocal square root. Split the base and compare exponents at one. -/
private theorem psi_scale_power {x a : ℝ} (hx : 0 < x) (ha : a ≤ 1 / 2) :
    (x + Real.sqrt x) ^ (1 / 2 + a) ≤
      Real.sqrt x * Real.exp (a * Real.log x) * (1 + 1 / Real.sqrt x) := by
  have h := le_add_of_nonneg_right (a := (1 : ℝ)) (one_div_pos.mpr (Real.sqrt_pos.mpr hx)).le
  rw [psi_sqrt_factor hx, Real.mul_rpow hx.le (zero_le_one.trans h)]
  refine
    (mul_le_mul_of_nonneg_left
          (Real.rpow_le_self_of_one_le h (by linarith only [ha] : 1 / 2 + a ≤ 1))
          (Real.rpow_nonneg hx.le _)).trans_eq
      ?_
  rw [Real.rpow_add hx, ← Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx, mul_comm (Real.log x) a]

/-- For every x at least two under RH and slope strictly positive and
at most one half, the normalized error is at most one plus the scaled
spectral bound times one plus the reciprocal square root. Apply the
finite mass estimate with interval length sqrt x, then divide. -/
theorem psi_error_scale (hRH : RiemannHypothesis) {x a : ℝ} (hx : 2 ≤ x) (ha : 0 < a)
    (ha' : a ≤ 1 / 2) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤ 1 + (1 + 1 / Real.sqrt x) * psiScaleBound a x := by
  have hx0 := two_pos.trans_le hx
  have hs := Real.sqrt_pos.mpr hx0
  have hle : Real.sqrt x ≤ x := Real.sqrt_le_iff.mpr ⟨hx0.le, by nlinarith only [hx]⟩
  let w := psiLogWindow hx0 hs
  let j := psiDepth (Real.log x) (psiLogLoss a w)
  have h := psi_error_le_root hRH (lt_add_of_pos_right (1 / 2 : ℝ) ha) hx hs hle j
  rw [psiScaleBound_eq hx0, div_le_iff₀ hs]
  refine h.trans ?_
  change Real.sqrt x + (x + Real.sqrt x) ^ (1 / 2 + a) * psiSpectralBound a (Real.log x) w ≤ _
  refine
    (add_le_add_right
          (mul_le_mul_of_nonneg_right (psi_scale_power hx0 ha')
            (psiSpectralBound_nonneg a (Real.log x) w))
          _).trans_eq
      ?_
  dsimp only [w]
  ring

/-- For a cutoff s at least one this maximum bounds the normalized
error on the initial interval up to s. It uses the small unconditional
coefficient and the log-square coefficient from Lee–Nosal. -/
noncomputable def psiInitialBound (s : ℝ) : ℝ :=
  max (Real.sqrt 2) (1 / (8 * Real.pi) * Real.log s ^ 2)

/-- The initial bound is always at least one. Its first entry alone
suffices, as needed when applying the finite index theorem. -/
theorem psiInitialBound_one (s : ℝ) : 1 ≤ psiInitialBound s := by
  exact (Real.one_le_sqrt.mpr (by norm_num only : (1 : ℝ) ≤ 2)).trans (le_max_left _ _)

/-- Under RH for one at most t at most s, the normalized error is
bounded by the initial bound at s. Split at 101 and use monotonicity
of the logarithmic square above one. -/
theorem psiInitialBound_spec (hRH : RiemannHypothesis) {t s : ℝ} (ht : 1 ≤ t) (hs : t ≤ s) :
    |Chebyshev.psi t - t| / Real.sqrt t ≤ psiInitialBound s := by
  rcases lt_or_ge t 101 with h | h
  · exact (Arithmetic.psi_error_le_sqrt_two_initial ht h).trans (le_max_left _ _)
  have hl := Real.log_le_log (zero_lt_one.trans_le ht) hs
  have hp := one_div_pos.mpr (mul_pos (by norm_num only : (0 : ℝ) < 8) Real.pi_pos)
  exact
    ((psi_div_le_log_sq hRH h).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_nonneg ht) hl 2) hp.le)).trans
      (le_max_right _ _)

/-- Suppose the normalized error above s is bounded by C times a
function Q of the logarithm, and the exponential with slope a supports
Q at L on this range. The damped signal is then bounded everywhere
by the larger of the initial bound at s and the damped value at L.
This separates any fixed initial range from the growth comparison. -/
theorem psiSignal_le_scale (hRH : RiemannHypothesis) {a C s L : ℝ} (ha : 0 < a) (hc : 0 ≤ C)
    (hs : 1 ≤ s) {Q : ℝ → ℝ}
    (hE : ∀ t ≥ s, |Chebyshev.psi t - t| / Real.sqrt t ≤ C * Q (Real.log t))
    (hQ : ∀ u ≥ Real.log s, Q u * Real.exp (-(a * u)) ≤ Q L * Real.exp (-(a * L))) (y : ℝ) :
    ‖psiSignal (1 / 2 + a) y‖ ≤ max (psiInitialBound s) (C * Q L * Real.exp (-(a * L))) := by
  rcases lt_or_ge y 0 with h | h
  · rw [psiSignal_zero h, norm_zero]
    exact (zero_le_one.trans (psiInitialBound_one _)).trans (le_max_left _ _)
  rw [psiSignal_norm h]
  rcases le_total (Real.exp y) s with ht | ht
  · have hw := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha.le h))
    have hi := psiInitialBound_spec hRH (Real.one_le_exp_iff.mpr h) ht
    exact
      ((mul_le_mul hi hw (Real.exp_pos _).le (zero_le_one.trans (psiInitialBound_one s))).trans_eq
            (mul_one _)).trans
        (le_max_left _ _)
  have hlog := Real.log_le_log (zero_lt_one.trans_le hs) ht
  have he := hE (Real.exp y) ht
  rw [Real.log_exp] at he hlog
  refine (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans ?_
  rw [mul_assoc, mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hQ _ hlog) hc).trans (le_max_right _ _)

/-- Under RH at x greater than one, suppose a nonnegative multiple of
Q bounds the normalized error beyond a cutoff s at least one and a
positive exponential slope supports Q at log x. Then the finite scaled
bound is at most exp of one over log x times the larger of the amplified
initial bound and the proposed majorant. Apply the explicit index and
cancel the damping at the support point. -/
theorem psiScaleBound_le (hRH : RiemannHypothesis) {x a C s : ℝ} (hx : 1 < x) (ha : 0 < a)
    (hc : 0 ≤ C) (hs : 1 ≤ s) {Q : ℝ → ℝ}
    (hE : ∀ t ≥ s, |Chebyshev.psi t - t| / Real.sqrt t ≤ C * Q (Real.log t))
    (hQ :
      ∀ u ≥ Real.log s, Q u * Real.exp (-(a * u)) ≤ Q (Real.log x) * Real.exp (-(a * Real.log x))) :
    psiScaleBound a x ≤
      Real.exp (1 / Real.log x) *
        max (Real.exp (a * Real.log x) * psiInitialBound s) (C * Q (Real.log x)) := by
  have hx0 := zero_lt_one.trans hx
  have hm := psiSignal_le_scale hRH ha hc hs hE hQ
  have he :=
    psiSpectralBound_le hRH ha (Real.log_pos hx) (psiLogWindow hx0 (Real.sqrt_pos.mpr hx0))
      ((psiInitialBound_one s).trans (le_max_left _ _)) hm
  rw [psiScaleBound_eq hx0]
  refine (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le).trans_eq ?_
  rw [← mul_assoc, mul_comm _ (Real.exp (1 / Real.log x)),
    mul_max_of_nonneg _ _ (Real.exp_pos _).le,
    mul_left_comm (Real.exp (a * Real.log x)) (C * Q (Real.log x)), ← Real.exp_add, add_neg_cancel,
    Real.exp_zero, mul_one]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
