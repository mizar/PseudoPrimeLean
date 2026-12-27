/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannXi.PoissonMassTail
public import PseudoPrime.AnalyticNumberTheory.RiemannXi.XiAngleCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Continuous angular quadrature on the full vertical line -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannXi

/-- Fix a positive displacement a and a complex scale u. Under
RH the ratio is continuous in real height because the reference
value is nonzero and the other two values are entire. -/
theorem continuous_xiRatio_height (hRH : RiemannHypothesis) {a : ℝ} (ha : 0 < a) (u : ℂ) :
    Continuous (fun t => xiRatio a t u) := by
  have hi : Continuous (fun t : ℝ => (t : ℂ) * Complex.I) :=
    Complex.continuous_ofReal.mul continuous_const
  let w := ((1 / 2 : ℝ) : ℂ) + (a : ℂ) * u
  have hw : Continuous (fun _ : ℝ => w) := continuous_const
  have hc := differentiable_riemannXi.continuous
  have hd := (hc.comp (continuous_horizontalPoint a)).norm.pow 2
  exact
    ((hc.comp (hw.add hi)).mul (hc.comp (hw.sub hi))).div (Complex.continuous_ofReal.comp hd)
      fun t =>
      Complex.ofReal_ne_zero.mpr
        (pow_ne_zero 2 (norm_ne_zero_iff.mpr (horizontalPoint_ne hRH ha t)))

/-- The real signal sampled with n angles at height t and
displacement a. This notation keeps the node set internal to the
approximation and out of all integral interfaces. -/
noncomputable def xiSample (a : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  Analysis.cosineRule n (xiAngle a t)

/-- Each angular sample is continuous in height under RH, so
the fixed finite quadrature is continuous for every n. The node
denominators are constant as the height varies. -/
theorem continuous_xiSample (hRH : RiemannHypothesis) {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Continuous (xiSample a n) := by
  have he (θ : ℝ) : Continuous (fun t => xiAngle a t θ) :=
    continuous_const.sub
      (continuous_xiRatio_height hRH ha (Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I))).re
  unfold xiSample Analysis.cosineRule
  exact
    (continuous_finsetSum _ fun j _ =>
          (he (Analysis.cosineMidpoint n j)).div_const
            (1 - Real.cos (Analysis.cosineMidpoint n j))).div_const
      _

/-- The absolute approximation error at any positive node count
is bounded by the mass itself at all heights under RH. Retain
the first term of the ratio estimate at scale two. -/
theorem xiSample_error_mass (hRH : RiemannHypothesis) {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 0 < n)
    (t : ℝ) : |poissonMass a t - xiSample a n t| ≤ poissonMass a t := by
  exact (xiAngle_error_ratio (k := 2) hRH ha (by norm_num only) hn t).trans (min_le_left _ _)

/-- Adding d nodes to the deterministic count leaves exponent
margin 4(d+1) whenever log(|t|+2) ≤ Y and Y ≥ 9. This follows
directly from the mass bound at displacement one half under RH. -/
private theorem extra_angle_margin (hRH : RiemannHypothesis) {Y t : ℝ} (hY : 9 ≤ Y)
    (ht : Real.log (|t| + 2) ≤ Y) {n d : ℕ} (hn : angleCount Y + d ≤ n) :
    2 * poissonMass (1 / 2) t + ((4 * (d + 1) : ℕ) : ℝ) ≤ 4 * (n : ℝ) + 2 := by
  have hc : (Real.sqrt Y + 2) ^ 2 / 8 + 1 / 2 ≤ (angleCount Y : ℝ) :=
    Nat.ceil_le.mp (le_refl (angleCount Y))
  have he : ((angleCount Y + d : ℕ) : ℝ) ≤ n := Nat.cast_le.mpr hn
  rw [Nat.cast_add] at he
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  linarith only [hc, he, poissonMass_half_le hRH hY ht]

/-- For L ≥ 4 under RH and logarithmic height at most Y ≥ 9,
each extra angle beyond angleCount Y gains another factor (2/L)⁴
in the absolute error bound at displacement 1/L. Take a radial
scale L/2 with the full integer exponent margin. -/
theorem xiSample_error_extra (hRH : RiemannHypothesis) {L Y t : ℝ} (hL : 4 ≤ L) (hY : 9 ≤ Y)
    (ht : Real.log (|t| + 2) ≤ Y) {n d : ℕ} (hn : angleCount Y + d ≤ n) :
    |poissonMass (1 / L) t - xiSample (1 / L) n t| ≤ 2 * (2 / L) ^ (4 * (d + 1)) := by
  have hp : 0 < L := by linarith only [hL]
  have hk : 2 ≤ L / 2 := by linarith only [hL]
  have hk2 := (show (2 : ℝ) ≤ 2 ^ 2 from by norm_num only).trans (pow_le_pow_left₀ zero_le_two hk 2)
  have hn' := (angleCount_pos Y).trans_le ((Nat.le_add_right _ _).trans hn)
  have hm := extra_angle_margin hRH hY ht hn
  rw [show (1 / 2 : ℝ) = 1 / L * (L / 2) from by
      rw [← mul_div_assoc, one_div L, inv_mul_cancel₀ hp.ne']] at hm
  refine (xiAngle_error_le hRH (one_div_pos.mpr hp) (one_le_two.trans hk) hk2 hn' hm).trans_eq ?_
  rw [neg_mul, Real.exp_neg, Real.exp_natCast_mul, Real.exp_log (zero_lt_two.trans_le hk), ←
    inv_pow, inv_div]

end PseudoPrime.AnalyticNumberTheory.RiemannXi
