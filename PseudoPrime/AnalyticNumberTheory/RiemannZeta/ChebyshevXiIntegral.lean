/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevTent
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevRealPart
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The exact real xi integral for the Chebyshev function -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The elementary main term for the difference of two tents at
one and n with half-width h. It differs from x by at most two when
n is the floor of x ≥ 1 and h is half its logarithmic gap. -/
noncomputable def psiTentMain (n : ℕ) (h : ℝ) : ℝ :=
  ((n : ℝ) - 1) * ((Real.exp h - 1) / h) ^ 2

/-- The secant (exp h - 1)/h is between 1 and exp h when h > 0.
Use the tangent bound at h and -h, without a mean-value witness. -/
private theorem exp_secant_bounds {h : ℝ} (hh : 0 < h) :
    1 ≤ (Real.exp h - 1) / h ∧ (Real.exp h - 1) / h ≤ Real.exp h := by
  have hp := Real.add_one_le_exp h
  have hn := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-h)) (Real.exp_pos h).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hn
  rw [le_div_iff₀ hh, div_le_iff₀ hh]
  exact ⟨by linarith only [hp], by linarith only [hn]⟩

/-- The doubled tent half-width exponentiates to (n+1)/n.
This is the endpoint identity needed to bound the main term. -/
theorem exp_psiTentWidth_sq {n : ℕ} (hn : 0 < n) :
    Real.exp (psiTentWidth n) ^ 2 = ((n : ℝ) + 1) / n := by
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [sq, ← Real.exp_add, psiTentWidth, add_halves, Real.exp_sub, Real.exp_log hp,
    Real.exp_log (add_pos hp zero_lt_one)]

/-- At full width in a positive integer cell the elementary main
term lies in [n - 1,n]. Square the exponential secant bounds and
use the exact adjacent endpoint ratio. -/
theorem psiTentMain_bounds {n : ℕ} (hn : 0 < n) :
    (n : ℝ) - 1 ≤ psiTentMain n (psiTentWidth n) ∧ psiTentMain n (psiTentWidth n) ≤ n := by
  obtain ⟨hl, hu⟩ := exp_secant_bounds (psiTentWidth_pos hn)
  have hp : 0 ≤ (n : ℝ) - 1 := sub_nonneg.mpr (Nat.one_le_cast.mpr hn)
  rw [psiTentMain]
  refine ⟨le_mul_of_one_le_right hp (one_le_pow₀ hl), ?_⟩
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hl) hu 2) hp).trans ?_
  rw [exp_psiTentWidth_sq hn, ← mul_div_assoc, div_le_iff₀ (Nat.cast_pos.mpr hn)]
  linarith only [sq_nonneg (n : ℝ)]

/-- At every real x ≥ 1 the arithmetic centering differs from the
tent main term by a quantity in [0,2]. Use the floor cell inequalities
including integer and prime-power endpoints. -/
theorem psiTentMain_sub_le {x : ℝ} (hx : 1 ≤ x) :
    |psiTentMain ⌊x⌋₊ (psiTentWidth ⌊x⌋₊) - x| ≤ 2 := by
  obtain ⟨hl, hu⟩ := psiTentMain_bounds (Nat.floor_pos.mpr hx)
  have hf := Nat.floor_le (zero_le_one.trans hx)
  exact abs_le.mpr ⟨by linarith only [hl, Nat.lt_floor_add_one x], by linarith only [hu, hf]⟩

/-- A sum-free real integral at any displacement a in (0,1/2).
The height variable runs over the full real line. Its integrand
uses only gamma and xi data and elementary factors at n and h,
with the Mellin normalization already included in the kernel. -/
noncomputable def psiTentIntegral (a : ℝ) (n : ℕ) (h : ℝ) : ℝ :=
  (∫ t : ℝ, psiDensity a t * (Analysis.mellinTentKernel (1 / 2 + a) h (Real.log n) t).re) / h ^ 2

/-- At every n ≥ 1 under RH and for 0 < h ≤ psiTentWidth n, the
integral is exactly psi(n) minus its elementary main term. Combine
the Fourier pairing and the constant value of psi on a single cell. -/
theorem psiTentIntegral_eq (hRH : RiemannHypothesis) {a : ℝ} (ha : 0 < a) (hb : a < 1 / 2) {n : ℕ}
    (hn : 0 < n) {h : ℝ} (hh : 0 < h) (hw : h ≤ psiTentWidth n) :
    psiTentIntegral a n h = Chebyshev.psi n - psiTentMain n h := by
  have hu := Real.log_nonneg (Nat.one_le_cast.mpr hn)
  rw [psiTentIntegral, psiDensity_integral hRH ha hb hh.le hu,
    psiProfile_tent_difference hn hh.le hw, sub_div, mul_div_cancel_right₀ _ (pow_ne_zero 2 hh.ne'),
    psiTentMain, div_pow, mul_div_assoc]

/-- The full-width version of the integral at a real x uses the
cell of its floor. It applies unchanged at every prime-power jump. -/
noncomputable def psiXiIntegral (a x : ℝ) : ℝ :=
  psiTentIntegral a ⌊x⌋₊ (psiTentWidth ⌊x⌋₊)

/-- Under RH, for 0 < a < 1/2 and every real x ≥ 1, psi(x) is
the sum of a single explicit xi integral and the elementary tent
centering term at the floor of x. No limiting choice of h is used. -/
theorem psi_eq_xi_integral (hRH : RiemannHypothesis) {a : ℝ} (ha : 0 < a) (hb : a < 1 / 2) {x : ℝ}
    (hx : 1 ≤ x) : Chebyshev.psi x = psiXiIntegral a x + psiTentMain ⌊x⌋₊ (psiTentWidth ⌊x⌋₊) := by
  have hn := Nat.floor_pos.mpr hx
  rw [psiXiIntegral, psiTentIntegral_eq hRH ha hb hn (psiTentWidth_pos hn) le_rfl, sub_add_cancel, ←
    Chebyshev.psi_eq_psi_coe_floor]

/-- For every x ≥ 1 under RH and 0 < a < 1/2, the signed error
psi(x)-x is within two of the single xi integral. Apply the exact
identity and the two-sided elementary main term comparison. -/
theorem psi_sub_xi_integral (hRH : RiemannHypothesis) {a : ℝ} (ha : 0 < a) (hb : a < 1 / 2) {x : ℝ}
    (hx : 1 ≤ x) : |Chebyshev.psi x - x - psiXiIntegral a x| ≤ 2 := by
  rw [psi_eq_xi_integral hRH ha hb hx, sub_right_comm, add_sub_cancel_left]
  exact psiTentMain_sub_le hx

/-- For every x ≥ 1 under RH the absolute psi error is at most
two plus the absolute value of the real integral, independently
of the positive displacement a < 1/2. -/
theorem psi_le_xi_integral (hRH : RiemannHypothesis) {a : ℝ} (ha : 0 < a) (hb : a < 1 / 2) {x : ℝ}
    (hx : 1 ≤ x) : |Chebyshev.psi x - x| ≤ 2 + |psiXiIntegral a x| := by
  have he := abs_sub_le (Chebyshev.psi x - x) (psiXiIntegral a x) 0
  rw [sub_zero, sub_zero] at he
  exact he.trans (add_le_add_left (psi_sub_xi_integral hRH ha hb hx) _)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
