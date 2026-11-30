/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.CenteredHadamard
public import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.ShiftedPoissonEulerBounds
public import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.ZeroCounting
public import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.RealCharacterTrig
public import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.GammaFactorVerticalGrowth

/-! # Lower bounds from one completed zero -/

public section

namespace PseudoPrime.AnalyticNumberTheory.DirichletLFunction

/-- A reciprocal has nonnegative real part when its argument does. -/
private theorem re_recip_nonneg {z : ℂ} (hz : 0 ≤ z.re) : 0 ≤ (1 / z).re := by
  rw [one_div, Complex.inv_re]
  exact div_nonneg hz (Complex.normSq_nonneg z)

/-- At the ordinate of a completed zero, the real logarithmic derivative
relative to the center `-1` dominates the reciprocal of the real-part gap.
Both real kernels of the centered Hadamard expansion are nonnegative. Retain
the specified zero with multiplicity at least one. -/
theorem completed_zero_pole_le {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hp : χ.IsPrimitive) (hne : χ ≠ 1) (hinv : χ⁻¹ ≠ 1) {s ρ : ℂ} (hs : 1 < s.re)
    (hρ : χ.completedLFunction ρ = 0) (ht : s.im = ρ.im) :
    1 / (s.re - ρ.re) ≤
      (logDeriv χ.completedLFunction s - logDeriv χ.completedLFunction (-1)).re := by
  let D := MeromorphicOn.divisor χ.completedLFunction Set.univ
  let f : ℂ → ℂ := fun z ↦ (D z : ℂ) * (1 / (s - z) + 1 / (1 + z))
  have hf : Summable f := summable_completed_genus_neg_one hq hp hne hinv hs
  have hre (z : ℂ) : (f z).re = (D z : ℝ) * ((1 / (s - z)).re + (1 / (1 + z)).re) := by
    change ((D z : ℂ) * _).re = _
    rw [show (D z : ℂ) = ((D z : ℝ) : ℂ) from (Complex.ofReal_intCast _).symm,
      Complex.re_ofReal_mul, Complex.add_re]
  have hkern {z : ℂ} (hz : χ.completedLFunction z = 0) :
    0 ≤ (1 / (s - z)).re ∧ 0 ≤ (1 / (1 + z)).re := by
    constructor
    · apply re_recip_nonneg
      rw [Complex.sub_re]
      exact sub_nonneg.mpr ((completedLFunction_zero_re_lt_one hne hz).le.trans hs.le)
    · apply re_recip_nonneg
      rw [Complex.add_re, Complex.one_re]
      exact add_nonneg zero_le_one (completedLFunction_zero_re_pos hp hinv hz).le
  have hnonneg (z : ℂ) : 0 ≤ (f z).re := by
    by_cases hz : D z = 0
    · rw [hre, hz, Int.cast_zero, zero_mul]
    · have h := hkern (completed_zero_of_divisor_ne_zero hne hz)
      rw [hre, completed_divisor_eq_orderNat hne z, Int.cast_natCast]
      exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg h.1 h.2)
  have hρD : (1 : ℝ) ≤ (D ρ : ℝ) := by
    rw [completed_divisor_eq_orderNat hne ρ, Int.cast_natCast]
    exact_mod_cast (completed_zero_orderNat_pos χ hne hρ)
  have hdiff : s - ρ = ((s.re - ρ.re : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [Complex.sub_re, Complex.ofReal_re]
    · rw [Complex.sub_im, Complex.ofReal_im, ht, sub_self]
  have hterm : 1 / (s.re - ρ.re) ≤ (f ρ).re := by
    rw [hre]
    have hk := hkern hρ
    have hle := mul_le_mul hρD (le_add_of_nonneg_right hk.2) hk.1 (zero_le_one.trans hρD)
    have he : (1 / (s - ρ)).re = 1 / (s.re - ρ.re) := by
      rw [hdiff, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
    rw [← he]
    simpa only [one_mul] using hle
  have hsum := (Complex.reCLM.summable hf).sum_le_tsum {ρ} (fun z _ ↦ hnonneg z)
  rw [Finset.sum_singleton] at hsum
  rw [completedLogDeriv_genus_eq_neg_one hq hp hne hinv hs]
  exact hterm.trans (hsum.trans_eq (Complex.re_tsum hf).symm)

/-- The logarithmic derivative at the Hadamard center `-1` is bounded
by the inverse character's derivative at two and the conductor logarithm. -/
theorem completed_neg_one_bound {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hp : χ.IsPrimitive) (hne : χ ≠ 1) (hinv : χ⁻¹ ≠ 1) :
    ‖logDeriv χ.completedLFunction (-1)‖ ≤ Real.log q + 4 + 109 * (Real.log 4 + 1) := by
  have htwo := completedLogDeriv_smallShift_at (r := 1) (by norm_num only) le_rfl χ⁻¹ hinv 0
  norm_num only [Complex.ofReal_zero, mul_zero, add_zero, Complex.ofReal_add, Complex.ofReal_one,
    Complex.ofReal_ofNat, one_add_one_eq_two, div_one, abs_zero] at htwo
  have hfe := completedLogDeriv_functionalEq hp hne (s := 2) (completed_two_ne_zero (χ := χ⁻¹) hinv)
  norm_num only [show (1 : ℂ) - 2 = -1 by norm_num only] at hfe
  have hlog : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have hnorm : ‖Complex.log (q : ℂ)‖ = Real.log q := by
    rw [← Complex.natCast_log, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog]
  calc
    _ = ‖-logDeriv χ.completedLFunction (-1)‖ := (norm_neg _).symm
    _ = ‖Complex.log (q : ℂ) + logDeriv χ⁻¹.completedLFunction 2‖ := by rw [hfe]
    _ ≤ ‖Complex.log (q : ℂ)‖ + ‖logDeriv χ⁻¹.completedLFunction 2‖ := norm_add_le _ _
    _ ≤ _ := by linarith only [htwo, hnorm]

/-- The ordinary logarithmic derivative at the ordinate of a completed zero
dominates its reciprocal gap up to explicit center and gamma-factor errors. -/
theorem ordinary_zero_pole_le {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hp : χ.IsPrimitive) (hne : χ ≠ 1) (hinv : χ⁻¹ ≠ 1) {s ρ : ℂ} (hs : 1 < s.re) (h₂ : s.re ≤ 2)
    (hρ : χ.completedLFunction ρ = 0) (ht : s.im = ρ.im) :
    1 / (s.re - ρ.re) ≤
      (logDeriv χ.LFunction s).re + (Real.log q + 4 + 109 * (Real.log 4 + 1)) +
        54 * (Real.log (2 * |s.im| + 2) + 1) := by
  have hz := completed_zero_pole_le hq hp hne hinv hs hρ ht
  have hc :=
    (Complex.re_le_norm (-logDeriv χ.completedLFunction (-1))).trans
      (by simpa only [norm_neg] using completed_neg_one_bound hq hp hne hinv)
  have hg :=
    (Complex.re_le_norm _).trans (gammaLogDeriv_wide_strip_bound χ (by linarith only [hs]) h₂)
  have hd := congrArg Complex.re (iteratedDeriv_L_logDeriv_sub_gamma hne hs 0)
  simp only [iteratedDeriv_zero, Complex.sub_re] at hd
  simp only [Complex.neg_re] at hc
  rw [Complex.sub_re] at hz
  linarith only [hz, hc, hg, hd]

/-- For a real character, combine the selected zero pole with the
three-four-one Euler inequality. Only zeta logarithmic derivatives and the
explicit gamma and Hadamard-center errors remain on the right. -/
theorem real_character_pole_budget {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hp : χ.IsPrimitive) (hne : χ ≠ 1) (hreal : ∀ n : ℕ, (χ n).im = 0) {σ : ℝ} (hσ : 1 < σ)
    (h₂ : σ ≤ 2) {ρ : ℂ} (hρ : χ.completedLFunction ρ = 0) :
    4 / (σ - ρ.re) ≤
      -3 * (logDeriv riemannZeta (σ : ℂ)).re -
          (logDeriv riemannZeta ((σ : ℂ) + (2 * ρ.im) * Complex.I)).re +
        4 * (Real.log q + 4 + 109 * (Real.log 4 + 1) + 54 * (Real.log (2 * |ρ.im| + 2) + 1)) := by
  let s : ℂ := (σ : ℂ) + ρ.im * Complex.I
  have hs : s.re = σ := by
    simp only [s, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, zero_mul, mul_zero, sub_zero, add_zero]
  have hi : s.im = ρ.im := by
    simp only [s, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re, mul_one, zero_mul, add_zero, zero_add]
  have hz :=
    ordinary_zero_pole_le hq hp hne (inv_ne_one.mpr hne) (by simpa only [hs] using hσ)
      (by simpa only [hs] using h₂) hρ hi
  simp only [hs, hi, s] at hz
  have ht := three_four_one_real_twist χ hreal hσ ρ.im
  rw [show (4 : ℝ) / (σ - ρ.re) = 4 * (1 / (σ - ρ.re)) by ring]
  linarith only [hz, ht]

end PseudoPrime.AnalyticNumberTheory.DirichletLFunction
