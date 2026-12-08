/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.RealZeroMultiplicity
public import PseudoPrime.AnalyticNumberTheory.RiemannXi.Basic
import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.CompletedZeroPole
import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.ComplexCharacterTrig
import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.LogDerivChangeLevel
import PseudoPrime.AnalyticNumberTheory.RiemannXi.ZetaPoleBudget

/-! # The near-one Dirichlet zero-free region away from the real axis -/

namespace PseudoPrime.AnalyticNumberTheory.DirichletLFunction

/-- In `1 < Re s ≤ 2`, the negative real logarithmic derivative of a
Dirichlet L-function is bounded by the zeta pole, the log level, and
the logarithmic height cost. The nonprincipal case uses its primitive
character, and the principal case is induced from zeta. -/
public theorem neg_re_logDeriv_le_pole {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 1 < s.re) (h₂ : s.re ≤ 2) :
    -(logDeriv χ.LFunction s).re ≤
      (1 / (s - 1)).re + Real.log q + 5 + 109 * (Real.log 4 + 1) +
        54 * (Real.log (2 * |s.im| + 2) + 1) +
        ‖logDeriv RiemannXi.riemannXi 0‖ := by
  by_cases hχ : χ = 1
  · subst χ
    have hz := RiemannXi.neg_re_logDeriv_zeta_le_pole_log hs h₂
    have h := norm_logDeriv_changeLevel_sub_le (one_dvd q) (1 : DirichletCharacter ℂ 1) hs
    rw [map_one, DirichletCharacter.LFunction_modOne_eq, Nat.div_one] at h
    have hnorm :=
      Complex.re_le_norm
        (logDeriv riemannZeta s - logDeriv (1 : DirichletCharacter ℂ q).LFunction s)
    rw [Complex.sub_re, norm_sub_rev] at hnorm
    have hsum := hnorm.trans h
    have hlog := Real.log_nonneg (by norm_num only : (1 : ℝ) ≤ 4)
    linarith only [hz, hsum, hlog]
  · have h := neg_re_logDeriv_le_log_level χ hχ hs h₂
    have hp : 0 ≤ (1 / (s - 1)).re := by
      rw [one_div, Complex.inv_re, Complex.sub_re, Complex.one_re]
      exact div_nonneg (sub_nonneg.mpr hs.le) (Complex.normSq_nonneg _)
    linarith only [h, hp, norm_nonneg (logDeriv RiemannXi.riemannXi 0)]

/-- The real shift and imaginary ordinate are the two coordinates of the
complex point used in the trigonometric comparison. -/
private theorem shifted_coordinates (σ t : ℝ) : (σ : ℂ) + (t : ℂ) * Complex.I = ⟨σ, t⟩ := by
  apply Complex.ext
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      Complex.I_re, mul_one, zero_mul, zero_add, add_zero]

/-- If `T ≥ 1` and `|t| ≤ T`, the logarithmic height costs at both
`t` and `2t` are bounded by `log T + log 6`. -/
private theorem log_heights_le_cutoff {T t : ℝ} (hT : 1 ≤ T) (ht : |t| ≤ T) :
    Real.log (2 * |t| + 2) ≤ Real.log T + Real.log 6 ∧
      Real.log (2 * |2 * t| + 2) ≤ Real.log T + Real.log 6 := by
  have he : Real.log (6 * T) = Real.log T + Real.log 6 := by
    rw [Real.log_mul (by norm_num only) (zero_lt_one.trans_le hT).ne', add_comm]
  have ht₂ : |2 * t| = 2 * |t| := by rw [abs_mul, abs_of_nonneg (by norm_num only : (0 : ℝ) ≤ 2)]
  refine ⟨?_, ?_⟩
  · exact
      (Real.log_le_log (by linarith only [abs_nonneg t]) (by linarith only [ht, hT])).trans_eq he
  · rw [ht₂]
    exact
      (Real.log_le_log (by linarith only [abs_nonneg t]) (by linarith only [ht, hT])).trans_eq he

/-- At height `2t` and real shift `1/(16384 L)`, the real zeta pole is
at most `L` as soon as `|t| ≥ 1/(256 L)`. The ordinate contribution
bounds the squared denominator from below. -/
private theorem shifted_zeta_pole_le {L t : ℝ} (hL : 0 < L) (ht : (1 / 256) / L ≤ |t|) :
    (1 / ((⟨1 + (1 / 16384) / L, 2 * t⟩ : ℂ) - 1)).re ≤ L := by
  let a := (1 / 16384 : ℝ) / L
  have ha : 0 < a := div_pos (by norm_num only) hL
  have hscaled := (div_le_iff₀ hL).mp ht
  have hsq := pow_le_pow_left₀ (by norm_num only : (0 : ℝ) ≤ 1 / 256) hscaled 2
  rw [mul_pow, sq_abs] at hsq
  have hprod : a ≤ L * (2 * t) ^ 2 := by
    apply (div_le_iff₀ hL).mpr
    nlinarith only [hsq]
  have hd := add_pos_of_pos_of_nonneg (sq_pos_of_pos ha) (sq_nonneg (2 * t))
  have he : ((⟨1 + a, 2 * t⟩ : ℂ) - 1).re = a := by
    rw [Complex.sub_re, Complex.one_re]
    exact add_sub_cancel_left 1 a
  have hi : ((⟨1 + a, 2 * t⟩ : ℂ) - 1).im = 2 * t := by
    rw [Complex.sub_im, Complex.one_im, sub_zero]
  change (1 / ((⟨1 + a, 2 * t⟩ : ℂ) - 1)).re ≤ L
  rw [one_div, Complex.inv_re, Complex.normSq_apply, he, hi, ← pow_two, ← pow_two]
  exact
    (div_le_iff₀ hd).mpr
      (hprod.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg a)) hL.le))

/-- A zero with real part within `1/(65536 L)` of one contributes at least
`13000 L` to the reciprocal gap at its own ordinate. -/
private theorem near_axis_pole_lower {L x : ℝ} (hL : 0 < L) (hx : x < 1)
    (hclose : 1 - (1 / 65536) / L ≤ x) : 13000 * L ≤ 1 / (1 + (1 / 16384) / L - x) := by
  have hden :=
    sub_pos.mpr
      (hx.trans (lt_add_of_pos_right 1 (div_pos (by norm_num only : (0 : ℝ) < 1 / 16384) hL)))
  have hgap : 1 + (1 / 16384) / L - x ≤ (5 / 65536) / L := by
    rw [show (5 / 65536 : ℝ) = 1 / 16384 + 1 / 65536 by norm_num only, add_div]
    linarith only [hclose]
  apply (le_div_iff₀ hden).2
  calc
    _ ≤ (13000 * L) * ((5 / 65536) / L) :=
      mul_le_mul_of_nonneg_left hgap (mul_nonneg (by norm_num only) hL.le)
    _ = 13000 * (((5 / 65536) / L) * L) := by ring
    _ = 13000 * (5 / 65536) := by rw [div_mul_cancel₀ _ hL.ne']
    _ ≤ 1 := by norm_num only

/-- For sufficiently large `T`, a primitive nonprincipal character of
modulus at most `T` has no completed zero with real part at least
`1 - 1/(65536 log T)` and ordinate in absolute value between
`1/(256 log T)` and `T`. The shifted Euler inequality compares the
selected zero pole with the zeta pole and the two logarithmic costs. -/
public theorem eventually_no_high_near_zero :
    ∀ᶠ T : ℕ in Filter.atTop,
      ∀ q : ℕ,
        ∀ [NeZero q],
          2 ≤ q →
            q ≤ T →
            ∀ χ : DirichletCharacter ℂ q,
              χ.IsPrimitive →
                χ ≠ 1 →
                ∀ ρ : ℂ,
                  χ.completedLFunction ρ = 0 →
                    1 - (1 / 65536) / Real.log T ≤ ρ.re →
                    (1 / 256) / Real.log T ≤ |ρ.im| → |ρ.im| ≤ T → False := by
  let X := ‖logDeriv RiemannXi.riemannXi 0‖
  let C := 4 + 109 * (Real.log 4 + 1) + 54 * (Real.log 6 + 1)
  let K := 3 * (1 + 54 * (Real.log 2 + 1) + X) + 5 * C + 1 + X
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_gt_atTop K, hlog.eventually_ge_atTop 1,
    Filter.eventually_ge_atTop (1 : ℕ)] with T hbig hT hT₁
  intro q _ hq hqT χ hp hn ρ hρ hclose hlo hhi
  let L := Real.log T
  let t := ρ.im
  let σ := 1 + (1 / 16384 : ℝ) / L
  have hL : 0 < L := zero_lt_one.trans_le hT
  have hσ : 1 < σ := lt_add_of_pos_right 1 (div_pos (by norm_num only) hL)
  have hσ₂ : σ ≤ 2 := by
    have hdiv : (1 / 16384 : ℝ) / L ≤ 1 :=
      (div_le_iff₀ hL).mpr
        (((by norm_num only : (1 / 16384 : ℝ) ≤ 1).trans hT).trans_eq (one_mul L).symm)
    dsimp only [σ]
    linarith only [hdiv]
  have hpole := ordinary_zero_pole_le hq hp hn (inv_ne_one.mpr hn) (s := ⟨σ, t⟩) hσ hσ₂ hρ rfl
  have htrig := three_four_one_complex_twist χ hσ t
  rw [shifted_coordinates, shifted_coordinates] at htrig
  have hχ₂ := neg_re_logDeriv_le_pole (χ ^ 2) (s := ⟨σ, 2 * t⟩) hσ hσ₂
  have hz := RiemannXi.neg_re_logDeriv_zeta_le_pole_log (s := (σ : ℂ)) hσ hσ₂
  have hzpole : (1 / ((σ : ℂ) - 1)).re = 16384 * L := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.ofReal_re]
    dsimp only [σ]
    rw [add_sub_cancel_left, one_div, inv_div, div_eq_mul_inv, mul_comm,
      show (1 / 16384 : ℝ)⁻¹ = 16384 by norm_num only [one_div, inv_inv]]
  rw [hzpole, Complex.ofReal_im, abs_zero, mul_zero, zero_add] at hz
  have hzshift := shifted_zeta_pole_le hL hlo
  have hnear := near_axis_pole_lower hL (completedLFunction_zero_re_lt_one hn hρ) hclose
  have hlogs := log_heights_le_cutoff (Nat.one_le_cast.mpr hT₁) hhi
  have hqlog : Real.log q ≤ L :=
    Real.log_le_log (Nat.cast_pos.mpr (zero_lt_two.trans_le hq)) (Nat.cast_le.mpr hqT)
  have hcontra : 52000 * L ≤ 49428 * L + K := by
    dsimp only [K, C, X, L, t]
    linarith only [hpole, htrig, hχ₂, hz, hzshift, hnear, hlogs.1, hlogs.2, hqlog]
  change K < L at hbig
  linarith only [hcontra, hbig, hL]

end PseudoPrime.AnalyticNumberTheory.DirichletLFunction
