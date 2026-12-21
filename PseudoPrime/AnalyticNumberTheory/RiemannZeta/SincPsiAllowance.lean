/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.SincPsiError
import PseudoPrime.Analysis.LogTaylorBounds

/-! # Uniform sinc allowances on the three logarithmic bands -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The tangent factor w = 1 + (L-A)/6 absorbs the growth of L and
L/2-1 above the base A. Its cube is bounded by the exponential ratio. -/
private theorem sinc_tangent {A L : ℝ} (ha : 13815 / 1000 ≤ A) (hl : A ≤ L) :
    let w := (L - A) / 6 + 1
    1 ≤ w ∧
      L ≤ A * w ∧ L / 2 - 1 ≤ (A / 2 - 1) * w ∧ Real.exp (A / 2) * w ^ 3 ≤ Real.exp (L / 2) := by
  intro w
  have hw : 1 ≤ w := by
    dsimp only [w]; linarith only [hl]
  have h := mul_nonneg (show 0 ≤ A - 8 by linarith only [ha]) (sub_nonneg.mpr hl)
  refine
    ⟨hw, by
      dsimp only [w]; linarith only [h, hl], by
      dsimp only [w]; linarith only [h], ?_⟩
  have he := pow_le_pow_left₀ (zero_le_one.trans hw) (Real.add_one_le_exp ((L - A) / 6)) 3
  apply (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le).trans_eq
  rw [← Real.exp_natCast_mul, ← Real.exp_add]
  congr 1
  ring

/-- At any higher log height the width times w² is bounded by A/(4s)
when s is a positive lower bound for the exponential at A/2. -/
private theorem sinc_width_tangent {A L s : ℝ} (ha : 13815 / 1000 ≤ A) (hl : A ≤ L) (hs : 0 < s)
    (he : s ≤ Real.exp (A / 2)) : sincWidth L * ((L - A) / 6 + 1) ^ 2 ≤ A / (4 * s) := by
  let w := (L - A) / 6 + 1
  obtain ⟨hw, hL, _, h₃⟩ := sinc_tangent ha hl
  have hw0 : 0 < w := zero_lt_one.trans_le hw
  have h₄ := (mul_le_mul_of_nonneg_right he (pow_nonneg hw0.le 3)).trans h₃
  have hd :=
    (le_div_iff₀ (mul_pos (by norm_num only) (Real.exp_pos _))).mp (sincWidth_le (ha.trans hl)).2
  apply (le_div_iff₀ (mul_pos (by norm_num only) hs)).mpr
  apply (mul_le_mul_iff_left₀ hw0).mp
  dsimp only [w] at h₄ ⊢
  linarith only [mul_le_mul_of_nonneg_left h₄ (sincWidth_le (ha.trans hl)).1.le, hd, hL]

/-- Each growing factor in the density error costs at most w².
The second power of the width in the last term provides a spare factor. -/
private theorem sinc_density_tangent {A L w d D : ℝ} (ha : 13815 / 1000 ≤ A) (hl : A ≤ L)
    (hw : 1 ≤ w) (hL : L ≤ A * w) (hq : L / 2 - 1 ≤ (A / 2 - 1) * w) (hd : 0 < d)
    (he : d * w ^ 2 ≤ D) : sincDensityError L d ≤ sincDensityError A D := by
  have hp : 0 ≤ A := by linarith only [ha]
  have hw₂ : w ≤ w ^ 2 := by
    simpa only [pow_one] using (pow_le_pow_right₀ hw (by decide : 1 ≤ (2 : ℕ)))
  have hdD : d ≤ D := (le_mul_of_one_le_right hd.le (hw.trans hw₂)).trans he
  have h₁ := pow_le_pow_left₀ (show 0 ≤ L / 2 - 1 by linarith only [ha, hl]) hq 2
  have h₂ := hL.trans (mul_le_mul_of_nonneg_left hw₂ hp)
  have h₃ : 9588 / 10 + 399 / 10 * L ≤ (9588 / 10 + 399 / 10 * A) * w ^ 2 := by
    linarith only [h₂, hw.trans hw₂]
  have h₄ := mul_le_mul hdD he (mul_nonneg hd.le (sq_nonneg w)) (hd.le.trans hdD)
  have h₅ := mul_le_mul_of_nonneg_right h₄ (show 0 ≤ 9588 / 10 + 399 / 10 * A by linarith only [hp])
  unfold sincDensityError
  linarith only [mul_le_mul_of_nonneg_left h₁ hd.le,
    mul_le_mul_of_nonneg_right he (sq_nonneg (A / 2 - 1)), mul_le_mul_of_nonneg_left h₂ hd.le,
    mul_le_mul_of_nonneg_left he hp, mul_le_mul_of_nonneg_left h₃ (sq_nonneg d), h₅]

/-- All terms of the allowance at height L are bounded by their values at
the left endpoint A with a certified lower bound s for exp(A/2). -/
theorem sincAllowance_le {A L s : ℝ} (ha : 13815 / 1000 ≤ A) (hl : A ≤ L) (hs : 0 < s)
    (he : s ≤ Real.exp (A / 2)) :
    sincAllowance L (sincWidth L) (Real.exp (L / 2)) ≤ sincAllowance A (A / (4 * s)) s := by
  obtain ⟨hw, hL, hq, _⟩ := sinc_tangent ha hl
  have h := he.trans (Real.exp_le_exp.mpr (by linarith only [hl] : A / 2 ≤ L / 2))
  exact
    add_le_add
      (add_le_add
        (sinc_density_tangent ha hl hw hL hq (sincWidth_le (ha.trans hl)).1
          (sinc_width_tangent ha hl hs he))
        (div_le_div_of_nonneg_left zero_le_two hs h))
      (div_le_div_of_nonneg_left zero_le_one (pow_pos hs 2) (pow_le_pow_left₀ hs.le h 2))

/-- Starting at 13815 / 1000, the certified scale 999 gives an allowance
of at most 22/1000 by rational arithmetic and the exponential tangent. -/
private theorem allowance_999 {L : ℝ} (hl : 13815 / 1000 ≤ L) :
    sincAllowance L (sincWidth L) (Real.exp (L / 2)) ≤ 22 / 1000 := by
  have h :=
    Analysis.rationalLogIntervalCheck_sound
      (show Analysis.rationalLogIntervalCheck 999 10 16 0 (13815 / 2000) = true from by
        decide +kernel)
  norm_num only [Rat.cast_ofNat, Rat.cast_div, Rat.cast_zero] at h
  have he :=
    (Real.log_le_iff_le_exp (by norm_num only : (0 : ℝ) < 999)).mp
      (show Real.log 999 ≤ (13815 / 1000) / 2 by linarith only [h.2])
  apply (sincAllowance_le (by norm_num only) hl (by norm_num only) he).trans
  norm_num only [sincAllowance, sincDensityError]

/-- Starting at 157 / 10, the certified scale 2560 gives an allowance
of at most 10/1000 by rational arithmetic and the exponential tangent. -/
private theorem allowance_2560 {L : ℝ} (hl : 157 / 10 ≤ L) :
    sincAllowance L (sincWidth L) (Real.exp (L / 2)) ≤ 10 / 1000 := by
  have h :=
    Analysis.rationalLogIntervalCheck_sound
      (show Analysis.rationalLogIntervalCheck 2560 11 16 0 (157 / 20) = true from by decide +kernel)
  norm_num only [Rat.cast_ofNat, Rat.cast_div, Rat.cast_zero] at h
  have he :=
    (Real.log_le_iff_le_exp (by norm_num only : (0 : ℝ) < 2560)).mp
      (show Real.log 2560 ≤ (157 / 10) / 2 by linarith only [h.2])
  apply (sincAllowance_le (by norm_num only) hl (by norm_num only) he).trans
  norm_num only [sincAllowance, sincDensityError]

/-- Starting at 18, the certified scale 8000 gives an allowance
of at most 5/1000 by rational arithmetic and the exponential tangent. -/
private theorem allowance_8000 {L : ℝ} (hl : 18 ≤ L) :
    sincAllowance L (sincWidth L) (Real.exp (L / 2)) ≤ 5 / 1000 := by
  have h :=
    Analysis.rationalLogIntervalCheck_sound
      (show Analysis.rationalLogIntervalCheck 8000 13 16 0 (9) = true from by decide +kernel)
  norm_num only [Rat.cast_ofNat, Rat.cast_zero] at h
  have he :=
    (Real.log_le_iff_le_exp (by norm_num only : (0 : ℝ) < 8000)).mp
      (show Real.log 8000 ≤ (18) / 2 by linarith only [h.2])
  apply (sincAllowance_le (by norm_num only) hl (by norm_num only) he).trans
  norm_num only [sincAllowance, sincDensityError]

/-- Write the allowance in exponential coordinates before comparing with
the rational estimates at the three left endpoints. -/
private theorem psi_sinc_exp (hRH : RiemannHypothesis) {x : ℝ} (hx : 1000000 ≤ x) :
    let L := Real.log x
    |Chebyshev.psi x - x| / Real.sqrt x ≤
      sincMain L + sincHeadCoeff L - 748 / 625 +
        sincAllowance L (sincWidth L) (Real.exp (L / 2)) := by
  intro L
  rw [Real.exp_half, Real.exp_log (by linarith only [hx] : 0 < x)]
  exact psi_sinc_error hRH hx

/-- On x ≥ 10^6 with log x ≤ 15.7, the first six paired cells yield
a saving of 0.220 from the sinc main term after all rounding errors. -/
theorem psi_sinc_early (hRH : RiemannHypothesis) {x : ℝ} (hx : 1000000 ≤ x)
    (hu : Real.log x ≤ 157 / 10) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤ sincMain (Real.log x) - 220 / 1000 := by
  have h := psi_sinc_exp hRH hx
  simp only [sincHeadCoeff, ite_eq_left hu] at h
  linarith only [h, allowance_999 (sinc_log_range hx).1]

/-- Above log height 15.7 through 66 the paired head is at most 0.9296.
Subtract the anchor 1.1968 and allow 0.01 for the remaining errors. -/
theorem psi_sinc_paired (hRH : RiemannHypothesis) {x : ℝ} (hx : 1000000 ≤ x)
    (hl : 157 / 10 < Real.log x) (hu : Real.log x ≤ 66) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤ sincMain (Real.log x) - 257 / 1000 := by
  have hk : sincHeadCoeff (Real.log x) ≤ 9296 / 10000 := by
    unfold sincHeadCoeff
    rw [ite_eq_right (not_le.mpr hl), ite_eq_left hu]
  linarith only [psi_sinc_exp hRH hx, hk, allowance_2560 hl.le]

/-- Restrict the paired bound to the original middle interval and
retain the saving of 0.035 used in the Lee–Nosal comparison. -/
theorem psi_sinc_middle (hRH : RiemannHypothesis) {x : ℝ} (hx : 1000000 ≤ x)
    (hl : 157 / 10 ≤ Real.log x) (hu : Real.log x ≤ 18) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤ sincMain (Real.log x) - 35 / 1000 := by
  rcases hl.eq_or_lt with h | h
  · linarith only [psi_sinc_early hRH hx h.ge]
  · linarith only [psi_sinc_paired hRH hx h (by linarith only [hu])]

/-- For x ≥ 10^6 with log x ≥ 18, the reciprocal head and the last
allowance give a saving of 0.007 without any upper cutoff on log x. -/
theorem psi_sinc_high (hRH : RiemannHypothesis) {x : ℝ} (hx : 1000000 ≤ x) (hl : 18 ≤ Real.log x) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤ sincMain (Real.log x) - 7 / 1000 := by
  have hk : sincHeadCoeff (Real.log x) ≤ 11846 / 10000 := by
    unfold sincHeadCoeff
    split_ifs <;> norm_num only
  linarith only [psi_sinc_exp hRH hx, hk, allowance_8000 hl]

/-- Restrict the paired saving to [22,22.25] to supply the
0.067 saving needed for the theta transition. -/
theorem psi_sinc_transition (hRH : RiemannHypothesis) {x : ℝ} (hx : 1000000 ≤ x)
    (hl : 22 ≤ Real.log x) (hu : Real.log x ≤ 89 / 4) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤ sincMain (Real.log x) - 67 / 1000 := by
  linarith only [psi_sinc_paired hRH hx (by linarith only [hl]) (by linarith only [hu])]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
