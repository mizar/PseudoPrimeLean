/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.SincPsiScale
import PseudoPrime.Analysis.NumericalLogBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Normalized error for the two sinc windows -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The density and zero-count errors at log height L and relative width d.
The factor 1.002 accounts for the larger square root in the forward interval. -/
@[expose]
noncomputable def sincDensityError (L d : ℝ) : ℝ :=
  d * (L / 2 - 1) ^ 2 / 12 + L * d / 12 +
    1002 / 1000 * (26 / 100 * d ^ 2) * (9588 / 10 + 399 / 10 * L)

/-- The full rounding allowance includes the logarithmic term and one
explicit-formula remainder after division by the width and square root s. -/
@[expose]
noncomputable def sincAllowance (L d s : ℝ) : ℝ :=
  sincDensityError L d + 2 / s + 1 / s ^ 2

/-- The reciprocal majorant is below the anchor constant on all three
phase bands, so the endpoint factor can only improve their difference. -/
private theorem head_range (L : ℝ) : 0 ≤ sincHeadCoeff L ∧ sincHeadCoeff L ≤ 748 / 625 := by
  unfold sincHeadCoeff
  split_ifs <;> constructor <;> norm_num only

/-- After multiplication by the endpoint ratio, use the shifted quadratic
for the main term and its square bound for the correction. Divide only
the two nonnegative error terms by the coarser denominator six. -/
private theorem scaled_density {L c : ℝ} (hl : 13815 / 1000 ≤ L) (hu : sincWidth L ≤ 1 / 250)
    (hc : 0 ≤ c) (hs : c ≤ sincArgument L + sincWidth L / 2) :
    (1 + sincWidth L / 2) * (sincQuadratic c / (2 * Real.pi)) ≤
      sincQuadratic (sincArgument L) / (2 * Real.pi) + sincWidth L * (L / 2 - 1) ^ 2 / 12 +
        L * sincWidth L / 12 := by
  have hd := (sincWidth_le hl).1
  have hq := sincQuadratic_le_sq hl hc (hs.trans (sincArgument_shift_le hl hu))
  have hp : 6 ≤ 2 * Real.pi := by linarith only [Real.pi_gt_three]
  have h₁ := mul_le_mul_of_nonneg_left hq hd.le
  have h₂ := mul_le_mul_of_nonneg_left hp (mul_nonneg hd.le (sq_nonneg (L / 2 - 1)))
  have h₃ := mul_le_mul_of_nonneg_left hp (mul_nonneg (by linarith only [hl] : 0 ≤ L) hd.le)
  rw [← mul_div_assoc, div_le_iff₀ (mul_pos zero_lt_two Real.pi_pos)]
  rw [add_mul, add_mul, add_mul, div_mul_cancel₀ _ (mul_pos zero_lt_two Real.pi_pos).ne']
  linarith only [sincQuadratic_shift_le hl hu hc hs, h₁, h₂, h₃]

/-- Bound the scaled tail remainder by the square-width estimate and
log T ≤ L/2. A positive upper bound suffices even when log T is negative. -/
private theorem scaled_remainder {β L : ℝ} (hl : 13815 / 1000 ≤ L) (hu : sincWidth L ≤ 1 / 250)
    (hp : 0 < β) (hb : sincWidth L / (2 + sincWidth L) ≤ β)
    (he : β ≤ sincWidth L / (2 * (1 - sincWidth L))) :
    (1 + sincWidth L / 2) * (β ^ 2 * (9588 / 10 + 798 / 10 * Real.log ((2 / 5) / β))) ≤
      1002 / 1000 * (26 / 100 * sincWidth L ^ 2) * (9588 / 10 + 399 / 10 * L) := by
  have hd := (sincWidth_le hl).1
  have h := Real.log_le_log (div_pos (by norm_num only) hp) (sinc_cut_le_sqrt hl hu hp hb)
  rw [Real.log_exp] at h
  rw [← mul_assoc]
  have hm :=
    mul_le_mul (by linarith only [hu] : 1 + sincWidth L / 2 ≤ 1002 / 1000)
      (sinc_beta_square hp hd hu he) (sq_nonneg β) (by norm_num only)
  exact
    (mul_le_mul_of_nonneg_left
          (by linarith only [h] :
            9588 / 10 + 798 / 10 * Real.log ((2 / 5) / β) ≤ 9588 / 10 + 399 / 10 * L)
          (mul_nonneg (by linarith only [hd]) (sq_nonneg β))).trans
      (mul_le_mul_of_nonneg_right hm (by linarith only [hl]))

/-- The endpoint enlargement costs only the density error. The signed
head minus the anchor contributes a nonpositive correction. -/
theorem sinc_scaled_coeff {L β : ℝ} (hl : 13815 / 1000 ≤ L) (hu : sincWidth L ≤ 1 / 250)
    (hp : 0 < β) (hb : sincWidth L / (2 + sincWidth L) ≤ β)
    (he : β ≤ sincWidth L / (2 * (1 - sincWidth L))) (hc : 0 ≤ -Real.log (2 * Real.pi * β)) :
    (1 + sincWidth L / 2) * (sincTailCoeff β + sincHeadCoeff L) ≤
      sincQuadratic (sincArgument L) / (2 * Real.pi) + sincHeadCoeff L - 748 / 625 +
        sincDensityError L (sincWidth L) := by
  have h := scaled_density hl hu hc (sinc_log_le_shift hl hp hb)
  have hr := scaled_remainder hl hu hp hb he
  have hh := mul_le_mul_of_nonneg_left (head_range L).2 (sincWidth_le hl).1.le
  unfold sincTailCoeff sincDensityError
  linarith only [h, hr, hh]

/-- For either endpoint b ≤ x + xd, the square root is bounded by the
linear tangent at x. Square the right side and drop the nonnegative term. -/
private theorem sqrt_window {x b d : ℝ} (hx : 0 < x) (hd : 0 < d) (hb : b ≤ x + x * d) :
    Real.sqrt b ≤ Real.sqrt x * (1 + d / 2) := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg (Real.sqrt_nonneg x) (by linarith only [hd]), ?_⟩
  rw [mul_pow, Real.sq_sqrt hx.le]
  linarith only [hb, mul_nonneg hx.le (sq_nonneg d)]

/-- The common error majorant for the two differences uses the central
square root and the same explicit density correction on both sides. -/
@[expose]
noncomputable def sincCentral (L : ℝ) : ℝ :=
  sincQuadratic (sincArgument L) / (2 * Real.pi) + sincHeadCoeff L - 748 / 625 +
    sincDensityError L (sincWidth L)

/-- At relative width d the upper endpoint of either interval contributes
at most √x times the common central bound. Nonnegativity of the tail follows
from the empty zero sum before enlarging the endpoint square root. -/
theorem sinc_endpoint_le (hRH : RiemannHypothesis) {x a b L : ℝ} (hl : 13815 / 1000 ≤ L)
    (hu : sincWidth L ≤ 1 / 250) (ha : 0 < a) (hal : a ≤ x) (hbr : x ≤ b)
    (hw : b - a = x * sincWidth L) :
    Real.sqrt b * (sincTailCoeff (sincBeta a b) + sincHeadCoeff L) ≤
      Real.sqrt x * sincCentral L := by
  have hd := (sincWidth_le hl).1
  have hx := ha.trans_le hal
  have hab : a < b := sub_pos.mp (hw.symm ▸ mul_pos hx hd : 0 < b - a)
  have he : |a - x| ≤ x / 250 := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hal)]
    linarith only [hbr, hw, mul_le_mul_of_nonneg_left hu hx.le]
  obtain ⟨hp, hβ⟩ :=
    sincBeta_bounds hx he hab (by linarith only [hw, mul_le_mul_of_nonneg_left hu hx.le])
  obtain ⟨ht, hc⟩ := sinc_cut_of_beta hp hβ
  obtain ⟨h₁, h₂⟩ := sinc_beta_window ha hal hbr hw hd hu
  have hs := sqrt_window hx hd (show b ≤ x + x * sincWidth L by linarith only [hw, hal])
  apply
    (mul_le_mul_of_nonneg_right hs
        (add_nonneg (sincTailCoeff_nonneg hRH hp ht hc) (head_range L).1)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (sinc_scaled_coeff hl hu hp h₁ h₂ hc) (Real.sqrt_nonneg x)

/-- Both windows of length h = xd have the common central majorant.
Use the absolute squeeze before dividing out the square root. -/
private theorem psi_sinc_central (hRH : RiemannHypothesis) {x h : ℝ}
    (hl : 13815 / 1000 ≤ Real.log x) (hu : sincWidth (Real.log x) ≤ 1 / 250) (hh : 0 < h)
    (ha : 1 < x - h) (he : h = x * sincWidth (Real.log x)) :
    |Chebyshev.psi x - x| ≤
      h / 2 +
        (h * (Real.sqrt x * sincCentral (Real.log x)) + Real.log (2 * Real.pi) * h + 1) / h := by
  have hx : 0 < x := by linarith only [ha, hh]
  have hw : h ≤ x / 250 := by linarith only [he, mul_le_mul_of_nonneg_left hu hx.le]
  have hb :=
    sinc_endpoint_le hRH hl hu (zero_lt_one.trans ha) (sub_le_self x hh.le) le_rfl
      ((sub_sub_cancel x h).trans he)
  have hf :=
    sinc_endpoint_le hRH hl hu hx le_rfl (le_add_of_nonneg_right hh.le)
      ((add_sub_cancel_left x h).trans he)
  apply (psi_sinc_windows hRH hh ha hw hl).trans
  apply add_le_add_right
  apply div_le_div_of_nonneg_right _ hh.le
  exact
    max_le (by linarith only [mul_le_mul_of_nonneg_left hb hh.le])
      (by linarith only [mul_le_mul_of_nonneg_left hf hh.le])

/-- The width h equals the square root times t/π and is at least √x.
The latter absorbs the explicit-formula remainder after normalization. -/
private theorem sinc_length {x : ℝ} (hx : 0 < x) (hl : 13815 / 1000 ≤ Real.log x) :
    x * sincWidth (Real.log x) = Real.sqrt x * ((3 * Real.log x / 4) / Real.pi) ∧
      Real.sqrt x ≤ x * sincWidth (Real.log x) := by
  have he := sincWidth_mul (Real.log x)
  rw [Real.exp_half, Real.exp_log hx] at he
  have h : x * sincWidth (Real.log x) = Real.sqrt x * ((3 * Real.log x / 4) / Real.pi) := by
    rw [← he, mul_left_comm, ← sq, Real.sq_sqrt hx.le, mul_comm]
  refine ⟨h, ?_⟩
  rw [h]
  exact
    le_mul_of_one_le_right (Real.sqrt_nonneg x)
      ((le_div_iff₀ Real.pi_pos).mpr (by linarith only [hl, Real.pi_lt_d4]))

/-- Divide the common bound by √x. The logarithm is less than two,
and the unit remainder costs at most 1/s² because the length is at least s. -/
private theorem sinc_divide {s h E : ℝ} (hs : 0 < s) (hh : s ≤ h) :
    (h * (s * E) + Real.log (2 * Real.pi) * h + 1) / h ≤ (E + 2 / s + 1 / s ^ 2) * s := by
  apply (div_le_iff₀ (hs.trans_le hh)).mpr
  have hlog : Real.log (2 * Real.pi) ≤ 2 := by linarith only [Analysis.log_two_mul_pi_lt]
  have hu : 1 ≤ 1 / s ^ 2 * s * h := by
    rw [sq, ← div_div, div_mul_cancel₀ _ hs.ne', one_div, inv_mul_eq_div]
    exact (one_le_div hs).mpr hh
  rw [add_mul, add_mul, add_mul E, div_mul_cancel₀ _ hs.ne']
  linarith only [hu, mul_le_mul_of_nonneg_right hlog (hs.le.trans hh)]

/-- For x ≥ 10^6 under RH the normalized absolute psi error is at most
the sinc main term plus the paired head, minus 1.1968, plus the explicit
rounding allowance. This is the shared input to the three log bands. -/
theorem psi_sinc_error (hRH : RiemannHypothesis) {x : ℝ} (hx : 1000000 ≤ x) :
    let L := Real.log x
    |Chebyshev.psi x - x| / Real.sqrt x ≤
      sincMain L + sincHeadCoeff L - 748 / 625 + sincAllowance L (sincWidth L) (Real.sqrt x) := by
  intro L
  have hp : 0 < x := by linarith only [hx]
  have hl := (sinc_log_range hx).1
  have hu := sincWidth_le_million hx
  obtain ⟨he, hh⟩ := sinc_length hp hl
  have ha : 1 < x - x * sincWidth L := by
    dsimp only [L]
    linarith only [hx, mul_le_mul_of_nonneg_left hu hp.le]
  have hs := Real.sqrt_pos.mpr hp
  apply (div_le_iff₀ hs).mpr
  apply (psi_sinc_central hRH hl hu (hs.trans_le hh) ha rfl).trans
  apply (add_le_add_right (sinc_divide (E := sincCentral L) hs hh) _).trans_eq
  rw [he]
  unfold sincMain sincCentral sincAllowance
  dsimp only [L]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
