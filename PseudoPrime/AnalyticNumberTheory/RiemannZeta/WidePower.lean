/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleInteger
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleEndpoints
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100PowerBounds

import all PseudoPrime.AnalyticNumberTheory.RiemannXi.CriticalNormalizedSign

/-! # Critical powers and sign changes up to height 787 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The reduced phase is at most 0.35 on the full height range.
A Taylor approximation and fourteen rounded squares suffice. -/
private theorem wide_phase_error (v : ℚ) (hv : |(v : ℝ)| ≤ 5600) :
    ‖Complex.exp (Complex.I * (v : ℂ)) -
          Analysis.rationalComplexCast (Analysis.rationalScaledPhase (10 ^ 21) v 20 14)‖ ≤
      (1 / 10000000000000 : ℝ) := by
  have hred : |((v / (2 : ℚ) ^ 14 : ℚ) : ℝ)| ≤ 7 / 20 := by
    norm_num only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, abs_div, abs_of_pos]
    linarith only [hv]
  have hp := pow_le_pow_left₀ (abs_nonneg ((v / (2 : ℚ) ^ 14 : ℚ) : ℝ)) hred 20
  have hsmall : ∀ j < 14, (Analysis.roundedSquareBudget (10 ^ 21) j : ℝ) ≤ 1 := by
    have hc : ∀ j : Fin 14, Analysis.roundedSquareBudget (10 ^ 21) j ≤ 1 := by decide +kernel
    intro j hj
    exact_mod_cast hc ⟨j, hj⟩
  have h :=
    Analysis.norm_scaled_phase_error (by norm_num only : 0 < 10 ^ 21) v 20 14
      (by
        norm_num only; linarith only [hred])
      (by
        norm_num only [Nat.factorial] at hp ⊢; nlinarith only [hp])
      hsmall
  norm_num only [Analysis.roundedSquareBudget, Rat.cast_div, Rat.cast_sub, Rat.cast_mul,
    Rat.cast_pow, Rat.cast_ofNat, Rat.cast_natCast] at h
  linarith only [h]

/-- The real factor has exponent between -11 and zero.
Six rounded squares suffice for this smaller interval. -/
private theorem wide_real_error (v : ℚ) (hv0 : v ≤ 0) (hv : |(v : ℝ)| ≤ 11) :
    ‖Complex.exp (v : ℂ) -
          Analysis.rationalComplexCast (Analysis.rationalScaledRealExp (10 ^ 21) v 18 6)‖ ≤
      (1 / 10000000000000 : ℝ) := by
  have hred : |((v / (2 : ℚ) ^ 6 : ℚ) : ℝ)| ≤ 1 / 5 := by
    norm_num only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, abs_div, abs_of_pos]
    linarith only [hv]
  have hp := pow_le_pow_left₀ (abs_nonneg ((v / (2 : ℚ) ^ 6 : ℚ) : ℝ)) hred 18
  have hsmall : ∀ j < 6, (Analysis.roundedSquareBudget (10 ^ 21) j : ℝ) ≤ 1 := by
    have hc : ∀ j : Fin 6, Analysis.roundedSquareBudget (10 ^ 21) j ≤ 1 := by decide +kernel
    intro j hj
    exact_mod_cast hc ⟨j, hj⟩
  have h :=
    Analysis.norm_scaled_real_exp_error (by norm_num only : 0 < 10 ^ 21) v hv0 18 6
      (by
        norm_num only; linarith only [hred])
      (by
        norm_num only [Nat.factorial] at hp ⊢; nlinarith only [hp])
      hsmall
  norm_num only [Analysis.roundedSquareBudget, Rat.cast_div, Rat.cast_sub, Rat.cast_mul,
    Rat.cast_pow, Rat.cast_ofNat, Rat.cast_natCast] at h
  linarith only [h]

/-- Combine the two factors for the rational log input q.
The bound covers every endpoint and base in the finite sum. -/
theorem wide_power_error (t q : ℚ) (ht0 : 0 ≤ t) (ht : t ≤ 787) (hq0 : 0 ≤ q) (hq : q ≤ 7) :
    ‖Complex.exp (-((((1 / 2 : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I)) * (q : ℂ)) -
          Analysis.rationalComplexCast (trianglePower t q)‖ ≤
      (3 / 10000000000000 : ℝ) := by
  let v : ℚ := -(1 / 2 : ℚ) * q
  let w : ℚ := -t * q
  have hv0 : v ≤ 0 := by
    dsimp only [v]; nlinarith only [hq0]
  have hvlo : -(11 : ℚ) ≤ v := by
    dsimp only [v]; nlinarith only [hq]
  have hprod := mul_le_mul ht hq hq0 (by norm_num only : (0 : ℚ) ≤ 787)
  have hw0 : w ≤ 0 := by
    dsimp only [w]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht0) hq0
  have hwlo : -(5600 : ℚ) ≤ w := by
    dsimp only [w]; nlinarith only [hprod]
  have hvR0 : (v : ℝ) ≤ 0 := by exact_mod_cast hv0
  have hvRlo : -(11 : ℝ) ≤ v := by exact_mod_cast hvlo
  have hwR0 : (w : ℝ) ≤ 0 := by exact_mod_cast hw0
  have hwRlo : -(5600 : ℝ) ≤ w := by exact_mod_cast hwlo
  have hv : |(v : ℝ)| ≤ 11 := abs_le.mpr ⟨hvRlo, by linarith only [hvR0]⟩
  have hw : |(w : ℝ)| ≤ 5600 := abs_le.mpr ⟨hwRlo, by linarith only [hwR0]⟩
  have ha : ‖Complex.exp (v : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_exp, ← Complex.ofReal_ratCast, Complex.ofReal_re]
    exact Real.exp_le_one_iff.mpr hvR0
  have hb : ‖Complex.exp (Complex.I * (w : ℂ))‖ ≤ 1 := by
    rw [← Complex.ofReal_ratCast, Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    norm_num only [zero_mul, sub_zero, Real.exp_zero, le_refl]
  have he := wide_real_error v hv0 hv
  have hf := wide_phase_error w hw
  have hp := norm_endpoint_product _ _ _ _ ha hb he hf
  have heq :
    (-((((1 / 2 : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I))) * (q : ℂ) =
      (v : ℂ) + Complex.I * (w : ℂ) := by
    dsimp only [v, w]
    simp only [Rat.cast_mul, Rat.cast_neg, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one,
      Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_one]
    rw [Complex.ofReal_ratCast]
    ring
  rw [heq, Complex.exp_add]
  change
    ‖Complex.exp (v : ℂ) * Complex.exp (Complex.I * (w : ℂ)) -
          Analysis.rationalComplexCast
            (Analysis.rationalComplexMul (Analysis.rationalScaledRealExp (10 ^ 21) v 18 6)
              (Analysis.rationalScaledPhase (10 ^ 21) w 20 14))‖ ≤
      _
  rw [Analysis.rationalComplexCast_mul]
  linarith only [hp]

/-- Transfer the rational approximation to the actual power using
an absolute logarithm error of at most 12 times 10⁻¹⁵. -/
theorem wide_power_log {t q : ℚ} (ht0 : 0 ≤ t) (ht : t ≤ 787) (hq0 : 0 ≤ q) (hq : q ≤ 7) {k : ℕ}
    (hk : 1 ≤ k) (hl : |Real.log k - (q : ℝ)| ≤ 12 / 10 ^ 15) :
    ‖(k : ℂ) ^ (-(↑(1 / 2 : ℝ) + ↑(t : ℝ) * Complex.I)) -
          Analysis.rationalComplexCast (trianglePower t q)‖ ≤
      1 / 10 ^ 11 := by
  let s := (↑(1 / 2 : ℝ) + ↑(t : ℝ) * Complex.I : ℂ)
  have hr : 0 ≤ s.re := by
    simp only [s, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
    norm_num only
  have hs : ‖s‖ ≤ 788 := by
    apply (norm_add_le _ _).trans
    have ht' : (t : ℝ) ≤ 787 := by exact_mod_cast ht
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos one_pos), norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by exact_mod_cast ht0 : (0 : ℝ) ≤ t),
      Complex.norm_I, mul_one]
    linarith only [ht']
  have he :=
    (norm_cpow_log_approx s hr k hk q hq0 hl).trans
      (mul_le_mul_of_nonneg_right hs (by norm_num only))
  exact
    (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add he (wide_power_error t q ht0 ht hq0 hq)).trans (by norm_num only))

/-- The rational function used in the finite sum approximates every
required power uniformly over the box height range. -/
theorem wide_powers {t : ℚ} (ht0 : 0 ≤ t) (ht : t ≤ 787) :
    TrianglePowers t (fun n ↦ trianglePower t (triangleLog n)) := by
  intro k hk
  obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp hk
  obtain ⟨hl, hu, he⟩ := triangle_log_error ha hb
  exact wide_power_log ht0 ht hl hu ha he

/-- On the height range of the boxes the main Gamma phase changes
by less than one hundredth over two millionths. Use a log ratio
to avoid differentiating the Gamma function. -/
private theorem wide_theta_main_short {a b : ℝ} (ha : 13 ≤ a) (hb : b ≤ 787) (hab : a < b)
    (hw : b - a ≤ 2 / 1000000) : |backlundThetaMain b - backlundThetaMain a| ≤ 1 / 100 := by
  have ha' : 0 < a := by linarith only [ha]
  have hb' := ha'.trans hab
  have hp := mul_pos two_pos Real.pi_pos
  have hq : 1 ≤ a / (2 * Real.pi) := by
    apply (le_div_iff₀ hp).mpr
    linarith only [ha, Real.pi_lt_four]
  have hu : a / (2 * Real.pi) ≤ 787 := by
    apply (div_le_iff₀ hp).mpr
    linarith only [hab, hb, Real.pi_gt_three]
  have hr : 1 ≤ b / a :=
    (le_div_iff₀ ha').mpr
      (by
        rw [one_mul]; exact hab.le)
  have hs : b / a - 1 ≤ 2 / 1000000 := by
    apply sub_le_iff_le_add.mpr
    apply (div_le_iff₀ ha').mpr
    linarith only [hw, ha]
  have h1 :=
    (Real.log_le_sub_one_of_pos (one_pos.trans_le hq)).trans (sub_le_self _ one_pos.le |>.trans hu)
  have h2 := (Real.log_le_sub_one_of_pos (one_pos.trans_le hr)).trans hs
  have he : Real.log (b / (2 * Real.pi)) = Real.log (b / a) + Real.log (a / (2 * Real.pi)) := by
    rw [Real.log_div hb'.ne' hp.ne', Real.log_div hb'.ne' ha'.ne', Real.log_div ha'.ne' hp.ne']
    ring
  rw [backlundThetaMain, backlundThetaMain, he]
  have hm := mul_le_mul hw h1 (Real.log_nonneg hq) (by norm_num only)
  have hn := mul_le_mul hb h2 (Real.log_nonneg hr) (by norm_num only)
  apply abs_le.mpr
  constructor
  · linarith only [hw, mul_nonneg (sub_nonneg.mpr hab.le) (Real.log_nonneg hq),
      mul_nonneg hb'.le (Real.log_nonneg hr)]
  · linarith only [hm, hn, hab]

/-- The exact phase difference lies inside the positive cosine arc.
The two Gamma remainders are individually at most 1/52. -/
private theorem wide_theta_short_cos {a b : ℝ} (ha : 13 ≤ a) (hb : b ≤ 787) (hab : a < b)
    (hw : b - a ≤ 2 / 1000000) : 0 < Real.cos (backlundTheta b - backlundTheta a) := by
  have he (t : ℝ) (ht : 13 ≤ t) : |backlundTheta t - backlundThetaMain t| ≤ 1 / 52 := by
    apply (RiemannXi.gamma_phase_error (by linarith only [ht] : 0 < t)).trans
    apply div_le_div_of_nonneg_left one_pos.le (by norm_num only)
    linarith only [ht]
  have h1 := abs_le.mp (he a ha)
  have h2 := abs_le.mp (he b (ha.trans hab.le))
  have h3 := abs_le.mp (wide_theta_main_short ha hb hab hw)
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, Real.pi_gt_three]

/-- A negative endpoint dot product forces a critical-line zeta zero
in the short interval. The exact Hardy phases are close enough to
preserve the sign of the product of the two real xi values. -/
theorem wide_zero_of_dot {a b : ℝ} (ha : 13 ≤ a) (hb : b ≤ 787) (hab : a < b)
    (hw : b - a ≤ 2 / 1000000)
    (hd :
      let z := riemannZeta (↑(1 / 2 : ℝ) + ↑a * Complex.I)
          let w := riemannZeta (↑(1 / 2 : ℝ) + ↑b * Complex.I)
          z.re * w.re + z.im * w.im < 0) :
    ∃ t ∈ Set.Ioo a b, riemannZeta (↑(1 / 2 : ℝ) + ↑t * Complex.I) = 0 := by
  obtain ⟨c, hc, hz, h1⟩ := RiemannXi.xi_rotated_re a
  obtain ⟨d, hd', hw', h2⟩ := RiemannXi.xi_rotated_re b
  dsimp only at hd
  rw [phase_dot _ _ _ _ hz hw'] at hd
  have hh := neg_of_mul_neg_right hd (wide_theta_short_cos ha hb hab hw).le
  apply RiemannXi.exists_critical_zeta_zero_of_sign hab
  dsimp only
  rw [h1, h2]
  rcases mul_neg_iff.mp hh with h | h
  · exact
      Or.inl
        ⟨mul_neg_of_neg_of_pos (neg_neg_of_pos hc) h.1,
          mul_pos_of_neg_of_neg (neg_neg_of_pos hd') h.2⟩
  · exact
      Or.inr
        ⟨mul_neg_of_neg_of_pos (neg_neg_of_pos hd') h.2,
          mul_pos_of_neg_of_neg (neg_neg_of_pos hc) h.1⟩

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
