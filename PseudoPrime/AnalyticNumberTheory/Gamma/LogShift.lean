/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.Gamma.VerticalBounds

/-! # Bounds for the logarithm of the Gamma norm under real shifts -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.Gamma

/-- On a disk of positive-real-part points, `digamma` has a primitive `g` whose real part
agrees with `log ‖Γ‖` everywhere on the disk.  This avoids the branch cut of `Complex.log`,
which is unsound to compose directly with `Γ` on a fixed-radius disk once `Γ`'s phase winds
fast enough (which happens for large imaginary part). -/
theorem exists_digamma_primitive_re_logGamma {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hball : ∀ w ∈ Metric.ball c r, 0 < w.re) :
    ∃ g : ℂ → ℂ,
      (∀ w ∈ Metric.ball c r, HasDerivAt g (Complex.digamma w) w) ∧
        ∀ w ∈ Metric.ball c r, (g w).re = Real.log ‖Complex.Gamma w‖ := by
  have hGammaDiffOn : DifferentiableOn ℂ Complex.Gamma (Metric.ball c r) := by
    intro w hw
    refine (Complex.differentiableAt_Gamma w ?_).differentiableWithinAt
    intro m hm
    have hwre := hball w hw
    rw [hm, Complex.neg_re, Complex.natCast_re] at hwre
    linarith only [hwre, (Nat.cast_nonneg m : (0 : ℝ) ≤ (m : ℝ))]
  have hGammaNe : ∀ w ∈ Metric.ball c r, Complex.Gamma w ≠ 0 := fun w hw =>
    Complex.Gamma_ne_zero_of_re_pos (hball w hw)
  have hdigammaEq : Complex.digamma = fun w => deriv Complex.Gamma w / Complex.Gamma w := by
    funext w
    rw [Complex.digamma_def, logDeriv_apply]
  have hdigammaDiffOn : DifferentiableOn ℂ Complex.digamma (Metric.ball c r) := by
    rw [hdigammaEq]
    exact (hGammaDiffOn.deriv Metric.isOpen_ball).div hGammaDiffOn hGammaNe
  obtain ⟨g, hgc, hg'⟩ :=
    (hdigammaDiffOn.isExactOn_ball).with_val_at c (Complex.log (Complex.Gamma c))
  set G : ℂ → ℂ := fun w => Complex.exp (g w) * (Complex.Gamma w)⁻¹ with hG_def
  have hGhasDerivAt : ∀ w ∈ Metric.ball c r, HasDerivAt G 0 w := by
    intro w hw
    have hgw := hg' w hw
    have hGammaNew := hGammaNe w hw
    have hderivGamma : deriv Complex.Gamma w = Complex.digamma w * Complex.Gamma w := by
      have hlog : Complex.digamma w = deriv Complex.Gamma w / Complex.Gamma w := by rw [hdigammaEq]
      rw [hlog, div_mul_cancel₀]
      exact hGammaNew
    have hGammaHasDeriv : HasDerivAt Complex.Gamma (Complex.digamma w * Complex.Gamma w) w := by
      rw [← hderivGamma]
      exact (hGammaDiffOn w hw).differentiableAt (Metric.isOpen_ball.mem_nhds hw) |>.hasDerivAt
    have hexpw :
      HasDerivAt (fun w => Complex.exp (g w)) (Complex.exp (g w) * Complex.digamma w) w := hgw.cexp
    have hinvw :
      HasDerivAt (fun w => (Complex.Gamma w)⁻¹)
        (-(Complex.digamma w * Complex.Gamma w) / (Complex.Gamma w) ^ 2) w :=
      hGammaHasDeriv.inv hGammaNew
    have hGw :
      HasDerivAt G
        (Complex.exp (g w) * Complex.digamma w * (Complex.Gamma w)⁻¹ +
          Complex.exp (g w) * (-(Complex.digamma w * Complex.Gamma w) / (Complex.Gamma w) ^ 2))
        w :=
      hexpw.mul hinvw
    have hzero :
      Complex.exp (g w) * Complex.digamma w * (Complex.Gamma w)⁻¹ +
          Complex.exp (g w) * (-(Complex.digamma w * Complex.Gamma w) / (Complex.Gamma w) ^ 2) =
        0 := by
      rw [neg_div, sq, mul_div_mul_right _ _ hGammaNew]
      ring
    rw [hzero] at hGw
    exact hGw
  have hGDiffOn : DifferentiableOn ℂ G (Metric.ball c r) := fun w hw =>
    (hGhasDerivAt w hw).differentiableAt.differentiableWithinAt
  have hderiv0 : (Metric.ball c r).EqOn (deriv G) 0 := fun w hw => (hGhasDerivAt w hw).deriv
  have hcmem : c ∈ Metric.ball c r := Metric.mem_ball_self hr
  have hGammaNec := hGammaNe c hcmem
  have hGc : G c = 1 := by
    change Complex.exp (g c) * (Complex.Gamma c)⁻¹ = 1
    rw [hgc, Complex.exp_log hGammaNec, mul_inv_cancel₀ hGammaNec]
  have hconst := fun w (hw : w ∈ Metric.ball c r) =>
    Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c r).isPreconnected hGDiffOn hderiv0
      hcmem hw
  refine ⟨g, hg', fun w hw => ?_⟩
  have hGw1 : G w = 1 := (hconst w hw).symm.trans hGc
  have hGammaNew := hGammaNe w hw
  have hexpeq : Complex.exp (g w) = Complex.Gamma w := by
    have : Complex.exp (g w) * (Complex.Gamma w)⁻¹ = 1 := hGw1
    exact (div_eq_one_iff_eq hGammaNew).mp this
  have hnormeq : Real.exp (g w).re = ‖Complex.Gamma w‖ := by rw [← Complex.norm_exp, hexpeq]
  have hpos : (0 : ℝ) < ‖Complex.Gamma w‖ := norm_pos_iff.mpr hGammaNew
  rw [← hnormeq, Real.log_exp]

/-- A uniform bound for `Real.Gamma` on `[1/2, 3/2]`, via convexity (the max of a convex function
on a segment is attained at an endpoint) and the exact value `Γ(1/2) = √π`. -/
theorem Gamma_le_sqrt_pi_of_mem_Icc {σ : ℝ} (hσ : σ ∈ Set.Icc (1 / 2 : ℝ) (3 / 2 : ℝ)) :
    Real.Gamma σ ≤ Real.sqrt Real.pi := by
  have h1 : Real.Gamma (3 / 2 : ℝ) ≤ Real.sqrt Real.pi := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 from by norm_num only, Real.Gamma_add_one (by norm_num only),
      Real.Gamma_one_half_eq]
    nlinarith only [Real.sqrt_nonneg Real.pi]
  have hconv :=
    Real.convexOn_Gamma.le_max_of_mem_Icc (by norm_num only [Set.mem_Ioi] : (1 / 2 : ℝ) ∈ Set.Ioi 0)
      (by norm_num only [Set.mem_Ioi] : (3 / 2 : ℝ) ∈ Set.Ioi 0) hσ
  rw [Real.Gamma_one_half_eq] at hconv
  exact hconv.trans (max_le (le_refl _) h1)

/-- **The horizontal-edge `Γ`-lower-bound gap, closed.** For any real `a ≥ 1` and `f` with
`|f| ≤ 1/2`, `-log‖Γ(a+f+it)‖` is controlled by `-log‖Γ(a+it)‖` plus an explicit correction, via
Borel-Carathéodory applied to a primitive of `digamma` on a disk of radius `3/4` around `a+it`,
stopping at the bound on the primitive's *variation* rather than continuing to the Cauchy estimate
for its derivative (which is all
`PseudoPrime.AnalyticNumberTheory.RiemannZeta.norm_digamma_one_add_mul_I_le` needed).
Combined with `Γ(n+it) = Γ(1+it) * ∏_{k=1}^{n-1}(k+it)` (so `‖Γ(n+it)‖ ≥ ‖Γ(1+it)‖` for `n : ℕ`,
`n ≥ 1`, via `Complex.norm_Gamma_le_norm_Gamma_add_of_one_le_re`),
applying this at `a := n` for the nearest integer `n` to `1+r`
covers *every* real part `1 + r` (`r ≥ 0`), not just `r ∈ [0, 1/2]` from a single center. -/
theorem neg_log_norm_Gamma_shift_le_of_abs_le_half {a : ℝ} (ha : 1 ≤ a) {f t : ℝ}
    (hf : |f| ≤ 1 / 2) :
    -Real.log ‖Complex.Gamma ((a : ℂ) + (f : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      -Real.log ‖Complex.Gamma ((a : ℂ) + (t : ℂ) * Complex.I)‖ +
        4 *
          (Real.log (max (Real.Gamma (a - 3 / 4)) (Real.Gamma (a + 3 / 4)) + 1) -
            Real.log ‖Complex.Gamma ((a : ℂ) + (t : ℂ) * Complex.I)‖) := by
  set c : ℂ := (a : ℂ) + (t : ℂ) * Complex.I with hc_def
  have hcre : c.re = a := by
    simp only [hc_def, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
  have hre_bound : ∀ w : ℂ, w ∈ Metric.ball c (3 / 4 : ℝ) → |w.re - a| < 3 / 4 := by
    intro w hw
    have hd : ‖w - c‖ < 3 / 4 := by simpa only [Metric.mem_ball, Complex.dist_eq] using hw
    have hle := Complex.abs_re_le_norm (w - c)
    rw [Complex.sub_re, hcre] at hle
    linarith only [hd, hle]
  have hball : ∀ w ∈ Metric.ball c (3 / 4 : ℝ), 0 < w.re := by
    intro w hw
    have := (abs_lt.mp (hre_bound w hw)).1
    linarith only [this, ha]
  obtain ⟨g, hg', hgRe⟩ :=
    exists_digamma_primitive_re_logGamma (by norm_num only : (0 : ℝ) < 3 / 4) hball
  set Gbound : ℝ := max (Real.Gamma (a - 3 / 4)) (Real.Gamma (a + 3 / 4)) + 1 with hGbound_def
  have hRe_le : ∀ w ∈ Metric.ball c (3 / 4 : ℝ), (g w).re ≤ Real.log Gbound := by
    intro w hw
    have hwre_mem : w.re ∈ Set.Icc (a - 3 / 4 : ℝ) (a + 3 / 4 : ℝ) := by
      have := abs_lt.mp (hre_bound w hw)
      constructor <;> linarith only [this.1, this.2]
    have hwre_pos : 0 < w.re := by linarith only [hwre_mem.1, ha]
    rw [hgRe w hw]
    have h1 : ‖Complex.Gamma w‖ ≤ Real.Gamma w.re := norm_Gamma_le_Gamma_re hwre_pos
    have h2 : Real.Gamma w.re ≤ max (Real.Gamma (a - 3 / 4)) (Real.Gamma (a + 3 / 4)) :=
      Real.convexOn_Gamma.le_max_of_mem_Icc (Set.mem_Ioi.mpr (by linarith only [ha]))
        (Set.mem_Ioi.mpr (by linarith only [ha])) hwre_mem
    apply Real.log_le_log (norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hwre_pos))
    calc
      ‖Complex.Gamma w‖ ≤ Real.Gamma w.re := h1
      _ ≤ max (Real.Gamma (a - 3 / 4)) (Real.Gamma (a + 3 / 4)) := h2
      _ ≤ Gbound := by
        rw [hGbound_def]
        linarith only []
  have hccenter : c ∈ Metric.ball c (3 / 4 : ℝ) := Metric.mem_ball_self (by norm_num only)
  set M : ℝ := Real.log Gbound - (g c).re with hM_def
  have hMpos : 0 < M := by
    have hle := hRe_le c hccenter
    rw [hgRe c hccenter] at hle
    have hGammaCne : Complex.Gamma c ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (hball c hccenter)
    have hGammaC_le : ‖Complex.Gamma c‖ ≤ Real.Gamma c.re :=
      norm_Gamma_le_Gamma_re (hball c hccenter)
    rw [hcre] at hGammaC_le
    have hGammaC_le_max : Real.Gamma a ≤ max (Real.Gamma (a - 3 / 4)) (Real.Gamma (a + 3 / 4)) :=
      Real.convexOn_Gamma.le_max_of_mem_Icc (Set.mem_Ioi.mpr (by linarith only [ha]))
        (Set.mem_Ioi.mpr (by linarith only [ha])) (by constructor <;> linarith only [])
    have hlt : Real.log ‖Complex.Gamma c‖ < Real.log Gbound := by
      apply Real.log_lt_log (norm_pos_iff.mpr hGammaCne)
      calc
        ‖Complex.Gamma c‖ ≤ Real.Gamma a := hGammaC_le
        _ ≤ max (Real.Gamma (a - 3 / 4)) (Real.Gamma (a + 3 / 4)) := hGammaC_le_max
        _ < Gbound := by
          rw [hGbound_def]
          linarith only []
    rw [hgRe c hccenter] at hM_def
    linarith only [hlt, hM_def]
  set h : ℂ → ℂ := fun z => g (c + z) - g c with hh_def
  have hgc_shift_diffOn : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) (3 / 4 : ℝ)) := by
    intro z hz
    have hcz_mem : c + z ∈ Metric.ball c (3 / 4 : ℝ) := by
      simpa only [Metric.mem_ball, dist_self_add_left, dist_zero_right] using hz
    have : DifferentiableAt ℂ (fun z => g (c + z)) z :=
      ((hg' (c + z) hcz_mem).differentiableAt).comp z (((differentiableAt_id).const_add c))
    exact (this.sub_const (g c)).differentiableWithinAt
  have hh0 : h 0 = 0 := by simp only [hh_def, add_zero, sub_self]
  have hh_bound : ∀ z ∈ Metric.ball (0 : ℂ) (3 / 4 : ℝ), (h z).re ≤ M := by
    intro z hz
    have hcz_mem : c + z ∈ Metric.ball c (3 / 4 : ℝ) := by
      simpa only [Metric.mem_ball, dist_self_add_left, dist_zero_right] using hz
    have := hRe_le (c + z) hcz_mem
    simp only [hh_def, Complex.sub_re]
    linarith only [this, hM_def]
  have hz_eq : ‖(f : ℂ)‖ = |f| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have hz_lt : ‖(f : ℂ)‖ < (3 / 4 : ℝ) := by
    rw [hz_eq]
    linarith only [hf]
  have hz_mem : (f : ℂ) ∈ Metric.ball (0 : ℂ) (3 / 4 : ℝ) := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hz_lt
  have hBC :=
    Complex.borelCaratheodory_zero hMpos hgc_shift_diffOn (fun w hw => hh_bound w hw)
      (by norm_num only) hz_mem hh0
  rw [hz_eq] at hBC
  have hfle : |f| / (3 / 4 - |f|) ≤ 2 := by
    rw [div_le_iff₀ (by linarith only [hf])]
    linarith only [hf]
  have hBC' : ‖h (f : ℂ)‖ ≤ 4 * M := by
    calc
      ‖h (f : ℂ)‖ ≤ 2 * M * |f| / (3 / 4 - |f|) := hBC
      _ = 2 * M * (|f| / (3 / 4 - |f|)) := by ring
      _ ≤ 2 * M * 2 := mul_le_mul_of_nonneg_left hfle (mul_nonneg (by norm_num only) hMpos.le)
      _ = 4 * M := by ring
  have hcf_mem : c + (f : ℂ) ∈ Metric.ball c (3 / 4 : ℝ) := by
    rw [Metric.mem_ball, dist_eq_norm]
    simpa only [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs] using hz_lt
  have hre_diff :
    (h (f : ℂ)).re = Real.log ‖Complex.Gamma (c + (f : ℂ))‖ - Real.log ‖Complex.Gamma c‖ := by
    rw [hh_def]
    simp only [Complex.sub_re]
    rw [hgRe (c + (f : ℂ)) hcf_mem, hgRe c hccenter]
  have hre_abs_le : |(h (f : ℂ)).re| ≤ 4 * M := (Complex.abs_re_le_norm _).trans hBC'
  have hre_ge : -(4 * M) ≤ (h (f : ℂ)).re := (abs_le.mp hre_abs_le).1
  rw [hre_diff] at hre_ge
  have hMeq : M = Real.log Gbound - Real.log ‖Complex.Gamma c‖ := by rw [hM_def, hgRe c hccenter]
  rw [show c + (f : ℂ) = (a : ℂ) + (f : ℂ) + (t : ℂ) * Complex.I from by
      rw [hc_def]
      ring] at hre_ge
  rw [hMeq, hGbound_def] at hre_ge
  linarith only [hre_ge]

/--
For `0≤f<1` and any real height, the negative log-Gamma norm at `1+f+it` is
bounded by five times its value at `1+it` plus the stated fixed Gamma correction.
Use the radius-three-quarter primitive estimate at center one when `f≤1/2`, and
at center two otherwise; recurrence compares the second center with the first.
This supplies a bound for fractional shifts before extending to arbitrary nonnegative shifts.
-/
theorem neg_log_Gamma_shift_lt_one_bound {f t : ℝ} (hf0 : 0 ≤ f) (hf1 : f < 1) :
    -Real.log ‖Complex.Gamma (1 + (f : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      5 * (-Real.log ‖Complex.Gamma (1 + (t : ℂ) * Complex.I)‖) +
        4 *
          Real.log
            (max (max (Real.Gamma (1 / 4)) (Real.Gamma (7 / 4)))
                (max (Real.Gamma (5 / 4)) (Real.Gamma (11 / 4))) +
              1) := by
  set GboundFull : ℝ :=
    max (max (Real.Gamma (1 / 4)) (Real.Gamma (7 / 4)))
        (max (Real.Gamma (5 / 4)) (Real.Gamma (11 / 4))) +
      1 with
    hGboundFull_def
  have hGamma14_pos : (0 : ℝ) < Real.Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num only)
  have hGamma54_pos : (0 : ℝ) < Real.Gamma (5 / 4) := Real.Gamma_pos_of_pos (by norm_num only)
  have hGammaMax1_pos : (0 : ℝ) < max (Real.Gamma (1 / 4)) (Real.Gamma (7 / 4)) :=
    lt_of_lt_of_le hGamma14_pos (le_max_left _ _)
  have hGammaMax2_pos : (0 : ℝ) < max (Real.Gamma (5 / 4)) (Real.Gamma (11 / 4)) :=
    lt_of_lt_of_le hGamma54_pos (le_max_left _ _)
  have hGbound1_pos : (0 : ℝ) < max (Real.Gamma (1 / 4)) (Real.Gamma (7 / 4)) + 1 :=
    add_pos_of_pos_of_nonneg hGammaMax1_pos (by norm_num only)
  have hGbound2_pos : (0 : ℝ) < max (Real.Gamma (5 / 4)) (Real.Gamma (11 / 4)) + 1 :=
    add_pos_of_pos_of_nonneg hGammaMax2_pos (by norm_num only)
  have hGboundFull_pos : 0 < GboundFull := by
    rw [hGboundFull_def]
    exact
      add_pos_of_pos_of_nonneg (lt_of_lt_of_le hGammaMax1_pos (le_max_left _ _)) (by norm_num only)
  have hle1 : max (Real.Gamma (1 / 4)) (Real.Gamma (7 / 4)) + 1 ≤ GboundFull := by
    have :=
      le_max_left (max (Real.Gamma (1 / 4)) (Real.Gamma (7 / 4)))
        (max (Real.Gamma (5 / 4)) (Real.Gamma (11 / 4)))
    rw [hGboundFull_def]
    linarith only [this]
  have hle2 : max (Real.Gamma (5 / 4)) (Real.Gamma (11 / 4)) + 1 ≤ GboundFull := by
    have :=
      le_max_right (max (Real.Gamma (1 / 4)) (Real.Gamma (7 / 4)))
        (max (Real.Gamma (5 / 4)) (Real.Gamma (11 / 4)))
    rw [hGboundFull_def]
    linarith only [this]
  by_cases hf : f ≤ 1 / 2
  · have hbound :=
      neg_log_norm_Gamma_shift_le_of_abs_le_half (a := 1) (le_refl 1) (f := f) (t := t)
        (by
          rw [abs_of_nonneg hf0]
          exact hf)
    push_cast at hbound
    norm_num only at hbound
    have hlog_le :
      Real.log (max (Real.Gamma (1 / 4)) (Real.Gamma (7 / 4)) + 1) ≤ Real.log GboundFull :=
      Real.log_le_log hGbound1_pos hle1
    linarith only [hbound, hlog_le]
  · push Not at hf
    set f' : ℝ := f - 1 with hf'_def
    have hf'abs : |f'| ≤ 1 / 2 := by
      rw [abs_of_nonpos (by linarith only [hf1, hf'_def]), hf'_def]
      linarith only [hf]
    have hbound :=
      neg_log_norm_Gamma_shift_le_of_abs_le_half (a := 2) (by norm_num only) (f := f') (t := t)
        hf'abs
    push_cast at hbound
    norm_num only at hbound
    have heq : (2 : ℂ) + (f' : ℂ) + (t : ℂ) * Complex.I = 1 + (f : ℂ) + (t : ℂ) * Complex.I := by
      have : (f' : ℂ) = (f : ℂ) - 1 := by
        rw [hf'_def]
        push_cast
        ring
      rw [this]
      ring
    rw [heq] at hbound
    have hlog_le2 :
      Real.log (max (Real.Gamma (5 / 4)) (Real.Gamma (11 / 4)) + 1) ≤ Real.log GboundFull :=
      Real.log_le_log hGbound2_pos hle2
    have hone_ne : (1 : ℂ) + (t : ℂ) * Complex.I ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
        mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.zero_re,
        one_ne_zero] at this
    have hgamma_eq :
      Complex.Gamma (1 + (t : ℂ) * Complex.I + 1) =
        (1 + (t : ℂ) * Complex.I) * Complex.Gamma (1 + (t : ℂ) * Complex.I) :=
      Complex.Gamma_add_one _ hone_ne
    have hshift : (1 : ℂ) + (t : ℂ) * Complex.I + 1 = 2 + (t : ℂ) * Complex.I := by ring
    rw [hshift] at hgamma_eq
    have hnorm_one_it : (1 : ℝ) ≤ ‖(1 : ℂ) + (t : ℂ) * Complex.I‖ := by
      have hre : ((1 : ℂ) + (t : ℂ) * Complex.I).re = 1 := by
        simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
          mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
      have := Complex.abs_re_le_norm ((1 : ℂ) + (t : ℂ) * Complex.I)
      rw [hre] at this
      simpa only [ge_iff_le, abs_one] using this
    have hnorm_ge :
      ‖Complex.Gamma (1 + (t : ℂ) * Complex.I)‖ ≤ ‖Complex.Gamma (2 + (t : ℂ) * Complex.I)‖ := by
      rw [hgamma_eq, norm_mul]
      exact le_mul_of_one_le_left (norm_nonneg _) hnorm_one_it
    have hGamma1_ne : Complex.Gamma (1 + (t : ℂ) * Complex.I) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos
        (by
          simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
            Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
            zero_lt_one])
    have hneg_log_ge :
      -Real.log ‖Complex.Gamma (2 + (t : ℂ) * Complex.I)‖ ≤
        -Real.log ‖Complex.Gamma (1 + (t : ℂ) * Complex.I)‖ := by
      have := Real.log_le_log (norm_pos_iff.mpr hGamma1_ne) hnorm_ge
      linarith only [this]
    linarith only [hbound, hlog_le2, hneg_log_ge]

/-- Adding a natural number to a complex argument with real part at least one cannot
decrease the Gamma norm. At each step the recurrence multiplies it by a norm at least one. -/
private theorem norm_Gamma_le_add_nat {s : ℂ} (hs : 1 ≤ s.re) (n : ℕ) :
    ‖Complex.Gamma s‖ ≤ ‖Complex.Gamma (s + n)‖ := by
  induction n with
  | zero => rw [Nat.cast_zero, add_zero]
  | succ n
    ih =>
    have hre : 1 ≤ (s + n).re := by
      rw [Complex.add_re, Complex.natCast_re]
      exact hs.trans (le_add_of_nonneg_right (Nat.cast_nonneg n))
    have hz := hre.trans (Complex.re_le_norm _)
    rw [Nat.cast_succ, ← add_assoc,
      Complex.Gamma_add_one _ (norm_pos_iff.mp (zero_lt_one.trans_le hz)), norm_mul]
    exact ih.trans (le_mul_of_one_le_left (norm_nonneg _) hz)

/-- For nonnegative `r`, split `r` into its natural and fractional parts.
Gamma recurrence transfers the lower norm bound on fractional shifts to `1+r+it`,
with a bound independent of `r`. -/
theorem neg_log_Gamma_shift_nonneg_bound {r t : ℝ} (hr : 0 ≤ r) :
    -Real.log ‖Complex.Gamma (1 + (r : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      5 * (-Real.log ‖Complex.Gamma (1 + (t : ℂ) * Complex.I)‖) +
        4 *
          Real.log
            (max (max (Real.Gamma (1 / 4)) (Real.Gamma (7 / 4)))
                (max (Real.Gamma (5 / 4)) (Real.Gamma (11 / 4))) +
              1) := by
  set n : ℕ := ⌊r⌋₊ with hn_def
  set f : ℝ := r - n with hf_def
  have hn_le : (n : ℝ) ≤ r := Nat.floor_le hr
  have hn_lt : r < n + 1 := Nat.lt_floor_add_one r
  have hf0 : 0 ≤ f := by
    rw [hf_def]
    exact sub_nonneg.mpr hn_le
  have hf1 : f < 1 := by
    rw [hf_def]
    linarith only [hn_lt]
  have hfn : f + n = r := by
    rw [hf_def]
    ring
  have hzre : (1 : ℝ) ≤ (1 + (f : ℂ) + (t : ℂ) * Complex.I).re := by
    simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
    exact le_add_of_nonneg_right hf0
  have hstep := norm_Gamma_le_add_nat hzre n
  have heq :
    (1 : ℂ) + (f : ℂ) + (t : ℂ) * Complex.I + (n : ℕ) = 1 + (r : ℂ) + (t : ℂ) * Complex.I := by
    have : ((n : ℕ) : ℂ) = (n : ℝ) := by
      push_cast
      ring
    rw [this,
      show ((r : ℝ) : ℂ) = ((f : ℝ) : ℂ) + ((n : ℝ) : ℂ) from by
        rw [← hfn]
        push_cast
        ring]
    ring
  rw [heq] at hstep
  have hGammaf_ne : Complex.Gamma (1 + (f : ℂ) + (t : ℂ) * Complex.I) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (lt_of_lt_of_le (by norm_num only : (0 : ℝ) < 1) hzre)
  have hneg_log_ge :
    -Real.log ‖Complex.Gamma (1 + (r : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      -Real.log ‖Complex.Gamma (1 + (f : ℂ) + (t : ℂ) * Complex.I)‖ := by
    have := Real.log_le_log (norm_pos_iff.mpr hGammaf_ne) hstep
    linarith only [this]
  linarith only [hneg_log_ge, neg_log_Gamma_shift_lt_one_bound (t := t) hf0 hf1]

/-- There are constants giving an affine-in-`|t|` upper bound for
`-log ‖Γ(1+r+it)‖`, simultaneously for all `r ≥ 0` and real `t`. -/
theorem exists_neg_log_Gamma_shift_bound :
    ∃ C₁ : ℝ,
      ∀ r t : ℝ,
        0 ≤ r →
          -Real.log ‖Complex.Gamma (1 + (r : ℂ) + (t : ℂ) * Complex.I)‖ ≤
            C₁ + 5 * Real.pi * |t| / 2 := by
  obtain ⟨C₀, hC₀⟩ := exists_neg_log_Gamma_one_linear_bound
  refine
    ⟨5 * C₀ +
        4 *
          Real.log
            (max (max (Real.Gamma (1 / 4)) (Real.Gamma (7 / 4)))
                (max (Real.Gamma (5 / 4)) (Real.Gamma (11 / 4))) +
              1),
      fun r t hr => ?_⟩
  have h1 := neg_log_Gamma_shift_nonneg_bound (r := r) (t := t) hr
  have h2 := hC₀ t
  linarith only [h1, h2]

end PseudoPrime.AnalyticNumberTheory.Gamma
