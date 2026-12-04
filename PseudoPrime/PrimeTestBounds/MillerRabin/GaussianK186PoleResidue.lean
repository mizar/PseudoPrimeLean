/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module
public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK186SecondPole
import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.PoissonZeroSum
public import PseudoPrime.AnalyticNumberTheory.GRH.Definition
import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.CompletedVariableGapBounds

/-! # Completed logarithmic derivatives at a K186 second-harmonic pole -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- At a point to the right of the critical line after shifting by one half,
individual RH supplies the nonvanishing needed for the shifted logarithmic derivative. -/
private theorem k186_logDeriv_continuous {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hRH : AnalyticNumberTheory.GRH.DirichletRiemannHypothesis χ) (hp : χ.IsPrimitive) (hne : χ ≠ 1)
    {z : ℂ} (hz : 0 < z.re) (A : ℂ) :
    ContinuousAt (fun w : ℂ ↦ logDeriv χ.completedLFunction (w + 1 / 2) + A) z := by
  let s : ℂ := z + 1 / 2
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  have hs : 1 / 2 < s.re := by
    simp only [s, hhalf, Complex.add_re, Complex.ofReal_re]
    linarith only [hz]
  have hF := (DirichletCharacter.differentiable_completedLFunction hne).analyticAt s
  have hF₀ : χ.completedLFunction s ≠ 0 := fun h ↦
    hs.ne'
      (AnalyticNumberTheory.DirichletLFunction.completed_zero_re_eq_half_of_RH hRH hp
        (inv_ne_one.mpr hne) h)
  have hl : ContinuousAt (logDeriv χ.completedLFunction) s := by
    unfold logDeriv
    exact (hF.deriv.div hF hF₀).continuousAt
  have he : ContinuousAt (fun w : ℂ ↦ w + 1 / 2) z := continuousAt_id.add continuousAt_const
  have hcomp : ContinuousAt ((logDeriv χ.completedLFunction) ∘ (fun w : ℂ ↦ w + 1 / 2)) z :=
    ContinuousAt.comp (g := logDeriv χ.completedLFunction) (f := fun w : ℂ ↦ w + 1 / 2) hl he
  exact hcomp.add_const A

/-- A continuous multiplier contributes its value at the pole to the normalized limit. -/
private theorem k186_product_limit {z R : ℂ} {X : ℝ} {G : ℂ → ℂ} (hG : ContinuousAt G z)
    (h :
      Filter.Tendsto
        (fun w ↦ (w - z) * (HighGaussianKernel.k186.secondKernel w * (X : ℂ) ^ (2 * w)))
        (nhdsWithin z ({z}ᶜ)) (nhds (R * (X : ℂ) ^ (2 * z)))) :
    Filter.Tendsto
      (fun w ↦ (w - z) * (HighGaussianKernel.k186.secondKernel w * (X : ℂ) ^ (2 * w) * G w))
      (nhdsWithin z ({z}ᶜ)) (nhds (R * (X : ℂ) ^ (2 * z) * G z)) := by
  simpa only [mul_assoc] using h.mul (hG.tendsto.mono_left nhdsWithin_le_nhds)

/-- At distance at least one third and at most one to the right of the critical line,
and height at most one, the Poisson kernel dominates one ninth of the anchor kernel. -/
private theorem poisson_compare {s ρ : ℂ} (hs : 1 / 3 ≤ s.re - 1 / 2) (hu : s.re - 1 / 2 ≤ 1)
    (ht : |s.im| ≤ 1) (hρ : ρ.re = 1 / 2) :
    (1 / 9 : ℝ) * ((1 : ℝ) / Complex.normSq (((3 / 2 : ℝ) : ℂ) - ρ)) ≤
      (s.re - 1 / 2) / Complex.normSq (s - ρ) := by
  have ht' : s.im ^ 2 ≤ 1 := by
    have h := mul_self_le_mul_self (abs_nonneg s.im) ht
    simpa only [← pow_two, sq_abs, one_pow] using h
  have hu' : (s.re - 1 / 2) ^ 2 ≤ 1 := by
    have h := pow_le_pow_left₀ (by linarith only [hs]) hu 2
    simpa only [one_pow] using h
  have hb : Complex.normSq (((3 / 2 : ℝ) : ℂ) - ρ) = 1 + ρ.im ^ 2 := by
    rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      hρ]
    ring
  have hnn : 0 < Complex.normSq (s - ρ) := by
    rw [Complex.normSq_pos, sub_ne_zero]
    intro e
    have h := congrArg Complex.re e
    rw [hρ] at h
    linarith only [h, hs]
  have hden : Complex.normSq (s - ρ) ≤ 3 * (1 + ρ.im ^ 2) := by
    rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hρ]
    nlinarith only [hu', ht', sq_nonneg (s.im + ρ.im), sq_nonneg ρ.im]
  rw [hb, mul_one_div]
  apply (div_le_div_iff₀ (by linarith only [sq_nonneg ρ.im]) hnn).mpr
  have hprod :=
    mul_nonneg (show 0 ≤ s.re - 1 / 2 - 1 / 3 by linarith only [hs])
      (show 0 ≤ 1 + ρ.im ^ 2 by linarith only [sq_nonneg ρ.im])
  nlinarith only [hprod, hden]

/-- At the real anchor 3/2 the completed logarithmic derivative has norm at most 20,
uniformly over nonprincipal characters, by the right-half-plane Euler and Gamma bounds. -/
private theorem anchor_logDeriv_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hne : χ ≠ 1) :
    ‖logDeriv χ.completedLFunction (((3 / 2 : ℝ) : ℂ))‖ ≤ 20 := by
  have h :=
    AnalyticNumberTheory.DirichletLFunction.completedLogDeriv_right_gap_log hne (σ := 3 / 2)
      (by norm_num only) (by norm_num only) 0
  simp only [Complex.ofReal_zero, mul_zero, add_zero, abs_zero] at h
  have hl := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num only)
  linarith only [h, hl]

/-- Compare completed Poisson weights at the chosen point and the anchor at 3/2.
The anchored conductor estimate gives a uniform lower bound on the conductor-completed
logarithmic derivative in the stated rectangle. -/
private theorem re_conductor_logDeriv_lower :
    ∀ (q : ℕ) [NeZero q],
      2 ≤ q →
        ∀ χ : DirichletCharacter ℂ q,
          AnalyticNumberTheory.GRH.DirichletRiemannHypothesis χ →
            χ.IsPrimitive →
            χ ≠ 1 →
            ∀ s : ℂ,
              1 / 3 ≤ s.re - 1 / 2 →
                s.re - 1 / 2 ≤ 1 →
                |s.im| ≤ 1 →
                Real.log q / 18 - 20 / 9 ≤
                  (logDeriv χ.completedLFunction s).re + Real.log q / 2 := by
  intro q _ hq χ hRH hp hne s hs hu ht
  let t : ℂ := (3 / 2 : ℝ)
  let D := fun ρ : ℂ ↦ (MeromorphicOn.divisor χ.completedLFunction Set.univ ρ : ℝ)
  let P := fun u ρ : ℂ ↦ D ρ * ((u.re - 1 / 2) / Complex.normSq (u - ρ))
  have hhalf : 1 / 2 < s.re := by linarith only [hs]
  have htHalf : 1 / 2 < t.re := by norm_num only [t, Complex.ofReal_re]
  have hinv := inv_ne_one.mpr hne
  have hsum (u : ℂ) (hu' : 1 / 2 < u.re) :
    (∑' ρ : ℂ, P u ρ) = (logDeriv χ.completedLFunction u).re + Real.log q / 2 :=
    AnalyticNumberTheory.DirichletLFunction.completed_poissonSum_eq_logDeriv_re hq hRH hp hne hinv
      hu'
  have hS (u : ℂ) (hu' : 1 / 2 < u.re) : Summable (P u) :=
    AnalyticNumberTheory.DirichletLFunction.summable_completed_poisson_terms hq hRH hp hne hinv hu'
  have hcomp : (1 / 9 : ℝ) * (∑' ρ, P t ρ) ≤ ∑' ρ, P s ρ := by
    rw [← tsum_mul_left]
    refine ((hS t htHalf).mul_left _).tsum_le_tsum (fun ρ ↦ ?_) (hS s hhalf)
    by_cases hD : MeromorphicOn.divisor χ.completedLFunction Set.univ ρ = 0
    · simp only [P, D, hD, Int.cast_zero, zero_mul, mul_zero, le_refl]
    · have hd : 0 ≤ D ρ := by
        dsimp only [D]
        rw [AnalyticNumberTheory.DirichletLFunction.completed_divisor_eq_orderNat hne,
          Int.cast_natCast]
        exact Nat.cast_nonneg _
      have hz := AnalyticNumberTheory.DirichletLFunction.completed_zero_of_divisor_ne_zero hne hD
      have hre :=
        AnalyticNumberTheory.DirichletLFunction.completed_zero_re_eq_half_of_RH hRH hp hinv hz
      calc
        _ = D ρ * ((1 / 9) * (1 / Complex.normSq (t - ρ))) := by
          simp only [P, t, Complex.ofReal_re, (show (3 / 2 : ℝ) - 1 / 2 = 1 by norm_num only)]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (poisson_compare hs hu ht hre) hd
  rw [hsum t htHalf, hsum s hhalf] at hcomp
  have ha := anchor_logDeriv_le hne
  have hbase := abs_le.mp ((Complex.abs_re_le_norm _).trans ha)
  dsimp only [t] at hcomp
  linarith only [hbase.1, hcomp]

/-- Subtract the resolvents at two points to the right of the critical line. In the
specified rectangle, the norm of this difference is bounded by fourteen anchor weights. -/
private theorem norm_resolvent_diff_le {s ρ : ℂ} (hs : 1 / 3 ≤ s.re - 1 / 2) (hu : s.re - 1 / 2 ≤ 1)
    (ht : |s.im| ≤ 1) (hr : ρ.re = 1 / 2) :
    let t : ℂ := (3 / 2 : ℝ)
    ‖1 / (s - ρ) - 1 / (t - ρ)‖ ≤ 14 * (1 / Complex.normSq (t - ρ)) := by
  intro t
  have hsl : (1 / 3 : ℝ) ≤ ‖s - ρ‖ := by
    have h := Complex.re_le_norm (s - ρ)
    rw [Complex.sub_re, hr] at h
    exact hs.trans h
  have ht₀ : t - ρ ≠ 0 := by
    intro h
    have he := congrArg Complex.re (sub_eq_zero.mp h)
    simp only [t, Complex.ofReal_re, hr] at he
    norm_num only at he
  have hs₀ : s - ρ ≠ 0 := norm_pos_iff.mp ((by norm_num only : (0 : ℝ) < 1 / 3).trans_le hsl)
  have hdist : ‖s - t‖ ≤ 2 := by
    have h := Complex.norm_le_abs_re_add_abs_im (s - t)
    simp only [t, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      sub_zero] at h
    have ha : |s.re - 3 / 2| ≤ 1 := abs_le.mpr ⟨by linarith only [hs], by linarith only [hu]⟩
    linarith only [h, ha, ht]
  have hcomp : ‖t - ρ‖ ≤ 7 * ‖s - ρ‖ := by
    have he : t - ρ = (t - s) + (s - ρ) := by ring
    rw [he]
    have h := norm_add_le (t - s) (s - ρ)
    rw [norm_sub_rev t s] at h
    linarith only [h, hsl, hdist]
  have he : 1 / (s - ρ) - 1 / (t - ρ) = (t - s) / ((s - ρ) * (t - ρ)) := by
    field_simp [hs₀, ht₀]
    ring
  rw [he, norm_div, norm_mul, norm_sub_rev t s, Complex.normSq_eq_norm_sq, mul_one_div]
  have hp : 0 < ‖t - ρ‖ := norm_pos_iff.mpr ht₀
  have hq : 0 < ‖s - ρ‖ := norm_pos_iff.mpr hs₀
  rw [div_le_div_iff₀ (mul_pos hq hp) (pow_pos hp 2)]
  have hmul := mul_le_mul hdist hcomp hp.le (by norm_num only : (0 : ℝ) ≤ 2)
  have ht' := mul_le_mul_of_nonneg_right hmul hp.le
  nlinarith only [ht']

/-- Under individual RH, the completed logarithmic derivative throughout the rectangle
has norm at most 300 plus seven times the logarithm of the modulus. -/
private theorem completed_logDeriv_rect_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hq : 2 ≤ q) (hRH : AnalyticNumberTheory.GRH.DirichletRiemannHypothesis χ) (hp : χ.IsPrimitive)
    (hne : χ ≠ 1) {s : ℂ} (hs : 1 / 3 ≤ s.re - 1 / 2) (hu : s.re - 1 / 2 ≤ 1) (ht : |s.im| ≤ 1) :
    ‖logDeriv χ.completedLFunction s‖ ≤ 300 + 7 * Real.log q := by
  let t : ℂ := (3 / 2 : ℝ)
  let D := MeromorphicOn.divisor χ.completedLFunction Set.univ
  let P := fun ρ : ℂ ↦ (D ρ : ℝ) * ((t.re - 1 / 2) / Complex.normSq (t - ρ))
  let f := fun ρ : ℂ ↦ (D ρ : ℂ) * (1 / (s - ρ) - 1 / (t - ρ))
  have hinv := inv_ne_one.mpr hne
  have hs' : 1 / 2 < s.re := by linarith only [hs]
  have ht' : 1 / 2 < t.re := by norm_num only [t, Complex.ofReal_re]
  have hP : Summable P :=
    AnalyticNumberTheory.DirichletLFunction.summable_completed_poisson_terms hq hRH hp hne hinv ht'
  have hsum : (∑' ρ, P ρ) = (logDeriv χ.completedLFunction t).re + Real.log q / 2 :=
    AnalyticNumberTheory.DirichletLFunction.completed_poissonSum_eq_logDeriv_re hq hRH hp hne hinv
      ht'
  have hterm (ρ : ℂ) : ‖f ρ‖ ≤ 14 * P ρ := by
    by_cases hD : D ρ = 0
    · simp only [f, P, hD, Int.cast_zero, zero_mul, norm_zero, mul_zero, le_refl]
    have hρ :=
      AnalyticNumberTheory.DirichletLFunction.completed_zero_re_eq_half_of_RH hRH hp hinv
        (AnalyticNumberTheory.DirichletLFunction.completed_zero_of_divisor_ne_zero hne hD)
    have hm : 0 ≤ (D ρ : ℝ) := by
      dsimp only [D]
      rw [AnalyticNumberTheory.DirichletLFunction.completed_divisor_eq_orderNat hne,
        Int.cast_natCast]
      exact Nat.cast_nonneg _
    dsimp only [f, P]
    rw [norm_mul, Complex.norm_intCast, abs_of_nonneg hm]
    have hcmp := mul_le_mul_of_nonneg_left (norm_resolvent_diff_le hs hu ht hρ) hm
    refine hcmp.trans_eq ?_
    have ht₀ : t.re - 1 / 2 = 1 := by norm_num only [t, Complex.ofReal_re]
    rw [ht₀]
    ring
  have hf : Summable (fun ρ ↦ ‖f ρ‖) :=
    (hP.mul_left 14).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  have hbase : ‖logDeriv χ.completedLFunction t‖ ≤ 20 := anchor_logDeriv_le hne
  have hdiff :
    ‖logDeriv χ.completedLFunction s - logDeriv χ.completedLFunction t‖ ≤
      14 * (20 + Real.log q / 2) := by
    rw [AnalyticNumberTheory.DirichletLFunction.completedLogDeriv_resolvent_eq_RH hq hRH hp hne hinv
        hs' ht']
    refine (norm_tsum_le_tsum_norm hf).trans ((hf.tsum_le_tsum hterm (hP.mul_left 14)).trans ?_)
    rw [tsum_mul_left, hsum]
    linarith only [(Complex.re_le_norm (logDeriv χ.completedLFunction t)).trans hbase]
  have hadd :=
    norm_add_le (logDeriv χ.completedLFunction s - logDeriv χ.completedLFunction t)
      (logDeriv χ.completedLFunction t)
  rw [sub_add_cancel] at hadd
  linarith only [hadd, hbase, hdiff]

/-- At the certified upper K186 pole, the normalized Mellin integrand under individual RH
has limit equal to the kernel pole coefficient times the Mellin weight and the shifted
completed logarithmic derivative. The explicit upper bound applies to both the unadjusted
case `A = 0` and the case with the conductor term. -/
public theorem k186_secondKernel_logDeriv_pole :
    ∃ z R : ℂ,
      z.re ∈ Set.Ioo (399 / 1000) (401 / 1000) ∧
        z.im ∈ Set.Ioo (809 / 1000) (811 / 1000) ∧
          R ≠ 0 ∧
            ∀ (q : ℕ) [NeZero q],
              2 ≤ q →
                ∀ (χ : DirichletCharacter ℂ q),
                  AnalyticNumberTheory.GRH.DirichletRiemannHypothesis χ →
                    χ.IsPrimitive →
                      χ ≠ 1 →
                        ∀ (A : ℂ) (X : ℝ),
                          1 ≤ X →
                            let G := fun w : ℂ ↦ logDeriv χ.completedLFunction (w + 1 / 2) + A
                            let B := R * (X : ℂ) ^ (2 * z) * G z
                            ‖B‖ ≤ ‖R‖ * X ^ (401 / 500 : ℝ) * (300 + 7 * Real.log q + ‖A‖) ∧
                              Filter.Tendsto
                                (fun w ↦
                                  (w - z) *
                                    (HighGaussianKernel.k186.secondKernel w * (X : ℂ) ^ (2 * w) *
                                      G w))
                                (nhdsWithin z ({z}ᶜ)) (nhds B) := by
  obtain ⟨z, R, hRe, hIm, hR, hz⟩ := k186_secondKernel_weighted_pole
  refine ⟨z, R, hRe, hIm, hR, ?_⟩
  intro q _ hq χ hRH hp hne A X hX G B
  have hz₀ : 0 < z.re := by linarith only [hRe.1]
  let s : ℂ := z + 1 / 2
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  have hre : s.re - 1 / 2 = z.re := by
    dsimp only [s]
    rw [hhalf, Complex.add_re, Complex.ofReal_re, add_sub_cancel_right]
  have him : |s.im| ≤ 1 := by
    dsimp only [s]
    rw [hhalf, Complex.add_im, Complex.ofReal_im, add_zero, abs_of_pos (by linarith only [hIm.1])]
    linarith only [hIm.2]
  have hn :=
    completed_logDeriv_rect_le hq hRH hp hne
      (by
        rw [hre]; linarith only [hRe.1])
      (by
        rw [hre]; linarith only [hRe.2])
      him
  have hG : ‖G z‖ ≤ 300 + 7 * Real.log q + ‖A‖ := (norm_add_le _ _).trans (add_le_add hn le_rfl)
  have hw : ‖R * (X : ℂ) ^ (2 * z)‖ ≤ ‖R‖ * X ^ (401 / 500 : ℝ) := by
    have htwo : (2 * z).re = 2 * z.re := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) from (Complex.ofReal_ofNat 2).symm, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le hX), htwo]
    exact
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX (by linarith only [hRe.2]))
        (norm_nonneg _)
  refine ⟨?_, k186_product_limit (k186_logDeriv_continuous hRH hp hne hz₀ A) (hz X hX).2⟩
  dsimp only [B]
  rw [norm_mul]
  exact mul_le_mul hw hG (norm_nonneg _) ((norm_nonneg _).trans hw)

/-- For primitive nonprincipal characters under individual RH, the conductor-completed
logarithmic derivative has a nonzero contribution at the upper K186 pole for sufficiently
large moduli. The norm of the coefficient is bounded below using the Poisson zero mass and
the positive real part of the Mellin exponent. -/
public theorem k186_conductor_pole_lower :
    ∃ z R : ℂ,
      z.re ∈ Set.Ioo (399 / 1000) (401 / 1000) ∧
        z.im ∈ Set.Ioo (809 / 1000) (811 / 1000) ∧
          R ≠ 0 ∧
            ∀ (q : ℕ) [NeZero q],
              2 ≤ q →
                ∀ (χ : DirichletCharacter ℂ q),
                  AnalyticNumberTheory.GRH.DirichletRiemannHypothesis χ →
                    χ.IsPrimitive →
                      χ ≠ 1 →
                        ∀ X : ℝ,
                          1 ≤ X →
                            let G := fun w : ℂ ↦
                              logDeriv χ.completedLFunction (w + 1 / 2) + ((Real.log q / 2 : ℝ) : ℂ)
                            let B := R * (X : ℂ) ^ (2 * z) * G z
                            ‖R‖ * X ^ (399 / 500 : ℝ) * max 0 (Real.log q / 18 - 20 / 9) ≤ ‖B‖ ∧
                              Filter.Tendsto
                                (fun w ↦
                                  (w - z) *
                                    (HighGaussianKernel.k186.secondKernel w * (X : ℂ) ^ (2 * w) *
                                      G w))
                                (nhdsWithin z ({z}ᶜ)) (nhds B) := by
  obtain ⟨z, R, hRe, hIm, hR, hw⟩ := k186_secondKernel_weighted_pole
  refine ⟨z, R, hRe, hIm, hR, ?_⟩
  intro q _ hq χ hRH hp hne X hX G B
  let s : ℂ := z + 1 / 2
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  have hre : s.re - 1 / 2 = z.re := by
    dsimp only [s]
    rw [hhalf, Complex.add_re, Complex.ofReal_re, add_sub_cancel_right]
  have him : |s.im| ≤ 1 := by
    dsimp only [s]
    rw [hhalf, Complex.add_im, Complex.ofReal_im, add_zero, abs_of_pos (by linarith only [hIm.1])]
    linarith only [hIm.2]
  have h :=
    re_conductor_logDeriv_lower q hq χ hRH hp hne s
      (by
        rw [hre]; linarith only [hRe.1])
      (by
        rw [hre]; linarith only [hRe.2])
      him
  let L := logDeriv χ.completedLFunction s + ((Real.log q / 2 : ℝ) : ℂ)
  have hL : max 0 (Real.log q / 18 - 20 / 9) ≤ ‖L‖ := by
    apply max_le (norm_nonneg _)
    apply le_trans h
    rw [← Complex.ofReal_re (Real.log q / 2), ← Complex.add_re]
    exact Complex.re_le_norm L
  constructor
  · dsimp only [B, G]
    rw [norm_mul]
    exact mul_le_mul (hw X hX).1 hL (le_max_left _ _) (norm_nonneg _)
  · have hz : 0 < z.re := by linarith only [hRe.1]
    exact k186_product_limit (k186_logDeriv_continuous hRH hp hne hz _) (hw X hX).2

end PseudoPrime.PrimeTestBounds.MillerRabin
