/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.DirichletL.CompletedEndpointPoissonComparison
import PseudoPrime.AnalyticNumberTheory.DirichletL.CompletedVariableGapBounds
public import PseudoPrime.Analysis.PoissonEndpointDifference

/-! # Completed real-axis difference quotients controlled by endpoint zero mass -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.DirichletL

/-- For primitive nonprincipal individual-RH data at q>=2 and h>0, the real
completed logarithmic-derivative difference from 1 to 1+h divided by h is at most
2/(1+2h) times the centered endpoint value. Rearrange the positive Poisson comparison
before dividing. This avoids separate inverse-gap bounds for the two derivatives. -/
theorem completedLogDeriv_gap_bound_RH {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hRH : GRH.DirichletRiemannHypothesis χ) (hp : χ.IsPrimitive) (hne : χ ≠ 1) (hinv : χ⁻¹ ≠ 1)
    {h : ℝ} (hh : 0 < h) :
    ((logDeriv χ.completedLFunction 1).re - (logDeriv χ.completedLFunction ((1 + h : ℝ) : ℂ)).re) /
        h ≤
      (2 / (1 + 2 * h)) * ((logDeriv χ.completedLFunction 1).re + Real.log q / 2) := by
  have hd : 0 < 1 + 2 * h := by linarith only [hh]
  have he := completedLogDeriv_shift_bound_RH hq hRH hp hne hinv hh.le
  have hr :
    ((logDeriv χ.completedLFunction 1).re - (logDeriv χ.completedLFunction ((1 + h : ℝ) : ℂ)).re) *
        (1 + 2 * h) ≤
      2 * h * ((logDeriv χ.completedLFunction 1).re + Real.log q / 2) := by
    nlinarith only [he]
  have hv := (le_div_iff₀ hd).mpr hr
  have ha (v : ℝ) : 2 * h * v / (1 + 2 * h) = (2 / (1 + 2 * h) * v) * h := by ring
  rw [ha] at hv
  exact (div_le_iff₀ hh).mpr hv

/-- Under primitive nonprincipal individual RH and positive h, any nonnegative
weight z gives a normalized bound for the coupled conductor and two real derivatives.
Apply the scalar signed-difference inequality to the Poisson endpoint comparison.
At z=x^(-h), this controls the pole and left contour without Euler bounds at 1+h. -/
theorem completedLogDeriv_weight_bound_RH {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hRH : GRH.DirichletRiemannHypothesis χ) (hp : χ.IsPrimitive)
    (hne : χ ≠ 1) (hinv : χ⁻¹ ≠ 1) {h : ℝ} (hh : 0 < h) (z : ℝ) (hz : 0 ≤ z) :
    ((1 - z) * Real.log q + (logDeriv χ.completedLFunction 1).re -
          z * (logDeriv χ.completedLFunction ((1 + h : ℝ) : ℂ)).re) /
        h ≤
      ((1 - z) / h) * Real.log q / 2 +
        (((1 - z) / h + 2) / (1 + 2 * h)) *
          ((logDeriv χ.completedLFunction 1).re + Real.log q / 2) := by
  exact
    Analysis.poisson_endpoint_weighted_gap_le hh _ _ _ z hz
      (completedLogDeriv_shift_bound_RH hq hRH hp hne hinv hh.le)

/-- On the disk of radius r ≤ 1/4 about one, compare the completed logarithmic
derivative with the Euler value at 1+r. The zero resolvent costs r log q,
whereas the absolutely convergent reference value costs 1/r. -/
theorem completedLogDeriv_disk_variable {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hRH : GRH.DirichletRiemannHypothesis χ) (hp : χ.IsPrimitive) (hne : χ ≠ 1) (hinv : χ⁻¹ ≠ 1)
    {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 4) {s : ℂ} (hs : s ∈ Metric.closedBall 1 r) :
    ‖logDeriv χ.completedLFunction s‖ ≤ 4 / r + 96 + 6 * r * Real.log q := by
  let t : ℂ := ((1 + r : ℝ) : ℂ)
  have ht : 1 / 2 < t.re := by
    simp only [t, Complex.ofReal_re]; linarith only [hr₀]
  let B := 4 / r + 12
  rw [Metric.mem_closedBall, dist_eq_norm] at hs
  have hr := Complex.re_le_norm (1 - s)
  rw [Complex.sub_re, Complex.one_re, norm_sub_rev] at hr
  have hs' : 1 / 2 < s.re := by linarith only [hr, hs, hr₁]
  have hdist : ‖t - s‖ ≤ 2 * r := by
    have h := norm_add_le (t - 1) (1 - s)
    rw [sub_add_sub_cancel, norm_sub_rev 1 s] at h
    have ht1 : ‖t - 1‖ = r := by
      dsimp only [t]
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rw [add_sub_cancel_left, abs_of_pos hr₀]
    linarith only [h, ht1, hs]
  have hbase : ‖logDeriv χ.completedLFunction t‖ ≤ B := by
    have htr : t.re = 1 + r := Complex.ofReal_re _
    have hL := norm_logDeriv_L_le_mangoldt_tsum χ (show 1 < 1 + r by linarith only [hr₀]) 0
    simp only [Complex.ofReal_zero, zero_mul, add_zero, neg_div, norm_neg] at hL
    have hEuler := Arithmetic.eta_mul_tsum_vonMangoldt_le_four hr₀ (by linarith only [hr₁])
    rw [mul_comm r] at hEuler
    have hm := hL.trans ((le_div_iff₀ hr₀).mpr hEuler)
    have hg :=
      gammaLogDeriv_strip_linear χ ht.le
        (show t.re ≤ 2 by
          rw [htr]; linarith only [hr₁])
    simp only [t, Complex.ofReal_im, abs_zero, add_zero] at hg
    have ht₁ : 1 ≤ t.re := by
      rw [htr]; linarith only [hr₀]
    have ht₀ := zero_lt_one.trans_le ht₁
    have hreg :=
      L_logDeriv_sub_gamma_of_regular hne (completed_ne_zero_of_one_le_re hne ht₁)
        (gammaFactor_ne_zero_of_re_pos χ ht₀)
        (analyticAt_gammaFactor_of_re_pos χ ht₀).differentiableAt
    rw [show logDeriv χ.completedLFunction t = logDeriv χ.LFunction t + logDeriv χ.gammaFactor t by
        rw [hreg]; ring]
    dsimp only [B]
    change ‖logDeriv χ.LFunction t‖ ≤ 4 / r at hm
    change ‖logDeriv χ.gammaFactor t‖ ≤ 11 at hg
    linarith only [norm_add_le (logDeriv χ.LFunction t) (logDeriv χ.gammaFactor t), hm, hg]
  let D := MeromorphicOn.divisor χ.completedLFunction Set.univ
  let P := fun ρ : ℂ ↦ (D ρ : ℝ) * ((t.re - 1 / 2) / Complex.normSq (t - ρ))
  have hpSum := hasSum_completed_poisson hq hRH hp hne hinv ht
  have hP : Summable P := hpSum.summable
  have hsum : ∑' ρ : ℂ, P ρ = (logDeriv χ.completedLFunction t).re + Real.log q / 2 := hpSum.tsum_eq
  have hscale : 0 ≤ 12 * r := mul_nonneg (by norm_num only) hr₀.le
  let f := fun ρ : ℂ ↦ (D ρ : ℂ) * (1 / (s - ρ) - 1 / (t - ρ))
  have hterm (ρ : ℂ) : ‖f ρ‖ ≤ (12 * r) * P ρ := by
    by_cases hD : D ρ = 0
    · simp only [f, P, hD, Int.cast_zero, zero_mul, norm_zero, mul_zero, le_refl]
    have hρ :=
      completed_zero_re_eq_half_of_RH hRH hp hinv (completed_zero_of_divisor_ne_zero hne hD)
    have hp₁ : (1 / 4 : ℝ) ≤ ‖s - ρ‖ := by
      have h := Complex.re_le_norm (s - ρ)
      rw [Complex.sub_re, hρ] at h
      linarith only [h, hr, hs, hr₁]
    have ht₁ : (1 / 2 : ℝ) ≤ ‖t - ρ‖ := by
      have h := Complex.re_le_norm (t - ρ)
      rw [Complex.sub_re, hρ, Complex.ofReal_re] at h
      linarith only [h, hr₀]
    have hp₀ := (by norm_num only : (0 : ℝ) < 1 / 4).trans_le hp₁
    have ht₀ := (by norm_num only : (0 : ℝ) < 1 / 2).trans_le ht₁
    have hm : 0 ≤ (D ρ : ℝ) := by
      exact_mod_cast
        MeromorphicOn.AnalyticOnNhd.divisor_nonneg
          (fun z _ ↦ (χ.differentiable_completedLFunction hne).analyticAt z) ρ
    have hcompare : ‖t - ρ‖ ≤ 3 * ‖s - ρ‖ := by
      have h := norm_add_le (t - s) (s - ρ)
      rw [sub_add_sub_cancel] at h
      linarith only [h, hdist, hp₁, hr₁]
    have hrec : ‖1 / (s - ρ) - 1 / (t - ρ)‖ ≤ (6 * r) / ‖t - ρ‖ ^ 2 := by
      rw [div_sub_div _ _ (norm_pos_iff.mp hp₀) (norm_pos_iff.mp ht₀)]
      simp only [one_mul, mul_one, sub_sub_sub_cancel_right, norm_div, norm_mul]
      apply (div_le_div_iff₀ (mul_pos hp₀ ht₀) (pow_pos ht₀ 2)).mpr
      have h := mul_le_mul hdist hcompare ht₀.le (mul_nonneg zero_le_two hr₀.le)
      nlinarith only [mul_le_mul_of_nonneg_right h ht₀.le]
    dsimp only [f, P]
    rw [norm_mul, Complex.norm_intCast, abs_of_nonneg hm, Complex.normSq_eq_norm_sq]
    have htre : (1 / 2 : ℝ) ≤ t.re - 1 / 2 := by
      rw [Complex.ofReal_re]
      linarith only [hr₀]
    apply (mul_le_mul_of_nonneg_left hrec hm).trans
    have hcomp : (6 * r) / ‖t - ρ‖ ^ 2 ≤ (12 * r) * ((t.re - 1 / 2) / ‖t - ρ‖ ^ 2) := by
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      nlinarith only [mul_le_mul_of_nonneg_left htre hscale]
    exact (mul_le_mul_of_nonneg_left hcomp hm).trans_eq (by ring)
  have hf : Summable (fun ρ ↦ ‖f ρ‖) :=
    (hP.mul_left (12 * r)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  have hdiff :
    ‖logDeriv χ.completedLFunction s - logDeriv χ.completedLFunction t‖ ≤
      (12 * r) * (B + Real.log q / 2) := by
    rw [←
      (hasSum_completed_resolvent hq hp hne hinv (s := s) (t := t)
          (fun hz ↦ hs'.ne' (completed_zero_re_eq_half_of_RH hRH hp hinv hz))
          (fun hz ↦ ht.ne' (completed_zero_re_eq_half_of_RH hRH hp hinv hz))).tsum_eq]
    apply (norm_tsum_le_tsum_norm hf).trans
    apply (hf.tsum_le_tsum hterm (hP.mul_left (12 * r))).trans
    rw [tsum_mul_left, hsum]
    exact mul_le_mul_of_nonneg_left (add_le_add ((Complex.re_le_norm _).trans hbase) le_rfl) hscale
  have hlog := Real.log_nonneg (Nat.one_le_cast.mpr ((by decide : 1 ≤ 2).trans hq))
  have htadd :=
    norm_add_le (logDeriv χ.completedLFunction s - logDeriv χ.completedLFunction t)
      (logDeriv χ.completedLFunction t)
  rw [sub_add_cancel] at htadd
  have hBR : r * B = 4 + 12 * r := by
    dsimp only [B]
    rw [mul_add, mul_div_cancel₀ _ hr₀.ne']
    ring
  dsimp only [B] at hbase
  nlinarith only [htadd, hdiff, hbase, hBR, hr₁]

/-- On the radius-one-quarter disk the completed logarithmic derivative is bounded
by a constant times 1 + log q under individual RH. -/
theorem completedLogDeriv_disk_le_log :
    ∃ C : ℝ,
      0 < C ∧
        ∀ {q : ℕ} [NeZero q] (_hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
          (_hRH : GRH.DirichletRiemannHypothesis χ) (_hp : χ.IsPrimitive) (_hne : χ ≠ 1)
          (_hinv : χ⁻¹ ≠ 1) {s : ℂ},
          s ∈ Metric.closedBall 1 (1 / 4) →
            ‖logDeriv χ.completedLFunction s‖ ≤ C * (1 + Real.log q) := by
  refine ⟨112, by norm_num only, ?_⟩
  intro q _ hq χ hRH hp hne hinv s hs
  have h :=
    completedLogDeriv_disk_variable hq hRH hp hne hinv (by norm_num only) (le_refl (1 / 4 : ℝ)) hs
  have hlog := Real.log_nonneg (Nat.one_le_cast.mpr ((by decide : 1 ≤ 2).trans hq))
  linarith only [h, hlog]

end PseudoPrime.AnalyticNumberTheory.DirichletL
