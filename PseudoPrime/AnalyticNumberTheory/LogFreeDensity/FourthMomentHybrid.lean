/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.LogFreeDensity.FixedLevelHybrid
public import PseudoPrime.AnalyticNumberTheory.LogFreeDensity.FourthMomentContour
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Prod
import PseudoPrime.AnalyticNumberTheory.LogFreeDensity.SmoothModulusSubdivision

/-! # Fixed-modulus mean squares for the truncated Dirichlet square -/

public section

namespace PseudoPrime.AnalyticNumberTheory.LogFreeDensity

/-- The coefficient used in the square polynomial is the divisor count
divided by the real power of the index on the selected integration line. -/
noncomputable def cglHybridSquareCoeff (r : ℝ) (n : ℕ) : ℂ :=
  cglDivisorCoeff n / (n : ℂ) ^ (r : ℂ)

/-- The positive-index square-series term splits into a fixed coefficient,
one character value and an oscillation at the height of the argument. -/
private theorem cgl_square_term_hybrid {q : ℕ} (χ : DirichletCharacter ℂ q) (r t : ℝ) {n : ℕ}
    (hn : n ≠ 0) :
    LSeries.term (cglSquareCoeff χ) ((r : ℂ) + t * Complex.I) n =
      (cglHybridSquareCoeff r n * χ (n : ZMod q)) *
        Complex.exp ((-(t * Real.log n) : ℝ) * Complex.I) := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hphase :
    (n : ℂ) ^ (-(t * Complex.I)) = Complex.exp ((-(t * Real.log n) : ℝ) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero hn', ← Complex.ofReal_natCast, ←
      Complex.ofReal_log (Nat.cast_nonneg n), Complex.ofReal_neg, Complex.ofReal_mul]
    congr 1
    ring
  rw [LSeries.term_of_ne_zero hn, Complex.cpow_add _ _ hn', cgl_square_coeff_eq,
    cglHybridSquareCoeff, ← hphase, Complex.cpow_neg]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The finite square-series prefix is the fixed-modulus hybrid
polynomial with the zero index removed. -/
theorem cgl_square_prefix_eq_hybrid {q : ℕ} (χ : DirichletCharacter ℂ q) (r t : ℝ) {N : ℕ}
    (hN : 0 < N) :
    (∑ n ∈ Finset.range N, LSeries.term (cglSquareCoeff χ) ((r : ℂ) + t * Complex.I) n) =
      hybridDirichletPoly ((Finset.range N).erase 0)
        (fun n ↦ cglHybridSquareCoeff r n * χ (n : ZMod q)) t := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_range.mpr hN), LSeries.term_zero, add_zero,
    hybridDirichletPoly]
  exact Finset.sum_congr rfl fun n hn ↦ cgl_square_term_hybrid χ r t (Finset.mem_erase.mp hn).1

/-- At any fixed contour ordinate v the hybrid estimate applies to the
polynomial in the original ordinate u. Translating the height interval
enlarges its half-width by at most the absolute value of v. -/
theorem cgl_square_prefix_hybrid_bound {q : ℕ} [NeZero q] (r T v : ℝ) (hT : 1 ≤ T) {N : ℕ}
    (hN : 0 < N) :
    (∑ χ : DirichletCharacter ℂ q,
        ∫ u in (-T)..T,
          ‖∑ n ∈ Finset.range N,
                LSeries.term (cglSquareCoeff χ) ((r : ℂ) + (u + v : ℝ) * Complex.I) n‖ ^
            2) ≤
      8 * Real.pi * (6 * N + 4 * (2 + q) * (T + |v|)) *
        ∑ n ∈ (Finset.range N).erase 0, ‖cglHybridSquareCoeff r n‖ ^ 2 := by
  let S := (Finset.range N).erase 0
  let H := T + |v|
  have hH : 1 ≤ H := hT.trans (le_add_of_nonneg_right (abs_nonneg v))
  have hS : S ⊆ Finset.Ioc 0 N := by
    intro n hn
    obtain ⟨hn₀, hnN⟩ := Finset.mem_erase.mp hn
    exact Finset.mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hn₀, (Finset.mem_range.mp hnN).le⟩
  refine
    (Finset.sum_le_sum fun χ _ ↦ ?_).trans
      (fixed_level_hybrid_le S hS H hH (cglHybridSquareCoeff r))
  simp_rw [cgl_square_prefix_eq_hybrid χ r _ hN]
  let f (u : ℝ) := ‖hybridDirichletPoly S (fun n ↦ cglHybridSquareCoeff r n * χ (n : ZMod q)) u‖ ^ 2
  change (∫ u in (-T)..T, f (u + v)) ≤ ∫ u in (-H)..H, f u
  rw [intervalIntegral.integral_comp_add_right f v]
  have hcont : Continuous f := by
    unfold f hybridDirichletPoly
    fun_prop
  apply intervalIntegral.integral_mono_interval _ _ _ _ (hcont.intervalIntegrable (-H) H)
  · dsimp only [H]
    linarith only [neg_abs_le v]
  · linarith only [hT]
  · dsimp only [H]
    linarith only [le_abs_self v]
  · exact Filter.Eventually.of_forall fun _ ↦ sq_nonneg _

/-- The finite truncation uses the fixed hybrid polynomial at the sum of
the original ordinate and the contour displacement. -/
theorem cgl_square_trunc_eq_hybrid {q : ℕ} (χ : DirichletCharacter ℂ q) (u c : ℝ) {N : ℕ}
    (hN : 0 < N) :
    cglSquareTrunc χ ((1 / 2 : ℂ) + u * Complex.I) c N =
      ∫ v : ℝ,
        cglSquareWeight χ ((1 / 2 : ℂ) + u * Complex.I) ((c : ℂ) + v * Complex.I) *
          hybridDirichletPoly ((Finset.range N).erase 0)
            (fun n ↦ cglHybridSquareCoeff (1 / 2 + c) n * χ (n : ZMod q)) (u + v) := by
  rw [cgl_square_trunc_integral_eq]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [] with v
  rw [← Finset.mul_sum,
    show
      (1 / 2 : ℂ) + u * Complex.I + ((c : ℂ) + v * Complex.I) =
        ((1 / 2 + c : ℝ) : ℂ) + (u + v : ℝ) * Complex.I
      by
      push_cast
      ring,
    cgl_square_prefix_eq_hybrid χ _ _ hN]

/-- The weighted first moment is controlled by the weight mass and the
weighted second moment. Integrate the nonnegative centered square. -/
private theorem cgl_weighted_cauchy {f w : ℝ → ℝ} (hw : MeasureTheory.Integrable w)
    (hf : MeasureTheory.Integrable (fun t ↦ w t * f t))
    (hf₂ : MeasureTheory.Integrable (fun t ↦ w t * f t ^ 2)) (hn : ∀ t, 0 ≤ w t)
    (hm : 0 < ∫ t, w t) : (∫ t, w t * f t) ^ 2 ≤ (∫ t, w t) * (∫ t, w t * f t ^ 2) := by
  let M := ∫ t, w t
  let a := ∫ t, w t * f t
  let E := ∫ t, w t * f t ^ 2
  have h : 0 ≤ ∫ t, w t * (M * f t - a) ^ 2 :=
    MeasureTheory.integral_nonneg (fun t ↦ mul_nonneg (hn t) (sq_nonneg _))
  have heq :
    (fun t ↦ w t * (M * f t - a) ^ 2) = fun t ↦
      (M ^ 2 * (w t * f t ^ 2) - (2 * M * a) * (w t * f t)) + a ^ 2 * w t := by
    funext t
    ring
  rw [heq] at h
  change
    0 ≤
      ∫ t,
        (((fun x ↦ M ^ 2 * (w x * f x ^ 2)) - (fun x ↦ 2 * M * a * (w x * f x))) +
            (fun x ↦ a ^ 2 * w x))
          t at h
  rw [MeasureTheory.integral_add' ((hf₂.const_mul (M ^ 2)).sub (hf.const_mul (2 * M * a)))
      (hw.const_mul (a ^ 2)),
    MeasureTheory.integral_sub' (hf₂.const_mul (M ^ 2)) (hf.const_mul (2 * M * a))] at h
  simp only [MeasureTheory.integral_const_mul] at h
  change 0 ≤ M ^ 2 * E - (2 * M * a) * a + a ^ 2 * M at h
  have he : 0 ≤ M * (M * E - a ^ 2) := by
    convert h using 1
    ring
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right he hm)

/-- The norm of a finite hybrid polynomial is bounded by its coefficient
one-norm because each oscillatory factor has unit norm. -/
private theorem cgl_hybrid_norm_le (S : Finset ℕ) (a : ℕ → ℂ) (t : ℝ) :
    ‖hybridDirichletPoly S a t‖ ≤ ∑ n ∈ S, ‖a n‖ := by
  unfold hybridDirichletPoly
  refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun n _ ↦ ?_)
  rw [norm_mul, Complex.norm_exp]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im,
    mul_zero, sub_zero, Real.exp_zero, mul_one]

/-- For a nonnegative center bound and positive abscissa the base of the
hybrid scale is nonnegative. Multiply the shifted center by the cast modulus. -/
private theorem cgl_scale_base_nonneg (q : ℕ) {U c : ℝ} (hU : 0 ≤ U) (hc : 0 < c) :
    0 ≤ (q : ℝ) * (U + c + 2) := by
  exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg (add_nonneg hU hc.le) zero_le_two)

/-- The squared norm of one truncation is bounded by the Gaussian average
of the squared hybrid polynomial. This places the ordinate displacement
outside the polynomial mean-square estimate. -/
theorem cgl_square_trunc_norm_sq_le {q : ℕ} (hq : 0 < q) (χ : DirichletCharacter ℂ q) (u : ℝ)
    {c : ℝ} (hc : 0 < c) {N : ℕ} (hN : 0 < N) :
    let s := (1 / 2 : ℂ) + u * Complex.I
    let B := Gamma.digammaLogErrorBound + (1 / 4 : ℝ)⁻¹
    let A :=
      ((q : ℝ) * (‖s‖ + c + 2)) ^ c * (Real.exp (c ^ 2 + B * c + (c + Real.pi + B) ^ 2 / 2) / c)
    let g (v : ℝ) := Real.exp (-(1 / 2 : ℝ) * v ^ 2)
    let f (v : ℝ) :=
      hybridDirichletPoly ((Finset.range N).erase 0)
        (fun n ↦ cglHybridSquareCoeff (1 / 2 + c) n * χ (n : ZMod q)) (u + v)
    ‖cglSquareTrunc χ s c N‖ ^ 2 ≤ A ^ 2 * (∫ v, g v) * ∫ v, g v * ‖f v‖ ^ 2 := by
  intro s B A g f
  let S := (Finset.range N).erase 0
  let a (n : ℕ) := cglHybridSquareCoeff (1 / 2 + c) n * χ (n : ZMod q)
  let V := ∑ n ∈ S, ‖a n‖
  have hf : Continuous f := by
    dsimp only [f, hybridDirichletPoly]
    fun_prop
  have hV (v : ℝ) : ‖f v‖ ≤ V := cgl_hybrid_norm_le S a (u + v)
  have hg : MeasureTheory.Integrable g :=
    integrable_exp_neg_mul_sq (by norm_num only : 0 < (1 / 2 : ℝ))
  have hg₀ (v : ℝ) : 0 ≤ g v := (Real.exp_pos _).le
  have hgc : Continuous g := by
    dsimp only [g]; fun_prop
  have hm : 0 < ∫ v, g v := by
    dsimp only [g]
    rw [integral_gaussian]
    exact Real.sqrt_pos.mpr (div_pos Real.pi_pos (by norm_num only))
  have hj : MeasureTheory.Integrable (fun v ↦ g v * ‖f v‖) := by
    refine
      (hg.mul_const V).mono' (hgc.mul hf.norm).aestronglyMeasurable
        (Filter.Eventually.of_forall fun v ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hg₀ v) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left (hV v) (hg₀ v)
  have hj₂ : MeasureTheory.Integrable (fun v ↦ g v * ‖f v‖ ^ 2) := by
    refine
      (hg.mul_const (V ^ 2)).mono' (hgc.mul (hf.norm.pow 2)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun v ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hg₀ v) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hV v) 2) (hg₀ v)
  have hs : s.re = 1 / 2 := by
    rw [Complex.add_re, Complex.div_ofNat_re, Complex.one_re, Complex.mul_I_re, Complex.ofReal_im,
      neg_zero, add_zero]
  have hA : 0 ≤ A := by
    exact
      mul_nonneg (Real.rpow_nonneg (cgl_scale_base_nonneg q (norm_nonneg s) hc) _)
        (div_nonneg (Real.exp_pos _).le hc.le)
  have hw (v : ℝ) : ‖cglSquareWeight χ s ((c : ℂ) + v * Complex.I)‖ ≤ A * g v :=
    cgl_square_line_bound hq χ hs hc v
  have hmain : ‖cglSquareTrunc χ s c N‖ ≤ A * ∫ v, g v * ‖f v‖ := by
    rw [show cglSquareTrunc χ s c N = ∫ v : ℝ, cglSquareWeight χ s ((c : ℂ) + v * Complex.I) * f v
        from cgl_square_trunc_eq_hybrid χ u c hN,
      ← MeasureTheory.integral_const_mul]
    apply MeasureTheory.norm_integral_le_of_norm_le (hj.const_mul A)
    filter_upwards [] with v
    rw [norm_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hw v) (norm_nonneg _)
  exact
    (pow_le_pow_left₀ (norm_nonneg _) hmain 2).trans
      (by
        rw [mul_pow, mul_assoc]
        exact mul_le_mul_of_nonneg_left (cgl_weighted_cauchy hg hj hj₂ hg₀ hm) (sq_nonneg _))

/-- Averaging the Gaussian-weighted polynomial energy over the character
family and a height window costs the integral of the fixed-level hybrid
bound. The width increase is proportional to the contour displacement. -/
theorem cgl_square_gaussian_hybrid {q : ℕ} [NeZero q] (r T : ℝ) (hT : 1 ≤ T) {N : ℕ} (hN : 0 < N) :
    let g (v : ℝ) := Real.exp (-(1 / 2 : ℝ) * v ^ 2)
    let S := (Finset.range N).erase 0
    let a := cglHybridSquareCoeff r
    let P (χ : DirichletCharacter ℂ q) (t : ℝ) :=
      hybridDirichletPoly S (fun n ↦ a n * χ (n : ZMod q)) t
    (∑ χ : DirichletCharacter ℂ q, ∫ u in (-T)..T, ∫ v : ℝ, g v * ‖P χ (u + v)‖ ^ 2) ≤
      ∫ v : ℝ, g v * (8 * Real.pi * (6 * N + 4 * (2 + q) * (T + |v|)) * ∑ n ∈ S, ‖a n‖ ^ 2) := by
  intro g S a P
  let μ := MeasureTheory.volume.restrict (Set.Ioc (-T) T)
  have hTT : -T ≤ T := by linarith only [hT]
  have hg : MeasureTheory.Integrable g :=
    integrable_exp_neg_mul_sq (by norm_num only : 0 < (1 / 2 : ℝ))
  have hgc : Continuous g := by
    dsimp only [g]; fun_prop
  let F (χ : DirichletCharacter ℂ q) (u v : ℝ) := g v * ‖P χ (u + v)‖ ^ 2
  have hi (χ : DirichletCharacter ℂ q) :
    MeasureTheory.Integrable (Function.uncurry (F χ)) (μ.prod MeasureTheory.volume) := by
    let C := (∑ n ∈ S, ‖a n * χ (n : ZMod q)‖) ^ 2
    have hC : MeasureTheory.Integrable (fun _ : ℝ ↦ C) μ := MeasureTheory.integrable_const C
    have hcont : Continuous (Function.uncurry (F χ)) := by
      dsimp only [Function.uncurry, F, P, hybridDirichletPoly]
      fun_prop
    refine
      (hC.mul_prod hg).mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
    change ‖g x.2 * ‖P χ (x.1 + x.2)‖ ^ 2‖ ≤ C * g x.2
    have hgp : 0 ≤ g x.2 := (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hgp (sq_nonneg _)), mul_comm C]
    exact
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (cgl_hybrid_norm_le _ _ _) 2) hgp
  have hswap (χ : DirichletCharacter ℂ q) :
    (∫ u in (-T)..T, ∫ v : ℝ, F χ u v) = ∫ v : ℝ, g v * ∫ u in (-T)..T, ‖P χ (u + v)‖ ^ 2 := by
    simp only [intervalIntegral.integral_of_le hTT]
    change (∫ u, (∫ v, F χ u v) ∂μ) = _
    rw [MeasureTheory.integral_integral_swap (hi χ)]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [] with v
    exact MeasureTheory.integral_const_mul _ _
  have hvi (χ : DirichletCharacter ℂ q) :
    MeasureTheory.Integrable (fun v : ℝ ↦ g v * ∫ u in (-T)..T, ‖P χ (u + v)‖ ^ 2) := by
    refine (hi χ).integral_prod_right.congr (Filter.Eventually.of_forall fun v ↦ ?_)
    simp only [Function.uncurry, F, intervalIntegral.integral_of_le hTT, μ,
      MeasureTheory.integral_const_mul]
  change (∑ χ : DirichletCharacter ℂ q, ∫ u in (-T)..T, ∫ v : ℝ, F χ u v) ≤ _
  simp_rw [hswap]
  rw [← MeasureTheory.integral_finsetSum _ (fun χ _ ↦ hvi χ)]
  let B (v : ℝ) := 8 * Real.pi * (6 * N + 4 * (2 + q) * (T + |v|)) * ∑ n ∈ S, ‖a n‖ ^ 2
  let E := ∑ n ∈ S, ‖a n‖ ^ 2
  let D := 8 * Real.pi * (4 * (2 + (q : ℝ))) * E
  let A := 8 * Real.pi * (6 * (N : ℝ) + 4 * (2 + (q : ℝ)) * T) * E
  have hvg : MeasureTheory.Integrable (fun v : ℝ ↦ |v| * g v) := by
    have hn := (integrable_mul_exp_neg_mul_sq (by norm_num only : 0 < (1 / 2 : ℝ))).norm
    simpa only [g, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)] using hn
  have hB : MeasureTheory.Integrable (fun v ↦ g v * B v) := by
    refine ((hg.const_mul A).add (hvg.const_mul D)).congr (Filter.Eventually.of_forall fun v ↦ ?_)
    dsimp only [A, B, D, E, Pi.add_apply]
    ring
  refine
    MeasureTheory.integral_mono (MeasureTheory.integrable_finsetSum _ (fun χ _ ↦ hvi χ)) hB
      (fun v ↦ ?_)
  rw [← Finset.mul_sum]
  exact
    mul_le_mul_of_nonneg_left
      (by
        have h := cgl_square_prefix_hybrid_bound (q := q) r T v hT hN
        simp_rw [cgl_square_prefix_eq_hybrid _ r _ hN] at h
        exact h)
      (Real.exp_pos _).le

/-- The square-series coefficients have finite energy on each line
strictly to the right of the critical line. A divisor-count power bound
with exponent below half the shift gives a summable majorant. -/
theorem cgl_hybrid_square_coeff_summable {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℕ ↦ ‖cglHybridSquareCoeff (1 / 2 + c) n‖ ^ 2) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / c)
  have hmR : 0 < (m : ℝ) := (div_pos zero_lt_two hc).trans hm
  have hm₀ : 0 < m := Nat.cast_pos.mp hmR
  have hα : 1 / (m : ℝ) ≤ c / 2 := by
    apply (div_le_iff₀ hmR).mpr
    have h := (div_lt_iff₀ hc).mp hm
    nlinarith only [h]
  let D := (NumberTheory.Heilbronn.divisorPowerBoundConstant m : ℝ) ^ (1 / (m : ℝ))
  have hD : 0 ≤ D := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hmaj :=
    (Real.summable_nat_rpow.mpr (show -1 - c < -1 by linarith only [hc])).mul_left (D ^ 2)
  refine hmaj.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
  by_cases hn : n = 0
  · subst n
    simp only [cglHybridSquareCoeff, cgl_divisor_coeff_eq, Nat.divisors_zero, Finset.card_empty,
      Nat.cast_zero, zero_div, norm_zero, zero_pow (show (2 : ℕ) ≠ 0 by decide),
      Real.zero_rpow (show -1 - c ≠ 0 by linarith only [hc]), mul_zero, le_refl]
  have hn₀ : 0 < n := Nat.pos_of_ne_zero hn
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn₀
  have hn₁ : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr hn₀
  have hd := divisors_card_le_at_cutoff hn₀ (le_refl n) hm₀
  rw [Real.mul_rpow (Nat.cast_nonneg _) hnR.le] at hd
  have hnorm :
    ‖cglHybridSquareCoeff (1 / 2 + c) n‖ = (n.divisors.card : ℝ) / (n : ℝ) ^ (1 / 2 + c) := by
    rw [cglHybridSquareCoeff, cgl_divisor_coeff_eq, norm_div, Complex.norm_natCast,
      Complex.norm_natCast_cpow_of_pos hn₀, Complex.ofReal_re]
  rw [hnorm]
  have h₁ :
    (n.divisors.card : ℝ) / (n : ℝ) ^ (1 / 2 + c) ≤ D * (n : ℝ) ^ (-(1 / 2 : ℝ) - c / 2) := by
    calc
      _ ≤ (D * (n : ℝ) ^ (c / 2)) / (n : ℝ) ^ (1 / 2 + c) :=
        div_le_div_of_nonneg_right
          (hd.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn₁ hα) hD))
          (Real.rpow_nonneg hnR.le _)
      _ = _ := by
        rw [mul_div_assoc, ← Real.rpow_sub hnR]
        congr 2
        ring
  refine
    (pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) h₁
          2).trans_eq
      ?_
  rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-(1 / 2 : ℝ) - c / 2)) (2 : ℕ), ←
    Real.rpow_mul hnR.le]
  norm_num only [Nat.cast_ofNat]
  congr 2
  ring

/-- One constant bounds the coefficient energy of every finite square
polynomial at the specified positive shift. -/
theorem cgl_hybrid_square_energy_bound {c : ℝ} (hc : 0 < c) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ S : Finset ℕ, (∑ n ∈ S, ‖cglHybridSquareCoeff (1 / 2 + c) n‖ ^ 2) ≤ E := by
  refine
    ⟨∑' n : ℕ, ‖cglHybridSquareCoeff (1 / 2 + c) n‖ ^ 2, tsum_nonneg (fun _ ↦ sq_nonneg _), fun S ↦
      ?_⟩
  exact (cgl_hybrid_square_coeff_summable hc).sum_le_tsum S (fun n _ ↦ sq_nonneg _)

/-- The prefactor in the Gaussian bound, as a function of an upper bound
on the norm of the center. -/
noncomputable def cglHybridScale (q : ℕ) (U c : ℝ) : ℝ :=
  let B := Gamma.digammaLogErrorBound + (1 / 4 : ℝ)⁻¹
  ((q : ℝ) * (U + c + 2)) ^ c * (Real.exp (c ^ 2 + B * c + (c + Real.pi + B) ^ 2 / 2) / c)

/-- The hybrid polynomial energy averaged over the contour ordinate. -/
noncomputable def cglHybridEnergy {q : ℕ} (χ : DirichletCharacter ℂ q) (c : ℝ) (N : ℕ) (u : ℝ) :
    ℝ :=
  ∫ v : ℝ,
    Real.exp (-(1 / 2 : ℝ) * v ^ 2) *
      ‖hybridDirichletPoly ((Finset.range N).erase 0)
            (fun n ↦ cglHybridSquareCoeff (1 / 2 + c) n * χ (n : ZMod q)) (u + v)‖ ^
        2

/-- The hybrid scale is nonnegative for any natural modulus, nonnegative
center bound and positive abscissa. Combine the real power and exponential
signs before comparing squared scales. -/
private theorem cgl_hybrid_scale_nonneg (q : ℕ) {U c : ℝ} (hc : 0 < c) (hU : 0 ≤ U) :
    0 ≤ cglHybridScale q U c := by
  exact
    mul_nonneg (Real.rpow_nonneg (cgl_scale_base_nonneg q hU hc) _)
      (div_nonneg (Real.exp_pos _).le hc.le)

/-- A common nonnegative height bound can be used in the Gaussian
prefactor for every center in the height window. -/
theorem cgl_hybrid_scale_mono (q : ℕ) {U V c : ℝ} (hc : 0 < c) (hU : 0 ≤ U) (hUV : U ≤ V) :
    cglHybridScale q U c ≤ cglHybridScale q V c := by
  unfold cglHybridScale
  exact
    mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (cgl_scale_base_nonneg q hU hc)
        (mul_le_mul_of_nonneg_left (by linarith only [hUV]) (Nat.cast_nonneg _)) hc.le)
      (div_nonneg (Real.exp_pos _).le hc.le)

/-- The one-sided truncation error is nonnegative and increases with the
upper bound on the norm of the center. -/
theorem cgl_square_tail_mono (q N : ℕ) {U V d σ : ℝ} (hd : 0 < d) (hU : 0 ≤ U) (hUV : U ≤ V) :
    cglSquareTailBound q N U d σ ≤ cglSquareTailBound q N V d σ := by
  unfold cglSquareTailBound
  exact
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (cgl_hybrid_scale_mono q hd hU hUV)
        (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (tsum_nonneg fun _ ↦ norm_nonneg _)))
      (MeasureTheory.integral_nonneg fun _ ↦ (Real.exp_pos _).le)

/-- A critical-line fourth power is bounded pointwise by the two Gaussian
polynomial energies and the squared truncation error, with a single
height bound valid for the original and reflected centers. -/
theorem cgl_square_fourth_pointwise {q : ℕ} [NeZero q] (hq : 1 < q) (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hp : χ.IsPrimitive) {c d σ : ℝ} (hσ : 1 < σ) (hc : 0 < c) (hcd : c ≤ d)
    (hd : σ ≤ 1 / 2 + d) {N : ℕ} (hN : 0 < N) (u : ℝ) {U : ℝ}
    (hU : ‖(1 / 2 : ℂ) + u * Complex.I‖ ≤ U) :
    ‖χ.LFunction ((1 / 2 : ℂ) + u * Complex.I)‖ ^ 4 ≤
      3 *
        (cglHybridScale q U c ^ 2 * (∫ v : ℝ, Real.exp (-(1 / 2 : ℝ) * v ^ 2)) *
            (cglHybridEnergy χ c N u + cglHybridEnergy χ⁻¹ c N (-u)) +
          (2 * cglSquareTailBound q N U d σ) ^ 2) := by
  let s : ℂ := (1 / 2 : ℂ) + u * Complex.I
  let s' : ℂ := (1 / 2 : ℂ) + ((-u : ℝ) : ℂ) * Complex.I
  let D :=
    ((q : ℂ) ^ (1 - 2 * s) * χ.rootNumber ^ 2) * (χ⁻¹.gammaFactor (1 - s) ^ 2 / χ.gammaFactor s ^ 2)
  let P := cglSquareTrunc χ s c N
  let Q := cglSquareTrunc χ⁻¹ s' c N
  let R := 2 * cglSquareTailBound q N U d σ
  let M := ∫ v : ℝ, Real.exp (-(1 / 2 : ℝ) * v ^ 2)
  have hs : s.re = 1 / 2 := by
    dsimp only [s]
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by
        push_cast; rfl]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  have href : 1 - s = s' := by
    dsimp only [s, s']; push_cast; ring
  have hn : ‖s'‖ = ‖s‖ := by
    have he : s' = (starRingEnd ℂ) s := by
      dsimp only [s, s']
      rw [map_add, map_mul, map_div₀, map_one, Complex.conj_I, Complex.conj_ofReal,
        Complex.ofReal_neg, mul_neg, neg_mul]
      simp only [map_ofNat]
    rw [he, Complex.norm_conj]
  have hsmall : ‖2 * (Real.pi : ℂ) * χ.LFunction s ^ 2 - (P + D * Q)‖ ≤ R := by
    have h := cgl_square_two_truncations hq χ hχ hp hs hσ hc hcd hd hN
    change
      ‖2 * (Real.pi : ℂ) * χ.LFunction s ^ 2 - (P + D * cglSquareTrunc χ⁻¹ (1 - s) c N)‖ ≤ _ at h
    rw [href] at h
    exact
      h.trans
        (mul_le_mul_of_nonneg_left (cgl_square_tail_mono q N (hc.trans_le hcd) (norm_nonneg s) hU)
          zero_le_two)
  have hL : ‖χ.LFunction s‖ ^ 2 ≤ ‖P‖ + ‖Q‖ + R := by
    let Z := 2 * (Real.pi : ℂ) * χ.LFunction s ^ 2
    have ht := norm_add_le (Z - (P + D * Q)) (P + D * Q)
    rw [sub_add_cancel] at ht
    have hZ := ht.trans (add_le_add hsmall (norm_add_le P (D * Q)))
    rw [norm_mul D Q, show ‖D‖ = 1 from cgl_square_dual_norm χ hp hs, one_mul] at hZ
    have hz : ‖Z‖ = 2 * Real.pi * ‖χ.LFunction s‖ ^ 2 := by
      dsimp only [Z]
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
        Complex.norm_ofNat]
    rw [hz] at hZ
    have hm : ‖χ.LFunction s‖ ^ 2 ≤ 2 * Real.pi * ‖χ.LFunction s‖ ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) (by linarith only [Real.pi_gt_three])
    linarith only [hZ, hm]
  have hM : 0 ≤ M := MeasureTheory.integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have hE (ψ : DirichletCharacter ℂ q) (t : ℝ) : 0 ≤ cglHybridEnergy ψ c N t := by
    unfold cglHybridEnergy
    exact MeasureTheory.integral_nonneg fun _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hscale (w : ℂ) (hw : ‖w‖ ≤ U) : cglHybridScale q ‖w‖ c ^ 2 ≤ cglHybridScale q U c ^ 2 := by
    apply pow_le_pow_left₀ (cgl_hybrid_scale_nonneg q hc (norm_nonneg w))
    exact cgl_hybrid_scale_mono q hc (norm_nonneg w) hw
  have hP : ‖P‖ ^ 2 ≤ cglHybridScale q U c ^ 2 * M * cglHybridEnergy χ c N u :=
    (cgl_square_trunc_norm_sq_le hq.pos χ u hc hN).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hscale s hU) hM) (hE χ u))
  have hQ : ‖Q‖ ^ 2 ≤ cglHybridScale q U c ^ 2 * M * cglHybridEnergy χ⁻¹ c N (-u) :=
    (cgl_square_trunc_norm_sq_le hq.pos χ⁻¹ (-u) hc hN).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hscale s' (hn ▸ hU)) hM)
        (hE χ⁻¹ (-u)))
  have hsum : (‖P‖ + ‖Q‖ + R) ^ 2 ≤ 3 * (‖P‖ ^ 2 + ‖Q‖ ^ 2 + R ^ 2) := by
    nlinarith only [sq_nonneg (‖P‖ - ‖Q‖), sq_nonneg (‖P‖ - R), sq_nonneg (‖Q‖ - R)]
  change ‖χ.LFunction s‖ ^ 4 ≤ _
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
  refine ((pow_le_pow_left₀ (sq_nonneg _) hL 2).trans hsum).trans ?_
  change _ ≤ 3 * (_ + R ^ 2)
  nlinarith only [hP, hQ]

/-- The Gaussian polynomial energy is integrable on a finite height
window, by product integrability against a constant times the Gaussian. -/
private theorem cgl_hybrid_energy_interval {q : ℕ} (χ : DirichletCharacter ℂ q) (c : ℝ) (N : ℕ)
    {a b : ℝ} (hab : a ≤ b) :
    IntervalIntegrable (cglHybridEnergy χ c N) MeasureTheory.volume a b := by
  let μ := MeasureTheory.volume.restrict (Set.Ioc a b)
  let g (v : ℝ) := Real.exp (-(1 / 2 : ℝ) * v ^ 2)
  let S := (Finset.range N).erase 0
  let A (n : ℕ) := cglHybridSquareCoeff (1 / 2 + c) n * χ (n : ZMod q)
  let F (x : ℝ × ℝ) := g x.2 * ‖hybridDirichletPoly S A (x.1 + x.2)‖ ^ 2
  let V := (∑ n ∈ S, ‖A n‖) ^ 2
  have hg : MeasureTheory.Integrable g :=
    integrable_exp_neg_mul_sq (by norm_num only : 0 < (1 / 2 : ℝ))
  have hV : MeasureTheory.Integrable (fun _ : ℝ ↦ V) μ := MeasureTheory.integrable_const V
  have hcont : Continuous F := by
    dsimp only [F, g, hybridDirichletPoly]
    fun_prop
  have hF : MeasureTheory.Integrable F (μ.prod MeasureTheory.volume) := by
    refine
      (hV.mul_prod hg).mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
    change ‖g x.2 * ‖hybridDirichletPoly S A (x.1 + x.2)‖ ^ 2‖ ≤ V * g x.2
    have hp : 0 ≤ g x.2 := (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp (sq_nonneg _)), mul_comm V]
    exact
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (cgl_hybrid_norm_le S A _) 2) hp
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hF.integral_prod_left

/-- The fourth moment over any finite family of primitive nonprincipal
characters is bounded by the fixed-modulus hybrid energy and a uniform
cutoff error. Conjugation preserves the height window and inversion
permutes the full character family used by the hybrid estimate. -/
theorem cgl_primitive_fourth_cutoff_bound {q : ℕ} [NeZero q] (hq : 1 < q)
    (P : Finset (DirichletCharacter ℂ q)) (hP : ∀ χ ∈ P, χ ≠ 1 ∧ χ.IsPrimitive) {T c d σ : ℝ}
    (hT : 1 ≤ T) (hσ : 1 < σ) (hc : 0 < c) (hcd : c ≤ d) (hd : σ ≤ 1 / 2 + d) {N : ℕ} (hN : 0 < N) :
    let g (v : ℝ) := Real.exp (-(1 / 2 : ℝ) * v ^ 2)
    let K := cglHybridScale q (T + 1) c ^ 2 * ∫ v, g v
    let R := 2 * cglSquareTailBound q N (T + 1) d σ
    let B :=
      ∫ v,
        g v *
          (8 * Real.pi * (6 * N + 4 * (2 + q) * (T + |v|)) *
            ∑ n ∈ (Finset.range N).erase 0, ‖cglHybridSquareCoeff (1 / 2 + c) n‖ ^ 2)
    (∑ χ ∈ P, ∫ u in Set.Icc (-T) T, ‖χ.LFunction ⟨1 / 2, u⟩‖ ^ 4) ≤
      6 * K * B + 6 * (q : ℝ) * T * R ^ 2 := by
  intro g K R B
  let J (χ : DirichletCharacter ℂ q) := ∫ u in (-T)..T, cglHybridEnergy χ c N u
  have hTT : -T ≤ T := by linarith only [hT]
  have hK : 0 ≤ K :=
    mul_nonneg (sq_nonneg _) (MeasureTheory.integral_nonneg fun _ ↦ (Real.exp_pos _).le)
  have hE (χ : DirichletCharacter ℂ q) (u : ℝ) : 0 ≤ cglHybridEnergy χ c N u := by
    unfold cglHybridEnergy
    exact MeasureTheory.integral_nonneg fun _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hJ (χ : DirichletCharacter ℂ q) : 0 ≤ J χ :=
    intervalIntegral.integral_nonneg hTT (fun u _ ↦ hE χ u)
  have hB : (∑ χ : DirichletCharacter ℂ q, J χ) ≤ B :=
    cgl_square_gaussian_hybrid (1 / 2 + c) T hT hN
  have hbound (χ : DirichletCharacter ℂ q) (hχ : χ ∈ P) :
    (∫ u in Set.Icc (-T) T, ‖χ.LFunction ⟨1 / 2, u⟩‖ ^ 4) ≤
      3 * (K * (J χ + J χ⁻¹) + 2 * T * R ^ 2) := by
    let F (u : ℝ) := cglHybridEnergy χ c N u
    let G (u : ℝ) := cglHybridEnergy χ⁻¹ c N (-u)
    have hf := cgl_hybrid_energy_interval χ c N hTT
    have hg : IntervalIntegrable G MeasureTheory.volume (-T) T := by
      have h :=
        (IntervalIntegrable.iff_comp_neg (by finiteness)).mp
          (cgl_hybrid_energy_interval χ⁻¹ c N hTT).symm
      simpa only [G, neg_neg] using h
    let H (u : ℝ) := 3 * (K * (F u + G u) + R ^ 2)
    have hH : IntervalIntegrable H MeasureTheory.volume (-T) T :=
      (((hf.add hg).const_mul K).add intervalIntegrable_const).const_mul 3
    have hpoint (u : ℝ) (hu : u ∈ Set.Ioc (-T) T) : ‖χ.LFunction ⟨1 / 2, u⟩‖ ^ 4 ≤ H u := by
      let s : ℂ := (1 / 2 : ℂ) + u * Complex.I
      have hs : s = ⟨1 / 2, u⟩ := by
        dsimp only [s]
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by
            push_cast; rfl]
        apply Complex.ext <;>
          simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
            add_zero, zero_add, mul_one]
      have hn := Complex.norm_le_abs_re_add_abs_im s
      rw [hs] at hn
      have hn' : ‖s‖ ≤ T + 1 := by
        rw [hs]
        have hp := abs_le.mpr ⟨hu.1.le, hu.2⟩
        change ‖(⟨1 / 2, u⟩ : ℂ)‖ ≤ _
        change ‖(⟨1 / 2, u⟩ : ℂ)‖ ≤ |(1 / 2 : ℝ)| + |u| at hn
        rw [abs_of_nonneg (by norm_num only : 0 ≤ (1 / 2 : ℝ))] at hn
        linarith only [hn, hp]
      rw [← hs]
      exact cgl_square_fourth_pointwise hq χ (hP χ hχ).1 (hP χ hχ).2 hσ hc hcd hd hN u hn'
    have hle : (∫ u in Set.Icc (-T) T, ‖χ.LFunction ⟨1 / 2, u⟩‖ ^ 4) ≤ ∫ u in (-T)..T, H u := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hTT]
      exact
        MeasureTheory.integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun _ ↦ pow_nonneg (norm_nonneg _) _)
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hTT).mp hH)
          ((MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr
            (Filter.Eventually.of_forall hpoint))
    refine hle.trans_eq ?_
    dsimp only [H]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add ((hf.add hg).const_mul K) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_add hf hg,
      intervalIntegral.integral_const]
    have hG : (∫ u in (-T)..T, G u) = J χ⁻¹ := by
      dsimp only [G, J]
      rw [intervalIntegral.integral_comp_neg, neg_neg]
    rw [hG]
    change 3 * (K * (J χ + J χ⁻¹) + (T - -T) * R ^ 2) = _
    ring
  refine (Finset.sum_le_sum hbound).trans ?_
  have he := Equiv.sum_comp (Equiv.inv (DirichletCharacter ℂ q)) J
  have hsum : (∑ χ ∈ P, (J χ + J χ⁻¹)) ≤ 2 * B := by
    refine
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun χ _ _ ↦ add_nonneg (hJ χ) (hJ χ⁻¹))).trans
        ?_
    rw [Finset.sum_add_distrib, show (∑ χ : DirichletCharacter ℂ q, J χ⁻¹) = ∑ χ, J χ from he]
    linarith only [hB]
  have hcard : (P.card : ℝ) ≤ q := by
    have heq : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
      rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    exact Nat.cast_le.mpr ((Finset.card_le_univ P).trans (heq ▸ Nat.totient_le q))
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  have h₁ := mul_le_mul_of_nonneg_left hsum hK
  have h₂ :=
    mul_le_mul_of_nonneg_right hcard
      (mul_nonneg (mul_nonneg zero_le_two (zero_le_one.trans hT)) (sq_nonneg R))
  nlinarith only [h₁, h₂]

/-- For a height bound at least one, the fixed level coefficient on the
shifted interval is nonnegative. Use the absolute shift in both Gaussian averages. -/
private theorem cgl_shifted_coeff_nonneg (q N : ℕ) {T : ℝ} (hT : 1 ≤ T) (v : ℝ) :
    0 ≤ 8 * Real.pi * (6 * N + 4 * (2 + (q : ℝ)) * (T + |v|)) := by
  exact
    mul_nonneg (mul_nonneg (by norm_num only) Real.pi_pos.le)
      (add_nonneg (mul_nonneg (by norm_num only) (Nat.cast_nonneg _))
        (mul_nonneg (mul_nonneg zero_le_four (add_nonneg zero_le_two (Nat.cast_nonneg _)))
          (add_nonneg (zero_le_one.trans hT) (abs_nonneg _))))

/-- The integrated hybrid cost is bounded by a universal constant times
the cutoff plus the modulus-height product, times the coefficient energy. -/
theorem cgl_gaussian_hybrid_cost :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ {q N : ℕ} {T E : ℝ},
          1 ≤ q →
            1 ≤ T →
            0 ≤ E →
            (∫ v : ℝ,
                Real.exp (-(1 / 2 : ℝ) * v ^ 2) *
                  (8 * Real.pi * (6 * N + 4 * (2 + q) * (T + |v|)) * E)) ≤
              C * ((N : ℝ) + q * T) * E := by
  let g (v : ℝ) := Real.exp (-(1 / 2 : ℝ) * v ^ 2)
  let G (v : ℝ) := g v * (1 + |v|)
  have hg : MeasureTheory.Integrable g :=
    integrable_exp_neg_mul_sq (by norm_num only : 0 < (1 / 2 : ℝ))
  have hv : MeasureTheory.Integrable (fun v : ℝ ↦ |v| * g v) := by
    have hn := (integrable_mul_exp_neg_mul_sq (by norm_num only : 0 < (1 / 2 : ℝ))).norm
    simpa only [g, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)] using hn
  have hG : MeasureTheory.Integrable G :=
    (hg.add hv).congr
      (Filter.Eventually.of_forall fun v ↦ by
        change g v + |v| * g v = g v * (1 + |v|)
        ring)
  refine
    ⟨96 * Real.pi * (∫ v, G v),
      mul_nonneg (mul_nonneg (by norm_num only) Real.pi_pos.le)
        (MeasureTheory.integral_nonneg fun v ↦
          mul_nonneg (Real.exp_pos _).le (add_nonneg zero_le_one (abs_nonneg _))),
      ?_⟩
  intro q N T E hq hT hE
  let L := 96 * Real.pi * ((N : ℝ) + q * T) * E
  refine
    (MeasureTheory.integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun v ↦
            mul_nonneg (Real.exp_pos _).le (mul_nonneg (cgl_shifted_coeff_nonneg q N hT v) hE))
          (hG.const_mul L) (Filter.Eventually.of_forall fun v ↦ ?_)).trans_eq
      ?_
  · have hq' : 1 ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
    have ht : T + |v| ≤ T * (1 + |v|) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hT) (abs_nonneg v)]
    have hq₂ : 2 + (q : ℝ) ≤ 3 * q := by linarith only [hq']
    have h :=
      mul_le_mul hq₂ ht (add_nonneg (zero_le_one.trans hT) (abs_nonneg _))
        (mul_nonneg zero_le_three (Nat.cast_nonneg _))
    have hb : 6 * (N : ℝ) + 4 * (2 + q) * (T + |v|) ≤ 12 * ((N : ℝ) + q * T) * (1 + |v|) := by
      nlinarith only [h, mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (abs_nonneg v),
        Nat.cast_nonneg (α := ℝ) N]
    change g v * (8 * Real.pi * (6 * N + 4 * (2 + q) * (T + |v|)) * E) ≤ L * G v
    exact
      (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hb (mul_nonneg (by norm_num only) Real.pi_pos.le)) hE)
            (Real.exp_pos _).le).trans_eq
        (by
          dsimp only [L, G]; ring)
  · rw [MeasureTheory.integral_const_mul]
    dsimp only [L]
    ring

/-- A fixed contour line has cost at most a constant times the
modulus-height product to the power of its real shift. -/
private theorem cgl_hybrid_scale_uniform {x : ℝ} (hx : 0 < x) :
    ∃ C : ℝ,
      0 ≤ C ∧ ∀ (q : ℕ) {T : ℝ}, 1 ≤ T → cglHybridScale q (T + 1) x ≤ C * ((q : ℝ) * T) ^ x := by
  let B := Gamma.digammaLogErrorBound + (1 / 4 : ℝ)⁻¹
  let D := Real.exp (x ^ 2 + B * x + (x + Real.pi + B) ^ 2 / 2) / x
  have hD : 0 ≤ D := div_nonneg (Real.exp_pos _).le hx.le
  have hbase := add_nonneg zero_le_four hx.le
  refine ⟨(4 + x) ^ x * D, mul_nonneg (Real.rpow_nonneg hbase _) hD, fun q T hT ↦ ?_⟩
  have hT' : 0 ≤ T := zero_le_one.trans hT
  have hu : T + 1 + x + 2 ≤ (4 + x) * T := by
    nlinarith only [mul_nonneg (add_nonneg zero_le_three hx.le) (sub_nonneg.mpr hT)]
  have hb : (q : ℝ) * (T + 1 + x + 2) ≤ (4 + x) * ((q : ℝ) * T) := by
    calc
      _ ≤ (q : ℝ) * ((4 + x) * T) := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)
      _ = _ := by ring
  change ((q : ℝ) * (T + 1 + x + 2)) ^ x * D ≤ _
  refine
    (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (cgl_scale_base_nonneg q (add_nonneg hT' zero_le_one) hx) hb hx.le)
          hD).trans_eq
      ?_
  rw [Real.mul_rpow hbase (mul_nonneg (Nat.cast_nonneg _) hT')]
  ring

/-- Choosing a cutoff of scale (qT)^(1+ε/4), a small positive main line,
and a fixed right line depending on ε yields the primitive critical-line
fourth moment with exponent 1+ε. -/
theorem cgl_primitive_fourth_power {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ {q : ℕ} [NeZero q],
          1 < q →
            ∀ (P : Finset (DirichletCharacter ℂ q)),
              (∀ χ ∈ P, χ ≠ 1 ∧ χ.IsPrimitive) →
                ∀ {T : ℝ},
                  1 ≤ T →
                    (∑ χ ∈ P, ∫ u in Set.Icc (-T) T, ‖χ.LFunction ⟨1 / 2, u⟩‖ ^ 4) ≤
                      C * ((q : ℝ) * T) ^ (1 + ε) := by
  let e := ε / 4
  let d := 2 * (1 + e) / e
  have he : 0 < e := by
    dsimp only [e]; linarith only [hε]
  have he₁ : e ≤ 1 := by
    dsimp only [e]; linarith only [hε₁]
  have hd : 0 < d := by exact div_pos (mul_pos zero_lt_two (add_pos zero_lt_one he)) he
  have hde : d * e = 2 * (1 + e) := by
    dsimp only [d]
    rw [div_mul_cancel₀ _ he.ne']
  have hd₂ : 2 ≤ d := by
    dsimp only [d]
    apply (le_div_iff₀ he).mpr
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) zero_le_two
  have hed : e ≤ d := he₁.trans (by linarith only [hd₂])
  obtain ⟨K₀, hK₀, hK⟩ := cgl_hybrid_scale_uniform he
  obtain ⟨R₀, hR₀, hR⟩ := cgl_hybrid_scale_uniform hd
  obtain ⟨E, hE, hEs⟩ := cgl_hybrid_square_energy_bound he
  obtain ⟨B₀, hB₀, hB⟩ := cgl_gaussian_hybrid_cost
  let M := ∫ v : ℝ, Real.exp (-(1 / 2 : ℝ) * v ^ 2)
  let Z := ∑' n : ℕ, ‖LSeries.term cglDivisorCoeff (2 : ℂ) n‖
  let A := K₀ ^ 2 * M
  let B := B₀ * 3 * E
  let R := 2 * R₀ * Z * M
  have hM : 0 ≤ M := MeasureTheory.integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have hZ : 0 ≤ Z := tsum_nonneg fun _ ↦ norm_nonneg _
  have hA : 0 ≤ A := mul_nonneg (sq_nonneg _) hM
  have hBp : 0 ≤ B := by exact mul_nonneg (mul_nonneg hB₀ zero_le_three) hE
  have hRp : 0 ≤ R := by exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hR₀) hZ) hM
  have h₆ : (0 : ℝ) ≤ 6 := by norm_num only
  refine
    ⟨6 * A * B + 6 * R ^ 2,
      add_nonneg (mul_nonneg (mul_nonneg h₆ hA) hBp) (mul_nonneg h₆ (sq_nonneg _)), ?_⟩
  intro q inst hq P hP T hT
  let Q := (q : ℝ) * T
  let N : ℕ := ⌈Q ^ (1 + e)⌉₊
  have hQ : 1 ≤ Q := by exact one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hq.le) hT
  have hQ₀ : 0 < Q := zero_lt_one.trans_le hQ
  have hQe : Q ≤ Q ^ (1 + e) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hQ (show 1 ≤ 1 + e by linarith only [he])
  have hN : 0 < N := by
    apply (Nat.cast_pos (α := ℝ)).mp
    exact hQ₀.trans_le (hQe.trans (Nat.le_ceil _))
  have hN' : (N : ℝ) ≤ 2 * Q ^ (1 + e) := by
    have h := (Nat.ceil_lt_add_one (Real.rpow_nonneg hQ₀.le (1 + e))).le
    nlinarith only [h, hQ, hQe]
  have hNK : (N : ℝ) + Q ≤ 3 * Q ^ (1 + e) := by linarith only [hN', hQe]
  let K' := cglHybridScale q (T + 1) e ^ 2 * M
  let R' := 2 * cglSquareTailBound q N (T + 1) d 2
  let B' :=
    ∫ v : ℝ,
      Real.exp (-(1 / 2 : ℝ) * v ^ 2) *
        (8 * Real.pi * (6 * N + 4 * (2 + q) * (T + |v|)) *
          ∑ n ∈ (Finset.range N).erase 0, ‖cglHybridSquareCoeff (1 / 2 + e) n‖ ^ 2)
  have hT₁ := add_nonneg (zero_le_one.trans hT) zero_le_one
  have hsd := cgl_hybrid_scale_nonneg q hd hT₁
  have hK' : K' ≤ A * Q ^ (2 * e) := by
    have hs : 0 ≤ cglHybridScale q (T + 1) e := by exact cgl_hybrid_scale_nonneg q he hT₁
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs (hK q hT) 2) hM).trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast (Q ^ e) (2 : ℕ), ← Real.rpow_mul hQ₀.le]
    norm_num only [Nat.cast_ofNat]
    rw [mul_comm e 2]
    dsimp only [A]
    ring
  have hB' : B' ≤ B * Q ^ (1 + e) := by
    have henergy : 0 ≤ ∑ n ∈ (Finset.range N).erase 0, ‖cglHybridSquareCoeff (1 / 2 + e) n‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    refine (hB hq.le hT henergy).trans ?_
    have hfac := mul_le_mul_of_nonneg_left hNK hB₀
    exact
      (mul_le_mul hfac (hEs _) henergy
            (mul_nonneg hB₀ (mul_nonneg zero_le_three (Real.rpow_nonneg hQ₀.le _)))).trans_eq
        (by
          dsimp only [B]; ring)
  have hR' : R' ≤ R := by
    let k := 2 - (1 / 2 + d)
    have hk : k ≤ 0 := by
      dsimp only [k]; linarith only [hd₂]
    have hp : (N : ℝ) ^ k ≤ Q ^ ((1 + e) * k) := by
      rw [Real.rpow_mul hQ₀.le]
      exact Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hQ₀ _) (Nat.le_ceil _) hk
    have hexp : d + (1 + e) * k ≤ 0 := by
      dsimp only [k]
      nlinarith only [hde, he]
    have hqp : Q ^ d * Q ^ ((1 + e) * k) ≤ 1 := by
      rw [← Real.rpow_add hQ₀]
      exact Real.rpow_le_one_of_one_le_of_nonpos hQ hexp
    have hs : 0 ≤ cglHybridScale q (T + 1) d := by exact hsd
    have hf :=
      mul_le_mul (hR q hT) hp (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (mul_nonneg hR₀ (Real.rpow_nonneg hQ₀.le _))
    have hf' : cglHybridScale q (T + 1) d * (N : ℝ) ^ k ≤ R₀ := by
      refine hf.trans ?_
      rw [mul_assoc]
      exact mul_le_of_le_one_right hR₀ hqp
    change 2 * (cglHybridScale q (T + 1) d * ((N : ℝ) ^ k * Z) * M) ≤ R
    rw [← mul_assoc (cglHybridScale q (T + 1) d)]
    exact
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hf' hZ) hM)
            zero_le_two).trans_eq
        (by
          dsimp only [R]; ring)
  have hprim :=
    cgl_primitive_fourth_cutoff_bound hq P hP hT (by norm_num only : (1 : ℝ) < 2) he hed
      (show (2 : ℝ) ≤ 1 / 2 + d by linarith only [hd₂]) hN
  change _ ≤ 6 * K' * B' + 6 * (q : ℝ) * T * R' ^ 2 at hprim
  rw [mul_assoc (6 : ℝ) (q : ℝ) T] at hprim
  refine hprim.trans ?_
  have hB'₀ : 0 ≤ B' :=
    MeasureTheory.integral_nonneg fun _ ↦ by
      exact
        mul_nonneg (Real.exp_pos _).le
          (mul_nonneg (cgl_shifted_coeff_nonneg q N hT _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hR'₀ : 0 ≤ R' := by
    change 0 ≤ 2 * (cglHybridScale q (T + 1) d * ((N : ℝ) ^ _ * Z) * M)
    exact
      mul_nonneg zero_le_two
        (mul_nonneg (mul_nonneg hsd (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hZ)) hM)
  have hmain := mul_le_mul hK' hB' hB'₀ (mul_nonneg hA (Real.rpow_nonneg hQ₀.le _))
  have hmain' : K' * B' ≤ A * B * Q ^ (1 + ε) := by
    refine hmain.trans ?_
    rw [show A * Q ^ (2 * e) * (B * Q ^ (1 + e)) = A * B * (Q ^ (2 * e) * Q ^ (1 + e)) by ring, ←
      Real.rpow_add hQ₀]
    exact
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hQ
          (by
            dsimp only [e]; linarith only [hε]))
        (mul_nonneg hA hBp)
  have herror : Q * R' ^ 2 ≤ Q ^ (1 + ε) * R ^ 2 := by
    have hq' : Q ≤ Q ^ (1 + ε) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hQ (show 1 ≤ 1 + ε by linarith only [hε])
    exact mul_le_mul hq' (pow_le_pow_left₀ hR'₀ hR' 2) (sq_nonneg _) (Real.rpow_nonneg hQ₀.le _)
  nlinarith only [hmain', herror]

/-- The uniform primitive fourth moment includes modulus one, whose
nonprincipal primitive family is empty. -/
theorem cgl_primitive_fourth_uniform {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ {q : ℕ} [NeZero q] {T : ℝ},
          1 ≤ T →
            let P : Finset (DirichletCharacter ℂ q) := by
              classical exact (primitiveCharacters q).erase 1
            (∑ χ ∈ P, ∫ t in Set.Icc (-T) T, ‖χ.LFunction ⟨1 / 2, t⟩‖ ^ 4) ≤
              C * ((q : ℝ) * T) ^ (1 + ε) := by
  classical
  obtain ⟨C, hC, h⟩ := cgl_primitive_fourth_power hε hε₁
  refine ⟨C, hC, ?_⟩
  intro q inst T hT
  dsimp only
  by_cases hq : 1 < q
  · refine h hq _ (fun χ hχ ↦ ?_) hT
    obtain ⟨hn, hp⟩ := Finset.mem_erase.mp hχ
    exact ⟨hn, (Finset.mem_filter.mp hp).2⟩
  · have hq₁ : q = 1 := (Nat.le_of_not_gt hq).antisymm (Nat.pos_of_ne_zero (NeZero.ne q))
    subst q
    refine
      (Finset.sum_nonpos fun χ hχ ↦ ?_).trans
        (mul_nonneg hC (Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hT)) _))
    exact (((@Finset.mem_erase _ (Classical.decEq _) _ _ _).mp hχ).1 χ.level_one).elim

end PseudoPrime.AnalyticNumberTheory.LogFreeDensity
