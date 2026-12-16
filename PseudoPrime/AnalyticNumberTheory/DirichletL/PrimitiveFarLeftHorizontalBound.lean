/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.DirichletL.PrimitiveCentralHorizontalBound
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.HorizontalFarLeftBound
public import PseudoPrime.AnalyticNumberTheory.DirichletL.GammaFactorGrowth
public import PseudoPrime.AnalyticNumberTheory.DirichletL.FarLeftReflection

/-!
# Far-left horizontal reciprocal-kernel integrals vanish

The reflection estimates in `FarLeftReflection` bound the ordinary logarithmic derivative
on the fixed strip `[-A-1/2,-2]` by `O_A(|T|+1)`. The reciprocal Mellin factor supplies
two powers of height in the denominator. Integrating over the fixed segment therefore
gives a quantity tending to zero, for both quadratic and general primitive characters.
-/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.DirichletL

/-! ### The far-left reciprocal contour kernel's pointwise bound

The reflection and logarithmic-derivative estimates are supplied by `FarLeftReflection`.
Its quadratic and inverse-character forms feed the corresponding height-sequence bounds
below; the pointwise kernel estimate itself has no character restrictions. -/

/--
Input/assumptions: `x ≥ 1`, `σ ≤ -2`, `T ≠ 0`, and a bound `‖logDeriv (LFunction χ) (σ + T i)‖ /
T² ≤ η`.
Conclusion: `‖DirichletL.dirichletReciprocalContourKernel x χ (σ + T i)‖ ≤ η` (the constant
`x` need not
appear on the right, unlike the central-strip case).
Content: same structure as
`DirichletL.norm_reciprocalKernel_horizontal_le`, except
`‖x ^ (s - 1)‖ = x ^ (σ - 1) ≤ x ^ (-3) ≤ 1` (`σ - 1 ≤ -3` from `σ ≤ -2`, and `x ^ (-3) ≤ 1` from
`x ≥ 1`), so the numerator bound is `η * T²` rather than `η * T² * x`.
Role: the horizontal estimate pointwise kernel ingredient on the far-left strip.
-/
theorem norm_reciprocalKernel_farLeft_le {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    {x σ T η : ℝ} (hx : 1 ≤ x) (hσ : σ ≤ -2) (hT : T ≠ 0)
    (hL : ‖logDeriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + (T : ℂ) * Complex.I)‖ / T ^ 2 ≤ η) :
    ‖dirichletReciprocalContourKernel x χ ((σ : ℂ) + (T : ℂ) * Complex.I)‖ ≤ η := by
  set s : ℂ := (σ : ℂ) + (T : ℂ) * Complex.I with hs_def
  have hsim : s.im = T := by
    simp only [hs_def, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
  have hsre : s.re = σ := by
    simp only [hs_def, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
  have hs1im : (s - 1).im = T := by
    simp only [hs_def, Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add,
      Complex.one_im, sub_zero]
  have hxpos : (0 : ℝ) < x := lt_of_lt_of_le zero_lt_one hx
  have hxs : ‖(x : ℂ) ^ (s - 1)‖ = x ^ (σ - 1) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hxpos, Complex.sub_re, hsre, Complex.one_re]
  have hxσpos : (0 : ℝ) < x ^ (σ - 1) := Real.rpow_pos_of_pos hxpos (σ - 1)
  have hxσ_le : x ^ (σ - 1) ≤ 1 := by
    have h1 : x ^ (σ - 1) ≤ x ^ (0 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx (by linarith only [hσ])
    rwa [Real.rpow_zero] at h1
  have htabs_pos : (0 : ℝ) < |T| := abs_pos.mpr hT
  have hsnorm_ge : |T| ≤ ‖s‖ := by
    have h := Complex.abs_im_le_norm s
    rwa [hsim] at h
  have hs1norm_ge : |T| ≤ ‖s - 1‖ := by
    have h := Complex.abs_im_le_norm (s - 1)
    rwa [hs1im] at h
  have hK_eq :
    ‖dirichletReciprocalContourKernel x χ s‖ =
      ‖logDeriv (DirichletCharacter.LFunction χ) s‖ * x ^ (σ - 1) / (‖s‖ * ‖s - 1‖) := by
    have hlogDeriv_eq :
      ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖ =
        ‖logDeriv (DirichletCharacter.LFunction χ) s‖ := by
      rw [logDeriv_apply]
    unfold dirichletReciprocalContourKernel
    rw [norm_div, norm_mul, norm_neg, hxs, hlogDeriv_eq, norm_mul]
  rw [hK_eq]
  have h1 :
    ‖logDeriv (DirichletCharacter.LFunction χ) s‖ * x ^ (σ - 1) ≤
      ‖logDeriv (DirichletCharacter.LFunction χ) s‖ * 1 :=
    mul_le_mul_of_nonneg_left hxσ_le (norm_nonneg _)
  have h2 : (0 : ℝ) ≤ ‖logDeriv (DirichletCharacter.LFunction χ) s‖ * x ^ (σ - 1) :=
    mul_nonneg (norm_nonneg _) hxσpos.le
  have h3 : T ^ 2 ≤ ‖s‖ * ‖s - 1‖ := by
    calc
      T ^ 2 = |T| * |T| := by rw [← sq_abs T, sq]
      _ ≤ ‖s‖ * ‖s - 1‖ :=
        mul_le_mul hsnorm_ge hs1norm_ge htabs_pos.le (le_trans htabs_pos.le hsnorm_ge)
  have hTsq_pos := sq_pos_of_ne_zero hT
  calc
    ‖logDeriv (DirichletCharacter.LFunction χ) s‖ * x ^ (σ - 1) / (‖s‖ * ‖s - 1‖) ≤
        ‖logDeriv (DirichletCharacter.LFunction χ) s‖ * x ^ (σ - 1) / T ^ 2 :=
      div_le_div_of_nonneg_left h2 hTsq_pos h3
    _ ≤ ‖logDeriv (DirichletCharacter.LFunction χ) s‖ * 1 / T ^ 2 :=
      div_le_div_of_nonneg_right h1 hTsq_pos.le
    _ = ‖logDeriv (DirichletCharacter.LFunction χ) s‖ / T ^ 2 := by ring
    _ ≤ η := hL

/-! ### The fixed-`A` far-left horizontal integral vanishes -/

/-- For any heights tending to infinity, a nonnegative linear bound divided
by the height squared tends to zero. Comparison with twice the coefficient over
the height controls the far-left pieces of both horizontal kernels. -/
theorem tendsto_farLeft_majorant {T : ℕ → ℝ} (hT : Filter.Tendsto T Filter.atTop Filter.atTop)
    {D : ℝ} (hD : 0 ≤ D) :
    Filter.Tendsto (fun k => D * (T k + 1) / (T k) ^ 2) Filter.atTop (nhds 0) := by
  have hu : Filter.Tendsto (fun k => 2 * D / T k) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hT
  apply squeeze_zero' _ _ hu
  · filter_upwards [hT.eventually_ge_atTop 0] with k hk
    exact div_nonneg (mul_nonneg hD (add_nonneg hk zero_le_one)) (sq_nonneg _)
  · filter_upwards [hT.eventually_ge_atTop 1] with k hk
    have hp := zero_lt_one.trans_le hk
    rw [div_le_div_iff₀ (sq_pos_of_pos hp) hp]
    have h := mul_le_mul_of_nonneg_left (show T k + 1 ≤ 2 * T k by linarith only [hk]) hD
    exact (mul_le_mul_of_nonneg_right h hp.le).trans_eq (by ring)

/--
Input/assumptions: `A ≥ 2`, `N ≥ 2`, `χ` primitive non-principal mod `N` with `χ⁻¹ ≠ 1`, GRH (no
quadratic hypothesis), `x ≥ 1`.
Conclusion: same as
`DirichletL.reciprocal_farLeft_heightBound_GRH`.
Content: use `norm_L_logDeriv_farLeft_bound` and the height facts
`primitiveHorizontalHeightSeq`, `tendsto_horizontalHeightSeq_GRH`,
and `primitiveHorizontalHeightSeq_ge`;
`DirichletL.norm_reciprocalKernel_farLeft_le` never mentioned
`χ.IsQuadratic` and is reused
verbatim.
Role: supplies the far-left integral envelope for the generic horizontal-edge limit.
-/
theorem reciprocal_farLeft_heightBound_GRH (A : ℕ) (hA : 2 ≤ A) {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    {χ : DirichletCharacter ℂ N} (hGRH : GRH.GeneralizedRiemannHypothesis)
    (hprimitive : χ.IsPrimitive) (hne : χ ≠ 1) (hinv : χ⁻¹ ≠ 1) {x : ℝ} (hx : 1 ≤ x) :
    ∃ μ : ℕ → ℝ,
      Filter.Tendsto μ Filter.atTop (nhds 0) ∧
        ∀ k : ℕ,
          ‖∫ σ in (-(A : ℝ) - 1 / 2)..(-2 : ℝ),
                  dirichletReciprocalContourKernel x χ
                    ((σ : ℂ) +
                      primitiveHorizontalHeightSeq hN2 hGRH hprimitive hne hinv k * Complex.I)‖ ≤
              μ k ∧
            ‖∫ σ in (-(A : ℝ) - 1 / 2)..(-2 : ℝ),
                  dirichletReciprocalContourKernel x χ
                    ((σ : ℂ) -
                      primitiveHorizontalHeightSeq hN2 hGRH hprimitive hne hinv k * Complex.I)‖ ≤
              μ k := by
  have hAab : -(A : ℝ) - 1 / 2 ≤ -2 := by
    have hA' : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
    linarith only [hA']
  obtain ⟨D, hDnonneg, hD⟩ := norm_L_logDeriv_farLeft_bound A hprimitive hne hinv
  set T : ℕ → ℝ := primitiveHorizontalHeightSeq hN2 hGRH hprimitive hne hinv with hT_def
  have hT_tendsto : Filter.Tendsto T Filter.atTop Filter.atTop :=
    tendsto_horizontalHeightSeq_GRH hN2 hGRH hprimitive hne hinv
  set η : ℕ → ℝ := fun k => D * (T k + 1) / (T k) ^ 2 with hη_def
  set L : ℝ := |(-2 : ℝ) - (-(A : ℝ) - 1 / 2)| with hL_def
  set μ : ℕ → ℝ := fun k => η k * L with hμ_def
  have hη_tendsto : Filter.Tendsto η Filter.atTop (nhds 0) :=
    tendsto_farLeft_majorant hT_tendsto hDnonneg
  have hge (k : ℕ) : 1 ≤ T k :=
    (le_add_of_nonneg_left (Nat.cast_nonneg k)).trans
      (primitiveHorizontalHeightSeq_ge hN2 hGRH hprimitive hne hinv k)
  have hpos (k : ℕ) := zero_lt_one.trans_le (hge k)
  refine ⟨μ, by simpa only [hμ_def, zero_mul] using hη_tendsto.mul_const L, fun k => ⟨?_, ?_⟩⟩
  · have hTk_ge1 := hge k
    have hTk_pos := hpos k
    have hTksq_pos := sq_pos_of_pos hTk_pos
    have hTk_ne : T k ≠ 0 := ne_of_gt hTk_pos
    have hbound :=
      intervalIntegral.norm_integral_le_of_norm_le_const (a := (-(A : ℝ) - 1 / 2)) (b := -2) (f :=
        fun σ : ℝ => dirichletReciprocalContourKernel x χ ((σ : ℂ) + T k * Complex.I)) (C := η k)
        (by
          rintro σ hσ
          rw [Set.uIoc_of_le hAab] at hσ
          obtain ⟨hσ1, hσ2⟩ := hσ
          have hLbase :=
            hD σ (T k) hσ1.le hσ2
              (by
                rw [abs_of_nonneg hTk_pos.le]
                exact hTk_ge1)
          rw [abs_of_nonneg hTk_pos.le] at hLbase
          have hL' :
            ‖logDeriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + T k * Complex.I)‖ / (T k) ^ 2 ≤
              η k := by
            rw [hη_def]
            exact div_le_div_of_nonneg_right hLbase hTksq_pos.le
          exact norm_reciprocalKernel_farLeft_le hx hσ2 hTk_ne hL')
    rwa [hμ_def, hL_def]
  · have hTk_ge1 := hge k
    have hTk_pos := hpos k
    have hTksq_pos := sq_pos_of_pos hTk_pos
    have hTk_ne : T k ≠ 0 := ne_of_gt hTk_pos
    have hform :
      ∀ σ : ℝ, (σ : ℂ) - (T k : ℂ) * Complex.I = (σ : ℂ) + ((-(T k) : ℝ) : ℂ) * Complex.I :=
      fun σ => by
      push_cast
      ring
    have hbound :=
      intervalIntegral.norm_integral_le_of_norm_le_const (a := (-(A : ℝ) - 1 / 2)) (b := -2) (f :=
        fun σ : ℝ => dirichletReciprocalContourKernel x χ ((σ : ℂ) - T k * Complex.I)) (C := η k)
        (by
          rintro σ hσ
          rw [Set.uIoc_of_le hAab] at hσ
          obtain ⟨hσ1, hσ2⟩ := hσ
          rw [hform σ]
          have hTk_abs : (1 : ℝ) ≤ |-(T k)| := by
            rw [abs_neg, abs_of_nonneg hTk_pos.le]
            exact hTk_ge1
          have hLbase := hD σ (-(T k)) hσ1.le hσ2 hTk_abs
          rw [abs_neg, abs_of_nonneg hTk_pos.le] at hLbase
          have hL2' :
            ‖logDeriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + ((-(T k) : ℝ) : ℂ) * Complex.I)‖ /
                (-(T k)) ^ 2 ≤
              η k := by
            rw [neg_sq, hη_def]
            exact div_le_div_of_nonneg_right hLbase hTksq_pos.le
          exact norm_reciprocalKernel_farLeft_le hx hσ2 (neg_ne_zero.mpr hTk_ne) hL2')
    rwa [hμ_def, hL_def]

/--
Input/assumptions: same as
`reciprocal_farLeft_heightBound_GRH`.
Conclusion: both fixed-`A` far-left horizontal-segment integrals of the reciprocal contour kernel,
at height `± DirichletL.primitiveHorizontalHeightSeq k`, tend to `0` as `k → ∞` (no
quadratic
hypothesis).
Content: `squeeze_zero_norm`.
Role: supplies the far-left component of the generic horizontal-edge limit.
-/
theorem tendsto_reciprocal_farLeft_GRH (A : ℕ) (hA : 2 ≤ A) {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    {χ : DirichletCharacter ℂ N} (hGRH : GRH.GeneralizedRiemannHypothesis)
    (hprimitive : χ.IsPrimitive) (hne : χ ≠ 1) (hinv : χ⁻¹ ≠ 1) {x : ℝ} (hx : 1 ≤ x) :
    Filter.Tendsto
        (fun k : ℕ =>
          ∫ σ in (-(A : ℝ) - 1 / 2)..(-2 : ℝ),
            dirichletReciprocalContourKernel x χ
              ((σ : ℂ) + primitiveHorizontalHeightSeq hN2 hGRH hprimitive hne hinv k * Complex.I))
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto
        (fun k : ℕ =>
          ∫ σ in (-(A : ℝ) - 1 / 2)..(-2 : ℝ),
            dirichletReciprocalContourKernel x χ
              ((σ : ℂ) - primitiveHorizontalHeightSeq hN2 hGRH hprimitive hne hinv k * Complex.I))
        Filter.atTop (nhds 0) := by
  obtain ⟨μ, hμ_tendsto, hμ⟩ :=
    reciprocal_farLeft_heightBound_GRH A hA hN2 hGRH hprimitive hne hinv hx
  exact
    ⟨squeeze_zero_norm (fun k => (hμ k).1) hμ_tendsto,
      squeeze_zero_norm (fun k => (hμ k).2) hμ_tendsto⟩

end PseudoPrime.AnalyticNumberTheory.DirichletL
