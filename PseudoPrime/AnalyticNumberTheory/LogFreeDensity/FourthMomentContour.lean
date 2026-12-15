/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.DirichletL.CompletedLFunctionConj
public import PseudoPrime.AnalyticNumberTheory.Gamma.UniformDigamma
public import PseudoPrime.AnalyticNumberTheory.Rectangles.LocalResidueAssembly
import PseudoPrime.AnalyticNumberTheory.Rectangles.NonnegativeStripLimits
public import PseudoPrime.AnalyticNumberTheory.Rectangles.VerticalLimits
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import PseudoPrime.AnalyticNumberTheory.DirichletL.Growth
import PseudoPrime.AnalyticNumberTheory.DirichletL.GammaFactorVerticalGrowth
import PseudoPrime.Analysis.GammaMellin

/-! # The symmetric completed-product contour for the critical fourth moment -/

public section

namespace PseudoPrime.AnalyticNumberTheory.LogFreeDensity

/-- The two completed factors use conjugate ordinates. The factor q to the
power z balances the two conductor powers in the functional equations. -/
noncomputable def cglCompletedPair {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s z : ℂ) : ℂ :=
  (q : ℂ) ^ z * (χ.completedLFunction (s + z) * χ⁻¹.completedLFunction ((starRingEnd ℂ) s + z))

/-- At critical real part the completed product is even in the shift.
The two functional equations exchange the factors and the root numbers cancel. -/
theorem cgl_completed_pair_even {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {s : ℂ} (hs : s.re = 1 / 2) : Function.Even (cglCompletedPair χ s) := by
  intro z
  have he : 1 - s = (starRingEnd ℂ) s := by
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.one_re, Complex.conj_re, hs]
      norm_num only
    · simp only [Complex.sub_im, Complex.one_im, Complex.conj_im, zero_sub]
  have he' : 1 - (starRingEnd ℂ) s = s := by
    rw [← he]; ring
  have h1 := hχ.completedLFunction_one_sub ((starRingEnd ℂ) s + z)
  have h2 := hχ.inv.completedLFunction_one_sub (s + z)
  rw [show 1 - ((starRingEnd ℂ) s + z) = s + -z by
      rw [← he]; ring] at h1
  rw [show 1 - (s + z) = (starRingEnd ℂ) s + -z by
      rw [← he]; ring,
    inv_inv] at h2
  rw [cglCompletedPair, cglCompletedPair, h1, h2]
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  calc
    _ =
        ((q : ℂ) ^ (-z) * ((q : ℂ) ^ ((starRingEnd ℂ) s + z - 1 / 2) * (q : ℂ) ^ (s + z - 1 / 2))) *
          (χ.rootNumber * χ⁻¹.rootNumber) *
          (χ.completedLFunction (s + z) * χ⁻¹.completedLFunction ((starRingEnd ℂ) s + z)) :=
      by ring
    _ = _ := by
      rw [DirichletCharacter.rootNumber_mul_rootNumber_inv hχ, mul_one, ← Complex.cpow_add _ _ hq, ←
        Complex.cpow_add _ _ hq]
      congr 2
      rw [← he]
      ring

/-- The central value of the balanced pair is the norm square of the
completed L-value, by conjugation of the inverse character. -/
theorem cgl_completed_pair_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) :
    cglCompletedPair χ s 0 = (‖χ.completedLFunction s‖ ^ 2 : ℝ) := by
  rw [cglCompletedPair, Complex.cpow_zero, add_zero, add_zero, one_mul, ← DirichletL.completed_conj]
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- For a nonprincipal character, the balanced completed product is entire. -/
theorem cgl_completed_pair_differentiable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (s : ℂ) : Differentiable ℂ (cglCompletedPair χ s) := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hχ' : χ⁻¹ ≠ 1 := fun h ↦ hχ (inv_eq_one.mp h)
  have he (a : ℂ) : Differentiable ℂ (fun z : ℂ ↦ a + z) :=
    (differentiable_const _).add differentiable_id
  exact
    (differentiable_id.const_cpow (Or.inl hq)).mul
      (((DirichletCharacter.differentiable_completedLFunction hχ).comp (he s)).mul
        ((DirichletCharacter.differentiable_completedLFunction hχ').comp (he ((starRingEnd ℂ) s))))

/-- A symmetric rectangle with integrable vertical sides and vanishing
horizontal edges gives the difference of the two vertical integrals by the
residue of the numerator divided by the shift. -/
theorem cgl_residue_integral {F : ℂ → ℂ} (hF : Differentiable ℂ F) {c : ℝ} (hc : 0 < c)
    (hbottom :
      Filter.Tendsto
        (fun n : ℕ ↦
          ∫ x in (-c)..c,
            F ((x : ℂ) - ((n + 1 : ℕ) : ℂ) * Complex.I) / ((x : ℂ) - ((n + 1 : ℕ) : ℂ) * Complex.I))
        Filter.atTop (nhds 0))
    (htop :
      Filter.Tendsto
        (fun n : ℕ ↦
          ∫ x in (-c)..c,
            F ((x : ℂ) + ((n + 1 : ℕ) : ℂ) * Complex.I) / ((x : ℂ) + ((n + 1 : ℕ) : ℂ) * Complex.I))
        Filter.atTop (nhds 0))
    (hi :
      MeasureTheory.Integrable
        (fun t : ℝ ↦ F ((c : ℂ) + t * Complex.I) / ((c : ℂ) + t * Complex.I)))
    (hli :
      MeasureTheory.Integrable
        (fun t : ℝ ↦ F (((-c : ℝ) : ℂ) + t * Complex.I) / (((-c : ℝ) : ℂ) + t * Complex.I))) :
    (∫ t : ℝ, F ((c : ℂ) + t * Complex.I) / ((c : ℂ) + t * Complex.I)) -
        (∫ t : ℝ, F (((-c : ℝ) : ℂ) + t * Complex.I) / (((-c : ℝ) : ℂ) + t * Complex.I)) =
      2 * (Real.pi : ℂ) * F 0 := by
  let K (z : ℂ) := F z / z
  let R (t : ℝ) := K ((c : ℂ) + t * Complex.I)
  let L (t : ℝ) := K ((-c : ℝ) + (t : ℂ) * Complex.I)
  let T (n : ℕ) : ℝ := (n + 1 : ℕ)
  have hT : Filter.Tendsto T Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1)
  have ht :=
    Rectangles.tendsto_boundaryIntegral (K := K) T hT
      (by simpa only [K, T, Complex.ofReal_natCast] using hbottom)
      (by simpa only [K, T, Complex.ofReal_natCast] using htop) hli hi
  have hres (n : ℕ) :
    Rectangles.rectangleBoundaryIntegral K (((-c : ℝ) : ℂ) - T n * Complex.I)
        ((c : ℂ) + T n * Complex.I) =
      2 * Real.pi * Complex.I * F 0 := by
    have hTn : 0 < T n := Nat.cast_pos.mpr (Nat.succ_pos n)
    let z : ℂ := ((-c : ℝ) : ℂ) - T n * Complex.I
    let w : ℂ := (c : ℂ) + T n * Complex.I
    have hzr : z.re = -c := by
      simp only [z, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero]
    have hwr : w.re = c := by
      simp only [w, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
    have hzi : z.im = -T n := by
      simp only [z, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_sub]
    have hwi : w.im = T n := by
      simp only [w, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
    have hre : z.re < w.re := by
      rw [hzr, hwr]; linarith only [hc]
    have him : z.im < w.im := by
      rw [hzi, hwi]; linarith only [hTn]
    have hmem : (0 : ℂ) ∈ Rectangles.rectangleOpenBox z w := by
      rw [Rectangles.rectangleOpenBox, Complex.mem_reProdIm, min_eq_left hre.le,
        max_eq_right hre.le, min_eq_left him.le, max_eq_right him.le, hzr, hwr, hzi, hwi]
      exact ⟨⟨neg_lt_zero.mpr hc, hc⟩, ⟨neg_lt_zero.mpr hTn, hTn⟩⟩
    refine
      Rectangles.boundaryIntegral_simple_pole hre him hmem
        (fun p _ hp ↦ (hF p).div differentiableAt_id hp) (hF.analyticAt 0) ?_
    have hpunct : ∀ᶠ p : ℂ in nhdsWithin (0 : ℂ) ({0}ᶜ : Set ℂ), p ≠ 0 := self_mem_nhdsWithin
    filter_upwards [hpunct] with p hp
    dsimp only [K]
    rw [sub_zero, mul_div_cancel₀ _ hp]
  have hv := tendsto_nhds_unique ht (tendsto_const_nhds.congr (fun n ↦ (hres n).symm))
  change Complex.I * ((∫ t, R t) - ∫ t, L t) = _ at hv
  have he : Complex.I * (((∫ t, R t) - ∫ t, L t) - 2 * (Real.pi : ℂ) * F 0) = 0 := by
    linear_combination hv
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left Complex.I_ne_zero)

/-- A symmetric contour evaluates an even entire numerator at the origin.
The horizontal edge limits and the right-line integrability suffice.
The left line is obtained by reflection and the pole contributes the central value. -/
theorem cgl_even_residue_integral {F : ℂ → ℂ} (hF : Differentiable ℂ F) (heven : Function.Even F)
    {c : ℝ} (hc : 0 < c)
    (hbottom :
      Filter.Tendsto
        (fun n : ℕ ↦
          ∫ x in (-c)..c,
            F ((x : ℂ) - ((n + 1 : ℕ) : ℂ) * Complex.I) / ((x : ℂ) - ((n + 1 : ℕ) : ℂ) * Complex.I))
        Filter.atTop (nhds 0))
    (htop :
      Filter.Tendsto
        (fun n : ℕ ↦
          ∫ x in (-c)..c,
            F ((x : ℂ) + ((n + 1 : ℕ) : ℂ) * Complex.I) / ((x : ℂ) + ((n + 1 : ℕ) : ℂ) * Complex.I))
        Filter.atTop (nhds 0))
    (hi :
      MeasureTheory.Integrable
        (fun t : ℝ ↦ F ((c : ℂ) + t * Complex.I) / ((c : ℂ) + t * Complex.I))) :
    (∫ t : ℝ, F ((c : ℂ) + t * Complex.I) / ((c : ℂ) + t * Complex.I)) = (Real.pi : ℂ) * F 0 := by
  let K (z : ℂ) := F z / z
  let R (t : ℝ) := K ((c : ℂ) + t * Complex.I)
  let L (t : ℝ) := K ((-c : ℝ) + (t : ℂ) * Complex.I)
  have hLR (t : ℝ) : L t = -R (-t) := by
    dsimp only [L, R, K]
    rw [show ((-c : ℝ) : ℂ) + t * Complex.I = -((c : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) by
        simp only [Complex.ofReal_neg]; ring,
      heven, div_neg]
  have hli : MeasureTheory.Integrable L := by
    have h := hi.comp_neg.neg
    exact h.congr (Filter.Eventually.of_forall fun t ↦ (hLR t).symm)
  have hl : (∫ t : ℝ, L t) = -(∫ t : ℝ, R t) := by
    simp_rw [hLR]
    rw [MeasureTheory.integral_neg, MeasureTheory.integral_neg_eq_self R MeasureTheory.volume]
  have h := cgl_residue_integral hF hc hbottom htop hi hli
  change (∫ t, R t) - (∫ t, L t) = _ at h
  rw [hl] at h
  change (∫ t, R t) = _
  linear_combination h / 2

/-- The coefficient of the ordinary pair groups indices with the same
product. The factors at `s` and its conjugate carry the ordinate dependence. -/
noncomputable def cglPairCoeff {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) : ℕ → ℂ :=
  LSeries.convolution (fun n ↦ χ (n : ZMod q) * (n : ℂ) ^ (-s))
    (fun n ↦ χ⁻¹ (n : ZMod q) * (n : ℂ) ^ (-(starRingEnd ℂ) s))

private theorem cgl_pair_term_shift {q : ℕ} (χ : DirichletCharacter ℂ q) (s z : ℂ) (n : ℕ) :
    LSeries.term (fun j ↦ χ (j : ZMod q) * (j : ℂ) ^ (-s)) z n =
      LSeries.term (fun j ↦ χ (j : ZMod q)) (s + z) n := by
  by_cases hn : n = 0
  · subst n
    simp only [LSeries.term_zero]
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, Complex.cpow_neg,
    Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn)]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- On a right line of absolute convergence, the ordinary pair at the two
shifted conjugate arguments is the L-series of the product coefficients. -/
theorem cgl_pair_lseries_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s z : ℂ}
    (hs : 1 < s.re + z.re) :
    LSeries (cglPairCoeff χ s) z = χ.LFunction (s + z) * χ⁻¹.LFunction ((starRingEnd ℂ) s + z) := by
  have h₁ : 1 < (s + z).re := by simpa only [Complex.add_re] using hs
  have h₂ : 1 < ((starRingEnd ℂ) s + z).re := by
    simpa only [Complex.add_re, Complex.conj_re] using hs
  have ha : LSeriesSummable (fun n ↦ χ (n : ZMod q) * (n : ℂ) ^ (-s)) z := by
    have he := funext (cgl_pair_term_shift χ s z)
    unfold LSeriesSummable
    rw [he]
    exact χ.LSeriesSummable_of_one_lt_re h₁
  have hb : LSeriesSummable (fun n ↦ χ⁻¹ (n : ZMod q) * (n : ℂ) ^ (-(starRingEnd ℂ) s)) z := by
    have he := funext (cgl_pair_term_shift χ⁻¹ ((starRingEnd ℂ) s) z)
    unfold LSeriesSummable
    rw [he]
    exact χ⁻¹.LSeriesSummable_of_one_lt_re h₂
  rw [cglPairCoeff, LSeries_convolution' ha hb, χ.LFunction_eq_LSeries h₁,
    χ⁻¹.LFunction_eq_LSeries h₂]
  simp only [LSeries, cgl_pair_term_shift]

/-- A right-half-plane gamma factor is nonzero for either character parity. -/
private theorem cgl_gamma_ne_zero {q : ℕ} (ψ : DirichletCharacter ℂ q) {w : ℂ} (hw : 0 < w.re) :
    ψ.gammaFactor w ≠ 0 := by
  rcases ψ.even_or_odd with h | h
  · rw [h.gammaFactor_def]
    exact Complex.Gammaℝ_ne_zero_of_re_pos hw
  · rw [h.gammaFactor_def]
    exact
      Complex.Gammaℝ_ne_zero_of_re_pos
        (by
          rw [Complex.add_re, Complex.one_re]
          linarith only [hw])

/-- The ordinary L-function recovers the completed value by multiplication
with its gamma factor on the open right half-plane. -/
private theorem cgl_completed_eq_mul {q : ℕ} [NeZero q] (hq : 1 < q) (ψ : DirichletCharacter ℂ q)
    {w : ℂ} (hw : 0 < w.re) : ψ.completedLFunction w = ψ.LFunction w * ψ.gammaFactor w := by
  rw [ψ.LFunction_eq_completed_div_gammaFactor w (Or.inr hq.ne'),
    div_mul_cancel₀ _ (cgl_gamma_ne_zero ψ hw)]

/-- On the right line the completed pair is its ordinary Dirichlet series
times the conductor and archimedean factors. -/
theorem cgl_completed_pair_lseries {q : ℕ} [NeZero q] (hq : 1 < q) (χ : DirichletCharacter ℂ q)
    {s z : ℂ} (hs : 1 < s.re + z.re) :
    cglCompletedPair χ s z =
      ((q : ℂ) ^ z * χ.gammaFactor (s + z) * χ⁻¹.gammaFactor ((starRingEnd ℂ) s + z)) *
        LSeries (cglPairCoeff χ s) z := by
  have h₁ : 0 < (s + z).re := zero_lt_one.trans (by simpa only [Complex.add_re] using hs)
  have h₂ : 0 < ((starRingEnd ℂ) s + z).re :=
    zero_lt_one.trans (by simpa only [Complex.add_re, Complex.conj_re] using hs)
  rw [cglCompletedPair, cgl_pair_lseries_eq χ hs, cgl_completed_eq_mul hq χ h₁,
    cgl_completed_eq_mul hq χ⁻¹ h₂]
  ring

private theorem cgl_gammaR_bounded {c : ℝ} :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ w : ℂ, 1 / 2 ≤ w.re → w.re ≤ 3 / 2 + c → ‖Complex.Gammaℝ w‖ ≤ B := by
  have hc : ContinuousOn Real.Gamma (Set.Icc (1 / 4 : ℝ) ((3 / 2 + c) / 2)) := by
    intro x hx
    exact
      (Real.differentiableAt_Gamma (s := x)
          (fun n hn ↦ by
            linarith only [hn, hx.1, Nat.cast_nonneg (α := ℝ) n])).continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨|B|, abs_nonneg _, ?_⟩
  intro w hw hw'
  have hre : (w / 2).re = w.re / 2 := Complex.div_ofNat_re w 2
  have hGamma :=
    Analysis.norm_Gamma_le_realGamma (s := w / 2)
      (by
        rw [hre]; linarith only [hw])
  have hG := hB (w.re / 2) ⟨by linarith only [hw], by linarith only [hw']⟩
  have hp : ‖(Real.pi : ℂ) ^ (-w / 2)‖ ≤ 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos, neg_div, Complex.neg_re, hre]
    exact
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [Real.pi_gt_three])
        (by linarith only [hw])
  rw [Complex.Gammaℝ_def, norm_mul]
  have hGa : |Real.Gamma (w.re / 2)| ≤ B := by simpa only [Real.norm_eq_abs] using hG
  exact
    (mul_le_of_le_one_left (norm_nonneg _) hp).trans
      (hGamma.trans
        (by
          rw [hre]; exact (le_abs_self _).trans (hGa.trans (le_abs_self _))))

private theorem cgl_completed_linear_strip {q : ℕ} [NeZero q] (hq : 1 < q) {c : ℝ} (hc : 0 ≤ c) :
    ∃ B : ℝ,
      0 ≤ B ∧
        ∀ (χ : DirichletCharacter ℂ q),
          χ.IsPrimitive →
            χ ≠ 1 → ∀ w : ℂ, |w.re - 1 / 2| ≤ c → ‖χ.completedLFunction w‖ ≤ B * (1 + ‖w‖) := by
  obtain ⟨G, hG, hGamma⟩ := cgl_gammaR_bounded (c := c)
  let B := 2 * (q : ℝ) * G
  have hB : 0 ≤ B := by exact mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) hG
  have hright (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (w : ℂ) (hw : 1 / 2 ≤ w.re)
    (hw' : w.re ≤ 1 / 2 + c) : ‖χ.completedLFunction w‖ ≤ B * ‖w‖ := by
    have hΓ : ‖χ.gammaFactor w‖ ≤ G := by
      rcases χ.even_or_odd with hh | hh
      · rw [hh.gammaFactor_def]
        exact hGamma w hw (by linarith only [hw'])
      · rw [hh.gammaFactor_def]
        exact
          hGamma (w + 1)
            (by
              rw [Complex.add_re, Complex.one_re]; linarith only [hw])
            (by
              rw [Complex.add_re, Complex.one_re]; linarith only [hw'])
    have hne : χ.gammaFactor w ≠ 0 := by
      rcases χ.even_or_odd with hh | hh
      · rw [hh.gammaFactor_def]
        exact Complex.Gammaℝ_ne_zero_of_re_pos (by linarith only [hw])
      · rw [hh.gammaFactor_def]
        exact
          Complex.Gammaℝ_ne_zero_of_re_pos
            (by
              rw [Complex.add_re, Complex.one_re]; linarith only [hw])
    have he := χ.LFunction_eq_completed_div_gammaFactor w (Or.inr hq.ne')
    have he' : χ.completedLFunction w = χ.LFunction w * χ.gammaFactor w := by
      rw [he, div_mul_cancel₀ _ hne]
    rw [he', norm_mul]
    exact
      (mul_le_mul (DirichletL.norm_lFunction_le_two_mul hq hχ hw) hΓ (norm_nonneg _)
            (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) (norm_nonneg _))).trans_eq
        (by
          dsimp only [B]; ring)
  have hq₁ : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr (Nat.zero_lt_one.trans hq)
  have hq₀ : 0 < (q : ℝ) := zero_lt_one.trans_le hq₁
  refine ⟨(q : ℝ) ^ c * B, mul_nonneg (Real.rpow_nonneg hq₀.le _) hB, ?_⟩
  intro χ hp hχ w hw
  obtain ⟨hl, hu⟩ := abs_le.mp hw
  by_cases h : 1 / 2 ≤ w.re
  · refine (hright χ hχ w h (by linarith only [hu])).trans ?_
    exact
      mul_le_mul (le_mul_of_one_le_left hB (Real.one_le_rpow hq₁ hc))
        (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)
        (mul_nonneg (Real.rpow_nonneg hq₀.le _) hB)
  have h' : 1 / 2 ≤ (1 - w).re := by
    rw [Complex.sub_re, Complex.one_re]
    linarith only [lt_of_not_ge h]
  have h'' : (1 - w).re ≤ 1 / 2 + c := by
    rw [Complex.sub_re, Complex.one_re]
    linarith only [hl]
  have he := hp.completedLFunction_one_sub (1 - w)
  rw [show (1 : ℂ) - (1 - w) = w by ring, show (1 : ℂ) - w - 1 / 2 = 1 / 2 - w by ring] at he
  have hnorm : ‖(q : ℂ) ^ (1 / 2 - w)‖ ≤ (q : ℝ) ^ c := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hq₀]
    apply Real.rpow_le_rpow_of_exponent_le hq₁
    rw [Complex.sub_re, Complex.div_ofNat_re, Complex.one_re]
    linarith only [hl]
  rw [he, norm_mul, norm_mul, DirichletCharacter.norm_rootNumber hp, mul_one]
  refine
    (mul_le_mul hnorm (hright χ⁻¹ (fun hne ↦ hχ (inv_eq_one.mp hne)) _ h' h'') (norm_nonneg _)
          (Real.rpow_nonneg hq₀.le _)).trans
      ?_
  have hn : ‖1 - w‖ ≤ 1 + ‖w‖ := by simpa only [norm_one] using (norm_sub_le (1 : ℂ) w)
  rw [mul_assoc ((q : ℝ) ^ c) B]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn hB) (Real.rpow_nonneg hq₀.le _)

/-- The quadratic denominator of the Gaussian bound is positive at every
real height since a square is nonnegative. This also covers the contour at height zero. -/
private theorem cgl_gaussian_denom_pos (t : ℝ) : 0 < 1 + t ^ 2 := by
  exact add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)

private theorem cgl_gaussian_poly_bound (t : ℝ) :
    Real.exp (-(t ^ 2)) * (1 + |t|) ^ 2 ≤ 4 / (1 + t ^ 2) := by
  have hs : (1 + |t|) ^ 2 ≤ 2 * (1 + t ^ 2) := by
    have h := sq_nonneg (1 - |t|)
    rw [show (1 - |t|) ^ 2 = 1 - 2 * |t| + |t| ^ 2 by ring, sq_abs] at h
    rw [show (1 + |t|) ^ 2 = 1 + 2 * |t| + |t| ^ 2 by ring, sq_abs]
    linarith only [h]
  have hh := Real.quadratic_le_exp_of_nonneg (sq_nonneg t)
  have hh' : (1 + t ^ 2) ^ 2 ≤ 2 * Real.exp (t ^ 2) := by nlinarith only [hh]
  rw [Real.exp_neg]
  apply (le_div_iff₀ (cgl_gaussian_denom_pos t)).mpr
  rw [mul_assoc, inv_mul_eq_div]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  have hm := mul_le_mul_of_nonneg_right hs (cgl_gaussian_denom_pos t).le
  nlinarith only [hm, hh']

/-- A numerator with inverse-square decay across a strip gives integrable
vertical sides and vanishing horizontal edges. Apply the residue formula
without imposing any symmetry on the numerator. -/
private theorem cgl_residue_of_strip_decay {F : ℂ → ℂ} (hF : Differentiable ℂ F) {c A : ℝ}
    (hc : 0 < c) (hA : 0 ≤ A)
    (hbound : ∀ x t : ℝ, |x| ≤ c → ‖F ((x : ℂ) + t * Complex.I)‖ ≤ A / (1 + t ^ 2)) :
    let K (z : ℂ) := F z / z
    MeasureTheory.Integrable (fun t : ℝ ↦ K ((c : ℂ) + t * Complex.I)) ∧
      MeasureTheory.Integrable (fun t : ℝ ↦ K (((-c : ℝ) : ℂ) + t * Complex.I)) ∧
      (∫ t : ℝ, K ((c : ℂ) + t * Complex.I)) - (∫ t : ℝ, K (((-c : ℝ) : ℂ) + t * Complex.I)) =
        2 * (Real.pi : ℂ) * F 0 := by
  intro K
  have hline_int (d : ℝ) (hd : |d| = c) :
    MeasureTheory.Integrable (fun t : ℝ ↦ K ((d : ℂ) + t * Complex.I)) := by
    have hre (t : ℝ) : ((d : ℂ) + t * Complex.I).re = d := by
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
    have hn (t : ℝ) : c ≤ ‖(d : ℂ) + t * Complex.I‖ := by
      have h := Complex.abs_re_le_norm ((d : ℂ) + t * Complex.I)
      rwa [hre, hd] at h
    have hcont : Continuous (fun t : ℝ ↦ K ((d : ℂ) + t * Complex.I)) := by
      have hline : Continuous (fun t : ℝ ↦ (d : ℂ) + t * Complex.I) := by fun_prop
      exact (hF.continuous.comp hline).div hline (fun t ↦ norm_pos_iff.mp (hc.trans_le (hn t)))
    refine
      (integrable_inv_one_add_sq.const_mul (A / c)).mono' hcont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun t ↦ ?_)
    change ‖F ((d : ℂ) + t * Complex.I) / ((d : ℂ) + t * Complex.I)‖ ≤ _
    rw [norm_div]
    refine
      ((div_le_div_of_nonneg_right (hbound d t hd.le) (hc.le.trans (hn t))).trans
            (div_le_div_of_nonneg_left (div_nonneg hA (cgl_gaussian_denom_pos t).le) hc
              (hn t))).trans_eq
        ?_
    ring
  have hhor (e : ℝ) (he : e = 1 ∨ e = -1) :
    Filter.Tendsto
      (fun n : ℕ ↦ ∫ x in (-c)..c, K ((x : ℂ) + ((e * (n + 1 : ℝ) : ℝ) : ℂ) * Complex.I))
      Filter.atTop (nhds 0) := by
    apply squeeze_zero_norm (a := fun n : ℕ ↦ A / ((n : ℝ) + 1) * |c - (-c)|)
    · intro n
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro x hx
      have hxa : |x| ≤ c := by
        rcases Set.mem_uIoc.mp hx with h | h
        · exact abs_le.mpr ⟨h.1.le, h.2⟩
        · exfalso
          linarith only [hc, h.1, h.2]
      let t := e * (n + 1 : ℝ)
      let z : ℂ := (x : ℂ) + t * Complex.I
      have him : z.im = t := by
        simp only [z, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
      have ha : |t| = (n : ℝ) + 1 := by
        dsimp only [t]
        rcases he with h | h
        · rw [h, one_mul, abs_of_nonneg ((Nat.cast_add_one_pos n).le)]
        · rw [h, neg_one_mul, abs_neg, abs_of_nonneg ((Nat.cast_add_one_pos n).le)]
      have hnorm := Complex.abs_im_le_norm z
      rw [him, ha] at hnorm
      have h₁ : (1 : ℝ) ≤ ‖z‖ := (le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) n)).trans hnorm
      have h₂ : (n : ℝ) + 1 ≤ 1 + t ^ 2 := by
        rw [← sq_abs t, ha]
        nlinarith only [Nat.cast_nonneg (α := ℝ) n, sq_nonneg (n : ℝ)]
      change ‖F z / z‖ ≤ _
      rw [norm_div]
      exact
        ((div_le_self (norm_nonneg _) h₁).trans (hbound x t hxa)).trans
          (div_le_div_of_nonneg_left hA (Nat.cast_add_one_pos n) h₂)
    · have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul A
      simp only [div_eq_mul_inv, one_mul, mul_zero] at h
      simpa only [div_eq_mul_inv, zero_mul] using h.mul_const |c - (-c)|
  have hr := hline_int c (abs_of_nonneg hc.le)
  have hl := hline_int (-c) (by rw [abs_neg, abs_of_nonneg hc.le])
  exact
    ⟨hr, hl,
      cgl_residue_integral hF hc
        (by
          simpa only [K, neg_one_mul, one_mul, Complex.ofReal_neg, Complex.ofReal_add,
            Complex.ofReal_natCast, Complex.ofReal_one, Nat.cast_add, Nat.cast_one, neg_mul,
            sub_eq_add_neg] using hhor (-1) (Or.inr rfl))
        (by
          simpa only [K, one_mul, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one,
            Nat.cast_add, Nat.cast_one] using hhor 1 (Or.inl rfl))
        hr hl⟩

/-- The balanced completed product times a Gaussian has an absolutely
convergent right-line residue formula. Polynomial growth on bounded strips
and the Gaussian remove the horizontal edges. -/
theorem cgl_completed_pair_gaussian_integral {q : ℕ} [NeZero q] (hq : 1 < q)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (hp : χ.IsPrimitive) {s : ℂ} (hs : s.re = 1 / 2)
    {c : ℝ} (hc : 0 < c) :
    let K (z : ℂ) := Complex.exp (z ^ 2) * cglCompletedPair χ s z / z
    MeasureTheory.Integrable (fun t : ℝ ↦ K ((c : ℂ) + t * Complex.I)) ∧
      (∫ t : ℝ, K ((c : ℂ) + t * Complex.I)) =
        (Real.pi : ℂ) * (‖χ.completedLFunction s‖ ^ 2 : ℝ) := by
  intro K
  let F (z : ℂ) := Complex.exp (z ^ 2) * cglCompletedPair χ s z
  have hF : Differentiable ℂ F :=
    (Complex.differentiable_exp.comp (differentiable_id.pow 2)).mul
      (cgl_completed_pair_differentiable χ hχ s)
  have hF_even : Function.Even F := fun z ↦ by
    simp only [F, neg_sq, cgl_completed_pair_even χ hp hs z]
  obtain ⟨B, hB, hstrip⟩ := cgl_completed_linear_strip hq hc.le
  let D := (q : ℝ) ^ c * (B * (1 + ‖s‖ + c)) ^ 2
  let A := 4 * Real.exp (c ^ 2) * D
  have hD : 0 ≤ D := by exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (sq_nonneg _)
  have hA : 0 ≤ A := by exact mul_nonneg (mul_nonneg zero_le_four (Real.exp_pos _).le) hD
  have hbound (x t : ℝ) (hx : |x| ≤ c) : ‖F ((x : ℂ) + t * Complex.I)‖ ≤ A / (1 + t ^ 2) := by
    let z : ℂ := (x : ℂ) + t * Complex.I
    have hre : z.re = x := by
      simp only [z, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
    have him : z.im = t := by
      simp only [z, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
    have hn := Complex.norm_le_abs_re_add_abs_im z
    rw [hre, him] at hn
    have hnorm : ‖z‖ ≤ c + |t| := hn.trans (add_le_add hx le_rfl)
    have hb₁ :=
      hstrip χ hp hχ (s + z)
        (by
          rw [Complex.add_re, hs, hre, add_sub_cancel_left]
          exact hx)
    have hb₂ :=
      hstrip χ⁻¹ hp.inv (fun h ↦ hχ (inv_eq_one.mp h)) ((starRingEnd ℂ) s + z)
        (by
          rw [Complex.add_re, Complex.conj_re, hs, hre, add_sub_cancel_left]; exact hx)
    have h₁ : ‖χ.completedLFunction (s + z)‖ ≤ B * (1 + ‖s‖ + c) * (1 + |t|) := by
      have hl := (norm_add_le s z).trans (add_le_add le_rfl hnorm)
      have hnorm' : 1 + ‖s + z‖ ≤ (1 + ‖s‖ + c) * (1 + |t|) := by
        nlinarith only [hl, abs_nonneg t, mul_nonneg (norm_nonneg s) (abs_nonneg t),
          mul_nonneg hc.le (abs_nonneg t)]
      exact hb₁.trans ((mul_le_mul_of_nonneg_left hnorm' hB).trans_eq (by ring))
    have h₂ : ‖χ⁻¹.completedLFunction ((starRingEnd ℂ) s + z)‖ ≤ B * (1 + ‖s‖ + c) * (1 + |t|) := by
      have hl := (norm_add_le ((starRingEnd ℂ) s) z).trans (add_le_add le_rfl hnorm)
      rw [Complex.norm_conj] at hl
      have hnorm' : 1 + ‖(starRingEnd ℂ) s + z‖ ≤ (1 + ‖s‖ + c) * (1 + |t|) := by
        nlinarith only [hl, abs_nonneg t, mul_nonneg (norm_nonneg s) (abs_nonneg t),
          mul_nonneg hc.le (abs_nonneg t)]
      exact hb₂.trans ((mul_le_mul_of_nonneg_left hnorm' hB).trans_eq (by ring))
    have hqpow : ‖(q : ℂ) ^ z‖ ≤ (q : ℝ) ^ c := by
      rw [Complex.norm_natCast_cpow_of_pos (Nat.zero_lt_one.trans hq), hre]
      exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hq.le) (abs_le.mp hx).2
    have hf : ‖cglCompletedPair χ s z‖ ≤ D * (1 + |t|) ^ 2 := by
      rw [cglCompletedPair, norm_mul, norm_mul]
      exact
        (mul_le_mul hqpow (mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁))
              (mul_nonneg (norm_nonneg _) (norm_nonneg _))
              (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans_eq
          (by
            dsimp only [D]; ring)
    have hE : ‖Complex.exp (z ^ 2)‖ ≤ Real.exp (c ^ 2) * Real.exp (-(t ^ 2)) := by
      rw [Complex.norm_exp, ← Real.exp_add, pow_two, Complex.mul_re, hre, him]
      apply Real.exp_le_exp.mpr
      have hh := pow_le_pow_left₀ (abs_nonneg x) hx 2
      rw [sq_abs] at hh
      nlinarith only [hh]
    change ‖F z‖ ≤ _
    dsimp only [F]
    rw [norm_mul]
    have h := mul_le_mul hE hf (norm_nonneg _) ((norm_nonneg _).trans hE)
    have hg :=
      mul_le_mul_of_nonneg_left (cgl_gaussian_poly_bound t)
        (mul_nonneg (Real.exp_pos (c ^ 2)).le hD)
    exact
      h.trans
        ((le_of_eq (by ring)).trans
          (hg.trans_eq
            (by
              dsimp only [A]; ring)))
  obtain ⟨hright, _, h⟩ := cgl_residue_of_strip_decay hF hc hA hbound
  change MeasureTheory.Integrable (fun t : ℝ ↦ K ((c : ℂ) + t * Complex.I)) at hright
  let R (t : ℝ) := K ((c : ℂ) + t * Complex.I)
  let L (t : ℝ) := K (((-c : ℝ) : ℂ) + t * Complex.I)
  have hLR (t : ℝ) : L t = -R (-t) := by
    change F (((-c : ℝ) : ℂ) + t * Complex.I) / (((-c : ℝ) : ℂ) + t * Complex.I) = _
    change _ = -(F ((c : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) / ((c : ℂ) + ((-t : ℝ) : ℂ) * Complex.I))
    rw [show ((-c : ℝ) : ℂ) + t * Complex.I = -((c : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) by
        simp only [Complex.ofReal_neg]; ring,
      hF_even, div_neg]
  have hl : (∫ t : ℝ, L t) = -(∫ t : ℝ, R t) := by
    simp_rw [hLR]
    rw [MeasureTheory.integral_neg, MeasureTheory.integral_neg_eq_self R MeasureTheory.volume]
  change (∫ t, R t) - (∫ t, L t) = _ at h
  rw [hl] at h
  refine ⟨hright, ?_⟩
  have h0 : F 0 = (‖χ.completedLFunction s‖ ^ 2 : ℝ) := by
    simp only [F, zero_pow (by decide : (2 : ℕ) ≠ 0), Complex.exp_zero, one_mul,
      cgl_completed_pair_zero]
  rw [h0] at h
  change (∫ t, R t) = _
  linear_combination h / 2

/-- The normalized Gaussian weight includes the conductor and the two
shifted gamma factors divided by the squared central gamma norm. -/
noncomputable def cglPairWeight {q : ℕ} (χ : DirichletCharacter ℂ q) (s z : ℂ) : ℂ :=
  Complex.exp (z ^ 2) * (q : ℂ) ^ z * χ.gammaFactor (s + z) *
      χ⁻¹.gammaFactor ((starRingEnd ℂ) s + z) /
    (z * (‖χ.gammaFactor s‖ ^ 2 : ℝ))

/-- For an even character the normalized Gaussian weight uses the unshifted
real gamma factors and is common to all even characters of the same modulus. -/
theorem cgl_pair_weight_even {q : ℕ} {χ : DirichletCharacter ℂ q} (hχ : χ.Even) (s z : ℂ) :
    cglPairWeight χ s z =
      Complex.exp (z ^ 2) * (q : ℂ) ^ z * Complex.Gammaℝ (s + z) *
          Complex.Gammaℝ ((starRingEnd ℂ) s + z) /
        (z * (‖Complex.Gammaℝ s‖ ^ 2 : ℝ)) := by
  have hi : χ⁻¹.Even := by
    change χ⁻¹ (-1) = 1
    rw [MulChar.inv_apply_eq_inv', show χ (-1) = 1 from hχ, inv_one]
  simp only [cglPairWeight, hχ.gammaFactor_def, hi.gammaFactor_def]

/-- For an odd character the normalized Gaussian weight shifts both real
gamma arguments by one and is common to the odd characters of the modulus. -/
theorem cgl_pair_weight_odd {q : ℕ} {χ : DirichletCharacter ℂ q} (hχ : χ.Odd) (s z : ℂ) :
    cglPairWeight χ s z =
      Complex.exp (z ^ 2) * (q : ℂ) ^ z * Complex.Gammaℝ (s + z + 1) *
          Complex.Gammaℝ ((starRingEnd ℂ) s + z + 1) /
        (z * (‖Complex.Gammaℝ (s + 1)‖ ^ 2 : ℝ)) := by
  have hi : χ⁻¹.Odd := by
    change χ⁻¹ (-1) = -1
    rw [MulChar.inv_apply_eq_inv', show χ (-1) = -1 from hχ, inv_neg_one]
  simp only [cglPairWeight, hχ.gammaFactor_def, hi.gammaFactor_def]

/-- The shifted gamma factor of either parity grows by a power of exponent
half the horizontal shift, with an exponential allowance for the ordinate shift. -/
theorem cgl_norm_gamma_shift_le {q : ℕ} (χ : DirichletCharacter ℂ q) {s z : ℂ} (hs : s.re = 1 / 2)
    (hz : 0 ≤ z.re) :
    let B := Gamma.digammaLogErrorBound + (1 / 4 : ℝ)⁻¹
    ‖χ.gammaFactor (s + z)‖ ≤
      ‖χ.gammaFactor s‖ * (‖s‖ + ‖z‖ + 2) ^ (z.re / 2) *
        Real.exp (B * (z.re / 2) + (Real.pi + B) * (|z.im| / 2)) := by
  intro B
  have hδ : (0 : ℝ) < 1 / 4 := by norm_num only
  have hpow (w : ℂ) (hw : ‖w‖ ≤ ‖s‖ + 1) :
    (‖w‖ + ‖z‖ + 1) ^ (z.re / 2) ≤ (‖s‖ + ‖z‖ + 2) ^ (z.re / 2) :=
    Real.rpow_le_rpow (add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one)
      (by linarith only [hw]) (div_nonneg hz zero_le_two)
  have hG (w : ℂ) (hw : 2 * (1 / 4 : ℝ) ≤ w.re) (hn : ‖w‖ ≤ ‖s‖ + 1) :
    ‖Complex.Gammaℝ (w + z)‖ ≤
      ‖Complex.Gammaℝ w‖ * (‖s‖ + ‖z‖ + 2) ^ (z.re / 2) *
        Real.exp (B * (z.re / 2) + (Real.pi + B) * (|z.im| / 2)) :=
    (Gamma.norm_GammaR_shift_le hδ hw hz).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpow w hn) (norm_nonneg _))
        (Real.exp_pos _).le)
  rcases χ.even_or_odd with h | h
  · simp only [h.gammaFactor_def]
    exact hG s (by linarith only [hs]) (le_add_of_nonneg_right zero_le_one)
  · simp only [h.gammaFactor_def, add_right_comm s z 1]
    apply hG (s + 1)
    · rw [Complex.add_re, Complex.one_re]
      linarith only [hs]
    · exact (norm_add_le s (1 : ℂ)).trans_eq (by rw [norm_one])

/-- Conjugating the argument and inverting the character conjugates its
gamma value. Inversion preserves the value at minus one in both parities. -/
private theorem cgl_gamma_inv_conj {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) :
    χ⁻¹.gammaFactor ((starRingEnd ℂ) s) = (starRingEnd ℂ) (χ.gammaFactor s) := by
  rcases χ.even_or_odd with h | h
  · have hi : χ⁻¹.Even := by
      change χ⁻¹ (-1) = 1
      rw [MulChar.inv_apply_eq_inv', show χ (-1) = 1 from h, inv_one]
    simp only [h.gammaFactor_def, hi.gammaFactor_def, Complex.Gammaℝ_conj]
  · have hi : χ⁻¹.Odd := by
      change χ⁻¹ (-1) = -1
      rw [MulChar.inv_apply_eq_inv', show χ (-1) = -1 from h, inv_neg_one]
    rw [h.gammaFactor_def, hi.gammaFactor_def, ← map_one (starRingEnd ℂ), ← map_add,
      Complex.Gammaℝ_conj]
    simp only [map_one]

/-- For a complex argument and a nonnegative shift size, the scale in the gamma
estimate is positive. The constant two gives a strict lower bound even at zero. -/
private theorem cgl_contour_scale_pos (s : ℂ) {x : ℝ} (hx : 0 ≤ x) : 0 < ‖s‖ + x + 2 := by
  exact add_pos_of_nonneg_of_pos (add_nonneg (norm_nonneg _) hx) zero_lt_two

/-- For positive scale M, squaring the gamma majorant doubles both exponents.
Use the addition laws for real powers and exponentials to give the same bound
for the conjugate pair and the square. -/
private theorem cgl_gamma_majorant_sq (G B : ℝ) (z : ℂ) {M : ℝ} (hM : 0 < M) :
    (G * M ^ (z.re / 2) * Real.exp (B * (z.re / 2) + (Real.pi + B) * (|z.im| / 2))) ^ 2 =
      G ^ 2 * (M ^ z.re * Real.exp (B * z.re + (Real.pi + B) * |z.im|)) := by
  rw [mul_pow, mul_pow, pow_two (M ^ (z.re / 2)), ← Real.rpow_add hM, pow_two (Real.exp _), ←
    Real.exp_add, mul_assoc]
  congr 3 <;> ring

/-- The normalized contour weight has a uniform power bound in the
modulus and argument size. The Gaussian retains quadratic decay in the
imaginary shift after the archimedean factors are estimated. -/
theorem cgl_norm_pair_weight_le {q : ℕ} (hq : 0 < q) (χ : DirichletCharacter ℂ q) {s z : ℂ}
    (hs : s.re = 1 / 2) (hz : 0 ≤ z.re) :
    let B := Gamma.digammaLogErrorBound + (1 / 4 : ℝ)⁻¹
    ‖cglPairWeight χ s z‖ ≤
      ((q : ℝ) * (‖s‖ + ‖z‖ + 2)) ^ z.re *
          Real.exp (z.re ^ 2 - z.im ^ 2 + B * z.re + (Real.pi + B) * |z.im|) /
        ‖z‖ := by
  intro B
  let M := ‖s‖ + ‖z‖ + 2
  let E := B * (z.re / 2) + (Real.pi + B) * (|z.im| / 2)
  let G := ‖χ.gammaFactor s‖
  have hG : 0 < G := norm_pos_iff.mpr (cgl_gamma_ne_zero χ (by linarith only [hs]))
  have h₁ : ‖χ.gammaFactor (s + z)‖ ≤ G * M ^ (z.re / 2) * Real.exp E :=
    cgl_norm_gamma_shift_le χ hs hz
  have h₂ : ‖χ⁻¹.gammaFactor ((starRingEnd ℂ) s + z)‖ ≤ G * M ^ (z.re / 2) * Real.exp E := by
    have h :=
      cgl_norm_gamma_shift_le χ⁻¹ (s := (starRingEnd ℂ) s)
        (by simpa only [Complex.conj_re] using hs) hz
    simpa only [G, M, E, B, cgl_gamma_inv_conj, Complex.norm_conj] using h
  have hM : 0 < M := cgl_contour_scale_pos s (norm_nonneg z)
  have hp := cgl_gamma_majorant_sq G B z hM
  have hprod :=
    (mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁)).trans_eq
      ((pow_two _).symm.trans hp)
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  rw [cglPairWeight, norm_div, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Complex.norm_exp, ← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos hq', pow_two z, Complex.mul_re, ← pow_two, ← pow_two]
  simp only [mul_assoc]
  refine
    (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod (Real.rpow_nonneg hq'.le _))
            (Real.exp_pos _).le)
          (mul_nonneg (norm_nonneg _) (sq_nonneg _))).trans_eq
      ?_
  have hcancel (a : ℝ) : a * G ^ 2 / (‖z‖ * G ^ 2) = a / ‖z‖ :=
    mul_div_mul_right _ _ (pow_ne_zero _ hG.ne')
  rw [← hcancel]
  congr 1
  change
    _ =
      ((q : ℝ) * M) ^ z.re * Real.exp (z.re ^ 2 - z.im ^ 2 + B * z.re + (Real.pi + B) * |z.im|) *
        G ^ 2
  have hexp :
    Real.exp (z.re ^ 2 - z.im ^ 2 + B * z.re + (Real.pi + B) * |z.im|) =
      Real.exp (z.re ^ 2 - z.im ^ 2) * Real.exp (B * z.re + (Real.pi + B) * |z.im|) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [Real.mul_rpow hq'.le hM.le, hexp]
  ring

/-- For a primitive nonprincipal character on the critical line, the
ordinary squared L-value is the Gaussian-weighted Dirichlet-series integral
divided by π. The line lies in the region of absolute convergence. -/
theorem cgl_pair_weight_integral {q : ℕ} [NeZero q] (hq : 1 < q) (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hp : χ.IsPrimitive) {s : ℂ} (hs : s.re = 1 / 2) {c : ℝ} (hc : 1 / 2 < c) :
    let K (z : ℂ) := cglPairWeight χ s z * LSeries (cglPairCoeff χ s) z
    MeasureTheory.Integrable (fun t : ℝ ↦ K ((c : ℂ) + t * Complex.I)) ∧
      (∫ t : ℝ, K ((c : ℂ) + t * Complex.I)) = (Real.pi : ℂ) * (‖χ.LFunction s‖ ^ 2 : ℝ) := by
  intro K
  let z (t : ℝ) : ℂ := (c : ℂ) + t * Complex.I
  let F (t : ℝ) := Complex.exp ((z t) ^ 2) * cglCompletedPair χ s (z t) / z t
  let G : ℂ := (‖χ.gammaFactor s‖ ^ 2 : ℝ)
  have hs₀ : 0 < s.re := by linarith only [hs]
  have hG : G ≠ 0 := by
    exact
      Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (norm_ne_zero_iff.mpr (cgl_gamma_ne_zero χ hs₀)))
  obtain ⟨hi, he⟩ :=
    cgl_completed_pair_gaussian_integral hq χ hχ hp hs (show 0 < c by linarith only [hc])
  change MeasureTheory.Integrable F at hi
  change (∫ t : ℝ, F t) = (Real.pi : ℂ) * (‖χ.completedLFunction s‖ ^ 2 : ℝ) at he
  have hK (t : ℝ) : K (z t) = F t / G := by
    have hz : (z t).re = c := by
      simp only [z, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
    have ht : 1 < s.re + (z t).re := by linarith only [hc, hs, hz]
    dsimp only [K, F, cglPairWeight, G]
    rw [cgl_completed_pair_lseries hq χ ht]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  change MeasureTheory.Integrable (fun t ↦ K (z t)) ∧ (∫ t : ℝ, K (z t)) = _
  rw [funext hK]
  refine ⟨hi.div_const G, ?_⟩
  rw [MeasureTheory.integral_div, he, cgl_completed_eq_mul hq χ hs₀, norm_mul, mul_pow,
    Complex.ofReal_mul, ← mul_assoc, mul_div_cancel_right₀ _ hG]

/-- The square-series coefficient at n is the number of ordered natural
factor pairs of n times the value of the character at n. -/
noncomputable def cglSquareCoeff {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  (n.divisorsAntidiagonal.card : ℂ) * χ (n : ZMod q)

/-- In the Dirichlet convolution underlying the square, multiplicativity
places both character factors at the product index. -/
theorem cgl_square_convolution {q : ℕ} (χ : DirichletCharacter ℂ q) :
    LSeries.convolution (fun n : ℕ ↦ χ (n : ZMod q)) (fun n : ℕ ↦ χ (n : ZMod q)) =
      cglSquareCoeff χ := by
  funext n
  rw [LSeries.convolution_def, cglSquareCoeff]
  trans ∑ _p ∈ n.divisorsAntidiagonal, χ (n : ZMod q)
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [← map_mul, ← Nat.cast_mul, (Nat.mem_divisorsAntidiagonal.mp hp).1]
  · rw [Finset.sum_const, nsmul_eq_mul]

/-- In the half-plane of absolute convergence the square of the ordinary
L-function is the series with a single character at the product index. -/
theorem cgl_lseries_square {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    LSeries (cglSquareCoeff χ) s = χ.LFunction s ^ 2 := by
  rw [← cgl_square_convolution,
    LSeries_convolution' (χ.LSeriesSummable_of_one_lt_re hs) (χ.LSeriesSummable_of_one_lt_re hs),
    χ.LFunction_eq_LSeries hs, pow_two]

/-- Multiplying the completed square by the conductor to the shift balances
the functional equation on opposite vertical lines. -/
noncomputable def cglCompletedSquare {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s z : ℂ) :
    ℂ :=
  (q : ℂ) ^ z * χ.completedLFunction (s + z) ^ 2

/-- The left-line balanced square equals the reflected dual square times
the central conductor and root-number multiplier. -/
theorem cgl_completed_square_reflect {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (s z : ℂ) :
    cglCompletedSquare χ s (-z) =
      ((q : ℂ) ^ (1 - 2 * s) * χ.rootNumber ^ 2) * cglCompletedSquare χ⁻¹ (1 - s) z := by
  have he := hχ.completedLFunction_one_sub (1 - s + z)
  rw [show 1 - (1 - s + z) = s + -z by ring] at he
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  rw [cglCompletedSquare, cglCompletedSquare, he, mul_pow, mul_pow, pow_two ((q : ℂ) ^ _)]
  calc
    _ =
        ((q : ℂ) ^ (-z + ((1 - s + z - 1 / 2) + (1 - s + z - 1 / 2)))) *
          (χ.rootNumber ^ 2 * χ⁻¹.completedLFunction (1 - s + z) ^ 2) :=
      by
      rw [Complex.cpow_add _ _ hq, Complex.cpow_add _ _ hq]
      ring
    _ = _ := by
      rw [show -z + ((1 - s + z - 1 / 2) + (1 - s + z - 1 / 2)) = (1 - 2 * s) + z by ring,
        Complex.cpow_add _ _ hq]
      ring

/-- On a right line the balanced square is the divisor-coefficient series
multiplied by the conductor power and the square of the gamma factor. -/
theorem cgl_completed_square_lseries {q : ℕ} [NeZero q] (hq : 1 < q) (χ : DirichletCharacter ℂ q)
    {s z : ℂ} (hs : 1 < (s + z).re) :
    cglCompletedSquare χ s z =
      ((q : ℂ) ^ z * χ.gammaFactor (s + z) ^ 2) * LSeries (cglSquareCoeff χ) (s + z) := by
  rw [cglCompletedSquare, cgl_lseries_square χ hs, cgl_completed_eq_mul hq χ (zero_lt_one.trans hs),
    mul_pow]
  ring

/-- In a fixed strip around the critical line, the Gaussian damps the
balanced completed square to an inverse-square bound in the shift ordinate. -/
private theorem cgl_square_gaussian_decay {q : ℕ} [NeZero q] (hq : 1 < q)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (hp : χ.IsPrimitive) {s : ℂ} (hs : s.re = 1 / 2)
    {c : ℝ} (hc : 0 < c) :
    ∃ A : ℝ,
      0 ≤ A ∧
        ∀ x t : ℝ,
          |x| ≤ c →
            ‖Complex.exp (((x : ℂ) + t * Complex.I) ^ 2) *
                  cglCompletedSquare χ s ((x : ℂ) + t * Complex.I)‖ ≤
              A / (1 + t ^ 2) := by
  obtain ⟨B, hB, hstrip⟩ := cgl_completed_linear_strip hq hc.le
  let D := (q : ℝ) ^ c * (B * (1 + ‖s‖ + c)) ^ 2
  have hD : 0 ≤ D := mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (sq_nonneg _)
  refine ⟨4 * Real.exp (c ^ 2) * D, mul_nonneg (mul_nonneg zero_le_four (Real.exp_pos _).le) hD, ?_⟩
  intro x t hx
  let z : ℂ := (x : ℂ) + t * Complex.I
  have hre : z.re = x := by
    simp only [z, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  have him : z.im = t := by
    simp only [z, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
  have hn : ‖z‖ ≤ c + |t| := by
    have hn := Complex.norm_le_abs_re_add_abs_im z
    rw [hre, him] at hn
    exact hn.trans (add_le_add hx le_rfl)
  have hb :=
    hstrip χ hp hχ (s + z)
      (by
        rw [Complex.add_re, hs, hre, add_sub_cancel_left]
        exact hx)
  have hl := (norm_add_le s z).trans (add_le_add le_rfl hn)
  have h₁ : ‖χ.completedLFunction (s + z)‖ ≤ B * (1 + ‖s‖ + c) * (1 + |t|) := by
    have hh : 1 + ‖s + z‖ ≤ (1 + ‖s‖ + c) * (1 + |t|) := by
      nlinarith only [hl, abs_nonneg t, mul_nonneg (norm_nonneg s) (abs_nonneg t),
        mul_nonneg hc.le (abs_nonneg t)]
    exact hb.trans ((mul_le_mul_of_nonneg_left hh hB).trans_eq (by ring))
  have hqpow : ‖(q : ℂ) ^ z‖ ≤ (q : ℝ) ^ c := by
    rw [Complex.norm_natCast_cpow_of_pos (Nat.zero_lt_one.trans hq), hre]
    exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hq.le) (abs_le.mp hx).2
  have hf : ‖cglCompletedSquare χ s z‖ ≤ D * (1 + |t|) ^ 2 := by
    rw [cglCompletedSquare, norm_mul, norm_pow]
    exact
      (mul_le_mul hqpow (pow_le_pow_left₀ (norm_nonneg _) h₁ 2) (sq_nonneg _)
            (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans_eq
        (by
          dsimp only [D]; ring)
  have hE : ‖Complex.exp (z ^ 2)‖ ≤ Real.exp (c ^ 2) * Real.exp (-(t ^ 2)) := by
    rw [Complex.norm_exp, ← Real.exp_add, pow_two, Complex.mul_re, hre, him]
    apply Real.exp_le_exp.mpr
    have hh := pow_le_pow_left₀ (abs_nonneg x) hx 2
    rw [sq_abs] at hh
    nlinarith only [hh]
  change ‖Complex.exp (z ^ 2) * cglCompletedSquare χ s z‖ ≤ _
  rw [norm_mul]
  have h := mul_le_mul hE hf (norm_nonneg _) ((norm_nonneg _).trans hE)
  have hg :=
    mul_le_mul_of_nonneg_left (cgl_gaussian_poly_bound t) (mul_nonneg (Real.exp_pos (c ^ 2)).le hD)
  exact h.trans ((le_of_eq (by ring)).trans (hg.trans_eq (by ring)))

/-- The residue of the balanced completed square is the sum of the
right-line Gaussian integrals for the original and dual characters.
The dual term carries the squared root number and central conductor power. -/
theorem cgl_completed_square_gaussian {q : ℕ} [NeZero q] (hq : 1 < q) (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hp : χ.IsPrimitive) {s : ℂ} (hs : s.re = 1 / 2) {c : ℝ} (hc : 0 < c) :
    let K (ψ : DirichletCharacter ℂ q) (w z : ℂ) :=
      Complex.exp (z ^ 2) * cglCompletedSquare ψ w z / z
    MeasureTheory.Integrable (fun t : ℝ ↦ K χ s ((c : ℂ) + t * Complex.I)) ∧
      MeasureTheory.Integrable (fun t : ℝ ↦ K χ⁻¹ (1 - s) ((c : ℂ) + t * Complex.I)) ∧
      (∫ t : ℝ, K χ s ((c : ℂ) + t * Complex.I)) +
          ((q : ℂ) ^ (1 - 2 * s) * χ.rootNumber ^ 2) *
            (∫ t : ℝ, K χ⁻¹ (1 - s) ((c : ℂ) + t * Complex.I)) =
        2 * (Real.pi : ℂ) * χ.completedLFunction s ^ 2 := by
  intro K
  let F (ψ : DirichletCharacter ℂ q) (w z : ℂ) := Complex.exp (z ^ 2) * cglCompletedSquare ψ w z
  have hd (ψ : DirichletCharacter ℂ q) (hψ : ψ ≠ 1) (w : ℂ) : Differentiable ℂ (F ψ w) := by
    have hq₀ : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
    have he : Differentiable ℂ (fun z : ℂ ↦ w + z) := (differentiable_const _).add differentiable_id
    exact
      (Complex.differentiable_exp.comp (differentiable_id.pow 2)).mul
        ((differentiable_id.const_cpow (Or.inl hq₀)).mul
          (((DirichletCharacter.differentiable_completedLFunction hψ).comp he).pow 2))
  have hs' : (1 - s).re = 1 / 2 := by
    rw [Complex.sub_re, Complex.one_re, hs]
    norm_num only
  have hχ' : χ⁻¹ ≠ 1 := fun h ↦ hχ (inv_eq_one.mp h)
  obtain ⟨A, hA, hb⟩ := cgl_square_gaussian_decay hq χ hχ hp hs hc
  obtain ⟨A', hA', hb'⟩ := cgl_square_gaussian_decay hq χ⁻¹ hχ' hp.inv hs' hc
  obtain ⟨hi, _, he⟩ := cgl_residue_of_strip_decay (hd χ hχ s) hc hA hb
  obtain ⟨hi', _, _⟩ := cgl_residue_of_strip_decay (hd χ⁻¹ hχ' (1 - s)) hc hA' hb'
  let R (t : ℝ) := K χ s ((c : ℂ) + t * Complex.I)
  let L (t : ℝ) := K χ s (((-c : ℝ) : ℂ) + t * Complex.I)
  let D (t : ℝ) := K χ⁻¹ (1 - s) ((c : ℂ) + t * Complex.I)
  let C := (q : ℂ) ^ (1 - 2 * s) * χ.rootNumber ^ 2
  have hLD (t : ℝ) : L t = -(C * D (-t)) := by
    dsimp only [L, D, K, C]
    rw [show ((-c : ℝ) : ℂ) + t * Complex.I = -((c : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) by
        simp only [Complex.ofReal_neg]; ring,
      neg_sq, cgl_completed_square_reflect hp, div_neg]
    rw [← mul_div_assoc, mul_left_comm (Complex.exp _)]
  have hL : (∫ t : ℝ, L t) = -(C * ∫ t, D t) := by
    simp_rw [hLD]
    rw [MeasureTheory.integral_neg, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_neg_eq_self D MeasureTheory.volume]
  change (∫ t, R t) - (∫ t, L t) = _ at he
  rw [hL, sub_neg_eq_add] at he
  have h0 : F χ s 0 = χ.completedLFunction s ^ 2 := by
    simp only [F, cglCompletedSquare, zero_pow (by decide : (2 : ℕ) ≠ 0), Complex.exp_zero,
      Complex.cpow_zero, add_zero, one_mul]
  rw [h0] at he
  exact ⟨hi, hi', he⟩

/-- The Gaussian weight for a single square series divides out the square
of the central gamma factor. -/
noncomputable def cglSquareWeight {q : ℕ} (χ : DirichletCharacter ℂ q) (s z : ℂ) : ℂ :=
  Complex.exp (z ^ 2) * (q : ℂ) ^ z * χ.gammaFactor (s + z) ^ 2 / (z * χ.gammaFactor s ^ 2)

/-- For the ordinary square the normalized weight has the same conductor power
and Gaussian decay as the conjugate-product weight. Both archimedean factors
now come from the original character and shifted argument. -/
theorem cgl_norm_square_weight_le {q : ℕ} (hq : 0 < q) (χ : DirichletCharacter ℂ q) {s z : ℂ}
    (hs : s.re = 1 / 2) (hz : 0 ≤ z.re) :
    let B := Gamma.digammaLogErrorBound + (1 / 4 : ℝ)⁻¹
    ‖cglSquareWeight χ s z‖ ≤
      ((q : ℝ) * (‖s‖ + ‖z‖ + 2)) ^ z.re *
          Real.exp (z.re ^ 2 - z.im ^ 2 + B * z.re + (Real.pi + B) * |z.im|) /
        ‖z‖ := by
  intro B
  let M := ‖s‖ + ‖z‖ + 2
  let E := B * (z.re / 2) + (Real.pi + B) * (|z.im| / 2)
  let G := ‖χ.gammaFactor s‖
  have hG : 0 < G := norm_pos_iff.mpr (cgl_gamma_ne_zero χ (by linarith only [hs]))
  have h₁ : ‖χ.gammaFactor (s + z)‖ ≤ G * M ^ (z.re / 2) * Real.exp E :=
    cgl_norm_gamma_shift_le χ hs hz
  have hM : 0 < M := cgl_contour_scale_pos s (norm_nonneg z)
  have hp := cgl_gamma_majorant_sq G B z hM
  have hprod := (pow_le_pow_left₀ (norm_nonneg _) h₁ 2).trans_eq hp
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  rw [cglSquareWeight, norm_div, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_exp,
    ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hq', pow_two z, Complex.mul_re, ←
    pow_two, ← pow_two]
  simp only [mul_assoc]
  refine
    (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod (Real.rpow_nonneg hq'.le _))
            (Real.exp_pos _).le)
          (mul_nonneg (norm_nonneg _) (sq_nonneg _))).trans_eq
      ?_
  have hcancel (a : ℝ) : a * G ^ 2 / (‖z‖ * G ^ 2) = a / ‖z‖ :=
    mul_div_mul_right _ _ (pow_ne_zero _ hG.ne')
  rw [← hcancel]
  congr 1
  change
    _ =
      ((q : ℝ) * M) ^ z.re * Real.exp (z.re ^ 2 - z.im ^ 2 + B * z.re + (Real.pi + B) * |z.im|) *
        G ^ 2
  have hexp :
    Real.exp (z.re ^ 2 - z.im ^ 2 + B * z.re + (Real.pi + B) * |z.im|) =
      Real.exp (z.re ^ 2 - z.im ^ 2) * Real.exp (B * z.re + (Real.pi + B) * |z.im|) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [Real.mul_rpow hq'.le hM.le, hexp]
  ring

/-- At critical real part, the coefficient of the dual ordinary square
integral has norm one. The central gamma factors are complex conjugates. -/
theorem cgl_square_dual_norm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive)
    {s : ℂ} (hs : s.re = 1 / 2) :
    ‖((q : ℂ) ^ (1 - 2 * s) * χ.rootNumber ^ 2) *
          (χ⁻¹.gammaFactor (1 - s) ^ 2 / χ.gammaFactor s ^ 2)‖ =
      1 := by
  have he : 1 - s = (starRingEnd ℂ) s := by
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.one_re, Complex.conj_re, hs]
      norm_num only
    · simp only [Complex.sub_im, Complex.one_im, Complex.conj_im, zero_sub]
  have hz : (1 - 2 * s).re = 0 := by
    rw [two_mul, Complex.sub_re, Complex.add_re, Complex.one_re, hs]
    norm_num only
  have hg : ‖χ.gammaFactor s‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (cgl_gamma_ne_zero χ (by linarith only [hs]))
  rw [norm_mul, norm_mul, norm_pow, DirichletCharacter.norm_rootNumber hp,
    Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (NeZero.ne q)), hz, Real.rpow_zero,
    norm_div, norm_pow, norm_pow, he, cgl_gamma_inv_conj, Complex.norm_conj,
    div_self (pow_ne_zero _ hg), one_pow, mul_one, mul_one]

/-- On a right line of absolute convergence the ordinary square is the sum
of two weighted single-character Dirichlet series integrals, divided by
2π. Reflection accounts for the dual gamma and conductor multiplier. -/
theorem cgl_square_weight_integral {q : ℕ} [NeZero q] (hq : 1 < q) (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hp : χ.IsPrimitive) {s : ℂ} (hs : s.re = 1 / 2) {c : ℝ} (hc : 1 / 2 < c) :
    let P (ψ : DirichletCharacter ℂ q) (w : ℂ) (t : ℝ) :=
      let z : ℂ := (c : ℂ) + t * Complex.I
      cglSquareWeight ψ w z * LSeries (cglSquareCoeff ψ) (w + z)
    MeasureTheory.Integrable (P χ s) ∧
      MeasureTheory.Integrable (P χ⁻¹ (1 - s)) ∧
      (∫ t, P χ s t) +
          ((q : ℂ) ^ (1 - 2 * s) * χ.rootNumber ^ 2) *
            (χ⁻¹.gammaFactor (1 - s) ^ 2 / χ.gammaFactor s ^ 2) *
            (∫ t, P χ⁻¹ (1 - s) t) =
        2 * (Real.pi : ℂ) * χ.LFunction s ^ 2 := by
  intro P
  let K (ψ : DirichletCharacter ℂ q) (w : ℂ) (t : ℝ) :=
    let z : ℂ := (c : ℂ) + t * Complex.I
    Complex.exp (z ^ 2) * cglCompletedSquare ψ w z / z
  have hs' : (1 - s).re = 1 / 2 := by
    rw [Complex.sub_re, Complex.one_re, hs]
    norm_num only
  have hg (ψ : DirichletCharacter ℂ q) {w : ℂ} (hw : w.re = 1 / 2) : ψ.gammaFactor w ^ 2 ≠ 0 :=
    pow_ne_zero _ (cgl_gamma_ne_zero ψ (by linarith only [hw]))
  have hPK (ψ : DirichletCharacter ℂ q) {w : ℂ} (hw : w.re = 1 / 2) :
    P ψ w = fun t ↦ K ψ w t / ψ.gammaFactor w ^ 2 := by
    funext t
    have hz : (w + ((c : ℂ) + t * Complex.I)).re = 1 / 2 + c := by
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, hw]
    dsimp only [P, K, cglSquareWeight]
    rw [cgl_completed_square_lseries hq ψ
        (by
          rw [hz]; linarith only [hc])]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  obtain ⟨hi, hi', he⟩ :=
    cgl_completed_square_gaussian hq χ hχ hp hs (show 0 < c by linarith only [hc])
  change MeasureTheory.Integrable (K χ s) at hi
  change MeasureTheory.Integrable (K χ⁻¹ (1 - s)) at hi'
  rw [hPK χ hs, hPK χ⁻¹ hs']
  refine ⟨hi.div_const _, hi'.div_const _, ?_⟩
  simp only [MeasureTheory.integral_div]
  change (∫ t, K χ s t) + _ * (∫ t, K χ⁻¹ (1 - s) t) = _ at he
  rw [cgl_completed_eq_mul hq χ (show 0 < s.re by linarith only [hs]), mul_pow] at he
  let A := ∫ t, K χ s t
  let D := ∫ t, K χ⁻¹ (1 - s) t
  let C := (q : ℂ) ^ (1 - 2 * s) * χ.rootNumber ^ 2
  let G := χ.gammaFactor s ^ 2
  let H := χ⁻¹.gammaFactor (1 - s) ^ 2
  change A / G + C * (H / G) * (D / H) = _
  have hcancel : (H / G) * (D / H) = D / G := by
    rw [div_mul_div_comm, mul_comm G, mul_div_mul_left _ _ (hg χ⁻¹ hs')]
  rw [mul_assoc C, hcancel, ← mul_div_assoc, ← add_div]
  change (A + C * D) / G = _
  rw [show A + C * D = _ from he]
  rw [← mul_assoc, mul_div_cancel_right₀ _ (hg χ hs)]

/-- On any fixed positive vertical line, the square weight is bounded by
a Gaussian times a constant and the expected conductor-height power. -/
theorem cgl_square_line_bound {q : ℕ} (hq : 0 < q) (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : s.re = 1 / 2) {c : ℝ} (hc : 0 < c) (t : ℝ) :
    let B := Gamma.digammaLogErrorBound + (1 / 4 : ℝ)⁻¹
    ‖cglSquareWeight χ s ((c : ℂ) + t * Complex.I)‖ ≤
      ((q : ℝ) * (‖s‖ + c + 2)) ^ c * (Real.exp (c ^ 2 + B * c + (c + Real.pi + B) ^ 2 / 2) / c) *
        Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
  intro B
  let z : ℂ := (c : ℂ) + t * Complex.I
  let H := ‖s‖ + c + 2
  have hr : z.re = c := by
    simp only [z, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  have hi : z.im = t := by
    simp only [z, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
  have hnorm := Complex.norm_le_abs_re_add_abs_im z
  rw [hr, hi, abs_of_nonneg hc.le] at hnorm
  have hden : c ≤ ‖z‖ := hr ▸ Complex.re_le_norm z
  have hbase : ‖s‖ + ‖z‖ + 2 ≤ H * (1 + |t|) := by
    have hH : 0 ≤ H - 1 := by
      dsimp only [H]; linarith only [norm_nonneg s, hc]
    dsimp only [H] at hH ⊢
    nlinarith only [hnorm, mul_nonneg hH (abs_nonneg t)]
  have hq' : 0 ≤ (q : ℝ) := Nat.cast_nonneg q
  have hH : 0 ≤ H := (cgl_contour_scale_pos s hc.le).le
  have ht₀ : 0 < 1 + |t| := add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg _)
  have hqH := mul_nonneg hq' hH
  have hp :=
    Real.rpow_le_rpow (mul_nonneg hq' (cgl_contour_scale_pos s (norm_nonneg z)).le)
      (mul_le_mul_of_nonneg_left hbase hq') hc.le
  rw [← mul_assoc, Real.mul_rpow hqH ht₀.le] at hp
  have hlog := Real.log_le_sub_one_of_pos ht₀
  have he : (1 + |t|) ^ c ≤ Real.exp (c * |t|) := by
    rw [Real.rpow_def_of_pos ht₀]
    exact Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hlog hc.le])
  have hcoef : 0 ≤ ((q : ℝ) * H) ^ c := Real.rpow_nonneg hqH _
  have hpow := hp.trans (mul_le_mul_of_nonneg_left he hcoef)
  have h :=
    cgl_norm_square_weight_le hq χ hs (z := z)
      (by
        rw [hr]; exact hc.le)
  dsimp only at h
  rw [hr, hi] at h
  refine
    h.trans
      ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le)
            (norm_nonneg z)).trans
        ?_)
  refine
    (div_le_div_of_nonneg_left
          (mul_nonneg (mul_nonneg hcoef (Real.exp_pos _).le) (Real.exp_pos _).le) hc hden).trans
      ?_
  have hsquare := sq_nonneg (|t| - (c + Real.pi + B))
  have hexp :
    Real.exp (c * |t|) * Real.exp (c ^ 2 - t ^ 2 + B * c + (Real.pi + B) * |t|) ≤
      Real.exp (c ^ 2 + B * c + (c + Real.pi + B) ^ 2 / 2) * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith only [hsquare, sq_abs t])
  change
    ((q : ℝ) * H) ^ c * Real.exp (c * |t|) *
          Real.exp (c ^ 2 - t ^ 2 + B * c + (Real.pi + B) * |t|) /
        c ≤
      _
  convert div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hcoef) hc.le using 1 <;> ring

/-- The unsigned divisor coefficients, including the zero coefficient at
zero, majorize the single-character square coefficients. -/
noncomputable def cglDivisorCoeff (n : ℕ) : ℂ :=
  (n.divisorsAntidiagonal.card : ℂ)

/-- Projection onto the divisor identifies the unsigned coefficient with
the number of divisors of the product index. -/
theorem cgl_divisor_coeff_eq (n : ℕ) : cglDivisorCoeff n = (n.divisors.card : ℂ) := by
  rw [cglDivisorCoeff, ← Nat.map_div_right_divisors, Finset.card_map]

/-- The coefficient of a square series factors into the unsigned divisor
coefficient and the character evaluated at the product index. -/
theorem cgl_square_coeff_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    cglSquareCoeff χ n = cglDivisorCoeff n * χ (n : ZMod q) := by
  simp only [cglSquareCoeff, cglDivisorCoeff]

/-- The unsigned divisor series is absolutely summable to the right of one
by convolution of the constant-one series with itself. -/
theorem cgl_divisor_summable {s : ℂ} (hs : 1 < s.re) : LSeriesSummable cglDivisorCoeff s := by
  have he : LSeries.convolution (1 : ℕ → ℂ) 1 = cglDivisorCoeff := by
    funext n
    simp only [LSeries.convolution_def, cglDivisorCoeff, Pi.one_apply, mul_one, Finset.sum_const,
      nsmul_eq_mul]
  rw [← he]
  exact (LSeriesSummable_one_iff.mpr hs).convolution (LSeriesSummable_one_iff.mpr hs)

/-- Truncating the square series on Re w ≥ σ > 1 costs at most the
absolute divisor series at σ times the cutoff to the power σ - Re w.
The bound is uniform in the character and in the imaginary part. -/
theorem cgl_square_series_tail_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {σ : ℝ}
    (hσ : 1 < σ) {w : ℂ} (hw : σ ≤ w.re) {N : ℕ} (hN : 0 < N) :
    ‖LSeries (cglSquareCoeff χ) w - ∑ n ∈ Finset.range N, LSeries.term (cglSquareCoeff χ) w n‖ ≤
      (N : ℝ) ^ (σ - w.re) * ∑' n : ℕ, ‖LSeries.term cglDivisorCoeff (σ : ℂ) n‖ := by
  let f := LSeries.term (cglSquareCoeff χ) w
  let g := fun n : ℕ ↦ ‖LSeries.term cglDivisorCoeff (σ : ℂ) n‖
  let C := (N : ℝ) ^ (σ - w.re)
  have hC : 0 ≤ C := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hf : Summable f := by
    rw [show
        f =
          LSeries.term
            (LSeries.convolution (fun n : ℕ ↦ χ (n : ZMod q)) (fun n : ℕ ↦ χ (n : ZMod q))) w
        by rw [cgl_square_convolution]]
    exact
      (χ.LSeriesSummable_of_one_lt_re (hσ.trans_le hw)).convolution
        (χ.LSeriesSummable_of_one_lt_re (hσ.trans_le hw))
  have hg : Summable g := (cgl_divisor_summable (by simpa only [Complex.ofReal_re] using hσ)).norm
  have hn (n : ℕ) : ‖cglSquareCoeff χ n‖ ≤ ‖cglDivisorCoeff n‖ := by
    rw [cglSquareCoeff, cglDivisorCoeff, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)
  have hterm (n : ℕ) (hnN : N ≤ n) : ‖f n‖ ≤ C * g n := by
    have hn₀ : 0 < n := hN.trans_le hnN
    have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn₀
    have hNR : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
    have hp : (n : ℝ) ^ (σ - w.re) ≤ C := by
      exact Real.rpow_le_rpow_of_nonpos hNR (Nat.cast_le.mpr hnN) (sub_nonpos.mpr hw)
    refine (LSeries.norm_term_le w (hn n)).trans ?_
    dsimp only [g]
    rw [LSeries.norm_term_eq, LSeries.norm_term_eq, ite_eq_right hn₀.ne', ite_eq_right hn₀.ne',
      Complex.ofReal_re]
    calc
      _ = (n : ℝ) ^ (σ - w.re) * (‖cglDivisorCoeff n‖ / (n : ℝ) ^ σ) := by
        rw [Real.rpow_sub hnR, div_mul_div_comm, mul_comm ((n : ℝ) ^ w.re),
          mul_div_mul_left _ _ (Real.rpow_pos_of_pos hnR _).ne']
      _ ≤ _ :=
        mul_le_mul_of_nonneg_right hp (div_nonneg (norm_nonneg _) (Real.rpow_nonneg hnR.le _))
  change ‖(∑' n, f n) - ∑ n ∈ Finset.range N, f n‖ ≤ C * ∑' n, g n
  rw [← hf.sum_add_tsum_nat_add N, add_sub_cancel_left]
  have hf' := (summable_nat_add_iff N).mpr hf
  have hg' := (summable_nat_add_iff N).mpr hg
  refine (norm_tsum_le_tsum_norm hf'.norm).trans ?_
  have hsum := hf'.norm.tsum_le_tsum (fun n ↦ hterm (n + N) (Nat.le_add_left N n)) (hg'.mul_left C)
  rw [tsum_mul_left] at hsum
  refine hsum.trans (mul_le_mul_of_nonneg_left ?_ hC)
  rw [← hg.sum_add_tsum_nat_add N]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

/-- The individual weighted terms are holomorphic to the right of the
integration pole when the center is on the critical line. -/
private theorem cgl_square_term_diff {q : ℕ} (hq : 0 < q) (χ : DirichletCharacter ℂ q) {s z : ℂ}
    (hs : s.re = 1 / 2) (hz : 0 < z.re) (n : ℕ) :
    DifferentiableAt ℂ (fun v ↦ cglSquareWeight χ s v * LSeries.term (cglSquareCoeff χ) (s + v) n)
      z := by
  have ht : 0 < (s + z).re := by
    rw [Complex.add_re, hs]
    exact add_pos (by norm_num only) hz
  have he : DifferentiableAt ℂ (fun v : ℂ ↦ s + v) z := differentiableAt_id.const_add s
  have hg := ((DirichletL.analyticAt_gammaFactor_of_re_pos χ ht).differentiableAt.comp z he).pow 2
  have hq₀ : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hden : z * χ.gammaFactor s ^ 2 ≠ 0 :=
    mul_ne_zero (Complex.ne_zero_of_re_pos hz)
      (pow_ne_zero _ (cgl_gamma_ne_zero χ (by linarith only [hs])))
  have hw : DifferentiableAt ℂ (cglSquareWeight χ s) z := by
    exact
      (((differentiableAt_id.pow 2).cexp.mul (differentiableAt_id.const_cpow (Or.inl hq₀))).mul
            hg).div
        (differentiableAt_id.mul_const _) hden
  refine hw.mul ?_
  by_cases hn : n = 0
  · simp only [hn, LSeries.term_zero]
    exact differentiableAt_const 0
  · simp only [LSeries.term_of_ne_zero hn]
    exact
      (differentiableAt_const _).div (he.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hn)))
        (Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hn)))

/-- A single weighted divisor term is integrable on each positive right
line. Its unweighted norm is constant along that line. -/
theorem cgl_square_term_integrable {q : ℕ} (hq : 0 < q) (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : s.re = 1 / 2) {c : ℝ} (hc : 0 < c) (n : ℕ) :
    MeasureTheory.Integrable
      (fun t : ℝ ↦
        let z : ℂ := (c : ℂ) + t * Complex.I
        cglSquareWeight χ s z * LSeries.term (cglSquareCoeff χ) (s + z) n) := by
  let B := Gamma.digammaLogErrorBound + (1 / 4 : ℝ)⁻¹
  let A :=
    ((q : ℝ) * (‖s‖ + c + 2)) ^ c * (Real.exp (c ^ 2 + B * c + (c + Real.pi + B) ^ 2 / 2) / c)
  let z (t : ℝ) : ℂ := (c : ℂ) + t * Complex.I
  let f (v : ℂ) := cglSquareWeight χ s v * LSeries.term (cglSquareCoeff χ) (s + v) n
  have hre (t : ℝ) : (z t).re = c := by
    simp only [z, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  have hcont : Continuous (fun t ↦ f (z t)) := by
    have hz : Continuous z := by
      dsimp only [z]; fun_prop
    exact
      continuous_iff_continuousAt.mpr fun t ↦
        (cgl_square_term_diff hq χ hs
              (by
                rw [hre]; exact hc)
              n).continuousAt.comp
          hz.continuousAt
  let V := ‖LSeries.term (cglSquareCoeff χ) ((s.re + c : ℝ) : ℂ) n‖
  refine
    ((integrable_exp_neg_mul_sq (by norm_num only : 0 < (1 / 2 : ℝ))).const_mul (A * V)).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
  change ‖f (z t)‖ ≤ _
  have hv : ‖LSeries.term (cglSquareCoeff χ) (s + z t) n‖ = V := by
    simp only [V, LSeries.norm_term_eq, Complex.add_re, hre, Complex.ofReal_re]
  dsimp only [f]
  rw [norm_mul, hv]
  exact
    (mul_le_mul_of_nonneg_right (cgl_square_line_bound hq χ hs hc t) (norm_nonneg _)).trans_eq
      (by ring)

/-- Replacing one of the square integrals by its first N terms has a
uniform power-saving error, obtained by integrating the Gaussian majorant. -/
theorem cgl_square_integral_tail_le {q : ℕ} [NeZero q] (hq : 1 < q) (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hp : χ.IsPrimitive) {s : ℂ} (hs : s.re = 1 / 2) {c σ : ℝ} (hσ : 1 < σ)
    (hc : σ ≤ 1 / 2 + c) {N : ℕ} (hN : 0 < N) :
    let B := Gamma.digammaLogErrorBound + (1 / 4 : ℝ)⁻¹
    let A :=
      ((q : ℝ) * (‖s‖ + c + 2)) ^ c * (Real.exp (c ^ 2 + B * c + (c + Real.pi + B) ^ 2 / 2) / c)
    let z (t : ℝ) : ℂ := (c : ℂ) + t * Complex.I
    let W (t : ℝ) := cglSquareWeight χ s (z t)
    ‖(∫ t, W t * LSeries (cglSquareCoeff χ) (s + z t)) -
          (∫ t, ∑ n ∈ Finset.range N, W t * LSeries.term (cglSquareCoeff χ) (s + z t) n)‖ ≤
      A * ((N : ℝ) ^ (σ - (1 / 2 + c)) * ∑' n : ℕ, ‖LSeries.term cglDivisorCoeff (σ : ℂ) n‖) *
        ∫ t : ℝ, Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
  intro B A z W
  let C := (N : ℝ) ^ (σ - (1 / 2 + c)) * ∑' n : ℕ, ‖LSeries.term cglDivisorCoeff (σ : ℂ) n‖
  have hc' : 1 / 2 < c := by linarith only [hc, hσ]
  have hq' : 0 < q := zero_lt_one.trans hq
  have hci : 0 < c := by linarith only [hc']
  have hC : 0 ≤ C := by
    dsimp only [C]
    exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _) (tsum_nonneg fun _ ↦ norm_nonneg _)
  obtain ⟨hi, _, _⟩ := cgl_square_weight_integral hq χ hχ hp hs hc'
  have hfin :
    MeasureTheory.Integrable
      (fun t ↦ ∑ n ∈ Finset.range N, W t * LSeries.term (cglSquareCoeff χ) (s + z t) n) :=
    MeasureTheory.integrable_finsetSum _ (fun n _ ↦ cgl_square_term_integrable hq' χ hs hci n)
  rw [← MeasureTheory.integral_sub hi hfin]
  have hg := (integrable_exp_neg_mul_sq (by norm_num only : 0 < (1 / 2 : ℝ))).const_mul (A * C)
  have hpt (t : ℝ) :
    ‖W t * LSeries (cglSquareCoeff χ) (s + z t) -
          ∑ n ∈ Finset.range N, W t * LSeries.term (cglSquareCoeff χ) (s + z t) n‖ ≤
      (A * C) * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
    have ht : (s + z t).re = 1 / 2 + c := by
      simp only [z, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, hs]
    have hsw : σ ≤ (s + z t).re := ht ▸ hc
    have htail := cgl_square_series_tail_le χ hσ hsw hN
    rw [ht] at htail
    rw [← Finset.mul_sum, ← mul_sub, norm_mul]
    have hweight : ‖W t‖ ≤ A * Real.exp (-(1 / 2 : ℝ) * t ^ 2) :=
      cgl_square_line_bound hq' χ hs hci t
    exact
      (mul_le_mul hweight htail (norm_nonneg _) ((norm_nonneg _).trans hweight)).trans_eq
        (by
          change (A * _ : ℝ) * C = _; ring)
  exact
    (MeasureTheory.norm_integral_le_of_norm_le hg (Filter.Eventually.of_forall hpt)).trans_eq
      (MeasureTheory.integral_const_mul _ _)

/-- Each finite square-series term can be moved between any two positive
vertical lines. The pole at zero stays outside the closed strip. -/
theorem cgl_square_term_shift {q : ℕ} (hq : 0 < q) (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : s.re = 1 / 2) {c d : ℝ} (hc : 0 < c) (hcd : c ≤ d) (n : ℕ) :
    let f (z : ℂ) := cglSquareWeight χ s z * LSeries.term (cglSquareCoeff χ) (s + z) n
    (∫ t : ℝ, f ((c : ℂ) + t * Complex.I)) = ∫ t : ℝ, f ((d : ℂ) + t * Complex.I) := by
  intro f
  let B := Gamma.digammaLogErrorBound + (1 / 4 : ℝ)⁻¹
  let A (x : ℝ) :=
    ((q : ℝ) * (‖s‖ + x + 2)) ^ x * (Real.exp (x ^ 2 + B * x + (x + Real.pi + B) ^ 2 / 2) / x)
  have hA : ContinuousOn A (Set.Icc c d) := by
    intro x hx
    have hx' := hc.trans_le hx.1
    have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
    have hb : Continuous (fun y : ℝ ↦ (q : ℝ) * (‖s‖ + y + 2)) := by fun_prop
    have hid : ContinuousAt (fun y : ℝ ↦ y) x := continuousAt_id
    have hbase : (q : ℝ) * (‖s‖ + x + 2) ≠ 0 := (mul_pos hq' (cgl_contour_scale_pos s hx'.le)).ne'
    have hp := hb.continuousAt.rpow hid (Or.inl hbase)
    have he : Continuous (fun y : ℝ ↦ Real.exp (y ^ 2 + B * y + (y + Real.pi + B) ^ 2 / 2)) := by
      fun_prop
    exact (hp.mul (he.continuousAt.div hid hx'.ne')).continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  let V := ‖LSeries.term (cglSquareCoeff χ) ((s.re + c : ℝ) : ℂ) n‖
  let C := 4 * (1 + d ^ 2) * max 0 M * V
  refine
    Rectangles.vertical_integral_eq_of_closed_strip
      (fun z hz ↦ cgl_square_term_diff hq χ hs (hc.trans_le hz.1) n) ⟨le_rfl, hcd⟩ ⟨hcd, le_rfl⟩
      (show 0 ≤ C from
        mul_nonneg
          (mul_nonneg (mul_nonneg zero_le_four (cgl_gaussian_denom_pos d).le) (le_max_left _ _))
          (norm_nonneg _))
      (fun z hz ↦ ?_) (fun x hx ↦ cgl_square_term_integrable hq χ hs (hc.trans_le hx.1) n)
  have hx : 0 < z.re := hc.trans_le hz.1
  have hMA : |A z.re| ≤ M := by simpa only [Real.norm_eq_abs] using hM z.re hz
  have hA' : A z.re ≤ max 0 M := (le_abs_self _).trans (hMA.trans (le_max_right 0 M))
  have hW : ‖cglSquareWeight χ s z‖ ≤ max 0 M * Real.exp (-(1 / 2 : ℝ) * z.im ^ 2) := by
    have h := cgl_square_line_bound hq χ hs hx z.im
    rw [Complex.re_add_im] at h
    exact h.trans (mul_le_mul_of_nonneg_right hA' (Real.exp_pos _).le)
  have hV : ‖LSeries.term (cglSquareCoeff χ) (s + z) n‖ ≤ V :=
    LSeries.norm_term_le_of_re_le_re _
      (by
        rw [Complex.ofReal_re, Complex.add_re]; exact add_le_add_right hz.1 _)
      n
  have hZ :=
    (Complex.norm_le_abs_re_add_abs_im z).trans
      (add_le_add_left ((abs_of_nonneg hx.le).trans_le hz.2) _)
  have hden : 1 + ‖z‖ ^ 2 ≤ 2 * (1 + d ^ 2) * (1 + z.im ^ 2) := by
    have hp := pow_le_pow_left₀ (norm_nonneg z) hZ 2
    nlinarith only [hp, sq_abs z.im, sq_nonneg (d - |z.im|),
      mul_nonneg (sq_nonneg d) (sq_nonneg z.im)]
  have hi := cgl_gaussian_denom_pos z.im
  have hnz := cgl_gaussian_denom_pos ‖z‖
  have hgauss : Real.exp (-(1 / 2 : ℝ) * z.im ^ 2) ≤ 2 / (1 + z.im ^ 2) := by
    rw [neg_mul, Real.exp_neg, inv_eq_one_div]
    apply (div_le_div_iff₀ (Real.exp_pos _) hi).mpr
    linarith only [Real.add_one_le_exp ((1 / 2 : ℝ) * z.im ^ 2)]
  change ‖cglSquareWeight χ s z * LSeries.term (cglSquareCoeff χ) (s + z) n‖ ≤ _
  rw [norm_mul, le_div_iff₀ hnz]
  have hfactor := mul_nonneg (le_max_left 0 M) (div_nonneg zero_le_two hi.le)
  calc
    _ ≤ (max 0 M * (2 / (1 + z.im ^ 2)) * V) * (2 * (1 + d ^ 2) * (1 + z.im ^ 2)) :=
      mul_le_mul
        (mul_le_mul (hW.trans (mul_le_mul_of_nonneg_left hgauss (le_max_left _ _))) hV
          (norm_nonneg _) hfactor)
        hden hnz.le (mul_nonneg hfactor (norm_nonneg _))
    _ = C := by
      have hn : 1 + z.im ^ 2 ≠ 0 := hi.ne'
      calc
        _ = (1 + z.im ^ 2)⁻¹ * (1 + z.im ^ 2) * C := by
          dsimp only [C]
          ring
        _ = C := by rw [inv_mul_cancel₀ hn, one_mul]

/-- Once the high-line tail is removed, the entire finite divisor
polynomial can be evaluated on a smaller positive vertical line. -/
theorem cgl_square_sum_shift {q : ℕ} (hq : 0 < q) (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : s.re = 1 / 2) {c d : ℝ} (hc : 0 < c) (hcd : c ≤ d) (N : ℕ) :
    let f (z : ℂ) :=
      ∑ n ∈ Finset.range N, cglSquareWeight χ s z * LSeries.term (cglSquareCoeff χ) (s + z) n
    (∫ t : ℝ, f ((c : ℂ) + t * Complex.I)) = ∫ t : ℝ, f ((d : ℂ) + t * Complex.I) := by
  intro f
  dsimp only [f]
  rw [MeasureTheory.integral_finsetSum _ (fun n _ ↦ cgl_square_term_integrable hq χ hs hc n),
    MeasureTheory.integral_finsetSum _
      (fun n _ ↦ cgl_square_term_integrable hq χ hs (hc.trans_le hcd) n)]
  exact Finset.sum_congr rfl fun n _ ↦ cgl_square_term_shift hq χ hs hc hcd n

/-- Compare the full square integral on a line in the absolute convergence
region with the cutoff polynomial on a small positive line. Taking the
high line further right increases the saving from the cutoff. -/
theorem cgl_square_truncation_shift {q : ℕ} [NeZero q] (hq : 1 < q) (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hp : χ.IsPrimitive) {s : ℂ} (hs : s.re = 1 / 2) {c d σ : ℝ} (hσ : 1 < σ)
    (hc : 0 < c) (hcd : c ≤ d) (hd : σ ≤ 1 / 2 + d) {N : ℕ} (hN : 0 < N) :
    let B := Gamma.digammaLogErrorBound + (1 / 4 : ℝ)⁻¹
    let A :=
      ((q : ℝ) * (‖s‖ + d + 2)) ^ d * (Real.exp (d ^ 2 + B * d + (d + Real.pi + B) ^ 2 / 2) / d)
    let z (x t : ℝ) : ℂ := (x : ℂ) + t * Complex.I
    ‖(∫ t, cglSquareWeight χ s (z d t) * LSeries (cglSquareCoeff χ) (s + z d t)) -
          (∫ t,
            ∑ n ∈ Finset.range N,
              cglSquareWeight χ s (z c t) * LSeries.term (cglSquareCoeff χ) (s + z c t) n)‖ ≤
      A * ((N : ℝ) ^ (σ - (1 / 2 + d)) * ∑' n : ℕ, ‖LSeries.term cglDivisorCoeff (σ : ℂ) n‖) *
        ∫ t : ℝ, Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
  intro B A z
  have h := cgl_square_sum_shift (zero_lt_one.trans hq) χ hs hc hcd N
  dsimp only at h
  dsimp only [z]
  rw [h]
  exact cgl_square_integral_tail_le hq χ hχ hp hs hσ hd hN

/-- The finite square approximation integrates the first N divisor terms
against the Gaussian weight on the line of real shift c. -/
noncomputable def cglSquareTrunc {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) (c : ℝ) (N : ℕ) : ℂ :=
  ∫ t : ℝ,
    ∑ n ∈ Finset.range N,
      let z : ℂ := (c : ℂ) + t * Complex.I
      cglSquareWeight χ s z * LSeries.term (cglSquareCoeff χ) (s + z) n

/-- The finite approximation is the integral of the termwise weighted prefix. -/
theorem cgl_square_trunc_integral_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) (c : ℝ) (N : ℕ) :
    cglSquareTrunc χ s c N =
      ∫ t : ℝ,
        ∑ n ∈ Finset.range N,
          let z : ℂ := (c : ℂ) + t * Complex.I
          cglSquareWeight χ s z * LSeries.term (cglSquareCoeff χ) (s + z) n := by
  rw [cglSquareTrunc]

/-- The common error for either half of the square approximation,
using real shift d for truncation and σ for the unsigned divisor series. -/
@[expose]
noncomputable def cglSquareTailBound (q N : ℕ) (u d σ : ℝ) : ℝ :=
  let B := Gamma.digammaLogErrorBound + (1 / 4 : ℝ)⁻¹
  let A := ((q : ℝ) * (u + d + 2)) ^ d * (Real.exp (d ^ 2 + B * d + (d + Real.pi + B) ^ 2 / 2) / d)
  A * ((N : ℝ) ^ (σ - (1 / 2 + d)) * ∑' n : ℕ, ‖LSeries.term cglDivisorCoeff (σ : ℂ) n‖) *
    ∫ t : ℝ, Real.exp (-(1 / 2 : ℝ) * t ^ 2)

/-- The original and dual truncations approximate the ordinary L-square
with twice the one-sided error. The central dual multiplier is unitary. -/
theorem cgl_square_two_truncations {q : ℕ} [NeZero q] (hq : 1 < q) (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hp : χ.IsPrimitive) {s : ℂ} (hs : s.re = 1 / 2) {c d σ : ℝ} (hσ : 1 < σ)
    (hc : 0 < c) (hcd : c ≤ d) (hd : σ ≤ 1 / 2 + d) {N : ℕ} (hN : 0 < N) :
    let D :=
      ((q : ℂ) ^ (1 - 2 * s) * χ.rootNumber ^ 2) *
        (χ⁻¹.gammaFactor (1 - s) ^ 2 / χ.gammaFactor s ^ 2)
    ‖2 * (Real.pi : ℂ) * χ.LFunction s ^ 2 -
          (cglSquareTrunc χ s c N + D * cglSquareTrunc χ⁻¹ (1 - s) c N)‖ ≤
      2 * cglSquareTailBound q N ‖s‖ d σ := by
  intro D
  have hdual : 1 - s = (starRingEnd ℂ) s := by
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.one_re, Complex.conj_re, hs]
      norm_num only
    · simp only [Complex.sub_im, Complex.one_im, Complex.conj_im, zero_sub]
  have hs' : (1 - s).re = 1 / 2 := by rw [hdual, Complex.conj_re, hs]
  have hn : ‖1 - s‖ = ‖s‖ := by rw [hdual, Complex.norm_conj]
  have hχ' : χ⁻¹ ≠ 1 := fun h ↦ hχ (inv_eq_one.mp h)
  let J (ψ : DirichletCharacter ℂ q) (w : ℂ) : ℂ :=
    ∫ t : ℝ,
      let z : ℂ := (d : ℂ) + t * Complex.I
      cglSquareWeight ψ w z * LSeries (cglSquareCoeff ψ) (w + z)
  let U := cglSquareTrunc χ s c N
  let V := cglSquareTrunc χ⁻¹ (1 - s) c N
  let A := cglSquareTailBound q N ‖s‖ d σ
  obtain ⟨_, _, h⟩ :=
    cgl_square_weight_integral hq χ hχ hp hs (show 1 / 2 < d by linarith only [hd, hσ])
  change J χ s + D * J χ⁻¹ (1 - s) = _ at h
  have h₁ : ‖J χ s - U‖ ≤ A := cgl_square_truncation_shift hq χ hχ hp hs hσ hc hcd hd hN
  have h₂ : ‖J χ⁻¹ (1 - s) - V‖ ≤ A := by
    have h' : ‖J χ⁻¹ (1 - s) - V‖ ≤ cglSquareTailBound q N ‖1 - s‖ d σ :=
      cgl_square_truncation_shift hq χ⁻¹ hχ' hp.inv hs' hσ hc hcd hd hN
    simpa only [hn] using h'
  change ‖2 * (Real.pi : ℂ) * χ.LFunction s ^ 2 - (U + D * V)‖ ≤ 2 * A
  rw [← h,
    show J χ s + D * J χ⁻¹ (1 - s) - (U + D * V) = (J χ s - U) + D * (J χ⁻¹ (1 - s) - V) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, show ‖D‖ = 1 from cgl_square_dual_norm χ hp hs, one_mul, two_mul]
  exact add_le_add h₁ h₂

end PseudoPrime.AnalyticNumberTheory.LogFreeDensity
