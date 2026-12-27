/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.DirichletL.CompletedLFunctionConj
public import PseudoPrime.AnalyticNumberTheory.DirichletL.CenteredHadamard
public import PseudoPrime.AnalyticNumberTheory.RiemannXi.MellinGammaPair
public import PseudoPrime.AnalyticNumberTheory.General.MellinCompletionZeroIdentity
import all PseudoPrime.AnalyticNumberTheory.RiemannXi.MellinGammaPair
import PseudoPrime.AnalyticNumberTheory.General.ArchimedeanGammaGrowth
import PseudoPrime.AnalyticNumberTheory.General.CompletedProductBounds
import PseudoPrime.AnalyticNumberTheory.General.QuadraticGoodHeights

/-! # Explicit formula for smooth even tests of a primitive character -/

public section

namespace PseudoPrime.AnalyticNumberTheory.DirichletL

/-- Include the conductor power in the completed function used for Mellin contours. -/
noncomputable def conductorCompleted {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  (q : ℂ) ^ (s / 2) * χ.completedLFunction s

/-- The conductor normalization gives a conjugate reflection with constant root number. -/
theorem conductor_completed_reflect {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hp : χ.IsPrimitive) (s : ℂ) :
    conductorCompleted χ s = χ.rootNumber * star (conductorCompleted χ (1 - star s)) := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hArg : (q : ℂ).arg ≠ Real.pi := by
    rw [← Complex.ofReal_natCast, Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg q)]
    exact Real.pi_ne_zero.symm
  have hs := hp.completedLFunction_one_sub (1 - s)
  rw [sub_sub_cancel] at hs
  have he := completed_conj χ (1 - star s)
  simp only [map_sub, map_one, Complex.star_def, starRingEnd_self_apply] at he
  have hpw : star ((q : ℂ) ^ ((1 - star s) / 2)) = (q : ℂ) ^ ((1 - s) / 2) := by
    have hh := (Complex.cpow_conj (q : ℂ) ((1 - star s) / 2) hArg).symm
    simpa only [Complex.star_def, map_natCast, map_div₀, map_sub, map_one, map_ofNat,
      starRingEnd_self_apply] using hh
  unfold conductorCompleted
  rw [star_mul, hpw]
  change
    _ =
      χ.rootNumber *
        ((starRingEnd ℂ) (χ.completedLFunction (1 - (starRingEnd ℂ) s)) * (q : ℂ) ^ ((1 - s) / 2))
  rw [he, hs]
  have hpow : (q : ℂ) ^ (s / 2) * (q : ℂ) ^ (1 - s - 1 / 2) = (q : ℂ) ^ ((1 - s) / 2) := by
    rw [← Complex.cpow_add _ _ hq]
    congr 1
    ring
  rw [← hpow]
  ring

/-- On the right half-plane the conductor-normalized completion factors
through the ordinary L-function and the degree-one even Gamma factor. -/
theorem conductor_completed_even_right {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (he : χ.Even)
    {s : ℂ} (hs : 1 < s.re) :
    conductorCompleted χ s =
      (q : ℂ) ^ (s / 2) * General.archimedeanGammaFactor (fun _ : Fin 1 ↦ (0 : ℂ)) s *
        χ.LFunction s := by
  have h0 : s ≠ 0 := ne_of_apply_ne Complex.re (ne_of_gt (zero_lt_one.trans hs))
  have hg : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (zero_lt_one.trans hs)
  rw [conductorCompleted, RiemannXi.zeta_archimedean_factor,
    DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inl h0), he.gammaFactor_def]
  rw [mul_assoc, mul_div_cancel₀ _ hg]

private theorem conductor_power_differentiable {q : ℕ} [NeZero q] :
    Differentiable ℂ (fun s : ℂ ↦ (q : ℂ) ^ (s / 2)) :=
  (differentiable_id.div_const 2).const_cpow (Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne q)))

/-- Conductor normalization preserves entireness for nonprincipal characters. -/
theorem conductor_completed_differentiable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hne : χ ≠ 1) : Differentiable ℂ (conductorCompleted χ) :=
  conductor_power_differentiable.mul (DirichletCharacter.differentiable_completedLFunction hne)

/-- The conductor power is analytic and nowhere zero, hence preserves the local zero order. -/
theorem conductor_completed_zero_order {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hne : χ ≠ 1)
    (s : ℂ) :
    analyticOrderNatAt (conductorCompleted χ) s = analyticOrderNatAt χ.completedLFunction s := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hp : analyticOrderAt (fun z : ℂ ↦ (q : ℂ) ^ (z / 2)) s = 0 :=
    analyticOrderAt_eq_zero.mpr (Or.inr (Complex.cpow_ne_zero_iff.mpr (Or.inl hq)))
  unfold analyticOrderNatAt conductorCompleted
  change (analyticOrderAt ((fun z : ℂ ↦ (q : ℂ) ^ (z / 2)) * χ.completedLFunction) s).toNat = _
  rw [analyticOrderAt_mul ((conductor_power_differentiable (q := q)).analyticAt s)
      ((DirichletCharacter.differentiable_completedLFunction hne).analyticAt s),
    hp, zero_add]

/-- The fixed conductor factor grows at most exponentially in the radius,
so it does not change the order-at-most-one bound. -/
theorem conductor_completed_order {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hp : χ.IsPrimitive) (hne : χ ≠ 1) (hinv : χ⁻¹ ≠ 1) :
    General.HasOrderAtMostOne (conductorCompleted χ) := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  intro r hr
  obtain ⟨A, R, hA, _, hb⟩ := completed_hasOrderAtMostOne hq hp hne hinv r hr
  let B := ‖Complex.log (q : ℂ)‖ / 2
  have hB : 0 ≤ B := div_nonneg (norm_nonneg _) zero_le_two
  refine
    ⟨B + A, max 1 R, add_pos_of_nonneg_of_pos hB hA, zero_le_one.trans (le_max_left _ _), fun s hs ↦
      ?_⟩
  have hsn : 1 ≤ ‖s‖ := (le_max_left _ _).trans hs
  have hsr : ‖s‖ ≤ ‖s‖ ^ r := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hsn hr.le
  have hpw : ‖(q : ℂ) ^ (s / 2)‖ ≤ Real.exp (B * ‖s‖ ^ r) := by
    rw [Complex.cpow_def_of_ne_zero hq0, Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hn := Complex.re_le_norm (Complex.log (q : ℂ) * (s / 2))
    rw [norm_mul, norm_div,
      show ‖(2 : ℂ)‖ = 2 from Complex.norm_of_nonneg (r := 2) zero_le_two] at hn
    exact
      (hn.trans_eq
            (by
              dsimp only [B]; ring)).trans
        (mul_le_mul_of_nonneg_left hsr hB)
  rw [conductorCompleted, norm_mul]
  calc
    _ ≤ Real.exp (B * ‖s‖ ^ r) * Real.exp (A * ‖s‖ ^ r) :=
      mul_le_mul hpw (hb s ((le_max_right _ _).trans hs)) (norm_nonneg _) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add, add_mul]

/-- On the right half-plane the completed logarithmic derivative splits into
the conductor correction, the even Gamma term, and the twisted arithmetic series. -/
theorem conductor_completed_even_logDeriv {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (he : χ.Even) (hne : χ ≠ 1) {s : ℂ} (hs : 1 < s.re) :
    logDeriv (conductorCompleted χ) s =
      Complex.log (q : ℂ) / 2 + logDeriv Complex.Gammaℝ s -
        LSeries (fun m : ℕ ↦ χ m * (ArithmeticFunction.vonMangoldt m : ℂ)) s := by
  let κ (_ : Fin 1) : ℂ := 0
  let G := General.archimedeanGammaFactor κ
  have hΓ : G = Complex.Gammaℝ := funext RiemannXi.zeta_archimedean_factor
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hκ : ∀ j : Fin 1, -1 < (κ j).re := fun _ ↦ neg_one_lt_zero
  have hG : G s ≠ 0 := General.archimedeanGammaFactor_ne_zero hs hκ
  have hdG : DifferentiableAt ℂ G s := General.differentiableAt_archimedeanGammaFactor hs hκ
  have hL : χ.LFunction s ≠ 0 := by
    intro hz
    have hh := conductor_completed_even_right he hs
    rw [hz, mul_zero] at hh
    have hn :=
      mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hq) : (q : ℂ) ^ (s / 2) ≠ 0)
        (completed_ne_zero_of_one_le_re hne hs.le)
    exact hn hh
  have hRight : ∀ᶠ z in nhds s, 1 < z.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
  have hEq : conductorCompleted χ =ᶠ[nhds s] (fun z ↦ (q : ℂ) ^ (z / 2) * G z * χ.LFunction z) := by
    filter_upwards [hRight] with z hz
    exact conductor_completed_even_right he hz
  have hLog :
    logDeriv (conductorCompleted χ) s =
      logDeriv (fun z ↦ (q : ℂ) ^ (z / 2) * G z * χ.LFunction z) s := by
    simp only [logDeriv_apply, hEq.deriv_eq, hEq.eq_of_nhds]
  rw [hLog,
    General.logDeriv_completedProduct hq hG hL hdG (χ.differentiableAt_LFunction s (Or.inr hne)),
    hΓ, LSeries_mangoldt_eq_neg_logDeriv χ hs, logDeriv_apply, neg_div, sub_eq_add_neg, neg_neg]
  rw [logDeriv_apply]

/-- On the reference line the arithmetic contribution is uniformly bounded,
and the even Gamma contribution grows at most linearly. -/
theorem conductor_completed_reference_bound {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (he : χ.Even) (hne : χ ≠ 1) :
    ∃ A : ℝ,
      0 < A ∧
        ∀ t : ℝ,
          ‖logDeriv (conductorCompleted χ) (((3 : ℝ) : ℂ) + t * Complex.I)‖ ≤ A * (1 + |t|) := by
  let κ (_ : Fin 1) : ℂ := 0
  have hκ : ∀ j, 0 ≤ (κ j).re := fun _ ↦ le_refl 0
  obtain ⟨B, hB, hΓ⟩ := General.exists_gammaFactor_linear_strip κ hκ 3 3 (by norm_num only) le_rfl
  let M := ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (3 : ℝ)
  have hM : 0 ≤ M :=
    tsum_nonneg fun n ↦
      div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  let C := ‖Complex.log (q : ℂ) / 2‖
  have hC : 0 ≤ C := norm_nonneg _
  refine ⟨B + M + C + 1, by linarith only [hB, hM, hC], fun t ↦ ?_⟩
  let s := ((3 : ℝ) : ℂ) + t * Complex.I
  have hs1 : 1 < s.re := by
    norm_num only [s, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
  have hG := hΓ 3 ⟨le_rfl, le_rfl⟩ t
  have hΓeq : General.archimedeanGammaFactor κ = Complex.Gammaℝ :=
    funext RiemannXi.zeta_archimedean_factor
  rw [hΓeq] at hG
  change ‖logDeriv Complex.Gammaℝ s‖ ≤ _ at hG
  let a (m : ℕ) : ℂ := χ m * (ArithmeticFunction.vonMangoldt m : ℂ)
  have hAr : ‖LSeries a s‖ ≤ M := by
    rw [show LSeries a s = -deriv χ.LFunction s / χ.LFunction s from
        LSeries_mangoldt_eq_neg_logDeriv χ hs1]
    exact norm_logDeriv_L_le_mangoldt_tsum χ (by norm_num only : (1 : ℝ) < 3) t
  change ‖logDeriv (conductorCompleted χ) s‖ ≤ _
  rw [conductor_completed_even_logDeriv he hne hs1]
  change ‖Complex.log (q : ℂ) / 2 + logDeriv Complex.Gammaℝ s - LSeries a s‖ ≤ _
  have hsum := norm_add_le (Complex.log (q : ℂ) / 2) (logDeriv Complex.Gammaℝ s)
  have hsub := norm_sub_le (Complex.log (q : ℂ) / 2 + logDeriv Complex.Gammaℝ s) (LSeries a s)
  change
    ‖Complex.log (q : ℂ) / 2 + logDeriv Complex.Gammaℝ s‖ ≤ C + ‖logDeriv Complex.Gammaℝ s‖ at hsum
  nlinarith only [hsum, hsub, hG, hAr, abs_nonneg t, mul_nonneg hM (abs_nonneg t),
    mul_nonneg hC (abs_nonneg t)]

/-- The completed function is nonzero on the closed right half-plane Re s ≥ 1. -/
theorem conductor_completed_ne_zero_right {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hne : χ ≠ 1) {s : ℂ} (hs : 1 ≤ s.re) : conductorCompleted χ s ≠ 0 :=
  mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne q))))
    (completed_ne_zero_of_one_le_re hne hs)

/-- The primitive completion is nonzero at the origin. -/
theorem conductor_completed_ne_zero_origin {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hp : χ.IsPrimitive) (hne : χ ≠ 1) : conductorCompleted χ 0 ≠ 0 :=
  mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne q))))
    (completed_zero_ne_zero_of_primitive hp hne)

/-- Every unit height interval contains a horizontal edge avoiding the zeros
and satisfying the quadratic logarithmic-derivative bound. -/
theorem conductor_completed_good_heights {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (he : χ.Even) (hp : χ.IsPrimitive) (hne : χ ≠ 1) (hinv : χ⁻¹ ≠ 1) :
    ∃ C : ℝ,
      0 < C ∧
        ∀ H : ℝ,
          ∃ T ∈ Set.Icc H (H + 1),
            ∀ s : ℂ,
              s.im = T →
                -1 ≤ s.re →
                s.re ≤ 2 →
                conductorCompleted χ s ≠ 0 ∧
                  ‖logDeriv (conductorCompleted χ) s‖ ≤ C * (|H| + 2) ^ 2 := by
  obtain ⟨A, hA, hb⟩ := conductor_completed_reference_bound he hne
  exact
    General.exists_height_with_quadratic_bound (rootNumber_ne_zero_of_primitive hp)
      (conductor_completed_reflect hp) (fun _ h ↦ conductor_completed_ne_zero_right hne h.le)
      (conductor_completed_differentiable hne) (conductor_completed_ne_zero_origin hp hne)
      (conductor_completed_order hq hp hne hinv) hA hb

private theorem conductor_completed_ne_zero_left {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hp : χ.IsPrimitive) (hne : χ ≠ 1) {s : ℂ} (hs : s.re ≤ 0) : conductorCompleted χ s ≠ 0 := by
  rw [conductor_completed_reflect hp s]
  apply mul_ne_zero (rootNumber_ne_zero_of_primitive hp)
  apply star_ne_zero.mpr
  apply conductor_completed_ne_zero_right hne
  have hRe : (1 - star s).re = 1 - s.re := by
    simp only [Complex.sub_re, Complex.one_re, Complex.star_def, Complex.conj_re]
  rw [hRe]
  linarith only [hs]

/-- The outer-line Mellin integrands of an even primitive completion are integrable. -/
theorem conductor_completed_mellin_integrable {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hEven : χ.Even) (hp : χ.IsPrimitive) (hne : χ ≠ 1)
    (hinv : χ⁻¹ ≠ 1) (g : ℝ → ℂ) (he : Function.Even g) (hc : HasCompactSupport g)
    (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) :
    MeasureTheory.Integrable
        (fun t : ℝ ↦
          logDeriv (conductorCompleted χ) (((2 : ℝ) : ℂ) + t * Complex.I) *
            mellin (General.logarithmicTestWeight g) (((2 : ℝ) : ℂ) + t * Complex.I)) ∧
      MeasureTheory.Integrable
        (fun t : ℝ ↦
          logDeriv (conductorCompleted χ) (((-1 : ℝ) : ℂ) + t * Complex.I) *
            mellin (General.logarithmicTestWeight g) (((-1 : ℝ) : ℂ) + t * Complex.I)) := by
  obtain ⟨A, hA, hb⟩ := conductor_completed_reference_bound hEven hne
  have hV :=
    General.vertical_logDeriv_linear_bound (rootNumber_ne_zero_of_primitive hp)
      (conductor_completed_reflect hp) (fun _ hs ↦ conductor_completed_ne_zero_right hne hs.le)
      (conductor_completed_differentiable hne) (conductor_completed_ne_zero_origin hp hne)
      (conductor_completed_order hq hp hne hinv) hb
  have hRe (σ t : ℝ) : ((σ : ℂ) + t * Complex.I).re = σ := by
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
  have h2 (t : ℝ) : conductorCompleted χ (((2 : ℝ) : ℂ) + t * Complex.I) ≠ 0 :=
    conductor_completed_ne_zero_right hne
      (by
        rw [hRe]; norm_num only)
  have hneg (t : ℝ) : conductorCompleted χ (((-1 : ℝ) : ℂ) + t * Complex.I) ≠ 0 :=
    conductor_completed_ne_zero_left hp hne
      (by
        rw [hRe]; norm_num only)
  have h26 : 0 ≤ 26 * A := mul_nonneg (by norm_num only) hA.le
  exact
    ⟨General.integrable_vertical_logDeriv_mellin (conductor_completed_differentiable hne) 2 (26 * A)
        h26 h2 (fun t ↦ (hV t).1) g he hc hg,
      General.integrable_vertical_logDeriv_mellin (conductor_completed_differentiable hne) (-1)
        (26 * A) h26 hneg (fun t ↦ (hV t).2) g he hc hg⟩

/-- The weighted completed zero sum equals the two reflected right-line Mellin integrals. -/
theorem conductor_completed_smooth_zero_contour {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hEven : χ.Even) (hp : χ.IsPrimitive) (hne : χ ≠ 1)
    (hinv : χ⁻¹ ≠ 1) (g : ℝ → ℂ) (he : Function.Even g) (hc : HasCompactSupport g)
    (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) :
    (∑' ρ : ℂ,
        (analyticOrderNatAt χ.completedLFunction ρ : ℂ) *
          mellin (General.logarithmicTestWeight g) ρ) =
      ((∫ t : ℝ,
            logDeriv (conductorCompleted χ) (((2 : ℝ) : ℂ) + t * Complex.I) *
              mellin (General.logarithmicTestWeight g) (((2 : ℝ) : ℂ) + t * Complex.I)) +
          (∫ t : ℝ,
            star (logDeriv (conductorCompleted χ) (((2 : ℝ) : ℂ) + (-t) * Complex.I)) *
              mellin (General.logarithmicTestWeight g) (((2 : ℝ) : ℂ) + t * Complex.I))) /
        (2 * Real.pi : ℂ) := by
  obtain ⟨hr, hl⟩ := conductor_completed_mellin_integrable hq hEven hp hne hinv g he hc hg
  obtain ⟨C, hC, hb⟩ := conductor_completed_good_heights hq hEven hp hne hinv
  have hε := rootNumber_ne_zero_of_primitive hp
  have hfe := conductor_completed_reflect hp
  have hd := conductor_completed_differentiable hne
  obtain ⟨U, B, hu, hb', ht⟩ :=
    General.exists_goodHeight_mellin_vertical_difference hd
      (conductor_completed_ne_zero_origin hp hne) (conductor_completed_order hq hp hne hinv) hε hfe
      (fun _ hs ↦ conductor_completed_ne_zero_right hne hs.le) hC hb g he hc hg
  have hi :=
    (MeasureTheory.intervalIntegral_tendsto_integral hr hb' hu).sub
      (MeasureTheory.intervalIntegral_tendsto_integral hl hb' hu)
  have hlim := tendsto_nhds_unique ht hi
  rw [General.left_vertical_integral_eq_neg_reflected hε hfe hd g he, sub_neg_eq_add] at hlim
  simp only [conductor_completed_zero_order hne] at hlim
  have hden : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num only) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  apply (eq_div_iff hden).mpr
  exact (mul_comm _ _).trans hlim

/-- The primitive even character explicit formula for smooth even compact tests. -/
theorem dirichlet_smooth_explicit_formula {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hEven : χ.Even) (hp : χ.IsPrimitive) (hne : χ ≠ 1)
    (hinv : χ⁻¹ ≠ 1) (g : ℝ → ℂ) (he : Function.Even g) (hc : HasCompactSupport g)
    (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) :
    let a (n : ℕ) : ℂ := χ n * (ArithmeticFunction.vonMangoldt n : ℂ)
    (∑' ρ : ℂ,
          (analyticOrderNatAt χ.completedLFunction ρ : ℂ) *
            mellin (General.logarithmicTestWeight g) ρ) +
        (∑' n : ℕ,
          (a (n + 1) + star (a (n + 1))) * g (Real.log (n + 1)) / (Real.sqrt (n + 1) : ℂ)) =
      ((Real.log q : ℝ) : ℂ) * g 0 +
        (1 / (2 * Real.pi) : ℝ) • RiemannXi.zetaGammaPair g (1 / 2) := by
  let a (n : ℕ) : ℂ := χ n * (ArithmeticFunction.vonMangoldt n : ℂ)
  let s (t : ℝ) : ℂ := ((2 : ℝ) : ℂ) + t * Complex.I
  let W (t : ℝ) := mellin (General.logarithmicTestWeight g) (s t)
  let c : ℂ := ((Real.log q : ℝ) : ℂ) / 2
  let G (t : ℝ) := logDeriv Complex.Gammaℝ (s t)
  let L (t : ℝ) := logDeriv χ.LFunction (s t)
  have h0 : a 0 = 0 := by simp only [a, ArithmeticFunction.map_zero, Complex.ofReal_zero, mul_zero]
  have hr (t : ℝ) : 1 < (s t).re := by
    norm_num only [s, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, one_lt_two]
  have hs : LSeriesSummable a ((2 : ℝ) : ℂ) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ
      (by norm_num only [Complex.ofReal_re, one_lt_two])
  have hlog (t : ℝ) : L t = -LSeries a (s t) := by
    rw [LSeries_mangoldt_eq_neg_logDeriv χ (hr t), neg_div, neg_neg]
    simp only [L, logDeriv_apply]
  dsimp only
  rw [conductor_completed_smooth_zero_contour hq hEven hp hne hinv g he hc hg,
    General.paired_sqrt_sum_eq_neg_logDeriv_integrals χ.LFunction a h0 g he hc hg 2 hs hlog, ←
    RiemannXi.zeta_gamma_pair_critical g he hc hg]
  simp only [RiemannXi.zetaGammaPair, ← Complex.ofReal_neg]
  have hVol := General.verticalIntegrable_mellin_logarithmicTestWeight g he hc hg 2
  have hE : MeasureTheory.Integrable (fun t ↦ c * W t) := hVol.const_mul c
  let κ (_ : Fin 1) : ℂ := 0
  have hk : ∀ j, 0 ≤ (κ j).re := fun _ ↦ le_refl 0
  have hΓ : General.archimedeanGammaFactor κ = Complex.Gammaℝ :=
    funext RiemannXi.zeta_archimedean_factor
  have hgI :=
    General.integrable_archimedeanGamma_mellin_of_nonneg κ hk 2 (by norm_num only) g he hc hg
  rw [hΓ] at hgI
  have hG : MeasureTheory.Integrable (fun t ↦ G t * W t) := hgI
  have hGd (t : ℝ) : star (G (-t)) = G t := by
    have hh := General.star_reflected_archimedeanGamma_logDeriv κ hk 2 t (by norm_num only)
    have hκ : (fun j ↦ star (κ j)) = κ := by
      funext j; simp only [κ, star_zero]
    rw [hκ, hΓ] at hh
    simpa only [G, s, Complex.ofReal_neg] using hh
  have hCd : star c = c := by
    simp only [c, Complex.star_def, map_div₀, Complex.conj_ofReal, map_ofNat]
  have hC : Complex.log (q : ℂ) / 2 = c := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg q)]
  have hR (t : ℝ) : logDeriv (conductorCompleted χ) (s t) = c + G t + L t := by
    rw [conductor_completed_even_logDeriv hEven hne (hr t), hC, hlog, sub_eq_add_neg]
  obtain ⟨hL, hLd⟩ :=
    General.integrable_paired_logDeriv_mellin_of_LSeries χ.LFunction a 2
      (mellin (General.logarithmicTestWeight g)) hs hVol hlog
  have hEp := General.normalized_integral_paired_conductor_mellin q g he hc hg 2
  change (1 / (2 * Real.pi) : ℝ) • ((∫ t : ℝ, c * W t) + (∫ t : ℝ, star c * W t)) = _ at hEp
  rw [hCd] at hEp
  change
    ((∫ t : ℝ, logDeriv (conductorCompleted χ) (s t) * W t) +
            (∫ t : ℝ, star (logDeriv (conductorCompleted χ) (s (-t))) * W t)) /
          (2 * Real.pi : ℂ) +
        -(1 / (2 * Real.pi) : ℝ) • ((∫ t : ℝ, L t * W t) + (∫ t : ℝ, star (L (-t)) * W t)) =
      ((Real.log q : ℝ) : ℂ) * g 0 +
        (1 / (2 * Real.pi) : ℝ) • ((∫ t : ℝ, G t * W t) + (∫ t : ℝ, star (G (-t)) * W t))
  have hiL : MeasureTheory.Integrable (fun t ↦ L t * W t) := hL
  have hiLd : MeasureTheory.Integrable (fun t ↦ star (L (-t)) * W t) := by
    simpa only [s, L, W, Complex.ofReal_neg] using hLd
  have split (P : ℝ → ℂ) (hP : MeasureTheory.Integrable P) :
    (∫ t : ℝ, c * W t + G t * W t + P t) =
      (∫ t : ℝ, c * W t) + (∫ t : ℝ, G t * W t) + ∫ t : ℝ, P t :=
    (MeasureTheory.integral_add (hE.add hG) hP).trans
      (congrArg (· + ∫ t : ℝ, P t) (MeasureTheory.integral_add hE hG))
  simp only [hR, star_add, hCd, hGd, add_mul]
  rw [split _ hiL, split _ hiLd, ← hEp]
  simp only [Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_one]
  ring

end PseudoPrime.AnalyticNumberTheory.DirichletL
