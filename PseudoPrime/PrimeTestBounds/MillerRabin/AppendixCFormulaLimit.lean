/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.AppendixCCompactKernel
public import PseudoPrime.PrimeTestBounds.MillerRabin.AppendixCUpperErrors
public import PseudoPrime.PrimeTestBounds.MillerRabin.SplineDirichletFormula
import all PseudoPrime.PrimeTestBounds.MillerRabin.AppendixCUpperErrors
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineGammaFourier
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplinePairArithmetic
import all PseudoPrime.PrimeTestBounds.MillerRabin.AppendixCCompactKernel
import all PseudoPrime.PrimeTestBounds.MillerRabin.AppendixCPrimeSum
import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.GammaFactorVerticalGrowth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Extension of the compact explicit formula to the Appendix C tests -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem pair_form_zero_limit {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hRH : AnalyticNumberTheory.GRH.DirichletRiemannHypothesis χ) (hp : χ.IsPrimitive) (hne : χ ≠ 1)
    {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} (he : ∀ n, Function.Even (f n)) (heg : Function.Even g) {K : ℝ}
    (hF : ∀ n t, ‖splineAngularFourier (f n) t‖ ≤ K / (1 / 4 + t ^ 2))
    (ht :
      ∀ t,
        Filter.Tendsto (fun n ↦ splineAngularFourier (f n) t) Filter.atTop
          (nhds (splineAngularFourier g t))) :
    Filter.Tendsto (fun n ↦ splineDirichletMellinZeros χ (f n)) Filter.atTop
      (nhds (splineDirichletMellinZeros χ g)) := by
  let Z := AnalyticNumberTheory.DirichletLFunction.CompletedZero χ
  let γ (ρ : Z) := (ρ : ℂ).im
  let w (ρ : Z) : ℝ := analyticOrderNatAt χ.completedLFunction (ρ : ℂ)
  have hinv := inv_ne_one.mpr hne
  have hs : Summable (fun ρ : Z ↦ w ρ / (1 / 4 + (γ ρ) ^ 2)) := by
    refine
      (AnalyticNumberTheory.DirichletLFunction.summable_zero_invSquare_RH hq hRH hp hne hinv
            (show (1 : ℝ) ≤ 1 from le_rfl)).congr
        ?_
    intro ρ
    have hr :=
      AnalyticNumberTheory.DirichletLFunction.completed_zero_re_eq_half_of_RH hRH hp hinv ρ.property
    have hb : ‖(ρ : ℂ) - ((1 : ℝ) : ℂ)‖ ^ 2 = 1 / 4 + (γ ρ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hr]
      simp only [Complex.ofReal_re, Complex.ofReal_im, sub_zero, γ]
      ring
    rw [hb]
  have h :
    Filter.Tendsto (fun n ↦ ∑' ρ : Z, w ρ * (splineAngularFourier (f n) (γ ρ)).re) Filter.atTop
      (nhds (∑' ρ : Z, w ρ * (splineAngularFourier g (γ ρ)).re)) := by
    refine tendsto_tsum_of_dominated_convergence (hs.mul_left K) ?_ ?_
    · intro ρ
      exact (Complex.continuous_re.continuousAt.tendsto.comp (ht (γ ρ))).const_mul _
    · exact
        Filter.Eventually.of_forall fun n ρ ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
          exact
            (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (hF n (γ ρ)))
                  (Nat.cast_nonneg _)).trans_eq
              (by ring)
  simp only [spline_dirichlet_zero_fourier hRH hp hinv (he _),
    spline_dirichlet_zero_fourier hRH hp hinv heg]
  exact Complex.continuous_ofReal.continuousAt.tendsto.comp h

private theorem pair_form_gamma_eq {g : ℝ → ℝ} (he : Function.Even g) :
    AnalyticNumberTheory.RiemannXi.zetaGammaPair (fun x ↦ (g x : ℂ)) (1 / 2) =
      2 *
        ∫ t : ℝ,
          logDeriv Complex.Gammaℝ (((1 / 2 : ℝ) : ℂ) + Complex.I * t) *
            splineAngularFourier g t := by
  rw [AnalyticNumberTheory.RiemannXi.zeta_gamma_pair_eq_twice]
  simp only [AnalyticNumberTheory.General.mellin_logarithmicTestWeight_criticalLine
        (fun x ↦ (g x : ℂ)) (fun x ↦ congrArg Complex.ofReal (he x)),
    splineAngularFourier]

private theorem pair_form_gamma_limit {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} (he : ∀ n, Function.Even (f n))
    (heg : Function.Even g) (hi : ∀ n, MeasureTheory.Integrable (f n)) {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ n t, ‖splineAngularFourier (f n) t‖ ≤ K / (1 / 4 + t ^ 2))
    (ht :
      ∀ t,
        Filter.Tendsto (fun n ↦ splineAngularFourier (f n) t) Filter.atTop
          (nhds (splineAngularFourier g t))) :
    Filter.Tendsto
      (fun n ↦ AnalyticNumberTheory.RiemannXi.zetaGammaPair (fun x ↦ (f n x : ℂ)) (1 / 2))
      Filter.atTop
      (nhds (AnalyticNumberTheory.RiemannXi.zetaGammaPair (fun x ↦ (g x : ℂ)) (1 / 2))) := by
  let G (t : ℝ) := logDeriv Complex.Gammaℝ (((1 / 2 : ℝ) : ℂ) + Complex.I * t)
  let χ : DirichletCharacter ℂ 1 := 1
  have heq : χ.gammaFactor = Complex.Gammaℝ := funext DirichletCharacter.even_one.gammaFactor_def
  have hc :=
    AnalyticNumberTheory.DirichletLFunction.continuous_gammaLogDeriv_vertical χ (σ := 1 / 2)
      (by norm_num only)
  rw [heq] at hc
  obtain ⟨A, hA, hb⟩ := gamma_half_weight_bound
  simp only [pair_form_gamma_eq (he _), pair_form_gamma_eq heg]
  refine
    Filter.Tendsto.const_mul _
      (MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun t ↦ ((3 * A) * (8 * K)) * (1 + |t|) ^ (-(3 / 2) : ℝ)) (fun n ↦ ?_)
        (integrable_gamma_fourier_majorant.const_mul _) (fun n ↦ ?_) ?_)
  · have hci := Complex.ofRealCLM.integrable_comp (hi n)
    have hcont : Continuous (splineAngularFourier (f n)) :=
      (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂
            hci).comp
        (continuous_id.div_const _)
    exact ((show Continuous G from hc).mul hcont).aestronglyMeasurable
  · exact
      Filter.Eventually.of_forall fun t ↦ by
        rw [norm_mul]
        refine (mul_le_mul (hb t) (hF n t) (norm_nonneg _) (by positivity)).trans ?_
        simpa only [mul_assoc] using
          (mul_le_mul_of_nonneg_left (gamma_fourier_majorize hK t) (by positivity : 0 ≤ 3 * A))
  · exact Filter.Eventually.of_forall fun t ↦ (ht t).const_mul (G t)

private theorem pair_form_arith_limit {q : ℕ} (χ : DirichletCharacter ℂ q) {f : ℕ → ℝ → ℝ}
    {g : ℝ → ℝ} {C : ℝ} (hb : ∀ n x, |f n x| ≤ C * Real.exp (-(5 / 8 : ℝ) * |x|))
    (ht : ∀ x, Filter.Tendsto (fun n ↦ f n x) Filter.atTop (nhds (g x))) :
    let a (m : ℕ) := χ m * (ArithmeticFunction.vonMangoldt m : ℂ)
    Filter.Tendsto (fun n ↦ splinePairedArithmetic a (f n)) Filter.atTop
      (nhds (splinePairedArithmetic a g)) := by
  let a (m : ℕ) := χ m * (ArithmeticFunction.vonMangoldt m : ℂ)
  have hs : Summable (fun j : ℕ ↦ (2 * C) * logTailTerm (1 / 8) (j + 1)) :=
    ((summable_nat_add_iff 1).mpr (log_tail_summable (by norm_num only : (0 : ℝ) < 1 / 8))).mul_left
      _
  dsimp only
  unfold splinePairedArithmetic
  refine tendsto_tsum_of_dominated_convergence hs ?_ ?_
  · intro j
    exact
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp (ht (Real.log (j + 1)))).const_mul
            _).div_const
        _
  · exact
      Filter.Eventually.of_forall fun n j ↦ by
        let m : ℕ := j + 1
        have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos j)
        have hlog : 0 ≤ Real.log m := Real.log_natCast_nonneg _
        have ha : ‖a m‖ ≤ Real.log m := by
          dsimp only [a]
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          exact
            (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg
                  (DirichletCharacter.norm_le_one χ _)).trans
              ArithmeticFunction.vonMangoldt_le_log
        have haa : ‖a m + star (a m)‖ ≤ 2 * Real.log m := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_star, two_mul]
          exact add_le_add ha ha
        rw [← Nat.cast_succ]
        change
          ‖(a m + star (a m)) * (f n (Real.log m) : ℂ) / (√(m : ℝ) : ℂ)‖ ≤
            (2 * C) * logTailTerm (1 / 8) m
        rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs (f n (Real.log m)), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        refine
          (div_le_div_of_nonneg_right
                (mul_le_mul haa ((hb n _).trans_eq (by rw [abs_of_nonneg hlog])) (abs_nonneg _)
                  (by positivity))
                (Real.sqrt_nonneg _)).trans_eq
            ?_
        unfold logTailTerm
        rw [show
            2 * Real.log m * (C * Real.exp (-(5 / 8) * Real.log m)) =
              (2 * C) * Real.log m * Real.exp (-(5 / 8) * Real.log m)
            by ring,
          mul_div_assoc, Real.sqrt_eq_rpow,
          show -(5 / 8 : ℝ) * Real.log m = Real.log m * -(5 / 8) by ring, ← Real.rpow_def_of_pos hm,
          ← Real.rpow_sub hm, show -(5 / 8 : ℝ) - 1 / 2 = -(1 / 8) - 1 by norm_num only]
        exact mul_assoc _ _ _

private theorem pair_formula_of_compact_limit {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hRH : AnalyticNumberTheory.GRH.DirichletRiemannHypothesis χ)
    (hEven : χ.Even) (hp : χ.IsPrimitive) (hne : χ ≠ 1) {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hreg : ∀ n, Continuous (f n) ∧ Function.Even (f n) ∧ HasCompactSupport (f n))
    (heg : Function.Even g) {C K : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hb : ∀ n x, |f n x| ≤ C * Real.exp (-(5 / 8 : ℝ) * |x|))
    (hF : ∀ n t, ‖splineAngularFourier (f n) t‖ ≤ K / (1 / 4 + t ^ 2))
    (ht : ∀ x, Filter.Tendsto (fun n ↦ f n x) Filter.atTop (nhds (g x)))
    (hTF :
      ∀ t,
        Filter.Tendsto (fun n ↦ splineAngularFourier (f n) t) Filter.atTop
          (nhds (splineAngularFourier g t))) :
    splineDirichletMellinZeros χ g +
        splinePairedArithmetic (fun m ↦ χ m * (ArithmeticFunction.vonMangoldt m : ℂ)) g =
      ((Real.log q : ℝ) : ℂ) * (g 0 : ℂ) +
        (1 / (2 * Real.pi) : ℝ) •
          AnalyticNumberTheory.RiemannXi.zetaGammaPair (fun x ↦ (g x : ℂ)) (1 / 2) := by
  let a (m : ℕ) := χ m * (ArithmeticFunction.vonMangoldt m : ℂ)
  have he (n : ℕ) := (hreg n).2.1
  have hi (n : ℕ) : MeasureTheory.Integrable (f n) :=
    (hreg n).1.integrable_of_hasCompactSupport (hreg n).2.2
  have hCompact (n : ℕ) :
    splineDirichletMellinZeros χ (f n) + splinePairedArithmetic a (f n) =
      ((Real.log q : ℝ) : ℂ) * (f n 0 : ℂ) +
        (1 / (2 * Real.pi) : ℝ) •
          AnalyticNumberTheory.RiemannXi.zetaGammaPair (fun x ↦ (f n x : ℂ)) (1 / 2) := by
    obtain ⟨R, hR⟩ :=
      (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp (hreg n).2.2.isCompact.isBounded
    have hz (x : ℝ) (hx : R < |x|) : f n x = 0 := by
      apply Function.notMem_support.mp
      intro hf
      have hmem := Metric.mem_closedBall.mp (hR (subset_closure hf))
      rw [Real.dist_eq, sub_zero] at hmem
      exact hx.not_ge hmem
    have hbound (x : ℝ) : |f n x| ≤ C :=
      (hb n x).trans
        (mul_le_of_le_one_right hC
          (Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (by norm_num only) (abs_nonneg _))))
    exact
      spline_dirichlet_explicit_formula hq hRH hEven hp hne (inv_ne_one.mpr hne) (he n) (hreg n).1
        (hi n) (hreg n).2.2 hz hbound hK (hF n)
  have hl := (pair_form_zero_limit hq hRH hp hne he heg hF hTF).add (pair_form_arith_limit χ hb ht)
  have h0 := Complex.continuous_ofReal.continuousAt.tendsto.comp (ht 0)
  have hr :=
    (h0.const_mul ((Real.log q : ℝ) : ℂ)).add
      ((pair_form_gamma_limit he heg hi hK hF hTF).const_smul (1 / (2 * Real.pi) : ℝ))
  exact tendsto_nhds_unique hl (hr.congr' (Filter.Eventually.of_forall fun n ↦ (hCompact n).symm))

private theorem pair_formula_weak_decay {c t : ℝ} (hc : 0 ≤ c) :
    c / (1 + t ^ 2) ^ 2 ≤ c / (1 / 4 + t ^ 2) :=
  div_le_div_of_nonneg_left hc (by positivity) (by nlinarith only [sq_nonneg t, sq_nonneg (t ^ 2)])

/-- The primitive even character explicit formula holds for the two
Appendix C tests. Compact compensated differences converge with a
common spatial exponential bound and a common Fourier majorant. -/
theorem pair_dirichlet_explicit_formula {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hRH : AnalyticNumberTheory.GRH.DirichletRiemannHypothesis χ) (hEven : χ.Even)
    (hp : χ.IsPrimitive) (hne : χ ≠ 1) (S : ℝ) :
    ∀ g ∈ ({pairSignedTest S, pairKernelCorrelation} : Set (ℝ → ℝ)),
      splineDirichletMellinZeros χ g +
          splinePairedArithmetic (fun m ↦ χ m * (ArithmeticFunction.vonMangoldt m : ℂ)) g =
        ((Real.log q : ℝ) : ℂ) * (g 0 : ℂ) +
          (1 / (2 * Real.pi) : ℝ) •
            AnalyticNumberTheory.RiemannXi.zetaGammaPair (fun x ↦ (g x : ℂ)) (1 / 2) := by
  let R (n : ℕ) : ℝ := (n : ℝ) + 1
  have hR (n : ℕ) : 0 < R n := by
    unfold R; positivity
  have hK : 0 ≤ (1024 * 25000 : ℝ) ^ 2 := sq_nonneg _
  intro g hg
  rcases (Set.mem_insert_iff.mp hg) with hg | hg
  · subst g
    apply
      pair_formula_of_compact_limit hq hRH hEven hp hne
        (fun n ↦ pair_compact_signed_regular (hR n) S) (pair_signed_test_regular S).2.1
        (show 0 ≤ (16 * (1024 * 25000 : ℝ) ^ 2) * Real.exp ((5 / 8 : ℝ) * |S|) by positivity) hK
    · exact fun n x ↦ (pair_compact_tests_decay (hR n).le S x).2
    · intro n t
      have h := (pair_compact_tests_fourier_le (hR n) S t).2
      rw [div_pow] at h
      exact h.trans (pair_formula_weak_decay hK)
    · exact pair_compact_signed_tendsto S
    · exact fun t ↦ (pair_compact_tests_fourier_tendsto S t).2
  · have hg' := Set.mem_singleton_iff.mp hg
    subst g
    apply
      pair_formula_of_compact_limit hq hRH hEven hp hne
        (fun n ↦ pair_compact_correlation_regular (hR n)) pair_correlation_regular.2.1
        (show 0 ≤ (16 * (1024 * 25000 : ℝ) ^ 2) by positivity) hK
    · exact fun n x ↦ (pair_compact_tests_decay (hR n).le S x).1
    · intro n t
      have h := (pair_compact_tests_fourier_le (hR n) S t).1
      rw [div_pow] at h
      exact h.trans (pair_formula_weak_decay hK)
    · exact pair_compact_correlation_tendsto
    · exact fun t ↦ (pair_compact_tests_fourier_tendsto S t).1

/-- The pair-character prime sum satisfies the Appendix C upper bound
at the quadratic logarithmic cutoff used by the cofactor argument. -/
theorem pair_dirichlet_cutoff_upper {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hRH : AnalyticNumberTheory.GRH.DirichletRiemannHypothesis χ) (he : χ.Even) (hp : χ.IsPrimitive)
    (hne : χ ≠ 1) {c L : ℝ} (hc : 1 / 4 ≤ c) (hL : (10 : ℝ) ^ 18 ≤ L) (hd : Real.log q ≤ L) :
    pairPrimeSum (c * L ^ 2) (fun m ↦ (χ m).re) ≤
      (pairKernelMass : ℝ) * Real.log q + 50000000000 := by
  have ⟨hX, hS⟩ := pair_cutoff_height hc hL
  have hsq : (L / 2) ^ 2 ≤ c * L ^ 2 := by
    rw [show (L / 2) ^ 2 = (1 / 4 : ℝ) * L ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right hc (sq_nonneg L)
  have hroot := Real.le_sqrt_of_sq_le hsq
  have heq : √(c * L ^ 2) = Real.exp (Real.log (c * L ^ 2) / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (zero_lt_one.trans_le hX)]
    congr 1
    ring
  apply
    pair_dirichlet_prime_upper hq hRH hp hne hS ?_
      (pair_dirichlet_explicit_formula hq hRH he hp hne _)
  rw [← heq]
  linarith only [hd, hroot]

end PseudoPrime.PrimeTestBounds.MillerRabin
