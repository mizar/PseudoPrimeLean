/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.MellinTransform
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.LSeries.SumCoeff
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TrivialZeros

/-! # The Chebyshev error criterion for the Riemann hypothesis -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- A square-root error bound for Chebyshev's psi with two logarithms implies a
power bound of exponent (1/2 + ε) for every positive (ε). This supplies the
decay margin for the Mellin integral at each point of the right half-plane. -/
private theorem psiError_isBigO {C X₀ ε : ℝ} (hε : 0 < ε)
    (h : ∀ x ≥ X₀, |Chebyshev.psi x - x| ≤ C * Real.sqrt x * Real.log x ^ 2) :
    Asymptotics.IsBigO Filter.atTop (fun x ↦ Chebyshev.psi x - x) (fun x ↦ x ^ (1 / 2 + ε)) := by
  have hlog := (isLittleO_log_rpow_atTop (half_pos hε)).isBigO
  have hroot : Asymptotics.IsBigO Filter.atTop Real.sqrt Real.sqrt :=
    Asymptotics.isBigO_of_le _ (fun _ ↦ le_rfl)
  have hlogs := hroot.mul (hlog.mul hlog)
  have hψ :
    Asymptotics.IsBigO Filter.atTop (fun x ↦ Chebyshev.psi x - x)
      (fun x ↦ Real.sqrt x * (Real.log x * Real.log x)) := by
    apply Asymptotics.IsBigO.of_bound C
    exact
      (Filter.eventually_ge_atTop X₀).mono fun x hx ↦ by
        rw [Real.norm_eq_abs,
          Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg x) (mul_self_nonneg _)), ← pow_two, ←
          mul_assoc]
        exact h x hx
  refine (hψ.trans hlogs).congr' (Filter.EventuallyEq.rfl) ?_
  exact
    (Filter.eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ by
      dsimp only
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx (ε / 2) (ε / 2), ← Real.rpow_add hx]
      congr 1
      ring

/-- A zero-free right half-plane beyond the critical line implies RH. A
nontrivial zero left of the critical line is reflected by the functional
equation to a zero in the excluded half-plane. -/
theorem riemannHypothesis_of_halfPlane_nonzero
    (hnz : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0) : RiemannHypothesis := by
  intro s hz ht h₁
  have hs₀ : 0 ≤ s.re := le_of_not_gt fun hs ↦ ht (exists_neg_even_of_zeta_zero_re_neg hs hz)
  have hsne : s ≠ 0 := fun he ↦ by
    rw [he, riemannZeta_zero] at hz
    exact (div_ne_zero (neg_ne_zero.mpr one_ne_zero) (two_ne_zero : (2 : ℂ) ≠ 0)) hz
  have hhalf : s.re ≤ 1 / 2 := le_of_not_gt fun hs ↦ hnz s hs h₁ hz
  refine le_antisymm hhalf (le_of_not_gt fun hs ↦ ?_)
  have hp : ∀ n : ℕ, s ≠ -(n : ℂ) := fun n he ↦ by
    have hre := congrArg Complex.re he
    rw [Complex.neg_re, Complex.natCast_re] at hre
    have hn : n = 0 :=
      Nat.cast_eq_zero.mp (le_antisymm (by linarith only [hs₀, hre]) (Nat.cast_nonneg (α := ℝ) n))
    exact hsne (by simpa only [hn, Nat.cast_zero, neg_zero] using he)
  have hr : 1 / 2 < (1 - s).re := by
    rw [Complex.sub_re, Complex.one_re]
    linarith only [hs]
  have hne : 1 - s ≠ 1 := fun he ↦ hsne (sub_eq_self.mp he)
  apply hnz (1 - s) hr hne
  rw [riemannZeta_one_sub hp h₁, hz, mul_zero]

/-- The Mellin input is the Chebyshev error on `(1, ∞)`, extended by zero.
The cutoff lets us use the Mellin transform on the positive real axis. -/
private noncomputable def psiErrorCut (x : ℝ) : ℂ :=
  (Set.Ioi (1 : ℝ)).indicator (fun t : ℝ ↦ ((Chebyshev.psi t - t : ℝ) : ℂ)) x

/-- The cutoff Chebyshev error grows at most linearly. This global bound
supplies the local integrability needed for its Mellin transform. -/
private theorem norm_psiErrorCut_le (x : ℝ) : ‖psiErrorCut x‖ ≤ (Real.log 4 + 5) * |x| := by
  by_cases hx : 1 < x
  · have hx₀ : 0 ≤ x := (lt_trans zero_lt_one hx).le
    rw [psiErrorCut, Set.indicator_of_mem hx, Complex.norm_real, abs_of_nonneg hx₀]
    calc
      |Chebyshev.psi x - x| ≤ Chebyshev.psi x + x := by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (Chebyshev.psi_nonneg x),
          abs_of_nonneg hx₀] using (norm_sub_le (Chebyshev.psi x) x)
      _ ≤ (Real.log 4 + 5) * x := by linarith only [Chebyshev.psi_le_const_mul_self hx₀]
  · rw [psiErrorCut, Set.indicator_of_notMem hx, norm_zero]
    have hfour : (1 : ℝ) ≤ 4 := by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le 3))
    exact mul_nonneg (add_nonneg (Real.log_nonneg hfour) (Nat.cast_nonneg 5)) (abs_nonneg _)

/-- Measurability follows from the monotonicity of psi. The linear bound on
the cutoff error makes it locally integrable on the positive real axis. -/
private theorem psiErrorCut_locallyIntegrable :
    MeasureTheory.LocallyIntegrableOn psiErrorCut (Set.Ioi 0) MeasureTheory.volume := by
  have hm : Measurable psiErrorCut :=
    (Complex.continuous_ofReal.measurable.comp
          (Chebyshev.psi_mono.measurable.sub measurable_id)).indicator
      measurableSet_Ioi
  have hg : Continuous (fun x : ℝ ↦ (Real.log 4 + 5) * |x|) :=
    continuous_const.mul continuous_id.abs
  refine (hg.locallyIntegrable.locallyIntegrableOn (Set.Ioi 0)).mono hm.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun x ↦ le_trans (norm_psiErrorCut_le x) (Real.le_norm_self _)

/-- The cutoff preserves the asymptotic power bound from the Chebyshev
error and vanishes in a neighborhood of zero. These estimates give a
Mellin transform at every exponent with real part below `-1/2`. -/
private theorem psiErrorCut_isBigO {C X₀ ε : ℝ} (hε : 0 < ε)
    (h : ∀ x ≥ X₀, |Chebyshev.psi x - x| ≤ C * Real.sqrt x * Real.log x ^ 2) :
    Asymptotics.IsBigO Filter.atTop psiErrorCut (fun x ↦ x ^ (1 / 2 + ε)) := by
  apply Asymptotics.IsBigO.of_norm_left
  refine (psiError_isBigO hε h).norm_left.congr' ?_ Filter.EventuallyEq.rfl
  exact
    (Filter.eventually_gt_atTop (1 : ℝ)).mono fun x hx ↦ by
      change ‖Chebyshev.psi x - x‖ = ‖psiErrorCut x‖
      rw [psiErrorCut, Set.indicator_of_mem hx, Complex.norm_real]

/-- The cutoff kills the integrand near zero, giving every power bound
there. This is the lower-end hypothesis of the Mellin differentiability API. -/
private theorem psiErrorCut_isBigO_zero (b : ℝ) :
    Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0)) psiErrorCut (fun x ↦ x ^ (-b)) := by
  apply Asymptotics.IsBigO.of_bound 0
  have hn : ∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Ioi 0), x < 1 :=
    (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  exact
    hn.mono fun x hx ↦ by
      rw [psiErrorCut, Set.indicator_of_notMem (not_lt_of_ge hx.le), norm_zero, zero_mul]

/-- The cutoff error has a convergent, differentiable Mellin transform at
`-s` when `1/2 < s.re`. Choose the power bound strictly between the
critical line and the real part of the current point. -/
private theorem psiErrorCut_mellin {C X₀ : ℝ}
    (h : ∀ x ≥ X₀, |Chebyshev.psi x - x| ≤ C * Real.sqrt x * Real.log x ^ 2) {s : ℂ}
    (hs : 1 / 2 < s.re) :
    MellinConvergent psiErrorCut (-s) ∧ DifferentiableAt ℂ (mellin psiErrorCut) (-s) := by
  obtain ⟨b, hb, hbs⟩ := exists_between hs
  have hbig := psiErrorCut_isBigO (sub_pos.mpr hb) h
  have hb_eq : 1 / 2 + (b - 1 / 2) = b := by ring
  rw [hb_eq] at hbig
  have htop : (-s).re < -b := by
    rw [Complex.neg_re]; exact neg_lt_neg hbs
  have hbot : (-s).re - 1 < (-s).re := sub_lt_self _ zero_lt_one
  have hbig' : Asymptotics.IsBigO Filter.atTop psiErrorCut (fun x ↦ x ^ (-(-b))) := by
    simpa only [neg_neg] using hbig
  exact
    ⟨mellinConvergent_of_isBigO_rpow psiErrorCut_locallyIntegrable hbig' htop
        (psiErrorCut_isBigO_zero _) hbot,
      mellin_differentiableAt_of_isBigO_rpow psiErrorCut_locallyIntegrable hbig' htop
        (psiErrorCut_isBigO_zero _) hbot⟩

/-- Moving the cutoff into the integration domain gives the usual
Chebyshev error integrand with exponent `-(s+1)`. -/
private theorem psiErrorCut_kernel (s : ℂ) :
    (fun t : ℝ ↦ (t : ℂ) ^ (-s - 1) • psiErrorCut t) =
      (Set.Ioi (1 : ℝ)).indicator
        (fun t : ℝ ↦ ((Chebyshev.psi t : ℂ) - (t : ℂ)) * (t : ℂ) ^ (-(s + 1))) := by
  funext t
  by_cases ht : 1 < t
  · have he : -s - 1 = -(s + 1) := by ring
    rw [psiErrorCut, Set.indicator_of_mem ht, Set.indicator_of_mem ht, smul_eq_mul,
      Complex.ofReal_sub, he, mul_comm]
  · rw [psiErrorCut, Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, smul_zero]

/-- The Mellin transform from the positive axis equals the error integral
from one, with the cutoff removed from the integrand. -/
private theorem mellin_psiErrorCut_eq (s : ℂ) :
    mellin psiErrorCut (-s) =
      ∫ t in Set.Ioi (1 : ℝ), ((Chebyshev.psi t : ℂ) - (t : ℂ)) * (t : ℂ) ^ (-(s + 1)) := by
  rw [mellin, psiErrorCut_kernel, MeasureTheory.setIntegral_indicator measurableSet_Ioi,
    Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi zero_le_one)]

/-- Absolute integrability of the error kernel on the interval from one
follows from Mellin convergence and the cutoff identity. -/
private theorem integrableOn_psiError_kernel {s : ℂ} (h : MellinConvergent psiErrorCut (-s)) :
    MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ ((Chebyshev.psi t : ℂ) - (t : ℂ)) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi 1) := by
  rw [MellinConvergent, psiErrorCut_kernel,
    MeasureTheory.integrableOn_indicator_iff measurableSet_Ioi.nullMeasurableSet,
    Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi zero_le_one)] at h
  exact h

/-- On the half-plane of Dirichlet-series convergence, partial summation
expresses the von Mangoldt series in terms of the Chebyshev function. -/
private theorem vonMangoldt_LSeries_eq {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) s =
      s * ∫ t in Set.Ioi (1 : ℝ), (Chebyshev.psi t : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  have hO :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k)
      (fun n ↦ (n : ℝ) ^ (1 : ℝ)) := by
    apply Asymptotics.isBigO_of_le' (c := Real.log 4 + 4)
    intro n
    have he : Chebyshev.psi (n : ℝ) = ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k := by
      rw [Chebyshev.psi, Nat.floor_natCast, ← Finset.Icc_add_one_left_eq_Ioc, zero_add]
    rw [← he, Real.norm_of_nonneg (Chebyshev.psi_nonneg _), Real.rpow_one,
      Real.norm_of_nonneg (Nat.cast_nonneg n)]
    exact Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg n)
  rw [LSeries_eq_mul_integral_of_nonneg ArithmeticFunction.vonMangoldt zero_le_one hs hO
      (fun _ ↦ ArithmeticFunction.vonMangoldt_nonneg)]
  congr 1
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
  intro t _
  change
    (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (ArithmeticFunction.vonMangoldt k : ℂ)) * (t : ℂ) ^ (-(s + 1)) =
      (Chebyshev.psi t : ℂ) * (t : ℂ) ^ (-(s + 1))
  rw [Chebyshev.psi, ← Finset.Icc_add_one_left_eq_Ioc, zero_add, Complex.ofReal_sum]

/-- The contribution of the linear main term in partial summation is the
integrable kernel `t^(-s)` on the interval from one. -/
private theorem psi_linear_kernel {s : ℂ} {t : ℝ} (ht : 1 < t) :
    (t : ℂ) * (t : ℂ) ^ (-(s + 1)) = (t : ℂ) ^ (-s) := by
  have hne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (lt_trans zero_lt_one ht).ne'
  calc
    _ = (t : ℂ) ^ (1 : ℂ) * (t : ℂ) ^ (-(s + 1)) := by rw [Complex.cpow_one]
    _ = (t : ℂ) ^ (-s) := by
      rw [← Complex.cpow_add _ _ hne]; congr 1; ring

/-- Subtract the linear main term from the partial summation formula to
continue the pole-subtracted zeta logarithmic derivative. -/
private theorem vonMangoldt_LSeries_mellin {s : ℂ} (hs : 1 < s.re)
    (h : MellinConvergent psiErrorCut (-s)) :
    LSeries (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) s =
      s * mellin psiErrorCut (-s) + s / (s - 1) := by
  have hneg : (-s).re < -1 := by
    rw [Complex.neg_re]; exact neg_lt_neg hs
  have hlin := integrableOn_Ioi_cpow_of_lt hneg (c := (1 : ℝ)) zero_lt_one
  have heq : (∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-s)) = (s - 1)⁻¹ := by
    rw [integral_Ioi_cpow_of_lt hneg zero_lt_one, Complex.ofReal_one, Complex.one_cpow,
      div_eq_mul_inv, neg_one_mul, ← inv_neg]
    congr 1
    ring
  rw [vonMangoldt_LSeries_eq hs, mellin_psiErrorCut_eq, div_eq_mul_inv, ← mul_add, ← heq, ←
    MeasureTheory.integral_add (integrableOn_psiError_kernel h) hlin]
  congr 1
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  change
    (Chebyshev.psi t : ℂ) * (t : ℂ) ^ (-(s + 1)) =
      ((Chebyshev.psi t : ℂ) - t) * (t : ℂ) ^ (-(s + 1)) + (t : ℂ) ^ (-s)
  rw [← psi_linear_kernel (s := s) ht, ← add_mul, sub_add_cancel]

/-- Away from one, the entire pole-removed zeta function is the
product of zeta with its linear pole factor. -/
private theorem zeta₁_eq_mul {s : ℂ} (hs : s ≠ 1) : riemannZeta₁ s = (s - 1) * riemannZeta s := by
  rw [riemannZeta_eq_inv_sub_mul hs, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hs), one_mul]

/-- The coefficient of the differential equation for pole-removed zeta
is expressed using the Mellin transform of the Chebyshev error. -/
private noncomputable def psiErrorFactor (s : ℂ) : ℂ :=
  -1 - s * mellin psiErrorCut (-s)

/-- On the half-plane of absolute convergence, the Euler-product
logarithmic derivative gives the differential equation for pole-removed zeta. -/
private theorem deriv_zeta₁_eq_of_one_lt {s : ℂ} (hs : 1 < s.re)
    (h : MellinConvergent psiErrorCut (-s)) :
    deriv riemannZeta₁ s = psiErrorFactor s * riemannZeta₁ s := by
  have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hne (z : ℂ) (hz : 1 < z.re) : z ≠ 1 := fun he ↦ by
    rw [he, Complex.one_re] at hz
    exact (lt_irrefl _ hz)
  have heq : riemannZeta₁ =ᶠ[nhds s] (fun z ↦ (z - 1) * riemannZeta z) :=
    Filter.eventually_of_mem (hopen.mem_nhds hs) fun z hz ↦ zeta₁_eq_mul (hne z hz)
  have hderiv :=
    ((hasDerivAt_id s).sub_const (1 : ℂ)).mul (differentiableAt_riemannZeta (hne s hs)).hasDerivAt
  have hlog := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
  rw [vonMangoldt_LSeries_mellin hs h] at hlog
  have hlog' := (eq_div_iff (riemannZeta_ne_zero_of_one_lt_re hs)).mp hlog
  have hcancel : (s - 1) * (s / (s - 1)) = s := by
    rw [mul_comm, div_mul_cancel₀ _ (sub_ne_zero.mpr (hne s hs))]
  calc
    deriv riemannZeta₁ s = riemannZeta s + (s - 1) * deriv riemannZeta s := by
      rw [heq.deriv_eq]
      change
        deriv ((fun z : ℂ ↦ z - 1) * riemannZeta) s = riemannZeta s + (s - 1) * deriv riemannZeta s
      simpa only [one_mul, id_eq] using hderiv.deriv
    _ = riemannZeta s - (s - 1) * ((s * mellin psiErrorCut (-s) + s / (s - 1)) * riemannZeta s) :=
      by
      rw [hlog']
      ring
    _ = psiErrorFactor s * riemannZeta₁ s := by
      rw [zeta₁_eq_mul (hne s hs), psiErrorFactor, ← mul_assoc (s - 1), mul_add, hcancel]
      ring

/-- The Mellin coefficient is holomorphic to the right of the critical
line since it is formed from the differentiable Mellin transform. -/
private theorem psiErrorFactor_analytic {C X₀ : ℝ}
    (h : ∀ x ≥ X₀, |Chebyshev.psi x - x| ≤ C * Real.sqrt x * Real.log x ^ 2) :
    AnalyticOnNhd ℂ psiErrorFactor {s : ℂ | 1 / 2 < s.re} := by
  apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const Complex.continuous_re)
  intro s hs
  have hm := (psiErrorCut_mellin h hs).2.comp s differentiableAt_id.neg
  exact
    ((differentiableAt_const (c := (-1 : ℂ))).sub
        (differentiableAt_id.mul hm)).differentiableWithinAt

/-- The identity principle extends the differential equation to the
whole open half-plane to the right of the critical line. -/
private theorem deriv_zeta₁_eq {C X₀ : ℝ}
    (h : ∀ x ≥ X₀, |Chebyshev.psi x - x| ≤ C * Real.sqrt x * Real.log x ^ 2) :
    Set.EqOn (deriv riemannZeta₁) (fun z ↦ psiErrorFactor z * riemannZeta₁ z)
      {s : ℂ | 1 / 2 < s.re} := by
  have hf : AnalyticOnNhd ℂ (deriv riemannZeta₁) {s : ℂ | 1 / 2 < s.re} := fun s _ ↦
    (differentiable_riemannZeta₁.analyticAt s).deriv
  have hg : AnalyticOnNhd ℂ (fun z ↦ psiErrorFactor z * riemannZeta₁ z) {s : ℂ | 1 / 2 < s.re} :=
    (psiErrorFactor_analytic h).mul (fun s _ ↦ differentiable_riemannZeta₁.analyticAt s)
  have hc := (convex_halfSpace_gt Complex.reCLM.toLinearMap.isLinear (1 / 2)).isPreconnected
  have htwo : 1 < (Complex.ofReal 2).re := by
    rw [Complex.ofReal_re]
    exact_mod_cast (Nat.lt_succ_self 1)
  have hhalf : (1 / 2 : ℝ) < 1 := by linarith only [(zero_lt_one : (0 : ℝ) < 1)]
  have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have htwo_mem : Complex.ofReal 2 ∈ {z : ℂ | 1 < z.re} := htwo
  exact
    hf.eqOn_of_preconnected_of_eventuallyEq hg hc (hhalf.trans htwo)
      (Filter.eventually_of_mem (hopen.mem_nhds htwo_mem) fun s hs ↦
        deriv_zeta₁_eq_of_one_lt hs (psiErrorCut_mellin h (hhalf.trans hs)).1)

/-- An entire pole-removed zeta function has finite vanishing order at
every point, since it takes the value one at `s = 1`. -/
private theorem analyticOrderAt_zeta₁_ne_top (s : ℂ) : analyticOrderAt riemannZeta₁ s ≠ ⊤ := by
  have hf : AnalyticOnNhd ℂ riemannZeta₁ Set.univ := fun z _ ↦
    differentiable_riemannZeta₁.analyticAt z
  intro he
  have heq :=
    hf.eq_of_eventuallyEq (g := fun _ ↦ 0) (fun _ _ ↦ analyticAt_const)
      (analyticOrderAt_eq_top.mp he)
  exact one_ne_zero (riemannZeta₁_one.symm.trans (congrFun heq 1))

/-- A holomorphic first order differential equation rules out zeros
of the nonzero solution: at a zero its derivative has strictly smaller
vanishing order, whereas the product on the right cannot have smaller order. -/
private theorem zeta₁_ne_zero_of_psiError {C X₀ : ℝ}
    (h : ∀ x ≥ X₀, |Chebyshev.psi x - x| ≤ C * Real.sqrt x * Real.log x ^ 2) {s : ℂ}
    (hs : 1 / 2 < s.re) : riemannZeta₁ s ≠ 0 := by
  intro hz
  have ha := differentiable_riemannZeta₁.analyticAt s
  have hopen : IsOpen {s : ℂ | 1 / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have he := Filter.eventually_of_mem (hopen.mem_nhds hs) (fun _ hz ↦ deriv_zeta₁_eq h hz)
  have hord := analyticOrderAt_congr he
  change _ = analyticOrderAt (psiErrorFactor * riemannZeta₁) s at hord
  rw [analyticOrderAt_mul (psiErrorFactor_analytic h s hs) ha] at hord
  have hle : analyticOrderAt riemannZeta₁ s ≤ analyticOrderAt (deriv riemannZeta₁) s := by
    rw [hord]
    exact le_add_left (le_refl _)
  have hdec := ha.analyticOrderAt_deriv_add_one
  rw [hz] at hdec
  simp only [sub_zero] at hdec
  have hlt :=
    ENat.add_lt_add_of_le_of_lt (analyticOrderAt_zeta₁_ne_top s) hle (zero_lt_one : (0 : ENat) < 1)
  rw [add_zero, hdec] at hlt
  exact lt_irrefl _ hlt

/-- If Chebyshev's psi has eventual error bounded by `C * √x * log x ^ 2`
for a positive constant `C`, then the Riemann hypothesis holds. The
Chebyshev error gives a holomorphic Mellin coefficient for the differential
equation of pole-removed zeta to the right of the critical line. The
differential equation excludes zeros there, and reflection yields RH. -/
theorem riemannHypothesis_of_psiError
    (h :
      ∃ C : ℝ,
        0 < C ∧ ∃ X₀ : ℝ, ∀ x ≥ X₀, |Chebyshev.psi x - x| ≤ C * Real.sqrt x * Real.log x ^ 2) :
    RiemannHypothesis := by
  obtain ⟨C, _, X₀, hbound⟩ := h
  refine riemannHypothesis_of_halfPlane_nonzero fun s hs h₁ hz ↦ ?_
  exact zeta₁_ne_zero_of_psiError hbound hs (by rw [zeta₁_eq_mul h₁, hz, mul_zero])

/-- If the Chebyshev error is bounded by `C * √x * log x ^ 2` for all real `x ≥ X₀`,
its Mellin integral from one converges absolutely at `-s` for `1/2 < s.re` and equals
`(-1 - logDeriv riemannZeta₁ s) / s`. Divide the continued differential equation by
the nonvanishing regularized zeta function. This also covers `s = 1` and supplies
the transform for integration on vertical lines. -/
theorem psi_error_mellin {C X₀ : ℝ}
    (h : ∀ x ≥ X₀, |Chebyshev.psi x - x| ≤ C * Real.sqrt x * Real.log x ^ 2) {s : ℂ}
    (hs : 1 / 2 < s.re) :
    MeasureTheory.IntegrableOn
        (fun t : ℝ ↦ ((Chebyshev.psi t : ℂ) - (t : ℂ)) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi 1) ∧
      (∫ t in Set.Ioi (1 : ℝ), ((Chebyshev.psi t : ℂ) - (t : ℂ)) * (t : ℂ) ^ (-(s + 1))) =
        (-1 - logDeriv riemannZeta₁ s) / s := by
  refine ⟨integrableOn_psiError_kernel (psiErrorCut_mellin h hs).1, ?_⟩
  have he : logDeriv riemannZeta₁ s = psiErrorFactor s :=
    (div_eq_iff (zeta₁_ne_zero_of_psiError h hs)).mpr (deriv_zeta₁_eq h hs)
  rw [← mellin_psiErrorCut_eq, he, psiErrorFactor,
    eq_div_iff (Complex.ne_zero_of_re_pos ((half_pos zero_lt_one).trans hs))]
  ring

/-- For real part above one the linear majorant already implies
convergence of the Mellin integral at −s. At zero the cutoff vanishes.
This supplies the unconditional input for the fixed integration line. -/
private theorem psiErrorCut_mellin_one_lt {s : ℂ} (hs : 1 < s.re) :
    MellinConvergent psiErrorCut (-s) := by
  have htop : (-s).re < -1 := by
    rw [Complex.neg_re]
    exact neg_lt_neg hs
  have hg : Asymptotics.IsBigO Filter.atTop psiErrorCut (fun x : ℝ ↦ x ^ (-(-1 : ℝ))) := by
    apply Asymptotics.IsBigO.of_bound (Real.log 4 + 5)
    exact
      Filter.Eventually.of_forall fun x ↦ by
        simpa only [neg_neg, Real.rpow_one, Real.norm_eq_abs] using norm_psiErrorCut_le x
  exact
    mellinConvergent_of_isBigO_rpow psiErrorCut_locallyIntegrable hg htop
      (psiErrorCut_isBigO_zero _) (sub_lt_self _ zero_lt_one)

/-- For every complex s with real part above one, the Mellin integral
of the signed Chebyshev error on (1,∞) converges absolutely at −s
and equals −ζ'(s)/(s ζ(s)) − 1/(s−1), without an error estimate of RH
strength. Use the Euler product and partial summation on their common
domain. This identity allows a fixed vertical line for all arguments. -/
theorem psi_error_mellin_one_lt {s : ℂ} (hs : 1 < s.re) :
    MeasureTheory.IntegrableOn
        (fun t : ℝ ↦ ((Chebyshev.psi t : ℂ) - (t : ℂ)) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi 1) ∧
      (∫ t in Set.Ioi (1 : ℝ), ((Chebyshev.psi t : ℂ) - (t : ℂ)) * (t : ℂ) ^ (-(s + 1))) =
        -deriv riemannZeta s / (s * riemannZeta s) - 1 / (s - 1) := by
  have hi := psiErrorCut_mellin_one_lt hs
  refine ⟨integrableOn_psiError_kernel hi, ?_⟩
  have h := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
  rw [vonMangoldt_LSeries_mellin hs hi] at h
  rw [← mellin_psiErrorCut_eq, mul_comm s (riemannZeta s), div_mul_eq_div_div, eq_sub_iff_add_eq,
    eq_div_iff (Complex.ne_zero_of_re_pos (zero_lt_one.trans hs)), add_mul,
    mul_comm (mellin psiErrorCut (-s)), div_mul_eq_mul_div, one_mul]
  exact h

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
