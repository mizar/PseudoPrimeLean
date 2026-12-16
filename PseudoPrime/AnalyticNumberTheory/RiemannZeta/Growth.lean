/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.Gamma.DigammaGrowth
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.GrowthBounds
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.BasicBounds

/-!
# Left-half-plane logarithmic-derivative estimates

Apply the digamma estimates to the functional equation for the Riemann zeta function.
-/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The zeta functional equation holds on an entire neighborhood of any point with `Re s > 1`. -/
theorem eventually_riemannZeta_one_sub_eq {s : ℂ} (hs : 1 < s.re) :
    (fun w => riemannZeta (1 - w)) =ᶠ[nhds s]
      (fun w =>
        2 * (2 * (Real.pi : ℂ)) ^ (-w) * Complex.Gamma w * Complex.cos ((Real.pi : ℂ) * w / 2) *
          riemannZeta w) := by
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with w hw
  obtain ⟨hw1, hw2⟩ := side_conditions_of_one_lt_re hw
  exact riemannZeta_one_sub hw1 hw2

/-- The logarithmic derivative of `w ↦ (2π)^(-w)` is the constant `-log(2π)`. -/
theorem logDeriv_two_pi_cpow_neg (s : ℂ) :
    logDeriv (fun w => (2 * (Real.pi : ℂ)) ^ (-w)) s = -Complex.log (2 * (Real.pi : ℂ)) := by
  have hne : (2 * (Real.pi : ℂ)) ≠ 0 := by
    simp only [ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,
      or_self, not_false_eq_true]
  have hf : HasDerivAt (fun w : ℂ => -w) (-1) s := (hasDerivAt_id s).neg
  have hderiv :
    HasDerivAt (fun w => (2 * (Real.pi : ℂ)) ^ (-w))
      ((2 * (Real.pi : ℂ)) ^ (-s) * Complex.log (2 * (Real.pi : ℂ)) * (-1)) s :=
    hf.const_cpow (Or.inl hne)
  have hval_ne : (2 * (Real.pi : ℂ)) ^ (-s) ≠ 0 := by
    intro h
    exact hne ((Complex.cpow_eq_zero_iff _ _).mp h).1
  rw [logDeriv_apply, hderiv.deriv]
  rw [mul_assoc, mul_div_cancel_left₀ _ hval_ne, mul_neg_one]

/-- The logarithmic derivative of `w ↦ cos(πw/2)` is `-(π/2) tan(πs/2)`. -/
theorem logDeriv_cos_pi_mul_div_two (s : ℂ) :
    logDeriv (fun w => Complex.cos ((Real.pi : ℂ) * w / 2)) s =
      -((Real.pi : ℂ) / 2) * Complex.tan ((Real.pi : ℂ) * s / 2) := by
  have hf : HasDerivAt (fun w : ℂ => (Real.pi : ℂ) * w / 2) ((Real.pi : ℂ) / 2) s := by
    have h1 : HasDerivAt (fun w : ℂ => (Real.pi : ℂ) * w) (Real.pi : ℂ) s := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul (Real.pi : ℂ)
    simpa only using h1.div_const 2
  have hderiv :
    HasDerivAt (fun w => Complex.cos ((Real.pi : ℂ) * w / 2))
      (-Complex.sin ((Real.pi : ℂ) * s / 2) * ((Real.pi : ℂ) / 2)) s :=
    hf.ccos
  rw [logDeriv_apply, hderiv.deriv, Complex.tan]
  ring

/-- The logarithmic-derivative form of the zeta functional equation: differentiating
`ζ(1-s) = 2(2π)^{-s}Γ(s)cos(πs/2)ζ(s)` and dividing by `ζ(1-s)` reduces the entire `Re s < 0`
growth question to the growth of `digamma` on `Re s = 1` plus the already-known `Re s > 1`
bound on `ζ'/ζ` and the bounded `tan(πs/2)` term. -/
theorem logDeriv_riemannZeta_one_sub {s : ℂ} (hs : 1 < s.re)
    (hcos : Complex.cos ((Real.pi : ℂ) * s / 2) ≠ 0) :
    logDeriv riemannZeta (1 - s) =
      Complex.log (2 * (Real.pi : ℂ)) - Complex.digamma s +
        ((Real.pi : ℂ) / 2) * Complex.tan ((Real.pi : ℂ) * s / 2) - logDeriv riemannZeta s := by
  have hs0 : s ≠ 0 := fun h => by
    rw [h] at hs
    change (1 : ℝ) < 0 at hs
    norm_num only at hs
  have hGammane : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith only [hs])
  have hzetane : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs
  have hcpowne : (2 * (Real.pi : ℂ)) ^ (-s) ≠ 0 := by
    intro h
    exact (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      (by simpa only [Complex.ofReal_eq_zero, Real.pi_ne_zero, mul_eq_zero, OfNat.ofNat_ne_zero,
        or_self] using ((Complex.cpow_eq_zero_iff _ _).mp h).1)
  have hdiffGamma : DifferentiableAt ℂ Complex.Gamma s :=
    Complex.differentiableAt_Gamma s (fun n hn => by
      have hre := congrArg Complex.re hn
      rw [Complex.neg_re, Complex.natCast_re] at hre
      linarith only [hs, hre, (Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))])
  have hdiffZeta : DifferentiableAt ℂ riemannZeta s :=
    differentiableAt_riemannZeta (fun h => by rw [h] at hs; simp only [Complex.one_re,
      lt_self_iff_false] at hs)
  have h2pine : (2 * (Real.pi : ℂ)) ≠ 0 := by
    simp only [ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,
      or_self, not_false_eq_true]
  have hdiffCpow : DifferentiableAt ℂ (fun w => (2 * (Real.pi : ℂ)) ^ (-w)) s :=
    (((hasDerivAt_id s).neg).const_cpow (c := 2 * (Real.pi : ℂ)) (Or.inl h2pine)).differentiableAt
  have hdiffCos : DifferentiableAt ℂ (fun w => Complex.cos ((Real.pi : ℂ) * w / 2)) s := by
    have hf : HasDerivAt (fun w : ℂ => (Real.pi : ℂ) * w / 2) ((Real.pi : ℂ) / 2) s := by
      have h1 : HasDerivAt (fun w : ℂ => (Real.pi : ℂ) * w) (Real.pi : ℂ) s := by
        simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul (Real.pi : ℂ)
      simpa only using h1.div_const 2
    exact hf.ccos.differentiableAt
  have hf1ne : (2 : ℂ) * (2 * (Real.pi : ℂ)) ^ (-s) ≠ 0 := mul_ne_zero two_ne_zero hcpowne
  have hf1diff : DifferentiableAt ℂ (fun w => (2 : ℂ) * (2 * (Real.pi : ℂ)) ^ (-w)) s :=
    (differentiableAt_const 2).mul hdiffCpow
  have hf2ne : (2 : ℂ) * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s ≠ 0 :=
    mul_ne_zero hf1ne hGammane
  have hf2diff : DifferentiableAt ℂ
      (fun w => (2 : ℂ) * (2 * (Real.pi : ℂ)) ^ (-w) * Complex.Gamma w) s :=
    hf1diff.mul hdiffGamma
  have hf3ne : (2 : ℂ) * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s *
      Complex.cos ((Real.pi : ℂ) * s / 2) ≠ 0 := mul_ne_zero hf2ne hcos
  have hf3diff : DifferentiableAt ℂ (fun w => (2 : ℂ) * (2 * (Real.pi : ℂ)) ^ (-w) *
      Complex.Gamma w * Complex.cos ((Real.pi : ℂ) * w / 2)) s :=
    hf2diff.mul hdiffCos
  have hRHS : logDeriv (fun w => 2 * (2 * (Real.pi : ℂ)) ^ (-w) * Complex.Gamma w *
      Complex.cos ((Real.pi : ℂ) * w / 2) * riemannZeta w) s =
      -Complex.log (2 * (Real.pi : ℂ)) + Complex.digamma s -
        ((Real.pi : ℂ) / 2) * Complex.tan ((Real.pi : ℂ) * s / 2) + logDeriv riemannZeta s := by
    change logDeriv ((fun w ↦ 2 * (2 * (Real.pi : ℂ)) ^ (-w) * Complex.Gamma w *
        Complex.cos ((Real.pi : ℂ) * w / 2)) * riemannZeta) s = _
    rw [logDeriv_mul s hf3ne hzetane hf3diff hdiffZeta,
      show (fun w ↦ 2 * (2 * (Real.pi : ℂ)) ^ (-w) * Complex.Gamma w *
          Complex.cos ((Real.pi : ℂ) * w / 2)) =
        (fun w ↦ 2 * (2 * (Real.pi : ℂ)) ^ (-w) * Complex.Gamma w) *
          (fun w ↦ Complex.cos ((Real.pi : ℂ) * w / 2)) from by funext w; rfl,
      logDeriv_mul s hf2ne hcos hf2diff hdiffCos,
      show (fun w ↦ 2 * (2 * (Real.pi : ℂ)) ^ (-w) * Complex.Gamma w) =
        (fun w : ℂ ↦ 2 * (2 * (Real.pi : ℂ)) ^ (-w)) *
          (fun w : ℂ ↦ Complex.Gamma w) from by
          funext w
          simp only [Pi.mul_apply]
          ,
      logDeriv_mul s hf1ne hGammane hf1diff hdiffGamma,
      logDeriv_const_mul s _ (two_ne_zero),
      logDeriv_two_pi_cpow_neg s, logDeriv_cos_pi_mul_div_two s,
      show logDeriv Complex.Gamma s = Complex.digamma s from (Complex.digamma_def ▸ rfl)]
    ring
  have heqnhds := eventually_riemannZeta_one_sub_eq hs
  have hLHS : logDeriv (fun w => riemannZeta (1 - w)) s = -logDeriv riemannZeta (1 - s) := by
    have hcompderiv : HasDerivAt (fun w : ℂ => 1 - w) (-1) s := (hasDerivAt_id s).const_sub 1
    have h1sne : (1 : ℂ) - s ≠ 1 := by
      intro h
      apply hs0
      have := congrArg (fun z => 1 - z) h
      simpa only [sub_sub_cancel, sub_self] using this
    have hcomp := logDeriv_comp (f := riemannZeta) (g := fun w : ℂ => 1 - w)
      (differentiableAt_riemannZeta h1sne) hcompderiv.differentiableAt
    rw [show riemannZeta ∘ (fun w : ℂ => 1 - w) = fun w => riemannZeta (1 - w) from rfl] at hcomp
    rw [hcomp, hcompderiv.deriv]
    ring
  have hval := (logDeriv_congr_nhds heqnhds).self_of_nhds
  rw [hRHS] at hval
  rw [hLHS] at hval
  linear_combination -hval

/-- `cos(πs/2) ≠ 0` at `s = (2m+2) - it`, since `π(m+1)` (an integer multiple of `π`) is never
an odd multiple of `π/2`, and the imaginary shift `-πt/2` can only vanish when `t = 0`. -/
theorem cos_even_vertical_ne_zero (m : ℕ) (t : ℝ) :
    Complex.cos ((Real.pi : ℂ) * ((2 * m + 2 : ℂ) - (t : ℂ) * Complex.I) / 2) ≠ 0 := by
  have hrw :
    (Real.pi : ℂ) * ((2 * m + 2 : ℂ) - (t : ℂ) * Complex.I) / 2 =
      ((Real.pi * (m + 1) : ℝ) : ℂ) - ((Real.pi * t / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hrw]
  intro hcos0
  rw [Complex.cos_eq_zero_iff] at hcos0
  obtain ⟨k, hk⟩ := hcos0
  have him := congrArg Complex.im hk
  have hre := congrArg Complex.re hk
  simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one,
    Complex.ofReal_div, Complex.ofReal_ofNat, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
    Complex.add_im, Complex.natCast_im, Complex.one_im, add_zero, mul_zero, Complex.ofReal_im,
    Complex.add_re, Complex.natCast_re, Complex.one_re, zero_mul, Complex.div_ofNat_re,
    Complex.mul_re, sub_zero, Complex.I_im, mul_one, Complex.div_ofNat_im, zero_div, Complex.I_re,
    zero_sub, Complex.re_ofNat, Complex.intCast_re, Complex.im_ofNat, Complex.intCast_im,
    neg_eq_zero, div_eq_zero_iff, mul_eq_zero, Real.pi_ne_zero, false_or, OfNat.ofNat_ne_zero,
    or_false, Complex.sub_re, sub_self] at him hre
  have hpi := Real.pi_ne_zero
  have h2 : Real.pi * (m + 1) = (2 * (k : ℝ) + 1) * Real.pi / 2 := hre
  have hfactor : Real.pi * ((m + 1 : ℝ) - (2 * (k : ℝ) + 1) / 2) = 0 := by linear_combination h2
  have hzero : (m + 1 : ℝ) - (2 * (k : ℝ) + 1) / 2 = 0 := (mul_eq_zero.mp hfactor).resolve_left hpi
  have hcontra : (2 : ℝ) * (m + 1) = 2 * k + 1 := by linarith only [hzero]
  have hint : (2 : ℤ) * (m + 1) = 2 * k + 1 := by exact_mod_cast hcontra
  have hleft : ((2 : ℤ) * (m + 1)) % 2 = 0 := by
    rw [Int.mul_emod, Int.emod_self, Int.zero_mul, Int.zero_emod]
  have hright : (2 * k + 1 : ℤ) % 2 = 1 := by
    rw [Int.add_emod, Int.mul_emod, Int.emod_self, Int.zero_mul, Int.zero_emod]
    norm_num only
  have hmod := congrArg (fun x : ℤ => x % 2) hint
  rw [hleft, hright] at hmod
  norm_num only at hmod

/-- `‖tan(πs/2)‖ ≤ 1` at `s = (2m+2) - it`: the integer-multiple-of-`π` real part makes
`sin`/`cos` collapse to `∓sinh(πt/2)·I`/`±cosh(πt/2)`, whose ratio is a bounded hyperbolic
tangent. -/
theorem norm_tan_even_vertical_le_one (m : ℕ) (t : ℝ) :
    ‖Complex.tan ((Real.pi : ℂ) * ((2 * m + 2 : ℂ) - (t : ℂ) * Complex.I) / 2)‖ ≤ 1 := by
  have hrw :
    (Real.pi : ℂ) * ((2 * m + 2 : ℂ) - (t : ℂ) * Complex.I) / 2 =
      ((Real.pi * (m + 1) : ℝ) : ℂ) - ((Real.pi * t / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have hcast : ((((m : ℕ) + 1 : ℕ)) : ℝ) = (m : ℝ) + 1 := by
    push_cast
    ring
  have hsinreal : Real.sin (Real.pi * (m + 1)) = 0 := by
    have h := Real.sin_nat_mul_pi (m + 1)
    rw [mul_comm, hcast] at h
    exact h
  have hcosreal : Real.cos (Real.pi * (m + 1)) = (-1) ^ (m + 1) := by
    have h := Real.cos_nat_mul_pi (m + 1)
    rw [mul_comm, hcast] at h
    exact h
  have hsin_eq :
    Complex.sin (((Real.pi * (m + 1) : ℝ) : ℂ) - ((Real.pi * t / 2 : ℝ) : ℂ) * Complex.I) =
      ((-1 : ℝ) ^ (m + 1) : ℂ) * (-(Complex.sinh ((Real.pi * t / 2 : ℝ) : ℂ) * Complex.I)) := by
    rw [Complex.sin_sub, Complex.cos_mul_I, Complex.sin_mul_I, ← Complex.ofReal_sin, ←
      Complex.ofReal_cos, hsinreal, hcosreal]
    push_cast
    ring
  have hcos_eq :
    Complex.cos (((Real.pi * (m + 1) : ℝ) : ℂ) - ((Real.pi * t / 2 : ℝ) : ℂ) * Complex.I) =
      ((-1 : ℝ) ^ (m + 1) : ℂ) * Complex.cosh ((Real.pi * t / 2 : ℝ) : ℂ) := by
    rw [Complex.cos_sub, Complex.cos_mul_I, Complex.sin_mul_I, ← Complex.ofReal_sin, ←
      Complex.ofReal_cos, hsinreal, hcosreal]
    push_cast
    ring
  have hsign : ((-1 : ℝ) ^ (m + 1) : ℂ) ≠ 0 := by
    simp only [Complex.ofReal_neg, Complex.ofReal_one, ne_eq, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, not_false_eq_true, pow_eq_zero_iff, neg_eq_zero]
  have htan_eq :
    Complex.tan (((Real.pi * (m + 1) : ℝ) : ℂ) - ((Real.pi * t / 2 : ℝ) : ℂ) * Complex.I) =
      -(Complex.sinh ((Real.pi * t / 2 : ℝ) : ℂ) * Complex.I) /
        Complex.cosh ((Real.pi * t / 2 : ℝ) : ℂ) := by
    rw [Complex.tan, hsin_eq, hcos_eq, mul_div_mul_left _ _ hsign]
  rw [hrw, htan_eq]
  have hcoshpos : (0 : ℝ) < Real.cosh (Real.pi * t / 2) := Real.cosh_pos _
  rw [norm_div, norm_neg, norm_mul, Complex.norm_I, mul_one,
    show Complex.sinh ((Real.pi * t / 2 : ℝ) : ℂ) = ((Real.sinh (Real.pi * t / 2) : ℝ) : ℂ) from
      (Complex.ofReal_sinh _).symm,
    show Complex.cosh ((Real.pi * t / 2 : ℝ) : ℂ) = ((Real.cosh (Real.pi * t / 2) : ℝ) : ℂ) from
      (Complex.ofReal_cosh _).symm,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  rw [div_le_one (by rwa [abs_of_pos hcoshpos]), abs_of_pos hcoshpos]
  nlinarith only [Real.cosh_sq_sub_sinh_sq (Real.pi * t / 2), sq_abs (Real.sinh (Real.pi * t / 2)),
    abs_nonneg (Real.sinh (Real.pi * t / 2)), hcoshpos]

/-- At `z=-(2m+1)+it`, the functional equation bounds `‖ζ'/ζ(z)‖`
by fixed constants, a bounded tangent term, and the shifted digamma estimate. -/
theorem norm_logDeriv_zeta_neg_odd_add_mul_I_le (m : ℕ) (t : ℝ) :
    ‖logDeriv riemannZeta (-(2 * m + 1 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      Real.log (2 * Real.pi) +
        (8 * (Real.log (Real.sqrt Real.pi) - Real.log ‖Complex.Gamma (1 - (t : ℂ) * Complex.I)‖) +
          (2 * m + 1)) +
        Real.pi / 2 +
        ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (2 * m + 2 : ℝ) := by
  set s : ℂ := (2 * m + 2 : ℂ) - (t : ℂ) * Complex.I with hs_def
  have hzs : (1 : ℂ) - s = -(2 * m + 1 : ℂ) + (t : ℂ) * Complex.I := by
    rw [hs_def]
    ring
  have hs_re : (1 : ℝ) < s.re := by
    rw [hs_def]
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero]
    have : ((2 * m + 2 : ℂ)).re = 2 * m + 2 := by
      simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.natCast_re,
        Complex.im_ofNat, Complex.natCast_im, mul_zero, sub_zero]
    rw [this]
    linarith only [(Nat.cast_nonneg m : (0 : ℝ) ≤ (m : ℝ))]
  have hcos_ne := cos_even_vertical_ne_zero m t
  rw [← hs_def] at hcos_ne
  have hident := logDeriv_riemannZeta_one_sub hs_re hcos_ne
  rw [hzs] at hident
  have hdigamma_le := Gamma.norm_digamma_two_mul_add_two_sub_mul_I_le m t
  rw [← hs_def] at hdigamma_le
  have htan_le := norm_tan_even_vertical_le_one m t
  rw [← hs_def] at htan_le
  have hzeta_le :
    ‖logDeriv riemannZeta s‖ ≤
      ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (2 * m + 2 : ℝ) := by
    have heq : s = ((2 * m + 2 : ℝ) : ℂ) + (-t) * Complex.I := by
      rw [hs_def]
      push_cast
      ring
    rw [heq, logDeriv_apply]
    have :=
      norm_deriv_riemannZeta_div_le (τ := (2 * m + 2 : ℝ))
        (by
          have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          linarith only [this])
        (-t)
    simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_natCast, neg_mul, Complex.norm_div, ge_iff_le, Complex.ofReal_neg] using this
  have hlogpi_le : ‖Complex.log (2 * (Real.pi : ℂ))‖ ≤ Real.log (2 * Real.pi) := by
    have h2pi1 : (1 : ℝ) < 2 * Real.pi := by nlinarith only [Real.pi_gt_three]
    rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) from by
        push_cast
        ring,
      ← Complex.ofReal_log (mul_nonneg (by norm_num only) Real.pi_pos.le), Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.log_pos h2pi1)]
  have hA :
    ‖Complex.log (2 * (Real.pi : ℂ)) - Complex.digamma s‖ ≤
      ‖Complex.log (2 * (Real.pi : ℂ))‖ + ‖Complex.digamma s‖ :=
    norm_sub_le _ _
  have hB : ‖((Real.pi : ℂ) / 2) * Complex.tan ((Real.pi : ℂ) * s / 2)‖ ≤ Real.pi / 2 := by
    rw [norm_mul]
    have hpi2 : ‖(Real.pi : ℂ) / 2‖ = Real.pi / 2 := by
      rw [show (Real.pi : ℂ) / 2 = ((Real.pi / 2 : ℝ) : ℂ) from by
          push_cast
          ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos Real.pi_pos (by norm_num only))]
    rw [hpi2]
    calc
      Real.pi / 2 * ‖Complex.tan ((Real.pi : ℂ) * s / 2)‖ ≤ Real.pi / 2 * 1 :=
        mul_le_mul_of_nonneg_left htan_le (div_nonneg Real.pi_pos.le (by norm_num only))
      _ = Real.pi / 2 := mul_one _
  have hfull :
    ‖Complex.log (2 * (Real.pi : ℂ)) - Complex.digamma s +
            ((Real.pi : ℂ) / 2) * Complex.tan ((Real.pi : ℂ) * s / 2) -
          logDeriv riemannZeta s‖ ≤
      ‖Complex.log (2 * (Real.pi : ℂ)) - Complex.digamma s‖ +
        ‖((Real.pi : ℂ) / 2) * Complex.tan ((Real.pi : ℂ) * s / 2)‖ +
        ‖logDeriv riemannZeta s‖ := by
    calc
      ‖Complex.log (2 * (Real.pi : ℂ)) - Complex.digamma s +
                ((Real.pi : ℂ) / 2) * Complex.tan ((Real.pi : ℂ) * s / 2) -
              logDeriv riemannZeta s‖ ≤
          ‖Complex.log (2 * (Real.pi : ℂ)) - Complex.digamma s +
                ((Real.pi : ℂ) / 2) * Complex.tan ((Real.pi : ℂ) * s / 2)‖ +
            ‖logDeriv riemannZeta s‖ :=
        norm_sub_le _ _
      _ ≤
          (‖Complex.log (2 * (Real.pi : ℂ)) - Complex.digamma s‖ +
              ‖((Real.pi : ℂ) / 2) * Complex.tan ((Real.pi : ℂ) * s / 2)‖) +
            ‖logDeriv riemannZeta s‖ :=
        by
        gcongr
        exact norm_add_le _ _
  rw [hident]
  linarith only [hfull, hA, hB, hlogpi_le, hdigamma_le, hzeta_le]

/-!
### A tangent bound independent of the real part

For nonzero imaginary part, `‖tan z‖ ≤ √(1+1/sinh(Im z)²)`.
This extends integer-line bounds to a continuous range of real parts.
-/

/-- `‖sin z‖² = sin(Re z)² cosh(Im z)² + cos(Re z)² sinh(Im z)²`. -/
theorem normSq_sin_eq (z : ℂ) :
    Complex.normSq (Complex.sin z) =
      Real.sin z.re ^ 2 * Real.cosh z.im ^ 2 + Real.cos z.re ^ 2 * Real.sinh z.im ^ 2 := by
  have hz : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
  have heq :
    Complex.sin z =
      ((Real.sin z.re * Real.cosh z.im : ℝ) : ℂ) +
        ((Real.cos z.re * Real.sinh z.im : ℝ) : ℂ) * Complex.I := by
    conv_lhs => rw [hz]
    rw [Complex.sin_add, Complex.cos_mul_I, Complex.sin_mul_I]
    push_cast
    ring
  rw [heq, Complex.normSq_add_mul_I]
  ring

/-- `‖cos z‖² = cos(Re z)² cosh(Im z)² + sin(Re z)² sinh(Im z)²`. -/
theorem normSq_cos_eq (z : ℂ) :
    Complex.normSq (Complex.cos z) =
      Real.cos z.re ^ 2 * Real.cosh z.im ^ 2 + Real.sin z.re ^ 2 * Real.sinh z.im ^ 2 := by
  have hz : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
  have heq :
    Complex.cos z =
      ((Real.cos z.re * Real.cosh z.im : ℝ) : ℂ) +
        ((-(Real.sin z.re * Real.sinh z.im) : ℝ) : ℂ) * Complex.I := by
    conv_lhs => rw [hz]
    rw [Complex.cos_add, Complex.cos_mul_I, Complex.sin_mul_I]
    push_cast
    ring
  rw [heq, Complex.normSq_add_mul_I]
  ring

/-- **A uniform `tan` bound, independent of `Re z`.** For `z` with `Im z ≠ 0`,
`‖tan z‖ ≤ √(1 + 1/sinh(Im z)²)`: unlike the closed-form bound at integer real parts, this holds
for the entire horizontal strip needed by the zeta-side estimate's left-edge treatment. -/
theorem norm_tan_le_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) :
    ‖Complex.tan z‖ ≤ Real.sqrt (1 + 1 / Real.sinh z.im ^ 2) := by
  have hspos : (0 : ℝ) < Real.sinh z.im ^ 2 := by
    have := Real.sinh_ne_zero.mpr hz
    exact sq_pos_of_ne_zero this
  have hpyth : Real.sin z.re ^ 2 + Real.cos z.re ^ 2 = 1 := Real.sin_sq_add_cos_sq z.re
  have hhyp : Real.cosh z.im ^ 2 - Real.sinh z.im ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq z.im
  have hdiff :
    Complex.normSq (Complex.sin z) - Complex.normSq (Complex.cos z) =
      Real.sin z.re ^ 2 - Real.cos z.re ^ 2 := by
    rw [normSq_sin_eq, normSq_cos_eq]
    nlinarith only [hpyth, hhyp]
  have hcos_ge : Real.sinh z.im ^ 2 ≤ Complex.normSq (Complex.cos z) := by
    rw [normSq_cos_eq]
    nlinarith only [sq_nonneg (Real.sin z.re), hpyth, hhyp]
  have hcos_pos : (0 : ℝ) < Complex.normSq (Complex.cos z) := lt_of_lt_of_le hspos hcos_ge
  have hcos_ne : Complex.cos z ≠ 0 := by
    intro h
    rw [h, Complex.normSq_zero] at hcos_pos
    exact absurd hcos_pos (lt_irrefl 0)
  have hkey :
    Complex.normSq (Complex.sin z) / Complex.normSq (Complex.cos z) ≤
      1 + 1 / Real.sinh z.im ^ 2 := by
    rw [div_le_iff₀ hcos_pos]
    have h1 : Real.sin z.re ^ 2 - Real.cos z.re ^ 2 ≤ 1 := by
      nlinarith only [sq_nonneg (Real.cos z.re), hpyth]
    have h2 : Complex.normSq (Complex.sin z) ≤ Complex.normSq (Complex.cos z) + 1 := by
      linarith only [hdiff, h1]
    have h3 :
      (1 + 1 / Real.sinh z.im ^ 2) * Complex.normSq (Complex.cos z) =
        Complex.normSq (Complex.cos z) + Complex.normSq (Complex.cos z) / Real.sinh z.im ^ 2 := by
      rw [add_mul, one_mul, div_mul_eq_mul_div, one_mul]
    rw [h3]
    have h4 : (1 : ℝ) ≤ Complex.normSq (Complex.cos z) / Real.sinh z.im ^ 2 := by
      rw [le_div_iff₀ hspos]
      simpa only [one_mul] using hcos_ge
    linarith only [h2, h4]
  rw [Complex.tan_eq_sin_div_cos, norm_div]
  rw [show ‖Complex.sin z‖ = Real.sqrt (Complex.normSq (Complex.sin z)) from by
      rw [Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)],
    show ‖Complex.cos z‖ = Real.sqrt (Complex.normSq (Complex.cos z)) from by
      rw [Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)],
    ← Real.sqrt_div (Complex.normSq_nonneg _)]
  exact Real.sqrt_le_sqrt hkey

/-!
### Logarithmic derivatives at arbitrary negative real parts

Combine the zeta functional equation, the shifted digamma bound, and the
tangent estimate to bound `ζ'/ζ` at nonzero height and any negative real part.
-/

/-- `cos(πs/2) ≠ 0` whenever `Im s ≠ 0`: a zero would force `s` to be an odd integer
(`Complex.cos_eq_zero_iff`), which is real, contradicting `Im s ≠ 0`. Generalizes
`PseudoPrime.AnalyticNumberTheory.RiemannZeta.cos_even_vertical_ne_zero`
away from the integer-real-part case. -/
theorem cos_pi_mul_div_two_ne_zero_of_im_ne_zero {s : ℂ} (hs : s.im ≠ 0) :
    Complex.cos ((Real.pi : ℂ) * s / 2) ≠ 0 := by
  intro hcos0
  rw [Complex.cos_eq_zero_iff] at hcos0
  obtain ⟨k, hk⟩ := hcos0
  apply hs
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hs_eq : s = 2 * (k : ℂ) + 1 := by
    have h2 : (Real.pi : ℂ) * s = (Real.pi : ℂ) * (2 * (k : ℂ) + 1) := by linear_combination 2 * hk
    exact mul_left_cancel₀ hpi_ne h2
  have him := congrArg Complex.im hs_eq
  simpa only [Complex.add_im, Complex.mul_im, Complex.re_ofNat, Complex.intCast_im, mul_zero,
    Complex.im_ofNat, Complex.intCast_re, zero_mul, add_zero, Complex.one_im] using him

/-- For any negative real part and nonzero height, the functional equation,
shifted digamma bound, and tangent estimate bound `‖ζ'/ζ‖`. -/
theorem norm_logDeriv_riemannZeta_neg_add_mul_I_le {σ : ℝ} (hσ : σ < 0) {t : ℝ} (ht : t ≠ 0) :
    ‖logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      Real.log (2 * Real.pi) +
        8 *
          (Real.log (max (Real.Gamma (-σ + 1 / 2)) (Real.Gamma (-σ + 3 / 2)) + 1) -
            Real.log ‖Complex.Gamma ((1 - σ : ℝ) - (t : ℂ) * Complex.I)‖) +
        Real.pi / 2 * Real.sqrt (1 + 1 / Real.sinh (Real.pi * t / 2) ^ 2) +
        ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (1 - σ : ℝ) := by
  set s : ℂ := (1 - σ : ℝ) - (t : ℂ) * Complex.I with hs_def
  have hzs : (1 : ℂ) - s = (σ : ℂ) + (t : ℂ) * Complex.I := by
    rw [hs_def]
    push_cast
    ring
  have hs_re : (1 : ℝ) < s.re := by
    rw [hs_def]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero]
    linarith only [hσ]
  have hs_im : s.im ≠ 0 := by
    rw [hs_def]
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, mul_one,
      Complex.I_re, mul_zero, add_zero, zero_sub]
    simpa only [Complex.ofReal_re, ne_eq, neg_eq_zero] using ht
  have hcos_ne := cos_pi_mul_div_two_ne_zero_of_im_ne_zero hs_im
  have hident := logDeriv_riemannZeta_one_sub hs_re hcos_ne
  rw [hzs] at hident
  set r : ℝ := -σ with hr_def
  have hr_nonneg : (0 : ℝ) ≤ r := by
    rw [hr_def]
    exact neg_nonneg.mpr (le_of_lt hσ)
  have hdigamma_le := Gamma.norm_digamma_shift_add_mul_I_le r hr_nonneg (-t)
  have hseq : ((1 + r : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I = s := by
    rw [hs_def, hr_def]
    push_cast
    ring
  rw [hseq] at hdigamma_le
  have htan_le :
    ‖Complex.tan ((Real.pi : ℂ) * s / 2)‖ ≤
      Real.sqrt (1 + 1 / Real.sinh (Real.pi * t / 2) ^ 2) := by
    have hz_eq :
      (Real.pi : ℂ) * s / 2 =
        ((Real.pi * (1 - σ) / 2 : ℝ) : ℂ) + ((-(Real.pi * t / 2) : ℝ) : ℂ) * Complex.I := by
      rw [hs_def]
      push_cast
      ring
    have hz_im : ((Real.pi : ℂ) * s / 2).im = -(Real.pi * t / 2) := by
      rw [hz_eq]
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, Complex.I_im,
        Complex.I_re, mul_zero, add_zero, mul_one, zero_add]
    have hz_im_ne : ((Real.pi : ℂ) * s / 2).im ≠ 0 := by
      rw [hz_im]
      intro h
      apply ht
      have hpi_pos := Real.pi_pos
      nlinarith only [h, hpi_pos]
    have hbound := norm_tan_le_of_im_ne_zero hz_im_ne
    rwa [hz_im, Real.sinh_neg, neg_sq] at hbound
  have hzeta_le :
    ‖logDeriv riemannZeta s‖ ≤
      ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (1 - σ : ℝ) := by
    have heq : s = ((1 - σ : ℝ) : ℂ) + (-t) * Complex.I := by
      rw [hs_def]
      push_cast
      ring
    rw [heq, logDeriv_apply]
    have := norm_deriv_riemannZeta_div_le (τ := (1 - σ : ℝ)) (by linarith only [hσ]) (-t)
    simpa only [Complex.ofReal_sub, Complex.ofReal_one, neg_mul, Complex.norm_div, ge_iff_le,
      Complex.ofReal_neg] using this
  have hlogpi_le : ‖Complex.log (2 * (Real.pi : ℂ))‖ ≤ Real.log (2 * Real.pi) := by
    have h2pi1 : (1 : ℝ) < 2 * Real.pi := by nlinarith only [Real.pi_gt_three]
    rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) from by
        push_cast
        ring,
      ← Complex.ofReal_log (mul_nonneg (by norm_num only) Real.pi_pos.le), Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.log_pos h2pi1)]
  have hA :
    ‖Complex.log (2 * (Real.pi : ℂ)) - Complex.digamma s‖ ≤
      ‖Complex.log (2 * (Real.pi : ℂ))‖ + ‖Complex.digamma s‖ :=
    norm_sub_le _ _
  have hB :
    ‖((Real.pi : ℂ) / 2) * Complex.tan ((Real.pi : ℂ) * s / 2)‖ ≤
      Real.pi / 2 * Real.sqrt (1 + 1 / Real.sinh (Real.pi * t / 2) ^ 2) := by
    rw [norm_mul]
    have hpi2 : ‖(Real.pi : ℂ) / 2‖ = Real.pi / 2 := by
      rw [show (Real.pi : ℂ) / 2 = ((Real.pi / 2 : ℝ) : ℂ) from by
          push_cast
          ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos Real.pi_pos (by norm_num only))]
    rw [hpi2]
    exact mul_le_mul_of_nonneg_left htan_le (div_nonneg Real.pi_pos.le (by norm_num only))
  have hfull :
    ‖Complex.log (2 * (Real.pi : ℂ)) - Complex.digamma s +
            ((Real.pi : ℂ) / 2) * Complex.tan ((Real.pi : ℂ) * s / 2) -
          logDeriv riemannZeta s‖ ≤
      ‖Complex.log (2 * (Real.pi : ℂ)) - Complex.digamma s‖ +
        ‖((Real.pi : ℂ) / 2) * Complex.tan ((Real.pi : ℂ) * s / 2)‖ +
        ‖logDeriv riemannZeta s‖ := by
    calc
      ‖Complex.log (2 * (Real.pi : ℂ)) - Complex.digamma s +
                ((Real.pi : ℂ) / 2) * Complex.tan ((Real.pi : ℂ) * s / 2) -
              logDeriv riemannZeta s‖ ≤
          ‖Complex.log (2 * (Real.pi : ℂ)) - Complex.digamma s +
                ((Real.pi : ℂ) / 2) * Complex.tan ((Real.pi : ℂ) * s / 2)‖ +
            ‖logDeriv riemannZeta s‖ :=
        norm_sub_le _ _
      _ ≤
          (‖Complex.log (2 * (Real.pi : ℂ)) - Complex.digamma s‖ +
              ‖((Real.pi : ℂ) / 2) * Complex.tan ((Real.pi : ℂ) * s / 2)‖) +
            ‖logDeriv riemannZeta s‖ :=
        by
        gcongr
        exact norm_add_le _ _
  rw [hident]
  linarith only [hfull, hA, hB, hlogpi_le, hdigamma_le, hzeta_le]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
