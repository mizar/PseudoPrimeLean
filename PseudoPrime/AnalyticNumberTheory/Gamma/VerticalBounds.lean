/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.Convex.Jensen

/-! # Vertical estimates for the Gamma function -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.Gamma

/-- Elementary bound: on a vertical line, `Γ` is dominated in norm by its value at the real
part, via the triangle inequality applied to the Euler integral. -/
theorem norm_Gamma_le_Gamma_re {s : ℂ} (hs : 0 < s.re) : ‖Complex.Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral]
  have hbound :
    ‖∫ x in Set.Ioi (0 : ℝ), ((-x).exp : ℂ) * (x : ℂ) ^ (s - 1)‖ ≤
      ∫ x in Set.Ioi (0 : ℝ), ‖((-x).exp : ℂ) * (x : ℂ) ^ (s - 1)‖ :=
    MeasureTheory.norm_integral_le_integral_norm _
  refine hbound.trans_eq ?_
  rw [Real.Gamma_eq_integral hs]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
  simp only [Set.mem_Ioi] at hx
  rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_cpow_eq_rpow_re_of_pos hx]
  congr 1

/-- Exact identity for the squared norm of `Γ` on the line `Re s = 1`, via the reflection
formula, the recurrence relation, and the Schwarz reflection `Γ(conj s) = conj (Γ s)`. -/
theorem norm_Gamma_one_add_mul_I_sq {t : ℝ} (ht : t ≠ 0) :
    ‖Complex.Gamma (1 + (t : ℂ) * Complex.I)‖ ^ 2 = Real.pi * t / Real.sinh (Real.pi * t) := by
  have htI : (t : ℂ) * Complex.I ≠ 0 := by
    simp only [ne_eq, mul_eq_zero, Complex.ofReal_eq_zero, ht, Complex.I_ne_zero, or_self,
      not_false_eq_true]
  have hrefl := Complex.Gamma_mul_Gamma_one_sub ((t : ℂ) * Complex.I)
  have hadd := Complex.Gamma_add_one ((t : ℂ) * Complex.I) htI
  rw [show (t : ℂ) * Complex.I + 1 = 1 + (t : ℂ) * Complex.I from by ring] at hadd
  have hconjeq : (1 : ℂ) - (t : ℂ) * Complex.I = starRingEnd ℂ (1 + (t : ℂ) * Complex.I) := by
    simp only [map_add, map_one, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
      Complex.ext_iff, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, sub_zero,
      Complex.add_re, Complex.neg_re, neg_zero, add_zero, Complex.sub_im, Complex.one_im,
      Complex.mul_im, zero_sub, Complex.add_im, Complex.neg_im, zero_add, and_self]
  have hconjGamma :
    Complex.Gamma (1 - (t : ℂ) * Complex.I) =
      starRingEnd ℂ (Complex.Gamma (1 + (t : ℂ) * Complex.I)) := by
    rw [hconjeq, Complex.Gamma_conj]
  rw [hconjGamma] at hrefl
  have hstep :
    Complex.Gamma (1 + (t : ℂ) * Complex.I) *
        starRingEnd ℂ (Complex.Gamma (1 + (t : ℂ) * Complex.I)) =
      (t : ℂ) * Complex.I * (Real.pi : ℂ) /
        Complex.sin ((Real.pi : ℂ) * ((t : ℂ) * Complex.I)) := by
    calc
      Complex.Gamma (1 + (t : ℂ) * Complex.I) *
            starRingEnd ℂ (Complex.Gamma (1 + (t : ℂ) * Complex.I)) =
          (t : ℂ) * Complex.I * Complex.Gamma ((t : ℂ) * Complex.I) *
            starRingEnd ℂ (Complex.Gamma (1 + (t : ℂ) * Complex.I)) :=
        by rw [hadd]
      _ =
          (t : ℂ) * Complex.I *
            (Complex.Gamma ((t : ℂ) * Complex.I) *
              starRingEnd ℂ (Complex.Gamma (1 + (t : ℂ) * Complex.I))) :=
        by ring
      _ =
          (t : ℂ) * Complex.I *
            ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * ((t : ℂ) * Complex.I))) :=
        by rw [hrefl]
      _ =
          (t : ℂ) * Complex.I * (Real.pi : ℂ) /
            Complex.sin ((Real.pi : ℂ) * ((t : ℂ) * Complex.I)) :=
        by ring
  have hnormSq :
    ((Complex.normSq (Complex.Gamma (1 + (t : ℂ) * Complex.I)) : ℝ) : ℂ) =
      (t : ℂ) * Complex.I * (Real.pi : ℂ) /
        Complex.sin ((Real.pi : ℂ) * ((t : ℂ) * Complex.I)) := by
    rw [Complex.normSq_eq_conj_mul_self, mul_comm]
    exact hstep
  have hsin :
    Complex.sin ((Real.pi : ℂ) * ((t : ℂ) * Complex.I)) =
      (Real.sinh (Real.pi * t) : ℂ) * Complex.I := by
    rw [show (Real.pi : ℂ) * ((t : ℂ) * Complex.I) = ((Real.pi * t : ℝ) : ℂ) * Complex.I from by
        push_cast
        ring,
      Complex.sin_mul_I, ← Complex.ofReal_sinh]
  rw [hsin] at hnormSq
  have hsinh_ne : Real.sinh (Real.pi * t) ≠ 0 := by
    rcases ht.lt_or_gt with h | h
    · exact ne_of_lt (Real.sinh_neg_iff.mpr (mul_neg_of_pos_of_neg Real.pi_pos h))
    · exact ne_of_gt (Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos h))
  have hrhs :
    (t : ℂ) * Complex.I * (Real.pi : ℂ) / ((Real.sinh (Real.pi * t) : ℂ) * Complex.I) =
      ((Real.pi * t / Real.sinh (Real.pi * t) : ℝ) : ℂ) := by
    push_cast
    field_simp [hsinh_ne]
  rw [hrhs] at hnormSq
  have hreal :
    Complex.normSq (Complex.Gamma (1 + (t : ℂ) * Complex.I)) =
      Real.pi * t / Real.sinh (Real.pi * t) := by
    exact_mod_cast hnormSq
  rw [← Complex.normSq_eq_norm_sq]
  exact hreal

/-- Dropping the negative exponential bounds the hyperbolic sine for every real argument.
This gives a lower bound for the Gamma norm on the vertical line through one. -/
theorem sinh_le_exp (x : ℝ) : Real.sinh x ≤ Real.exp x := by
  rw [Real.sinh_eq]
  apply (div_le_iff₀ (by norm_num only : (0 : ℝ) < 2)).2
  calc
    Real.exp x - Real.exp (-x) ≤ Real.exp x := sub_le_self _ (Real.exp_pos (-x)).le
    _ ≤ Real.exp x + Real.exp x := le_add_of_nonneg_right (Real.exp_pos x).le
    _ = Real.exp x * 2 := by ring

/-- A crude, explicit lower bound on `‖Γ(1+it)‖`, valid for all `t ≠ 0`: from the exact identity
`‖Γ(1+it)‖² = π|t|/sinh(π|t|)` and `sinh(π|t|) ≤ exp(π|t|)`.
Needed to bound the zeta-side estimate's left
vertical edge, whose integrand's dominant term is `-log‖Γ(1-it)‖` (real part `Re s = 1`, `t`
ranging over a growing interval). -/
theorem norm_Gamma_one_add_mul_I_ge {t : ℝ} (ht : t ≠ 0) :
    Real.sqrt (Real.pi * |t|) * Real.exp (-(Real.pi * |t| / 2)) ≤
      ‖Complex.Gamma (1 + (t : ℂ) * Complex.I)‖ := by
  have hsq := norm_Gamma_one_add_mul_I_sq ht
  have habs_pos : (0 : ℝ) < |t| := abs_pos.mpr ht
  have hEq : Real.pi * t / Real.sinh (Real.pi * t) = Real.pi * |t| / Real.sinh (Real.pi * |t|) := by
    rcases abs_cases t with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1]
    · rw [h1, show Real.pi * -t = -(Real.pi * t) from by ring, Real.sinh_neg]
      have hsinh_ne : Real.sinh (Real.pi * t) ≠ 0 :=
        ne_of_lt (Real.sinh_neg_iff.mpr (mul_neg_of_pos_of_neg Real.pi_pos h2))
      field_simp [hsinh_ne]
  rw [hEq] at hsq
  have hsinh_pos : (0 : ℝ) < Real.sinh (Real.pi * |t|) :=
    Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos habs_pos)
  have hsinh_le : Real.sinh (Real.pi * |t|) ≤ Real.exp (Real.pi * |t|) := sinh_le_exp _
  have hlower :
    Real.pi * |t| * Real.exp (-(Real.pi * |t|)) ≤ Real.pi * |t| / Real.sinh (Real.pi * |t|) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hsinh_pos]
    have hnonneg : (0 : ℝ) ≤ Real.pi * |t| := mul_nonneg Real.pi_pos.le (abs_nonneg t)
    have hleprod := mul_le_mul_of_nonneg_left hsinh_le hnonneg
    nlinarith only [hleprod]
  have hsq_ge :
    Real.pi * |t| * Real.exp (-(Real.pi * |t|)) ≤ ‖Complex.Gamma (1 + (t : ℂ) * Complex.I)‖ ^ 2 :=
    hsq ▸ hlower
  have hexp_sq : Real.exp (-(Real.pi * |t| / 2)) ^ 2 = Real.exp (-(Real.pi * |t|)) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hrhs_eq :
    Real.pi * |t| * Real.exp (-(Real.pi * |t|)) =
      (Real.sqrt (Real.pi * |t|) * Real.exp (-(Real.pi * |t| / 2))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg Real.pi_pos.le (abs_nonneg t)), hexp_sq]
  rw [hrhs_eq] at hsq_ge
  have hnn1 : (0 : ℝ) ≤ Real.sqrt (Real.pi * |t|) * Real.exp (-(Real.pi * |t| / 2)) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _)
  have hnn2 : (0 : ℝ) ≤ ‖Complex.Gamma (1 + (t : ℂ) * Complex.I)‖ := norm_nonneg _
  have hroot := Real.sqrt_le_sqrt hsq_ge
  rwa [Real.sqrt_sq hnn1, Real.sqrt_sq hnn2] at hroot

/-- A crude, explicit upper bound on `-log‖Γ(1+it)‖`, valid for all `t ≠ 0`. -/
theorem neg_log_norm_Gamma_one_add_mul_I_le {t : ℝ} (ht : t ≠ 0) :
    -Real.log ‖Complex.Gamma (1 + (t : ℂ) * Complex.I)‖ ≤
      Real.pi * |t| / 2 - Real.log (Real.sqrt (Real.pi * |t|)) := by
  have habs_pos : (0 : ℝ) < |t| := abs_pos.mpr ht
  have hlb := norm_Gamma_one_add_mul_I_ge ht
  have hlb_pos : (0 : ℝ) < Real.sqrt (Real.pi * |t|) * Real.exp (-(Real.pi * |t| / 2)) :=
    mul_pos (Real.sqrt_pos.2 (mul_pos Real.pi_pos habs_pos)) (Real.exp_pos _)
  have hlog := Real.log_le_log hlb_pos hlb
  rw [Real.log_mul (Real.sqrt_pos.2 (mul_pos Real.pi_pos habs_pos)).ne' (Real.exp_pos _).ne',
    Real.log_exp] at hlog
  linarith only [hlog]

/-- `Γ` is differentiable (hence continuous) at every point `1 + it` (`t` real), since the real
part `1` is never a non-positive integer. -/
theorem differentiableAt_Gamma_one_add_mul_I (t : ℝ) :
    DifferentiableAt ℂ Complex.Gamma (1 + (t : ℂ) * Complex.I) := by
  apply Complex.differentiableAt_Gamma
  intro n hn
  have hre := congrArg Complex.re hn
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, Complex.neg_re,
    Complex.natCast_re] at hre
  have hle : (1 : ℝ) + 0 ≤ 0 := hre.le.trans (neg_nonpos.mpr (Nat.cast_nonneg n))
  exact (not_le_of_gt (by norm_num only : (0 : ℝ) < 1)) (by simpa only [add_zero] using hle)

/-- `t ↦ -log‖Γ(1+it)‖` is continuous, since `Γ` is differentiable (hence continuous) and
zero-free at every such point. -/
theorem continuous_neg_log_norm_Gamma_one_add_mul_I :
    Continuous (fun t : ℝ => -Real.log ‖Complex.Gamma (1 + (t : ℂ) * Complex.I)‖) := by
  have haffine : Continuous fun t : ℝ => (1 : ℂ) + (t : ℂ) * Complex.I := by fun_prop
  have hgamma_cont : Continuous fun t : ℝ => Complex.Gamma (1 + (t : ℂ) * Complex.I) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    change ContinuousAt (Complex.Gamma ∘ fun t : ℝ => (1 : ℂ) + (t : ℂ) * Complex.I) t
    exact
      ContinuousAt.comp ((differentiableAt_Gamma_one_add_mul_I t).continuousAt)
        (haffine.continuousAt (x := t))
  apply Continuous.neg
  apply Continuous.log hgamma_cont.norm
  intro t
  exact
    (norm_pos_iff.mpr
        (Complex.Gamma_ne_zero_of_re_pos
          (by
            simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
              Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
              zero_lt_one]))).ne'

/-- Continuity gives a fixed upper bound for `-log ‖Γ(1+it)‖` on `|t| ≤ 1`
by compactness. The constant is existential, not an evaluated numerical bound. -/
theorem exists_neg_log_Gamma_one_small_bound :
    ∃ C₀ : ℝ, ∀ t : ℝ, |t| ≤ 1 → -Real.log ‖Complex.Gamma (1 + (t : ℂ) * Complex.I)‖ ≤ C₀ := by
  have hcont := continuous_neg_log_norm_Gamma_one_add_mul_I.continuousOn (s := Set.Icc (-1 : ℝ) 1)
  obtain ⟨t₀, -, ht₀max⟩ :=
    IsCompact.exists_isMaxOn isCompact_Icc ⟨0, by constructor <;> norm_num only⟩ hcont
  rw [isMaxOn_iff] at ht₀max
  exact ⟨-Real.log ‖Complex.Gamma (1 + (t₀ : ℂ) * Complex.I)‖, fun t ht => ht₀max t (abs_le.mp ht)⟩

/-- A fixed constant `C₀` bounds `-log ‖Γ(1+it)‖` by `C₀+π|t|/2` for all
real `t`. Combine compactness on `|t| ≤ 1` with the hyperbolic-sine estimate outside. -/
theorem exists_neg_log_Gamma_one_linear_bound :
    ∃ C₀ : ℝ,
      ∀ t : ℝ, -Real.log ‖Complex.Gamma (1 + (t : ℂ) * Complex.I)‖ ≤ C₀ + Real.pi * |t| / 2 := by
  obtain ⟨C₀, hC₀⟩ := exists_neg_log_Gamma_one_small_bound
  refine ⟨max C₀ 0, fun t => ?_⟩
  by_cases ht : |t| ≤ 1
  · have h1 := hC₀ t ht
    have h2 : C₀ ≤ max C₀ 0 := le_max_left _ _
    have h3 : (0 : ℝ) ≤ Real.pi * |t| / 2 :=
      div_nonneg (mul_nonneg Real.pi_pos.le (abs_nonneg t)) (by norm_num only)
    linarith only [h1, h2, h3]
  · rw [not_le] at ht
    have htne : t ≠ 0 := by
      intro h
      rw [h] at ht
      norm_num only at ht
    have hb := neg_log_norm_Gamma_one_add_mul_I_le htne
    have hpi1 : (1 : ℝ) ≤ Real.pi * |t| := by nlinarith only [Real.pi_gt_three, ht]
    have hlogpos : (0 : ℝ) ≤ Real.log (Real.sqrt (Real.pi * |t|)) := by
      apply Real.log_nonneg
      rw [Real.le_sqrt' (by norm_num only)]
      nlinarith only [hpi1]
    have h4 : (0 : ℝ) ≤ max C₀ 0 := le_max_right _ _
    linarith only [hb, hlogpos, h4]

end PseudoPrime.AnalyticNumberTheory.Gamma
