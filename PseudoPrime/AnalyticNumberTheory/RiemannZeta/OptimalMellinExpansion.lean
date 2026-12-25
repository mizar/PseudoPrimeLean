/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.NumberTheory.Harmonic.GammaDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds

/-! # Right-hand second-order expansions for the Mellin identity -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Right-hand expansion of f at zero with coefficients a, b and c.
The exact remainder multiplier tends to c through positive arguments.
This convention also covers transforms undefined at the pole itself. -/
@[expose]
def MellinExpansion (f : ℝ → ℝ) (a b c : ℝ) : Prop :=
  ∃ r : ℝ → ℝ,
    Filter.Tendsto r (nhdsWithin 0 (Set.Ioi 0)) (nhds c) ∧
      ∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Ioi 0), f x = a + b * x + r x * x ^ 2

/-- Eventual equality to the right of zero preserves all coefficients.
This permits identities proved only in a small open strip. -/
theorem MellinExpansion.congr {f g : ℝ → ℝ} {a b c : ℝ} (hf : MellinExpansion f a b c)
    (he : ∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Ioi 0), f x = g x) : MellinExpansion g a b c := by
  obtain ⟨r, hr, h⟩ := hf
  exact ⟨r, hr, (he.and h).mono fun _ hx ↦ hx.1.symm.trans hx.2⟩

/-- Constants and linear factors have zero quadratic coefficient. -/
theorem mellin_linear (a b : ℝ) : MellinExpansion (fun x ↦ a + b * x) a b 0 := by
  exact
    ⟨fun _ ↦ 0, tendsto_const_nhds, Filter.Eventually.of_forall fun x ↦ by rw [zero_mul, add_zero]⟩

/-- Addition of the exact remainder multipliers adds all three
coefficients. This applies in particular to finite cell sums. -/
theorem MellinExpansion.add {f g : ℝ → ℝ} {a b c d e k : ℝ} (hf : MellinExpansion f a b c)
    (hg : MellinExpansion g d e k) :
    MellinExpansion (fun x ↦ f x + g x) (a + d) (b + e) (c + k) := by
  obtain ⟨r, hr, h⟩ := hf
  obtain ⟨s, hs, j⟩ := hg
  refine ⟨_, hr.add hs, (h.and j).mono fun x hx ↦ ?_⟩
  simp only [hx.1, hx.2]
  ring

/-- Scalar multiplication scales the exact remainder as well. -/
theorem MellinExpansion.scale {f : ℝ → ℝ} {a b c : ℝ} (hf : MellinExpansion f a b c) (k : ℝ) :
    MellinExpansion (fun x ↦ k * f x) (k * a) (k * b) (k * c) := by
  obtain ⟨r, hr, h⟩ := hf
  refine ⟨_, hr.const_mul k, h.mono fun x hx ↦ ?_⟩
  simp only [hx]
  ring

/-- Multiplication includes the product of the two linear terms
in the quadratic coefficient. Higher powers vanish in the limit. -/
theorem MellinExpansion.mul {f g : ℝ → ℝ} {a b c d e k : ℝ} (hf : MellinExpansion f a b c)
    (hg : MellinExpansion g d e k) :
    MellinExpansion (fun x ↦ f x * g x) (a * d) (a * e + b * d) (a * k + b * e + c * d) := by
  obtain ⟨r, hr, h⟩ := hf
  obtain ⟨s, hs, j⟩ := hg
  have ht : Filter.Tendsto (fun x : ℝ ↦ x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := nhdsWithin_le_nhds
  have hl :=
    (((hs.const_mul a).add (((hs.mul ht).const_add e).const_mul b)).add
      (hr.mul (((ht.const_mul e).const_add d).add (hs.mul (ht.pow 2)))))
  norm_num only [mul_zero, add_zero, zero_pow, Nat.succ_ne_zero] at hl
  refine ⟨_, hl, (h.and j).mono fun x hx ↦ ?_⟩
  simp only [hx.1, hx.2]
  ring

/-- Two expansions with the same constant term have equal linear
and quadratic coefficients. Cancel positive powers and take limits. -/
theorem MellinExpansion.unique {f : ℝ → ℝ} {a b c d e : ℝ} (hf : MellinExpansion f a b c)
    (hg : MellinExpansion f a d e) : b = d ∧ c = e := by
  obtain ⟨r, hr, h⟩ := hf
  obtain ⟨s, hs, j⟩ := hg
  have ht : Filter.Tendsto (fun x : ℝ ↦ x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := nhdsWithin_le_nhds
  have he : ∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Ioi 0), b + r x * x = d + s x * x := by
    refine ((h.and j).and self_mem_nhdsWithin).mono fun x hx ↦ ?_
    apply mul_right_cancel₀ (ne_of_gt (Set.mem_Ioi.mp hx.2))
    linear_combination hx.1.2 - hx.1.1
  have hb :=
    tendsto_nhds_unique_of_eventuallyEq ((hr.mul ht).const_add b) ((hs.mul ht).const_add d) he
  simp only [mul_zero, add_zero] at hb
  refine ⟨hb, tendsto_nhds_unique_of_eventuallyEq hr hs ?_⟩
  refine (he.and self_mem_nhdsWithin).mono fun x hx ↦ ?_
  exact
    mul_right_cancel₀ (ne_of_gt (Set.mem_Ioi.mp hx.2))
      (add_left_cancel (hb ▸ hx.1 : d + r x * x = d + s x * x))

/-- An analytic real function admits one quadratic coefficient for
both directions. Two divided differences give the continuous remainder. -/
theorem mellin_analytic {f : ℝ → ℝ} {a b : ℝ} (hf : AnalyticAt ℝ f a) (hd : HasDerivAt f b a) :
    ∃ c : ℝ, ∀ k : ℝ, MellinExpansion (fun x ↦ f (a + k * x)) (f a) (b * k) (c * k ^ 2) := by
  let r := dslope (dslope f a) a
  have hc : ContinuousAt r a := ((hf.dslope a).dslope a).continuousAt
  refine ⟨r a, fun k ↦ ?_⟩
  have ht : Filter.Tendsto (fun x : ℝ ↦ a + k * x) (nhdsWithin 0 (Set.Ioi 0)) (nhds a) := by
    have h : Continuous fun x : ℝ ↦ a + k * x :=
      continuous_const.add (continuous_const.mul continuous_id')
    simpa only [mul_zero, add_zero] using
      (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  refine ⟨_, (hc.tendsto.comp ht).mul_const (k ^ 2), Filter.Eventually.of_forall fun x ↦ ?_⟩
  have h₁ := sub_smul_dslope f a (a + k * x)
  have h₂ := sub_smul_dslope (dslope f a) a (a + k * x)
  rw [dslope_same, hd.deriv] at h₂
  simp only [smul_eq_mul] at h₁ h₂
  simp only [Function.comp_apply, r]
  linear_combination -h₁ - k * x * h₂

/-- The symmetric product detects twice the quadratic coefficient
minus the squared slope. This also applies to the reflected Gamma pair. -/
theorem mellin_reflected {f : ℝ → ℝ} {a b c : ℝ}
    (h : ∀ k : ℝ, MellinExpansion (fun x ↦ f (a + k * x)) 1 (b * k) (c * k ^ 2)) :
    MellinExpansion (fun x ↦ f (a + x) * f (a - x)) 1 0 (2 * c - b ^ 2) := by
  have he := (h 1).mul (h (-1))
  rw [show 2 * c - b ^ 2 = 1 * (c * (-1) ^ 2) + b * 1 * (b * -1) + c * 1 ^ 2 * 1 by ring]
  simpa only [one_mul, mul_one, neg_one_mul, mul_neg, neg_add_cancel, sub_eq_add_neg] using he

/-- The exponential coefficients follow from the constant product
exp(x) exp(-x) = 1 and analyticity, with arbitrary real scaling. -/
theorem mellin_exp (k : ℝ) : MellinExpansion (fun x ↦ Real.exp (k * x)) 1 k (k ^ 2 / 2) := by
  obtain ⟨c, h⟩ := mellin_analytic analyticAt_rexp (Real.hasDerivAt_exp 0)
  rw [Real.exp_zero] at h
  have he := mellin_reflected h
  have h₁ : MellinExpansion (fun _ ↦ (1 : ℝ)) 1 0 (2 * c - 1 ^ 2) := by
    apply he.congr
    exact
      Filter.Eventually.of_forall fun x ↦ by
        rw [zero_add, zero_sub, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h₀ : MellinExpansion (fun _ ↦ (1 : ℝ)) 1 0 0 := by
    simpa only [zero_mul, add_zero] using mellin_linear 1 0
  have hc : c = 1 / 2 := by linarith only [(h₁.unique h₀).2]
  simpa only [zero_add, one_mul, hc, one_div, inv_mul_eq_div] using h k

/-- Restrict the holomorphic Gamma function to the real line at
one, away from every pole. This supplies the second divided difference. -/
theorem gamma_analytic_one : AnalyticAt ℝ Real.Gamma 1 := by
  have h : DifferentiableOn ℂ Complex.Gamma {z : ℂ | 0 < z.re} := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    apply Complex.differentiableAt_Gamma
    intro m he
    change 0 < z.re at hz
    rw [he, Complex.neg_re, Complex.natCast_re] at hz
    exact (not_lt_of_ge (neg_nonpos.mpr (Nat.cast_nonneg m))) hz
  have ha : AnalyticAt ℂ Complex.Gamma 1 :=
    h.analyticAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show 0 < (1 : ℂ).re from zero_lt_one))
  have hb : AnalyticAt ℝ Complex.Gamma (Complex.ofRealCLM 1) := by
    rw [Complex.ofRealCLM_apply, Complex.ofReal_one]
    exact ha.restrictScalars
  have he := (Complex.reCLM.analyticAt _).comp (hb.comp (Complex.ofRealCLM.analyticAt 1))
  simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofRealCLM_apply, Complex.Gamma_ofReal,
    Complex.ofReal_re] using he

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
