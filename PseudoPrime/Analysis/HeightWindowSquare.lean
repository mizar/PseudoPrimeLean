/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.HeightWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A mean square from finite height windows -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- For a finite interval [a,b) and real f with f and f² integrable,
integrate the inequality 2IMf ≤ M²f² + I² with I a real number
and M = b−a. The scaled form avoids division in Cauchy-Schwarz. -/
private theorem height_variance_aux {f : ℝ → ℝ} {a b : ℝ} (hf : MeasureTheory.Integrable f)
    (hg : MeasureTheory.Integrable (fun t => f t * f t)) (I : ℝ) :
    2 * I * (b - a) * (∫ t in Set.Ico a b, f t) ≤
      (b - a) ^ 2 * (∫ t in Set.Ico a b, f t * f t) + max (b - a) 0 * I ^ 2 := by
  have hc : MeasureTheory.IntegrableOn (fun _ : ℝ => I ^ 2) (Set.Ico a b) :=
    MeasureTheory.integrableOn_const measure_Ico_lt_top.ne eNorm_ne_top
  have hl := hf.integrableOn (s := Set.Ico a b)
  have hr := hg.integrableOn (s := Set.Ico a b)
  have he := MeasureTheory.setIntegral_const (μ := MeasureTheory.volume) (s := Set.Ico a b) (I ^ 2)
  rw [Real.volume_real_Ico, smul_eq_mul] at he
  rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul, ← he, ←
    MeasureTheory.integral_add (hr.const_mul _) hc]
  apply MeasureTheory.integral_mono (hl.const_mul _) ((hr.const_mul _).add hc)
  intro t
  simp only [Pi.add_apply]
  linarith only [sq_nonneg ((b - a) * f t - I)]

/-- If f and f² are integrable on ℝ and f is zero outside [a,b)
with a < b, its squared integral is bounded by (b−a) times the
integral of f². Apply the scaled inequality at the full integral.
This version works for the discontinuous prefix differences. -/
theorem integral_sq_le_of_interval {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : MeasureTheory.Integrable f) (hg : MeasureTheory.Integrable (fun t => f t * f t))
    (hz : ∀ t ∉ Set.Ico a b, f t = 0) : (∫ t, f t) ^ 2 ≤ (b - a) * ∫ t, f t * f t := by
  have h := height_variance_aux (a := a) (b := b) hf hg (∫ t, f t)
  have hz' : ∀ t ∉ Set.Ico a b, f t * f t = 0 := fun t ht => mul_eq_zero_of_left (hz t ht) _
  rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hz',
    max_eq_left (sub_nonneg.mpr hab.le)] at h
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hab)
  linarith only [h]

/-- For real weights v at finitely many heights γ in the range [0,R],
use the moving sum of width d to form (R+d)/d² times its square integral.
This quantity bounds the squared total and can be evaluated from the
changes of two prefixes without enumerating pairs. -/
noncomputable def heightWindowMass {ι : Type*} (s : Finset ι) (γ v : ι → ℝ) (R d : ℝ) : ℝ :=
  (R + d) / d ^ 2 * ∫ t, heightWindow s γ v d t * heightWindow s γ v d t

/-- With positive d and all heights in [0,R], the sum of any real
weights has square at most the mass of the window. Integrate over
the enlarged support and cancel the square of the window width.
This is used for each of the sine and cosine coordinates. -/
theorem sum_sq_le_heightWindowMass {ι : Type*} (s : Finset ι) (γ v : ι → ℝ) {R d : ℝ} (hR : 0 ≤ R)
    (hd : 0 < d) (hγ : ∀ i ∈ s, γ i ∈ Set.Icc 0 R) :
    (∑ i ∈ s, v i) ^ 2 ≤ heightWindowMass s γ v R d := by
  have h :=
    integral_sq_le_of_interval ((neg_neg_of_pos hd).trans_le hR)
      (integrable_heightWindow s γ v hd.le) (integrable_heightWindow_mul s γ v v hd.le)
      (fun _ ht => heightWindow_off s γ v hd.le hγ ht)
  rw [integral_heightWindow s γ v hd.le, mul_pow, sub_neg_eq_add] at h
  rw [heightWindowMass, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hd 2), mul_comm _ (d ^ 2)]
  exact h

/-- With nonnegative width, the window mass equals the normalized
ordered pair sum with triangular weights. Use the product integral
to relate a statistic of differences to a one-dimensional calculation. -/
theorem heightWindowMass_eq_sum {ι : Type*} (s : Finset ι) (γ v : ι → ℝ) (R : ℝ) {d : ℝ}
    (hd : 0 ≤ d) :
    heightWindowMass s γ v R d =
      (R + d) / d ^ 2 * ∑ i ∈ s, ∑ j ∈ s, max (d - |γ i - γ j|) 0 * (v i * v j) := by
  rw [heightWindowMass, integral_heightWindow_mul s γ v v hd]

end PseudoPrime.Analysis
