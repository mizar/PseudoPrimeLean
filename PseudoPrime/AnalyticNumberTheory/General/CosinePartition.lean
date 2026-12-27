/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith

/-! # Twice-integrated cosine transforms on finite partitions -/

public section

namespace PseudoPrime.AnalyticNumberTheory.General

/-- Integrate a cosine transform twice over one smooth interval.
The first derivative is specified on the interior and has one-sided
values at the endpoints. Those values account for jumps between pieces. -/
theorem cosine_integral_twice {a b t : ℝ} {f d q : ℝ → ℝ} (hf : ContinuousOn f (Set.uIcc a b))
    (hd : ContinuousOn d (Set.uIcc a b))
    (hfd : ∀ x ∈ Set.Ioo (min a b) (max a b), HasDerivAt f (d x) x)
    (hdq : ∀ x ∈ Set.Ioo (min a b) (max a b), HasDerivAt d (q x) x)
    (hq : IntervalIntegrable q MeasureTheory.volume a b) :
    t ^ 2 * (∫ x in a..b, f x * Real.cos (x * t)) =
      t * (f b * Real.sin (b * t) - f a * Real.sin (a * t)) + d b * Real.cos (b * t) -
        d a * Real.cos (a * t) -
        ∫ x in a..b, q x * Real.cos (x * t) := by
  have hs (x : ℝ) : HasDerivAt (fun y : ℝ ↦ Real.sin (y * t)) (Real.cos (x * t) * t) x := by
    simpa only [id_eq, one_mul] using ((hasDerivAt_id x).mul_const t).sin
  have hc (x : ℝ) : HasDerivAt (fun y : ℝ ↦ Real.cos (y * t)) (-Real.sin (x * t) * t) x := by
    simpa only [id_eq, one_mul] using ((hasDerivAt_id x).mul_const t).cos
  have hsin : Continuous (fun x : ℝ ↦ Real.sin (x * t)) :=
    Real.continuous_sin.comp' (continuous_id'.mul_const t)
  have hcos : Continuous (fun x : ℝ ↦ Real.cos (x * t)) :=
    Real.continuous_cos.comp' (continuous_id'.mul_const t)
  have h₁ :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hf hsin.continuousOn hfd
      (fun x _ ↦ hs x) hd.intervalIntegrable ((hcos.mul_const t).intervalIntegrable a b)
  have h₂ :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hd hcos.continuousOn hdq
      (fun x _ ↦ hc x) hq ((hsin.neg.mul_const t).intervalIntegrable a b)
  have he₁ :
    (∫ x in a..b, f x * (Real.cos (x * t) * t)) = t * ∫ x in a..b, f x * Real.cos (x * t) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    ring
  have he₂ :
    (∫ x in a..b, d x * (-Real.sin (x * t) * t)) = -t * ∫ x in a..b, d x * Real.sin (x * t) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    ring
  rw [he₁] at h₁
  rw [he₂] at h₂
  linear_combination t * h₁ + h₂

/-- Sum twice-integrated cosine identities over a finite partition with
one more cell than interior nodes. Function values telescope, while the
one-sided first derivatives enter through their differences at the nodes. -/
theorem cosine_integral_partition {n : ℕ} {a : ℕ → ℝ} {f : ℝ → ℝ} {d q : ℕ → ℝ → ℝ} {t : ℝ}
    (hf : Continuous f) (hd : ∀ j < n + 1, ContinuousOn (d j) (Set.uIcc (a j) (a (j + 1))))
    (hfd :
      ∀ j < n + 1,
        ∀ x ∈ Set.Ioo (min (a j) (a (j + 1))) (max (a j) (a (j + 1))), HasDerivAt f (d j x) x)
    (hdq :
      ∀ j < n + 1,
        ∀ x ∈ Set.Ioo (min (a j) (a (j + 1))) (max (a j) (a (j + 1))), HasDerivAt (d j) (q j x) x)
    (hq : ∀ j < n + 1, IntervalIntegrable (q j) MeasureTheory.volume (a j) (a (j + 1))) :
    t ^ 2 * (∫ x in a 0..a (n + 1), f x * Real.cos (x * t)) =
      t * (f (a (n + 1)) * Real.sin (a (n + 1) * t) - f (a 0) * Real.sin (a 0 * t)) +
              d n (a (n + 1)) * Real.cos (a (n + 1) * t) -
            d 0 (a 0) * Real.cos (a 0 * t) +
          (∑ j ∈ Finset.range n,
            (d j (a (j + 1)) - d (j + 1) (a (j + 1))) * Real.cos (a (j + 1) * t)) -
        ∑ j ∈ Finset.range (n + 1), ∫ x in a j..a (j + 1), q j x * Real.cos (x * t) := by
  let F (j : ℕ) := f (a j) * Real.sin (a j * t)
  let A (j : ℕ) := d j (a (j + 1)) * Real.cos (a (j + 1) * t)
  let B (j : ℕ) := d j (a j) * Real.cos (a j * t)
  have hv : Continuous (fun x ↦ f x * Real.cos (x * t)) :=
    hf.mul (Real.continuous_cos.comp' (continuous_id'.mul_const t))
  have hs :=
    intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume) (a := a) (n :=
      n + 1) (fun j _ ↦ hv.intervalIntegrable (a j) (a (j + 1)))
  rw [← hs, Finset.mul_sum]
  have hi (j : ℕ) (hj : j ∈ Finset.range (n + 1)) :
    t ^ 2 * (∫ x in a j..a (j + 1), f x * Real.cos (x * t)) =
      t * (F (j + 1) - F j) + A j - B j - ∫ x in a j..a (j + 1), q j x * Real.cos (x * t) :=
    cosine_integral_twice hf.continuousOn (hd j (Finset.mem_range.mp hj))
      (hfd j (Finset.mem_range.mp hj)) (hdq j (Finset.mem_range.mp hj))
      (hq j (Finset.mem_range.mp hj))
  rw [Finset.sum_congr rfl hi]
  have hF : (∑ j ∈ Finset.range (n + 1), t * (F (j + 1) - F j)) = t * (F (n + 1) - F 0) := by
    rw [← Finset.mul_sum, Finset.sum_range_sub]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, hF,
    Finset.sum_range_succ A, Finset.sum_range_succ' B]
  simp only [sub_mul, A, B, F, Finset.sum_sub_distrib]
  ring

/-- A cosine factor does not increase the absolute integral on an ordered interval. -/
theorem abs_cosine_integral_le {a b t : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f MeasureTheory.volume a b) :
    |∫ x in a..b, f x * Real.cos (x * t)| ≤ ∫ x in a..b, |f x| := by
  have hc : Continuous (fun x : ℝ ↦ Real.cos (x * t)) :=
    Real.continuous_cos.comp' (continuous_id'.mul_const t)
  have hp := hf.mul_continuousOn hc.continuousOn
  refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
  apply intervalIntegral.integral_mono_on hab hp.abs hf.abs
  intro x _
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

end PseudoPrime.AnalyticNumberTheory.General
