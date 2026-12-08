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

/-- Joining two smooth pieces of one continuous function cancels the shared
function value. The first derivative contributes its left value minus its
right value at the shared endpoint. -/
theorem cosine_integral_two_pieces {a b c t : ℝ} {f d₁ d₂ q₁ q₂ : ℝ → ℝ}
    (hf₁ : ContinuousOn f (Set.uIcc a b)) (hf₂ : ContinuousOn f (Set.uIcc b c))
    (hd₁ : ContinuousOn d₁ (Set.uIcc a b)) (hd₂ : ContinuousOn d₂ (Set.uIcc b c))
    (hfd₁ : ∀ x ∈ Set.Ioo (min a b) (max a b), HasDerivAt f (d₁ x) x)
    (hfd₂ : ∀ x ∈ Set.Ioo (min b c) (max b c), HasDerivAt f (d₂ x) x)
    (hdq₁ : ∀ x ∈ Set.Ioo (min a b) (max a b), HasDerivAt d₁ (q₁ x) x)
    (hdq₂ : ∀ x ∈ Set.Ioo (min b c) (max b c), HasDerivAt d₂ (q₂ x) x)
    (hq₁ : IntervalIntegrable q₁ MeasureTheory.volume a b)
    (hq₂ : IntervalIntegrable q₂ MeasureTheory.volume b c) :
    t ^ 2 * (∫ x in a..c, f x * Real.cos (x * t)) =
      t * (f c * Real.sin (c * t) - f a * Real.sin (a * t)) + d₂ c * Real.cos (c * t) -
            d₁ a * Real.cos (a * t) +
          (d₁ b - d₂ b) * Real.cos (b * t) -
        (∫ x in a..b, q₁ x * Real.cos (x * t)) -
        ∫ x in b..c, q₂ x * Real.cos (x * t) := by
  have hcos : Continuous (fun x : ℝ ↦ Real.cos (x * t)) :=
    Real.continuous_cos.comp' (continuous_id'.mul_const t)
  have h₁ := cosine_integral_twice (t := t) hf₁ hd₁ hfd₁ hdq₁ hq₁
  have h₂ := cosine_integral_twice (t := t) hf₂ hd₂ hfd₂ hdq₂ hq₂
  have hmul : (f * (fun x : ℝ ↦ Real.cos (x * t))) = (fun x ↦ f x * Real.cos (x * t)) :=
    funext fun x ↦ Pi.mul_apply f _ x
  have hab : IntervalIntegrable (fun x ↦ f x * Real.cos (x * t)) MeasureTheory.volume a b := by
    simpa only [hmul] using (hf₁.mul hcos.continuousOn).intervalIntegrable
  have hbc : IntervalIntegrable (fun x ↦ f x * Real.cos (x * t)) MeasureTheory.volume b c := by
    simpa only [hmul] using (hf₂.mul hcos.continuousOn).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals hab hbc]
  linear_combination h₁ + h₂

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

private theorem abs_cos_mul_le (a t : ℝ) : |a * Real.cos t| ≤ |a| := by
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

/-- For a continuous piecewise smooth function with vanishing sine endpoint
terms, the cosine integral times the inverse-square denominator is bounded
by its absolute mass, endpoint slopes, interior jumps and integrated curvature. -/
theorem cosine_partition_inverse_sq {n : ℕ} {a : ℕ → ℝ} {f : ℝ → ℝ} {d q : ℕ → ℝ → ℝ} {t : ℝ}
    (ha : Monotone a) (hf : Continuous f) (hleft : f (a 0) * Real.sin (a 0 * t) = 0)
    (hright : f (a (n + 1)) * Real.sin (a (n + 1) * t) = 0)
    (hd : ∀ j < n + 1, ContinuousOn (d j) (Set.uIcc (a j) (a (j + 1))))
    (hfd :
      ∀ j < n + 1,
        ∀ x ∈ Set.Ioo (min (a j) (a (j + 1))) (max (a j) (a (j + 1))), HasDerivAt f (d j x) x)
    (hdq :
      ∀ j < n + 1,
        ∀ x ∈ Set.Ioo (min (a j) (a (j + 1))) (max (a j) (a (j + 1))), HasDerivAt (d j) (q j x) x)
    (hq : ∀ j < n + 1, IntervalIntegrable (q j) MeasureTheory.volume (a j) (a (j + 1))) :
    (1 / 4 + t ^ 2) * |∫ x in a 0..a (n + 1), f x * Real.cos (x * t)| ≤
      (∫ x in a 0..a (n + 1), |f x|) / 4 + |d n (a (n + 1))| + |d 0 (a 0)| +
        (∑ j ∈ Finset.range n, |d j (a (j + 1)) - d (j + 1) (a (j + 1))|) +
        ∑ j ∈ Finset.range (n + 1), ∫ x in a j..a (j + 1), |q j x| := by
  let I := ∫ x in a 0..a (n + 1), f x * Real.cos (x * t)
  let U := d n (a (n + 1)) * Real.cos (a (n + 1) * t)
  let V := d 0 (a 0) * Real.cos (a 0 * t)
  let J (j : ℕ) := (d j (a (j + 1)) - d (j + 1) (a (j + 1))) * Real.cos (a (j + 1) * t)
  let Q (j : ℕ) := ∫ x in a j..a (j + 1), q j x * Real.cos (x * t)
  have he := cosine_integral_partition (t := t) hf hd hfd hdq hq
  rw [hleft, hright, sub_self, mul_zero, zero_add] at he
  change t ^ 2 * I = U - V + (∑ j ∈ Finset.range n, J j) - ∑ j ∈ Finset.range (n + 1), Q j at he
  have enorm : t ^ 2 * |I| = |t ^ 2 * I| := by rw [abs_mul, abs_of_nonneg (sq_nonneg t)]
  have hsub (x y : ℝ) : |x - y| ≤ |x| + |y| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le x (-y)
  have htri :
    |U - V + (∑ j ∈ Finset.range n, J j) - ∑ j ∈ Finset.range (n + 1), Q j| ≤
      |U| + |V| + |∑ j ∈ Finset.range n, J j| + |∑ j ∈ Finset.range (n + 1), Q j| := by
    linarith only [hsub (U - V + ∑ j ∈ Finset.range n, J j) (∑ j ∈ Finset.range (n + 1), Q j),
      abs_add_le (U - V) (∑ j ∈ Finset.range n, J j), hsub U V]
  have hJ :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum (s := Finset.range n)
        (fun j _ ↦ abs_cos_mul_le (d j (a (j + 1)) - d (j + 1) (a (j + 1))) (a (j + 1) * t)))
  have hQ :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum (s := Finset.range (n + 1))
        (fun j hj ↦
          abs_cosine_integral_le (t := t) (ha (Nat.le_succ j)) (hq j (Finset.mem_range.mp hj))))
  have hUV :=
    add_le_add (abs_cos_mul_le (d n (a (n + 1))) (a (n + 1) * t))
      (abs_cos_mul_le (d 0 (a 0)) (a 0 * t))
  have h2 := htri.trans (add_le_add (add_le_add hUV hJ) hQ)
  have ht2 : t ^ 2 * |I| ≤ _ := (enorm.trans (congrArg abs he)).le.trans h2
  have hmass : |I| ≤ ∫ x in a 0..a (n + 1), |f x| :=
    abs_cosine_integral_le (ha (Nat.zero_le _)) (hf.intervalIntegrable _ _)
  change (1 / 4 + t ^ 2) * |I| ≤ _
  linarith only [ht2, hmass]

end PseudoPrime.AnalyticNumberTheory.General
