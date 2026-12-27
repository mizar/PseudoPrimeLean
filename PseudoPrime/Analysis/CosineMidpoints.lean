/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exact midpoint quadrature for cosine differences -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- The middle of subinterval j in the partition of [0,π] into n
equal parts, indexed from zero. The quadrature uses j < n. -/
noncomputable def cosineMidpoint (n j : ℕ) : ℝ :=
  ((j : ℝ) + 1 / 2) * (Real.pi / n)

/-- At a valid midpoint the denominator 1 - cos θ is positive.
Locate θ in (0,π) and use the decrease of the cosine. -/
theorem cosineMidpoint_pos {n j : ℕ} (hj : j < n) : 0 < 1 - Real.cos (cosineMidpoint n j) := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_le j |>.trans_lt hj)
  have hd := div_pos Real.pi_pos hn
  have ha : 0 < (j : ℝ) + 1 / 2 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg j) (half_pos one_pos)
  have hc : (j : ℝ) + 1 ≤ n := by
    simpa only [Nat.cast_succ] using (Nat.cast_le (α := ℝ)).mpr (Nat.succ_le_of_lt hj)
  have hb := mul_le_mul_of_nonneg_right (show (j : ℝ) + 1 / 2 ≤ n by linarith only [hc]) hd.le
  rw [mul_div_cancel₀ Real.pi hn.ne'] at hb
  have h := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) hb (mul_pos ha hd)
  rw [Real.cos_zero] at h
  exact sub_pos.mpr h

/-- A positive frequency below 2n gives a step strictly between 0 and 2π.
This permits cancellation of the sine multiplier in the midpoint sum. -/
private theorem cosine_step_sin {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (hlt : m < 2 * n) :
    0 < Real.sin ((m : ℝ) * (Real.pi / n) / 2) := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hp := div_pos Real.pi_pos hn'
  have ht := (Nat.cast_lt (α := ℝ)).mpr hlt
  rw [Nat.cast_mul, Nat.cast_two] at ht
  have he := mul_lt_mul_of_pos_right ht hp
  rw [mul_assoc 2, mul_div_cancel₀ _ hn'.ne'] at he
  exact
    Real.sin_pos_of_pos_of_lt_pi (half_pos (mul_pos (Nat.cast_pos.mpr hm) hp))
      (by linarith only [he])

/-- For step a and phase a/2 the trigonometric progression telescopes
to half the sine of n times the step. This avoids a parity split. -/
private theorem cosine_step_sum (n : ℕ) (a : ℝ) :
    2 * (Real.sin (a / 2) * ∑ i ∈ Finset.range n, Real.cos (a * i + a / 2)) = Real.sin (n * a) := by
  rw [Real.sin_mul_sum_cos, show ((n : ℝ) - 1) * a / 2 + a / 2 = n * a / 2 by ring]
  have h := Real.sin_two_mul (n * a / 2)
  rw [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] at h
  rw [← mul_assoc, ← h]

/-- The first 2n-1 nonconstant cosines have zero sum on n midpoints.
Apply the progression formula with step mπ/n and cancel its positive sine. -/
theorem sum_cosineMidpoint {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (hlt : m < 2 * n) :
    ∑ j ∈ Finset.range n, Real.cos (m * cosineMidpoint n j) = 0 := by
  have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have h := cosine_step_sum n (m * (Real.pi / n))
  rw [mul_left_comm (n : ℝ) (m : ℝ), mul_div_cancel₀ Real.pi hn', Real.sin_nat_mul_pi] at h
  have h' :=
    (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left two_ne_zero)).resolve_left
      (cosine_step_sin hn hm hlt).ne'
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h'
  rw [cosineMidpoint]
  congr 1
  ring

/-- The mode of degree m at θ divided by the first mode. For the
sample angles its denominator is positive and it has mean m up to 2n. -/
noncomputable def cosineQuotient (m : ℕ) (θ : ℝ) : ℝ :=
  (1 - Real.cos (m * θ)) / (1 - Real.cos θ)

/-- The sum of the normalized mode over the n midpoints. The sum
is left unscaled so that exactness reads as the product n times m. -/
noncomputable def cosineSample (n m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, cosineQuotient m (cosineMidpoint n j)

/-- Adjacent cosines satisfy a three-term identity by the addition
formulas. This is the numerator of the second difference. -/
private theorem cosine_mode_add (x θ : ℝ) :
    (1 - Real.cos (x + θ)) - 2 * (1 - Real.cos x) + (1 - Real.cos (x - θ)) =
      2 * Real.cos x * (1 - Real.cos θ) := by
  rw [Real.cos_add, Real.cos_sub]
  ring

/-- The second difference in frequency is twice the middle cosine
when cos θ is smaller than one. Divide the three-term identity. -/
private theorem cosine_quotient_step (m : ℕ) {θ : ℝ} (ht : 0 < 1 - Real.cos θ) :
    cosineQuotient (m + 2) θ - 2 * cosineQuotient (m + 1) θ + cosineQuotient m θ =
      2 * Real.cos ((m + 1 : ℕ) * θ) := by
  have h := cosine_mode_add (((m + 1 : ℕ) : ℝ) * θ) θ
  have hp : ((m + 1 : ℕ) : ℝ) * θ + θ = ((m + 2 : ℕ) : ℝ) * θ := by
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_two]
    ring
  have hm : ((m + 1 : ℕ) : ℝ) * θ - θ = m * θ := by
    rw [Nat.cast_succ]
    ring
  rw [hp, hm] at h
  rw [cosineQuotient, cosineQuotient, cosineQuotient, ← mul_div_assoc, ← sub_div, ← add_div, h,
    mul_div_cancel_right₀ _ ht.ne']

/-- For m+2 ≤ 2n the sampled mode has zero second difference in m.
Sum the pointwise identity and cancel the middle cosine. -/
private theorem cosine_sample_step {n m : ℕ} (hn : 0 < n) (hm : m + 2 ≤ 2 * n) :
    cosineSample n (m + 2) - 2 * cosineSample n (m + 1) + cosineSample n m = 0 := by
  rw [cosineSample, cosineSample, cosineSample, Finset.mul_sum, ← Finset.sum_sub_distrib, ←
    Finset.sum_add_distrib]
  have h := sum_cosineMidpoint hn (Nat.succ_pos m) (Nat.lt_of_succ_le hm)
  refine
    Eq.trans
      (Finset.sum_congr rfl fun j hj =>
        cosine_quotient_step m (cosineMidpoint_pos (Finset.mem_range.mp hj)))
      ?_
  rw [← Finset.mul_sum, h, mul_zero]

/-- The constant harmonic contributes zero at every midpoint.
This starts the recurrence for exactness. -/
private theorem cosine_sample_zero (n : ℕ) : cosineSample n 0 = 0 := by
  simp only [cosineSample, cosineQuotient, Nat.cast_zero, zero_mul, Real.cos_zero, sub_self,
    zero_div, Finset.sum_const_zero]

/-- The first harmonic contributes one at every midpoint. Cancel the
nonzero denominator and count the n terms. -/
private theorem cosine_sample_one (n : ℕ) : cosineSample n 1 = (n : ℝ) := by
  have he : cosineSample n 1 = ∑ _j ∈ Finset.range n, (1 : ℝ) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [cosineQuotient, Nat.cast_one, one_mul,
      div_self (cosineMidpoint_pos (Finset.mem_range.mp hj)).ne']
  rw [he, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

/-- For n > 0 the unscaled sum of a normalized mode of degree
m ≤ 2n equals n times m. Use the first two values and the zero
second difference to propagate exactness to the last exact mode. -/
theorem cosineSample_exact {n m : ℕ} (hn : 0 < n) (hm : m ≤ 2 * n) :
    cosineSample n m = (n : ℝ) * m := by
  induction m using Nat.twoStepInduction with
  | zero => rw [cosine_sample_zero, Nat.cast_zero, mul_zero]
  | one => rw [cosine_sample_one, Nat.cast_one, mul_one]
  | more m ih ih' =>
    have h1 := Nat.le_of_succ_le hm
    have h := cosine_sample_step hn hm
    rw [ih (Nat.le_of_succ_le h1), ih' h1] at h
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_two] at h ⊢
    linarith only [h]

/-- At twice the sample count every cosine is -1. This gives the
exact sum of the weights and witnesses sharp amplification. -/
theorem cosineMidpoint_top {n : ℕ} (hn : 0 < n) (j : ℕ) :
    Real.cos (((2 * n : ℕ) : ℝ) * cosineMidpoint n j) = -1 := by
  have hp : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rw [cosineMidpoint, Nat.cast_mul, Nat.cast_two, mul_assoc, mul_left_comm (n : ℝ),
    mul_div_cancel₀ Real.pi hp]
  rw [show 2 * (((j : ℝ) + 1 / 2) * Real.pi) = j * (2 * Real.pi) + Real.pi by ring]
  exact Real.cos_nat_mul_two_pi_add_pi j

/-- Reflecting an index m ≤ 4n across the largest exact mode leaves
all samples unchanged. Each angle times 4n is a multiple of 2π. -/
private theorem cosine_sample_reflect {n m : ℕ} (hn : 0 < n) (hm : m ≤ 4 * n) :
    cosineSample n (4 * n - m) = cosineSample n m := by
  have hp : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  refine Finset.sum_congr rfl fun j _ => ?_
  have he : ((4 * n : ℕ) : ℝ) * cosineMidpoint n j = ((2 * j + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
    simp only [cosineMidpoint, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    rw [mul_assoc, mul_left_comm (n : ℝ), mul_div_cancel₀ Real.pi hp]
    ring
  rw [cosineQuotient, cosineQuotient, Nat.cast_sub hm, sub_mul, he, Real.cos_nat_mul_two_pi_sub]

/-- A normalized mode is nonnegative at each midpoint, including the
zero mode. Sum the pointwise cosine bounds without an exactness condition. -/
theorem cosineSample_nonneg (n m : ℕ) : 0 ≤ cosineSample n m := by
  exact
    Finset.sum_nonneg fun j hj =>
      div_nonneg (sub_nonneg.mpr (Real.cos_le_one _))
        (cosineMidpoint_pos (Finset.mem_range.mp hj)).le

/-- Twice the sample count maximizes each normalized mode because
the cosine there is -1. This controls all higher frequencies at once. -/
theorem cosineSample_le_top {n : ℕ} (hn : 0 < n) (m : ℕ) :
    cosineSample n m ≤ cosineSample n (2 * n) := by
  refine Finset.sum_le_sum fun j hj => ?_
  rw [cosineQuotient, cosineQuotient, cosineMidpoint_top hn]
  exact
    div_le_div_of_nonneg_right (sub_le_sub_left (Real.neg_one_le_cos _) _)
      (cosineMidpoint_pos (Finset.mem_range.mp hj)).le

/-- At degrees m ≥ 2n the sample deficit lies between zero and
2n times the excess degree. Reflect up to 4n and use positivity later. -/
private theorem cosine_sample_deficit {n m : ℕ} (hn : 0 < n) (hm : 2 * n ≤ m) :
    (n : ℝ) * m - cosineSample n m ≤ 2 * n * ((m : ℝ) - 2 * n) := by
  by_cases hl : m ≤ 4 * n
  · have hb : 4 * n - m ≤ 2 * n := by
      apply Nat.sub_le_iff_le_add.mpr
      calc
        4 * n = 2 * n + 2 * n := by ring
        _ ≤ 2 * n + m := Nat.add_le_add_left hm _
    rw [← cosine_sample_reflect hn hl, cosineSample_exact hn hb, Nat.cast_sub hl, Nat.cast_mul,
      Nat.cast_ofNat]
    exact le_of_eq (by ring)
  · have hh := (Nat.cast_le (α := ℝ)).mpr (le_of_not_ge hl)
    rw [Nat.cast_mul, Nat.cast_ofNat] at hh
    linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg n), cosineSample_nonneg n m]

/-- The pointwise sample deficit is at most twice n times the positive
part of the excess over degree 2n. This is the estimate needed for
unbounded cosine series. -/
theorem cosineSample_error {n : ℕ} (hn : 0 < n) (m : ℕ) :
    |(n : ℝ) * m - cosineSample n m| ≤ 2 * n * max ((m : ℝ) - 2 * n) 0 := by
  rcases le_total m (2 * n) with hm | hm
  · rw [cosineSample_exact hn hm, sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg n)) (le_max_right _ _)
  · have hb :=
      (cosineSample_le_top hn m).trans
        ((cosineSample_exact hn le_rfl).le.trans
          (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) (Nat.cast_nonneg n)))
    rw [abs_of_nonneg (sub_nonneg.mpr hb)]
    exact
      (cosine_sample_deficit hn hm).trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (mul_nonneg zero_le_two (Nat.cast_nonneg n)))

/-- Weighted average of f on n half-circle midpoints. The reciprocal
first mode gives exact first moments for the first 2n cosine differences. -/
noncomputable def cosineRule (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  (∑ j ∈ Finset.range n, f (cosineMidpoint n j) / (1 - Real.cos (cosineMidpoint n j))) / n

/-- Each frequency m ≤ 2n is recovered as m by the n-point rule.
Cancel the factor n in the unscaled exactness theorem. -/
theorem cosineRule_exact {n m : ℕ} (hn : 0 < n) (hm : m ≤ 2 * n) :
    cosineRule n (fun θ => 1 - Real.cos (m * θ)) = m := by
  change cosineSample n m / n = (m : ℝ)
  rw [cosineSample_exact hn hm, mul_comm, mul_div_cancel_right₀ _ (Nat.cast_pos.mpr hn).ne']

/-- For a constant c the n-point rule returns n times c. Apply exactness
to the maximum mode whose values are all two. -/
theorem cosineRule_const {n : ℕ} (hn : 0 < n) (c : ℝ) : cosineRule n (fun _ => c) = n * c := by
  have he :
    cosineRule n (fun _ => c) =
      c / 2 * cosineRule n (fun θ => 1 - Real.cos (((2 * n : ℕ) : ℝ) * θ)) := by
    rw [cosineRule, cosineRule, ← mul_div_assoc, Finset.mul_sum]
    refine congrArg (fun t : ℝ => t / n) (Finset.sum_congr rfl fun j _ => ?_)
    rw [cosineMidpoint_top hn]
    ring
  rw [he, cosineRule_exact hn le_rfl, Nat.cast_mul, Nat.cast_two]
  ring

/-- If two real data functions differ by at most ε on the n midpoints
their weighted values differ by at most n ε. Compare the absolute
differences with constant data using positive denominators. -/
theorem cosineRule_stability {n : ℕ} (hn : 0 < n) {f g : ℝ → ℝ} {ε : ℝ}
    (h : ∀ j < n, |f (cosineMidpoint n j) - g (cosineMidpoint n j)| ≤ ε) :
    |cosineRule n f - cosineRule n g| ≤ n * ε := by
  rw [← cosineRule_const hn ε, cosineRule, cosineRule, cosineRule, ← sub_div, ←
    Finset.sum_sub_distrib, abs_div, show |(n : ℝ)| = n from abs_of_nonneg (Nat.cast_nonneg n)]
  refine
    div_le_div_of_nonneg_right (le_trans (Finset.abs_sum_le_sum_abs _ _) ?_) (Nat.cast_nonneg n)
  refine Finset.sum_le_sum fun j hj => ?_
  have hp := cosineMidpoint_pos (Finset.mem_range.mp hj)
  rw [← sub_div, abs_div, abs_of_pos hp]
  exact div_le_div_of_nonneg_right (h j (Finset.mem_range.mp hj)) hp.le

end PseudoPrime.Analysis
