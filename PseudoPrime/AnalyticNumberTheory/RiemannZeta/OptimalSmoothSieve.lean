/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSignedSieve

/-! # Two uniform shifts of the signed Selberg remainder -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Each fractional part on an increasing affine ray is locally
integrable as the difference of two monotone functions. -/
private theorem shift_fract_integrable (a : ℝ) {B : ℝ} (hb : 0 ≤ B) (q : ℕ) (c d : ℝ) :
    IntervalIntegrable (fun t ↦ Int.fract ((a + B * t) / q)) MeasureTheory.volume c d := by
  have hm : Monotone (fun t : ℝ ↦ (a + B * t) / q) := fun _ _ h ↦
    div_le_div_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left h hb))
      (Nat.cast_nonneg q)
  have hf : Monotone (fun t : ℝ ↦ (⌊(a + B * t) / q⌋ : ℝ)) := fun _ _ h ↦
    Int.cast_le.mpr (Int.floor_mono (hm h))
  exact (hm.intervalIntegrable).sub hf.intervalIntegrable

/-- The shifted difference of two endpoint fractions is integrable
on every compact interval. This permits averaging separately by modulus. -/
theorem shift_remainder_integrable (a b : ℝ) {B : ℝ} (hb : 0 ≤ B) (q : ℕ) (c d : ℝ) :
    IntervalIntegrable (fun t ↦ intervalRemainder (a + B * t) (b + B * t) q) MeasureTheory.volume c
      d := by
  exact (shift_fract_integrable a hb q c d).sub (shift_fract_integrable b hb q c d)

/-- A unit average of a locally integrable function is continuous
in the initial point by subtraction of primitive values. -/
theorem unit_shift_continuous {f : ℝ → ℝ}
    (hf : ∀ c d, IntervalIntegrable f MeasureTheory.volume c d) :
    Continuous (fun u ↦ ∫ v in (0 : ℝ)..1, f (u + v)) := by
  have hc := intervalIntegral.continuous_primitive hf 0
  have he (u : ℝ) :
    (∫ v in (0 : ℝ)..1, f (u + v)) = (∫ t in (0 : ℝ)..u + 1, f t) - ∫ t in (0 : ℝ)..u, f t := by
    rw [intervalIntegral.integral_comp_add_left, add_zero,
      intervalIntegral.integral_interval_sub_left (hf 0 _) (hf 0 _)]
  simp only [he]
  exact (hc.comp (continuous_id'.add continuous_const)).sub hc

/-- A lower bound for a shift throughout [0,2] remains a lower bound
after averaging the sum of two independent uniform coordinates. -/
private theorem le_double_shift {f : ℝ → ℝ} {C : ℝ}
    (hf : ∀ c d, IntervalIntegrable f MeasureTheory.volume c d)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 2, C ≤ f t) :
    C ≤ ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, f (u + v) := by
  have he : (∫ _ in (0 : ℝ)..1, C) = C := by
    rw [intervalIntegral.integral_const, sub_zero, one_smul]
  apply he.ge.trans
  apply
    intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
      ((unit_shift_continuous hf).intervalIntegrable 0 1)
  intro u hu
  have hi := (hf u (u + 1)).comp_add_left u
  rw [sub_self, add_sub_cancel_left] at hi
  apply he.ge.trans
  apply intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hi
  intro v hv
  exact h _ ⟨add_nonneg hu.1 hv.1, by linarith only [hu.2, hv.2]⟩

/-- The smoothed signed remainder at modulus q averages the two
endpoint fractions over a triangular translation of width 2B. -/
@[expose]
noncomputable def smoothRemainder (a b B : ℝ) (q : ℕ) : ℝ :=
  ∫ u in (0 : ℝ)..1,
    ∫ v in (0 : ℝ)..1, intervalRemainder (a - 2 * B + B * (u + v)) (b + B * (u + v)) q

/-- The smoothed sieve error sums the signed contributions of all
moduli with their Selberg coefficients. No absolute values are taken
inside the sum. -/
@[expose]
noncomputable def smoothSieveError (z : ℕ) (a b B : ℝ) : ℝ :=
  ∑ q ∈ (windowPrimorial z).divisors,
    BoundingSieve.lambdaSquared (windowWeight z) q * smoothRemainder a b B q

/-- The double shift is linear on a finite family of locally integrable
functions. Integrability in the outer variable follows from continuity
of each inner average. -/
private theorem double_shift_sum (s : Finset ℕ) (f : ℕ → ℝ → ℝ)
    (hf : ∀ q c d, IntervalIntegrable (f q) MeasureTheory.volume c d) :
    (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, ∑ q ∈ s, f q (u + v)) =
      ∑ q ∈ s, ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, f q (u + v) := by
  have hi (u : ℝ) (q : ℕ) : IntervalIntegrable (fun v ↦ f q (u + v)) MeasureTheory.volume 0 1 := by
    have h := (hf q u (u + 1)).comp_add_left u
    rw [sub_self, add_sub_cancel_left] at h
    exact h
  simp only [intervalIntegral.integral_finsetSum (s := s) (fun q _ ↦ hi _ q)]
  exact
    intervalIntegral.integral_finsetSum
      (fun q _ ↦ (unit_shift_continuous (hf q)).intervalIntegrable _ _)

/-- The signed Selberg bound on every translated interval gives
the smoothed main term and the finite smoothed error, without any
regularity assumption on the original interval indicator. -/
theorem smooth_sieve_bound {z : ℕ} (hz : 1 ≤ z) {a b B : ℝ} (hab : a ≤ b) (hb : 0 ≤ B)
    (ha : 2 * B ≤ a) :
    survivorCount z a b ≤ (b - a + 2 * B) / windowSelberg z + smoothSieveError z a b B := by
  let f := fun q t ↦
    BoundingSieve.lambdaSquared (windowWeight z) q *
      intervalRemainder (a - 2 * B + B * t) (b + B * t) q
  have hf (q : ℕ) (c d : ℝ) : IntervalIntegrable (f q) MeasureTheory.volume c d :=
    (shift_remainder_integrable _ _ hb q c d).const_mul _
  have hi (c d : ℝ) :
    IntervalIntegrable (fun t ↦ ∑ q ∈ (windowPrimorial z).divisors, f q t) MeasureTheory.volume c
      d := by
    convert IntervalIntegrable.sum (windowPrimorial z).divisors (fun q _ ↦ hf q c d) using 1
    ext t
    rw [Finset.sum_apply]
  have h :=
    le_double_shift hi (fun _ ht ↦ sub_le_iff_le_add'.mpr (shifted_sieve_bound hz hab hb ha ht))
  rw [double_shift_sum _ f hf] at h
  apply sub_le_iff_le_add'.mp
  simpa only [f, smoothSieveError, smoothRemainder, intervalIntegral.integral_const_mul] using h

/-- The only high-range analytic input is a signed upper bound on
the finite smoothed error. The smoothing width is fixed at 0.003 √x
and the cutoff is the integer part of exp(2 log x / 7 - 10). -/
@[expose]
def HighErrorBound (x : ℝ) : Prop :=
  let L := Real.log x
  let z := highCutoff L
  ∀ a b,
    HighInterval x a b →
      smoothSieveError z a b (0.003 * Real.sqrt x) ≤
        highOscillation L (Real.sqrt x) (windowSelberg z)

/-- A high interval stays positive even after the largest translation
of its left endpoint. The uniform square-root estimate suffices. -/
theorem high_left_endpoint {x a b : ℝ} (hx : 0 < x) (hl : 280 ≤ Real.log x)
    (hi : HighInterval x a b) : 2 * (0.003 * Real.sqrt x) ≤ a := by
  have hs := window_sqrt_lower hx (by linarith only [hl])
  have hu : Real.log x + 1 ≤ Real.sqrt x := by
    linarith only [hs, hl, mul_le_mul_of_nonneg_right hl (by linarith only [hl] : 0 ≤ Real.log x)]
  have ht := mul_le_mul_of_nonneg_right hu (Real.sqrt_nonneg x)
  rw [← sq, Real.sq_sqrt hx.le] at ht
  linarith only [ht, hi.2.1, hi.2.2, Real.sqrt_nonneg x]

/-- For log height at least 280 the signed smoothed error bound
completes the entire high backward sieve by the finite Selberg
expansion and the normalized Chebyshev comparison. -/
theorem high_backward_of_error {x : ℝ} (hx : 0 < x) (hl : 280 ≤ Real.log x)
    (he : HighErrorBound x) :
    BackwardSieve x (Real.log x / (2 * Real.pi * 0.38)) (2 / 7 + -9.5 / Real.log x) 0.4 := by
  apply high_backward_of_count hx hl
  intro a b hi
  have hz : 1 ≤ highCutoff (Real.log x) :=
    Nat.le_floor
      (by
        rw [Nat.cast_one]
        linarith only [hl, Real.add_one_le_exp (2 / 7 * Real.log x - 10)])
  have hp := high_left_endpoint hx hl hi
  have h :=
    smooth_sieve_bound hz (hi.1.trans hi.2.1) (mul_nonneg (by norm_num only) (Real.sqrt_nonneg x))
      hp
  unfold HighSurvivors
  dsimp only
  rw [Real.exp_half, Real.exp_log hx]
  exact h.trans (add_le_add le_rfl (he a b hi))

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
