/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalPeriodicShift

/-! # Fourier expansion of the two shifted endpoints -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The basic additive character at integer frequency n and real
argument t. The normalization is the one used by the unit circle. -/
@[expose]
noncomputable def sievePhase (n : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * n * t)

/-- The nonconstant Fourier terms of the periodic cubic divided by
six. The n = 0 term vanishes by the convention for division by zero. -/
@[expose]
noncomputable def cubicMode (t : ℝ) (n : ℤ) : ℂ :=
  (1 / (n : ℂ) ^ 3 * sievePhase n t) / (-(2 * Real.pi * Complex.I) ^ 3)

/-- Passing from the principal fractional part to any real argument
preserves every character. The Bernoulli Fourier formula therefore
gives the full integer series for the normalized periodic cubic. -/
theorem cubic_mode_sum (t : ℝ) : HasSum (cubicMode t) ((bernoulliFun 3 (Int.fract t) : ℂ) / 6) := by
  have h :=
    hasSum_one_div_pow_mul_fourier_mul_bernoulliFun (by decide : 2 ≤ 3)
      (show Int.fract t ∈ Set.Icc (0 : ℝ) 1 from ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩)
  have hp : (-(2 * (Real.pi : ℂ) * Complex.I) ^ 3) ≠ 0 :=
    neg_ne_zero.mpr
      (pow_ne_zero _
        (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
          Complex.I_ne_zero))
  simp only [AddCircle.coe_fract, AddCircle.fourier_coe_apply, Complex.ofReal_one, div_one,
    show Nat.factorial 3 = 6 by decide, Nat.cast_ofNat] at h
  have he := h.div_const (-(2 * (Real.pi : ℂ) * Complex.I) ^ 3)
  rw [div_mul_eq_mul_div, div_right_comm, mul_div_cancel_left₀ _ hp] at he
  exact he

/-- The three phases of a second difference give a single cubic
mode of the smoothed sawtooth with inverse-square scale factor. -/
@[expose]
noncomputable def shiftMode (a h : ℝ) (n : ℤ) : ℂ :=
  (cubicMode (a + 2 * h) n - 2 * cubicMode (a + h) n + cubicMode a n) / (h : ℂ) ^ 2

/-- A finite linear combination of absolutely convergent cubic
series gives the endpoint contribution of the double shift. -/
theorem shift_mode_sum (a h : ℝ) : HasSum (shiftMode a h) (cubicShift a h : ℂ) := by
  have he :=
    (((cubic_mode_sum (a + 2 * h)).sub ((cubic_mode_sum (a + h)).mul_left 2)).add
          (cubic_mode_sum a)).div_const
      ((h : ℂ) ^ 2)
  convert he using 1
  · rfl
  · simp only [cubicShift, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
    ring

/-- The frequency contribution for modulus q is a difference of
the two smoothed endpoint modes with the same step B/q. -/
@[expose]
noncomputable def remainderMode (a b B : ℝ) (q : ℕ) (n : ℤ) : ℂ :=
  shiftMode ((a - 2 * B) / q) (B / q) n - shiftMode (b / q) (B / q) n

/-- For positive width and modulus the Fourier series converges to
the exact smoothed fractional-part difference at the two endpoints. -/
theorem remainder_mode_sum (a b : ℝ) {B : ℝ} (hb : 0 < B) {q : ℕ} (hq : 0 < q) :
    HasSum (remainderMode a b B q) (smoothRemainder a b B q : ℂ) := by
  rw [smooth_remainder_cubic a b hb hq, Complex.ofReal_sub]
  exact (shift_mode_sum _ _).sub (shift_mode_sum _ _)

/-- Frequency zero contributes nothing after separating the main
Selberg term. This allows pairing the positive and negative modes. -/
theorem remainder_mode_zero (a b B : ℝ) (q : ℕ) : remainderMode a b B q 0 = 0 := by
  simp only [remainderMode, shiftMode, cubicMode, Int.cast_zero, zero_pow (by decide : 3 ≠ 0),
    div_zero, zero_mul, zero_div, mul_zero, sub_zero, add_zero]

/-- For fixed cutoff and endpoints, sum the signed Selberg weights
at each frequency before estimating the resulting oscillation. -/
@[expose]
noncomputable def sieveMode (z : ℕ) (a b B : ℝ) (n : ℤ) : ℂ :=
  ∑ q ∈ (windowPrimorial z).divisors,
    (BoundingSieve.lambdaSquared (windowWeight z) q : ℂ) * remainderMode a b B q n

/-- Summing over finitely many moduli commutes with the full integer
series. Its sum is exactly the real signed error, embedded in ℂ. -/
theorem sieve_mode_sum (z : ℕ) (a b : ℝ) {B : ℝ} (hb : 0 < B) :
    HasSum (sieveMode z a b B) (smoothSieveError z a b B : ℂ) := by
  simp only [smoothSieveError, Complex.ofReal_sum, Complex.ofReal_mul]
  exact
    hasSum_sum (s := (windowPrimorial z).divisors) (f := fun q n ↦
      (BoundingSieve.lambdaSquared (windowWeight z) q : ℂ) * remainderMode a b B q n)
      (fun q hq ↦ (remainder_mode_sum a b hb (Nat.pos_of_mem_divisors hq)).mul_left _)

/-- Pairing opposite frequencies gives a series over natural indices.
The extra zero term in the pairing identity vanishes. -/
theorem sieve_pair_sum (z : ℕ) (a b : ℝ) {B : ℝ} (hb : 0 < B) :
    HasSum (fun n : ℕ ↦ sieveMode z a b B n + sieveMode z a b B (-n : ℤ))
      (smoothSieveError z a b B : ℂ) := by
  have h := (sieve_mode_sum z a b hb).nat_add_neg
  have he : sieveMode z a b B 0 = 0 := by
    simp only [sieveMode, remainder_mode_zero, mul_zero, Finset.sum_const_zero]
  rw [he, add_zero] at h
  exact h

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
