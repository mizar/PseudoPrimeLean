/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalPowerTail

/-! # Local corrections after removing three zeta factors -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The correction after removing the three geometric Euler factors
at a prime. The correction tends to one faster than the original factor. -/
@[expose]
noncomputable def sieveCorrection (a b c : ℝ) (p : ℕ) : ℝ :=
  sieveEulerFactor a b c p * ((1 - (p : ℝ) ^ (-a)) * (1 - (p : ℝ) ^ (-b)) * (1 - (p : ℝ) ^ (-c)))

/-- At every prime and positive exponent, the inverse power is
nonnegative and strictly below one. -/
theorem sieve_prime_power {p : ℕ} (hp : p.Prime) {a : ℝ} (ha : 0 < a) :
    (p : ℝ) ^ (-a) ∈ Set.Ico (0 : ℝ) 1 := by
  exact
    ⟨Real.rpow_nonneg (Nat.cast_nonneg _) _,
      Real.rpow_lt_one_of_one_lt_of_neg (Nat.one_lt_cast.mpr hp.one_lt) (neg_neg_of_pos ha)⟩

/-- The local arithmetic factor is at least one, allowing the
initial prime set to be extended to the numerical cutoff. -/
theorem sieve_factor_one_le (a b c : ℝ) (p : ℕ) : 1 ≤ sieveEulerFactor a b c p := by
  have h (u : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p) (-u)
  exact
    le_add_of_le_of_nonneg
      (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (add_nonneg (h a) (h b))))
      (mul_nonneg (sieve_beta_nonneg _) (h c))

/-- The correction is nonnegative as all three removed factors
are positive. This justifies multiplying local upper bounds. -/
theorem sieve_correction_nonneg {p : ℕ} (hp : p.Prime) {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) : 0 ≤ sieveCorrection a b c p := by
  exact
    mul_nonneg (zero_le_one.trans (sieve_factor_one_le _ _ _ _))
      (mul_nonneg
        (mul_nonneg (sub_nonneg.mpr (sieve_prime_power hp ha).2.le)
          (sub_nonneg.mpr (sieve_prime_power hp hb).2.le))
        (sub_nonneg.mpr (sieve_prime_power hp hc).2.le))

/-- The linear part of the Euler factor is absorbed by the three
geometric series. Each product (1+x)(1-x) is at most one. -/
private theorem linear_correction_le {x y z : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1)
    (hy : y ∈ Set.Ico (0 : ℝ) 1) (hz : z ∈ Set.Ico (0 : ℝ) 1) :
    (1 + x + y + z) * ((1 - x) * (1 - y) * (1 - z)) ≤ 1 := by
  have h (u : ℝ) (hu : u ∈ Set.Ico (0 : ℝ) 1) : (1 + u) * (1 - u) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (add_nonneg zero_le_one hu.1) (sub_nonneg.mpr hu.2.le), by
      linarith only [sq_nonneg u]⟩
  have he : 1 + x + y + z ≤ (1 + x) * (1 + y) * (1 + z) := by
    linarith only [mul_nonneg hx.1 hy.1, mul_nonneg hx.1 hz.1, mul_nonneg hy.1 hz.1,
      mul_nonneg (mul_nonneg hx.1 hy.1) hz.1]
  apply
    (mul_le_mul_of_nonneg_right he
        (mul_nonneg (mul_nonneg (sub_nonneg.mpr hx.2.le) (sub_nonneg.mpr hy.2.le))
          (sub_nonneg.mpr hz.2.le))).trans
  rw [mul_mul_mul_comm, mul_mul_mul_comm (1 + x)]
  have ht := (mul_le_of_le_one_left (h y hy).1 (h x hx).2).trans (h y hy).2
  exact (mul_le_of_le_one_left (h z hz).1 ht).trans (h z hz).2

/-- For primes greater than 64, both β(p) and its square are
bounded by 1+2.07/p. Clear denominators using p-1 ≥ 64. -/
private theorem large_beta_cap {p : ℕ} (hp : p.Prime) (ht : 64 < p) :
    sieveBeta p ^ 2 ≤ 1 + 2.07 / (p : ℝ) ∧ sieveBeta p ≤ 1 + 2.07 / (p : ℝ) := by
  have he : (64 : ℝ) < p := by simpa only [Nat.cast_ofNat] using (Nat.cast_lt (α := ℝ)).mpr ht
  have hu : 0 < (p : ℝ) - 1 := by linarith only [he]
  have hn : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  rw [sieveBeta, ite_eq_left (Nat.prime_iff.mp hp).squarefree, Nat.totient_prime hp,
    Nat.cast_sub hp.one_le, Nat.cast_one, div_pow, add_div' _ _ _ hn.ne']
  constructor
  · rw [div_le_div_iff₀ (sq_pos_of_pos hu) hn]
    linarith only [he, sq_nonneg ((p : ℝ) - 64)]
  · rw [div_le_div_iff₀ hu hn]
    linarith only [he]

/-- Bound each large-prime correction by the exponential of three
inverse powers. The linear part cancels before taking the exponential. -/
theorem sieve_correction_le {p : ℕ} (hp : p.Prime) (ht : 64 < p) {a b c : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) :
    sieveCorrection a b c p ≤
      Real.exp (2.07 * ((p : ℝ) ^ (-(a + 1)) + (p : ℝ) ^ (-(b + 1)) + (p : ℝ) ^ (-(c + 1)))) := by
  have hx := sieve_prime_power hp ha
  have hy := sieve_prime_power hp hb
  have hz := sieve_prime_power hp hc
  have hd :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hx.2.le) (sub_nonneg.mpr hy.2.le))
      (sub_nonneg.mpr hz.2.le)
  have hu :=
    (mul_le_of_le_one_left (sub_nonneg.mpr hz.2.le)
          ((mul_le_of_le_one_left (sub_nonneg.mpr hy.2.le) (sub_le_self _ hx.1)).trans
            (sub_le_self _ hy.1))).trans
      (sub_le_self _ hz.1)
  obtain ⟨h₁, h₂⟩ := large_beta_cap hp ht
  have hn : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have he (u : ℝ) : (p : ℝ) ^ (-(u + 1)) = (p : ℝ) ^ (-u) / p := by
    rw [show -(u + 1) = -u - 1 by ring, Real.rpow_sub hn, Real.rpow_one]
  have hh :=
    mul_le_mul_of_nonneg_right
      (add_le_add (add_le_add_right (mul_le_mul_of_nonneg_right h₁ (add_nonneg hx.1 hy.1)) 1)
        (mul_le_mul_of_nonneg_right h₂ hz.1))
      hd
  apply hh.trans
  apply le_trans _ (Real.add_one_le_exp _)
  rw [he, he, he]
  have hk :=
    mul_le_mul_of_nonneg_left hu
      (mul_nonneg (div_pos (by norm_num only : (0 : ℝ) < 2.07) hn).le
        (add_nonneg (add_nonneg hx.1 hy.1) hz.1))
  linear_combination linear_correction_le hx hy hz + hk

/-- Restore the three geometric factors at one prime. The strict
upper bounds on inverse powers ensure all denominators are nonzero. -/
theorem sieve_correction_restore {p : ℕ} (hp : p.Prime) {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) :
    sieveEulerFactor a b c p =
      sieveCorrection a b c p * (1 - (p : ℝ) ^ (-a))⁻¹ * (1 - (p : ℝ) ^ (-b))⁻¹ *
        (1 - (p : ℝ) ^ (-c))⁻¹ := by
  have hx := (sub_pos.mpr (sieve_prime_power hp ha).2).ne'
  have hy := (sub_pos.mpr (sieve_prime_power hp hb).2).ne'
  have hz := (sub_pos.mpr (sieve_prime_power hp hc).2).ne'
  rw [sieveCorrection, mul_assoc (sieveEulerFactor _ _ _ _ * _) _ _,
    mul_assoc (sieveEulerFactor _ _ _ _ * _), ← mul_inv, ← mul_inv,
    mul_inv_cancel_right₀ (mul_ne_zero (mul_ne_zero hx hy) hz)]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
