/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalReciprocalInterval

/-! # Uniform frequency cost at fixed gcd -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The sixth root R = (V²/(A l²))^(1/6) determines W = UR²
independently of the frequency cap D in the normalized bilinear sum. -/
@[expose]
noncomputable def ratioScale (V A : ℝ) (l : ℕ) : ℝ :=
  (V ^ 2 / (A * (l : ℝ) ^ 2)) ^ ((6 : ℝ)⁻¹)

/-- The positive sixth root gives the balanced cubic equation
at every frequency cap D. Cancel UV using positivity. -/
theorem ratio_scale_balance {D V U A : ℝ} {l : ℕ} (hv : 0 < V) (hu : 0 < U) (ha : 0 < A)
    (hl : 0 < l) :
    0 < ratioScale V A l ∧
      (U * ratioScale V A l ^ 2) ^ 3 * (A * D / (U * V)) = U ^ 2 * (D * V / (l : ℝ) ^ 2) := by
  have he := pow_pos (Nat.cast_pos.mpr hl : (0 : ℝ) < l) 2
  have hp := div_pos (sq_pos_of_pos hv) (mul_pos ha he)
  have h : ratioScale V A l ^ 6 = V ^ 2 / (A * (l : ℝ) ^ 2) := by
    simpa only [Nat.cast_ofNat, ratioScale] using
      Real.rpow_inv_natCast_pow hp.le (by norm_num only : (6 : ℕ) ≠ 0)
  refine ⟨Real.rpow_pos_of_pos hp _, ?_⟩
  rw [mul_pow, ← pow_mul, show 2 * 3 = 6 by rfl, h, ← mul_div_assoc (U ^ 3), div_mul_div_comm, ←
    mul_div_assoc, div_eq_div_iff (mul_pos (mul_pos ha he) (mul_pos hu hv)).ne' he.ne']
  ring

/-- The product of the two square roots of M cancels the
normalization by D. Only the scale R and V/l² remain. -/
private theorem ratio_cancel {D V U R : ℝ} {l : ℕ} (hd : 0 < D) (hv : 0 < V) (hu : 0 < U)
    (hr : 0 < R) (K : ℝ) :
    let M := D * V / (l : ℝ) ^ 2
    K * Real.sqrt (U * M) *
          (Real.sqrt (M / (U * R ^ 2)) * (3.61 * Real.sqrt U + 6.8 * (U * R ^ 2))) /
        D =
      K * (V / (l : ℝ) ^ 2) * (3.61 * Real.sqrt U / R + 6.8 * U * R) := by
  intro M
  have hm : 0 ≤ M := div_nonneg (mul_pos hd hv).le (sq_nonneg _)
  have he : Real.sqrt (U * M) * Real.sqrt (M / (U * R ^ 2)) = M / R := by
    rw [← Real.sqrt_mul (mul_nonneg hu.le hm), ← mul_div_assoc, mul_assoc,
      mul_div_mul_left _ _ hu.ne', Real.sqrt_div (mul_nonneg hm hm), Real.sqrt_mul_self hm,
      Real.sqrt_sq hr.le]
  have ht :
    (3.61 * Real.sqrt U + 6.8 * (U * R ^ 2)) / R = 3.61 * Real.sqrt U / R + 6.8 * U * R := by
    rw [add_div, sq R, ← mul_assoc U, ← mul_assoc, mul_div_cancel_right₀ _ hr.ne', mul_assoc]
  rw [← mul_assoc, mul_assoc K, he, ← ht]
  unfold M
  rw [mul_div_assoc D V, mul_div_assoc D, ← mul_assoc K D, mul_comm K D, mul_assoc, mul_assoc,
    mul_div_cancel_left₀ _ hd.ne']
  ring

/-- The two mean square hypotheses from (E4) supply the product
of norms with factor 2.1, once for each square root. -/
private theorem ratio_mean_product {a b U M P Q : ℝ} (hp : 0 ≤ P) (hq : 0 ≤ Q) (hu : 0 ≤ U)
    (ha : a ≤ 2.1 * P ^ 2 * U) (hb : b ≤ 2.1 * Q ^ 2 * M) :
    Real.sqrt a * Real.sqrt b ≤ 2.1 * P * Q * Real.sqrt (U * M) := by
  apply
    (mul_le_mul (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt hb) (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _)).trans
  have he : (0 : ℝ) ≤ 2.1 := by norm_num only
  rw [← Real.sqrt_mul (mul_nonneg (mul_nonneg he (sq_nonneg _)) hu),
    show 2.1 * P ^ 2 * U * (2.1 * Q ^ 2 * M) = (2.1 * P * Q) ^ 2 * (U * M) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg (mul_nonneg he hp) hq)]

/-- Normalized block bound (E7) with arbitrary nonnegative weight
envelopes P and Q. Only the two mean squares are required. The
right side is independent of the frequency D and the index sets. -/
theorem sieve_block_uniform {s : Finset ℕ} {t : Finset (ℕ × ℕ)} {D V U A P Q : ℝ} {l : ℕ}
    (hd : 0 < D) (hv : 0 < V) (hl : 0 < l) (hp : ∀ p ∈ t, RatioPair D V l p) (hu : 0 < U)
    (ha : U ^ 3 ≤ A) (a : ℕ → ℂ) (B : ℕ × ℕ → ℂ) (hs : Set.OrdConnected (s : Set ℕ))
    (hi : ∀ m ∈ s, (m : ℝ) ∈ Set.Ioc (U / 2) U) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (h₁ : (∑ m ∈ s, ‖a m‖ ^ 2) ≤ 2.1 * P ^ 2 * U)
    (h₂ : (∑ p ∈ t, ‖B p‖ ^ 2) ≤ 2.1 * Q ^ 2 * (D * V / (l : ℝ) ^ 2)) :
    let R := ratioScale V A l
    ‖∑ m ∈ s, a m * ∑ p ∈ t, B p * sievePhase 1 (A * p.1 / ((m : ℝ) * p.2))‖ / D ≤
      2.1 * P * Q * (V / (l : ℝ) ^ 2) * (3.61 * Real.sqrt U / R + 6.8 * U * R) := by
  intro R
  obtain ⟨hr, hb⟩ := ratio_scale_balance (D := D) hv hu ((pow_pos hu 3).trans_le ha) hl
  have hw : 0 < U * R ^ 2 := mul_pos hu (sq_pos_of_pos hr)
  have ht := sieve_bilinear_interval hd hv hl hp hu ha hw hb a B hs hi
  have he := ratio_mean_product hP hQ hu.le h₁ h₂
  rw [← ratio_cancel (l := l) hd hv hu hr (2.1 * P * Q)]
  apply div_le_div_of_nonneg_right _ hd.le
  exact
    ht.trans
      (mul_le_mul_of_nonneg_right he
        (mul_nonneg (Real.sqrt_nonneg _)
          (add_nonneg (mul_nonneg (by norm_num only) (Real.sqrt_nonneg _))
            (mul_nonneg (by norm_num only) hw.le))))

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
