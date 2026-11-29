/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FourLowCoefficient
public import PseudoPrime.PrimeTestBounds.MillerRabin.ThreeLowCoefficient
public import PseudoPrime.PrimeTestBounds.MillerRabin.LocalEvenWitness

/-! # Coefficient comparison for half-logarithm passing subgroups -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- On a positive interval ending at `U`, the shifted linear branch
is controlled by the coefficient comparison at `U`. The lower endpoint
ensures that this branch is nonnegative before squaring. -/
private theorem half_shift_linear_sq {L U d c : ℝ} (hL : 0 < L) (hU : L ≤ U)
    (hd0 : 0 ≤ d) (hdL : 2 * d ≤ L) (hc : (1 / 2 - d / U) ^ 2 ≤ c) :
    (L / 2 - d) ^ 2 ≤ c * L ^ 2 := by
  have hU0 := hL.trans_le hU
  have hmul := mul_le_mul_of_nonneg_left hU (div_nonneg hd0 hU0.le)
  rw [div_mul_cancel₀ d hU0.ne'] at hmul
  have hlin : L / 2 - d ≤ (1 / 2 - d / U) * L := by nlinarith only [hmul]
  have hsq := pow_le_pow_left₀ (by linarith only [hdL] : 0 ≤ L / 2 - d) hlin 2
  rw [mul_pow] at hsq
  exact hsq.trans (mul_le_mul_of_nonneg_right hc (sq_nonneg L))

/-- A half-logarithm factor shape and a certified local shift give a closed
coefficient interval from logarithm 20 to `v`. Compare the fixed radius at
20 and the shifted linear term at the right endpoint. -/
public theorem BoundOn.half_log_shift {T : ℕ → Prop} {c v : ℚ} {b d : ℝ}
    (shape : ∀ {n}, 1 < n → Odd n → T n → 3 ∣ n ∨ HalfLogPassData n)
    (hc : 0 ≤ (c : ℝ)) (hb : 8 ≤ b) (hd0 : 0 ≤ d) (hd20 : 2 * d ≤ 20)
    (hd : d < LLS.PaperStatements.fullEndpointEvenGapCorrection b)
    (hcut : b ^ 2 ≤ (c : ℝ) * 20 ^ 2)
    (hlin : (1 / 2 - d / (v : ℝ)) ^ 2 ≤ (c : ℝ)) : BoundOn T c 20 v := by
  intro n hn ho _ ht hg ha hv
  norm_num only [Rat.cast_ofNat] at ha
  have hL0 : 0 < Real.log n := by linarith only [ha]
  have hb0 : 0 ≤ b := by linarith only [hb]
  have hbL := hcut.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num only : (0 : ℝ) ≤ 20) ha 2) hc)
  rcases shape hn ho ht with hthree | ⟨m, hm, hmD, hmL, H, hH, hpass⟩
  · have hthreeB : (3 : ℝ) ≤ b ^ 2 := by
      have hs := pow_le_pow_left₀ (by norm_num only : (0 : ℝ) ≤ 8) hb 2
      linarith only [hs]
    exact ⟨3, Nat.prime_three, hthreeB.trans hbL,
      PrimeTest.strongMillerRabinPass_not_of_prime_dvd hn ho Nat.prime_three hthree⟩
  · let : NeZero m := ⟨hm.ne'⟩
    apply HasRejectingPrime.mono
      (exists_prime_reject_of_local_shift hn ho hmD H hH hpass hg hb hd hmL)
    rcases le_total b (Real.log n / 2 - d) with h | h
    · rw [max_eq_right h]
      exact half_shift_linear_sq hL0 hv hd0 (hd20.trans ha) hlin
    · rw [max_eq_left h]
      exact hbL

end PseudoPrime.PrimeTestBounds.MillerRabin
