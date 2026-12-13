/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.LLS.Phase64TransportedNumericalBudget
public import PseudoPrime.LLS.Phase64EndpointJacobiBudget
public import PseudoPrime.NumberTheory.JacobiWitness.Existence
public import PseudoPrime.LLS.Phase64.Bounds

/-! # Scalar and prime bounds for the fixed-scale Jacobi witness -/

@[expose] public section

namespace PseudoPrime.LLS

/-- For upper bounds on log(n), log(4*n), log(q), the negative power and a
positive lower bound for sqrt(x), bound the actual numerical budget by the corresponding
scalar expression. Monotonicity of positive factors and division proves the result.
This generic comparison permits new ranges without changing arithmetic certificates. -/
theorem phase64_budget_le_of_scalar_caps {n q : ℕ} {x N Q S P : ℝ} (hn : Real.log n ≤ N)
    (h4 : Real.log (4 * (n : ℝ)) ≤ N + 7 / 5) (hq : Real.log q ≤ Q) (hS : 0 < S)
    (hs : S ≤ Real.sqrt x) (hQ : 0 ≤ (7 / 6 : ℝ) * Q + 4) (hp : x ^ (-9 / 16 : ℝ) ≤ P) :
    phase64NumericalJacobiBudget n q x ≤
      (90992831 / 200000000 : ℝ) * (N + 7 / 5) + 3 / 100 * N - 129 / 200 +
        ((7 / 6 : ℝ) * Q + 4) / S +
        43 * P := by
  have hlead := mul_le_mul_of_nonneg_left h4 (by norm_num only : (0 : ℝ) ≤ 90992831 / 200000000)
  have hlin := mul_le_mul_of_nonneg_left hn (by norm_num only : (0 : ℝ) ≤ 3 / 100)
  have hnum : (7 / 6 : ℝ) * Real.log q + 4 ≤ (7 / 6 : ℝ) * Q + 4 := by linarith only [hq]
  have hdiv := div_le_div_of_nonneg_left hQ hS hs
  have hquot := (div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg x)).trans hdiv
  dsimp only [phase64NumericalJacobiBudget]
  linarith only [hlead, hlin, hquot, hp]

/-- At every scale at least 163840/99, bound the negative power by 7/430.
Certify the rational sixteenth-power inequality and apply negative-power monotonicity.
This supplies a uniform scalar input to the fixed-scale budget comparison. -/
theorem phase64_rpow_neg_le_of_scale_lower {x : ℝ} (hx : (163840 / 99 : ℝ) ≤ x) :
    x ^ (-9 / 16 : ℝ) ≤ 7 / 430 := by
  have hpcheck : (1 : ℚ) ≤ (7 / 430 : ℚ) ^ 16 * (163840 / 99 : ℚ) ^ 9 := by decide +kernel
  have hp :=
    (Analysis.rpow_neg_div_nat_interval (by norm_num only : (0 : ℝ) < 163840 / 99)
        (by norm_num only : (0 : ℝ) ≤ 0) (by norm_num only : (0 : ℝ) ≤ 7 / 430) 9 16
        (by norm_num only) (by norm_num only)
        (by
          have hc := (Rat.cast_le (K := ℝ)).mpr hpcheck
          simpa only [Rat.cast_one, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using
            hc)).2
  exact
    (Real.rpow_le_rpow_of_nonpos (by norm_num only : (0 : ℝ) < 163840 / 99) hx
          (by norm_num only : (-9 / 16 : ℝ) ≤ 0)).trans
      hp

/-- At scale 163840/99, the actual principal-ramp difference is at least
1375/(20341/500). Reuse the exact certified aggregate caps, the old tail bound and
a sharper rational upper bound for the endpoint square root. No new atom data enter. -/
theorem phase64_principalRamp_sharp_lower :
    (1375 / (20341 / 500) : ℝ) ≤ principalRampDifference (163840 / 99) := by
  have ht :=
    principalExponentialTailBound_40000_le (by norm_num only : (0 : ℝ) < 4096128001 / 2475000)
      (by norm_num only : (4096128001 / 2475000 : ℝ) ≤ 1660)
  have hs : Real.sqrt (4096128001 / 2475000 : ℝ) ≤ 20341 / 500 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num only, by norm_num only⟩
  exact
    principalRampDifference_lower_finite_endpoints (by norm_num only : (0 : ℝ) < 163840 / 99)
      (le_refl (163840 / 99 : ℝ)) (by norm_num only : (163840 / 99 : ℝ) ≤ 4096128001 / 2475000)
      40000 Phase64.ramp_lower Phase64.principal_upper ht
      (by norm_num only : (1375 : ℝ) ≤ 2 * (151409083 / 100000) - 16531667 / 10000 - 1 / 100)
      (by norm_num only : (0 : ℝ) ≤ 1375) hs

/-- Input: odd n and log(n) >= 10. Claim: 4*n is a valid ambient modulus and
its logarithm exceeds log(n) by at most 7/5. Bound small n by 2^13 and use the
conductor divisibility theorem. Role: avoid tying input n to the spectral level 64. -/
theorem phase64_ambient_four_mul_data_from_log_ten {n : ℕ} (hn : Odd n)
    (hlo : (10 : ℝ) ≤ Real.log n) :
    20000 ≤ 4 * n ∧
      (NumberTheory.complexQuadraticCharacter n hn).conductor ≤ 4 * n ∧
      Real.log (4 * (n : ℝ)) ≤ Real.log n + 7 / 5 := by
  have hn5000 : 5000 ≤ n := by
    by_contra hsmall
    have hnsmall : n < 5000 := Nat.lt_of_not_ge hsmall
    have hnb : (n : ℝ) ≤ 8192 := Nat.cast_le.mpr (hnsmall.le.trans (by norm_num only : 5000 ≤ 8192))
    have hl := Real.log_le_log (Nat.cast_pos.mpr hn.pos) hnb
    rw [show (8192 : ℝ) = 2 ^ 13 by norm_num only, Real.log_pow] at hl
    norm_num only [Nat.cast_ofNat] at hl
    linarith only [hlo, hl, Real.log_two_lt_d9]
  have hq : 20000 ≤ 4 * n := by
    exact (by norm_num only : 20000 = 4 * 5000).trans_le (Nat.mul_le_mul_left 4 hn5000)
  have hm : (NumberTheory.complexQuadraticCharacter n hn).conductor ≤ 4 * n :=
    Nat.le_of_dvd (Nat.mul_pos (by norm_num only) hn.pos)
      (DirichletCharacter.conductor_dvd_level (NumberTheory.complexQuadraticCharacter n hn))
  have h4 : Real.log (4 : ℝ) ≤ 7 / 5 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num only, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [Real.log_two_lt_d9]
  refine ⟨hq, hm, ?_⟩
  rw [Real.log_mul (by norm_num only : (4 : ℝ) ≠ 0) (Nat.cast_pos.mpr hn.pos).ne']
  linarith only [h4]

/-- Input: a prime p <= B and a composite endpoint B. Claim: p <= B-1.
Exclude equality and descend one natural step. Role: sharpen a witness cutoff
without enumerating any range of input integers. -/
theorem prime_le_pred_of_le_composite {p B : ℕ} (hp : p.Prime) (hb : p ≤ B) (hB : ¬B.Prime) :
    p ≤ B - 1 := by
  have hlt : p < B := lt_of_le_of_ne hb (fun he ↦ hB (he ▸ hp))
  exact Nat.le_pred_of_lt hlt

/-- Input: a prime p <= 4096. Claim: p <= 4093.
Exclude the three endpoints using their explicit factorizations.
Role: improve the threshold for comparison with log(n)^2 without search certificates. -/
theorem prime_le_4093_of_le_4096 {p : ℕ} (hp : p.Prime) (hb : p ≤ 4096) : p ≤ 4093 := by
  have h4096 : ¬Nat.Prime 4096 :=
    Nat.not_prime_of_mul_eq (by norm_num only : 2 * 2048 = 4096) (by norm_num only)
      (by norm_num only)
  have h4095 : ¬Nat.Prime 4095 :=
    Nat.not_prime_of_mul_eq (by norm_num only : 3 * 1365 = 4095) (by norm_num only)
      (by norm_num only)
  have h4094 : ¬Nat.Prime 4094 :=
    Nat.not_prime_of_mul_eq (by norm_num only : 2 * 2047 = 4094) (by norm_num only)
      (by norm_num only)
  exact
    prime_le_pred_of_le_composite hp
      (prime_le_pred_of_le_composite hp (prime_le_pred_of_le_composite hp hb h4096) h4095) h4094

end PseudoPrime.LLS
