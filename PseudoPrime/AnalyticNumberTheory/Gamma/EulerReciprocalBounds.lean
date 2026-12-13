/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.GammaEulerReciprocalBounds
public import PseudoPrime.AnalyticNumberTheory.Gamma.PrimePowerCosts

/-! # Reciprocal bounds for the intrinsic signed Gamma Euler weight -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.Gamma

/-- Input: m at least one. Claim: the actual Euler weight is at most 3/(2m).
Proof: substitute t=m^(-1/20) in the signed polynomial and factor m inverse.
Role: provide a sharper termwise envelope for convergent prime-power sums. -/
theorem gamma_euler_weight_le_signed_reciprocal {m : ℝ} (hm : 1 ≤ m) :
    gammaResolventEulerWeight m ≤ (3 / 2 : ℝ) * m⁻¹ := by
  let t := m ^ (-1 / 20 : ℝ)
  have hm0 : 0 < m := zero_lt_one.trans_le hm
  have ht : 0 ≤ t := Real.rpow_nonneg hm0.le _
  have ht1 : t ≤ 1 :=
    (Real.rpow_le_rpow_of_exponent_le hm (by norm_num only : (-1 / 20 : ℝ) ≤ 0)).trans_eq
      (Real.rpow_zero m)
  have he (k : ℕ) : m ^ (-(k : ℝ) / 20) = t ^ k := by
    dsimp only [t]
    rw [← Real.rpow_mul_natCast hm0.le]
    congr 1
    ring
  have hs := Analysis.gamma_signed_polynomial_le_three_halves t ht ht1
  have h21 := he 21
  have h26 := he 26
  have h30 := he 30
  have h44 := he 44
  have h56 := he 56
  have h74 := he 74
  have h100 := he 100
  have h150 := he 150
  have h20 := he 20
  norm_num only [Nat.cast_ofNat, neg_div, Real.rpow_neg_one] at h21 h26 h30 h44
  norm_num only [Nat.cast_ofNat, neg_div, Real.rpow_neg_one] at h56 h74 h100 h150 h20
  have hfactor :
    gammaResolventEulerWeight m =
      t ^ 20 *
        ((56157519 * t + 16846179 * t ^ 6 + 52329992 * t ^ 10 + 144548748 * t ^ 24 -
                206770197 * t ^ 36 -
                10561870 * t ^ 54 +
              50028438 * t ^ 80 -
            8311425 * t ^ 130) /
          (100000000 : ℝ)) := by
    norm_num only [gammaResolventEulerWeight, gammaResolventCoefficients, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil]
    rw [h21, h26, h30, h44, h56, h74, h100, h150]
    ring
  rw [hfactor, h20]
  exact (mul_le_mul_of_nonneg_left hs (pow_nonneg ht 20)).trans_eq (mul_comm _ _)

/-- Input: a real base p greater than one. Claim: its signed Euler cost is at most
3/(2(p-1)). Proof: sum the new termwise envelope using absolute convergence.
Role: reduce the support of the ramified dual excess. -/
theorem gamma_prime_euler_cost_le_signed_reciprocal {p : ℝ} (hp : 1 < p) :
    gammaPrimeEulerCost p ≤ (3 / 2 : ℝ) / (p - 1) := by
  have hs :=
    (Analysis.summable_gamma_euler_positive_powers hp (zero_lt_one : (0 : ℝ) < 1)).mul_left
      (3 / 2 : ℝ)
  have hle :=
    (summable_gammaResolventEulerWeight_powers hp).tsum_le_tsum
      (fun k ↦ by
        simpa only [Real.rpow_neg_one] using
          gamma_euler_weight_le_signed_reciprocal (one_le_pow₀ hp.le : (1 : ℝ) ≤ p ^ (k + 1)))
      hs
  rw [tsum_gammaResolventEulerWeight_powers_eq_cost hp, tsum_mul_left,
    Analysis.tsum_gamma_euler_positive_powers hp (zero_lt_one : (0 : ℝ) < 1)] at hle
  have hr : p ^ (-1 : ℝ) / (1 - p ^ (-1 : ℝ)) = 1 / (p - 1) := by
    have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
    have he : 1 - p⁻¹ = p⁻¹ * (p - 1) := by rw [mul_sub, inv_mul_cancel₀ hp0, mul_one]
    rw [Real.rpow_neg_one, he, mul_comm p⁻¹ (p - 1)]
    simpa only [one_mul] using mul_div_mul_right (1 : ℝ) (p - 1) (inv_ne_zero hp0)
  rw [hr] at hle
  simpa only [mul_one_div] using hle

end PseudoPrime.AnalyticNumberTheory.Gamma
