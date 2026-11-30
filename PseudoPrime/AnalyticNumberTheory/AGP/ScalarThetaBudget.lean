/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.AGP.PolynomialHalfScaleThetaSupply

/-! # Uniform absorption of the scalar theta error budget -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.AGP

/-- The normalized scalar theta error envelope tends to zero. Each logarithmic term is
dominated by its positive power denominator, uniformly independently of the modulus and cutoff. -/
theorem scalar_theta_budget_decay :
    Filter.Tendsto
      (fun x : ℝ ↦
        (1 / 2 : ℝ) * ((Real.log x) ^ 2 / x ^ (7 / 8 : ℝ)) +
          4 * (Real.log 4 + 4) * ((Real.log 2 + Real.log x) / x ^ (3 / 4 : ℝ)) +
          18 * Real.log (5 / 4) * (1 / x ^ (3 / 8 : ℝ)))
      Filter.atTop (nhds 0) := by
  have h2 := DirichletLFunction.tendsto_log_pow_div_rpow (by norm_num only : (0 : ℝ) < 7 / 8) 2
  have h1 := DirichletLFunction.tendsto_log_pow_div_rpow (by norm_num only : (0 : ℝ) < 3 / 4) 1
  have h0 := DirichletLFunction.tendsto_log_pow_div_rpow (by norm_num only : (0 : ℝ) < 3 / 4) 0
  have hlast := DirichletLFunction.tendsto_log_pow_div_rpow (by norm_num only : (0 : ℝ) < 3 / 8) 0
  simp only [pow_one] at h1
  simp only [pow_zero] at h0 hlast
  have hm := (h0.const_mul (Real.log 2)).add h1
  have hm' :
    Filter.Tendsto (fun x : ℝ ↦ (Real.log 2 + Real.log x) / x ^ (3 / 4 : ℝ)) Filter.atTop
      (nhds 0) := by
    convert hm using 1
    · funext x; ring
    · simp only [mul_zero, add_zero]
  have ht :=
    ((h2.const_mul (1 / 2 : ℝ)).add (hm'.const_mul (4 * (Real.log 4 + 4)))).add
      (hlast.const_mul (18 * Real.log (5 / 4)))
  simpa only [mul_zero, add_zero] using ht

open Classical in
/-- For time at least two, a cutoff at least one, and modulus and cutoff bounded by the
eighth root of time, the explicit theta error budget is bounded by a scalar envelope.
Bound cardinality and totient by the modulus and combine the two cutoff powers. -/
theorem scalar_theta_budget_le_envelope {q : ℕ} [NeZero q] {L x ε : ℝ} (hx : 2 ≤ x) (hL : 1 ≤ L)
    (hq : (q : ℝ) ≤ x ^ (1 / 8 : ℝ)) (hLs : L ≤ x ^ (1 / 8 : ℝ)) :
    (1 / 2 : ℝ) * q.primeFactors.card * (Real.log x) ^ 2 +
        (4 * ε * x +
          2 * (((Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1).card : ℝ) *
            ((Real.log 4 + 4) * (2 * L) * Real.log (2 * L))) +
        18 * (q.totient : ℝ) * Real.sqrt x * Real.log (5 / 4) ≤
      4 * ε * x + (1 / 2 : ℝ) * x ^ (1 / 8 : ℝ) * (Real.log x) ^ 2 +
        4 * (Real.log 4 + 4) * x ^ (1 / 4 : ℝ) * (Real.log 2 + Real.log x) +
        18 * Real.log (5 / 4) * x ^ (5 / 8 : ℝ) := by
  have hxpos : 0 < x := by linarith only [hx]
  have hxone : 1 ≤ x := by linarith only [hx]
  have hω : (q.primeFactors.card : ℝ) ≤ x ^ (1 / 8 : ℝ) :=
    (Nat.cast_le.mpr (Arithmetic.card_primeFactors_le_level (NeZero.ne q))).trans hq
  have hcard :
    (((Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1).card : ℝ) ≤ x ^ (1 / 8 : ℝ) :=
    (Nat.cast_le.mpr (Arithmetic.card_character_family_le_level _)).trans hq
  have hφ : (q.totient : ℝ) ≤ x ^ (1 / 8 : ℝ) := (Nat.cast_le.mpr (Nat.totient_le q)).trans hq
  have hLx : L ≤ x := by
    have hh := Real.rpow_le_rpow_of_exponent_le hxone (by norm_num only : (1 / 8 : ℝ) ≤ 1)
    rw [Real.rpow_one] at hh
    exact hLs.trans hh
  have hlog :=
    Real.log_le_log (by linarith only [hL] : 0 < 2 * L)
      (mul_le_mul_of_nonneg_left hLx (by norm_num only : (0 : ℝ) ≤ 2))
  rw [Real.log_mul (by norm_num only : (2 : ℝ) ≠ 0) hxpos.ne'] at hlog
  have hlogL : 0 ≤ Real.log (2 * L) := Real.log_nonneg (by linarith only [hL])
  have hlogsum : 0 ≤ Real.log 2 + Real.log x := hlogL.trans hlog
  have hc : 0 ≤ Real.log 4 + 4 := by
    have hh := Real.log_nonneg (by norm_num only : (1 : ℝ) ≤ 4)
    linarith only [hh]
  have hpair :=
    mul_le_mul hcard hLs (by linarith only [hL] : 0 ≤ L) (Real.rpow_nonneg hxpos.le (1 / 8))
  have hpowpair : x ^ (1 / 8 : ℝ) * x ^ (1 / 8 : ℝ) = x ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hxpos]
    norm_num only
  rw [hpowpair] at hpair
  have hprod := mul_le_mul hpair hlog hlogL (Real.rpow_nonneg hxpos.le (1 / 4))
  have hcorr := mul_le_mul_of_nonneg_left hprod (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 4) hc)
  have homega := mul_le_mul_of_nonneg_right hω (sq_nonneg (Real.log x))
  have hsqrt := mul_le_mul_of_nonneg_right hφ (Real.sqrt_nonneg x)
  have hpowsqrt : x ^ (1 / 8 : ℝ) * Real.sqrt x = x ^ (5 / 8 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hxpos]
    norm_num only
  rw [hpowsqrt] at hsqrt
  have hlog54 : 0 ≤ Real.log (5 / 4) := Real.log_nonneg (by norm_num only)
  have hprime := mul_le_mul_of_nonneg_right hsqrt hlog54
  nlinarith only [homega, hcorr, hprime]

/-- For positive time, express any real power as time divided by its complementary power.
This normalizes the scalar theta envelope before applying its limiting estimate. -/
theorem rpow_eq_time_div_complement {x : ℝ} (hx : 0 < x) (a : ℝ) : x ^ a = x / x ^ (1 - a) := by
  conv_rhs =>
    lhs; rw [← Real.rpow_one x]
  rw [← Real.rpow_sub hx]
  congr 1
  ring

/-- For `x ≥ 2^64` the normalized scalar theta error fits the allowance
`log(5/4)/128`. Bound `log x` by `8*x^(1/8)` and compare the three
denominators to a common power `x^(3/8)`. -/
theorem scalar_theta_envelope_at {x : ℝ} (hx : (2 : ℝ) ^ 64 ≤ x) :
    (1 / 2 : ℝ) * ((Real.log x) ^ 2 / x ^ (7 / 8 : ℝ)) +
        4 * (Real.log 4 + 4) * ((Real.log 2 + Real.log x) / x ^ (3 / 4 : ℝ)) +
        18 * Real.log (5 / 4) * (1 / x ^ (3 / 8 : ℝ)) ≤
      Real.log (5 / 4) / 128 := by
  have hx₁ : 1 ≤ x := (by norm_num only : (1 : ℝ) ≤ 2 ^ 64).trans hx
  have hx₀ : 0 < x := zero_lt_one.trans_le hx₁
  have hlog := Real.log_le_rpow_div hx₀.le (by norm_num only : (0 : ℝ) < 1 / 8)
  have hlog' : Real.log x ≤ 8 * x ^ (1 / 8 : ℝ) := by linarith only [hlog]
  have hlog2 := Real.log_le_sub_one_of_pos (by norm_num only : (0 : ℝ) < 2)
  have hlog4 := Real.log_le_sub_one_of_pos (by norm_num only : (0 : ℝ) < 4)
  have hlog54 := Real.log_le_sub_one_of_pos (by norm_num only : (0 : ℝ) < 5 / 4)
  have hpow₁ := Real.one_le_rpow hx₁ (by norm_num only : (0 : ℝ) ≤ 1 / 8)
  have hpow₂ := pow_le_pow_left₀ (Real.log_nonneg hx₁) hlog' 2
  rw [mul_pow, ← Real.rpow_mul_natCast hx₀.le] at hpow₂
  norm_num only [Nat.cast_ofNat, show (1 / 8 : ℝ) * 2 = 1 / 4 by norm_num only] at hpow₂
  have hdiff₁ : (1 / 4 : ℝ) - 7 / 8 = -(5 / 8) := by norm_num only
  have hdiff₂ : (1 / 8 : ℝ) - 3 / 4 = -(5 / 8) := by norm_num only
  have hdecay : (x ^ (5 / 8 : ℝ))⁻¹ ≤ (x ^ (3 / 8 : ℝ))⁻¹ :=
    inv_anti₀ (Real.rpow_pos_of_pos hx₀ _) (Real.rpow_le_rpow_of_exponent_le hx₁ (by norm_num only))
  have hfirst : (Real.log x) ^ 2 / x ^ (7 / 8 : ℝ) ≤ 64 * (x ^ (3 / 8 : ℝ))⁻¹ := by
    calc
      _ ≤ (64 * x ^ (1 / 4 : ℝ)) / x ^ (7 / 8 : ℝ) :=
        div_le_div_of_nonneg_right hpow₂ (Real.rpow_nonneg hx₀.le _)
      _ = 64 * (x ^ (5 / 8 : ℝ))⁻¹ := by
        rw [mul_div_assoc, ← Real.rpow_sub hx₀, hdiff₁, Real.rpow_neg hx₀.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left hdecay (by norm_num only)
  have hsecond : (Real.log 2 + Real.log x) / x ^ (3 / 4 : ℝ) ≤ 9 * (x ^ (3 / 8 : ℝ))⁻¹ := by
    calc
      _ ≤ (9 * x ^ (1 / 8 : ℝ)) / x ^ (3 / 4 : ℝ) :=
        div_le_div_of_nonneg_right (by linarith only [hpow₁, hlog', hlog2])
          (Real.rpow_nonneg hx₀.le _)
      _ = 9 * (x ^ (5 / 8 : ℝ))⁻¹ := by
        rw [mul_div_assoc, ← Real.rpow_sub hx₀, hdiff₂, Real.rpow_neg hx₀.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left hdecay (by norm_num only)
  have hd : 0 ≤ (x ^ (3 / 8 : ℝ))⁻¹ := inv_nonneg.mpr (Real.rpow_nonneg hx₀.le _)
  have hmiddle :=
    mul_le_mul_of_nonneg_left hsecond
      (by linarith only [Real.log_nonneg (by norm_num only : (1 : ℝ) ≤ 4)] :
        0 ≤ 4 * (Real.log 4 + 4))
  have hcoeff :=
    mul_le_mul_of_nonneg_right
      (by linarith only [hlog4, hlog54] : 32 + 36 * (Real.log 4 + 4) + 18 * Real.log (5 / 4) ≤ 302)
      hd
  calc
    _ ≤ 302 * (x ^ (3 / 8 : ℝ))⁻¹ := by
      simp only [one_div]
      nlinarith only [hfirst, hmiddle, hcoeff]
    _ ≤ _ := by
      have hbase :=
        Real.rpow_le_rpow (by norm_num only : (0 : ℝ) ≤ (2 : ℝ) ^ 64) hx
          (by norm_num only : (0 : ℝ) ≤ 3 / 8)
      rw [← Real.rpow_natCast_mul (by norm_num only : (0 : ℝ) ≤ 2)] at hbase
      norm_num only [Nat.cast_ofNat, show (64 : ℝ) * (3 / 8) = 24 by norm_num only,
        Real.rpow_ofNat] at hbase
      have hinv := inv_anti₀ (by norm_num only : (0 : ℝ) < 16777216) hbase
      have hlow := Real.one_sub_inv_le_log_of_pos (by norm_num only : (0 : ℝ) < 5 / 4)
      have hfinal := mul_le_mul_of_nonneg_left hinv (by norm_num only : (0 : ℝ) ≤ 302)
      norm_num only at hfinal hlow
      linarith only [hfinal, hlow]

open Classical in
/-- For time at least `2^64` and eighth-root bounds on the modulus and cutoff,
the scalar theta error fits `x * log(5/4)/32`. Apply the normalized
envelope bound at this time. -/
theorem scalar_theta_budget_at :
    ∀ q : ℕ,
      ∀ [NeZero q],
        ∀ L x : ℝ,
          (2 : ℝ) ^ 64 ≤ x →
            1 ≤ L →
            (q : ℝ) ≤ x ^ (1 / 8 : ℝ) →
            L ≤ x ^ (1 / 8 : ℝ) →
            (1 / 2 : ℝ) * q.primeFactors.card * (Real.log x) ^ 2 +
                (4 * (Real.log (5 / 4) / 512) * x +
                  2 * (((Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1).card : ℝ) *
                    ((Real.log 4 + 4) * (2 * L) * Real.log (2 * L))) +
                18 * (q.totient : ℝ) * Real.sqrt x * Real.log (5 / 4) ≤
              (1 / 32 : ℝ) * x * Real.log (5 / 4) := by
  have hl : 0 < Real.log (5 / 4) := Real.log_pos (by norm_num only)
  intro q inst L x hx hL hq hLs
  have hx2 : 2 ≤ x := (by norm_num only : (2 : ℝ) ≤ 2 ^ 64).trans hx
  have hxp : 0 < x := by linarith only [hx2]
  have hm := mul_le_mul_of_nonneg_left (scalar_theta_envelope_at hx) hxp.le
  have hb := scalar_theta_budget_le_envelope hx2 hL hq hLs (ε := Real.log (5 / 4) / 512)
  have hp1 := rpow_eq_time_div_complement hxp (1 / 8)
  have hp2 := rpow_eq_time_div_complement hxp (1 / 4)
  have hp3 := rpow_eq_time_div_complement hxp (5 / 8)
  norm_num only at hp1 hp2 hp3
  rw [hp1, hp2, hp3] at hb
  simp only [div_eq_mul_inv] at hb hm
  nlinarith only [hb, hm, mul_pos hl hxp]

open Classical in
/-- An absolute time threshold absorbs the scalar theta budget at tolerance log(5/4)/512
whenever both modulus and cutoff are bounded by the eighth root of time. The threshold
is chosen before both parameters using the explicit normalized envelope bound. -/
theorem exists_uniform_scalar_theta_budget_threshold :
    ∃ X : ℝ,
      2 ≤ X ∧
        ∀ q : ℕ,
          ∀ [NeZero q],
            ∀ L x : ℝ,
              X ≤ x →
                1 ≤ L →
                (q : ℝ) ≤ x ^ (1 / 8 : ℝ) →
                L ≤ x ^ (1 / 8 : ℝ) →
                (1 / 2 : ℝ) * q.primeFactors.card * (Real.log x) ^ 2 +
                    (4 * (Real.log (5 / 4) / 512) * x +
                      2 * (((Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1).card : ℝ) *
                        ((Real.log 4 + 4) * (2 * L) * Real.log (2 * L))) +
                    18 * (q.totient : ℝ) * Real.sqrt x * Real.log (5 / 4) ≤
                  (1 / 32 : ℝ) * x * Real.log (5 / 4) := by
  exact ⟨(2 : ℝ) ^ 64, by norm_num only, scalar_theta_budget_at⟩

end PseudoPrime.AnalyticNumberTheory.AGP
