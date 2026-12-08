/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTest.MillerRabin.AGP.LarsenLogSpacing
public import PseudoPrime.AnalyticNumberTheory.GRH.Definition
import PseudoPrime.AnalyticNumberTheory.AGP.LarsenSieveGRH

/-! # Distribution of the Larsen forms under GRH -/

namespace PseudoPrime.PrimeTest.MillerRabin.AGP

/-- At a nonnegative sieve parameter, the product of primes at most `y`
has logarithm at most `3 * y`. Apply the Chebyshev product bound. -/
private theorem larsen_prime_product_log {y : ℝ} (hy : 0 ≤ y) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ y) : Real.log (P.prod id : ℕ) ≤ 3 * y := by
  have h₄ := (Real.log_le_sub_one_of_pos (by norm_num only : (0 : ℝ) < 4)).trans_eq
    (by norm_num only : (4 : ℝ) - 1 = 3)
  rw [Nat.cast_prod]
  exact (larsen_log_prime_product P hy hP).trans (mul_le_mul_of_nonneg_right h₄ hy)

/-- The common slope bound formed from the two auxiliary products has
logarithm at most `12*y` for `y ≥ 1`. -/
private theorem larsen_slope_cap_log {y : ℝ} (hy : 1 ≤ y) (P S : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ y) (hS : ∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ y) :
    Real.log (4 * S.prod id * (P.prod id) ^ 2 : ℕ) ≤ 12 * y := by
  have hP₀ : (0 : ℝ) < (P.prod id : ℕ) :=
    Nat.cast_pos.mpr (Finset.prod_pos fun p hp ↦ (hP p hp).1.pos)
  have hS₀ : (0 : ℝ) < (S.prod id : ℕ) :=
    Nat.cast_pos.mpr (Finset.prod_pos fun p hp ↦ (hS p hp).1.pos)
  have h₄ : (0 : ℝ) < 4 := by norm_num only
  have hd := larsen_prime_product_log (zero_le_one.trans hy) P hP
  have hr := larsen_prime_product_log (zero_le_one.trans hy) S hS
  push_cast only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [Real.log_mul (mul_ne_zero h₄.ne' hS₀.ne') (pow_ne_zero _ hP₀.ne'),
    Real.log_mul h₄.ne' hS₀.ne', Real.log_pow, Nat.cast_ofNat]
  linarith only [hd, hr, Real.log_le_sub_one_of_pos h₄, hy]

/-- Under GRH, every usable Larsen form has at least `Y / (4 * log Y)`
prime values on the rounded sieve interval. Its total residue-count error
relative to that count and the totient ratio is at most `Y / log Y ^ n`.
The bounds are uniform over the auxiliary prime sets, the chosen divisor,
and the usable residue. -/
public theorem larsen_form_counts_of_GRH
    (hG : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (n : ℕ) {s : ℝ} (hs : 1 < s) :
    ∀ᶠ y : ℝ in Filter.atTop, ∀ P S : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ y) →
      (∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ y) →
      let Y := larsenSieveLength s y
      let D := P.prod id
      let R := S.prod id
      ∀ {c d : ℕ}, c < 2 * D → d ∣ D → (2 * R * d * c + 1).Coprime D →
        let A := 4 * R * D * d
        let B := 2 * R * d * c + 1
        ∀ (F : Finset ℕ), (∀ q ∈ F, 0 < q ∧ (q : ℝ) ≤ (Y : ℝ) ^ (1 / 3 : ℝ)) →
          ∀ r : ℕ → ℕ, (∀ q ∈ F, (A * r q + B).Coprime (A * q)) →
            let N : ℝ := (((Finset.Ico Y (2 * Y)).filter
              (fun t ↦ (AnalyticNumberTheory.AGP.larsenForm D R c d t).Prime)).card : ℝ)
            (Y : ℝ) / (4 * Real.log Y) ≤ N ∧
              (∑ q ∈ F, |(((Finset.Ico Y (2 * Y)).filter
                (fun t ↦ (AnalyticNumberTheory.AGP.larsenForm D R c d t).Prime ∧
                  t % q = r q % q)).card : ℝ) -
                    ((A.totient : ℝ) / ((A * q).totient : ℝ)) * N|) ≤
              (Y : ℝ) / Real.log Y ^ n := by
  filter_upwards [AnalyticNumberTheory.AGP.larsen_sieve_counts_of_GRH hG n (C := 12) hs,
    Filter.eventually_ge_atTop (1 : ℝ)] with y h h₁ P S hP hS Y D R c d hc hd hcop A B F hF r hr
  have hD : 0 < D := Finset.prod_pos (fun p hp ↦ (hP p hp).1.pos)
  have hR : 0 < R := Finset.prod_pos (fun p hp ↦ (hS p hp).1.pos)
  have hd₀ := Nat.pos_of_dvd_of_pos hd hD
  have hA : 0 < A := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hR) hD) hd₀
  have hH : 1 ≤ 4 * R * D ^ 2 := Nat.succ_le_of_lt
    (Nat.mul_pos (Nat.mul_pos (by decide) hR) (pow_pos hD _))
  have hY : 1 ≤ Y := Nat.succ_le_of_lt (Nat.cast_pos.mp
    ((Real.exp_pos (y ^ s)).trans_le (Nat.le_ceil _)))
  have hAB := AnalyticNumberTheory.AGP.larsen_sieve_at_residue {d} hD hR hc
    (fun e he ↦ (Finset.mem_singleton.mp he).symm ▸ hd)
    (fun e he ↦ (Finset.mem_singleton.mp he).symm ▸ hcop)
  obtain ⟨_, hBA, hcop', hAH⟩ := hAB.1 d (Finset.mem_singleton_self d)
  have hh := h hY hH (larsen_sieve_log_bounds (zero_le_one.trans h₁)).1
    (larsen_slope_cap_log h₁ P S hP hS) F hA hAH hBA.le hcop'.symm hF r hr
  simpa only [AnalyticNumberTheory.AGP.larsen_form_affine] using hh

end PseudoPrime.PrimeTest.MillerRabin.AGP
