/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.NumberTheory.Chebyshev

/-! # Reciprocal prime logarithm sums from Chebyshev's theta bound -/

public section

namespace PseudoPrime.AnalyticNumberTheory.PrimeSums

/--
Inputs: a positive natural upper endpoint.
Claim: the sum of log p / p over primes up to the endpoint equals its Abel transform
against Chebyshev's theta function.
Proof: apply finite Abel summation with the reciprocal weight and identify each partial prime-log
sum with `Chebyshev.theta`.
Role: supplies the analytic identity used to derive the prime-weight energy bound for the hybrid
zero-density estimate.
-/
theorem primeLogSum_abel (n : ℕ) (hn : 1 ≤ n) :
    (∑ k ∈ Finset.Ioc 1 n, if Nat.Prime k then Real.log (k : ℝ) / k else 0) =
      Chebyshev.theta n / n + ∫ t in Set.Ioc (1 : ℝ) n, (t ^ 2)⁻¹ * Chebyshev.theta t := by
  let c : ℕ → ℝ := fun k => if Nat.Prime k then Real.log k else 0
  let f : ℝ → ℝ := fun x => x⁻¹
  have hdiff : ∀ t ∈ Set.Icc (1 : ℝ) n, DifferentiableAt ℝ f t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one ht.1)
    exact ((hasDerivAt_id t).inv ht0).differentiableAt
  have hsqcont : ContinuousOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.Icc (1 : ℝ) n) := by
    apply ContinuousOn.inv₀ (continuousOn_id.pow 2)
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one ht.1)
    exact pow_ne_zero 2 ht0
  have hderivcont : ContinuousOn (deriv f) (Set.Icc (1 : ℝ) n) := by
    change ContinuousOn (fun t : ℝ => deriv (fun x : ℝ => x⁻¹) t) _
    convert hsqcont.neg using 1
    ext t
    simp only [deriv_inv, Pi.neg_apply]
  have hint : MeasureTheory.IntegrableOn (deriv f) (Set.Icc (1 : ℝ) n) :=
    ContinuousOn.integrableOn_compact isCompact_Icc hderivcont
  have habel :=
    sum_mul_eq_sub_sub_integral_mul (c := c) (a := (1 : ℝ)) (b := n) (by norm_num only)
      (by exact_mod_cast hn) hdiff hint
  have hcSum (x : ℝ) : (∑ k ∈ Finset.Icc 0 ⌊x⌋₊, c k) = Chebyshev.theta x := by
    dsimp only [c]
    rw [Chebyshev.theta_eq_sum_primesLE, Nat.primesLE_eq_filter_Icc_zero]
    simp only [Finset.sum_filter]
  have hthetaOne : Chebyshev.theta (1 : ℝ) = 0 :=
    Chebyshev.theta_eq_zero_of_le_one (by norm_num only)
  have hsumN : (∑ k ∈ Finset.Icc 0 n, c k) = Chebyshev.theta n := by
    simpa only [Nat.floor_natCast] using hcSum (n : ℝ)
  have hsumOne : (∑ k ∈ Finset.Icc 0 1, c k) = 0 := by
    simpa only [Nat.floor_one, hthetaOne] using hcSum (1 : ℝ)
  rw [Nat.floor_natCast, Nat.floor_one, hsumN, hsumOne, mul_zero, sub_zero] at habel
  simp only [hcSum, f, deriv_inv, neg_mul, MeasureTheory.integral_neg, sub_neg_eq_add] at habel
  rw [← div_eq_inv_mul] at habel
  rw [← habel]
  exact Finset.sum_congr rfl fun k _ => by simp only [c, mul_ite, mul_zero, div_eq_inv_mul]

/--
Inputs: a positive natural upper endpoint.
Claim: the finite sum of prime logarithms divided by their primes is bounded by Chebyshev's
constant times `1 + log n`.
Proof: apply the Abel identity, Chebyshev's pointwise bound, and the integral of `1 / t`.
Role: supplies the first-order estimate used to bound the prime logarithmic energy in the hybrid
large-sieve specialization.
-/
theorem primeLogSum_le (n : ℕ) (hn : 1 ≤ n) :
    (∑ k ∈ Finset.Ioc 1 n, if Nat.Prime k then Real.log (k : ℝ) / k else 0) ≤
      Real.log 4 * (1 + Real.log n) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (by norm_num only) hn1
  have hthetaInt : IntervalIntegrable Chebyshev.theta MeasureTheory.volume (1 : ℝ) n :=
    Chebyshev.theta_mono.intervalIntegrable
  have hpointNonzero (t : ℝ) (ht : t ∈ Set.uIcc (1 : ℝ) n) : t ≠ 0 := by
    rw [Set.uIcc_of_le hn1] at ht
    exact ne_of_gt (lt_of_lt_of_le zero_lt_one ht.1)
  have hkernelCont : ContinuousOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.uIcc (1 : ℝ) n) := by
    apply ContinuousOn.inv₀ (continuousOn_id.pow 2)
    intro t ht
    exact pow_ne_zero 2 (hpointNonzero t ht)
  have hinvCont : ContinuousOn (fun t : ℝ => t⁻¹) (Set.uIcc (1 : ℝ) n) := by
    apply ContinuousOn.inv₀ continuousOn_id
    exact hpointNonzero
  have hleftInt :
    IntervalIntegrable (fun t : ℝ => (t ^ 2)⁻¹ * Chebyshev.theta t) MeasureTheory.volume 1 n :=
    hthetaInt.continuousOn_mul hkernelCont
  have hrightInt : IntervalIntegrable (fun t : ℝ => Real.log 4 * t⁻¹) MeasureTheory.volume 1 n :=
    (continuousOn_const.mul hinvCont).intervalIntegrable
  have hpointwise : ∀ t ∈ Set.Icc (1 : ℝ) n, (t ^ 2)⁻¹ * Chebyshev.theta t ≤ Real.log 4 * t⁻¹ := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    have htheta := Chebyshev.theta_le_log4_mul_x (le_of_lt htpos)
    have hkernel : 0 ≤ (t ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg t)
    calc
      (t ^ 2)⁻¹ * Chebyshev.theta t ≤ (t ^ 2)⁻¹ * (Real.log 4 * t) :=
        mul_le_mul_of_nonneg_left htheta hkernel
      _ = Real.log 4 * t⁻¹ := by
        rw [← inv_pow, sq, mul_left_comm, mul_assoc, inv_mul_cancel₀ htpos.ne', mul_one]
  have hintegral := intervalIntegral.integral_mono_on hn1 hleftInt hrightInt hpointwise
  have hintegral' :
    (∫ t in (1 : ℝ)..n, (t ^ 2)⁻¹ * Chebyshev.theta t) ≤ Real.log 4 * Real.log n := by
    calc
      (∫ t in (1 : ℝ)..n, (t ^ 2)⁻¹ * Chebyshev.theta t) ≤ ∫ t in (1 : ℝ)..n, Real.log 4 * t⁻¹ :=
        hintegral
      _ = Real.log 4 * Real.log n := by
        rw [intervalIntegral.integral_const_mul, integral_inv_of_pos (by norm_num only) hnpos]
        simp only [div_one]
  have hfirst := (div_le_iff₀ hnpos).mpr (Chebyshev.theta_le_log4_mul_x hnpos.le)
  have habel := primeLogSum_abel n hn
  rw [← intervalIntegral.integral_of_le hn1] at habel
  calc
    _ = Chebyshev.theta n / n + ∫ t in (1 : ℝ)..n, (t ^ 2)⁻¹ * Chebyshev.theta t := habel
    _ ≤ Real.log 4 + Real.log 4 * Real.log n := add_le_add hfirst hintegral'
    _ = Real.log 4 * (1 + Real.log n) := by ring

/-- For any natural endpoint n, the sum of (log p)² / p over primes up to n
is at most log 4 times log n times (1 + log n). The sum vanishes at zero.
For positive n, bound one logarithm by log n and use the first moment.
This controls the coefficient energy in the hybrid large sieve. -/
theorem primeLogSqSum_le (n : ℕ) :
    (∑ p ∈ (Finset.Ioc 1 n).filter Nat.Prime, Real.log (p : ℝ) ^ 2 / p) ≤
      Real.log 4 * Real.log n * (1 + Real.log n) := by
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · simp only [Finset.Ioc_eq_empty_of_le (Nat.zero_le 1), Finset.filter_empty, Finset.sum_empty,
      Nat.cast_zero, Real.log_zero, mul_zero, zero_mul, le_refl]
  have hlogn := Real.log_nonneg (Nat.one_le_cast.mpr hn : (1 : ℝ) ≤ n)
  have hsum := primeLogSum_le n hn
  rw [← Finset.sum_filter] at hsum
  rw [mul_comm (Real.log 4), mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum hlogn)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨hpI, hprime⟩ := Finset.mem_filter.mp hp
  have hpR : 0 < (p : ℝ) := Nat.cast_pos.mpr hprime.pos
  have hlog := Real.log_le_log hpR (Nat.cast_le.mpr (Finset.mem_Ioc.mp hpI).2)
  rw [sq, ← mul_div_assoc]
  exact
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hlog (Real.log_nonneg (Nat.one_le_cast.mpr hprime.pos))) hpR.le

end PseudoPrime.AnalyticNumberTheory.PrimeSums
