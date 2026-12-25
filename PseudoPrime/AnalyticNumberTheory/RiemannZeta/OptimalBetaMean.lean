/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalBetaCorrection
import Mathlib.Algebra.Order.Floor.Semifield

/-! # Dyadic mean square of the squarefree totient quotient -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- On multiples of p the quotient m/p lies in the dyadic interval
with upper endpoint n/p. Apply the mean estimate at this smaller scale. -/
private theorem beta_correction_sum {n p : ℕ} (hp : p.Prime)
    (h : (∑ k ∈ Finset.Ioc (n / p / 2) (n / p), sieveBeta k ^ 2) ≤ 2.1 * (↑(n / p) : ℝ)) :
    (∑ m ∈ Finset.Ioc (n / 2) n, betaCorrection p m) ≤
      (sieveBeta p ^ 2 - 1) / p * (2.1 * (n : ℝ)) := by
  have ht :
    (∑ m ∈ Finset.Ioc (n / 2) n with p ∣ m, sieveBeta (m / p) ^ 2) ≤
      ∑ k ∈ Finset.Ioc (n / p / 2) (n / p), sieveBeta k ^ 2 := by
    apply Finset.sum_le_sum_of_injOn (fun m ↦ m / p)
    · intro a ha b hb he
      exact
        (Nat.div_mul_cancel (Finset.mem_filter.mp ha).2).symm.trans
          ((congrArg (fun k ↦ k * p) he).trans (Nat.div_mul_cancel (Finset.mem_filter.mp hb).2))
    · intro x hx
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hu, hd⟩ := Finset.mem_filter.mp hm
      obtain ⟨hl, hr⟩ := Finset.mem_Ioc.mp hu
      rw [Finset.mem_Ioc, Nat.div_div_eq_div_mul, Nat.mul_comm p 2, ← Nat.div_div_eq_div_mul,
        Nat.div_lt_iff_lt_mul hp.pos, Nat.le_div_iff_mul_le hp.pos, Nat.div_mul_cancel hd]
      exact ⟨hl, hr⟩
    · exact fun _ _ ↦ le_rfl
    · exact fun _ _ _ ↦ sq_nonneg _
  unfold betaCorrection
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left (ht.trans h) (sieve_prime_excess hp)).trans
  apply
    le_trans
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left Nat.cast_div_le (by norm_num only : (0 : ℝ) ≤ 2.1))
        (sieve_prime_excess hp))
  exact le_of_eq (by ring)

/-- Split the dyadic sum into the periodic term and corrections
from primes five through n. Each correction uses a strictly smaller
endpoint, so the recurrence is finite. -/
private theorem beta_dyadic_step (n : ℕ)
    (ih : ∀ k < n, (∑ m ∈ Finset.Ioc (k / 2) k, sieveBeta m ^ 2) ≤ 2.1 * (k : ℝ)) :
    (∑ m ∈ Finset.Ioc (n / 2) n, sieveBeta m ^ 2) ≤ 2.1 * (n : ℝ) := by
  let t := (Finset.Icc 5 n).filter Nat.Prime
  have ht (p : ℕ) (h : p ∈ t) : p.Prime ∧ 5 ≤ p :=
    ⟨(Finset.mem_filter.mp h).2, (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).1⟩
  have hu (p : ℕ) (h : p ∈ t) : p ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).2
  have hc (m : ℕ) (h : m ∈ Finset.Ioc (n / 2) n) (p : ℕ) (hp : p.Prime) (hl : 5 ≤ p) (hd : p ∣ m) :
    p ∈ t := by
    obtain ⟨ha, hb⟩ := Finset.mem_Ioc.mp h
    exact
      Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hl, (Nat.le_of_dvd ((Nat.zero_le _).trans_lt ha) hd).trans hb⟩, hp⟩
  apply (Finset.sum_le_sum (fun m h ↦ beta_pointwise t ht m (hc m h))).trans
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  apply (add_le_add_left (beta_base_bound n) _).trans
  split
  · have hn := ‹5 ≤ n›
    have hp := Nat.lt_of_lt_of_le (by decide : 0 < 5) hn
    have he :=
      beta_prime_sum t ht (x := n)
        (by simpa only [Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hn)
        (fun p h ↦ Nat.cast_le.mpr (hu p h))
    have hr : (0 : ℝ) < n := Nat.cast_pos.mpr hp
    have hh := mul_le_mul_of_nonneg_right he (mul_pos (by norm_num only : (0 : ℝ) < 2.1) hr).le
    rw [Finset.sum_mul] at hh
    apply
      (add_le_add_right
          ((Finset.sum_le_sum
                (fun p h ↦
                  beta_correction_sum (ht p h).1
                    (ih _ (Nat.div_lt_self hp (ht p h).1.one_lt)))).trans
            hh)
          _).trans
    linarith only [hr, one_div_mul_cancel hr.ne']
  · have he : t = ∅ :=
      Finset.eq_empty_of_forall_notMem fun p h ↦ ‹¬5 ≤ n› ((ht p h).2.trans (hu p h))
    rw [he, Finset.sum_empty, add_zero]

/-- The squarefree totient quotient satisfies (E4) for every
positive real endpoint, including the empty interval below one.
Floor division by two preserves the dyadic lower endpoint. -/
theorem sieve_beta_mean (T : ℝ) (ht : 0 < T) :
    (∑ n ∈ sieveDyadic T, sieveBeta n ^ 2) ≤ 2.1 * T := by
  have h (n : ℕ) : (∑ m ∈ Finset.Ioc (n / 2) n, sieveBeta m ^ 2) ≤ 2.1 * (n : ℝ) :=
    Nat.strong_induction_on n beta_dyadic_step
  rw [sieveDyadic, Nat.floor_div_ofNat]
  exact (h _).trans (mul_le_mul_of_nonneg_left (Nat.floor_le ht.le) (by norm_num only))

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
