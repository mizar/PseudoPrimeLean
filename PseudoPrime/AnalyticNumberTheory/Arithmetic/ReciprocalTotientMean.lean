/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.Harmonic.Bounds
import PseudoPrime.AnalyticNumberTheory.Arithmetic.GrahamSieveWeights
import Mathlib.RingTheory.Radical.NatInt

/-! # Reciprocal totient weights over prefixes and over multiples -/

namespace PseudoPrime.AnalyticNumberTheory.Arithmetic

/-- The totient ratio is unchanged by replacing a positive integer by its radical,
since the Euler product has the same primes. -/
private theorem div_totient_radical {n : ℕ} (hn : 0 < n) :
    let r := UniqueFactorizationMonoid.radical n
    (n : ℝ) / n.totient = (r : ℝ) / r.totient := by
  intro r
  have h : (n : ℚ) / n.totient = (r : ℚ) / r.totient := by
    have hφ : (n.totient : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hn).ne'
    have hφr : ((UniqueFactorizationMonoid.radical n).totient : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.radical_pos _)).ne'
    apply (div_eq_div_iff hφ hφr).mpr
    rw [show r = UniqueFactorizationMonoid.radical n from rfl,
      Nat.totient_eq_mul_prod_factors (UniqueFactorizationMonoid.radical n),
      Nat.primeFactors_radical, Nat.totient_eq_mul_prod_factors n]
    ring
  simpa only [Rat.cast_div, Rat.cast_natCast] using congrArg (fun z : ℚ ↦ (z : ℝ)) h

/-- Bound the reciprocal totient of a positive integer by summing over its squarefree divisors.
Start from the exact divisor identity for the radical. -/
private theorem inv_totient_divisor_le {n Q : ℕ} (hn : 0 < n) (hnQ : n ≤ Q) :
    1 / (n.totient : ℝ) ≤
      ∑ d ∈ ((Finset.Icc 1 Q).filter Squarefree).filter (fun d ↦ d ∣ n),
        1 / ((n : ℝ) * (d.totient : ℝ)) := by
  let r := UniqueFactorizationMonoid.radical n
  have hr : (r : ℝ) / r.totient = ∑ d ∈ r.divisors, 1 / (d.totient : ℝ) :=
    div_totient_eq_divisor_sum UniqueFactorizationMonoid.squarefree_radical
  have he : (∑ d ∈ r.divisors, 1 / ((n : ℝ) * (d.totient : ℝ))) = 1 / (n.totient : ℝ) := by
    have hf (d : ℕ) : 1 / ((n : ℝ) * (d.totient : ℝ)) = (1 / (d.totient : ℝ)) / (n : ℝ) := by
      rw [div_div, mul_comm]
    simp only [hf, ← Finset.sum_div, ← hr, r, ← div_totient_radical hn]
    rw [div_div, mul_comm, ← div_div, div_self (Nat.cast_pos.mpr hn).ne']
  rw [← he]
  refine
    Finset.sum_le_sum_of_subset_of_nonneg ?_
      (fun _ _ _ ↦ one_div_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
  intro d hd
  have hd' := Nat.dvd_of_mem_divisors hd
  have hdn := hd'.trans UniqueFactorizationMonoid.radical_dvd_self
  exact
    Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, (Nat.le_of_dvd hn hdn).trans hnQ⟩,
            UniqueFactorizationMonoid.squarefree_radical.squarefree_of_dvd hd'⟩,
        hdn⟩

/-- At a positive step, reindex the multiples up to `Q` by their positive quotients. -/
private theorem sum_positive_multiples {A : Type*} [AddCommMonoid A] {Q d : ℕ} (hd : 0 < d)
    (f : ℕ → A) :
    (∑ n ∈ (Finset.Icc 1 Q).filter (fun n ↦ d ∣ n), f n) =
      ∑ k ∈ Finset.Icc 1 (Q / d), f (d * k) := by
  have hdvd {n : ℕ} (hn : n ∈ (Finset.Icc 1 Q).filter (fun n ↦ d ∣ n)) : d ∣ n :=
    (Finset.mem_filter.mp hn).2
  have he {n : ℕ} (hn : n ∈ (Finset.Icc 1 Q).filter (fun n ↦ d ∣ n)) : d * (n / d) = n :=
    Nat.mul_div_cancel' (hdvd hn)
  refine Finset.sum_bij (fun n _ ↦ n / d) ?_ ?_ ?_ (fun n hn ↦ congrArg f (he hn).symm)
  · intro n hn
    obtain ⟨h₀, hQ⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
    exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h₀ (hdvd hn)) hd, Nat.div_le_div_right hQ⟩
  · intro n hn m hm h
    rw [← he hn, ← he hm, h]
  · intro k hk
    obtain ⟨h₀, hQ⟩ := Finset.mem_Icc.mp hk
    exact
      ⟨d * k,
        Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd h₀, mul_comm k d ▸ (Nat.le_div_iff_mul_le hd).mp hQ⟩,
            dvd_mul_right _ _⟩,
        Nat.mul_div_cancel_left _ hd⟩

/-- The reciprocal sum over positive integers through `Q` is at most `1 + log Q`. -/
private theorem harmonic_prefix_bound (Q : ℕ) :
    (∑ k ∈ Finset.Icc 1 Q, 1 / (k : ℝ)) ≤ 1 + Real.log Q := by
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div] using
    harmonic_le_one_add_log Q

/-- The sum of reciprocal totients through `Q` is at most `4 * (1 + log Q)`.
Sum first over squarefree divisors. Each divisor gives a harmonic sum over multiples,
and the reciprocal divisor mass is at most four. -/
public theorem inv_totient_prefix_le (Q : ℕ) :
    (∑ n ∈ Finset.Icc 1 Q, 1 / (n.totient : ℝ)) ≤ 4 * (1 + Real.log Q) := by
  let S := Finset.Icc 1 Q
  let D := S.filter Squarefree
  have hp (d : ℕ) (hd : d ∈ D) : 0 < d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
  calc
    _ ≤ ∑ n ∈ S, ∑ d ∈ D.filter (fun d ↦ d ∣ n), 1 / ((n : ℝ) * (d.totient : ℝ)) :=
      Finset.sum_le_sum fun n hn ↦
        inv_totient_divisor_le (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2
    _ = ∑ d ∈ D, ∑ n ∈ S.filter (fun n ↦ d ∣ n), 1 / ((n : ℝ) * (d.totient : ℝ)) := by
      simp only [Finset.sum_filter]
      exact Finset.sum_comm
    _ = ∑ d ∈ D, (1 / ((d : ℝ) * (d.totient : ℝ))) * ∑ k ∈ Finset.Icc 1 (Q / d), 1 / (k : ℝ) := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [sum_positive_multiples (hp d hd), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [Nat.cast_mul]
      ring
    _ ≤ ∑ d ∈ D, (1 / ((d : ℝ) * (d.totient : ℝ))) * (1 + Real.log Q) := by
      refine
        Finset.sum_le_sum fun d _ ↦
          mul_le_mul_of_nonneg_left ?_
            (one_div_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
      apply le_trans _ (harmonic_prefix_bound Q)
      exact
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.div_le_self _ _))
          (fun _ _ _ ↦ one_div_nonneg.mpr (Nat.cast_nonneg _))
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact
        mul_le_mul_of_nonneg_right (squarefree_recip_totient_mass_le Q)
          (add_nonneg zero_le_one (Real.log_natCast_nonneg _))

/-- Bound the reciprocal totient weights of multiples of `d > 0` through `Q`.
Supermultiplicativity separates the totient of the step from that of the quotient. -/
public theorem inv_totient_multiples_le {Q d : ℕ} (hd : 0 < d) :
    (∑ n ∈ (Finset.Icc 1 Q).filter (fun n ↦ d ∣ n), 1 / (n.totient : ℝ)) ≤
      4 * (1 + Real.log Q) / (d.totient : ℝ) := by
  rw [sum_positive_multiples hd]
  calc
    _ ≤ ∑ k ∈ Finset.Icc 1 (Q / d), (1 / (k.totient : ℝ)) / (d.totient : ℝ) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [div_div, mul_comm (k.totient : ℝ)]
      exact
        one_div_le_one_div_of_le
          (mul_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr hd))
            (Nat.cast_pos.mpr (Nat.totient_pos.mpr (Finset.mem_Icc.mp hk).1)))
          (by exact_mod_cast Nat.totient_super_multiplicative d k)
    _ ≤ _ := by
      rw [← Finset.sum_div]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      apply le_trans _ (inv_totient_prefix_le Q)
      exact
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.div_le_self _ _))
          (fun _ _ _ ↦ one_div_nonneg.mpr (Nat.cast_nonneg _))

end PseudoPrime.AnalyticNumberTheory.Arithmetic
