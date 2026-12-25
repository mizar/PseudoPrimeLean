/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalBetaPrimes

/-! # Pointwise reduction to smaller dyadic intervals -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Multiplicativity on squarefree products turns removal of one
prime into an exact multiplicative change of the envelope. -/
theorem sieve_beta_mul {a b : ℕ} (h : Squarefree (a * b)) :
    sieveBeta (a * b) = sieveBeta a * sieveBeta b := by
  obtain ⟨hc, ha, hb⟩ := Nat.squarefree_mul_iff.mp h
  simp only [sieveBeta, h, ha, hb, ite_true, Nat.totient_mul hc, Nat.cast_mul, div_mul_div_comm]

/-- The squarefree envelope increases along divisibility chains
ending at a squarefree integer. Factor out the smaller integer. -/
private theorem beta_sq_mono {a b : ℕ} (hb : Squarefree b) (hd : a ∣ b) :
    sieveBeta a ^ 2 ≤ sieveBeta b ^ 2 := by
  have hs : Squarefree (a * (b / a)) := by
    rw [Nat.mul_div_cancel' hd]; exact hb
  have he := sieve_beta_mul hs
  rw [Nat.mul_div_cancel' hd] at he
  have ht := (Nat.squarefree_mul_iff.mp hs).2.2
  have hp := Nat.totient_pos.mpr (Nat.pos_of_ne_zero ht.ne_zero)
  rw [he, mul_pow]
  apply le_mul_of_one_le_right (sq_nonneg _)
  rw [sieveBeta, ite_eq_left ht]
  exact one_le_pow₀ ((one_le_div (Nat.cast_pos.mpr hp)).mpr (Nat.cast_le.mpr (Nat.totient_le _)))

/-- In the absence of large prime factors a squarefree number
divides six. A six-entry calculation verifies the initial bound. -/
private theorem beta_only_small {n : ℕ} (hs : Squarefree n)
    (h : ∀ p : ℕ, p.Prime → 5 ≤ p → p ∣ n → False) : sieveBeta n ^ 2 ≤ (betaBase n : ℝ) / 4 := by
  have ht : n.primeFactors ⊆ ({2, 3} : Finset ℕ) := by
    intro p hp
    obtain ⟨ha, hb, _⟩ := Nat.mem_primeFactors.mp hp
    have he : p < 5 := Nat.lt_of_not_ge (fun hx ↦ h p ha hx hb)
    have hu : ∀ j : Fin 5, j.val.Prime → j.val ∈ ({2, 3} : Finset ℕ) := by decide
    exact hu ⟨p, he⟩ ha
  have hd := Finset.prod_dvd_prod_of_subset _ _ (fun p ↦ p) ht
  rw [Nat.prod_primeFactors_of_squarefree hs] at hd
  have hh : n ∣ 6 := by
    simpa only [Finset.prod_insert (by decide : 2 ∉ ({3} : Finset ℕ)), Finset.prod_singleton,
      show 2 * 3 = 6 by decide] using hd
  have hn := Nat.le_of_dvd (by decide : 0 < 6) hh
  have hu : ∀ j : Fin 7, j.val ∣ 6 → j.val ^ 2 * 4 ≤ betaBase j.val * j.val.totient ^ 2 := by
    decide +kernel
  have he := Nat.cast_le (α := ℝ) |>.mpr (hu ⟨n, Nat.lt_succ_of_le hn⟩ hh)
  have hp : 0 < (n.totient : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hs.ne_zero))
  rw [sieveBeta, ite_eq_left hs, div_pow, div_le_div_iff₀ (sq_pos_of_pos hp) (by norm_num only)]
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using he

/-- Multiplying by a prime at least five preserves the three
divisibility tests defining the periodic part. -/
private theorem beta_base_mul {p : ℕ} (hp : p.Prime) (hl : 5 ≤ p) (m : ℕ) :
    betaBase (p * m) = betaBase m := by
  have he (k : ℕ) (hk : 0 < k) (hu : k < 5) : k ∣ p * m ↔ k ∣ m :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk (hu.trans_le hl))).symm.dvd_mul_left
  simp only [betaBase, he 4 (by decide) (by decide), he 2 (by decide) (by decide),
    he 3 (by decide) (by decide)]

/-- The correction for a prime p is the excess in its squared
factor times the squared envelope at the smaller index n/p. -/
@[expose]
noncomputable def betaCorrection (p n : ℕ) : ℝ :=
  if p ∣ n then (sieveBeta p ^ 2 - 1) * sieveBeta (n / p) ^ 2 else 0

/-- All prime corrections are nonnegative, also off the multiples
of p. This permits an upper sum over an entire prime range. -/
theorem beta_correction_nonneg {p : ℕ} (hp : p.Prime) (n : ℕ) : 0 ≤ betaCorrection p n := by
  unfold betaCorrection
  split
  · exact mul_nonneg (sieve_prime_excess hp) (sq_nonneg _)
  · exact le_rfl

/-- Existing corrections cannot decrease after adjoining a new
prime to a squarefree product. Compare the two quotient indices. -/
private theorem beta_correction_mono {p q m : ℕ} (hq : q.Prime) (hs : Squarefree (p * m)) :
    betaCorrection q m ≤ betaCorrection q (p * m) := by
  by_cases h : q ∣ m
  · have he := Nat.dvd_mul_left_of_dvd h p
    have ht := hs.squarefree_of_dvd (Nat.div_dvd_of_dvd he)
    rw [betaCorrection, betaCorrection, ite_eq_left h, ite_eq_left he]
    apply mul_le_mul_of_nonneg_left _ (sieve_prime_excess hq)
    apply beta_sq_mono ht
    rw [Nat.mul_div_assoc p h]
    exact dvd_mul_left _ _
  · rw [betaCorrection, ite_eq_right_iff.mpr (fun he ↦ (h he).elim)]
    exact beta_correction_nonneg hq _

/-- The new prime contributes exactly its own correction. Its old
correction was zero since the product is squarefree. -/
private theorem beta_correction_step {p m : ℕ} (hp : p.Prime) (hs : Squarefree (p * m)) :
    sieveBeta (p * m) ^ 2 = sieveBeta m ^ 2 + betaCorrection p (p * m) ∧
      betaCorrection p m = 0 := by
  have ht := hp.coprime_iff_not_dvd.mp (Nat.coprime_of_squarefree_mul hs)
  rw [sieve_beta_mul hs, betaCorrection, ite_eq_left (dvd_mul_right p m),
    Nat.mul_div_cancel_left _ hp.pos, betaCorrection, ite_eq_right_iff.mpr (fun h ↦ (ht h).elim)]
  exact ⟨by ring, rfl⟩

/-- On adjoining p, add its exact correction and enlarge all other
terms monotonically. This avoids products over sets of large primes. -/
private theorem beta_add_prime {p m : ℕ} {t : Finset ℕ} (hp : p ∈ t) (ht : ∀ q ∈ t, q.Prime ∧ 5 ≤ q)
    (hs : Squarefree (p * m))
    (h : sieveBeta m ^ 2 ≤ (betaBase m : ℝ) / 4 + ∑ q ∈ t, betaCorrection q m) :
    sieveBeta (p * m) ^ 2 ≤ (betaBase (p * m) : ℝ) / 4 + ∑ q ∈ t, betaCorrection q (p * m) := by
  obtain ⟨ha, hb⟩ := ht p hp
  obtain ⟨he, hz⟩ := beta_correction_step ha hs
  rw [← Finset.sum_erase_add t (fun q ↦ betaCorrection q m) hp, hz, add_zero] at h
  rw [he, beta_base_mul ha hb, ← Finset.sum_erase_add t (fun q ↦ betaCorrection q (p * m)) hp, ←
    add_assoc]
  exact
    add_le_add_left
      (h.trans
        (add_le_add_right
          (Finset.sum_le_sum fun q hq ↦ beta_correction_mono (ht q (Finset.mem_erase.mp hq).2).1 hs)
          _))
      _

/-- A finite list containing every prime divisor of n above three
controls the squared envelope by its periodic part and a linear sum
of corrections. Remove one prime at a time by strong induction. -/
theorem beta_pointwise (t : Finset ℕ) (ht : ∀ q ∈ t, q.Prime ∧ 5 ≤ q) (n : ℕ)
    (hc : ∀ p : ℕ, p.Prime → 5 ≤ p → p ∣ n → p ∈ t) :
    sieveBeta n ^ 2 ≤ (betaBase n : ℝ) / 4 + ∑ p ∈ t, betaCorrection p n := by
  induction n using Nat.strong_induction_on with
  | ind n
    ih =>
    have hpos := Finset.sum_nonneg (s := t) (fun p h ↦ beta_correction_nonneg (ht p h).1 n)
    by_cases hs : Squarefree n
    · by_cases hx : ∃ p ∈ t, p ∣ n
      · obtain ⟨p, hp, hd⟩ := hx
        have he := Nat.mul_div_cancel' hd
        have hm :=
          ih (n / p) (Nat.div_lt_self (Nat.pos_of_ne_zero hs.ne_zero) (ht p hp).1.one_lt)
            (fun q ha hb h ↦ hc q ha hb (h.trans (Nat.div_dvd_of_dvd hd)))
        have hh : Squarefree (p * (n / p)) := by
          rw [he]; exact hs
        have hu := beta_add_prime hp ht hh hm
        rw [he] at hu
        exact hu
      · exact
          (beta_only_small hs (fun p ha hb h ↦ hx ⟨p, hc p ha hb h, h⟩)).trans
            (le_add_of_nonneg_right hpos)
    · rw [sieveBeta, ite_eq_right_iff.mpr (fun h ↦ (hs h).elim), zero_pow (by decide : 2 ≠ 0)]
      exact add_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num only)) hpos

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
