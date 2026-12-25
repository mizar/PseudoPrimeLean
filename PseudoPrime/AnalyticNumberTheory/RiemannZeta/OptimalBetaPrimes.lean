/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalBetaBase

/-! # Summing the prime corrections in the dyadic mean square -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- For a prime p the excess β(p)²-1 is nonnegative. This allows
enlarging divisor sums to all primes up to the interval endpoint. -/
theorem sieve_prime_excess {p : ℕ} (hp : p.Prime) : 0 ≤ sieveBeta p ^ 2 - 1 := by
  have ht : (0 : ℝ) < p.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hp.pos)
  rw [sieveBeta, ite_eq_left (Nat.prime_iff.mp hp).squarefree, sub_nonneg]
  exact one_le_pow₀ ((one_le_div ht).mpr (Nat.cast_le.mpr (Nat.totient_le p)))

/-- Each normalized excess at p ≥ 5 is bounded by the difference
of two neighboring odd reciprocals. Retain the exact value at five. -/
private theorem beta_prime_step {p : ℕ} (hp : p.Prime) (hl : 5 ≤ p) :
    (sieveBeta p ^ 2 - 1) / p + 1 / (p : ℝ) ≤ 1 / ((p : ℝ) - 2) ∧
      (p = 5 → (sieveBeta p ^ 2 - 1) / p + 1 / (p : ℝ) = 5 / 16) := by
  have he : (5 : ℝ) ≤ p := by simpa only [Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hl
  have hn : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  rw [sieveBeta, ite_eq_left (Nat.prime_iff.mp hp).squarefree, Nat.totient_prime hp,
    Nat.cast_sub hp.one_le, Nat.cast_one, ← add_div, sub_add_cancel, div_pow, div_div]
  constructor
  · rw [div_le_div_iff₀ (mul_pos (sq_pos_of_pos (by linarith only [he])) hn)
        (by linarith only [he])]
    linarith only [he]
  · intro h
    rw [h, Nat.cast_ofNat]
    norm_num only

/-- Two primes at least five are odd. Distinct ordered primes
therefore leave room to telescope the reciprocal differences. -/
private theorem large_prime_gap {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hl : 5 ≤ p) (h : p < q) :
    (p : ℝ) ≤ (q : ℝ) - 2 := by
  have ht : 2 < p := lt_of_lt_of_le (by decide) hl
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two ht.ne'
  obtain ⟨j, hj⟩ := hq.odd_of_ne_two (ht.trans h).ne'
  have he : k < j := by
    apply Nat.lt_of_not_ge
    intro hn
    exact
      (not_le.mpr h) (hj.le.trans ((Nat.add_le_add_right (Nat.mul_le_mul_left 2 hn) 1).trans hk.ge))
  have hu : p + 2 ≤ q := by linarith only [hk, hj, Nat.succ_le_of_lt he]
  have hv := Nat.cast_le (α := ℝ) |>.mpr hu
  rw [Nat.cast_add, Nat.cast_ofNat] at hv
  exact le_sub_iff_add_le.mpr hv

/-- A finite set of primes between five and x contributes at most
5/16 - 1/x in total. Use the exact initial term and telescope across
gaps, without an estimate of the distribution of primes. -/
theorem beta_prime_sum (t : Finset ℕ) (hp : ∀ p ∈ t, p.Prime ∧ 5 ≤ p) {x : ℝ} (hx : 5 ≤ x)
    (hb : ∀ p ∈ t, (p : ℝ) ≤ x) : (∑ p ∈ t, (sieveBeta p ^ 2 - 1) / p) ≤ 5 / 16 - 1 / x := by
  induction t using Finset.induction_on_max generalizing x with
  | empty =>
    rw [Finset.sum_empty]
    linarith only [div_le_div_of_nonneg_left zero_le_one (by norm_num only) hx]
  | insert p t hg ih =>
    have hmem := Finset.mem_insert_self p t
    obtain ⟨ha, hl⟩ := hp p hmem
    have he := beta_prime_step ha hl
    have hu := div_le_div_of_nonneg_left zero_le_one (Nat.cast_pos.mpr ha.pos) (hb p hmem)
    rw [Finset.sum_insert (fun h ↦ (lt_irrefl p) (hg p h))]
    have ht : ∀ q ∈ t, q.Prime ∧ 5 ≤ q := fun q h ↦ hp q (Finset.mem_insert_of_mem h)
    by_cases hn : t.Nonempty
    · have hk : ∀ q ∈ t, (q : ℝ) ≤ (p : ℝ) - 2 := fun q h ↦
        large_prime_gap (ht q h).1 ha (ht q h).2 (hg q h)
      obtain ⟨q, hq⟩ := hn
      have hv : (5 : ℝ) ≤ q := by
        simpa only [Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr (ht q hq).2
      linarith only [hu, he.1, ih ht (hv.trans (hk q hq)) hk]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty]
      rcases hl.eq_or_lt with h | h
      · linarith only [he.2 h.symm, hu]
      · have h₁ : (6 : ℝ) ≤ p := by
          simpa only [Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr (show 6 ≤ p from h)
        have h₂ : (4 : ℝ) ≤ p - (2 : ℝ) := by linarith only [h₁]
        linarith only [hu, he.1, div_le_div_of_nonneg_left zero_le_one (by norm_num only) h₂]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
