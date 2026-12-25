/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalWeightScale

/-! # The periodic part of the dyadic mean square -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Four times the contribution of primes two and three to the
squared envelope. Multiples of four have zero weight, so this
majorant has period twelve even without a squarefree test. -/
@[expose]
def betaBase (n : ℕ) : ℕ :=
  (if 4 ∣ n then 0 else if 2 ∣ n then 4 else 1) * (if 3 ∣ n then 9 else 4)

/-- The period follows directly from the three divisibility tests. -/
private theorem beta_base_period (n : ℕ) : betaBase (12 + n) = betaBase n := by
  simp only [betaBase, Nat.dvd_add_right (by decide : 4 ∣ 12),
    Nat.dvd_add_right (by decide : 2 ∣ 12), Nat.dvd_add_right (by decide : 3 ∣ 12)]

/-- The cumulative scaled contribution over [0,n] includes a
vanishing initial term and gains 102 with each complete period. -/
private def basePrefix (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), betaBase k

/-- Split off one period at the lower end of the interval. -/
private theorem base_prefix_add (n : ℕ) : basePrefix (n + 12) = 102 + basePrefix n := by
  unfold basePrefix
  rw [Nat.add_comm n 12, Nat.add_assoc, Finset.sum_range_add]
  simp only [beta_base_period, show (∑ k ∈ Finset.range 12, betaBase k) = 102 by decide]

/-- A dyadic interval grows by twelve net terms for each increase
of 24 in its upper endpoint. Check the first period from five
through 28 exactly and propagate the inequality by addition. -/
private theorem base_prefix_bound (n : ℕ) (hn : 5 ≤ n) :
    25 * basePrefix n ≤ 25 * basePrefix (n / 2) + 144 * n + 210 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hs : n < 29
    · have h :
        ∀ k : Fin 29,
          5 ≤ k.val → 25 * basePrefix k.val ≤ 25 * basePrefix (k.val / 2) + 144 * k.val + 210 := by
        decide +kernel
      exact h ⟨n, hs⟩ hn
    · obtain ⟨m, rfl⟩ :=
        Nat.exists_eq_add_of_le (le_trans (by decide : 24 ≤ 29) (Nat.le_of_not_lt hs))
      rw [Nat.add_comm 24 m] at hs ih ⊢
      have hm : 5 ≤ m := Nat.le_of_add_le_add_right (Nat.le_of_not_lt hs : 5 + 24 ≤ m + 24)
      have ht := ih m (Nat.lt_add_of_pos_right (by decide : 0 < 24)) hm
      rw [show m + 24 = m + 12 + 12 by rw [Nat.add_assoc], base_prefix_add, base_prefix_add,
        Nat.add_assoc m 12 12, show 12 + 12 = 12 * 2 by decide,
        Nat.add_mul_div_right _ _ (by decide), base_prefix_add]
      linarith only [ht]

/-- The prefix difference is the exact contribution of the
half-open integer interval. This form avoids natural subtraction. -/
private theorem base_prefix_split (n : ℕ) :
    basePrefix (n / 2) + ∑ m ∈ Finset.Ioc (n / 2) n, betaBase m = basePrefix n := by
  have h : Finset.Ioc (n / 2) n = Finset.Ico (n / 2 + 1) (n + 1) := by
    ext m
    rw [Finset.mem_Ioc, Finset.mem_Ico, Nat.lt_succ_iff, Nat.succ_le_iff]
  rw [h]
  exact Finset.sum_range_add_sum_Ico betaBase (Nat.succ_le_succ (Nat.div_le_self n 2))

/-- The periodic part alone covers endpoints below five. From
five onward it costs at most 1.44n + 2.1, leaving room for the
terms indexed by larger primes in the mean square induction. -/
theorem beta_base_bound (n : ℕ) :
    (∑ m ∈ Finset.Ioc (n / 2) n, (betaBase m : ℝ) / 4) ≤
      if 5 ≤ n then 1.44 * (n : ℝ) + 2.1 else 2.1 * (n : ℝ) := by
  rw [← Finset.sum_div, ← Nat.cast_sum]
  have he := base_prefix_split n
  split
  · have h := base_prefix_bound n ‹5 ≤ n›
    rw [← he] at h
    have ht : 25 * (∑ m ∈ Finset.Ioc (n / 2) n, betaBase m) ≤ 144 * n + 210 := by linarith only [h]
    have hu := Nat.cast_le (α := ℝ) |>.mpr ht
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat,
      Nat.cast_ofNat] at hu
    linarith only [hu]
  · have h : ∀ k : Fin 5, 5 * (∑ m ∈ Finset.Ioc (k.val / 2) k.val, betaBase m) ≤ 42 * k.val := by
      decide
    have ht := Nat.cast_le (α := ℝ) |>.mpr (h ⟨n, Nat.lt_of_not_ge ‹¬5 ≤ n›⟩)
    change (↑(5 * (∑ m ∈ Finset.Ioc (n / 2) n, betaBase m)) : ℝ) ≤ ↑(42 * n) at ht
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat] at ht
    linarith only [ht]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
