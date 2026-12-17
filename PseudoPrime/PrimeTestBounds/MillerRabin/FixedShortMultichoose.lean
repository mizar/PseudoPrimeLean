/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortSmoothCount

/-! # Repeated choices of primes beyond nineteen -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- With at least N primes from 20 to B, each at most 2^t, adjoining
i factors with repetition multiplies the small-product count by at
least multichoose N i. Split products at the largest available prime.
Removing that prime is necessary only for the branch not using it. -/
theorem smooth_multichoose (h t i N : ℕ) {B : ℕ} (hl : 19 ≤ B)
    (s : Finset ℕ) (hc : N ≤ s.card)
    (hs : ∀ p ∈ s, p.Prime ∧ 20 ≤ p ∧ p ≤ B ∧ p ≤ 2 ^ t) :
    eightSmooth h * N.multichoose i ≤ smoothCount (B + 1) (h + t * i) := by
  induction i generalizing N B s with
  | zero =>
    rw [Nat.multichoose_zero_right, mul_one, mul_zero, add_zero]
    exact (eight_smooth_le h).trans (smooth_count_mono (Nat.succ_le_succ hl) le_rfl)
  | succ i ih =>
    induction N generalizing B s with
    | zero => rw [Nat.multichoose_zero_succ, mul_zero]; exact Nat.zero_le _
    | succ N im =>
      have hn := Finset.card_pos.mp (lt_of_lt_of_le (Nat.succ_pos N) hc)
      let p := s.max' hn
      have hp : p ∈ s := s.max'_mem hn
      obtain ⟨hpr, hlo, hhi, hpow⟩ := hs p hp
      have hc' : N ≤ (s.erase p).card := by
        rw [Finset.card_erase_of_mem hp]
        exact Nat.le_sub_one_of_lt hc
      have hsub (q : ℕ) (hq : q ∈ s) : q.Prime ∧ 20 ≤ q ∧ q ≤ p ∧ q ≤ 2 ^ t :=
        ⟨(hs q hq).1, (hs q hq).2.1, s.le_max' q hq, (hs q hq).2.2.2⟩
      have hsmall (q : ℕ) (hq : q ∈ s.erase p) :
          q.Prime ∧ 20 ≤ q ∧ q ≤ p - 1 ∧ q ≤ 2 ^ t := by
        obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hq
        obtain ⟨hq', h1, h2, h3⟩ := hsub q hm
        exact ⟨hq', h1, Nat.le_sub_one_of_lt (lt_of_le_of_ne h2 hne), h3⟩
      have ha := im (B := p - 1) (Nat.le_sub_one_of_lt hlo) (s.erase p) hc' hsmall
      rw [Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 20) hlo)] at ha
      have hb := ih (N + 1) (B := p) (le_trans (by decide : 19 ≤ 20) hlo) s hc hsub
      have he : t + (h + t * i) ≤ h + t * (i + 1) := by
        rw [Nat.mul_succ, Nat.add_comm t, Nat.add_assoc]
      rw [Nat.multichoose_succ_succ, mul_add]
      exact (Nat.add_le_add ha hb).trans ((smooth_count_step hpr hpow he).trans
        (smooth_count_mono (Nat.succ_le_succ hhi) le_rfl))

/-- Lower bound in the finite certificate. The falling factorial avoids
expanding the Pascal recurrence on thousands of primes. -/
def smoothLower (h N i : ℕ) : ℕ :=
  eightSmooth h * ((N + i - 1).descFactorial i / i.factorial)

/-- The executable lower bound is exactly the small count times the
number of multisets. Convert the falling factorial to a binomial. -/
theorem smooth_lower_eq (h N i : ℕ) :
    smoothLower h N i = eightSmooth h * N.multichoose i := by
  rw [smoothLower, Nat.multichoose_eq, Nat.choose_eq_descFactorial_div_factorial]

end PseudoPrime.PrimeTestBounds.MillerRabin
