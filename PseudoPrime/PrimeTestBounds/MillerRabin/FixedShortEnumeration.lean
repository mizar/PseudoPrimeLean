/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMask
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMask
import Mathlib.Tactic.Linarith

/-! # Complete enumeration of the 16459 direct prime powers -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

variable {R : Type*} [AddCommMonoid R]

/-- Enumerate the direct prime bases from the small basis and the large
odd sieve. The weight f can take either sign when R is an ordered ring. -/
def directPrimeSum (f : ℕ → R) : R :=
  (∑ p ∈ directSmall, f p) + liveSum (fun i ↦ f (1001 + 2 * i)) 17 0 directMask

private theorem large_slot {p : ℕ} (hp : p.Prime) (hl : 1001 ≤ p) (hu : p < 179872) :
    ∃ i < 89436, 1001 + 2 * i = p := by
  have ho := hp.eq_two_or_odd.resolve_left (by linarith only [hl])
  have he := Nat.div_add_mod p 2
  rw [ho] at he
  have h : 500 ≤ p / 2 := by linarith only [hl, he]
  refine ⟨p / 2 - 500, ?_, ?_⟩
  · linarith only [hu, he, Nat.sub_add_cancel h]
  · linarith only [he, Nat.sub_add_cancel h]

/-- Every prime below 179872 occurs once in the two disjoint pieces.
Reindex the upper piece by its unique odd slot and use the mask theorem. -/
theorem direct_prime_sum (f : ℕ → R) :
    ∑ p ∈ Finset.range 179872 with p.Prime, f p = directPrimeSum f := by
  generalize hs : Finset.range 179872 = s
  have hr (n : ℕ) : n ∈ s ↔ n < 179872 := hs ▸ Finset.mem_range
  rw [directPrimeSum, ← Finset.sum_filter_add_sum_filter_not _ (fun p ↦ p < 1001)]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext p
    simp only [Finset.mem_filter, direct_small_iff, hr]
    exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨h.1.trans (by decide), h.2⟩, h.1⟩⟩
  · rw [live_sum_eq]
    simp only [Nat.zero_add]
    rw [← Finset.sum_filter]
    generalize ht : Finset.range (2 ^ 17) = t
    have ht' (i : ℕ) : i ∈ t ↔ i < 2 ^ 17 := ht ▸ Finset.mem_range
    symm
    refine Finset.sum_bij (fun i _ ↦ 1001 + 2 * i) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro i hi
      obtain ⟨hb, hp⟩ := (direct_mask_iff i).mp (Finset.mem_filter.mp hi).2
      exact
        Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨(hr _).mpr (by linarith only [hb]), hp⟩,
            not_lt.mpr (Nat.le_add_right _ _)⟩
    · intro i _ j _ he
      linarith only [he]
    · intro p hp
      obtain ⟨hp, hl⟩ := Finset.mem_filter.mp hp
      obtain ⟨hu, hprime⟩ := Finset.mem_filter.mp hp
      obtain ⟨i, hi, rfl⟩ := large_slot hprime (le_of_not_gt hl) ((hr p).mp hu)
      exact
        ⟨i,
          Finset.mem_filter.mpr
            ⟨(ht' _).mpr (hi.trans (by decide)), (direct_mask_iff i).mpr ⟨hi, hprime⟩⟩,
          rfl⟩

/-- Sum any weight over precisely the 16459 prime powers in the direct
prefix. In particular, a negative contribution cannot be skipped by a
one-sided subset argument. -/
def directSum (f : ℕ → R) : R :=
  directPrimeSum f + ∑ x ∈ directPowers, f (x.2 ^ x.1)

/-- The prime sieve and proper power list together reproduce the exact
filtered sum, independently of the arithmetic carried by the weight. -/
theorem direct_sum_eq (f : ℕ → R) :
    ∑ n ∈ Finset.range 179872 with IsPrimePow n, f n = directSum f := by
  rw [direct_power_sum, direct_prime_sum, directSum]

/-- There are 168 small primes, 16159 further prime bases and 132
proper powers. Apply the exact enumeration to the constant weight one. -/
theorem direct_prime_power_count : ((Finset.range 179872).filter IsPrimePow).card = 16459 := by
  rw [Finset.card_eq_sum_ones, direct_sum_eq, directSum, directPrimeSum, Finset.sum_const,
    Finset.sum_const, direct_small_count, direct_power_count, direct_mask_count]
  decide

end PseudoPrime.PrimeTestBounds.MillerRabin
