/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.NumberTheory.TwoAdic
public import PseudoPrime.PrimeTest.MillerRabin.Decomposition
public import PseudoPrime.PrimeTest.MillerRabin.Prime
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.IntervalCases

/-!
# Finite Strong Miller–Rabin classification below `3000`

The certificate checks explicit decompositions, one binary modular power and successive squares.
Its blocks classify every odd input below `3000` as rejected by base `2`, prime, or
the exceptional value `2047`.
-/

@[expose] public section

namespace PseudoPrime.PrimeTest

/-- Split off at most `fuel` factors of two, returning their count and the remaining factor. -/
private def splitTwo (fuel m : ℕ) : ℕ × ℕ :=
  match fuel with
  | 0 => (0, m)
  | fuel + 1 =>
    if m % 2 = 0 then
        let (s, d) := splitTwo fuel (m / 2)
        (s + 1, d)
    else (0, m)

/-- Check the first s residues of a squaring chain. The first comparison
uses x itself. Every later comparison reuses the preceding modular square. -/
private def rejectSquares {n : ℕ} : ℕ → ZMod n → Bool
  | 0, _ => true
  | s + 1, x => decide (x ≠ -1) && rejectSquares s (x * x)

/-- Successful checking excludes minus one at every exponent below s.
Induct on the remaining length and absorb each doubling into the new base. -/
private theorem reject_squares_sound {n s : ℕ} {x : ZMod n} (h : rejectSquares s x = true) {j : ℕ}
    (hj : j < s) : x ^ (2 ^ j : ℕ) ≠ -1 := by
  induction s generalizing x j with
  | zero => exact (Nat.not_lt_zero _ hj).elim
  | succ s ih =>
    rw [rejectSquares, Bool.and_eq_true] at h
    cases j with
    | zero =>
      rw [pow_zero, pow_one]
      exact of_decide_eq_true h.1
    | succ j =>
      rw [pow_succ' (2 : ℕ), pow_mul, sq x]
      exact ih h.2 (Nat.lt_of_succ_lt_succ hj)

/-- Check the decomposition of n - 1 and the base-two rejection.
Compute the odd power once, then compare successive squares to minus one. -/
private def baseTwoRejectCheckData (n s d : ℕ) : Bool :=
  let x := zmodPow n 2 d
  decide (n - 1 = 2 ^ s * d ∧ Odd d ∧ x ≠ 1) && rejectSquares s x

/-- Run the finite certificate checker using a bounded, executable split of `n - 1`. -/
private def baseTwoRejectCheck (n : ℕ) : Bool :=
  let (s, d) := splitTwo 11 (n - 1)
  baseTwoRejectCheckData n s d

/-- A successful certificate is a proof that the existing base-`2` test rejects `n`. -/
private theorem baseTwoRejectCheckData_sound {n s d : ℕ} (hn : 1 < n)
    (hcheck : baseTwoRejectCheckData n s d = true) : strongMillerRabinWithBase n 2 = false := by
  rw [baseTwoRejectCheckData, Bool.and_eq_true] at hcheck
  rcases hcheck with ⟨hbase, hsteps⟩
  have hbase := of_decide_eq_true hbase
  obtain ⟨hdecomp, hdOdd, hodd⟩ := hbase
  have hdvd : ¬2 ∣ d := by
    intro hdiv
    exact (Nat.not_even_iff_odd.mpr hdOdd) (even_iff_two_dvd.mpr hdiv)
  have hmax := Nat.maxPowDvdDiv_of_pow_mul_eq (Nat.sub_ne_zero_of_lt hn) hdecomp.symm hdvd
  have hs : padicValNat 2 (n - 1) = s := by
    calc
      padicValNat 2 (n - 1) = (Nat.maxPowDvdDiv 2 (n - 1)).1 := rfl
      _ = s := congrArg Prod.fst hmax
  have hd : Nat.divMaxPow (n - 1) 2 = d := by
    calc
      Nat.divMaxPow (n - 1) 2 = (Nat.maxPowDvdDiv 2 (n - 1)).2 :=
        (Nat.snd_maxPowDvdDiv 2 (n - 1)).symm
      _ = d := congrArg Prod.snd hmax
  apply (strongMillerRabinWithBase_eq_false_iff_not_pass).2
  intro hpass
  have hpass' : (2 : ZMod n) ^ d = 1 ∨ ∃ j : ℕ, j < s ∧ (2 : ZMod n) ^ (2 ^ j * d) = -1 := by
    simpa only [StrongMillerRabinPass, hs, hd, Nat.cast_ofNat] using hpass
  have hnot : ¬((2 : ZMod n) ^ d = 1 ∨ ∃ j : ℕ, j < s ∧ (2 : ZMod n) ^ (2 ^ j * d) = -1) := by
    intro h
    rcases h with hone | ⟨j, hj, hminus⟩
    · have hodd' : (2 : ZMod n) ^ d ≠ 1 := by simpa only [zmodPow_eq_pow, Nat.cast_ofNat] using hodd
      exact hodd' hone
    · have hstep := reject_squares_sound hsteps hj
      rw [zmodPow_eq_pow, Nat.cast_ofNat, ← pow_mul, Nat.mul_comm d] at hstep
      exact hstep hminus
  exact hnot hpass'

/-- The bounded checker inherits soundness from its verified decomposition and power checks. -/
private theorem baseTwoRejectCheck_sound {n : ℕ} (hn : 1 < n)
    (hcheck : baseTwoRejectCheck n = true) : strongMillerRabinWithBase n 2 = false := by
  simp only [baseTwoRejectCheck] at hcheck
  exact baseTwoRejectCheckData_sound hn hcheck

/-- The sole base-`2` composite exception below `3000` fails the base-`3` test. -/
private theorem baseThreeRejects_2047 : strongMillerRabinWithBase 2047 3 = false := by
  apply (strongMillerRabinWithBase_eq_false_iff_not_pass).2
  have hs : padicValNat 2 (2047 - 1) = 1 :=
    NumberTheory.TwoAdic.val_pow_mul_odd 1 (d := 1023) ⟨511, rfl⟩
  have hd : Nat.divMaxPow (2047 - 1) 2 = 1023 := by
    have hmul := (Nat.mul_comm _ _).trans (Nat.divMaxPow_mul_pow_padicValNat 2 (2047 - 1))
    rw [hs] at hmul
    norm_num only at hmul ⊢
    exact Nat.mul_left_cancel (n := 2) (by norm_num only) (by norm_num only [hmul])
  rw [not_strongMillerRabinPass_iff, hs, hd]
  have hpow_exact : ((3 : ℕ) : ZMod 2047) ^ 1023 = 1565 := by
    rw [← zmodPow_eq_pow 2047 3 1023]
    decide
  have hpow : ((3 : ℕ) : ZMod 2047) ^ 1023 ≠ 1 ∧ ((3 : ℕ) : ZMod 2047) ^ 1023 ≠ -1 := by
    rw [hpow_exact]
    decide
  constructor
  · exact hpow.1
  · intro j hj
    have hj0 : j = 0 := Nat.lt_one_iff.mp hj
    subst j
    exact hpow.2

/-- For this finite check test primality before the base-two powers.
Reordering the alternatives avoids modular powers for every prime and
preserves the classification consumed by both rejection proofs. -/
private theorem classify_prime_first (n : ℕ) :
    (baseTwoRejectCheck n = true ∨ Nat.Prime n ∨ n = 2047) ↔
      (Nat.Prime n ∨ baseTwoRejectCheck n = true ∨ n = 2047) := by
  exact or_left_comm

/-- A classification through index a and a block of length b beginning
there cover the first a + b indices. Reindex the second block by subtraction
to include the possibly shorter final block without padding. -/
private theorem join_small {a b : ℕ}
    (tail :
      ∀ i : Fin b,
        let n := 2 * (a + i.val) + 1
        n = 1 ∨ baseTwoRejectCheck n = true ∨ Nat.Prime n ∨ n = 2047)
    (head :
      ∀ i : Fin a,
        let n := 2 * i.val + 1
        n = 1 ∨ baseTwoRejectCheck n = true ∨ Nat.Prime n ∨ n = 2047) :
    ∀ i : Fin (a + b),
      let n := 2 * i.val + 1
      n = 1 ∨ baseTwoRejectCheck n = true ∨ Nat.Prime n ∨ n = 2047 := by
  intro k
  rcases Nat.lt_or_ge k.val a with h | h
  · exact head ⟨k.val, h⟩
  · have hi : k.val - a < b := Nat.sub_lt_left_of_lt_add h k.isLt
    have ht := tail ⟨k.val - a, hi⟩
    simpa only [Nat.add_sub_of_le h] using ht

-- BEGIN GENERATED baseTwoClassifyBelow3000
/-- Classify the 128 odd inputs starting at 1. The kernel checks
base two, a least-factor test, and the two exceptional values.
Join the blocks by their endpoints to get the full classification. -/
private theorem baseTwoClassifyBelow3000_block_0 :
    ∀ i : Fin 128,
      let n := 2 * (128 * 0 + i.val) + 1
      n = 1 ∨ baseTwoRejectCheck n = true ∨ Nat.Prime n ∨ n = 2047 := by
  simp only [classify_prime_first]
  simp only [Nat.prime_def_minFac]
  decide +kernel

/-- Classify the 128 odd inputs starting at 257. The kernel checks
base two, a least-factor test, and the two exceptional values.
Join the blocks by their endpoints to get the full classification. -/
private theorem baseTwoClassifyBelow3000_block_1 :
    ∀ i : Fin 128,
      let n := 2 * (128 * 1 + i.val) + 1
      n = 1 ∨ baseTwoRejectCheck n = true ∨ Nat.Prime n ∨ n = 2047 := by
  simp only [classify_prime_first]
  simp only [Nat.prime_def_minFac]
  decide +kernel

/-- Classify the 128 odd inputs starting at 513. The kernel checks
base two, a least-factor test, and the two exceptional values.
Join the blocks by their endpoints to get the full classification. -/
private theorem baseTwoClassifyBelow3000_block_2 :
    ∀ i : Fin 128,
      let n := 2 * (128 * 2 + i.val) + 1
      n = 1 ∨ baseTwoRejectCheck n = true ∨ Nat.Prime n ∨ n = 2047 := by
  simp only [classify_prime_first]
  simp only [Nat.prime_def_minFac]
  decide +kernel

/-- Classify the 128 odd inputs starting at 769. The kernel checks
base two, a least-factor test, and the two exceptional values.
Join the blocks by their endpoints to get the full classification. -/
private theorem baseTwoClassifyBelow3000_block_3 :
    ∀ i : Fin 128,
      let n := 2 * (128 * 3 + i.val) + 1
      n = 1 ∨ baseTwoRejectCheck n = true ∨ Nat.Prime n ∨ n = 2047 := by
  simp only [classify_prime_first]
  simp only [Nat.prime_def_minFac]
  decide +kernel

/-- Classify the 128 odd inputs starting at 1025. The kernel checks
base two, a least-factor test, and the two exceptional values.
Join the blocks by their endpoints to get the full classification. -/
private theorem baseTwoClassifyBelow3000_block_4 :
    ∀ i : Fin 128,
      let n := 2 * (128 * 4 + i.val) + 1
      n = 1 ∨ baseTwoRejectCheck n = true ∨ Nat.Prime n ∨ n = 2047 := by
  simp only [classify_prime_first]
  simp only [Nat.prime_def_minFac]
  decide +kernel

/-- Classify the 128 odd inputs starting at 1281. The kernel checks
base two, a least-factor test, and the two exceptional values.
Join the blocks by their endpoints to get the full classification. -/
private theorem baseTwoClassifyBelow3000_block_5 :
    ∀ i : Fin 128,
      let n := 2 * (128 * 5 + i.val) + 1
      n = 1 ∨ baseTwoRejectCheck n = true ∨ Nat.Prime n ∨ n = 2047 := by
  simp only [classify_prime_first]
  simp only [Nat.prime_def_minFac]
  decide +kernel

/-- Classify the 128 odd inputs starting at 1537. The kernel checks
base two, a least-factor test, and the two exceptional values.
Join the blocks by their endpoints to get the full classification. -/
private theorem baseTwoClassifyBelow3000_block_6 :
    ∀ i : Fin 128,
      let n := 2 * (128 * 6 + i.val) + 1
      n = 1 ∨ baseTwoRejectCheck n = true ∨ Nat.Prime n ∨ n = 2047 := by
  simp only [classify_prime_first]
  simp only [Nat.prime_def_minFac]
  decide +kernel

/-- Classify the 128 odd inputs starting at 1793. The kernel checks
base two, a least-factor test, and the two exceptional values.
Join the blocks by their endpoints to get the full classification. -/
private theorem baseTwoClassifyBelow3000_block_7 :
    ∀ i : Fin 128,
      let n := 2 * (128 * 7 + i.val) + 1
      n = 1 ∨ baseTwoRejectCheck n = true ∨ Nat.Prime n ∨ n = 2047 := by
  simp only [classify_prime_first]
  simp only [Nat.prime_def_minFac]
  decide +kernel

/-- Classify the 128 odd inputs starting at 2049. The kernel checks
base two, a least-factor test, and the two exceptional values.
Join the blocks by their endpoints to get the full classification. -/
private theorem baseTwoClassifyBelow3000_block_8 :
    ∀ i : Fin 128,
      let n := 2 * (128 * 8 + i.val) + 1
      n = 1 ∨ baseTwoRejectCheck n = true ∨ Nat.Prime n ∨ n = 2047 := by
  simp only [classify_prime_first]
  simp only [Nat.prime_def_minFac]
  decide +kernel

/-- Classify the 128 odd inputs starting at 2305. The kernel checks
base two, a least-factor test, and the two exceptional values.
Join the blocks by their endpoints to get the full classification. -/
private theorem baseTwoClassifyBelow3000_block_9 :
    ∀ i : Fin 128,
      let n := 2 * (128 * 9 + i.val) + 1
      n = 1 ∨ baseTwoRejectCheck n = true ∨ Nat.Prime n ∨ n = 2047 := by
  simp only [classify_prime_first]
  simp only [Nat.prime_def_minFac]
  decide +kernel

/-- Classify the 128 odd inputs starting at 2561. The kernel checks
base two, a least-factor test, and the two exceptional values.
Join the blocks by their endpoints to get the full classification. -/
private theorem baseTwoClassifyBelow3000_block_10 :
    ∀ i : Fin 128,
      let n := 2 * (128 * 10 + i.val) + 1
      n = 1 ∨ baseTwoRejectCheck n = true ∨ Nat.Prime n ∨ n = 2047 := by
  simp only [classify_prime_first]
  simp only [Nat.prime_def_minFac]
  decide +kernel

/-- Classify the 92 odd inputs starting at 2817. The kernel checks
base two, a least-factor test, and the two exceptional values.
Join the blocks by their endpoints to get the full classification. -/
private theorem baseTwoClassifyBelow3000_block_11 :
    ∀ i : Fin 92,
      let n := 2 * (128 * 11 + i.val) + 1
      n = 1 ∨ baseTwoRejectCheck n = true ∨ Nat.Prime n ∨ n = 2047 := by
  simp only [classify_prime_first]
  simp only [Nat.prime_def_minFac]
  decide +kernel

/-- Join the generated blocks to classify all 1500 odd numbers below 3000. -/
private theorem baseTwoClassifyBelow3000 :
    ∀ k : Fin 1500,
      let n := 2 * k.val + 1
      n = 1 ∨ baseTwoRejectCheck n = true ∨ Nat.Prime n ∨ n = 2047 := by
  refine join_small baseTwoClassifyBelow3000_block_11 ?_
  refine join_small baseTwoClassifyBelow3000_block_10 ?_
  refine join_small baseTwoClassifyBelow3000_block_9 ?_
  refine join_small baseTwoClassifyBelow3000_block_8 ?_
  refine join_small baseTwoClassifyBelow3000_block_7 ?_
  refine join_small baseTwoClassifyBelow3000_block_6 ?_
  refine join_small baseTwoClassifyBelow3000_block_5 ?_
  refine join_small baseTwoClassifyBelow3000_block_4 ?_
  refine join_small baseTwoClassifyBelow3000_block_3 ?_
  refine join_small baseTwoClassifyBelow3000_block_2 ?_
  refine join_small baseTwoClassifyBelow3000_block_1 ?_
  simpa only [Nat.mul_zero, Nat.zero_add] using baseTwoClassifyBelow3000_block_0

-- END GENERATED baseTwoClassifyBelow3000

/--
For every odd composite `n` with `1 < n < 3000`, one of bases `2` and `3` is rejected by the
existing Strong Miller–Rabin test. The generated finite classification proves the only exception
to base `2` is `2047`, whose base-`3` failure is checked separately above.
-/
theorem base_two_or_three_rejects_of_lt_3000 {n : ℕ} (hn : 1 < n) (hnOdd : Odd n)
    (hnNotPrime : ¬Nat.Prime n) (hlt : n < 3000) :
    strongMillerRabinWithBase n 2 = false ∨ strongMillerRabinWithBase n 3 = false := by
  obtain ⟨k, rfl⟩ := hnOdd
  have hk : k < 1500 := by
    have h2k : 2 * k < 3000 := Nat.lt_trans (Nat.lt_add_of_pos_right (by decide : 0 < 1)) hlt
    have hmul : 2 * k < 2 * 1500 := by
      rw [show (2 * 1500 : ℕ) = 3000 by decide]
      exact h2k
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hclass := baseTwoClassifyBelow3000 ⟨k, hk⟩
  change
    2 * k + 1 = 1 ∨
      baseTwoRejectCheck (2 * k + 1) = true ∨ Nat.Prime (2 * k + 1) ∨ 2 * k + 1 = 2047 at hclass
  rcases hclass with hone | hreject | hprime | hexception
  · have hone' : 1 < 1 := by simpa only [hone] using hn
    exact False.elim (Nat.lt_irrefl 1 hone')
  · exact Or.inl (baseTwoRejectCheck_sound hn hreject)
  · exact False.elim (hnNotPrime hprime)
  · exact
      Or.inr
        (by
          rw [hexception]
          exact baseThreeRejects_2047)

/-- Every odd composite n with 1 < n < 3000 other than 2047 is rejected by base two.
Reuse the existing finite classification and eliminate its prime and exceptional branches.
This exposes the sharper small-range witness needed for pointwise fitting curves. -/
theorem base_two_rejects_of_lt_3000_of_ne_2047 {n : ℕ} (hn : 1 < n) (hnOdd : Odd n)
    (hnNotPrime : ¬Nat.Prime n) (hlt : n < 3000) (hne : n ≠ 2047) :
    strongMillerRabinWithBase n 2 = false := by
  obtain ⟨k, rfl⟩ := hnOdd
  have hk : k < 1500 := by linarith only [hlt]
  have hclass := baseTwoClassifyBelow3000 ⟨k, hk⟩
  change
    2 * k + 1 = 1 ∨
      baseTwoRejectCheck (2 * k + 1) = true ∨ Nat.Prime (2 * k + 1) ∨ 2 * k + 1 = 2047 at hclass
  rcases hclass with hone | hreject | hprime | hexception
  · exact ((Nat.ne_of_gt hn) hone).elim
  · exact baseTwoRejectCheck_sound hn hreject
  · exact (hnNotPrime hprime).elim
  · exact (hne hexception).elim

/--
For odd `n` with `1 < n < 2047`, the base-`2` Strong Miller–Rabin test accepts exactly
the primes. The finite classification below `3000` supplies composite rejection, and the prime
case follows from the general theorem for prime inputs.
-/
theorem base_two_decides_prime_of_lt_2047 {n : ℕ} (hn : 1 < n) (hnOdd : Odd n) (hlt : n < 2047) :
    strongMillerRabinWithBase n 2 = true ↔ Nat.Prime n := by
  constructor
  · intro hpass
    by_contra hnot
    have hrejected :=
      base_two_rejects_of_lt_3000_of_ne_2047 hn hnOdd hnot (Nat.lt_trans hlt (by norm_num only))
        (Nat.ne_of_lt hlt)
    rw [hrejected] at hpass
    contradiction
  · intro hp
    apply strongMillerRabinBase2_of_prime_of_ne_two hp
    exact fun h ↦ (by decide : ¬Odd (2 : ℕ)) (h ▸ hnOdd)

end PseudoPrime.PrimeTest
