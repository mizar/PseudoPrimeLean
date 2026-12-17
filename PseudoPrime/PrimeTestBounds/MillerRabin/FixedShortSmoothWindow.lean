/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMultichoose
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortSmoothPrimes
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowTests

/-! # Certifying a dyadic interval of smooth product counts -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Integral upper limit for the selected large primes at dyadic height s.
The two caps ensure binary cost t and passage at the corrected cutoff. -/
def smoothLimit (s t : ℕ) : ℕ :=
  min (2 ^ t) (max 96 (16 * (69 * s) ^ 2 / 1000000))

private theorem smooth_limit_le {s n : ℕ} (t : ℕ) (hl : 24.5 ≤ Real.log n) (hs : 2 ^ s ≤ n) :
    (smoothLimit s t : ℝ) ≤ fixedShortCutoff (Real.log n) := by
  have he :=
    Real.log_le_log (pow_pos (by norm_num only : (0 : ℝ) < 2) s)
      (show (2 : ℝ) ^ s ≤ n by exact_mod_cast hs)
  rw [Real.log_pow] at he
  have hm : 0.69 * (s : ℝ) ≤ Real.log n := by
    linarith only [he,
      mul_le_mul_of_nonneg_left (show 0.69 ≤ Real.log 2 by linarith only [Real.log_two_gt_d9])
        (Nat.cast_nonneg (α := ℝ) s)]
  have hq := pow_le_pow_left₀ (mul_nonneg (by norm_num only) (Nat.cast_nonneg s)) hm 2
  rw [smoothLimit, Nat.cast_min, Nat.cast_max, Nat.cast_ofNat]
  refine (min_le_right _ _).trans (max_le (fixedShort_ge_96 hl) (Nat.cast_div_le.trans ?_))
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  refine
    le_trans ?_
      (le_trans
        (mul_le_mul_of_nonneg_left (le_max_left (0.16 : ℝ) (fixedShortCoeff (Real.log n)))
          (sq_nonneg _))
        (le_max_right _ _))
  linarith only [hq]

/-- An interval [2^s,2^u) supplies enough smooth products whenever it
lies below n, with the actual count taken through floor(M/2). -/
def SmoothWindow (s u : ℕ) : Prop :=
  ∀ n M : ℕ,
    24.5 ≤ Real.log n →
      M ≤ n →
      2 ^ s ≤ M →
      M < 2 ^ u →
      ∃ B : ℕ,
        (B : ℝ) ≤ fixedShortCutoff (Real.log n) ∧
          M < (2 * (Nat.smoothNumbersUpTo (M / 2) (B + 1)).card) ^ 2

/-- Concatenate adjacent half-open windows, assigning their shared
endpoint to the second window. -/
theorem SmoothWindow.join {s u v : ℕ} (h : SmoothWindow s u) (k : SmoothWindow u v) :
    SmoothWindow s v := by
  intro n M hl hm ha hb
  rcases lt_or_ge M (2 ^ u) with h' | h'
  · exact h n M hl hm ha h'
  · exact k n M hl hm h' hb

/-- Check the binary budget, the prime supply and the strict size test.
The parameters are the dyadic endpoints, prime cost, number of primes,
number of repeated choices, and budget for the first eight primes. -/
def smoothCheck (s u t N i h : ℕ) : Bool :=
  decide
    (h + t * i + 1 ≤ s ∧
      19 ≤ smoothLimit s t ∧
      N ≤ smoothPrimeCount (smoothLimit s t) ∧ 2 ^ u < (2 * smoothLower h N i) ^ 2)

/-- A successful integer check proves the count throughout its window.
Only primes up to the binary cap enter the multichoose recurrence. -/
theorem smooth_window {s u : ℕ} (t N i h : ℕ) (hc : smoothCheck s u t N i h = true) :
    SmoothWindow s u := by
  unfold smoothCheck at hc
  obtain ⟨ha, hb, hp, hv⟩ := of_decide_eq_true hc
  obtain ⟨S, hS, hs⟩ := smooth_primes (smoothLimit s t)
  have hw :=
    smooth_multichoose h t i N hb S (hp.trans hS.le) fun p hq ↦
      ⟨(hs p hq).1, (hs p hq).2.1, (hs p hq).2.2, (hs p hq).2.2.trans (min_le_left _ _)⟩
  rw [← smooth_lower_eq] at hw
  intro n M hl hm hM hu
  refine ⟨smoothLimit s t, smooth_limit_le t hl (hM.trans hm), ?_⟩
  have hz : 2 ^ (h + t * i) ≤ M / 2 := by
    rw [Nat.le_div_iff_mul_le (by decide), ← pow_succ]
    exact (Nat.pow_le_pow_right (by decide) ha).trans hM
  refine (hu.trans hv).trans_le (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 (hw.trans ?_)) 2)
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hx', hx''⟩ := Nat.mem_smoothNumbersUpTo.mp hx
  exact Nat.mem_smoothNumbersUpTo.mpr ⟨hx'.trans hz, hx''⟩

set_option exponentiation.threshold 936 in
-- The last binary cutoff in the height comparison is the exact integer 2^936.
/-- Height 645.606 is below the binary endpoint 936. A window ending
there or later therefore gives the full smooth supply for low inputs. -/
theorem SmoothWindow.supply {n u : ℕ} (h : SmoothWindow 13 u) (hu : 936 ≤ u)
    (hl : 24.5 ≤ Real.log n) (hh : Real.log n ≤ 645.606) :
    SmoothSupply n (fixedShortCutoff (Real.log n)) := by
  have hn : n < 2 ^ 936 := by
    by_contra he
    have hcast := (Nat.cast_le (α := ℝ)).mpr (le_of_not_gt he)
    rw [Nat.cast_pow, Nat.cast_ofNat] at hcast
    have ht := Real.log_le_log (pow_pos (by norm_num only : (0 : ℝ) < 2) 936) hcast
    rw [Real.log_pow, Nat.cast_ofNat] at ht
    linarith only [ht, hh, Real.log_two_gt_d9]
  intro M hM hm
  exact h n M hl hm hM (hm.trans_lt (hn.trans_le (Nat.pow_le_pow_right (by decide) hu)))

end PseudoPrime.PrimeTestBounds.MillerRabin
