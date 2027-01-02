/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.PrimeSeed373Data
public import PseudoPrime.PrimeTestBounds.MillerRabin.WeightedPrimeCount
public import PseudoPrime.PrimeTestBounds.MillerRabin.PrimeSeed89Data
public import PseudoPrime.PrimeTestBounds.MillerRabin.PrimeSeed89Count358
import PseudoPrime.PrimeTestBounds.MillerRabin.PrimeSeed113Data
import PseudoPrime.PrimeTestBounds.MillerRabin.PrimeSeed113Rows
import PseudoPrime.PrimeTestBounds.MillerRabin.PrimeSeed113Row6
import PseudoPrime.PrimeTestBounds.MillerRabin.PrimeSeed163Rows
import PseudoPrime.PrimeTestBounds.MillerRabin.PrimeSeed199Data
import PseudoPrime.PrimeTestBounds.MillerRabin.PrimeSeed199Rows
import PseudoPrime.PrimeTestBounds.MillerRabin.PrimeSeed199Row16
import PseudoPrime.PrimeTestBounds.MillerRabin.WeightedPrimeCountExtend
import PseudoPrime.PrimeTestBounds.MillerRabin.PrimeSeed241Rows
import PseudoPrime.PrimeTestBounds.MillerRabin.PrimeSeed281Data
import PseudoPrime.PrimeTestBounds.MillerRabin.PrimeSeed281Rows
import PseudoPrime.PrimeTestBounds.MillerRabin.PrimeSeed281Row14
import PseudoPrime.PrimeTestBounds.MillerRabin.PrimeSeed331Rows
import PseudoPrime.PrimeTestBounds.MillerRabin.PrimeSeed331Row7
import PseudoPrime.PrimeTestBounds.MillerRabin.PrimeSeed373Row14
import PseudoPrime.PrimeTestBounds.MillerRabin.PrimeSeed373Rows
import PseudoPrime.PrimeTestBounds.MillerRabin.WeightedPrimeRowScan
import PseudoPrime.PrimeTestBounds.MillerRabin.WeightedPrimeRowLower

/-! # Numerical lower bounds for the weighted supply through 373 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Extending a row past budget n repeats its last value up to m.
A single equality of lists covers both the original and the added positions. -/
private theorem prime_row_extend (m n : ℕ) (old new : Array ℕ) (hs : old.toList.length = n + 1)
    (hr : new.toList = old.toList ++ List.replicate (m - n) (old.getD n 0)) :
    ∀ i ≤ m, new.getD i 0 = old.getD (min i n) 0 := by
  intro i hi
  rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, hr, List.getElem?_append, hs]
  by_cases h : i ≤ n
  · rw [ite_eq_left (Nat.lt_succ_of_le h), Nat.min_eq_left h, Array.getElem?_toList,
      Array.getD_eq_getD_getElem?]
  · have hn := Nat.lt_of_not_ge h
    have ht : i - (n + 1) < m - n := by
      apply (Nat.sub_lt_iff_lt_add hn).mpr
      rw [Nat.add_succ, Nat.sub_add_cancel (hn.le.trans hi)]
      exact Nat.lt_succ_of_le hi
    rw [ite_eq_right (Nat.not_lt.mpr hn), Nat.min_eq_right hn.le, List.getElem?_replicate,
      ite_eq_left ht, Option.getD_some]

/-- A truncated row has the old value at every retained index.
The equality of prefixes supplies all the corresponding array reads. -/
private theorem prime_row_take (n : ℕ) (old new : Array ℕ)
    (hr : new.toList = old.toList.take (n + 1)) : ∀ i ≤ n, new.getD i 0 = old.getD i 0 := by
  intro i hi
  rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, hr,
    List.getElem?_take_of_lt (Nat.lt_succ_of_le hi), Array.getElem?_toList,
    Array.getD_eq_getD_getElem?]

/-- The kernel verifies update row 1 through budget 358. -/
private theorem primeSeed113Check1 :
    weightedPrimeRowCheck 46 358 primeSeed89Row358 primeSeed113Row1 = true := by
  apply weightedPrimeRowScan_indexed
  decide +kernel

/-- The kernel verifies update row 2 through budget 358. -/
private theorem primeSeed113Check2 :
    weightedPrimeRowCheck 47 358 primeSeed113Row1 primeSeed113Row2 = true := by
  apply weightedPrimeRowScan_indexed
  decide +kernel

/-- The kernel verifies update row 3 through budget 358. -/
private theorem primeSeed113Check3 :
    weightedPrimeRowCheck 47 358 primeSeed113Row2 primeSeed113Row3 = true := by
  apply weightedPrimeRowScan_indexed
  decide +kernel

/-- The kernel verifies update row 4 through budget 358. -/
private theorem primeSeed113Check4 :
    weightedPrimeRowCheck 47 358 primeSeed113Row3 primeSeed113Row4 = true := by
  apply weightedPrimeRowScan_indexed
  decide +kernel

/-- The kernel verifies update row 5 through budget 358. -/
private theorem primeSeed113Check5 :
    weightedPrimeRowCheck 47 358 primeSeed113Row4 primeSeed113Row5 = true := by
  apply weightedPrimeRowScan_indexed
  decide +kernel

/-- The kernel verifies update row 6 through budget 358. -/
private theorem primeSeed113Check6 :
    weightedPrimeRowCheck 48 358 primeSeed113Row5 primeSeed113Row6 = true := by
  apply weightedPrimeRowScan_indexed
  decide +kernel

/-- Six checked updates extend the earlier table to the supply through 113.
Each row uses the previous row's count correctness through budget 358. -/
private theorem primeSeed113_count_correct :
    ∀ h ≤ 358, primeSeed113Row6.getD h 0 = weightedPrimeCount id primeSeed113Weights h := by
  have h0 := primeSeed89_count_eq
  have h1 :=
    weightedPrimeRow_correct 46 358 primeSeed89Weights primeSeed89Row358 primeSeed113Row1
      primeSeed113Check1 h0
  have h2 :=
    weightedPrimeRow_correct 47 358 (46 :: primeSeed89Weights) primeSeed113Row1 primeSeed113Row2
      primeSeed113Check2 h1
  have h3 :=
    weightedPrimeRow_correct 47 358 (47 :: 46 :: primeSeed89Weights) primeSeed113Row2
      primeSeed113Row3 primeSeed113Check3 h2
  have h4 :=
    weightedPrimeRow_correct 47 358 (47 :: 47 :: 46 :: primeSeed89Weights) primeSeed113Row3
      primeSeed113Row4 primeSeed113Check4 h3
  have h5 :=
    weightedPrimeRow_correct 47 358 (47 :: 47 :: 47 :: 46 :: primeSeed89Weights) primeSeed113Row4
      primeSeed113Row5 primeSeed113Check5 h4
  have h6 :=
    weightedPrimeRow_correct 48 358 (47 :: 47 :: 47 :: 47 :: 46 :: primeSeed89Weights)
      primeSeed113Row5 primeSeed113Row6 primeSeed113Check6 h5
  exact h6

/-- The initial row repeats the last exact count above budget 358. -/
private theorem primeSeed163_base_eq :
    ∀ h ≤ 450, primeSeed163Row0.getD h 0 = primeSeed113Row6.getD (min h 358) 0 := by
  exact prime_row_extend _ _ _ _ (by decide +kernel) (by decide +kernel)

/-- Count monotonicity makes the extended initial row a lower bound. -/
private theorem primeSeed163_base_lower :
    ∀ h ≤ 450, primeSeed163Row0.getD h 0 ≤ weightedPrimeCount id primeSeed113Weights h := by
  intro h hh
  have hv := primeSeed113_count_correct (min h 358) (Nat.min_le_right h 358)
  have hm := weightedPrimeCount_mono id primeSeed113Weights (Nat.min_le_left h 358)
  rw [← hv] at hm
  exact (primeSeed163_base_eq h hh).le.trans hm

/-- The kernel verifies update row 1 through budget 450. -/
private theorem primeSeed163Check1 :
    weightedPrimeRowCheck 49 450 primeSeed163Row0 primeSeed163Row1 = true := by
  apply weightedPrimeRowScan_indexed
  decide +kernel

/-- The kernel verifies update row 2 through budget 450. -/
private theorem primeSeed163Check2 :
    weightedPrimeRowCheck 49 450 primeSeed163Row1 primeSeed163Row2 = true := by
  apply weightedPrimeRowScan_indexed
  decide +kernel

/-- The kernel verifies update row 3 through budget 450. -/
private theorem primeSeed163Check3 :
    weightedPrimeRowCheck 50 450 primeSeed163Row2 primeSeed163Row3 = true := by
  apply weightedPrimeRowScan_indexed
  decide +kernel

/-- The kernel verifies update row 4 through budget 450. -/
private theorem primeSeed163Check4 :
    weightedPrimeRowCheck 50 450 primeSeed163Row3 primeSeed163Row4 = true := by
  apply weightedPrimeRowScan_indexed
  decide +kernel

/-- The kernel verifies update row 5 through budget 450. -/
private theorem primeSeed163Check5 :
    weightedPrimeRowCheck 51 450 primeSeed163Row4 primeSeed163Row5 = true := by
  apply weightedPrimeRowScan_indexed
  decide +kernel

/-- The kernel verifies update row 6 through budget 450. -/
private theorem primeSeed163Check6 :
    weightedPrimeRowCheck 51 450 primeSeed163Row5 primeSeed163Row6 = true := by
  apply weightedPrimeRowScan_indexed
  decide +kernel

/-- The kernel verifies update row 7 through budget 450. -/
private theorem primeSeed163Check7 :
    weightedPrimeRowCheck 51 450 primeSeed163Row6 primeSeed163Row7 = true := by
  apply weightedPrimeRowScan_indexed
  decide +kernel

/-- The kernel verifies update row 8 through budget 450. -/
private theorem primeSeed163Check8 :
    weightedPrimeRowCheck 51 450 primeSeed163Row7 primeSeed163Row8 = true := by
  apply weightedPrimeRowScan_indexed
  decide +kernel

/-- Eight checked updates give a weighted-count lower bound through 450.
The proof propagates the existing lower bound through every new prime label. -/
private theorem primeSeed163_lower :
    ∀ h ≤ 450,
      primeSeed163Row8.getD h 0 ≤
        weightedPrimeCount id ([51, 51, 51, 51, 50, 50, 49, 49] ++ primeSeed113Weights) h := by
  have h0 := primeSeed163_base_lower
  have h1 :=
    weightedPrimeRow_lower 49 450 (primeSeed113Weights) primeSeed163Row0 primeSeed163Row1
      primeSeed163Check1 h0
  have h2 :=
    weightedPrimeRow_lower 49 450 (49 :: primeSeed113Weights) primeSeed163Row1 primeSeed163Row2
      primeSeed163Check2 h1
  have h3 :=
    weightedPrimeRow_lower 50 450 (49 :: 49 :: primeSeed113Weights) primeSeed163Row2
      primeSeed163Row3 primeSeed163Check3 h2
  have h4 :=
    weightedPrimeRow_lower 50 450 (50 :: 49 :: 49 :: primeSeed113Weights) primeSeed163Row3
      primeSeed163Row4 primeSeed163Check4 h3
  have h5 :=
    weightedPrimeRow_lower 51 450 (50 :: 50 :: 49 :: 49 :: primeSeed113Weights) primeSeed163Row4
      primeSeed163Row5 primeSeed163Check5 h4
  have h6 :=
    weightedPrimeRow_lower 51 450 (51 :: 50 :: 50 :: 49 :: 49 :: primeSeed113Weights)
      primeSeed163Row5 primeSeed163Row6 primeSeed163Check6 h5
  have h7 :=
    weightedPrimeRow_lower 51 450 (51 :: 51 :: 50 :: 50 :: 49 :: 49 :: primeSeed113Weights)
      primeSeed163Row6 primeSeed163Row7 primeSeed163Check7 h6
  have h8 :=
    weightedPrimeRow_lower 51 450 (51 :: 51 :: 51 :: 50 :: 50 :: 49 :: 49 :: primeSeed113Weights)
      primeSeed163Row7 primeSeed163Row8 primeSeed163Check8 h7
  exact h8

/-- The kernel verifies update row 9 through budget 450. -/
private theorem primeSeed199Check9 :
    weightedPrimeRowCheck 52 450 primeSeed163Row8 primeSeed199Row9 = true := by
  apply weightedPrimeRowScan_indexed
  decide +kernel

/-- The kernel verifies update row 10 through budget 450. -/
private theorem primeSeed199Check10 :
    weightedPrimeRowCheck 52 450 primeSeed199Row9 primeSeed199Row10 = true := by
  apply weightedPrimeRowScan_indexed
  decide +kernel

/-- The kernel verifies update row 11 through budget 450. -/
private theorem primeSeed199Check11 :
    weightedPrimeRowCheck 52 450 primeSeed199Row10 primeSeed199Row11 = true := by
  apply weightedPrimeRowScan_indexed
  decide +kernel

/-- The kernel verifies update row 12 through budget 450. -/
private theorem primeSeed199Check12 :
    weightedPrimeRowCheck 52 450 primeSeed199Row11 primeSeed199Row12 = true := by
  apply weightedPrimeRowScan_indexed
  decide +kernel

/-- The kernel verifies update row 13 through budget 450. -/
private theorem primeSeed199Check13 :
    weightedPrimeRowCheck 53 450 primeSeed199Row12 primeSeed199Row13 = true := by
  apply weightedPrimeRowScan_indexed
  decide +kernel

/-- The kernel verifies update row 14 through budget 450. -/
private theorem primeSeed199Check14 :
    weightedPrimeRowCheck 53 450 primeSeed199Row13 primeSeed199Row14 = true := by
  apply weightedPrimeRowScan_indexed
  decide +kernel

/-- The kernel verifies update row 15 through budget 450. -/
private theorem primeSeed199Check15 :
    weightedPrimeRowCheck 53 450 primeSeed199Row14 primeSeed199Row15 = true := by
  apply weightedPrimeRowScan_indexed
  decide +kernel

/-- The kernel verifies update row 16 through budget 450. -/
private theorem primeSeed199Check16 :
    weightedPrimeRowCheck 53 450 primeSeed199Row15 primeSeed199Row16 = true := by
  apply weightedPrimeRowScan_indexed
  decide +kernel

/-- Eight additional checked rows extend the weighted-count lower bound to
the supply through 199 and every budget through 450. -/
private theorem primeSeed199_count_lower :
    ∀ h ≤ 450, primeSeed199Row16.getD h 0 ≤ weightedPrimeCount id primeSeed199Weights h := by
  have h8 := primeSeed163_lower
  have h9 :=
    weightedPrimeRow_lower 52 450 ([51, 51, 51, 51, 50, 50, 49, 49] ++ primeSeed113Weights)
      primeSeed163Row8 primeSeed199Row9 primeSeed199Check9 h8
  have h10 :=
    weightedPrimeRow_lower 52 450 ([52, 51, 51, 51, 51, 50, 50, 49, 49] ++ primeSeed113Weights)
      primeSeed199Row9 primeSeed199Row10 primeSeed199Check10 h9
  have h11 :=
    weightedPrimeRow_lower 52 450 ([52, 52, 51, 51, 51, 51, 50, 50, 49, 49] ++ primeSeed113Weights)
      primeSeed199Row10 primeSeed199Row11 primeSeed199Check11 h10
  have h12 :=
    weightedPrimeRow_lower 52 450
      ([52, 52, 52, 51, 51, 51, 51, 50, 50, 49, 49] ++ primeSeed113Weights) primeSeed199Row11
      primeSeed199Row12 primeSeed199Check12 h11
  have h13 :=
    weightedPrimeRow_lower 53 450
      ([52, 52, 52, 52, 51, 51, 51, 51, 50, 50, 49, 49] ++ primeSeed113Weights) primeSeed199Row12
      primeSeed199Row13 primeSeed199Check13 h12
  have h14 :=
    weightedPrimeRow_lower 53 450
      ([53, 52, 52, 52, 52, 51, 51, 51, 51, 50, 50, 49, 49] ++ primeSeed113Weights)
      primeSeed199Row13 primeSeed199Row14 primeSeed199Check14 h13
  have h15 :=
    weightedPrimeRow_lower 53 450
      ([53, 53, 52, 52, 52, 52, 51, 51, 51, 51, 50, 50, 49, 49] ++ primeSeed113Weights)
      primeSeed199Row14 primeSeed199Row15 primeSeed199Check15 h14
  have h16 :=
    weightedPrimeRow_lower 53 450
      ([53, 53, 53, 52, 52, 52, 52, 51, 51, 51, 51, 50, 50, 49, 49] ++ primeSeed113Weights)
      primeSeed199Row15 primeSeed199Row16 primeSeed199Check16 h15
  exact h16

/-- The initial row repeats the last proven lower bound above budget 450. -/
private theorem primeSeed241_base_eq :
    ∀ h ≤ 550, primeSeed241Row0.getD h 0 = primeSeed199Row16.getD (min h 450) 0 := by
  exact prime_row_extend _ _ _ _ (by decide +kernel) (by decide +kernel)

/-- Count monotonicity makes the extended initial row a lower bound. -/
private theorem primeSeed241_base_lower :
    ∀ h ≤ 550, primeSeed241Row0.getD h 0 ≤ weightedPrimeCount id primeSeed199Weights h := by
  intro h hh
  have hv := primeSeed199_count_lower (min h 450) (Nat.min_le_right h 450)
  have hm := weightedPrimeCount_mono id primeSeed199Weights (Nat.min_le_left h 450)
  exact (primeSeed241_base_eq h hh).le.trans (hv.trans hm)

/-- The kernel verifies update row 1 through budget 550. -/
private theorem primeSeed241Check1 :
    weightedPrimeRowCheck 54 550 primeSeed241Row0 primeSeed241Row1 = true := by
  apply weightedPrimeRowScan_indexed
  decide +kernel

/-- The kernel verifies update row 2 through budget 550. -/
private theorem primeSeed241Check2 :
    weightedPrimeRowCheck 55 550 primeSeed241Row1 primeSeed241Row2 = true := by
  apply weightedPrimeRowScan_indexed
  decide +kernel

/-- The kernel verifies update row 3 through budget 550. -/
private theorem primeSeed241Check3 :
    weightedPrimeRowCheck 55 550 primeSeed241Row2 primeSeed241Row3 = true := by
  apply weightedPrimeRowScan_indexed
  decide +kernel

/-- The kernel verifies update row 4 through budget 550. -/
private theorem primeSeed241Check4 :
    weightedPrimeRowCheck 55 550 primeSeed241Row3 primeSeed241Row4 = true := by
  apply weightedPrimeRowScan_indexed
  decide +kernel

/-- The kernel verifies update row 5 through budget 550. -/
private theorem primeSeed241Check5 :
    weightedPrimeRowCheck 55 550 primeSeed241Row4 primeSeed241Row5 = true := by
  apply weightedPrimeRowScan_indexed
  decide +kernel

/-- The kernel verifies update row 6 through budget 550. -/
private theorem primeSeed241Check6 :
    weightedPrimeRowCheck 55 550 primeSeed241Row5 primeSeed241Row6 = true := by
  apply weightedPrimeRowScan_indexed
  decide +kernel

/-- The kernel verifies update row 7 through budget 550. -/
private theorem primeSeed241Check7 :
    weightedPrimeRowCheck 55 550 primeSeed241Row6 primeSeed241Row7 = true := by
  apply weightedPrimeRowScan_indexed
  decide +kernel

/-- Seven checked updates extend the weighted-count lower bound to the new
prime labels through 241 and budgets through 550. -/
private theorem primeSeed241_lower :
    ∀ h ≤ 550,
      primeSeed241Row7.getD h 0 ≤
        weightedPrimeCount id ([55, 55, 55, 55, 55, 55, 54] ++ primeSeed199Weights) h := by
  have h0 := primeSeed241_base_lower
  have h1 :=
    weightedPrimeRow_lower 54 550 (primeSeed199Weights) primeSeed241Row0 primeSeed241Row1
      primeSeed241Check1 h0
  have h2 :=
    weightedPrimeRow_lower 55 550 (54 :: primeSeed199Weights) primeSeed241Row1 primeSeed241Row2
      primeSeed241Check2 h1
  have h3 :=
    weightedPrimeRow_lower 55 550 (55 :: 54 :: primeSeed199Weights) primeSeed241Row2
      primeSeed241Row3 primeSeed241Check3 h2
  have h4 :=
    weightedPrimeRow_lower 55 550 (55 :: 55 :: 54 :: primeSeed199Weights) primeSeed241Row3
      primeSeed241Row4 primeSeed241Check4 h3
  have h5 :=
    weightedPrimeRow_lower 55 550 (55 :: 55 :: 55 :: 54 :: primeSeed199Weights) primeSeed241Row4
      primeSeed241Row5 primeSeed241Check5 h4
  have h6 :=
    weightedPrimeRow_lower 55 550 (55 :: 55 :: 55 :: 55 :: 54 :: primeSeed199Weights)
      primeSeed241Row5 primeSeed241Row6 primeSeed241Check6 h5
  have h7 :=
    weightedPrimeRow_lower 55 550 (55 :: 55 :: 55 :: 55 :: 55 :: 54 :: primeSeed199Weights)
      primeSeed241Row6 primeSeed241Row7 primeSeed241Check7 h6
  exact h7

/-- The kernel verifies update row 8 through budget 550. -/
private theorem primeSeed281Check8 :
    weightedPrimeRowCheck 56 550 primeSeed241Row7 primeSeed281Row8 = true := by
  apply weightedPrimeRowScan_indexed
  decide +kernel

/-- The kernel verifies update row 9 through budget 550. -/
private theorem primeSeed281Check9 :
    weightedPrimeRowCheck 56 550 primeSeed281Row8 primeSeed281Row9 = true := by
  apply weightedPrimeRowScan_indexed
  decide +kernel

/-- The kernel verifies update row 10 through budget 550. -/
private theorem primeSeed281Check10 :
    weightedPrimeRowCheck 56 550 primeSeed281Row9 primeSeed281Row10 = true := by
  apply weightedPrimeRowScan_indexed
  decide +kernel

/-- The kernel verifies update row 11 through budget 550. -/
private theorem primeSeed281Check11 :
    weightedPrimeRowCheck 56 550 primeSeed281Row10 primeSeed281Row11 = true := by
  apply weightedPrimeRowScan_indexed
  decide +kernel

/-- The kernel verifies update row 12 through budget 550. -/
private theorem primeSeed281Check12 :
    weightedPrimeRowCheck 57 550 primeSeed281Row11 primeSeed281Row12 = true := by
  apply weightedPrimeRowScan_indexed
  decide +kernel

/-- The kernel verifies update row 13 through budget 550. -/
private theorem primeSeed281Check13 :
    weightedPrimeRowCheck 57 550 primeSeed281Row12 primeSeed281Row13 = true := by
  apply weightedPrimeRowScan_indexed
  decide +kernel

/-- The kernel verifies update row 14 through budget 550. -/
private theorem primeSeed281Check14 :
    weightedPrimeRowCheck 57 550 primeSeed281Row13 primeSeed281Row14 = true := by
  apply weightedPrimeRowScan_indexed
  decide +kernel

/-- Given the preceding lower bound, seven checked rows extend it to the supply through 281.
This independent stage handles every budget through 550. -/
private theorem primeSeed281_extend
    (h7 :
      ∀ h ≤ 550,
        primeSeed241Row7.getD h 0 ≤
          weightedPrimeCount id ([55, 55, 55, 55, 55, 55, 54] ++ primeSeed199Weights) h) :
    ∀ h ≤ 550, primeSeed281Row14.getD h 0 ≤ weightedPrimeCount id primeSeed281Weights h := by
  have h8 :=
    weightedPrimeRow_lower 56 550 ([55, 55, 55, 55, 55, 55, 54] ++ primeSeed199Weights)
      primeSeed241Row7 primeSeed281Row8 primeSeed281Check8 h7
  have h9 :=
    weightedPrimeRow_lower 56 550 ([56, 55, 55, 55, 55, 55, 55, 54] ++ primeSeed199Weights)
      primeSeed281Row8 primeSeed281Row9 primeSeed281Check9 h8
  have h10 :=
    weightedPrimeRow_lower 56 550 ([56, 56, 55, 55, 55, 55, 55, 55, 54] ++ primeSeed199Weights)
      primeSeed281Row9 primeSeed281Row10 primeSeed281Check10 h9
  have h11 :=
    weightedPrimeRow_lower 56 550 ([56, 56, 56, 55, 55, 55, 55, 55, 55, 54] ++ primeSeed199Weights)
      primeSeed281Row10 primeSeed281Row11 primeSeed281Check11 h10
  have h12 :=
    weightedPrimeRow_lower 57 550
      ([56, 56, 56, 56, 55, 55, 55, 55, 55, 55, 54] ++ primeSeed199Weights) primeSeed281Row11
      primeSeed281Row12 primeSeed281Check12 h11
  have h13 :=
    weightedPrimeRow_lower 57 550
      ([57, 56, 56, 56, 56, 55, 55, 55, 55, 55, 55, 54] ++ primeSeed199Weights) primeSeed281Row12
      primeSeed281Row13 primeSeed281Check13 h12
  have h14 :=
    weightedPrimeRow_lower 57 550
      ([57, 57, 56, 56, 56, 56, 55, 55, 55, 55, 55, 55, 54] ++ primeSeed199Weights)
      primeSeed281Row13 primeSeed281Row14 primeSeed281Check14 h13
  exact h14

/-- Seven additional checked rows extend the weighted-count lower bound to
the supply through 281 and every budget through 550. -/
private theorem primeSeed281_count_lower :
    ∀ h ≤ 550, primeSeed281Row14.getD h 0 ≤ weightedPrimeCount id primeSeed281Weights h := by
  exact primeSeed281_extend primeSeed241_lower

/-- The initial row restricts the earlier lower bound to budget 500. -/
private theorem primeSeed331_base_eq :
    ∀ h ≤ 500, primeSeed331Row0.getD h 0 = primeSeed281Row14.getD h 0 := by
  exact prime_row_take _ _ _ (by decide +kernel)

/-- Given the preceding lower bound, the restricted initial row remains a lower bound. -/
private theorem primeSeed331_base_extend
    (h281 : ∀ h ≤ 550, primeSeed281Row14.getD h 0 ≤ weightedPrimeCount id primeSeed281Weights h) :
    ∀ h ≤ 500, primeSeed331Row0.getD h 0 ≤ weightedPrimeCount id primeSeed281Weights h := by
  intro h hh
  rw [primeSeed331_base_eq h hh]
  exact h281 h (hh.trans (by decide))

/-- The kernel verifies update row 1 through budget 500. -/
private theorem primeSeed331Check1 :
    weightedPrimeRowCheck 57 500 primeSeed331Row0 primeSeed331Row1 = true := by
  apply weightedPrimeRowScan_indexed
  decide +kernel

/-- The kernel verifies update row 2 through budget 500. -/
private theorem primeSeed331Check2 :
    weightedPrimeRowCheck 57 500 primeSeed331Row1 primeSeed331Row2 = true := by
  apply weightedPrimeRowScan_indexed
  decide +kernel

/-- The kernel verifies update row 3 through budget 500. -/
private theorem primeSeed331Check3 :
    weightedPrimeRowCheck 58 500 primeSeed331Row2 primeSeed331Row3 = true := by
  apply weightedPrimeRowScan_indexed
  decide +kernel

/-- The kernel verifies update row 4 through budget 500. -/
private theorem primeSeed331Check4 :
    weightedPrimeRowCheck 58 500 primeSeed331Row3 primeSeed331Row4 = true := by
  apply weightedPrimeRowScan_indexed
  decide +kernel

/-- The kernel verifies update row 5 through budget 500. -/
private theorem primeSeed331Check5 :
    weightedPrimeRowCheck 58 500 primeSeed331Row4 primeSeed331Row5 = true := by
  apply weightedPrimeRowScan_indexed
  decide +kernel

/-- The kernel verifies update row 6 through budget 500. -/
private theorem primeSeed331Check6 :
    weightedPrimeRowCheck 58 500 primeSeed331Row5 primeSeed331Row6 = true := by
  apply weightedPrimeRowScan_indexed
  decide +kernel

/-- The kernel verifies update row 7 through budget 500. -/
private theorem primeSeed331Check7 :
    weightedPrimeRowCheck 59 500 primeSeed331Row6 primeSeed331Row7 = true := by
  apply weightedPrimeRowScan_indexed
  decide +kernel

/-- Given the preceding lower bound, seven checked updates extend it through 331
and every budget through 500. -/
private theorem primeSeed331_extend
    (h281 : ∀ h ≤ 550, primeSeed281Row14.getD h 0 ≤ weightedPrimeCount id primeSeed281Weights h) :
    ∀ h ≤ 500,
      primeSeed331Row7.getD h 0 ≤
        weightedPrimeCount id ([59, 58, 58, 58, 58, 57, 57] ++ primeSeed281Weights) h := by
  have h0 := primeSeed331_base_extend h281
  have h1 :=
    weightedPrimeRow_lower 57 500 (primeSeed281Weights) primeSeed331Row0 primeSeed331Row1
      primeSeed331Check1 h0
  have h2 :=
    weightedPrimeRow_lower 57 500 (57 :: primeSeed281Weights) primeSeed331Row1 primeSeed331Row2
      primeSeed331Check2 h1
  have h3 :=
    weightedPrimeRow_lower 58 500 (57 :: 57 :: primeSeed281Weights) primeSeed331Row2
      primeSeed331Row3 primeSeed331Check3 h2
  have h4 :=
    weightedPrimeRow_lower 58 500 (58 :: 57 :: 57 :: primeSeed281Weights) primeSeed331Row3
      primeSeed331Row4 primeSeed331Check4 h3
  have h5 :=
    weightedPrimeRow_lower 58 500 (58 :: 58 :: 57 :: 57 :: primeSeed281Weights) primeSeed331Row4
      primeSeed331Row5 primeSeed331Check5 h4
  have h6 :=
    weightedPrimeRow_lower 58 500 (58 :: 58 :: 58 :: 57 :: 57 :: primeSeed281Weights)
      primeSeed331Row5 primeSeed331Row6 primeSeed331Check6 h5
  have h7 :=
    weightedPrimeRow_lower 59 500 (58 :: 58 :: 58 :: 58 :: 57 :: 57 :: primeSeed281Weights)
      primeSeed331Row6 primeSeed331Row7 primeSeed331Check7 h6
  exact h7

/-- The kernel verifies update row 8 through budget 500. -/
private theorem primeSeed373Check8 :
    weightedPrimeRowCheck 59 500 primeSeed331Row7 primeSeed373Row8 = true := by
  apply weightedPrimeRowScan_indexed
  decide +kernel

/-- The kernel verifies update row 9 through budget 500. -/
private theorem primeSeed373Check9 :
    weightedPrimeRowCheck 59 500 primeSeed373Row8 primeSeed373Row9 = true := by
  apply weightedPrimeRowScan_indexed
  decide +kernel

/-- The kernel verifies update row 10 through budget 500. -/
private theorem primeSeed373Check10 :
    weightedPrimeRowCheck 59 500 primeSeed373Row9 primeSeed373Row10 = true := by
  apply weightedPrimeRowScan_indexed
  decide +kernel

/-- The kernel verifies update row 11 through budget 500. -/
private theorem primeSeed373Check11 :
    weightedPrimeRowCheck 59 500 primeSeed373Row10 primeSeed373Row11 = true := by
  apply weightedPrimeRowScan_indexed
  decide +kernel

/-- The kernel verifies update row 12 through budget 500. -/
private theorem primeSeed373Check12 :
    weightedPrimeRowCheck 59 500 primeSeed373Row11 primeSeed373Row12 = true := by
  apply weightedPrimeRowScan_indexed
  decide +kernel

/-- The kernel verifies update row 13 through budget 500. -/
private theorem primeSeed373Check13 :
    weightedPrimeRowCheck 60 500 primeSeed373Row12 primeSeed373Row13 = true := by
  apply weightedPrimeRowScan_indexed
  decide +kernel

/-- The kernel verifies update row 14 through budget 500. -/
private theorem primeSeed373Check14 :
    weightedPrimeRowCheck 60 500 primeSeed373Row13 primeSeed373Row14 = true := by
  apply weightedPrimeRowScan_indexed
  decide +kernel

/-- Seven additional checked rows extend the weighted-count lower bound to
the supply through 373 and every budget through 500. -/
private theorem primeSeed373_count_lower :
    ∀ h ≤ 500, primeSeed373Row14.getD h 0 ≤ weightedPrimeCount id primeSeed373Weights h := by
  have h7 := primeSeed331_extend primeSeed281_count_lower
  have h8 :=
    weightedPrimeRow_lower 59 500 ([59, 58, 58, 58, 58, 57, 57] ++ primeSeed281Weights)
      primeSeed331Row7 primeSeed373Row8 primeSeed373Check8 h7
  have h9 :=
    weightedPrimeRow_lower 59 500 ([59, 59, 58, 58, 58, 58, 57, 57] ++ primeSeed281Weights)
      primeSeed373Row8 primeSeed373Row9 primeSeed373Check9 h8
  have h10 :=
    weightedPrimeRow_lower 59 500 ([59, 59, 59, 58, 58, 58, 58, 57, 57] ++ primeSeed281Weights)
      primeSeed373Row9 primeSeed373Row10 primeSeed373Check10 h9
  have h11 :=
    weightedPrimeRow_lower 59 500 ([59, 59, 59, 59, 58, 58, 58, 58, 57, 57] ++ primeSeed281Weights)
      primeSeed373Row10 primeSeed373Row11 primeSeed373Check11 h10
  have h12 :=
    weightedPrimeRow_lower 59 500
      ([59, 59, 59, 59, 59, 58, 58, 58, 58, 57, 57] ++ primeSeed281Weights) primeSeed373Row11
      primeSeed373Row12 primeSeed373Check12 h11
  have h13 :=
    weightedPrimeRow_lower 60 500
      ([59, 59, 59, 59, 59, 59, 58, 58, 58, 58, 57, 57] ++ primeSeed281Weights) primeSeed373Row12
      primeSeed373Row13 primeSeed373Check13 h12
  have h14 :=
    weightedPrimeRow_lower 60 500
      ([60, 59, 59, 59, 59, 59, 59, 58, 58, 58, 58, 57, 57] ++ primeSeed281Weights)
      primeSeed373Row13 primeSeed373Row14 primeSeed373Check14 h13
  exact h14

/-- The weighted supply through 373 has at least 132492865 products at budget 239. -/
theorem primeSeed373_count_239 : 132492865 ≤ weightedPrimeCount id primeSeed373Weights 239 := by
  exact
    le_trans (b := primeSeed373Row14.getD 239 0) (by decide +kernel)
      (primeSeed373_count_lower 239 (by decide))

/-- The weighted supply through 373 has at least 429580413 products at budget 259. -/
theorem primeSeed373_count_259 : 429580413 ≤ weightedPrimeCount id primeSeed373Weights 259 := by
  exact
    le_trans (b := primeSeed373Row14.getD 259 0) (by decide +kernel)
      (primeSeed373_count_lower 259 (by decide))

/-- The weighted supply through 373 has at least 808818413 products at budget 270. -/
theorem primeSeed373_count_270 : 808818413 ≤ weightedPrimeCount id primeSeed373Weights 270 := by
  exact
    le_trans (b := primeSeed373Row14.getD 270 0) (by decide +kernel)
      (primeSeed373_count_lower 270 (by decide))

/-- The weighted supply through 373 has at least 1137540193 products at budget 276. -/
theorem primeSeed373_count_276 : 1137540193 ≤ weightedPrimeCount id primeSeed373Weights 276 := by
  exact
    le_trans (b := primeSeed373Row14.getD 276 0) (by decide +kernel)
      (primeSeed373_count_lower 276 (by decide))

/-- The weighted supply through 373 has at least 1203747432 products at budget 277. -/
theorem primeSeed373_count_277 : 1203747432 ≤ weightedPrimeCount id primeSeed373Weights 277 := by
  exact
    le_trans (b := primeSeed373Row14.getD 277 0) (by decide +kernel)
      (primeSeed373_count_lower 277 (by decide))

/-- The weighted supply through 373 has at least 1425746010 products at budget 280. -/
theorem primeSeed373_count_280 : 1425746010 ≤ weightedPrimeCount id primeSeed373Weights 280 := by
  exact
    le_trans (b := primeSeed373Row14.getD 280 0) (by decide +kernel)
      (primeSeed373_count_lower 280 (by decide))

/-- The weighted supply through 373 has at least 1784839561 products at budget 284. -/
theorem primeSeed373_count_284 : 1784839561 ≤ weightedPrimeCount id primeSeed373Weights 284 := by
  exact
    le_trans (b := primeSeed373Row14.getD 284 0) (by decide +kernel)
      (primeSeed373_count_lower 284 (by decide))

/-- The weighted supply through 373 has at least 2110740263 products at budget 287. -/
theorem primeSeed373_count_287 : 2110740263 ≤ weightedPrimeCount id primeSeed373Weights 287 := by
  exact
    le_trans (b := primeSeed373Row14.getD 287 0) (by decide +kernel)
      (primeSeed373_count_lower 287 (by decide))

/-- The weighted supply through 373 has at least 2359588145 products at budget 289. -/
theorem primeSeed373_count_289 : 2359588145 ≤ weightedPrimeCount id primeSeed373Weights 289 := by
  exact
    le_trans (b := primeSeed373Row14.getD 289 0) (by decide +kernel)
      (primeSeed373_count_lower 289 (by decide))

/-- The weighted supply through 373 has at least 2637029103 products at budget 291. -/
theorem primeSeed373_count_291 : 2637029103 ≤ weightedPrimeCount id primeSeed373Weights 291 := by
  exact
    le_trans (b := primeSeed373Row14.getD 291 0) (by decide +kernel)
      (primeSeed373_count_lower 291 (by decide))

/-- The weighted supply through 373 has at least 4835997728 products at budget 302. -/
theorem primeSeed373_count_302 : 4835997728 ≤ weightedPrimeCount id primeSeed373Weights 302 := by
  exact
    le_trans (b := primeSeed373Row14.getD 302 0) (by decide +kernel)
      (primeSeed373_count_lower 302 (by decide))

/-- The weighted supply through 373 has at least 7477640696 products at budget 310. -/
theorem primeSeed373_count_310 : 7477640696 ≤ weightedPrimeCount id primeSeed373Weights 310 := by
  exact
    le_trans (b := primeSeed373Row14.getD 310 0) (by decide +kernel)
      (primeSeed373_count_lower 310 (by decide))

/-- The weighted supply through 373 has at least 11512598872 products at budget 318. -/
theorem primeSeed373_count_318 : 11512598872 ≤ weightedPrimeCount id primeSeed373Weights 318 := by
  exact
    le_trans (b := primeSeed373Row14.getD 318 0) (by decide +kernel)
      (primeSeed373_count_lower 318 (by decide))

/-- The weighted supply through 373 has at least 15868312145 products at budget 324. -/
theorem primeSeed373_count_324 : 15868312145 ≤ weightedPrimeCount id primeSeed373Weights 324 := by
  exact
    le_trans (b := primeSeed373Row14.getD 324 0) (by decide +kernel)
      (primeSeed373_count_lower 324 (by decide))

/-- The weighted supply through 373 has at least 20696479601 products at budget 329. -/
theorem primeSeed373_count_329 : 20696479601 ≤ weightedPrimeCount id primeSeed373Weights 329 := by
  exact
    le_trans (b := primeSeed373Row14.getD 329 0) (by decide +kernel)
      (primeSeed373_count_lower 329 (by decide))

/-- The weighted supply through 373 has at least 25568160298 products at budget 333. -/
theorem primeSeed373_count_333 : 25568160298 ≤ weightedPrimeCount id primeSeed373Weights 333 := by
  exact
    le_trans (b := primeSeed373Row14.getD 333 0) (by decide +kernel)
      (primeSeed373_count_lower 333 (by decide))

/-- The weighted supply through 373 has at least 29941345795 products at budget 336. -/
theorem primeSeed373_count_336 : 29941345795 ≤ weightedPrimeCount id primeSeed373Weights 336 := by
  exact
    le_trans (b := primeSeed373Row14.getD 336 0) (by decide +kernel)
      (primeSeed373_count_lower 336 (by decide))

/-- The weighted supply through 373 has at least 1488482619460 products at budget 414. -/
theorem primeSeed373_count_414 : 1488482619460 ≤ weightedPrimeCount id primeSeed373Weights 414 := by
  exact
    le_trans (b := primeSeed373Row14.getD 414 0) (by decide +kernel)
      (primeSeed373_count_lower 414 (by decide))

/-- The weighted supply through 373 has at least 24433960763174 products at budget 476. -/
theorem primeSeed373_count_476 :
    24433960763174 ≤ weightedPrimeCount id primeSeed373Weights 476 := by
  exact
    le_trans (b := primeSeed373Row14.getD 476 0) (by decide +kernel)
      (primeSeed373_count_lower 476 (by decide))

/-- The weighted supply through 373 has at least 68854718408873 products at budget 500. -/
theorem primeSeed373_count_500 :
    68854718408873 ≤ weightedPrimeCount id primeSeed373Weights 500 := by
  exact
    le_trans (b := primeSeed373Row14.getD 500 0) (by decide +kernel)
      (primeSeed373_count_lower 500 (by decide))

/-- The weighted supply through 373 has at least 2 products at budget 9. -/
theorem primeSeed373_count_9 : 2 ≤ weightedPrimeCount id primeSeed373Weights 9 := by
  exact
    le_trans (b := primeSeed373Row14.getD 9 0) (by decide +kernel)
      (primeSeed373_count_lower 9 (by decide))

/-- The weighted supply through 373 has at least 4 products at budget 16. -/
theorem primeSeed373_count_16 : 4 ≤ weightedPrimeCount id primeSeed373Weights 16 := by
  exact
    le_trans (b := primeSeed373Row14.getD 16 0) (by decide +kernel)
      (primeSeed373_count_lower 16 (by decide))

/-- The weighted supply through 373 has at least 9 products at budget 22. -/
theorem primeSeed373_count_22 : 9 ≤ weightedPrimeCount id primeSeed373Weights 22 := by
  exact
    le_trans (b := primeSeed373Row14.getD 22 0) (by decide +kernel)
      (primeSeed373_count_lower 22 (by decide))

/-- The weighted supply through 373 has at least 13 products at budget 26. -/
theorem primeSeed373_count_26 : 13 ≤ weightedPrimeCount id primeSeed373Weights 26 := by
  exact
    le_trans (b := primeSeed373Row14.getD 26 0) (by decide +kernel)
      (primeSeed373_count_lower 26 (by decide))

/-- The weighted supply through 373 has at least 19 products at budget 30. -/
theorem primeSeed373_count_30 : 19 ≤ weightedPrimeCount id primeSeed373Weights 30 := by
  exact
    le_trans (b := primeSeed373Row14.getD 30 0) (by decide +kernel)
      (primeSeed373_count_lower 30 (by decide))

/-- The weighted supply through 373 has at least 26 products at budget 33. -/
theorem primeSeed373_count_33 : 26 ≤ weightedPrimeCount id primeSeed373Weights 33 := by
  exact
    le_trans (b := primeSeed373Row14.getD 33 0) (by decide +kernel)
      (primeSeed373_count_lower 33 (by decide))

/-- The weighted supply through 373 has at least 1925 products at budget 79. -/
theorem primeSeed373_count_79 : 1925 ≤ weightedPrimeCount id primeSeed373Weights 79 := by
  exact
    le_trans (b := primeSeed373Row14.getD 79 0) (by decide +kernel)
      (primeSeed373_count_lower 79 (by decide))

/-- The weighted supply through 373 has at least 3427 products at budget 86. -/
theorem primeSeed373_count_86 : 3427 ≤ weightedPrimeCount id primeSeed373Weights 86 := by
  exact
    le_trans (b := primeSeed373Row14.getD 86 0) (by decide +kernel)
      (primeSeed373_count_lower 86 (by decide))

/-- The weighted supply through 373 has at least 5589 products at budget 92. -/
theorem primeSeed373_count_92 : 5589 ≤ weightedPrimeCount id primeSeed373Weights 92 := by
  exact
    le_trans (b := primeSeed373Row14.getD 92 0) (by decide +kernel)
      (primeSeed373_count_lower 92 (by decide))

/-- The weighted supply through 373 has at least 7725 products at budget 96. -/
theorem primeSeed373_count_96 : 7725 ≤ weightedPrimeCount id primeSeed373Weights 96 := by
  exact
    le_trans (b := primeSeed373Row14.getD 96 0) (by decide +kernel)
      (primeSeed373_count_lower 96 (by decide))

/-- The weighted supply through 373 has at least 10651 products at budget 100. -/
theorem primeSeed373_count_100 : 10651 ≤ weightedPrimeCount id primeSeed373Weights 100 := by
  exact
    le_trans (b := primeSeed373Row14.getD 100 0) (by decide +kernel)
      (primeSeed373_count_lower 100 (by decide))

/-- The weighted supply through 373 has at least 13519 products at budget 103. -/
theorem primeSeed373_count_103 : 13519 ≤ weightedPrimeCount id primeSeed373Weights 103 := by
  exact
    le_trans (b := primeSeed373Row14.getD 103 0) (by decide +kernel)
      (primeSeed373_count_lower 103 (by decide))

/-- The weighted supply through 373 has at least 403532 products at budget 149. -/
theorem primeSeed373_count_149 : 403532 ≤ weightedPrimeCount id primeSeed373Weights 149 := by
  exact
    le_trans (b := primeSeed373Row14.getD 149 0) (by decide +kernel)
      (primeSeed373_count_lower 149 (by decide))

/-- The weighted supply through 373 has at least 657034 products at budget 156. -/
theorem primeSeed373_count_156 : 657034 ≤ weightedPrimeCount id primeSeed373Weights 156 := by
  exact
    le_trans (b := primeSeed373Row14.getD 156 0) (by decide +kernel)
      (primeSeed373_count_lower 156 (by decide))

/-- The weighted supply through 373 has at least 991895 products at budget 162. -/
theorem primeSeed373_count_162 : 991895 ≤ weightedPrimeCount id primeSeed373Weights 162 := by
  exact
    le_trans (b := primeSeed373Row14.getD 162 0) (by decide +kernel)
      (primeSeed373_count_lower 162 (by decide))

/-- The weighted supply through 373 has at least 1301292 products at budget 166. -/
theorem primeSeed373_count_166 : 1301292 ≤ weightedPrimeCount id primeSeed373Weights 166 := by
  exact
    le_trans (b := primeSeed373Row14.getD 166 0) (by decide +kernel)
      (primeSeed373_count_lower 166 (by decide))

/-- The weighted supply through 373 has at least 1702987 products at budget 170. -/
theorem primeSeed373_count_170 : 1702987 ≤ weightedPrimeCount id primeSeed373Weights 170 := by
  exact
    le_trans (b := primeSeed373Row14.getD 170 0) (by decide +kernel)
      (primeSeed373_count_lower 170 (by decide))

/-- The weighted supply through 373 has at least 2080406 products at budget 173. -/
theorem primeSeed373_count_173 : 2080406 ≤ weightedPrimeCount id primeSeed373Weights 173 := by
  exact
    le_trans (b := primeSeed373Row14.getD 173 0) (by decide +kernel)
      (primeSeed373_count_lower 173 (by decide))

/-- The weighted supply through 373 has at least 39467285 products at budget 219. -/
theorem primeSeed373_count_219 : 39467285 ≤ weightedPrimeCount id primeSeed373Weights 219 := by
  exact
    le_trans (b := primeSeed373Row14.getD 219 0) (by decide +kernel)
      (primeSeed373_count_lower 219 (by decide))

/-- The weighted supply through 373 has at least 60559183 products at budget 226. -/
theorem primeSeed373_count_226 : 60559183 ≤ weightedPrimeCount id primeSeed373Weights 226 := by
  exact
    le_trans (b := primeSeed373Row14.getD 226 0) (by decide +kernel)
      (primeSeed373_count_lower 226 (by decide))

/-- The weighted supply through 373 has at least 87080691 products at budget 232. -/
theorem primeSeed373_count_232 : 87080691 ≤ weightedPrimeCount id primeSeed373Weights 232 := by
  exact
    le_trans (b := primeSeed373Row14.getD 232 0) (by decide +kernel)
      (primeSeed373_count_lower 232 (by decide))

/-- The weighted supply through 373 has at least 110739047 products at budget 236. -/
theorem primeSeed373_count_236 : 110739047 ≤ weightedPrimeCount id primeSeed373Weights 236 := by
  exact
    le_trans (b := primeSeed373Row14.getD 236 0) (by decide +kernel)
      (primeSeed373_count_lower 236 (by decide))

/-- The weighted supply through 373 has at least 140631271 products at budget 240. -/
theorem primeSeed373_count_240 : 140631271 ≤ weightedPrimeCount id primeSeed373Weights 240 := by
  exact
    le_trans (b := primeSeed373Row14.getD 240 0) (by decide +kernel)
      (primeSeed373_count_lower 240 (by decide))

/-- The weighted supply through 373 has at least 168086069 products at budget 243. -/
theorem primeSeed373_count_243 : 168086069 ≤ weightedPrimeCount id primeSeed373Weights 243 := by
  exact
    le_trans (b := primeSeed373Row14.getD 243 0) (by decide +kernel)
      (primeSeed373_count_lower 243 (by decide))

/-- The weighted supply through 373 has at least 3477600514 products at budget 296. -/
theorem primeSeed373_count_296 : 3477600514 ≤ weightedPrimeCount id primeSeed373Weights 296 := by
  exact
    le_trans (b := primeSeed373Row14.getD 296 0) (by decide +kernel)
      (primeSeed373_count_lower 296 (by decide))

/-- The weighted supply through 373 has at least 6016742331 products at budget 306. -/
theorem primeSeed373_count_306 : 6016742331 ≤ weightedPrimeCount id primeSeed373Weights 306 := by
  exact
    le_trans (b := primeSeed373Row14.getD 306 0) (by decide +kernel)
      (primeSeed373_count_lower 306 (by decide))

/-- The weighted supply through 373 has at least 8795485454 products at budget 313. -/
theorem primeSeed373_count_313 : 8795485454 ≤ weightedPrimeCount id primeSeed373Weights 313 := by
  exact
    le_trans (b := primeSeed373Row14.getD 313 0) (by decide +kernel)
      (primeSeed373_count_lower 313 (by decide))

/-- The weighted supply through 373 has at least 98575195108 products at budget 359. -/
theorem primeSeed373_count_359 : 98575195108 ≤ weightedPrimeCount id primeSeed373Weights 359 := by
  exact
    le_trans (b := primeSeed373Row14.getD 359 0) (by decide +kernel)
      (primeSeed373_count_lower 359 (by decide))

/-- The weighted supply through 373 has at least 139943269690 products at budget 366. -/
theorem primeSeed373_count_366 : 139943269690 ≤ weightedPrimeCount id primeSeed373Weights 366 := by
  exact
    le_trans (b := primeSeed373Row14.getD 366 0) (by decide +kernel)
      (primeSeed373_count_lower 366 (by decide))

/-- The weighted supply through 373 has at least 188954860881 products at budget 372. -/
theorem primeSeed373_count_372 : 188954860881 ≤ weightedPrimeCount id primeSeed373Weights 372 := by
  exact
    le_trans (b := primeSeed373Row14.getD 372 0) (by decide +kernel)
      (primeSeed373_count_lower 372 (by decide))

/-- The weighted supply through 373 has at least 230758743265 products at budget 376. -/
theorem primeSeed373_count_376 : 230758743265 ≤ weightedPrimeCount id primeSeed373Weights 376 := by
  exact
    le_trans (b := primeSeed373Row14.getD 376 0) (by decide +kernel)
      (primeSeed373_count_lower 376 (by decide))

/-- The weighted supply through 373 has at least 281702884786 products at budget 380. -/
theorem primeSeed373_count_380 : 281702884786 ≤ weightedPrimeCount id primeSeed373Weights 380 := by
  exact
    le_trans (b := primeSeed373Row14.getD 380 0) (by decide +kernel)
      (primeSeed373_count_lower 380 (by decide))

/-- The weighted supply through 373 has at least 327064765452 products at budget 383. -/
theorem primeSeed373_count_383 : 327064765452 ≤ weightedPrimeCount id primeSeed373Weights 383 := by
  exact
    le_trans (b := primeSeed373Row14.getD 383 0) (by decide +kernel)
      (primeSeed373_count_lower 383 (by decide))

end PseudoPrime.PrimeTestBounds.MillerRabin
