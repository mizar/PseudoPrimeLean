/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Data.Nat.Prime.Basic

/-! # Primality checks for the small certificate tables -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Test a small table entry by trial division up to its integer square root.
The disjunction skips 0 and 1. Each remaining divisor costs one natural remainder. -/
@[expose]
public def tablePrime (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range (n.sqrt + 1)).all (fun d ↦ decide (d ≤ 1) || n % d != 0)

/-- For every natural number the row test is exactly primality.
The square root criterion bounds the search in each finite certificate. -/
public theorem table_prime_iff (n : ℕ) : tablePrime n = true ↔ n.Prime := by
  simp only [tablePrime, Bool.and_eq_true_iff, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Nat.lt_succ_iff, Bool.or_eq_true, bne_iff_ne, Nat.prime_def_le_sqrt, Nat.dvd_iff_mod_eq_zero]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · exact fun h d hd hu ↦ (h d hu).resolve_left (Nat.not_le.mpr (show 1 < d from hd))
  · exact fun h d hu ↦ or_iff_not_imp_left.mpr (fun hd ↦ h d (Nat.lt_of_not_ge hd) hu)

/-- A decision with primality as its first conjunct can check the prime
by bounded remainders. The remaining conditions use the original decision. -/
public theorem decide_prime_table (n : ℕ) (q : Prop) [Decidable q] :
    decide (n.Prime ∧ q) = (tablePrime n && decide q) := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Bool.and_eq_true, table_prime_iff]

end PseudoPrime.PrimeTestBounds.MillerRabin
