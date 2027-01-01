/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Data.Nat.Find
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import PseudoPrime.PrimeTest.Selfridge.Candidates

/-!
# Mathematical first-stop positions for PrimeTest

These definitions provide an independent specification layer for Selfridge
scans.  Executable bounded searches are defined in `Selfridge/SearchAscending.lean`.
-/

@[expose] public section

namespace PseudoPrime.PrimeTest

/--
Mathematical factor-detecting stopping set for natural input `n` and candidate predicate `C`.
A magnitude `i` belongs exactly when `C i ∧ ¬n ∣ i ∧ jacobiSym (selfridgeD i) n ≠ 1`.
This is an independent propositional specification, not an executable scan or a fuel bound.
Its least element, when nonempty, is used to compare candidate orders and stopping rules.
-/
def FirstStopNeOneSet (C : ℕ → Prop) (n : ℕ) : Set ℕ :=
  {i | C i ∧ ¬n ∣ i ∧ jacobiSym (selfridgeD i) n ≠ 1}

/--
Least magnitude in the factor-detecting stopping set for candidate predicate `C` at input `n`.
The explicit nonemptiness proof `h` guarantees a witness; `Nat.find h` selects its least value.
This noncomputable mathematical interface is independent of scan fuel and evaluation order.
Membership and leastness lemmas connect it to finite executable searches.
-/
noncomputable def firstStopNeOne (C : ℕ → Prop) (n : ℕ) (h : (FirstStopNeOneSet C n).Nonempty) :
    ℕ := by classical exact Nat.find h

/--
The selected factor-detecting first stop satisfies its complete stopping-set conditions.
For arbitrary `C` and `n`, nonemptiness `h` is the only premise. The proof is `Nat.find_spec h`.
This supplies an actual stopping witness when comparing rules or proving bounded search success.
-/
theorem firstStopNeOne_mem (C : ℕ → Prop) (n : ℕ) (h : (FirstStopNeOneSet C n).Nonempty) :
    firstStopNeOne C n h ∈ FirstStopNeOneSet C n := by classical exact Nat.find_spec h

/--
The least factor-detecting first stop is no larger than any member `i` of its stopping set.
The input includes a nonemptiness proof `h` and membership `hi`; `Nat.find_min'` proves the bound.
This converts a constructed admissible candidate into a mathematical first-stop estimate.
-/
theorem firstStopNeOne_le (C : ℕ → Prop) (n : ℕ) (h : (FirstStopNeOneSet C n).Nonempty) {i : ℕ}
    (hi : i ∈ FirstStopNeOneSet C n) : firstStopNeOne C n h ≤ i := by
  classical exact Nat.find_min' h hi

/--
Every magnitude strictly below the factor-detecting first stop lies outside its stopping set.
Assume nonemptiness and `i < firstStopNeOne C n h`. If `i` were a member, leastness would give
the contradictory reverse inequality. This excludes earlier successful candidates in
common-prefix proofs of executable scans and candidate-order comparisons.
-/
theorem not_mem_firstStopNeOneSet_of_lt (C : ℕ → Prop) (n : ℕ)
    (h : (FirstStopNeOneSet C n).Nonempty) {i : ℕ} (hi : i < firstStopNeOne C n h) :
    i ∉ FirstStopNeOneSet C n := by
  intro hmem
  exact (Nat.not_le_of_lt hi) (firstStopNeOne_le C n h hmem)

end PseudoPrime.PrimeTest
