/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.PrimeTest.BLS.PartialFactorSupply

/-! # Factor-supply identities for the BLS regression at 13 -/

-- This helper-only module keeps the regression lemmas private across the split.
set_option linter.privateModule false

@[expose] public section

namespace PseudoPrime.Tests.PrimalityRegression

/-- A prime input is returned as one prime leaf by every budget tree.
Unfold both constructors to certify the leaves 2 and 3 in the regression at 13. -/
private theorem partialPrimeFactorSupplyByTree_of_prime (params : NumberTheory.PollardRho.Params)
    (tree : NumberTheory.PollardRho.RhoBudgetTree) {n : ℕ} (hn : Nat.Prime n) :
    PrimeTest.BLS.partialPrimeFactorSupplyByTree params tree n = ⟨[n], 1⟩ := by
  cases tree with
  | leaf =>
    rw [PrimeTest.BLS.partialPrimeFactorSupplyByTree,
      NumberTheory.PollardRho.partialPrimeFactorSupplyByTree, PrimeTest.exactPrimeLeafPolicy,
      ite_eq_left hn]
  | split fuel left right =>
    rw [PrimeTest.BLS.partialPrimeFactorSupplyByTree,
      NumberTheory.PollardRho.partialPrimeFactorSupplyByTree, PrimeTest.exactPrimeLeafPolicy,
      ite_eq_left hn]

/-- A positive split budget factors an even composite input above two through its factor two.
Unfold the first search step to compute the factors of 12 and then 6 in the regression at 13. -/
private theorem partialPrimeFactorSupplyByTree_even_split (params : NumberTheory.PollardRho.Params)
    (fuel : ℕ) (left right : NumberTheory.PollardRho.RhoBudgetTree) {n : ℕ} (hn : 2 < n)
    (hprime : ¬Nat.Prime n) (heven : n % 2 = 0) :
    PrimeTest.BLS.partialPrimeFactorSupplyByTree params (.split (fuel + 1) left right) n =
      ⟨(PrimeTest.BLS.partialPrimeFactorSupplyByTree params left 2).factors ++
          (PrimeTest.BLS.partialPrimeFactorSupplyByTree params right (n / 2)).factors,
        (PrimeTest.BLS.partialPrimeFactorSupplyByTree params left 2).remainder *
          (PrimeTest.BLS.partialPrimeFactorSupplyByTree params right (n / 2)).remainder⟩ := by
  simp only [PrimeTest.BLS.partialPrimeFactorSupplyByTree,
    NumberTheory.PollardRho.partialPrimeFactorSupplyByTree, PrimeTest.exactPrimeLeafPolicy,
    ite_eq_right hprime,
    NumberTheory.PollardRho.findFactor_eq_some_two_of_even params (Nat.succ_pos fuel) hn heven]

end PseudoPrime.Tests.PrimalityRegression
