/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.WeightedPrimeCount

/-! # Prefix tables with weights in reverse order -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A reversed list of the weights of distinct prime labels counts the same
family. This allows one table to add primes in increasing order and use
each intermediate row for the corresponding prime cutoff. -/
public theorem weightedPrimeCount_reverse_eq_card (w : ℕ → ℕ) (H : ℕ) (xs weights : List ℕ)
    (hn : xs.Nodup) (hw : ∀ p ∈ xs, 0 < w p) (he : xs.reverse.map w = weights) :
    weightedPrimeCount id weights H = (weightedPrimeFamily xs.toFinset w H).card := by
  have h :=
    weightedPrimeCount_weights_eq_card w H xs.reverse weights (List.nodup_reverse.mpr hn)
      (fun p hp ↦ hw p (List.mem_reverse.mp hp)) he
  have hset : xs.reverse.toFinset = xs.toFinset := by
    ext p
    simp only [List.mem_toFinset, List.mem_reverse]
  exact h.trans (congrArg (fun S ↦ (weightedPrimeFamily S w H).card) hset)

end PseudoPrime.PrimeTestBounds.MillerRabin
