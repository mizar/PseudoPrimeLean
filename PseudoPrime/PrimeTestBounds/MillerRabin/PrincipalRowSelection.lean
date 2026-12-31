/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSixPoleEulerPrefix1000

/-! # Key and cutoff checks for principal weight rows -/

set_option linter.privateModule false

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A key present in the image of a row list forces a successful search.
Membership and the common cutoff then follow for the first matching row. -/
private theorem principal_row_lookup {α : Type*} {n X : ℕ} (rows : List α) (key cut : α → ℕ)
    (fallback : α) (hk : n ∈ rows.map key) (hc : (rows.all fun r ↦ cut r == X) = true) :
    let row := (rows.find? fun r ↦ key r == n).getD fallback
    row ∈ rows ∧ key row = n ∧ cut row = X := by
  cases hf : rows.find? (fun r ↦ key r == n) with
  | none =>
    obtain ⟨x, hx, he⟩ := List.mem_map.mp hk
    exact False.elim (List.find?_eq_none.mp hf x hx (beq_iff_eq.mpr he))
  | some y =>
    have hy := List.mem_of_find?_eq_some hf
    have he := List.find?_some hf
    exact ⟨hy, beq_iff_eq.mp he, beq_iff_eq.mp (List.all_eq_true.mp hc y hy)⟩

/-- Checking the restricted Euler keys and the common cutoff suffices for all
lower lookups. Membership in the filtered prefix supplies the required key. -/
private theorem principal_prefix_lookup {α : Type*} (X : ℕ) (rows : List α) (key cut : α → ℕ)
    (fallback : α)
    (hk : rows.map key = (refinedEulerRows.map Prod.fst).filter (fun n ↦ decide (n ≤ X)))
    (hc : (rows.all fun r ↦ cut r == X) = true) :
    ∀ n ∈ refinedEulerPrefixSet.filter (fun n ↦ n ≤ X),
      let row := (rows.find? fun r ↦ key r == n).getD fallback
      row ∈ rows ∧ key row = n ∧ cut row = X := by
  intro n hn
  apply principal_row_lookup rows key cut fallback _ hc
  rw [hk]
  obtain ⟨h, hx⟩ := Finset.mem_filter.mp hn
  exact List.mem_filter.mpr ⟨List.mem_toFinset.mp h, decide_eq_true hx⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
