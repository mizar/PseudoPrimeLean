/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.KorseltSearch

/-! # Reordered candidate search for uniform Korselt triples -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Enumerate the same factor-range candidates by choosing the middle prime
before the quotient parameter. Primality and equal two-adic valuations filter
the middle factor once before its possible quotient parameters are checked. -/
def korseltFastRange (lo len : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range' lo len).flatMap fun p ↦
    if p.Prime then
      (korseltMiddle p).flatMap fun d ↦
        (List.range p).filterMap fun a ↦ if korseltCandidateGood p a d then some (p, a, d) else none
    else []

/-- Every candidate from the original factor-range enumeration occurs in the
reordered enumeration. Both loops use the same filtered middle factors, so
swapping their membership witnesses preserves every accepted tuple. -/
theorem korselt_range_subset_fast {lo len : ℕ} {x : ℕ × ℕ × ℕ}
    (hm : x ∈ korseltCandidateRange lo len) : x ∈ korseltFastRange lo len := by
  unfold korseltCandidateRange at hm
  obtain ⟨p, hp, hpdata⟩ := List.mem_flatMap.mp hm
  rw [korseltRowsAt] at hpdata
  by_cases hprime : p.Prime
  · rw [ite_eq_left hprime] at hpdata
    obtain ⟨a, ha, hadata⟩ := List.mem_flatMap.mp hpdata
    obtain ⟨d, hd, heq⟩ := List.mem_filterMap.mp hadata
    apply List.mem_flatMap.mpr
    refine ⟨p, hp, ?_⟩
    rw [ite_eq_left hprime]
    exact List.mem_flatMap.mpr ⟨d, hd, List.mem_filterMap.mpr ⟨a, ha, heq⟩⟩
  · simp only [hprime, reduceIte, List.not_mem_nil] at hpdata

/-- An empty reordered search proves the corresponding original candidate
range empty. This transfers each efficient finite certificate to the existing
complete-search and classification theorems. -/
theorem korselt_range_empty_of_fast {lo len : ℕ} (h : korseltFastRange lo len = []) :
    korseltCandidateRange lo len = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x hx
  have hf := korselt_range_subset_fast hx
  rw [h] at hf
  exact List.not_mem_nil hf

end PseudoPrime.PrimeTestBounds.MillerRabin
