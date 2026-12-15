/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTest.MillerRabin.AGP.CarmichaelConstruction
public import PseudoPrime.PrimeTest.MillerRabin.Decomposition
public import Mathlib.Order.Lattice.Nat

/-! # Finite certificates for the least passing Carmichael number -/

public section

namespace PseudoPrime.PrimeTest.MillerRabin.AGP

/-- The least Carmichael number passing strong Miller–Rabin at every base in W.
Positivity of the bases ensures existence by the unconditional initial-segment theorem. -/
noncomputable def leastPassingCarmichael (W : Finset ℕ) (_hW : ∀ b ∈ W, 0 < b) : ℕ :=
  sInf {n : ℕ | Nat.IsCarmichael n ∧ ∀ b ∈ W, PrimeTest.StrongMillerRabinPass n (b : ZMod n)}

/-- A Carmichael number passing all bases in `W` bounds their minimum from above.
Apply the infimum bound directly to this witness for the finite examples. -/
theorem leastPassing_le_of_pass (W : Finset ℕ) (hW : ∀ b ∈ W, 0 < b) {n : ℕ}
    (hc : Nat.IsCarmichael n) (hp : ∀ b ∈ W, PrimeTest.StrongMillerRabinPass n (b : ZMod n)) :
    leastPassingCarmichael W hW ≤ n := by
  apply Nat.sInf_le
  exact ⟨hc, hp⟩

/-- If some Carmichael number passes every base in `W`, the infimum is a passing
number and is at most every other one. A finite certificate supplies nonemptiness
directly, so the search proofs only need the two natural infimum lemmas. -/
theorem isLeast_passing_of_witness (W : Finset ℕ) (hW : ∀ b ∈ W, 0 < b)
    (hex : ∃ n : ℕ, Nat.IsCarmichael n ∧ ∀ b ∈ W, PrimeTest.StrongMillerRabinPass n (b : ZMod n)) :
    IsLeast {n : ℕ | Nat.IsCarmichael n ∧ ∀ b ∈ W, PrimeTest.StrongMillerRabinPass n (b : ZMod n)}
      (leastPassingCarmichael W hW) := by
  exact ⟨Nat.sInf_mem hex, fun _ hn ↦ leastPassing_le_of_pass W hW hn.1 hn.2⟩

/-- A certified passing product is the least one if every passing entry in
the bounded Carmichael search is at least as large. Completeness places
the existing least witness in the verified search range. -/
theorem leastPassingCarmichael_eq_of_search (W : Finset ℕ) (hW : ∀ b ∈ W, 0 < b) {n : ℕ}
    (hc : Nat.IsCarmichael n) (hpass : ∀ b ∈ W, PrimeTest.StrongMillerRabinPass n (b : ZMod n))
    (hcheck :
      ∀ m ∈ carmichaelSearch n, (∀ b ∈ W, PrimeTest.StrongMillerRabinPass m (b : ZMod m)) → n ≤ m) :
    leastPassingCarmichael W hW = n := by
  have hm := isLeast_passing_of_witness W hW ⟨n, hc, hpass⟩
  have hle := hm.2 ⟨hc, hpass⟩
  exact le_antisymm hle (hcheck _ (carmichael_mem_search hm.1.1 hle) hm.1.2)

/-- Filter the bounded Carmichael search with the executable strong test
at every requested base. -/
def passingCarmichaelSearch (W : Finset ℕ) (B : ℕ) : List ℕ :=
  let bases := W.sort
  (carmichaelSearch B).filter fun n ↦ bases.all (PrimeTest.strongMillerRabinWithBase n)

/-- The Boolean filter retains exactly the bounded Carmichael numbers passing
every base in the set, by the specification of the executable strong test. -/
theorem mem_passingCarmichaelSearch {W : Finset ℕ} {B n : ℕ} :
    n ∈ passingCarmichaelSearch W B ↔
      Nat.IsCarmichael n ∧ n ≤ B ∧ ∀ b ∈ W, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  simp only [passingCarmichaelSearch, List.mem_filter, mem_carmichaelSearch_iff, List.all_eq_true,
    Finset.mem_sort, PrimeTest.strongMillerRabinWithBase_eq_true_iff_pass, and_assoc]

/-- A singleton passing search at its own bound certifies the least
Carmichael number passing all the requested positive bases. -/
theorem leastPassing_eq_of_search_singleton (W : Finset ℕ) (hW : ∀ b ∈ W, 0 < b) {n : ℕ}
    (hn : passingCarmichaelSearch W n = [n]) : leastPassingCarmichael W hW = n := by
  have hmem : n ∈ passingCarmichaelSearch W n := by
    rw [hn]; exact List.mem_singleton_self n
  obtain ⟨hc, _, hpass⟩ := mem_passingCarmichaelSearch.mp hmem
  apply leastPassingCarmichael_eq_of_search W hW hc hpass
  intro m hm hpassm
  have h :=
    mem_passingCarmichaelSearch.mpr
      ⟨carmichael_of_mem_search hm, (mem_carmichaelSearch_iff.mp hm).2, hpassm⟩
  rw [hn] at h
  exact (List.mem_singleton.mp h).ge

/-- Check that each completion in the first-prime branch either reaches
the claimed minimum or fails one of the requested bases. -/
def checkCarmichaelBranch (W : Finset ℕ) (n p : ℕ) : Bool :=
  let bases := W.sort
  (carmichaelSearchRestrictedBranch n p).all fun m ↦
    decide (n ≤ m) || !(bases.all (PrimeTest.strongMillerRabinWithBase m))

/-- A branch passes the check if each of its entries passing the requested bases
is at least the bound. This lets arithmetic certificates establish the check
without evaluating the search. -/
theorem checkCarmichaelBranch_of_pass {W : Finset ℕ} {n p : ℕ}
    (h :
      ∀ m ∈ carmichaelSearchRestrictedBranch n p,
        W.sort.all (PrimeTest.strongMillerRabinWithBase m) = true → n ≤ m) :
    checkCarmichaelBranch W n p = true := by
  apply List.all_eq_true.mpr
  intro m hm
  change (decide (n ≤ m) || !(W.sort.all (PrimeTest.strongMillerRabinWithBase m))) = true
  by_cases hpass : W.sort.all (PrimeTest.strongMillerRabinWithBase m) = true
  · rw [decide_eq_true (h m hm hpass), Bool.true_or]
  · rw [Bool.eq_false_iff.mpr hpass, Bool.not_false, Bool.or_true]

/-- Certify minimality by checking branches whose first prime has cube
at most the bound and divides none of the bases. Any passing Carmichael
number lies in one of these branches. -/
theorem leastPassing_eq_of_pruned_checks (W : Finset ℕ) (hW : ∀ b ∈ W, 0 < b) {n : ℕ}
    (hc : Nat.IsCarmichael n) (hpass : ∀ b ∈ W, PrimeTest.StrongMillerRabinPass n (b : ZMod n))
    (hcheck :
      ∀ p ∈ Nat.primesLE n.sqrt,
        p ^ 3 ≤ n → (∀ b ∈ W, ¬p ∣ b) → checkCarmichaelBranch W n p = true) :
    leastPassingCarmichael W hW = n := by
  apply leastPassingCarmichael_eq_of_search W hW hc hpass
  intro m hm hpassm
  obtain ⟨p, hp, hbranch⟩ := (mem_carmichaelSearch_iff_branch hc.two_lt.le).mp hm
  have hpprime := Nat.prime_of_mem_primesLE hp
  obtain ⟨hdiv, hcube⟩ := carmichael_branch_dvd_cube hpprime.pos hbranch
  have hbranch' : m ∈ carmichaelSearchRestrictedBranch n p := by
    rwa [restrictedBranch_eq n hpprime.pos]
  obtain ⟨hcm, hmn⟩ := mem_carmichaelSearch_iff.mp hm
  have havoid (b : ℕ) (hb : b ∈ W) : ¬p ∣ b := by
    have hu :=
      PrimeTest.strongMillerRabinPass_isUnit (lt_trans (by decide : 1 < 2) hcm.two_lt) hcm.odd
        (hpassm b hb)
    have hcop := (ZMod.isUnit_iff_coprime b m).mp hu
    exact hpprime.coprime_iff_not_dvd.mp (hcop.symm.coprime_dvd_left hdiv)
  have htest := List.all_eq_true.mp (hcheck p hp (hcube.trans hmn) havoid) m hbranch'
  have hpassb : W.sort.all (PrimeTest.strongMillerRabinWithBase m) = true := by
    apply List.all_eq_true.mpr
    intro b hb
    rw [Finset.mem_sort] at hb
    exact PrimeTest.strongMillerRabinWithBase_eq_true_iff_pass.mpr (hpassm b hb)
  change (decide (n ≤ m) || !(W.sort.all (PrimeTest.strongMillerRabinWithBase m))) = true at htest
  rw [hpassb, Bool.not_true, Bool.or_false] at htest
  exact of_decide_eq_true htest

/-- Independently checked first-prime branches suffice to certify minimality. -/
theorem leastPassing_eq_of_branch_checks (W : Finset ℕ) (hW : ∀ b ∈ W, 0 < b) {n : ℕ}
    (hc : Nat.IsCarmichael n) (hpass : ∀ b ∈ W, PrimeTest.StrongMillerRabinPass n (b : ZMod n))
    (hcheck : ∀ p ∈ Nat.primesLE n.sqrt, checkCarmichaelBranch W n p = true) :
    leastPassingCarmichael W hW = n :=
  leastPassing_eq_of_pruned_checks W hW hc hpass (fun p hp _ _ ↦ hcheck p hp)

end PseudoPrime.PrimeTest.MillerRabin.AGP
