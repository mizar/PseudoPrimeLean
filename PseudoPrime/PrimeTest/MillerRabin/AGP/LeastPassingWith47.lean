/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.PrimeTest.MillerRabin.AGP.FiniteBaseExamples
public import PseudoPrime.PrimeTest.MillerRabin.AGP.LeastPassingFiveBases
import all PseudoPrime.PrimeTest.MillerRabin.AGP.LeastPassingFiveBases
import all PseudoPrime.PrimeTest.MillerRabin.AGP.CarmichaelSignatureSearch
import all PseudoPrime.PrimeTest.MillerRabin.AGP.CarmichaelConstruction
import PseudoPrime.PrimeTest.MillerRabin.AGP.CarmichaelHighBranches

/-! # Exact Carmichael minimum for bases 6, 10, 15 and 47 -/

namespace PseudoPrime.PrimeTest.MillerRabin.AGP

/-- A first-factor branch is certified if every arithmetic completion below
the bound fails at least one of the selected signature bases. -/
private def fourWith47BranchCheck (p : ℕ) : Bool :=
  (arithmeticSignatureBranch [6, 10, 15, 47] 3215031751 p).all
    (fun n ↦
      decide (3215031751 ≤ n) || !([6, 10, 15, 47].all (PrimeTest.strongMillerRabinWithBase n)))

/-- Transfer a successful arithmetic check to the four-base branch. -/
private theorem fourWith47Branch_of_check {p : ℕ} (hp : p ∈ Nat.primesLE (Nat.sqrt 3215031751))
    (ho : Odd p) (hcheck : fourWith47BranchCheck p = true) :
    checkCarmichaelBranch {6, 10, 15, 47} 3215031751 p = true := by
  apply checkCarmichaelBranch_of_pass
  intro n hn hpass
  have hpp := Nat.prime_of_mem_primesLE hp
  have hc : Nat.IsCarmichael n :=
    carmichael_of_mem_search
      ((mem_carmichaelSearch_iff_branch (by decide)).mpr
        ⟨p, hp, (restrictedBranch_eq _ hpp.pos) ▸ hn⟩)
  have hbase : [6, 10, 15, 47].all (PrimeTest.strongMillerRabinWithBase n) = true := by
    apply List.all_eq_true.mpr
    intro b hb
    apply List.all_eq_true.mp hpass
    rw [Finset.mem_sort]
    simpa only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert,
      Finset.mem_singleton] using hb
  have hsig :=
    mem_carmichaelSignatureBranch [6, 10, 15, 47] hp (by decide) hn
      (fun b hb ↦ List.all_eq_true.mp hbase b hb)
  have hf := mem_arithmeticSignatureBranch [6, 10, 15, 47] hpp hc ho hsig
  have htest := List.all_eq_true.mp hcheck n hf
  rw [hbase, Bool.not_true, Bool.or_false] at htest
  exact of_decide_eq_true htest

/-- Check the first factors in a finite interval. Nonprimes and primes
dividing the product of the tested bases are skipped. -/
private def fourWith47RangeCheck (a len : ℕ) : Bool :=
  (List.range' a len).all
    (fun p ↦ if p.Prime ∧ 5 < p ∧ p ≠ 47 then fourWith47BranchCheck p else true)

/-- Certificate for first factors in the half-open interval [0, 10). -/
private theorem fourWith47Range0 : fourWith47RangeCheck 0 10 = true := by decide +kernel

/-- Certificate for first factors in the half-open interval [10, 20). -/
private theorem fourWith47Range1 : fourWith47RangeCheck 10 10 = true := by decide +kernel

/-- Certificate for first factors in the half-open interval [20, 35). -/
private theorem fourWith47Range2 : fourWith47RangeCheck 20 15 = true := by decide +kernel

/-- Certificate for first factors in the half-open interval [35, 60). -/
private theorem fourWith47Range3 : fourWith47RangeCheck 35 25 = true := by decide +kernel

/-- Certificate for first factors in the half-open interval [60, 90). -/
private theorem fourWith47Range4 : fourWith47RangeCheck 60 30 = true := by decide +kernel

/-- Certificate for first factors in the half-open interval [90, 130). -/
private theorem fourWith47Range5 : fourWith47RangeCheck 90 40 = true := by decide +kernel

/-- Certificate for first factors in the half-open interval [130, 180). -/
private theorem fourWith47Range6 : fourWith47RangeCheck 130 50 = true := by decide +kernel

/-- Certificate for first factors in the half-open interval [180, 240). -/
private theorem fourWith47Range7 : fourWith47RangeCheck 180 60 = true := by decide +kernel

/-- Certificate for first factors in the half-open interval [240, 320). -/
private theorem fourWith47Range8 : fourWith47RangeCheck 240 80 = true := by decide +kernel

/-- Certificate for first factors in the half-open interval [320, 420). -/
private theorem fourWith47Range9 : fourWith47RangeCheck 320 100 = true := by decide +kernel

/-- Certificate for first factors in the half-open interval [420, 540). -/
private theorem fourWith47Range10 : fourWith47RangeCheck 420 120 = true := by decide +kernel

/-- Certificate for first factors in the half-open interval [540, 670). -/
private theorem fourWith47Range11 : fourWith47RangeCheck 540 130 = true := by decide +kernel

/-- Certificate for first factors in the half-open interval [670, 820). -/
private theorem fourWith47Range12 : fourWith47RangeCheck 670 150 = true := by decide +kernel

/-- Certificate for first factors in the half-open interval [820, 1000). -/
private theorem fourWith47Range13 : fourWith47RangeCheck 820 180 = true := by decide +kernel

/-- Certificate for first factors in the half-open interval [1000, 1201). -/
private theorem fourWith47Range14 : fourWith47RangeCheck 1000 201 = true := by decide +kernel

/-- The arithmetic certificates cover the first factors below 1201. -/
private theorem fourWith47Range_all : fourWith47RangeCheck 0 1201 = true := by
  have he :
    List.range' 0 1201 =
      List.range' 0 10 ++ List.range' 10 10 ++ List.range' 20 15 ++ List.range' 35 25 ++
        List.range' 60 30 ++
        List.range' 90 40 ++
        List.range' 130 50 ++
        List.range' 180 60 ++
        List.range' 240 80 ++
        List.range' 320 100 ++
        List.range' 420 120 ++
        List.range' 540 130 ++
        List.range' 670 150 ++
        List.range' 820 180 ++
        List.range' 1000 201 := by
    decide +kernel
  unfold fourWith47RangeCheck
  rw [he]
  simp only [List.all_append, ← fourWith47RangeCheck.eq_def, fourWith47Range0, fourWith47Range1,
    fourWith47Range2, fourWith47Range3, fourWith47Range4, fourWith47Range5, fourWith47Range6,
    fourWith47Range7, fourWith47Range8, fourWith47Range9, fourWith47Range10, fourWith47Range11,
    fourWith47Range12, fourWith47Range13, fourWith47Range14, Bool.and_self]

/-- The least Carmichael number passing bases 6, 10, 15 and 47 is 3215031751.
Arithmetic search certifies the first factors below 1201, and the existing
Korselt certificate excludes larger first factors. -/
public theorem leastPassingCarmichael_with47_eq :
    leastPassingCarmichael {6, 10, 15, 47} (by decide) = 3215031751 := by
  apply leastPassing_eq_of_pruned_checks _ _ six_ten_fifteen_witness.1
  · intro b hb
    have h :
      ∀ a ∈ ({6, 10, 15, 47} : Finset ℕ),
        PrimeTest.strongMillerRabinWithBase 3215031751 a = true := by
      decide +kernel
    exact PrimeTest.strongMillerRabinWithBase_eq_true_iff_pass.mp (h b hb)
  intro p hp _ havoid
  by_cases hhigh : 1201 ≤ p
  · exact check_carmichael_high_branch hhigh hp
  have hpp := Nat.prime_of_mem_primesLE hp
  have hlo : 5 < p := by
    by_contra! h
    have hsmall : ∀ k : Fin 6, k.val.Prime → (k.val ∣ 6 ∨ k.val ∣ 10) := by decide +kernel
    exact (hsmall ⟨p, Nat.lt_succ_of_le h⟩ hpp).elim (havoid 6 (by decide)) (havoid 10 (by decide))
  have h47 : p ≠ 47 := fun he ↦ havoid 47 (by decide) (he ▸ dvd_rfl)
  have hpR : p ∈ List.range' 0 1201 :=
    List.mem_range'_1.mpr ⟨Nat.zero_le _, by simpa only [Nat.zero_add] using lt_of_not_ge hhigh⟩
  have ht := List.all_eq_true.mp fourWith47Range_all p hpR
  rw [ite_eq_left ⟨hpp, hlo, h47⟩] at ht
  exact fourWith47Branch_of_check hp (hpp.odd_of_ne_two (by linarith only [hlo])) ht

/-- Base 83 is redundant for the minimum when 6, 10, 15 and 47
are already tested. Both bounded certificates give the same minimum. -/
public theorem leastPassingCarmichael_drop83_eq :
    leastPassingCarmichael {6, 10, 15, 47} (by decide) =
      leastPassingCarmichael {6, 10, 15, 47, 83} (by decide) := by
  rw [leastPassingCarmichael_with47_eq, leastPassingCarmichael_eq_3215031751]

end PseudoPrime.PrimeTest.MillerRabin.AGP
