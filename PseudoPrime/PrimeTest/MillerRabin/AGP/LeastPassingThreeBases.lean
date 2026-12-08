/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTest.MillerRabin.AGP.LeastPassingFiveBases
import all PseudoPrime.PrimeTest.MillerRabin.AGP.LeastPassingFiveBases
import all PseudoPrime.PrimeTest.MillerRabin.AGP.CarmichaelSignatureSearch
import all PseudoPrime.PrimeTest.MillerRabin.AGP.CarmichaelConstruction

/-! # Exact Carmichael minima for three and four specified bases -/

namespace PseudoPrime.PrimeTest.MillerRabin.AGP

/-- A first-factor branch is certified if every arithmetic completion below
the bound fails at least one of the selected signature bases. -/
private def threeBaseBranchCheck (p : ℕ) : Bool :=
  (arithmeticSignatureBranch [6, 10, 15] 299736181 p).all
    (fun n ↦ decide (299736181 ≤ n) || !([6, 10, 15].all (PrimeTest.strongMillerRabinWithBase n)))

/-- Transfer a successful arithmetic check to the three-base branch. -/
private theorem threeBaseBranch_of_check {p : ℕ} (hp : p ∈ Nat.primesLE (Nat.sqrt 299736181))
    (ho : Odd p) (hcheck : threeBaseBranchCheck p = true) :
    checkCarmichaelBranch {6, 10, 15} 299736181 p = true := by
  apply checkCarmichaelBranch_of_pass
  intro n hn hpass
  have hpp := Nat.prime_of_mem_primesLE hp
  have hc : Nat.IsCarmichael n :=
    carmichael_of_mem_search
      ((mem_carmichaelSearch_iff_branch (by decide)).mpr
        ⟨p, hp, (restrictedBranch_eq _ hpp.pos) ▸ hn⟩)
  have hbase : [6, 10, 15].all (PrimeTest.strongMillerRabinWithBase n) = true := by
    apply List.all_eq_true.mpr
    intro b hb
    apply List.all_eq_true.mp hpass
    rw [Finset.mem_sort]
    simpa only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert,
      Finset.mem_singleton] using hb
  have hsig :=
    mem_carmichaelSignatureBranch [6, 10, 15] hp (by decide) hn
      (fun b hb ↦ List.all_eq_true.mp hbase b hb)
  have hf := mem_arithmeticSignatureBranch [6, 10, 15] hpp hc ho hsig
  have htest := List.all_eq_true.mp hcheck n hf
  rw [hbase, Bool.not_true, Bool.or_false] at htest
  exact of_decide_eq_true htest

/-- Check a range of possible first factors, skipping nonprimes and those
dividing at least one of the bases 6, 10 and 15. -/
private def threeBaseRangeCheck (a len : ℕ) : Bool :=
  (List.range' a len).all (fun p ↦ if p.Prime ∧ 5 < p then threeBaseBranchCheck p else true)

/-- Certificate for first factors in the half-open interval [0, 10). -/
private theorem threeBaseRange0 : threeBaseRangeCheck 0 10 = true := by decide +kernel

/-- Certificate for first factors in the half-open interval [10, 20). -/
private theorem threeBaseRange1 : threeBaseRangeCheck 10 10 = true := by decide +kernel

/-- Certificate for first factors in the half-open interval [20, 35). -/
private theorem threeBaseRange2 : threeBaseRangeCheck 20 15 = true := by decide +kernel

/-- Certificate for first factors in the half-open interval [35, 60). -/
private theorem threeBaseRange3 : threeBaseRangeCheck 35 25 = true := by decide +kernel

/-- Certificate for first factors in the half-open interval [60, 100). -/
private theorem threeBaseRange4 : threeBaseRangeCheck 60 40 = true := by decide +kernel

/-- Certificate for first factors in the half-open interval [100, 170). -/
private theorem threeBaseRange5 : threeBaseRangeCheck 100 70 = true := by decide +kernel

/-- Certificate for first factors in the half-open interval [170, 270). -/
private theorem threeBaseRange6 : threeBaseRangeCheck 170 100 = true := by decide +kernel

/-- Certificate for first factors in the half-open interval [270, 430). -/
private theorem threeBaseRange7 : threeBaseRangeCheck 270 160 = true := by decide +kernel

/-- Certificate for first factors in the half-open interval [430, 550). -/
private theorem threeBaseRange8 : threeBaseRangeCheck 430 120 = true := by decide +kernel

/-- Certificate for first factors in the half-open interval [550, 670). -/
private theorem threeBaseRange9 : threeBaseRangeCheck 550 120 = true := by decide +kernel

/-- The range certificates cover every possible first factor below 670. -/
private theorem threeBaseRange_all : threeBaseRangeCheck 0 670 = true := by
  have he :
    List.range' 0 670 =
      List.range' 0 10 ++ List.range' 10 10 ++ List.range' 20 15 ++ List.range' 35 25 ++
        List.range' 60 40 ++
        List.range' 100 70 ++
        List.range' 170 100 ++
        List.range' 270 160 ++
        List.range' 430 120 ++
        List.range' 550 120 := by
    decide +kernel
  unfold threeBaseRangeCheck
  rw [he]
  simp only [List.all_append, ← threeBaseRangeCheck.eq_def, threeBaseRange0, threeBaseRange1,
    threeBaseRange2, threeBaseRange3, threeBaseRange4, threeBaseRange5, threeBaseRange6,
    threeBaseRange7, threeBaseRange8, threeBaseRange9, Bool.and_self]

/-- Every base in the four-base set is a strong probable-prime base
for the explicit Carmichael number 299736181. -/
private theorem passes_299736181 :
    ∀ b ∈ ({6, 10, 15, 83} : Finset ℕ),
      PrimeTest.StrongMillerRabinPass 299736181 (b : ZMod 299736181) := by
  intro b hb
  exact
    PrimeTest.strongMillerRabinWithBase_eq_true_iff_pass.mp
      ((by decide +kernel :
          ∀ a ∈ ({6, 10, 15, 83} : Finset ℕ),
            PrimeTest.strongMillerRabinWithBase 299736181 a = true)
        b hb)

/-- The least Carmichael number passing bases 6, 10 and 15 is 299736181.
The arithmetic branch certificates exhaust all smaller candidates. -/
public theorem leastPassingCarmichael_three_eq :
    leastPassingCarmichael {6, 10, 15} (by decide) = 299736181 := by
  apply leastPassing_eq_of_pruned_checks _ _ carmichael_299736181
  · exact fun b hb ↦
      passes_299736181 b
        (by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb ⊢
          exact hb.elim Or.inl (fun h ↦ Or.inr (h.elim Or.inl (fun h₁ ↦ Or.inr (Or.inl h₁)))))
  intro p hp hcube havoid
  have hpp := Nat.prime_of_mem_primesLE hp
  have hhi : p < 670 := by
    by_contra! h
    exact (by decide : 299736181 < (670 : ℕ) ^ 3).not_ge ((Nat.pow_le_pow_left h 3).trans hcube)
  have hlo : 5 < p := by
    by_contra! h
    have hsmall : ∀ k : Fin 6, k.val.Prime → (k.val ∣ 6 ∨ k.val ∣ 10) := by decide +kernel
    exact (hsmall ⟨p, Nat.lt_succ_of_le h⟩ hpp).elim (havoid 6 (by decide)) (havoid 10 (by decide))
  have hpR : p ∈ List.range' 0 670 :=
    List.mem_range'_1.mpr ⟨Nat.zero_le _, by simpa only [Nat.zero_add] using hhi⟩
  have ht := List.all_eq_true.mp threeBaseRange_all p hpR
  rw [ite_eq_left ⟨hpp, hlo⟩] at ht
  exact threeBaseBranch_of_check hp (hpp.odd_of_ne_two (by linarith only [hlo])) ht

/-- Adding base 83 to 6, 10 and 15 retains the same minimum because
the three-base minimum also passes 83. -/
public theorem leastPassingCarmichael_four_eq :
    leastPassingCarmichael {6, 10, 15, 83} (by decide) = 299736181 := by
  let W : Finset ℕ := {6, 10, 15, 83}
  have hm := (isLeast_passingCarmichael W (by decide)).1
  have hle :=
    (isLeast_passingCarmichael ({6, 10, 15} : Finset ℕ) (by decide)).2
      ⟨hm.1, fun b hb ↦
        hm.2 b
          (by
            simp only [W, Finset.mem_insert, Finset.mem_singleton] at hb ⊢
            exact hb.elim Or.inl (fun h ↦ Or.inr (h.elim Or.inl (fun h₁ ↦ Or.inr (Or.inl h₁)))))⟩
  rw [leastPassingCarmichael_three_eq] at hle
  exact le_antisymm leastPassingCarmichael_le_299736181 hle

end PseudoPrime.PrimeTest.MillerRabin.AGP
