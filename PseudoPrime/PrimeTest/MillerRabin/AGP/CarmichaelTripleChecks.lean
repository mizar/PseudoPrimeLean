/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import all PseudoPrime.PrimeTest.MillerRabin.AGP.CarmichaelTripleSearch
import all PseudoPrime.PrimeTest.MillerRabin.AGP.CarmichaelConstruction
public import PseudoPrime.PrimeTest.MillerRabin.AGP.LeastPassingCarmichael
import Mathlib.Tactic.NormNum.Prime

/-! # Closed checks for three-factor Carmichael branches -/

namespace PseudoPrime.PrimeTest.MillerRabin.AGP

/-- The quotient scan for the branch at 239 yields these nine pairs. -/
private theorem pairs239_eq : carmichaelTriplePairs 239 3215031751 =
    {(409, 3911), (1191, 10949), (953, 7855), (613, 4727), (953, 6903),
      (1191, 6189), (341, 1599), (1667, 6427), (1429, 1667)} := by
  decide +kernel

attribute [local irreducible] carmichaelTriplePairs

/-- Trial divisors for composite entries in the branch at 239. -/
private def trial239 : List ℕ := [3, 5, 11, 29]

/-- None of the trial divisors can be a proper divisor of a prime. -/
private theorem has_trial239_false {m : ℕ} (hm : m.Prime) :
    trial239.any (fun d ↦ d < m && m % d == 0) = false := by
  cases he : trial239.any (fun d ↦ d < m && m % d == 0)
  · rfl
  · obtain ⟨d, hd, ht⟩ := List.any_eq_true.mp he
    have hne : d ≠ 1 := of_decide_eq_true
      (List.all_eq_true.mp (by decide : trial239.all (fun x ↦ decide (x ≠ 1)) = true) d hd)
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht
    exact ((hm.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero ht.2)).elim hne ht.1.ne).elim

/-- The verified list of candidate pairs for the branch at 239. -/
private def candidates239 : List (ℕ × ℕ) :=
  [(409, 3911), (1191, 10949), (953, 7855), (613, 4727), (953, 6903),
    (1191, 6189), (341, 1599), (1667, 6427), (1429, 1667)]

/-- Every pair in the branch at 239 has a composite factor or fails a requested base. -/
private theorem rejects239 : candidates239.all
    (fun (q, s) ↦
      trial239.any (fun d ↦ d < q && q % d == 0) ||
      trial239.any (fun d ↦ d < s && s % d == 0) ||
        !([6, 10, 15, 47, 83].all (PrimeTest.strongMillerRabinWithBase (239 * q * s)))) = true := by
  decide +kernel

/-- The branch at 239 passes the five-base check because every candidate is rejected. -/
public theorem check_carmichael_branch_239 :
    checkCarmichaelBranch {6, 10, 15, 47, 83} 3215031751 239 = true := by
  apply checkCarmichaelBranch_of_pass
  intro n hn hpass
  rw [restrictedBranch_eq _ (by decide : 0 < 239)] at hn
  have hp : 239 ∈ Nat.primesLE (Nat.sqrt 3215031751) :=
    Nat.mem_primesLE.mpr ⟨Nat.le_sqrt'.mpr (by decide), by norm_num only⟩
  obtain ⟨q, s, hmem, hq, hs, rfl⟩ :=
    carmichael_branch_mem_triplePairs hp (by decide) (by decide) hn
  have hlist : (q, s) ∈ candidates239 := by
    rw [pairs239_eq] at hmem
    simpa only [candidates239, List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert,
      Finset.mem_singleton] using hmem
  have h := List.all_eq_true.mp rejects239 (q, s) hlist
  have hpass' : [6, 10, 15, 47, 83].all
      (PrimeTest.strongMillerRabinWithBase (239 * q * s)) = true := by
    apply List.all_eq_true.mpr
    intro b hb
    apply List.all_eq_true.mp hpass b
    rw [Finset.mem_sort]
    simpa only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
      using hb
  change (trial239.any (fun d ↦ d < q && q % d == 0) ||
    trial239.any (fun d ↦ d < s && s % d == 0) || !_) = true at h
  rw [has_trial239_false hq, has_trial239_false hs, hpass'] at h
  exact (Bool.noConfusion h)

end PseudoPrime.PrimeTest.MillerRabin.AGP
