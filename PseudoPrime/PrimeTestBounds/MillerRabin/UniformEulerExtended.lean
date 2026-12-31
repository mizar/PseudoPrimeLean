/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSixPoleEulerPrefix1000
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSixPoleEulerBuckets
import PseudoPrime.PrimeTestBounds.MillerRabin.PrincipalLog
import PseudoPrime.PrimeTestBounds.MillerRabin.TablePrime

/-! # Euler atoms for the full support through cutoff 97 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Additional prime-power atoms above the existing cutoff 1000.
Only their logarithm upper bounds enter the principal upper estimates. -/
@[expose]
public def uniformEulerTail : List (ℕ × RefinedEulerAtom) :=
  [(1009, ⟨1009, 1, 6916714 / 1000000, 6916717 / 1000000, 0⟩),
    (1013, ⟨1013, 1, 6920670 / 1000000, 6920673 / 1000000, 0⟩),
    (1019, ⟨1019, 1, 6926576 / 1000000, 6926579 / 1000000, 0⟩),
    (1021, ⟨1021, 1, 6928536 / 1000000, 6928539 / 1000000, 0⟩),
    (1024, ⟨2, 10, 693146 / 1000000, 693149 / 1000000, 0⟩),
    (1031, ⟨1031, 1, 6938283 / 1000000, 6938286 / 1000000, 0⟩),
    (1033, ⟨1033, 1, 6940221 / 1000000, 6940224 / 1000000, 0⟩),
    (1039, ⟨1039, 1, 6946012 / 1000000, 6946015 / 1000000, 0⟩),
    (1049, ⟨1049, 1, 6955591 / 1000000, 6955594 / 1000000, 0⟩),
    (1051, ⟨1051, 1, 6957496 / 1000000, 6957499 / 1000000, 0⟩),
    (1061, ⟨1061, 1, 6966966 / 1000000, 6966969 / 1000000, 0⟩),
    (1063, ⟨1063, 1, 6968849 / 1000000, 6968852 / 1000000, 0⟩),
    (1069, ⟨1069, 1, 6974477 / 1000000, 6974480 / 1000000, 0⟩),
    (1087, ⟨1087, 1, 6991175 / 1000000, 6991178 / 1000000, 0⟩),
    (1091, ⟨1091, 1, 6994848 / 1000000, 6994851 / 1000000, 0⟩),
    (1093, ⟨1093, 1, 6996680 / 1000000, 6996683 / 1000000, 0⟩),
    (1097, ⟨1097, 1, 7000333 / 1000000, 7000336 / 1000000, 0⟩),
    (1103, ⟨1103, 1, 7005788 / 1000000, 7005791 / 1000000, 0⟩),
    (1109, ⟨1109, 1, 7011212 / 1000000, 7011215 / 1000000, 0⟩),
    (1117, ⟨1117, 1, 7018400 / 1000000, 7018403 / 1000000, 0⟩),
    (1123, ⟨1123, 1, 7023757 / 1000000, 7023760 / 1000000, 0⟩),
    (1129, ⟨1129, 1, 7029086 / 1000000, 7029089 / 1000000, 0⟩),
    (1151, ⟨1151, 1, 7048385 / 1000000, 7048388 / 1000000, 0⟩),
    (1153, ⟨1153, 1, 7050121 / 1000000, 7050124 / 1000000, 0⟩),
    (1163, ⟨1163, 1, 7058757 / 1000000, 7058760 / 1000000, 0⟩),
    (1171, ⟨1171, 1, 7065612 / 1000000, 7065615 / 1000000, 0⟩),
    (1181, ⟨1181, 1, 7074115 / 1000000, 7074118 / 1000000, 0⟩),
    (1187, ⟨1187, 1, 7079183 / 1000000, 7079186 / 1000000, 0⟩),
    (1193, ⟨1193, 1, 7084225 / 1000000, 7084228 / 1000000, 0⟩),
    (1201, ⟨1201, 1, 7090908 / 1000000, 7090911 / 1000000, 0⟩),
    (1213, ⟨1213, 1, 7100850 / 1000000, 7100853 / 1000000, 0⟩),
    (1217, ⟨1217, 1, 7104143 / 1000000, 7104146 / 1000000, 0⟩),
    (1223, ⟨1223, 1, 7109061 / 1000000, 7109064 / 1000000, 0⟩),
    (1229, ⟨1229, 1, 7113955 / 1000000, 7113958 / 1000000, 0⟩),
    (1231, ⟨1231, 1, 7115581 / 1000000, 7115584 / 1000000, 0⟩),
    (1237, ⟨1237, 1, 7120443 / 1000000, 7120446 / 1000000, 0⟩),
    (1249, ⟨1249, 1, 7130097 / 1000000, 7130100 / 1000000, 0⟩),
    (1259, ⟨1259, 1, 7138072 / 1000000, 7138075 / 1000000, 0⟩),
    (1277, ⟨1277, 1, 7152267 / 1000000, 7152270 / 1000000, 0⟩),
    (1279, ⟨1279, 1, 7153832 / 1000000, 7153835 / 1000000, 0⟩),
    (1283, ⟨1283, 1, 7156955 / 1000000, 7156958 / 1000000, 0⟩),
    (1289, ⟨1289, 1, 7161621 / 1000000, 7161624 / 1000000, 0⟩),
    (1291, ⟨1291, 1, 7163171 / 1000000, 7163174 / 1000000, 0⟩),
    (1297, ⟨1297, 1, 7167808 / 1000000, 7167811 / 1000000, 0⟩),
    (1301, ⟨1301, 1, 7170887 / 1000000, 7170890 / 1000000, 0⟩),
    (1303, ⟨1303, 1, 7172423 / 1000000, 7172426 / 1000000, 0⟩),
    (1307, ⟨1307, 1, 7175488 / 1000000, 7175491 / 1000000, 0⟩),
    (1319, ⟨1319, 1, 7184628 / 1000000, 7184631 / 1000000, 0⟩),
    (1321, ⟨1321, 1, 7186143 / 1000000, 7186146 / 1000000, 0⟩),
    (1327, ⟨1327, 1, 7190675 / 1000000, 7190678 / 1000000, 0⟩),
    (1331, ⟨11, 3, 2397894 / 1000000, 2397897 / 1000000, 0⟩)]

/-- Reuse the certified first thousand indices and extend their lookup to 1358. -/
@[expose]
public def uniformEulerAtom (n : ℕ) : RefinedEulerAtom :=
  if n ≤ 1000 then refinedEulerData n else refinedEulerLookup uniformEulerTail n default

/-- Each of the six consecutive groups of 64 candidate indices contributes
all prime powers through 1358. The last group is clipped at the cutoff. -/
private theorem tail_slice (i : Fin 6) :
    ∀ j : Fin 64,
      1001 + (j.val + 64 * i.val) ≤ 1358 →
        IsPrimePow (1001 + (j.val + 64 * i.val)) →
        1001 + (j.val + 64 * i.val) ∈ uniformEulerTail.map Prod.fst := by
  fin_cases i <;> decide +kernel

/-- Quotient and remainder select the group and position of any prime
power in the uncovered interval, proving the key list is complete. -/
private theorem tail_keys {n : ℕ} (hn : n ∈ Finset.Ioc 1000 1358) (hp : IsPrimePow n) :
    n ∈ uniformEulerTail.map Prod.fst := by
  obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp hn
  have hi : (n - 1001) / 64 < 6 :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < 64)).mpr
      ((Nat.sub_le_sub_right hu 1001).trans_lt (by decide))
  have h := tail_slice ⟨_, hi⟩ ⟨_, Nat.mod_lt (n - 1001) (by decide : 0 < 64)⟩
  dsimp only at h
  rw [Nat.mod_add_div, Nat.add_sub_of_le (show 1001 ≤ n from hl)] at h
  exact h hu hp

/-- Each key selects at most one atom. This permits checking each row
directly, without repeating the search for its own key. -/
private theorem tail_nodup : (uniformEulerTail.map Prod.fst).Nodup := by decide +kernel

/-- Check all 51 atoms at their own keys. The shorter logarithm test
agrees with the original test, including the fallback to 24 terms. -/
private theorem tail_rows :
    (uniformEulerTail.all fun row ↦ refinedEulerAtomCheck 24 row.1 row.2) = true := by
  simp only [refinedEulerAtomCheck, ← principal_log_eq (10 ^ 6), decide_prime_table]
  decide +kernel

/-- Each tail prime power through 1358 has a valid numerical row. -/
private theorem tail_checked :
    ∀ n ∈ Finset.Ioc 1000 1358,
      IsPrimePow n →
        refinedEulerAtomCheck 24 n (refinedEulerLookup uniformEulerTail n default) = true := by
  intro n hn hp
  exact
    refined_euler_direct_check uniformEulerTail
      (fun k ↦ refinedEulerLookup uniformEulerTail k default) (List.all_eq_true.mp tail_rows)
      (fun _ hr ↦ refined_euler_lookup_mem tail_nodup hr _)
      (List.mem_toFinset.mpr (tail_keys hn hp))

/-- A prime-power index covered by the extended support has a certified atom. -/
public theorem uniform_euler_atom_check {n : ℕ} (hn : n ∈ Finset.Ioc 0 1358) (hp : IsPrimePow n) :
    refinedEulerAtomCheck 24 n (uniformEulerAtom n) = true := by
  by_cases h : n ≤ 1000
  · rw [uniformEulerAtom, ite_eq_left h]
    exact
      refined_euler_prefix_check n
        (refined_euler_checked_support n (Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hn).1, h⟩) hp) hp
  · rw [uniformEulerAtom, ite_eq_right h]
    exact tail_checked n (Finset.mem_Ioc.mpr ⟨lt_of_not_ge h, (Finset.mem_Ioc.mp hn).2⟩) hp

end PseudoPrime.PrimeTestBounds.MillerRabin
