/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSixPoleEulerPrefix1000
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSixPoleEulerPrefix1000

/-! # Scalar checks and sums over the certified Euler buckets -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Run a row checker over one certified bucket. The result is independent of
the indexed lookup used by the analytic interface. -/
def refinedEulerBucketCheck (check : ℕ → RefinedEulerAtom → Bool) (i : Fin 16) : Bool :=
  (refinedEulerBucket i).all (fun row ↦ check row.1 row.2)

/-- If an additional check succeeds for every bucket, it succeeds for each keyed
row. The checked key lookup recovers the same atom. -/
theorem refined_euler_check_of_buckets {check : ℕ → RefinedEulerAtom → Bool}
    (hc : ∀ i : Fin 16, refinedEulerBucketCheck check i = true) {n : ℕ}
    (hn : n ∈ refinedEulerPrefixSet) : check n (refinedEulerData n) = true := by
  obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hn)
  obtain ⟨i, hi, _, _⟩ := row_bucket hrow
  rw [row_lookup row hrow]
  exact List.all_eq_true.mp (hc i) row hi

/-- Sum a rational contribution directly over one bucket of certified Euler atoms. -/
def refinedEulerBucketSum (raw : RefinedEulerAtom → ℚ) (i : Fin 16) : ℚ :=
  ((refinedEulerBucket i).map (fun row ↦ raw row.2)).sum

/-- The direct sum over a concatenation agrees with the sum of its bucket totals. -/
private theorem bucket_sum_flatMap (raw : RefinedEulerAtom → ℚ) (indices : List (Fin 16)) :
    ((indices.flatMap refinedEulerBucket).map (fun row ↦ raw row.2)).sum =
      (indices.map (refinedEulerBucketSum raw)).sum := by
  induction indices with
  | nil => rfl
  | cons i indices ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      refinedEulerBucketSum, ih]

/-- An indexed contribution that reduces to its raw atom form on prime powers
has the same sum as the sixteen direct bucket sums. -/
theorem refined_euler_sum_of_buckets (f : ℕ → RefinedEulerAtom → ℚ) (raw : RefinedEulerAtom → ℚ)
    (he : ∀ n r, IsPrimePow n → f n r = raw r) :
    (∑ n ∈ refinedEulerPrefixSet, f n (refinedEulerData n)) =
      ((List.finRange 16).map (refinedEulerBucketSum raw)).sum := by
  have hd : (refinedEulerRows.map Prod.fst).Nodup :=
    (List.isChain_iff_pairwise.mp prefix_keys_chain).imp ne_of_lt
  rw [← bucket_sum_flatMap, ← refinedEulerRows, refinedEulerPrefixSet, List.sum_toFinset _ hd,
    List.map_map]
  congr 1
  apply List.map_congr_left
  intro row hrow
  obtain ⟨i, hi, _, _⟩ := row_bucket hrow
  change f row.1 (refinedEulerData row.1) = raw row.2
  rw [row_lookup row hrow]
  exact he _ _ (refined_euler_checked_prime_pow (List.all_eq_true.mp (bucket_check i) row hi))

/-- Check completeness on each of the 64 indices of a bucket through 1000. -/
private theorem bucket_prime_power_complete (i : Fin 16) :
    ∀ j : Fin 64,
      i.val * 64 + j.val ≤ 1000 →
        IsPrimePow (i.val * 64 + j.val) →
        i.val * 64 + j.val ∈ (refinedEulerBucket i).map Prod.fst := by
  fin_cases i <;> decide +kernel

/-- Every prime power up to 1000 occurs in its certified bucket and thus in the
indexed support. The quotient and remainder identify the checked position. -/
theorem refined_euler_checked_support :
    ∀ n ∈ Finset.Ioc 0 1000, IsPrimePow n → n ∈ refinedEulerPrefixSet := by
  intro n hn hp
  have hlim := (Finset.mem_Ioc.mp hn).2
  have hi : n / 64 < 16 :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < 64)).mpr (hlim.trans_lt (by decide))
  let i : Fin 16 := ⟨n / 64, hi⟩
  let j : Fin 64 := ⟨n % 64, Nat.mod_lt _ (by decide)⟩
  have hidx : i.val * 64 + j.val = n := by
    change (n / 64) * 64 + n % 64 = n
    rw [Nat.add_comm, Nat.mod_add_div']
  have hm := bucket_prime_power_complete i j (hidx.symm ▸ hlim) (hidx.symm ▸ hp)
  rw [hidx] at hm
  obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hm
  exact
    List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨row, List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hrow⟩, rfl⟩)

/-- All stored indices lie in the interval from one through 1000. The row
certificate supplies positivity and the bucket key check supplies the upper bound. -/
theorem refined_euler_checked_subset : refinedEulerPrefixSet ⊆ Finset.Ioc 0 1000 := by
  intro n hn
  obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hn)
  obtain ⟨i, hi, _, hle⟩ := row_bucket hrow
  have hp := refined_euler_checked_prime_pow (List.all_eq_true.mp (bucket_check i) row hi)
  exact Finset.mem_Ioc.mpr ⟨hp.pos, hle⟩

/-- Substituting certified scalar totals into the common indexed sum lets
callers check a comparison over just sixteen rational values. -/
theorem refined_euler_sum_eq_totals (f : ℕ → RefinedEulerAtom → ℚ) (raw : RefinedEulerAtom → ℚ)
    (he : ∀ n r, IsPrimePow n → f n r = raw r) (totals : Fin 16 → ℚ)
    (ht : ∀ i, refinedEulerBucketSum raw i = totals i) :
    (∑ n ∈ refinedEulerPrefixSet, f n (refinedEulerData n)) =
      ((List.finRange 16).map totals).sum := by
  rw [refined_euler_sum_of_buckets f raw he]
  rw [List.map_congr_left (fun i _ ↦ ht i)]

end PseudoPrime.PrimeTestBounds.MillerRabin
