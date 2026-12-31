/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.PrincipalUpperCertificate
public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformEulerExtended
public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPrincipalUpperRows
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSixPoleEulerBuckets
import all PseudoPrime.PrimeTestBounds.MillerRabin.PrincipalRowSelection

/-! # Upper bounds on principal sums using the extended Euler table -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The selected certificate at an index, with zero weight when no row is present. -/
def upperRowAt {s w : ℕ} (X : ℕ) (rows : List (UpperRow s w)) (n : ℕ) : UpperRow s w :=
  (rows.find? (fun r ↦ r.index == n)).getD ⟨X, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- The rational upper weight from the selected certificate. -/
def upperWeightAt {s w : ℕ} (X : ℕ) (rows : List (UpperRow s w)) (n : ℕ) : ℚ :=
  ((upperRowAt X rows n).weight : ℚ) / w

/-- For a positive cutoff and b ≤ 1358, bound the segment by the certified rational
sum. Each prime power selects a checked row at the same cutoff and index. Multiply its
weight bound by the Euler upper endpoint. Other indices contribute zero. -/
theorem principalSegment_lookup_le {s w : ℕ} {X a b : ℕ} {F : ℚ} (hX : 0 < X) (hB : b ≤ 1358)
    (rows : List (UpperRow s w)) (hc : rows.all UpperRow.check = true)
    (hr :
      ∀ n ∈ Finset.Ioc a b,
        IsPrimePow n →
          upperRowAt X rows n ∈ rows ∧
            (upperRowAt X rows n).index = n ∧ (upperRowAt X rows n).cut = X)
    (hu :
      (∑ n ∈ Finset.Ioc a b, quarterPsiUpper n (uniformEulerAtom n) * upperWeightAt X rows n : ℚ) ≤
        F) :
    principalSegment X a b ≤ (F : ℝ) := by
  apply le_trans _ (Rat.cast_le.mpr hu)
  rw [Rat.cast_sum]
  apply Finset.sum_le_sum
  intro n hn
  have ht := Nat.zero_lt_of_lt (Finset.mem_Ioc.mp hn).1
  rw [Rat.cast_mul, refined_principal_summand_eq (Nat.cast_pos.mpr hX) ht.ne']
  by_cases hp : IsPrimePow n
  · obtain ⟨hm, hi, hx⟩ := hr n hn hp
    have hw := (upperRowAt X rows n).sound (List.all_eq_true.mp hc _ hm)
    rw [hi, hx] at hw
    have hc' :=
      quarter_psi_row_upper (n := n) (r := uniformEulerAtom n)
        (uniform_euler_atom_check (Finset.mem_Ioc.mpr ⟨ht, (Finset.mem_Ioc.mp hn).2.trans hB⟩))
    have hw' : refinedScaledWeight X n ≤ (upperWeightAt X rows n : ℝ) := by
      simpa only [upperWeightAt, Rat.cast_div, Rat.cast_natCast] using hw
    exact
      (mul_le_mul_of_nonneg_left hw' ArithmeticFunction.vonMangoldt_nonneg).trans
        (mul_le_mul_of_nonneg_right hc'
          (Rat.cast_nonneg.mpr (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg w))))
  · simp only [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hp, quarterPsiUpper, ite_eq_right hp,
      Rat.cast_zero, zero_mul, le_refl]

/-- The extended Euler keys cover prime powers through 1358. Up to 1000 this
follows from the certified buckets. A missing tail row would have prime base zero. -/
private theorem segment_key {n : ℕ} (hn : n ∈ Finset.Ioc 0 1358) (hp : IsPrimePow n) :
    n ∈ refinedEulerRows.map Prod.fst ++ uniformEulerTail.map Prod.fst := by
  apply List.mem_append.mpr
  by_cases h : n ≤ 1000
  · exact
      Or.inl
        (List.mem_toFinset.mp
          (refined_euler_checked_support n (Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hn).1, h⟩) hp))
  right
  have hc := uniform_euler_atom_check hn hp
  rw [uniformEulerAtom, ite_eq_right h, refinedEulerLookup] at hc
  cases hf : uniformEulerTail.find? (fun r ↦ r.1 == n) with
  | none =>
    rw [hf, Option.map_none, Option.getD_none, refinedEulerAtomCheck] at hc
    have he := of_decide_eq_true (Bool.and_eq_true_iff.mp hc).1
    exact False.elim (Nat.not_prime_zero he.1)
  | some y =>
    have he := List.find?_some hf
    exact List.mem_map.mpr ⟨y, List.mem_of_find?_eq_some hf, beq_iff_eq.mp he⟩

/-- To bound a segment at cutoff X, check the list of keys once against the
Euler support restricted to (a, b]. The common cutoff and the original numerical
checks then supply every premise of the indexed segment bound. -/
private theorem principal_segment_of_keys {s w : ℕ} {X a b : ℕ} {F : ℚ} (hX : 0 < X) (hB : b ≤ 1358)
    (rows : List (UpperRow s w)) (hc : rows.all UpperRow.check = true)
    (hk :
      rows.map UpperRow.index =
        (refinedEulerRows.map Prod.fst ++ uniformEulerTail.map Prod.fst).filter
          (fun n ↦ decide (a < n ∧ n ≤ b)))
    (hcut : (rows.all fun r ↦ r.cut == X) = true)
    (hu :
      (∑ n ∈ Finset.Ioc a b, quarterPsiUpper n (uniformEulerAtom n) * upperWeightAt X rows n : ℚ) ≤
        F) :
    principalSegment X a b ≤ (F : ℝ) := by
  refine principalSegment_lookup_le hX hB rows hc ?_ hu
  intro n hn hp
  refine
    principal_row_lookup rows UpperRow.index UpperRow.cut ⟨X, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ ?_ hcut
  rw [hk]
  obtain ⟨hl, hr⟩ := Finset.mem_Ioc.mp hn
  exact
    List.mem_filter.mpr
      ⟨segment_key (Finset.mem_Ioc.mpr ⟨Nat.zero_lt_of_lt hl, hr.trans hB⟩) hp,
        decide_eq_true ⟨hl, hr⟩⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
