/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.PrincipalUpperCertificate
public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformEulerExtended
public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPrincipalUpperRows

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

end PseudoPrime.PrimeTestBounds.MillerRabin
