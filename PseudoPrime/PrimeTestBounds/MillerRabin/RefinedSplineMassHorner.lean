/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineMomentBounds
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineMomentBounds
public import PseudoPrime.Analysis.IntegerIntervalComputed
public import PseudoPrime.PrimeTestBounds.MillerRabin.SplineTailComparison
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineEnvelope
import Mathlib.Tactic.Ring

/-! # Fixed-point Horner bounds for the refined mass -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Evaluate a consecutive block of the mass polynomial from right to
left, allowing an initial enclosure for the cells beyond the block. -/
def refinedMassBlock (G : ℤ) (r : Analysis.IntegerInterval) (row : ℕ → Analysis.IntegerInterval)
    (start len : ℕ) (acc : Analysis.IntegerInterval) : Analysis.IntegerInterval :=
  (List.range' start len).reverse.foldl (fun a j ↦ (row j).add (Analysis.roundedProduct G r a)) acc

/-- Adjacent blocks compose with the right block as the initial interval
of the left block. This supports checking chunks without changing the rounding. -/
theorem refined_mass_block_append (G : ℤ) (r : Analysis.IntegerInterval)
    (row : ℕ → Analysis.IntegerInterval) (start m n : ℕ) (acc : Analysis.IntegerInterval) :
    refinedMassBlock G r row start (m + n) acc =
      refinedMassBlock G r row start m (refinedMassBlock G r row (start + m) n acc) := by
  simp only [refinedMassBlock, ← List.range'_append_1 (s := start) (m := m) (n := n),
    List.reverse_append, List.foldl_append]

/-- The fixed-point block encloses the weighted polynomial prefix and
the initial value multiplied by one power of the ratio per cell. -/
theorem refined_mass_block_contains {G : ℤ} (hG : 0 < G) {r : Analysis.IntegerInterval} {x : ℝ}
    (hr : r.Contains G x) (row : ℕ → Analysis.IntegerInterval) (c : ℕ → ℝ) (start len : ℕ)
    (hc : ∀ j < len, (row (start + j)).Contains G (c (start + j))) {acc : Analysis.IntegerInterval}
    {z : ℝ} (hz : acc.Contains G z) :
    (refinedMassBlock G r row start len acc).Contains G
      ((∑ j ∈ Finset.range len, x ^ j * c (start + j)) + x ^ len * z) := by
  induction len generalizing start with
  | zero =>
    simpa only [refinedMassBlock, List.range'_zero, List.reverse_nil, List.foldl_nil,
      Finset.range_zero, Finset.sum_empty, pow_zero, one_mul, zero_add] using hz
  | succ n
    ih =>
    have ht : ∀ j < n, (row (start + 1 + j)).Contains G (c (start + 1 + j)) := by
      intro j hj
      simpa only [Nat.add_assoc, Nat.add_comm 1] using hc (j + 1) (Nat.succ_lt_succ hj)
    have hs :=
      Analysis.IntegerInterval.add_contains
        (by simpa only [Nat.add_zero] using hc 0 (Nat.zero_lt_succ n))
        (Analysis.roundedProduct_contains hG hr (ih (start + 1) ht))
    rw [refinedMassBlock, List.range'_succ, List.reverse_cons, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    change
      ((row start).add
            (Analysis.roundedProduct G r (refinedMassBlock G r row (start + 1) n acc))).Contains
        G _
    have hsum :
      (∑ j ∈ Finset.range n, x ^ (j + 1) * c (start + (j + 1))) =
        x * ∑ j ∈ Finset.range n, x ^ j * c (start + 1 + j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [show start + (j + 1) = start + 1 + j by ac_rfl, pow_succ]
      ring
    rw [Finset.sum_range_succ', pow_zero, one_mul, Nat.add_zero, hsum]
    convert hs using 1
    rw [pow_succ, Nat.add_zero]
    simp only [mul_add, ← mul_assoc]
    ac_rfl

/-- A decimal fixed-point scale large enough to resolve the target margin. -/
def refinedMassScale : ℤ :=
  10 ^ 40

/-- Convert comparisons of rational endpoints to a fixed-point interval
enclosure of a basis moment. -/
private theorem refined_mass_moment_interval {i : ℕ} (hi : i ≤ 3) {l u : ℤ}
    (hl : (l : ℚ) / refinedMassScale ≤ refinedMomentTrunc i 10)
    (hu : refinedMomentTrunc i 9 ≤ (u : ℚ) / refinedMassScale) :
    Analysis.IntegerInterval.Contains ⟨l, u⟩ refinedMassScale (refinedWeightedMoment i) := by
  obtain ⟨hlo, hup⟩ := refined_weighted_moment_bounds hi 4
  have h₀ : (l : ℝ) / refinedMassScale ≤ (refinedMomentTrunc i 10 : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_intCast] using (Rat.cast_le (K := ℝ)).mpr hl
  have h₁ : (refinedMomentTrunc i 9 : ℝ) ≤ (u : ℝ) / refinedMassScale := by
    simpa only [Rat.cast_div, Rat.cast_intCast] using (Rat.cast_le (K := ℝ)).mpr hu
  exact ⟨h₀.trans hlo, hup.trans h₁⟩

/-- Fixed-point enclosure of the basis moment at index zero. -/
private def refinedMassMomentA : Analysis.IntegerInterval :=
  ⟨2499975586136180763363072463643135859588, 2499975586136180763363072463643135859589⟩

/-- Fixed-point enclosure of the basis moment at index one. -/
private def refinedMassMomentB : Analysis.IntegerInterval :=
  ⟨2499951172471040904209446521547953596240, 2499951172471040904209446521547953596241⟩

/-- Fixed-point enclosure of the basis moment at index two. -/
private def refinedMassMomentC : Analysis.IntegerInterval :=
  ⟨2499926759004579036667810008750259511927, 2499926759004579036667810008750259511928⟩

/-- Fixed-point enclosure of the basis moment at index three. -/
private def refinedMassMomentD : Analysis.IntegerInterval :=
  ⟨2499902345736793774875309418811861065214, 2499902345736793774875309418811861065215⟩

/-- The weighted moment at index 0 lies in this fixed interval.
Use ten and nine terms of the alternating series. Both mass checks reuse the enclosure. -/
private theorem mass_moment_a :
    refinedMassMomentA.Contains refinedMassScale (refinedWeightedMoment 0) := by
  exact refined_mass_moment_interval (by decide) (by decide +kernel) (by decide +kernel)

/-- The weighted moment at index 1 lies in this fixed interval.
Use ten and nine terms of the alternating series. Both mass checks reuse the enclosure. -/
private theorem mass_moment_b :
    refinedMassMomentB.Contains refinedMassScale (refinedWeightedMoment 1) := by
  exact refined_mass_moment_interval (by decide) (by decide +kernel) (by decide +kernel)

/-- The weighted moment at index 2 lies in this fixed interval.
Use ten and nine terms of the alternating series. Both mass checks reuse the enclosure. -/
private theorem mass_moment_c :
    refinedMassMomentC.Contains refinedMassScale (refinedWeightedMoment 2) := by
  exact refined_mass_moment_interval (by decide) (by decide +kernel) (by decide +kernel)

/-- The weighted moment at index 3 lies in this fixed interval.
Use ten and nine terms of the alternating series. Both mass checks reuse the enclosure. -/
private theorem mass_moment_d :
    refinedMassMomentD.Contains refinedMassScale (refinedWeightedMoment 3) := by
  exact refined_mass_moment_interval (by decide) (by decide +kernel) (by decide +kernel)

/-- Fixed-point enclosure of the ratio between consecutive left weights. -/
private def refinedMassRatio : Analysis.IntegerInterval :=
  ⟨9999511730670734931910199431718127284666, 9999511730670734931910199431718127284667⟩

/-- Fixed-point enclosure of the first cell's left weight. -/
private def refinedMassExp : Analysis.IntegerInterval :=
  ⟨257903399171930620890801076693457664213799, 257903399171930620890801076694038186465246⟩

/-- The geometric ratio interval is certified from the absolute Taylor
remainder at the small negative argument. -/
private theorem refined_mass_ratio_contains :
    refinedMassRatio.Contains refinedMassScale (Real.exp (-(1 / 20480 : ℝ))) := by
  have h := Real.exp_bound (x := (-(1 / 20480) : ℝ)) (n := 9) (by norm_num only) (by decide)
  obtain ⟨hl, hu⟩ := abs_le.mp h
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hl hu
  constructor <;> norm_num only [refinedMassRatio, refinedMassScale] <;> linarith only [hl, hu]

/-- The first knot supplies the exponential prefactor for every cell.
The endpoints here round the separately certified rational enclosure. -/
private theorem refined_mass_exp_contains :
    refinedMassExp.Contains refinedMassScale (Real.exp (13 / 4)) := by
  have hk : -refinedConvKnot 0 / 2 = (13 / 4 : ℝ) := by
    norm_num only [refinedConvKnot, Nat.cast_zero]
  obtain ⟨hl, hu⟩ := refined_base_weight_bounds 0
  rw [hk] at hl hu
  have h₀ : (refinedMassExp.lower : ℚ) / refinedMassScale ≤ refinedBaseWeightLower 0 := by
    decide +kernel
  have h₁ : refinedBaseWeightUpper 0 ≤ (refinedMassExp.upper : ℚ) / refinedMassScale := by
    decide +kernel
  have hlo : (refinedMassExp.lower : ℝ) / refinedMassScale ≤ (refinedBaseWeightLower 0 : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_intCast] using (Rat.cast_le (K := ℝ)).mpr h₀
  have hup : (refinedBaseWeightUpper 0 : ℝ) ≤ (refinedMassExp.upper : ℝ) / refinedMassScale := by
    simpa only [Rat.cast_div, Rat.cast_intCast] using (Rat.cast_le (K := ℝ)).mpr h₁
  exact ⟨hlo.trans hl, hu.trans hup⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
