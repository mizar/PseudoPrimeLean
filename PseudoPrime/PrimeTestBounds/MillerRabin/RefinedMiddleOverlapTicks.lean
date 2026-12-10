/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSamples
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSamples
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases

/-! # Integer upper sum for the middle correlation overlap -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The Bernstein ordinates on the full cubic piece in units of `1000 / 6`
sample ticks. All four numerators can be computed directly from the knots. -/
def overlapControls6 (k : ℕ) : ℤ × ℤ × ℤ × ℤ :=
  let a := refinedKnots[k]?.getD 0
  let b := refinedKnots[k + 1]?.getD 0
  let c := refinedKnots[k + 2]?.getD 0
  let d := refinedKnots[k + 3]?.getD 0
  ⟨6 * a, 18 * b - 9 * c - 5 * a + 2 * d, 18 * c - 9 * b + 2 * a - 5 * d, 6 * d⟩

/-- The largest absolute numerator of the cubic Bernstein controls. -/
def overlapPieceCap6 (k : ℕ) : ℕ :=
  let b := overlapControls6 k
  max (max b.1.natAbs b.2.1.natAbs) (max b.2.2.1.natAbs b.2.2.2.natAbs)

/-- One coarse cell meets at most two sample pieces. Take the larger height
and round up in units of `10 ^ 8` after allowing half a sample tick. -/
def overlapCap (j : ℕ) : ℕ :=
  (1000 * max (overlapPieceCap6 (j - 2)) (overlapPieceCap6 (j - 1)) + 600000002) / 600000000

/-- Integer upper ticks for the decreasing exponential at each left endpoint,
with scaling 10^8 and the outward multiplier 883/1000 per 20 coarse cells. -/
def overlapWeight : ℕ → ℕ
  | 0 => 510000000
  | j + 1 => (883 * overlapWeight j + 999) / 1000

/-- Sum the height ticks of the 20 coarse cells sharing one exponential bound. -/
private def overlapBlock (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range 20, overlapCap (k * 20 + j)

private theorem overlapBlock0 : overlapBlock 0 = 989 := by decide +kernel

private theorem overlapBlock1 : overlapBlock 1 = 431 := by decide +kernel

private theorem overlapBlock2 : overlapBlock 2 = 855 := by decide +kernel

private theorem overlapBlock3 : overlapBlock 3 = 3626 := by decide +kernel

private theorem overlapBlock4 : overlapBlock 4 = 18438 := by decide +kernel

private theorem overlapBlock5 : overlapBlock 5 = 73380 := by decide +kernel

private theorem overlapBlock6 : overlapBlock 6 = 514256 := by decide +kernel

private theorem overlapBlock7 : overlapBlock 7 = 2183079 := by decide +kernel

private theorem overlapBlock8 : overlapBlock 8 = 11368941 := by decide +kernel

private theorem overlapBlock9 : overlapBlock 9 = 49410904 := by decide +kernel

private theorem overlapBlock10 : overlapBlock 10 = 92991244 := by decide +kernel

private theorem overlapBlock11 : overlapBlock 11 = 130372992 := by decide +kernel

private theorem overlapBlock12 : overlapBlock 12 = 161094817 := by decide +kernel

private theorem overlapBlock13 : overlapBlock 13 = 183517933 := by decide +kernel

private theorem overlapBlock14 : overlapBlock 14 = 196471203 := by decide +kernel

private theorem overlapBlock15 : overlapBlock 15 = 199716572 := by decide +kernel

private theorem overlapBlock16 : overlapBlock 16 = 194015469 := by decide +kernel

private theorem overlapBlock17 : overlapBlock 17 = 178639449 := by decide +kernel

private theorem overlapBlock18 : overlapBlock 18 = 158392907 := by decide +kernel

private theorem overlapBlock19 : overlapBlock 19 = 139514358 := by decide +kernel

private theorem overlapBlock20 : overlapBlock 20 = 123175908 := by decide +kernel

private theorem overlap_regroup (w : ℕ → ℕ) (n : ℕ) :
    (∑ j ∈ Finset.range (n * 20), overlapCap j * w (j / 20)) =
      ∑ k ∈ Finset.range n, overlapBlock k * w k := by
  induction n with
  | zero => simp only [zero_mul, Finset.sum_range_zero]
  | succ n
    ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih,
      Finset.sum_range_succ (fun k ↦ overlapBlock k * w k) n]
    have hb : overlapBlock n * w n = ∑ j ∈ Finset.range 20, overlapCap (n * 20 + j) * w n := by
      unfold overlapBlock
      rw [Finset.sum_mul]
    rw [hb]
    refine congrArg (fun z : ℕ ↦ (∑ k ∈ Finset.range n, overlapBlock k * w k) + z) ?_
    refine Finset.sum_congr rfl ?_
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have h : (n * 20 + j) / 20 = n := by
      rw [Nat.mul_comm n 20, Nat.add_comm (20 * n), Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt hj', zero_add]
    rw [h]

private def overlapBlockValues : Array ℕ :=
  #[989, 431, 855, 3626, 18438, 73380, 514256, 2183079, 11368941, 49410904, 92991244, 130372992,
    161094817, 183517933, 196471203, 199716572, 194015469, 178639449, 158392907, 139514358,
    123175908]

private theorem overlap_block_eq (i : Fin 21) :
    overlapBlock i.val = overlapBlockValues[i.val]?.getD 0 := by
  fin_cases i
  · exact overlapBlock0
  · exact overlapBlock1
  · exact overlapBlock2
  · exact overlapBlock3
  · exact overlapBlock4
  · exact overlapBlock5
  · exact overlapBlock6
  · exact overlapBlock7
  · exact overlapBlock8
  · exact overlapBlock9
  · exact overlapBlock10
  · exact overlapBlock11
  · exact overlapBlock12
  · exact overlapBlock13
  · exact overlapBlock14
  · exact overlapBlock15
  · exact overlapBlock16
  · exact overlapBlock17
  · exact overlapBlock18
  · exact overlapBlock19
  · exact overlapBlock20

/-- The certified block sums also give integer upper bounds for the three
shorter overlap intervals ending at log coordinates `-1`, `0`, and `1`. -/
theorem overlap_prefix_ticks_le :
    (∑ j ∈ Finset.range 180, overlapCap j * overlapWeight (j / 20)) ≤ 3000000000000000 ∧
      (∑ j ∈ Finset.range 260, overlapCap j * overlapWeight (j / 20)) ≤ 60500000000000000 ∧
      (∑ j ∈ Finset.range 340, overlapCap j * overlapWeight (j / 20)) ≤ 126000000000000000 := by
  have h (n : ℕ) (hn : n ≤ 21) :
    (∑ j ∈ Finset.range (n * 20), overlapCap j * overlapWeight (j / 20)) =
      ∑ k ∈ Finset.range n, overlapBlockValues[k]?.getD 0 * overlapWeight k := by
    rw [overlap_regroup]
    apply Finset.sum_congr rfl
    intro k hk
    rw [overlap_block_eq ⟨k, (Finset.mem_range.mp hk).trans_le hn⟩]
  refine ⟨?_, ?_, ?_⟩
  · rw [show (180 : ℕ) = 9 * 20 from rfl, h 9 (by decide)]
    decide +kernel
  · rw [show (260 : ℕ) = 13 * 20 from rfl, h 13 (by decide)]
    decide +kernel
  · rw [show (340 : ℕ) = 17 * 20 from rfl, h 17 (by decide)]
    decide +kernel

/-- The sum of the 420 height ticks times their exponential ticks is below the
integer threshold for the absolute overlap mass bound. Each block of 20 height
ticks is checked independently with exact integer Bernstein controls. -/
theorem overlap_ticks_le :
    (∑ j ∈ Finset.range 420, overlapCap j * overlapWeight (j / 20)) ≤ 168000000000000000 := by
  rw [show (420 : ℕ) = 21 * 20 from rfl, overlap_regroup]
  calc
    _ = ∑ k ∈ Finset.range 21, overlapBlockValues[k]?.getD 0 * overlapWeight k := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [overlap_block_eq ⟨k, Finset.mem_range.mp hk⟩]
    _ ≤ _ := by decide +kernel

/-- The same height blocks also bound the increasing exponential weight.
Reversing the index uses the certified exponential ticks at the right endpoints. -/
theorem overlap_positive_ticks_le :
    (∑ j ∈ Finset.range 420, overlapCap j * overlapWeight (25 - j / 20)) ≤ 283200000000000000 := by
  rw [show (420 : ℕ) = 21 * 20 from rfl, overlap_regroup (fun k ↦ overlapWeight (25 - k))]
  calc
    _ = ∑ k ∈ Finset.range 21, overlapBlockValues[k]?.getD 0 * overlapWeight (25 - k) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [overlap_block_eq ⟨k, Finset.mem_range.mp hk⟩]
    _ ≤ _ := by decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
