/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSamples
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSamples
import Mathlib.Tactic.Ring

/-! # Piece-local energy evaluation for cubic refined samples -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The cubic numerator at grid index `i` with four already selected knots. -/
private def refinedLocalNum (k : ℕ) (a b c d : ℤ) (i : ℕ) : ℤ :=
  let t : ℤ := 2 * (i : ℤ) - 1 - 256 * (k : ℤ)
  1000 *
    (-a * (t - 256) * (t - 512) * (t - 768) + 3 * b * t * (t - 512) * (t - 768) -
        3 * c * t * (t - 256) * (t - 768) +
      d * t * (t - 256) * (t - 512))

/-- Round a piece-local cubic numerator at the common positive denominator. -/
private def refinedLocalRound (x : ℤ) : ℤ :=
  refinedRoundQuotient x (6 * 256 ^ 3)

/-- Evaluate a rounded sample with its four knots already supplied. -/
private def refinedLocalHeight (k : ℕ) (a b c d : ℤ) (i : ℕ) : ℤ :=
  refinedLocalRound (refinedLocalNum k a b c d i)

/-- The piece-local evaluator agrees with the actual rounded height on
the cubic part of the grid. -/
private theorem refined_local_height_eq {i k : ℕ} (h₀ : 0 < i) (h₁ : i ≤ 66560)
    (hk : refinedCubicPieceIndex i = k) :
    refinedLocalHeight k (refinedKnots[k]?.getD 0) (refinedKnots[k + 1]?.getD 0)
        (refinedKnots[k + 2]?.getD 0) (refinedKnots[k + 3]?.getD 0) i =
      refinedSplineSample i := by
  have hlast : ¬289280 ≤ i := not_le.mpr (h₁.trans_lt (by decide))
  simp only [refinedSplineSample, h₀.ne', hlast, or_self, ite_false, h₁, ite_true,
    refinedCubicSample, refinedCubicNumerator]
  change
    _ =
      (let r := refinedCubicPieceIndex i
    refinedLocalHeight r (refinedKnots[r]?.getD 0) (refinedKnots[r + 1]?.getD 0)
        (refinedKnots[r + 2]?.getD 0) (refinedKnots[r + 3]?.getD 0) i)
  rw [hk]

/-- The selected piece index is monotone, so equality at the endpoints
certifies that the whole block uses the same four knots. -/
private theorem refined_cubic_index_monotone : Monotone refinedCubicPieceIndex := by
  intro i j h
  unfold refinedCubicPieceIndex
  exact min_le_min (Nat.sub_le_sub_right (Nat.div_le_div_right (Nat.add_le_add_right h _)) _) le_rfl

/-- Compute the energy of a consecutive block in one cubic piece. Supply
the next height separately because the following sample may change pieces. -/
def refinedCubicEnergy (k start len : ℕ) (next : ℤ) : ℤ :=
  let f :=
    refinedLocalHeight k (refinedKnots[k]?.getD 0) (refinedKnots[k + 1]?.getD 0)
      (refinedKnots[k + 2]?.getD 0) (refinedKnots[k + 3]?.getD 0)
  ((List.range len).map
      (fun j ↦
        let i := start + j
        let a := f i
        let b := if j + 1 = len then next else f (i + 1)
        2 * a ^ 2 + a * b)).sum

/-- Each list sum over a range is the corresponding finite sum. -/
private theorem integer_sum_map_range (f : ℕ → ℤ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]

/-- The computed block gives the exact contribution to the adjacent
sample energy when its endpoints lie in the same cubic piece. -/
theorem refined_cubic_energy_eq {k start len : ℕ} (h₀ : 0 < start) (h₁ : start + len - 1 ≤ 66560)
    (hl : refinedCubicPieceIndex start = k) (hr : refinedCubicPieceIndex (start + len - 1) = k) :
    refinedCubicEnergy k start len (refinedSplineSample (start + len)) =
      ∑ j ∈ Finset.range len,
        (2 * refinedSplineSample (start + j) ^ 2 +
          refinedSplineSample (start + j) * refinedSplineSample (start + j + 1)) := by
  unfold refinedCubicEnergy
  rw [integer_sum_map_range]
  have hval (j : ℕ) (hj : j < len) :
    refinedLocalHeight k (refinedKnots[k]?.getD 0) (refinedKnots[k + 1]?.getD 0)
        (refinedKnots[k + 2]?.getD 0) (refinedKnots[k + 3]?.getD 0) (start + j) =
      refinedSplineSample (start + j) := by
    have hm : start + j ≤ start + len - 1 :=
      Nat.le_sub_of_add_le
        (by
          rw [Nat.add_assoc]
          exact Nat.add_le_add_left (Nat.succ_le_of_lt hj) _)
    apply refined_local_height_eq (h₀.trans_le (Nat.le_add_right _ _)) (hm.trans h₁)
    apply le_antisymm
    · exact (refined_cubic_index_monotone hm).trans_eq hr
    · exact hl.ge.trans (refined_cubic_index_monotone (Nat.le_add_right _ _))
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  dsimp only
  rw [hval j hj']
  by_cases he : j + 1 = len
  · rw [ite_eq_left he, Nat.add_assoc start j 1, he]
  · rw [ite_eq_right he, Nat.add_assoc start j 1,
      hval (j + 1) (lt_of_le_of_ne (Nat.succ_le_of_lt hj') he)]

/-- Reverse the usual cost of cubic evaluation by carrying the numerator
and its three forward differences. The state advances by addition.
The last adjacent product uses the separately supplied following height. -/
private def refinedDiffEnergy (next : ℤ) : ℕ → ℤ → ℤ → ℤ → ℤ → ℤ
  | 0, _, _, _, _ => 0
  | n + 1, p, d, e, f =>
    let a := refinedLocalRound p
    let b := if n = 0 then next else refinedLocalRound (p + d)
    2 * a ^ 2 + a * b + refinedDiffEnergy next n (p + d) (d + e) (e + f) f

/-- An integer cubic has zero fourth forward difference, so its
sequence can be started from four exact numerator evaluations. -/
def refinedCubicEnergyDiff (k start len : ℕ) (next : ℤ) : ℤ :=
  let P :=
    refinedLocalNum k (refinedKnots[k]?.getD 0) (refinedKnots[k + 1]?.getD 0)
      (refinedKnots[k + 2]?.getD 0) (refinedKnots[k + 3]?.getD 0)
  let a := P start
  let b := P (start + 1)
  let c := P (start + 2)
  let d := P (start + 3)
  refinedDiffEnergy next len a (b - a) (c - 2 * b + a) (d - 3 * c + 3 * b - a)

/-- The third forward difference of each cubic numerator is constant. -/
private theorem refined_local_num_diff (k : ℕ) (a b c d : ℤ) (i : ℕ) :
    let P := refinedLocalNum k a b c d
    P (i + 4) - 3 * P (i + 3) + 3 * P (i + 2) - P (i + 1) =
      P (i + 3) - 3 * P (i + 2) + 3 * P (i + 1) - P i := by
  simp only [refinedLocalNum, Nat.cast_add, Nat.cast_ofNat]
  ring

/-- The forward-difference state computes the exact sum over the same
rounded heights as the direct evaluation. -/
private theorem refined_diff_energy_eq (P : ℕ → ℤ)
    (hP :
      ∀ i,
        P (i + 4) - 3 * P (i + 3) + 3 * P (i + 2) - P (i + 1) =
          P (i + 3) - 3 * P (i + 2) + 3 * P (i + 1) - P i)
    (start len : ℕ) (next : ℤ) :
    refinedDiffEnergy next len (P start) (P (start + 1) - P start)
        (P (start + 2) - 2 * P (start + 1) + P start)
        (P (start + 3) - 3 * P (start + 2) + 3 * P (start + 1) - P start) =
      ∑ j ∈ Finset.range len,
        let a := refinedLocalRound (P (start + j))
        let b := if j + 1 = len then next else refinedLocalRound (P (start + j + 1))
        2 * a ^ 2 + a * b := by
  induction len generalizing start with
  | zero => simp only [refinedDiffEnergy, Finset.sum_range_zero]
  | succ n ih =>
    rw [refinedDiffEnergy, Finset.sum_range_succ']
    have h₀ : P start + (P (start + 1) - P start) = P (start + 1) := by ring
    have h₁ :
      P (start + 1) - P start + (P (start + 2) - 2 * P (start + 1) + P start) =
        P (start + 2) - P (start + 1) := by
      ring
    have h₂ :
      (P (start + 2) - 2 * P (start + 1) + P start) +
          (P (start + 3) - 3 * P (start + 2) + 3 * P (start + 1) - P start) =
        P (start + 3) - 2 * P (start + 2) + P (start + 1) := by
      ring
    simp only [h₀, h₁, h₂, Nat.zero_add, Nat.add_zero, Nat.succ_inj, eq_comm (a := n) (b := 0)]
    rw [← hP start]
    have h := ih (start + 1)
    simp only [Nat.add_assoc, Nat.reduceAdd] at h
    rw [h, add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    simp only [Nat.add_assoc, Nat.add_comm 1 j, Nat.add_left_comm 1 j]

/-- The finite-difference evaluator preserves the exact integer energy
of the direct piece-local computation. -/
theorem refined_cubic_energy_diff_eq (k start len : ℕ) (next : ℤ) :
    refinedCubicEnergyDiff k start len next = refinedCubicEnergy k start len next := by
  unfold refinedCubicEnergyDiff refinedCubicEnergy
  rw [integer_sum_map_range]
  exact refined_diff_energy_eq _ (refined_local_num_diff k _ _ _ _) start len next

end PseudoPrime.PrimeTestBounds.MillerRabin
