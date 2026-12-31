/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.JointChebyshev.BatchSound
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.EdgeComparison

/-! # Joint prefix verification from 17 through 100 -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

private def extra : ℕ → ℕ
  | 17 => 1
  | 19 => 3
  | 23 => 2
  | 26 => 1
  | 29 => 3
  | 33 => 3
  | 37 => 3
  | 41 => 3
  | 45 => 3
  | 49 => 5
  | 55 => 3
  | 59 => 4
  | 64 => 4
  | 69 => 3
  | 73 => 7
  | 81 => 6
  | 88 => 3
  | 92 => 4
  | 97 => 3
  | _ => 0

private def entry : Edge :=
  ⟨17, 13488005991308, 13488005991334, 3178053830344, 3178053830352⟩

private def stop : Edge :=
  ⟨101, 94045306083764, 94045894722428, 10316920830281, 10316920830303⟩

/-- Mangoldt bases at the 84 indices from 17 through 100, in increasing
index order. The entry is zero away from prime powers. -/
private def earlyBases : List ℕ :=
  [17, 0, 19, 0, 0, 0, 23, 0, 5, 0, 3, 0, 29, 0, 31, 2, 0, 0, 0, 0, 37, 0, 0, 0, 41, 0, 43, 0, 0, 0,
    47, 0, 7, 0, 0, 0, 53, 0, 0, 0, 0, 0, 59, 0, 61, 0, 0, 2, 0, 0, 67, 0, 0, 0, 71, 0, 73, 0, 0, 0,
    0, 0, 79, 0, 3, 0, 83, 0, 0, 0, 0, 0, 89, 0, 0, 0, 0, 0, 0, 0, 97, 0, 0, 0]

/-- Check all 84 proposed bases independently of the traversal. Each value
is compared with the direct prime-power classification at its own index. -/
private theorem early_bases_checked (j : Fin 84) :
    earlyBases[j.val]?.getD 0 = directMarker (17 + j.val) := by
  have h : ∀ i : Fin 84, earlyBases[i.val]?.getD 0 = directMarker (17 + i.val) := by decide +kernel
  exact h j

/-- Use the checked entry on this interval and the original classification
elsewhere. This makes the step interchangeable on every edge. -/
private def earlyMarker (n : ℕ) : ℕ :=
  if 17 ≤ n ∧ n < 101 then earlyBases[n - 17]?.getD 0 else directMarker n

/-- In the covered range, subtracting 17 selects the exact table entry. -/
private theorem early_marker_eq (n : ℕ) : earlyMarker n = directMarker n := by
  unfold earlyMarker
  split
  · rename_i h
    have hi : n - 17 < 84 :=
      (Nat.sub_le_sub_right (Nat.le_of_lt_succ (show n < 100 + 1 from h.2)) 17).trans_lt (by decide)
    have he := early_bases_checked ⟨_, hi⟩
    simpa only [Nat.add_sub_of_le h.1] using he
  · rfl

/-- Replacing the marker source leaves all five edge fields unchanged. -/
private theorem early_step_eq :
    segmentStep 17 101 = fun s ↦ advance certifiedTicks s (earlyMarker s.n) := by
  funext s
  rw [segmentStep, ite_eq_left (Nat.le_refl 101), early_marker_eq]

/-- A successful final comparison is an exact match with the requested
cursor and all four tick bounds. A failed replay cannot be accepted. -/
private theorem exit_matches {r : Option Edge} (h : r.any (matchesEdge stop) = true) :
    r = some stop := by
  rw [matches_edge_eq] at h
  cases r with
  | none => exact False.elim (Bool.false_ne_true h)
  | some s => exact congrArg some (of_decide_eq_true (show decide (s = stop) = true from h))

private theorem checked : batchAccepted 17 101 extra (fun _ ↦ (81, 100)) 20 entry stop = true := by
  rw [batchAccepted, decide_eq_true_eq, replayCells, early_step_eq]
  apply exit_matches
  decide +kernel

/-- From a certified entry at 17, the checked cells give a certified exit at 101
and the psi estimate at every real point between the two cursors. -/
theorem psiSegment17To101 :
    Segment Valid (fun x ↦ |Chebyshev.psi x - x| ≤ (81 / 100 : ℝ) * Real.sqrt x)
      ⟨17, 13488005991308, 13488005991334, 3178053830344, 3178053830352⟩
      ⟨101, 94045306083764, 94045894722428, 10316920830281, 10316920830303⟩ := by
  exact accepted_segment (by decide) (fun _ _ _ _ _ _ h ↦ h.1) checked

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
