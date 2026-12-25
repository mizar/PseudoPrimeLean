/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpNaturalCheck
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalDirectRotation
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFixedKernel
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFixedKernel

/-! # Checking consecutive blocks from the initial rotation state -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Check the 4096 samples of one positive block with cached powers cs, padding n,
scale G and bound t. The state supplies the amplitudes before the rotation. -/
def RotationState.reducedCheck (s : RotationState) (cs : List (List (List ℤ))) (n G t : ℕ) : Bool :=
  (chirpRowSource (s.directSums cs).rows n realWord imagWord).naturalCheck G t

/-- All count positive blocks from s pass the same output test. The j-th input is
the j-fold rotation of the starting rows, independently of the chosen run lengths. -/
@[expose]
def PowerTail (s : RotationState) (cs : List (List (List ℤ))) (n G t count : ℕ) : Prop :=
  ∀ j < count, (⟨advanceRows^[j] s.rows⟩ : RotationState).reducedCheck cs n G t = true

/-- A suffix of length zero has no samples to check. This closes the final run. -/
theorem power_tail_zero {s : RotationState} {cs : List (List (List ℤ))} {n G t : ℕ} :
    PowerTail s cs n G t 0 := by
  exact fun _ hj ↦ (Nat.not_lt_zero _ hj).elim

/-- Starting at s, check each block using the same powers cs and update the records.
After the requested steps, compare the final rows with the candidate state s'. -/
def RotationState.reducedRun (s' : RotationState) (cs : List (List (List ℤ))) (n G t : ℕ) :
    ℕ → RotationState → Bool
  | 0, s => s.rows == s'.rows
  | k + 1, s => s.reducedCheck cs n G t && RotationState.reducedRun s' cs n G t k s.directForward

/-- A successful run of j steps extends a verified suffix of k steps.
Induction uses the final equality for the suffix and one exact rotation at each step. -/
theorem reduced_run_tail {s s' : RotationState} {cs : List (List (List ℤ))} {n G t k j : ℕ}
    (h : RotationState.reducedRun s' cs n G t j s = true) (ht : PowerTail s' cs n G t k) :
    PowerTail s cs n G t (k + j) := by
  induction j generalizing s with
  | zero =>
    rw [RotationState.reducedRun, beq_iff_eq] at h
    unfold PowerTail
    rw [h]
    exact ht
  | succ j
    ih =>
    rw [RotationState.reducedRun, Bool.and_eq_true, RotationState.direct_forward_eq] at h
    intro i hi
    cases i with
    | zero => exact h.1
    | succ i =>
      rw [Function.iterate_succ_apply]
      exact ih h.2 i (Nat.lt_of_succ_lt_succ hi)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
