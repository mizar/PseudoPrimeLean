/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateRows
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalChirpPacking
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpRecords
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalChirpRotation

/-! # Reusing packed amplitudes across consecutive transform blocks -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

variable {m : ℕ} {data : Fin m → ℕ}

/-- Discard the two amplitude fields of a valid rotation record. The
remaining word contains exactly the two multiplier fields and the residual. -/
private theorem record_tail (p : ChirpColumn) (q : ℤ × ℤ) (h : ColumnFits p.start) :
    stepRecord p q >>> 176 =
      columnJoin (columnShift q).1 (columnJoin (columnShift q).2 (p.delta + columnBias).toNat 88)
        88 := by
  have hx := shifted_lt h.1
  have hy := shifted_lt h.2
  have hh (v : ℕ) : v >>> 176 = (v >>> 88) >>> 88 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.div_div_eq_div_mul, show 2 ^ 176 = 2 ^ 88 * 2 ^ 88 by decide]
  simp only [hh, stepRecord, packRotation, columnShift, shift_join hx, shift_join hy]

/-- The new low fields are the exact signed recurrence after translation,
while the unchanged upper fields still describe the same column. -/
theorem advance_record_eq {g : Fin m → ℝ} {a h : ℝ} {p : Fin m → ChirpColumn} {q : Fin m → ℤ × ℤ}
    {c d : Fin 4096 → ℤ} (hs : ChirpSeeds g a h p q c d) (hg : ∀ i, 14 ≤ g i) (i : Fin m) {k : ℕ}
    (hk : k + 1 ≤ 465) :
    advanceRecord (stepRecord (rotateColumn (p i) (q i) k) (q i)) =
      stepRecord (rotateColumn (p i) (q i) (k + 1)) (q i) := by
  have hv := hs.state_fits hg i (Nat.le_of_succ_le hk)
  simp only [advanceRecord, step_record_eq _ _ hv (hs.multiplier_fits i), hs.step_eq hg i hk,
    record_tail _ _ hv]
  rfl

/-- Composing an update with the encoding of each index preserves the row layout.
The argument is independent of the numerical implementation of the update. -/
private theorem rows_map_congr (f : ℕ → ℕ) (rows : List (List (List (Fin m)))) {x y : Fin m → ℕ}
    (h : ∀ i, f (x i) = y i) :
    (recordRows rows x).map (List.map (List.map f)) = recordRows rows y := by
  simp only [recordRows, List.map_map, List.map_comp_map, show f ∘ x = y from funext h]

/-- The state obtained by reusing the previous records agrees with the
original signed rotation of each initial amplitude, through block 465. -/
theorem rolling_rows_eq {g : Fin m → ℝ} {a h : ℝ} {c d : Fin 4096 → ℤ}
    (hs : ChirpSeeds g a h (fun i ↦ startColumn (data i)) (fun i ↦ startStep (data i)) c d)
    (hg : ∀ i, 14 ≤ g i) (b : BinPlan m) {k : ℕ} (hk : k ≤ 465) :
    rollingRows data b k =
      recordRows b.rows fun i ↦
        stepRecord (rotateColumn (startColumn (data i)) (startStep (data i)) k)
          (startStep (data i)) := by
  induction k with
  | zero =>
    rw [rollingRows]
    apply congrArg (recordRows b.rows)
    funext i
    simp only [rotateColumn, Function.iterate_zero_apply]
  | succ k ih =>
    rw [rollingRows, ih (Nat.le_of_succ_le hk)]
    rw [advanceRows]
    apply rows_map_congr
    intro i
    exact advance_record_eq hs hg i hk

/-- For any index j, iterate the update from the verified initial state.
Induction identifies these rows with the records used in the block bound. -/
theorem RotationState.Starts.rows_iterate {b : BinPlan m} {s : RotationState} (hr : s.Starts data b)
    (j : ℕ) : rollingRows data b j = advanceRows^[j] s.rows := by
  induction j with
  | zero => exact hr
  | succ j ih => rw [rollingRows, ih, Function.iterate_succ_apply']

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
