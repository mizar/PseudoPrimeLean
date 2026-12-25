/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalRotationState
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalBinPlan

/-! # Constructing reusable starting states in small groups -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

variable {m : ℕ}

/-- The initial records include both the multiplier and the residual.
Subsequent states depend solely on the preceding packed records. -/
def rollingRows (data : Fin m → ℕ) (b : BinPlan m) : ℕ → List (List (List ℕ))
  | 0 => recordRows b.rows fun i ↦ stepRecord (startColumn (data i)) (startStep (data i))
  | k + 1 => advanceRows (rollingRows data b k)

/-- The candidate state contains exactly the starting records of the checked bin layout.
Every positive block is indexed relative to this single reference state. -/
def RotationState.Starts (s : RotationState) (data : Fin m → ℕ) (b : BinPlan m) : Prop :=
  rollingRows data b 0 = s.rows

variable [NeZero m] {data : Fin m → ℕ} {xs ys : List ℕ} {a b : RotationState}

/-- Concatenate two groups in frequency order, without changing their records. -/
def RotationState.join (a b : RotationState) : RotationState :=
  ⟨a.rows ++ b.rows⟩

/-- Read the initial rotation records for the absolute indices of the given words.
Trailing empty bins are not part of a starting state. -/
def startRows (data : Fin m → ℕ) (words : List ℕ) : List (List (List ℕ)) :=
  rollingRows data (binPlan m 0 words) 0

/-- Each independently verified group contributes its exact rows to the
combined state. Distribute the two list maps over concatenation. -/
theorem start_rows_append (ha : startRows data xs = a.rows) (hb : startRows data ys = b.rows) :
    startRows data (xs ++ ys) = (a.join b).rows := by
  rw [RotationState.join, ← ha, ← hb]
  simp only [startRows, rollingRows, binPlan, recordRows, List.map_append]

/-- Concatenating the verified starting rows identifies the state for any padding n.
The initial rows depend only on the data and the bin indices in xs. -/
theorem rotation_start_of_rows {n : ℕ} (ha : startRows data xs = a.rows) :
    a.Starts data (binPlan m n xs) := by
  exact ha

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
