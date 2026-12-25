/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpRecords

/-! # Column fields and frequency rows shared by the phase grids -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Decode one signed coordinate from the five biased fields above the frequency. -/
def startField (v i : ℕ) : ℤ :=
  (↑((v >>> (16 + 88 * i)) % 2 ^ 88 : ℕ) : ℤ) - 32 * 2 ^ 80

/-- Read the frequency modulo the transform length, the initial amplitude
and the phase residual. The rational test validates the decoded frequency. -/
def startColumn (v : ℕ) : ChirpColumn :=
  ⟨⟨v % 4096, Nat.mod_lt _ (by decide)⟩, (startField v 0, startField v 1), startField v 4⟩

/-- Read the complex rotation for one complete block from fields two and three. -/
def startStep (v : ℕ) : ℤ × ℤ :=
  (startField v 2, startField v 3)

variable {m : ℕ}

/-- The fixed partition of column indices is the same for all blocks
of a band. Rows contain 32 bins and the omitted suffix is empty. -/
structure FrequencyRows (rows : List (List (List (Fin m)))) (n : ℕ) (l : Fin 4096 → List (Fin m)) :
    Prop where
  /-- Rows have exactly 32 bins, including internal empty frequencies. -/
  width : ∀ row ∈ rows, row.length = 32
  /-- Concatenation and padding restore the full frequency partition. -/
  order : rows.flatten ++ List.replicate n [] = List.ofFn l

/-- Assign an integer record to each index without changing the layout. -/
def recordRows (rows : List (List (List (Fin m)))) (v : Fin m → ℕ) : List (List (List ℕ)) :=
  rows.map (List.map (List.map v))

/-- Three-field record used for the starting block. -/
def firstRecord (v : ChirpColumn) : ℕ :=
  let z := columnShift v.start
  columnJoin z.1 (columnJoin z.2 (v.delta + columnBias).toNat 88) 88

/-- Five-field record used to rotate the previous amplitude before
forming the Taylor series of the following block. -/
def stepRecord (v : ChirpColumn) (q : ℤ × ℤ) : ℕ :=
  let z := columnShift v.start
  let b := columnShift q
  packRotation z.1 z.2 b.1 b.2 (v.delta + columnBias).toNat

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
