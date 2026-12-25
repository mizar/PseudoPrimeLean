/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpPowerBins
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalRotationState

/-! # Shared scalar powers for adjacent rotation states -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Sum the translated 2200-bit outputs and adjust the common bias.
The encoding of each input record is handled by the function v. -/
def packedPowerTotal (v : ℕ → ℕ) (l : List ℕ) : ℕ :=
  (ColumnTotal.mk (l.foldr (fun t s ↦ v t + s) 0) l.length).rebase

/-- Recompute the rebased totals for the grouped input records.
Every row represents 32 consecutive frequency bins. -/
def packedPowerRows (v : ℕ → ℕ) (r : List (List (List ℕ))) : List (List ℕ) :=
  r.map (List.map (packedPowerTotal v))

/-- Sums of the eleven complex Taylor coefficients for each frequency bin.
The block test reads the rows in the order of the initial frequency layout. -/
structure StepSums where
  /-- Consecutive rows with one rebased integer for every frequency. -/
  rows : List (List ℕ)

/-- Decode one translated coordinate of the packed rotation input. -/
def unshiftPower (x : ℕ) : ℤ :=
  (x : ℤ) - 2 ^ 85

/-- The power word depends only on the residual above the four
88-bit fields. Neither amplitude component affects it. -/
def recordPower (v : ℕ) : ℤ :=
  powerWord (unshiftPower (v >>> 352))

/-- Form the new amplitude and use the independently supplied power word
to compute the packed coefficient pairs of the new block. -/
def rotatedProducts (v : ℕ) (c : ℤ) : ℕ :=
  let p := readRotation v
  powerProducts (unshiftPower p.1) (unshiftPower p.2.1) c

/-- All scalar words for a state, with one entry per rotation record.
Each candidate table is checked against this specification only once. -/
def RotationState.powers (s : RotationState) : List (List (List ℤ)) :=
  s.rows.map (List.map (List.map recordPower))

/-- Sum the rotated products for one bin and replace the bias once.
A later equality guarantees the table covers the entire list. -/
def powerFold (l : List ℕ) (cs : List ℤ) : ℕ :=
  let word := (List.zipWith rotatedProducts l cs).foldr (fun v w ↦ v + w) 0
  (ColumnTotal.mk word l.length).rebase

/-- Evaluate every bin in the state using a previously validated table. -/
def RotationState.powerSums (s : RotationState) (cs : List (List (List ℤ))) : StepSums :=
  ⟨List.zipWith (List.zipWith powerFold) s.rows cs⟩

/-- When the table is correct the paired lists have the same length
and order, and the exact sum agrees with evaluation in each record. -/
theorem power_sums_eq (s : RotationState) :
    (s.powerSums s.powers).rows =
      packedPowerRows (fun v ↦ rotatedProducts v (recordPower v)) s.rows := by
  simp only [RotationState.powerSums, RotationState.powers, List.zipWith_map_right,
    List.zipWith_self, powerFold, List.foldr_map, packedPowerRows]
  rfl

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
