/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalRotationState

/-! # Compact storage for proposed rotation snapshots -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Split a candidate word w into 6400-bit pieces, least significant first.
This avoids emitting large decimal literals when compiling kernels and rotation snapshots. -/
def wordPages (w : ℕ) : List ℕ :=
  (List.range (w.log2 / 6400 + 1)).map fun i ↦ (w >>> (6400 * i)) &&& (2 ^ 6400 - 1)

/-- Assemble the supplied pieces at spacing 6400 bits. The relevant kernel or
snapshot equality checks the reconstructed word, independently of page generation. -/
def joinPages (pages : List ℕ) : ℕ :=
  pages.foldr (fun p w ↦ Nat.add p (Nat.shiftLeft w 6400)) 0

/-- Store one row in a single natural number, placing the first bin at the low end.
A bin starts with a four-bit count followed by that many 440-bit records.
This function only proposes data. The step test verifies every decoded entry. -/
def packStateRow (row : List (List ℕ)) : ℕ :=
  row.foldr (fun bin tail ↦ bin.length + ((bin.foldr (fun v rest ↦ v + (rest <<< 440)) tail) <<< 4))
    0

/-- Decode the next count and extract exactly that many records from a row.
The number of bins is specified separately to preserve trailing empty bins. -/
def unpackStateRow : ℕ → ℕ → List (List ℕ)
  | 0, _ => []
  | n + 1, w =>
    let c := Nat.land w 15
    let bin :=
      (List.range c).map fun j ↦
        Nat.land (Nat.shiftRight w (Nat.add 4 (Nat.mul 440 j))) (2 ^ 440 - 1)
    bin :: unpackStateRow n (Nat.shiftRight w (Nat.add 4 (Nat.mul 440 c)))

/-- Propose the next state in one word per row. The verifier separately
recomputes the rotations and checks all records and output bounds. -/
def RotationState.nextWords (s : RotationState) : List ℕ :=
  (advanceRows s.rows).map packStateRow

/-- Reconstruct 32 bins in every row. No condition on the words is
assumed until the kernel has checked the full transition. -/
def RotationState.ofWords (ws : List ℕ) : RotationState :=
  ⟨ws.map (unpackStateRow 32)⟩

/-- Propose the next snapshot of s with each packed row divided into pages.
The rotations are still checked against all records of the reconstructed state. -/
def RotationState.nextPages (s : RotationState) : List (List ℕ) :=
  s.nextWords.map wordPages

/-- Recover each row from the supplied pages and read its 32 bins. The verifier
compares these records with the independent updates before using the snapshot. -/
def RotationState.ofPages (ps : List (List ℕ)) : RotationState :=
  RotationState.ofWords (ps.map joinPages)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
