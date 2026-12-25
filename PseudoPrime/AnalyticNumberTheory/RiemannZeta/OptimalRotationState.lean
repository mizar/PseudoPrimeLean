/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpRecords

/-! # State and update of the packed rotation records -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- A proposed state between two block checks. The rows contain the translated
amplitudes, multipliers and residuals in the original frequency order.
The initial equality and successive runs tie each state to its index. -/
structure RotationState where
  /-- Packed rows before the next rotation, omitting the empty suffix. -/
  rows : List (List (List ℕ))

/-- Advance the two low fields by one rounded rotation. Preserve the multiplier
and residual above bit 175 without unpacking them a second time. -/
def advanceRecord (v : ℕ) : ℕ :=
  let u := readRotation v
  columnJoin u.1 (columnJoin u.2.1 (v >>> 176) 88) 88

/-- Every row keeps its original bin order. Only the two amplitude fields
change from block k to block k+1. -/
def advanceRows (rows : List (List (List ℕ))) : List (List (List ℕ)) :=
  rows.map (List.map (List.map advanceRecord))

/-- Advance every record in a snapshot without storing a second copy as a literal. -/
def RotationState.forward (s : RotationState) : RotationState :=
  ⟨advanceRows s.rows⟩

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
