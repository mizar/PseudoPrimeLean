/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateRows
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdChirpData
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdBins
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalThirdChirpData
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateRows
import Mathlib.Tactic.Eval

/-! # Starting state of the transform from 700 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release each group before checking the next one.
set_option Elab.async false

/-- The proposed starting state for the group beginning at row 0. -/
private def thirdSlice0 : RotationState :=
  ⟨eval% startRows thirdChirpData part0⟩

/-- Check the group beginning at row 0 directly against its source records. -/
private theorem checked0 : startRows thirdChirpData part0 = thirdSlice0.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 2. -/
private def thirdSlice2 : RotationState :=
  ⟨eval% startRows thirdChirpData part2⟩

/-- Check the group beginning at row 2 directly against its source records. -/
private theorem checked2 : startRows thirdChirpData part2 = thirdSlice2.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 4. -/
private def thirdSlice4 : RotationState :=
  ⟨eval% startRows thirdChirpData part4⟩

/-- Check the group beginning at row 4 directly against its source records. -/
private theorem checked4 : startRows thirdChirpData part4 = thirdSlice4.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 6. -/
private def thirdSlice6 : RotationState :=
  ⟨eval% startRows thirdChirpData part6⟩

/-- Check the group beginning at row 6 directly against its source records. -/
private theorem checked6 : startRows thirdChirpData part6 = thirdSlice6.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 8. -/
private def thirdSlice8 : RotationState :=
  ⟨eval% startRows thirdChirpData part8⟩

/-- Check the group beginning at row 8 directly against its source records. -/
private theorem checked8 : startRows thirdChirpData part8 = thirdSlice8.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 10. -/
private def thirdSlice10 : RotationState :=
  ⟨eval% startRows thirdChirpData part10⟩

/-- Check the group beginning at row 10 directly against its source records. -/
private theorem checked10 : startRows thirdChirpData part10 = thirdSlice10.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 12. -/
private def thirdSlice12 : RotationState :=
  ⟨eval% startRows thirdChirpData part12⟩

/-- Check the group beginning at row 12 directly against its source records. -/
private theorem checked12 : startRows thirdChirpData part12 = thirdSlice12.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 14. -/
private def thirdSlice14 : RotationState :=
  ⟨eval% startRows thirdChirpData part14⟩

/-- Check the group beginning at row 14 directly against its source records. -/
private theorem checked14 : startRows thirdChirpData part14 = thirdSlice14.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 16. -/
private def thirdSlice16 : RotationState :=
  ⟨eval% startRows thirdChirpData part16⟩

/-- Check the group beginning at row 16 directly against its source records. -/
private theorem checked16 : startRows thirdChirpData part16 = thirdSlice16.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 18. -/
private def thirdSlice18 : RotationState :=
  ⟨eval% startRows thirdChirpData part18⟩

/-- Check the group beginning at row 18 directly against its source records. -/
private theorem checked18 : startRows thirdChirpData part18 = thirdSlice18.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 20. -/
private def thirdSlice20 : RotationState :=
  ⟨eval% startRows thirdChirpData part20⟩

/-- Check the group beginning at row 20 directly against its source records. -/
private theorem checked20 : startRows thirdChirpData part20 = thirdSlice20.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 22. -/
private def thirdSlice22 : RotationState :=
  ⟨eval% startRows thirdChirpData part22⟩

/-- Check the group beginning at row 22 directly against its source records. -/
private theorem checked22 : startRows thirdChirpData part22 = thirdSlice22.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 24. -/
private def thirdSlice24 : RotationState :=
  ⟨eval% startRows thirdChirpData part24⟩

/-- Check the group beginning at row 24 directly against its source records. -/
private theorem checked24 : startRows thirdChirpData part24 = thirdSlice24.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 26. -/
private def thirdSlice26 : RotationState :=
  ⟨eval% startRows thirdChirpData part26⟩

/-- Check the group beginning at row 26 directly against its source records. -/
private theorem checked26 : startRows thirdChirpData part26 = thirdSlice26.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 28. -/
private def thirdSlice28 : RotationState :=
  ⟨eval% startRows thirdChirpData part28⟩

/-- Check the group beginning at row 28 directly against its source records. -/
private theorem checked28 : startRows thirdChirpData part28 = thirdSlice28.rows := by
  apply eq_of_beq
  decide +kernel

/-- Join the starting states of all 3500 columns in frequency order. -/
def thirdState0 : RotationState :=
  let s0 := thirdSlice0
  let s1 := s0.join thirdSlice2
  let s2 := s1.join thirdSlice4
  let s3 := s2.join thirdSlice6
  let s4 := s3.join thirdSlice8
  let s5 := s4.join thirdSlice10
  let s6 := s5.join thirdSlice12
  let s7 := s6.join thirdSlice14
  let s8 := s7.join thirdSlice16
  let s9 := s8.join thirdSlice18
  let s10 := s9.join thirdSlice20
  let s11 := s10.join thirdSlice22
  let s12 := s11.join thirdSlice24
  let s13 := s12.join thirdSlice26
  let s14 := s13.join thirdSlice28
  s14

/-- All groups agree with the original starting table before the first rotation. -/
theorem third_state_zero : thirdState0.Starts thirdChirpData thirdBinPlan := by
  have h0 := checked0
  have h1 := start_rows_append h0 checked2
  have h2 := start_rows_append h1 checked4
  have h3 := start_rows_append h2 checked6
  have h4 := start_rows_append h3 checked8
  have h5 := start_rows_append h4 checked10
  have h6 := start_rows_append h5 checked12
  have h7 := start_rows_append h6 checked14
  have h8 := start_rows_append h7 checked16
  have h9 := start_rows_append h8 checked18
  have h10 := start_rows_append h9 checked20
  have h11 := start_rows_append h10 checked22
  have h12 := start_rows_append h11 checked24
  have h13 := start_rows_append h12 checked26
  have h14 := start_rows_append h13 checked28
  exact rotation_start_of_rows (n := 3168) h14

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
