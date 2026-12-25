/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateRows
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFourthBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFourthBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFourthChirpData
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFourthBins
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFourthChirpData
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateRows
import Mathlib.Tactic.Eval

/-! # Starting state of the transform from 1200 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release each group before checking the next one.
set_option Elab.async false

/-- The proposed starting state for the group beginning at row 0. -/
private def fourthSlice0 : RotationState :=
  ⟨eval% startRows fourthChirpData part0⟩

/-- Check the group beginning at row 0 directly against its source records. -/
private theorem checked0 : startRows fourthChirpData part0 = fourthSlice0.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 2. -/
private def fourthSlice2 : RotationState :=
  ⟨eval% startRows fourthChirpData part2⟩

/-- Check the group beginning at row 2 directly against its source records. -/
private theorem checked2 : startRows fourthChirpData part2 = fourthSlice2.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 4. -/
private def fourthSlice4 : RotationState :=
  ⟨eval% startRows fourthChirpData part4⟩

/-- Check the group beginning at row 4 directly against its source records. -/
private theorem checked4 : startRows fourthChirpData part4 = fourthSlice4.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 6. -/
private def fourthSlice6 : RotationState :=
  ⟨eval% startRows fourthChirpData part6⟩

/-- Check the group beginning at row 6 directly against its source records. -/
private theorem checked6 : startRows fourthChirpData part6 = fourthSlice6.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 8. -/
private def fourthSlice8 : RotationState :=
  ⟨eval% startRows fourthChirpData part8⟩

/-- Check the group beginning at row 8 directly against its source records. -/
private theorem checked8 : startRows fourthChirpData part8 = fourthSlice8.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 10. -/
private def fourthSlice10 : RotationState :=
  ⟨eval% startRows fourthChirpData part10⟩

/-- Check the group beginning at row 10 directly against its source records. -/
private theorem checked10 : startRows fourthChirpData part10 = fourthSlice10.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 12. -/
private def fourthSlice12 : RotationState :=
  ⟨eval% startRows fourthChirpData part12⟩

/-- Check the group beginning at row 12 directly against its source records. -/
private theorem checked12 : startRows fourthChirpData part12 = fourthSlice12.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 14. -/
private def fourthSlice14 : RotationState :=
  ⟨eval% startRows fourthChirpData part14⟩

/-- Check the group beginning at row 14 directly against its source records. -/
private theorem checked14 : startRows fourthChirpData part14 = fourthSlice14.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 16. -/
private def fourthSlice16 : RotationState :=
  ⟨eval% startRows fourthChirpData part16⟩

/-- Check the group beginning at row 16 directly against its source records. -/
private theorem checked16 : startRows fourthChirpData part16 = fourthSlice16.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 18. -/
private def fourthSlice18 : RotationState :=
  ⟨eval% startRows fourthChirpData part18⟩

/-- Check the group beginning at row 18 directly against its source records. -/
private theorem checked18 : startRows fourthChirpData part18 = fourthSlice18.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 20. -/
private def fourthSlice20 : RotationState :=
  ⟨eval% startRows fourthChirpData part20⟩

/-- Check the group beginning at row 20 directly against its source records. -/
private theorem checked20 : startRows fourthChirpData part20 = fourthSlice20.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 22. -/
private def fourthSlice22 : RotationState :=
  ⟨eval% startRows fourthChirpData part22⟩

/-- Check the group beginning at row 22 directly against its source records. -/
private theorem checked22 : startRows fourthChirpData part22 = fourthSlice22.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 24. -/
private def fourthSlice24 : RotationState :=
  ⟨eval% startRows fourthChirpData part24⟩

/-- Check the group beginning at row 24 directly against its source records. -/
private theorem checked24 : startRows fourthChirpData part24 = fourthSlice24.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 26. -/
private def fourthSlice26 : RotationState :=
  ⟨eval% startRows fourthChirpData part26⟩

/-- Check the group beginning at row 26 directly against its source records. -/
private theorem checked26 : startRows fourthChirpData part26 = fourthSlice26.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 28. -/
private def fourthSlice28 : RotationState :=
  ⟨eval% startRows fourthChirpData part28⟩

/-- Check the group beginning at row 28 directly against its source records. -/
private theorem checked28 : startRows fourthChirpData part28 = fourthSlice28.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 30. -/
private def fourthSlice30 : RotationState :=
  ⟨eval% startRows fourthChirpData part30⟩

/-- Check the group beginning at row 30 directly against its source records. -/
private theorem checked30 : startRows fourthChirpData part30 = fourthSlice30.rows := by
  apply eq_of_beq
  decide +kernel

/-- Join the starting states of all 1335 columns in frequency order. -/
def fourthState0 : RotationState :=
  let s0 := fourthSlice0
  let s1 := s0.join fourthSlice2
  let s2 := s1.join fourthSlice4
  let s3 := s2.join fourthSlice6
  let s4 := s3.join fourthSlice8
  let s5 := s4.join fourthSlice10
  let s6 := s5.join fourthSlice12
  let s7 := s6.join fourthSlice14
  let s8 := s7.join fourthSlice16
  let s9 := s8.join fourthSlice18
  let s10 := s9.join fourthSlice20
  let s11 := s10.join fourthSlice22
  let s12 := s11.join fourthSlice24
  let s13 := s12.join fourthSlice26
  let s14 := s13.join fourthSlice28
  let s15 := s14.join fourthSlice30
  s15

/-- All groups agree with the original starting table before the first rotation. -/
theorem fourth_state_zero : fourthState0.Starts fourthChirpData fourthBinPlan := by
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
  have h15 := start_rows_append h14 checked30
  exact rotation_start_of_rows (n := 3072) h15

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
