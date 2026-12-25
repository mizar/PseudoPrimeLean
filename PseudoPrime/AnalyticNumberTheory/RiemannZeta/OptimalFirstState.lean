/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateRows
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFirstBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFirstBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFirstChirpData
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFirstBins
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFirstChirpData
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateRows
import Mathlib.Tactic.Eval

/-! # Starting state of the transform from 21 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release each group before checking the next one.
set_option Elab.async false

/-- The proposed starting state for the group beginning at row 0. -/
private def firstSlice0 : RotationState :=
  ⟨eval% startRows firstChirpData part0⟩

/-- Check the group beginning at row 0 directly against its source records. -/
private theorem checked0 : startRows firstChirpData part0 = firstSlice0.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 2. -/
private def firstSlice2 : RotationState :=
  ⟨eval% startRows firstChirpData part2⟩

/-- Check the group beginning at row 2 directly against its source records. -/
private theorem checked2 : startRows firstChirpData part2 = firstSlice2.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 4. -/
private def firstSlice4 : RotationState :=
  ⟨eval% startRows firstChirpData part4⟩

/-- Check the group beginning at row 4 directly against its source records. -/
private theorem checked4 : startRows firstChirpData part4 = firstSlice4.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 6. -/
private def firstSlice6 : RotationState :=
  ⟨eval% startRows firstChirpData part6⟩

/-- Check the group beginning at row 6 directly against its source records. -/
private theorem checked6 : startRows firstChirpData part6 = firstSlice6.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 8. -/
private def firstSlice8 : RotationState :=
  ⟨eval% startRows firstChirpData part8⟩

/-- Check the group beginning at row 8 directly against its source records. -/
private theorem checked8 : startRows firstChirpData part8 = firstSlice8.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 10. -/
private def firstSlice10 : RotationState :=
  ⟨eval% startRows firstChirpData part10⟩

/-- Check the group beginning at row 10 directly against its source records. -/
private theorem checked10 : startRows firstChirpData part10 = firstSlice10.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 12. -/
private def firstSlice12 : RotationState :=
  ⟨eval% startRows firstChirpData part12⟩

/-- Check the group beginning at row 12 directly against its source records. -/
private theorem checked12 : startRows firstChirpData part12 = firstSlice12.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 14. -/
private def firstSlice14 : RotationState :=
  ⟨eval% startRows firstChirpData part14⟩

/-- Check the group beginning at row 14 directly against its source records. -/
private theorem checked14 : startRows firstChirpData part14 = firstSlice14.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 16. -/
private def firstSlice16 : RotationState :=
  ⟨eval% startRows firstChirpData part16⟩

/-- Check the group beginning at row 16 directly against its source records. -/
private theorem checked16 : startRows firstChirpData part16 = firstSlice16.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 18. -/
private def firstSlice18 : RotationState :=
  ⟨eval% startRows firstChirpData part18⟩

/-- Check the group beginning at row 18 directly against its source records. -/
private theorem checked18 : startRows firstChirpData part18 = firstSlice18.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 20. -/
private def firstSlice20 : RotationState :=
  ⟨eval% startRows firstChirpData part20⟩

/-- Check the group beginning at row 20 directly against its source records. -/
private theorem checked20 : startRows firstChirpData part20 = firstSlice20.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 22. -/
private def firstSlice22 : RotationState :=
  ⟨eval% startRows firstChirpData part22⟩

/-- Check the group beginning at row 22 directly against its source records. -/
private theorem checked22 : startRows firstChirpData part22 = firstSlice22.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 24. -/
private def firstSlice24 : RotationState :=
  ⟨eval% startRows firstChirpData part24⟩

/-- Check the group beginning at row 24 directly against its source records. -/
private theorem checked24 : startRows firstChirpData part24 = firstSlice24.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 26. -/
private def firstSlice26 : RotationState :=
  ⟨eval% startRows firstChirpData part26⟩

/-- Check the group beginning at row 26 directly against its source records. -/
private theorem checked26 : startRows firstChirpData part26 = firstSlice26.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 28. -/
private def firstSlice28 : RotationState :=
  ⟨eval% startRows firstChirpData part28⟩

/-- Check the group beginning at row 28 directly against its source records. -/
private theorem checked28 : startRows firstChirpData part28 = firstSlice28.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 30. -/
private def firstSlice30 : RotationState :=
  ⟨eval% startRows firstChirpData part30⟩

/-- Check the group beginning at row 30 directly against its source records. -/
private theorem checked30 : startRows firstChirpData part30 = firstSlice30.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 32. -/
private def firstSlice32 : RotationState :=
  ⟨eval% startRows firstChirpData part32⟩

/-- Check the group beginning at row 32 directly against its source records. -/
private theorem checked32 : startRows firstChirpData part32 = firstSlice32.rows := by
  apply eq_of_beq
  decide +kernel

/-- Join the starting states of all 3500 columns in frequency order. -/
def firstState0 : RotationState :=
  let s0 := firstSlice0
  let s1 := s0.join firstSlice2
  let s2 := s1.join firstSlice4
  let s3 := s2.join firstSlice6
  let s4 := s3.join firstSlice8
  let s5 := s4.join firstSlice10
  let s6 := s5.join firstSlice12
  let s7 := s6.join firstSlice14
  let s8 := s7.join firstSlice16
  let s9 := s8.join firstSlice18
  let s10 := s9.join firstSlice20
  let s11 := s10.join firstSlice22
  let s12 := s11.join firstSlice24
  let s13 := s12.join firstSlice26
  let s14 := s13.join firstSlice28
  let s15 := s14.join firstSlice30
  let s16 := s15.join firstSlice32
  s16

/-- All groups agree with the original starting table before the first rotation. -/
theorem first_state_zero : firstState0.Starts firstChirpData firstBinPlan := by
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
  have h16 := start_rows_append h15 checked32
  exact rotation_start_of_rows (n := 3040) h16

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
