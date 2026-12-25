/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateRows
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondChirpData
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondBins
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondChirpData
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateRows
import Mathlib.Tactic.Eval

/-! # Starting state of the transform from 200 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release each group before checking the next one.
set_option Elab.async false

/-- The proposed starting state for the group beginning at row 0. -/
private def secondSlice0 : RotationState :=
  ⟨eval% startRows secondChirpData part0⟩

/-- Check the group beginning at row 0 directly against its source records. -/
private theorem checked0 : startRows secondChirpData part0 = secondSlice0.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 2. -/
private def secondSlice2 : RotationState :=
  ⟨eval% startRows secondChirpData part2⟩

/-- Check the group beginning at row 2 directly against its source records. -/
private theorem checked2 : startRows secondChirpData part2 = secondSlice2.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 4. -/
private def secondSlice4 : RotationState :=
  ⟨eval% startRows secondChirpData part4⟩

/-- Check the group beginning at row 4 directly against its source records. -/
private theorem checked4 : startRows secondChirpData part4 = secondSlice4.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 6. -/
private def secondSlice6 : RotationState :=
  ⟨eval% startRows secondChirpData part6⟩

/-- Check the group beginning at row 6 directly against its source records. -/
private theorem checked6 : startRows secondChirpData part6 = secondSlice6.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 8. -/
private def secondSlice8 : RotationState :=
  ⟨eval% startRows secondChirpData part8⟩

/-- Check the group beginning at row 8 directly against its source records. -/
private theorem checked8 : startRows secondChirpData part8 = secondSlice8.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 10. -/
private def secondSlice10 : RotationState :=
  ⟨eval% startRows secondChirpData part10⟩

/-- Check the group beginning at row 10 directly against its source records. -/
private theorem checked10 : startRows secondChirpData part10 = secondSlice10.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 12. -/
private def secondSlice12 : RotationState :=
  ⟨eval% startRows secondChirpData part12⟩

/-- Check the group beginning at row 12 directly against its source records. -/
private theorem checked12 : startRows secondChirpData part12 = secondSlice12.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 14. -/
private def secondSlice14 : RotationState :=
  ⟨eval% startRows secondChirpData part14⟩

/-- Check the group beginning at row 14 directly against its source records. -/
private theorem checked14 : startRows secondChirpData part14 = secondSlice14.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 16. -/
private def secondSlice16 : RotationState :=
  ⟨eval% startRows secondChirpData part16⟩

/-- Check the group beginning at row 16 directly against its source records. -/
private theorem checked16 : startRows secondChirpData part16 = secondSlice16.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 18. -/
private def secondSlice18 : RotationState :=
  ⟨eval% startRows secondChirpData part18⟩

/-- Check the group beginning at row 18 directly against its source records. -/
private theorem checked18 : startRows secondChirpData part18 = secondSlice18.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 20. -/
private def secondSlice20 : RotationState :=
  ⟨eval% startRows secondChirpData part20⟩

/-- Check the group beginning at row 20 directly against its source records. -/
private theorem checked20 : startRows secondChirpData part20 = secondSlice20.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 22. -/
private def secondSlice22 : RotationState :=
  ⟨eval% startRows secondChirpData part22⟩

/-- Check the group beginning at row 22 directly against its source records. -/
private theorem checked22 : startRows secondChirpData part22 = secondSlice22.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 24. -/
private def secondSlice24 : RotationState :=
  ⟨eval% startRows secondChirpData part24⟩

/-- Check the group beginning at row 24 directly against its source records. -/
private theorem checked24 : startRows secondChirpData part24 = secondSlice24.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 26. -/
private def secondSlice26 : RotationState :=
  ⟨eval% startRows secondChirpData part26⟩

/-- Check the group beginning at row 26 directly against its source records. -/
private theorem checked26 : startRows secondChirpData part26 = secondSlice26.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 28. -/
private def secondSlice28 : RotationState :=
  ⟨eval% startRows secondChirpData part28⟩

/-- Check the group beginning at row 28 directly against its source records. -/
private theorem checked28 : startRows secondChirpData part28 = secondSlice28.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 30. -/
private def secondSlice30 : RotationState :=
  ⟨eval% startRows secondChirpData part30⟩

/-- Check the group beginning at row 30 directly against its source records. -/
private theorem checked30 : startRows secondChirpData part30 = secondSlice30.rows := by
  apply eq_of_beq
  decide +kernel

/-- Join the starting states of all 5500 columns in frequency order. -/
def secondState0 : RotationState :=
  let s0 := secondSlice0
  let s1 := s0.join secondSlice2
  let s2 := s1.join secondSlice4
  let s3 := s2.join secondSlice6
  let s4 := s3.join secondSlice8
  let s5 := s4.join secondSlice10
  let s6 := s5.join secondSlice12
  let s7 := s6.join secondSlice14
  let s8 := s7.join secondSlice16
  let s9 := s8.join secondSlice18
  let s10 := s9.join secondSlice20
  let s11 := s10.join secondSlice22
  let s12 := s11.join secondSlice24
  let s13 := s12.join secondSlice26
  let s14 := s13.join secondSlice28
  let s15 := s14.join secondSlice30
  s15

/-- All groups agree with the original starting table before the first rotation. -/
theorem second_state_zero : secondState0.Starts secondChirpData secondBinPlan := by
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
