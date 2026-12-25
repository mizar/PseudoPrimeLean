/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateRows
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalLastBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalLastBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalLastChirpData
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalLastBins
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalLastChirpData
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateRows
import Mathlib.Tactic.Eval

/-! # Starting state of the transform from 1600 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release each group before checking the next one.
set_option Elab.async false

/-- The proposed starting state for the group beginning at row 0. -/
private def lastSlice0 : RotationState :=
  ⟨eval% startRows lastChirpData part0⟩

/-- Check the group beginning at row 0 directly against its source records. -/
private theorem checked0 : startRows lastChirpData part0 = lastSlice0.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 2. -/
private def lastSlice2 : RotationState :=
  ⟨eval% startRows lastChirpData part2⟩

/-- Check the group beginning at row 2 directly against its source records. -/
private theorem checked2 : startRows lastChirpData part2 = lastSlice2.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 4. -/
private def lastSlice4 : RotationState :=
  ⟨eval% startRows lastChirpData part4⟩

/-- Check the group beginning at row 4 directly against its source records. -/
private theorem checked4 : startRows lastChirpData part4 = lastSlice4.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 6. -/
private def lastSlice6 : RotationState :=
  ⟨eval% startRows lastChirpData part6⟩

/-- Check the group beginning at row 6 directly against its source records. -/
private theorem checked6 : startRows lastChirpData part6 = lastSlice6.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 8. -/
private def lastSlice8 : RotationState :=
  ⟨eval% startRows lastChirpData part8⟩

/-- Check the group beginning at row 8 directly against its source records. -/
private theorem checked8 : startRows lastChirpData part8 = lastSlice8.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 10. -/
private def lastSlice10 : RotationState :=
  ⟨eval% startRows lastChirpData part10⟩

/-- Check the group beginning at row 10 directly against its source records. -/
private theorem checked10 : startRows lastChirpData part10 = lastSlice10.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 12. -/
private def lastSlice12 : RotationState :=
  ⟨eval% startRows lastChirpData part12⟩

/-- Check the group beginning at row 12 directly against its source records. -/
private theorem checked12 : startRows lastChirpData part12 = lastSlice12.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 14. -/
private def lastSlice14 : RotationState :=
  ⟨eval% startRows lastChirpData part14⟩

/-- Check the group beginning at row 14 directly against its source records. -/
private theorem checked14 : startRows lastChirpData part14 = lastSlice14.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 16. -/
private def lastSlice16 : RotationState :=
  ⟨eval% startRows lastChirpData part16⟩

/-- Check the group beginning at row 16 directly against its source records. -/
private theorem checked16 : startRows lastChirpData part16 = lastSlice16.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 18. -/
private def lastSlice18 : RotationState :=
  ⟨eval% startRows lastChirpData part18⟩

/-- Check the group beginning at row 18 directly against its source records. -/
private theorem checked18 : startRows lastChirpData part18 = lastSlice18.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 20. -/
private def lastSlice20 : RotationState :=
  ⟨eval% startRows lastChirpData part20⟩

/-- Check the group beginning at row 20 directly against its source records. -/
private theorem checked20 : startRows lastChirpData part20 = lastSlice20.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 22. -/
private def lastSlice22 : RotationState :=
  ⟨eval% startRows lastChirpData part22⟩

/-- Check the group beginning at row 22 directly against its source records. -/
private theorem checked22 : startRows lastChirpData part22 = lastSlice22.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 24. -/
private def lastSlice24 : RotationState :=
  ⟨eval% startRows lastChirpData part24⟩

/-- Check the group beginning at row 24 directly against its source records. -/
private theorem checked24 : startRows lastChirpData part24 = lastSlice24.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 26. -/
private def lastSlice26 : RotationState :=
  ⟨eval% startRows lastChirpData part26⟩

/-- Check the group beginning at row 26 directly against its source records. -/
private theorem checked26 : startRows lastChirpData part26 = lastSlice26.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 28. -/
private def lastSlice28 : RotationState :=
  ⟨eval% startRows lastChirpData part28⟩

/-- Check the group beginning at row 28 directly against its source records. -/
private theorem checked28 : startRows lastChirpData part28 = lastSlice28.rows := by
  apply eq_of_beq
  decide +kernel

/-- The proposed starting state for the group beginning at row 30. -/
private def lastSlice30 : RotationState :=
  ⟨eval% startRows lastChirpData part30⟩

/-- Check the group beginning at row 30 directly against its source records. -/
private theorem checked30 : startRows lastChirpData part30 = lastSlice30.rows := by
  apply eq_of_beq
  decide +kernel

/-- Join the starting states of all 480 columns in frequency order. -/
def lastState0 : RotationState :=
  let s0 := lastSlice0
  let s1 := s0.join lastSlice2
  let s2 := s1.join lastSlice4
  let s3 := s2.join lastSlice6
  let s4 := s3.join lastSlice8
  let s5 := s4.join lastSlice10
  let s6 := s5.join lastSlice12
  let s7 := s6.join lastSlice14
  let s8 := s7.join lastSlice16
  let s9 := s8.join lastSlice18
  let s10 := s9.join lastSlice20
  let s11 := s10.join lastSlice22
  let s12 := s11.join lastSlice24
  let s13 := s12.join lastSlice26
  let s14 := s13.join lastSlice28
  let s15 := s14.join lastSlice30
  s15

/-- All groups agree with the original starting table before the first rotation. -/
theorem last_state_zero : lastState0.Starts lastChirpData lastBinPlan := by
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
