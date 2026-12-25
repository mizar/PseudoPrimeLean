/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFourthBins
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalKernelWords
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFourthBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFourthChirpData
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalInitialRows
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFourthBins
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFourthChirpData
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalInitialRows
import Mathlib.Tactic.Eval

/-! # Initial samples for the transform from 1200 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release each group of input calculations before checking the next one.
set_option Elab.async false

/-- Candidate Taylor totals starting at row 0. -/
private def sums0 : List (List ℕ) :=
  eval% initialTotals fourthChirpData part0

/-- Check the totals directly against the initial columns from row 0. -/
private theorem checked0 : initialTotals fourthChirpData part0 = sums0 := by
  apply eq_of_beq
  decide +kernel

/-- Candidate Taylor totals starting at row 2. -/
private def sums2 : List (List ℕ) :=
  eval% initialTotals fourthChirpData part2

/-- Check the totals directly against the initial columns from row 2. -/
private theorem checked2 : initialTotals fourthChirpData part2 = sums2 := by
  apply eq_of_beq
  decide +kernel

/-- Candidate Taylor totals starting at row 4. -/
private def sums4 : List (List ℕ) :=
  eval% initialTotals fourthChirpData part4

/-- Check the totals directly against the initial columns from row 4. -/
private theorem checked4 : initialTotals fourthChirpData part4 = sums4 := by
  apply eq_of_beq
  decide +kernel

/-- Candidate Taylor totals starting at row 6. -/
private def sums6 : List (List ℕ) :=
  eval% initialTotals fourthChirpData part6

/-- Check the totals directly against the initial columns from row 6. -/
private theorem checked6 : initialTotals fourthChirpData part6 = sums6 := by
  apply eq_of_beq
  decide +kernel

/-- Candidate Taylor totals starting at row 8. -/
private def sums8 : List (List ℕ) :=
  eval% initialTotals fourthChirpData part8

/-- Check the totals directly against the initial columns from row 8. -/
private theorem checked8 : initialTotals fourthChirpData part8 = sums8 := by
  apply eq_of_beq
  decide +kernel

/-- Candidate Taylor totals starting at row 10. -/
private def sums10 : List (List ℕ) :=
  eval% initialTotals fourthChirpData part10

/-- Check the totals directly against the initial columns from row 10. -/
private theorem checked10 : initialTotals fourthChirpData part10 = sums10 := by
  apply eq_of_beq
  decide +kernel

/-- Candidate Taylor totals starting at row 12. -/
private def sums12 : List (List ℕ) :=
  eval% initialTotals fourthChirpData part12

/-- Check the totals directly against the initial columns from row 12. -/
private theorem checked12 : initialTotals fourthChirpData part12 = sums12 := by
  apply eq_of_beq
  decide +kernel

/-- Candidate Taylor totals starting at row 14. -/
private def sums14 : List (List ℕ) :=
  eval% initialTotals fourthChirpData part14

/-- Check the totals directly against the initial columns from row 14. -/
private theorem checked14 : initialTotals fourthChirpData part14 = sums14 := by
  apply eq_of_beq
  decide +kernel

/-- Candidate Taylor totals starting at row 16. -/
private def sums16 : List (List ℕ) :=
  eval% initialTotals fourthChirpData part16

/-- Check the totals directly against the initial columns from row 16. -/
private theorem checked16 : initialTotals fourthChirpData part16 = sums16 := by
  apply eq_of_beq
  decide +kernel

/-- Candidate Taylor totals starting at row 18. -/
private def sums18 : List (List ℕ) :=
  eval% initialTotals fourthChirpData part18

/-- Check the totals directly against the initial columns from row 18. -/
private theorem checked18 : initialTotals fourthChirpData part18 = sums18 := by
  apply eq_of_beq
  decide +kernel

/-- Candidate Taylor totals starting at row 20. -/
private def sums20 : List (List ℕ) :=
  eval% initialTotals fourthChirpData part20

/-- Check the totals directly against the initial columns from row 20. -/
private theorem checked20 : initialTotals fourthChirpData part20 = sums20 := by
  apply eq_of_beq
  decide +kernel

/-- Candidate Taylor totals starting at row 22. -/
private def sums22 : List (List ℕ) :=
  eval% initialTotals fourthChirpData part22

/-- Check the totals directly against the initial columns from row 22. -/
private theorem checked22 : initialTotals fourthChirpData part22 = sums22 := by
  apply eq_of_beq
  decide +kernel

/-- Candidate Taylor totals starting at row 24. -/
private def sums24 : List (List ℕ) :=
  eval% initialTotals fourthChirpData part24

/-- Check the totals directly against the initial columns from row 24. -/
private theorem checked24 : initialTotals fourthChirpData part24 = sums24 := by
  apply eq_of_beq
  decide +kernel

/-- Candidate Taylor totals starting at row 26. -/
private def sums26 : List (List ℕ) :=
  eval% initialTotals fourthChirpData part26

/-- Check the totals directly against the initial columns from row 26. -/
private theorem checked26 : initialTotals fourthChirpData part26 = sums26 := by
  apply eq_of_beq
  decide +kernel

/-- Candidate Taylor totals starting at row 28. -/
private def sums28 : List (List ℕ) :=
  eval% initialTotals fourthChirpData part28

/-- Check the totals directly against the initial columns from row 28. -/
private theorem checked28 : initialTotals fourthChirpData part28 = sums28 := by
  apply eq_of_beq
  decide +kernel

/-- Candidate Taylor totals starting at row 30. -/
private def sums30 : List (List ℕ) :=
  eval% initialTotals fourthChirpData part30

/-- Check the totals directly against the initial columns from row 30. -/
private theorem checked30 : initialTotals fourthChirpData part30 = sums30 := by
  apply eq_of_beq
  decide +kernel

/-- The first 4096 samples pass the ceiling 905/1000. Join the input groups
and verify the convolution with the precomputed kernel words. -/
theorem fourth_initial_check :
    binaryRecordCheck readInitial
        (recordRows fourthBinPlan.rows fun i ↦ firstRecord (startColumn (fourthChirpData i)))
        fourthBinPlan.padding 20400 905 =
      true := by
  have h0 := checked0
  have h1 := initial_totals_append h0 checked2
  have h2 := initial_totals_append h1 checked4
  have h3 := initial_totals_append h2 checked6
  have h4 := initial_totals_append h3 checked8
  have h5 := initial_totals_append h4 checked10
  have h6 := initial_totals_append h5 checked12
  have h7 := initial_totals_append h6 checked14
  have h8 := initial_totals_append h7 checked16
  have h9 := initial_totals_append h8 checked18
  have h10 := initial_totals_append h9 checked20
  have h11 := initial_totals_append h10 checked22
  have h12 := initial_totals_append h11 checked24
  have h13 := initial_totals_append h12 checked26
  have h14 := initial_totals_append h13 checked28
  have h15 := initial_totals_append h14 checked30
  exact initial_of_totals (n := 3072) (G := 20400) (t := 905) h15 (by decide +kernel)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
