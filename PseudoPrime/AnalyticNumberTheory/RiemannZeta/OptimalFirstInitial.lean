/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFirstBins
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalKernelWords
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFirstBins
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFirstChirpData
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalInitialRows
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFirstBins
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalFirstChirpData
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalInitialRows
import Mathlib.Tactic.Eval

/-! # Initial samples for the transform from 21 -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Release each group of input calculations before checking the next one.
set_option Elab.async false

/-- Candidate Taylor totals starting at row 0. -/
private def sums0 : List (List ℕ) :=
  eval% initialTotals firstChirpData part0

/-- Check the totals directly against the initial columns from row 0. -/
private theorem checked0 : initialTotals firstChirpData part0 = sums0 := by
  apply eq_of_beq
  decide +kernel

/-- Candidate Taylor totals starting at row 2. -/
private def sums2 : List (List ℕ) :=
  eval% initialTotals firstChirpData part2

/-- Check the totals directly against the initial columns from row 2. -/
private theorem checked2 : initialTotals firstChirpData part2 = sums2 := by
  apply eq_of_beq
  decide +kernel

/-- Candidate Taylor totals starting at row 4. -/
private def sums4 : List (List ℕ) :=
  eval% initialTotals firstChirpData part4

/-- Check the totals directly against the initial columns from row 4. -/
private theorem checked4 : initialTotals firstChirpData part4 = sums4 := by
  apply eq_of_beq
  decide +kernel

/-- Candidate Taylor totals starting at row 6. -/
private def sums6 : List (List ℕ) :=
  eval% initialTotals firstChirpData part6

/-- Check the totals directly against the initial columns from row 6. -/
private theorem checked6 : initialTotals firstChirpData part6 = sums6 := by
  apply eq_of_beq
  decide +kernel

/-- Candidate Taylor totals starting at row 8. -/
private def sums8 : List (List ℕ) :=
  eval% initialTotals firstChirpData part8

/-- Check the totals directly against the initial columns from row 8. -/
private theorem checked8 : initialTotals firstChirpData part8 = sums8 := by
  apply eq_of_beq
  decide +kernel

/-- Candidate Taylor totals starting at row 10. -/
private def sums10 : List (List ℕ) :=
  eval% initialTotals firstChirpData part10

/-- Check the totals directly against the initial columns from row 10. -/
private theorem checked10 : initialTotals firstChirpData part10 = sums10 := by
  apply eq_of_beq
  decide +kernel

/-- Candidate Taylor totals starting at row 12. -/
private def sums12 : List (List ℕ) :=
  eval% initialTotals firstChirpData part12

/-- Check the totals directly against the initial columns from row 12. -/
private theorem checked12 : initialTotals firstChirpData part12 = sums12 := by
  apply eq_of_beq
  decide +kernel

/-- Candidate Taylor totals starting at row 14. -/
private def sums14 : List (List ℕ) :=
  eval% initialTotals firstChirpData part14

/-- Check the totals directly against the initial columns from row 14. -/
private theorem checked14 : initialTotals firstChirpData part14 = sums14 := by
  apply eq_of_beq
  decide +kernel

/-- Candidate Taylor totals starting at row 16. -/
private def sums16 : List (List ℕ) :=
  eval% initialTotals firstChirpData part16

/-- Check the totals directly against the initial columns from row 16. -/
private theorem checked16 : initialTotals firstChirpData part16 = sums16 := by
  apply eq_of_beq
  decide +kernel

/-- Candidate Taylor totals starting at row 18. -/
private def sums18 : List (List ℕ) :=
  eval% initialTotals firstChirpData part18

/-- Check the totals directly against the initial columns from row 18. -/
private theorem checked18 : initialTotals firstChirpData part18 = sums18 := by
  apply eq_of_beq
  decide +kernel

/-- Candidate Taylor totals starting at row 20. -/
private def sums20 : List (List ℕ) :=
  eval% initialTotals firstChirpData part20

/-- Check the totals directly against the initial columns from row 20. -/
private theorem checked20 : initialTotals firstChirpData part20 = sums20 := by
  apply eq_of_beq
  decide +kernel

/-- Candidate Taylor totals starting at row 22. -/
private def sums22 : List (List ℕ) :=
  eval% initialTotals firstChirpData part22

/-- Check the totals directly against the initial columns from row 22. -/
private theorem checked22 : initialTotals firstChirpData part22 = sums22 := by
  apply eq_of_beq
  decide +kernel

/-- Candidate Taylor totals starting at row 24. -/
private def sums24 : List (List ℕ) :=
  eval% initialTotals firstChirpData part24

/-- Check the totals directly against the initial columns from row 24. -/
private theorem checked24 : initialTotals firstChirpData part24 = sums24 := by
  apply eq_of_beq
  decide +kernel

/-- Candidate Taylor totals starting at row 26. -/
private def sums26 : List (List ℕ) :=
  eval% initialTotals firstChirpData part26

/-- Check the totals directly against the initial columns from row 26. -/
private theorem checked26 : initialTotals firstChirpData part26 = sums26 := by
  apply eq_of_beq
  decide +kernel

/-- Candidate Taylor totals starting at row 28. -/
private def sums28 : List (List ℕ) :=
  eval% initialTotals firstChirpData part28

/-- Check the totals directly against the initial columns from row 28. -/
private theorem checked28 : initialTotals firstChirpData part28 = sums28 := by
  apply eq_of_beq
  decide +kernel

/-- Candidate Taylor totals starting at row 30. -/
private def sums30 : List (List ℕ) :=
  eval% initialTotals firstChirpData part30

/-- Check the totals directly against the initial columns from row 30. -/
private theorem checked30 : initialTotals firstChirpData part30 = sums30 := by
  apply eq_of_beq
  decide +kernel

/-- Candidate Taylor totals starting at row 32. -/
private def sums32 : List (List ℕ) :=
  eval% initialTotals firstChirpData part32

/-- Check the totals directly against the initial columns from row 32. -/
private theorem checked32 : initialTotals firstChirpData part32 = sums32 := by
  apply eq_of_beq
  decide +kernel

/-- The first 4096 samples pass the ceiling 899/1000. Join the input groups
and verify the convolution with the precomputed kernel words. -/
theorem first_initial_check :
    binaryRecordCheck readInitial
        (recordRows firstBinPlan.rows fun i ↦ firstRecord (startColumn (firstChirpData i)))
        firstBinPlan.padding 20600 899 =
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
  have h16 := initial_totals_append h15 checked32
  exact initial_of_totals (n := 3040) (G := 20600) (t := 899) h16 (by decide +kernel)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
