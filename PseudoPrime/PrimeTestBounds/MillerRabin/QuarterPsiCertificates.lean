/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.NumberTheory.Chebyshev
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPsiLogSegment
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPsiRowsLower

/-! # Shared integer log-sum certificates for the QuarterPsi cutoffs -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Rejoin the two portions of a split part before the remaining rows. -/
private theorem take_drop_append {α : Type} (rows : List α) (k : ℕ) (tail : List α) :
    rows.take k ++ (rows.drop k ++ tail) = rows ++ tail := by
  rw [← List.append_assoc, List.take_append_drop]

/-- The portion of block 0 with keys in (0, 1399]. -/
private noncomputable def psiRows0_0 : List EulerTickRow :=
  centerTicks0Part0 ++ centerTicks0Part1 ++ centerTicks0Part2 ++ centerTicks0Part3 ++
    centerTicks0Part4 ++
    centerTicks0Part5 ++
    centerTicks0Part6 ++
    centerTicks0Part7 ++
    centerTicks0Part8 ++
    centerTicks0Part9 ++
    centerTicks0Part10 ++
    centerTicks0Part11 ++
    centerTicks0Part12

/-- Check the interval, grid and exact log total of this portion. -/
private theorem psiRows0_0_check :
    psiSegmentCheck 0 1399 psiRows0_0 13854491983572447875 = true := by decide +kernel

/-- The checked segments of block 0 in their original order. -/
private noncomputable def psiBlock0 : List PsiLogSegment :=
  [psiLogSegment psiRows0_0_check]

/-- Joining the segments gives exactly the original block. -/
private theorem psi_block0_rows : (psiBlock0.flatMap PsiLogSegment.rows) = centerRows0 := by
  simp only [psiBlock0, List.flatMap_cons, List.flatMap_nil, psiLogSegment, List.append_nil,
    centerRows0, psiRows0_0, List.append_assoc]

/-- The portion of block 250 with keys in (1399, 3299]. -/
private noncomputable def psiRows250_0 : List EulerTickRow :=
  centerTicks250Part0 ++ centerTicks250Part1 ++ centerTicks250Part2 ++ centerTicks250Part3 ++
    centerTicks250Part4 ++
    centerTicks250Part5 ++
    centerTicks250Part6 ++
    centerTicks250Part7 ++
    centerTicks250Part8 ++
    centerTicks250Part9 ++
    centerTicks250Part10 ++
    centerTicks250Part11 ++
    centerTicks250Part12

/-- Check the interval, grid and exact log total of this portion. -/
private theorem psiRows250_0_check :
    psiSegmentCheck 1399 3299 psiRows250_0 18830062818828545297 = true := by decide +kernel

/-- The checked segments of block 250 in their original order. -/
private noncomputable def psiBlock250 : List PsiLogSegment :=
  [psiLogSegment psiRows250_0_check]

/-- Joining the segments gives exactly the original block. -/
private theorem psi_block250_rows : (psiBlock250.flatMap PsiLogSegment.rows) = centerRows250 := by
  simp only [psiBlock250, List.flatMap_cons, List.flatMap_nil, psiLogSegment, List.append_nil,
    centerRows250, psiRows250_0, List.append_assoc]

/-- The portion of block 500 with keys in (3299, 5333]. -/
private noncomputable def psiRows500_0 : List EulerTickRow :=
  centerTicks500Part0 ++ centerTicks500Part1 ++ centerTicks500Part2 ++ centerTicks500Part3 ++
    centerTicks500Part4 ++
    centerTicks500Part5 ++
    centerTicks500Part6 ++
    centerTicks500Part7 ++
    centerTicks500Part8 ++
    centerTicks500Part9 ++
    centerTicks500Part10 ++
    centerTicks500Part11 ++
    centerTicks500Part12

/-- Check the interval, grid and exact log total of this portion. -/
private theorem psiRows500_0_check :
    psiSegmentCheck 3299 5333 psiRows500_0 20543672666808396854 = true := by decide +kernel

/-- The checked segments of block 500 in their original order. -/
private noncomputable def psiBlock500 : List PsiLogSegment :=
  [psiLogSegment psiRows500_0_check]

/-- Joining the segments gives exactly the original block. -/
private theorem psi_block500_rows : (psiBlock500.flatMap PsiLogSegment.rows) = centerRows500 := by
  simp only [psiBlock500, List.flatMap_cons, List.flatMap_nil, psiLogSegment, List.append_nil,
    centerRows500, psiRows500_0, List.append_assoc]

/-- The portion of block 750 with keys in (5333, 7517]. -/
private noncomputable def psiRows750_0 : List EulerTickRow :=
  centerTicks750Part0 ++ centerTicks750Part1 ++ centerTicks750Part2 ++ centerTicks750Part3 ++
    centerTicks750Part4 ++
    centerTicks750Part5 ++
    centerTicks750Part6 ++
    centerTicks750Part7 ++
    centerTicks750Part8 ++
    centerTicks750Part9 ++
    centerTicks750Part10 ++
    centerTicks750Part11 ++
    centerTicks750Part12

/-- Check the interval, grid and exact log total of this portion. -/
private theorem psiRows750_0_check :
    psiSegmentCheck 5333 7517 psiRows750_0 21675319993396208195 = true := by decide +kernel

/-- The checked segments of block 750 in their original order. -/
private noncomputable def psiBlock750 : List PsiLogSegment :=
  [psiLogSegment psiRows750_0_check]

/-- Joining the segments gives exactly the original block. -/
private theorem psi_block750_rows : (psiBlock750.flatMap PsiLogSegment.rows) = centerRows750 := by
  simp only [psiBlock750, List.flatMap_cons, List.flatMap_nil, psiLogSegment, List.append_nil,
    centerRows750, psiRows750_0, List.append_assoc]

/-- The portion of block 1000 with keys in (7517, 9721]. -/
private noncomputable def psiRows1000_0 : List EulerTickRow :=
  centerTicks1000Part0 ++ centerTicks1000Part1 ++ centerTicks1000Part2 ++ centerTicks1000Part3 ++
    centerTicks1000Part4 ++
    centerTicks1000Part5 ++
    centerTicks1000Part6 ++
    centerTicks1000Part7 ++
    centerTicks1000Part8 ++
    centerTicks1000Part9 ++
    centerTicks1000Part10 ++
    centerTicks1000Part11 ++
    centerTicks1000Part12

/-- Check the interval, grid and exact log total of this portion. -/
private theorem psiRows1000_0_check :
    psiSegmentCheck 7517 9721 psiRows1000_0 22471940510956346094 = true := by decide +kernel

/-- The checked segments of block 1000 in their original order. -/
private noncomputable def psiBlock1000 : List PsiLogSegment :=
  [psiLogSegment psiRows1000_0_check]

/-- Joining the segments gives exactly the original block. -/
private theorem psi_block1000_rows :
    (psiBlock1000.flatMap PsiLogSegment.rows) = centerRows1000 := by
  simp only [psiBlock1000, List.flatMap_cons, List.flatMap_nil, psiLogSegment, List.append_nil,
    centerRows1000, psiRows1000_0, List.append_assoc]

/-- The portion of block 1250 with keys in (9721, 12071]. -/
private noncomputable def psiRows1250_0 : List EulerTickRow :=
  centerTicks1250Part0 ++ centerTicks1250Part1 ++ centerTicks1250Part2 ++ centerTicks1250Part3 ++
    centerTicks1250Part4 ++
    centerTicks1250Part5 ++
    centerTicks1250Part6 ++
    centerTicks1250Part7 ++
    centerTicks1250Part8 ++
    centerTicks1250Part9 ++
    centerTicks1250Part10 ++
    centerTicks1250Part11 ++
    centerTicks1250Part12

/-- Check the interval, grid and exact log total of this portion. -/
private theorem psiRows1250_0_check :
    psiSegmentCheck 9721 12071 psiRows1250_0 23047264656370738444 = true := by decide +kernel

/-- The checked segments of block 1250 in their original order. -/
private noncomputable def psiBlock1250 : List PsiLogSegment :=
  [psiLogSegment psiRows1250_0_check]

/-- Joining the segments gives exactly the original block. -/
private theorem psi_block1250_rows :
    (psiBlock1250.flatMap PsiLogSegment.rows) = centerRows1250 := by
  simp only [psiBlock1250, List.flatMap_cons, List.flatMap_nil, psiLogSegment, List.append_nil,
    centerRows1250, psiRows1250_0, List.append_assoc]

/-- The portion of block 1500 with keys in (12071, 14437]. -/
private noncomputable def psiRows1500_0 : List EulerTickRow :=
  centerTicks1500Part0 ++ centerTicks1500Part1 ++ centerTicks1500Part2 ++ centerTicks1500Part3 ++
    centerTicks1500Part4 ++
    centerTicks1500Part5 ++
    centerTicks1500Part6 ++
    centerTicks1500Part7 ++
    centerTicks1500Part8 ++
    centerTicks1500Part9 ++
    centerTicks1500Part10 ++
    centerTicks1500Part11 ++
    centerTicks1500Part12

/-- Check the interval, grid and exact log total of this portion. -/
private theorem psiRows1500_0_check :
    psiSegmentCheck 12071 14437 psiRows1500_0 23609935241663406101 = true := by decide +kernel

/-- The checked segments of block 1500 in their original order. -/
private noncomputable def psiBlock1500 : List PsiLogSegment :=
  [psiLogSegment psiRows1500_0_check]

/-- Joining the segments gives exactly the original block. -/
private theorem psi_block1500_rows :
    (psiBlock1500.flatMap PsiLogSegment.rows) = centerRows1500 := by
  simp only [psiBlock1500, List.flatMap_cons, List.flatMap_nil, psiLogSegment, List.append_nil,
    centerRows1500, psiRows1500_0, List.append_assoc]

/-- The portion of block 1750 with keys in (14437, 16787]. -/
private noncomputable def psiRows1750_0 : List EulerTickRow :=
  centerTicks1750Part0 ++ centerTicks1750Part1 ++ centerTicks1750Part2 ++ centerTicks1750Part3 ++
    centerTicks1750Part4 ++
    centerTicks1750Part5 ++
    centerTicks1750Part6 ++
    centerTicks1750Part7 ++
    centerTicks1750Part8 ++
    centerTicks1750Part9 ++
    centerTicks1750Part10 ++
    centerTicks1750Part11 ++
    centerTicks1750Part12

/-- Check the interval, grid and exact log total of this portion. -/
private theorem psiRows1750_0_check :
    psiSegmentCheck 14437 16787 psiRows1750_0 23841868254025870650 = true := by decide +kernel

/-- The checked segments of block 1750 in their original order. -/
private noncomputable def psiBlock1750 : List PsiLogSegment :=
  [psiLogSegment psiRows1750_0_check]

/-- Joining the segments gives exactly the original block. -/
private theorem psi_block1750_rows :
    (psiBlock1750.flatMap PsiLogSegment.rows) = centerRows1750 := by
  simp only [psiBlock1750, List.flatMap_cons, List.flatMap_nil, psiLogSegment, List.append_nil,
    centerRows1750, psiRows1750_0, List.append_assoc]

/-- The portion of block 2000 with keys in (16787, 19273]. -/
private noncomputable def psiRows2000_0 : List EulerTickRow :=
  centerTicks2000Part0 ++ centerTicks2000Part1 ++ centerTicks2000Part2 ++ centerTicks2000Part3 ++
    centerTicks2000Part4 ++
    centerTicks2000Part5 ++
    centerTicks2000Part6 ++
    centerTicks2000Part7 ++
    centerTicks2000Part8 ++
    centerTicks2000Part9 ++
    centerTicks2000Part10 ++
    centerTicks2000Part11 ++
    centerTicks2000Part12

/-- Check the interval, grid and exact log total of this portion. -/
private theorem psiRows2000_0_check :
    psiSegmentCheck 16787 19273 psiRows2000_0 24317346463847691875 = true := by decide +kernel

/-- The checked segments of block 2000 in their original order. -/
private noncomputable def psiBlock2000 : List PsiLogSegment :=
  [psiLogSegment psiRows2000_0_check]

/-- Joining the segments gives exactly the original block. -/
private theorem psi_block2000_rows :
    (psiBlock2000.flatMap PsiLogSegment.rows) = centerRows2000 := by
  simp only [psiBlock2000, List.flatMap_cons, List.flatMap_nil, psiLogSegment, List.append_nil,
    centerRows2000, psiRows2000_0, List.append_assoc]

/-- The portion of block 2250 with keys in (19273, 21683]. -/
private noncomputable def psiRows2250_0 : List EulerTickRow :=
  centerTicks2250Part0 ++ centerTicks2250Part1 ++ centerTicks2250Part2 ++ centerTicks2250Part3 ++
    centerTicks2250Part4 ++
    centerTicks2250Part5 ++
    centerTicks2250Part6 ++
    centerTicks2250Part7 ++
    centerTicks2250Part8 ++
    centerTicks2250Part9 ++
    centerTicks2250Part10 ++
    centerTicks2250Part11 ++
    centerTicks2250Part12

/-- Check the interval, grid and exact log total of this portion. -/
private theorem psiRows2250_0_check :
    psiSegmentCheck 19273 21683 psiRows2250_0 24678751744376590938 = true := by decide +kernel

/-- The checked segments of block 2250 in their original order. -/
private noncomputable def psiBlock2250 : List PsiLogSegment :=
  [psiLogSegment psiRows2250_0_check]

/-- Joining the segments gives exactly the original block. -/
private theorem psi_block2250_rows :
    (psiBlock2250.flatMap PsiLogSegment.rows) = centerRows2250 := by
  simp only [psiBlock2250, List.flatMap_cons, List.flatMap_nil, psiLogSegment, List.append_nil,
    centerRows2250, psiRows2250_0, List.append_assoc]

/-- The portion of block 2500 with keys in (21683, 24103]. -/
private noncomputable def psiRows2500_0 : List EulerTickRow :=
  centerTicks2500Part0 ++ centerTicks2500Part1 ++ centerTicks2500Part2 ++ centerTicks2500Part3 ++
    centerTicks2500Part4 ++
    centerTicks2500Part5 ++
    centerTicks2500Part6 ++
    centerTicks2500Part7 ++
    centerTicks2500Part8 ++
    centerTicks2500Part9 ++
    centerTicks2500Part10 ++
    centerTicks2500Part11 ++
    centerTicks2500Part12

/-- Check the interval, grid and exact log total of this portion. -/
private theorem psiRows2500_0_check :
    psiSegmentCheck 21683 24103 psiRows2500_0 24997210821634564424 = true := by decide +kernel

/-- The checked segments of block 2500 in their original order. -/
private noncomputable def psiBlock2500 : List PsiLogSegment :=
  [psiLogSegment psiRows2500_0_check]

/-- Joining the segments gives exactly the original block. -/
private theorem psi_block2500_rows :
    (psiBlock2500.flatMap PsiLogSegment.rows) = centerRows2500 := by
  simp only [psiBlock2500, List.flatMap_cons, List.flatMap_nil, psiLogSegment, List.append_nil,
    centerRows2500, psiRows2500_0, List.append_assoc]

/-- The portion of block 2750 with keys in (24103, 26701]. -/
private noncomputable def psiRows2750_0 : List EulerTickRow :=
  centerTicks2750Part0 ++ centerTicks2750Part1 ++ centerTicks2750Part2 ++ centerTicks2750Part3 ++
    centerTicks2750Part4 ++
    centerTicks2750Part5 ++
    centerTicks2750Part6 ++
    centerTicks2750Part7 ++
    centerTicks2750Part8 ++
    centerTicks2750Part9 ++
    centerTicks2750Part10 ++
    centerTicks2750Part11 ++
    centerTicks2750Part12

/-- Check the interval, grid and exact log total of this portion. -/
private theorem psiRows2750_0_check :
    psiSegmentCheck 24103 26701 psiRows2750_0 25189680279177117929 = true := by decide +kernel

/-- The checked segments of block 2750 in their original order. -/
private noncomputable def psiBlock2750 : List PsiLogSegment :=
  [psiLogSegment psiRows2750_0_check]

/-- Joining the segments gives exactly the original block. -/
private theorem psi_block2750_rows :
    (psiBlock2750.flatMap PsiLogSegment.rows) = centerRows2750 := by
  simp only [psiBlock2750, List.flatMap_cons, List.flatMap_nil, psiLogSegment, List.append_nil,
    centerRows2750, psiRows2750_0, List.append_assoc]

/-- The portion of block 3000 with keys in (26701, 29221]. -/
private noncomputable def psiRows3000_0 : List EulerTickRow :=
  centerTicks3000Part0 ++ centerTicks3000Part1 ++ centerTicks3000Part2 ++ centerTicks3000Part3 ++
    centerTicks3000Part4 ++
    centerTicks3000Part5 ++
    centerTicks3000Part6 ++
    centerTicks3000Part7 ++
    centerTicks3000Part8 ++
    centerTicks3000Part9 ++
    centerTicks3000Part10 ++
    centerTicks3000Part11 ++
    centerTicks3000Part12

/-- Check the interval, grid and exact log total of this portion. -/
private theorem psiRows3000_0_check :
    psiSegmentCheck 26701 29221 psiRows3000_0 25469231547428263920 = true := by decide +kernel

/-- The checked segments of block 3000 in their original order. -/
private noncomputable def psiBlock3000 : List PsiLogSegment :=
  [psiLogSegment psiRows3000_0_check]

/-- Joining the segments gives exactly the original block. -/
private theorem psi_block3000_rows :
    (psiBlock3000.flatMap PsiLogSegment.rows) = centerRows3000 := by
  simp only [psiBlock3000, List.flatMap_cons, List.flatMap_nil, psiLogSegment, List.append_nil,
    centerRows3000, psiRows3000_0, List.append_assoc]

/-- The portion of block 3250 with keys in (29221, 31883]. -/
private noncomputable def psiRows3250_0 : List EulerTickRow :=
  centerTicks3250Part0 ++ centerTicks3250Part1 ++ centerTicks3250Part2 ++ centerTicks3250Part3 ++
    centerTicks3250Part4 ++
    centerTicks3250Part5 ++
    centerTicks3250Part6 ++
    centerTicks3250Part7 ++
    centerTicks3250Part8 ++
    centerTicks3250Part9 ++
    centerTicks3250Part10 ++
    centerTicks3250Part11 ++
    centerTicks3250Part12

/-- Check the interval, grid and exact log total of this portion. -/
private theorem psiRows3250_0_check :
    psiSegmentCheck 29221 31883 psiRows3250_0 25697746098358420409 = true := by decide +kernel

/-- The checked segments of block 3250 in their original order. -/
private noncomputable def psiBlock3250 : List PsiLogSegment :=
  [psiLogSegment psiRows3250_0_check]

/-- Joining the segments gives exactly the original block. -/
private theorem psi_block3250_rows :
    (psiBlock3250.flatMap PsiLogSegment.rows) = centerRows3250 := by
  simp only [psiBlock3250, List.flatMap_cons, List.flatMap_nil, psiLogSegment, List.append_nil,
    centerRows3250, psiRows3250_0, List.append_assoc]

/-- The portion of block 3500 with keys in (31883, 34361]. -/
private noncomputable def psiRows3500_0 : List EulerTickRow :=
  centerTicks3500Part0 ++ centerTicks3500Part1 ++ centerTicks3500Part2 ++ centerTicks3500Part3 ++
    centerTicks3500Part4 ++
    centerTicks3500Part5 ++
    centerTicks3500Part6 ++
    centerTicks3500Part7 ++
    centerTicks3500Part8 ++
    centerTicks3500Part9 ++
    centerTicks3500Part10 ++
    centerTicks3500Part11 ++
    centerTicks3500Part12

/-- Check the interval, grid and exact log total of this portion. -/
private theorem psiRows3500_0_check :
    psiSegmentCheck 31883 34361 psiRows3500_0 25817853634134198475 = true := by decide +kernel

/-- The checked segments of block 3500 in their original order. -/
private noncomputable def psiBlock3500 : List PsiLogSegment :=
  [psiLogSegment psiRows3500_0_check]

/-- Joining the segments gives exactly the original block. -/
private theorem psi_block3500_rows :
    (psiBlock3500.flatMap PsiLogSegment.rows) = centerRows3500 := by
  simp only [psiBlock3500, List.flatMap_cons, List.flatMap_nil, psiLogSegment, List.append_nil,
    centerRows3500, psiRows3500_0, List.append_assoc]

/-- The portion of block 3750 with keys in (34361, 36973]. -/
private noncomputable def psiRows3750_0 : List EulerTickRow :=
  centerTicks3750Part0 ++ centerTicks3750Part1 ++ centerTicks3750Part2 ++ centerTicks3750Part3 ++
    centerTicks3750Part4 ++
    centerTicks3750Part5 ++
    centerTicks3750Part6 ++
    centerTicks3750Part7 ++
    centerTicks3750Part8 ++
    centerTicks3750Part9 ++
    centerTicks3750Part10 ++
    centerTicks3750Part11 ++
    centerTicks3750Part12

/-- Check the interval, grid and exact log total of this portion. -/
private theorem psiRows3750_0_check :
    psiSegmentCheck 34361 36973 psiRows3750_0 26153868232525765189 = true := by decide +kernel

/-- The checked segments of block 3750 in their original order. -/
private noncomputable def psiBlock3750 : List PsiLogSegment :=
  [psiLogSegment psiRows3750_0_check]

/-- Joining the segments gives exactly the original block. -/
private theorem psi_block3750_rows :
    (psiBlock3750.flatMap PsiLogSegment.rows) = centerRows3750 := by
  simp only [psiBlock3750, List.flatMap_cons, List.flatMap_nil, psiLogSegment, List.append_nil,
    centerRows3750, psiRows3750_0, List.append_assoc]

/-- The portion of block 4000 with keys in (36973, 39631]. -/
private noncomputable def psiRows4000_0 : List EulerTickRow :=
  centerTicks4000Part0 ++ centerTicks4000Part1 ++ centerTicks4000Part2 ++ centerTicks4000Part3 ++
    centerTicks4000Part4 ++
    centerTicks4000Part5 ++
    centerTicks4000Part6 ++
    centerTicks4000Part7 ++
    centerTicks4000Part8 ++
    centerTicks4000Part9 ++
    centerTicks4000Part10 ++
    centerTicks4000Part11 ++
    centerTicks4000Part12

/-- Check the interval, grid and exact log total of this portion. -/
private theorem psiRows4000_0_check :
    psiSegmentCheck 36973 39631 psiRows4000_0 26225425281647591757 = true := by decide +kernel

/-- The checked segments of block 4000 in their original order. -/
private noncomputable def psiBlock4000 : List PsiLogSegment :=
  [psiLogSegment psiRows4000_0_check]

/-- Joining the segments gives exactly the original block. -/
private theorem psi_block4000_rows :
    (psiBlock4000.flatMap PsiLogSegment.rows) = centerRows4000 := by
  simp only [psiBlock4000, List.flatMap_cons, List.flatMap_nil, psiLogSegment, List.append_nil,
    centerRows4000, psiRows4000_0, List.append_assoc]

/-- The portion of block 4250 with keys in (39631, 39760]. -/
private noncomputable def psiRows4250_0 : List EulerTickRow :=
  centerTicks4250Part0.take 10

/-- Check the interval, grid and exact log total of this portion. -/
private theorem psiRows4250_0_check :
    psiSegmentCheck 39631 39760 psiRows4250_0 1058914648810813841 = true := by decide +kernel

/-- The portion of block 4250 with keys in (39760, 40000]. -/
private noncomputable def psiRows4250_1 : List EulerTickRow :=
  centerTicks4250Part0.drop 10 ++ centerTicks4250Part1.take 15

/-- Check the interval, grid and exact log total of this portion. -/
private theorem psiRows4250_1_check :
    psiSegmentCheck 39760 40000 psiRows4250_1 2648352271258783924 = true := by decide +kernel

/-- The portion of block 4250 with keys in (40000, 40512]. -/
private noncomputable def psiRows4250_2 : List EulerTickRow :=
  centerTicks4250Part1.drop 15 ++ centerTicks4250Part2 ++ centerTicks4250Part3.take 19

/-- Check the interval, grid and exact log total of this portion. -/
private theorem psiRows4250_2_check :
    psiSegmentCheck 40000 40512 psiRows4250_2 4665279826928482708 = true := by decide +kernel

/-- The portion of block 4250 with keys in (40512, 41024]. -/
private noncomputable def psiRows4250_3 : List EulerTickRow :=
  centerTicks4250Part3.drop 19 ++ centerTicks4250Part4 ++ centerTicks4250Part5 ++
    centerTicks4250Part6.take 6

/-- Check the interval, grid and exact log total of this portion. -/
private theorem psiRows4250_3_check :
    psiSegmentCheck 40512 41024 psiRows4250_3 4989462323916138922 = true := by decide +kernel

/-- The portion of block 4250 with keys in (41024, 41536]. -/
private noncomputable def psiRows4250_4 : List EulerTickRow :=
  centerTicks4250Part6.drop 6 ++ centerTicks4250Part7 ++ centerTicks4250Part8.take 15

/-- Check the interval, grid and exact log total of this portion. -/
private theorem psiRows4250_4_check :
    psiSegmentCheck 41024 41536 psiRows4250_4 5207688175498439078 = true := by decide +kernel

/-- The portion of block 4250 with keys in (41536, 42048]. -/
private noncomputable def psiRows4250_5 : List EulerTickRow :=
  centerTicks4250Part8.drop 15 ++ centerTicks4250Part9 ++ centerTicks4250Part10 ++
    centerTicks4250Part11.take 9

/-- Check the interval, grid and exact log total of this portion. -/
private theorem psiRows4250_5_check :
    psiSegmentCheck 41536 42048 psiRows4250_5 5745877895374321254 = true := by decide +kernel

/-- The portion of block 4250 with keys in (42048, 42257]. -/
private noncomputable def psiRows4250_6 : List EulerTickRow :=
  centerTicks4250Part11.drop 9 ++ centerTicks4250Part12

/-- Check the interval, grid and exact log total of this portion. -/
private theorem psiRows4250_6_check :
    psiSegmentCheck 42048 42257 psiRows4250_6 2236343899821870797 = true := by decide +kernel

/-- The checked segments of block 4250 in their original order. -/
private noncomputable def psiBlock4250 : List PsiLogSegment :=
  [psiLogSegment psiRows4250_0_check, psiLogSegment psiRows4250_1_check,
    psiLogSegment psiRows4250_2_check, psiLogSegment psiRows4250_3_check,
    psiLogSegment psiRows4250_4_check, psiLogSegment psiRows4250_5_check,
    psiLogSegment psiRows4250_6_check]

/-- Joining the segments gives exactly the original block. -/
private theorem psi_block4250_rows :
    (psiBlock4250.flatMap PsiLogSegment.rows) = centerRows4250 := by
  simp only [psiBlock4250, List.flatMap_cons, List.flatMap_nil, psiLogSegment, List.append_nil,
    ← List.map_append, centerRows4250, psiRows4250_0, psiRows4250_1, psiRows4250_2, psiRows4250_3,
    psiRows4250_4, psiRows4250_5, psiRows4250_6, List.append_assoc, take_drop_append]

/-- The portion of block 4500 with keys in (42257, 42560]. -/
private noncomputable def psiRows4500_0 : List EulerTickRow :=
  centerTicks4500Part0 ++ centerTicks4500Part1.take 12

/-- Check the interval, grid and exact log total of this portion. -/
private theorem psiRows4500_0_check :
    psiSegmentCheck 42257 42560 psiRows4500_0 3409635156086852657 = true := by decide +kernel

/-- The portion of block 4500 with keys in (42560, 43072]. -/
private noncomputable def psiRows4500_1 : List EulerTickRow :=
  centerTicks4500Part1.drop 12 ++ centerTicks4500Part2 ++ centerTicks4500Part3 ++
    centerTicks4500Part4.take 4

/-- Check the interval, grid and exact log total of this portion. -/
private theorem psiRows4500_1_check :
    psiSegmentCheck 42560 43072 psiRows4500_1 5545653290714286770 = true := by decide +kernel

/-- The portion of block 4500 with keys in (43072, 43584]. -/
private noncomputable def psiRows4500_2 : List EulerTickRow :=
  centerTicks4500Part4.drop 4 ++ centerTicks4500Part5 ++ centerTicks4500Part6.take 2

/-- Check the interval, grid and exact log total of this portion. -/
private theorem psiRows4500_2_check :
    psiSegmentCheck 43072 43584 psiRows4500_2 4057201554184763096 = true := by decide +kernel

/-- The portion of block 4500 with keys in (43584, 44096]. -/
private noncomputable def psiRows4500_3 : List EulerTickRow :=
  centerTicks4500Part6.drop 2 ++ centerTicks4500Part7 ++ centerTicks4500Part8.take 11

/-- Check the interval, grid and exact log total of this portion. -/
private theorem psiRows4500_3_check :
    psiSegmentCheck 43584 44096 psiRows4500_3 5237306951772557765 = true := by decide +kernel

/-- The portion of block 4500 with keys in (44096, 44608]. -/
private noncomputable def psiRows4500_4 : List EulerTickRow :=
  centerTicks4500Part8.drop 11 ++ centerTicks4500Part9 ++ centerTicks4500Part10.take 18

/-- Check the interval, grid and exact log total of this portion. -/
private theorem psiRows4500_4_check :
    psiSegmentCheck 44096 44608 psiRows4500_4 4975352738855312260 = true := by decide +kernel

/-- The portion of block 4500 with keys in (44608, 44917]. -/
private noncomputable def psiRows4500_5 : List EulerTickRow :=
  centerTicks4500Part10.drop 18 ++ centerTicks4500Part11 ++ centerTicks4500Part12

/-- Check the interval, grid and exact log total of this portion. -/
private theorem psiRows4500_5_check :
    psiSegmentCheck 44608 44917 psiRows4500_5 3426878063286264998 = true := by decide +kernel

/-- The checked segments of block 4500 in their original order. -/
private noncomputable def psiBlock4500 : List PsiLogSegment :=
  [psiLogSegment psiRows4500_0_check, psiLogSegment psiRows4500_1_check,
    psiLogSegment psiRows4500_2_check, psiLogSegment psiRows4500_3_check,
    psiLogSegment psiRows4500_4_check, psiLogSegment psiRows4500_5_check]

/-- Joining the segments gives exactly the original block. -/
private theorem psi_block4500_rows :
    (psiBlock4500.flatMap PsiLogSegment.rows) = centerRows4500 := by
  simp only [psiBlock4500, List.flatMap_cons, List.flatMap_nil, psiLogSegment, List.append_nil,
    ← List.map_append, centerRows4500, psiRows4500_0, psiRows4500_1, psiRows4500_2, psiRows4500_3,
    psiRows4500_4, psiRows4500_5, List.append_assoc, take_drop_append]

/-- The portion of block 4750 with keys in (44917, 45120]. -/
private noncomputable def psiRows4750_0 : List EulerTickRow :=
  centerTicks4750Part0.take 15

/-- Check the interval, grid and exact log total of this portion. -/
private theorem psiRows4750_0_check :
    psiSegmentCheck 44917 45120 psiRows4750_0 1607183654066321471 = true := by decide +kernel

/-- The portion of block 4750 with keys in (45120, 45632]. -/
private noncomputable def psiRows4750_1 : List EulerTickRow :=
  centerTicks4750Part0.drop 15 ++ centerTicks4750Part1 ++ centerTicks4750Part2 ++
    centerTicks4750Part3.take 2

/-- Check the interval, grid and exact log total of this portion. -/
private theorem psiRows4750_1_check :
    psiSegmentCheck 45120 45632 psiRows4750_1 5039587291428646624 = true := by decide +kernel

/-- The portion of block 4750 with keys in (45632, 46144]. -/
private noncomputable def psiRows4750_2 : List EulerTickRow :=
  centerTicks4750Part3.drop 2 ++ centerTicks4750Part4 ++ centerTicks4750Part5.take 6

/-- Check the interval, grid and exact log total of this portion. -/
private theorem psiRows4750_2_check :
    psiSegmentCheck 45632 46144 psiRows4750_2 4722919113217553777 = true := by decide +kernel

/-- The portion of block 4750 with keys in (46144, 46656]. -/
private noncomputable def psiRows4750_3 : List EulerTickRow :=
  centerTicks4750Part5.drop 6 ++ centerTicks4750Part6 ++ centerTicks4750Part7.take 14

/-- Check the interval, grid and exact log total of this portion. -/
private theorem psiRows4750_3_check :
    psiSegmentCheck 46144 46656 psiRows4750_3 5157663729090456107 = true := by decide +kernel

/-- The portion of block 4750 with keys in (46656, 47168]. -/
private noncomputable def psiRows4750_4 : List EulerTickRow :=
  centerTicks4750Part7.drop 14 ++ centerTicks4750Part8 ++ centerTicks4750Part9

/-- Check the interval, grid and exact log total of this portion. -/
private theorem psiRows4750_4_check :
    psiSegmentCheck 46656 47168 psiRows4750_4 4947766714412638010 = true := by decide +kernel

/-- The portion of block 4750 with keys in (47168, 47680]. -/
private noncomputable def psiRows4750_5 : List EulerTickRow :=
  centerTicks4750Part10 ++ centerTicks4750Part11 ++ centerTicks4750Part12.take 7

/-- Check the interval, grid and exact log total of this portion. -/
private theorem psiRows4750_5_check :
    psiSegmentCheck 47168 47680 psiRows4750_5 5060575259945864255 = true := by decide +kernel

/-- The portion of block 4750 with keys in (47680, 47701]. -/
private noncomputable def psiRows4750_6 : List EulerTickRow :=
  centerTicks4750Part12.drop 7

/-- Check the interval, grid and exact log total of this portion. -/
private theorem psiRows4750_6_check :
    psiSegmentCheck 47680 47701 psiRows4750_6 323176616155096460 = true := by decide +kernel

/-- The checked segments of block 4750 in their original order. -/
private noncomputable def psiBlock4750 : List PsiLogSegment :=
  [psiLogSegment psiRows4750_0_check, psiLogSegment psiRows4750_1_check,
    psiLogSegment psiRows4750_2_check, psiLogSegment psiRows4750_3_check,
    psiLogSegment psiRows4750_4_check, psiLogSegment psiRows4750_5_check,
    psiLogSegment psiRows4750_6_check]

/-- Joining the segments gives exactly the original block. -/
private theorem psi_block4750_rows :
    (psiBlock4750.flatMap PsiLogSegment.rows) = centerRows4750 := by
  simp only [psiBlock4750, List.flatMap_cons, List.flatMap_nil, psiLogSegment, List.append_nil,
    ← List.map_append, centerRows4750, psiRows4750_0, psiRows4750_1, psiRows4750_2, psiRows4750_3,
    psiRows4750_4, psiRows4750_5, psiRows4750_6, List.append_assoc, take_drop_append,
    List.take_append_drop]

/-- The portion of block 5000 with keys in (47701, 48192]. -/
private noncomputable def psiRows5000_0 : List EulerTickRow :=
  centerTicks5000Part0 ++ centerTicks5000Part1 ++ centerTicks5000Part2.take 4

/-- Check the interval, grid and exact log total of this portion. -/
private theorem psiRows5000_0_check :
    psiSegmentCheck 47701 48192 psiRows5000_0 4742143828978979417 = true := by decide +kernel

/-- The portion of block 5000 with keys in (48192, 48704]. -/
private noncomputable def psiRows5000_1 : List EulerTickRow :=
  centerTicks5000Part2.drop 4 ++ centerTicks5000Part3 ++ centerTicks5000Part4.take 11

/-- Check the interval, grid and exact log total of this portion. -/
private theorem psiRows5000_1_check :
    psiSegmentCheck 48192 48704 psiRows5000_1 5070527624648988805 = true := by decide +kernel

/-- The portion of block 5000 with keys in (48704, 49216]. -/
private noncomputable def psiRows5000_2 : List EulerTickRow :=
  centerTicks5000Part4.drop 11 ++ centerTicks5000Part5 ++ centerTicks5000Part6 ++
    centerTicks5000Part7.take 3

/-- Check the interval, grid and exact log total of this portion. -/
private theorem psiRows5000_2_check :
    psiSegmentCheck 48704 49216 psiRows5000_2 5615476683282320130 = true := by decide +kernel

/-- The portion of block 5000 with keys in (49216, 49728]. -/
private noncomputable def psiRows5000_3 : List EulerTickRow :=
  centerTicks5000Part7.drop 3 ++ centerTicks5000Part8 ++ centerTicks5000Part9.take 9

/-- Check the interval, grid and exact log total of this portion. -/
private theorem psiRows5000_3_check :
    psiSegmentCheck 49216 49728 psiRows5000_3 4972273786649221438 = true := by decide +kernel

/-- The portion of block 5000 with keys in (49728, 50000]. -/
private noncomputable def psiRows5000_4 : List EulerTickRow :=
  centerTicks5000Part9.drop 9 ++ centerTicks5000Part10

/-- Check the interval, grid and exact log total of this portion. -/
private theorem psiRows5000_4_check :
    psiSegmentCheck 49728 50000 psiRows5000_4 2974665872253329401 = true := by decide +kernel

/-- The checked segments of block 5000 in their original order. -/
private noncomputable def psiBlock5000 : List PsiLogSegment :=
  [psiLogSegment psiRows5000_0_check, psiLogSegment psiRows5000_1_check,
    psiLogSegment psiRows5000_2_check, psiLogSegment psiRows5000_3_check,
    psiLogSegment psiRows5000_4_check]

/-- Joining the segments gives exactly the original block. -/
private theorem psi_block5000_rows :
    (psiBlock5000.flatMap PsiLogSegment.rows) = centerRows5000 := by
  simp only [psiBlock5000, List.flatMap_cons, List.flatMap_nil, psiLogSegment, List.append_nil,
    ← List.map_append, centerRows5000, psiRows5000_0, psiRows5000_1, psiRows5000_2, psiRows5000_3,
    psiRows5000_4, List.append_assoc, take_drop_append]

/-- The disjoint segments in ascending key order. -/
private noncomputable def psiSegments : List PsiLogSegment :=
  psiBlock0 ++ psiBlock250 ++ psiBlock500 ++ psiBlock750 ++ psiBlock1000 ++ psiBlock1250 ++
    psiBlock1500 ++
    psiBlock1750 ++
    psiBlock2000 ++
    psiBlock2250 ++
    psiBlock2500 ++
    psiBlock2750 ++
    psiBlock3000 ++
    psiBlock3250 ++
    psiBlock3500 ++
    psiBlock3750 ++
    psiBlock4000 ++
    psiBlock4250 ++
    psiBlock4500 ++
    psiBlock4750 ++
    psiBlock5000

/-- The certified segment partition covers exactly the original support rows. -/
private theorem psi_segments_rows : psiSegments.flatMap PsiLogSegment.rows = centerRows50000 := by
  simp only [psiSegments, List.flatMap_append, centerRows50000, psi_block0_rows, psi_block250_rows,
    psi_block500_rows, psi_block750_rows, psi_block1000_rows, psi_block1250_rows,
    psi_block1500_rows, psi_block1750_rows, psi_block2000_rows, psi_block2250_rows,
    psi_block2500_rows, psi_block2750_rows, psi_block3000_rows, psi_block3250_rows,
    psi_block3500_rows, psi_block3750_rows, psi_block4000_rows, psi_block4250_rows,
    psi_block4500_rows, psi_block4750_rows, psi_block5000_rows]

/-- At a certified boundary, transfer the integer prefix comparison to psi. -/
private theorem psi_prefix_lower (B : ℕ) (L : ℤ) (hB : B ≤ 50000)
    (hcut : (psiSegments.all fun s ↦ decide (s.hi ≤ B ∨ B ≤ s.lo)) = true)
    (hnum : L * 10000000000000000 ≤ psiSegmentPrefix psiSegments B) :
    (L : ℝ) ≤ Chebyshev.psi B := by
  have h :=
    psi_segment_prefix_decode psiSegments B
      (fun s hs ↦ of_decide_eq_true (List.all_eq_true.mp hcut s hs))
  rw [psi_segments_rows] at h
  change ((centerRowsBelow B).map (·.lo)).sum = _ at h
  have hq : (L : ℚ) * 10000000000000000 ≤ (psiSegmentPrefix psiSegments B : ℚ) := by
    exact_mod_cast hnum
  have hsum : (L : ℚ) ≤ ((centerRowsBelow B).map (·.lo)).sum := by
    rw [h]
    exact (le_div_iff₀ (by norm_num only)).mpr hq
  simpa only [Rat.cast_intCast] using quarter_psi_rows_lower hB (L : ℚ) hsum

/-- The certified segment totals give this lower bound at cutoff 39760. -/
public theorem psi_prefix_39760 : (39400 : ℝ) ≤ Chebyshev.psi 39760 := by
  exact psi_prefix_lower 39760 39400 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The certified segment totals give this lower bound at cutoff 40000. -/
public theorem psi_prefix_40000 : (40012 : ℝ) ≤ Chebyshev.psi 40000 := by
  exact psi_prefix_lower 40000 40012 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The certified segment totals give this lower bound at cutoff 40512. -/
public theorem psi_prefix_40512 : (40479 : ℝ) ≤ Chebyshev.psi 40512 := by
  exact psi_prefix_lower 40512 40479 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The certified segment totals give this lower bound at cutoff 41024. -/
public theorem psi_prefix_41024 : (40978 : ℝ) ≤ Chebyshev.psi 41024 := by
  exact psi_prefix_lower 41024 40978 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The certified segment totals give this lower bound at cutoff 41536. -/
public theorem psi_prefix_41536 : (41499 : ℝ) ≤ Chebyshev.psi 41536 := by
  exact psi_prefix_lower 41536 41499 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The certified segment totals give this lower bound at cutoff 42048. -/
public theorem psi_prefix_42048 : (42073 : ℝ) ≤ Chebyshev.psi 42048 := by
  exact psi_prefix_lower 42048 42073 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The certified segment totals give this lower bound at cutoff 42560. -/
public theorem psi_prefix_42560 : (42638 : ℝ) ≤ Chebyshev.psi 42560 := by
  exact psi_prefix_lower 42560 42638 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The certified segment totals give this lower bound at cutoff 43072. -/
public theorem psi_prefix_43072 : (43192 : ℝ) ≤ Chebyshev.psi 43072 := by
  exact psi_prefix_lower 43072 43192 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The certified segment totals give this lower bound at cutoff 43584. -/
public theorem psi_prefix_43584 : (43598 : ℝ) ≤ Chebyshev.psi 43584 := by
  exact psi_prefix_lower 43584 43598 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The certified segment totals give this lower bound at cutoff 44096. -/
public theorem psi_prefix_44096 : (44122 : ℝ) ≤ Chebyshev.psi 44096 := by
  exact psi_prefix_lower 44096 44122 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The certified segment totals give this lower bound at cutoff 44608. -/
public theorem psi_prefix_44608 : (44619 : ℝ) ≤ Chebyshev.psi 44608 := by
  exact psi_prefix_lower 44608 44619 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The certified segment totals give this lower bound at cutoff 45120. -/
public theorem psi_prefix_45120 : (45123 : ℝ) ≤ Chebyshev.psi 45120 := by
  exact psi_prefix_lower 45120 45123 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The certified segment totals give this lower bound at cutoff 45632. -/
public theorem psi_prefix_45632 : (45627 : ℝ) ≤ Chebyshev.psi 45632 := by
  exact psi_prefix_lower 45632 45627 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The certified segment totals give this lower bound at cutoff 46144. -/
public theorem psi_prefix_46144 : (46099 : ℝ) ≤ Chebyshev.psi 46144 := by
  exact psi_prefix_lower 46144 46099 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The certified segment totals give this lower bound at cutoff 46656. -/
public theorem psi_prefix_46656 : (46615 : ℝ) ≤ Chebyshev.psi 46656 := by
  exact psi_prefix_lower 46656 46615 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The certified segment totals give this lower bound at cutoff 47168. -/
public theorem psi_prefix_47168 : (47110 : ℝ) ≤ Chebyshev.psi 47168 := by
  exact psi_prefix_lower 47168 47110 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The certified segment totals give this lower bound at cutoff 47680. -/
public theorem psi_prefix_47680 : (47616 : ℝ) ≤ Chebyshev.psi 47680 := by
  exact psi_prefix_lower 47680 47616 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The certified segment totals give this lower bound at cutoff 48192. -/
public theorem psi_prefix_48192 : (48122 : ℝ) ≤ Chebyshev.psi 48192 := by
  exact psi_prefix_lower 48192 48122 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The certified segment totals give this lower bound at cutoff 48704. -/
public theorem psi_prefix_48704 : (48629 : ℝ) ≤ Chebyshev.psi 48704 := by
  exact psi_prefix_lower 48704 48629 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The certified segment totals give this lower bound at cutoff 49216. -/
public theorem psi_prefix_49216 : (49191 : ℝ) ≤ Chebyshev.psi 49216 := by
  exact psi_prefix_lower 49216 49191 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The certified segment totals give this lower bound at cutoff 49728. -/
public theorem psi_prefix_49728 : (49688 : ℝ) ≤ Chebyshev.psi 49728 := by
  exact psi_prefix_lower 49728 49688 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
