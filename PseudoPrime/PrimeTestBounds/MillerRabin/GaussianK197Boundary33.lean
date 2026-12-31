/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK137Boundary
import all PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK137Boundary
import all PseudoPrime.PrimeTestBounds.MillerRabin.SignedPsiRows
import all PseudoPrime.AnalyticNumberTheory.JointChebyshev.PsiQuarterBridge
import all PseudoPrime.AnalyticNumberTheory.JointChebyshev.GcdStep
import all PseudoPrime.AnalyticNumberTheory.JointChebyshev.SignedWalkChunks

/-! # Signed Chebyshev boundaries for K197 cells 11 through 33 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private def k197Seed : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨111539, 111484944561403024, 111485890653785676, 381585869620603, 381590553754195⟩

private theorem k197_seed_valid : AnalyticNumberTheory.JointChebyshev.Valid k197Seed :=
  (AnalyticNumberTheory.JointChebyshev.batch106539
      AnalyticNumberTheory.JointChebyshev.bridge_start_valid).1

private def k197Rows : List SignedPsiRow :=
  [⟨112909, 113078, -115000000000000⟩, ⟨113084, 113422, -58000000000000⟩,
    ⟨113434, 113604, -43000000000000⟩, ⟨113610, 113779, -98000000000000⟩,
    ⟨113778, 113948, -98000000000000⟩, ⟨113960, 114300, -85000000000000⟩,
    ⟨114312, 114482, -115000000000000⟩, ⟨114488, 114574, -137000000000000⟩,
    ⟨114576, 114662, -136000000000000⟩, ⟨114664, 114835, -111000000000000⟩,
    ⟨114840, 115011, -120000000000000⟩, ⟨115017, 115187, -124000000000000⟩,
    ⟨115193, 115364, -133000000000000⟩, ⟨115370, 115456, -125000000000000⟩,
    ⟨115458, 115544, -143000000000000⟩, ⟨115543, 115587, -146000000000000⟩,
    ⟨115547, 115587, -141000000000000⟩, ⟨115586, 115629, -141000000000000⟩,
    ⟨115635, 115721, -145000000000000⟩, ⟨115720, 115764, -151000000000000⟩,
    ⟨115727, 115764, -145000000000000⟩, ⟨115763, 115806, -123000000000000⟩,
    ⟨115812, 116154, -84000000000000⟩, ⟨116166, 116509, -80000000000000⟩,
    ⟨116521, 116693, -114000000000000⟩]

/-- Use the same overlapping floor schedule in each checkpoint block. -/
private def k197Floor (n : ℕ) : ℤ :=
  signedRowFloor (-1000000000000000) n k197Rows

/-- The certified incoming state of the first block. -/
private def cursor0 : AnalyticNumberTheory.JointChebyshev.Edge :=
  k197Seed

/-- The initial state at checkpoint 1. -/
private def cursor1 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨111795, 111740658692046022, 111741605849325082, 381585869620603, 381590553754195⟩

/-- The initial state at checkpoint 2. -/
private def cursor2 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨112051, 111984792139837369, 111985740780590442, 381585869620603, 381590553754195⟩

/-- The initial state at checkpoint 3. -/
private def cursor3 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨112307, 112310374235520267, 112311325799621341, 381585869620603, 381590553754195⟩

/-- The initial state at checkpoint 4. -/
private def cursor4 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨112563, 112496453859613894, 112497407608301200, 381585869620603, 381590553754195⟩

/-- The initial state at checkpoint 5. -/
private def cursor5 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨112819, 112729098918236518, 112730053977609098, 381585869620603, 381590553754195⟩

/-- The initial state at checkpoint 6. -/
private def cursor6 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨113075, 113008333726967217, 113009288887250951, 381585869620603, 381590553754195⟩

/-- The initial state at checkpoint 7. -/
private def cursor7 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨113331, 113322524331147135, 113323479800779144, 381585869620603, 381590553754195⟩

/-- The initial state at checkpoint 8. -/
private def cursor8 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨113587, 113549487454833461, 113550443422922993, 387405952542179, 387410641104636⟩

/-- The initial state at checkpoint 9. -/
private def cursor9 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨113843, 113782318936697907, 113783275843481545, 387405952542179, 387410641104636⟩

/-- The initial state at checkpoint 10. -/
private def cursor10 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨114099, 114050126565418956, 114051085113096892, 387405952542179, 387410641104636⟩

/-- The initial state at checkpoint 11. -/
private def cursor11 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨114355, 114294692395347867, 114295653045841043, 387405952542179, 387410641104636⟩

/-- The initial state at checkpoint 12. -/
private def cursor12 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨114611, 114492713672482208, 114493676639359846, 387405952542179, 387410641104636⟩

/-- The initial state at checkpoint 13. -/
private def cursor13 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨114867, 114795622843453113, 114796587247309740, 387405952542179, 387410641104636⟩

/-- The initial state at checkpoint 14. -/
private def cursor14 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨115123, 115005371195819818, 115006335669689190, 387405952542179, 387410641104636⟩

/-- The initial state at checkpoint 15. -/
private def cursor15 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨115379, 115296743157557957, 115297707939890062, 387405952542179, 387410641104636⟩

/-- The initial state at checkpoint 16. -/
private def cursor16 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨115635, 115518231394613212, 115519196691135581, 387405952542179, 387410641104636⟩

/-- The initial state at checkpoint 17. -/
private def cursor17 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨115891, 115868015813088604, 115868982484852073, 387405952542179, 387410641104636⟩

/-- The initial state at checkpoint 18. -/
private def cursor18 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨116147, 116101245931119083, 116102213954054066, 387405952542179, 387410641104636⟩

/-- The initial state at checkpoint 19. -/
private def cursor19 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨116403, 116334519798166328, 116335489734779497, 387405952542179, 387410641104636⟩

/-- The initial state at checkpoint 20. -/
private def cursor20 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨116659, 116556169036776143, 116557141380137740, 387405952542179, 387410641104636⟩

/-- The initial state at checkpoint 21. -/
private def cursor21 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨116694, 116602837791559412, 116603810738291755, 387405952542179, 387410641104636⟩

/-- Verify the floors and endpoint of block 0. -/
private theorem checkPart0 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 111539 116694) k197Floor
        (fun finish ↦ decide (finish = cursor1)) 256 cursor0 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Verify the floors and endpoint of block 1. -/
private theorem checkPart1 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 111539 116694) k197Floor
        (fun finish ↦ decide (finish = cursor2)) 256 cursor1 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Verify the floors and endpoint of block 2. -/
private theorem checkPart2 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 111539 116694) k197Floor
        (fun finish ↦ decide (finish = cursor3)) 256 cursor2 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Verify the floors and endpoint of block 3. -/
private theorem checkPart3 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 111539 116694) k197Floor
        (fun finish ↦ decide (finish = cursor4)) 256 cursor3 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Verify the floors and endpoint of block 4. -/
private theorem checkPart4 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 111539 116694) k197Floor
        (fun finish ↦ decide (finish = cursor5)) 256 cursor4 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Verify the floors and endpoint of block 5. -/
private theorem checkPart5 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 111539 116694) k197Floor
        (fun finish ↦ decide (finish = cursor6)) 256 cursor5 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Verify the floors and endpoint of block 6. -/
private theorem checkPart6 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 111539 116694) k197Floor
        (fun finish ↦ decide (finish = cursor7)) 256 cursor6 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Verify the floors and endpoint of block 7. -/
private theorem checkPart7 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 111539 116694) k197Floor
        (fun finish ↦ decide (finish = cursor8)) 256 cursor7 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Verify the floors and endpoint of block 8. -/
private theorem checkPart8 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 111539 116694) k197Floor
        (fun finish ↦ decide (finish = cursor9)) 256 cursor8 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Verify the floors and endpoint of block 9. -/
private theorem checkPart9 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 111539 116694) k197Floor
        (fun finish ↦ decide (finish = cursor10)) 256 cursor9 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Verify the floors and endpoint of block 10. -/
private theorem checkPart10 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 111539 116694) k197Floor
        (fun finish ↦ decide (finish = cursor11)) 256 cursor10 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Verify the floors and endpoint of block 11. -/
private theorem checkPart11 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 111539 116694) k197Floor
        (fun finish ↦ decide (finish = cursor12)) 256 cursor11 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Verify the floors and endpoint of block 12. -/
private theorem checkPart12 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 111539 116694) k197Floor
        (fun finish ↦ decide (finish = cursor13)) 256 cursor12 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Verify the floors and endpoint of block 13. -/
private theorem checkPart13 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 111539 116694) k197Floor
        (fun finish ↦ decide (finish = cursor14)) 256 cursor13 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Verify the floors and endpoint of block 14. -/
private theorem checkPart14 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 111539 116694) k197Floor
        (fun finish ↦ decide (finish = cursor15)) 256 cursor14 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Verify the floors and endpoint of block 15. -/
private theorem checkPart15 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 111539 116694) k197Floor
        (fun finish ↦ decide (finish = cursor16)) 256 cursor15 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Verify the floors and endpoint of block 16. -/
private theorem checkPart16 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 111539 116694) k197Floor
        (fun finish ↦ decide (finish = cursor17)) 256 cursor16 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Verify the floors and endpoint of block 17. -/
private theorem checkPart17 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 111539 116694) k197Floor
        (fun finish ↦ decide (finish = cursor18)) 256 cursor17 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Verify the floors and endpoint of block 18. -/
private theorem checkPart18 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 111539 116694) k197Floor
        (fun finish ↦ decide (finish = cursor19)) 256 cursor18 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Verify the floors and endpoint of block 19. -/
private theorem checkPart19 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 111539 116694) k197Floor
        (fun finish ↦ decide (finish = cursor20)) 256 cursor19 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Verify the floors and endpoint of block 20. -/
private theorem checkPart20 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 111539 116694) k197Floor
        (fun finish ↦ decide (finish = cursor21)) 35 cursor20 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

section

attribute [local irreducible] AnalyticNumberTheory.JointChebyshev.signedWalk

/-- Combine the checked blocks from checkpoint 20 onward. -/
private theorem checkedFrom20 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 111539 116694) k197Floor 35 cursor20 =
      true := by
  have hz :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 111539 116694) k197Floor 0 cursor21 =
      true := by
    rw [AnalyticNumberTheory.JointChebyshev.signedWalk]
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 111539 116694) k197Floor checkPart20 hz

/-- Combine the checked blocks from checkpoint 19 onward. -/
private theorem checkedFrom19 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 111539 116694) k197Floor 291 cursor19 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 111539 116694) k197Floor checkPart19
      checkedFrom20

/-- Combine the checked blocks from checkpoint 18 onward. -/
private theorem checkedFrom18 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 111539 116694) k197Floor 547 cursor18 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 111539 116694) k197Floor checkPart18
      checkedFrom19

/-- Combine the checked blocks from checkpoint 17 onward. -/
private theorem checkedFrom17 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 111539 116694) k197Floor 803 cursor17 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 111539 116694) k197Floor checkPart17
      checkedFrom18

/-- Combine the checked blocks from checkpoint 16 onward. -/
private theorem checkedFrom16 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 111539 116694) k197Floor 1059 cursor16 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 111539 116694) k197Floor checkPart16
      checkedFrom17

/-- Combine the checked blocks from checkpoint 15 onward. -/
private theorem checkedFrom15 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 111539 116694) k197Floor 1315 cursor15 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 111539 116694) k197Floor checkPart15
      checkedFrom16

/-- Combine the checked blocks from checkpoint 14 onward. -/
private theorem checkedFrom14 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 111539 116694) k197Floor 1571 cursor14 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 111539 116694) k197Floor checkPart14
      checkedFrom15

/-- Combine the checked blocks from checkpoint 13 onward. -/
private theorem checkedFrom13 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 111539 116694) k197Floor 1827 cursor13 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 111539 116694) k197Floor checkPart13
      checkedFrom14

/-- Combine the checked blocks from checkpoint 12 onward. -/
private theorem checkedFrom12 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 111539 116694) k197Floor 2083 cursor12 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 111539 116694) k197Floor checkPart12
      checkedFrom13

/-- Combine the checked blocks from checkpoint 11 onward. -/
private theorem checkedFrom11 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 111539 116694) k197Floor 2339 cursor11 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 111539 116694) k197Floor checkPart11
      checkedFrom12

/-- Combine the checked blocks from checkpoint 10 onward. -/
private theorem checkedFrom10 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 111539 116694) k197Floor 2595 cursor10 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 111539 116694) k197Floor checkPart10
      checkedFrom11

/-- Combine the checked blocks from checkpoint 9 onward. -/
private theorem checkedFrom9 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 111539 116694) k197Floor 2851 cursor9 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 111539 116694) k197Floor checkPart9 checkedFrom10

/-- Combine the checked blocks from checkpoint 8 onward. -/
private theorem checkedFrom8 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 111539 116694) k197Floor 3107 cursor8 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 111539 116694) k197Floor checkPart8 checkedFrom9

/-- Combine the checked blocks from checkpoint 7 onward. -/
private theorem checkedFrom7 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 111539 116694) k197Floor 3363 cursor7 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 111539 116694) k197Floor checkPart7 checkedFrom8

/-- Combine the checked blocks from checkpoint 6 onward. -/
private theorem checkedFrom6 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 111539 116694) k197Floor 3619 cursor6 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 111539 116694) k197Floor checkPart6 checkedFrom7

/-- Combine the checked blocks from checkpoint 5 onward. -/
private theorem checkedFrom5 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 111539 116694) k197Floor 3875 cursor5 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 111539 116694) k197Floor checkPart5 checkedFrom6

/-- Combine the checked blocks from checkpoint 4 onward. -/
private theorem checkedFrom4 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 111539 116694) k197Floor 4131 cursor4 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 111539 116694) k197Floor checkPart4 checkedFrom5

/-- Combine the checked blocks from checkpoint 3 onward. -/
private theorem checkedFrom3 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 111539 116694) k197Floor 4387 cursor3 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 111539 116694) k197Floor checkPart3 checkedFrom4

/-- Combine the checked blocks from checkpoint 2 onward. -/
private theorem checkedFrom2 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 111539 116694) k197Floor 4643 cursor2 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 111539 116694) k197Floor checkPart2 checkedFrom3

/-- Combine the checked blocks from checkpoint 1 onward. -/
private theorem checkedFrom1 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 111539 116694) k197Floor 4899 cursor1 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 111539 116694) k197Floor checkPart1 checkedFrom2

/-- Combine the checked blocks from checkpoint 0 onward. -/
private theorem checkedFrom0 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 111539 116694) k197Floor 5155 cursor0 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 111539 116694) k197Floor checkPart0 checkedFrom1

end

/-- The combined walk supplies all twenty-five signed boundary rows. -/
private theorem k197_rows_checked :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 111539 116694)
        (fun n ↦ signedRowFloor (-1000000000000000) n k197Rows) 5155 k197Seed =
      true :=
  checkedFrom0

private theorem k197_psi_row {r : SignedPsiRow} (hr : r ∈ k197Rows) (ha : 111539 ≤ r.left + 1)
    (hb : r.right < 116694) (hlt : r.left < r.right) {x : ℝ} (hl : (r.left : ℝ) ≤ x)
    (hu : x ≤ r.right) :
    (r.floor : ℝ) / AnalyticNumberTheory.JointChebyshev.scale ≤ Chebyshev.psi x - x :=
  signed_row_of_walk hr k197_seed_valid (by decide) (by decide) (by decide) k197_rows_checked ha hb
    hlt hl hu

/-- Signed psi floor on the squared cutoff for compressed K197 cell 11. -/
public theorem psi_k197_cell11 {x : ℝ} (hl : 112909 ≤ x) (hu : x ≤ 113078) :
    -115 ≤ Chebyshev.psi x - x := by
  have h :=
    k197_psi_row (r := ⟨112909, 113078, -115000000000000⟩) (by decide) (by decide) (by decide)
      (by decide) hl hu
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  linarith only [h]

/-- Signed psi floor on the squared cutoff for compressed K197 cell 12. -/
public theorem psi_k197_cell12 {x : ℝ} (hl : 113084 ≤ x) (hu : x ≤ 113422) :
    -58 ≤ Chebyshev.psi x - x := by
  have h :=
    k197_psi_row (r := ⟨113084, 113422, -58000000000000⟩) (by decide) (by decide) (by decide)
      (by decide) hl hu
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  linarith only [h]

/-- Signed psi floor on the squared cutoff for compressed K197 cell 13. -/
public theorem psi_k197_cell13 {x : ℝ} (hl : 113434 ≤ x) (hu : x ≤ 113604) :
    -43 ≤ Chebyshev.psi x - x := by
  have h :=
    k197_psi_row (r := ⟨113434, 113604, -43000000000000⟩) (by decide) (by decide) (by decide)
      (by decide) hl hu
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  linarith only [h]

/-- Signed psi floor on the squared cutoff for compressed K197 cell 14. -/
public theorem psi_k197_cell14 {x : ℝ} (hl : 113610 ≤ x) (hu : x ≤ 113779) :
    -98 ≤ Chebyshev.psi x - x := by
  have h :=
    k197_psi_row (r := ⟨113610, 113779, -98000000000000⟩) (by decide) (by decide) (by decide)
      (by decide) hl hu
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  linarith only [h]

/-- Signed psi floor on the squared cutoff for compressed K197 cell 15. -/
public theorem psi_k197_cell15 {x : ℝ} (hl : 113778 ≤ x) (hu : x ≤ 113948) :
    -98 ≤ Chebyshev.psi x - x := by
  have h :=
    k197_psi_row (r := ⟨113778, 113948, -98000000000000⟩) (by decide) (by decide) (by decide)
      (by decide) hl hu
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  linarith only [h]

/-- Signed psi floor on the squared cutoff for compressed K197 cell 16. -/
public theorem psi_k197_cell16 {x : ℝ} (hl : 113960 ≤ x) (hu : x ≤ 114300) :
    -85 ≤ Chebyshev.psi x - x := by
  have h :=
    k197_psi_row (r := ⟨113960, 114300, -85000000000000⟩) (by decide) (by decide) (by decide)
      (by decide) hl hu
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  linarith only [h]

/-- Signed psi floor on the squared cutoff for compressed K197 cell 17. -/
public theorem psi_k197_cell17 {x : ℝ} (hl : 114312 ≤ x) (hu : x ≤ 114482) :
    -115 ≤ Chebyshev.psi x - x := by
  have h :=
    k197_psi_row (r := ⟨114312, 114482, -115000000000000⟩) (by decide) (by decide) (by decide)
      (by decide) hl hu
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  linarith only [h]

/-- Signed psi floor on the squared cutoff for compressed K197 cell 18. -/
public theorem psi_k197_cell18 {x : ℝ} (hl : 114488 ≤ x) (hu : x ≤ 114574) :
    -137 ≤ Chebyshev.psi x - x := by
  have h :=
    k197_psi_row (r := ⟨114488, 114574, -137000000000000⟩) (by decide) (by decide) (by decide)
      (by decide) hl hu
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  linarith only [h]

/-- Signed psi floor on the squared cutoff for compressed K197 cell 19. -/
public theorem psi_k197_cell19 {x : ℝ} (hl : 114576 ≤ x) (hu : x ≤ 114662) :
    -136 ≤ Chebyshev.psi x - x := by
  have h :=
    k197_psi_row (r := ⟨114576, 114662, -136000000000000⟩) (by decide) (by decide) (by decide)
      (by decide) hl hu
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  linarith only [h]

/-- Signed psi floor on the squared cutoff for compressed K197 cell 20. -/
public theorem psi_k197_cell20 {x : ℝ} (hl : 114664 ≤ x) (hu : x ≤ 114835) :
    -111 ≤ Chebyshev.psi x - x := by
  have h :=
    k197_psi_row (r := ⟨114664, 114835, -111000000000000⟩) (by decide) (by decide) (by decide)
      (by decide) hl hu
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  linarith only [h]

/-- Signed psi floor on the squared cutoff for compressed K197 cell 21. -/
public theorem psi_k197_cell21 {x : ℝ} (hl : 114840 ≤ x) (hu : x ≤ 115011) :
    -120 ≤ Chebyshev.psi x - x := by
  have h :=
    k197_psi_row (r := ⟨114840, 115011, -120000000000000⟩) (by decide) (by decide) (by decide)
      (by decide) hl hu
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  linarith only [h]

/-- Signed psi floor on the squared cutoff for compressed K197 cell 22. -/
public theorem psi_k197_cell22 {x : ℝ} (hl : 115017 ≤ x) (hu : x ≤ 115187) :
    -124 ≤ Chebyshev.psi x - x := by
  have h :=
    k197_psi_row (r := ⟨115017, 115187, -124000000000000⟩) (by decide) (by decide) (by decide)
      (by decide) hl hu
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  linarith only [h]

/-- Signed psi floor on the squared cutoff for compressed K197 cell 23. -/
public theorem psi_k197_cell23 {x : ℝ} (hl : 115193 ≤ x) (hu : x ≤ 115364) :
    -133 ≤ Chebyshev.psi x - x := by
  have h :=
    k197_psi_row (r := ⟨115193, 115364, -133000000000000⟩) (by decide) (by decide) (by decide)
      (by decide) hl hu
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  linarith only [h]

/-- Signed psi floor on the squared cutoff for compressed K197 cell 24. -/
public theorem psi_k197_cell24 {x : ℝ} (hl : 115370 ≤ x) (hu : x ≤ 115456) :
    -125 ≤ Chebyshev.psi x - x := by
  have h :=
    k197_psi_row (r := ⟨115370, 115456, -125000000000000⟩) (by decide) (by decide) (by decide)
      (by decide) hl hu
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  linarith only [h]

/-- Signed psi floor on the squared cutoff for compressed K197 cell 25. -/
public theorem psi_k197_cell25 {x : ℝ} (hl : 115458 ≤ x) (hu : x ≤ 115544) :
    -143 ≤ Chebyshev.psi x - x := by
  have h :=
    k197_psi_row (r := ⟨115458, 115544, -143000000000000⟩) (by decide) (by decide) (by decide)
      (by decide) hl hu
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  linarith only [h]

/-- Signed psi floor on the squared cutoff for compressed K197 cell 26. -/
public theorem psi_k197_cell26 {x : ℝ} (hl : 115543 ≤ x) (hu : x ≤ 115587) :
    -146 ≤ Chebyshev.psi x - x := by
  have h :=
    k197_psi_row (r := ⟨115543, 115587, -146000000000000⟩) (by decide) (by decide) (by decide)
      (by decide) hl hu
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  linarith only [h]

/-- After the prime at 115547, the signed floor on the rest of cell 26 is -141. -/
public theorem psi_k197_cell26_right {x : ℝ} (hl : 115547 ≤ x) (hu : x ≤ 115587) :
    -141 ≤ Chebyshev.psi x - x := by
  have h :=
    k197_psi_row (r := ⟨115547, 115587, -141000000000000⟩) (by decide) (by decide) (by decide)
      (by decide) hl hu
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  linarith only [h]

/-- Signed psi floor on the squared cutoff for compressed K197 cell 27. -/
public theorem psi_k197_cell27 {x : ℝ} (hl : 115586 ≤ x) (hu : x ≤ 115629) :
    -141 ≤ Chebyshev.psi x - x := by
  have h :=
    k197_psi_row (r := ⟨115586, 115629, -141000000000000⟩) (by decide) (by decide) (by decide)
      (by decide) hl hu
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  linarith only [h]

/-- Signed psi floor on the squared cutoff for compressed K197 cell 28. -/
public theorem psi_k197_cell28 {x : ℝ} (hl : 115635 ≤ x) (hu : x ≤ 115721) :
    -145 ≤ Chebyshev.psi x - x := by
  have h :=
    k197_psi_row (r := ⟨115635, 115721, -145000000000000⟩) (by decide) (by decide) (by decide)
      (by decide) hl hu
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  linarith only [h]

/-- Signed psi floor on the squared cutoff for compressed K197 cell 29. -/
public theorem psi_k197_cell29 {x : ℝ} (hl : 115720 ≤ x) (hu : x ≤ 115764) :
    -151 ≤ Chebyshev.psi x - x := by
  have h :=
    k197_psi_row (r := ⟨115720, 115764, -151000000000000⟩) (by decide) (by decide) (by decide)
      (by decide) hl hu
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  linarith only [h]

/-- The signed floor on the right part of K197 cell 29 is -145. -/
public theorem psi_k197_cell29_right {x : ℝ} (hl : 115727 ≤ x) (hu : x ≤ 115764) :
    -145 ≤ Chebyshev.psi x - x := by
  have h :=
    k197_psi_row (r := ⟨115727, 115764, -145000000000000⟩) (by decide) (by decide) (by decide)
      (by decide) hl hu
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  linarith only [h]

/-- Signed psi floor on the squared cutoff for compressed K197 cell 30. -/
public theorem psi_k197_cell30 {x : ℝ} (hl : 115763 ≤ x) (hu : x ≤ 115806) :
    -123 ≤ Chebyshev.psi x - x := by
  have h :=
    k197_psi_row (r := ⟨115763, 115806, -123000000000000⟩) (by decide) (by decide) (by decide)
      (by decide) hl hu
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  linarith only [h]

/-- Signed psi floor on the squared cutoff for compressed K197 cell 31. -/
public theorem psi_k197_cell31 {x : ℝ} (hl : 115812 ≤ x) (hu : x ≤ 116154) :
    -84 ≤ Chebyshev.psi x - x := by
  have h :=
    k197_psi_row (r := ⟨115812, 116154, -84000000000000⟩) (by decide) (by decide) (by decide)
      (by decide) hl hu
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  linarith only [h]

/-- Signed psi floor on the squared cutoff for compressed K197 cell 32. -/
public theorem psi_k197_cell32 {x : ℝ} (hl : 116166 ≤ x) (hu : x ≤ 116509) :
    -80 ≤ Chebyshev.psi x - x := by
  have h :=
    k197_psi_row (r := ⟨116166, 116509, -80000000000000⟩) (by decide) (by decide) (by decide)
      (by decide) hl hu
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  linarith only [h]

/-- Signed psi floor on the squared cutoff for compressed K197 cell 33. -/
public theorem psi_k197_cell33 {x : ℝ} (hl : 116521 ≤ x) (hu : x ≤ 116693) :
    -114 ≤ Chebyshev.psi x - x := by
  have h :=
    k197_psi_row (r := ⟨116521, 116693, -114000000000000⟩) (by decide) (by decide) (by decide)
      (by decide) hl hu
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  linarith only [h]

/-- Abel boundary cost on compressed K197 cell 11. -/
public theorem gaussian_k197_cell11_boundary_le {L : ℝ} (hL : L ∈ Set.Icc (1343 / 2) 672) :
    let y := (1000805577377 / 1000000000000 : ℝ) * L / 2
    (-4 : ℝ) * (Chebyshev.psi (y ^ 2) - y ^ 2) * quarterWeight656 (y ^ 2) (y ^ 2) ≤ 0.130 := by
  apply
    k197_boundary_from_row (s := 1000805577377 / 1000000000000) (A := 112909) (B := 113078) (e :=
      115) (by norm_num only) (by norm_num only) hL (by norm_num only) (by norm_num only)
      (by norm_num only) (fun _ hl hu ↦ psi_k197_cell11 hl hu) (by norm_num only)

/-- Abel boundary cost on compressed K197 cell 12. -/
public theorem gaussian_k197_cell12_boundary_le {L : ℝ} (hL : L ∈ Set.Icc 672 673) :
    let y := (8006680201 / 8000000000 : ℝ) * L / 2
    (-4 : ℝ) * (Chebyshev.psi (y ^ 2) - y ^ 2) * quarterWeight656 (y ^ 2) (y ^ 2) ≤ 0.066 := by
  apply
    k197_boundary_from_row (s := 8006680201 / 8000000000) (A := 113084) (B := 113422) (e := 58)
      (by norm_num only) (by norm_num only) hL (by norm_num only) (by norm_num only)
      (by norm_num only) (fun _ hl hu ↦ psi_k197_cell12 hl hu) (by norm_num only)

/-- Abel boundary cost on compressed K197 cell 13. -/
public theorem gaussian_k197_cell13_boundary_le {L : ℝ} (hL : L ∈ Set.Icc 673 (1347 / 2)) :
    let y := (500446893623 / 500000000000 : ℝ) * L / 2
    (-4 : ℝ) * (Chebyshev.psi (y ^ 2) - y ^ 2) * quarterWeight656 (y ^ 2) (y ^ 2) ≤ 0.049 := by
  apply
    k197_boundary_from_row (s := 500446893623 / 500000000000) (A := 113434) (B := 113604) (e := 43)
      (by norm_num only) (by norm_num only) hL (by norm_num only) (by norm_num only)
      (by norm_num only) (fun _ hl hu ↦ psi_k197_cell13 hl hu) (by norm_num only)

/-- Abel boundary cost on compressed K197 cell 14. -/
public theorem gaussian_k197_cell14_boundary_le {L : ℝ} (hL : L ∈ Set.Icc (1347 / 2) 674) :
    let y := (50046155091 / 50000000000 : ℝ) * L / 2
    (-4 : ℝ) * (Chebyshev.psi (y ^ 2) - y ^ 2) * quarterWeight656 (y ^ 2) (y ^ 2) ≤ 0.111 := by
  apply
    k197_boundary_from_row (s := 50046155091 / 50000000000) (A := 113610) (B := 113779) (e := 98)
      (by norm_num only) (by norm_num only) hL (by norm_num only) (by norm_num only)
      (by norm_num only) (fun _ hl hu ↦ psi_k197_cell14 hl hu) (by norm_num only)

/-- Abel boundary cost on compressed K197 cell 15. -/
public theorem gaussian_k197_cell15_boundary_le {L : ℝ} (hL : L ∈ Set.Icc 674 (1349 / 2)) :
    let y := (50046155091 / 50000000000 : ℝ) * L / 2
    (-4 : ℝ) * (Chebyshev.psi (y ^ 2) - y ^ 2) * quarterWeight656 (y ^ 2) (y ^ 2) ≤ 0.111 := by
  apply
    k197_boundary_from_row (s := 50046155091 / 50000000000) (A := 113778) (B := 113948) (e := 98)
      (by norm_num only) (by norm_num only) hL (by norm_num only) (by norm_num only)
      (by norm_num only) (fun _ hl hu ↦ psi_k197_cell15 hl hu) (by norm_num only)

/-- Abel boundary cost on compressed K197 cell 16. -/
public theorem gaussian_k197_cell16_boundary_le {L : ℝ} (hL : L ∈ Set.Icc (1349 / 2) (1351 / 2)) :
    let y := (1000981598501 / 1000000000000 : ℝ) * L / 2
    (-4 : ℝ) * (Chebyshev.psi (y ^ 2) - y ^ 2) * quarterWeight656 (y ^ 2) (y ^ 2) ≤ 0.096 := by
  apply
    k197_boundary_from_row (s := 1000981598501 / 1000000000000) (A := 113960) (B := 114300) (e :=
      85) (by norm_num only) (by norm_num only) hL (by norm_num only) (by norm_num only)
      (by norm_num only) (fun _ hl hu ↦ psi_k197_cell16 hl hu) (by norm_num only)

/-- Abel boundary cost on compressed K197 cell 17. -/
public theorem gaussian_k197_cell17_boundary_le {L : ℝ} (hL : L ∈ Set.Icc (1351 / 2) 676) :
    let y := (125129989903 / 125000000000 : ℝ) * L / 2
    (-4 : ℝ) * (Chebyshev.psi (y ^ 2) - y ^ 2) * quarterWeight656 (y ^ 2) (y ^ 2) ≤ 0.130 := by
  apply
    k197_boundary_from_row (s := 125129989903 / 125000000000) (A := 114312) (B := 114482) (e := 115)
      (by norm_num only) (by norm_num only) hL (by norm_num only) (by norm_num only)
      (by norm_num only) (fun _ hl hu ↦ psi_k197_cell17 hl hu) (by norm_num only)

/-- Abel boundary cost on compressed K197 cell 18. -/
public theorem gaussian_k197_cell18_boundary_le {L : ℝ} (hL : L ∈ Set.Icc 676 (2705 / 4)) :
    let y := (1001069013851 / 1000000000000 : ℝ) * L / 2
    (-4 : ℝ) * (Chebyshev.psi (y ^ 2) - y ^ 2) * quarterWeight656 (y ^ 2) (y ^ 2) ≤ 0.155 := by
  apply
    k197_boundary_from_row (s := 1001069013851 / 1000000000000) (A := 114488) (B := 114574) (e :=
      137) (by norm_num only) (by norm_num only) hL (by norm_num only) (by norm_num only)
      (by norm_num only) (fun _ hl hu ↦ psi_k197_cell18 hl hu) (by norm_num only)

/-- Abel boundary cost on compressed K197 cell 19. -/
public theorem gaussian_k197_cell19_boundary_le {L : ℝ} (hL : L ∈ Set.Icc (2705 / 4) (1353 / 2)) :
    let y := (1001083544773 / 1000000000000 : ℝ) * L / 2
    (-4 : ℝ) * (Chebyshev.psi (y ^ 2) - y ^ 2) * quarterWeight656 (y ^ 2) (y ^ 2) ≤ 0.153 := by
  apply
    k197_boundary_from_row (s := 1001083544773 / 1000000000000) (A := 114576) (B := 114662) (e :=
      136) (by norm_num only) (by norm_num only) hL (by norm_num only) (by norm_num only)
      (by norm_num only) (fun _ hl hu ↦ psi_k197_cell19 hl hu) (by norm_num only)

/-- Abel boundary cost on compressed K197 cell 20. -/
public theorem gaussian_k197_cell20_boundary_le {L : ℝ} (hL : L ∈ Set.Icc (1353 / 2) 677) :
    let y := (200219612957 / 200000000000 : ℝ) * L / 2
    (-4 : ℝ) * (Chebyshev.psi (y ^ 2) - y ^ 2) * quarterWeight656 (y ^ 2) (y ^ 2) ≤ 0.125 := by
  apply
    k197_boundary_from_row (s := 200219612957 / 200000000000) (A := 114664) (B := 114835) (e := 111)
      (by norm_num only) (by norm_num only) hL (by norm_num only) (by norm_num only)
      (by norm_num only) (fun _ hl hu ↦ psi_k197_cell20 hl hu) (by norm_num only)

/-- Abel boundary cost on compressed K197 cell 21. -/
public theorem gaussian_k197_cell21_boundary_le {L : ℝ} (hL : L ∈ Set.Icc 677 (1355 / 2)) :
    let y := (7821305251 / 7812500000 : ℝ) * L / 2
    (-4 : ℝ) * (Chebyshev.psi (y ^ 2) - y ^ 2) * quarterWeight656 (y ^ 2) (y ^ 2) ≤ 0.135 := by
  apply
    k197_boundary_from_row (s := 7821305251 / 7812500000) (A := 114840) (B := 115011) (e := 120)
      (by norm_num only) (by norm_num only) hL (by norm_num only) (by norm_num only)
      (by norm_num only) (fun _ hl hu ↦ psi_k197_cell21 hl hu) (by norm_num only)

/-- Abel boundary cost on compressed K197 cell 22. -/
public theorem gaussian_k197_cell22_boundary_le {L : ℝ} (hL : L ∈ Set.Icc (1355 / 2) 678) :
    let y := (125144504497 / 125000000000 : ℝ) * L / 2
    (-4 : ℝ) * (Chebyshev.psi (y ^ 2) - y ^ 2) * quarterWeight656 (y ^ 2) (y ^ 2) ≤ 0.140 := by
  apply
    k197_boundary_from_row (s := 125144504497 / 125000000000) (A := 115017) (B := 115187) (e := 124)
      (by norm_num only) (by norm_num only) hL (by norm_num only) (by norm_num only)
      (by norm_num only) (fun _ hl hu ↦ psi_k197_cell22 hl hu) (by norm_num only)

/-- Abel boundary cost on compressed K197 cell 23. -/
public theorem gaussian_k197_cell23_boundary_le {L : ℝ} (hL : L ∈ Set.Icc 678 (1357 / 2)) :
    let y := (1001184956427 / 1000000000000 : ℝ) * L / 2
    (-4 : ℝ) * (Chebyshev.psi (y ^ 2) - y ^ 2) * quarterWeight656 (y ^ 2) (y ^ 2) ≤ 0.150 := by
  apply
    k197_boundary_from_row (s := 1001184956427 / 1000000000000) (A := 115193) (B := 115364) (e :=
      133) (by norm_num only) (by norm_num only) hL (by norm_num only) (by norm_num only)
      (by norm_num only) (fun _ hl hu ↦ psi_k197_cell23 hl hu) (by norm_num only)

/-- Abel boundary cost on compressed K197 cell 24. -/
public theorem gaussian_k197_cell24_boundary_le {L : ℝ} (hL : L ∈ Set.Icc (1357 / 2) (2715 / 4)) :
    let y := (1001213833581 / 1000000000000 : ℝ) * L / 2
    (-4 : ℝ) * (Chebyshev.psi (y ^ 2) - y ^ 2) * quarterWeight656 (y ^ 2) (y ^ 2) ≤ 0.141 := by
  apply
    k197_boundary_from_row (s := 1001213833581 / 1000000000000) (A := 115370) (B := 115456) (e :=
      125) (by norm_num only) (by norm_num only) hL (by norm_num only) (by norm_num only)
      (by norm_num only) (fun _ hl hu ↦ psi_k197_cell24 hl hu) (by norm_num only)

/-- Abel boundary cost on compressed K197 cell 25. -/
public theorem gaussian_k197_cell25_boundary_le {L : ℝ} (hL : L ∈ Set.Icc (2715 / 4) 679) :
    let y := (1001228255951 / 1000000000000 : ℝ) * L / 2
    (-4 : ℝ) * (Chebyshev.psi (y ^ 2) - y ^ 2) * quarterWeight656 (y ^ 2) (y ^ 2) ≤ 0.161 := by
  apply
    k197_boundary_from_row (s := 1001228255951 / 1000000000000) (A := 115458) (B := 115544) (e :=
      143) (by norm_num only) (by norm_num only) hL (by norm_num only) (by norm_num only)
      (by norm_num only) (fun _ hl hu ↦ psi_k197_cell25 hl hu) (by norm_num only)

/-- Abel boundary cost on compressed K197 cell 26. -/
public theorem gaussian_k197_cell26_boundary_le {L : ℝ} (hL : L ∈ Set.Icc 679 (5433 / 8)) :
    let y := (1001228255951 / 1000000000000 : ℝ) * L / 2
    (-4 : ℝ) * (Chebyshev.psi (y ^ 2) - y ^ 2) * quarterWeight656 (y ^ 2) (y ^ 2) ≤ 0.165 := by
  apply
    k197_boundary_from_row (s := 1001228255951 / 1000000000000) (A := 115543) (B := 115587) (e :=
      146) (by norm_num only) (by norm_num only) hL (by norm_num only) (by norm_num only)
      (by norm_num only) (fun _ hl hu ↦ psi_k197_cell26 hl hu) (by norm_num only)

/-- Abel boundary cost on compressed K197 cell 27. -/
public theorem gaussian_k197_cell27_boundary_le {L : ℝ} (hL : L ∈ Set.Icc (5433 / 8) (2717 / 4)) :
    let y := (1001228255951 / 1000000000000 : ℝ) * L / 2
    (-4 : ℝ) * (Chebyshev.psi (y ^ 2) - y ^ 2) * quarterWeight656 (y ^ 2) (y ^ 2) ≤ 0.159 := by
  apply
    k197_boundary_from_row (s := 1001228255951 / 1000000000000) (A := 115586) (B := 115629) (e :=
      141) (by norm_num only) (by norm_num only) hL (by norm_num only) (by norm_num only)
      (by norm_num only) (fun _ hl hu ↦ psi_k197_cell27 hl hu) (by norm_num only)

/-- Abel boundary cost on compressed K197 cell 28. -/
public theorem gaussian_k197_cell28_boundary_le {L : ℝ} (hL : L ∈ Set.Icc (2717 / 4) (1359 / 2)) :
    let y := (50062853417 / 50000000000 : ℝ) * L / 2
    (-4 : ℝ) * (Chebyshev.psi (y ^ 2) - y ^ 2) * quarterWeight656 (y ^ 2) (y ^ 2) ≤ 0.164 := by
  apply
    k197_boundary_from_row (s := 50062853417 / 50000000000) (A := 115635) (B := 115721) (e := 145)
      (by norm_num only) (by norm_num only) hL (by norm_num only) (by norm_num only)
      (by norm_num only) (fun _ hl hu ↦ psi_k197_cell28 hl hu) (by norm_num only)

/-- Abel boundary cost on compressed K197 cell 29. -/
public theorem gaussian_k197_cell29_boundary_le {L : ℝ} (hL : L ∈ Set.Icc (1359 / 2) (5437 / 8)) :
    let y := (50062853417 / 50000000000 : ℝ) * L / 2
    (-4 : ℝ) * (Chebyshev.psi (y ^ 2) - y ^ 2) * quarterWeight656 (y ^ 2) (y ^ 2) ≤ 0.170 := by
  apply
    k197_boundary_from_row (s := 50062853417 / 50000000000) (A := 115720) (B := 115764) (e := 151)
      (by norm_num only) (by norm_num only) hL (by norm_num only) (by norm_num only)
      (by norm_num only) (fun _ hl hu ↦ psi_k197_cell29 hl hu) (by norm_num only)

/-- Abel boundary cost on compressed K197 cell 30. -/
public theorem gaussian_k197_cell30_boundary_le {L : ℝ} (hL : L ∈ Set.Icc (5437 / 8) (2719 / 4)) :
    let y := (50062853417 / 50000000000 : ℝ) * L / 2
    (-4 : ℝ) * (Chebyshev.psi (y ^ 2) - y ^ 2) * quarterWeight656 (y ^ 2) (y ^ 2) ≤ 0.139 := by
  apply
    k197_boundary_from_row (s := 50062853417 / 50000000000) (A := 115763) (B := 115806) (e := 123)
      (by norm_num only) (by norm_num only) hL (by norm_num only) (by norm_num only)
      (by norm_num only) (fun _ hl hu ↦ psi_k197_cell30 hl hu) (by norm_num only)

/-- Abel boundary cost on compressed K197 cell 31. -/
public theorem gaussian_k197_cell31_boundary_le {L : ℝ} (hL : L ∈ Set.Icc (2719 / 4) (2723 / 4)) :
    let y := (500642918837 / 500000000000 : ℝ) * L / 2
    (-4 : ℝ) * (Chebyshev.psi (y ^ 2) - y ^ 2) * quarterWeight656 (y ^ 2) (y ^ 2) ≤ 0.095 := by
  apply
    k197_boundary_from_row (s := 500642918837 / 500000000000) (A := 115812) (B := 116154) (e := 84)
      (by norm_num only) (by norm_num only) hL (by norm_num only) (by norm_num only)
      (by norm_num only) (fun _ hl hu ↦ psi_k197_cell31 hl hu) (by norm_num only)

/-- Abel boundary cost on compressed K197 cell 32. -/
public theorem gaussian_k197_cell32_boundary_le {L : ℝ} (hL : L ∈ Set.Icc (2723 / 4) (2727 / 4)) :
    let y := (250335811891 / 250000000000 : ℝ) * L / 2
    (-4 : ℝ) * (Chebyshev.psi (y ^ 2) - y ^ 2) * quarterWeight656 (y ^ 2) (y ^ 2) ≤ 0.090 := by
  apply
    k197_boundary_from_row (s := 250335811891 / 250000000000) (A := 116166) (B := 116509) (e := 80)
      (by norm_num only) (by norm_num only) hL (by norm_num only) (by norm_num only)
      (by norm_num only) (fun _ hl hu ↦ psi_k197_cell32 hl hu) (by norm_num only)

/-- Abel boundary cost on compressed K197 cell 33. -/
public theorem gaussian_k197_cell33_boundary_le {L : ℝ} (hL : L ∈ Set.Icc (2727 / 4) (2729 / 4)) :
    let y := (1001400486393 / 1000000000000 : ℝ) * L / 2
    (-4 : ℝ) * (Chebyshev.psi (y ^ 2) - y ^ 2) * quarterWeight656 (y ^ 2) (y ^ 2) ≤ 0.129 := by
  apply
    k197_boundary_from_row (s := 1001400486393 / 1000000000000) (A := 116521) (B := 116693) (e :=
      114) (by norm_num only) (by norm_num only) hL (by norm_num only) (by norm_num only)
      (by norm_num only) (fun _ hl hu ↦ psi_k197_cell33 hl hu) (by norm_num only)

end PseudoPrime.PrimeTestBounds.MillerRabin
