/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.NumberTheory.Chebyshev
import all PseudoPrime.PrimeTestBounds.MillerRabin.SignedPsiRows
import all PseudoPrime.AnalyticNumberTheory.JointChebyshev.PsiQuarterBridge
import all PseudoPrime.AnalyticNumberTheory.JointChebyshev.GcdStep
import all PseudoPrime.AnalyticNumberTheory.JointChebyshev.SignedWalkChunks

/-! # Signed psi bounds for K137 and the first ten K197 cells -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private def gaussianPsiRows : List SignedPsiRow :=
  [⟨110130, 110297, -62000000000000⟩, ⟨110303, 110387, -65000000000000⟩,
    ⟨110389, 110556, -97000000000000⟩, ⟨110562, 110729, -78000000000000⟩,
    ⟨110735, 111069, -68000000000000⟩, ⟨111081, 111416, -76000000000000⟩,
    ⟨111428, 111596, -84000000000000⟩, ⟨111602, 111938, -85000000000000⟩,
    ⟨111950, 112286, -77000000000000⟩, ⟨112298, 112635, -75000000000000⟩,
    ⟨112647, 112816, -98000000000000⟩, ⟨112822, 112907, -126000000000000⟩]

/-- The fallback and twelve requested bounds used by every checkpoint. -/
private def k137Floor (n : ℕ) : ℤ :=
  signedRowFloor (-1000000000000000) n gaussianPsiRows

/-- The initial state of checkpoint 0. -/
private def cursor0 : AnalyticNumberTheory.JointChebyshev.Edge :=
  AnalyticNumberTheory.JointChebyshev.bridgeStart

/-- The initial state of checkpoint 1. -/
private def cursor1 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨106795, 106850447736131209, 106851371795436483, 375783751498545, 375788393804346⟩

/-- The initial state of checkpoint 2. -/
private def cursor2 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨107051, 107082043856994745, 107082968075973639, 375783751498545, 375788393804346⟩

/-- The initial state of checkpoint 3. -/
private def cursor3 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨107307, 107336849367518476, 107337774018368600, 375783751498545, 375788393804346⟩

/-- The initial state of checkpoint 4. -/
private def cursor4 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨107563, 107499030727898741, 107499955894161676, 375783751498545, 375788393804346⟩

/-- The initial state of checkpoint 5. -/
private def cursor5 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨107819, 107742356693979657, 107743283169990717, 375783751498545, 375788393804346⟩

/-- The initial state of checkpoint 6. -/
private def cursor6 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨108075, 108020500144518484, 108021428826076412, 375783751498545, 375788393804346⟩

/-- The initial state of checkpoint 7. -/
private def cursor7 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨108331, 108298701140097793, 108299632888111626, 375783751498545, 375788393804346⟩

/-- The initial state of checkpoint 8. -/
private def cursor8 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨108587, 108553772473457249, 108554707410971455, 375783751498545, 375788393804346⟩

/-- The initial state of checkpoint 9. -/
private def cursor9 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨108843, 108774107856180702, 108775042824861413, 375783751498545, 375788393804346⟩

/-- The initial state of checkpoint 10. -/
private def cursor10 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨109099, 109075673980407404, 109076609141066463, 375783751498545, 375788393804346⟩

/-- The initial state of checkpoint 11. -/
private def cursor11 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨109355, 109330896386326561, 109331831964910867, 375783751498545, 375788393804346⟩

/-- The initial state of checkpoint 12. -/
private def cursor12 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨109611, 109649992869268955, 109650929500329275, 381585869620603, 381590553754195⟩

/-- The initial state of checkpoint 13. -/
private def cursor13 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨109867, 109893719505690821, 109894657455653095, 381585869620603, 381590553754195⟩

/-- The initial state of checkpoint 14. -/
private def cursor14 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨110123, 110125880834406254, 110126820543193357, 381585869620603, 381590553754195⟩

/-- The initial state of checkpoint 15. -/
private def cursor15 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨110379, 110323261158485013, 110324202997754406, 381585869620603, 381590553754195⟩

/-- The initial state of checkpoint 16. -/
private def cursor16 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨110635, 110613587614861984, 110614532743677906, 381585869620603, 381590553754195⟩

/-- The initial state of checkpoint 17. -/
private def cursor17 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨110891, 110834276109727790, 110835221266765548, 381585869620603, 381590553754195⟩

/-- The initial state of checkpoint 18. -/
private def cursor18 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨111147, 111124710212603523, 111125655553738200, 381585869620603, 381590553754195⟩

/-- The initial state of checkpoint 19. -/
private def cursor19 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨111403, 111333864592343226, 111334810271608508, 381585869620603, 381590553754195⟩

/-- The initial state of checkpoint 20. -/
private def cursor20 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨111659, 111601171805559413, 111602118318227513, 381585869620603, 381590553754195⟩

/-- The initial state of checkpoint 21. -/
private def cursor21 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨111915, 111880157850005578, 111881105786383297, 381585869620603, 381590553754195⟩

/-- The initial state of checkpoint 22. -/
private def cursor22 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨112171, 112124318780451748, 112125268549679908, 381585869620603, 381590553754195⟩

/-- The initial state of checkpoint 23. -/
private def cursor23 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨112427, 112415039099059608, 112415991808730107, 381585869620603, 381590553754195⟩

/-- The initial state of checkpoint 24. -/
private def cursor24 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨112683, 112624402129929675, 112625357183989852, 381585869620603, 381590553754195⟩

/-- The initial state of checkpoint 25. -/
private def cursor25 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨112908, 112787268532524963, 112788223601747316, 381585869620603, 381590553754195⟩

/-- Validate the signed floors and the terminal state of block 0. -/
private theorem checkPart0 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor
        (fun atEnd ↦ decide (atEnd = cursor1)) 256 cursor0 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Validate the signed floors and the terminal state of block 1. -/
private theorem checkPart1 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor
        (fun atEnd ↦ decide (atEnd = cursor2)) 256 cursor1 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Validate the signed floors and the terminal state of block 2. -/
private theorem checkPart2 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor
        (fun atEnd ↦ decide (atEnd = cursor3)) 256 cursor2 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Validate the signed floors and the terminal state of block 3. -/
private theorem checkPart3 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor
        (fun atEnd ↦ decide (atEnd = cursor4)) 256 cursor3 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Validate the signed floors and the terminal state of block 4. -/
private theorem checkPart4 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor
        (fun atEnd ↦ decide (atEnd = cursor5)) 256 cursor4 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Validate the signed floors and the terminal state of block 5. -/
private theorem checkPart5 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor
        (fun atEnd ↦ decide (atEnd = cursor6)) 256 cursor5 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Validate the signed floors and the terminal state of block 6. -/
private theorem checkPart6 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor
        (fun atEnd ↦ decide (atEnd = cursor7)) 256 cursor6 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Validate the signed floors and the terminal state of block 7. -/
private theorem checkPart7 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor
        (fun atEnd ↦ decide (atEnd = cursor8)) 256 cursor7 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Validate the signed floors and the terminal state of block 8. -/
private theorem checkPart8 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor
        (fun atEnd ↦ decide (atEnd = cursor9)) 256 cursor8 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Validate the signed floors and the terminal state of block 9. -/
private theorem checkPart9 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor
        (fun atEnd ↦ decide (atEnd = cursor10)) 256 cursor9 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Validate the signed floors and the terminal state of block 10. -/
private theorem checkPart10 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor
        (fun atEnd ↦ decide (atEnd = cursor11)) 256 cursor10 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Validate the signed floors and the terminal state of block 11. -/
private theorem checkPart11 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor
        (fun atEnd ↦ decide (atEnd = cursor12)) 256 cursor11 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Validate the signed floors and the terminal state of block 12. -/
private theorem checkPart12 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor
        (fun atEnd ↦ decide (atEnd = cursor13)) 256 cursor12 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Validate the signed floors and the terminal state of block 13. -/
private theorem checkPart13 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor
        (fun atEnd ↦ decide (atEnd = cursor14)) 256 cursor13 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Validate the signed floors and the terminal state of block 14. -/
private theorem checkPart14 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor
        (fun atEnd ↦ decide (atEnd = cursor15)) 256 cursor14 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Validate the signed floors and the terminal state of block 15. -/
private theorem checkPart15 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor
        (fun atEnd ↦ decide (atEnd = cursor16)) 256 cursor15 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Validate the signed floors and the terminal state of block 16. -/
private theorem checkPart16 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor
        (fun atEnd ↦ decide (atEnd = cursor17)) 256 cursor16 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Validate the signed floors and the terminal state of block 17. -/
private theorem checkPart17 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor
        (fun atEnd ↦ decide (atEnd = cursor18)) 256 cursor17 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Validate the signed floors and the terminal state of block 18. -/
private theorem checkPart18 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor
        (fun atEnd ↦ decide (atEnd = cursor19)) 256 cursor18 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Validate the signed floors and the terminal state of block 19. -/
private theorem checkPart19 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor
        (fun atEnd ↦ decide (atEnd = cursor20)) 256 cursor19 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Validate the signed floors and the terminal state of block 20. -/
private theorem checkPart20 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor
        (fun atEnd ↦ decide (atEnd = cursor21)) 256 cursor20 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Validate the signed floors and the terminal state of block 21. -/
private theorem checkPart21 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor
        (fun atEnd ↦ decide (atEnd = cursor22)) 256 cursor21 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Validate the signed floors and the terminal state of block 22. -/
private theorem checkPart22 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor
        (fun atEnd ↦ decide (atEnd = cursor23)) 256 cursor22 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Validate the signed floors and the terminal state of block 23. -/
private theorem checkPart23 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor
        (fun atEnd ↦ decide (atEnd = cursor24)) 256 cursor23 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Validate the signed floors and the terminal state of block 24. -/
private theorem checkPart24 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor
        (fun atEnd ↦ decide (atEnd = cursor25)) 225 cursor24 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

section

attribute [local irreducible] AnalyticNumberTheory.JointChebyshev.signedWalk

/-- Combine the checked blocks from checkpoint 24 onward. -/
private theorem checkedFrom24 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor 225 cursor24 =
      true := by
  have hz :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor 0 cursor25 =
      true := by
    rw [AnalyticNumberTheory.JointChebyshev.signedWalk]
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor checkPart24 hz

/-- Combine the checked blocks from checkpoint 23 onward. -/
private theorem checkedFrom23 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor 481 cursor23 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor checkPart23
      checkedFrom24

/-- Combine the checked blocks from checkpoint 22 onward. -/
private theorem checkedFrom22 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor 737 cursor22 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor checkPart22
      checkedFrom23

/-- Combine the checked blocks from checkpoint 21 onward. -/
private theorem checkedFrom21 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor 993 cursor21 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor checkPart21
      checkedFrom22

/-- Combine the checked blocks from checkpoint 20 onward. -/
private theorem checkedFrom20 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor 1249 cursor20 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor checkPart20
      checkedFrom21

/-- Combine the checked blocks from checkpoint 19 onward. -/
private theorem checkedFrom19 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor 1505 cursor19 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor checkPart19
      checkedFrom20

/-- Combine the checked blocks from checkpoint 18 onward. -/
private theorem checkedFrom18 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor 1761 cursor18 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor checkPart18
      checkedFrom19

/-- Combine the checked blocks from checkpoint 17 onward. -/
private theorem checkedFrom17 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor 2017 cursor17 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor checkPart17
      checkedFrom18

/-- Combine the checked blocks from checkpoint 16 onward. -/
private theorem checkedFrom16 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor 2273 cursor16 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor checkPart16
      checkedFrom17

/-- Combine the checked blocks from checkpoint 15 onward. -/
private theorem checkedFrom15 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor 2529 cursor15 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor checkPart15
      checkedFrom16

/-- Combine the checked blocks from checkpoint 14 onward. -/
private theorem checkedFrom14 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor 2785 cursor14 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor checkPart14
      checkedFrom15

/-- Combine the checked blocks from checkpoint 13 onward. -/
private theorem checkedFrom13 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor 3041 cursor13 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor checkPart13
      checkedFrom14

/-- Combine the checked blocks from checkpoint 12 onward. -/
private theorem checkedFrom12 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor 3297 cursor12 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor checkPart12
      checkedFrom13

/-- Combine the checked blocks from checkpoint 11 onward. -/
private theorem checkedFrom11 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor 3553 cursor11 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor checkPart11
      checkedFrom12

/-- Combine the checked blocks from checkpoint 10 onward. -/
private theorem checkedFrom10 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor 3809 cursor10 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor checkPart10
      checkedFrom11

/-- Combine the checked blocks from checkpoint 9 onward. -/
private theorem checkedFrom9 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor 4065 cursor9 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor checkPart9 checkedFrom10

/-- Combine the checked blocks from checkpoint 8 onward. -/
private theorem checkedFrom8 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor 4321 cursor8 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor checkPart8 checkedFrom9

/-- Combine the checked blocks from checkpoint 7 onward. -/
private theorem checkedFrom7 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor 4577 cursor7 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor checkPart7 checkedFrom8

/-- Combine the checked blocks from checkpoint 6 onward. -/
private theorem checkedFrom6 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor 4833 cursor6 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor checkPart6 checkedFrom7

/-- Combine the checked blocks from checkpoint 5 onward. -/
private theorem checkedFrom5 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor 5089 cursor5 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor checkPart5 checkedFrom6

/-- Combine the checked blocks from checkpoint 4 onward. -/
private theorem checkedFrom4 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor 5345 cursor4 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor checkPart4 checkedFrom5

/-- Combine the checked blocks from checkpoint 3 onward. -/
private theorem checkedFrom3 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor 5601 cursor3 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor checkPart3 checkedFrom4

/-- Combine the checked blocks from checkpoint 2 onward. -/
private theorem checkedFrom2 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor 5857 cursor2 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor checkPart2 checkedFrom3

/-- Combine the checked blocks from checkpoint 1 onward. -/
private theorem checkedFrom1 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor 6113 cursor1 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor checkPart1 checkedFrom2

/-- Combine the checked blocks from checkpoint 0 onward. -/
private theorem checkedFrom0 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor 6369 cursor0 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908) k137Floor checkPart0 checkedFrom1

end

/-- The combined signed checks supply all twelve later K137 cells. -/
private theorem gaussian_rows_checked :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 106539 112908)
        (fun n ↦ signedRowFloor (-1000000000000000) n gaussianPsiRows) 6369
        AnalyticNumberTheory.JointChebyshev.bridgeStart =
      true :=
  checkedFrom0

private theorem gaussian_psi_row {r : SignedPsiRow} (hr : r ∈ gaussianPsiRows)
    (ha : 106539 ≤ r.left + 1) (hb : r.right < 112908) (hlt : r.left < r.right) {x : ℝ}
    (hl : (r.left : ℝ) ≤ x) (hu : x ≤ r.right) :
    (r.floor : ℝ) / AnalyticNumberTheory.JointChebyshev.scale ≤ Chebyshev.psi x - x :=
  signed_row_of_walk hr AnalyticNumberTheory.JointChebyshev.bridge_start_valid (by decide)
    (by decide) (by decide) gaussian_rows_checked ha hb hlt hl hu

/-- Signed psi floor on the squared-cutoff interval for k137 second. -/
theorem psi_k137_second {x : ℝ} (hl : 110130 ≤ x) (hu : x ≤ 110297) :
    -62 ≤ Chebyshev.psi x - x := by
  have h :=
    gaussian_psi_row (r := ⟨110130, 110297, -62000000000000⟩) (by decide) (by decide) (by decide)
      (by decide) hl hu
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  linarith only [h]

/-- Signed psi floor on the squared-cutoff interval for k137 third. -/
theorem psi_k137_third {x : ℝ} (hl : 110303 ≤ x) (hu : x ≤ 110387) : -65 ≤ Chebyshev.psi x - x := by
  have h :=
    gaussian_psi_row (r := ⟨110303, 110387, -65000000000000⟩) (by decide) (by decide) (by decide)
      (by decide) hl hu
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  linarith only [h]

/-- Signed psi floor on the squared-cutoff interval for k197 first. -/
theorem psi_k197_first {x : ℝ} (hl : 110389 ≤ x) (hu : x ≤ 110556) : -97 ≤ Chebyshev.psi x - x := by
  have h :=
    gaussian_psi_row (r := ⟨110389, 110556, -97000000000000⟩) (by decide) (by decide) (by decide)
      (by decide) hl hu
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  linarith only [h]

/-- Signed psi floor on the squared-cutoff interval for k197 cell2. -/
theorem psi_k197_cell2 {x : ℝ} (hl : 110562 ≤ x) (hu : x ≤ 110729) : -78 ≤ Chebyshev.psi x - x := by
  have h :=
    gaussian_psi_row (r := ⟨110562, 110729, -78000000000000⟩) (by decide) (by decide) (by decide)
      (by decide) hl hu
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  linarith only [h]

/-- Signed psi floor on the squared-cutoff interval for k197 cell3. -/
theorem psi_k197_cell3 {x : ℝ} (hl : 110735 ≤ x) (hu : x ≤ 111069) : -68 ≤ Chebyshev.psi x - x := by
  have h :=
    gaussian_psi_row (r := ⟨110735, 111069, -68000000000000⟩) (by decide) (by decide) (by decide)
      (by decide) hl hu
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  linarith only [h]

/-- Signed psi floor on the squared-cutoff interval for k197 cell4. -/
theorem psi_k197_cell4 {x : ℝ} (hl : 111081 ≤ x) (hu : x ≤ 111416) : -76 ≤ Chebyshev.psi x - x := by
  have h :=
    gaussian_psi_row (r := ⟨111081, 111416, -76000000000000⟩) (by decide) (by decide) (by decide)
      (by decide) hl hu
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  linarith only [h]

/-- Signed psi floor on the squared-cutoff interval for k197 cell5. -/
theorem psi_k197_cell5 {x : ℝ} (hl : 111428 ≤ x) (hu : x ≤ 111596) : -84 ≤ Chebyshev.psi x - x := by
  have h :=
    gaussian_psi_row (r := ⟨111428, 111596, -84000000000000⟩) (by decide) (by decide) (by decide)
      (by decide) hl hu
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  linarith only [h]

/-- Signed psi floor on the squared-cutoff interval for k197 cell6. -/
theorem psi_k197_cell6 {x : ℝ} (hl : 111602 ≤ x) (hu : x ≤ 111938) : -85 ≤ Chebyshev.psi x - x := by
  have h :=
    gaussian_psi_row (r := ⟨111602, 111938, -85000000000000⟩) (by decide) (by decide) (by decide)
      (by decide) hl hu
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  linarith only [h]

/-- Signed psi floor on the squared-cutoff interval for k197 cell7. -/
theorem psi_k197_cell7 {x : ℝ} (hl : 111950 ≤ x) (hu : x ≤ 112286) : -77 ≤ Chebyshev.psi x - x := by
  have h :=
    gaussian_psi_row (r := ⟨111950, 112286, -77000000000000⟩) (by decide) (by decide) (by decide)
      (by decide) hl hu
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  linarith only [h]

/-- Signed psi floor on the squared-cutoff interval for k197 cell8. -/
theorem psi_k197_cell8 {x : ℝ} (hl : 112298 ≤ x) (hu : x ≤ 112635) : -75 ≤ Chebyshev.psi x - x := by
  have h :=
    gaussian_psi_row (r := ⟨112298, 112635, -75000000000000⟩) (by decide) (by decide) (by decide)
      (by decide) hl hu
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  linarith only [h]

/-- Signed psi floor on the squared-cutoff interval for k197 cell9. -/
theorem psi_k197_cell9 {x : ℝ} (hl : 112647 ≤ x) (hu : x ≤ 112816) : -98 ≤ Chebyshev.psi x - x := by
  have h :=
    gaussian_psi_row (r := ⟨112647, 112816, -98000000000000⟩) (by decide) (by decide) (by decide)
      (by decide) hl hu
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  linarith only [h]

/-- Signed psi floor on the squared-cutoff interval for k197 cell10. -/
theorem psi_k197_cell10 {x : ℝ} (hl : 112822 ≤ x) (hu : x ≤ 112907) :
    -126 ≤ Chebyshev.psi x - x := by
  have h :=
    gaussian_psi_row (r := ⟨112822, 112907, -126000000000000⟩) (by decide) (by decide) (by decide)
      (by decide) hl hu
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  linarith only [h]

end PseudoPrime.PrimeTestBounds.MillerRabin
