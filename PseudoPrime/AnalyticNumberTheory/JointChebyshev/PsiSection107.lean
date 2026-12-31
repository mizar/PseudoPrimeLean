/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.JointChebyshev.SignedWalk
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.Band3500
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighJoin3500To41539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighJoin41539To81539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch81539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch86539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch91539
import all PseudoPrime.AnalyticNumberTheory.JointChebyshev.SignedWalk
import all PseudoPrime.AnalyticNumberTheory.JointChebyshev.GcdStep
import all PseudoPrime.AnalyticNumberTheory.JointChebyshev.SignedWalkChunks

/-! # Signed Chebyshev lower bounds for the section 107 intervals -/

public section

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

private def start : Edge :=
  ⟨96539, 96648815437795990, 96649678592660318, 354688711387439, 354692955040586⟩

private def first : Edge :=
  ⟨86539, 86566559281221489, 86567344155290023, 348961863957856, 348966058918126⟩

private def middle : Edge :=
  ⟨91539, 91524323397062698, 91525148737217362, 348961863957856, 348966058918126⟩

private theorem first_valid : Valid first := by
  exact (batch81539 (joined41539To81539 (joined3500To41539 prefix3500.1).1).1).1

private theorem middle_valid : Valid middle :=
  (batch86539 first_valid).1

private theorem start_valid : Valid start :=
  (batch91539 middle_valid).1

private def sectionLower (n : ℕ) : ℤ :=
  if 97346 ≤ n then 7900000000000
  else
    if 94865 ≤ n then 25000000000000
    else
      if 92417 ≤ n then -36000000000000
      else if 90001 ≤ n then -89000000000000 else -1000000000000000

/-- The checked cursor after block 1 of the first walk. -/
private def firstCursor1 : Edge :=
  ⟨86795, 86782586657685066, 86783372088644260, 348961863957856, 348966058918126⟩

/-- The checked cursor after block 2 of the first walk. -/
private def firstCursor2 : Edge :=
  ⟨87051, 87021418084630644, 87022204723835362, 348961863957856, 348966058918126⟩

/-- The checked cursor after block 3 of the first walk. -/
private def firstCursor3 : Edge :=
  ⟨87307, 87271686303096333, 87272474994078081, 348961863957856, 348966058918126⟩

/-- The checked cursor after block 4 of the first walk. -/
private def firstCursor4 : Edge :=
  ⟨87563, 87556158153448364, 87556950352325354, 348961863957856, 348966058918126⟩

/-- The checked cursor after block 5 of the first walk. -/
private def firstCursor5 : Edge :=
  ⟨87819, 87852078883580377, 87852876017685257, 348961863957856, 348966058918126⟩

/-- The checked cursor after block 6 of the first walk. -/
private def firstCursor6 : Edge :=
  ⟨88075, 88091153223209787, 88091955373056166, 348961863957856, 348966058918126⟩

/-- The checked cursor after block 7 of the first walk. -/
private def firstCursor7 : Edge :=
  ⟨88331, 88273353665714361, 88274155845146594, 348961863957856, 348966058918126⟩

/-- The checked cursor after block 8 of the first walk. -/
private def firstCursor8 : Edge :=
  ⟨88587, 88444205884911967, 88445008209345198, 348961863957856, 348966058918126⟩

/-- The checked cursor after block 9 of the first walk. -/
private def firstCursor9 : Edge :=
  ⟨88843, 88729036627811148, 88729839653915543, 348961863957856, 348966058918126⟩

/-- The checked cursor after block 10 of the first walk. -/
private def firstCursor10 : Edge :=
  ⟨89099, 89013938027677597, 89014742387548387, 348961863957856, 348966058918126⟩

/-- The checked cursor after block 11 of the first walk. -/
private def firstCursor11 : Edge :=
  ⟨89355, 89253311688536632, 89254117833145906, 348961863957856, 348966058918126⟩

/-- The checked cursor after block 12 of the first walk. -/
private def firstCursor12 : Edge :=
  ⟨89611, 89561160660437808, 89561970325440309, 348961863957856, 348966058918126⟩

/-- The checked cursor after block 13 of the first walk. -/
private def firstCursor13 : Edge :=
  ⟨89867, 89812062024347229, 89812875655819188, 348961863957856, 348966058918126⟩

/-- The checked cursor after block 14 of the first walk. -/
private def firstCursor14 : Edge :=
  ⟨90123, 90131472208141390, 90132292307336126, 348961863957856, 348966058918126⟩

/-- The checked cursor after block 15 of the first walk. -/
private def firstCursor15 : Edge :=
  ⟨90379, 90382498459638886, 90383318589875603, 348961863957856, 348966058918126⟩

/-- The checked cursor after block 16 of the first walk. -/
private def firstCursor16 : Edge :=
  ⟨90635, 90633586808097165, 90634407150469057, 348961863957856, 348966058918126⟩

/-- The checked cursor after block 17 of the first walk. -/
private def firstCursor17 : Edge :=
  ⟨90891, 90861906166911698, 90862727032920363, 348961863957856, 348966058918126⟩

/-- The checked cursor after block 18 of the first walk. -/
private def firstCursor18 : Edge :=
  ⟨91147, 91113121410927728, 91113943412228304, 348961863957856, 348966058918126⟩

/-- The checked cursor after block 19 of the first walk. -/
private def firstCursor19 : Edge :=
  ⟨91403, 91398662385155189, 91399486481512253, 348961863957856, 348966058918126⟩

/-- The checked cursor after block 20 of the first walk. -/
private def firstCursor20 : Edge :=
  ⟨91539, 91524323397062698, 91525148737217362, 348961863957856, 348966058918126⟩

/-- Check the floors and endpoint of this block. -/
private theorem first_block0 :
    signedWalkEnd (gcdStep 86539 91539) sectionLower (fun t ↦ decide (t = firstCursor1)) 256 first =
      true := by
  apply signed_walk_checkpoint
  decide +kernel

/-- Check the floors and endpoint of this block. -/
private theorem first_block1 :
    signedWalkEnd (gcdStep 86539 91539) sectionLower (fun t ↦ decide (t = firstCursor2)) 256
        firstCursor1 =
      true := by
  apply signed_walk_checkpoint
  decide +kernel

/-- Check the floors and endpoint of this block. -/
private theorem first_block2 :
    signedWalkEnd (gcdStep 86539 91539) sectionLower (fun t ↦ decide (t = firstCursor3)) 256
        firstCursor2 =
      true := by
  apply signed_walk_checkpoint
  decide +kernel

/-- Check the floors and endpoint of this block. -/
private theorem first_block3 :
    signedWalkEnd (gcdStep 86539 91539) sectionLower (fun t ↦ decide (t = firstCursor4)) 256
        firstCursor3 =
      true := by
  apply signed_walk_checkpoint
  decide +kernel

/-- Check the floors and endpoint of this block. -/
private theorem first_block4 :
    signedWalkEnd (gcdStep 86539 91539) sectionLower (fun t ↦ decide (t = firstCursor5)) 256
        firstCursor4 =
      true := by
  apply signed_walk_checkpoint
  decide +kernel

/-- Check the floors and endpoint of this block. -/
private theorem first_block5 :
    signedWalkEnd (gcdStep 86539 91539) sectionLower (fun t ↦ decide (t = firstCursor6)) 256
        firstCursor5 =
      true := by
  apply signed_walk_checkpoint
  decide +kernel

/-- Check the floors and endpoint of this block. -/
private theorem first_block6 :
    signedWalkEnd (gcdStep 86539 91539) sectionLower (fun t ↦ decide (t = firstCursor7)) 256
        firstCursor6 =
      true := by
  apply signed_walk_checkpoint
  decide +kernel

/-- Check the floors and endpoint of this block. -/
private theorem first_block7 :
    signedWalkEnd (gcdStep 86539 91539) sectionLower (fun t ↦ decide (t = firstCursor8)) 256
        firstCursor7 =
      true := by
  apply signed_walk_checkpoint
  decide +kernel

/-- Check the floors and endpoint of this block. -/
private theorem first_block8 :
    signedWalkEnd (gcdStep 86539 91539) sectionLower (fun t ↦ decide (t = firstCursor9)) 256
        firstCursor8 =
      true := by
  apply signed_walk_checkpoint
  decide +kernel

/-- Check the floors and endpoint of this block. -/
private theorem first_block9 :
    signedWalkEnd (gcdStep 86539 91539) sectionLower (fun t ↦ decide (t = firstCursor10)) 256
        firstCursor9 =
      true := by
  apply signed_walk_checkpoint
  decide +kernel

/-- Check the floors and endpoint of this block. -/
private theorem first_block10 :
    signedWalkEnd (gcdStep 86539 91539) sectionLower (fun t ↦ decide (t = firstCursor11)) 256
        firstCursor10 =
      true := by
  apply signed_walk_checkpoint
  decide +kernel

/-- Check the floors and endpoint of this block. -/
private theorem first_block11 :
    signedWalkEnd (gcdStep 86539 91539) sectionLower (fun t ↦ decide (t = firstCursor12)) 256
        firstCursor11 =
      true := by
  apply signed_walk_checkpoint
  decide +kernel

/-- Check the floors and endpoint of this block. -/
private theorem first_block12 :
    signedWalkEnd (gcdStep 86539 91539) sectionLower (fun t ↦ decide (t = firstCursor13)) 256
        firstCursor12 =
      true := by
  apply signed_walk_checkpoint
  decide +kernel

/-- Check the floors and endpoint of this block. -/
private theorem first_block13 :
    signedWalkEnd (gcdStep 86539 91539) sectionLower (fun t ↦ decide (t = firstCursor14)) 256
        firstCursor13 =
      true := by
  apply signed_walk_checkpoint
  decide +kernel

/-- Check the floors and endpoint of this block. -/
private theorem first_block14 :
    signedWalkEnd (gcdStep 86539 91539) sectionLower (fun t ↦ decide (t = firstCursor15)) 256
        firstCursor14 =
      true := by
  apply signed_walk_checkpoint
  decide +kernel

/-- Check the floors and endpoint of this block. -/
private theorem first_block15 :
    signedWalkEnd (gcdStep 86539 91539) sectionLower (fun t ↦ decide (t = firstCursor16)) 256
        firstCursor15 =
      true := by
  apply signed_walk_checkpoint
  decide +kernel

/-- Check the floors and endpoint of this block. -/
private theorem first_block16 :
    signedWalkEnd (gcdStep 86539 91539) sectionLower (fun t ↦ decide (t = firstCursor17)) 256
        firstCursor16 =
      true := by
  apply signed_walk_checkpoint
  decide +kernel

/-- Check the floors and endpoint of this block. -/
private theorem first_block17 :
    signedWalkEnd (gcdStep 86539 91539) sectionLower (fun t ↦ decide (t = firstCursor18)) 256
        firstCursor17 =
      true := by
  apply signed_walk_checkpoint
  decide +kernel

/-- Check the floors and endpoint of this block. -/
private theorem first_block18 :
    signedWalkEnd (gcdStep 86539 91539) sectionLower (fun t ↦ decide (t = firstCursor19)) 256
        firstCursor18 =
      true := by
  apply signed_walk_checkpoint
  decide +kernel

/-- Check the floors and endpoint of this block. -/
private theorem first_block19 :
    signedWalkEnd (gcdStep 86539 91539) sectionLower (fun t ↦ decide (t = firstCursor20)) 136
        firstCursor19 =
      true := by
  apply signed_walk_checkpoint
  decide +kernel

section

attribute [local irreducible] signedWalk

/-- Combine the checked blocks from this cursor to the segment endpoint. -/
private theorem first_from19 :
    signedWalk (gcdStep 86539 91539) sectionLower 136 firstCursor19 = true := by
  have hz : signedWalk (gcdStep 86539 91539) sectionLower 0 firstCursor20 = true := by
    rw [signedWalk]
  exact signed_walk_join_end (gcdStep 86539 91539) sectionLower first_block19 hz

/-- Combine the checked blocks from this cursor to the segment endpoint. -/
private theorem first_from18 :
    signedWalk (gcdStep 86539 91539) sectionLower 392 firstCursor18 = true := by
  exact signed_walk_join_end (gcdStep 86539 91539) sectionLower first_block18 first_from19

/-- Combine the checked blocks from this cursor to the segment endpoint. -/
private theorem first_from17 :
    signedWalk (gcdStep 86539 91539) sectionLower 648 firstCursor17 = true := by
  exact signed_walk_join_end (gcdStep 86539 91539) sectionLower first_block17 first_from18

/-- Combine the checked blocks from this cursor to the segment endpoint. -/
private theorem first_from16 :
    signedWalk (gcdStep 86539 91539) sectionLower 904 firstCursor16 = true := by
  exact signed_walk_join_end (gcdStep 86539 91539) sectionLower first_block16 first_from17

/-- Combine the checked blocks from this cursor to the segment endpoint. -/
private theorem first_from15 :
    signedWalk (gcdStep 86539 91539) sectionLower 1160 firstCursor15 = true := by
  exact signed_walk_join_end (gcdStep 86539 91539) sectionLower first_block15 first_from16

/-- Combine the checked blocks from this cursor to the segment endpoint. -/
private theorem first_from14 :
    signedWalk (gcdStep 86539 91539) sectionLower 1416 firstCursor14 = true := by
  exact signed_walk_join_end (gcdStep 86539 91539) sectionLower first_block14 first_from15

/-- Combine the checked blocks from this cursor to the segment endpoint. -/
private theorem first_from13 :
    signedWalk (gcdStep 86539 91539) sectionLower 1672 firstCursor13 = true := by
  exact signed_walk_join_end (gcdStep 86539 91539) sectionLower first_block13 first_from14

/-- Combine the checked blocks from this cursor to the segment endpoint. -/
private theorem first_from12 :
    signedWalk (gcdStep 86539 91539) sectionLower 1928 firstCursor12 = true := by
  exact signed_walk_join_end (gcdStep 86539 91539) sectionLower first_block12 first_from13

/-- Combine the checked blocks from this cursor to the segment endpoint. -/
private theorem first_from11 :
    signedWalk (gcdStep 86539 91539) sectionLower 2184 firstCursor11 = true := by
  exact signed_walk_join_end (gcdStep 86539 91539) sectionLower first_block11 first_from12

/-- Combine the checked blocks from this cursor to the segment endpoint. -/
private theorem first_from10 :
    signedWalk (gcdStep 86539 91539) sectionLower 2440 firstCursor10 = true := by
  exact signed_walk_join_end (gcdStep 86539 91539) sectionLower first_block10 first_from11

/-- Combine the checked blocks from this cursor to the segment endpoint. -/
private theorem first_from9 :
    signedWalk (gcdStep 86539 91539) sectionLower 2696 firstCursor9 = true := by
  exact signed_walk_join_end (gcdStep 86539 91539) sectionLower first_block9 first_from10

/-- Combine the checked blocks from this cursor to the segment endpoint. -/
private theorem first_from8 :
    signedWalk (gcdStep 86539 91539) sectionLower 2952 firstCursor8 = true := by
  exact signed_walk_join_end (gcdStep 86539 91539) sectionLower first_block8 first_from9

/-- Combine the checked blocks from this cursor to the segment endpoint. -/
private theorem first_from7 :
    signedWalk (gcdStep 86539 91539) sectionLower 3208 firstCursor7 = true := by
  exact signed_walk_join_end (gcdStep 86539 91539) sectionLower first_block7 first_from8

/-- Combine the checked blocks from this cursor to the segment endpoint. -/
private theorem first_from6 :
    signedWalk (gcdStep 86539 91539) sectionLower 3464 firstCursor6 = true := by
  exact signed_walk_join_end (gcdStep 86539 91539) sectionLower first_block6 first_from7

/-- Combine the checked blocks from this cursor to the segment endpoint. -/
private theorem first_from5 :
    signedWalk (gcdStep 86539 91539) sectionLower 3720 firstCursor5 = true := by
  exact signed_walk_join_end (gcdStep 86539 91539) sectionLower first_block5 first_from6

/-- Combine the checked blocks from this cursor to the segment endpoint. -/
private theorem first_from4 :
    signedWalk (gcdStep 86539 91539) sectionLower 3976 firstCursor4 = true := by
  exact signed_walk_join_end (gcdStep 86539 91539) sectionLower first_block4 first_from5

/-- Combine the checked blocks from this cursor to the segment endpoint. -/
private theorem first_from3 :
    signedWalk (gcdStep 86539 91539) sectionLower 4232 firstCursor3 = true := by
  exact signed_walk_join_end (gcdStep 86539 91539) sectionLower first_block3 first_from4

/-- Combine the checked blocks from this cursor to the segment endpoint. -/
private theorem first_from2 :
    signedWalk (gcdStep 86539 91539) sectionLower 4488 firstCursor2 = true := by
  exact signed_walk_join_end (gcdStep 86539 91539) sectionLower first_block2 first_from3

/-- Combine the checked blocks from this cursor to the segment endpoint. -/
private theorem first_from1 :
    signedWalk (gcdStep 86539 91539) sectionLower 4744 firstCursor1 = true := by
  exact signed_walk_join_end (gcdStep 86539 91539) sectionLower first_block1 first_from2

/-- Combine the checked blocks from this cursor to the segment endpoint. -/
private theorem first_check : signedWalk (gcdStep 86539 91539) sectionLower 5000 first = true := by
  exact signed_walk_join_end (gcdStep 86539 91539) sectionLower first_block0 first_from1

end

/-- The checked cursor after block 1 of the middle walk. -/
private def middleCursor1 : Edge :=
  ⟨91795, 91729988723085814, 91730816729523679, 348961863957856, 348966058918126⟩

/-- The checked cursor after block 2 of the middle walk. -/
private def middleCursor2 : Edge :=
  ⟨92051, 91992847207623590, 91993679832490764, 348961863957856, 348966058918126⟩

/-- The checked cursor after block 3 of the middle walk. -/
private def middleCursor3 : Edge :=
  ⟨92307, 92244340161542692, 92245174748782685, 348961863957856, 348966058918126⟩

/-- The checked cursor after block 4 of the middle walk. -/
private def middleCursor4 : Edge :=
  ⟨92563, 92541625573118424, 92542460267677738, 348961863957856, 348966058918126⟩

/-- The checked cursor after block 5 of the middle walk. -/
private def middleCursor5 : Edge :=
  ⟨92819, 92861862589935031, 92862697759246875, 348961863957856, 348966058918126⟩

/-- The checked cursor after block 6 of the middle walk. -/
private def middleCursor6 : Edge :=
  ⟨93075, 93102094292588994, 93102930201925465, 348961863957856, 348966058918126⟩

/-- The checked cursor after block 7 of the middle walk. -/
private def middleCursor7 : Edge :=
  ⟨93331, 93422485554231175, 93423323270751547, 348961863957856, 348966058918126⟩

/-- The checked cursor after block 8 of the middle walk. -/
private def middleCursor8 : Edge :=
  ⟨93587, 93674285732488677, 93675125699333152, 348961863957856, 348966058918126⟩

/-- The checked cursor after block 9 of the middle walk. -/
private def middleCursor9 : Edge :=
  ⟨93843, 93846006461871310, 93846848578156150, 348961863957856, 348966058918126⟩

/-- The checked cursor after block 10 of the middle walk. -/
private def middleCursor10 : Edge :=
  ⟨94099, 94120821596568521, 94121668300592395, 348961863957856, 348966058918126⟩

/-- The checked cursor after block 11 of the middle walk. -/
private def middleCursor11 : Edge :=
  ⟨94355, 94401433124649303, 94402282202649513, 354688711387439, 354692955040586⟩

/-- The checked cursor after block 12 of the middle walk. -/
private def middleCursor12 : Edge :=
  ⟨94611, 94676384434551896, 94677233630331767, 354688711387439, 354692955040586⟩

/-- The checked cursor after block 13 of the middle walk. -/
private def middleCursor13 : Edge :=
  ⟨94867, 94928482975225149, 94929332545400894, 354688711387439, 354692955040586⟩

/-- The checked cursor after block 14 of the middle walk. -/
private def middleCursor14 : Edge :=
  ⟨95123, 95192102850340147, 95192953260679436, 354688711387439, 354692955040586⟩

/-- The checked cursor after block 15 of the middle walk. -/
private def middleCursor15 : Edge :=
  ⟨95379, 95455779341457230, 95456631147323468, 354688711387439, 354692955040586⟩

/-- The checked cursor after block 16 of the middle walk. -/
private def middleCursor16 : Edge :=
  ⟨95635, 95765387696106400, 95766242086537504, 354688711387439, 354692955040586⟩

/-- The checked cursor after block 17 of the middle walk. -/
private def middleCursor17 : Edge :=
  ⟨95891, 96006252597821940, 96007109898577919, 354688711387439, 354692955040586⟩

/-- The checked cursor after block 18 of the middle walk. -/
private def middleCursor18 : Edge :=
  ⟨96147, 96235693367477882, 96236554267236363, 354688711387439, 354692955040586⟩

/-- The checked cursor after block 19 of the middle walk. -/
private def middleCursor19 : Edge :=
  ⟨96403, 96499614385181631, 96500477506755356, 354688711387439, 354692955040586⟩

/-- The checked cursor after block 20 of the middle walk. -/
private def middleCursor20 : Edge :=
  ⟨96539, 96648815437795990, 96649678592660318, 354688711387439, 354692955040586⟩

/-- Check the floors and endpoint of this block. -/
private theorem middle_block0 :
    signedWalkEnd (gcdStep 91539 96539) sectionLower (fun t ↦ decide (t = middleCursor1)) 256
        middle =
      true := by
  apply signed_walk_checkpoint
  decide +kernel

/-- Check the floors and endpoint of this block. -/
private theorem middle_block1 :
    signedWalkEnd (gcdStep 91539 96539) sectionLower (fun t ↦ decide (t = middleCursor2)) 256
        middleCursor1 =
      true := by
  apply signed_walk_checkpoint
  decide +kernel

/-- Check the floors and endpoint of this block. -/
private theorem middle_block2 :
    signedWalkEnd (gcdStep 91539 96539) sectionLower (fun t ↦ decide (t = middleCursor3)) 256
        middleCursor2 =
      true := by
  apply signed_walk_checkpoint
  decide +kernel

/-- Check the floors and endpoint of this block. -/
private theorem middle_block3 :
    signedWalkEnd (gcdStep 91539 96539) sectionLower (fun t ↦ decide (t = middleCursor4)) 256
        middleCursor3 =
      true := by
  apply signed_walk_checkpoint
  decide +kernel

/-- Check the floors and endpoint of this block. -/
private theorem middle_block4 :
    signedWalkEnd (gcdStep 91539 96539) sectionLower (fun t ↦ decide (t = middleCursor5)) 256
        middleCursor4 =
      true := by
  apply signed_walk_checkpoint
  decide +kernel

/-- Check the floors and endpoint of this block. -/
private theorem middle_block5 :
    signedWalkEnd (gcdStep 91539 96539) sectionLower (fun t ↦ decide (t = middleCursor6)) 256
        middleCursor5 =
      true := by
  apply signed_walk_checkpoint
  decide +kernel

/-- Check the floors and endpoint of this block. -/
private theorem middle_block6 :
    signedWalkEnd (gcdStep 91539 96539) sectionLower (fun t ↦ decide (t = middleCursor7)) 256
        middleCursor6 =
      true := by
  apply signed_walk_checkpoint
  decide +kernel

/-- Check the floors and endpoint of this block. -/
private theorem middle_block7 :
    signedWalkEnd (gcdStep 91539 96539) sectionLower (fun t ↦ decide (t = middleCursor8)) 256
        middleCursor7 =
      true := by
  apply signed_walk_checkpoint
  decide +kernel

/-- Check the floors and endpoint of this block. -/
private theorem middle_block8 :
    signedWalkEnd (gcdStep 91539 96539) sectionLower (fun t ↦ decide (t = middleCursor9)) 256
        middleCursor8 =
      true := by
  apply signed_walk_checkpoint
  decide +kernel

/-- Check the floors and endpoint of this block. -/
private theorem middle_block9 :
    signedWalkEnd (gcdStep 91539 96539) sectionLower (fun t ↦ decide (t = middleCursor10)) 256
        middleCursor9 =
      true := by
  apply signed_walk_checkpoint
  decide +kernel

/-- Check the floors and endpoint of this block. -/
private theorem middle_block10 :
    signedWalkEnd (gcdStep 91539 96539) sectionLower (fun t ↦ decide (t = middleCursor11)) 256
        middleCursor10 =
      true := by
  apply signed_walk_checkpoint
  decide +kernel

/-- Check the floors and endpoint of this block. -/
private theorem middle_block11 :
    signedWalkEnd (gcdStep 91539 96539) sectionLower (fun t ↦ decide (t = middleCursor12)) 256
        middleCursor11 =
      true := by
  apply signed_walk_checkpoint
  decide +kernel

/-- Check the floors and endpoint of this block. -/
private theorem middle_block12 :
    signedWalkEnd (gcdStep 91539 96539) sectionLower (fun t ↦ decide (t = middleCursor13)) 256
        middleCursor12 =
      true := by
  apply signed_walk_checkpoint
  decide +kernel

/-- Check the floors and endpoint of this block. -/
private theorem middle_block13 :
    signedWalkEnd (gcdStep 91539 96539) sectionLower (fun t ↦ decide (t = middleCursor14)) 256
        middleCursor13 =
      true := by
  apply signed_walk_checkpoint
  decide +kernel

/-- Check the floors and endpoint of this block. -/
private theorem middle_block14 :
    signedWalkEnd (gcdStep 91539 96539) sectionLower (fun t ↦ decide (t = middleCursor15)) 256
        middleCursor14 =
      true := by
  apply signed_walk_checkpoint
  decide +kernel

/-- Check the floors and endpoint of this block. -/
private theorem middle_block15 :
    signedWalkEnd (gcdStep 91539 96539) sectionLower (fun t ↦ decide (t = middleCursor16)) 256
        middleCursor15 =
      true := by
  apply signed_walk_checkpoint
  decide +kernel

/-- Check the floors and endpoint of this block. -/
private theorem middle_block16 :
    signedWalkEnd (gcdStep 91539 96539) sectionLower (fun t ↦ decide (t = middleCursor17)) 256
        middleCursor16 =
      true := by
  apply signed_walk_checkpoint
  decide +kernel

/-- Check the floors and endpoint of this block. -/
private theorem middle_block17 :
    signedWalkEnd (gcdStep 91539 96539) sectionLower (fun t ↦ decide (t = middleCursor18)) 256
        middleCursor17 =
      true := by
  apply signed_walk_checkpoint
  decide +kernel

/-- Check the floors and endpoint of this block. -/
private theorem middle_block18 :
    signedWalkEnd (gcdStep 91539 96539) sectionLower (fun t ↦ decide (t = middleCursor19)) 256
        middleCursor18 =
      true := by
  apply signed_walk_checkpoint
  decide +kernel

/-- Check the floors and endpoint of this block. -/
private theorem middle_block19 :
    signedWalkEnd (gcdStep 91539 96539) sectionLower (fun t ↦ decide (t = middleCursor20)) 136
        middleCursor19 =
      true := by
  apply signed_walk_checkpoint
  decide +kernel

section

attribute [local irreducible] signedWalk

/-- Combine the checked blocks from this cursor to the segment endpoint. -/
private theorem middle_from19 :
    signedWalk (gcdStep 91539 96539) sectionLower 136 middleCursor19 = true := by
  have hz : signedWalk (gcdStep 91539 96539) sectionLower 0 middleCursor20 = true := by
    rw [signedWalk]
  exact signed_walk_join_end (gcdStep 91539 96539) sectionLower middle_block19 hz

/-- Combine the checked blocks from this cursor to the segment endpoint. -/
private theorem middle_from18 :
    signedWalk (gcdStep 91539 96539) sectionLower 392 middleCursor18 = true := by
  exact signed_walk_join_end (gcdStep 91539 96539) sectionLower middle_block18 middle_from19

/-- Combine the checked blocks from this cursor to the segment endpoint. -/
private theorem middle_from17 :
    signedWalk (gcdStep 91539 96539) sectionLower 648 middleCursor17 = true := by
  exact signed_walk_join_end (gcdStep 91539 96539) sectionLower middle_block17 middle_from18

/-- Combine the checked blocks from this cursor to the segment endpoint. -/
private theorem middle_from16 :
    signedWalk (gcdStep 91539 96539) sectionLower 904 middleCursor16 = true := by
  exact signed_walk_join_end (gcdStep 91539 96539) sectionLower middle_block16 middle_from17

/-- Combine the checked blocks from this cursor to the segment endpoint. -/
private theorem middle_from15 :
    signedWalk (gcdStep 91539 96539) sectionLower 1160 middleCursor15 = true := by
  exact signed_walk_join_end (gcdStep 91539 96539) sectionLower middle_block15 middle_from16

/-- Combine the checked blocks from this cursor to the segment endpoint. -/
private theorem middle_from14 :
    signedWalk (gcdStep 91539 96539) sectionLower 1416 middleCursor14 = true := by
  exact signed_walk_join_end (gcdStep 91539 96539) sectionLower middle_block14 middle_from15

/-- Combine the checked blocks from this cursor to the segment endpoint. -/
private theorem middle_from13 :
    signedWalk (gcdStep 91539 96539) sectionLower 1672 middleCursor13 = true := by
  exact signed_walk_join_end (gcdStep 91539 96539) sectionLower middle_block13 middle_from14

/-- Combine the checked blocks from this cursor to the segment endpoint. -/
private theorem middle_from12 :
    signedWalk (gcdStep 91539 96539) sectionLower 1928 middleCursor12 = true := by
  exact signed_walk_join_end (gcdStep 91539 96539) sectionLower middle_block12 middle_from13

/-- Combine the checked blocks from this cursor to the segment endpoint. -/
private theorem middle_from11 :
    signedWalk (gcdStep 91539 96539) sectionLower 2184 middleCursor11 = true := by
  exact signed_walk_join_end (gcdStep 91539 96539) sectionLower middle_block11 middle_from12

/-- Combine the checked blocks from this cursor to the segment endpoint. -/
private theorem middle_from10 :
    signedWalk (gcdStep 91539 96539) sectionLower 2440 middleCursor10 = true := by
  exact signed_walk_join_end (gcdStep 91539 96539) sectionLower middle_block10 middle_from11

/-- Combine the checked blocks from this cursor to the segment endpoint. -/
private theorem middle_from9 :
    signedWalk (gcdStep 91539 96539) sectionLower 2696 middleCursor9 = true := by
  exact signed_walk_join_end (gcdStep 91539 96539) sectionLower middle_block9 middle_from10

/-- Combine the checked blocks from this cursor to the segment endpoint. -/
private theorem middle_from8 :
    signedWalk (gcdStep 91539 96539) sectionLower 2952 middleCursor8 = true := by
  exact signed_walk_join_end (gcdStep 91539 96539) sectionLower middle_block8 middle_from9

/-- Combine the checked blocks from this cursor to the segment endpoint. -/
private theorem middle_from7 :
    signedWalk (gcdStep 91539 96539) sectionLower 3208 middleCursor7 = true := by
  exact signed_walk_join_end (gcdStep 91539 96539) sectionLower middle_block7 middle_from8

/-- Combine the checked blocks from this cursor to the segment endpoint. -/
private theorem middle_from6 :
    signedWalk (gcdStep 91539 96539) sectionLower 3464 middleCursor6 = true := by
  exact signed_walk_join_end (gcdStep 91539 96539) sectionLower middle_block6 middle_from7

/-- Combine the checked blocks from this cursor to the segment endpoint. -/
private theorem middle_from5 :
    signedWalk (gcdStep 91539 96539) sectionLower 3720 middleCursor5 = true := by
  exact signed_walk_join_end (gcdStep 91539 96539) sectionLower middle_block5 middle_from6

/-- Combine the checked blocks from this cursor to the segment endpoint. -/
private theorem middle_from4 :
    signedWalk (gcdStep 91539 96539) sectionLower 3976 middleCursor4 = true := by
  exact signed_walk_join_end (gcdStep 91539 96539) sectionLower middle_block4 middle_from5

/-- Combine the checked blocks from this cursor to the segment endpoint. -/
private theorem middle_from3 :
    signedWalk (gcdStep 91539 96539) sectionLower 4232 middleCursor3 = true := by
  exact signed_walk_join_end (gcdStep 91539 96539) sectionLower middle_block3 middle_from4

/-- Combine the checked blocks from this cursor to the segment endpoint. -/
private theorem middle_from2 :
    signedWalk (gcdStep 91539 96539) sectionLower 4488 middleCursor2 = true := by
  exact signed_walk_join_end (gcdStep 91539 96539) sectionLower middle_block2 middle_from3

/-- Combine the checked blocks from this cursor to the segment endpoint. -/
private theorem middle_from1 :
    signedWalk (gcdStep 91539 96539) sectionLower 4744 middleCursor1 = true := by
  exact signed_walk_join_end (gcdStep 91539 96539) sectionLower middle_block1 middle_from2

/-- Combine the checked blocks from this cursor to the segment endpoint. -/
private theorem middle_check :
    signedWalk (gcdStep 91539 96539) sectionLower 5000 middle = true := by
  exact signed_walk_join_end (gcdStep 91539 96539) sectionLower middle_block0 middle_from1

end

/-- The checked cursor after block 1 of the start walk. -/
private def startCursor1 : Edge :=
  ⟨96795, 96895618042069675, 96896481674294756, 360428500299017, 360433009057783⟩

/-- The checked cursor after block 2 of the start walk. -/
private def startCursor2 : Edge :=
  ⟨97051, 97159696037087201, 97160560225779230, 360428500299017, 360433009057783⟩

/-- The checked cursor after block 3 of the start walk. -/
private def startCursor3 : Edge :=
  ⟨97307, 97377898964622323, 97378764041863017, 360428500299017, 360433009057783⟩

/-- The checked cursor after block 4 of the start walk. -/
private def startCursor4 : Edge :=
  ⟨97563, 97630614946310994, 97631481720958423, 360428500299017, 360433009057783⟩

/-- The checked cursor after block 5 of the start walk. -/
private def startCursor5 : Edge :=
  ⟨97819, 97837424403471931, 97838293144540111, 360428500299017, 360433009057783⟩

/-- The checked cursor after block 6 of the start walk. -/
private def startCursor6 : Edge :=
  ⟨97971, 98027035867643547, 98027906915635741, 366174703478599, 366179217373799⟩

/-- Check the floors and endpoint of this block. -/
private theorem start_block0 :
    signedWalkEnd (gcdStep 96539 97971) sectionLower (fun t ↦ decide (t = startCursor1)) 256 start =
      true := by
  apply signed_walk_checkpoint
  decide +kernel

/-- Check the floors and endpoint of this block. -/
private theorem start_block1 :
    signedWalkEnd (gcdStep 96539 97971) sectionLower (fun t ↦ decide (t = startCursor2)) 256
        startCursor1 =
      true := by
  apply signed_walk_checkpoint
  decide +kernel

/-- Check the floors and endpoint of this block. -/
private theorem start_block2 :
    signedWalkEnd (gcdStep 96539 97971) sectionLower (fun t ↦ decide (t = startCursor3)) 256
        startCursor2 =
      true := by
  apply signed_walk_checkpoint
  decide +kernel

/-- Check the floors and endpoint of this block. -/
private theorem start_block3 :
    signedWalkEnd (gcdStep 96539 97971) sectionLower (fun t ↦ decide (t = startCursor4)) 256
        startCursor3 =
      true := by
  apply signed_walk_checkpoint
  decide +kernel

/-- Check the floors and endpoint of this block. -/
private theorem start_block4 :
    signedWalkEnd (gcdStep 96539 97971) sectionLower (fun t ↦ decide (t = startCursor5)) 256
        startCursor4 =
      true := by
  apply signed_walk_checkpoint
  decide +kernel

/-- Check the floors and endpoint of this block. -/
private theorem start_block5 :
    signedWalkEnd (gcdStep 96539 97971) sectionLower (fun t ↦ decide (t = startCursor6)) 152
        startCursor5 =
      true := by
  apply signed_walk_checkpoint
  decide +kernel

section

attribute [local irreducible] signedWalk

/-- Combine the checked blocks from this cursor to the segment endpoint. -/
private theorem start_from5 :
    signedWalk (gcdStep 96539 97971) sectionLower 152 startCursor5 = true := by
  have hz : signedWalk (gcdStep 96539 97971) sectionLower 0 startCursor6 = true := by
    rw [signedWalk]
  exact signed_walk_join_end (gcdStep 96539 97971) sectionLower start_block5 hz

/-- Combine the checked blocks from this cursor to the segment endpoint. -/
private theorem start_from4 :
    signedWalk (gcdStep 96539 97971) sectionLower 408 startCursor4 = true := by
  exact signed_walk_join_end (gcdStep 96539 97971) sectionLower start_block4 start_from5

/-- Combine the checked blocks from this cursor to the segment endpoint. -/
private theorem start_from3 :
    signedWalk (gcdStep 96539 97971) sectionLower 664 startCursor3 = true := by
  exact signed_walk_join_end (gcdStep 96539 97971) sectionLower start_block3 start_from4

/-- Combine the checked blocks from this cursor to the segment endpoint. -/
private theorem start_from2 :
    signedWalk (gcdStep 96539 97971) sectionLower 920 startCursor2 = true := by
  exact signed_walk_join_end (gcdStep 96539 97971) sectionLower start_block2 start_from3

/-- Combine the checked blocks from this cursor to the segment endpoint. -/
private theorem start_from1 :
    signedWalk (gcdStep 96539 97971) sectionLower 1176 startCursor1 = true := by
  exact signed_walk_join_end (gcdStep 96539 97971) sectionLower start_block1 start_from2

/-- Combine the checked blocks from this cursor to the segment endpoint. -/
private theorem last_check : signedWalk (gcdStep 96539 97971) sectionLower 1432 start = true := by
  exact signed_walk_join_end (gcdStep 96539 97971) sectionLower start_block0 start_from1

end

private theorem floor_bound {a b k : ℕ} {s : Edge} (hv : Valid s) (ha : a ≤ s.n) (hb : s.n + k ≤ b)
    (hcap : b ≤ 1000001) (hc : signedWalk (gcdStep a b) sectionLower k s = true) {x : ℝ}
    (hx : 0 ≤ x) (hl : s.n ≤ ⌊x⌋₊ + 1) (hu : ⌊x⌋₊ + 1 < s.n + k) :
    (sectionLower (⌊x⌋₊ + 1) : ℝ) / scale ≤ Chebyshev.psi x - x := by
  exact
    signed_walk_sound sectionLower k s hv ha hb hcap hc _ hl hu x
      (by simpa only [Nat.add_sub_cancel] using Nat.floor_le hx)
      (by simpa only [Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one x).le)

/-- The three checkpoint segments give the signed lower envelope at every
real argument between the first and last square cutoffs of section 107. -/
private theorem section_bound {x : ℝ} (hl : 90000 ≤ x) (hu : x ≤ 97969) :
    (sectionLower (⌊x⌋₊ + 1) : ℝ) / scale ≤ Chebyshev.psi x - x := by
  let n := ⌊x⌋₊ + 1
  have hx : 0 ≤ x := (by norm_num only : (0 : ℝ) ≤ 90000).trans hl
  have hL : 90001 ≤ n := Nat.succ_le_succ (Nat.le_floor hl)
  have hU : n ≤ 97970 := Nat.succ_le_succ (Nat.floor_le_of_le hu)
  by_cases h₁ : n < 91539
  · exact
      floor_bound first_valid (by decide) (by decide) (by decide) first_check hx
        ((by decide : first.n ≤ 90001).trans hL) h₁
  by_cases h₂ : n < 96539
  · exact
      floor_bound middle_valid (by decide) (by decide) (by decide) middle_check hx (le_of_not_gt h₁)
        h₂
  exact
    floor_bound start_valid (by decide) (by decide) (by decide) last_check hx (le_of_not_gt h₂)
      (Nat.lt_succ_of_le hU)

/-- For arguments in the first squared-radius interval of section 107,
the signed error is at least minus 89. -/
theorem psi_section107_first {x : ℝ} (hl : 90000 ≤ x) (hu : x ≤ 92416) :
    -89 ≤ Chebyshev.psi x - x := by
  have h := section_bound hl (hu.trans (by norm_num only))
  have hn : 90001 ≤ ⌊x⌋₊ + 1 := Nat.succ_le_succ (Nat.le_floor hl)
  have hm : ⌊x⌋₊ + 1 ≤ 92417 := Nat.succ_le_succ (Nat.floor_le_of_le hu)
  have ha : ¬97346 ≤ ⌊x⌋₊ + 1 := (hm.trans_lt (by decide)).not_ge
  have hb : ¬94865 ≤ ⌊x⌋₊ + 1 := (hm.trans_lt (by decide)).not_ge
  by_cases hc : 92417 ≤ ⌊x⌋₊ + 1
  · norm_num only [sectionLower, ite_eq_right ha, ite_eq_right hb, ite_eq_left hc, scale,
      Int.cast_neg, Int.cast_ofNat] at h
    linarith only [h]
  · norm_num only [sectionLower, ite_eq_right ha, ite_eq_right hb, ite_eq_right hc, ite_eq_left hn,
      scale, Int.cast_neg, Int.cast_ofNat] at h
    exact h

/-- For arguments in the second squared-radius interval of section 107,
the signed error is at least minus 36. -/
theorem psi_section107_second {x : ℝ} (hl : 92416 ≤ x) (hu : x ≤ 94864) :
    -36 ≤ Chebyshev.psi x - x := by
  have h :=
    section_bound ((by norm_num only : (90000 : ℝ) ≤ 92416).trans hl) (hu.trans (by norm_num only))
  have hn : 92417 ≤ ⌊x⌋₊ + 1 := Nat.succ_le_succ (Nat.le_floor hl)
  have hm : ⌊x⌋₊ + 1 ≤ 94865 := Nat.succ_le_succ (Nat.floor_le_of_le hu)
  have ha : ¬97346 ≤ ⌊x⌋₊ + 1 := (hm.trans_lt (by decide)).not_ge
  by_cases hb : 94865 ≤ ⌊x⌋₊ + 1
  · norm_num only [sectionLower, ite_eq_right ha, ite_eq_left hb, scale, Int.cast_ofNat] at h
    linarith only [h]
  · norm_num only [sectionLower, ite_eq_right ha, ite_eq_right hb, ite_eq_left hn, scale,
      Int.cast_neg, Int.cast_ofNat] at h
    exact h

/-- For arguments in the third squared-radius interval of section 107,
the signed error is at least 25. -/
theorem psi_section107_third {x : ℝ} (hl : 94864 ≤ x) (hu : x ≤ 97344) :
    25 ≤ Chebyshev.psi x - x := by
  have h :=
    section_bound ((by norm_num only : (90000 : ℝ) ≤ 94864).trans hl) (hu.trans (by norm_num only))
  have hn : 94865 ≤ ⌊x⌋₊ + 1 := Nat.succ_le_succ (Nat.le_floor hl)
  have hm : ⌊x⌋₊ + 1 ≤ 97345 := Nat.succ_le_succ (Nat.floor_le_of_le hu)
  have ha : ¬97346 ≤ ⌊x⌋₊ + 1 := (hm.trans_lt (by decide)).not_ge
  norm_num only [sectionLower, ite_eq_right ha, ite_eq_left hn, scale, Int.cast_ofNat] at h
  exact h

/-- From the certified prefix at 96539, the signed walk gives
\(\psi(x)-x\ge79/10\) throughout the last squared-radius interval of section 107. -/
theorem psi_section107_last {x : ℝ} (hl : 97344 ≤ x) (hu : x ≤ 97969) :
    79 / 10 ≤ Chebyshev.psi x - x := by
  have hn : 97345 ≤ ⌊x⌋₊ + 1 := Nat.succ_le_succ (Nat.le_floor hl)
  have h := section_bound ((by norm_num only : (90000 : ℝ) ≤ 97344).trans hl) hu
  by_cases h₁ : 97346 ≤ ⌊x⌋₊ + 1
  · norm_num only [sectionLower, ite_eq_left h₁, scale, Int.cast_ofNat] at h
    exact h
  · have h₂ := (by decide : 94865 ≤ 97345).trans hn
    norm_num only [sectionLower, ite_eq_right h₁, ite_eq_left h₂, scale, Int.cast_ofNat] at h
    linarith only [h]

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
