/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBoundary
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.WeightedTheta

/-! # Corrected psi boundaries 1 through 16 -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Starting with a lower tick at 1000000, the weighted sieve and higher powers
give a lower tick at 1037987 and the corrected bounds at cutoffs 1 through 16.
Each signed root comparison covers the entire interval up to the next integer. -/
theorem fixedShort_ticks_01 (h : PsiTick 1000000 999586518104918955) :
    PsiTick 1037987 1037939193586537744 ∧
      CorrectedBoundary 1002053 340 ∧
      CorrectedBoundary 1004551 240 ∧
      CorrectedBoundary 1007116 206 ∧
      CorrectedBoundary 1009677 (-38) ∧
      CorrectedBoundary 1012436 52 ∧
      CorrectedBoundary 1015053 69 ∧
      CorrectedBoundary 1017596 39 ∧
      CorrectedBoundary 1020108 (-1) ∧
      CorrectedBoundary 1022594 (-74) ∧
      CorrectedBoundary 1025082 5 ∧
      CorrectedBoundary 1027417 (-74) ∧
      CorrectedBoundary 1029754 (-76) ∧
      CorrectedBoundary 1032012 70 ∧
      CorrectedBoundary 1034045 27 ∧
      CorrectedBoundary 1036043 30 ∧ CorrectedBoundary 1037987 48 := by
  have h :=
    h.step 1002053 1001714258888642637 2127740783723682 0 (.zero (by decide)) (by decide +kernel)
  have h1 : CorrectedBoundary 1002053 340 :=
    h.boundary 1001025973688994 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1004551 1004312180506214118 2597921617571481 0 (.zero (by decide)) (by decide +kernel)
  have h2 : CorrectedBoundary 1004551 240 :=
    h.boundary 1002272916924327 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1007116 1006910592038614701 2598411532400583 0 (.zero (by decide)) (by decide +kernel)
  have h3 : CorrectedBoundary 1007116 206 :=
    h.boundary 1003551692739342 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1009677 1009716840087634335 2806248049019634 0 (.zero (by decide)) (by decide +kernel)
  have h4 : CorrectedBoundary 1009677 (-38) :=
    h.boundary 1004827348353935 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1012436 1012385368292503323 2668528204868988 0 (.zero (by decide)) (by decide +kernel)
  have h5 : CorrectedBoundary 1012436 52 :=
    h.boundary 1006198787516661 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1015053 1014985242727888497 2599874435385174 0 (.zero (by decide)) (by decide +kernel)
  have h6 : CorrectedBoundary 1015053 69 :=
    h.boundary 1007498387095483 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1017596 1017557933453669583 2572690725781086 0 (.zero (by decide)) (by decide +kernel)
  have h7 : CorrectedBoundary 1017596 39 :=
    h.boundary 1008759634402566 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 1017596)
  have d := d.addTrial 1009 2 (by decide +kernel)
  have h :=
    h.step 1020108 1020110348919970772 2545498751281170 6916715020019 (d.extend (by decide))
      (by decide +kernel)
  have h8 : CorrectedBoundary 1020108 (-1) :=
    h.boundary 1010004455435718 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1022594 1022670122851457879 2559773931487107 0 (.zero (by decide)) (by decide +kernel)
  have h9 : CorrectedBoundary 1022594 (-74) :=
    h.boundary 1011234394193552 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1025082 1025078118225621404 2407995374163525 0 (.zero (by decide)) (by decide +kernel)
  have h10 : CorrectedBoundary 1025082 5 :=
    h.boundary 1012463332669386 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 1025082)
  have d := d.addTrial 1013 2 (by decide +kernel)
  have h :=
    h.step 1027417 1027493435663555438 2408396766470327 6920671463707 (d.extend (by decide))
      (by decide +kernel)
  have h11 : CorrectedBoundary 1027417 (-74) :=
    h.boundary 1013616298211508 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1029754 1029833018994315069 2339583330759631 0 (.zero (by decide)) (by decide +kernel)
  have h12 : CorrectedBoundary 1029754 (-76) :=
    h.boundary 1014768446494076 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 1029754)
  have d := d.addTrial 101 3 (by decide +kernel)
  have h :=
    h.step 1032012 1031942206119813160 2104572005312109 4615120185982 (d.extend (by decide))
      (by decide +kernel)
  have h13 : CorrectedBoundary 1032012 70 :=
    h.boundary 1015879914163086 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1034045 1034019405217398348 2077199097585188 0 (.zero (by decide)) (by decide +kernel)
  have h14 : CorrectedBoundary 1034045 27 :=
    h.boundary 1016880032255526 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1036043 1036013791811290648 1994386593892300 0 (.zero (by decide)) (by decide +kernel)
  have h15 : CorrectedBoundary 1036043 30 :=
    h.boundary 1017861974925873 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1037987 1037939193586537744 1925401775247096 0 (.zero (by decide)) (by decide +kernel)
  have h16 : CorrectedBoundary 1037987 48 :=
    h.boundary 1018816470224151 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  exact ⟨h, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
