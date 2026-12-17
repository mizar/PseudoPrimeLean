/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBoundary
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.WeightedTheta

/-! # Corrected psi boundaries 353 through 368 -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Starting with a lower tick at 2547524, the weighted sieve and higher powers
give a lower tick at 2656726 and the corrected bounds at cutoffs 353 through 368.
Each signed root comparison covers the entire interval up to the next integer. -/
theorem fixedShort_ticks_23 (h : PsiTick 2547524 2546936612088884084) :
    PsiTick 2656726 2656828492958450698 ∧
      CorrectedBoundary 2552411 357 ∧
      CorrectedBoundary 2557519 331 ∧
      CorrectedBoundary 2562894 278 ∧
      CorrectedBoundary 2568584 241 ∧
      CorrectedBoundary 2574564 248 ∧
      CorrectedBoundary 2580761 81 ∧
      CorrectedBoundary 2587461 (-9) ∧
      CorrectedBoundary 2594539 72 ∧
      CorrectedBoundary 2601708 57 ∧
      CorrectedBoundary 2609113 183 ∧
      CorrectedBoundary 2616510 78 ∧
      CorrectedBoundary 2624263 134 ∧
      CorrectedBoundary 2632095 82 ∧
      CorrectedBoundary 2640167 154 ∧
      CorrectedBoundary 2648258 (-4) ∧ CorrectedBoundary 2656726 (-62) := by
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 2547524)
  have d := d.addTrial 1597 2 (by decide +kernel)
  have h :=
    h.step 2551620 2551030126320361049 4086138351408732 7375880068233 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 2552411 2551841507495403271 811381175042222 0 (.zero (by decide)) (by decide +kernel)
  have h353 : CorrectedBoundary 2552411 357 :=
    h.boundary 1597626677293540 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2556508 2556105218321827189 4263710826423918 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2557519 2556990479854052220 885261532225031 0 (.zero (by decide)) (by decide +kernel)
  have h354 : CorrectedBoundary 2557519 331 :=
    h.boundary 1599224499562209 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2561616 2561121976283134948 4131496429082728 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2562894 2562450050010604488 1328073727469540 0 (.zero (by decide)) (by decide +kernel)
  have h355 : CorrectedBoundary 2562894 278 :=
    h.boundary 1600904119552448 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 2562894)
  have d := d.addTrial 1601 2 (by decide +kernel)
  have h :=
    h.step 2566990 2566456690853354781 3999262459037388 7378383712905 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 2568584 2568198200978959646 1741510125604865 0 (.zero (by decide)) (by decide +kernel)
  have h356 : CorrectedBoundary 2568584 241 :=
    h.boundary 1602680255072732 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 2568584)
  have d := d.addTrial 137 3 (by decide +kernel)
  have h :=
    h.step 2572680 2572321073720126979 4117952760373300 4919980794033 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 2574564 2574166178195735444 1845104475608465 0 (.zero (by decide)) (by decide +kernel)
  have h357 : CorrectedBoundary 2574564 248 :=
    h.boundary 1604544795261260 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2578660 2578535726332801595 4369548137066151 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2580761 2580632101760983684 2096375428182089 0 (.zero (by decide)) (by decide +kernel)
  have h358 : CorrectedBoundary 2580761 81 :=
    h.boundary 1606474711908033 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 2580761)
  have d := d.addTrial 1607 2 (by decide +kernel)
  have h :=
    h.step 2584858 2584862089244637083 4222605359315494 7382124337905 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 2587461 2587475614153059502 2613524908422419 0 (.zero (by decide)) (by decide +kernel)
  have h359 : CorrectedBoundary 2587461 (-9) :=
    h.boundary 1608558982443604 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 2587461)
  have d := d.addTrial 1609 2 (by decide +kernel)
  have h :=
    h.step 2591558 2591499610346066775 4016612824919368 7383368087905 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 2594539 2594423740891174600 2924130545107825 0 (.zero (by decide)) (by decide +kernel)
  have h360 : CorrectedBoundary 2594539 72 :=
    h.boundary 1610757275321145 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2598636 2598633098855358522 4209357964183922 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2601708 2601616854283747281 2983755428388759 0 (.zero (by decide)) (by decide +kernel)
  have h361 : CorrectedBoundary 2601708 57 :=
    h.boundary 1612981091023698 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 2601708)
  have d := d.addTrial 1613 2 (by decide +kernel)
  have h :=
    h.step 2605804 2605657121179599929 4032881044952243 7385850900405 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 2609113 2608818734743127537 3161613563527608 0 (.zero (by decide)) (by decide +kernel)
  have h362 : CorrectedBoundary 2609113 183 :=
    h.boundary 1615274899204466 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2613210 2612955820258477096 4137085515349559 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2616510 2616384018381830362 3428198123353266 0 (.zero (by decide)) (by decide +kernel)
  have h363 : CorrectedBoundary 2616510 78 :=
    h.boundary 1617562981772270 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2620606 2620447999123459505 4063980741629143 0 (.zero (by decide)) (by decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 2620606)
  have d := d.addTrial 1619 2 (by decide +kernel)
  have h :=
    h.step 2624263 2624046839693953315 3591451007093405 7389563400405 (d.extend (by decide))
      (by decide +kernel)
  have h364 : CorrectedBoundary 2624263 134 :=
    h.boundary 1619957715497537 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 2624263)
  have d := d.addTrial 1621 2 (by decide +kernel)
  have h :=
    h.step 2628360 2628000776960138852 3946546468410132 7390797775405 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 2632095 2631962513075001389 3961736114862537 0 (.zero (by decide)) (by decide +kernel)
  have h365 : CorrectedBoundary 2632095 82 :=
    h.boundary 1622373261613985 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2636192 2636057688603077303 4095175528075914 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2640167 2639916730467258548 3859041864181245 0 (.zero (by decide)) (by decide +kernel)
  have h366 : CorrectedBoundary 2640167 154 :=
    h.boundary 1624859070811988 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2644264 2644175425429751640 4258694962493092 0 (.zero (by decide)) (by decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 2644264)
  have d := d.addTrial 1627 2 (by decide +kernel)
  have h :=
    h.step 2648258 2648264492043346070 4081672122069025 7394491525405 (d.extend (by decide))
      (by decide +kernel)
  have h367 : CorrectedBoundary 2648258 (-4) :=
    h.boundary 1627347227852741 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2652354 2652376163122226348 4111671078880278 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2656450 2656591812174846107 4215649052619759 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2656726 2656828492958450698 236680783604591 0 (.zero (by decide)) (by decide +kernel)
  have h368 : CorrectedBoundary 2656726 (-62) :=
    h.boundary 1629946931651458 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  exact
    ⟨h, h353, h354, h355, h356, h357, h358, h359, h360, h361, h362, h363, h364, h365, h366, h367,
      h368⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
