/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBoundary
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.WeightedTheta

/-! # Corrected psi boundaries 369 through 384 -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Starting with a lower tick at 2656726, the weighted sieve and higher powers
give a lower tick at 2789333 and the corrected bounds at cutoffs 369 through 384.
Each signed root comparison covers the entire interval up to the next integer. -/
theorem fixedShort_ticks_24 (h : PsiTick 2656726 2656828492958450698) :
    PsiTick 2789333 2789039134045520585 ∧
      CorrectedBoundary 2665388 (-203) ∧
      CorrectedBoundary 2674359 126 ∧
      CorrectedBoundary 2682843 105 ∧
      CorrectedBoundary 2691388 (-5) ∧
      CorrectedBoundary 2700117 (-81) ∧
      CorrectedBoundary 2708950 (-159) ∧
      CorrectedBoundary 2717864 (-179) ∧
      CorrectedBoundary 2726738 (-36) ∧
      CorrectedBoundary 2735281 31 ∧
      CorrectedBoundary 2743597 13 ∧
      CorrectedBoundary 2751805 157 ∧
      CorrectedBoundary 2759622 176 ∧
      CorrectedBoundary 2767238 69 ∧
      CorrectedBoundary 2774844 75 ∧
      CorrectedBoundary 2782238 127 ∧ CorrectedBoundary 2789333 176 := by
  have h :=
    h.step 2660822 2661044596128539075 4216103170088377 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2664918 2665083613517203665 4039017388664590 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2665388 2665719831187999813 636217670796148 0 (.zero (by decide)) (by decide +kernel)
  have h369 : CorrectedBoundary 2665388 (-203) :=
    h.boundary 1632601911060992 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2669484 2669611348474644461 3891517286644648 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2673580 2673355289828719108 3743941354074647 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2674359 2674154439388414744 799149559695636 0 (.zero (by decide)) (by decide +kernel)
  have h370 : CorrectedBoundary 2674359 126 :=
    h.boundary 1635346752221069 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2678456 2678283628720647058 4129189332232314 0 (.zero (by decide)) (by decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 2678456)
  have d := d.addTrial 1637 2 (by decide +kernel)
  have h :=
    h.step 2682552 2682450254062488909 4159224721274054 7400620567797 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 2682843 2682672288968231797 222034905742888 0 (.zero (by decide)) (by decide +kernel)
  have h371 : CorrectedBoundary 2682843 105 :=
    h.boundary 1637938643539494 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 2682843)
  have d := d.addTrial 139 3 (by decide +kernel)
  have h :=
    h.step 2686940 2686792494615079839 4115271176434632 4934470413410 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 2691036 2691026626995992274 4234132380912435 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2691388 2691396764019372081 370137023379807 0 (.zero (by decide)) (by decide +kernel)
  have h372 : CorrectedBoundary 2691388 (-5) :=
    h.boundary 1640545336161120 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2695484 2695542535693326747 4145771673954666 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2699580 2699703539354759250 4161003661432503 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2700117 2700251461219109593 547921864350343 0 (.zero (by decide)) (by decide +kernel)
  have h373 : CorrectedBoundary 2700117 (-81) :=
    h.boundary 1643203578379746 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2704214 2704205610096337561 3954148877227968 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2708310 2708456383379185275 4250773282847714 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2708950 2709211792759317119 755409380131844 0 (.zero (by decide)) (by decide +kernel)
  have h374 : CorrectedBoundary 2708950 (-159) :=
    h.boundary 1645889121417358 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2713046 2713255697620240987 4043904860923868 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2717142 2717374082445705537 4118384825464550 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2717864 2718159288477094639 785206031389102 0 (.zero (by decide)) (by decide +kernel)
  have h375 : CorrectedBoundary 2717864 (-179) :=
    h.boundary 1648594856233636 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2721960 2722248521085864356 4089232608769717 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2726056 2726175183267396596 3926662181532240 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2726738 2726797559067043000 622375799646404 0 (.zero (by decide)) (by decide +kernel)
  have h376 : CorrectedBoundary 2726738 (-36) :=
    h.boundary 1651284045826157 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2730834 2730828425905864864 4030866838821864 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2734930 2734844870341964842 4016444436099978 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2735281 2735230234107598415 385363765633573 0 (.zero (by decide)) (by decide +kernel)
  have h377 : CorrectedBoundary 2735281 31 :=
    h.boundary 1653868495376824 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2739378 2739084086117796554 3853852010198139 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2743474 2743397860647609281 4313774529812727 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2743597 2743575757675352187 177897027742906 0 (.zero (by decide)) (by decide +kernel)
  have h378 : CorrectedBoundary 2743597 13 :=
    h.boundary 1656380692956785 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 2743597)
  have d := d.addTrial 1657 2 (by decide +kernel)
  have h :=
    h.step 2747694 2747660195365522243 4077024927337265 7412762832791 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 2751790 2751530047182108340 3869851816586097 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2751805 2751544874940043375 14827757935035 0 (.zero (by decide)) (by decide +kernel)
  have h379 : CorrectedBoundary 2751805 157 :=
    h.boundary 1658856533881094 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2755902 2755533736060176608 3988861120133233 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2759622 2759330196606530671 3796460546354063 0 (.zero (by decide)) (by decide +kernel)
  have h380 : CorrectedBoundary 2759622 176 :=
    h.boundary 1661211004056980 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2763718 2763616455429018031 4286258822487360 0 (.zero (by decide)) (by decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 2763718)
  have d := d.addTrial 1663 2 (by decide +kernel)
  have h :=
    h.step 2767238 2767124397363845753 3500525558601044 7416376226678 (d.extend (by decide))
      (by decide +kernel)
  have h381 : CorrectedBoundary 2767238 69 :=
    h.boundary 1663501728282841 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2771334 2771174104662828060 4049707298982307 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2774844 2774719781526326633 3545676863498573 0 (.zero (by decide)) (by decide +kernel)
  have h382 : CorrectedBoundary 2774844 75 :=
    h.boundary 1665786300820126 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 2774844)
  have d := d.addTrial 1667 2 (by decide +kernel)
  have h :=
    h.step 2778940 2778747984632988088 4020784325780666 7418780880789 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 2782238 2782027224363431701 3279239730443613 0 (.zero (by decide)) (by decide +kernel)
  have h383 : CorrectedBoundary 2782238 127 :=
    h.boundary 1668004196637406 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 2782238)
  have d := d.addTrial 1669 2 (by decide +kernel)
  have h :=
    h.step 2786334 2786115507746770108 4080863403423779 7419979914628 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 2789333 2789039134045520585 2923626298750477 0 (.zero (by decide)) (by decide +kernel)
  have h384 : CorrectedBoundary 2789333 176 :=
    h.boundary 1670129635687002 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  exact
    ⟨h, h369, h370, h371, h372, h373, h374, h375, h376, h377, h378, h379, h380, h381, h382, h383,
      h384⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
