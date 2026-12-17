/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBoundary
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.WeightedTheta

/-! # Corrected psi boundaries 337 through 352 -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Starting with a lower tick at 2442434, the weighted sieve and higher powers
give a lower tick at 2547524 and the corrected bounds at cutoffs 337 through 352.
Each signed root comparison covers the entire interval up to the next integer. -/
theorem fixedShort_ticks_22 (h : PsiTick 2442434 2441911387976275610) :
    PsiTick 2547524 2546936612088884084 ∧
      CorrectedBoundary 2449713 286 ∧
      CorrectedBoundary 2457032 210 ∧
      CorrectedBoundary 2464414 159 ∧
      CorrectedBoundary 2471800 199 ∧
      CorrectedBoundary 2479029 319 ∧
      CorrectedBoundary 2485961 354 ∧
      CorrectedBoundary 2492715 331 ∧
      CorrectedBoundary 2499367 331 ∧
      CorrectedBoundary 2505868 212 ∧
      CorrectedBoundary 2512390 269 ∧
      CorrectedBoundary 2518646 347 ∧
      CorrectedBoundary 2524597 196 ∧
      CorrectedBoundary 2530591 62 ∧
      CorrectedBoundary 2536588 170 ∧
      CorrectedBoundary 2542204 224 ∧ CorrectedBoundary 2547524 368 := by
  have h :=
    h.step 2446530 2446132969377660561 4221581401384951 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2449713 2449266378758929192 3133409381268631 0 (.zero (by decide)) (by decide +kernel)
  have h337 : CorrectedBoundary 2449713 286 :=
    h.boundary 1565155902777739 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2453810 2453577090507333733 4310711748404541 0 (.zero (by decide)) (by decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 2453810)
  have d := d.addTrial 1567 2 (by decide +kernel)
  have h :=
    h.step 2457032 2456703775200375608 3119327777498959 7356915542916 (d.extend (by decide))
      (by decide +kernel)
  have h338 : CorrectedBoundary 2457032 210 :=
    h.boundary 1567492264733705 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2461128 2460985931496228074 4282156295852466 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2464414 2464164762415883819 3178830919655745 0 (.zero (by decide)) (by decide +kernel)
  have h339 : CorrectedBoundary 2464414 159 :=
    h.boundary 1569845215299903 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 2464414)
  have d := d.addTrial 1571 2 (by decide +kernel)
  have h :=
    h.step 2468510 2468278519426470459 4106397542950726 7359467635914 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 2471800 2471487437866228831 3208918439758372 0 (.zero (by decide)) (by decide +kernel)
  have h340 : CorrectedBoundary 2471800 199 :=
    h.boundary 1572195916544754 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2475896 2475432738532548690 3945300666319859 0 (.zero (by decide)) (by decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 2475896)
  have d := d.addTrial 19 5 (by decide +kernel)
  have h :=
    h.step 2479029 2478527455365450392 3091772393922540 2944438979162 (d.extend (by decide))
      (by decide +kernel)
  have h341 : CorrectedBoundary 2479029 319 :=
    h.boundary 1574493251811515 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2483126 2482650230697682794 4122775332232402 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2485961 2485403920301390219 2753689603707425 0 (.zero (by decide)) (by decide +kernel)
  have h342 : CorrectedBoundary 2485961 354 :=
    h.boundary 1576693058271013 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2490058 2489660008410713275 4256088109323056 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2492715 2492193279329494702 2533270918781427 0 (.zero (by decide)) (by decide +kernel)
  have h343 : CorrectedBoundary 2492715 331 :=
    h.boundary 1578833430099578 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 2492715)
  have d := d.addTrial 1579 2 (by decide +kernel)
  have h :=
    h.step 2496812 2496310232298839623 4109588422445159 7364546899762 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 2499367 2498843967156313484 2533734857473861 0 (.zero (by decide)) (by decide +kernel)
  have h344 : CorrectedBoundary 2499367 331 :=
    h.boundary 1580938645235797 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2503464 2503057424066204249 4213456909890765 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2505868 2505532680720087426 2475256653883177 0 (.zero (by decide)) (by decide +kernel)
  have h345 : CorrectedBoundary 2505868 212 :=
    h.boundary 1582993367010740 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 2505868)
  have d := d.addTrial 1583 2 (by decide +kernel)
  have h :=
    h.step 2509964 2509503751747741590 3963703950884036 7367076770128 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 2512390 2511964706111148420 2460954363406830 0 (.zero (by decide)) (by decide +kernel)
  have h346 : CorrectedBoundary 2512390 269 :=
    h.boundary 1585052049618560 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2516486 2516120688800176850 4155982689028430 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2518646 2518095689710831757 1975000910654907 0 (.zero (by decide)) (by decide +kernel)
  have h347 : CorrectedBoundary 2518646 347 :=
    h.boundary 1587024259423906 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2522742 2522119718252327339 4024028541495582 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2524597 2524286677230459321 2166958978131982 0 (.zero (by decide)) (by decide +kernel)
  have h348 : CorrectedBoundary 2524597 196 :=
    h.boundary 1588898045816659 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2528694 2528267113367049380 3980436136590059 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2530591 2530493394564663163 2226281197613783 0 (.zero (by decide)) (by decide +kernel)
  have h349 : CorrectedBoundary 2530591 62 :=
    h.boundary 1590783140468869 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2534688 2534474481005520119 3981086440856956 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2536588 2536317723465134895 1843242459614776 0 (.zero (by decide)) (by decide +kernel)
  have h350 : CorrectedBoundary 2536588 170 :=
    h.boundary 1592666945723430 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2540684 2540328942619375517 4011219154240622 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2542204 2541848012243900826 1519069624525309 0 (.zero (by decide)) (by decide +kernel)
  have h351 : CorrectedBoundary 2542204 224 :=
    h.boundary 1594429051416211 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2546300 2545948337007903135 4100324764002309 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2547524 2546936612088884084 988275080980949 0 (.zero (by decide)) (by decide +kernel)
  have h352 : CorrectedBoundary 2547524 368 :=
    h.boundary 1596096488311405 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  exact
    ⟨h, h337, h338, h339, h340, h341, h342, h343, h344, h345, h346, h347, h348, h349, h350, h351,
      h352⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
