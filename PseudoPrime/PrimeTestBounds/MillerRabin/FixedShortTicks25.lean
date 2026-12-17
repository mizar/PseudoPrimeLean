/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBoundary
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.WeightedTheta

/-! # Corrected psi boundaries 385 through 400 -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Starting with a lower tick at 2789333, the weighted sieve and higher powers
give a lower tick at 2911775 and the corrected bounds at cutoffs 385 through 400.
Each signed root comparison covers the entire interval up to the next integer. -/
theorem fixedShort_ticks_25 (h : PsiTick 2789333 2789039134045520585) :
    PsiTick 2911775 2911906364024138067 ∧
      CorrectedBoundary 2796126 235 ∧
      CorrectedBoundary 2802597 199 ∧
      CorrectedBoundary 2808896 68 ∧
      CorrectedBoundary 2815169 (-158) ∧
      CorrectedBoundary 2821569 (-229) ∧
      CorrectedBoundary 2828384 (-110) ∧
      CorrectedBoundary 2835286 (-343) ∧
      CorrectedBoundary 2842882 (-393) ∧
      CorrectedBoundary 2850863 (-384) ∧
      CorrectedBoundary 2859122 (-272) ∧
      CorrectedBoundary 2867469 (-334) ∧
      CorrectedBoundary 2876191 (-127) ∧
      CorrectedBoundary 2884808 (-137) ∧
      CorrectedBoundary 2893673 (-89) ∧
      CorrectedBoundary 2902670 (-40) ∧ CorrectedBoundary 2911775 (-77) := by
  have h :=
    h.step 2793430 2793120702921361584 4081568875840999 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2796126 2795733116942109808 2612414020748224 0 (.zero (by decide)) (by decide +kernel)
  have h385 : CorrectedBoundary 2796126 235 :=
    h.boundary 1672162073484505 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2800222 2799934112076855027 4200995134745219 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2802597 2802264874267680970 2330762190825943 0 (.zero (by decide)) (by decide +kernel)
  have h386 : CorrectedBoundary 2802597 199 :=
    h.boundary 1674095875390653 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2806694 2806659517684945565 4394643417264595 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2808896 2808782773344290728 2123255659345163 0 (.zero (by decide)) (by decide +kernel)
  have h387 : CorrectedBoundary 2808896 68 :=
    h.boundary 1675976133481619 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2812992 2813178081068438924 4395307724148196 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2815169 2815435299172653792 2257218104214868 0 (.zero (by decide)) (by decide +kernel)
  have h388 : CorrectedBoundary 2815169 (-158) :=
    h.boundary 1677846834487583 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2819266 2819504542985145711 4069243812491919 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2821569 2821955185772131935 2450642786986224 0 (.zero (by decide)) (by decide +kernel)
  have h389 : CorrectedBoundary 2821569 (-229) :=
    h.boundary 1679752958026865 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2825666 2826129021778438146 4173836006306211 0 (.zero (by decide)) (by decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 2825666)
  have d := d.addTrial 41 4 (by decide +kernel)
  have h :=
    h.step 2828384 2828568911182293388 2436175831788543 3713572066699 (d.extend (by decide))
      (by decide +kernel)
  have h390 : CorrectedBoundary 2828384 (-110) :=
    h.boundary 1681780306698827 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2832480 2832743429322650768 4174518140357380 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2835286 2835863429611512307 3120000288861539 0 (.zero (by decide)) (by decide +kernel)
  have h391 : CorrectedBoundary 2835286 (-343) :=
    h.boundary 1683831048531889 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2839382 2840053488071883309 4190058460371002 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2842882 2843545521915065898 3492033843182589 0 (.zero (by decide)) (by decide +kernel)
  have h392 : CorrectedBoundary 2842882 (-393) :=
    h.boundary 1686085110544542 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2846978 2847483696439267637 3938174524201739 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2850863 2851511417061928826 4027720622661189 0 (.zero (by decide)) (by decide +kernel)
  have h393 : CorrectedBoundary 2850863 (-384) :=
    h.boundary 1688450176937419 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2854960 2855554383786684252 4042966724755426 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2859056 2859523411051179079 3969027264494827 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2859122 2859582875090324366 59464039145287 0 (.zero (by decide)) (by decide +kernel)
  have h394 : CorrectedBoundary 2859122 (-272) :=
    h.boundary 1690894142162661 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2863218 2863611761790870123 4028886700545757 0 (.zero (by decide)) (by decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 2863218)
  have d := d.addTrial 1693 2 (by decide +kernel)
  have h :=
    h.step 2867314 2867901230564697440 4282034518186912 7434255640405 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 2867469 2868035050695762525 133820131065085 0 (.zero (by decide)) (by decide +kernel)
  have h395 : CorrectedBoundary 2867469 (-334) :=
    h.boundary 1693360564085511 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2871566 2871901157306400476 3866106610637951 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2875662 2875990698227797535 4089540921397059 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2876191 2876407110823948931 416412596151396 0 (.zero (by decide)) (by decide +kernel)
  have h396 : CorrectedBoundary 2876191 (-127) :=
    h.boundary 1695933960978434 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 2876191)
  have d := d.addTrial 1697 2 (by decide +kernel)
  have h :=
    h.step 2880288 2880400422891439021 3985875450224934 7436617265156 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 2884384 2884505670880535611 4105247989096590 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2884808 2885041167277562916 535496397027305 0 (.zero (by decide)) (by decide +kernel)
  have h397 : CorrectedBoundary 2884808 (-137) :=
    h.boundary 1698472549086385 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 2884808)
  have d := d.addTrial 1699 2 (by decide +kernel)
  have h :=
    h.step 2888904 2889094789051055847 4046183978373112 7437795119819 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 2893000 2893096720850687683 4001931799631836 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2893673 2893825738655718217 729017805030534 0 (.zero (by decide)) (by decide +kernel)
  have h398 : CorrectedBoundary 2893673 (-89) :=
    h.boundary 1701080245020793 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2897770 2897783482170770080 3957743515051863 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2901866 2901979688934697029 4196206763926949 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2902670 2902738620371505085 758931436808056 0 (.zero (by decide)) (by decide +kernel)
  have h399 : CorrectedBoundary 2902670 (-40) :=
    h.boundary 1703722688702596 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2906766 2906875774417998494 4137154046493409 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2910862 2911013317297422711 4137542879424217 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2911775 2911906364024138067 893046726715356 0 (.zero (by decide)) (by decide +kernel)
  have h400 : CorrectedBoundary 2911775 (-77) :=
    h.boundary 1706392686341571 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  exact
    ⟨h, h385, h386, h387, h388, h389, h390, h391, h392, h393, h394, h395, h396, h397, h398, h399,
      h400⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
