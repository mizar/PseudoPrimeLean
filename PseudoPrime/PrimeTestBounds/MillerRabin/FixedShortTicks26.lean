/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBoundary
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.WeightedTheta

/-! # Corrected psi boundaries 401 through 416 -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Starting with a lower tick at 2911775, the weighted sieve and higher powers
give a lower tick at 3060919 and the corrected bounds at cutoffs 401 through 416.
Each signed root comparison covers the entire interval up to the next integer. -/
theorem fixedShort_ticks_26 (h : PsiTick 2911775 2911906364024138067) :
    PsiTick 3060919 3060344452773379773 ∧
      CorrectedBoundary 2921117 (-76) ∧
      CorrectedBoundary 2930608 (-54) ∧
      CorrectedBoundary 2940188 (-139) ∧
      CorrectedBoundary 2950016 76 ∧
      CorrectedBoundary 2959548 291 ∧
      CorrectedBoundary 2968755 47 ∧
      CorrectedBoundary 2978403 144 ∧
      CorrectedBoundary 2987878 2 ∧
      CorrectedBoundary 2997564 84 ∧
      CorrectedBoundary 3007049 2 ∧
      CorrectedBoundary 3016588 23 ∧
      CorrectedBoundary 3025978 146 ∧
      CorrectedBoundary 3035020 114 ∧
      CorrectedBoundary 3043961 148 ∧
      CorrectedBoundary 3052666 298 ∧ CorrectedBoundary 3060919 329 := by
  have h :=
    h.step 2915872 2915835997190528185 3929633166390118 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2919968 2920048843351046472 4212846160518287 0 (.zero (by decide)) (by decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 2919968)
  have d := d.addTrial 1709 2 (by decide +kernel)
  have h :=
    h.step 2921117 2921247268021538946 1190981006958628 7443663533846 (d.extend (by decide))
      (by decide +kernel)
  have h401 : CorrectedBoundary 2921117 (-76) :=
    h.boundary 1709127847763298 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2925214 2925445735087197576 4198467065658630 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2929310 2929287242938135326 3841507850937750 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2930608 2930701839649655032 1414596711519706 0 (.zero (by decide)) (by decide +kernel)
  have h402 : CorrectedBoundary 2930608 (-54) :=
    h.boundary 1711902158419108 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2934704 2934633172663022770 3931333013367738 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2938800 2938981875550012497 4348702886989727 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2940188 2940426568579953021 1444693029940524 0 (.zero (by decide)) (by decide +kernel)
  have h403 : CorrectedBoundary 2940188 (-139) :=
    h.boundary 1714697932581713 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2944284 2944120452303972470 3693883724019449 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2948380 2948112591086530637 3992138782558167 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2950016 2949885337995189831 1772746908659194 0 (.zero (by decide)) (by decide +kernel)
  have h404 : CorrectedBoundary 2950016 76 :=
    h.boundary 1717561061505529 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2954112 2953982287211414775 4096949216224944 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2958208 2957781628993941777 3799341782527002 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2959548 2959048154584632062 1266525590690285 0 (.zero (by decide)) (by decide +kernel)
  have h405 : CorrectedBoundary 2959548 291 :=
    h.boundary 1720333688561611 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 2959548)
  have d := d.addTrial 1721 2 (by decide +kernel)
  have h :=
    h.step 2963644 2963436564958727036 4380959714354738 7450659740236 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 2967740 2967624202024091627 4187637065364591 0 (.zero (by decide)) (by decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 2967740)
  have d := d.addTrial 1723 2 (by decide +kernel)
  have h :=
    h.step 2968755 2968674897759027473 1043243914028380 7451820907466 (d.extend (by decide))
      (by decide +kernel)
  have h406 : CorrectedBoundary 2968755 47 :=
    h.boundary 1723007544963167 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2972852 2972654352616894884 3979454857867411 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2976948 2976753423909250927 4099071292356043 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2978403 2978154649654118178 1401225744867251 0 (.zero (by decide)) (by decide +kernel)
  have h407 : CorrectedBoundary 2978403 144 :=
    h.boundary 1725805029544183 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2982500 2982343678772151254 4189029118033076 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2986596 2986682183333858094 4338504561706840 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2987878 2987874971475803419 1192788141945325 0 (.zero (by decide)) (by decide +kernel)
  have h408 : CorrectedBoundary 2987878 2 :=
    h.boundary 1728547945531161 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2991974 2991781593618384365 3906622142580946 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2996070 2995927162618847473 4145569000463108 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2997564 2997418468523072166 1491305904224693 0 (.zero (by decide)) (by decide +kernel)
  have h409 : CorrectedBoundary 2997564 84 :=
    h.boundary 1731347452130854 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3001660 3001624207576592421 4205739053520255 0 (.zero (by decide)) (by decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 3001660)
  have d := d.addTrial 1733 2 (by decide +kernel)
  have h :=
    h.step 3005756 3005897456508529596 4265791322655528 7457609281647 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 3007049 3007046008780832037 1148552272302441 0 (.zero (by decide)) (by decide +kernel)
  have h410 : CorrectedBoundary 3007049 2 :=
    h.boundary 1734084484677721 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3011146 3011148223085916737 4102214305084700 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3015242 3015325397006545596 4177173920628859 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3016588 3016548787855867634 1223390849322038 0 (.zero (by decide)) (by decide +kernel)
  have h411 : CorrectedBoundary 3016588 23 :=
    h.boundary 1736832749576078 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3020684 3020577273305087412 4028485449219778 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3024780 3024501668847922651 3924395542835239 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3025978 3025725315944408692 1223647096486041 0 (.zero (by decide)) (by decide +kernel)
  have h412 : CorrectedBoundary 3025978 146 :=
    h.boundary 1739533845603470 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3030074 3029799399220328148 4074083275919456 0 (.zero (by decide)) (by decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 3030074)
  have d := d.addTrial 1741 2 (by decide +kernel)
  have h :=
    h.step 3034170 3033970871101656566 4164009666529795 7462214798623 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 3035020 3034821629671200198 850758569543632 0 (.zero (by decide)) (by decide +kernel)
  have h413 : CorrectedBoundary 3035020 114 :=
    h.boundary 1742130879124757 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3039116 3038777133013212871 3955503342012673 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3043212 3042852413943018271 4075280929805400 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3043961 3043703340259223805 850926316205534 0 (.zero (by decide)) (by decide +kernel)
  have h414 : CorrectedBoundary 3043961 148 :=
    h.boundary 1744695102302978 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3048058 3047764124289232445 4060784030008640 0 (.zero (by decide)) (by decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 3048058)
  have d := d.addTrial 1747 2 (by decide +kernel)
  have h :=
    h.step 3052154 3051593846289632886 3822256345529802 7465654870639 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 3052666 3052146309590192200 552463300559314 0 (.zero (by decide)) (by decide +kernel)
  have h415 : CorrectedBoundary 3052666 298 :=
    h.boundary 1747188026515749 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3056762 3056222793862619579 4076484272427379 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3060858 3060299650137569264 4076856274949685 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3060919 3060344452773379773 44802635810509 0 (.zero (by decide)) (by decide +kernel)
  have h416 : CorrectedBoundary 3060919 329 :=
    h.boundary 1749548227400433 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  exact
    ⟨h, h401, h402, h403, h404, h405, h406, h407, h408, h409, h410, h411, h412, h413, h414, h415,
      h416⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
