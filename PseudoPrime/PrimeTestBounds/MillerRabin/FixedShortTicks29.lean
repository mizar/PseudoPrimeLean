/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBoundary
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.WeightedTheta

/-! # Corrected psi boundaries 449 through 464 -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

-- Keep the sixteen consecutive sieve updates and their boundary proofs together.
set_option linter.longDeclaration.maxLines 232 in
/-- Starting with a lower tick at 3361557, the weighted sieve and higher powers
give a lower tick at 3514225 and the corrected bounds at cutoffs 449 through 464.
Each signed root comparison covers the entire interval up to the next integer. -/
theorem fixedShort_ticks_29 (h : PsiTick 3361557 3361614193102945868) :
    PsiTick 3514225 3514073304123554501 ∧
      CorrectedBoundary 3371694 (-207) ∧
      CorrectedBoundary 3381928 (-143) ∧
      CorrectedBoundary 3391799 (-220) ∧
      CorrectedBoundary 3401543 (-171) ∧
      CorrectedBoundary 3410912 (-319) ∧
      CorrectedBoundary 3420246 (-329) ∧
      CorrectedBoundary 3429277 (-359) ∧
      CorrectedBoundary 3438029 (-508) ∧
      CorrectedBoundary 3446703 (-573) ∧
      CorrectedBoundary 3455844 (-530) ∧
      CorrectedBoundary 3465298 (-324) ∧
      CorrectedBoundary 3474742 (-363) ∧
      CorrectedBoundary 3484627 (-86) ∧
      CorrectedBoundary 3494337 27 ∧
      CorrectedBoundary 3504159 62 ∧ CorrectedBoundary 3514225 81 := by
  have h :=
    h.step 3365654 3365701962402949765 4087769300003897 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3369750 3370075614232797309 4373651829847544 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3371694 3372074688730322349 1999074497525040 0 (.zero (by decide)) (by decide +kernel)
  have h449 : CorrectedBoundary 3371694 (-207) :=
    h.boundary 1836217579700184 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3375790 3376027986166982788 3953297436660439 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3379886 3380267218832805866 4239232665823078 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3381928 3382191527461156815 1924308628350949 0 (.zero (by decide)) (by decide +kernel)
  have h450 : CorrectedBoundary 3381928 (-143) :=
    h.boundary 1839002175093875 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3386024 3386341067372672075 4149539911515260 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3390120 3390596188703484505 4255121330812430 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3391799 3392205106820984834 1608918117500329 0 (.zero (by decide)) (by decide +kernel)
  have h451 : CorrectedBoundary 3391799 (-220) :=
    h.boundary 1841684011984684 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3395896 3396220115080456260 4015008259471426 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3399992 3400340706128930746 4120591048474486 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3401543 3401859695983214801 1518989854284055 0 (.zero (by decide)) (by decide +kernel)
  have h452 : CorrectedBoundary 3401543 (-171) :=
    h.boundary 1844327519720942 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3405640 3406146182011433976 4286486028219175 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3409736 3410327732693242801 4181550681808825 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3410912 3411501034087400072 1173301394157271 0 (.zero (by decide)) (by decide +kernel)
  have h453 : CorrectedBoundary 3410912 (-319) :=
    h.boundary 1846865723326956 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 3410912)
  have d := d.addTrial 1847 2 (by decide +kernel)
  have h :=
    h.step 3415008 3415795830118408588 4287274713690395 7521317318121 (d.extend (by decide))
      (by decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 3415008)
  have d := d.addTrial 43 4 (by decide +kernel)
  have h :=
    h.step 3419104 3419771286808126063 3971695489601787 3761200115688 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 3420246 3420854531147806470 1083244339680407 0 (.zero (by decide)) (by decide +kernel)
  have h454 : CorrectedBoundary 3420246 (-329) :=
    h.boundary 1849390980836665 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3424342 3424931946333845226 4077415186038756 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3428438 3429175203054901993 4243256721056767 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3429277 3429942637149659522 767434094757529 0 (.zero (by decide)) (by decide +kernel)
  have h455 : CorrectedBoundary 3429277 (-359) :=
    h.boundary 1851830985808371 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3433374 3434141160820381868 4198523670722346 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3437470 3438385168530656643 4244007710274775 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3438029 3438972131136300580 586962605643937 0 (.zero (by decide)) (by decide +kernel)
  have h456 : CorrectedBoundary 3438029 (-508) :=
    h.boundary 1854192546635867 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3442126 3443126208374518957 4154077238218377 0 (.zero (by decide)) (by decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 3442126)
  have d := d.addTrial 151 3 (by decide +kernel)
  have h :=
    h.step 3446222 3447375943295403320 4244717643782265 5017277102098 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 3446703 3447767317534716699 391374239313379 0 (.zero (by decide)) (by decide +kernel)
  have h457 : CorrectedBoundary 3446703 (-573) :=
    h.boundary 1856530096712682 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3450800 3452012418045785450 4245100511068751 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3454896 3455851373514136895 3838955468351445 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3455844 3456829976241523828 978602727386933 0 (.zero (by decide)) (by decide +kernel)
  have h458 : CorrectedBoundary 3455844 (-530) :=
    h.boundary 1858990317349717 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3459940 3460759632059917934 3929655818394106 0 (.zero (by decide)) (by decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 3459940)
  have d := d.addTrial 1861 2 (by decide +kernel)
  have h :=
    h.step 3464036 3464667012672129936 3899851742961874 7528869250128 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 3465298 3465901779105716589 1234766433586653 0 (.zero (by decide)) (by decide +kernel)
  have h459 : CorrectedBoundary 3465298 (-324) :=
    h.boundary 1861531358854855 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3469394 3470073094005887981 4171314900171392 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3473490 3474003774620473618 3930680614585637 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3474742 3475419493941880011 1415719321406393 0 (.zero (by decide)) (by decide +kernel)
  have h460 : CorrectedBoundary 3474742 (-363) :=
    h.boundary 1864066254187335 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3478838 3479154781071459023 3735287129579012 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3482934 3482980724988273915 3825943916814892 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3484627 3484788360264718110 1807635276444195 0 (.zero (by decide)) (by decide +kernel)
  have h461 : CorrectedBoundary 3484627 (-86) :=
    h.boundary 1866715832685843 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 3484627)
  have d := d.addTrial 1867 2 (by decide +kernel)
  have h :=
    h.step 3488724 3488607202388757286 3811310035964732 7532088074444 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 3492820 3492750253450873605 4143051062116319 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3494337 3494287028650697867 1536775199824262 0 (.zero (by decide)) (by decide +kernel)
  have h462 : CorrectedBoundary 3494337 27 :=
    h.boundary 1869314580267323 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3498434 3498234640380360933 3947611729663066 0 (.zero (by decide)) (by decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 3498434)
  have d := d.addTrial 1871 2 (by decide +kernel)
  have h :=
    h.step 3502530 3502175025202026723 3932850593514429 7534228151361 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 3504159 3504043610692338447 1868585490311724 0 (.zero (by decide)) (by decide +kernel)
  have h463 : CorrectedBoundary 3504159 62 :=
    h.boundary 1871939902881500 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 3504159)
  have d := d.addTrial 1873 2 (by decide +kernel)
  have h :=
    h.step 3508256 3507969354383023046 3918208394236567 7535296448032 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 3512352 3512204369652195992 4235015269172946 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3514225 3514073304123554501 1868934471358509 0 (.zero (by decide)) (by decide +kernel)
  have h464 : CorrectedBoundary 3514225 81 :=
    h.boundary 1874626629491856 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  exact
    ⟨h, h449, h450, h451, h452, h453, h454, h455, h456, h457, h458, h459, h460, h461, h462, h463,
      h464⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
