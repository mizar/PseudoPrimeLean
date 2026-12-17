/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBoundary
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.WeightedTheta

/-! # Corrected psi boundaries 433 through 448 -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

-- Keep the sixteen consecutive sieve updates and their boundary proofs together.
set_option linter.longDeclaration.maxLines 232 in
/-- Starting with a lower tick at 3184825, the weighted sieve and higher powers
give a lower tick at 3361557 and the corrected bounds at cutoffs 433 through 448.
Each signed root comparison covers the entire interval up to the next integer. -/
theorem fixedShort_ticks_28 (h : PsiTick 3184825 3184763043616905872) :
    PsiTick 3361557 3361614193102945868 ∧
      CorrectedBoundary 3194269 (-64) ∧
      CorrectedBoundary 3204136 (-305) ∧
      CorrectedBoundary 3214670 (-328) ∧
      CorrectedBoundary 3225459 (-403) ∧
      CorrectedBoundary 3236572 (-507) ∧
      CorrectedBoundary 3248034 (-481) ∧
      CorrectedBoundary 3259578 (-340) ∧
      CorrectedBoundary 3270962 (-456) ∧
      CorrectedBoundary 3282615 (-395) ∧
      CorrectedBoundary 3294183 (-436) ∧
      CorrectedBoundary 3305815 (-270) ∧
      CorrectedBoundary 3317100 (-407) ∧
      CorrectedBoundary 3328553 (-380) ∧
      CorrectedBoundary 3339842 (-227) ∧
      CorrectedBoundary 3350708 (-314) ∧ CorrectedBoundary 3361557 (-31) := by
  have h :=
    h.step 3188922 3188896018257859267 4132974640953395 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3193018 3193119198073551220 4223179815691953 0 (.zero (by decide)) (by decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 3193018)
  have d := d.addTrial 1787 2 (by decide +kernel)
  have h :=
    h.step 3194269 3194384725896097941 1258039530221354 7488292325367 (d.extend (by decide))
      (by decide +kernel)
  have h433 : CorrectedBoundary 3194269 (-64) :=
    h.boundary 1787252080709378 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3198366 3198548472760968838 4163746864870897 0 (.zero (by decide)) (by decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 3198366)
  have d := d.addTrial 1789 2 (by decide +kernel)
  have h :=
    h.step 3202462 3203019644122502792 4463681950923463 7489410610491 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 3204136 3204682388673788026 1662744551285234 0 (.zero (by decide)) (by decide +kernel)
  have h434 : CorrectedBoundary 3204136 (-305) :=
    h.boundary 1790010335165694 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3208232 3208742134334335303 4059745660547277 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3212328 3213041929499576253 4299795165240950 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3214670 3215259397283054808 2217467783478555 0 (.zero (by decide)) (by decide +kernel)
  have h435 : CorrectedBoundary 3214670 (-328) :=
    h.boundary 1792950361833813 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3218766 3219529799481798460 4270402198743652 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3222862 3223500864151244890 3971064669446430 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3225459 3226183390762601771 2682526611356881 0 (.zero (by decide)) (by decide +kernel)
  have h436 : CorrectedBoundary 3225459 (-403) :=
    h.boundary 1795956569630792 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3229556 3230319868645486551 4136477882884780 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3233652 3234396742375507801 4076873730021250 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3236572 3237484597680387498 3087855304879697 0 (.zero (by decide)) (by decide +kernel)
  have h437 : CorrectedBoundary 3236572 (-507) :=
    h.boundary 1799047803700614 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3240668 3241637005637266451 4152407956878953 0 (.zero (by decide)) (by decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 3240668)
  have d := d.addTrial 1801 2 (by decide +kernel)
  have h :=
    h.step 3244764 3245557397147081226 3912895412511678 7496097303097 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 3248034 3248900851562271365 3343454415190139 0 (.zero (by decide)) (by decide +kernel)
  have h438 : CorrectedBoundary 3248034 (-481) :=
    h.boundary 1802230562386512 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3252130 3252859319530590447 3958467968319082 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3256226 3256863103557029398 4003784026438951 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3259578 3260192343525167650 3329239968138252 0 (.zero (by decide)) (by decide +kernel)
  have h439 : CorrectedBoundary 3259578 (-340) :=
    h.boundary 1805430419595284 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3263674 3264451691820351883 4259348295184233 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3267770 3268591413991471577 4139722171119694 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3270962 3271786435763091147 3195021771619570 0 (.zero (by decide)) (by decide +kernel)
  have h440 : CorrectedBoundary 3270962 (-456) :=
    h.boundary 1808580382509996 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3275058 3275731757879519835 3945322116428688 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3279154 3280172483823099179 4440725943579344 0 (.zero (by decide)) (by decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 3279154)
  have d := d.addTrial 1811 2 (by decide +kernel)
  have h :=
    h.step 3282615 3283330746757881490 3150761300718612 7501634063699 (d.extend (by decide))
      (by decide +kernel)
  have h441 : CorrectedBoundary 3282615 (-395) :=
    h.boundary 1811799105861354 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3286712 3287517075328074980 4186328570193490 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3290808 3291778788759697634 4261713431622654 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3294183 3294975310026930591 3196521267232957 0 (.zero (by decide)) (by decide +kernel)
  have h442 : CorrectedBoundary 3294183 (-436) :=
    h.boundary 1814988705199016 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3298280 3299132608634368212 4157298607437621 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3302376 3302915014772990746 3782406138622534 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3305815 3306307430170319378 3392415397328632 0 (.zero (by decide)) (by decide +kernel)
  have h443 : CorrectedBoundary 3305815 (-270) :=
    h.boundary 1818190309071083 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 3305815)
  have d := d.addTrial 149 3 (by decide +kernel)
  have h :=
    h.step 3309912 3310605812383282817 4293378266759807 5003946203632 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 3314008 3314749415863444950 4143603480162133 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3317100 3317842327717204606 3092911853759656 0 (.zero (by decide)) (by decide +kernel)
  have h444 : CorrectedBoundary 3317100 (-407) :=
    h.boundary 1821291025618916 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3321196 3321671205816969516 3828878099764910 0 (.zero (by decide)) (by decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 3321196)
  have d := d.addTrial 1823 2 (by decide +kernel)
  have h :=
    h.step 3325292 3325988433862022143 4309719807981514 7508237071113 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 3328553 3329247242630422843 3258808768400700 0 (.zero (by decide)) (by decide +kernel)
  have h445 : CorrectedBoundary 3328553 (-380) :=
    h.boundary 1824432514509649 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3332650 3333227183161598086 3979940531175243 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3336746 3337162393647547049 3935210485948963 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3339842 3340256711046292404 3094317398745355 0 (.zero (by decide)) (by decide +kernel)
  have h446 : CorrectedBoundary 3339842 (-227) :=
    h.boundary 1827523734455999 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3343938 3344643141553026214 4386430506733810 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3348034 3348609290577301913 3966149024275699 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3350708 3351283611960668792 2674321383366879 0 (.zero (by decide)) (by decide +kernel)
  have h447 : CorrectedBoundary 3350708 (-314) :=
    h.boundary 1830494195565777 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 3350708)
  have d := d.addTrial 1831 2 (by decide +kernel)
  have h :=
    h.step 3354804 3355257802263453667 3966677685258998 7512617525877 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 3358900 3358954320820848191 3696518557394524 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3361557 3361614193102945868 2659872282097677 0 (.zero (by decide)) (by decide +kernel)
  have h448 : CorrectedBoundary 3361557 (-31) :=
    h.boundary 1833455208070271 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  exact
    ⟨h, h433, h434, h435, h436, h437, h438, h439, h440, h441, h442, h443, h444, h445, h446, h447,
      h448⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
