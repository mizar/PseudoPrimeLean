/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBoundary
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.WeightedTheta

/-! # Corrected psi boundaries 513 through 528 -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

-- Keep the sixteen consecutive sieve updates and their boundary proofs together.
set_option linter.longDeclaration.maxLines 232 in
/-- Starting with a lower tick at 4055245, the weighted sieve and higher powers
give a lower tick at 4240331 and the corrected bounds at cutoffs 513 through 528.
Each signed root comparison covers the entire interval up to the next integer. -/
theorem fixedShort_ticks_33 (h : PsiTick 4055245 4055380954490094392) :
    PsiTick 4240331 4240134373074206076 ∧
      CorrectedBoundary 4068652 (-40) ∧
      CorrectedBoundary 4081858 (-148) ∧
      CorrectedBoundary 4095094 (-183) ∧
      CorrectedBoundary 4108177 (-143) ∧
      CorrectedBoundary 4120924 7 ∧
      CorrectedBoundary 4133087 130 ∧
      CorrectedBoundary 4144701 177 ∧
      CorrectedBoundary 4155902 117 ∧
      CorrectedBoundary 4166884 (-99) ∧
      CorrectedBoundary 4177936 125 ∧
      CorrectedBoundary 4188161 (-42) ∧
      CorrectedBoundary 4198336 (-33) ∧
      CorrectedBoundary 4208093 (-117) ∧
      CorrectedBoundary 4218411 (-95) ∧
      CorrectedBoundary 4229131 (-112) ∧ CorrectedBoundary 4240331 96 := by
  have h :=
    h.step 4059342 4059611012904124535 4230058414030143 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4063438 4063582661589267487 3971648685142952 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4067534 4067554570246849585 3971908657582098 0 (.zero (by decide)) (by decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 4067534)
  have d := d.addTrial 2017 2 (by decide +kernel)
  have h :=
    h.step 4068652 4068734017707154867 1171838093767379 7609366537903 (d.extend (by decide))
      (by decide +kernel)
  have h513 : CorrectedBoundary 4068652 (-40) :=
    h.boundary 2017090231001083 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 4072748 4072736697389762342 4002679682607475 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4076844 4077013602969855347 4276905580093005 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4080940 4081260352196715516 4246749226860169 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4081858 4082158447044161846 898094847446330 0 (.zero (by decide)) (by decide +kernel)
  have h514 : CorrectedBoundary 4081858 (-148) :=
    h.boundary 2020361106337182 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 4085954 4086116318718821310 3957871674659464 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4090050 4090302793613562992 4186474894741682 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4094146 4094459100741832230 4156307128269238 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4095094 4095463962527573777 1004861785741547 0 (.zero (by decide)) (by decide +kernel)
  have h515 : CorrectedBoundary 4095094 (-183) :=
    h.boundary 2023634107243699 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 4099190 4099651060137410316 4187097609836539 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4103286 4103457761748111384 3806701610701068 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4107382 4107645405029567751 4187643281456367 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4108177 4108467737426841679 822332397273928 0 (.zero (by decide)) (by decide +kernel)
  have h516 : CorrectedBoundary 4108177 (-143) :=
    h.boundary 2026864080297444 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 4108177)
  have d := d.addTrial 2027 2 (by decide +kernel)
  have h :=
    h.step 4112274 4112709007294419690 4233655555485497 7614312092514 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 4116370 4116653576114651331 3944568820231641 0 (.zero (by decide)) (by decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 4116370)
  have d := d.addTrial 2029 2 (by decide +kernel)
  have h :=
    h.step 4120466 4120453703027980096 3792511615077899 7615298250866 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 4120924 4120910648748906597 456945720926501 0 (.zero (by decide)) (by decide +kernel)
  have h517 : CorrectedBoundary 4120924 7 :=
    h.boundary 2030005911321442 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 4125020 4124992847026863149 4082198277956552 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4129116 4129136244762339535 4143397735476386 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4133087 4132822884734191094 3686639971851559 0 (.zero (by decide)) (by decide +kernel)
  have h518 : CorrectedBoundary 4133087 130 :=
    h.boundary 2032999508116025 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 4137184 4136783995676486946 3961110942295852 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4141280 4140852015609304069 4068019932817123 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4144701 4144341270269721150 3489254660417081 0 (.zero (by decide)) (by decide +kernel)
  have h519 : CorrectedBoundary 4144701 177 :=
    h.boundary 2035853874913423 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 4148798 4148318346637747008 3977076368025858 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4152894 4152539493594109059 4221146956362051 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4155902 4155663629365713314 3124135771604255 0 (.zero (by decide)) (by decide +kernel)
  have h520 : CorrectedBoundary 4155902 117 :=
    h.boundary 2038602953004826 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 4155902)
  have d := d.addTrial 2039 2 (by decide +kernel)
  have h :=
    h.step 4159998 4159755710424549563 4084460844556472 7620214279777 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 4164094 4164221473713553789 4465763289004226 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4166884 4167087035050199895 2865561336646106 0 (.zero (by decide)) (by decide +kernel)
  have h521 : CorrectedBoundary 4166884 (-99) :=
    h.boundary 2041294932144790 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 4170980 4170928314527280894 3841279477080999 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4175076 4174952769605413614 4024455078132720 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4177936 4177681620162593068 2728850557179454 0 (.zero (by decide)) (by decide +kernel)
  have h522 : CorrectedBoundary 4177936 125 :=
    h.boundary 2044000000000000 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 4182032 4181874216509911574 4192596347318506 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4186128 4186265293824468583 4391077314557009 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4188161 4188247473171012929 1982179346544346 0 (.zero (by decide)) (by decide +kernel)
  have h523 : CorrectedBoundary 4188161 (-42) :=
    h.boundary 2046499938920107 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 4192258 4192471238608651572 4223765437638643 0 (.zero (by decide)) (by decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 4192258)
  have d := d.addTrial 2 22 (by decide +kernel)
  have h :=
    h.step 4196354 4196528227728962941 4056295973130810 693147180559 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 4198336 4198403971889912764 1875744160949823 0 (.zero (by decide)) (by decide +kernel)
  have h524 : CorrectedBoundary 4198336 (-33) :=
    h.boundary 2048984382566154 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 4202432 4202597911786387451 4193939896474687 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4206528 4206822625748610291 4224713962222840 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4208093 4208332605385135218 1509979636524927 0 (.zero (by decide)) (by decide +kernel)
  have h525 : CorrectedBoundary 4208093 (-117) :=
    h.boundary 2051363936506636 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 4212190 4212481422517588996 4148817132453778 0 (.zero (by decide)) (by decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 4212190)
  have d := d.addTrial 2053 2 (by decide +kernel)
  have h :=
    h.step 4216286 4216470336751849691 3981287176848529 7627057412166 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 4218411 4218605998001588342 2135661249738651 0 (.zero (by decide)) (by decide +kernel)
  have h526 : CorrectedBoundary 4218411 (-95) :=
    h.boundary 2053877308896518 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 4222508 4222694460941235563 4088462939647221 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4226604 4226889974155067563 4195513213832000 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4229131 4229361643073705368 2471668918637805 0 (.zero (by decide)) (by decide +kernel)
  have h527 : CorrectedBoundary 4229131 (-112) :=
    h.boundary 2056485351272895 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 4233228 4233267689817828182 3906046744122814 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4237324 4237173973242225512 3906283424397330 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4240331 4240134373074206076 2960399831980564 0 (.zero (by decide)) (by decide +kernel)
  have h528 : CorrectedBoundary 4240331 96 :=
    h.boundary 2059206400533953 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  exact
    ⟨h, h513, h514, h515, h516, h517, h518, h519, h520, h521, h522, h523, h524, h525, h526, h527,
      h528⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
