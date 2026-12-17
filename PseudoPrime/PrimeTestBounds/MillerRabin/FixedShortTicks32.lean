/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBoundary
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.WeightedTheta

/-! # Corrected psi boundaries 497 through 512 -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

-- Keep the sixteen consecutive sieve updates and their boundary proofs together.
set_option linter.longDeclaration.maxLines 232 in
/-- Starting with a lower tick at 3853436, the weighted sieve and higher powers
give a lower tick at 4055245 and the corrected bounds at cutoffs 497 through 512.
Each signed root comparison covers the entire interval up to the next integer. -/
theorem fixedShort_ticks_32 (h : PsiTick 3853436 3853543253070571792) :
    PsiTick 4055245 4055380954490094392 ∧
      CorrectedBoundary 3864303 (-12) ∧
      CorrectedBoundary 3875449 31 ∧
      CorrectedBoundary 3886853 43 ∧
      CorrectedBoundary 3898559 (-103) ∧
      CorrectedBoundary 3910865 (-105) ∧
      CorrectedBoundary 3923462 20 ∧
      CorrectedBoundary 3936065 (-71) ∧
      CorrectedBoundary 3949077 (-253) ∧
      CorrectedBoundary 3962651 (-42) ∧
      CorrectedBoundary 3975963 9 ∧
      CorrectedBoundary 3989295 144 ∧
      CorrectedBoundary 4002439 191 ∧
      CorrectedBoundary 4015533 181 ∧
      CorrectedBoundary 4028654 171 ∧
      CorrectedBoundary 4041764 (-49) ∧ CorrectedBoundary 4055245 (-67) := by
  have h :=
    h.step 3857532 3857652969637727126 4109716567155334 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3861628 3861747805235922605 4094835598195479 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3864303 3864326183068495380 2578377832572775 0 (.zero (by decide)) (by decide +kernel)
  have h497 : CorrectedBoundary 3864303 (-12) :=
    h.boundary 1965783304436174 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3868400 3868497334309720796 4171151241225416 0 (.zero (by decide)) (by decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 3868400)
  have d := d.addTrial 157 3 (by decide +kernel)
  have h :=
    h.step 3872496 3872309778406120573 3807387850681819 5056245717958 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 3875449 3875389246281280007 3079467875159434 0 (.zero (by decide)) (by decide +kernel)
  have h498 : CorrectedBoundary 3875449 31 :=
    h.boundary 1968616011313531 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3879546 3879318458879003963 3929212597723956 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3883642 3883612066463052518 4293607584048555 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3886853 3886767994045358300 3155927582305782 0 (.zero (by decide)) (by decide +kernel)
  have h499 : CorrectedBoundary 3886853 43 :=
    h.boundary 1971510334743391 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3890950 3890864877170026451 4096883124668151 0 (.zero (by decide)) (by decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 3890950)
  have d := d.addTrial 1973 2 (by decide +kernel)
  have h :=
    h.step 3895046 3895288299099664169 4415834619543433 7587310094285 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 3898559 3898763526998630879 3475227898966710 0 (.zero (by decide)) (by decide +kernel)
  have h500 : CorrectedBoundary 3898559 (-103) :=
    h.boundary 1974477145980678 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3902656 3902679100841289027 3915573842658148 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3906752 3906610125931769771 3931025090480744 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3910848 3911042315604698001 4432189672928230 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3910865 3911072674133796877 30358529098876 0 (.zero (by decide)) (by decide +kernel)
  have h501 : CorrectedBoundary 3910865 (-105) :=
    h.boundary 1977590958717197 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3914962 3914973881480635719 3901207346838842 0 (.zero (by decide)) (by decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 3914962)
  have d := d.addTrial 1979 2 (by decide +kernel)
  have h :=
    h.step 3919058 3918958847898349498 3977376071641262 7590346072517 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 3923154 3923133859688911636 4175011790562138 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3923462 3923422326033496912 288466344585276 0 (.zero (by decide)) (by decide +kernel)
  have h502 : CorrectedBoundary 3923462 20 :=
    h.boundary 1980773081400290 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3927558 3927673563620102149 4251237586605237 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3931654 3931940277257166479 4266713637064330 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3935750 3935858027422281009 3917750165114530 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3936065 3936207297252537569 349269830256560 0 (.zero (by decide)) (by decide +kernel)
  have h503 : CorrectedBoundary 3936065 (-71) :=
    h.boundary 1983952116357651 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3940162 3940322759097025997 4115461844488428 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3944258 3944590374354652887 4267615257626890 0 (.zero (by decide)) (by decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 3944258)
  have d := d.addTrial 1987 2 (by decide +kernel)
  have h :=
    h.step 3948354 3948759561873589012 4161593137694735 7594381241390 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 3949077 3949579762639163346 820200765574334 0 (.zero (by decide)) (by decide +kernel)
  have h504 : CorrectedBoundary 3949077 (-253) :=
    h.boundary 1987228723624938 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3953174 3953544219293220798 3964456654057452 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3957270 3957569716470677986 4025497177457188 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3961366 3961519527064706633 3949810594028647 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3962651 3962734907817324470 1215380752617837 0 (.zero (by decide)) (by decide +kernel)
  have h505 : CorrectedBoundary 3962651 (-42) :=
    h.boundary 1990641102760616 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3966748 3966578717523656370 3843809706331900 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3970844 3970833030857272028 4254313333615658 0 (.zero (by decide)) (by decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 3970844)
  have d := d.addTrial 1993 2 (by decide +kernel)
  have h :=
    h.step 3974940 3975004063805921888 4163435552360668 7597396289192 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 3975963 3975946193276599860 942129470677972 0 (.zero (by decide)) (by decide +kernel)
  have h506 : CorrectedBoundary 3975963 9 :=
    h.boundary 1993981695001235 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3980060 3980140361698083969 4194168421484109 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 3984156 3984091660241437508 3951298543353539 0 (.zero (by decide)) (by decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 3984156)
  have d := d.addTrial 1997 2 (by decide +kernel)
  have h :=
    h.step 3988252 3987974838115476435 3875578472798837 7599401240090 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 3989295 3989008368902826378 1033530787349943 0 (.zero (by decide)) (by decide +kernel)
  have h507 : CorrectedBoundary 3989295 144 :=
    h.boundary 1997321957021451 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 3993392 3993157872715770086 4149503812943708 0 (.zero (by decide)) (by decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 3993392)
  have d := d.addTrial 1999 2 (by decide +kernel)
  have h :=
    h.step 3997488 3996965634586905662 3800161468944329 7600402191247 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 4001584 4001176504502634344 4210869915728682 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4002439 4002058238010929181 881733508294837 0 (.zero (by decide)) (by decide +kernel)
  have h508 : CorrectedBoundary 4002439 191 :=
    h.boundary 2000609657079561 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 4006536 4005980594374789300 3922356363860119 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4010632 4010283309408072000 4302715033282700 0 (.zero (by decide)) (by decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 4010632)
  have d := d.addTrial 2003 2 (by decide +kernel)
  have h :=
    h.step 4014728 4014274613314508894 3983701505391914 7602401044980 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 4015533 4015171742379310330 897129064801436 0 (.zero (by decide)) (by decide +kernel)
  have h509 : CorrectedBoundary 4015533 181 :=
    h.boundary 2003879487394389 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 4019630 4019216587678932928 4044845299622598 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4023726 4023383366336859228 4166778657926300 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4027822 4027565628299571206 4182261962711978 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4028654 4028310861223348691 745232923777485 0 (.zero (by decide)) (by decide +kernel)
  have h510 : CorrectedBoundary 4028654 171 :=
    h.boundary 2007150716812267 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 4032750 4032417410037082567 4106548813733876 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4036846 4036767602099324582 4350192062242015 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4040942 4041026816011803270 4259213912478688 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4041764 4041863480574034841 836664562231571 0 (.zero (by decide)) (by decide +kernel)
  have h511 : CorrectedBoundary 4041764 (-49) :=
    h.boundary 2010414136440550 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 4041764)
  have d := d.addTrial 2011 2 (by decide +kernel)
  have h :=
    h.step 4045860 4046100215782779232 4229128822186273 7606386558118 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 4049956 4050299194474698371 4198978691919139 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4054052 4054391955304065909 4092760829367538 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4055245 4055380954490094392 988999186028483 0 (.zero (by decide)) (by decide +kernel)
  have h512 : CorrectedBoundary 4055245 (-67) :=
    h.boundary 2013764137132252 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  exact
    ⟨h, h497, h498, h499, h500, h501, h502, h503, h504, h505, h506, h507, h508, h509, h510, h511,
      h512⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
