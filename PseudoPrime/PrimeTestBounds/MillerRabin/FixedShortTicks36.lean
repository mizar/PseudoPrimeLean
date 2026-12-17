/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBoundary
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.WeightedTheta

/-! # Corrected psi boundaries 561 through 572 -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Starting with a lower tick at 4661893, the weighted sieve and higher powers
give a lower tick at 4836374 and the corrected bounds at cutoffs 561 through 572.
Each signed root comparison covers the entire interval up to the next integer. -/
theorem fixedShort_ticks_36 (h : PsiTick 4661893 4661373364605027074) :
    PsiTick 4836374 4836095240067304528 ∧
      CorrectedBoundary 4673598 182 ∧
      CorrectedBoundary 4685924 (-27) ∧
      CorrectedBoundary 4699206 (-65) ∧
      CorrectedBoundary 4713068 35 ∧
      CorrectedBoundary 4727187 69 ∧
      CorrectedBoundary 4741684 (-36) ∧
      CorrectedBoundary 4756845 75 ∧
      CorrectedBoundary 4772165 84 ∧
      CorrectedBoundary 4787835 124 ∧
      CorrectedBoundary 4803750 128 ∧
      CorrectedBoundary 4819951 142 ∧ CorrectedBoundary 4836374 127 := by
  have h :=
    h.step 4665990 4665488601659793666 4115237054766592 0 (.zero (by decide)) (by decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 4665990)
  have d := d.addTrial 2161 2 (by decide +kernel)
  have h :=
    h.step 4670086 4669688536799115355 4192256817056875 7678322264814 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 4673598 4673205303789275919 3516766990160564 0 (.zero (by decide)) (by decide +kernel)
  have h561 : CorrectedBoundary 4673598 182 :=
    h.boundary 2161850596132859 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 4677694 4677428718036772304 4223414247496385 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4681790 4681621658649171180 4192940612398876 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4685886 4685891633155310067 4269974506138887 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4685924 4685983793537434347 92160382124280 0 (.zero (by decide)) (by decide +kernel)
  have h562 : CorrectedBoundary 4685924 (-27) :=
    h.boundary 2164699748232997 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 4690020 4690100404521376065 4116610983941718 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4694116 4694017559548630337 3917155027254272 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4698212 4698411165194370302 4393605645739965 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4699206 4699348295418594315 937130224224013 0 (.zero (by decide)) (by decide +kernel)
  have h563 : CorrectedBoundary 4699206 (-65) :=
    h.boundary 2167765439340706 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 4703302 4703419580133554407 4071284714960092 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4707398 4707322083514400057 3902503380845650 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4711494 4711409191159160790 4087107644760733 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4713068 4712991855826024727 1582664666863937 0 (.zero (by decide)) (by decide +kernel)
  have h564 : CorrectedBoundary 4713068 35 :=
    h.boundary 2170960156244236 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 4717164 4717156120536862715 4164264710837988 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4721260 4721274512147010988 4118391610148273 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4725356 4725331668383716101 4057156236705113 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4727187 4727037586030773146 1705917647057045 0 (.zero (by decide)) (by decide +kernel)
  have h565 : CorrectedBoundary 4727187 69 :=
    h.boundary 2174209511523670 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 4731284 4731279503306168934 4241917275395788 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4735380 4735644622036273817 4365118730104883 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4739476 4739702565081887685 4057943045613868 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4741684 4741762369084987402 2059804003099717 0 (.zero (by decide)) (by decide +kernel)
  have h566 : CorrectedBoundary 4741684 (-36) :=
    h.boundary 2177541044389291 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 4745780 4745882149793703545 4119780708716143 0 (.zero (by decide)) (by decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 4745780)
  have d := d.addTrial 2179 2 (by decide +kernel)
  have h :=
    h.step 4749876 4749917613122660089 4027776707622483 7686621334061 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 4753972 4753730377599713544 3812764477053455 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4756845 4756682335684013333 2951958084299789 0 (.zero (by decide)) (by decide +kernel)
  have h567 : CorrectedBoundary 4756845 75 :=
    h.boundary 2181019257136442 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 4760942 4760864478960380879 4182143276367546 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4765038 4764846961182534729 3982482222153850 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4769134 4769167964632019980 4321003449485251 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4772165 4771982136203710485 2814171571690505 0 (.zero (by decide)) (by decide +kernel)
  have h568 : CorrectedBoundary 4772165 84 :=
    h.boundary 2184528553258116 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 4776262 4776088265185140186 4106128981429701 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4780358 4779917783411651699 3829518226511513 0 (.zero (by decide)) (by decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 4780358)
  have d := d.addTrial 3 14 (by decide +kernel)
  have h :=
    h.step 4784454 4784163880500997203 4244998477056837 1098612288667 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 4787835 4787563135559526845 3399255058529642 0 (.zero (by decide)) (by decide +kernel)
  have h569 : CorrectedBoundary 4787835 124 :=
    h.boundary 2188112200048251 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 4791932 4791439401657371877 3876266097845032 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4796028 4795485097314079116 4045695656707239 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4800124 4799700237564749858 4215140250670742 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4803750 4803469450183586333 3769212618836475 0 (.zero (by decide)) (by decide +kernel)
  have h570 : CorrectedBoundary 4803750 128 :=
    h.boundary 2191745879430368 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 4807846 4807608101787141199 4138651603554866 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4811942 4811516191756753816 3908089969612617 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4816038 4815562978598369199 4046786841615383 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4819951 4819640761055731478 4077782457362279 0 (.zero (by decide)) (by decide +kernel)
  have h571 : CorrectedBoundary 4819951 142 :=
    h.boundary 2195438680537445 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 4824048 4823795708174515653 4154947118784175 0 (.zero (by decide)) (by decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 4824048)
  have d := d.addTrial 13 6 (by decide +kernel)
  have h :=
    h.step 4828144 4827645662140656739 3847389016783628 2564949357458 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 4832240 4831600993380010379 3955331239353640 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4836336 4836064456741124836 4463463361114457 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4836374 4836095240067304528 30783326179692 0 (.zero (by decide)) (by decide +kernel)
  have h572 : CorrectedBoundary 4836374 127 :=
    h.boundary 2199175754686287 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  exact ⟨h, h561, h562, h563, h564, h565, h566, h567, h568, h569, h570, h571, h572⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
