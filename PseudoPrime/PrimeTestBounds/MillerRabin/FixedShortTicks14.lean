/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBoundary
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.WeightedTheta

/-! # Corrected psi boundaries 209 through 224 -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Starting with a lower tick at 1711680, the weighted sieve and higher powers
give a lower tick at 1781438 and the corrected bounds at cutoffs 209 through 224.
Each signed root comparison covers the entire interval up to the next integer. -/
theorem fixedShort_ticks_14 (h : PsiTick 1711680 1711688914178444801) :
    PsiTick 1781438 1781020204318105842 ∧
      CorrectedBoundary 1715361 141 ∧
      CorrectedBoundary 1718999 58 ∧
      CorrectedBoundary 1722900 120 ∧
      CorrectedBoundary 1726869 234 ∧
      CorrectedBoundary 1730831 253 ∧
      CorrectedBoundary 1734907 272 ∧
      CorrectedBoundary 1739093 319 ∧
      CorrectedBoundary 1743347 368 ∧
      CorrectedBoundary 1747658 242 ∧
      CorrectedBoundary 1752258 79 ∧
      CorrectedBoundary 1757194 115 ∧
      CorrectedBoundary 1762193 441 ∧
      CorrectedBoundary 1766852 450 ∧
      CorrectedBoundary 1771582 402 ∧
      CorrectedBoundary 1776451 363 ∧ CorrectedBoundary 1781438 314 := by
  have h :=
    h.step 1715361 1715176949656228355 3488035477783554 0 (.zero (by decide)) (by decide +kernel)
  have h209 : CorrectedBoundary 1715361 141 :=
    h.boundary 1309717908558938 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1718999 1718923911061024095 3746961404795740 0 (.zero (by decide)) (by decide +kernel)
  have h210 : CorrectedBoundary 1718999 58 :=
    h.boundary 1311106021647372 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1722900 1722743244267576535 3819333206552440 0 (.zero (by decide)) (by decide +kernel)
  have h211 : CorrectedBoundary 1722900 120 :=
    h.boundary 1312592853858347 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1726869 1726563191771726691 3819947504150156 0 (.zero (by decide)) (by decide +kernel)
  have h212 : CorrectedBoundary 1726869 234 :=
    h.boundary 1314103877172577 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1730831 1730498629704945814 3935437933219123 0 (.zero (by decide)) (by decide +kernel)
  have h213 : CorrectedBoundary 1730831 253 :=
    h.boundary 1315610504670740 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1734907 1734549638839403298 4051009134457484 0 (.zero (by decide)) (by decide +kernel)
  have h214 : CorrectedBoundary 1734907 272 :=
    h.boundary 1317158684441627 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1739004 1738586954963626931 4037316124223633 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1739093 1738673167979236839 86213015609908 0 (.zero (by decide)) (by decide +kernel)
  have h215 : CorrectedBoundary 1739093 319 :=
    h.boundary 1318746753550506 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 1739093)
  have d := d.addTrial 1319 2 (by decide +kernel)
  have h :=
    h.step 1743190 1742747064858908720 4066712250569598 7184629102283 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 1743347 1742862034938955805 114970080047085 0 (.zero (by decide)) (by decide +kernel)
  have h216 : CorrectedBoundary 1743347 368 :=
    h.boundary 1320358663394155 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 1743347)
  have d := d.addTrial 1321 2 (by decide +kernel)
  have h :=
    h.step 1747444 1747152229990791582 4283008907638313 7186144197464 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 1747658 1747339088444097501 186858453305919 0 (.zero (by decide)) (by decide +kernel)
  have h217 : CorrectedBoundary 1747658 242 :=
    h.boundary 1321990166377950 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1751754 1751651574951717546 4312486507620045 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1752258 1752154744581091221 503169629373675 0 (.zero (by decide)) (by decide +kernel)
  have h218 : CorrectedBoundary 1752258 79 :=
    h.boundary 1323728824193233 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1756354 1756237966597333471 4083222016242250 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1757194 1757043188969226529 805222371893058 0 (.zero (by decide)) (by decide +kernel)
  have h219 : CorrectedBoundary 1757194 115 :=
    h.boundary 1325591943246487 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 1757194)
  have d := d.addTrial 1327 2 (by decide +kernel)
  have h :=
    h.step 1761290 1760789270513410966 3738890868644022 7190675540415 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 1762193 1761609032994480227 819762481069261 0 (.zero (by decide)) (by decide +kernel)
  have h220 : CorrectedBoundary 1762193 441 :=
    h.boundary 1327476176810717 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1766290 1765708252847140259 4099219852660032 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1766852 1766254865312877360 546612465737101 0 (.zero (by decide)) (by decide +kernel)
  have h221 : CorrectedBoundary 1766852 450 :=
    h.boundary 1329229852207660 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1770948 1770369215983091486 4114350670214126 0 (.zero (by decide)) (by decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 1770948)
  have d := d.addTrial 11 6 (by decide +kernel)
  have h :=
    h.step 1771582 1771047811657610408 676197779246127 2397895272795 (d.extend (by decide))
      (by decide +kernel)
  have h222 : CorrectedBoundary 1771582 402 :=
    h.boundary 1331007888782031 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1775678 1775148551353130083 4100739695519675 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1776451 1775968775589839237 820224236709154 0 (.zero (by decide)) (by decide +kernel)
  have h223 : CorrectedBoundary 1776451 363 :=
    h.boundary 1332835698801618 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1780548 1780185429863546152 4216654273706915 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1781438 1781020204318105842 834774454559690 0 (.zero (by decide)) (by decide +kernel)
  have h224 : CorrectedBoundary 1781438 314 :=
    h.boundary 1334705210898646 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  exact
    ⟨h, h209, h210, h211, h212, h213, h214, h215, h216, h217, h218, h219, h220, h221, h222, h223,
      h224⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
