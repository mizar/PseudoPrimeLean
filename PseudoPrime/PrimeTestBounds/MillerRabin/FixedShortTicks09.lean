/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBoundary
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.WeightedTheta

/-! # Corrected psi boundaries 129 through 144 -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Starting with a lower tick at 1385265, the weighted sieve and higher powers
give a lower tick at 1436634 and the corrected bounds at cutoffs 129 through 144.
Each signed root comparison covers the entire interval up to the next integer. -/
theorem fixedShort_ticks_09 (h : PsiTick 1385265 1385134887645981200) :
    PsiTick 1436634 1436700391873994395 ∧
      CorrectedBoundary 1388374 49 ∧
      CorrectedBoundary 1391452 57 ∧
      CorrectedBoundary 1394412 143 ∧
      CorrectedBoundary 1397165 (-83) ∧
      CorrectedBoundary 1400067 (-310) ∧
      CorrectedBoundary 1403280 (-58) ∧
      CorrectedBoundary 1406323 37 ∧
      CorrectedBoundary 1409377 4 ∧
      CorrectedBoundary 1412594 (-54) ∧
      CorrectedBoundary 1416006 184 ∧
      CorrectedBoundary 1419249 314 ∧
      CorrectedBoundary 1422443 340 ∧
      CorrectedBoundary 1425709 269 ∧
      CorrectedBoundary 1429162 229 ∧
      CorrectedBoundary 1432763 87 ∧ CorrectedBoundary 1436634 (-54) := by
  have h :=
    h.step 1388374 1388316947045374179 3182059399392979 0 (.zero (by decide)) (by decide +kernel)
  have h129 : CorrectedBoundary 1388374 49 :=
    h.boundary 1178292832873051 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1391452 1391386363819859049 3069416774484870 0 (.zero (by decide)) (by decide +kernel)
  have h130 : CorrectedBoundary 1391452 57 :=
    h.boundary 1179598236689085 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1394412 1394244048380867547 2857684561008498 0 (.zero (by decide)) (by decide +kernel)
  have h131 : CorrectedBoundary 1394412 143 :=
    h.boundary 1180852234617015 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 1394412)
  have d := d.addTrial 1181 2 (by decide +kernel)
  have h :=
    h.step 1397165 1397264859274142649 3013736781678094 7074111597008 (d.extend (by decide))
      (by decide +kernel)
  have h132 : CorrectedBoundary 1397165 (-83) :=
    h.boundary 1182017766363941 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1400067 1400434684579893000 3169825305750351 0 (.zero (by decide)) (by decide +kernel)
  have h133 : CorrectedBoundary 1400067 (-310) :=
    h.boundary 1183244691515665 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1403280 1403350234126061885 2915549546168885 0 (.zero (by decide)) (by decide +kernel)
  have h134 : CorrectedBoundary 1403280 (-58) :=
    h.boundary 1184601620799162 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1406323 1406280388168245910 2930154042184025 0 (.zero (by decide)) (by decide +kernel)
  have h135 : CorrectedBoundary 1406323 37 :=
    h.boundary 1185884901666262 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 1406323)
  have d := d.addTrial 1187 2 (by decide +kernel)
  have h :=
    h.step 1409377 1409373812168950219 3086344816315122 7079184389187 (d.extend (by decide))
      (by decide +kernel)
  have h136 : CorrectedBoundary 1409377 4 :=
    h.boundary 1187171849396708 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1412594 1412658885009889259 3285072840939040 0 (.zero (by decide)) (by decide +kernel)
  have h137 : CorrectedBoundary 1412594 (-54) :=
    h.boundary 1188526398528868 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1416006 1415788699014714988 3129814004825729 0 (.zero (by decide)) (by decide +kernel)
  have h138 : CorrectedBoundary 1416006 184 :=
    h.boundary 1189960503546231 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1419249 1418876550236825550 3087851222110562 0 (.zero (by decide)) (by decide +kernel)
  have h139 : CorrectedBoundary 1419249 314 :=
    h.boundary 1191322374506581 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 1419249)
  have d := d.addTrial 17 5 (by decide +kernel)
  have h :=
    h.step 1422443 1422038564338125586 3159180887955984 2833213344052 (d.extend (by decide))
      (by decide +kernel)
  have h140 : CorrectedBoundary 1422443 340 :=
    h.boundary 1192662148305210 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 1422443)
  have d := d.addTrial 1193 2 (by decide +kernel)
  have h :=
    h.step 1425709 1425389539256744736 3343890692342636 7084226276514 (d.extend (by decide))
      (by decide +kernel)
  have h141 : CorrectedBoundary 1425709 269 :=
    h.boundary 1194030569122918 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1429162 1428889856385408730 3500317128663994 0 (.zero (by decide)) (by decide +kernel)
  have h142 : CorrectedBoundary 1429162 229 :=
    h.boundary 1195475637560213 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1432763 1432660102725848496 3770246340439766 0 (.zero (by decide)) (by decide +kernel)
  have h143 : CorrectedBoundary 1432763 87 :=
    h.boundary 1196980785142351 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1436634 1436700391873994395 4040289148145899 0 (.zero (by decide)) (by decide +kernel)
  have h144 : CorrectedBoundary 1436634 (-54) :=
    h.boundary 1198597096609199 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  exact
    ⟨h, h129, h130, h131, h132, h133, h134, h135, h136, h137, h138, h139, h140, h141, h142, h143,
      h144⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
