/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBoundary
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.WeightedTheta

/-! # Corrected psi boundaries 17 through 32 -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Starting with a lower tick at 1037987, the weighted sieve and higher powers
give a lower tick at 1075248 and the corrected bounds at cutoffs 17 through 32.
Each signed root comparison covers the entire interval up to the next integer. -/
theorem fixedShort_ticks_02 (h : PsiTick 1037987 1037939193586537744) :
    PsiTick 1075248 1074849497122725428 ∧
      CorrectedBoundary 1039998 207 ∧
      CorrectedBoundary 1041926 86 ∧
      CorrectedBoundary 1044062 122 ∧
      CorrectedBoundary 1046244 60 ∧
      CorrectedBoundary 1048574 142 ∧
      CorrectedBoundary 1050901 167 ∧
      CorrectedBoundary 1053281 270 ∧
      CorrectedBoundary 1055629 327 ∧
      CorrectedBoundary 1057988 409 ∧
      CorrectedBoundary 1060327 349 ∧
      CorrectedBoundary 1062792 600 ∧
      CorrectedBoundary 1065053 403 ∧
      CorrectedBoundary 1067574 499 ∧
      CorrectedBoundary 1070046 392 ∧
      CorrectedBoundary 1072678 493 ∧ CorrectedBoundary 1075248 386 := by
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 1037987)
  have d := d.addTrial 1019 2 (by decide +kernel)
  have h :=
    h.step 1039998 1039788660504084051 1842540340942766 6926576603541 (d.extend (by decide))
      (by decide +kernel)
  have h17 : CorrectedBoundary 1039998 207 :=
    h.boundary 1019802922137409 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1041926 1041839295243975142 2050634739891091 0 (.zero (by decide)) (by decide +kernel)
  have h18 : CorrectedBoundary 1041926 86 :=
    h.boundary 1020747765121236 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 1041926)
  have d := d.addTrial 1021 2 (by decide +kernel)
  have h :=
    h.step 1044062 1043938721828514805 2092498047429697 6928537109966 (d.extend (by decide))
      (by decide +kernel)
  have h19 : CorrectedBoundary 1044062 122 :=
    h.boundary 1021793521216493 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1046244 1046183979050700521 2245257222185716 0 (.zero (by decide)) (by decide +kernel)
  have h20 : CorrectedBoundary 1046244 60 :=
    h.boundary 1022860694327433 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1048574 1048429593978130112 2245614927429591 0 (.zero (by decide)) (by decide +kernel)
  have h21 : CorrectedBoundary 1048574 142 :=
    h.boundary 1023999023437034 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 1048574)
  have d := d.addTrial 2 20 (by decide +kernel)
  have h :=
    h.step 1050901 1050731709206363279 2301422081052608 693147180559 (d.extend (by decide))
      (by decide +kernel)
  have h22 : CorrectedBoundary 1050901 167 :=
    h.boundary 1025134625305379 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1053281 1053005777784129223 2274068577765944 0 (.zero (by decide)) (by decide +kernel)
  have h23 : CorrectedBoundary 1053281 270 :=
    h.boundary 1026294791957944 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1055629 1055294082847997034 2288305063867811 0 (.zero (by decide)) (by decide +kernel)
  have h24 : CorrectedBoundary 1055629 327 :=
    h.boundary 1027438075992903 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1057988 1057568880234916047 2274797386919013 0 (.zero (by decide)) (by decide +kernel)
  have h25 : CorrectedBoundary 1057988 409 :=
    h.boundary 1028585436412551 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1060327 1059968898456687673 2400018221771626 0 (.zero (by decide)) (by decide +kernel)
  have h26 : CorrectedBoundary 1060327 349 :=
    h.boundary 1029721807091604 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1062792 1062175052230941851 2206153774254178 0 (.zero (by decide)) (by decide +kernel)
  have h27 : CorrectedBoundary 1062792 600 :=
    h.boundary 1030918037479216 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 1062792)
  have d := d.addTrial 1031 2 (by decide +kernel)
  have h :=
    h.step 1065053 1064638298541974060 2456308026654140 6938284378069 (d.extend (by decide))
      (by decide +kernel)
  have h28 : CorrectedBoundary 1065053 403 :=
    h.boundary 1032014050291952 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 1065053)
  have d := d.addTrial 1033 2 (by decide +kernel)
  have h :=
    h.step 1067574 1067060312008162156 2415073243943816 6940222244280 (d.extend (by decide))
      (by decide +kernel)
  have h29 : CorrectedBoundary 1067574 499 :=
    h.boundary 1033234726477967 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1070046 1069642374243784177 2582062235622021 0 (.zero (by decide)) (by decide +kernel)
  have h30 : CorrectedBoundary 1070046 392 :=
    h.boundary 1034430277979139 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1072678 1072169327958538061 2526953714753884 0 (.zero (by decide)) (by decide +kernel)
  have h31 : CorrectedBoundary 1072678 493 :=
    h.boundary 1035701694504744 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1075248 1074849497122725428 2680169164187367 0 (.zero (by decide)) (by decide +kernel)
  have h32 : CorrectedBoundary 1075248 386 :=
    h.boundary 1036941656989437 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  exact ⟨h, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
