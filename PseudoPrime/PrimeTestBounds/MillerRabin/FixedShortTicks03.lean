/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBoundary
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.WeightedTheta

/-! # Corrected psi boundaries 33 through 48 -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Starting with a lower tick at 1075248, the weighted sieve and higher powers
give a lower tick at 1122315 and the corrected bounds at cutoffs 33 through 48.
Each signed root comparison covers the entire interval up to the next integer. -/
theorem fixedShort_ticks_03 (h : PsiTick 1075248 1074849497122725428) :
    PsiTick 1122315 1122292870195515552 ∧
      CorrectedBoundary 1077969 437 ∧
      CorrectedBoundary 1080671 317 ∧
      CorrectedBoundary 1083528 271 ∧
      CorrectedBoundary 1086457 334 ∧
      CorrectedBoundary 1089338 431 ∧
      CorrectedBoundary 1092128 413 ∧
      CorrectedBoundary 1094941 173 ∧
      CorrectedBoundary 1098003 214 ∧
      CorrectedBoundary 1101013 292 ∧
      CorrectedBoundary 1103925 243 ∧
      CorrectedBoundary 1106866 108 ∧
      CorrectedBoundary 1109917 18 ∧
      CorrectedBoundary 1113024 (-151) ∧
      CorrectedBoundary 1116260 (-53) ∧
      CorrectedBoundary 1119338 (-14) ∧ CorrectedBoundary 1122315 22 := by
  have h :=
    h.step 1077969 1077516233225377142 2666736102651714 0 (.zero (by decide)) (by decide +kernel)
  have h33 : CorrectedBoundary 1077969 437 :=
    h.boundary 1038252859374824 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 1077969)
  have d := d.addTrial 1039 2 (by decide +kernel)
  have h :=
    h.step 1080671 1080343227644450556 2820048406118685 6946012954729 (d.extend (by decide))
      (by decide +kernel)
  have h34 : CorrectedBoundary 1080671 317 :=
    h.boundary 1039553269438367 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1083528 1083247149015819673 2903921371369117 0 (.zero (by decide)) (by decide +kernel)
  have h35 : CorrectedBoundary 1083528 271 :=
    h.boundary 1040926510374291 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1086457 1086109950996752665 2862801980932992 0 (.zero (by decide)) (by decide +kernel)
  have h36 : CorrectedBoundary 1086457 334 :=
    h.boundary 1042332480545435 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1089338 1088889899117688852 2779948120936187 0 (.zero (by decide)) (by decide +kernel)
  have h37 : CorrectedBoundary 1089338 431 :=
    h.boundary 1043713562238222 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1092128 1091698186408064137 2808287290375285 0 (.zero (by decide)) (by decide +kernel)
  have h38 : CorrectedBoundary 1092128 413 :=
    h.boundary 1045049281134626 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 1092128)
  have d := d.addTrial 103 3 (by decide +kernel)
  have h :=
    h.step 1094941 1094761907783187583 3059086646447039 4634728676407 (d.extend (by decide))
      (by decide +kernel)
  have h39 : CorrectedBoundary 1094941 173 :=
    h.boundary 1046394285152590 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1098003 1097779856928606079 3017949145418496 0 (.zero (by decide)) (by decide +kernel)
  have h40 : CorrectedBoundary 1098003 214 :=
    h.boundary 1047856383289236 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 1098003)
  have d := d.addTrial 1049 2 (by decide +kernel)
  have h :=
    h.step 1101013 1100707993982084878 2921181465633933 6955587844866 (d.extend (by decide))
      (by decide +kernel)
  have h41 : CorrectedBoundary 1101013 292 :=
    h.boundary 1049291665839389 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1103925 1103671473445797032 2963479463712154 0 (.zero (by decide)) (by decide +kernel)
  have h42 : CorrectedBoundary 1103925 243 :=
    h.boundary 1050678352303881 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 1103925)
  have d := d.addTrial 1051 2 (by decide +kernel)
  have h :=
    h.step 1106866 1106753802853114056 3075371915938223 6957491378801 (d.extend (by decide))
      (by decide +kernel)
  have h43 : CorrectedBoundary 1106866 108 :=
    h.boundary 1052076993380237 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1109917 1109899367314800171 3145564461686115 0 (.zero (by decide)) (by decide +kernel)
  have h44 : CorrectedBoundary 1109917 18 :=
    h.boundary 1053525984492076 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1113024 1113184773679545274 3285406364745103 0 (.zero (by decide)) (by decide +kernel)
  have h45 : CorrectedBoundary 1113024 (-151) :=
    h.boundary 1055000000000001 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1116260 1116317680066446422 3132906386901148 0 (.zero (by decide)) (by decide +kernel)
  have h46 : CorrectedBoundary 1116260 (-53) :=
    h.boundary 1056532536176715 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1119338 1119353730179089371 3036050112642949 0 (.zero (by decide)) (by decide +kernel)
  have h47 : CorrectedBoundary 1119338 (-14) :=
    h.boundary 1057988185189230 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1122315 1122292870195515552 2939140016426181 0 (.zero (by decide)) (by decide +kernel)
  have h48 : CorrectedBoundary 1122315 22 :=
    h.boundary 1059393694525316 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  exact ⟨h, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
