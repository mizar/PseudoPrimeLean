/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBoundary
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.WeightedTheta

/-! # Corrected psi boundaries 113 through 128 -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Starting with a lower tick at 1325038, the weighted sieve and higher powers
give a lower tick at 1385265 and the corrected bounds at cutoffs 113 through 128.
Each signed root comparison covers the entire interval up to the next integer. -/
theorem fixedShort_ticks_08 (h : PsiTick 1325038 1325176886722372620) :
    PsiTick 1385265 1385134887645981200 ∧
      CorrectedBoundary 1329193 (-13) ∧
      CorrectedBoundary 1333245 22 ∧
      CorrectedBoundary 1337267 109 ∧
      CorrectedBoundary 1341189 (-25) ∧
      CorrectedBoundary 1345255 (-23) ∧
      CorrectedBoundary 1349297 91 ∧
      CorrectedBoundary 1353176 155 ∧
      CorrectedBoundary 1356941 17 ∧
      CorrectedBoundary 1360816 119 ∧
      CorrectedBoundary 1364514 68 ∧
      CorrectedBoundary 1368205 156 ∧
      CorrectedBoundary 1371721 147 ∧
      CorrectedBoundary 1375168 182 ∧
      CorrectedBoundary 1378490 86 ∧
      CorrectedBoundary 1381833 (-77) ∧ CorrectedBoundary 1385265 112 := by
  have h :=
    h.step 1329134 1329180859469704873 4003972747332253 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1329193 1329209059545700888 28200075996015 0 (.zero (by decide)) (by decide +kernel)
  have h113 : CorrectedBoundary 1329193 (-13) :=
    h.boundary 1152906761191035 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 1329193)
  have d := d.addTrial 1153 2 (by decide +kernel)
  have h :=
    h.step 1333245 1333220968679150965 4004859010930036 7050122520041 (d.extend (by decide))
      (by decide +kernel)
  have h114 : CorrectedBoundary 1333245 22 :=
    h.boundary 1154662288290390 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1337267 1337142054571416500 3921085892265535 0 (.zero (by decide)) (by decide +kernel)
  have h115 : CorrectedBoundary 1337267 109 :=
    h.boundary 1156402611550146 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1341189 1341219151086494627 4077096515078127 0 (.zero (by decide)) (by decide +kernel)
  have h116 : CorrectedBoundary 1341189 (-25) :=
    h.boundary 1158097577926835 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1345255 1345282988351946328 4063837265451701 0 (.zero (by decide)) (by decide +kernel)
  have h117 : CorrectedBoundary 1345255 (-23) :=
    h.boundary 1159851714660112 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1349297 1349192454280754584 3909465928808256 0 (.zero (by decide)) (by decide +kernel)
  have h118 : CorrectedBoundary 1349297 91 :=
    h.boundary 1161592441435463 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 1349297)
  have d := d.addTrial 1163 2 (by decide +kernel)
  have h :=
    h.step 1353176 1352996867242356021 3797354203737067 7058757864370 (d.extend (by decide))
      (by decide +kernel)
  have h119 : CorrectedBoundary 1353176 155 :=
    h.boundary 1163260933754761 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1356941 1356922058294948310 3925191052592289 0 (.zero (by decide)) (by decide +kernel)
  have h120 : CorrectedBoundary 1356941 17 :=
    h.boundary 1164878105211013 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1360816 1360678571884613979 3756513589665669 0 (.zero (by decide)) (by decide +kernel)
  have h121 : CorrectedBoundary 1360816 119 :=
    h.boundary 1166540183619921 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1364514 1364435814757876238 3757242873262259 0 (.zero (by decide)) (by decide +kernel)
  have h122 : CorrectedBoundary 1364514 68 :=
    h.boundary 1168124137238846 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1368205 1368024247650759900 3588432892883662 0 (.zero (by decide)) (by decide +kernel)
  have h123 : CorrectedBoundary 1368205 156 :=
    h.boundary 1169702953745095 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 1368205)
  have d := d.addTrial 1171 2 (by decide +kernel)
  have h :=
    h.step 1371721 1371549748307479484 3518435044833224 7065611886360 (d.extend (by decide))
      (by decide +kernel)
  have h124 : CorrectedBoundary 1371721 147 :=
    h.boundary 1171204935098892 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1375168 1374955765320629998 3406017013150514 0 (.zero (by decide)) (by decide +kernel)
  have h125 : CorrectedBoundary 1375168 182 :=
    h.boundary 1172675573208549 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1378490 1378390644192338781 3434878871708783 0 (.zero (by decide)) (by decide +kernel)
  have h126 : CorrectedBoundary 1378490 86 :=
    h.boundary 1174091137859408 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1381833 1381925064155284203 3534419962945422 0 (.zero (by decide)) (by decide +kernel)
  have h127 : CorrectedBoundary 1381833 (-77) :=
    h.boundary 1175514355505708 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1385265 1385134887645981200 3209823490696997 0 (.zero (by decide)) (by decide +kernel)
  have h128 : CorrectedBoundary 1385265 112 :=
    h.boundary 1176972811920479 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  exact
    ⟨h, h113, h114, h115, h116, h117, h118, h119, h120, h121, h122, h123, h124, h125, h126, h127,
      h128⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
