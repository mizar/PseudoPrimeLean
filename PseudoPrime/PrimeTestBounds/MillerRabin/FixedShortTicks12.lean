/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBoundary
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.WeightedTheta

/-! # Corrected psi boundaries 177 through 192 -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Starting with a lower tick at 1571047, the weighted sieve and higher powers
give a lower tick at 1644313 and the corrected bounds at cutoffs 177 through 192.
Each signed root comparison covers the entire interval up to the next integer. -/
theorem fixedShort_ticks_12 (h : PsiTick 1571047 1571141496501463908) :
    PsiTick 1644313 1644087165520233812 ∧
      CorrectedBoundary 1575246 (-48) ∧
      CorrectedBoundary 1579540 53 ∧
      CorrectedBoundary 1583825 100 ∧
      CorrectedBoundary 1588161 170 ∧
      CorrectedBoundary 1592510 312 ∧
      CorrectedBoundary 1596770 224 ∧
      CorrectedBoundary 1601224 356 ∧
      CorrectedBoundary 1605584 42 ∧
      CorrectedBoundary 1610410 151 ∧
      CorrectedBoundary 1615154 217 ∧
      CorrectedBoundary 1619858 206 ∧
      CorrectedBoundary 1624608 208 ∧
      CorrectedBoundary 1629376 21 ∧
      CorrectedBoundary 1634392 (-44) ∧
      CorrectedBoundary 1639486 152 ∧ CorrectedBoundary 1644313 177 := by
  have h :=
    h.step 1575144 1575222299113141298 4080802611677390 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1575246 1575307918422991511 85619309850213 0 (.zero (by decide)) (by decide +kernel)
  have h177 : CorrectedBoundary 1575246 (-48) :=
    h.boundary 1255088443098733 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1579342 1579303848311486201 3995929888494690 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1579540 1579475119011143435 171270699657234 0 (.zero (by decide)) (by decide +kernel)
  have h178 : CorrectedBoundary 1579540 53 :=
    h.boundary 1256797517502322 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1583636 1583486081204508095 4010962193364660 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1583825 1583700210510798562 214129306290467 0 (.zero (by decide)) (by decide +kernel)
  have h179 : CorrectedBoundary 1583825 100 :=
    h.boundary 1258501092570046 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 1583825)
  have d := d.addTrial 1259 2 (by decide +kernel)
  have h :=
    h.step 1587922 1587647690305776672 3940341722170829 7138072807281 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 1588161 1587947528456721023 299838150944351 0 (.zero (by decide)) (by decide +kernel)
  have h180 : CorrectedBoundary 1588161 170 :=
    h.boundary 1260222599384727 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1592258 1591917177615819423 3969649159098400 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1592510 1592117107751655905 199930135836482 0 (.zero (by decide)) (by decide +kernel)
  have h181 : CorrectedBoundary 1592510 312 :=
    h.boundary 1261946908550435 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 1592510)
  have d := d.addTrial 3 13 (by decide +kernel)
  have h :=
    h.step 1596606 1596302856083964528 4184649720019956 1098612288667 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 1596770 1596488540717424772 185684633460244 0 (.zero (by decide)) (by decide +kernel)
  have h182 : CorrectedBoundary 1596770 224 :=
    h.boundary 1263633649441166 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1600866 1600388278163630801 3899737446206029 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1601224 1600774004161571158 385725997940357 0 (.zero (by decide)) (by decide +kernel)
  have h183 : CorrectedBoundary 1601224 356 :=
    h.boundary 1265394800052536 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1605320 1605274567233963575 4500563072392417 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1605584 1605531767594594073 257200360630498 0 (.zero (by decide)) (by decide +kernel)
  have h184 : CorrectedBoundary 1605584 42 :=
    h.boundary 1267116411384526 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1609680 1609504454609698154 3972687015104081 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1610410 1610219042690952182 714588081254028 0 (.zero (by decide)) (by decide +kernel)
  have h185 : CorrectedBoundary 1610410 151 :=
    h.boundary 1269019306393720 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1614506 1614221145018257610 4002102327305428 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1615154 1614878702465383596 657557447125986 0 (.zero (by decide)) (by decide +kernel)
  have h186 : CorrectedBoundary 1615154 217 :=
    h.boundary 1270887091759138 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1619250 1618996012053070609 4117309587687013 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1619858 1619596513748130568 600501695059959 0 (.zero (by decide)) (by decide +kernel)
  have h187 : CorrectedBoundary 1619858 206 :=
    h.boundary 1272736422045036 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1623954 1623686057040308842 4089543292178274 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1624608 1624343883590434938 657826550126096 0 (.zero (by decide)) (by decide +kernel)
  have h188 : CorrectedBoundary 1624608 208 :=
    h.boundary 1274601114074517 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1628704 1628648801584113608 4304917993678670 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1629376 1629349673518921265 700871934807657 0 (.zero (by decide)) (by decide +kernel)
  have h189 : CorrectedBoundary 1629376 21 :=
    h.boundary 1276470132827243 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 1629376)
  have d := d.addTrial 1277 2 (by decide +kernel)
  have h :=
    h.step 1633472 1633462359671883569 4105533888217154 7152264745150 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 1634392 1634449508032427533 987148360543964 0 (.zero (by decide)) (by decide +kernel)
  have h190 : CorrectedBoundary 1634392 (-44) :=
    h.boundary 1278433807437836 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 1634392)
  have d := d.addTrial 1279 2 (by decide +kernel)
  have h :=
    h.step 1638488 1638419964999633176 3963303138419566 7153828786077 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 1639486 1639292850051860474 872885052227298 0 (.zero (by decide)) (by decide +kernel)
  have h191 : CorrectedBoundary 1639486 152 :=
    h.boundary 1280424148475808 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1643582 1643242723036186859 3949872984326385 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1644313 1644087165520233812 844442484046953 0 (.zero (by decide)) (by decide +kernel)
  have h192 : CorrectedBoundary 1644313 177 :=
    h.boundary 1282307685385999 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  exact
    ⟨h, h177, h178, h179, h180, h181, h182, h183, h184, h185, h186, h187, h188, h189, h190, h191,
      h192⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
