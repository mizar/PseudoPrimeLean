/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBoundary
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.WeightedTheta

/-! # Corrected psi boundaries 193 through 208 -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Starting with a lower tick at 1644313, the weighted sieve and higher powers
give a lower tick at 1711680 and the corrected bounds at cutoffs 193 through 208.
Each signed root comparison covers the entire interval up to the next integer. -/
theorem fixedShort_ticks_13 (h : PsiTick 1644313 1644087165520233812) :
    PsiTick 1711680 1711688914178444801 ∧
      CorrectedBoundary 1649078 315 ∧
      CorrectedBoundary 1653627 133 ∧
      CorrectedBoundary 1658357 125 ∧
      CorrectedBoundary 1663032 146 ∧
      CorrectedBoundary 1667606 177 ∧
      CorrectedBoundary 1672056 106 ∧
      CorrectedBoundary 1676503 54 ∧
      CorrectedBoundary 1680912 (-95) ∧
      CorrectedBoundary 1685396 163 ∧
      CorrectedBoundary 1689430 144 ∧
      CorrectedBoundary 1693366 121 ∧
      CorrectedBoundary 1697204 172 ∧
      CorrectedBoundary 1700847 (-33) ∧
      CorrectedBoundary 1704615 7 ∧
      CorrectedBoundary 1708190 20 ∧ CorrectedBoundary 1711680 (-6) := by
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 1644313)
  have d := d.addTrial 1283 2 (by decide +kernel)
  have h :=
    h.step 1648410 1648116568530446323 4022246053852190 7156956360321 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 1649078 1648674872678754358 558304148308035 0 (.zero (by decide)) (by decide +kernel)
  have h193 : CorrectedBoundary 1649078 315 :=
    h.boundary 1284164319703674 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1653174 1652941320007403033 4266447328648675 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1653627 1653456780217664036 515460210261003 0 (.zero (by decide)) (by decide +kernel)
  have h194 : CorrectedBoundary 1653627 133 :=
    h.boundary 1285934290700734 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1657724 1657652454112122732 4195673894458696 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1658357 1658196657144639957 544203032517225 0 (.zero (by decide)) (by decide +kernel)
  have h195 : CorrectedBoundary 1658357 125 :=
    h.boundary 1287772107168034 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 1658357)
  have d := d.addTrial 1289 2 (by decide +kernel)
  have h :=
    h.step 1662454 1662113877016567235 3910058250039613 7161621887665 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 1663032 1662844399132291344 730522115724109 0 (.zero (by decide)) (by decide +kernel)
  have h196 : CorrectedBoundary 1663032 146 :=
    h.boundary 1289585980072674 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 1663032)
  have d := d.addTrial 1291 2 (by decide +kernel)
  have h :=
    h.step 1667128 1666805377354984851 3953815050512873 7163172180634 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 1667606 1667378447045971879 573069690987028 0 (.zero (by decide)) (by decide +kernel)
  have h197 : CorrectedBoundary 1667606 177 :=
    h.boundary 1291358199726164 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1671702 1671662539658253330 4284092612281451 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1672056 1671920469838219894 257930179966564 0 (.zero (by decide)) (by decide +kernel)
  have h198 : CorrectedBoundary 1672056 106 :=
    h.boundary 1293080043926129 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1676152 1676133728558543836 4213258720323942 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1676503 1676434703097816125 300974539272289 0 (.zero (by decide)) (by decide +kernel)
  have h199 : CorrectedBoundary 1676503 54 :=
    h.boundary 1294798439912560 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1680600 1680706066367335018 4271363269518893 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1680912 1681035765782038218 329699414703200 0 (.zero (by decide)) (by decide +kernel)
  have h200 : CorrectedBoundary 1680912 (-95) :=
    h.boundary 1296500289240230 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 1680912)
  have d := d.addTrial 1297 2 (by decide +kernel)
  have h :=
    h.step 1685008 1684827647733533926 3784714143084605 7167808411103 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 1685396 1685186082044061199 358434310527273 0 (.zero (by decide)) (by decide +kernel)
  have h201 : CorrectedBoundary 1685396 163 :=
    h.boundary 1298228023114583 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1689430 1689243912504362385 4057830460301186 0 (.zero (by decide)) (by decide +kernel)
  have h202 : CorrectedBoundary 1689430 144 :=
    h.boundary 1299780750742216 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 1689430)
  have d := d.addTrial 1301 2 (by decide +kernel)
  have h :=
    h.step 1693366 1693209217984280727 3958134592893958 7170887024384 (d.extend (by decide))
      (by decide +kernel)
  have h203 : CorrectedBoundary 1693366 121 :=
    h.boundary 1301293971399237 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1697204 1696981517711650843 3772299727370116 0 (.zero (by decide)) (by decide +kernel)
  have h204 : CorrectedBoundary 1697204 172 :=
    h.boundary 1302767822752772 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 1697204)
  have d := d.addTrial 1303 2 (by decide +kernel)
  have h :=
    h.step 1700847 1700890677436315388 3901987301995630 7172422668915 (d.extend (by decide))
      (by decide +kernel)
  have h205 : CorrectedBoundary 1700847 (-33) :=
    h.boundary 1304165633652414 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1704615 1704606733859671716 3716056423356328 0 (.zero (by decide)) (by decide +kernel)
  have h206 : CorrectedBoundary 1704615 7 :=
    h.boundary 1305609053277434 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1708190 1708165509969079305 3558776109407589 0 (.zero (by decide)) (by decide +kernel)
  have h207 : CorrectedBoundary 1708190 20 :=
    h.boundary 1306977429032345 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 1708190)
  have d := d.addTrial 1307 2 (by decide +kernel)
  have h :=
    h.step 1711680 1711688914178444801 3516228722731737 7175486633759 (d.extend (by decide))
      (by decide +kernel)
  have h208 : CorrectedBoundary 1711680 (-6) :=
    h.boundary 1308312271592681 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  exact
    ⟨h, h193, h194, h195, h196, h197, h198, h199, h200, h201, h202, h203, h204, h205, h206, h207,
      h208⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
