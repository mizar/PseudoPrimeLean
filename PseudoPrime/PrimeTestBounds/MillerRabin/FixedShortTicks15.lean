/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBoundary
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.WeightedTheta

/-! # Corrected psi boundaries 225 through 240 -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Starting with a lower tick at 1781438, the weighted sieve and higher powers
give a lower tick at 1862659 and the corrected bounds at cutoffs 225 through 240.
Each signed root comparison covers the entire interval up to the next integer. -/
theorem fixedShort_ticks_15 (h : PsiTick 1781438 1781020204318105842) :
    PsiTick 1862659 1862575314373264618 ∧
      CorrectedBoundary 1786545 322 ∧
      CorrectedBoundary 1791685 397 ∧
      CorrectedBoundary 1796755 343 ∧
      CorrectedBoundary 1801915 217 ∧
      CorrectedBoundary 1807250 199 ∧
      CorrectedBoundary 1812602 160 ∧
      CorrectedBoundary 1817984 315 ∧
      CorrectedBoundary 1823123 330 ∧
      CorrectedBoundary 1828195 189 ∧
      CorrectedBoundary 1833396 68 ∧
      CorrectedBoundary 1838685 288 ∧
      CorrectedBoundary 1843593 237 ∧
      CorrectedBoundary 1848476 220 ∧
      CorrectedBoundary 1853277 254 ∧
      CorrectedBoundary 1857919 90 ∧ CorrectedBoundary 1862659 62 := by
  have h :=
    h.step 1785534 1785122509845878548 4102305527772706 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1786545 1786115800098913940 993290253035392 0 (.zero (by decide)) (by decide +kernel)
  have h225 : CorrectedBoundary 1786545 322 :=
    h.boundary 1336616998245944 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1790642 1790103747952458088 3987947853544148 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1791685 1791154828006737580 1051080054279492 0 (.zero (by decide)) (by decide +kernel)
  have h226 : CorrectedBoundary 1791685 397 :=
    h.boundary 1338538381967435 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1795782 1795417167453522844 4262339446785264 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1796755 1796295639514514312 878472060991468 0 (.zero (by decide)) (by decide +kernel)
  have h227 : CorrectedBoundary 1796755 343 :=
    h.boundary 1340430900867329 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1800852 1800587625319058922 4291985804544610 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1801915 1801624718282319999 1037092963261077 0 (.zero (by decide)) (by decide +kernel)
  have h228 : CorrectedBoundary 1801915 217 :=
    h.boundary 1342354275144978 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1806012 1805615047981269153 3990329698949154 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1807250 1806983709409904654 1368661428635501 0 (.zero (by decide)) (by decide +kernel)
  have h229 : CorrectedBoundary 1807250 199 :=
    h.boundary 1344339986759301 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1811346 1811090112409233219 4106402999328565 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1812602 1812387004694166364 1296892284933145 0 (.zero (by decide)) (by decide +kernel)
  have h230 : CorrectedBoundary 1812602 160 :=
    h.boundary 1346329083099670 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1816698 1816465433882641624 4078429188475260 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1817984 1817560812266617606 1095378383975982 0 (.zero (by decide)) (by decide +kernel)
  have h231 : CorrectedBoundary 1817984 315 :=
    h.boundary 1348326369986139 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1822080 1821611245621019548 4050433354401942 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1823123 1822678013658239983 1066768037220435 0 (.zero (by decide)) (by decide +kernel)
  have h232 : CorrectedBoundary 1823123 330 :=
    h.boundary 1350230721025114 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1827220 1827046414769960370 4368401111720387 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1828195 1827940364390973303 893949621012933 0 (.zero (by decide)) (by decide +kernel)
  have h233 : CorrectedBoundary 1828195 189 :=
    h.boundary 1352107614060360 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1832292 1832352870187823564 4412505796850261 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1833396 1833304680279915770 951810092092206 0 (.zero (by decide)) (by decide +kernel)
  have h234 : CorrectedBoundary 1833396 68 :=
    h.boundary 1354029541775215 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1837492 1837227666886562414 3922986606646644 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1838685 1838295059580815581 1067392694253167 0 (.zero (by decide)) (by decide +kernel)
  have h235 : CorrectedBoundary 1838685 288 :=
    h.boundary 1355981194559865 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1842782 1842348678395537750 4053618814722169 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1843593 1843272005553577300 923327158039550 0 (.zero (by decide)) (by decide +kernel)
  have h236 : CorrectedBoundary 1843593 237 :=
    h.boundary 1357789748083259 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1847690 1847427369098163040 4155363544585740 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1848476 1848177710880218815 750341782055775 0 (.zero (by decide)) (by decide +kernel)
  have h237 : CorrectedBoundary 1848476 220 :=
    h.boundary 1359586701906134 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 1848476)
  have d := d.addTrial 1361 2 (by decide +kernel)
  have h :=
    h.step 1852572 1852326623071706799 4141696217153579 7215974334405 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 1853277 1852932777995737454 606154924030655 0 (.zero (by decide)) (by decide +kernel)
  have h238 : CorrectedBoundary 1853277 254 :=
    h.boundary 1361351167039570 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1857374 1857262838459716528 4330060463979074 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1857919 1857796926468122243 534088008405715 0 (.zero (by decide)) (by decide +kernel)
  have h239 : CorrectedBoundary 1857919 90 :=
    h.boundary 1363055024567973 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1862016 1861954508665453433 4157582197331190 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1862659 1862575314373264618 620805707811185 0 (.zero (by decide)) (by decide +kernel)
  have h240 : CorrectedBoundary 1862659 62 :=
    h.boundary 1364792658245200 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  exact
    ⟨h, h225, h226, h227, h228, h229, h230, h231, h232, h233, h234, h235, h236, h237, h238, h239,
      h240⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
