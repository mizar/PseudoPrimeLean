/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBoundary
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.WeightedTheta

/-! # Corrected psi boundaries 273 through 288 -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Starting with a lower tick at 2038536, the weighted sieve and higher powers
give a lower tick at 2124410 and the corrected bounds at cutoffs 273 through 288.
Each signed root comparison covers the entire interval up to the next integer. -/
theorem fixedShort_ticks_18 (h : PsiTick 2038536 2038979329301109804) :
    PsiTick 2124410 2124544729348409531 ∧
      CorrectedBoundary 2044770 (-304) ∧
      CorrectedBoundary 2050859 (-205) ∧
      CorrectedBoundary 2056661 (-87) ∧
      CorrectedBoundary 2062142 (-167) ∧
      CorrectedBoundary 2067573 (-243) ∧
      CorrectedBoundary 2072937 (-259) ∧
      CorrectedBoundary 2078140 (-70) ∧
      CorrectedBoundary 2082892 (-84) ∧
      CorrectedBoundary 2087480 (-131) ∧
      CorrectedBoundary 2092139 (-139) ∧
      CorrectedBoundary 2097016 (-33) ∧
      CorrectedBoundary 2101940 (-111) ∧
      CorrectedBoundary 2107180 (-217) ∧
      CorrectedBoundary 2112781 (-86) ∧
      CorrectedBoundary 2118387 (-237) ∧ CorrectedBoundary 2124410 (-92) := by
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 2038536)
  have d := d.addTrial 1429 2 (by decide +kernel)
  have h :=
    h.step 2042632 2043098230909691492 4111636879497476 7264729084212 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 2044770 2045205116506498692 2106885596807200 0 (.zero (by decide)) (by decide +kernel)
  have h273 : CorrectedBoundary 2044770 (-304) :=
    h.boundary 1429954894393526 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 2044770)
  have d := d.addTrial 127 3 (by decide +kernel)
  have h :=
    h.step 2048866 2049119006259702947 3909045566283453 4844186920802 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 2050859 2051153666196312694 2034659936609747 0 (.zero (by decide)) (by decide +kernel)
  have h274 : CorrectedBoundary 2050859 (-205) :=
    h.boundary 1432082399863919 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 2050859)
  have d := d.addTrial 1433 2 (by decide +kernel)
  have h :=
    h.step 2054956 2055187068613448919 4026134893549818 7267523586407 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 2056661 2056786047605869515 1598978992420596 0 (.zero (by decide)) (by decide +kernel)
  have h275 : CorrectedBoundary 2056661 (-87) :=
    h.boundary 1434106690591743 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2060758 2061074628628522705 4288581022653190 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2062142 2062383131112109097 1308502483586392 0 (.zero (by decide)) (by decide +kernel)
  have h276 : CorrectedBoundary 2062142 (-167) :=
    h.boundary 1436016364809260 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2066238 2066657960819471226 4274829707362129 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2067573 2067923075628915912 1265114809444686 0 (.zero (by decide)) (by decide +kernel)
  have h277 : CorrectedBoundary 2067573 (-243) :=
    h.boundary 1437906116545862 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 2067573)
  have d := d.addTrial 1439 2 (by decide +kernel)
  have h :=
    h.step 2071670 2072060523104542420 4130175775419491 7271700207017 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 2072937 2073311320216261452 1250797111719032 0 (.zero (by decide)) (by decide +kernel)
  have h278 : CorrectedBoundary 2072937 (-259) :=
    h.boundary 1439770120540082 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2077034 2077209501919680392 3898181703418940 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2078140 2078242319179071579 1032817259391187 0 (.zero (by decide)) (by decide +kernel)
  have h279 : CorrectedBoundary 2078140 (-70) :=
    h.boundary 1441575873826973 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2082236 2082359382115328692 4117062936257113 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2082892 2083014093027522537 654710912193845 0 (.zero (by decide)) (by decide +kernel)
  have h280 : CorrectedBoundary 2082892 (-84) :=
    h.boundary 1443223128972094 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2086988 2087131815224335667 4117722196813130 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2087480 2087670215195559929 538399971224262 0 (.zero (by decide)) (by decide +kernel)
  have h281 : CorrectedBoundary 2087480 (-131) :=
    h.boundary 1444811752443896 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2091576 2091715786158458007 4045570962898078 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2092139 2092341588555022731 625802396564724 0 (.zero (by decide)) (by decide +kernel)
  have h282 : CorrectedBoundary 2092139 (-139) :=
    h.boundary 1446423174593107 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 2092139)
  have d := d.addTrial 1447 2 (by decide +kernel)
  have h :=
    h.step 2096236 2096365952720017345 4017086917306144 7277247688470 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 2097016 2097064633901785388 698681181768043 0 (.zero (by decide)) (by decide +kernel)
  have h283 : CorrectedBoundary 2097016 (-33) :=
    h.boundary 1448108076077197 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 2097016)
  have d := d.addTrial 2 21 (by decide +kernel)
  have h :=
    h.step 2101112 2101199515379475708 4134188330509761 693147180559 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 2101940 2102102121283821269 902605904345561 0 (.zero (by decide)) (by decide +kernel)
  have h284 : CorrectedBoundary 2101940 (-111) :=
    h.boundary 1449807228565233 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 2101940)
  have d := d.addTrial 1451 2 (by decide +kernel)
  have h :=
    h.step 2106036 2106258816742385996 4149415450459590 7280008105137 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 2107180 2107496467254785235 1237650512399239 0 (.zero (by decide)) (by decide +kernel)
  have h285 : CorrectedBoundary 2107180 (-217) :=
    h.boundary 1451613240501753 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 2107180)
  have d := d.addTrial 1453 2 (by decide +kernel)
  have h :=
    h.step 2111276 2111508253359092922 4004504718887736 7281385419951 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 2112781 2112906314003497611 1398060644404689 0 (.zero (by decide)) (by decide +kernel)
  have h286 : CorrectedBoundary 2112781 (-86) :=
    h.boundary 1453541193086732 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2116878 2117144580231256615 4238266227759004 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2118387 2118732252912772233 1587672681515618 0 (.zero (by decide)) (by decide +kernel)
  have h287 : CorrectedBoundary 2118387 (-237) :=
    h.boundary 1455468309514158 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2122484 2122621681368231683 3889428455459450 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2124410 2124544729348409531 1923047980177848 0 (.zero (by decide)) (by decide +kernel)
  have h288 : CorrectedBoundary 2124410 (-92) :=
    h.boundary 1457535934376920 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  exact
    ⟨h, h273, h274, h275, h276, h277, h278, h279, h280, h281, h282, h283, h284, h285, h286, h287,
      h288⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
