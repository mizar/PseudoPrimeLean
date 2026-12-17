/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBoundary
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.WeightedTheta

/-! # Corrected psi boundaries 257 through 272 -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Starting with a lower tick at 1938543, the weighted sieve and higher powers
give a lower tick at 2038536 and the corrected bounds at cutoffs 257 through 272.
Each signed root comparison covers the entire interval up to the next integer. -/
theorem fixedShort_ticks_17 (h : PsiTick 1938543 1938705119090867102) :
    PsiTick 2038536 2038979329301109804 ∧
      CorrectedBoundary 1944372 (-276) ∧
      CorrectedBoundary 1950556 (-285) ∧
      CorrectedBoundary 1956873 (-285) ∧
      CorrectedBoundary 1963294 (-298) ∧
      CorrectedBoundary 1969821 (-36) ∧
      CorrectedBoundary 1976048 239 ∧
      CorrectedBoundary 1981937 117 ∧
      CorrectedBoundary 1988031 83 ∧
      CorrectedBoundary 1994191 70 ∧
      CorrectedBoundary 2000370 (-95) ∧
      CorrectedBoundary 2006767 (-86) ∧
      CorrectedBoundary 2013117 (-142) ∧
      CorrectedBoundary 2019495 (-261) ∧
      CorrectedBoundary 2025971 (-235) ∧
      CorrectedBoundary 2032322 (-211) ∧ CorrectedBoundary 2038536 (-310) := by
  have h :=
    h.step 1942640 1943005225934148977 4300106843281875 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1944372 1944757305365547369 1752079431398392 0 (.zero (by decide)) (by decide +kernel)
  have h257 : CorrectedBoundary 1944372 (-276) :=
    h.boundary 1394407759588278 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1948468 1948971417832863903 4214112467316534 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1950556 1950955600443013751 1984182610149848 0 (.zero (by decide)) (by decide +kernel)
  have h258 : CorrectedBoundary 1950556 (-285) :=
    h.boundary 1396623428129430 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 1950556)
  have d := d.addTrial 5 9 (by decide +kernel)
  have h :=
    h.step 1954652 1955128809311008161 4171599430081978 1609437912432 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 1956873 1957272778601725764 2143969290717603 0 (.zero (by decide)) (by decide +kernel)
  have h259 : CorrectedBoundary 1956873 (-285) :=
    h.boundary 1398883125925823 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 1956873)
  have d := d.addTrial 1399 2 (by decide +kernel)
  have h :=
    h.step 1960970 1961249712466719086 3969690353556117 7243511437205 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 1963294 1963712933796617290 2463221329898204 0 (.zero (by decide)) (by decide +kernel)
  have h260 : CorrectedBoundary 1963294 (-298) :=
    h.boundary 1401176291549354 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1967390 1967611065284207735 3898131487590445 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1969821 1969871945965926272 2260880681718537 0 (.zero (by decide)) (by decide +kernel)
  have h261 : CorrectedBoundary 1969821 (-36) :=
    h.boundary 1403503473454911 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1973918 1973843442233457693 3971496267531421 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1976048 1975713436854565270 1869994621107577 0 (.zero (by decide)) (by decide +kernel)
  have h262 : CorrectedBoundary 1976048 239 :=
    h.boundary 1405719744472560 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1980144 1979917749738578454 4204312884013184 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1981937 1981773636669157493 1855886930579039 0 (.zero (by decide)) (by decide +kernel)
  have h263 : CorrectedBoundary 1981937 117 :=
    h.boundary 1407812842674764 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 1981937)
  have d := d.addTrial 1409 2 (by decide +kernel)
  have h :=
    h.step 1986034 1985870047780147887 4089160475478625 7250635511769 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 1988031 1987914850218770005 2044802438622118 0 (.zero (by decide)) (by decide +kernel)
  have h264 : CorrectedBoundary 1988031 83 :=
    h.boundary 1409975531702589 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1992128 1992004889652642862 4090039433872857 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1994191 1994093641267475736 2088751614832874 0 (.zero (by decide)) (by decide +kernel)
  have h265 : CorrectedBoundary 1994191 70 :=
    h.boundary 1412158277247986 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1998288 1998402157219441516 4308515951965780 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2000370 2000505860881341692 2103703661900176 0 (.zero (by decide)) (by decide +kernel)
  have h266 : CorrectedBoundary 2000370 (-95) :=
    h.boundary 1414344724598640 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2004466 2004510581224185961 4004720342844269 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2006767 2006890456789377901 2379875565191940 0 (.zero (by decide)) (by decide +kernel)
  have h267 : CorrectedBoundary 2006767 (-86) :=
    h.boundary 1416604390788057 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2010864 2011084713488600157 4194256699222256 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2013117 2013319964466212021 2235250977611864 0 (.zero (by decide)) (by decide +kernel)
  have h268 : CorrectedBoundary 2013117 (-142) :=
    h.boundary 1418843895571321 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2017214 2017616750400694373 4296785934482352 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2019495 2019867007852414988 2250257451720615 0 (.zero (by decide)) (by decide +kernel)
  have h269 : CorrectedBoundary 2019495 (-261) :=
    h.boundary 1421089722712821 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2023592 2024048585238595569 4181577386180581 0 (.zero (by decide)) (by decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 2023592)
  have d := d.addTrial 1423 2 (by decide +kernel)
  have h :=
    h.step 2025971 2026306596986776455 2250751225982650 7260522198236 (d.extend (by decide))
      (by decide +kernel)
  have h270 : CorrectedBoundary 2025971 (-235) :=
    h.boundary 1423366432089784 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2030068 2030474574401414362 4167977414637907 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2032322 2032624145161711138 2149570760296776 0 (.zero (by decide)) (by decide +kernel)
  have h271 : CorrectedBoundary 2032322 (-211) :=
    h.boundary 1425595664976574 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 2032322)
  have d := d.addTrial 1427 2 (by decide +kernel)
  have h :=
    h.step 2036418 2036930994541729461 4299586051211745 7263328806578 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 2038536 2038979329301109804 2048334759380343 0 (.zero (by decide)) (by decide +kernel)
  have h272 : CorrectedBoundary 2038536 (-310) :=
    h.boundary 1427773441411487 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  exact
    ⟨h, h257, h258, h259, h260, h261, h262, h263, h264, h265, h266, h267, h268, h269, h270, h271,
      h272⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
