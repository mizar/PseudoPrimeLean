/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBoundary
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.WeightedTheta

/-! # Corrected psi boundaries 241 through 256 -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Starting with a lower tick at 1862659, the weighted sieve and higher powers
give a lower tick at 1938543 and the corrected bounds at cutoffs 241 through 256.
Each signed root comparison covers the entire interval up to the next integer. -/
theorem fixedShort_ticks_16 (h : PsiTick 1862659 1862575314373264618) :
    PsiTick 1938543 1938705119090867102 ∧
      CorrectedBoundary 1867302 (-122) ∧
      CorrectedBoundary 1872047 (-90) ∧
      CorrectedBoundary 1876595 (-72) ∧
      CorrectedBoundary 1880960 (-92) ∧
      CorrectedBoundary 1885191 (-14) ∧
      CorrectedBoundary 1889154 (-54) ∧
      CorrectedBoundary 1893205 (-177) ∧
      CorrectedBoundary 1897612 (-125) ∧
      CorrectedBoundary 1902131 (-4) ∧
      CorrectedBoundary 1906659 60 ∧
      CorrectedBoundary 1911269 (-125) ∧
      CorrectedBoundary 1916312 (-191) ∧
      CorrectedBoundary 1921622 (-107) ∧
      CorrectedBoundary 1926981 (-187) ∧
      CorrectedBoundary 1932613 (-289) ∧ CorrectedBoundary 1938543 (-116) := by
  have h :=
    h.step 1866756 1866878024556728675 4302710183464057 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1867302 1867470058420784316 592033864055641 0 (.zero (by decide)) (by decide +kernel)
  have h241 : CorrectedBoundary 1867302 (-122) :=
    h.boundary 1366492956439952 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 1867302)
  have d := d.addTrial 1367 2 (by decide +kernel)
  have h :=
    h.step 1871398 1871448573514112045 3971294721140433 7220372187296 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 1872047 1872170691015113301 722117501001256 0 (.zero (by decide)) (by decide +kernel)
  have h242 : CorrectedBoundary 1872047 (-90) :=
    h.boundary 1368228051166910 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 1872047)
  have d := d.addTrial 37 4 (by decide +kernel)
  have h :=
    h.step 1876144 1876175192274090590 4000890341064650 3610917912639 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 1876595 1876695206140566627 520013866476037 0 (.zero (by decide)) (by decide +kernel)
  have h243 : CorrectedBoundary 1876595 (-72) :=
    h.boundary 1369889046601951 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1880692 1880711205905271401 4015999764704774 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1880960 1881086833850042661 375627944771260 0 (.zero (by decide)) (by decide +kernel)
  have h244 : CorrectedBoundary 1880960 (-92) :=
    h.boundary 1371481315950021 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1885056 1885117927883675574 4031094033632913 0 (.zero (by decide)) (by decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 1885056)
  have d := d.addTrial 1373 2 (by decide +kernel)
  have h :=
    h.step 1885191 1885211849681565851 86697047779937 7224750110340 (d.extend (by decide))
      (by decide +kernel)
  have h245 : CorrectedBoundary 1885191 (-14) :=
    h.boundary 1373022942270085 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1889154 1889229104231472281 4017254549906430 0 (.zero (by decide)) (by decide +kernel)
  have h246 : CorrectedBoundary 1889154 (-54) :=
    h.boundary 1374465350600007 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1893205 1893449289914114508 4220185682642227 0 (.zero (by decide)) (by decide +kernel)
  have h247 : CorrectedBoundary 1893205 (-177) :=
    h.boundary 1375938225357520 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1897302 1897554470519490167 4105180605375659 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1897612 1897785766984963372 231296465473205 0 (.zero (by decide)) (by decide +kernel)
  have h248 : CorrectedBoundary 1897612 (-125) :=
    h.boundary 1377538747186445 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1901708 1901689194036676303 3903427051712931 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1902131 1902137403436011768 448209399335465 0 (.zero (by decide)) (by decide +kernel)
  have h249 : CorrectedBoundary 1902131 (-4) :=
    h.boundary 1379178016066092 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1906228 1906099316224243963 3961912788232195 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1906659 1906576520836786565 477204612542602 0 (.zero (by decide)) (by decide +kernel)
  have h250 : CorrectedBoundary 1906659 60 :=
    h.boundary 1380818235684914 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 1906659)
  have d := d.addTrial 1381 2 (by decide +kernel)
  have h :=
    h.step 1910756 1910806632027760966 4222880627836952 7230563137449 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 1911269 1911443010429218255 636378401457289 0 (.zero (by decide)) (by decide +kernel)
  have h251 : CorrectedBoundary 1911269 (-125) :=
    h.boundary 1382486889630423 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1915366 1915536423889136608 4093413459918353 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1916312 1916577951124141657 1041527235005049 0 (.zero (by decide)) (by decide +kernel)
  have h252 : CorrectedBoundary 1916312 (-191) :=
    h.boundary 1384309575203466 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1920408 1920570828765223707 3992877641082050 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1921622 1921771701033309409 1200872268085702 0 (.zero (by decide)) (by decide +kernel)
  have h253 : CorrectedBoundary 1921622 (-107) :=
    h.boundary 1386226172022445 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1925718 1925808758008236735 4037056974927326 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1926981 1927241400079536489 1432642071299754 0 (.zero (by decide)) (by decide +kernel)
  have h254 : CorrectedBoundary 1926981 (-187) :=
    h.boundary 1388157772012966 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1931078 1931423948396180458 4182548316643969 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1932613 1933016084499014912 1592136102834454 0 (.zero (by decide)) (by decide +kernel)
  have h255 : CorrectedBoundary 1932613 (-289) :=
    h.boundary 1390184879791174 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1936710 1936924453970156548 3908369471141636 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1938543 1938705119090867102 1780665120710554 0 (.zero (by decide)) (by decide +kernel)
  have h256 : CorrectedBoundary 1938543 (-116) :=
    h.boundary 1392316056073477 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  exact
    ⟨h, h241, h242, h243, h244, h245, h246, h247, h248, h249, h250, h251, h252, h253, h254, h255,
      h256⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
