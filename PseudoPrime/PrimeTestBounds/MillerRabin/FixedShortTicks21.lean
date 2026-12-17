/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBoundary
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.WeightedTheta

/-! # Corrected psi boundaries 321 through 336 -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Starting with a lower tick at 2331929, the weighted sieve and higher powers
give a lower tick at 2442434 and the corrected bounds at cutoffs 321 through 336.
Each signed root comparison covers the entire interval up to the next integer. -/
theorem fixedShort_ticks_21 (h : PsiTick 2331929 2331689594491100944) :
    PsiTick 2442434 2441911387976275610 ∧
      CorrectedBoundary 2337692 23 ∧
      CorrectedBoundary 2343870 83 ∧
      CorrectedBoundary 2350157 256 ∧
      CorrectedBoundary 2356364 304 ∧
      CorrectedBoundary 2362672 264 ∧
      CorrectedBoundary 2369208 115 ∧
      CorrectedBoundary 2376135 266 ∧
      CorrectedBoundary 2382973 115 ∧
      CorrectedBoundary 2390178 26 ∧
      CorrectedBoundary 2397641 141 ∧
      CorrectedBoundary 2405026 123 ∧
      CorrectedBoundary 2412521 289 ∧
      CorrectedBoundary 2419820 115 ∧
      CorrectedBoundary 2427433 160 ∧
      CorrectedBoundary 2434998 245 ∧ CorrectedBoundary 2442434 335 := by
  have h :=
    h.step 2336026 2335941885998081054 4252291506980110 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2337692 2337657610454432953 1715724456351899 0 (.zero (by decide)) (by decide +kernel)
  have h321 : CorrectedBoundary 2337692 23 :=
    h.boundary 1528951274566982 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2341788 2341617314474303586 3959704019870633 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2343870 2343744007149776002 2126692675472416 0 (.zero (by decide)) (by decide +kernel)
  have h322 : CorrectedBoundary 2343870 83 :=
    h.boundary 1530970280573728 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 2343870)
  have d := d.addTrial 1531 2 (by decide +kernel)
  have h :=
    h.step 2347966 2347667747883903293 3916407059634576 7333674492715 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 2350157 2349765487814714557 2097739930811264 0 (.zero (by decide)) (by decide +kernel)
  have h323 : CorrectedBoundary 2350157 256 :=
    h.boundary 1533022178574073 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2354254 2353917339976803957 4151852162089400 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2356364 2355898082341721203 1980742364917246 0 (.zero (by decide)) (by decide +kernel)
  have h324 : CorrectedBoundary 2356364 304 :=
    h.boundary 1535045276205232 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2360460 2360153392879855161 4255310538133958 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2362672 2362266568805757483 2113175925902322 0 (.zero (by decide)) (by decide +kernel)
  have h325 : CorrectedBoundary 2362672 264 :=
    h.boundary 1537098565479780 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2366768 2366596029942371262 4329461136613779 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2369208 2369032503546539243 2436473604167981 0 (.zero (by decide)) (by decide +kernel)
  have h326 : CorrectedBoundary 2369208 115 :=
    h.boundary 1539223180698627 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2373304 2373216005876864005 4183502330324762 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2376135 2375726355903970915 2510350027106910 0 (.zero (by decide)) (by decide +kernel)
  have h327 : CorrectedBoundary 2376135 266 :=
    h.boundary 1541471699383417 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2380232 2379749173725592961 4022817821622046 0 (.zero (by decide)) (by decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 2380232)
  have d := d.addTrial 1543 2 (by decide +kernel)
  have h :=
    h.step 2382973 2382795952458783239 3039437249369368 7341483820910 (d.extend (by decide))
      (by decide +kernel)
  have h328 : CorrectedBoundary 2382973 115 :=
    h.boundary 1543688116168547 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2387070 2386804888961313056 4008936502529817 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2390178 2390138663964870383 3333775003557327 0 (.zero (by decide)) (by decide +kernel)
  have h329 : CorrectedBoundary 2390178 26 :=
    h.boundary 1546020051616407 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2394274 2394119040342930268 3980376378059885 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2397641 2397424141659955160 3305101317024892 0 (.zero (by decide)) (by decide +kernel)
  have h330 : CorrectedBoundary 2397641 141 :=
    h.boundary 1548431787325486 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 2397641)
  have d := d.addTrial 1549 2 (by decide +kernel)
  have h :=
    h.step 2401738 2401588988288810792 4157501264216037 7345364639595 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 2405026 2404836007722014115 3247019433203323 0 (.zero (by decide)) (by decide +kernel)
  have h331 : CorrectedBoundary 2405026 123 :=
    h.boundary 1550814624640869 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2409122 2408729888032424841 3893880310410726 0 (.zero (by decide)) (by decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 2409122)
  have d := d.addTrial 1553 2 (by decide +kernel)
  have h :=
    h.step 2412521 2412073104055405224 3335868079605436 7347943374947 (d.extend (by decide))
      (by decide +kernel)
  have h332 : CorrectedBoundary 2412521 289 :=
    h.boundary 1553229216825385 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2416618 2416335237648757884 4262133593352660 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2419820 2419642408279994693 3307170631236809 0 (.zero (by decide)) (by decide +kernel)
  have h333 : CorrectedBoundary 2419820 115 :=
    h.boundary 1555577063343375 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2423916 2423743720846165191 4101312566170498 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2427433 2427183902919572807 3440182073407616 0 (.zero (by decide)) (by decide +kernel)
  have h334 : CorrectedBoundary 2427433 160 :=
    h.boundary 1558022143616707 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 2427433)
  have d := d.addTrial 1559 2 (by decide +kernel)
  have h :=
    h.step 2431530 2431234629879738158 4043375161403034 7351798762317 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 2434998 2434616725177349074 3382095297610916 0 (.zero (by decide)) (by decide +kernel)
  have h335 : CorrectedBoundary 2434998 245 :=
    h.boundary 1560448012591255 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2439094 2438528593205325110 3911868027976036 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2442434 2441911387976275610 3382794770950500 0 (.zero (by decide)) (by decide +kernel)
  have h336 : CorrectedBoundary 2442434 335 :=
    h.boundary 1562828845395425 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  exact
    ⟨h, h321, h322, h323, h324, h325, h326, h327, h328, h329, h330, h331, h332, h333, h334, h335,
      h336⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
