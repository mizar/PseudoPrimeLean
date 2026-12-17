/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBoundary
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.WeightedTheta

/-! # Corrected psi boundaries 289 through 304 -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Starting with a lower tick at 2124410, the weighted sieve and higher powers
give a lower tick at 2235216 and the corrected bounds at cutoffs 289 through 304.
Each signed root comparison covers the entire interval up to the next integer. -/
theorem fixedShort_ticks_19 (h : PsiTick 2124410 2124544729348409531) :
    PsiTick 2235216 2235295464398857598 ∧
      CorrectedBoundary 2130405 (-182) ∧
      CorrectedBoundary 2136709 (-146) ∧
      CorrectedBoundary 2143127 (-153) ∧
      CorrectedBoundary 2149711 (-216) ∧
      CorrectedBoundary 2156530 (-230) ∧
      CorrectedBoundary 2163498 (-410) ∧
      CorrectedBoundary 2170847 (-289) ∧
      CorrectedBoundary 2178112 (-319) ∧
      CorrectedBoundary 2185496 (-221) ∧
      CorrectedBoundary 2192789 (-235) ∧
      CorrectedBoundary 2200135 (-17) ∧
      CorrectedBoundary 2207169 (-109) ∧
      CorrectedBoundary 2214331 (-92) ∧
      CorrectedBoundary 2221439 84 ∧
      CorrectedBoundary 2228238 (-81) ∧ CorrectedBoundary 2235216 (-53) := by
  have h :=
    h.step 2128506 2128711745628220510 4167016279810979 0 (.zero (by decide)) (by decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 2128506)
  have d := d.addTrial 1459 2 (by decide +kernel)
  have h :=
    h.step 2130405 2130671593552660145 1952562418649313 7285505790322 (d.extend (by decide))
      (by decide +kernel)
  have h289 : CorrectedBoundary 2130405 (-182) :=
    h.boundary 1459591038613214 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2134502 2134649959172973111 3978365620312966 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2136709 2136923546633920715 2273587460947604 0 (.zero (by decide)) (by decide +kernel)
  have h290 : CorrectedBoundary 2136709 (-146) :=
    h.boundary 1461748952453875 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2140806 2140975597475842391 4052050841921676 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2143127 2143351683952764403 2376086476922012 0 (.zero (by decide)) (by decide +kernel)
  have h291 : CorrectedBoundary 2143127 (-153) :=
    h.boundary 1463942621826416 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2147224 2147564926496609453 4213242543845050 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2149711 2150028988952146694 2464062455537241 0 (.zero (by decide)) (by decide +kernel)
  have h292 : CorrectedBoundary 2149711 (-216) :=
    h.boundary 1466189619387616 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2153808 2154038985400416940 4009996448270246 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2156530 2156868158734526184 2829173334109244 0 (.zero (by decide)) (by decide +kernel)
  have h293 : CorrectedBoundary 2156530 (-230) :=
    h.boundary 1468513193675835 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2160626 2161243636994402777 4375478259876593 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2163498 2164102607499026040 2858970504623263 0 (.zero (by decide)) (by decide +kernel)
  have h294 : CorrectedBoundary 2163498 (-410) :=
    h.boundary 1470883747955630 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 2163498)
  have d := d.addTrial 1471 2 (by decide +kernel)
  have h :=
    h.step 2167594 2167932002135335714 3822100941861945 7293694447729 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 2170847 2171273083371049400 3341081235713686 0 (.zero (by decide)) (by decide +kernel)
  have h295 : CorrectedBoundary 2170847 (-289) :=
    h.boundary 1473379788106244 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2174944 2175329536434293439 4056453063244039 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2178112 2178583828430222533 3254291995929094 0 (.zero (by decide)) (by decide +kernel)
  have h296 : CorrectedBoundary 2178112 (-319) :=
    h.boundary 1475843148847465 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2182208 2182626613640529615 4042785210307082 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2185496 2185823274220610959 3196660580081344 0 (.zero (by decide)) (by decide +kernel)
  have h297 : CorrectedBoundary 2185496 (-221) :=
    h.boundary 1478342653108542 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2189592 2189998389344300997 4175115123690038 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2192789 2193137377884436489 3138988540135492 0 (.zero (by decide)) (by decide +kernel)
  have h298 : CorrectedBoundary 2192789 (-235) :=
    h.boundary 1480807212300103 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 2192789)
  have d := d.addTrial 1481 2 (by decide +kernel)
  have h :=
    h.step 2196886 2197320737687547494 4176059330372587 7300472738418 (d.extend (by decide))
      (by decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 2196886)
  have d := d.addTrial 1483 2 (by decide +kernel)
  have h :=
    h.step 2200135 2200161073986941699 2833034477190404 7301822203801 (d.extend (by decide))
      (by decide +kernel)
  have h299 : CorrectedBoundary 2200135 (-17) :=
    h.boundary 1483285542301280 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2204232 2204396511709632570 4235437722690871 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2207169 2207332432132390188 2935920422757618 0 (.zero (by decide)) (by decide +kernel)
  have h300 : CorrectedBoundary 2207169 (-109) :=
    h.boundary 1485654737817640 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 2207169)
  have d := d.addTrial 1487 2 (by decide +kernel)
  have h :=
    h.step 2211266 2211707572748609533 4367836100622940 7304515596405 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 2214331 2214468814536667355 2761241788057822 0 (.zero (by decide)) (by decide +kernel)
  have h301 : CorrectedBoundary 2214331 (-92) :=
    h.boundary 1488063170702105 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 2214331)
  have d := d.addTrial 1489 2 (by decide +kernel)
  have h :=
    h.step 2218428 2218479635870498937 4003515474307956 7305859523626 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 2221439 2221314554098264295 2834918227765358 0 (.zero (by decide)) (by decide +kernel)
  have h302 : CorrectedBoundary 2221439 84 :=
    h.boundary 1490449261129006 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 2225536 2225421250024763526 4106695926499231 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 2228238 2228359088415592498 2937838390828972 0 (.zero (by decide)) (by decide +kernel)
  have h303 : CorrectedBoundary 2228238 (-81) :=
    h.boundary 1492728709444553 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 2228238)
  have d := d.addTrial 1493 2 (by decide +kernel)
  have h :=
    h.step 2232334 2232386244455278211 4019847497845807 7308541839906 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 2235216 2235295464398857598 2909219943579387 0 (.zero (by decide)) (by decide +kernel)
  have h304 : CorrectedBoundary 2235216 (-53) :=
    h.boundary 1495064212667804 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  exact
    ⟨h, h289, h290, h291, h292, h293, h294, h295, h296, h297, h298, h299, h300, h301, h302, h303,
      h304⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
