/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis4096

/-! # Packed theta tiles from 3793472 to 4055616 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 542 primes in (3793472, 3801664].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3793472 :
    ThetaTickBand 7 3793472 3801664 3790876791134995540 3799087435870234974 := by
  exact
    tick_tile 542 1947 (by decide)
      (packed_gain_4096 3793472 3801664 10 542 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 531 primes in (3801664, 3809856].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3801664 :
    ThetaTickBand 7 3801664 3809856 3799087435870234974 3807132590014146927 := by
  exact
    tick_tile 531 1949 (by decide)
      (packed_gain_4096 3801664 3809856 10 531 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 571 primes in (3809856, 3818048].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3809856 :
    ThetaTickBand 7 3809856 3818048 3807132590014146927 3815785011225888495 := by
  exact
    tick_tile 571 1951 (by decide)
      (packed_gain_4096 3809856 3818048 10 571 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 546 primes in (3818048, 3826240].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3818048 :
    ThetaTickBand 7 3818048 3826240 3815785011225888495 3824059777630711959 := by
  exact
    tick_tile 546 1953 (by decide)
      (packed_gain_4096 3818048 3826240 10 546 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 531 primes in (3826240, 3834432].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3826240 :
    ThetaTickBand 7 3826240 3834432 3824059777630711959 3832108353345355311 := by
  exact
    tick_tile 531 1956 (by decide)
      (packed_gain_4096 3826240 3834432 10 531 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 550 primes in (3834432, 3842624].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3834432 :
    ThetaTickBand 7 3834432 3842624 3832108353345355311 3840446095752157911 := by
  exact
    tick_tile 550 1958 (by decide)
      (packed_gain_4096 3834432 3842624 10 550 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 539 primes in (3842624, 3850816].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3842624 :
    ThetaTickBand 7 3842624 3850816 3840446095752157911 3848618233506840967 := by
  exact
    tick_tile 539 1960 (by decide)
      (packed_gain_4096 3842624 3850816 10 539 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 540 primes in (3850816, 3859008].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3850816 :
    ThetaTickBand 7 3850816 3859008 3848618233506840967 3856806682748903287 := by
  exact
    tick_tile 540 1962 (by decide)
      (packed_gain_4096 3850816 3859008 10 540 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 528 primes in (3859008, 3867200].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3859008 :
    ThetaTickBand 7 3859008 3867200 3856806682748903287 3864814288270006519 := by
  exact
    tick_tile 528 1964 (by decide)
      (packed_gain_4096 3859008 3867200 10 528 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 538 primes in (3867200, 3875392].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3867200 :
    ThetaTickBand 7 3867200 3875392 3864814288270006519 3872974694483439561 := by
  exact
    tick_tile 538 1966 (by decide)
      (packed_gain_4096 3867200 3875392 10 538 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 541 primes in (3875392, 3883584].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3875392 :
    ThetaTickBand 7 3875392 3883584 3872974694483439561 3881181749622255283 := by
  exact
    tick_tile 541 1968 (by decide)
      (packed_gain_4096 3875392 3883584 10 541 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 538 primes in (3883584, 3891776].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3883584 :
    ThetaTickBand 7 3883584 3891776 3881181749622255283 3889344430327320119 := by
  exact
    tick_tile 538 1970 (by decide)
      (packed_gain_4096 3883584 3891776 10 538 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 555 primes in (3891776, 3899968].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3891776 :
    ThetaTickBand 7 3891776 3899968 3889344430327320119 3897766209049139369 := by
  exact
    tick_tile 555 1972 (by decide)
      (packed_gain_4096 3891776 3899968 10 555 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 532 primes in (3899968, 3908160].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3899968 :
    ThetaTickBand 7 3899968 3908160 3897766209049139369 3905840095714094669 := by
  exact
    tick_tile 532 1974 (by decide)
      (packed_gain_4096 3899968 3908160 10 532 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 542 primes in (3908160, 3916352].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3908160 :
    ThetaTickBand 7 3908160 3916352 3905840095714094669 3914066884352186143 := by
  exact
    tick_tile 542 1976 (by decide)
      (packed_gain_4096 3908160 3916352 10 542 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 543 primes in (3916352, 3924544].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3916352 :
    ThetaTickBand 7 3916352 3924544 3914066884352186143 3922309988414093074 := by
  exact
    tick_tile 543 1978 (by decide)
      (packed_gain_4096 3916352 3924544 10 543 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 546 primes in (3924544, 3932736].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3924544 :
    ThetaTickBand 7 3924544 3932736 3922309988414093074 3930599775164502238 := by
  exact
    tick_tile 546 1981 (by decide)
      (packed_gain_4096 3924544 3932736 10 546 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 544 primes in (3932736, 3940928].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3932736 :
    ThetaTickBand 7 3932736 3940928 3930599775164502238 3938860331347597246 := by
  exact
    tick_tile 544 1983 (by decide)
      (packed_gain_4096 3932736 3940928 10 544 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 553 primes in (3940928, 3949120].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3940928 :
    ThetaTickBand 7 3940928 3949120 3938860331347597246 3947258701858499471 := by
  exact
    tick_tile 553 1985 (by decide)
      (packed_gain_4096 3940928 3949120 10 553 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 525 primes in (3949120, 3957312].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3949120 :
    ThetaTickBand 7 3949120 3957312 3947258701858499471 3955232928591296621 := by
  exact
    tick_tile 525 1987 (by decide)
      (packed_gain_4096 3949120 3957312 10 525 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 521 primes in (3957312, 3965504].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3957312 :
    ThetaTickBand 7 3957312 3965504 3955232928591296621 3963147478915349730 := by
  exact
    tick_tile 521 1989 (by decide)
      (packed_gain_4096 3957312 3965504 10 521 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 535 primes in (3965504, 3973696].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3965504 :
    ThetaTickBand 7 3965504 3973696 3963147478915349730 3971275810588989755 := by
  exact
    tick_tile 535 1991 (by decide)
      (packed_gain_4096 3965504 3973696 10 535 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 552 primes in (3973696, 3981888].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3973696 :
    ThetaTickBand 7 3973696 3981888 3971275810588989755 3979663564749281099 := by
  exact
    tick_tile 552 1993 (by decide)
      (packed_gain_4096 3973696 3981888 10 552 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 512 primes in (3981888, 3990080].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3981888 :
    ThetaTickBand 7 3981888 3990080 3979663564749281099 3987444564925282123 := by
  exact
    tick_tile 512 1995 (by decide)
      (packed_gain_4096 3981888 3990080 10 512 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 519 primes in (3990080, 3998272].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3990080 :
    ThetaTickBand 7 3990080 3998272 3987444564925282123 3995333012412751099 := by
  exact
    tick_tile 519 1997 (by decide)
      (packed_gain_4096 3990080 3998272 10 519 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 536 primes in (3998272, 4006464].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3998272 :
    ThetaTickBand 7 3998272 4006464 3995333012412751099 4003480948247338627 := by
  exact
    tick_tile 536 1999 (by decide)
      (packed_gain_4096 3998272 4006464 10 536 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 544 primes in (4006464, 4014656].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4006464 :
    ThetaTickBand 7 4006464 4014656 4003480948247338627 4011751608515847203 := by
  exact
    tick_tile 544 2001 (by decide)
      (packed_gain_4096 4006464 4014656 10 544 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 544 primes in (4014656, 4022848].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4014656 :
    ThetaTickBand 7 4014656 4022848 4011751608515847203 4020023379951338883 := by
  exact
    tick_tile 544 2003 (by decide)
      (packed_gain_4096 4014656 4022848 10 544 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 547 primes in (4022848, 4031040].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4022848 :
    ThetaTickBand 7 4022848 4031040 4020023379951338883 4028341882771235970 := by
  exact
    tick_tile 547 2005 (by decide)
      (packed_gain_4096 4022848 4031040 10 547 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 565 primes in (4031040, 4039232].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4031040 :
    ThetaTickBand 7 4031040 4039232 4028341882771235970 4036935269917928425 := by
  exact
    tick_tile 565 2007 (by decide)
      (packed_gain_4096 4031040 4039232 10 565 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 555 primes in (4039232, 4047424].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4039232 :
    ThetaTickBand 7 4039232 4047424 4036935269917928425 4045377688360756285 := by
  exact
    tick_tile 555 2009 (by decide)
      (packed_gain_4096 4039232 4047424 10 555 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 524 primes in (4047424, 4055616].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4047424 :
    ThetaTickBand 7 4047424 4055616 4045377688360756285 4053349609809825077 := by
  exact
    tick_tile 524 2011 (by decide)
      (packed_gain_4096 4047424 4055616 10 524 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [3793472, 4055616] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window3793472 :
    ThetaTickBand 7 3793472 4055616 3790876791134995540 4053349609809825077 := by
  have hllll := tick_join cell3793472 cell3801664
  have hlllr := tick_join cell3809856 cell3818048
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell3826240 cell3834432
  have hllrr := tick_join cell3842624 cell3850816
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell3859008 cell3867200
  have hlrlr := tick_join cell3875392 cell3883584
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell3891776 cell3899968
  have hlrrr := tick_join cell3908160 cell3916352
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell3924544 cell3932736
  have hrllr := tick_join cell3940928 cell3949120
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell3957312 cell3965504
  have hrlrr := tick_join cell3973696 cell3981888
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell3990080 cell3998272
  have hrrlr := tick_join cell4006464 cell4014656
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell4022848 cell4031040
  have hrrrr := tick_join cell4039232 cell4047424
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
