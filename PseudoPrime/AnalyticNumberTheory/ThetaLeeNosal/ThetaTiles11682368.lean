/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis4096

/-! # Packed theta tiles from 11682368 to 12206656 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 1022 primes in (11682368, 11698752].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell11682368 :
    ThetaTickBand 8 11682368 11698752 11678301782996560124 11694933392545397148 := by
  exact
    tick_tile 1022 3417 (by decide)
      (packed_gain_4096 11682368 11698752 11 1022 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1008 primes in (11698752, 11715136].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell11698752 :
    ThetaTickBand 8 11698752 11715136 11694933392545397148 11711338584251711244 := by
  exact
    tick_tile 1008 3420 (by decide)
      (packed_gain_4096 11698752 11715136 11 1008 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 996 primes in (11715136, 11731520].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell11715136 :
    ThetaTickBand 8 11715136 11731520 11711338584251711244 11727549869657822280 := by
  exact
    tick_tile 996 3422 (by decide)
      (packed_gain_4096 11715136 11731520 11 996 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1013 primes in (11731520, 11747904].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell11731520 :
    ThetaTickBand 8 11731520 11747904 11727549869657822280 11744039269053928282 := by
  exact
    tick_tile 1013 3425 (by decide)
      (packed_gain_4096 11731520 11747904 11 1013 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1004 primes in (11747904, 11764288].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell11747904 :
    ThetaTickBand 8 11747904 11764288 11744039269053928282 11760383569099804786 := by
  exact
    tick_tile 1004 3427 (by decide)
      (packed_gain_4096 11747904 11764288 11 1004 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 986 primes in (11764288, 11780672].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell11764288 :
    ThetaTickBand 8 11764288 11780672 11760383569099804786 11776436217486808088 := by
  exact
    tick_tile 986 3429 (by decide)
      (packed_gain_4096 11764288 11780672 11 986 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1025 primes in (11780672, 11797056].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell11780672 :
    ThetaTickBand 8 11780672 11797056 11776436217486808088 11793125234260917513 := by
  exact
    tick_tile 1025 3432 (by decide)
      (packed_gain_4096 11780672 11797056 11 1025 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1016 primes in (11797056, 11813440].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell11797056 :
    ThetaTickBand 8 11797056 11813440 11793125234260917513 11809669128596744657 := by
  exact
    tick_tile 1016 3434 (by decide)
      (packed_gain_4096 11797056 11813440 11 1016 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1019 primes in (11813440, 11829824].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell11813440 :
    ThetaTickBand 8 11813440 11829824 11809669128596744657 11826263287240112832 := by
  exact
    tick_tile 1019 3437 (by decide)
      (packed_gain_4096 11813440 11829824 11 1019 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 953 primes in (11829824, 11846208].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell11829824 :
    ThetaTickBand 8 11829824 11846208 11826263287240112832 11841783973276500519 := by
  exact
    tick_tile 953 3439 (by decide)
      (packed_gain_4096 11829824 11846208 11 953 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1025 primes in (11846208, 11862592].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell11846208 :
    ThetaTickBand 8 11846208 11862592 11841783973276500519 11858478679584656019 := by
  exact
    tick_tile 1025 3441 (by decide)
      (packed_gain_4096 11846208 11862592 11 1025 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1018 primes in (11862592, 11878976].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell11862592 :
    ThetaTickBand 8 11862592 11878976 11858478679584656019 11875060780211146101 := by
  exact
    tick_tile 1018 3444 (by decide)
      (packed_gain_4096 11862592 11878976 11 1018 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 996 primes in (11878976, 11895360].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell11878976 :
    ThetaTickBand 8 11878976 11895360 11875060780211146101 11891285899648373241 := by
  exact
    tick_tile 996 3446 (by decide)
      (packed_gain_4096 11878976 11895360 11 996 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1014 primes in (11895360, 11911744].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell11895360 :
    ThetaTickBand 8 11895360 11911744 11891285899648373241 11907805641642135807 := by
  exact
    tick_tile 1014 3448 (by decide)
      (packed_gain_4096 11895360 11911744 11 1014 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1035 primes in (11911744, 11928128].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell11911744 :
    ThetaTickBand 8 11911744 11928128 11907805641642135807 11924668932922467942 := by
  exact
    tick_tile 1035 3451 (by decide)
      (packed_gain_4096 11911744 11928128 11 1035 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 998 primes in (11928128, 11944512].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell11928128 :
    ThetaTickBand 8 11928128 11944512 11924668932922467942 11940930753510595060 := by
  exact
    tick_tile 998 3453 (by decide)
      (packed_gain_4096 11928128 11944512 11 998 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1027 primes in (11944512, 11960896].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell11944512 :
    ThetaTickBand 8 11944512 11960896 11940930753510595060 11957666521451451076 := by
  exact
    tick_tile 1027 3456 (by decide)
      (packed_gain_4096 11944512 11960896 11 1027 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 986 primes in (11960896, 11977280].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell11960896 :
    ThetaTickBand 8 11960896 11977280 11957666521451451076 11973735513645737994 := by
  exact
    tick_tile 986 3458 (by decide)
      (packed_gain_4096 11960896 11977280 11 986 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1011 primes in (11977280, 11993664].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell11977280 :
    ThetaTickBand 8 11977280 11993664 11973735513645737994 11990213318268869349 := by
  exact
    tick_tile 1011 3460 (by decide)
      (packed_gain_4096 11977280 11993664 11 1011 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 979 primes in (11993664, 12010048].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell11993664 :
    ThetaTickBand 8 11993664 12010048 11990213318268869349 12006170908161458914 := by
  exact
    tick_tile 979 3463 (by decide)
      (packed_gain_4096 11993664 12010048 11 979 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1004 primes in (12010048, 12026432].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell12010048 :
    ThetaTickBand 8 12010048 12026432 12006170908161458914 12022537365409568526 := by
  exact
    tick_tile 1004 3465 (by decide)
      (packed_gain_4096 12010048 12026432 11 1004 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1009 primes in (12026432, 12042816].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell12026432 :
    ThetaTickBand 8 12026432 12042816 12022537365409568526 12038986703963293548 := by
  exact
    tick_tile 1009 3467 (by decide)
      (packed_gain_4096 12026432 12042816 11 1009 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1015 primes in (12042816, 12059200].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell12042816 :
    ThetaTickBand 8 12042816 12059200 12038986703963293548 12055535239470278813 := by
  exact
    tick_tile 1015 3470 (by decide)
      (packed_gain_4096 12042816 12059200 11 1015 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1008 primes in (12059200, 12075584].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell12059200 :
    ThetaTickBand 8 12059200 12075584 12055535239470278813 12071971020589624205 := by
  exact
    tick_tile 1008 3472 (by decide)
      (packed_gain_4096 12059200 12075584 11 1008 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 985 primes in (12075584, 12091968].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell12075584 :
    ThetaTickBand 8 12075584 12091968 12071971020589624205 12088033116267601595 := by
  exact
    tick_tile 985 3474 (by decide)
      (packed_gain_4096 12075584 12091968 11 985 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 996 primes in (12091968, 12108352].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell12091968 :
    ThetaTickBand 8 12091968 12108352 12088033116267601595 12104275936041120815 := by
  exact
    tick_tile 996 3477 (by decide)
      (packed_gain_4096 12091968 12108352 11 996 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1007 primes in (12108352, 12124736].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell12108352 :
    ThetaTickBand 8 12108352 12124736 12104275936041120815 12120699507880162249 := by
  exact
    tick_tile 1007 3479 (by decide)
      (packed_gain_4096 12108352 12124736 11 1007 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1002 primes in (12124736, 12141120].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell12124736 :
    ThetaTickBand 8 12124736 12141120 12120699507880162249 12137042887563120499 := by
  exact
    tick_tile 1002 3482 (by decide)
      (packed_gain_4096 12124736 12141120 11 1002 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1016 primes in (12141120, 12157504].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell12141120 :
    ThetaTickBand 8 12141120 12157504 12137042887563120499 12153615989789096643 := by
  exact
    tick_tile 1016 3484 (by decide)
      (packed_gain_4096 12141120 12157504 11 1016 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1002 primes in (12157504, 12173888].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell12157504 :
    ThetaTickBand 8 12157504 12173888 12153615989789096643 12169962073670621823 := by
  exact
    tick_tile 1002 3486 (by decide)
      (packed_gain_4096 12157504 12173888 11 1002 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 990 primes in (12173888, 12190272].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell12173888 :
    ThetaTickBand 8 12173888 12190272 12169962073670621823 12186113729233623903 := by
  exact
    tick_tile 990 3489 (by decide)
      (packed_gain_4096 12173888 12190272 11 990 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 982 primes in (12190272, 12206656].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell12190272 :
    ThetaTickBand 8 12190272 12206656 12186113729233623903 12202136186947044801 := by
  exact
    tick_tile 982 3491 (by decide)
      (packed_gain_4096 12190272 12206656 11 982 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [11682368, 12206656] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window11682368 :
    ThetaTickBand 8 11682368 12206656 11678301782996560124 12202136186947044801 := by
  have hllll := tick_join cell11682368 cell11698752
  have hlllr := tick_join cell11715136 cell11731520
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell11747904 cell11764288
  have hllrr := tick_join cell11780672 cell11797056
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell11813440 cell11829824
  have hlrlr := tick_join cell11846208 cell11862592
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell11878976 cell11895360
  have hlrrr := tick_join cell11911744 cell11928128
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell11944512 cell11960896
  have hrllr := tick_join cell11977280 cell11993664
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell12010048 cell12026432
  have hrlrr := tick_join cell12042816 cell12059200
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell12075584 cell12091968
  have hrrlr := tick_join cell12108352 cell12124736
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell12141120 cell12157504
  have hrrrr := tick_join cell12173888 cell12190272
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
