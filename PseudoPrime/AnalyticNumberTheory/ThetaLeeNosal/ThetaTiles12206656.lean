/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis4096

/-! # Packed theta tiles from 12206656 to 12730944 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 1036 primes in (12206656, 12223040].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell12206656 :
    ThetaTickBand 8 12206656 12223040 12202136186947044801 12219041107958328589 := by
  exact
    tick_tile 1036 3493 (by decide)
      (packed_gain_4096 12206656 12223040 11 1036 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1007 primes in (12223040, 12239424].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell12223040 :
    ThetaTickBand 8 12223040 12239424 12219041107958328589 12235474172202119700 := by
  exact
    tick_tile 1007 3496 (by decide)
      (packed_gain_4096 12223040 12239424 11 1007 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 984 primes in (12239424, 12255808].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell12239424 :
    ThetaTickBand 8 12239424 12255808 12235474172202119700 12251533221119554740 := by
  exact
    tick_tile 984 3498 (by decide)
      (packed_gain_4096 12239424 12255808 11 984 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1016 primes in (12255808, 12272192].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell12255808 :
    ThetaTickBand 8 12255808 12272192 12251533221119554740 12268115874329789812 := by
  exact
    tick_tile 1016 3500 (by decide)
      (packed_gain_4096 12255808 12272192 11 1016 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1002 primes in (12272192, 12288576].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell12272192 :
    ThetaTickBand 8 12272192 12288576 12268115874329789812 12284471364639300352 := by
  exact
    tick_tile 1002 3503 (by decide)
      (packed_gain_4096 12272192 12288576 11 1002 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1019 primes in (12288576, 12304960].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell12288576 :
    ThetaTickBand 8 12288576 12304960 12284471364639300352 12301105702356851957 := by
  exact
    tick_tile 1019 3505 (by decide)
      (packed_gain_4096 12288576 12304960 11 1019 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1037 primes in (12304960, 12321344].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell12304960 :
    ThetaTickBand 8 12304960 12321344 12301105702356851957 12318035256426230762 := by
  exact
    tick_tile 1037 3507 (by decide)
      (packed_gain_4096 12304960 12321344 11 1037 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 974 primes in (12321344, 12337728].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell12321344 :
    ThetaTickBand 8 12321344 12337728 12318035256426230762 12333937602093610606 := by
  exact
    tick_tile 974 3510 (by decide)
      (packed_gain_4096 12321344 12337728 11 974 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 988 primes in (12337728, 12354112].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell12337728 :
    ThetaTickBand 8 12337728 12354112 12333937602093610606 12350069836466212746 := by
  exact
    tick_tile 988 3512 (by decide)
      (packed_gain_4096 12337728 12354112 11 988 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1064 primes in (12354112, 12370496].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell12354112 :
    ThetaTickBand 8 12354112 12370496 12350069836466212746 12367444423949608826 := by
  exact
    tick_tile 1064 3514 (by decide)
      (packed_gain_4096 12354112 12370496 11 1064 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 993 primes in (12370496, 12386880].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell12370496 :
    ThetaTickBand 8 12370496 12386880 12367444423949608826 12383660932994578919 := by
  exact
    tick_tile 993 3517 (by decide)
      (packed_gain_4096 12370496 12386880 11 993 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1002 primes in (12386880, 12403264].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell12386880 :
    ThetaTickBand 8 12386880 12403264 12383660932994578919 12400025745645886115 := by
  exact
    tick_tile 1002 3519 (by decide)
      (packed_gain_4096 12386880 12403264 11 1002 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1021 primes in (12403264, 12419648].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell12403264 :
    ThetaTickBand 8 12403264 12419648 12400025745645886115 12416702218640611475 := by
  exact
    tick_tile 1021 3521 (by decide)
      (packed_gain_4096 12403264 12419648 11 1021 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 999 primes in (12419648, 12436032].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell12419648 :
    ThetaTickBand 8 12419648 12436032 12416702218640611475 12433020673971879086 := by
  exact
    tick_tile 999 3524 (by decide)
      (packed_gain_4096 12419648 12436032 11 999 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1006 primes in (12436032, 12452416].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell12436032 :
    ThetaTickBand 8 12436032 12452416 12433020673971879086 12449454798974275784 := by
  exact
    tick_tile 1006 3526 (by decide)
      (packed_gain_4096 12436032 12452416 11 1006 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 990 primes in (12452416, 12468800].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell12452416 :
    ThetaTickBand 8 12452416 12468800 12449454798974275784 12465628849540971344 := by
  exact
    tick_tile 990 3528 (by decide)
      (packed_gain_4096 12452416 12468800 11 990 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1012 primes in (12468800, 12485184].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell12468800 :
    ThetaTickBand 8 12468800 12485184 12465628849540971344 12482163653924150184 := by
  exact
    tick_tile 1012 3531 (by decide)
      (packed_gain_4096 12468800 12485184 11 1012 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 954 primes in (12485184, 12501568].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell12485184 :
    ThetaTickBand 8 12485184 12501568 12482163653924150184 12497752063947103932 := by
  exact
    tick_tile 954 3533 (by decide)
      (packed_gain_4096 12485184 12501568 11 954 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1021 primes in (12501568, 12517952].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell12501568 :
    ThetaTickBand 8 12501568 12517952 12497752063947103932 12514436596175066852 := by
  exact
    tick_tile 1021 3535 (by decide)
      (packed_gain_4096 12501568 12517952 11 1021 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1009 primes in (12517952, 12534336].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell12517952 :
    ThetaTickBand 8 12517952 12534336 12514436596175066852 12530926353213646548 := by
  exact
    tick_tile 1009 3538 (by decide)
      (packed_gain_4096 12517952 12534336 11 1009 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 983 primes in (12534336, 12550720].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell12534336 :
    ThetaTickBand 8 12534336 12550720 12530926353213646548 12546992486146035770 := by
  exact
    tick_tile 983 3540 (by decide)
      (packed_gain_4096 12534336 12550720 11 983 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 990 primes in (12550720, 12567104].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell12550720 :
    ThetaTickBand 8 12550720 12567104 12546992486146035770 12563174319736673870 := by
  exact
    tick_tile 990 3542 (by decide)
      (packed_gain_4096 12550720 12567104 11 990 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1001 primes in (12567104, 12583488].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell12567104 :
    ThetaTickBand 8 12567104 12583488 12563174319736673870 12579537256866625282 := by
  exact
    tick_tile 1001 3545 (by decide)
      (packed_gain_4096 12567104 12583488 11 1001 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1011 primes in (12583488, 12599872].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell12583488 :
    ThetaTickBand 8 12583488 12599872 12579537256866625282 12596064979759308406 := by
  exact
    tick_tile 1011 3547 (by decide)
      (packed_gain_4096 12583488 12599872 11 1011 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1013 primes in (12599872, 12616256].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell12599872 :
    ThetaTickBand 8 12599872 12616256 12596064979759308406 12612626716535370332 := by
  exact
    tick_tile 1013 3549 (by decide)
      (packed_gain_4096 12599872 12616256 11 1013 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1015 primes in (12616256, 12632640].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell12616256 :
    ThetaTickBand 8 12616256 12632640 12612626716535370332 12629222470678662817 := by
  exact
    tick_tile 1015 3551 (by decide)
      (packed_gain_4096 12616256 12632640 11 1015 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 999 primes in (12632640, 12649024].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell12632640 :
    ThetaTickBand 8 12632640 12649024 12629222470678662817 12645557913362259742 := by
  exact
    tick_tile 999 3554 (by decide)
      (packed_gain_4096 12632640 12649024 11 999 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 981 primes in (12649024, 12665408].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell12649024 :
    ThetaTickBand 8 12649024 12665408 12645557913362259742 12661600295209301953 := by
  exact
    tick_tile 981 3556 (by decide)
      (packed_gain_4096 12649024 12665408 11 981 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1019 primes in (12665408, 12681792].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell12665408 :
    ThetaTickBand 8 12665408 12681792 12661600295209301953 12678265413485748088 := by
  exact
    tick_tile 1019 3558 (by decide)
      (packed_gain_4096 12665408 12681792 11 1019 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 991 primes in (12681792, 12698176].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell12681792 :
    ThetaTickBand 8 12681792 12698176 12678265413485748088 12694473890047876386 := by
  exact
    tick_tile 991 3561 (by decide)
      (packed_gain_4096 12681792 12698176 11 991 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1014 primes in (12698176, 12714560].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell12698176 :
    ThetaTickBand 8 12698176 12714560 12694473890047876386 12711059856273750366 := by
  exact
    tick_tile 1014 3563 (by decide)
      (packed_gain_4096 12698176 12714560 11 1014 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1006 primes in (12714560, 12730944].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell12714560 :
    ThetaTickBand 8 12714560 12730944 12711059856273750366 12727516263794227212 := by
  exact
    tick_tile 1006 3565 (by decide)
      (packed_gain_4096 12714560 12730944 11 1006 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [12206656, 12730944] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window12206656 :
    ThetaTickBand 8 12206656 12730944 12202136186947044801 12727516263794227212 := by
  have hllll := tick_join cell12206656 cell12223040
  have hlllr := tick_join cell12239424 cell12255808
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell12272192 cell12288576
  have hllrr := tick_join cell12304960 cell12321344
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell12337728 cell12354112
  have hlrlr := tick_join cell12370496 cell12386880
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell12403264 cell12419648
  have hlrrr := tick_join cell12436032 cell12452416
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell12468800 cell12485184
  have hrllr := tick_join cell12501568 cell12517952
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell12534336 cell12550720
  have hrlrr := tick_join cell12567104 cell12583488
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell12599872 cell12616256
  have hrrlr := tick_join cell12632640 cell12649024
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell12665408 cell12681792
  have hrrrr := tick_join cell12698176 cell12714560
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
