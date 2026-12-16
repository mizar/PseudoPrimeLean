/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis4096

/-! # Packed theta tiles from 10109504 to 10633792 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 1031 primes in (10109504, 10125888].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell10109504 :
    ThetaTickBand 8 10109504 10125888 10104585723027758893 10121214707024223152 := by
  exact
    tick_tile 1031 3179 (by decide)
      (packed_gain_4096 10109504 10125888 11 1031 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1013 primes in (10125888, 10142272].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell10125888 :
    ThetaTickBand 8 10125888 10142272 10121214707024223152 10137555009271612247 := by
  exact
    tick_tile 1013 3182 (by decide)
      (packed_gain_4096 10125888 10142272 11 1013 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1014 primes in (10142272, 10158656].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell10142272 :
    ThetaTickBand 8 10142272 10158656 10137555009271612247 10153913080988283581 := by
  exact
    tick_tile 1014 3184 (by decide)
      (packed_gain_4096 10142272 10158656 11 1014 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1009 primes in (10158656, 10175040].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell10158656 :
    ThetaTickBand 8 10158656 10175040 10153913080988283581 10170192119656014173 := by
  exact
    tick_tile 1009 3187 (by decide)
      (packed_gain_4096 10158656 10175040 11 1009 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1002 primes in (10175040, 10191424].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell10175040 :
    ThetaTickBand 8 10175040 10191424 10170192119656014173 10186359835533525245 := by
  exact
    tick_tile 1002 3189 (by decide)
      (packed_gain_4096 10175040 10191424 11 1002 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 992 primes in (10191424, 10207808].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell10191424 :
    ThetaTickBand 8 10191424 10207808 10186359835533525245 10202367792218273245 := by
  exact
    tick_tile 992 3192 (by decide)
      (packed_gain_4096 10191424 10207808 11 992 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1009 primes in (10207808, 10224192].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell10207808 :
    ThetaTickBand 8 10207808 10224192 10202367792218273245 10218651698671566231 := by
  exact
    tick_tile 1009 3194 (by decide)
      (packed_gain_4096 10207808 10224192 11 1009 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1020 primes in (10224192, 10240576].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell10224192 :
    ThetaTickBand 8 10224192 10240576 10218651698671566231 10235114771251004091 := by
  exact
    tick_tile 1020 3197 (by decide)
      (packed_gain_4096 10224192 10240576 11 1020 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1011 primes in (10240576, 10256960].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell10240576 :
    ThetaTickBand 8 10240576 10256960 10235114771251004091 10251434200228124052 := by
  exact
    tick_tile 1011 3200 (by decide)
      (packed_gain_4096 10240576 10256960 11 1011 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1040 primes in (10256960, 10273344].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell10256960 :
    ThetaTickBand 8 10256960 10273344 10251434200228124052 10268223405955908932 := by
  exact
    tick_tile 1040 3202 (by decide)
      (packed_gain_4096 10256960 10273344 11 1040 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1004 primes in (10273344, 10289728].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell10273344 :
    ThetaTickBand 8 10273344 10289728 10268223405955908932 10284433049307537860 := by
  exact
    tick_tile 1004 3205 (by decide)
      (packed_gain_4096 10273344 10289728 11 1004 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1000 primes in (10289728, 10306112].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell10289728 :
    ThetaTickBand 8 10289728 10306112 10284433049307537860 10300579705891841860 := by
  exact
    tick_tile 1000 3207 (by decide)
      (packed_gain_4096 10289728 10306112 11 1000 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1011 primes in (10306112, 10322496].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell10306112 :
    ThetaTickBand 8 10306112 10322496 10300579705891841860 10316905584115520686 := by
  exact
    tick_tile 1011 3210 (by decide)
      (packed_gain_4096 10306112 10322496 11 1011 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1039 primes in (10322496, 10338880].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell10322496 :
    ThetaTickBand 8 10322496 10338880 10316905584115520686 10333685263563478471 := by
  exact
    tick_tile 1039 3212 (by decide)
      (packed_gain_4096 10322496 10338880 11 1039 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 993 primes in (10338880, 10355264].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell10338880 :
    ThetaTickBand 8 10338880 10355264 10333685263563478471 10349723625242319700 := by
  exact
    tick_tile 993 3215 (by decide)
      (packed_gain_4096 10338880 10355264 11 993 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1038 primes in (10355264, 10371648].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell10355264 :
    ThetaTickBand 8 10355264 10371648 10349723625242319700 10366490444268812902 := by
  exact
    tick_tile 1038 3217 (by decide)
      (packed_gain_4096 10355264 10371648 11 1038 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1006 primes in (10371648, 10388032].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell10371648 :
    ThetaTickBand 8 10371648 10388032 10366490444268812902 10382741957268225866 := by
  exact
    tick_tile 1006 3220 (by decide)
      (packed_gain_4096 10371648 10388032 11 1006 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1033 primes in (10388032, 10404416].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell10388032 :
    ThetaTickBand 8 10388032 10404416 10382741957268225866 10399431274228077634 := by
  exact
    tick_tile 1033 3223 (by decide)
      (packed_gain_4096 10388032 10404416 11 1033 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1018 primes in (10404416, 10420800].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell10404416 :
    ThetaTickBand 8 10404416 10420800 10399431274228077634 10415879852601222600 := by
  exact
    tick_tile 1018 3225 (by decide)
      (packed_gain_4096 10404416 10420800 11 1018 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1019 primes in (10420800, 10437184].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell10420800 :
    ThetaTickBand 8 10420800 10437184 10415879852601222600 10432346191538664654 := by
  exact
    tick_tile 1019 3228 (by decide)
      (packed_gain_4096 10420800 10437184 11 1019 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1004 primes in (10437184, 10453568].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell10437184 :
    ThetaTickBand 8 10437184 10453568 10432346191538664654 10448571717448620390 := by
  exact
    tick_tile 1004 3230 (by decide)
      (packed_gain_4096 10437184 10453568 11 1004 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1037 primes in (10453568, 10469952].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell10453568 :
    ThetaTickBand 8 10453568 10469952 10448571717448620390 10465332178288795820 := by
  exact
    tick_tile 1037 3233 (by decide)
      (packed_gain_4096 10453568 10469952 11 1037 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1005 primes in (10469952, 10486336].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell10469952 :
    ThetaTickBand 8 10469952 10486336 10465332178288795820 10481577013784020490 := by
  exact
    tick_tile 1005 3235 (by decide)
      (packed_gain_4096 10469952 10486336 11 1005 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1033 primes in (10486336, 10502720].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell10486336 :
    ThetaTickBand 8 10486336 10502720 10481577013784020490 10498276061678254456 := by
  exact
    tick_tile 1033 3238 (by decide)
      (packed_gain_4096 10486336 10502720 11 1033 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1018 primes in (10502720, 10519104].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell10502720 :
    ThetaTickBand 8 10502720 10519104 10498276061678254456 10514734215112923298 := by
  exact
    tick_tile 1018 3240 (by decide)
      (packed_gain_4096 10502720 10519104 11 1018 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 986 primes in (10519104, 10535488].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell10519104 :
    ThetaTickBand 8 10519104 10535488 10514734215112923298 10530676556842634692 := by
  exact
    tick_tile 986 3243 (by decide)
      (packed_gain_4096 10519104 10535488 11 986 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1036 primes in (10535488, 10551872].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell10535488 :
    ThetaTickBand 8 10535488 10551872 10530676556842634692 10547428946089174044 := by
  exact
    tick_tile 1036 3245 (by decide)
      (packed_gain_4096 10535488 10551872 11 1036 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1029 primes in (10551872, 10568256].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell10551872 :
    ThetaTickBand 8 10551872 10568256 10547428946089174044 10564069742447936214 := by
  exact
    tick_tile 1029 3248 (by decide)
      (packed_gain_4096 10551872 10568256 11 1029 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 987 primes in (10568256, 10584640].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell10568256 :
    ThetaTickBand 8 10568256 10584640 10564069742447936214 10580032853888068791 := by
  exact
    tick_tile 987 3250 (by decide)
      (packed_gain_4096 10568256 10584640 11 987 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1015 primes in (10584640, 10601024].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell10584640 :
    ThetaTickBand 8 10584640 10601024 10580032853888068791 10596450391774684881 := by
  exact
    tick_tile 1015 3253 (by decide)
      (packed_gain_4096 10584640 10601024 11 1015 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1003 primes in (10601024, 10617408].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell10601024 :
    ThetaTickBand 8 10601024 10617408 10596450391774684881 10612675381875875983 := by
  exact
    tick_tile 1003 3255 (by decide)
      (packed_gain_4096 10601024 10617408 11 1003 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1023 primes in (10617408, 10633792].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell10617408 :
    ThetaTickBand 8 10617408 10633792 10612675381875875983 10629225480809454094 := by
  exact
    tick_tile 1023 3258 (by decide)
      (packed_gain_4096 10617408 10633792 11 1023 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [10109504, 10633792] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window10109504 :
    ThetaTickBand 8 10109504 10633792 10104585723027758893 10629225480809454094 := by
  have hllll := tick_join cell10109504 cell10125888
  have hlllr := tick_join cell10142272 cell10158656
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell10175040 cell10191424
  have hllrr := tick_join cell10207808 cell10224192
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell10240576 cell10256960
  have hlrlr := tick_join cell10273344 cell10289728
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell10306112 cell10322496
  have hlrrr := tick_join cell10338880 cell10355264
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell10371648 cell10388032
  have hrllr := tick_join cell10404416 cell10420800
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell10437184 cell10453568
  have hrlrr := tick_join cell10469952 cell10486336
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell10502720 cell10519104
  have hrrlr := tick_join cell10535488 cell10551872
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell10568256 cell10584640
  have hrrrr := tick_join cell10601024 cell10617408
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
