/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis4096

/-! # Packed theta tiles from 10633792 to 11158080 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 1029 primes in (10633792, 10650176].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell10633792 :
    ThetaTickBand 8 10633792 10650176 10629225480809454094 10645874234142388411 := by
  exact
    tick_tile 1029 3260 (by decide)
      (packed_gain_4096 10633792 10650176 11 1029 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 996 primes in (10650176, 10666560].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell10650176 :
    ThetaTickBand 8 10650176 10666560 10645874234142388411 10661990595505248679 := by
  exact
    tick_tile 996 3263 (by decide)
      (packed_gain_4096 10650176 10666560 11 996 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1050 primes in (10666560, 10682944].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell10666560 :
    ThetaTickBand 8 10666560 10682944 10661990595505248679 10678982349114590029 := by
  exact
    tick_tile 1050 3265 (by decide)
      (packed_gain_4096 10666560 10682944 11 1050 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1013 primes in (10682944, 10699328].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell10682944 :
    ThetaTickBand 8 10682944 10699328 10678982349114590029 10695376899976374121 := by
  exact
    tick_tile 1013 3268 (by decide)
      (packed_gain_4096 10682944 10699328 11 1013 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1043 primes in (10699328, 10715712].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell10699328 :
    ThetaTickBand 8 10699328 10715712 10695376899976374121 10712258573310995146 := by
  exact
    tick_tile 1043 3270 (by decide)
      (packed_gain_4096 10699328 10715712 11 1043 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1000 primes in (10715712, 10732096].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell10715712 :
    ThetaTickBand 8 10715712 10732096 10712258573310995146 10728445791485855146 := by
  exact
    tick_tile 1000 3273 (by decide)
      (packed_gain_4096 10715712 10732096 11 1000 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 998 primes in (10732096, 10748480].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell10732096 :
    ThetaTickBand 8 10732096 10748480 10728445791485855146 10744602159184116868 := by
  exact
    tick_tile 998 3275 (by decide)
      (packed_gain_4096 10732096 10748480 11 998 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1001 primes in (10748480, 10764864].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell10748480 :
    ThetaTickBand 8 10748480 10764864 10744602159184116868 10760808624366193037 := by
  exact
    tick_tile 1001 3278 (by decide)
      (packed_gain_4096 10748480 10764864 11 1001 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 997 primes in (10764864, 10781248].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell10764864 :
    ThetaTickBand 8 10764864 10781248 10760808624366193037 10776951847025866532 := by
  exact
    tick_tile 997 3280 (by decide)
      (packed_gain_4096 10764864 10781248 11 997 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 999 primes in (10781248, 10797632].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell10781248 :
    ThetaTickBand 8 10781248 10797632 10776951847025866532 10793128972583725796 := by
  exact
    tick_tile 999 3283 (by decide)
      (packed_gain_4096 10781248 10797632 11 999 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1029 primes in (10797632, 10814016].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell10797632 :
    ThetaTickBand 8 10797632 10814016 10793128972583725796 10809793460243497055 := by
  exact
    tick_tile 1029 3285 (by decide)
      (packed_gain_4096 10797632 10814016 11 1029 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 985 primes in (10814016, 10830400].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell10814016 :
    ThetaTickBand 8 10814016 10830400 10809793460243497055 10825746868491468455 := by
  exact
    tick_tile 985 3288 (by decide)
      (packed_gain_4096 10814016 10830400 11 985 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1040 primes in (10830400, 10846784].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell10830400 :
    ThetaTickBand 8 10830400 10846784 10825746868491468455 10842592650590426215 := by
  exact
    tick_tile 1040 3290 (by decide)
      (packed_gain_4096 10830400 10846784 11 1040 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1021 primes in (10846784, 10863168].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell10846784 :
    ThetaTickBand 8 10846784 10863168 10842592650590426215 10859132216478652537 := by
  exact
    tick_tile 1021 3293 (by decide)
      (packed_gain_4096 10846784 10863168 11 1021 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 987 primes in (10863168, 10879552].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell10863168 :
    ThetaTickBand 8 10863168 10879552 10859132216478652537 10875122493067655722 := by
  exact
    tick_tile 987 3295 (by decide)
      (packed_gain_4096 10863168 10879552 11 987 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1005 primes in (10879552, 10895936].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell10879552 :
    ThetaTickBand 8 10879552 10895936 10875122493067655722 10891405900057792027 := by
  exact
    tick_tile 1005 3298 (by decide)
      (packed_gain_4096 10879552 10895936 11 1005 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1034 primes in (10895936, 10912320].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell10895936 :
    ThetaTickBand 8 10895936 10912320 10891405900057792027 10908160732214829529 := by
  exact
    tick_tile 1034 3300 (by decide)
      (packed_gain_4096 10895936 10912320 11 1034 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1023 primes in (10912320, 10928704].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell10912320 :
    ThetaTickBand 8 10912320 10928704 10908160732214829529 10924738858260708223 := by
  exact
    tick_tile 1023 3303 (by decide)
      (packed_gain_4096 10912320 10928704 11 1023 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1018 primes in (10928704, 10945088].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell10928704 :
    ThetaTickBand 8 10928704 10945088 10924738858260708223 10941237484204937207 := by
  exact
    tick_tile 1018 3305 (by decide)
      (packed_gain_4096 10928704 10945088 11 1018 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1003 primes in (10945088, 10961472].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell10945088 :
    ThetaTickBand 8 10945088 10961472 10941237484204937207 10957494508701466106 := by
  exact
    tick_tile 1003 3308 (by decide)
      (packed_gain_4096 10945088 10961472 11 1003 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1014 primes in (10961472, 10977856].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell10961472 :
    ThetaTickBand 8 10961472 10977856 10957494508701466106 10973931341785419674 := by
  exact
    tick_tile 1014 3310 (by decide)
      (packed_gain_4096 10961472 10977856 11 1014 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1005 primes in (10977856, 10994240].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell10977856 :
    ThetaTickBand 8 10977856 10994240 10973931341785419674 10990223786220733799 := by
  exact
    tick_tile 1005 3313 (by decide)
      (packed_gain_4096 10977856 10994240 11 1005 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 995 primes in (10994240, 11010624].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell10994240 :
    ThetaTickBand 8 10994240 11010624 10990223786220733799 11006355599941946939 := by
  exact
    tick_tile 995 3315 (by decide)
      (packed_gain_4096 10994240 11010624 11 995 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1004 primes in (11010624, 11027008].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell11010624 :
    ThetaTickBand 8 11010624 11027008 11006355599941946939 11022634828609497215 := by
  exact
    tick_tile 1004 3318 (by decide)
      (packed_gain_4096 11010624 11027008 11 1004 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1001 primes in (11027008, 11043392].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell11027008 :
    ThetaTickBand 8 11027008 11043392 11022634828609497215 11038866902560583208 := by
  exact
    tick_tile 1001 3320 (by decide)
      (packed_gain_4096 11027008 11043392 11 1001 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1038 primes in (11043392, 11059776].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell11043392 :
    ThetaTickBand 8 11043392 11059776 11038866902560583208 11055700504375294290 := by
  exact
    tick_tile 1038 3323 (by decide)
      (packed_gain_4096 11043392 11059776 11 1038 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1023 primes in (11059776, 11076160].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell11059776 :
    ThetaTickBand 8 11059776 11076160 11055700504375294290 11072292362626562601 := by
  exact
    tick_tile 1023 3325 (by decide)
      (packed_gain_4096 11059776 11076160 11 1023 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1011 primes in (11076160, 11092544].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell11076160 :
    ThetaTickBand 8 11076160 11092544 11072292362626562601 11088691091524417029 := by
  exact
    tick_tile 1011 3328 (by decide)
      (packed_gain_4096 11076160 11092544 11 1011 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1017 primes in (11092544, 11108928].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell11092544 :
    ThetaTickBand 8 11092544 11108928 11088691091524417029 11105188645434849033 := by
  exact
    tick_tile 1017 3330 (by decide)
      (packed_gain_4096 11092544 11108928 11 1017 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 991 primes in (11108928, 11125312].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell11108928 :
    ThetaTickBand 8 11108928 11125312 11105188645434849033 11121265895527450001 := by
  exact
    tick_tile 991 3333 (by decide)
      (packed_gain_4096 11108928 11125312 11 991 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 989 primes in (11125312, 11141696].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell11125312 :
    ThetaTickBand 8 11125312 11141696 11121265895527450001 11137312156514945374 := by
  exact
    tick_tile 989 3335 (by decide)
      (packed_gain_4096 11125312 11141696 11 989 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1031 primes in (11141696, 11158080].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell11141696 :
    ThetaTickBand 8 11141696 11158080 11137312156514945374 11154041373313450752 := by
  exact
    tick_tile 1031 3337 (by decide)
      (packed_gain_4096 11141696 11158080 11 1031 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [10633792, 11158080] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window10633792 :
    ThetaTickBand 8 10633792 11158080 10629225480809454094 11154041373313450752 := by
  have hllll := tick_join cell10633792 cell10650176
  have hlllr := tick_join cell10666560 cell10682944
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell10699328 cell10715712
  have hllrr := tick_join cell10732096 cell10748480
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell10764864 cell10781248
  have hlrlr := tick_join cell10797632 cell10814016
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell10830400 cell10846784
  have hlrrr := tick_join cell10863168 cell10879552
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell10895936 cell10912320
  have hrllr := tick_join cell10928704 cell10945088
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell10961472 cell10977856
  have hrlrr := tick_join cell10994240 cell11010624
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell11027008 cell11043392
  have hrrlr := tick_join cell11059776 cell11076160
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell11092544 cell11108928
  have hrrrr := tick_join cell11125312 cell11141696
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
