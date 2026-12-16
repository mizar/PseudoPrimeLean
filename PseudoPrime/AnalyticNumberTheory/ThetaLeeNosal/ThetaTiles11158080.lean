/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis4096

/-! # Packed theta tiles from 11158080 to 11682368 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 1024 primes in (11158080, 11174464].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell11158080 :
    ThetaTickBand 8 11158080 11174464 11154041373313450752 11170658511136162560 := by
  exact
    tick_tile 1024 3340 (by decide)
      (packed_gain_4096 11158080 11174464 11 1024 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1025 primes in (11174464, 11190848].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell11174464 :
    ThetaTickBand 8 11174464 11190848 11170658511136162560 11187293380287364535 := by
  exact
    tick_tile 1025 3342 (by decide)
      (packed_gain_4096 11174464 11190848 11 1025 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1000 primes in (11190848, 11207232].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell11190848 :
    ThetaTickBand 8 11190848 11207232 11187293380287364535 11203523985688582535 := by
  exact
    tick_tile 1000 3345 (by decide)
      (packed_gain_4096 11190848 11207232 11 1000 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 997 primes in (11207232, 11223616].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell11207232 :
    ThetaTickBand 8 11207232 11223616 11203523985688582535 11219707357437413468 := by
  exact
    tick_tile 997 3347 (by decide)
      (packed_gain_4096 11207232 11223616 11 997 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1004 primes in (11223616, 11240000].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell11223616 :
    ThetaTickBand 8 11223616 11240000 11219707357437413468 11236005819840305400 := by
  exact
    tick_tile 1004 3350 (by decide)
      (packed_gain_4096 11223616 11240000 11 1004 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1030 primes in (11240000, 11256384].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell11240000 :
    ThetaTickBand 8 11240000 11256384 11236005819840305400 11252727855845025900 := by
  exact
    tick_tile 1030 3352 (by decide)
      (packed_gain_4096 11240000 11256384 11 1030 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 976 primes in (11256384, 11272768].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell11256384 :
    ThetaTickBand 8 11256384 11272768 11252727855845025900 11268574623549871964 := by
  exact
    tick_tile 976 3355 (by decide)
      (packed_gain_4096 11256384 11272768 11 976 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1010 primes in (11272768, 11289152].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell11272768 :
    ThetaTickBand 8 11272768 11289152 11268574623549871964 11284974903018153414 := by
  exact
    tick_tile 1010 3357 (by decide)
      (packed_gain_4096 11272768 11289152 11 1010 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 997 primes in (11289152, 11305536].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell11289152 :
    ThetaTickBand 8 11289152 11305536 11284974903018153414 11301165537781119124 := by
  exact
    tick_tile 997 3359 (by decide)
      (packed_gain_4096 11289152 11305536 11 997 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1020 primes in (11305536, 11321920].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell11305536 :
    ThetaTickBand 8 11305536 11321920 11301165537781119124 11317731156909038884 := by
  exact
    tick_tile 1020 3362 (by decide)
      (packed_gain_4096 11305536 11321920 11 1020 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1007 primes in (11321920, 11338304].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell11321920 :
    ThetaTickBand 8 11321920 11338304 11317731156909038884 11334087103866548696 := by
  exact
    tick_tile 1007 3364 (by decide)
      (packed_gain_4096 11321920 11338304 11 1007 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1008 primes in (11338304, 11354688].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell11338304 :
    ThetaTickBand 8 11338304 11354688 11334087103866548696 11350460750663317832 := by
  exact
    tick_tile 1008 3367 (by decide)
      (packed_gain_4096 11338304 11354688 11 1008 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 990 primes in (11354688, 11371072].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell11354688 :
    ThetaTickBand 8 11354688 11371072 11350460750663317832 11366543440378343942 := by
  exact
    tick_tile 990 3369 (by decide)
      (packed_gain_4096 11354688 11371072 11 990 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1006 primes in (11371072, 11387456].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell11371072 :
    ThetaTickBand 8 11371072 11387456 11366543440378343942 11382887502796801534 := by
  exact
    tick_tile 1006 3372 (by decide)
      (packed_gain_4096 11371072 11387456 11 1006 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1014 primes in (11387456, 11403840].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell11387456 :
    ThetaTickBand 8 11387456 11403840 11382887502796801534 11399362997716190806 := by
  exact
    tick_tile 1014 3374 (by decide)
      (packed_gain_4096 11387456 11403840 11 1014 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1002 primes in (11403840, 11420224].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell11403840 :
    ThetaTickBand 8 11403840 11420224 11399362997716190806 11415644956808869474 := by
  exact
    tick_tile 1002 3376 (by decide)
      (packed_gain_4096 11403840 11420224 11 1002 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 986 primes in (11420224, 11436608].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell11420224 :
    ThetaTickBand 8 11420224 11436608 11415644956808869474 11431668339899154186 := by
  exact
    tick_tile 986 3379 (by decide)
      (packed_gain_4096 11420224 11436608 11 986 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1006 primes in (11436608, 11452992].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell11436608 :
    ThetaTickBand 8 11436608 11452992 11431668339899154186 11448018182846215518 := by
  exact
    tick_tile 1006 3381 (by decide)
      (packed_gain_4096 11436608 11452992 11 1006 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1038 primes in (11452992, 11469376].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell11452992 :
    ThetaTickBand 8 11452992 11469376 11448018182846215518 11464889585938717992 := by
  exact
    tick_tile 1038 3384 (by decide)
      (packed_gain_4096 11452992 11469376 11 1038 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1004 primes in (11469376, 11485760].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell11469376 :
    ThetaTickBand 8 11469376 11485760 11464889585938717992 11481209796019608376 := by
  exact
    tick_tile 1004 3386 (by decide)
      (packed_gain_4096 11469376 11485760 11 1004 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1012 primes in (11485760, 11502144].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell11485760 :
    ThetaTickBand 8 11485760 11502144 11481209796019608376 11497661491745407468 := by
  exact
    tick_tile 1012 3389 (by decide)
      (packed_gain_4096 11485760 11502144 11 1012 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 985 primes in (11502144, 11518528].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell11502144 :
    ThetaTickBand 8 11502144 11518528 11497661491745407468 11513675662350512613 := by
  exact
    tick_tile 985 3391 (by decide)
      (packed_gain_4096 11502144 11518528 11 985 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1026 primes in (11518528, 11534912].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell11518528 :
    ThetaTickBand 8 11518528 11534912 11513675662350512613 11530357872419072157 := by
  exact
    tick_tile 1026 3393 (by decide)
      (packed_gain_4096 11518528 11534912 11 1026 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1040 primes in (11534912, 11551296].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell11534912 :
    ThetaTickBand 8 11534912 11551296 11530357872419072157 11547269196792478477 := by
  exact
    tick_tile 1040 3396 (by decide)
      (packed_gain_4096 11534912 11551296 11 1040 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1010 primes in (11551296, 11567680].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell11551296 :
    ThetaTickBand 8 11551296 11567680 11547269196792478477 11563694128069779957 := by
  exact
    tick_tile 1010 3398 (by decide)
      (packed_gain_4096 11551296 11567680 11 1010 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 996 primes in (11567680, 11584064].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell11567680 :
    ThetaTickBand 8 11567680 11584064 11563694128069779957 11579892798719992269 := by
  exact
    tick_tile 996 3401 (by decide)
      (packed_gain_4096 11567680 11584064 11 996 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1003 primes in (11584064, 11600448].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell11584064 :
    ThetaTickBand 8 11584064 11600448 11579892798719992269 11596206735034473687 := by
  exact
    tick_tile 1003 3403 (by decide)
      (packed_gain_4096 11584064 11600448 11 1003 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1063 primes in (11600448, 11616832].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell11600448 :
    ThetaTickBand 8 11600448 11616832 11596206735034473687 11613498082163422061 := by
  exact
    tick_tile 1063 3405 (by decide)
      (packed_gain_4096 11600448 11616832 11 1063 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1003 primes in (11616832, 11633216].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell11616832 :
    ThetaTickBand 8 11616832 11633216 11613498082163422061 11629814851577473558 := by
  exact
    tick_tile 1003 3408 (by decide)
      (packed_gain_4096 11616832 11633216 11 1003 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 975 primes in (11633216, 11649600].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell11633216 :
    ThetaTickBand 8 11633216 11649600 11629814851577473558 11645677492011187333 := by
  exact
    tick_tile 975 3410 (by decide)
      (packed_gain_4096 11633216 11649600 11 975 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1028 primes in (11649600, 11665984].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell11649600 :
    ThetaTickBand 8 11649600 11665984 11645677492011187333 11662403855981642289 := by
  exact
    tick_tile 1028 3413 (by decide)
      (packed_gain_4096 11649600 11665984 11 1028 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 977 primes in (11665984, 11682368].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell11665984 :
    ThetaTickBand 8 11665984 11682368 11662403855981642289 11678301782996560124 := by
  exact
    tick_tile 977 3415 (by decide)
      (packed_gain_4096 11665984 11682368 11 977 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [11158080, 11682368] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window11158080 :
    ThetaTickBand 8 11158080 11682368 11154041373313450752 11678301782996560124 := by
  have hllll := tick_join cell11158080 cell11174464
  have hlllr := tick_join cell11190848 cell11207232
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell11223616 cell11240000
  have hllrr := tick_join cell11256384 cell11272768
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell11289152 cell11305536
  have hlrlr := tick_join cell11321920 cell11338304
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell11354688 cell11371072
  have hlrrr := tick_join cell11387456 cell11403840
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell11420224 cell11436608
  have hrllr := tick_join cell11452992 cell11469376
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell11485760 cell11502144
  have hrlrr := tick_join cell11518528 cell11534912
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell11551296 cell11567680
  have hrrlr := tick_join cell11584064 cell11600448
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell11616832 cell11633216
  have hrrrr := tick_join cell11649600 cell11665984
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
