/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis4096

/-! # Packed theta tiles from 5890624 to 6152768 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 531 primes in (5890624, 5898816].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5890624 :
    ThetaTickBand 7 5890624 5898816 5886983921993737115 5895261611578250231 := by
  exact
    tick_tile 531 2427 (by decide)
      (packed_gain_4096 5890624 5898816 10 531 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 528 primes in (5898816, 5907008].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5898816 :
    ThetaTickBand 7 5898816 5907008 5895261611578250231 5903493270025525703 := by
  exact
    tick_tile 528 2428 (by decide)
      (packed_gain_4096 5898816 5907008 10 528 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 550 primes in (5907008, 5915200].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5907008 :
    ThetaTickBand 7 5907008 5915200 5903493270025525703 5912068677525249603 := by
  exact
    tick_tile 550 2430 (by decide)
      (packed_gain_4096 5907008 5915200 10 550 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 541 primes in (5915200, 5923392].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5915200 :
    ThetaTickBand 7 5915200 5923392 5912068677525249603 5920504509925095738 := by
  exact
    tick_tile 541 2432 (by decide)
      (packed_gain_4096 5915200 5923392 10 541 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 522 primes in (5923392, 5931584].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5923392 :
    ThetaTickBand 7 5923392 5931584 5920504509925095738 5928644797055454336 := by
  exact
    tick_tile 522 2433 (by decide)
      (packed_gain_4096 5923392 5931584 10 522 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 530 primes in (5931584, 5939776].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5931584 :
    ThetaTickBand 7 5931584 5939776 5928644797055454336 5936910572005039966 := by
  exact
    tick_tile 530 2435 (by decide)
      (packed_gain_4096 5931584 5939776 10 530 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 526 primes in (5939776, 5947968].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5939776 :
    ThetaTickBand 7 5939776 5947968 5936910572005039966 5945114689665699112 := by
  exact
    tick_tile 526 2437 (by decide)
      (packed_gain_4096 5939776 5947968 10 526 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 522 primes in (5947968, 5956160].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5947968 :
    ThetaTickBand 7 5947968 5956160 5945114689665699112 5953257137989905388 := by
  exact
    tick_tile 522 2438 (by decide)
      (packed_gain_4096 5947968 5956160 10 522 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 521 primes in (5956160, 5964352].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5956160 :
    ThetaTickBand 7 5956160 5964352 5953257137989905388 5961384704761949281 := by
  exact
    tick_tile 521 2440 (by decide)
      (packed_gain_4096 5956160 5964352 10 521 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 510 primes in (5964352, 5972544].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5964352 :
    ThetaTickBand 7 5964352 5972544 5961384704761949281 5969341373121231241 := by
  exact
    tick_tile 510 2442 (by decide)
      (packed_gain_4096 5964352 5972544 10 510 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 525 primes in (5972544, 5980736].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5972544 :
    ThetaTickBand 7 5972544 5980736 5969341373121231241 5977532781625380391 := by
  exact
    tick_tile 525 2443 (by decide)
      (packed_gain_4096 5972544 5980736 10 525 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 528 primes in (5980736, 5988928].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5980736 :
    ThetaTickBand 7 5980736 5988928 5977532781625380391 5985771721763917543 := by
  exact
    tick_tile 528 2445 (by decide)
      (packed_gain_4096 5980736 5988928 10 528 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 505 primes in (5988928, 5997120].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5988928 :
    ThetaTickBand 7 5988928 5997120 5985771721763917543 5993652459768529093 := by
  exact
    tick_tile 505 2447 (by decide)
      (packed_gain_4096 5988928 5997120 10 505 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 536 primes in (5997120, 6005312].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5997120 :
    ThetaTickBand 7 5997120 6005312 5993652459768529093 6002017698329983821 := by
  exact
    tick_tile 536 2448 (by decide)
      (packed_gain_4096 5997120 6005312 10 536 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 533 primes in (6005312, 6013504].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6005312 :
    ThetaTickBand 7 6005312 6013504 6002017698329983821 6010336843879796113 := by
  exact
    tick_tile 533 2450 (by decide)
      (packed_gain_4096 6005312 6013504 10 533 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 530 primes in (6013504, 6021696].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6013504 :
    ThetaTickBand 7 6013504 6021696 6010336843879796113 6018609887207745473 := by
  exact
    tick_tile 530 2452 (by decide)
      (packed_gain_4096 6013504 6021696 10 530 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 548 primes in (6021696, 6029888].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6021696 :
    ThetaTickBand 7 6021696 6029888 6018609887207745473 6027164647527382497 := by
  exact
    tick_tile 548 2453 (by decide)
      (packed_gain_4096 6021696 6029888 10 548 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 489 primes in (6029888, 6038080].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6029888 :
    ThetaTickBand 7 6029888 6038080 6027164647527382497 6034799032395796176 := by
  exact
    tick_tile 489 2455 (by decide)
      (packed_gain_4096 6029888 6038080 10 489 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 524 primes in (6038080, 6046272].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6038080 :
    ThetaTickBand 7 6038080 6046272 6034799032395796176 6042980557033865040 := by
  exact
    tick_tile 524 2457 (by decide)
      (packed_gain_4096 6038080 6046272 10 524 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 524 primes in (6046272, 6054464].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6046272 :
    ThetaTickBand 7 6046272 6054464 6042980557033865040 6051162792109441908 := by
  exact
    tick_tile 524 2458 (by decide)
      (packed_gain_4096 6046272 6054464 10 524 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 517 primes in (6054464, 6062656].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6054464 :
    ThetaTickBand 7 6054464 6062656 6051162792109441908 6059236422510498799 := by
  exact
    tick_tile 517 2460 (by decide)
      (packed_gain_4096 6054464 6062656 10 517 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 518 primes in (6062656, 6070848].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6062656 :
    ThetaTickBand 7 6062656 6070848 6059236422510498799 6067326369608156147 := by
  exact
    tick_tile 518 2462 (by decide)
      (packed_gain_4096 6062656 6070848 10 518 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 535 primes in (6070848, 6079040].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6070848 :
    ThetaTickBand 7 6070848 6079040 6067326369608156147 6075682539288493972 := by
  exact
    tick_tile 535 2463 (by decide)
      (packed_gain_4096 6070848 6079040 10 535 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 501 primes in (6079040, 6087232].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6079040 :
    ThetaTickBand 7 6079040 6087232 6075682539288493972 6083508338226080323 := by
  exact
    tick_tile 501 2465 (by decide)
      (packed_gain_4096 6079040 6087232 10 501 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 528 primes in (6087232, 6095424].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6087232 :
    ThetaTickBand 7 6087232 6095424 6083508338226080323 6091756597794122179 := by
  exact
    tick_tile 528 2467 (by decide)
      (packed_gain_4096 6087232 6095424 10 528 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 545 primes in (6095424, 6103616].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6095424 :
    ThetaTickBand 7 6095424 6103616 6091756597794122179 6100271159198172634 := by
  exact
    tick_tile 545 2468 (by decide)
      (packed_gain_4096 6095424 6103616 10 545 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 533 primes in (6103616, 6111808].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6103616 :
    ThetaTickBand 7 6103616 6111808 6100271159198172634 6108598959772901503 := by
  exact
    tick_tile 533 2470 (by decide)
      (packed_gain_4096 6103616 6111808 10 533 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 520 primes in (6111808, 6120000].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6111808 :
    ThetaTickBand 7 6111808 6120000 6108598959772901503 6116724340595178663 := by
  exact
    tick_tile 520 2472 (by decide)
      (packed_gain_4096 6111808 6120000 10 520 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 519 primes in (6120000, 6128192].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6120000 :
    ThetaTickBand 7 6120000 6128192 6116724340595178663 6124834790720711205 := by
  exact
    tick_tile 519 2473 (by decide)
      (packed_gain_4096 6120000 6128192 10 519 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 517 primes in (6128192, 6136384].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6128192 :
    ThetaTickBand 7 6128192 6136384 6124834790720711205 6132914678106010055 := by
  exact
    tick_tile 517 2475 (by decide)
      (packed_gain_4096 6128192 6136384 10 517 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 526 primes in (6136384, 6144576].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6136384 :
    ThetaTickBand 7 6136384 6144576 6132914678106010055 6141135923638963983 := by
  exact
    tick_tile 526 2477 (by decide)
      (packed_gain_4096 6136384 6144576 10 526 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 528 primes in (6144576, 6152768].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6144576 :
    ThetaTickBand 7 6144576 6152768 6141135923638963983 6149389132824734367 := by
  exact
    tick_tile 528 2478 (by decide)
      (packed_gain_4096 6144576 6152768 10 528 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [5890624, 6152768] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window5890624 :
    ThetaTickBand 7 5890624 6152768 5886983921993737115 6149389132824734367 := by
  have hllll := tick_join cell5890624 cell5898816
  have hlllr := tick_join cell5907008 cell5915200
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell5923392 cell5931584
  have hllrr := tick_join cell5939776 cell5947968
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell5956160 cell5964352
  have hlrlr := tick_join cell5972544 cell5980736
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell5988928 cell5997120
  have hlrrr := tick_join cell6005312 cell6013504
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell6021696 cell6029888
  have hrllr := tick_join cell6038080 cell6046272
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell6054464 cell6062656
  have hrlrr := tick_join cell6070848 cell6079040
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell6087232 cell6095424
  have hrrlr := tick_join cell6103616 cell6111808
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell6120000 cell6128192
  have hrrrr := tick_join cell6136384 cell6144576
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
