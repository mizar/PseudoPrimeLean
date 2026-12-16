/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis4096

/-! # Packed theta tiles from 5628480 to 5890624 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 529 primes in (5628480, 5636672].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5628480 :
    ThetaTickBand 7 5628480 5636672 5625481972518461063 5633704402702675374 := by
  exact
    tick_tile 529 2372 (by decide)
      (packed_gain_4096 5628480 5636672 10 529 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 507 primes in (5636672, 5644864].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5636672 :
    ThetaTickBand 7 5636672 5644864 5633704402702675374 5641585618522508457 := by
  exact
    tick_tile 507 2374 (by decide)
      (packed_gain_4096 5636672 5644864 10 507 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 520 primes in (5644864, 5653056].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5644864 :
    ThetaTickBand 7 5644864 5653056 5641585618522508457 5649669671986687617 := by
  exact
    tick_tile 520 2375 (by decide)
      (packed_gain_4096 5644864 5653056 10 520 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 524 primes in (5653056, 5661248].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5653056 :
    ThetaTickBand 7 5653056 5661248 5649669671986687617 5657816670367058049 := by
  exact
    tick_tile 524 2377 (by decide)
      (packed_gain_4096 5653056 5661248 10 524 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 513 primes in (5661248, 5669440].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5661248 :
    ThetaTickBand 7 5661248 5669440 5657816670367058049 5665793386826153874 := by
  exact
    tick_tile 513 2379 (by decide)
      (packed_gain_4096 5661248 5669440 10 513 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 536 primes in (5669440, 5677632].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5669440 :
    ThetaTickBand 7 5669440 5677632 5665793386826153874 5674128508874599882 := by
  exact
    tick_tile 536 2381 (by decide)
      (packed_gain_4096 5669440 5677632 10 536 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 518 primes in (5677632, 5685824].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5677632 :
    ThetaTickBand 7 5677632 5685824 5674128508874599882 5682184468013480136 := by
  exact
    tick_tile 518 2382 (by decide)
      (packed_gain_4096 5677632 5685824 10 518 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 540 primes in (5685824, 5694016].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5685824 :
    ThetaTickBand 7 5685824 5694016 5682184468013480136 5690583350664093636 := by
  exact
    tick_tile 540 2384 (by decide)
      (packed_gain_4096 5685824 5694016 10 540 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 548 primes in (5694016, 5702208].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5694016 :
    ThetaTickBand 7 5694016 5702208 5690583350664093636 5699107450110870500 := by
  exact
    tick_tile 548 2386 (by decide)
      (packed_gain_4096 5694016 5702208 10 548 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 511 primes in (5702208, 5710400].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5702208 :
    ThetaTickBand 7 5702208 5710400 5699107450110870500 5707056751855733202 := by
  exact
    tick_tile 511 2387 (by decide)
      (packed_gain_4096 5702208 5710400 10 511 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 550 primes in (5710400, 5718592].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5710400 :
    ThetaTickBand 7 5710400 5718592 5707056751855733202 5715613541237185602 := by
  exact
    tick_tile 550 2389 (by decide)
      (packed_gain_4096 5710400 5718592 10 550 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 522 primes in (5718592, 5726784].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5718592 :
    ThetaTickBand 7 5718592 5726784 5715613541237185602 5723735460416993574 := by
  exact
    tick_tile 522 2391 (by decide)
      (packed_gain_4096 5718592 5726784 10 522 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 519 primes in (5726784, 5734976].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5726784 :
    ThetaTickBand 7 5726784 5734976 5723735460416993574 5731811444670967719 := by
  exact
    tick_tile 519 2393 (by decide)
      (packed_gain_4096 5726784 5734976 10 519 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 528 primes in (5734976, 5743168].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5734976 :
    ThetaTickBand 7 5734976 5743168 5731811444670967719 5740028229430213287 := by
  exact
    tick_tile 528 2394 (by decide)
      (packed_gain_4096 5734976 5743168 10 528 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 529 primes in (5743168, 5751360].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5743168 :
    ThetaTickBand 7 5743168 5751360 5740028229430213287 5748261331128819099 := by
  exact
    tick_tile 529 2396 (by decide)
      (packed_gain_4096 5743168 5751360 10 529 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 521 primes in (5751360, 5759552].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5751360 :
    ThetaTickBand 7 5751360 5759552 5748261331128819099 5756370667004070911 := by
  exact
    tick_tile 521 2398 (by decide)
      (packed_gain_4096 5751360 5759552 10 521 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 515 primes in (5759552, 5767744].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5759552 :
    ThetaTickBand 7 5759552 5767744 5756370667004070911 5764387345908691231 := by
  exact
    tick_tile 515 2399 (by decide)
      (packed_gain_4096 5759552 5767744 10 515 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 518 primes in (5767744, 5775936].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5767744 :
    ThetaTickBand 7 5767744 5775936 5764387345908691231 5772451461944094715 := by
  exact
    tick_tile 518 2401 (by decide)
      (packed_gain_4096 5767744 5775936 10 518 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 511 primes in (5775936, 5784128].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5775936 :
    ThetaTickBand 7 5775936 5784128 5772451461944094715 5780407328702736874 := by
  exact
    tick_tile 511 2403 (by decide)
      (packed_gain_4096 5775936 5784128 10 511 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 524 primes in (5784128, 5792320].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5784128 :
    ThetaTickBand 7 5784128 5792320 5780407328702736874 5788566337860729990 := by
  exact
    tick_tile 524 2405 (by decide)
      (packed_gain_4096 5784128 5792320 10 524 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 519 primes in (5792320, 5800512].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5792320 :
    ThetaTickBand 7 5792320 5800512 5788566337860729990 5796648228402227592 := by
  exact
    tick_tile 519 2406 (by decide)
      (packed_gain_4096 5792320 5800512 10 519 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 544 primes in (5800512, 5808704].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5800512 :
    ThetaTickBand 7 5800512 5808704 5796648228402227592 5805120188837950952 := by
  exact
    tick_tile 544 2408 (by decide)
      (packed_gain_4096 5800512 5808704 10 544 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 522 primes in (5808704, 5816896].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5808704 :
    ThetaTickBand 7 5808704 5816896 5805120188837950952 5813250269890302356 := by
  exact
    tick_tile 522 2410 (by decide)
      (packed_gain_4096 5808704 5816896 10 522 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 514 primes in (5816896, 5825088].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5816896 :
    ThetaTickBand 7 5816896 5825088 5813250269890302356 5821256476336025454 := by
  exact
    tick_tile 514 2411 (by decide)
      (packed_gain_4096 5816896 5825088 10 514 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 521 primes in (5825088, 5833280].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5825088 :
    ThetaTickBand 7 5825088 5833280 5821256476336025454 5829372449871664736 := by
  exact
    tick_tile 521 2413 (by decide)
      (packed_gain_4096 5825088 5833280 10 521 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 526 primes in (5833280, 5841472].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5833280 :
    ThetaTickBand 7 5833280 5841472 5829372449871664736 5837567050953627546 := by
  exact
    tick_tile 526 2415 (by decide)
      (packed_gain_4096 5833280 5841472 10 526 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 535 primes in (5841472, 5849664].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5841472 :
    ThetaTickBand 7 5841472 5849664 5837567050953627546 5845902614533006841 := by
  exact
    tick_tile 535 2416 (by decide)
      (packed_gain_4096 5841472 5849664 10 535 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 522 primes in (5849664, 5857856].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5849664 :
    ThetaTickBand 7 5849664 5857856 5845902614533006841 5854036363105140497 := by
  exact
    tick_tile 522 2418 (by decide)
      (packed_gain_4096 5849664 5857856 10 522 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 513 primes in (5857856, 5866048].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5857856 :
    ThetaTickBand 7 5857856 5866048 5854036363105140497 5862030592385036981 := by
  exact
    tick_tile 513 2420 (by decide)
      (packed_gain_4096 5857856 5866048 10 513 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 528 primes in (5866048, 5874240].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5866048 :
    ThetaTickBand 7 5866048 5874240 5862030592385036981 5870259308732754869 := by
  exact
    tick_tile 528 2421 (by decide)
      (packed_gain_4096 5866048 5874240 10 528 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 539 primes in (5874240, 5882432].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5874240 :
    ThetaTickBand 7 5874240 5882432 5870259308732754869 5878660208625389195 := by
  exact
    tick_tile 539 2423 (by decide)
      (packed_gain_4096 5874240 5882432 10 539 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 534 primes in (5882432, 5890624].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5882432 :
    ThetaTickBand 7 5882432 5890624 5878660208625389195 5886983921993737115 := by
  exact
    tick_tile 534 2425 (by decide)
      (packed_gain_4096 5882432 5890624 10 534 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [5628480, 5890624] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window5628480 :
    ThetaTickBand 7 5628480 5890624 5625481972518461063 5886983921993737115 := by
  have hllll := tick_join cell5628480 cell5636672
  have hlllr := tick_join cell5644864 cell5653056
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell5661248 cell5669440
  have hllrr := tick_join cell5677632 cell5685824
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell5694016 cell5702208
  have hlrlr := tick_join cell5710400 cell5718592
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell5726784 cell5734976
  have hlrrr := tick_join cell5743168 cell5751360
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell5759552 cell5767744
  have hrllr := tick_join cell5775936 cell5784128
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell5792320 cell5800512
  have hrlrr := tick_join cell5808704 cell5816896
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell5825088 cell5833280
  have hrrlr := tick_join cell5841472 cell5849664
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell5857856 cell5866048
  have hrrrr := tick_join cell5874240 cell5882432
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
