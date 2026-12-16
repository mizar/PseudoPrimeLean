/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis4096

/-! # Packed theta tiles from 2441792 to 2572864 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 282 primes in (2441792, 2445888].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2441792 :
    ThetaTickBand 6 2441792 2445888 2439548819319884119 2443696543744493839 := by
  exact
    tick_tile 282 1562 (by decide)
      (packed_gain_4096 2441792 2445888 9 282 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 278 primes in (2445888, 2449984].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2445888 :
    ThetaTickBand 6 2445888 2449984 2443696543744493839 2447785901112034289 := by
  exact
    tick_tile 278 1563 (by decide)
      (packed_gain_4096 2445888 2449984 9 278 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 286 primes in (2449984, 2454080].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2449984 :
    ThetaTickBand 6 2449984 2454080 2447785901112034289 2451993416333295069 := by
  exact
    tick_tile 286 1565 (by decide)
      (packed_gain_4096 2449984 2454080 9 286 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 269 primes in (2454080, 2458176].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2454080 :
    ThetaTickBand 6 2454080 2458176 2451993416333295069 2455951283790803725 := by
  exact
    tick_tile 269 1566 (by decide)
      (packed_gain_4096 2454080 2458176 9 269 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 286 primes in (2458176, 2462272].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2458176 :
    ThetaTickBand 6 2458176 2462272 2455951283790803725 2460159753573909599 := by
  exact
    tick_tile 286 1567 (by decide)
      (packed_gain_4096 2458176 2462272 9 286 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 281 primes in (2462272, 2466368].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2462272 :
    ThetaTickBand 6 2462272 2466368 2460159753573909599 2464295116444616772 := by
  exact
    tick_tile 281 1569 (by decide)
      (packed_gain_4096 2462272 2466368 9 281 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 273 primes in (2466368, 2470464].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2466368 :
    ThetaTickBand 6 2466368 2470464 2464295116444616772 2468313200203473303 := by
  exact
    tick_tile 273 1570 (by decide)
      (packed_gain_4096 2466368 2470464 9 273 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 266 primes in (2470464, 2474560].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2470464 :
    ThetaTickBand 6 2470464 2474560 2468313200203473303 2472228697421797435 := by
  exact
    tick_tile 266 1571 (by decide)
      (packed_gain_4096 2470464 2474560 9 266 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 280 primes in (2474560, 2478656].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2474560 :
    ThetaTickBand 6 2474560 2478656 2472228697421797435 2476350737113888315 := by
  exact
    tick_tile 280 1573 (by decide)
      (packed_gain_4096 2474560 2478656 9 280 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 271 primes in (2478656, 2482752].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2478656 :
    ThetaTickBand 6 2478656 2482752 2476350737113888315 2480340730668792245 := by
  exact
    tick_tile 271 1574 (by decide)
      (packed_gain_4096 2478656 2482752 9 271 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 288 primes in (2482752, 2486848].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2482752 :
    ThetaTickBand 6 2482752 2486848 2480340730668792245 2484581494299404597 := by
  exact
    tick_tile 288 1575 (by decide)
      (packed_gain_4096 2482752 2486848 9 288 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 282 primes in (2486848, 2490944].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2486848 :
    ThetaTickBand 6 2486848 2490944 2484581494299404597 2488734373258520591 := by
  exact
    tick_tile 282 1576 (by decide)
      (packed_gain_4096 2486848 2490944 9 282 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 272 primes in (2490944, 2495040].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2490944 :
    ThetaTickBand 6 2490944 2495040 2488734373258520591 2492740436127666111 := by
  exact
    tick_tile 272 1578 (by decide)
      (packed_gain_4096 2490944 2495040 9 272 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 272 primes in (2495040, 2499136].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2495040 :
    ThetaTickBand 6 2495040 2499136 2492740436127666111 2496746945893858831 := by
  exact
    tick_tile 272 1579 (by decide)
      (packed_gain_4096 2495040 2499136 9 272 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 285 primes in (2499136, 2503232].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2499136 :
    ThetaTickBand 6 2499136 2503232 2496746945893858831 2500945410744297706 := by
  exact
    tick_tile 285 1580 (by decide)
      (packed_gain_4096 2499136 2503232 9 285 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 282 primes in (2503232, 2507328].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2503232 :
    ThetaTickBand 6 2503232 2507328 2500945410744297706 2505100143029265598 := by
  exact
    tick_tile 282 1582 (by decide)
      (packed_gain_4096 2503232 2507328 9 282 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 274 primes in (2507328, 2511424].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2507328 :
    ThetaTickBand 6 2507328 2511424 2505100143029265598 2509137458527974296 := by
  exact
    tick_tile 274 1583 (by decide)
      (packed_gain_4096 2507328 2511424 9 274 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 285 primes in (2511424, 2515520].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2511424 :
    ThetaTickBand 6 2511424 2515520 2509137458527974296 2513337321207970946 := by
  exact
    tick_tile 285 1584 (by decide)
      (packed_gain_4096 2511424 2515520 9 285 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 265 primes in (2515520, 2519616].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2515520 :
    ThetaTickBand 6 2515520 2519616 2513337321207970946 2517242888494037841 := by
  exact
    tick_tile 265 1586 (by decide)
      (packed_gain_4096 2515520 2519616 9 265 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 278 primes in (2519616, 2523712].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2519616 :
    ThetaTickBand 6 2519616 2523712 2517242888494037841 2521340501889832649 := by
  exact
    tick_tile 278 1587 (by decide)
      (packed_gain_4096 2519616 2523712 9 278 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 291 primes in (2523712, 2527808].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2523712 :
    ThetaTickBand 6 2523712 2527808 2521340501889832649 2525630202904249610 := by
  exact
    tick_tile 291 1588 (by decide)
      (packed_gain_4096 2523712 2527808 9 291 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 291 primes in (2527808, 2531904].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2527808 :
    ThetaTickBand 6 2527808 2531904 2525630202904249610 2529920375735175896 := by
  exact
    tick_tile 291 1589 (by decide)
      (packed_gain_4096 2527808 2531904 9 291 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 267 primes in (2531904, 2536000].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2531904 :
    ThetaTickBand 6 2531904 2536000 2529920375735175896 2533857152060545550 := by
  exact
    tick_tile 267 1591 (by decide)
      (packed_gain_4096 2531904 2536000 9 267 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 271 primes in (2536000, 2540096].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2536000 :
    ThetaTickBand 6 2536000 2540096 2533857152060545550 2537853344231454299 := by
  exact
    tick_tile 271 1592 (by decide)
      (packed_gain_4096 2536000 2540096 9 271 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 270 primes in (2540096, 2544192].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2540096 :
    ThetaTickBand 6 2540096 2544192 2537853344231454299 2541835225882507619 := by
  exact
    tick_tile 270 1593 (by decide)
      (packed_gain_4096 2540096 2544192 9 270 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 269 primes in (2544192, 2548288].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2544192 :
    ThetaTickBand 6 2544192 2548288 2541835225882507619 2545802793059523545 := by
  exact
    tick_tile 269 1595 (by decide)
      (packed_gain_4096 2544192 2548288 9 269 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 280 primes in (2548288, 2552384].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2548288 :
    ThetaTickBand 6 2548288 2552384 2545802793059523545 2549933052954804785 := by
  exact
    tick_tile 280 1596 (by decide)
      (packed_gain_4096 2548288 2552384 9 280 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 288 primes in (2552384, 2556480].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2552384 :
    ThetaTickBand 6 2552384 2556480 2549933052954804785 2554181782553571761 := by
  exact
    tick_tile 288 1597 (by decide)
      (packed_gain_4096 2552384 2556480 9 288 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 274 primes in (2556480, 2560576].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2556480 :
    ThetaTickBand 6 2556480 2560576 2554181782553571761 2558224417426020535 := by
  exact
    tick_tile 274 1598 (by decide)
      (packed_gain_4096 2556480 2560576 9 274 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 285 primes in (2560576, 2564672].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2560576 :
    ThetaTickBand 6 2560576 2564672 2558224417426020535 2562429804120912040 := by
  exact
    tick_tile 285 1600 (by decide)
      (packed_gain_4096 2560576 2564672 9 285 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 276 primes in (2564672, 2568768].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2564672 :
    ThetaTickBand 6 2564672 2568768 2562429804120912040 2566502830275475588 := by
  exact
    tick_tile 276 1601 (by decide)
      (packed_gain_4096 2564672 2568768 9 276 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 279 primes in (2568768, 2572864].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2568768 :
    ThetaTickBand 6 2568768 2572864 2566502830275475588 2570620573676752927 := by
  exact
    tick_tile 279 1602 (by decide)
      (packed_gain_4096 2568768 2572864 9 279 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [2441792, 2572864] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window2441792 :
    ThetaTickBand 6 2441792 2572864 2439548819319884119 2570620573676752927 := by
  have hllll := tick_join cell2441792 cell2445888
  have hlllr := tick_join cell2449984 cell2454080
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell2458176 cell2462272
  have hllrr := tick_join cell2466368 cell2470464
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell2474560 cell2478656
  have hlrlr := tick_join cell2482752 cell2486848
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell2490944 cell2495040
  have hlrrr := tick_join cell2499136 cell2503232
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell2507328 cell2511424
  have hrllr := tick_join cell2515520 cell2519616
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell2523712 cell2527808
  have hrlrr := tick_join cell2531904 cell2536000
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell2540096 cell2544192
  have hrrlr := tick_join cell2548288 cell2552384
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell2556480 cell2560576
  have hrrrr := tick_join cell2564672 cell2568768
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
