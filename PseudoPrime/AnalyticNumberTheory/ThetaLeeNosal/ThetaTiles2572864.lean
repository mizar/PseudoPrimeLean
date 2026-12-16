/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis4096

/-! # Packed theta tiles from 2572864 to 2703936 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 284 primes in (2572864, 2576960].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2572864 :
    ThetaTickBand 6 2572864 2576960 2570620573676752927 2574812564235475759 := by
  exact
    tick_tile 284 1604 (by decide)
      (packed_gain_4096 2572864 2576960 9 284 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 288 primes in (2576960, 2581056].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2576960 :
    ThetaTickBand 6 2576960 2581056 2574812564235475759 2579064055020790543 := by
  exact
    tick_tile 288 1605 (by decide)
      (packed_gain_4096 2576960 2581056 9 288 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 288 primes in (2581056, 2585152].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2581056 :
    ThetaTickBand 6 2581056 2585152 2579064055020790543 2583316003172507119 := by
  exact
    tick_tile 288 1606 (by decide)
      (packed_gain_4096 2581056 2585152 9 288 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 276 primes in (2585152, 2589248].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2585152 :
    ThetaTickBand 6 2585152 2589248 2583316003172507119 2587391224418544043 := by
  exact
    tick_tile 276 1607 (by decide)
      (packed_gain_4096 2585152 2589248 9 276 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 266 primes in (2589248, 2593344].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2589248 :
    ThetaTickBand 6 2589248 2593344 2587391224418544043 2591319213783285737 := by
  exact
    tick_tile 266 1609 (by decide)
      (packed_gain_4096 2589248 2593344 9 266 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 287 primes in (2593344, 2597440].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2593344 :
    ThetaTickBand 6 2593344 2597440 2591319213783285737 2595557761138653146 := by
  exact
    tick_tile 287 1610 (by decide)
      (packed_gain_4096 2593344 2597440 9 287 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 271 primes in (2597440, 2601536].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2597440 :
    ThetaTickBand 6 2597440 2601536 2595557761138653146 2599560440756211170 := by
  exact
    tick_tile 271 1611 (by decide)
      (packed_gain_4096 2597440 2601536 9 271 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 272 primes in (2601536, 2605632].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2601536 :
    ThetaTickBand 6 2601536 2605632 2599560440756211170 2603578318873647266 := by
  exact
    tick_tile 272 1612 (by decide)
      (packed_gain_4096 2601536 2605632 9 272 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 270 primes in (2605632, 2609728].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2605632 :
    ThetaTickBand 6 2605632 2609728 2603578318873647266 2607567078390130406 := by
  exact
    tick_tile 270 1614 (by decide)
      (packed_gain_4096 2605632 2609728 9 270 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 273 primes in (2609728, 2613824].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2609728 :
    ThetaTickBand 6 2609728 2613824 2607567078390130406 2611600586094178865 := by
  exact
    tick_tile 273 1615 (by decide)
      (packed_gain_4096 2609728 2613824 9 273 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 295 primes in (2613824, 2617920].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2613824 :
    ThetaTickBand 6 2613824 2617920 2611600586094178865 2615959600797076900 := by
  exact
    tick_tile 295 1616 (by decide)
      (packed_gain_4096 2613824 2617920 9 295 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 260 primes in (2617920, 2622016].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2617920 :
    ThetaTickBand 6 2617920 2622016 2615959600797076900 2619801851154646160 := by
  exact
    tick_tile 260 1617 (by decide)
      (packed_gain_4096 2617920 2622016 9 260 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 283 primes in (2622016, 2626112].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2622016 :
    ThetaTickBand 6 2622016 2626112 2619801851154646160 2623984436649515585 := by
  exact
    tick_tile 283 1619 (by decide)
      (packed_gain_4096 2622016 2626112 9 283 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 268 primes in (2626112, 2630208].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2626112 :
    ThetaTickBand 6 2626112 2630208 2623984436649515585 2627945748664543917 := by
  exact
    tick_tile 268 1620 (by decide)
      (packed_gain_4096 2626112 2630208 9 268 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 297 primes in (2630208, 2634304].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2630208 :
    ThetaTickBand 6 2630208 2634304 2627945748664543917 2632336172986920966 := by
  exact
    tick_tile 297 1621 (by decide)
      (packed_gain_4096 2630208 2634304 9 297 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 264 primes in (2634304, 2638400].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2634304 :
    ThetaTickBand 6 2634304 2638400 2632336172986920966 2636239183182624222 := by
  exact
    tick_tile 264 1623 (by decide)
      (packed_gain_4096 2634304 2638400 9 264 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 281 primes in (2638400, 2642496].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2638400 :
    ThetaTickBand 6 2638400 2642496 2636239183182624222 2640393960145226676 := by
  exact
    tick_tile 281 1624 (by decide)
      (packed_gain_4096 2638400 2642496 9 281 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 282 primes in (2642496, 2646592].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2642496 :
    ThetaTickBand 6 2642496 2646592 2640393960145226676 2644563960221008482 := by
  exact
    tick_tile 282 1625 (by decide)
      (packed_gain_4096 2642496 2646592 9 282 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 284 primes in (2646592, 2650688].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2646592 :
    ThetaTickBand 6 2646592 2650688 2644563960221008482 2648763974604432666 := by
  exact
    tick_tile 284 1626 (by decide)
      (packed_gain_4096 2646592 2650688 9 284 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 277 primes in (2650688, 2654784].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2650688 :
    ThetaTickBand 6 2650688 2654784 2648763974604432666 2652860895828223017 := by
  exact
    tick_tile 277 1628 (by decide)
      (packed_gain_4096 2650688 2654784 9 277 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 293 primes in (2654784, 2658880].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2654784 :
    ThetaTickBand 6 2654784 2658880 2652860895828223017 2657194914668173666 := by
  exact
    tick_tile 293 1629 (by decide)
      (packed_gain_4096 2654784 2658880 9 293 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 265 primes in (2658880, 2662976].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2658880 :
    ThetaTickBand 6 2658880 2662976 2657194914668173666 2661115169531507171 := by
  exact
    tick_tile 265 1630 (by decide)
      (packed_gain_4096 2658880 2662976 9 265 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 284 primes in (2662976, 2667072].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2662976 :
    ThetaTickBand 6 2662976 2667072 2661115169531507171 2665316936337416711 := by
  exact
    tick_tile 284 1631 (by decide)
      (packed_gain_4096 2662976 2667072 9 284 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 251 primes in (2667072, 2671168].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2667072 :
    ThetaTickBand 6 2667072 2671168 2665316936337416711 2669030855343442308 := by
  exact
    tick_tile 251 1633 (by decide)
      (packed_gain_4096 2667072 2671168 9 251 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 282 primes in (2671168, 2675264].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2671168 :
    ThetaTickBand 6 2671168 2675264 2669030855343442308 2673203898152149572 := by
  exact
    tick_tile 282 1634 (by decide)
      (packed_gain_4096 2671168 2675264 9 282 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 270 primes in (2675264, 2679360].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2675264 :
    ThetaTickBand 6 2675264 2679360 2673203898152149572 2677199778213681342 := by
  exact
    tick_tile 270 1635 (by decide)
      (packed_gain_4096 2675264 2679360 9 270 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 276 primes in (2679360, 2683456].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2679360 :
    ThetaTickBand 6 2679360 2683456 2677199778213681342 2681284877668477086 := by
  exact
    tick_tile 276 1636 (by decide)
      (packed_gain_4096 2679360 2683456 9 276 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 284 primes in (2683456, 2687552].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2683456 :
    ThetaTickBand 6 2683456 2687552 2681284877668477086 2685488819401907490 := by
  exact
    tick_tile 284 1638 (by decide)
      (packed_gain_4096 2683456 2687552 9 284 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 287 primes in (2687552, 2691648].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2687552 :
    ThetaTickBand 6 2687552 2691648 2685488819401907490 2689737607955020118 := by
  exact
    tick_tile 287 1639 (by decide)
      (packed_gain_4096 2687552 2691648 9 287 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 276 primes in (2691648, 2695744].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2691648 :
    ThetaTickBand 6 2691648 2695744 2689737607955020118 2693823971274668618 := by
  exact
    tick_tile 276 1640 (by decide)
      (packed_gain_4096 2691648 2695744 9 276 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 284 primes in (2695744, 2699840].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2695744 :
    ThetaTickBand 6 2695744 2699840 2693823971274668618 2698029211752029862 := by
  exact
    tick_tile 284 1641 (by decide)
      (packed_gain_4096 2695744 2699840 9 284 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 266 primes in (2699840, 2703936].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2699840 :
    ThetaTickBand 6 2699840 2703936 2698029211752029862 2701968326758938734 := by
  exact
    tick_tile 266 1643 (by decide)
      (packed_gain_4096 2699840 2703936 9 266 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [2572864, 2703936] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window2572864 :
    ThetaTickBand 6 2572864 2703936 2570620573676752927 2701968326758938734 := by
  have hllll := tick_join cell2572864 cell2576960
  have hlllr := tick_join cell2581056 cell2585152
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell2589248 cell2593344
  have hllrr := tick_join cell2597440 cell2601536
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell2605632 cell2609728
  have hlrlr := tick_join cell2613824 cell2617920
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell2622016 cell2626112
  have hlrrr := tick_join cell2630208 cell2634304
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell2638400 cell2642496
  have hrllr := tick_join cell2646592 cell2650688
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell2654784 cell2658880
  have hrlrr := tick_join cell2662976 cell2667072
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell2671168 cell2675264
  have hrrlr := tick_join cell2679360 cell2683456
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell2687552 cell2691648
  have hrrrr := tick_join cell2695744 cell2699840
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
