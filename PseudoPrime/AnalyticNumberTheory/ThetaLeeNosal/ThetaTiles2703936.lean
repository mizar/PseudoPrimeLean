/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis4096

/-! # Packed theta tiles from 2703936 to 2863680 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 287 primes in (2703936, 2708032].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2703936 :
    ThetaTickBand 6 2703936 2708032 2701968326758938734 2706218859601542446 := by
  exact
    tick_tile 287 1644 (by decide)
      (packed_gain_4096 2703936 2708032 9 287 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 276 primes in (2708032, 2712128].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2708032 :
    ThetaTickBand 6 2708032 2712128 2706218859601542446 2710306897790943866 := by
  exact
    tick_tile 276 1645 (by decide)
      (packed_gain_4096 2708032 2712128 9 276 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 281 primes in (2712128, 2716224].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2712128 :
    ThetaTickBand 6 2712128 2716224 2710306897790943866 2714469419313650635 := by
  exact
    tick_tile 281 1646 (by decide)
      (packed_gain_4096 2712128 2716224 9 281 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 293 primes in (2716224, 2720320].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2716224 :
    ThetaTickBand 6 2716224 2720320 2714469419313650635 2718810141887577476 := by
  exact
    tick_tile 293 1648 (by decide)
      (packed_gain_4096 2716224 2720320 9 293 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 518 primes in (2720320, 2728512].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2720320 :
    ThetaTickBand 6 2720320 2728512 2718810141887577476 2726484964281257638 := by
  exact
    tick_tile 518 1649 (by decide)
      (packed_gain_4096 2720320 2728512 10 518 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 291 primes in (2728512, 2732608].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2728512 :
    ThetaTickBand 6 2728512 2732608 2726484964281257638 2730797370613462075 := by
  exact
    tick_tile 291 1651 (by decide)
      (packed_gain_4096 2728512 2732608 9 291 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 252 primes in (2732608, 2736704].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2732608 :
    ThetaTickBand 6 2732608 2736704 2730797370613462075 2734532203496865739 := by
  exact
    tick_tile 252 1653 (by decide)
      (packed_gain_4096 2732608 2736704 9 252 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 278 primes in (2736704, 2740800].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2736704 :
    ThetaTickBand 6 2736704 2740800 2734532203496865739 2738652792541502515 := by
  exact
    tick_tile 278 1654 (by decide)
      (packed_gain_4096 2736704 2740800 9 278 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 286 primes in (2740800, 2744896].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2740800 :
    ThetaTickBand 6 2740800 2744896 2738652792541502515 2742892387262831911 := by
  exact
    tick_tile 286 1655 (by decide)
      (packed_gain_4096 2740800 2744896 9 286 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 270 primes in (2744896, 2748992].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2744896 :
    ThetaTickBand 6 2744896 2748992 2742892387262831911 2746895204886900961 := by
  exact
    tick_tile 270 1656 (by decide)
      (packed_gain_4096 2744896 2748992 9 270 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 272 primes in (2748992, 2753088].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2748992 :
    ThetaTickBand 6 2748992 2753088 2746895204886900961 2750928078392219777 := by
  exact
    tick_tile 272 1658 (by decide)
      (packed_gain_4096 2748992 2753088 9 272 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 269 primes in (2753088, 2757184].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2753088 :
    ThetaTickBand 6 2753088 2757184 2750928078392219777 2754916873270625188 := by
  exact
    tick_tile 269 1659 (by decide)
      (packed_gain_4096 2753088 2757184 9 269 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 283 primes in (2757184, 2761280].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2757184 :
    ThetaTickBand 6 2757184 2761280 2754916873270625188 2759113684150996125 := by
  exact
    tick_tile 283 1660 (by decide)
      (packed_gain_4096 2757184 2761280 9 283 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 279 primes in (2761280, 2765376].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2761280 :
    ThetaTickBand 6 2761280 2765376 2759113684150996125 2763251590314617553 := by
  exact
    tick_tile 279 1661 (by decide)
      (packed_gain_4096 2761280 2765376 9 279 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 283 primes in (2765376, 2769472].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2765376 :
    ThetaTickBand 6 2765376 2769472 2763251590314617553 2767449240773906887 := by
  exact
    tick_tile 283 1662 (by decide)
      (packed_gain_4096 2765376 2769472 9 283 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 267 primes in (2769472, 2773568].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2769472 :
    ThetaTickBand 6 2769472 2773568 2767449240773906887 2771409963407932699 := by
  exact
    tick_tile 267 1664 (by decide)
      (packed_gain_4096 2769472 2773568 9 267 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 277 primes in (2773568, 2777664].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2773568 :
    ThetaTickBand 6 2773568 2777664 2771409963407932699 2775519437069483218 := by
  exact
    tick_tile 277 1665 (by decide)
      (packed_gain_4096 2773568 2777664 9 277 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 269 primes in (2777664, 2781760].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2777664 :
    ThetaTickBand 6 2777664 2781760 2775519437069483218 2779510622508739288 := by
  exact
    tick_tile 269 1666 (by decide)
      (packed_gain_4096 2777664 2781760 9 269 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 282 primes in (2781760, 2785856].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2781760 :
    ThetaTickBand 6 2781760 2785856 2779510622508739288 2783695106011687540 := by
  exact
    tick_tile 282 1667 (by decide)
      (packed_gain_4096 2781760 2785856 9 282 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 263 primes in (2785856, 2789952].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2785856 :
    ThetaTickBand 6 2785856 2789952 2783695106011687540 2787598043148166585 := by
  exact
    tick_tile 263 1669 (by decide)
      (packed_gain_4096 2785856 2789952 9 263 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 273 primes in (2789952, 2794048].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2789952 :
    ThetaTickBand 6 2789952 2794048 2787598043148166585 2791649781962630653 := by
  exact
    tick_tile 273 1670 (by decide)
      (packed_gain_4096 2789952 2794048 9 273 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 271 primes in (2794048, 2798144].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2794048 :
    ThetaTickBand 6 2794048 2798144 2791649781962630653 2795672235197232372 := by
  exact
    tick_tile 271 1671 (by decide)
      (packed_gain_4096 2794048 2798144 9 271 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 289 primes in (2798144, 2802240].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2798144 :
    ThetaTickBand 6 2798144 2802240 2795672235197232372 2799962285697264487 := by
  exact
    tick_tile 289 1672 (by decide)
      (packed_gain_4096 2798144 2802240 9 289 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 288 primes in (2802240, 2806336].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2802240 :
    ThetaTickBand 6 2802240 2806336 2799962285697264487 2804237912879459239 := by
  exact
    tick_tile 288 1673 (by decide)
      (packed_gain_4096 2802240 2806336 9 288 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 289 primes in (2806336, 2810432].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2806336 :
    ThetaTickBand 6 2806336 2810432 2804237912879459239 2808528807959278844 := by
  exact
    tick_tile 289 1675 (by decide)
      (packed_gain_4096 2806336 2810432 9 289 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 287 primes in (2810432, 2814528].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2810432 :
    ThetaTickBand 6 2810432 2814528 2808528807959278844 2812790426677620927 := by
  exact
    tick_tile 287 1676 (by decide)
      (packed_gain_4096 2810432 2814528 9 287 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 568 primes in (2814528, 2822720].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2814528 :
    ThetaTickBand 6 2814528 2822720 2812790426677620927 2821225397863247855 := by
  exact
    tick_tile 568 1677 (by decide)
      (packed_gain_4096 2814528 2822720 10 568 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 534 primes in (2822720, 2830912].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2822720 :
    ThetaTickBand 6 2822720 2830912 2821225397863247855 2829157012812532331 := by
  exact
    tick_tile 534 1680 (by decide)
      (packed_gain_4096 2822720 2830912 10 534 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 583 primes in (2830912, 2839104].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2830912 :
    ThetaTickBand 6 2830912 2839104 2829157012812532331 2837818124620464475 := by
  exact
    tick_tile 583 1682 (by decide)
      (packed_gain_4096 2830912 2839104 10 583 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 541 primes in (2839104, 2847296].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2839104 :
    ThetaTickBand 6 2839104 2847296 2837818124620464475 2845856843041111903 := by
  exact
    tick_tile 541 1684 (by decide)
      (packed_gain_4096 2839104 2847296 10 541 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 562 primes in (2847296, 2855488].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2847296 :
    ThetaTickBand 6 2847296 2855488 2845856843041111903 2854209219578707211 := by
  exact
    tick_tile 562 1687 (by decide)
      (packed_gain_4096 2847296 2855488 10 562 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 526 primes in (2855488, 2863680].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2855488 :
    ThetaTickBand 6 2855488 2863680 2854209219578707211 2862028079415087007 := by
  exact
    tick_tile 526 1689 (by decide)
      (packed_gain_4096 2855488 2863680 10 526 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [2703936, 2863680] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window2703936 :
    ThetaTickBand 6 2703936 2863680 2701968326758938734 2862028079415087007 := by
  have hllll := tick_join cell2703936 cell2708032
  have hlllr := tick_join cell2712128 cell2716224
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell2720320 cell2728512
  have hllrr := tick_join cell2732608 cell2736704
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell2740800 cell2744896
  have hlrlr := tick_join cell2748992 cell2753088
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell2757184 cell2761280
  have hlrrr := tick_join cell2765376 cell2769472
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell2773568 cell2777664
  have hrllr := tick_join cell2781760 cell2785856
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell2789952 cell2794048
  have hrlrr := tick_join cell2798144 cell2802240
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell2806336 cell2810432
  have hrrlr := tick_join cell2814528 cell2822720
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell2830912 cell2839104
  have hrrrr := tick_join cell2847296 cell2855488
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
