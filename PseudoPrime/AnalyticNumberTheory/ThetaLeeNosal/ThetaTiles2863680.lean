/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis4096

/-! # Packed theta tiles from 2863680 to 3007040 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 546 primes in (2863680, 2871872].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2863680 :
    ThetaTickBand 6 2863680 2871872 2862028079415087007 2870145798117259177 := by
  exact
    tick_tile 546 1692 (by decide)
      (packed_gain_4096 2863680 2871872 10 546 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 538 primes in (2871872, 2880064].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2871872 :
    ThetaTickBand 6 2871872 2880064 2870145798117259177 2878146112241628579 := by
  exact
    tick_tile 538 1694 (by decide)
      (packed_gain_4096 2871872 2880064 10 538 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 558 primes in (2880064, 2888256].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2880064 :
    ThetaTickBand 6 2880064 2888256 2878146112241628579 2886445424566766379 := by
  exact
    tick_tile 558 1697 (by decide)
      (packed_gain_4096 2880064 2888256 10 558 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 540 primes in (2888256, 2896448].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2888256 :
    ThetaTickBand 6 2888256 2896448 2886445424566766379 2894478552811562439 := by
  exact
    tick_tile 540 1699 (by decide)
      (packed_gain_4096 2888256 2896448 10 540 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 550 primes in (2896448, 2904640].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2896448 :
    ThetaTickBand 6 2896448 2904640 2894478552811562439 2902662000439489439 := by
  exact
    tick_tile 550 1701 (by decide)
      (packed_gain_4096 2896448 2904640 10 550 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 549 primes in (2904640, 2912832].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2904640 :
    ThetaTickBand 6 2904640 2912832 2902662000439489439 2910832119557576513 := by
  exact
    tick_tile 549 1704 (by decide)
      (packed_gain_4096 2904640 2912832 10 549 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 555 primes in (2912832, 2921024].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2912832 :
    ThetaTickBand 6 2912832 2921024 2910832119557576513 2919093092546760653 := by
  exact
    tick_tile 555 1706 (by decide)
      (packed_gain_4096 2912832 2921024 10 555 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 543 primes in (2921024, 2929216].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2921024 :
    ThetaTickBand 6 2921024 2929216 2919093092546760653 2927176974679542668 := by
  exact
    tick_tile 543 1709 (by decide)
      (packed_gain_4096 2921024 2929216 10 543 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 552 primes in (2929216, 2937408].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2929216 :
    ThetaTickBand 6 2929216 2937408 2927176974679542668 2935396389402262364 := by
  exact
    tick_tile 552 1711 (by decide)
      (packed_gain_4096 2929216 2937408 10 552 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 541 primes in (2937408, 2945600].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2937408 :
    ThetaTickBand 6 2937408 2945600 2935396389402262364 2943453521867402871 := by
  exact
    tick_tile 541 1713 (by decide)
      (packed_gain_4096 2937408 2945600 10 541 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 272 primes in (2945600, 2949696].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2945600 :
    ThetaTickBand 6 2945600 2949696 2943453521867402871 2947505184860126823 := by
  exact
    tick_tile 272 1716 (by decide)
      (packed_gain_4096 2945600 2949696 9 272 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 272 primes in (2949696, 2953792].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2949696 :
    ThetaTickBand 6 2949696 2953792 2947505184860126823 2951557226706947543 := by
  exact
    tick_tile 272 1717 (by decide)
      (packed_gain_4096 2949696 2953792 9 272 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 264 primes in (2953792, 2957888].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2953792 :
    ThetaTickBand 6 2953792 2957888 2951557226706947543 2955490457192813543 := by
  exact
    tick_tile 264 1718 (by decide)
      (packed_gain_4096 2953792 2957888 9 264 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 277 primes in (2957888, 2961984].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2957888 :
    ThetaTickBand 6 2957888 2961984 2955490457192813543 2959617753328484324 := by
  exact
    tick_tile 277 1719 (by decide)
      (packed_gain_4096 2957888 2961984 9 277 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 288 primes in (2961984, 2966080].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2961984 :
    ThetaTickBand 6 2961984 2966080 2959617753328484324 2963909347843684196 := by
  exact
    tick_tile 288 1721 (by decide)
      (packed_gain_4096 2961984 2966080 9 288 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 276 primes in (2966080, 2970176].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2966080 :
    ThetaTickBand 6 2966080 2970176 2963909347843684196 2968022507315788268 := by
  exact
    tick_tile 276 1722 (by decide)
      (packed_gain_4096 2966080 2970176 9 276 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 264 primes in (2970176, 2974272].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2970176 :
    ThetaTickBand 6 2970176 2974272 2968022507315788268 2971957198070751500 := by
  exact
    tick_tile 264 1723 (by decide)
      (packed_gain_4096 2970176 2974272 9 264 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 275 primes in (2974272, 2978368].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2974272 :
    ThetaTickBand 6 2974272 2978368 2971957198070751500 2976056213226053050 := by
  exact
    tick_tile 275 1724 (by decide)
      (packed_gain_4096 2974272 2978368 9 275 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 283 primes in (2978368, 2982464].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2978368 :
    ThetaTickBand 6 2978368 2982464 2976056213226053050 2980274861888968339 := by
  exact
    tick_tile 283 1725 (by decide)
      (packed_gain_4096 2978368 2982464 9 283 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 288 primes in (2982464, 2986560].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2982464 :
    ThetaTickBand 6 2982464 2986560 2980274861888968339 2984568440735765395 := by
  exact
    tick_tile 288 1726 (by decide)
      (packed_gain_4096 2982464 2986560 9 288 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 534 primes in (2986560, 2994752].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2986560 :
    ThetaTickBand 6 2986560 2994752 2984568440735765395 2992530184280224681 := by
  exact
    tick_tile 534 1728 (by decide)
      (packed_gain_4096 2986560 2994752 10 534 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 287 primes in (2994752, 2998848].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2994752 :
    ThetaTickBand 6 2994752 2998848 2992530184280224681 2996810034688552756 := by
  exact
    tick_tile 287 1730 (by decide)
      (packed_gain_4096 2994752 2998848 9 287 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 547 primes in (2998848, 3007040].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2998848 :
    ThetaTickBand 6 2998848 3007040 2996810034688552756 3004967848934055844 := by
  exact
    tick_tile 547 1731 (by decide)
      (packed_gain_4096 2998848 3007040 10 547 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [2863680, 3007040] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window2863680 :
    ThetaTickBand 6 2863680 3007040 2862028079415087007 3004967848934055844 := by
  have hlll := tick_join cell2863680 cell2871872
  have hllrr := tick_join cell2888256 cell2896448
  have hllr := tick_join cell2880064 hllrr
  have hll := tick_join hlll hllr
  have hlrlr := tick_join cell2912832 cell2921024
  have hlrl := tick_join cell2904640 hlrlr
  have hlrrr := tick_join cell2937408 cell2945600
  have hlrr := tick_join cell2929216 hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrllr := tick_join cell2953792 cell2957888
  have hrll := tick_join cell2949696 hrllr
  have hrlrr := tick_join cell2966080 cell2970176
  have hrlr := tick_join cell2961984 hrlrr
  have hrl := tick_join hrll hrlr
  have hrrlr := tick_join cell2978368 cell2982464
  have hrrl := tick_join cell2974272 hrrlr
  have hrrrr := tick_join cell2994752 cell2998848
  have hrrr := tick_join cell2986560 hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
