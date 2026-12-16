/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis4096

/-! # Packed theta tiles from 3007040 to 3269184 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 556 primes in (3007040, 3015232].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3007040 :
    ThetaTickBand 7 3007040 3015232 3004967848934055844 3013261403071304456 := by
  exact
    tick_tile 556 1734 (by decide)
      (packed_gain_4096 3007040 3015232 10 556 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 526 primes in (3015232, 3023424].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3015232 :
    ThetaTickBand 7 3015232 3023424 3013261403071304456 3021108895608856956 := by
  exact
    tick_tile 526 1736 (by decide)
      (packed_gain_4096 3015232 3023424 10 526 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 549 primes in (3023424, 3031616].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3023424 :
    ThetaTickBand 7 3023424 3031616 3021108895608856956 3029301018990902412 := by
  exact
    tick_tile 549 1738 (by decide)
      (packed_gain_4096 3023424 3031616 10 549 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 533 primes in (3031616, 3039808].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3031616 :
    ThetaTickBand 7 3031616 3039808 3029301018990902412 3037255834153878171 := by
  exact
    tick_tile 533 1741 (by decide)
      (packed_gain_4096 3031616 3039808 10 533 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 560 primes in (3039808, 3048000].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3039808 :
    ThetaTickBand 7 3039808 3048000 3037255834153878171 3045615124797686331 := by
  exact
    tick_tile 560 1743 (by decide)
      (packed_gain_4096 3039808 3048000 10 560 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 530 primes in (3048000, 3056192].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3048000 :
    ThetaTickBand 7 3048000 3056192 3045615124797686331 3053528022544355821 := by
  exact
    tick_tile 530 1745 (by decide)
      (packed_gain_4096 3048000 3056192 10 530 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 541 primes in (3056192, 3064384].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3056192 :
    ThetaTickBand 7 3056192 3064384 3053528022544355821 3061606602095192486 := by
  exact
    tick_tile 541 1748 (by decide)
      (packed_gain_4096 3056192 3064384 10 541 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 560 primes in (3064384, 3072576].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3064384 :
    ThetaTickBand 7 3064384 3072576 3061606602095192486 3069970401259462406 := by
  exact
    tick_tile 560 1750 (by decide)
      (packed_gain_4096 3064384 3072576 10 560 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 559 primes in (3072576, 3080768].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3072576 :
    ThetaTickBand 7 3072576 3080768 3069970401259462406 3078320756969039144 := by
  exact
    tick_tile 559 1752 (by decide)
      (packed_gain_4096 3072576 3080768 10 559 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 564 primes in (3080768, 3088960].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3080768 :
    ThetaTickBand 7 3080768 3088960 3078320756969039144 3086747305832653760 := by
  exact
    tick_tile 564 1755 (by decide)
      (packed_gain_4096 3080768 3088960 10 564 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 555 primes in (3088960, 3097152].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3088960 :
    ThetaTickBand 7 3088960 3097152 3086747305832653760 3095040862315950455 := by
  exact
    tick_tile 555 1757 (by decide)
      (packed_gain_4096 3088960 3097152 10 555 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 530 primes in (3097152, 3105344].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3097152 :
    ThetaTickBand 7 3097152 3105344 3095040862315950455 3102962238861447025 := by
  exact
    tick_tile 530 1759 (by decide)
      (packed_gain_4096 3097152 3105344 10 530 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 548 primes in (3105344, 3113536].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3105344 :
    ThetaTickBand 7 3105344 3113536 3102962238861447025 3111154090773413921 := by
  exact
    tick_tile 548 1762 (by decide)
      (packed_gain_4096 3105344 3113536 10 548 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 566 primes in (3113536, 3121728].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3113536 :
    ThetaTickBand 7 3113536 3121728 3111154090773413921 3119616509138519155 := by
  exact
    tick_tile 566 1764 (by decide)
      (packed_gain_4096 3113536 3121728 10 566 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 539 primes in (3121728, 3129920].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3121728 :
    ThetaTickBand 7 3121728 3129920 3119616509138519155 3127676659321517145 := by
  exact
    tick_tile 539 1766 (by decide)
      (packed_gain_4096 3121728 3129920 10 539 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 541 primes in (3129920, 3138112].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3129920 :
    ThetaTickBand 7 3129920 3138112 3127676659321517145 3135768134811413689 := by
  exact
    tick_tile 541 1769 (by decide)
      (packed_gain_4096 3129920 3138112 10 541 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 543 primes in (3138112, 3146304].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3138112 :
    ThetaTickBand 7 3138112 3146304 3135768134811413689 3143890942248082435 := by
  exact
    tick_tile 543 1771 (by decide)
      (packed_gain_4096 3138112 3146304 10 543 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 572 primes in (3146304, 3154496].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3146304 :
    ThetaTickBand 7 3146304 3154496 3143890942248082435 3152449056949533607 := by
  exact
    tick_tile 572 1773 (by decide)
      (packed_gain_4096 3146304 3154496 10 572 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 516 primes in (3154496, 3162688].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3154496 :
    ThetaTickBand 7 3154496 3162688 3152449056949533607 3160170656021903731 := by
  exact
    tick_tile 516 1776 (by decide)
      (packed_gain_4096 3154496 3162688 10 516 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 562 primes in (3162688, 3170880].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3162688 :
    ThetaTickBand 7 3162688 3170880 3160170656021903731 3168582072258224935 := by
  exact
    tick_tile 562 1778 (by decide)
      (packed_gain_4096 3162688 3170880 10 562 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 555 primes in (3170880, 3179072].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3170880 :
    ThetaTickBand 7 3170880 3179072 3168582072258224935 3176890155603181345 := by
  exact
    tick_tile 555 1780 (by decide)
      (packed_gain_4096 3170880 3179072 10 555 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 550 primes in (3179072, 3187264].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3179072 :
    ThetaTickBand 7 3179072 3187264 3176890155603181345 3185124810325099695 := by
  exact
    tick_tile 550 1782 (by decide)
      (packed_gain_4096 3179072 3187264 10 550 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 556 primes in (3187264, 3195456].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3187264 :
    ThetaTickBand 7 3187264 3195456 3185124810325099695 3193450728327756539 := by
  exact
    tick_tile 556 1785 (by decide)
      (packed_gain_4096 3187264 3195456 10 556 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 576 primes in (3195456, 3203648].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3195456 :
    ThetaTickBand 7 3195456 3203648 3193450728327756539 3202077618024712955 := by
  exact
    tick_tile 576 1787 (by decide)
      (packed_gain_4096 3195456 3203648 10 576 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 554 primes in (3203648, 3211840].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3203648 :
    ThetaTickBand 7 3203648 3211840 3202077618024712955 3210376426485731801 := by
  exact
    tick_tile 554 1789 (by decide)
      (packed_gain_4096 3203648 3211840 10 554 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 543 primes in (3211840, 3220032].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3211840 :
    ThetaTickBand 7 3211840 3220032 3210376426485731801 3218511845000725913 := by
  exact
    tick_tile 543 1792 (by decide)
      (packed_gain_4096 3211840 3220032 10 543 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 556 primes in (3220032, 3228224].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3220032 :
    ThetaTickBand 7 3220032 3228224 3218511845000725913 3226843450428529165 := by
  exact
    tick_tile 556 1794 (by decide)
      (packed_gain_4096 3220032 3228224 10 556 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 553 primes in (3228224, 3236416].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3228224 :
    ThetaTickBand 7 3228224 3236416 3226843450428529165 3235131506213892897 := by
  exact
    tick_tile 553 1796 (by decide)
      (packed_gain_4096 3228224 3236416 10 553 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 539 primes in (3236416, 3244608].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3236416 :
    ThetaTickBand 7 3236416 3244608 3235131506213892897 3243211103786394660 := by
  exact
    tick_tile 539 1799 (by decide)
      (packed_gain_4096 3236416 3244608 10 539 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 546 primes in (3244608, 3252800].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3244608 :
    ThetaTickBand 7 3244608 3252800 3243211103786394660 3251397011368583724 := by
  exact
    tick_tile 546 1801 (by decide)
      (packed_gain_4096 3244608 3252800 10 546 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 554 primes in (3252800, 3260992].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3252800 :
    ThetaTickBand 7 3252800 3260992 3251397011368583724 3259704255776708808 := by
  exact
    tick_tile 554 1803 (by decide)
      (packed_gain_4096 3252800 3260992 10 554 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 545 primes in (3260992, 3269184].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3260992 :
    ThetaTickBand 7 3260992 3269184 3259704255776708808 3267877915500665943 := by
  exact
    tick_tile 545 1805 (by decide)
      (packed_gain_4096 3260992 3269184 10 545 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [3007040, 3269184] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window3007040 :
    ThetaTickBand 7 3007040 3269184 3004967848934055844 3267877915500665943 := by
  have hllll := tick_join cell3007040 cell3015232
  have hlllr := tick_join cell3023424 cell3031616
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell3039808 cell3048000
  have hllrr := tick_join cell3056192 cell3064384
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell3072576 cell3080768
  have hlrlr := tick_join cell3088960 cell3097152
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell3105344 cell3113536
  have hlrrr := tick_join cell3121728 cell3129920
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell3138112 cell3146304
  have hrllr := tick_join cell3154496 cell3162688
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell3170880 cell3179072
  have hrlrr := tick_join cell3187264 cell3195456
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell3203648 cell3211840
  have hrrlr := tick_join cell3220032 cell3228224
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell3236416 cell3244608
  have hrrrr := tick_join cell3252800 cell3260992
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
