/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis4096

/-! # Packed theta tiles from 7529024 to 7807552 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 540 primes in (7529024, 7537216].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7529024 :
    ThetaTickBand 7 7529024 7537216 7525123205166668574 7533673714110582594 := by
  exact
    tick_tile 540 2743 (by decide)
      (packed_gain_4096 7529024 7537216 10 540 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 525 primes in (7537216, 7545408].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7537216 :
    ThetaTickBand 7 7537216 7545408 7533673714110582594 7541987279796650019 := by
  exact
    tick_tile 525 2745 (by decide)
      (packed_gain_4096 7537216 7545408 10 525 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 529 primes in (7545408, 7553600].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7545408 :
    ThetaTickBand 7 7545408 7553600 7541987279796650019 7550364761528593530 := by
  exact
    tick_tile 529 2746 (by decide)
      (packed_gain_4096 7545408 7553600 10 529 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 515 primes in (7553600, 7561792].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7553600 :
    ThetaTickBand 7 7553600 7561792 7550364761528593530 7558521091736182035 := by
  exact
    tick_tile 515 2748 (by decide)
      (packed_gain_4096 7553600 7561792 10 515 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 511 primes in (7561792, 7569984].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7561792 :
    ThetaTickBand 7 7561792 7569984 7558521091736182035 7566614625619152137 := by
  exact
    tick_tile 511 2749 (by decide)
      (packed_gain_4096 7561792 7569984 10 511 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 502 primes in (7569984, 7578176].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7569984 :
    ThetaTickBand 7 7569984 7578176 7566614625619152137 7574566155393947345 := by
  exact
    tick_tile 502 2751 (by decide)
      (packed_gain_4096 7569984 7578176 10 502 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 498 primes in (7578176, 7586368].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7578176 :
    ThetaTickBand 7 7578176 7586368 7574566155393947345 7582454864892014579 := by
  exact
    tick_tile 498 2752 (by decide)
      (packed_gain_4096 7578176 7586368 10 498 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 538 primes in (7586368, 7594560].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7586368 :
    ThetaTickBand 7 7586368 7594560 7582454864892014579 7590977786809613101 := by
  exact
    tick_tile 538 2754 (by decide)
      (packed_gain_4096 7586368 7594560 10 538 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 536 primes in (7594560, 7602752].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7594560 :
    ThetaTickBand 7 7594560 7602752 7590977786809613101 7599469603332376869 := by
  exact
    tick_tile 536 2755 (by decide)
      (packed_gain_4096 7594560 7602752 10 536 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 534 primes in (7602752, 7610944].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7602752 :
    ThetaTickBand 7 7602752 7610944 7599469603332376869 7607930310463581771 := by
  exact
    tick_tile 534 2757 (by decide)
      (packed_gain_4096 7602752 7610944 10 534 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 500 primes in (7610944, 7619136].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7610944 :
    ThetaTickBand 7 7610944 7619136 7607930310463581771 7615852859348040771 := by
  exact
    tick_tile 500 2758 (by decide)
      (packed_gain_4096 7610944 7619136 10 500 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 531 primes in (7619136, 7627328].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7619136 :
    ThetaTickBand 7 7619136 7627328 7615852859348040771 7624267177493368161 := by
  exact
    tick_tile 531 2760 (by decide)
      (packed_gain_4096 7619136 7627328 10 531 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 514 primes in (7627328, 7635520].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7627328 :
    ThetaTickBand 7 7627328 7635520 7624267177493368161 7632412663033869455 := by
  exact
    tick_tile 514 2761 (by decide)
      (packed_gain_4096 7627328 7635520 10 514 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 504 primes in (7635520, 7643712].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7635520 :
    ThetaTickBand 7 7635520 7643712 7632412663033869455 7640400217106993591 := by
  exact
    tick_tile 504 2763 (by decide)
      (packed_gain_4096 7635520 7643712 10 504 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 522 primes in (7643712, 7651904].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7643712 :
    ThetaTickBand 7 7643712 7651904 7640400217106993591 7648673600698184423 := by
  exact
    tick_tile 522 2764 (by decide)
      (packed_gain_4096 7643712 7651904 10 522 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 524 primes in (7651904, 7660096].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7651904 :
    ThetaTickBand 7 7651904 7660096 7648673600698184423 7656979244342915063 := by
  exact
    tick_tile 524 2766 (by decide)
      (packed_gain_4096 7651904 7660096 10 524 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 511 primes in (7660096, 7668288].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7660096 :
    ThetaTickBand 7 7660096 7668288 7656979244342915063 7665079378690955966 := by
  exact
    tick_tile 511 2767 (by decide)
      (packed_gain_4096 7660096 7668288 10 511 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 513 primes in (7668288, 7676480].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7668288 :
    ThetaTickBand 7 7668288 7676480 7665079378690955966 7673211764401005275 := by
  exact
    tick_tile 513 2769 (by decide)
      (packed_gain_4096 7668288 7676480 10 513 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 517 primes in (7676480, 7684672].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7676480 :
    ThetaTickBand 7 7676480 7684672 7673211764401005275 7681408112492947032 := by
  exact
    tick_tile 517 2770 (by decide)
      (packed_gain_4096 7676480 7684672 10 517 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 535 primes in (7684672, 7692864].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7684672 :
    ThetaTickBand 7 7684672 7692864 7681408112492947032 7689890397232509027 := by
  exact
    tick_tile 535 2772 (by decide)
      (packed_gain_4096 7684672 7692864 10 535 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1019 primes in (7692864, 7709248].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7692864 :
    ThetaTickBand 7 7692864 7709248 7689890397232509027 7706047460635228065 := by
  exact
    tick_tile 1019 2773 (by decide)
      (packed_gain_4096 7692864 7709248 11 1019 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 530 primes in (7709248, 7717440].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7709248 :
    ThetaTickBand 7 7709248 7717440 7706047460635228065 7714452163685490485 := by
  exact
    tick_tile 530 2776 (by decide)
      (packed_gain_4096 7709248 7717440 10 530 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1020 primes in (7717440, 7733824].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7717440 :
    ThetaTickBand 7 7717440 7733824 7714452163685490485 7730628335639712125 := by
  exact
    tick_tile 1020 2778 (by decide)
      (packed_gain_4096 7717440 7733824 11 1020 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 507 primes in (7733824, 7742016].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7733824 :
    ThetaTickBand 7 7733824 7742016 7730628335639712125 7738669920434776088 := by
  exact
    tick_tile 507 2780 (by decide)
      (packed_gain_4096 7733824 7742016 10 507 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 506 primes in (7742016, 7750208].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7742016 :
    ThetaTickBand 7 7742016 7750208 7738669920434776088 7746696179808963142 := by
  exact
    tick_tile 506 2782 (by decide)
      (packed_gain_4096 7742016 7750208 10 506 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 521 primes in (7750208, 7758400].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7750208 :
    ThetaTickBand 7 7750208 7758400 7746696179808963142 7754960922761995208 := by
  exact
    tick_tile 521 2783 (by decide)
      (packed_gain_4096 7750208 7758400 10 521 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 510 primes in (7758400, 7766592].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7758400 :
    ThetaTickBand 7 7758400 7766592 7754960922761995208 7763051708965668908 := by
  exact
    tick_tile 510 2785 (by decide)
      (packed_gain_4096 7758400 7766592 10 510 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 529 primes in (7766592, 7774784].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7766592 :
    ThetaTickBand 7 7766592 7774784 7763051708965668908 7771444474878077907 := by
  exact
    tick_tile 529 2786 (by decide)
      (packed_gain_4096 7766592 7774784 10 529 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 510 primes in (7774784, 7782976].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7774784 :
    ThetaTickBand 7 7774784 7782976 7771444474878077907 7779536336931320187 := by
  exact
    tick_tile 510 2788 (by decide)
      (packed_gain_4096 7774784 7782976 10 510 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 487 primes in (7782976, 7791168].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7782976 :
    ThetaTickBand 7 7782976 7791168 7779536336931320187 7787263784718048868 := by
  exact
    tick_tile 487 2789 (by decide)
      (packed_gain_4096 7782976 7791168 10 487 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 521 primes in (7791168, 7799360].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7791168 :
    ThetaTickBand 7 7791168 7799360 7787263784718048868 7795531273844881682 := by
  exact
    tick_tile 521 2791 (by decide)
      (packed_gain_4096 7791168 7799360 10 521 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 524 primes in (7799360, 7807552].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7799360 :
    ThetaTickBand 7 7799360 7807552 7795531273844881682 7803846919108623690 := by
  exact
    tick_tile 524 2792 (by decide)
      (packed_gain_4096 7799360 7807552 10 524 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [7529024, 7807552] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window7529024 :
    ThetaTickBand 7 7529024 7807552 7525123205166668574 7803846919108623690 := by
  have hllll := tick_join cell7529024 cell7537216
  have hlllr := tick_join cell7545408 cell7553600
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell7561792 cell7569984
  have hllrr := tick_join cell7578176 cell7586368
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell7594560 cell7602752
  have hlrlr := tick_join cell7610944 cell7619136
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell7627328 cell7635520
  have hlrrr := tick_join cell7643712 cell7651904
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell7660096 cell7668288
  have hrllr := tick_join cell7676480 cell7684672
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell7692864 cell7709248
  have hrlrr := tick_join cell7717440 cell7733824
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell7742016 cell7750208
  have hrrlr := tick_join cell7758400 cell7766592
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell7774784 cell7782976
  have hrrrr := tick_join cell7791168 cell7799360
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
