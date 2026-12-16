/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis4096

/-! # Packed theta tiles from 6939200 to 7250496 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 505 primes in (6939200, 6947392].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6939200 :
    ThetaTickBand 7 6939200 6947392 6936509622472598915 6944464733496891460 := by
  exact
    tick_tile 505 2634 (by decide)
      (packed_gain_4096 6939200 6947392 10 505 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 556 primes in (6947392, 6955584].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6947392 :
    ThetaTickBand 7 6947392 6955584 6944464733496891460 6953223889050676036 := by
  exact
    tick_tile 556 2635 (by decide)
      (packed_gain_4096 6947392 6955584 10 556 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 504 primes in (6955584, 6963776].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6955584 :
    ThetaTickBand 7 6955584 6963776 6953223889050676036 6961164436945811500 := by
  exact
    tick_tile 504 2637 (by decide)
      (packed_gain_4096 6955584 6963776 10 504 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 526 primes in (6963776, 6971968].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6963776 :
    ThetaTickBand 7 6963776 6971968 6961164436945811500 6969452215192980742 := by
  exact
    tick_tile 526 2638 (by decide)
      (packed_gain_4096 6963776 6971968 10 526 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 512 primes in (6971968, 6980160].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6971968 :
    ThetaTickBand 7 6971968 6980160 6969452215192980742 6977520008129953030 := by
  exact
    tick_tile 512 2640 (by decide)
      (packed_gain_4096 6971968 6980160 10 512 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 513 primes in (6980160, 6988352].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6980160 :
    ThetaTickBand 7 6980160 6988352 6977520008129953030 6985604160880818223 := by
  exact
    tick_tile 513 2641 (by decide)
      (packed_gain_4096 6980160 6988352 10 513 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 524 primes in (6988352, 6996544].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6988352 :
    ThetaTickBand 7 6988352 6996544 6985604160880818223 6993862272631859095 := by
  exact
    tick_tile 524 2643 (by decide)
      (packed_gain_4096 6988352 6996544 10 524 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 519 primes in (6996544, 7004736].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6996544 :
    ThetaTickBand 7 6996544 7004736 6993862272631859095 7002042193614681958 := by
  exact
    tick_tile 519 2645 (by decide)
      (packed_gain_4096 6996544 7004736 10 519 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 508 primes in (7004736, 7012928].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7004736 :
    ThetaTickBand 7 7004736 7012928 7002042193614681958 7010049338818370698 := by
  exact
    tick_tile 508 2646 (by decide)
      (packed_gain_4096 7004736 7012928 10 508 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 532 primes in (7012928, 7021120].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7012928 :
    ThetaTickBand 7 7012928 7021120 7010049338818370698 7018435396104544678 := by
  exact
    tick_tile 532 2648 (by decide)
      (packed_gain_4096 7012928 7021120 10 532 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 536 primes in (7021120, 7029312].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7021120 :
    ThetaTickBand 7 7021120 7029312 7018435396104544678 7026885132140421358 := by
  exact
    tick_tile 536 2649 (by decide)
      (packed_gain_4096 7021120 7029312 10 536 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 522 primes in (7029312, 7037504].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7029312 :
    ThetaTickBand 7 7029312 7037504 7026885132140421358 7035114774734575108 := by
  exact
    tick_tile 522 2651 (by decide)
      (packed_gain_4096 7029312 7037504 10 522 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 538 primes in (7037504, 7045696].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7037504 :
    ThetaTickBand 7 7037504 7045696 7035114774734575108 7043597293435907396 := by
  exact
    tick_tile 538 2652 (by decide)
      (packed_gain_4096 7037504 7045696 10 538 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1039 primes in (7045696, 7062080].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7045696 :
    ThetaTickBand 7 7045696 7062080 7043597293435907396 7059980169111754958 := by
  exact
    tick_tile 1039 2654 (by decide)
      (packed_gain_4096 7045696 7062080 11 1039 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1031 primes in (7062080, 7078464].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7062080 :
    ThetaTickBand 7 7062080 7078464 7059980169111754958 7076239295500486480 := by
  exact
    tick_tile 1031 2657 (by decide)
      (packed_gain_4096 7062080 7078464 11 1031 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1037 primes in (7078464, 7094848].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7078464 :
    ThetaTickBand 7 7078464 7094848 7076239295500486480 7092595447990683926 := by
  exact
    tick_tile 1037 2660 (by decide)
      (packed_gain_4096 7078464 7094848 11 1037 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1065 primes in (7094848, 7111232].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7094848 :
    ThetaTickBand 7 7094848 7111232 7092595447990683926 7109395694594506511 := by
  exact
    tick_tile 1065 2663 (by decide)
      (packed_gain_4096 7094848 7111232 11 1065 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1012 primes in (7111232, 7127616].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7111232 :
    ThetaTickBand 7 7111232 7127616 7109395694594506511 7125362206855948627 := by
  exact
    tick_tile 1012 2666 (by decide)
      (packed_gain_4096 7111232 7127616 11 1012 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1027 primes in (7127616, 7144000].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7127616 :
    ThetaTickBand 7 7127616 7144000 7125362206855948627 7141567740271566043 := by
  exact
    tick_tile 1027 2669 (by decide)
      (packed_gain_4096 7127616 7144000 11 1027 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 517 primes in (7144000, 7152192].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7144000 :
    ThetaTickBand 7 7144000 7152192 7141567740271566043 7149726922150683895 := by
  exact
    tick_tile 517 2672 (by decide)
      (packed_gain_4096 7144000 7152192 10 517 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 516 primes in (7152192, 7160384].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7152192 :
    ThetaTickBand 7 7152192 7160384 7149726922150683895 7157870913544839967 := by
  exact
    tick_tile 516 2674 (by decide)
      (packed_gain_4096 7152192 7160384 10 516 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 516 primes in (7160384, 7168576].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7160384 :
    ThetaTickBand 7 7160384 7168576 7157870913544839967 7166015495545937059 := by
  exact
    tick_tile 516 2675 (by decide)
      (packed_gain_4096 7160384 7168576 10 516 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 504 primes in (7168576, 7176768].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7168576 :
    ThetaTickBand 7 7168576 7176768 7166015495545937059 7173971244860028715 := by
  exact
    tick_tile 504 2677 (by decide)
      (packed_gain_4096 7168576 7176768 10 504 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 521 primes in (7176768, 7184960].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7176768 :
    ThetaTickBand 7 7176768 7184960 7173971244860028715 7182195937795323144 := by
  exact
    tick_tile 521 2678 (by decide)
      (packed_gain_4096 7176768 7184960 10 521 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 522 primes in (7184960, 7193152].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7184960 :
    ThetaTickBand 7 7184960 7193152 7182195937795323144 7190437012466081040 := by
  exact
    tick_tile 522 2680 (by decide)
      (packed_gain_4096 7184960 7193152 10 522 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 521 primes in (7193152, 7201344].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7193152 :
    ThetaTickBand 7 7193152 7201344 7190437012466081040 7198662893175636435 := by
  exact
    tick_tile 521 2682 (by decide)
      (packed_gain_4096 7193152 7201344 10 521 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 512 primes in (7201344, 7209536].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7201344 :
    ThetaTickBand 7 7201344 7209536 7198662893175636435 7206747258737046483 := by
  exact
    tick_tile 512 2683 (by decide)
      (packed_gain_4096 7201344 7209536 10 512 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 517 primes in (7209536, 7217728].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7209536 :
    ThetaTickBand 7 7209536 7217728 7206747258737046483 7214911161870685285 := by
  exact
    tick_tile 517 2685 (by decide)
      (packed_gain_4096 7209536 7217728 10 517 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 527 primes in (7217728, 7225920].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7217728 :
    ThetaTickBand 7 7217728 7225920 7214911161870685285 7223233572631368480 := by
  exact
    tick_tile 527 2686 (by decide)
      (packed_gain_4096 7217728 7225920 10 527 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 507 primes in (7225920, 7234112].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7225920 :
    ThetaTickBand 7 7225920 7234112 7223233572631368480 7231240717484745474 := by
  exact
    tick_tile 507 2688 (by decide)
      (packed_gain_4096 7225920 7234112 10 507 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 522 primes in (7234112, 7242304].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7234112 :
    ThetaTickBand 7 7234112 7242304 7231240717484745474 7239485351564096346 := by
  exact
    tick_tile 522 2689 (by decide)
      (packed_gain_4096 7234112 7242304 10 522 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 536 primes in (7242304, 7250496].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7242304 :
    ThetaTickBand 7 7242304 7250496 7239485351564096346 7247951712717404314 := by
  exact
    tick_tile 536 2691 (by decide)
      (packed_gain_4096 7242304 7250496 10 536 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [6939200, 7250496] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window6939200 :
    ThetaTickBand 7 6939200 7250496 6936509622472598915 7247951712717404314 := by
  have hllll := tick_join cell6939200 cell6947392
  have hlllr := tick_join cell6955584 cell6963776
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell6971968 cell6980160
  have hllrr := tick_join cell6988352 cell6996544
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell7004736 cell7012928
  have hlrlr := tick_join cell7021120 cell7029312
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell7037504 cell7045696
  have hlrrr := tick_join cell7062080 cell7078464
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell7094848 cell7111232
  have hrllr := tick_join cell7127616 cell7144000
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell7152192 cell7160384
  have hrlrr := tick_join cell7168576 cell7176768
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell7184960 cell7193152
  have hrrlr := tick_join cell7201344 cell7209536
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell7217728 cell7225920
  have hrrrr := tick_join cell7234112 cell7242304
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
