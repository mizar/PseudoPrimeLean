/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis4096

/-! # Packed theta tiles from 7250496 to 7529024 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 500 primes in (7250496, 7258688].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7250496 :
    ThetaTickBand 7 7250496 7258688 7247951712717404314 7255850002904793314 := by
  exact
    tick_tile 500 2692 (by decide)
      (packed_gain_4096 7250496 7258688 10 500 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 531 primes in (7258688, 7266880].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7258688 :
    ThetaTickBand 7 7258688 7266880 7255850002904793314 7264238586673372040 := by
  exact
    tick_tile 531 2694 (by decide)
      (packed_gain_4096 7258688 7266880 10 531 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 519 primes in (7266880, 7275072].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7266880 :
    ThetaTickBand 7 7266880 7275072 7264238586673372040 7272438183296734769 := by
  exact
    tick_tile 519 2695 (by decide)
      (packed_gain_4096 7266880 7275072 10 519 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 518 primes in (7275072, 7283264].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7275072 :
    ThetaTickBand 7 7275072 7283264 7272438183296734769 7280622564655217021 := by
  exact
    tick_tile 518 2697 (by decide)
      (packed_gain_4096 7275072 7283264 10 518 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 529 primes in (7283264, 7291456].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7283264 :
    ThetaTickBand 7 7283264 7291456 7280622564655217021 7288981340899738327 := by
  exact
    tick_tile 529 2698 (by decide)
      (packed_gain_4096 7283264 7291456 10 529 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1033 primes in (7291456, 7307840].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7291456 :
    ThetaTickBand 7 7291456 7307840 7288981340899738327 7305305027253506296 := by
  exact
    tick_tile 1033 2700 (by decide)
      (packed_gain_4096 7291456 7307840 11 1033 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1029 primes in (7307840, 7324224].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7307840 :
    ThetaTickBand 7 7307840 7324224 7305305027253506296 7321567813970566774 := by
  exact
    tick_tile 1029 2703 (by decide)
      (packed_gain_4096 7307840 7324224 11 1029 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 518 primes in (7324224, 7332416].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7324224 :
    ThetaTickBand 7 7324224 7332416 7321567813970566774 7329755682717309368 := by
  exact
    tick_tile 518 2706 (by decide)
      (packed_gain_4096 7324224 7332416 10 518 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 505 primes in (7332416, 7340608].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7332416 :
    ThetaTickBand 7 7332416 7340608 7329755682717309368 7337738628772638613 := by
  exact
    tick_tile 505 2707 (by decide)
      (packed_gain_4096 7332416 7340608 10 505 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 513 primes in (7340608, 7348800].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7340608 :
    ThetaTickBand 7 7340608 7348800 7337738628772638613 7345848611007103651 := by
  exact
    tick_tile 513 2709 (by decide)
      (packed_gain_4096 7340608 7348800 10 513 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 528 primes in (7348800, 7356992].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7348800 :
    ThetaTickBand 7 7348800 7356992 7345848611007103651 7354196316135660643 := by
  exact
    tick_tile 528 2710 (by decide)
      (packed_gain_4096 7348800 7356992 10 528 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 515 primes in (7356992, 7365184].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7356992 :
    ThetaTickBand 7 7356992 7365184 7354196316135660643 7362339064414964948 := by
  exact
    tick_tile 515 2712 (by decide)
      (packed_gain_4096 7356992 7365184 10 515 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 515 primes in (7365184, 7373376].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7365184 :
    ThetaTickBand 7 7365184 7373376 7362339064414964948 7370482385822220373 := by
  exact
    tick_tile 515 2713 (by decide)
      (packed_gain_4096 7365184 7373376 10 515 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 534 primes in (7373376, 7381568].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7373376 :
    ThetaTickBand 7 7373376 7381568 7370482385822220373 7378926734053761031 := by
  exact
    tick_tile 534 2715 (by decide)
      (packed_gain_4096 7373376 7381568 10 534 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 510 primes in (7381568, 7389760].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7381568 :
    ThetaTickBand 7 7381568 7389760 7378926734053761031 7386992127309542671 := by
  exact
    tick_tile 510 2716 (by decide)
      (packed_gain_4096 7381568 7389760 10 510 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 508 primes in (7389760, 7397952].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7389760 :
    ThetaTickBand 7 7389760 7397952 7386992127309542671 7395026455011708571 := by
  exact
    tick_tile 508 2718 (by decide)
      (packed_gain_4096 7389760 7397952 10 508 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 508 primes in (7397952, 7406144].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7397952 :
    ThetaTickBand 7 7397952 7406144 7395026455011708571 7403061345520646239 := by
  exact
    tick_tile 508 2719 (by decide)
      (packed_gain_4096 7397952 7406144 10 508 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 518 primes in (7406144, 7414336].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7406144 :
    ThetaTickBand 7 7406144 7414336 7403061345520646239 7411254976406003275 := by
  exact
    tick_tile 518 2721 (by decide)
      (packed_gain_4096 7406144 7414336 10 518 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 530 primes in (7414336, 7422528].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7414336 :
    ThetaTickBand 7 7414336 7422528 7411254976406003275 7419639006994205285 := by
  exact
    tick_tile 530 2722 (by decide)
      (packed_gain_4096 7414336 7422528 10 530 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 518 primes in (7422528, 7430720].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7422528 :
    ThetaTickBand 7 7422528 7430720 7419639006994205285 7427833782424708373 := by
  exact
    tick_tile 518 2724 (by decide)
      (packed_gain_4096 7422528 7430720 10 518 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 510 primes in (7430720, 7438912].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7430720 :
    ThetaTickBand 7 7430720 7438912 7427833782424708373 7435902560098393883 := by
  exact
    tick_tile 510 2725 (by decide)
      (packed_gain_4096 7430720 7438912 10 510 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 536 primes in (7438912, 7447104].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7438912 :
    ThetaTickBand 7 7438912 7447104 7435902560098393883 7444383277711478067 := by
  exact
    tick_tile 536 2727 (by decide)
      (packed_gain_4096 7438912 7447104 10 536 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 513 primes in (7447104, 7455296].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7447104 :
    ThetaTickBand 7 7447104 7455296 7444383277711478067 7452500648446653066 := by
  exact
    tick_tile 513 2728 (by decide)
      (packed_gain_4096 7447104 7455296 10 513 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 502 primes in (7455296, 7463488].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7455296 :
    ThetaTickBand 7 7455296 7463488 7452500648446653066 7460444514281752488 := by
  exact
    tick_tile 502 2730 (by decide)
      (packed_gain_4096 7455296 7463488 10 502 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 503 primes in (7463488, 7471680].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7463488 :
    ThetaTickBand 7 7463488 7471680 7460444514281752488 7468404756805764637 := by
  exact
    tick_tile 503 2731 (by decide)
      (packed_gain_4096 7463488 7471680 10 503 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 540 primes in (7471680, 7479872].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7471680 :
    ThetaTickBand 7 7471680 7479872 7468404756805764637 7476951137238720097 := by
  exact
    tick_tile 540 2733 (by decide)
      (packed_gain_4096 7471680 7479872 10 540 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 519 primes in (7479872, 7488064].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7479872 :
    ThetaTickBand 7 7479872 7488064 7476951137238720097 7485165727155694033 := by
  exact
    tick_tile 519 2734 (by decide)
      (packed_gain_4096 7479872 7488064 10 519 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 487 primes in (7488064, 7496256].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7488064 :
    ThetaTickBand 7 7488064 7496256 7485165727155694033 7492874362904869972 := by
  exact
    tick_tile 487 2736 (by decide)
      (packed_gain_4096 7488064 7496256 10 487 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 520 primes in (7496256, 7504448].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7496256 :
    ThetaTickBand 7 7496256 7504448 7492874362904869972 7501105918310271092 := by
  exact
    tick_tile 520 2737 (by decide)
      (packed_gain_4096 7496256 7504448 10 520 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 495 primes in (7504448, 7512640].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7504448 :
    ThetaTickBand 7 7504448 7512640 7501105918310271092 7508942266497982982 := by
  exact
    tick_tile 495 2739 (by decide)
      (packed_gain_4096 7504448 7512640 10 495 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 531 primes in (7512640, 7520832].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7512640 :
    ThetaTickBand 7 7512640 7520832 7508942266497982982 7517349110236603058 := by
  exact
    tick_tile 531 2740 (by decide)
      (packed_gain_4096 7512640 7520832 10 531 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 491 primes in (7520832, 7529024].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7520832 :
    ThetaTickBand 7 7520832 7529024 7517349110236603058 7525123205166668574 := by
  exact
    tick_tile 491 2742 (by decide)
      (packed_gain_4096 7520832 7529024 10 491 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [7250496, 7529024] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window7250496 :
    ThetaTickBand 7 7250496 7529024 7247951712717404314 7525123205166668574 := by
  have hllll := tick_join cell7250496 cell7258688
  have hlllr := tick_join cell7266880 cell7275072
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell7283264 cell7291456
  have hllrr := tick_join cell7307840 cell7324224
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell7332416 cell7340608
  have hlrlr := tick_join cell7348800 cell7356992
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell7365184 cell7373376
  have hlrrr := tick_join cell7381568 cell7389760
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell7397952 cell7406144
  have hrllr := tick_join cell7414336 cell7422528
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell7430720 cell7438912
  have hrlrr := tick_join cell7447104 cell7455296
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell7463488 cell7471680
  have hrrlr := tick_join cell7479872 cell7488064
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell7496256 cell7504448
  have hrrrr := tick_join cell7512640 cell7520832
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
