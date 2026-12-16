/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis4096

/-! # Packed theta tiles from 6677056 to 6939200 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 507 primes in (6677056, 6685248].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6677056 :
    ThetaTickBand 7 6677056 6685248 6673060920274338312 6681028012339310235 := by
  exact
    tick_tile 507 2584 (by decide)
      (packed_gain_4096 6677056 6685248 10 507 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 525 primes in (6685248, 6693440].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6685248 :
    ThetaTickBand 7 6685248 6693440 6681028012339310235 6689278604618849460 := by
  exact
    tick_tile 525 2585 (by decide)
      (packed_gain_4096 6685248 6693440 10 525 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 527 primes in (6693440, 6701632].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6693440 :
    ThetaTickBand 7 6693440 6701632 6689278604618849460 6697561273108072258 := by
  exact
    tick_tile 527 2587 (by decide)
      (packed_gain_4096 6693440 6701632 10 527 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 539 primes in (6701632, 6709824].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6701632 :
    ThetaTickBand 7 6701632 6709824 6697561273108072258 6706033200527361284 := by
  exact
    tick_tile 539 2588 (by decide)
      (packed_gain_4096 6701632 6709824 10 539 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 531 primes in (6709824, 6718016].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6709824 :
    ThetaTickBand 7 6709824 6718016 6706033200527361284 6714380033739147161 := by
  exact
    tick_tile 531 2590 (by decide)
      (packed_gain_4096 6709824 6718016 10 531 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 529 primes in (6718016, 6726208].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6718016 :
    ThetaTickBand 7 6718016 6726208 6714380033739147161 6722696074232231807 := by
  exact
    tick_tile 529 2591 (by decide)
      (packed_gain_4096 6718016 6726208 10 529 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 518 primes in (6726208, 6734400].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6726208 :
    ThetaTickBand 7 6726208 6734400 6722696074232231807 6730839822636496497 := by
  exact
    tick_tile 518 2593 (by decide)
      (packed_gain_4096 6726208 6734400 10 518 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 510 primes in (6734400, 6742592].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6734400 :
    ThetaTickBand 7 6734400 6742592 6730839822636496497 6738858419598156597 := by
  exact
    tick_tile 510 2595 (by decide)
      (packed_gain_4096 6734400 6742592 10 510 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 528 primes in (6742592, 6750784].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6742592 :
    ThetaTickBand 7 6742592 6750784 6738858419598156597 6747160667713146789 := by
  exact
    tick_tile 528 2596 (by decide)
      (packed_gain_4096 6742592 6750784 10 528 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 540 primes in (6750784, 6758976].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6750784 :
    ThetaTickBand 7 6750784 6758976 6747160667713146789 6755652258910582929 := by
  exact
    tick_tile 540 2598 (by decide)
      (packed_gain_4096 6750784 6758976 10 540 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 511 primes in (6758976, 6767168].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6758976 :
    ThetaTickBand 7 6758976 6767168 6755652258910582929 6763688439858726816 := by
  exact
    tick_tile 511 2599 (by decide)
      (packed_gain_4096 6758976 6767168 10 511 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 514 primes in (6767168, 6775360].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6767168 :
    ThetaTickBand 7 6767168 6775360 6763688439858726816 6771772422465646854 := by
  exact
    tick_tile 514 2601 (by decide)
      (packed_gain_4096 6767168 6775360 10 514 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 520 primes in (6775360, 6783552].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6775360 :
    ThetaTickBand 7 6775360 6783552 6771772422465646854 6779951399628309654 := by
  exact
    tick_tile 520 2602 (by decide)
      (packed_gain_4096 6775360 6783552 10 520 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 497 primes in (6783552, 6791744].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6783552 :
    ThetaTickBand 7 6783552 6791744 6779951399628309654 6787769214772005190 := by
  exact
    tick_tile 497 2604 (by decide)
      (packed_gain_4096 6783552 6791744 10 497 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 531 primes in (6791744, 6799936].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6791744 :
    ThetaTickBand 7 6791744 6799936 6787769214772005190 6796122490978433719 := by
  exact
    tick_tile 531 2606 (by decide)
      (packed_gain_4096 6791744 6799936 10 531 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 533 primes in (6799936, 6808128].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6799936 :
    ThetaTickBand 7 6799936 6808128 6796122490978433719 6804507871942385451 := by
  exact
    tick_tile 533 2607 (by decide)
      (packed_gain_4096 6799936 6808128 10 533 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 518 primes in (6808128, 6816320].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6808128 :
    ThetaTickBand 7 6808128 6816320 6804507871942385451 6812657890044274765 := by
  exact
    tick_tile 518 2609 (by decide)
      (packed_gain_4096 6808128 6816320 10 518 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 519 primes in (6816320, 6824512].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6816320 :
    ThetaTickBand 7 6816320 6824512 6812657890044274765 6820824266967236521 := by
  exact
    tick_tile 519 2610 (by decide)
      (packed_gain_4096 6816320 6824512 10 519 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 525 primes in (6824512, 6832704].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6824512 :
    ThetaTickBand 7 6824512 6832704 6820824266967236521 6829085683449042421 := by
  exact
    tick_tile 525 2612 (by decide)
      (packed_gain_4096 6824512 6832704 10 525 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 513 primes in (6832704, 6840896].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6832704 :
    ThetaTickBand 7 6832704 6840896 6829085683449042421 6837158882976917791 := by
  exact
    tick_tile 513 2613 (by decide)
      (packed_gain_4096 6832704 6840896 10 513 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 525 primes in (6840896, 6849088].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6840896 :
    ThetaTickBand 7 6840896 6849088 6837158882976917791 6845421558337600891 := by
  exact
    tick_tile 525 2615 (by decide)
      (packed_gain_4096 6840896 6849088 10 525 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 537 primes in (6849088, 6857280].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6849088 :
    ThetaTickBand 7 6849088 6857280 6845421558337600891 6853873737512370751 := by
  exact
    tick_tile 537 2617 (by decide)
      (packed_gain_4096 6849088 6857280 10 537 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 541 primes in (6857280, 6865472].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6857280 :
    ThetaTickBand 7 6857280 6865472 6853873737512370751 6862389521859743087 := by
  exact
    tick_tile 541 2618 (by decide)
      (packed_gain_4096 6857280 6865472 10 541 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 521 primes in (6865472, 6873664].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6865472 :
    ThetaTickBand 7 6865472 6873664 6862389521859743087 6870591111789672040 := by
  exact
    tick_tile 521 2620 (by decide)
      (packed_gain_4096 6865472 6873664 10 521 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 524 primes in (6873664, 6881856].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6873664 :
    ThetaTickBand 7 6873664 6881856 6870591111789672040 6878840552599357244 := by
  exact
    tick_tile 524 2621 (by decide)
      (packed_gain_4096 6873664 6881856 10 524 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 531 primes in (6881856, 6890048].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6881856 :
    ThetaTickBand 7 6881856 6890048 6878840552599357244 6887200828276629074 := by
  exact
    tick_tile 531 2623 (by decide)
      (packed_gain_4096 6881856 6890048 10 531 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 519 primes in (6890048, 6898240].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6890048 :
    ThetaTickBand 7 6890048 6898240 6887200828276629074 6895372788542656304 := by
  exact
    tick_tile 519 2624 (by decide)
      (packed_gain_4096 6890048 6898240 10 519 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 512 primes in (6898240, 6906432].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6898240 :
    ThetaTickBand 7 6898240 6906432 6895372788542656304 6903435137997397296 := by
  exact
    tick_tile 512 2626 (by decide)
      (packed_gain_4096 6898240 6906432 10 512 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 517 primes in (6906432, 6914624].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6906432 :
    ThetaTickBand 7 6906432 6914624 6903435137997397296 6911576834833134277 := by
  exact
    tick_tile 517 2628 (by decide)
      (packed_gain_4096 6906432 6914624 10 517 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 533 primes in (6914624, 6922816].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6914624 :
    ThetaTickBand 7 6914624 6922816 6911576834833134277 6919971130791848085 := by
  exact
    tick_tile 533 2629 (by decide)
      (packed_gain_4096 6914624 6922816 10 533 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 506 primes in (6922816, 6931008].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6922816 :
    ThetaTickBand 7 6922816 6931008 6919971130791848085 6927940798735241219 := by
  exact
    tick_tile 506 2631 (by decide)
      (packed_gain_4096 6922816 6931008 10 506 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 544 primes in (6931008, 6939200].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6931008 :
    ThetaTickBand 7 6931008 6939200 6927940798735241219 6936509622472598915 := by
  exact
    tick_tile 544 2632 (by decide)
      (packed_gain_4096 6931008 6939200 10 544 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [6677056, 6939200] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window6677056 :
    ThetaTickBand 7 6677056 6939200 6673060920274338312 6936509622472598915 := by
  have hllll := tick_join cell6677056 cell6685248
  have hlllr := tick_join cell6693440 cell6701632
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell6709824 cell6718016
  have hllrr := tick_join cell6726208 cell6734400
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell6742592 cell6750784
  have hlrlr := tick_join cell6758976 cell6767168
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell6775360 cell6783552
  have hlrrr := tick_join cell6791744 cell6799936
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell6808128 cell6816320
  have hrllr := tick_join cell6824512 cell6832704
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell6840896 cell6849088
  have hrlrr := tick_join cell6857280 cell6865472
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell6873664 cell6881856
  have hrrlr := tick_join cell6890048 cell6898240
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell6906432 cell6914624
  have hrrrr := tick_join cell6922816 cell6931008
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
