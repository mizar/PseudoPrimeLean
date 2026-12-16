/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis4096

/-! # Packed theta tiles from 6414912 to 6677056 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 525 primes in (6414912, 6423104].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6414912 :
    ThetaTickBand 7 6414912 6423104 6411086863024748985 6419315783036620635 := by
  exact
    tick_tile 525 2532 (by decide)
      (packed_gain_4096 6414912 6423104 10 525 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 520 primes in (6423104, 6431296].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6423104 :
    ThetaTickBand 7 6423104 6431296 6419315783036620635 6427466997301527075 := by
  exact
    tick_tile 520 2534 (by decide)
      (packed_gain_4096 6423104 6431296 10 520 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 508 primes in (6431296, 6439488].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6431296 :
    ThetaTickBand 7 6431296 6439488 6427466997301527075 6435430754109691535 := by
  exact
    tick_tile 508 2536 (by decide)
      (packed_gain_4096 6431296 6439488 10 508 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 518 primes in (6439488, 6447680].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6439488 :
    ThetaTickBand 7 6439488 6447680 6435430754109691535 6443551937175066523 := by
  exact
    tick_tile 518 2537 (by decide)
      (packed_gain_4096 6439488 6447680 10 518 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 539 primes in (6447680, 6455872].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6447680 :
    ThetaTickBand 7 6447680 6455872 6443551937175066523 6452003042637799302 := by
  exact
    tick_tile 539 2539 (by decide)
      (packed_gain_4096 6447680 6455872 10 539 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 518 primes in (6455872, 6464064].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6455872 :
    ThetaTickBand 7 6455872 6464064 6452003042637799302 6460125541956747442 := by
  exact
    tick_tile 518 2540 (by decide)
      (packed_gain_4096 6455872 6464064 10 518 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 521 primes in (6464064, 6472256].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6464064 :
    ThetaTickBand 7 6464064 6472256 6460125541956747442 6468295743444431775 := by
  exact
    tick_tile 521 2542 (by decide)
      (packed_gain_4096 6464064 6472256 10 521 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 514 primes in (6472256, 6480448].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6472256 :
    ThetaTickBand 7 6472256 6480448 6468295743444431775 6476356823505409521 := by
  exact
    tick_tile 514 2544 (by decide)
      (packed_gain_4096 6472256 6480448 10 514 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 519 primes in (6480448, 6488640].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6480448 :
    ThetaTickBand 7 6480448 6488640 6476356823505409521 6484496975184067722 := by
  exact
    tick_tile 519 2545 (by decide)
      (packed_gain_4096 6480448 6488640 10 519 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 521 primes in (6488640, 6496832].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6488640 :
    ThetaTickBand 7 6488640 6496832 6484496975184067722 6492669153586646825 := by
  exact
    tick_tile 521 2547 (by decide)
      (packed_gain_4096 6488640 6496832 10 521 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 545 primes in (6496832, 6505024].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6496832 :
    ThetaTickBand 7 6496832 6505024 6492669153586646825 6501218473058872425 := by
  exact
    tick_tile 545 2548 (by decide)
      (packed_gain_4096 6496832 6505024 10 545 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 520 primes in (6505024, 6513216].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6505024 :
    ThetaTickBand 7 6505024 6513216 6501218473058872425 6509376277081911745 := by
  exact
    tick_tile 520 2550 (by decide)
      (packed_gain_4096 6505024 6513216 10 520 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 520 primes in (6513216, 6521408].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6513216 :
    ThetaTickBand 7 6513216 6521408 6509376277081911745 6517534735427755265 := by
  exact
    tick_tile 520 2552 (by decide)
      (packed_gain_4096 6513216 6521408 10 520 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 519 primes in (6521408, 6529600].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6521408 :
    ThetaTickBand 7 6521408 6529600 6517534735427755265 6525678156650742530 := by
  exact
    tick_tile 519 2553 (by decide)
      (packed_gain_4096 6521408 6529600 10 519 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 521 primes in (6529600, 6537792].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6529600 :
    ThetaTickBand 7 6529600 6537792 6525678156650742530 6533853612958907537 := by
  exact
    tick_tile 521 2555 (by decide)
      (packed_gain_4096 6529600 6537792 10 521 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 525 primes in (6537792, 6545984].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6537792 :
    ThetaTickBand 7 6537792 6545984 6533853612958907537 6542092494737905862 := by
  exact
    tick_tile 525 2556 (by decide)
      (packed_gain_4096 6537792 6545984 10 525 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 507 primes in (6545984, 6554176].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6545984 :
    ThetaTickBand 7 6545984 6554176 6542092494737905862 6550049535235523333 := by
  exact
    tick_tile 507 2558 (by decide)
      (packed_gain_4096 6545984 6554176 10 507 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 549 primes in (6554176, 6562368].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6554176 :
    ThetaTickBand 7 6554176 6562368 6550049535235523333 6558666426751490045 := by
  exact
    tick_tile 549 2560 (by decide)
      (packed_gain_4096 6554176 6562368 10 549 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 509 primes in (6562368, 6570560].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6562368 :
    ThetaTickBand 7 6562368 6570560 6558666426751490045 6566656129545412720 := by
  exact
    tick_tile 509 2561 (by decide)
      (packed_gain_4096 6562368 6570560 10 509 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 526 primes in (6570560, 6578752].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6570560 :
    ThetaTickBand 7 6570560 6578752 6566656129545412720 6574913335203934732 := by
  exact
    tick_tile 526 2563 (by decide)
      (packed_gain_4096 6570560 6578752 10 526 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 546 primes in (6578752, 6586944].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6578752 :
    ThetaTickBand 7 6578752 6586944 6574913335203934732 6583485183361997740 := by
  exact
    tick_tile 546 2564 (by decide)
      (packed_gain_4096 6578752 6586944 10 546 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 512 primes in (6586944, 6595136].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6586944 :
    ThetaTickBand 7 6586944 6595136 6583485183361997740 6591523890573382060 := by
  exact
    tick_tile 512 2566 (by decide)
      (packed_gain_4096 6586944 6595136 10 512 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 520 primes in (6595136, 6603328].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6595136 :
    ThetaTickBand 7 6595136 6603328 6591523890573382060 6599688848871565500 := by
  exact
    tick_tile 520 2568 (by decide)
      (packed_gain_4096 6595136 6603328 10 520 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 535 primes in (6603328, 6611520].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6603328 :
    ThetaTickBand 7 6603328 6611520 6599688848871565500 6608089998906532280 := by
  exact
    tick_tile 535 2569 (by decide)
      (packed_gain_4096 6603328 6611520 10 535 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 539 primes in (6611520, 6619712].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6611520 :
    ThetaTickBand 7 6611520 6619712 6608089998906532280 6616554629494774185 := by
  exact
    tick_tile 539 2571 (by decide)
      (packed_gain_4096 6611520 6619712 10 539 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 502 primes in (6619712, 6627904].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6619712 :
    ThetaTickBand 7 6619712 6627904 6616554629494774185 6624438821660330749 := by
  exact
    tick_tile 502 2572 (by decide)
      (packed_gain_4096 6619712 6627904 10 502 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 511 primes in (6627904, 6636096].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6627904 :
    ThetaTickBand 7 6627904 6636096 6624438821660330749 6632464995791773608 := by
  exact
    tick_tile 511 2574 (by decide)
      (packed_gain_4096 6627904 6636096 10 511 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 525 primes in (6636096, 6644288].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6636096 :
    ThetaTickBand 7 6636096 6644288 6632464995791773608 6640711713504252483 := by
  exact
    tick_tile 525 2576 (by decide)
      (packed_gain_4096 6636096 6644288 10 525 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 514 primes in (6644288, 6652480].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6644288 :
    ThetaTickBand 7 6644288 6652480 6640711713504252483 6648786276856330671 := by
  exact
    tick_tile 514 2577 (by decide)
      (packed_gain_4096 6644288 6652480 10 514 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 500 primes in (6652480, 6660672].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6652480 :
    ThetaTickBand 7 6652480 6660672 6648786276856330671 6656641526427995171 := by
  exact
    tick_tile 500 2579 (by decide)
      (packed_gain_4096 6652480 6660672 10 500 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 527 primes in (6660672, 6668864].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6660672 :
    ThetaTickBand 7 6660672 6668864 6656641526427995171 6664921607875662476 := by
  exact
    tick_tile 527 2580 (by decide)
      (packed_gain_4096 6660672 6668864 10 527 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 518 primes in (6668864, 6677056].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6668864 :
    ThetaTickBand 7 6668864 6677056 6664921607875662476 6673060920274338312 := by
  exact
    tick_tile 518 2582 (by decide)
      (packed_gain_4096 6668864 6677056 10 518 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [6414912, 6677056] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window6414912 :
    ThetaTickBand 7 6414912 6677056 6411086863024748985 6673060920274338312 := by
  have hllll := tick_join cell6414912 cell6423104
  have hlllr := tick_join cell6431296 cell6439488
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell6447680 cell6455872
  have hllrr := tick_join cell6464064 cell6472256
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell6480448 cell6488640
  have hlrlr := tick_join cell6496832 cell6505024
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell6513216 cell6521408
  have hlrrr := tick_join cell6529600 cell6537792
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell6545984 cell6554176
  have hrllr := tick_join cell6562368 cell6570560
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell6578752 cell6586944
  have hrlrr := tick_join cell6595136 cell6603328
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell6611520 cell6619712
  have hrrlr := tick_join cell6627904 cell6636096
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell6644288 cell6652480
  have hrrrr := tick_join cell6660672 cell6668864
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
