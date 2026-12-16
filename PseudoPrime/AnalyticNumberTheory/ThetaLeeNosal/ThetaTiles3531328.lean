/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis4096

/-! # Packed theta tiles from 3531328 to 3793472 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 533 primes in (3531328, 3539520].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3531328 :
    ThetaTickBand 7 3531328 3539520 3528392240738817255 3536428379296783527 := by
  exact
    tick_tile 533 1879 (by decide)
      (packed_gain_4096 3531328 3539520 10 533 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 545 primes in (3539520, 3547712].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3539520 :
    ThetaTickBand 7 3539520 3547712 3536428379296783527 3544646707713840857 := by
  exact
    tick_tile 545 1881 (by decide)
      (packed_gain_4096 3539520 3547712 10 545 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 532 primes in (3547712, 3555904].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3547712 :
    ThetaTickBand 7 3547712 3555904 3544646707713840857 3552670232464742265 := by
  exact
    tick_tile 532 1883 (by decide)
      (packed_gain_4096 3547712 3555904 10 532 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 548 primes in (3555904, 3564096].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3555904 :
    ThetaTickBand 7 3555904 3564096 3552670232464742265 3560936330138184569 := by
  exact
    tick_tile 548 1885 (by decide)
      (packed_gain_4096 3555904 3564096 10 548 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 556 primes in (3564096, 3572288].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3564096 :
    ThetaTickBand 7 3564096 3572288 3560936330138184569 3569324380149790317 := by
  exact
    tick_tile 556 1887 (by decide)
      (packed_gain_4096 3564096 3572288 10 556 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 522 primes in (3572288, 3580480].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3572288 :
    ThetaTickBand 7 3572288 3580480 3569324380149790317 3577200690198260739 := by
  exact
    tick_tile 522 1890 (by decide)
      (packed_gain_4096 3572288 3580480 10 522 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 554 primes in (3580480, 3588672].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3580480 :
    ThetaTickBand 7 3580480 3588672 3577200690198260739 3585561108017177193 := by
  exact
    tick_tile 554 1892 (by decide)
      (packed_gain_4096 3580480 3588672 10 554 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 533 primes in (3588672, 3596864].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3588672 :
    ThetaTickBand 7 3588672 3596864 3585561108017177193 3593605832578761865 := by
  exact
    tick_tile 533 1894 (by decide)
      (packed_gain_4096 3588672 3596864 10 533 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 555 primes in (3596864, 3605056].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3596864 :
    ThetaTickBand 7 3596864 3605056 3593605832578761865 3601983874744084060 := by
  exact
    tick_tile 555 1896 (by decide)
      (packed_gain_4096 3596864 3605056 10 555 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 575 primes in (3605056, 3613248].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3605056 :
    ThetaTickBand 7 3605056 3613248 3601983874744084060 3610665137265043985 := by
  exact
    tick_tile 575 1898 (by decide)
      (packed_gain_4096 3605056 3613248 10 575 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 543 primes in (3613248, 3621440].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3613248 :
    ThetaTickBand 7 3613248 3621440 3610665137265043985 3618864501145726211 := by
  exact
    tick_tile 543 1900 (by decide)
      (packed_gain_4096 3613248 3621440 10 543 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 568 primes in (3621440, 3629632].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3621440 :
    ThetaTickBand 7 3621440 3629632 3618864501145726211 3627442654269484027 := by
  exact
    tick_tile 568 1903 (by decide)
      (packed_gain_4096 3621440 3629632 10 568 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 522 primes in (3629632, 3637824].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3629632 :
    ThetaTickBand 7 3629632 3637824 3627442654269484027 3635327277242627071 := by
  exact
    tick_tile 522 1905 (by decide)
      (packed_gain_4096 3629632 3637824 10 522 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 543 primes in (3637824, 3646016].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3637824 :
    ThetaTickBand 7 3637824 3646016 3635327277242627071 3643530321768768925 := by
  exact
    tick_tile 543 1907 (by decide)
      (packed_gain_4096 3637824 3646016 10 543 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 503 primes in (3646016, 3654208].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3646016 :
    ThetaTickBand 7 3646016 3654208 3643530321768768925 3651130221762552020 := by
  exact
    tick_tile 503 1909 (by decide)
      (packed_gain_4096 3646016 3654208 10 503 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 538 primes in (3654208, 3662400].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3654208 :
    ThetaTickBand 7 3654208 3662400 3651130221762552020 3659260149083213776 := by
  exact
    tick_tile 538 1911 (by decide)
      (packed_gain_4096 3654208 3662400 10 538 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 552 primes in (3662400, 3670592].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3662400 :
    ThetaTickBand 7 3662400 3670592 3659260149083213776 3667602871662800416 := by
  exact
    tick_tile 552 1913 (by decide)
      (packed_gain_4096 3662400 3670592 10 552 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 572 primes in (3670592, 3678784].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3670592 :
    ThetaTickBand 7 3670592 3678784 3667602871662800416 3676249145593324360 := by
  exact
    tick_tile 572 1915 (by decide)
      (packed_gain_4096 3670592 3678784 10 572 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 536 primes in (3678784, 3686976].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3678784 :
    ThetaTickBand 7 3678784 3686976 3676249145593324360 3684352443342807024 := by
  exact
    tick_tile 536 1918 (by decide)
      (packed_gain_4096 3678784 3686976 10 536 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 548 primes in (3686976, 3695168].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3686976 :
    ThetaTickBand 7 3686976 3695168 3684352443342807024 3692638377132805656 := by
  exact
    tick_tile 548 1920 (by decide)
      (packed_gain_4096 3686976 3695168 10 548 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 556 primes in (3695168, 3703360].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3695168 :
    ThetaTickBand 7 3695168 3703360 3692638377132805656 3701046507410907948 := by
  exact
    tick_tile 556 1922 (by decide)
      (packed_gain_4096 3695168 3703360 10 556 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 524 primes in (3703360, 3711552].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3703360 :
    ThetaTickBand 7 3703360 3711552 3701046507410907948 3708971876843375104 := by
  exact
    tick_tile 524 1924 (by decide)
      (packed_gain_4096 3703360 3711552 10 524 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 554 primes in (3711552, 3719744].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3711552 :
    ThetaTickBand 7 3711552 3719744 3708971876843375104 3717352212792385130 := by
  exact
    tick_tile 554 1926 (by decide)
      (packed_gain_4096 3711552 3719744 10 554 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 559 primes in (3719744, 3727936].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3719744 :
    ThetaTickBand 7 3719744 3727936 3717352212792385130 3725809415795823293 := by
  exact
    tick_tile 559 1928 (by decide)
      (packed_gain_4096 3719744 3727936 10 559 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 555 primes in (3727936, 3736128].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3727936 :
    ThetaTickBand 7 3727936 3736128 3725809415795823293 3734207322811540913 := by
  exact
    tick_tile 555 1930 (by decide)
      (packed_gain_4096 3727936 3736128 10 555 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 527 primes in (3736128, 3744320].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3736128 :
    ThetaTickBand 7 3736128 3744320 3734207322811540913 3742182709110174941 := by
  exact
    tick_tile 527 1932 (by decide)
      (packed_gain_4096 3736128 3744320 10 527 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 549 primes in (3744320, 3752512].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3744320 :
    ThetaTickBand 7 3744320 3752512 3742182709110174941 3750492236177875202 := by
  exact
    tick_tile 549 1935 (by decide)
      (packed_gain_4096 3744320 3752512 10 549 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 537 primes in (3752512, 3760704].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3752512 :
    ThetaTickBand 7 3752512 3760704 3750492236177875202 3758621307814838156 := by
  exact
    tick_tile 537 1937 (by decide)
      (packed_gain_4096 3752512 3760704 10 537 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 515 primes in (3760704, 3768896].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3760704 :
    ThetaTickBand 7 3760704 3768896 3758621307814838156 3766418467879609001 := by
  exact
    tick_tile 515 1939 (by decide)
      (packed_gain_4096 3760704 3768896 10 515 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 528 primes in (3768896, 3777088].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3768896 :
    ThetaTickBand 7 3768896 3777088 3766418467879609001 3774413598289424297 := by
  exact
    tick_tile 528 1941 (by decide)
      (packed_gain_4096 3768896 3777088 10 528 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 551 primes in (3777088, 3785280].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3777088 :
    ThetaTickBand 7 3777088 3785280 3774413598289424297 3782758197648098116 := by
  exact
    tick_tile 551 1943 (by decide)
      (packed_gain_4096 3777088 3785280 10 551 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 536 primes in (3785280, 3793472].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3785280 :
    ThetaTickBand 7 3785280 3793472 3782758197648098116 3790876791134995540 := by
  exact
    tick_tile 536 1945 (by decide)
      (packed_gain_4096 3785280 3793472 10 536 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [3531328, 3793472] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window3531328 :
    ThetaTickBand 7 3531328 3793472 3528392240738817255 3790876791134995540 := by
  have hllll := tick_join cell3531328 cell3539520
  have hlllr := tick_join cell3547712 cell3555904
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell3564096 cell3572288
  have hllrr := tick_join cell3580480 cell3588672
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell3596864 cell3605056
  have hlrlr := tick_join cell3613248 cell3621440
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell3629632 cell3637824
  have hlrrr := tick_join cell3646016 cell3654208
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell3662400 cell3670592
  have hrllr := tick_join cell3678784 cell3686976
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell3695168 cell3703360
  have hrlrr := tick_join cell3711552 cell3719744
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell3727936 cell3736128
  have hrrlr := tick_join cell3744320 cell3752512
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell3760704 cell3768896
  have hrrrr := tick_join cell3777088 cell3785280
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
