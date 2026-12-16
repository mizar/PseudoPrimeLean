/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis4096

/-! # Packed theta tiles from 4579904 to 4842048 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 525 primes in (4579904, 4588096].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4579904 :
    ThetaTickBand 7 4579904 4588096 4577247207479705069 4585299227847228194 := by
  exact
    tick_tile 525 2140 (by decide)
      (packed_gain_4096 4579904 4588096 10 525 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 548 primes in (4588096, 4596288].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4588096 :
    ThetaTickBand 7 4588096 4596288 4585299227847228194 4593704986520492914 := by
  exact
    tick_tile 548 2141 (by decide)
      (packed_gain_4096 4588096 4596288 10 548 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 515 primes in (4596288, 4604480].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4596288 :
    ThetaTickBand 7 4596288 4604480 4593704986520492914 4601605477702558819 := by
  exact
    tick_tile 515 2143 (by decide)
      (packed_gain_4096 4596288 4604480 10 515 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 557 primes in (4604480, 4612672].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4604480 :
    ThetaTickBand 7 4604480 4612672 4601605477702558819 4610151272640601442 := by
  exact
    tick_tile 557 2145 (by decide)
      (packed_gain_4096 4604480 4612672 10 557 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 532 primes in (4612672, 4620864].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4612672 :
    ThetaTickBand 7 4612672 4620864 4610151272640601442 4618314449711198942 := by
  exact
    tick_tile 532 2147 (by decide)
      (packed_gain_4096 4612672 4620864 10 532 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 520 primes in (4620864, 4629056].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4620864 :
    ThetaTickBand 7 4620864 4629056 4618314449711198942 4626294417619441142 := by
  exact
    tick_tile 520 2149 (by decide)
      (packed_gain_4096 4620864 4629056 10 520 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 535 primes in (4629056, 4637248].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4629056 :
    ThetaTickBand 7 4629056 4637248 4626294417619441142 4634505524469865377 := by
  exact
    tick_tile 535 2151 (by decide)
      (packed_gain_4096 4629056 4637248 10 535 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 520 primes in (4637248, 4645440].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4637248 :
    ThetaTickBand 7 4637248 4645440 4634505524469865377 4642487332706152977 := by
  exact
    tick_tile 520 2153 (by decide)
      (packed_gain_4096 4637248 4645440 10 520 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 535 primes in (4645440, 4653632].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4645440 :
    ThetaTickBand 7 4645440 4653632 4642487332706152977 4650700329559018217 := by
  exact
    tick_tile 535 2155 (by decide)
      (packed_gain_4096 4645440 4653632 10 535 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 520 primes in (4653632, 4661824].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4653632 :
    ThetaTickBand 7 4653632 4661824 4650700329559018217 4658683971490698177 := by
  exact
    tick_tile 520 2157 (by decide)
      (packed_gain_4096 4653632 4661824 10 520 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 541 primes in (4661824, 4670016].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4661824 :
    ThetaTickBand 7 4661824 4670016 4658683971490698177 4666990981017703823 := by
  exact
    tick_tile 541 2159 (by decide)
      (packed_gain_4096 4661824 4670016 10 541 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 538 primes in (4670016, 4678208].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4670016 :
    ThetaTickBand 7 4670016 4678208 4666990981017703823 4675252870092699155 := by
  exact
    tick_tile 538 2161 (by decide)
      (packed_gain_4096 4670016 4678208 10 538 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 558 primes in (4678208, 4686400].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4678208 :
    ThetaTickBand 7 4678208 4686400 4675252870092699155 4683822870210982823 := by
  exact
    tick_tile 558 2162 (by decide)
      (packed_gain_4096 4678208 4686400 10 558 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 515 primes in (4686400, 4694592].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4686400 :
    ThetaTickBand 7 4686400 4694592 4683822870210982823 4691733358775636853 := by
  exact
    tick_tile 515 2164 (by decide)
      (packed_gain_4096 4686400 4694592 10 515 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 557 primes in (4694592, 4702784].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4694592 :
    ThetaTickBand 7 4694592 4702784 4691733358775636853 4700289946879161584 := by
  exact
    tick_tile 557 2166 (by decide)
      (packed_gain_4096 4694592 4702784 10 557 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 518 primes in (4702784, 4710976].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4702784 :
    ThetaTickBand 7 4702784 4710976 4700289946879161584 4708248322781015486 := by
  exact
    tick_tile 518 2168 (by decide)
      (packed_gain_4096 4702784 4710976 10 518 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 544 primes in (4710976, 4719168].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4710976 :
    ThetaTickBand 7 4710976 4719168 4708248322781015486 4716607099997505822 := by
  exact
    tick_tile 544 2170 (by decide)
      (packed_gain_4096 4710976 4719168 10 544 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 525 primes in (4719168, 4727360].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4719168 :
    ThetaTickBand 7 4719168 4727360 4716607099997505822 4724674850109683697 := by
  exact
    tick_tile 525 2172 (by decide)
      (packed_gain_4096 4719168 4727360 10 525 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 550 primes in (4727360, 4735552].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4727360 :
    ThetaTickBand 7 4727360 4735552 4724674850109683697 4733127732714310597 := by
  exact
    tick_tile 550 2174 (by decide)
      (packed_gain_4096 4727360 4735552 10 550 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 531 primes in (4735552, 4743744].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4735552 :
    ThetaTickBand 7 4735552 4743744 4733127732714310597 4741289526008891686 := by
  exact
    tick_tile 531 2176 (by decide)
      (packed_gain_4096 4735552 4743744 10 531 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 515 primes in (4743744, 4751936].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4743744 :
    ThetaTickBand 7 4743744 4751936 4741289526008891686 4749206279669465656 := by
  exact
    tick_tile 515 2178 (by decide)
      (packed_gain_4096 4743744 4751936 10 515 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 534 primes in (4751936, 4760128].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4751936 :
    ThetaTickBand 7 4751936 4760128 4749206279669465656 4757416029073779586 := by
  exact
    tick_tile 534 2179 (by decide)
      (packed_gain_4096 4751936 4760128 10 534 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 533 primes in (4760128, 4768320].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4760128 :
    ThetaTickBand 7 4760128 4768320 4757416029073779586 4765611322420528016 := by
  exact
    tick_tile 533 2181 (by decide)
      (packed_gain_4096 4760128 4768320 10 533 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 519 primes in (4768320, 4776512].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4768320 :
    ThetaTickBand 7 4768320 4776512 4765611322420528016 4773592247106786452 := by
  exact
    tick_tile 519 2183 (by decide)
      (packed_gain_4096 4768320 4776512 10 519 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 530 primes in (4776512, 4784704].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4776512 :
    ThetaTickBand 7 4776512 4784704 4773592247106786452 4781743233982437332 := by
  exact
    tick_tile 530 2185 (by decide)
      (packed_gain_4096 4776512 4784704 10 530 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 520 primes in (4784704, 4792896].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4784704 :
    ThetaTickBand 7 4784704 4792896 4781743233982437332 4789741319565543652 := by
  exact
    tick_tile 520 2187 (by decide)
      (packed_gain_4096 4784704 4792896 10 520 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 534 primes in (4792896, 4801088].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4792896 :
    ThetaTickBand 7 4792896 4801088 4789741319565543652 4797955651511287888 := by
  exact
    tick_tile 534 2189 (by decide)
      (packed_gain_4096 4792896 4801088 10 534 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 545 primes in (4801088, 4809280].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4801088 :
    ThetaTickBand 7 4801088 4809280 4797955651511287888 4806340123001703633 := by
  exact
    tick_tile 545 2191 (by decide)
      (packed_gain_4096 4801088 4809280 10 545 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 523 primes in (4809280, 4817472].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4809280 :
    ThetaTickBand 7 4809280 4817472 4806340123001703633 4814387030085673488 := by
  exact
    tick_tile 523 2193 (by decide)
      (packed_gain_4096 4809280 4817472 10 523 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 532 primes in (4817472, 4825664].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4817472 :
    ThetaTickBand 7 4817472 4825664 4814387030085673488 4822573316728345584 := by
  exact
    tick_tile 532 2194 (by decide)
      (packed_gain_4096 4817472 4825664 10 532 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 518 primes in (4825664, 4833856].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4825664 :
    ThetaTickBand 7 4825664 4833856 4822573316728345584 4830545054454755286 := by
  exact
    tick_tile 518 2196 (by decide)
      (packed_gain_4096 4825664 4833856 10 518 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 558 primes in (4833856, 4842048].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4833856 :
    ThetaTickBand 7 4833856 4842048 4830545054454755286 4839133316310643188 := by
  exact
    tick_tile 558 2198 (by decide)
      (packed_gain_4096 4833856 4842048 10 558 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [4579904, 4842048] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window4579904 :
    ThetaTickBand 7 4579904 4842048 4577247207479705069 4839133316310643188 := by
  have hllll := tick_join cell4579904 cell4588096
  have hlllr := tick_join cell4596288 cell4604480
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell4612672 cell4620864
  have hllrr := tick_join cell4629056 cell4637248
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell4645440 cell4653632
  have hlrlr := tick_join cell4661824 cell4670016
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell4678208 cell4686400
  have hlrrr := tick_join cell4694592 cell4702784
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell4710976 cell4719168
  have hrllr := tick_join cell4727360 cell4735552
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell4743744 cell4751936
  have hrlrr := tick_join cell4760128 cell4768320
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell4776512 cell4784704
  have hrrlr := tick_join cell4792896 cell4801088
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell4809280 cell4817472
  have hrrrr := tick_join cell4825664 cell4833856
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
