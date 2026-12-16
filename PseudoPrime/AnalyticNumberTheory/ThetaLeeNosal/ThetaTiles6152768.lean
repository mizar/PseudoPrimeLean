/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis4096

/-! # Packed theta tiles from 6152768 to 6414912 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 528 primes in (6152768, 6160960].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6152768 :
    ThetaTickBand 7 6152768 6160960 6149389132824734367 6157643045199885711 := by
  exact
    tick_tile 528 2480 (by decide)
      (packed_gain_4096 6152768 6160960 10 528 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 535 primes in (6160960, 6169152].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6160960 :
    ThetaTickBand 7 6160960 6169152 6157643045199885711 6166007097794498746 := by
  exact
    tick_tile 535 2482 (by decide)
      (packed_gain_4096 6160960 6169152 10 535 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 517 primes in (6169152, 6177344].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6169152 :
    ThetaTickBand 7 6169152 6177344 6166007097794498746 6174090429990700690 := by
  exact
    tick_tile 517 2483 (by decide)
      (packed_gain_4096 6169152 6177344 10 517 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 508 primes in (6177344, 6185536].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6177344 :
    ThetaTickBand 7 6177344 6185536 6174090429990700690 6182033720660668222 := by
  exact
    tick_tile 508 2485 (by decide)
      (packed_gain_4096 6177344 6185536 10 508 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 503 primes in (6185536, 6193728].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6185536 :
    ThetaTickBand 7 6185536 6193728 6182033720660668222 6189899495932610298 := by
  exact
    tick_tile 503 2487 (by decide)
      (packed_gain_4096 6185536 6193728 10 503 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 554 primes in (6193728, 6201920].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6193728 :
    ThetaTickBand 7 6193728 6201920 6189899495932610298 6198563528343131532 := by
  exact
    tick_tile 554 2488 (by decide)
      (packed_gain_4096 6193728 6201920 10 554 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 525 primes in (6201920, 6210112].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6201920 :
    ThetaTickBand 7 6201920 6210112 6198563528343131532 6206774722266484407 := by
  exact
    tick_tile 525 2490 (by decide)
      (packed_gain_4096 6201920 6210112 10 525 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 501 primes in (6210112, 6218304].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6210112 :
    ThetaTickBand 7 6210112 6218304 6206774722266484407 6214611208613237283 := by
  exact
    tick_tile 501 2492 (by decide)
      (packed_gain_4096 6210112 6218304 10 501 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 512 primes in (6218304, 6226496].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6218304 :
    ThetaTickBand 7 6218304 6226496 6214611208613237283 6222620428444841507 := by
  exact
    tick_tile 512 2493 (by decide)
      (packed_gain_4096 6218304 6226496 10 512 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 533 primes in (6226496, 6234688].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6226496 :
    ThetaTickBand 7 6226496 6234688 6222620428444841507 6230958853075010842 := by
  exact
    tick_tile 533 2495 (by decide)
      (packed_gain_4096 6226496 6234688 10 533 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 522 primes in (6234688, 6242880].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6234688 :
    ThetaTickBand 7 6234688 6242880 6230958853075010842 6239125876380390508 := by
  exact
    tick_tile 522 2496 (by decide)
      (packed_gain_4096 6234688 6242880 10 522 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 523 primes in (6242880, 6251072].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6242880 :
    ThetaTickBand 7 6242880 6251072 6239125876380390508 6247309231952013879 := by
  exact
    tick_tile 523 2498 (by decide)
      (packed_gain_4096 6242880 6251072 10 523 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 534 primes in (6251072, 6259264].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6251072 :
    ThetaTickBand 7 6251072 6259264 6247309231952013879 6255665404113753057 := by
  exact
    tick_tile 534 2500 (by decide)
      (packed_gain_4096 6251072 6259264 10 534 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 522 primes in (6259264, 6267456].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6259264 :
    ThetaTickBand 7 6259264 6267456 6255665404113753057 6263834480594513985 := by
  exact
    tick_tile 522 2501 (by decide)
      (packed_gain_4096 6259264 6267456 10 522 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 536 primes in (6267456, 6275648].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6267456 :
    ThetaTickBand 7 6267456 6275648 6263834480594513985 6272223351931980505 := by
  exact
    tick_tile 536 2503 (by decide)
      (packed_gain_4096 6267456 6275648 10 536 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 535 primes in (6275648, 6283840].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6275648 :
    ThetaTickBand 7 6275648 6283840 6272223351931980505 6280597270987943660 := by
  exact
    tick_tile 535 2505 (by decide)
      (packed_gain_4096 6275648 6283840 10 535 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 528 primes in (6283840, 6292032].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6283840 :
    ThetaTickBand 7 6283840 6292032 6280597270987943660 6288862313271491996 := by
  exact
    tick_tile 528 2506 (by decide)
      (packed_gain_4096 6283840 6292032 10 528 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 547 primes in (6292032, 6300224].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6292032 :
    ThetaTickBand 7 6292032 6300224 6288862313271491996 6297425485933527099 := by
  exact
    tick_tile 547 2508 (by decide)
      (packed_gain_4096 6292032 6300224 10 547 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 531 primes in (6300224, 6308416].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6300224 :
    ThetaTickBand 7 6300224 6308416 6297425485933527099 6305738872774314321 := by
  exact
    tick_tile 531 2510 (by decide)
      (packed_gain_4096 6300224 6308416 10 531 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 507 primes in (6308416, 6316608].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6308416 :
    ThetaTickBand 7 6308416 6316608 6305738872774314321 6313677172123656306 := by
  exact
    tick_tile 507 2511 (by decide)
      (packed_gain_4096 6308416 6316608 10 507 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 537 primes in (6316608, 6324800].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6316608 :
    ThetaTickBand 7 6316608 6324800 6313677172123656306 6322085890206621105 := by
  exact
    tick_tile 537 2513 (by decide)
      (packed_gain_4096 6316608 6324800 10 537 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 532 primes in (6324800, 6332992].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6324800 :
    ThetaTickBand 7 6324800 6332992 6322085890206621105 6330417004313166069 := by
  exact
    tick_tile 532 2514 (by decide)
      (packed_gain_4096 6324800 6332992 10 532 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 502 primes in (6332992, 6341184].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6332992 :
    ThetaTickBand 7 6332992 6341184 6330417004313166069 6338278968508083183 := by
  exact
    tick_tile 502 2516 (by decide)
      (packed_gain_4096 6332992 6341184 10 502 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 525 primes in (6341184, 6349376].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6341184 :
    ThetaTickBand 7 6341184 6349376 6338278968508083183 6346501820853543558 := by
  exact
    tick_tile 525 2518 (by decide)
      (packed_gain_4096 6341184 6349376 10 525 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 522 primes in (6349376, 6357568].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6349376 :
    ThetaTickBand 7 6349376 6357568 6346501820853543558 6354678359344025124 := by
  exact
    tick_tile 522 2519 (by decide)
      (packed_gain_4096 6349376 6357568 10 522 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 516 primes in (6357568, 6365760].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6357568 :
    ThetaTickBand 7 6357568 6365760 6354678359344025124 6362761579885675128 := by
  exact
    tick_tile 516 2521 (by decide)
      (packed_gain_4096 6357568 6365760 10 516 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 503 primes in (6365760, 6373952].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6365760 :
    ThetaTickBand 7 6365760 6373952 6362761579885675128 6370641801037357173 := by
  exact
    tick_tile 503 2523 (by decide)
      (packed_gain_4096 6365760 6373952 10 503 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 514 primes in (6373952, 6382144].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6373952 :
    ThetaTickBand 7 6373952 6382144 6370641801037357173 6378695013999914619 := by
  exact
    tick_tile 514 2524 (by decide)
      (packed_gain_4096 6373952 6382144 10 514 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 501 primes in (6382144, 6390336].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6382144 :
    ThetaTickBand 7 6382144 6390336 6378695013999914619 6386545189844246961 := by
  exact
    tick_tile 501 2526 (by decide)
      (packed_gain_4096 6382144 6390336 10 501 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 528 primes in (6390336, 6398528].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6390336 :
    ThetaTickBand 7 6390336 6398528 6386545189844246961 6394819106199896961 := by
  exact
    tick_tile 528 2527 (by decide)
      (packed_gain_4096 6390336 6398528 10 528 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 522 primes in (6398528, 6406720].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6398528 :
    ThetaTickBand 7 6398528 6406720 6394819106199896961 6402999669341428653 := by
  exact
    tick_tile 522 2529 (by decide)
      (packed_gain_4096 6398528 6406720 10 522 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 516 primes in (6406720, 6414912].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell6406720 :
    ThetaTickBand 7 6406720 6414912 6402999669341428653 6411086863024748985 := by
  exact
    tick_tile 516 2531 (by decide)
      (packed_gain_4096 6406720 6414912 10 516 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [6152768, 6414912] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window6152768 :
    ThetaTickBand 7 6152768 6414912 6149389132824734367 6411086863024748985 := by
  have hllll := tick_join cell6152768 cell6160960
  have hlllr := tick_join cell6169152 cell6177344
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell6185536 cell6193728
  have hllrr := tick_join cell6201920 cell6210112
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell6218304 cell6226496
  have hlrlr := tick_join cell6234688 cell6242880
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell6251072 cell6259264
  have hlrrr := tick_join cell6267456 cell6275648
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell6283840 cell6292032
  have hrllr := tick_join cell6300224 cell6308416
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell6316608 cell6324800
  have hrlrr := tick_join cell6332992 cell6341184
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell6349376 cell6357568
  have hrrlr := tick_join cell6365760 cell6373952
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell6382144 cell6390336
  have hrrrr := tick_join cell6398528 cell6406720
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
