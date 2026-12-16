/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis4096

/-! # Packed theta tiles from 4055616 to 4317760 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 537 primes in (4055616, 4063808].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4055616 :
    ThetaTickBand 7 4055616 4063808 4053349609809825077 4061520393530253065 := by
  exact
    tick_tile 537 2013 (by decide)
      (packed_gain_4096 4055616 4063808 10 537 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 530 primes in (4063808, 4072000].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4063808 :
    ThetaTickBand 7 4063808 4072000 4061520393530253065 4069585737972447305 := by
  exact
    tick_tile 530 2015 (by decide)
      (packed_gain_4096 4063808 4072000 10 530 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 560 primes in (4072000, 4080192].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4072000 :
    ThetaTickBand 7 4072000 4080192 4069585737972447305 4078108739079402185 := by
  exact
    tick_tile 560 2017 (by decide)
      (packed_gain_4096 4072000 4080192 10 560 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 538 primes in (4080192, 4088384].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4080192 :
    ThetaTickBand 7 4080192 4088384 4078108739079402185 4086297989243394303 := by
  exact
    tick_tile 538 2019 (by decide)
      (packed_gain_4096 4080192 4088384 10 538 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 537 primes in (4088384, 4096576].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4088384 :
    ThetaTickBand 7 4088384 4096576 4086297989243394303 4094473094803657629 := by
  exact
    tick_tile 537 2021 (by decide)
      (packed_gain_4096 4088384 4096576 10 537 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 527 primes in (4096576, 4104768].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4096576 :
    ThetaTickBand 7 4096576 4104768 4094473094803657629 4102497018613210272 := by
  exact
    tick_tile 527 2024 (by decide)
      (packed_gain_4096 4096576 4104768 10 527 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 551 primes in (4104768, 4112960].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4104768 :
    ThetaTickBand 7 4104768 4112960 4102497018613210272 4110887458958833365 := by
  exact
    tick_tile 551 2026 (by decide)
      (packed_gain_4096 4104768 4112960 10 551 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 517 primes in (4112960, 4121152].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4112960 :
    ThetaTickBand 7 4112960 4121152 4110887458958833365 4118761189516612682 := by
  exact
    tick_tile 517 2028 (by decide)
      (packed_gain_4096 4112960 4121152 10 517 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 534 primes in (4121152, 4129344].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4121152 :
    ThetaTickBand 7 4121152 4129344 4118761189516612682 4126894886525416004 := by
  exact
    tick_tile 534 2030 (by decide)
      (packed_gain_4096 4121152 4129344 10 534 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 504 primes in (4129344, 4137536].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4129344 :
    ThetaTickBand 7 4129344 4137536 4126894886525416004 4134572635599137612 := by
  exact
    tick_tile 504 2032 (by decide)
      (packed_gain_4096 4129344 4137536 10 504 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 545 primes in (4137536, 4145728].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4137536 :
    ThetaTickBand 7 4137536 4145728 4134572635599137612 4142876043592135827 := by
  exact
    tick_tile 545 2034 (by decide)
      (packed_gain_4096 4137536 4145728 10 545 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 540 primes in (4145728, 4153920].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4145728 :
    ThetaTickBand 7 4145728 4153920 4142876043592135827 4151104341620474547 := by
  exact
    tick_tile 540 2036 (by decide)
      (packed_gain_4096 4145728 4153920 10 540 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 558 primes in (4153920, 4162112].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4153920 :
    ThetaTickBand 7 4153920 4162112 4151104341620474547 4159608017746378689 := by
  exact
    tick_tile 558 2038 (by decide)
      (packed_gain_4096 4153920 4162112 10 558 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 540 primes in (4162112, 4170304].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4162112 :
    ThetaTickBand 7 4162112 4170304 4159608017746378689 4167838445577810489 := by
  exact
    tick_tile 540 2040 (by decide)
      (packed_gain_4096 4162112 4170304 10 540 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 521 primes in (4170304, 4178496].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4170304 :
    ThetaTickBand 7 4170304 4178496 4167838445577810489 4175780308638051061 := by
  exact
    tick_tile 521 2042 (by decide)
      (packed_gain_4096 4170304 4178496 10 521 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 558 primes in (4178496, 4186688].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4178496 :
    ThetaTickBand 7 4178496 4186688 4175780308638051061 4184287276073545675 := by
  exact
    tick_tile 558 2044 (by decide)
      (packed_gain_4096 4178496 4186688 10 558 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 544 primes in (4186688, 4194880].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4186688 :
    ThetaTickBand 7 4186688 4194880 4184287276073545675 4192581872344200331 := by
  exact
    tick_tile 544 2046 (by decide)
      (packed_gain_4096 4186688 4194880 10 544 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 537 primes in (4194880, 4203072].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4194880 :
    ThetaTickBand 7 4194880 4203072 4192581872344200331 4200770786875987684 := by
  exact
    tick_tile 537 2048 (by decide)
      (packed_gain_4096 4194880 4203072 10 537 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 547 primes in (4203072, 4211264].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4203072 :
    ThetaTickBand 7 4203072 4211264 4200770786875987684 4209113262330033484 := by
  exact
    tick_tile 547 2050 (by decide)
      (packed_gain_4096 4203072 4211264 10 547 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 523 primes in (4211264, 4219456].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4211264 :
    ThetaTickBand 7 4211264 4219456 4209113262330033484 4217090724305751043 := by
  exact
    tick_tile 523 2052 (by decide)
      (packed_gain_4096 4211264 4219456 10 523 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 543 primes in (4219456, 4227648].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4219456 :
    ThetaTickBand 7 4219456 4227648 4217090724305751043 4225374306971770810 := by
  exact
    tick_tile 543 2054 (by decide)
      (packed_gain_4096 4219456 4227648 10 543 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 530 primes in (4227648, 4235840].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4227648 :
    ThetaTickBand 7 4227648 4235840 4225374306971770810 4233460599758570050 := by
  exact
    tick_tile 530 2056 (by decide)
      (packed_gain_4096 4227648 4235840 10 530 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 533 primes in (4235840, 4244032].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4235840 :
    ThetaTickBand 7 4235840 4244032 4233460599758570050 4241593695737085467 := by
  exact
    tick_tile 533 2058 (by decide)
      (packed_gain_4096 4235840 4244032 10 533 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 537 primes in (4244032, 4252224].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4244032 :
    ThetaTickBand 7 4244032 4252224 4241593695737085467 4249788865500551408 := by
  exact
    tick_tile 537 2060 (by decide)
      (packed_gain_4096 4244032 4252224 10 537 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 537 primes in (4252224, 4260416].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4252224 :
    ThetaTickBand 7 4252224 4260416 4249788865500551408 4257985070632906988 := by
  exact
    tick_tile 537 2062 (by decide)
      (packed_gain_4096 4252224 4260416 10 537 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 527 primes in (4260416, 4268608].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4260416 :
    ThetaTickBand 7 4260416 4268608 4257985070632906988 4266029660324901018 := by
  exact
    tick_tile 527 2064 (by decide)
      (packed_gain_4096 4260416 4268608 10 527 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 530 primes in (4268608, 4276800].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4268608 :
    ThetaTickBand 7 4268608 4276800 4266029660324901018 4274121062474004278 := by
  exact
    tick_tile 530 2066 (by decide)
      (packed_gain_4096 4268608 4276800 10 530 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 526 primes in (4276800, 4284992].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4276800 :
    ThetaTickBand 7 4276800 4284992 4274121062474004278 4282152405577700100 := by
  exact
    tick_tile 526 2068 (by decide)
      (packed_gain_4096 4276800 4284992 10 526 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 530 primes in (4284992, 4293184].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4284992 :
    ThetaTickBand 7 4284992 4293184 4282152405577700100 4290245837319198250 := by
  exact
    tick_tile 530 2070 (by decide)
      (packed_gain_4096 4284992 4293184 10 530 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 535 primes in (4293184, 4301376].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4293184 :
    ThetaTickBand 7 4293184 4301376 4290245837319198250 4298416643498784775 := by
  exact
    tick_tile 535 2072 (by decide)
      (packed_gain_4096 4293184 4301376 10 535 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 541 primes in (4301376, 4309568].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4301376 :
    ThetaTickBand 7 4301376 4309568 4298416643498784775 4306680115586489614 := by
  exact
    tick_tile 541 2073 (by decide)
      (packed_gain_4096 4301376 4309568 10 541 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 532 primes in (4309568, 4317760].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4309568 :
    ThetaTickBand 7 4309568 4317760 4306680115586489614 4314807129236051554 := by
  exact
    tick_tile 532 2075 (by decide)
      (packed_gain_4096 4309568 4317760 10 532 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [4055616, 4317760] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window4055616 :
    ThetaTickBand 7 4055616 4317760 4053349609809825077 4314807129236051554 := by
  have hllll := tick_join cell4055616 cell4063808
  have hlllr := tick_join cell4072000 cell4080192
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell4088384 cell4096576
  have hllrr := tick_join cell4104768 cell4112960
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell4121152 cell4129344
  have hlrlr := tick_join cell4137536 cell4145728
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell4153920 cell4162112
  have hlrrr := tick_join cell4170304 cell4178496
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell4186688 cell4194880
  have hrllr := tick_join cell4203072 cell4211264
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell4219456 cell4227648
  have hrlrr := tick_join cell4235840 cell4244032
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell4252224 cell4260416
  have hrrlr := tick_join cell4268608 cell4276800
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell4284992 cell4293184
  have hrrrr := tick_join cell4301376 cell4309568
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
