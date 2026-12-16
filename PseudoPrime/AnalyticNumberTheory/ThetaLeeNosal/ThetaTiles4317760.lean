/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis4096

/-! # Packed theta tiles from 4317760 to 4579904 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 520 primes in (4317760, 4325952].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4317760 :
    ThetaTickBand 7 4317760 4325952 4314807129236051554 4322751813510962834 := by
  exact
    tick_tile 520 2077 (by decide)
      (packed_gain_4096 4317760 4325952 10 520 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 545 primes in (4325952, 4334144].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4325952 :
    ThetaTickBand 7 4325952 4334144 4322751813510962834 4331079491331354784 := by
  exact
    tick_tile 545 2079 (by decide)
      (packed_gain_4096 4325952 4334144 10 545 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 539 primes in (4334144, 4342336].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4334144 :
    ThetaTickBand 7 4334144 4342336 4331079491331354784 4339316508025701994 := by
  exact
    tick_tile 539 2081 (by decide)
      (packed_gain_4096 4334144 4342336 10 539 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 520 primes in (4342336, 4350528].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4342336 :
    ThetaTickBand 7 4342336 4350528 4339316508025701994 4347264147980534754 := by
  exact
    tick_tile 520 2083 (by decide)
      (packed_gain_4096 4342336 4350528 10 520 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 523 primes in (4350528, 4358720].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4350528 :
    ThetaTickBand 7 4350528 4358720 4347264147980534754 4355258625412723021 := by
  exact
    tick_tile 523 2085 (by decide)
      (packed_gain_4096 4350528 4358720 10 523 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 536 primes in (4358720, 4366912].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4358720 :
    ThetaTickBand 7 4358720 4366912 4355258625412723021 4363452826632243525 := by
  exact
    tick_tile 536 2087 (by decide)
      (packed_gain_4096 4358720 4366912 10 536 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 553 primes in (4366912, 4375104].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4366912 :
    ThetaTickBand 7 4366912 4375104 4363452826632243525 4371907956844831304 := by
  exact
    tick_tile 553 2089 (by decide)
      (packed_gain_4096 4366912 4375104 10 553 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 531 primes in (4375104, 4383296].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4375104 :
    ThetaTickBand 7 4375104 4383296 4371907956844831304 4380027711668923694 := by
  exact
    tick_tile 531 2091 (by decide)
      (packed_gain_4096 4375104 4383296 10 531 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 529 primes in (4383296, 4391488].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4383296 :
    ThetaTickBand 7 4383296 4391488 4380027711668923694 4388117873038920793 := by
  exact
    tick_tile 529 2093 (by decide)
      (packed_gain_4096 4383296 4391488 10 529 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 520 primes in (4391488, 4399680].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4391488 :
    ThetaTickBand 7 4391488 4399680 4388117873038920793 4396071365340462593 := by
  exact
    tick_tile 520 2095 (by decide)
      (packed_gain_4096 4391488 4399680 10 520 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 531 primes in (4399680, 4407872].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4399680 :
    ThetaTickBand 7 4399680 4407872 4396071365340462593 4404194093952477476 := by
  exact
    tick_tile 531 2097 (by decide)
      (packed_gain_4096 4399680 4407872 10 531 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 545 primes in (4407872, 4416064].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4407872 :
    ThetaTickBand 7 4407872 4416064 4404194093952477476 4412531994622089106 := by
  exact
    tick_tile 545 2099 (by decide)
      (packed_gain_4096 4407872 4416064 10 545 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 555 primes in (4416064, 4424256].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4416064 :
    ThetaTickBand 7 4416064 4424256 4412531994622089106 4421023914387919201 := by
  exact
    tick_tile 555 2101 (by decide)
      (packed_gain_4096 4416064 4424256 10 555 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 547 primes in (4424256, 4432448].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4424256 :
    ThetaTickBand 7 4424256 4432448 4421023914387919201 4429394441385895787 := by
  exact
    tick_tile 547 2103 (by decide)
      (packed_gain_4096 4424256 4432448 10 547 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 549 primes in (4432448, 4440640].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4432448 :
    ThetaTickBand 7 4432448 4440640 4429394441385895787 4437796588619846747 := by
  exact
    tick_tile 549 2105 (by decide)
      (packed_gain_4096 4432448 4440640 10 549 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 542 primes in (4440640, 4448832].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4440640 :
    ThetaTickBand 7 4440640 4448832 4437796588619846747 4446092604782777459 := by
  exact
    tick_tile 542 2107 (by decide)
      (packed_gain_4096 4440640 4448832 10 542 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 547 primes in (4448832, 4457024].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4448832 :
    ThetaTickBand 7 4448832 4457024 4446092604782777459 4454466159856673534 := by
  exact
    tick_tile 547 2109 (by decide)
      (packed_gain_4096 4448832 4457024 10 547 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 535 primes in (4457024, 4465216].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4457024 :
    ThetaTickBand 7 4457024 4465216 4454466159856673534 4462657005489297334 := by
  exact
    tick_tile 535 2111 (by decide)
      (packed_gain_4096 4457024 4465216 10 535 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 533 primes in (4465216, 4473408].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4465216 :
    ThetaTickBand 7 4465216 4473408 4462657005489297334 4470818209890489592 := by
  exact
    tick_tile 533 2113 (by decide)
      (packed_gain_4096 4465216 4473408 10 533 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 545 primes in (4473408, 4481600].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4473408 :
    ThetaTickBand 7 4473408 4481600 4470818209890489592 4479164155175744927 := by
  exact
    tick_tile 545 2115 (by decide)
      (packed_gain_4096 4473408 4481600 10 545 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 557 primes in (4481600, 4489792].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4481600 :
    ThetaTickBand 7 4481600 4489792 4479164155175744927 4487694883453196514 := by
  exact
    tick_tile 557 2116 (by decide)
      (packed_gain_4096 4481600 4489792 10 557 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 523 primes in (4489792, 4497984].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4489792 :
    ThetaTickBand 7 4489792 4497984 4487694883453196514 4495705840136777544 := by
  exact
    tick_tile 523 2118 (by decide)
      (packed_gain_4096 4489792 4497984 10 523 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 542 primes in (4497984, 4506176].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4497984 :
    ThetaTickBand 7 4497984 4506176 4495705840136777544 4504008813792562984 := by
  exact
    tick_tile 542 2120 (by decide)
      (packed_gain_4096 4497984 4506176 10 542 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 511 primes in (4506176, 4514368].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4506176 :
    ThetaTickBand 7 4506176 4514368 4504008813792562984 4511837823841011615 := by
  exact
    tick_tile 511 2122 (by decide)
      (packed_gain_4096 4506176 4514368 10 511 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 533 primes in (4514368, 4522560].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4514368 :
    ThetaTickBand 7 4514368 4522560 4511837823841011615 4520004862933287744 := by
  exact
    tick_tile 533 2124 (by decide)
      (packed_gain_4096 4514368 4522560 10 533 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 530 primes in (4522560, 4530752].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4522560 :
    ThetaTickBand 7 4522560 4530752 4520004862933287744 4528126894407289624 := by
  exact
    tick_tile 530 2126 (by decide)
      (packed_gain_4096 4522560 4530752 10 530 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 509 primes in (4530752, 4538944].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4530752 :
    ThetaTickBand 7 4530752 4538944 4528126894407289624 4535928030460983254 := by
  exact
    tick_tile 509 2128 (by decide)
      (packed_gain_4096 4530752 4538944 10 509 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 546 primes in (4538944, 4547136].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4538944 :
    ThetaTickBand 7 4538944 4547136 4535928030460983254 4544297229221579564 := by
  exact
    tick_tile 546 2130 (by decide)
      (packed_gain_4096 4538944 4547136 10 546 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 543 primes in (4547136, 4555328].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4547136 :
    ThetaTickBand 7 4547136 4555328 4544297229221579564 4552621422140362577 := by
  exact
    tick_tile 543 2132 (by decide)
      (packed_gain_4096 4547136 4555328 10 543 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 530 primes in (4555328, 4563520].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4555328 :
    ThetaTickBand 7 4555328 4563520 4552621422140362577 4560747278532378717 := by
  exact
    tick_tile 530 2134 (by decide)
      (packed_gain_4096 4555328 4563520 10 530 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 532 primes in (4563520, 4571712].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4563520 :
    ThetaTickBand 7 4563520 4571712 4560747278532378717 4568904753877123149 := by
  exact
    tick_tile 532 2136 (by decide)
      (packed_gain_4096 4563520 4571712 10 532 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 544 primes in (4571712, 4579904].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4571712 :
    ThetaTickBand 7 4571712 4579904 4568904753877123149 4577247207479705069 := by
  exact
    tick_tile 544 2138 (by decide)
      (packed_gain_4096 4571712 4579904 10 544 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [4317760, 4579904] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window4317760 :
    ThetaTickBand 7 4317760 4579904 4314807129236051554 4577247207479705069 := by
  have hllll := tick_join cell4317760 cell4325952
  have hlllr := tick_join cell4334144 cell4342336
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell4350528 cell4358720
  have hllrr := tick_join cell4366912 cell4375104
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell4383296 cell4391488
  have hlrlr := tick_join cell4399680 cell4407872
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell4416064 cell4424256
  have hlrrr := tick_join cell4432448 cell4440640
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell4448832 cell4457024
  have hrllr := tick_join cell4465216 cell4473408
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell4481600 cell4489792
  have hrlrr := tick_join cell4497984 cell4506176
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell4514368 cell4522560
  have hrrlr := tick_join cell4530752 cell4538944
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell4547136 cell4555328
  have hrrrr := tick_join cell4563520 cell4571712
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
