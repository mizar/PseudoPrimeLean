/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis4096

/-! # Packed theta tiles from 4842048 to 5104192 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 527 primes in (4842048, 4850240].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4842048 :
    ThetaTickBand 7 4842048 4850240 4839133316310643188 4847245344294634070 := by
  exact
    tick_tile 527 2200 (by decide)
      (packed_gain_4096 4842048 4850240 10 527 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 526 primes in (4850240, 4858432].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4850240 :
    ThetaTickBand 7 4850240 4858432 4847245344294634070 4855342871675136848 := by
  exact
    tick_tile 526 2202 (by decide)
      (packed_gain_4096 4850240 4858432 10 526 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 542 primes in (4858432, 4866624].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4858432 :
    ThetaTickBand 7 4858432 4866624 4855342871675136848 4863687626334118918 := by
  exact
    tick_tile 542 2204 (by decide)
      (packed_gain_4096 4858432 4866624 10 542 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 534 primes in (4866624, 4874816].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4866624 :
    ThetaTickBand 7 4866624 4874816 4863687626334118918 4871910110816987056 := by
  exact
    tick_tile 534 2206 (by decide)
      (packed_gain_4096 4866624 4874816 10 534 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 538 primes in (4874816, 4883008].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4874816 :
    ThetaTickBand 7 4874816 4883008 4871910110816987056 4880195091781998778 := by
  exact
    tick_tile 538 2207 (by decide)
      (packed_gain_4096 4874816 4883008 10 538 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 552 primes in (4883008, 4891200].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4883008 :
    ThetaTickBand 7 4883008 4891200 4880195091781998778 4888696593856209970 := by
  exact
    tick_tile 552 2209 (by decide)
      (packed_gain_4096 4883008 4891200 10 552 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 548 primes in (4891200, 4899392].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4891200 :
    ThetaTickBand 7 4891200 4899392 4888696593856209970 4897137409372273094 := by
  exact
    tick_tile 548 2211 (by decide)
      (packed_gain_4096 4891200 4899392 10 548 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 535 primes in (4899392, 4907584].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4899392 :
    ThetaTickBand 7 4899392 4907584 4897137409372273094 4905378881776918919 := by
  exact
    tick_tile 535 2213 (by decide)
      (packed_gain_4096 4899392 4907584 10 535 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 526 primes in (4907584, 4915776].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4907584 :
    ThetaTickBand 7 4907584 4915776 4905378881776918919 4913482591242056135 := by
  exact
    tick_tile 526 2215 (by decide)
      (packed_gain_4096 4907584 4915776 10 526 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 533 primes in (4915776, 4923968].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4915776 :
    ThetaTickBand 7 4915776 4923968 4913482591242056135 4921695033574102009 := by
  exact
    tick_tile 533 2217 (by decide)
      (packed_gain_4096 4915776 4923968 10 533 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 526 primes in (4923968, 4932160].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4923968 :
    ThetaTickBand 7 4923968 4932160 4921695033574102009 4929800495841328163 := by
  exact
    tick_tile 526 2219 (by decide)
      (packed_gain_4096 4923968 4932160 10 526 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 533 primes in (4932160, 4940352].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4932160 :
    ThetaTickBand 7 4932160 4940352 4929800495841328163 4938014711260044223 := by
  exact
    tick_tile 533 2220 (by decide)
      (packed_gain_4096 4932160 4940352 10 533 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 532 primes in (4940352, 4948544].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4940352 :
    ThetaTickBand 7 4940352 4948544 4938014711260044223 4946214397995841955 := by
  exact
    tick_tile 532 2222 (by decide)
      (packed_gain_4096 4940352 4948544 10 532 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 542 primes in (4948544, 4956736].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4948544 :
    ThetaTickBand 7 4948544 4956736 4946214397995841955 4954569111828367879 := by
  exact
    tick_tile 542 2224 (by decide)
      (packed_gain_4096 4948544 4956736 10 542 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 539 primes in (4956736, 4964928].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4956736 :
    ThetaTickBand 7 4956736 4964928 4954569111828367879 4962878472997714116 := by
  exact
    tick_tile 539 2226 (by decide)
      (packed_gain_4096 4956736 4964928 10 539 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 537 primes in (4964928, 4973120].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4964928 :
    ThetaTickBand 7 4964928 4973120 4962878472997714116 4971157887959507124 := by
  exact
    tick_tile 537 2228 (by decide)
      (packed_gain_4096 4964928 4973120 10 537 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 533 primes in (4973120, 4981312].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4973120 :
    ThetaTickBand 7 4973120 4981312 4971157887959507124 4979376509480183249 := by
  exact
    tick_tile 533 2230 (by decide)
      (packed_gain_4096 4973120 4981312 10 533 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 553 primes in (4981312, 4989504].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4981312 :
    ThetaTickBand 7 4981312 4989504 4979376509480183249 4987904435219240337 := by
  exact
    tick_tile 553 2231 (by decide)
      (packed_gain_4096 4981312 4989504 10 553 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 520 primes in (4989504, 4997696].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4989504 :
    ThetaTickBand 7 4989504 4997696 4987904435219240337 4995924315691559377 := by
  exact
    tick_tile 520 2233 (by decide)
      (packed_gain_4096 4989504 4997696 10 520 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 515 primes in (4997696, 5005888].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell4997696 :
    ThetaTickBand 7 4997696 5005888 4995924315691559377 5003867926780349097 := by
  exact
    tick_tile 515 2235 (by decide)
      (packed_gain_4096 4997696 5005888 10 515 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 528 primes in (5005888, 5014080].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5005888 :
    ThetaTickBand 7 5005888 5014080 5003867926780349097 5012012920957116105 := by
  exact
    tick_tile 528 2237 (by decide)
      (packed_gain_4096 5005888 5014080 10 528 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 534 primes in (5014080, 5022272].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5014080 :
    ThetaTickBand 7 5014080 5022272 5012012920957116105 5020251345017852481 := by
  exact
    tick_tile 534 2239 (by decide)
      (packed_gain_4096 5014080 5022272 10 534 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 544 primes in (5022272, 5030464].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5022272 :
    ThetaTickBand 7 5022272 5030464 5020251345017852481 5028644934693862433 := by
  exact
    tick_tile 544 2241 (by decide)
      (packed_gain_4096 5022272 5030464 10 544 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 512 primes in (5030464, 5038656].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5030464 :
    ThetaTickBand 7 5030464 5038656 5028644934693862433 5036545618190843937 := by
  exact
    tick_tile 512 2242 (by decide)
      (packed_gain_4096 5030464 5038656 10 512 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 522 primes in (5038656, 5046848].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5038656 :
    ThetaTickBand 7 5038656 5046848 5036545618190843937 5044601461187114583 := by
  exact
    tick_tile 522 2244 (by decide)
      (packed_gain_4096 5038656 5046848 10 522 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 536 primes in (5046848, 5055040].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5046848 :
    ThetaTickBand 7 5046848 5055040 5044601461187114583 5052874231877495607 := by
  exact
    tick_tile 536 2246 (by decide)
      (packed_gain_4096 5046848 5055040 10 536 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 539 primes in (5055040, 5063232].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5055040 :
    ThetaTickBand 7 5055040 5063232 5052874231877495607 5061194179405853842 := by
  exact
    tick_tile 539 2248 (by decide)
      (packed_gain_4096 5055040 5063232 10 539 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 530 primes in (5063232, 5071424].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5063232 :
    ThetaTickBand 7 5063232 5071424 5061194179405853842 5069376061866392482 := by
  exact
    tick_tile 530 2250 (by decide)
      (packed_gain_4096 5063232 5071424 10 530 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 525 primes in (5071424, 5079616].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5071424 :
    ThetaTickBand 7 5071424 5079616 5069376061866392482 5077481605231341757 := by
  exact
    tick_tile 525 2251 (by decide)
      (packed_gain_4096 5071424 5079616 10 525 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 545 primes in (5079616, 5087808].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5079616 :
    ThetaTickBand 7 5079616 5087808 5077481605231341757 5085896810524000732 := by
  exact
    tick_tile 545 2253 (by decide)
      (packed_gain_4096 5079616 5087808 10 545 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 518 primes in (5087808, 5096000].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5087808 :
    ThetaTickBand 7 5087808 5096000 5085896810524000732 5093895950097191414 := by
  exact
    tick_tile 518 2255 (by decide)
      (packed_gain_4096 5087808 5096000 10 518 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 529 primes in (5096000, 5104192].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5096000 :
    ThetaTickBand 7 5096000 5104192 5093895950097191414 5102065806214930079 := by
  exact
    tick_tile 529 2257 (by decide)
      (packed_gain_4096 5096000 5104192 10 529 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [4842048, 5104192] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window4842048 :
    ThetaTickBand 7 4842048 5104192 4839133316310643188 5102065806214930079 := by
  have hllll := tick_join cell4842048 cell4850240
  have hlllr := tick_join cell4858432 cell4866624
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell4874816 cell4883008
  have hllrr := tick_join cell4891200 cell4899392
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell4907584 cell4915776
  have hlrlr := tick_join cell4923968 cell4932160
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell4940352 cell4948544
  have hlrrr := tick_join cell4956736 cell4964928
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell4973120 cell4981312
  have hrllr := tick_join cell4989504 cell4997696
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell5005888 cell5014080
  have hrlrr := tick_join cell5022272 cell5030464
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell5038656 cell5046848
  have hrrlr := tick_join cell5055040 cell5063232
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell5071424 cell5079616
  have hrrrr := tick_join cell5087808 cell5096000
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
