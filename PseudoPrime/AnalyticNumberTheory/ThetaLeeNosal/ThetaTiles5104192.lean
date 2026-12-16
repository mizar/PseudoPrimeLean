/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis4096

/-! # Packed theta tiles from 5104192 to 5366336 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 518 primes in (5104192, 5112384].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5104192 :
    ThetaTickBand 7 5104192 5112384 5102065806214930079 5110066610302805377 := by
  exact
    tick_tile 518 2259 (by decide)
      (packed_gain_4096 5104192 5112384 10 518 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 528 primes in (5112384, 5120576].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5112384 :
    ThetaTickBand 7 5112384 5120576 5110066610302805377 5118222719436496753 := by
  exact
    tick_tile 528 2261 (by decide)
      (packed_gain_4096 5112384 5120576 10 528 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 538 primes in (5120576, 5128768].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5120576 :
    ThetaTickBand 7 5120576 5128768 5118222719436496753 5126534161725571221 := by
  exact
    tick_tile 538 2262 (by decide)
      (packed_gain_4096 5120576 5128768 10 538 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 537 primes in (5128768, 5136960].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5128768 :
    ThetaTickBand 7 5128768 5136960 5126534161725571221 5134831013648414862 := by
  exact
    tick_tile 537 2264 (by decide)
      (packed_gain_4096 5128768 5136960 10 537 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 542 primes in (5136960, 5145152].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5136960 :
    ThetaTickBand 7 5136960 5145152 5134831013648414862 5143205982463303300 := by
  exact
    tick_tile 542 2266 (by decide)
      (packed_gain_4096 5136960 5145152 10 542 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 513 primes in (5145152, 5153344].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5145152 :
    ThetaTickBand 7 5145152 5153344 5143205982463303300 5151133661502203962 := by
  exact
    tick_tile 513 2268 (by decide)
      (packed_gain_4096 5145152 5153344 10 513 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 530 primes in (5153344, 5161536].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5153344 :
    ThetaTickBand 7 5153344 5161536 5151133661502203962 5159324894290613342 := by
  exact
    tick_tile 530 2270 (by decide)
      (packed_gain_4096 5153344 5161536 10 530 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 528 primes in (5161536, 5169728].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5161536 :
    ThetaTickBand 7 5161536 5169728 5159324894290613342 5167486055367028238 := by
  exact
    tick_tile 528 2271 (by decide)
      (packed_gain_4096 5161536 5169728 10 528 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 516 primes in (5169728, 5177920].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5169728 :
    ThetaTickBand 7 5169728 5177920 5167486055367028238 5175462553726005134 := by
  exact
    tick_tile 516 2273 (by decide)
      (packed_gain_4096 5169728 5177920 10 516 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 526 primes in (5177920, 5186112].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5177920 :
    ThetaTickBand 7 5177920 5186112 5175462553726005134 5183594468108651452 := by
  exact
    tick_tile 526 2275 (by decide)
      (packed_gain_4096 5177920 5186112 10 526 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 517 primes in (5186112, 5194304].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5186112 :
    ThetaTickBand 7 5186112 5194304 5183594468108651452 5191588060418099175 := by
  exact
    tick_tile 517 2277 (by decide)
      (packed_gain_4096 5186112 5194304 10 517 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 539 primes in (5194304, 5202496].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5194304 :
    ThetaTickBand 7 5194304 5202496 5191588060418099175 5199922656125970762 := by
  exact
    tick_tile 539 2279 (by decide)
      (packed_gain_4096 5194304 5202496 10 539 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 543 primes in (5202496, 5210688].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5202496 :
    ThetaTickBand 7 5202496 5210688 5199922656125970762 5208319959572694267 := by
  exact
    tick_tile 543 2280 (by decide)
      (packed_gain_4096 5202496 5210688 10 543 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 532 primes in (5210688, 5218880].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5210688 :
    ThetaTickBand 7 5210688 5218880 5208319959572694267 5216547988655587299 := by
  exact
    tick_tile 532 2282 (by decide)
      (packed_gain_4096 5210688 5218880 10 532 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 531 primes in (5218880, 5227072].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5218880 :
    ThetaTickBand 7 5218880 5227072 5216547988655587299 5224761385337546454 := by
  exact
    tick_tile 531 2284 (by decide)
      (packed_gain_4096 5218880 5227072 10 531 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 528 primes in (5227072, 5235264].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5227072 :
    ThetaTickBand 7 5227072 5235264 5224761385337546454 5232929206400709270 := by
  exact
    tick_tile 528 2286 (by decide)
      (packed_gain_4096 5227072 5235264 10 528 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 536 primes in (5235264, 5243456].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5235264 :
    ThetaTickBand 7 5235264 5243456 5232929206400709270 5241221621245893878 := by
  exact
    tick_tile 536 2288 (by decide)
      (packed_gain_4096 5235264 5243456 10 536 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 552 primes in (5243456, 5251648].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5243456 :
    ThetaTickBand 7 5243456 5251648 5241221621245893878 5249762436488127494 := by
  exact
    tick_tile 552 2289 (by decide)
      (packed_gain_4096 5243456 5251648 10 552 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 513 primes in (5251648, 5259840].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5251648 :
    ThetaTickBand 7 5251648 5259840 5249762436488127494 5257700625414724403 := by
  exact
    tick_tile 513 2291 (by decide)
      (packed_gain_4096 5251648 5259840 10 513 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 540 primes in (5259840, 5268032].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5259840 :
    ThetaTickBand 7 5259840 5268032 5257700625414724403 5266057455438274823 := by
  exact
    tick_tile 540 2293 (by decide)
      (packed_gain_4096 5259840 5268032 10 540 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 529 primes in (5268032, 5276224].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5268032 :
    ThetaTickBand 7 5268032 5276224 5266057455438274823 5274244876982054657 := by
  exact
    tick_tile 529 2295 (by decide)
      (packed_gain_4096 5268032 5276224 10 529 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 511 primes in (5276224, 5284416].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5276224 :
    ThetaTickBand 7 5276224 5284416 5274244876982054657 5282154503496328239 := by
  exact
    tick_tile 511 2297 (by decide)
      (packed_gain_4096 5276224 5284416 10 511 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 540 primes in (5284416, 5292608].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5284416 :
    ThetaTickBand 7 5284416 5292608 5282154503496328239 5290513850649013659 := by
  exact
    tick_tile 540 2298 (by decide)
      (packed_gain_4096 5284416 5292608 10 540 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 526 primes in (5292608, 5300800].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5292608 :
    ThetaTickBand 7 5292608 5300800 5290513850649013659 5298657288708347161 := by
  exact
    tick_tile 526 2300 (by decide)
      (packed_gain_4096 5292608 5300800 10 526 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 541 primes in (5300800, 5308992].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5300800 :
    ThetaTickBand 7 5300800 5308992 5298657288708347161 5307033790723190436 := by
  exact
    tick_tile 541 2302 (by decide)
      (packed_gain_4096 5300800 5308992 10 541 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 525 primes in (5308992, 5317184].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5308992 :
    ThetaTickBand 7 5308992 5317184 5307033790723190436 5315163369461538111 := by
  exact
    tick_tile 525 2304 (by decide)
      (packed_gain_4096 5308992 5317184 10 525 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 519 primes in (5317184, 5325376].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5317184 :
    ThetaTickBand 7 5317184 5325376 5315163369461538111 5323200838806734199 := by
  exact
    tick_tile 519 2305 (by decide)
      (packed_gain_4096 5317184 5325376 10 519 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 537 primes in (5325376, 5333568].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5325376 :
    ThetaTickBand 7 5325376 5333568 5323200838806734199 5331517890829675683 := by
  exact
    tick_tile 537 2307 (by decide)
      (packed_gain_4096 5325376 5333568 10 537 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 529 primes in (5333568, 5341760].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5333568 :
    ThetaTickBand 7 5333568 5341760 5331517890829675683 5339711851822765828 := by
  exact
    tick_tile 529 2309 (by decide)
      (packed_gain_4096 5333568 5341760 10 529 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 525 primes in (5341760, 5349952].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5341760 :
    ThetaTickBand 7 5341760 5349952 5339711851822765828 5347844660181093103 := by
  exact
    tick_tile 525 2311 (by decide)
      (packed_gain_4096 5341760 5349952 10 525 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 529 primes in (5349952, 5358144].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5349952 :
    ThetaTickBand 7 5349952 5358144 5347844660181093103 5356040243121471631 := by
  exact
    tick_tile 529 2312 (by decide)
      (packed_gain_4096 5349952 5358144 10 529 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 523 primes in (5358144, 5366336].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5358144 :
    ThetaTickBand 7 5358144 5366336 5356040243121471631 5364143670349919709 := by
  exact
    tick_tile 523 2314 (by decide)
      (packed_gain_4096 5358144 5366336 10 523 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [5104192, 5366336] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window5104192 :
    ThetaTickBand 7 5104192 5366336 5102065806214930079 5364143670349919709 := by
  have hllll := tick_join cell5104192 cell5112384
  have hlllr := tick_join cell5120576 cell5128768
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell5136960 cell5145152
  have hllrr := tick_join cell5153344 cell5161536
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell5169728 cell5177920
  have hlrlr := tick_join cell5186112 cell5194304
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell5202496 cell5210688
  have hlrrr := tick_join cell5218880 cell5227072
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell5235264 cell5243456
  have hrllr := tick_join cell5251648 cell5259840
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell5268032 cell5276224
  have hrlrr := tick_join cell5284416 cell5292608
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell5300800 cell5308992
  have hrrlr := tick_join cell5317184 cell5325376
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell5333568 cell5341760
  have hrrrr := tick_join cell5349952 cell5358144
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
