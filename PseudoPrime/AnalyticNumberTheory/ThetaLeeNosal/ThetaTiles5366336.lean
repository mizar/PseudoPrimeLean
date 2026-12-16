/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis4096

/-! # Packed theta tiles from 5366336 to 5628480 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 525 primes in (5366336, 5374528].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5366336 :
    ThetaTickBand 7 5366336 5374528 5364143670349919709 5372278887464980059 := by
  exact
    tick_tile 525 2316 (by decide)
      (packed_gain_4096 5366336 5374528 10 525 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 550 primes in (5374528, 5382720].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5374528 :
    ThetaTickBand 7 5374528 5382720 5372278887464980059 5380802337187760359 := by
  exact
    tick_tile 550 2318 (by decide)
      (packed_gain_4096 5374528 5382720 10 550 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 530 primes in (5382720, 5390912].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5382720 :
    ThetaTickBand 7 5382720 5390912 5380802337187760359 5389016650508692899 := by
  exact
    tick_tile 530 2320 (by decide)
      (packed_gain_4096 5382720 5390912 10 530 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 519 primes in (5390912, 5399104].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5390912 :
    ThetaTickBand 7 5390912 5399104 5389016650508692899 5397061267346140536 := by
  exact
    tick_tile 519 2321 (by decide)
      (packed_gain_4096 5390912 5399104 10 519 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 517 primes in (5399104, 5407296].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5399104 :
    ThetaTickBand 7 5399104 5407296 5397061267346140536 5405075668755164007 := by
  exact
    tick_tile 517 2323 (by decide)
      (packed_gain_4096 5399104 5407296 10 517 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 529 primes in (5407296, 5415488].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5407296 :
    ThetaTickBand 7 5407296 5415488 5405075668755164007 5413276893100194709 := by
  exact
    tick_tile 529 2325 (by decide)
      (packed_gain_4096 5407296 5415488 10 529 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 530 primes in (5415488, 5423680].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5415488 :
    ThetaTickBand 7 5415488 5423680 5413276893100194709 5421494423002908619 := by
  exact
    tick_tile 530 2327 (by decide)
      (packed_gain_4096 5415488 5423680 10 530 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 535 primes in (5423680, 5431872].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5423680 :
    ThetaTickBand 7 5423680 5431872 5421494423002908619 5429790285396315769 := by
  exact
    tick_tile 535 2328 (by decide)
      (packed_gain_4096 5423680 5431872 10 535 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 530 primes in (5431872, 5440064].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5431872 :
    ThetaTickBand 7 5431872 5440064 5429790285396315769 5438009416200345809 := by
  exact
    tick_tile 530 2330 (by decide)
      (packed_gain_4096 5431872 5440064 10 530 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 521 primes in (5440064, 5448256].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5440064 :
    ThetaTickBand 7 5440064 5448256 5438009416200345809 5446089761900723889 := by
  exact
    tick_tile 521 2332 (by decide)
      (packed_gain_4096 5440064 5448256 10 521 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 529 primes in (5448256, 5456448].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5448256 :
    ThetaTickBand 7 5448256 5456448 5446089761900723889 5454294977874443343 := by
  exact
    tick_tile 529 2334 (by decide)
      (packed_gain_4096 5448256 5456448 10 529 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 545 primes in (5456448, 5464640].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5456448 :
    ThetaTickBand 7 5456448 5464640 5454294977874443343 5462749185404395158 := by
  exact
    tick_tile 545 2335 (by decide)
      (packed_gain_4096 5456448 5464640 10 545 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 515 primes in (5464640, 5472832].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5464640 :
    ThetaTickBand 7 5464640 5472832 5462749185404395158 5470738796123581988 := by
  exact
    tick_tile 515 2337 (by decide)
      (packed_gain_4096 5464640 5472832 10 515 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 525 primes in (5472832, 5481024].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5472832 :
    ThetaTickBand 7 5472832 5481024 5470738796123581988 5478884331104349788 := by
  exact
    tick_tile 525 2339 (by decide)
      (packed_gain_4096 5472832 5481024 10 525 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 519 primes in (5481024, 5489216].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5481024 :
    ThetaTickBand 7 5481024 5489216 5478884331104349788 5486937550255073852 := by
  exact
    tick_tile 519 2341 (by decide)
      (packed_gain_4096 5481024 5489216 10 519 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 526 primes in (5489216, 5497408].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5489216 :
    ThetaTickBand 7 5489216 5497408 5486937550255073852 5495100172247398776 := by
  exact
    tick_tile 526 2342 (by decide)
      (packed_gain_4096 5489216 5497408 10 526 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 531 primes in (5497408, 5505600].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5497408 :
    ThetaTickBand 7 5497408 5505600 5495100172247398776 5503341177176155413 := by
  exact
    tick_tile 531 2344 (by decide)
      (packed_gain_4096 5497408 5505600 10 531 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 516 primes in (5505600, 5513792].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5505600 :
    ThetaTickBand 7 5505600 5513792 5503341177176155413 5511350155754180961 := by
  exact
    tick_tile 516 2346 (by decide)
      (packed_gain_4096 5505600 5513792 10 516 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 520 primes in (5513792, 5521984].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5513792 :
    ThetaTickBand 7 5513792 5521984 5511350155754180961 5519421992590269961 := by
  exact
    tick_tile 520 2348 (by decide)
      (packed_gain_4096 5513792 5521984 10 520 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 514 primes in (5521984, 5530176].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5521984 :
    ThetaTickBand 7 5521984 5530176 5519421992590269961 5527401455941079041 := by
  exact
    tick_tile 514 2349 (by decide)
      (packed_gain_4096 5521984 5530176 10 514 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 557 primes in (5530176, 5538368].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5530176 :
    ThetaTickBand 7 5530176 5538368 5527401455941079041 5536049287644481257 := by
  exact
    tick_tile 557 2351 (by decide)
      (packed_gain_4096 5530176 5538368 10 557 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 495 primes in (5538368, 5546560].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5538368 :
    ThetaTickBand 7 5538368 5546560 5536049287644481257 5543735256771061617 := by
  exact
    tick_tile 495 2353 (by decide)
      (packed_gain_4096 5538368 5546560 10 495 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 528 primes in (5546560, 5554752].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5546560 :
    ThetaTickBand 7 5546560 5554752 5543735256771061617 5551934404210009665 := by
  exact
    tick_tile 528 2355 (by decide)
      (packed_gain_4096 5546560 5554752 10 528 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 522 primes in (5554752, 5562944].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5554752 :
    ThetaTickBand 7 5554752 5562944 5551934404210009665 5560041149865786237 := by
  exact
    tick_tile 522 2356 (by decide)
      (packed_gain_4096 5554752 5562944 10 522 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 550 primes in (5562944, 5571136].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5562944 :
    ThetaTickBand 7 5562944 5571136 5560041149865786237 5568583550566292437 := by
  exact
    tick_tile 550 2358 (by decide)
      (packed_gain_4096 5562944 5571136 10 550 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 493 primes in (5571136, 5579328].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5571136 :
    ThetaTickBand 7 5571136 5579328 5568583550566292437 5576241373287819139 := by
  exact
    tick_tile 493 2360 (by decide)
      (packed_gain_4096 5571136 5579328 10 493 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 548 primes in (5579328, 5587520].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5579328 :
    ThetaTickBand 7 5579328 5587520 5576241373287819139 5584754322078682455 := by
  exact
    tick_tile 548 2362 (by decide)
      (packed_gain_4096 5579328 5587520 10 548 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 519 primes in (5587520, 5595712].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5587520 :
    ThetaTickBand 7 5587520 5595712 5584754322078682455 5592817529427450822 := by
  exact
    tick_tile 519 2363 (by decide)
      (packed_gain_4096 5587520 5595712 10 519 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 528 primes in (5595712, 5603904].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5595712 :
    ThetaTickBand 7 5595712 5603904 5592817529427450822 5601021334536400470 := by
  exact
    tick_tile 528 2365 (by decide)
      (packed_gain_4096 5595712 5603904 10 528 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 529 primes in (5603904, 5612096].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5603904 :
    ThetaTickBand 7 5603904 5612096 5601021334536400470 5609241450803571668 := by
  exact
    tick_tile 529 2367 (by decide)
      (packed_gain_4096 5603904 5612096 10 529 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 517 primes in (5612096, 5620288].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5612096 :
    ThetaTickBand 7 5612096 5620288 5609241450803571668 5617275854358949703 := by
  exact
    tick_tile 517 2368 (by decide)
      (packed_gain_4096 5612096 5620288 10 517 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 528 primes in (5620288, 5628480].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell5620288 :
    ThetaTickBand 7 5620288 5628480 5617275854358949703 5625481972518461063 := by
  exact
    tick_tile 528 2370 (by decide)
      (packed_gain_4096 5620288 5628480 10 528 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [5366336, 5628480] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window5366336 :
    ThetaTickBand 7 5366336 5628480 5364143670349919709 5625481972518461063 := by
  have hllll := tick_join cell5366336 cell5374528
  have hlllr := tick_join cell5382720 cell5390912
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell5399104 cell5407296
  have hllrr := tick_join cell5415488 cell5423680
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell5431872 cell5440064
  have hlrlr := tick_join cell5448256 cell5456448
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell5464640 cell5472832
  have hlrrr := tick_join cell5481024 cell5489216
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell5497408 cell5505600
  have hrllr := tick_join cell5513792 cell5521984
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell5530176 cell5538368
  have hrlrr := tick_join cell5546560 cell5554752
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell5562944 cell5571136
  have hrrlr := tick_join cell5579328 cell5587520
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell5595712 cell5603904
  have hrrrr := tick_join cell5612096 cell5620288
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
