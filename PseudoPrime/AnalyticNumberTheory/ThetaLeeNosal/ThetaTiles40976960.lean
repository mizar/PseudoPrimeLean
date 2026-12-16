/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis8192

/-! # Packed theta tiles from 40976960 to 42025536 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 1884 primes in (40976960, 41009728].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell40976960 :
    ThetaTickBand 9 40976960 41009728 40970076365466374732 41003100098112373124 := by
  exact
    tick_tile 1884 6401 (by decide)
      (packed_gain_8192 40976960 41009728 12 1884 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1874 primes in (41009728, 41042496].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell41009728 :
    ThetaTickBand 9 41009728 41042496 41003100098112373124 41035950043525035780 := by
  exact
    tick_tile 1874 6403 (by decide)
      (packed_gain_8192 41009728 41042496 12 1874 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1861 primes in (41042496, 41075264].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell41042496 :
    ThetaTickBand 9 41042496 41075264 41035950043525035780 41068573594165005958 := by
  exact
    tick_tile 1861 6406 (by decide)
      (packed_gain_8192 41042496 41075264 12 1861 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1886 primes in (41075264, 41108032].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell41075264 :
    ThetaTickBand 9 41075264 41108032 41068573594165005958 41101636902911076586 := by
  exact
    tick_tile 1886 6408 (by decide)
      (packed_gain_8192 41075264 41108032 12 1886 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1881 primes in (41108032, 41140800].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell41108032 :
    ThetaTickBand 9 41108032 41140800 41101636902911076586 41134614057018145912 := by
  exact
    tick_tile 1881 6411 (by decide)
      (packed_gain_8192 41108032 41140800 12 1881 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1866 primes in (41140800, 41173568].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell41140800 :
    ThetaTickBand 9 41140800 41173568 41134614057018145912 41167329722199385618 := by
  exact
    tick_tile 1866 6414 (by decide)
      (packed_gain_8192 41140800 41173568 12 1866 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1879 primes in (41173568, 41206336].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell41173568 :
    ThetaTickBand 9 41173568 41206336 41167329722199385618 41200274805957652075 := by
  exact
    tick_tile 1879 6416 (by decide)
      (packed_gain_8192 41173568 41206336 12 1879 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1857 primes in (41206336, 41239104].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell41206336 :
    ThetaTickBand 9 41206336 41239104 41200274805957652075 41232835634192206522 := by
  exact
    tick_tile 1857 6419 (by decide)
      (packed_gain_8192 41206336 41239104 12 1857 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1855 primes in (41239104, 41271872].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell41239104 :
    ThetaTickBand 9 41239104 41271872 41232835634192206522 41265362868669065007 := by
  exact
    tick_tile 1855 6421 (by decide)
      (packed_gain_8192 41239104 41271872 12 1855 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1848 primes in (41271872, 41304640].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell41271872 :
    ThetaTickBand 9 41271872 41304640 41265362868669065007 41297768826561600927 := by
  exact
    tick_tile 1848 6424 (by decide)
      (packed_gain_8192 41271872 41304640 12 1848 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1884 primes in (41304640, 41337408].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell41304640 :
    ThetaTickBand 9 41304640 41337408 41297768826561600927 41330807564426736207 := by
  exact
    tick_tile 1884 6426 (by decide)
      (packed_gain_8192 41304640 41337408 12 1884 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1858 primes in (41337408, 41370176].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell41337408 :
    ThetaTickBand 9 41337408 41370176 41330807564426736207 41363391826933081491 := by
  exact
    tick_tile 1858 6429 (by decide)
      (packed_gain_8192 41337408 41370176 12 1858 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1856 primes in (41370176, 41402944].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell41370176 :
    ThetaTickBand 9 41370176 41402944 41363391826933081491 41395942485358882323 := by
  exact
    tick_tile 1856 6431 (by decide)
      (packed_gain_8192 41370176 41402944 12 1856 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1849 primes in (41402944, 41435712].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell41402944 :
    ThetaTickBand 9 41402944 41435712 41395942485358882323 41428371841035081880 := by
  exact
    tick_tile 1849 6434 (by decide)
      (packed_gain_8192 41402944 41435712 12 1849 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1895 primes in (41435712, 41468480].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell41435712 :
    ThetaTickBand 9 41435712 41468480 41428371841035081880 41461609483300312620 := by
  exact
    tick_tile 1895 6437 (by decide)
      (packed_gain_8192 41435712 41468480 12 1895 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1862 primes in (41468480, 41501248].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell41468480 :
    ThetaTickBand 9 41468480 41501248 41461609483300312620 41494269788662120394 := by
  exact
    tick_tile 1862 6439 (by decide)
      (packed_gain_8192 41468480 41501248 12 1862 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1841 primes in (41501248, 41534016].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell41501248 :
    ThetaTickBand 9 41501248 41534016 41494269788662120394 41526563198578466084 := by
  exact
    tick_tile 1841 6442 (by decide)
      (packed_gain_8192 41501248 41534016 12 1841 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1897 primes in (41534016, 41566784].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell41534016 :
    ThetaTickBand 9 41534016 41566784 41526563198578466084 41559840414410823637 := by
  exact
    tick_tile 1897 6444 (by decide)
      (packed_gain_8192 41534016 41566784 12 1897 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1813 primes in (41566784, 41599552].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell41566784 :
    ThetaTickBand 9 41566784 41599552 41559840414410823637 41591645529813884665 := by
  exact
    tick_tile 1813 6447 (by decide)
      (packed_gain_8192 41566784 41599552 12 1813 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1820 primes in (41599552, 41632320].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell41599552 :
    ThetaTickBand 9 41599552 41632320 41591645529813884665 41623574878663846865 := by
  exact
    tick_tile 1820 6449 (by decide)
      (packed_gain_8192 41599552 41632320 12 1820 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1873 primes in (41632320, 41665088].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell41632320 :
    ThetaTickBand 9 41632320 41665088 41623574878663846865 41656435512545785995 := by
  exact
    tick_tile 1873 6452 (by decide)
      (packed_gain_8192 41632320 41665088 12 1873 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1891 primes in (41665088, 41697856].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell41665088 :
    ThetaTickBand 9 41665088 41697856 41656435512545785995 41689613432643400973 := by
  exact
    tick_tile 1891 6454 (by decide)
      (packed_gain_8192 41665088 41697856 12 1891 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1868 primes in (41697856, 41730624].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell41697856 :
    ThetaTickBand 9 41697856 41730624 41689613432643400973 41722389281776166377 := by
  exact
    tick_tile 1868 6457 (by decide)
      (packed_gain_8192 41697856 41730624 12 1868 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1860 primes in (41730624, 41763392].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell41730624 :
    ThetaTickBand 9 41730624 41763392 41722389281776166377 41755026223754855077 := by
  exact
    tick_tile 1860 6459 (by decide)
      (packed_gain_8192 41730624 41763392 12 1860 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1897 primes in (41763392, 41796160].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell41763392 :
    ThetaTickBand 9 41763392 41796160 41755026223754855077 41788313883567826522 := by
  exact
    tick_tile 1897 6462 (by decide)
      (packed_gain_8192 41763392 41796160 12 1897 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1877 primes in (41796160, 41828928].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell41796160 :
    ThetaTickBand 9 41796160 41828928 41788313883567826522 41821252064275889939 := by
  exact
    tick_tile 1877 6464 (by decide)
      (packed_gain_8192 41796160 41828928 12 1877 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1896 primes in (41828928, 41861696].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell41828928 :
    ThetaTickBand 9 41828928 41861696 41821252064275889939 41854525148026746323 := by
  exact
    tick_tile 1896 6467 (by decide)
      (packed_gain_8192 41828928 41861696 12 1896 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1851 primes in (41861696, 41894464].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell41861696 :
    ThetaTickBand 9 41861696 41894464 41854525148026746323 41887009971198790757 := by
  exact
    tick_tile 1851 6470 (by decide)
      (packed_gain_8192 41861696 41894464 12 1851 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1829 primes in (41894464, 41927232].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell41894464 :
    ThetaTickBand 9 41894464 41927232 41887009971198790757 41919110127361578005 := by
  exact
    tick_tile 1829 6472 (by decide)
      (packed_gain_8192 41894464 41927232 12 1829 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1854 primes in (41927232, 41960000].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell41927232 :
    ThetaTickBand 9 41927232 41960000 41919110127361578005 41951650498665655949 := by
  exact
    tick_tile 1854 6475 (by decide)
      (packed_gain_8192 41927232 41960000 12 1854 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1817 primes in (41960000, 41992768].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell41960000 :
    ThetaTickBand 9 41960000 41992768 41951650498665655949 41983542895745063331 := by
  exact
    tick_tile 1817 6477 (by decide)
      (packed_gain_8192 41960000 41992768 12 1817 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1878 primes in (41992768, 42025536].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell41992768 :
    ThetaTickBand 9 41992768 42025536 41983542895745063331 42016507444713410679 := by
  exact
    tick_tile 1878 6480 (by decide)
      (packed_gain_8192 41992768 42025536 12 1878 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [40976960, 42025536] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window40976960 :
    ThetaTickBand 9 40976960 42025536 40970076365466374732 42016507444713410679 := by
  have hllll := tick_join cell40976960 cell41009728
  have hlllr := tick_join cell41042496 cell41075264
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell41108032 cell41140800
  have hllrr := tick_join cell41173568 cell41206336
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell41239104 cell41271872
  have hlrlr := tick_join cell41304640 cell41337408
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell41370176 cell41402944
  have hlrrr := tick_join cell41435712 cell41468480
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell41501248 cell41534016
  have hrllr := tick_join cell41566784 cell41599552
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell41632320 cell41665088
  have hrlrr := tick_join cell41697856 cell41730624
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell41763392 cell41796160
  have hrrlr := tick_join cell41828928 cell41861696
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell41894464 cell41927232
  have hrrrr := tick_join cell41960000 cell41992768
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
