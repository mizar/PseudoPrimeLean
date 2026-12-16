/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis8192

/-! # Packed theta tiles from 35734080 to 36782656 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 1907 primes in (35734080, 35766848].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell35734080 :
    ThetaTickBand 9 35734080 35766848 35723936504128486912 35757102314713621542 := by
  exact
    tick_tile 1907 5977 (by decide)
      (packed_gain_8192 35734080 35766848 12 1907 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1908 primes in (35766848, 35799616].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell35766848 :
    ThetaTickBand 9 35766848 35799616 35757102314713621542 35790287265726796482 := by
  exact
    tick_tile 1908 5980 (by decide)
      (packed_gain_8192 35766848 35799616 12 1908 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1849 primes in (35799616, 35832384].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell35799616 :
    ThetaTickBand 9 35799616 35832384 35790287265726796482 35822447750526396638 := by
  exact
    tick_tile 1849 5983 (by decide)
      (packed_gain_8192 35799616 35832384 12 1849 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1892 primes in (35832384, 35865152].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell35832384 :
    ThetaTickBand 9 35832384 35865152 35822447750526396638 35855357884528049898 := by
  exact
    tick_tile 1892 5986 (by decide)
      (packed_gain_8192 35832384 35865152 12 1892 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1855 primes in (35865152, 35897920].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell35865152 :
    ThetaTickBand 9 35865152 35897920 35855357884528049898 35887626122647555993 := by
  exact
    tick_tile 1855 5988 (by decide)
      (packed_gain_8192 35865152 35897920 12 1855 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1870 primes in (35897920, 35930688].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell35897920 :
    ThetaTickBand 9 35897920 35930688 35887626122647555993 35920156997580374013 := by
  exact
    tick_tile 1870 5991 (by decide)
      (packed_gain_8192 35897920 35930688 12 1870 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1885 primes in (35930688, 35963456].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell35930688 :
    ThetaTickBand 9 35930688 35963456 35920156997580374013 35952950535129778138 := by
  exact
    tick_tile 1885 5994 (by decide)
      (packed_gain_8192 35930688 35963456 12 1885 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1887 primes in (35963456, 35996224].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell35963456 :
    ThetaTickBand 9 35963456 35996224 35952950535129778138 35985780586883605087 := by
  exact
    tick_tile 1887 5996 (by decide)
      (packed_gain_8192 35963456 35996224 12 1887 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1938 primes in (35996224, 36028992].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell35996224 :
    ThetaTickBand 9 35996224 36028992 35985780586883605087 36019499702182919863 := by
  exact
    tick_tile 1938 5999 (by decide)
      (packed_gain_8192 35996224 36028992 12 1938 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1844 primes in (36028992, 36061760].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell36028992 :
    ThetaTickBand 9 36028992 36061760 36019499702182919863 36051584996287845063 := by
  exact
    tick_tile 1844 6002 (by decide)
      (packed_gain_8192 36028992 36061760 12 1844 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1886 primes in (36061760, 36094528].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell36061760 :
    ThetaTickBand 9 36061760 36094528 36051584996287845063 36084402797734407169 := by
  exact
    tick_tile 1886 6005 (by decide)
      (packed_gain_8192 36061760 36094528 12 1886 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1901 primes in (36094528, 36127296].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell36094528 :
    ThetaTickBand 9 36094528 36127296 36084402797734407169 36117483336664588233 := by
  exact
    tick_tile 1901 6007 (by decide)
      (packed_gain_8192 36094528 36127296 12 1901 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1865 primes in (36127296, 36160064].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell36127296 :
    ThetaTickBand 9 36127296 36160064 36117483336664588233 36149939108221171933 := by
  exact
    tick_tile 1865 6010 (by decide)
      (packed_gain_8192 36127296 36160064 12 1865 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1852 primes in (36160064, 36192832].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell36160064 :
    ThetaTickBand 9 36160064 36192832 36149939108221171933 36182170325228043269 := by
  exact
    tick_tile 1852 6013 (by decide)
      (packed_gain_8192 36160064 36192832 12 1852 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1877 primes in (36192832, 36225600].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell36192832 :
    ThetaTickBand 9 36192832 36225600 36182170325228043269 36214838328643179029 := by
  exact
    tick_tile 1877 6016 (by decide)
      (packed_gain_8192 36192832 36225600 12 1877 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1914 primes in (36225600, 36258368].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell36225600 :
    ThetaTickBand 9 36225600 36258368 36214838328643179029 36248152025441943125 := by
  exact
    tick_tile 1914 6018 (by decide)
      (packed_gain_8192 36225600 36258368 12 1914 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1931 primes in (36258368, 36291136].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell36258368 :
    ThetaTickBand 9 36258368 36291136 36248152025441943125 36281763357344427426 := by
  exact
    tick_tile 1931 6021 (by decide)
      (packed_gain_8192 36258368 36291136 12 1931 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1858 primes in (36291136, 36323904].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell36291136 :
    ThetaTickBand 9 36291136 36323904 36281763357344427426 36314105716041000684 := by
  exact
    tick_tile 1858 6024 (by decide)
      (packed_gain_8192 36291136 36323904 12 1858 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1914 primes in (36323904, 36356672].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell36323904 :
    ThetaTickBand 9 36323904 36356672 36314105716041000684 36347424598164519126 := by
  exact
    tick_tile 1914 6026 (by decide)
      (packed_gain_8192 36323904 36356672 12 1914 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1881 primes in (36356672, 36389440].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell36356672 :
    ThetaTickBand 9 36356672 36389440 36347424598164519126 36380170712265966675 := by
  exact
    tick_tile 1881 6029 (by decide)
      (packed_gain_8192 36356672 36389440 12 1881 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1843 primes in (36389440, 36422208].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell36389440 :
    ThetaTickBand 9 36389440 36422208 36380170712265966675 36412256948362916536 := by
  exact
    tick_tile 1843 6032 (by decide)
      (packed_gain_8192 36389440 36422208 12 1843 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1893 primes in (36422208, 36454976].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell36422208 :
    ThetaTickBand 9 36422208 36454976 36412256948362916536 36445215376854240307 := by
  exact
    tick_tile 1893 6035 (by decide)
      (packed_gain_8192 36422208 36454976 12 1893 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1911 primes in (36454976, 36487744].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell36454976 :
    ThetaTickBand 9 36454976 36487744 36445215376854240307 36478488915353132908 := by
  exact
    tick_tile 1911 6037 (by decide)
      (packed_gain_8192 36454976 36487744 12 1911 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1877 primes in (36487744, 36520512].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell36487744 :
    ThetaTickBand 9 36487744 36520512 36478488915353132908 36511172145484562597 := by
  exact
    tick_tile 1877 6040 (by decide)
      (packed_gain_8192 36487744 36520512 12 1877 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1874 primes in (36520512, 36553280].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell36520512 :
    ThetaTickBand 9 36520512 36553280 36511172145484562597 36543804819405442601 := by
  exact
    tick_tile 1874 6043 (by decide)
      (packed_gain_8192 36520512 36553280 12 1874 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1896 primes in (36553280, 36586048].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell36553280 :
    ThetaTickBand 9 36553280 36586048 36543804819405442601 36576822287057052569 := by
  exact
    tick_tile 1896 6045 (by decide)
      (packed_gain_8192 36553280 36586048 12 1896 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1865 primes in (36586048, 36618816].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell36586048 :
    ThetaTickBand 9 36586048 36618816 36576822287057052569 36609301582159296649 := by
  exact
    tick_tile 1865 6048 (by decide)
      (packed_gain_8192 36586048 36618816 12 1865 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1868 primes in (36618816, 36651584].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell36618816 :
    ThetaTickBand 9 36618816 36651584 36609301582159296649 36641834793897202581 := by
  exact
    tick_tile 1868 6051 (by decide)
      (packed_gain_8192 36618816 36651584 12 1868 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1860 primes in (36651584, 36684352].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell36651584 :
    ThetaTickBand 9 36651584 36684352 36641834793897202581 36674230339497814521 := by
  exact
    tick_tile 1860 6054 (by decide)
      (packed_gain_8192 36651584 36684352 12 1860 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1849 primes in (36684352, 36717120].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell36684352 :
    ThetaTickBand 9 36684352 36717120 36674230339497814521 36706435949537708689 := by
  exact
    tick_tile 1849 6056 (by decide)
      (packed_gain_8192 36684352 36717120 12 1849 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1871 primes in (36717120, 36749888].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell36717120 :
    ThetaTickBand 9 36717120 36749888 36706435949537708689 36739026437690220599 := by
  exact
    tick_tile 1871 6059 (by decide)
      (packed_gain_8192 36717120 36749888 12 1871 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1936 primes in (36749888, 36782656].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell36749888 :
    ThetaTickBand 9 36749888 36782656 36739026437690220599 36772750871833463255 := by
  exact
    tick_tile 1936 6062 (by decide)
      (packed_gain_8192 36749888 36782656 12 1936 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [35734080, 36782656] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window35734080 :
    ThetaTickBand 9 35734080 36782656 35723936504128486912 36772750871833463255 := by
  have hllll := tick_join cell35734080 cell35766848
  have hlllr := tick_join cell35799616 cell35832384
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell35865152 cell35897920
  have hllrr := tick_join cell35930688 cell35963456
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell35996224 cell36028992
  have hlrlr := tick_join cell36061760 cell36094528
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell36127296 cell36160064
  have hlrrr := tick_join cell36192832 cell36225600
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell36258368 cell36291136
  have hrllr := tick_join cell36323904 cell36356672
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell36389440 cell36422208
  have hrlrr := tick_join cell36454976 cell36487744
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell36520512 cell36553280
  have hrrlr := tick_join cell36586048 cell36618816
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell36651584 cell36684352
  have hrrrr := tick_join cell36717120 cell36749888
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
