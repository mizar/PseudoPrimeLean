/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis8192

/-! # Packed theta tiles from 29442624 to 30491200 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 1883 primes in (29442624, 29475392].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell29442624 :
    ThetaTickBand 9 29442624 29475392 29434673467223556023 29467057214550732478 := by
  exact
    tick_tile 1883 5426 (by decide)
      (packed_gain_8192 29442624 29475392 12 1883 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1898 primes in (29475392, 29508160].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell29475392 :
    ThetaTickBand 9 29475392 29508160 29467057214550732478 29499701042356952134 := by
  exact
    tick_tile 1898 5429 (by decide)
      (packed_gain_8192 29475392 29508160 12 1898 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1948 primes in (29508160, 29540928].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell29508160 :
    ThetaTickBand 9 29508160 29540928 29499701042356952134 29533206987836004698 := by
  exact
    tick_tile 1948 5432 (by decide)
      (packed_gain_8192 29508160 29540928 12 1948 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1860 primes in (29540928, 29573696].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell29540928 :
    ThetaTickBand 9 29540928 29573696 29533206987836004698 29565201381976108838 := by
  exact
    tick_tile 1860 5435 (by decide)
      (packed_gain_8192 29540928 29573696 12 1860 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1936 primes in (29573696, 29606464].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell29573696 :
    ThetaTickBand 9 29573696 29606464 29565201381976108838 29598505220144120678 := by
  exact
    tick_tile 1936 5438 (by decide)
      (packed_gain_8192 29573696 29606464 12 1936 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1885 primes in (29606464, 29639232].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell29606464 :
    ThetaTickBand 9 29606464 29639232 29598505220144120678 29630933823446459818 := by
  exact
    tick_tile 1885 5441 (by decide)
      (packed_gain_8192 29606464 29639232 12 1885 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1935 primes in (29639232, 29672000].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell29639232 :
    ThetaTickBand 9 29639232 29672000 29630933823446459818 29664224742176427508 := by
  exact
    tick_tile 1935 5444 (by decide)
      (packed_gain_8192 29639232 29672000 12 1935 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1905 primes in (29672000, 29704768].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell29672000 :
    ThetaTickBand 9 29672000 29704768 29664224742176427508 29697001627349795548 := by
  exact
    tick_tile 1905 5447 (by decide)
      (packed_gain_8192 29672000 29704768 12 1905 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1960 primes in (29704768, 29737536].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell29704768 :
    ThetaTickBand 9 29704768 29737536 29697001627349795548 29730726989836283668 := by
  exact
    tick_tile 1960 5450 (by decide)
      (packed_gain_8192 29704768 29737536 12 1960 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1823 primes in (29737536, 29770304].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell29737536 :
    ThetaTickBand 9 29737536 29770304 29730726989836283668 29762097027892208598 := by
  exact
    tick_tile 1823 5453 (by decide)
      (packed_gain_8192 29737536 29770304 12 1823 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1901 primes in (29770304, 29803072].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell29770304 :
    ThetaTickBand 9 29770304 29803072 29762097027892208598 29794811376898863856 := by
  exact
    tick_tile 1901 5456 (by decide)
      (packed_gain_8192 29770304 29803072 12 1901 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1885 primes in (29803072, 29835840].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell29803072 :
    ThetaTickBand 9 29803072 29835840 29794811376898863856 29827252454798361006 := by
  exact
    tick_tile 1885 5459 (by decide)
      (packed_gain_8192 29803072 29835840 12 1885 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1960 primes in (29835840, 29868608].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell29835840 :
    ThetaTickBand 9 29835840 29868608 29827252454798361006 29860986445042874726 := by
  exact
    tick_tile 1960 5462 (by decide)
      (packed_gain_8192 29835840 29868608 12 1960 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1935 primes in (29868608, 29901376].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell29868608 :
    ThetaTickBand 9 29868608 29901376 29860986445042874726 29894292278201433206 := by
  exact
    tick_tile 1935 5465 (by decide)
      (packed_gain_8192 29868608 29901376 12 1935 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1891 primes in (29901376, 29934144].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell29901376 :
    ThetaTickBand 9 29901376 29934144 29894292278201433206 29926842846074757250 := by
  exact
    tick_tile 1891 5468 (by decide)
      (packed_gain_8192 29901376 29934144 12 1891 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1934 primes in (29934144, 29966912].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell29934144 :
    ThetaTickBand 9 29934144 29966912 29926842846074757250 29960135709043471640 := by
  exact
    tick_tile 1934 5471 (by decide)
      (packed_gain_8192 29934144 29966912 12 1934 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1923 primes in (29966912, 29999680].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell29966912 :
    ThetaTickBand 9 29966912 29999680 29960135709043471640 29993241316286581979 := by
  exact
    tick_tile 1923 5474 (by decide)
      (packed_gain_8192 29966912 29999680 12 1923 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1947 primes in (29999680, 30032448].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell29999680 :
    ThetaTickBand 9 29999680 30032448 29993241316286581979 30026762225839746155 := by
  exact
    tick_tile 1947 5477 (by decide)
      (packed_gain_8192 29999680 30032448 12 1947 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1892 primes in (30032448, 30065216].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell30032448 :
    ThetaTickBand 9 30032448 30065216 30026762225839746155 30059338282466415315 := by
  exact
    tick_tile 1892 5480 (by decide)
      (packed_gain_8192 30032448 30065216 12 1892 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1926 primes in (30065216, 30097984].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell30065216 :
    ThetaTickBand 9 30065216 30097984 30059338282466415315 30092501844139504749 := by
  exact
    tick_tile 1926 5483 (by decide)
      (packed_gain_8192 30065216 30097984 12 1926 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1898 primes in (30097984, 30130752].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell30097984 :
    ThetaTickBand 9 30097984 30130752 30092501844139504749 30125185344598665859 := by
  exact
    tick_tile 1898 5486 (by decide)
      (packed_gain_8192 30097984 30130752 12 1898 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1906 primes in (30130752, 30163520].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell30130752 :
    ThetaTickBand 9 30130752 30163520 30125185344598665859 30158008678637870487 := by
  exact
    tick_tile 1906 5489 (by decide)
      (packed_gain_8192 30130752 30163520 12 1906 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1902 primes in (30163520, 30196288].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell30163520 :
    ThetaTickBand 9 30163520 30196288 30158008678637870487 30190765195642368663 := by
  exact
    tick_tile 1902 5492 (by decide)
      (packed_gain_8192 30163520 30196288 12 1902 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1928 primes in (30196288, 30229056].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell30196288 :
    ThetaTickBand 9 30196288 30229056 30190765195642368663 30223971581510942623 := by
  exact
    tick_tile 1928 5495 (by decide)
      (packed_gain_8192 30196288 30229056 12 1928 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1897 primes in (30229056, 30261824].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell30229056 :
    ThetaTickBand 9 30229056 30261824 30223971581510942623 30256646104471051499 := by
  exact
    tick_tile 1897 5498 (by decide)
      (packed_gain_8192 30229056 30261824 12 1897 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1911 primes in (30261824, 30294592].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell30261824 :
    ThetaTickBand 9 30261824 30294592 30256646104471051499 30289563837902958368 := by
  exact
    tick_tile 1911 5501 (by decide)
      (packed_gain_8192 30261824 30294592 12 1911 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1922 primes in (30294592, 30327360].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell30294592 :
    ThetaTickBand 9 30294592 30327360 30289563837902958368 30322673130386346922 := by
  exact
    tick_tile 1922 5504 (by decide)
      (packed_gain_8192 30294592 30327360 12 1922 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1917 primes in (30327360, 30360128].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell30327360 :
    ThetaTickBand 9 30327360 30360128 30322673130386346922 30355698362445964036 := by
  exact
    tick_tile 1917 5507 (by decide)
      (packed_gain_8192 30327360 30360128 12 1917 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1890 primes in (30360128, 30392896].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell30360128 :
    ThetaTickBand 9 30360128 30392896 30355698362445964036 30388260490907870296 := by
  exact
    tick_tile 1890 5510 (by decide)
      (packed_gain_8192 30360128 30392896 12 1890 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1892 primes in (30392896, 30425664].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell30392896 :
    ThetaTickBand 9 30392896 30425664 30388260490907870296 30420859117048914732 := by
  exact
    tick_tile 1892 5512 (by decide)
      (packed_gain_8192 30392896 30425664 12 1892 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1853 primes in (30425664, 30458432].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell30425664 :
    ThetaTickBand 9 30425664 30458432 30420859117048914732 30452787783928227360 := by
  exact
    tick_tile 1853 5515 (by decide)
      (packed_gain_8192 30425664 30458432 12 1853 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1903 primes in (30458432, 30491200].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell30458432 :
    ThetaTickBand 9 30458432 30491200 30452787783928227360 30485580039056533297 := by
  exact
    tick_tile 1903 5518 (by decide)
      (packed_gain_8192 30458432 30491200 12 1903 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [29442624, 30491200] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window29442624 :
    ThetaTickBand 9 29442624 30491200 29434673467223556023 30485580039056533297 := by
  have hllll := tick_join cell29442624 cell29475392
  have hlllr := tick_join cell29508160 cell29540928
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell29573696 cell29606464
  have hllrr := tick_join cell29639232 cell29672000
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell29704768 cell29737536
  have hlrlr := tick_join cell29770304 cell29803072
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell29835840 cell29868608
  have hlrrr := tick_join cell29901376 cell29934144
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell29966912 cell29999680
  have hrllr := tick_join cell30032448 cell30065216
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell30097984 cell30130752
  have hrlrr := tick_join cell30163520 cell30196288
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell30229056 cell30261824
  have hrrlr := tick_join cell30294592 cell30327360
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell30360128 cell30392896
  have hrrrr := tick_join cell30425664 cell30458432
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
