/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis4096

/-! # Packed theta tiles from 1917504 to 2048576 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 274 primes in (1917504, 1921600].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1917504 :
    ThetaTickBand 6 1917504 1921600 1916202505965768741 1920166336463416493 := by
  exact
    tick_tile 274 1384 (by decide)
      (packed_gain_4096 1917504 1921600 9 274 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 277 primes in (1921600, 1925696].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1921600 :
    ThetaTickBand 6 1921600 1925696 1920166336463416493 1924174157577180088 := by
  exact
    tick_tile 277 1386 (by decide)
      (packed_gain_4096 1921600 1925696 9 277 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 303 primes in (1925696, 1929792].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1925696 :
    ThetaTickBand 6 1925696 1929792 1924174157577180088 1928558809145067247 := by
  exact
    tick_tile 303 1387 (by decide)
      (packed_gain_4096 1925696 1929792 9 303 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 277 primes in (1929792, 1933888].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1929792 :
    ThetaTickBand 6 1929792 1933888 1928558809145067247 1932567808423282355 := by
  exact
    tick_tile 277 1389 (by decide)
      (packed_gain_4096 1929792 1933888 9 277 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 275 primes in (1933888, 1937984].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1933888 :
    ThetaTickBand 6 1933888 1937984 1932567808423282355 1936548445259893955 := by
  exact
    tick_tile 275 1390 (by decide)
      (packed_gain_4096 1933888 1937984 9 275 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 293 primes in (1937984, 1942080].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1937984 :
    ThetaTickBand 6 1937984 1942080 1936548445259893955 1940790252791443412 := by
  exact
    tick_tile 293 1392 (by decide)
      (packed_gain_4096 1937984 1942080 9 293 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 294 primes in (1942080, 1946176].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1942080 :
    ThetaTickBand 6 1942080 1946176 1940790252791443412 1945047158198085986 := by
  exact
    tick_tile 294 1393 (by decide)
      (packed_gain_4096 1942080 1946176 9 294 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 278 primes in (1946176, 1950272].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1946176 :
    ThetaTickBand 6 1946176 1950272 1945047158198085986 1949072980971237506 := by
  exact
    tick_tile 278 1395 (by decide)
      (packed_gain_4096 1946176 1950272 9 278 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 284 primes in (1950272, 1954368].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1950272 :
    ThetaTickBand 6 1950272 1954368 1949072980971237506 1953186289059609094 := by
  exact
    tick_tile 284 1396 (by decide)
      (packed_gain_4096 1950272 1954368 9 284 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 270 primes in (1954368, 1958464].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1954368 :
    ThetaTickBand 6 1954368 1958464 1953186289059609094 1957097394849155764 := by
  exact
    tick_tile 270 1397 (by decide)
      (packed_gain_4096 1954368 1958464 9 270 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 292 primes in (1958464, 1962560].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1958464 :
    ThetaTickBand 6 1958464 1962560 1957097394849155764 1961327794583641708 := by
  exact
    tick_tile 292 1399 (by decide)
      (packed_gain_4096 1958464 1962560 9 292 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 269 primes in (1962560, 1966656].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1962560 :
    ThetaTickBand 6 1962560 1966656 1961327794583641708 1965225539797732818 := by
  exact
    tick_tile 269 1400 (by decide)
      (packed_gain_4096 1962560 1966656 9 269 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 274 primes in (1966656, 1970752].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1966656 :
    ThetaTickBand 6 1966656 1970752 1965225539797732818 1969196305381556282 := by
  exact
    tick_tile 274 1402 (by decide)
      (packed_gain_4096 1966656 1970752 9 274 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 258 primes in (1970752, 1974848].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1970752 :
    ThetaTickBand 6 1970752 1974848 1969196305381556282 1972935738224870264 := by
  exact
    tick_tile 258 1403 (by decide)
      (packed_gain_4096 1970752 1974848 9 258 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 283 primes in (1974848, 1978944].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1974848 :
    ThetaTickBand 6 1974848 1978944 1972935738224870264 1977038106780072116 := by
  exact
    tick_tile 283 1405 (by decide)
      (packed_gain_4096 1974848 1978944 9 283 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 301 primes in (1978944, 1983040].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1978944 :
    ThetaTickBand 6 1978944 1983040 1977038106780072116 1981402027004145547 := by
  exact
    tick_tile 301 1406 (by decide)
      (packed_gain_4096 1978944 1983040 9 301 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 275 primes in (1983040, 1987136].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1983040 :
    ThetaTickBand 6 1983040 1987136 1981402027004145547 1985389565879834322 := by
  exact
    tick_tile 275 1408 (by decide)
      (packed_gain_4096 1983040 1987136 9 275 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 279 primes in (1987136, 1991232].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1987136 :
    ThetaTickBand 6 1987136 1991232 1985389565879834322 1989435680951480889 := by
  exact
    tick_tile 279 1409 (by decide)
      (packed_gain_4096 1987136 1991232 9 279 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 286 primes in (1991232, 1995328].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1991232 :
    ThetaTickBand 6 1991232 1995328 1989435680951480889 1993583900286548411 := by
  exact
    tick_tile 286 1411 (by decide)
      (packed_gain_4096 1991232 1995328 9 286 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 301 primes in (1995328, 1999424].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1995328 :
    ThetaTickBand 6 1995328 1999424 1993583900286548411 1997950301980619814 := by
  exact
    tick_tile 301 1412 (by decide)
      (packed_gain_4096 1995328 1999424 9 301 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 277 primes in (1999424, 2003520].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1999424 :
    ThetaTickBand 6 1999424 2003520 1997950301980619814 2001969120386693246 := by
  exact
    tick_tile 277 1414 (by decide)
      (packed_gain_4096 1999424 2003520 9 277 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 289 primes in (2003520, 2007616].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2003520 :
    ThetaTickBand 6 2003520 2007616 2001969120386693246 2006162630664814276 := by
  exact
    tick_tile 289 1415 (by decide)
      (packed_gain_4096 2003520 2007616 9 289 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 289 primes in (2007616, 2011712].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2007616 :
    ThetaTickBand 6 2007616 2011712 2006162630664814276 2010356731165067252 := by
  exact
    tick_tile 289 1416 (by decide)
      (packed_gain_4096 2007616 2011712 9 289 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 293 primes in (2011712, 2015808].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2011712 :
    ThetaTickBand 6 2011712 2015808 2010356731165067252 2014609478660182146 := by
  exact
    tick_tile 293 1418 (by decide)
      (packed_gain_4096 2011712 2015808 9 293 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 277 primes in (2015808, 2019904].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2015808 :
    ThetaTickBand 6 2015808 2019904 2014609478660182146 2018630557598486053 := by
  exact
    tick_tile 277 1419 (by decide)
      (packed_gain_4096 2015808 2019904 9 277 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 289 primes in (2019904, 2024000].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2019904 :
    ThetaTickBand 6 2019904 2024000 2018630557598486053 2022826421483825818 := by
  exact
    tick_tile 289 1421 (by decide)
      (packed_gain_4096 2019904 2024000 9 289 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 272 primes in (2024000, 2028096].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2024000 :
    ThetaTickBand 6 2024000 2028096 2022826421483825818 2026776020781017226 := by
  exact
    tick_tile 272 1422 (by decide)
      (packed_gain_4096 2024000 2028096 9 272 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 279 primes in (2028096, 2032192].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2028096 :
    ThetaTickBand 6 2028096 2032192 2026776020781017226 2030827828119189213 := by
  exact
    tick_tile 279 1424 (by decide)
      (packed_gain_4096 2028096 2032192 9 279 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 300 primes in (2032192, 2036288].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2032192 :
    ThetaTickBand 6 2032192 2036288 2030827828119189213 2035185215790602613 := by
  exact
    tick_tile 300 1425 (by decide)
      (packed_gain_4096 2032192 2036288 9 300 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 279 primes in (2036288, 2040384].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2036288 :
    ThetaTickBand 6 2036288 2040384 2035185215790602613 2039238148098501840 := by
  exact
    tick_tile 279 1426 (by decide)
      (packed_gain_4096 2036288 2040384 9 279 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 278 primes in (2040384, 2044480].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2040384 :
    ThetaTickBand 6 2040384 2044480 2039238148098501840 2043277112397256656 := by
  exact
    tick_tile 278 1428 (by decide)
      (packed_gain_4096 2040384 2044480 9 278 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 272 primes in (2044480, 2048576].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2044480 :
    ThetaTickBand 6 2044480 2048576 2043277112397256656 2047229450272242544 := by
  exact
    tick_tile 272 1429 (by decide)
      (packed_gain_4096 2044480 2048576 9 272 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [1917504, 2048576] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window1917504 :
    ThetaTickBand 6 1917504 2048576 1916202505965768741 2047229450272242544 := by
  have hllll := tick_join cell1917504 cell1921600
  have hlllr := tick_join cell1925696 cell1929792
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell1933888 cell1937984
  have hllrr := tick_join cell1942080 cell1946176
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell1950272 cell1954368
  have hlrlr := tick_join cell1958464 cell1962560
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell1966656 cell1970752
  have hlrrr := tick_join cell1974848 cell1978944
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell1983040 cell1987136
  have hrllr := tick_join cell1991232 cell1995328
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell1999424 cell2003520
  have hrlrr := tick_join cell2007616 cell2011712
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell2015808 cell2019904
  have hrrlr := tick_join cell2024000 cell2028096
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell2032192 cell2036288
  have hrrrr := tick_join cell2040384 cell2044480
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
