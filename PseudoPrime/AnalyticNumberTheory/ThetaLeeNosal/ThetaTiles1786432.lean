/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis4096

/-! # Packed theta tiles from 1786432 to 1917504 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 278 primes in (1786432, 1790528].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1786432 :
    ThetaTickBand 6 1786432 1790528 1784394948282392772 1788396961389479390 := by
  exact
    tick_tile 278 1336 (by decide)
      (packed_gain_4096 1786432 1790528 9 278 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 291 primes in (1790528, 1794624].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1790528 :
    ThetaTickBand 6 1790528 1794624 1788396961389479390 1792586785369433651 := by
  exact
    tick_tile 291 1338 (by decide)
      (packed_gain_4096 1790528 1794624 9 291 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 290 primes in (1794624, 1798720].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1794624 :
    ThetaTickBand 6 1794624 1798720 1792586785369433651 1796762873860017411 := by
  exact
    tick_tile 290 1339 (by decide)
      (packed_gain_4096 1794624 1798720 9 290 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 286 primes in (1798720, 1802816].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1798720 :
    ThetaTickBand 6 1798720 1802816 1796762873860017411 1800882012990366225 := by
  exact
    tick_tile 286 1341 (by decide)
      (packed_gain_4096 1798720 1802816 9 286 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 290 primes in (1802816, 1806912].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1802816 :
    ThetaTickBand 6 1802816 1806912 1800882012990366225 1805059422519361415 := by
  exact
    tick_tile 290 1342 (by decide)
      (packed_gain_4096 1802816 1806912 9 290 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 292 primes in (1806912, 1811008].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1806912 :
    ThetaTickBand 6 1806912 1811008 1805059422519361415 1809266304439378147 := by
  exact
    tick_tile 292 1344 (by decide)
      (packed_gain_4096 1806912 1811008 9 292 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 279 primes in (1811008, 1815104].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1811008 :
    ThetaTickBand 6 1811008 1815104 1809266304439378147 1813286525397753586 := by
  exact
    tick_tile 279 1345 (by decide)
      (packed_gain_4096 1811008 1815104 9 279 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 270 primes in (1815104, 1819200].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1815104 :
    ThetaTickBand 6 1815104 1819200 1813286525397753586 1817177671762758526 := by
  exact
    tick_tile 270 1347 (by decide)
      (packed_gain_4096 1815104 1819200 9 270 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 287 primes in (1819200, 1823296].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1819200 :
    ThetaTickBand 6 1819200 1823296 1817177671762758526 1821314463107952957 := by
  exact
    tick_tile 287 1348 (by decide)
      (packed_gain_4096 1819200 1823296 9 287 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 305 primes in (1823296, 1827392].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1823296 :
    ThetaTickBand 6 1823296 1827392 1821314463107952957 1825711390652333532 := by
  exact
    tick_tile 305 1350 (by decide)
      (packed_gain_4096 1823296 1827392 9 305 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 290 primes in (1827392, 1831488].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1827392 :
    ThetaTickBand 6 1827392 1831488 1825711390652333532 1829892726500091652 := by
  exact
    tick_tile 290 1351 (by decide)
      (packed_gain_4096 1827392 1831488 9 290 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 282 primes in (1831488, 1835584].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1831488 :
    ThetaTickBand 6 1831488 1835584 1829892726500091652 1833959346388329316 := by
  exact
    tick_tile 282 1353 (by decide)
      (packed_gain_4096 1831488 1835584 9 282 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 258 primes in (1835584, 1839680].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1835584 :
    ThetaTickBand 6 1835584 1839680 1833959346388329316 1837680447685523578 := by
  exact
    tick_tile 258 1354 (by decide)
      (packed_gain_4096 1835584 1839680 9 258 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 289 primes in (1839680, 1843776].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1839680 :
    ThetaTickBand 6 1839680 1843776 1837680447685523578 1841849302220140412 := by
  exact
    tick_tile 289 1356 (by decide)
      (packed_gain_4096 1839680 1843776 9 289 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 291 primes in (1843776, 1847872].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1843776 :
    ThetaTickBand 6 1843776 1847872 1841849302220140412 1846047654133984304 := by
  exact
    tick_tile 291 1357 (by decide)
      (packed_gain_4096 1843776 1847872 9 291 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 282 primes in (1847872, 1851968].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1847872 :
    ThetaTickBand 6 1847872 1851968 1846047654133984304 1850116785866412896 := by
  exact
    tick_tile 282 1359 (by decide)
      (packed_gain_4096 1847872 1851968 9 282 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 302 primes in (1851968, 1856064].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1851968 :
    ThetaTickBand 6 1851968 1856064 1850116785866412896 1854475177130932674 := by
  exact
    tick_tile 302 1360 (by decide)
      (packed_gain_4096 1851968 1856064 9 302 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 280 primes in (1856064, 1860160].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1856064 :
    ThetaTickBand 6 1856064 1860160 1854475177130932674 1858516688219977194 := by
  exact
    tick_tile 280 1362 (by decide)
      (packed_gain_4096 1856064 1860160 9 280 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 283 primes in (1860160, 1864256].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1860160 :
    ThetaTickBand 6 1860160 1864256 1858516688219977194 1862602124956487688 := by
  exact
    tick_tile 283 1363 (by decide)
      (packed_gain_4096 1860160 1864256 9 283 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 301 primes in (1864256, 1868352].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1864256 :
    ThetaTickBand 6 1864256 1868352 1862602124956487688 1866948074708762203 := by
  exact
    tick_tile 301 1365 (by decide)
      (packed_gain_4096 1864256 1868352 9 301 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 277 primes in (1868352, 1872448].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1868352 :
    ThetaTickBand 6 1868352 1872448 1866948074708762203 1870948111855521343 := by
  exact
    tick_tile 277 1366 (by decide)
      (packed_gain_4096 1868352 1872448 9 277 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 286 primes in (1872448, 1876544].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1872448 :
    ThetaTickBand 6 1872448 1876544 1870948111855521343 1875078740419983743 := by
  exact
    tick_tile 286 1368 (by decide)
      (packed_gain_4096 1872448 1876544 9 286 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 275 primes in (1876544, 1880640].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1876544 :
    ThetaTickBand 6 1876544 1880640 1875078740419983743 1879051099555455943 := by
  exact
    tick_tile 275 1369 (by decide)
      (packed_gain_4096 1876544 1880640 9 275 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 287 primes in (1880640, 1884736].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1880640 :
    ThetaTickBand 6 1880640 1884736 1879051099555455943 1883197423739946571 := by
  exact
    tick_tile 287 1371 (by decide)
      (packed_gain_4096 1880640 1884736 9 287 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 281 primes in (1884736, 1888832].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1884736 :
    ThetaTickBand 6 1884736 1888832 1883197423739946571 1887257676497085200 := by
  exact
    tick_tile 281 1372 (by decide)
      (packed_gain_4096 1884736 1888832 9 281 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 303 primes in (1888832, 1892928].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1888832 :
    ThetaTickBand 6 1888832 1892928 1887257676497085200 1891636471523184503 := by
  exact
    tick_tile 303 1374 (by decide)
      (packed_gain_4096 1888832 1892928 9 303 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 277 primes in (1892928, 1897024].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1892928 :
    ThetaTickBand 6 1892928 1897024 1891636471523184503 1895640128304260220 := by
  exact
    tick_tile 277 1375 (by decide)
      (packed_gain_4096 1892928 1897024 9 277 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 273 primes in (1897024, 1901120].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1897024 :
    ThetaTickBand 6 1897024 1901120 1895640128304260220 1899586560512688657 := by
  exact
    tick_tile 273 1377 (by decide)
      (packed_gain_4096 1897024 1901120 9 273 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 277 primes in (1901120, 1905216].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1901120 :
    ThetaTickBand 6 1901120 1905216 1899586560512688657 1903591413699809897 := by
  exact
    tick_tile 277 1378 (by decide)
      (packed_gain_4096 1901120 1905216 9 277 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 291 primes in (1905216, 1909312].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1905216 :
    ThetaTickBand 6 1905216 1909312 1903591413699809897 1907799304528634786 := by
  exact
    tick_tile 291 1380 (by decide)
      (packed_gain_4096 1905216 1909312 9 291 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 286 primes in (1909312, 1913408].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1909312 :
    ThetaTickBand 6 1909312 1913408 1907799304528634786 1911935509027652806 := by
  exact
    tick_tile 286 1381 (by decide)
      (packed_gain_4096 1909312 1913408 9 286 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 295 primes in (1913408, 1917504].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1913408 :
    ThetaTickBand 6 1913408 1917504 1911935509027652806 1916202505965768741 := by
  exact
    tick_tile 295 1383 (by decide)
      (packed_gain_4096 1913408 1917504 9 295 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [1786432, 1917504] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window1786432 :
    ThetaTickBand 6 1786432 1917504 1784394948282392772 1916202505965768741 := by
  have hllll := tick_join cell1786432 cell1790528
  have hlllr := tick_join cell1794624 cell1798720
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell1802816 cell1806912
  have hllrr := tick_join cell1811008 cell1815104
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell1819200 cell1823296
  have hlrlr := tick_join cell1827392 cell1831488
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell1835584 cell1839680
  have hlrrr := tick_join cell1843776 cell1847872
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell1851968 cell1856064
  have hrllr := tick_join cell1860160 cell1864256
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell1868352 cell1872448
  have hrlrr := tick_join cell1876544 cell1880640
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell1884736 cell1888832
  have hrrlr := tick_join cell1892928 cell1897024
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell1901120 cell1905216
  have hrrrr := tick_join cell1909312 cell1913408
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
