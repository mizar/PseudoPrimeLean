/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis4096

/-! # Packed theta tiles from 1655360 to 1786432 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 278 primes in (1655360, 1659456].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1655360 :
    ThetaTickBand 6 1655360 1659456 1653790577513278566 1657771406491568318 := by
  exact
    tick_tile 278 1286 (by decide)
      (packed_gain_4096 1655360 1659456 9 278 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 286 primes in (1659456, 1663552].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1659456 :
    ThetaTickBand 6 1659456 1663552 1657771406491568318 1661867498404332026 := by
  exact
    tick_tile 286 1288 (by decide)
      (packed_gain_4096 1659456 1663552 9 286 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 286 primes in (1663552, 1667648].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1663552 :
    ThetaTickBand 6 1663552 1667648 1661867498404332026 1665964295234478618 := by
  exact
    tick_tile 286 1289 (by decide)
      (packed_gain_4096 1663552 1667648 9 286 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 298 primes in (1667648, 1671744].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1667648 :
    ThetaTickBand 6 1667648 1671744 1665964295234478618 1670233718269754086 := by
  exact
    tick_tile 298 1291 (by decide)
      (packed_gain_4096 1667648 1671744 9 298 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 286 primes in (1671744, 1675840].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1671744 :
    ThetaTickBand 6 1671744 1675840 1670233718269754086 1674331920363689464 := by
  exact
    tick_tile 286 1292 (by decide)
      (packed_gain_4096 1671744 1675840 9 286 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 293 primes in (1675840, 1679936].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1675840 :
    ThetaTickBand 6 1675840 1679936 1674331920363689464 1678531145112945469 := by
  exact
    tick_tile 293 1294 (by decide)
      (packed_gain_4096 1675840 1679936 9 293 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 267 primes in (1679936, 1684032].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1679936 :
    ThetaTickBand 6 1679936 1684032 1678531145112945469 1682358394190332750 := by
  exact
    tick_tile 267 1296 (by decide)
      (packed_gain_4096 1679936 1684032 9 267 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 291 primes in (1684032, 1688128].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1684032 :
    ThetaTickBand 6 1684032 1688128 1682358394190332750 1686530374275848095 := by
  exact
    tick_tile 291 1297 (by decide)
      (packed_gain_4096 1684032 1688128 9 291 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 283 primes in (1688128, 1692224].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1688128 :
    ThetaTickBand 6 1688128 1692224 1686530374275848095 1690588348188908664 := by
  exact
    tick_tile 283 1299 (by decide)
      (packed_gain_4096 1688128 1692224 9 283 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 282 primes in (1692224, 1696320].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1692224 :
    ThetaTickBand 6 1692224 1696320 1690588348188908664 1694632666286507916 := by
  exact
    tick_tile 282 1300 (by decide)
      (packed_gain_4096 1692224 1696320 9 282 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 297 primes in (1696320, 1700416].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1696320 :
    ThetaTickBand 6 1696320 1700416 1694632666286507916 1698892825564516044 := by
  exact
    tick_tile 297 1302 (by decide)
      (packed_gain_4096 1696320 1700416 9 297 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 283 primes in (1700416, 1704512].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1700416 :
    ThetaTickBand 6 1700416 1704512 1698892825564516044 1702952851591603475 := by
  exact
    tick_tile 283 1304 (by decide)
      (packed_gain_4096 1700416 1704512 9 283 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 287 primes in (1704512, 1708608].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1704512 :
    ThetaTickBand 6 1704512 1708608 1702952851591603475 1707070954152471505 := by
  exact
    tick_tile 287 1305 (by decide)
      (packed_gain_4096 1704512 1708608 9 287 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 282 primes in (1708608, 1712704].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1708608 :
    ThetaTickBand 6 1708608 1712704 1707070954152471505 1711117989606983761 := by
  exact
    tick_tile 282 1307 (by decide)
      (packed_gain_4096 1708608 1712704 9 282 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 288 primes in (1712704, 1716800].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1712704 :
    ThetaTickBand 6 1712704 1716800 1711117989606983761 1715251821776188273 := by
  exact
    tick_tile 288 1308 (by decide)
      (packed_gain_4096 1712704 1716800 9 288 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 275 primes in (1716800, 1720896].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1716800 :
    ThetaTickBand 6 1716800 1720896 1715251821776188273 1719199714215946848 := by
  exact
    tick_tile 275 1310 (by decide)
      (packed_gain_4096 1716800 1720896 9 275 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 277 primes in (1720896, 1724992].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1720896 :
    ThetaTickBand 6 1720896 1724992 1719199714215946848 1723176978638784102 := by
  exact
    tick_tile 277 1311 (by decide)
      (packed_gain_4096 1720896 1724992 9 277 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 286 primes in (1724992, 1729088].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1724992 :
    ThetaTickBand 6 1724992 1729088 1723176978638784102 1727284148090173106 := by
  exact
    tick_tile 286 1313 (by decide)
      (packed_gain_4096 1724992 1729088 9 286 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 284 primes in (1729088, 1733184].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1729088 :
    ThetaTickBand 6 1729088 1733184 1727284148090173106 1731363269512416906 := by
  exact
    tick_tile 284 1314 (by decide)
      (packed_gain_4096 1729088 1733184 9 284 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 273 primes in (1733184, 1737280].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1733184 :
    ThetaTickBand 6 1733184 1737280 1731363269512416906 1735285042569321063 := by
  exact
    tick_tile 273 1316 (by decide)
      (packed_gain_4096 1733184 1737280 9 273 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 292 primes in (1737280, 1741376].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1737280 :
    ThetaTickBand 6 1737280 1741376 1735285042569321063 1739480449288383827 := by
  exact
    tick_tile 292 1318 (by decide)
      (packed_gain_4096 1737280 1741376 9 292 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 274 primes in (1741376, 1745472].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1741376 :
    ThetaTickBand 6 1741376 1745472 1739480449288383827 1743417880295339081 := by
  exact
    tick_tile 274 1319 (by decide)
      (packed_gain_4096 1741376 1745472 9 274 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 312 primes in (1745472, 1749568].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1745472 :
    ThetaTickBand 6 1745472 1749568 1743417880295339081 1747902111378014945 := by
  exact
    tick_tile 312 1321 (by decide)
      (packed_gain_4096 1745472 1749568 9 312 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 292 primes in (1749568, 1753664].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1749568 :
    ThetaTickBand 6 1749568 1753664 1747902111378014945 1752099576140490085 := by
  exact
    tick_tile 292 1322 (by decide)
      (packed_gain_4096 1749568 1753664 9 292 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 270 primes in (1753664, 1757760].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1753664 :
    ThetaTickBand 6 1753664 1757760 1752099576140490085 1755981424882558405 := by
  exact
    tick_tile 270 1324 (by decide)
      (packed_gain_4096 1753664 1757760 9 270 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 264 primes in (1757760, 1761856].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1757760 :
    ThetaTickBand 6 1757760 1761856 1755981424882558405 1759777626146026117 := by
  exact
    tick_tile 264 1325 (by decide)
      (packed_gain_4096 1757760 1761856 9 264 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 277 primes in (1761856, 1765952].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1761856 :
    ThetaTickBand 6 1761856 1765952 1759777626146026117 1763761406173395188 := by
  exact
    tick_tile 277 1327 (by decide)
      (packed_gain_4096 1761856 1765952 9 277 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 288 primes in (1765952, 1770048].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1765952 :
    ThetaTickBand 6 1765952 1770048 1763761406173395188 1767904055458715156 := by
  exact
    tick_tile 288 1328 (by decide)
      (packed_gain_4096 1765952 1770048 9 288 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 289 primes in (1770048, 1774144].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1770048 :
    ThetaTickBand 6 1770048 1774144 1767904055458715156 1772061758936102911 := by
  exact
    tick_tile 289 1330 (by decide)
      (packed_gain_4096 1770048 1774144 9 289 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 285 primes in (1774144, 1778240].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1774144 :
    ThetaTickBand 6 1774144 1778240 1772061758936102911 1776162575088500836 := by
  exact
    tick_tile 285 1331 (by decide)
      (packed_gain_4096 1774144 1778240 9 285 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 292 primes in (1778240, 1782336].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1778240 :
    ThetaTickBand 6 1778240 1782336 1776162575088500836 1780364786400066052 := by
  exact
    tick_tile 292 1333 (by decide)
      (packed_gain_4096 1778240 1782336 9 292 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 280 primes in (1782336, 1786432].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1782336 :
    ThetaTickBand 6 1782336 1786432 1780364786400066052 1784394948282392772 := by
  exact
    tick_tile 280 1335 (by decide)
      (packed_gain_4096 1782336 1786432 9 280 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [1655360, 1786432] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window1655360 :
    ThetaTickBand 6 1655360 1786432 1653790577513278566 1784394948282392772 := by
  have hllll := tick_join cell1655360 cell1659456
  have hlllr := tick_join cell1663552 cell1667648
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell1671744 cell1675840
  have hllrr := tick_join cell1679936 cell1684032
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell1688128 cell1692224
  have hlrlr := tick_join cell1696320 cell1700416
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell1704512 cell1708608
  have hlrrr := tick_join cell1712704 cell1716800
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell1720896 cell1724992
  have hrllr := tick_join cell1729088 cell1733184
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell1737280 cell1741376
  have hrlrr := tick_join cell1745472 cell1749568
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell1753664 cell1757760
  have hrrlr := tick_join cell1761856 cell1765952
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell1770048 cell1774144
  have hrrrr := tick_join cell1778240 cell1782336
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
