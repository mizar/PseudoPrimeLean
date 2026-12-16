/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis4096

/-! # Packed theta tiles from 1524288 to 1655360 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 279 primes in (1524288, 1528384].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1524288 :
    ThetaTickBand 6 1524288 1528384 1523321211051861615 1527293344515165135 := by
  exact
    tick_tile 279 1234 (by decide)
      (packed_gain_4096 1524288 1528384 9 279 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 273 primes in (1528384, 1532480].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1528384 :
    ThetaTickBand 6 1528384 1532480 1527293344515165135 1531180788246283992 := by
  exact
    tick_tile 273 1236 (by decide)
      (packed_gain_4096 1528384 1532480 9 273 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 286 primes in (1532480, 1536576].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1532480 :
    ThetaTickBand 6 1532480 1536576 1531180788246283992 1535254113607109570 := by
  exact
    tick_tile 286 1237 (by decide)
      (packed_gain_4096 1532480 1536576 9 286 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 288 primes in (1536576, 1540672].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1536576 :
    ThetaTickBand 6 1536576 1540672 1535254113607109570 1539356692247051618 := by
  exact
    tick_tile 288 1239 (by decide)
      (packed_gain_4096 1536576 1540672 9 288 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 274 primes in (1540672, 1544768].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1540672 :
    ThetaTickBand 6 1540672 1544768 1539356692247051618 1543260570059581558 := by
  exact
    tick_tile 274 1241 (by decide)
      (packed_gain_4096 1540672 1544768 9 274 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 297 primes in (1544768, 1548864].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1544768 :
    ThetaTickBand 6 1544768 1548864 1543260570059581558 1547492934192500392 := by
  exact
    tick_tile 297 1242 (by decide)
      (packed_gain_4096 1544768 1548864 9 297 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 285 primes in (1548864, 1552960].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1548864 :
    ThetaTickBand 6 1548864 1552960 1547492934192500392 1551555048385374322 := by
  exact
    tick_tile 285 1244 (by decide)
      (packed_gain_4096 1548864 1552960 9 285 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 297 primes in (1552960, 1557056].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1552960 :
    ThetaTickBand 6 1552960 1557056 1551555048385374322 1555788983311559011 := by
  exact
    tick_tile 297 1246 (by decide)
      (packed_gain_4096 1552960 1557056 9 297 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 291 primes in (1557056, 1561152].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1557056 :
    ThetaTickBand 6 1557056 1561152 1555788983311559011 1559938150641353851 := by
  exact
    tick_tile 291 1247 (by decide)
      (packed_gain_4096 1557056 1561152 9 291 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 280 primes in (1561152, 1565248].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1561152 :
    ThetaTickBand 6 1561152 1565248 1559938150641353851 1563931212084355531 := by
  exact
    tick_tile 280 1249 (by decide)
      (packed_gain_4096 1561152 1565248 9 280 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 282 primes in (1565248, 1569344].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1565248 :
    ThetaTickBand 6 1565248 1569344 1563931212084355531 1567953534143560765 := by
  exact
    tick_tile 282 1251 (by decide)
      (packed_gain_4096 1565248 1569344 9 282 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 288 primes in (1569344, 1573440].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1569344 :
    ThetaTickBand 6 1569344 1573440 1567953534143560765 1572062189952865693 := by
  exact
    tick_tile 288 1252 (by decide)
      (packed_gain_4096 1569344 1573440 9 288 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 289 primes in (1573440, 1577536].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1573440 :
    ThetaTickBand 6 1573440 1577536 1572062189952865693 1576185865888321823 := by
  exact
    tick_tile 289 1254 (by decide)
      (packed_gain_4096 1573440 1577536 9 289 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 281 primes in (1577536, 1581632].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1577536 :
    ThetaTickBand 6 1577536 1581632 1576185865888321823 1580196122174896743 := by
  exact
    tick_tile 281 1256 (by decide)
      (packed_gain_4096 1577536 1581632 9 281 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 284 primes in (1581632, 1585728].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1581632 :
    ThetaTickBand 6 1581632 1585728 1580196122174896743 1584249929009019967 := by
  exact
    tick_tile 284 1257 (by decide)
      (packed_gain_4096 1581632 1585728 9 284 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 279 primes in (1585728, 1589824].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1585728 :
    ThetaTickBand 6 1585728 1589824 1584249929009019967 1588233087570714718 := by
  exact
    tick_tile 279 1259 (by decide)
      (packed_gain_4096 1585728 1589824 9 279 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 270 primes in (1589824, 1593920].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1589824 :
    ThetaTickBand 6 1589824 1593920 1588233087570714718 1592088453605364808 := by
  exact
    tick_tile 270 1260 (by decide)
      (packed_gain_4096 1589824 1593920 9 270 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 293 primes in (1593920, 1598016].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1593920 :
    ThetaTickBand 6 1593920 1598016 1592088453605364808 1596272993509389541 := by
  exact
    tick_tile 293 1262 (by decide)
      (packed_gain_4096 1593920 1598016 9 293 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 285 primes in (1598016, 1602112].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1598016 :
    ThetaTickBand 6 1598016 1602112 1596272993509389541 1600344011049570676 := by
  exact
    tick_tile 285 1264 (by decide)
      (packed_gain_4096 1598016 1602112 9 285 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 298 primes in (1602112, 1606208].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1602112 :
    ThetaTickBand 6 1602112 1606208 1600344011049570676 1604601486748022360 := by
  exact
    tick_tile 298 1265 (by decide)
      (packed_gain_4096 1602112 1606208 9 298 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 283 primes in (1606208, 1610304].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1606208 :
    ThetaTickBand 6 1606208 1610304 1604601486748022360 1608645383178289164 := by
  exact
    tick_tile 283 1267 (by decide)
      (packed_gain_4096 1606208 1610304 9 283 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 279 primes in (1610304, 1614400].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1610304 :
    ThetaTickBand 6 1610304 1614400 1608645383178289164 1612632832633381806 := by
  exact
    tick_tile 279 1268 (by decide)
      (packed_gain_4096 1610304 1614400 9 279 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 291 primes in (1614400, 1618496].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1614400 :
    ThetaTickBand 6 1614400 1618496 1612632832633381806 1616792524530861888 := by
  exact
    tick_tile 291 1270 (by decide)
      (packed_gain_4096 1614400 1618496 9 291 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 282 primes in (1618496, 1622592].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1618496 :
    ThetaTickBand 6 1618496 1622592 1616792524530861888 1620824280705223452 := by
  exact
    tick_tile 282 1272 (by decide)
      (packed_gain_4096 1618496 1622592 9 282 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 293 primes in (1622592, 1626688].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1622592 :
    ThetaTickBand 6 1622592 1626688 1620824280705223452 1625014044471590680 := by
  exact
    tick_tile 293 1273 (by decide)
      (packed_gain_4096 1622592 1626688 9 293 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 294 primes in (1626688, 1630784].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1626688 :
    ThetaTickBand 6 1626688 1630784 1625014044471590680 1629218848894249870 := by
  exact
    tick_tile 294 1275 (by decide)
      (packed_gain_4096 1626688 1630784 9 294 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 300 primes in (1630784, 1634880].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1630784 :
    ThetaTickBand 6 1630784 1634880 1629218848894249870 1633510219945930570 := by
  exact
    tick_tile 300 1277 (by decide)
      (packed_gain_4096 1630784 1634880 9 300 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 267 primes in (1634880, 1638976].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1634880 :
    ThetaTickBand 6 1634880 1638976 1633510219945930570 1637330209765909186 := by
  exact
    tick_tile 267 1278 (by decide)
      (packed_gain_4096 1634880 1638976 9 267 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 278 primes in (1638976, 1643072].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1638976 :
    ThetaTickBand 6 1638976 1643072 1637330209765909186 1641308273621542688 := by
  exact
    tick_tile 278 1280 (by decide)
      (packed_gain_4096 1638976 1643072 9 278 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 296 primes in (1643072, 1647168].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1643072 :
    ThetaTickBand 6 1643072 1647168 1641308273621542688 1645544648771881176 := by
  exact
    tick_tile 296 1281 (by decide)
      (packed_gain_4096 1643072 1647168 9 296 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 279 primes in (1647168, 1651264].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1647168 :
    ThetaTickBand 6 1647168 1651264 1645544648771881176 1649538413231799639 := by
  exact
    tick_tile 279 1283 (by decide)
      (packed_gain_4096 1647168 1651264 9 279 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 297 primes in (1651264, 1655360].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1651264 :
    ThetaTickBand 6 1651264 1655360 1649538413231799639 1653790577513278566 := by
  exact
    tick_tile 297 1285 (by decide)
      (packed_gain_4096 1651264 1655360 9 297 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [1524288, 1655360] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window1524288 :
    ThetaTickBand 6 1524288 1655360 1523321211051861615 1653790577513278566 := by
  have hllll := tick_join cell1524288 cell1528384
  have hlllr := tick_join cell1532480 cell1536576
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell1540672 cell1544768
  have hllrr := tick_join cell1548864 cell1552960
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell1557056 cell1561152
  have hlrlr := tick_join cell1565248 cell1569344
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell1573440 cell1577536
  have hlrrr := tick_join cell1581632 cell1585728
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell1589824 cell1593920
  have hrllr := tick_join cell1598016 cell1602112
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell1606208 cell1610304
  have hrlrr := tick_join cell1614400 cell1618496
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell1622592 cell1626688
  have hrrlr := tick_join cell1630784 cell1634880
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell1638976 cell1643072
  have hrrrr := tick_join cell1647168 cell1651264
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
