/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis4096

/-! # Packed theta tiles from 1393216 to 1524288 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 314 primes in (1393216, 1397312].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1393216 :
    ThetaTickBand 6 1393216 1397312 1391640282618281732 1396082479768941866 := by
  exact
    tick_tile 314 1180 (by decide)
      (packed_gain_4096 1393216 1397312 9 314 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 298 primes in (1397312, 1401408].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1397312 :
    ThetaTickBand 6 1397312 1401408 1396082479768941866 1400299197580043670 := by
  exact
    tick_tile 298 1182 (by decide)
      (packed_gain_4096 1397312 1401408 9 298 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 279 primes in (1401408, 1405504].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1401408 :
    ThetaTickBand 6 1401408 1405504 1400299197580043670 1404247880672998815 := by
  exact
    tick_tile 279 1183 (by decide)
      (packed_gain_4096 1401408 1405504 9 279 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 284 primes in (1405504, 1409600].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1405504 :
    ThetaTickBand 6 1405504 1409600 1404247880672998815 1408268157228943383 := by
  exact
    tick_tile 284 1185 (by decide)
      (packed_gain_4096 1405504 1409600 9 284 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 301 primes in (1409600, 1413696].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1409600 :
    ThetaTickBand 6 1409600 1413696 1408268157228943383 1412529961005713804 := by
  exact
    tick_tile 301 1187 (by decide)
      (packed_gain_4096 1409600 1413696 9 301 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 259 primes in (1413696, 1417792].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1413696 :
    ThetaTickBand 6 1413696 1417792 1412529961005713804 1416197845992902849 := by
  exact
    tick_tile 259 1188 (by decide)
      (packed_gain_4096 1413696 1417792 9 259 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 280 primes in (1417792, 1421888].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1417792 :
    ThetaTickBand 6 1417792 1421888 1416197845992902849 1420163937131667849 := by
  exact
    tick_tile 280 1190 (by decide)
      (packed_gain_4096 1417792 1421888 9 280 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 292 primes in (1421888, 1425984].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1421888 :
    ThetaTickBand 6 1421888 1425984 1420163937131667849 1424300845926286301 := by
  exact
    tick_tile 292 1192 (by decide)
      (packed_gain_4096 1421888 1425984 9 292 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 296 primes in (1425984, 1430080].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1425984 :
    ThetaTickBand 6 1425984 1430080 1424300845926286301 1428495276063023909 := by
  exact
    tick_tile 296 1194 (by decide)
      (packed_gain_4096 1425984 1430080 9 296 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 299 primes in (1430080, 1434176].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1430080 :
    ThetaTickBand 6 1430080 1434176 1428495276063023909 1432733074776574857 := by
  exact
    tick_tile 299 1195 (by decide)
      (packed_gain_4096 1430080 1434176 9 299 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 304 primes in (1434176, 1438272].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1434176 :
    ThetaTickBand 6 1434176 1438272 1432733074776574857 1437042608919760825 := by
  exact
    tick_tile 304 1197 (by decide)
      (packed_gain_4096 1434176 1438272 9 304 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 281 primes in (1438272, 1442368].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1438272 :
    ThetaTickBand 6 1438272 1442368 1437042608919760825 1441026893874051133 := by
  exact
    tick_tile 281 1199 (by decide)
      (packed_gain_4096 1438272 1442368 9 281 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 291 primes in (1442368, 1446464].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1442368 :
    ThetaTickBand 6 1442368 1446464 1441026893874051133 1445153796732764200 := by
  exact
    tick_tile 291 1200 (by decide)
      (packed_gain_4096 1442368 1446464 9 291 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 288 primes in (1446464, 1450560].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1446464 :
    ThetaTickBand 6 1446464 1450560 1445153796732764200 1449238970893943560 := by
  exact
    tick_tile 288 1202 (by decide)
      (packed_gain_4096 1446464 1450560 9 288 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 287 primes in (1450560, 1454656].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1450560 :
    ThetaTickBand 6 1450560 1454656 1449238970893943560 1453310771963332816 := by
  exact
    tick_tile 287 1204 (by decide)
      (packed_gain_4096 1450560 1454656 9 287 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 298 primes in (1454656, 1458752].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1454656 :
    ThetaTickBand 6 1454656 1458752 1453310771963332816 1457539475334588984 := by
  exact
    tick_tile 298 1206 (by decide)
      (packed_gain_4096 1454656 1458752 9 298 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 291 primes in (1458752, 1462848].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1458752 :
    ThetaTickBand 6 1458752 1462848 1457539475334588984 1461669664901660964 := by
  exact
    tick_tile 291 1207 (by decide)
      (packed_gain_4096 1458752 1462848 9 291 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 294 primes in (1462848, 1466944].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1462848 :
    ThetaTickBand 6 1462848 1466944 1461669664901660964 1465843257958596084 := by
  exact
    tick_tile 294 1209 (by decide)
      (packed_gain_4096 1462848 1466944 9 294 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 268 primes in (1466944, 1471040].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1466944 :
    ThetaTickBand 6 1466944 1471040 1465843257958596084 1469648506915155304 := by
  exact
    tick_tile 268 1211 (by decide)
      (packed_gain_4096 1466944 1471040 9 268 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 287 primes in (1471040, 1475136].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1471040 :
    ThetaTickBand 6 1471040 1475136 1469648506915155304 1473724330943473199 := by
  exact
    tick_tile 287 1212 (by decide)
      (packed_gain_4096 1471040 1475136 9 287 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 300 primes in (1475136, 1479232].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1475136 :
    ThetaTickBand 6 1475136 1479232 1473724330943473199 1477985609167529999 := by
  exact
    tick_tile 300 1214 (by decide)
      (packed_gain_4096 1475136 1479232 9 300 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 293 primes in (1479232, 1483328].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1479232 :
    ThetaTickBand 6 1479232 1483328 1477985609167529999 1482148270006920926 := by
  exact
    tick_tile 293 1216 (by decide)
      (packed_gain_4096 1479232 1483328 9 293 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 281 primes in (1483328, 1487424].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1483328 :
    ThetaTickBand 6 1483328 1487424 1482148270006920926 1486141223441669539 := by
  exact
    tick_tile 281 1217 (by decide)
      (packed_gain_4096 1483328 1487424 9 281 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 294 primes in (1487424, 1491520].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1487424 :
    ThetaTickBand 6 1487424 1491520 1486141223441669539 1490319714935880391 := by
  exact
    tick_tile 294 1219 (by decide)
      (packed_gain_4096 1487424 1491520 9 294 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 301 primes in (1491520, 1495616].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1491520 :
    ThetaTickBand 6 1491520 1495616 1490319714935880391 1494598521978457885 := by
  exact
    tick_tile 301 1221 (by decide)
      (packed_gain_4096 1491520 1495616 9 301 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 277 primes in (1495616, 1499712].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1495616 :
    ThetaTickBand 6 1495616 1499712 1494598521978457885 1498536921207916945 := by
  exact
    tick_tile 277 1222 (by decide)
      (packed_gain_4096 1495616 1499712 9 277 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 292 primes in (1499712, 1503808].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1499712 :
    ThetaTickBand 6 1499712 1503808 1498536921207916945 1502689389556068309 := by
  exact
    tick_tile 292 1224 (by decide)
      (packed_gain_4096 1499712 1503808 9 292 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 303 primes in (1503808, 1507904].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1503808 :
    ThetaTickBand 6 1503808 1507904 1502689389556068309 1506999112647507321 := by
  exact
    tick_tile 303 1226 (by decide)
      (packed_gain_4096 1503808 1507904 9 303 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 297 primes in (1507904, 1512000].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1507904 :
    ThetaTickBand 6 1507904 1512000 1506999112647507321 1511224303303514697 := by
  exact
    tick_tile 297 1227 (by decide)
      (packed_gain_4096 1507904 1512000 9 297 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 282 primes in (1512000, 1516096].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1512000 :
    ThetaTickBand 6 1512000 1516096 1511224303303514697 1515236865462390015 := by
  exact
    tick_tile 282 1229 (by decide)
      (packed_gain_4096 1512000 1516096 9 282 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 283 primes in (1516096, 1520192].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1516096 :
    ThetaTickBand 6 1516096 1520192 1515236865462390015 1519264422158362140 := by
  exact
    tick_tile 283 1231 (by decide)
      (packed_gain_4096 1516096 1520192 9 283 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 285 primes in (1520192, 1524288].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1520192 :
    ThetaTickBand 6 1520192 1524288 1519264422158362140 1523321211051861615 := by
  exact
    tick_tile 285 1232 (by decide)
      (packed_gain_4096 1520192 1524288 9 285 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [1393216, 1524288] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window1393216 :
    ThetaTickBand 6 1393216 1524288 1391640282618281732 1523321211051861615 := by
  have hllll := tick_join cell1393216 cell1397312
  have hlllr := tick_join cell1401408 cell1405504
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell1409600 cell1413696
  have hllrr := tick_join cell1417792 cell1421888
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell1425984 cell1430080
  have hlrlr := tick_join cell1434176 cell1438272
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell1442368 cell1446464
  have hlrrr := tick_join cell1450560 cell1454656
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell1458752 cell1462848
  have hrllr := tick_join cell1466944 cell1471040
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell1475136 cell1479232
  have hrlrr := tick_join cell1483328 cell1487424
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell1491520 cell1495616
  have hrrlr := tick_join cell1499712 cell1503808
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell1507904 cell1512000
  have hrrrr := tick_join cell1516096 cell1520192
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
