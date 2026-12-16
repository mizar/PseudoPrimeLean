/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis4096

/-! # Packed theta tiles from 1262144 to 1393216 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 299 primes in (1262144, 1266240].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1262144 :
    ThetaTickBand 6 1262144 1266240 1260920065814519726 1265120513968848243 := by
  exact
    tick_tile 299 1123 (by decide)
      (packed_gain_4096 1262144 1266240 9 299 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 296 primes in (1266240, 1270336].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1266240 :
    ThetaTickBand 6 1266240 1270336 1265120513968848243 1269279775979130451 := by
  exact
    tick_tile 296 1125 (by decide)
      (packed_gain_4096 1266240 1270336 9 296 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 300 primes in (1270336, 1274432].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1270336 :
    ThetaTickBand 6 1270336 1274432 1269279775979130451 1273496212764353251 := by
  exact
    tick_tile 300 1127 (by decide)
      (packed_gain_4096 1270336 1274432 9 300 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 274 primes in (1274432, 1278528].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1274432 :
    ThetaTickBand 6 1274432 1278528 1273496212764353251 1277348106655492209 := by
  exact
    tick_tile 274 1128 (by decide)
      (packed_gain_4096 1274432 1278528 9 274 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 296 primes in (1278528, 1282624].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1278528 :
    ThetaTickBand 6 1278528 1282624 1277348106655492209 1281510227767822257 := by
  exact
    tick_tile 296 1130 (by decide)
      (packed_gain_4096 1278528 1282624 9 296 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 293 primes in (1282624, 1286720].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1282624 :
    ThetaTickBand 6 1282624 1286720 1281510227767822257 1285631102394548507 := by
  exact
    tick_tile 293 1132 (by decide)
      (packed_gain_4096 1282624 1286720 9 293 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 296 primes in (1286720, 1290816].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1286720 :
    ThetaTickBand 6 1286720 1290816 1285631102394548507 1289795114006036043 := by
  exact
    tick_tile 296 1134 (by decide)
      (packed_gain_4096 1286720 1290816 9 296 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 275 primes in (1290816, 1294912].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1290816 :
    ThetaTickBand 6 1290816 1294912 1289795114006036043 1293664579825220668 := by
  exact
    tick_tile 275 1136 (by decide)
      (packed_gain_4096 1290816 1294912 9 275 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 288 primes in (1294912, 1299008].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1294912 :
    ThetaTickBand 6 1294912 1299008 1293664579825220668 1297717878152609884 := by
  exact
    tick_tile 288 1137 (by decide)
      (packed_gain_4096 1294912 1299008 9 288 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 293 primes in (1299008, 1303104].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1299008 :
    ThetaTickBand 6 1299008 1303104 1297717878152609884 1301842471377169753 := by
  exact
    tick_tile 293 1139 (by decide)
      (packed_gain_4096 1299008 1303104 9 293 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 295 primes in (1303104, 1307200].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1303104 :
    ThetaTickBand 6 1303104 1307200 1301842471377169753 1305996147240656248 := by
  exact
    tick_tile 295 1141 (by decide)
      (packed_gain_4096 1303104 1307200 9 295 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 291 primes in (1307200, 1311296].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1307200 :
    ThetaTickBand 6 1307200 1311296 1305996147240656248 1310094414916319161 := by
  exact
    tick_tile 291 1143 (by decide)
      (packed_gain_4096 1307200 1311296 9 291 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 275 primes in (1311296, 1315392].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1311296 :
    ThetaTickBand 6 1311296 1315392 1310094414916319161 1313968209709060386 := by
  exact
    tick_tile 275 1145 (by decide)
      (packed_gain_4096 1311296 1315392 9 275 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 300 primes in (1315392, 1319488].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1315392 :
    ThetaTickBand 6 1315392 1319488 1313968209709060386 1318195103287946886 := by
  exact
    tick_tile 300 1146 (by decide)
      (packed_gain_4096 1315392 1319488 9 300 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 304 primes in (1319488, 1323584].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1319488 :
    ThetaTickBand 6 1319488 1323584 1318195103287946886 1322479300577279894 := by
  exact
    tick_tile 304 1148 (by decide)
      (packed_gain_4096 1319488 1323584 9 304 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 279 primes in (1323584, 1327680].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1323584 :
    ThetaTickBand 6 1323584 1327680 1322479300577279894 1326412043690910461 := by
  exact
    tick_tile 279 1150 (by decide)
      (packed_gain_4096 1323584 1327680 9 279 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 286 primes in (1327680, 1331776].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1327680 :
    ThetaTickBand 6 1327680 1331776 1326412043690910461 1330444341360566431 := by
  exact
    tick_tile 286 1152 (by decide)
      (packed_gain_4096 1327680 1331776 9 286 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 278 primes in (1331776, 1335872].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1331776 :
    ThetaTickBand 6 1331776 1335872 1330444341360566431 1334364703638443329 := by
  exact
    tick_tile 278 1154 (by decide)
      (packed_gain_4096 1331776 1335872 9 278 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 299 primes in (1335872, 1339968].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1335872 :
    ThetaTickBand 6 1335872 1339968 1334364703638443329 1338582126295364166 := by
  exact
    tick_tile 299 1155 (by decide)
      (packed_gain_4096 1335872 1339968 9 299 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 303 primes in (1339968, 1344064].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1339968 :
    ThetaTickBand 6 1339968 1344064 1338582126295364166 1342856896547771493 := by
  exact
    tick_tile 303 1157 (by decide)
      (packed_gain_4096 1339968 1344064 9 303 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 275 primes in (1344064, 1348160].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1344064 :
    ThetaTickBand 6 1344064 1348160 1342856896547771493 1346737478862703068 := by
  exact
    tick_tile 275 1159 (by decide)
      (packed_gain_4096 1344064 1348160 9 275 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 284 primes in (1348160, 1352256].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1348160 :
    ThetaTickBand 6 1348160 1352256 1346737478862703068 1350745926215934032 := by
  exact
    tick_tile 284 1161 (by decide)
      (packed_gain_4096 1348160 1352256 9 284 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 296 primes in (1352256, 1356352].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1352256 :
    ThetaTickBand 6 1352256 1356352 1350745926215934032 1354924642509199944 := by
  exact
    tick_tile 296 1162 (by decide)
      (packed_gain_4096 1352256 1356352 9 296 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 286 primes in (1356352, 1360448].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1356352 :
    ThetaTickBand 6 1356352 1360448 1354924642509199944 1358963050886134590 := by
  exact
    tick_tile 286 1164 (by decide)
      (packed_gain_4096 1356352 1360448 9 286 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 294 primes in (1360448, 1364544].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1360448 :
    ThetaTickBand 6 1360448 1364544 1358963050886134590 1363115308127702718 := by
  exact
    tick_tile 294 1166 (by decide)
      (packed_gain_4096 1360448 1364544 9 294 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 286 primes in (1364544, 1368640].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1364544 :
    ThetaTickBand 6 1364544 1368640 1363115308127702718 1367155438392301718 := by
  exact
    tick_tile 286 1168 (by decide)
      (packed_gain_4096 1364544 1368640 9 286 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 282 primes in (1368640, 1372736].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1368640 :
    ThetaTickBand 6 1368640 1372736 1367155438392301718 1371139908309363050 := by
  exact
    tick_tile 282 1169 (by decide)
      (packed_gain_4096 1368640 1372736 9 282 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 295 primes in (1372736, 1376832].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1372736 :
    ThetaTickBand 6 1372736 1376832 1371139908309363050 1375308940645097600 := by
  exact
    tick_tile 295 1171 (by decide)
      (packed_gain_4096 1372736 1376832 9 295 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 303 primes in (1376832, 1380928].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1376832 :
    ThetaTickBand 6 1376832 1380928 1375308940645097600 1379591935262154998 := by
  exact
    tick_tile 303 1173 (by decide)
      (packed_gain_4096 1376832 1380928 9 303 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 279 primes in (1380928, 1385024].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1380928 :
    ThetaTickBand 6 1380928 1385024 1379591935262154998 1383536511554797286 := by
  exact
    tick_tile 279 1175 (by decide)
      (packed_gain_4096 1380928 1385024 9 279 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 286 primes in (1385024, 1389120].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1385024 :
    ThetaTickBand 6 1385024 1389120 1383536511554797286 1387580902745685334 := by
  exact
    tick_tile 286 1176 (by decide)
      (packed_gain_4096 1385024 1389120 9 286 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 287 primes in (1389120, 1393216].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1389120 :
    ThetaTickBand 6 1389120 1393216 1387580902745685334 1391640282618281732 := by
  exact
    tick_tile 287 1178 (by decide)
      (packed_gain_4096 1389120 1393216 9 287 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [1262144, 1393216] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window1262144 :
    ThetaTickBand 6 1262144 1393216 1260920065814519726 1391640282618281732 := by
  have hllll := tick_join cell1262144 cell1266240
  have hlllr := tick_join cell1270336 cell1274432
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell1278528 cell1282624
  have hllrr := tick_join cell1286720 cell1290816
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell1294912 cell1299008
  have hlrlr := tick_join cell1303104 cell1307200
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell1311296 cell1315392
  have hlrrr := tick_join cell1319488 cell1323584
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell1327680 cell1331776
  have hrllr := tick_join cell1335872 cell1339968
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell1344064 cell1348160
  have hrlrr := tick_join cell1352256 cell1356352
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell1360448 cell1364544
  have hrrlr := tick_join cell1368640 cell1372736
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell1376832 cell1380928
  have hrrrr := tick_join cell1385024 cell1389120
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
