/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis4096

/-! # Packed theta tiles from 2179648 to 2310720 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 271 primes in (2179648, 2183744].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2179648 :
    ThetaTickBand 6 2179648 2183744 2178340510815417532 2182295667413590990 := by
  exact
    tick_tile 271 1476 (by decide)
      (packed_gain_4096 2179648 2183744 9 271 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 279 primes in (2183744, 2187840].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2183744 :
    ThetaTickBand 6 2183744 2187840 2182295667413590990 2186368105166986750 := by
  exact
    tick_tile 279 1477 (by decide)
      (packed_gain_4096 2183744 2187840 9 279 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 284 primes in (2187840, 2191936].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2187840 :
    ThetaTickBand 6 2187840 2191936 2186368105166986750 2190514057808447534 := by
  exact
    tick_tile 284 1479 (by decide)
      (packed_gain_4096 2187840 2191936 9 284 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 284 primes in (2191936, 2196032].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2191936 :
    ThetaTickBand 6 2191936 2196032 2190514057808447534 2194660541563826154 := by
  exact
    tick_tile 284 1480 (by decide)
      (packed_gain_4096 2191936 2196032 9 284 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 258 primes in (2196032, 2200128].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2196032 :
    ThetaTickBand 6 2196032 2200128 2194660541563826154 2198427899216823978 := by
  exact
    tick_tile 258 1481 (by decide)
      (packed_gain_4096 2196032 2200128 9 258 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 290 primes in (2200128, 2204224].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2200128 :
    ThetaTickBand 6 2200128 2204224 2198427899216823978 2202663066290256028 := by
  exact
    tick_tile 290 1483 (by decide)
      (packed_gain_4096 2200128 2204224 9 290 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 282 primes in (2204224, 2208320].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2204224 :
    ThetaTickBand 6 2204224 2208320 2202663066290256028 2206781925507630538 := by
  exact
    tick_tile 282 1484 (by decide)
      (packed_gain_4096 2204224 2208320 9 282 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 291 primes in (2208320, 2212416].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2208320 :
    ThetaTickBand 6 2208320 2212416 2206781925507630538 2211032777708229316 := by
  exact
    tick_tile 291 1486 (by decide)
      (packed_gain_4096 2208320 2212416 9 291 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 263 primes in (2212416, 2216512].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2212416 :
    ThetaTickBand 6 2212416 2216512 2211032777708229316 2214875100326737944 := by
  exact
    tick_tile 263 1487 (by decide)
      (packed_gain_4096 2212416 2216512 9 263 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 270 primes in (2216512, 2220608].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2216512 :
    ThetaTickBand 6 2216512 2220608 2214875100326737944 2218820189208479364 := by
  exact
    tick_tile 270 1488 (by decide)
      (packed_gain_4096 2216512 2220608 9 270 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 275 primes in (2220608, 2224704].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2220608 :
    ThetaTickBand 6 2220608 2224704 2218820189208479364 2222838842669590389 := by
  exact
    tick_tile 275 1490 (by decide)
      (packed_gain_4096 2220608 2224704 9 275 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 299 primes in (2224704, 2228800].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2224704 :
    ThetaTickBand 6 2224704 2228800 2222838842669590389 2227208765563806580 := by
  exact
    tick_tile 299 1491 (by decide)
      (packed_gain_4096 2224704 2228800 9 299 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 271 primes in (2228800, 2232896].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2228800 :
    ThetaTickBand 6 2228800 2232896 2227208765563806580 2231169965485823431 := by
  exact
    tick_tile 271 1492 (by decide)
      (packed_gain_4096 2228800 2232896 9 271 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 292 primes in (2232896, 2236992].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2232896 :
    ThetaTickBand 6 2232896 2236992 2231169965485823431 2235438657991963359 := by
  exact
    tick_tile 292 1494 (by decide)
      (packed_gain_4096 2232896 2236992 9 292 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 274 primes in (2236992, 2241088].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2236992 :
    ThetaTickBand 6 2236992 2241088 2235438657991963359 2239444714076413057 := by
  exact
    tick_tile 274 1495 (by decide)
      (packed_gain_4096 2236992 2241088 9 274 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 274 primes in (2241088, 2245184].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2241088 :
    ThetaTickBand 6 2241088 2245184 2239444714076413057 2243451271392442271 := by
  exact
    tick_tile 274 1497 (by decide)
      (packed_gain_4096 2241088 2245184 9 274 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 287 primes in (2245184, 2249280].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2245184 :
    ThetaTickBand 6 2245184 2249280 2243451271392442271 2247648444886739390 := by
  exact
    tick_tile 287 1498 (by decide)
      (packed_gain_4096 2245184 2249280 9 287 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 261 primes in (2249280, 2253376].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2249280 :
    ThetaTickBand 6 2249280 2253376 2247648444886739390 2251465862322532823 := by
  exact
    tick_tile 261 1499 (by decide)
      (packed_gain_4096 2249280 2253376 9 261 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 294 primes in (2253376, 2257472].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2253376 :
    ThetaTickBand 6 2253376 2257472 2251465862322532823 2255766476570419157 := by
  exact
    tick_tile 294 1501 (by decide)
      (packed_gain_4096 2253376 2257472 9 294 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 291 primes in (2257472, 2261568].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2257472 :
    ThetaTickBand 6 2257472 2261568 2255766476570419157 2260023735396055826 := by
  exact
    tick_tile 291 1502 (by decide)
      (packed_gain_4096 2257472 2261568 9 291 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 279 primes in (2261568, 2265664].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2261568 :
    ThetaTickBand 6 2261568 2265664 2260023735396055826 2264105942821002197 := by
  exact
    tick_tile 279 1503 (by decide)
      (packed_gain_4096 2261568 2265664 9 279 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 288 primes in (2265664, 2269760].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2265664 :
    ThetaTickBand 6 2265664 2269760 2264105942821002197 2268320355359282549 := by
  exact
    tick_tile 288 1505 (by decide)
      (packed_gain_4096 2265664 2269760 9 288 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 303 primes in (2269760, 2273856].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2269760 :
    ThetaTickBand 6 2269760 2273856 2268320355359282549 2272754815665145349 := by
  exact
    tick_tile 303 1506 (by decide)
      (packed_gain_4096 2269760 2273856 9 303 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 279 primes in (2273856, 2277952].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2273856 :
    ThetaTickBand 6 2273856 2277952 2272754815665145349 2276838534426315926 := by
  exact
    tick_tile 279 1507 (by decide)
      (packed_gain_4096 2273856 2277952 9 279 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 267 primes in (2277952, 2282048].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2277952 :
    ThetaTickBand 6 2277952 2282048 2276838534426315926 2280747089676195998 := by
  exact
    tick_tile 267 1509 (by decide)
      (packed_gain_4096 2277952 2282048 9 267 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 262 primes in (2282048, 2286144].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2282048 :
    ThetaTickBand 6 2282048 2286144 2280747089676195998 2284582921434105180 := by
  exact
    tick_tile 262 1510 (by decide)
      (packed_gain_4096 2282048 2286144 9 262 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 287 primes in (2286144, 2290240].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2286144 :
    ThetaTickBand 6 2286144 2290240 2284582921434105180 2288785282017523632 := by
  exact
    tick_tile 287 1512 (by decide)
      (packed_gain_4096 2286144 2290240 9 287 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 278 primes in (2290240, 2294336].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2290240 :
    ThetaTickBand 6 2290240 2294336 2288785282017523632 2292856358534726426 := by
  exact
    tick_tile 278 1513 (by decide)
      (packed_gain_4096 2290240 2294336 9 278 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 277 primes in (2294336, 2298432].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2294336 :
    ThetaTickBand 6 2294336 2298432 2292856358534726426 2296913287802412839 := by
  exact
    tick_tile 277 1514 (by decide)
      (packed_gain_4096 2294336 2298432 9 277 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 293 primes in (2298432, 2302528].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2298432 :
    ThetaTickBand 6 2298432 2302528 2296913287802412839 2301205074950401517 := by
  exact
    tick_tile 293 1516 (by decide)
      (packed_gain_4096 2298432 2302528 9 293 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 263 primes in (2302528, 2306624].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2302528 :
    ThetaTickBand 6 2302528 2306624 2301205074950401517 2305057898234147178 := by
  exact
    tick_tile 263 1517 (by decide)
      (packed_gain_4096 2302528 2306624 9 263 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 290 primes in (2306624, 2310720].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2306624 :
    ThetaTickBand 6 2306624 2310720 2305057898234147178 2309306773924238058 := by
  exact
    tick_tile 290 1518 (by decide)
      (packed_gain_4096 2306624 2310720 9 290 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [2179648, 2310720] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window2179648 :
    ThetaTickBand 6 2179648 2310720 2178340510815417532 2309306773924238058 := by
  have hllll := tick_join cell2179648 cell2183744
  have hlllr := tick_join cell2187840 cell2191936
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell2196032 cell2200128
  have hllrr := tick_join cell2204224 cell2208320
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell2212416 cell2216512
  have hlrlr := tick_join cell2220608 cell2224704
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell2228800 cell2232896
  have hlrrr := tick_join cell2236992 cell2241088
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell2245184 cell2249280
  have hrllr := tick_join cell2253376 cell2257472
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell2261568 cell2265664
  have hrlrr := tick_join cell2269760 cell2273856
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell2277952 cell2282048
  have hrrlr := tick_join cell2286144 cell2290240
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell2294336 cell2298432
  have hrrrr := tick_join cell2302528 cell2306624
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
