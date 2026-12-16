/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis4096

/-! # Packed theta tiles from 2048576 to 2179648 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 271 primes in (2048576, 2052672].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2048576 :
    ThetaTickBand 6 2048576 2052672 2047229450272242544 2051167799853897875 := by
  exact
    tick_tile 271 1431 (by decide)
      (packed_gain_4096 2048576 2052672 9 271 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 282 primes in (2052672, 2056768].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2052672 :
    ThetaTickBand 6 2052672 2056768 2051167799853897875 2055266571872656655 := by
  exact
    tick_tile 282 1432 (by decide)
      (packed_gain_4096 2052672 2056768 9 282 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 290 primes in (2056768, 2060864].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2056768 :
    ThetaTickBand 6 2056768 2060864 2055266571872656655 2059482199140140415 := by
  exact
    tick_tile 290 1434 (by decide)
      (packed_gain_4096 2056768 2060864 9 290 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 293 primes in (2060864, 2064960].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2060864 :
    ThetaTickBand 6 2060864 2064960 2059482199140140415 2063742019161832468 := by
  exact
    tick_tile 293 1435 (by decide)
      (packed_gain_4096 2060864 2064960 9 293 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 277 primes in (2064960, 2069056].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2064960 :
    ThetaTickBand 6 2064960 2069056 2063742019161832468 2067769771293427922 := by
  exact
    tick_tile 277 1436 (by decide)
      (packed_gain_4096 2064960 2069056 9 277 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 281 primes in (2069056, 2073152].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2069056 :
    ThetaTickBand 6 2069056 2073152 2067769771293427922 2071856242741682341 := by
  exact
    tick_tile 281 1438 (by decide)
      (packed_gain_4096 2069056 2073152 9 281 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 264 primes in (2073152, 2077248].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2073152 :
    ThetaTickBand 6 2073152 2077248 2071856242741682341 2075696012043033709 := by
  exact
    tick_tile 264 1439 (by decide)
      (packed_gain_4096 2073152 2077248 9 264 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 285 primes in (2077248, 2081344].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2077248 :
    ThetaTickBand 6 2077248 2081344 2075696012043033709 2079841780052281699 := by
  exact
    tick_tile 285 1441 (by decide)
      (packed_gain_4096 2077248 2081344 9 285 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 276 primes in (2081344, 2085440].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2081344 :
    ThetaTickBand 6 2081344 2085440 2079841780052281699 2083857172735106131 := by
  exact
    tick_tile 276 1442 (by decide)
      (packed_gain_4096 2081344 2085440 9 276 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 293 primes in (2085440, 2089536].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2085440 :
    ThetaTickBand 6 2085440 2089536 2083857172735106131 2088120466325935501 := by
  exact
    tick_tile 293 1444 (by decide)
      (packed_gain_4096 2085440 2089536 9 293 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 283 primes in (2089536, 2093632].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2089536 :
    ThetaTickBand 6 2089536 2093632 2088120466325935501 2092238810239753005 := by
  exact
    tick_tile 283 1445 (by decide)
      (packed_gain_4096 2089536 2093632 9 283 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 267 primes in (2093632, 2097728].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2093632 :
    ThetaTickBand 6 2093632 2097728 2092238810239753005 2096124837703538847 := by
  exact
    tick_tile 267 1446 (by decide)
      (packed_gain_4096 2093632 2097728 9 267 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 287 primes in (2097728, 2101824].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2097728 :
    ThetaTickBand 6 2097728 2101824 2096124837703538847 2100302514576846848 := by
  exact
    tick_tile 287 1448 (by decide)
      (packed_gain_4096 2097728 2101824 9 287 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 283 primes in (2101824, 2105920].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2101824 :
    ThetaTickBand 6 2101824 2105920 2100302514576846848 2104422518031288387 := by
  exact
    tick_tile 283 1449 (by decide)
      (packed_gain_4096 2101824 2105920 9 283 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 283 primes in (2105920, 2110016].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2105920 :
    ThetaTickBand 6 2105920 2110016 2104422518031288387 2108543072448952822 := by
  exact
    tick_tile 283 1451 (by decide)
      (packed_gain_4096 2105920 2110016 9 283 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 277 primes in (2110016, 2114112].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2110016 :
    ThetaTickBand 6 2110016 2114112 2108543072448952822 2112576803514210342 := by
  exact
    tick_tile 277 1452 (by decide)
      (packed_gain_4096 2110016 2114112 9 277 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 293 primes in (2114112, 2118208].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2114112 :
    ThetaTickBand 6 2114112 2118208 2112576803514210342 2116844098072131596 := by
  exact
    tick_tile 293 1453 (by decide)
      (packed_gain_4096 2114112 2118208 9 293 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 267 primes in (2118208, 2122304].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2118208 :
    ThetaTickBand 6 2118208 2122304 2116844098072131596 2120733241611368162 := by
  exact
    tick_tile 267 1455 (by decide)
      (packed_gain_4096 2118208 2122304 9 267 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 282 primes in (2122304, 2126400].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2122304 :
    ThetaTickBand 6 2122304 2126400 2120733241611368162 2124841421074052084 := by
  exact
    tick_tile 282 1456 (by decide)
      (packed_gain_4096 2122304 2126400 9 282 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 288 primes in (2126400, 2130496].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2126400 :
    ThetaTickBand 6 2126400 2130496 2124841421074052084 2129037563814801620 := by
  exact
    tick_tile 288 1458 (by decide)
      (packed_gain_4096 2126400 2130496 9 288 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 274 primes in (2130496, 2134592].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2130496 :
    ThetaTickBand 6 2130496 2134592 2129037563814801620 2133030254564604644 := by
  exact
    tick_tile 274 1459 (by decide)
      (packed_gain_4096 2130496 2134592 9 274 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 287 primes in (2134592, 2138688].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2134592 :
    ThetaTickBand 6 2134592 2138688 2133030254564604644 2137212930634024940 := by
  exact
    tick_tile 287 1461 (by decide)
      (packed_gain_4096 2134592 2138688 9 287 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 285 primes in (2138688, 2142784].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2138688 :
    ThetaTickBand 6 2138688 2142784 2137212930634024940 2141367005294463410 := by
  exact
    tick_tile 285 1462 (by decide)
      (packed_gain_4096 2138688 2142784 9 285 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 285 primes in (2142784, 2146880].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2142784 :
    ThetaTickBand 6 2142784 2146880 2141367005294463410 2145521625027159425 := by
  exact
    tick_tile 285 1463 (by decide)
      (packed_gain_4096 2142784 2146880 9 285 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 270 primes in (2146880, 2150976].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2146880 :
    ThetaTickBand 6 2146880 2150976 2145521625027159425 2149458095917673285 := by
  exact
    tick_tile 270 1465 (by decide)
      (packed_gain_4096 2146880 2150976 9 270 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 286 primes in (2150976, 2155072].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2150976 :
    ThetaTickBand 6 2150976 2155072 2149458095917673285 2153628383960039731 := by
  exact
    tick_tile 286 1466 (by decide)
      (packed_gain_4096 2150976 2155072 9 286 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 302 primes in (2155072, 2159168].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2155072 :
    ThetaTickBand 6 2155072 2159168 2153628383960039731 2158032548959174943 := by
  exact
    tick_tile 302 1468 (by decide)
      (packed_gain_4096 2155072 2159168 9 302 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 283 primes in (2159168, 2163264].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2159168 :
    ThetaTickBand 6 2159168 2163264 2158032548959174943 2162160167658839525 := by
  exact
    tick_tile 283 1469 (by decide)
      (packed_gain_4096 2159168 2163264 9 283 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 260 primes in (2163264, 2167360].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2163264 :
    ThetaTickBand 6 2163264 2167360 2162160167658839525 2165952821133882425 := by
  exact
    tick_tile 260 1470 (by decide)
      (packed_gain_4096 2163264 2167360 9 260 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 282 primes in (2167360, 2171456].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2167360 :
    ThetaTickBand 6 2167360 2171456 2165952821133882425 2170066924884322649 := by
  exact
    tick_tile 282 1472 (by decide)
      (packed_gain_4096 2167360 2171456 9 282 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 280 primes in (2171456, 2175552].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2171456 :
    ThetaTickBand 6 2171456 2175552 2170066924884322649 2174152379249228969 := by
  exact
    tick_tile 280 1473 (by decide)
      (packed_gain_4096 2171456 2175552 9 280 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 287 primes in (2175552, 2179648].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2175552 :
    ThetaTickBand 6 2175552 2179648 2174152379249228969 2178340510815417532 := by
  exact
    tick_tile 287 1474 (by decide)
      (packed_gain_4096 2175552 2179648 9 287 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [2048576, 2179648] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window2048576 :
    ThetaTickBand 6 2048576 2179648 2047229450272242544 2178340510815417532 := by
  have hllll := tick_join cell2048576 cell2052672
  have hlllr := tick_join cell2056768 cell2060864
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell2064960 cell2069056
  have hllrr := tick_join cell2073152 cell2077248
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell2081344 cell2085440
  have hlrlr := tick_join cell2089536 cell2093632
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell2097728 cell2101824
  have hlrrr := tick_join cell2105920 cell2110016
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell2114112 cell2118208
  have hrllr := tick_join cell2122304 cell2126400
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell2130496 cell2134592
  have hrlrr := tick_join cell2138688 cell2142784
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell2146880 cell2150976
  have hrrlr := tick_join cell2155072 cell2159168
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell2163264 cell2167360
  have hrrrr := tick_join cell2171456 cell2175552
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
