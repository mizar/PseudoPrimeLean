/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis4096

/-! # Packed theta tiles from 2310720 to 2441792 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 264 primes in (2310720, 2314816].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2310720 :
    ThetaTickBand 6 2310720 2314816 2309306773924238058 2313175184295528666 := by
  exact
    tick_tile 264 1520 (by decide)
      (packed_gain_4096 2310720 2314816 9 264 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 275 primes in (2314816, 2318912].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2314816 :
    ThetaTickBand 6 2314816 2318912 2313175184295528666 2317205265434292566 := by
  exact
    tick_tile 275 1521 (by decide)
      (packed_gain_4096 2314816 2318912 9 275 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 271 primes in (2318912, 2323008].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2318912 :
    ThetaTickBand 6 2318912 2323008 2317205265434292566 2321177206265217411 := by
  exact
    tick_tile 271 1522 (by decide)
      (packed_gain_4096 2318912 2323008 9 271 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 275 primes in (2323008, 2327104].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2323008 :
    ThetaTickBand 6 2323008 2327104 2321177206265217411 2325208258777247361 := by
  exact
    tick_tile 275 1524 (by decide)
      (packed_gain_4096 2323008 2327104 9 275 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 276 primes in (2327104, 2331200].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2327104 :
    ThetaTickBand 6 2327104 2331200 2325208258777247361 2329254455794661577 := by
  exact
    tick_tile 276 1525 (by decide)
      (packed_gain_4096 2327104 2331200 9 276 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 284 primes in (2331200, 2335296].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2331200 :
    ThetaTickBand 6 2331200 2335296 2329254455794661577 2333418433202845853 := by
  exact
    tick_tile 284 1526 (by decide)
      (packed_gain_4096 2331200 2335296 9 284 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 272 primes in (2335296, 2339392].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2335296 :
    ThetaTickBand 6 2335296 2339392 2333418433202845853 2337406945256160973 := by
  exact
    tick_tile 272 1528 (by decide)
      (packed_gain_4096 2335296 2339392 9 272 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 284 primes in (2339392, 2343488].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2339392 :
    ThetaTickBand 6 2339392 2343488 2337406945256160973 2341571918583111161 := by
  exact
    tick_tile 284 1529 (by decide)
      (packed_gain_4096 2339392 2343488 9 284 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 268 primes in (2343488, 2347584].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2343488 :
    ThetaTickBand 6 2343488 2347584 2341571918583111161 2345502714148889697 := by
  exact
    tick_tile 268 1530 (by decide)
      (packed_gain_4096 2343488 2347584 9 268 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 271 primes in (2347584, 2351680].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2347584 :
    ThetaTickBand 6 2347584 2351680 2345502714148889697 2349477984162641080 := by
  exact
    tick_tile 271 1532 (by decide)
      (packed_gain_4096 2347584 2351680 9 271 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 281 primes in (2351680, 2355776].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2351680 :
    ThetaTickBand 6 2351680 2355776 2349477984162641080 2353600432669877188 := by
  exact
    tick_tile 281 1533 (by decide)
      (packed_gain_4096 2351680 2355776 9 281 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 284 primes in (2355776, 2359872].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2355776 :
    ThetaTickBand 6 2355776 2359872 2353600432669877188 2357767386967012296 := by
  exact
    tick_tile 284 1534 (by decide)
      (packed_gain_4096 2355776 2359872 9 284 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 280 primes in (2359872, 2363968].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2359872 :
    ThetaTickBand 6 2359872 2363968 2357767386967012296 2361876139989713056 := by
  exact
    tick_tile 280 1536 (by decide)
      (packed_gain_4096 2359872 2363968 9 280 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 286 primes in (2363968, 2368064].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2363968 :
    ThetaTickBand 6 2363968 2368064 2361876139989713056 2366073433695584608 := by
  exact
    tick_tile 286 1537 (by decide)
      (packed_gain_4096 2363968 2368064 9 286 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 271 primes in (2368064, 2372160].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2368064 :
    ThetaTickBand 6 2368064 2372160 2366073433695584608 2370051058765701723 := by
  exact
    tick_tile 271 1538 (by decide)
      (packed_gain_4096 2368064 2372160 9 271 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 274 primes in (2372160, 2376256].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2372160 :
    ThetaTickBand 6 2372160 2376256 2370051058765701723 2374073190099334781 := by
  exact
    tick_tile 274 1540 (by decide)
      (packed_gain_4096 2372160 2376256 9 274 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 271 primes in (2376256, 2380352].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2376256 :
    ThetaTickBand 6 2376256 2380352 2374073190099334781 2378051751011047587 := by
  exact
    tick_tile 271 1541 (by decide)
      (packed_gain_4096 2376256 2380352 9 271 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 290 primes in (2380352, 2384448].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2380352 :
    ThetaTickBand 6 2380352 2384448 2378051751011047587 2382309751033605047 := by
  exact
    tick_tile 290 1542 (by decide)
      (packed_gain_4096 2380352 2384448 9 290 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 287 primes in (2384448, 2388544].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2384448 :
    ThetaTickBand 6 2384448 2388544 2382309751033605047 2386524196164581407 := by
  exact
    tick_tile 287 1544 (by decide)
      (packed_gain_4096 2384448 2388544 9 287 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 287 primes in (2388544, 2392640].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2388544 :
    ThetaTickBand 6 2388544 2392640 2386524196164581407 2390739133815030555 := by
  exact
    tick_tile 287 1545 (by decide)
      (packed_gain_4096 2388544 2392640 9 287 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 260 primes in (2392640, 2396736].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2392640 :
    ThetaTickBand 6 2392640 2396736 2390739133815030555 2394557989631298775 := by
  exact
    tick_tile 260 1546 (by decide)
      (packed_gain_4096 2392640 2396736 9 260 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 294 primes in (2396736, 2400832].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2396736 :
    ThetaTickBand 6 2396736 2400832 2394557989631298775 2398876737044941633 := by
  exact
    tick_tile 294 1548 (by decide)
      (packed_gain_4096 2396736 2400832 9 294 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 275 primes in (2400832, 2404928].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2400832 :
    ThetaTickBand 6 2400832 2404928 2398876737044941633 2402916851174280283 := by
  exact
    tick_tile 275 1549 (by decide)
      (packed_gain_4096 2400832 2404928 9 275 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 268 primes in (2404928, 2409024].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2404928 :
    ThetaTickBand 6 2404928 2409024 2402916851174280283 2406854582717430527 := by
  exact
    tick_tile 268 1550 (by decide)
      (packed_gain_4096 2404928 2409024 9 268 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 271 primes in (2409024, 2413120].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2409024 :
    ThetaTickBand 6 2409024 2413120 2406854582717430527 2410836854322879656 := by
  exact
    tick_tile 271 1552 (by decide)
      (packed_gain_4096 2409024 2413120 9 271 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 289 primes in (2413120, 2417216].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2413120 :
    ThetaTickBand 6 2413120 2417216 2410836854322879656 2415084121778660304 := by
  exact
    tick_tile 289 1553 (by decide)
      (packed_gain_4096 2413120 2417216 9 289 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 282 primes in (2417216, 2421312].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2417216 :
    ThetaTickBand 6 2417216 2421312 2415084121778660304 2419228992233359392 := by
  exact
    tick_tile 282 1554 (by decide)
      (packed_gain_4096 2417216 2421312 9 282 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 274 primes in (2421312, 2425408].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2421312 :
    ThetaTickBand 6 2421312 2425408 2419228992233359392 2423256741313981388 := by
  exact
    tick_tile 274 1556 (by decide)
      (packed_gain_4096 2421312 2425408 9 274 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 283 primes in (2425408, 2429504].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2425408 :
    ThetaTickBand 6 2425408 2429504 2423256741313981388 2427417268733295905 := by
  exact
    tick_tile 283 1557 (by decide)
      (packed_gain_4096 2425408 2429504 9 283 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 266 primes in (2429504, 2433600].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2429504 :
    ThetaTickBand 6 2429504 2433600 2427417268733295905 2431328319315339069 := by
  exact
    tick_tile 266 1558 (by decide)
      (packed_gain_4096 2429504 2433600 9 266 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 279 primes in (2433600, 2437696].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2433600 :
    ThetaTickBand 6 2433600 2437696 2431328319315339069 2435430981444884319 := by
  exact
    tick_tile 279 1560 (by decide)
      (packed_gain_4096 2433600 2437696 9 279 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 280 primes in (2437696, 2441792].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell2437696 :
    ThetaTickBand 6 2437696 2441792 2435430981444884319 2439548819319884119 := by
  exact
    tick_tile 280 1561 (by decide)
      (packed_gain_4096 2437696 2441792 9 280 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [2310720, 2441792] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window2310720 :
    ThetaTickBand 6 2310720 2441792 2309306773924238058 2439548819319884119 := by
  have hllll := tick_join cell2310720 cell2314816
  have hlllr := tick_join cell2318912 cell2323008
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell2327104 cell2331200
  have hllrr := tick_join cell2335296 cell2339392
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell2343488 cell2347584
  have hlrlr := tick_join cell2351680 cell2355776
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell2359872 cell2363968
  have hlrrr := tick_join cell2368064 cell2372160
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell2376256 cell2380352
  have hrllr := tick_join cell2384448 cell2388544
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell2392640 cell2396736
  have hrlrr := tick_join cell2400832 cell2404928
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell2409024 cell2413120
  have hrrlr := tick_join cell2417216 cell2421312
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell2425408 cell2429504
  have hrrrr := tick_join cell2433600 cell2437696
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
