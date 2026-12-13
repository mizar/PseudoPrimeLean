/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.DirectThetaSegment
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis4096

/-! # Direct theta estimate up to 4000000 -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

private theorem cell2000000 :
    ThetaLowerSegment 2000000 2004096 (39958899001 / 20000) (200203638653 / 100000) := by
  exact
    packedTile4096 2000000 2004096 9 282 1414 _ _ (90679 / 6250) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell2004096 :
    ThetaLowerSegment 2004096 2008192 (200203638653 / 100000) (25078963001 / 12500) := by
  exact
    packedTile4096 2004096 2008192 9 295 1415 _ _ (1451069 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2008192 :
    ThetaLowerSegment 2008192 2012288 (25078963001 / 12500) (100517578951 / 50000) := by
  exact
    packedTile4096 2008192 2012288 9 278 1417 _ _ (1451273 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2012288 :
    ThetaLowerSegment 2012288 2016384 (100517578951 / 50000) (201466246571 / 100000) := by
  exact
    packedTile4096 2012288 2016384 9 297 1418 _ _ (1451477 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2016384 :
    ThetaLowerSegment 2016384 2020480 (201466246571 / 100000) (201866910251 / 100000) := by
  exact
    packedTile4096 2016384 2020480 9 276 1419 _ _ (9073 / 625) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell2020480 :
    ThetaLowerSegment 2020480 2024576 (201866910251 / 100000) (202282148789 / 100000) := by
  exact
    packedTile4096 2020480 2024576 9 286 1421 _ _ (1451883 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2024576 :
    ThetaLowerSegment 2024576 2028672 (202282148789 / 100000) (202688732869 / 100000) := by
  exact
    packedTile4096 2024576 2028672 9 280 1422 _ _ (726043 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2028672 :
    ThetaLowerSegment 2028672 2032768 (202688732869 / 100000) (203099730373 / 100000) := by
  exact
    packedTile4096 2028672 2032768 9 283 1424 _ _ (45384 / 3125) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell2032768 :
    ThetaLowerSegment 2032768 2036864 (203099730373 / 100000) (101759749847 / 50000) := by
  exact
    packedTile4096 2032768 2036864 9 289 1425 _ _ (1452489 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2036864 :
    ThetaLowerSegment 2036864 2040960 (101759749847 / 50000) (203921895101 / 100000) := by
  exact
    packedTile4096 2036864 2040960 9 277 1427 _ _ (1452691 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2040960 :
    ThetaLowerSegment 2040960 2045056 (203921895101 / 100000) (204333063537 / 100000) := by
  exact
    packedTile4096 2040960 2045056 9 283 1428 _ _ (363223 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2045056 :
    ThetaLowerSegment 2045056 2049152 (204333063537 / 100000) (40944789057 / 20000) := by
  exact
    packedTile4096 2045056 2049152 9 269 1430 _ _ (363273 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2049152 :
    ThetaLowerSegment 2049152 2053248 (40944789057 / 20000) (41024720117 / 20000) := by
  exact
    packedTile4096 2049152 2053248 9 275 1431 _ _ (363323 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2053248 :
    ThetaLowerSegment 2053248 2057344 (41024720117 / 20000) (205532031837 / 100000) := by
  exact
    packedTile4096 2053248 2057344 9 281 1432 _ _ (363373 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2057344 :
    ThetaLowerSegment 2057344 2061440 (205532031837 / 100000) (205956509609 / 100000) := by
  exact
    packedTile4096 2057344 2061440 9 292 1434 _ _ (1453691 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2061440 :
    ThetaLowerSegment 2061440 2065536 (205956509609 / 100000) (206367960479 / 100000) := by
  exact
    packedTile4096 2061440 2065536 9 283 1435 _ _ (145389 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2065536 :
    ThetaLowerSegment 2065536 2069632 (206367960479 / 100000) (206775105399 / 100000) := by
  exact
    packedTile4096 2065536 2069632 9 280 1437 _ _ (1454089 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2069632 :
    ThetaLowerSegment 2069632 2073728 (206775105399 / 100000) (207188122907 / 100000) := by
  exact
    packedTile4096 2069632 2073728 9 284 1438 _ _ (1454287 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2073728 :
    ThetaLowerSegment 2073728 2077824 (207188122907 / 100000) (207570652199 / 100000) := by
  exact
    packedTile4096 2073728 2077824 9 263 1440 _ _ (363621 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2077824 :
    ThetaLowerSegment 2077824 2081920 (207570652199 / 100000) (207986691251 / 100000) := by
  exact
    packedTile4096 2077824 2081920 9 286 1441 _ _ (727341 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2081920 :
    ThetaLowerSegment 2081920 2086016 (207986691251 / 100000) (208391147613 / 100000) := by
  exact
    packedTile4096 2081920 2086016 9 278 1442 _ _ (1454879 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2086016 :
    ThetaLowerSegment 2086016 2090112 (208391147613 / 100000) (104407287219 / 50000) := by
  exact
    packedTile4096 2086016 2090112 9 291 1444 _ _ (58203 / 4000) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell2090112 :
    ThetaLowerSegment 2090112 2094208 (104407287219 / 50000) (6538098118 / 3125) := by
  exact
    packedTile4096 2090112 2094208 9 278 1445 _ _ (1455271 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2094208 :
    ThetaLowerSegment 2094208 2098304 (6538098118 / 3125) (209613571333 / 100000) := by
  exact
    packedTile4096 2094208 2098304 9 271 1447 _ _ (1455467 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2098304 :
    ThetaLowerSegment 2098304 2102400 (209613571333 / 100000) (210028435003 / 100000) := by
  exact
    packedTile4096 2098304 2102400 9 285 1448 _ _ (727831 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2102400 :
    ThetaLowerSegment 2102400 2106496 (210028435003 / 100000) (210455001397 / 100000) := by
  exact
    packedTile4096 2102400 2106496 9 293 1449 _ _ (727929 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2106496 :
    ThetaLowerSegment 2106496 2110592 (210455001397 / 100000) (42172247981 / 20000) := by
  exact
    packedTile4096 2106496 2110592 9 279 1451 _ _ (364013 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2110592 :
    ThetaLowerSegment 2110592 2114688 (42172247981 / 20000) (8450177053 / 4000) := by
  exact
    packedTile4096 2110592 2114688 9 270 1452 _ _ (728123 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2114688 :
    ThetaLowerSegment 2114688 2118784 (8450177053 / 4000) (42336523937 / 20000) := by
  exact
    packedTile4096 2114688 2118784 9 294 1454 _ _ (36411 / 2500) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell2118784 :
    ThetaLowerSegment 2118784 2122880 (42336523937 / 20000) (212081737401 / 100000) := by
  exact
    packedTile4096 2118784 2122880 9 274 1455 _ _ (728317 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2122880 :
    ThetaLowerSegment 2122880 2126976 (212081737401 / 100000) (106247009721 / 50000) := by
  exact
    packedTile4096 2122880 2126976 9 283 1457 _ _ (1456827 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2126976 :
    ThetaLowerSegment 2126976 2131072 (106247009721 / 50000) (106450992521 / 50000) := by
  exact
    packedTile4096 2126976 2131072 9 280 1458 _ _ (72851 / 5000) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell2131072 :
    ThetaLowerSegment 2131072 2135168 (106450992521 / 50000) (106649901959 / 50000) := by
  exact
    packedTile4096 2131072 2135168 9 273 1459 _ _ (364303 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2135168 :
    ThetaLowerSegment 2135168 2139264 (106649901959 / 50000) (106858310731 / 50000) := by
  exact
    packedTile4096 2135168 2139264 9 286 1461 _ _ (364351 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2139264 :
    ThetaLowerSegment 2139264 2143360 (106858310731 / 50000) (107066018161 / 50000) := by
  exact
    packedTile4096 2139264 2143360 9 285 1462 _ _ (364399 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2143360 :
    ThetaLowerSegment 2143360 2147456 (107066018161 / 50000) (214556252339 / 100000) := by
  exact
    packedTile4096 2143360 2147456 9 291 1464 _ _ (1457787 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2147456 :
    ThetaLowerSegment 2147456 2151552 (214556252339 / 100000) (214955738311 / 100000) := by
  exact
    packedTile4096 2147456 2151552 9 274 1465 _ _ (728989 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2151552 :
    ThetaLowerSegment 2151552 2155648 (214955738311 / 100000) (43074554929 / 20000) := by
  exact
    packedTile4096 2151552 2155648 9 286 1466 _ _ (1458169 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2155648 :
    ThetaLowerSegment 2155648 2159744 (43074554929 / 20000) (43162056469 / 20000) := by
  exact
    packedTile4096 2155648 2159744 9 300 1468 _ _ (1458359 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2159744 :
    ThetaLowerSegment 2159744 2163840 (43162056469 / 20000) (108110067307 / 50000) := by
  exact
    packedTile4096 2159744 2163840 9 281 1469 _ _ (1458549 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2163840 :
    ThetaLowerSegment 2163840 2167936 (108110067307 / 50000) (108298244509 / 50000) := by
  exact
    packedTile4096 2163840 2167936 9 258 1470 _ _ (729369 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2167936 :
    ThetaLowerSegment 2167936 2172032 (108298244509 / 50000) (108505412143 / 50000) := by
  exact
    packedTile4096 2167936 2172032 9 284 1472 _ _ (1458927 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2172032 :
    ThetaLowerSegment 2172032 2176128 (108505412143 / 50000) (108710417941 / 50000) := by
  exact
    packedTile4096 2172032 2176128 9 281 1473 _ _ (364779 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2176128 :
    ThetaLowerSegment 2176128 2180224 (108710417941 / 50000) (4356939053 / 2000) := by
  exact
    packedTile4096 2176128 2180224 9 292 1475 _ _ (182413 / 12500) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2180224 :
    ThetaLowerSegment 2180224 2184320 (4356939053 / 2000) (109119777999 / 50000) := by
  exact
    packedTile4096 2180224 2184320 9 269 1476 _ _ (364873 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2184320 :
    ThetaLowerSegment 2184320 2188416 (109119777999 / 50000) (109324863039 / 50000) := by
  exact
    packedTile4096 2184320 2188416 9 281 1477 _ _ (9123 / 625) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell2188416 :
    ThetaLowerSegment 2188416 2192512 (109324863039 / 50000) (13690973069 / 6250) := by
  exact
    packedTile4096 2188416 2192512 9 278 1479 _ _ (1459867 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2192512 :
    ThetaLowerSegment 2192512 2196608 (13690973069 / 6250) (109735842247 / 50000) := by
  exact
    packedTile4096 2192512 2196608 9 285 1480 _ _ (730027 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2196608 :
    ThetaLowerSegment 2196608 2200704 (109735842247 / 50000) (21984550619 / 10000) := by
  exact
    packedTile4096 2196608 2200704 9 256 1482 _ _ (1460241 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2200704 :
    ThetaLowerSegment 2200704 2204800 (21984550619 / 10000) (220267569593 / 100000) := by
  exact
    packedTile4096 2200704 2204800 9 289 1483 _ _ (1460427 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2204800 :
    ThetaLowerSegment 2204800 2208896 (220267569593 / 100000) (220685304911 / 100000) := by
  exact
    packedTile4096 2204800 2208896 9 286 1484 _ _ (1460613 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2208896 :
    ThetaLowerSegment 2208896 2212992 (220685304911 / 100000) (221106015023 / 100000) := by
  exact
    packedTile4096 2208896 2212992 9 288 1486 _ _ (1460799 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2212992 :
    ThetaLowerSegment 2212992 2217088 (221106015023 / 100000) (221494636767 / 100000) := by
  exact
    packedTile4096 2212992 2217088 9 266 1487 _ _ (182623 / 12500) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2217088 :
    ThetaLowerSegment 2217088 2221184 (221494636767 / 100000) (221874540707 / 100000) := by
  exact
    packedTile4096 2217088 2221184 9 260 1488 _ _ (1461169 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2221184 :
    ThetaLowerSegment 2221184 2225280 (221874540707 / 100000) (222292487951 / 100000) := by
  exact
    packedTile4096 2221184 2225280 9 286 1490 _ _ (730677 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2225280 :
    ThetaLowerSegment 2225280 2229376 (222292487951 / 100000) (222716333971 / 100000) := by
  exact
    packedTile4096 2225280 2229376 9 290 1491 _ _ (730769 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2229376 :
    ThetaLowerSegment 2229376 2233472 (222716333971 / 100000) (223118307521 / 100000) := by
  exact
    packedTile4096 2229376 2233472 9 275 1493 _ _ (730861 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2233472 :
    ThetaLowerSegment 2233472 2237568 (223118307521 / 100000) (27943696187 / 12500) := by
  exact
    packedTile4096 2233472 2237568 9 295 1494 _ _ (292381 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2237568 :
    ThetaLowerSegment 2237568 2241664 (27943696187 / 12500) (27993407213 / 12500) := by
  exact
    packedTile4096 2237568 2241664 9 272 1495 _ _ (1462089 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2241664 :
    ThetaLowerSegment 2241664 2245760 (27993407213 / 12500) (112176884521 / 50000) := by
  exact
    packedTile4096 2241664 2245760 9 278 1497 _ _ (1462271 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2245760 :
    ThetaLowerSegment 2245760 2249856 (112176884521 / 50000) (56188985973 / 25000) := by
  exact
    packedTile4096 2245760 2249856 9 275 1498 _ _ (731227 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2249856 :
    ThetaLowerSegment 2249856 2253952 (56188985973 / 25000) (56289176539 / 25000) := by
  exact
    packedTile4096 2249856 2253952 9 274 1499 _ _ (365659 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2253952 :
    ThetaLowerSegment 2253952 2258048 (56289176539 / 25000) (56397425071 / 25000) := by
  exact
    packedTile4096 2253952 2258048 9 296 1501 _ _ (731409 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2258048 :
    ThetaLowerSegment 2258048 2262144 (56397425071 / 25000) (56500932321 / 25000) := by
  exact
    packedTile4096 2258048 2262144 9 283 1502 _ _ (1463 / 100) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell2262144 :
    ThetaLowerSegment 2262144 2266240 (56500932321 / 25000) (226417809507 / 100000) := by
  exact
    packedTile4096 2262144 2266240 9 283 1504 _ _ (1463181 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2266240 :
    ThetaLowerSegment 2266240 2270336 (226417809507 / 100000) (226846574573 / 100000) := by
  exact
    packedTile4096 2266240 2270336 9 293 1505 _ _ (731681 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2270336 :
    ThetaLowerSegment 2270336 2274432 (226846574573 / 100000) (227278319463 / 100000) := by
  exact
    packedTile4096 2270336 2274432 9 295 1506 _ _ (731771 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2274432 :
    ThetaLowerSegment 2274432 2278528 (227278319463 / 100000) (227688161903 / 100000) := by
  exact
    packedTile4096 2274432 2278528 9 280 1508 _ _ (1463723 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2278528 :
    ThetaLowerSegment 2278528 2282624 (227688161903 / 100000) (45614926459 / 20000) := by
  exact
    packedTile4096 2278528 2282624 9 264 1509 _ _ (1463903 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2282624 :
    ThetaLowerSegment 2282624 2286720 (45614926459 / 20000) (228458221779 / 100000) := by
  exact
    packedTile4096 2282624 2286720 9 262 1510 _ _ (732041 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2286720 :
    ThetaLowerSegment 2286720 2290816 (228458221779 / 100000) (114436303821 / 50000) := by
  exact
    packedTile4096 2286720 2290816 9 283 1512 _ _ (1464261 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2290816 :
    ThetaLowerSegment 2290816 2294912 (114436303821 / 50000) (114640593201 / 50000) := by
  exact
    packedTile4096 2290816 2294912 9 279 1513 _ _ (36611 / 2500) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell2294912 :
    ThetaLowerSegment 2294912 2299008 (114640593201 / 50000) (1435588806 / 625) := by
  exact
    packedTile4096 2294912 2299008 9 282 1514 _ _ (1464619 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2299008 :
    ThetaLowerSegment 2299008 2303104 (1435588806 / 625) (57527552827 / 25000) := by
  exact
    packedTile4096 2299008 2303104 9 284 1516 _ _ (1464797 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2303104 :
    ThetaLowerSegment 2303104 2307200 (57527552827 / 25000) (230510149483 / 100000) := by
  exact
    packedTile4096 2303104 2307200 9 273 1517 _ _ (58599 / 4000) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell2307200 :
    ThetaLowerSegment 2307200 2311296 (230510149483 / 100000) (115468254503 / 50000) := by
  exact
    packedTile4096 2307200 2311296 9 291 1518 _ _ (1465153 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2311296 :
    ThetaLowerSegment 2311296 2315392 (115468254503 / 50000) (57831938029 / 25000) := by
  exact
    packedTile4096 2311296 2315392 9 267 1520 _ _ (146533 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2315392 :
    ThetaLowerSegment 2315392 2319488 (57831938029 / 25000) (11586318501 / 5000) := by
  exact
    packedTile4096 2315392 2319488 9 272 1521 _ _ (1465507 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2319488 :
    ThetaLowerSegment 2319488 2323584 (11586318501 / 5000) (14507723149 / 6250) := by
  exact
    packedTile4096 2319488 2323584 9 271 1522 _ _ (366421 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2323584 :
    ThetaLowerSegment 2323584 2327680 (14507723149 / 6250) (11626407401 / 5000) := by
  exact
    packedTile4096 2323584 2327680 9 276 1524 _ _ (1465861 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2327680 :
    ThetaLowerSegment 2327680 2331776 (11626407401 / 5000) (232922511973 / 100000) := by
  exact
    packedTile4096 2327680 2331776 9 269 1525 _ _ (1466037 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2331776 :
    ThetaLowerSegment 2331776 2335872 (232922511973 / 100000) (233344781317 / 100000) := by
  exact
    packedTile4096 2331776 2335872 9 288 1527 _ _ (1466213 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2335872 :
    ThetaLowerSegment 2335872 2339968 (233344781317 / 100000) (46748434493 / 20000) := by
  exact
    packedTile4096 2335872 2339968 9 271 1528 _ _ (366597 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2339968 :
    ThetaLowerSegment 2339968 2344064 (46748434493 / 20000) (5854003573 / 2500) := by
  exact
    packedTile4096 2339968 2344064 9 285 1529 _ _ (1466563 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2344064 :
    ThetaLowerSegment 2344064 2348160 (5854003573 / 2500) (23454882849 / 10000) := by
  exact
    packedTile4096 2344064 2348160 9 265 1531 _ _ (733369 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2348160 :
    ThetaLowerSegment 2348160 2352256 (23454882849 / 10000) (234961031043 / 100000) := by
  exact
    packedTile4096 2348160 2352256 9 281 1532 _ _ (1466913 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2352256 :
    ThetaLowerSegment 2352256 2356352 (234961031043 / 100000) (235354210359 / 100000) := by
  exact
    packedTile4096 2352256 2356352 9 268 1533 _ _ (1467087 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2356352 :
    ThetaLowerSegment 2356352 2360448 (235354210359 / 100000) (235779716049 / 100000) := by
  exact
    packedTile4096 2356352 2360448 9 290 1535 _ _ (1467261 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2360448 :
    ThetaLowerSegment 2360448 2364544 (235779716049 / 100000) (236199402459 / 100000) := by
  exact
    packedTile4096 2360448 2364544 9 286 1536 _ _ (293487 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2364544 :
    ThetaLowerSegment 2364544 2368640 (236199402459 / 100000) (236617670739 / 100000) := by
  exact
    packedTile4096 2364544 2368640 9 285 1537 _ _ (183451 / 12500) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2368640 :
    ThetaLowerSegment 2368640 2372736 (236617670739 / 100000) (237011036047 / 100000) := by
  exact
    packedTile4096 2368640 2372736 9 268 1539 _ _ (1467781 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2372736 :
    ThetaLowerSegment 2372736 2376832 (237011036047 / 100000) (237414723397 / 100000) := by
  exact
    packedTile4096 2372736 2376832 9 275 1540 _ _ (733977 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2376832 :
    ThetaLowerSegment 2376832 2380928 (237414723397 / 100000) (237821394299 / 100000) := by
  exact
    packedTile4096 2376832 2380928 9 277 1541 _ _ (734063 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2380928 :
    ThetaLowerSegment 2380928 2385024 (237821394299 / 100000) (238235454617 / 100000) := by
  exact
    packedTile4096 2380928 2385024 9 282 1543 _ _ (1468299 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2385024 :
    ThetaLowerSegment 2385024 2389120 (238235454617 / 100000) (238659842447 / 100000) := by
  exact
    packedTile4096 2385024 2389120 9 289 1544 _ _ (146847 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2389120 :
    ThetaLowerSegment 2389120 2393216 (238659842447 / 100000) (239072530849 / 100000) := by
  exact
    packedTile4096 2389120 2393216 9 281 1545 _ _ (734321 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2393216 :
    ThetaLowerSegment 2393216 2397312 (239072530849 / 100000) (59867644793 / 25000) := by
  exact
    packedTile4096 2393216 2397312 9 271 1547 _ _ (1468813 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2397312 :
    ThetaLowerSegment 2397312 2401408 (59867644793 / 25000) (59971575411 / 25000) := by
  exact
    packedTile4096 2397312 2401408 9 283 1548 _ _ (183623 / 12500) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2401408 :
    ThetaLowerSegment 2401408 2405504 (59971575411 / 25000) (60074416261 / 25000) := by
  exact
    packedTile4096 2401408 2405504 9 280 1549 _ _ (293831 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2405504 :
    ThetaLowerSegment 2405504 2409600 (60074416261 / 25000) (24069585239 / 10000) := by
  exact
    packedTile4096 2405504 2409600 9 271 1550 _ _ (734663 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2409600 :
    ThetaLowerSegment 2409600 2413696 (24069585239 / 10000) (120549247147 / 50000) := by
  exact
    packedTile4096 2409600 2413696 9 274 1552 _ _ (183687 / 12500) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2413696 :
    ThetaLowerSegment 2413696 2417792 (120549247147 / 50000) (241514409489 / 100000) := by
  exact
    packedTile4096 2413696 2417792 9 283 1553 _ _ (293933 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2417792 :
    ThetaLowerSegment 2417792 2421888 (241514409489 / 100000) (120965186397 / 50000) := by
  exact
    packedTile4096 2417792 2421888 9 283 1554 _ _ (293967 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2421888 :
    ThetaLowerSegment 2421888 2425984 (120965186397 / 50000) (121165841943 / 50000) := by
  exact
    packedTile4096 2421888 2425984 9 273 1556 _ _ (367501 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2425984 :
    ThetaLowerSegment 2425984 2430080 (121165841943 / 50000) (12137019599 / 5000) := by
  exact
    packedTile4096 2425984 2430080 9 278 1557 _ _ (1470173 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2430080 :
    ThetaLowerSegment 2430080 2434176 (12137019599 / 5000) (1519608652 / 625) := by
  exact
    packedTile4096 2430080 2434176 9 270 1558 _ _ (735171 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2434176 :
    ThetaLowerSegment 2434176 2438272 (1519608652 / 625) (24353295151 / 10000) := by
  exact
    packedTile4096 2434176 2438272 9 269 1560 _ _ (147051 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2438272 :
    ThetaLowerSegment 2438272 2442368 (24353295151 / 10000) (60986920747 / 25000) := by
  exact
    packedTile4096 2438272 2442368 9 282 1561 _ _ (1470679 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2442368 :
    ThetaLowerSegment 2442368 2446464 (60986920747 / 25000) (15273021559 / 6250) := by
  exact
    packedTile4096 2442368 2446464 9 286 1562 _ _ (735423 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2446464 :
    ThetaLowerSegment 2446464 2450560 (15273021559 / 6250) (30596793101 / 12500) := by
  exact
    packedTile4096 2446464 2450560 9 276 1564 _ _ (735507 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2450560 :
    ThetaLowerSegment 2450560 2454656 (30596793101 / 12500) (122600493649 / 50000) := by
  exact
    packedTile4096 2450560 2454656 9 290 1565 _ _ (1471181 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2454656 :
    ThetaLowerSegment 2454656 2458752 (122600493649 / 50000) (122803539673 / 50000) := by
  exact
    packedTile4096 2454656 2458752 9 276 1566 _ _ (367837 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2458752 :
    ThetaLowerSegment 2458752 2462848 (122803539673 / 50000) (15376377911 / 6250) := by
  exact
    packedTile4096 2458752 2462848 9 282 1568 _ _ (294303 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2462848 :
    ThetaLowerSegment 2462848 2466944 (15376377911 / 6250) (246435588937 / 100000) := by
  exact
    packedTile4096 2462848 2466944 9 281 1569 _ _ (1471681 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2466944 :
    ThetaLowerSegment 2466944 2471040 (246435588937 / 100000) (49365420101 / 20000) := by
  exact
    packedTile4096 2466944 2471040 9 266 1570 _ _ (183981 / 12500) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2471040 :
    ThetaLowerSegment 2471040 2475136 (49365420101 / 20000) (123617424053 / 50000) := by
  exact
    packedTile4096 2471040 2475136 9 277 1571 _ _ (1472013 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2475136 :
    ThetaLowerSegment 2475136 2479232 (123617424053 / 50000) (247627919899 / 100000) := by
  exact
    packedTile4096 2475136 2479232 9 267 1573 _ _ (1472179 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2479232 :
    ThetaLowerSegment 2479232 2483328 (247627919899 / 100000) (1984309631 / 800) := by
  exact
    packedTile4096 2479232 2483328 9 279 1574 _ _ (184043 / 12500) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2483328 :
    ThetaLowerSegment 2483328 2487424 (1984309631 / 800) (49692262849 / 20000) := by
  exact
    packedTile4096 2483328 2487424 9 287 1575 _ _ (147251 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2487424 :
    ThetaLowerSegment 2487424 2491520 (49692262849 / 20000) (248872190291 / 100000) := by
  exact
    packedTile4096 2487424 2491520 9 279 1577 _ _ (736337 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2491520 :
    ThetaLowerSegment 2491520 2495616 (248872190291 / 100000) (12463566483 / 5000) := by
  exact
    packedTile4096 2491520 2495616 9 271 1578 _ _ (1472839 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2495616 :
    ThetaLowerSegment 2495616 2499712 (12463566483 / 5000) (249682297497 / 100000) := by
  exact
    packedTile4096 2495616 2499712 9 279 1579 _ _ (1473003 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2499712 :
    ThetaLowerSegment 2499712 2503808 (249682297497 / 100000) (250094784257 / 100000) := by
  exact
    packedTile4096 2499712 2503808 9 280 1581 _ _ (1473167 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2503808 :
    ThetaLowerSegment 2503808 2507904 (250094784257 / 100000) (125252921803 / 50000) := by
  exact
    packedTile4096 2503808 2507904 9 279 1582 _ _ (1473331 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2507904 :
    ThetaLowerSegment 2507904 2512000 (125252921803 / 50000) (125459210963 / 50000) := by
  exact
    packedTile4096 2507904 2512000 9 280 1583 _ _ (736747 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2512000 :
    ThetaLowerSegment 2512000 2516096 (125459210963 / 50000) (62834971957 / 25000) := by
  exact
    packedTile4096 2512000 2516096 9 286 1584 _ _ (1473657 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2516096 :
    ThetaLowerSegment 2516096 2520192 (62834971957 / 25000) (7866392339 / 3125) := by
  exact
    packedTile4096 2516096 2520192 9 261 1586 _ _ (73691 / 5000) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell2520192 :
    ThetaLowerSegment 2520192 2524288 (7866392339 / 3125) (126076004959 / 50000) := by
  exact
    packedTile4096 2520192 2524288 9 290 1587 _ _ (1473983 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2524288 :
    ThetaLowerSegment 2524288 2528384 (126076004959 / 50000) (252554451503 / 100000) := by
  exact
    packedTile4096 2524288 2528384 9 273 1588 _ _ (294829 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2528384 :
    ThetaLowerSegment 2528384 2532480 (252554451503 / 100000) (252998218211 / 100000) := by
  exact
    packedTile4096 2528384 2532480 9 301 1590 _ _ (368577 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2532480 :
    ThetaLowerSegment 2532480 2536576 (252998218211 / 100000) (253387478027 / 100000) := by
  exact
    packedTile4096 2532480 2536576 9 264 1591 _ _ (1474469 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2536576 :
    ThetaLowerSegment 2536576 2540672 (253387478027 / 100000) (25379005229 / 10000) := by
  exact
    packedTile4096 2536576 2540672 9 273 1592 _ _ (1474631 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2540672 :
    ThetaLowerSegment 2540672 2544768 (25379005229 / 10000) (127096335253 / 50000) := by
  exact
    packedTile4096 2540672 2544768 9 273 1593 _ _ (184349 / 12500) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2544768 :
    ThetaLowerSegment 2544768 2548864 (127096335253 / 50000) (1591202394 / 625) := by
  exact
    packedTile4096 2544768 2548864 9 271 1595 _ _ (737477 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2548864 :
    ThetaLowerSegment 2548864 2552960 (1591202394 / 625) (127501969923 / 50000) := by
  exact
    packedTile4096 2548864 2552960 9 279 1596 _ _ (737557 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2552960 :
    ThetaLowerSegment 2552960 2557056 (127501969923 / 50000) (127705557873 / 50000) := by
  exact
    packedTile4096 2552960 2557056 9 276 1597 _ _ (59011 / 4000) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell2557056 :
    ThetaLowerSegment 2557056 2561152 (127705557873 / 50000) (7994599638 / 3125) := by
  exact
    packedTile4096 2557056 2561152 9 282 1599 _ _ (295087 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2561152 :
    ThetaLowerSegment 2561152 2565248 (7994599638 / 3125) (256238879421 / 100000) := by
  exact
    packedTile4096 2561152 2565248 9 279 1600 _ _ (295119 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2565248 :
    ThetaLowerSegment 2565248 2569344 (256238879421 / 100000) (64161915889 / 25000) := by
  exact
    packedTile4096 2565248 2569344 9 277 1601 _ _ (295151 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2569344 :
    ThetaLowerSegment 2569344 2573440 (64161915889 / 25000) (257059443841 / 100000) := by
  exact
    packedTile4096 2569344 2573440 9 279 1602 _ _ (295183 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2573440 :
    ThetaLowerSegment 2573440 2577536 (257059443841 / 100000) (257486029227 / 100000) := by
  exact
    packedTile4096 2573440 2577536 9 289 1604 _ _ (738037 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2577536 :
    ThetaLowerSegment 2577536 2581632 (257486029227 / 100000) (257914136797 / 100000) := by
  exact
    packedTile4096 2577536 2581632 9 290 1605 _ _ (1476233 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2581632 :
    ThetaLowerSegment 2581632 2585728 (257914136797 / 100000) (258327526557 / 100000) := by
  exact
    packedTile4096 2581632 2585728 9 280 1606 _ _ (184549 / 12500) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2585728 :
    ThetaLowerSegment 2585728 2589824 (258327526557 / 100000) (258748343307 / 100000) := by
  exact
    packedTile4096 2585728 2589824 9 285 1608 _ _ (29531 / 2000) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell2589824 :
    ThetaLowerSegment 2589824 2593920 (258748343307 / 100000) (51827048213 / 20000) := by
  exact
    packedTile4096 2589824 2593920 9 262 1609 _ _ (1476709 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2593920 :
    ThetaLowerSegment 2593920 2598016 (51827048213 / 20000) (64890513907 / 25000) := by
  exact
    packedTile4096 2593920 2598016 9 289 1610 _ _ (1476867 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2598016 :
    ThetaLowerSegment 2598016 2602112 (64890513907 / 25000) (64989843771 / 25000) := by
  exact
    packedTile4096 2598016 2602112 9 269 1611 _ _ (46157 / 3125) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell2602112 :
    ThetaLowerSegment 2602112 2606208 (64989843771 / 25000) (13017762993 / 5000) := by
  exact
    packedTile4096 2602112 2606208 9 268 1613 _ _ (738591 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2606208 :
    ThetaLowerSegment 2606208 2610304 (13017762993 / 5000) (32593898339 / 12500) := by
  exact
    packedTile4096 2606208 2610304 9 268 1614 _ _ (1477339 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2610304 :
    ThetaLowerSegment 2610304 2614400 (32593898339 / 12500) (8161725877 / 3125) := by
  exact
    packedTile4096 2610304 2614400 9 287 1615 _ _ (184687 / 12500) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2614400 :
    ThetaLowerSegment 2614400 2618496 (8161725877 / 3125) (261593403863 / 100000) := by
  exact
    packedTile4096 2614400 2618496 9 283 1616 _ _ (1477653 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2618496 :
    ThetaLowerSegment 2618496 2622592 (261593403863 / 100000) (261986501323 / 100000) := by
  exact
    packedTile4096 2618496 2622592 9 266 1618 _ _ (147781 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2622592 :
    ThetaLowerSegment 2622592 2626688 (261986501323 / 100000) (10495540323 / 4000) := by
  exact
    packedTile4096 2622592 2626688 9 272 1619 _ _ (738983 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2626688 :
    ThetaLowerSegment 2626688 2630784 (10495540323 / 4000) (52560476447 / 20000) := by
  exact
    packedTile4096 2626688 2630784 9 280 1620 _ _ (739061 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2630784 :
    ThetaLowerSegment 2630784 2634880 (52560476447 / 20000) (263239952523 / 100000) := by
  exact
    packedTile4096 2630784 2634880 9 296 1621 _ _ (739139 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2634880 :
    ThetaLowerSegment 2634880 2638976 (263239952523 / 100000) (16476613971 / 6250) := by
  exact
    packedTile4096 2634880 2638976 9 261 1623 _ _ (1478433 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2638976 :
    ThetaLowerSegment 2638976 2643072 (16476613971 / 6250) (264038349867 / 100000) := by
  exact
    packedTile4096 2638976 2643072 9 279 1624 _ _ (1478589 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2643072 :
    ThetaLowerSegment 2643072 2647168 (264038349867 / 100000) (264464228139 / 100000) := by
  exact
    packedTile4096 2643072 2647168 9 288 1625 _ _ (184843 / 12500) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2647168 :
    ThetaLowerSegment 2647168 2651264 (264464228139 / 100000) (264872404263 / 100000) := by
  exact
    packedTile4096 2647168 2651264 9 276 1627 _ _ (1478899 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2651264 :
    ThetaLowerSegment 2651264 2655360 (264872404263 / 100000) (265286539103 / 100000) := by
  exact
    packedTile4096 2651264 2655360 9 280 1628 _ _ (1479053 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2655360 :
    ThetaLowerSegment 2655360 2659456 (265286539103 / 100000) (265725863879 / 100000) := by
  exact
    packedTile4096 2655360 2659456 9 297 1629 _ _ (184901 / 12500) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2659456 :
    ThetaLowerSegment 2659456 2663552 (265725863879 / 100000) (266111977361 / 100000) := by
  exact
    packedTile4096 2659456 2663552 9 261 1630 _ _ (739681 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2663552 :
    ThetaLowerSegment 2663552 2667648 (266111977361 / 100000) (266529200873 / 100000) := by
  exact
    packedTile4096 2663552 2667648 9 282 1632 _ _ (369879 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2667648 :
    ThetaLowerSegment 2667648 2671744 (266529200873 / 100000) (133454737903 / 50000) := by
  exact
    packedTile4096 2667648 2671744 9 257 1633 _ _ (1479669 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2671744 :
    ThetaLowerSegment 2671744 2675840 (133454737903 / 50000) (1336604333 / 500) := by
  exact
    packedTile4096 2671744 2675840 9 278 1634 _ _ (1479823 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2675840 :
    ThetaLowerSegment 2675840 2679936 (1336604333 / 500) (16733176247 / 6250) := by
  exact
    packedTile4096 2675840 2679936 9 277 1635 _ _ (184997 / 12500) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2679936 :
    ThetaLowerSegment 2679936 2684032 (16733176247 / 6250) (268137855427 / 100000) := by
  exact
    packedTile4096 2679936 2684032 9 275 1637 _ _ (1480129 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2684032 :
    ThetaLowerSegment 2684032 2688128 (268137855427 / 100000) (53710170821 / 20000) := by
  exact
    packedTile4096 2684032 2688128 9 279 1638 _ _ (740141 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2688128 :
    ThetaLowerSegment 2688128 2692224 (53710170821 / 20000) (268971297361 / 100000) := by
  exact
    packedTile4096 2688128 2692224 9 284 1639 _ _ (740217 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2692224 :
    ThetaLowerSegment 2692224 2696320 (268971297361 / 100000) (53878356757 / 20000) := by
  exact
    packedTile4096 2692224 2696320 9 284 1640 _ _ (740293 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2696320 :
    ThetaLowerSegment 2696320 2700416 (53878356757 / 20000) (10792255617 / 4000) := by
  exact
    packedTile4096 2696320 2700416 9 280 1642 _ _ (740369 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2700416 :
    ThetaLowerSegment 2700416 2704512 (10792255617 / 4000) (54039172899 / 20000) := by
  exact
    packedTile4096 2700416 2704512 9 263 1643 _ _ (148089 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2704512 :
    ThetaLowerSegment 2704512 2708608 (54039172899 / 20000) (270628328759 / 100000) := by
  exact
    packedTile4096 2704512 2708608 9 292 1644 _ _ (740521 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2708608 :
    ThetaLowerSegment 2708608 2712704 (270628328759 / 100000) (271043062799 / 100000) := by
  exact
    packedTile4096 2708608 2712704 9 280 1645 _ _ (1481193 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2712704 :
    ThetaLowerSegment 2712704 2716800 (271043062799 / 100000) (271453395087 / 100000) := by
  exact
    packedTile4096 2712704 2716800 9 277 1647 _ _ (46292 / 3125) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell2716800 :
    ThetaLowerSegment 2716800 2720896 (271453395087 / 100000) (271877102657 / 100000) := by
  exact
    packedTile4096 2716800 2720896 9 286 1648 _ _ (296299 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2720896 :
    ThetaLowerSegment 2720896 2724992 (271877102657 / 100000) (272275665431 / 100000) := by
  exact
    packedTile4096 2720896 2724992 9 269 1649 _ _ (740823 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2724992 :
    ThetaLowerSegment 2724992 2729088 (272275665431 / 100000) (272657968799 / 100000) := by
  exact
    packedTile4096 2724992 2729088 9 258 1650 _ _ (370449 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2729088 :
    ThetaLowerSegment 2729088 2733184 (272657968799 / 100000) (273075877571 / 100000) := by
  exact
    packedTile4096 2729088 2733184 9 282 1651 _ _ (740973 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2733184 :
    ThetaLowerSegment 2733184 2737280 (273075877571 / 100000) (273453812051 / 100000) := by
  exact
    packedTile4096 2733184 2737280 9 255 1653 _ _ (92631 / 6250) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell2737280 :
    ThetaLowerSegment 2737280 2741376 (273453812051 / 100000) (273871805423 / 100000) := by
  exact
    packedTile4096 2737280 2741376 9 282 1654 _ _ (741123 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2741376 :
    ThetaLowerSegment 2741376 2745472 (273871805423 / 100000) (274286876303 / 100000) := by
  exact
    packedTile4096 2741376 2745472 9 280 1655 _ _ (370599 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2745472 :
    ThetaLowerSegment 2745472 2749568 (274286876303 / 100000) (137344322999 / 50000) := by
  exact
    packedTile4096 2745472 2749568 9 271 1656 _ _ (296509 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2749568 :
    ThetaLowerSegment 2749568 2753664 (137344322999 / 50000) (137545969383 / 50000) := by
  exact
    packedTile4096 2749568 2753664 9 272 1658 _ _ (741347 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2753664 :
    ThetaLowerSegment 2753664 2757760 (137545969383 / 50000) (275493789219 / 100000) := by
  exact
    packedTile4096 2753664 2757760 9 271 1659 _ _ (1482843 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2757760 :
    ThetaLowerSegment 2757760 2761856 (275493789219 / 100000) (137958220827 / 50000) := by
  exact
    packedTile4096 2757760 2761856 9 285 1660 _ _ (1482991 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2761856 :
    ThetaLowerSegment 2761856 2765952 (137958220827 / 50000) (138165860427 / 50000) := by
  exact
    packedTile4096 2761856 2765952 9 280 1661 _ _ (74157 / 5000) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell2765952 :
    ThetaLowerSegment 2765952 2770048 (138165860427 / 50000) (138368329239 / 50000) := by
  exact
    packedTile4096 2765952 2770048 9 273 1663 _ _ (185411 / 12500) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2770048 :
    ThetaLowerSegment 2770048 2774144 (138368329239 / 50000) (138574526843 / 50000) := by
  exact
    packedTile4096 2770048 2774144 9 278 1664 _ _ (370859 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2774144 :
    ThetaLowerSegment 2774144 2778240 (138574526843 / 50000) (138778519643 / 50000) := by
  exact
    packedTile4096 2774144 2778240 9 275 1665 _ _ (46362 / 3125) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell2778240 :
    ThetaLowerSegment 2778240 2782336 (138778519643 / 50000) (11118246517 / 4000) := by
  exact
    packedTile4096 2778240 2782336 9 269 1666 _ _ (1483731 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2782336 :
    ThetaLowerSegment 2782336 2786432 (11118246517 / 4000) (278374616803 / 100000) := by
  exact
    packedTile4096 2782336 2786432 9 282 1668 _ _ (1483879 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2786432 :
    ThetaLowerSegment 2786432 2790528 (278374616803 / 100000) (278760463563 / 100000) := by
  exact
    packedTile4096 2786432 2790528 9 260 1669 _ _ (742013 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2790528 :
    ThetaLowerSegment 2790528 2794624 (278760463563 / 100000) (279176032003 / 100000) := by
  exact
    packedTile4096 2790528 2794624 9 280 1670 _ _ (1484173 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2794624 :
    ThetaLowerSegment 2794624 2798720 (279176032003 / 100000) (34946543147 / 12500) := by
  exact
    packedTile4096 2794624 2798720 9 267 1671 _ _ (1484319 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2798720 :
    ThetaLowerSegment 2798720 2802816 (34946543147 / 12500) (139994740061 / 50000) := by
  exact
    packedTile4096 2798720 2802816 9 281 1672 _ _ (742233 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2802816 :
    ThetaLowerSegment 2802816 2806912 (139994740061 / 50000) (140214462637 / 50000) := by
  exact
    packedTile4096 2802816 2806912 9 296 1674 _ _ (371153 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2806912 :
    ThetaLowerSegment 2806912 2811008 (140214462637 / 50000) (35106510163 / 12500) := by
  exact
    packedTile4096 2806912 2811008 9 285 1675 _ _ (742379 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2811008 :
    ThetaLowerSegment 2811008 2815104 (35106510163 / 12500) (35160709159 / 12500) := by
  exact
    packedTile4096 2811008 2815104 9 292 1676 _ _ (185613 / 12500) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2815104 :
    ThetaLowerSegment 2815104 2819200 (35160709159 / 12500) (140846288349 / 50000) := by
  exact
    packedTile4096 2815104 2819200 9 274 1677 _ _ (1485049 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2819200 :
    ThetaLowerSegment 2819200 2823296 (140846288349 / 50000) (17632705203 / 6250) := by
  exact
    packedTile4096 2819200 2823296 9 290 1679 _ _ (297039 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2823296 :
    ThetaLowerSegment 2823296 2827392 (17632705203 / 6250) (70626996577 / 25000) := by
  exact
    packedTile4096 2823296 2827392 9 259 1680 _ _ (74267 / 5000) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell2827392 :
    ThetaLowerSegment 2827392 2831488 (70626996577 / 25000) (35364747521 / 12500) := by
  exact
    packedTile4096 2827392 2831488 9 276 1681 _ _ (297097 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2831488 :
    ThetaLowerSegment 2831488 2835584 (35364747521 / 12500) (141681091769 / 50000) := by
  exact
    packedTile4096 2831488 2835584 9 299 1682 _ _ (148563 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2835584 :
    ThetaLowerSegment 2835584 2839680 (141681091769 / 50000) (17736230377 / 6250) := by
  exact
    packedTile4096 2835584 2839680 9 281 1683 _ _ (742887 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2839680 :
    ThetaLowerSegment 2839680 2843776 (17736230377 / 6250) (284194257433 / 100000) := by
  exact
    packedTile4096 2839680 2843776 9 279 1685 _ _ (1485919 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2843776 :
    ThetaLowerSegment 2843776 2847872 (284194257433 / 100000) (8893377004 / 3125) := by
  exact
    packedTile4096 2843776 2847872 9 265 1686 _ _ (1486063 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2847872 :
    ThetaLowerSegment 2847872 2851968 (8893377004 / 3125) (71252536729 / 25000) := by
  exact
    packedTile4096 2847872 2851968 9 284 1687 _ _ (1486207 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2851968 :
    ThetaLowerSegment 2851968 2856064 (71252536729 / 25000) (142707960233 / 50000) := by
  exact
    packedTile4096 2851968 2856064 9 273 1688 _ _ (29727 / 2000) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell2856064 :
    ThetaLowerSegment 2856064 2860160 (142707960233 / 50000) (142901204453 / 50000) := by
  exact
    packedTile4096 2856064 2860160 9 260 1689 _ _ (743247 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2860160 :
    ThetaLowerSegment 2860160 2864256 (142901204453 / 50000) (35776961749 / 12500) := by
  exact
    packedTile4096 2860160 2864256 9 278 1691 _ _ (1486637 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2864256 :
    ThetaLowerSegment 2864256 2868352 (35776961749 / 12500) (71660599963 / 25000) := by
  exact
    packedTile4096 2864256 2868352 9 287 1692 _ _ (74339 / 5000) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell2868352 :
    ThetaLowerSegment 2868352 2872448 (71660599963 / 25000) (14351152607 / 5000) := by
  exact
    packedTile4096 2868352 2872448 9 256 1693 _ _ (1486923 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2872448 :
    ThetaLowerSegment 2872448 2876544 (14351152607 / 5000) (143711536447 / 50000) := by
  exact
    packedTile4096 2872448 2876544 9 269 1694 _ _ (743533 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2876544 :
    ThetaLowerSegment 2876544 2880640 (143711536447 / 50000) (35977333811 / 12500) := by
  exact
    packedTile4096 2876544 2880640 9 266 1696 _ _ (1487209 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2880640 :
    ThetaLowerSegment 2880640 2884736 (35977333811 / 12500) (28823810347 / 10000) := by
  exact
    packedTile4096 2880640 2884736 9 282 1697 _ _ (1487351 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2884736 :
    ThetaLowerSegment 2884736 2888832 (28823810347 / 10000) (57729432809 / 20000) := by
  exact
    packedTile4096 2884736 2888832 9 275 1698 _ _ (1487493 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2888832 :
    ThetaLowerSegment 2888832 2892928 (57729432809 / 20000) (57808574991 / 20000) := by
  exact
    packedTile4096 2888832 2892928 9 266 1699 _ _ (297527 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2892928 :
    ThetaLowerSegment 2892928 2897024 (57808574991 / 20000) (289456476683 / 100000) := by
  exact
    packedTile4096 2892928 2897024 9 278 1700 _ _ (46493 / 3125) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell2897024 :
    ThetaLowerSegment 2897024 2901120 (289456476683 / 100000) (289865654133 / 100000) := by
  exact
    packedTile4096 2897024 2901120 9 275 1702 _ _ (743959 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2901120 :
    ThetaLowerSegment 2901120 2905216 (289865654133 / 100000) (290273382299 / 100000) := by
  exact
    packedTile4096 2901120 2905216 9 274 1703 _ _ (1488059 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2905216 :
    ThetaLowerSegment 2905216 2909312 (290273382299 / 100000) (290691566499 / 100000) := by
  exact
    packedTile4096 2905216 2909312 9 281 1704 _ _ (7441 / 500) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell2909312 :
    ThetaLowerSegment 2909312 2913408 (290691566499 / 100000) (291093418569 / 100000) := by
  exact
    packedTile4096 2909312 2913408 9 270 1705 _ _ (1488341 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2913408 :
    ThetaLowerSegment 2913408 2917504 (291093418569 / 100000) (291490843263 / 100000) := by
  exact
    packedTile4096 2913408 2917504 9 267 1706 _ _ (744241 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2917504 :
    ThetaLowerSegment 2917504 2921600 (291490843263 / 100000) (291913611911 / 100000) := by
  exact
    packedTile4096 2917504 2921600 9 284 1708 _ _ (744311 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2921600 :
    ThetaLowerSegment 2921600 2925696 (291913611911 / 100000) (11693099521 / 4000) := by
  exact
    packedTile4096 2921600 2925696 9 278 1709 _ _ (1488763 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2925696 :
    ThetaLowerSegment 2925696 2929792 (11693099521 / 4000) (292726514029 / 100000) := by
  exact
    packedTile4096 2925696 2929792 9 268 1710 _ _ (1488903 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2929792 :
    ThetaLowerSegment 2929792 2933888 (292726514029 / 100000) (293125577553 / 100000) := by
  exact
    packedTile4096 2929792 2933888 9 268 1711 _ _ (1489043 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2933888 :
    ThetaLowerSegment 2933888 2937984 (293125577553 / 100000) (58710296721 / 20000) := by
  exact
    packedTile4096 2933888 2937984 9 286 1712 _ _ (744591 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2937984 :
    ThetaLowerSegment 2937984 2942080 (58710296721 / 20000) (293952111223 / 100000) := by
  exact
    packedTile4096 2937984 2942080 9 269 1714 _ _ (744661 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2942080 :
    ThetaLowerSegment 2942080 2946176 (293952111223 / 100000) (73586704597 / 25000) := by
  exact
    packedTile4096 2942080 2946176 9 265 1715 _ _ (1489461 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2946176 :
    ThetaLowerSegment 2946176 2950272 (73586704597 / 25000) (73689114597 / 25000) := by
  exact
    packedTile4096 2946176 2950272 9 275 1716 _ _ (1862 / 125) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell2950272 :
    ThetaLowerSegment 2950272 2954368 (73689114597 / 25000) (295160177657 / 100000) := by
  exact
    packedTile4096 2950272 2954368 9 271 1717 _ _ (1489739 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2954368 :
    ThetaLowerSegment 2954368 2958464 (295160177657 / 100000) (59109807163 / 20000) := by
  exact
    packedTile4096 2954368 2958464 9 261 1718 _ _ (744939 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2958464 :
    ThetaLowerSegment 2958464 2962560 (59109807163 / 20000) (147988335347 / 50000) := by
  exact
    packedTile4096 2958464 2962560 9 287 1720 _ _ (1490017 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2962560 :
    ThetaLowerSegment 2962560 2966656 (147988335347 / 50000) (296383483009 / 100000) := by
  exact
    packedTile4096 2962560 2966656 9 273 1721 _ _ (298031 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2966656 :
    ThetaLowerSegment 2966656 2970752 (296383483009 / 100000) (296812687393 / 100000) := by
  exact
    packedTile4096 2966656 2970752 9 288 1722 _ _ (1490293 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2970752 :
    ThetaLowerSegment 2970752 2974848 (296812687393 / 100000) (59440636063 / 20000) := by
  exact
    packedTile4096 2970752 2974848 9 262 1723 _ _ (1490431 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2974848 :
    ThetaLowerSegment 2974848 2978944 (59440636063 / 20000) (18600258961 / 6250) := by
  exact
    packedTile4096 2974848 2978944 9 269 1724 _ _ (1490569 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2978944 :
    ThetaLowerSegment 2978944 2983040 (18600258961 / 6250) (29803495741 / 10000) := by
  exact
    packedTile4096 2978944 2983040 9 289 1725 _ _ (745353 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2983040 :
    ThetaLowerSegment 2983040 2987136 (29803495741 / 10000) (149230669397 / 50000) := by
  exact
    packedTile4096 2983040 2987136 9 286 1727 _ _ (372711 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2987136 :
    ThetaLowerSegment 2987136 2991232 (149230669397 / 50000) (29884302993 / 10000) := by
  exact
    packedTile4096 2987136 2991232 9 256 1728 _ _ (1490981 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2991232 :
    ThetaLowerSegment 2991232 2995328 (29884302993 / 10000) (18703504351 / 6250) := by
  exact
    packedTile4096 2991232 2995328 9 277 1729 _ _ (745559 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2995328 :
    ThetaLowerSegment 2995328 2999424 (18703504351 / 6250) (149841284273 / 50000) := by
  exact
    packedTile4096 2995328 2999424 9 286 1730 _ _ (298251 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell2999424 :
    ThetaLowerSegment 2999424 3003520 (149841284273 / 50000) (150050824849 / 50000) := by
  exact
    packedTile4096 2999424 3003520 9 281 1731 _ _ (46606 / 3125) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell3003520 :
    ThetaLowerSegment 3003520 3007616 (150050824849 / 50000) (150252181129 / 50000) := by
  exact
    packedTile4096 3003520 3007616 9 270 1733 _ _ (186441 / 12500) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3007616 :
    ThetaLowerSegment 3007616 3011712 (150252181129 / 50000) (150460268257 / 50000) := by
  exact
    packedTile4096 3007616 3011712 9 279 1734 _ _ (93229 / 6250) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell3011712 :
    ThetaLowerSegment 3011712 3015808 (150460268257 / 50000) (150662407157 / 50000) := by
  exact
    packedTile4096 3011712 3015808 9 271 1735 _ _ (7459 / 500) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell3015808 :
    ThetaLowerSegment 3015808 3019904 (150662407157 / 50000) (150857850773 / 50000) := by
  exact
    packedTile4096 3015808 3019904 9 262 1736 _ _ (46623 / 3125) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell3019904 :
    ThetaLowerSegment 3019904 3024000 (150857850773 / 50000) (30212154513 / 10000) := by
  exact
    packedTile4096 3019904 3024000 9 272 1737 _ _ (186509 / 12500) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3024000 :
    ThetaLowerSegment 3024000 3028096 (30212154513 / 10000) (151266697269 / 50000) := by
  exact
    packedTile4096 3024000 3028096 9 276 1738 _ _ (93263 / 6250) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell3028096 :
    ThetaLowerSegment 3028096 3032192 (151266697269 / 50000) (151466671231 / 50000) := by
  exact
    packedTile4096 3028096 3032192 9 268 1740 _ _ (1492343 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3032192 :
    ThetaLowerSegment 3032192 3036288 (151466671231 / 50000) (30333034161 / 10000) := by
  exact
    packedTile4096 3032192 3036288 9 266 1741 _ _ (746239 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3036288 :
    ThetaLowerSegment 3036288 3040384 (30333034161 / 10000) (303734839733 / 100000) := by
  exact
    packedTile4096 3036288 3040384 9 271 1742 _ _ (1492613 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3040384 :
    ThetaLowerSegment 3040384 3044480 (303734839733 / 100000) (304157287417 / 100000) := by
  exact
    packedTile4096 3040384 3044480 9 283 1743 _ _ (373187 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3044480 :
    ThetaLowerSegment 3044480 3048576 (304157287417 / 100000) (76138225353 / 25000) := by
  exact
    packedTile4096 3044480 3048576 9 265 1744 _ _ (1492883 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3048576 :
    ThetaLowerSegment 3048576 3052672 (76138225353 / 25000) (60990904597 / 20000) := by
  exact
    packedTile4096 3048576 3052672 9 269 1746 _ _ (1493017 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3052672 :
    ThetaLowerSegment 3052672 3056768 (60990904597 / 20000) (305360660057 / 100000) := by
  exact
    packedTile4096 3052672 3056768 9 272 1747 _ _ (1493151 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3056768 :
    ThetaLowerSegment 3056768 3060864 (305360660057 / 100000) (305769820147 / 100000) := by
  exact
    packedTile4096 3056768 3060864 9 274 1748 _ _ (298657 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3060864 :
    ThetaLowerSegment 3060864 3064960 (305769820147 / 100000) (30615362883 / 10000) := by
  exact
    packedTile4096 3060864 3064960 9 257 1749 _ _ (1493419 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3064960 :
    ThetaLowerSegment 3064960 3069056 (30615362883 / 10000) (306570330117 / 100000) := by
  exact
    packedTile4096 3064960 3069056 9 279 1750 _ _ (1493553 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3069056 :
    ThetaLowerSegment 3069056 3073152 (306570330117 / 100000) (9593625966 / 3125) := by
  exact
    packedTile4096 3069056 3073152 9 285 1751 _ _ (1493687 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3073152 :
    ThetaLowerSegment 3073152 3077248 (9593625966 / 3125) (76856189313 / 25000) := by
  exact
    packedTile4096 3073152 3077248 9 287 1753 _ _ (74691 / 5000) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell3077248 :
    ThetaLowerSegment 3077248 3081344 (76856189313 / 25000) (9620282497 / 3125) := by
  exact
    packedTile4096 3077248 3081344 9 284 1754 _ _ (1493953 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3081344 :
    ThetaLowerSegment 3081344 3085440 (9620282497 / 3125) (154123980433 / 50000) := by
  exact
    packedTile4096 3081344 3085440 9 267 1755 _ _ (747043 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3085440 :
    ThetaLowerSegment 3085440 3089536 (154123980433 / 50000) (61736555719 / 20000) := by
  exact
    packedTile4096 3085440 3089536 9 291 1756 _ _ (1494219 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3089536 :
    ThetaLowerSegment 3089536 3093632 (61736555719 / 20000) (309099702803 / 100000) := by
  exact
    packedTile4096 3089536 3093632 9 279 1757 _ _ (93397 / 6250) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell3093632 :
    ThetaLowerSegment 3093632 3097728 (309099702803 / 100000) (309497235547 / 100000) := by
  exact
    packedTile4096 3093632 3097728 9 266 1758 _ _ (373621 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3097728 :
    ThetaLowerSegment 3097728 3101824 (309497235547 / 100000) (309866405699 / 100000) := by
  exact
    packedTile4096 3097728 3101824 9 247 1760 _ _ (186827 / 12500) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3101824 :
    ThetaLowerSegment 3101824 3105920 (309866405699 / 100000) (155150688829 / 50000) := by
  exact
    packedTile4096 3101824 3105920 9 291 1761 _ _ (1494749 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3105920 :
    ThetaLowerSegment 3105920 3110016 (155150688829 / 50000) (155359972169 / 50000) := by
  exact
    packedTile4096 3105920 3110016 9 280 1762 _ _ (1494881 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3110016 :
    ThetaLowerSegment 3110016 3114112 (155359972169 / 50000) (155560303777 / 50000) := by
  exact
    packedTile4096 3110016 3114112 9 268 1763 _ _ (373753 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3114112 :
    ThetaLowerSegment 3114112 3118208 (155560303777 / 50000) (155771119081 / 50000) := by
  exact
    packedTile4096 3114112 3118208 9 282 1764 _ _ (186893 / 12500) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3118208 :
    ThetaLowerSegment 3118208 3122304 (155771119081 / 50000) (311959419887 / 100000) := by
  exact
    packedTile4096 3118208 3122304 9 279 1765 _ _ (59811 / 4000) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell3122304 :
    ThetaLowerSegment 3122304 3126400 (311959419887 / 100000) (78089673389 / 25000) := by
  exact
    packedTile4096 3122304 3126400 9 267 1767 _ _ (1495407 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3126400 :
    ThetaLowerSegment 3126400 3130496 (78089673389 / 25000) (39097554409 / 12500) := by
  exact
    packedTile4096 3126400 3130496 9 282 1768 _ _ (747769 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3130496 :
    ThetaLowerSegment 3130496 3134592 (39097554409 / 12500) (313188752909 / 100000) := by
  exact
    packedTile4096 3130496 3134592 9 273 1769 _ _ (1495669 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3134592 :
    ThetaLowerSegment 3134592 3138688 (313188752909 / 100000) (9799348639 / 3125) := by
  exact
    packedTile4096 3134592 3138688 9 261 1770 _ _ (1495799 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3138688 :
    ThetaLowerSegment 3138688 3142784 (9799348639 / 3125) (9812064044 / 3125) := by
  exact
    packedTile4096 3138688 3142784 9 272 1771 _ _ (149593 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3142784 :
    ThetaLowerSegment 3142784 3146880 (9812064044 / 3125) (39299496231 / 12500) := by
  exact
    packedTile4096 3142784 3146880 9 274 1772 _ _ (74803 / 5000) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell3146880 :
    ThetaLowerSegment 3146880 3150976 (39299496231 / 12500) (78702229641 / 25000) := by
  exact
    packedTile4096 3146880 3150976 9 276 1773 _ _ (1496191 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3150976 :
    ThetaLowerSegment 3150976 3155072 (78702229641 / 25000) (315238362691 / 100000) := by
  exact
    packedTile4096 3150976 3155072 9 287 1775 _ _ (1496321 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3155072 :
    ThetaLowerSegment 3155072 3159168 (315238362691 / 100000) (315636418657 / 100000) := by
  exact
    packedTile4096 3155072 3159168 9 266 1776 _ _ (1496451 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3159168 :
    ThetaLowerSegment 3159168 3163264 (315636418657 / 100000) (316021039717 / 100000) := by
  exact
    packedTile4096 3159168 3163264 9 257 1777 _ _ (74829 / 5000) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell3163264 :
    ThetaLowerSegment 3163264 3167360 (316021039717 / 100000) (316470052717 / 100000) := by
  exact
    packedTile4096 3163264 3167360 9 300 1778 _ _ (149671 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3167360 :
    ThetaLowerSegment 3167360 3171456 (316470052717 / 100000) (31686970873 / 10000) := by
  exact
    packedTile4096 3167360 3171456 9 267 1779 _ _ (1496839 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3171456 :
    ThetaLowerSegment 3171456 3175552 (31686970873 / 10000) (158641436087 / 50000) := by
  exact
    packedTile4096 3171456 3175552 9 276 1780 _ _ (1496969 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3175552 :
    ThetaLowerSegment 3175552 3179648 (158641436087 / 50000) (158840550121 / 50000) := by
  exact
    packedTile4096 3175552 3179648 9 266 1782 _ _ (748549 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3179648 :
    ThetaLowerSegment 3179648 3183744 (158840550121 / 50000) (31810631271 / 10000) := by
  exact
    packedTile4096 3179648 3183744 9 284 1783 _ _ (1497227 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3183744 :
    ThetaLowerSegment 3183744 3187840 (31810631271 / 10000) (101924829 / 32) := by
  exact
    packedTile4096 3183744 3187840 9 273 1784 _ _ (299471 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3187840 :
    ThetaLowerSegment 3187840 3191936 (101924829 / 32) (318938878597 / 100000) := by
  exact
    packedTile4096 3187840 3191936 9 283 1785 _ _ (374371 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3191936 :
    ThetaLowerSegment 3191936 3196032 (318938878597 / 100000) (319346229061 / 100000) := by
  exact
    packedTile4096 3191936 3196032 9 272 1786 _ _ (374403 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3196032 :
    ThetaLowerSegment 3196032 3200128 (319346229061 / 100000) (159886542623 / 50000) := by
  exact
    packedTile4096 3196032 3200128 9 285 1787 _ _ (1497741 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3200128 :
    ThetaLowerSegment 3200128 3204224 (159886542623 / 50000) (40025933407 / 12500) := by
  exact
    packedTile4096 3200128 3204224 9 290 1788 _ _ (1497869 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3204224 :
    ThetaLowerSegment 3204224 3208320 (40025933407 / 12500) (320610428449 / 100000) := by
  exact
    packedTile4096 3204224 3208320 9 269 1790 _ _ (1497997 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3208320 :
    ThetaLowerSegment 3208320 3212416 (320610428449 / 100000) (321046382533 / 100000) := by
  exact
    packedTile4096 3208320 3212416 9 291 1791 _ _ (374531 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3212416 :
    ThetaLowerSegment 3212416 3216512 (321046382533 / 100000) (321455405329 / 100000) := by
  exact
    packedTile4096 3212416 3216512 9 273 1792 _ _ (374563 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3216512 :
    ThetaLowerSegment 3216512 3220608 (321455405329 / 100000) (160930733019 / 50000) := by
  exact
    packedTile4096 3216512 3220608 9 271 1793 _ _ (1498379 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3220608 :
    ThetaLowerSegment 3220608 3224704 (160930733019 / 50000) (64453512287 / 20000) := by
  exact
    packedTile4096 3220608 3224704 9 271 1794 _ _ (1498507 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3224704 :
    ThetaLowerSegment 3224704 3228800 (64453512287 / 20000) (64535937157 / 20000) := by
  exact
    packedTile4096 3224704 3228800 9 275 1795 _ _ (749317 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3228800 :
    ThetaLowerSegment 3228800 3232896 (64535937157 / 20000) (161547421291 / 50000) := by
  exact
    packedTile4096 3228800 3232896 9 277 1796 _ _ (1498761 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3232896 :
    ThetaLowerSegment 3232896 3236992 (161547421291 / 50000) (40440440533 / 12500) := by
  exact
    packedTile4096 3232896 3236992 9 286 1798 _ _ (1498887 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3236992 :
    ThetaLowerSegment 3236992 3241088 (40440440533 / 12500) (80982064511 / 25000) := by
  exact
    packedTile4096 3236992 3241088 9 270 1799 _ _ (749507 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3241088 :
    ThetaLowerSegment 3241088 3245184 (80982064511 / 25000) (10135172817 / 3125) := by
  exact
    packedTile4096 3241088 3245184 9 265 1800 _ _ (74957 / 5000) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell3245184 :
    ThetaLowerSegment 3245184 3249280 (10135172817 / 3125) (162368164651 / 50000) := by
  exact
    packedTile4096 3245184 3249280 9 274 1801 _ _ (1499267 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3249280 :
    ThetaLowerSegment 3249280 3253376 (162368164651 / 50000) (162572082099 / 50000) := by
  exact
    packedTile4096 3249280 3253376 9 272 1802 _ _ (1499393 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3253376 :
    ThetaLowerSegment 3253376 3257472 (162572082099 / 50000) (32554603529 / 10000) := by
  exact
    packedTile4096 3253376 3257472 9 268 1803 _ _ (1499519 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3257472 :
    ThetaLowerSegment 3257472 3261568 (32554603529 / 10000) (65195286681 / 20000) := by
  exact
    packedTile4096 3257472 3261568 9 287 1804 _ _ (299929 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3261568 :
    ThetaLowerSegment 3261568 3265664 (65195286681 / 20000) (65274474537 / 20000) := by
  exact
    packedTile4096 3261568 3265664 9 264 1805 _ _ (149977 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3265664 :
    ThetaLowerSegment 3265664 3269760 (65274474537 / 20000) (326789343773 / 100000) := by
  exact
    packedTile4096 3265664 3269760 9 278 1807 _ _ (187487 / 12500) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3269760 :
    ThetaLowerSegment 3269760 3273856 (326789343773 / 100000) (327179349233 / 100000) := by
  exact
    packedTile4096 3269760 3273856 9 260 1808 _ _ (1500021 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3273856 :
    ThetaLowerSegment 3273856 3277952 (327179349233 / 100000) (327621892303 / 100000) := by
  exact
    packedTile4096 3273856 3277952 9 295 1809 _ _ (750073 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3277952 :
    ThetaLowerSegment 3277952 3282048 (327621892303 / 100000) (65602992661 / 20000) := by
  exact
    packedTile4096 3277952 3282048 9 262 1810 _ _ (1500271 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3282048 :
    ThetaLowerSegment 3282048 3286144 (65602992661 / 20000) (328423071017 / 100000) := by
  exact
    packedTile4096 3282048 3286144 9 272 1811 _ _ (375099 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3286144 :
    ThetaLowerSegment 3286144 3290240 (328423071017 / 100000) (164425359751 / 50000) := by
  exact
    packedTile4096 3286144 3290240 9 285 1812 _ _ (1500521 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3290240 :
    ThetaLowerSegment 3290240 3294336 (164425359751 / 50000) (82310597027 / 25000) := by
  exact
    packedTile4096 3290240 3294336 9 261 1813 _ _ (750323 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3294336 :
    ThetaLowerSegment 3294336 3298432 (82310597027 / 25000) (164827549929 / 50000) := by
  exact
    packedTile4096 3294336 3298432 9 275 1815 _ _ (150077 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3298432 :
    ThetaLowerSegment 3298432 3302528 (164827549929 / 50000) (165018163467 / 50000) := by
  exact
    packedTile4096 3298432 3302528 9 254 1816 _ _ (750447 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3302528 :
    ThetaLowerSegment 3302528 3306624 (165018163467 / 50000) (165228305987 / 50000) := by
  exact
    packedTile4096 3302528 3306624 9 280 1817 _ _ (750509 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3306624 :
    ThetaLowerSegment 3306624 3310720 (165228305987 / 50000) (165430960157 / 50000) := by
  exact
    packedTile4096 3306624 3310720 9 270 1818 _ _ (750571 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3310720 :
    ThetaLowerSegment 3310720 3314816 (165430960157 / 50000) (41410096691 / 12500) := by
  exact
    packedTile4096 3310720 3314816 9 279 1819 _ _ (750633 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3314816 :
    ThetaLowerSegment 3314816 3318912 (41410096691 / 12500) (165840822329 / 50000) := by
  exact
    packedTile4096 3314816 3318912 9 267 1820 _ _ (150139 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3318912 :
    ThetaLowerSegment 3318912 3323008 (165840822329 / 50000) (66420113357 / 20000) := by
  exact
    packedTile4096 3318912 3323008 9 279 1821 _ _ (1501513 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3323008 :
    ThetaLowerSegment 3323008 3327104 (66420113357 / 20000) (166255256843 / 50000) := by
  exact
    packedTile4096 3323008 3327104 9 273 1822 _ _ (1501637 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3327104 :
    ThetaLowerSegment 3327104 3331200 (166255256843 / 50000) (166461748843 / 50000) := by
  exact
    packedTile4096 3327104 3331200 9 275 1824 _ _ (9386 / 625) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell3331200 :
    ThetaLowerSegment 3331200 3335296 (166461748843 / 50000) (333306477851 / 100000) := by
  exact
    packedTile4096 3331200 3335296 9 255 1825 _ _ (1501883 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3335296 :
    ThetaLowerSegment 3335296 3339392 (333306477851 / 100000) (333715023483 / 100000) := by
  exact
    packedTile4096 3335296 3339392 9 272 1826 _ _ (751003 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3339392 :
    ThetaLowerSegment 3339392 3343488 (333715023483 / 100000) (334150640603 / 100000) := by
  exact
    packedTile4096 3339392 3343488 9 290 1827 _ _ (93883 / 6250) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell3343488 :
    ThetaLowerSegment 3343488 3347584 (334150640603 / 100000) (33453671911 / 10000) := by
  exact
    packedTile4096 3343488 3347584 9 257 1828 _ _ (1502251 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3347584 :
    ThetaLowerSegment 3347584 3351680 (33453671911 / 10000) (334961890669 / 100000) := by
  exact
    packedTile4096 3347584 3351680 9 283 1829 _ _ (1502373 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3351680 :
    ThetaLowerSegment 3351680 3355776 (334961890669 / 100000) (67069305929 / 20000) := by
  exact
    packedTile4096 3351680 3355776 9 256 1830 _ _ (46953 / 3125) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell3355776 :
    ThetaLowerSegment 3355776 3359872 (67069305929 / 20000) (335716173673 / 100000) := by
  exact
    packedTile4096 3355776 3359872 9 246 1831 _ _ (751309 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3359872 :
    ThetaLowerSegment 3359872 3363968 (335716173673 / 100000) (336109891553 / 100000) := by
  exact
    packedTile4096 3359872 3363968 9 262 1832 _ _ (75137 / 5000) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell3363968 :
    ThetaLowerSegment 3363968 3368064 (336109891553 / 100000) (336563755877 / 100000) := by
  exact
    packedTile4096 3363968 3368064 9 302 1834 _ _ (751431 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3368064 :
    ThetaLowerSegment 3368064 3372160 (336563755877 / 100000) (336975573219 / 100000) := by
  exact
    packedTile4096 3368064 3372160 9 274 1835 _ _ (1502983 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3372160 :
    ThetaLowerSegment 3372160 3376256 (336975573219 / 100000) (337369386729 / 100000) := by
  exact
    packedTile4096 3372160 3376256 9 262 1836 _ _ (300621 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3376256 :
    ThetaLowerSegment 3376256 3380352 (337369386729 / 100000) (337788786783 / 100000) := by
  exact
    packedTile4096 3376256 3380352 9 279 1837 _ _ (751613 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3380352 :
    ThetaLowerSegment 3380352 3384448 (337788786783 / 100000) (338190180699 / 100000) := by
  exact
    packedTile4096 3380352 3384448 9 267 1838 _ _ (375837 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3384448 :
    ThetaLowerSegment 3384448 3388544 (338190180699 / 100000) (84657674279 / 25000) := by
  exact
    packedTile4096 3384448 3388544 9 293 1839 _ _ (1503469 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3388544 :
    ThetaLowerSegment 3388544 3392640 (84657674279 / 25000) (84755407629 / 25000) := by
  exact
    packedTile4096 3388544 3392640 9 260 1840 _ _ (150359 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3392640 :
    ThetaLowerSegment 3392640 3396736 (84755407629 / 25000) (169722086513 / 50000) := by
  exact
    packedTile4096 3392640 3396736 9 281 1841 _ _ (150371 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3396736 :
    ThetaLowerSegment 3396736 3400832 (169722086513 / 50000) (339839680579 / 100000) := by
  exact
    packedTile4096 3396736 3400832 9 263 1843 _ _ (1503831 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3400832 :
    ThetaLowerSegment 3400832 3404928 (339839680579 / 100000) (340292370131 / 100000) := by
  exact
    packedTile4096 3400832 3404928 9 301 1844 _ _ (93997 / 6250) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell3404928 :
    ThetaLowerSegment 3404928 3409024 (340292370131 / 100000) (340680420707 / 100000) := by
  exact
    packedTile4096 3404928 3409024 9 258 1845 _ _ (188009 / 12500) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3409024 :
    ThetaLowerSegment 3409024 3413120 (340680420707 / 100000) (341119644771 / 100000) := by
  exact
    packedTile4096 3409024 3413120 9 292 1846 _ _ (47006 / 3125) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell3413120 :
    ThetaLowerSegment 3413120 3417216 (341119644771 / 100000) (341515278827 / 100000) := by
  exact
    packedTile4096 3413120 3417216 9 263 1847 _ _ (188039 / 12500) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3417216 :
    ThetaLowerSegment 3417216 3421312 (341515278827 / 100000) (341921475467 / 100000) := by
  exact
    packedTile4096 3417216 3421312 9 270 1848 _ _ (94027 / 6250) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell3421312 :
    ThetaLowerSegment 3421312 3425408 (341921475467 / 100000) (68466744543 / 20000) := by
  exact
    packedTile4096 3421312 3425408 9 274 1849 _ _ (188069 / 12500) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3425408 :
    ThetaLowerSegment 3425408 3429504 (68466744543 / 20000) (342746002843 / 100000) := by
  exact
    packedTile4096 3425408 3429504 9 274 1850 _ _ (47021 / 3125) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell3429504 :
    ThetaLowerSegment 3429504 3433600 (342746002843 / 100000) (343167344323 / 100000) := by
  exact
    packedTile4096 3429504 3433600 9 280 1851 _ _ (1504791 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3433600 :
    ThetaLowerSegment 3433600 3437696 (343167344323 / 100000) (343588719123 / 100000) := by
  exact
    packedTile4096 3433600 3437696 9 280 1852 _ _ (150491 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3437696 :
    ThetaLowerSegment 3437696 3441792 (343588719123 / 100000) (343998087283 / 100000) := by
  exact
    packedTile4096 3437696 3441792 9 272 1854 _ _ (150503 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3441792 :
    ThetaLowerSegment 3441792 3445888 (343998087283 / 100000) (172218042821 / 50000) := by
  exact
    packedTile4096 3441792 3445888 9 291 1855 _ _ (1505149 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3445888 :
    ThetaLowerSegment 3445888 3449984 (172218042821 / 50000) (172416738197 / 50000) := by
  exact
    packedTile4096 3445888 3449984 9 264 1856 _ _ (376317 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3449984 :
    ThetaLowerSegment 3449984 3454080 (172416738197 / 50000) (2157636664 / 625) := by
  exact
    packedTile4096 3449984 3454080 9 258 1857 _ _ (1505387 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3454080 :
    ThetaLowerSegment 3454080 3458176 (2157636664 / 625) (69126573821 / 20000) := by
  exact
    packedTile4096 3454080 3458176 9 273 1858 _ _ (301101 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3458176 :
    ThetaLowerSegment 3458176 3462272 (69126573821 / 20000) (346025836969 / 100000) := by
  exact
    packedTile4096 3458176 3462272 9 261 1859 _ _ (188203 / 12500) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3462272 :
    ThetaLowerSegment 3462272 3466368 (346025836969 / 100000) (346427870083 / 100000) := by
  exact
    packedTile4096 3462272 3466368 9 267 1860 _ _ (752871 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3466368 :
    ThetaLowerSegment 3466368 3470464 (346427870083 / 100000) (346837464003 / 100000) := by
  exact
    packedTile4096 3466368 3470464 9 272 1861 _ _ (75293 / 5000) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell3470464 :
    ThetaLowerSegment 3470464 3474560 (346837464003 / 100000) (347248595997 / 100000) := by
  exact
    packedTile4096 3470464 3474560 9 273 1862 _ _ (752989 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3474560 :
    ThetaLowerSegment 3474560 3478656 (347248595997 / 100000) (347617589517 / 100000) := by
  exact
    packedTile4096 3474560 3478656 9 245 1864 _ _ (94131 / 6250) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell3478656 :
    ThetaLowerSegment 3478656 3482752 (347617589517 / 100000) (348016736227 / 100000) := by
  exact
    packedTile4096 3478656 3482752 9 265 1865 _ _ (753107 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3482752 :
    ThetaLowerSegment 3482752 3486848 (348016736227 / 100000) (69681375243 / 20000) := by
  exact
    packedTile4096 3482752 3486848 9 259 1866 _ _ (376583 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3486848 :
    ThetaLowerSegment 3486848 3490944 (69681375243 / 20000) (87200014851 / 25000) := by
  exact
    packedTile4096 3486848 3490944 9 261 1867 _ _ (1506449 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3490944 :
    ThetaLowerSegment 3490944 3495040 (87200014851 / 25000) (349232444133 / 100000) := by
  exact
    packedTile4096 3490944 3495040 9 287 1868 _ _ (1506567 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3495040 :
    ThetaLowerSegment 3495040 3499136 (349232444133 / 100000) (349618155237 / 100000) := by
  exact
    packedTile4096 3495040 3499136 9 256 1869 _ _ (376671 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3499136 :
    ThetaLowerSegment 3499136 3503232 (349618155237 / 100000) (175005715149 / 50000) := by
  exact
    packedTile4096 3499136 3503232 9 261 1870 _ _ (1506801 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3503232 :
    ThetaLowerSegment 3503232 3507328 (175005715149 / 50000) (175213669833 / 50000) := by
  exact
    packedTile4096 3503232 3507328 9 276 1871 _ _ (753459 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3507328 :
    ThetaLowerSegment 3507328 3511424 (175213669833 / 50000) (350838760221 / 100000) := by
  exact
    packedTile4096 3507328 3511424 9 273 1872 _ _ (301407 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3511424 :
    ThetaLowerSegment 3511424 3515520 (350838760221 / 100000) (351265284237 / 100000) := by
  exact
    packedTile4096 3511424 3515520 9 283 1873 _ _ (94197 / 6250) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell3515520 :
    ThetaLowerSegment 3515520 3519616 (351265284237 / 100000) (351655666649 / 100000) := by
  exact
    packedTile4096 3515520 3519616 9 259 1874 _ _ (376817 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3519616 :
    ThetaLowerSegment 3519616 3523712 (351655666649 / 100000) (352050601519 / 100000) := by
  exact
    packedTile4096 3519616 3523712 9 262 1876 _ _ (301477 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3523712 :
    ThetaLowerSegment 3523712 3527808 (352050601519 / 100000) (352430491771 / 100000) := by
  exact
    packedTile4096 3523712 3527808 9 252 1877 _ _ (1507501 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3527808 :
    ThetaLowerSegment 3527808 3531904 (352430491771 / 100000) (352846594063 / 100000) := by
  exact
    packedTile4096 3527808 3531904 9 276 1878 _ _ (1507617 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3531904 :
    ThetaLowerSegment 3531904 3536000 (352846594063 / 100000) (70654958047 / 20000) := by
  exact
    packedTile4096 3531904 3536000 9 284 1879 _ _ (1507733 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3536000 :
    ThetaLowerSegment 3536000 3540096 (70654958047 / 20000) (70730350497 / 20000) := by
  exact
    packedTile4096 3536000 3540096 9 250 1880 _ _ (1507849 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3540096 :
    ThetaLowerSegment 3540096 3544192 (70730350497 / 20000) (70811177421 / 20000) := by
  exact
    packedTile4096 3540096 3544192 9 268 1881 _ _ (301593 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3544192 :
    ThetaLowerSegment 3544192 3548288 (70811177421 / 20000) (177239828933 / 50000) := by
  exact
    packedTile4096 3544192 3548288 9 281 1882 _ _ (1508081 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3548288 :
    ThetaLowerSegment 3548288 3552384 (177239828933 / 50000) (177432123923 / 50000) := by
  exact
    packedTile4096 3548288 3552384 9 255 1883 _ _ (377049 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3552384 :
    ThetaLowerSegment 3552384 3556480 (177432123923 / 50000) (17763876253 / 5000) := by
  exact
    packedTile4096 3552384 3556480 9 274 1884 _ _ (1508311 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3556480 :
    ThetaLowerSegment 3556480 3560576 (17763876253 / 5000) (17784994231 / 5000) := by
  exact
    packedTile4096 3556480 3560576 9 280 1885 _ _ (1508427 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3560576 :
    ThetaLowerSegment 3560576 3564672 (17784994231 / 5000) (178048315583 / 50000) := by
  exact
    packedTile4096 3560576 3564672 9 263 1886 _ _ (754271 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3564672 :
    ThetaLowerSegment 3564672 3568768 (178048315583 / 50000) (356523581097 / 100000) := by
  exact
    packedTile4096 3564672 3568768 9 283 1888 _ _ (1508657 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3568768 :
    ThetaLowerSegment 3568768 3572864 (356523581097 / 100000) (356923405677 / 100000) := by
  exact
    packedTile4096 3568768 3572864 9 265 1889 _ _ (377193 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3572864 :
    ThetaLowerSegment 3572864 3576960 (356923405677 / 100000) (357329296011 / 100000) := by
  exact
    packedTile4096 3572864 3576960 9 269 1890 _ _ (754443 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3576960 :
    ThetaLowerSegment 3576960 3581056 (357329296011 / 100000) (178863081637 / 50000) := by
  exact
    packedTile4096 3576960 3581056 9 263 1891 _ _ (1509001 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3581056 :
    ThetaLowerSegment 3581056 3585152 (178863081637 / 50000) (179068321277 / 50000) := by
  exact
    packedTile4096 3581056 3585152 9 272 1892 _ _ (301823 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3585152 :
    ThetaLowerSegment 3585152 3589248 (179068321277 / 50000) (179279613477 / 50000) := by
  exact
    packedTile4096 3585152 3589248 9 280 1893 _ _ (150923 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3589248 :
    ThetaLowerSegment 3589248 3593344 (179279613477 / 50000) (179470545493 / 50000) := by
  exact
    packedTile4096 3589248 3593344 9 253 1894 _ _ (47167 / 3125) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell3593344 :
    ThetaLowerSegment 3593344 3597440 (179470545493 / 50000) (179689416903 / 50000) := by
  exact
    packedTile4096 3593344 3597440 9 290 1895 _ _ (754729 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3597440 :
    ThetaLowerSegment 3597440 3601536 (179689416903 / 50000) (179900002197 / 50000) := by
  exact
    packedTile4096 3597440 3601536 9 279 1896 _ _ (377393 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3601536 :
    ThetaLowerSegment 3601536 3605632 (179900002197 / 50000) (90050772639 / 25000) := by
  exact
    packedTile4096 3601536 3605632 9 267 1897 _ _ (754843 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3605632 :
    ThetaLowerSegment 3605632 3609728 (90050772639 / 25000) (45080493983 / 12500) := by
  exact
    packedTile4096 3605632 3609728 9 292 1898 _ _ (1509799 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3609728 :
    ThetaLowerSegment 3609728 3613824 (45080493983 / 12500) (180537893491 / 50000) := by
  exact
    packedTile4096 3609728 3613824 9 286 1899 _ _ (1509913 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3613824 :
    ThetaLowerSegment 3613824 3617920 (180537893491 / 50000) (45186758023 / 12500) := by
  exact
    packedTile4096 3613824 3617920 9 277 1901 _ _ (755013 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3617920 :
    ThetaLowerSegment 3617920 3622016 (45186758023 / 12500) (14476011663 / 4000) := by
  exact
    packedTile4096 3617920 3622016 9 269 1902 _ _ (1510139 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3622016 :
    ThetaLowerSegment 3622016 3626112 (14476011663 / 4000) (362326182921 / 100000) := by
  exact
    packedTile4096 3622016 3626112 9 282 1903 _ _ (1510253 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3626112 :
    ThetaLowerSegment 3626112 3630208 (362326182921 / 100000) (362744554303 / 100000) := by
  exact
    packedTile4096 3626112 3630208 9 277 1904 _ _ (755183 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3630208 :
    ThetaLowerSegment 3630208 3634304 (362744554303 / 100000) (363161446507 / 100000) := by
  exact
    packedTile4096 3630208 3634304 9 276 1905 _ _ (1510479 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3634304 :
    ThetaLowerSegment 3634304 3638400 (363161446507 / 100000) (363548157803 / 100000) := by
  exact
    packedTile4096 3634304 3638400 9 256 1906 _ _ (1510591 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3638400 :
    ThetaLowerSegment 3638400 3642496 (363548157803 / 100000) (72792115999 / 20000) := by
  exact
    packedTile4096 3638400 3642496 9 273 1907 _ _ (94419 / 6250) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell3642496 :
    ThetaLowerSegment 3642496 3646592 (72792115999 / 20000) (72872189247 / 20000) := by
  exact
    packedTile4096 3642496 3646592 9 265 1908 _ _ (47213 / 3125) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell3646592 :
    ThetaLowerSegment 3646592 3650688 (72872189247 / 20000) (364747744059 / 100000) := by
  exact
    packedTile4096 3646592 3650688 9 256 1909 _ _ (1510929 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3650688 :
    ThetaLowerSegment 3650688 3654784 (364747744059 / 100000) (365116438063 / 100000) := by
  exact
    packedTile4096 3650688 3654784 9 244 1910 _ _ (1511041 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3654784 :
    ThetaLowerSegment 3654784 3658880 (365116438063 / 100000) (365557694739 / 100000) := by
  exact
    packedTile4096 3654784 3658880 9 292 1911 _ _ (1511153 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3658880 :
    ThetaLowerSegment 3658880 3662976 (365557694739 / 100000) (91486522461 / 25000) := by
  exact
    packedTile4096 3658880 3662976 9 257 1912 _ _ (302253 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3662976 :
    ThetaLowerSegment 3662976 3667072 (91486522461 / 25000) (7327325053 / 2000) := by
  exact
    packedTile4096 3662976 3667072 9 278 1913 _ _ (1511377 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3667072 :
    ThetaLowerSegment 3667072 3671168 (7327325053 / 2000) (366775866169 / 100000) := by
  exact
    packedTile4096 3667072 3671168 9 271 1914 _ _ (1511489 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3671168 :
    ThetaLowerSegment 3671168 3675264 (366775866169 / 100000) (367190044843 / 100000) := by
  exact
    packedTile4096 3671168 3675264 9 274 1916 _ _ (1511601 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3675264 :
    ThetaLowerSegment 3675264 3679360 (367190044843 / 100000) (367654140427 / 100000) := by
  exact
    packedTile4096 3675264 3679360 9 307 1917 _ _ (47241 / 3125) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell3679360 :
    ThetaLowerSegment 3679360 3683456 (367654140427 / 100000) (184021339469 / 50000) := by
  exact
    packedTile4096 3679360 3683456 9 257 1918 _ _ (1511823 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3683456 :
    ThetaLowerSegment 3683456 3687552 (184021339469 / 50000) (368443341713 / 100000) := by
  exact
    packedTile4096 3683456 3687552 9 265 1919 _ _ (302387 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3687552 :
    ThetaLowerSegment 3687552 3691648 (368443341713 / 100000) (73772435691 / 20000) := by
  exact
    packedTile4096 3687552 3691648 9 277 1920 _ _ (756023 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3691648 :
    ThetaLowerSegment 3691648 3695744 (73772435691 / 20000) (36927802163 / 10000) := by
  exact
    packedTile4096 3691648 3695744 9 275 1921 _ _ (1512157 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3695744 :
    ThetaLowerSegment 3695744 3699840 (36927802163 / 10000) (184849972201 / 50000) := by
  exact
    packedTile4096 3695744 3699840 9 279 1922 _ _ (378067 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3699840 :
    ThetaLowerSegment 3699840 3703936 (184849972201 / 50000) (92527071683 / 25000) := by
  exact
    packedTile4096 3699840 3703936 9 270 1923 _ _ (1512379 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3703936 :
    ThetaLowerSegment 3703936 3708032 (92527071683 / 25000) (370509096317 / 100000) := by
  exact
    packedTile4096 3703936 3708032 9 265 1924 _ _ (1512489 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3708032 :
    ThetaLowerSegment 3708032 3712128 (370509096317 / 100000) (370908422717 / 100000) := by
  exact
    packedTile4096 3708032 3712128 9 264 1925 _ _ (7563 / 500) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell3712128 :
    ThetaLowerSegment 3712128 3716224 (370908422717 / 100000) (371324417967 / 100000) := by
  exact
    packedTile4096 3712128 3716224 9 275 1926 _ _ (151271 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3716224 :
    ThetaLowerSegment 3716224 3720320 (371324417967 / 100000) (371743469107 / 100000) := by
  exact
    packedTile4096 3716224 3720320 9 277 1927 _ _ (75641 / 5000) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell3720320 :
    ThetaLowerSegment 3720320 3724416 (371743469107 / 100000) (93039881283 / 25000) := by
  exact
    packedTile4096 3720320 3724416 9 275 1928 _ _ (1512931 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3724416 :
    ThetaLowerSegment 3724416 3728512 (93039881283 / 25000) (18629764047 / 5000) := by
  exact
    packedTile4096 3724416 3728512 9 288 1929 _ _ (1513041 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3728512 :
    ThetaLowerSegment 3728512 3732608 (18629764047 / 5000) (4662850523 / 1250) := by
  exact
    packedTile4096 3728512 3732608 9 286 1930 _ _ (30263 / 2000) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell3732608 :
    ThetaLowerSegment 3732608 3736704 (4662850523 / 1250) (373430569 / 100) := by
  exact
    packedTile4096 3732608 3736704 9 266 1931 _ _ (75663 / 5000) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell3736704 :
    ThetaLowerSegment 3736704 3740800 (373430569 / 100) (37382253183 / 10000) := by
  exact
    packedTile4096 3736704 3740800 9 259 1933 _ _ (151337 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3740800 :
    ThetaLowerSegment 3740800 3744896 (37382253183 / 10000) (37421906359 / 10000) := by
  exact
    packedTile4096 3740800 3744896 9 262 1934 _ _ (37837 / 2500) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell3744896 :
    ThetaLowerSegment 3744896 3748992 (37421906359 / 10000) (374638327743 / 100000) := by
  exact
    packedTile4096 3744896 3748992 9 277 1935 _ _ (1513589 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3748992 :
    ThetaLowerSegment 3748992 3753088 (374638327743 / 100000) (375057622089 / 100000) := by
  exact
    packedTile4096 3748992 3753088 9 277 1936 _ _ (756849 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3753088 :
    ThetaLowerSegment 3753088 3757184 (375057622089 / 100000) (375481488049 / 100000) := by
  exact
    packedTile4096 3753088 3757184 9 280 1937 _ _ (1513807 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3757184 :
    ThetaLowerSegment 3757184 3761280 (375481488049 / 100000) (75171387893 / 20000) := by
  exact
    packedTile4096 3757184 3761280 9 248 1938 _ _ (1513917 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3761280 :
    ThetaLowerSegment 3761280 3765376 (75171387893 / 20000) (75247694753 / 20000) := by
  exact
    packedTile4096 3761280 3765376 9 252 1939 _ _ (60561 / 4000) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell3765376 :
    ThetaLowerSegment 3765376 3769472 (75247694753 / 20000) (376650318213 / 100000) := by
  exact
    packedTile4096 3765376 3769472 9 272 1940 _ _ (757067 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3769472 :
    ThetaLowerSegment 3769472 3773568 (376650318213 / 100000) (7540850143 / 2000) := by
  exact
    packedTile4096 3769472 3773568 9 259 1941 _ _ (1514243 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3773568 :
    ThetaLowerSegment 3773568 3777664 (7540850143 / 2000) (188731748503 / 50000) := by
  exact
    packedTile4096 3773568 3777664 9 278 1942 _ _ (94647 / 6250) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell3777664 :
    ThetaLowerSegment 3777664 3781760 (188731748503 / 50000) (188933171683 / 50000) := by
  exact
    packedTile4096 3777664 3781760 9 266 1943 _ _ (75723 / 5000) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell3781760 :
    ThetaLowerSegment 3781760 3785856 (188933171683 / 50000) (189139153067 / 50000) := by
  exact
    packedTile4096 3781760 3785856 9 272 1944 _ _ (1514569 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3785856 :
    ThetaLowerSegment 3785856 3789952 (189139153067 / 50000) (189345149139 / 50000) := by
  exact
    packedTile4096 3785856 3789952 9 272 1945 _ _ (1514677 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3789952 :
    ThetaLowerSegment 3789952 3794048 (189345149139 / 50000) (379085657163 / 100000) := by
  exact
    packedTile4096 3789952 3794048 9 261 1946 _ _ (302957 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3794048 :
    ThetaLowerSegment 3794048 3798144 (379085657163 / 100000) (379494678273 / 100000) := by
  exact
    packedTile4096 3794048 3798144 9 270 1947 _ _ (1514893 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3798144 :
    ThetaLowerSegment 3798144 3802240 (379494678273 / 100000) (379912818549 / 100000) := by
  exact
    packedTile4096 3798144 3802240 9 276 1948 _ _ (1515001 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3802240 :
    ThetaLowerSegment 3802240 3806336 (379912818549 / 100000) (9508388349 / 2500) := by
  exact
    packedTile4096 3802240 3806336 9 279 1949 _ _ (1515109 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3806336 :
    ThetaLowerSegment 3806336 3810432 (9508388349 / 2500) (47591943873 / 12500) := by
  exact
    packedTile4096 3806336 3810432 9 264 1950 _ _ (94701 / 6250) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell3810432 :
    ThetaLowerSegment 3810432 3814528 (47591943873 / 12500) (19057158657 / 5000) := by
  exact
    packedTile4096 3810432 3814528 9 269 1952 _ _ (378831 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3814528 :
    ThetaLowerSegment 3814528 3818624 (19057158657 / 5000) (190794354927 / 50000) := by
  exact
    packedTile4096 3814528 3818624 9 294 1953 _ _ (1515431 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3818624 :
    ThetaLowerSegment 3818624 3822720 (190794354927 / 50000) (191006530387 / 50000) := by
  exact
    packedTile4096 3818624 3822720 9 280 1954 _ _ (1515539 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3822720 :
    ThetaLowerSegment 3822720 3826816 (191006530387 / 50000) (11950175409 / 3125) := by
  exact
    packedTile4096 3822720 3826816 9 259 1955 _ _ (757823 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3826816 :
    ThetaLowerSegment 3826816 3830912 (11950175409 / 3125) (191419559223 / 50000) := by
  exact
    packedTile4096 3826816 3830912 9 286 1956 _ _ (1515753 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3830912 :
    ThetaLowerSegment 3830912 3835008 (191419559223 / 50000) (191607525863 / 50000) := by
  exact
    packedTile4096 3830912 3835008 9 248 1957 _ _ (75793 / 5000) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell3835008 :
    ThetaLowerSegment 3835008 3839104 (191607525863 / 50000) (383625878783 / 100000) := by
  exact
    packedTile4096 3835008 3839104 9 271 1958 _ _ (1515967 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3839104 :
    ThetaLowerSegment 3839104 3843200 (383625878783 / 100000) (384062507807 / 100000) := by
  exact
    packedTile4096 3839104 3843200 9 288 1959 _ _ (1516073 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3843200 :
    ThetaLowerSegment 3843200 3847296 (384062507807 / 100000) (384462779327 / 100000) := by
  exact
    packedTile4096 3843200 3847296 9 264 1960 _ _ (75809 / 5000) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell3847296 :
    ThetaLowerSegment 3847296 3851392 (384462779327 / 100000) (38487066053 / 10000) := by
  exact
    packedTile4096 3847296 3851392 9 269 1961 _ _ (1516287 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3851392 :
    ThetaLowerSegment 3851392 3855488 (38487066053 / 10000) (192635494141 / 50000) := by
  exact
    packedTile4096 3851392 3855488 9 264 1962 _ _ (1516393 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3855488 :
    ThetaLowerSegment 3855488 3859584 (192635494141 / 50000) (385698641 / 100) := by
  exact
    packedTile4096 3855488 3859584 9 282 1963 _ _ (1516499 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3859584 :
    ThetaLowerSegment 3859584 3863680 (385698641 / 100) (77218288339 / 20000) := by
  exact
    packedTile4096 3859584 3863680 9 259 1964 _ _ (303321 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3863680 :
    ThetaLowerSegment 3863680 3867776 (77218288339 / 20000) (386496403799 / 100000) := by
  exact
    packedTile4096 3863680 3867776 9 267 1965 _ _ (189589 / 12500) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3867776 :
    ThetaLowerSegment 3867776 3871872 (386496403799 / 100000) (77378762023 / 20000) := by
  exact
    packedTile4096 3867776 3871872 9 262 1966 _ _ (758409 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3871872 :
    ThetaLowerSegment 3871872 3875968 (77378762023 / 20000) (15492135173 / 4000) := by
  exact
    packedTile4096 3871872 3875968 9 270 1967 _ _ (1516923 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3875968 :
    ThetaLowerSegment 3875968 3880064 (15492135173 / 4000) (387706909039 / 100000) := by
  exact
    packedTile4096 3875968 3880064 9 266 1968 _ _ (1517029 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3880064 :
    ThetaLowerSegment 3880064 3884160 (387706909039 / 100000) (194060543447 / 50000) := by
  exact
    packedTile4096 3880064 3884160 9 273 1969 _ _ (303427 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3884160 :
    ThetaLowerSegment 3884160 3888256 (194060543447 / 50000) (194265370847 / 50000) := by
  exact
    packedTile4096 3884160 3888256 9 270 1970 _ _ (37931 / 2500) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell3888256 :
    ThetaLowerSegment 3888256 3892352 (194265370847 / 50000) (97237002961 / 25000) := by
  exact
    packedTile4096 3888256 3892352 9 275 1971 _ _ (758673 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3892352 :
    ThetaLowerSegment 3892352 3896448 (97237002961 / 25000) (194694036317 / 50000) := by
  exact
    packedTile4096 3892352 3896448 9 290 1972 _ _ (1517451 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3896448 :
    ThetaLowerSegment 3896448 3900544 (194694036317 / 50000) (38977656697 / 10000) := by
  exact
    packedTile4096 3896448 3900544 9 256 1973 _ _ (379389 / 25000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3900544 :
    ThetaLowerSegment 3900544 3904640 (38977656697 / 10000) (195082544093 / 50000) := by
  exact
    packedTile4096 3900544 3904640 9 256 1974 _ _ (1517661 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3904640 :
    ThetaLowerSegment 3904640 3908736 (195082544093 / 50000) (97648653991 / 25000) := by
  exact
    packedTile4096 3904640 3908736 9 283 1976 _ _ (758883 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3908736 :
    ThetaLowerSegment 3908736 3912832 (97648653991 / 25000) (195502220567 / 50000) := by
  exact
    packedTile4096 3908736 3912832 9 270 1977 _ _ (1517871 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3912832 :
    ThetaLowerSegment 3912832 3916928 (195502220567 / 50000) (195706388339 / 50000) := by
  exact
    packedTile4096 3912832 3916928 9 269 1978 _ _ (189747 / 12500) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3916928 :
    ThetaLowerSegment 3916928 3921024 (195706388339 / 50000) (195909811059 / 50000) := by
  exact
    packedTile4096 3916928 3921024 9 268 1979 _ _ (9488 / 625) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell3921024 :
    ThetaLowerSegment 3921024 3925120 (195909811059 / 50000) (392237122993 / 100000) := by
  exact
    packedTile4096 3921024 3925120 9 275 1980 _ _ (303637 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3925120 :
    ThetaLowerSegment 3925120 3929216 (392237122993 / 100000) (392656170757 / 100000) := by
  exact
    packedTile4096 3925120 3929216 9 276 1981 _ _ (1518289 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3929216 :
    ThetaLowerSegment 3929216 3933312 (392656170757 / 100000) (393075247501 / 100000) := by
  exact
    packedTile4096 3929216 3933312 9 276 1982 _ _ (759197 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3933312 :
    ThetaLowerSegment 3933312 3937408 (393075247501 / 100000) (393471575479 / 100000) := by
  exact
    packedTile4096 3933312 3937408 9 261 1983 _ _ (759249 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3937408 :
    ThetaLowerSegment 3937408 3941504 (393471575479 / 100000) (78778749367 / 20000) := by
  exact
    packedTile4096 3937408 3941504 9 278 1984 _ _ (759301 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3941504 :
    ThetaLowerSegment 3941504 3945600 (78778749367 / 20000) (394300760043 / 100000) := by
  exact
    packedTile4096 3941504 3945600 9 268 1985 _ _ (759353 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3945600 :
    ThetaLowerSegment 3945600 3949696 (394300760043 / 100000) (394735139703 / 100000) := by
  exact
    packedTile4096 3945600 3949696 9 286 1986 _ _ (151881 / 10000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3949696 :
    ThetaLowerSegment 3949696 3953792 (394735139703 / 100000) (98779856173 / 25000) := by
  exact
    packedTile4096 3949696 3953792 9 253 1987 _ _ (1518913 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3953792 :
    ThetaLowerSegment 3953792 3957888 (98779856173 / 25000) (197764779641 / 50000) := by
  exact
    packedTile4096 3953792 3957888 9 270 1988 _ _ (1519017 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3957888 :
    ThetaLowerSegment 3957888 3961984 (197764779641 / 50000) (395926049863 / 100000) := by
  exact
    packedTile4096 3957888 3961984 9 261 1989 _ _ (1519121 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3961984 :
    ThetaLowerSegment 3961984 3966080 (395926049863 / 100000) (396308894311 / 100000) := by
  exact
    packedTile4096 3961984 3966080 9 252 1990 _ _ (189903 / 12500) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3966080 :
    ThetaLowerSegment 3966080 3970176 (396308894311 / 100000) (198361835291 / 50000) := by
  exact
    packedTile4096 3966080 3970176 9 273 1991 _ _ (1519327 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3970176 :
    ThetaLowerSegment 3970176 3974272 (198361835291 / 50000) (397135436383 / 100000) := by
  exact
    packedTile4096 3970176 3974272 9 271 1992 _ _ (1519431 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3974272 :
    ThetaLowerSegment 3974272 3978368 (397135436383 / 100000) (397570023107 / 100000) := by
  exact
    packedTile4096 3974272 3978368 9 286 1993 _ _ (759767 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3978368 :
    ThetaLowerSegment 3978368 3982464 (397570023107 / 100000) (198984843819 / 50000) := by
  exact
    packedTile4096 3978368 3982464 9 263 1994 _ _ (1519637 / 100000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3982464 :
    ThetaLowerSegment 3982464 3986560 (198984843819 / 50000) (199172531709 / 50000) := by
  exact
    packedTile4096 3982464 3986560 9 247 1995 _ _ (75987 / 5000) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell3986560 :
    ThetaLowerSegment 3986560 3990656 (199172531709 / 50000) (199371631011 / 50000) := by
  exact
    packedTile4096 3986560 3990656 9 262 1996 _ _ (759921 / 50000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3990656 :
    ThetaLowerSegment 3990656 3994752 (199371631011 / 50000) (99788411793 / 25000) := by
  exact
    packedTile4096 3990656 3994752 9 270 1997 _ _ (303989 / 20000) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell3994752 :
    ThetaLowerSegment 3994752 3998848 (99788411793 / 25000) (99887974937 / 25000) := by
  exact
    packedTile4096 3994752 3998848 9 262 1998 _ _ (95003 / 6250) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell3998848 :
    ThetaLowerSegment 3998848 3999872 (99887974937 / 25000) (199823834599 / 50000) := by
  exact
    packedTile4096 3998848 3999872 7 63 1999 _ _ (30403 / 2000) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem cell3999872 :
    ThetaLowerSegment 3999872 4000000 (199823834599 / 50000) (39965831043 / 10000) := by
  exact
    packedTile4096 3999872 4000000 4 7 1999 _ _ (95011 / 6250) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Join adjacent theta certificates from 2000000 to 2032768 at their common bounds. -/
private theorem segment_2000000_2032768 :
    ThetaLowerSegment 2000000 2032768 (39958899001 / 20000) (203099730373 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell2000000 cell2004096) (segment_join cell2008192 cell2012288))
      (segment_join (segment_join cell2016384 cell2020480) (segment_join cell2024576 cell2028672)))

/-- Join adjacent theta certificates from 2032768 to 2065536 at their common bounds. -/
private theorem segment_2032768_2065536 :
    ThetaLowerSegment 2032768 2065536 (203099730373 / 100000) (206367960479 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell2032768 cell2036864) (segment_join cell2040960 cell2045056))
      (segment_join (segment_join cell2049152 cell2053248) (segment_join cell2057344 cell2061440)))

/-- Join adjacent theta certificates from 2000000 to 2065536 at their common bounds. -/
private theorem segment_2000000_2065536 :
    ThetaLowerSegment 2000000 2065536 (39958899001 / 20000) (206367960479 / 100000) := by
  exact (segment_join segment_2000000_2032768 segment_2032768_2065536)

/-- Join adjacent theta certificates from 2065536 to 2098304 at their common bounds. -/
private theorem segment_2065536_2098304 :
    ThetaLowerSegment 2065536 2098304 (206367960479 / 100000) (209613571333 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell2065536 cell2069632) (segment_join cell2073728 cell2077824))
      (segment_join (segment_join cell2081920 cell2086016) (segment_join cell2090112 cell2094208)))

/-- Join adjacent theta certificates from 2098304 to 2131072 at their common bounds. -/
private theorem segment_2098304_2131072 :
    ThetaLowerSegment 2098304 2131072 (209613571333 / 100000) (106450992521 / 50000) := by
  exact
    (segment_join
      (segment_join (segment_join cell2098304 cell2102400) (segment_join cell2106496 cell2110592))
      (segment_join (segment_join cell2114688 cell2118784) (segment_join cell2122880 cell2126976)))

/-- Join adjacent theta certificates from 2065536 to 2131072 at their common bounds. -/
private theorem segment_2065536_2131072 :
    ThetaLowerSegment 2065536 2131072 (206367960479 / 100000) (106450992521 / 50000) := by
  exact (segment_join segment_2065536_2098304 segment_2098304_2131072)

/-- Join adjacent theta certificates from 2000000 to 2131072 at their common bounds. -/
private theorem segment_2000000_2131072 :
    ThetaLowerSegment 2000000 2131072 (39958899001 / 20000) (106450992521 / 50000) := by
  exact (segment_join segment_2000000_2065536 segment_2065536_2131072)

/-- Join adjacent theta certificates from 2131072 to 2163840 at their common bounds. -/
private theorem segment_2131072_2163840 :
    ThetaLowerSegment 2131072 2163840 (106450992521 / 50000) (108110067307 / 50000) := by
  exact
    (segment_join
      (segment_join (segment_join cell2131072 cell2135168) (segment_join cell2139264 cell2143360))
      (segment_join (segment_join cell2147456 cell2151552) (segment_join cell2155648 cell2159744)))

/-- Join adjacent theta certificates from 2163840 to 2196608 at their common bounds. -/
private theorem segment_2163840_2196608 :
    ThetaLowerSegment 2163840 2196608 (108110067307 / 50000) (109735842247 / 50000) := by
  exact
    (segment_join
      (segment_join (segment_join cell2163840 cell2167936) (segment_join cell2172032 cell2176128))
      (segment_join (segment_join cell2180224 cell2184320) (segment_join cell2188416 cell2192512)))

/-- Join adjacent theta certificates from 2131072 to 2196608 at their common bounds. -/
private theorem segment_2131072_2196608 :
    ThetaLowerSegment 2131072 2196608 (106450992521 / 50000) (109735842247 / 50000) := by
  exact (segment_join segment_2131072_2163840 segment_2163840_2196608)

/-- Join adjacent theta certificates from 2196608 to 2229376 at their common bounds. -/
private theorem segment_2196608_2229376 :
    ThetaLowerSegment 2196608 2229376 (109735842247 / 50000) (222716333971 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell2196608 cell2200704) (segment_join cell2204800 cell2208896))
      (segment_join (segment_join cell2212992 cell2217088) (segment_join cell2221184 cell2225280)))

/-- Join adjacent theta certificates from 2229376 to 2262144 at their common bounds. -/
private theorem segment_2229376_2262144 :
    ThetaLowerSegment 2229376 2262144 (222716333971 / 100000) (56500932321 / 25000) := by
  exact
    (segment_join
      (segment_join (segment_join cell2229376 cell2233472) (segment_join cell2237568 cell2241664))
      (segment_join (segment_join cell2245760 cell2249856) (segment_join cell2253952 cell2258048)))

/-- Join adjacent theta certificates from 2196608 to 2262144 at their common bounds. -/
private theorem segment_2196608_2262144 :
    ThetaLowerSegment 2196608 2262144 (109735842247 / 50000) (56500932321 / 25000) := by
  exact (segment_join segment_2196608_2229376 segment_2229376_2262144)

/-- Join adjacent theta certificates from 2131072 to 2262144 at their common bounds. -/
private theorem segment_2131072_2262144 :
    ThetaLowerSegment 2131072 2262144 (106450992521 / 50000) (56500932321 / 25000) := by
  exact (segment_join segment_2131072_2196608 segment_2196608_2262144)

/-- Join adjacent theta certificates from 2000000 to 2262144 at their common bounds. -/
private theorem segment_2000000_2262144 :
    ThetaLowerSegment 2000000 2262144 (39958899001 / 20000) (56500932321 / 25000) := by
  exact (segment_join segment_2000000_2131072 segment_2131072_2262144)

/-- Join adjacent theta certificates from 2262144 to 2294912 at their common bounds. -/
private theorem segment_2262144_2294912 :
    ThetaLowerSegment 2262144 2294912 (56500932321 / 25000) (114640593201 / 50000) := by
  exact
    (segment_join
      (segment_join (segment_join cell2262144 cell2266240) (segment_join cell2270336 cell2274432))
      (segment_join (segment_join cell2278528 cell2282624) (segment_join cell2286720 cell2290816)))

/-- Join adjacent theta certificates from 2294912 to 2327680 at their common bounds. -/
private theorem segment_2294912_2327680 :
    ThetaLowerSegment 2294912 2327680 (114640593201 / 50000) (11626407401 / 5000) := by
  exact
    (segment_join
      (segment_join (segment_join cell2294912 cell2299008) (segment_join cell2303104 cell2307200))
      (segment_join (segment_join cell2311296 cell2315392) (segment_join cell2319488 cell2323584)))

/-- Join adjacent theta certificates from 2262144 to 2327680 at their common bounds. -/
private theorem segment_2262144_2327680 :
    ThetaLowerSegment 2262144 2327680 (56500932321 / 25000) (11626407401 / 5000) := by
  exact (segment_join segment_2262144_2294912 segment_2294912_2327680)

/-- Join adjacent theta certificates from 2327680 to 2360448 at their common bounds. -/
private theorem segment_2327680_2360448 :
    ThetaLowerSegment 2327680 2360448 (11626407401 / 5000) (235779716049 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell2327680 cell2331776) (segment_join cell2335872 cell2339968))
      (segment_join (segment_join cell2344064 cell2348160) (segment_join cell2352256 cell2356352)))

/-- Join adjacent theta certificates from 2360448 to 2393216 at their common bounds. -/
private theorem segment_2360448_2393216 :
    ThetaLowerSegment 2360448 2393216 (235779716049 / 100000) (239072530849 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell2360448 cell2364544) (segment_join cell2368640 cell2372736))
      (segment_join (segment_join cell2376832 cell2380928) (segment_join cell2385024 cell2389120)))

/-- Join adjacent theta certificates from 2327680 to 2393216 at their common bounds. -/
private theorem segment_2327680_2393216 :
    ThetaLowerSegment 2327680 2393216 (11626407401 / 5000) (239072530849 / 100000) := by
  exact (segment_join segment_2327680_2360448 segment_2360448_2393216)

/-- Join adjacent theta certificates from 2262144 to 2393216 at their common bounds. -/
private theorem segment_2262144_2393216 :
    ThetaLowerSegment 2262144 2393216 (56500932321 / 25000) (239072530849 / 100000) := by
  exact (segment_join segment_2262144_2327680 segment_2327680_2393216)

/-- Join adjacent theta certificates from 2393216 to 2425984 at their common bounds. -/
private theorem segment_2393216_2425984 :
    ThetaLowerSegment 2393216 2425984 (239072530849 / 100000) (121165841943 / 50000) := by
  exact
    (segment_join
      (segment_join (segment_join cell2393216 cell2397312) (segment_join cell2401408 cell2405504))
      (segment_join (segment_join cell2409600 cell2413696) (segment_join cell2417792 cell2421888)))

/-- Join adjacent theta certificates from 2425984 to 2458752 at their common bounds. -/
private theorem segment_2425984_2458752 :
    ThetaLowerSegment 2425984 2458752 (121165841943 / 50000) (122803539673 / 50000) := by
  exact
    (segment_join
      (segment_join (segment_join cell2425984 cell2430080) (segment_join cell2434176 cell2438272))
      (segment_join (segment_join cell2442368 cell2446464) (segment_join cell2450560 cell2454656)))

/-- Join adjacent theta certificates from 2393216 to 2458752 at their common bounds. -/
private theorem segment_2393216_2458752 :
    ThetaLowerSegment 2393216 2458752 (239072530849 / 100000) (122803539673 / 50000) := by
  exact (segment_join segment_2393216_2425984 segment_2425984_2458752)

/-- Join adjacent theta certificates from 2458752 to 2491520 at their common bounds. -/
private theorem segment_2458752_2491520 :
    ThetaLowerSegment 2458752 2491520 (122803539673 / 50000) (248872190291 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell2458752 cell2462848) (segment_join cell2466944 cell2471040))
      (segment_join (segment_join cell2475136 cell2479232) (segment_join cell2483328 cell2487424)))

/-- Join adjacent theta certificates from 2491520 to 2524288 at their common bounds. -/
private theorem segment_2491520_2524288 :
    ThetaLowerSegment 2491520 2524288 (248872190291 / 100000) (126076004959 / 50000) := by
  exact
    (segment_join
      (segment_join (segment_join cell2491520 cell2495616) (segment_join cell2499712 cell2503808))
      (segment_join (segment_join cell2507904 cell2512000) (segment_join cell2516096 cell2520192)))

/-- Join adjacent theta certificates from 2458752 to 2524288 at their common bounds. -/
private theorem segment_2458752_2524288 :
    ThetaLowerSegment 2458752 2524288 (122803539673 / 50000) (126076004959 / 50000) := by
  exact (segment_join segment_2458752_2491520 segment_2491520_2524288)

/-- Join adjacent theta certificates from 2393216 to 2524288 at their common bounds. -/
private theorem segment_2393216_2524288 :
    ThetaLowerSegment 2393216 2524288 (239072530849 / 100000) (126076004959 / 50000) := by
  exact (segment_join segment_2393216_2458752 segment_2458752_2524288)

/-- Join adjacent theta certificates from 2262144 to 2524288 at their common bounds. -/
private theorem segment_2262144_2524288 :
    ThetaLowerSegment 2262144 2524288 (56500932321 / 25000) (126076004959 / 50000) := by
  exact (segment_join segment_2262144_2393216 segment_2393216_2524288)

/-- Join adjacent theta certificates from 2000000 to 2524288 at their common bounds. -/
private theorem segment_2000000_2524288 :
    ThetaLowerSegment 2000000 2524288 (39958899001 / 20000) (126076004959 / 50000) := by
  exact (segment_join segment_2000000_2262144 segment_2262144_2524288)

/-- Join adjacent theta certificates from 2524288 to 2557056 at their common bounds. -/
private theorem segment_2524288_2557056 :
    ThetaLowerSegment 2524288 2557056 (126076004959 / 50000) (127705557873 / 50000) := by
  exact
    (segment_join
      (segment_join (segment_join cell2524288 cell2528384) (segment_join cell2532480 cell2536576))
      (segment_join (segment_join cell2540672 cell2544768) (segment_join cell2548864 cell2552960)))

/-- Join adjacent theta certificates from 2557056 to 2589824 at their common bounds. -/
private theorem segment_2557056_2589824 :
    ThetaLowerSegment 2557056 2589824 (127705557873 / 50000) (258748343307 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell2557056 cell2561152) (segment_join cell2565248 cell2569344))
      (segment_join (segment_join cell2573440 cell2577536) (segment_join cell2581632 cell2585728)))

/-- Join adjacent theta certificates from 2524288 to 2589824 at their common bounds. -/
private theorem segment_2524288_2589824 :
    ThetaLowerSegment 2524288 2589824 (126076004959 / 50000) (258748343307 / 100000) := by
  exact (segment_join segment_2524288_2557056 segment_2557056_2589824)

/-- Join adjacent theta certificates from 2589824 to 2622592 at their common bounds. -/
private theorem segment_2589824_2622592 :
    ThetaLowerSegment 2589824 2622592 (258748343307 / 100000) (261986501323 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell2589824 cell2593920) (segment_join cell2598016 cell2602112))
      (segment_join (segment_join cell2606208 cell2610304) (segment_join cell2614400 cell2618496)))

/-- Join adjacent theta certificates from 2622592 to 2655360 at their common bounds. -/
private theorem segment_2622592_2655360 :
    ThetaLowerSegment 2622592 2655360 (261986501323 / 100000) (265286539103 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell2622592 cell2626688) (segment_join cell2630784 cell2634880))
      (segment_join (segment_join cell2638976 cell2643072) (segment_join cell2647168 cell2651264)))

/-- Join adjacent theta certificates from 2589824 to 2655360 at their common bounds. -/
private theorem segment_2589824_2655360 :
    ThetaLowerSegment 2589824 2655360 (258748343307 / 100000) (265286539103 / 100000) := by
  exact (segment_join segment_2589824_2622592 segment_2622592_2655360)

/-- Join adjacent theta certificates from 2524288 to 2655360 at their common bounds. -/
private theorem segment_2524288_2655360 :
    ThetaLowerSegment 2524288 2655360 (126076004959 / 50000) (265286539103 / 100000) := by
  exact (segment_join segment_2524288_2589824 segment_2589824_2655360)

/-- Join adjacent theta certificates from 2655360 to 2688128 at their common bounds. -/
private theorem segment_2655360_2688128 :
    ThetaLowerSegment 2655360 2688128 (265286539103 / 100000) (53710170821 / 20000) := by
  exact
    (segment_join
      (segment_join (segment_join cell2655360 cell2659456) (segment_join cell2663552 cell2667648))
      (segment_join (segment_join cell2671744 cell2675840) (segment_join cell2679936 cell2684032)))

/-- Join adjacent theta certificates from 2688128 to 2720896 at their common bounds. -/
private theorem segment_2688128_2720896 :
    ThetaLowerSegment 2688128 2720896 (53710170821 / 20000) (271877102657 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell2688128 cell2692224) (segment_join cell2696320 cell2700416))
      (segment_join (segment_join cell2704512 cell2708608) (segment_join cell2712704 cell2716800)))

/-- Join adjacent theta certificates from 2655360 to 2720896 at their common bounds. -/
private theorem segment_2655360_2720896 :
    ThetaLowerSegment 2655360 2720896 (265286539103 / 100000) (271877102657 / 100000) := by
  exact (segment_join segment_2655360_2688128 segment_2688128_2720896)

/-- Join adjacent theta certificates from 2720896 to 2753664 at their common bounds. -/
private theorem segment_2720896_2753664 :
    ThetaLowerSegment 2720896 2753664 (271877102657 / 100000) (137545969383 / 50000) := by
  exact
    (segment_join
      (segment_join (segment_join cell2720896 cell2724992) (segment_join cell2729088 cell2733184))
      (segment_join (segment_join cell2737280 cell2741376) (segment_join cell2745472 cell2749568)))

/-- Join adjacent theta certificates from 2753664 to 2786432 at their common bounds. -/
private theorem segment_2753664_2786432 :
    ThetaLowerSegment 2753664 2786432 (137545969383 / 50000) (278374616803 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell2753664 cell2757760) (segment_join cell2761856 cell2765952))
      (segment_join (segment_join cell2770048 cell2774144) (segment_join cell2778240 cell2782336)))

/-- Join adjacent theta certificates from 2720896 to 2786432 at their common bounds. -/
private theorem segment_2720896_2786432 :
    ThetaLowerSegment 2720896 2786432 (271877102657 / 100000) (278374616803 / 100000) := by
  exact (segment_join segment_2720896_2753664 segment_2753664_2786432)

/-- Join adjacent theta certificates from 2655360 to 2786432 at their common bounds. -/
private theorem segment_2655360_2786432 :
    ThetaLowerSegment 2655360 2786432 (265286539103 / 100000) (278374616803 / 100000) := by
  exact (segment_join segment_2655360_2720896 segment_2720896_2786432)

/-- Join adjacent theta certificates from 2524288 to 2786432 at their common bounds. -/
private theorem segment_2524288_2786432 :
    ThetaLowerSegment 2524288 2786432 (126076004959 / 50000) (278374616803 / 100000) := by
  exact (segment_join segment_2524288_2655360 segment_2655360_2786432)

/-- Join adjacent theta certificates from 2786432 to 2819200 at their common bounds. -/
private theorem segment_2786432_2819200 :
    ThetaLowerSegment 2786432 2819200 (278374616803 / 100000) (140846288349 / 50000) := by
  exact
    (segment_join
      (segment_join (segment_join cell2786432 cell2790528) (segment_join cell2794624 cell2798720))
      (segment_join (segment_join cell2802816 cell2806912) (segment_join cell2811008 cell2815104)))

/-- Join adjacent theta certificates from 2819200 to 2851968 at their common bounds. -/
private theorem segment_2819200_2851968 :
    ThetaLowerSegment 2819200 2851968 (140846288349 / 50000) (71252536729 / 25000) := by
  exact
    (segment_join
      (segment_join (segment_join cell2819200 cell2823296) (segment_join cell2827392 cell2831488))
      (segment_join (segment_join cell2835584 cell2839680) (segment_join cell2843776 cell2847872)))

/-- Join adjacent theta certificates from 2786432 to 2851968 at their common bounds. -/
private theorem segment_2786432_2851968 :
    ThetaLowerSegment 2786432 2851968 (278374616803 / 100000) (71252536729 / 25000) := by
  exact (segment_join segment_2786432_2819200 segment_2819200_2851968)

/-- Join adjacent theta certificates from 2851968 to 2884736 at their common bounds. -/
private theorem segment_2851968_2884736 :
    ThetaLowerSegment 2851968 2884736 (71252536729 / 25000) (28823810347 / 10000) := by
  exact
    (segment_join
      (segment_join (segment_join cell2851968 cell2856064) (segment_join cell2860160 cell2864256))
      (segment_join (segment_join cell2868352 cell2872448) (segment_join cell2876544 cell2880640)))

/-- Join adjacent theta certificates from 2884736 to 2917504 at their common bounds. -/
private theorem segment_2884736_2917504 :
    ThetaLowerSegment 2884736 2917504 (28823810347 / 10000) (291490843263 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell2884736 cell2888832) (segment_join cell2892928 cell2897024))
      (segment_join (segment_join cell2901120 cell2905216) (segment_join cell2909312 cell2913408)))

/-- Join adjacent theta certificates from 2851968 to 2917504 at their common bounds. -/
private theorem segment_2851968_2917504 :
    ThetaLowerSegment 2851968 2917504 (71252536729 / 25000) (291490843263 / 100000) := by
  exact (segment_join segment_2851968_2884736 segment_2884736_2917504)

/-- Join adjacent theta certificates from 2786432 to 2917504 at their common bounds. -/
private theorem segment_2786432_2917504 :
    ThetaLowerSegment 2786432 2917504 (278374616803 / 100000) (291490843263 / 100000) := by
  exact (segment_join segment_2786432_2851968 segment_2851968_2917504)

/-- Join adjacent theta certificates from 2917504 to 2950272 at their common bounds. -/
private theorem segment_2917504_2950272 :
    ThetaLowerSegment 2917504 2950272 (291490843263 / 100000) (73689114597 / 25000) := by
  exact
    (segment_join
      (segment_join (segment_join cell2917504 cell2921600) (segment_join cell2925696 cell2929792))
      (segment_join (segment_join cell2933888 cell2937984) (segment_join cell2942080 cell2946176)))

/-- Join adjacent theta certificates from 2950272 to 2983040 at their common bounds. -/
private theorem segment_2950272_2983040 :
    ThetaLowerSegment 2950272 2983040 (73689114597 / 25000) (29803495741 / 10000) := by
  exact
    (segment_join
      (segment_join (segment_join cell2950272 cell2954368) (segment_join cell2958464 cell2962560))
      (segment_join (segment_join cell2966656 cell2970752) (segment_join cell2974848 cell2978944)))

/-- Join adjacent theta certificates from 2917504 to 2983040 at their common bounds. -/
private theorem segment_2917504_2983040 :
    ThetaLowerSegment 2917504 2983040 (291490843263 / 100000) (29803495741 / 10000) := by
  exact (segment_join segment_2917504_2950272 segment_2950272_2983040)

/-- Join adjacent theta certificates from 2983040 to 3015808 at their common bounds. -/
private theorem segment_2983040_3015808 :
    ThetaLowerSegment 2983040 3015808 (29803495741 / 10000) (150662407157 / 50000) := by
  exact
    (segment_join
      (segment_join (segment_join cell2983040 cell2987136) (segment_join cell2991232 cell2995328))
      (segment_join (segment_join cell2999424 cell3003520) (segment_join cell3007616 cell3011712)))

/-- Join adjacent theta certificates from 3015808 to 3048576 at their common bounds. -/
private theorem segment_3015808_3048576 :
    ThetaLowerSegment 3015808 3048576 (150662407157 / 50000) (76138225353 / 25000) := by
  exact
    (segment_join
      (segment_join (segment_join cell3015808 cell3019904) (segment_join cell3024000 cell3028096))
      (segment_join (segment_join cell3032192 cell3036288) (segment_join cell3040384 cell3044480)))

/-- Join adjacent theta certificates from 2983040 to 3048576 at their common bounds. -/
private theorem segment_2983040_3048576 :
    ThetaLowerSegment 2983040 3048576 (29803495741 / 10000) (76138225353 / 25000) := by
  exact (segment_join segment_2983040_3015808 segment_3015808_3048576)

/-- Join adjacent theta certificates from 2917504 to 3048576 at their common bounds. -/
private theorem segment_2917504_3048576 :
    ThetaLowerSegment 2917504 3048576 (291490843263 / 100000) (76138225353 / 25000) := by
  exact (segment_join segment_2917504_2983040 segment_2983040_3048576)

/-- Join adjacent theta certificates from 2786432 to 3048576 at their common bounds. -/
private theorem segment_2786432_3048576 :
    ThetaLowerSegment 2786432 3048576 (278374616803 / 100000) (76138225353 / 25000) := by
  exact (segment_join segment_2786432_2917504 segment_2917504_3048576)

/-- Join adjacent theta certificates from 2524288 to 3048576 at their common bounds. -/
private theorem segment_2524288_3048576 :
    ThetaLowerSegment 2524288 3048576 (126076004959 / 50000) (76138225353 / 25000) := by
  exact (segment_join segment_2524288_2786432 segment_2786432_3048576)

/-- Join adjacent theta certificates from 2000000 to 3048576 at their common bounds. -/
private theorem segment_2000000_3048576 :
    ThetaLowerSegment 2000000 3048576 (39958899001 / 20000) (76138225353 / 25000) := by
  exact (segment_join segment_2000000_2524288 segment_2524288_3048576)

/-- Join adjacent theta certificates from 3048576 to 3081344 at their common bounds. -/
private theorem segment_3048576_3081344 :
    ThetaLowerSegment 3048576 3081344 (76138225353 / 25000) (9620282497 / 3125) := by
  exact
    (segment_join
      (segment_join (segment_join cell3048576 cell3052672) (segment_join cell3056768 cell3060864))
      (segment_join (segment_join cell3064960 cell3069056) (segment_join cell3073152 cell3077248)))

/-- Join adjacent theta certificates from 3081344 to 3114112 at their common bounds. -/
private theorem segment_3081344_3114112 :
    ThetaLowerSegment 3081344 3114112 (9620282497 / 3125) (155560303777 / 50000) := by
  exact
    (segment_join
      (segment_join (segment_join cell3081344 cell3085440) (segment_join cell3089536 cell3093632))
      (segment_join (segment_join cell3097728 cell3101824) (segment_join cell3105920 cell3110016)))

/-- Join adjacent theta certificates from 3048576 to 3114112 at their common bounds. -/
private theorem segment_3048576_3114112 :
    ThetaLowerSegment 3048576 3114112 (76138225353 / 25000) (155560303777 / 50000) := by
  exact (segment_join segment_3048576_3081344 segment_3081344_3114112)

/-- Join adjacent theta certificates from 3114112 to 3146880 at their common bounds. -/
private theorem segment_3114112_3146880 :
    ThetaLowerSegment 3114112 3146880 (155560303777 / 50000) (39299496231 / 12500) := by
  exact
    (segment_join
      (segment_join (segment_join cell3114112 cell3118208) (segment_join cell3122304 cell3126400))
      (segment_join (segment_join cell3130496 cell3134592) (segment_join cell3138688 cell3142784)))

/-- Join adjacent theta certificates from 3146880 to 3179648 at their common bounds. -/
private theorem segment_3146880_3179648 :
    ThetaLowerSegment 3146880 3179648 (39299496231 / 12500) (158840550121 / 50000) := by
  exact
    (segment_join
      (segment_join (segment_join cell3146880 cell3150976) (segment_join cell3155072 cell3159168))
      (segment_join (segment_join cell3163264 cell3167360) (segment_join cell3171456 cell3175552)))

/-- Join adjacent theta certificates from 3114112 to 3179648 at their common bounds. -/
private theorem segment_3114112_3179648 :
    ThetaLowerSegment 3114112 3179648 (155560303777 / 50000) (158840550121 / 50000) := by
  exact (segment_join segment_3114112_3146880 segment_3146880_3179648)

/-- Join adjacent theta certificates from 3048576 to 3179648 at their common bounds. -/
private theorem segment_3048576_3179648 :
    ThetaLowerSegment 3048576 3179648 (76138225353 / 25000) (158840550121 / 50000) := by
  exact (segment_join segment_3048576_3114112 segment_3114112_3179648)

/-- Join adjacent theta certificates from 3179648 to 3212416 at their common bounds. -/
private theorem segment_3179648_3212416 :
    ThetaLowerSegment 3179648 3212416 (158840550121 / 50000) (321046382533 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell3179648 cell3183744) (segment_join cell3187840 cell3191936))
      (segment_join (segment_join cell3196032 cell3200128) (segment_join cell3204224 cell3208320)))

/-- Join adjacent theta certificates from 3212416 to 3245184 at their common bounds. -/
private theorem segment_3212416_3245184 :
    ThetaLowerSegment 3212416 3245184 (321046382533 / 100000) (10135172817 / 3125) := by
  exact
    (segment_join
      (segment_join (segment_join cell3212416 cell3216512) (segment_join cell3220608 cell3224704))
      (segment_join (segment_join cell3228800 cell3232896) (segment_join cell3236992 cell3241088)))

/-- Join adjacent theta certificates from 3179648 to 3245184 at their common bounds. -/
private theorem segment_3179648_3245184 :
    ThetaLowerSegment 3179648 3245184 (158840550121 / 50000) (10135172817 / 3125) := by
  exact (segment_join segment_3179648_3212416 segment_3212416_3245184)

/-- Join adjacent theta certificates from 3245184 to 3277952 at their common bounds. -/
private theorem segment_3245184_3277952 :
    ThetaLowerSegment 3245184 3277952 (10135172817 / 3125) (327621892303 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell3245184 cell3249280) (segment_join cell3253376 cell3257472))
      (segment_join (segment_join cell3261568 cell3265664) (segment_join cell3269760 cell3273856)))

/-- Join adjacent theta certificates from 3277952 to 3310720 at their common bounds. -/
private theorem segment_3277952_3310720 :
    ThetaLowerSegment 3277952 3310720 (327621892303 / 100000) (165430960157 / 50000) := by
  exact
    (segment_join
      (segment_join (segment_join cell3277952 cell3282048) (segment_join cell3286144 cell3290240))
      (segment_join (segment_join cell3294336 cell3298432) (segment_join cell3302528 cell3306624)))

/-- Join adjacent theta certificates from 3245184 to 3310720 at their common bounds. -/
private theorem segment_3245184_3310720 :
    ThetaLowerSegment 3245184 3310720 (10135172817 / 3125) (165430960157 / 50000) := by
  exact (segment_join segment_3245184_3277952 segment_3277952_3310720)

/-- Join adjacent theta certificates from 3179648 to 3310720 at their common bounds. -/
private theorem segment_3179648_3310720 :
    ThetaLowerSegment 3179648 3310720 (158840550121 / 50000) (165430960157 / 50000) := by
  exact (segment_join segment_3179648_3245184 segment_3245184_3310720)

/-- Join adjacent theta certificates from 3048576 to 3310720 at their common bounds. -/
private theorem segment_3048576_3310720 :
    ThetaLowerSegment 3048576 3310720 (76138225353 / 25000) (165430960157 / 50000) := by
  exact (segment_join segment_3048576_3179648 segment_3179648_3310720)

/-- Join adjacent theta certificates from 3310720 to 3343488 at their common bounds. -/
private theorem segment_3310720_3343488 :
    ThetaLowerSegment 3310720 3343488 (165430960157 / 50000) (334150640603 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell3310720 cell3314816) (segment_join cell3318912 cell3323008))
      (segment_join (segment_join cell3327104 cell3331200) (segment_join cell3335296 cell3339392)))

/-- Join adjacent theta certificates from 3343488 to 3376256 at their common bounds. -/
private theorem segment_3343488_3376256 :
    ThetaLowerSegment 3343488 3376256 (334150640603 / 100000) (337369386729 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell3343488 cell3347584) (segment_join cell3351680 cell3355776))
      (segment_join (segment_join cell3359872 cell3363968) (segment_join cell3368064 cell3372160)))

/-- Join adjacent theta certificates from 3310720 to 3376256 at their common bounds. -/
private theorem segment_3310720_3376256 :
    ThetaLowerSegment 3310720 3376256 (165430960157 / 50000) (337369386729 / 100000) := by
  exact (segment_join segment_3310720_3343488 segment_3343488_3376256)

/-- Join adjacent theta certificates from 3376256 to 3409024 at their common bounds. -/
private theorem segment_3376256_3409024 :
    ThetaLowerSegment 3376256 3409024 (337369386729 / 100000) (340680420707 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell3376256 cell3380352) (segment_join cell3384448 cell3388544))
      (segment_join (segment_join cell3392640 cell3396736) (segment_join cell3400832 cell3404928)))

/-- Join adjacent theta certificates from 3409024 to 3441792 at their common bounds. -/
private theorem segment_3409024_3441792 :
    ThetaLowerSegment 3409024 3441792 (340680420707 / 100000) (343998087283 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell3409024 cell3413120) (segment_join cell3417216 cell3421312))
      (segment_join (segment_join cell3425408 cell3429504) (segment_join cell3433600 cell3437696)))

/-- Join adjacent theta certificates from 3376256 to 3441792 at their common bounds. -/
private theorem segment_3376256_3441792 :
    ThetaLowerSegment 3376256 3441792 (337369386729 / 100000) (343998087283 / 100000) := by
  exact (segment_join segment_3376256_3409024 segment_3409024_3441792)

/-- Join adjacent theta certificates from 3310720 to 3441792 at their common bounds. -/
private theorem segment_3310720_3441792 :
    ThetaLowerSegment 3310720 3441792 (165430960157 / 50000) (343998087283 / 100000) := by
  exact (segment_join segment_3310720_3376256 segment_3376256_3441792)

/-- Join adjacent theta certificates from 3441792 to 3474560 at their common bounds. -/
private theorem segment_3441792_3474560 :
    ThetaLowerSegment 3441792 3474560 (343998087283 / 100000) (347248595997 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell3441792 cell3445888) (segment_join cell3449984 cell3454080))
      (segment_join (segment_join cell3458176 cell3462272) (segment_join cell3466368 cell3470464)))

/-- Join adjacent theta certificates from 3474560 to 3507328 at their common bounds. -/
private theorem segment_3474560_3507328 :
    ThetaLowerSegment 3474560 3507328 (347248595997 / 100000) (175213669833 / 50000) := by
  exact
    (segment_join
      (segment_join (segment_join cell3474560 cell3478656) (segment_join cell3482752 cell3486848))
      (segment_join (segment_join cell3490944 cell3495040) (segment_join cell3499136 cell3503232)))

/-- Join adjacent theta certificates from 3441792 to 3507328 at their common bounds. -/
private theorem segment_3441792_3507328 :
    ThetaLowerSegment 3441792 3507328 (343998087283 / 100000) (175213669833 / 50000) := by
  exact (segment_join segment_3441792_3474560 segment_3474560_3507328)

/-- Join adjacent theta certificates from 3507328 to 3540096 at their common bounds. -/
private theorem segment_3507328_3540096 :
    ThetaLowerSegment 3507328 3540096 (175213669833 / 50000) (70730350497 / 20000) := by
  exact
    (segment_join
      (segment_join (segment_join cell3507328 cell3511424) (segment_join cell3515520 cell3519616))
      (segment_join (segment_join cell3523712 cell3527808) (segment_join cell3531904 cell3536000)))

/-- Join adjacent theta certificates from 3540096 to 3572864 at their common bounds. -/
private theorem segment_3540096_3572864 :
    ThetaLowerSegment 3540096 3572864 (70730350497 / 20000) (356923405677 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell3540096 cell3544192) (segment_join cell3548288 cell3552384))
      (segment_join (segment_join cell3556480 cell3560576) (segment_join cell3564672 cell3568768)))

/-- Join adjacent theta certificates from 3507328 to 3572864 at their common bounds. -/
private theorem segment_3507328_3572864 :
    ThetaLowerSegment 3507328 3572864 (175213669833 / 50000) (356923405677 / 100000) := by
  exact (segment_join segment_3507328_3540096 segment_3540096_3572864)

/-- Join adjacent theta certificates from 3441792 to 3572864 at their common bounds. -/
private theorem segment_3441792_3572864 :
    ThetaLowerSegment 3441792 3572864 (343998087283 / 100000) (356923405677 / 100000) := by
  exact (segment_join segment_3441792_3507328 segment_3507328_3572864)

/-- Join adjacent theta certificates from 3310720 to 3572864 at their common bounds. -/
private theorem segment_3310720_3572864 :
    ThetaLowerSegment 3310720 3572864 (165430960157 / 50000) (356923405677 / 100000) := by
  exact (segment_join segment_3310720_3441792 segment_3441792_3572864)

/-- Join adjacent theta certificates from 3048576 to 3572864 at their common bounds. -/
private theorem segment_3048576_3572864 :
    ThetaLowerSegment 3048576 3572864 (76138225353 / 25000) (356923405677 / 100000) := by
  exact (segment_join segment_3048576_3310720 segment_3310720_3572864)

/-- Join adjacent theta certificates from 3572864 to 3605632 at their common bounds. -/
private theorem segment_3572864_3605632 :
    ThetaLowerSegment 3572864 3605632 (356923405677 / 100000) (90050772639 / 25000) := by
  exact
    (segment_join
      (segment_join (segment_join cell3572864 cell3576960) (segment_join cell3581056 cell3585152))
      (segment_join (segment_join cell3589248 cell3593344) (segment_join cell3597440 cell3601536)))

/-- Join adjacent theta certificates from 3605632 to 3638400 at their common bounds. -/
private theorem segment_3605632_3638400 :
    ThetaLowerSegment 3605632 3638400 (90050772639 / 25000) (363548157803 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell3605632 cell3609728) (segment_join cell3613824 cell3617920))
      (segment_join (segment_join cell3622016 cell3626112) (segment_join cell3630208 cell3634304)))

/-- Join adjacent theta certificates from 3572864 to 3638400 at their common bounds. -/
private theorem segment_3572864_3638400 :
    ThetaLowerSegment 3572864 3638400 (356923405677 / 100000) (363548157803 / 100000) := by
  exact (segment_join segment_3572864_3605632 segment_3605632_3638400)

/-- Join adjacent theta certificates from 3638400 to 3671168 at their common bounds. -/
private theorem segment_3638400_3671168 :
    ThetaLowerSegment 3638400 3671168 (363548157803 / 100000) (366775866169 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell3638400 cell3642496) (segment_join cell3646592 cell3650688))
      (segment_join (segment_join cell3654784 cell3658880) (segment_join cell3662976 cell3667072)))

/-- Join adjacent theta certificates from 3671168 to 3703936 at their common bounds. -/
private theorem segment_3671168_3703936 :
    ThetaLowerSegment 3671168 3703936 (366775866169 / 100000) (92527071683 / 25000) := by
  exact
    (segment_join
      (segment_join (segment_join cell3671168 cell3675264) (segment_join cell3679360 cell3683456))
      (segment_join (segment_join cell3687552 cell3691648) (segment_join cell3695744 cell3699840)))

/-- Join adjacent theta certificates from 3638400 to 3703936 at their common bounds. -/
private theorem segment_3638400_3703936 :
    ThetaLowerSegment 3638400 3703936 (363548157803 / 100000) (92527071683 / 25000) := by
  exact (segment_join segment_3638400_3671168 segment_3671168_3703936)

/-- Join adjacent theta certificates from 3572864 to 3703936 at their common bounds. -/
private theorem segment_3572864_3703936 :
    ThetaLowerSegment 3572864 3703936 (356923405677 / 100000) (92527071683 / 25000) := by
  exact (segment_join segment_3572864_3638400 segment_3638400_3703936)

/-- Join adjacent theta certificates from 3703936 to 3736704 at their common bounds. -/
private theorem segment_3703936_3736704 :
    ThetaLowerSegment 3703936 3736704 (92527071683 / 25000) (373430569 / 100) := by
  exact
    (segment_join
      (segment_join (segment_join cell3703936 cell3708032) (segment_join cell3712128 cell3716224))
      (segment_join (segment_join cell3720320 cell3724416) (segment_join cell3728512 cell3732608)))

/-- Join adjacent theta certificates from 3736704 to 3769472 at their common bounds. -/
private theorem segment_3736704_3769472 :
    ThetaLowerSegment 3736704 3769472 (373430569 / 100) (376650318213 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell3736704 cell3740800) (segment_join cell3744896 cell3748992))
      (segment_join (segment_join cell3753088 cell3757184) (segment_join cell3761280 cell3765376)))

/-- Join adjacent theta certificates from 3703936 to 3769472 at their common bounds. -/
private theorem segment_3703936_3769472 :
    ThetaLowerSegment 3703936 3769472 (92527071683 / 25000) (376650318213 / 100000) := by
  exact (segment_join segment_3703936_3736704 segment_3736704_3769472)

/-- Join adjacent theta certificates from 3769472 to 3802240 at their common bounds. -/
private theorem segment_3769472_3802240 :
    ThetaLowerSegment 3769472 3802240 (376650318213 / 100000) (379912818549 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell3769472 cell3773568) (segment_join cell3777664 cell3781760))
      (segment_join (segment_join cell3785856 cell3789952) (segment_join cell3794048 cell3798144)))

/-- Join adjacent theta certificates from 3802240 to 3835008 at their common bounds. -/
private theorem segment_3802240_3835008 :
    ThetaLowerSegment 3802240 3835008 (379912818549 / 100000) (191607525863 / 50000) := by
  exact
    (segment_join
      (segment_join (segment_join cell3802240 cell3806336) (segment_join cell3810432 cell3814528))
      (segment_join (segment_join cell3818624 cell3822720) (segment_join cell3826816 cell3830912)))

/-- Join adjacent theta certificates from 3769472 to 3835008 at their common bounds. -/
private theorem segment_3769472_3835008 :
    ThetaLowerSegment 3769472 3835008 (376650318213 / 100000) (191607525863 / 50000) := by
  exact (segment_join segment_3769472_3802240 segment_3802240_3835008)

/-- Join adjacent theta certificates from 3703936 to 3835008 at their common bounds. -/
private theorem segment_3703936_3835008 :
    ThetaLowerSegment 3703936 3835008 (92527071683 / 25000) (191607525863 / 50000) := by
  exact (segment_join segment_3703936_3769472 segment_3769472_3835008)

/-- Join adjacent theta certificates from 3572864 to 3835008 at their common bounds. -/
private theorem segment_3572864_3835008 :
    ThetaLowerSegment 3572864 3835008 (356923405677 / 100000) (191607525863 / 50000) := by
  exact (segment_join segment_3572864_3703936 segment_3703936_3835008)

/-- Join adjacent theta certificates from 3835008 to 3867776 at their common bounds. -/
private theorem segment_3835008_3867776 :
    ThetaLowerSegment 3835008 3867776 (191607525863 / 50000) (386496403799 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell3835008 cell3839104) (segment_join cell3843200 cell3847296))
      (segment_join (segment_join cell3851392 cell3855488) (segment_join cell3859584 cell3863680)))

/-- Join adjacent theta certificates from 3867776 to 3900544 at their common bounds. -/
private theorem segment_3867776_3900544 :
    ThetaLowerSegment 3867776 3900544 (386496403799 / 100000) (38977656697 / 10000) := by
  exact
    (segment_join
      (segment_join (segment_join cell3867776 cell3871872) (segment_join cell3875968 cell3880064))
      (segment_join (segment_join cell3884160 cell3888256) (segment_join cell3892352 cell3896448)))

/-- Join adjacent theta certificates from 3835008 to 3900544 at their common bounds. -/
private theorem segment_3835008_3900544 :
    ThetaLowerSegment 3835008 3900544 (191607525863 / 50000) (38977656697 / 10000) := by
  exact (segment_join segment_3835008_3867776 segment_3867776_3900544)

/-- Join adjacent theta certificates from 3900544 to 3933312 at their common bounds. -/
private theorem segment_3900544_3933312 :
    ThetaLowerSegment 3900544 3933312 (38977656697 / 10000) (393075247501 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell3900544 cell3904640) (segment_join cell3908736 cell3912832))
      (segment_join (segment_join cell3916928 cell3921024) (segment_join cell3925120 cell3929216)))

/-- Join adjacent theta certificates from 3933312 to 3966080 at their common bounds. -/
private theorem segment_3933312_3966080 :
    ThetaLowerSegment 3933312 3966080 (393075247501 / 100000) (396308894311 / 100000) := by
  exact
    (segment_join
      (segment_join (segment_join cell3933312 cell3937408) (segment_join cell3941504 cell3945600))
      (segment_join (segment_join cell3949696 cell3953792) (segment_join cell3957888 cell3961984)))

/-- Join adjacent theta certificates from 3900544 to 3966080 at their common bounds. -/
private theorem segment_3900544_3966080 :
    ThetaLowerSegment 3900544 3966080 (38977656697 / 10000) (396308894311 / 100000) := by
  exact (segment_join segment_3900544_3933312 segment_3933312_3966080)

/-- Join adjacent theta certificates from 3835008 to 3966080 at their common bounds. -/
private theorem segment_3835008_3966080 :
    ThetaLowerSegment 3835008 3966080 (191607525863 / 50000) (396308894311 / 100000) := by
  exact (segment_join segment_3835008_3900544 segment_3900544_3966080)

/-- Join adjacent theta certificates from 3966080 to 3998848 at their common bounds. -/
private theorem segment_3966080_3998848 :
    ThetaLowerSegment 3966080 3998848 (396308894311 / 100000) (99887974937 / 25000) := by
  exact
    (segment_join
      (segment_join (segment_join cell3966080 cell3970176) (segment_join cell3974272 cell3978368))
      (segment_join (segment_join cell3982464 cell3986560) (segment_join cell3990656 cell3994752)))

/-- Join adjacent theta certificates from 3998848 to 4000000 at their common bounds. -/
private theorem segment_3998848_4000000 :
    ThetaLowerSegment 3998848 4000000 (99887974937 / 25000) (39965831043 / 10000) := by
  exact (segment_join cell3998848 cell3999872)

/-- Join adjacent theta certificates from 3966080 to 4000000 at their common bounds. -/
private theorem segment_3966080_4000000 :
    ThetaLowerSegment 3966080 4000000 (396308894311 / 100000) (39965831043 / 10000) := by
  exact (segment_join segment_3966080_3998848 segment_3998848_4000000)

/-- Join adjacent theta certificates from 3835008 to 4000000 at their common bounds. -/
private theorem segment_3835008_4000000 :
    ThetaLowerSegment 3835008 4000000 (191607525863 / 50000) (39965831043 / 10000) := by
  exact (segment_join segment_3835008_3966080 segment_3966080_4000000)

/-- Join adjacent theta certificates from 3572864 to 4000000 at their common bounds. -/
private theorem segment_3572864_4000000 :
    ThetaLowerSegment 3572864 4000000 (356923405677 / 100000) (39965831043 / 10000) := by
  exact (segment_join segment_3572864_3835008 segment_3835008_4000000)

/-- Join adjacent theta certificates from 3048576 to 4000000 at their common bounds. -/
private theorem segment_3048576_4000000 :
    ThetaLowerSegment 3048576 4000000 (76138225353 / 25000) (39965831043 / 10000) := by
  exact (segment_join segment_3048576_3572864 segment_3572864_4000000)

/-- The verified prime counts propagate the entry bound across this closed interval. -/
theorem theta_segment_2000000_4000000 :
    ThetaLowerSegment 2000000 4000000 (39958899001 / 20000) (39965831043 / 10000) := by
  exact (segment_join segment_2000000_3048576 segment_3048576_4000000)

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
