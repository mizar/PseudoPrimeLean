/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis8192

/-! # Packed theta tiles from 28394048 to 29442624 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 1899 primes in (28394048, 28426816].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell28394048 :
    ThetaTickBand 9 28394048 28426816 28387437546383785301 28420027595875044851 := by
  exact
    tick_tile 1899 5328 (by decide)
      (packed_gain_8192 28394048 28426816 12 1899 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1922 primes in (28426816, 28459584].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell28426816 :
    ThetaTickBand 9 28426816 28459584 28420027595875044851 28453014581006191199 := by
  exact
    tick_tile 1922 5331 (by decide)
      (packed_gain_8192 28426816 28459584 12 1922 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1898 primes in (28459584, 28492352].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell28459584 :
    ThetaTickBand 9 28459584 28492352 28453014581006191199 28485591844438668547 := by
  exact
    tick_tile 1898 5334 (by decide)
      (packed_gain_8192 28459584 28492352 12 1898 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1956 primes in (28492352, 28525120].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell28492352 :
    ThetaTickBand 9 28492352 28525120 28485591844438668547 28519166870350955803 := by
  exact
    tick_tile 1956 5337 (by decide)
      (packed_gain_8192 28492352 28525120 12 1956 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1897 primes in (28525120, 28557888].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell28525120 :
    ThetaTickBand 9 28525120 28557888 28519166870350955803 28551731332949047598 := by
  exact
    tick_tile 1897 5340 (by decide)
      (packed_gain_8192 28525120 28557888 12 1897 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1914 primes in (28557888, 28590656].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell28557888 :
    ThetaTickBand 9 28557888 28590656 28551731332949047598 28584589819855803812 := by
  exact
    tick_tile 1914 5343 (by decide)
      (packed_gain_8192 28557888 28590656 12 1914 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1899 primes in (28590656, 28623424].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell28590656 :
    ThetaTickBand 9 28590656 28623424 28584589819855803812 28617192972630556136 := by
  exact
    tick_tile 1899 5347 (by decide)
      (packed_gain_8192 28590656 28623424 12 1899 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1927 primes in (28623424, 28656192].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell28623424 :
    ThetaTickBand 9 28623424 28656192 28617192972630556136 28650279052976842679 := by
  exact
    tick_tile 1927 5350 (by decide)
      (packed_gain_8192 28623424 28656192 12 1927 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1925 primes in (28656192, 28688960].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell28656192 :
    ThetaTickBand 9 28656192 28688960 28650279052976842679 28683332996028876429 := by
  exact
    tick_tile 1925 5353 (by decide)
      (packed_gain_8192 28656192 28688960 12 1925 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1860 primes in (28688960, 28721728].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell28688960 :
    ThetaTickBand 9 28688960 28721728 28683332996028876429 28715272957238848569 := by
  exact
    tick_tile 1860 5356 (by decide)
      (packed_gain_8192 28688960 28721728 12 1860 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1928 primes in (28721728, 28754496].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell28721728 :
    ThetaTickBand 9 28721728 28754496 28715272957238848569 28748382816398705337 := by
  exact
    tick_tile 1928 5359 (by decide)
      (packed_gain_8192 28721728 28754496 12 1928 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1861 primes in (28754496, 28787264].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell28754496 :
    ThetaTickBand 9 28754496 28787264 28748382816398705337 28780344195089046218 := by
  exact
    tick_tile 1861 5362 (by decide)
      (packed_gain_8192 28754496 28787264 12 1861 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1873 primes in (28787264, 28820032].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell28787264 :
    ThetaTickBand 9 28787264 28820032 28780344195089046218 28812513798073783180 := by
  exact
    tick_tile 1873 5365 (by decide)
      (packed_gain_8192 28787264 28820032 12 1873 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1922 primes in (28820032, 28852800].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell28820032 :
    ThetaTickBand 9 28820032 28852800 28812513798073783180 28845527183590969930 := by
  exact
    tick_tile 1922 5368 (by decide)
      (packed_gain_8192 28820032 28852800 12 1922 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1922 primes in (28852800, 28885568].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell28852800 :
    ThetaTickBand 9 28852800 28885568 28845527183590969930 28878542756817868176 := by
  exact
    tick_tile 1922 5371 (by decide)
      (packed_gain_8192 28852800 28885568 12 1922 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1919 primes in (28885568, 28918336].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell28885568 :
    ThetaTickBand 9 28885568 28918336 28878542756817868176 28911508975052178078 := by
  exact
    tick_tile 1919 5374 (by decide)
      (packed_gain_8192 28885568 28918336 12 1919 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1895 primes in (28918336, 28951104].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell28918336 :
    ThetaTickBand 9 28918336 28951104 28911508975052178078 28944065049294866223 := by
  exact
    tick_tile 1895 5377 (by decide)
      (packed_gain_8192 28918336 28951104 12 1895 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1891 primes in (28951104, 28983872].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell28951104 :
    ThetaTickBand 9 28951104 28983872 28944065049294866223 28976554545086965525 := by
  exact
    tick_tile 1891 5380 (by decide)
      (packed_gain_8192 28951104 28983872 12 1891 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1925 primes in (28983872, 29016640].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell28983872 :
    ThetaTickBand 9 28983872 29016640 28976554545086965525 29009630376433927775 := by
  exact
    tick_tile 1925 5383 (by decide)
      (packed_gain_8192 28983872 29016640 12 1925 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1911 primes in (29016640, 29049408].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell29016640 :
    ThetaTickBand 9 29016640 29049408 29009630376433927775 29042467815489129920 := by
  exact
    tick_tile 1911 5386 (by decide)
      (packed_gain_8192 29016640 29049408 12 1911 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1874 primes in (29049408, 29082176].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell29049408 :
    ThetaTickBand 9 29049408 29082176 29042467815489129920 29074671584470037846 := by
  exact
    tick_tile 1874 5389 (by decide)
      (packed_gain_8192 29049408 29082176 12 1874 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1907 primes in (29082176, 29114944].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell29082176 :
    ThetaTickBand 9 29082176 29114944 29074671584470037846 29107444591996665506 := by
  exact
    tick_tile 1907 5392 (by decide)
      (packed_gain_8192 29082176 29114944 12 1907 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1885 primes in (29114944, 29147712].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell29114944 :
    ThetaTickBand 9 29114944 29147712 29107444591996665506 29139841638064573521 := by
  exact
    tick_tile 1885 5395 (by decide)
      (packed_gain_8192 29114944 29147712 12 1885 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1894 primes in (29147712, 29180480].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell29147712 :
    ThetaTickBand 9 29147712 29180480 29139841638064573521 29172395495206893371 := by
  exact
    tick_tile 1894 5398 (by decide)
      (packed_gain_8192 29147712 29180480 12 1894 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1928 primes in (29180480, 29213248].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell29180480 :
    ThetaTickBand 9 29180480 29213248 29172395495206893371 29205535906460846091 := by
  exact
    tick_tile 1928 5401 (by decide)
      (packed_gain_8192 29180480 29213248 12 1928 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1844 primes in (29213248, 29246016].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell29213248 :
    ThetaTickBand 9 29213248 29246016 29205535906460846091 29237234510095438655 := by
  exact
    tick_tile 1844 5404 (by decide)
      (packed_gain_8192 29213248 29246016 12 1844 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1923 primes in (29246016, 29278784].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell29246016 :
    ThetaTickBand 9 29246016 29278784 29237234510095438655 29270293289552808428 := by
  exact
    tick_tile 1923 5407 (by decide)
      (packed_gain_8192 29246016 29278784 12 1923 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1959 primes in (29278784, 29311552].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell29278784 :
    ThetaTickBand 9 29278784 29311552 29270293289552808428 29303973147322814810 := by
  exact
    tick_tile 1959 5410 (by decide)
      (packed_gain_8192 29278784 29311552 12 1959 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1909 primes in (29311552, 29344320].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell29311552 :
    ThetaTickBand 9 29311552 29344320 29303973147322814810 29336795521229705617 := by
  exact
    tick_tile 1909 5414 (by decide)
      (packed_gain_8192 29311552 29344320 12 1909 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1968 primes in (29344320, 29377088].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell29344320 :
    ThetaTickBand 9 29344320 29377088 29336795521229705617 29370634509291990385 := by
  exact
    tick_tile 1968 5417 (by decide)
      (packed_gain_8192 29344320 29377088 12 1968 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1862 primes in (29377088, 29409856].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell29377088 :
    ThetaTickBand 9 29377088 29409856 29370634509291990385 29402652950375326477 := by
  exact
    tick_tile 1862 5420 (by decide)
      (packed_gain_8192 29377088 29409856 12 1862 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1862 primes in (29409856, 29442624].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell29409856 :
    ThetaTickBand 9 29409856 29442624 29402652950375326477 29434673467223556023 := by
  exact
    tick_tile 1862 5423 (by decide)
      (packed_gain_8192 29409856 29442624 12 1862 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [28394048, 29442624] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window28394048 :
    ThetaTickBand 9 28394048 29442624 28387437546383785301 29434673467223556023 := by
  have hllll := tick_join cell28394048 cell28426816
  have hlllr := tick_join cell28459584 cell28492352
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell28525120 cell28557888
  have hllrr := tick_join cell28590656 cell28623424
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell28656192 cell28688960
  have hlrlr := tick_join cell28721728 cell28754496
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell28787264 cell28820032
  have hlrrr := tick_join cell28852800 cell28885568
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell28918336 cell28951104
  have hrllr := tick_join cell28983872 cell29016640
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell29049408 cell29082176
  have hrlrr := tick_join cell29114944 cell29147712
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell29180480 cell29213248
  have hrrlr := tick_join cell29246016 cell29278784
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell29311552 cell29344320
  have hrrrr := tick_join cell29377088 cell29409856
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
