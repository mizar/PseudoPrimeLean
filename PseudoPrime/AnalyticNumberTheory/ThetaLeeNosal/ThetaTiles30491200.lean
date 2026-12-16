/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis8192

/-! # Packed theta tiles from 30491200 to 31539776 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 1904 primes in (30491200, 30523968].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell30491200 :
    ThetaTickBand 9 30491200 30523968 30485580039056533297 30518391573321719057 := by
  exact
    tick_tile 1904 5521 (by decide)
      (packed_gain_8192 30491200 30523968 12 1904 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1902 primes in (30523968, 30556736].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell30523968 :
    ThetaTickBand 9 30523968 30556736 30518391573321719057 30551170684593949877 := by
  exact
    tick_tile 1902 5524 (by decide)
      (packed_gain_8192 30523968 30556736 12 1902 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1922 primes in (30556736, 30589504].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell30556736 :
    ThetaTickBand 9 30556736 30589504 30551170684593949877 30584296538475412791 := by
  exact
    tick_tile 1922 5527 (by decide)
      (packed_gain_8192 30556736 30589504 12 1922 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1925 primes in (30589504, 30622272].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell30589504 :
    ThetaTickBand 9 30589504 30622272 30584296538475412791 30617476160781573891 := by
  exact
    tick_tile 1925 5530 (by decide)
      (packed_gain_8192 30589504 30622272 12 1925 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1939 primes in (30622272, 30655040].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell30622272 :
    ThetaTickBand 9 30622272 30655040 30617476160781573891 30650899165322548576 := by
  exact
    tick_tile 1939 5533 (by decide)
      (packed_gain_8192 30622272 30655040 12 1939 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1920 primes in (30655040, 30687808].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell30655040 :
    ThetaTickBand 9 30655040 30687808 30650899165322548576 30683996715660851296 := by
  exact
    tick_tile 1920 5536 (by decide)
      (packed_gain_8192 30655040 30687808 12 1920 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1889 primes in (30687808, 30720576].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell30687808 :
    ThetaTickBand 9 30687808 30720576 30683996715660851296 30716561896441503421 := by
  exact
    tick_tile 1889 5539 (by decide)
      (packed_gain_8192 30687808 30720576 12 1889 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1888 primes in (30720576, 30753344].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell30720576 :
    ThetaTickBand 9 30720576 30753344 30716561896441503421 30749111852559657917 := by
  exact
    tick_tile 1888 5542 (by decide)
      (packed_gain_8192 30720576 30753344 12 1888 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1892 primes in (30753344, 30786112].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell30753344 :
    ThetaTickBand 9 30753344 30786112 30749111852559657917 30781732787233980681 := by
  exact
    tick_tile 1892 5545 (by decide)
      (packed_gain_8192 30753344 30786112 12 1892 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1891 primes in (30786112, 30818880].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell30786112 :
    ThetaTickBand 9 30786112 30818880 30781732787233980681 30814338493922453931 := by
  exact
    tick_tile 1891 5548 (by decide)
      (packed_gain_8192 30786112 30818880 12 1891 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1910 primes in (30818880, 30851648].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell30818880 :
    ThetaTickBand 9 30818880 30851648 30814338493922453931 30847273841045584241 := by
  exact
    tick_tile 1910 5551 (by decide)
      (packed_gain_8192 30818880 30851648 12 1910 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1938 primes in (30851648, 30884416].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell30851648 :
    ThetaTickBand 9 30851648 30884416 30847273841045584241 30880694069078796761 := by
  exact
    tick_tile 1938 5554 (by decide)
      (packed_gain_8192 30851648 30884416 12 1938 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1912 primes in (30884416, 30917184].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell30884416 :
    ThetaTickBand 9 30884416 30917184 30880694069078796761 30913667964142625825 := by
  exact
    tick_tile 1912 5557 (by decide)
      (packed_gain_8192 30884416 30917184 12 1912 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1880 primes in (30917184, 30949952].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell30917184 :
    ThetaTickBand 9 30917184 30949952 30913667964142625825 30946091987932002385 := by
  exact
    tick_tile 1880 5560 (by decide)
      (packed_gain_8192 30917184 30949952 12 1880 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1865 primes in (30949952, 30982720].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell30949952 :
    ThetaTickBand 9 30949952 30982720 30946091987932002385 30978259287873427375 := by
  exact
    tick_tile 1865 5563 (by decide)
      (packed_gain_8192 30949952 30982720 12 1865 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1891 primes in (30982720, 31015488].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell30982720 :
    ThetaTickBand 9 30982720 31015488 30978259287873427375 31010877033765665836 := by
  exact
    tick_tile 1891 5566 (by decide)
      (packed_gain_8192 30982720 31015488 12 1891 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1874 primes in (31015488, 31048256].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell31015488 :
    ThetaTickBand 9 31015488 31048256 31010877033765665836 31043203528601395958 := by
  exact
    tick_tile 1874 5569 (by decide)
      (packed_gain_8192 31015488 31048256 12 1874 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1880 primes in (31048256, 31081024].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell31048256 :
    ThetaTickBand 9 31048256 31081024 31043203528601395958 31075635508579931318 := by
  exact
    tick_tile 1880 5572 (by decide)
      (packed_gain_8192 31048256 31081024 12 1880 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1864 primes in (31081024, 31113792].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell31081024 :
    ThetaTickBand 9 31081024 31113792 31075635508579931318 31107793437880240310 := by
  exact
    tick_tile 1864 5575 (by decide)
      (packed_gain_8192 31081024 31113792 12 1864 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1937 primes in (31113792, 31146560].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell31113792 :
    ThetaTickBand 9 31113792 31146560 31107793437880240310 31141212812064511450 := by
  exact
    tick_tile 1937 5577 (by decide)
      (packed_gain_8192 31113792 31146560 12 1937 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1864 primes in (31146560, 31179328].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell31146560 :
    ThetaTickBand 9 31146560 31179328 31141212812064511450 31173374667434992650 := by
  exact
    tick_tile 1864 5580 (by decide)
      (packed_gain_8192 31146560 31179328 12 1864 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1879 primes in (31179328, 31212096].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell31179328 :
    ThetaTickBand 9 31179328 31212096 31173374667434992650 31205797311688517014 := by
  exact
    tick_tile 1879 5583 (by decide)
      (packed_gain_8192 31179328 31212096 12 1879 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1915 primes in (31212096, 31244864].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell31212096 :
    ThetaTickBand 9 31212096 31244864 31205797311688517014 31238843156879683899 := by
  exact
    tick_tile 1915 5586 (by decide)
      (packed_gain_8192 31212096 31244864 12 1915 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1878 primes in (31244864, 31277632].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell31244864 :
    ThetaTickBand 9 31244864 31277632 31238843156879683899 31271252488780795701 := by
  exact
    tick_tile 1878 5589 (by decide)
      (packed_gain_8192 31244864 31277632 12 1878 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1935 primes in (31277632, 31310400].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell31277632 :
    ThetaTickBand 9 31277632 31310400 31271252488780795701 31304647518536100426 := by
  exact
    tick_tile 1935 5592 (by decide)
      (packed_gain_8192 31277632 31310400 12 1935 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1920 primes in (31310400, 31343168].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell31310400 :
    ThetaTickBand 9 31310400 31343168 31304647518536100426 31337785682252098506 := by
  exact
    tick_tile 1920 5595 (by decide)
      (packed_gain_8192 31310400 31343168 12 1920 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1870 primes in (31343168, 31375936].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell31343168 :
    ThetaTickBand 9 31343168 31375936 31337785682252098506 31370062828668633636 := by
  exact
    tick_tile 1870 5598 (by decide)
      (packed_gain_8192 31343168 31375936 12 1870 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1898 primes in (31375936, 31408704].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell31375936 :
    ThetaTickBand 9 31375936 31408704 31370062828668633636 31402825252123638464 := by
  exact
    tick_tile 1898 5601 (by decide)
      (packed_gain_8192 31375936 31408704 12 1898 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1886 primes in (31408704, 31441472].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell31408704 :
    ThetaTickBand 9 31408704 31441472 31402825252123638464 31435382505183369124 := by
  exact
    tick_tile 1886 5604 (by decide)
      (packed_gain_8192 31408704 31441472 12 1886 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1867 primes in (31441472, 31474240].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell31441472 :
    ThetaTickBand 9 31441472 31474240 31435382505183369124 31467613715240515381 := by
  exact
    tick_tile 1867 5607 (by decide)
      (packed_gain_8192 31441472 31474240 12 1867 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1865 primes in (31474240, 31507008].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell31474240 :
    ThetaTickBand 9 31474240 31507008 31467613715240515381 31499812343424439081 := by
  exact
    tick_tile 1865 5610 (by decide)
      (packed_gain_8192 31474240 31507008 12 1865 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1875 primes in (31507008, 31539776].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell31507008 :
    ThetaTickBand 9 31507008 31539776 31499812343424439081 31532185569463007206 := by
  exact
    tick_tile 1875 5613 (by decide)
      (packed_gain_8192 31507008 31539776 12 1875 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [30491200, 31539776] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window30491200 :
    ThetaTickBand 9 30491200 31539776 30485580039056533297 31532185569463007206 := by
  have hllll := tick_join cell30491200 cell30523968
  have hlllr := tick_join cell30556736 cell30589504
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell30622272 cell30655040
  have hllrr := tick_join cell30687808 cell30720576
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell30753344 cell30786112
  have hlrlr := tick_join cell30818880 cell30851648
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell30884416 cell30917184
  have hlrrr := tick_join cell30949952 cell30982720
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell31015488 cell31048256
  have hrllr := tick_join cell31081024 cell31113792
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell31146560 cell31179328
  have hrlrr := tick_join cell31212096 cell31244864
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell31277632 cell31310400
  have hrrlr := tick_join cell31343168 cell31375936
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell31408704 cell31441472
  have hrrrr := tick_join cell31474240 cell31507008
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
