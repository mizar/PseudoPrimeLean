/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis8192

/-! # Packed theta tiles from 22102592 to 23151168 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 1919 primes in (22102592, 22135360].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell22102592 :
    ThetaTickBand 9 22102592 22135360 22097425075278662447 22129877678493413191 := by
  exact
    tick_tile 1919 4701 (by decide)
      (packed_gain_8192 22102592 22135360 12 1919 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1939 primes in (22135360, 22168128].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell22135360 :
    ThetaTickBand 9 22135360 22168128 22129877678493413191 22162671378276574564 := by
  exact
    tick_tile 1939 4704 (by decide)
      (packed_gain_8192 22135360 22168128 12 1939 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1900 primes in (22168128, 22200896].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell22168128 :
    ThetaTickBand 9 22168128 22200896 22162671378276574564 22194808293750311664 := by
  exact
    tick_tile 1900 4708 (by decide)
      (packed_gain_8192 22168128 22200896 12 1900 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1902 primes in (22200896, 22233664].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell22200896 :
    ThetaTickBand 9 22200896 22233664 22194808293750311664 22226981846780029134 := by
  exact
    tick_tile 1902 4711 (by decide)
      (packed_gain_8192 22200896 22233664 12 1902 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1941 primes in (22233664, 22266432].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell22233664 :
    ThetaTickBand 9 22233664 22266432 22226981846780029134 22259817972415723887 := by
  exact
    tick_tile 1941 4715 (by decide)
      (packed_gain_8192 22233664 22266432 12 1941 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1924 primes in (22266432, 22299200].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell22266432 :
    ThetaTickBand 9 22266432 22299200 22259817972415723887 22292369340245377859 := by
  exact
    tick_tile 1924 4718 (by decide)
      (packed_gain_8192 22266432 22299200 12 1924 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1964 primes in (22299200, 22331968].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell22299200 :
    ThetaTickBand 9 22299200 22331968 22292369340245377859 22325600339438469767 := by
  exact
    tick_tile 1964 4722 (by decide)
      (packed_gain_8192 22299200 22331968 12 1964 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1891 primes in (22331968, 22364736].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell22331968 :
    ThetaTickBand 9 22331968 22364736 22325600339438469767 22357598950428413859 := by
  exact
    tick_tile 1891 4725 (by decide)
      (packed_gain_8192 22331968 22364736 12 1891 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1918 primes in (22364736, 22397504].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell22364736 :
    ThetaTickBand 9 22364736 22397504 22357598950428413859 22390057254315662959 := by
  exact
    tick_tile 1918 4729 (by decide)
      (packed_gain_8192 22364736 22397504 12 1918 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1940 primes in (22397504, 22430272].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell22397504 :
    ThetaTickBand 9 22397504 22430272 22390057254315662959 22422890703660281299 := by
  exact
    tick_tile 1940 4732 (by decide)
      (packed_gain_8192 22397504 22430272 12 1940 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1913 primes in (22430272, 22463040].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell22430272 :
    ThetaTickBand 9 22430272 22463040 22422890703660281299 22455269988444753984 := by
  exact
    tick_tile 1913 4736 (by decide)
      (packed_gain_8192 22430272 22463040 12 1913 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1942 primes in (22463040, 22495808].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell22463040 :
    ThetaTickBand 9 22463040 22495808 22455269988444753984 22488142958806489926 := by
  exact
    tick_tile 1942 4739 (by decide)
      (packed_gain_8192 22463040 22495808 12 1942 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1950 primes in (22495808, 22528576].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell22495808 :
    ThetaTickBand 9 22495808 22528576 22488142958806489926 22521154189457581476 := by
  exact
    tick_tile 1950 4742 (by decide)
      (packed_gain_8192 22495808 22528576 12 1950 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1956 primes in (22528576, 22561344].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell22528576 :
    ThetaTickBand 9 22528576 22561344 22521154189457581476 22554269838792907356 := by
  exact
    tick_tile 1956 4746 (by decide)
      (packed_gain_8192 22528576 22561344 12 1956 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1964 primes in (22561344, 22594112].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell22561344 :
    ThetaTickBand 9 22561344 22594112 22554269838792907356 22587523792959094964 := by
  exact
    tick_tile 1964 4749 (by decide)
      (packed_gain_8192 22561344 22594112 12 1964 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1949 primes in (22594112, 22626880].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell22594112 :
    ThetaTickBand 9 22594112 22626880 22587523792959094964 22620526599555870785 := by
  exact
    tick_tile 1949 4753 (by decide)
      (packed_gain_8192 22594112 22626880 12 1949 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1887 primes in (22626880, 22659648].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell22626880 :
    ThetaTickBand 9 22626880 22659648 22620526599555870785 22652482282448535668 := by
  exact
    tick_tile 1887 4756 (by decide)
      (packed_gain_8192 22626880 22659648 12 1887 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1963 primes in (22659648, 22692416].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell22659648 :
    ThetaTickBand 9 22659648 22692416 22652482282448535668 22685727839357956485 := by
  exact
    tick_tile 1963 4760 (by decide)
      (packed_gain_8192 22659648 22692416 12 1963 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1943 primes in (22692416, 22725184].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell22692416 :
    ThetaTickBand 9 22692416 22725184 22685727839357956485 22718637481979080911 := by
  exact
    tick_tile 1943 4763 (by decide)
      (packed_gain_8192 22692416 22725184 12 1943 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1950 primes in (22725184, 22757952].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell22725184 :
    ThetaTickBand 9 22725184 22757952 22718637481979080911 22751668501020637161 := by
  exact
    tick_tile 1950 4767 (by decide)
      (packed_gain_8192 22725184 22757952 12 1950 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1916 primes in (22757952, 22790720].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell22757952 :
    ThetaTickBand 9 22757952 22790720 22751668501020637161 22784126355127774517 := by
  exact
    tick_tile 1916 4770 (by decide)
      (packed_gain_8192 22757952 22790720 12 1916 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1911 primes in (22790720, 22823488].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell22790720 :
    ThetaTickBand 9 22790720 22823488 22784126355127774517 22816502256395096675 := by
  exact
    tick_tile 1911 4773 (by decide)
      (packed_gain_8192 22790720 22823488 12 1911 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1957 primes in (22823488, 22856256].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell22823488 :
    ThetaTickBand 9 22823488 22856256 22816502256395096675 22849660294715036077 := by
  exact
    tick_tile 1957 4777 (by decide)
      (packed_gain_8192 22823488 22856256 12 1957 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1940 primes in (22856256, 22889024].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell22856256 :
    ThetaTickBand 9 22856256 22889024 22849660294715036077 22882533079741970117 := by
  exact
    tick_tile 1940 4780 (by decide)
      (packed_gain_8192 22856256 22889024 12 1940 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1948 primes in (22889024, 22921792].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell22889024 :
    ThetaTickBand 9 22889024 22921792 22882533079741970117 22915544212814310381 := by
  exact
    tick_tile 1948 4784 (by decide)
      (packed_gain_8192 22889024 22921792 12 1948 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1923 primes in (22921792, 22954560].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell22921792 :
    ThetaTickBand 9 22921792 22954560 22915544212814310381 22948134442013074824 := by
  exact
    tick_tile 1923 4787 (by decide)
      (packed_gain_8192 22921792 22954560 12 1923 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1928 primes in (22954560, 22987328].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell22954560 :
    ThetaTickBand 9 22954560 22987328 22948134442013074824 22980812162573485504 := by
  exact
    tick_tile 1928 4791 (by decide)
      (packed_gain_8192 22954560 22987328 12 1928 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1969 primes in (22987328, 23020096].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell22987328 :
    ThetaTickBand 9 22987328 23020096 22980812162573485504 23014187600935095442 := by
  exact
    tick_tile 1969 4794 (by decide)
      (packed_gain_8192 22987328 23020096 12 1969 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1951 primes in (23020096, 23052864].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell23020096 :
    ThetaTickBand 9 23020096 23052864 23014187600935095442 23047260709154599931 := by
  exact
    tick_tile 1951 4797 (by decide)
      (packed_gain_8192 23020096 23052864 12 1951 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1909 primes in (23052864, 23085632].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell23052864 :
    ThetaTickBand 9 23052864 23085632 23047260709154599931 23079624552765365272 := by
  exact
    tick_tile 1909 4801 (by decide)
      (packed_gain_8192 23052864 23085632 12 1909 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1918 primes in (23085632, 23118400].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell23085632 :
    ThetaTickBand 9 23085632 23118400 23079624552765365272 23112143707625100158 := by
  exact
    tick_tile 1918 4804 (by decide)
      (packed_gain_8192 23085632 23118400 12 1918 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1912 primes in (23118400, 23151168].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell23118400 :
    ThetaTickBand 9 23118400 23151168 23112143707625100158 23144563846142344126 := by
  exact
    tick_tile 1912 4808 (by decide)
      (packed_gain_8192 23118400 23151168 12 1912 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [22102592, 23151168] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window22102592 :
    ThetaTickBand 9 22102592 23151168 22097425075278662447 23144563846142344126 := by
  have hllll := tick_join cell22102592 cell22135360
  have hlllr := tick_join cell22168128 cell22200896
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell22233664 cell22266432
  have hllrr := tick_join cell22299200 cell22331968
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell22364736 cell22397504
  have hlrlr := tick_join cell22430272 cell22463040
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell22495808 cell22528576
  have hlrrr := tick_join cell22561344 cell22594112
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell22626880 cell22659648
  have hrllr := tick_join cell22692416 cell22725184
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell22757952 cell22790720
  have hrlrr := tick_join cell22823488 cell22856256
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell22889024 cell22921792
  have hrrlr := tick_join cell22954560 cell22987328
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell23020096 cell23052864
  have hrrrr := tick_join cell23085632 cell23118400
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
