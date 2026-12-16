/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis8192

/-! # Packed theta tiles from 17973824 to 18498112 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 991 primes in (17973824, 17990208].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell17973824 :
    ThetaTickBand 8 17973824 17990208 17970219428777936518 17986773515781818099 := by
  exact
    tick_tile 991 4239 (by decide)
      (packed_gain_8192 17973824 17990208 11 991 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 974 primes in (17990208, 18006592].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell17990208 :
    ThetaTickBand 8 17990208 18006592 17986773515781818099 18003044514904263669 := by
  exact
    tick_tile 974 4241 (by decide)
      (packed_gain_8192 17990208 18006592 11 974 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 972 primes in (18006592, 18022976].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell18006592 :
    ThetaTickBand 8 18006592 18022976 18003044514904263669 18019282988082582093 := by
  exact
    tick_tile 972 4243 (by decide)
      (packed_gain_8192 18006592 18022976 11 972 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 967 primes in (18022976, 18039360].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell18022976 :
    ThetaTickBand 8 18022976 18039360 18019282988082582093 18035438809383971977 := by
  exact
    tick_tile 967 4245 (by decide)
      (packed_gain_8192 18022976 18039360 11 967 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 964 primes in (18039360, 18055744].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell18039360 :
    ThetaTickBand 8 18039360 18055744 18035438809383971977 18051545385034080953 := by
  exact
    tick_tile 964 4247 (by decide)
      (packed_gain_8192 18039360 18055744 11 964 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 961 primes in (18055744, 18072128].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell18055744 :
    ThetaTickBand 8 18055744 18072128 18051545385034080953 18067602708769908932 := by
  exact
    tick_tile 961 4249 (by decide)
      (packed_gain_8192 18055744 18072128 11 961 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 945 primes in (18072128, 18088512].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell18072128 :
    ThetaTickBand 8 18072128 18088512 18067602708769908932 18083393545888918997 := by
  exact
    tick_tile 945 4251 (by decide)
      (packed_gain_8192 18072128 18088512 11 945 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1015 primes in (18088512, 18104896].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell18088512 :
    ThetaTickBand 8 18088512 18104896 18083393545888918997 18100354994230182752 := by
  exact
    tick_tile 1015 4253 (by decide)
      (packed_gain_8192 18088512 18104896 11 1015 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 974 primes in (18104896, 18121280].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell18104896 :
    ThetaTickBand 8 18104896 18121280 18100354994230182752 18116632181938424512 := by
  exact
    tick_tile 974 4254 (by decide)
      (packed_gain_8192 18104896 18121280 11 974 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 970 primes in (18121280, 18137664].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell18121280 :
    ThetaTickBand 8 18121280 18137664 18116632181938424512 18132843400055112932 := by
  exact
    tick_tile 970 4256 (by decide)
      (packed_gain_8192 18121280 18137664 11 970 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 976 primes in (18137664, 18154048].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell18137664 :
    ThetaTickBand 8 18137664 18154048 18132843400055112932 18149155775524320212 := by
  exact
    tick_tile 976 4258 (by decide)
      (packed_gain_8192 18137664 18154048 11 976 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 966 primes in (18154048, 18170432].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell18154048 :
    ThetaTickBand 8 18154048 18170432 18149155775524320212 18165301887924855014 := by
  exact
    tick_tile 966 4260 (by decide)
      (packed_gain_8192 18154048 18170432 11 966 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 960 primes in (18170432, 18186816].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell18170432 :
    ThetaTickBand 8 18170432 18186816 18165301887924855014 18181348579612177574 := by
  exact
    tick_tile 960 4262 (by decide)
      (packed_gain_8192 18170432 18186816 11 960 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 974 primes in (18186816, 18203200].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell18186816 :
    ThetaTickBand 8 18186816 18203200 18181348579612177574 18197630163054454426 := by
  exact
    tick_tile 974 4264 (by decide)
      (packed_gain_8192 18186816 18203200 11 974 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 984 primes in (18203200, 18219584].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell18203200 :
    ThetaTickBand 8 18203200 18219584 18197630163054454426 18214079794223565898 := by
  exact
    tick_tile 984 4266 (by decide)
      (packed_gain_8192 18203200 18219584 11 984 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1006 primes in (18219584, 18235968].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell18219584 :
    ThetaTickBand 8 18219584 18235968 18214079794223565898 18230898106330399938 := by
  exact
    tick_tile 1006 4268 (by decide)
      (packed_gain_8192 18219584 18235968 11 1006 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 993 primes in (18235968, 18252352].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell18235968 :
    ThetaTickBand 8 18235968 18252352 18230898106330399938 18247499976486332223 := by
  exact
    tick_tile 993 4270 (by decide)
      (packed_gain_8192 18235968 18252352 11 993 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1021 primes in (18252352, 18268736].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell18252352 :
    ThetaTickBand 8 18252352 18268736 18247499976486332223 18264570892306112056 := by
  exact
    tick_tile 1021 4272 (by decide)
      (packed_gain_8192 18252352 18268736 11 1021 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 977 primes in (18268736, 18285120].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell18268736 :
    ThetaTickBand 8 18268736 18285120 18264570892306112056 18280907013002259404 := by
  exact
    tick_tile 977 4274 (by decide)
      (packed_gain_8192 18268736 18285120 11 977 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 968 primes in (18285120, 18301504].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell18285120 :
    ThetaTickBand 8 18285120 18301504 18280907013002259404 18297093514617083868 := by
  exact
    tick_tile 968 4276 (by decide)
      (packed_gain_8192 18285120 18301504 11 968 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1001 primes in (18301504, 18317888].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell18301504 :
    ThetaTickBand 8 18301504 18317888 18297093514617083868 18313832724693766962 := by
  exact
    tick_tile 1001 4278 (by decide)
      (packed_gain_8192 18301504 18317888 11 1001 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1002 primes in (18317888, 18334272].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell18317888 :
    ThetaTickBand 8 18317888 18334272 18313832724693766962 18330589553213392188 := by
  exact
    tick_tile 1002 4279 (by decide)
      (packed_gain_8192 18317888 18334272 11 1002 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 955 primes in (18334272, 18350656].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell18334272 :
    ThetaTickBand 8 18334272 18350656 18330589553213392188 18346561235913221213 := by
  exact
    tick_tile 955 4281 (by decide)
      (packed_gain_8192 18334272 18350656 11 955 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 947 primes in (18350656, 18367040].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell18350656 :
    ThetaTickBand 8 18350656 18367040 18346561235913221213 18362399977472642800 := by
  exact
    tick_tile 947 4283 (by decide)
      (packed_gain_8192 18350656 18367040 11 947 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 981 primes in (18367040, 18383424].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell18367040 :
    ThetaTickBand 8 18367040 18383424 18362399977472642800 18378808250486361640 := by
  exact
    tick_tile 981 4285 (by decide)
      (packed_gain_8192 18367040 18383424 11 981 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 973 primes in (18383424, 18399808].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell18383424 :
    ThetaTickBand 8 18383424 18399808 18378808250486361640 18395083582512813558 := by
  exact
    tick_tile 973 4287 (by decide)
      (packed_gain_8192 18383424 18399808 11 973 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1009 primes in (18399808, 18416192].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell18399808 :
    ThetaTickBand 8 18399808 18416192 18395083582512813558 18411961983950941440 := by
  exact
    tick_tile 1009 4289 (by decide)
      (packed_gain_8192 18399808 18416192 11 1009 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 946 primes in (18416192, 18432576].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell18416192 :
    ThetaTickBand 8 18416192 18432576 18411961983950941440 18427787372766695496 := by
  exact
    tick_tile 946 4291 (by decide)
      (packed_gain_8192 18416192 18432576 11 946 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1003 primes in (18432576, 18448960].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell18432576 :
    ThetaTickBand 8 18432576 18448960 18427787372766695496 18444567191718660836 := by
  exact
    tick_tile 1003 4293 (by decide)
      (packed_gain_8192 18432576 18448960 11 1003 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 976 primes in (18448960, 18465344].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell18448960 :
    ThetaTickBand 8 18448960 18465344 18444567191718660836 18460896177780838916 := by
  exact
    tick_tile 976 4295 (by decide)
      (packed_gain_8192 18448960 18465344 11 976 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 934 primes in (18465344, 18481728].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell18465344 :
    ThetaTickBand 8 18465344 18481728 18460896177780838916 18476523311128381640 := by
  exact
    tick_tile 934 4297 (by decide)
      (packed_gain_8192 18465344 18481728 11 934 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 981 primes in (18481728, 18498112].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell18481728 :
    ThetaTickBand 8 18481728 18498112 18476523311128381640 18492937690565157509 := by
  exact
    tick_tile 981 4299 (by decide)
      (packed_gain_8192 18481728 18498112 11 981 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [17973824, 18498112] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window17973824 :
    ThetaTickBand 8 17973824 18498112 17970219428777936518 18492937690565157509 := by
  have hllll := tick_join cell17973824 cell17990208
  have hlllr := tick_join cell18006592 cell18022976
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell18039360 cell18055744
  have hllrr := tick_join cell18072128 cell18088512
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell18104896 cell18121280
  have hlrlr := tick_join cell18137664 cell18154048
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell18170432 cell18186816
  have hlrrr := tick_join cell18203200 cell18219584
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell18235968 cell18252352
  have hrllr := tick_join cell18268736 cell18285120
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell18301504 cell18317888
  have hrlrr := tick_join cell18334272 cell18350656
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell18367040 cell18383424
  have hrrlr := tick_join cell18399808 cell18416192
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell18432576 cell18448960
  have hrrrr := tick_join cell18465344 cell18481728
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
