/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis4096

/-! # Packed theta tiles from 15876672 to 16400960 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 992 primes in (15876672, 15893056].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell15876672 :
    ThetaTickBand 8 15876672 15893056 15871665460293836074 15888113178548749546 := by
  exact
    tick_tile 992 3984 (by decide)
      (packed_gain_4096 15876672 15893056 11 992 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 974 primes in (15893056, 15909440].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell15893056 :
    ThetaTickBand 8 15893056 15909440 15888113178548749546 15904263454809100470 := by
  exact
    tick_tile 974 3986 (by decide)
      (packed_gain_4096 15893056 15909440 11 974 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 994 primes in (15909440, 15925824].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell15909440 :
    ThetaTickBand 8 15909440 15925824 15904263454809100470 15920746382972619168 := by
  exact
    tick_tile 994 3988 (by decide)
      (packed_gain_4096 15909440 15925824 11 994 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 990 primes in (15925824, 15942208].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell15925824 :
    ThetaTickBand 8 15925824 15942208 15920746382972619168 15937164000304057788 := by
  exact
    tick_tile 990 3990 (by decide)
      (packed_gain_4096 15925824 15942208 11 990 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 981 primes in (15942208, 15958592].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell15942208 :
    ThetaTickBand 8 15942208 15958592 15937164000304057788 15953433375100761078 := by
  exact
    tick_tile 981 3992 (by decide)
      (packed_gain_4096 15942208 15958592 11 981 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 986 primes in (15958592, 15974976].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell15958592 :
    ThetaTickBand 8 15958592 15974976 15953433375100761078 15969786684899400670 := by
  exact
    tick_tile 986 3994 (by decide)
      (packed_gain_4096 15958592 15974976 11 986 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 988 primes in (15974976, 15991360].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell15974976 :
    ThetaTickBand 8 15974976 15991360 15969786684899400670 15986174179296103450 := by
  exact
    tick_tile 988 3996 (by decide)
      (packed_gain_4096 15974976 15991360 11 988 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 978 primes in (15991360, 16007744].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell15991360 :
    ThetaTickBand 8 15991360 16007744 15986174179296103450 16002396812129477212 := by
  exact
    tick_tile 978 3998 (by decide)
      (packed_gain_4096 15991360 16007744 11 978 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 985 primes in (16007744, 16024128].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell16007744 :
    ThetaTickBand 8 16007744 16024128 16002396812129477212 16018736566544730802 := by
  exact
    tick_tile 985 4000 (by decide)
      (packed_gain_4096 16007744 16024128 11 985 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 982 primes in (16024128, 16040512].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell16024128 :
    ThetaTickBand 8 16024128 16040512 16018736566544730802 16035027559775461870 := by
  exact
    tick_tile 982 4003 (by decide)
      (packed_gain_4096 16024128 16040512 11 982 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 957 primes in (16040512, 16056896].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell16040512 :
    ThetaTickBand 8 16040512 16056896 16035027559775461870 16050904790838516946 := by
  exact
    tick_tile 957 4005 (by decide)
      (packed_gain_4096 16040512 16056896 11 957 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1011 primes in (16056896, 16073280].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell16056896 :
    ThetaTickBand 8 16056896 16073280 16050904790838516946 16067678947926034804 := by
  exact
    tick_tile 1011 4007 (by decide)
      (packed_gain_4096 16056896 16073280 11 1011 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 990 primes in (16073280, 16089664].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell16073280 :
    ThetaTickBand 8 16073280 16089664 16067678947926034804 16084105690016554774 := by
  exact
    tick_tile 990 4009 (by decide)
      (packed_gain_4096 16073280 16089664 11 990 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 978 primes in (16089664, 16106048].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell16089664 :
    ThetaTickBand 8 16089664 16106048 16084105690016554774 16100334316448027428 := by
  exact
    tick_tile 978 4011 (by decide)
      (packed_gain_4096 16089664 16106048 11 978 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 988 primes in (16106048, 16122432].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell16106048 :
    ThetaTickBand 8 16106048 16122432 16100334316448027428 16116729885271976652 := by
  exact
    tick_tile 988 4013 (by decide)
      (packed_gain_4096 16106048 16122432 11 988 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 984 primes in (16122432, 16138816].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell16122432 :
    ThetaTickBand 8 16122432 16138816 16116729885271976652 16133060075687768364 := by
  exact
    tick_tile 984 4015 (by decide)
      (packed_gain_4096 16122432 16138816 11 984 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 985 primes in (16138816, 16155200].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell16138816 :
    ThetaTickBand 8 16138816 16155200 16133060075687768364 16149407862221161069 := by
  exact
    tick_tile 985 4017 (by decide)
      (packed_gain_4096 16138816 16155200 11 985 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 981 primes in (16155200, 16171584].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell16155200 :
    ThetaTickBand 8 16155200 16171584 16149407862221161069 16165690257107438662 := by
  exact
    tick_tile 981 4019 (by decide)
      (packed_gain_4096 16155200 16171584 11 981 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 958 primes in (16171584, 16187968].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell16171584 :
    ThetaTickBand 8 16171584 16187968 16165690257107438662 16181591874655863606 := by
  exact
    tick_tile 958 4021 (by decide)
      (packed_gain_4096 16171584 16187968 11 958 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1000 primes in (16187968, 16204352].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell16187968 :
    ThetaTickBand 8 16187968 16204352 16181591874655863606 16198191652844761606 := by
  exact
    tick_tile 1000 4023 (by decide)
      (packed_gain_4096 16187968 16204352 11 1000 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1016 primes in (16204352, 16220736].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell16204352 :
    ThetaTickBand 8 16204352 16220736 16198191652844761606 16215058055098521078 := by
  exact
    tick_tile 1016 4025 (by decide)
      (packed_gain_4096 16204352 16220736 11 1016 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 971 primes in (16220736, 16237120].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell16220736 :
    ThetaTickBand 8 16220736 16237120 16215058055098521078 16231178402899494020 := by
  exact
    tick_tile 971 4027 (by decide)
      (packed_gain_4096 16220736 16237120 11 971 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 992 primes in (16237120, 16253504].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell16237120 :
    ThetaTickBand 8 16237120 16253504 16231178402899494020 16247648389757212004 := by
  exact
    tick_tile 992 4029 (by decide)
      (packed_gain_4096 16237120 16253504 11 992 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1021 primes in (16253504, 16269888].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell16253504 :
    ThetaTickBand 8 16253504 16269888 16247648389757212004 16264600889032013086 := by
  exact
    tick_tile 1021 4031 (by decide)
      (packed_gain_4096 16253504 16269888 11 1021 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 961 primes in (16269888, 16286272].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell16269888 :
    ThetaTickBand 8 16269888 16286272 16264600889032013086 16280558127389745621 := by
  exact
    tick_tile 961 4033 (by decide)
      (packed_gain_4096 16269888 16286272 11 961 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 996 primes in (16286272, 16302656].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell16286272 :
    ThetaTickBand 8 16286272 16302656 16280558127389745621 16297097537156782881 := by
  exact
    tick_tile 996 4035 (by decide)
      (packed_gain_4096 16286272 16302656 11 996 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 972 primes in (16302656, 16319040].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell16302656 :
    ThetaTickBand 8 16302656 16319040 16297097537156782881 16313239384264066161 := by
  exact
    tick_tile 972 4037 (by decide)
      (packed_gain_4096 16302656 16319040 11 972 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 966 primes in (16319040, 16335424].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell16319040 :
    ThetaTickBand 8 16319040 16335424 16313239384264066161 16329282560659882227 := by
  exact
    tick_tile 966 4039 (by decide)
      (packed_gain_4096 16319040 16335424 11 966 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 977 primes in (16335424, 16351808].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell16335424 :
    ThetaTickBand 8 16335424 16351808 16329282560659882227 16345509403705788540 := by
  exact
    tick_tile 977 4041 (by decide)
      (packed_gain_4096 16335424 16351808 11 977 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 978 primes in (16351808, 16368192].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell16351808 :
    ThetaTickBand 8 16351808 16368192 16345509403705788540 16361753835984259716 := by
  exact
    tick_tile 978 4043 (by decide)
      (packed_gain_4096 16351808 16368192 11 978 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 977 primes in (16368192, 16384576].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell16368192 :
    ThetaTickBand 8 16368192 16384576 16361753835984259716 16377982636804563233 := by
  exact
    tick_tile 977 4045 (by decide)
      (packed_gain_4096 16368192 16384576 11 977 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 985 primes in (16384576, 16400960].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell16384576 :
    ThetaTickBand 8 16384576 16400960 16377982636804563233 16394345309829123893 := by
  exact
    tick_tile 985 4047 (by decide)
      (packed_gain_4096 16384576 16400960 11 985 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [15876672, 16400960] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window15876672 :
    ThetaTickBand 8 15876672 16400960 15871665460293836074 16394345309829123893 := by
  have hllll := tick_join cell15876672 cell15893056
  have hlllr := tick_join cell15909440 cell15925824
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell15942208 cell15958592
  have hllrr := tick_join cell15974976 cell15991360
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell16007744 cell16024128
  have hlrlr := tick_join cell16040512 cell16056896
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell16073280 cell16089664
  have hlrrr := tick_join cell16106048 cell16122432
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell16138816 cell16155200
  have hrllr := tick_join cell16171584 cell16187968
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell16204352 cell16220736
  have hrlrr := tick_join cell16237120 cell16253504
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell16269888 cell16286272
  have hrrlr := tick_join cell16302656 cell16319040
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell16335424 cell16351808
  have hrrrr := tick_join cell16368192 cell16384576
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
