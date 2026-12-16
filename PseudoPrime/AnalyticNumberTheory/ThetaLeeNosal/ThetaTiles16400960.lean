/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis8192

/-! # Packed theta tiles from 16400960 to 16925248 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 1000 primes in (16400960, 16417344].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell16400960 :
    ThetaTickBand 8 16400960 16417344 16394345309829123893 16410958160006620893 := by
  exact
    tick_tile 1000 4049 (by decide)
      (packed_gain_8192 16400960 16417344 11 1000 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1005 primes in (16417344, 16433728].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell16417344 :
    ThetaTickBand 8 16417344 16433728 16410958160006620893 16427655077801827113 := by
  exact
    tick_tile 1005 4051 (by decide)
      (packed_gain_8192 16417344 16433728 11 1005 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 982 primes in (16433728, 16450112].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell16433728 :
    ThetaTickBand 8 16433728 16450112 16427655077801827113 16443970856486622567 := by
  exact
    tick_tile 982 4053 (by decide)
      (packed_gain_8192 16433728 16450112 11 982 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 971 primes in (16450112, 16466496].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell16450112 :
    ThetaTickBand 8 16450112 16466496 16443970856486622567 16460104839315018672 := by
  exact
    tick_tile 971 4055 (by decide)
      (packed_gain_8192 16450112 16466496 11 971 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 992 primes in (16466496, 16482880].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell16466496 :
    ThetaTickBand 8 16466496 16482880 16460104839315018672 16476588742194497712 := by
  exact
    tick_tile 992 4057 (by decide)
      (packed_gain_8192 16466496 16482880 11 992 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1001 primes in (16482880, 16499264].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell16482880 :
    ThetaTickBand 8 16482880 16499264 16476588742194497712 16493223191916679003 := by
  exact
    tick_tile 1001 4059 (by decide)
      (packed_gain_8192 16482880 16499264 11 1001 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 990 primes in (16499264, 16515648].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell16499264 :
    ThetaTickBand 8 16499264 16515648 16493223191916679003 16509675828849103333 := by
  exact
    tick_tile 990 4061 (by decide)
      (packed_gain_8192 16499264 16515648 11 990 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 969 primes in (16515648, 16532032].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell16515648 :
    ThetaTickBand 8 16515648 16532032 16509675828849103333 16525780433317729132 := by
  exact
    tick_tile 969 4063 (by decide)
      (packed_gain_8192 16515648 16532032 11 969 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 969 primes in (16532032, 16548416].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell16532032 :
    ThetaTickBand 8 16532032 16548416 16525780433317729132 16541885998585511224 := by
  exact
    tick_tile 969 4065 (by decide)
      (packed_gain_8192 16532032 16548416 11 969 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 973 primes in (16548416, 16564800].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell16548416 :
    ThetaTickBand 8 16548416 16564800 16541885998585511224 16558059010902539399 := by
  exact
    tick_tile 973 4067 (by decide)
      (packed_gain_8192 16548416 16564800 11 973 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 977 primes in (16564800, 16581184].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell16564800 :
    ThetaTickBand 8 16564800 16581184 16558059010902539399 16574299477231679906 := by
  exact
    tick_tile 977 4069 (by decide)
      (packed_gain_8192 16564800 16581184 11 977 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1014 primes in (16581184, 16597568].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell16581184 :
    ThetaTickBand 8 16581184 16597568 16574299477231679906 16591155989234129558 := by
  exact
    tick_tile 1014 4072 (by decide)
      (packed_gain_8192 16581184 16597568 11 1014 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 997 primes in (16597568, 16613952].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell16597568 :
    ThetaTickBand 8 16597568 16613952 16591155989234129558 16607730881629199093 := by
  exact
    tick_tile 997 4074 (by decide)
      (packed_gain_8192 16597568 16613952 11 997 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 973 primes in (16613952, 16630336].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell16613952 :
    ThetaTickBand 8 16613952 16630336 16607730881629199093 16623907739600804039 := by
  exact
    tick_tile 973 4076 (by decide)
      (packed_gain_8192 16613952 16630336 11 973 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 999 primes in (16630336, 16646720].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell16630336 :
    ThetaTickBand 8 16630336 16646720 16623907739600804039 16640517851804520380 := by
  exact
    tick_tile 999 4078 (by decide)
      (packed_gain_8192 16630336 16646720 11 999 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 991 primes in (16646720, 16663104].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell16646720 :
    ThetaTickBand 8 16646720 16663104 16640517851804520380 16656995925882334255 := by
  exact
    tick_tile 991 4080 (by decide)
      (packed_gain_8192 16646720 16663104 11 991 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 982 primes in (16663104, 16679488].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell16663104 :
    ThetaTickBand 8 16663104 16679488 16656995925882334255 16673325316405175019 := by
  exact
    tick_tile 982 4082 (by decide)
      (packed_gain_8192 16663104 16679488 11 982 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 997 primes in (16679488, 16695872].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell16679488 :
    ThetaTickBand 8 16679488 16695872 16673325316405175019 16689905117267866552 := by
  exact
    tick_tile 997 4084 (by decide)
      (packed_gain_8192 16679488 16695872 11 997 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 964 primes in (16695872, 16712256].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell16695872 :
    ThetaTickBand 8 16695872 16712256 16689905117267866552 16705937084716666656 := by
  exact
    tick_tile 964 4086 (by decide)
      (packed_gain_8192 16695872 16712256 11 964 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 989 primes in (16712256, 16728640].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell16712256 :
    ThetaTickBand 8 16712256 16728640 16705937084716666656 16722385788879040633 := by
  exact
    tick_tile 989 4088 (by decide)
      (packed_gain_8192 16712256 16728640 11 989 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1008 primes in (16728640, 16745024].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell16728640 :
    ThetaTickBand 8 16728640 16745024 16722385788879040633 16739151482000167513 := by
  exact
    tick_tile 1008 4090 (by decide)
      (packed_gain_8192 16728640 16745024 11 1008 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 985 primes in (16745024, 16761408].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell16745024 :
    ThetaTickBand 8 16745024 16761408 16739151482000167513 16755535588645000458 := by
  exact
    tick_tile 985 4092 (by decide)
      (packed_gain_8192 16745024 16761408 11 985 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 985 primes in (16761408, 16777792].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell16761408 :
    ThetaTickBand 8 16761408 16777792 16755535588645000458 16771920658381598348 := by
  exact
    tick_tile 985 4094 (by decide)
      (packed_gain_8192 16761408 16777792 11 985 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1006 primes in (16777792, 16794176].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell16777792 :
    ThetaTickBand 8 16777792 16794176 16771920658381598348 16788656038446690960 := by
  exact
    tick_tile 1006 4096 (by decide)
      (packed_gain_8192 16777792 16794176 11 1006 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 980 primes in (16794176, 16810560].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell16794176 :
    ThetaTickBand 8 16794176 16810560 16788656038446690960 16804959850309583220 := by
  exact
    tick_tile 980 4098 (by decide)
      (packed_gain_8192 16794176 16810560 11 980 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 997 primes in (16810560, 16826944].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell16810560 :
    ThetaTickBand 8 16810560 16826944 16804959850309583220 16821547455571834126 := by
  exact
    tick_tile 997 4100 (by decide)
      (packed_gain_8192 16810560 16826944 11 997 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 972 primes in (16826944, 16843328].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell16826944 :
    ThetaTickBand 8 16826944 16843328 16821547455571834126 16837720069757424574 := by
  exact
    tick_tile 972 4102 (by decide)
      (packed_gain_8192 16826944 16843328 11 972 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 970 primes in (16843328, 16859712].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell16843328 :
    ThetaTickBand 8 16843328 16859712 16837720069757424574 16853860350954473664 := by
  exact
    tick_tile 970 4104 (by decide)
      (packed_gain_8192 16843328 16859712 11 970 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 998 primes in (16859712, 16876096].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell16859712 :
    ThetaTickBand 8 16859712 16876096 16853860350954473664 16870467507468730594 := by
  exact
    tick_tile 998 4106 (by decide)
      (packed_gain_8192 16859712 16876096 11 998 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 964 primes in (16876096, 16892480].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell16876096 :
    ThetaTickBand 8 16876096 16892480 16870467507468730594 16886509825429307866 := by
  exact
    tick_tile 964 4108 (by decide)
      (packed_gain_8192 16876096 16892480 11 964 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 999 primes in (16892480, 16908864].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell16892480 :
    ThetaTickBand 8 16892480 16908864 16886509825429307866 16903135562053191979 := by
  exact
    tick_tile 999 4110 (by decide)
      (packed_gain_8192 16892480 16908864 11 999 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 967 primes in (16908864, 16925248].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell16908864 :
    ThetaTickBand 8 16908864 16925248 16903135562053191979 16919229679935977980 := by
  exact
    tick_tile 967 4112 (by decide)
      (packed_gain_8192 16908864 16925248 11 967 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [16400960, 16925248] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window16400960 :
    ThetaTickBand 8 16400960 16925248 16394345309829123893 16919229679935977980 := by
  have hllll := tick_join cell16400960 cell16417344
  have hlllr := tick_join cell16433728 cell16450112
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell16466496 cell16482880
  have hllrr := tick_join cell16499264 cell16515648
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell16532032 cell16548416
  have hlrlr := tick_join cell16564800 cell16581184
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell16597568 cell16613952
  have hlrrr := tick_join cell16630336 cell16646720
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell16663104 cell16679488
  have hrllr := tick_join cell16695872 cell16712256
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell16728640 cell16745024
  have hrlrr := tick_join cell16761408 cell16777792
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell16794176 cell16810560
  have hrrlr := tick_join cell16826944 cell16843328
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell16859712 cell16876096
  have hrrrr := tick_join cell16892480 cell16908864
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
