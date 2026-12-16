/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis8192

/-! # Packed theta tiles from 16925248 to 17449536 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 992 primes in (16925248, 16941632].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell16925248 :
    ThetaTickBand 8 16925248 16941632 16919229679935977980 16935740842203604636 := by
  exact
    tick_tile 992 4114 (by decide)
      (packed_gain_8192 16925248 16941632 11 992 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1033 primes in (16941632, 16958016].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell16941632 :
    ThetaTickBand 8 16941632 16958016 16935740842203604636 16952935420855661266 := by
  exact
    tick_tile 1033 4116 (by decide)
      (packed_gain_8192 16941632 16958016 11 1033 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 987 primes in (16958016, 16974400].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell16958016 :
    ThetaTickBand 8 16958016 16974400 16952935420855661266 16969365270381938740 := by
  exact
    tick_tile 987 4118 (by decide)
      (packed_gain_8192 16958016 16974400 11 987 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 986 primes in (16974400, 16990784].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell16974400 :
    ThetaTickBand 8 16974400 16990784 16969365270381938740 16985779425701282674 := by
  exact
    tick_tile 986 4120 (by decide)
      (packed_gain_8192 16974400 16990784 11 986 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1001 primes in (16990784, 17007168].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell16990784 :
    ThetaTickBand 8 16990784 17007168 16985779425701282674 17002444254838501937 := by
  exact
    tick_tile 1001 4121 (by decide)
      (packed_gain_8192 16990784 17007168 11 1001 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 991 primes in (17007168, 17023552].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell17007168 :
    ThetaTickBand 8 17007168 17023552 17002444254838501937 17018943557147638249 := by
  exact
    tick_tile 991 4123 (by decide)
      (packed_gain_8192 17007168 17023552 11 991 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 995 primes in (17023552, 17039936].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell17023552 :
    ThetaTickBand 8 17023552 17039936 17018943557147638249 17035510413922408614 := by
  exact
    tick_tile 995 4125 (by decide)
      (packed_gain_8192 17023552 17039936 11 995 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 944 primes in (17039936, 17056320].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell17039936 :
    ThetaTickBand 8 17039936 17056320 17035510413922408614 17051229023113488182 := by
  exact
    tick_tile 944 4127 (by decide)
      (packed_gain_8192 17039936 17056320 11 944 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1023 primes in (17056320, 17072704].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell17056320 :
    ThetaTickBand 8 17056320 17072704 17051229023113488182 17068264049651770121 := by
  exact
    tick_tile 1023 4129 (by decide)
      (packed_gain_8192 17056320 17072704 11 1023 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 966 primes in (17072704, 17089088].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell17072704 :
    ThetaTickBand 8 17072704 17089088 17068264049651770121 17084350837693628711 := by
  exact
    tick_tile 966 4131 (by decide)
      (packed_gain_8192 17072704 17089088 11 966 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 996 primes in (17089088, 17105472].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell17089088 :
    ThetaTickBand 8 17089088 17105472 17084350837693628711 17100938170476682259 := by
  exact
    tick_tile 996 4133 (by decide)
      (packed_gain_8192 17089088 17105472 11 996 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 980 primes in (17105472, 17121856].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell17105472 :
    ThetaTickBand 8 17105472 17121856 17100938170476682259 17117259978856174539 := by
  exact
    tick_tile 980 4135 (by decide)
      (packed_gain_8192 17105472 17121856 11 980 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 980 primes in (17121856, 17138240].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell17121856 :
    ThetaTickBand 8 17121856 17138240 17117259978856174539 17133582725074742839 := by
  exact
    tick_tile 980 4137 (by decide)
      (packed_gain_8192 17121856 17138240 11 980 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 969 primes in (17138240, 17154624].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell17138240 :
    ThetaTickBand 8 17138240 17154624 17133582725074742839 17149723183183139260 := by
  exact
    tick_tile 969 4139 (by decide)
      (packed_gain_8192 17138240 17154624 11 969 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 959 primes in (17154624, 17171008].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell17154624 :
    ThetaTickBand 8 17154624 17171008 17149723183183139260 17165697989009780250 := by
  exact
    tick_tile 959 4141 (by decide)
      (packed_gain_8192 17154624 17171008 11 959 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 955 primes in (17171008, 17187392].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell17171008 :
    ThetaTickBand 8 17171008 17187392 17165697989009780250 17181607074920415630 := by
  exact
    tick_tile 955 4143 (by decide)
      (packed_gain_8192 17171008 17187392 11 955 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 978 primes in (17187392, 17203776].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell17187392 :
    ThetaTickBand 8 17187392 17203776 17181607074920415630 17197900243785546516 := by
  exact
    tick_tile 978 4145 (by decide)
      (packed_gain_8192 17187392 17203776 11 978 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 971 primes in (17203776, 17220160].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell17203776 :
    ThetaTickBand 8 17203776 17220160 17197900243785546516 17214077719473794031 := by
  exact
    tick_tile 971 4147 (by decide)
      (packed_gain_8192 17203776 17220160 11 971 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1009 primes in (17220160, 17236544].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell17220160 :
    ThetaTickBand 8 17220160 17236544 17214077719473794031 17230889259074859643 := by
  exact
    tick_tile 1009 4149 (by decide)
      (packed_gain_8192 17220160 17236544 11 1009 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 962 primes in (17236544, 17252928].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell17236544 :
    ThetaTickBand 8 17236544 17252928 17230889259074859643 17246918618356687795 := by
  exact
    tick_tile 962 4151 (by decide)
      (packed_gain_8192 17236544 17252928 11 962 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 978 primes in (17252928, 17269312].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell17252928 :
    ThetaTickBand 8 17252928 17269312 17246918618356687795 17263215506672263273 := by
  exact
    tick_tile 978 4153 (by decide)
      (packed_gain_8192 17252928 17269312 11 978 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 984 primes in (17269312, 17285696].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell17269312 :
    ThetaTickBand 8 17269312 17285696 17263215506672263273 17279613309119000977 := by
  exact
    tick_tile 984 4155 (by decide)
      (packed_gain_8192 17269312 17285696 11 984 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1019 primes in (17285696, 17302080].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell17285696 :
    ThetaTickBand 8 17285696 17302080 17279613309119000977 17296595332177369980 := by
  exact
    tick_tile 1019 4157 (by decide)
      (packed_gain_8192 17285696 17302080 11 1019 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 994 primes in (17302080, 17318464].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell17302080 :
    ThetaTickBand 8 17302080 17318464 17296595332177369980 17313161671437100394 := by
  exact
    tick_tile 994 4159 (by decide)
      (packed_gain_8192 17302080 17318464 11 994 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1031 primes in (17318464, 17334848].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell17318464 :
    ThetaTickBand 8 17318464 17334848 17313161671437100394 17330345641007295369 := by
  exact
    tick_tile 1031 4161 (by decide)
      (packed_gain_8192 17318464 17334848 11 1031 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 962 primes in (17334848, 17351232].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell17334848 :
    ThetaTickBand 8 17334848 17351232 17330345641007295369 17346380477657646147 := by
  exact
    tick_tile 962 4163 (by decide)
      (packed_gain_8192 17334848 17351232 11 962 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 965 primes in (17351232, 17367616].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell17351232 :
    ThetaTickBand 8 17351232 17367616 17346380477657646147 17362466230628016547 := by
  exact
    tick_tile 965 4165 (by decide)
      (packed_gain_8192 17351232 17367616 11 965 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 987 primes in (17367616, 17384000].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell17367616 :
    ThetaTickBand 8 17367616 17384000 17362466230628016547 17378919636957909247 := by
  exact
    tick_tile 987 4167 (by decide)
      (packed_gain_8192 17367616 17384000 11 987 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 992 primes in (17384000, 17400384].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell17384000 :
    ThetaTickBand 8 17384000 17400384 17378919636957909247 17395457329236678143 := by
  exact
    tick_tile 992 4169 (by decide)
      (packed_gain_8192 17384000 17400384 11 992 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1027 primes in (17400384, 17416768].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell17400384 :
    ThetaTickBand 8 17400384 17416768 17395457329236678143 17412579476082418118 := by
  exact
    tick_tile 1027 4171 (by decide)
      (packed_gain_8192 17400384 17416768 11 1027 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 961 primes in (17416768, 17433152].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell17416768 :
    ThetaTickBand 8 17416768 17433152 17412579476082418118 17428602175151299928 := by
  exact
    tick_tile 961 4173 (by decide)
      (packed_gain_8192 17416768 17433152 11 961 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1002 primes in (17433152, 17449536].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell17433152 :
    ThetaTickBand 8 17433152 17449536 17428602175151299928 17445309407012229416 := by
  exact
    tick_tile 1002 4175 (by decide)
      (packed_gain_8192 17433152 17449536 11 1002 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [16925248, 17449536] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window16925248 :
    ThetaTickBand 8 16925248 17449536 16919229679935977980 17445309407012229416 := by
  have hllll := tick_join cell16925248 cell16941632
  have hlllr := tick_join cell16958016 cell16974400
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell16990784 cell17007168
  have hllrr := tick_join cell17023552 cell17039936
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell17056320 cell17072704
  have hlrlr := tick_join cell17089088 cell17105472
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell17121856 cell17138240
  have hlrrr := tick_join cell17154624 cell17171008
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell17187392 cell17203776
  have hrllr := tick_join cell17220160 cell17236544
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell17252928 cell17269312
  have hrlrr := tick_join cell17285696 cell17302080
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell17318464 cell17334848
  have hrrlr := tick_join cell17351232 cell17367616
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell17384000 cell17400384
  have hrrrr := tick_join cell17416768 cell17433152
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
