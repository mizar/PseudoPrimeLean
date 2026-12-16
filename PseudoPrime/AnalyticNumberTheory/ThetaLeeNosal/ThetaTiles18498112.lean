/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis8192

/-! # Packed theta tiles from 18498112 to 19022400 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 950 primes in (18498112, 18514496].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell18498112 :
    ThetaTickBand 8 18498112 18514496 18492937690565157509 18508834210669133659 := by
  exact
    tick_tile 950 4300 (by decide)
      (packed_gain_8192 18498112 18514496 11 950 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 988 primes in (18514496, 18530880].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell18514496 :
    ThetaTickBand 8 18514496 18530880 18508834210669133659 18525367466209974555 := by
  exact
    tick_tile 988 4302 (by decide)
      (packed_gain_8192 18514496 18530880 11 988 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 977 primes in (18530880, 18547264].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell18530880 :
    ThetaTickBand 8 18530880 18547264 18525367466209974555 18541717511159410576 := by
  exact
    tick_tile 977 4304 (by decide)
      (packed_gain_8192 18530880 18547264 11 977 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 967 primes in (18547264, 18563648].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell18547264 :
    ThetaTickBand 8 18547264 18563648 18541717511159410576 18557901061121696096 := by
  exact
    tick_tile 967 4306 (by decide)
      (packed_gain_8192 18547264 18563648 11 967 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 991 primes in (18563648, 18580032].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell18563648 :
    ThetaTickBand 8 18563648 18580032 18557901061121696096 18574487145980778319 := by
  exact
    tick_tile 991 4308 (by decide)
      (packed_gain_8192 18563648 18580032 11 991 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1017 primes in (18580032, 18596416].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell18580032 :
    ThetaTickBand 8 18580032 18596416 18574487145980778319 18591509282499714103 := by
  exact
    tick_tile 1017 4310 (by decide)
      (packed_gain_8192 18580032 18596416 11 1017 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 970 primes in (18596416, 18612800].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell18596416 :
    ThetaTickBand 8 18596416 18612800 18591509282499714103 18607745606774264393 := by
  exact
    tick_tile 970 4312 (by decide)
      (packed_gain_8192 18596416 18612800 11 970 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 993 primes in (18612800, 18629184].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell18612800 :
    ThetaTickBand 8 18612800 18629184 18607745606774264393 18624367790366690210 := by
  exact
    tick_tile 993 4314 (by decide)
      (packed_gain_8192 18612800 18629184 11 993 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 980 primes in (18629184, 18645568].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell18629184 :
    ThetaTickBand 8 18629184 18645568 18624367790366690210 18640773224372644490 := by
  exact
    tick_tile 980 4316 (by decide)
      (packed_gain_8192 18629184 18645568 11 980 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1008 primes in (18645568, 18661952].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell18645568 :
    ThetaTickBand 8 18645568 18661952 18640773224372644490 18657648270973732970 := by
  exact
    tick_tile 1008 4318 (by decide)
      (packed_gain_8192 18645568 18661952 11 1008 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 974 primes in (18661952, 18678336].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell18661952 :
    ThetaTickBand 8 18661952 18678336 18657648270973732970 18673954974825311130 := by
  exact
    tick_tile 974 4319 (by decide)
      (packed_gain_8192 18661952 18678336 11 974 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 938 primes in (18678336, 18694720].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell18678336 :
    ThetaTickBand 8 18678336 18694720 18673954974825311130 18689659789722456280 := by
  exact
    tick_tile 938 4321 (by decide)
      (packed_gain_8192 18678336 18694720 11 938 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 979 primes in (18694720, 18711104].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell18694720 :
    ThetaTickBand 8 18694720 18711104 18689659789722456280 18706051920494035623 := by
  exact
    tick_tile 979 4323 (by decide)
      (packed_gain_8192 18694720 18711104 11 979 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 971 primes in (18711104, 18727488].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell18711104 :
    ThetaTickBand 8 18711104 18727488 18706051920494035623 18722310951563979409 := by
  exact
    tick_tile 971 4325 (by decide)
      (packed_gain_8192 18711104 18727488 11 971 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1020 primes in (18727488, 18743872].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell18727488 :
    ThetaTickBand 8 18727488 18743872 18722310951563979409 18739391361658859809 := by
  exact
    tick_tile 1020 4327 (by decide)
      (packed_gain_8192 18727488 18743872 11 1020 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 964 primes in (18743872, 18760256].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell18743872 :
    ThetaTickBand 8 18743872 18760256 18739391361658859809 18755534866376168929 := by
  exact
    tick_tile 964 4329 (by decide)
      (packed_gain_8192 18743872 18760256 11 964 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1004 primes in (18760256, 18776640].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell18760256 :
    ThetaTickBand 8 18760256 18776640 18755534866376168929 18772349102852059717 := by
  exact
    tick_tile 1004 4331 (by decide)
      (packed_gain_8192 18760256 18776640 11 1004 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 967 primes in (18776640, 18793024].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell18776640 :
    ThetaTickBand 8 18776640 18793024 18772349102852059717 18788544534879120290 := by
  exact
    tick_tile 967 4333 (by decide)
      (packed_gain_8192 18776640 18793024 11 967 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 958 primes in (18793024, 18809408].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell18793024 :
    ThetaTickBand 8 18793024 18809408 18788544534879120290 18804590068918234174 := by
  exact
    tick_tile 958 4335 (by decide)
      (packed_gain_8192 18793024 18809408 11 958 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 965 primes in (18809408, 18825792].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell18809408 :
    ThetaTickBand 8 18809408 18825792 18804590068918234174 18820753686323743769 := by
  exact
    tick_tile 965 4336 (by decide)
      (packed_gain_8192 18809408 18825792 11 965 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 988 primes in (18825792, 18842176].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell18825792 :
    ThetaTickBand 8 18825792 18842176 18820753686323743769 18837303410236752081 := by
  exact
    tick_tile 988 4338 (by decide)
      (packed_gain_8192 18825792 18842176 11 988 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 982 primes in (18842176, 18858560].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell18842176 :
    ThetaTickBand 8 18842176 18858560 18837303410236752081 18853753483417810403 := by
  exact
    tick_tile 982 4340 (by decide)
      (packed_gain_8192 18842176 18858560 11 982 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 990 primes in (18858560, 18874944].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell18858560 :
    ThetaTickBand 8 18858560 18874944 18853753483417810403 18870338429244563663 := by
  exact
    tick_tile 990 4342 (by decide)
      (packed_gain_8192 18858560 18874944 11 990 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 949 primes in (18874944, 18891328].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell18874944 :
    ThetaTickBand 8 18874944 18891328 18870338429244563663 18886237354490552279 := by
  exact
    tick_tile 949 4344 (by decide)
      (packed_gain_8192 18874944 18891328 11 949 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 943 primes in (18891328, 18907712].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell18891328 :
    ThetaTickBand 8 18891328 18907712 18886237354490552279 18902036577857346463 := by
  exact
    tick_tile 943 4346 (by decide)
      (packed_gain_8192 18891328 18907712 11 943 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 995 primes in (18907712, 18924096].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell18907712 :
    ThetaTickBand 8 18907712 18924096 18902036577857346463 18918707882892432103 := by
  exact
    tick_tile 995 4348 (by decide)
      (packed_gain_8192 18907712 18924096 11 995 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1010 primes in (18924096, 18940480].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell18924096 :
    ThetaTickBand 8 18924096 18940480 18918707882892432103 18935631388940793463 := by
  exact
    tick_tile 1010 4350 (by decide)
      (packed_gain_8192 18924096 18940480 11 1010 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 989 primes in (18940480, 18956864].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell18940480 :
    ThetaTickBand 8 18940480 18956864 18935631388940793463 18952203875983355394 := by
  exact
    tick_tile 989 4352 (by decide)
      (packed_gain_8192 18940480 18956864 11 989 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 959 primes in (18956864, 18973248].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell18956864 :
    ThetaTickBand 8 18956864 18973248 18952203875983355394 18968274487854743853 := by
  exact
    tick_tile 959 4353 (by decide)
      (packed_gain_8192 18956864 18973248 11 959 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 993 primes in (18973248, 18989632].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell18973248 :
    ThetaTickBand 8 18973248 18989632 18968274487854743853 18984915718568467425 := by
  exact
    tick_tile 993 4355 (by decide)
      (packed_gain_8192 18973248 18989632 11 993 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 961 primes in (18989632, 19006016].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell18989632 :
    ThetaTickBand 8 18989632 19006016 18984915718568467425 19001021505455345410 := by
  exact
    tick_tile 961 4357 (by decide)
      (packed_gain_8192 18989632 19006016 11 961 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 970 primes in (19006016, 19022400].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell19006016 :
    ThetaTickBand 8 19006016 19022400 19001021505455345410 19017278963481210030 := by
  exact
    tick_tile 970 4359 (by decide)
      (packed_gain_8192 19006016 19022400 11 970 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [18498112, 19022400] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window18498112 :
    ThetaTickBand 8 18498112 19022400 18492937690565157509 19017278963481210030 := by
  have hllll := tick_join cell18498112 cell18514496
  have hlllr := tick_join cell18530880 cell18547264
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell18563648 cell18580032
  have hllrr := tick_join cell18596416 cell18612800
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell18629184 cell18645568
  have hlrlr := tick_join cell18661952 cell18678336
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell18694720 cell18711104
  have hlrrr := tick_join cell18727488 cell18743872
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell18760256 cell18776640
  have hrllr := tick_join cell18793024 cell18809408
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell18825792 cell18842176
  have hrlrr := tick_join cell18858560 cell18874944
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell18891328 cell18907712
  have hrrlr := tick_join cell18924096 cell18940480
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell18956864 cell18973248
  have hrrrr := tick_join cell18989632 cell19006016
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
