/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis8192

/-! # Packed theta tiles from 19022400 to 19546688 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 984 primes in (19022400, 19038784].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell19022400 :
    ThetaTickBand 8 19022400 19038784 19017278963481210030 19033771913069314038 := by
  exact
    tick_tile 984 4361 (by decide)
      (packed_gain_8192 19022400 19038784 11 984 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 984 primes in (19038784, 19055168].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell19038784 :
    ThetaTickBand 8 19038784 19055168 19033771913069314038 19050265709754109110 := by
  exact
    tick_tile 984 4363 (by decide)
      (packed_gain_8192 19038784 19055168 11 984 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 957 primes in (19055168, 19071552].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell19055168 :
    ThetaTickBand 8 19055168 19071552 19050265709754109110 19066307755881447066 := by
  exact
    tick_tile 957 4365 (by decide)
      (packed_gain_8192 19055168 19071552 11 957 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 995 primes in (19071552, 19087936].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell19071552 :
    ThetaTickBand 8 19071552 19087936 19066307755881447066 19082987645323026631 := by
  exact
    tick_tile 995 4367 (by decide)
      (packed_gain_8192 19071552 19087936 11 995 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 946 primes in (19087936, 19104320].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell19087936 :
    ThetaTickBand 8 19087936 19104320 19082987645323026631 19098846925318629147 := by
  exact
    tick_tile 946 4368 (by decide)
      (packed_gain_8192 19087936 19104320 11 946 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 981 primes in (19104320, 19120704].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell19104320 :
    ThetaTickBand 8 19104320 19120704 19098846925318629147 19115293806702200532 := by
  exact
    tick_tile 981 4370 (by decide)
      (packed_gain_8192 19104320 19120704 11 981 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1001 primes in (19120704, 19137088].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell19120704 :
    ThetaTickBand 8 19120704 19137088 19115293806702200532 19132076854534854635 := by
  exact
    tick_tile 1001 4372 (by decide)
      (packed_gain_8192 19120704 19137088 11 1001 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 952 primes in (19137088, 19153472].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell19137088 :
    ThetaTickBand 8 19137088 19153472 19132076854534854635 19148039169816225835 := by
  exact
    tick_tile 952 4374 (by decide)
      (packed_gain_8192 19137088 19153472 11 952 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 985 primes in (19153472, 19169856].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell19153472 :
    ThetaTickBand 8 19153472 19169856 19148039169816225835 19164555643410355165 := by
  exact
    tick_tile 985 4376 (by decide)
      (packed_gain_8192 19153472 19169856 11 985 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 961 primes in (19169856, 19186240].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell19169856 :
    ThetaTickBand 8 19169856 19186240 19164555643410355165 19180670506664166839 := by
  exact
    tick_tile 961 4378 (by decide)
      (packed_gain_8192 19169856 19186240 11 961 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1003 primes in (19186240, 19202624].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell19186240 :
    ThetaTickBand 8 19186240 19202624 19180670506664166839 19197490518199421752 := by
  exact
    tick_tile 1003 4380 (by decide)
      (packed_gain_8192 19186240 19202624 11 1003 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 943 primes in (19202624, 19219008].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell19202624 :
    ThetaTickBand 8 19202624 19219008 19197490518199421752 19213305152284295693 := by
  exact
    tick_tile 943 4382 (by decide)
      (packed_gain_8192 19202624 19219008 11 943 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 977 primes in (19219008, 19235392].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell19219008 :
    ThetaTickBand 8 19219008 19235392 19213305152284295693 19229690818237636207 := by
  exact
    tick_tile 977 4383 (by decide)
      (packed_gain_8192 19219008 19235392 11 977 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 975 primes in (19235392, 19251776].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell19235392 :
    ThetaTickBand 8 19235392 19251776 19229690818237636207 19246043771906951782 := by
  exact
    tick_tile 975 4385 (by decide)
      (packed_gain_8192 19235392 19251776 11 975 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 983 primes in (19251776, 19268160].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell19251776 :
    ThetaTickBand 8 19251776 19268160 19246043771906951782 19262531740264238095 := by
  exact
    tick_tile 983 4387 (by decide)
      (packed_gain_8192 19251776 19268160 11 983 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 967 primes in (19268160, 19284544].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell19268160 :
    ThetaTickBand 8 19268160 19284544 19262531740264238095 19278752161102279177 := by
  exact
    tick_tile 967 4389 (by decide)
      (packed_gain_8192 19268160 19284544 11 967 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 969 primes in (19284544, 19300928].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell19284544 :
    ThetaTickBand 8 19284544 19300928 19278752161102279177 19295006953094670748 := by
  exact
    tick_tile 969 4391 (by decide)
      (packed_gain_8192 19284544 19300928 11 969 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1004 primes in (19300928, 19317312].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell19300928 :
    ThetaTickBand 8 19300928 19317312 19295006953094670748 19311849715686430556 := by
  exact
    tick_tile 1004 4393 (by decide)
      (packed_gain_8192 19300928 19317312 11 1004 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 987 primes in (19317312, 19333696].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell19317312 :
    ThetaTickBand 8 19317312 19333696 19311849715686430556 19328408129094990131 := by
  exact
    tick_tile 987 4395 (by decide)
      (packed_gain_8192 19317312 19333696 11 987 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 945 primes in (19333696, 19350080].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell19333696 :
    ThetaTickBand 8 19333696 19350080 19328408129094990131 19344262729872368396 := by
  exact
    tick_tile 945 4397 (by decide)
      (packed_gain_8192 19333696 19350080 11 945 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1010 primes in (19350080, 19366464].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell19350080 :
    ThetaTickBand 8 19350080 19366464 19344262729872368396 19361208713764814486 := by
  exact
    tick_tile 1010 4398 (by decide)
      (packed_gain_8192 19350080 19366464 11 1010 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 971 primes in (19366464, 19382848].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell19366464 :
    ThetaTickBand 8 19366464 19382848 19361208713764814486 19377501169056191777 := by
  exact
    tick_tile 971 4400 (by decide)
      (packed_gain_8192 19366464 19382848 11 971 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 987 primes in (19382848, 19399232].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell19382848 :
    ThetaTickBand 8 19382848 19399232 19377501169056191777 19394062923171435821 := by
  exact
    tick_tile 987 4402 (by decide)
      (packed_gain_8192 19382848 19399232 11 987 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 993 primes in (19399232, 19415616].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell19399232 :
    ThetaTickBand 8 19399232 19415616 19394062923171435821 19410726201998783642 := by
  exact
    tick_tile 993 4404 (by decide)
      (packed_gain_8192 19399232 19415616 11 993 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 972 primes in (19415616, 19432000].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell19415616 :
    ThetaTickBand 8 19415616 19432000 19410726201998783642 19427037905776271210 := by
  exact
    tick_tile 972 4406 (by decide)
      (packed_gain_8192 19415616 19432000 11 972 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1009 primes in (19432000, 19448384].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell19432000 :
    ThetaTickBand 8 19432000 19448384 19427037905776271210 19443971379409952760 := by
  exact
    tick_tile 1009 4408 (by decide)
      (packed_gain_8192 19432000 19448384 11 1009 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 971 primes in (19448384, 19464768].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell19448384 :
    ThetaTickBand 8 19448384 19464768 19443971379409952760 19460267938982579396 := by
  exact
    tick_tile 971 4410 (by decide)
      (packed_gain_8192 19448384 19464768 11 971 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 973 primes in (19464768, 19481152].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell19464768 :
    ThetaTickBand 8 19464768 19481152 19460267938982579396 19476598884441133962 := by
  exact
    tick_tile 973 4411 (by decide)
      (packed_gain_8192 19464768 19481152 11 973 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 934 primes in (19481152, 19497536].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell19481152 :
    ThetaTickBand 8 19481152 19497536 19476598884441133962 19492276035181777714 := by
  exact
    tick_tile 934 4413 (by decide)
      (packed_gain_8192 19481152 19497536 11 934 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 980 primes in (19497536, 19513920].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell19497536 :
    ThetaTickBand 8 19497536 19513920 19492276035181777714 19508726117822100234 := by
  exact
    tick_tile 980 4415 (by decide)
      (packed_gain_8192 19497536 19513920 11 980 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 974 primes in (19513920, 19530304].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell19513920 :
    ThetaTickBand 8 19513920 19530304 19508726117822100234 19525076303765300354 := by
  exact
    tick_tile 974 4417 (by decide)
      (packed_gain_8192 19513920 19530304 11 974 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 959 primes in (19530304, 19546688].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell19530304 :
    ThetaTickBand 8 19530304 19546688 19525076303765300354 19541175494941787668 := by
  exact
    tick_tile 959 4419 (by decide)
      (packed_gain_8192 19530304 19546688 11 959 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [19022400, 19546688] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window19022400 :
    ThetaTickBand 8 19022400 19546688 19017278963481210030 19541175494941787668 := by
  have hllll := tick_join cell19022400 cell19038784
  have hlllr := tick_join cell19055168 cell19071552
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell19087936 cell19104320
  have hllrr := tick_join cell19120704 cell19137088
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell19153472 cell19169856
  have hlrlr := tick_join cell19186240 cell19202624
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell19219008 cell19235392
  have hlrrr := tick_join cell19251776 cell19268160
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell19284544 cell19300928
  have hrllr := tick_join cell19317312 cell19333696
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell19350080 cell19366464
  have hrlrr := tick_join cell19382848 cell19399232
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell19415616 cell19432000
  have hrrlr := tick_join cell19448384 cell19464768
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell19481152 cell19497536
  have hrrrr := tick_join cell19513920 cell19530304
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
