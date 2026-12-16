/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis4096

/-! # Packed theta tiles from 8536640 to 9060928 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 1033 primes in (8536640, 8553024].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell8536640 :
    ThetaTickBand 8 8536640 8553024 8532939714754773657 8549426266908438618 := by
  exact
    tick_tile 1033 2921 (by decide)
      (packed_gain_4096 8536640 8553024 11 1033 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1014 primes in (8553024, 8569408].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell8553024 :
    ThetaTickBand 8 8553024 8569408 8549426266908438618 8565611524999367766 := by
  exact
    tick_tile 1014 2924 (by decide)
      (packed_gain_4096 8553024 8569408 11 1014 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1054 primes in (8569408, 8585792].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell8569408 :
    ThetaTickBand 8 8569408 8585792 8565611524999367766 8582437271045002866 := by
  exact
    tick_tile 1054 2927 (by decide)
      (packed_gain_4096 8569408 8585792 11 1054 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1025 primes in (8585792, 8602176].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell8585792 :
    ThetaTickBand 8 8585792 8602176 8582437271045002866 8598802026468711891 := by
  exact
    tick_tile 1025 2930 (by decide)
      (packed_gain_4096 8585792 8602176 11 1025 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1043 primes in (8602176, 8618560].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell8602176 :
    ThetaTickBand 8 8602176 8618560 8598802026468711891 8615456150198658776 := by
  exact
    tick_tile 1043 2932 (by decide)
      (packed_gain_4096 8602176 8618560 11 1043 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1013 primes in (8618560, 8634944].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell8618560 :
    ThetaTickBand 8 8618560 8634944 8615456150198658776 8631633174529844012 := by
  exact
    tick_tile 1013 2935 (by decide)
      (packed_gain_4096 8618560 8634944 11 1013 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1023 primes in (8634944, 8651328].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell8634944 :
    ThetaTickBand 8 8634944 8651328 8631633174529844012 8647971834403868885 := by
  exact
    tick_tile 1023 2938 (by decide)
      (packed_gain_4096 8634944 8651328 11 1023 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1037 primes in (8651328, 8667712].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell8651328 :
    ThetaTickBand 8 8651328 8667712 8647971834403868885 8664536067062527066 := by
  exact
    tick_tile 1037 2941 (by decide)
      (packed_gain_4096 8651328 8667712 11 1037 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1014 primes in (8667712, 8684096].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell8667712 :
    ThetaTickBand 8 8667712 8684096 8664536067062527066 8680734834091205638 := by
  exact
    tick_tile 1014 2944 (by decide)
      (packed_gain_4096 8667712 8684096 11 1014 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1040 primes in (8684096, 8700480].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell8684096 :
    ThetaTickBand 8 8684096 8700480 8680734834091205638 8697350918090708678 := by
  exact
    tick_tile 1040 2946 (by decide)
      (packed_gain_4096 8684096 8700480 11 1040 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1041 primes in (8700480, 8716864].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell8700480 :
    ThetaTickBand 8 8700480 8716864 8697350918090708678 8713984941218506046 := by
  exact
    tick_tile 1041 2949 (by decide)
      (packed_gain_4096 8700480 8716864 11 1041 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1039 primes in (8716864, 8733248].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell8716864 :
    ThetaTickBand 8 8716864 8733248 8713984941218506046 8730588961196778392 := by
  exact
    tick_tile 1039 2952 (by decide)
      (packed_gain_4096 8716864 8733248 11 1039 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1004 primes in (8733248, 8749632].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell8733248 :
    ThetaTickBand 8 8733248 8749632 8730588961196778392 8746635539409239284 := by
  exact
    tick_tile 1004 2955 (by decide)
      (packed_gain_4096 8733248 8749632 11 1004 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1043 primes in (8749632, 8766016].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell8749632 :
    ThetaTickBand 8 8749632 8766016 8746635539409239284 8763307395549354502 := by
  exact
    tick_tile 1043 2957 (by decide)
      (packed_gain_4096 8749632 8766016 11 1043 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1029 primes in (8766016, 8782400].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell8766016 :
    ThetaTickBand 8 8766016 8782400 8763307395549354502 8779757393127757219 := by
  exact
    tick_tile 1029 2960 (by decide)
      (packed_gain_4096 8766016 8782400 11 1029 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1025 primes in (8782400, 8798784].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell8782400 :
    ThetaTickBand 8 8782400 8798784 8779757393127757219 8796145358720850544 := by
  exact
    tick_tile 1025 2963 (by decide)
      (packed_gain_4096 8782400 8798784 11 1025 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1019 primes in (8798784, 8815168].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell8798784 :
    ThetaTickBand 8 8798784 8815168 8796145358720850544 8812439293486136518 := by
  exact
    tick_tile 1019 2966 (by decide)
      (packed_gain_4096 8798784 8815168 11 1019 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1025 primes in (8815168, 8831552].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell8815168 :
    ThetaTickBand 8 8815168 8831552 8812439293486136518 8828831075216202368 := by
  exact
    tick_tile 1025 2969 (by decide)
      (packed_gain_4096 8815168 8831552 11 1025 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1013 primes in (8831552, 8847936].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell8831552 :
    ThetaTickBand 8 8831552 8847936 8828831075216202368 8845032833439826490 := by
  exact
    tick_tile 1013 2971 (by decide)
      (packed_gain_4096 8831552 8847936 11 1013 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1003 primes in (8847936, 8864320].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell8847936 :
    ThetaTickBand 8 8847936 8864320 8845032833439826490 8861076511400599817 := by
  exact
    tick_tile 1003 2974 (by decide)
      (packed_gain_4096 8847936 8864320 11 1003 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1032 primes in (8864320, 8880704].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell8864320 :
    ThetaTickBand 8 8864320 8880704 8861076511400599817 8877585972540058961 := by
  exact
    tick_tile 1032 2977 (by decide)
      (packed_gain_4096 8864320 8880704 11 1032 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1014 primes in (8880704, 8897088].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell8880704 :
    ThetaTickBand 8 8880704 8897088 8877585972540058961 8893809349186112213 := by
  exact
    tick_tile 1014 2980 (by decide)
      (packed_gain_4096 8880704 8897088 11 1014 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1017 primes in (8897088, 8913472].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell8897088 :
    ThetaTickBand 8 8897088 8913472 8893809349186112213 8910082597100246834 := by
  exact
    tick_tile 1017 2982 (by decide)
      (packed_gain_4096 8897088 8913472 11 1017 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1052 primes in (8913472, 8929856].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell8913472 :
    ThetaTickBand 8 8913472 8929856 8910082597100246834 8926917831366989122 := by
  exact
    tick_tile 1052 2985 (by decide)
      (packed_gain_4096 8913472 8929856 11 1052 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1022 primes in (8929856, 8946240].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell8929856 :
    ThetaTickBand 8 8929856 8946240 8926917831366989122 8943274850230125836 := by
  exact
    tick_tile 1022 2988 (by decide)
      (packed_gain_4096 8929856 8946240 11 1022 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1001 primes in (8946240, 8962624].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell8946240 :
    ThetaTickBand 8 8946240 8962624 8943274850230125836 8959297600846818656 := by
  exact
    tick_tile 1001 2991 (by decide)
      (packed_gain_4096 8946240 8962624 11 1001 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1016 primes in (8962624, 8979008].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell8962624 :
    ThetaTickBand 8 8962624 8979008 8959297600846818656 8975562311565028376 := by
  exact
    tick_tile 1016 2993 (by decide)
      (packed_gain_4096 8962624 8979008 11 1016 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1055 primes in (8979008, 8995392].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell8979008 :
    ThetaTickBand 8 8979008 8995392 8975562311565028376 8992453283386903231 := by
  exact
    tick_tile 1055 2996 (by decide)
      (packed_gain_4096 8979008 8995392 11 1055 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 984 primes in (8995392, 9011776].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell8995392 :
    ThetaTickBand 8 8995392 9011776 8992453283386903231 9008209310564704543 := by
  exact
    tick_tile 984 2999 (by decide)
      (packed_gain_4096 8995392 9011776 11 984 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1004 primes in (9011776, 9028160].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell9011776 :
    ThetaTickBand 8 9011776 9028160 9008209310564704543 9024287409006862807 := by
  exact
    tick_tile 1004 3001 (by decide)
      (packed_gain_4096 9011776 9028160 11 1004 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1021 primes in (9028160, 9044544].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell9028160 :
    ThetaTickBand 8 9028160 9044544 9024287409006862807 9040639600459150262 := by
  exact
    tick_tile 1021 3004 (by decide)
      (packed_gain_4096 9028160 9044544 11 1021 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1015 primes in (9044544, 9060928].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell9044544 :
    ThetaTickBand 8 9044544 9060928 9040639600459150262 9056897536725662272 := by
  exact
    tick_tile 1015 3007 (by decide)
      (packed_gain_4096 9044544 9060928 11 1015 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [8536640, 9060928] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window8536640 :
    ThetaTickBand 8 8536640 9060928 8532939714754773657 9056897536725662272 := by
  have hllll := tick_join cell8536640 cell8553024
  have hlllr := tick_join cell8569408 cell8585792
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell8602176 cell8618560
  have hllrr := tick_join cell8634944 cell8651328
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell8667712 cell8684096
  have hlrlr := tick_join cell8700480 cell8716864
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell8733248 cell8749632
  have hlrrr := tick_join cell8766016 cell8782400
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell8798784 cell8815168
  have hrllr := tick_join cell8831552 cell8847936
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell8864320 cell8880704
  have hrlrr := tick_join cell8897088 cell8913472
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell8929856 cell8946240
  have hrrlr := tick_join cell8962624 cell8979008
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell8995392 cell9011776
  have hrrrr := tick_join cell9028160 cell9044544
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
