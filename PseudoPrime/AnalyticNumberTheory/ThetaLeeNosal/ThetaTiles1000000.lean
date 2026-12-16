/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis4096

/-! # Packed theta tiles from 1000000 to 1131072 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 312 primes in (1000000, 1004096].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1000000 :
    ThetaTickBand 6 1000000 1004096 998484095778466271 1002794535072525143 := by
  exact
    tick_tile 312 1000 (by decide)
      (packed_gain_4096 1000000 1004096 9 312 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 299 primes in (1004096, 1008192].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1004096 :
    ThetaTickBand 6 1004096 1008192 1002794535072525143 1006926594921839202 := by
  exact
    tick_tile 299 1002 (by decide)
      (packed_gain_4096 1004096 1008192 9 299 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 303 primes in (1008192, 1012288].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1008192 :
    ThetaTickBand 6 1008192 1012288 1006926594921839202 1011115166617337322 := by
  exact
    tick_tile 303 1004 (by decide)
      (packed_gain_4096 1008192 1012288 9 303 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 300 primes in (1012288, 1016384].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1012288 :
    ThetaTickBand 6 1012288 1016384 1011115166617337322 1015263483508121322 := by
  exact
    tick_tile 300 1006 (by decide)
      (packed_gain_4096 1012288 1016384 9 300 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 296 primes in (1016384, 1020480].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1016384 :
    ThetaTickBand 6 1016384 1020480 1015263483508121322 1019357684997485058 := by
  exact
    tick_tile 296 1008 (by decide)
      (packed_gain_4096 1016384 1020480 9 296 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 294 primes in (1020480, 1024576].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1020480 :
    ThetaTickBand 6 1020480 1024576 1019357684997485058 1023425405384842062 := by
  exact
    tick_tile 294 1010 (by decide)
      (packed_gain_4096 1020480 1024576 9 294 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 303 primes in (1024576, 1028672].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1024576 :
    ThetaTickBand 6 1024576 1028672 1023425405384842062 1027618861516513170 := by
  exact
    tick_tile 303 1012 (by decide)
      (packed_gain_4096 1024576 1028672 9 303 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 286 primes in (1028672, 1032768].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1028672 :
    ThetaTickBand 6 1028672 1032768 1027618861516513170 1031578182178181256 := by
  exact
    tick_tile 286 1014 (by decide)
      (packed_gain_4096 1028672 1032768 9 286 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 302 primes in (1032768, 1036864].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1032768 :
    ThetaTickBand 6 1032768 1036864 1031578182178181256 1035760203624716904 := by
  exact
    tick_tile 302 1016 (by decide)
      (packed_gain_4096 1032768 1036864 9 302 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 285 primes in (1036864, 1040960].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1036864 :
    ThetaTickBand 6 1036864 1040960 1035760203624716904 1039707941345286729 := by
  exact
    tick_tile 285 1018 (by decide)
      (packed_gain_4096 1036864 1040960 9 285 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 301 primes in (1040960, 1045056].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1040960 :
    ThetaTickBand 6 1040960 1045056 1039707941345286729 1043878493114773755 := by
  exact
    tick_tile 301 1020 (by decide)
      (packed_gain_4096 1040960 1045056 9 301 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 292 primes in (1045056, 1049152].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1045056 :
    ThetaTickBand 6 1045056 1049152 1043878493114773755 1047925490588994811 := by
  exact
    tick_tile 292 1022 (by decide)
      (packed_gain_4096 1045056 1049152 9 292 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 280 primes in (1049152, 1053248].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1049152 :
    ThetaTickBand 6 1049152 1053248 1047925490588994811 1051807268566473891 := by
  exact
    tick_tile 280 1024 (by decide)
      (packed_gain_4096 1049152 1053248 9 280 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 290 primes in (1053248, 1057344].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1053248 :
    ThetaTickBand 6 1053248 1057344 1051807268566473891 1055828811449423391 := by
  exact
    tick_tile 290 1026 (by decide)
      (packed_gain_4096 1053248 1057344 9 290 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 290 primes in (1057344, 1061440].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1057344 :
    ThetaTickBand 6 1057344 1061440 1055828811449423391 1059851479885027101 := by
  exact
    tick_tile 290 1028 (by decide)
      (packed_gain_4096 1057344 1061440 9 290 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 293 primes in (1061440, 1065536].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1061440 :
    ThetaTickBand 6 1061440 1065536 1059851479885027101 1063916894857510788 := by
  exact
    tick_tile 293 1030 (by decide)
      (packed_gain_4096 1061440 1065536 9 293 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 299 primes in (1065536, 1069632].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1065536 :
    ThetaTickBand 6 1065536 1069632 1063916894857510788 1068066712007386458 := by
  exact
    tick_tile 299 1032 (by decide)
      (packed_gain_4096 1065536 1069632 9 299 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 290 primes in (1069632, 1073728].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1069632 :
    ThetaTickBand 6 1069632 1073728 1068066712007386458 1072092730550659938 := by
  exact
    tick_tile 290 1034 (by decide)
      (packed_gain_4096 1069632 1073728 9 290 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 298 primes in (1073728, 1077824].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1073728 :
    ThetaTickBand 6 1073728 1077824 1072092730550659938 1076230950088343628 := by
  exact
    tick_tile 298 1036 (by decide)
      (packed_gain_4096 1073728 1077824 9 298 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 308 primes in (1077824, 1081920].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1077824 :
    ThetaTickBand 6 1077824 1081920 1076230950088343628 1080509207969474400 := by
  exact
    tick_tile 308 1038 (by decide)
      (packed_gain_4096 1077824 1081920 9 308 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 282 primes in (1081920, 1086016].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1081920 :
    ThetaTickBand 6 1081920 1086016 1080509207969474400 1084427385848631942 := by
  exact
    tick_tile 282 1040 (by decide)
      (packed_gain_4096 1081920 1086016 9 282 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 282 primes in (1086016, 1090112].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1086016 :
    ThetaTickBand 6 1086016 1090112 1084427385848631942 1088346629317547172 := by
  exact
    tick_tile 282 1042 (by decide)
      (packed_gain_4096 1086016 1090112 9 282 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 319 primes in (1090112, 1094208].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1090112 :
    ThetaTickBand 6 1090112 1094208 1088346629317547172 1092781300590585959 := by
  exact
    tick_tile 319 1044 (by decide)
      (packed_gain_4096 1090112 1094208 9 319 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 295 primes in (1094208, 1098304].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1094208 :
    ThetaTickBand 6 1094208 1098304 1092781300590585959 1096883435131189729 := by
  exact
    tick_tile 295 1046 (by decide)
      (packed_gain_4096 1094208 1098304 9 295 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 291 primes in (1098304, 1102400].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1098304 :
    ThetaTickBand 6 1098304 1102400 1096883435131189729 1100931034580645821 := by
  exact
    tick_tile 291 1048 (by decide)
      (packed_gain_4096 1098304 1102400 9 291 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 306 primes in (1102400, 1106496].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1102400 :
    ThetaTickBand 6 1102400 1106496 1100931034580645821 1105188411893245585 := by
  exact
    tick_tile 306 1049 (by decide)
      (packed_gain_4096 1102400 1106496 9 306 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 300 primes in (1106496, 1110592].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1106496 :
    ThetaTickBand 6 1106496 1110592 1105188411893245585 1109363423303410285 := by
  exact
    tick_tile 300 1051 (by decide)
      (packed_gain_4096 1106496 1110592 9 300 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 301 primes in (1110592, 1114688].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1110592 :
    ThetaTickBand 6 1110592 1114688 1109363423303410285 1113553462890553464 := by
  exact
    tick_tile 301 1053 (by decide)
      (packed_gain_4096 1110592 1114688 9 301 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 293 primes in (1114688, 1118784].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1114688 :
    ThetaTickBand 6 1114688 1118784 1113553462890553464 1117633219825740082 := by
  exact
    tick_tile 293 1055 (by decide)
      (packed_gain_4096 1114688 1118784 9 293 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 282 primes in (1118784, 1122880].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1118784 :
    ThetaTickBand 6 1118784 1122880 1117633219825740082 1121560846147670536 := by
  exact
    tick_tile 282 1057 (by decide)
      (packed_gain_4096 1118784 1122880 9 282 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 287 primes in (1122880, 1126976].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1122880 :
    ThetaTickBand 6 1122880 1126976 1121560846147670536 1125559160016892320 := by
  exact
    tick_tile 287 1059 (by decide)
      (packed_gain_4096 1122880 1126976 9 287 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 300 primes in (1126976, 1131072].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1126976 :
    ThetaTickBand 6 1126976 1131072 1125559160016892320 1129739674413466920 := by
  exact
    tick_tile 300 1061 (by decide)
      (packed_gain_4096 1126976 1131072 9 300 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [1000000, 1131072] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window1000000 :
    ThetaTickBand 6 1000000 1131072 998484095778466271 1129739674413466920 := by
  have hllll := tick_join cell1000000 cell1004096
  have hlllr := tick_join cell1008192 cell1012288
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell1016384 cell1020480
  have hllrr := tick_join cell1024576 cell1028672
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell1032768 cell1036864
  have hlrlr := tick_join cell1040960 cell1045056
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell1049152 cell1053248
  have hlrrr := tick_join cell1057344 cell1061440
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell1065536 cell1069632
  have hrllr := tick_join cell1073728 cell1077824
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell1081920 cell1086016
  have hrlrr := tick_join cell1090112 cell1094208
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell1098304 cell1102400
  have hrrlr := tick_join cell1106496 cell1110592
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell1114688 cell1118784
  have hrrrr := tick_join cell1122880 cell1126976
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
