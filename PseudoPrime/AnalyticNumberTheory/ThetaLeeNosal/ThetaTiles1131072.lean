/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis4096

/-! # Packed theta tiles from 1131072 to 1262144 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 307 primes in (1131072, 1135168].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1131072 :
    ThetaTickBand 6 1131072 1135168 1129739674413466920 1134018847715491685 := by
  exact
    tick_tile 307 1063 (by decide)
      (packed_gain_4096 1131072 1135168 9 307 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 284 primes in (1135168, 1139264].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1135168 :
    ThetaTickBand 6 1135168 1139264 1134018847715491685 1137978457790575217 := by
  exact
    tick_tile 284 1065 (by decide)
      (packed_gain_4096 1135168 1139264 9 284 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 292 primes in (1139264, 1143360].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1139264 :
    ThetaTickBand 6 1139264 1143360 1137978457790575217 1142050657444629705 := by
  exact
    tick_tile 292 1067 (by decide)
      (packed_gain_4096 1139264 1143360 9 292 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 290 primes in (1143360, 1147456].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1143360 :
    ThetaTickBand 6 1143360 1147456 1142050657444629705 1146096005467003505 := by
  exact
    tick_tile 290 1069 (by decide)
      (packed_gain_4096 1143360 1147456 9 290 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 292 primes in (1147456, 1151552].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1147456 :
    ThetaTickBand 6 1147456 1151552 1146096005467003505 1150170298366764261 := by
  exact
    tick_tile 292 1071 (by decide)
      (packed_gain_4096 1147456 1151552 9 292 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 285 primes in (1151552, 1155648].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1151552 :
    ThetaTickBand 6 1151552 1155648 1150170298366764261 1154147935389733956 := by
  exact
    tick_tile 285 1073 (by decide)
      (packed_gain_4096 1151552 1155648 9 285 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 305 primes in (1155648, 1159744].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1155648 :
    ThetaTickBand 6 1155648 1159744 1154147935389733956 1158405787738548951 := by
  exact
    tick_tile 305 1075 (by decide)
      (packed_gain_4096 1155648 1159744 9 305 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 319 primes in (1159744, 1163840].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1159744 :
    ThetaTickBand 6 1159744 1163840 1158405787738548951 1162860211031594842 := by
  exact
    tick_tile 319 1076 (by decide)
      (packed_gain_4096 1159744 1163840 9 319 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 293 primes in (1163840, 1167936].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1163840 :
    ThetaTickBand 6 1163840 1167936 1162860211031594842 1166952610703357623 := by
  exact
    tick_tile 293 1078 (by decide)
      (packed_gain_4096 1163840 1167936 9 293 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 291 primes in (1167936, 1172032].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1167936 :
    ThetaTickBand 6 1167936 1172032 1166952610703357623 1171018097967316636 := by
  exact
    tick_tile 291 1080 (by decide)
      (packed_gain_4096 1167936 1172032 9 291 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 288 primes in (1172032, 1176128].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1172032 :
    ThetaTickBand 6 1172032 1176128 1171018097967316636 1175042680842206332 := by
  exact
    tick_tile 288 1082 (by decide)
      (packed_gain_4096 1172032 1176128 9 288 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 306 primes in (1176128, 1180224].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1176128 :
    ThetaTickBand 6 1176128 1180224 1175042680842206332 1179319867085153566 := by
  exact
    tick_tile 306 1084 (by decide)
      (packed_gain_4096 1176128 1180224 9 306 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 303 primes in (1180224, 1184320].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1180224 :
    ThetaTickBand 6 1180224 1184320 1179319867085153566 1183556175172242994 := by
  exact
    tick_tile 303 1086 (by decide)
      (packed_gain_4096 1180224 1184320 9 303 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 302 primes in (1184320, 1188416].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1184320 :
    ThetaTickBand 6 1184320 1188416 1183556175172242994 1187779548323112222 := by
  exact
    tick_tile 302 1088 (by decide)
      (packed_gain_4096 1184320 1188416 9 302 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 292 primes in (1188416, 1192512].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1188416 :
    ThetaTickBand 6 1188416 1192512 1187779548323112222 1191864082794060830 := by
  exact
    tick_tile 292 1090 (by decide)
      (packed_gain_4096 1188416 1192512 9 292 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 289 primes in (1192512, 1196608].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1192512 :
    ThetaTickBand 6 1192512 1196608 1191864082794060830 1195907647141309342 := by
  exact
    tick_tile 289 1092 (by decide)
      (packed_gain_4096 1192512 1196608 9 289 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 288 primes in (1196608, 1200704].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1196608 :
    ThetaTickBand 6 1196608 1200704 1195907647141309342 1199938207275362974 := by
  exact
    tick_tile 288 1093 (by decide)
      (packed_gain_4096 1196608 1200704 9 288 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 283 primes in (1200704, 1204800].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1200704 :
    ThetaTickBand 6 1200704 1204800 1199938207275362974 1203899759212441393 := by
  exact
    tick_tile 283 1095 (by decide)
      (packed_gain_4096 1200704 1204800 9 283 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 272 primes in (1204800, 1208896].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1204800 :
    ThetaTickBand 6 1204800 1208896 1203899759212441393 1207708254512417633 := by
  exact
    tick_tile 272 1097 (by decide)
      (packed_gain_4096 1204800 1208896 9 272 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 302 primes in (1208896, 1212992].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1208896 :
    ThetaTickBand 6 1208896 1212992 1207708254512417633 1211937828873591271 := by
  exact
    tick_tile 302 1099 (by decide)
      (packed_gain_4096 1208896 1212992 9 302 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 300 primes in (1212992, 1217088].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1212992 :
    ThetaTickBand 6 1212992 1217088 1211937828873591271 1216140409051380271 := by
  exact
    tick_tile 300 1101 (by decide)
      (packed_gain_4096 1212992 1217088 9 300 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 291 primes in (1217088, 1221184].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1217088 :
    ThetaTickBand 6 1217088 1221184 1216140409051380271 1220217892804228714 := by
  exact
    tick_tile 291 1103 (by decide)
      (packed_gain_4096 1217088 1221184 9 291 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 284 primes in (1221184, 1225280].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1221184 :
    ThetaTickBand 6 1221184 1225280 1220217892804228714 1224198246896971898 := by
  exact
    tick_tile 284 1105 (by decide)
      (packed_gain_4096 1221184 1225280 9 284 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 296 primes in (1225280, 1229376].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1225280 :
    ThetaTickBand 6 1225280 1229376 1224198246896971898 1228347776044434346 := by
  exact
    tick_tile 296 1106 (by decide)
      (packed_gain_4096 1225280 1229376 9 296 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 280 primes in (1229376, 1233472].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1229376 :
    ThetaTickBand 6 1229376 1233472 1228347776044434346 1232273940630431146 := by
  exact
    tick_tile 280 1108 (by decide)
      (packed_gain_4096 1229376 1233472 9 280 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 279 primes in (1233472, 1237568].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1233472 :
    ThetaTickBand 6 1233472 1237568 1232273940630431146 1236187010990243185 := by
  exact
    tick_tile 279 1110 (by decide)
      (packed_gain_4096 1233472 1237568 9 279 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 293 primes in (1237568, 1241664].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1237568 :
    ThetaTickBand 6 1237568 1241664 1236187010990243185 1240297407136971611 := by
  exact
    tick_tile 293 1112 (by decide)
      (packed_gain_4096 1237568 1241664 9 293 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 282 primes in (1241664, 1245760].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1241664 :
    ThetaTickBand 6 1241664 1245760 1240297407136971611 1244254419399252335 := by
  exact
    tick_tile 282 1114 (by decide)
      (packed_gain_4096 1241664 1245760 9 282 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 317 primes in (1245760, 1249856].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1245760 :
    ThetaTickBand 6 1245760 1249856 1244254419399252335 1248703595660094602 := by
  exact
    tick_tile 317 1116 (by decide)
      (packed_gain_4096 1245760 1249856 9 317 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 268 primes in (1249856, 1253952].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1249856 :
    ThetaTickBand 6 1249856 1253952 1248703595660094602 1252465924081292022 := by
  exact
    tick_tile 268 1117 (by decide)
      (packed_gain_4096 1249856 1253952 9 268 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 304 primes in (1253952, 1258048].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1253952 :
    ThetaTickBand 6 1253952 1258048 1252465924081292022 1256734634505558886 := by
  exact
    tick_tile 304 1119 (by decide)
      (packed_gain_4096 1253952 1258048 9 304 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 298 primes in (1258048, 1262144].
Replay the logarithm tick and the integer coverage tests for coefficient 6. -/
private theorem cell1258048 :
    ThetaTickBand 6 1258048 1262144 1256734634505558886 1260920065814519726 := by
  exact
    tick_tile 298 1121 (by decide)
      (packed_gain_4096 1258048 1262144 9 298 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [1131072, 1262144] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window1131072 :
    ThetaTickBand 6 1131072 1262144 1129739674413466920 1260920065814519726 := by
  have hllll := tick_join cell1131072 cell1135168
  have hlllr := tick_join cell1139264 cell1143360
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell1147456 cell1151552
  have hllrr := tick_join cell1155648 cell1159744
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell1163840 cell1167936
  have hlrlr := tick_join cell1172032 cell1176128
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell1180224 cell1184320
  have hlrrr := tick_join cell1188416 cell1192512
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell1196608 cell1200704
  have hrllr := tick_join cell1204800 cell1208896
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell1212992 cell1217088
  have hrlrr := tick_join cell1221184 cell1225280
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell1229376 cell1233472
  have hrrlr := tick_join cell1237568 cell1241664
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell1245760 cell1249856
  have hrrrr := tick_join cell1253952 cell1258048
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
