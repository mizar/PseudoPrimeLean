/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowOneD
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow00
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortPowers
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMask

/-! # Direct score updates for row 1 at multiplier 1 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem gains :
    directGain lowRow1 1109 1128 = 9455540359812659158121602891019137688363660 ∧
    directGain lowRow1 1128 1143 = 4674192677933927972011270768946369249248240 ∧
    directGain lowRow1 1143 1151 = 4546169859202279879023770318292962576022840 ∧
    directGain lowRow1 1151 1159 = 4534727118976682834865432932849963107456600 ∧
    directGain lowRow1 1159 1167 = 4477990532338644846423631921567081359768280 ∧
    directGain lowRow1 1167 1175 = 4433165507225482101616687456326531988784480 ∧
    directGain lowRow1 1175 1183 = 4377825341265809506143327712639694392258580 ∧
    directGain lowRow1 1183 1191 = 4344983512746043745424392473418632851118500 ∧
    directGain lowRow1 1191 1199 = 4312409135744697306395597614210991035052600 ∧
    directGain lowRow1 1199 1207 = 4269386787886903072487671169097089862172360 ∧
    directGain lowRow1 1207 1215 = 4205922681504812200730805896679115300250272 ∧
    directGain lowRow1 1215 1223 = 8341344424811241613745596234542534438752896 ∧
    directGain lowRow1 1223 1239 = 12327926670030087402037405380168594664732928 ∧
    directGain lowRow1 1239 1263 = 8007815810764245655931545516395234379070736 ∧
    directGain lowRow1 1263 1278 = 3895083471637741910350807288808443888352752 ∧
    directGain lowRow1 1278 1286 = 7753012989970624915024065246173360755002672 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1109) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1128) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1143) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1151) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1159) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1167) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1175) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1183) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1191) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1199) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1207) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1215) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1223) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1239) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1263) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1278) _]
  decide +kernel

/-- Score at cutoff 1128 after accounting for bases above 1109. -/
theorem low_1_score_1128 :
    directScore lowRow1 1 1128 = 3625371826531048564444112897619225246969183437 := by
  exact direct_score_update (by decide)
    low_1_score_1109 gains.1 (by decide)

/-- Score at cutoff 1143 after accounting for bases above 1128. -/
theorem low_1_score_1143 :
    directScore lowRow1 1 1143 = 3634720211886916420388135439157117985467679917 := by
  exact direct_score_update (by decide)
    low_1_score_1128 gains.2.1 (by decide)

/-- Score at cutoff 1151 after accounting for bases above 1143. -/
theorem low_1_score_1151 :
    directScore lowRow1 1 1151 = 3643812551605320980146182979793703910619725597 := by
  exact direct_score_update (by decide)
    low_1_score_1143 gains.2.2.1 (by decide)

/-- Score at cutoff 1159 after accounting for bases above 1151. -/
theorem low_1_score_1159 :
    directScore lowRow1 1 1159 = 3652882005843274345815913845659403836834638797 := by
  exact direct_score_update (by decide)
    low_1_score_1151 gains.2.2.2.1 (by decide)

/-- Score at cutoff 1167 after accounting for bases above 1159. -/
theorem low_1_score_1167 :
    directScore lowRow1 1 1167 = 3661837986907951635508761109502537999554175357 := by
  exact direct_score_update (by decide)
    low_1_score_1159 gains.2.2.2.2.1 (by decide)

/-- Score at cutoff 1175 after accounting for bases above 1167. -/
theorem low_1_score_1175 :
    directScore lowRow1 1 1175 = 3670704317922402599711994484415191063531744317 := by
  exact direct_score_update (by decide)
    low_1_score_1167 gains.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 1183 after accounting for bases above 1175. -/
theorem low_1_score_1183 :
    directScore lowRow1 1 1183 = 3679459968604934218724281139840470452316261477 := by
  exact direct_score_update (by decide)
    low_1_score_1175 gains.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 1191 after accounting for bases above 1183. -/
theorem low_1_score_1191 :
    directScore lowRow1 1 1191 = 3688149935630426306215129924787307718018498477 := by
  exact direct_score_update (by decide)
    low_1_score_1183 gains.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 1199 after accounting for bases above 1191. -/
theorem low_1_score_1199 :
    directScore lowRow1 1 1199 = 3696774753901915700827921120015729700088603677 := by
  exact direct_score_update (by decide)
    low_1_score_1191 gains.2.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 1207 after accounting for bases above 1199. -/
theorem low_1_score_1207 :
    directScore lowRow1 1 1207 = 3705313527477689506972896462353923879812948397 := by
  exact direct_score_update (by decide)
    low_1_score_1199 gains.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 1215 after accounting for bases above 1207. -/
theorem low_1_score_1215 :
    directScore lowRow1 1 1215 = 3713725372840699131374358074147282110413448941 := by
  exact direct_score_update (by decide)
    low_1_score_1207 gains.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 1223 after accounting for bases above 1215. -/
theorem low_1_score_1223 :
    directScore lowRow1 1 1223 = 3730408061690321614601849266616367179290954733 := by
  exact direct_score_update (by decide)
    low_1_score_1215 gains.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 1239 after accounting for bases above 1223. -/
theorem low_1_score_1239 :
    directScore lowRow1 1 1239 = 3755063915030381789405924077376704368620420589 := by
  exact direct_score_update (by decide)
    low_1_score_1223 gains.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 1263 after accounting for bases above 1239. -/
theorem low_1_score_1263 :
    directScore lowRow1 1 1263 = 3771079546651910280717787168409494837378562061 := by
  exact direct_score_update (by decide)
    low_1_score_1239 gains.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 1278 after accounting for bases above 1263. -/
theorem low_1_score_1278 :
    directScore lowRow1 1 1278 = 3778869713595185764538488782987111725155267565 := by
  exact direct_score_update (by decide)
    low_1_score_1263 gains.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 1286 after accounting for bases above 1278. -/
theorem low_1_score_1286 :
    directScore lowRow1 1 1286 = 3794375739575127014368536913479458446665272909 := by
  exact direct_score_update (by decide)
    low_1_score_1278 gains.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
